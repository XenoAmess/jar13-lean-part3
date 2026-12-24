module

public import FiniteTopologySharpFiveModernArchiveOrder
public import FiniteTopologyLSSharpRiseB5OrdinaryArchive
public import FiniteTopologyLSRowConnectivityCheck

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open SharpRiseOrdinaryArchiveB5

def Entry.descriptor (entry : Entry) : DownUpDescriptor :=
  ⟨entry.below, entry.above⟩

theorem Entry.source_eq_append (entry : Entry) :
    entry.source = appendDownUp 12 entry.survivor entry.descriptor := rfl

def auditEntry (entry : Entry) (i : Nat) : Bool :=
  match allMarkedRows[i]? with
  | some (r, d) =>
      decide (entry.survivor = r ∧ entry.below = d.below ∧ entry.above = d.above)
        && rowConnectivityCheck 13 entry.source
  | none => false

private theorem auditEntry_sound {entry : Entry} {i : Nat}
    (checked : auditEntry entry i = true) :
    (entry.survivor, entry.descriptor) ∈ allMarkedRows ∧
      rowConnectivityCheck 13 entry.source = true := by
  unfold auditEntry at checked
  cases item : allMarkedRows[i]? with
  | none => simp [item] at checked
  | some pair =>
    obtain ⟨r, ⟨below, above⟩⟩ := pair
    rw [item] at checked
    obtain ⟨same, connected⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨rEq, belowEq, aboveEq⟩ := of_decide_eq_true same
    have listed := List.mem_of_getElem? item
    exact ⟨by simpa [Entry.descriptor, rEq, belowEq, aboveEq] using listed, connected⟩

def auditEntries : List Entry → List Nat → Bool
  | [], [] => true
  | entry :: entries, i :: indices => auditEntry entry i && auditEntries entries indices
  | _, _ => false

theorem auditEntries_sound {entries : List Entry} {indices : List Nat} :
    auditEntries entries indices = true →
      ∀ entry ∈ entries, (entry.survivor, entry.descriptor) ∈ allMarkedRows ∧
        rowConnectivityCheck 13 entry.source = true := by
  induction entries generalizing indices with
  | nil => simp
  | cons head tail ih =>
    cases indices with
    | nil => simp [auditEntries]
    | cons i indices =>
      intro checked entry listed
      obtain ⟨atHead, atTail⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact auditEntry_sound atHead
      · exact ih atTail entry inTail

theorem Entry.survivorOrder (entry : Entry) (order : StrictOrder 13 entry.source) :
    StrictOrder 12 entry.survivor := by
  have located : StrictOrder 13 (appendDownUp 12 entry.survivor entry.descriptor) :=
    entry.source_eq_append ▸ order
  constructor
  · intro i
    simpa only [appendDownUp_old_old] using located.irrefl i.castSucc
  · intro i j k ij jk
    have left : strict (appendDownUp 12 entry.survivor entry.descriptor) i.castSucc j.castSucc = true := by
      simpa only [appendDownUp_old_old] using ij
    have right : strict (appendDownUp 12 entry.survivor entry.descriptor) j.castSucc k.castSucc = true := by
      simpa only [appendDownUp_old_old] using jk
    simpa only [appendDownUp_old_old] using located.trans i.castSucc j.castSucc k.castSucc left right

#print axioms auditEntries_sound
#print axioms Entry.survivorOrder

end FiniteTopology.SharpFiveModern