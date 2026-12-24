module

public import FiniteTopologySharpFiveModernProfileInputs
public import FiniteTopologySharpFiveModernSourceQuotient

@[expose] public section

namespace FiniteTopology.SharpFiveModern

open MarkedOrder SharpRiseOrdinaryArchiveB5

def lookupTypedMark (candidate : Rows × DownUpDescriptor) (index : Nat) : Bool :=
  match archive[index]? with
  | some item => decide (item.survivor = candidate.1 ∧
      item.below = candidate.2.below ∧ item.above = candidate.2.above)
  | none => false

private theorem lookupTypedMark_sound {candidate : Rows × DownUpDescriptor} {slot : Nat}
    (checked : lookupTypedMark candidate slot = true) :
    ∃ e ∈ archive, (e.survivor, e.descriptor) = candidate := by
  obtain ⟨rows, ⟨below,above⟩⟩ := candidate
  unfold lookupTypedMark at checked
  cases entry : archive[slot]? with
  | none => simp [entry] at checked
  | some e =>
    rw [entry] at checked
    obtain ⟨matrix, lo, hi⟩ := of_decide_eq_true checked
    exact ⟨e, List.mem_of_getElem? entry, by simp [Entry.descriptor, matrix, lo, hi]⟩

def auditTypedToFixed : List (Rows × DownUpDescriptor) → List Nat → Bool
  | [], [] => true
  | candidate :: tail, index :: other => lookupTypedMark candidate index && auditTypedToFixed tail other
  | _, _ => false

theorem auditTypedToFixed_sound {candidates : List (Rows × DownUpDescriptor)} {slots : List Nat} :
    auditTypedToFixed candidates slots = true →
      ∀ candidate ∈ candidates, ∃ e ∈ archive, (e.survivor, e.descriptor) = candidate := by
  induction candidates generalizing slots with
  | nil => simp
  | cons first tail ih =>
    cases slots with
    | nil => simp [auditTypedToFixed]
    | cons index other =>
      intro checked item member
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp member with rfl | rest
      · exact lookupTypedMark_sound a
      · exact ih b item rest

theorem from_marked_presentation {M : MarkedOrder.{0}} {r : Rows} {d : DownUpDescriptor}
    (archived : ∃ e ∈ archive, (e.survivor, e.descriptor) = (r,d))
    (order : StrictOrder 13 (appendDownUp 12 r d))
    (iso : CategoryOrder order ≃o M.Point) (mark : iso (Fin.last 12) = M.mark) :
    FromArchive M := by
  obtain ⟨e, listed, equal⟩ := archived
  obtain ⟨rows, desc⟩ := Prod.mk.inj equal
  subst r
  subst d
  exact ⟨e, listed, iso, mark⟩

#print axioms auditTypedToFixed_sound
#print axioms from_marked_presentation

end FiniteTopology.SharpFiveModern
