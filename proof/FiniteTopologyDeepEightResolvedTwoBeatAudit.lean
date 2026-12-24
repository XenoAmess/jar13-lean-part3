module

public import FiniteTopologyDeepEightPrincipalTwoBeatAudit
public import FiniteTopologyDeepEightClosedIntermediateComplete

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightPositive DeepEightScreen

/-- Classification for one fixed marked intermediate can reuse either
an audited branch enumeration or an independently proved obstruction. -/
structure ResolvedIntermediateRow where
  rows : Rows
  complete : ∀ {d : DownUpDescriptor}, d ∈ beatInsertionDescriptorsAt 12 rows 11 →
    ∀ (order : StrictOrder 13 (appendDownUp 12 rows d)), HasAtlasProfile (ofRows order 11) 8 2 8 1 →
      HasDeepEightRepresentative (ofRows order 11)

def ResolvedIntermediateRow.ofPrincipal (group : PrincipalInsertionGroup)
    (checked : group.check = true) : ResolvedIntermediateRow :=
  ⟨group.source.original.base, fun listed order profile =>
    PrincipalInsertionGroup.classifies checked listed order profile⟩

def ResolvedIntermediateRow.ofClosed (i : Fin 509) : ResolvedIntermediateRow := by
  let pos := Fin.cast closedIntermediateRows_count.symm i
  let base := closedIntermediateRows[pos.val]
  refine ⟨base, fun listed order profile => ?_⟩
  have member : base ∈ closedIntermediateRows := List.getElem_mem pos.isLt
  exact (listed_closed_intermediate_excludes member listed order profile).elim

/-- The roster must match the first-step targets entry for entry.
Closed entries therefore need no replay of their opposite submasks. -/
structure ResolvedTwoBeatAudit (seed : Rows) where
  normalized : Array Rows
  first : List IntermediateInput
  firstDescriptors : first.map IntermediateInput.descriptor = beatInsertionDescriptors 11 seed
  checkedFirst : first.all (IntermediateInput.check seed normalized) = true
  last : List ResolvedIntermediateRow
  lastRows : last.map ResolvedIntermediateRow.rows = normalized.toList

theorem ResolvedTwoBeatAudit.covers {seed : Rows} (audit : ResolvedTwoBeatAudit seed) :
    CoversMarkedTwoBeatSeed seed := by
  intro first last firstAllowed lastAllowed origin mark profile
  let _ : Finite (ofRows origin mark).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows origin mark).Point = 13 := Nat.card_fin _
  obtain ⟨w, actualMark, atW⟩ := deep_eight_last_insertion_at_mark (ofRows origin mark) size profile
    origin (OrderIso.refl _) rfl lastAllowed
  subst mark
  rw [← audit.firstDescriptors] at firstAllowed
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp firstAllowed
  obtain ⟨_, middle, located, checkedMiddle, rename, pinned⟩ :=
    IntermediateInput.check_sound (List.all_eq_true.mp audit.checkedFirst entry present) (preInsertionOrder origin) w
  obtain ⟨d, admitted, newOrder, recoded, markEq⟩ :=
    relabel_marked_intermediate_reinserts origin atW checkedMiddle rename pinned
  have listedMiddle : middle ∈ audit.last.map ResolvedIntermediateRow.rows := by
    rw [audit.lastRows]
    exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? located)
  obtain ⟨⟨_, resolved⟩, _, rfl⟩ := List.mem_map.mp listedMiddle
  let _ : Finite (ofRows newOrder 11).Point := inferInstanceAs (Finite (Fin 13))
  have marked : recoded.symm w.castSucc = (11 : Fin 13) :=
    recoded.injective ((recoded.apply_symm_apply _).trans markEq.symm)
  have carried := HasAtlasProfile.of_orderIso (M := ofRows origin w.castSucc) (N := ofRows newOrder 11)
    recoded.symm marked profile
  obtain ⟨rows, positive, target, label, labelMark⟩ := resolved admitted newOrder carried
  exact ⟨rows, positive, target, recoded.symm.trans label, (congrArg label marked).trans labelMark⟩

#print axioms ResolvedIntermediateRow.ofClosed
#print axioms ResolvedTwoBeatAudit.covers

end FiniteTopology.DeepEightCatalogue
