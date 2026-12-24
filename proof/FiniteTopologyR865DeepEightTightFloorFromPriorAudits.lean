module

public import FiniteTopologyR865DeepEightClosedIntermediateStrictDrop
public import FiniteTopologyDeepEightResolvedTwoBeatAudit

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open MarkedOrder DeepEightScreen

/-- The checked first-step relabels send the arbitrary mark to label 11.
Only normalized rows outside the existing obstruction list need a separate bound. -/
theorem ResolvedTwoBeatAudit.floor_of_remaining {seed : Rows} (audit : ResolvedTwoBeatAudit seed)
    {first last : DownUpDescriptor} (firstAllowed : first ∈ beatInsertionDescriptors 11 seed)
    (lastAllowed : last ∈ beatInsertionDescriptors 12 (appendDownUp 11 seed first))
    (order : StrictOrder 13 (appendDownUp 12 (appendDownUp 11 seed first) last)) (mark : Fin 13)
    {b j : Nat} (strictDrop : b < 8) (actual : HasAtlasProfile (ofRows order mark) 8 2 b j)
    (floor : ∀ middle ∈ audit.normalized.toList, middle ∉ closedIntermediateRows →
      ∀ {d : DownUpDescriptor}, d ∈ beatInsertionDescriptorsAt 12 middle 11 →
      ∀ target : StrictOrder 13 (appendDownUp 12 middle d),
        HasAtlasProfile (ofRows target 11) 8 2 b j → 5 ≤ b) :
    5 ≤ b := by
  letI : Finite (ofRows order mark).Point := inferInstanceAs (Finite (Fin 13))
  have size : Nat.card (ofRows order mark).Point = 13 := Nat.card_fin _
  obtain ⟨w, actualMark, atW⟩ := last_insertion_at_mark_for_strict_drop (ofRows order mark) size
    strictDrop actual order (OrderIso.refl _) rfl lastAllowed
  subst mark
  rw [← audit.firstDescriptors] at firstAllowed
  obtain ⟨entry, present, rfl⟩ := List.mem_map.mp firstAllowed
  obtain ⟨_, middle, located, checkedMiddle, rename, pinned⟩ :=
    IntermediateInput.check_sound (List.all_eq_true.mp audit.checkedFirst entry present)
      (preInsertionOrder order) w
  obtain ⟨d, admitted, newOrder, recoded, markEq⟩ :=
    relabel_marked_intermediate_reinserts order atW checkedMiddle rename pinned
  have listed : middle ∈ audit.normalized.toList :=
    Array.mem_toList_iff.mpr (Array.mem_of_getElem? located)
  letI : Finite (ofRows newOrder 11).Point := inferInstanceAs (Finite (Fin 13))
  have marked : recoded.symm w.castSucc = (11 : Fin 13) :=
    recoded.injective ((recoded.apply_symm_apply _).trans markEq.symm)
  have carried := HasAtlasProfile.of_orderIso (M := ofRows order w.castSucc) (N := ofRows newOrder 11)
    recoded.symm marked actual
  by_cases closed : middle ∈ closedIntermediateRows
  · exact (listed_closed_intermediate_excludes_strict_drop closed admitted newOrder strictDrop carried).elim
  · exact floor middle listed closed admitted newOrder carried

#print axioms ResolvedTwoBeatAudit.floor_of_remaining

end FiniteTopology.DeepEightCatalogue
