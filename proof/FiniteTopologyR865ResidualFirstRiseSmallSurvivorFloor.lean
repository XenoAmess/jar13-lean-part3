module

public import FiniteTopologyR865FirstRiseCoreSemantic
public import FiniteTopologyLSFirstCoverTwoMinima
public import FiniteTopologyR865FirstCoverThroughSeven
public import FiniteTopologyR865FirstCoverTallCoreEight

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure

universe u

theorem first_cover_rise_survivor_card_floor
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {w b j : Nat} (deeper : 1 < j)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j) :
    ¬ (UpBeat x ∨ DownBeat x) ∧
    ∃ t : Finset {z : P // z ≠ x},
      NoBeat t ∧ BeatDeletionPath Finset.univ t ∧ orderComponentCount t = 1 ∧
      ¬ HeightLEOne t ∧ OrderCategoryDepthAt t w 2 b j ∧
      (minima t).card ≠ 2 ∧ 9 ≤ Fintype.card t := by
  obtain ⟨nonBeat, t, core, path, tall, profile, missing, base, reaches⟩ :=
    connectedWeakDeletion_firstTwoCoverRise_survivorCore connected weak sourceCover deeper after
  have component := (orderComponentCount_eq_one_iff_connected base).mpr reaches
  have notTwo : (minima t).card ≠ 2 :=
    fun two => missing (firstSubdivision_twoCover_of_noBeat_two_minima core two)
  have cardFloor : 9 ≤ Fintype.card t := by
    by_contra! few
    by_cases tiny : Nat.card t ≤ 7
    · exact missing (firstSubdivision_hasCategoricalOpenCover_two_of_connected_card_le_seven
        t tiny base reaches)
    have eight : Fintype.card t = 8 := by rw [Nat.card_eq_fintype_card] at tiny; omega
    have someMiddle : (middle t).Nonempty := by
      by_contra none
      apply tall
      intro a b c ab bc
      exact none ⟨b, mem_middle.mpr ⟨fun h => h.not_lt ab, fun h => h.not_lt bc⟩⟩
    exact missing (firstCover_of_connected_core_card_eight_with_middle t eight base reaches core
      someMiddle)
  exact ⟨nonBeat, t, core, path, component, tall, profile, notTwo, cardFloor⟩

theorem no_actual_first_cover_rise_through_nine
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 9) (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {w b j : Nat} (deeper : 1 < j)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j) : False := by
  obtain ⟨_, t, _, _, _, _, _, _, cardFloor⟩ :=
    first_cover_rise_survivor_card_floor connected weak sourceCover deeper after
  have remaining : Fintype.card {z : P // z ≠ x} = Fintype.card P - 1 := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have bound : Fintype.card t ≤ Fintype.card {z : P // z ≠ x} := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ t
  rw [Nat.card_eq_fintype_card] at small
  omega

#print axioms first_cover_rise_survivor_card_floor
#print axioms no_actual_first_cover_rise_through_nine

end FiniteTopology
