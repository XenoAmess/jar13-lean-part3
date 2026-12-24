module

public import FiniteTopologyR865ResidualFirstRiseSmallSurvivorFloor
public import FiniteTopologyR865ExceptionalNineMixedActual

@[expose] public section

namespace FiniteTopology

open Topology ObstructionStructure

universe u

/-- A nine-point classification identifies every remaining tall first-cover obstruction
with the original exceptional order. -/
def ExceptionalNineSurvivorClassification : Prop :=
  ∀ (Q : Type u) [PartialOrder Q] [Fintype Q] [DecidableEq Q],
    Fintype.card Q = 9 → orderComponentCount Q = 1 → NoBeat Q → ¬ HeightLEOne Q →
    (¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision Q 1)) 2) →
    ∃ order : StrictOrder 9 R865ExceptionalNineFirstLoss.exceptionalRows,
      Nonempty (CategoryOrder order ≃o Q)

theorem first_cover_rise_survivor_ten_floor_of_nine_classification
    (classified : ExceptionalNineSurvivorClassification.{u})
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {w b j : Nat} (deeper : 1 < j)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j) :
    ¬ (UpBeat x ∨ DownBeat x) ∧
    ∃ t : Finset {z : P // z ≠ x},
      NoBeat t ∧ BeatDeletionPath Finset.univ t ∧ orderComponentCount t = 1 ∧
      ¬ HeightLEOne t ∧ OrderCategoryDepthAt t w 2 b j ∧
      (minima t).card ≠ 2 ∧ 10 ≤ Fintype.card t := by
  obtain ⟨nonBeat, t, core, path, component, tall, profile, notTwo, atLeastNine⟩ :=
    first_cover_rise_survivor_card_floor connected weak sourceCover deeper after
  have floor : 10 ≤ Fintype.card t := by
    by_contra! few
    have nine : Fintype.card t = 9 := by omega
    have missing : ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision t 1)) 2 := by
      intro chart
      obtain ⟨_, _, stable, depth⟩ := profile
      have early := (leastStableSubdivisionDepth_le_iff stable 1).mpr ⟨chart, stable.2 1⟩
      rw [depth] at early
      exact (Nat.not_le_of_lt deeper) early
    obtain ⟨order, ⟨labels⟩⟩ := classified t nine component core tall missing
    exact R865ExceptionalNineFirstLoss.excludes_actual_first_cover_over_exceptional_nine
      weak sourceCover path labels
  exact ⟨nonBeat, t, core, path, component, tall, profile, notTwo, floor⟩

theorem no_actual_first_cover_rise_through_ten_of_nine_classification
    (classified : ExceptionalNineSurvivorClassification.{u})
    {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 10) (connected : orderComponentCount P = 1) (weak : IsWeakPoint x)
    (sourceCover : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    {w b j : Nat} (deeper : 1 < j)
    (after : OrderCategoryDepthAt {z : P // z ≠ x} w 2 b j) : False := by
  obtain ⟨_, t, _, _, _, _, _, _, atLeastTen⟩ :=
    first_cover_rise_survivor_ten_floor_of_nine_classification classified
      connected weak sourceCover deeper after
  have deleted : Fintype.card {z : P // z ≠ x} = Fintype.card P - 1 := by
    simp only [ne_eq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have bound : Fintype.card t ≤ Fintype.card {z : P // z ≠ x} := by
    rw [Fintype.card_coe]
    exact Finset.card_le_univ t
  rw [Nat.card_eq_fintype_card] at small
  omega

#print axioms first_cover_rise_survivor_ten_floor_of_nine_classification
#print axioms no_actual_first_cover_rise_through_ten_of_nine_classification

end FiniteTopology
