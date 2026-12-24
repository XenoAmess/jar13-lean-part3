module

public import FiniteTopologyR865ElevenRoofFiveThreeProjectedBases
public import FiniteTopologyR865ElevenRoofFiveBaseTwoCompleteActualFirstLoss
public import FiniteTopologyR865ElevenRoofFiveBaseThreeCompleteActualFirstLoss
public import FiniteTopologyR865ElevenRoofFivePairBaseFourCoveredModels

@[expose] public section

namespace FiniteTopology.ThirteenActualElevenFiveRoofFirstLossClosed

open Topology ObstructionStructure MaximalCensusReferee R865OriginalElevenRoofCovers
universe u

/-- The original first-loss exclusion for the genuine eleven-point survivor
with five maxima and at least five minima. -/
theorem excludes {P : Type u} [PartialOrder P] [Fintype P] [DecidableEq P] {x : P}
    (small : Nat.card P ≤ 13) (weak : IsWeakPoint x)
    (rigid : ∀ y d : P, x ≠ y → BeatDominatedBy y d → d = x)
    (first : HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision P 1)) 2)
    (missing : ¬ HasCategoricalOpenCover
      (WithLowerSet (IteratedSubdivision {z : P // z ≠ x} 1)) 2)
    {t : Finset {z : P // z ≠ x}} (path : BeatDeletionPath Finset.univ t)
    (size : Fintype.card t = 11) (connected : orderComponentCount t = 1)
    (clean : NoBeat t) (tall : ¬ HeightLEOne t)
    (top : (maxima t).card = 5) (bottom : 5 ≤ (minima t).card) : False := by
  obtain ⟨rows, listed, lower, valid, order, ⟨labels⟩⟩ :=
    actual_eleven_five_roof_uses_three_projected_bases t size top bottom connected clean tall
  simp only [projectedBases, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact PairBaseTwoComplete.excludes_first_loss_at_actual_two_relation_base
      small weak rigid first missing path valid order labels clean tall
  · exact PairBaseThreeComplete.excludes_first_loss_at_actual_three_relation_base
      weak first missing path valid order labels clean tall
  · exact PairBaseFourComplete.excludes_first_loss_at_actual_four_relation_base
      weak first missing path valid order labels clean tall

#print axioms excludes

end FiniteTopology.ThirteenActualElevenFiveRoofFirstLossClosed
