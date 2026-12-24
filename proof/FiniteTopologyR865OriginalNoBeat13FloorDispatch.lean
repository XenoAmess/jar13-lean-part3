module

public import FiniteTopologyR865OriginalNoBeatSixExtraShape
public import FiniteTopologyR865ThirteenSevenTwoCoreCardAnalytic

@[expose] public section

namespace FiniteTopology.WeakTwoThirteenSevenTwoModern

open Topology ObstructionStructure

def BeatFreeThirteenShapeFloor (minimaCount middleCount maximaCount : Nat) : Prop :=
  ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P]
    (size : Nat.card P = 13) (free : NoBeat P) (mark : P) (weak : IsWeakPoint mark)
    (connected : ∀ y, (comparabilitySetoid P).r y mark)
    (before : HasOrdinaryCategory (WithLowerSet P) 7)
    (cover : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ mark}) 2)
    (shape : (minima P).card = minimaCount ∧ (middle P).card = middleCount ∧
      (maxima P).card = maximaCount), 4 ≤ (2 : Nat)

theorem beat_free_floor_of_original_shapes
    (twoFour : BeatFreeThirteenShapeFloor 2 4 7)
    (threeTwo : BeatFreeThirteenShapeFloor 3 2 8)
    (threeThree : BeatFreeThirteenShapeFloor 3 3 7)
    (fourTwo : BeatFreeThirteenShapeFloor 4 2 7) : BeatFreeFloor := by
  intro P _ _ _ size free mark weak connected before cover
  rcases WeakDeletionAddSixNoBeat.weak_level_counts (a := 7) (by decide)
    free mark connected size before weak with shape | shape | shape | shape
  · exact twoFour P size free mark weak connected before cover shape
  · exact threeTwo P size free mark weak connected before cover shape
  · exact threeThree P size free mark weak connected before cover shape
  · exact fourTwo P size free mark weak connected before cover shape

#print axioms beat_free_floor_of_original_shapes

end FiniteTopology.WeakTwoThirteenSevenTwoModern
