module

public import FiniteTopologyR865ActualFirstCoverRiseThroughEleven
public import FiniteTopologyLSOrdinaryManyObstruction
import all FiniteTopologyLSOrdinaryManyObstruction
import all FiniteTopologyLSOrdinaryTwoObstruction

@[expose] public section

namespace FiniteTopology.R865TenTargetReplay

open Topology ObstructionStructure R865ExceptionalTenUnpadded R865TenTargetGeometry

set_option maxHeartbeats 0
set_option maxRecDepth 60000

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) :
    DecidableEq (CategoryOrder order) := inferInstanceAs (DecidableEq (Fin n))

def exceptionalOrdinaryThreeObstruction : List OrdinaryTwoObstructionChart := [
  ⟨[4, 7], ⟨[1, 2, 3, 4, 7], [[0, 1, 2, 3, 4, 5, 6, 5, 8, 9], [0, 1, 2, 3, 4, 5, 6, 6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 8, 9], [0, 1, 2, 3, 4, 5, 6, 9, 8, 9]]⟩⟩,
  ⟨[4, 8], ⟨[1, 2, 3, 4, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 5, 9], [0, 1, 2, 3, 4, 5, 6, 7, 6, 9], [0, 1, 2, 3, 4, 5, 6, 7, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9, 9]]⟩⟩,
  ⟨[4, 9], ⟨[1, 2, 3, 4, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 6], [0, 1, 2, 3, 4, 5, 6, 7, 8, 7], [0, 1, 2, 3, 4, 5, 6, 7, 8, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]⟩⟩,
  ⟨[7, 8], ⟨[0, 1, 2, 3, 5, 6, 7, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]⟩⟩,
  ⟨[7, 9], ⟨[0, 1, 2, 3, 5, 6, 7, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]⟩⟩,
  ⟨[8, 9], ⟨[0, 1, 2, 3, 5, 6, 8, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]]⟩⟩
]

theorem exceptionalOrdinaryThreeObstruction_checked :
    OrdinaryTwoObstructionChart.checkMany 10 exceptionalRow 3 exceptionalOrdinaryThreeObstruction = true := by
  decide +kernel

theorem exceptional_not_ordinary_three (order : StrictOrder 10 exceptionalRow) :
    ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) 3 :=
  OrdinaryTwoObstructionChart.not_hasCategoricalOpenCover_of_checkMany
    exceptionalOrdinaryThreeObstruction_checked

theorem exceptional_ordinary_four_of_profile
    {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P]
    {order : StrictOrder 10 exceptionalRow} (labels : CategoryOrder order ≃o P)
    {b : Nat} (floor : 3 ≤ b) (profile : OrderCategoryDepthAt P 2 2 b 2) : b = 4 := by
  have model := profile.of_orderIso labels
  have maxCount : countMax 10 exceptionalRow = 4 := by decide +kernel
  have four : (maxima (CategoryOrder order)).card = 4 := (countMax_eq order).symm.trans maxCount
  have upper : b ≤ 4 := by
    by_contra! later
    exact model.1.2 4 later (four ▸ hasCategoricalOpenCover_maxima (CategoryOrder order))
  have notThree : b ≠ 3 := fun three =>
    exceptional_not_ordinary_three order (three ▸ model.1.1)
  omega

#print axioms exceptionalOrdinaryThreeObstruction_checked
#print axioms exceptional_not_ordinary_three
#print axioms exceptional_ordinary_four_of_profile

end FiniteTopology.R865TenTargetReplay
