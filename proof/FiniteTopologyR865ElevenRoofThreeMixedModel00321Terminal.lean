module

public import FiniteTopologyR865ElevenRoofThreeMixedModel00321MaskWindow005
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007813 : MaskForcesClause (m := 24) fixedMasks 1 284 := by
  exact ColourTree.checkMasks_sound (.pivot 17 (.pivot 5 (.pivot 1 (.pivot 9 (.pivot 6 (.pivot 11 (.leaf 121) (.pivot 18 (.pivot 16 (.leaf 136) (.pivot 7 (.leaf 4) (.pivot 10 (.pivot 15 (.leaf 25) (.pivot 13 (.pivot 22 (.pivot 14 (.leaf 56) (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 91)) (.leaf 97)) (.leaf 13))) (.leaf 92)) (.leaf 93))) (.leaf 33)))) (.leaf 160))) (.pivot 15 (.pivot 16 (.leaf 32) (.pivot 7 (.pivot 11 (.leaf 87) (.pivot 18 (.leaf 88) (.leaf 160))) (.pivot 18 (.pivot 21 (.pivot 12 (.pivot 10 (.pivot 13 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 92)) (.leaf 97)) (.leaf 93)) (.leaf 33)) (.leaf 13)) (.leaf 91)) (.leaf 165)))) (.pivot 18 (.pivot 16 (.pivot 21 (.pivot 7 (.leaf 76) (.pivot 13 (.pivot 11 (.leaf 51) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 99)) (.leaf 101)) (.leaf 13)) (.leaf 33))) (.leaf 93))) (.leaf 100)) (.pivot 7 (.pivot 21 (.pivot 12 (.pivot 19 (.pivot 11 (.leaf 87) (.pivot 10 (.pivot 13 (.pivot 22 (.leaf 66) (.leaf 99)) (.leaf 93)) (.leaf 33))) (.leaf 101)) (.leaf 13)) (.leaf 100)) (.leaf 11))) (.leaf 163)))) (.leaf 41)) (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 6 (.pivot 18 (.leaf 82) (.pivot 19 (.leaf 111) (.leaf 2))) (.pivot 18 (.leaf 82) (.pivot 19 (.leaf 111) (.leaf 2)))) (.leaf 33)) (.pivot 6 (.pivot 9 (.pivot 18 (.pivot 10 (.pivot 13 (.pivot 15 (.leaf 25) (.pivot 11 (.leaf 54) (.pivot 22 (.pivot 14 (.leaf 56) (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 68)) (.leaf 98)) (.leaf 13))) (.leaf 67)))) (.leaf 93)) (.leaf 33)) (.leaf 40)) (.leaf 41)) (.pivot 15 (.pivot 9 (.pivot 18 (.pivot 21 (.pivot 12 (.pivot 10 (.pivot 13 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 67)) (.leaf 98)) (.leaf 93)) (.leaf 33)) (.leaf 13)) (.leaf 68)) (.leaf 40)) (.leaf 41)) (.leaf 104)))) (.leaf 5))) (.pivot 9 (.pivot 18 (.pivot 7 (.pivot 16 (.leaf 76) (.pivot 1 (.pivot 10 (.pivot 15 (.leaf 88) (.pivot 6 (.leaf 4) (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 99)) (.leaf 100)) (.leaf 101)) (.leaf 13)))) (.leaf 33)) (.pivot 10 (.pivot 21 (.pivot 6 (.pivot 15 (.leaf 25) (.pivot 12 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 67)) (.leaf 98)) (.leaf 13))) (.pivot 15 (.pivot 12 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 67)) (.leaf 98)) (.leaf 13)) (.leaf 104))) (.leaf 68)) (.leaf 33)))) (.pivot 1 (.pivot 10 (.pivot 6 (.pivot 16 (.leaf 136) (.pivot 15 (.leaf 25) (.pivot 12 (.pivot 21 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 92)) (.leaf 97)) (.leaf 91)) (.leaf 13)))) (.pivot 15 (.pivot 12 (.pivot 16 (.leaf 32) (.pivot 21 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 92)) (.leaf 97)) (.leaf 91))) (.leaf 13)) (.pivot 21 (.pivot 19 (.pivot 12 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 99)) (.leaf 13)) (.leaf 101)) (.leaf 100)))) (.leaf 33)) (.leaf 5))) (.pivot 1 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 6 (.pivot 16 (.pivot 10 (.leaf 125) (.leaf 33)) (.pivot 7 (.leaf 4) (.leaf 165))) (.pivot 15 (.pivot 16 (.leaf 32) (.pivot 7 (.pivot 10 (.leaf 123) (.leaf 33)) (.leaf 165))) (.leaf 163))) (.leaf 2)) (.leaf 13)) (.leaf 3)) (.pivot 7 (.pivot 16 (.pivot 11 (.pivot 12 (.pivot 19 (.pivot 10 (.leaf 111) (.leaf 33)) (.leaf 2)) (.leaf 13)) (.leaf 3)) (.leaf 40)) (.leaf 5)))) (.leaf 41))) (.pivot 1 (.pivot 18 (.pivot 9 (.pivot 6 (.pivot 5 (.pivot 16 (.leaf 136) (.pivot 7 (.leaf 4) (.leaf 15))) (.pivot 16 (.leaf 136) (.pivot 7 (.leaf 4) (.leaf 15)))) (.pivot 15 (.pivot 7 (.leaf 88) (.pivot 16 (.leaf 32) (.leaf 15))) (.leaf 28))) (.leaf 41)) (.leaf 132)) (.pivot 7 (.pivot 16 (.pivot 18 (.pivot 9 (.leaf 76) (.leaf 41)) (.leaf 132)) (.leaf 42)) (.leaf 5)))) 1 284 (by decide +kernel)
theorem forces_007439 : MaskForcesClause (m := 24) fixedMasks 1 28 := by
  exact mask_tree_join 8 forces_007440 forces_007813
theorem forces_006621 : MaskForcesClause (m := 24) fixedMasks 1 24 := by
  exact mask_tree_join 2 forces_006622 forces_007439
theorem forces_008131 : MaskForcesClause (m := 24) fixedMasks 64 25 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 18 (.pivot 9 (.leaf 38) (.pivot 10 (.leaf 25) (.leaf 0))) (.pivot 1 (.pivot 2 (.pivot 5 (.pivot 8 (.pivot 7 (.leaf 5) (.pivot 16 (.leaf 104) (.pivot 10 (.pivot 19 (.leaf 127) (.leaf 2)) (.leaf 82)))) (.pivot 17 (.pivot 7 (.leaf 105) (.pivot 16 (.leaf 42) (.pivot 13 (.pivot 19 (.leaf 107) (.leaf 2)) (.leaf 141)))) (.pivot 19 (.pivot 10 (.leaf 127) (.leaf 20)) (.leaf 2)))) (.pivot 19 (.pivot 10 (.leaf 127) (.pivot 9 (.pivot 7 (.pivot 8 (.leaf 5) (.pivot 17 (.leaf 105) (.leaf 20))) (.pivot 16 (.pivot 8 (.leaf 104) (.pivot 12 (.pivot 21 (.leaf 126) (.pivot 11 (.pivot 20 (.pivot 13 (.leaf 107) (.leaf 44)) (.leaf 52)) (.leaf 3))) (.pivot 17 (.leaf 42) (.leaf 18)))) (.leaf 82))) (.leaf 0))) (.leaf 2))) (.pivot 8 (.pivot 17 (.leaf 28) (.leaf 132)) (.pivot 17 (.pivot 5 (.pivot 9 (.pivot 7 (.pivot 11 (.leaf 87) (.leaf 160)) (.pivot 16 (.pivot 12 (.pivot 21 (.leaf 126) (.pivot 13 (.pivot 19 (.leaf 107) (.leaf 2)) (.leaf 44))) (.leaf 13)) (.leaf 165))) (.leaf 41)) (.pivot 11 (.pivot 19 (.pivot 10 (.leaf 127) (.leaf 33)) (.leaf 2)) (.leaf 3))) (.leaf 132)))) (.pivot 7 (.pivot 16 (.leaf 11) (.leaf 40)) (.pivot 16 (.pivot 8 (.pivot 19 (.pivot 10 (.leaf 127) (.leaf 23)) (.leaf 2)) (.pivot 2 (.pivot 19 (.pivot 10 (.leaf 127) (.leaf 23)) (.leaf 2)) (.leaf 5))) (.leaf 40))))) (.pivot 18 (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 17 (.leaf 17) (.pivot 2 (.pivot 5 (.pivot 1 (.leaf 30) (.pivot 7 (.leaf 76) (.pivot 11 (.leaf 8) (.pivot 22 (.pivot 13 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 153)) (.leaf 154)) (.leaf 79)) (.leaf 113)) (.leaf 78)) (.leaf 152))))) (.pivot 7 (.leaf 76) (.pivot 1 (.leaf 30) (.pivot 22 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 13 (.leaf 66) (.leaf 78)) (.leaf 153)) (.leaf 154)) (.leaf 79)) (.leaf 113)) (.leaf 152))))) (.leaf 21))) (.pivot 19 (.pivot 10 (.pivot 17 (.leaf 20) (.pivot 7 (.leaf 82) (.pivot 1 (.pivot 2 (.leaf 35) (.leaf 21)) (.leaf 83)))) (.leaf 0)) (.leaf 1))) (.pivot 1 (.pivot 7 (.pivot 5 (.pivot 2 (.leaf 5) (.pivot 17 (.pivot 9 (.leaf 17) (.pivot 19 (.pivot 10 (.leaf 20) (.leaf 0)) (.leaf 1))) (.leaf 21))) (.pivot 19 (.pivot 17 (.pivot 10 (.leaf 20) (.pivot 9 (.leaf 17) (.leaf 0))) (.pivot 21 (.pivot 22 (.pivot 9 (.pivot 2 (.leaf 5) (.leaf 21)) (.pivot 2 (.leaf 5) (.leaf 21))) (.leaf 152)) (.leaf 153))) (.leaf 154))) (.pivot 17 (.pivot 9 (.leaf 17) (.leaf 174)) (.pivot 2 (.pivot 5 (.pivot 9 (.pivot 11 (.leaf 8) (.pivot 12 (.pivot 21 (.pivot 10 (.pivot 13 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 152)) (.leaf 154)) (.leaf 176)) (.leaf 177)) (.leaf 153)) (.leaf 14))) (.leaf 174)) (.pivot 9 (.pivot 10 (.pivot 12 (.pivot 21 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 176)) (.leaf 152)) (.leaf 154)) (.leaf 153)) (.leaf 14)) (.leaf 177)) (.leaf 174))) (.leaf 21)))) (.leaf 32))) (.pivot 2 (.pivot 1 (.pivot 9 (.pivot 17 (.pivot 7 (.leaf 115) (.pivot 16 (.leaf 42) (.pivot 12 (.pivot 10 (.pivot 21 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 176)) (.leaf 152)) (.leaf 154)) (.leaf 153)) (.leaf 177)) (.leaf 14)))) (.pivot 16 (.pivot 5 (.pivot 7 (.leaf 76) (.pivot 13 (.pivot 21 (.pivot 11 (.leaf 51) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 152)) (.leaf 154)) (.leaf 168)) (.leaf 170))) (.leaf 153)) (.leaf 169))) (.pivot 10 (.pivot 12 (.pivot 7 (.leaf 76) (.pivot 19 (.pivot 21 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 169)) (.leaf 152)) (.leaf 153)) (.leaf 154))) (.leaf 168)) (.leaf 170))) (.pivot 7 (.pivot 5 (.pivot 13 (.pivot 11 (.leaf 87) (.pivot 22 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 153)) (.leaf 154)) (.leaf 168)) (.leaf 170)) (.leaf 152))) (.leaf 169)) (.pivot 19 (.pivot 21 (.pivot 12 (.pivot 10 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 169)) (.leaf 152)) (.leaf 170)) (.leaf 168)) (.leaf 153)) (.leaf 154))) (.leaf 15)))) (.pivot 17 (.pivot 5 (.pivot 16 (.leaf 42) (.pivot 7 (.pivot 19 (.pivot 10 (.leaf 112) (.leaf 0)) (.leaf 1)) (.leaf 174))) (.pivot 19 (.pivot 10 (.pivot 7 (.leaf 112) (.pivot 16 (.leaf 42) (.leaf 174))) (.leaf 0)) (.leaf 1))) (.leaf 16))) (.pivot 7 (.pivot 16 (.pivot 9 (.leaf 76) (.pivot 10 (.leaf 82) (.leaf 0))) (.leaf 32)) (.pivot 16 (.pivot 17 (.pivot 9 (.pivot 22 (.pivot 5 (.pivot 13 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 153)) (.leaf 154)) (.leaf 79)) (.leaf 113)) (.leaf 78)) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 13 (.leaf 66) (.leaf 78)) (.leaf 153)) (.leaf 154)) (.leaf 79)) (.leaf 113))) (.leaf 152)) (.leaf 83)) (.leaf 120)) (.leaf 32)))) (.pivot 9 (.pivot 16 (.pivot 17 (.pivot 5 (.pivot 7 (.leaf 76) (.pivot 1 (.pivot 13 (.pivot 21 (.pivot 11 (.leaf 51) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 22 (.leaf 66) (.leaf 152)) (.leaf 154)) (.leaf 13)) (.leaf 33))) (.leaf 153)) (.leaf 93)) (.leaf 5))) (.pivot 10 (.pivot 7 (.leaf 76) (.pivot 12 (.pivot 13 (.pivot 22 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 153)) (.leaf 154)) (.leaf 152)) (.leaf 93)) (.leaf 13))) (.leaf 33))) (.leaf 21)) (.pivot 7 (.pivot 17 (.pivot 1 (.pivot 5 (.pivot 13 (.pivot 11 (.leaf 87) (.pivot 22 (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.leaf 66) (.leaf 153)) (.leaf 154)) (.leaf 13)) (.leaf 33)) (.leaf 152))) (.leaf 93)) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 21 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 93)) (.leaf 152)) (.leaf 153)) (.leaf 154)) (.leaf 13)) (.leaf 33))) (.leaf 32)) (.leaf 21)) (.leaf 195))) (.leaf 41)))) (.leaf 22))) 64 25 (by decide +kernel)
theorem forces_008598 : MaskForcesClause (m := 24) fixedMasks 0 89 := by
  exact ColourTree.checkMasks_sound (.pivot 15 (.pivot 9 (.pivot 18 (.pivot 8 (.pivot 5 (.pivot 16 (.pivot 7 (.leaf 76) (.pivot 1 (.pivot 2 (.leaf 30) (.pivot 17 (.leaf 17) (.pivot 13 (.pivot 22 (.pivot 11 (.leaf 51) (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 77)) (.leaf 58)) (.leaf 53)) (.leaf 96))) (.leaf 84)) (.leaf 72)))) (.leaf 4))) (.pivot 1 (.pivot 2 (.pivot 11 (.leaf 8) (.pivot 7 (.leaf 5) (.pivot 19 (.pivot 13 (.pivot 17 (.leaf 17) (.pivot 22 (.pivot 10 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 85)) (.leaf 58)) (.leaf 53)) (.leaf 86))) (.leaf 72)) (.leaf 183)))) (.pivot 17 (.leaf 17) (.pivot 7 (.pivot 13 (.pivot 11 (.leaf 87) (.pivot 22 (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 77)) (.leaf 58)) (.leaf 53)) (.leaf 96)) (.leaf 84))) (.leaf 72)) (.leaf 95)))) (.pivot 7 (.pivot 17 (.leaf 17) (.pivot 2 (.pivot 21 (.pivot 11 (.leaf 8) (.pivot 19 (.pivot 12 (.pivot 22 (.pivot 10 (.pivot 13 (.leaf 66) (.leaf 72)) (.leaf 53)) (.leaf 67)) (.leaf 58)) (.leaf 98))) (.leaf 68)) (.leaf 42))) (.leaf 4)))) (.pivot 10 (.pivot 17 (.leaf 17) (.pivot 7 (.pivot 16 (.leaf 76) (.pivot 13 (.pivot 22 (.pivot 19 (.pivot 12 (.pivot 21 (.leaf 66) (.pivot 1 (.pivot 2 (.leaf 5) (.leaf 77)) (.leaf 68))) (.leaf 58)) (.pivot 11 (.pivot 1 (.pivot 2 (.leaf 5) (.leaf 96)) (.leaf 98)) (.leaf 36))) (.pivot 1 (.pivot 2 (.leaf 5) (.leaf 84)) (.leaf 67))) (.leaf 72))) (.pivot 1 (.pivot 2 (.pivot 13 (.pivot 16 (.leaf 30) (.pivot 22 (.pivot 19 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 85)) (.leaf 58)) (.leaf 186)) (.leaf 86))) (.leaf 72)) (.pivot 13 (.pivot 22 (.pivot 19 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 77)) (.leaf 58)) (.leaf 96)) (.leaf 84)) (.leaf 72))) (.leaf 4)))) (.leaf 53))) (.pivot 2 (.pivot 1 (.pivot 5 (.pivot 16 (.pivot 17 (.leaf 42) (.pivot 13 (.pivot 7 (.leaf 76) (.pivot 22 (.pivot 11 (.leaf 51) (.pivot 19 (.pivot 10 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 118)) (.leaf 58)) (.leaf 53)) (.leaf 183))) (.leaf 192))) (.leaf 72))) (.pivot 7 (.pivot 17 (.leaf 115) (.pivot 13 (.pivot 11 (.leaf 87) (.pivot 19 (.pivot 22 (.pivot 10 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 118)) (.leaf 58)) (.leaf 53)) (.leaf 192)) (.leaf 183))) (.leaf 72))) (.pivot 17 (.pivot 21 (.pivot 12 (.pivot 19 (.pivot 22 (.pivot 10 (.pivot 13 (.leaf 66) (.leaf 72)) (.leaf 53)) (.leaf 86)) (.leaf 186)) (.leaf 58)) (.leaf 85)) (.leaf 15)))) (.pivot 10 (.pivot 13 (.pivot 7 (.pivot 16 (.leaf 76) (.pivot 17 (.leaf 115) (.pivot 22 (.pivot 19 (.pivot 12 (.pivot 21 (.leaf 66) (.leaf 118)) (.leaf 58)) (.leaf 188)) (.leaf 192)))) (.pivot 22 (.pivot 19 (.pivot 12 (.pivot 21 (.leaf 66) (.pivot 14 (.pivot 16 (.pivot 17 (.leaf 42) (.leaf 118)) (.leaf 85)) (.leaf 50))) (.leaf 58)) (.pivot 11 (.pivot 16 (.pivot 17 (.leaf 42) (.leaf 188)) (.leaf 186)) (.leaf 36))) (.pivot 14 (.pivot 16 (.pivot 17 (.leaf 42) (.leaf 192)) (.leaf 86)) (.leaf 185)))) (.leaf 72)) (.leaf 53))) (.pivot 7 (.pivot 16 (.leaf 76) (.pivot 17 (.pivot 21 (.pivot 5 (.pivot 12 (.pivot 19 (.pivot 22 (.pivot 10 (.pivot 13 (.leaf 66) (.leaf 72)) (.leaf 53)) (.leaf 67)) (.leaf 98)) (.leaf 58)) (.pivot 10 (.pivot 12 (.pivot 19 (.pivot 22 (.pivot 13 (.leaf 66) (.leaf 72)) (.leaf 67)) (.leaf 98)) (.leaf 58)) (.leaf 53))) (.leaf 68)) (.leaf 119))) (.leaf 4))) (.leaf 6))) (.pivot 7 (.pivot 5 (.pivot 8 (.pivot 2 (.pivot 11 (.leaf 8) (.leaf 137)) (.pivot 17 (.pivot 19 (.pivot 10 (.leaf 60) (.leaf 31)) (.leaf 2)) (.leaf 132))) (.pivot 17 (.pivot 2 (.pivot 1 (.pivot 11 (.leaf 87) (.leaf 137)) (.pivot 16 (.pivot 10 (.pivot 13 (.pivot 19 (.leaf 111) (.leaf 2)) (.leaf 72)) (.leaf 31)) (.leaf 40))) (.leaf 6)) (.leaf 147))) (.pivot 11 (.pivot 8 (.pivot 10 (.pivot 19 (.pivot 13 (.pivot 17 (.leaf 60) (.pivot 2 (.pivot 1 (.leaf 5) (.pivot 16 (.leaf 111) (.leaf 40))) (.leaf 132))) (.leaf 72)) (.leaf 2)) (.leaf 31)) (.pivot 17 (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 19 (.pivot 16 (.leaf 111) (.pivot 1 (.pivot 2 (.leaf 112) (.leaf 6)) (.leaf 40))) (.leaf 2)) (.leaf 185)) (.leaf 72)) (.leaf 31)) (.leaf 147))) (.leaf 3))) (.pivot 16 (.pivot 1 (.pivot 5 (.pivot 8 (.pivot 2 (.pivot 11 (.leaf 8) (.leaf 137)) (.pivot 17 (.pivot 13 (.pivot 19 (.leaf 117) (.leaf 2)) (.leaf 72)) (.leaf 132))) (.pivot 17 (.pivot 2 (.leaf 42) (.leaf 6)) (.leaf 147))) (.pivot 11 (.pivot 17 (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 19 (.pivot 8 (.leaf 60) (.pivot 2 (.leaf 42) (.leaf 6))) (.leaf 2)) (.leaf 185)) (.leaf 72)) (.leaf 31)) (.pivot 8 (.pivot 10 (.pivot 2 (.pivot 13 (.pivot 14 (.pivot 19 (.leaf 35) (.leaf 2)) (.leaf 185)) (.leaf 72)) (.leaf 132)) (.leaf 31)) (.leaf 147))) (.leaf 3))) (.leaf 4)) (.leaf 138)))) (.leaf 12)) (.pivot 18 (.pivot 8 (.pivot 16 (.pivot 9 (.pivot 7 (.leaf 76) (.pivot 1 (.pivot 5 (.pivot 2 (.leaf 30) (.pivot 17 (.leaf 17) (.leaf 21))) (.pivot 17 (.leaf 17) (.pivot 2 (.leaf 30) (.leaf 21)))) (.leaf 4))) (.leaf 12)) (.pivot 1 (.pivot 7 (.pivot 5 (.pivot 2 (.leaf 5) (.pivot 17 (.pivot 9 (.leaf 17) (.leaf 12)) (.leaf 21))) (.pivot 9 (.pivot 17 (.leaf 17) (.pivot 2 (.leaf 5) (.leaf 21))) (.leaf 12))) (.leaf 11)) (.leaf 32))) (.pivot 2 (.pivot 1 (.pivot 17 (.pivot 5 (.pivot 16 (.leaf 42) (.pivot 7 (.pivot 9 (.leaf 115) (.leaf 12)) (.leaf 11))) (.pivot 9 (.pivot 10 (.pivot 7 (.leaf 115) (.pivot 16 (.leaf 42) (.leaf 11))) (.leaf 53)) (.leaf 12))) (.leaf 28)) (.pivot 16 (.pivot 7 (.pivot 9 (.leaf 76) (.leaf 12)) (.leaf 4)) (.leaf 32))) (.leaf 6))) (.leaf 22))) 0 89 (by decide +kernel)

#print axioms forces_007813
#print axioms forces_007439
#print axioms forces_006621
#print axioms forces_008131
#print axioms forces_008598

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008130 : MaskForcesClause (m := 24) fixedMasks 0 25 := by
  exact mask_tree_join 6 forces_008131 forces_008598
theorem forces_006620 : MaskForcesClause (m := 24) fixedMasks 0 24 := by
  exact mask_tree_join 0 forces_006621 forces_008130
theorem forces_004534 : MaskForcesClause (m := 24) fixedMasks 0 16 := by
  exact mask_tree_join 3 forces_004535 forces_006620
theorem forces_000000 : MaskForcesClause (m := 24) fixedMasks 0 0 := by
  exact mask_tree_join 4 forces_000001 forces_004534

#print axioms forces_008130
#print axioms forces_006620
#print axioms forces_004534
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1984, 1984, 1984, 1536, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 264, 272, 288, 513, 514, 516, 584, 592, 608, 648, 656, 672, 1025, 1026, 1028, 1096, 1104, 1120, 1160, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[72, 144, 160, 528, 544, 576, 1040, 1056, 1088], [257], [258], [80, 144, 528, 1040], [513], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1560, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524824, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786456, ⟨[(3,6), (4,6), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264232, ⟨[(3,6), (5,6), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨195, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨390, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨325, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨3120, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2852, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨268580, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨267540, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98496, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨585, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4364, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨102537, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196992, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164617, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨393984, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨397568, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨427273, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨394496, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨163845, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨294921, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨263306, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427084, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨296000, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨794762, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨794892, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨164160, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1812, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328454, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨263241, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1300, ⟨[(2,8), (4,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12312, ⟨[(3,7), (4,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591110, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨526384, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨524881, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295488, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨524946, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨780, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨196614, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4198424, ⟨[(3,7), (4,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105368, ⟨[(3,7), (4,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6291480, ⟨[(3,7), (4,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2116632, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3163160, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352802, ⟨[(4,7), (5,7), (1,8), (5,8), (3,9), (4,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20520, ⟨[(3,7), (5,7), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2113576, ⟨[(3,7), (5,7), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨329762, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1049648, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨1105, ⟨[(0,8), (4,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3169, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1049697, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24673, ⟨[(4,7), (5,7), (0,8), (5,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170898, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4169, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2105417, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨656640, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1572912, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨851986, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨110674, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98890, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨295685, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7091712, ⟨[(3,6,9), (4,6,9), (3,7,9), (4,7,9), (3,6,10), (4,6,10), (3,7,10), (4,7,10)], [584]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4259858, ⟨[(1,8), (4,8), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162698, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨102474, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨106578, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99410, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8273, ⟨[(0,8), (4,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨299269, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨3364, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296197, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨328320, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2228236, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨8338, ⟨[(1,8), (4,8), (1,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4234, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨101537, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨331904, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨328832, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨650, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4325396, ⟨[(2,8), (4,8), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162889, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4260049, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2722, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295555, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨204948, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨200844, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2163084, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨4260244, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8468, ⟨[(2,8), (4,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197780, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196805, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨655380, ⟨[(2,8), (4,8), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590228, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589842, ⟨[(1,8), (4,8), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4227412, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130252, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨557396, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168012, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨172116, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98630, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨164038, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨164948, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565312, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨663621, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨295953, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨819217, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590976, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨656518, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨1170, ⟨[(1,8), (4,8), (1,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨525076, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393862, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨394260, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨663808, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2228553, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨196931, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨164227, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2657, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393797, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558211, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨2166851, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨590915, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨2134080, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨558144, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨295114, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨460940, ⟨[(3,6), (5,6), (2,8), (3,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1310760, ⟨[(3,6), (5,6), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨213156, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393228, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2600, ⟨[(3,6), (5,6), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1049128, ⟨[(3,6), (5,6), (3,8), (5,8)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197260, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨328259, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨264265, ⟨[(3,6), (5,6), (0,8), (3,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨327881, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164428, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨655884, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨336024, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264330, ⟨[(3,6), (5,6), (1,8), (3,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨393610, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨917906, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590346, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨852177, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393545, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨917841, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130693, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨557829, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨819410, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4227089, ⟨[(0,8), (4,8), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2129929, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨557073, ⟨[(0,8), (4,8), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4227282, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130122, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨557266, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557577, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨8728, ⟨[(3,8), (4,8), (3,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264460, ⟨[(3,6), (5,6), (2,8), (3,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨2165282, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16676, ⟨[(2,8), (5,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295244, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨198418, ⟨[(3,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328076, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨165649, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197386, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨168201, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨172305, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165137, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200970, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨205074, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197906, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98953, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨110737, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106641, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99473, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210834, ⟨[(4,7), (5,7), (1,8), (4,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325778, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2210, ⟨[(1,8), (5,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228618, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨655762, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526417, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨395300, ⟨[(3,6), (5,6), (2,8), (5,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16481, ⟨[(0,8), (5,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590033, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12582960, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨655697, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2145, ⟨[(0,8), (5,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1376290, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210769, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325713, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558341, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨2340, ⟨[(2,8), (5,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98693, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨565509, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BG2JAmRHAOsBAHZNABKfAAHlAAAsAAlRAAKFAAAMAASDAANhAABAAAPPAAAIAARTAAAYAACYAAUjAAA4AAeLAAXTAAAYAAZVAABqAAdPAAchAAAWAABUAADmAAkhAAhPAAAWAAjTAAAYAADmAABUAA5hAAoDAABAAAqPAAAWAAyLAAtTAAAYAAxjAAwFAAAqAAAKAAAiAA4FAA1jAAAqAA3TAAAYAAAiAAAKAA7TAAAYABJPAA-DAAAIABELABDjABCFAAAqAAA8AAAiABIFABHjAAAqAAAiAAA8AACYABMTAAAYADClACBPABQhAAEUABSDAAAIABwLABVXAAAGABjjABYRAAEmABaVAAA-ABcFAAEIABebAACQABgdAAFyABinAAAEAABGABlVAAA-ABnbAACQABpdAAFyABrnAAAEABvRABuFAAAMAABUAAB4AB2RABzjAAEmAB1FAAAMAABUAB-FAB5jAAEIAB7bAACQAB9nAAAEAADqACAXAAESAAAQAClLACEXAAAGACWRACHjAAEmACJVAAA-ACLbAACQACNdAAFyACPnAAAEACVhACSDAABQACUFAAAMAADgAADeACYVAAA-ACanAAAEACcbAACQACkjACfFAAEIACjDACihAABQAADeAAAKAAB4AC3RACojAAEmACqFAAAMAC0DACthAABQACvVAAA-ACxbAACQACznAAAEAADeAC2XAAESAACuAC_FAC6jAAEIAC8nAAAEAC-VAAA-AAB4ADBXAAESAAAQAFIRADFFAAAMADlDADIPAAAIADkhADLjAADuADNrAACIADZLADQVAABqADSZAAB0ADUnAADEADWtAACGADYbAACQAACEADbZAAB0ADdnAADEADftAACGADhVAABqADjbAACQAACEAACYAETLADoVAABqADqbAACQAEGPADztADudAAFyADwhAACsADyjAAGAAABUAD7nAD2XAABIAD4hAAF0AD6jAAF4AABUAD9ZAAB0AEFrAEAdAABkAEChAACqAEEjAADsAABUAACEAEShAERjAEKtAAGAAEMnAAF4AEOZAAB0AEQrAADsAACEAADmAACYAE1hAEkPAEXjAAAeAEZrAACqAEbZAAB0AEdnAAF0AEftAACsAEhVAABqAEjbAACQAACEAE0jAEnbAACQAEzXAEqnAAFuAEstAAGAAEuVAABqAEwZAAB0AEyrAADsAACEAACuAADmAFHjAE4bAACQAFGPAE7tAAGAAFFXAE-nAAFuAFAVAABqAFCZAAB0AFErAADsAACEAABmAACYAABUAGELAFLVAABqAGDjAFoPAFPDAAAIAFbFAFSbAACQAFUtAACoAFWnAADAAFYZAAB0AFarAACaAACEAFdbAACQAFnhAFgtAACsAFinAAF0AFkZAAB0AFmrAACqAACEAAA8AGChAFrbAACQAFxtAFuDAACGAFwFAACoAAAKAF5nAF0XAABIAF2DAADEAF4FAADAAAAKAF7ZAAB0AGBrAF-DAACIAGAFAACaAAAKAACEAACYAAAiAHChAGbDAGIPAAAIAGajAGLFAABUAGNrAACIAGZXAGQnAADEAGSZAAB0AGUtAACGAGWVAABqAGYbAACQAACEAAAQAAAiAGvFAGujAGfPAAC-AGhbAACQAGtXAGktAACoAGmnAADAAGoVAABqAGqZAAB0AGsrAACaAACEAACuAAAiAHBXAHAPAGznAAFuAG1bAACQAG_jAG4tAACsAG6VAABqAG8ZAAB0AG-rAACqAACEAAAiAAAKAAAQAHYPAHFDAAAIAHXFAHWjAHJbAACQAHLtAACoAHVXAHOnAADAAHQVAABqAHSZAAB0AHUrAACaAACEAABmAAAiAAA8AACYAM7fAHclAAAsAK6RAIpFAHgTAABSAIEhAHjPAAGGAHljAAAqAHnDAABAAH1LAHqVAABCAHsZAAAaAHunAAE0AHwrAAEyAHytAAEwAH0bAAC6AACEAH3bAAC6AIDXAH6tAAEwAH8VAABCAH-ZAAAaAIAnAAE0AICrAAEyAACEAACuAIGjAAAqAIWLAIJVAABCAIVPAIMZAAAaAIObAAC6AIQtAAEwAISnAAE0AIUrAAEyAACEAACYAIoPAIZDAAAKAIbbAAC6AIdrAAEyAInXAIgVAABCAIiZAAAaAIknAAE0AImtAAEwAACEAABmAACYAJRDAJKPAIthAABAAIvjAADwAIxTAACmAIztAAEwAI_LAI2VAADiAI4ZAACeAI6nAAE0AI8rAAEyAI-bAACcAACEAJBbAACcAJDVAADiAJFZAACeAJHnAAE0AJJrAAEyAACEAJMhAABAAJQTAJPVAAAAAACkAACYAJnTAJUjAAAgAJeLAJXnAAACAJZVAAAAAJdPAJchAAFcAABUAADgAJmhAJhPAAFcAJjnAAACAJlVAAAAAADgAABUAKpjAKIhAJrPAAAeAJ5LAJunAAE0AJwrAAEyAJyZAAFQAJ0VAAFUAJ2tAAEwAJ4bAAFSAACEAJ7bAAFSAKHXAJ-tAAEwAKAVAAFUAKCZAAFQAKEnAAE0AKGrAAEyAACEAACuAKYLAKLVAAFUAKNZAAFQAKXPAKQnAAE0AKSrAAEyAKUtAAEwAKWbAAFSAACEAACYAKoPAKbbAAFSAKdrAAEyAKnXAKgVAAFUAKiZAAFQAKknAAE0AKmtAAEwAACEAABmAACYAK5PAK4hAKtZAAAcAKvVAAFiAKxrAAEyAKznAAE0AK1tAAEwAK3bAAFgAACEAABUAADmAMEhAK9DAABAALlPALijALBFAAAqALRLALETAAFcALGVAAFiALIZAAAcALKrAAEyALMnAAE0ALOtAAEwALQbAAFgAACEALTTAAFcALhXALWZAAAcALYrAAEyALaVAAFiALcbAAFgALenAAE0ALgtAAEwAACEAAAQALkTAAFcAAAiAL5LALonAAE0AL0jALrrAAEyALttAAEwALxTALwFAAAqAAAKALzFAAAqAAAKAL4VAL3TAAAAAAAiAAAoAMDFAL8jAAAqAMCTAL_nAAACAMBVAAAAAAAoAAAiAAAKAMSTAMHnAAACAMJVAAAAAMRjAMQPAMNDAACmAMPFAAAqAABGAACkAAAoAM6jAMVFAAAqAMnLAMmPAMlDAMatAAEwAMcVAADiAMeZAACeAMgnAAE0AMirAAEyAMkbAACcAACEAAA8AACYAM5DAM4PAM3XAMstAAEwAMubAACcAMwVAADiAMyZAACeAM0nAAE0AM2rAAEyAACEAAAQAACYAAA8AAAiAOnlANQDANNPANAhAABQANIRANDFAAAKANFnAAAEANHVAAAuAAD-ANKnAAAEANMVAAAuAAD-ANPhAABQAAAWANwFANtRANUjAAEIANcLANXXAAAGANZnAAAEANbVAABCAAD-ANeTAABSANqPANhhAAFKANjZAAAaANprANmbAABYANonAAAEAADWAAD8ANsXAAFAAACuANvjAAEIAAA4AOOLANznAAAEAONVAN2TAAAAAOIPAN5hAACkAOHRAN-ZAN9jAAAkAABUAOGrAOBXAAAGAODpAABoAOFbAABYAADWAAD8AADQAOMRAOLjAAAoAADSAAAKAAD-AOeRAOVjAOSnAAAEAOUVAAAoAAD-AOdPAOchAOZbAAEaAObnAAAEAADWAABUAADSAOmPAOlhAOiVAACkAOknAAAEAAD-AADQAAAKAOrTAOqVAAAAAAAyAABMAZgFATrRAPQjAO5DAOyPAAAKAO0hAABUAO2lAAEIAO4TAABSAACYAO7lAAEIAO9TAABSAPFNAPAfAAA4APEPAPDhAAAeAABAAACwAPLLAPKhAPJPAAAeAAAIAAEQAPPhAPOPAAAeAAAIAAEQARWLAPTTAABSAP5lAPiDAPXPAAAKAPZhAABQAPbXAAAGAPdZAAAaAPfnAAAEAPhVAABCAADeAPkXAAAGAPmZAAAaAPonAAAEAPyNAPrfAAFGAPxhAPuPAAFKAPwVAABCAAD2AABAAP2hAP1PAAFKAAAIAP4VAABCAAD6AQnPAP8DAAAKAP-VAABCAQYNAQLfAQCrAADIAQEnAADKAQGZAAAaAQItAADGAQKbAAC6AACEAQNZAAAaAQXhAQQrAAC2AQSnAADCAQUtAAC4AQWbAAC6AACEAABAAQmhAQlfAQcZAAAaAQerAAC2AQgnAADCAQitAAC4AQkbAAC6AACEAAAyAAEQARVhAREDAQrVAABCAQtrAACIAQ5NAQwfAADQAQyZAAAaAQ0nAADEAQ2tAACGAQ4bAAC6AACEARDfAQ8ZAAAaAQ-nAADEARAtAACGARCbAAC6AACEAAAyARGVAABCARUfARTNARKZAAAaARMnAADKAROrAADIARQtAADGARSbAAC6AACEAAAIAACwAACYASSDARZPAAAKASFhARuNARdfAADQARfTAABSARhlAABQARjrAACIARlZAAAaARnVAABCARpbAAC6ARrnAADEARttAACGAACEARwTAABSARylAABQAR0VAABCAR2bAAC6ASEfASDXAR6tAACGASCdAR9ZAAAaAR_nAADEASBrAACIAACEAABwAABsAAAyASHVAABCASNNASMlASLnAAAEAADeAACkASRlASQnAAAEAADeAACkASUTAABSATSNAS7fASYlAAFGASqhASbPAAAWASdrAADIASfZAAAaAShnAADKASpXASkVAABCASmbAAC6ASotAADGAACEAACuASsrAADIAS6PASvbAAC6AS5XASyVAABCAS0ZAAAaAS2nAADKAS4tAADGAACEAABmAACYATRhATMPAS_lAAFKATBrAAC2ATDZAAAaATFVAABCATHbAAC6ATJnAADCATLtAAC4AACEATQXATPlAAFAAACwAACuAABAATqXATVlAAFAATphAToPATZVAABCATnfATcbAAC6ATetAAC4ATmdAThZAAAaATjnAADCATlrAAC2AACEAABwAAAyAAAIAAEQAADyAXpjAUwDAUnPATwhAABUATyTAACmAT0lAAEIAUENAT3fAADSAT5tAACoAT7VAADiAT9bAACcAT_nAADAAUBZAACeAUDrAACaAACEAUULAUHVAADiAUJtAACoAUTfAUMZAACeAUOnAADAAUQrAACaAUSbAACcAACEAAAyAUWVAADiAUmXAUlfAUabAACcAUctAACoAUkdAUfZAACeAUhnAADAAUjrAACaAACEAABwAAAyAABsAUphAABUAUrlAAEIAUvTAUuVAAAAAACkAACYAWCLAUzlAAEIAVFTAU2nAAACAU4VAAAAAVAhAU7PAAEOAU_NAU-fAAEWAAD2AAAIAVENAVDfAAEWAABAAAD6AVvhAVePAVJVAAC8AVLZAAC0AVNrAACaAVVNAVQnAADAAVSbAACyAVUtAACoAACEAVdfAVYnAADAAVatAACoAVcbAACyAACEAAAyAVufAVtNAVirAACaAVknAADAAVmZAADMAVoVAADUAVqtAACoAVsbAADOAACEAAAIAACwAWBNAWAfAVzVAADUAV1ZAADMAV_PAV4nAADAAV6rAACaAV8tAACoAV-bAADOAACEAACYAABAAAEQAXINAWrfAWGlAAEIAWITAAEWAWahAWLPAAAWAWNrAACaAWPZAADMAWRnAADAAWZXAWUVAADUAWWbAADOAWYtAACoAACEAACuAWcrAACaAWqPAWfbAADOAWpXAWiVAADUAWkZAADMAWmnAADAAWotAACoAACEAABmAACYAXHhAW-PAWvlAAEIAWxTAAEOAWzrAACaAW1ZAAC0AW3VAAC8AW5bAACyAW7nAADAAW9tAACoAACEAXETAXBnAAACAXDVAAAAAAD2AXGlAAEIAACwAABAAXKlAAEIAXihAXhPAXOTAAEOAXQVAAC8AXgXAXffAXUbAACyAXWtAACoAXedAXZZAAC0AXbnAADAAXdrAACaAACEAABwAAAyAABsAAAIAXoTAXlVAAAAAXnnAAACAAD6AAEQAYNDAYCPAX_lAXuhAABQAX0LAXxnAAAEAXzVAAAuAAB4AX6NAX3nAAAEAX5VAAAuAAB4AX8VAAAuAX-nAAAEAAB4AYBTAACmAAAiAYMhAYFlAABQAYLTAYInAAACAYKVAAAAAAAoAAAiAAAeAYpLAYklAYRnAAAEAYjVAYUTAAAAAYehAYXPAACkAYdNAYaXAAAGAYcfAAAyAADwAAAIAYiNAYhfAAAyAABAAADuAAB4AYoTAYnVAAAAAAAoAAAiAZNNAZIlAZBPAY0hAYvVAACkAYxbAAEaAYznAAAEAAB4AY2nAAAEAZAbAY5TAAE-AY7rAABYAY_VAY-fAAAyAABAAAB4AADqAZHfAZEnAAAEAZGVAAAyAAB4AADwAZMTAZLVAAAAAAAoAAAiAZfhAZWVAZVPAZSlAACkAZUTAAAAAAAiAAAIAZelAZdPAZabAAEaAZcnAAAEAAB4AAAIAAAoAADuAgQDAcDPAaSlAZlhAABQAZ7LAZonAAAEAZqVAAAuAZ2RAZtXAAAGAZvjAAEeAZxbAACcAZ1NAZ0fAAEAAAAqAADYAZ6fAZ5NAAEAAAAMAAGCAaHNAZ-fAAEAAaCRAaBjAAEeAAAqAaETAACmAaGnAAAEAAEsAaRRAaKjAAEeAaMbAACcAaOVAAAuAaQnAAAEAADYAAAMAaUTAACmAbcRAbJjAaYhAAAeAamNAabnAAFsAadrAAFqAaftAAFmAahZAACeAajVAADiAalbAACcAACEAa2LAapVAADiAarnAAFsAa1fAautAAFmAawZAACeAayrAAFqAa0bAACcAACEAAAyAa4VAADiAa6bAACcAbIfAbHXAa-tAAFmAbGdAbBZAACeAbDnAAFsAbFrAAFqAACEAABwAABsAAAyAbbNAbafAbNhAAAWAbPrAAE4AbRnAAE6AbTZAACeAbVtAAE2AbXVAADiAbZbAACcAACEAAAqAAD0AcCfAcBNAbghAAAWAbwLAbjVAADiAblZAACeAbvjAbonAAE6AbqrAAE4AbstAAE2AbubAACcAACEAAAiAcAXAbzZAACeAb_jAb2rAAE4Ab4nAAE6Ab6tAAE2Ab8VAADiAb-bAACcAACEAAAiAAAQAAAMAACCAfDhAdcLAcHlAABQAcjTAcKnAAACAcMVAAAAAcaRAcPbAAE-AcVNAcSfAACAAcUjAAFOAAAqAcZfAcYjAAFOAADYAAAyAcifAcdbAAE-AchjAcgNAACAAAAMAAAoAACWAdJRAcmrAACIAc6jAcpnAADEAcrZAAFWActVAAFaAczNAcwbAAFYAcytAACGAACEAc5fAc2tAACGAc4bAAFYAACEAAAyAdINAdHfAc-ZAACKAdAnAADEAdCVAACOAdEtAACGAdGbAACMAACEAAAqAAD0AdbfAdaNAdNZAACKAdPVAACOAdZjAdSrAACIAdUnAADEAdWtAACGAdYbAACMAACEAAAiAAAMAACCAekRAeFjAdgTAAFOAdwNAdjbAAFYAdlVAAFaAdnZAAFWAdplAABQAdrrAACIAdtnAADEAdvtAACGAACEAdyVAAFaAd0bAAFYAd2lAABQAeEfAeDXAd6tAACGAeCdAd9ZAAFWAd_nAADEAeBrAACIAACEAABwAABsAAAyAeZNAeYfAeJbAACMAeLlAABQAeNTAACAAePrAACIAeRVAACOAeTZAACKAeVnAADEAeXtAACGAACEAAAqAebnAADEAejbAeerAABYAegTAAE-AeilAABQAAD0AADYAfCNAe7fAeonAADEAeqbAACMAesVAACOAe6jAe5XAewZAACKAeyTAACAAe0rAACIAe2lAABQAe4tAACGAACEAACUAAB4Ae9nAADEAfBTAfAVAAAAAAGCAAEsAAAMAffLAfalAfHnAAAEAfZVAfURAfLjAAAoAfTNAfOTAAAAAfQXAAAGAfSfAAAyAAAqAAC-AfYfAfXNAAAyAAAMAAGGAADeAfeTAfdVAAAAAACkAACYAgBRAf0NAfvlAfojAflVAAAoAfnnAAAEAADeAfufAfrnAAAEAftVAAAyAADeAAAqAfzVAfyTAAAAAACYAACkAf8VAf7jAf4TAAAAAf6lAAAoAACYAAC-AgAlAf_nAAAEAADeAACkAgPNAgOfAgJlAgGVAAAyAgInAAAEAADeAgNVAgMTAAAAAACYAACkAAGGAAAMAjoLAhZTAgUnAAACAgWVAAAAAhMRAg_NAg0fAgblAABMAgpPAgkZAgfbAABEAghhAAAWAgjjAAA4AABUAgmhAAAWAgojAAA4AABUAgzhAgwZAgtbAABEAgvjAAA4AADgAgyjAAA4AADgAACkAg-PAg9hAg4lAACYAg6bAAE-Ag8jAAAeAAAqAABAAAD2AhLPAhKhAhDlAACYAhJfAhGbAAE-AhIjAAAeAADYAAAyAAD6AAAIAhYfAhXhAhWPAhRlAACYAhVjAhUNAAAWAAAMAAAoAAAKAABGAAGCAidlAhcnAAAEAiORAhrVAhgjAAAoAhqhAhjPAACkAhpNAhmXAAAGAhofAAAyAAAqAAAIAABUAiFPAh8hAhvZAACiAh3fAhyNAAAWAh0bAAEaAh2jAAAeAADYAh7NAh6jAAAeAAAqAAD-AiENAiDjAiAZAAAkAiCfAAA4AABAAABUAAD6AiNNAiMjAiJZAAAkAiLfAAA4AAD2AADgAAAIAicfAiTVAiSNAAAyAAAMAibhAiaPAiXZAACiAiZNAAAWAAAMAAAKAABGAAEsAjRRAjINAi5fAiijAAA4Ai4PAivnAimVAAD-AisZAipbAABEAirhAAAWAABUAiuhAAAWAABUAi1rAiyZAAD8Ai0hAAAWAABUAi3hAAAWAABUAADmAjHPAjGjAjDnAi-VAAB4AjAbAADqAjChAAAeAABAAjFhAAAeAABAAAAqAACwAjQPAjPfAjOhAjNjAAAeAAD0AAEQAABMAAAIAjnfAjmjAjlhAjkNAjbnAjYVAAD-AjaPAAAWAAAKAjhrAjeZAAD8AjgPAAAWAAAKAjjPAAAWAAAKAAAMAAA8AAAiAACCAlkRAklNAkMjAj5lAjufAAA4AjwTAAAiAj0PAjzhAAAeAABAAj2VAAAoAj4nAAAEAAD2AkJhAj8PAAAeAkGTAj_bAAE-AkBVAAAAAkDfAAA4AkFnAAACAAD2AkIfAAA4AACwAkLfAAA4AABAAkkhAkVPAkSlAkRfAAAWAAAqAkUfAAAWAAAqAkbTAkYnAAACAkaVAAAAAADgAkjlAkifAkfnAAAEAkhVAAAyAADgAAAqAADmAABUAlLjAkwVAkplAAAoAkrTAAAAAkvhAkuPAAAeAAAIAAEQAk0hAkzPAAAeAAAIAk4lAk3nAAAEAAD6AlKPAlJXAlIfAk_bAk-TAAE-AAEQAlHdAlGpAlFTAlEnAAACAAD6AAEQAABuAABwAAAyAABmAAAIAljPAlihAlTlAlQbAAEaAlSnAAAEAADYAlhTAlWVAAAAAlYbAAE-AlgfAlfXAledAldnAAACAADYAABwAABsAAAqAAD0AABUAAAIAmQNAmDfAlwlAlvPAlqhAAAWAlsVAAAyAlunAAAEAABGAAAKAmCXAl1hAl0PAAAWAAAKAmBjAmATAl5VAAAAAl_PAl8bAAE-Al-nAAACAABGAAAKAAA8AABUAAGEAmJTAmGVAAAAAmInAAACAAGCAmPlAmOPAmNnAAAEAAEsAAAKAACCAAAMA2jBAtoNApZDAmwfAmXhAABAAmZnAAE0AmhFAmcRAAAMAmejAAAqAmgVAABqAAB4AmjPAAAIAmrRAmmjAAA4AmqlAmpVAAAyAADeAAEIAmvlAmuVAAAyAADeAAFKAn4LAnFFAm0RAAAMAm2PAAAIAm-hAm5nAADEAm7VAABqAm9jAABUAAB4AnAVAABqAnEnAnDjAADAAAAeAADeAnHPAAAIAndhAnKnAADEAnMVAABqAnURAnPjAADuAnTlAnSTAAEQAAEYAAEIAnYlAnXTAAEQAABSAncjAnbbAACQAAA2AAAoAnfVAABqAntjAnkRAnjnAAF4AADeAnslAnrnAnoXAABIAnqTAABKAABSAADeAACkAn3lAn2nAnxXAABIAn1RAn0TAABKAAEOAAAeAADeAACkAoWFAn7RAAAMAn9PAAAIAoJhAoAnAADEAoCjAABUAoGlAoFbAACQAADqAoIVAABqAAAoAoVjAoQlAoNnAADAAoPVAABqAADeAoSnAADAAoUVAABqAACkAAAeAo6RAoljAoahAADuAocnAAF4AoePAAAIAoilAohVAAAoAADeAokVAABqAACkAonPAAAIAovhAoulAornAAB8AotTAAEQAAEYAAEIAo5lAo4TAo3dAo0nAABKAo2VAABqAADeAAEGAAEOAAEIApMlApBhAo-nAAB8ApATAAEQAABSApDPAAAIApLTApKdApHnAABKApJVAABqAADeAAFEAABSApYXApPPAAAIApXhApSnAADEApWjApVbAACQAAA2AAEIAAFKAAAGArFFApcRAAAMAqKjApxLApgVAABqApinAADAApsPAplhAAC-ApntAACoAprTApqlAAD0AABQAAEiApwlApvTAAD0AACmAAAuApzfAAAqAp9PAp2hAAC-Ap8lAp5TAAD0Ap7nAADAAAEiAABQAqBlAqATAAD0AACmAqJXAqIhAqFnAADAAqHVAABqAAAuAABQAAAGAqiLAqNVAABqAqhnAqglAqZPAqShAAEkAqUfAADcAqWXAABIAqYTAABKAAFOAqbfAADcAqdXAABIAqfTAABKAACmAAAoAAB4Aq8lAq1PAqqhAqnnAAEkAqpVAABqAAB4AqwnAqtfAADcAqvTAABKAAFOAq0TAqzVAABqAAB4AAEiAq7TAq4nAABKAq6VAABqAAB4AACmArEPArDhArAnAAF0ArCVAABqAAAoAABQAAEeAsRLArmnArJVAABqArZPArMhAAF0ArYjArPRAAF4ArRXAABIArXlArUfAADcArWTAABKAABSAABQAABUArllArkRArdjAAEoArffAADcArhXAABIArjTAABKAACmAAAKAAAuAroVAABqAsIPAr9hAr0RArtjAAAeArvfAAAWArzTArylAACYAAEIAAEYAr8jAr3bAACQAr7lAr6TAACYAABSAAA2AAB4AsHRAsGjAsBtAAGAAsFTAsElAAAiAABQAAEiAABUAABGAsQjAsPRAsOlAsNTAAAiAACmAAAuAAAKAADgAtFlAs0RAsfjAsWfAAA4AsYnAAEoAsaTAAAiAsePAsdhAAAeAAEiAACmAspPAsohAsjfAAAWAslnAAEkAsnTAACYAAEYAABUAszTAssfAABMAsyhAsvnAABKAsxVAABqAADgAABUAACmAtEPAs7hAs4fAAAWAs6TAACYAABSAtDTAs-fAABMAtAnAABKAtCVAABqAABGAABSAAAKAtXRAtWjAtLPAtKhAAAeAABQAtVXAtOnAAFuAtUhAtRfAAA4AtTVAABqAAAuAABQAAAGAAEIAtnPAtmhAtlXAtcnAAFuAtkjAtffAAAWAtjdAtibAACQAAA2AAFEAAEIAAAGAABQAAAKAyAfAu7FAuMRAttVAABCAtvnAAE0At_PAtyhAAGGAt0DAAAKAt6LAt5lAt4TAACCAAEiAABQAt-lAt9TAACCAAEiAABQAuHlAuCTAACCAuGDAuFhAABAAADeAACmAuLDAuKhAABAAACkAAAuAuOjAAAqAuYDAuRhAABAAuXPAuUnAAE0AuWVAADiAAB4AAAeAu0lAunPAughAudVAACkAufnAADcAAB4AuinAADcAumTAulVAADaAAB4AAEiAupnAADcAuzhAuuLAutVAADaAAB4AuyTAuxVAADaAAB4AACmAAAeAu6PAu5hAu4VAAFiAAAoAABQAAEeAwZDAu-hAABAAvyPAvVRAvCjAADwAvOLAvFnAAE0AvHVAADiAvNTAvKXAACuAvMlAACwAAEIAAEYAvUlAvRnAADcAvTTAACwAAEYAAEIAvjLAvYnAAE0AvaVAADiAvijAvhTAveXAACuAvglAACwAAFAAABSAAB4AvnlAvmTAACwAABSAvxXAvwjAvrnAAE0AvvdAvubAACcAAA2AAFEAAEIAAAGAwSlAwBRAv6jAv3VAAAoAv5nAADcAADeAv8nAADcAwATAv_VAADaAADeAAEOAwJLAwEnAADcAwIjAwHVAADaAADeAAAeAwRjAwQTAwNnAADcAwPVAADaAADeAABSAAAeAwYRAwXjAwWVAAFUAACkAAEIAAFKAxVlAw6RAwpjAweVAAAoAwgnAADcAwmPAwjhAAAeAwlTAAAiAAEiAwoTAAAiAACmAw5hAwyPAwtVAACkAwvnAADcAwxTAACYAAEYAw0nAADcAw4TAw3VAADaAADgAACmAABUAxUPAxHhAw-VAACkAxELAxBnAADcAxDTAACYAABSAxGTAACYAABSAxJnAADcAxTjAxOLAxNVAADaAABGAxSTAxRVAADaAABGAABSAABUAAAKAxxPAxwhAxbRAxajAAAeAAEIAxlLAxeVAAFiAxkjAxhnAAE0AxjbAAFgAAA2AAAoAxvXAxujAxtZAxqbAAFeAxsnAAE0AAA2AAAaAAEIAAAGAABQAx_RAx-jAx3LAx2VAAFUAAAuAx9hAx8XAx7VAAFUAAAuAAAGAABQAAEIAAAKAz-FAyfDAyMRAyFVAABCAyHPAAAKAyLhAyKnAADEAAD-AAAWAyejAyPhAABUAydPAyWLAyTVAADiAyVnAADAAAD-AyYVAADiAyclAybnAADAAAD-AAAyAAAWAAA4AzbPAywhAynRAykVAABCAymnAADCAAD-AyvjAyqVAAC8AyulAytnAADAAAD-AAAyAAA4AzILAy_RAy0VAABCAy-nAy9lAy4XAABIAy6jAADAAy8TAADkAACAAAAyAAD-AzHjAzCnAADAAzGVAzFlAADoAABQAAD-AAA4AzalAzZTAzQRAzNVAAA6AzPnAADkAAD-AzYjAzXZAzUnAADAAzWVAADoAAD-AACKAAA4AACAAABQAz9lAzsRAzlLAzgVAABCAzknAzjTAADkAACmAAD-AzrTAzoVAAA6AzqnAADkAAD-AACmAz8jAzzLAzwnAADAAzyVAADoAAD-Az7TAz6ZAz3nAADAAz5VAADoAAD-AACeAACmAAA4AAEAA14DA1DRA0SjA0HPA0EnAAFsA0GVAADiAAD-A0RhA0OlA0LnAAB8A0NVAAAoAAD-A0QVAAFaAAAyAAAWA1ClA0thA0WnAAB8A0kLA0bPA0aTAACYAAEWA0jTA0irA0fXAABmA0hbAAByAADWAACaAAEWA0sTA0nPAACYA0rrA0qbAAByAADWAACaAAEWA1BPA04LA01nA0yXAABIA00TAABOAAEWA03VAADiAAD-A1ATA0_ZA08nAABOA0-VAADiAAD-AADMAAEWAAAWAAEIA13lA1eLA1ThA1InAAB8A1SjA1NPA1MVAACkAAD-A1RrA1QbAAByAADWAADIAAA4A1dPA1YnA1XTAABOAABSA1cjA1bVAADiAAD-AAA4AAAWA1shA1hnAAB8A1rTA1kPAACYA1qjA1prA1obAAByAADWAADIAAA4AABSA12PA11TA10ZA1xnAABOA1zVAADiAAD-AAAaAABSAAAWAAFGA2alA2LRA2EjA2BPA1-hAAAeA2ATAAAiAACAA2DTAAAiAACmA2KPA2JhA2ITAACYAAEWAABUAADSA2ZhA2YPA2VLA2QVAACkA2UjA2TZAACiAAAaAAA4A2XTAACYAABSAAAKAADQA2iPA2hRA2gjA2fhAAAeAABQAAEIAAFGAAEABARNA7KfA5JDA3OFA2xRA2qhAADQA2sPAAAKA2uVAABCA2wnAADKAADeA25PA20jAADSA22nAAE6A24VAADiAAB4A3FhA28jAABUA3ClA2_nAAB8A3BVAAAyAAB4A3EVAACOAAAoA3NjA3IVAADUA3MlA3LnAADAAADeAACkAAAeA4APA3RhAAAWA3TnAAE6A3rLA3gRA3XjAAA4A3ZVAADiA3fTA3cXAACuA3elAABMAAEIAAEYA3iVAADiA3qjA3pTA3mXAACuA3olAABMAAFAAABSAAB4A3zRA3ujAAA4A3ylA3xTAABMAAEYAAEIA33lA32TAABMAABSA3_XA3-jA39dA38bAACcAAA2AAFEAAEIAAAGA4whA4ZLA4EnAADEA4QlA4HVAAAyA4NRA4KjAAA4A4MTAABMAAEYA4PTAABMAABSA4URA4TjAAA4AAEIA4YjA4XbAACMAAA2AAEIA4jRA4cjAAA4A4ilA4fnAAB8A4hTAABMAAEYAAEIA4nlA4mTAABMAABSA4vXA4ujA4rbAACMA4tnAADEAAA2AAEIAAAGA5ElA43RA40jAAA4A42TAABMAAEOA5BLA46VAAAyA5AjA4_nA4-TAABMAABSAADeAAAeA5DTAABMAABSA5IRA5HjAAA4AAEIAAFKA6lFA5yRA5NVAABCA5hLA5QnAADKA5cPA5ThAAAWA5VjAAA4A5bTA5YXAAAQA5alAABMAABQAAEiA5glA5fTAABMAACmAAAuA5tPA5khAAAWA5slA5nTAABMA5pjAAA4A5rnAADKAAEiAABQA5xlA5wTAABMAACmAAAuA6WjA6HlA52VAAAyA5-PA55hAAAWA57nAADAA59TAABMAAEiA6ELA6BnAADAA6DTAABMAACmA6GTAABMAACmA6LPA6KhAAAWAABQA6PLA6OVAADUAAAuA6VhA6UXA6TVAADUAAAuAAAGAABQA6glA6dPA6ahAAAWA6cTAABMAAFOA6fTAABMAACmA6kPA6jhAAAWAABQAAEeA63lA6wRA6pjAAA4A6vhA6sPAAAWA6uTAABMAACmAABUA62PA6zhAAAWA61TAABMAABSAAAKA7FPA68LA67hAAAWAABQA7ARA6_hAAAWAABQA7EXA7DhAAAWAABQAAAGA7JRA7IjAAA4AAEIAAAKA-yFA9bDA8ARA7PPAAAKA7nhA7eLA7TVAABCA7VnAADEA7dlA7YXAABmA7ajAABUA7cTAAA8AAE8AAAsA7gjAABUA7mlA7jTAAA8A7lnAAB8AAE8AAAsA71LA7qVAABCA70lA7znA7uXAABIA7wjAADAA7yTAADkAAFcAADeAAAsA7_lA74VAABCA7-TA77jAAAiA79nAADkAADeAAFcAAAsA8ojA8DhAABUA8ZPA8QLA8HnAADAA8JVAADiA8PTA8MXAACuA8OlAADmAAAsAAE8A8YlA8TTAADmA8VVAADiA8XnAADAAAE8AAAsA8nlA8gLA8dnAADAA8fVAADoAADeA8mTA8jVAADoA8lnAADAAADeAAFcAAAsA9alA9HhA8snAAB8A8-LA8xPA8wTAACYAAAgA89TA88VA81XAAAOA87bA84pAABoA86rAAByAAEyAADqAAB4AAAgA9GTA9BPAACYA9FrA9EbAAByAADqAAEyAAAgA9ZPA9SLA9PnA9MXAABIA9OTAABOAAAgA9RVAADiAAB4A9YTA9VnAABOA9XVAADiAAB4AAAgAAAeAAAsA-JRA9yLA9fVAABCA9rPA9qhA9jjAAAeA9lnAADCA9plA9oTAACYAAE8AAAsAABAA9xlA9wnA9vTAADkAACmAAD2AAAsA-IlA99TA92VAAA6A96PA95hAACYAABAA98nAADkAAD2A-HPA-GhA-BjAAAeA-DVAABCA-FnAADCAAE8AABAAACmAAAsA-pjA-olA-nhA-aPA-PVAACkA-VLA-SnAADAA-UTAACYAAE8A-XTAACYA-ZnAADAAAE8A-gLA-dnAADAA-fVAADoAAD2A-mTA-jVAADoA-lnAADAAAD2AACmAABAAAAsA-xPA-wlA-vhA-uTAACYAAAgAABAAAAsAADwA_WRA_VjA_MDA-_PA-4hAAAeA-6nAAFsA--lA-9TAAAiAAE8AAAsA_HhA_GlA_DnAAB8A_FTAAAiAAE8AAAsA_LlA_KTAAAiAAFcAAAsA_UlA_ThA_QPAAAeA_STAAAiAACmAABAAAAsAAAqBAQlA__hA_-TA_7DA_sLA_dnAAB8A_fPAACYA_rjA_qVA_jXAAAOA_pbA_mpAABoA_orAAByAAEyAAGIAAGCAAAqA_unAAB8A_wPAACYA_6jA_5dA_4VA_3bA_2rAAByAAEyAAGIAAGCAAFEAAAqA_9PAACYAAAKAABSBAPPBAOTBANDBAILBAFnAABOBAHVAADiAAGCBAKnAABOBAMVAADiAAGCAABAAABSAAGGAAAsBEVFBCqDBBbLBAqRBAXPAAAKBAhhBAaVAABCBAglBAdnAAB8BAfTAAA8AAAYAAA-BAplBAkVAABCBAonBAnTAADkAAAYAADeAAEUBBAjBAthAABUBA3PBAwVAADiBA2lBAznAADABA1TAADmAAAYAAA-BA_lBA-fBA7VAADoBA9nAADAAADeAAAWAAEUBBalBBPhBBEnAAB8BBOfBBJPBBIVAACkAAB4BBNbBBMrAAByAADsAADqAAA4BBZPBBYfBBTVAADiBBXnBBWTAABOAAAYAAB4AAA4AAAeAAEmBCflBByRBBfVAABCBBhPAAAKBBlhBBkTAAA8AAAYBBxTBBwfBBpjAAAiBBvdBBuXBBtnAADkAADeAABsAAFyAAAWAAAYBCGjBB1hAABUBB5PBB4TAADmAAAYBCFfBCETBB9VAADoBCDdBCCXBCBnAADAAADeAABsAAFyAAAYAAAWBCefBCThBCKnAAB8BCSTBCNPAACYBCRbBCQrAAByAADsAADqAAAYBCdPBCcTBCbdBCYVAADiBCanAABOAAB4AAFyAAAYAAAeAAA4BCpVBCiRAABCBCojBClPAADiBCnhAABUAAEUAAEmAAA-BD4lBDfLBC-RBCvVAABCBC9PBC4hBCzjAAAeBC1nAADCBC3TAACYAAAYBC8nBC7TAADkAAAYAAD6AAAIBDSjBDRPBDKhBDDVAACkBDFnAADABDJfBDITAACYAAAYAAD-BDMnAADABDQfBDPVAADoAAD6AABAAAAIBDehBDdPBDcfBDXVAACkBDbnBDaTAACYAAAYAAB4AAA4AAAIAADuBD3PBDmhBDjVAACkBDlTAACYAAAYBD2TBDtRBDqVAAA6BDsnAADkAAD6BD1jBD0rBDxVAADoBDznAADAAAD6AACIAADuAAAYAAAIBEUPBEHLBEARBD_hBD-VAABCAAA-AABQBEGjBEFhBEEVAAC8AAA-AABQAAEmBEThBEMRBELVAABCAAA-BESjBERXBEQVAAC8AAA-AAAGAAEmAABQAAAIBG1RBFwjBFVDBE-LBEnPBEcnAAFsBEklBEfhAAAeBEhVAAAoBEjTAAAiAAAYBEmVAADiAAA-BEzhBEwlBErnAAB8BEtVAAAoBEvTAAAiAAAYBEyVAAFaAAA-BE9lBE8fBE3VAAAoBE7nBE6TAAAiAAAYAADeAAAWAAEUBFMlBFFPBFChAAAeBFETAAAiAAAYBFJhBFITAAAiAAAYBFLTAAAiAAAYBFQPBFPVAADiAAA-BFUhBFTVAAFaAAA-AAEUBFnlBFmPBFZhAAAeBFjLBFenBFdZAAAkAAB0BFifBFhTAAAiAAAYAABABFlTAAAiAAAYAAAIBFvPBFsLBFrhAAAeAABQBFuhAAAeAABQAAAIBG0lBGVhBGILBGBDBF2nAAB8BGATBF5PAACYBF_fBF-bBF9rAAByAACaAADYAAAqAAAYBGHPBGGfBGFTAACYAAAYAAAqAAAIBGUTBGLPAACYBGTDBGSrBGPnAAB8BGRbAAByAADYAACaAAAIAAAYBGzPBGyDBGjLBGifBGhTBGcXAACuBGebAACcBGgnAABOAADYAAAYAAAqBGxTBGwdBGvfBGoVAADiBGuXBGrbAACcBGtnAABOAADYAABsAAAqAAFyAAAYAABUAAC-AAEIAAAMBncHBXLBBNeNBJbFBG8RAAAMBICjBG_lAAEIBHfhBHCPAAC-BHEDAABUBHULBHHTAAAYBHJdAAFyBHLfAAAqBHTVBHOXAABsBHSbBHRnAADYAABOAACcAADiBHWfAAAqBHYTAAAYBHeXBHdbBHcnAADYAABOAACcAACuBHtLBHiTAAAYBHsPBHlDAAAIBHnrAACaBHrnBHqbAADYAAByAAB8AACYBH1DBHwPAAAIBHyfAAAqBH0TAAAYAACYBIBnBH4TAAAYBIAPBH7fAAAqBH9bAADYBH_rAACaAAByAACYAAB8BIeDBINlBIGPAAAIBIKLBIJhAABQAAAeBIMhAABQAAAeBIPPAAAIBIdhBIULBITTAAAYAAAiBIanBIXfAABABIZTAAAYAAAiBIcZAAB0AAAkAAAeBI2LBIplBImPBIjhAAEUBIlVAAA-AAFaBIoVAAA-AADiBIxPBIuhBItTAAAYAAAiBIwTAAAYAAAiBI1hBI0TAAAYAAAiAAAeBJOPBJDhBI6lAAEUBI8fAAAWBJCVBI_nAADeBJBTAAAYAAAiAAAoBJHlBJGVAAA-AAFaBJNnBJMVBJLTAAAYAAAiAAAoAAB8BJanBJTlBJSVAAA-AADiBJZhBJYVBJXTAAAYAAAiAAAoAAAeAAFsBLHDBJ6lBJfPAAAIBJtLBJihAABQBJqRBJljAAEmBJnXAAAGBJpVAAA-AAC8BJsVAAA-AABCBJ1RBJwjAAEmBJyhAABQBJ0VAAA-AAC8BJ3hAABQBJ5VAAA-AABCBKULBJ9PAAAIBKPhBKATAAAYBKKRBKDjAADuBKFrAACIBKJVBKInAAD6AADAAADoBKOVBKNnAAD6AADkAAA6BKTVBKSTAAAYAACYAACkBK2RBKjjBKYhAADuBKaPAAAIBKcfAAA4BKiVBKfnAAB4BKhTAAAYAACYAACkBKlPAAAIBKthBKsnBKpfAABABKrVAAD6AADoAADABK1VBK0nBKxfAAD-BKzTAAAYAACYAADAAACkBLGVBK5PAAAIBK_hBK8nAAD6BK-TAAAYAADkBLFjBLEnBLDTAAAYAACYAADCAAAeAABCBMXLBLUlBLLVAAA-BLTRBLOjAAEmBLSPBLRhAAEUAABUAADiAABCBMCRBLvjBLYfAAA4BLkhBLbPAAAeBLdTAAAYBLfdAAFyBLjVBLinAAB4AABOAADiBLunBLnTAAAYBLtPBLqbAADqBLsrAADsAAByAACYAAB8BMBhBL-PBLzfAAAWBL1TAAAYBL9VBL4dAAFyBL6XAABsBL8nAADeAADAAADoBMATAAAYAADmAABUBMWVBMVPBMShBMHTAAAYBMJfAAAWBMRjBMMdAAFyBMOXAABsBMQnAADeAADkAAAiBMUTAAAYAAA8AAAKAABCBNJRBM0jBMblAAEmBMnhBMePAAAeBMgfAAA4BMmVBMjnAAB4BMlTAAAYAABOAADiBMznBMqfAAA4BMwPBMtbAADqBMvrAADsAAByBMyVAAB4AACkAAB8BNIhBM_PBM4lAAEUBM6fAAAWBM-VBM9nAADeAADAAADoBNHVBNClAAA-BNGnBNFTAAAYAADmAADAAADiAABUBNdPBNUhBNNlAAEUBNTVBNQnAADeBNSTAAAYAADkAABCBNcVBNXlAAA-BNbnBNaTAAAYAAA8AAB8AABCAAAKBSmfBO_FBOcRBNjlAAAsBN1hBNmPAAGGBNoTAABSBNqDAABABNwLBNvnBNuVAAGCAADiAABOBN0nBNzVAAGCAADiAABOBN3TAABSBN7DBN6PAAAKAACYBOLLBOKnBOJPBOAjAAAqBOCdAAFEBOEVAAGCBOGbAAGIBOIrAAEyAAByAACYAAB8BObnBOaPBOPjAAAqBORVAAGCBOZXBOUbAAGIBOYpBOXrAAEyAAByAABoAAAOAACYAAB8BOejAAAqBOoDBOhlAAAsBOjhAABABOnPBOmTAACmAAAiAAAeBO2PBOvhBOslAAAsBOuTAAFcAAAiBOxlAAAsBO1nBO0TAAE8AAAiAAB8BO-hBO9nBO6lAAAsBO8TAAE8AAAiAAFsAAAeBQXDBPqRBPLjBPEPAADwBPGlAAAsBPIhAABABPKTAAAgAACYBPNlAAAsBPPhAABABPdPBPYLBPTTAACmBPXVBPWnAAD2AADAAADoBPcnBPbVAAD2AADoAADABPpVBPkLBPjTBPinAAE8AADAAACYBPonBPnTAAE8AACYAADAAACkBQCLBPtlAAAsBP5TBPwPAACmBPyhAABABP4jBP3VBP2nAAE8AADCAABCAAAeBQBVBP-PBP9nAAD2AADkBQAhAABAAACYAAA6BQWVBQLPBQGlAAAsBQInAAD2BQKTAACmAADkBQNhAABABQVjBQUnBQRlAAAsBQTTAAE8AACYAADCAAAeAABCBRzRBRMjBQblAAAsBQvhBQePAAAeBQmLBQhTAAAgBQlnBQkVAAB4AADiAABOBQqnBQpVAAB4AADiBQuXBQtTAAAgAABOAABIBRLnBQ6LBQzTAAAgBQ5PBQ2rAAEyBQ4bAADqAAByAACYBRIPBQ9TAAAgBQ_VAAB4BRHXBRCbAADqBRGpBRFrAAEyAAByAABoAAAOBRKTAAAgAACYAAB8BRyhBRdPBRQlAAAsBRYLBRTTAAFcBRXVBRWnAADeAADAAADoBRcnBRbVAADeAADoAADABRnLBRglAAAsBRmTBRlVBRknAAE8AADAAADiAADmBRxnBRwVBRrTAAE8BRvXBRulAAAsAADmAACuAADiAADAAABUBSlPBSOhBSBLBR4lAAAsBSAVBR7TAAFcBR_jBR-nAADeAADkAAAiAABCBSNVBSElAAAsBSGnAADeBSMXBSLjBSKTAAFcAADkAADAAABIAABCBSYLBSXjBSSlAAAsBSWTBSVnAAE8AAB8AAA8AABUBSkVBSjnBSclAAAsBSiXBShjBSgTAAE8AAA8AABUAABmAADEAABCAAAKBUoDBTNFBS8lBSvPBSsRAAAKBSujAAEIAAA4BS5LBS2RBSzXAAAGBS1hAABQAAAWBS4hAABQAAAWBS7hAABQAAAWBTERBS_PAAAKBTDhBTCTAABSAABMAAAWBTMjBTHhAABUBTLPBTKTAACmAABMAAAWAAA4BUBRBTejBTVlBTSPAAEeBTUhAABQAAAWBTZPBTYTAACmAABMBTdhBTcTAAFOAABMAAAWBTulBTrPBToLBTjhAABQBTlXAAAGBTnVAAAuAADUBTqVAAAuAADUBTthAABQAAAWBUAVBT5PBT0LBTzTAACmAABMBT4nBT3TAACmAABMAADABT_hBT-nBT9TAAEiAABMAADAAAAWAAAyBUnVBUULBUJPBUGlAAAuBUITAACmAABMBUThBUMlAABQBUSTBURjBUQnAAEiAADKAAA4AABMAAAWBUmnBUbPBUYlAAAuBUaTAACmAABMBUlhBUkjBUfTAAEiBUjXBUilAABQAABMAAAQAAA4AAAWAADKAABCBWkFBVzPBVEhBUxlBUuRAAFKBUwjAAEIAAA4BU_RBU2LBU1TAABSAABMBU-VBU5jAAAeBU7nAADeBU9TAABSAABMAAAyBVDjBVCTAAEOAABMAAA4BVcLBVTRBVQlBVJXAAAGBVLjAAEIBVPbBVOnAAA2AADEAACMBVSTAABSAABMBVbjBVWlAAEIBVanBVZTAAEYAABMAAB8AAA4BVynBVnlBVkRBVhjAAEIBVjbAAA2AACMBVmjAAEIAAA4BVxVBVsRBVrTAABSAABMBVwjBVvTAAEYAABMAAA4AAAyAADEBWjhBWinBWLLBWERBWBlBV6XAAAGBV8jAAEIBV-dAAFEBWAbAAA2AACcBWDTAABSAABMBWKjBWHlAAEIBWJTAAEYAABMAAA4BWXRBWWVBWPjAAB4BWRTAABSBWVXBWUlAAFAAABMAACuAADiBWhjBWgVBWbTAAEYBWfXBWelAAEIAABMAACuAADiAAA4AAE6AAAWBXCRBW7PBWwhBWpjAAAeBWvVBWslAACkBWunAADeAADAAADUBW6jBW1lBW0VAAAoAACOBW5nBW4VAAB4AAAyAAB8AABUBXBjBXAnBW_VAAB4AADiAAE6AADSBXKhBXJPBXIVBXHnAADeAADKAABCAAAKAADQBgHNBbwfBZzFBX6DBXZlBXSPAAEABXURAAFGBXWjAAEIBXYhAABQAAAeBXpRBXchAADQBXePAAAKBXiLBXhTAABSAACYBXoVBXljAAA4BXnZAAAaAACiAACkBXxjBXsPAADSBXuhAABUBXwTAAEWAACYBX1PBX0TAACmAAAiBX5hBX4TAACAAAAiAAAeBYwRBX9lAAFGBYXLBYKhBYBPAAAWBYDTAABSBYFZAAAaBYJnBYIVAAD-AADiAABOBYWnBYNTAABSBYVPBYQjAAA4BYSrAADIBYUbAADWAAByAACYAAB8BYjhBYaPAAAWBYgnBYdjAAA4BYfVAAD-AADiBYiTAABSAABOBYvnBYmjAAA4BYsPBYprAADIBYrbAADWAAByBYuVAAD-AACkAAB8BZijBYzlAAEIBZJhBY2PAAAWBZALBY5TAAEWBY7ZAADMBY_nBY-VAAD-AADiAABOBZEnBZDVAAD-AADiBZIXBZHTAAEWAABOAABIBZhnBZULBZNTAAEWBZTPBZQrAACaBZSbAADWAAByAACYBZePBZXTAAEWBZZrAACaBZdXBZcbAADWAAByAABmBZgTAAEWAACYAAB8BZuPBZlhAAAWBZplBZoVAAAyAAFaBZtnBZsVAAD-AAAoAAB8BZynBZxVAAD-AADiAAFsBbTDBaYPBZ3lAAEABaJRBZ6jAAA4BaELBZ9TAACmBZ_ZAACeBaDnBaCVAAD-AADoAADABaInBaHVAAD-AADoAADABaRLBaMTAACmBaQVBaPnAAD-AADkAAA6BaXVBaUnAAD-BaWTAACmAADkAABCBbEhBatLBaclAABQBaeTAACABaoRBahjAAA4BajZAACKBannBamVAAD-AADoAADABasVBarnAAD-AADkAAA6Ba3RBawjAAA4Ba2nBazVAAD-Ba1lAABQAADoAADABbDVBa6nAAD-Ba8lAAAyBbCXBbBjBbATAACAAADkAADAAABIAABCBbORBbHjAAA4BbNVBbKlAAAyBbMnAAD-AADAAAC8BbSVBbRnAAD-AADCAABCBbnRBbWjAAA4BbmhBbZPAAAWBbhLBbgVBbdlAAAyBbfnAAD-AADAAADiBblVBbknAAD-AADAAADiAABUBbvVBbuPBbrhAAAWBbtnAAD-AADEAAAKAABCBe2FBdZDBcelBcDPBb2RAAAKBb4jAAEIBcALBb7hAABQBb9XAAAGBb_VAAAuAAFUBcCVAAAuAAFUBcFhAABQBcbRBcSLBcJXAAAGBcLjAAEIBcNZAAAaBcRbBcQnAAA2AAE0AAFeBcaVBcVjAAAoBcZnBcYbAAA2AAFgAAE0AAFiBcdjAAEIAAAeBc6RBchPAAAKBcvhBcunBcljAABUBcrLBcoTAABSBcqVAABGAADaBctVAABGAADaAADcBc5VBc0LBczTAABSAACYBc4nBc3TAABSAACYAADcAACkBdMjBc9hAABUBdFPBdEnBdBTAACmBdDVAADgAADaAADcBdLVBdKnBdJTAAEYAACYAADcAACkBdYVBdXnBdSPBdRTAACmAAAiBdWhBdVTAAEiAAAiAAAeAADcAAAoBe1hBeCPBdjlBdeRAAFKBdgjAAEIBdiVAACkAAFUBd1RBduLBdnjAAAeBdpTAABSBdtnBdsVAADeAADaAADcBd0nBdxjAAAeBdzVAADeAADaAADcBd9jBd8nBd5TAAEOBd7VAADeAADaAADcBeBVBeAnAADeAADcAAAoBegRBeTLBeQlBeHXAAAGBeJjAAEIBePnBeMdAAFEBeObAAA2AACcAAE0BeSTAABSAACwBefnBeeVBeXjAAB4BeZTAABSBedXBeclAAFAAACwAACuAADiAAE0Be0jBepLBeklAAEIBeonBenTAAEYAACwAADcBeznBeyVBetTAAEYBexXBewlAAEIAACwAACuAADiAAE0AADwAABABfmRBfljBfcDBfBlBe8PAAEeBe-hAABQBfAVAAAoAAFiBfPPBfOnBfFhAAAeBfLLBfITAACmBfKVAAB4AADaBfNVAAB4AADaAADcBfXhBfWnBfTTAAEiBfVVAAB4AADaAADcBfbVBfanAAB4AADcAACkBfkhBffPAAAeBfjnBfiVAAB4AADiAAE0AABAAAAqBgGVBgFnBf2PBfvlBfsDAAAuBfuhAACkAABABf1TBfyDAACmBf0hAADeAABAAACCBgEhBgDDBf-LBf7lAABQBf9TAAEiAACCBgAlAABQBgCTAAEiAACCAAAKAAGGAAE0AABCBkXDBisFBhhLBgulBgdRBgOPAAAKBgQhAABQBgSXAAAGBgcnBgVjAAEIBgbfBgYdAAFEBgabAAA2AACQAAAWAAFuBgfjAAEIBgrPBgiXAAAGBgqnBglhAABQBgpfBgoVAAAuAABqAAA4AAFuBgthAABQAAAeBhARBgxPAAAKBg7hBg0TAABSBg6fBg5nBg4VAABGAABqAABKAABMBg_fBg-TAABSAACYAAAWBhWjBhNPBhETAACmBhMfBhHhAABUBhLnBhKVAADgAABqAABKAABMBhPhAABUBhVfBhUnBhTTAAEYAACYAAEkAAAWBhgfBhfnBheTBhbPAACmBhdhAAEiAAAeAAAiAAEoAAA4BiNnBiMVBhtPBhmjAADgBhoRAAAKBhqlAAAuBhsTAACmAAAiBh5hBhwRAABGBhyjAABUBh4tBh1TAAEiBh3lAABQAAAiAAGABiDRBh8jAAB4BiCbBh_lAAA2BiBTAABSAACYAACQBiLjBiKfBiHTAAEYBiJlAAEIAACYAAAWAAAeAABqBirVBicPBiRlAAAuBiTRAAAKBibjBiafBiZXBiYTAACmAABKAABIAADcAAEoBiqhBifjAABUBipRBioXBijlAABQBinfBimTAABSAABKAADcAABIAAF4AAF0AABqBkWRBjpjBjSLBi5lBiyPAAEeBi0hAABQBi4nBi3VAAAoAABqAAF0BjBPBi8TAACmBjAnBi_VAAB4AABqAABKBjNhBjInBjFTAAEiBjHVAAB4AABqBjMfBjLTAAFOAABKAADcBjRnBjQVAAB4AABqAAEkBjoVBjVnAAB4BjXlAAAoBjfPBjefBjdXBjcTAACmAABKAABIAADcBjnhBjmfBjlXBjkTAAFOAABKAABIAADcAAEkAABqBkDLBkCfBj5PBj2lBjvXAAAGBjxhAABQBj1nBj0VAAAuAABqAADABj4TAACmAAD0BkBhBj8lAABQBkATBj_nAAEiAADAAAD0AAC-AAAqBkVVBkUnBkLPBkIlAAAuBkKTAACmAAD0BkThBkStBkPTAAEiBkRlAABQAAD0AACoAAC-AADAAABqAAAMBnBfBl6LBldFBk6RBkplBkeXAAAGBkoPBkhhAAFKBknnBkkjAAEIBkmbAAA2AACQAADEAAAIBk1hBk0PBktTAABSBkvdAAFEBkznBkyVAADeAABqAABKAAAIBk5nBk4TAABSAAEQAAB8BlQjBlPPBlIhBk_lAAEIBlBTAAEOBlDdAAEGBlHnBlGVAADeAABqAABKBlKlAAEIBlOnBlNTAAEYAAEQAAB8AAAIBlchBlbnBlaPBlXlBlWVAACkAABqBlZVAADeAAAoAAAIAAF4AADuBl5RBl4PBlthBlijAAAeBlolBlnnBlmVAACkAABqAADABlsnBlrVAADeAABqAADABl3nBl2jBlzlBlyVAAAoAABqBl1bAADqAACQAABUAADEAAAIAAAMBmuFBmtPBmYhBmXVBmKjBmBlAACkBmDnAADeBmJXBmGRAAAeBmITAAEOAABKAABIBmURBmNlAACkBmPnAADeBmTXBmSTAABSAABKAABIBmWnAADeAAF4AABqBmsnBmrVBmkRBmhlBmejAAAoBmgbAAA2AACQBmjTAABSAAEQBmqjBmnlAAEIBmpTAAEYAAEQAADuAABqAADEAAAIBnARBm_PBm4hBm3VBm0nAADeBm2jAAAeAADAAABqBm-nBm9VBm8jAAB4AABUAABqAADEAAAIAAAMBnbhBnanBnTFBnSPBnLRBnIlAAFKBnKVAADeAAAyBnRjBnOlAAEIBnQVAADeAAAyAAA4AAAIBnZRBnYjBnXVAAB4AABqAAAqAAAMAAE0AABAB_CBB0PFBtgDBqJLBoORBnjNAAAMBnxfBnsTBnnlAACCBnpPAAAKBnrnAAEsAAAEBnwVBnvnAAGCAAACAAAABoFlBn0XAAGEBoChBn3jAABUBn5TAAA8BoBVBn8PAAAKBoAbBn_nAABGAAACAAE-AAAABoEPAAAKAAAWBoHPAAAKBoNhBoMVBoLnAABGAAAEAAAyAAAWBpONBopjBoSPAAAIBoUhAABUBoklBoXTAAD0BojVBoibBobfAAAqBodXAABsBofdAABwBohnAADYAAACAAE-AAAABoobBonnAADYAAAEAAEaBpFVBpChBo_lBouPAAAIBowXAABmBoyfAAAyBo8bBo1dAABwBo3pAABuBo5TAAEQBo7nAAD6AAACBo-TAAEQAAE-BpBnAAD6AAAEBpEPAAAIAAAeBpNlBpMTBpJhAAEQBpLPAAAIAAAeAAAAAAAoBpojBpRhAABUBphPBpcTBpVlAADmBpXfAAAqBpbnBpaVAADgAAAyAAAEBpgnBpfVAADgAAAAAAACBpllBpkfAAAqAAAWBpnfAAAqAAAWBp8lBpthBpsfAABAAAA4Bp7PBpyTBpxfAACwAAA4Bp6bBp5VBp4fBp3nAAD2AAACAAA4AAAAAAE-AAAeBqIfBqHTBqEPBqDVBqCnAAD2AAAEAAAoBqGhAABAAAAeAAAiAAA4BsZTBrWlBqjRBqOfAACCBqQjAAAiBqShAAA8BqUNAAAMBqenBqZrBqYPAAAKAAAWBqdZBqcPAAAKAAAWAAD8BqiVBqhPAAAKAAAWAAD-BqtNBqmPAAAIBqofAABMBqqhAAEQBqsjAAD0AAAeBq9fBqwPAACwBqyjAAAqBq2nBq1hAABAAAAeBq8VBq7bBq6hAABAAAAeAADqAAB4BrVjBrAPAADmBrKnBrFrBrEhAABUAAAWBrJZBrIhAABUAAAWAAD8BrUVBrPZBrOhAABUAAAWBrTbBrShAABUAAAWAABEAAD-AAA4BsYnBrnRBrafAAEsBrkVBrdhAABGBrfPAAAKBrjZBriNAAAMAAAWAACiBrmNAAAMAAAyBsLVBryPBrrNAAAIBrtjAADgBrxZBrwfAAD2AAA4AAAkBr8hBr1NAAD6Br3jAABUBr7ZBr6fAABAAAA4AAAkBsKZBsDfBsANAAD-BsCjAAAqAAAeBsJNBsIbBsHjAADYAAAeAAEaAAAWAACiBsXjBsOhAABUBsWPBsRNAAAIBsVXBsUfAAAqAAAyAAAGAACkAAAoAAAEBtfnBteVBspRBsefAAGCBsghAABGBsiPAAAKBsolBsljAAAoBsnNAAAMAAAWAACYBs3NBssPAAAIBsuhAAD6Bs2lBsxfAAAyBs1bBs0jAADYAAAeAAE-AACYBtDfBs6PAAD2Bs8hAABABtClBtBbBtAjAAAqAAAeAAE-AACYBtdlBtQPBtHhAACkBtLZBtKjAADgAAA4BtPbBtOjAADgAAA4AABEBtWZBtVhBtUjAABUAAA4AAAWBtcbBtbhBtajAABUAAA4AAAWAABEAABMAAAAAAACBxuPBuvhBuULBtzRBtmNAAAMBtofAAGGBtulBtrVAACkBttTAACYAAAABtyVBtxnAADeAAAEAAAyBuBNBt6VBt3lAACkBt5nAADeAAAEBt8jAAC-BuATBt_lAACYAAAoAAAABuHlBuEVAACkBuGTAACYAAAABuPjBuKfAAAqBuOnBuNVAADeAAAyAAAEBuTVBuSnAADeAAAEAAAoBualBuXTAACYBuZVAACkAAAABuunBudVAADeBujRBugfAAGGBuiNAAAMAAAyButjBumNAAC-BusTBurXBuqfAAAqAAAyAAAGAAAAAAAoAAAEBwXLBvQRBuzNAAAMBu7fBu6nBu3TAAEsBu5VAAGCAAAAAADEBvPnBvObBvNVBvAjAAB4BvCXAACUBvMZBvLTBvKrBvJlBvItAACEAACGAABQAACIAACAAACKAACOAACMAADEBvwjBvdNBvcnBvVbAADYBvbrBvaTBvZlAAD0AABQAAE-AABYAADEBvffAAAqBvvbBvulBvtTBvsrBvrVBvqZBvpnBvotAACEAACGAADEAACKAACOAACIAACAAABQAACMBwWTBwHNBwGVBwFbBwElBv3fAAAyBv5XAABsBwDtBv8dAABwBwCZBwBnBwArAACEAACIAADEAAFWAACGAABQAAFYAAFaBwVbBwUVBwTZBwSlBwRrBwQnBwPtAACEAACGAADEAACIAABQAAFWAAFaAAFYAAFOBxtlBxSTBwtRBwcfAACCBweNAAAMBwsZBwrVBwijAAAiBwqrBwpnBwotBwnbAACEAACMAACGAADEAACIAACOAACKBxRrBw-jBwxNAAD0BwzfAAAqBw9ZBw8nBw7VBw6tBw5bAACEAACMAACGAACOAADEAACKBxQnBxPZBxOVBxJNBxEfAAAyBxItBxHbAACEAAFYAACGBxNbBxMtAACEAACGAAFYAAFaAAFWAADEAACIBxsnBxrVBxeRBxXfAACWBxdbBxajAAAoBxcNAAAMAACAAAE-BxqbBxlNBxifAAAyBxkjAADYAAFOBxpfBxojAAAqAAFOAACAAAE-AAAAAAACAABQBzglBzfTByYRBxzfAACCBx1NAAAMByXhByILBx5XAAAQByHZBx8jAAAiByGrByFnByEtByDVByCbAACEAACcAADiAAE2AAE6AAE4AACeByWVByVZByMjAAAiByUnByTrByStByRbAACEAACcAAE2AAE4AAE6AACeAADiAAAWBysjBybNAAD0BydfAAAqByrhByqrBypnByoZByntBymVBylbAACEAACcAADiAAE2AACeAAE6AAE4AAAWBzehBzRNBzCLBzBVBzAbByzfAAAyBy1XAABsBy_tBy4dAABwBy-ZBy9nBy8rAACEAAFqAAFsAACeAAFmAACcAADiBzQVBzPnBzGfAAAyBzOtBzNZBzMrBzLbAACEAACcAAFqAACeAAFmAAFsAADiBzdnBzcrBzbtBzaZBzZVBzYbAACEAACcAADiAACeAAFmAAFqAAFsAAAeAACmB0OhBz5LBzuNBzlRAAAMBztjBzsbBzrVBzqnAADYAAAEAAAuAACcAAEeBz4fBz1RBz0TBzznAAEsAAAEAACmBz3jAAAqAAEeAAEAB0NnB0MVB0BRBz-fAAGCB0ANAAAMAAEAB0LXB0KjB0JbB0GNAADYB0IfAAAqAAEAAACcAAEeAAAGAAAuAAAEAABQB6FRB2IjB1lDB1KLB0nNB0WhAADuB0gVB0ZlAAAoB0bPAAAIB0fbB0enAAB4AAAEAAEaB0iPAAAIB0mlB0lTAAAiAAAAAACkB0tlB0qTAAAiB0sVAAAoAAAAB01PB0wfAADwB00nB0zVAAB4AAAyAAAEB1DhB1CnB05bAADqB1BTB1ArB09VAAB4B0_fAABAAAAyAABYAAE-AAAEB1JVB1IbB1HnAAB4AAAEAAEaAACkB1QlB1NTAAAiB1PVAAAoAAAAB1knB1TVAAB4B1jTB1ahB1XNAADuB1ZfAABAAAAyB1iPB1dNAAAIB1hXB1gfAADwAAAyAAAGAACkAAAAAAAEB1xPB1ohAAAeB1wlB1rTAAAiB1vnB1uVAAAoAAAAAAACAABQB11lB10TAAAiAACmB2HhB2CLB19NB18VB17nAAB4AAAEAAAuB2BnB2AVAAB4AAAuAAAEB2GnB2FVAAB4AAAuAAAEAABQB5CDB3xLB2sNB2rlB2UhB2PTAAEQB2TVB2SnAAD6AAACAAAAB2WPAAAIB2qTB2pVB2aXAABsB2cfAAAyB2obB2ntB2gdAABwB2mZB2lnB2krAACEAACaAADAAAC0AACoAACyAAC8AAEOAAEIB3KfB2vhAABAB25PB20TB2zlAACwAAEIB24nB23VAAD2AAAAAAACB3JlB3ITB3HrB3GZB3FVB3EbB3DnB3CtAACEAACoAADAAACyAAC8AAC0AACaAAEOAAEIB3wlB3vTB3ehB3drB3QPAACYB3cbB3TXAABmB3bVB3aZB3ZnB3YtAACEAACoAADAAADMAADUAADOAACaB3uPB3trB3sZB3rnB3kXAACuB3qVB3pbB3otAACEAACoAADOAADUAADAAADMAACaAAAWAAEWAAEIB5BlB4wTB4HhB32NAAEQB34fAABAB4GVB4FZB38PAACYB4EnB4DrB4CtB4BbAACEAADOAACoAACaAADAAADMAADUB4ZPB4KfAACwB4MNAAAIB4YrB4XnB4WZB4VVB4UtB4TbAACEAADOAACoAADUAADMAADAAACaB4vVB4uZB4trB4mNB4ffAAAyB4lnB4ktB4jbAACEAACyAACoAADAB4snB4rbB4qtAACEAACoAACyAADAAACaAAC0AAC8B5AnB4_VB44hB41NAAD6B43fAABAAAEWB4-PB47NAAAIB49fAAD2AAEWAAEOAAAAAAACAAEIB5MPB5LhB5KlB5HTAACYB5JVAACkAAAAAAEIAABUB6EhB6DTB6ClB5zNB5kLB5jVB5UXAABsB5WfAAAyB5ibB5htB5adAABwB5gZB5fnB5erAACEAACaAADAAACeAACoAACcAADiB5yVB5xtB5ofAAAyB5wZB5vnB5urB5tbAACEAACcAACaAADAAACeAACoAADiB6BfB6AtB5_VB5-bB59nB58ZB57rAACEAACaAACeAADAAACcAADiAACoAADSAAEIAACmAABUB-hjB8cLB7hDB7gTB6jNB6MXAADyB6ilB6PhAAEQB6RPAAAIB6hVB6UfAAAyB6gbB6ftB6YdAABwB6eZB6dnB6crAACEAAC2AADCAAAaAAC4AAC6AABCAAFAB67fB6mhAABAB6sPB6pXAACuB6rlAACwAAFAB66lB65rB64ZB63VB62bB61nB60tAACEAAC4AADCAAC6AABCAAAaAAC2AAFKB7flB7OhB7NrB7APAACYB7MbB7DXAABmB7LVB7KZB7JnB7ItAACEAADGAADKAAAaAABCAAC6AADIB7ePB7drB7cZB7bnB7UXAACuB7aVB7ZbB7YtAACEAADGAAC6AABCAADKAAAaAADIAAAWAAFGAABSB8bPB7whB7vVB7qNB7nlAACkB7pnAADeAAAEB7slAACkB7unAADeAAAEAABCB8INB8HTB8GlB8FVB8EbB73fAAAyB75XAABsB8DtB78dAABwB8CZB8BnB8ArAACEAACIAADEAAAaAACGAAC6AABCAABQAABSB8afB8ZTB8YlB8XrB8WZB8VVB8UbB8TnB8StAACEAACGAADEAAC6AABCAAAaAACIAABQAABSAADQAAAKB-gTB97lB9OPB8hhAACYB8zDB8yVB8lfAACwB8nNAAAIB8xZB8wnB8vrB8utB8tbAACEAAC6AADGAADIAADKAAAaAABCB9NVB9MrB9BNB84fAAAyB9AZB8_nB8-tB89bAACEAAC6AACGAADEAAAaB9LfB9KZB9JnB9ItB9HbAACEAAC6AACGAADEAAAaAADQAACIAABCB96DB95VB9gNB9ThAAEQB9VfAAAyB9fZB9erB9dnB9ctB9bbAACEAAC6AAC4AADCAAC2AAAaB9ufB9tZB9khAABAB9srB9rnB9qtB9pbAACEAAC6AAC4AADCAAC2AAAaB94rB93nB92ZB91tB90bAACEAAC6AADGAAAaAADKAADIAABCAAAKB-TDB-SXB-RZB-QnB-HNB-EhB-DVAAD6AABCB-GPAAAIAAFKB-PfB-KhAABAB-OPB-NVAAD2AABCAAFKAAFGAAAEAAAaAAAGB-fPB-ehB-dXB-cZB-bnB-aVAADeAABCAAAEAAAaAAAGAABQAAAKAABSB-5DB-4lB-3TB-wNB-rLB-ohAAEQB-qPAAAIAAAeB-thAAEQB-vPAAAIAAAeB-2fB-zPAACwB-1hAABAAAAeAAA4AABSAAEIB_BPB_AhB-_lB--TAACYAABSAAEIAABUAAAKCGWNCA1fB_KlB_HTAABMB_JVAAAyAAAACAiDCADFB_mLB_XRB_QPAAAKB_ShAADQB_WVB_VnAAD-AAAEAACkB_hjB_aPAADSB_chAABUB_gbB_fnAADWAAAEAAEaB_lnB_kVAAD-AAAoAAAECACnB_pVAAD-CABTB_wPB_tRAAAKB_vjAADSAAAoCAAhB_zRAADQB_9ZB_2rAAD8B_8XB_7pB_6bAADWAABYAABoAAAGB__jAABUAAAkAACkAAAAAAAECAHRCAGjAAA4AAEICAhjCAaLCAZTCAOPCANXAACuAAFACAYhCAXZCASrAAD8CAWbCAVnAADWAAAEAABYAAAaAAFKAABSCAgXCAfnCAeVAAD-AABCAAAEAAAGAAEICAmPCAlhAAAWAABQCA0hCAtRCAsnCArVAAD-AAAuAAAECAzFCAynCAxVAAD-AAAuAAAEAAAKAABQCGVlCC4RCBvhCBiTCA7jAAAiCBhFCBQLCA_DAAA8CBBPAACYCBDXAAAQCBPtCBObCBNVCBMZCBLnCBKrAACEAAEyAAE0AACeAADiAACcAAEwCBSPAACYCBUDAAA8CBgtCBfVCBeZCBdnCBcrCBbbAACEAACcAAEyAAE0AACeAADiAAEwAAAqCBunCBtVCBmjAAAoCBoPAACkCBsDCBrFAABGAAAqAACmAAAAAAACCC3DCCQPCB9LCB0FAAAKCB8jCB3TAAAiCB7nCB6VAAAoAAAAAAACAAAqCCPnCCEjCCBVAAAoCCDTAAAiAAAACCOrCCNtCCKTCCJFAAAKAAAqCCMFAAAKAAAqAAEwAAEyAAE0CCUjCCTTAAAiAAFcCC2FCCnLCCmTCCZXAAAQCClZCCkrCCjVCCibCChnCCgtAACEAAEwAAE0AAFgAAFiAAEyAAAcAAFcCC1TCC0VCCzZCCyrCCxnCCwtCCvbAACEAAFgAAEwAAE0AAEyAAAcAAFiAAFcAAAqAABACFKFCEjDCEOTCDNjCC-PAADmCDAhAABUCDMZCDLVCDKrCDJnCDItCDHbAACEAAFgAAEwAAE0AAEyAAFiAAAcCDvhCDgLCDRPAACYCDfbCDerCDVXAABmCDdVCDcZCDbnCDatAACEAAEwAAE0AAFQAAFUAAEyAAFSCDuVCDtZCDkPAACYCDsnCDrrCDqtCDpbAACEAAFSAAEwAAEyAAE0AAFQAAFUCENPCEALCD_bCD0XAACuCD-tCD9VCD8ZCD7nCD6rAACEAAEyAAE0AAFQAAFUAAEwAAFSCEMnCELrCEKZCEJVCEItCEHbAACEAAFSAAEwAAFUAAFQAAEyAAE0AAAeCEijCEZLCEShAABUCEYPCEXnCEWVAADgAAAAAAACAAFcCEhnCEgVCEdPAADgCEfhAABUAAFcAAAAAAACAAAgCErPCEqhCEnTAACYCEpVAACkAAAAAABACFJhCFIjCFHTCFGtCE7LCE6bCE5VCE4ZCE3nCE2rAACEAAEyAAE0AACeAADiAACcCFFVCFEZCFDnCFCrCFBbAACEAACcAAEyAAE0AACeAADiAAEwAACmAADwAABACGUTCFxhCFwjCFhLCFQPAACYCFgDCFfbCFerCFVXAABmCFdVCFcZCFbnCFatAACEAAEwAAE0AAAaAABCAAEyAAC6AAAKCFvVCFkPAACYCFuZCFtbCFstCFrnCFqrAACEAAEyAAE0AAEwAAC6AAAaAABCAAAqCGTPCGSjCGRDCGELCGDbCF4XAACuCGCtCGBVCGAZCF_nCF-rAACEAAEyAAE0AAAaAABCAAEwAAC6CGQVCGPZCGOnCGNrCGMtCGLbAACEAAC6AAEwAAEyAAE0AAAaAABCAABAAAAqAAGGAABSAAAsCMmfCMlTCKwlCIrRCHwLCGzhCGePAACYCGyDCGhFAAA8CGjjAAAiCGxbCGwtCGnXAABmCGvnCGuVCGtZCGsrAACEAACaAAB0AABqAADAAACoAACQAAAICHbDCHIFCG3XAAAQCG5PAAAKCHHnCHGbCG9jAAAiCHFtCHEVCHDZCHCrAACEAACqAAB0AABqAACsAACQAAFuCHKjAAAiCHaPCHZbCHOXAACuCHYtCHXnCHWVCHVZCHUrAACEAACaAAB0AABqAADAAACoAACQAAC-CHvPCHejAAAiCHuFCHtrCHiXAAAQCHsnCHrZCHqtCHpVCHobAACEAACQAABqAACGAAB0AADEAACIAABUAAAICIqVCHzjAAAiCIPPCH2hAACYCIObCIJtCICnCIBZCH8rAACECIADCH_FAAAKAACaAACIAAB0CIIXCIHDCIGFAAAKAADAAADEAABICINDCIMFAAAKAACoAACGAACQCIpDCIeFCIdbCIUhAAA8CIctCIbnCIaZCIZrAACEAACqAAB0AAF0AACsAACQCIobCIntCImnCIlZCIkrAACEAACaAAB0AADAAACoAACQAAAIAABqCKvFCKQDCJjLCJChCIxjAABUCJBbCI0PAACYCJAtCI3XAABmCI_nCI-VCI9ZCI8rAACEAADsAAB0AABqAAFuAAGAAACQCJUPCJFjAADmCJTbCJIXAACuCJSnCJRtCJQVCJPZCJOrAACEAADsAAB0AABqAAGAAAFuAACQCJijCJhrCJgZCJfnCJetCJdVCJcbAACEAACQAABqAACsAAF0AAB0AACqAAAeCKPVCKObCJzPCJohAACYCJqjAADmCJytCJxnCJwZCJvrAACEAADsAAB0AAF4AAGACKHtCKAnCJ_ZCJ4rAACECJ-dCJ9hCJ8jAABUAADsAACqAABkAAB0CKGXCKFhCKEjAABUAAF4AAF0AABICKNdCKMhCKLjAABUAAGAAACsAAFyAACQAABqCKuPCKThAACYCKtjCKsrCKhLCKgZCKfnCKetCKdVCKcbAACEAACQAABqAACGAADEAAB0CKrVCKqZCKpnCKotCKnbAACEAACQAACGAADEAAB0AABqAACIAADuAAAIAAAMCLyPCLPLCK-RCK3FCK2XAAAQAAESCK9jCK8nCK7VAAB4AAA-AAAEAAEICLOjCLNFCLEDCLDXAACuAAESCLMhCLLVCLKbCLJnAADeAAAEAACQAAA-AABQAAAMAAEmCLxXCLgRCLfVCLenCLdbCLWjAAB4CLcFCLZDAAAKCLbhAADeAABQAAEIAACQAAAEAAA-CLwjCLvVCLubCLtdCLsnCLnhAADeCLrDCLqFAADgAAAMAABQAAAEAAFyAACQAAA-AAEmAAAGCMkhCMjDCMGLCMBRCL6FCL5XAAAQAAESCMAjCL_bCL-nAADqAAAEAACQAAEICMFjCMEFAABUAAAMAAEmCMiXCMVjCMUVCMTbCMSdCMRnCMORAAB4CMQFAABUAAAMAAAEAAFyAACQAAA-CMhRCMgVCMfFCMebCMddCMcnAABGAAAEAAFyAACQAAEIAAA-AAEmAAAGAAAIAAEUAAAYCNqlCNNRCM6hCM5TCMsPAACYCM4DCMzLCMwFAAA8CMyjAAAiAAAqCM1jAAAiCM3FAAA8AAAqAAAIAAAYCNMDCNLPCNELCM_FAAAKCNDjCNCTAAAiAAAYAAAqCNKTCNHjAAAiCNJFAAAKAAAqAAAYAAAWAABACNpFCNiDCNhjCNYLCNThAABUCNXPCNWTAADmAAAYAAAWCNgTCNfVCNcPAADmCNehAABUAAAWAABqAAAYAAA4CNohCNnPCNmTAACYAAAYAAAIAABAAAAMAAAs"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 6, 9), (3, 6, 10), (3, 7, 9), (3, 7, 10), (4, 6, 9), (4, 6, 10), (4, 7, 9), (4, 7, 10), (5, 6, 9), (5, 6, 10), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def]; rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00321
