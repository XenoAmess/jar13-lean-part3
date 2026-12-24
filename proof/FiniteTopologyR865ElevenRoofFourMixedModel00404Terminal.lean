module

public import FiniteTopologyR865ElevenRoofFourMixedModel00404MaskWindow007
public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008459 : MaskForcesClause (m := 20) fixedMasks 256 593952 := by
  exact ColourTree.checkMasks_sound (.pivot 11 (.pivot 7 (.pivot 4 (.pivot 3 (.pivot 13 (.pivot 18 (.pivot 15 (.leaf 80) (.pivot 10 (.leaf 23) (.leaf 73))) (.pivot 1 (.pivot 9 (.leaf 94) (.pivot 14 (.pivot 2 (.leaf 9) (.pivot 15 (.leaf 15) (.pivot 10 (.leaf 23) (.leaf 65)))) (.leaf 50))) (.pivot 0 (.pivot 2 (.pivot 9 (.leaf 94) (.pivot 14 (.pivot 15 (.leaf 15) (.pivot 10 (.leaf 23) (.leaf 65))) (.leaf 50))) (.leaf 1)) (.pivot 17 (.pivot 6 (.pivot 9 (.leaf 94) (.pivot 14 (.leaf 46) (.leaf 50))) (.leaf 43)) (.leaf 48))))) (.pivot 1 (.pivot 15 (.pivot 14 (.leaf 15) (.pivot 9 (.pivot 0 (.pivot 17 (.leaf 95) (.pivot 6 (.leaf 41) (.leaf 37))) (.pivot 2 (.leaf 9) (.pivot 6 (.pivot 17 (.leaf 59) (.leaf 38)) (.leaf 40)))) (.leaf 47))) (.pivot 10 (.pivot 14 (.pivot 0 (.pivot 17 (.leaf 96) (.pivot 6 (.leaf 41) (.leaf 37))) (.pivot 2 (.leaf 9) (.pivot 6 (.pivot 17 (.leaf 46) (.leaf 38)) (.leaf 40)))) (.pivot 9 (.leaf 10) (.leaf 47))) (.leaf 73))) (.pivot 2 (.pivot 15 (.pivot 14 (.leaf 15) (.pivot 9 (.pivot 0 (.pivot 17 (.leaf 19) (.pivot 6 (.leaf 6) (.leaf 37))) (.pivot 6 (.pivot 17 (.leaf 59) (.leaf 48)) (.leaf 43))) (.leaf 47))) (.pivot 10 (.pivot 9 (.leaf 10) (.pivot 14 (.pivot 0 (.pivot 6 (.leaf 6) (.pivot 17 (.leaf 30) (.leaf 37))) (.pivot 6 (.pivot 17 (.leaf 46) (.leaf 48)) (.leaf 43))) (.leaf 47))) (.leaf 73))) (.leaf 0)))) (.pivot 9 (.pivot 1 (.pivot 2 (.leaf 9) (.pivot 0 (.pivot 15 (.pivot 17 (.leaf 95) (.pivot 6 (.leaf 41) (.leaf 37))) (.pivot 10 (.pivot 6 (.leaf 41) (.pivot 17 (.pivot 14 (.leaf 93) (.leaf 33)) (.leaf 37))) (.leaf 73))) (.pivot 6 (.pivot 15 (.pivot 17 (.leaf 59) (.leaf 38)) (.pivot 10 (.pivot 13 (.leaf 23) (.pivot 17 (.pivot 14 (.leaf 39) (.leaf 33)) (.leaf 38))) (.leaf 73))) (.leaf 40)))) (.pivot 2 (.pivot 0 (.pivot 15 (.pivot 17 (.leaf 19) (.pivot 6 (.leaf 6) (.leaf 37))) (.pivot 10 (.pivot 6 (.leaf 6) (.pivot 17 (.pivot 13 (.leaf 23) (.pivot 14 (.leaf 29) (.leaf 33))) (.leaf 37))) (.leaf 73))) (.pivot 6 (.pivot 15 (.pivot 17 (.leaf 59) (.leaf 48)) (.pivot 10 (.pivot 17 (.pivot 14 (.leaf 39) (.leaf 33)) (.leaf 48)) (.leaf 73))) (.leaf 43))) (.leaf 1))) (.leaf 25))) (.pivot 10 (.pivot 3 (.pivot 2 (.pivot 0 (.pivot 6 (.leaf 6) (.pivot 17 (.pivot 14 (.leaf 30) (.pivot 9 (.pivot 13 (.leaf 94) (.pivot 15 (.leaf 91) (.leaf 16))) (.leaf 194))) (.leaf 37))) (.pivot 1 (.leaf 9) (.pivot 6 (.pivot 14 (.pivot 17 (.leaf 46) (.leaf 48)) (.pivot 9 (.pivot 17 (.pivot 15 (.leaf 64) (.leaf 16)) (.leaf 48)) (.leaf 194))) (.leaf 43)))) (.pivot 1 (.pivot 0 (.pivot 14 (.pivot 17 (.leaf 96) (.pivot 6 (.leaf 41) (.leaf 37))) (.pivot 9 (.pivot 6 (.leaf 41) (.pivot 17 (.pivot 15 (.leaf 92) (.leaf 16)) (.leaf 37))) (.leaf 194))) (.pivot 6 (.pivot 14 (.pivot 17 (.leaf 46) (.leaf 38)) (.pivot 9 (.pivot 13 (.leaf 94) (.pivot 17 (.pivot 15 (.leaf 64) (.leaf 16)) (.leaf 38))) (.leaf 194))) (.leaf 40))) (.leaf 1))) (.pivot 9 (.pivot 2 (.pivot 15 (.pivot 14 (.leaf 66) (.leaf 33)) (.leaf 16)) (.pivot 1 (.pivot 15 (.pivot 14 (.leaf 66) (.leaf 33)) (.leaf 16)) (.leaf 1))) (.leaf 25))) (.leaf 75))) (.leaf 42)) (.leaf 175)) 256 593952 (by decide +kernel)
theorem forces_008059 : MaskForcesClause (m := 20) fixedMasks 256 593920 := by
  exact mask_tree_join 5 forces_008060 forces_008459
theorem forces_007171 : MaskForcesClause (m := 20) fixedMasks 256 528384 := by
  exact mask_tree_join 16 forces_007172 forces_008059
theorem forces_008728 : MaskForcesClause (m := 20) fixedMasks 0 528640 := by
  exact ColourTree.checkMasks_sound (.pivot 7 (.pivot 4 (.pivot 3 (.pivot 5 (.pivot 16 (.pivot 15 (.leaf 16) (.pivot 10 (.pivot 14 (.leaf 33) (.pivot 9 (.leaf 10) (.leaf 194))) (.leaf 73))) (.pivot 11 (.pivot 10 (.leaf 11) (.pivot 15 (.pivot 14 (.leaf 15) (.pivot 9 (.leaf 12) (.leaf 194))) (.leaf 73))) (.leaf 175))) (.pivot 11 (.pivot 16 (.pivot 15 (.pivot 9 (.leaf 121) (.pivot 14 (.leaf 15) (.leaf 194))) (.pivot 10 (.pivot 14 (.leaf 125) (.pivot 9 (.leaf 10) (.leaf 194))) (.leaf 73))) (.leaf 44)) (.leaf 173))) (.pivot 9 (.pivot 5 (.pivot 14 (.pivot 16 (.pivot 10 (.leaf 69) (.pivot 15 (.leaf 16) (.leaf 73))) (.pivot 11 (.pivot 15 (.leaf 14) (.pivot 10 (.leaf 11) (.leaf 73))) (.leaf 175))) (.leaf 163)) (.pivot 11 (.pivot 16 (.pivot 14 (.leaf 124) (.leaf 163)) (.leaf 44)) (.leaf 173))) (.leaf 97))) (.pivot 15 (.pivot 10 (.pivot 9 (.pivot 11 (.pivot 16 (.leaf 17) (.pivot 5 (.pivot 3 (.leaf 12) (.pivot 14 (.leaf 66) (.leaf 163))) (.leaf 44))) (.pivot 5 (.pivot 16 (.pivot 3 (.leaf 67) (.pivot 14 (.leaf 66) (.leaf 163))) (.leaf 175)) (.leaf 173))) (.pivot 3 (.pivot 14 (.pivot 5 (.pivot 16 (.leaf 33) (.pivot 11 (.leaf 132) (.leaf 175))) (.pivot 11 (.pivot 16 (.leaf 17) (.leaf 44)) (.leaf 173))) (.leaf 194)) (.leaf 97))) (.leaf 27)) (.leaf 180))) (.leaf 7)) 0 528640 (by decide +kernel)
theorem forces_007170 : MaskForcesClause (m := 20) fixedMasks 0 528384 := by
  exact mask_tree_join 8 forces_007171 forces_008728

#print axioms forces_008459
#print axioms forces_008059
#print axioms forces_007171
#print axioms forces_008728
#print axioms forces_007170

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_004418 : MaskForcesClause (m := 20) fixedMasks 0 4096 := by
  exact mask_tree_join 19 forces_004419 forces_007170
theorem forces_000000 : MaskForcesClause (m := 20) fixedMasks 0 0 := by
  exact mask_tree_join 12 forces_000001 forces_004418

#print axioms forces_004418
#print axioms forces_000000

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1408, 1984, 1984, 1536, 0, 0, 0, 0]

def facets : List Nat := [136, 144, 160, 257, 258, 260, 264, 272, 288, 513, 514, 516, 592, 608, 1025, 1026, 1028, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 544, 576, 1056, 1088], [136], [144], [257], [258], [514], [260], [513], [264], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528390, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786438, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨270533, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528581, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786629, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨325, ⟨[(3,7), (5,7), (3,8), (5,8)], [136]⟩⟩,
  .edge ⟨528768, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786816, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨390, ⟨[(4,7), (5,7), (4,8), (5,8)], [144]⟩⟩,
  .edge ⟨1560, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3120, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2600, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨10528, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨51760, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨49176, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨101376, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨108816, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164117, ⟨[(3,7), (5,7), (1,8), (5,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨107808, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196901, ⟨[(3,7), (5,7), (2,8), (5,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨199957, ⟨[(3,7), (5,7), (1,8), (5,8), (1,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨9488, ⟨[(1,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332328, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨594472, ⟨[(4,6), (5,6), (0,8), (2,8), (0,9), (4,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨5264, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨529680, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5398, ⟨[(4,7), (5,7), (1,8), (5,8), (1,9), (4,9)], [144]⟩⟩,
  .edge ⟨149269, ⟨[(3,7), (5,7), (1,8), (5,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨147725, ⟨[(3,7), (5,7), (0,8), (5,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨598568, ⟨[(0,8), (2,8), (0,9), (5,9), (2,10), (5,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4744, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨81960, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨5203, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [136]⟩⟩,
  .edge ⟨589990, ⟨[(4,7), (5,7), (2,8), (4,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨152067, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨655365, ⟨[(3,7), (5,7), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨149072, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589925, ⟨[(3,7), (5,7), (2,8), (3,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨195, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨594080, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨594019, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (2,10), (5,10)], [136]⟩⟩,
  .edge ⟨590112, ⟨[(2,8), (5,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨196771, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨147528, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨549376, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659459, ⟨[(4,6), (5,6), (3,7), (4,7), (3,10), (5,10)], [136]⟩⟩,
  .edge ⟨393219, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨283136, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨327779, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [136]⟩⟩,
  .edge ⟨335973, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨12485, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨401413, ⟨[(4,6), (5,6), (3,7), (5,7), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86688, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨209061, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (4,8), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786755, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨163920, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨398416, ⟨[(1,8), (3,8), (1,9), (4,9), (3,10), (4,10)], [258]⟩⟩,
  .edge ⟨13397, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (3,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨90912, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529493, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (3,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165448, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨300032, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨50688, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨99880, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨397896, ⟨[(0,8), (3,8), (0,9), (4,9), (3,10), (4,10)], [257]⟩⟩,
  .edge ⟨83504, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨12672, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨304128, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336944, ⟨[(4,6), (5,6), (1,8), (2,8), (1,9), (5,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨562176, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨103584, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨594992, ⟨[(4,6), (5,6), (1,8), (2,8), (1,9), (4,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨332848, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨270984, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨566272, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨599088, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295056, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨278664, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨270342, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨327974, ⟨[(4,7), (5,7), (2,8), (5,8), (2,10), (4,10)], [144]⟩⟩,
  .edge ⟨54408, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨86822, ⟨[(4,7), (5,7), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [144]⟩⟩,
  .edge ⟨4878, ⟨[(4,7), (5,7), (0,8), (5,8), (0,9), (4,9)], [144]⟩⟩,
  .edge ⟨271504, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13064, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨12611, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨209187, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (5,8), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165645, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨165515, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨149139, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨8968, ⟨[(0,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨163987, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147595, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨529160, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨286984, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9366, ⟨[(4,7), (5,7), (1,8), (4,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨303376, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨90790, ⟨[(4,7), (5,7), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨8846, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨107686, ⟨[(4,7), (5,7), (2,8), (4,8), (1,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨271443, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (3,8), (1,9), (5,9)], [136]⟩⟩,
  .edge ⟨107621, ⟨[(3,7), (5,7), (2,8), (3,8), (1,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9301, ⟨[(3,7), (5,7), (1,8), (3,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨173061, ⟨[(3,7), (5,7), (1,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨205877, ⟨[(3,7), (5,7), (1,8), (2,8), (1,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨8781, ⟨[(3,7), (5,7), (0,8), (3,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨205357, ⟨[(3,7), (5,7), (0,8), (2,8), (0,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528973, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4683, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [136]⟩⟩,
  .edge ⟨336160, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨156165, ⟨[(3,7), (5,7), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨90725, ⟨[(3,7), (5,7), (2,8), (3,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨286797, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (3,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨303189, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (3,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨278603, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [136]⟩⟩,
  .edge ⟨294995, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [136]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14437, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨100888, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6243, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [136]⟩⟩,
  .edge ⟨84480, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨85016, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨54542, ⟨[(4,7), (5,7), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [144]⟩⟩,
  .edge ⟨104592, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54038, ⟨[(4,7), (5,7), (1,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [144]⟩⟩,
  .edge ⟨53904, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨202944, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨333824, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨52264, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨270923, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (3,8), (0,9), (5,9)], [136]⟩⟩,
  .edge ⟨301104, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨199240, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299544, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨150112, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨283672, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨167008, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨284712, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨169152, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨202755, ⟨[(3,7), (4,7), (2,9), (4,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨203141, ⟨[(3,7), (5,7), (4,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [136]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168963, ⟨[(3,7), (4,7), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨169349, ⟨[(3,7), (5,7), (4,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨88200, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨199760, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨199827, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨167075, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨167205, ⟨[(3,7), (5,7), (2,8), (5,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨600064, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨567344, ⟨[(1,8), (2,8), (2,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨210949, ⟨[(4,6), (5,6), (3,7), (5,7), (2,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨561296, ⟨[(4,6), (5,6), (1,8), (4,8), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨544904, ⟨[(4,6), (5,6), (0,8), (4,8), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨152256, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨159885, ⟨[(4,6), (5,6), (3,7), (5,7), (0,8), (4,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨199437, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨199307, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [136]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨150309, ⟨[(3,7), (5,7), (2,8), (5,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨550952, ⟨[(0,8), (2,8), (2,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨150179, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨540936, ⟨[(0,8), (5,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨544843, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (3,8), (0,10), (5,10)], [136]⟩⟩,
  .edge ⟨272544, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨660040, ⟨[(4,6), (5,6), (0,8), (3,8), (0,9), (4,9), (3,10), (5,10)], [257]⟩⟩,
  .edge ⟨661600, ⟨[(4,6), (5,6), (2,8), (3,8), (2,9), (4,9), (3,10), (5,10)], [260]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨805664, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (2,9), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨854792, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (2,9), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨6438, ⟨[(4,7), (5,7), (2,8), (5,8), (2,9), (4,9)], [144]⟩⟩,
  .edge ⟨399456, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨399653, ⟨[(3,7), (5,7), (2,8), (5,8), (2,9), (4,9), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨530720, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨530533, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨595968, ⟨[(4,6), (5,6), (2,9), (4,9), (2,10), (5,10)], [516]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819472, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨819285, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (3,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨563248, ⟨[(4,6), (5,6), (1,8), (2,8), (2,9), (4,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨561688, ⟨[(4,6), (5,6), (0,8), (1,8), (0,9), (4,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨557328, ⟨[(1,8), (5,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557141, ⟨[(3,7), (5,7), (1,8), (3,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨561235, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (3,8), (1,10), (5,10)], [136]⟩⟩,
  .edge ⟨660560, ⟨[(4,6), (5,6), (1,8), (3,8), (1,9), (4,9), (3,10), (5,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨545816, ⟨[(4,6), (5,6), (0,8), (1,8), (1,9), (4,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨540749, ⟨[(3,7), (5,7), (0,8), (3,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨211264, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨177472, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨96520, ⟨[(4,6), (5,6), (0,8), (5,8), (2,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨62728, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨160576, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨160011, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨62224, ⟨[(4,6), (5,6), (1,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨176403, ⟨[(4,6), (5,6), (3,7), (4,7), (1,8), (5,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨545280, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BFCZAaDnABuRAAFPAAAOAAtJAAIfAAFoAAKVAAA2AAaTAANHAADCAAPdAAGEAAVLAASXAAFaAAUhAABYAAAiAAZhAAYXAAFeAAEIAABCAAkXAAdLAAFaAAfhAAFeAAjHAAidAAFGAACEAACGAAshAAnLAABYAArHAAqdAAFGAACEAAAYAAAiABHHAAwTAADCAA4LAAzXAAFaAA1hAABYAA3dAAFGAAD4AA6dAAFGABChAA9XAAFeABBfABAVAACSAAAWAAAcABGVABFfAACSAAAgAACKABZLABKXAAFaABMhAABYABUfABPVAACSABTdABSTAAGEAAAUAAD6ABYTABXdAAGEAAAeAADyABlhABcXAAFeABkVABffAACSABjdABiTAAGEAAAYAAAeAAAWABtfABoVAACSABsdABrTAAGEAAAUAABCAAAgAMMhAF9LAByXAAFeAB0PAABUADGJAB3VAACWACHHAB6TAAAyACCFAB9DAAACAB_fAAAgACBdAABCAACEACEfAAAgACGdAABCAACEACpFACKDAAACACaBACNNAABQACXdACQTAAGEACWbACTjAABMACVfAAAgAACAAAC8ACZjAABMAABcACkdACdTAAGEACjNACgjAABKACifAAAgAAC4AABSACojACnNAABKAABSAADAAC5BAC4DACtNAABWAC1dACwTAAGEACyjAABgAC0fAAAgAACAAC3jAABgAABcAAASADFNAC8jAABKADEdAC_TAAGEADDbADCfAAAgAAC2AAC8AAA8AAAMAEMHADJTAAAyADrDADMFAAACADaBADPNAABWADXfADSVAACSADUjAABgADWdAABCAABOADZjAABgAAB2ADmfADdVAACSADlNADgjAABKADkbADjdAABCAAA6AAAuAAAMADqjADpNAABKAAAMAAAmAELFAD8BADvNAABQAD5fADyVAACSAD4bAD1jAABMAD3dAABCAABOAAAuAD7jAABMAAB2AEGfAD_VAACSAEFNAECjAABKAEEdAABCAAC6AABSAEKjAEJNAABKAABSAAC-AAASAFWbAExDAEQFAAAAAEifAETVAACSAEhTAEWdAABeAEcBAEZNAABWAEbjAABgAABcAEgNAEfjAABKAAA8AAAMAAAUAEwdAElTAABeAErBAEoNAABWAEqjAABgAAB2AEvjAEuNAABKAAAMAAAmAAAeAFFfAE0VAACSAE4dAE3TAABeAAAUAFABAE_FAE8NAABQAE-jAABMAABcAAASAFEjAFDNAABKAABSAADAAFVdAFITAABeAFQBAFPFAFMNAABQAFOjAABMAAB2AAASAFUjAFTNAABKAABSAAC-AAAeAF4lAFtDAFiBAFbjAABgAFdNAABWAFhTAFgdAABkAABcAAC8AFkFAAACAFsTAFndAABkAFrfAFqVAACCAAAuAAAeAAC8AF3TAFwdAABkAF2FAF1fAF0VAACCAAAuAAAeAAASAAC8AF8fAF7VAACSAAAuAACgAF_XAAFeAI_VAGCfAACSAHkJAG1HAGGdAAFwAGgFAGTNAGKBAAB-AGMDAAACAGOjAAFuAGQPAAA0AGSTAAAUAAFEAGVDAAACAGXPAAA0AGfBAGebAGbjAABMAGdTAAAUAAESAAAaAABSAGiPAAA0AGsNAGljAAFuAGrDAGoBAABEAGqTAAAUAAFAAAASAG0BAGzDAGwjAABgAGyTAAAUAAESAAASAAAMAHjbAHOFAG5DAAAAAHDBAG8NAAB6AHCTAG_dAABeAHBjAABMAABcAAAYAHFPAAA0AHJdAHITAABeAAAYAHNjAHMNAAFuAABSAADAAHiTAHRdAABeAHTPAAA0AHbNAHWjAAFuAHaBAHZDAABEAAASAAA8AHhBAHgDAHfjAABgAABcAAASAAAMAAAYAAAaAIOTAHndAAGEAINHAH6FAH5bAHsDAAAAAHyBAHvNAADaAHxjAABMAAB2AH0PAABAAH4NAH3jAAFMAAC-AABSAAAaAH8PAABAAIMlAIFjAIANAACIAIEBAIDDAABgAAASAAAMAILBAIKDAIJNAADgAAB2AAASAAAmAACgAAAeAI-bAIrFAISDAAAAAIeBAIbNAIWPAAAIAIaHAIZdAAFyAAAcAAAYAIdjAABMAAB2AIqdAIjPAIiHAAE2AAAYAIpNAIojAInHAABcAAAYAAC-AABSAAAcAI9dAI8HAIvPAAE2AI3BAI2DAIzNAAFIAI1jAABgAAB2AAASAI7NAI6jAABcAAAmAAAMAAAYAAAcAAAaAKhTAKgbAJDdAABeAJ1FAJGDAAAAAJcHAJRBAJKNAADaAJQJAJNfAAFmAJPjAABMAAEWAAAWAJTPAABAAJbJAJWfAAFmAJajAJZNAAFMAABSAAEqAAAWAJoBAJlNAJgPAAAIAJkJAJjfAAFqAAEIAAAWAJnjAABMAABcAJ0fAJtPAJsJAAE0AAAWAJzNAJyjAJxJAAB2AAAWAADAAABSAAEIAKNHAJ4PAABAAKMJAKDNAJ8fAAFmAJ-jAAFMAKCBAKBDAADgAAASAAEsAKFfAAFmAKLBAKKDAKJjAABgAAEWAAASAAAMAAAWAKffAKeJAKRPAAE0AKZBAKYDAKVNAAFsAKXjAABgAABcAAASAKdNAKcjAAB2AAA8AAAMAAAWAAEIAAAaAMLbALWFAKlDAAAAAK9BAKyNAKpPAAAIAKxJAKsfAAFqAKwHAKvdAAFyAACEAAAYAAAWAK0jAABMAK8dAK7HAK6JAK5fAAAeAAEWAAAWAAAYAAESALVHALKdALBPAAE2ALJJALINALFjAABcALHfAAAeAAEqAABSAAAWALUJALTfALOPAAE0ALSjALRNAAB2AABSAAFEAACEAAAWAAAYAMKHALvdALaPAAE2ALuDALlBALeNAAFIALgjAABgALkJALjfAAAeAAEWAAAWALtJALsNALpfAAAeALrjAABcAAEsAAAMAAAWAAASAL9jAL8JAL7fAL0PAAE0AL6DAL3BAABgAL5NAAB2AAAMAAASAACEAAAWAMJBAMIJAMHfAMCPAAE0AMGDAMFNAAFsAAESAAASAACEAAAWAAFAAAAYAAAaARUfAMPVAACSAODJAMSPAAE0ANcLAMVXAAFkAM1TAMYHAAFmAMadAAGEAMoDAMdFAAACAMjBAMgNAAFsAMijAABgAABcAMnNAMmjAAB2AAA8AAAMAMwBAMvFAMsNAAFqAMujAABMAABcAAASAM0NAMzjAAB2AADAAABSANLFAM4DAAACANCBAM7NAAFqAM_HAM-dAAAeAAD4ANBjAABMAAEOANGHANFdAAAeAAD4ANKjANJNAAB2AABSAAE-ANPHANOdAAAeAAD4ANXBANWDANTNAAFsANVjAABgAAEOAAASANbjANaNAAB2AAAMAAE8AOClANjTANgHAAEQANidAABkAABCAN1FANmDAAACANsBANpNAAFiANrjAABMAABKAN0jANxHANwNAAB2AABSANzNAAB2AABSAABaAN9BAN8DAN5NAADuAN7jAABgAABKAAASAOBjAOANAAB2AAAMAAAqAABqARTbAPkFAOHDAAAAAOldAOKTAABeAOkHAOVBAOONAAFyAOQjAABMAOULAOTXAAFCAAEmAABKAOXPAAE2AOfLAOaXAAFCAOejAOdNAABcAABSAAEoAOjjAOiNAABcAABSAABaAAAUAPBBAO2NAOpPAAAIAOxHAOsTAADaAOwLAOvXAADwAAD4AACKAO1LAO0XAADwAAD6AABCAO4jAABMAPAHAO_TAO-LAO9XAAAYAAEmAABKAABOAABcAPZHAPOTAPFPAABAAPJjAPINAAFMAABSAPNLAPMXAAAYAAEoAABaAPYLAPXXAPSPAAD0APWjAPVNAAFOAABSAAC6AAD4AACKAPjLAPiXAPdPAAD0APhjAPgNAAFOAABSAADAAAD6AABCAQKdAPnTAABeAQJHAP6LAPrXAAFCAPtPAAE2AP1BAP0DAPxNAAFIAPzjAABgAAEmAAASAP5jAP4NAABcAAAMAAAsAP8PAAE2AQIDAQDBAQANAAFIAQCjAABgAABKAQHjAQGNAABcAAAMAAAqAAASAAAUARALAQpXAQOPAAD0AQaNAQRjAAFOAQVBAQUDAAD2AAASAQZHAQYTAAAYAAA6AAA8AQoBAQjHAQiDAQfjAABgAQhTAAAYAABOAAASAQnjAQmDAABgAAASAABcAAAMAQ_HAQ-TAQ1NAQujAAFMAQ0BAQxDAADgAQzPAABAAAASAAAsAQ3PAABAAQ9BAQ8DAQ7jAABgAAEmAAASAAAMAAD4AAD6ARSHARRTAREPAABAARQDARLjARIBAABgARKNAAFMAAAMARPBARONAADgAABKAAAqAAASAACKAABCAAAuAXULAUjXASWNARfBARaFAAFcARcDAAD2ARePAAD0AAASARhjAAFOARjPAAD0ASPJAR8HARvdARoTAAAYARqVAAAWARsbAAFCARulAAEYAACOARxVAAAWAR3FAR0DAAACAR2TAAAYAACEAR7bAR6TAAAYAACEAADWASGFAR_DAAACASFdASCTAAGEASEVAAAWAAC4AADAASOdASJTAAGEASNbASMVAAAWAAC2AAC8AAA8ASVlASUFASTDAAACAAC-AAAmAACgATYHASZPAAD0ATDJASydASdTAAAYASfVAAAWASpFASiDAAACASoBASlbAAFCASnlAAEYAACOAABSASxBASwDAStlAAEYASvbAAFCAACOAAASAAAMAS6FAS1DAAACAS3VAAAWAS5TAAAYAACEATCBAS9VAAAWATBDATATAAAYAACEAAASAAAMATXlATOFATHDAAACATJdAAEYATNjATMBAABMAABSAAB2ATWBATRdAAEYATVDATUjAABgAAB2AAASAAAMAACgAUEJATbPAAD0ATvFATeDAAACATqdAThTAAGEATpBATobATljAABMATnVAAAWAACAAAC8AABSATuBATtjAABMAABcAABSAUDBAT6TATzdAAGEAT5lAT4DAT3jAABgAABcAAASAACiAUCbAT9VAAAWAUBjAUADAABgAAASAACAAAC8AAAMAUcbAUbdAUITAABeAUSFAULDAAAAAUNPAAD0AURBAUQjAABMAAB2AABSAUUPAAD0AUaBAUZjAUYDAABgAAASAAB2AAAMAAAeAUilAUhTAUgdAABkAAAeAAC8AADIAWBJAWAVAVLTAUodAAGEAUqHAAAUAU8FAUtDAAACAU1NAUwBAAB-AUyjAAFuAU0PAAA0AADAAU3PAAA0AU7BAU6jAABMAABcAABSAU-PAAA0AVGBAVFDAVCjAABgAVENAABEAABcAAASAVKNAVJjAAFuAAA8AAAMAVlFAVODAAACAVaNAVRBAAB-AVZdAVUHAAFwAVWjAAFuAVYPAAA0AAE-AAD4AVeHAVddAAFwAAD4AVkjAVhBAABMAVjPAAA0AABSAAEOAVpHAVodAAFwAAD4AV1jAVsNAAFuAV0bAVvPAAA0AVzBAVyDAABgAAASAAAMAAC8AV_BAV4PAAA0AV-bAV9NAV8DAABEAAASAAEOAAC8AAE8AAAiAWrTAWqbAWFdAABeAWpHAWYFAWJDAAAAAWRNAWMBAADaAWOPAABAAWQjAAFMAAC-AWTPAABAAWXBAWWjAABMAAB2AABSAWaPAABAAWijAWdNAAFMAWhBAWgDAABgAAASAAAMAWoBAWnNAWmDAADgAAASAAB2AAAmAAAeAAAkAXTHAXSbAXBFAWwDAAAAAW4BAW3dAW0NAAFyAW2jAABMAAB2AAD4AXAdAW7PAAE2AW_jAW-NAABcAABSAAC-AAD4AXRdAXEPAAE2AXMBAXLDAXINAAFIAXKjAABgAAB2AAASAXQjAXPNAABcAAAMAAAmAAD4AAAkAADyAZwbAYhdAXYTAABeAX-FAXbDAAAAAX9JAXuVAXnNAXgBAAB6AXiHAAFwAXkPAAA0AXmjAAFuAABaAXpPAAA0AXtBAXsjAABMAABKAABSAX8HAX1BAXyNAAFyAX0jAABMAABKAX3PAAE2AX7jAX6NAABcAABSAABaAACGAAAgAYgJAYPVAYCPAAA0AYODAYJNAYGBAABEAYIjAAFuAAAqAYNjAYMBAABgAAAMAABKAAASAYfHAYSPAAE2AYeDAYZBAYWNAAFIAYYjAABgAABKAYdjAYcNAABcAAAMAAAqAAASAACGAAAgAZvJAZKFAYlDAAAAAY9NAYuBAYpVAAB6AYtHAYsTAADaAACEAABCAY0VAYxPAAA0AYzjAAFuAABaAY8HAY7TAY4PAABAAY6jAAFMAABaAACEAABCAZJHAZEPAZBTAABAAZDVAAA0AACEAZIBAZHjAABMAABKAABSAABCAZuHAZdTAZOPAABAAZWNAZRjAAFMAZVDAZUBAADgAAAqAAASAZcBAZbDAZajAABgAABKAAASAAAMAZtVAZgPAAA0AZsDAZnjAZkBAABgAZmNAAFuAAAMAZrBAZqNAABEAABKAAAqAAASAACEAABCAAAgAaClAaBVAZ6dAZ3HAZ2JAAEUAAAgAZ5TAABkAAC8AaATAZ_JAZ-HAAAUAABCAAAgAAB8AAAoAADiA3ZbAlIRAb1lAaIPAACMAa2HAaLTAACwAaNdAADEAadVAaQfAACCAaSJAAAuAaYLAaVhAADiAaXXAAAaAAD4AachAabXAAEGAAAcAAAgAatXAagLAAAaAaihAAEGAasJAapDAamFAAAAAaofAADIAACEAarfAADIAACEAACKAa1hAawLAADiAa0JAazfAADIAACEAAAWAAD4AbOLAa5hAADiAa7XAAAaAbFVAa-fAACCAbAJAAAuAbEdAbDTAABkAADyAAAeAbJJAbIfAADIAAAiAbNTAbMdAABkAAD6AAAUAbcfAbRVAACCAbTJAADIAbbTAbWdAABkAbahAbZXAAEGAAAWAABCAAAUAbshAbfXAAEGAbnVAbiJAAAuAbmdAblTAABkAAAYAAAeAbrdAbqTAABkAAAYAAEIAb0JAbvVAAAuAbzTAbydAABkAABCAACGAAAgAb3PAACMAihBAfYFAb7NAAAMAdXjAcmHAb_TAACwAcRfAcCVAADWAcKhAcFLAAAqAcHJAAAmAcJXAAEyAAAWAcMdAAA8AcQLAcPXAAAaAAD4AABqAcfhAcUXAAEyAcWLAAAqAceJAcZDAAAAAcbVAAAuAcddAAA8AACEAACgAchdAAA8AclJAckVAAAuAACEAACgAdCJAc3LAcqhAAAqAcsVAAAuAc2dAcvTAADkAcxDAAAAAczXAAAaAc1fAAAmAAAiAACiAc5fAAAmAdBdAc8TAADkAdAhAc_XAAEyAAAYAABqAACiAdOLAdFhAAAqAdNdAdITAADkAdMfAdLVAADWAAAUAACgAACiAdWdAdRTAADkAdVfAdUVAADWAAAUAACgAACiAeXHAdaTAACwAd6JAdrLAdeVAAAuAdgXAAAaAdmdAdjfAAAeAdlhAABCAAAiAdqfAdphAAAgAAD4AACEAd5hAduVAAAuAd0XAdxdAAF4AdzfAAAkAACEAd4dAd3fAAAeAAEWAAESAABKAeWfAeJLAd-XAAAaAeEVAeBdAAF6AeDhAAAoAAD4AeIdAeHhAABCAAEmAABOAeVhAeQVAeNdAAF6AePXAAAiAAESAeUXAeTdAAF4AABOAAAWAABKAAB2AfXdAe6JAerLAecVAAAuAekTAefXAAAaAehfAAGAAejhAAB8AAAiAemXAAAaAeqfAephAAAgAAEOAACAAe5hAeuVAAAuAe0TAexfAAGAAezXAAD4AAEWAe4XAe3fAAAkAACAAAAYAABKAfWfAfJLAe-XAAAaAfETAfBhAAB8AfDVAACEAAEmAfIVAfHhAAAoAAEOAAAUAfVhAfQTAfNVAACEAfPXAAD4AAAWAfUVAfTXAAAiAAAYAAAUAABKAAB2AABcAigDAg3HAfcTAACwAgifAfxjAfohAfhVAAEgAfjLAAC0AflJAAGCAfnXAAEcAAAWAfqVAAEgAfsdAAF-AfwLAfvXAAAaAAD4AABqAgHLAf0XAAAaAf-dAf3JAAAeAf5VAAF6Af7NAACyAf9hAABCAAEmAgGhAgBJAAAgAgDNAACyAgFVAAAoAABOAAD4AghhAgSJAgLVAAAuAgNXAAAkAgPNAACyAgRdAAAeAAESAgaVAgVXAAAiAgXNAACyAgZdAAF6AAESAgcNAACyAggXAgfdAAF4AABOAAAWAABqAg2JAglVAAAuAg1dAgwhAgpjAAF-AgrLAABCAgtNAACyAgvXAAF4AAEWAg0LAgzXAAAaAAAiAABqAACEAACgAhvJAhULAg7NAACyAhTdAhIfAg_hAAAgAhBTAAGAAhDVAAAuAhFXAAAaAhHjAAGCAAEOAhKXAAAaAhMVAAAuAhShAhPTAAB8AhRjAAC0AACAAAAiAACiAhWNAACyAhudAhthAhefAhbTAAGAAhdXAAAkAAAYAhmTAhhXAAD4AhjVAAAuAhljAABIAAEWAhoVAAAuAhsXAhrjAAEcAACAAAAYAABqAACiAiLLAhyNAACyAiKdAiJfAh6hAh3TAAB8Ah5VAAAoAAAUAiCTAh9VAACEAh_XAAAaAiBjAABIAAEmAiIVAiFXAAAaAiHjAAEgAAEOAAAUAACgAACiAifdAiefAiXTAiQjAABIAiWhAiTVAACEAiVXAAD4AAAWAABqAidVAichAibXAAAiAAAYAABqAAAUAACgAACiAAAEAj3DAikFAAAAAj2NAj1jAjKHAipTAACwAi7fAi0hAitVAAF2AivJAAB2AixLAABKAizXAAF0AAAWAi2dAABcAi6LAi5XAAAaAAD4AABqAjDhAi-dAABcAjCJAjBVAAAuAACEAACgAjJJAjGVAAAuAjIdAABcAACEAACgAjiJAjZLAjOVAAAuAjQhAABKAjYdAjTTAAF8AjVXAAAaAjXfAAB2AAAiAACiAjhdAjcTAAF8AjghAjfXAAF0AAAYAABqAACiAjsLAjrdAjmTAAF8AjqfAjpVAAF2AAAUAACgAACiAj0dAjvTAAF8AjzfAjyVAAF2AAAUAACgAACiAABMAAAKAlHNAlGjAkdHAj8TAACwAkOhAkHfAkAVAAF2AkCJAAB2AkELAABKAkGXAAF0AAAWAkJdAABcAkNJAkMVAAAuAACEAACgAkWfAkRdAABcAkVLAkUXAAAaAAD4AABqAkcLAkZXAAAaAkbdAABcAAD4AABqAk1LAksJAkhVAAAuAkjhAABKAkrdAkmTAAF8AkoXAAAaAkqfAAB2AAAiAACiAk0dAkvTAAF8AkzfAkyVAAF2AAAUAACgAACiAlFhAk-JAk5XAAF0Ak9dAk8TAAF8AAAYAACiAlAXAAF0AlEdAlDTAAF8AAAYAACiAABqAABiAABSAvolAmbPAluJAlNVAAA0AldHAlQTAABAAlYLAlTXAAD0AlVdAACiAlXhAABqAAD4AladAACiAlcfAACgAACEAllLAlgXAAD0AlihAABqAlkfAACgAAAiAltdAlshAlpTAABkAlrXAAEGAAAYAABYAAFGAmGHAlxTAABAAl9LAl0XAAD0Al8fAl3VAACCAl5dAACiAl7hAABqAAD4AAFoAmFfAmAVAACCAmEhAmDXAAEGAAAWAABYAAFoAmSLAmRfAmKVAACCAmMXAAD0AmQdAmPTAABkAAAUAAFGAAFoAmafAmVVAACCAmZdAmYTAABkAAAUAAFGAAFoArhFAmeDAAAAAoqfAmhVAACCAoLLAnyHAm5TAmmXAAAYAmwNAmpBAADaAmrJAAEQAmthAAAwAmvjAACIAAEoAmyhAAAwAm0JAAEQAm4BAm3jAABuAAEmAABSAnXNAnEXAm9BAADwAm_JAAEMAnBdAAEYAnDjAAFWAAC6AnOdAnHBAADoAnJJAAAeAnLhAABCAnNjAABcAAEoAnWhAnRBAABoAnTJAAAgAnVjAABKAAC6AAD4AnjdAnaXAAEYAncJAAAeAniBAnfhAABCAnhjAABuAAEmAABSAnxBAnqXAnnJAAEMAnpjAABuAABOAnwhAntJAAAgAnvjAABuAABOAAD4AABSAoKdAn1TAABkAoJJAoANAn5BAADqAn7XAAEMAn9hAAAgAn_jAAB2AAE-AoCXAAEMAoIBAoFhAAAgAoHjAABuAAEOAABSAAAUAAFGAophAoOXAAEGAokHAojJAoaNAoTBAADqAoVTAAEQAoXdAAAeAoZjAAB2AAFEAocTAAEQAoiBAofdAAAeAohjAABuAAESAABSAAAWAooTAondAABkAAFGAAAYAABYArgJAqDVApWLAovhAACQApDNAoyBAAB6Ao6HAo1TAAAUAo3XAAAWAo5dAAEUAAD4ApCdAo9jAAB4Ao_TAABkApBXAAAWAAE-AAFGApLHApGTAAAUApIXAAAWApKdAAEUAAD4ApVdApUBApPTAABkApRXAAAWApTjAABuAAEOAABSAAFGApuNApZBAAB6AplHApcjAAB4ApkhApfdAAEUAphTAAAUApjXAAEGAAFEAABYAptdApshAppTAABkAprXAAEGAAAYAABYAAFGAqChAp3dApyTAABkAp0XAAEGAp2HAAEUAAAYAqBHAqABAp7XAAEGAp9TAAAUAp_jAABuAAESAABSAAFGAABYArBhAqsdAqHTAABkAqZBAqKXAAEGAqSHAqNNAADoAqPLAABCAqRjAABuAAEWAqYLAqVNAABoAqXjAABuAACAAAAYAqjHAqcLAABCAqiNAqfXAAEGAqhjAABcAAEqAABSAqrjAqqNAqnLAABKAqpXAAEGAAAYAABSAAC4ArAHAq_TAqwLAAAwAq4BAqzjAABuAq1NAADaAq3XAAEGAAEWAq-NAq7XAAEGAq9jAACIAAEqAABSAACEAAFGArfLArYdArXXArONArHHAAEYArJjAAFWArLBAADwArNTAABkAAC4ArQTAABkArWBArTHAAEYArVjAABuAACAAABSAAAiAreHArdTArcXAAAYAAAiAACEAAFGAABYAAFoAujBAuiDAtBfArmVAACCAssHAr5NArqTAADgAryLArtXAAD2ArvdAADsArxhAABmAAD4Ar0JAADuAr4hAr3XAAEGAAAWAABYAsfLAsGTAr9XAAAYAr_dAABkAsBJAAEQAsDhAAAwAsFjAABiAAEmAsQXAsJhAAEGAsLJAAEMAsNdAAEYAsPjAABiAABOAsYdAsTJAAAeAsVhAABCAsXjAABiAAEmAsehAsbJAAAgAsdjAABiAABOAAD4AsrhAsiXAAEGAsqJAslTAAEQAsndAAAeAspjAABiAAESAAAWAABYAtAdAsvTAABkAs_JAs6LAszNAADuAs1XAAEMAs3hAAAgAs5jAABiAAEOAs-hAs9XAAEGAAAYAABYAAAUAAFGAuhJAtuVAtFNAABEAtZhAtILAACQAtQdAtLTAABkAtNXAAEGAtPHAAEUAAAYAtYHAtTXAAEGAtVTAAAUAtXjAABiAAESAAFGAtldAtkLAtdHAAEUAtfTAABkAthXAAAWAtjjAABiAAEOAABYAttHAtsLAtpTAAAUAtrXAAAWAAD4AABYAAFGAuOdAtxTAABkAuDhAt0XAAEGAt8HAt3NAADsAt5LAABCAt7jAABiAAEWAuCLAt_NAABmAuBjAABiAACAAAAYAuNLAuMXAuHNAAD2AuJHAAEYAuLjAABiAACAAAAiAABYAugHAufTAuSNAADgAuahAuVXAAEGAuXLAAAwAuZjAABiAAEWAueLAudXAAAYAAAiAABYAACEAAFGAAFoAAASAvnjAvmNAvJLAuwJAupVAAB4AurXAAFWAutfAAB2AuvhAABKAAAiAu-HAuzTAACIAu1XAAFWAu9fAu4VAACCAu6dAABcAu8hAABKAAD4AAFoAvIfAvBVAACCAvDXAAFWAvHdAvGTAABkAAAUAAFGAAFoAvlhAvQVAvNfAACCAvPJAAB4AAFoAvcHAvTTAACIAvZJAvWdAABcAvYfAAB2AACEAvbXAAEGAAAWAveXAAEGAvkJAvjdAviTAABkAAAYAAFGAAAWAABYAAAMAABMA3YPA0JBAxyJAvtVAAA0AxfhAxIdAwJTAvyLAABwAv0HAABAAv6jAv3DAABIAv5FAADkAAAEAv8XAAD4AwCDAv_NAABSAwBfAAECAAEWAwIFAwFNAABsAwHfAAECAAEWAAAEAwbjAwSDAwNLAABaAwPHAADAAwRXAAEcAAAYAwaFAwVLAAByAwXHAAE6AwZXAAEyAAAYAAAEAwtLAweXAAD0AwgHAABCAwmDAwjNAABSAwlfAAAgAACAAwsFAwpNAABsAwrfAAAgAACAAAAEAw9HAwwXAAEkAw2DAwzNAABSAw1fAAAeAAEWAw8FAw5NAABsAw7fAAAeAAEWAAAEAxDNAxADAABSAxCFAABsAAAEAxHXAxGfAAD-AACAAAAYAxWXAxPjAxMDAAEcAxOFAAEyAAAEAxVHAxSTAABAAxUfAAD-AACEAAFGAxeHAxZTAABAAxdLAxcfAAAgAACEAAFQAAFGAxxLAxiXAAD0AxqTAxlHAABAAxpdAxofAAECAAAiAAFGAxwdAxvHAxufAAAeAAAiAAFSAAD4AABYA0IfAzRLAykHAx3TAABAAx5XAAD0AyPhAyAjAx9FAAByAx_DAABaAAAEAyCVAACUAyIDAyFNAABSAyHdAABCAABOAyOFAyLNAABsAyNdAABCAABOAAAEAyjdAyWjAyTDAADAAyVFAAE6AAAEAycDAyZNAABSAybVAACoAAEmAyiFAyfNAABsAyhVAACoAAEmAAAEAAD4AymXAAD0Ay6hAyvFAyqVAACUAyudAytTAABwAAAUAAFGAy5DAyyjAABaAy4dAy1TAABwAy3VAACUAAAUAAFGAAAEAzQTAzPdAzCjAy_DAABIAzBFAADkAAAEAzIDAzFNAABSAzHVAACEAAEmAzOFAzLNAABsAzNVAACEAAEmAAAEAAFGAAFSAzxHAzUTAABAAzwhAzrXAzcjAzZDAAEcAzbFAAEyAAAEAzeVAAAiAzkDAzhNAABSAzjdAAEkAABOAzqFAznNAABsAzpdAAEkAABOAAAEAzvdAzuVAACoAAAWAAFQAABYA0HhA0AXAz5jAz2DAAEcAz4FAAEyAAAEAz_dAz8TAAD4Az-VAAAiAAAUAAFGA0GTA0FdA0EVAACEAAAWAAFGAAAYAABYAAFgA2PFA0MDAAAAA1SJA0zHA0QTAABAA0ohA0ZXA0UVAAA0A0WdAAEkA0YfAAD-AACEA0hdA0cfAAAeA0gNA0fjAABcAABiAAB0A0nLA0kfAAAgA0mVAAA0AACEAAFQA0yLA0rVAAA0A0tXAAD0A0xdA0wfAAAeAAAiAAD4AABYA1RdA1GLA03XAAD0A0_hA06TAABwA0-NA09jAABKAABiAAB0A1FTA1CVAAA0A1EfAAECAAAiAAFSA1QhA1PNA1OjA1LTAAE4A1NXAAEEAAAYAABiAAB0AABYAAFGA2OfA1vHA1iLA1XTAABAA1ZXAAD0A1hNA1gjA1ddAABcA1fhAABKAAD4AABiAAB0A1uNA1tjA1mVAAEaA1oTAABAA1sXA1rhAAEEAABYAAAWAABiAAB0A2NdA2ALA15TA10hAABwA14NA13jAAE4AABiAAB0A1_VA18XAAD0A1-hAACUAAFSAAAUA2MhA2HTA2EVAACEA2GXAAD4AAAWA2LVA2KXAAAiAAAYAAAUAABYAAFGAAFgA3XNA3WjA23fA2ihA2VXAAEEA2XLAABKA2ddA2aTAAE4A2cHAABcAAAYA2hHA2gTAABAAAFQAAFGA2udA2lTAAE4A2nHAABcA2tLA2qVAAEaA2sJAAB2AAAUAABYA22LA2xXAAD0A21HA20TAABAAAD4AAFGAABYA3VJA3KhA27XAAEEA3DdA2-TAAE4A3AHAABcA3CLAABKAAAYA3JHA3GTAABAA3ILAABKAAFQAAFGA3ULA3NXAAD0A3RTA3QVAAA0AAAiA3TVAAA0AAAiAABYAAFgAABMAAAMAAAQA8BlA5mhA5FLA3eXAAEGA4QTA3hHAAAwA3jdAABkA4LfA3mJAAAgA3oVAACCA4KRA37FA3sDAACmA30NA3vBAAAMA3xPAABqA3zjAABKAADAA32PAABqA36BA35jAAAqAABcAABSA4FBA4CDA3_NAABmA4BjAABiAABcA4EPAABqAADGA4JNA4IjAABKAABMAADUAAAuA4PJA4OVAACYAACcAAAeA48VA4TJAACYA4VfAACCA47dA4YHAABCA46RA4rFA4cDAACmA4kNA4fBAAAMA4hPAABqA4jjAABKAAC-A4mPAABqA4qBA4pjAAAqAAB2AABSA41BA4yDA4vNAABmA4xjAABiAAB2A40PAABqAADMA45NA44jAABKAABMAADaAAC8AABeA5EdA4_HAABCA5DJA5CfAAAgAACcAAAUAABeA5HXAAEGA5XfA5SHA5PJA5MdAAAeA5OTAAEQAABeA5RVAACCAAAWA5WTA5VdAABkAAFCAAAYA5lJA5kVA5fHA5cTAAAUA5edAAEUAABeA5jdA5iTAABkAAAYAAFCAACcAAEwA7eLA7dXA6efA5rJAAEMA5tVAACCA6ZTA5wHAAAYA5ydAABkA6YRA6FFA52DAAFUA5-NA55BAAAMA57PAAD0A59jAAFWAADAA6APAAD0A6EBA6DjAAFYAABcAABSA6PNA6IPAAD0A6ODA6LBAAD2A6NjAAFWAABMAADGA6XBA6SPAAD0A6WDA6VjAABiAABcAADGAADUAAAuA6dHA6cdAAEYAABeAAAUA7UdA6hHAAEYA7TVA6kJAAAWA68jA6nTAABkA67RA6yFA6rBAAFYA6tDAAFUA6vNAAFWA6xPAAD0AABSA60NAAFWA66BA63DAABiA65PAAD0AADMAADaAAC8A7SRA7HFA7ADAAFUA7GNA7DBAAAMA7FPAAD0AAC-AAB2A7RBA7QNA7LDAAD2A7NPAAD0A7PTAABkAADMAAB2AABMAAFoAACcA7cTA7XHAAAYA7bJA7aVAAAWAACcAAAeAABeAAEuA7yVA7pTA7ifAACCA7oJA7lHAAAUA7ndAABkAABCAAAgA7xHA7wdA7tJAAEUA7vfAACCAAAgAABeAAA-A8AJA7_fA76TA73HAAEQA75dAABkAABCA7-HA79dAAAeAABeAAA-AACcAACeBAfPA-2fA9thA8mdA8PTA8IVAACEA8KXAAD4A8MJAAECA8OLAABwAAAWA8ZHA8SVAACoA8UJAAAeA8WLAABCA8YXAAEkAAAWA8fVA8cXAAAiA8eLAACUAAAYA8lJA8iLAAAgA8kXAAD-AAAYAAAUA8qHA8pTAABAAABeA9sRA9PFA8-XA81jA8wBAAEeA8yNAAEEA80DAAASAADsA83DAAASA85JAAD-A89NA88BAAAMAABiAABcA9OLA9HjA9CBAAAqA9ENAABKA9GDAAASAADsA9JDAAASA9NNA9MBAAAMAABiAABcAAFCA9jBA9iDA9XjA9UXAAEcA9WLAABaAAFCA9dLA9aJAAAgA9cNAABSAABcA9hXA9gNAABSAABcAAFCAAAEA9rNA9qjA9nXAAEEA9pLAABKAAFCAABMAADoAADEA9xLA9wXAAD0AAEuA-1RA-MFA9_VA96HA93TAABAA95dAACoAABeA9-dA99TAACEAAA-AABCA-LJA-GTA-DdAAECA-FHAABAAABCA-KHA-JdAAAeAABeAAA-AACQA-sBA-rDA-cVA-XTA-SjAAEgA-UHAABAA-WdAACEAABCA-bHA-adAACoAABeAAA-A-qJA-ldA-gjAAC-A-iHAAAeA-kTAAECAAA-A-pHA-oTAABAAABeAABCAACQAAAEA-0NA-zjA-wVAAEaA-yJAAB2AACQAABMAABQAABYA-6JA-5VAAA0AACOBAeRBAdVA_yFA_ZLA_ADAAASA_CXAAD0A_YhA_PNA_KdA_HjAABKA_JBAAAMAABiA_MBAAAMA_OjAABKAABiA_XBA_UdA_TjAAAqAAB2A_WjAAAqAAB2AADuAAEuA_xhA_wXA_pjA_eBAAEeA_kdA_hNAAEEA_jDAAASAADuA_oHA_nTAABAAABeAAAeA_rDAAASA_vNA_uBAAAMAABiAAB2AAEwAAAgBAOBBANDA_-XA_3LAAD0A_9hA_6jAAEcA_8NAABSAAB2AAAgBAMLBALhBAGdBADjAABaBAFNAABSAAB2BAINAABSBAKjAABaAAB2AAEuAAEwAAAEBAcNBAbjBAWXBAThAAEEBAVLAAD0AAAgBAaLBAZhAABKAAEuAAEwAABMAADqAACOAADIBFBRBCMFBBhVBBOHBA1JBAmTAAAUBAuXBApLAAAWBAthBAsdAAD6AABeAABqBA0dBAzLBAyhAABCAAEuAAFKAABeBBNfBBELBA9TBA6XAAAYBA8hAACGAAEuBBDdBBAXAAEIBBChAABCAAEuAABeBBMhBBJTBBIXAAAiAAFKBBLXAAAiAAFKAABqAACgBBgdBBfTBBcJBBXLBBUXAAAWBBWhAACKAAEuBBbhBBaXAAD4AAFKAABqBBefAACEAACgAACaAACiBCLfBCKJBB3HBBuLBBndAAAeBBtTBBqXAAAYBBshAAAgAAEuAABeBB2hBBxdAAAeBB1TBB0XAADyAAFKAABeAABqBCBLBCAdBB_TBB8XAAAcBB-hAAAgAAEuAACaAACiBCJdBCITBCHhBCGXAAD4AAFKAABqAACaAACiAACuAACOBECBBEBDBDWVBC5XBCmTBCbHBCUJAAAUBCafBCXLAAAYBCZhAAAiAABqAACgBCldBCefAACEBCkJBChLAAAWBCjhAAD4AABqAACgAACiBC4HBCvJBCqLAAAWBCuhBCtdAAD6AABeAABqBC3fBCyhAAAiBC2LBC1dAAEIAABeAABqAACgAACaBDNTBDMLBDDHBC-JAAAUBDCfBDBhAACGAAEuAACgBDLdBDGfAACEBDKJBDJhAACKAAEuAACgAACiAAFKBDVLBDUdBDTHBDShAABCAAEuAACaAABeAAFKBEAfBD_JBDsHBDjhBDcLAAAgBDiXBDfTAADyBDhdAAAeAABeAAFKBDrLBDqXBDnTAAAYBDpdAAAeAABeAAEuAABqBD2LBD1dBD0TBDxXAAAcBDzhAAAgAAEuAACaAACiBD-dBD9TBD8hBD7XAAD4AAFKAABqAACaAACiAACuAACOAAAEBFANBE_jBEmLBEhVBEUHBEJdAABcBETTBEMXAAAYBEOfAACABESDBERJAAAUAACgAAAEAABeBEgTBEfdBEYJAABOBEaXAAESBEeDBEdfAACEAACgAAAEAACiAACaBElfBEkJAAB2AACuAACOBE-hBE9XBE4VBEvTBEsHAAEOBEudAAD4AACiBE3HBEyJAAEmBE2DBE1dAABcAABeAAAEAACaBE8fBE7JAAB2AACuAACOAAFKAABqAABMAAAGAAAQBwCnBStbBOGlBJpPBFIRAAAQBH-FBGJBBFMNAAAGBFOjAABMBFoLBFRhAABqBFTXAAFKBFZVBFWfAACOBFYJAACuAAB2BFjTBFcHAACaBFiJBFfDAAAEBFhdAABeAABcAAEmBFnHBFmdAACiAAD4AAEOBFuVBFrfAACOBFtJAACuAAB2BF8HBFxTAACaBFzdAACiBF7JBF6XBF3DAAAEBF5fAACgAACEAAESAABOBGIdBF_TAABeBGHXBGGfBGDDAAAEBGFJAACgAAAUAACAAAAYAABcBGLDAAAEBG3VBGOfAACOBGQJAACuBGkHBGbLBGUdAACiBGWTAACaBGYhAABqBGaXAAFKAAD4BGddAACiBGfTAACaBGjXBGihAAEuAAAgAAAcBGuhBGnLAABqBGpXAAEuBGtTBGsdAABeAAAeAAAYBG2LBGxXAAFKBG1TBG0dAABeAAAeAADyAAAgBHVXBHCTBG7LAAFKBG9dAABeBG_HAACaBHBhAAEuAABCBHELAAFKBHOHBHHdAACiBHNfBHKJAACgBHMhAAEuAACKAACEBHUJBHRfAACgBHThAAEuAACGAAAUBHpTBHYHAACaBHiJBHbfAACgBHhhBHeLAABqBHgdAABeAAEIAAAiBHoLBHlhAABqBHndAABeAAD6AAAWBH1HBHsdAACiBH0fBHvJAACgBHzLBHyhAABqAAD4AAAWAACEBH9JBH4fAACgBH8LBH7hAABqAAAiAAAYAAAUBIqVBIBfAACOBIDJAACuBIXHBIOLBIHdAACiBIJTAACaBILhAABqBINXAAFKAAD4BIQdAACiBISTAACaBIWXBIVhAAEuAAAgAAAcBIhLBIahAABqBIgdBIdTAABeBIfXAAFKAADyAAAeBIpdBIkTAABeBIoXBInhAAEuAAAgAAAYAAAeBI-HBItdAACiBIvTAACaBIzJBIyfAACgAACEBI5LBI2hAABqBI4XAAFKAAD4BI9XBI8hAAEuAACKAAAWBJYJBJBfAACgBJLLBJEhAABqBJITBJHXAAFKAAAiBJKXAAFKAAAiBJTTBJOdAABeBJSXBJRhAAEuAABCAAEIBJXXBJWhAAEuAACGAAAYBJoTBJhXBJcdAABeBJeLAAFKBJghAAEuAABCBJnLBJkhAABqBJmdAABeAAD6AAAWAAAUBLTfBLQJBJtRAADIBJvVAACOBKbFBKABBJzNAADqBJ1jAABMBJ7XBJ4LAAEwBJ6hAAEuAABKBJ_hBJ-LAAAgAAD0AAEEBKCDAAAEBKSXBKFLAAEwBKHhAAEuBKNdBKMNBKLjAAB2AABaAABSBKRjBKQNAAB2AABSAABaBKaLBKVhAAAgBKZjBKYNAAB2AABSAAEcAAD0BK1LBKehAAAgBKgXAAEwBKojBKnDBKkNAAB2BKmBAABiAAAMAAASBK0BBKvdBKsHAAAeBKuTAABeAABABKzNBKyDAADuAAASAAEEAAEeBLPDBLOXBK5hAAEuBLDNBK8BAADuBLAdBK_jAAB2AAAqBLCjAAB2AAAqBLJdBLIBBLHjAABiAABKAAAMBLNjBLMBAABiAAAMAABKAAD0AAASBLSVAACOAAA0BMdhBMaLBLXRAABYBMBFBLiBBLbNAABQBLdjAABMBLhVBLgJAACQAAB2AAEaBLkDAAAEBL0VBLnJAACQBLtdBLqHAABCBLsTAABeAABABLzjBLyHBLxTAAA-AAECAAAeAAC-BL6TBL3HAAA-BL5dAABeAACoBMAjBL_HBL-dAABCAACEAABAAAEgBMPVBMEJAACQBMKTBMHHAAA-BMJdAABeAAAeBMOdBMNHAABCAABAAAECBMVHBMSdAABCBMUTAAA-AACEBMZTBMYdAABeAACoAABABMcXAAEuAAD0BNldBNiHBMhRAADEBM_FBMsBBMlNAADoBMnjAABMBMrXBMqLAAFCAABKAAEEBMuDAAAEBM6jBM1LBMyXAAFCBM0NAABcAABSBM5JBM4NAABcAABSAAAgBM-XBM9LAAFCAABaAAEcBNRXBNCLAAFCBNKjBNJDBNGNAABcBNIBAABiAAAMAAASBNQBBNPNBNODAADsAAASAABKAAAqBNbjBNaDBNZJBNWNAABcBNYBAABiAAAMAAD-AAASBNhBBNgNBNfDAADsAAASAAEEAAEeBNkTAABeAABABN9TBN0HBNvVBNqJAAAUBNuLBNtXAAAYAAD-AAAgBNzXBNyLAAAYAACUAAAiBN8VBN7JBN6LBN5XAAAWAAEkAABCAAAeAACoBOFVBOEXBODJBOCLAAAWAABwAAECAAD4AACEBQihBOrLBOYVBOLJAACeBONfAACcBOTTBOQHAAA-BOSdAABeAAAeBOXHBOWdAABCAABkAAEQBOiTBObHAAA-BOddAABeBOhJBOgfAAAgAACCAAEUBOqfBOlJAAAgBOpHBOodAABCAABkAAAUAACCBOtXAAEuBPtfBO4dBOxTAABeBO3HBO0JAAAeBO2VAACcAAAWAAAYBPsHBO7VAACcBPrJBPUjBO_RAAFoBPLFBPCBAABMBPENAAB2BPKDBPJPBPITAADMAABkAAD0AAD2BPTDBPONAAB2BPSBBPRPAAC-AAD0AAAMAAFUBPqTBPXRAAC8BPhFBPgNBPbBAADaBPfDBPePAADMAAD0AABiAAFWBPpBBPoDBPnNBPmPAABSAAD0AAFWAAFUAAFYAABkAAAWAAEYBQhJBQgVBP1TBPyHAAAUBP0dAABeAAEYBQfHBQedBP5RAAAuBQNFBQENBP9BAADUBQDPBQADAADGBQCjAABcAABiAAD0BQMPBQHDAADGBQLBBQKjAABMAAFWAAD2AAD0BQdDBQWNBQVPBQSBAABSBQUjAABcAAFYAAD0BQcBBQbPBQajAADAAAFWAAD0AAAMAAFUAABkAAAYAACCAAEMBRELBRDXBQ0fBQnJAAEwBQpVAACcBQvHBQsdAAFCBQuTAAAYAABkBQzTBQydAABeAAEUAAAUBQ6HBQ3TAAAYBQ5dAAFCAABkBQ-JBQ9VAAAWAACCBRCdBRBTAABeAAEQAAAeAAEGBSsXBR7TBRQVBRJdAABeBRPHBRMJAAAUBROfAACcAAAgAABCBR6JBR5fBRUdAABeBR4HBRXRAAC8BRnFBReBBRbNAADaBRdjAABMAABKBRiDBRhPAADMAABqBRmNBRljAAB2AABiAABmBR3DBRwNBRvPBRsBAABSBRujAAB2AAAqAABqBR2BBR1PBR0jAAC-AABKAABqAAAMAACmAABCAACCAACYBSrHBSqdBSDfBSAJAAAeBSCVAACcAACYBSpJBSoVBSHRAAAuBSXFBSOBBSLNAADUBSNjAABMAABKBSSDBSRPAADGAABqBSWNBSVjAABcAABiAABmBSnDBSgNBSfPBScBAABSBSejAABcAAAqAABqBSmBBSlPBSkjAADAAABKAABqAAAMAACmAACCAAAgAABkAAAwAAEGBk_RBaglBSxPAAAQBWBBBT8FBS1NAAAMBS3jAABMBTXfBS6JAAFgBTGhBS9LAABYBTFXBTCTBTBVAAAiAAA0BTEVAAAiAAA0AAD0BTWXBTPdBTKHAAFGBTOTBTNLAAFQAABKAABABTVTBTUHBTTLAAAYAABKAABcAAE4AAEEBTthBTidBTbLAABYBThXBTeHAAFGBTgTAAD4AABAAAD0BTsTBTrHBTmLAABYBTqVBTpJAAAUAAB2AAEaAABcAAE4BT7XBT6LBT1dBTyHAAFGBT0TAAFQAABABT5TBT4HAAAYAABcAAE4AABKAAEEBWADBU7JBUAfAAFgBUgHBUDdAAFGBURLBUGhAABYBUMTBUJVAAAUBULXAAAYAAAiBUQVBUPXAAAWAAD4AACEBUZTBUUVAAAUBUYXBUXhAAFSAACUAAD0BUfhBUcNAAB0BUejAABiAAE4AABwBUuLBUjNAAB0BUljAABiBUtVBUsTBUpXAAAWBUrhAABYAAEEAABAAAEaBU6TBU5XBUyNAAB0BU0jAABiBU4dBU3hAAD4AABKAABcAAD0AABABVbHBU-dAAFGBVKLBVBhAABYBVDNAAB0BVFjAABiBVJTBVIXAAAYAAEEAAE4BVaXBVThBVOTAAFSBVSVBVRfAAAiAAECAAA0BVZTBVWNAAB0BVYjAABiAABKAABwAAD0BV_TBVohBVfLAABYBVnVBVmXBVjdAAD4BVlfAAAiAAAeAAD0AAA0BV4XBVxdBVsLAAFQBVwfBVvVAACEAAA0AAAgBV3fBV0NAAB0BV2jAABiAABcAAAeBV-VBV9dBV8fAACEAAD-AAEkAAA0AABAAAAABYZJBWEfAAFgBW8LBWdHBWIhAABYBWQXBWLTAAAYBWNdAAFGBWPVAAAWAACEBWYjBWTdAAFGBWXTBWWVAAAUAAAiAAD4BWcDBWbFAAAEAAEyAAEcBW7TBWghAABYBWmXBWjdAAFQBWlVAAAWAACoBW2jBW1VBWwDBWrFAAAEBWvNBWudAABOAAEkAABsBW0NBWzdAABOAAEkAABSAAAiBW6DBW5FAAAEAAEyAAEcAABABXqHBXpXBXWhBXBTAAFSBXDdAAFGBXRjBXMDBXHFAAAEBXLNBXKVAAEmAACEAABsBXQNBXPVAAEmAACEAABSBXVDBXUFAAAEAADkAABIBXiFBXZDAAAEBXhjBXcdAAFGBXgTBXfVAAAUAACUAABwAABaBXoVBXldAAFGBXnTAAAUAABwAACUAAD0BYYTBYXXBYChBXvdAAD4BX9jBX4DBXzFAAAEBX3NBX2VAAEmAACoAABsBX8NBX7VAAEmAACoAABSBYBDBYAFAAAEAAE6AADABYSjBYRVBYMDBYHFAAAEBYLNBYKdAABOAABCAABsBYQNBYPdAABOAABCAABSAACUBYWFBYVDAAAEAABaAAByAAD0AABABafVBYuhBYdLAABYBYtXBYmTBYhdAAD4BYjHAAFSBYlfAAAiAAAeBYsHBYpdAAFGBYrfAAAiAAECAABAAAD0BZGdBY5XBYyHAAFGBY4TBY1LAAFQBY3fAACEAAAgAABABZBjBY8HAAFGBZATBY_fAACEAAD-AABABZFDBZEFAAAEAAEyAAEcBaGTBZ1jBZkLBZVHBZQNBZNXAAAYBZPfAACAAAD-BZUDBZTFAAAEAABsAABSBZjXBZeDBZZFAAAEBZdNBZcfAAEWAAAeAABsBZiNBZhfAAEWAAAeAABSAAEkBZ0XBZzHBZuDBZpFAAAEBZtNBZsfAACAAAAgAABsBZyNBZxfAACAAAAgAABSAABCAAD0BZ_DBZ4FAAAEBZ-LBZ9HBZ8XAAAYAAEyAAE6AAByBaFLBaEHBaDXAAAYAAEcAADAAABaBaeLBadHBaYjBaXXBaSDBaNFAAAEBaRNBaQfAAEWAAECAABsBaWNBaVfAAEWAAECAABSAAD4BacDBabFAAAEAADkAABIAABAAABwAAA0BjuPBepFBboBBaljAABMBanNAAAMBbFLBaqhAABYBbAVBa1HBa0XBavJAAAWBaxdAAFGBazTAAAYAABkAAEGBa_TBa6JBa5XAAAWAAEGBa-dBa9fAACEAAB2AABcAACIBbEfBbDJAAFoAAB4AACCBbfJBbSHBbJfAAFoBbRVBbQXBbNdAAFGBbPTAAAUAABkAAFWAACCBbeTBbdXBbWfAAFoBbcVBbbdBbahAAD4AABKAABcAACCAAFWAACIBbnVBbmXBblfBbkhAAAiAABKAAB2AAFWAAB4BbqDAAASBdMfBbtJAAFoBchVBcCdBbxHAAFGBbzTAACEBcBNBb6hBb3LAABYBb5XAAAiAAAYBcAXBb_LBb-jAAEWAABiAAAwAAEGAADgBcgTBcPhBcGLAABYBcIXAAAiBcONBcNHBcMjAACAAABiAAEYAAD2BcfXBcYHBcTLAAAYBcXNBcWjAACAAABiAABmBceNBcdLBccjAAEWAABiAABCAADsAAEGAABkBdLNBc4hBctdBcmHAAFGBcoLAABYBcsTBcrXAAD4AAAWAAAUBcvLAABYBc3HBc2TBc1XBc0jAAEOAABiAAAWAABkAAEUBdKLBdDdBc8HAAFGBdCXBdBTBdAjAAESAABiAAAUAAEGBdJTBdIXBdHHAAAYAAEUAAEGAABkAACQAABEBeoVBdjHBdQdAAFGBdiTBdTJAAAUBdZLBdWhAABYBdYXAAAYAAEGBdhNBdgXBdfhBdejAAEOAABiAAAgAAEMAADuAABkBeXNBdyLBdnhAABYBdxXBdqJAAAWBdwTBdvdBdujAAESAABiAAAeAAEQAAEGBeMTBeDXBd8dBd3hAAD4Bd7JBd6jAABOAABiAAAgBeCJBeBhBeAjAAEmAABiAABCAAAeBeLhBeKJBeJdBeIjAABOAABiAAEYAAEMAAEGBeWXBeVdBeUJBeThBeSjAAEmAABiAAAwAAEQAABkAAAYBenTBegLBefJBechAABYBeeXAAAWAAEGAADuBemXBeldBekhAAD4AABmAADsAAD2AADgAACCBjtDBhifBetJAAFoBgLVBfOhBexLAABYBe5dBe0HAAFGBe2TAACEBe4XAAAiAAAYBe7XAAAiBfFNBfETBe_BAABSBfDHBfCjAACAAABuAAEYAABkBfNHBfMjBfLBBfKTAAC4AABkAADwAAFWAAEYBfkdBfRHAAFGBfTTAACEBfjLBfcBBfXNAABSBfbXBfajAAEqAACIAAEGBfijBfhNBfgXAAEWAAEGAADaAABuAAAwBgKTBf5BBfwHBfpjAAC4BfrNAABSBfvLBfuXAAAYAAEGAABKBf4LBfzNAABSBf3XBf2jAAEqAABcAAEGAABCBgJXBgCHBf9LAAAYBgBNBgAjAACAAABuAABoBgINBgHLBgGjAAEWAABuAABCAADoAAEGAABkBg5LBgiNBgPhAABYBgbdBgSHAAFGBgUBAABSBgaXBgZTBgYjAAESAABuAAAUAAEGBghTBggXBgfHAAAYAAEUAAEGAABkBg4BBgtHBgmdAAFGBgohAABYBgsTBgrXAAAYAAEGAABkBg3jBgwhAABYBg2dBg1TBg0XAAFEAAEGAAAUAAEUAAB4AAB6BhhhBhONBhHHBg-dAAFGBhABAABSBhGTBhFXBhEjAAEOAABuAAAWAABkBhNTBhMXBhLdAAD4AAEUAAAWAAAUBhgBBhZHBhSdAAFGBhYjBhXTBhWXAAE-AAAWAABkAAB4BhfTBheXBhddAAD4AAEUAAAWAAAUAAB6AACQBjsVBiDLBhmhAABYBiCXBhtHBhqTAAAYBhsdAAFGAABkBhvJAAAWBh5NBh4TBhzBAABSBh3dBh2jAAESAABuAAAeAAEQBiBBBiATBh_dBh-jAAFEAAB2AAAeAAEQAADqAAEGBidHBiGdAAFGBicTBiJJAAAUBiTNBiSXBiNBAABSBiRhBiQjAAEOAABuAAAgAAEMBibBBiaXBiZhBiYjAAE-AAB2AAAgAAEMAADqAABkBjXTBi6NBivdBiiBAABSBiqXBilhAAD4BipJBiojAABOAABuAAAgBiuJBitjAABOAABuAAEMBi5XBi4JBizBAABSBi3hBi2jAAEmAABuAABCAAAeAAEYBjOXBjFdBi-hAAD4BjEBBjDJBjCjAAC6AABKAAAgAABoBjNBBjMJBjLhBjKjAAEoAABcAABCAAAeAADoBjWBBjVJBjUdBjTjAAC6AAFWAAEYAAEMAADwBjrXBjiNBjhhBjgJBjdBAABSBjfjAAEmAABuAAEQAAAwBjqBBjpJBjohBjnjAAEoAACIAAAwAAEQAADaAAAYAACCAAAABkcJBkFHBj6LBjzfAAFoBj5VBj2dAAFGBj4TAAAUAABkAACCBj8fAAFoBkEVBkDXBkAdAAFGBkCTAAAUAABkAAD0AACCBkbTBkQLBkJfAAFoBkPVBkMhAABYBkOXAAAWAAEGAACCBkaXBkTfAAFoBkZVBkYdBkXhAAD4AABqAACiAACCAAD0AABABk-VBkvHBkoLBkhdAAFGBkjhAABYBknTBkmXAAAYAAEGAABkBkuXBkthBksfAAAiAACgAABqAAD0Bk9TBk2LBk1dBk0fAACEAACgAACiBk8XBk7dBk6hAAD4AABqAACiAAD0AABAAAA0BuTlBuSPBnpBBmUDBlFNAABSBlHjAABiBlxHBlaLBlLhAABqBlTJBlSXBlPdAACiBlRTAAAYAAF8AAF0BlZXBlWdAACiBlYTAAAYAAF8AAF0BlkJBlddAACiBljTBlgfAACgBliVAAAUAAF2AAF8BlwVBlvhBlodAACiBluTBltXBlsfAAAiAAB2AAAaAAF8AABKAAAuBmTTBmChBl7fBl2LAABqBl6XBl5dAAD4AABcAAAaBmBdBl-LAABqBmAXAAD4AAAaAABcBmKfBmJdBmGJAACgBmIVAACEAAAuAABcBmSVBmRJBmQLBmPXAAAWAAF0AABKAAB2AAF2AACwBnoFBmXNAAAKBmZjAABMBnFHBmuJBmlLBmedAACiBmkTBmhfAACgBmjVAAAUAAF2AAF8BmndAACiBmtTBmqfAACgBmsVAAAUAAF2AAF8Bm4LBmxdAACiBm3TBm0hAABqBm2XAAAYAAF0AAF8BnEVBnDhBm8dAACiBnCTBnBXBnAfAAAiAAB2AAAaAAF8AABKAAAuBnnTBnWfBnPhBnKJAACgBnOVBnNdAACEAABcAAAuBnVdBnSJAACgBnUVAACEAAAuAABcBnehBnddBnaLAABqBncXAAD4AAAaAABcBnmVBnlJBnkLBnjXAAAWAAF0AABKAAB2AAF2AACwAAAABqzFBnsDAAAEBpWHBofJBoELBnxdAACiBnzfAACgBn7TBn2VAAAUBn4hAABqBn6XAAAYAAAiBoDjBn-hAABqBoCVBoBXAAAWAAD4AACEAABIBoeNBoHdAACiBoJfAACgBoZhBoSTBoNVAAAUBoRXBoQjAAEOAAEgAAAaBoYVBoXXBoWjAAEmAABIAAAaAACEBodTBocVAAAUAAAoAAB8AACyBo7LBo6NBojdAACiBolhAABqBo1fBouTBotVBoqXAAAYBosjAACAAAEcAAAuBo0XBozVBoyjAAEWAABIAAAuAAD4Bo5TBo4XAAAYAAAkAAGAAACyBpVNBo-dAACiBpKfBpJXBpIVBpDhAAAiBpHTBpGjAACAAAC0AAB8AAAuAAAaBpUhBpTTBpSVBpRXBpQjAAEOAAGCAAAaAAAuAAGAAAAgAACyBqyTBptfBpaJAACgBpsVBpddAACEBpjhBpgLAABqBpiXAAAiAAAaBprjBpqLBppNBpoXAAEWAAF4AACyAABCAAF-AAAuBqfjBqKLBpxhAABqBqBJBp6VBp5NBp2XAAAWBp4dAABOAAF4AACyBqAXBp_NBp-dAAESAAF6AACyAAAiBqJVBqIXBqHNBqGdAAESAAAeAACyAAAkAAAuBqeXBqVdBqOhAAD4BqUJBqTNBqSVAABOAAAoAACyAAAgBqdJBqcVBqbNBqahAAEmAABCAACyAAF6AAAeAAAaBqphBqoVBqndBqkLAABqBqmXAAD4AAAaAAF-AAEgBqxVBqwLBqvJBquXAAAWAAEcAAGCAAC0AAEgAACwBuRNBs2jBr3HBq4dAABcBrWJBq7fAAB2BrJLBq-hAABKBrETBrBVAAAUBrDXAAAYAAAiBrIVBrHXAAAWAAD4AACEBrVXBrQTBrNVAAAUBrPhAAEOAAAoBrUhBrTVAAEmAACEAAB8AAAaBrmLBrZhAABKBrlVBrgTBrdXAAAYBrffAACAAAAkBrkfBrjXAAEWAAD4AAGAAAAuBr2VBrvTBruXBrrfAACABrthAAEOAAAgAAAaBr1XBr0fBrzhAAAiAAB8AAGAAAAaAAAuBs1TBsWJBr7fAAB2BsJLBr-hAABKBsEVBsBXAAAWBsDdAABOAAF4BsIdBsHXAAESAAAiAAF6BsVXBsQVBsNdAABOBsPhAAEmAABCBsUdBsThAAD4AAAoAAF6AAAaBsmLBsZhAABKBslVBsgXBsddAAESBsffAAEWAAAeBskdBsjfAACEAAAkAAF4AAAuBs0VBszXBsudBsrfAACEBsthAAD4AAAgBsyfBsxhAAAiAABCAAAeAAAaAAAuAACwBtoHBtNJBtCLBs7dAACiBtBTBs-fAACgBtAVAAAUAADWAADkBtMhBtFdAACiBtLTBtIfAACgBtKVAAAUAADWAADkAAAqBtZLBtYfBtRdAACiBtXTBtUhAABqBtWXAAAYAAEyAADkAAAmBtnhBtmVBtddAACiBtlTBtkDBtjXBtifAAAiAAAmAAAaAAAAAADkAAAuAAAqBuQTBt_fBtyhBtxdBtuJAACgBtwVAACEAAAuAAA8Bt-XBt9LBt2JAACgBt8DBt7VBt6dAACEAAA8AAAuAAAAAAAqAAEyBuPVBuIhBuHdBuELAABqBuGXAAD4AAAaAAA8BuOLBuNJBuMXAAAWAAEyAAAmAAAqAADWAACwAAAMAACMBwBPBvUHBu9LBuwfBuhhBuaJAAAgBugVBudTAACGBufdAABCAABkAAAuBuvXBuoVBuldAAEIBunTAAAYAABkBuuJBurdAAAeButTAAAYAABkAAAuAAEGBu8VBu7JBu0TAAAUBu6dBu3hAABCBu5XAAAWAAEGAABkAADIAACCBvThBvSXBvJVBvGJBvDTAAAUBvFdAAD6AABkBvIfAAAiAADIBvRfBvQJBvNdAAAeBvPTAADyAABkAAAuAACCAAAaAADiBwATBv_dBvwVBvhXBvahAAD4BvgLBvdJAAAWBvffAACEAADIAADiBvvLBvuhBvlJAACKBvpDBvofAACEAADIBvtFBvsfAACEAADIAAAAAAEGAAAaBv-fBv9JBv4LBv1hAAAgBv3XAAAcAAEGBv8hBv7XAAD4AAAaAADiAAAuAACCAADEAACwAACMCIYRB97hB40fBy1LBwabBwJlAADiBwLVAAAoBwTdBwOTAAB8BwQJAAAgBwSHAABCAAAUBwXHBwWTAAC8AABkBwZJAAAgAAEUBxqdBwdJAAAgBxDFBwgHAABCBwyTBwjVAACEBwxPBwmDAAASBwsjBwpBAAAqBwrNAABKAABEBwwBBwvNAAAMAAFuAABgAAA0BxCPBw7NBw2BAAAMBw4DAAASBw6jAABKAABgBxBjBw-DAAASBxABAAAqAADgAAFMAABABxpDBxSNBxHHAABCBxNPBxKBAABSBxMjAABKAABMBxRTBxQVAACEAAA0AABABxiBBxdVBxWHAABCBxYTAACEBxcPBxbjAABaAAFMAABABxhPBxgjAABaAAFuAAA0BxoVBxlHAABCBxnTAACEAADaAAB6AAAABy0TByPFBxuJAAAgByAVBxxHAACGBx_PBx0DAAASBx6BBx3jAAAqBx5NAAAMAABcBx-NBx9jAABKAABgAAFIAAE2ByOPByDDAAASByJNByGjAABKByIBAAAMAABgByNBByMjAAAqAAFuAABEAAA0ByzDBySJAAAgByiVByVHAACGBydBBycPByZjAABaBybNAABSAABcAAE2ByhNBygjAABKAABMAAFyByqNBypPBymBAABSByojAABKAABMAAA0ByyBByxHBywPByvjAABaAAFuAAA0AAFwAAB6AAAAAABeB1nXB0KJBzhTBy6HAADyBy8bAAAkBzOFBy_dAAD4BzNPBzGBBzDjAAAmBzFNAAAMAABcBzIDAAASBzMNBzLjAAB2AABgAAFIAAE2BzgDBzZBBzSdAAD4BzYPBzVjAAC-BzXNAABSAABcAAE2BzbdAAD4BzfNBzejAAB2AABMAAFyAAAABzjbAAAkB0JdBzmHAAAeBz4FBz3PBzwjBzrBAAAmBztNAAB2BzvDAAASAADgBz2NBzzBAAAMBz1DAAASAABgAAFMAABAB0IDB0BNB0APBz9BAABSBz_jAAB2AABMAABAB0HBB0GPB0FjAAC-AAFMAABAAADaAAAAAABeB0MVAAAiB1CTB0pFB0mHB0bjB0SBAAE8B0aPB0VbAAC8B0XNAAEOB0ZDAAASAABEAAA0B0lNB0ebAAC8B0kPB0hBAAAMB0jDAAASAABgAAA0AAFuB0odAAD4AAFwB1BDB02NB0zHB0ujAAEOB0yBB0xPAABSAAA0AABMB01dAAD4AAFwB1ABB05dAAD4B0_HB0-jB09PAAE-AAA0AAFuAAFwAAB-AAACB1mdB1lHB1UFB1TPB1MBB1JNAAAMB1LjAAA8AAFuB1ODAAASB1SjB1RNAABcAABEAABgAAA0B1kDB1dNB1cPB1ZBAABSB1bjAABcAABMAAA0B1jBB1ijB1hPAADAAAA0AAFuAAB-AAACAAAUAAGEB31NB20HB2JJB1ybB1tlAADIB1vTAAC8B1xdAAAeAABkB10dAAAeB2ITB1_FB1-PB15BAAAMB17jAAB2B19DAAASAABgAAD0B2HDB2GPB2DBAABSB2FjAAB2AABMAAD0AAAAAABeB2zPB2gFB2NBAAAMB2XTB2QbAAC8B2WVB2TjAACAB2VDAAASAABgAAAWB2fdB2alAACiB2cDAAASB2ejAABcAABgAAGEB2yDB2ndB2kBAABSB2mjAABcAABMB2xTB2qBAABSB2sbAAC8B2wjB2vVAACAAAAWAABMAAGEAAACAAD0B30PB3LJB24lAACgB3CFB27BAAAMB3BdB2-DAAASB3AjAAB2AABgAAEYB3KDB3JdB3GjAAB2B3IBAABSAABMAAEYAAACB3ddB3WFB3PBAAAMB3VVB3SDAAASB3UTAACEAAAYAAAWB3cDB3bVB3aTAACEAAAYAAAWAAACB3zTB3yVB3pFB3iBAAAMB3kDAAASB3olB3nbAACOAAFCAAEYB3xDB3sBAABSB3wbB3vlAACOAAEYAAFCAAACAAAWAAAYAAD0B4tBB4sjB4rPB4AJB37lAACgB39FAAAmB3_DAAC-AAACB4UHB4LFB4EdAAA8B4KTB4HbAAC8B4JVAAC2AAAWAAGEB4TDB4OdAADAB4STB4RVAAC4AAAWAAGEAAACB4idB4hVB4cFB4ZbAADWB4bTAACEAAAYB4gDB4fTAACEAAAYAAACAAAWB4qTB4pVB4obB4nlAACOAAEYAAFCAAAWAAAYAAD0AAFOB4zFB4yDB4xPAAASAAD0AAD2AAFcB96VB8HJB44bAAAuB6oFB6DdB5OLB49HAABCB4_TAACKB5NPB5CDAAASB5IjB5FBAAAqB5HNAABKAADgB5MBB5LNAAAMAAFMAABgAABAB5mXB5RHAAD6B5TTAAD4B5dNB5cPB5XBAAAMB5ZDAAASB5bjAAEmAABgAABAB5ljB5gBAAAsB5kDB5jPAAASAABAAADgAAFMB6CPB53NB5qBAAAMB5wHB5tjAABcB5vDAAASAABgB5yDAAASB52jB51TAABOAAAYAABgB6BjB5-BB57HAAA8B59TAAA6AAAYB6ADAAASAAD2AAFOAAD0B6nTB6GHAAAUB6WLB6VPB6KDAAASB6QBB6NjAAAqB6PNAAAMAABcB6UNB6TjAABKAABgAAFIAAE2B6mXB6lPB6eBB6bjAAAsB6dNAAAMAABcB6gDAAASB6kNB6jjAAEmAABgAAFIAAE2AAFCAABeB8GDB7pdB7OBB63HB6uLAABCB6wXAAD6B62PB6zjAADAB61NAABSAAFOAAD0B7DTB66LAACKB68XAAD4B7CPB6_jAAC6B7BNAABSAAFOAAD0B7NPB7KjB7HLAABaB7JXAAEoAAAYB7MNAABSAAFMAABAB7aNB7ZjB7SHAABcB7UTAABOB7WLAABKB7YXAAEmAAAYAABMB7oPB7hHB7eLAABCB7gXAAD6AADwB7nTB7kLAACKB7mXAAD4AADwAADaAAAIB8FTB7sHAAAUB78BB77PB70LB7xjAABaB7zNAABSAABcB76XB73jAAEoB75NAABSAABcAAFCAAE2B8ENB8DjB8ALAABKB8CXAAEmAAFCAABMAAFyAABeAAAAB95PB8wLB8LlAABqB8rTB8aFB8TBB8QjAAAqB8SNAAAMAAB2B8VDAAASB8ZNB8YjAABKAABgAADuB8qDB8lBB8ejAABaB8iHB8hNAABSAAB2B8kNAABSAAB2B8pNB8ojAABKAABMAAFiAAACB8vHB8udAABCAABkAAEQB94XB9ZTB9EFB9BHB86BB83jAAE8B85NAAAMAAB2B88DAAASB9ANB8_jAAEOAABgAAFsB9DdAAD4AAAeB9YDB9PBB9MHB9JjAAE-B9LNAABSAAB2B9OdAAD4AAAeB9XNB9UHB9TjAAEOAABMB9WdAAD4AAAeAAFqAAACB93HB92dB9pDB9iBB9fNAABSB9hjAADAAAB2B9kFAAASB9oNB9njAABcAABMAAFqB91FB9wBB9tNAAAMB9vjAAA8AAB2B90NB9zjAABcAABgAAFsAAACAAGEAAFmAAFkAAE0AACSCELLCEKXCBLVB_qTB-BbAAAaB-3FB-EHAAAYB-gdB-TjB-IBAAFAB-KJAAAWB-MfAACEB-SPB-PDAAASB-RNAAESAAFsAAE0B-VJAAAWB-XfAACEB-fPB-aDAAASB-eBB-dNAAAMAAB2AABgAAE0B-2PB-jDAAASB-tBB-mJAAAWB-oNAAAMB-sfB-rjAAEsAABcAAAeB-1NB-0jB-xJAAAWB-zfAAEWAAAeAABgAAFIAAE2B_pDB_SBB-7HAAAYB_HdB--JAAAWB_AfAACEB_GPB_DjAAFEB_FNAABSAAB2AAE0B_RPB_KJAAAWB_MNAABSB_QjB_PfAAEqAAAeAABcAAE2B_eNB_djB_WdAAESB_YHAAAYB_aJAAAWB_cfAAEWAAAeAABMB_oPB_hJAAAWB_nfB_kHAAAYB_mdAACEAAFyAAFqAAAIAAAAB_sbAAAaCBKdCAZFCACHB_xfAAEIB_zJAAAWCABPB_6BB_3NAAAMB_5jAAA8AAB2B_8DAAASCAANB__jAABcAABgAAFsAAE0CAYPCAFJAAAWCAPNCAOfCAJBAAAMCALDAAASCANjAAEWAABgAAFmCAXfCAWjCATBAAEsCAVDAAASAADgAAFMAAFmAABACBJDCA0HCApBCAefAAEICAmPCAhNAABSCAjjAADACAlJAAAWAAB2CAoJAAAWAAE0CAtNCAsjAABcAABMCAzPCAwJAAAWCAyfAAEIAAFqAAAICBABCA_PCA4JAAAWCA-fCA7jAAEqCA9NAABSAAFMAAFmAABACBINCBDJAAAWCBHfCBGjAAEWAABMAAFmAADaAAAAAABeCEJfCCoJCB_TCBQbAAAaCBkFCBTdAAAcCBVHAAAYCBjPCBcBCBZNAAAMCBbjAAAmAABcCBeDAAASCBiNCBhjAAB2AABgAAFIAAE2CB-DCBzBCBodAAAcCBwPCBrNAABSCBtjAAC-CBvHAAAYAABcCByHAAAYAAE2CB3NCB2jAAB2AABMCB9PCB6HAAAYCB8dAAAcAAFyAAAIAAAACCndCCCHAAAeCCWFCCVPCCGlAACgCCOjCCJBAAAmCCLDAAASCCNNAAB2AADgCCUNCCRBAAAMCCTDAAASAABgAACIAABACCYbAAAaCCmDCChBCCgPCCdNAABSCCfjAAC-AAFMAABACClNCCkjAAB2AABMAADaAAAAAAGECDYHCCrbAAAaCDBFCCuTAAAYCDAdCC_PCC4NCCzBAAAMCC1DAAASCC3jAABcAABgCC-jCC7BAAA8CC9DAAASAABEAAFuAAA0AABeCDXDCDOBCDNPCDKdCDHjAADACDJNAABSAAFuCDMTAAAYAABeAAA0CDWNCDRTAAAYCDVdCDUjAABcAABMAABeAAB6AAAACEIdCDvFCDuPCDlNCDeBAAAMCDgDAAASCDkjCDjTAAESAAAUAABgCDtjCDoDAAASCDsBCDrTAAFAAAAUAABEAAFuAAA0CD9NCD8DCD7PCD0BAABSCD2bAAAaCD6jCD5TAAESAAAUAABMAAA0AAACCEHBCEGDCEFjCEEPCEDTAAFEAAAUAAA0AAFuAAACAAB-AAFwAACSAAFeCIXXCIWPCHFJCGAHCE3bCEWlCETfAACgCEVVAAAuAACSCEiDCEZTAAC8CEhdCEcFAAASCEefAAAeCEgVAAAuAACCAABkCEuBCEtFCEmTAAC8CEsdCEpfAAAeCErVAAAuAACCAABkAAACCE2jCE1NCEyTAAC8CE0dAABcAABkAABWAABgCFdDCFKfCE7dAAAeCFJTCFCBCE_jAAC-CFBNAABSAABKCFEFAAASCFINCFHjAAB2AABMAABQAABeCFcVCFZdCFSBCFPjAADACFRNAABSAABKCFUFAAASCFYNCFXjAABcAABMAABQCFbTAAAUAABeAACSCF_FCFufCFhdAAAeCFtTCFoBCFljAAAmCFnNAAAMAABKCFsNCFrjAAB2AABgAABWAABeCF-VCFxTAAAUCF9dCF4BCF1NAAAMCF3jAAA8AABKCF8NCF7jAABcAABgAABWAABeAACSAAAACHETCGjDCGEFAAASCGUBCGLfCGIjAAC-CGKNAABSAABKCGTVCGONAABSCGSjCGRdAAC6AABCAABKAACSCGiNCGZfCGYjAAB2AABMCGhVCGcbAAAuCGgjCGfdAABOAABCAABMAACSAABQCHDFCG2BCGrfCGojAAAmCGqNAAAMAABKCG1VCGuNAAAMCG0jCGxbAAAuCGzdAAA6AABCAABKAACSCHCNCG7fCG6jAAB2AABgCHBVCHAjCG_dAABOAABCAABgAACSAABWAAACAAAyCIVVCIGHCHlFCHWBCHLNAAAMCHVjCHOdAAA8CHUTCHRbAAC8CHTfAAC2AAAgAAGEAABKCHYDAAASCHkNCHddCHcjAABcAABgCHjTCHijCHhfAACAAAAgAABgAAGEAABWCIFDCH2BCHtdCHqjAADACHsNAABSAABKCH1TCHwNAABSCH0jCHzfAAC4AAAgAABKAAGECIENCH7dCH6jAABcAABMCIDTCH-bAAC8CICjCIBfAACAAAAgAABMAAGEAABQAAACCIUTCINFCIMfCILdAACEAABCAAAgCITDCISfCIRdAACEAABCAAAgAAACAAAyAACWAABUAAFeCKCPCJbJCJCHCIxLCImhCIffAAAgCIlVCIidAABCCIkTAAAUAAGEAACSCIwXCIpVAAAWCIvfCIsdAAAeCIuTAAAYAAGEAACSAAFeCJBXCJAhCI5fCI2TAADyCI4dAAAeAAGECI_VCI8dAAD6CI-TAAAUAAGEAACSAABYAAFaCJaTCJTLCJSdCJLhCJIVAACKCJKfAAAgAACSCJRXCJOfAAAcCJQVAAAWAACSAAFeAAFGCJZXCJYhCJXdAAD4AAFGAABYAAFaAADCCKBfCKAVCJxTCJoXCJhhAAAiCJnLCJkHAAAYCJmdAACEAAFGAABYCJwLCJvhCJsHAACGCJudAACEAAFGAAFeAAFaCJ_HCJ-dCJ5LCJ2hAABCCJ4XAAEIAAFeCJ9XCJ8hAAAiAABYAAFaAAGEAADCAAA2AAFoAAAO"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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

#print axioms checked_024

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404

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
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00404
