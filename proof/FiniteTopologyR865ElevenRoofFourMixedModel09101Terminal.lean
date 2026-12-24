module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel09101MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 2032, 2032, 1664, 1664, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 148, 152, 164, 168, 257, 258, 324, 328, 513, 514, 532, 536, 548, 552, 580, 584, 1025, 1026, 1044, 1048, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [257], [258], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨390, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3264, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨325, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨3398, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨5440, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6528, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨792581, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨5137, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨792593, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨402, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨337, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨5318, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1048905, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17728, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨3410, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨66880, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1058112, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1082696, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨132428, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1181000, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨789504, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311040, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1576256, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨786435, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3146081, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3179840, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2621446, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨3278144, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨61500, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,9), (3,4,9), (2,5,9), (3,5,9)], [148]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4194657, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨841, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨865, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨654, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨4228416, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨132416, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨10048, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨34624, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16737, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨131425, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨33554785, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨67968, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨10465, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨35041, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨786624, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1315840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572870, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4461568, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨18816, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1059200, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3180928, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2364416, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1049177, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨18641, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨585, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1067209, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨67793, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1116361, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1181913, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨133321, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1310737, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1310729, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573073, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1573065, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨791558, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨609, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3164385, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨3164800, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1329344, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3213537, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133345, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨3407905, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1124992, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1378496, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨10880, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1321152, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨35456, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3442880, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1591296, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1640448, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1583104, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨3704832, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨3670241, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1057426, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨17618, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨674, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1074402, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨3163362, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨2627584, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨66770, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1123554, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨3212514, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨9442, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨3179730, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34018, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨3278034, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨132322, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨1310930, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3408098, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1074752, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1123904, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1377280, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9792, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1328128, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1319936, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨34368, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨3441664, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1590464, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1639616, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1582272, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3704000, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2359301, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3146386, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1572882, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨3146146, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3670050, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨650, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨132298, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310922, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1048970, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1572874, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1579008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1310725, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨791936, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨2621828, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1075779, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1329155, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1124931, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1378307, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨10819, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1320963, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨35395, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨3442691, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨792200, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18755, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1573187, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3149394, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨3278866, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1313810, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3682, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨133154, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3410978, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨787085, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2626752, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2621637, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨3658, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨133130, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1313802, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨795269, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18438, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨67590, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨10246, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨34830, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15728700, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [148]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8663360, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4456768, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2363712, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8925568, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨4718976, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2625920, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨799137, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨786833, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8664064, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨13345, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8926400, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4723904, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨792896, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨8927232, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4724736, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨804897, ⟨[(2,5), (3,5), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8919808, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨6946, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6162, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6154, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨791562, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨803874, ⟨[(2,5), (3,5), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨791570, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨8926211, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4723715, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2626563, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨14370, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨5129, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8913792, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨4490, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12706, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨5507, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8651584, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨786770, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨787298, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨3461, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨799074, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨17413, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8931328, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨18466, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133516, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1314176, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨8925507, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4718915, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2625859, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨790858, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨4425, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨4456453, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17039365, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨8650765, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨33816589, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15790080, ⟨[(2,4,9), (3,4,9), (2,5,9), (3,5,9), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [532]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66565, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨9221, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨33805, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2102848, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1573248, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨854021, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨796677, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨821261, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5322, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨1319488, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨132109, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4718789, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨17301701, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨8913101, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨3725, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1575941, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8665280, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4462784, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2365632, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4721669, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨17304581, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2624517, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8915981, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8665091, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4462595, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2365443, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨6467, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨2097798, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2229446, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨1310918, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨792585, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3408448, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4718598, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨17301510, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨8912910, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨852998, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨795654, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨820238, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2103875, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨804224, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨853376, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨796036, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨820620, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1316867, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1376832, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3473, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3977, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨4001, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66117, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨918912, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨796544, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨821120, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨16802, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨4457056, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨131466, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1446464, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311304, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨17795, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨66947, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨132483, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨10115, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨34691, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨67136, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨133504, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787337, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨787361, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1311107, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4459526, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨17042438, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2362374, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨8653838, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1638979, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4459904, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨17042816, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨2362756, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨8654220, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4456646, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨17039558, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2359494, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨8650958, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1577987, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1074819, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1590275, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1123971, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1639427, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨9859, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1582083, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨34435, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3703811, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨793160, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1052313, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1180697, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1575953, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3721, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨132105, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1575945, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3745, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨132129, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3673121, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨795206, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨786758, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨4718801, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨6345, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1639040, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17039680, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2359620, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨805184, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨854336, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨796996, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨821580, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨9225, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨822080, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses044 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨797504, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨796681, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4736003, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2630659, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨787274, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2368512, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨67907, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨4459538, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses045 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4474883, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨8912914, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4718610, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2621490, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨820242, ⟨[(2,5), (3,5), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨795698, ⟨[(2,5), (3,5), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨836618, ⟨[(2,5), (3,5), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1442824, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses046 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6341, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨2363779, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8663427, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4456835, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1376899, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4721984, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨17304896, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2624836, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses047 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8916300, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043 ++ witnesses044 ++ witnesses045 ++ witnesses046 ++ witnesses047

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A7kVAW5BAISNADnRAAePAAHDAAAAAAJXAAAEAARnAAMlAABeAAOFAAAGAAQZAAAKAAAOAAbpAAUlAAAwAAWFAAAGAAYHAAAeAAaZAAAKAAAOAAdFAAAGAABiAA8lAAhpAAAwAApDAAkXAAA4AAmnAAA0AAoZAAAKAAD4AArFAAAGAAzTAAynAAvXAAAuAAxZAAAKAAAOAABiAA3XAA2nAAAuAABiAA7nAA6ZAAAKAAAOAABiACcTABrDABAXAAA4ABUnABDpAAEUABFFAAAGABHZAAAKABJLAABGABLHAABEABNbAABOABPfAABQABRJAAAaABTdAAAgAABAABWHAABEABYLAABGABaZAAAKABcbAABOABqpABffAABQABhhAAAkABjdAAAgABpvABmFAAAGABoJAAAaAABAAAFWAACmABtHAABEABvFAAAGACRXACAnABzpAAAyAB1LAABGAB3ZAAAKAB5fAABQAB7bAABOAB9dAAAgAB_JAAAaAABAACCLAABGACQpACFbAAAmACHJAAAaACPrACKfAAA6ACMZAAAKACOdAAAgAABAAAA8AABiACTLAABGACXnACWZAAAKAAAOACbpACaZAAAKAAAOAABiADCDACfXAAA4ACxnACipAAEUACkFAAAGACmZAAAKACotAAGSACwbACrjAABMACtdAAAgACvrAAKKAACMAACaAC_pAC0HAAAeAC2ZAAAKAC8LAC5jAABMAC7bAAAmAACaAC-bAAAmAACaADBZAAAKAAD4ADEFAAAGADeXADZnADIpAAAyADYHADLZAAAKADXLADOjAABMADQdAAAgADStAABCADUJAAAaADWbAAKAAACsAACwAABIADdHADcpAAAeAABiAABIADmHADhpAAAeADlnADkZAAAKAAAOAABiAABIAFtPADqDAAAAADsXAAAEAEunAENFADwlAABeAEKHADzZAAAMAD1TAAByAD3pAACEAD5jAAG4AEJLAD8bAAGmAEIJAD_tAAG6AEBdAAGGAEDfAAGoAEFrAAEoAEHvAAG-AAGiAAFgAAEeAEMZAAAMAAFiAEtZAEWpAERlAABeAETHAACEAEVbAADgAAE2AEYHAAFyAEsbAEbLAAFOAEdlAABeAEfTAADSAErjAEqdAEjJAAAUAElrAAEmAEntAAFSAEpvAAFQAAE6AAEyAAEeAAE2AAAOAFMFAFJpAEylAAD6AE0ZAAAMAE4TAE3HAAByAAFiAFIHAE7jAAG4AFHLAFGvAE_bAAGmAFFJAFErAFDtAAE6AAFYAAC2AAFgAAFcAAEeAAFiAFLZAAAMAAD4AFspAFrZAFQlAABgAFSHAAFyAFWTAFVbAADSAAE2AFYJAAAUAFqvAFdLAFcbAAFOAAE2AFpdAForAFntAFmjAFlbAFkfAAGiAAE4AAE2AAEeAAHkAAA8AAEyAAHoAAAOAABiAHPDAFwXAAA4AGenAF9pAF0lAAA0AF2FAABiAF6TAF5ZAAJEAAAQAF8ZAAJEAAAQAGDFAGAlAAA0AGCZAAAMAAAQAGdZAGcbAGHlAAA0AGJTAADSAGLrAAFuAGNHAAFyAGbdAGQtAAFsAGajAGTLAAFOAGVJAAAUAGZfAGYvAAFqAAE6AABqAAGMAABmAABoAAAQAHOpAGnlAGkTAGjZAABgAAAQAGmZAABgAAAQAG3TAG2ZAGrHAAByAGtFAAAMAGvbAADSAG1jAGyLAACIAG0hAAIgAABYAAGMAAAQAHNZAG6FAAAMAG8HAAFyAHMjAHLbAHALAAFOAHKdAHJfAHIrAHHtAHGvAAGiAAF0AAFEAAD-AACeAABmAACaAAGMAAAQAAGsAIRFAIOXAHxnAHUlAAAuAHuHAHXpAAHCAHZTAAByAHbZAAAMAHdbAAGmAHtLAHgjAAG4AHsJAHjdAAGGAHlfAAGoAHnrAAHOAHptAAHKAHrvAAHQAAGiAAAYAACwAHwpAAHCAAD0AINpAH0lAAD6AH6TAH3HAAByAH5ZAAAMAAF2AIMHAH9ZAAAMAH_bAAGmAILLAICjAAG4AIKvAIJJAIIrAIHtAAE6AAFEAAFGAAAYAAFCAACwAADuAAGsAIQZAAAMAAAQAAACANulAKJDAIWnAAA0AIYXAAA4AJWpAJBPAIcRAAIoAIeFAAD6AIgZAABgAIwTAIjbAADWAIlHAACAAIvrAIoLAACUAIqJAAB-AIsfAADaAIudAADUAABAAAC2AIyHAACAAJArAI1bAADWAI_vAI4LAACUAI6JAAB-AI8dAADUAI-fAADaAABAAAFWAAC2AJDZAABgAJFFAAD6AJVRAJIbAADWAJKHAACAAJUrAJNLAACUAJPdAADUAJRfAADaAJTJAAB-AABAAAC2AAAQAJuPAJtZAJaRAAF6AJcFAAAMAJsbAJfHAAFyAJhrAABsAJjLAAFOAJlvAAFMAJrdAJoJAAAUAJqtAABkAAE6AACiAACmAAD4AKIZAJxFAAAMAKHRAKGbAJ1rAABsAJ3HAAFyAKFdAJ6LAAFOAKEfAKDhAJ-JAAAUAKAtAABkAKCvAAFMAAE6AACkAACoAACiAACmAAGsAAD4AMBFALEXAKNnAAAuAKPpAAD6AKpPAKoHAKTRAAGCAKVZAAAMAKXTAAHAAKZbAAGmAKbjAAG4AKnJAKerAADkAKgdAAGGAKifAAGoAKktAAGaAKmvAAGeAAGiAADoAAD2ALDHAKsZAAAMALCRAKvbAAGmALBJAKyjAAG4AK0rAADkALALAK3hAAGkAK5dAAGGAK7fAAGoAK9tAAGaAK_vAAGeAAGiAADsAADoAAGsAAD2ALGpAAD6AL-nALhPALKRAAEiALMZAAAMALgHALPbAAGmALRjAAG4ALfLALUrAADkALeJALXdAAGGALZfAAGoALbtAAGaALdvAAGeAAGiAAEYAAEeAAFiAL7HALkZAAAMALmbAAGmAL6RAL5TALqjAAG4AL4LALtrAADkAL3JALwdAAGGALyfAAGoAL0tAAGaAL2vAAGeAAGiAAEYAAEeAACaAAAQAL9ZAAAMAAFiAMAZAAAMAAD4AMzXAMEnAAAuAMypAMZPAMIRAAGOAMKHAACAAMYrAMNZAABgAMPbAADWAMRJAAB-AMTLAACUAMVdAADUAMXfAADaAABAAAA8AMbHAACAAMxrAMeZAABgAMwRAMvTAMiJAAB-AMkbAADWAMutAMtvAMoLAACUAMqdAADUAMsfAADaAABAAAHoAAHkAABIAAACAAA8AABiANpnANOPANNZAM4RAAD8AM6pAABgAM8HAAFyANMbAM_LAAFOANBrAABsANLjANKdANFJAAAUANHtAABkANJvAAFMAAE6AAEyAAEeAAE2AAAOANoZANRpAABgANnRANUHAAFyANmTANlbANYLAAFOANarAABsANkjANjdANeJAAAUANgtAABkANivAAFMAAE6AAEyAAEeAAE2AABIAAACAAAOANtpANsZAABgAAAOAABiAQqDANxXAAA4APtnAO4PAORRAN2pAAGsAOKTAN5FAAACAN7ZAAF6AN9bAAIcAN_jAAIaAOBJAAAYAODdAAIWAOFfAAIeAOHHAADuAOJLAACwAABAAOMZAAF6AOOFAAACAOQjAAIaAAISAO3pAOUFAABiAOWZAAJEAOmTAOZbAAJOAOlrAOcJAADmAOeHAADuAOgLAACwAOifAAJSAOkdAAJIAABAAAFAAO2rAOpbAAJQAOrJAADoAOtLAADsAO1tAOwdAAJIAOyHAAD2AO0fAAJUAABAAAE-AAFAAAAwAPQpAO7ZAAJEAO9FAABiAPPRAPAbAAJQAPCJAADoAPOrAPFLAADsAPNTAPIHAAD2APKdAAJIAPMfAAJUAABAAACaAAHIAAAQAPsRAPlZAPUFAAAMAPkbAPXrAAFuAPjTAPaHAAFyAPcJAAAUAPeLAAFOAPgtAAFsAPivAAFqAAE6AAHiAACcAPrbAPoFAAGmAPqrAAKKAAHIAACcAAAwAQJRAQIPAPxZAAF6AQDTAP0bAAIcAQCpAP3HAADuAP5FAAACAP7LAACwAP9fAAIeAP_JAAAYAQBdAAIWAABAAACmAQHpAQGHAAD0AAJWAAD4AABeAQpPAQSTAQRZAQOFAAAMAQQbAAJOAAJ8AAFUAQoZAQnpAQWFAAAMAQmbAQZHAAFyAQlfAQcLAAFOAQktAQjdAQirAQhvAAGiAAF8AAJ2AAJ4AAE-AAJ-AAJ8AAAwAAFUAABeATUFARrXARMnAQvpAAHCAQzPAQyRAAGCAAAwARLHAQ2ZAAAMARKRARHTAQ6jAAG4AQ8bAAGmAQ-dAAGGARArAAHOARCfAAGoAREtAAHKARGvAAHQAAGiARJbAAGmAAG2AAAwAADyARqPARPRAAGCARVTARSHAAHAARUZAAAMAAGWARpHARYZAAAMARopARbbAAGmARnLARejAAG4ARmvARlJARkrARjtAAE6AAE-AAFAAAF-AAE8AAGAAAAwAAKMAABeARtZAAAMAS7RASmnASJPASIHARzjAAG4AR1pAAGsASHTAR4bAAGmASGLAR7rAAD-ASFJAR-dAAGGASAfAAGoASCtAAFEASEvAAF0AAGiAAEYAAEeAAISAAFiASdpAScHASNbAAGmASPjAAG4ASbLASaTASZJASYrASXtASWvAAE6AAHEAAHGAAHIAAFgAACaAAEeAAFiASjTASiHAShbAAGmAACcAADyASlbAAGmAACaAS6pAS5HASqbAAGmAS4PAStjAAG4AS3LAS2JAS1vAS0rASztAAE6AAFYAAC2AAFWAAFgAAEeAABeAAFiAAD4ATTPATSnATRHATAjAAG4ATCbAAGmATQLATPpATOvATHhAAGkATNJATMrATLtAAE6AAE-AAFAAAFgAAE8AAAwAAEeAAFiAAFUAAAQAWCPAUzXAUWnATvRATapAAGsATqTATdZAAAQATfHAAIAAThLAAICATjdAABmATlJAAH-ATnbAACaATpfAACeAABAATsZAAAQATujAAIiAAISAUVpATyZAAD4AUCTAT1HAAJeAUBrAT4bAACaAT6LAAJkAT8dAACMAT-fAACeAUAJAAJcAABAAAFAAUUrAUFHAAJiAUHLAAJoAUTtAUSvAULdAACiAUNJAAJcAUPbAACmAURfAACoAABAAAF8AAE-AAFAAAAwAUyRAUrTAUaHAAIAAUqpAUdLAAICAUfJAAH-AUprAUibAABoAUkdAABmAUmfAABqAUoZAAAQAABAAAA8AABiAUxpAUuJAAH-AUwbAABoAAJqAABiAAJsAVnnAVmZAVLRAU4HAAFyAU6pAAGsAVKTAVJjAU-LAAJmAVIdAVBvAAF0AVDJAAAUAVFrAAFGAVHtAAFEAAE6AAEyAAEsAAIUAVNHAAFyAVlpAVSLAVRbAAFOAAE2AVkdAVjjAVitAVhhAVYTAAJyAVgbAVffAVerAVdvAAGiAAF8AAJ2AAE4AAE2AAE0AAE-AAEeAAEyAAAwAAAOAWBRAWApAV_ZAVsHAAFyAVwLAVvbAAFOAAE2AV-dAVzJAAAUAV9tAV8rAV7vAV6bAV5fAAGiAAE4AAE2AAHoAAA8AAHkAAEyAAAOAABiAAJsAW4RAWbXAWanAWZpAWIHAAJiAWYTAWLZAAD4AWXrAWOLAAJoAWQdAACiAWSJAAJcAWUbAACmAWWfAACoAABAAAJAAABIAAHeAABeAW3pAW2ZAWfHAAFyAW1TAW0nAWlLAWkbAAFOAAE2AWzdAWyjAWxbAWwfAWvrAWutAWtvAAGiAAJCAAI8AAJAAAE4AAE2AAEeAAEyAABeAABIAAAOAAHeAAACAqPNAeelAZ7RAXOPAW_nAABeAXHDAXCXAAAEAXEpAAAwAXGZAAAKAAD4AXJXAAAEAXLpAAAwAXNZAAAKAAD4AXQpAAAwAYmnAX1DAXUXAAAuAXoTAXXFAAJsAXZZAAAKAXbfAABQAXdbAABOAXfJAAF-AXhLAAGAAXjhAAAkAXlHAAKMAXndAAAgAABAAXqFAAJsAXsZAAAKAXuJAAF-AXwdAAAgAX0bAXzrAAKOAACMAACaAX3XAAAuAYTTAX6ZAAAKAX8bAABOAYSFAX_jAABMAYRLAYCfAABQAYEtAAE-AYQHAYHhAAAkAYJrAAJ2AYPJAYMdAAAgAYOvAAF8AAGiAAEYAAEsAAEeAAAOAYVZAAAKAYlFAYkbAYZrAAJ2AYjHAYcjAAAqAYiJAYhLAYgdAAAgAACMAACwAADmAADuAACaAAAOAZGDAZDXAYqFAAAIAY8TAYtZAAAKAYvLAAEcAYxbAABOAYzfAABQAY1hAAAkAY3HAAEqAY5JAAAiAY7dAAAgAABAAY-ZAAAKAZAtAAE-AZChAAAkAAJyAZFZAAAKAAD4AZoTAZlXAZOrAZLZAAAKAZNFAAJ2AABiAZQtAAE-AZkFAZjJAZUbAABOAZWfAABQAZYhAAAkAZiHAZbjAAAqAZdZAAAKAZfdAAAgAZhvAAF8AAGiAAD2AADoAAA8AZnZAAAKAAD4AZ4XAZ3FAZsrAAJ2AZ2JAZ1HAZwZAAAKAZ0LAZzhAAAkAAJyAACwAADuAADmAABiAZ6ZAAAKAAD4Ab5PAbEDAahpAaAXAAAEAaCnAABeAaMTAaFrAAHiAaHbAADSAaJHAADuAaLZAABgAAC2AaOZAABgAagrAaRLAADKAaTFAAHeAaVJAADIAaXbAADWAafvAaaHAADyAacdAADUAaefAADaAABAAAFWAAC2AajXAAAEAalnAABeAbDZAawTAaprAABsAarHAADuAatLAACwAavbAADSAACmAayFAAAcAbCbAa1rAABsAa3LAAC-AbBdAa6HAAG0Aa8JAACuAa-tAABkAbAvAAFMAAE6AACiAACmAAD4AbGXAAAEAbInAABeAbkpAbLZAABgAbTTAbObAADSAbSFAbRHAAIUAAFiAAAOAbjFAbiLAbhvAbgHAbfrAbeJAbbbAADWAbdtAAE6AAFYAAFgAAC2AAFiAAFcAAFeAAAOAb4ZAb3FAborAABsAb2JAb1LAb0bAbtTAADSAbzHAbydAbxfAABAAACoAACiAAD2AACmAADsAADoAABiAAD4AdVDAccXAb9nAAAuAcbpAcETAcBrAAHiAcDZAABgAAFGAcGZAABgAcKFAcJrAAIuAAFGAcarAcNbAADWAcPHAAEuAcRJAAEaAcTLAAEgAcZvAcWdAADUAcYfAADaAABAAAFCAAD-AAGsAdMnAcppAckTAchbAADSAcjZAABgAAAQAcmFAABiAcoZAABgAAAQActFAcsbAAHsAABoAdLZAc2TAcxrAABsAczJAAFoAc1bAADSAABoAdKbAc5JAAFoAc7rAABsAdJdAdIfAc_HAAFkAdHjAdCLAAFmAdEtAABkAdGvAAFMAAE6AAGMAABqAABmAABoAAAQAdUpAdRTAdQZAABgAAAQAdTZAABgAAAQAAGsAd7pAd0XAdZnAAAuAdhTAdcbAADSAdeZAABgAdgrAAHiAAFGAdzFAdkZAABgAdyHAdnbAADWAdxLAdwvAdvJAdurAdttAAE6AAFEAAFGAAAYAAFCAACwAADuAAACAd4TAd3ZAABgAAAQAd6ZAABgAAAQAd_XAd-nAAAuAAGsAednAeKTAeJZAeErAABsAeIjAeHbAADSAABoAAIiAAAQAecZAebbAeOrAABsAeaFAeZLAeYHAeXJAeWdAeVfAABAAABqAABmAAAYAADuAACwAAACAABoAAAQAAGsAmMDAg7PAe0RAejXAAAEAepnAempAAGsAeoFAAACAAD6AexpAesHAAD0AeuFAAACAewbAAAmAAGwAezFAAACAAD6Ae2XAAAEAf8nAffpAe6FAABiAe8JAADoAfOTAe_bAADSAfBHAADuAfNrAfELAACwAfGhAADeAfIZAAEmAfKfAADYAfMdAADcAABAAADkAfQHAAD2AfULAfTrAADsAADkAferAfXZAAEmAfZbAADgAfbdAADcAfdfAADiAABAAADkAf7FAfkTAfjHAABIAACAAf6JAfnrAAA8Af5HAfqZAAAcAf4LAfttAAHkAfvvAAHoAfxjAADGAfzbAAC-Af1dAACuAf3fAADCAAGiAACUAACAAAB-AAD6AgiFAf_ZAAAcAghpAgGTAgDbAADSAgFHAABIAAHgAgcLAgbrAgaJAgLjAADEAgNbAAC-AgZvAgYHAgRdAACuAgTfAADAAgVhAAC4AgXtAAE6AAFYAAHgAAFWAAAWAAC2AggJAgfdAACuAAFaAAAWAAD4Ag6pAg5ZAgmHAAG0Ag4bAgpTAADSAgrLAAC-Ag3dAguJAACuAg2fAg1rAg0tAgzvAAGiAAGeAAGaAADkAAGyAAFaAAGwAAASAAD6Ai7XAheRAg_FAAAIAhdpAhCnAAAyAhUTAhFbAAAmAhHHAAEqAhTrAhKfAAA6AhMJAAAiAhOLAAEcAhQZAAAKAhSdAAAgAABAAADkAhcHAhXjAAAsAhZZAAAKAhbbAAAmAAEwAAEkAAD6AicnAh7FAhipAABiAhkZAAAOAh6HAhnTAAEqAh5JAhqvAAHoAhsrAAA8AhutAAHkAh4LAhxdAAEyAhzjAAEeAh1bAAE2Ah3fAAE4AAGiAACUAAB-AACAAibpAh-ZAAD4AiMTAiBHAAD2AiDJAADoAiFbAACmAiHLAAEcAiJdAACiAiLfAADYAABAAiOHAAD2AiQJAADoAiSdAACiAiarAiVLAADsAiXbAACmAiZfAACoAABAAADkAAD6Ai6FAilTAigZAAAOAiibAADSAikLAAEcAAFIAinZAAAOAi5pAi4LAi3HAisjAAEeAiudAAEyAi2vAi1JAi0rAiztAAE6AAFEAAFGAAFKAAF0AAIkAAImAAGsAAEiAk7nAkARAjdpAjAFAABiAjWTAjDbAAAmAjFfAABQAjVrAjIHAAD2AjKJAADoAjMZAAAKAjOhAAAkAjQjAAA-AjSLAADsAjUdAAAgAABAAADkAjYHAAD2AjcrAjbfAAA6AACeAADkAj_FAj2TAjhfAABQAjjrAAA8AjlbAABOAj1HAj0JAjptAAHkAjrvAAHoAjthAAAkAjvjAAAqAjxZAAAKAjzdAAAgAAGiAAB-AACAAj-JAj5rAAA8Aj7tAAHkAj9dAAAgAACMAAB-AAD6AkeFAkDpAABiAkJTAkGrAAA8AkIbAADSAABoAkLrAAA8AkdbAkcJAkbdAkafAkRtAAHkAkZHAkUvAAHoAkYLAkXZAABAAAAQAACUAACAAABqAABmAAB-AABoAk6pAklTAkiHAAD2AkkhAAIgAABYAknHAAD2AkpJAADoAk5jAk4rAk3ZAk2bAk1dAk0fAkztAkyvAAGiAAGeAAGaAACeAABmAACaAAAQAADkAAGMAAD6AlvRAlmpAlZTAlAbAAAmAlYFAlDZAAAKAlXHAlGfAAAoAlIjAAAqAlKdAAAgAlWvAlNhAAAkAlVJAlULAlTrAlStAAE6AAFYAAC2AAFaAAAWAAFWAAHgAAGwAljFAlcZAAAKAliHAlfjAAAqAlhfAAAoAACeAAHgAllbAAAmAACaAluFAlrTAlqZAAAKAAD4AltZAAAKAAD4AAD6AmLFAmKpAl7TAl6ZAl1bAADSAl5dAl4hAAIgAABYAABmAAAQAmJZAmIdAmHbAmGfAmFHAmEJAmDLAABAAAImAAFKAAIkAACeAACaAABmAAAQAAGsAAEiAnsXAm7RAm6nAmRpAAAyAmTPAAAEAmrTAmqFAmXZAAAKAmZfAABQAmbbAABOAmpHAmehAAAkAmgjAAAqAmidAAAgAmkrAAKyAmmtAAKuAmovAAK0AAGiAACAAAD6Am5FAm4HAmvrAAKyAm3JAm2LAmztAAKuAm1hAAAkAAKsAACUAAB-AACAAAD6AAA0Am9PAAAEAnrnAnqpAnBZAAD4AnpFAnYTAnFbAACmAnHdAACiAnXLAnKhAACkAnWHAnVrAnOfAACoAnUJAnTtAnSvAAE6AAKoAAKqAAAYAAKmAAF2AAF4AnoHAnnLAnmrAndbAACmAnlvAngdAACiAnkJAnjtAAE6AAKqAAAYAAKoAAKmAACwAADuAAACAAIoAAA0AqOnAofRAocpAnxPAAGsAoLTAn0bAAAmAoKFAn3ZAAAKAn5fAABQAn7jAABMAoJLAoIHAn_hAAAkAoHtAoGJAoFrAoEvAAE6AAHSAAHWAAFgAAHUAAEsAAEeAAE2AoXFAoWHAoPjAAAqAoRZAAAKAoVLAoUfAAAoAACeAACwAADuAobHAoaZAAAKAAAOAABIAoeZAAAKAAH6ApxPApcpAo3ZAo0FAovTAombAADSAoohAADeAoqrAAEmAosdAADcAoutAAFSAAKUAoxdAADcAoztAAFSAAKUAo2bAADgAAE2ApbFApMTAo7bAADSAo9hAADeApLLApKHApJrApCfAADYApItApHJApGvAAE6AAHSAAFgAAHUAAHWAAFiAAFwApaLApZHApYrApXtApWJApTbAADgApVvAAE6AAHSAAFgAAHUAAHWAAFiAAFeAAAOApwZApvFApgrAAEmApuLAptbApkTAADSApsHAprJApqdAppfAABAAAEOAAECAAB-AACAAAEKAACUAAD6AAH6AqNpAqMFAqLZAp-TAp9dAp4bAADMAp8jAp7hAAIgAABYAAIiAABmAqKLAqJHAqIdAqHJAqGbAqFfAABAAACeAACaAAAYAABmAADuAACwAAAQAAACAAIoAAA0A0tlAxaDAsrXAqUnAAAuArWPAqzRAqYpAAGOAqaFAAACAqcZAAAQAqqTAqfLAACwAqhHAADuAqjJAAAYAqlbAACaAqndAABmAqpfAACeAABAAqyHAqtjAAEsAqvdAABmAqxhAABYAAIEAAByArVFArMHAq3TAABIArLLAq6pAAEuAq8ZAAAOAq-dAAEyArAjAAEeArCbAAE2ArEtAAIqArGfAAE4ArIrAAIuArKvAAIwAAGiAABGArUTArTpArQrAAHaArSZAAAOAAGYAAAeAABEAAAGAsGFArrpAraZAAAOArcHAAEuArqRArfrAAIuArhdAADUArjJAAEaArlbAADWArnhAADQArptAAIqAAJuAAGYAsFRAruZAAAOAsEHArxrAAIuAsDLAr0dAAEyAr2tAAIqAsCJAr5jAAEeAr7hAAE0Ar9bAAE2Ar_fAAE4AsBvAAIwAAGiAACCAACqAACEAAGsAsepAsdRAsKZAABgAsMHAAEuAscrAsPJAAEaAsRLAAEgAsbTAsUbAADWAsatAsXdAADUAsZfAADaAABAAAG6AAByAAEoAAAGAsqRAspHAsiZAAFiAsorAsnJAsmtAAKSAAG6AACCAAEoAACEAAAGAu_nAtoPAtLRAswFAAACAsypAAGsAs0ZAAD8AtCTAs3JAAAYAs5dAAHyAs7HAADuAs9bAAIIAs_LAACwAtBfAAIKAABAAtEJAAAYAtKHAtHdAAHyAtJhAAH0AAIEAABuAtnFAtOpAABiAtmHAtjLAtSZAACGAtiJAtVTAABIAtXbAAHsAtZfAAHuAtbrAAA8AtdtAAHkAtfvAAHoAthdAAFmAAGiAAAaAtlTAABIAABGAAAeAAAGAtupAtrFAABiAttZAABgAAKkAuwRAuTFAuKHAtzZAACGAuHLAuEJAt3bAAHsAt5fAAHuAuDTAt8rAAA8At-tAAHkAuAvAAHoAuCdAAFmAAGiAACaAuGdAAFmAABwAuJfAAHuAABcAuOJAuNZAACGAAJwAuSTAuRZAACGAAJwAABuAuXJAuWZAAFoAAKkAubHAuaZAAFkAAKkAuvTAuuZAutdAugLAAFmAusjAurhAuqbAulrAABsAuntAABkAupvAAFMAAE6AABaAAB2AAB6AABwAAJwAABuAu-HAu5LAu4FAu3JAu2ZAACGAAAQAAAaAAAGAu9FAu8ZAACGAAAQAAAGAAAeAwhPAvwpAvXRAvEZAABgAvGHAAD0AvWTAvVrAvKbAADWAvMLAACwAvOFAAACAvQJAAAYAvSdAADUAvUfAADaAABAAAC2AAByAvdTAvaZAABgAvcHAADuAAGYAvfZAABgAvvLAvuHAvtrAvkbAADWAvsvAvrFAvqJAvptAAE6AAFYAAAaAAAGAAFWAAC2AABEAABGAwIRAwHZAv0HAAF2AwGTAv3rAABsAv5LAACwAwFbAv8vAAFMAwEdAv_FAAACAwBJAAAYAwDtAABkAAE6AACiAACmAAByAAD4AwgZAwbLAwMTAACwAwaHAwZbAwQrAABsAwYFAwXdAwWJAwVfAABAAACoAAAaAACiAAAGAACmAAAeAwfTAwerAABsAAA2AABGAAD4Aw7pAw4RAwlZAABgAw3FAwobAADWAw2HAw1LAwsdAADUAw0JAwzvAwyrAwxtAAE6AAFYAAC2AAFWAABwAABaAAJwAAKkAw6ZAABgAAAQAxZRAxYZAxXHAxArAABsAxWLAxVJAxMTAxLFAxKbAxJdAxIfAABAAACoAACiAACmAAEoAxUbAxTFAxSdAxRfAABAAACeAACMAAEoAACaAACCAACqAACEAAD4AAGsAywXAxdnAAAuAx_RAx-PAxhpAAGOAx9FAx8HAxlrAAI4Ax7JAx2TAxpjAAGMAxrZAAAQAxtbAACaAxvdAABmAxxfAACeAxztAAI0Ax1vAAI6AAGiAx6LAx5hAABYAAIyAACIAADoAAD2AABiAAAAAyvPAyupAybTAyEZAABgAyGbAACaAyaFAyZJAyWLAyVrAyMdAACMAyOfAACeAyUHAyTtAySvAAE6AAGQAAGSAAGYAAGUAyYdAADUAABSAAAaAAAGAytLAyeZAABgAysHAyrFAyqJAyprAykbAADWAyotAynvAAE6AAGQAAGSAAGUAAAaAAAGAABEAABGAAEUAAAAA0sPA0NRAzUnAy1ZAAD8AzPTAzOFAy5pAAGsAy7bAAH2Ay9jAAIGAzNHAzMLAzBfAAH4AzDrAAD-AzLJAzGdAAHyAzItAAFEAzKvAAF0AAGiAAEYAAEeAAEsAAAOAzTFAzSbAAH2AAEIAAAOAzqpAzXZAABgAzpFAzabAADWAzoTAznJAzmHAzlLAzkrAzjvAzitAAE6AAFYAAFWAAC2AAFwAAFiAAFgAAEIAAAOA0MZA0LFAz8TAzvrAABsAz7JAz6LAz5HAz4bAz3dAz2fAABAAACoAACiAACmAAD2AADsAADoA0KbAz_rAABsA0JJA0ILA0HHA0GfA0FdAABAAACiAACoAAByAACIAADoAACmAABiAAD4A0rZA0QpAABgA0qnA0jLA0iHA0hFA0WTAAEQA0gbA0ZrAABsA0fJA0edA0dfAABAAAEMAAESAAAaAAEIAAAGAAAeA0pTA0odA0nHAAEQAAAeAABSAABGAAEUAAHYAAAAA4zRA20PA1tXA1KDA0zFAAACA1JpA02nAAGsA04HAAD0A1ITA07LAACwA09bAABoA1HrA1AJAAAYA1CdAABmA1EfAABqA1GZAAAQAABAAADkAAByAAD6A1snA1NpAAGsA1jTA1iFA1RZAAAQA1TdAABmA1VrAAD-A1hHA1YjAAGMA1abAACaA1cfAACeA1etAAFEA1gvAAF0AAGiAACAAAD6A1rFA1qHA1nZAAAQA1pjAAGMAAISAAByAAD6AAA0A2TDA10nA1xFAAACA1zpAAGsAAD6A2QpA13FAAACA15HAAD0A2PZA1-LA19bAAF4AAGwA2OTA2NbA2CJAAAYA2MdA2LfA2KrA2JtA2IvAAGiAAGeAAGaAADkAAGyAAFaAAGwAAByAAASA2SFAAACAAD6A2znA2WpAAGsA2qTA2pFA2oZA2brAAD-A2nLA2mHA2lJA2kbA2jdA2ifAABAAAEOAAECAAEKAAB-AACAAACUAAH6AAD6A2yFA2xZA2wbA2vrAAD-AAHiAAEIAAH6AAD6AAA0A30XA3zDA3ynA3ZFA26pAABiA28ZAAAOA3STA3RHA3QJA3BvAAHoA3DrAAA8A3FtAAHkA3PLA3IdAAEyA3KjAAEeA3MbAAE2A3OfAAE4AAGiAACUAAB-AACAA3YHA3XLA3WjAAEeAAISAACIAAByA3xpA3cZAAD4A3eHAAD2A3gJAADoA3mLA3jdAACiA3lrAADsAADkA3wTA3pdAACiA3rbAACmA3vfA3urAACoAADkAABAAAByAAD6AABeAAAAA4yDA4xnA4UpA35FAABiA37HAAD2A4TZA3-JAADoA4STA4DLA4CrAADsAADkA4RjA4QbA4PdA4OfA4NrA4MtA4LvAAGiAAGeAAGaAADkAABcAABwAABaAAB8AAByAAJwA4wFA4rTA4qHA4pJA4arAAA8A4oLA4dtAAHkA4nZA4gvAAHoA4mbA4ldA4kfAABAAACgAACOAACcAAHGAACUAAB-AACAA4vHA4urAAA8AAHiAAByAAD6AABeAAAAA6NDA5eXA5dFA46nA45pAABiAAAwA5GTA5FPA4-HAABIA5EpA5BLAACwA5DZAAAOAAGYAAAeAABeA5cLA5bHA5KZAAAOA5apA5ZPA5OjAAEeA5QdAAEyA5YvA5XJA5WrA5VtAAE6AAE-AAFAAAAaAAF8AABeAAAwAABEAABGAAAGA5knA5jpA5iFAABiAAAGAAAwA6MPA55TA54FA53pA52ZA5rLAACwA51dA5uHAABIA50tA5zJA5ybAACsAAKGAAAaAABCAABSAAFUAAAwAAAGA6LpA6KFA6JZA6ILA6HHA6GdA6FJA6EbA6DfAABAAAKCAAKEAAAaAAJ4AABEAABGAAFUAAAGAAAwAABeA7jPA7AXA6_nA6-pA6rTA6qFA6VZAAD4A6XbAACaA6ZdAACiA6pLA6chAACkA6orA6ffAACeA6nHA6mJA6ltA6kvAAE6AAE8AAE-AAAaAAGYAAFAAABSAAAGA69LA68FA6vZAAD4A67HA66vA6zdAACiA65rA64JA63tAAE6AAE-AAAaAAFAAAF8AABEAAAGAABGAAAwAAA0A7inA7hpA7gFA7fZA7ULA7JTA7IhAAJyAAKQA7THA7SdA7RJA7QbA7PfAABAAAEMAAEIAAAaAAESAABEA7eTA7ddA7cjA7btA7ahAAJyAAKQAABCAABUAABSAABGAAHYAAAGAAAwAAA0AAAABgQBBM7NBCelA-ZRA9ADA7rPAAAAA8PXA7unAAA0A7wpAAAwA7yFAAAGA70ZAAHYA8ALA73TAABGA75dAABSA77jAABUA79tAABCA7_hAAKQAAJyA8MTA8DHAABEA8FdAAESA8HJAAAaA8JbAAEIA8LfAAEMAABAA8OhAAKQAAJyA8RnAAA0A8TpAAAwA8nTA8WLAABGA8YFAAAGA8mZA8bHAABEA8dvAAF8A8ldA8grAAFAA8iJAAAaA8ktAAE-AAE6AACiAAD4A8pFAAAGA8_ZA8-bA89dA8uLAABSA88hA8xrAAFAA87fA80HAAGYA82JAAAaA84tAAE-A86vAAE8AAE6AACeAACkAACiAACaAAD4A9wXA9rnA9EPAABeA9YTA9HpAAAwA9JFAAAGA9LZAAFUA9NLAABGA9PHAABEA9RdAAJ4A9TJAAAaA9VbAAKEA9XfAAKCAABAA9aFAAAGA9cpAAAwA9eZAAFUA9qLA9hdAABSA9pHA9ktAABCA9mJAAAaA9obAAKGAACsAABIAACwA9tpAAAwA9vFAAAGAABiA9yFAAAGA-WnA-LTA92LAABGA94HAABEA-KZA97pAAAwA99PAABeA-JjA-IdA-BvAAF8A-DJAAAaA-FrAAFAA-HtAAE-AAE6AAEyAAEeAAAOA-NPAABeA-VHA-QpAAAeA-ULA-TZAAGYAAAOAACwAABIA-YpAAAwAABiBAZPA_aXA-dDAAAAA-fnAABeA-9pA-iFAAD6A-oTA-lHAAByA-nrAAHiAAA8A-qHAACAA-sJAAB-A-8rA-vLAACUA-7tA-yZAAHGA-6vA-1bAACcA-3dAACOA-5fAACgAABAAAHoAAHkAAA8A_ZFA_YHA_BZAAJwA_XJA_ETAAByA_ULA_HjAAB8A_JbAABaA_LdAABwA_NfAABcA_PrAADkA_RtAAGaA_TvAAGeAAGiA_WrAADkAADsAADoAAD2AABiA_cDAAAAA_enAABeA_4FA_hpAAD6A_3ZA_2HA_1JA_wLA_nTAAByA_vdA_ubA_rfAABAA_trAADkAACoAACmAACiA_0dA_zrAADkAADsAACiAADoAAD2AAD4BAYpBAXZBACTA_9HAAByA__LAACIBABjAAISAAEeBAEHAACABAGJAAB-BAWvBAVrBAUtBALLAACUBATdBASjBARbBAQfAAGiAAE4AAE2AAEeAAEyAAHkAAA8AAHoAAAOAABiBBhXBA8DBAdnAAA0BA7pBAoTBAhFAAD6BAjZAAH6BAlbAAEIBAnrAAHiAAD-BAqFAAD6BAsZAAH6BA6rBAvLAACUBAxHAACABAzJAAB-BA1bAAEKBA3dAAECBA5fAAEOAABAAAD-AAGsBBcnBBBpBBAFAAD6AAACBBbFBBaHBBFZAAASBBXLBBITAAByBBKbAAGwBBWJBBNdAAFaBBPfAAGyBBRrAADkBBTtAAGaBBVvAAGeAAGiAAAYBBZbAAGwAAF4AAD0AAACBBgFBBfpAAD6AAGsAAACBCFDBBknAAA0BCEpBBvTBBoFAAD6BBqHAAByBBuZBBtjAAISAAGMAAAQBBxFAAD6BCDZBCCdBCBrBB2HAACABCAjBB_bBB-fBB9tBB8vAAGiAAF0AAFEAACeAACaAAGMAAD-AABmAAAQAAGsBCdFBCIpAAD6BCcnBCbHBCMTAAByBCaLBCZbBCQrAADkBCYJBCXdBCWfBCVZAABAAAAQAABqAABmAAAYAABoAACwAAD0AAGsAAACBFyDBEdXBCiPAAAABDCRBClZAAHYBDBpBConAAEUBCwLBCrTAABGBCtdAABSBCvHAAAeAAEQBCyHAAAeBC0FAAAGBDATBC3bAAEIBC_rBC6JAAAaBC8dAAESBC-fAAEMAABAAABsAAEQAABgBD8nBDnpBDGZAAD4BDIFAABiBDYTBDLbAACmBDXrBDOJAADoBDQLAACIBDSHAAByBDUfAACoBDWdAACiAABAAABsBDmrBDbJAADoBDdLAADsBDfHAAD2BDhbAACmBDjdAACiBDlfAACoAABAAABsBD7ZBDqFAAAOBD6bBDtTAAEIBDvJAAFgBDxHAAFiBDzLAAFwBD1rAAC2BD3vAAFWBD5tAAFYAAE6AADWAABgBEcZBEDTBEAFAAAOBECbAAEIAAH2BEFFAAAOBEbpBEabBEZjBEKHAAEsBEMLAAEeBEYfBEXrBEQJAAEYBEWdBEVtBEUvAAGiAAF0AAFEAAHyAAD-AAH4AAIGAAH2AAGsAAD8BFxnBFQRBEhPAAAABEjpAAEUBE3TBEmLAABGBE2ZBEpHAABEBErFAAAGBEtJAAAaBEvrAAGUBE1bBEytAAGSBE0vAAGQAAE6AADWAABgBFPZBFObBE7FAAAGBE9JAAAaBFBLBFAdAABSAADUBFDrAAGUBFNdBFMfBFHHAAGYBFJtAAGSBFLvAAGQAAE6AACeAACMAACaAABgBFSPAAAABFwpBFVFAABiBFXHAAD2BFvrBFaJAADoBFgTBFdLAACIBFfhAAIyAABYBFujBFtZBFsbBFrdBFqfBFptBFovAAGiAAI6AAI0AACeAABmAACaAAAQAAGMAAI4AAGOAAAuBKiXBIPnBGuPBGVpBF4RAAGsBF6ZAAD4BF8HAACEBGUrBF_LAACqBGBJAACCBGLTBGEbAACaBGGFAAEoBGIdAACMBGKfAACeAABABGNFAAEoBGPbAACmBGRdAACiBGTfAACoAABAAABsBGZRBGYZAAAQAABgBGtZBGcFAAKkBGsbBGfHAAJwBGhLAABaBGrdBGkJAABwBGmvAAFWBGorAAC2BGqtAAFYAAE6AADUAADWAABgBHgpBHJRBGyZAAD4BG4LBG1TAABGBG3rAAA2AABsBHITBG7HAAAeBG9bAACmBHHrBHAFAAAGBHCdAACiBHEJAAAaBHGfAACoAABAAABsAACwBHLZAAD4BHfHBHOTAAByBHerBHdLBHSbAACmBHcvBHVdAACiBHbFBHaJBHZtAAE6AABkAAAYAAACAAFMAACwAABsAAF2BH6RBH1TBH0ZBHlLAABGBHnHAABEBHprAAC2BHzbBHsvAAFWBHuFAAAGBHwJAAAaBHytAAFYAAE6AADWAABgBH5ZBH4HAAGYAADuAABgBIOZBINHBH-TAAByBIArAAC2BIMbBILLBIKFBIJJBIIdBIHfAABAAADaAADUAAAYAAACAACwAADWAAD0AABgBJnPBJipBIhRBIUHAAAeBIaLBIXFAAAGBIZZAAAQAACGBIcFAAAGBIeJAAAaBIgZAAAQAACGBI_FBI8JBI5HBImTAABuBIoZAAJwBIqdAABwBI4LBItjAAB6BIvhAAB2BIxbAABaBI3rBI2tBI1vAAE6AAFMAABkAABsAAFmBI7ZAAKkAAFkBI-ZAAKkAAFoBJJHBJGJBJDTAABuBJFZAAJwAACGBJIZAAJwAACGBJhZBJOLBJNfAABcAAHuBJSJBJRdAABwAAFmBJgbBJffBJWTAACaBJerBJdtBJcvBJbdAAGiAAFmAAHoAAHkAAA8AAHuAAHsAACGBJmFBJlZAAKkAABgAABiBKFRBJqFAAAGBKEpBJtHAAAeBJxLBJwTAABGAABIBKDZBJ0JAAAaBKCTBKBbBKAfBJ_rBJ-tBJ9vBJ8dAAGiAAFmAAHoAAHkAAA8AAHuAAHsAABIAACGAABiBKhFBKgpBKfZBKSTBKRJBKMHAABuBKQdBKPhAAIEAAH0AAHyAAAYBKeJBKddBKcHBKbbBKaLBKZfAABAAAIKAACwAAIIAADuAAHyAAAYAAD8AAGsAAACBM6nBL5PBLKFBKzpBKoRAAAGBKqHAACEBKyZBKtrAAEoBKvJAACCBKxtAAG6AAKSAAFiBK1RAAAGBLJZBLIHBK5rAAEoBLHJBLGLBK9TAAByBLFbBLAtAAG6BLEdBLDfAABAAADaAADUAADWAAEgAAEaAAEuAABgBLmpBLNRAAGsBLlZBLQHAACEBLkrBLTLAACqBLjdBLitBLXJAACCBLhjBLghBLfbBLefBLdvAAGiAAIwAAE4AAE2AAE0AAEeAAIqAAEyAAIuAAAOBL4ZBL3HBLqRAAGYBL2rBL1dBL0JBLzbBLyhBLxtAAJuAAIqAADQAADWAAEaAADUAAIuAAEuAAAOBMdRBL8FAAAGBMGHBL_TAABEBMBpAAAeBMFrBMEZAAGYAAAOAAHaBMcTBMJLAABGBMbpBMaZBMZdBMYjBMXbBMWtBMVfBMUrBMTvAAGiAAIwAAIuAAE4AAIqAAE2AAEeAAEyAAAOAAEuAABIBM5pBM4FBM3ZBMqTBMjHAAByBMpjBModBMnhAAIEAABYAABmAAEsBM2LBM1HBM0JBMzbBMydBMxfAABAAACeAABmAACaAAAYAADuAACwAAAQAAACAAGOAAAuBYtlBRADBPhXBNAnAAA0BOwRBNfPBNEpAAIoBNGFAAACBNIZAAAQBNWTBNLLAACwBNNHAADuBNPdAABmBNRJAAAYBNTbAACaBNVfAACeAABABNYdAABmBNebBNbjAAIiBNdhAABYAAIgAADMBN1pBNiZAAH6BNkFAAD6BN0rBNnLAACUBNpbAAEKBNzTBNsHAACABNuJAAB-BNwdAAECBNyfAAEOAABAAADSAAEmBObZBN4FAAAOBOITBN7LAAFeBN9HAAFiBN_rAAHWBOBtAAHUBODJAAFgBOHbBOGvAAHSAAE6AADgBOabBOZhBOMLAAFwBOOHAAFiBOQrAAHWBOYfBOTtAAHUBOVJAAFgBOXvAAHSAAE6AADYAADeAADSBOfFBOebAAE2AADgBOlTBOkdBOjtAAKUAAFSAADcBOvbBOuhBOtrBOsdBOrtAAKUAAFSAADcAAEmAADeAADSBO0pBOzZAAH6AAAKBPgPBPHTBO8FBO5HAABIBO7ZAAAOAAAKBO-HAADuBPGjBPFZBPCLAACwBPEfAACeAAAoAAAKAAAqBPfbBPKFAAE2BPeZBPdfBPcjBPPLAAEeBPRHAAEsBPbhBPUtAAHUBPWJAAFgBPYrAAHWBPavAAHSAAE6AAAkAABMAABQAAAKAAAmAAGsBQTRBQSPBPlnAAA0BPnpAAIoBQRZBPqFAAACBP8TBPtHAADuBPvLAACwBPxrAAKmBP7bBP0vAAKoBP6dBP3JAAAYBP5tAAKqAAE6AACiAACmBQQbBQPdBQALAAF4BQOhBQDHAAF2BQFrAAKmBQNfBQIJAAAYBQKtAAKqBQMvAAKoAAE6AACoAACkAACiAACmAAD4AAAEBQVnAAA0BQ_pBQ-PBQnTBQaFAAD6BQcHAACABQmrBQfJAAB-BQhLAACUBQltBQkhAAKsAAAkAAKuAAKyBQpFAAD6BQ9ZBQ8fBQ7bBQuHAACABQ6hBQ5jBQ4dBQ3rBQ2tBQ1vAAGiAAK0AAKuAAKyAAAgAAAqAAAkAABOAABQAAAKAAAEAAAyBWSPBUTXBSUnBRhRBRGFAAEiBRIpAAGsBRYTBRLZAAAQBRNdAABmBRPbAACaBRRfAACeBRTHAAIkBRVJAAFKBRXLAAImAABABRaZAAAQBRgbBRddAABmBRfhAABYAAIgAADSBRrpBRkFAAD6BRoTBRnZAAD4AAAKBRqZAAD4AAAKBR5TBRwFBRvbAACaAAAmBR4ZBRzHAAHgBR3jBR2fAACeAAAoAAAqAAAKBSTbBR8FAAGwBSSZBR_HAAHgBSRfBSQjBSPdBSEvAAFWBSOhBSHJAAAWBSJLAAFaBSLrAAC2BSNtAAFYAAE6AAAkAAAgAAAqAAAoAAAKAAAmBTQRBSzFBSYpAAD6BSuTBStHBSsJBSdjAAGMBSfrAADkBShZAAAQBSjbAACaBSldAABmBSnfAACeBSptAAGaBSrvAAGeAAGiAADoAAD2BSyHBSxhAABYAAIgAAD2BTPpBTKTBTJrBS4bAABoBS6JAAB-BS8dAABmBS-fAABqBTItBTBHAACABTHvBTELAACUBTGZAAAQAABAAAHoAAHkAAA8BTOrBTNbAABoAADSAAA8AABiBT0pBTTFAAD6BTdTBTWJAAB-BTcrBTbtBTadAACMAAAgAAHkAAA8BTzfBTyrBTxbBTiHAACABTkJAAB-BTwtBTvvBTuhBTtjBTsZBTrdAAGiAAAgAAAKAAAqAAAkAAHoAAHkAABOAAA8AABQBUSFBT9TBT8HBT5rAADkBT7fAACeAAA6AAD2BURbBUQfBUBrAADkBUPHBUOJBUNZBUMhBULjBUKLBUJdAABAAAAgAADsAAA-AAAkAAAKAADoAAD2AABQAAAmAABiBVxRBU0nBUXFAAEiBUtTBUsZBUbpAAGsBUdLAAImBUfHAAIkBUrjBUqdBUjvAAF0BUlJAAFKBUnrAAFGBUptAAFEAAE6AAEyAAEeAAAOBUzZBUybBUxLAAFIAAEcAADSAAAOBVWFBU3pAAD6BVVZBVITBVHHBVGJBVFdBU-rAADkBVELBVDbBVCfAABAAACoAACmAADsAACiAADoAAD2BVUHBVTJBVSbBVRLBVQdBVPfAABAAADYAACiAAEcAACmAADoAAD2AAD4BVwpBVvZBVaHAACABVuTBVdJAAB-BVtvBVsrBVrtBViLAACUBVqdBVpjBVobBVnfAAGiAAE4AAE2AAEeAAEyAAHkAAA8AAHoAAEqAAAOAABiBWRFBV0pAAD6BWQnBV_TBV4HAAEkBV-jBV9ZBV8bAAEwAAAmAAAKAAAsBWPbBWOHBWDrAADkBWNfBWMJBWLLBWKZBWJdAABAAAAgAAAKAAEcAAAiAAA6AAEqAAAmAAAyAAAIBYaRBYZXBXUnBWvFBWYpAAD6BWaZAAASBWuHBWdbAAGwBWtTBWsLBWhdAAFaBWrJBWkfAAGyBWmrAADkBWotAAGaBWqvAAGeAAGiAACuAAC-AADSAAG0BXTZBWypAAD4BXOTBW5LBW2JAAAWBW4dAAFaAACuBW7rAAC2BW9JAAAWBXNjBXMbBXBvAAFWBXDHAAHgBXLdBXKfBXJhBXItAAFYAAE6AAC4AADAAACuAAC-AADEBXSbBXRHAAHgAABIAADSAAAcBXypBXXFAAD6BXvTBXaJAAB-BXurBXdHAACABXtZBXgLAACUBXstBXrvBXqjBXpbBXodBXnfAAGiAADCAACuAAC-AADGAAHoAAHkAAAcAAA8BXxHAACAAABIBYYFBYXJBYGTBYFHBYCLBX5rAADkBYBZBYAbBX_dBX-fAABAAADiAADcAADgAAEmBYErAADkAADsAAD2BYWbBYVHBYKrAADkBYULBYThBYSZBYRfBYQdAABAAADcAADYAAEmAADeAACwAADuAADSAADoAABiAAAEBYsXBYnnBYgpBYfFAAD6AAACBYmHBYlFBYkbAAGwAAAmAAACAAD0BYrpBYqFAAD6AAACAAGsAAAEBdRRBbUPBZ5DBZUpBZRXBY0nAAGsBZITBY3ZAAAQBY5bAABoBZHrBY8FAAACBY-LAACwBZAHAADuBZCJAAAYBZEdAABmBZGfAABqAABAAABsBZKZAAAQBZQrBZNjAAIiBZPbAABoAADSAABsBZTnAAGsAAAuBZcXBZZTBZYZAAAQAABgBZbZAAAQAABgBZ4nBZxTBZgFAAACBZwZBZjHAADuBZvbBZmLAACwBZovAAFCBZqJAAAYBZsrAAFGBZutAAFEAAE6AADWAABgBZ3bBZ2ZBZ1rAAFGAAHiAABgAADSAAAuBazXBaEnBZ9pAAGsBaBTBaAZAAAQAABgBaDZAAAQAABgBaopBalFBaIZAAAQBaeTBaLbAABoBadJBacrBaPdAABmBaRfAABqBabHBaUjAAGMBaaLBaZtBaYvAAE6AAFMAABkAAFmAAFkAABsAAFoBakrBajJBaibAABoAADSAAFoAABsBanbAABoAAHsBauTBatFBasZAAAQAABgAABiBaybBaxZAAAQAABgAADSBbTnBa2pAAGsBbOTBbNZBbKFBa7rAAD-BbJbBbIHBbHJBbGLBbBvAAFCBbFdBbEfAABAAADaAADUAAEgAAEaAAEuAADWBbMrAAFGAAIuAABgBbSrBbRZAAFGAABgAAHiAAAuBcKDBcJXBcInBbtpBbaZAAD4BbcFAABiBbsrBbfJAADoBbhLAADsBbjbAACmBbrTBbmHAAD2BbodAACiBbqfAACoAABAAADSAABsBcHZBcATBbxFAAAOBbzLAAFeBb1vAAFcBb3HAAFiBb5rAAC2Bb7JAAFgBb_bBb-tAAFYAAE6AADWBcGbBcDFAAAOBcFHAAFiAAIUAADSAABgAABeAAAEBcupBctXBcsnBcPZAAD4BcjTBciFBcTbAACmBchrBcgLBcXdAACiBcfHBceJBcdtBccvAAE6AAFMAABkAACuAAG0AAC-AABsAAAcBcrrBcqHBcpLBcobAACmAADSAACwAADuAABsAABeAAAEBdQXBdPnBdGTBdFZBc0rAAC2BdELBdDFBdCJBdBbBc6vAAFWBdAHBc_dBc-fAABAAADaAADUAADyAADWAADIAAHeAADKAABgBdOrBdNbBdMHBdLZAAC2AABgAADuAADSAAHiAABeAAAEBf_PBf-pBepnBeKDBdpTBdaXBdZZAAD4AAAKBdcFAABiBdorBdfJAADmBdhHAADuBdnZBdkLAACwBdmhAAJyAAAkAAAKAAJ2BdtXBdsZAAD4AAAKBeFrBeEtBdxFAAA8BdzJAADoBeDbBeCfBeBhBd4HAAD2BeAjBd_ZBd-dBd9vAAGiAAF8AAAgAAAKAAAqAAAkAABQAABOAAE-BeJZBeIFAABiAAJ2AAAKBeOXBeNZAAD4AAAKBeoFBeXTBeWZBeVtBeUhAAJyAAAkAAE-AAAKBenZBemLBelbBekfBejhBeiHBehJBegdAABAAAAgAAAiAAEqAAAkAABQAABOAAEcAAAKAAAIBfbDBfaXBe_TBe-ZBevFAAAOBexbAACaBe9rBe0HAADuBe8jBe3JAADmBe5LAACwBe7dAACMAAAgAAAqAAJ2AAAKBfZZBfYbBfDFAAAOBfXjBfGLAAEeBfWfBfVtBfKHAAEsBfUhBfTrBfOJAAEYBfSdBfRvAAGiAAF8AAAgAAJ2AAAkAAE-AABQAABMAABOAAAKAAAuBf9XBfqTBfpFBfoZBfnJBfmdBfjbAACaBflrAACMAAKOAAAgAAF-AAAKAAJsBf8FBf7ZBf6fBf5bBf4JBf3LBf2hBf1HBf0dAABAAAAgAAKMAAAkAAGAAAF-AABOAABQAAAKAAJsAAAuAAAwBgPnBgIDBgHXBgGpBgFZAAD4AAAKAAAwAAAEBgOXBgNpBgMZAAD4AAAKAAAwAAAEAABeBu4NBpdlBmiDBj5FBhMPBgXRAAACBg1XBgapAAHeBgcZAAAOBg0HBgfTAABIBghnAABeBgxLBgkdAAEyBgmjAAEeBgobAAE2BgqfAAE4BgsrAAJABgutAAI8BgwvAAJCAAGiBgzbAAE2AAFOAAFyBg3nAABeBg5pAAHeBhLHBg8TAABIBhKZBg_rAAJABhJLBhIdBhHJBhGbBhFfAABAAACoAACmAAJcAACiAAJoAAD4AAJiBicXBhpnBhQRAAJsBhSpAABiBhUZAAAOBhoHBhlLBhYdAAEyBhkJBhbtAAHkBhdrAAA8BhfvAAHoBhhbAAE2BhjfAAE4AAGiAAAUBhnbAAE2AAFOAAFyBhrZAAAOBiHRBiGHBhvpAAAwBiDLBhydAAEyBh0jAAEeBh2tAAE-Bh4hAAE0BiCTBh7bAAE2Bh9fAAE4Bh_rAAJ2BiBvAAF8AAGiAAJyBiFbAAE2AAFOAAFyBibHBiapBiLTAAIUBiNjAAEsBiZLBiQdAAEyBiYvBiXJBiWrBiVtAAE6AAFEAAFGAAAUAAF0AAJmAAGsAAFyBi6nBifRAAJsBinTBiipAABiBimJBilbAAJqAABoAAH-Bi5HBiqpAABiBi4LBi3JBiurAAA8Bi2bBi1dBi0fBizZAABAAAAQAABqAABmAABoAAH-AAICAAIABjiRBi9pAAAwBjhZBjSTBjBrAAFABjRHBjQLBjFtAAE-BjHvAAF8BjPdBjOJBjNbBjMfAABAAACoAACmAAJcAACiAAJoAAJiBjgHBjVrAAFABjfbBjeLBjddBjcfBjbJAABAAAJcAACeAACMAAJkAACaAAJeAAD4Bj4pBjpTBjoZBjnjAAISAAIiAAAQBj3ZBj2HBj1LBj0dBjzJBjybBjxfAABAAACeAACaAAH-AABmAAICAAIAAAAQAAGsBljXBliZBkVRBj-PAAAQBkAnAAFUBkCHAAFiBkUjBkTbBkGLAAEeBkIpAAAwBkKvAAE8BkShBkNJAAFgBkPrAAFABkRtAAE-AAE6AAGkAAGmAAG4BkrnBkYpAAD4BkaHAAFiBkqbBkdPAABeBkpjBkgLAAEeBkiJAAFgBkkvAAFWBkmrAAC2BkotAAFYAAE6AAG4AAGmBlJPBk2pBkxTBkwbAACaAAGmBkzHAADyBk1bAACcAAGmBk4HAAFiBlIbBlHjBk8LAAEeBk-TAACaBlAJAAFgBlCrAAHIBlEtAAHGBlGvAAHEAAE6AAG4AAGmBlLHAAFiBlhjBlgpBlPTAAISBlfbBlSLAAEeBlerBlVJAAEYBlddBlcfBlbtBlavAAGiAAF0AAFEAAGoAAGGAAD-AAGmAAGsAAG4AAAMBmDnBlmPAABeBmCRBl9TBlqHAAKMBl8ZBltpAAAwBl7bBlwLAAGABl6jBlzvAAE8Bl1JAAF-Bl3rAAFABl5tAAE-AAE6AAG4AAGmAAAMBmBHBmAZAAGWAAAMAAHAAAGCBmhpBmePBmHHAADyBmdZBmKRAAAwBmOTBmNbAAG2AAGmBmcjBmbbBmadBmZrBmYfBmXtBmWvAAGiAAHQAAHKAAGoAAHOAAGGAAGmAAG4AAAMBmgRAAAwAAGCAAHCBpcXBnhnBnGRBmnPAABeBm_TBmqZAAFUBmspAAAwBm-FBmvbAAJ8Bm9HBmyfAAJ-Bm8LBm1tAAE-Bm3dAAJ4Bm5rAAJ2Bm7vAAF8AAGiAAFOAAFyAAAMBnBZAAFUBnFFBnEbAAJ8AAJOAAAMBnIPAABeBngZBnPTBnMpAAD4BnOHAAJWAAD0BnfbBnSpAACmBneHBndFBncLBnbfBnaJBnZdAABAAAIWAAAYAAIeAACwAAACAADuAAIcAAF6BoXPBoApBnlRAAAwBntZBnobAACcBnsFBnrrAAHIAAKKAAGmBn_FBnwbAACcBn-rBnzTAAHiBn9HBn8JBn7LBn6tBn5vAAE6AAFqAAFsAAFOAAAUAAFyAAFuAAAMBoWZBoVFBoERAAAQBoUbBoTJBoIrAAHIBoSLBoLTAACaBoRHBoQdBoPfAABAAAJUAAJIAAD2AADsAADoAAJQAABiAAJEBo_RBoapAAAwBo-FBo9ZBouTBofrAAFABotbBosJBorLBoktAAE-BoqdBopHBoofAABAAAJUAAD2AAJIAADsAADoAAJQBo8bBoxrAAFABo7JBo6HBo5LBo4fBo3dAABAAAJIAAJSAACwAADuAADmAAJOAAJEAABiBpbpBpITBpHZBpGFBpFjAAISAAIaAAACAAF6BpaFBpZZBpYbBpXjBpWJBpVdBpUfBpTHBpSLAABAAACwAADuAAIeAAIWAAAYAAIaAAIcAAF6AAACAAGsAAA4BtDDBrMFBqbXBpmnBpjpAABiBplZAAAOAABgBqCPBppZAAAOBqBpBpsRAAACBqAHBpvTAABIBpxbAAE2Bp_LBp-rBp1jAAEeBp3dAAEyBp9JBp8tBp7vAAE6AAFMAABkAAAUAABsAAFOAAFyAABgBqEZAAAOBqaRBqZpBqYHBqJbAAE2BqXLBqWrBqNjAAEeBqPdAAEyBqVJBqUtBqTvAAE6AAFMAABkAAAUAABsAAFOAAFyAABgAAD8BrLnBqepAABiBq4PBq3HBqirAAA8Bq2ZBqlRAAACBqnTAABIBq1JBq0bBqrtAAHkBqtvAAHoBqzLBqydBqxfAABAAADaAADUAACUAADWAAB-AABgAACABrKRBrJHBq8rAAA8BrIZBrHbBrGJBrFLBrEdBrDfAABAAADaAADUAACUAAB-AADWAABgAACAAAGOAAAuBsKXBsJpBrSnBrRZAAD4AAAMBrwPBrXHBrWZAAFiAAAMBrvZBrubBrbRAAAQBrdTAACaBrtjBrgLAAEeBrsrBrjJAAEYBrrdBrqfBrptBrovAAGiAAGeAAGaAAGoAAGGAADkAAG4AAGmAAAMBsIRBsHZBr0HAAFiBsGbBsFjBr4LAAEeBsErBr7JAAEYBsDdBsCfBsBtBsAvAAGiAAGeAAGaAAGoAAGGAADkAAG4AAGmAAAMAAEiAAD6BtCnBtBpBsoPBsPHAAD2BsnZBsSRAAGsBsmbBsVJAADoBsljBskrBsZLAADsBsjhBsidBshfBsgtBsfvAAGiAAGeAAGaAAGoAAGGAAGkAADkAAG4AAGmAAAMBsqHAAD2BtARBs_ZBs-TBs9bBs8jBsxJAADoBs7rBs6dBs5fBs4tBs3vAAGiAAGeAAGaAAGoAAGGAADkAAG4AAGmAAHAAAAMAAGCAAD6AAAuBu3nBu2XBt5pBtiPBtJZAAD4BthFBtMRAAGsBtObAACmBtgrBtfHBtSdAACiBteLBtVfAACoBtXhAACkBtdJBtctBtbvAAE6AAFMAABkAAAUAAFOAAFyAABsAAAMBtkZAAD4Bt4RBt3FBtobAACmBt2HBt1rBt0LBtzvBtudAACiBtyJBtxtAAE6AABkAAAUAAFMAAFOAABsAAFyAAAMAAF6BuPPBuOZBuNFBt-RAAAQBuMbBuLHBuCrAAC2BuKLBuJdBuIfBuHJAABAAAB-AADaAADUAACUAACAAADWAAD6AABgBu1RBu0FBuzZBukTBujHBuWrAAC2BuibBuZvAAFWBuhLBugJBufdBuefAABAAADaAADUAAB-AACUAADWAACABuybBuxHBuorAAC2BuwLBuvJBuufButdAABAAADUAADaAAB-AACUAACAAADWAABgAAD6AAIoAAA4AAA0BzkRBxfPBv-DBu9FAAACBvBXBvAZAAAQAAAMBvfnBvEpAAGsBvelBvZTBvIHAADuBvYZBvXbBvMLAACwBvWjBvPvAAFCBvRJAAAYBvTrAAFGBvVtAAFEAAE6AAG4AAGmAAAMBvdHBvcZAAF2AAAMAAByAAD6Bv9lBvkHBvjpAAD0AAHCBv8pBv7TBv6ZBv5bBvqLAACwBv4jBvtJAAAYBv3dBv2fBv1rBv0tBvzvAAGiAAHQAAHKAAHOAAGoAAGGAAG4AAGmAAAMAAByAAHCAAAuBxeXBwxnBwCpAAGsBwqlBwbTBwGZAAAQBwaFBwZHBwKjAAGMBwMbAACaBwYLBwPdAABmBwRfAACeBwTrAAD-BwVtAAFEBwXvAAF0AAGiAAFOAAFyAAAMBwdZAAAQBwpHBwoFBwnbBwijAAGMBwmLBwlhAABYAAIgAACIAADSAAAMAAByBwuTBwtZAAAQAABgBwwZAAAQAABgBxTpBxOFBw1ZAAAQBw3bAABoBxNlBxMTBxLrBxKHBw9dAABmBxJtBxAjAAGMBxILBxHJBxEfAABqBxGvAAE6AAFqAAAUAAFOAAFsAAFyAAFuAADSAAA0BxSlBxRZAAAQAAAMAAA0BxdlBxcFBxZTBxYZAAAQAAJEBxbZAAAQAAJEAABiAAA0AAA4BzjDBziXByhnByEFBxlpAABiBxnZAAAOByDlByCHBx_TBx-JBxtvAAHoBx7LBxwdAAEyBxyrAAA8Bx0tAAHkBx2jAAEeBx4bAAE2Bx6fAAE4AAGiBx9bAAE2AAFOAAAUByBbAAE2AADSAAFyAABgByIpByHZAAD4AAAMByglByfZBycTByNHAAFiBybjByQLAAEeBySvAAFcByabByVJAAFgByXrAAC2ByZtAAFYAAE6AAGmAAG4ByeHAAFiAAByAAAMAAD6BzDFBykZAAAOBy8pBy7HByobAAE2By6LBy5lBy4TBytjAAEeByvdAAEyBy3JBy2rBy1tBy0vAAE6AAFQAAFSAAEmAAAUAADSAABeAAFOAAFyBzClBzBHBzAbAAE2AADgAACEAABeBzhlBzIHBzHZAAFiAAAMBzgZBzfTBzepBzdjBzOLAAEeBzcbBzRJAAFgBzbtBzadBzZfBzYrBzXvAAGiAAG-AAEoAAGoAAGGAAG6AAGmAAG4AACEAAByAAAMAABeAAAEAAAAB2uPB2RlB0yTB0NDB0MFBzzXBzsHAABIBzypBzvnAABiBzxZAAAOAAAKAAAeBz5nBz2HAABIBz4pAABiAAAeB0LpBz8HAABIB0KZBz_LAACwB0JjB0IdB0HtB0GJB0FbAACsAAKAAAAaAABCAAAgAABMAAAKAAAyAAAGB0xXB0gnB0TpB0SZAAD4AAAKB0fHB0eZB0ZLB0YbAACaAAAmB0djB0cbAACaAAAmAABMAAAKAAAeB0wpB0vFB0uZB0ttB0mbAACaB0sjB0rdB0qrAACMAAKKAAAgAABMAAGSAAAKAAAGAAEUAAA4B1kDB1jHB1iFB1BXB1ALB09nB06pAABiB08ZAAAOAAAKB0_ZAAAOAAAKAABGB1TnB1SLB1FpAABiB1RbB1QJB1JrAAA8B1PfB1OZB1NdAABAAAAgAAAKAAA6AAAaAAAmAABGB1hpB1gLB1fZB1efB1dbB1cdB1bJAABAAAAaAAAgAABOAABQAAAKAABGAAAyAAAGAABEB2QXB19nB18HB17LB16ZB15bB1spAACmB14fB13hB12dB1xvAAFWB11FB10JAABAAAAaAAAGAAAgAAAkAABQAABOAAAKAABGAABEB2PpB2OFB2NZB2MLB2LHB2KbB2JfB2IJB2HdAABAAAAgAAAaAABQAABOAABEAABGAAAKAAAGAAEUAAA4B2tpB2mDB2lFB2eTB2bXB2YnAABiB2aZAAAOAAAKB2dnAABiAAAuB2gnAABiB2kXB2jZAAAOAAAKAAAuAAAGB2sXB2rnB2qZAAD4AAAKAAA0AAA4AAAwB3GDB3FXB2-nB21pB20FAABiAAAGB29lB28FB27HB26ZAAAOAAAKAAAeAAAGAAAwB3ElB3DFB3CZAAAOAAAKAAAGAABeAAAEAAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 4, 7), (2, 4, 9), (2, 4, 10), (2, 5, 7), (2, 5, 9), (2, 5, 10), (2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 9), (3, 4, 10), (3, 5, 7), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_033 : witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_034 : witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_035 : witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034
#print axioms checked_035

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_036 : witnesses036.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses036.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_037 : witnesses037.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses037.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_038 : witnesses038.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses038.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036
#print axioms checked_037
#print axioms checked_038

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_039 : witnesses039.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses039.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_040 : witnesses040.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses040.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_041 : witnesses041.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses041.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_039
#print axioms checked_040
#print axioms checked_041

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_042 : witnesses042.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses042.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_043 : witnesses043.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses043.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_044 : witnesses044.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses044.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_042
#print axioms checked_043
#print axioms checked_044

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_045 : witnesses045.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses045.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_046 : witnesses046.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses046.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_047 : witnesses047.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses047.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_045
#print axioms checked_046
#print axioms checked_047

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038, checked_039, checked_040, checked_041, checked_042, checked_043, checked_044, checked_045, checked_046, checked_047]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09101
