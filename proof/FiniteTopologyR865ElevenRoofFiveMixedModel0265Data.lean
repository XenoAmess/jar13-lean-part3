module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0265

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [68], [130], [132], [258], [65], [513], [72], [514], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3178, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34922, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050816, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66572, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114124, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨67418, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34828, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34982, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨111465, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114218, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1051232, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1127273, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25344, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨43152, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨74506, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145834, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393987, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨36869, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨405504, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1312912, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179653, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2229253, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨2098368, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2260997, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨3145920, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3930, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1051482, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3146586, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106640, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3594, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2570, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41116, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨81930, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2099034, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨414464, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1351680, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2400256, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨20483, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1216512, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2265088, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨922, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨67478, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115030, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2099094, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3146646, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1542, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨1051142, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨24624, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1114278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145894, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1359920, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1310800, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨38921, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37065, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨2228233, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181705, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179849, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨49324, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨434181, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1050960, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2408496, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2758, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12441, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨2360400, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20649, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1220761, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1228969, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1310876, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359440, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24662, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨27280, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73872, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24730, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨417795, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨42240, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1312000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3170454, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2360576, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨38297, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1181081, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1312304, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨25862, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨82950, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨67232, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1075462, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨38569, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1181353, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1050934, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨107424, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42544, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨84310, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨84272, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2392928, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨1311584, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨102409, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2392144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1245193, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27040, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27078, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2360880, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413744, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨35424, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨41824, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨24073, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨83456, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨23049, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41014, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394153, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨84480, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨420361, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417961, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨26192, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨393369, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨415312, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨22217, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21401, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨394835, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1738, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨413850, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨469507, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨72195, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨12339, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨393267, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨69641, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨466953, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1201664, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨1181187, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1202688, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨66726, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1323209, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2098848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3170394, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2098698, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75008, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨74832, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨25952, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨396377, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23657, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76032, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨27914, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27738, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26890, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨465152, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨477443, ⟨[(0,6), (2,6), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨463952, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨476243, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨415178, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨394697, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26058, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨395529, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨71987, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨462906, ⟨[(2,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨462992, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2098188, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2433024, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨70755, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨468067, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨395683, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨69795, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨467107, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨73786, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655363, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨811008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨12373, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨393301, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨787200, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨21333, ⟨[(0,6), (3,6), (1,7), (3,7), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨50000, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1050636, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51210, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50688, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨3145740, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36963, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨675840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨3386, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43066, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2668, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39075, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38403, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨41930, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42650, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨416160, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20581, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨3238, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2242816, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨395717, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394501, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨414982, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨394085, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨2255205, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨2362, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26268, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1708, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨67082, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1436, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨50076, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨13225, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨786480, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1392688, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1622016, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2146464, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413782, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1599632, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575072, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23717, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1337504, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13573, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨417893, ⟨[(0,6), (3,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1336832, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨420549, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23237, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨726528, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨70661, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨726320, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99222, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35334, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨76336, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨667696, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨74806, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨50480, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨72293, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨469605, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1249280, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BZEPAfTNAH8fACBLAAGXAAAKAAIhAAAMABGHAALdAABuABFTAAOVAAAiAAkRAARDAAAaAAflAAUrAADgAAcBAAXjAAEAAAZZAACMAAbpAADiAAHwAAeFAACYAADMAAhbAAD0AAjrAAGyAAFkABEbAAnFAACYAA3lAAqrAABkAAyBAAtZAACMAAvJAACCAAxDAAAaAADMAA2jAA1ZAAA8AAHcAABCAA_BAA6ZAACMAA-jAA9rAACOAADCAAFKABDjABCrAAGyAADCAAGkAAE4AAECABOVABJrAABEABLdAABuABNTAAAiAAECACAFABRdAABuAB_TABgRABdlABWrAADgABaBABZDAAAGAABaABcDAAAGAABaABfDAAAGAABaAB-bABxlABkrAABkABsBABnJAACCABpjAACWABrDAAAGAABaABwjABvZAAA8AAEgAACOAB5BAB0ZAAA6AB4jAB3rAABGAADCAAFKAB9jAB8DAAAGAABaAAFaAAE4AAD6AAAAADlJACEbAACCACGXAAAKADAHACJhAAAMACLrAAGyAC_RACiTACPVAACaACRFAACYAChlACaBACVjAAEKACXdAAF-ACZDAABsAADMACgjACddAAF-ACfDAABsAADMAABCAAFkACkVAACaAC-dACnFAACYACzBACqZAACMACujACtlAAEKAAFkACylACxpAACGAAHwAAA8AC9jAC8ZAC3pAABoAC7DAC6lAAEWAAFkAAB4AAHcAABCAAD6AAFCADChAAAMADIVADFrAABEADHRAACaAAFCADkFADfTADeRADNrAAGyADXBADQdAAF-ADWlADTjAAF4ADVDAAAYAABaAAFkADdjADadAAF-ADcDAAAYAABaAACOAAE4ADjDADidAAAwAAD6AABUAAAAADnXAAAKADphAAAMAF3HADsrAAGyAFSbAEjdAEYlAD5ZADyBAACMAD0jAAA8AD2FAACYAD4pAABiAABAAEJRAD8VAAC8AD-TAAAsAEAFAACYAECpAABiAEIBAEHDAEGjAAC6AAHwAAB4AAHcAELpAABiAENFAACYAEXDAEWjAERBAAC6AEVTAEUVAAEUAAHcAAAWAAHwAADWAEeVAEbTAAGEAEdRAAC8AAAWAEiRAEhTAAAsAADuAADCAFRTAFQRAE_lAE2BAEpZAACMAExjAEsVAAC8AEuDAAA4AEwFAACWAADMAEzVAAC8AE1nAAF6AAGKAE4VAAC8AE6FAACYAE-jAE9ZAAA8AAHcAABCAFBDAAGWAFJBAFEZAACMAFIjAFHpAACSAAHAAADwAFPjAFMFAACYAFOVAAC8AADMAAEeAADeAAECAF2dAFjZAFiTAFXVAAGEAFhRAFaBAACMAFcFAACYAFgjAFflAABgAAFkAABCAAE4AAHkAF1RAF0lAFzTAFoVAAGEAFqFAACYAFyBAFvjAFuDAAA4AAHoAFxnAAF6AAHmAAHcAAHkAAFkAAFCAAB8AHXDAGoVAGLdAF8rAABEAF-FAAAwAGKpAGHbAGClAABiAGETAAGEAGGRAAC8AAAWAGJTAAGEAAHkAAASAGnbAGSpAGPrAABEAGRRAAC8AADeAGgjAGfFAGaBAGXrAABCAGZRAAC8AADeAGcrAABEAGeTAAB4AAECAAASAGmBAGlZAGkFAAA6AAASAAHwAACQAAB8AHWFAGrdAAAwAHVTAHAjAG_bAG0lAGxBAACWAGzZAAA8AAEgAG-pAG3rAABIAG5BAABAAG9RAG8ZAABoAAEgAADCAAHAAAB8AHKlAHJbAHEpAABiAHIBAHHZAAA6AAHwAACQAAB8AHUZAHNBAAA6AHTRAHSpAHRrAABIAACOAACQAADeAADwAAD6AAAAAHdVAHcbAHbRAAC8AAGsAAFwAH7TAH6RAH5FAH4bAHvlAHojAHlZAAA8AHnBAACWAAEgAHsBAHrdAAAsAABaAHupAABiAACQAHzjAHydAAAsAABaAH3BAH2dAAAsAABaAAEeAAFwAAAAAAGMAABUAPEVALvHAIAFAACYAJWTAIDDAAEUAIFLAAAiAIpJAIUpAIJlAACGAITdAIMXAAAIAIOhAAAUAIQbAAEIAISrAABEAABkAAAwAIodAIXbAAEIAInlAIgjAIbZAAEMAIdrAABEAIfBAAEKAAA6AIirAABEAImZAIlBAAEOAABAAABoAABiAAAwAJVdAJCBAItZAAEOAI5pAIwjAACSAI4bAIzhAAAUAI1lAAHUAI3rAABEAABqAAD-AJBbAJAjAI9RAAAsAI_XAAAIAADWAABoAAD-AJOjAJNZAJGpAAEkAJMbAJJRAAAsAJLXAAAIAADWAAD-AAA6AJUbAJTpAJSlAAHUAAEeAABAAAD-AAAwAKGpAJZXAAAIAJbhAAAUAJdrAABEAJxlAJgJAACGAJiRAAC-AJwbAJvdAJqBAJnjAACSAJpZAAEuAABqAJuZAJtjAAA8AABGAAA6AAECAAFCAKFbAKEdAKDDAJ2RAAFYAJ-ZAJ5BAABmAJ7JAAC4AJ9LAAAaAAAWAKCjAKBBAACSAAA6AABqAAHiAAECAABkAKsdAKpDAKQbAKLJAAC4AKNRAAFYAKPLAAAaAAAWAKolAKhjAKYJAKVBAAEKAKXZAAEWAAA6AKaLAAAaAKgRAKdBAAFUAKfZAAFSAAA6AAAWAKjLAAAaAKnZAKmBAABmAABAAABoAABiAKrXAAAIAAB6ALuDALRJALCjAK7lAKyBAAEKAK4hAK1bAAC2AK3RAACaAAAsAK6XAAAIAAECALBbAK-hAAC2ALAXAAAIAAECAABiALQZALJbALGhAAC2ALIXAAAIAAECALPlALMrAABEALORAACaAAAsAABiAABoALTLAAAaALtlALgjALfRALYBAAFUALebALbhAAE4ALdXAAAIAAECAAB8AAAWALsZALrRALkrAABEALqBALnhAAEgALpXAAAIAAECAABAAAAWAABoAACEAAAwALxXAAAIAMzhAMyFAL5LAL2DAAAGAL4dAAD4AAGCAMPJAL8bAAC2AMMlAL_rAABEAMFjAMCZAAFOAMEBAAF4AACIAMHpAAAUAMLZAMKBAAHcAACOAABoAMOpAAAUAABiAMVdAMSDAADMAMUTAAD6AABWAMxbAMYpAAAUAMwlAMjZAMcRAAE4AMiDAMfjAAA8AMhBAAHcAACQAAGCAMvjAMuBAMnRAAE4AMtDAMqrAABCAMsTAAB4AAAWAAGCAACIAABoAACEAAB8AAAeAPDFAN2BANdDAM4TAAB4ANcdANNbAM8JAACyANEjAM_lAAC6ANBLAAAGANDRAADKAAAWANGZAABmANIRAADKANMpANLrAABEAABqAABoANZlANUjANRJAAF4ANTRAAGkAAFCANWrAABEANYZAABmAABqANbrAABEAABkAAECAN1dANobANnTANiJAAEIANkRAAAsANmLAAAiAAGsAABWANqrAABEAN0lANzRANuJAACaANyLANxTAAAiAABWAAFwAAFCAABkAABaAPCZAOfDAN6rAABEAOKlAOJjAOGdAN_JAAHGAOBRAAGmAODTAAB4AOFbAAA8AAFCAOITAAB4AAECAACOAOebAOXdAOORAADKAOWjAORTAAB4AOTJAACyAOVLAAAGAAAWAACOAOZLAAAGAOdJAOcTAAB4AAECAACeAABkAPBdAO2jAO1TAOqlAOlJAAEMAOnRAABgAOpbAAA8AAFCAOybAOtLAAAiAOvJAAEIAOxRAAAsAAGsAO0rAABEAABkAABWAO6lAO5rAABEAACOAPAbAO_RAO-TAAAsAABWAAFaAAEiAABaAACIAAAeAYWFASnpAPIHAACYAPKXAAAOARYDAPNhAAAUAQRBAPybAPbdAPSJAACyAPUjAABAAPWLAAAGAPYZAABmAParAABIAABqAPxTAPkJAPflAACGAPhRAAAYAPjrAABIAADCAPmLAAAGAPwRAPpjAABAAPrZAAAyAPvlAPunAAF6AAGKAADwAADeAAD6AQQRAQFTAQClAP3JAAAYAP5LAAAGAP7jAAA4AP_ZAP-dAABmAAB8AQBnAAF6AAHmAQErAABIAABkAQPdAQILAAAGAQOJAQLlAACGAQNrAABIAABkAADaAAD6AAC8ARXZAQ6bAQjdAQWJAACyAQYrAABIAQclAQbjAAA8AACOAQiRAQfLAAAGAQhTAAAsAADuAADCAQ5TAQmLAAAGAQuJAQplAACGAQrRAAAYAQtrAABIAADCAQ4RAQ1lAQyjAAA8AQ0rAABIAACOAQ3rAABIAACeAADeAAD6ARWRARLTARIlAQ_JAAAYARBLAAAGARHdAREjAABgARGrAABIAACOAAB8ARKrAABIAABkARVdAROrAABIARUlARRJAACGARTLAAAGAADaAABkAAD6AAC8AACIASmTARxRARwdARjlAReJAACGARgLAADiARibAAAsAAGOARlbAAAsARnhAAAUARrBARqrAABIAABkARvZARurAABIAABkAACIAAGCASlbASKJAR1hAAAUAR_BAR4lAACGAR-dAR7ZAAF2AR9jAABAAAFKAABaASJZASClAACGASIdASHjASGrAABIAADCAAFaAABaAACIASkLASNhAAAUASXBASWdASRjAABAASTZAAGcASVrAABIAABqAABaASjZASidASfjASclAAA8ASerAABIAADCAShrAABIAACOAABaAACIAAGMAAC8AABUAW5dAU8bATRDASsJAACyASuLAAAGATMlAS_jASyBAAC6AS0HAACYAS2ZAAA8AS-hAS9XAS6RAADsAS8TAACgAAAWAACIAADkATLZATCHAACYATEBAABmATKXATHRAADsATJTAACgAAAWAACQAABoATQTATPRAAAsAAC-AADIAUTTATsXATVLAACmATXRAAAsATrlATijATbBAAHWATdhAAECATfZAAA8AThHAACYAADkATqZATlBAAHYATnhAAECATpHAACYAADoAABoAAC-AUAZAT9lATwjAAA8AT6BATzJAAF2AT1HAACYAT3LAAGcAT5RAAAsAAGMAT8HAACYAACQAT_RAAAsAAC-AUSjAUPlAUMBAUFLAAHSAUHHAACYAUJJAAF4AULRAAAsAAGMAUOHAACYAACIAURRAAAsAAC-AABoAUVHAACYAUtjAUklAUZZAAA8AUjXAUihAUdJAAC2AUfLAAFWAUhRAAFCAAAWAAG0AABUAUsXAUrRAUoLAADqAUqJAACKAADIAAC-AABUAU7BAU6hAUxJAAC2AUzLAAFWAU5lAU4XAU3rAAFkAAE2AABUAADIAAG0AAEmAW4lAWDZAVWLAVBBAAGcAVDDAAAGAVPjAVORAVHTAABgAVJJAADwAVLHAACYAVNXAAGaAABUAAC8AVRHAACYAVVTAVUhAAFWAADoAAEmAWCRAVtTAViBAVbJAAF8AVdXAAHYAVfDAABmAVhHAACYAAGOAVkjAABgAVmHAACYAVsXAVpDAACgAVrhAAECAADoAACQAWBJAV2jAVxHAACYAVzDAAHGAV1XAACKAABUAV4HAACYAV-DAV7BAABmAV9XAACKAACQAWAXAACKAABUAADaAAC8AW3jAWGHAACYAWcDAWbRAWQBAWLJAAF4AWNTAAA4AWPLAAAGAADaAWahAWZXAWUJAACKAWWTAACgAWYLAAAGAADaAACIAADkAAC8AWsTAWrRAWmBAWhJAAF4AWjLAAGoAWlXAAGiAAGOAWqhAWpXAAECAACIAADkAAC8AW2hAW1XAWyJAWxRAACKAAC8AW0LAAFWAADaAABUAAG0AABoAABiAYVTAYAlAW9HAACYAXvDAXYjAXLRAXCBAAA4AXEJAAAYAXGXAACgAXKZAXJnAAF6AAHCAACIAXXbAXOLAAAGAXWJAXRBAAF4AXTZAAA8AXVhAAC2AADkAAHqAAC8AXuZAXbLAAAGAXlRAXeJAAAYAXiBAXhbAAAyAAB8AXkXAACgAACQAXtbAXsJAXpBAAF2AXrhAAC2AADoAAHqAAC8AABoAX_XAX-hAX3JAX0bAAC2AX2RAACKAAC8AX5LAACmAX9bAX8RAAFCAAHqAAB8AABaAAGCAYUbAYJLAYEDAAAGAYGHAACYAYIXAACmAAGCAYTJAYSRAYNDAAAYAYPHAACYAYRhAAC2AABaAAC-AACEAABiAAGEAeUHAbNpAYahAAAUAYcXAAAOAaeDAZhBAZAbAYpdAYiJAAC4AYkjAACSAYmZAABmAYorAABIAABqAY_TAYyJAYtlAACGAYvRAABsAYxrAABIAADCAY0LAAAaAY-RAY3jAACSAY5ZAAAyAY9lAY8nAAF6AAGKAADwAADeAAD6AZgRAZTTAZQlAZFJAABsAZHjAAA4AZJLAAAaAZNZAZMdAABmAAB8AZPnAAF6AAHmAZSrAABIAABkAZfdAZWjAACSAZYLAAAaAZeJAZblAACGAZdrAABIAABkAADaAAD6AAC8AZjrAABIAaDbAZ0dAZzjAZyZAZplAAA8AZrJAAC4AZtLAAAaAZxRAZwTAAAsAADuAADCAAA6AABCAaCTAaBjAaAZAZ5lAAA8AZ7LAAAaAZ_JAZ-RAABsAADCAACeAAA6AABCAAD6AadRAaclAaRTAaIJAABsAaQZAaPjAaMLAAAaAaOdAABgAAB8AABCAAA6AabdAaaZAaZjAaWJAACGAaYLAAAaAADaAABCAAA6AAD6AABkAAC8AbMTAbBbAbAdAazBAaulAaljAACSAanJAACGAapRAAAsAarZAAEuAatrAABIAABqAawRAAAsAayrAABIAADCAa_ZAa8jAa3lAAA8Aa5RAAAsAa7rAABIAADCAa-rAABIAABCAAA6AAAwAbLRAbIlAbFJAACGAbHLAADiAAD-AbKrAABIAABkAAC8AAB4AdXdAcebAb_BAbgDAbTZAABmAbfjAbWlAAC6AbeRAbZJAAC4AbbLAAAaAbdTAAAsAADIAAC-AABoAb-TAbvZAbkRAAAsAbulAbnJAACiAbpjAAA8AbrLAACoAbtXAAD8AADWAAC-Ab9jAb6lAbzJAAEKAb1RAAAsAb3LAAEGAb5XAAEEAADWAb8RAAAsAAC-AABoAAB4AcdjAcUDAcDJAAC4AcPRAcGhAABaAcOZAcJlAAA8AcLLAAAaAcNTAAAsAADIAAA6AcTlAcSZAAA8AAA6AAC-AccTAcXRAAAsAcblAcaZAAA8AAA6AAC-AAB4AABAAdABAc_lAcuDAcjZAABmActjAcsRAcnLAAAaAcpTAAA4AcrJAAEKAADaAAC8AABoAc-TAc9RAc2ZAczJAAEQAc1LAACoAAD-Ac8jAc5JAAEKAc7LAAEAAAD-AABoAAC8AAB4AABiAdWjAdVRAdODAdNlAdMZAdHJAAEWAdJTAABgAdLLAAAaAADaAAA6AABiAdUTAdTlAdSZAABgAAA6AABiAAB4AAC8AABAAeTTAeSDAd1RAdcJAABsAdqjAdnlAdgBAAA4AdmZAdjbAAA8AdlLAAAaAAB8AAA6AdpLAAAaAACEAd0ZAdzBAduLAAAaAdylAdxbAAAyAAB8AACEAABAAABoAeRlAeGjAeFbAeABAd7JAAEKAd9hAAEiAd_LAAAaAAHqAeCLAAAaAeEZAAA8AAA6AAC8AeQZAePBAeKLAAAaAeObAeNJAACiAAHqAAC8AABAAABoAAC-AAAwAAGEAfShAfRXAeYpAAAOAeudAejbAecTAAECAeirAeflAAFkAehRAAFCAAC-AAFiAetrAeslAenLAAFWAepJAACwAerTAAECAADaAABiAAFiAe6bAe5rAe4TAezJAAC2Ae1lAAFkAe3LAACmAACEAAGEAAFiAfQlAfPTAfORAfHjAfAJAACKAfGDAfDBAAA4AfFLAACmAAB8AAAwAfNrAfKJAACKAfMLAACmAAB8AAFiAAC8AAGEAABiAAAAAAAQA91LAqgJAjhdAfYhAAFWAheHAgNXAfcfAABcAfebAAB8Af2lAfhRAACKAf1VAfkTAACmAfmFAAAAAfsjAfpBAAEKAfrZAADwAAA6AfyZAfvBAACoAfxpAAA-AABAAf0pAAA-AABoAAC8Af4RAACKAgMVAf7TAACmAf9FAAAAAgFBAgAZAACoAgEjAgDrAACOAABkAAA8AgLjAgKZAgJnAAGKAAF6AAA6AACWAAC8AgPbAAB8Ag5lAg4RAgTTAAAWAgdfAgWrAACeAgYFAACUAgapAACEAgcDAAAaAAB6AgpjAggBAAEKAgiZAADwAgoFAglVAAG2AgnDAAAaAAEaAAA6Ag1FAgspAACuAg0ZAgvVAAG2AgxBAACoAgzDAAAaAAEmAABoAg3DAAAaAAHiAAFCAhdRAhSfAg9FAACUAg_TAAAWAhJZAhCBAACoAhGjAhFrAABqAAFkAhIDAAAaAAEYAhRjAhMDAAAaAhQBAhPpAACsAAB6AAEaAAA8AhcrAhVTAAAWAhZFAhYpAAGGAABiAhbDAAAaAAHiAABkAAFCAiUXAhhfAABcAhjbAAB8AiBlAh8VAhnpAAA-Ah7FAhwZAhrTAACmAhtjAADwAhvBAAHMAADoAh6jAh5BAh0RAACKAh2DAAEeAh4TAACmAAA0AADkAABoAAASAiAFAh_RAACKAAC8AAAQAiTFAiERAACKAiSVAiHTAACmAiLBAiKDAAGeAAA0AiRjAiQZAiPnAAGKAAF6AADkAAEiAAC8AAEyAjSFAiXbAAB8AizlAiyRAibTAAAWAixDAiefAAAwAioBAihjAAEeAijZAABmAinpAimrAACAAABqAABoAiwZAirjAADwAivpAiurAACAAACOAACQAACIAABWAAFCAjRRAi6fAi3TAAAWAi5DAAAwAABWAjEBAjDrAi-TAAAWAjCDAjBpAACAAABiAABWAABkAjQZAjPjAjITAAAWAjODAjNrAjMpAACAAABiAABkAABWAAEiAACIAAFCAjgVAjffAjepAjXlAACEAjZTAAGEAjbbAAB8AjdRAAHqAAFCAAASAAAeAAAAAndTAlaDAjlHAAAaAk9FAj-hAjpVAAB4AjrXAACmAjtfAAEsAjvpAAB-Aj7lAj2jAjzBAAEeAj1ZAAFgAACIAj6ZAj5BAAFsAACQAABoAj9bAAC2AABiAkAXAACmAkaBAkDVAAB4AkFRAAAWAkZbAkSlAkJjAAEeAkLfAAD-AkNZAAEcAkRpAkQrAACAAABqAABoAkUZAAEcAkYjAkXpAABAAAC-AAFKAAE4AkmlAkdrAACwAklZAkkjAkhbAAA8AkjRAAAWAAFCAACOAAEgAk6bAk5ZAkqVAAB4Ak0jAktRAAAWAkvfAAD-AkzpAkyrAACAAADCAAC-Ak4pAk3RAAAWAAFaAACQAAEgAk8RAAAWAAFCAlDhAlAXAACmAlCVAADOAAAAAlZVAlYpAlHlAADIAlXfAlKbAADaAlSjAlNBAAEmAlPXAACmAlRZAABoAAEgAlUXAACmAlWRAAAWAAFCAAEyAAASAAAQAmOVAmLHAleFAAGwAlslAlhRAAAWAljrAACwAlrfAlmbAADaAloXAACmAlqhAADOAAFCAAAwAlwbAlvfAADaAAAwAmABAl_fAl0ZAADSAl-jAl3pAADUAl5rAACOAl7RAAAWAl9XAACmAADQAAA8AAAwAmKjAmJfAmIZAmFhAADOAmHrAABqAAFkAABmAAAwAAC6AmNhAADOAABaAnCbAmRhAAC2AnBHAnAFAmVXAACmAmnlAmeBAmZjAAEKAmbZAACiAmdpAACuAAHwAmgnAAG-AmipAACuAmmZAmlfAABYAAHCAABmAmzBAmqZAACiAmwjAmtpAABAAmvRAAAWAAC-AmyRAAAWAAFKAm1RAAAWAm_jAm-ZAm5fAABYAm9pAm8rAAGGAADCAAC-AABmAAFMAADMAABaAnERAAAWAnSlAnRFAnOHAnJpAACuAnNfAnMhAAEyAAE4AAC8AnQXAACmAAFEAADKAncFAnVXAACmAnbHAnahAnZfAAEyAAC8AAE4AAFEAADKAo9DAokhAnhbAAC2AnxFAnkHAAAaAnslAnnpAAB-AnpfAAEsAnrVAAEqAAGEAnupAAB-AnwfAAEsAABiAoLlAn0HAAAaAn4XAn3RAACKAAAsAoAZAn7jAAFgAn9rAACwAn_BAAFsAACOAoKBAoDjAAEeAoJpAoIVAoHRAAC-AAAsAAAAAAEoAAD8AojRAoOHAAAaAoQXAACKAocBAobpAoUZAAFsAoafAoZjAoYnAAFyAAF0AAA8AAAeAAGAAoijAohZAogpAAHwAAGAAAD8AAEEAAAsAo8XAonHAAAaAotFAoqfAAAgAosVAAGeAAD6Ao7VAo6pAoxlAAA-Ao1bAo0fAAAuAAEyAo5fAo4nAAHKAAF0AAEyAAASAAAQAAECAqTHApOFApJhApCbAAC2ApEpAAASApGVAAAQApIfAAEyAAGEApNXApMVAAAAAAD6AAECAp0BApzfApWbApThAABSApVXAAAuAAECApyRApjlApajAAEKApiVApdXAACKApfZAADEAphpAAC-AAB6AAB4AppZApmhAADkApoVAADEAAB4ApxjApwVAptXAACKApvpAADGAAB6AAB4AAA8AAAsAAAwAqSVAqRfAp8bAp5hAABSAp7XAAAuAAECAqElAqDRAqAXAACKAqCpAAC-AAB6AAAsAqQjAqPRAqOZAqJXAACKAqNhAqMpAABoAAB6AAECAABmAAAsAAC6AAAwAAB4AqfXAqehAqXbAAC2AqblAqaRAACKAAAsAqdRAACKAAAsAABaAABWA1wVAvrFArEHAqlhAAAQAqnXAAAAAqpTAAGwArDdAqsfAACUAqurAAFiArClArBbAq4jAqzBAAEGAq1DAAAaAq3ZAAA8AAEaArAZAq7BAACoAq9DAAAaAq_nAAF0AAFyAABqAACCAADmAAECAscDArHhAAEqArJXAAGeArzBArUfArNdAAAwArRjArQTAAB4AAECArTTAAB4AAECArmpArXjAABAArlbAraTAAB4ArkdArdRAADKArfZAABmArjlArirAACAAABqAAFKAAECAACCArylArxRArqjAAGkArwZArtTAAB4ArvdAABmAAECAABoAACcAACGAr5fAr2dAAAwAr4TAAB4AAECAsbZAsSlAsFRAr-TAAB4AsEdAsBjAAGmAsDpAAC-AACQAAECAsRbAsQpAsJTAAB4AsPdAsMjAAA8AsOrAACAAACOAAECAACcAACCAsabAsZpAsWTAAB4AsYrAACAAADmAACGAACCAACIAuEdAtTTAsghAADOAsifAAGEAs8ZAs7bAsulAsnRAAAsAspjAAA8AsrBAAG6AstpAAHUAADoAswBAAG6As0jAszpAAEkAACGAs2XAACmAs6pAs5rAAEwAACOAACGAACCAtSBAtLlAtCRAtBbAAAsAACCAtGpAtFbAAHUAACCAtKjAtJXAACmAACcAABoAtRbAtQpAtPrAAEwAADmAACGAACCAADkAtXfAtWXAABcAABWAuDbAuCXAtbRAADqAtvlAtepAAHOAtmZAthBAAHMAtjjAAA8AtlhAAFWAADoAtohAAFWAtujAttBAtsrAABCAABQAADkAABoAt5BAt4pAtzZAAHMAt1jAABAAt3nAAHKAAF6AACGAuBjAt8hAAFWAuAZAt_nAAGKAAF6AADkAAA4AABWAACCAuITAuHhAADOAABaAvARAupBAuObAuNhAAE4AABaAuelAuRjAAGkAudfAuUZAAA6AuWpAAC-AucXAubhAuarAADCAAE0AABaAABWAACCAuofAuhZAAA6AunjAukrAABCAumpAABAAACGAAA8AACCAu_XAuubAuthAAE4AABaAu2lAuxpAAC-Au1ZAu0rAADCAAE0AABmAu-jAu9fAu8ZAu7pAABoAACGAABmAACCAAC6AABWAvqXAvpbAvWBAvVfAvKjAvHlAACWAvJpAABAAACGAvMZAAA6AvUlAvPpAABiAvThAvSrAABkAABQAABaAABgAAF-AvglAvfZAvajAAA8AverAvdfAABkAAF-AACOAABmAvojAvnpAvmZAvlfAABoAAF-AABmAACGAAA4AAAsAABWAz5fAwqdAvvTAAGEAwdpAvyhAABKAv0XAABcAwIbAv3lAABiAv5RAAC8AwBjAv8ZAABoAwADAv_nAAHCAAF6AAAYAwHBAwGDAwFZAABmAAFKAAAYAAF4AwcRAwVZAwMjAABoAwOlAAC-AwUBAwRDAABmAwTHAACoAABWAAF4AwbBAwYlAAC-AwarAAHEAAFkAAF2AAFCAwnHAwgDAAAaAwmRAwjhAABKAwlXAABcAAB6AAAYAwpXAABcAAGAAx8TAxfDAwuHAAAaAxcpAxJBAwyZAAGUAw-lAw1RAAC-Aw3bAABiAw5XAACmAw7jAAEmAw9hAADOAAFCAxAjAAEmAxIbAxDRAAC8AxFXAACmAxHhAADOAAFKAAA8AxTbAxMlAABiAxSjAxPhAADOAxRZAABoAAEgAAF4AxbZAxWjAABoAxalAxZrAAEwAACOAAF4AAF2AxehAADOAAASAx7bAxihAADOAx0pAxllAABiAxtjAxoZAABoAxsBAxrHAADUAABaAABmAxzBAxyZAxxHAADSAABaAAHGAAF4Ax6HAx3RAAC8Ax5XAACmAACcAAASAACyAy0RAx_bAAC8AyzDAyYlAyDpAAC-AyFHAAAaAyRBAyQXAyJZAAGSAyLjAAFqAyPhAyOrAADCAAGGAAASAAGAAyXjAyWZAyVrAABqAAGGAAF2AABAAysBAyjZAycHAAAaAyipAyfhAAFsAyhXAAGSAAECAACGAyrjAymHAAAaAyqpAypnAAFyAAF0AACGAAA8AyyjAyxZAywpAABoAACGAAF2AAF4AACyAz4DAzRZAzEpAy5jAABoAy_BAy8hAAFsAy-XAAGSAAECAzDlAzCbAABiAAAsAAF4AzGHAAAaAzQXAzJBAAGSAzPjAzOlAzNbAAA8AAAsAACGAABAAACcAz3BAzmjAzVHAAAaAzdpAzcbAzZlAABiAzbnAAFyAAF6AAAsAzlXAzklAzjbAzihAAFuAAASAAAsAACGAACcAz2lAzrpAzqbAABiAAAsAz1XAzuHAAAaAz0hAzzbAzyrAABkAAGGAAAsAAASAACcAABgAAF8AAAYA0pTA0mHAz9DAAAaA0ldA0AhAADOA0SlA0RbA0KjA0FBAAEGA0HRAAAsA0JZAAA8AAA6A0MpAAHUA0QZA0PBAACoAABAAABoAACCA0kbA0bBA0WZAACoA0apA0ZrAAEwAADmAACGA0jjA0eXAACmA0iZA0hpAAEkAACGAAA6AAF4AACCAAAwA0ohAADOAAEyA1nDA0sHAAAaA1OpA09BA08hA07bA02lA0zRAAC-A01dAAFWAAF-A04RAAE4A06dAAFWAAF-AACCAAEyA1NZA1IlA1BRAAC-A1HbA1GdA1FhAAFWAAEyAAF-AACCA1MjA1LhAAHwAAEyAAF4AAA6A1aBA1ZhA1YlA1XbA1UdAAFWA1WRAAE4AAF-AACCAACGAAASA1mjA1lhA1kbA1jXA1gRAAE4A1idAAFWAAF-AAAeAACCAAASAABAA1vdA1uXA1tbA1sRAADqAAAYAACCAAHiAAAwA5WdA27fA10hAABKA2gHA13XAABcA2fRA16FAACUA2OBA2DjA2AlA1_bAAEGAAE6A2CrAACOAACkA2FZAACoA2NlA2MbA2JTAAAsA2LpAABiAAHwAAE6AAFOA2YjA2XZA2UlA2TbAAA8AAE6A2WrAABqAACkAAHcA2elA2dbA2cpAABiAABAAAE6AAF4AACaA26FA2jDAAAwA25TA24bA21lA2oXAABcA2ujA2rZAAA8A2tBAACWAAEgA2wpAABiA20BA2zRAAAsAACaAACQA23RAAAsAACaAAE6AAG0AAAQA5VbA4QHA3zlA3UBA3BjAAEGA3DZAACoA3FhAAFWA3TpA3IXAAHOA3KDAAAaA3OTA3NRAAAsAACaA3SFA3RnAAF0AAHaAAB4AABoA3YXA3XRAADqAACaA3aDAAAaA3qFA3dhAAFWA3lZA3kRA3hjAAA8A3jnAAF0AAFyAACaA3pTA3oRAAAsAACaAAEaA3yTA3vjA3uZAAA8AAA6A3xRAAAsAACaAAB4A4PRA32DAAAaA34TAAAsA4CBA4BpA38XAADqA4AFA3_rAAGGAACkAAB4AACGA4OjA4NFA4MpA4HXAADqA4JhAAASA4LrAAGGAACkAACGAAB4AAESAACaA4YXA4ThAAFWA4XFA4WRAADqAACaAAAQA5UFA43lA4yDA4nBA4ejAAC6A4gZAABmA4mpA4jhAAB-A4lrAACAAABqAABoA4xZA4qjAAA8A4wpA4thAAB-A4vrAACAAACOAACQAACIA42TA41RAAAsAACaAABUA5TRA5EBA5BDA48ZAABmA5ApA4_rAACAAACkAACGA5DTAAAsAABUA5SjA5RZA5ITAAAsA5QDA5PpA5MhAAB-A5OrAACAAACkAACGAABUAACIAAE-AACaAAAAAACCA84TA6zDA5aXAACmA5cHAAAaA6yFA6xRA6GBA51lA5ijAAA4A5sfA5lhAAEsA5nZAAA6A5rbA5qpAABiAAHwAAE6A5wZA5vbAAAyAACCA50pA5zrAACAAABqAABoA5_fA54hAAEsA56ZAAA6A5-jA59rAABGAACkAAFOA6FbA6EpA6DrAACAAACkAACGAACCA6UhA6JfAAEsA6LpAAB-A6TlA6SjA6RbA6QZAAA8AACIAACCAACQAACGA6glA6fZA6ebA6ZjAAA8A6dpA6crAACAAACOAACQAAE6AAEgA6wjA6nfA6mrA6lZAABqAAEgAACkA6vbA6uZA6trA6spAACAAACGAACkAACIAACCAAE-AACaAAAAA8pFA8WbA73lA7cfA7LBA66jAACWA7GHA69hAAEyA6_XAAAeA7FRA7CZAAA6A7EpAABiAAHwAACaA7KRA7JhAADYAABaAACaA7PhA7ORAADYAACaA7bHA7SXAAAeA7aZA7VjAAA8A7ZRA7YnAAF6AAFyAACaAABmAABaA7eXAACmA72HA7pjA7mBA7jpAABAA7lRAAEAAACaA7oZAAA8AABmA7xZA7wRA7tBAAG8A7vnAAF6AAFyAACaA71pA70rAAGGAABqAABoAAGCA8VpA7-HA77XAACmA79rAAGGAACkA8KBA8BjAABAA8DXAACmA8JfA8IRA8HhAADYAABaAACaAAGCA8SjA8RZA8OfAABoA8QXAACmAAGCAABmA8UXAACmAAE-AACGA8glA8dHA8cfA8bhAAEyAAE6AACCA8fXAACmAAFGA8ofA8nhA8kHAAEyA8mXAACmAAFGAAE6AACCA83bA82hA8xlA8wfA8vRAADYAACaAAAwA81RA80fAADYAAAwAACaAADMAACyA9kDA9jhA9ifA89FAAEsA9NZA9ABAAFsA9IlA9HbA9EjAAA8A9GrAABkAABCAAEIA9MjA9LpAABoAACGAAF4A9XlA9WbA9VBA9SjAAFuA9UpAABiAAEkAAG6AAEIA9hjA9gRA9bHAAAaA9fXA9ebAAFCAAEIAAAAAACaAAEMAAGEAAD6A90FA9rHA9qfA9phAAEyAAD6AAGEA9zRA9yhA9xXA9wbAAFCAAEIAABUAABaAACaAAB4BOpJBECHA_5FA-iVA-DfA98hAAAQA9-XAAAAA-AbAABYA-CRAAG2AAFCA-VTA-GDAAB4A-UdA-JhAAAQA-LbAAGuA-RlA-ORAAG2A-QXAAAAAAFCA-TrAAFiAABkAABuA-ZpA-YXAAAAAADyA-bRAAG2A-hlA-ehAAAQA-gXAAAAAAAoAADiA-wfA-lhAAEyA-nXAAAeA-pbAABYA-vdA-uRA-tTAAG4AAAiAAE4AAD4A_4TA_JpA-0XAAGAA-2hAAASA_ARA-_dA-6lAACuA-8bAAAsA--rAAGGAABkAABuA_IbA_HdA_ElAACuA_GrAAGGAADCAABuAAC8A_3dA_ibA_NRAAAsA_hlA_aZA_RBAACiA_ThAAC2A_VDAAC4A_XjAAA8A_ZnAAF0AAFyA_gjA_dBAAEKA_fDAAC4AAGIAABoAAC-A_2RA_1lA_uZA_njAABgA_pBAAEQA_rDAABsA_tnAAF6AAFyA_0jA_xBAAEKA_zDAABsAAGIAABoAABiAAC8AABuAAAiBEBDBBSTBAFdA_-bAAC4BAAXAABWBAChAABaBAERAABsAAFCBAvBBAahBAJbAAC2BARjBAMlAAEKBAOVAAG0BAQRAABsAAE8BATZAAEgBAZlBAWRAABsBAYVAAG0AAE8AAA8BAuVBAdRAABsBAfXAABUBAljBAkbBAjfAAGYAABuAAFCBApZBAobAACiAAFCBAtbBAsfAAGYAABuAAFCAAD4BBJVBBIfBAzbAAGYBA1XAABUBA_lBA4RAABsBA6rAACwBA-jBA9hAAG0AAFCAAGqBBHjBBGZBBDhAAG0BBFrAABqAAFkAAGcAAHSAABuBBLRAABsBBRbBBQfBBPhAABSAAD4AABuAAE8BDGdBBVbAAC4BCFlBBsBBBZjAAEKBBfXBBcfAAGCBBeRAACKAAD0BBhZAABmBBrfBBkhAABaBBqpBBpRBBoVAAC-AAAiAAFCAAAoAADyBByXBBvfAAGCBBxRAACKAAD0BCAZBB1jAAEWBB_VBB-pBB5RAAC-BB9fBB8hAABaAAFCAADyAAAoAAAiBCEfBCDhAABaAAHsAAA6BCzfBCaBBCJZAABmBCZjBCUpBCNhAABaBCPXAACQBCTRBCSVAADGAAAiAAFCBCYRBCXXAACKAAAoAADiAAA8BCmRBCdXAACKBCfhAABaBCljBCkZBCjpAABoAAAoAAHsAAHuBCyjBCxVBCwpBCrZAABoBCthAABaBCvXAAGCAAFCAADiAAAiAAGoBDFRBDABBC9jBC8pBC5hAABaBC7XAACKAADyAABiBC_ZAABmAAA8BDEjBDDXAACKAADyAACWAAD0BEAfBDPbBDKhAABSBDOVBDNXAAAuAAECAAAiBD_VBDklBDdBBDUjAAEKBDcRBDXZAADEBDZXAACKBDbpAAC-AAAoAAAsBDjRBDgXAACKBDipAAC-AAAoAAAsBD4jBDvBBDuRBDpZAADEBDrXAACKBDtpAADGAAAoAAAsBD3RBD2ZBDzXAACKBD1pAABoAAAoAAGcAAAsBD-RBD9ZBD8BAADEAAHSAAA8AAAsAAAiAABuAAAGBJ2XBGrhBEGbAAC2BFyTBEJdAAECBE_FBEQDBENRAACKBEPfAAHiAABuBEmlBETRAACKBEdZBEWjAAFgBEcfBEZBAAA6BEbrAACwAACOAABuBElfBEkBBEhrAACwBEjpAAA-AAA2AABmAABuBE-fBE5jBEuZBErpAABoBEtrAABqAAA2BE4BBExrAABGBEzRAACKBE3VBE2pAABAAAA2AADCAABmBE9BBE8ZAAA6AAA8AAC6AABuBFXlBFCRAACKBFWDBFLZBFGjAAFgBFIrAACwBFKBAAEaAACOBFVBBFUVBFPpAAA-BFTfBFSrAACwAAGGAABuAAE8AAGcAAAGBFxfBFqjBFfZBFcpAABoBFerAABqAAGGBFhRAACKBFpVBFoDBFnBBFmnAAFyAAF0AAGcAAAGAAE8BFwBBFvDBFuZAAEaAAA8AAAGAAHSAABuBF0RAACKBGGlBGFVBGEdBF_DBF6FAADMBF8pAAA-BF-rAACwAAGGBGBpAAA-BGDrAACwAAA2AAAsAAAiBGqVBGpfBGodBGbFBGMDAAAwBGUBBGPZAAA6BGTjBGSpAABAAADiAAA8BGajBGZZBGYpAABoAADiAAAyAAA4BGnpBGijBGfZAABoBGhnAAHCAAF6BGmBBGlnAAHCAAF6AAGoAADiAAAsAAD0AAAiBJXVBIUpBHrfBGwbAAAuBGylAAA-BHSjBHFdBG2ZAABoBG6FBG5BAABAAAEgBHEDBHDBBG-TAAEmBHAnAAFyBHCRAACKAAF6AAEgAAAGBHRDBHOBBHJFAABABHLTAAEmBHNRAACKAAAsBHQZAABoAAEgAABaBHqBBHfdBHaDBHXTAAGEBHZZAABmAAA8BHcTAAGEBHeRAACKAAA0BHpDBHmTBHjFAAB4BHlZAAGUAAA8BHoRAACKAAAsAABaAAEiBHtlAAA-BITFBISdBH9bBHyTAAC0BH0RAACKBH4BBH3nAAHIAAF6BH8ZBH7nAAHIAAF6AADkBIJBBIGTBIBjAABABIDDAAB4BIFZAAG6AAA8BIIRAACKAAD0BIRZBIOTBINjAAEkAAEiBIQRAACKAAD0AADkAABuAAEyBI0fBIzFBIyDBIZTAAB4BIbRAACKBIpBBIolBIljBIgbAAAuBIirAABCBIkdAAAwAAAsBInZAAA6AAHwAADiBIxlBIsbAAAuBIwZBIvdAAAwAAAsAAAqAADiAAAmAAASBJWFBJVDBJGZBI5RAACKBI7TAAB4BJFlBJEdBI_BAABmBJDjBJCbAAA8AAD0AADoAABuAADiBJUjBJTBBJKRAACKBJMTAAB4BJSlBJRdBJQbAAC6AAD0AABuAADiAADkAABoAAAmAAASBJ1FBJ0dBJzTBJcbAAC0BJwpBJflAAA-BJtfBJiDAAAwBJojBJlZAABoBJnBAABAAAEgBJsBBJrRAACKAAE4AAEiBJvRAACKAAC8BJyRAACKAAE4AAAiAAD4AAAQBN4TBM9FBL4DBJ7VAAB4BK7RBKYBBKTdBKAbAAAsBKCfAAAwBKMlBKFjAAA4BKHZAABmBKLpBKKrAAB2AABqAABoBKSpBKPjAABABKRrAAB2AABkAABiBKXfBKWhAAHgAAD4AABuBKmhBKbfAAHgBKdpAAByBKlZBKilBKhjAAFgAACQBKkbAAC2AABiAACIBK6dBK5ZBK0jBKrlAABgBKtfAAAwBKvbAAAsBKzrBKypAAB2AABiAABkBK4pBK3rAAB2AACOAACQAAEgAAD4BLxbBLSlBLDfBLAhAABSBLCdAAAwAAD4BLRdBLKjBLHZAAA8BLJBAAC6AACIBLMrAACwBLQBBLPZAABmAABqAACOAABuBLiBBLZfBLWhAABSBLYdAAAwAAD4BLhdBLgpBLdjAABABLfrAADAAADCAAC-AABuBLkhAAC2BLwZBLvjBLudBLpfAAAwBLtpBLsrAADAAADCAAC-AAD4AAFaAAEgBL3hBL2fBL1dAAAwAAE8AAC8AAE4BM8fBMjhBL8bAABSBMiVBL_dAAD6BMRjBMKZBMDBAAA6BMFlAAFgBMHpAABoBMJnAAHaAAF0BMQBBMNrAABCBMPpAABAAAA2AABmBMdBBMUZAAA6BMclBMbRBMYrAACwBManAAF6AAGKAAFIAAA8BMhlBMgrAACwAACOAAC6AAACBMpBBMoVBMndAAGEAABaAAACBM7dBMwjBMvZBMupAABoAAAmAAEgBM6pBM1lBM0VAAGEAAACBM5bBM4RAAAsAAFaAAEiAAAmAABaAAAEBN3fBN2VBN1pBNYbBNDlAABiBNFhAABSBNHdAAGEBNXDBNQBBNLZAAGUBNNjAAEmBNPRAAC8AAFKBNWZBNTjAABoBNVRAAC8AAFaAAEgAAAGBNadAAGEBNijBNdZAABoBNhDBNgBAAEmAAGcAAAGBNulBNlRAAC-BNtDBNorAACwBNsBBNrZAAGUAAGgAACOAAAGBN0BBNzDBNyZAAGUAAA8AAAGAAHSAAGAAAAAAAAeBOoDBOnFBN-dBN9fAAAwAADyBOmfBOlhBOCbAABSBOQjBOHZBOGpAABoAAAoBOPBBOOVBOLrAABCBONpAABAAAAoAAAiAAD8BOcZBOTBAAA6BOblBOapBOZRBOYVAAC-AAAiAAAsAAAoAAEEBOklBOjVBOipBOhRAAC-AAAsAAAoAAAiAAA8AAECAABuAAGQAABWBWDVBTEfBRHFBPUHBOvhAAAQBOxXAAAABPPTBO0dAAGEBO8lBO7RBO4rAADCBO6bAAC8AAB8AADeBPIjBO_rAAFiBPHbBPGpBPDBAABABPFRAAC8AADeAACGAAB8BPOZBPNbBPMRAAC8AADeAAB8AADwBPTRBPSbAAC8AAHkAAAWBPeDBPXdAAAwBPZTAAB4BPdRBPcbAAC8AAB8AAAWBQSpBP5bBPilAABiBPujBPlZAABoBPnRAAC8BPpBAABABPtTBPsdAAGEAABmAAAWBPwRAAC8BP4BBPzZAAA6BP3dBP2TAAGEAAAWAADwAAEeBQRdBQAjBP9ZAABoBP_BAABAAAEcBQKBBQDTAAGEBQJRBQGlAAC-BQIZAAA6AAA8AAAWBQQlBQNTAAGEBQPRAAC-AAAWAAEeAAB8BRGhBQxRBQWbAAC8BQwdBQZTAAD6BQhBBQcZAAA6BQglBQfrAADCAAA2AACGBQpjBQoXBQnZBQmlAAFKAACGAAEcAAAoBQvlBQuXBQtrAADCAAA2AAAoAACGAAB8BRFTBQ0dAAD6BQ-BBQ3ZAAA6BQ9bBQ8lBQ7rAABkAAA2AACGAAB8BREbBRDlBRCrAABkAAA2AACGAAB8AAAWAAAmBR5pBRgdBRLTAAGEBRfRBRObAAC8BRYZBRRjAABoBRTlAAC-BRXBBRWDAABmAAAGAAF4BRalAAC-BReBBRdnAAHCAAG-AAF2AAAWBR4bBRjlAABiBRlRAAC8BRvjBRuTBRtDBRqBAAEmBRsZAABoAAGcAAAGAAAWBR3DBR2TBR1ZBR0BAAGUAAF4AADwAAAWAAAGAAB8BTDDBSkTBSHHBR-dAAGEBSGlBSFbBSCRAAC8BSEXAABUAACcAAB8AACGBSJdAAGEBSjlBSaBBSPRBSObAAC8AAB8BSZXBSSZAAGUBSYbBSXhBSWrAABkAAGGAAASAAB8AACcBSijBShbBSeRAAC8BSgZAAA8AAGcAAB8AABAAACGBTCXBTBlBSqbBSpRAAC8AAAWBTAdBStHAAGCBS5BBSwZAABmBS4RBS3hBS0jAAFMBS2rAADCAAGGAAASAAAWBS_jBS-ZBS9rAABqAAGGAAF2AABAAAB8AACGAAAoAAAGBWCdBU5TBT4DBTzHBTKhAABaBTMXAABUBTclBTRRBTQbAAAsAACCBTbbBTYjBTVBAAC6BTXpAAHUAACcBTapAAHUAACcAACCBTybBTfFAAB4BTpjBTkBBTjpAAEmAACGBToZBTnpAAEkAACGAAA6BTxBBTsZAABmBTwpBTvrAAE2AABqAABoAAF4AACCBT1FAAB4BT3hAAD6AAEyBU4bBUVlBT8RAAAsBUOHBUNFBUAhAAAQBUCpAAHUBUGZBUFXAAAAAACcBUMjBULBBUKXAAAAAACcAAGIAABoAAAGBUUXBURhAAD6BUTpAAHUAAAmAAAEBU3FBUmHBUZhAAAQBUhBBUcZAAG6BUgpBUfrAAFiAADmAACGBUlpBUkrAAFiAADmAACGBUohAAD6BUwZBUvpBUsjAAEkBUuBAAG6AAEeAAAmBU2BBU1pBU0jAABAAAFeAAAmAADkAAAGAACCBVpFBVoRBVnbBVAHBU_XAAAAAADyBVCDAADKBVmXBVTlBVGhAAE4BVMBBVJjAAGkBVLpAAC-AAAmBVSZBVPjAAA8BVRpAAC-AAAmAADkBVVhAAE4BVdBBVcpBVZjAABABVbZAAHQAAFeAAAmBVlZBVkjBVjpBVinAAGKAAG-AAAmAAEeAADkAAAEAACCAAAWBWBDBV2lBV1XBV0bBVzRBVwhAAE4BVyHAAFEAAEyAAAWAACCAADyBWAbBV_RBV-XBV7HAAFEBV9hAAE4AAEyAADyAAAWAACCAAAGAABuBZDTBXMdBW5DBWWlBWLbBWKRAAAsAACaBWVhBWOHAABaBWQXAAECBWUFBWTfAAAwAACCAAAAAAE6BW4RBWZbAAAsBW3fBWcFAAAwBWoHBWlZBWgBAABmBWkjBWjhAABaAAE6AAF4BWnhAABaAAE6BW2hBWxjBWwpBWtZAABoBWvnAAHCAAG-AACGBW1BBW0XAAECAAAAAAF4AAAQAACCAACaBXBbBW-lBW9RAAAsAACaBXARAAAsAACaBXLhBXKfBXHHBXGFAAEyAAAGBXJXAAECAAACAACCAAE6BZCbBYJlBYIfBYHhBXkHBXTFAAEyBXdBBXWjAAEiBXYZAADkBXcRBXbDAAA0AAAGAACaBXjZBXgjAAA8BXirAABkAABCAAGcBXmrAABkBYGFBX1XBXujBXrBAACWBXtRAAFCAACaBXwDAAHiBX0BBXzRAAFCAACaAACOBYFRBYABBX5jAACWBX_DBX8ZAAAyBX-nAAF6AAGKAAACBYEjBYDZAAA8AAFAAACOAACaAAFiAAD4AABuBZBfBZAhBYhFBYOHAAEyBYgRBYRXAAFCBYZBBYUZAAA6BYYjBYXpAABAAACGAADwBYfjBYeZBYdpAABoAACGAAFAAAE-AACaBY1jBYsHBYnZBYmpAABoAACGBYrRBYqDAAA0AAAGAACaBY0pBYvZAABoBYzXBYyRAAFCAACaAAAAAACGBY_BBY-ZBY5HAADkBY9RBY8XAAFCAAAAAACaAADwAAF4AAD4AABuAAB8AAAiCS2NB0VLBjiJBcJVBZKTAAAiBbCdBZNbAAB8BaHlBZQfAABuBZShAAD4BZyFBZfjBZWBAAF4BZYZAADwBZeHBZbRAACaBZdXAAAAAAFCAADkBZpHBZipAACGBZoZBZlXAAAABZnRAACaAAFCAABoBZvZBZsRAACaBZuDAAAGAAA0BZxpAACGAABoBaGHBZ1RAACaBaFXBZ-BBZ5jAAE-BZ7ZAAFABZ9pAACGAABoBaEZBaBjAADwBaDpAACGAABAAAA6AAFCAAEyBaJfAABuBaLhAAD4BavHBaurBaPFAAFiBahXBaSRAACaBaYBBaVjAACOBaXZAAFAAAA8BagjBabDAAACBafZBaenAAGKAAF6AAAyAACWBapjBaoDBalBAACOBanRAACaAAFCAAHiBatBBasRAACaAAFCAACWAABkBbBFBa4BBazZAAGcBa3jBa2rAABCAABkAAA8BbAjBa_ZBa8RAACaBa-DAAAGAAA0AADkAAEiAAEyBbWDBbPbBbGhAAE6BbIfAACCBbMHBbLXAAACAAECBbOFAAAGAAEyBbTlBbSRAACaAAAsBbVRAACaAAAsBb6lBbZRAACaBb5bBbcfAACCBb4FBbtHBbghAAAQBbmjBbjBAAF4BblXAAAAAAECBbopAACGBbsZBbrnAAG-AAHCAABoBbxZBbwhAAE6AABaBb3BBb0jAAF4Bb2hAAE6AABaAABmAAAwAAAsBcGbBb9hAAE6BcFHBcEXBcBFAAAABcDfAACCAAAwAAECAABaBcIRAACaAAAsBfJfBcMdAABuBdWTBcnFBcQDAAAGBcclBcTbAACCBcVRAAAWBcXXAADyBcbHBcahAAEyAAE4AAFEBceXAADyBcgbAACCBciRAAAWBcmhBclHAAEyAAFEAAE4BcpRAAAWBcrbAACCBdTHBdSDBcvXAAAEBdDlBdChBc7BBc0ZAADkBc2jAAEeBc4pAAAmBc6nAAG-AAGKBc9pAAAmBdBjBdAZAAFeAAHQAABAAAE4BdRhBdMBBdHZAADkBdLjBdKpAAAmAAC-AAA8BdQjBdPpAAAmAAC-AAGkAAE4AADKBdVXAADyAAAABeYDBdZbAACCBd9lBdcFAAAGBduHBdthBdmZBdhBAADkBdjpAAAmBdljAAFeAABABdopAAAmBdsjBdrBAAEeAAG6AAEkAAD6Bd8hBd1BBdypAACGBd0rAADmAAFiBd7ZBd4pAACGBd6rAADmAAFiAAG6AAAQBeXRBeGHBeBXAAAEBeFhBeEpAAAmAAHUAAD6BeIFAAAGBeWhBeVpBeSZBeNjAABoBePBAAGIBeRXAACcAAAABeUXAACcAAAAAAHUAAAQAAAsBeeHBedFBechAAEyAAD6AAB4BfIhBfHXBe4lBejbAACCBe3FBeujBenBAAF4BetZBeqpAABoBesrAABqAAE2AABmBe0BBexZAAA6BezpAACGAAEkBe2pAACGAAEmAAB4BfERBe7bAACCBe_jBe-pAACcAAHUBfDBBfCpAACcAAHUAAC6BfGbAACCAAAsAABUAABaBhHFBgWpBfNDAAAGBftTBfQXAAAoBfSlAACGBfqbBfVdAAB8BfpHBfeBBfZjAABABfbZAAF2BfdrAAGGAABqBfoZBfhRAAAWBfjhAAASBfnjBfmrAAGGAADCAAFMAABmAAGCBfsRAAAWAAC8BgLHBgKdBfxlAACGBf7BBf0jAABABf2bAAB8Bf6RBf5ZAAGcAAA8AAC8BgHRBf-XAACcBgGZBgBbAAB8BgDhAAASBgFrAAGGAABkAAGUBgJbAAB8AAC8AAGEBgVdBgOlAACGBgQbAAB8BgURBgTXAACcAABUAAC8AAGEBgwdBgZbAAB8BgvlBguRBgljBgeDAAAGBggTAAAWBgiZAADwBgkBAAF4AAGUBgnTAAAWBgpDAAAGBgtBBgsZAAGcAABoAAEmAAC8AABiBhGTBgzRAAAWBhFbBg8ZBg7lBg4BAAF2Bg6nAAG-AAHCAAC-BhEjBhDlBhABAAF4BhCDAAAGAABmAAC-AABoAAC8AAGEBi7HBiyDBh_pBhMhAAAmBhiRBhPTAAAWBhhdBhYBBhTbAAB8BhVlAACGBhXrAAA2AABkBhgZBhbbAAB8BhdlAACGBhfrAAA2AABkAAA6AAD6Bh-bBhldAAB8Bh9TBh2BBhvjBhqlAACGBhsXAAAoBhurAAA2AADCBhxXAAAoBhzZAAEcBh1lAACGAAFKBh8ZBh5lAACGBh7rAAA2AADCAAA6AAD6AAC8BiZbBiCdAAB8BiUjBiLBBiGlAAEeBiKTBiJRAAAWAAC-AAGEBiTTBiORAAAWBiSlBiRZAAA8AAA6AAC-AAGEBiYZBiXBAAEcAABAAABoBixlBimjBilRBieBAAEeBikZBihdAADwBijTAAAWAAGEAAA6AAC8BiwZBivRBiuBBirTAAAWBitdAABmAAGEAABAAAC8AABoAABiBi6dBi5TBi2RAAAWBi4bAAB8AAC8AAB4AAAwBjhhBjgXBjDTBjARAAAWBjCbAAHkAAC8BjfdBjYlBjNjBjIZAADwBjKbAAB8BjMRAADeAAC8BjXrBjQbAAB8BjSpAACGBjWBBjVRAADeAAC8AABAAAFiBjaRAADeBjerBjdbAAB8AAC8AADCAAGEAAAAAAAQBuKHBoXXBkWTBjnDAABWBjpFAAGQBkTdBjsfAABuBjuhAAECBkSbBkFjBj6ZBjzlAAA8Bj1VAAAiBj3pAAAoBj5RAAAsAAC-BkEBBj9lAAEEBj_pAAAoBkBRAAAsBkDVAAAiAAC-AAA6BkPZBkIBAAD8BkKVAAAiBkOrBkNpAAAoAABAAABCBkRpAAAoAABoAABSBkVfAADyAAAwBlSFBkZfAAAeBkbVAAAABkdpAAGABk7bBk6dBkzjBkolBkjBAAHSBklDAAAGBknZAAA8AAGUBkyRBkrDAAAGBkxrBkuBAACOBkwZAAGgAAGUAACwAAC-Bk5ZBk2DAAAGBk4BAAGcAAEmAABoAAGEBlRlBlQhBlPdBlADAAAGBlIBBlDZAAEgBlHjBlGRAAFaAAC8AABoBlOZBlNjBlMRAAFKAAC8AAEmAAGUAAGEAABSAABiBmYDBlVfAAAEBlvhBlqBBlZdAABaBlljBlcpAAAmBlilBlfbAAEiBlhRAAFaAAAsBlkVAAACAAGEBlnZAAEgBlppAAAmAABoBlsVAAACBludAABaAAGEBmXbBlyVAAACBmWdBmFjBl6BBl3lAAC6Bl5rAACOAACwBmEZBl9lAAA8Bl_RAAFIBmDrBmCnAAGKAAF6AACwAAA6BmNZBmIBAABmBmMrBmLpAAA2AABAAABCBmVBBmUlBmTpBmSnAAF0AAHaAABoAAFgAAA6AAD6AABSBoWVBnXRBmibBmdhAAE4BmffAAC8BmhdAAE8AAAwBnClBmzBBmyhBmnZAAEgBmpjAAFaBmrdAAD4BmxfBmupAAC-BmwrAADCAADAAAAwAAC2Bm9fBm2dAABuBm4pAAC-Bm8jBm7rAADCAADAAABABnBhBnAdAAD4AAAwAABSBnSfBnFdAABuBnNjBnMrBnJBAACOBnLZAABqAABmAACwBnRZBnQBAACIAAC6AAA8BnWhBnVdAAD4AAAwAABSBn7BBnuhBnbdAAD4BndZAAEgBnjjBngpAACQBnirAACOAAB2BntlBnsfBnrbBnorAABkBnqpAABiAAB2AAAsAAAwAABgBn6fBn5pBnyZAACIBn2lBn1bAABiAAC2Bn4jAACQAAFgAAByAAHgBoBdBn-fAABuBoAhAAD4AAHgBoVbBoUfBoLlBoGpAABiBoKjBoJrAABkAAB2AABABoTjBoSZBoPpAABoBoRrAABqAAB2AABmAAA4AAAwAAAsAAB4BrjhBo4VBobFAAAQBoddAAD4BofTAAAiBo3bBokpBojRAAE4AACKBo2lBopfBooRAAC8AACKBo1DBowjBotBAAEiBovRAAE4AACKBo0ZBozBAAEgAABAAABoAAAwAAA-AAC0Bp8pBpdfBo8FAAASBo-DAAAmBpOZBpBjAABoBpDBAADkBpNRBpMTBpHlAADiBpJdAABuBpLbAAD0AAC6AAB4AACKBpcRBpbTBpSlAADiBpUdAABuBpaBBpXjAADoBpZbAAD0AAA8AABmAAB4AACKBpfFAAASBphDAAAmBp7TBp6RBptBBpmlAADiBpsbBppZAAAqBprdAAAsAAAwAAAuBpvlAADiBpzjBpyZAAHwAAA6Bp5bBp4rBp3dAAAsAAAwAABCAAAuAACKAAB4BqmfBqllBqAFAAEyBqCdAABuBqYbBqNBBqGZAADkBqKTBqJRAAD0AACKBqMjAAEiAAEkBqRTBqQRAAD0AACKBqXjBqWDBqVZAAA8AAG6AAB4AABABqkTBqjRBqgBBqdZAADkBqfnAAF6AAHIBqinAAF6AAHIAACKAAC0AAA-BribBrhlBrCjBqrBAAEiBq3dBquDAABaBqyTBqxRAAAsAACKBq2FBq1ZAAA8AAGUAAB4Bq9DBq8TBq7RAAA0AACKAAGEBrBTBrAZAAA8AABmAAGEBrQdBrFDAABaBrJBBrIZAAEgAABoBrPFBrOTBrNRAAAsAACKAAEmAABABrgZBrdFBrUDAAAGBrWBAAEgBrcTBrbnBraRAAF6AACKAAFyAAEmBrfBAAEgAABAAABoAAA-AAAuBuJbBseTBsdRBsMlBrpVAAAiBrrfAAD0BrtdAAAsBr7FBrwpAADiBr2jBrzBAAGoBr1nAAF6AAHCBr6ZBr5nAAF6AAHCAABoBsLDBsEBBr_jAAA4BsBZAAAyBsDpAADiAABoBsKZBsHjAAA8BsJpAADiAABAAAA6AAAwBsOVAAAiBsQdAAAsBsWDBsVpBsUrAAA2AACwAAA-BscFBsbpBsarAAGGAACwAAA-AADMAACKBuIdBtTFBs8lBsjfAABuBsrjBsmBAAHSBsoDAAAGBsqZAAA8AAEaBs3ZBs2RBsvVAAE8BsxDAAAGBszBAAGcBs1nAAF0AAFyAACKBs7pBs6rAAGGAABqAABoBtSRBs_DAAAGBtLZBtCBAAGcBtEVAAE8BtKpBtHfAABuBtJrAAGGAACwAAA-BtRjBtQrBtPBAACOAAEaAACwAAFgAACKBuDDBtulBtXfAABuBtdjBtaBAAC6BtcZAAA8AAA6BtpZBtgBAABmBtorBtnRBtkVAADCBtmpAAA2AABAAACKAABGBttpBtsrAAA2AABqAABoBuCRBt5ZBtyfAABuBt0BAABmBt4rBt3pAAA2AAA-AACwBuBjBt8fAABuBuABBt_rAACOAACwAAA6AAFgAACKBuHRBuGfAABuAAHiAACKAAECAAC2ByUFBuNDAAAGBw9TBvKdBuRfAABuBvDbBuUVAAAiBuwlBudjBuYRAAAsBuaZAAA8BucBAAHSAADEBunBBugRAAAsBuiZAAGcBumXBulpAAAoAABoAACKBupRAAAsBuvZBuuXButpAAAoAADGAACKAADEBu4BBuzRAAAsBu3XBu2pAAAoAAC-AACKBvCjBu7RAAAsBvBZBvAXBu_pAAAoAAC-AACKAADEAAEKBvJhBvGVAAAiBvIXAAECAAAuAABSBw8bBwNlBvgfBvPRAAD0BvVBBvSjAACWBvUXAADyAACKBvZjBvYZAAA8AABmBvbpAABiBvfhBveXAADyAACKAABaBv6BBvvRBvkjAAGoBvmVAAAiBvopAADiBvuZBvthBvsXAAFCAAGCAABaAABoBv5XBv4hBvzjAAHuBv1ZAAHsBv3pAAAoAABoAABaAACKBwMZBv9jAAA8BwDpBwARAADiBwCXAAAoAACKBwLhBwKXBwHRAAFCBwJVAAAiAADGAACQAABaAABmBwnBBwiXBwVZBwSfAAA6BwUhAAHsAABaBwhjBwYVAAAiBwapAAAoBwgRBwdfAADyBwfhAAFCAABaAAC-AAEWBwmfBwlRAAD0AACKAAGCBw7jBw2XBw1ZBwsfAADyBw0hBwvpAAAoBwxRAAFCBwzVAAAiAAC-AABaAABmBw6fBw5RAAD0AACKAAGCAAEKAAC4ByLdBxiBBxJVBxIRBxDbAAE8BxFfAABuBxHhAAD4AABSAABsBxLfAABuBxhbBxgXBxXlBxQjAAHSBxSZAAGcBxWhBxVrAAFkAABqAAG0BxfRBxerBxbjAAGqBxdhAAFCAAG0AACwAABsAABUAAGYBx4hBxlVAAD4Bx3RBx2XBxxjBxuZBxrbAAFCBxtfAABuAAGYBxwbAAFCAACiBxzbAAFCBx1fAABuAAGYAABUAABsByKbByDjByCZBx9lAAA8ByBRByAVAAE8AAG0AABsAAEgByJlByIVByHRAAE8AABsAAG0AAEKAAC2ByTbBySXByRhByQRAAFCAABsAABaAABWAAC4BzsVBzffByYTAAAiBzIpBybdAABuByxbByeRAAC8ByglAABiByoZByjjAABoBynBBymDAAGIAABsAAEKBywjByvBByuDBytnAAFyAAF6AABsAAEQAABgBzHRBy0lAAC-By8ZBy3jAABoBy7BBy6DAAGIAAC4AAEKBzGBBzFhBzEDBzDjBzCnAAFyAAF0AAA8AAC4AAC2AACiAAAsBzeXBzdhBzURBzNbAAC8BzPdAABuBzTlBzSrAADCAAGGAACuBzWdAABuBzclBzbbBzarAABkAAGGAAAsAACuAAASAAGABzrhBzqXBzpbBzkdAAD4BzmRAAE4BzoTAAAiAAG4AABYAAAeAAEyB0MfBz7TBz4pBz3RBzylAADiBz2hBz1XAAAoAAAAAAAQAAG2Bz6XAADyAAAAB0LDBz-dAABuB0KhB0JbB0ElB0DrAABkAAFiB0IRB0HXAAFCAAAAAAG2AAGuAAAQAAB4B0UhB0TXB0SbB0RRAAFCAAG2AABYAAAAAAAQCHrJB8cVB43dB1WTB0rDB0cFAAB4B0mHB0fRAACaB0hhAABaB0jXAABUB0lbAAEIAAFCB0ofAAGEB0qhAAD6AAEyB0thAAD6B0vfAAGEB1VFB1GZB09lB00jAAEMB02RAACaB08HB05XAAAAB07bAAEIAAFCAAAaB0_bAAEIB1BBAAG6B1FjB1EpAAEkAABiAAFuB1UBB1NlB1KjAAF4B1MpAACGAABoB1PbAAEIB1TjB1SrAABCAABkAAA8AAFsAAEsB3cDB1nFB1abAACyB1chAADMB1ilB1fRAACaB1hfAAAwAADYB1kfAAAwB1mRAACaAADYB17bB1ylB1rfAACCB1thAAE6B1xHB1wXAAFGAACmAAEyB12HB11XAAFGAACmB14fAACCB16hAAE6AAEyB2blB1-pAACGB2WHB2LBB2EjB2DXAAE-AACmB2GZAABmB2KfB2JXAAGCAACmAABoB2VjB2UXB2PfAAGCB2RRAACaB2ThAABaAADYAACmAABAB2aXB2ZrAACkAAGGAACmB23fB22XB2fHAAGCB2tjB2mZB2jpAABoB2lrAABqAAGGB2oRAACaB2sBB2rnAAFyAAF6AAG8B2xBB2wZAABmAAA8B21pB20RAACaAAEAAABAAACmB3JBB3GhB27HAABaB3FXB2-ZAABmB3EjB3BRAACaB3DnAAFyAAF6AAA8AAAeB3IRAACaAADYB3bjB3QHB3NRAACaB3PhAABaAADYB3ahB3ZXB3URAACaB3YZB3XpAAHwAABiAAA6AAAeAAEyAACWB42XB41HB3gFAAAAB3iRAACaB4OBB4BhB32lB3njAAE-B3xfB3qbAACCB3sZAACIB3urAACkB3wpAACGAACAB3zrAACkB31ZAAEgAABqB34ZAAEgB36bAAE6B4AjB39pAACQB3_rAACOAACAAAA8B4NfB4MpB4FlAACGB4HjAACQB4JbAACCB4LZAACIAAA8AAB-AAEsB4glB4XfB4SbAACCB4UpAACGB4WrAACkAACAB4fhB4eZB4bjAAFOB4drAACkAABGAAA6AAEsB40jB4rfB4oZB4lpAABoB4nrAABqAACAB4qbAACCAAAyB4zhB4yZB4vbAAE6B4xpAAHwAABiAAA6AAEsAAA4AAAaAACmB7TfB46bAACCB6AHB55XB4-FAAAAB5clB5BRAACaB5RBB5EjAAE-B5GZAACIB5QTB5JDAABUB5LpAACGB5PhB5OrAACkAACAAAB-AAAsB5VDB5UTAABUAAAsB5bZB5YpAACGB5arAACkAACAAABmB5iDB5fTAABUB5hRAACaAAAsB5uBB5lZAACIB5tjB5opAACQB5shB5rrAACOAACAAAB-AAA8B54jB53ZB5ypAABoB52hB51rAABqAACAAAB-AABmAAC6B5_hB58FAAAQB5-RAACaAADqAAFWB6elB6DRAACaB6dDB6cTB6TBB6IjAAESB6KFAAB4B6MpAACGB6SXB6RhB6QrAACkAAGGAAASAADqB6VpAACGB6bXB6YFAAB4B6arAACkAAGGAADqAAAsAAAaB6-BB67XB66DB6rFB6kTAAB4B6ojB6nRAACaAAAsB6qZAAA6AAA8B65hB6yZB6vTAAEaB6xRAACaAAAsB60RAACaB64jB63nAAFyAAF0AAA8AAFWAAAaB69RAACaAADqB7SjB7RZB7QhB7DpAABoB7PXB7ODB7LTB7IFAAB4B7KnAAHaAAF0B7NRAACaAAAsAAAaAAHOAAFWAACoAAEGB8bhB7wHB7XFAAAQB7vDB7aTAAG0B7cbAAE6B7glB7fRAACaAAAsB7uXB7pjB7opB7lBAACQB7nRAACaAAAsAABiB7tZB7sBAAEgAACWAAA8AABcAAAwB8aXB7zRAACaB8ZFB8GBB79jB74lAAF4B76bAAE6B78pAABAAABiB7_ZAAHcB8DlB8CrAACkAABqB8FbAAE6AAA8B8SjB8RZB8KlAAFOB8MbAAE6B8QTB8PpAAHwAABiAAAsAACoB8WlB8VrAACkAACOB8YbAAE6AAEGAACUAABcAABKCCiFB-VfB9mTB8pDB8idAAAwB8kXAAHiB8mbAACCB8oRAAAYAADqB9lHB9EpB85BB8ujAABAB8whAAASB8ybAACCB80XAAAeB84RB83dAAF-AAFWAAE4B87hAAASB89lAACGB8_bAACCB9DdB9CRAAF-AAE4AAFWB9WBB9HZAAA6B9NlB9KjAAF4B9MhAAEyAAHwB9VRB9QbAACCB9SdAAF-B9UhAAEyAAFWAAC-B9YhAAEyB9abAACCB9glB9fRB9edAAF-AAFWAAE4B9kRB9jdAAF-AAFWAAC-AAAaB9qHB9phAAEyAADOB-UDB9tdAAAwB-ThB-ClB9xbAACCB97BB90jAAF4B96XB93ZAAA6B95pAACGAAEkAACmB-BZB9-pAACGB-ArAADmAAEwAACoB-EbAACCB-MjB-LpB-IZAABoB-KBAABAAACoAAHUB-SBB-RRB-QZAAA6AAA8AAAsAAEGAADOAAAaCBldCAUTB_dRB-aDAAAYB_CZB-dBAAF8B-vjB-glAABgB-spB-jXAACcB-rHB-mhAAASB-obAAAsB-qrAAGGAABkAAAaB-ubAAAsAABiB_BHB-6pB-zXAACcB-1lAACGB-3bAAAsB-5hAAASAAFuB-8bAAAsB_AlB-_nAAF6AAFyAABiAAAaB_QpB_PHB_GXAACcB_OBB_JjAABAB_LlAACGB_NbAAAsAAA8AAGSAAAaB_cjB_XBB_UlAAF4B_WbAAAsAABiB_bhB_aXAAECAAGSAAFsAABoCATbB_gDAACyB_8lB_pBB_kjAAF4B_mZAAF2B_opAACGAABoB_zZB_sjAAA8B_yHB_vpAACGB_xnAAF0AAFyAAAaB_7HB_2pAACGB_6hB_5XAAECAAGSAAFsAAAaCASpCARHCAGBCABjAABACADZAAF2CAFrAAGGAABqCAIXAAGACAQZCAPjCAMhAAASCAOrAAGGAADCAAFqAAGSAAAaAAC-AAC8CAyDCAXbAACyCAxhCAgpCAbHAAASCAfRCAeXAACcAACmAAC8CAwlCApjCAkBAAF4CAmZAAHGCAoHAABaAADSCAvZCAsBAABmCAuHAABaAADUAABoAABiAADOCBkHCA3pCA2hAAASAADOCBLBCBCbCA7ZAAF2CBBjCA-lAAF4CBArAACOAAEwAABoCBKlCBFjAAF4CBJhCBIZAAEgAABoAADOAABiCBjZCBYlCBXjCBQbAAA8CBWRCBVXCBUhAAFKAADOAACmAAC8AAEmCBiRCBhbCBgXCBfjCBehAAFCAADOAAEmAACmAABiAAC-AAGUAAAaCChTCB0pCBrHCBqXAAGAAABcCBzDCBuRAAAYCByhCBxXAAB6AABcAABKAAAaCCghCCfXCCMbCB5RAAFCCCBZCB8BAAF2CCAlCB_rAAFkAAHEAAC-CCLjCCKlCCFBAAF4CCJDCCIHAABWAACoAABmAAC-AABoCCelCCdRCCWjCCRBAAF4CCTDAAAYCCVZAAFKAABmCCcZCCZDAAAYCCbnAAF6AAHCAABoAAC8AABiAABcAABKAAGECHKHCFzDCEMdCEJTCDSRCCpXAABWCCrbAAAsCC_BCC2lCCvjAAA4CCxpAACGCCzZAABmCC1fAAF-AABoCC4ZAABmCC-jCC7rAACOCC9fAAF-AABkAAA8CDBfAAF-CDNjCDMZCDFlAABgCDLpCDIhAABaCDKrAABQAABkAABiAAA6CDRlCDQpAACGAABAAACWCDqBCDVXAABWCDnbCDglCDZjAAC6CDbfAACCCDdZAABmCDfpAACGAABoCDmpCDjZAABmCDlrAAE0AADCAAC-CDphAABaAAE4CEGbCD3lCDufAACCCD2ZCDxjAAA8CD1rCD0pAACGAABAAABCAAA6CEFjCD6fAACCCEEZCEDpCD-XAABWCEAhAABaCECrAAE0AADCAAC-AAA6AAGkCEIhAABaAAE4CELhAABaAADOCE-TCE7fCEQbAACCCESXAABWCE6RCEnlCEeBCEXjAAA4CEdhCEaZAADkCEcnAAF6AAGKAAFWCEgpAACGCEmZCEljCEknAAF6AAHKAABAAAHMCE5pCEyZCExhCEsjAABoCEuBAADkCEwrAABQAABCAAFWCE4BCE3jCE2hAADoAAFWAAA8AAHMAAHOAADqCE9XAABWAABcCFyhCFxfCFYZCFDBAADkCFLlCFGbAACCCFIpAACGCFKrAADmAAEwCFVRCFSpCFPjAABoCFRXAACcAACmCFUbAACCAAHUCFXbAACCAAAsCFabAACCCFolCFnBCFkjCFjXCFgpAACGCFirAACOAAEwAACmCFmpAACGAAEkAAG6CFwRCFvjCFuBCFtpAADoAAHUAAG6AAA8AAAsAAGEAADOCHJhCHIXCGfBCGafCF5ZAACICGDlCF8bAACCCF-pAACGCGCTCGBrAADmAACAAAB4CGRRCGGbAACCCGIpAACcCGQTCGLdAAECCGPjCGOrAACOAACAAAA8AAB4CGZTCGUdAAECCGYjCGXpAACQAAC-AAGmAAB4CGedCGdTAAECAAB4AAAwCG_fCGupCGjlAACGCGlRAACcCGtjCGoZAABoCGsTCGrdAAECAABmAAB4AAGkCG-jCGxbAACCCG9TCG0dAAECCG8RCG7ZCG4lAAFKCG6rAABqAACAAABmAADKAAB4AABACHHdCHEjCHDTAAECAAB4CHGTAAECAAB4AAAwAAGeAAEqCHqhCHpXCHoTCHPdAAECCHnfCHmrCHTlAADmCHVbAACCCHfjCHYZAABqCHeBCHdDCHcnAAFyAAF0AAAaAACoCHlBCHkDCHjZAAEaAAA8AAAaAAEGAAFiAACUAAGwAAAAAAAQCOrdCKwTCJRDCH8HCHxXAABWCHzhAABaCH7bCH4lCH3RAAAsAACKCH6RAAAsAACKAAC2CJCFCIdBCIAVAAB4CICfAAAwCIYbCIRlCIGjAAC6CIIRAAAsCIKZAABmCIQXCINhAAECCIPpAAB6AABoAACKCITRAAAsCIXXCIWpAAB6AAC-AACKCIchCIbXAAECAAAuAABSCIffAAAwCI9bCIiRAAAsCIylCItZCImjAAA8CIoVAAB4CIsXCIrpAAB6AADGAACKCIxhCIwVAAB4AADEAADkCI8jCI1VAAB4CI7XCI6ZCI5pAAB6AAC-AADEAACKAAEKCJBhCJAXAAECAAAuAABSCJIhCJFXAAECCJHVAAD6AAAACJQbCJPpCJOVCJNfAAGEAAEyAAAQAAASAAC2CJrhCJUXAAECCJqHCJlFCJYVAAAQCJapAAASCJklCJhbCJefAAEyCJgnAAF0AAHKCJjfAAEyAAAuAAA-CJpfCJoVAAD6AAGeAAAgAAAaCKvbCKgFCKHlCJwRAAAsCKGHCKFXCJ6BCJ1jAAEECJ3ZAAD8CJ5pAAGAAAHwCJ8pAAGACKEZCJ_fAAAeCKBjAAA8CKDnAAF0AAFyAAFsAACKAAAaCKfHCKcXCKVZCKMBAAD8CKUjCKPpAAEoCKRVAAAACKTRAAAsAAC-AAEeCKbjCKarCKZBAACOAAFsAACwAAFgCKeRAAAsAACKAAAaCKuHCKnlCKmpCKlfAABiAAEsAAB-CKtpCKsfCKrVAAGEAAEqAAEsAAB-AAAaAAC2CM0DCMBVCLObCLNRCLAlCK3FAADKCK_XCK6HAAFECK8hAAE4CK-fAAC8AAEyAACmCLCFAADKCLGHCLFXAAFEAACmCLMpCLJfAAC8CLLhAAE4AAEyAACuAAAWCMAhCLRHAABaCLTFAADMCL_XCLulCLjBCLiRCLZjAAFMCLbZAABmCLhfCLepAAC-CLgrAADCAAGGAABYAAAWCLtZCLojCLnRAAFKAAAWCLspCLrRAAC-AAAWAABAAACiCL4BCL3nCL2pCLzZAABmCL1fAAHCAABYAACuAAG-CL-jCL9ZCL8pAAHwAACuAACiAAEKAACmAAC2CMFHCMEhAABaAADOCMzFCMmlCMjbCMUBCMLjAAC6CMNfAAAwCMPZAABmCMThCMSrAAFkAABqAADOCMWfAAAwCMiZCMZjAAA8CMhpCMgrCMfRCMeXAADQAACmAAAWAACOAADUAADSCMlfAAAwAADaCMyRCMxrCMqfAAAwCMwbCMvXCMuhAAFCAADOAACmAADaAACwAAAWAAGwCOqHCNTFCNOhCM5VAAAQCM7pAAASCNNlCM-fAAEyCNMbCNFjCNEXCNDRAAFCAAAWAACmCNLBCNKXCNJZAAEgAABoAACmAAEmAADaAADICNSXCNRVAAAAAADOAACmCOThCOSXCN5BCNulCNbbCNaRAAFCAAAWCNdZAAEgCNtVCNkjCNhpAACQCNjRAAFaAAAWCNsRCNrfCNopAAC-CNqrAADCAACAAAD-AAAWAAB4CN4rCNxZAAEgCNzjAACOCN3bCN2RAAFCAAAWAAA8AACwCORVCOQRCN9bAAE4COFlCOEZCOBjAAFKCODpAAC-AABAAAEcCOPjCOOfCONZCOKpAABoCOMrAABqAACAAAEcAAD-AAEeAAAWAAB4AACmCOpVCOoXCOnfCOmpCOblCOabAABiAAC2COhjCOeZAABoCOgBAACQAAFsCOlBCOkZAACIAAFgAAEeAAB-AAEsAACmAAB4AAAaCS1hCQwHCP7XCO-FCOxVAAAACOzfAAAeCO1pAAASCO9lCO8TCO7bCO6RAAFCAAHqAAB8AAGEAACECP6bCPflCPCRAAFCCPafCPRBCPGZAACICPIjAAEiCPQTCPLDAABWCPNrAABkCPPpAABiAACAAAAWCPTrAABkCPZTCPWDAABWCPYpAABiAACAAAAWCPeTCPdDAABWAAAwAAAWCPhRAAFCCP5TCPkDAABWCP4fCPvBCPoZAACICPujCPrpAACQCPtrAACOAACAAADwCP3jCP2ZCPzpAABoCP1rAABqAACAAABmAAEeAAAwAAAWAAB8CQvfCQubCQRlCQAFAAEyCQQRCQDVAAC8CQPTCQMBCQHjAAEiCQJZAADkCQLnAAF6AAGKCQODAAA0AAGeAACmAACKCQXVCQUFAAAQCQWRAAC8AACKCQtpCQaFAAASCQmZCQdjAABoCQfBAADkCQlRCQkDCQjTAAA0AACmAAEeAACKCQsTCQrjCQqBAADoAAHMAADwAACmAAA-AAB8AABcCSCXCSBbCRYlCQ1RAAFCCRBfCQ4rAABkCRATCQ9FCQ8DAAHiAAAaCQ_pAABiAAGGAAAWCRXFCRWTCRNZCRGjAAA8CRMDCRJBAAEaCRLpAAB6AACsAAAaCRVBCRSjCRRDAAEYAAAaCRUrAAFkAABqAACoAAAWAACUCRaRAAFCCSATCR3fCRsjCRhFCRgDAAHiAAAaCRrpCRkZAABoCRqVCRpBCRoDAAEmAAAaAACoAAG2AACuCR2BCR1ZCRwFAAA6CR0VCRzDAAEaAAAaAAG2AADwAAEKCR_rCR-FCR9pCR8DAAB6AAAaAACEAACUAACeAAAWAAB8CS0fCSzbCSclCSbRCSIVAAC8CSaTCSZFCSSBCSNjAACWCSPZAAA6CSRnAAF6AAGKCSYZCSVjAAA8CSXrAABkAACOAACoAAAAAACmAACKCSyRCSfVAAC8CSxTCSwFCSrjCSmZCSlpAABoAAA-CSqBCSppAABAAAA-AACoCSvBCSuZAAA6AADwAAEKAAAAAACmAACKAAB8AABcAAFWCqOfCjHVCZ2FCT5HCS8hAAAQCS-XAAAACT4pCTjdCTYbCTDlAABiCTFTAAGECTHRAAC8CTPjCTKrAAFiCTOJCTNLAAB8AACmAACKCTXJCTSDAAAwCTWBCTVLAAB8AACmAAA4AACKCTarAAFiCTcTAAGECTiJCThlCTgLAACEAACmAAFkAAC2CTvbCTmrAAFiCTolAABiCTuLCTtJCTsTAADaAAECAACwAAFWCT3TCTyrAAFiCT2lCT1RAAC-AAFCAAFkAAECAAAOCXBpCU4dCT9TAAGECT_DAAAwCUdRCUClAAC-CUOjCUFZAABoCUHBAABACUNLCUKbAAC8CUMJAAHqAACiAAAaCUQbAAC8CUWBCUVLCUUZAAA6AAA8AAAaCUcJCUbhCUaLAAHqAAAaAAEiAAEKCU3JCUqjCUhZAABoCUjBAABACUpLCUmlAACECUobAAB8AAAyAAAaCUulCUtLAACEAAAaCU2BCUxZAAA6CU1bCU0LAAB8AAAaAAA8AAA4AABsCVybCVRBCU8jAABACU-RAAC8CVGDCVBTAAB4CVDlAABiCVFZAAA6AABgCVIlAABiCVKZAAA6CVQJCVPTCVOLAADaAAAaAABgAAEWCVTlAABiCVlDCVWTAAB4CVYRAAC8CVgZCVbjAABoCVfJCVeLAAD-AAEAAAEKCVkJCVjLAAD-AACoAAEQCVxZCVojAABoCVqRAAC8CVwLCVvTCVuJAADaAAEKAAA4AAAaAABmCWSBCV1jAABACV_DCV4TAAB4CV-RCV7lAAC-CV9ZAAA6AAA8AAAsCWRJCWGRCWDlAAC-CWFZAAA6AAA8CWQhCWJZAAA6CWPlCWOLCWNTAADIAAAsAAAaAAA8AABaAAC4CWyDCWVTAAB4CWlZCWYjAABoCWclCWbRAAC-AAAsCWkJCWjRCWiLCWhXAADWAAEEAAEGAAAsAAEKCWxRCWolAAC-CWwJCWvjCWuLCWtXAADWAAD8AACoAAA8AACiAAAsCXAZCW1jAABoCW_lCW4RAAC-CW-JCW9LCW8TAADIAAAsAAAaAAC4AAC6AABmCZ1hCZ0XCXzDCXGTAAB4CXSbCXJRAAC8CXNlCXMrAABkAABICXRJCXQLAAD-AADiAACGCXUdAAAwCXiBCXXZAAA6CXbjCXarAABCAABICXhlCXgRCXfrAADCAABIAAAsAAA8CXolCXnRCXmrAADCAABIAAAsCXyjCXxJCXwRCXvZCXurAABqAABIAAEuAAAsAACGAACSCYxBCYwrCYRbCX4RAAC8CX6lAABkCYGTCX9dAAD6CX_ZAAA6CYBjAABCCYFJCYELAADaAAAaAACGCYQJCYJZAAA6CYLjAABCCYPLCYOdAAB8AABgAAAaAABsCYhdCYUTAAD6CYWjAABCCYYZAAA6CYglCYfLCYcJAACeCYeRAADCAABsAAAaAAA8CYjjAABCCYlZAAA6CYvlCYuJCYtLCYqRAADCCYsTAADuAAAsAAAaAAC4AAA8AABICZTbCY0RAAC8CZCTCY3dAAD6CZBjCZALCY7JAADaCY_lCY-rAABkAABIAACGAAAaAACSCZGlCZFrAABkAABICZSJCZRjCZQLCZNZCZMnAAHmAAF6CZPdAAB8AABmAAAaAAA4AABsCZrdCZWTAAD6CZkJCZjLCZaRAADeCZijCZhZCZelAADwCZgnAAGKAAF6AAAyAACSAAAaCZqlCZpRCZorAADCAABIAABsAACGCZzJCZyjCZxZCZwrAABqAABIAABmAACSAAC4AAAOAAAUCfmpCbVdCZ6TAAGECaQlCZ9bAABiCaJLCaAJAACECaCRAAC-CaIDCaHHCaGhAABaAAC2AACYAAAYCaPDCaOHCaNXAAGCAACmAACYAAAGCbUHCajDCaUXAAGCCaWhAABaCaeJCadLCaabAAB8CacRAAHqAAFCAACmCaibCahRAAC8AACKAAC2Ca7jCamZAABoCa6LCaxRCaqbAAC8CasJAAHqCawBCavhAADoAAC2AAF2Ca5JCa2BCa1XAACQAACgCa4bAAB8AAAyAAAYAAAGCbJRCa-bAAC8CbILCbBJAAHqCbHBCbGZCbFhAADkAAC2AAA8AAF4AAAGCbTBCbSJCbRXCbOZAACICbQnAAHCAAF6AACgAAAYAAA4AACYCdTbCbYlAABiCcOZCbbjAABoCcNHCb4DCbpTCbghAAG0CbiXAABUCbmJCblLAADaAAFWCboRAAC8AACKCbrRAAC8CbxBCbuhAADkCbwXAACIAAECCb3JCb2LCb1XAAGOAAGiAAGoAAF4Cb6RAAC8CcGBCb9hAADkCb_XAACICcFJCcETCcDLAADaAAAGAACgAACKCcMJCcLTCcKLAADaAAAGAAA4AAF4AACYCc8LCcRRAAC8CcnTCcUJAADaCcgjCcfHCcaDCcZXAABUAACKCceBCcdXAACQAACKAABmAACYCcmHCclDCckXAABUAACKAAHGAACYCczBCcyjCcxHCcsXAACQCcwDCcvhAADoAAECAACgAACYAABgCc7JCc6XCc5DCc4HAAGOAACYAABmAAHYAAF8CdSBCdRDCdGjCdFHCdCTAAEmCdEhAADoAAFWAACYCdIRAAC8CdQTCdPJCdOHCdNXAABUAAGaAACYAADwAABgAAAGAAGcCe_DCd-TCd9HCdmjCdZBAAEmCdbhAAG0CdlJCdkLCdflAADICdhXAABUCdjrAAE2AAFkAAFWAAC2CdwlCdpXAABUCdrRAAC-CdvLCduJAADIAACKAADqCd8ZCdzXAABUCd1hAAG0Cd7JCd6LCd5RAAAWAAFCAAFWAAC2AAA8AACYCemXCeTZCeCjAABoCeGlCeFRAAC-AAAsCeKBCeJHAACIAACYCeSLCeRHCeQJCePRAAGMAAAsAAF4AACYAAHSCeXlCeWRAAC-AAAsCeljCecBCebHAACQAACYCekJCejHCeiLCehRAAGMAAAsAAGcAACYAAF2AAA8Ce-LCe9RCeqlAAC-Ce0jCetZAABoCezBCeyhCexHAADoAACYAAECAAHYCe8BCe7hCe6ZCe5HAADkAACYAAA8AAECAAHWAAAsAACmCflJCfkLCfHlCfETAADICfGRAAC-AAAsCfVjCfKZAABoCfUHCfTBCfOXAACQCfSRCfRTAAAWAACgAADsAABmAACYCfjBCfiHCfhZCfahAADkCfcXAACICfgRCffTAAAWAACgAADsAAA8AACYAAC6AAAGAACyCjGHCjFXCg4DCfrTAABUCghRCfubAAC8CgKJCfxLAAGMCgJhCgABCf1ZAACICf3dAABaCf7jCf6rAACOAABICf_lCf-rAADCAABIAAA8CgCdAABaCgIjCgHZCgGrAABqAABIAAGcAABAAAAUCgghCgXBCgOZAACICgWlCgRdAABaCgTjAAFaCgVrAADCAABIAACGCgflCgadAABaCgeZCgdjAAFKAABAAAF2AACGAAAUCgjdAAGCCgxlCgwbCgvhCgsBCgpZAACICgrrAABkAABICgurAABkAABIAAAUAAAsCg3JCg2LCg1bAAGOAAAsAADiAACGCjEhCiBBCg8ZAACIChabCg_RAAC8ChLTChCdAAD6ChKrChFlAABkChJJChILAADaAAAGAACGAABIChPlChOrAABkAABIChZJChYLChTdAAB8ChXjChWrAACOAABIAABgAAAGAAAYChydChdTAAD6ChxLChqJChhRAADeChllChkrAACeAABIChpjChorAACOAABIAAA8ChwlChvRChurAADCAABIAAAYAACGAAAGCiAJCh_rCh8lCh3RAADCCh7LCh6TAADuAAAsAAAGCh-jAACOAAA8AABIAACyCihbCiERAAC8CiQTCiHdAAD6CiPLCiKJAADaCiOlCiNrAABkAABIAACGAAAGCiUlCiTrAABkAABICigJCifLCiejCibZCianAAHmAAF6CiddAAB8AABmAAA4AAAGAAAYCi5dCikTAAD6CiyJCixLCioRAADeCiwjCivZCislAADwCiunAAGKAAF6AAAyAABAAAAGCi4lCi3RCi2rAADCAABIAAAYAACGCjDJCjCjCjBLCjAZCi_rAABqAABIAABmAAAGAABAAACyAAAUAAAOAACYCmdHCmcXClbhCjMFAAAeCkaBCjPZAACICjzDCjSdAABaCjejCjblCjWbAAEiCjYRAAFaCjaTAABWAAAsCjdrAACOAABECjgTAABWCjslCjlbCjkrAABkAABECjrLCjqJCjpRAAGsAAAsAAEIAAAiCjyJCjxRCjwbAAFCAAA8AABgAAEMCkZrCkKlCj3bAABkCj_dCj-LCj7JAACeCj9TAAECAAB4AAAGCkJRCkCjAACOCkITCkHJCkGLAAAWAAAGAACyAAB4AADKCkMjAACOCkQdCkPTAAECAAB4CkYJCkXRCkWTCkVbAAFCAAA8AAB4AAGmAAHGAABECk0DCkddAABaCkrbCkqrCkhlAABkCkjRAAFCCkpJCkmLAAFwCkoTAABWAAAiAACaAABECktTAABWCkzJCkyRCkxLAAGsAAAiAAAsAAEIClaTCk3dAAECClHbCk8lCk7rAABkAABEClCjClBrClAZAABqAABmAABEClGJClFRAAFCAAGkAAF4ClZJClSjClRZClQRClNpAABoClPrAABqAABEAADKAABmClYlClXLClWRAAAWAADKAAAGAAC6AACyAAB4CldFAAAeCmXLCmCJCl9dClibAAB8Cl8pClllAACEClzZClojAABoClqBAACIClyRCltDAAGCClxrClwTAAAWAAB4AABCAAE4Cl7RCl2DAAGCCl6jCl5BAACQAAHcAAA8AAE4AAAUCmBDCmATAABWAAD6AADMCmWbCmHlCmGpAABiAAAUCmVrCmQjCmPpCmMZAABoCmOBAACOAAHcAAAUCmUZCmTBAACIAAF4AAFOAABEAAC2CmbDCmadAAGCAAD4AAAGAAAICqNFCo4TCoJpCnkdCmjDAAAwCnBJCnALCmnlAACECm1jCmqZAABoCmsRAAAWCm0rCmvBAABACmzhCmyXAAECAAAIAAEgAABECm3RAAAWCm_BCm6bAAB8Cm-hCm9XAAECAAAIAAE4AAFUAAAaCnRjCnEZAABoCnMbCnHlAABiCnLrCnKRAAAsAACaAABECnQhCnPXAAECAAAIAAC2CnZlCnUbAABiCnYhCnXXAAECAAAIAAC2CnjBCnehCndXAAECAAAICnibCnhRAAAsAACaAAC2AAEKCnoDCnnXAAB6AAAICoCbCnrlAABiCnzjCnyLCnvZAABoCnxBAABAAABmAAAaCn9JCn8LCn3RAAAWCn7BCn6ZAAA6AAFSAAFUAAAaCoBBCoAZAAA6AAEWAAEKCoIJCoHRCoGLAAAWAAAaAAFYAAC4Co3XCo2hCo1rCoilCoPbAABkCoRdAAECCoTDAAHiCohRCoaZCoXjAABqCoZBAAA6AACSCogBCofJCoeLAAAWAAAaAAC4AABmAAFYCo0JCozRCombAAFCCoodAAECCouBCorZAAA6CotjAABGAAA8CoyjCoxZAABqAAEuAACSAAC-AACGAABEAAAUAAAICqMDCqLLCpoJCo9dAAAwCpRBCpGjCpBbAAD-CpDpAABACpFlAAEeAAHUCpIZAAA6CpQpCpLbAAD-CpPRCpOXAADWAAAIAAAsAAEkCpnZCpcpCpVbAAD-CpXjAABoCpbRCpaXAADWAAAIAAAsCpmjCpfbAAD-CplhCpklCpjrAABqAABEAAHUAAAUAACSAAEOCp-pCprdAAAwCp9bCpulAABiCp2jCp1rCpyZAABoCp0BAABAAAEOAABECp8ZCp7rCp6BAAA6AAEKAABEAAEMAAEICqKlCqBdAAAwCqJXCqIhCqHbCqGrAABkAABEAAEIAAAUAAAIAACGAAAiAAEUAACYCwKLCunJCumXCulhCsYHCq5DCq0VCqXTAABUCqZRAAGMCqbFAAAACqdbAAFwCqnlCqkjCqhBAAEeCqjdAABaAAAsCqmdAABaAAAsCqvjCqsBCqrpAACQAABiCqudAABaAAAsCqzZCqyBAAEgAACWAAA8Cq2bAAFwCq4RAAGsAAC8CrpVCq8FAAAACrodCq_TAAD6CrVjCrMlCrDZAADwCrLBCrGRAADeCrIpAACQCrKrAACOAABIAAA6CrObAAB8CrUpCrRBAACQCrTZAAHwAAA6AABiCrXbAAB8CrjlCrapAAHACrirCrhBCreRAADCCrgZAAEgAABoAABAAABICrnBCrmZAAEgAAA8AACWAAAwCsHdCrsbAAB8CsCpCr1jCrwBAACQCryZAAHwCr0FAAASAAA6Cr3FAAASCr9BCr8rCr7TAAECAAB4AABECsBrCsARAADeAAC8AABCCsGrCsFRAADeAAC8AABECsXrCsWFCsLpAAASCsPbCsOTAAHkAAGECsVlCsUTCsTRAAAWAAC8AAGEAABiAAAwAABECukrCs_bCscdAAB8CswZCsfRAAFCCshlAAFkCsjTAAHkCsvVCsuFCsnBAAHcCsrjCsqnAAHmAAF6CstDAAHoAAA4AACYAAGECsyTAAHkCs-VCs1RAAE4Cs9BCs8FCs5jAABCCs7lAAFkAABgAACYAACMAAGECtvdCtCTAAECCtERAADeCtWlCtVDCtOBCtJjAAEeCtNFCtMVAADMAAC8AACYCtUZCtRjAADwCtTpAAHAAACSAACMAAGWCtgBCtfVCteFCtbjAABCCtdZAAHcAAA8AACYAAC8CtuZCtnjCtmVCtlnAAGKAAF6AAC8CttVCtsDCtrFAADMAACWAAA4AAC8AACMCt7lCt2VCtzRAADCCt1TAADuAAAsCt6TCt5RAAAWAAC8AAGECubZCuMRCuLpCuKFCuBDAADWCuDjAAHwCuJBCuGTAAAWCuIVAAHcAAEUAAC6AACYAABiCuaVCuZTCuYFCuXpCuSBAAHcCuUDAAB4CuWjAAHwAAC6AABiAACYAAAsAAC8CujBCuijCuhFCugpAABAAABiAACYAAA8AACMAAGyAAAMAAAKCwJbCwIXCvPHCvOhCvJVCuuFAAAACu0TCuxDAABUCuzdAAD6AAAwCu2RAAE4CvIrCu_BCu6jAACOCu-dCu9DAABaAAAYAAF-CvHdCvClAAFkCvGjCvFDAABaAAAYAAF4AAF-AAGyCvNrCvMRAAFCAACaAABEAAAMCwHhCwGrCvTRAAFCCvxTCvwVCvXdAAD6CvvFCvkBCvbjAABCCvdZAAHcCvjpCvgDAAB4CvilAAFkAAEWAABoCvuZCvrjCvolAAA8CvqpAAHwAACGCvtlAAFkAAEKAACMAACYAACaCwFVCwEFCv1lAAFkCv9BCv4jAABCCv8dCv7DAADMAABsAAF-CwDjCwCdCwBDAADMAABsAAF-AAEKAACYAACaAAGyAAAMAAAKAACCCyGXCyFhCxIHCxBVCwQFAAAACxAdCwTTAAD6CwzRCwWbAAE4CwklCwdBCwajAAFaCwcDAABaAAAGCwjZCwgjAAFKCwirAADCAABGAAA6CwyrCwrBCwojAACOCwqZAAEgAAA8CwxJCwwjCwvDAABaAAAGAACWAACCAABkCw3lCw2DAABaAAAGCw_rCw8BCw7DAABaAAAGCw-DAABaAAAGAADgAABuCxHrCxGdCxFTAAECAAAiAABuAABECyEdCxLTAAECCyDVCxuRCxPbAAE4CxtFCxelCxXBCxUjAAGkCxWrAADCAAGyCxdZCxajAAFKCxcrAADCAACOAACMCxsrCxlBCxijAABCCxkZAAHcAAA8CxrZCxqJCxpDAADMAAAaAACCAACMAABkAACYCyCDCx1lCx0bCxzrAAFkAAGyAAD0CyBrCx6BCx5FAADMAACYCyAjCx_ZCx-pAAHwAADiAACMAAEAAADgAAAaAAAiAABuAAAMAAAK"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0265
