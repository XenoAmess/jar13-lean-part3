module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1536, 1920, 1984, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [130], [132], [72], [258], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064966, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065043, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨408, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1065808, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨102, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨771, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨50688, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066496, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50435, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1066243, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50480, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1066288, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨12312, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨680, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50344, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12931, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨1285, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨13014, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨21120, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨36936, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24662, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨667, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24579, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨38168, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38187, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨49864, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065672, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25240, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨57424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38016, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨1379, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨20520, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1542, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨49821, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49205, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13640, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨20912, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨12365, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨1224, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨13445, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨13899, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨50000, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49925, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13614, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨1198, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨57349, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53277, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20507, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21272, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨13539, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨58624, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13029, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨869, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨12331, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨13096, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨461, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨13134, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨718, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨50331, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨53712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13869, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨12976, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨1589, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨13520, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨1619, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨49611, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49581, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53637, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20867, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨13494, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨854, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨1334, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨37600, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37510, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25952, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨25862, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨37557, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36910, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36893, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24677, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨38440, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25038, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [72]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25000, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨20558, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨38427, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37587, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21835, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21728, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨41014, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41630, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40965, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21638, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨21715, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41824, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41734, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41059, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41675, ⟨[(2,6), (3,6), (1,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20965, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42544, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37328, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37253, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42499, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41416, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22088, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨26192, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨557062, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41390, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37302, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26117, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨558339, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37347, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22045, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨20950, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨21790, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨25758, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨1066152, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25773, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨37662, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065013, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21685, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨558248, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42155, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42136, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21325, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨37677, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25293, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ae8dALJfAEANAAFLAAAGAB1JAAIbAABOAA2RAALTAABsAAfDAAOBAAAKAAQFAAAAAAYPAATZAACSAAVHAAAQAAXVAAAoAACUAAeHAAbVAAAoAAdZAAA6AABoAAAsAArPAAiZAACSAAkHAAAQAAqBAAnFAAAOAApVAAAoAABaAACEAA1HAAuZAAA6AA0BAAxFAAAOAAzVAAAoAABaAAAyAAAsABKDAA5FAAAAAA7BAAAKABJVAA-TAAAaABEHABBPAABmABDZAAA6AAAkABIPABHZAABQAACGAAAsAAA0ABgTABRHABOPAABIABQZAAA6AAAkABTVAAAaABbBABWFAAAOABaPABZZAAA4AABwAAByABfPABeZAAA4AACEAABSAB0BABrHABkFAAAOABqVABnPAABmABpZAAA6AAAkAABaABtFAAAOABzPAByVABxZAABQAACGAABaAAAsAAAYAC9TAB4VAAAaACOFAB7DAAAAACNBAB-bAAB0ACGHACBPAABIACDRAABuACFZAAA6AAAkACIRAABuACMPACLZAAA4AAAqAAAQAAAEACgPACRHAABIACXRACUZAAA4ACWbAAAuAAAqACfDACeBACbZAAA4ACdbAABAAAAqAAA0AACqACyRACrBACkDAAAYACqHACnZAAA6ACpbAAAuAACmAAByACxHACuZAAA6ACwbAAAuAABoAACQAC8HAC7BAC6DAC3ZAAA6AC5bAABAAAAkAACqAAA0AAAQADjDADAFAAAAADiRADRVADEbAAB-ADGBAAAeADMHADJPAABmADLZAAA6AACWADQPADPZAABQAAAqAAAsADhBADaPADVHAACeADXZAACkADZbAABAAAAqADgHADdZAAA6ADfbAABAAACWAAAsAACYAAAUAD_RAD-BADrbADoFAAB0ADqVAAB-AABaAD5PADyFADvZAACiADxHAACIAAAqAD4VAD1HAABmAD3ZAABQAAAqAABaAD9HAD8ZAAA6AACWAAAsAAAEAAAUAHEVAFLFAEEDAAAAAEqBAEHbAAB0AEJTAAAaAEbJAEMLAABeAEUHAEPZAAB2AERPAACQAETRAAA0AAAkAEaPAEXRAAA0AEZZAABQAACGAAAsAEdRAAA0AEpLAEkHAEhPAAAwAEjZAABWAAAkAEoPAEnZAABQAAAqAAAQAAAUAEsTAAAaAFKRAEvbAAB-AE9LAEyJAAAiAE4HAE1PAAAwAE3ZAABWAAAyAE8PAE7ZAABQAAAqAAA-AFJJAFEHAFBPAAAQAFDZAABCAAAyAFIPAFHZAABQAACEAAAsAAAEAAAYAF9RAFObAAB-AFoLAFRJAAAiAFdHAFUPAAAwAFcBAFXDAAAeAFZTAAAaAFbZAABWAAA2AAAOAFnBAFgDAAAeAFiTAAAaAFmPAFlZAABQAAAqAACMAAAOAF8DAFrBAAAeAFtTAAAaAF1ZAF0JAFxHAABCAFzPAABQAAAsAAAOAF7HAF6JAF5PAAAQAACAAAAOAABkAAAWAF_TAAAaAGvLAGSHAGDPAAAwAGJJAGGZAABWAGIbAABGAAAkAGRDAGQBAGNZAABWAGPbAABAAAAkAAAOAACoAGkJAGdBAGWDAAAEAGcPAGZZAABQAGbbAABGAACKAACMAGjPAGgZAABQAGibAABGAABkAACIAGuPAGtBAGsDAGpZAABQAGrbAABAAAAqAACoAAAOAAAQAHDBAHCDAHBJAG6HAG1PAACOAG3ZAAB4AG5bAABAAAAkAHAPAG9ZAABQAG_bAABAAACGAAAsAAAUAAAWAACCAJIFAHHDAAAAAH3BAHKbAAB0AHiJAHNLAABeAHXHAHQZAAB2AHWTAHTPAABcAHVRAABuAAAkAABYAHhPAHcRAHbTAABuAABYAHgTAHfZAAA4AABgAABYAABmAH2RAHtPAHmZAACiAHsHAHpLAACgAHrTAABuAABYAAAqAH1HAHwTAABuAH0LAHzZAABWAACaAABYAABmAAAoAIzLAIgTAINHAIEJAH9PAAAsAH_RAAAUAIBZAABWAIDbAABGAAAkAIGPAAAsAIMRAIJZAABWAILbAAAuAACaAAAoAIXJAIWPAIRRAAAUAITZAAA4AIVbAABGAABgAABmAIfPAIeRAIbZAAA4AIdbAAAuAAAqAAAoAABmAIyJAIjbAABGAIrZAImHAABWAIqPAIpRAABiAAAYAABmAIxHAIwPAIvRAAAQAAAYAAAyAABqAACcAJHTAJGRAI3bAAAuAI_ZAI-JAI7HAAB6AI9PAAA4AABmAAAEAJFHAJEJAJDPAAAQAAB8AAAEAACEAABUAABYAKaLAJ5JAJiHAJNZAABWAJPbAABGAJZPAJSRAAAQAJYBAJVDAAAEAJXTAAAsAABaAAA0AJhBAJcDAAAEAJgRAJfTAAAUAABaAAAkAABoAJkbAABGAJ4PAJvRAJoTAAAUAJuDAJrBAAAEAJtZAABiAABkAABaAJ3BAJyDAAAEAJ2TAJ1ZAAA4AABgAABaAAA0AABmAKZRAKYBAKNPAKEDAJ_ZAACkAKBHAABSAKDbAABAAAAqAKMTAKHHAAAsAKJZAAA4AKLbAAAuAAAqAABaAKXHAKQZAABWAKWbAKTDAABAAKVTAAAuAABaAACaAABmAAAOAAAoALITALHDAKyBAKfRAAAYAKpPAKoJAKjHAAA-AKlZAAA4AKnbAABAAABgAAAoAKxHAKwJAKtZAAB4AKvbAABAAAAkAAAoAABmALGRAK9PAK8JAK3HAAAQAK5ZAAA4AK7bAAAuAABkAAAOALFHALEJALBZAAB6ALDbAAAuAABoAAAOAABmAAA0AAAWAABYAVXbAO-LALNJAABGANHNAL4VALRRAACwALTTAABYALlDALWFAAAWALeHALZPAABmALbBAABAALdZAABWAADqALgBAABAALkPALjZAADKAAC4AAAQALvHALoPAABmALuBALrFAAC6ALtZAABWAACuAAAYAL3BALyFAAC6AL2PAL1ZAADKAAEOAAAQAAAYAMcFAL7BAAC6AL9DAAAWAMNRAMGPAMBHAADAAMDTAAAuAMFZAAAkAADEAMITAAAuAMMHAMLZAABWAABQAAA-AMVHAMUTAMRPAAAsAMTZAABWAABQAAAYAMbPAMaTAMZZAAA4AABCAAAYAAAQAMyZAMfHAABWAMpPAMiRAAAkAMoBAMlDAABAAMnTAAA4AABaAAA0AMxBAMsDAABAAMwRAMvTAAAuAABaAAAQAACQANGPAM9HAM2TAAAsAM8DAM5BAABAAM7RAADAAAA0AABaANFBANADAABAANERANDTAAAuAABaAABCAAC4AABQAODRANgHANLPAADAANNTAAAuANXDANQBAABAANWFANTVAACyANVZAABWAABQAAAOANZZAABWANfFANeBANdVAAA0AABQAADGAACuANyBANjDAABAANlTAAAuANtFANoVAAA0ANsPANrZAAAkAAA6AABmANxPANwZAAAkAAA6AACMAOCFAN1TAAAuAN9DAN4VAACyAN8PAN7ZAAAkAAA6AABmAOBPAOAZAAAkAAA6AAA-AAAOAO9VAOYTAOLPAOIHAAAsAOKZAAA4AAA6AORFAOQHAOPZAABWAADmAAAQAOXBAOWHAOVZAABWAADmAAAQAAAOAOsDAOjHAOcBAABAAOiFAOfPAAByAOhZAABWAADmAAAOAOlBAABAAOrFAOqPAOpZAADSAAA6AAAQAAAOAO8FAO1HAO0BAOxPAAEMAOzZAABWAADmAAAYAO7PAO6BAO5ZAABoAAA6AAAYAAAQAACoAAAoAR8TAQNDAPCBAABAAPsFAPFVAABaAPZNAPQPAPJHAACMAPLJAAA8APNRAAAuAPPZAAA4AABCAPSJAAA8APWHAPVZAADCAABQAPYRAAAuAAAQAPjPAPcRAAAuAPiJAPfHAABMAPhZAAA4AAA6AAAoAPrHAPmRAAAuAPqJAPpZAAAqAABQAAAoAABmAPuRAAAuAQMVAP_NAP4PAPzHAABmAP1JAADyAP3ZAAA4AAC4AP6JAADyAP-HAP9ZAADwAADqAAAQAQLJAQGHAQDPAABMAQFZAAAqAADqAQKPAQJZAAA4AAA6AACIAAAOAAA0AQPRAAAuAQ5VAQmNAQTJAADyAQdHAQWPAABmAQcBAQZFAAD6AQbZAADwAAD4AAAEAQlBAQgFAAD6AQkPAQjZAAA4AAC2AAAQAAAEAQ4FAQpBAAD6AQxPAQwJAQtHAABMAQvZAAA4AAA6AAAEAQ3HAQ2JAQ1ZAAAqAAEAAAAEAABSAAAWARZPARSNARLBAREFAQ_HAAEeARBJAAAOARDZAAA4AABCARIHARHJAABMAACqARKZAAA4AAC2ARRJAROHAABMARQZAAA4AABEAAAEARYJARVHAABMARXZAAA4AAA6AAAoARzHARqBARlFARgNARfZAABkAABQARkJARjZAAAqAABQAAAoARpJARoZAAAqAABQAACqARyFARxNARwJARvZAAAqAABQAAAEAABUAAA0AR7BAR6FAR5NAR4JAAAOAAAQAABmAAByAABSATqDATDNASQFASBJAAA8ASPRASEVAACyASKHASHPAAC-ASJZAADCAABQASOPASNZAAAkAAC8AAAsAAAUASSBAABAASyVASjHAScJASXPAABmASZRAAAoASbZAAAqAADqASePAABmASiRAShZAABgAAC0AAAUASrJASqPASnRAAAoASpZAACaAAEcAAAsASxPASwRASvZAAAkAAC4AAAUAAAsATCJAS7HAS6RAS3PAAAQAS5ZAAAqAABQAAA0ATBPATARAS_ZAAAkAAC8AAA0AAAsAACYATpVATYRATHFAACyATJBAABAATRZATQJATNHAAAqATPPAAAkAAAsAAAOATXHATWJATVPAAAQAACsAAAOAAA6AToJATbBAABAATnFATiHATfPAAEIAThZAAAqAACsATmPATlZAADSAAA6AAAsAACCAAAUAABYAU8FAUXNAUEBAT5HATwJAAAOAT4RATzPAACIAT1VAAA0AT3ZAABkAABQAAAUAUDPAT8JAAAOAUCRAT_VAAA0AUBZAAAkAAC8AAAUAAAsAUWRAUVJAUOHAUJPAAAQAULVAAAoAUNZAAAqAABQAUUPAURVAAAoAUTZAAAkAAC8AAAsAAAEAAAYAU7VAUsRAUjPAUcBAAA0AUiJAUfHAAAQAUhZAAAkAAA6AAAEAUlBAAA0AUrHAUqJAUpZAAAqAACsAAAEAAAsAU6JAU5BAU0HAUxPAACQAUzZAAAqAACsAU4PAU3ZAABoAAA6AAAsAAAYAAAUAABYAVWNAVVVAVMHAVFJAVCPAABmAVEZAAAqAACuAVLRAVIPAABmAVKZAABgAACuAAAUAVUPAVTZAVQJAACaAVSRAAAkAAAUAAC2AAAsAABaAAAWAbrNAZCVAXTFAWADAVdLAAAWAVfTAABaAVxJAViBAAAOAVqHAVlPAABmAVnRAAAoAVpZAADCAAAkAVwPAVtRAAAoAVvZAADSAACGAAAsAV_RAV6HAV1BAAA0AV3PAABmAV5ZAADCAACWAV-PAV9ZAADSAAAqAAAsAAAUAWoLAWDTAABYAWVBAWGJAAAOAWOHAWJPAABmAWLRAAA0AWNZAABWAAAkAWQRAAA0AWUPAWTZAADKAAAqAAAQAWfPAWYHAABmAWeRAWbJAAAoAWdZAADKAAAqAAAYAWnRAWiJAAAoAWmHAWlZAABWAAAyAAA-AAAYAW6BAWrJAAAOAWtRAAA0AW5TAW0HAWxPAABmAWzZAADwAAAkAW4PAW3ZAAA4AAAqAAAQAAAUAXOTAXFHAW-PAABmAXEJAXBRAAAoAXDZAADwAAAkAAAEAXNJAXIRAAAoAXMPAXLZAAA4AACEAABSAAAEAXSJAXRRAAAoAAAYAAAEAX7LAXWTAABYAXoDAXnBAXaRAABUAXcJAAAEAXiHAXfPAABmAXhZAABWAAAkAXmPAXlZAADKAAAqAAAQAADQAXyPAXxRAXsHAABmAXuJAAAoAXwZAADKAAAqAADaAX6RAX1JAAAoAX5HAX4ZAABWAACuAADOAADaAYpDAYoBAYNTAYAJAACcAYCRAAAYAYIHAYFPAABmAYHZAADwAAAkAYMPAYLZAAA4AAAqAAAQAYbJAYQRAAAoAYWHAYTPAABmAYVZAAB4AAAkAYaPAYZZAADUAACGAAAsAYnRAYiHAYfPAABmAYhZAADIAACWAYmPAYlZAACkAAAqAAAsAAAUAADQAY9TAY0HAYzJAYuPAABmAYwRAAAoAYyZAADwAAAkAADMAY8JAY3RAAAoAY7PAY6ZAAA4AAC2AAD2AADMAZBJAZARAAAoAADaAADMAaWFAaVRAZoJAZXDAZIBAAAOAZKTAACoAZMLAAAWAZSHAZPPAAAQAZRZAADCAABQAZWPAZVZAAEEAAC8AAAsAZZBAAAOAZnTAZcLAAAUAZiHAZfPAAAQAZhZAAB6AABQAZmPAZlZAAA4AACEAAEWAADsAaALAZ1HAZsDAAAWAZyPAZvTAAAsAZxBAACIAADsAZ0ZAABWAABQAZ3DAAAWAZ_PAZ-ZAZ7BAADgAZ9TAAA4AADsAAAqAAEYAaUTAaPHAaIDAaFPAACMAaHZAADCAABQAaOBAaLPAACIAaNZAAEaAABQAAAEAaTPAaSZAAA4AAAqAAEYAADiAAD-AbqBAa_DAaqJAapRAacLAAAEAaeTAAAYAakHAahPAAAQAajZAAB4AABQAaoPAanZAACkAAC8AAAsAAD-Aa-RAa1PAauTAAAYAa0LAaxHAABSAazZAACkAAAqAADiAa9HAa6LAa5ZAABWAABQAa8TAAAYAADiAAEYAAD-AbVLAbUTAbLPAbEHAAAsAbKRAbHJAAAUAbJZAAA4AAAqAAD-AbTRAbOJAAAUAbSHAbRZAABWAABQAAEYAAD-AABaAbpTAbgPAbfJAbeRAbbHAAAQAbdZAAA4AAC2AAD-AADMAboHAbnJAbmRAblZAAB6AABQAAD-AADMAAByAABaAADQAe7JAdULAcjRAcEHAbxPAAAQAbzZAABWAcDVAb8FAb3BAAA0Ab5DAACqAb7TAAAUAAAyAb-TAAAUAcCDAcBBAAAEAADQAACuAABQAcWBAcHDAAAEAcRVAcKFAAA0AcMTAAAUAcQPAcPZAABiAAA6AACMAcVPAcUZAABiAAA6AABmAciZAcZPAABiAcbTAAAUAchDAcgFAcfVAACqAABmAADQAADeAAA6AdTVAc8FAc3PAcuHAcpBAACQAcrDAAByActTAAAsAAAYAc2ZAcxBAAESAczDAADSAc1TAAA4AAAYAAA6Ac7HAc6ZAABWAAAkAADuAdIHAdHBAdADAAAEAdGTAdDPAAAsAdFZAABWAAAkAADaAADQAdSBAdLDAAAEAdRTAdQPAdPZAAA4AAA6AADuAADaAADQAAD-AeWDAd3TAdoVAdZFAABaAdnBAdcRAAAYAdiHAdfPAAA-AdhZAAB4AAAkAdmPAdlZAAA4AAA6AADuAADQAd2RAdxHAdsBAAAYAduPAAAQAdwZAAB6AABQAd1PAd0ZAAA4AAA6AABmAAD-AeVRAeUVAeHBAeCHAd9FAAA0Ad_PAAAQAeBZAAB4AACsAeGPAeFZAACkAAA6AAAsAeTFAeOHAeLPAAAQAeNZAAEGAACsAeSPAeRZAADSAAA6AAAsAADQAABYAADYAe6BAe5FAeoVAebRAAA0AenTAeiHAefPAACQAehZAAECAAAkAemPAelZAAA4AAA6AADuAADYAeyHAexRAesPAAAQAewTAevZAAB6AABQAABYAAD-Ae4PAe3TAe2ZAAA4AAA6AABYAABmAAAWAADcAADWAywfAojbAiQNAfBJAADWAgpLAfoDAfFBAADcAfHFAAAWAfZVAfQHAfLPAABmAfNTAABYAfPZAAA6AAA4AfSRAAD-AfYPAfVTAABYAfXZAABQAAB6AAAQAfnRAfcTAADYAfiHAffPAADuAfhZAAA6AAA4AfmPAflZAAAkAAECAACQAAA0AgITAfrRAADYAftVAABYAf7BAfwFAADQAf2HAfzPAAAsAf1ZAAA6AADSAf6PAf5ZAACsAAEGAAAQAgBHAf-PAAAsAgAZAAA6AACkAgHFAgGPAgFZAACsAAB4AAAQAAA0AgYVAgLRAAD-AgRHAgOPAABmAgQZAAA6AAA4AgXBAgWPAgVZAABQAAB6AAAQAAAYAgoFAgbBAADQAgnRAgiHAgfPAADuAghZAAA6AAA4AgmPAglZAAAkAAB4AAA-AAAYAABaAhbRAgsVAAD-AhEFAg5HAgwBAADQAg4DAgzTAADaAg1PAADuAg3ZAAA6AAA4AAAEAg7BAADQAhDDAg-TAADaAhCPAhBZAAAkAABWAAAsAAAEAhKPAhHHAADuAhJZAAAkAABWAhUHAhNZAAA6AhTBAhSDAhRTAAAYAAA4AADSAAESAhaBAhZDAhYTAAAYAAAsAAByAACQAh7HAhqBAhfZAAA6AhpPAhoTAhjDAADeAhlFAADQAhnVAABmAACqAAAUAABiAh6DAhxVAhuPAABmAhwZAAA6AABiAh5FAh4TAh1PAACMAh3ZAAA6AABiAAAUAAA0AAAEAiPPAiOZAh_VAABQAiHFAiGTAiDDAACuAiFBAADQAAAEAAAUAiNBAiMDAiLTAAAyAAAUAACqAAA0AABWAAAQAk6VAjnFAiUBAADQAjADAirLAiYTAABaAiiPAibHAAByAidJAADMAifRAAD-AihZAABQAAB6AikJAADMAimRAAD-AiqHAipZAAC2AAA4AAAQAitTAABaAi3PAiwRAAD-Ai2JAizHAAEYAi1ZAABQAABWAAAUAi_HAi6RAAD-Ai-JAi9ZAAAqAAA4AAAUAAAsAjWJAjDRAAD-AjNPAjGHAAEYAjKLAjJTAADiAAAYAjMZAABQAABWAjVTAjQLAADiAjUHAjTZAAAqAACkAABSAAAYAjYRAAD-AjmLAjlTAjgHAjdPAAAsAjfZAAC8AACkAjkPAjjZAABQAAB4AAAQAAAYAAAEAjpRAAD-AkXJAkALAjtTAADiAjzHAjwPAAEYAjyZAAAqAAA4Aj7DAj2BAAAEAj6PAj5ZAABQAAEaAACIAj_PAj-ZAABQAADCAACMAkMHAkLDAkEPAAEYAkGZAAAqAkKBAkJTAADsAAA4AADgAAAWAkWDAkRPAkQZAABQAABWAkVTAkUBAADsAACIAAAsAAAWAkpDAkoBAkbTAADsAknLAkiHAkfPAAEWAkhZAACEAAA4AkmPAklZAABQAAB6AAAQAAAUAAAOAk5BAk4TAk3LAkyHAkvPAAAsAkxZAAC8AAEEAk2PAk1ZAABQAADCAAAQAAAWAACoAAAOAmqFAmDLAlWDAlDTAlAJAADMAlCRAADaAAAoAlNHAlGJAADMAlMRAlJPAAD2AlLZAAC2AAA4AAAoAlPJAADMAlVPAlURAlTZAAAkAADwAAAoAABmAlYBAADQAl0TAlnJAlcRAAAUAliHAlfPAAAsAlhZAAAqAACkAlmPAllZAACWAADIAABmAlzRAluHAlrPAAAsAltZAACGAADUAlyPAlxZAAAkAAB4AABmAAAoAmCJAmBRAl8HAl5PAAAQAl7ZAAAqAAA4AmAPAl_ZAAAkAADwAABmAAAYAACcAmpTAmYDAmPPAmIRAADaAmOJAmLHAADOAmNZAACuAABWAAAoAmRRAADaAmXHAmWJAmVZAAAqAADKAAAoAABmAmaBAADQAmoRAmnJAmiHAmfPAAAQAmhZAAAqAADKAmmPAmlZAAAkAABWAABmAAAEAABUAABYAn-DAnXLAnGBAmzTAmwJAAAEAmyRAAAYAAAoAm9HAm2JAAAEAm8RAm5PAABSAm7ZAACEAAA4AAAoAnFPAnAJAAAEAnERAnDZAAAkAADwAAAoAABmAnWJAnVRAnKTAAAUAnQHAnNPAAAQAnPZAAAqAAA4AnUPAnTZAAAkAADwAABmAAA0AAAOAn9TAnsBAnjPAncRAAAYAniJAnfHAAA-AnhZAAAyAABWAAAoAnrHAnmRAAAYAnqJAnpZAAAqAADKAAAoAABmAn8JAn1HAn0RAnxPAAAQAnzZAAAqAADKAAA0An7PAn6RAn5ZAAAkAABWAAA0AABmAAAOAABYAoiLAohTAoQJAoDRAAAUAoJHAoGPAAAsAoIZAAAqAADSAoPBAoOPAoNZAACWAADCAABmAAA0AogBAoZHAoUPAAAsAoYRAoXZAACGAADSAAAoAofPAoeRAodZAAAkAADCAAAoAABmAAAOAABaAAAWAu9LAsATAqTDApCFAopNAAAWAorVAABaAo1HAouPAAAsAowZAAC2Ao0JAozRAAAUAAAkAACaAo9JAo4RAAAUAo8PAo7ZAACuAABgAABmApBPApAZAACuAAAqAABmApoNApFVAABYApVRApIJAAAUApKBAAAYApQHApNPAAAsApPZAAA6AABoApUPApTZAACsAAAqAACQApfPApeBApZHAAAsApbJAAAEApdZAACsAAAqAAA0ApnBApiJAAAEApmHAplZAAA6AAAkAAAQAAA0Ap8BAprRAAAYAptJAAAEAp1HApwPAAAsAp0VApzZAAC8AAAkAAAoAp7PAp6VAp5ZAABQAAAqAAAoAAAQAqIHAp_PAAAsAqHJAqCRAAAUAqGVAqFZAAC8AAAkAAA0AAAOAqSJAqLRAAAUAqRPAqQVAqPZAABQAABkAAA0AACIAAAOAq7NAqWVAABYAqoRAqZJAAAUAqnBAqcFAACCAqiHAqfPAAAsAqhZAAA6AADSAqmPAqlZAACsAAAqAAEIAABAAq6FAq5BAqyZAqtHAAA6AqvJAAAOAqxPAACsAAAQAq0JAAAOAq4HAq3PAAAsAAAkAAAqAABAAACyArvFAruBArPVArAJAACYArIHArDPAAAsArFRAAA0ArHZAAC8AAAkArKRAAA0ArOPArNZAABQAAAqAAAQArfHArYJArTPAAAsArVRAAAUArXZAAC4AAAkAraPAAAsAreRArdZAAEcAACaAAAoArnJArmPArjRAAAUArlZAAC0AABgAABmArtPArsRArrZAADqAAAqAAAoAABmAABAAr_JAryRAAAUAr-VAr5HAr2PAAAsAr4ZAAC8AAAkAr9PAr8ZAABQAADCAAC-AACyAAA8AtwDAtvRAtGVAsnPAsOHAsHBAABSAsJFAAByAsLNAABmAsNJAAAQAAAOAsYBAsRFAAA0AsTNAABUAsVJAAAEAsXZAABQAAAqAseFAsbJAACqAsdZAABQAAAqAskNAshJAAAoAsjZAABQAAAqAsmZAABQAABkAsvNAsqJAAAoAsuHAstZAAA6AAA4AABMAs3BAsyJAAAEAs2HAs1ZAABEAAA4AABMAs_FAs8HAs7ZAAC2AAA4As-JAACqAABMAtFHAtEJAtDZAABCAAA4AAAOAAEeAtaNAtJFAAAWAtZBAtSPAtNHAABSAtPJAAAEAtRZAAEAAAAqAtUJAAAEAtYHAtXZAAA6AAA4AABMAAD6AtuJAtlHAteBAAAEAtkFAthPAAAQAtjZAAC2AAA4AAD6AttPAtoBAAAEAtsFAtrZAAD4AADwAAD6AABmAADyAAAuAu8BAuTFAuSRAt1VAAA0AuDNAt4JAAAOAt-HAt7PAACIAt9ZAAA6AAA4AuCPAuBZAADqAAAqAABMAuLPAuKJAuHHAAAQAuJZAADqAADwAADyAuRHAuQJAuPZAAC4AAA4AADyAABmAAAuAu7VAuoNAufPAuYHAABmAueRAubJAAAoAudZAABQAAAqAAAuAunRAuiJAAAoAumHAulZAAA6AAA4AABMAAAuAuyPAuxJAuuHAutRAAAQAAAuAuwZAABQAADCAAA8Au6HAu5JAu4RAu3ZAABCAAA4AAAuAAA8AACMAABaAABAAyvJAw2NAv7RAvCVAAAoAvoTAvVDAvGFAACoAvOHAvJPAAAQAvLBAAAYAvNZAAA6AABoAvQBAAAYAvUPAvTZAADmAABWAAEMAvfHAveBAvZFAAAOAvbPAAAQAvdZAAA6AADSAABAAvnBAviFAAAOAvmPAvlZAADmAABWAAByAABAAv2PAvxFAvsBAAAOAvuHAAAQAvwZAADmAABWAvzHAAAQAv1ZAADmAABWAv6HAv5ZAAA6AAA4AAAsAwfHAwOBAv_FAAAOAwNTAwGDAwDPAAA-AwFZAAA6AAAkAwMVAwJPAABmAwLZAAA6AAAkAACyAAAuAweDAwdTAwWFAwTPAACMAwVZAAA6AAAkAwcVAwZPAABmAwbZAAA6AAAkAAA0AAAuAABAAw1PAw0TAwrDAwqZAwlFAACuAwnBAADGAwpVAABQAAA0AABWAwzBAwuFAAAOAwyVAwxZAABQAABWAACyAABAAAAuAADAAyGVAxjFAxOZAw7PAABQAxFHAw-BAAC4AxEDAxBRAABCAxDTAABaAAAuAABAAxNTAxIDAABaAxMBAxLRAAA0AADAAABAAAAsAxiHAxZPAxSBAACQAxYDAxVRAAAQAxXTAABaAAAuAABAAxhRAxcBAAA0AxgDAxfTAABaAAA4AABAAAAkAABWAyFBAyEDAx1RAxuHAxpPAAAQAxrTAAAYAxtZAABCAAA4AxwTAAAYAx0PAxzZAABQAABWAAAsAx9PAx8TAx5HAAA-Ax7ZAABQAABWAAAuAyDHAyCTAyBZAADEAAAkAAAuAADAAAAWAAC6AyuRAytTAycDAyTHAyMBAAAYAySFAyPPAAAQAyRZAAEOAADKAAC6AybPAyWBAAAYAyaFAyZZAACuAABWAAC6AABmAysFAylHAykBAyhPAAAQAyjZAAC4AADKAABAAyrPAyqBAypZAADqAABWAABAAABmAAAWAABYAACwAABGA56NA23VA00FAzjLAy2TAABYAy4DAAAWAzOBAy7RAAA0AzFPAy-HAABmAzAJAAAOAzEZAzDbAABoAAAuAAB6AzHJAAAOAzNHAzMZAzLbAABkAAAuAAA4AAAQAziRAzZPAzSHAABmAzUJAAAoAzYZAzXbAAAkAABAAAB4AzbJAAAoAzhHAzgZAzfbAABgAABAAAA4AAA-AAAYA0FJAzmRAAAoAzoBAAAOAz0PAzrHAABmAzzZAzubAACaAzyDAzxTAABaAAAuAABAAABWAz-DAz3TAABaAz9HAz8ZAz7bAAAqAAAuAAA4AAAsA0EZA0DHA0CbAAAqAABAAABSAACkA0dHA0cbA0JPAABmA0TRA0MBAAA0A0SDA0PTAABaA0RZAABgAAA4AAAEA0bTA0WDAABaA0aBA0ZZAABkAABiAAAEAAAUAABGA0zZA0ybA0pPA0iBAABoA0oDA0lRAAAkA0nTAABaAAAUAAAEA0xRA0sBAAA0A0wDA0vTAABaAAAsAAAEAAAQAABGAABWA22DA2HBA1MLA05TAABYA07RAABUA1LbA1EZA0_HAACEA1BJAAAEA1DPAAB8AAAQA1GJAAAEA1KHA1JPAABmAAA4AAB6AAAuA1gTA1PJAACcA1fbA1YZA1THAABqA1VPAAAyA1XRAAAYAAAQA1eHA1bPAABmA1dRAAAYAABiAABWAABGA10HA1rJA1kPAABmA1mRAAAoA1qZA1pbAAAqAAAuAAA4A1tPAABmA1zRA1yZA1xbAABgAABGAAA4AAAUA1-JA19PA14RAAAoA18ZA17bAACaAAAuAABWAAAsA2GPA2FRA2EZA2DbAAAkAABGAABWAAAUAAAsA21bA2eJA2LRAAAoA2VPA2OHAABmA2UTA2RLAABYA2TZAACaAABWAABuA2dZA2YHAAAqA2cLA2bTAABYAABuAACgAACiA20LA2rHA2iPAABmA2oRA2lTAABYA2nZAABgAAA4A2qTAABYAABuA2zZA2uTAABYA2yPA2xRAAAkAABuAABcAAB2AABeAAB0AAAAA4xFA4ARA3_TA3QLA29BAACCA2_DAAAWA3BJAAAUA3JHA3EPAAAsA3IZA3HbAACGAABAAABQA3PPA3OZA3NbAAAkAABAAAB4AACOA3uHA3dJA3UPAAAQA3WBAAAOA3YDAACoA3cZA3bbAAAqAABAAABQA3lBA3gPAACIA3kZA3jbAABkAABGAABQA3tDA3oPAACMA3sZA3rbAACKAABGAABQAAAEA3-PA35JA3yDAACoA30BAAAOA34ZA33bAAAkAABAAABWA39ZA38bAAAkAABGAABWAAAwAAAaA4wbA4XLA4EDAAAWA4WBA4VTA4OZA4JHAABkA4LJAAAOA4NPAACAAAAQA4QJAAAOA4UHA4TPAAAsAABQAABCAAAaAAAeA4vJA4kHA4bBAAAOA4jDA4iTA4fPAACMA4hZAAAqAABQAAAaAAAeA4uPA4nBAAAOA4tDA4sTA4rZAAA2AABWAAAaAAAeAAAwAAAiAAB-A55DA5UBA5TTA42RAAAYA5SbA5FLA46JAAAEA5AHA49PAAAsA4_ZAACEAABQA5EPA5DZAAAyAABCAAAQA5RJA5MHA5JPAAA-A5LZAAAqAABQA5QPA5PZAAAyAABWAAAwAAAiAAB-AAAaA54bA53TA5mJA5lRA5aLAAAUA5gHA5dPAAAQA5fZAAAqAABQA5kPA5jZAAAkAABWAAAwAAA0A52LA5vHA5qPAAAsA5uRA5tZAACGAABQAAA0A51ZA50PA5zRAAAkAAA0AACQAAB2AABeAAAaAAB0AAAAA92LA8HJA7ATA6bDA6ARAAAUA6CBAAAEA6WbA6JPA6GHAAAsA6IZAACWAAA6A6RFA6MVAABaA6QHA6PZAAAqAABQAABmA6VZA6UHAAAqAACIAACiA6aFA6ZVAABaAAB-AAB0A6_FA6eRAAAUA6wVA6hBAACYA6pPA6kHAAAsA6oZA6nbAACWAABAAAA6A6vHA6uZA6tbAAAqAABAAACkAACeA6-bA69BA64HA61PAAAsA63ZAAAqAABQA68PA67ZAACWAAA6AABmAAAeAAB-AAAAA8GVA7xFA7gPA7PRA7GHAAAQA7IBAAA0A7KDAACqA7OZA7NbAAAkAABAAAA6A7XBA7SHAACQA7WZA7VbAABoAAAuAAA6A7fDA7aHAAByA7eZA7dbAACmAAAuAAA6AAAYA7wHA7rRA7kDAACqA7mBAAA0A7qZA7pbAAAqAABAAAA4A7vZA7ubAAAqAAAuAAA4AABIA8FDA70BAAAEA8EbA79HA78RA75PAAAQA77ZAAAqAAA4AABuA8DPA8CRA8BZAAAkAAA6AABuAABIAAB0AAAAAAAaA91bA9IRA81DA8gTA8NBAAAYA8XHA8WFA8RPAAAsA8TVAABaA8VZAACGAABQAAAOA8fFA8aVAABaA8ePA8dZAAAkAAA6AABmAAAOA8wHA8vVA8oBA8lPAABSA8nZAACEAAA4A8uFA8rPAAByA8tZAABwAAA4AAAOAAAaA80PA8zZAAAkAAA6AABIA9HFA9GBA85VAAA0A9FTA9AHA89PAAAsA8_ZAACGAABQA9EPA9DZAAAkAAA6AABmAAAaAAAKAAAAA90TA9hDA9WPA9NHAAAsA9VZA9QBAAAyA9UFA9TVAABaAAAoAAAOAAA6A9gZA9fHA9aBAACEA9eFA9dVAABaAAAoAAAOAAAQAACSA9zBA9yFA9rPA9mHAAAsA9qVA9pZAABoAAA6AAAoA9xZA9wHA9vVAACUAAAoAAAQAACSAAAAAAAKAABsAABOAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0528
