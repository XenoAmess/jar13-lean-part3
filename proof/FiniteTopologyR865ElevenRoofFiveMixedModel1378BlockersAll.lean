module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1984, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [130], [68], [258], [132], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065005, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨77, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨846, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558408, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574216, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨14920, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨558598, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1579, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨3117, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨14853, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560128, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨561203, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨23624, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2635, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨36869, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨22019, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12312, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40989, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨23557, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1066245, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43288, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨1066502, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22094, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨43267, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20520, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨2589, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨42339, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨42293, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065014, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2334, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨41733, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1067568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20531, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨36936, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23139, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1065781, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21296, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨23093, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨20581, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1066576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22101, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨39976, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨36894, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25445, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨25384, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1067563, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24619, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨38240, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38198, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27181, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44075, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37712, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27723, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12366, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨25941, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨12373, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41800, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23635, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨37638, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27677, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨27654, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨24678, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨23582, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨49197, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13864, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨51507, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53331, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15406, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨49973, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13925, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25880, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨50462, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39987, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558419, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36947, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21350, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨22040, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨14598, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14672, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨49966, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨13616, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨55811, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51755, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39427, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22880, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨42541, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1587504, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15413, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨50763, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575208, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38499, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26926, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558667, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41035, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22838, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨13670, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨559664, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39448, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26979, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨38446, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25934, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgUNAN1LAE2dAAFfAAAEACRXAAIVAABUABMFAAjBAAWTAANDAAAuAAPJAABwAARHAAAOAATZAACUAAVbAACcAABOAAYHAAAOAAaRAABSAAiJAAdDAAB0AAfZAACUAAhbAAA0AAAgAAAQAA3DAAmJAAB0AAobAADKAAwHAArRAAAaAAtTAAAuAAvZAABsAAAgAAyTAAAuAA2RAA1ZAAECAABOAAAQABBTAA6JAABwABAHAA9ZAABsAA_bAACcAABAAAAAABLRABEZAAECABGHAAAaABKJABJbAAA0AABAAAAAAABKABgTABPbAACcABRJAABwABZHABYDABVBAABEABXZAABsAABGAABCABfZABeBABdDAACKAABCAABQAABOAB0RABjZAAECABtDABsBABnHAAAaABpJAAD4ABrbAAEgAABOAABGABvHAAAaABzJABybAAA0AABCAACeACIDAB_bAB4JAAA0AB-HAB7BAACoAB9ZAABsAABGAAAQACHZACGBACDHAABsACFJAACGAAAQAAB-AAAgACQZACPbACMHAABsACOJAAA0AAAQAABCAADEADjFAC2ZACdbACWBAACUACYDAADKACaJAAA0ACcHAABsAAAAACfBAACUAC1TACmVACjDAABiAClRAABeAABoACuDACpJAAB0ACrHAABsACtRAADqAABaACwHAABsAC0JACzRAACQAABoAAAAAAAyADObAC5DAADKADNRADEBAC9VAABcAC_TAACgADBHAAAOADDJAAA0AAEeADMTADHVAAA8ADJHAACkADLJAAA0AAAAAAEAAABgADiTADhRADYBADTVAABcADVJAACMADXHAAAOAABOADgDADbVAABiADdJAAB0ADfHAAASAABOAABAAABgAAAyAEhTAEKRADvVADoJAAAsADqHAAAeADsZAABeADubAAA8AABOAD7ZADybAAAgAD0JAACQAD6DAD3BAABKAD5HAABsAABQAABCAEFbAD-HAACkAEEBAEBDAABKAEDJAAA0AACeAABGAEJBAEIDAABKAABCAABGAEgZAEXbAEOVAAA8AEWBAERDAABAAETHAABsAEVJAAA0AAB8AABSAEfBAEeDAEbJAACGAEdHAABsAABaAABCAABSAABgAE1bAEsZAErDAEmBAABAAEoHAABsAEqJAAA0AABuAAAuAE0DAEzBAEwHAACoAEyJAAA0AAEeAABGAAAuAAAyAI-VAG3fAE6XAABUAFoRAE9HAAAeAFVJAFKDAFBBAAA2AFDFAAB0AFFTAAAsAFHZAACqAFJbAABIAAAqAFMTAAAsAFUFAFPBAABcAFRZAACqAFTbAABIAABAAAAuAFXZAACqAFnbAFgDAFbFAABCAFdBAAByAFfTAAB4AABuAFmBAFjFAABcAFlTAAB4AAAuAAAAAABOAGQTAF9FAFsDAABiAFubAAB4AF2BAFxHAAAOAFzJAAAsAF1ZAABGAABOAF4JAAAsAF8HAF7ZAACIAABAAAAAAF_bAAB4AGPBAGIDAGDHAAAmAGFJAAAsAGHZAAEOAABOAGKJAAAsAGOHAGNZAACIAADuAAB8AABSAGmFAGbBAGUZAABGAGabAGXHAAAOAGZJAABIAAAQAAAgAGlDAGeJAAB0AGkHAGhZAACIAGjbAABCAAAgAAAQAABKAG2BAG1DAGuJAGrZAADoAGtbAABIAAAgAG0HAGxZAACIAGzbAAEWAAAgAAAQAAAuAABSAG5XAABUAH9RAHSTAG9HAAAeAG_JAAAsAHJBAHCDAABKAHEFAABcAHIZAHHbAAAgAABCAACeAHRDAHMFAABiAHQZAHPbAAAgAABQAABGAAAAAHoFAHVBAABcAHfDAHebAHZZAAEaAHbHAAAeAHdJAAB0AAEeAAAyAHnZAHiHAAAeAHmJAHlbAAD6AAAyAAAAAAD8AH8DAHzBAHsJAAA2AHuHAAAeAHyZAHxbAABAAAAyAAEeAH1HAAAeAH7JAH6ZAH5bAAD6AAAyAABGAABuAAAuAInTAISFAIBDAABiAIRZAIKbAIFBAADeAIHHAADUAIJJAAAsAAAAAIQBAINHAAAOAIPJAAAsAABaAABoAABgAImBAIdDAIWHAAAmAIYJAAAsAIcZAIbbAABAAABaAABgAIfJAAAsAIlHAIkZAIjbAADUAABCAABgAAB8AABSAI9ZAI8bAIzBAIsDAABAAIyFAIvHAAAOAIxJAAC-AAAQAAAuAI7DAI6FAI3HAAC4AI5JAAB0AAAQAABSAABKAAAyAABgALkXAKRRAJeTAJDJAABwAJFHAAAaAJLfAJIZAABgAJKbAAAyAABOAJVBAJODAABKAJQFAABSAJUZAJTbAAAgAABCAACeAJdDAJYFAAAuAJcZAJbbAAAgAABQAABGAAAAAJgHAAAaAJ4JAJ3bAJkZAADyAJsDAJnfAABIAJpBAAD4AJrFAAB0AABGAJufAABIAJ2BAJxFAABSAJ1nAJ0pAAAMAABkAAAkAABMAAA8AKQZAJ7fAABgAKDFAJ-BAABSAKCDAKBbAADuAAA8AAAAAKPBAKIDAKHbAABAAAA8AKObAKNnAKMpAAAMAABkAAAkAAA8AADwAADsAK7TAKUJAABwAKoHAKnZAKYfAACIAKgBAKbDAABEAKdFAAAOAKfbAAAiAABCAKmFAKjDAAAuAKlbAAAiAACCAACAAABeAK6bAKrfAAAyAKzFAKuDAAAuAKyBAKxZAAAqAABeAAAAAK5BAK4DAK3ZAABAAABeAADiAACAAADgALjZALibALDfALAJAABIALCHAACIAAAQALZBALGDAABAALMFALJHAAAOALLJAAC-AAAQALSHALRnALQpAAAMAABkAAAkALYJALXnALWpAAAMAABkAAAkAAAQALhFALgDALdHAAC4ALfJAAB0AAAQAABKAACAAAA8AABeAN0fAMtFAMGZALxbALqBAABGALsDAABCALuHAACIALwJAABIAAAAALzBAABGAL9DAL2HAACIAL4JAAB0AL8RAL7TAADEAAA8AADgAMFRAMAHAACIAMEJAMDTAACyAAA8AAAAAACCAMcbAMJDAABCAMTBAMMHAAAOAMOJAABIAMSRAMRTAAB-AADsAABeAMbTAMWJAABIAMaHAMZRAADAAABeAAAAAABMAMsRAMrTAMkBAMhHAAAOAMjJAACMAABOAMqDAMnHAAASAMpJAAB0AABOAABAAAA8AABeANVZANAbAMxJAABIAMzHAACIAM7BAM2DAABAAM6TAM5RAAAgAAB8AAAuAM_RAM-TAAAgAABuAABSANUDANLBANEJAADoANGHAACIANKRANJTAABKAAA8AADgANNHAACIANTJANSRANRTAACyAAA8AABSAADGAADIANrbANqBANhDANaHAAEWANcJAABIANgRANfTAABKAADsAABeANjJAABIANpHANoTANnRAADAAABeAAAuAADMAABWANzBANyDANxRANwTAABKAAA8AABeAADIAABWAAAcAWFJAP-HAOtfAN6ZAACIAOcRAN9XAAAaAN_TAAAQAOPVAOIDAODBAAAAAOFFAAB0AOHbAABIAAAqAOKbAABIAOOBAONFAAAOAAAuAABAAORbAABIAOXDAOUBAAAAAOWFAAB0AAAqAObFAOaBAAAOAABAAAAuAOebAABIAOsTAOhXAABwAOnBAOkDAAAAAOmFAAAOAADuAOrFAOqDAAB0AABAAABSAAAgAPJXAO4FAOxBAAAOAOzDAAB0AO1RAAAaAO3TAABwAABKAO6RAAAaAO8TAABwAPEBAO_DAAAAAPDZAPCbAABOAABCAADEAPIZAPHbAABOAAB-AABGAPhFAPMBAAAOAPODAAB0APcTAPRRAAAQAPXVAPWZAPVbAABOAABoAABgAPbZAPabAABOAABoAABgAPgZAPfbAABOAAAyAAEAAP1TAPkRAAAQAP0ZAPtVAPobAABOAPsBAPrDAAAAAABCAABSAPzBAPwDAAAAAPybAABOAABCAABSAABgAP9DAP4BAAAAAP8ZAP7bAABOAAAyAABGAAAuAR4XAQBTAABwARPVAQkdAQFfAAAcAQHbAAC8AQVRAQOBAQLFAABSAQNDAAD4AABCAQQZAABeAQUDAQTFAAB0AABGAABAAQdDAQYFAAB0AQcBAQbZAADCAAAgAAB-AQjBAQiFAQhZAABWAAAgAABCAABKAQ8RAQxBAQwZAQpDAAD4AQrfAABgAQtFAABSAQvbAADyAABCAABsAQ7ZAQ0fAABgAQ6FAQ3DAAB0AQ5bAADyAACoAADOAABsARObAQ_fAABIARHFARCDAAB0ARGBARFZAAC-AABsAABKARNBARMDARLZAABAAABsAAD0AADOAACkAR3RARkZARbBARUDAAD4ARWFAABSARYbAADyARafAABgAABCARdbAADyARjDARgFAAB0ARifAABgAAEEAAAmARuBARnDAAD4ARpFAABSARtbARsfAABIAAEiAADUAR2DARxFAAB0AR1bAR0fAABIAABGAADUAAAmAAAeATmfASlFAR8DAAB0ASSBAR_ZAABGASJRASIdASDVAACAASFTAACMASHbAABIAADUAABsASRVASQdASNTAAC2ASPbAABIAAAgAABsAAAeASUbAABIASkdASdTASYVAAC2AScRASbZAACyAABAAAAeASjRASiVAShZAABeAABAAAAmAABKAACoATRBAS8DASpZAADoASzRASuVAStdAADSAABsASwTAABKASybAABIAADUAS7VAS6dAS3TAAC2AS5bAABIAAAgAABsAAAeAS-bAABIATIVATHTATCdAAC2ATGRATFZAACyAABsAAEQAAAuATQdATPZATORATNTAACyAAAuAAAeAADaAADIATlVATcdATVTAAC2ATbRATYZAABeATabAABIAAAqAABSATebAABIATkTATjRATiZAACyAABsAABSAACuAAAoAVaVAU1dAUOTAT7RATyBATtFAACMATvDAABKATxbAAA8AABCAT0ZAABeAT6FAT3DAAB0AT5bAAA8AABAAABGAUFFAT-DAAB0AUEZAUBBAACYAUDbAAA8AABoAABgAUNBAUMZAUJDAABMAULbAAA8AABCAABgAABSAUiRAUZFAUYbAUTBAAC6AUVDAAB0AUXZAABeAAEAAAAyAUhDAUcZAABeAUgBAUfbAACCAAAyAABGAAAuAUsFAUlDAAB0AUrBAUqZAUpbAAC-AAAyAABgAABKAU0BAUzDAUyZAUxbAABAAAAyAABgAAAuAABSAVZRAVOBAU_DAU6TAABKAU-ZAU9bAABAAAAyAABsAVHFAVCTAACMAVGZAVFbAAC-AAAyAABsAVNTAVMZAVLbAAAgAABCAABsAAAuAVYFAVRDAAB0AVXTAVWZAVVbAAAgAACoAABsAAD-AADOAADQAWEdAVxFAVwRAVnTAVgBAACMAViDAAB0AVmZAVlbAAAgAACwAACaAVpDAAB0AVvBAVuZAVtbAAC-AAAyAACaAAAmAAAeAWDBAWCZAV7DAV6RAV3TAABKAV5bAABAAAAyAAAeAWBTAWARAV_bAAAgAABCAAAeAAAuAACaAAAoAAAcAcNHAX-XAWJRAAAaAXVVAWqdAWNZAAA-AWPfAAAcAWdBAWWDAWTTAABEAWVbAAC0AAAgAWYFAAAOAWcTAWbbAAA8AABCAADEAWlDAWkFAWhTAAAuAWjbAADIAAAgAABGAWpTAWobAAA8AABAAABKAXCTAW3DAW2bAWvfAAAyAWxBAABEAWzFAAAuAW1ZAAAiAABGAAA0AXBbAW6fAAAyAXAFAW9BAAAOAW_ZAAAiAACGAAACAAA0AXUZAXFfAACIAXNFAXIBAAAOAXMDAXLbAAC4AAA0AABKAXTBAXSDAXRbAABAAAA0AAACAADcAACQAX9TAXqZAXhBAXaDAABEAXcFAAAOAXebAAAiAXgfAACIAABCAXjbAAAiAXpDAXmFAAAuAXofAACIAAB2AAA2AX0BAXtDAABEAXvFAAAOAXzbAXyfAAAyAACsAAD6AX8DAX3FAAAuAX7bAX6fAAAyAABGAAD6AAA2AAAsAZ6fAYxFAYCZAACIAYWRAYNVAYGdAAAUAYMbAYJDAABCAYLBAAAOAACGAAA0AYVTAYQbAADAAYSBAAAOAYUDAAASAABAAAAsAYibAYZDAABCAYbBAAAOAYhdAYgTAYfVAAA8AAA2AABKAACGAYwdAYlBAAAOAYvDAYuTAYtVAYqnAAAkAYspAABkAAEGAAD6AAAgAABAAAA0AZbVAZCRAY1dAAAUAY5TAY4bAADAAAA0AZBDAY8ZAACIAZABAY_bAAEWAAA0AACSAAAuAZEZAACIAZSTAZNDAZMBAZJbAAEWAZLdAAEKAAA0AABSAZRdAZQbAAA8AADuAAEYAZadAZZbAZYBAZXDAAEWAAAuAABSAAAgAACQAZvdAZuDAZfZAACIAZnbAZiBAAEWAZmRAZlTAADAAAAsAABSAZtRAZsBAZrTAABKAAAsAAEIAAD6AACiAZ5DAZyZAACIAZ4TAZ3RAZ2BAABKAABWAABeAAAsAACiAbkVAa9TAaeRAaJDAaAFAAASAaCBAABKAaIZAaFbAAAgAaHdAABeAAA0AABGAaVdAaMZAABeAaSBAaPFAAAOAaRbAAA8AABCAaUbAAA8AABAAadFAaYBAAAOAacZAabbAAAgAAA0AACGAAACAauFAatZAamDAajdAABmAalbAAC4AAA0AaoBAAAOAasbAardAAA8AADWAABoAABgAa4DAa3ZAa2BAazbAABAAa1dAABMAAA0AABSAABgAa8dAa7bAAA8AABCAAACAbjdAbSRAbJFAbCBAAAOAbEZAABeAbIDAbHbAAEkAAAyAAEAAbRDAbMZAABeAbQBAbPbAACCAAAyAABGAAAuAbiZAbbBAbWFAAAOAbaDAbZbAABAAAAyAAAuAbhDAbgFAbfbAAC4AAAyAABSAABKAABgAAESAcMdAcLTAb6FAbxRAbqDAAASAbsBAAAOAbwZAbvbAAAgAABqAADkAb5ZAb0BAAAOAb4DAb3bAAC4AABqAAA2AABgAcKDAcDRAb-BAABKAcCZAcBbAAAgAABqAABGAcJZAcIBAcHbAABAAABqAABSAABgAACiAAAsAAAcAe_dAd6VAdFXAcSfAAAcAcqFAcfBAcWRAABSAceTAcZDAAAuAcbZAABWAcdbAAA8AABOAAAQAcpDAciTAAAuAcoRAclZAABeAcnbAADIAABOAAAQAAAAAc6ZAcxbAcuRAABeAcwTAAA8AAAQAc5BAc4DAc1RAABeAc3TAABMAAAQAABCAABQAdEbAdDDAdCBAc_RAACCAdBTAAA8AAAQAABGAACeAABOAdfRAdMTAdJZAABeAdLbAAA8AABOAdOZAABeAdefAdXBAdSFAACAAdWDAdVbAACCAABOAAAuAddDAdcFAdbbAABCAABOAABuAAAAAAEeAd5TAdibAAA8AdwDAdvZAdmBAABMAduFAdtfAdqnAAAkAdspAABkAAEMAABaAABSAABOAd4ZAd3BAd2FAd1fAABGAABaAAB8AAAAAABOAAAQAe-TAe9RAekXAeRBAeIZAeBDAABKAeDFAABSAeFbAAAgAeHfAABgAABCAeKDAABKAeMFAABSAeQbAePfAAAyAACeAABOAebZAeaDAeVFAAAuAeXbAAAgAeZfAABgAABQAAAAAejDAeeFAAAuAeibAehfAAAyAABGAABOAAAAAe4fAevBAeoDAABKAeuFAerZAABGAetbAAB-AABOAACiAe3DAe2FAezZAADEAe1bAABCAABOAAAoAAAAAe8ZAe7bAAAgAABqAACaAAAeAAAsAgFVAgEZAfdfAfcbAfJXAfGTAAAyAfIRAABgAAAQAfPFAfMDAABCAfOBAABGAAAAAfXBAfSDAABAAfWTAfVRAAAgAAB8AAAuAfbTAfaRAAAgAABSAABuAAA0AgDbAfyTAfpDAfiBAABAAfoFAflRAAAgAfnXAAAuAADQAADOAfxFAfsRAAAgAfwXAfvBAAAqAAAAAADQAAACAgCXAf7BAf2DAABAAf6FAf5RAABSAAAQAAACAgBFAgADAf_RAADuAAAQAAAAAADOAAESAAA0AABsAgTTAgSRAgNXAgMZAgLbAAAgAAA0AABsAgRZAgQbAAAgAAA0AABsAAAeAAAsAy0LAqlJAkeHAhtdAgoVAgbTAAAsAgdRAAAeAgjXAggZAABsAgibAAA0AAAgAglZAABsAgnbAAA0AAAgAgqZAABsAhSfAgtbAAA0Ag_TAgwXAAESAg4BAgzFAADOAg1DAAAAAg3RAAAQAADuAg-DAg7FAAACAg9RAAAQAABSAABAAhJDAhCFAAACAhIRAhFXAADQAhHBAAAAAAAqAAAgAhRBAhMFAADOAhQRAhPXAADQAAAuAAAgAABAAhUbAAA0AhoXAhjFAhcBAhZTAABuAhbRAABSAAAgAhiDAhfTAAAuAhhRAAB8AAAgAABAAhnDAhmBAAAAAABGAABCAhsTAhrRAAAQAABgAAAyAizVAhwTAAAsAhyRAAAeAiMXAh5fAh2ZAACaAh4bAABqAAAgAiDBAh8DAAAAAh-FAAAoAiCZAiBbAABOAABCAADEAiLDAiGFAACiAiKZAiJbAABOAAB-AABGAABKAigBAiXZAiQDAAAAAiWFAiTbAABOAiVfAABGAAAyAAAuAiZDAAAAAifFAiebAidfAABQAABgAAAgAAAuAiqZAipDAioFAilbAABOAinfAACeAAAyAABSAABKAiyDAixFAiwbAivfAABCAABgAAAgAABSAABKAjpXAjQRAi3TAAAQAjPbAjCDAi7ZAABOAi9BAAAAAi_FAAB8AjBfAABaAABGAjEZAABOAjOBAjHFAABSAjJfAABaAjNnAjMpAAEMAABkAAAkAABMAAA8AjkTAjjZAjUfAAEeAjcBAjXDAAAAAjZFAABuAjbbAABOAABCAjiFAjfDAAAuAjhbAABOAACCAACAAABeAjoZAjnbAABOAAA8AABeAkdfAkGFAj3ZAjubAABOAjwDAACeAjyBAABGAj2RAj1TAAAQAAA8AACCAkBbAj6BAABQAj8DAABCAkARAj_TAAAQAABMAABeAkFRAkETAAAQAAA8AABeAkSBAkJDAAAAAkRTAkMRAAAQAkQZAkPbAABOAADIAABeAAAuAkcRAkVTAAAQAkbDAkaZAkZbAABOAAA8AABWAAAuAABSAAAcAouXAmzfAlKVAkjdAAAcAklTAAAsAk3FAkoDAACiAkwRAkrZAABgAktBAABSAkvbAABqAABAAk2BAkzZAABGAk1bAABqAAAgAABKAlBRAk6ZAABgAlABAk9DAAA2Ak_bAABqAAC4AAAOAlJDAlIBAlFZAADkAlHbAABqAAAgAAAOAAASAlyTAlNdAAESAlfRAlQZAABgAlYBAlTDAABKAlVFAABSAlXbAAAyAAC4AleFAlbDAAAuAldbAAAyAABAAAAOAlpFAliDAAAuAloZAllBAABGAlnbAAAyAACCAABeAlxBAlwZAltDAAEAAlvbAAAyAAEkAABeAAAOAmSRAmDFAl6DAl3dAAACAl5bAABCAAA8Al8ZAABgAl-BAABSAmCbAmBdAAA0AABMAABAAmFZAABgAmNDAmMBAmJbAABoAmLdAADWAAA8AAAOAmRdAmQbAAA0AAC4AABmAmoDAmddAmWFAAACAmcBAmZZAACGAmbbAAA0AAAgAAAOAmnZAmiBAmhbAABAAAA8AmmFAmlbAABCAAA8AAAOAABeAmyFAmxBAmsZAABGAmwbAmvdAAA0AABeAAAgAABKAAASAn9FAnUVAnBdAm4DAACiAnAZAm7TAAAsAm9RAABeAm_BAABWAABKAACIAnDDAACiAnTZAnMbAnHRAAD6AnJBAAEIAnLTAAAsAABKAnSBAnPRAABSAnRTAAAsAADAAAEWAACIAnuRAntZAngTAnZdAACQAnbbAAAgAndBAABSAnfDAAAuAAEWAnmDAnjdAAEYAnlbAADuAAA8AnoBAABSAnsbAnrdAAA0AAEKAAEWAACIAn8dAn5TAnyDAAAuAn4ZAn1BAACSAn3bAAA0AAEWAACIAn7bAAA0AADAAAAUAotZAoaRAoPbAoCdAAA0AoOBAoFDAABAAoHTAAAgAoJVAAD6AoNnAoMpAAEGAABkAAAkAAAOAoZDAoYBAoTdAACGAoVTAABKAoXVAAA2AAA8AAAOAABCAokVAodTAAAsAojbAoiBAohDAABAAAASAAAOAADAAosdAonbAAA0AorDAoqBAACGAAAOAABCAAAUAACIAqkRApZVAoyTAAAsApGZAo9BAo2DAAA2Ao8FAo5bAAD6Ao7fAABGAAAyAAAuApFDApEFApBbAAD6ApDfAACsAAAyAAAOAABEApQBApPbApKDAAA2ApOFApNfAAB2AACIAAAuAAAiApYDApXFApWbApVfAABCAACIAAAiAAAOAABEAqFdApuTApdZAACQAptfApmFAphBAADcApjDAAACAplbAAA0AABAApsBAppDAABKAprbAAA0AAC4AAAOAACIAp6DApxbAAA0Ap5fAp0FAAACAp4BAp3ZAACGAAAiAAAOAAAyAp8bAAA0AqEfAqDBAqCFAqBZAABGAAAiAAAuAABEAAAyAqjZAqifAqVBAqODAqLTAABKAqNbAABAAAA8AqQFAABGAqUTAqTbAAAgAADIAAAuAqdDAqcFAqZTAADEAqbbAABCAAA8AAAOAqhTAqgbAAAgAAC0AABEAAAcAAA-AAAaAwtHAu0XAtHfArUVAqrdAAAcAq_FAquBAAAoAqwZAACaAq4DAqzTAAAuAq1RAAAeAq3bAABCAAAgAq6RAAAeAq-TAq9bAAAyAABAAABKArBRAAAeArLTArKDArFBAAAmArHZAACaArJbAAAyAAC-AAB0ArTBArSDArPZAACaArRbAACwAAAgAAB0AACMAr6dArXRAADQArjBAraFAADOAriDArdTAAD-ArfZAABsArhbAACoAAAgAAB0ArzDArsFArnTAAAuArpZAABsArrbAABCAAAgAryTArvZAABsArxbAAAyAAC-AACMAr5TAr2ZAABsAr4bAAAyAABAAABKAsiTAsPRAsGFAr_BAABSAsBDAAAuAsDZAABgAsFbAAAyAABAAsODAsJBAABKAsLZAABgAsNbAAAyAAC-AAB0AsZFAsSDAAAuAsYZAsVBAABGAsXbAAAyAACCAABeAsbbAAAyAshBAsgDAsfZAAEAAABeAAB0AAC6As2RAstFAsmBAABSAsoZAABgAssDAsrbAABCAAA8AABMAs1DAswZAABgAs0BAszbAABoAAA8AACYAAB0AtABAs_ZAs6FAABGAs-DAs9bAABAAAA8AAB0AABeAtGFAtFDAtEbAABCAAA8AABKAACMAuJFAteBAtLVAAAoAtVdAtUbAtPTAACuAtRRAABSAtTZAABsAACyAABIAtdTAtYRAABSAtcZAtbbAAAqAABIAABeAAC2At0DAtzbAtqVAtjdAADIAtlZAADaAtnRAAAeAtpTAAAuAACyAtsTAAAuAtydAtvRAAEQAtxZAABsAACyAAC2AABIAuIZAt_RAt4VAAAeAt6dAABsAt-TAt9bAAAgAABIAAC2AuFVAuETAuDbAADUAABIAABKAuHdAABsAADSAADoAuzDAueBAudbAuOdAACoAuWTAuRRAABKAuTVAAAmAuVZAABAAABeAucVAuZRAAAeAubZAABAAACyAAC2AABIAuyZAupRAuiVAAAeAukdAABsAuoTAunbAAAgAABIAAC2AurdAABsAuxVAuwTAuvbAADUAABIAACMAACAAABGAAB0AwsTAvfVAu4RAAAeAvMZAvDBAu8DAAAmAvCFAu_bAADUAvBfAABGAABIAAB0AvLDAvKFAvHbAADUAvJfAAEiAABIAABSAAD4AvWBAvVbAvQDAAAmAvUFAvTfAAEEAABgAAB0AADyAveDAvdFAvcbAvbfAABCAABgAADyAABSAAD4AwLdAv0RAvjbAACkAvzfAvsFAvnBAADOAvpDAAD0AvrZAABsAABAAvyDAvvBAABKAvxZAABsAAC-AAB0AABIAwABAv3ZAABsAv_fAv6FAADOAv-DAv9bAACoAADyAAB0AABgAwCZAABsAwKDAwJfAwIFAwHbAABCAADyAABSAABgAAD4AwrfAwqbAwdRAwWDAwRBAABKAwTFAABCAwVZAAAgAABWAwcFAwZBAAB-AwbZAAAgAADCAAB0AwlBAwkZAwhDAABAAwjFAABGAAB0AABeAwpFAwoDAABCAAD4AABSAAC8AAAcAABwAx_fAxkXAxNFAw6TAwzDAAAuAw5BAw2ZAABGAw4bAAAyAABOAAAAAxMRAw9ZAABgAxFVAxABAABSAxEDAxDbAABCAABOAAAAAxLbAxIBAABSAxKDAABCAAAAAABOAAAQAxjBAxiDAxVTAxSZAAEAAxUbAAAyAABOAxhRAxcVAxZZAABgAxbbAABoAABOAxeZAABgAxgbAABoAABOAAAQAAB0AAAOAx2FAx1RAx0TAxtBAxqZAABGAxsbAAB-AABOAxzDAxwZAADEAxybAABCAABOAAAAAABwAAAaAx-BAx9DAx8RAx7TAABKAABwAAAaAAB0AAAOAyzZAySRAyRbAyETAAAgAyQXAyLBAyIFAABSAyKDAABAAAB0AyPDAyOFAADuAAAOAAAAAABwAABIAyyXAyxTAyiVAyhbAycDAyZFAAAuAybBAABAAAAOAygBAyfFAAAqAAB0AAAAAABIAyqDAypbAymBAABAAyoFAAAuAAAOAABIAywBAyvFAyubAAAqAABIAAB0AAAAAAAQAAAaAACIA70dA3tVA1IXAy5fAAAcA0BFAzaZAzFbAy-BAABWAzADAADIAzCRAABeAzETAAA8AABKAzHBAABWAzRDAzQJAzLHAADMAzNTAAAuAzPRAABeAADAAABIAzZHAzYJAzVRAABeAzXTAADsAABKAABIAAEWAzwbAzdDAADIAznBAzmHAzhJAADGAzjRAABSAzlTAAA8AACyAACIAzvJAzuHAzrRAADgAztTAAA8AABKAACIAADoA0AJAz_HAz4BAz1RAABSAz3TAABuAAAgAz-DAz7TAAAuAz9RAAB8AAAgAABAAACIAABIA0pZA0UbA0FRAABeA0HTAAA8A0PBA0KDAABAA0OHA0NJAABOAAB0AAASA0THA0SJAABOAACMAAAOA0oDA0fBA0YTAABMA0eJA0bHAAAAA0dRAABeAADAAABIA0nHA0mJA0jRAABeA0lTAADsAAB-AABIAAAOAABCA0_bA0-BA01DA0uRAACCA00HA0xJAAAAA0zTAAA8AACyAACIA09HA08JA05RAADgA07TAAA8AADEAAB0AACIAABGA1HBA1GDA1FHA1EJAAAAAABIAACIAABCAABGA2cRA1zTA1MZAABeA1ObAAA8A1ufA1ZBA1SFAACAA1UDAABKA1YHA1XJAAAQAAB0AAC4A1tDA1oFA1jHA1eJAAAQA1gnAAAkA1ipAABkAAAMA1lnAAAkA1npAABkAAAMA1sHA1rJAAAQAAC-AAAOAABAA1yJA1xHAAAQAACIAABIA2bJA2IHA13bAADgA2HfA2AFA17BAACAA19DAADiA1_ZAABeAABAA2GDA2DBAAAAA2FZAABeAAAqAAAuAAAyA2KZAABeA2afA2TBA2OFAACAA2SDA2RbAACCAAAiAAAuA2ZDA2YFA2XbAABCAAAiAAAOAABEAACIAABwA3QTA3PHA24JA2hZAADsA23fA2wFA2lBAADwA2tDA2obAAA8A2qnAAAkA2spAABkAAAMA2vbAAA8AABAA22BA2zDAAAAA21bAAA8AADuAABSAABgA26bAAA8A3OZA3HDA3GfA2_BAABMA3FFA3CnAAAkA3EpAABkAAAMAABSAABIA3NfA3MBA3LFAABGAAB0AAD4AABIAADyAAAaA3sJA3rHA3mfA3dBA3WDAAAAA3cFA3ZZAABGA3bbAABQAAAgAAAuA3lDA3kFA3hZAACeA3jbAABCAAAgAABSAABKA3qZA3pbAABOAAAyAABgAAAaAABwA51fA50XA4xRA4ITA3zZAABgA31bAAAyA3_BA34DAABKA36FAABSA3-HA39JAAAQAAB0AAC4A4HDA4CFAAAuA4GHA4FJAAAQAAC-AAAOAABAA4eFA4LBAABSA4VDA4UJA4PHAAB8A4RZAABgA4TbAABCAADUAAAsA4dHA4cJA4ZZAABgA4bbAABaAABAAAAsAAAmA4wDA4hZAABgA4pbA4kBAABoA4oHA4nJAABaAAAsAAAOA4vBA4uHA4tJAAAAAAAsAADUAADeAABiA5dTA5IFA41DAAAuA4_BA4-HA45JAABuA47ZAABGA49bAAAyAAD6AAAeA5HJA5GHA5DZAAEeA5FbAAAyAABAAAAeAAA2A5cBA5TDA5MZAAD8A5SHA5PJAAAAA5RbAAAyAAD6AAAeA5VbAAAyA5bZA5aHA5ZJAAEeAAB0AAAeAAEaAABcA5zHA5yJA5pBA5iDAAAAA5oFA5lZAABGA5nbAABQAAAgAABiA5xDA5wFA5tZAACeA5vbAABCAAAgAABcAABKAAAsAAAeAABUA7zXA7GRA6fTA6KFA57BAABSA59DAAAuA6FJA6AHAAAQA6EZA6DbAAAgAAEWAACIA6JZA6IbAAAgAABIAADoA6WBA6NDAABKA6VJA6QHAAAQA6UZA6TbAAAgAABCAACIAAB0A6eZA6ZbAAAgA6dHA6cJAAAQAABIAAAOAABGA6zFA6ybA6jBAABSA6rDA6qJA6nHAAB8A6pZAADuAACIAAAsA6xHA6wJA6vZAABOAAEOAAAsAAAmAAB4A7FDA7EbA69BA68JA65HAAAAA67ZAABAAACIAAAsA7DHA7CJA7BZAABOAABGAAAsAAAOAAB4AABiA7yHA7bJA7aZA7LbAABOA7TDA7OBAAAAA7SFA7RTAAAuAAB4AABcA7ZFA7YBA7XTAABuAAB4AAByAABCAACqA7nDA7mTA7fFAAAuA7lBA7kZA7jbAABAAABIAACqAABcAAAsA7xBA7wFA7vTA7uZA7tbAAAqAABIAACqAAAsAAB0AAA2AAAeAABUBAmfA-bXA9KFA8NTA76bAAAyA8EZA79DAAAuA7_BAABGA8DHA8CJAAEeAAA0AACoA8GDAAAuA8MBA8LHA8KJAABuAAA0AABsAABAA8lRA8QZAABgA8abA8TBAABSA8VDAABCA8ZJA8YHAABaAABsAACGA8kVA8dBAABSA8jDA8iHA8hJAAB8AAA0AABsAABAAAA8A9BVA82ZA8tbA8qBAABGA8sDAABCAABKA81HA8wBAABGA80DA8zJAACeAAA0AABKAACkA9AbA8_JA86DAABCA8-BA89HAABQAABsAABKAACQAAAgA9JJA9IHA9HZA9GbAABOAAA8AABeAAAeAAAsA94ZA9hbA9OTAAAyA9QRAABgA9aBA9TDAABAA9ZVA9YJA9XHAABOAAASAAB0AABiA9gVA9fJA9eHAABOAAAOAACMAABcA93DA9kRAABgA9uBA9nTAAEAA9tVA9sHA9rJAAAAAAA0AACkAAA8A92VA91TA90HA9zJAAEeAAA0AAAOAACgAABcAADKA-SbA-RBA98TAAAyA-MVA-FDA-EHA-BJAAAAA-DRAABoAACQAABsA-LJA-KHA-JRAABaAADqAABsAAB0A-QDA-PRAABoAABeAABiAACUA-aBA-ZDA-YJA-XHAAAAAABsAAA0AADKAACUBAlVA_iFA_PTA-8RA-pDA-iZAADEA-kbAABCA-oHA-nJAAAQAAA0AABsA-zbA-sZAAAgA-uBAAB-A-yHA-xJAAAQAACGAABsA-7JA-2HAAAQA-6BA-5ZAABGAABsAACoAAA0A_OZA_FDA_EHA_BJAACeA_DbAABCAAA0AAAaA_HBAABGA_NHA_MJA_LbAABOAAEgAAD4AAAaAAECA_hbA_gJA_ZHA_UZAABOA_WBAABQA_YDAABCAACKA_bDAABCA_fBA_eZAABGAABsAABEAABwAACcBAMBA_5DA_wTA_nRAABKA_vZA_uHA_rJAAAAA_tbAABAAAA0AAAaAAECA_4JA_zHAAAAA_3ZA_2bAABAAACcAABsAABwBALJBAKbBADHBACTA__RAAAQBABZAABOAAECAAAuBAJRBAITBAHZAAAgAABsAAAuAAAaAADKAAB0BAaTBAZHBAYRBARJAAAQBAXDBAWZBAVbAAAgAAA0AACUAAB0AABSAAAOBAkDBAjJBAiHBAhZBAgbAABOAACcAACUAAAOAABwAAAuAABUAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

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

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1378
