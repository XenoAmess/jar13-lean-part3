module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0407

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1664, 1920, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 129, 130, 132, 136, 144, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [68], [130], [132], [72], [129], [258], [513], [514], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨66752, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3744, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨67232, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1539, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨198, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨13096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨20520, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨35331, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨3589, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2565, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨3472, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12312, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨27909, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42240, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨51205, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25344, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨694277, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43061, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394024, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨417832, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨38168, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨789765, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3381, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨431360, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨811008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨655400, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨393240, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨679960, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1331, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨49248, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨51360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49155, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨692320, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨692227, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨694432, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39048, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789920, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36907, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787715, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨787808, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨36936, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨394539, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨396680, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394568, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨675840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨35008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22088, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35424, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨22158, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨34979, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26192, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨43264, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43152, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35152, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨26262, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨41040, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1430, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨24725, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨1733, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨51712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨35123, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨41011, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨43568, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨34822, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26053, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨25859, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨24659, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨24624, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25952, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨26022, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [72]⟩⟩,
  .edge ⟨828928, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨693760, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨786480, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨434248, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨656968, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨413744, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨436360, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659080, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨430160, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨67077, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨870656, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨66566, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788931, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788741, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨465152, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨395656, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨737416, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨69768, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655435, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨655501, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨20555, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20621, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨786515, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨786581, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨49349, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨435752, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨38440, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨27040, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76032, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨431664, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨73872, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82080, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417867, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨417933, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨49318, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨84480, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨66869, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693552, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨38957, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27280, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396589, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2098182, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2297856, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2301976, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨81925, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23118, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657998, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨420430, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2703360, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2361600, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨477515, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨2392144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2261064, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413779, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨416195, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413845, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨69710, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395598, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416005, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73814, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228360, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2098848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2240656, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667731, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨670147, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨669957, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667797, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨657693, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2390, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656667, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨66960, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨71960, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨14728, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129926, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37006, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨787200, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13197, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨2143115, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41731, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨13131, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨41110, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨853648, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2098693, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790160, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨827395, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨50480, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨827589, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668416, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨697160, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨74501, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74691, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656152, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨693072, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨41824, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨430944, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨827488, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨66723, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨893088, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨499848, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98310, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98467, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨495760, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨758672, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨762760, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨851, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨2621445, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3173, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14670, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14637, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621542, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76371, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨860262, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74832, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨862720, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨72232, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨469544, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2622560, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨727552, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨467022, ⟨[(3,6), (4,6), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434219, ⟨[(2,6), (3,6), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨704584, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨21272, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨414464, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23629, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416853, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658509, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82774, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨70728, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨27733, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27222, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨829445, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨698397, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696347, ⟨[(2,6), (3,6), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨2123408, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621635, ⟨[(2,6), (3,6), (3,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2755, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130835, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37659, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨432272, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693142, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨697230, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨2623792, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨2357, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73781, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667696, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2662, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2662448, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2433024, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨2695216, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨76336, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨98405, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨69677, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨466989, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨724997, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨725094, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨670054, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨860165, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨70699, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [68]⟩⟩,
  .edge ⟨436269, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228302, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228269, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2241382, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2241285, ⟨[(2,6), (4,6), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74598, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨835664, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨50688, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2130773, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BLmfAZzNAF4PAAFXAABuAAHhAAEuACjFAAKrAAFWABgdAAxbAAOJAACGAAQLAABMAAsRAATBAADWAAVTAAAwAAjZAAYHAABkAAejAAblAAAuAAdnAABsAACoAAilAAhnAABCAABEAABGAArjAAqHAAnlAACqAApnAAGaAACoAAGOAAD6AAwnAAvlAABCAAEIAAHEAAzLAABMABFZAA2HAABkABAJAA_lAA6BAADWAA8jAAC2AA-nAAHyAABEAAHQABEnABDjAABsAAD8AAHSABXJABWlABJnAAHyABVjABURABNVAAAiABPBAADWABRDAAAUABTHAABGAAHkAADeAAD6AAHQABfjABeRABdnABcHAAGaAAAmAAHSAADeAAD6ACMbACLnABkJAACGACKTAB5lABoLAAFoABqBAAFUAB0ZABtjAAAuABvDAAAUABxRAAE-ABzVAACkAABKAB4HAB3jAACqAAD6AAAYACJRACCjAB9HAAFaAB_LAAFkACBZAAFYAAAYACELAAFkACIZACHHAABkAABGAACuAAEIAADsAAEGACinAChRACUJACTTACSlAAE-AAHQAADsACgLACbjACYHAABEACaZAABSAAAmACflACeTAAE-AADsAAHQAACeAADeAAEGAEjBADkDADTbACoJAACGACqLAAACAC-nAC7TACuRAAFEAC0jACxHAADKACzZAABUAAE2AC2lAAFQAC6ZAC5rAAFWAAEIAADCAC9dAABQAADsADERADBdAABQADDTAAFEAADsADGdAABQADSlADLHADKrAAFWAAEGADRZADQTADPrAAFWAAEGAAAKAAAYAACoADVdAABQADfnADYLAAACADeTADdJADcRAAF6AADeAACeAADsADjTADirAAFWAAEGAADsAEiVAENTADoLAAAQAECbADrJAACGAD9nAD0jADvHAACsADxZAACmADzRAAAqAAE2AD2lAACkAD4RAAAqAD8ZAD7HAABkAABGAADCAD_RAAAqAEBrAAFWAAHEAEKJAEHlAEGRAAAiAADeAEJRAAAiAADeAEMdAAH0AACeAEZRAEQJAAAiAESbAAAqAEYLAEVrAAFWAEXdAABMAADsAAHUAEhbAEcJAACGAEgLAEfdAABMAADsAAAKAADeAAAAAF3TAE-VAEnLAAAQAErbAEqdAAH0AAD-AE9JAE6lAE1HAEwjAABGAEyZAABkAE0nAAC0AAHcAE3nAAC0AE5rAAEMAAF8AE8RAAAiAADeAAHIAFqRAFBrAAFWAFpnAFQbAFFLAAFkAFLjAFIHAAFaAFKZAAFYAAHYAFPDAFOdAAAwAAD-AAAAAFYLAFVjAFUlAAE-AAHQAFXlAAE-AAHQAFiHAFhJAFcjAAFgAFgDAFfZAABkAAD6AAAAAAHIAFoZAFnjAFmJAAFiAAHIAAHqAAHYAAF8AFsrAAFWAF2nAFxLAFwdAABMAAD-AF1JAF0bAACGAADeAAA-AAF8AAAgAOgLAHrJAF8bAACGAG0RAF_VAAAiAGBXAACCAGDTAAAKAGvFAGmnAGXDAGIBAAACAGKrAAE6AGSjAGNZAABSAGPHAABEAGRhAAFwAADIAGUhAAFwAGWlAACoAAHQAGZdAABMAGhjAGcHAABEAGghAGfBAAHWAAASAADsAGlhAGkBAAHWAAASAADsAGshAGpBAAHWAGrDAAFwAAASAGudAABMAADsAGzBAGyDAAACAAAAAAAcAG2dAABMAHqTAG5XAAB0AHVlAG8VAAAQAHQFAHJHAHAjAABGAHEDAHDhAAFwAADeAHIhAHHBAAHWAACaAADeAHPhAHMDAAFwAHOBAAHWAACaAADeAHUBAHTDAAACAAAAAAAoAHphAHYVAAAQAHeFAHbDAAFwAHdBAAHWAACaAHoBAHjjAHiDAAACAAAAAHnHAHmDAAACAAAAAABoAAAoAADeAAAwALLHAIkTAHvVAAAQAHxXAAB0AIjRAH0bAAFkAH2ZAABkAIOjAIFFAH6rAAEOAIEhAH9BAAHWAH_nAABEAIBdAABMAIDlAAA2AABCAADiAIHnAABEAILBAIKDAAACAAAAAINdAABMAACKAIaFAIZhAISdAABMAIYnAIVDAAFwAIXlAAE-AAAuAABsAADiAIeBAIdDAAACAAAAAIinAIhdAABMAACKAAEqAAAkAKEBAInDAAACAJPFAJKXAIrZAABkAI9bAI0lAIvnAAFoAIxjAACqAIzdAAAsAABsAI2dAAAsAI4RAAB-AI8jAI7nAABEAAE-AAGeAI_dAAAsAJFjAJCrAAEOAJEVAAF-AAG0AJJnAJIrAAF8AAEiAABsAJMhAAHWAJOdAABMAADsAJ7VAJmbAJTRAAAqAJdnAJWjAABEAJYdAABMAJaZAABkAJclAAFoAAGeAJfZAABkAJllAJijAACqAJkdAABMAABsAAE-AJodAABMAJ6hAJrZAABkAJzjAJyRAJvnAABEAJxlAABqAABCAAAwAJ5RAJ4nAJ3lAABiAAAuAABsAAAwAADiAJ9dAABMAKDbAKCRAKBXAAB-AAAAAACIAACEAK4FAKNDAKIhAAFwAKKXAACWAKMdAABMAADsAKPdAABMAKnbAKURAKTVAAAqAAASAKelAKXjAACqAKdVAKaZAABkAKcnAAFoAABsAAASAKmnAKlVAKiZAABkAKkjAABEAAGeAAASAAE-AK3RAK2VAKrZAABkAKxjAKunAABEAKwlAABqAABCAK1nAK0rAAGSAAEiAABsAAASAAAwALAVAK_RAK8bAAAqAK-dAABMAACKAAAeALKXALJhALEdAABMALIbALHRAAB-AAAeAACKAAC4AAAcANLXALOTAAB0AMUFALRDAACWAL9bALURAAB-ALonALfBALYdAAAsALalAAFoALeZALdjAAAyAABGAAGcALhdAABMALnZALkjAABSALmlAAFoAABGAAGcAL8jALzhALsBAAHWALylALvZAAAuALxdAABMAAGcAAE-AL7VAL2dAABMAL6ZAL5lAAAuAAE-AADIAAE0AAFgAL_dAABMAMLjAMKZAMDnAABSAMJhAMIRAMHlAADCAABCAAAwAADiAAAmAMTnAMSrAMRRAMQlAAEIAABGAAAwAAEeAABIAMwbAMXRAAB-AMvBAMmnAMbDAAACAMlVAMedAABMAMkZAMhjAABSAMjlAAFoAABGAAGcAACIAModAABMAMujAMtZAMslAAAuAAE-AAGcAAFgAAAeANIBAMzdAABMANHZAM-jAM3nAABSAM9hAM8RAM7lAADCAABCAAAwAADiANGnANFrANCVAAGSANEDAAACAACEAAEeAABIAAAmANKdAABMAACKAOfRANubANPTAAFkANRVAAAqANpFANcnANZhANWBAAHWANYDAAFwAAASANbdAABMAADsANkhANfBAAHWANjjANiDAAFwAAASAACyANojANndAABMAADsAACyANtBANsDAAACAAAAAAAcANwdAABMAOehAOLFAN-jAN1DAAFwAN9TAN8ZAN5nAABSAN7lAAFmAABCAAAmAAD0AOKnAOJrAOCDAAE6AOEBAAF8AOITAOHlAAE-AABGAAD0AAEeAABIAOdBAOUjAORVAOQTAAAQAAD0AOTDAAACAAAAAOcnAOZVAOYlAABiAABGAObDAAACAAAAAABIAACKAADiAAB6AVOJARtHAOkbAACGARATAPhdAOoZAABkAOqXAACOAOsVAAH0APIDAO7lAOwnAAHyAOyBAABQAO6FAO1rAAEMAO3hAAFwAO5jAABGAAD6AAAIAPHjAO-rAAEOAPGRAPBBAABQAPFFAPEhAAFwAAHQAAAIAAEIAAAuAPWlAPVFAPMnAAHyAPUBAPPrAAEMAPRhAAD-APTjAABGAAD6AABYAAAAAPgFAPfBAPcrAPbjAAEOAAAuAPehAAD-AAHQAABYAAAAAQDRAPkVAAAiAPwDAPtFAPoXAACCAPqrAAE6APshAAFwAADkAPvBAAF6AAAIAQChAPzXAACCAP5jAP2lAABGAP4nAAFgAABCAQBFAP8ZAABkAQAlAP_nAAE-AABsAAAuAAAAAADkAQ_hAQkFAQHDAAFwAQXVAQKZAABkAQMBAAC4AQSlAQPjAABGAQRnAAC0AABsAQWjAQVnAACsAABCAAAuAQflAQajAABGAQeBAQdXAAAgAADcAACaAQjXAQiBAAAgAACaAADcAQyVAQnZAABkAQtlAQqjAABGAQsnAAC0AABsAQxjAQwnAACsAABCAAAuAQ-BAQ9DAQ6lAQ3jAABGAQ5XAAAaAADcAQ8XAAAaAADcAACiAAAIAADkARsXARDRAACCARbFARGDAACWARadARJBAAAsARZVARSlARNjAABGARPZAABkARRnAAHyAAFYARUZAABkARYjARXnAAGaAAE-AAAuAAASAAAwARrBARqdARfZAABkARljARilAABGARknAAGaAAE-ARplARonAAHyAAFYAAAuAAAwAAAIAAByATfXASoFARxDAACWASNdAR0TAACOAR2RAACCAR4BAAAsASMVASDlAR8bAACGASCZAR_jAAC2ASBnAAHyAABEAAAWASLjASGbAACGASKZASJnAABsAAE-AAAWAAA2AAASASPRAACCASlTASSBAAAgASkhASVbAACGASdjAScZASZlAAC2ASbnAAGUAABCAAAYASjlASinAShVAAC0AACaAABEAAA4AADkASnbAACGAAAwATeBATBdASsTAACOASuRAACCAS4lASxbAACGAS3ZAS0jAAC2AS2rAAEMAAEeAAAWAS6bAACGATAjAS_ZAS-nAABsAAE-AAAWAAA2ATDRAACCATFbAACGATdTATUjATJDAAAaATThATSZATRVATOnAACmATQlAAC2AABCAACiAAAYAADkATclATbnATYDAAAaATaVAAC0AACiAABEAAA4AAAwAAAIAVNTATibAACGAUeRAUBBATmDAAF6AToVAAAiAUAFATrrAAH2AT_jAT6ZATvnAAFiAT1dATylAAC2AT0hAAD-AAHQAT5hAT4lAAC2AABCAADkAT-dAT9hAAD-AADIAAAYAAEeAAAAAUdFAUEVAAAiAUIhAUHDAAFwAABYAUcZAUVjAUMlAAC2AUUDAUTdAUQnAABsAUSrAAE6AAHQAADkAABYAUbdAUaDAUZrAAE6AAEeAABYAADkAADIAAAIAVMdAU5lAUsBAUjnAAHyAUlDAABQAUrhAUoFAAD-AUqVAAH0AAAAAADeAU4FAUvVAAH0AU3hAUyrAAEMAU2jAU1ZAAC2AAE4AAEeAADeAAAIAVLjAVKhAVDFAU-VAAH0AVABAAD-AVCDAAFwAABYAVJBAVGVAAH0AVIDAABQAAAAAAAIAADeAADEAADcAAByAX-XAWrFAWghAVTDAACWAV7TAVWdAACOAV6bAVZRAAB-AVbBAAAgAVplAVijAVfZAAAuAVhHAACqAAAYAVknAAGMAVoHAVnZAABkAABsAABEAV1jAVuZAVtnAAGUAACoAV0HAVzVAVynAACsAACoAABKAAAYAV5HAV4ZAABkAACuAABGAACeAWfRAV-bAAB-AWedAWBBAAAsAWRjAWIZAWFlAADCAWHnAABsAACoAWQHAWLnAAGaAWPVAWOlAABqAACoAAASAAAmAWZHAWUZAABkAWYlAWXrAAEIAAEiAAAuAWdlAWcrAAEIAAEeAABGAACeAAAKAWqdAWjTAACOAWpVAWobAWnRAAAqAAAKAADiAAAOAADkAX9BAXWdAWvTAACOAXVRAWybAAB-AXUhAXHjAW6ZAW3nAABsAW5lAADCAACoAXGHAW9nAAGaAXFlAXArAAEIAXCDAABQAXEVAABqAAD4AACoAAAmAXPHAXKZAABkAXOrAXNlAAEIAAAuAAEiAXTrAXSlAAEIAABGAAEeAADiAAAKAX8bAXZRAAB-AX7TAX6hAXtjAXiZAXfnAAGUAXhlAAAuAACoAXkDAAAaAXsHAXnlAACqAXrVAXqnAACsAACoAACIAAAYAX1lAXwnAAGMAX0HAXzZAABkAABsAABEAX5HAX4ZAABkAACuAABGAADkAAAKAACeAAAIAZyRAZxTAYobAYDVAAAqAYZDAYGBAAFEAYYFAYTHAYOjAYLlAACqAYNnAAFaAACoAYQhAAFwAYSdAAAwAADkAYVdAAAwAYXhAAFwAADkAAAIAYnFAYmBAYhnAYedAAAwAYghAAFcAADkAYjdAAAwAYlhAAFcAADkAABYAAAAAZwdAZVHAYsVAAH0AZEDAYvZAABkAY7jAYynAAGaAY4FAY1rAAEOAY3hAAFwAADiAY6BAABQAAAIAZDhAY-FAAFwAZCnAZBBAABQAAAIAAHKAADiAZUhAZTFAZMnAZJjAAGaAZLBAAD-AABYAZOZAABkAZSjAZRBAAD-AABYAAHKAAAAAADiAZvhAZqjAZpZAZanAABsAZiFAZdVAAH0AZfDAAFwAZhBAAD-AABYAZoBAZlVAAH0AZnDAABQAAAAAAAIAAAmAZunAZtrAAEGAAEeAABEAADiAACeAAByAAB6A9nVApEDAcnFAaEBAZ5XAAAAAZ7hAAC8AZ9TAAASAaBbAaAdAABQAADsAaDdAABQAADsAaGXAAAAAaIhAAC8AaKrAAD4AbWbAaNRAAAqAaxdAagJAaflAaSLAACeAaUTAAH0AaaZAaXHAAAmAaZPAAFIAAByAaeHAadjAABGAAD6AAGOAAEIAawlAajTAAH0AavLAaqZAanHAAAYAapPAADqAAB6AauHAatjAAA4AAD6AAE2AAAKAAEIAbBZAbAlAa7JAa2HAAAmAa6nAa5TAACkAADsAAEGAa_TAa-nAACkAAEGAADsAAEIAbVjAbQHAbPlAbGJAABGAbKLAbJTAADYAADsAbOTAbNnAACkAAEGAAAKAAEIAbUJAbTPAAFIAADIAAE2AAD6AcmRAb9JAbqdAbhZAbcTAAH0AbeLAAFSAbgPAACIAAByAbjLAAFSAblTAAH0AbpjAboPAACIAAByAAD6Ab8lAb1ZAb0TAbvjAABAAbxHAAA6AbznAAE-AAEGAADsAb7nAb4LAACoAb6PAACIAADkAAEGAAHQAcTdAcKZAcBTAAH0AcJLAcEHAAAYAcIjAcHlAABAAAHQAAD8AAHUAcSjAcPLAcOPAADqAADiAcRTAAH0AAHUAAD6AclLAcejAcdTAcclAcZHAAA2AcbZAABAAAAmAAHQAADsAckHAcjZAciTAADaAADsAAD6AAD8AACeAADeAgfBAcqTAAASAeaRAdjLAcuJAABKAcwbAAAqAc4PAczhAAFqAc1XAABYAc3dAABQAADsAdOZAc7HAABeAdFjAc-dAABQAdEhAdBlAABAAdDnAABUAABCAADiAdHdAABQAdNhAdMlAdLnAABgAABIAABGAADiAdajAdZHAdSlAABmAdUdAABQAdYhAdXnAABEAABCAADiAAAmAdihAdddAABQAdhlAdgnAABgAABsAAAuAADiAdlbAAAqAeXJAeQXAdpPAAAkAd9lAd0HAdtZAAA6AdvdAABQAdxjAABGAdznAABgAABsAd2dAABQAd8ZAd5jAABAAd7nAABgAABEAAAYAd_dAABQAeHHAeCZAAA6AeGjAeFnAAEyAABCAAAuAePjAeOhAeNZAeMnAABUAABCAAAYAADkAAA4AeUhAeTPAAE0AAByAeWdAABQAADsAeZdAABQAACeAfQLAejPAeehAAFqAegXAABYAeidAABQAADsAfNbAemJAACSAe6HAepZAABeAexlAesdAABQAeujAAGYAewnAAFQAABsAe5XAe0dAABQAe4jAe3nAABEAAE-AAGeAAB6AfElAe9nAAFQAfDjAfAZAAAuAfCdAABQAAGcAAFgAfMjAfJZAfInAABUAAE-AfLdAABQAAGcAABGAfPdAABQAAAwAfSdAABQAgebAgdJAf6jAfpPAfgHAfZlAABGAfbZAAAmAfdhAADiAffXAACAAADsAfoZAfjlAAAuAflhAADiAfnXAACAAADsAAAYAf5hAfwlAftHAABGAfvZAAAuAAAYAf0HAfznAAGyAAE-Af4ZAf3nAABUAAE-AAAYAADkAgMhAgHlAf-PAADiAgEHAgBZAAAmAgDnAAFQAABsAgGnAAFQAABEAgLHAgKZAAAmAAGeAAA2AgWZAgPHAAAmAgVPAgUnAgTXAACAAADsAABEAADkAgcXAgbnAgaPAACAAADkAABsAADsAAAKAAAwAlbPAkYXAhzTAgkLAAAMAhKbAgnRAAAqAgpdAACOAhJhAgsJAACAAg6HAgvZAABaAg1lAgyjAACwAg0nAACkAABsAg5jAg4nAACyAACoAACuAhCnAg9lAACkAhBjAhAZAACmAAAYAABGAhIjAhHZAhGlAAAuAACoAAAYAABEAAD-AhMdAACOAhyJAhPRAAAkAhhnAhaHAhTjAACyAhZhAhWZAABaAhYlAAFKAAAuAAD-AhclAAFOAhgjAhfZAACmAAAYAAA4AhxhAhqHAhlZAABaAhpjAholAABGAABCAABsAhwjAhvZAhulAAF0AABCAAAYAABEAAD-AACeAjDRAh2bAAAqAh4JAAAkAielAiNHAh8jAABoAiELAh_dAABOAiBZAABaAiDnAABcAABsAiMhAiHZAABaAiLnAiKdAAC6AACeAAHKAAHIAiXLAiQdAABOAiSnAABcAiWjAiVZAABAAAAmAABIAidZAiajAABAAicrAAEIAAHqAAAmAiuLAihdAABOAitnAioHAilZAABaAinjAABEAAAuAisjAirZAABWAAAmAABGAABCAjChAi5HAiyZAABaAi4nAi3dAi2jAADGAAAuAACeAACoAjBjAjAdAi_nAi-ZAABsAAAmAACoAACeAABGAAHIAjxbAjGJAACAAjwLAjJdAABOAjdHAjUjAjThAjOlAACwAjQZAABaAjSnAABEAAE-AAD-AjWZAABaAjcnAjbhAjalAAFsAAGeAAD-AABsAjnnAjmZAjhjAABWAjlhAjklAAFsAABGAAD-AAGcAjvjAjuhAjtZAjslAAAuAAE-AAGcAAD-AAFgAAAKAkXdAj0LAABOAkWhAkFZAj4HAABaAkAjAj7nAABsAj_JAj-lAAF0AAE-AAAKAkEnAkDrAAEGAAHqAABEAkPjAkOHAkJnAADGAkNJAkMlAABGAAE-AAAKAAAWAkVnAkUHAkTrAAEGAAHuAAAWAAFYAAFcAAAwAlMhAlLTAkcLAAAOAkkRAkfbAAAqAkhJAAE0AkjdAAH0AACeAk6nAkndAAH0Ak5JAkqlAAFKAkyZAktjAACmAkvHAADIAkxbAADiAAA4Ak4HAk3jAk2rAAEeAAEIAAEaAAAYAAHGAlKJAk9bAADiAlFjAlElAlBHAABGAlDZAAF0AAGCAADAAlJZAlIHAADIAABEAAEoAAHGAAAgAlaTAlRRAlQdAAH0AAD-AlXnAlWbAlVdAAH0AAD-AADeAlZdAAH0AAD-AAAgAm7bAleRAAAqAm6LAmNnAl8JAljdAACeAlllAACoAlvZAlojAAHKAlqHAAAmAluXAltrAAHOAAEeAADEAl7hAlyrAAHOAl6XAl1TAACUAl5HAl4jAABEAAGeAADQAAEIAAD-AmMTAl_dAAH0AmBlAACkAmHZAmEjAACmAmGHAADaAABGAmLjAmKHAABEAADQAAEUAAAeAmpTAmQdAAH0AmohAmdHAmUZAADaAmYlAmXjAADYAABsAmcXAmbJAACUAADUAADAAmnjAmilAmhZAAAuAADQAmmXAmlJAACUAADUAADAAADMAAD-Am5JAmsdAACeAm4hAm3lAmyjAmxrAAHQAAF8Am2HAm1ZAAAmAABsAADMAAE-AAD-AAAeAAAIAoVdAm-TAAH0AnqRAnpLAnCJAAFSAnWnAnNZAnGjAABsAnIHAAAYAnMhAnLrAAEGAAEeAADiAnVhAnUHAnRjAABEAnTrAAEGAAEiAAAmAADiAneZAndlAnajAABAAncHAAAYAADMAADUAnojAnnhAnmXAnllAnkrAAEIAAF8AADUAAAgAADiAAEqAAAIAoUJAoTXAoCZAn5nAn4LAnxjAABsAn3hAn0HAAAYAn2rAAEGAAEeAAFcAAAIAoBlAoALAn9jAACuAn_HAAAYAADMAAAIAAE-AoSHAoLjAoGlAABGAoKnAoJLAABEAAAIAAE-AoRnAoQhAoPrAAEGAAHuAAFcAAFYAAFAAAAgAAAeApDJApChAozZAoyLAonjAogTAodnAACmAoflAADgAABCAomRAojlAABAAolnAADwAABCAAAwAotHAoqTAADaAosRAAA6AAAwAoxnAowlAACoAADoAADMAAAIApBHAo8nAo7LAo4jAABEAo6lAACoAAAuAAAIApAjAo_lAABGAABCAABsAADQAAD-AACKAwkTArxXAqePApJLAAAMAp1bApMRAAAqApOdAACOAp0BApRFAAAcApjnApUlAACkApcHApXZAABaApZjAACyApbJAACAAACuApiZApfjAACmAphJAACAAABGAAAYAprHApmZAABaApqjApprAAEeAAGEAABsApzjApyZApvJAACAApxlAAAuAACoAAAYAABEAAACAp3dAACOAqdJAp6RAAAkAqcBAp9FAAAcAqNnAqGHAqBjAACyAqDZAABaAqFlAAFOAAAuAqIlAAFOAqMjAqLZAACmAAAYAAA4AqVHAqQZAABaAqUjAqTlAABGAABCAABsAqbjAqaZAqZlAAG-AABCAAAYAABEAAACAACeArwFAqhBAAAcAqjdAACOArNbArMLAqnRAAAqAq5nAqqJAACUAqyHAqtjAABEAqvZAADaAqxlAACkAAEQAq4ZAq1jAACmAq3lAACkAABGAADOArDHAq8JAACUAq-ZAADaArCjArBlAADYAADSAABsArLjArKZArHJAACUArJlAAAuAADSAADOAADKAAACArvJAruLArfnArYZArTjAACmArVHAADaArXlAACoAADmAreHArblAACoArdjAABEAAAuAADOArnHAriZAADaArmlArljAABGAABsAABCArtjArsZArrlAADgAABCAADOAADKAAACAACcAAAUAtTRAr0bAAAqAs2JAr3LAAAKAs1BAsEFAr7hAAC4Ar9dAAH0AsBnAsAPAAAeAADkAsDrAAFMAAEGAscnAsPjAsIZAACmAsKHAAFgAsOhAsNPAAE0AAAUAAEWAsVHAsSZAAA6AsUlAAE-AAAuAsZhAsYPAAE0AAAUAsblAAE-AAGWAsedAAH0AsohAsjjAsiPAAE0AAAUAsnHAsmZAAA6AABsAABEAs0lAsvZAssHAAA6AsujAABAAABEAszHAsyjAABGAABsAAAYAABCAAACAs4dAAH0AtSBAtRLAtMFAs9hAAC4As_rAAFMAtHjAtGnAtDHAABEAtFZAACmAAAmAAEGAtLHAtKZAADaAAD6AAD8AtQhAtPPAAAOAAAUAAEcAACeAACcAvDFAtiBAtXhAAC4AtZrAAFMAthbAtcdAAH0AtgnAtflAACkAAEIAAEGAADeAvCLAuDPAtmhAAAOAtodAAH0At4lAt3bAtsnAACkAtyZAtvjAAAuAtxHAADaAADKAt2HAt1jAADYAABsAADOAADeAt-jAt9nAt8rAAEgAAEIAAC6AuCZAuBHAADaAAEKAADCAulnAukJAuVbAuIlAACkAuOZAuLjAACmAuNHAAAmAADEAuQdAACeAuUjAuTHAABEAADOAAESAudZAuYjAACmAuaHAADaAuclAACoAADEAujHAuglAACoAuijAABEAAAuAAE4AAB6AvBlAu2HAuvbAuqjAADYAusZAADaAuudAAH0AABsAu1JAuyZAADaAu0jAABGAAEmAAB6Au8ZAu7jAu6JAADgAAB6AADKAvAbAu_dAAH0AADOAAE4AAC-AAACAwjPAvyhAvHLAAAOAvxJAviHAvLbAADiAvbnAvWjAvPZAACmAvRdAADGAvTlAABGAvVrAAEeAAEIAvYlAAFKAvaZAADIAAAuAvdZAADIAvhjAvgrAAEeAAGEAAHgAvsjAvpZAvmnAACmAvorAAD6AAGEAvrbAADiAAGAAvwnAvvlAAFKAAEYAABEAAEwAwibAwJnAwAZAv3jAACmAv5lAACkAv_HAv8LAADaAv-JAAAmAAEwAAEYAwIHAwDlAACkAwHjAwGrAAEeAAEIAADCAAEWAwdrAwcJAwNdAAG0AwXZAwQjAAEiAwSHAAAmAwWBAwVLAAEgAABEAADKAwbjAwaHAAEeAAEWAABsAAEwAwhBAwgdAAH0AAEGAAF8AADeAAAUA2GRA0pXAwobAAAqAx0JAwrPAAAkAxzFAxOBAwvLAAA-Aw_lAwynAAA8Aw0dAAAsAw6HAw3ZAAA6Aw5jAABGAABsAw-jAw9ZAABAAAAYAABEAxBdAAAsAxNnAxIZAxFjAAAyAxHHAAA6AAA4AxMHAxLjAAEsAAAuAAAYAABCAxyLAxhnAxYZAxTjAADwAxVHAAA6AxXrAAHEAAEeAxalAACoAxgjAxdHAABEAxfdAAFSAADOAAAuAxjdAAFSAxrHAxqlAxnZAAA6AxprAAEIAAG2AABCAxxjAxwZAxvlAABAAABCAADOAADKAAACAAAUAzOlAypBAyMFAx5nAAA8Ax7dAAAsAyFjAyCHAx_PAABoAyBLAAD2AACeAyEZAABAAAAmAyLHAyKZAyJLAADyAACeAABsAABIAyoPAyhHAyQjAABoAyYLAyTdAABOAyVZAABaAyXnAABcAABsAyaZAABaAygnAyfhAyedAAC6AACeAAEcAAHKAynZAykjAABAAymrAAEIAAHoAAAmAAAUAy3PAyyHAytjAABoAyxLAywdAABOAACcAAACAy2LAy1dAABOAACcAAACAzNFAzMdAzDZAy8jAABAAy-rAAEIAzCHAzBLAAAYAAACAAEeAzFrAAEIAzLjAzKhAzJnAAC6AAG2AADiAAEiAACcAAAUA0KBAzjFAzSdAAAsAziLAzbHAzWZAADyAzajAzZnAABEAABCAAAuAzhjAzgnAzfZAAAyAAAmAABCAABGAACeA0JhA0CjA0BPAz0LAzpdAABOAzvHAzsZAABaAzunAABEAABCAzzZAzynAABWAABCAAAmA0AnAz7HAz4ZAABaAz6dAADGAACeAz_ZAz-dAABsAACeAAAmAACoAAAUA0IHA0HZA0GPAABaAAAUAAAuAABGAAEcA0onA0ndA0chA0bLA0QPAABOA0WjA0TZAABsA0VHAABEAAAmA0aHA0ZZAAAYAAAuAABGAAACA0iHA0hLA0gPAABOAADiAAACA0mjA0lZAABsAAAmAABGAACcAADSA1TLA04JA0tdAAFSA03hA0wbAAAqA0yPAAE0A02BA01FAADuAAAUAAG4AADsA06bAAAqA1MBA1FFA1ChA0_dAAD-A1BPAAAIAAD0A1EPAAAIAADiA1LhA1KdA1JPAADkAAAUAAGsAAEcA1SdA1RhA1QPAADkAAG4AAGGAACcA2FFA2EBA1fhA1ePA1ZJAAE0A1bbAAAqA1ddAAD-AACeAAByA1hbAAAqA2DJA1yHA1xPA1slA1njAABGA1pZAAA6A1rnAADUAAGUA1wnA1vrAAF8AAHQAAGMAAByA2CZA17lA16PA13nAADUA15jAABAAABEAAByA2BdA2AnA1_jAABsAAGQAAGMAADsAAGOAAHUAAACAAHMA6kXA5JBA3aFA2LdAAAsA3ZbA2wnA2fLA2QJAAA0A2YHA2TjAABEA2VZAADyA2XlAAGuAAGeA2alAAGuA2eZA2djAAAyAABGAAGcA2vJA2iPAACAA2ojA2lZAAAyA2nHAAGwAAAYA2qlAAGuA2uHA2tZAAAmAAGeAAA2AAAKA3CLA2zJAAA0A27HA22ZAADyA26jA25lAAHmAAE-AABsA3BjA3AZA2_lAAAuAAE-AAGcAAFgA3YJA3FPAACAA3PHA3OlA3NhA3KjAABGA3MZAAAmAABsAADkAAE-A3XjA3WhA3VZA3UlAAAuAAE-AAAYAADkAABEAAAKAAAwA4MbA4LPA3eJAACAA32HA31LA3idAABOA3sjA3rhA3mlAACwA3oZAABaA3qnAABEAAE-AAGmA3uZAABaA30hA3zlA3ynAAFsAABsAAGeAAGmAAAKA4KLA35dAABOA4JZA4CjA4BhA3-lAAAuA4AnAABWAAE-AAGmA4IlA4HhA4GnAAFsAAFgAAGmAABGAAGcAAAKAAAUA4SLA4RdA4QPAABOAAAUAAAwA5IJA4tjA4shA4hZA4gPA4ZHAABaA4blAAF0A4fnA4edAABsAAAwAAE-AAAUA4rHA4qPA4pdA4mnAADGA4olAABGAAE-AAAwAAAUAAAWAAHwA49ZA4yHA4xPAABaAAAUA48lA47rA46dA45hA44nAAEGAABEAAHwAAAwAAHoAAA2A5HHA5GnA5FhA5EdA5DrAAEGAAHsAAAwAAHwAAFYAAAWAAAKA6jJA54bA5NPAACAA53LA5inA5RdAACeA5bHA5UjAABEA5WrAAHOA5YZAAAmA5alAACoAAGeA5hZA5erAAHOA5gjAAHKAAEeAADOA5uHA5ldAACeA5trA5slA5pjAABGA5rZAAAmAABsAAE-AAG2A52jA5zZA5ylAAAuAAE-A51dAACeAADOAADKAAACA6iLA6hdA58PAABOA6QnA6HZA6AjAABsA6GhA6DHAAAYA6FrAAEGAAEeAAFeA6PHA6OhA6LjAABEA6NlAACoAAAuAAFeAAFGA6gFA6ZZA6UHAAAYA6YjA6XlAACuAAE-AADKA6fjA6eHA6dlAABGAAE-AAFGAAFYAAAUAAAwAAACAAF6A8SFA7VBA66hA6xPA6qLAAAIA6wJA6tbAADiA6vdAAD-AAAwAAAKA65LA62bA61JAAHIAAB6A64dAAD-AAAwAAByA7UbA7TdA7CJA6_LAACeA7BPAACKAAByA7SLA7PHA7IjA7HPAAAIAAB6A7KZAAAYA7OlA7NnAABCAAGUAADCA7RPAAAIAAB6AAAKAADsAADeA8RJA7ybA7xLA7onA7bdAACeA7dlAACoA7hjA7grAAHOAAEIA7nZA7mhA7lPAADiAAG4AADsAAGeA7wlA7rdAACeA7vhA7uPAADiAAG4AADsAAE-AAACA8IlA8HPA8GhA79HA74jAABGA78LA77dAADkAAAwAAACA8FZA8AjAAF0A8ELA8DdAADkAAAwAAACAAFGAADeAAG4A8QhA8PPA8OdA8NLAADkAAACAAAwAAG4AADeAAF6A9mBA9lJA9AbA8_LA8slA8ZnAACoA8jjA8cHAABGA8eZAAAuA8ihA8hPAADiAAAUAAEWA8rHA8mZAAAmA8qhA8pPAADiAAAUAAGUAAECA80HA8znA8wdAACeA8yrAAHOAAEIAAE-A8-jA83dAACeA89hA88rA87nAAHOAAE-AAEIAADsAAEYAAHMA9kLA9VlA9MHA9LdA9GjAABGA9KhA9JPAADkAAAUAADeAAAwA9UZA9TdA9QjAACuA9SnAACoAAECAAAwAAGAA9jhA9cHA9bdA9aPAADkAAAUAAAwA9ijA9hdA9gPAADkAAAUAAAwAAEYAADeAAHMAAEwAAAgBBlXA_uTA-vRA9sbAAB-A-qhA9vdAACOA-NLA9yJAAAKA-GBA91FAAAgA93DAAAaA97HA96PAAByAAAUA-BjA-AZA9_PAAByAAAUAAAmA-FrA-ElAAEIAABGAAD4A-MDA-JFAACWA-LPAAByAACKAACcA-pJA-UFA-RDAACWA-TBAAAgAAACA-cHA-XPAAB6A-bDA-aBAAAaAAAIAAAUA-kjA-jZA-gnAAGUA-irAAD6AAGSAAAYA-onA-nlAAE-AAA4AABEAACeA-uJA-tPAAB6AAAGAAGKA_PDA-yBAAAaA_EhA-1dAACOA-3FAACWA-_bA--JA-7LAACUA-9PAACAAAAIAAAiA_DLA_CPAAByAACYAACgA_OPA_HLAAByA_NJA_KbAACAA_MdAACOAACgAAAiAAAGA_fLA_SPAAByA_ehA_dJA_WbAACUA_YdAACOA_cBA_bFAAAgAAAUAACaAAAiAAAGA_tBA_iFAAAgA_shA_ldAACOA_rbA_qJA_pPAACAAAAUAAAiAACgAAC8AAACBBkLBAvPBAaBA_zFAAAIBAPJA_2bAACAA_4DAAB4BAIHA_7ZAABaBADjA_-lAABGBAAdAABOBACnAABEAABCBAFdAABOBAHRAAB6AAAwBAOhBALdAABOBANRAAB6AAAwAAC8BARdAABOBAZbBAWHBAVRAAB-AAAiBAYRAAB-AAAiAAB8BAiJBAdbAACABAfdAABOBAhRAAB6AAAwBAuDBAldAABOBAtbBAoFAACWBAshBArRAAB-AAAiAAC4AAB8AAASBBFFBBCBBA5JBA0bAAA0BA2dAAAsBA4RAAHGAAAwBBBhBA8dAAAsBBAbBA_RAAB-AAAiAAB8AAAGBBEDAACWAAASBBjBBBYJBBXDBBKbAACSBBSHBBNZAABeBBPRAACQBBRdAABQAAAwBBUdAABQBBWRAACQAAAwAAAUBBihBBhRBBcbAAB-BBgdBBfDAABQAAAUAAB8AAAiAAAGAACMAAAQBLlPBH-FBDdhBCiBBBrLAAAIBCHnBBudAAD-BB4bBBxJAADiBBzlAAHiBB3RBB2TAAFcAAAQAAAiBCGJBCBZBB8jAAHcBCARBB_TAAAeAAAQAACgBCFTBCERAAAeAACgAAAQAACeBCZJBCKbAADiBCMdAAD-BCYRBCVHBCQZAADIBCUjBCTrAAEeAAGSAABsBCXTAAAeAAAQAACgBChRBCcdAAD-BCgbBCfTAAFcAAAQAACeAAAiBCkDAAFwBDcLBCvJBCobAADiBCqdAADkBCuRBCtTAAAKAAASAACaBCxdAADkBDbbBDIlBC_HBC2jAAFuBC-RBC9TBC6ZAAAWBC8nAAE-AABsAAASAAAiBDHTBDCnAAFsBDGjBDFZAAAuAADOAADKAAASBDaRBDRHBDMZAADIBDQjBDPnAABEAADSAAEQBDZjBDYTBDXZBDWnAAFYAADSAADOAAASAABGAAAiAACcAAACBGLJBEgLBEVbBDidAACeBD6nBDlBAAAIBDzZBDojAAHKBDqDAAFIBDyTBDtRAAAKBDvlAACoBDxHAAAmAABqAAASBD5HBD2jAABEBD4rAAHOAAD6AAGoBEKZBD9DAAFIBEJTBEARAAAKBEIlBEDjAAAuBEFBAAAIBEHHAAAmAADKAAC6AADsBEUTBENRAAAKBETjBESrBERHAAEeAAGoAAEGAABsAADsBEfRBEYTAAAKBEedBEbBAAAIBEdDAADqAAASAADsAADeBFUHBFBbBE-BBExnBEmjAADMBEoDAAFIBEwTBErRAAAeBEtZAAAmBEvlAADUAADCAAAQBEzdAACKBE9rBE8TBE3RAAAeBE5ZAAAmBE7jAAEeAABsAAAQAAEGBFADAAFIAAACBFTRBFSTBFFBAAAeBFJrBFIDAAE6AAACBFRnBFMjAAFgBFQZBFPDAAE8AAACAAD6AAGSAAAQAADeBGKTBFvRBFYBAAAeBFuZBFpnBFgbBFdjAAFYBFfDAAFIAAACBFoDBFjjAAHABFllAAE-BFnrAAE6AAHQAAACBFtDBFsrAAE6AAGSAAACAAGoBF9lBF8bBF7ZBF4nBF1BAADUBF3DAAFIAAACBF6jAAAuAABEAAGoAADeBGJbBGInBGHZBGGjBGDBAAEqBGFDAAFIAAACAABqAAGoAABiAADeAAAQBH9bBH8RBHzTBG0BBGhHBGSZAAFABGanBGVjAADMBGXDAAFEBGZrAAF8AAD6BGcdAAAwBGgrBGfjAAEeAABsAAEGBGpnBGoZBGljAAFYBGnlAAE-AABGAAGoBGrLAAAIBGtdAAAwBGzZBGyrBGxjAAHuAABEAAEGAAAYBHaZBHHnBG4jAAFYBG6dAAAwBHADBG9HAAE8BG_lAAE-AABGBHGLBHDHAAAWBHFlAAE-AABGAAACBHVLBHKHAAAWBHMdAAAwBHQDBHPrAAE6AAEGBHUjBHTlAAAuAADSAADKBHZDBHYrAAE6AAGSAAACBHyHBHrnBHijBHfLAABEBHhDAAHCAAACBHkdAAAwBHmlAAE-BHqDBHprAAE6AAD6AAEQBHtdAAAwBHxrBHwjAAEeAABsAAEGAAGoBH7LBH6dBH3BAAAIBH5DAADqAAASAADsAAAQAAAiAAGKBJ-BBJ9DBIsLBIDhAAFyBIjbBIGJAACSBIcHBIJdAABQBITjBIMnAABEBIOlAAGYBISRBIRTAAFEAAC0AAAiBIVZAABeBIbnBIaRBIZTAAFEAADsAAAiAABsBIiRBIfTAAFEBIhdAABQAADsAAAiBIrJBIqRBInTAAAKBIpdAABQAADsAADeAAGKBJ8TBJRRBIwbAAFEBJOJBJBHBI0ZAAG8BI6jBI3rAAEeBI5nAAFgAAGSBI8rAAG6BJAnBI_lAAE-AAAuAAGSBJDdAABQBJLnBJKZBJHjAABUBJJlAAE-AAA4AAAYBJNrAAG6AAGSBJQdAABQAACeBJ7JBJ4bBJnlBJcjBJXHAABGBJZZAAAuBJbdAABQAAAYBJenAAFQBJghAADiBJmHBJjZAAAmBJldAABQAABsAABEBJ3nBJwjBJrHAAGyBJtZAABUBJvdAABQAAAYBJyhAADiBJ2ZBJ1HAAAmAABqAADCAABiBJ6dAABQAACgAAAiAAAQAAAABLkTBK3RBK2LBKthBKEJAAAKBKGdAADkBKYHBKXbBKQjBKLlAAA2BKNnAABEBKPrAAEeAAF8BKSZAAAWBKWlBKVnAAE-AABsAAGiAAGqBKsDBKrbBKilBKdnAAE-BKhZBKgjAAAuAAGkAAGgBKqjBKpZBKmnAAFYBKorAAD6AAF8AAGgAABGAAGqAAAABK1DBK0dBKxbAAAwBKzJAAAKAAGKAAD-AAAAAAF-BLjLBLKhBLBnBK8dAADkBLAbBK_JAADiAAAiAAAoBLJlBLIJBLFbAADiBLHdAADkAAAoAAAiAAA8BLiDBLTnBLSbBLRJBLQdAACeAAD-AAAiAADeBLhlBLgdBLfJBLajBLZbAACeAADeBLeZBLdHAAAYAAGkAAHcAAAiAAD-AAA8AAAAAAF-AAAcAAAEB9aNBZnVBVqXBLrPAAAEBPTFBNUBBLvTAAAcBMdRBLyLAAF-BMMhBL1DAAAABMFnBL4lAAA8BL6dAAD-BL8JAAAiBMCjBL_ZAAHcBMBHAAGkAAAYBMEbAADeAACeBMHbAADeBMJJAAAiBMLdAAD-AACeBMWnBMPlAAA8BMRJAAAiBMVbBMUdAAAoAADkAADiBMcdBMZbAAAoBMbJAAAiAADiAADkBMfLAAF-BMphBMiDAAAABMkdAAD-BMobBMnJAAGKAAAKAAAwBNTJBNSdBNBHBMuDAAAABMwbAAGqBM6lBMzjAABGBM1ZAAGgBM5nBM4rAAF8AAD6AAFYBNAnBM9ZAAGgBM_jAAGkAAAuAAE-BNDbAAGqBNLjBNKZBNHlAAGiBNJnAABsAAE-AAAWBNRlBNQnBNPrAAF8AAEeAABEAAA2AADkAAAKBNWDAAAABOoLBNZTAAAQBOFRBNcJAAAiBNgbBNfdAACgAABQBNylBNjnAABiBNrjBNqhBNnZAADCBNpHAABqAAAmAADiBNxHBNwZBNvdAAAYAABQAABUAAGyBN-jBN9nBN8hBN3HAABEBN7ZBN6dAABsAABQAAAmAADiAAFQBOEHBODZBOCdAAAYAABQAAAuAABGBOnbBOKJBOJdAACeAABQBOYHBOXdBOQnBOPrAAGSAAG6BOSZAAAYBOWjBOVlAAA4AAE-AABUAABQBOmZBOhjBOgrBOdnAAGSBOflAAAuAAE-AAG6BOlrBOknAAGSAAFgAAEeAAG8AAFEBPShBOzbBOsJAAGKBOuRAADeBOyTBOxdAADsAABQAAAKBPRJBO8HBO3RAAAiBO7TBO6dAADsAABQAAFEBPQdBPHjBPGZBPBnAABsBPDRAAAiBPFTAADsAAFEAABeBPPnBPOlBPLRAAAiBPNTAAC0AAFEAAGYAABEAABQAACSAAFyBT1hBRIJBPXbAAGKBPZRAAAiBPjTBPcLAAAQBPedAADsBPiBBPhDAAASAADqAAAIBQjBBP-ZBPnHAAGoBPvnBPudBPrrAAEGBPtjAABsAAEeAAAwBP5jBP4dBP3lBP0DAAEQBP2rAAD6AAE6AAE-AAAwBP9LBP8DAAACAAHCAABEBQSnBQFLBQCDAAACBQErAAGSAAE6BQRHBQQdBQNDBQKjAADKBQMlAADSAAAuBQPrAAEGAAE6AAAwAAAWBQijBQhdBQcDBQXLAAACBQbHBQalAABGAAE-AAAWBQgHBQflAABGAAE-AAE8AAAwAAFYBQ3HBQwnBQvLBQudBQpZAAAYBQrrAAEGBQtjAABEAAHuAAAwAAAIBQyZAAGoBQ2jBQ1lAABGAAE-AAFYBRHZBRAnBQ_dBQ8rAAEGBQ-jAABsAAEeAAAwBRGjBRFDBRErAAD6AAF8AAFEAADMAAFABS0LBSBHBRMTAAAQBRoRBRblBRQbAADeBRSnAABiBRUZAAGoBRWjAABqBRaBBRZDAAACAAFIAAEqBRdbAADeBRfZAAGoBRjnBRijAABEAAAuBRnBBRmDAAACAAFIAADUBSABBRrZAAGoBRxnBRuDAAACBRwrAAGSAAE6BR7bBR0DAAACBR6jBR5lBR4rAAHQAAE6AAE-AAHABR_jBR-DAAACAAFIAAFYAAAeBSVbBSERAADeBSGTAAAQBSUBBSRrBSKnAAGSBSQjBSNZAAD6BSPDAAACAAE8AAFgBSTDAAACAAE6AAAeBSZBBSYDAAACAAFIBSnnBSmdBSdrAAEGBSfTAAAQBSlRBSkZBSjjAABsAAEeAAAmAAAeAACKBSzjBSyDBSrTAAAQBSxRBSwZBSvlAADCAADUAAAmAAAeAAFIAADMBTAbBS3RAADeBS_TBS6dAADsBS-BBS9DAAASAADqAAAIAAAKBT0dBTdnBTOZBTFTAADsBTNRBTIjAABsBTKrAAEGBTMHAAGoAAEeAAAKBTcDBTRTAADsBTbRBTUlAAC6BTajBTZBBTYHAADKAAAmAAAIAAAuAAAKAAFIBTzBBTmZBThHAAGoBTljBTkrAAD6AAHOAABEBTyjBTxDBTqTAAASBTwRBTvlBTuHAABqAAAmAACoAAAKAAFIAAHKAAAIAACeBUxBBUwDBT5LAAACBUnJBUmdBT9bAACcBURlBUARAAAiBUKHBUDjAABGBUFTAAASBUHZAADOBUJnAADSAAFYBUQZBUNjAAEQBUPnAADSAABEAADIBUbHBUUTAAASBUanBUXjAADKBUZZAADOAAAuAAFsBUljBUeRAAAiBUgTAAASBUkZBUjnAABsAAE-AAAWAAFuAADkBUvbBUudBUrRAACaBUtTAAASAAAKAADkAADiAAFwBVpLBVOnBU9JBU2RAAAiBU8dBU5bAACeBU7TAAAQAAFcAAD-BVNbBVMdBVBRAACgBVFHBVETAAAQAAAeBVLZBVIjAABsBVKrAAGSAAEeAADIAAD-AADiBVodBVfbBVSJAACeBVYZBVVTAAAQBVXRAACgAAAeBVejBVbRAACgBVdTAAAQAAAeAAHcBVnJBVmlBVjRAAAiBVlTAAAQAAFcAAHiAADiAAD-AAAIBXiTBVtLAAAQBWjPBWOFBVxBAACMBV9JBV0hAAAGBV2RAAAiBV8bBV5dAAB8BV7DAAAUAABQAAB-BV_DAAAUBWNbBWGHBWFdBWERAAAwAACQAABQBWMZBWLRBWKdAAAwAABQAACQAABeAACSBWSBBWRDAAASAACWBWcJBWVhAAAGBWbdBWYbAAB8BWaRAAAiAAB-AAAsBWibBWhdBWgRAAAwAAHGAAAsAAA0BW5BBWyJBWnDAAASBWxdBWqbAAB8BWwFBWthAAC4BWvRAAAiAAB-AACWAABOBW4bBW3dBW2RAAAwAAB6AABOAACABXhFBXGJBXFdBW-bAAB8BXCHBXBRAAAiAAB-BXERAAAiAAB-AABOBXgbBXfDBXQHBXLhAAC8BXPdBXORAAAwAAB6AABOBXeZBXXjBXWdBXVRAAAwAAB6AABOBXdlBXcdBXbnAABCAABEAABOAABGAABaAAB4AACAAAAIBYiRBYDDBX0LBXnBAAACBXzFBXqhAAC8BXydBXtbAACgBXvJAAAiBXxPAAAUAACAAACOAAAgBYCPBX3hAAAGBX5JAAAiBYBbBYAdBX9BAACaBX_FAAAUAAAgAACOAACUAAByBYhBBYQhBYHPAAAGBYPLBYKJAAAiBYObBYNdAACgAACOAACAAAByBYgdBYfFBYYbBYVLAACgBYXPAACYAAByBYaJAAAiBYeLBYdPAAAIAACAAACUAACWAACOAAAaBZmbBYphBYmJAAGKBYoPAAAGAAB6BZldBZILBYtJAACeBZDFBY8HBY1jBYynAABEBY0lAAA4AAE-BY3ZAAAYBY7nBY6rAAGSAAD6AAGUBZCPBY_DAAAUBZBBAAAIAAAaAAB6BZHDBZGBAAACAAAgAACWBZkJBZRBBZMDAACcBZQFBZPPAACKAAByAACWBZjFBZiDBZfHBZajBZXrAAD4BZZlAABGAAEIBZcZAAAmBZePAAAUAAByBZhPAAAUAAByAAAaAAAgAAAKAACOAAB-BuLDBmsTBhLRBcuXBbBFBZuBAAAgBZwJAAEwBaWbBZzLAAHMBaDlBZ2hAADeBZ-HBZ5jAAEYBZ7dAAAwBZ9PAAAUAADkBaAdAAAwBaCPAAAUAADkBaNHBaGZAAGABaIdAAAwBaMjBaLnAAECAACoAACuBaPdAAAwBaVjBaShAADeBaUPAAAUAADkAABGBaYLAAHMBaslBalHBacjAAEYBakdBafhAADsBahrAAEIBajnAAE-AAHOAACeBannAAE-BardBaqrAAEIAAHOAACeBbAnBa3jBawHAAECBa2ZBazhAAGUBa1PAAAUAADiAAAmBa_HBa-ZBa7hAAEWBa9PAAAUAADiAAAuAABGAACoBb_BBbEJAAF6BbkbBbPlBbIhAADeBbKPAAG4BbMdAAAwBbOLAAACAADkBbRPAAG4BbThAADeBbdHBbWZAAFGBbcjBbZLAAACBbbdAAAwAADkAAF0BbjjBbgLAAACBbidAAAwAADkAABGBbmLAAACBbwnBbplAAE-BbvdBbshAADsBbuPAAG4AADiAACeBb-dBb9lBb6jBb1ZAAGeBb3hAADsBb5PAAG4AADiBb8rAAEIAAHOAACoAACeBcbhBcCbAADeBcEdAADsBcWJBcHLAAAKBcLHBcKPAAB6AAAIBcTjBcSZBcPlAADCBcRnAAGUAABCAAAYBcVPAAB6AAAIBcaLBcZPAAByAACKAACeBclPBceLAAByBcibBchdAAAwAAD-BckJAAB6AAHIBctLBcoJAAAKBcsbBcrdAAAwAAD-AADiAAAIBeKBBcxJAAF6BddbBc0LAAACBc2dAAAwBdcPBdJnBc6FAAAUBdCZBc9jAAFYBc_HAAFGBdBlAAE-AABGBdIHBdFjAADKBdHlAAE-AACuAAAYBdTZBdMHAAFGBdOhAAFeBdSjBdRlAAAuAACoAABEBdbjBdWhAAFeBdaHBdZrAAEeAAEGAAAYAABsAABOBeJPBdgLAAACBd2nBdrHBdkjAADKBdoZBdndAADOAACeBdqlAAE-AAAuBd1dBdurAAG2BdwlAAE-Bd0jBdzZAABsAAAmAABGAACeBeIdBd_HBd6ZAADOBd-rBd9jAAEeAAHKAAHOBeHjBeGrBeFZBeElAAGeAACoAAAmAAHOAABEAACeAACABf6FBfJbBfELBePJAAAKBerjBecZBeTHAAAWBeVnAAFYBeXhAAHwBeZdAAAwBebrAAHsAAEGBeoHBeflAAA2BehrAAHoBejdAAAwBelhAAHwBennAABEAAEGBeqPAAAUAABaBethAAHwBe5ZBewHAAAWBeyPAAAUBe0dAAAwBe4nBe3lAAE-AABGAADGBe7PAAAUBfDHBfClBe_nAAE-BfBdAAAwAABsAAF0AABaBfGdAAAwBfIPAAAUAABOBfLPAAAUBf5JBfiHBfPLAAAKBfhdBfSZAAGcBfajBfVlAABGBfXhAAGmBfZnAAFgAAFsBfchAAGmBfglBffnAAE-AABWAAAuAABOBfkLAAAKBf4dBfvjBfuZBfphAAGmBfrlAAGeBftnAABsAAFsAABaBfxhAAGmBf3lBf2ZBf1nAAE-AABEAABaAACwAABOAACABhKdBf9bAAAwBgnnBgWLBgBJAAAKBgVPBgMHBgFjAABEBgHhAADkBgJZAAAYBgLlAAE-AAAuBgOlAAE-BgQhAADkBgUjBgTZAABsAAAmAABGAACABgmJBgfHBgajAAFgBgcZAAGcBgelAAE-AAAuBglZBgijAABsBgklAAE-AAHmAADyAAA0Bg5LBgqJAAAKBg4PBgzjBgylBgvHAAA2BgxZAAGeAAAmAAGuBg3ZBg2HAAAYAAGwAAAyAACABhJJBhCHBhBlBg-ZAAGcBhAjAABGAAAyAAGuBhIjBhHZBhGlAAGeAAGuAADyAABEAAA0AAAsBipXBiALBhPFAAHMBhRBAAACBh3hBh2bBhVJAAHUBhnHBhYZAAGOBhglBhbdAADsBhdnAAGMBhfjAAGQAABsBhiPAAByBhmnBhljAABEAABAAADUBhpPAAByBhvlBhsnAAGMBhurAAHQAAF8Bh1jBh0ZBhznAAGUAADUAAA6AABGAAAqBh5PAAByBh_JBh-bBh9dAACeAAD-AAAqAAE0BicJBibbBiKBBiFdAACcBiHhAAGGBiJPAAG4AADkBiSFBiNhAAEcBiPdAAGsBiRPAAAUAADkBiWhBiVPAADiAAAIBiadBiZPAAD0AAAIAAD-AAAqBiodBifhAADsBinbBimPBijBAAG4BilFAAAUAADuAAE0AAAqAAFSBmrbBlgJBkHlBjMBBivnAADSBixdAACcBi9hBi4HBi1jAABGBi3ZAAAmAABsBi6LAAACBi8PAADiAABOBi_LAAACBjLPBjGjBjDHAABGBjFZAAAuAAAYBjKZBjJHAAAmAABEAABsAABOBj0FBjPhAAEcBjXjBjSHAABGBjUZAAAuBjWPAAAUAABaBjZPAAAUBjnLBjcnAACoBjiHBjfZAAAmBjhdAACeAABsBjmZBjldAACeAADGAABaBjzdBjuHBjrZAAAmBjtnAABCAABWBjyZBjxnAABCAABEAABaAABOBkGdBj3LAACeBj_HBj6jAABGBj8nAABCBj-ZAAAmAAAyBkFZBkCjAAAuBkEnAABCAABEAADyAAAsBktBBkgPBkLFAAAUBkNdAACcBkXZBkWrBkRjAAEiBkThAADiBkVnAAG2AAC6AAEIBkfjBkerBkbHAAEeBkdLAAACAAAYAAEIAABABkmHBkjLAAACBkldAACcAABOBksjBkpLAAACBkrdAACcAABOAABoBlLFBkwPAAAUBk4HBkzZAAAmBk3jBk2rAAHoAAEIAABABlKjBlDLBlCZBk9nAAHKBk_hAAEcBlBdAACeAAC6AABaBlJdBlIZBlHnAABsAABcAABaAABOAABoBlfnBledBlVjBlQHAABIBlSZAABsBlULAACeAADyBlZHBlYZAAAmAABABldPBlcLAACeAAD2AABoAAAsAAA8BmqPBljFAAAUBmJBBlmLAAACBl4nBl3dBlwHBlrjAADKBltZAADOBlvlAABCAABABlylAABCBl2ZBl1rAAG2AAEIAAA6AAFSBmCZBmBlBl8jAAAuBmAHBl_dAADOAAFSAABEAACoBmIjBmHHBmGrAAEeAAHEAAA6AADwBmpLBmalBmZdBmOnAABCBmUZBmRHAAAYBmTjAAAuAAEsBmYjBmXHAAA4AAA6AAAyAAAsBmonBmndBmiHBmfjAABEBmhZAAAYAABABmmZBmljAABsAABGAAA6AAAsAAA8AAA-AAAkAAAqBrgXBp_RBoQFBmxPAAAUBnjhBm0bAADeBnOnBm7rBm4BAAF8Bm6dAAEGAAH0Bm9JAAEwBnNdBnEZBnBjAABsBnDHAAEWAAEeBnMjBnLHBnIBAADKBnKLAABEAAEgAAAmAAEiAAG0BnYZBnRHAAEWBnXlBnUjAADCBnWrAAEIAAEeAACkBnijBnhlBncHAAEYBngLBnfJAAEwAAAmAADaAACkAACmBoPLBnmJAAEwBn2HBntjBnqnAABEBnslAAEYAAFKBnxZBnwbAAGAAADiBn1nBn0rAAGEAAD6AACmBoObBn_nBn-ZBn7jAAHgBn9rAAGEAAEeAADIBoFjBoElBoDZAAAuAADIAAFKBoNZBoMdBoLlBoKrAAEIAAEeAABGAADGAACmAADiAAAOBpyBBoTLAAACBpTPBoynBoXlAAC-BojHBoeZBobbAAE4BoddAADOAAH0BogjAADKBoiJAAB6AADgBorbBomJAAB6BoqZBopjAAEmAABGAADaBoxjBowZBovdAABsAAH0AADaAADYBo0JAAB6BpEbBo9ZBo4HAAE4Bo8lBo7jAAAuAABEAACoBpDjBpCHBpBlAADEAACoAADaAACmBpSlBpNZBpMdBpJjAAESBpLHAADOAABEAACeBpRjBpQHAADEAAAmAACmAACkBpxhBpwdBphlBpcjBpZZAADCBpbHAAEKAADaBpenAAC6BpgrAAEIAAEgBpjbAADeBpvnBpqZBpnHAADOBppjAABsAADYBpujBptHAADKAADaAAAuAACkAAH0AAAOBp-hBp9rBp2bAADeBp8dBp5nAAEGBp7lAAEIAACkAAH0AAFMAAC4BrfbBqeJBqddBqEBAACcBqGLAACeBqMFBqJhAAEcBqLPAAAUAAAOBqchBqbrBqUjBqRHAAD8BqTZAAD6AADaBqWnAAEGBqaHBqZZAAAmAACmAABEAAFMAAC4AAH0BreLBqhBAAACBrTFBq8nBq7dBqyhBqnlAABCBqtZBqqHAAAYBqsjAABsAABGBqxHBqwjAABEAABAAAA6Bq4jBq1HAABEBq3ZAABsAAA6Bq6PAAAUAAE0AAH0BrKjBrFHBrChBrBlAAGWAAE-BrEPAAAUAAE0BrJZBrIlAAAuAAE-AAA6BrSZBrRHBrOhAAEWBrQPAAAUAAE0AAFgAACmBrdhBrcdBrZnBrYrAAEGAAFMBrbPAADkAAAeAAH0AAC4AAAKAAAqBs0PBrjFAAAUBszBBsydBsJbBroJAACcBrqLAAACBr6nBrzHBrujAADKBrwZAADOBrylAABCAADgBr5ZBr2lAABCBr4jAABsAABGAADaBsCZBr9HAADOBsBlBsAjAAAuAABEAACoBsIjBsHHBsGlAADmAACoAADaAACmBsLLAAACBsxRBsgnBsXHBsQjAADKBsSZAADOBsWJBsVlAADSAAAuAACUBsfJBseZBsbjAABsBsdlAADSAADYAADaAACUBswJBspHBskZAADOBsojBsnlAABGAACkAACmBsvjBsuZBstlAAEQAACkAADaAABEAACUAAAqAACOAAAcBuKLBtfbBtedBs5JAACeBtdRBs8BAAACBtcFBtNnBtGHBtBjAABEBtDZAAAYBtFlAABCAAG-BtMZBtJjAABsBtLlAABCAABGAABaBtVHBtUlBtRjAAA4BtTZAAAYAACmAAFOBtbjBtaZBtZlAAAuAAFOAABaAACyAAAcAAAkAACOBuJRBuIdBtjBAAACBuHFBt2nBtvHBtojAABEBtqZAAAYBtuJBttlAACoAAAuAACABt1ZBtyjAABsBt0rAAGEAAEeAABaBuGlBt_HBt6ZAAAYBt-jBt9JAABGAACAAACmBuFZBuEjBuDJAACuAACAAACyAABaAACkAAAcAACOAAAqAAAMB6pFB2yBBx3PBwYbBu_dBuSJAACKBuUhAAD-BukZBuXHAADQBudnBuajAABsBuclAABCAABGBufLAAAIBujjBuilAAAuAACoAABEBumLAAAIBuyjButHBuqnAADMBuslAADoAACoBuxTBuwRAAAwAAA6AADaBu6TBu1RAAAwBu5lBu4nAABCAADwAABABu-nBu9lAABCAADgAACmBwXTBvsRBvDJAAAeBvFXAAAgBvXZBvIHAAFABvQjBvLnAAFYBvNhAAFcBvPrAAHuAAEGBvWlBvTnAAE-BvVLAAAIAABEAABGBvhnBvalAAE-BvcLAAAIBvgjBvfHAADMAAAYAACuBvjLAAAIBvrjBvmhAAFcBvqHBvprAAEeAAEGAAAYAABsBvuLAAAIBwWJBwDnBv8ZBvzjAAEqBv1hAADiBv3XAAAgBv5lAADUBv7rAAF8AAEIBv-lAADUBwCjBwBHAADMAAAYAABABwNZBwGhAADiBwIHAAAmBwMjBwLrAAEiAAEGAABEBwVjBwUHBwRhAADiBwTrAAEeAAEGAAAYAABsAAFSAAH0Bx2RBwbLAAAIBxJnBwuTBwfJAAAeBwtdBwihAAD-BwklAAE-BwqjBwnHAADMBwpZAABsAAAmBwsrAAF8AAHQAACeBxIdBwxhAAD-Bw9HBw0jAADMBw6lBw3XAADABw5JAADUAACUBw8ZAADQAAAuBxHZBxElBxBXAADABxDJAADUAACUBxGjAABsAADYAADaAAH0BxbJBxMTAAAeBxadBxZlBxUZBxRjAAEUBxTHAADQAABEBxYjBxXHAABGAADaAACmAACkAAH0Bx1dBx0lBxrZBxghAAD-BxqrBxjXAAEIBxpTBxmHAADQBxojAAGeAABEAACUAAHOBxzjBxyHBxvXAADEBxxrAAEeAAHOAAAmAAHKAACoAACeAAAqBy7XByIhBx7TAAAgByFRByAnBx_dAAD-AAH0ByCbAADeByEdAAD-AAH0ByHdAAD-AAH0ByKTAAAgBy6LByzRByenByPJAAHGBydbByWjByTZAAEoByVHAABEAADIByYlAADABycHBybZAAGCAAF0AABGAADiByydByhJAAHGByxlByqZBylHAAAYBynjAAEaByprAAEIAAEeBywjByvHByubAAA4AADiAADIAACmAAFKAAH0By5bBy4JBy3dAACeAAH0AAE0AAAqAAAOB1hTB0SRBzlbBzAdAAAwBzkLBzDhAAFcBzVZBzMjBzHnAAFYBzJHAAAWBzLrAAHuAAEGBzOHAAAWBzUnBzRJAAAKBzTlAAE-AABGAADGBzjHBzcjBzZnAABEBzbrAAHqAAEGBzinBzfJAAAKBzhlAAE-AAF0AABsAABaAABOB0RJBzoLAAAKB0QdBz9HBz0nBztjAAFgBzvhAAD-BzxZAAGcBzzlAAE-AAAuBz2ZAAGcBz8jBz5hAAD-Bz7lAABGAAFsAABWB0HjB0GZB0BnAABsB0DhAAD-B0FlAAGeAAFsAABaB0JhAAD-B0PlB0OZB0NnAAE-AABEAABaAACwAABOAACAB1gbB1fJB06lB0rLB0YhAAHIB0iHB0bjAABGB0ddAACeB0fnAACoB0hZAAAmAABsB0qZB0lnAACoB0ndAACeB0pjAAAuAADGAABaB05dB0unAABCB00HB0xjAABGB0zZAAAmAABWB04ZB03jAAAuAABEAABaAABOB1MHB1DLB0-ZAAAmB1CjB1BrAAHqAAEIAABAB1LdB1KnB1HjAABIB1JZAAAmAABAAABcAABOB1ejB1XLB1QhAAHIB1WZB1TnAAHKB1VdAACeAAC6AABaB1ddB1cZB1bnAABsAABcAABaAABOAABoAAAkAAAqB2xLB2MbB2LdB1mJAACeB2KRB15nB1qhAAD-B1yHB1tjAABEB1vZAAAYB1xlAABCAAF0B14ZB11jAABsB13lAABCAABGAABaB2BHB2AlB19jAAA4B1_ZAAAYAACmAAFOB2JjB2EhAAD-B2IZB2HlAAAuAAFKAABaAACyAAAkAACOB2wRB2vdB2QhAAD-B2uJB2hHB2anB2VjAABEB2XZAAAYB2ZlAACoAAAuB2glB2djAABGB2fZAAAYAACmAACkB2tZB2olB2ljAACuB2nnAACoAACyB2sjB2rnAABsAACkAACwAABaAACAAACOAAAqAAAMB6oTB45RB4ELB4DdB24bAAAwB26JAAAKB3ejB3NhB3EZB2_XAADsB3BnAABsB3DPAADkAACAB3MHB3HPAADkB3JnAABEB3LXAADsAACAAAAmB3TlB3QHAAA2B3SZAAGeAAAmB3dPB3YHB3XnAABEAAFQB3cZB3bnAABsAAFQAAAmAADiB3wPB3hhAADkB3rlB3oHB3lZAAAYB3nnAAE-AABUB3qnAAE-AAGyB3vHB3uZAAAYAAAuAABGB36HB3zZAAAYB35lB34hB33XAADsAACAAADiAAAuB4ClB4BZB4AhB3_XAADsAACAAADiAAAmAABGAABQB4yPB4JbB4IdAAAwAABQB4xJB4eHB4VlB4OjAABGB4SZB4RdAAGcAABQB4UnAAE-AABUB4dnB4YjAAFgB4cZB4bdAAGcAABQAAAuAAFQB4wZB4plB4iXAAB6B4odB4ljAAGeB4nnAAE-AABEAABQB4vdB4ujB4tnAABsAAFQAAGYAABQAABeAACSB44hB43XB42dAADsAABQAABYAAFqB5xLB5wbB4_JB4-dAACeAABQB5HXB5EhB5DdAADsAABQB5GPAAByAAE0B5vPB5clB5bdB5UHB5NjAAA4B5PhAADkB5RZAAAYB5TnAABCAABUB5aZB5XjAAAuB5ZnAABCAAEyAAA6AABQB5mHB5ldB5gZAAAYB5kjB5jnAABEAABgAABAAABQB5uZB5tdB5sjB5rnAABsAABgAABGAABQAAA6AAAkAAAqB6nJB6mbB6fPB6KZB5_jB54hAADiB5-dB57lAAAuB59nAABsAABgAABQB6BHAAAmB6JlB6IdB6FhAADiB6HnAABCAABEAABQAABmB6eHB6VjB6UdB6PhAADiB6RlAABGB6TnAABIAABgAABQB6ddB6YhAADiB6clB6bnAABCAABUAABAAABQAABeB6lhB6kXB6jdAADsAABQAABYAAFqAAAqAABKAAASB9NBB9MXB9LhB9KrB7_bB6wRAADeB7aJB7FdB60LAACeB68jB63HAAD8B65ZAAD6B67TAADsAADaB6-TAADsB7AlAAHQB7EHB7DZAAAmAABAAAA2B7PZB7IjAAD6B7MLB7LTAAHUAAH0B7OPAADiAADqB7ZTB7SLAAHUB7YHB7VjAAD8B7XlAAHQAABAAAAYAAH0B7udB7dlAAHQB7lZB7gnAAEGB7kLB7jPAADkAACIAACoB7nTAADsB7tjB7sHB7rnAAEGAAE-AAA6AABAB74ZB73LB72TB7zjAAD6B71PAAByAACIAAH0AAFSB7-TB79LB78PAAByAACIAAFSAAH0B9JRB8mdB8XZB8EjAAD6B8KHB8HJAAE2B8JPAADIAAFIB8MlAAEIB8WJB8TLB8QTAAAKB8SnAAEGAACkB8VTAADsAADYAABGB8ZlAAEIB8fJB8cTAADsB8enAAEGAACkB8lHB8inAAEGB8kTAADsAACkAAAmB84JB8plAAEIB83TB8sLAAAKB8yZB8vHAAE2B8xjAAD6AAA4B82HB81PAAB6AADqAAAYAAH0B86lAAEIB9ILB9HTB9CZB8_HAAGOB9BjAAD6AABGB9GHB9FPAAByAAFIAAAmAAH0AACeAAAqAAD4AAC8AAAAB9ZXB9YhB9XTB9UbB9TdAADsAABQB9WdAADsAABQAAASAAC8AAAACRWPCIvLCCCJB_TXB9gRAAB6B9iTAAByB-sbB9ldAACeB-BHB9ohAADiB9ujB9rnAABEB9trAAEeAAEGB9wZAAAmB-AnB95FB90BAAAIB94VB93DAAAAAABQAAH0B9_VB9-DB99BAABYAAD-AAFwAAH0AABsB-rVB-UDB-FhAADiB-HFAAAAB-PnB-OZB-LjAAHKB-NBAABYAAD-AABkB-TjB-SBAABYAAD-AAGaB-qZB-fjB-YhAADiB-eFB-bnAAHKB-dBAAAIAABQAAFwB-pnB-kFB-jBAAAIAABQB-orB-nhAADiAAFwAAEOAAGaAABkAAH0B_SVB-9DB-wFAAAAB-yBAABYB-4nB-3dB-2hAADkAAFcAAAwB-8dB-7hAADkAAFcAAAwB_RBB_AFAAAIB_GHB_FdB_EhAADkAAFwAAAwB_MjB_LhB_KdAADkAAAwAAFwB_QlB_PnAACoAAFaAACqAAFEAAAqCAnFB_WBAAAIB_-dB_ZbAACeB_9RB_cTAAAKB_ehAADkB_sjB_llB_iHAABGB_kZAACuAABkB_rnB_oHAABEB_qZAABsAABkAAGMB_4ZB_3DB_wHAAAYB_2lB_zVAACIB_1nAACoAACsAACqAAAaB_8nB_7lAACoAAAuAAGUAAB-CAmTCABRAAAKCAlbCAEhAADiCASjCALHCAIrAAEeCAKlAABGAAEICARZCAOrAAEiCAQlAAAuAAEIAABkCAgZCAVHAAAmCAfnCAYlAACoCAerCAdDCAcVAAD4AABqAABQAAEIAAGaCAknCAjlAACoAADCAABsAAB-AACOCAzhCAqdAADkCAyTCAtVAAAOCAvbAADiCAxRAAAKAAAqAACOCCBDCBaTCA3RAAAKCBZbCA6dAACeCBYBCBJjCBCHCA_lAABGCBBrAAEeAAEICBIZCBFlAAAuCBHrAAEiAAEIAABkCBTZCBMHAAAmCBSnCBPVAAASCBRlAACoAABqAAGaCBXlCBWnAACoAABsAADCAAAsAAB-CCAdCBdbAACeCB_RCB-BCBxlCBmjCBjHAABGCBlZAACuAABkCBuZCBpHAAAYCBrVAABKCBtnAACoAACsCBwnAACoAAGUCB5jCB4nCB1HAABECB3ZAABsAABkAAGMCB9ZCB8HAAAYAACqAAAuAAAgAAB-AACOAACWCFkHCDzXCCGTAAByCDybCC3RCCKdAADcCCelCCNjAADECCPhAADeCCXFCCSBAAAICCWVCCVDAAAAAABQAAH0CCdVCCcBCCbDAABYAAFwAAD-AAH0CCsBCChFAAAICCrVCCkhAADeCCqrCCnjAAEeCCpZAAE4AAC2AAEMAAH0CC2nCC1DCCwhAADeCC0FCCzVAAAAAAH0AAD-AABQAAHyCDVBCC6FAAAICDUVCDRhCC-ZAADICDGjCDBdAADkCDDDAABYCDFrAAEeAAE6CDQlCDJDAABYCDLdAADkCDPnCDOrAAHQAAE6AABsAAC2CDTDAABYAAFwAAAiCDxDCDwVCDZFAAAACDvrCDcjAAEeCDiZCDfdAAAYCDhhAADIAAD-CDunCDpdCDmhAADkCDolAABCAAC2CDtlCDshAAHQAAD-AAC2AAFiAAH2AAAiAAF6AACGCErFCD2BAAAICEUdCETRCESbCD7TAAAwCEFjCD-lAAA4CEAnAABECEEDCEDVAACiAAC0AAAaCERDCEIhAADkCEKZAAAYCEMVAACiCEQnCEPlAABCAAC2AACmAAAaAACGAACCCEqTCEpRCEglCEfbCEajAAA2CEcZAAAWCEenAAE-AABsAACGCEobCEjZAAAWCEnjCEmrAAEeAAEMAAC2AACGAACCAACOCFjDCFIdCFHRCEyTCExbAAAwAACGCFGBCE1hAADkCFFbCE-jCE5lAAA4CE7nAABECE9VAACaAAC0CFAZAAAYCFElCFDnAABCAAGUAAC2AACGAAAgAACCCFiTCFhRCFgBCFNVAAASCFXlCFQjAAA2CFWbCFTZAAAWCFVnAAE-AABsAACGCFfbCFaZAAAWCFejCFdnAABEAAHyAAC2AACGAAAsAACCAACOAACWCIubCGTTCFoXAAByCGSRCF7FCFsBAAAICFudAAAwCF6ZCF1jCFylAAAuCF0nAAFYAAHyCF5lCF4nAAE-AAGaAABGAABkCGRDCF-dAAAwCGQBCGBVAAASCGJlCGIZCGFjAAAuCGHnAAE-AAGaAABkCGPjCGOZCGNnAAFYAAHyAABkAABGAAAsAACWAACCCHzdCHSRCGXhAADkCGzFCGmVCGbBAAAICGdDAACiCGhlCGgXAADcAAAaCGljCGkXAADcAAAaAABGCGyZCGtlCGqjAAAuCGsnAABCAACsCGxjCGwnAABsAAC0AABGAABkCHRDCHCVCG7lCG4XAADcCG6BAACaAAAgCHBjCG-BAACaCHAXAADcAAAgAABGCHQZCHPBCHKlCHHjAAAuCHJnAABCAACsCHOjCHNnAABsAAC0AABGAAC4AABkAAFwCHyVCHnDCHWhAADkCHmXCHhjCHaFAAAACHgZCHdlAAAuCHfnAABsAAE-AABkCHllCHknAABCAAFgAABGAACCCHrFCHqBAAAIAAF6CHxXCHwrCHvhAADkAAFwAAE6AACCAAAiCItZCIsXCIrVCIQDCIDlCH6FAAAACH8BAABYCIArCH_hAAHQAAD-CICjAAAuAAEOCIFFAAAACIPnCIIBAABYCIOrCINhCIMjAAD6AABGAAD-AAEMAAHyCIelCITjAAAuCIdrCIWRAAEICIcBCIZFAAAICIbhAAHQAAFwAABQAAEOCIqnCIpBCIiFAAAICIorCInhCImjAAD6AABGAAFwAAEMAABQAAHyAAH0AACOAABkAACGCPlJCMGHCKHXCI0RAAB6CJmbCJldCI4hAADiCJMFCI7BAACKCJFjCI-nAABICJCVCJBDAAAAAAACCJElAABGAABiCJJVCJIDAAAAAAACCJLTAAD0AAAQCJajCJPnAABICJRrAAEeCJZDCJYBCJVTAAD0CJXlAABGAAE-AAF8AAE6CJkDCJdTAAD0CJfZAAAmCJjnCJilAABCAAFmAABSAAFwAABMCKGTCKFVCJuFCJrBAAAcCJtDAAAAAAACCJ8nCJ1hCJyjAACyCJ0dAADsAABMCJ7BCJ4jAACyCJ6DAAASAAFwAAHWCKAhCJ_dAADsAABMCKEBCKDDAAASAAFwAAHWAAAqAAFkCMFTCLAFCKlbCKOBCKNdAACKAABMCKkdCKRZAAAmCKbjCKUnAABICKWrAAEeCKaVCKZDAACEAAACAAGSCKjnCKehAADiCKgRAAAwCKilAABCAADCAABSAABMCK_RCKoBAAAeCKynCKxdCKsjAAFgCKuZAAGcCKwlAAE-AAAuAABMCK-DCK1VAACICK9dCK4ZAAGcCK8jCK7lAABGAAFoAABSAABMAAACAAB-CMEDCLZbCLYdCLNjCLGnAABICLIrAAEeCLKRAAAwCLMlAABGAAEICLPZAAAmCLXnCLShAADiCLURAAAwCLWlAABCAADCAABSAABMCMDRCLwnCLdjAAFgCLnhCLgVAAE0CLmdCLjZAADICLllAAE-AAAuAABMCLvBCLqlAAE-CLuZCLtdAAGcAABMAAAuAAHWCL6BCL5dCL0ZAAGcCL4jCL3lAABGAAFoAABSAABMCMCdCMBlCL-ZAAGcCMAjAABGAAAyAAFoAAAsAAB-AACWAAB0COuTCNPBCMcFCMVVCMMXAAAcCMOhAAC4CMUdCMRbAACKCMTRAAAeAAB-AABMCMXRAAAeCMbbCMadAACKAABMAAAqCNIDCNHdCMwbCMhRAAAwCMjVAAASCMvZCMqjCMnnAABsCMprAAEiAAGSCMunCMtlAABCAABqAABEAABkCNERCM7lCM0nAAE-CM2VAAASCM6ZCM5jAAGeAABEAABkCNDjCM-VAAASCNCZCNBnAABsAAFoAABkAACqCNGVAAASAAAqAABMCNOhCNNXCNMdAADsAABMAACWAAFwCOtDCOGFCNbVCNadCNVbAACECNXRAACICNZXAAAAAAB-AABMCNxbCNwdCNfhAADiCNvZCNojCNjRAAAwCNlnAABsCNnlAAAuAABiCNqRAAAwCNunCNtlAABCAABqAABEAABkAABMCOFRCN8nCN7ZCN2lAAE-CN6jCN5dAABsAABMAACqAABkCOEjCODdCOCZCOBlAAGeAAFoAABkAABMAABEAAAqCOMXCOLhCOKdAADsAABMAAHWCOsZCObbCOadCOVjCOSnAABsCOUrAAEiAAF8COZrCOYVAAG0AAF-AAEOAAAsCOllCOkdCOjRCOgjAAGeCOinAAE-AABEAAB-AAAsCOrnCOqjCOpdAABsAAAsAACqAAFoAABkAAACCPkVCPjXCOyRAAAkCPibCPhZCPKjCO_FCO8BCO5nAAEqCO7dAACKAABMCO-DAAAAAAACCPBhAADiCPJdCPEnAABsCPIDCPHlAAAuAAE-AAFwAABMCPUFCPTnCPQBCPPdAACKAABMCPSDAAAAAAACAABECPgrCPXhAADiCPfBCPenCPddCPclAABCAAA2AABMAABEAAHWAAEOAABkAAFkAAB0AAAQCRVbCQeRCQddCPqTAAAwCQcXCQBlCPuhAADeCQAVCP7FCPyBAAAoCP4jCP1HAABoCP3DAAAAAAACCP6DAAAAAAACCP_DCP-BAACaAAHWAAFwAAAQCQbVCQIFCQFBAAAoCQHDAAAAAAACCQQHCQLhAADeCQPDCQOBAACaAAHWAAFwCQajCQXDCQUhAADeCQWBAACaAAHWCQZhAADeAAFwAABGAAAQAAB0AABMCRUVCRTXCRSTCQnFCQkBAAAcCQmDAAAAAAACCQxnCQshCQrdAADsAABMCQwBCQvDAAASAAFwAAHWCRBDCRAdCQ5jCQ2hAADsCQ4BAAASAAHWCQ_HCQ8hAADsCQ-BAAASAAHWAABEAABMCRRBCRQrCRJjCRIhCRHlAAHQAACoAAFwCRPZCROHCRNhAADIAAFwAABEAABSAAE6AAACAAAKAACCAAAiAACGCXKXCXJhCUuFCSvBCRcTAAAgCSWVCRrRCRqrCRhnAAF8CRnLCRkJAAA-CRmbAADeAACGCRpdAAD-AABMAAFWCSVrCRunAAF8CSIbCSBLCR4HCRzZAAHYCR1jAAHqCR3JAAHIAAFiCR6JAAHICSAjCR9DAAAACR_ZAAD6AABkAAFgCSFjCSElAAHQAAE-CSHlAAHQAAE-CSULCSPjCSMDAAAACSOdAAD-AAAwCSTHCSSZAAHYAAFYAAFaAAFkAAFWCSuLCSrbCSaJAAHICSelCSdRAADeAAAiCSkHCSjnCSirAAF8AAEMAAC0CSqjCSpZCSonAAHcAAC0AABkAABGCStdAAD-AAH0AAAQCTvDCSyVAAAACTITCS9RCS2bAADeCS8JCS5LAAAKCS7dAADsAABMAACGCTHJCTGbCTBLAAHUCTFrCTEdAADsAABMAAFWAAAqAAAiCTuLCTVbCTOJCTNdAACeAAH0CTSlCTRRAADeAAAiCTURAADeAAAiCTtJCTcnCTbRCTarAAHEAAFWAAAqCTmjCTllCTkRCThZAADCCTjHAABGAABkAAAqAACkCTsHCTrZCTqRAAE2AAAqAACmAACsAACGAAAQCUBbCUAdCT3nCT0TAADsCT2rAAEGAAFWCT_LCT6TAADsCT8JAACeCT-RAADeAAF6AAACAABQCUtJCUsLCUZnCUURCUTdCUIlAACoCUQHCULZAAAYCUNTAAAKCUPrAAEGAAFWCUSrAAEGAAFWAABQCUYdCUXTAADsAAFEAABQCUdTCUcdAADsAABQCUrRCUmjCUllCUiZAADCCUkrAAEIAAFWAAFQCUqHCUpZAAE2AABUAADKAAFEAAACAACGCXIrCVzdCVIbCUznAAEGCU1RAADeCVDJCU4LAACeCU-jCU7lAAHQCU9TAADsAAE-CVCHCVBZAAAmAABSAABECVFTAADsCVHlAAHQAAE-CVKnAAEGCVyJCVNTAADsCVflCVQRAAEICVYjCVXLCVUZAACuCVWHAABGAABkAAFkCVeHCVdLCVcZAAAYAAFYAAFkAAFaCVxLCVwBCVnZCVkHAAAYCVmjAAD6AACqCVvjCVuDCVtRCVsVAABKAACkAAE-AAAUAAAuAAFUAAFoAACGCWjbCWiLCWRZCWAJCV5jAAD6CV7RAADeCV9nAAHSCV_HAAAmAAGaCWClAAHQCWQnCWFjAAD6CWHRAADeCWPVCWOBCWNDCWMHAAHkAABGAAAUAADWAAAiAAHyCWhHCWYJCWVnAAHSCWXjAAD8AABsCWalAAHQCWgBCWfjCWenAABEAAHyAAC2AADWAABkAABMCXHJCXGLCWrRCWonAAHECWqlAAEIAABCCXFBCXETCW3ZCWwjAAD6CWyHAAGOCW2lCW1nAACoAAGaAACqCXDHCW-jCW7lAABGCW9nAABEAABCCXClCXBnAACoAABsAAAuAABkAAAwAADWAABMAACGAAFWAAEuAABu"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0407
