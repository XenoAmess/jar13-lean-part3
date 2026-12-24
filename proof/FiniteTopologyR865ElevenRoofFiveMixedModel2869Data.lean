module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2869

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [832, 1984, 1472, 1888, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 130, 132, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [68], [132], [257], [514], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49625, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨49897, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295657, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1161, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1290, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1548, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨50784, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296544, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51337, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297097, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨309513, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787306, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540780, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2656, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50387, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨240128, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348163, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨413701, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3180, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨44092, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240652, ⟨[(2,6), (3,6), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20489, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨414467, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨24636, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨221196, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨393228, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59952, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨352256, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨51724, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨394502, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨12976, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2384, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨26160, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨222720, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨21132, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨396384, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨57424, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394544, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨300291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨543244, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨627072, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨626691, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2646, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨655456, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨589904, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199008, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540762, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430720, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3162, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨430851, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨426080, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37600, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361312, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364547, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨364928, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨41040, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨437, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨696709, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (4,9), (2,10), (4,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692229, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨368640, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨41445, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36965, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434565, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (1,8), (1,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨430085, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨13061, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1594, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2277, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14693, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨24586, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2406, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨430470, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (1,8), (0,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨2259, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨541907, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327740, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨542304, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330092, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨295020, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196997, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨235781, ⟨[(0,6), (2,6), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299017, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨328073, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328460, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨430512, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨299402, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨37328, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295385, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393657, ⟨[(0,6), (3,6), (1,7), (2,7), (0,8), (1,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨27728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297226, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303114, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨23653, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨434944, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨295786, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393994, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨295002, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58208, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13500, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨210060, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨53331, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54115, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14544, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨199772, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12934, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨209536, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨393274, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨417840, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨14566, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨211168, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197900, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430131, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨22067, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨304688, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨329264, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨394419, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨328835, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13577, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨348848, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365232, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨299706, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨1340, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨362627, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361187, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨691, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨328377, ⟨[(0,6), (3,6), (1,7), (2,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨393865, ⟨[(0,6), (3,6), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50405, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394373, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨328885, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨299660, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [68]⟩⟩,
  .edge ⟨434224, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨348213, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨426070, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360550, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417798, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨428165, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297484, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296534, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨365190, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨37590, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57446, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36947, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542986, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630784, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨626741, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨627376, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43568, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247376, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39945, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545254, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696368, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13881, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38505, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237664, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545232, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658444, ⟨[(2,6), (3,6), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239749, ⟨[(0,6), (2,6), (0,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542032, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542054, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199248, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨542857, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329945, ⟨[(0,6), (3,6), (1,7), (4,7), (0,8), (4,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨350416, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨249941, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨929877, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,9), (1,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨800341, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341120, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨341509, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨339977, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨406704, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨627900, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨428294, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787685, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864357, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38124, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246997, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247011, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249955, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296147, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589926, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨627850, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨13450, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨541145, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789004, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234857, ⟨[(0,6), (3,6), (2,7), (4,7), (1,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38233, ⟨[(0,6), (3,6), (1,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233952, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24969, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨414128, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨348544, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨606218, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨14933, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨673072, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨607488, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨852453, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198154, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426453, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917973, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418181, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨544869, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197251, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303164, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨210441, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15449, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨199786, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨348933, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨852832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨918352, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545621, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54101, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545504, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426707, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919685, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨592906, ⟨[(1,6), (3,6), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330832, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨22764, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨627977, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨591212, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26118, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨43139, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50512, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51770, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590688, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606601, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (1,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨198869, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20924, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198883, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨672522, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (2,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨672393, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (2,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨20874, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨25356, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21813, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨296294, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592003, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50534, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295772, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697088, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨697866, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨248330, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789050, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303884, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨787667, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607750, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨801033, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨627334, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨50774, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218627, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247136, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨252419, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BsglAntfAKChADtRAAGVAABgAAIbAACyABWHAALDAADgAApTAAOFAADiAAUPAARZAACmAATBAADeAABuAAaNAAXLAACgAAZJAACiAAAAAAcXAAEcAAkZAAfBAADcAAjJAAiLAAAUAADAAADMAAoJAAnLAAAUAAEYAAEKAAvPAAsBAADeAAuZAACmAABuABRFABALAAzNAADWAA7ZAA2BAADcAA4JAADQAA6XAAEcAADMAA9XAAEcAA_JAADQAAEKABKZABDBAADcABJJABGNAACiABIXAAEcAAAuAAE6ABQJABNNAACiABPXAAEcAAAuAABiABVZABUBAADcAAAMAAEQACIZABZPAACmACHBABcDAACkAB4FABfjAAC6ABtNABoTABjLAACgABlXAAEcABndAAH0AADGABqJAACiABsLAAC2AAC-ABvXAAEcAB3dAByTAAH0AB2LAB1JAAFKAACWAAAuAADGACGTAB_NAB8LAACgAB-JAACiAAAAACBXAAEcACFJACELAAAUAABAAACWAAAWAAAOAC2TACdNACMLAACgACOJAACiACWFACRDAAAQACVPACUBAAAMAABuAAHCACcPACbBACaDAAAGAAAAAACsAAECACfXAAEcACrJACiLAAAUACqFAClDAAAQACpPACoBAAAMAABuAAHCAABAAC1DACuFAAAQAC0dACzBACyPAAAGAAEKAAHwAADuAACWADsFADPDAC6XAAEcADENAC9LAAFOAC_JAACiADDPADCBAAAGAAF-AABiADIJADHLAAAAAAAuADOdADNBADMPAAAGAAEKAAHwAADuADbJADaPADZBADUNAACiADWXAAEcADYLAACqAAAuAABuAAHCADrdADeXAAEcADqBADpPADoLADnNADkjAACaADmnAAHcAAF4AACWAAC-AAHCAABuAADGAAAWADvbAACyAGZDADyHAADgAFEVAEpTAEKPAD3BAAEqAD5ZAAB4AEBNAD8LAAAcAD-JAACiAEAFAAFYAACsAEDXAAAeAEFFAAFYAEJLAEIJAAEmAABkAADEAEaNAENLAAAcAEPJAACiAERFAAFYAEZdAEUXAAAaAEYBAEXZAAA8AAAwAACqAABKAEcXAAAeAEoZAEfBAACkAEndAEiFAAFYAEmLAElJAAEmAABkAADAAAHOAAAwAEvBAEsPAAEqAEuZAACkAAAwAExXAAAeAE9FAE4NAE1LAAFOAE3JAACiAAAUAE8JAE7LAAAAAAAuAABkAFDdAFCZAFBPAABmAAAMAAC8AAIoAF0ZAFHBAACkAFzPAFgTAFLjAACUAFVJAFOLAAEwAFQNAACiAFSFAAFaAFUXAAA2AABAAFXFAAFaAFfdAFaXAAA2AFeLAFdNAACeAABkAAE0AAGQAFyFAFpJAFkNAACiAFmLAAAAAFoXAAA2AAAuAFxdAFsXAAA2AFwLAFvNAAFOAABkAAAUAAGQAAAWAAAOAGYdAGXBAGWPAF5XAAE2AGJFAGCNAF9LAAFOAF_JAACiAGBTAAAMAAAUAGETAAAMAGILAGHJAAAAAABkAAAuAGVTAGQNAGNJAACiAGPLAAE4AAE0AGULAGTJAAE6AABkAABAAAAWAAAwAAEsAAGQAIfVAGcXAAAeAHkTAG7PAGgZAAB4AGuNAGjLAAAcAGtBAGmHAAAOAGsdAGpJAACiAGrFAAAMAAAAAADGAABuAG6BAGxHAAAOAG5dAG0FAAAMAG4LAG3JAAEmAABkAADIAADGAABuAHPNAG-LAAAcAHIdAHHBAHGZAHDFAABwAHFJAACiAAAAAAAwAAAGAHOHAHNZAHMBAADcAAAGAAAwAADGAHjZAHiBAHZFAHUjAABcAHWHAAAWAHYdAABwAADGAHbHAADcAHhdAHgLAHfJAAEmAABkAADIAADGAAAGAAAwAIeFAIJPAH6NAH1LAHqHAADWAHwBAHtjAACaAHvdAAFAAADGAH0dAHzZAABmAABuAADGAH3ZAAB4AH5JAACiAAAUAH8ZAAB4AIAHAH_BAAAOAABuAIIdAIHLAIGBAIFJAAFEAABkAABuAAAuAADGAIdZAIcBAINjAAC6AIPHAADcAIbnAIWJAITNAACKAIVLAAFsAAAuAIaLAIZNAAC2AABkAAAUAAF4AAAGAAAwAAAQAKBHAJYFAJXdAI2BAIlZAABGAI1PAIoXAAAgAIuLAIrNAAACAItJAADQAABkAIwTAAAMAI0NAIzJAACiAAAUAAAuAAAwAI-TAI5XAABYAI9PAI8ZAABsAABuAAAGAJKLAJBNAAACAJDJAADQAJJPAJIXAJHZAAA2AABuAABkAAAGAJWJAJNNAACiAJPjAABOAJVPAJUXAJTZAAA2AABuAAAuAAAGAAAUAAGQAKATAJ7PAJsZAJdXAAA2AJjLAJgJAAEwAJiNAACeAABkAJrdAJmjAACUAJqNAJpJAACiAAAAAADIAAGQAJ6BAJvXAAAiAJ1NAJyLAAAKAJ0JAACiAAAAAJ5JAJ4LAAE8AADIAABkAABuAJ_ZAJ-BAADcAAAGAAAwAAAQAAASAX6jAOlTAKGVAABcAMAHAKJFAABOAKrRAKMDAAD6AKUPAKPZAACUAKRbAAD2AKTBAAE-AABuAKWbAAD2AKcNAKZJAACcAKbLAACaAAAAAKeXAABSAKmJAKhLAAAUAKlZAKkBAADcAADAAAEYAKqBAKpZAADcAAEKAADMAKtXAABSALXNAK-JAKxDAAD8AKzbAACoAK5PAK2ZAACUAK4BAAE-AABuAK9ZAK8BAADcAAAGAAAwALKPALBZAACUALDLAACaALFBAAE-ALJbALIDAADyAAAAAACsALMLAACaALWBALPZAADcALVdALUDALTbAADGAAAwAAAAAABmAACqAL_JALsLALbbAAFIALjZALePAACUALgBAADcALiDAAEUAAAGALrdALqPALnBAAE-ALpDAAEUAABuAAAwAAGQALyZALvPAACUALxBAADcAADAAL-DAL7dAL2bAADGAL6BAL5PAAE-AAAwAADEAL9bAADyAAGQAADIAABkANSRAMDbAAD2AMZZAMGPAACUAMYBAMJDAACYAMLFAAC6AMRNAMOJAACcAMQLAACaAAAAAMTXAABSAMXJAMWLAAAUAABAAACWAAAOAM5DAMsNAMdJAACcAMfXAABSAMnPAMiBAAAGAMkLAACaAMmFAAAQAACsAMpLAACaAMrFAAAQAAECAMuXAABSAM0JAMxFAAAQAMzLAAAUAABAAM4PAM3BAAAGAAHwAAEKAM7XAABSANHNANGPAM_JAACcANBLAACaANFBANEFAAAMAAAAAABuAAHCANRJANQPANPBANMFAAAMANOLAAAUAABAAABuAAHCAACWANUXAABSAOknANtZANYPAACUANsBANbFAACwANnJANiLANfbAAFIANhDAAEgAAASANmNANlDAAFkAAASAABAANrLANqNAACGAABkAAE0AAAOAONbAN-JANxLAAFIANzNAACoAN9FAN8DAN3dAAFQAN7BAN6PAAAMAABmAABGAAASAABAAOMNAOBLAACGAOLFAOKDAOFdAAFQAOJBAOIPAAAMAABmAABGAAASAAE0AABkAOjBAOiPAOZNAOSLAACGAOYDAOVFAAAMAOXJAAIAAAE0AAASAOhJAOgDAOdFAAAMAOfLAAE6AABAAAASAABkAAAwAAEsAACSAUFFAROLAOpNAACaAPZJAOsbAAFIAO-RAOvDAAAAAOxVAAB2AOzHAABOAO5ZAO2PAADkAO4BAAC6AAAOAO9PAO8BAACqAABuAAHCAPAHAABOAPMBAPDZAAC6APJVAPGXAAAeAPIPAAFCAAAwAPLDAAAAAAASAPODAAAAAPYdAPXVAPSXAAAaAPWPAPVZAABmAABuAAAGAAASAADGAQVXAPcVAAAeAPwBAPfPAAFSAPhZAAC6APvdAPkHAABOAPqRAPnbAAAmAPpDAAGsAAHCAPuDAPtbAAFQAAAwAAASAABmAPyHAABOAQERAP1DAAGsAP9dAP4bAAAmAP8PAP7ZAAA2AABuAAAOAQDnAQCZAQBPAAA2AAAOAABGAACKAQOdAQNPAQIZAAA2AQMDAQLbAAFQAAEsAAASAAAOAQUnAQTZAQSPAAA2AAAOAABGAACKARNRAQuBAQZZAAC6AQlbAQcPAAC4AQeVAAEOAQgHAABOAQkDAQjdAAFQAABmAACWAQtPAQoVAAFCAQqHAABOAQsDAAAGAACWAAEKAQ8DAQxHAABOAQzVAABeAQ7PAQ2ZAADKAQ6bAQ5dAAFQAABGAAHwAAAOAQ-HAABOARMVARHdARGPARDZAABmARFbAAEOAABuAADMARLnARKbAAEOAADGAACKAACWAABkAS2RARrVARSXAAAeARUDAABeARgBARXPAAFCARZZAAC6ARfNARcJAACMARebAAEOAABiAAAuARqNARjJAACMARpPARmZAAB4ARobAAEOAABuAAE6AAAuASTBARuZAAC6AR8PARxXAAFSAR7NAR0JAAHgAR2bAAC4AR4HAABOAR6DAAAGAAC-AAAuASSdAR_HAABOASJbASCXAAAmASINASFJAAB0ASHDAAFQAAC-AAAuASRDASQJASNNAAFMASPXAAGsAAAuAABiAAHCAABmASVHAABOASlDASYXAAGsASkNASbJAAFMASjPASeZAADKASibAShdAAFQAABGAAF-AAAOAAAuAS1JASsbASpXAAAmASrNAACoAAAuAS0ZASzPASwXAAA2ASyNAADoAAAuAAAOAABuAAC-ATqXAS5VAAAeAS7HAABOATVdATKBAS_ZAAA-ATJJATIDATDNAAFMATFPAAFSATHbAAFQAAAwAAASAAAUATUDATTJATObAAFQATSPATRZAAA2AAEsAAAOAAAUAAASATdBATcnATZZAACwATbPAAFSAABmAAHaATpDAToPATnJATiNAAFMATmnATlZAAA2AABGAADSAAAUAAAOAAASAUEnAUDJAUCNATvDAAFMATxbAACoATzHAABOAT7ZAT2BAACwAT6PAT5VAAB4AAASAAAGAUBBAUAPAT_VAAFCAAASAAAwAABuAAAuAAAUAACSAVZVAUsRAUJXAAAeAUPJAUMNAACMAUOLAAB2AAAuAUnDAUYZAUTHAAASAUVBAAB6AUXPAAB4AAAMAUabAAEOAUiNAUdLAACaAUhPAUgBAAAGAACsAABiAUmPAUlBAAAGAAHWAAEKAUrNAUqLAACaAAAAAACEAUuXAAAeAVGNAVFDAVCJAUzbAACoAU1HAAD8AU7BAU4PAAG8AU6ZAAFkAAAwAVBdAVAPAU_ZAABmAAC8AAAMAAIoAVELAACaAAAUAAAQAVYLAVXJAVKbAAFIAVWDAVRPAVOBAAEoAVQZAAB4AAC8AVVBAVUZAAEgAAAwAAAMAAAQAABkAAAuAX5HAWuDAV5JAVeNAAD8AVgLAAEUAV4XAVjRAADwAVzdAVsBAVnPAAAgAVpZAABGAVrbAADGAAAwAVubAADGAVyPAVxZAAA2AAC8AAAMAV3nAV2bAADyAAGQAADSAAAuAWTRAV8bAADyAWCZAV_PAADmAWBBAADcAAAMAWMPAWFBAAAGAWLLAWINAACaAWKXAADwAAHWAACsAWSLAWPNAACaAWRXAADwAAEKAABiAWVbAADyAWtdAWiBAWZZAABGAWhPAWcXAAAgAWgNAWfLAACaAAAUAABkAAAwAWsLAWlNAACaAWrXAWqPAWpZAAA2AAC8AAAMAABkAAAUAAGQAX4RAXRJAW4bAWzNAACoAW1LAAFIAW3XAAAmAAAuAXMPAXDBAW8NAADqAXCdAW_XAAAgAXBLAADsAAAuAAIQAXLZAXGNAADoAXILAADkAXKXAAA2AAAuAABuAXQZAXPBAADcAAAMAAEQAXpBAXgdAXbXAXWPAAAgAXYZAABGAXabAAAmAAEQAXfNAXeLAACaAAAAAACEAXobAXjXAAAmAXnNAXmLAACaAAAAAACEAAIQAX3LAXsNAACaAX2XAXvbAAAmAX1dAX0PAXzZAAA2AABuAAAMAAIQAACEAAAAAAAQAAAWAcuVAX9XAAAeAZ5NAY2RAYBJAACMAY1LAYETAAAcAYaFAYHHAADWAYJDAAIsAYTPAYMbAAEOAYOZAAB4AYSBAYRdAAFAAADGAABuAYZBAYWbAAEOAYYZAAC2AAESAAHoAY0DAYdHAAASAYrdAYkZAYhBAAA4AYjPAABmAAAMAYmbAAEOAYqBAYpPAAAGAAESAAD-AYznAYwZAYvbAAEOAABMAYybAAEOAABMAAB8AABUAACIAZ4TAY5LAAAcAZ3JAZeDAY9HAAD8AZPdAZAbAAB0AZIPAZDBAAA0AZFFAAFWAZHZAABmAAD-AZKFAAFWAZOBAZNZAAEGAAAwAADYAZVPAZSBAAG8AZUZAAB4AABGAZdnAZYbAACoAZcBAZbFAAFWAABMAAHOAACSAZoPAZhZAAB4AZjbAACoAZnFAZmBAAAMAABuAABUAZqbAACoAZ2BAZvHAZuZAADcAAAwAZ1dAZ0FAZzZAABwAAAwAABUAADGAAAGAACIAABaAbxRAZ8bAAEOAa0DAaZZAaAHAAASAaCBAAB6AaOTAaFFAAAQAaNdAaIPAABmAaMJAaLLAAAUAADAAAIcAABMAaYnAaRPAAB4AaXFAaWJAaVLAAAAAAAuAAGOAAAMAAF4AapTAacFAAAQAakLAafJAAAUAajBAaiPAAAGAAEKAAD-AaoBAanPAAAGAAEaAAD-AazPAayJAaxLAauFAAAAAawBAAAGAAD-AAAuAAGOAAESAbwFAbLPAbATAa5HAAAWAa_dAa8ZAABmAa-BAAAMAABuAADGAbKJAbJLAbEHAAE0AbGZAAB4AbIBAACqAABuAAAuAAGOAbjTAbYJAbPLAAAUAbXBAbSHAAAWAbWdAbVZAABwAAEaAADGAAIgAbinAbhBAbgZAbdHAAAWAbfdAABwAADGAAEKAADMAACKAbvJAbuBAbtLAboHAAE0AbsdAbrZAAIqAAESAADGAAAuAAHoAAGOAABUActTAcsLAcrJAb2bAAEkAcSPAb_HAb6ZAAB4Ab8BAAAOAb-DAAC-AABuAcNdAcCZAABmAcIBAcFDAAE6AcHFAAAMAABUAcMDAcLFAAAAAAD-AABuAcRDAcQFAAAAAABMAADGAceDAcVFAAAAAcdBAcYHAAC-AccdAcbZAAEiAAAwAABMAADYAcqBAcjHAciZAADcAAAwAcpdAcoFAcnZAABwAAAwAABUAADGAAAGAABkAACOAABaAiWHAfpTAeGFAczXAAFUAdNNAc2LAADWAdMJAc5RAAIyAc7DAAD8AdJdAc-bAAB0AdEZAdBBAABGAdDPAABsAAAGAdIBAdHPAAAMAAAwAABuAdLbAACoAAGQAACIAdvRAdQbAAI8AdePAdTZAAFGAdZJAdWBAAAMAdYDAAAQAABuAdbBAAAMAddDAAAQAABuAdoJAdhLAAAUAdnZAdkBAADcAdmDAAAQAAIgAAEaAduZAdrBAADcAdtDAAAQAADMAAEKAeFJAeELAdzbAAHsAd7PAd2ZAAFGAd4BAAAMAd6DAAAAAABuAeDdAeCZAd_BAABGAeBDAAAAAAAGAAAwAAGQAACOAABkAfoDAepRAeONAeLJAAD8AeNLAAD4AACIAeQXAADwAeaZAeTPAADmAeVBAADcAeZJAeYLAAAUAADAAAIcAecbAADyAekJAefLAAAUAejBAeiPAAAGAAEaAAD-AeoPAenBAAAGAAD-AAEKAfJJAesNAAD8AeubAADyAe6XAe1PAeyBAAAiAe0ZAAA2AAD-Ae5ZAe4BAADcAADYAAAwAfCZAe9BAADcAfBLAfAPAAEyAADYAACOAfILAfHPAfGBAAE6AAD-AAAwAACOAfLbAADyAfndAfcBAfTXAfQPAAAgAfSZAABGAAAwAfbNAfWZAABGAfaLAfZPAAAIAAAwAACIAABkAfmLAflPAfkZAfhNAACeAfjXAAA2AABkAAD-AADYAACIAAGQAABUAh9dAgmDAgHNAfuJAADCAgGRAfxXAADwAfzbAADGAf9ZAf2BAABGAf8LAf5FAAACAf7PAADmAAAMAACIAgFLAgAFAAACAgEBAgDPAAAGAAESAAD-AACIAABaAgLXAgKRAADwAABaAglRAgObAADGAgaZAgRPAADmAgTBAABGAgZJAgYLAgXFAAAAAAAMAAAuAAGOAgkJAgjLAgeFAAAAAgiBAghPAAAGAAESAAD-AAAuAAGOAABaAhQBAgxXAgqPAAAgAgsZAABGAgwbAgvRAAAmAABaAAESAhBNAhAFAg1LAAACAg_JAg-RAg5PAAAEAg7bAAB0Ag9ZAABGAAESAABaAACIAABUAhPLAhOJAhNFAhGZAABGAhIbAABKAhMRAhLPAACqAAESAABaAABUAAGOAAAuAh8FAhpLAhUNAAACAhoPAhfXAhYZAAA2AhebAhbJAABKAhdRAAAmAABaAABuAhnJAhibAABKAhmRAhlZAAIeAABuAABaAAGOAAHoAh7PAh6RAhxXAhubAAAmAhwZAAA2AABuAh5NAh4JAh1bAAB0Ah3ZAADoAABuAACIAAAuAABaAAHoAABUAiVRAiCDAiBbAADyAABqAiUbAiFXAAAmAiTnAiSFAiNLAiKNAADWAiMJAAHsAAGOAiRJAiQNAACoAAAuAACIAABUAAF4AABqAABaAl8RAktTAjaFAibDAAAQAipXAiebAAAmAikZAihPAAA2AijBAAFiAAAOAioBAinPAAAMAAHCAABuAjVNAi8PAixZAiuJAADoAiwLAACeAACIAizBAAAMAi7bAi2JAACoAi6dAi5LAAEAAACIAABGAABuAjMdAjLBAjEJAjBbAAB0AjDZAAH8AAHCAjKLAjHZAAC2AjJbAAEAAAHCAACIAAAOAjUnAjTZAjSBAjRbAAC8AADGAAAOAABmAAHUAjZJAjYLAAAUAAHyAACWAjuXAjdbAAAmAjtdAjmZAjhPAAA2AjlDAjkBAACCAAAOAABUAjsDAjrBAjqPAAAGAAEEAAD-AABUAABMAkoNAkVdAkCJAjzbAAB0Aj7ZAj6DAj3BAAEGAj5PAADoAAAOAABUAkBDAkABAj_PAAAGAAEEAAD-AABUAkUDAkTLAkMPAkHZAACeAkJBAAAGAkLbAAEAAAD-AkSBAkPZAAEIAkRbAAEAAAEEAAAOAACIAABUAknnAkmbAkZJAACoAklDAkgPAkdZAAAwAkfBAAAGAABGAkkBAkjZAABuAABmAAAOAABUAABMAAGGAksLAkrJAAAUAAEMAABAAl7DAlQbAkxXAAAmAlPFAlINAk1JAACoAk_BAk-LAk5ZAABuAk7PAAAGAk9dAAFgAABmAACIAlHPAlGLAlDdAAFgAlFZAAAwAABGAACIAAAOAlOnAlNJAlMLAAAAAAAuAAGOAAF4AAAWAl6dAlzZAlYXAlVPAAA2AlXBAACCAAAOAlsNAlhBAlcJAAEGAlgFAlfLAAC2AACIAAAWAlrFAlqPAllJAADoAlpLAlonAAF2AAF4AACIAAAOAAAWAlyFAlxJAlwLAAAAAAAuAAGOAAAWAl5FAl4PAl3BAAAGAAHuAAESAAAWAABqAAHeAnsFAnrDAnqTAmvJAmWbAmDNAACoAmFLAAAAAmVXAmOPAmJZAAA2AmLBAAAMAmNdAAFeAABGAmUBAmRZAABuAmTdAAFeAABmAAAOAACOAmiBAmZPAAAMAmhZAmcNAAFkAmeXAAFiAmgLAAAAAACOAAAwAmudAmtPAmsZAmnNAAFcAmpXAAA2AmrLAAAAAACOAAEsAAAOAAGQAnRdAnAXAm5PAm0ZAAA2Am2BAAAMAm4bAAFeAAEsAm7bAAFeAm_BAm-ZAAFiAAAwAAAOAnQNAnPLAnIZAnFBAAC2AnHPAACeAAAOAnKbAAFgAnOBAnNPAAAMAAAwAAEsAACIAABkAnpnAnePAnVBAAAMAndZAnYXAAA2AncNAnbLAACeAACIAABkAABGAnoZAnnBAniXAAFiAnmNAnlLAAC2AACIAABkAAAOAABmAAHaAABaAAASAAEeBCZhAxwVAnxRAABgAsDTAn0jAABcApQDAn3HAADgAohdAn6bAABWAoEJAn9LAAEmAoDXAoANAAIIAoCnAAAoAACGAAAmAogNAoRnAoILAADSAoKFAAFYAoOPAoNXAAAoAAAmAoQXAAAoAAAmAoZPAoUBAAEqAoWFAAFYAoYZAABmAACwAofZAocBAAA8AoeFAAFYAACuAAAwAACoAojFAAFYApPnAo4NAonXAAAoAoxPAoqJAACKAowbAotBAAEqAovZAAGiAABGAAAmAo3BAo2ZAo1bAABuAAAmAAA2AAAgApEPAo7BAAEqApDLAo-JAAEmApCbApBXAAAoAABkAAB0AAACApIJApHLAAEmAAACApObApNBApMZAABuAADoAAAEAAB0AAIEArIbAqLJApULAAEmApwNApXXAAIIAplZApaPAAGiApkBApddAABWApfFAAGkAphHAAGmApjnAACKAAFmAAAGApndAABWApvPApuBAprHAAAOAptnAACKAAFmAACCAAA2AqEFAp7BAp0ZAAGkAp2PAAAMAp6XAp5nAAAoAACGAAA2AqDPAp-ZAAGiAqAHAAAWAqCdAABWAABGAAAGAqGdAABWAqKnAqJXAAAoAADIAACGAqhZAqOdAABWAqUHAqRBAAGmAqTPAAGiAAAGAqgNAqXPAAGiAqfBAqaFAAGkAqenAqdLAAGuAAAAAAIEAAAGAADCAq_NAqwXAqlLAAAuAqvFAqoHAAAWAqqdAABWAquBAqtPAAAMAAImAABGAAAAAq-PAq9BAq0FAAAMAq8LAq3dAABWAq5HAAAOAq7nAAGuAAFmAAAAAACCAAA2ArHBArGPArDHAAAOArFdAABWAADCAADoAAFkAsCXArhNArMLAAAuArOJAAIIArgFArRHAAAWArZPArYdArVZAABmArXBAAAMAABuAADGArfBAreZArddAABwAADGAAAwAAAGAAAAAsBJArkLAAEmAr2FArnHAAAWArvPArudArrZAABmArtBAAAMAABuAADGAr1BAr0ZArzdAABwAADGAAAwAAAGAsAdAr7BAr6nAAAoAACGAr_PAr-ZAABmAABuAAAGAAFgAACoAAAmAwbXAuOPAtDDAsIHAADgAsKBAAEqAsgdAsNbAABWAsXJAsQnAAAoAsWjAsTFAABUAsVZAABmAAC8AAI0AsZnAAAoAsfjAscFAABUAseZAABmAAC8AAI0AswNAsjJAAIIAsvLAsmjAAByAsonAAAoAsuFAstZAssbAAEYAAI0AABGAAIEAAAUAs-FAs5JAs0LAAAAAs4bAs3ZAAGiAABGAAEAAs9bAs8ZAAGiAABGAAB0AtCbAtBZAAGiAABGAAIoAtrJAtGNAAIIAtqFAtXjAtKHAABOAtMBAAFCAtSdAtPZAABmAtRbAABWAABuAtWZAtVbAAGiAADGAABGAtnbAtaZAAGiAtcdAABWAtiBAtfHAAAOAthnAAAoAAIiAtmHAtlLAADQAAEIAABGAtpnAAAoAAI0AAAQAuNFAt6dAtvZAABmAt3BAtyjAAFCAt0nAAAoAt2bAABWAAI0At5bAABWAABuAuENAuDLAt-HAABAAuAjAAByAuCnAAAoAAIiAAAUAuMbAuLHAuIBAAAOAuKZAAGiAAEGAADCAAB0AAAQAvSJAuRNAAIIAu9FAuaHAuVjAABOAuXLAADQAuZnAAAoAACGAuodAudbAABWAunZAukjAuhBAAA-AujDAABUAAAGAumnAAAoAAI0AAAwAuyLAurDAAAAAuxBAuwZAuvbAACsAADGAAImAAAGAu8ZAu7BAu6bAu3jAAD-Au5nAAAoAACGAAEAAAAIAACeAvRDAvAHAADgAvIdAvDbAABWAvHBAvGZAAA8AAAwAAAMAvQLAvPBAvOZAvNbAABuAAIoAABsAAAMAAACAAAQAv4DAvtbAvWHAADgAvYdAABWAvkZAvbBAABuAvjLAvenAAAoAviNAvhjAAByAAIkAAAEAAAUAvsNAvrFAvojAABUAvqnAAAoAAFqAABsAADoAv3NAv2LAvxHAADgAvzjAAByAv1nAAAoAAI0AAAUAACoAwaFAwLNAwKLAv9HAABAAwFdAwEBAwBZAAD0AwDbAABWAAAwAAAGAwHjAAByAwJnAAAoAAIiAAAUAwRdAwQZAwPbAABWAACoAADoAwZZAwYHAwXbAwWBAAGmAAAGAAB0AADCAADoAAAQAxvbAw0DAwfHAADgAwhdAABWAwzFAwuPAwlBAAEqAwrJAwoLAAAAAwqZAAGiAABGAwtZAAGiAABGAwyZAwxBAABuAAAgAAA2AABYAxuFAxVZAw4dAABWAw-HAw7PAAGiAw9BAAGmAAAGAxKJAxBPAAGiAxJBAxInAxFLAACsAxHNAACKAAAuAAFmAAAGAxUNAxNPAAGiAxTBAxSLAxRnAAGyAAFmAAAUAAAGAABkAxtPAxsBAxZHAAAOAxjJAxcLAAFEAxgnAxfNAACKAAAuAxijAAFCAAF4AxldAABWAxrNAxqLAxpnAAGwAAFmAAAUAABkAACCAAA2AAAQAAAmA6edA1hHAx0DAADgAzgFAx3bAABWAylRAx-PAx7BAADeAx9ZAAHSAABuAyATAADiAyMLAyJNAyEnAAAsAyGXAADUAyIjAABOAAF4AyLJAADQAACoAygXAyZJAyQnAACSAyWZAyTjAABOAyVNAABkAACGAyYNAABkAACeAyfZAycjAABOAyenAACSAAF6AABiAykZAyjBAABGAAISAAA2AzfXAy8nAypTAAB8AyvLAysNAAAsAyuJAADQAACoAy3PAyyBAAGSAy2JAy1ZAAF8AABuAAAUAy7ZAy6BAABGAAAGAAAwAzQZAy_jAABOAzHLAzCBAABGAzGPAzFTAABsAAI0AAAGAzPJAzKBAABGAzOPAzNNAAGWAACGAAAGAAF6AzePAzdBAzUjAABOAzYLAzXTAAAMAAI0AzcJAzbNAAGUAACGAAF6AABuAAAwAAAmA0YBAz9RAzkPAADeAzmZAABGAz6TAz5XAzqnAACSAzyJAztLAAAUAzvNAABkAzxjAABaAACGAz4LAz1NAAAuAz3bAABWAACoAAAAAAA2Az8bAABWAAEQAz_bAABWA0XTA0WXA0TPA0MJA0FjAAE-A0HNAAGUA0JLAAE8A0LnAAGSAACGA0OnAAGSA0SLA0RNAAAuAACoAAAAA0VZAABGAAAwAAAmAAAQA1eZA01PA0cRAAHSA00TA0rJA0gbAABWA0qXA0jNAAGWA0ljAAGYA0nLAAEuA0pnAAF8AACGAAAmA0tbAABWA0zXA0yLA0xNAAAuAACoAAAAAAAmAAAQA1dRA1IJA1HTA06LAAAUA1CXA09nAACSA0_NAABkA1BjAABaAACGA1GNA1FbAABWAAISAADAAAAMA1cTA1TXA1MnAACSA1SLA1PNAAAuA1RbAABWAACoAAAAA1bNA1aLA1XnAAH2A1ZbAABWAAISAAAAAADMAAAMAAAGA1gbAABWAABuA3hZA2uRA1lPAAHSA2tBA2EFA1pbAABWA1rTAAH0A15JA1uLAAFKA1wjAAA-A12nA1zNAACKA11XAACSAAAuA14DAAA8AAI2A17DAAA8A2DLA2CNA1_jAAA-A2BnAAHmAAI2AACoAAC-A2sTA2HjAABaA2ZnA2QNA2LLAAH2A2NJAACKA2PDAAA8AAAAA2SbAABWA2YJA2VLAAAUA2XXAACSAABAAACoA2jLA2iXA2dJAAAUA2fbAABWA2hNAAAuAACoAAGGA2lbAABWA2rJA2qNA2pXAABkAAGGAACGAAF6AAAWAAAOA3gDA2xbAABWA3JJA20BAAA8A3IPA3HXA3ATA25NAAGWA27jAAGYA29LAAEuA2_nAAF8AACGA3CnAAF8A3GjA3FFAABUAAAWAAI0AAAmAAAOA3fXA3MBAAA8A3ePA3XTA3QjAAGYA3ULA3TNAAAuAACoA3WnAAF8AAF6A3dFA3anAAF8A3cjAABUAAI0AAAWAAAOAAAmAAASA3jbAABWA53BA5KPA4jRA38FA3pjAADYA3rDAAAGA3tTAAAMA37nA32JA3xNAACKA3zLAACqA31XAACSAAAuA36LA35NAAHcAACoAAC-AAI2A4iTA4PJA4ALAAAUA4IXA4DNAABkA4FjAABaA4HnAACSAACGA4KjAABaA4ONA4NnAACKAAGGAABAA4ZXA4SnAACSA4UjAABaA4YLA4XNAAAuAACoAAF6A4hLA4gNA4dnAAH2A4fjAABaAAGGAACoAABCAAAWA5JXA5IDA43JA4oNAADMA4wTA4rjAAHoA4tLAAE6A4vnAAIuAACGA42FA4zjAABUA41nAAIuAAI0AAAWA5BTA46jAAHoA4-LA49NAAAuAACoA5AnAAIuAAF6A5HFA5EjAABUA5GnAAIuAAI0AAAWAAASAAAmA52RA5hTA5gXA5XNA5QLAAAuA5SJAABkA5WDA5VFAAAQAAECAAHCA5ZjAABaA5fJA5cLAAAUA5enAACSAACGAACoAAA2A51XA5sJA5lNAABkA5rFA5qDA5pLAAAAAACeAAHCAAAWA50LA5zDA5yNA5xFAADIAAAWAACoAAHCAABiAAA2AAAwA6dRA6cXA6NTA6ENA59LAAAuA5_JAABkA6DFA6CDAAAQAABuAACsA6MDA6HFAAAQA6LLA6KJAAAUAACoAAC2AABuA6XLA6WDA6VFA6SNAADIA6UJAAAAAACoAAAWAABuA6bJA6aNAABkAAGAAAF-AAF0AAEsA-aHA8jRA7UTA6jFAADiA6tNA6sXA6nLAAAuA6pJAABkA6rDAADgAAAAAAAaA7FJA6wLAAAUA66BA6zPAADeA65XA62jAABaA64nAACSAACGAAAaA7EZA69jAABaA7DPA7ADAADgA7CbAAAwAAFgAAFAAAC2A7TbA7MBA7JPAADeA7LZAAGmAABmA7ODAADgA7SZA7RPAAAwAAA0AAEGAAB0A74NA73XA7gFA7ZLAADUA7bJAABkA7djAABOA7fnAACSAAJSA7iJAABkA7sBA7lDAADgA7rbA7oZAAGmA7qPAADeAABmAAIQA72ZA7vDAADgA71LA7yjAACOA70nAACSAAJSAAAAAABwAAAaA8iLA8TJA78FAADQA8IPA7_BAADeA8BDAADgA8HXA8GZA8FbAAAwAAIQAABwAAAaA8SZA8LDAADgA8RXA8QBA8PbAAGmAAIQAAAMAAAaAABmA8hbA8WDAADgA8cBA8ZZAAGmA8bPAADeAABmA8gZA8fPAAAwAAA0AAEGAAB0AAAYA9lJA8mDAADgA9kbA9NZA88FA8rBAAGmA8tLAADQA8zNA8yXA8xPAAEKAAAGAAAaA87TA82jAABOA86XA85nAAHGAACGAAAaAAAYA9MTA9DLA9APAABiA9CBAAGmAAAGA9LNA9KXA9HPAAEKA9JBAAGmAAAGAAAaAAIwAAAQA9jBA9iPA9ZFA9STAAAMA9ULAADQA9YNA9XXAAGUAAAaAAAYA9hTA9cLAAE8A9gNA9fXAAGUAAAaAAIwAAAQAABmAAA4AAGQA-ZNA-YbA9pDAADgA-FZA9-FA9tBAAGmA9vjAABOA93LA92XA9zTAAAuA91nAAJQAAJSAAAaA99TA98XA97nAAHGAAHYAAAaAAAUA-ETA-DLA-CXAAAuAAAaAAAAAAAQA-XBA-WPA-PFA-KTAAAMA-OLA-NXAADAAAAaAAAUA-VTA-ULA-TXAAAuAAAaAAAAAAAQAABmAAA4AAGQAAIUBAYNBAXXA_YRA-9TA-gLAAAuA-iJAABkA-2FA-tPA-mBAAAMA-oDAAAQA-sbA-rZAAAwAABGAADGA-vDAAAQA-1ZA-0bA-zBAAC8AAAOAADGAABmA-8bA-5jAABaA-7nAACSAAIEAABKA_XFA_ELA_BjAACOA_DnAACSAAJSA_GJAABkA_WDA_PBA_KPAAAGA_OZA_NbAABuAABoAABmA_VZA_SjAABUA_UnAACSAAJSAABGAAC-AAAWBAWDBABFA_qBA_lPA_ejAABUA_gJAADMA_iLAADAA_kTAAAMAAAUA_pbA_oZAABuAABmAAGQBAAbA_zLA_ujAABUA_yPA_xZAAEYAABGAAAOA__PA_6JA_3TAACEA_5ZAAEKAABGA_-TA_9ZAAEQAABGAAAUAAAOAAGQBAVTBAELAAAuBAUJBANBBAIPAADMBAMZBALbAABuAAGQAABmBATZBASPBARbAAEKAAGQAAAOAABGAAE0AAAWAAASAAAaBB0JBBHLBAwRBAdTAAAUBAvFBAoPBAhBAACqBAjDAAAABAnZBAmbAAAwAADGAABGBAuXBArjAACIBAtnAACSAAJSAAAaAAAWBBGDBAzFAAAABBFTBA8PBA3BAAE6BA7ZBA6bAABiAAGQAABGBBEXBBDBBBCZBBBbAABuAAGQAABmAAAOAAAaAAAWAAASBBzFBByTBBfRBBWPBBNBAAAMBBVZBBQjAABaBBSDAAAQBBUbAAAwAADGAABGBBeXBBZjAABaBBdZBBcnAACSAACGAABmAAAaBBpPBBoDBBjBAAAMBBnbBBmZAAEQAABGAAGQAAASBBxZBBwBBBvbBBuDAABuAAASAAGQAAAOAABmAAAYAAACBCYRBCXDBCWbBCFFBB6TAAAQBCAPBB9BAAAGBB_ZAAAwAABGBCEZBCDBAABuAAAOAABmBCVTBCMPBCJBAAAGBCLZAAAwAABGBCUXBCTLBCSBBCRZAABuAABmAAAOAAACAAAaAAAWAAB0AADCAAIUBXpjBOSnBJddBGAHBCfFAABOBDtTBCiVAABcBDCDBClRAAD6BC1JBCoNAACQBCwPBCrBAAE-BCtLAAEUBCvZAAGYAAC2BCybAADGBC0XAAF4AAAmBC9PBC4BAAE-BC6XAAF4BC8bAADGAAAmBC_bAADGBDBXAAF4AAAmBDYPBDFBAAE-BDHZAAGYBDRNBDKLAACGBDQJBDNRAAH4BDPXAAF4AACCAAAABDXJBDWLBDVbAAEWAABuAAC2AAFkBDaXAAF4BDeBBDdZAABGAAA2BDmNBDlRBDiJAAH4BDkLAACGAAAAAAAGBDsJBDrLBDqRAAAUAAAGAADAAADMBFdRBEwJBEBNBDyDAACQBD0bAAHqBD6PBD3BAAHEBD5ZAAGEAABuBD8XAABkBEABBD_ZAABGAAA2AAAMBEdPBEOZBEFVAABmBEHBAABGBEJDAAImBELLAAHQBENXAAF8AAAuBEUBBERLAADsBETXAAGSAAAuBEcLBEXVAAB2BEZDAAEUBEbbAAEWAABuAAC2BEpLBEgVAAB2BEibAAEWBEkDAAEUBEoBBEnZAABGAAEQAAAMBEvXBEuZBEtBAABGAAAMAACeAAAuBFAXBEzbAAAyBE1DAAFmBE7ZBE4PAAF8BE6BAABGAAAMBE_BBE-PAAGSAAEQAABuBFSZBFJDBFEbAADGBFGBAABGBFIPAAImAAAMBFLBAABGBFRPBFQLBFPNAACGAACEAAAAAAAMBFcPBFbBBFWDAAAGBFaLBFZNAACGAACEAAAAAAFiAAA2BF_DBFwJBFhNAACQBFjbAADGBFvXBFqPBFnBAAGSBFpZAAF8AAC8BFuBBFtZAABGAAAwAAAMAAAmBFybAADGBF-XBF5PBF2BAAGSBF4ZAAF8AAC8BF9LBF8NAACGAACoAAAUAAAmAAAQBGkVBGDTAABcBGVRBGMJBGHLAAB2BGJNAAGKBGLXAAAoAAAuBGOXAAAoBGQbAAGQBGUNBGTLAACGAAFwAACoBGXXAAAoBGjbBGeJBGbLAAEWBGdNAAHqAAAuBGiNBGhLAACGAAAUAABkAAAmBHyZBHNPBGoTAAGYBHMFBG9RBGsbAAAwBG2JBGvNAAGEBGxBAAA-BGzLAAHQBG1XAAF8AAAuBG8NBG5LAACGBG7XAAF8AAFwAACoBG_XAAF8BHHJBHGbBHDLAAEWBHFDAAFQAAASAAAmBHLLBHKNAACGAABkAAAUAAAWBHxBBHQFAAA-BHwTBHjRBHaJBHVNAAH4BHXLAAAUBHZXAAF4AABABHcXAAF4BHeDAABIBHiLBHhNAACGAACWAAAABHlXAAF4BHrJBHqbBHpDAABuAAASAAAmBHvLBHuNAACGAABkAAE0AAAWAAAOBIeXBH1TAAF4BIdFBH8bBH5RAAAyBH7DAAFQAAASBIOBBH_PAAICBIHLBIGDBIDNAACGBIFJAAAAAACoAAHCBINJBIMRBILNAABkAACeAAAwAABiBIcDBIVLBISNAACGBIUJAAAAAACoBIbJBIaNBIZRAABkAAEsAAGAAAF-AABuAAAWBJcBBJbPBJGRBIzFBIqJBIlLAACqBInNAAHiBIpTAAAMAAAuBIsDAAAGBIyNBIvLAACGBIxTAAAMAAC-AACWBI9LBI4JBI3TAAAUAAAWBI6NAACGBI8DAAAGAACWBJDJBJCNBJBTAAH4AAAWAABABJFDAAAGAAAABJSJBJRbBJKLAAEWBJOFBJNDAAFQAAASBJQNAAHqAABAAAAmBJaNBJVLAACGBJZFBJYTAAAMAAAUAAE0AABkAAA2AAF0BLPVBKMHBJhTAABcBJjFAABOBJlXAAAoBJ9DBJsJBJpLAAEUBJrNAAJKAAAuBJ4bBJvRAAASBJ3NBJ0BBJzLAACGAAAUBJ2LAACGAAAUAABkBJ8NBJ7LAACGAABQAAB0BKLbBKKRBKFPBKCZAAAwBKEBAAAOAAFiBKJBBKIZAAEsAAA2AAAMAAAQAAFeBKOXAAAoBKQTAABcBLOFBK9JBKoPBKVBAAFCBKdLBKYDAAAABKcZBKbbAAGoAADGAABGBKnZBKibBKhNAAGeAAAuBKmRBKlDAABeAADGAAAmAABGBK8BBKxLBKsDAAAABKwZBKvbAACsAADGAAA2BK7ZBK2bBK1NAAGcAAAuBK6RBK5DAABeAADGAAAmAAA2AAAgBLHNBLALAACGBLGbBLFDBLERAABeAAAUAAIWAABQBLNbBLMDBLLRAABeAABkAADCAAB0AABYBMvHBL-NBL9XBLUTAAF4BLWFAABOBLsDBLZJAAJKBLbLAACGBLrRBLkBBLjbBLgZAABuBLiPAAAGAABmAABoBLqZBLpPBLobAAAwAABoAAAMAABwAAAUBL8RBL7bBL0ZBLxJAABkBLzLAACGAAAABL6BBL3JAABkBL5LAACGAAAAAABwAAIQAAAQAAAaBMuXBMBTAAF4BMZJBMEFAABOBMYLBMHDAAEUBMXRBMQBBMLPAADsBMPZBMObAAJCAAIQAABmBMWZBMVPBMUbAAAwAAIQAAAMAABwAAAQAAAYBMtbBMcFAABOBMsDBMlZBMkRBMhBAABuBMjPAAAwAAAMAAIUBMrBBMqPBMpRAAAGAAIUAABmAABwAAJGAAB0AAAaBORXBNiNBMzTAAF4BNhFBNGBBM3PAAICBM5LAACGBNBbBNAZBM9JAAGcBM_DAABuAAC-AABmBNFRBNEJAABkAABoAAGQBNURBNJLAACGBNLJAABkBNTZBNSDBNRPBNQbAAAwAABoAAAOAAC-AABGBNgDBNfbBNYLAACGBNePBNdJBNcZAAEKAABGAAAUAAAOAAGQAAASAAAWBNkTAAF4BOQFBN_JBNyBBNpPAAICBNxZBNwLBNtDAAAABNvbAACsAADGAAAYAABmBN-ZBN9LBN2DAAAABN8RBN7PBN6bAAAwAADGAAAOAAASAAAYAABGBOPbBOIBBOHDBOEPAAICBOGZAABuAABmAADCBOOZBONPBOMRAAAwAAIUAAAOAABGAAB0AAAWAAAaBTCdBTBbBQQZBPNRBOYPAAAwBOaVAAGQBOiFBOdDAAFQBOfBAAA-BOhHAABOAAAOBOoDBOlHAADGBOnBAABuAAAOBO4JBOrLAAEWBOzBBOuHAABGBOyNBOxXAABkAAIGAAG-BO3XBO2NAABkAAG-AAIuBPEBBO7HAABGBPDNBPCLBPBTBPAXAAAuAAIGAAAWAAAAAACKBPMNBPLTBPKXBPJLAAAuAAAAAAIuAAAMAACKBPZFBPQDAAFQBPSBAAA-BPYPBPVVAABmBPXHAABOAAASAAAGBQFDBPwJBPdLAAEWBPfHAADGBPnVBPiTAABcBPmNBPlXAADuAACSAAIYBPvNBPqBAABuBPuPBPtTAAGYAAAWAAAOAAIOBPyHAADGBP8VBP1TAABcBP7NBP4BAABuBP6PAABmAAAMAACKBQELBQDTBQCNBQBXAAAuAACSAACKAAAWAAE0BQPTBQIVAABcBQOHBQLPAAGYBQNBAABGAAAGAAASAAAQBRwDBQ_RBQUFAAFQBQWHAADGBQYVAAGQBQsBBQbPAAAGBQlLBQeJAAEWBQkNBQjTBQiXAAAuAAA2AAAWAACKBQrNBQqJBQpXAABkAAA2AAGqAAG0BQ2LBQ1TBQwJAAAUBQ0XBQzNAAAuAACKAAF0AAAWBQ-NBQ9PBQ8XBQ7JAABkAAFsAAF0AAAOAAC2BRXJBRCLAAEWBREFAAFQBRWXBRPNBRIVAADuBRKHAADGBROBBRNPAADMAAB-AAIMBRVTBRSHAADGBRUVAABcAAIOAAIYAACSBRvPBRaFAAFQBRcHAADGBRmVBRlNBRgTAABcBRkLBRjXAAByAACSAAAUAACKBRuLBRtXBRsNBRrTAAAuAAAWAACKAACSAAE0AAB-BSwRBSPJBR0VAAGQBSCHBR3FAABOBSBBBR6PAAHOBR8LAAEWBSANBR_XAABkAAA2AAG-AACABSOPBSNBBSGFAAHkBSILAAEWBSMNBSLXAABkAAIGAAG-AACAAAHABSvBBSgPBSTFAAHkBSVVAAGQBSXHAAHOBSfNBSeLBSdTBScXAAAuAAIGAAAWAAAAAACKBSiVAAGQBSuHBSlFAABOBStNBSsLBSrTBSqXAAAuAAA2AAJEAAAAAACKAAHAAACABTAPBS_BBS4FBS1VAAFCBS3HAABOAAASBS-TBS7VAABcBS9HAAE-AAASAAAQAACAAAB-AAFoBWcRBVJDBToVBTHHAAASBTJFAABeBTTLBTMJAAB2BTSNBTPXAAByBTRTAABcAABYAACKBTnNBTWTAABcBTmXBTZJAABkBThZBTgbBTdBAABuBTfPAAAwAAAMAABKBTlBBTkPAAAGAABsAABGAABYAAACBUYTBT_PBTsFAAAQBT2JBTvLAAAUBTxHAAD6BT1NBT0XAABkAAAaAAACBT-bBT5BAAAGBT7ZAAAwBT9HAAD6AABGAAFoBUXXBUONBUDFAAAQBUFHAAD6BUHJAABkBUNZBUMbBULBAABuAAAOAAFoAABmBUWJBURHAAD6BUTFAAAQBUVLAAAUAAACAACKAAAaBVANBU_XBUwFBUdLAADIBUfJAABkBUvbBUoPBUjBAAAGBUlHAABOBUnZAAAwAABGBUuZBUrBAABuBUtHAABOAAAOAABmAABoBU4PBUzBAAAGBU3ZBU2bAAAwAAFoAABwBU-ZBU9BBU8bAABuAAFoAAAMAABmAAAaBVILBVHJBVEHAAEUBVGFAAAAAAAWAACKAAAYBWbHBVwJBVlVBVOLAAB2BVQFAABOBVkNBVbBBVUPAAAOBVWXAABkBVaZBVZbAAEsAAFoAAA2BVjZBVeXAABkBViPBVhbAAAwAAFoAAIuAACAAAG-BVnFAABOBVvTBVqLAAAUBVuNBVtXAABkAAAaAAG-AAJABWaNBVzFAABOBWJTBV-BBV3VAABcBV5PAAE-BV9XBV8LAAAuAAAAAAAaBWIZBWDXBWCLAAAuAAAABWHPBWGVAABcAAAaAAIuAACABWTZBWSbBWRVBWOBAAEsBWQPAAAwAAAMAAJAAAFoBWZPBWYBBWXVAAAOAAJAAACAAAJEAACKAAHUBXoVBXnXBXGNBWrHBWiTAABcBWkFAABOBWqDBWnJAACWBWpLAAByAAAUAAAQBW9PBW8DBWvLAAByBWxTAABcBW7bBW2BBW1JAADMAAAUBW6JBW5ZAAEKAABGAAAUAAFoAAHUBXFZBXEBBXDbBXCDAABuAAHUAAFoAAIaAAB-BXmJBXRHBXKTAABcBXQLBXNDAAEUBXPFAABOAAAQAAIYBXlDBXiLBXbPBXWBAAEoBXabBXZZAAGoAABGAAFoBXhBBXgZBXfbAABuAAFoAAB-AAIaBXkTAABcAAIYAAHUAACKAACSAAHaBlhnBeIXBZpNBXuVAAAoBYwHBYPdBX6FBXzLAAAsBX1TAAB8BX5JBX4RAABkAABaAACIBYODBX9JAACQBX_RAAFmBYHBBYCZAABGBYGTBYFLAAAuAACIAABaBYNPBYMLBYLTAAAuAABaAACIAADYAABUBYZTBYSFAAHGBYYDBYVJAAJKBYXLAAAuAACIAABUBYvRBYcJAABkBYuLBYfFAAJQBYtbBYoBBYjZAAJCBYnDBYmPAAAGAABmAABUBYsPBYrZAAAwAABwAAAMAABqAACIAABaBZURBY3TBY0JAABkBY2LAAAuAACIBZLbBZKDBZDPBY8ZAAAwBY-JAABkBZABAAAGBZCdAAAyAABGBZJFBZGJAABkBZILAADIAACIAAAWAAHeBZTDBZSFBZPLAADIBZRJAABkAACIAAAWAAHeBZoTBZnFBZePBZZLAAAuBZdDBZcJAACEAACIAAASBZmDBZhJAACEBZlBBZkLAAAuAACIAAAOAAASAAEeAABaBcBdBawRBZtbAAAyBaLZBZ6HBZxDAAFmBZ5FBZ0TAAB8BZ2PAAF8BZ4BAABGAAHoAABUBZ8VAAAoBaKJBZ_PAAF8BaDTBaCLAAAUAAGCBaJDBaIFBaHLAAAAAAGCAAAWAAHeAACoBabDBaaLBaPHAAFmBaTFBaSJAAAAAACoBaVVAAAoBaZBBaYPAAAGAAEEAAD-AAGCBavFBakTBafHAAB8BajJBaiLAAAUAAGCAACoBauPBatBBaoHAAGSBasJBarLAACqAAGCAACoAABuAAESAABUBcATBbZFBa0HAAB8Ba2VAAAoBbCPBa5ZAAF8Ba7BAAAMBbBJBbADBa_LAAAAAAHIAAASAAHKBbOZBbNDBbMBBbHbAABuBbLJBbKLAAAAAAGCAACoAAAOAAASBbYBBbXbBbWJBbVDBbULAAAAAAHMAAASAADoAAAwAAAOBbnPBbcVAAAoBbmHBbfBAAGSBbhZAAF8BblbBbkDAADGAABUAAD-AAEeBb_BBb0ZBbzDBbsbAABuBbyJBbvHAABGBbxVAAAoAAEeAACoAABUBb-LBb3VAAAoBb9HBb8DBb7JAAI6AADoAABUAAEeAAHMAADYAABaBcDVAAAoBddTBdORBcrFBccJBcJLAAAUBcLDAAAQBcTBBcSbBcPZAAC8BcRPAAAMAABmAAGCBcbZBcWHAAHGBcaPBcZbAAAwAADGAAAOAAG6BcqbBcjBBcgZAAC8BciPAAAMAABmBclDAAAQBcpZBcoPAAAwAAA0AAEGAAB0Bc_JBcuLAAAUBc-bBc5BBc0ZBczDAABuAABUBc4PBc3DAAAGAABUAABmBc9PBc8ZAAAwAAC2AAFAAAGCBdNbBdIBBdHDBdEZAABuBdGPAAAGAABmAABUBdMZBdLPAAAwAAG2AAGaAAB0BdcJBdbLBdWHBdTDAAI6BdVFAAHGAABUBdaDBdZFAAAAAAEeAAASAAJMAAIUBeHbBeGRBdxBBdmDBdjZAABuBdlPAAAGAABmBdwJBdvFBduLBdrZAACsBdtPAACqAABmAAAYAABUAAFyBd9ZBd0PAAAwBd8DBd7FBd6LBd5JAAAAAAFyAAAYAAAMAAHoBeFDBeEFBeDLBeCJAAAAAAFyAAAYAABwAAJIAABaAABqBiQNBg_TBfwFBedLBeOVAAGuBecdBeRHAAAsBeXZBeUPAAH-BeWBAAHmAAAOBebBBeaPAAAMAAA2AAF0AAAaBfRdBfARBe_JBeiVAAGKBe0HBelDAAAQBetPBeoBAAAMBeqZAABsBesbAAHqAABuBevbAAHqBezBBeyZAABGAAA2AAISBe6PBe3ZAAGEBe5BAAAMAAF0Be-BBe9ZAAH6AAA2AAAOAACIBfQbBfFDBfEJAAHqAACIBfJBBfIJAAHqAACIBfPPBfOZBfNJAAHqAACIAACCAAAGAAAmBfvVBfUHAAAWBfiBBfXPAAAMBfhZBfcbBfbJAAGgAACIBfgDBffRAAAQAAAmAADGAAA2BfuPBftZBfobBfnJAAGeAACIBfsDBfrRAAAQAAAmAADGAABGAAAgAAAaBgaVBfzLAAGuBgZJBgYDBgHPBf-dBf5RAAGKBf7BAADOBf9bAAHqAAAmBgABAAI-BgCHAAJKBgGZBgFbAAGeAABMAABGBgRbBgKdAAHqBgMHAAJKBgQBBgPZAABuAAA2AAAgBgXRBgUHAAASBgWdAAGKAABMAAAmAABUAACIBgoHBgnDBgmdBgfJAACQBghbAADGBglRBgkLAAAqAACIAAAmAAAaAABUBg-bBg9RBgyPBgtZAAAwBgxBBgwDAAAGAABUAAF0Bg8dBg1JAAHqBg7BBg6DBg5ZAABuAAA2AABUAAAOAAAaAAEeAABEBiPbBhedBhdRBhEJAAHqBhUDBhHHAADGBhJVAAGQBhPBBhMZAABuBhOPAAAGAAA2BhTPBhSZAAAwAAF0AAAOBhcFBhbLBhYHAAAsBhaVAAGQAAHeAACIAABUAABaBh4DBhlHBhkVBhjRAAASAABaAAAaBhvBBhuFBhpZAABuBhtPBhsRAAAGAABaAAA2AABYBh3FBh2PBh1ZBh0RAAAwAABaAABGAAAgAABYBiOHBiHBBiGFBh9LAAJQBiFVBiERBiBPAAAOBiDZAAEsAAA2AABaAAAaAABUBiNZBiMPBiLRAAAwAABaAAHoAAJOAAI4AAA6BlYbBkpRBjgDBi9TBiWFAAAQBiqVBihPBiaZAAAwBicBAAAGBiedAAGQBigHAAASAABGBijdAAGQBinBBimZAABuAAA2BipHAAASAAAgBi0PBitBAAAGBivZAAAwBizHBiydAADGAAAaAAF0Bi4BBi3ZAABuAAA2Bi8dBi7HAADGAAAOAAAaBjRVBjIZBjBHAAASBjDdAAGQBjFBAABuBjHPAAAwAAAgBjQPBjLHAAASBjNBAAAGBjPdAAGQAABGAAA2BjfdBjUHAADGBjeFBjdLBjaBBjZJAAAAAAGOBjcJAAAAAAGOAAAuAAAWAAAaBkMJBj3LBjkTAAAUBj2FBjrdBjoHAABKBjqVAAGQAAHeBjxBBjwVBjvHAAE0AAI4AAAaBj1HBj0VAAE0AAAaAAI4AABUBkLTBkKFBj_BBj8ZAAC8Bj-PAAAMAAA2BkJPBkGdBkDHAAIoBkFVAAGQAAHyBkIZAAAwAAG6AAIgAABUAAAuBkoTBknFBkcBBkVHBkSZAAC8BkUPAAAMAAA2BkbVBkYZAAC8BkaPAAAMAAA2AACWBkidBkhPBkgZAAAwAAFkAADMBkmZBklPAAAwAADMAAEGAABUAAGOBlXLBlWJBlBDBkuFAAAABlATBk7BBk2VBkzZAABuBk1PAAE6AAA2Bk4ZAABuBk6PAAE6AAA2Bk_PBk-ZAABiAADaAADYAABaBlVTBlUFBlPZBlKVBlHBAACsBlJPAABiAAAGBlMBAACsBlOPAABiAAAGBlTBBlSPAAAMAAA2AACCAABUAABaAABkAACOBlgJBlfLBleTBldRAAAUAAAmAAA6AAGCAACoBq1TBn8FBmxRBmwbBlnDAAAQBmBBBlqZAAC8Bl6HBltPAAAMBlvdAAIoBl5XBl0LBlzVAAAWAABmBl4JBl3NAABkAACGAACIAAA2BmAdBl9VAAGQBl_PAAAMAAHAAAHUBmZdBmOJBmFLAAAUBmHVAAGQBmJHAAIoBmNXBmMNAABkAACGAAIGBmYZBmRPAAAwBmXNBmUHAAIoBmWVAAGQAAAOAACKAACABmvHBmuZBmlJBmeLAAAUBmkNBmhXAABkBmjPAAAwAAIuAACGBmtNBmsLBmpXAAAuBmrPAAAwAAIuAACIAACKAACAAAHUAAFoBn7XBncNBm1LAAAuBnbbBm6DBm5JAACEAACIBnKVBnDBBm-HAAAWBnCdBnBJAADuAACIAAHUBnJPBnIZBnHJAAEKAACIAACAAAAGBnadBnTBBnOPAAAMBnSZBnRHAABGAAASAAB-BnZPBnYZBnXHAABsAAASAACAAAAGAAHaAAFoBn6JBn5LBngDAAAABn4bBntZBnoHBnlVAAAWBnndAABKAAHaBnqBAACsBnsPAABiAAAGBnzHBnwVAAAWBnydAABKAAHaBn3BBn2PAAAMAAB-AACAAAFoAACGAACKAACSBpgLBovRBoubBotDBoCJAAAUBoaHBoPZBoGVAAASBoIdAADGBoKBAABuBoONBoNXAAAuAAAaAACKBoRdAADGBoZBBoUPAAAGBoYXBoXNAAAuAACKAAA2AACwBokBBodZAABuBohXBogNAAAuAACKBojPAAAGAAA2BosdBonVAAGQBorXBoqNAAAuAACKAAGGAAIEAABUAAFoBpfXBpebBpdDBpIZBo_JBo6VBo3HAAC-Bo5dAABoAAIEBo8PAABiBo-BAABuAADYBpFdBpCHAADGBpENAAAuAACKBpHNAAAuAACKBpUdBpTBBpQJBpNVAABoBpPPAAE6AAB-BpSNAAAuAACKAACwBpcBBpbVBpaPBpZHAAAOAAIEAAB-AAHaAACwAABUAAFoAACSBq0NBqzbBqMRBqLDBp4ZBpvHBpoVAAASBpqdAADGBpuJBptXAABkAAAaAACIBpxPAAAwBp3dBp0VAAGQBp2BAABuAAAOAAIEBqKBBp7PAAAGBqFdBp-VAAGQBqAHAADGBqEJBqDXAABkAAA2AACIBqJXBqIJAABkAACIAAA2AACwAABUBqyDBqhZBqYHBqRdAADGBqXVBqUBAABuBqWPAAHCAADYAAHaBqgVBqbBAABuBqfPBqedAABmAAIEAADYAAEeBqxBBqsVBqrPBqmHAAAOBqqJBqpXAADMAACSAACIAAB-BqwdBqvHAADGAAEeAAHaAACwAABUAAFoAACGBsfRBsebBrtdBrOZBrFDBq8HAADGBq-VAAGQBrEXBrBPAAAwBrDBAABuAAAOAAF4BrHVAAGQBrNHBrKPAAAwBrMBAABGAAHoAAHeBrsPBrXBBrSHAAHOBrUDAAAGBrWVAAGQAAHeBrrFBrqDBrhJBrcLAAAABrgNBrfXAABkAAF4AACGBrpNBrkHAADGBroXBrnLAADIAACIAAF4AACKAACAAACwAAFqBsNDBsCZBsBVBryHAAASBsAXBr5NBr2PAAAwBr4BAABuAAIkBr_LBr8BAABuBr-PAAAwAAIkAACGAAF4AAJSBsMPBsLVBsGBAAAGBsKFBsJHAAASAABGAACwAAJSAAFqBsdHBsWZBsVVBsSBAAEsBsUPAAAwAAHoAAJSBscBBsbPBsaVAAAOAAJSAAFqAACAAAHUAAFoAABaCxUfCWphCBajBzjnBuQTBsnRAABaBspbAAFoBtbdBs8DBstHAAHUBs1ZBswBAACABsyPAAFqBs0VAAJSAAAOBs3VAAJSBs7BBs6PAAHoAAAwAAEsBtIZBs_PAAFqBtBVAAJSBtHBBtEFAACwBtGHAABGAAASAAAGBtKVAAJSBtaHBtNXAAF4BtVNBtQLAACGBtUBBtTPAAIkAAAwAABuBtZPBtYBAAIkAABuAAAwAAASBt7ZBtePAAFqBt0BBthFAACwBtjDAACABttJBtmNAACKBtsHBtpXAAF4BtrLAACIAADIAADGBtzLBtwNAACGBtyXAAF4AABkAAAABt6HBt5DBt4VAAHeAAGQAAAGAAHOBuFDBuEVBt_HAAHeBuDPBuCBAAHoAABGAAAwAAGQBuPHBuOVBuJXAAF4BuNPBuMBAAAOAABuAAAwAAGQAADGBxKFBvnLBuUNAACGBuWbAAFoBu-RBuZDAABUBurZBucBAACwBuiVBufdAAHaBuhHAAEeAADGBukPAAB-BuqHBunJAACIBupXAACSAADMAAAOBu1HBuuVAAEeBu0BBuxPAADYBuzdAAIEAABmAABuBu9dBu4VAAHaBu8BBu7PAADYAAHCAABuAADGBvADAABUBvUZBvDBAACwBvTPBvKdBvHXAAA2BvJJAACIAABkBvSVBvRHBvOJAACIBvQXAAA2AABkAADGAAGQAAAGBveHBvdPBvYdAAIEBvcVBvbBAAAOAABuAAGQAAAwBvmVBvldBviJAACIBvkXAAAaAABkAADGAAASBwZRBvqXAACSBvsbAAFoBvuDAABUBwEZBv5dBvyBAACwBv0VAAHaBv2PAAB-Bv4HAAIEAAAOBv7BAACwBv_JBv-NAACKAAAuBwDVBwCPAAB-AAE6AABoBwOJBwJdBwINAACKAAAuBwNHBwMNAACKAAAuAADGBwUVBwTPBwSBAADYAABuAABiBwYHBwXdAAIEAABoAAC-BwbbAAFoBwdDAABUBxJJBwyHBwpBBwidAAIEBwoVBwlXAAGGBwnNAACKAAAuAAGQBwxZBwuXBwtPAAA2AAAGBwwNAACKAAAuAABuBw-ZBw9dBw2BAACwBw8PBw5XAAA2Bw7NAACKAAAuAAAGAADGBxIVBxHdBxGBBxDNAACKBxFXAAAaAAAuAABuAADGAAASAAAUByWRBxNXAACSBxtNBxQJAACKBxSLAACGBxsDBxVbAAFoBxhZBxcHBxZBAACABxbPAAB-AAAMBxgVBxfdAAHaAABKAAAWBxnHBxmBBxlPAAAGAABiAACsBxrVBxqdAAHaAABKAAAWAAAAByVLBxwbAAFoBySDByDVBx0dAAHaBx8BBx3PAAAGBx5ZAACABx7HAAASAABsByCPBx_ZAAB-ByBHAAASAABGAAAMByLBByGPAAAGByIZAACAByKJAACIAAEKByRHByOdAAHUByQJAACIAADuAAAWByUJAACIAACEAAAuByYbAAFoBziDBzJBByydBydHAAHUByfZAACABypJByiNAACKBykLAACIByoXBynPAAIuAAAwAAAuByxLBysNAACGBywXByvPAAIuAAAwAABkAAAUBy-JBy1ZAACABy9PBy4NAACKBy8HBy7VAAAOAAGQAAIoAAAwBzILBzHVBzGHBzDXAAIGBzFNAACGAABkAAIoAAGQAAAUBzhZBzSHBzNdAAHUBzRVBzQPAAHAAAAMAAGQBzgPBzfdBzWXAAA2BzcLBzZJAACIBzbNAACGAABkBzeVAABmAAAWAAIoAAAMAAC8AAAQB69XB22NBzvbBzoJAACoBzqLAAGCBzsTAAA6BzuRAAAmAAAUB0fRBzyLAACOBz0JAABkB0KDBz3TAABaBz5FAABUBz_ZBz8BAACCBz-PAAA2AAAMB0FVB0EBB0DPAAAGAABiAACsB0JBB0IPAAAGAABiAACsB0eFB0NTAABaB0TBB0QPAADYB0SZAADaAABiB0ZVB0YZB0XPAAA2AAE6AABuB0dZB0cPAAA2AAE6AABuAAAAB1pDB0-JB0jTAAGOB0lFAABUB0xBB0sdB0pZAAEGB0rPAADMAAAwB0uPAADMB0wZAAFkAAAwB05HB00VAACWB04ZB03PAAA2AAAMAAC8B09ZB08PAAA2AAAMAAC8B1ULB1BTAAAuB1DFAABUB1PBB1GPAAIgB1KdB1JZAAG6AAAwB1OHB1NVAAHyAAGQAAIoB1TZB1SPAAA2AAAMAAC8B1oTB1XFAABUB1jdB1eBB1bHAAI4B1dVAAAaAAE0B1gVAAAaB1iHAAI4AAE0B1nHB1mVAAHeAAGQAABKAAAUB2NTB16VB1tdAAAaB15HB1wFAAAWB1yLAAAuB12BB11JAAGOAAAAB14JAAGOAAAAAADGB2EZB19PAAA2B2DHB2CBB2BdAABGAAGQAAAGAAASB2MHB2LdB2KBB2JPAAAgAAAwAABuAAGQAAASB21FB2iVB2ZPB2WBB2TdAAAaB2VHAAAOAADGB2YZAAA2AABuB2hBB2gZB2dHAAF0B2fdAAAaAADGAAAwAAAGB2sPB2rdB2oBB2nHAAAgAAASB2qZAAA2AABuAAGQB20ZB2zBB2ydB2xHAABGAAASAAGQAAAGAAAwAAAQB4ITB25bAAA6B3rdB3SDB29HAAI4B3FBB3AZAAJOB3CPAAHoB3ERAABaAAAwB3HFAABUB3RLB3KVAAAaB3MRAABaB3QPB3PZAAA2AAEsAAAOAAJQB3mHB3dBB3WFAABYB3YPAAAgB3aZAABGB3cRAABaAAAwB3fFAABYB3lZB3iPAAA2B3kRAABaAAAGAABuB3oVAAAaB3qRAABaAAASB3tRAABaB4HJB34DB3xFAABUB3zLAACIB33HB32VAAHeAAGQAAAsB4GHB4FVB4ABB39PAAAOB3_ZAAF0AAAwB4EZB4DPAAA2AAAGAABuAAGQAADGAAHqB5YFB4vVB4iHB4NbAABEB4PRAAEeB4bPB4SdAAAaB4aJB4VBAAAOB4XDAABUB4ZZAAA2AABuAAHqB4hZB4eBAAF0B4gDAABUAAAGAAAwB4kDAABUB4mdAAAaB4uJB4tbB4qRAAAmB4sLAACIAAAqAADGAACQB5XLB4yJAACIB40DAABUB5GPB49bB44RAAAmB48HB47dAABMAAGKAAASB5FdB5EHB5BBAAAgB5DZAAA2AABuAAJKAAHqB5QdB5PBB5OHB5LZAABGB5NbAABMAAGeAAJKAAI-B5WRB5VBB5UbAAAmAAHqAADOAAGKAAGuB6sLB55dB5cVAAAaB54HB5rBB5gPAAAgB5iZAABGB5obB5lDAADGB5nRAAAmAAAQB5qJAACIAAGeB53PB5uZAAA2B50bB5xDAADGB5zRAAAmAAAQB52JAACIAAGgAAAMAAAWB6LRB58bAAAmB6IDB6FBB6APAAAGB6CZAACCB6EJAACIAAHqB6HJAACIAAHqB6KJAACIAAHqB6NJAACIB6rVB6aHB6VPB6SBAAAOB6UZAAA2AAH6B6ZZB6YBAAF0AAAMAAGEB6qDB6jPB6ibB6fBAAISB6hZAAA2AABGAAHqB6pBB6oZB6nbAABuAAHqAABsAAAMAAAQAAGKB68VB6vdAAAaB67HB62ZB6zBAAF0B61PAAA2AAAMB66PB65BAAAOAAHmAAH-AAAsAAGuB_dNB9GdB9FVB7sTB7DbAABqB7FRAABaB7bBB7QZB7JDAAJIB7LFAABwB7NLAAAYB7PJAAFyAAAAB7aPB7TDAAHoB7VFAAAMB7XLAAAYB7ZJAAFyAAAAAAAwB7nDB7eJAAFyB7gFAABUB7iLAAAYB7mZB7lPAABmAACqAACsB7rZB7qPAABmAAAGAABuB78RB7vJAAIUB7xLAAJMB73HB70DAAASB72FAAEeAAAAB77DB76FAABUAAHGAAI6B8gFB8NJB8AbAAB0B8GBB8DZAAGaB8FPAAG2AAAwB8IDAABUB8MZB8LPAABmAAAGAABuB8fLB8QbAAGCB8WBB8TPAAFAB8VZAAC2AAAwB8cZB8ZPAABmB8bDAABUAAAGB8eDAABUAABuAAAUB8wJB8jbAAB0B8rBB8qDB8nZAAEGB8pPAAA0AAAwAAAQB8vZB8uPAABmAAAMAAC8B9ELB9DDB88BB81ZAAG6B87HB84PAAAOB86bAADGAAAwAAHGB8-bAAGCB9CZB9BPAABmAAAMAAC8AAAQAAAUAAAoB-YRB9JTAABaB9xFB9kPB9NBAADYB9ZZB9QLAAHMB9YVB9THAAEeB9VDAABUB9XJAADoAAI6AAAoB9bDAABUB9jbB9eJAACoB9iHB9hVAAEeAAAoAABGAABuB9wVB9nHAAEeB9vBB9uZB9rbAAD-B9tDAABUAADGAAF8AAGSAAAoB-XHB-WVB-LPB-AZB93BAAAOB95bAAAwB97JAADoB99DAAASB9_LAAHMAAAAB-CDAAASB-EBAAAOB-KbB-HJAACoB-JLAAGCAAAAAABuB-VZB-UBB-PJAAHKB-RDAAASB-TLAAHIAAAAAAAMAAF8AAAoAAB8B_cbB-_ZB-wDB-dFAABUB-pTB-gPAAESB-iBAABuB-oHB-lJAACoB-nLAAGCAACqAAGSB-vHB-sJAACoB-uLAAGCAAAUAAB8B-yLAAGCB--HB-7FB-6VB-3BAAD-B-5PAAEEAAAGAAAoB-9JAACoAAAAAAFmB_RHB_QVB_DJAACoB_PPB_MTB_HDAAHeB_JFAAAWB_LLAAGCAAAAB_OLAAGCAAAUAAF8AAAoB_bDB_UFAABUB_aTB_ZPB_YBAAHoAABGAAF8AAB8AAFmAAAyCBZVCAYHB_1RB_iTAABaB_kFAAEeB_uPB_nDAAASB_tJB_qBAAAOB_sLAACIAAAuAACEB_0LB_xDAAASB_zJAACIAACEAAAuCATTCAAbB_5DAAHeB_7FAAAWB__LB_-JAACIAABkAADICACDAAHeCAKPCAFFAAAWCAJJCAILAACIAADIAABkCASZCARJCAQBCAPdAABGAAAyAAAGAABkAAAwCAXJCAWLAACIAAAuAABkCA6dCAxTCAcRAABaCAwJCAfLAACICAvFCAibAABqCAoBCAlPAAAMCAnZAABwAAAwCAuZCArDAABUCAtPAABmAAAGAAJCAAJQAABkCA5FCA0DAABUCA4JCA3LAACIAAAuAAJKAAHGCBQFCA9DAABUCBPJCBORCBHBCBCPAADYCBELAACICBGTAABaAAAuCBNZCBKTAABaCBMLAACIAAAuAABGAAFmAACQCBYLCBXTCBUJAACICBWRAABaAABkAAB8AAAsAAAoCKynCGDdCCqRCBfVAAHaCBhXAACSCCDNCBkJAACKCB6HCBnDAAHUCBrLCBqTAAIYAABcCBzPCBuBAAIaCBwZAAB-CBybAAFoAABuCB5BCB2bAAFoCB4ZAABGAAGoAAEoCCCTCB9LAAIYCCBDCCAFAAAQAABOAAEUAABcCCfHCCOPCCHZAAB-CCJBAAIaCCLbAAFoCCNDAAHUAABuCCQDAAHUCCeLCCdTCCUbAAFoCCaBCCXJAAAUCCZZAABGAAEKCCcJAAAUAADMAABcAAByCCpTCCoFCCjDAAAQCCnJCCmLAAAUAAByAACWAABOAABcCD-DCCtHAAHUCDZJCCwNAACKCDYFCDDTCC6ZCC1PAAJECC3BAACACC5VAAJAAAAOCC8bAAFoCC-VAAJACDCBCDBPAAAMAAAwAAEsCDPBCDGZAACACDMXCDJPAAIuCDLVAAAaAABcCDOLAAAAAAAuCDXVCDWPCDTXAAAaCDVLAAAAAAAuAAE-AABcAABOCDlVCDkFCDdTAAJACDjLCDgNAAG-CDiXAAAaAABkAAAUAABOCD9LCD8FCDpNAAG-CDzBCDsZAACACDyXCDvPAAIuCDxbAAFoAAAwAABkCD7PCD6XCD3ZAAA2CD5bAAFoAAEsAABkAAAOAABOAAB2CFgVCExTCEKNCEDLAAAYCEFJAACKCEJHCEIFAAAWAAAAAAEUCEMXAAAaCEcFCEVPCEQZAABmCESBAAAMCEUbAAFoAABuCEbBCEYZAABwCEabAAFoAAAwAAAGCEwLCEvJCEgbAABoCEoPCEjZAABmCEnBCEmHAAAOAABOAABuCEuBCEtHCEsZAABGAAAwAABOAAAGAABkAADICFLPCE0XAAAaCE-NCE3JAACKCE9HCE8FCE7LAAACAAAUAAAQAAD6CFKFCFJHCFIJCFDZAABmCFFbAAFoCFHBAAAOAABuAABkAAD6AAAQCFfFCFWJCFPbAAFoCFVBCFUZCFTHAABGAAD6AAAwAAAGCFeLCFdHCFaNAAACCFcXAAAaAABkAAD6AAAUAAAQCGCHCGBFCF4LCFlNAAACCF3TCFoXAABYCF2JCFvZCFsBAABGCFuPAABsAAAGCFxbAABKCF1BCF0PAAAMAAAwAABuAABkAABcCGAJCF7NAACKCF_XCF-TAABYAABcAAByAAB2AABeAAASCGFbAAFoCI3ZCHYDCGZRCGKPAAB-CGMBAACACGUFCGPTAAAQCGTVCGSHAAASAAE-AABcCGYVCGXHAAASAABOAAFCCG7JCGcBAACACGsPCGrVCGgHAAHACGqFCGjNAACKCGlLAAAACGnTAAJECGpXAAA2AAAuAABOAAGQCG6FCG5VCG4HCGxNAACKCGzLAAAACG1TAAAWCG3XAAIGAAAuAAHOAAGQAAHkCHXVCHKHCG_PAAHACHBBAACACHJFCHILCHFNAAG-CHHXAAIGAABkAAEWAAHkCHWFCHNBAACACHVPCHULCHRNAAG-CHTXAAA2AABkAAEWAAHOAABOAAGQCIKRCHzJCHcPAAB-CHyFCHxHCHoVCHhLAAE0CHjXAACSCHlNAACKCHnTAAAWAAAuCHqNAACKCHwTCHtLAAAUCHvXAACSAAByAABcAADGAAFQCIJLCIIFCH3XAACSCH_NCH6TAAIYCH-HCH9VAAIOAABcAADGCIHVCIGHCIDBAAIMCIFPAAB-AADMAADGAADuAAFQAAEWCI2FCI1HCI0VCIhBCIYLCIRNAAC2CITPAAAOCIVXAAF0CIXJAAFsAABkCIaTAAAWCIgJCIdXAAF0CIfNAACKAAAuAAAUCIzPCIqLCIlNAAG0CInJAAGqCIpXAAA2AABkCIyJCItNAACKCIvTAAAWCIxXAAA2AAAuAAEWAAAGAAGQAADGAAFQCJ7RCJwFCJFDCI8TAAAQCJEVCI_HAAASCJDPCJCBAAAGAABGAAGYAABcCJbJCJaHCJRVCJKLAAE0CJMTAAAWCJONAACKCJQXAACSAAAuCJZTCJUNAACKCJYBCJXPAAAMAABmAABuAABcAADGCJvLCJuHCJnVCJgNAAIOCJmBCJjPAAAOCJlTAAAWAAGYAABuCJtTCJqNAAIYCJsXAACSAADuAABcAADGAAEWCJ6DCJ5BCJ0PAAAGCJ4VCJ3HAAASAABOAABmAAA-AAFQCKxPCKwVCKpFCKkDCKVJCKKBCKDNAACKCKFTAAAMCKHXAAIuCKJLAAAAAAAuCKUHCKNNAACKCKPLAAAACKRTAAAWCKTXAAIGAAAuAABGCKjLCKcBCKZXAAIuCKbNAAG-AABkCKiHCKfNAAG-CKhXAAIGAABkAABGAAEWCKoHCKnBAAAOAABuAADGCKvDCKuBCKtHAAAOAABOAAA-AAFQAAGQAAAwCPodCN3VCMYHCK3XAAAaCLnNCLmTCK7FAAAWCLNJCK-bAAB0CLGBCLBZAABGCLDPAAAOCLFRAAIUAAAwCLIDAADCCLMPCLLZAABmAABuAAICCLbBCLQZAABGCLSLAAAYCLaDCLVRAAASCLXPAAAOCLZbAADGAAAwAAAACLlPCLeZAABmCLgLAAAYCLkDCLjbAADGAACsAAAAAAICAAF4CMXTCLqFAAAWCMGBCL5RCLuDAAASCLwbAAGQCL4LCLzPAAAOCL1JAAAUCL3ZAABGAAEKAACGCMFLCMEJCL9ZAABGCL_DAAC-CMBPAAAOCMDbAABoAAAwAABkAACGCMWPCMVLCMObCMLRAAGQCMNJAABoAABkCMQZAABmCMUJCMTDAAC-AABuAAGcAACGAAICAAF4CNKNCMbXAAAaCNJTCMyJCMfbAAB0CMxFCMiDAAJGCMqZCMlBAABwCMnPAABmCMpRAAIUAAAGCMsRAAIUCMwBCMvPAAAMAAAwAABuAABOCNIFCM1LAAAYCNHDCM4RAAAQCNABCM7ZAABwCM9PAAAMCM_bAAIQAAAwCNGPCNDZAABmCNFbAAIQAAJCAADsAAEUAABOAAF4CNMXAAAaCN2TCN1FCNgDCNRRAAAQCNTbAAIQCNbZCNWBAABwCNaJCNZLAAAAAACGAABkCNfJCNeLAAAAAACGAABkCN0JCNzLCNkRAAAUCNsBCNnZAABwCNpPAAAMCNrbAABoAAAwCNubAABoCNyZCNxPAABmAAAGAABuAACGAAJKAABOAAF4CO7HCO6XCO5TCN8FAABYCOOJCOFNCOAbAAB0COCDAADCCOERAABkAABeCONLCOIbAABQCOKDAAIWCOMRAAAUAABeAACGCOkPCORBAAAgCOdLCOUZAAA2COabCOXRAAAmCOZDAADGAABeCOcNAAAuAAGcCOjDCOgZAAA2COibAADGAACsAAAACO4BCOxLCOoZAABGCOubCOrRAAAmCOtDAADGAABeCOwNAAAuAAGeCO3DCO0ZAABGCO2bAADGAAGoAAAAAAFCAABcAAAoCPnTCPmFCPlXCPODCPBbAAFeCPDRAAAQCPJPCPGBAAAMCPIZAAA2AAEsCPNZCPMBAAFiAAAOAAAwCPgJCPVbCPSNAAB0CPULAABQAACGCPfRCPYNAABkCPcBCPbLAAAUAACGCPeLAAAUAACGAAASCPkLCPjNAAAuAAJKAAEUAAAoAABOAABcCTGHCSjVCRWZCQrXCPuBAAF0CPwPAAA2CQGRCP7JCP0NAABkCP6LCP3FAAE0CP5TAAAUAAAMAACGCP9bAAAmCQFLCQCFCQBNAABAAAHqCQEDAAASAAFQAAEWCQaFCQRLCQMJCQLDAAAAAAAGCQONAABACQQTAAAWAAH4CQXJCQWNCQVDAACWAAAGAACGCQZTAAAWAAAUCQkJCQjDCQeNAACWCQiLCQhTAAC-AAAMAACGAAAGCQqLCQpNCQoTAAAuAAAMAAHiAACqCRVTCQuFAAAWCRQbCQ_BCQyDAABuCQ6LCQ1JAAF-CQ3NAAGACQ5RAAEsAABkCQ-NCQ9JAACoAAAAAACGCRPPCRILCRDJAABiCRFRAAAwCRHNAACeAABkCRKDAAHCCRONCRNJAACoAAAAAACGAAICCRURCRTDAAASAAFQAAAyAAF4CR8PCRZBAAAOCR7FCRcTAAAWCRqRCRpXCRkJCRhLAAE0CRjNAABkAACGCRmbAAAmCRoDAAASAABuAAF4CR0JCRzXCRyDCRvLAAAACRxNAACWAACGAABIAAF4CR6NCR5LCR4XAABAAAF4AAAUAAH4AAA-CSiTCR_FAAAWCSPRCSOXCSHJCSELAAAUCSGNAABkAACGCSJbAAAmCSNLCSMDAAASAAFQAAEWAAF8CShbCSYJCSTNAACoCSXLCSWXAAFwAAF8AACGCSgNCSfBCSeLCSdXAAAuAAF8AAHQAAA-AAGEAAAwAAGYCTFTCS0RCSzXCSobAAAmCSuJCSrNAABkCStLAAAUAACGCSyLCSxNAAAuAAHqAAEWAAAoCS-JCS9XCS8bCS5NAACoCS7LAAFwAACGAAGQAAAoCTELCTDNCTCXAAAuAAAoAAGKAAB2AABcCWoFCVbTCTsRCTLDAAAQCTbJCTabCTPXAAAmCTVPCTSLAAAUCTUNAACoAACGCTZBCTYZAAC8AAF8AAGSAADGCTrNCTqbCTfXAAAmCTlPCTiBAAAMCTkZAAAwAABGCTpBCToZAAC8AAF8AAGSAADGAACQCUaJCULXCT6ZCTxPAAA2CTzBAAFiCT5DCT2LAAAACT4NAACEAACGAAAGCUEDCUDBCT-PAAAMCUALAAAACUCNAACEAACGAABGCUKbCUJBCUIPAAAMAAImAABGAADGCUZbCUYDCUTZCUQBAABuCUSPAAEQAAGSCUXPCUWBAAAMAABGAAF8AAFmAAAyCVKNCUvPCUkLCUfXAAAuCUhZAACeCUjBAAAMAABGCUuVCUtbCUsDCUpBAAAMCUrZAAEQAABGAAEUAAEWAAB2CU_ZCU6BCUzLAAC2CU5VCU4DCU3bAABuAAEWAAEUAAB2CU-LCU9XAAAuAAGSAADsCVJVCVIBCVHDCVGLCVFXAAAuAAF8AAHQAAImAABGAABmCVaDCVZbCVUPCVTXCVQBAAAMCVSZAAA2AABGAABkCVYBCVXZAABuAAGEAAHEAAHqAACQCWnVCWIDCVzPCVyXCVvBCVoNCVjJAADMCVlLAADACVnRAAAGAAAUCVqRAAAGCVuJCVtLAAAAAACGAAH4CVxZAAA2AABGAAF4CWHBCWGZCV9NCV4JAAFkCV6LAAC2CV8bAABuAAEWCWFLCWAJAAAACWERCWDXAACCAAF4AAH4AACGAAGYAAE-CWmRCWXJCWQPCWPbCWOXAAAmAAF4AADGCWWBCWVXCWUbAAAmAADGAAF4AAE-CWlNCWePCWdbCWcXAAAmAAF4AADGCWkBCWjLCWiZAAC2AAGYAAEUAAE-AACQAAD6AABcAABOCnTVCemdCarHCYuNCXTJCWwRAAIUCWyDAADCCW0bAAB0CXGFCW3TAAAWCXBPCW6XAAAaCW8LAAACCW-BAAAOCXAZAABmAABuCXFBCXEZAABGAAAwAAAGCXSTCXNPCXKZAABmCXMBAAAOAABuCXRBCXQZAABGAAAwAAAGAAAQCYBLCXWFAAACCXYTAAAYCXsRCXjPCXcZAABmCXeBAAAOCXgbAAGQCXiDAAASAABuCXlDAAASCXrBCXobAAGQCXqZAABGAAEQAAAMCX2PCXvXAAAaCX1jCXyZAABmCX0nAACGAACSAABaCYABCX5ZAABGCX_jCX-DCX9bAADGAAAwAAAQAABaAAAMCYZRCYEDAAASCYYFCYHTAAAWCYRPCYKXAAAaCYMBAAAOCYOZAABmCYQbAAGQAABuCYXBCYUZAABGCYWbAAGQAABiAAE6AAAACYtTCYcFAAAWCYkPCYfXAAAaCYjjCYinAAJSAACSAACICYsBCYrDCYoZAABGCYqbAADGAAAwAAAAAACqAAAUCYwXAAAaCZwRCYzDAAASCZJFCY2TAAAWCZILCY5JAAE0CZBBCY8ZAABGCY-PAAAOCZAbAAGQAAEKCZHPCZEZAABmCZGbAAGQAABuAADMAAAuCZhBCZMbAAGQCZaLCZPPAAAOCZVJCZSTAAAUCZUZAABGAAEQCZZTCZYZAABGAAEKAACECZgjCZdPAAAOCZfZAABGAAEYAABUCZnPCZkbAAGQCZmZAABmAABuCZvjCZuJCZtLCZsTAAAUAAAMAADAAADMAABUCaMTCZzFAAAWCaHLCaGJCZ3DAAC-CZ_BCZ6ZAABGCZ-jCZ9nAAJSAACSAABUCaFPCaCZAABmCaEbAABoAABuAAAGAABkCaLjCaKnAAJSAACSAACOCaqLCapJCaWFCaRbAABKCaVjCaUnAAIEAACSAABaCagPCafDCaaZAABmCacbAADGCaeBAAAOAAC8AAAQCaoBCanDCakbAADGCamZAABGAAAwAAAQAAAMAABkAAAuCcjRCbiJCavNAAIUCaxbAAGQCbhDCbGZCa1BAAA4Ca3PAABmCa_FCa6TAAAQCa8LAAAACa-XAAAaAAAuCbFTCbCLAAAUCbEXAAAaAADAAAAMCbOFCbJTAAAQCbLLAAAACbNXAAAaAAAuCbgBCbfjCbYLCbTTAAAUCbVXAAAaCbXnAAHYAAHGCbaXAAAaCbeTCbdnAAJSAAJQAAAuAABOAAGmAADgCciDCblbAAGQCb9ZCboBAAA4CbqPAABmCb0FCbtTAAAQCbzLCbwNAAIwCbyXAAAaAAGUAAE8Cb8TCb7LCb4NAAAYCb6XAAAaAAGUAADQAAAMCcPFCcATAAAQCcKLCcDNAAIwCcFXAAAaCcJPCcIBAAAGAAGmAAEKCcOPCcNBAAAGAAGmAABiCchBCcgLCcbNCcUTAAAYCcajCcXXAAAaCcZnAACGAAHGAABOCcdXAAAaCcfPAAAGAAEKAADQAAGmAADgCdzTCdQNCcnLAAAYCc3JCcqbAAB0Cc2DCcxBCcuZAAEGCcwPAAA0AAAwCc1ZCc0PAABmAADeAAGmAADgCdPFCdEPCc7ZAABmCdDDCc-XAAAaCdABAAAMCdCbAAIQAAGmAADgCdOBCdNDCdIXAAAaCdKZAABwCdMbAAIQAAAwAADgAADeAADQCdSXAAAaCdqFCdpJCdgBCdXZAABwCdfDCdaLAAAACdejCddnAAJSAACSAACOAADgCdoDCdjbAAIQCdnZCdmPAABmAADeAAGmAADgAABkCdyLCdxJCdwjCdvnAAJSAACSAABOAABkAADUCelFCecNCeFJCd4bAAB0CeABCd_DCd8ZAAEGCd-PAAA0AAAwAADgCeEPCeDZAABmAAGmAADeCebLCeSBCeJZAAC2CeRjCeMPAAFACeQDCePbAAFgAAAwAADgAABaCeaPCeVXAAAaCeZjCeYnAACGAACSAABaAADeAAAUCeeXAAAaCekLCejJCeiDAAAAAADgAABkAAAuAADiCjkHChlZChkbCfRBCesRAAEsCeuXAAF0Ce-TCe1LCeyJAAF-Ce0NAAGAAABkCe3DAABuCe5FAAAWCe9NCe8JAACoAAAAAADICfINCfBDAABuCfHFCfELAAC2CfGJAACoAAAUAAAQCfQLCfPJCfMFAACsCfODAABuAAAQAABkAAAuCf_PCfURAAAwCfqTCfXXAAA2CfhJCfaLAABiCfcDAAHCCfeNAACoCfgFAAAWAADICfpNCfkFAAAWCfmDAAHCCfoLAACeAAAAAABkCfsXAAA2Cf2NCf1jCfwJAACoCf0LCfznAACGAACSAAAUAABaCf-LCf9JCf6DAAHCCf8FAAECAAAQAABkAAAuCgnRCgCXAAAmCgEDAAASCgWJCgNTCgIFAAAWCgMjCgLnAAI0AAIuAABUCgVjCgSLCgRnAAF6AAIuCgUNAACoAAAuAAHoCgmNCgfTCgaFAAAWCgejCgdnAAI0AAIuAABUCgljCgkLCgjnAACGAAIuAAE6AAHoAADMChPFCgqTAAAWCg-JCg1XCguLAABCCgwNAACoCg0nCgzjAAGGAABaAAH2Cg9nCg8jCg5LAAF6Cg7NAACoAAAuAABaAACSChOLChHXChGjChDNAABAChFnAAGGAACKAABaChNNChMjChLnAACGAACSAABaAABkAAAUChjjChiDChhTChUnAAI2ChaJChXLAAC-ChZNAACoAAHcChgNChfLCheXAAAuAACSAACqAACKAAAMAAAGAADYAABWCiZRChoDAAASCiYbCiBJChsXAAAmCiABChvPAAAOCh3TChyFAAAWCh2nCh1jAAI0AABUAAF8Ch_jCh8LCh7nAAF6AAF8Ch-NAACoAAAuAAGYAAA8CiXBCiEPAAAOCiGXAAAmCiOTCiNnCiKjAAI0CiMFAAAWAABUAAF8CiWNCiVjCiULCiTnAACGAAF8AAEuAAGYAAGWAAA8AABWCjjPCicBAAAOCjGFCifTAAAWCjFjCi0nCirLCiqbCilJAAF6CinNAACGCipXAAGGAABkAABWCitXAAGGCizJCiybCixNAACoAAAuAABWAAAUCi-NCi9bCi4JAACoCi8LCi7XAABAAACSAAAUAABWCjELCjDJCjCDAAAAAAA8AACKAAH2AABaCjibCjhTCjUJCjTDCjMLAAC-CjONAACoCjSjCjRnAAI2AAHmAAA-AAA8CjgLCjfjCjanCjZDAAI2AAA8CjeNCjdXAAAuAACSAACKAAA-AAFKAAH0AABWAAHSCnSDClnFCkwBCjrZCjqbAABuAABWCkVPCjuRAAAGCkEJCjxTAAAMCj7XCj0NAADMCj2LAAAACj6nCj5bAAISAABWAAH2CkDnCj-LAAAACkCNCkBbAACoAABWAAAuAACSCkGTAAAMCkULCkNXCkKNAADACkMbAAISAABWCkTnCkSNCkRjAACGAABaAABkAACSAAAUCkvRCkYTAAAQCkiJCkhbCkcXAAAmCkeLAAAACkgNAACoAAAuAABWCkubCklXAAAmCktNCksjCkrLCkqnAACGAAF8AAEuAAGYAAGWAABWAAHSClMRClLbCk0TAAAQCk2XAAAmCk6PCk5ZAAAwAABGClCJClBnCk-LAAAAClANAACoAAAuAAGSClKjClJNClILClHnAACGAAGSAAE8AAGUAAE-AABWClmPCllZClSTClRbAAEQAABWClUXAAA2ClknCldJClYLAAAAClcNClbbAACoAABWAAAuCljLCliNClhjAACGAABaAABkAAAUAACSAABGAADeCnRbCmkRClrXAAAmCmPnCl8ZClvPAAAwClxBAABuCl7jCl4LCl1JAAF6Cl3NAACGAAGUCl6TAAI0AAAMAABOCmOjCmHLCmAJAAF6CmGBCmDPAAAGCmFNAACGAAGWAABGCmNBCmKPAAAGCmMTAAI0AABsAABGAABOCmjTCmeLCmXPCmUZAAAwCmWBAAAGAABGCmdBCmaJAAAUCmcZAABuAAF8AAGSCmiNCmhJAACoAADQAAAsAAB8CnMPCnLTCnALCmtXCmqZAAA2CmsBAAISAABGCm1JCmwZAABiCm0jCmznAAF6AACSAABOCm_nCm6ZCm5NAACeAABkCm-jCm9NAACGAABkAABOAACSCnENCnDJAACoAADQCnKnCnJXCnIjAAF4AABOAADUAAAsAADiCnQBCnPZAABuAAHSAADeAABWAADgCxTRCtCTCorXCnYbAAAmCoUDCnbFAAAQCn1ZCnePAAA2CngBAACCCn0HCnrJCnqdCnlNAABkCnnLAAAUCnpnAAFmAAGwAABWCnzLCnwnCnvjAAF4AAFCCnyNAAAuAACKAAFEAAAOCoTdCoOHCoDJCn6NAABkCoCPCn9BAAAGCn_LAAAUCoBnAAFmAAGyAAGiCoNPCoGBAAAGCoInAAFmCoMLCoLNAAAuAACKAACsAAGiCoSPCoRBAAAGAAGmAAGiAABWCoqHCopdCoYFAABYCoePCobZAAA2CodBAAAgAABuCooBCojJCoiZAABGAAGiConLComZAABGAAGiAAAAAAEqAABWAADgCq5PCp2JCpRDCowFAAAQCpANCo7dCo0ZAADoCo2HAADCCo4bAAB0Co6BAAAGAAGmCo9ZAADoCo_bAACoAABWCpCLAAAUCpQHCpJdCpIjCpHnAAIiAAAoAAByCpLBAAAGCpPZCpObAAAwAABWAAD0AABACpdbCpUNAACoCpWLAAAUCpcHCpbjCpanAAI0AAAoAAByAADgCp1HCp0dCppZCpiNAADoCpkFAABsCpojCpnnAAFqAAAoAABUCpzBCpsLAAAUCpynCpvNAAAECpxjAAIkAAByAAAoAABuAABWAADgCq4NCqNFCp6DAAAQCqMHCqFdCp-LAAACCqABAAAMCqCZAABsCqEbAAIoAABuCqLbCqIBAAAMCqKZAAAwAAA8AABWAADgCqxHCqkdCqbLCqSZAACeCqUBAAAICqWbAAEACqajCqZnAACGAAAoAAD-CqjDCqeBAAAGCqgZAAImCqibAADGAACsAAAACqwbCqnZAAAwCqrjCqqnAAI0AAAoCqvBCquDAAAGAABUAAA-AABWCq3jCq2LCq1nAACGAAAoAADQAABOAAIICsFDCreJCq9FAAAQCrRdCrINCrBbAAB0CrDHAADCCrHBCrGZAAEGAAGiAAAOCrKLAAAUCrQHCrPjCrOnAAIiAAAoAAByAABACrdZCrWBCrVbAABuAABWCrcjCrbnCrabAAI0AABWAAAoAAFCAABmCsENCrhFAAAQCr1jCrmbCrlnAAI0AAAoCr0ZCrzdCruBCrrHAABGCrtLAAEIAADQCryHCrxnAAIiAAAoAAAOAABWAAGiCsDHCsCBCr9dCr6ZAABGCr8bAADGAAGiCsBZCsAbAABuAABWAABmAAFCAABOAAIICtBHCtABCsrdCscNCsPFCsMbAAIoCsOZAABGAAGiCsVJCsSbAAB0CsUZAABGAAGiCsbLCsYbAAEACsaZAABGAAGiAAAACsqJCsfLAAAUCspjCsonCsjFAAIECslZAABGCsnbAAI0AAEYAAAoAAByAAIICs_bCs2JCs1nCswjAAI0Cs0FCszZAAC8AABmAABUAAAoCs-nCs5jAAI0Cs9FCs8ZAAC8AABmAABUAAAoAABWAAEqAADgCxSjCv3DCuAbCtHXAAAmCtpNCtKJAACoCtoLCtXFCtOdAAFgCtUBCtRPAAAGCtTZAABuAABmCtWnAACGAAAoCtnHCtgPCtbBAAAGCtdZAAAwCtfdAADGAABwCtidAADGCtmZCtlBAABuAAAMAABmAAAWAAEmCt_LCt-JCttFAAAACt9HCt2PCtxBAAAGCtzZAAAwCt1dAADGAABwCt4dAADGCt8ZCt7BAABuAAAMAABmAAAWAAIIAAAuCu-JCupZCuMNCuFBAAFkCuHPAADoCuLHCuKdAADCAABWAAAOCucXCuPPAAA2CuRBAACCCubFCuULAAAACuadCuZHCuYnAAFmAAGuAAAOAABWAAAMCuoLCufFAAAACunHCumdCujBAABGCulPAAImAAAMAABWAAAWAAAuCu9dCu4HCutNAADCCu3PCuwBAAAGCu2FCuznAAIECu1LAAAAAAGuAAGkAAGiCu8BCu7PAAAGAAGiAAGmAABWCv2LCvbNCvIFCvHdCvEnAACGCvGXAADIAAAoAABWCvSBCvLPAAAGCvRZCvQHCvPdAABGAABWAAAWAAGiCvaZCvZPCvWXAAA2CvYnAACGAAAoAAAMAAGkCv1XCvoZCvndCvgPAAA2CviBAACCCvmHCvlnAAFmAACKAAAOAABWCv0PCvrBAAAGCvzdCvyFCvxHCvwnAAFmAACKAAGmAAGkAABWAAGiAAIIAAEmCxRHCwodCwnFCv8nAAIECwUNCwJPCwGJCwBbAAB0CwDBAAAECwFZAADoAABuCwILAAACAAEmCwTBCwMLAAACCwSJCwPbAAB0CwRXAABkAAAoAAEmAAEqCwmXCwdPCwYBAAAgCwaZAAA2CwcbAAAmAABuCwlJCwgbAAAmCwkBCwjZAABGAAGiAAEqAACKAAAoAAFYCxQbCxHJCwsNAACoCw8nCw1PCwwZAAAwCw0BCwzFAACuAAFYAAA8Cw7BCw6FCw5ZAACwAABmAAFYAAEqCxGLCxFFCxCPCxBXAAAmAAAoCxEXAAAmAAAoAAFYAADSCxPLCxKXAAAmCxONCxNnAACGAAAoAAIIAAEmAABWAADgAABcAABgDPAhDBJjC8WVC2vHCzKRCxbFAAEeCxdDAAASCxfTAABaCybJCx6dCxjnAAHaCxvPCxmZAABmCxoBAAAOCxuXCxrNAABkCxtLAACIAAC2AAFiCx5BCxyZAABGCx4XCx1NAABkCx3LAACIAACeAAA2AAAMCyMXCx9NAABkCx_LAACICyHZCyGbCyDBAAEsCyFPAAAwAAAMAAFgCyLBCyKPAAAOAACeAAC2CyUPCyTbCyQBAAAOCySZAAAwAAFiAAFeCyaZCyZBCyYbAAEsAAFeAAAMAAA2Cy1bCyqBCyfdAAGQCyhPAAAOCyjZAAEsCypNCyoXCynLAACOAAAAAAA2AAFcCy0PCytZAAAwCyzNCyyXCyxLAACOAAAAAAFiAAFkAAAMCzJNCzILCy5XAACOCzBPCy8BAAAOCzAZCy_dAABmAAFeAABuCzHZCzGBCzFdAABGAAFeAAAMAAA2AAAAAACoC0aTCzNDAAHeCz5bCzQdAABqCzYZCzTFAAAWCzVPAAESCzXBAAHuAAAGCz0XCzhNCzcFAAAWCzeJAAGOCzgLAAAuAAAACztBCzkFAAAWCzmPAAAOCzsJCzpLAACICzrnAAF4AAF2AADoCzzJCzwFAAAWCzyLAACIAAC2AAEGCz4PCz3BAAAOAACCAAA2C0ZXCz8FAAAWC0ENCz_nAAF4C0BJAAGOC0DLAAAuAAAAC0YJC0PBC0IPAAAOC0KLAACIC0OdC0NZAABGAAAwAAFgC0RLAACIC0XZC0WPC0VdAABmAAFgAAAGAABuAACoAAAmC1uFC1bXC0iNC0fLAABAC0hJAAEMAAAUC02dC0lnAAGGC0nbAABMC01JC0qDAABUC0wPC0tBAAAOC0vZAABmAABuC00ZC0zBAABGAAAGAAAwAACoC1KJC05DAABUC07LAACIC1DPC0-BAAAOC1CZC1BbAAEEAAEAAAEIC1JZC1IBC1HbAAD-AAEAAAAGAACeC1abC1TZC1ODAABUC1QBAAD-C1SPAAEEAAAGC1VDAABUC1ZBC1YPAAAOAADoAAEGAAB0C1tbC1edAABMC1mZC1hDAABUC1jBAAD-C1lPAAEEAAAGC1sPC1pDAABUC1rBAAAOAACCAAA2AAAmC2uDC2hXC12NC1zJAACWC11LAAHyAAAUC2QPC2BdC16nAAHUC18ZAABmC1-BAAAOC2AbAADGAAC8C2DBAAAOC2LJC2GLAACIC2KZC2JbAAHCAAEAAAC2C2PbC2OZAAHCAAH8AAB0C2cZC2bBC2UbAABuC2aJC2XdAABGC2ZLAACIAAEAAACoAAAMC2gJC2fLAACIAACeAADoC2tbC2oZC2lBAABuC2nPAAHCAAAMC2sPC2rBAAAOAAFiAAA2AAAmAAAQC5dTC3KdC2zRAABaC3HDC22bAABqC3GXC25nAAF4C27FAABUC3BLC2-JAACIC3ANAAAuAACoC3FNC3EJAAGOAAHsAADWAAAmC3JbAABqAADyC4iDC35BC3OFAABUC3iLC3RPAAHoC3TRAABaC3dXC3WNAAAuC3YJAACIC3cbC3bZAABuAADoAAB0C3hbC3gZAABuAAA2AAAmC34NC3lPAAHoC3vXC3oJAAGOC3ubC3rRAABaC3tZAABuAAIeAABKC33ZC3ybAABuC32JC31RAABaAAAmAABKAAA2AAACC4ZXC4KNC39LAAAuC3_JAAGOC4BFAABUC4JZC4IbC4FRAABaC4HPAAESAACqAABKAABGC4MFAABUC4YLC4PJAACIC4RRAABaC4XPC4WbC4VZAAESAABGAAB0AAAEAAACC4hPC4gZC4dbAAESC4fRAABaAAAmAABGAAAgC5CNC4_XC4mRAABaC4-bC4zZC4qJAAGOC4sLAAAuC4yFC4vBAAD-C4xPAAESAAAGAAAAC49PC48BC43JAAGOC45LAAAuC47FAAAMAAAAAABGAADmAADGC5BRAABaAADwC5cJC5FRAABaC5bXC5abC5RZC5KLAACIC5QFC5NBAAD-C5PPAAESAAAGAAACC5ZBC5ULAACIC5YFC5XPAAAMAADmAAACAABGAADGAADwAADCC7BFC5gDAABUC6gRC6BJC6AbC5ldAAGQC5xBC5oLAACIC5qPAADYC5sZAAD-C5wNC5vXAABkAAA2AACeC57XC50NAABkC56ZC53LAACIC55PAAAwAAAIAABGC5_PC5-ZAAAwAABGAAAgAADyC6fNC6ebC6TXC6MZC6HLAACOC6JPAAAwC6LBAAD-AAE6C6SBC6PLAACOC6RPAADYAAEyAADcC6ZPC6WZAAAwC6YBAADYAADcC6dBC6cZAAD-AAA2AAAiAADyAAD8C68NC67XC6yZC6xbC6qJC6nPAAEKC6pBAAD-AAAGC6wLC6tBAAD-C6vPAAEaAAAGAAAUAADyC66PC65BC62JAAIcC64LAADAAAAUAADcAADmAADwC7AJC6_LAACIAAD4AAD8C8VXC78NC7bRC7GJAABkC7ILAACOC7abC7TPC7MdAAGQC7OZAAAwC7SBC7RDAAAGAAAAAABGC7ZZC7YBC7XDAABuAAAAAAAMAAFGAAHsC77bC7uPC7lJC7gZAAEKC7kBC7jDAADMAAAQAADcC7tLC7oZAAEaC7sBC7rDAAIgAAAQAADcAAAUC76ZC71JC70BC7zDAABuAAAQAAAMC75BC74DAABuAAAQAAAMAAFGAAI8C8ULC7_JAACIC8TRC8SDC8FdC8EbAAGQAACoC8RbC8MZC8JBAABuC8LPAAAwAAAMC8QBC8PPAAAGAABsAABGAAB0AAD8AAIyAADWAAFUDBIXC_NNC9WRC8bTAABaC8dLAACOC8fJAABkC9VbC86PC8vDC8kBAAAGC8sHC8ndAADGC8pFAABUC8rZAAAwAABwC8uZAAAwAADcC85FC8yBAADYC84HC81dAABMC83ZAAAwAAEiAAC-AAAAC9OHC9BdC8-DAADGC9AFAABMAAAAC9NZC9IBC9FDAABuC9HFAAD-AAAAC9MDC9LFAABUAAAMAAE6AABmC9UZC9TBC9SDAABuAAC-AAAOAAB4AAEkC_MbC-VDC9aFAABUC-APC9pTC9eJAAGOC9gBAAHoC9iLAAAuC9oHC9ldAADGC9nZAAESAAIqAAE0C91JC9snAACKC9uBAADMC9wZAAEKC90HC9zdAADGAABwAAAWC9_LC94BAAIgC9-HC97dAADGC99ZAAEaAABwAAAWAAAUC-MTC-DJAAGOC-FLAAAuC-LHC-KZC-JBAABuAACqAAB4AAE0C-UHC-PdAADGC-TZC-SBAABuAAAMAABmAAAWC-xZC-iTC-ZPAAESC-bJAAGOC-dLAAAuC-hFC-gBAAD-AAAGAAAAC-wFC-pLC-mBAAD-C-oPAAEaAAAGC-vJC-sBAAD-C-uPAAEKAAAGAAAUAAAQC_LHC_KBC-_TC-2nAAF4C--PC-5FAAAMC-7JAAGOC-9LAAAuAAAAAAB4C_JFC_CdAABMC_IPC_FJAAIcC_HLAADAAAAUAABmAAAQAAB6AAASAAEODARRC_QTAABaDAQLC_TJAACIC_tDC_kPC_jbC_YBAAAGC_gHC_bdAADGC_dFAABUC_fZAAAwAABwC_iZAAAwAADcAACoC_sZC_rbC_oFAABUC_qBAABuAAAMAACoAAB4DAPHC_-dC_5PC_ynAACSC_4bC_1BAAHOC_3FAABMAAFWAACoC_9BC_8ZAABGAAB4AAG8DAObDAHPDAGFDADBAADYDAFZAAAwAAEGAAFWDANBDAMFDALZAAD-AABmAAFWAAA0AAB0AAD8AAAcDBHJDAULAACIDBGTDAxFDAYDAABUDAwHDAjdDAcnAAB8DAgZDAfbAABMAAEODAibAABMAAEODArZDAqbDAnBAAD-DApPAAESAAAGAAEODAvBDAuPAAAMAABmAAA4AAASDBFHDBEDDA7PDA2BAAHoDA6bDA5ZAAESAAC2AAEODBDbDBCZDA_BAABuDBBdAADGAAFAAAB4AAEOAAIsAADWAAAcAACMAAAeDKfTDFAFDDtVDBOHAAAWDCaDDBRRAAAQDB5JDBiBDBVLAAAADBhNDBYXAACEDBgbDBbdAAIQDBdPAAAMDBfZAABuAAA2AAAmAACaDBsdDBlbAAIQDBrXDBoNAACEDBqLAAAAAACaAAAmDByXDBvNAACEDBxLAAAAAACaDB4PDB3ZDB2bAAEQAAAmAABGAAAgDCTbDCAPDB9ZAAEQDB_BAAAMAADcDCKBDCDZAABuDCJNDCILDCHXAAAuAAA2AADkAADoDCSNDCNdAAIQDCRXDCQLAAAuAADsAAAgAADqDCZNDCYLDCXXAAAuAAAmAAFIAACoDDQJDC3RDC2bDCfdAAGQDCrBDCiLAAAUDCqNDClXAABkDCnPAAAMDCpZAAC8AAA2AACaDC1ZDCuPAAAwDC0XDCxNAABkDCzLAAAUAACaAAAgAABGAADyDDPbDDKZDDBPDC8LAABiDDANDC_XAAEKAADwAACaDDJBDDELAACsDDINDDHXAAHWAADwAACaAAAGDDOPDDNBAAAMAADcAADmAADyDDsNDDrLDDUXAAAuDDqRDDbdDDYnAADSDDabAAGQAADyDDjBDDibDDfPAAAMDDhZAAC8AAA2AADGDDpPDDoZDDnbAAAwAADGAABGAAAgAADwAAEUAAD8DEbRDEaXDEDNDDyLAAAuDD0JAABkDECbDD3DAAAQDD9PDD6BAAAMDD8ZAAAwAAEgDEBBDEAZAAC8AAB4AAEoAAFIDEFDAAAQDEJJDEILAAAUAACaDEZbDEYHDETBDEOdAAIoDEQPAAAMDESZAAC8AABmDEXPDEWZAAAwAAFkAAG8AAD8AACoAAAeDE_XDE6JDEjDDEgNAACEDEiLAAAAAACaDEzZDEybDErNDEoPAAEKDEqBAAHWAAAGDExLDEuPAABiDEwBAACsAAAGAACaAAEODE5HDE4BDE3PAAAMAAB4AAB6AAASDE-NDE9LAAAuAAB2AACMAAAeDH4LDGRRDFeXDFFnAACSDFHJAAAUDFJNAAAuDFdDDFcbDFbHDFUZDFPBAABuDFRPAAAwDFTVAAASAAFCDFaBDFXPAAAGDFZVAAASAAB4AACwAABOAACoAAFMDGQVDGPHDF2dDFvBDFkDAAASDFmPAAAODFoJAAAUDFuNDFrnAADSDFtZAABGAAA2AAFMDFxnAAHaDF1ZDF0PAABmAAFSAACwDGCBDF5DAAASDF7JAAAUDGBbDF-PAAAODGAZAAEsAAA2AAFQDGOZDGFJAAAUDGHDAAASDGNNDGMPDGLbAAAwAAFQAAFSAAFMAAA-AABOAAAeDHdVDG2BDG1HDGmDDGXJAAC-DGhbDGaZAABuDGcPAAAODGgXDGfNAAAuAADoAAA2DGlXDGkNAAAuAACoAAAmDG0XDGpNAAAuDGzJDGsPAAAODGyZDGvbAAF-DGxdAABGAAFQAADKAAFMAAGsAABODHcZDHPPDG6dAABmDHOHDHFbDG-DAAHCDHAJAABiDHENDHDXAAAuAAGsAAFMDHNXDHINAAAuDHMJDHLDAAC-AAFQAAB0AAAmAABODHbXDHSNAAAuDHaJDHZbDHYHDHXDAAC-AAAGAABOAAC4AAHgAAFSAAC6DH3XDH2DDHrBDHiNAAAuDHqJDHlPAAE6DHpZDHobAABuAAEOAAB4AACMDH1PDH0ZDHvNAAAuDHzJDHybAABiAAEOAACMAAC6AAFCAABeAAAeDKeNDJvJDI0XDH9RAABkDIdBDIQDDIPHDICVAACWDIIdDIFnAACKDIHbAADGAAEODIKPAADMDIOZDINbAABuAAEOAABmAABODIcHDIbVDIUPAAAODIaZDIXbAAHwDIZdAABGAAFQAADKAABeAABODIzZDIobDIhPAAEKDInVDImHDIlDAACWAAAGAABOAAFCDIyPDIxVDIwHDItDAACWDIvdAABmAAFQAABOAAEOAAC4AAC6DJuVDJbBDJaHDJJRDJAdDI7nAACKDI9ZAABGDI_PAAAOAAA2DJCPAAAODJIZDJFDAAASDJHbAAEsAAFQAAA2DJZDDJSdDJNnAACKDJPZAABGDJRPAAAOAAA2DJYbDJVPAAAODJXZAABuAAA2AAAmAAGsAABODJtPDJsZDJfdAABmDJrHDJmRDJjDAAASDJlbAAAwAAFQDJqbDJpDAAHCAAGsAAAmAABOAAC6AAFSAAAeDKdbDKMRDKLHDKABDJ_DDJ2dAADGDJ4VAAASDJ-XDJ7PAAAGDJ9ZAABuAABmAAAaAAAADKKZDKFVDKEDAAASAAAADKJXDKIPAAAwAAFCAAAeAAC6AABODKcDDKbVDKaHDKVZDKSPAAHCDKUBAABuAACqDKZPDKYBAAAOAAC6AADkAABOAAB2AAAAAAFIAACaDO_VDNGHDL1RDL0XDKlnAACSDLdZDK-bDKpBAAEsDKrPAAAwDK1NDKuJAABkDKwDAAASDK0FDKzLAABAAAE6AAAMDK9LDK4DAAASDK8FDK7JAAE0AAIAAAAMAACGDLOJDLBNAABkDLNLDLEFAAE0DLGDAAASDLMdDLJBAABGDLLPAABmAAAMAAFQAACGDLcLDLbNDLSFAABADLUDAAASDLadDLXBAABGDLZPAABmAAAMAAFQAACoAAFIDLzPDLgBAAAODLyFDLnJDLkLAAE0DLmNAABkAACGDLtLDLqNAABADLsDAAASAAFkDLxbDLwDAAASAAEgAAFIAACwAACUAABSDNFbDMwZDMRDDMQXDMFNDL8JAACWDL-PAAHCDMABAABuDMEFDMDLAABAAAAUAAAMDMHPAAHCDMPJDMOLDMLBAABuDMNFAAAAAAAMAACaAACcAABSDMfNDMeXDMZJDMWPAAEKDMYBAAHwAAAGDMdFDMcLAABAAAAUAAAQAABSDMvJDMuXDMnPDMmLDMlFAAECAAAQAACaDMtBDMsLDMrFAACsAAAQAACaAAAGAABSAACcDNEPDMzBAAAODNDDDNCFDM9NDM8XDM5JAACWDM7LAABAAAAUAABSDNBJDNALAAAAAACaAACcAAC6AACYAACUAAD2DO-FDOdRDOcXDNzNDNMJAABkDNgLDNbZDNQDAADIDNUdDNTbAAGQAADyDNabDNXBAADEDNZPAAAwAAE-AADGDNfPDNeBAADAAADcAACUDNybDNrZDNkdAAGQDNmPAAAwDNqBDNpDAABuAAEUAAE-DNxPDNwBDNvDAAAGAAEUAADcAACUAAFIDONJDOCPDOBLDN4BAACqDOAZDN7dAABmDN9DAAAADN_bAAAwAADGAADcAACaDOMZDOLLDOKBDOHbAACsDOJDAAAAAADyAAE-AACaAACUDObDDOabDOVPDOSZAAAwDOUBAAAGAADcDOZZDOYBAABuAAE-AACUAACoAAD8AABSDO9DDO2PDO1bDOwNDOvXDOoJDOlBAADMDOnZAAEKAADcDOuLDOrZAAEYDOtBAADAAADcAAAUAABSDO0JDOzLAAAAAACaAACcAAD2DO8ZDO7bDO6BAABuAAE-AAD2AACUAAD6AABOAABcDVWRDVVbDSsDDQnVDPGHAAASDPwFDPJTAAAQDPPPDPMZAAAwDPOBAAAGAADcDPfZDPSBAABuDPeXDPZNDPWJAABkDPYLAADIAAE8DPdLDPcJAAAAAACiAAAKAAAiDPvXDPqLDPjdAAGQDPpjDPmNAADIDPoJAAAAAACiAACUDPuJDPtNAABkAACeAAEwAAA2DPydAAGQDQUBDQNTDQCLDP3JAAAUDQBNDQAjDP7PAAAGDP9XAAAuDP_ZAABuAAA2AABOAACiDQMNDQLJDQGPAAAGDQIXAABkDQKZAABuAAA2AADQAAACDQTXDQQPAAAGDQSZAABuAABsAABYDQmZDQXPAAAwDQlXDQgLDQfTDQcNAAAuDQeJAAAUAACiAAAMDQkNDQjJAABkAADQAAACAAAgAABGDSrXDRkTDQrFAAAQDRBPDQuZAAAwDQwBAAAGDRAjDQ_HDQ0nAAF4DQ6JDQ3LAAAUDQ5NAABkAAC2DQ-NDQ9LAAAuAAFsAACKAADcAAC6DRRNDRQZDRNHDRGdAADGDRILAAAuDRKBAABuDRMJAABkAAFEDRPBAABuAAAOAAB4DRXLDRWZDRVJAAAUAACiAAB4DRjHDReBDRbdAADGDRdZAABuAABmDRijDRhdAADGAAFAAACaAADWDSOPDR7NDRoZAAAwDRqBAAAGDR0FDRzHDRudAADGDRwLAADIDRyJAABkAAEmAADcDR6jDR5HDR4dAADGAABwAAAWAABcDSNLDSEdDR_HAADGDSBZAAAwDSDBAAAGAADcDSGBAAAGDSIZAAAwDSMFDSLJAAAAAACiAABwAAAcDSqZDSdNDSSBAABuDScHDSVdAADGDSbFDSYLAADIDSaJAABkAAEmAAAMAAAODSpLDSgBAABuDSoHDSjdAADGDSnJDSmFAAAAAAAMAACiAAAOAAAcAAB4AAAeDVUHDUDVDTUZDSxdAAGQDSzBAAEsDS1PAAAwDTTXDTEFDS5TAAAWDS_NDS8LAABADS-JAABkAAE6DTDJDTCLAAE0AAE4AACiDTMNDTLTDTILAAAuDTKJAABkAAAAAAAMDTSLDTRJDTQTAAAUAAAMAACiAAFOAAE2DUCBDTXPAAAODTrTDTaFAAAWDTkJDTddAAGQDTjXDTgLAAAUDTiNAABkAAFOAAA2DTqNDTpLDToXAAAuAAA2AAAAAACiDUBjDT4JDT3FDTwdAAGQDT2XDTzLAAE0DT1NAABkAACeAAA2AAFaDUALDT_NDT-FDT9XAABAAAA2AAFaAACiAAEwAACUAACkDUfTDUaBDUZXDUOFDUJdAAIoDULZAAC8DUNPAAAMAABmDUUNDURJAABkDUTLAAAuAAAADUYLDUXJAAAUAACiAAFOAAAeDUePDUdZAAAwAACkAAEqDU_PDUwNDUvXDUkZAAAwDUuBDUndAAHODUtFDUqLAADADUsJAABkAAEmAAFYAACkAAAeDU-LDU9JDU8FDU1dAABKDU7XDU4BAACqDU6ZAAAwAAA8AAAaAAFYAACiAAAcDVTBDVSZDVLNDVKXDVJFDVGLAADEDVIJAABkAAEmAAFYAAAeDVRLDVQJDVPFAACsAAFYAACiAAAcAAB4AAEqAADgAACyDY-VDY9bDXwHDW_ZDWSTDVdFAAAWDV7DDVwJDVhdAADGDVvXDVkBAABuDVmPAAHCDVoLAAC-DVqNAACWDVujDVtnAAF4AAHcAACaAAEcDVyPAAHCDV0BAABuDV6NDV5XDV4LAAAuAACqAAEcAACiDWRXDWINDWFJDWAdAADuDWCBAAHwDWEPAAEKAAAGDWHLAAAuAAAADWQLDWPJDWMPAABiDWOBAAF-AAAGAACiAAFOAAEcDWsNDWrXDWgJDWXDAACWDWfFDWadAADuDWcBAAHwDWePAAEKAAAGAAAQDWqLDWjFAABADWpDDWmPAAHCDWoBAABuAAAMAAAQAAAUAAEcDW-LDW9JDW2FDWxPAAECDWzBAACsDW1DAAAAAAAGDW8DDW5PAAHCDW7BAABuAAAMAAAQAACiAACgDXvPDXCBAAAODXuDDXTFDXGTAAAWDXONDXNXDXKJAACWDXMLAABAAAAUAAEcDXSLDXRJAAAAAACiAACgDXtjDXgNDXfXDXYdAADGDXeTDXbLAAAuDXdJAACWAAFKAAH0AAEcDXmTDXlJDXkLAAC-AAC2AACiDXsLDXrXDXqdAADGAAH0AAEcAACgAAC6AACkAACmDY8DDYfTDYaPDX5FDX2ZAAEQDX4BAAAMAADcDYLLDYCZDX9JAABiDYBNDYAXAAAuAAEcAACiDYKBDYFJAAE6DYJNDYIXAAAuAAEcAACiAADcDYZNDYSZDYRXDYQJAAEKAADQAAEcDYYBDYXJDYWXAADMAAEcAADQAADcAADWDYeBDYdZAABuAACmAADeDY7FDY2PDYxNDYwXDYpZDYmJAAEKDYoLAAEYAAAUDYvBDYsJAADMDYuLAADAAAAUAADcAAEcDY1LDY0JAAAAAACiAACgDY6ZDY5BAABuAADeAACmAADiAADgAACyAABg"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2869
