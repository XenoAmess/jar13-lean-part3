module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [320, 1984, 1984, 1952, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [258], [132], [136], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543016, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨12312, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1582, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨13864, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨20520, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨50766, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨63048, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22040, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨218624, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨53320, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36936, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198184, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨59904, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299048, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨39976, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354640, ⟨[(2,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353024, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨57424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨208896, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨396368, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨196632, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55552, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25384, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨24622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327720, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41800, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨41421, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41038, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237640, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨348160, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨303912, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨303152, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨414464, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨416080, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨607488, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨247120, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917584, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300288, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨233552, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656200, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589896, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361296, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426824, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1205, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360520, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨12677, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13616, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨330824, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨801072, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592408, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14672, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨607768, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨329240, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38240, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363032, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨606248, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨607024, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨631552, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨248360, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672552, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨394024, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨199240, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨630808, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨14920, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692248, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨692992, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨236032, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217136, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25880, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨219744, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨59672, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235104, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693552, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨248112, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236592, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨256256, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239872, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632112, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨240680, ⟨[(1,7), (3,7), (3,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221224, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨54096, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55832, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21296, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨224328, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨222464, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨223584, ⟨[(3,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238944, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428312, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394520, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨341504, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨342624, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AacfAKHNAD6HACJdAAGLAAACAAwJAAJbAABSAALZAAA4AAfTAAOVAACiAAQRAAAWAAYhAATXAAAgAAVlAACyAAXnAACmAAB0AAaXAAAgAAelAAdjAACYAABWAABOAAvRAAiVAACoAAqhAAlXAAAUAAnjAABcAAplAACyAACAAAujAAtlAACYAAEmAABWAAAYAAyZAAA4ABebABHTAA2XAABCAA4RAAB2ABAjAA7nAABgAA9lAABeAA_VAAAuAAB0ABCVAAAuABGhABFlAACyAADSAAECABTjABKhAAB-ABSVABNXAAAMABPRAACoABRnAABgAABGAAAcABdVABWXAAAMABYRAACoABchABblAACyAADSAACGAAAcABwVABhRAACoABjXAAAMABvTABqhABnlAACyABpnAACmAADAABujABtnAAC-AABGAABWAAAYACIRACHTACCjAB1XAAAUAB3hAACGAB9FAB6lAACsAB8nAACkAAB0AB_lAACsACBnAACkAAB0ACGhACFlAACyAADSAABWAAAcAAC6AC_lACMhAACyACOLAAA6ACcJACRjAACYACTbAADKACXRACWZAAA8AABWACbVACaZAAA8AABWAAEaACqTACpbACgRAAB2ACiVAAA0ACkXAACaAConACnZAAA8AACMAAAOAAA2AC4RAC3VACuXAAAUACwZAAA8AC2jAC1bAC0nAADgAADwAAA2AADyAAAcAC-VAC9nAC8ZAAA8AAEWAADWAAAcADbbADCZAAA8ADahADFjAAB-ADPTADIJAADKADKRAAB2ADOLADNVAACKAACMAADSADRnAACmADZVADUJAADKADYLADXRAAAKAACOAADSAACAAACCADdZAAA8ADtRADsjADjTADihAACGAACCADrVADqhADnLAAAKADpJAABcAAA2AACCAAAuAABeAD5TAD4hAD3jADyJAABcAD2VAD1LAABAAAA2AACMAABeAACCAAAYAGULAEtJAD-dAAACAEAlAAA6AESVAEDbAADKAERjAEGTAAAcAEMRAEJZAADMAELhAAECAACCAEQZAEPhAACeAABQAAAYAABeAEUbAADKAEsTAEhhAEgjAEZXAAAgAEfnAEcRAACGAEeZAABoAACMAAAOAABeAErRAEkXAAAgAEqnAEpZAEojAADsAABeAACCAAAOAABOAAAuAFXVAEwXAAAoAFCTAEzbAACKAFBZAE2RAADMAE8jAE5nAAD0AE7hAAD8AABGAE-dAAACAFAlAAA6AABeAAAaAFWRAFNnAFGdAAACAFIlAAA6AFKhAAEeAFMZAADMAACCAFPZAADMAFVhAFUbAFTjAAEgAABiAAAaAADCAAAWAFZdAAACAGBTAF0RAFlXAFebAACaAFijAFhZAAC4AAAaAFkZAAC4AAAaAFznAFsZAFpjAADsAFrhAABoAABcAFybAFvhAADYAFxlAAA6AACCAAAaAAAOAF2lAAA6AGAbAF_hAF6XAACaAF-nAF9ZAABoAACMAAAOAABOAAD2AGTRAGKnAGFlAAA6AGJZAGIhAABoAADIAAAwAGSjAGRhAGQXAGPZAAC4AAAwAAAOAADGAAC-AAAWAIKJAHfdAGYbAABSAG-VAGbTAACiAGtRAGeXAAAMAGmhAGhZAACMAGjjAACUAGlnAACSAABiAGoZAACMAGsjAGrlAACYAABwAABWAGvXAAAMAG3jAG2ZAGzhAACeAG1lAACYAABwAAAYAG9hAG8ZAG7lAACCAADeAAAYAACGAHeRAHPTAHCZAAESAHKhAHFXAAAgAHHlAACqAHJnAACgAAB0AHOjAHNlAACYAABwAABWAHdZAHSXAABmAHYjAHVlAACYAHXhAACeAABwAHchAHblAACCAACAAABAAAAkAAAKAHhbAADKAH1jAHsTAHllAACYAHrhAHoRAACGAHqZAACeAAAmAABwAH0RAHvlAACYAHzZAHyhAACeAABwAAAmAABsAIBTAIAhAH7RAH6lAACqAABeAH_ZAH-nAABoAABgAAAmAAEQAIJRAIIVAIHhAIGlAABOAABeAAEQAAAuAABsAJYTAI1bAIijAIPXAACaAIbRAISZAAAYAIadAIVVAAAuAIXnAABgAIZlAABeAAB0AAAmAIhVAIedAAAuAIgnAADgAAASAAAKAIuRAIthAImZAAAYAIsdAIpXAABCAIrlAABQAADSAAAmAABcAI0VAIxdAAAuAIzlAAA0AADSAAAKAJXdAJWZAJHRAI6XAABmAJChAI9VAACMAI_jAACGAJBlAACCAADSAJGjAJFlAACOAABwAABcAJVVAJKXAAAMAJQhAJNjAAAyAJPlAACCAADSAJUjAJTlAACAAABwAABcAAAKAAAaAAA2AKGRAKFVAJwdAJdXAAAMAJnhAJgZAACMAJmbAJjjAAEaAJllAABOAADSAAAaAJvjAJqZAACMAJubAJtnAABgAADCAAAaAABcAJ6hAJzlAABOAJ5bAJ4jAJ3ZAABWAAAmAADSAAA2AKEjAKDZAJ-XAAC4AKCnAKBbAADgAAA2AADCAAAmAABcAAAcAAAWARvXANgTAMNdAKMbAABCAKOVAAAMALCRAKRZAABmAKnhAKeJAKVLAADQAKXHAAAWAKZjAACGAKblAABEAKdnAABGAAA-AKmHAKhLAAAQAKjjAACGAKllAABEAADSAAAaAK5HAKqLAAAQAK4jAKtJAAAWAKzFAKwlAABkAKynAABiAAA-AK1lAABkAK3nAABiAAA-AABWALBJAK8LAADQALAjAK_lAABkAABwAABWAAAaALmLALFJAADQALXHALQhALJZAAAmALLjAADaALNlAABwALPnAADUAACWALSZAAAmALWjALVlAABkAABOAABWALfjALeZALbhAADuALdlAABkAABOAAAaALlhALkZALjlAACCAAEkAAAaAABcAMChALxZALqjAADuALslAACCALwJALvHAAEUAAAKAADSAMBJAMAHAL1jAABcAL7FAL4lAADOAL6nAADCAAA-AL9lAADOAL_nAADCAAA-AAAKAAC6AMMHAMHjAMGnAABiAAEeAMLJAMKZAAEUAABWAAECAAAKAM7lAMQVAABqAMgRAMThAABEAMVjAABkAMXbAACaAMbHAMaZAAC4AABWAMfLAMeZAAC4AABWAAEQAMuLAMjjAABkAMlbAACaAMthAMoHAABwAMsZAMrnAABoAABgAACMAAEaAM6nAMxjAABiAMzbAACaAM5JAM4HAM3hAADCAAEaAAAKAAA2AAAeANBnAM-bAACaANAjAABiAABeANfLANEbAACaANejANRhANIRAACGANKZAADuANQVANNHAABAANPJAAAcAAAaAACMANXRANWHANVZAAC4AACCAACmANdVANcHANbZAABKAACCAACmAABOAABeAAAeAPaRAOBVANkdAAAMANmlAABqAN6LANpZAAC4AN5hANybANtJAACwANvjAAEKANxnAABGAACWAN4jAN1JAAECAN3HAAAKAAAaAABeAACCAOAnAN9hAABGAN_ZAAC4AACCAAAeAPBdAOiLAOFHAAAQAORhAOIZAABmAOOjAOLbAAEIAONJAAEEAAAaAOQlAABEAACAAOTZAABmAObbAOWJAAA2AOajAOZnAABgAACmAABcAOhJAOgjAOflAADSAAEmAABWAAAaAOkZAABmAO2jAOtbAOohAAEIAOqnAABgAOslAABeAAA-AO1HAO0JAOxhAABcAOzlAAEiAAEmAAAcAAAkAPAlAO5hAABEAO_HAO-JAO9bAAD6AABWAAAcAABAAACAAPLnAPEhAABGAPGZAAC4APKbAPJjAADgAAAyAAAuAPZLAPYjAPXJAPQlAADSAPUhAPTbAAEKAAAuAPWZAAC4AACCAADoAAC-AAAeAQUVAP1nAPedAAAMAPglAABqAPwbAPtZAPkhAABoAPqJAPnHAAAaAPpLAACwAABwAPsjAADgAACGAPvjAADgAACOAP0ZAPzhAABoAABQAAAYAQRLAQEHAP5ZAABKAQDbAP8JAACwAQChAP_lAABqAQBjAAEOAACWAACgAAAYAQQJAQHbAACwAQPjAQKlAABqAQOhAQNZAAEGAAAYAACmAACkAAAWAQTdAAAMAAAeARWLARBdAQsHAQhhAQaZAAAmAQgbAQdjAAEQAQflAABwAACAAAAYAQrjAQobAQlJAAA2AQnnAABgAACgAQqZAAAmAAAYAACGARAJAQ3jAQwbAAA2AQ2ZAQzhAADyAQ1lAADSAABOAAAYAQ_hAQ6bAAA2AQ-ZAQ9lAACCAACAAAAYAACGAAAWARLhARKbARJZARGjAABWARInAABoAAC-AACMAAAuARVjARQJARPlAADSAABOARUnARTbAADgAAAuAACSAACGARuHARtJARmnARfbARcjAADgARehAADkAACGARlZARihAABoARkjAADqAACGAAAYARsdARrhARqjAABcAAD0AAEeAAAeAAAcAAAKAX_nATsbARzjAADgATBTASURASFVAR4hAADYAR6ZAAAYASALAR9HAAAKAR_JAAAcAABcASCdAAAuASElAAA0AACCASTLASMHASJJAAAWASLlAACEAABYASOhAADYASSJASRlAACIAAC8AABcAAAoASuVASjJASiHASZLAAAcASbhAADkASdZAAAaASfdAAAuAShlAAA0AACCAAAUAStHASmlAAA0ASsLASpZAAAkASrdAAAuAACQAADSAAAUATAHAS3JAS2LASzZAAAaAS1dAAA2AACMAAAoAS_LAS-hAS7ZAABoAS9dAADUAACMAAByAAAoAAAUATrJATaHATPLATGhAADkATIZAAAaATORATLdAAA2ATNVAAAKAAAyAACGATRhAADkATTZAAAaATZVATYRATXdAAD2AAD4AACGAAAoATqhATpRATkVATfZAABoAThLAAEMATjdAACSAAAmAToLATnlAACIAACAAAAoAAAUAADiAAAgAVWZAUddATwhAABoAUIRATzVAACMAT9TAT8LAT3HAAAmAT5jAADsAT7JAAEWAABcAAAoAUBHAUALAAAmAAAoAUHJAUGLAUFjAAD-AADiAAAoAAAgAUcHAUTJAUMLAAAmAUSVAUPTAAAwAURjAADqAACGAAAoAUVLAAAmAUbTAUaVAUZjAAC-AAByAAAoAAAgAAAUAVDJAUsHAUhjAADqAUrlAUkLAABIAUqVAUnRAACcAUphAABoAAEcAAAoAABeAVCRAU7VAU2jAUxLAAEAAUzhAABoAU1lAACcAABwAU4hAABoAU6lAACcAABeAU9hAABoAVBjAVATAADsAAAuAAEYAAAUAVVVAVMRAVHlAACcAVLjAVKTAADsAAAgAABeAVOhAABoAVUjAVTTAVSlAACAAABMAAAgAAByAABaAXOTAWbRAV6JAVbHAAAWAVtLAVmhAVfjAACGAVhVAAAcAVjdAADWAVllAAC0AABeAVsjAVpVAAAcAVrlAADSAAC8AABWAVzhAVyVAVxdAACSAAAmAAAoAV5dAV4VAV3jAAC-AABWAAAoAAAmAWKjAWDVAWCHAV_LAAAKAWBdAAC-AAA2AAAaAWJLAWIHAWHdAADcAABaAAAaAAAoAWahAWTVAWSHAWPLAAAKAWRdAACSAAA2AAAaAWZLAWYHAWXdAADUAABaAAAaAAAoAABWAXNJAW-VAW9HAWuhAWhLAAAcAWjjAABcAWpFAWmdAADGAWolAADIAABeAWrdAADGAWtlAADIAABeAW8jAWxLAAAcAW3FAW0dAAC-AW2lAACAAACCAW5dAAC-AW7lAACAAACCAABWAAAUAXMHAXFhAXELAXDdAADUAACMAAAoAXLdAXKLAXJjAAD-AABWAAAoAACMAAAUAADEAX-RAXtVAXsHAXjhAXiJAXVLAAAKAXXjAABcAXdFAXadAACSAXclAABOAABeAXfdAACSAXhlAABOAABeAAAgAXlLAAAKAXrJAXqjAXplAAEkAAEoAABWAAAgAADmAX9HAX8JAX1hAX0LAXzdAADUAAAuAAAoAX7jAX6LAX5dAAD-AAAuAAAoAABWAAAgAADmAAAYAZjVAY-TAYjRAYYlAYLLAYGHAAAKAYIbAAA0AYKhAABOAACmAYXdAYOZAACMAYQbAAAuAYShAABOAYWHAYVjAACAAABWAACmAAAeAYiLAYbHAAAKAYdJAAAcAYhjAYghAACGAACmAACWAAA-AYvLAYuHAYnJAAAcAYthAYqlAABwAYsjAABAAACWAABGAAAUAY9dAY8lAYzbAAAuAY7hAY2ZAACCAY6HAY5JAADIAADEAAAUAABGAAA-AAAeAZWRAZVJAZILAZDHAAAKAZHjAZGhAAECAACmAABiAZOHAZNlAZMjAAEkAABiAAA-AZUhAZTdAZSlAABOAAA-AAAeAACmAAAgAZiHAZhJAZgjAZdLAZchAABcAABGAZfhAABcAABGAABiAAAgAAAUAabLAaadAaZlAaCHAZzJAZqbAAA2AZsZAAAmAZuhAABwAZyRAZxjAADSAABWAABGAZ1ZAAAmAaBTAZ-RAZ5bAABsAZ7hAABwAZ9jAADeAABWAaAhAABwAABGAAAgAaOJAaFbAAA2AaNhAaMRAaJTAAC0AaLZAACCAADmAAAUAACmAaYTAaXRAaWhAaTZAACCAaVbAABQAAAaAACmAAAUAAAgAAB0AAAOAAAoAqyNAjLXAc8nAbZVAaiLAAAoAakdAAAOAamlAAB0Aa-HAazJAaqTAAAgAasRAAAUAauhAACmAayZAaxbAAAaAABQAACCAa9bAa2hAACmAa4RAAAUAa8TAa7ZAADmAACCAAC0AAA2AbOJAbNZAbCTAAAgAbGRAbFhAABGAABwAbMbAbLhAbKjAABWAADeAABwAABsAAAmAbYbAbXZAbWhAbTRAABGAbVjAABWAADSAABwAAAmAAA2Ab_TAboRAbdHAAAUAbfJAAAgAbhjAABiAblLAbkhAABGAABcAbnhAABGAABcAbqJAAAgAb4LAbzHAbuhAACmAbwdAAAeAbylAAA-AABOAb1lAAA-Ab3jAABiAAEkAb-HAb7jAABiAb9hAACmAAECAAAKAcbRAcQLAcDdAAAeAcFlAAA-AcPbAcIhAABGAcOZAcLHAAAUAcNJAADEAADIAACCAAAuAcSHAAAUAcaJAcVhAABGAcZlAcYjAACWAABAAABwAAAcAcnlAceLAAA-AcmHAclJAcijAACWAckhAACmAACGAAAcAAAKAc1LAcqdAAAeAc0ZAczbAcyhAcvHAACmAcxjAABWAACAAABOAAAuAACMAc7HAc6bAc5hAACmAABOAAA0AAAKAhQbAfnZAdwTAdBRAAAYAdTVAdEHAADmAdGJAAAgAdOhAdJjAABWAdLLAAAoAdNdAAAuAAD-AdQLAAAoAdSdAAAuAADUAdVHAADmAdfhAdeLAdZJAAAgAdbjAABWAddlAAEoAAEkAAAKAdhJAAAgAdvLAdujAdpFAdodAdnlAABeAABOAACSAdtdAdslAABeAABOAACSAABcAAAKAekRAdzJAADEAeDVAd2HAAAUAd-hAd5dAACMAd7LAAAoAd9jAABWAAD-AeALAAAoAeCdAACMAADUAeFHAAAUAeVhAeIjAABWAeULAePFAeOdAeNlAACCAACAAAC-AeTdAeSlAACCAACAAAC-AAAcAejLAeijAedFAecdAeblAABeAADIAADGAehdAeglAABeAADIAADGAABcAAAcAfGJAe3jAeohAABWAewVAerLAAAoAetHAAAaAevdAABaAADUAeyHAAAaAe2LAe1dAAA2AACSAAAKAe_VAe6LAAAoAe8HAAAaAe-dAABaAADcAfBHAAAaAfFLAfEdAAA2AAC-AAAKAfmHAfVLAfQhAfLdAAAmAfNVAAAoAfPjAABWAAC-AfSVAAAoAfUdAAAmAACSAfdhAfYjAABWAfcVAfblAAC8AADSAAAcAfljAfkVAfjdAfilAABeAAC0AADWAAAcAACGAAAWAghdAf8JAfrVAABaAf1RAf0hAfvjAAByAfxTAAAgAfzlAABMAACAAABoAf7lAf4jAABeAf6TAAAgAADsAACcAgUHAf_RAAAUAgHVAgGhAgDjAAEYAgFTAAAuAADsAABoAgNjAgMhAgLlAABeAACcAABoAgTLAgShAgRlAABwAACcAABoAAEAAggjAgXlAABeAgfLAgaVAAAoAgeRAgdhAAEcAABoAACcAABIAADqAhPhAg4RAglHAAAUAgvJAguLAgpTAAAgAgrVAAAoAgtjAAByAAC-AAAmAg3LAgyVAAAoAg2TAg1jAACGAADqAAAwAAAmAhOVAhFTAhCHAg9JAAAgAg_LAAAoAhBjAADiAAD-AhELAAAoAAAmAhHLAAAoAhNHAhMjAhLJAABcAAEWAADsAAAmAACMAABoAjKjAh9TAhUJAAAgAhmHAhXhAADiAhZRAAAUAhfVAhcLAAAoAhelAACAAACIAhlZAhkLAhjdAAAmAACSAAEMAABoAhyLAhxhAhwZAhrVAAAoAhtRAACGAhvdAAD4AAD2AAAaAADkAh8hAh7ZAh2RAACGAh6dAh5VAAAyAAAKAAA2AAAaAADkAirRAiSVAiBHAAAUAiLJAiELAAAoAiGhAAByAiKZAiJdAACMAADUAABoAiNLAAAoAiRZAiQdAACMAAA2AAAaAieJAiVHAAAUAidlAiYLAADSAicZAibdAACQAAAuAAAkAAA0AigHAAAUAiqLAiphAioZAindAimlAACCAAA0AAAuAAAaAADkAAAcAi7VAiuLAAAoAi2HAi1hAiyJAABcAi0lAAC8AACIAADYAi6JAi5lAABYAACEAAAWAjJhAjIZAjDLAjCdAjBlAACCAAA0AAAuAjHHAjGJAABcAAAcAAAKAAAYAADYAADgAnbTAliRAkpVAjoLAjRHAAAKAjTJAAAcAjbnAjWdAAAeAjYhAAEeAjajAAD0AABcAjjbAjeZAAAYAjihAjhjAACGAADqAABoAjnjAjmhAACGAADkAADgAj-dAj1hAjsjAACGAjyJAjvnAACSAjxbAAAuAADgAj0lAABOAADSAj3bAAAuAj5ZAACMAj9jAj8nAAC-AABoAABWAkUHAkBJAAAWAkLjAkEhAACGAkKbAkHZAAAYAkJlAACAAACCAAA2AkTbAkOZAAAYAkShAkRlAABOAADSAADyAAA2AkghAkXjAACGAkbbAkaZAAAYAAAmAkfJAkenAACgAABgAAA2AkoZAkjbAAAYAknjAkmlAACAAABwAAEQAAAmAlJnAkuLAktdAAAeAAAMAk8HAkxJAAAWAk7bAk0jAACkAk6lAk3hAACmAk5ZAAAYAAEGAABqAACwAlIZAk_bAAAYAlHJAlChAACgAlGlAlFjAACWAAEOAABqAACwAABKAlhdAlglAlRbAlOZAAAYAlQhAABQAABoAlVZAlUjAACOAADgAlfhAlaJAlZjAACGAADgAleHAldLAABwAACwAAAaAABoAABqAAAMAm8VAl9dAl0nAlnLAAAeAlpjAAC-AlrJAADoAlzlAlwhAlvZAACCAAC4AlybAAAuAAEKAADSAl8hAl7ZAl4bAAAuAl6jAAAyAADgAAC4AABGAmdLAmcZAmLjAmClAACAAmKhAmFHAABAAmHJAAAcAmJbAABWAAD6AABEAmVbAmOHAAAkAmQJAAAcAmUhAmTlAAEmAAEiAABcAmbhAmanAmZlAAA-AABeAABgAAEIAABmAm7HAmwhAmvZAmobAmjJAAAaAmljAABWAmnlAAEmAADSAmuJAmrjAABcAmtnAACmAABgAAA2AABmAm6ZAm1jAm0lAACAAABEAm5bAm4JAAAaAAEEAAEIAABmAAAQAnadAnZlAnGLAnBnAAAeAnFhAnEZAACCAAC4AABGAnYZAnJhAACCAnRbAnMjAABeAnQJAnPHAAAaAAAKAAECAnXJAnWjAnVnAACWAABGAAEKAACwAAC4AABqAAAMAovdAoClAn9nAngLAAAeAn8bAnjjAABeAnxhAnsRAnnVAABOAnpHAACmAnrZAACCAABKAnuHAACmAnwZAACCAAC4An7RAn6ZAn1VAACMAn5HAn4JAAAaAAAcAABAAADuAACGAACaAoBbAoAjAABeAABiAACaAouVAofRAoSLAoHnAAAeAoRjAoQbAoLJAAA2AoNHAAAKAoPhAAEaAADCAACaAABiAoejAodbAoWhAAEaAocHAoZZAACMAobnAABgAABoAABwAACaAABkAothAosjAorbAooHAolLAAEQAonZAABWAAC4AoqZAABWAAC4AACaAABkAABEAABqAqxbAqwVAp9RApaLAo_hAo2HAAAKAo8jAo5JAAECAo7ZAABWAAEUAo-nAAEeAABiApRZApCJAAC6ApEHAAAKApQjApLFApKlApJnAAA-AADCAADOApPlApOnAAA-AADCAADOAABcApZjApYlApVJAADSApXHAAAKAAEUAACCAADuAp8JAprHApkjApfhAABcAphZAAAaApjlAAEkAACCApmZAAAaApqhApplAABOAABkAADuApzhApyZApvjAABWApxlAABOAABkAAAmAp7ZAp6jAp5lAp4nAACWAADUAABwAADaAAAmAADQAqvZAqahAqJHAqCJAAAaAqILAqFjAABWAqHlAABwAABkAADQAqZLAqMjAABWAqYJAqTFAqSlAqRnAAA-AABiAABkAqXlAqWnAAA-AABiAABkAAAWAAAQAqkJAqdHAAAaAqjLAqijAqhlAADSAABEAACGAAAQAquLAqtHAqsjAqrlAqqnAAA-AABGAABEAACGAAAWAADQAABmAAAMAABCAxAHAunLAsyJArlTAq4RAAAWAq6VAAAcArQdArHhAq-jAABcArAZAAAmArGXArDnAADCArFbAAA2AADgAAC4ArPlArKbAAA2ArMjAADSArOZAAAmAABWAABOArkXArbhArUjAABcAraZArXbAAAaArZnAADCAABgAACMArjZArebAAAaArijArhlAADSAABOAAEaAACMAAAMAsJbArodAAA2ArqZAAAaAr6RArtVAAAKAr5XAr0hArxjAABcArzlAABwAACAAr4jAr3lAADSAACCAAAyAAAMAsIXAsBhAr-jAABcAsAlAABwAACOAsHVAsGjAsFlAADSAACCAACGAACMAABmAsdjAsSRAsNVAAAKAsRdAsQlAADSAAA0AAAuAsUhAABcAscZAsXdAAAmAsbXAsalAADSAABQAABCAAAYAsxXAsmRAshVAAAKAsldAsknAAASAADgAAAuAswZAspdAAAmAsvVAsunAstlAAB0AABeAABgAAAuAAAYAACaAtedAtdbAtKjAs_TAs4RAABsAs6VAAAuAs8hAAEQAs-lAABeAABOAtBhAAEQAtHRAtEZAAAmAtGnAABgAABoAtJlAABeAACqAtUTAtNRAABsAtTlAtQZAAAmAtShAABwAACeAACYAtclAtXhAABwAtbRAtaZAAAmAACeAACGAACYAADKAumbAuBVAtiRAAAKAtyTAtlZAAAkAtxXAtsjAtphAABAAtrlAACAAACCAtwlAtvhAABwAACeAACYAABmAuAZAt5hAt2jAABWAt4lAABwAACYAt_XAt-lAt9nAAB0AACgAACqAAAgAAESAulTAuURAuTXAuMjAuHhAACGAuJZAAAYAuLlAADeAACCAuOZAAAYAuShAuRlAABwAACYAACeAAAMAukXAudhAucZAuZjAABWAublAABwAACYAACMAujZAuijAuhnAABiAACSAACUAACMAAAMAACiAABSAwPJAvmVAvldAu-TAutRAAAWAu3nAuwjAAC-AuyhAADGAu0XAAAOAu2ZAAAwAAC4Au9lAu6ZAAAwAu8hAADIAABoAAA6AvMRAvLlAvCbAAD2AvEhAABOAvKXAvHnAAAOAvJZAACMAABoAACaAAA6AvcXAvPnAAAOAvXZAvSbAAAaAvWhAvVlAACCAAA6AADYAvbjAvahAABcAABoAADsAvkbAvhjAvgZAAAaAAC4AvjZAAAaAAC4AACaAAACAwOXAv9TAvqRAAAWAv0nAvzZAvuhAADCAvwbAAAaAvyjAABiAAEgAADMAv8dAv7lAv6hAv5ZAACCAADMAAEeAAA6AAACAwNbAwAZAAAaAwMRAwHjAwGdAwFlAABeAAA6AAACAwLnAwKhAABGAAD8AAD0AADMAACKAAAoAw_dAw-lAwtVAwsbAwVTAAAuAwhhAwYRAABOAwgXAwbnAAAOAwdZAACCAwfjAABeAADsAAAgAwjjAABeAwrXAwmnAAAOAwqRAwpZAACMAABoAACGAAAgAADKAw9bAwwjAABeAw8TAw3RAw0ZAAAYAw2hAABQAACeAw7ZAw6hAACCAAECAADMAAAcAADKAAA6AAACAyydAx9lAxibAxhZAxSRAxHTAAAYAxJhAACCAxLjAABeAxRJAxOVAACMAxQLAAA2AABAAABcAxUjAABeAxeTAxXVAAAuAxZhAACCAxdLAxcJAAA2AABcAAAKAxghAACCAACGAAA8Ax8ZAxlhAACCAx7jAxyTAxxnAxqVAACAAxwJAxtLAADSAxvRAACOAAAKAADKAACmAx6JAx5RAx2LAADSAx4VAACMAACKAAB2AADKAAB-AAA8AyxhAywLAyjJAyWTAyJRAyEVAAAcAyGnAADWAyIZAAEWAAA8AyLVAAAcAyVXAyUZAyPjAADyAyRbAAA2AyTnAADwAADgAAA8AAAUAyYbAAA2AyiRAyhVAygXAydnAAAOAyfZAACMAAA8AACaAAA0AAB2AyvjAyubAyrRAyoVAAEaAyqZAABWAAA8AytZAABWAAA8AADKAACYAAA6AACyA02LA0NJA0MZAzhbAzQVAy5RAAC6Ay7TAAAcAzBjAy-hAABWAzAlAADSAACyAzPXAzOhAzJFAzIlAzHnAAB0AACkAACsAzNlAzMnAAB0AACkAACsAACGAAAUAzgRAzfXAzUTAAAYAzahAzXjAABWAzZnAABGAAC-AzelAzdnAADAAACmAACyAAAMAACoAz5TAzujAzlVAAAcAztXAzsRAzphAACGAzrlAADSAACyAACoAAAMAz4hAzxVAAAcAz3XAz2RAz1nAABGAABgAACoAAAMAAB-A0LXA0KRA0DjA0CVAz_hAAECA0BlAADSAACyAAAuA0JnA0IlA0HVAAB0AAAuAABeAABgAAB2AABCAAA4A01bA00ZA0hTA0SRAAAYA0gVA0ZhA0WjAABWA0YlAAEmAACYA0fXA0ejA0dlAACAAACyAABcAAAUAACoA0zVA0yRA0rhA0qXA0nlAABOA0pjAABWAACYAAAgA0xXA0wlA0vnAAB0AACmAACyAAAgAAAWAACiAAA4AABSAAAC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3892
