module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [384, 1984, 1984, 1952, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [129], [130], [258], [132], [514], [260], [136], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨407, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨660, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50372, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787652, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨800328, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2635, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2244, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14920, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨208896, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨606248, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨327720, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨300288, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36936, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨12312, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800080, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14672, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592936, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547072, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589896, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨632360, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨626688, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨13864, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨630808, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426824, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340016, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341504, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨348160, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨20520, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨217136, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨787784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58184, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236592, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692248, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨39448, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨329240, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨300568, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨693800, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59540, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59651, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198184, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59672, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692992, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨551192, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38240, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233552, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25880, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨405544, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199240, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21296, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨408648, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨25252, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨353024, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨396368, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨407904, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨669952, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25384, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨13616, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨363032, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406784, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨693552, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨801072, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303152, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨239872, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨369408, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨631552, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨852816, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361296, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303912, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨801320, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394520, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨342624, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨428312, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238944, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222464, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨219744, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218624, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨394024, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨672552, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨299048, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨416328, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨545616, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37712, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299824, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AZwJAJVTADgLABflAAgfAAHNAAAWAAJXAACeAAVRAAMHAAAMAAObAADwAAQZAAEiAAShAADSAAUjAABKAAA4AAfHAAYZAAEWAAabAADwAAcjAABKAAehAABEAAA4AABMAAiVAAAyABIdAA1nAAmjAAA6AAoNAAAcAAuRAArZAADQAAtHAAAMAABQAAwXAACgAA0HAAzZAACUAABOAABMAA_hAA4RAADSAA6ZAACSAA8jAABKAA-bAABSAAB2ABBbAABSABHZABERAADQABGjAABKAAB2AAB4ABeXABLNAAA0ABTRABOHAAAMABQnAAEeABShAADSAABqABdHABWjAABKABabABZZAABWAABCABcnAAEeAABwAAASAAAUACTdABiVAAAyAB8RABvXABmnAACgABoHAAAMABqfAABIABsZAADQABuNAAA0AABQAB7nAByHAAAMAB0NAAAcAB2ZAADQAB4bAABSAB6jAAA6AADUAAAkACIXAB_nAACgACBfAABIACHZACEHAACUACGNAAA0AACYAABGACSnACRfACMNAAACACQHACPhAAA8AADKAABMAAAaAAAkACVVAAAyADBRACwXACZNAAA0AClZACcbAAAmACkjACfHAAAMAChnAABeACjhAAB8AABqAAByACvhACojAAB8ACubACrfAACKACtHAAAMAABQAAByAACSADAfAC_nAC4ZAC1bAAAmAC3jAAC8AAByAC-hAC7bAAD4AC9jAAB8AAByAACSAAAgAAAUADXXADWZADFNAAA0ADNHADIbAABWADMjADLhAACMAADKAAByADVnADUfADRbAACKADThAAB4AADKAAASAACCAABCADffADenADdZADchAAB4AADKAABCAAAgAAAUAGaNAEzHADkRAAAMADmXAAA0AEOfAD7nADqbAABaAD0VADtlAAAYADvZAABQADxdAAAOADzhAABqAACSAD2jAADGAD4ZAABQAD6hAABqAAA4AEDVAD-lAAAYAEAZAABQAECdAAAOAABoAEFZAABQAENdAEIbAABaAEMjAELhAACMAAD0AADeAAAgAEeVAEVnAESlAAC4AEUhAABqAAC0AEdhAEcZAEZbAABWAEbjAACMAAB2AABOAAD0AEqnAEhhAABqAEplAEodAElbAABiAEnjAADGAADyAAAUAAAaAEyZAExhAEwdAEvlAACSAAAaAAAUAAD0AABOAFXfAFCVAE3lAAAYAE5dAAAOAFBZAE8bAABaAFAjAE_hAADCAABEAAByAACUAFWRAFFXAAA0AFRnAFIZAAEgAFKbAABaAFMjAADGAFQlAFPhAAD6AAA4AADMAFVhAFUlAAD8AAAkAABkAABAAFZXAAA0AGLRAFyVAFnlAFenAAC4AFghAADKAFmZAFjbAAAmAFldAABCAAA8AAB4AFxZAFqdAABCAFsbAAAmAFwjAFvhAAB8AABEAAByAAEWAGAnAF_dAF-lAF3bAABiAF5hAAD6AF7ZAAEaAF9jAADGAAA4AAAaAAAUAGKdAGJlAGIhAGFbAADYAGHjAAB8AAB2AABkAAAaAAAUAGZVAGYdAGPnAAEcAGXhAGWZAGTbAAA-AGVjAAEQAAB2AABOAAD0AAAqAABAAH0HAGdRAAAMAHTfAG4XAGrlAGiVAAAaAGkjAABmAGmZAACkAGobAACKAGqhAADmAAA4AG3nAGubAACKAGwZAACkAGyjAABeAG2VAG1dAAAUAAByAADoAAAeAHSVAHFlAG8bAACmAG-ZAACsAHAjAACqAHEnAHDhAACoAAA4AADeAHRnAHKbAHJhAAB-AADuAHQhAHNjAACMAHPZAAB4AADcAADuAAAeAABUAHjVAHilAHhdAHYjAACqAHabAAA-AHchAACoAHgXAHfnAAAgAAB2AADyAAACAAAWAHzXAHyZAHxlAHwdAHpbAABWAHrhAACSAHvjAHunAABeAAECAAEKAAACAAAWAADAAABUAI2RAIjlAIKVAIFfAH6XAAAaAH8bAACmAH-ZAABGAIAhAADKAIEdAIDjAACqAAA4AACUAIJdAIIZAABCAABQAAACAIiXAIXfAIOhAAC0AIWnAIRjAABeAITZAABOAIVbAACKAAA4AABqAIhdAIgZAIbbAAAmAIdnAABoAIfhAACSAABqAABQAAACAABUAI1nAI0fAIrZAIoXAABOAIqhAAB4AABEAIvbAIuhAAD4AABEAIzjAIyhAAB8AABEAADMAAAWAAAeAJUVAJTXAJElAI7fAAAaAJDdAI-nAAAgAJCZAJBhAACSAABqAABQAAACAJIdAJHfAAAUAAAWAJSnAJRfAJQZAJNbAACKAJPhAAB4AABEAACUAAACAAAcAABMAABAARzbAMKjAK5LAJadAABSAJclAABKAKIVAJzZAJgRAADiAJiHAABWAJsXAJlfAACAAJnNAABUAJphAAA4AJrnAACEAABqAJyNAJvfAABaAJxhAAA4AAC0AABMAKHhAJ2RAADkAKAXAJ5nAACEAJ7NAABUAJ9HAACMAJ_fAACAAABQAKCHAACMAKGNAKFfAABaAABOAABMAACSAKoZAKVfAKMnAAB2AKONAABaAKQHAABWAKURAKTXAABOAAAgAACCAKnXAKgRAKZNAABgAKbHAABWAKdnAADeAKfhAAA4AABqAKiHAABWAKmNAKlhAAA4AADKAAASAAAUAK4RAKzXAKyhAKtNAABuAKvfAADyAKxHAACMAABQAACSAK3fAK2nAAB2AAAgAAAUAABCALzNALYHAK9nAADGAK_ZAABWALRRALCXAABMALKVALFdAADEALHhAACMALJfAABaAAB4ALMfAABaALQdALPlAAByAAAaAAAUALTfAABaALXXALWhAACMAAB4AABOALanAADGALuhALdZAAA4ALlRALgfAABaALklALjdAAByAACUAAEWALnfAABaALtXALsVALrlAADaAAEWAABAAABOALylALxdAAByAAA8AABEAL_HAL6nAL3fAAB2AL5dAABwAAACAL-lAL9dAAByAAAcAAAeAMFnAMCfAAB2AMEdAABwAAACAMJdAMIlAAByAAAeAAAcAOGLAMtfAMONAABaAMUXAMRVAACAAMTlAADwAACqAMiHAMXZAABWAMhnAMahAAB-AMgRAMdVAABAAMfdAABSAAEQAAB8AABeAMsRAMllAADwAMrVAMoZAADiAMqdAABSAAEYAACqAABMANfRANAVAMxHAABAAMzZAADiAM_NAM8nAM3dAAAcAM5lAAAeAM7XAABUAABmAM-XAABUAABeAABQANaXANNZANEHAABWANMlANHnAADsANJhAACIANLNAABgAABqAACqANPdAABSANZhANUNANTlAADuAACqANYHANXlAABEAACqAABQAAEQANelANddAABSAAAUAAAaAN_XANyZANjHAABWANtNANmdAABSANoVAABUANslANrhAACIAAB8AACqANxlANwhAACIAAB8AACGAN8VAN7nAN2NAABUAN6HAN5hAABkAAB8AABQAAC8AN-dAABSAABCAOFlAOEZAODhAACIAAB8AABOAABmAPwNAOxHAOeRAOLXAABMAOVVAOUnAOPdAABiAORlAACYAOTfAABaAABmAABeAOXfAABaAOdlAOcnAObdAABiAAAUAABeAAAaAOgfAABaAOiZAABWAOwnAOrVAOqXAOndAAAgAOphAABqAAB8AABOAOvlAOudAABiAABCAABGAAC8APZRAPCXAO1ZAABgAPBdAO4fAABaAO6nAABiAPAVAO_hAO-lAADKAAEWAAB4AACuAACUAPQVAPNlAPIZAPHnAABcAABeAPMnAPLdAABiAACUAABeAPPfAABaAABmAPYnAPTfAABaAPXlAPWdAABiAAAUAAAaAABeAPvVAPcfAABaAPknAPjlAPgXAAAkAPidAABiAAAqAAESAPuXAPtZAPshAPrdAPqlAACSAAESAAEUAAB8AAC8AABeAABAAQyHAQfXAQGRAP5dAP2VAADEAP4nAAC-AABsAQFnAQEfAP9hAAB-AP_ZAABOAQDVAQClAAAaAACSAAEQAAACAAAcAQWVAQPfAQMnAQLhAAB-AAB8AQOdAAAUAAAcAQTnAQSdAAAgAAACAQVZAABWAAC8AQYZAABWAQefAQdhAQcnAAB-AABsAAB8AADAAQxlAQwnAQjZAABWAQrRAQqVAQndAADEAQphAADKAAEOAABUAQvfAQuhAAB-AAB8AABOAABeAABYARqXARZRARKnARBfAQ-VAQ5dAAAUAQ7lAAAaAQ9ZAABOAACUARAhAAD0AAC2ARJlARIdARFVAAAgARHZAABoAABQAAACAAAWARQfARPVAROdAAAUAAAcAABsARYlARXdARWZARVVAABCAABsAABQAAACAAAWARpVARolARldARefAAAUARgnAAAgARkZARjhAACSAABqAABQARnnAAAkAAAcAAESAABAARylARxRARwVARvhAADKAADOAABUAABMAABYAWvjAVARATxVASkXASHlAR6NAADaAR8fAAAaAR-LAABKASGdASBnAAAgASDHAAEEASFZAABCAABQAAACASRLASKnAACEASMHAABAASONAABUASQhAADkAABqASXNASUHAABMASWhAABuAABEASbdASanAAAgAAAeASjfASinASfZAABOAShhAAD0AACSAAAcAAACAS-HASnLAABAASzNASyfASrlAACOAStZAABQASvdAAASASxhAACMAACSAACKAS1lAAEEAS9fAS6ZAS5nAACiAAAeAS8hAACMAAEGAAAWATULATLNATKfATDlAAAWATFZAADAATHdAAACATJhAADkAACSAACKATTZATOhAADkATSfATRnAADqAABqAACKAAAwATkNATdZATcfATZlAABGATbhAADCAABEAACKAThlATgfAACOAACKATjnAADGAAEAATwZATndAABCATvfATunATrhAAB4ATtlAABGAABEAAAcAAACAAAwAUjXAUMNAT1hAABuAUBlAT4LAABKAT6HAABMAUAZAT9fAABOAT_nAADGAAB0AAB6AULZAUEHAABMAUKdAUHnAABoAUJfAABOAACmAAA-AACQAUefAUPZAABOAUVHAUSlAAEIAUUhAACMAACQAUdLAUYlAABKAUcnAUbdAAA6AAA-AAAoAAB6AUiLAUhlAABKAACmAADIAU_fAUqNAUnnAADGAUplAACOAAAkAU-LAU1HAU0dAUvZAACUAUxlAABKAUznAAA6AAAkAAA-AU7nAU6ZAU5dAAA6AAA-AAAwAU9lAABKAAAkAABUAACKAV-fAV9ZAVSNAVLLAVGlAAAWAVIdAAACAVKhAADCAADYAVNHAABQAVPhAADCAVRlAACOAABEAVmHAVbLAVWhAACMAVYlAABKAVadAACUAADYAVdnAACiAVfhAACMAVlVAVkXAVjdAAAUAAAcAAD0AAECAV2LAV1XAVuVAVrnAACEAVthAACcAABqAV0dAVxhAACWAVzlAABKAADKAAA-AABMAV8VAV7XAV6dAAAUAADgAABMAABAAAAmAWelAWBLAABKAWRHAWQXAWJNAWGnAADGAWIhAACMAAD4AWPVAWMnAAAkAWOhAACMAAD4AADIAACKAWddAWcZAWbXAWaVAWXnAAAgAWZhAACSAAD4AABAAACKAAAmAADgAWuVAWthAWiHAACMAWsLAWrXAWmNAABUAWqZAWpdAACWAACaAAAmAACKAAD-AAD2AACmAYjRAXmVAW9XAW4dAW1fAAAUAW3nAAAgAAB2AW8lAW7nAAAkAABwAAByAXlfAXWNAXLdAXCHAAASAXELAAACAXGZAABCAXKlAXJhAADKAAA4AADMAXVlAXUnAXPLAAAWAXRZAABGAXTHAACYAACUAABeAAByAXcZAXZlAABGAXbdAABCAAByAXkHAXfLAABAAXjlAXihAADKAAA4AABYAAAwAACKAX-XAX9lAXuhAXrnAAD0AXtfAAC0AAB2AX8ZAX7dAX2HAXzfAABOAX1nAABoAAB2AX4nAABoAX6fAABOAAB2AAA-AAA4AACqAYilAYhdAYQLAYFNAYEfAAACAACKAYLHAYIZAACUAYKhAABEAAA4AYPZAYOhAACSAADOAAAwAYgNAYbHAYafAYVZAABQAYZhAYYnAABqAABeAAA4AACKAYfhAYeZAACSAAB6AAC2AABUAAA-AACqAZVlAY-nAY9hAYyHAYpLAABEAYxZAYsfAAB4AYudAACSAYwNAABqAAACAAAmAY8ZAY1dAACSAY3fAAB4AY7NAY6LAAAeAADgAACaAAAmAAB8AZUfAZTdAZSXAZDVAAAUAZNLAZMZAZHHAACUAZJNAAACAZLhAACSAABqAAAmAZRhAZQZAACSAAAmAAB8AABeAABwAAB2AZvVAZeXAZddAZafAAAUAZcnAAAgAAB2AAByAZufAZtZAZoHAZndAZkNAABQAZmLAACUAABYAAByAZshAZrnAAB4AABeAAB8AAAmAABmAACqAqMTAhvbAc0jAbBRAaQlAZ3VAACqAaJXAZ6fAABmAZ8ZAAAmAaCHAZ_hAAB8AaBnAABeAAB4AaEdAAByAaINAaHLAABYAACUAABQAaLdAAByAaPfAaOnAAB2AAAgAAAUAaonAaTfAAB2AaVdAABwAaXXAABeAanVAaeLAabhAAB8AadZAAAmAACSAagZAAAmAamHAalNAakhAABqAACSAAACAACUAAAUAaqhAAB8Aa2HAatZAAAmAa1dAa0fAaxNAACaAazLAADgAAAeAAB4AACSAbALAa5ZAAAmAa_fAa-dAa9NAAACAABqAACSAAB4AABEAb_VAboXAbFlAACqAbHdAAA-AbZLAbKNAABUAbQHAbNhAAC2AbPZAAB6AACSAbSfAACKAbYZAbVhAAA4AbXnAABeAABqAABQAblNAbgHAbdZAAAwAbfhAADOAACSAbkZAbjhAAA4AABEAACUAbnfAACKAAACAbqlAACqAb6hAbtZAAA4AbvdAAA-Ab1HAb0nAbzfAAB2AABOAABoAb5fAb4nAAB2AABoAABOAb-nAb9fAAB2AAC0AAD0AcpXAcCfAACKAcSNAcNZAcGHAAAwAcMLAcJlAABYAcLhAAA4AADKAABAAcRlAcQdAAByAABCAABGAcedAcVlAAByAcXnAABeAcdLAccZAcbHAACUAACYAABGAAAWAcoHAcnLAcmZAcjlAADMAclhAAA4AADKAABCAAACAAASAcvdAcslAAByAcunAABwAAAkAczfAcynAAB2AAAgAAAUAekRAdnfAdIlAc5VAACmAc7hAAD2AdHHAc-LAAD-AdAXAACKAdGNAdDZAAAmAdFdAACaAACWAABUAACMAdmLAdXHAdMdAADgAdOZAAAmAdQXAACKAdSVAABAAdWnAdVhAAD4AACSAAAgAdZXAACKAdhNAdcVAADIAdgnAdfhAAD4AACMAAAkAdlnAdkhAAD4AACMAADGAABKAdpZAAAmAeVNAeCHAdzLAduVAABAAdwXAABMAdydAADgAAAUAd1XAABMAd9VAd4dAAA-Ad8hAd7lAADKAABKAACWAeBnAeAhAABqAACcAACEAeOLAeNnAeMhAeHVAAECAeJXAAD0AeLdAAAcAAAUAACMAACiAeUhAeTlAeSdAADYAACUAABKAACMAedLAecHAebhAealAABEAACOAADCAABQAejlAeidAehhAADYAADCAAACAAAWAf0VAfDXAeofAACKAe-NAerLAABUAe1HAewnAevlAAAkAABKAeyZAAAwAe0dAAA-AAA6Ae3dAAA-Ae9ZAe8lAe7nAAAkAAA6AABKAACUAfCnAfBlAAAkAACOAADGAfbNAfKfAfHLAADIAfJlAACmAABKAfaZAfVHAfOLAAB6AfUlAfRnAAAoAfTdAAA-AAA6AABKAfZlAfYhAACQAACMAAEIAABOAfzhAfolAffZAACQAfnHAfidAAA-AfmnAflfAACmAABOAABoAABMAfyLAfxHAfsZAAB6AfwfAfvnAAB0AADGAABOAABMAABKAABuAhCXAgpHAgULAgFNAf6ZAAAwAgEdAf9fAAACAf_nAAAcAgDhAgClAABEAABGAAB4AABCAgNZAgKlAgJnAAEAAADGAgMfAACKAACOAgPfAACKAgTlAgShAABEAADCAABGAgeNAgXZAAAwAgdhAgafAACKAgcnAABqAADqAADkAggfAACKAgolAgnZAgmdAglhAACSAADkAAACAADAAAAWAhBLAg2NAg1lAgufAAAWAgyZAgxhAAEGAACMAg0nAAAeAACiAAEEAg4fAACKAhAlAg_ZAg-dAg9hAACSAACMAAASAABQAACOAABAAhglAhXLAhSNAhPdAhIfAAACAhKnAAAcAhOZAhNhAACSAAD0AABOAhRnAAAeAAAgAhWHAhVhAABEAABuAABMAhfnAheHAhdNAhchAABqAADkAABUAABAAACEAhuNAhtfAhsLAhldAAACAhrnAhqHAhpZAABQAABCAAEEAAAgAABKAAAaAADaAnZjAleLAj1NAi0HAh9XAh2lAABYAh4RAABMAh6VAABUAh8hAADOAADKAiPRAiAVAABAAiClAAESAiGdAiFnAAAcAAAkAiOfAiNnAiKZAABQAiMhAABqAACSAAAgAAAUAifnAiafAiTlAAAWAiVdAAACAiXZAABQAiZVAABsAABCAicVAABsAiedAAAcAAAUAipfAiilAAAWAikdAAACAioVAinZAABQAABoAAAgAitVAishAAC2AAD0AizdAiylAixZAACUAABOAAAaAAAUAjIXAi3lAABYAi5nAABeAjHZAjARAi9fAABOAi_hAAB8AAB-AjCVAABUAjGdAjFhAAEOAADKAADEAABWAjiRAjTVAjSZAjNfAADAAjPhAAB8AjRnAABsAAB-AABWAjbfAjYnAjXZAAC8AABWAjadAAACAAAgAjfnAjedAAAcAAAUAjhhAAB8AAB-AjwdAjlnAAAcAjnfAAACAjvhAjuZAjrVAAEQAjtlAACSAAAaAABOAAB-Aj0VAjznAABsAAC-AADEAk1HAkORAj5VAABAAkNfAkGnAj9XAABeAj_ZAAC8AkBhAAB8AkDdAAEUAkFlAAESAACSAkIlAAESAkMXAkLdAAAqAABiAAAkAABaAkmXAkZVAkSnAABeAkYfAkVlAAAaAkXdAAAUAABiAABaAkdlAkcfAABmAABaAkjZAkgnAABeAkidAACUAABiAklnAABeAABcAk0ZAkpdAACUAkzfAkynAktVAACuAkvhAAB4AkxlAAEWAADKAABiAABaAABgAlJRAlIfAlHZAk6nAAC8AlAVAk9lAABGAk_dAABCAABiAlCXAABOAlGdAlFhAAB8AABqAAAgAABWAABaAldXAlUVAlTfAlOlAAAaAlQnAABeAlSdAAAUAABiAABaAlWnAABeAlcdAlblAlafAABmAABaAACYAABiAABMAm4fAmHRAloXAljlAABmAllZAABOAlnhAAB8AACIAl2ZAltVAlsdAABCAABSAlvnAAC8Al1NAlyHAABQAl0hAAB8AABkAABUAmGHAl9NAl6lAACGAl8hAAB8AACIAmFdAmEVAmBlAACqAmDhAAB8AACIAABUAABSAABWAmnVAmOXAmLlAAAaAmNdAAAUAABSAmcZAmbdAmShAAEQAmYNAmVHAABQAmXlAACqAABEAmalAACqAADuAABSAmmHAmflAACqAmlnAmkhAmjNAABqAABgAACIAADsAABWAm3HAm2ZAmrNAABQAmvnAmuXAABeAABUAm1dAm0lAmzXAABmAABUAAAeAAAcAADiAABAAnYNAnTXAnGHAm9RAABMAnFlAnAVAACqAnEZAnDdAAEYAABSAADiAADwAnSZAnJnAABeAnRhAnMRAAB8AnQVAnPdAAEQAABSAABAAAB-AABWAnXVAnWlAACqAADwAACAAABaAorLAnyNAnnHAninAnfdAAAcAnhlAAAeAAByAnmfAnldAAACAABwAAB2AntnAnqlAAAeAnsdAAAcAAByAnxfAnwdAAACAABwAAB2AoOHAoNnAn6hAn3lAABEAn5dAAA8AAByAoMZAoFRAoEfAn_XAABOAoBVAABAAoDlAAEWAADaAABaAoLfAoIlAAEWAoKdAACUAAByAABaAAA4AADGAoqnAopZAoYRAoXfAoUXAABOAoWhAAB4AACMAABaAooXAohVAogfAoddAAAUAoflAAAaAAByAABaAondAomhAolfAAB4AABaAACMAADEAABMAABWAADGAqLdAqKlApfVApAZAoxRAABCAo3XAo0fAAAUAo2nAAAgAAB2Ao5hAACSAo_NAo-fAo9HAABQAACMAADyAABuApUfApDXAAAUApLRApKHApHNAAASApJhAADKAAA4AABWApTNApSHApRnApQhAABqAAA4AADeAABWAABgApenApdNApcHApZRAACCApbXAAAgAABOAABWAABaAAB2Ap1ZApihAACSAp0RAprXApqHApnNAABMAppfAABOAABaAACMApznApyNApxHApwfAABQAACAAACMAABUAACEAADkAqJRAqIHAp_XAp6NAABMAp-fAp9hAAC0AAA4AABaAqHfAqGNAqFhAqEnAABqAACEAAA4AABUAACAAABWAADiAABKAABSAwCLAtJNArwHAqvRAqSVAABAAqUXAABMAqklAqhdAqYnAAAcAqafAAACAqcZAACUAqgbAqfhAABEAAB4AACKAqjfAAAWAAAUAqufAqndAAACAqtnAqqZAABQAqshAABqAACSAAAgAAAaArDlAqynAAAeAq0fAAAWAq-ZAq7bAq4jAADMAq6hAABEAAB8Aq9hAABEAAD4ArCXArBhAABEAAB4AABOArdVArGXAABUArSfArJdAAACArLZAABQArRbArQnArPhAABqAACSAABoAAAmArchArVnAABqArbjAraZArZbAAA4AACKAABOAABeAAC0ArjfArgdAAACAriZAABQAABCArvXArubArtZArshArpdAACUArrjAAA4AACqAADKAABGAACmAAAaAtIRAsTfAsEVAr1XAABUAr3ZAADAAr5lAAAWAr7dAAACAsDbAsChAr_jAAEKAsBnAAECAABeAACSAABWAsGlAAAWAsIdAAACAsSjAsRbAsQhAsNXAADyAsPnAAB2AAAgAACoAAA-AACqAsvXAsWVAABUAsklAsZnAAAeAshbAschAADuAsgjAsfZAADcAAB4AACMAsjhAADuAAB-AsubAstZAssjAspnAADeAsrhAAA4AACoAACqAACsAACmAs9lAsynAAAeAs8bAs7ZAs6jAs3VAADoAs5dAAByAAAUAABeAACkAACKAtHVAtGjAtFZAtEbAtDhAAA4AADmAACKAACkAABmAAAaAAAMAuxHAuOfAuNXAtcRAtPVAABAAtRdAAAqAtbnAtUhAAD0AtWZAABOAtabAtZjAAB2AAEQAAA-AAEcAt2VAtpnAtgdAAAUAtilAAAaAtkhAABkAtobAtnjAAB2AAB8AADYAtrdAAAUAttlAAAaAt1bAt0hAtzZAtyjAAA4AADGAAEaAAD6AABiAuClAt5ZAAEWAuBdAuAbAt9jAAByAt_hAABEAAB8AAAmAABCAuMnAuLhAuGZAAB4AuKbAuJdAAA8AABCAAAmAADKAAC4AAA0AukVAuRRAABAAujXAuYnAuVhAABkAuXlAAAkAAD8AuiZAuhbAugjAudlAADMAufhAAA4AAD6AADGAABaAAEgAAA0AuwlAuvdAuoZAACUAuubAurjAAByAuthAABEAADCAABaAAAOAAAYAwBRAwAXAvZfAvKVAu_nAu4ZAABOAu6hAAD0Au8dAAAUAu-lAAAaAACSAvJhAvClAAAaAvEdAAAUAvIbAvHjAADyAADGAABiAABqAvUnAvNhAAD0AvPZAABOAvTbAvSjAAB2AACMAABWAvYlAvXhAAC0AABqAAC4AvtnAvmVAvlZAvedAAAgAvkbAvhjAADeAvjhAAD0AACMAABaAABQAvslAvrZAvqdAABoAAAOAABQAAAYAv_bAv2VAv1jAv0ZAvzhAAA4AABqAABQAADGAv-lAv9ZAv8dAv7hAACSAABqAAAOAABQAAAYAABaAAA0AAAMAyElAxRdAxQVAwlRAwQXAwJfAAAUAwLnAAAgAwNZAABCAwPhAADKAAB4AwSZAABCAwkNAwdHAwWnAACCAwYfAAASAwcbAwbhAADKAAB4AACKAwjbAwgjAAByAwihAADKAACMAABWAAA0Aw3XAwofAAAUAwqnAAAgAwyZAwthAACSAwxbAwwjAAByAAB8AAD4Aw2bAw1jAAByAAC8AAAmAxPNAxEZAw7hAACSAxDjAw-bAAByAxCfAxBHAABQAAAMAACKAAB8AxObAxHjAAByAxNHAxMnAxLhAABqAAB8AABeAAAMAAAmAAA0AAAyAyDVAxqRAxfXAxWnAAAkAxYfAAAaAxeNAxbHAABMAxdhAADKAAA8AAACAxpnAxofAxjZAABGAxnHAxmNAACYAAA0AACUAABIAACgAx4XAxtnAAAkAx3HAx2NAx1ZAx0bAxzjAADUAAA6AABSAADQAAAcAAAMAyCnAyBHAyAfAx_ZAx-NAABQAAA0AADQAABIAAAMAACgAAAyAzEfAzDVAyedAyJXAAAUAydNAyWRAyNHAAASAyVjAySbAyRnAABwAAEeAyUZAABCAABWAABKAycHAybnAyahAABqAADSAAEeAAAMAAA0AyynAyphAyobAyjZAAB4AynRAymjAAB2AABKAADQAABSAyxRAywZAyvjAyubAAB2AABSAABKAACSAADSAzCjAzBNAy8RAy7XAy4HAABMAy6ZAABOAACUAACgAzAZAy_HAABQAAAMAADQAAAcAAA6AAAyAzeNAzdXAzSRAzJHAABMAzRZAzQbAzPjAzOhAAA4AABEAABKAADwAAEWAzcHAzbbAzaZAzZhAzYjAAA4AABKAADSAAEiAADwAAAMAACeAAAW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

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

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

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

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4223
