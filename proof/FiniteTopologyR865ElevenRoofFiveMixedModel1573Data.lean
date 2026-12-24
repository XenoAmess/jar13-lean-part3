module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1573

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [66], [132], [257], [136], [258], [513], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786480, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨387, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨429, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787240, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨25221, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533125, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532893, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1157, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨533784, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨6464, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨27712, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20486, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12342, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10584, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨26950, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98496, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1195, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨10816, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨667, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨104832, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196992, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109184, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨20520, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨379520, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨281152, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨209536, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨12312, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨479872, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25880, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨169984, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨295256, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨19520, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202944, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨564480, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301080, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨577856, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1286, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨610307, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1566, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨283392, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨164035, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨164934, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨10459, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨11358, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21296, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557680, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨564016, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29827, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6339, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨12931, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨13830, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨7238, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565592, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨819560, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557416, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295488, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨565824, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨13491, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨917544, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655400, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26984, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨18792, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656176, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19056, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197800, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674112, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨226432, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22040, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197272, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨164440, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨917510, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨825350, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104451, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13864, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨164968, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨6744, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨7272, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨25350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164160, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨328451, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨598787, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨189528, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563206, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590643, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨822, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨11376, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨598656, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨590248, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589867, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203845, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197893, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨13616, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98627, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨563240, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨99397, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨664195, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨393240, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨656029, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563869, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21149, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610968, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨105112, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨590512, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨338112, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨663576, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨345216, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590976, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨536582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535616, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨701504, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨662592, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558144, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109357, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨21635, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124933, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787611, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786462, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793688, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108597, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨26821, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311531, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311493, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295131, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨25259, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨10485, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨307395, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295157, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨307437, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨12973, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨6381, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨328320, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨536965, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340352, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨116741, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307520, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨198173, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨196653, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨602496, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29061, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327733, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨340013, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨111213, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨104493, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨111171, ⟨[(1,6), (2,6), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨176704, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨98933, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨10614, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨328088, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨327707, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301699, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203381, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨164077, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨301741, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨334445, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨787077, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123461, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨225285, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182312, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279173, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18629, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182941, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215645, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119389, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409989, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨338243, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨344107, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨117424, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215272, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197429, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨182278, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164470, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨6774, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278558, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19038, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279336, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182963, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183088, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279211, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18667, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280920, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301110, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨311622, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311656, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124971, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108571, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨123499, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98907, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨312384, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨308328, ⟨[(2,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨296048, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨345347, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341253, ⟨[(1,6), (4,6), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨301824, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨334403, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨409640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399936, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403776, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨302632, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨21171, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119411, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410755, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98669, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨105269, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨99435, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106013, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨105640, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨105733, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨394544, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨404584, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨126080, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨174104, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨174723, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨188998, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189032, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184944, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨191744, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394792, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨175656, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨175408, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨177264, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [136]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BOMTAedbALUnAAFVAAAcADBRABeLAAJHAAASAALJAAAGAANZAAB0ABblAAQjAACkAA0XAATfAABcAAjPAAWhAADkAAcFAAZBAAAaAAbDAADQAAC8AAeNAAA4AAiDAAhBAAAMAAD2AAB6AAlNAAA4AAtDAAoFAADQAAsBAArhAADUAAA0AAAgAAzBAAyFAAxhAABsAAA0AAB6AAB2ABKFAA_BAA4PAAAaAA6hAABsAA-NAA9fAACWAABUAABaABBDAADQABJfABENAACWABIPABHhAADkAAC8AACIAABUABONABNfAACWAABUABaDABVhABSBAADUABUPAADkAAAgABZBABYPAAAMAABaAADqAACOABdjAACmAAD6ABgZAAB0ABijAACmACGfABlXAABeABnNAACYACFHAB4FABxPABsBAAAaABuDAADQABwhAADkAAC8ABzDAADQAB3BAB2hAABsAABaAACIACEDAB_BAB8hAADWAB-PAAAMAABaACDPACChAADkAADqAAAgAACOAADKACqHACZFACKDAADQACQPACNBAAAaACPhAADkAAC8ACUNACTXAAA4AABUACYBACXhAABsAAA0AAB2ACdNACcXAAA4AABUACpDACkhAChBAADWACjPAADkAAAgACoBACnPAAAMAAA0AAD2AAB6ADAdAC7FAC0PACvBAAAYACxDAADMACzhAADkAAC8AC2DAADMAC6NAC5XAAA4AABUAADGAC_NAC-XAAA4AABUAADGAABCAHRjAEWZADNHADGJAABMADILAACeADKlAAD0ADMdAAB4AAAEAD3DADQFAADaADkPADThAABKADbfADWXAABUADYNAACYADadAAB4AABYADdBAACKADjNADglAAD0ADidAAB4AAFYAAD2ADsfADnXAABUADpNAACYADrdAAB4AABYADulAAD0ADwdAAB4AD2NAD1BAD0hAAC8AAEMAAAgAAG-AD5lAAD0AD7dAAB4AERNAEIhAD_PAABKAEHLAECfAACYAEGFAEFBAABsAAAMAABoAAAkAEQBAELfAACYAEPFAEOPAAAaAAEMAABoAAHEAEVfAEUXAABUAABYAAG-AHQdAF1LAEaJAAACAFGXAEdfAABeAEzFAEoBAEhPAAAYAEjHAACeAElhAABsAEnNAAA4AAA0AEqDAADaAEsHAACeAEuNAAA4AEyPAExhAADkAADwAAAMAE1HAACeAE3NAAA4AE_PAE6hAADkAE-BAE9DAAD4AABoAAD2AFFBAFEhAFDDAAC8AABoAAA0AAAgAFgFAFTBAFKPAAAYAFMHAACeAFOhAABsAFSfAFRNAACYAAAmAAA8AFVDAADaAFXHAACeAFfNAFafAACYAFehAFdPAADkAAAMAADCAAAmAFiHAACeAF0NAFlfAACYAFthAFoPAADkAFsBAFrDAAC8AABoAAAgAFzBAFyPAFxDAAD4AABoAAA8AAHkAAAmAGjFAGKBAF5PAAAYAF_fAF8XAABeAF-NAACYAAAmAGBhAABsAGJHAGEDAADaAGINAGHXAAA4AAA8AAA0AAAkAGMDAADaAGYXAGPfAABeAGRNAAA4AGXHAGWPAGVhAADkAADwAAAMAAAkAGiHAGhNAGcfAACYAGgPAGfhAADkAADCAAAMAAAmAAAkAG7XAGmfAABeAG6HAGpNAAA4AGxPAGshAADkAGwBAGvDAAD4AABoAAD2AG5BAG0JAAEKAG4DAG3hAAC8AAA0AABoAAAgAAAkAHPHAHONAG_fAACYAHHhAHCPAADkAHGDAHFBAAC8AAAgAABoAHNBAHMDAHLPAAD4AAA8AABoAAHkAAAmAAAkAADOAIpfAHUXAABeAHWNAACYAIodAH9LAHaJAAACAH8ZAHrFAHiBAHfPAAAYAHhhAABsAAA-AHkDAAAqAHmHAABCAHqhAHpPAADkAAAMAAC8AHtHAABCAH1hAHwPAADkAH0BAHzDAABqAABoAAAgAH7BAH6PAH5DAACKAABoAAA-AADsAAAmAITFAIIPAIBBAAAYAIHZAIEDAAAqAIGhAADkAAC8AAAmAISZAILDAAAqAIRHAIQBAIPhAABsAAA-AAAMAAAkAAAmAInHAImZAIdhAIYPAADkAIcBAIbDAABqAABoAAAgAIlBAIgJAABMAIkDAIjPAACKAAA-AABoAADsAAAmAAAkAABYALTNAJwPAJPFAIuBAAAaAI6LAIxJAAAGAI3ZAI0DAAEWAI2hAADkAAC8AI5XAAA4AABUAJElAI9hAADkAJBZAJADAAEWAAC8AJDXAAA4AABUAJOdAJNHAJMJAJJZAABMAJLXAAA4AABUAAHmAAAkAAFyAJRhAADkAJpdAJgLAJVJAAACAJfBAJeDAJZHAAE4AJbXAAA4AJdZAACKAABUAABoAADsAJoBAJnDAJkXAAA4AJmZAACKAABUAABoAADsAJvDAJuBAJtZAACKAADOAADsAABoAKiLAKJdAJ0JAAACAKIhAJ_BAJ8ZAJ5DAABqAJ7FAABsAABoAJ-XAAA4AABUAKHDAKEZAKDFAAAqAAAgAKGXAAA4AABUAAAMAAA-AKhZAKWFAKNDAAEWAKVlAKQJAAAGAKUBAKThAABsAAA-AAAMAAFyAKglAKfBAKaJAAAGAKeDAKdhAAEUAAA-AABoAAAgAAFyAADOALSHAK_dAKyFAKrDAKoZAAAqAKqXAAA4AABUAKtXAAA4AKxhAKwBAABsAAAMAAA-AK-BAK1XAAA4AK9ZAK4JAABMAK8DAK7hAABqAAA-AABoAABUAAAgALRlALQZALJDALEFAAEWALIBALHhAAEUAAA-AAAgALPBALOFALNhAABsAAA-AABoAAAMAADOAAFyAAAkAADSAWodAP3lALYVAABEAM2RALbZAAByAL1NALeXAAA4ALgfAACWALmHALjLAAAQALljAACkAABUAL0LALxFALuBALrPAAAYALthAAFYAAEOALwjAACkAABUALzjAACkAABUAADyAL3jAACkAMdLAMOFAL7HAAAQAMDPAL-BAAAYAMCXAMBfAABcAAEeAAEcAMNhAMGBAAFYAMIDAADMAMMXAMLfAABcAAB2AACIAAEOAMcDAMXhAMSHAAAQAMUPAAFIAMWBAADUAAAgAMbBAMaPAAAMAAEOAABsAADaAM1HAMwFAMnPAMiBAAAYAMkDAADMAMmhAAFIAAC8AMvhAMqDAADMAMuXAMtfAABcAAEeAAEcAAEOAM0XAMzfAABcAAEeAAEcAACeAOgNAM5XAAA4AN5FANcPAM9BAAAYANDjANAZAAD0ANCfAACWAABiANPLANGJAAACANIfAACWANOZANLDAAAqANNhAAFIAAC8AABUANbHANYZANTJAABMANVhAAFIANXDAAAqAAC8ANafAACWAABUAAAkANsHANpZANgJAABMANijAAD0ANohANlBAAFYANnDAAAqAAAMAAA-ANrfAACWAABiAN4LAN3hANwBAAFYAN2DANzZAAAqAN1fAACWAABiAAAMAAEOAAAkAOFhAOEDAOBZAN-BAAEUAOAPAAFIAAAgAODfAACWAABiAABoAOLjAOIZAAD0AOKfAACWAABiAOfBAOePAOdDAOWHAORLAAE4AOTZAACKAOVfAACWAABUAOcLAOZZAACKAObfAACWAABUAAAkAABoAAA-AABsAP2fAPHPAOkXAABcAPGZAO9FAOoBAAAYAOyHAOrJAABMAOtjAAD0AOvDAAAqAOxhAAFIAAC8AO0jAAD0AO8LAO3JAAACAO5DAAAqAO7hAAFIAAC8AAAkAO_jAAD0APFDAPCBAACKAPEhAAFIAABsAABoAAAmAPdHAPaZAPLJAABMAPNjAAD0APZhAPUFAPRBAAFYAPTDAAAqAAAMAPYDAPXBAAEUAAAgAABoAAA-APcXAABcAAAmAP1LAPqFAPphAPiBAAFYAPoDAPlZAAAqAPnXAABcAAAmAAAMAAEOAP0BAPtXAABcAPzZAPyDAPxhAAEUAAEOAABoAAAmAAAgAAAkAAEeAUFLAP6JAAACARaHAP9VAAEQAQtFAQARAAAQAQCZAABCAQYXAQFNAAA4AQXfAQOhAQJBAAEkAQLDAAAKAQNPAABAAAAMAQWPAQRDAAAKAQTBAAAYAQVjAAGCAAC8AAEOAAEeAQsfAQrNAQkPAQdBAAAYAQfDAAAKAQhhAAA0AQjjAAHyAAC8AQqhAQnBAAF-AQpDAAAKAAAMAAEOAAAmAABiAQvRAAAQARZDAREBAQzPAAE4ARDhAQ8fAQ3NAAG6AQ5XAAG2AQ7ZAABCAAAmARCNAQ_XAAA4ARBZAABCAABiAAEeAAEOARYhARPNAROPARJXAAA4ARLZAABCARNfAAA0AABiAAAgARRZAABCARXXARWfARVPAABAAAAgAAEeAAAmAABsAABoARcVAAEQATGFASbNAR2PARhBAAAYAR1jARsZARlfAAFmARnRAAB0ARphAABKARrDAAAqAAFuARyfARvDAAHwARxhAAA0AAFuAR0XAAA4AABkAAD6ASERAR5DAADMASDBAR8XAAA4AR-ZAAB0ASCfASBhAAF-AAEOAABkAAEmASahASPBASIfAAF-ASKXAAA4ASOZASNjAAGAAAD6AABiASZDASYjASTfAAHwASVXAAA4ASXZAAAqAABiAAD6AAAMAAEOATFfASwZASfDAAAqASpBASiPAAAYASohASlXAAEkASnjAAGAAAD6AAEOASvPASuhAStjAABKAAD6AAFuAAEmATEXAS7hAS0BAAEkAS2PAABAAS6DAS5jAAGaAAD6AAEmATDPAS-BAAAYATCDATBjAAGaAAD6AAFuAAEOAAEqAAEeAUEDAThNATaPATZjATQZATNhAABKATPBAACKAABsATWfATTBAAB2ATVhAAA0AABsATYXAAA4AABkAAD6ATghATfBATejAAC8AAD6AAAgAAEOAUDfAT0PATrZATmBAACKATqhATpjAABKAAD6AABsATzXATuhAABAATyBATxjAAHuAAD6AABsAAEqAUChAT7ZAT6BAT5jAAC8AAD6AAAgAUBXAUABAT_jAAC8AAD6AAAgAAEqAAEOAAEeAAEoAVpHAVoJAUJVAAEQAU5FAUMZAABMAUiXAUPNAAA4AUhfAUSDAAAAAUahAUVBAAEkAUXPAABAAUZRAAAWAAAMAUgPAUdBAAAYAUfjAAHsAAC8AAEOAAEeAUkRAAAWAU4fAU3NAUwPAUpBAAAYAUrjAAC4AUtDAAAAAUvhAAA0AAC8AUyDAAAAAU2hAU1BAAF-AAAMAAEOAAAmAABiAU7ZAABMAVPXAU-NAAA4AVOfAVBjAAHsAVNDAVIBAVFPAAA6AVHhAAG4AAEOAVMhAVLPAABAAAAgAABsAAC-AAEeAVhDAVSRAAAWAVgfAVfNAVahAVXBAAG8AVZPAAA0AAAgAVeBAVdPAAA6AAEOAABsAAAmAABiAVnfAVmjAVlNAAC4AACOAAC-AADAAAAIAWnjAVsVAAEQAWmRAVvZAAB0AWHDAV2NAVzfAADSAV1XAAA4AADyAWGfAWFXAV6FAADMAWAPAV9BAAAMAV_hAAA-AABsAWEBAWDhAAC8AAEOAAAgAADKAAEeAWlFAWWNAWPPAWMBAAAYAWOhAAA-AADoAWVBAWSfAADSAWUXAAA4AADyAAA2AWkfAWfBAWeXAWbhAAEkAWdPAAAYAAEOAADKAWjPAWihAAA-AADoAAA2AAEeAAAKAAAkAACcAbeZAW9lAW0XAWtNAAA4AWvfAABcAWxRAAB0AWzjAAD0AADSAW2jAAD0AW4RAAB0AW8NAW7fAACWAABgAACwAYbHAXAJAABMAYaLAXDVAADEAXtNAXaPAXLjAXIfAAFmAXKXAAA4AABgAXRFAXOBAAFEAXQRAAB0AAFyAXZDAXUBAACKAXYhAXXRAAB0AAFyAABsAAC6AXshAXdRAAB0AXrjAXmBAXhfAAFmAXjDAAC8AXlFAAFUAABoAXqDAXpFAAAKAAAgAAAMAAFyAAEMAYZfAYEFAX5PAXyBAAFEAX0RAAB0AX4jAX3XAABUAABYAAFyAYDhAYCXAX9BAAFiAX_DAAAKAYBRAAB0AAAMAABYAAEMAYUjAYLhAYIPAABKAYKXAABUAABYAYTBAYSPAYPDAACKAYRRAAB0AABoAAEMAABsAYYDAYXRAAB0AAFyAAC6AAEeAAAEAa3LAZWFAY5VAYgJAAAuAYiRAAB0AYyNAYlDAACMAYxjAYsPAYphAABKAYrBAAAgAAFuAYuXAAA4AYwfAAFmAABgAAD6AY4fAY3jAY2XAABUAAGuAAD6AABWAZNNAY8XAAA4AZEPAZBjAZAfAAFmAABgAZDRAAB0AAFyAZMhAZHRAAB0AZLjAZKfAAFmAABgAAFyAAEMAZVfAZQRAAB0AZUjAZTXAABUAABYAAFyAAEeAaeDAZ7BAZaPAACKAZoNAZdRAAB0AZjhAZgfAAFkAZiXAAA4AABgAZnVAZmJAAAuAAFsAAEMAZ0VAZrRAAB0AZtJAAAuAZzjAZyfAZxXAABUAAGuAABWAAD6AZ6fAZ5hAZ4XAADCAABYAAEMAAEeAadhAaKNAZ_XAAA4AaDjAaCfAAFmAABgAaFRAAB0AaJPAaIfAAA0AABgAAGOAaMRAAB0AaYfAaTXAaQjAABUAaSPAABAAAGOAaXjAaWPAABKAAGGAACwAacVAabJAAAuAABWAAEeAABsAa2jAa1JAaiVAAAuAamNAalRAAB0AABoAa0fAathAaqPAABKAasRAAB0AABoAazBAayPAaxRAAB0AABoAAEMAABsAAEeAAEoAAC6AbdjAbWNAa_hAa8fAAFmAa-XAAA4AABgAbNBAbCRAAB0AbMPAbFDAACKAbLFAbKJAbJVAAAgAAAkAAAEAAAKAADmAbVDAbUFAbRVAACMAbTRAAB0AAAkAABsAADoAbYRAAB0AbcfAbbXAABUAACoAACSAACcAecjAeBfAcSNAbjlAACWAb7JAbmHAAC4Ab6LAbpVAAAuAbthAbsRAADSAADOAb5PAb0BAbxDAAB2AbzFAAE6AAAqAb4FAb3DAAGcAABqAABsAAEMAABCAcRLAcQHAb_VAADGAcDhAcCRAADSAADOAcPPAcKBAcHDAAB2AcJFAAF2AAAqAcOFAcNDAAAKAABqAABsAAEMAABuAAAEAdUHAcpVAccJAcXLAAAuAcZRAAAWAcbXAAHsAAAmAciLAcfRAAAkAchXAAH6AAAmAcolAclRAACkAcnXAABcAAAmAAAEAdTRAdAPActhAAA-AcvJAAAWAcxlAACkAc5BAc4LAc1DAAAMAc3FAAAOAAAqAAAEAc_FAc-LAc9DAAAKAABqAAAEAABsAdClAACkAdShAdFJAAAWAdRLAdMBAdJFAAFUAdLDAAC8AAAqAdQDAdPFAAAKAAAgAAEiAAAEAAEMAADOAeALAdblAdYRAACkAdaXAABcAAAmAd_JAdeVAAAuAduhAdtRAdiPAAA-AdoBAdlFAAGYAdnDAAC8AAAqAdsDAdrFAADgAAAgAAEiAADOAd-PAd3BAd2RAdzDAAAMAd1FAAE6AAAqAADOAd9FAd8RAd7DAADgAABqAADOAABsAAEMAABuAABCAebXAeENAAA4AeaRAeHlAACkAeZVAeUJAePFAeMHAAAWAeOLAAAuAABCAeRHAAAWAeTLAAAuAABCAeYLAeXHAAAkAABuAAAEAAEeAABmAABgAAB4AqXlAjodAgtJAeiLAAAEAfyHAelZAABuAenjAAD6AetNAeqfAACWAesXAABIAABUAevVAABEAfLnAfEFAe7hAe0BAABsAe2DAAEoAe4PAAFIAe6RAAAWAAAMAe9DAAEoAfBPAfABAAF8AAC8AfDRAAAWAAA-AfGRAAAWAfKfAfJXAABgAAAmAADSAfxfAfehAfdXAfQPAABGAfYFAfTBAAFOAfVDAAGgAfXRAAAWAAAMAfcDAfbBAAFuAAAgAADaAAEYAfoFAfnPAfmXAfjBAAGEAflDAAGgAAC8AAEYAAEOAfwXAfvDAfuPAftBAAA6AABsAAEOAADaAAEYAAEaAf0VAABEAgonAgVFAf8jAf5DAAC6Af7RAACkAAAkAgCBAf_hAABsAgBPAAF8AACuAgMfAgFXAABgAgHNAACWAgLZAgKRAAByAAAkAADKAgUNAgTRAgQZAAByAgSXAABIAABUAAAkAADGAgnRAgYjAACkAggNAgbfAACWAgdZAAByAgfXAABIAABUAgmfAgjXAABgAglZAAByAADKAADGAAAkAgsRAgrjAACkAACeAAAkAgvVAABEAiRnAhGjAgzRAACkAg9FAg2DAAC6Ag4ZAAB4Ag8LAg7HAACcAABMAADuAhDLAhAHAACcAhCZAAB4AABMAhFZAAB4AADuAhmRAhJZAAByAhlHAhMLAAAUAhgNAhPfAACWAhdBAhYFAhTPAAF8AhVhAABsAhXXAABIAABUAhcDAhbXAABIAABUAAAsAhfXAABIAABUAhkXAhjfAABgAAH-AADiAABMAhsXAhpfAABgAhrNAABIAADSAiKNAhvfAACWAiJZAh8BAh3FAh0hAABsAh2PAAF8AAA-Ah7HAh6LAABCAAH8AAHsAiIHAiDFAiADAAAqAiCLAABCAAH8AiHhAiGPAAFIAAAgAADsAAHsAABUAiQLAiPZAiOHAABCAAAwAAAmAADiAjjHAjiLAiVRAAGkAi7FAimNAifPAiaBAAGEAicXAABIAiefAACWAABeAilhAiiBAAFYAikDAAAKAAAMAAEOAi6fAi5XAiqjAAGCAiyhAitBAAFOAivPAABGAixDAAAKAAAMAi4PAi1BAAGEAi3DAAAKAAC8AAA-AAEYAAEeAjNNAjEPAjDDAjABAAGqAjChAAFIAABsAABoAjGZAABCAjMhAjLDAjKBAAGSAAAgAABoAAEOAjPZAABCAjhXAjSjAAHMAjgDAjbhAjafAjXPAABGAjZBAAGSAAAgAADSAjfPAjeBAAGqAABsAAA-AABoAAAmAAAGAjnRAjmjAACkAAEKAAAiAl-nAk_LAkqHAjtjAACcAjvRAAAUAjxVAABQAkNFAkGPAj1JAAAIAkBXAj4BAAF8Aj8fAj7ZAADyAADOAj-DAAAKAkAhAAFIAAC8AkFNAkEfAACWAAH2AAAoAkMhAkJBAABsAkLDAAAKAAAMAAA-AklXAkkZAkRfAADyAkZhAkYDAkVBAADoAkXPAAFIAAAgAABoAkjNAkiBAkdJAAAIAkhDAkgPAACIAAA-AABoAADsAADSAADOAkpNAkofAACWAAH2AAAoAksJAAAIAkuVAABQAk-RAkxjAACkAk5XAk4ZAk1fAAHIAk3NAAAmAADYAABMAk9NAk8fAACWAAHsAAAoAABSAlBVAABQAlpHAloJAlFRAAAWAlVFAlIjAAD6AlQXAlPZAlMfAABkAlONAADIAADSAADOAlUNAlTfAACWAAH2AAAoAlfNAleZAlZfAACWAlbXAADIAldjAAD6AAH2AADOAlnXAlmZAljfAABkAlljAAD6AADSAADOAAAoAAACAl9RAl0NAlzZAlujAACkAlwfAACWAlyXAAAmAAGCAABCAl8XAl3jAACkAl7ZAl6fAAHIAADGAABCAAAoAAAkAoOHAmXJAmCjAAD6AmOfAmNZAmGXAABkAmINAACWAmMVAmLRAAAWAACwAAAoAAB4AmWXAmVZAmSNAADIAmURAAAWAADSAAB4AABeAoNLAmsVAmbjAAH4AmrZAmkXAmffAAHSAmhNAADKAmjRAAAkAADSAmqfAmnRAAAkAmpNAACWAACwAABeAAB4AoIXAn7ZAnYNAmxfAACWAnFhAm0jAAHOAm8DAm3BAAHKAm5FAAAKAm7PAAFIAAAgAnEFAm_BAAF6AnBPAAFIAnDRAAAmAAAMAADaAnHRAAAmAnRFAnQPAnLBAAFGAnNDAAAKAnPjAAHOAAC8AAEOAnXBAnWDAnVPAACIAAEOAABoAABsAn6fAnbRAAHIAntFAnkhAnfBAAFiAnhDAAAKAnjPAAFIAAAMAnsPAnnBAAF4AnpDAAAKAnrjAABUAAC8AAEOAn5DAn0hAnxBAADCAnzPAAFIAAAgAn4BAn3PAAFwAAEOAABsAABoAAEeAoBFAoARAn_jAACkAAB4AADOAoHDAoGRAoFjAACkAAB4AADOAAAqAoMNAoLfAACWAABeAAAoAAACAp-LAojVAoSJAAAuAoijAoVRAACkAohZAocXAoZNAAHOAobfAABUAACQAogfAofNAACWAAAwAABeAABMAAEKAp5XAp0ZAorRAoofAAHIAoqNAAAmAAEeApzJApSNApBFAowfAACWAo4hAozBAAFcAo1PAAFIAo3DAAGeAAAMApAPAo7BAAE6Ao9DAAGeAo_jAAHOAAC8AAEOApJhApIDApFBAAHKApHPAAFIAAAgAABoApLjAAHOApRBApQDApPPAACIAAA-AABoAABsApyfAplFApePApXBAAE6ApZDAAGwApbhAAFIApdjAABUAAC8ApkhAphBAAFcApjDAAGwAAAMAAEOApxDApshAppBAADCAprPAAFIAAAgApwBApvPAAFwAAEOAABsAABoAAEeAAAiAp4RAp3jAACkAAB4AADOAp9NAp8fAACWAABeAAAoAqWZAqLXAqKjAqDRAACkAqJJAqGNAAHOAqIfAABUAACUAAACAACeAqPNAqOfAACWAABeAqVRAqUVAqTjAACkAACeAAAoAACgAABCA_5JA4wZAwXdAs8XArVLAqeHAABCAqgNAACsAqiRAACAArIfAq3DAqmFAAAqAquBAqpPAAHUAqrhAADCAqtjAABUAAA-AqwnAABgAq2hAqzPAAGUAq1VAAAuAAAgAABsAq5jAABUAq7nAABgArHFArCPAq_BAAE6ArBhAAGUAAC8ArGhArFBAAFOAAAMAAA-AAC-ArKVAAAuArQDArPnArOjAAB4AADSAAEeArUjArTnAAB4AAEeAADSAsLHArYNAADIAsCfArbnAABgArxFAreVAAC0AroPArhBAAEAArjhAAEEArlDAAAqArnjAABUAAC8ArqDAAAqArwhArtBAAFOArvRAAAWAAAMAAEOArzjAABUAsBDAr6PAr3BAAA6Ar5hAAEEAABsAr8VAAC0AsAhAr_BAADCAAAgAAEOAAC-AsEVAAC0AsKnAsHjAAB4AsJRAAAWAADSAAEeAslnAsOfAABgAseVAsRNAABYAsZFAsUDAAAqAsWRAADOAsYjAAB4AADSAsbRAADOAsdjAAB4AADSAsgjAAB4AskNAsjRAAAmAAAkAADGAs7jAs0RAspNAAAmAsvDAssfAABUAsuVAADOAAEeAsxVAADOAszfAABUAAEeAs2fAABUAs6NAs5VAABYAAAkAACSAACcAtyLAs_HAABCAtBRAACAAtxfAtqNAtFnAACCAtXDAtOBAtJPAAHUAtLhAAHWAtNjAAH0AAA-AtQFAAAqAtWhAtTPAAA0AtVVAAAuAAAgAABsAtnFAtgBAtbPAAE6AtdhAAFoAtfVAAAuAAEOAtmPAtjhAAA0AtljAAH0AAC8AAAMAtpjAAH0AAC-AtsVAAAuAtwnAtvjAAB4AAHQAAEYAABcAu8HAt1VAAC0AuXnAt4jAAB4At6RAAAWAuIhAuBBAt-DAABqAuAFAABsAABoAuDPAAECAuHDAuGFAAAqAAAgAAAMAuWNAuRBAuQPAuNDAAA6AuPFAAEAAABoAAA-AuVDAuUFAAAqAADsAAC8AAHQAu7fAu6NAubjAAC4AutFAumhAufBAAGMAuhDAAAqAujPAAA0AulRAAAWAAAMAusPAupBAAEAAurDAAAqAAC8AAEOAu5DAu0BAuxPAAA6AuzhAAG8AAEOAu4hAu3PAAA0AAAgAABsAAC-AAEYAABcAvonAvfVAvQFAvBDAAAqAvDRAADOAvJhAvGBAABsAvIPAAEOAAAMAvNNAvMfAAEeAABcAvPjAAB4AAHQAvSRAADOAvUjAAB4AveNAvZPAvYfAAEeAABcAvdBAvcfAAEeAABcAAAOAAHQAvhjAAB4AvnNAvmRAvlfAABmAABcAAAkAAHoAwWjAwVfAvwRAvtVAADOAvvNAADSAAEYAwCDAwBNAv6PAv1BAAB2Av3FAAAqAv5hAAA0AABsAv8FAAAqAwABAv_hAAC8AADmAAAOAACiAwUVAwNBAwMFAwLNAwIPAAAgAwKhAAD2AADmAACiAAAKAwThAwSPAwRNAAA0AACiAAAMAADoAAAkAABcAACcA0bXAxqHAwbNAADIAxBfAweRAAAWAwgjAABUAwwDAwvVAwkFAABwAwqhAwnPAAEEAwpBAADCAAGOAwuBAwtPAAA6AAA-AAFYAAFyAxAFAw5PAw0hAAEEAw4BAw3VAAAgAAFyAAC8Aw_VAw-BAw9hAAHgAAA-AAAMAAFyAAC6AxpVAxERAAAWAxYFAxPPAxIBAAAgAxKDAABwAxOhAxNjAAC2AADSAADwAxRDAABwAxXBAxWhAxVjAAFSAADSAAA0AAAMAxojAxhhAxcPAAC2AxgBAxfDAAC8AAGyAAE0AxnBAxmDAxlPAAA6AAA0AAGyAAFYAADSAAG-Ay-LAxtVAAAuAyZRAyWfAyBhAxyjAABUAx6DAx1BAADCAx3FAADgAx5PAAA8AAAgAyAFAx9BAAHcAx_PAAA8AAHYAAC6AyDnAACEAyNFAyMPAyHDAADgAyJjAABUAyLBAAE6AAC8AAEMAyPjAABUAyVDAyUBAyTPAAAMAAEMAABsAAC6AyYNAAAmAAG-Ay9jAycfAABUAy8NAythAymFAyhBAAF0AyjDAAGeAylPAABaAAAMAyoPAABaAysBAyrDAAC8AABoAAAgAy1FAywDAAGeAy0PAyzBAAE6AAHEAAEMAy7BAy6PAy5DAACIAABoAAEMAAFYAAG-AAFyA0ajAzBfAABUAz5NAzYhAzFPAABaAzRFAzOVAzJBAADqAzLDAACOAzNRAAAmAAAMAzQRAAAmAAAkAzTRAAAmAzXBAzWDAAC8AAAKAAAOAzqDAzlVAzcFAACOAzkBAzfPAACIAzhRAAAmAzjnAAEcAADmAAFYAzpPAzoRAAAmAAAkAAEMAz4BAz1VAz0FAzvPAAAgAzxRAAAmAzznAAEcAADmAAAKAz3RAAAmAAAkAAGSA0ZRA0YVA0LhA0EFAz_BAADsA0BDAABoA0DPAAA-AAEyA0GPAAA-A0KBA0JDAAC8AAAKAAE0A0TBA0SPA0PDAAAMA0RFAAAgAAAKAAA0A0XDA0WFAABoAAFYAAGSAAG-AAG0AAHMA3TNA3SfA2DjA0gHAAC4A1OLA05hA0knAACCA0uBA0nFAAFoA0pDAAC8A0rRAADSA0tVAAAuAABoA0wRAADSA0yPAAA0A04DA01FAAGcA03VAAAuAAAgAAAMA07VAAAuA1FFA0-DAAGcA1EPA1BRAADSA1DBAAE6AAHEAAEMA1NBA1MPA1JRAADSA1LDAAB2AABoAAEMAAFYA1ihA1RRAADSA1hVA1aFA1VBAAD2A1XDAAB6A1ZPAAA0AAAMA1cPAAA0A1gBA1fDAAC8AAAKAAAOAAAkA10DA1vVA1mFAAB6A1uBA1pPAAB2A1rRAADSA1tnAAEeAADmAAFYA1zPA1yRAADSAAAkAAEMA2CBA1_VA1-FA15PAAAgA17RAADSA19nAAEeAADmAAAKA2BRAADSAAAkAAGSA2nLA2GVAAAuA2mRA2ZDA2ShA2LBAADwA2NHAAAWA2PPAAA0A2RFAADgAAAgA2UFAADgA2YBA2XPAAAMAAEMAAFYA2lFA2ghA2dBAAFoA2fPAAA0AAHYA2kPA2jBAAE6AAC8AAEMAAC6AAFyA3RHA28DA2rRAAAWA27VA20hA2vBAAG8A2xPAAA0A2zFAABwAAGOA22FAABwA26BA25PAAA6AAA-AAFYAAFyA3QFA3NVA3GhA3BBAAD2A3DPAAA0A3FRAAAWAAAMA3MBA3JPAAAgA3LRAAAWAAA-AAC8A3PRAAAWAAFyAAC6AAHMAABcA4vVA4GRA3pFA3YLAAAuA3aHAAAWA3ojA3dDAABoA3jBA3ghAADsA3iPAAAgAAEIA3nPA3mhAAA-AAGSAAEwAAHMA33PA3sLAAAuA3uHAAAWA32jA3xhAAA-A31BA30DAAAMAAAKAAFYAAHMA4FBA36LAAAuA38HAAAWA4EjA4DfA4CDA4BhAAC8AAEIAAAKAABcAAHMAAEuA4ILAAAuA4uHA4dFA4cjA4ThA4OBAAFSA4QDAABwA4SPAAC2AAAMA4VDAABwA4bfA4aBA4ZPAAAgAAEIAAGQAABcAAHQA4tfA4sjA4nBA4mDA4jPAAA6A4lhAAC8AAEIAAAyA4rPA4qhAAC2AAFYAAEuAAHQAABcAACgAAAoA_4jA8TRA6gLA41HAAAWA5nDA44FAADgA5UfA47NAADSA5DhA4-PAAA-A5ABAAC8A5CVAAAuAAAgA5FVAAAuA5NXA5IdAAGoA5MBA5LPAAAMAAEMAAFYA5TPA5SdA5RnAACqAAEYAAAoAAEIA5WnAACqA5mXA5ZVAAAuA5hhA5cBAAC8A5gNA5fPAAA-AAAgAAEeA5lBA5kPAAAMAAEOAABsAABcA5pnAACqA6HfA56hA55FA5uBAAGYA5wNAADSA5yVAAAuA54XA51PAAA-A53dAAGoAACGAAEYAAEWA6GBA59VAAAuA5_NAADSA6FXA6EFA6DPAAE6AAEOAAEWAAEYAAEUA6fXA6KVAAAuA6WhA6VFA6OBAAGYA6UNA6RPAAA-A6TdAACsAACGAAEeAAEWA6eBA6dNA6cFA6bPAAE6AAEOAAEWAAEeAAEUAABcA6iHAAAWA7aDA67fA6mNAADSA66dA65nA6qFAADaA6yBA6tPAAAMA6vXAABgA6xhAAC8AAEIA60XAABgA64PA63hAAA-AAFeAAFGAAESAABCA7ZXA7SVA6_FAABoA7JhA7CPAAA-A7IdA7FNAABYA7HBAAC8AAFCAABCA7RBA7QdA7NNAABYA7PPAAAMAAA0AABCAAFeA7YNA7XnA7WdAACwAABCAAESAAHAAABcA8SFA75BA74nA7fhAABsA7nNA7mdA7jXAACwA7lfAADSAABcAABCA7xVA7qPAAAgA7wXA7vdA7ufAABgAAA0AABCAAEIA73XA72dA71fAABgAAHAAABCAADKAAESA8RhA78PAAA-A8GNA8FdA8AfAADSA8EXA8DVAABYAAA2AABcAABCA8QXA8PVA8OdA8NfA8MnAABgAAESAAE-AABCAAA2AACIAAEUAAAKA-PNA88fA81LA8YVAAAuA8oPA8hFA8cBAAE6A8eDAAGcA8ghAAA0AAEUA8jhAAA0A8nBA8mDAAB2AABoAAHGA80hA8vFA8sBAAFoA8uDAAGcAAAMA8zBA8yDAAC8AABoAAAgAAFMA83HAAC4A87VA86nAAEeAAESAAAkA-OXA9pdA9ALAACsA9mHA9PFA9IBA9FPAAGGA9HhAAGKAAFMA9KDAAGiA9OPA9NhAAC2AAEUAAAMA9bPA9ShAAC2A9YBA9VDAAA6A9XVAABYAABoA9aVAABYAAHGA9lhA9iBA9fDAAC8A9hVAABYAABoA9kVAABYAAAgAAFMA9oVAABYAAAkA-NVA9sLAAAuA-MHA99FA92hA9xBAAFSA9zDAABwA91PAAC2AAAMA94DAABwA98BA97PAAAgAAFMAAEUA-FhA-APAAC2A-EBA-DDAAC8AAAqAAFaA-LBA-KDA-JPAAA6AAFMAAAqAAFYAABCAADOAABcA_3XA_2fA_RdA-UnAABgA-4hA-nLA-gFA-ZBAAFOA-bHAAGCA-dDAAGaA-fPAAGUAAAMA-iPAAGUA-mBA-lDAAC8AAEWAAFKA-3HA-wFA-rBAAFOA-tDAAGaA-vPAAC2AAAMA-2DA-zBAAC8A-1PAAC2AAFKAAEWAAESA_QPA_HFA_ALA-9BAAE6A-_DAAGaAAEUA_GHA_DBAAGIA_FDAAGaAAEUAAESA_PBA_ODA_LLAAGmA_NHAAA6AAESAAEWAABsAAFMA_1VA_ULAAAuA_0HA_lFA_ehA_ZBAAFSA_bDAABwA_dPAAC2AAAMA_gDAABwA_kBA_jPAAAgAAFMAAEUA_thA_oPAAC2A_sBA_rDAAC8AAAqAAFaA_zBA_yDA_xPAAA6AAFMAAAqAAFYAABCAADOAAFQAAAmAAD0BKdHBIULBFfjBC4fBBHNBAAVAADGBACRAADSBAoZBAFXAABUBAXDBAIFAAAKBAQBBALhAAC8BANPAAB2BAPdAABCAAEMBASdAABCBAWhBAVPAAA0AAAgAAFYBAZdAABCBAhhBAgFBAdBAAFUBAfPAAA0AAAMAABoBAnBBAmPBAlFAAF2AABoAAEMAAHEBA4DBAxhBAsBAAC8BAuFAAAKBAwPAAA0AAAgBA3PBA0FAAAKBA2BAAB2AAHGAAFMBBGdBBFFBBAhBA9BAAFUBA_PAAA0AAAMBBEPBBDBAAF2AAEUAAFMAABoAADOBCJXBBKZAABUBBMdAAGCBBqDBBPFAAAKBBdhBBSBAAC8BBYPBBVRAAA-BBXVAACuAADOBBcRBBbVAAAkAAAgAAFaBBpBBBkPBBhRAAAMBBjVAAA2AADOBBoRBBnVAAAkAAEMAAFMAAFYBB6hBB5FBBuBAAFUBB0PBBxRAAA-BBzVAACuAADOBB4VBB3RAAAkAAAMAACGAAAqBCIBBCHFBCCPBB_RAAAOBCBVAAAgAADOBCGRBCFVAAAkAAEMAAFMAAAqAAEUBCzVBCMRAAAkBCgPBCPhAACuBCXDBCSFAAAKBCUBAAA2BCWnAACeAABsBCfZBCadAABCBCeBBCdFAAAgAAAyAAGQAAAmBCyZBCjdAABCBCrFBCmDAAAKBCqBBCphAAFUAAEIAAAMBCxBBCwDBCvhAAC8AAEIAAAyAAEuAAAmBC3dBC2nAACeAAEYAAAoBC6nAACeBFeXBE5NBDmZBC_VAADKBDTPBDIBBDDDAACIBDFFAAFGBDHRAAAmAABoBDKhAABaBDSFBDNdAABCBDPDAAAKBDRRAAAmAAHEAABsBDVdAABCBDlhBDeBBDZDAAC8BDbFAAFUBDdRAAAmAABoBDkFBDhDAAAKBDjRAAAmAAAMAAAgAAEMBEOhBD9FBDqBAAFUBD0RBDtVAAAkBDvPAAA-BDxDAAAKBDzdAACoAACGBD2DAAAKBD8PBD5VAACuBD7dAAGWAADOAAAMBENDBEGPBEBRAAA-BEDVAACuBEFdAAGWAADOBEIBAAC8BEMRBELVAAAkAAAgAAFKAAEWBEkRBEZDBESVAAAkBEYPBEVBAAAMBEXFAAAKAABsAAEOBEbdAACoBEjBBEiFBEfPAAAOBEhVAAAkAAEMAAAqAABqBE4PBEvFBEsBBEpVAAAgBErdAAGGAADOBEuDAAAKAAEUBE3BBE2DBEzVAAA2BE1dAAGsAADOAAEWAABsAAFMBFdVBE8RAAAkBFcZBFNBBFEDBFBPAAA2BFDhAAC8AAA0BFKFBFHPAAAgBFJhAAFUAAA0BFMdAABCAAGyBFXhBFQPAACuBFWDBFTFAAAKBFVdAABCAAE0AAAMBFbFBFaDAAAKAADwAABsAAFQAAEeAABcBITZBFidAABCBHEXBGTVBF8FBFnRAAAkBFpDAAAKBFzBBFsNAADKBFyfBFvhAAFiBFxPAAAgAAA-AADSBF1NAADKBF7fBF6PBF5hAAHiAAC8AAAMAADSBGSDBF_RAAAkBGJBBGCNAADKBGIfBGFhAADCBGHPAAA2AAA-AADSBGRhBGQPBGNfAAHiBGPNAADKAADSAAGOAAFYAAC6BGtFBGsRBGhPBGYBAAAOBGefBGbhAAA8BGdDAAAKAAC8BGgNAAAmAAG-BGrhBGofBGlBAAFiBGnDAAAKAAHYBGqNAAAmAAG-AAEMAAFyBHDDBHCRBG5BBGyNAAAmBG4fBG1hAADCBG3PAAAMAAEMAAG-BHBhBG8NAAAmBHAfBG_PAAA8AAAgAAG-AAFYAAFyAAC6BHuVBHbFBHIRAAAkBHafBHZNBHShBHNBAAD2BHPPAAA0BHRDAAAKAAAMBHUDAAAKBHYBBHXPAAAgAAA-AAC8AAHQAABcBHtfBHsDBHfRAAAkBHrNBHmhBHjBAAHeBHlPAAA0AAGOBHqBBHpPAAA2AAA-AAFYAAHQAAC6AABcBISNBIRfBIQRBIBhBH6DBH1BAADwBH3PAAA0BH5FAAAKAAAgBIAFBH9BAAHaBH_PAAA0AAHYAAC6BIJFBIIPBIFBAAAOBIHDAAAKAAC8AAEMBIPBBIODBINPAAAMAAEMAAC6AAFYAAFyAABcAAAoAAD0BKcdBKbnBI8ZBIpXBIafAABgBIiNBIdVAABYBIfjAAB4BIhRAAAmAAHmBIoVBIlRAADOBInjAAB4AADSAAHCBIzVBIsRAADOBIujAAB4BIyNBIxfAAEeAABcAAHQBI7NBI2jAAB4BI6RBI5fAABmAABcAAHmAADiBJsXBJjVBJANAABYBJCfAABgBJiRBJRFBJGDAABoBJMBBJJhAABsBJLPAAAgAAA0BJQPBJPhAAEOAAEUAAE-BJZPBJUhAAEOBJYBBJXDAAAMAAAsAAFcBJhBBJgDBJfhBJejAAC8AAD0AAA0AAAsAAFAAAFQBJrRBJqjBJnfAABgBJpNAACwAAHCAAD0AADuBKafBJ1NBJwVAAEeBJ0RBJzjAADSAAD0AADuBKZRBKGDBKFjBJ6FAADaBKAPBJ9hAAA-BJ_BAAAMAAFcBKEBBKDhAAC8AAEIAAE8AAD0BKQhBKPFBKKBAABsBKOPBKNVAAEOAADiAACIAAAsBKYBBKXFBKWPBKVVAAAgAADiAAEIAAAsAAEUAAAmAABcAAAGAAACBODLBOCZBOBjBL-XBKjfAABUBLRNBKsdBKnVAABYBKpnAAB4BKrRAAAmAAAiBLADBKvRAAAmBK_VBKyFAACOBK6hBK1PAABaBK3BAAC8BK5nAAEcAAAeBK-BBK9PAACIAAFsAAFYAABSBLQFBLDRAAAmBLPVBLKhBLHBAADqBLJPAABaAAAMBLOBBLNPAAAgAAFsAAFuAABSAAAABL9RBLedBLZDBLWVAADOBLYnAAB4AAEeBLbnAAB4BLdVAADOAAEeBLuDBLtVBLiFAABoBLohBLlPAAA-BLnBAAC8AAE0BLsBBLrPAAAMAAA0AAFYAAG-BL8FBL7VBL2hBLzBAADsBL1PAAA-AAE2BL6BBL5PAAAgAAA0AAFuAAG-AAAAAABWBM0dBMBnAAB4BMzfBMORBMJDBMGVAADOBMINAADSAAEYBMLNAADSBMNVAADOAAEYBMgDBMfNBMYPBMTBAAB2BMVFAAAqBMXhAAA0AABsBMaFAAAqBMeBBMdhAAC8AAFsAAAeAAAwBMyVBMrBBMqFBMpNBMmPAAAgBMohAAD2AAFsAAAwAAEoBMxPBMwhBMvNAAA0AAAwAAFuAAAMAAAiAABcBNcNBNbfBNKDBM5RAADSBNJVBM8FAAB6BNEhBM_PAAA0BNBBAAC8BNDnAAEeAAAeBNIBBNHPAAB2AAFsAAFYAABSBNaFBNNRAADSBNZVBNUhBNRBAAD2BNTPAAA0AAAMBNYBBNXPAAAgAAFsAAFuAABSAAAAAABcBOAVBN_RBNwFBNnhBNiBAADsBNkDAABoBNmPAAA-AAB8BNpDAABoBNvfBNuBBNtPAAAgAAEIAAFuAABcBN6BBN5DBN0PAAAMBN4fBN3hAAC8AAEIAABcAAAABN-PBN9hAAA-AAFYAAEuAAAwAAAoAAD6AABMBOLnBOKdBOJZBOIjAAB4AAD6AABMAAACAAAGB98bByDlBciJBR_HBOaLBOTnAAAGBOVdAAACBOXZAABMBOZjAAD6AAB4BOcZAABMBOejAAD6BQiXBPtdBPGNBOjVAAAoBOlRAAAwBO1FBOsBBOpPAAEuBOrhAAFYAAA-BOuDAAAABO0PBOxfAABcBOzhAAEIAAC8AAAMBO_hBO-DBO5fAABcBO7BAAFuBO9PAAEIAAAgAABoBPFBBPEDBPDPAAB8AAA-AABoAADsBPIfAABcBPaDBPLFAAAABPZRBPOVAABSBPUhBPRBAAFuBPTPAAFsAAAgBPYBBPXPAAAMAAA0AAD2AADSBPsRBPdVAABSBPrFBPkhBPhBAAFYBPjPAAFsAAB2BPqPBPpBBPonAAAeAAEeAAC8AAA0AAB6AADSBQhnBPwfAABcBQWRBQFDBP0VAAAiBP8BBP3PAAAMBP5hAAFuBP7NAAAwAAA0BP-FAAEoBQANAAAwBQEPBQDhAAFsAAD2AAAgBQHNAAAwBQPPBQOFBQLBAAAeBQNhAAFsAAC8AAAqBQVBBQUFBQThAABsAAA0AAAqAAB2BQcDBQbNBQaVAAEYAADOAADSBQgVBQfNAAEYAADSAADOAAB4BR-fBRRNBQmRAABWBRGdBQ3DBQqFAAAABQsVAAG-BQyhBQvBAAFuBQxPAAA0AAAgBQ2BBQ1PAAE2AAA-AADsBQ5VAAG-BRFFBRAhBQ9BAAFYBQ_PAAA0AAAMBREPBRDBAAE0AAC8AAA-AABoBRMDBRLnBRKVAAEeAADOAAB4BRQVBRPnAAEeAAB4AADOBR3dBRkDBRVFAAAABRjRBRYVAABSBRehBRbBAAFuBRdPAAFsAAAgBRiBBRhPAAAMAABaAADqAAAmBR2RBRnVAABSBR1FBRuhBRrBAAFYBRtPAAFsAACIBR0PBRzBBRynAAAeAAEcAAC8AABaAACOAAAmBR9VBR8nBR7RAAAiAAAmAAB4AABYAABUBUJLBSCdAAACBSEnAAAGBTkZBS1XBSIfAABcBSuNBSLRAAAmBSfDBSWhBSPBAAEUBSRFAAAsBSTPAAEIBSVVAADiAAAgBSYFAAAsBSeBBSbPAACIBSdVAADiAAEOAABsBShjAAD0BStFBSoPBSlBAAE8BSnhAAEIAAC8BSshBSrBAAFcAAAMAAA-AADaBS0VBSxRAADuBSzjAAD0AADSAAEeBS_VBS4RAADuBS6jAAD0BS-fBS9NAAHCAACwAABgBTjNBTifBTDRAAFQBTVFBTOPBTHBAAFABTJDAAAsBTLhAAA0BTNjAAD0AAC8BTUhBTRBAAFcBTTDAAAsAAAMAAEOBThDBTcBBTZPAAE-BTbhAAEUAAEOBTghBTfPAAA0AAAgAABsAABoAABgAABYBT4XBTvVBToNAADiBTujBTrRAAHmBTtfAABcAABmAAB4BT3RBT2jBTzNAAHQBT1fAABcAAEeAAB4AADOBUIfBUBNBT8VAAHCBUARBT_jAADSAAB4AADOBUHVBUGjBUFRAAHmAAAmAAB4AABYAABgBW_jBUMZAAD0BW-dBVdXBU0VBURNAAAoBUTfAABcBUVRAAFyBUlhBUeFBUZBAAFYBUbDAAC6BUdPAAEMAAAMBUgPAAEMBUkBBUjDAAC8AAAKAAAOBUtDBUoFAAC6BUsBBUrPAAHYAAA0AAHaBUzBBUyPBUxFAAAgAAAKAAA0AADwBVIFBU3fAABcBU5DAAC6BVHRBU8NAAHQBVChBU_BAAFYBVBPAAA-AAA2BVGBBVFPAAGOAAA0AAHeAAAkBVcRBVLfAABcBVNNAAHQBVVhBVUDBVRBAAC8BVTPAAA-AAAgAAAKBVbBBVaPBVZDAAAMAAAKAAA0AAD2AAAkBWPVBV2FBVhDAAC6BVjRAAFyBVtBBVmhAAFYBVsNBVpfAAG-BVrPAAAgAAA8AAAmBV1NBVwfAAG-BV0hBVzPAAEMAAAMAADCAAAmBV4RAAFyBWEPBV7hAAEMBV_fBV-NAAG-AAAmBWDBBWCDAAHYAAAKAAFiBWOBBWJfBWINAAG-AAAmBWNhBWMDAAC8AAAKAAA8AAAOBWnFBWSDAAC6BWmRBWdBBWWhAAFYBWYPAAGOBWcfBWbNAADSAADKAAHiBWlNBWgfAADSBWkhBWjPAAA-AAA2AADCAADKAAAkBW9RBW8DBWzBBWyNBWtfAADSBWvPAAAMBWxhAAC8AAHiAADKBW7NBW2fAADSBW6hBW5PAAA-AAAgAAFiAADKAAAKAAAkAABCBZnfBZmnBXDXAABcBXpNBXGVAAEeBXoRBXJZAAFQBXZBBXQhBXNFAABsBXPDAADwAAAKBXYPBXTDAAAMBXXFBXWdAAE0AABCAAAKAACuBXjDBXeFBXddAAGyAABCBXiPBXhhAAA0AAFUAAAgBXnPBXmhAAA0AAC8AAA2AAAkBY9ZBYWhBYBRBXuPAAFMBX4FBXxBAABsBXzDAAEWBX3VBX2dAADOAAGsAAA2BX8BBX7DAAEUAAAKBYAVBX_dAADOAAGGAAAgBYNDBYMdBYFBAABqBYHFAAAqBYLPBYKVAAEMAAAkAAAOAACoBYVVBYQPAAEOBYUBBYTFAABsAAAKAAAMAAAkBYoFBYZDAAEWBYhPBYgBBYdRAAFKBYfVAAAgAAAkAAC8BYnRBYmVBYldAADOAAGWAACuAAA-BY8BBYzRBYyDBYtPAAAMBYxVBYwdAADOAAGWAACuAAAKBY7VBY6PBY5DBY4dAACGAACoAAAKAAA-AAAkAAFUBZlVBZSPBZRdBZChAAEMBZKBBZFFAAAgBZJDBZIRAAAMAAAmAAAKBZQDBZPFBZORAABoAAAmAAFUAAC8AABCBZeBBZdhBZWFAABsBZcdBZbDBZaRAAHEAAAmAAAKAABCAABaBZkDBZjFBZiRAABoAAAmAAFGAACIAADKAACeBbZNBaYXBZvVBZsdAAAoBZunAAEYAACeBaXRBaEPBZzZAAAmBaDdBZ8FBZ3BAAEuBZ5DAAAyBZ7hAAEIAAC8BaCDBZ_BAAAMBaBhAAEIAAFUAAAKAABCBaWhBaPDBaIZAAAmBaOdBaLBAAGQBaNFAAAyAAAgAABCBaVFBaUBBaTnAABsAACeAAA2AAAKAACuAAAkBbYZBbXdBa6DBarhBaeBAAEUBagFAAAqBamPBajRAAFMBalVAAEMAAAkBaqRBapVAADOAAAgAAAOBatFAAAqBa5BBa0PBaxVAACGBazRAAAMAAAkBa4RBa3VAADOAACuAAA-AAFUBbWFBbJhBa-BAAFYBbEPBbBRAAFMBbDVAAEMAAAkBbIRBbHVAADOAAA2AAAMBbVBBbQPBbNRAAFaBbPVAAAgAAAkBbURBbTVAADOAACuAAA-AAC8AAAKAAGCAABUBchVBcgRBb7ZBbsDBbfdAADOBbhFAABoBbnhBbkPAAFMBbmBAAEUAAF2BbrBBbqPAAAMAAA0AAFUBb0hBbvPAAFMBbzFBbyBAAHGAAB2AAAKBb6BBb5FBb4PAAAgAAA0AAAKAAC8BcfXBcODBcNdBcGhBcBBAAHEBcDPAAEMBcFFAABoAAF2BcIFAABoBcMBBcLPAAAMAAA0AAFUAABCBceFBcXBBcWdBcThAAFYBcVPAAAgAAA0AABCBcdhBccPBcbdAAEMAABCAAB2AAC8AAAKAABUAADSAADGBjsZBcljAAD0BgLRBeQNBcpXAAAmBcrfAAFQBdRdBcuVAADOBdQLBcxHAABCBdBFBc6hBc1BAAFYBc3DAAAqBc5PAAFMAAA6BdAPBc9BAAFaBc_DAAAqAAC8AAC2BdJhBdIDBdFBAAEUBdHPAAFMAAAgAABwBdPBBdODBdNPAAAMAAC2AABwAAFSAAAuBePnBdshBdVPAAFMBdfFBdYBAABsBdaDAAEWBdeLBddHAAESAAA6AAGmBdnLBdiHAAESBdmBBdlDAAEUAAGaAAGIBdrBBdqDAAEUAAGaAAE6Bd-LBdvHAAESBd3FBdyDAAEWBd2BBd1PAAFKAAC2AAC8Bd9BBd8DBd7PAAAMAAC2AAGaAAFOBeGFBeFPBeCBAAFKBeEDAAEWAAC8AAGUBeOBBeNHBeMDBeLPAAAMAAGUAAGaAAGCAAFOAABgBfkfBeTXAABcBe5dBeWVAADOBe4LBeZHAABCBepFBeihBedBAAFYBefDAAAqBehPAAFMAAA6BeoPBelBAAFaBenDAAAqAAC8AAC2BexhBewDBetBAAEUBevPAAFMAAAgAABwBe3BBe2DBe1PAAAMAAC2AABwAAFSAAAuBfjLBe-HBe9VAAAkAABYBfWFBfLPBfChAAFMBfGBBfFVAAAgAABYBfKDBfJVAABoAABYAAC8BfVhBfQBBfPVAAHGAABYBfUDBfTVAABoAABYAAA6AAC2BfeBBfdDBfaPAAAMBfchAAEUAAC2AAGiBfiPBfhhAAFMAAGKAAGGAACsBfsLBfrHBfoVAAAkBfqnAAESAAEeAAC4BgKVBf7PBfwhAAFMBf2FBfzBAAAgBf1DAABoAAC8Bf6BBf5DAAAMAAGcAAFoBgDFBgChBf_BAAHGBgBDAABoAAB2AAA0BgJBBgIDBgHhAAEUAAA0AAGcAAE6AAAuBh_LBh-HBhHDBgQFAAAKBgqBBgThAAEUBgpPBggNBgXXAACIBgZVAAA2BgbdAABCBgdfAAE-BgfnAAESAABgBgidAABCBgofBglXAABcBgnVAAA2AABYAADSAAA-BgsnAAESBhGhBg_NBg2VBgxXAADKBgzdAABCBg1fAAHAAABgBg-PBg5XAAEIBg7dAABCBg9fAAA0AABgAAAgBhBdAABCBhFXBhEfAABcAADSAACwAABsBhnfBhKXAABcBhSVBhNNAAHABhPnAAESBhRdAABCAACwBhmFBhdhBhWBAAFeBhYdAABCBhcNBhbPAAA0AAAMAABYBhlPBhgdAABCBhkNBhjBAAFCAAC8AABYAAA-AABoBh9NBhqdAABCBhsnAAESBh8FBh1BBh0XBhxPAAFGBhzhAAFeAAA-AABgBh7PBh6XBh5hAAEIAAC8AABgAAAMAADaAADSAAAWBjrHBi6DBi5nBicfBiFXAABcBibVBiQhBiJBAAEUBiLNAAEeBiNFAAEWBiPPAAEOAAE6BiSFAAEWBiaBBiVNAAEeBiZPBiYdAACGAACsAAA-AAGYAAAuBiqhBifBAAEUBipVBioNBijXAAEYBilFAAEWBinPAAEOAAE6AADSAAAuBisFAAEWBi4BBi3NBi2VBixXAAEYBi1PBi0dAACGAAGoAAA-AAAuAADSAAGYAACqBjqFBjPfBjOnBi_XAABcBjNVBjGhBjDBAABsBjFPAAEOAAAMBjMBBjJNAAEeBjLPAAAgAAA-AAC8AAAuAACqBjpNBjihBjhVBjaXBjVPAAEIBjXdAAAoBjZnAAEYAACqBjgdBjdBAAFYBjfPAAEMAAAMAAGoAAAuBjoPBjnBBjmVAAAgAAAuAAC8AAA-AADSAADgAAAWBsGdBoDXBlMNBjxVAAAoBkbRBkaLBj1HAACgBkHFBj4fAABcBj6jAAHQBkABBj9PAAEuBj_hAAFYAAC2BkCDAAAyBkGPBkFhAAEIAAC8AAA6BkJjAAHQBkThBkSDBkNfAABcBkPBAAGQBkRPAAEIAAAgAABwBkZBBkYDBkXPAAAMAAC2AABwAAFSAAAuBk5FBksPBkfBAAEuBkrLBkqHBkjjAAHMBklfAABcBknDAAAKBkphAAEIAAC8AAAWAAAuBk4LBk3HBkwjAAHMBk2hBkzBAAFYBk1DAAAKAAAMAAA-AAAWAAAuBlLLBlKHBk9jAAHMBlJDBlEBBlBPAAEwBlDhAAGSAAA-BlIhBlHPAAEIAAAgAADsAABoAAAWAAAuBlOfAABcBmejBl7LBlSHAAHMBloDBlVFAAC6BlZVBlYRAAFyAAAWBlhhBlcBAAC8BlgPBlfRAAA-AAAWAAAgBlnBBlmPBllRAAAMAAAWAAA0AAD2Bl6RBlrVAAFyBlzhBlyFBlvBAAFYBlxPAAA-AAA6AABwBl5BBl4PBl3FAAGOAABwAAA0AAG8AAAWBmdVBl-RAAFyBmMDBmBFAAC6BmHhBmEPAAEMBmGBAAC8AAE6BmLBBmKPAAHYAAA0AAFoBmUhBmTFBmQBAAFYBmSPAAEMAAAMAADgBmcBBmbHBmaPBmZFAAAgAADgAAA0AAAWAADwAAAuBoCHBnVLBnChBmxDBmkBAAGSBmoVBmnRAAAkAADSBmqFAAAKBmwPBmvRBmunAADmAAEeAADSAAAgBm3VBm0PAAEMBm2RAAAkAADSBnBFBm6BAAFYBnAPBm_RBm-nAADmAAEeAADSAAB2AAB6BnURBnFVAAAkBnNFBnMPBnJBAAAOBnLDAAAKAAC8AAA0BnTBBnSDBnRPAAAMAAA0AAB6AAD2AADSBnrhBnqVBnhFBnaBAAFYBncPAAEMBngRBnfDAABoAAB2AADSBnpDBnkPAAEMBnoRBnnBAAHEAAE6AADSAAGcAAAuBoBnBn4BBn3RBn2PBnxDAAAMBn1FBn0VAAAgAAAuAAGcAAA0AADSBoAFBn_DBn-RBn9VAABoAAAuAADSAAC8AAFoAACCAAC4Bq1HBpiLBoHjAAHMBphfBoqNBoLRAAG0BoNVAAG-BobhBoUBBoRDAAGSBoTFAAFYAABoBoWPAAA0BoaDBoZFAAAKAAAgAAAMBojFBoiPBofBAAE0BohDAAAKAAC8AAA-BopBBooDBonPAAEyAAA-AABoAADsBpMhBo7DBouBAAGSBoyVBoxRAAAkAAAmBo0FAAAKBo6PBo5RBo4nAADmAAEcAAAmAAAgBpBVBo-PAAEMBpARAAAkAAAmBpLFBpEBAAFYBpKPBpJRBpInAADmAAEcAAAmAACIAACOBpgPBpVFBpURBpRBAAAOBpTDAAAKAAC8AAAmBpZVBpYRAAAkAAAmBpfBBpeDBpdRAAAMAAAmAACOAADqAABaAABUBq0VBqJRBpmjAAFyBqIfBppNAAG-Bp5hBpyFBptBAAFYBpvPAAEMBpxDAABoAACIBp4DBp1PAAEMBp3BAAHEAAE6AAGeBqBFBqAPBp9BAAAgBp_DAABoAAC8AABaBqHBBqGDBqFPAAAMAABaAAGeAAF0AABUBqNfBqMNAAG-AAAmBqjhBqinBqZFBqYjBqTDAAC6BqVBAABsBqXPAAEMAAAMAABUBqbPAAEMBqhDBqgjBqfBAAC8AAE6AABUAADgAACEBqzjBqsDBqnFAAC6BqrBBqqPAAHYAAA8AAHcBqyBBqxFBqwPAAAgAAA8AADgAADCAABUAAAuBsFNBrgfBq5VAAG-BrfRBrMFBq9jAADSBrFhBrABAAFYBrCDAAGyBrEPAAA0AAA6BrLPBrIBAAE0BrKDAAGyAAC8AAC2BrWPBrVDBrQBAAAMBrShAAA0BrUjAADSAAFSAABwBreBBrdDBrahAADwBrcjAADSAAC2AABwAAAgAAAWBsERBsDjBr0DBrlFAAC6BrtPBroVAAFyBrqBAAAMBrshAAA-AAHgBrzhBrwBAAC8BryVAAFyAAAgAAEEBr2VAAFyBsCFBr9hBr6BAAFYBr8PAAA-AAA6BsBPBsABAAGOAADCAAEEAABwAABUAAAWAADIBviXButLBtkHBs5nBsMjAACcBsOfAABcBs0RBsjDBsSVAAAkBsaBBsVhAADoBsXPAAAMBsZNAACiAAA0BscFAAAKBseNAACiBsiPBshhAADmAAD2AAAgBslNAACiBstPBssFBspBAAAOBsrhAADmAAC8AAAqBszBBsyFBsxhAABsAAA0AAAqAAB2Bs4VBs3NAAEYAADSAADOBtDVBtCjBs9NAAHoBs_RAAAkBtBfAABcAABmAAB4BtTFBtSRBtRjBtINAAHQBtOPBtLBAAAOBtNfAABcAAEeBtQfAABcAAEeAAB4AADOBtjDBtiRBtdhBtaNBtZjAAHQAAB4BtcfAABcAAEeBthBBtgPAAAMAAEOAABsAADOAAAqBusVBuLnBtofAABcBtqNAAEYBuKjBt5FBtuDAAC-Bt0BBtxhAABsBtzPAAAgAAA0Bt4PBt3hAAEOAAG8AAA6BuBhBt8PAAEOBuABBt_DAAC8AAAqAAEABuJBBuIDBuHPBuGRAAAMAAAWAAA0AAAqAAGMAAC4BurjBuqRBudhBuQNAAHQBuWBBuTDAAC8BuVFAADsAAAqBuYPAAA-BucDBubFAABoAAEAAAA6BulBBukPBuhDAAAMBujFAAAgAAAqAAECBupDBuoFAABoAABsAABqAAAWAAB4AAC0BvhHBvgRBuxfAABcBu5NBu4VBu1nAAEYBu3jAAHQAAB4AAAuBvfnBvODBu_FBu-jAAC-AAH0BvHBBvCPAAAMBvGhBvFjAAC8AAH0AAA0BvNPBvMhBvLVAAEOAAAuAAFoAAE6BvYBBvXFBvShAABsBvWPBvVVAAAgAAAuAAA0AAAqBvePBvdhBvcjAAA-AAH0AAHWAAHUAACCAACAAABCBxKLBwVHBv8nBvnjAACcBvvRBvufBvrNAACSBvtVAAAkAABYAABUBv7NBv2DBv1VBv0fAAEeAABUAADOBv6fBv5VAAEeAADOAABUAAAmBwUfBwFVBwEjBwBNAADGBwDRAAAkAAAmAAB4BwTNBwMFBwLRBwKjAADSAAB4AADOBwSDBwRRBwQjAADSAAB4AADOAAAqAABYAABgBxJNBwgfBwfVBwanAAEeBwejBwdRAADSAAAWAAB4AAC0BxInBwzFBwyjBwlDAAC-BwtPBwsVBwphAAEOBwrBAAAgAADCAAC0BwxBBwwhAABsAAEEAAA6AABUBxHVBw-PBw9DBw4hAAEOBw8BBw7RAAAMAAAWAAFOAAAqBxGBBxFhBxEDBxDjAAC8AABUAAAqAAEEAAEAAAC0AABgAADIByCHByBNByARBxbfBxaVBxVDBxSjAADSBxUnAAEeAAB4BxXnAAEeBxZjAADSAAB4AAAuBxtDBxsjBxrnBxgFAAC-BxmPBxjhAAA-BxlBAAAMAAFOBxqBBxphAAC8AAGUAAE6AABgAABUBx_FBx4BBx3nBxyhAABsBx2PBx1VAAAgAAAuAAGUAABgBx-PBx9hBx8jAAA-AABUAADCAAHUAAAqAACAAACsAABCB4zdB2enB0PHBygLByJZAABCByVXBySNByNRAACgByPVAAAoByRjAACeAACkByUfAABeAACWByXjAACeByfRByaJAAACByeNBydfAACUAABUAAHOAACkBz8VBynXBykNAAAoBymfAABeAACWBytZByqRAADOBysjAAB4AACkBz3RBywJAAAiBzSNByzfAAEeBzBFBy2DAABoBy8hBy5BAABsBy7PAAEOAAFwBzABBy_PAAAgAAFIAADCBzJPBzEhAAEOBzIBBzHDAAAMAAGwAAFcBzRBBzQDBzPhBzOjAAC8AABUAAFIAAGwAAE6BzkFBzdhBzcjBzXBAABsBzZDAABoBzbPAAA-AACIAAHOBzfDAABoBzjBBziPAAAgAAFIAAHKBz2fBzvhBzoPAAEOBzuBBztDBzsjAAC8AAHOAAGeAAE6Bz1BBz0PBzzDAAAMAAGeAAFIAAFcAACWBz7fBz6NAAEeAAAmAAHIB0OJBz_jAAEKB0NRB0CZAABMB0IXB0FfAABeB0HNAAAwAACWB0MNB0LfAACQAABUAAHOAACkAAAuB2HJB0SLAAACB10VB0ZXB0WNAAAoB0YfAABeAACWB0nZB0iFB0dDAAAqB0fRAADOB0hjAAB4AACkB0kRAADOB0mjAAB4AACkB1LNB0qfAAEeB1KRB05FB0uDAABoB00hB0xBAABsB0zPAAEOAAFwB04BB03PAAAgAAFIAADCB1DhB08PAAEOB1CBB1BDB1AjAAC8AABUAAAKAAF4B1JBB1IDB1HPAAAMAAFIAAAKAAFiAAHIB1zfB1ghB1fRB1WFB1RBAABsB1TDAABoB1VPAAEOAACIB1YPAAEOB1eBB1dDB1cjAAC8AAHOAAAKAAFGAAAmB1yjB1rDB1kFAADaB1qBB1pPB1oRAAAMAAAmAAFIAAF6B1xBB1wFB1vPAAAgAAFIAAAKAAHKAAHOAACWB2GjB13ZAAB4B1_XB16fAABeB1-RB19NAACwAACWAAAkB2FfB2ENB2DRAADSAAAkAADKAAHSAAH4B2djB2SfB2LXAABeB2NZAAB4B2RNB2QRAADSAAAWAADIB2UZAAB4B2cXB2bNB2YVAAAoB2aRAACwAAAWAACWAABkAAD6B3eLB3dVB22HB2jRAAAkB2tNB2mXAAAoB2sjB2pZAABCB2rfAADGAAHIAACkB2vZAABCB21jB20fB2zXAAGCAAAmAACWAACkB24JAAACB3cRB3NFB3ENB29XAAAoB2_ZAADOB3DfB3CjAADSAAD6AABkB3GZAADOB3MfB3LXB3KjAAH2AAD6AADIAACWB3bjB3UXB3RNAAAoB3TfAAH2AACWB3WZAADOB3afB3ZNAADSAADIAABkAAD6AAAWAABQB30HB3zJB3yVB3jRAABSB3xjB3qXB3nNAAAoB3pfAAHsAACWB3sZAABMB3wfB3vNAADYAAAmAAHIAACkAABQAAAIB4yjB4xRB4wVB4VFB3-XB37NAAAoB39fAAH2AACWB4AZAADOB4UfB4NhB4ENAADSB4GBAADsB4MJB4JDAABoB4LPAAA-AACIAAAIB4PDAABoB4TBB4SPAAAgAAFIAADoAADyB4dPB4YhAAA-B4cBB4bDAAAMAAAKAABsB4vJB4kXB4hNAAAoB4jfAAH2AACWB4uBB4rfB4qDB4phAAC8AAFIAAAKB4tZAADOAADyAAF8AAAIAABQAAAUAACcB7vJB7uVB6NnB48HB45RAAAiB47jAAEKAACkB4-LAAAGB6MRB5nFB5WNB5VZB5EXAAAmB5UjB5HDAABoB5NhB5KPAAA-B5MBAABsAAGqB5PfAADSB5TPB5SBAAAgAAGSAABGAAHMAABCB5gPB5fZB5ahAAEOB5cDAABoB5eBAAAgAAGSAABCB5iDAABoB5mBB5lhAABsAAFIAAGqB59NB5qfAAEeB5sXAAEYB58jB51hB5wPAAA-B50BB5zDAAC8AAAKAAGEB57BB56PB55DAAAMAAAKAABGAAFOAAGCB6FPB6AhAAEOB6EBB6DDAAAMAAAKAAFYB6LBB6KXB6JfAABeAACWAABIAAGEAAGkB7ZjB66RB61XB6YNB6TLAADiB6VZAAAmB6XHAAAwAABCB60fB6bZAABUB6pBB6eHAAHsB6kFB6hhAADsB6jPAAAgAAFIB6oDB6nLAAH8AABCAAAqB6vFB6sHAAHsB6uLAAH8AABCB6zhB6yPAAA-AAF8AABsAACWB65fB64NAADSAABIAABgB7YZB69HAABMB7XLB7ENB7BXAADiB7DfAAH-AABgB7WfB7JBB7IXAABUAABIB7PFB7MDAAAsB7OXAABUAABIB7VPB7UhB7TXAABUAABIAABsAAF8AACWAAAUAAByB7tRB7kFB7fLB7eZAADuAAB4B7jHB7iZAABMAAB4AACcB7sDB7rZB7oLAADuB7qHAABMAACcAAB4AAC6AACkAABEB97LB8sHB8rVB74nB71RAAAkB73jAACeAACkB8MFB77RAAAkB8LjB8ENB7_fAADGB8DXB8CZAADKAAByAABgB8KfB8JZB8IXAABUAABIAAByAACWAACkB8mjB8hBB8YfB8RNAADGB8TRAAAkB8XZB8WXAABUAABIAAByB8gXB8fNB8cZAADKB8eRAAAkAAByAACWAABgB8lhB8kPAACuAAF8AABsB8qDB8pRAAAkAACkAAC6AABEB96ZB95jB90NB9zVB9YnB8zfAAEaB9HhB8-FB83XAAEYB85DAADaB87PAAEOB89BAABsAAA6B9APAAEOB9CXAAEYB9GBB9FDAAC8AAGgAAGEB9JXAAEYB9XPB9QFB9NDAADaB9PBAAAgAAFuB9WBB9VDB9URAAAMAAAWAAGgAAFOAABGB9gFB9fRB9cfAADSB9eXAAAmAABgAAAWB9qhB9pDB9mPB9lRAAA-AAAWB9oBAAC8AAF8AAEoB9yBB9xDB9wPB9vRAAAMAAAWAAFIAAEoAABsAABEB94fB93XAABUAABIAACWAAD6AABuAAAECRGnCFzdCA-ZB-BjAAB4B-dfB-EXAABgB-cNB-HRAABmB-blB-KVAAEeB-QJB-NLAAAEB-PHAABuAAAkB-WFB-VHB-ULAABCAAAuAAAWB-aHB-ZLAABCAAAuAAAWAACkAAA4CANNB_MHB-hLAABCB_HlB-kJAABuB_GVB-3hB-oPAAEMB-wBB-rFAABsB-tRAADOB-vDAABqAADgB-yRAADOB-2DB-1FAAAqAAE6AAAMB-5RAADOB_FPB_ABB-9DAAEiB-_FAAAgAADgB_EFB_DDAAAqAAC8AAGYAAA-AAAuB_LRB_KXAAAmAABcAACkB_4VB_PRAADOB_jPB_ilB_ThAAEMB_hJB_WLAAAEB_cBB_ZDAAEiB_bFAAAgAAAKB_gFB_fDAAAqAAC8AAFUAAAWAACkB_3hB_2JB_1lB_uBB_pFAABsB_rLAAAEB_tDAABqAAAKB_wLAAAEB_0DB_zFAAAqAAAOAAAMAACkAAAWAAA-CAGJCABLB_8lAAAECAARB__XAAAmAABcAACkCAFRCAEXAAAmAAH6AAAkCAMLCALRCAKXAAAmAAHsAAAWAAAuCA9lCAmJCARLAAAECATHAABuCAlVCAihCAXPAAEMCAdBCAaFAABsCAcDAABqAAAKCAhDCAgFAAAqAAF2AAB2CAkRAADOAADSAADGCA8HCApLAABCCA7VCA4hCAtPAAEMCAzBCAwFAABsCAyDAABqAAGcCA3DCA2FAAAqAAE6AAB2CA6RAADOAADSAAAuAAC4AACWCFglCEDHCBoLCBDjAACcCBLNCBKRCBHfAACSCBJXAACoAABUAAB0CBjhCBWBCBPDAADoCBRFAABsCBVVCBURAAAkAAB0AACMCBiRCBZPAADmCBhDCBcFAAAKCBeJAAAECBgVAAAkAAAgAACKAAB0CBnfCBmXAABgAAA4AAFmCDKFCCDDCBsjAAC6CBuJAAEoCCCVCB_NCByfAAEeCB6hCB1BAABsCB3PAAEMCB5RAABoAAB0CB-PCB9RAABoAAB0AABKCCBRAABoAAB0AAAuCCnBCCGhAABsCCaNCCZRCCOfCCLVAAEeCCNJAABWAAAuCCUXCCRjAACwCCTPAAGGAABKCCYjCCXPAAGOAABAAABUAAB0CCmXCCjjCCiRCCfPAAGOCChfAABgAAA0AAB0CClfAABgAAFmAAA4CDJPCC8NCCxVCCsfAAEeCCuhAAEMCCwXAABYAADCCC7RCC6JCC1jAAD6CC3fAABWCC5XAAGuAABUAAAuAAB0CDIRCDDhCDAVAAEMCDCJAAFsAAAuCDHfCDGXAABgAAA4AAFkAAB0AACKCDoVCDVNCDOfAAEeCDURCDRjAAFyCDTXAABYAABUAAB0CDnXCDgPCDZhAAEMCDfRCDcjAAFyCDefAABgAAFmAAB0CDkjCDjRAAFyAAB0CDmfAABgAAFmAAA4CECJCEBRCDyNCDtfAABWCDvjAAD6CDxXAAGuAABUCEADCD1jAAD6CD7PCD6XCD5fAABgAAFmAAA4CD_hCD-BAAFuAAAgAABKAACMAAB0AAAuCFfJCEGLAAAECFeVCE1NCEKfAAEeCEgFCERjCEODAAC6CEQRAAFyAAB0CEbhCEUBAABsCEWPAAEMCEaDCEZRAABoAAB0AACKCEfPCEeXAABYAABUAABKCEsPCEjhAAEMCElXAABYCErBCEqDCEpRAAAMAAB0AAAKAAFiCE0BCEzRCEwjAAFyCEyXAABYAABUAAB0AAFECFJPCE4hAAEMCFIRCE7jAAFyCFBBCE-DAAAMCFAFAAAgAAAKCFHfCFGDCFFFAABoAAFUAAC8AAFmAAB0CFZjCFUFCFNDAAC6CFTBCFQhAABsCFSRAAFyAAB0AACKCFYBCFXRAAFyAAB0AAFECFdfCFcXAABgAAA4AAFmAADEAABMCFqXCFpjCFoRCFlNAACwCFnfAABgAACWAAB0AAD0CFyNCFxfCFwRCFvjAADSAAD0AAB0AABcAAA4CMllCIYLCG1HCF4jAACcCG0VCF7RAAAkCGzZCGcDCF_FAAAKCGPNCGCfAAEeCGIBCGFPAAA2CGHhAADoAAA-CGKXAADKCGOhCGNPAAEOAAAYAAEkCGXPCGSBAAA2CGWfCGVXAADyAAA4AADSCGbBCGahAADoAAA-AAAYCGuNCGffAAEeCGhXAADKCGtFCGoPCGlBAAAgCGnhAAEOAAC8CGsBCGrhAABsAAA-AAAMAADMCGyfCGxXAADyAAA4AADSAAB0AAEQCG3JAAAICIXVCHoFCHnZCHUXCHDDCG-fAADACHAjAAC-CHCNAACOAAC4CHTRCHGfAABiCHINAAAmCHOhCHLBAABsCHNPAAEOAAA6CHSBCHRPAAAgAAA0AAG8AAAWCHmNCHXfAAEeCHljCHaDAAC-CHgBCHdhAABsCHfPAAAgAABACHkPCHjhAAEOAAG4AAA6AAHsAAA4AABMCIWZCIBXCIARCHtfAABiCHvNAAAmCH3PCH2DCHzhAAEOCH1BAAAMAAF-AAAACH_BCH-jCH9DCH8hAAC8AAA0AAAAAAC4AAAYAAAWCIVNCIEfAAEeCIUDCINhCIIPAAEOCIMBCILjAAC8AAHsAAAYCITBCISPCIRRAAAMAAAWAABAAAEkAAAAAAA4AABMAAEQCMkJCLFHCLEVCJbFCIeDAAEoCJCNCIhfAAEeCIxPCIkhAAEOCIsZCInXAAEqCIpBAAAgCIrjAAD6AAC8CIuBAAAgCIwjAAD6AAC8CI7ZCI0XAAEqCI6hCI3BAABsCI5jAAD6AAHuAABACJBBCI-hAABsCJAjAAD6AABKAACKCJKPCJFhAAEOCJHBAAAgCJJjAAD6AAC8CJMjAAD6CJWZCJRfCJQXAABkAAA4CJVBCJUhAABsAAA0AAB2CJahCJZBAABsAACKAABKCKHNCJefAAEeCJ0ZCJhXAAEqCJrhCJkPAAEOCJqBCJnDAAFuCJpjAAD6AAGaAAAYCJzBCJyPCJvDAAEmCJxjAAD6AAGaAABAAAEkCKGDCJ9BCJ4PAAEmCJ6hAAFuCJ8jAAD6AABKCKFPCKAhAAEOCKEXCKDjAAD6AAGAAAEkAAAYAAAqCKtPCKgRCKLhAAEOCKXBCKODAAAMCKQjAAD6CKWfCKVXCKUZAABiAAAqAAA4AAHwCKffCKeXCKbZAABiCKdjAAD6AAGAAAA4AAF-CKsDCKjBAAEmCKrXCKqZCKnfAABkCKphAAEOAAF-AAB0AAA4AADMCLDBCKwjAAD6CK6ZCK1fCK0XAABkAAA4CK5DCK4hAAFuAAA0AAHwCLCfCLBRCLAhCK_DAAFuAAAqAABKAAB0AAFmAAAYAAEQCMjVCL0FCLzRCLKDAABoCLgBCLNhAABsCLXNCLWZCLRXAAAmCLTfAAEeCLVPAAAgAABAAABCCLZPAAAgCLfXCLeZCLdfAABiAAA0AABCAAA4CLyPCLjhAAEOCLrfCLmNAAEeCLqXCLpZAABiAABCAAA4CLxNCLwXCLvZAAAmAABCAAG2AAG6AAE4AAAQCMiRCMhZCMMXCL5fAABiCL7NAAAmCMDPCL-hAAEOCMCBCMBDAAAMAAAKAAF-CMLBCMKDCMJhCMIjAAC8AAHyAAA0AAAKAAAYCMgNCMPfAAEeCMZhCMSPAAEOCMYDCMXBCMWjAAC8AAGCAAAYAAAKCMfBCMeDCMdPAAAMAABAAAAKAAEkAAA4AABCAAAQAAEQAAACCRFVCPoRCN_NCMqfAAEeCNaPCNFHCMuLAAAkCM6FCMxBAAAgCM5XCM0ZAAAmCM2DAABoCM4hAAEOAAEUAABcCM8hAAEOCNEBCM_DAAAMCNDZCNCXAAAmAABcAAAqAAFYCNJZCNIXAAAmAABcCNZJCNYjCNNhAAA-CNTFCNQDAABoCNSBAAAgAAEUCNXBCNWDAAAMAAAqAAFYAAD0AABMCN-XCNdZAAAmCNnFCNmjCNhDAABoCNlBCNkhAABsAAFIAACKAAD0CN9BCN0HCNzjCNsLAAAkCNyJCNxDCNwhAAC8AAFIAAAqAAACAAD0CN8JCN7jCN6DCN5hAAC8AAFIAAAqAAD0AABMAAAYAABcCPnXCOoFCOdhCOYjCOFBAABsCOHPAAA-COJDAABoCORHCOMLAAAkCOQZCOPfAABUAACWAACKCOXLCOWZCOVfAABUAACWAACKAAE4COcZCObfAABiAACWAAD0COfDAABoCOjZCOifAABiAACWCOnBCOmPAAAgAAFIAAEUCPGPCO3HCOsLAAAkCOuhAAEOCO2BCOxDAAAMCO1ZCO0fAABiAACWAAAqAAFYCO7ZCO6fAABiAACWCPFJCPEjCO_hAAA-CPDBCPCDAAAMAAAqAAFYAAD0AABMCPmBCPhjCPWLCPLHAAAkCPPZCPOfAABUAACWCPVJCPUhCPTDAAC8AAAqAAFIAABMCPgJCPffCPaZAABUCPeDCPdhAAC8AAFIAAAqAACWAAACCPlZCPkfAABiAACWAAD0AAAYAAA4CREZCQrNCQqjCQFLCPuHAACeCP0FCPxXAAEcCPzfAAEeAABcCP-PCP3hAAEOCP9DCP6XAAEcCP8fAAEeAABcAADMCQEBCQDDCQChAAC8AAFIAADMAAAYCQVFCQIDAADaCQOhCQLBAABsCQNPAAEOAAAMCQUHCQTPCQSBAAAgAADUAAFIAAAQCQpHCQiPCQZhAAEOCQhBCQgDCQdXAACICQffAAB2AABcAADMAAFYCQoBCQlXAAEcCQnfAAEeAABcAAAYAAAQAACkCRDXCRCfCQ9HCQwLAADyCQ0FCQzjAABUAACkCQ4BCQ3jAABUAACkCQ8PCQ7hAAEOAAFYAAAYCRBLCRAjAABUAACkAAAQAACWAAA4AAByAABECcWVCZbRCVMjCT1fCRMNAADSCSwPCR_LCRQHAAAkCRkdCRTlAAFyCRVZAADOCRdDCRYBAAAMCRaFAABoCRchAAA-AABsCRjFCRgBAAAgCRihAAA-AAEUAAEWCRyFCRnBAAAgCRxXCRqZAABUCRwJCRtDAABoCRvhAAA-AABqAABMAAA4CR6DCR5XCR2hAAA-CR4BAAAMAABsAAA4CR-ZCR9XAABUAAA4AAAqCSZdCSCZAADOCSOFCSFlAAFyCSHBAAAgCSNJCSKDAABoCSMhAAA-AAEUAAAGCSYDCSRlAAFyCSXJCSUBAAAMCSWhAAA-AABsAAAGAAEWCSvJCSchAAA-CSmBCSfDAAAMCSjZCSiXAABUAAA4CSlFAAAgAAAqCSqZCSpXAABUAAA4CSuDCStFAABoAABsAABqAAACCTSFCTRhCS6dCS1DAABoCS3BAADsCS5ZAADOAACKCTELCS9BAADsCS_DAABoCTDXCTCZAABUAACKAAA4CTQJCTHBAADsCTJDAABoCTPHCTOXCTNZAABUAACKAAA4AAE4AAACAADkCT0BCTpLCTglCTXdAAFyCTZHAAAkCTbJAAHmCTfZCTeXAABUAAA4AABMCTohCTlZCTkXAABUAAA4CTnDAAC8AAEWAADkCTzJCTuZCTtXAABUAAA4CTyDCTxhAAC8AADkAAEWAAAGAAAaCVLXCVKNCT5dAABYCUlLCUQFCT9HAAAkCT_ZAAAmCUJhCUCBAADsCUIJCUFDAABoCUHPAAA-AACKAABMCUPPCUMBAAAgCUODAABoAABqAADkCUcPCUTZAAAmCUbDCUWHAAAkCUYBAAAMCUahAAA-AABsAAAqCUkBCUfZAAAmCUjDCUihAAC8AADkAAAqAAAYCVJJCUoZAAAmCU6FCU5HCUyhCUtBAADsCUvPAAA-CUxDAABoAACKCU4PCU1BAAAgCU3DAABoAABqAADkAABCCVEBCVDDCVCHCU_hAAC8CVBPAAAMAADkAABCAAAqCVIPCVHhAAA-AABsAAAYAAACAACYAABeCYIZCVPdAADOCWrLCV-FCVnXCVUHAAAkCVWNAAAmCVmfCVfhCVaBAAHkCVcDAABoCVePAAA8AAD4CVlPCViDAABoCVkBAAAgAAC8AADkAACYCV9fCVqHAAAkCV8NCV1PCVuBAAAgCV0JCVxDAABoCVzhAAA0AAC8AAEKCV7hCV4BAAD2CV6DAABoAAD4AADkAAA4AABeCWYBCWXDCWMXCWDHAAAkCWFNAAAmCWLfCWIPAAAMCWKhAADCAADkAACYCWWfCWVNCWQHAAAkCWSPAAAMCWUhAADwAADkAAA4AABeAADaCWqPCWlfCWkhCWdHAAAkCWjDCWgNAAA0CWiXAAA8AAA4AADaAABsCWpXCWoNAAAmAACYAABeAAAYCYHJCXcXCXDFCXCHCWxNAAAmCXBfCW6hCW1BAAHkCW3PAAA8CW5DAABoAAD4CXAPCW9BAAAgCW_DAABoAAC8AADkAACYAACeCXRBCXQDCXPHCXINAAAmCXOfCXLhAADCCXNPAAAMAADkAACYAACeAADaCXbPCXaHCXZhCXWfAAA8CXYNAAAmAACYAABsAACeAAAYCYGfCXxFCXwHCXvNCXoPCXjBAAAgCXlhAAA0CXnDAABoAAC8CXuhCXrBAAD2CXtDAABoAAD4AADkAAA4AACeCX9BCX8DCX7HCX6NCX3PAAAMCX5hAADwAADkAAA4AACeAADaCYFPCYEHCYDhCYCNAAA0AAA4AABsAACeAAAYAABeAAACCZSHCYpDCYolCYndCYSNCYPfAAG-CYRXAABYAABUCYchCYVBAAHECYbfCYYFAABoCYaPAAEMAAAaAACYCYmPCYfLAAAkCYlfCYiFAABoCYkBAAAMAABsAACYAABKAAB4AAD0CZRFCY-PCY3fCY2lCY1dCYwNAAG-CYyBAAAgCY0hAAEMAAC8AAB4AAD0CY9XCY8NCY7dAABYAAB4AACYAABUCZQhCZJfCZIBCZDNAAD2CZHlCZGdAAFYAAB4AAD0AACKCZPXCZONCZNdAABYAAB4AACYAABUAABKAADaCZaJCZZLCZYlCZXdAAAEAAB4AAD0AACeAABMCa_LCa-ZCa9jCaafCZ3HCZidAABCCZoFCZlNAADGCZnXAABUAAA4CZwPCZvDCZsNAADGCZuXAABUAAA4AADMCZ2BCZ1DCZ0hAAC8AADkAADMAAAYCaJFCaGNCZ7DAAB6CaBhCZ-BAAD2CaAPAAA0AAAMCaFBCaEPAAAgAADkAADWCaIXAABUAAA4CaZDCaUPCaRNCaOBAAB2CaQhAAA0AABsCaTXAABUAAA4CaYBCaXhAAC8AADkAAAaAADQCa8XCa7NCaeHAADKCasFCahDAACOCanBCakPAAAgCamhAADqAADkCarhCaqPAABaAAAMAADWCa0PCazDCawBAACICayhAABaAABsAADQCa6BCa5DCa4hAAC8AADkAADQAAAaAACYAABeAACmAAB0CcVHCcUJCcTZCbGlCbFjAAD6AACmCcSjCbvXCbaFCbXNCbMDAACOCbShCbPBAADqCbRPAABaAAAMCbWBCbVPAAAgAADkAADUCbZfAABUAACWCbmBCblDCbefAABUCbkNCbhPAACICbjhAAC8AADkAACWAADQCbuPCbthCbqNAABaCbsfAABUAACWAABsAAAaCcRfCcCPCcBNCb6DCb1BAAB2Cb3FAAB6Cb5hAAA0AABsCcAFCb9BAAAgCb_hAAA0AADUAADQAAA4CcQhCcLFCcKNCcHDAAB6CcJBAAD2AAAMAAA4CcPBCcODAAC8AADQAAAaAADkAABcAACkAAB0AAAGAAASAAAc"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1573
