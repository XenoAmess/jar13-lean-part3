module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1616

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1728, 1344, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 136, 144, 257, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [136], [130], [514], [257], [513], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24629, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨462, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25288, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279240, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787144, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1224, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨6168, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1286, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨31920, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279859, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6531, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨19584, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨10280, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨21656, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13829, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨28677, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20485, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535680, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨10880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨11488, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197968, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨675843, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨196694, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164998, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨110632, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534600, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨165192, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨6832, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨203136, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨163867, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334464, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨18822, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217094, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1363, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨98328, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨344144, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295552, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164224, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨169987, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨182278, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674176, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨99659, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨28752, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536656, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403840, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨608643, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨338307, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280616, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨13904, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨786485, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278581, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393267, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨281011, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨537859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13667, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨13059, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨608944, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨19125, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197424, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨700491, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177739, ⟨[(1,6), (2,6), (0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨176171, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨98992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨608280, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨536581, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨215734, ⟨[(2,6), (4,6), (1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279197, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281216, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨11848, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨578224, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨279302, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557446, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨577923, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26696, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨577560, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨283051, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨283395, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨578347, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨281371, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (4,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411675, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨18461, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164648, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨6955, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨19246, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344523, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301104, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1589, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170800, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨410056, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨171574, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨302597, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨197016, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨394758, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨301827, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨98691, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨312448, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327728, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨7376, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨18504, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19168, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11035, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (3,9)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11805, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨663976, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨393640, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨197790, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨656224, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183136, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165075, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨209664, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨203560, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨217952, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787763, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119520, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111232, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨25350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨127048, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118856, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨128128, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311686, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307587, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨405507, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨12952, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307224, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨870, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨29131, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29955, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99045, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨558208, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20939, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25768, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25006, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278958, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12715, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨193667, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185475, ⟨[(1,6), (2,6), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189062, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176771, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204104, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨295347, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨189619, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25907, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7499, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨793419, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124080, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99461, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨7301, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨328451, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨1181, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨25427, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308357, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨296160, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨308432, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222032, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198198, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨6221, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨311763, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99115, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨175456, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨108645, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨164582, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109398, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨109315, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨98774, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨174182, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨109923, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨279720, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345240, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345347, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170070, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨164531, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨6614, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨311325, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203494, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨202830, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨203910, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨557792, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409683, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27931, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6885, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨328344, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨328107, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨171344, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨27091, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99885, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22064, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598064, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨591408, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787624, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨655443, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21347, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301157, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨394592, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨302435, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨183552, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123600, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7725, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨399403, ⟨[(1,6), (2,6), (0,7), (3,7), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403483, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨204334, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨333864, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨535835, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337944, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨793776, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532910, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394414, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,10), (3,10)], [68]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404614, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨189736, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188462, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20008, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534918, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558632, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557870, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165422, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨185899, ⟨[(1,6), (2,6), (0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120360, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨122925, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533672, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537752, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312603, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917960, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537035, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534557, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598443, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨663603, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨565683, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨557085, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189256, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566043, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨295707, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565888, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨533331, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793296, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10675, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BW-dAqTlALELAAFNAAAGADNHAAcJAATPAAKVAAGaAAMXAACYAAOfAADSAAQhAAEGAASZAADWAABKAAVfAADSAAXXAACYAAZZAADWAAbhAAEGAABKABsVAAfPAAGaAAhTAAAYABpbAAkfAADSAAmXAAAqABGZAA3BAAqFAAAyAAwDAAtRAAFGAAvjAAE6AABwAAyhAABOAA2RAA1jAAE-AABEAAGUAA5hAABOABFFABAjAA9DAACWAA_RAAE-AAECABEDABDRAAAeAABwAABcAAAKABYRABJjAAE-ABRDABMFAAAeABQBABPhAAGeAABKAAAKABXBABWFABVhAACKAABKAAGgAAB2ABiDABhjABcFAACWABgBABfhAABcAABKAAAKAABwABoFABnBABmhAACKAABKAAAkAAGkABrXAACYAAA8ABuXAACYADEPACTRAByfAADSAB8DAB1FAAFUAB7BAB4ZAADYAB6hAAG4AABKAAAKAB-jAAEWACMZACHBACCFAAA0ACGnACFhAAA6AABEAAB-ACLnACKhAAA6AABcAAHMACSBACRFACQhAACKAABKAAGgAAB2ACVfAADSACzZACiFACZBAAA0ACdjACcDAACWAABoAChnACghAAA6AABAAAHAACyDACrnACmhAAA6ACqjACpBAABCAAAKAABAACxbACwBACvjAAE6AAHAAAAKAAEAAAAeADDjAC8DAC3FAACWAC7BAC6hAABcAABKAAAKADCBADBFADAhAACKAABKAAAeAABoAAG6ADGfAADSADMZADLnADKhAAA6AAA4AAFKAAEIAHlJAFmVADRTAAAYADTZAADWAEZBADWFAACgAD6DADZRAAAiADrfADcPAAEEADkbADfXAAB0ADhhAAEGADjjAACiAABaADmjAACiADqXADphAAEGAAEiAAA8ADtjAACiAD1bADwhAAEGAD0PADzXAAAmAABKAABwAD5XAD4PAAAmAABwAAD-AEMfAD9PAAEEAEFXAEAnAAB4AEERAEDjAAE-AAB-AAAOAELRAEIjAAE-AEKhAAEGAAGqAAAOAEYnAEXjAEQRAAE-AEWPAETXAAAmAEVhAAEGAABKAAAOAABUAAEQAFLfAEcPAAEEAE0XAEfnAAB4AErRAEijAAE-AEoFAElDAAAeAEnhAAEGAABcAEqhAAEGAACMAEtbAAB0AEzDAEyFAExjAAB8AAHKAAC8AACqAFARAE_FAE4jAAE-AE-bAE7hAAEGAE9DAAAeAABcAAA8AAGEAFKbAFDhAAEGAFJDAFIFAFHjAACWAABaAAGEAAAkAAA8AFlnAFOhAAEGAFajAFRRAAE-AFZXAFUPAAAmAFYDAFXFAAB-AAB6AAECAABKAFkXAFdPAAAmAFjDAFiRAFhFAAAeAAB6AABwAABcAABKAAEQAFoZAADWAGsFAFrBAACgAGPfAGOPAFvTAABuAF7XAFynAAB4AF4RAF1DAABkAF3bAAB0AABGAF6bAAB0AABGAGFRAF-DAAE2AGEbAGBhAAEGAGDjAABwAABcAADGAGNbAGIhAAEGAGMjAGLDAACWAAFoAAFgAADGAAAaAGrnAGkRAGbDAGUTAADKAGaPAGXXAABkAGZhAAEGAABKAAAaAGdhAAEGAGjjAGiPAGhXAACAAABKAAAaAABcAGmhAAEGAGqDAGpjAAB-AABWAACCAAEQAHkPAHJfAGwTAABuAHEbAGzXAAB0AHDBAG8DAG3RAAFiAG5jAACiAG7hAAEGAAFgAG-hAAEGAHCjAHBRAABwAAAeAAGqAAGEAHInAHHXAAB4AADGAABGAHhXAHgnAHXRAHOTAADEAHUBAHRDAACkAHTjAACAAABUAHWhAAEGAAB6AHZhAAEGAHfDAHeBAHdjAACiAABWAAB6AAAeAAEQAHjhAAEGAABKAAAaAJhVAI4fAHpPAAEEAHrTAAAYAIPXAHubAAB0AIOZAH9jAH2DAHzFAAB8AH1BAAB2AAAKAH4RAAE-AH8BAH7FAAA0AAAOAAAMAH_hAABKAIHBAIGRAIDDAAFMAIFFAAA0AABEAAD4AINDAIMFAILRAAAeAAD4AAAKAABcAAE8AI3ZAImBAITFAAA0AIdDAIWRAAFMAIcbAIZhAABOAIbjAAE6AAD4AAA8AIlRAIgjAAE-AIkbAIjhAABOAABEAAA8AAAOAI2bAIphAABOAI1FAIwjAItDAACWAIvRAAE-AAAMAI0DAIzRAAAeAAD4AABcAAAKAAA8AAAcAJgnAI7TAAAYAJfhAI-ZAAA6AJeXAJBPAAAmAJPjAJERAAE-AJKFAJHBAACKAJJDAAB-AAAMAJOBAJNDAABcAAAOAAAKAJXBAJSFAACKAJWDAJVRAAGeAABwAABUAJdDAJcFAJbRAAAeAABwAAAKAABeAAAcAABqAAEQALDPAKSfAJrXAJmTAABuAJobAAB0AJqnAAB4AABGAKRZAKObAJ_BAJwFAAAyAJ4DAJzRAAE4AJ1jAAE6AJ3hAABOAABAAJ6hAABOAJ-jAJ9RAABwAAAeAABEAKBhAABOAKNFAKIDAKFRAAE2AKHjAACWAABAAKMjAKLRAABwAABoAABcAAAKAKQTAABuAADGAAAcAK8XAKtRAKWTAADEAKsnAKhFAKaDAABkAKghAKdBAACKAKfjAACAAABeAABqAKrhAKkZAAA6AKqBAKnDAACSAKpjAACAAABUAAAKAABqAAEQAK7jAK2BAK1hAKyFAACKAK0DAABcAAAeAABqAK6FAK5DAACWAABoAAAKAABWALCZALBnALAhAAA6AABqAAEQAAAcAAAaAZ6TAVFbALIVAAAWANqPALLXAAA8AMNZALWNALPHAAAQALRJAACEALTfAABuALVhAABOAABqALYfAABuALyFALbBAAAyALjRALeDAADKALghAABOALijAACeAABcALlhAABOALtjALoDAACWALsHALrJAAE8AABoAACCALxHALwJAAE8AABAAABWAL0hAABOAMIBAL_DAL4RAACqAL6jAAE6AL-HAL9JAAE8AABAAABWAMDjAMCRAACeAAAeAMHHAMGJAAE8AABEAABUAMMHAMLJAAE8AAAKAAB6AMPfAABuAM7HAMSNAAAQAMqRAMdDAMWFAADKAMchAMZBAAF0AMbJAAG2AAAKAABKAMfjAACeAMpBAMkFAMjhAACKAABKAMoJAMnhAAG2AABKAAGgAAB2AM6hAMtJAAG2AM5jAM0FAMxBAACKAMzDAACWAABoAM4BAM3DAABcAAAeAAAKAAG6AABKANVRANIDAM_FAADKANHhANCBAAF0ANGJANFNAABsAAGEAAAcAABKANKjAACeANUBANThANOFAACKANSNANRJAABsAAAcAABUAABKAAB2ANbNANaJANZhAABsAABKAAAcANpjANkBANjhANgFAACKANiDAABcAAAeAABKANoFANnDAACWAAFoAAGEAABWAQ4fANtXAAB0APPZAOUNANxJAACEANzhAABOAOFFAN2BAAAyAN-DAN5RAADKAN7jAACWAN9HAABgAAD4AOAHAABgAOERAODjAACeAABcAAAMAOHHAABgAOTBAOODAOLRAACqAONjAAE6AAD4AOSjAORRAACeAAAeAAEaAAF2AOuFAOXBAAAyAOfRAOaDAADKAOchAABOAOejAACeAABcAOhhAABOAOpjAOkDAACWAOoHAOnJAAFAAABoAAAaAOtJAOsHAAFAAAAaAABAAPCRAO7BAOyDAACqAO0jAACeAO2hAABOAO6HAO5JAAFAAABEAAAaAO9hAABOAPBJAPAHAAFAAAAaAAAKAPOHAPFJAAFAAPNDAPIhAABOAPMBAPLjAAE6AABAAAAKAAAeAAAaAQJRAPqFAPTDAADKAPfNAPWHAABgAPeJAPZhAABsAPbjAACeAPdBAAAKAABcAAAcAPpJAPoHAPjBAAGmAPljAACeAPnhAABqAABcAAAaAAEIAP4NAPtHAABgAP3JAPwjAACeAP2BAPzDAAF4AP1hAABsAAGsAAFyAAAcAQIBAP7jAACeAQBDAQAHAP_JAAIeAAEIAAAaAQHHAQGJAQFhAABqAAGsAAEIAAAaAAFyAQhHAQMNAABgAQgJAQXFAQQBAAGmAQWDAQTjAACWAQVhAABqAABaAAAkAQfDAQeBAQbjAABeAQdhAABqAABaAAFyAAAeAAEIAQ3NAQ2JAQtFAQmBAAAKAQsDAQpjAACWAQrhAABsAABaAAAkAQ1DAQ0BAQxjAAGwAQzhAABsAABaAAFyAAAeAAAcAAAaATARAR7FAQ8DAADKARMZAQ_BAAAyARHNARCJAACEAREhAABOARGjAACeAABcARJjAACeARLhAABOAABcARmNARbhARQJAABsARanARTBAACKARVjAACeARZHARYXAABQAAB2AABeAAFKARlXAReHAADQARgjAACeARkBARjJAAAKAABqAABcAABKAR6HARxhARqBAACKARsjAACeARwJARvXAAHoAAB2AAEgARzjAACeAR5BAR4JAR3XAADiAABKAAA4AABcAAAaAShNASIJAR_ZAACEASBhAABsASHBASEDAAF4ASGjAACeAABIAAFwASKjAACeASgDASXBASOZAACqASUHASRXAADQASThAAF0AABKASWhAAF0AABqASfHASaXAADQASehASdZAABOAAFyAAFwAAF2AABIASxhASkjAACeASwDASnBAAF0ASvHASqZAABOASuJAStXAAHoAAFyAAAKAAAaAABIAS_BAS0jAACeAS-DAS3ZAACqAS9HAS8JAS7XAADeAABKAAA4AAAaAABIAAFwAUQNATfZATEJAACEATQFATHBAAAyATJhAABOATPHATOjATNDAACWAAECAABwAABqATenATThAAA6ATdHATWXAABQATcDATbBATajAABCAABwAAFwAAAeAABqAAFKAT_XATiHAADQAT-jATxFATmDAACWATsBATphAACKATrJAAAKAABqATwJATvhAABsAAECAAAMAT5BAT4DAT1JAAGwAT3hAABcAABqAAAeAT9JAT8hAABsAAFwAAF2AABwAUPhAUIFAUDBAACKAUHjAUGDAACWAAAkAABwAUODAUNjAUMBAABcAAFyAABwAAAeAABKAVEjAUrFAUeBAUVZAAAyAUXhAACKAUdHAUcJAUbXAADiAABKAAA4AAAaAUgDAACWAUqhAUpHAUkZAABOAUoJAUnXAAHoAAAkAABoAAAaAAECAVDDAU4BAUvhAABcAU3HAU2JAUzXAADgAU1ZAAE6AABKAAA4AAAaAVChAVBHAU8ZAABOAVAJAU_XAAHoAAFyAAAKAAAaAAFwAAAeAABwAZpnAVIVAAAYAYgHAWNNAVMPAAASAVOfAABgAVqFAVVBAVSJAAAKAVUZAAA0AAByAVbDAVYjAAB-AVaRAADKAABwAVdXAAEKAVlZAVghAAA6AVkRAVjjAACeAABcAAECAVpRAVojAACeAAB2AAAkAWAZAVtJAACGAV3RAV0BAVxDAADaAVzjAACeAABIAV2hAAA6AAFwAV_DAV6hAAA6AV-BAV9jAABCAABwAAFwAAAeAWCXAAEKAWMhAWLBAWIDAWHJAABsAAByAWKJAABsAAByAAFyAABKAXfFAWmDAWRRAADKAWTjAAB-AWhJAWcfAWXBAAGmAWZXAAB4AWbPAABuAAA-AWgXAWfPAADEAABwAAGKAWlhAWkZAAA6AAByAABAAW2BAWxJAWqhAACKAWsfAAGmAWuXAADiAWwPAADCAAA-AWzhAACKAW1ZAAA0AAByAXMXAXDJAW6hAAC6AW8fAAB4AW-PAADEAXCRAXBjAACeAABcAAECAXFPAADEAXLRAXIfAAB4AXKjAACeAAEgAABoAXePAXPfAABuAXZRAXWhAXTJAAG2AXVZAAA6AAByAXYjAACeAABcAXdZAXchAAA6AAGYAACoAAA-AX_XAX2JAXjZAAAcAXlPAADEAX1BAXuDAXpRAADeAXrfAAB4AXtjAADgAABwAXwfAAB4AX0RAXzjAACeAABIAAAeAAAuAX-ZAX5PAADEAX7fAAB4AX9hAAA6AAA4AAByAYVZAYGfAYDJAADUAYFPAABuAAA-AYIhAAA6AYUBAYPjAYMDAABCAYORAACeAAAeAYTDAYSRAADaAAGKAAGWAAGMAYfPAYYfAABuAYeBAYdJAYchAAG2AABKAAByAAAuAAA-AZoXAYjPAADEAZJFAYsDAYnjAAB-AYpRAADKAYrfAAB4AABwAY2BAYvhAACKAYxfAAB4AY1JAY0NAAAKAAAaAABqAY4fAAB4AZCRAY7jAACeAZBJAZAZAY_NAACGAAAaAAC2AABeAZIJAZHNAZGZAACGAAFWAAAaAAAMAZLfAAB4AZnNAZaJAZPhAABsAZZBAZWjAZTDAAGwAZVRAACeAAAeAZYZAACGAABMAAFwAZmhAZlBAZgDAZfZAAA6AAByAZkRAZjZAAA6AAByAAAeAAF2AABqAAAaAAAqAZzHAZyNAZtPAAASAZvfAABgAZxVAAAYAAFKAAAEAZ5fAZ2PAABuAZ4VAAAYAAIGAAEYAk8bAdLfAZ-XAAB0AbuZAazNAaCJAACEAaEhAABOAagBAaHFAAAyAaNVAaKPAAEEAaMHAABgAABSAaXjAaQDAAE6AaSHAABgAaWPAaVRAABwAAAeAABSAafDAaeRAabHAABgAadPAAE4AABSAACwAAGCAaiHAABgAayPAalVAAEEAaxFAasDAapRAAE2AarjAACWAACwAawRAavjAABwAABcAAC-AADuAABSAbtVAa2PAAEEAbQBAa5FAAAyAbFDAa8RAAFGAa-jAAE6AbAhAABOAbEHAbDJAAFAAACwAABSAbPRAbIjAAE-AbKhAABOAbOHAbNJAAFAAABEAABSAAFCAbShAABOAbijAbVRAAE-AbdFAbYDAACWAbcHAbbJAAFAAAC-AABSAbhHAbgJAAFAAAAKAABSAbmJAblHAAFAAABSAbsDAbrRAbqFAAAeAAAKAACwAABcAAAoAcaPAbxVAAEEAcZNAb0HAABgAcYJAcHFAb-DAb5jAACWAb7RAAE2Ab9hAABsAAEkAcABAAAKAcGRAcDhAABsAcFjAABwAABcAADmAcXBAcQDAcLjAAGwAcNRAAGGAcPhAABsAAEkAcWRAcTjAABwAcVhAABsAAHiAAAeAAHcAAAcAAAoAdKHAcdNAABgAdJJAc0FAchBAAGmAcpjAckDAACWAcoRAcnVAAE-AAAoAAAkAcxRAcwVActDAAAeAcvhAABqAABcAAAoAczhAABqAABaAdIBAc_DAc4jAABeAc8RAc7VAAIKAAAoAc-hAABqAABaAdHRAdGVAdDjAAE-AdFhAABqAAGoAAAoAAFCAAG0AABYAABSAgpNAekJAdPZAACEAdVHAdSXAADQAdUhAABsAABKAd_jAdmDAdZBAAGwAdbFAACWAdjVAdehAABsAdiPAdhXAAAmAABKAABSAdlhAABsAAG-AdwRAdpVAAE-AdvPAdsXAACQAduhAABsAABKAABSAdyhAABsAd-BAd1FAAAKAd9nAd8PAd7VAd6XAAAmAABKAAAeAABSAAH8AAGIAejRAeChAABsAeQVAeJDAeIPAeHXAAAmAABKAABSAePBAeOPAeNXAAAmAABKAABSAABcAeaFAeZPAeYXAeVDAABkAeXBAAAKAABcAABKAABSAeiBAehDAegPAefXAAG8AABKAABSAAH-AAG-AADkAgAHAenXAADQAfXZAfEBAerFAAAyAe5DAe0RAevPAAFEAexVAAFGAezhAABOAAC4Ae2hAABOAe4jAAE6AACwAe7hAABOAfDPAe-VAAAaAfCjAfBRAADyAAAeAAGCAAC4AfGhAABOAfWPAfJVAAAaAfVFAfQjAfNDAACWAfPRAADyAAC-AfURAfTDAAAOAABcAACwAADuAAC4Af_PAfsjAfbRAADyAfrhAfkBAffFAACKAfhDAABcAfjVAAAaAAAeAfqDAfnFAACWAfpVAAAaAADuAAC-AABKAf-hAf9RAf2DAfxBAADqAfzFAAAOAf1VAAAaAADuAf8BAf5FAACKAf7VAAAaAAD0AAB2AADwAABKAABYAgohAgDZAABOAgnPAgmXAgHVAAAmAgXFAgQRAgLDAABkAgNBAACKAgPjAACQAABeAgWjAgTBAACKAgVDAACWAAC-AADkAgfRAgeBAgbDAACUAgdjAACQAAH-AADuAglDAgkBAgjjAABcAADkAADuAAAeAAAcAABSAABqAk7VAjGPAhlRAguXAAAmAhKZAg9BAgyDAAFGAg0FAAAyAg2jAAE-Ag8HAg5JAAAsAg7hAABOAABEAABUAg_hAABOAhBjAAE-AhFFAhEDAAAeAABcAhJHAhIJAAAsAAAKAAB6AhMjAAE-AhYDAhXhAhQBAAGeAhSFAAAeAhWHAhVJAAGcAAAKAAGEAABKAhkBAhdFAhchAACKAABKAhjHAhiJAhhhAAGcAABKAAGgAABUAAB2AiTFAhuBAhpZAAAyAhrXAAAmAhthAACKAABKAiCjAhxDAACWAh7HAh6JAh1XAAAmAh3ZAAAsAh5hAAGcAABKAAC-Ah9XAAAmAiBZAiAhAABOAAGIAADmAiSHAiLJAiGXAAAmAiIZAAAsAiKhAAGcAABKAiNXAAAmAiRZAiQhAABOAACwAADwAADkAivHAicJAiXXAAAmAiZZAAAsAibhAAGcAABKAiuDAifXAAAmAinhAiiZAABOAimjAilBAABcAAAKAADwAitjAisBAirZAAE6AABKAAAKAACwAAFCAjFDAi8hAi7nAi0ZAAA6Ai2XAAAmAi6BAi5jAABcAADkAAGEAAEQAjEBAjDjAjAXAAAmAjCZAAE6AABKAADkAAB6AAFCAkGRAjnBAjQZAjLDAAFGAjNFAAAyAjPjAAE-AAGOAjahAjTDAAGeAjZnAjWFAACKAjYjAAE-AAGOAAGuAjmHAjlJAjkXAjfDAAGyAjhFAADiAjjjAAE-AAGOAABKAAC4AABSAj3FAjqjAAE-AjsDAAAeAj2JAj1hAj0HAjxXAAHoAjzZAABOAAB2AABSAABcAAGiAkFhAkEnAj7ZAAA6Aj9jAAE-AkDXAkCHAkBJAAC6AAAKAABSAAG0AAGuAAFIAk6jAkhFAkUBAkLZAAAyAkNhAACKAkTHAkSJAkRXAADiAABKAAC4AABSAkWDAACWAkghAkfHAkaZAABOAkeJAkdXAAHoAAAkAAC-AABSAAECAk5DAkuBAklhAABcAktHAksJAkpXAADgAkrZAAE6AABKAAC4AABSAk4hAkxZAABOAk3HAk2JAk1XAAHoAAG0AAAKAABSAAFIAAFCAABwAAAoAqCnAohHAl-NAlBfAABgAlJJAlEXAAEKAlGhAABsAlIZAACGAABKAl5PAliRAlNjAADyAlhZAlYBAlRDAAFOAlTFAAA0AlVVAAAaAlXhAAA6AAGCAlaVAAAaAlgFAldDAAAOAlfhAAA6AABcAADuAAByAl4ZAltFAlmBAAA0AlsDAlpjAAB-AlrXAAEKAAD-AAC-AlvVAAAaAl3DAl2BAlzjAABCAl1XAAEKAAD-AADuAAAeAAByAl9ZAl8hAAA6AAC4AAByAogVAnNPAmCfAAEEAmuZAmZFAmGBAAA0AmOjAmJDAAB-AmLRAAE-AmNJAAAsAAC-AmQJAAAsAmWRAmTDAAAeAmVhAAA6AABcAmYhAAA6AACwAmbJAAAsAmlRAmejAAE-AmkBAmhDAAFMAmjXAAAmAAGWAAAKAmtDAmsBAmpjAABCAmrXAAAmAAD-AAAKAAFCAnGRAmxjAAE-Am9FAm4BAm1hAACKAm3JAAF2AAByAm6XAAAmAm8DAAAeAAB2Am_XAAAmAnFBAnEDAnDJAAAMAAByAAGWAAAuAnMJAnJhAAGcAnLXAAAmAABKAAByAoJZAnQhAAA6AnufAnTJAADUAnhjAnWRAAE-AncDAnZFAAB-AnbBAABCAAAKAngBAnfFAAA0AAFCAAC-AnpBAnkFAAA0AnoDAnnRAAFMAACwAABEAntDAnsXAAB4AAA8AABcAn8jAnxRAAE-An3DAn0FAAB-An2BAABCAAFIAn7BAn6FAAA0AAFCAAECAoIRAoDFAoABAAA0AoCDAAAeAABcAoHBAoGDAAFMAAGOAAFIAABwAofXAoMfAAB4AoehAobBAoQFAACKAoWjAoTRAAE-AoVDAABcAAFCAoaDAoZJAAC6AAByAAGOAodJAAC6AAByAAEsAAA8AAAoAqBPAooVAolfAAEEAonXAAAmAAAqApMZApLXAoshAAA6AoufAAB4Ao-jAo3FAoyDAAB-Ao0BAAA0Ao2RAACAAAGIAo9BAo6DAABCAo8RAACAAAAeAAG-ApKRApFFApCBAAA0ApEDAABkAABcApJBApIDAAAkAAH-AAG-AADkAAAqAqAXAppFApcDApRjAAB-ApTRAABkApbhApaNApXBAACKApZJAABsAAByAAAoAAEiApiBApfhAACKAphfAAB4AABMApoRAplfAAB4ApnjAACAAAC2AACqAp_BApsfAAB4Ap2jAp1JAp0NApxDAAGwApzRAACAAAAeAAAoAAByAp-RAp9JAp8DAp7hAACSAABMAAH-AAByAADkAAAwAAAqAABSAqSVAqLPAqKNAqHHAAAaAqJfAAEEAAEYAAAEAqRfAqQHAqPNAABgAAAEAABSAAIgAABGBBRbA2MLAvBTAqYNAAACAqaVAAAWAsePAqdHAABSArjfAqgXAAA8ArCZAqjnAAIgAqxBAqmFAAAyAqsDAqpRAACqAqrjAAFeAAHAAqwjAqvRAABwAAAeAAB-AqzhAAEsArBFAq8jAq3DAAFcAq5JAAByAq7RAABwAABoArADAq_RAAEuAAHAAABcAACMAriJArTRArGjAABwArMDArJBAAC-ArLFAAEuAAGEArOhAAC4ArSFArRBAAAAAABcAAGqArVhAAC4ArhjArcBArZDAAGiArbFAAAAAAAeArgFArfDAAFcAAFoAAGEAAFgAAAcArtJArmZAAByAroXAAA8ArshArrnAAHEAAEQAABKAsJFAr8RAr5ZAryBAAAyAr0DAAEuAr4jAr3hAAEiAABqAABeAr7XAAA8AAAcAsIjAsDBAsAZAAAyAsCXAAA8AAAcAsHDAsGnAAB-AAEQAABoAABWAsdBAsUjAsThAsSnAsPRAAHKAsRDAABcAAAeAAEQAABqAscDAsbRAsYXAAA8AsaZAACqAAAcAABWAABUAAAKAvAHAt3fAsinAAEYAtIZAsxBAsmFAAAyAssRAspDAACqAsrjAADkAAB-AswjAsvDAAC2AAAeAAHAAszhAABMAs_jAs-FAs3XAAAqAs5DAAH0As7JAAByAs9RAADkAABoAACMAtBJAAByAtHDAtGFAtFRAAEuAABAAAAKAABcAteRAtLXAAAqAtdJAtUBAtPDAAC-AtRFAAAAAtTjAADkAAB-AtcFAtXjAADkAtZDAAEuAtbhAABqAABcAAFyAAEIAtsFAtrjAtiDAAH0AtoBAtlJAAAAAtnXAAAqAAEIAtqXAAAqAAAkAAHAAt2DAtvXAAAqAt1BAt0jAtzJAABeAAEIAAHAAAFyAAAeAuRJAt6ZAAByAt8XAAAqAuCRAuBhAuAnAAHEAAFKAABKAuQjAuJBAuInAuHhAAHEAABKAAFKAuPFAuODAuNnAAB-AAFKAAAkAAFyAABwAunFAukZAuVBAAAyAudRAuYDAAEuAucjAubhAAEiAAA4AAEgAujjAuiDAuhhAABmAAA4AABoAABwAumXAAAqAAEIAu1DAu0hAuzBAusjAABcAuyRAuvZAACqAuxXAAAqAAEIAABwAAAKAAA4Au_jAu-RAu9hAu6ZAAEiAu8XAAAqAAEIAAA4AAAeAABIAAAaA0NnAvENAAACAwwfAvHHAAEYAvJXAAB4AwHZAvuBAvNFAAAyAvdDAvUVAvRRAACmAvTjAABCAACeAvWjAABCAvYJAAByAvcPAvbRAADOAACeAAAaAvlVAvgPAAFKAviJAAByAvkhAAA6AAG2AvtRAvoJAAByAvsPAvrjAABwAAD6AAAaAAAeAvwJAAByAwEPAvzVAAFKAv9RAv8FAv3DAADMAv5hAAA6Av7jAABwAABcAAAKAwDDAwCjAwBFAAB-AAAKAACeAABoAwGhAAA6AAG2AwrPAwqJAwLVAAFKAwdRAwUBAwPDAAIWAwRFAAAAAwTjAABwAAD6AwcFAwXDAADMAwZhAAHEAwbjAABwAABcAAGEAwpjAwkBAwhDAAIUAwjFAAAAAAAeAwoDAwnFAAB-AAGEAAFoAACeAAAcAwvJAwuhAAHEAABiAAAcA0MPAyTHAw0VAAFQAxmFAxJBAw4ZAAAyAxARAw7DAAFSAw9XAAAqAw_hAACMAABKAxCJAAAAAxIjAxFhAACMAxHXAAAqAABKAACeAxZRAxMDAAFSAxOXAAAqAxWhAxRJAAHEAxTZAAA6AxVjAAEUAAB2AxYjAAEUAABcAxhhAxcJAAHEAxgDAxfjAAB-AACeAABoAxlDAxkjAAB-AACeAAF0Ax8RAxpXAAAqAxzZAxsJAAByAxyBAxvDAAFWAxxjAAEUAAD6AAAKAx1jAAEUAx7DAx6BAx5hAAISAABKAAD2AAD6AyGJAx_ZAAByAyBXAAAqAyFDAyEhAAHEAABKAAAeAySDAyRjAyQBAyLZAABCAyNXAAAqAyPhAABcAABKAAAKAACeAAAeAzVBAyqZAyXFAAAyAyjDAygRAybVAACmAydhAAA6AyfJAAByAABqAyijAABCAACeAypjAymJAAByAyohAAA6AABqAABUAzQXAytVAAAmAy_jAy2DAyxFAAB-AyzJAAIUAy1hAABcAABqAy8FAy5JAAAAAy7hAACMAABqAy-RAACAAAAeAzPRAzIDAzDFAABkAzFJAAImAzHhAACSAABqAzOFAzLJAAAAAzNhAACMAABqAABUAABWAzUJAzThAAHEAABKAAAcAzthAzYJAAHEAzqXAzhRAzcjAACAAzgDAzfFAABkAAAKAABeAzjVAAAmAzpDAzojAznFAAB-AAAKAABWAABoAzsZAAA6AAAcA0BDA0AFAz3XAzyRAABkAz0VAAAmAz2jAAB-AABWAz5jAAB-Az_RAz-JAz9ZAAByAABKAABqAACeAAB6A0LjA0KRA0FXAACAA0JZA0IJAAByAABqAABKAAF0AABcAABuA0PNAAACA07HA06VA0TPAAFQA05fA0yZA0jBA0YFAAAyA0eDA0bRAAFGA0djAAC2AACeA0ijA0hRAAHyAAFsAAB-A0lhAABMA0xFA0sjA0pDAAH0A0rRAAHyAAF0A0wDA0vRAAAeAACeAABcAACMA00XAAAqA04JA03hAABqAABiAAIkAABuAACIA2LPA2KVA2JfA1cZA1NBA1GDA1DjAAFYA1FRAAFGAACeA1IFAAAyA1MjA1LRAABwAAFsAAB-A1PhAAE0A1bFA1WDA1TRAAAeA1VjAABIAACeA1ajA1ZRAABwAAF0AABcAACMA14FA1rRA1gDAAAeA1iXAAAmA1qJA1lBAAAAA1nhAAFuA1pjAABwAABcAAAcA13jA1uDAABIA10BA1xJAAAAA1zXAAAmAAAcA12XAAAmAAFqAACeA16XAAAmA2IBA2DDA2CJA1_RAAFmA2BjAAFkAACeAAAcA2HjA2GRAABwAAFsAAB-AAGEAAEQAACIAAAUA8-TA6znA2QVAAAWA4gfA2TXAAB4A3HZA2aNA2XJAACEA2ZhAAA6AAEGA2wFA2dBAAAyA2fPAAIgA2pjA2ihAAA6A2kDAAB-A2oHA2nJAADUAAEGAAAaA2vRA2shAAA6A2uDAAEuAABcAAHUA2yPAAIgA2-jA21RAAHKA29DA24BAABCA28JA27HAADUAAAaAAAKAAAeA3GDA3FHA3CJAADUA3EhAAA6AAEGAAAaAAHSA3zHA3KNAAEQA3wJA3fRA3OPAAIgA3YFA3RBAAIYA3TDAAEuA3VhAABqA3XjAAHKAABcA3ajAAHKA3eDA3dBAAIcAAFyAAHSA3vjA3oDA3jBAABeA3lFAAB-A3nPAAIgAAFyA3uFA3rBAAIYA3tPAAIgAAAkAAAeAAHUA3yPAAIgAAEIA31PAAIgA4LRA4KJA4BFA36DAAEuA4AhA39BAACMA3_jAAHKAAHeAAHkA4DjAAHKA4JDA4IBA4HNAAF4AAAaAAFyAAHuAAAcA4fjA4WDA4VJA4QFAAB-A4UBA4TNAAHMAAAaAAFyAAAcA4eBA4dFA4cJA4bNAAAKAAAaAAAcAAAeAAAkAAEWA5cNA5bHA4kXAABQA42ZA4nJAACEA4zBA4qFAAAyA4wDA4tRAACqA4vhAAA6AAEGA4yhAAA6AAEGA41hAAA6AAEGA5aJA5JRA5ADA47BAAF4A49FAAEuA4_PAAAQAAFyA5CjAAHKA5IBA5FFAAAKA5HPAAAQAABIAAB2A5LPAAAQA5TBA5SjA5PDAAHMA5RFAAAKAAAeAABwA5ZDA5YFA5XjAAB-AABwAAFyAAAkAADsAADSA6yPA6LRA5gXAAA8A54ZA5tFA5kBAAAyA5mjAAHKA5oDAAEuA5sJA5rHAAE8AADSAACiA5vjAAHKA53DA52HA5zJAAE8A51BAACqAAAKAADSAAHSA6KHA6JJA58jAAHKA6CDA5_BAAAMA6BFAAEuAAHQA6IBA6HFA6GhAACMAABKAAHSAAB2AADsAADSA6xjA6gZA6XFA6QBAAAyA6ShAAA6A6WHA6VJAAE8AAEGAADSA6fHA6aJAAE8A6eBA6dDAABCAAAeAAAKAADSA6iXAAA8A6wHA6rBA6qhA6nDAABcA6pFAACMAAAeAABKA6vDA6uFAAB-AAHQAAHWAADSAAHUAAF8A89NA78HA63XAADQA7PZA66JAACEA7GBA69FAAAyA6_VAAAWA7BPAAAQA7FfA7EhAAEwAAEGAAFKA7OhA7JfAAEwA7LPAAAQA7NVAAAWAAFKAAEGA7RPAAAQA75fA72JA7lRA7WjAAIaA7eFA7ZBAAAKA7bDAAEuA7dhAABqAABcA7kDA7hBAAF4A7jVAAAWAAFyAAB-A7nhAABqA71jA7wBA7rDAABeA7tFAAAKA7vVAAAWAAAeA70FA7zDAABUAAAkAACMAABaA74VAAAWAAHqA77VAAAWAAFKA8kJA7_ZAACEA8BVAAAWA8jPA8ifA8TRA8KDA8HhAAHaA8JXAAA8AAHkA8MjAABwA8OhAAHaA8SBA8RFAAAKAAB-AABcA8dFA8cjA8XDAAFcA8ZXAAA8A8bhAAHaAAHkAAHAA8fhAAHaA8hXAAA8AAHkAADSAAHIA88fA85PA8oXAAA8A84ZA81BA8sFAAAyA8yDA8vVAAAWA8xhAAEsAAEGA80hAAEsAAEGA83hAAEsAAEGAAAcA87VAAAWAAHIAADSAAAIBAGnA-bfA9CXAAB4A9iZA9ZJA9GNAACEA9YVA9JPAAFKA9VBA9MFAAAyA9SDA9PRAACmA9RHAADUAABSA9UHAADUAABSA9XHAADUAABSAAAoA9fBA9cFAAAyA9ehAAA6AAEGA9hhAAA6AAEGA9wHA9pPA9mVAAFKA9oNAAEQAAAoA9vJA9sNAAEQA9uhAABqAABiAABYA-aPA-HjA90VAAFKA9-FA93DAAB-A95RAABwA99BA98hAACMAAHkAADmA-GBA-FhA-CDAABcA-ERAABwAAAeAAHkAAHcA-ZhA-KVAAFKA-SBA-NFAACMA-RDA-QRAAECAACeAAD6A-YDA-XFA-WRAADMAACeAAHcAAHeAAHkAABSBAFPBAEHA-jXA-gNAABQA-iVAAAmAAAoA-9ZA-qJA-nNAACEA-pVAAAsAAAoA-6BA-tFAAAyA-3DA-0RA-xVAACmA-zNAAFEAAAoA-2jAABCAACeA-5hAAA6AAEGA-8hAAA6AAEGBADJA_iBA_FFA_CNAAAKA_EVAAF2AAAoA_TRA_IDAAAMA_OVA_LjAAHAA_NNAAAaAAHSA_SjA_RhAAD4AABKAAD6A_bNA_ajA_XDAAHMA_ZVAAAaAAAeAACeA_hDA_gjA_fhAABcAABKAACeAAFCA_6DA_xVA_qjA_nFAAB-A_pNAAAaAAHQA_sNAAAaA_wFA_vRAAAeAACeAAHQA_5FA_0jAAB-A_4NA_3RAAAOAACeAAAoAAD2BACRBABjA_-VAAHABAAhAAD4AABKAAB2AAD8AADsAADSAABuBBQNBAjHBAWJBALZAACEBANXAADQBAVVBAQPAAAaBAUfBAThAABqAABiAABuAACIBAiVBAZXAADQBAbPAAAaBAhfBAghBAfZAAEwAABYAAEGAABuAACIBBDJBBCVBAnZAACEBBBPBBAfBA7RBAyDBAtFAAAeBAvBAABoBAxhAAA4AACMBA0jAABwBA2hAAA4BA6BBA5FAAAKAAB-AABcBA9hAAA4BA_XAAAmAAHkAADSAABSAACIBBPfBBOPBBNVBBMhBBJZAAE0BBLXAAAmAAAcAAEGAACIAABSAADSAAAIBJNnBE8fBBVXAAB4BDPZBC0HBBZJAADUBBbNAAEQBCXjBB4BBBfDAABCBBpVBBihAAA6BBkPAAFKBBoLBBnTAAH6AAA8AAEGBBrFAAA0BBzLBByRBBvPAABwBBxTAADkAAA8AAAeBB3PBB2RAABwAAAeAAA-BCCVBB7PAAFKBCBTBB-LAAH6BCAhAAA6AAEGAAA8BCOLBCNFBCGDAAB-BCMRBCJPAABwBCLTAADkAAA8AABoAAAKBCWFBCRDAAB-BCVRBCUPAABwAAA-AABoAAAKBCZhAAA6BCzLBCuRBCpDBCiBBCfPAADOBChTAADcAAA8BCoFBClPAADMBCnTAAH8AAA8AAAKBCtFBCsBAAA0AABcAABEBCyPBCxVAAFKAABAAACQAAEGBDCPBC3hAAA6BDBJBC6VAAFKBC8NAACGBDATBC_LAADIAAAqAADGAAHoBDOLBDNTBDKJBDHVAAHCBDJNAACGAAAaBDMhAAA6AAHoAAA8AAAqBDrHBDePBDTVAAFKBDdhBDWJAABqBDYNAAEQBDcLBDbTAABSAACaAAByAABOBDqhBDhJAABqBDjNAAEQBDpLBDoTBDnVAAH6AAEIAAA8AAByAABOBERPBEQLBEPhBDwVAAFKBD0TBDzJAAC4AAAcBECBBD3FAACMBD9DBD6jAABcBD8RAAECAACeBEBRBEAjAABwAAD6AAAeBEOFBEJDBEGRAADMBEIjAAB-AACeBENRBEMjAABwAAE6AACqAAAwAABOAAAqBE7LBE6TBE5JBEYVBEXhAAHGAABOBEoRBEnNBEcjAAEcBEiBBEfFAAAKBEhDAAC-AAHwBEmDBElFAAFCAAFyAAE6AAAaBEyDBExjBEsFAAB-BEwBBEvNAAHMAAAaAAFyAACQBE4BBE3FBE2hAACMAABOAAAeAAAkAAAcAAA8AAAqBHAZBG_XBGkPBF9HBFCJAAAcBFENAAEKBFeBBFHFAAA0BFTRBFKDAAAkBFMjAACABFSLBFPTAABSBFRVAAAmAAD6AAHSBFVVAAAmBFZjBFYDAABCAAAeBFdLBFcTAABSAACeAAHUBFojBFhRAACABFjVAAAmBFnDBFmFAAB-AAAKAABoBF0LBFrTAABSBFthAAA6BFzDBFyRBFxFAABkAAAKAACeAABcBF8DBF3VAAAmBF7RBF6FAABkAAAKAAHUAACiBF_hAAA6BGjJBGCNAACGBGEVAAAmBGiLBGTBBGIFAAA0BGODBGLRAAAkBGNjAABCAABWBGSjBGRRAACAAAAeAABUBGbRBGaFBGXDAABkBGZjAACAAABcAAB6BGhDBGgjBGfFAAB-AAB6AABWAACCAADSAABqBGyHBGnJAAAcBGphAAA6BGrNAAEKBGxLBGwVBGvTAAH2AABuAAA4AAEGBG0hAAA6BG-JBG3NAACGBG9LBG8VBG7TAAHCAABuAAAaAADSAABqAAB0BJMXBH9PBHQHBHFVAAAmBHPhBHIJAAC6BHKNAAEKBHOLBHNTAABSAACaAAByAABOBH8LBH7hBHWTBHVJAACsAAFABHojBHZRAACABHhBBHcDAABcBHeFAACMBHgVAAAmAAAeBHnDBHkFAAB-BHmVAAAmAAAwAACqBHyBBHxRBHsFAACMBHuDAACSBHwVAAAmAAD6AACeBH6DBH1VAAAmBH5RBH4FAABkAAAwAACeAAE6AABOAADSBIhHBIghBIBJAAC6BIDNAAEKBIfVBISBBINjBIIDAABcBIMLBILTAAH2AABuAAByBIRTBIQLAAH2AAByAABuBIaDBIZFBIWRAAAeBIYjAAB-AABwAAAKBIeLBIdTAAH2AABuAAByAAF-AABOBJLJBJKLBJJTBIoVBInhAAHGAABOBI4BBI3NBIsFAAAKBIyjBIvDAAHMBIxRAAEcAAAeBI2DBI1RAAC-AABwAABIAAAaBJIFBJBjBI8DAAB-BJARBI_NAAEcAAAaAAE4BJHDBJGNBJFRAAFCAABwAAAaAAE6AAF6AABuAADSAAFAAAB0BUXLBPyTBN9XBMAZBKBPBJUNAAEMBJWJAABYBJYHAABSBKAfBJtjBJkBBJdDAAB2BJfVAAAmBJhRAABwBJjFAAA0AAAeBJsFBJnDAAB8BJpRAABwBJrVAAAmAABoAAAKBJ3BBJwFAAA0BJ2DBJzRAAAkBJ1VAAAmAAHAAAB-BJ_DBJ-FBJ7RAABkBJ9VAAAmAAHAAAAKAAHMAAEQBKpHBKEVAAH2BKofBKHNAAEKBKJJAAAcBKZjBKSBBKNDAAB2BKPRAADkBKRFAAA0AAAeBKYFBKVDAAB8BKXRAADkAABoAAAKBKhBBKgRBKdDAADmBKfFAAA0AAB-AAHABKnDBKmFBKlRAADoAAHAAAAKAAHMAAFKBLVNBKsJAACGBLSfBK_jBKwRAAEeBK4BBKzDAAB2BK1FAAA0BK3VAAAoAAAeBK-DBK7FAAB8BK9VAAAoAAF2AAAMBLBVAAAoBLLFBLKRBLFBAAA0BLHDAAFCBLJhAABKAABcAAHABLRDBLQBBLPRAAHOAAHAAAF2AAB-BLUVAAAoAAFKBL_fBLqjBLpVBLgDBLbFAAB8BLdBAAB2BLfJAAHCAAAKBLiJAAHCBLkRAAHYBLoBBLnFAAA0AAAOAAAMAAAaBL-VBL1FBLuBAAA0BLwJAAHCBL0DBLzRAAAeAAIMAAHMBL9DBL4JAAHCBL8BBL7RAAFMAAIMAAAKAAB-AAAaAAEQBMuNBMDVAAAoBMFPAAEMBMtfBMIHAAEKBMcFBMTRBMMDAAFCBMOjAAEeBMSBBMRJAAAKAAIIAAE6BMbjBMWDAAB8BMaBBMZJAAAKAAIIAACmAAHABMsBBMljBMgRAAEeBMkDBMjhAABcAABOAAAeBMrDBMqJBMpRAAC-AAHAAAIIAAB-AAC8AAFKBNSHBNRJBMyPAABSBM6BBM1VAAH2BM5fBM4hAABqAABOAAFKBNQFBNFDBM-VAAH2BNEfBNBRAADoBNDhAABqAABOAAFKBNPjBNMRBNJfAADkBNLVAAH2AAFKBNOVAAH2AACmAAE6AAC8AACOBN8JBNZPBNYfBNXhAAC4AABOAAEQBN7fBNqRBNpVBNejAAHYBNkBBNhDAAC-BNjFAADuAAB-BNoDBNnFAAAeAAC8AAE6AAAaBN0DBNzjBNuFAAB8BNyBBNxhAABcAABOAAC8AAIMBN6BBN5FBN4VAADuAAAaAAAOAAIOAAEQAACOBPxfBPEHBOBPAABSBPDVBOiZBOFhAAICBOTBBOMDBOJRAAFMBOLjAAIAAACQBOOFAAA0BOSjBORRAADkAAH4AAB-BOhFBOcDBOXNAAAoBOZRAAAeBObjAAH-AACQBOgjBOfRAADkAACUAABcAACMBOyRBOljAADkBOtBBOshBOpDAAGIBOrFAAG-AAB-AABOBOxDBOwFAAAeAAC8AAE6BPChBO7FBO2BAAG-BO6DBO5jAAH-AACQAAAkBPBDBPABBO_jAABcAACQAAC8AAH4AABOAAA2BPQJBPPNBPIVAAAoBPOPBPLhAAC4BPNZAACGAABOAAA2AABQBPwZBPvNBPaBBPZhBPWPAAEqBPYVAAAoAAA2AAHoBPuFBPlDBPeRAAFCBPiPBPhhAAEqAAHoBPkVAAAoAAA2BPthBPoPAAEqBPsRBPrVAAAoAAA2AAAMAAHoAAIQAABQAAAcAAB0BUWVBR9PBP2XAAAmBR8fBRHRBQeHBP7NAAAaBQPBBQCDBP_JAAAMBQBZAAFMAACOBQIJBQFFAAF2BQHjAABwAAB-BQOZBQLFAAA0BQNjAABwAAB-AACOBQZFBQSjAABwBQUDAAAeBQYJBQXZAAAsAAE6AAHMBQdJBQchAABqAACMAAAKBQ0BBQlDBQihAAECBQkZAAFMAABOBQzNBQsJBQpFAAAKBQrjAABwAAB-BQyZBQvFAAA0BQxjAABwAAB-AAAcAABQBRAFBQ3DAAAeBQ5jAABwBQ_JBQ-NBQ9ZAACGAAE6AABQAAHgBRGJBRFNBREhAAA4AACMAABQAAIQBR7jBReBBRPFBRMhAAFwBROZAAA0AABOBRdDBRWJBRTHAABeBRVNAAEgAABQBRYZAAFaBRcHBRbNAAAaAACOAAAcAAFsBRuHBRpZBRiNAAAaBRkJAAAsBRoDBRnFAABIAAAKAAIiBRtDBRsFAABIAAC8AACqBR2JBR1NBRyhAAA4BR0ZAACGAABOAABQBR6DBR5FAABIAAIQAAEOAACeAAB0BUVfBUUXBTLZBSojBSVHBSENAAEKBSMBBSHDAAB2BSJFAAA0BSLRAAHYAAFsBSOhAABKBSUFBSRDAAB8BSTRAAHYAAF0AACMBSdDBSYFAAB8BSaBAAB2BSchAABKAACMBSfRAAHYBSnFBSiBAAA0BSmJBSlNAACGAAAUAAAMAAFsBTKRBS7HBSsNAAEKBS0FBSvBAAA0BSxDAAAeBSzJAAAcAAHMBS2JAAAcBS6BBS5DAAFMAAB-AAAKBTDDBS-BAAFMBTAhAABKBTCFAAAeAACMBTFhAABKBTJBBTIFAAA0AAB-AABcAACeBTxRBTgHBTPNAAEKBTXFBTWJBTTDAAAeBTVhAABqAABOAACOBTfBBTajAAHYBTeJBTdhAABqAABOAACOAAC8BTwJBTjjAAHYBTrBBTqNBTnDAABoBTpFAAAKAAB-AAAUBTvDBTuFAAAeAAC8AAE6AAE8BUTjBUCDBT7HBT2FAAB8BT6BBT5hAABcAABOAAC8BUBhBT-FAAB8BUABAABcAAC8AABOBUSBBULHBUKFBUHJAADiBUJNAAEKAACOAAFsBURJBUQFBUPNAAAKAAAUAAFsAAE8AACqAACeAAA8AABuAABGBVJHBVINBUtJBUcXAAEKBUsfBUlVBUgPAAAaBUihAABqBUkZAACGAABOBUrTBUohAABqBUqZAACGAABOAABGAAB0BVHhBUwXAAEKBVGfBVBVBU4BBU1PAAAaBU3ZAAEyAAByBU8jBU7ZAAEyAAByBVADBU_ZAAEyAAByAACiBVFTBVEZAAEyAAByAABGAAB0AAEGAAAEBW9fBWOPBWNNBV0JBVPZAACGBVTVBVShAAA4AABOBVzTBVkFBVjhBVcDBVZRAAGUBVbjAABEAAHABVeBAAAKBVijBVhRAABwAACmAAE6AABOBVyBBVxhBVsDBVpRAAECBVrjAABcAAHABVwRBVvjAABwAAB-AAAeAABOAAC8AABGBWMhBV7BBV6XBV5ZAABKAAByAAAqBWLXBWCjBV_VAAAmBWBZAABKAAByBWKDBWFVAAAmBWJTBWIZAABKAAByAABGAACiAAAqAAEGAAAEBW8VBW7NBW0JBWjRBWUZAACGBWiXBWXjAAHYBWdBBWaDAABoBWcFAAAKAAB-BWhDBWgFAAAeAAC8AAE6AAAqBWzjBWmZAACGBWuDBWthBWqFAABEBWsBAABcAAC8AABOBWyBBWxFAAAKAAHsAAFWAAEUBW6hBW5XBW4ZAABKAAByAAAqAAEGAAAEAAHIAADSCDqlBstbBkynBZpLBY4HBXFfAADSBX1PBXIVAAHIBXKNAAAEBXSJBXNhAAEGBXPXAAAqBXRZAAByAABKBXkRBXVjAAEUBXjZBXcDBXZBAAFWBXbFAAHsAAAKBXehAABOBXiFBXhBAAC8AABcAABEAACGBX0ZBXnXAAAqBXzjBXuBBXrDAAE6BXtFAAC8AAAeBXyDBXxFAAB-AAAKAABoAAHYAACGBX3NAAAEBYRJBX6hAAEGBYMBBX9XAAAqBYHjBYADAACiBYGVBYDTAABGBYFZAAByAABKAAAmBYLVBYKZAAByAABKAAAmBYOXAAAqBYQZAAByAABKBY3ZBY0VBYVTAABGBYlFBYYBAAC8BYahAABOBYgDBYdRAAAeBYfjAAB-AABwBYkRBYjjAAHAAABcAAECBYnhAABOBYvDBYuBBYrjAAE6BYtRAACmAABwAAAKBYzRBYyjAAHAAABEAAGUBY2hAABOAAA4AACGBY6NAAAEBZWJBY9hAAEGBZVXBZAfAAB0BZGVBZDTAABGBZFZAAByAAEyBZQBBZNjBZKDAACiBZMZAAByAAEyBZPZAAByAAEyBZUPBZTZAAByAAEyAAAaAAEKBZoXBZZfAAB0BZhVBZcTAABGBZghBZfZAABOAACGAABqBZnPBZmhBZlZAABOAACGAABqAAAaAAEKBePTBZsVAABGBcGPBZvfAABuBZxXAAA8Ba7ZBaWRBZ1jAACeBaHDBZ4BAACqBaAHBZ7JAAE8BZ9FAAFsBZ_NAAAUAAAKBaCFAAFsBaGJBaFNAACOAAEKAADiBaPHBaKhAABOBaOFBaNBAAC8AABcAAB8BaVFBaSBAAC8BaUhAABOAABcAAB8BaoHBaZJAAE8BanjBagBBadDAAE6BafFAAC8AAAeBaiNAAAUBamDBalFAAB-AAAKAABoAAHYBa6NBazFBasBAAC8BayjBavJAACOBaxhAABOAABqAAHYBa1JAACOBa5DBa4hAABOAABqAAAeAAEKBbfjBa-RAACeBbOHBbHDBbGhBbDBAABcBbFFAAB-AAA0AABKBbNBBbMhBbLFAACMAAAeAABKAAFMBbeNBbXFBbWJBbTBAAAKBbVDAAB-AAFMAAAcBbdBBbcDBbbJAAHMAAAcAAAeAAA0AAEKBbzHBbsDBbrRBbkFAAFsBbqBBbnJAAAMBbpNAAAUAACGAAA0AAHYBbyFBbxBBbwhAACMAABKAAB2AAB8BcFNBb-BBb9hBb4FAACMBb8DBb7RAAF0AAHYAAB8AABKBcEDBcDFBcCRAAFsAAHYAAA0AAB2AAEKBeOXBcJfAAB0Bc_RBcMjAACeBcqBBcbHBcUJBcRDAAEOBcTFAAIQAABIBcWNAABQBcahBcZZAABOAACGAAA4BchZBceDAACqBcgFAAC8AABIBcpNBcoJBclDAAIiBcnFAAAKAABIAAAsAAAaBc6FBctDAAFsBc1JBc0ZBcxHAAAcBczNAACOAAAaAAFaBc5HBc4NAABQAAEgAABeBc-hBc9ZAABOAAA0AAFwBdpHBdUBBdJFBdEJAAIQBdGNAABQBdIhAACMAAA4BdTDBdSjBdNJAAHgBdPNAABQBdRZAAE6AACGAABwAAAeBdkDBdXNAABQBdfJBdaZAAAcBdeFBddjAAB-AABwAAA0BdjFBdijAAB-AABwAAAKBdohBdnZAABOAAFMAAECBeNNBd6BBdxFBduJAAAKBdwhAACMAABqBd5jBd4DBd1JAAHMBd3ZAAE6AAAsAAAeAABwBeIDBeDJBd-ZAACOBeCFBeBjAAB-AABwAAA0BeHFBeGjAAB-AABwAAF2BeMJBeLZAACOAAFMAAAMAAAaAAAmBgFXBeSfAAB0BfAHBe1JBeWZAAAcBeYNAABQBeuBBebFAAIQBelDBeehAAHoBekPBehRAAAMBejVAAA2AAAoAAEqBetRBeqPBepVAAA2AAAoBeshAAHoAAEqAAFCBewhAAHoBe0PBezVAAA2AAAoAAEqBe3NAABQBe_VBe6PAAA2Be-hBe9ZAABOAACGAAC4AAAoBgEPBfDVAAA2BflZBfWRBfHhAABOBfPFBfKDAAH4BfMBAAC8BfOjAACQAABcBfVBBfSDAAAkBfUjAACQAAH-AAG-BfkjBfdBBfaDAAE6BfcFAAC8AAAeBffhAABOBfjDBfiFAAB-AAG-AAGIAADkBgDhBf2BBfpFAACMBfvDBfsjAABcBfuRAACUAADkBf1NBf0RBfzjAACQAAH-AAAeAAAoBf-DBf9FBf6jAAB-Bf8RAAH4AADkAAA0BgCRBgBjAACQAAIAAAFMAAICAABSBiDZBhWNBgzHBgKJAACOBguPBgNfAAEQBgfRBgWDBgRBAAIOBgTFAAAOBgVVAAAaAADuBgYjAAIMBgeFBgbBAAC8BgdhAABOAABcAAB8BghVAAAaBgtjBgoBBglDAAE6BgnFAAC8AAAeBgsDBgrFAAB-AADuAAC-AAHYBgwfAAEQBgyhAABOAAC4Bg1JAACOBhVPBhOBBg5FAAC8BhFDBg8jAAE6BhARBg_VAACmAAH2BhEfBhDVAAFKAAH2AADkBhNVBhIfAAFKBhMRBhLhAABOAABqAADoAAH2BhUVBhRfAAFKBhThAABOAABqAAH2AABSBiCVBiBPBhafAAFKBiAHBhtFBheBAAC8BhmjBhhDAAB-BhjJAAIIBhlRAAHAAAC-BhsRBhpDAAAeBhrhAABOAABcAAEeBh3RBhwjAAHABh2DBhzBAACmBh1JAAIIAAAKAAB8Bh_DBh-jBh7BAAE6Bh9JAAIIAAAKAAEeAAFCAAEKAAEMAAAoBkDPBjcHBixNBiIfAAEQBiejBiLVAAAaBiVFBiODAAB-BiUJBiRBAAAKBiTRAAIMAAFMAAHCBidBBicJBiZDAAHMBibRAAIMAAAeAAHCAAA0BigVAAAaBiqDBipJBioRBilBAAAMBinFAAAOAAA0AAHYAAHCBiwFBivBBiuJAAAKAAHCAAB2AAB8BjbJBi2fBi1VAAFKAAAoBjKjBjJVBjAFBi7DAAB-Bi9BAAF2Bi_RAAHAAAHOBjCRAAHABjIBBjHDBjGhAABcAABKAAFCAAA0AAAoBjaRBjTBBjODAAAMBjSFBjRVAAF2AAAoAAB8BjZDBjYFBjXVAAAeAAAoAAA0AAB2AAEeAACGBkCVBjffAAFKBkBNBkAJBjxjBjqBBjlDAAHMBjnFAAAKBjpRAAHAAADoBjsRAAHABjwDBjvFAAB-AAA0AADmBj5BBj0FAAAKBj4DBj3RAABoAADkAAB8Bj_DBj-RBj9FAAAeAAA0AADkAAB2AAAcAAEKAAH2BkxNBkwJBkvHBkIfAAEQBkcjBkTBBkMDAAHMBkOFAAAKBkSRBkRVAAHAAAAmAABkBkbFBkWDAAB-BkaRBkZVAAHAAAAmAAAkAAA0BkmBBkfFAAAKBklDBkkRBkjVAABoAAAmAABwAAB8BkuDBktVBksRBkrFAAAeAAA0AABwAAAmAAB2AABSAABYAAEMBpEfBnBZBk2XAAB0BmGPBljHBk6JAAFABk8LAADSBk-TAABuBlgVBlRBBlCFAAF6BlKjBlFDAAE6BlHNAAAaBlJRAABwAAFCBlQDBlNRAAE4BlPNAAAaAAEcAAB-BlTNAAAaBlfFBlajBlXDAABIBlZRAABwAAC-BleDBldRAAAeAAEcAAHMAAAKBlihAABOAAHGBllhAABOBmFJBmENBlpVAAF-Bl3BBlwDBltLAAByBlvTAABuAAH2BlyFAAAKBl2RBl1jAABwAAB-AAAeBl9jBl6TAABuBl8LAAByAAH2BmDDBmALAAByBmCTAABuAAH2AABcAAEKAAC6Bm0HBmJLAADSBmLhAABOBmxTBmgjBmXBBmQDAAE6BmWVBmTRAACeBmVFAAAwAABkAAAmBmZRAACeBmfFBmeDBmdVAAD6AAAmAACSAACMBmwRBmpBBmkDAACqBmoFBmnVAAAwAAAmAAB-BmvDBmuFBmtVAAAeAAAmAACMAABcAACABmzJAAFAAACsBnAVBm3hAABOBm_JBm-NBm7LAAByBm9TAACaAABSAAEKAAC6AAAmBnDXAAB0BnfPBnSHBnRhBnIJAABqBnQNBnLLAADSBnNVAAAaBnPTAABuAAHCAACGAAA6BneJBndhBncNBnXLAAEGBnZVAAA4BnbTAABuAAH2AAEKAAA6AAAcBoHHBoGhBnjJAABqBoFNBoEVBnnLAADSBn3BBnwRBnrDAACCBntjAABWBnvFAAB6AAB-BnyFAAB6Bn2DBn1jAABcAACAAABkBoDFBn-DBn7jAABUBn9RAAAeAACABoCRBoBjAABWAABCAAAkAAA0AAAmAACGAAA6BpDJBpCNBopBBogjBoVLBoODAACiBoUVBoRRAAHUBoTFAAAKAABkAAAmBofTBoehBoZDAABcBobRAACeBodFAAAKAABkAAA6AABSBooRBonVBokDAABoBomFAAAKAAB-AAAmAACABpBFBo2RBo1VBoyjBovLAAHUBoxTAACeAABSBo0DAAAeAABCAAAmBpADBo_jBo6LAAHSBo-TBo9VAAD6AAAmAABSAACAAAAkAAA0AAEKAAAcBssXBqzZBqYHBpzPBpKLAAAqBpMTAAA8BpOJAAAcBpwVBphRBpYDBpTBAAAkBpVFAAAeBpXhAABOAACMBpajAACQBpgFBpdBAAFyBpfNAAAaAAHMAAB-BpjNAAAaBpvjBpqBBpnDAAE6BppFAAFyAAFCBpuFBptDAAHwAAC-AAAKAAEcBpyhAABOAAHGBp1LAAAqBp3hAABOBqXVBqUTBqHBBp8FAAAwBqCDBp_RAACqBqBjAAE6AABwBqGRBqFjAACeAAB-AADMBqTFBqODBqLRAAAeBqNjAAD6AABwBqSjBqRRAACeAAECAABcAACMBqWJAAAcAAC4AAFKBqmPBqbhAABOBqlJBqkNBqfLAAByBqhTAAA8BqjVAAEIAAH6AAEQAABqBqyVBqphAABOBqxJBqwNBqtLAAByBqvTAACaAABSAAEQAABqAAFKBrPHBrCPBq3LAAAqBq5TAAA8Bq9JBq8hAAHoAAA6BrBVBrANAAAaAACGAAHCBrOhBrFJAAHoBrNVBrMNBrJTAADGBrLLAAAqAADIAACGAAFKAAA6BsrJBsqNBrvjBruhBrVLAAEGBrbRBrYPAACQBraVAABAAAFKBrhDBreFAABEBrgBAABcAAA0BrpBBrkFAAAKBroPBrnTAAA8AAH8AADMBrtPBrsTAAA8AADcAADOAAA6BsPBBsGVBr7LBr0FAAAKBr6DBr3RAABoBr5PAAA-AABwAAB-Br9FAAAKBsFDBsARAABoBsEPBsDTAAA8AADkAABwAAB-BsOPBsJTAAA8BsNLBsMhAAEGAAA6AAH6AAFKBspDBsgVBsfFBsYLBsVPAAA-BsXRAAAeAABwBsaRAAAeBsePBsdTAAA8AADkAABwAAA0BsohBsnPBskLAAEGBsmTAAA8AAH6AAFKAAA6AABCAAEQAADUAAB4B3zLBxCTBt7nBsyNAAAIBtgHBtBJBs2fAADSBs4PAABSBs6VAACIBs8hAAEGBtAZBs_XAAAcAAAmAAE0BtDVAACIBtfZBtGPAABSBtIfAADSBtORBtNhBtMXAAHkAAAmAAA4BtYDBtXjBtWhBtTBAABcBtVFAAB-AAAKAAA4AABwBteFBtdBBtchAACMAAA4AABoAAAeAACEBtuJBtjVAACIBttXBtsPBtnfAABuBtphAAEGBtrZAABYAAEwAAAaAADQBt6ZBt5XBtyVAACIBt4PBt1fAABuBt3hAABiAABqAAAaAADQAACEBvnfBt-PAABuBuAHAADSBviXBvJZBuEJAADsBumBBuPDBuIRAAD8BuKjAAB2BuOVBuNhAABKAAD4AAHABuZVBuSFAAD2BuYjBuVNAAAoBuXRAACeAAAOAAB-BuhjBugNBudFAAHQBufRAACeAAAeAAAaBulFBukNAAHQAAAaAAB-BvEFBu3RBuwNBurDAAFCButjAACeBuvhAABKAABcBuyjAACeBu2DBu1VAAAeAAAaAAHMBvDDBu-VBu7jAAD6Bu9hAABKAAD4BvCjBvBNAAHSAAAaAAHAAAAMBvINBvHVAAAoAAF2AAAKBvdJBvOBBvNhAAEGAAA6BvcFBvTDBvShAAEGAAA6BvXRBvWjAACeAABCBvbVBvaNAAAoAAFEAACmAAAyBvhNBvgVAAAoAAAsAACEBvmNBvlVAAAoAAAmAABQBxBXBwiZBwVHBvsPAABSBwAjBvvhAAHkBv_VBv4BBvzDAAHeBv1FAAHcBv3RAACeAADMBv-FBv7DAAD6Bv9RAACeAAECAACMAAFKBwUVBwLFBwEBAAHcBwGhAAHkBwKDBwJRAAAeAABwAABcBwTDBwSRBwPBAADmBwRhAAHkAACMAABwAAB-AAFKBwdPBwYJAABYBwcNBwbhAABiAABqAAEQBwhVBwgNAAAoAAEQAAFKBwsJBwnBBwmhAAEGAAA6BwrFBwqhAAEGAAA6AAAyBxANBwvVAAAoBw_PBw0BBwzHAABSAADUBw-FBw5DBw4HAABSAADUBw9RBw8HAABSAADUAACmAAAyAAFKAACEAAB4BzOnBxFNAAAIByHHBxgJBxJfAADSBxNPBxMVAAHIAAAWBxfXBxQZAAAcBxUBBxThAAEGAAEsBxeFBxZDBxYhAAEGAAEsBxdVBxchAAEGAAEsAAAWAAAyAAA8ByGZByFVBxkPAAHIBxmfAADSBx2RBxtFBxshBxrXAAHkAAA8AAHaBxvjAAHABx1DBx0XBxzhAAHkAAHaAAA8AAFcByADBx_jBx-hBx7BAABcBx9FAAB-AAAKAAHaAABwByEhByDXAAHkAAA8AAHaAAAWAACEBzNXBy2ZBy1PByOfByNVAAFKAAAWBySJByRVAAHqAAAWBykRByjhByWjAABaBycBByZFAACMBybDAAAkAABUByiDByhFBygVAAAeAAAWAAAKAABeAABqBy0jBytFByoDAAB-BysBByrVAAFyAAAWAAF4ByzBByyDByxhAABcAABqAAEuAAAKAAIaAAAQBzMJBzBBBy6hAAEGBzAfBy_PBy-VAAFKAAAWAAAQAAEwBzLFBzKVBzJPBzGfAAFKBzIhAAEGAAEwAAAQAAAWAAAyAACEAADQB3yVB1jfB0oNBzTPAAF8Bz7RBzWjAAHUBzoZBznXBzaHAADSBzgBBzdDAAHWBzfFAAHQAAB-BzihAABKBzmDBzlFAAAeAACMAABcAAA8BzyFBzrHAADSBzxJBzuBAAAKBzwDAAAeAABCAAE8Bz6BBz5hBz2HAADSBz4JAAEGAAE8AAA6AAAyB0nXB0QZBz_HAADSB0BJAADsB0PjB0KDB0FBAAB2B0HFAAHSB0JhAABKAACMB0OBB0NFAAHQAAEuAAAMAAHKB0cFB0bjB0UDAAHSB0WHAADSB0aJB0ZBAAAKAACqAAE8AAHKB0mBB0ljB0kDB0hJAACiB0jHAADSAAE8AAEuAAHKAAAyAAA8B0qHAADSB1iXB1RZB0uJAADsB1ARB0_PB04BB0zDAAAkB01FAAFyB03jAABwAAB-B06jAABwB0-DB09FAAAeAAAKAAHMAAAQB1KDB1JjB1EBAAB2B1IFB1HPAABIAAAQAAAKAAHKB1QBB1PFB1OPAAFyAAAQAAEuAAF4B1hJB1WBB1VhAAEGAAA6B1gFB1bDB1ahAAEGAAA6B1fRB1ehAAEGAAA6AACqAAAyAACEAABQB3xXB2-ZB2THB2SPB19RB1qjAAEWB10DB1tBAAAkB1vFAAAeB1xJAAAcB1zNAAAaAAAKB12JAAAcB18FB15BAAFyB17NAAAaAAHMAAB-B1_JAAAcB2JFB2IjB2DDAAHuB2FBAAFyB2HNAAAaAAF4AAHKB2RDB2MhAAHkB2QBB2PjAAHeAAHKAACMAAEuAAIgB29NB2YJB2XPAAEIAAIgB2qRB2bjAAHUB2jDB2eFAAAeB2iBB2hPAAAkAAIgAAIYB2pBB2oFB2nPAAFyAAIgAAB-AABeB28PB2zFB2yjB2vDAAHSB2xBAAFyAAIcAAHKB27BB26DB25hB24jAABcAAHKAABqAAEuAAIYAAIgAAEQB3sNB3XFB3WPB3LjB3EDAAHSB3GHAAAaB3KJB3JhAAEGAAA6AADUB3VRB3ODAAAeB3UBB3RJAAAKB3THAAAaAADUAABCAAHKAAIgB3rBB3qPB3hjB3cRAAHUB3ghB3fDAABcAAEuAAA6B3phB3oDB3lHAAAaB3nJAAEGAADUAAB-AAA6AAIgAAAyB3wJB3vhAAEGAAA6AACEAAB4AAAWB-_TB50nB5zNB5IHB35PAAAUB37VAACIB39fAAEQB4rZB4QFB4PXB4CBAAGEB4IDB4FjAAB-B4HRAAFsAABwB4KJAAAcB4ORB4NjAACeAAFkAAFmAAAmB4eRB4TjAACeB4dDB4YBB4XXAAFqAAAmB4cJB4bXAAAcAAAmAAAAAABIB4qDB4pXB4iJAAAcB4oBB4nhB4mjAABcAABwAAFuAAAAAAAmAAAeB47BB46hB4vFAACMB41DB4yjAABcB40RAAF0AABwB45RB44jAACeAABIAAAeAAE0B5DDB5CFB4_jAAB-B5BRAAFsAABwAAAyB5HjB5GRAACeAAFGAAFYB5KVAACIB5yPB5NfAABuB5VZB5UXB5RJAAIkB5ThAABiAABqAAAqB5lBB5khB5ZFAACMB5fjB5cDAABcB5eRAACeAAAeB5jDB5iRAAF0AAHyAAH0AABMB5xFB5sDB5pjAAB-B5rRAAFsAAHyB5wRB5vjAACeAAC2AAFGAAAyAAFQAAACB--NB9TfB54PAABuB7yHB6xBB6ahB6HDB5-jAABcB6ARAAF0B6GXB6DZAABKB6FJAABqAAByAACAB6JFAAB6B6TXB6SjB6NRAACeB6PJAABqB6RZAABKAAByAAB-B6ZRB6YVB6XjAABWAAB-AAAmAABkB6wJB6fXB6eZAAAcAAA6B6pRB6oVB6jDAABoB6ljAABWB6nFAAAKAAB-AAAmB6vjB6sDAABeB6uFAAAKAABkAACAAAHEB7dZB64XB61JAAAcB63hAABKAAHEB7cVB7LjB68RAABWB7EDB6_FAABUB7DJB7ChAABqAACMAAAAB7KFB7JJB7IhAABqAACSAAImAABkB7VDB7QFB7PRAAAeAACAB7UJB7ThAABqAACMAAAAB7bFB7aJB7ZhAABqAABcAAIUAAB-AAAmB7xFB7mDB7hjAABUB7lJB7khAABqAAA6AAByB7qRB7pjAACeAABCB7wVB7vhB7uJAABqAAByAAA6AACmAAAyB9SVB8hFB8MRB8DJB74DAAAeB76jAACeB78BAAAKB8CZB8BXB8AhAABKAABcAAAqAABCB8LZB8KXB8HDAAAeB8JhAABKAAHEAAAqAAByB8gXB8XZB8WjB8RDAAD6B8TBAAD2B8VhAABKAAISAAEUB8fJB8aBAAAKB8eDB8djAAD6AAEUAAFWAAByAAAqB8_BB8wRB8phB8mDAAF0B8ojAACeAAB-B8vJB8sDAABoB8ujAACeAAB-AAHEB8-DB89XB82hB81jAABcAAEUB88JB87ZB86jAAB2AAEUAAA6AAHEAAAqAAFSB9RZB9KRB9JJB9EjAACeB9IhB9HXAABKAAAqAACMAAAAB9QDB9PXB9OhAABKAACMAAAqAAFSAAAyAAFQB-9HB-8XB9_ZB9cPB9ZJAAAcB9bhAABiAAHEB9eJAAAcB9-VB9tRB9ijAACeB9oBB9lDAAFoB9nFAAGEAAB-B9sDB9rFAAAeAAAAAAIUB93BB9wFAAGEB92DB91hB90jAABcAABwAAHEAADMB99DB98FB97jAAD6AABwAAAAAAIWAAFKB-ZBB-YJB-FPB-EhAAG2AAA6B-XVB-ORB-JDAABoB-LjAACeB-NFAAAKAAB-B-QFAAAKB-WDB-VhB-UjAABcAABwAAA6AADMAAFKAAByB-7FB-sDB-lVB-eRAAAeB-kJB-hPAAAaB-jjAAD6AABwAAByB-rPB-qJB-phAAG2AAA6AAByAAFKB-2VB-1jB-0JB-xPAAAaB-zRAACeAADOAAByAABCB-6RB-5jAACeAABCAACmAAAyAAB4AAEYAAACCDpNCDoVCBlPB_EHAAAaCAOfB_1JB_gFB_TDB_KjAABIB_MRAAAeB_OhAAA4B_SZB_RXAAEIAAAqAAEiB_VhAAA4B_XBAAAKB_fjB_aRAABwB_eZB_dXAAEIAAAqAACqAABcB_kZB_jXAAEIAAAqB_0BB_tRB_ojAABwB_qDAABoB_shAAA4AABmB_zDB_wjAAEgB_yhAAA4AAEiAAEuAAAyCANZCAMXCAHRB_6jAABwCACBB_9FAAFyB__DAAAkCABnAAFKAAB-CAEnAAFKCAGhAABKAAHECAJhAABKCALnAAFKAAHEAAAqAAByCBknCA_ZCAqRCAdFCAUDAAAeCAcXCAXBAAFyCAZjAAHACAbJAAEIAABeAAAqCAfjAAHACApDCAkBCAjXAAAkAAAqCAoJCAnXAAEIAAAqAAAAAAH0CA-XCAtJAAEICA3BCAwFAAFyCA2jCA1DCA0hAABcAABqAAEuAADkCA9DCA8FCA7jAAB-AADkAAAAAAC-AAAqCBXBCBWhCBLjCBKJCBFDAABcCBHFAAAKCBJRAABAAAEuAAByCBNFAACMCBVXCBUDCBTJCBSRAABoAADkAAByAAH0AAAqAABMCBjFCBeRCBbjAAHACBdDAAAeAAC2CBiDCBhjAAB-AADkAACqAAAyAAEYCDnHCCifCCZJCB-FCBrBAAAKCB1jCBuDAABUCBwRAABWCB0XCBzZAAAcAACqAAA8CB3hAABqCB5nAAEQCB9RCB8DAAAeAABcAAHKCCMRCCBjAABWCCHBCCEDAABoCCGnAAEQAAB-CCLZCCKXAAAcAAA8AAAyCCQZCCPXAAAcAAA8CCYBCCXDCCUjAABeCCWhAABqAAEiAAEuAAAyCChZCCgXCCdhAABKCCfnAAEQAAHEAAA8AAByCDmXCDFZCCmJAAAcCC2RCC1hCCqjAAFgCCwBCCtFAAGECCvDAAFoAAFcCC0DCCzFAAAeAAAAAAGiAAC4CDEjCC_DCC-hCC7FAAGqCC9BAABcAAAAAAC4CDDBCDCFAAGEAAEuAAC-AABwCDlnCDYBCDXhCDKFAACMCDQjCDNDAABcCDPRAAHAAAEuCDWDCDVJCDURAABoAABwAAByAAFcAAEsCDkFCDfDCDcjAAB-CDeRAAAeAABwCDjRCDijAAHAAAFeAACqAAAyAAIgAAA8AABSAAAWAAACCi6LCUFTCJEbCD_nCDwVAABGCD4PCDzfAAIgCD1HAABSCD3NAAAEAABgCD6NAAAECD-HCD9fAAEYAAEEAAAaCFhHCECPAABSCFcVCE5ZCEGXAAAqCEeFCEJBAAAwCEdfCEUjCENRAADkCEPJAAByCERDAAH-CEThAABMAACSCEWJAAByCEYNAAAoCEcDCEbRAAAeAACAAAGwAAB4CEsDCEnBCEiRAACqCEmfCEljAAC2AACAAAB4CErhCEqfAABMAAB4AACKCE4jCE3RCEwhAAEiCEyNAAAoCE2BCE1JAAByAABsAACKAABkAAB-CE7XAAAqCFbhCFafCFLjCFARAADkCFGFCFDBAAG-CFFDAAH-AAAkCFKBCFJDAABcAABkAAA0CFTFCFOBAAG-CFSDCFRRAAAeAACAAABCCFZDCFYBCFXRAAGIAACAAAA0AAB-AAB4AAA6CFgfCFfXAAAqAAAmAAEECIFNCFkVAAAoCG4PCF9ZCFoXAAA8CF8fCFrhAAEsCFvBCFuJAAByAAC6CF7FCF2jCFzDAAGOCF1JAAByAAC6CF6RCF5DAAFCAABcAAE-AACKAAB4CG3hCGafCGNjCGCRAABwCGIFCGFBAAFICGHDAAGOAAFMCGMBCGLDAABcAAAeAAA0CGZRCGUDCGRBAAECCGTFAAFCAAA0CGYFCGXBAAFIAABCAAB-AAE-CG2JCGpjCGiBCGfDAABcCGhXAAA8AAB4CGoFCGlDAABECGnRAACwAAFMAAA0CG1RCGwDCGtBAAC-CGvFAAFCAAA0CG0FCGzBAAAKAABCAAB-AAE-AADUAAA6CIEfCHZZCHCRCG9JAAByCHBhCHAXAABKAAAmAAGcCHYjCHNFCHMXCHHBAAAuCHJDAAGWCHLJAAByAAAMAAAmCHTBCHSXCHRDAAB2AAAeAAAmCHXhCHWJAAByAAF2AACKAAE-CHvFCHuJCHlRCHeDAAFCCHgBAAAKCHkjCHjXAAD-AAAmAABCCHtjCHoBAAAKCHsDCHrXAAGWAAAmAAFMAAE-AAAsCIDBCH8jCH7JCH2RCH1hAACwAAA6CH6DCH5hAABcAAA6AAAeAAAsCICDCIBRCIAJAAC-AAAsAAE-AAB-AAA0AAEECJDfCI8JCINPCIKZAAByCIMhAAC4AAA6CIlRCIQZAAByCIcFCIbVCIUDAAAeCIWBAADuCIajCIZXAAD-AAEKAABCAAAaCIkBCIfDAAC-CIjjCIiXAAD-AAEKAAB-AAA0CI7jCIoZAAByCIyBCIxVCIsFAADuCIwDCIvhAABcAAA6AAAOAAAaCI6DCI5FCI4VCI3hAAGCAAA6AAAaAAA0AAFOAADyCJCXCJBhCJAZAABKAACGAABsAAEKAABgCQ2fCNZNCJIVAAAoCK-PCJ_RCJMjAABwCJmFCJPDAAFCCJbBCJShAAFICJaZCJVHAABSCJXJAAAKCJZXAAG0AAHoAABOCJlhCJeHAABSCJgJAAC4CJkXCJjZAABKAAE6AADgAABcCJ0BCJzDCJqhAAECCJsHAABSCJyZCJvJAAC-CJxXAAAkAAHoAABOAACWCJ-ZCJ9hCJ4HAABSCJ6JAAC4CJ8XAABKAADiAACKAAAyCKfBCKQFCKDhAAFICKFnAAGuCKPZCKOjCKJXAAG0CKLHAABSCKNJAAAKAAC6AAE-AAA6CKejCKdDCKUJAAGiCKWhAABcCKYHAABSCKcXCKbZAAB2AABOAAHoAAAeAAE-CK3ZCKuhCKjHAABSCKlJAAC4CKnXAABKCKtDCKsFCKrjAAGOAAE-AADiAAGyCK2DCKxnAAGuCK1FCK0jAAGOAAE-AACKAAGeCK9DCK8FCK7jAAGOAAE-AAAyAAFGCMgRCLzFCLYHCLDDAAFCCLNhCLGBAAB6CLIjAADkCLMXCLLZAABKAAE6AAAmCLPnAAEQCLXZCLWXCLTBAAGECLVjAADkAABcAAAmAAA6CLsJCLbDAAFCCLrXCLkhCLfjAACwCLhBAAAKCLjZAABKAAE6CLqZCLnjAADwCLpBAAAKAABcAABOAAAmCLyXCLxZCLwhAABKAAGcAAAsAAAmCMZBCMGjCL3HAADkCL_JCL-XCL7ZAADwCL9hAACwAABOAAAmCMFXCMEZCMDhAABKAAGcAAAsAAAmCMYDCMPHCMOXCMLZAADmCMNhAAGIAABOAAAmCMRJAAC-CMXXCMWZCMVhAABKAAGcAAAsAAAmAACWCMfZCMeXCMdhAABKAACKAAAmAAAyCNYXCM9ZCM8jCMxDCMmBAAB2CMuFCMpHAABUCMrJAAGgCMthAABKAAGcCMwhAABKAACKCMzhAABKCM7BCM6FCM3HAAGECM5JAAAKAAGcAAAeAAGeAAE-CNLBCNKhCNJjCNGFCNDHAAB6CNFJAAAKAAAsCNIDAABcAAAeAAE-AABOCNXDCNWFCNVjCNQHAABUCNUJCNThAABEAABOAAAsAAE-AAAyAAFGAAAmCPfJCOEHCNdhAABqCODZCNgPAABSCNiXAAAcCOCVCNzFCNsRCNnDAAAeCNpBAADuCNrjAADkAABcCNuBAADuCNyDCNxjAAH-AACQAACUCN7RCN2jAADkCN6BCN5DAAC-AACWAACKCOBDCOABCN_jAABeAACQAACKAABkAAAmAABOCPeXCOvZCOIPAABYCOcjCOLhAABKCONRAADwCOVDCOQBAAB2COUFCOTVAAD0AAAaAACKCObBCOaFCOZVAADuAAAaAAAOAADqCOuRCOfhAABKCOnBCOiDAAC-COmFCOlVAADuAAAaAACWCOtFCOsDCOrVAAAeAAAaAABcAACKAADyCPDBCPChCOzPAAC4CPBVCO2FAADuCO8jCO5RAACwCO7DAABcAAAOCPADCO_RAAC-AADyAACWAAAaAABOCPdFCPQDCPPhCPIPAAC4CPOVCPLjAAGCCPNRAAAeAADyAAAaAABOCPWRCPVhCPUjAACwAAE6AABOCPcPCPbVCPahAAC4AABOAAFGAAFEAAAyAADQCQ1ZCQwHCQHjCPkRAADkCQGhCP5VCPwFCPpBAAG-CPrDAAH-CPtPAABSCPvXAABKAAG8CPyPAABSCP0XAABKCP4DCP3BAABcAAAKAABkCQBDCP8BAABcCP-PAABSCQAXAABKAAAmCQDPAABSCQFXAABKAAAmAABsCQhDCQYRCQXhCQMBAAGICQWFCQPnAAH8CQRPAABSCQTVAAAeCQVXAABKAAAmAAAKAABsCQgVCQbPAABSCQfXCQehAABKAABsAACQAAE-CQvBCQuFCQnVCQmhAAG-AABsCQthCQqPAABSCQsXAABKAAAmAABsAACWAAGwCQ0XCQzhAABKAABsAADQAACECUEXCSVZCRqPCQ7HAABSCRpNCQ-JAABYCRUFCRBBAAG0CRLDCRERAAFCCRGVAAAoCRKjCRJhAAGoAABqAAE-CRTjCRQRCRPhAABaAABqCRSVAAAoAAIKAABeCRoBCRhjCRaRCRZhAABaAABqCRcVAAAoCRgDCRfhAABcAABqAAAeCRnDCRkRAAAkCRmVAAAoAAE-AACWAAGmAABgCSUVCRtNAAAoCSTHCRwJAAAcCSCFCRzBAAHcCR7DCR2RAAAeCR6jCR5hAAHiAABsAABwCSBjCSARCR_hAAEkAABsAAGGAAGwCSMDCSLBCSGRAADmCSKhCSJjAABcAABwAABsAAAKCSSjCSRRCSQhAAEkAABsAAE2AACWAABgAAEECTRNCSYVAAAoCTQPCS3BCS2hCSnjCSkJCSfDAABcCShRAACwCSjFAAAKAAAeCSmHAABSAAFACS1RCSuFCSrHAABSCStJAAAKAAFACS0DCSxHAABSCSzJAAC-AAFAAACWAAE-AABOCTPFCTEDCS7RAAFCCTDjCTChCS_HAABSCTBJAABEAAFAAABOAAE-CTORCTNjCTMhCTJHAABSCTLJAACwAAFAAABOAAE6AAFGAAAyAAEECUDJCUChCTnBCTmHCTXPAABSCTlVCTaFAADuCTgDCTdRAAC-CTfjAABcAABwCTkRCTjjAACwAACWAAE2AAEEAABgCUBFCT8VCTzjCTsDAAGCCTuRAACwCTyHCTxPAABSAAE4AABgCT7DCT6HCT3PAABSCT5RAAAeAABwAABgAAE6CUAPCT_HAABSAABgAAEEAAAyAABOAACEAAB0CY7bCUYnCUPHCUKfAAEYCUOPCUNVAAIGAAAYAABuCURNAAAECUXPCUWfCUVVAAFKAAAYAABgAAASCY6VCVjHCUcXAAAqCViPCU9FCU8fCUhNAAAaCUvJCUkhAABqCUmBAAF2CUsDCUpRAAAeCUrZAAByAAA6CUuZAAByAAA6CU7hCUyBAAFwCU2jCU1ZAABMAACGCU6DCU5RAAAeAACeAAGwAABsAAB4CVbDCVSBCVRfCVIRCVDJAAAMCVFNAAAaCVHZAAFWAACGCVQjCVLJAABeCVNZAAC2CVPNAAAaAACGAACeAAB4CVahCVZfCVWJAABqCVYNAAAaAAAKAAB4AACKCVhjCVgRCVffAABwAAB4AADKAAB-AADECX3NCWmFCWHXCVyZCVpPAAA-CVxfCVsBAAAuCVuJAAByCVwhAABKAAG2AABuCWCfCWBhCV2BAAGMCV8jCV5DAAGWCV7RAAGKAADaCWADCV_RAAAeAACeAABCAAA6CWGJCWFPAAA-AABuAADUCWRJCWKZAAByCWQPCWPfCWOhAAA4AAA6AAB4AADECWlZCWkPCWVBAAAuCWdDCWcfCWZRAAAeCWbjAABIAACeAAB4CWjRCWifCWhjAABwAADgAAB4AADeAADEAAAcCXgDCXRBCW8XCWrPAAA-CW7fCWyRCWvZAACoCWxhAAGYAAA6CW2hCW1jAABcAACeCW6JCW5ZAAByAAA6AAG2AABuCXGJCXFPCXARAABoCXEfCXDjAAEgAACeAAB4AADECXQhCXPfCXOPCXLRAAECCXNjAABcAACeAADEAAB4AAC6CXXJCXWhCXVZAAByAAA0AACKCXfhCXefCXdXCXcPAAA-AADCAADiAAGmAACKCX2RCX1jCXoJCXlhAABACXnZAAByAAA6CXufCXrXAAGKCXtPAABwAADECX0BCXzXCXyPAAA-AABuAAB4AAGmAAB-AADKCY5PCY4fCYdFCYIZCYHXCX-hAABKCYABAAFyCYEDCYDJAAByAABsCYGJAAByAABsAAEKCYcJCYTRCYMDAAAeCYShCYPBAAFwCYRjAABwAABCAAA6CYXBCYWhAAFwAAA6CYbDCYajAABIAACeAADaAACGCYzBCYuDCYtXCYmZCYjRAAAkCYljAAB2AACeCYshCYpRAAECCYrjAABcAACeAAA6AAEKCYyjCYxRAABwAADKAAB-CY3JCY2ZAAByAAA0AAAKAABgAAASAAAYCi5VCgYPCdLfCbERCZ1NCZCjAABwCZcFCZFDAAAeCZRBCZIhAAFwCZKHAAAaCZQZCZNJAAAKCZPXAAFyAAHoAABOCZbhCZUHAAAaCZWJAAA4CZaXCZZZAABKAAE6AADgAABcCZqBCZpDCZghAAECCZiHAAAaCZoZCZlJAABoCZnXAAAkAAHoAABOAACWCZ0ZCZzhCZuHAAAaCZwJAAA4CZyXAABKAADiAACKAAAyCanZCaIXCZ5hAABKCaBFCZ8DAAAeCZ-jAABwCaABAAFyAABcCaHBCaEjAABwCaGDAAAkAACWAACKCamHCaLjAABwCaZFCaSBCaPJAAF2CaRhAAFwAABsCaUDAAAeCaYJCaXhAABqAABcAAGwCalDCagBCadJAAAMCafhAAECAABsCakhCajJAABqAAAKAACKAACWAADQCbDJCa4FCarnAAFKCa3hCauHAABqCa2XCaxDAAAeCazBAAFwCa1jAABwAABCAABQAAA6CbCBCbBhCa8HAABqCa-jAABwCbADAAECAACWAABOAAAyAACECcKFCblNCbWhCbJBAAFwCbVjCbMDAABICbUZCbPHAAAaCbRJAAA4CbTXAABKAADeAACqAACeCbkjCbZDAABICbjBCbcHAAAaCbiZCbfJAAAKCbhXAAFyAAHoAABOAAF0AACeCb_JCb-jCbpDAABICbzBCbsHAAF2CbyXCbvhAAFwCbxZAAFyAABOAADQCb9ZCb4HCb3hAABqAAF0Cb8XCb7hAABKAAF0AADQAACqAACeCcJZCcIhCcDBAAFwCcHDCcGjAABIAACeAAF4AABsAACECdKDCc7ZCciNCcPHAAAaCcZhCcYjCcTBAABcCcVJAAA4CcXXAABKAADiAACeCchBCcgjCcdJAAEgCcfXAAB2AAHoAACeAACKCcuhCclXAABKCctHCcsjCcpBAABcCcrJAABqAAAKAACeAADQCc6JCcxnAAFKCc5BCc4jCc1HAABeCc3XAAB2AABQAACeAACKAABsCdJBCdCNCdBjCdAhAABcAABOAACeCdIJCdHhCdGjAABcAACeAABOAACEAAAyAADKCgXXCe2ZCd9RCdmHCdRNAAAaCdTJAAAcCddFCdWDAAAeCdYBAAFyCdcjCdbhAABaAABsAAGwCdlBCdgDAAAkCdkjCdjhAABaAABsAACWAAAKCd8NCdpJAAEICdzFCdsDAAAeCduBAAFyCdyjCdxhAABaAABqAABeCd7BCd2DAAAkCd6jCd5hAABaAABqAACWAAGmAABgCedFCeQNCeBBAAFyCePjCeKDCeFHAAAaCeHJAAEICeJhAAGsAABqCeMHAAAaCeOJAAEIAAIeAACeCecHCeTJAAAcCebjCeWBAAFyCeaDCeZhAAGsAABsAAF4AACeAABgCe1DCeqNCehJAAEICejHAAAaCepBCeojCenhAABcAABqAACeAAGmCe0HCetJAAAcCezhCeyjCexBAABcAAAKAACeAABsAABgAADKCfyNCfZFCfGRCe7HAAAaCfFJCe-DAAAeCfEhCfBBAAAKCfDjAABAAAE6AABOAAFACfOBCfNhCfKJAAAKCfMHAAAaAAFAAABOCfYDCfXjCfWhCfTHAAAaCfVJAABEAAFAAABOAACeAACqCfxBCfqRCfphCfijCffJAABACfhHAAAaAAFACfoDCflHAAAaCfnJAABoAAFAAACWAABOCfwDCfvhCfujAABcAACeAABOAADKAAAyCgWJCgVhCgEFCgDHCf4BAAF2Cf-DCf7jAAEaCf9RAAAeAACeCgCRCgBjAAD4AAE6AACqAABgCgUBCgNDCgMHCgJRAAAMCgLjAABcAACeAABgCgTRCgSjCgRHAAD4AABgAACWAADKAAAyAABOAACEAAB0Ci4XCh3ZCh2fChLHCgyRCgtNCggjAABWCgmBCgjFAAGECglDAAFoAACWCgohAABKCgsFCgrDAAAeAABcAACKCgvJAAAcCgxhAABKAABsChADCg_jCg2BAAB2Cg4hAABKCg-FCg7NAABUCg9JAAAcAABsAACKAACeChKFChDhAABKChJBChGJAAAcChINAAGEAABsAAF0AADKCh1NCheRChPhAABKChdJChSjAAG6ChYFChVBAAAKChXDAAAeAABcChcBChbDAABoAACWAACKAAG2ChsDChrjChiBAAB2ChoFChlJAAGgChnhAABKAAG2ChqhAABKAACKAACeCh0FChvhAABKChzBChyJAAAKAAG2AAF0AADKAAAQAABuCivNCiufCiVFCiUhCiBBCh-HAAB6CiAJAAAKAAE8CiLDCiIjCiFHAABUCiHJAABEAAE8CiKRAAAeAACeCiTRCiSjCiPHAABWCiRJAABAAAE8AAE6AACqAABOCitBCimRCilhCiejCibHAABWCidJAABAAAE8CikDCihHAACCCijJAABoAAE8AACWAABOCisDCirhCiqjAABcAACeAABOAADKAAAyAABuCi3HCi2JCi1fCi0hAABqAABOAABuAACEAAAQAAA8AAAWCt6NCqzHCmcJCkhVCjAPAAAaCjyfCjJXCjEZAAAcCjGnAAEQCjIhAABqAAA6CjZRCjMjAABWCjSBCjPFAAAKCjRDAABoAACWCjUhAABqCjYFCjXDAAAeAABcAACKCjxTCjcnAAEQCjoFCjfhAABqCjnZCjiBAAAKCjmDCjljAABUAACAAACSAAA6CjwDCjrhAABqCjvBCjujAABeAACAAACKAABkAADECkaXCj1ZAAAcCj5bCj4TAADGAABuCkJBCkIhCj9FAAAKCkDDCkAjAABcCkCRAABoAABwCkHRCkGjAABAAACWAAE2AABOCkZFCkSDCkRhCkOjAABECkQRAAAeAABwAABOCkYRCkXjCkWhAABAAABOAAE6AAE4AAAyCkgTCkfbCkenAABGAAB4AAB0AABuClLfCkknAAEQClKTCknhAABqClJZCkqXAAAcClIPCk7jCk0BCkvDAABeCkxFAAAKCkzRAABwAAAeCk6FCk3DAABUCk5RAABwAAGeAACKClHRClCFCk_BAAAKClBDAAAOAABcClGBClFDAAAMAAB-AACKAAE-AAAmAAA6AAAYCmbPCmaTCl3XClQZAAAcCliBClTbAAA8ClhhClWFAAAKClcjClZDAABcClbRAAD4AAAeClgDClfRAAAMAAE-AACWAABOCl2FCltDClmRAAAOClsjClpbAAA8ClrhAABEAABOAAE-Cl1RClwbAAA8Cl0hClzjAAD4AAE6AABOAAFMAAA0CmZbCl6ZAAE8CmMjCmLhCmEBCl_DAABcCmBFAAAKCmDRAAD4AAAeCmGRAAD4CmKDCmJFAABEAAA0AAFMAABKCmUDCmTRCmQBAAAMCmSFAAAOAAA0AAE-CmYFCmXBAAAKAAB2AAB8AAB0AAAYAAEECocVCobZCnYFCmhPAAAaCm9fCmmXCmlhAABKAAEGCmonAAEQCmyRCmxhCmsDAAAeCmuBAAB6CmwjAABWAACiAAEGCm8TCm3BCm2hAAB6AAEGCm7DCm6jAABUAACAAACkAADECnXTCnEbCnBnAABGCnDXAADGAAB4CnWXCnHBAAGECnPDCnOhCnLjAAGqCnNRAAAeAABwAAEGCnVRCnUjCnThAAFgAAEGAACiAAFiAAB0AABuCoaBCn3fCncnAAEQCnkRCnjhCngDAACCCnijAABWAAB-AAEGCnuDCnthCnojAABcCnqPAAAaCnsXAABKAACAAAEGCn2TCnxPAAAaCn1XCn0hAABKAAEGAABkAADKCn5PAAAaCoZTCoOXCoFRCn-bAADGCoEhCoBjAAFgCoDDAAFoAACWAAEGCoNDCoIbAADGCoMhCoLjAABcAABwAAEGAAE2CoYnCoTRCoSbAABGAAB0CoXDCoWbAABGAAB0AABkAAB4AABuAACgAADWCqyTCqxZCpsBCo7fCoinAAEQCo6hCovjComXAABKCouPCopDAABcCorRAABwCotFAAB6AAAeAAAmCo5RCoyXAABKCo4PCo1DAAECCo3FAAB6AAB-AAAmAAE-AAEGCprPCpUXCpJRCpAbAAA8CpIhCpDDAAAkCpFFAAGECpHjAABaAACWAAEGCpLFAAGECpTjCpObAAA8CpShCpRDAABcAAAeAAEGAAE-CpqnCpfRCpebCpZDAACqCpbFAAC8CpdjAAHKAAB8AAB0CppjCpkFCpjhAACMAAEGCpoDCpnhAABcAAEGAAAeAAE-AAB4AAEECqwFCqNDCp8fCpxnAAEQCpzjAABUCp7RCp2PAAAOCp6XCp5hAABKAAEGAAAmAAE-CqMPCqFXCqARAAAOCqEjCqDhAAGqAAEGAAE-CqLnCqIRAAAOCqKjAAB-AAE-AAB4AAEECqvRCqefCqdjCqWbCqTXAAD-CqVPAABwAAAmCqchCqZPAABwCqbXAABKAAAmAAEGAACiCquPCqnbCqmjCqjXAAA8CqlhAAEiAAEGAACiCqtXCqshCqrjAABaAACiAAEGAAB0AAEEAAAiAACgAADWAAAYCtlJCsWVCsVXCrAPCq_fCq6ZAAEICq8nAAFKCq-hAAA4AAA6AADSCryRCrxfCrUZCrFjAAG6CrNDCrIBAABoCrKFAAAeCrMhAABKAACKCrTFCrQBAAAKCrShAABKAABcAACWCrmFCrXDAAAeCrfnCrabAAEACrcBAAAKCrejAAHAAAE6CrlhCrijAABACrkBAAAKAABCAAA6CrwBCrtjCrqnAAHACrshAABAAAA6CrvDAABoAACWAAA0AADSCsUfCsLDCsKjCr9ZCr4BAAB2Cr6FAAGgCr8hAABKAACKCsDBCsAnAAHMCsChAABcAAA6CsJFCsGnAAB-CsIhAABEAAA6AAA0AAEWCsTFCsOBAAAKCsSZCsRhAABKAAG4AADYAAFUAADSAACYCtkPCtjTCscbCsbXAAA8AACYCtifCthXCtCZCsxRCsoDCsjFAAGkCslBAAAkCsnhAABKAACKCsqjAABwCswFCstBAAAKCsvhAABKAABcAACWCtBjCs6DCs1BAAB2Cs3FAAGgCs5hAABKAACKCtAFCs9BAAAKCs_hAABKAAGeAAAeAAE-CtSBCtRhCtGFAAAKCtMjCtJDAABcCtLRAABwAAAeCtQDCtPRAAECAAE-AACWAABOCtgFCtbDCtahCtXRAAGUCtZjAABEAAE-AABOCtfRCtejAABwAAE6AAFGAAAyAAAqAADSAAAYAAGaCtvPCtufCttXCtsZCtrhAABKAAEGAADWAACYAADSCt5VCt4XCt3fCt2hCt1ZAABKAADWAAEGAADSAACYAAGaAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1616
