module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2818

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1728, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 130, 132, 144, 257, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [65], [130], [68], [513], [257], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1644, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2025, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1626, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨649, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨389, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨7888, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17498, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1235, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1376, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7376, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6576, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨435, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨17545, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨21296, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21808, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨24588, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨525449, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨38192, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨197040, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨780, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨525580, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨673795, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1765, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1253, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21173, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21685, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨25221, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨21584, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20540, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨217728, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨11017, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨348848, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨403459, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨37436, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨328332, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨197308, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨557164, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565260, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨414464, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346880, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨19584, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨328064, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨6794, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨590464, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨197258, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨14160, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41728, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨378976, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346170, ⟨[(1,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215050, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨19072, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨41605, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨347392, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14037, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53328, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049317, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1878, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572954, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1966172, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51680, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10624, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨33632, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787200, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1311488, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨805248, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨363020, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (4,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨57440, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨231946, ⟨[(3,5), (4,5), (1,6), (3,6), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨206854, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨446560, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10892, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨250336, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35456, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨209280, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1114752, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨329440, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196998, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨232198, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨352265, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨353408, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨35589, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨352896, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨217097, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨51670, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨369161, ⟨[(3,5), (4,5), (0,6), (3,6), (2,9), (4,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨341593, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329321, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233993, ⟨[(3,5), (4,5), (0,6), (3,6), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198233, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210537, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51301, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234112, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1366, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51283, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19717, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨198352, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210656, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨369792, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨33622, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234624, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1769561, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656134, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨668768, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656464, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18828, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨341712, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨797312, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨12000, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨662144, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨796681, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1583209, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1579097, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨665657, ⟨[(0,6), (3,6), (1,7), (2,7), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1704016, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35337, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨53350, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21766, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨11881, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405081, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11488, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404688, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37638, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨450640, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35968, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨216144, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418896, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557146, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333830, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨6534, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨221872, ⟨[(1,7), (2,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨668416, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨37386, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨254416, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668041, ⟨[(0,6), (3,6), (0,8), (2,8), (1,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197433, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨21606, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573353, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨786825, ⟨[(0,6), (3,6), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨328457, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨209673, ⟨[(0,6), (3,6), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨24969, ⟨[(0,6), (3,6), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221241, ⟨[(0,6), (3,6), (1,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨245849, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37507, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨247888, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661513, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨41056, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231504, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21635, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨395088, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345228, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨214154, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨414089, ⟨[(0,6), (3,6), (0,8), (2,8), (1,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨345353, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨348217, ⟨[(0,6), (3,6), (1,7), (2,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨376937, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399744, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨787712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨792633, ⟨[(0,6), (3,6), (1,7), (2,7), (0,9), (1,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1835104, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363776, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1312000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨25267, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨656003, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786444, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨10291, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346124, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1311244, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨335452, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6197, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨7769, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1345541, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨1073248, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221578, ⟨[(1,6), (3,6), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨24634, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨8021, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨624640, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨590949, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨597072, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590597, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1638501, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1644624, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596784, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨655420, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨399365, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨826, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨661900, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1049440, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1769962, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57430, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786490, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨12675, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨57811, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430604, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (4,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨400012, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨401001, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨401120, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430848, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨25733, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨400137, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨596028, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1638880, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792970, ⟨[(1,6), (3,6), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨600076, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨42117, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨630789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨41484, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1124876, ⟨[(3,5), (4,5), (2,6), (3,6), (0,9), (2,9), (0,10), (4,10)], [68]⟩⟩,
  .edge ⟨49641, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1125120, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨600832, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨535817, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1125632, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨600122, ⟨[(1,6), (3,6), (1,7), (2,7), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨595978, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨17676, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨215100, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨215856, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨327731, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1648736, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787077, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨590976, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1114885, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨230229, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610357, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨591109, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨622693, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217484, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨413708, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨442460, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨444501, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673845, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨787589, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨819296, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨688208, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674224, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393603, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨614784, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1155456, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1114592, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179728, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238032, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361299, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨667660, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨804869, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨19557, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨807299, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨804915, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨412042, ⟨[(1,6), (3,6), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨393994, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1585244, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1198083, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨412771, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BOObAcpdALklAAFnAADOAEfhAAIXAABQABcPAALRAAB0AA3HAAOTAADaAAQFAAAiAASBAADUAA2fAAjNAAWLAAC0AAeJAAZVAADWAAbZAACSAAdDAACGAAA0AAiZAAhDAACcAAAAAAGcAAlVAADWAAtJAAsLAApZAAAYAArDAAGmAAA0AAASAA1DAAwpAADMAA0jAAzZAABsAAGoAAEKAACeAADYAA5TAADaABbFAA8BAABoABafABLNABALAAC0ABGjABDJAAE0ABFDAACYAAG8ABKDABJZAAB6AAFqAAIEABNpAADMABVJABULABRZAAAYABTDAAAAAAA0AAHAABZjABYDAACYAACgAAEiAAEkAAAwACcHAB5ZABgFAAAiABiBAADUAB4RABlTAABcABnVAAC2AB3fABwNABrLAAC0ABtJAACSABvDAACcAAAAAB2LABzJAAAYAB1jAABsAAEKAAA6AADEAAAKACXRAB8TAABcAB-VAAC2ACWfACLNACCLAAC0ACEBAADUACKDACHJAACGACJFAAAiAAGcAAA0ACVJACOBAADUACQFAAAiACULACTDAAGmAAA0AAA6AAAMAADEACZFAAAiACbBAADUAAAKADaZACfjAABsACzRACiVAAC2ACkTAABcACyBACxfACsNACpLAAC0ACrDAAJQAAIEACwJACvDAAJQAAIEAAEKAADEAAAIADFNAC4FAC3DAAB6AAIEADALAC7fAAC0AC_TAC-VAAC-AAAyAAAwADEBADDDAAJQAAIEAAAKADJFADIDAAB6AAIEADVJADUBADNLAAAYADTTADSVADRpAADMAABmAAASAAAwAAAKADZDADYpAADMAAEiAAIEAEQTADdRAABcAELjADwLADlNADifAAC0ADkVAAC-AAE2ADrBADoDAABUADqFAABoAAFCADvDADuFAACYAAAKAAA0AD-FADzBAABoAD9JAD4NAD3DAACYAAA0AD8VAD7pAADMAAFUAAASAAAWAEKJAEDNAECVAAE8AAAyAEJBAEIVAEHpAADMAABmAAASAAAKAAAWAEPFAEOBAABoAAFqAAG-AEeBAEdfAEcjAEZNAEWLAAC0AEYDAABUAAB2AEbDAABUAAB2AAEYAADEAAAIAFvRAEiTAABcAFuPAElVAAC2AFDjAEoZAABsAEqXAACmAE-HAEtBAAFeAE3NAE2fAExLAAC0AEzJAAE0AE1FAAAiAAGcAAGqAE5FAAAiAE9LAE8JAABOAAGuAAGsAFCBAFBDAAImAAH2AAEEAFZHAFGXAACmAFYZAFNJAFKDAACcAFMBAAFeAABUAFXNAFWfAFRLAAC0AFTBAAFeAFVDAACcAABUAAGqAAEKAABuAFtBAFcXAACmAFsfAFlNAFgLAAC0AFkDAFjZAAHIAABuAAIEAFrJAFqDAFpZAAHIAABuAAIEAAEKAAGqAAEEAAB4AHbFAFyHAAAiAGgjAGfBAF2XAAAmAGKPAF5ZAABsAGJfAGCNAF9LAAC0AF_JAAE0AGBTAABCAAG2AGEVAAHWAGIJAGHLAABOAAASAAGuAAGqAGMZAABsAGUNAGTfAGQLAAC0AGSJAAE0AAAWAAGqAGaJAGXLAABOAGZpAADMAAHcAGeVAGdpAADMAAG0AAAUAAEEAG4PAG3BAGkXAAAmAG2fAGtNAGoLAAC0AGsZAGrDAAB6AAIEAABuAGvVAAHWAG1JAG0DAGzLAAAAAAASAAIEAAEKAAGqAAEEAHaTAHLNAHGfAG9LAAC0AHFBAHAXAAAmAHEZAHDJAACSAAAqAABuAAEEAHKZAHJDAAB6AAIEAAEGAHXJAHWBAHPXAAAmAHVZAHSLAAAYAHUpAADMAAHcAABuAAEEAHZpAADMAAEiAAB4AKrBAI0jAIFNAHqJAHhVAAE8AHjfAAE0AHpXAHmpAADMAHoHAAA4AAAyAAGqAH4XAH1LAHuVAAC-AHwfAAC0AHypAADMAH0HAAA4AAAyAH3DAABWAAAAAH6ZAABsAH-LAH9fAAC0AAGqAIEPAIDHAICTAAAIAAG2AAHaAAAWAIZXAIIHAAA4AIWLAILDAABWAINJAABOAIVTAIUVAIRPAAByAITpAADMAACgAAAyAAAwAIYpAADMAABmAIbZAABsAIvJAIeLAABOAIsPAInHAIiTAAAIAImfAIlpAADMAAHAAACqAIrfAIqpAADMAABmAABiAIupAADMAAHcAIzVAIypAADMAAG0AAGuAJ0PAJPHAI4XAAA4AJOfAJDNAI8LAAC0AJADAI_ZAACcAABuAJCTAAAIAAECAJFpAADMAJNJAJITAAAIAJMLAJLDAAGmAAECAAHAAAEiAAGqAJfNAJUXAJTVAAByAAAyAJefAJXLAAC0AJdDAJcZAJbJAACSAAG4AABuAAIEAAGqAJtJAJsTAJjXAACKAJrZAJmLAAAYAJqfAJppAADMAABmAABiAABuAAAwAJzDAJyfAJxpAADMAAEiAAIgAAIEAKqTAKTNAKIfAJ5LAAC0AJ_HAJ-DAJ9JAACGAAAqAADQAKHJAKGDAKDZAACSAKFXAADyAABuAADQAAAqAKSZAKRVAKQDAKNJAABGAKPLAAC-AAAqAADQAAIGAAEGAKnJAKcHAKXXAAA4AKbZAKaDAACcAADQAABuAKkLAKfZAAAYAKjXAKiDAAGSAADQAABuAKmpAADMAABmAKppAADMAAEiAAB4ALjTALENALDVAKwLAAC-AK6JAKzjAAE8AK1ZAABGAK5XAK4PAAByAAAKAABuALCjAK_XAK-PAAByAAAKALBZAABsAAGcAABEAAIOALeLALRjALIZAABsALQPALLXAACKALNJAABOALPpAADMAAG0AAAKALZJALYPALVXAACKALXZAAAYAABuAAAKALdVALcpAADMAAEiAAEKALiVALhpAADMAAGyAAASAAGwATuRAOFFALoHAAAiANCBALrPAAAKALtXAAAmALvTAABcAMXhALynAAI4AMEZAL1VAAC2AL3jAAI6AL9JAL8fAL7DAAB6AAIEAADEAMDNAMCLAMBfAAC0AADEAABOAAEKAMWfAMNNAMILAAC0AMMDAMLjAABUAAEYAAB2AMPVAAC2AMVJAMUjAMTDAABUAAB2AAEYAAAMAADEAMrZAMaVAAC2AMqnAMdjAABgAMpfAMkNAMhLAAC0AMjDAAB6AAB8AMoJAMnDAAB6AAB8AAD2AADEAAB4ANBfAMuVAAC2AM4NAM3nAMyLAAC0AM2jAM1JAAIgAACaAABuAAB4ANAJAM_nAM-jAM9DAAAuAAB2AABuAAB4AAAMAADEANETAABcAOEPANHXAACmANnZANOjANLnAABgANNhAADGAAEEANQVAAC2ANaNANZfANULAAC0ANWDAAB6ANYJAACSAABOAAEkANiJANdDAAB6ANhhANgnAAIoAAIEAABUANmnANlhAAIoAADoAAEKAN9hANqnAAIoAN8fANzNANuLAAC0ANyJANxjAAFKAAFqAAGEAN5JAN4jAN3DAADQAAA0AAFqAN7VAAC2AAGeAAEkAODnAOCjAOBDAAAuAAA0AABuAAEEAAAIAQ5LAOITAABcAPePAOLVAAC2AO_hAOsjAOPXAACmAOdHAOSBAAFeAOUZAADGAOaNAOXfAAC0AOZpAAGiAAGgAOcDAAGkAAA0AOjNAOgfAAC0AOipAAGiAAGYAOlZAADGAOnJAAAqAOrBAOqDAABUAAAGAAGeAOunAAIoAO-HAO5NAOyfAAC0AO0XAACmAO4ZAO3DAACcAACYAAEGAO9JAO8DAAGmAACYAAEKAAGQAPDHAPCBAAFeAABoAPFXAACmAPdfAPINAAC0APWZAPNjAPMnAABgAAGQAPPJAAAYAPVnAPUBAPTDAAHIAAAGAABoAAEKAPcJAPbBAPaDAAAaAAFAAABoAAGaAACyAQYHAPhVAAC2AQDnAPyXAPlhAAAsAPpjAPoBAAA4AABoAPxDAPsJAAGmAPwNAPvBAAA4AABoAAD2AACYAQCfAP1NAAC0AP7ZAP4jAABgAP6DAACcAACYAQBJAP-jAAI0AQADAAGmAACYAAAMAADEAQXhAQWBAQHXAAA4AQVfAQKNAAC0AQQjAQNZAADcAQPJAAFiAAAMAQUJAQTDAAGmAACYAAEKAADEAAICAAB4AQ4hAQdXAQcnAAAsAAGQAQ3fAQgNAAC0AQsZAQrnAQkjAABgAQmVAAC2AQqDAQpBAAIkAAAIAACYAAGQAQuVAAC2AQ2BAQ1jAQ0JAQzDAABUAAB2AAAMAAHOAAAIAADEAABaASxhARmnAQ9XAAAsAQ_PAAIoARBTAABcARRZAREjAABgARGVAAC2ARKBARJDAAIkAACYARQNARPfAROJAACSAABOAADEAAA6ARbBARUHAAEEARWVAAC2ARajARZDAABUAAB2AAHOARdVAAC2ARlNARkfARjjARiJAAIgAAGcAAG6AADEAAA6ASwHASNPARyjARrXAACmARtZAADGARvBAAFeARxDAAGkAAA0AR0XAACmAR2BAAFeASMJASDfASCDAR7TAABcAR9NAACGAR_VAAC2ASBZAACcAAG6AACYASLZASKNASHVAABGASJDAACcAACYAAIeAAEGAABOASPTAABcASvBASijASTXAAA4AShfASWZAADcASYVAAC2ASeNASbJAAFkASdDAABUAAAAASgDAABUAAFgAADEASkXAAA4ASufAStJASoVAAC2ASsZASrDAACcAACYAAEYAABOAADEAAICAAGQATtBATSHAS1PAAFeAS3XAAA4AS5TAABcAS7VAAC2ATHZATGnAS_jAABgATFJATEfATDDAACcAACYAADEAABOAAB4ATRjATQnATPJATONATNfAAIgAADEAADKAACaAAB4AABuATUTAABcATsPATXXAACmATfZATenATbjAABgATdDAAHIAACYAAGQATrnATqJATpfATkVAAC2AToNATnjAAIgAABuAAACAACyAACaAAGQAABaAABoAZUFAWtLATyHAAAiAUsBAT1XAAAmAUVPAT4VAAHWAT6TAABCAUUnAUJjAT-ZAABgAUAhAAI4AUIpAUDNAAGiAUFDAAAuAUHJAAI0AAAGAACuAULhAAI4AUTfAUONAAC0AUSJAURDAAAAAAJIAAFyAAGIAACsAUrhAUYnAAI4AUmZAUfNAUcfAAC0AUeVAAC-AAE2AUhjAAI6AUjJAAAYAUlDAAB6AAIEAUqjAUpDAABUAAHeAAGAAAB0AWInAVXjAUwZAABgAVINAUzJAAI0AU9XAU2hAAAsAU8PAU5VAAByAU7TAACKAAFaAAB0AU_fAAC0AVHTAVCVAAC-AVGPAVFhAAB4AAGIAAE2AAEkAVQXAVLhAAAsAVPTAVOPAACKAAB0AAFaAVUTAVTDAAAuAAA0AVWDAAAuAAA0AV_TAVqPAVbXAACKAVdhAAB4AVjNAViZAVhDAAB6AABUAABuAVpDAVmJAAAAAVoZAAB6AABuAABUAV2NAV1DAVuZAAB6AVwfAAC0AV0XAVzhAAAsAAB0AAGAAAImAV-hAV5XAAAsAV9DAV8ZAAB6AAGAAAImAAB0AWHhAWCXAAAsAWGZAWFDAAB6AAJIAAHYAAFaAWsPAWrTAWMXAACKAWcZAWTNAWQfAAC0AWSVAAC-AAGCAWbhAWWjAABKAWYJAAAYAWapAADIAAEiAAEEAWqhAWjNAWijAWhVAAC-AAGCAAFqAWpjAWmJAAFEAWopAADIAAEeAAFqAAEEAACsAAFYAYNnAXIhAWxXAAAsAWzBAAI4AW5jAW2ZAABgAW4DAAAuAAA0AXBTAW8PAAB4AXADAW_ZAAB6AAGAAAImAXDHAAAiAXHZAXGDAAB6AAJIAAHYAXsjAXLHAAAiAXrPAXcTAXPBAABCAXRZAABgAXTXAACKAXbJAXYNAXXDAAAuAAA0AXaDAAAuAAA0AACaAXgVAXfBAAHWAAFaAXqNAXjZAABgAXnJAXmpAAEiAACuAXpDAAAuAAG8AAASAAB0AYMPAX7TAXwBAABCAXyXAACKAX6JAX5DAX2HAAAiAX4ZAAB6AABuAABUAABOAX9HAAAiAYLBAYAVAAHWAYKJAYJDAYINAYFXAAAmAYHZAAB6AABuAAASAAJIAABOAAFaAAB0AZTTAY0PAYRXAACKAYTBAABCAYVHAAAiAYlZAYkhAYZjAABKAYjJAYeNAYdDAAB6AAIEAYiVAYhDAAB6AAIEAAASAABOAAEEAYzhAYyJAYxjAYsNAYrVAAD2AAGCAYwVAYvpAADIAAGGAAASAAFqAAGEAAEEAY2HAAAiAZShAZDjAZCBAY7XAAAmAY9ZAAI6AZBVAZADAABUAAHeAAGCAAFYAZRJAZQBAZHXAAAmAZPZAZOVAZLNAABGAZNDAAB6AAIEAAGCAAGAAAFYAABOAAB0AACsAbwTAahPAZYXAACKAaChAZbnAAB4AZnjAZmHAZfZAABKAZlVAZiBAAAIAZkDAAB8AAA0AAGCAAGQAaBHAZ0NAZzDAZyVAZtJAAAGAZvBAAAIAZxLAAC-AABOAAGCAACYAZ8JAZ3BAAAIAZ7ZAZ6DAACcAACYAAG6AaAVAZ_pAADIAAEiAAEKAAGQAagBAadnAaKjAaHZAABgAaJDAAGOAAFAAacDAaRVAaOHAAAIAaQZAAFwAABuAaXLAaWfAaVZAAFmAABuAAGIAabZAaafAAFmAAGIAABuAACYAafHAAAIAAGQAABoAbLnAbAjAa_hAamXAAAsAaoZAABgAa4JAazNAayDAatHAAIEAavpAAEiAaxVAAEKAAGKAAFCAa3BAa2DAABUAAFCAAAKAa-LAa9BAa8DAABUAAFCAAAKAAAWAAB0AbKhAbDXAAAsAbJZAbIDAbHBAAIkAAAKAACYAAGAAAB0AbvBAbuHAbPXAAA4AbthAbejAbTZAADcAbdVAbaNAbXJAADoAbZLAAC-AAAWAbcDAABUAAFCAAGCAbsZAbjNAbiDAACcAACYAbnJAbmDAACcAACYAbrVAbqDAACcAACYAAEKAAGAAAB0AAGQAAAKAcoHAcnnAcEhAb1XAAAsAb9jAb4ZAABgAb6BAAEEAb8DAAIEAAA0Ab_BAAEEAcDZAcCDAACcAACYAAG6AcOjAcNBAcIZAABgAcKDAAIEAcMXAAA4AAFAAABoAcmPAclBAcSVAAAcAckDAcfNAcaJAcXfAACGAcZXAAA4AAGIAceLAcdpAAGiAACuAABOAcjLAciJAAGmAAFyAAASAACYAABoAAB0AACsAAAwA1lXAmAZAgLhAculAABQAd-nAcxjAABuAdhRAc0TAAHuAc8FAc3BAAAmAc5HAAHgAc7PAACmAAAIAc-PAACmAdCHAdBDAAH2AACYAdSLAdFJAAAYAdNNAdIVAAASAdMBAdLDAAA0AACYAAAIAdRDAdQBAAA0AAAIAACYAdcNAdbJAdWVAAGuAdaBAdZDAAA0AACYAAAIAABOAdgVAdffAAFOAAGUAAACAdxFAdkHAAHgAdmBAAAmAduPAdpTAAB4AdrVAAIGAdtDAAB6AAJIAdwDAAB6AAImAd1HAd0DAAH2AACYAd9TAd4PAAB4Ad8BAd7DAAA0AACYAAAKAAAwAfORAeBPAACmAefFAeEBAAAmAeaTAeHfAACAAeJHAAAwAeLDAAB6AeTJAeSVAePLAAAYAeRNAAB-AAIeAAAcAeZNAeYVAeXLAAASAAHGAAAcAACGAecjAABuAeeDAAB6AAGOAfNHAe6TAejBAABMAevLAemfAACAAeoJAAAYAeqjAABuAeuNAetVAAASAAIcAAIgAe5VAeyfAACAAe4NAe1JAAB-Ae3jAABuAABOAAIeAAIcAe8jAABuAfMBAfDJAfALAAAYAfCDAAA0AACYAfHNAfGDAAA0AACYAfLpAfKDAAA0AACYAAEiAAICAAGQAfuFAftTAfSBAAAmAfmPAfVjAABuAfXHAADAAflVAfeNAfbLAAEWAfdJAAAMAABOAfiJAfhDAAB6AAIEAfkfAADEAAIgAAGCAfsHAfpDAAB6AfrjAABuAAImAAFYAACsAgKHAgJTAgCPAfzjAABuAgBVAf6NAf3JAAAMAf5LAAEWAABOAf8fAADEAgAJAf_DAAB2AACYAAIgAAGCAgIBAgFjAABuAgHDAAA0AACYAAAKAACsAAGQAjdPAhQBAgPRAACmAgRFAAAmAgxHAgUTAAAIAgenAgXlAAEaAgZjAAFqAgbVAAAkAgdDAAA0AACYAgwlAghDAAA0AglJAgkjAABsAAECAgtNAgsLAgpfAAFsAgrjAABsAAECAAAAAgvjAABsAAECAACsAhPTAhOVAg1fAADEAg9NAg4JAAAMAg6LAAEWAg8DAAA0AAAAAhHnAhAjAAEYAhEJAhDLAAAYAAGUAhGDAAA0AACGAhNLAhKJAAAYAhMDAAA0AACGAABiAAH4AAAwAhSRAACmAiGTAhtHAhWFAADAAhslAhZnAAEUAhrVAhiNAhdJAAAMAhfLAAEWAhhDAAB2AAAAAhkfAADEAhmjAABsAhqJAhpLAAAYAAIQAAIgAAIOAABoAiFnAhwlAAEUAiEVAh5NAh0JAAAMAh2LAAEWAh4jAAEYAABOAh7fAADEAh9jAAEYAiDJAiCFAiBDAAB6AABUAABoAAFkAAF6AAEEAjIlAipFAiKjAABsAiUNAiRnAiOfAAEOAiQDAAB6AABUAiTDAAB6AABUAieJAiXLAAAYAidfAianAAEOAicDAAB6AABUAACqAimHAihnAAGQAilpAikfAAEMAAIgAAEiAioDAAB6AABUAjHnAi-NAitjAABsAizLAiwfAAEOAiypAAGGAAIIAi9JAi2fAAEOAi8HAi7DAi6pAACgAAIIAABUAAAwAABEAjAfAAEOAjGLAjDJAAAYAjFjAABsAAIKAACqAAGwAjcFAjbHAjanAjNjAAI2AjXLAjUNAjRfAABiAjTpAABmAACuAjWDAAB6AABUAjZDAAB6AABUAACsAAFaAABoAkbBAjgFAAAmAj4HAjtnAjklAAEaAjsRAjnTAABMAjpjAAFqAjrDAAA0AACYAAB0Aj3TAjwRAABMAj2lAjzDAAA0Aj1jAABsAADQAAB0AAB4AkOlAkJRAkEnAj9fAAEOAj_jAABsAkBTAACsAkDDAAA0AAB8AkGjAABsAkIDAAA0AAIEAkLjAABsAkNDAAA0AADQAkaRAkZTAkYnAkTfAACAAkVjAAFGAkXDAAA0AACYAAGQAABaAAB0AlZnAlGlAkfjAABsAk_RAkiTAACsAk-HAklFAAGQAkxLAkofAAEOAkqVAAGCAksJAAAYAkwNAkvpAAGGAADIAAD2AkzVAAGCAk9NAk8DAk7JAk4fAAEOAk6pAACgAADIAABEAABUAAA6AAAIAlFFAlCHAAGQAlEDAAB6AABUAAAKAlYRAlXFAlQHAlLTAAAwAlNjAAI2AlPDAAB6AABUAlWTAlTDAAB6AlVjAAFGAABUAAAIAABoAAB0Al_HAl-TAl1RAleFAAAwAl0lAlhfAACAAlrLAlkJAAAYAlmjAABsAlqNAlpVAAASAAIGAAIgAlzNAlujAABsAlyJAlxVAAB-AAIGAABEAAIQAABoAl9FAl8lAl5jAABsAl7DAAB6AABUAAB0AAAKAAB4AAEEApefAnLRAmETAACAAmGPAACmAmsnAmJhAAGqAmhHAmMlAAEOAmOFAABkAmgjAmZJAmSNAAIgAmYBAmVVAAFOAmXLAAEgAADKAABoAmfLAmcVAAFOAmeNAAFsAABGAABSAABKAmjlAAEOAmrjAmmVAAFOAmqBAmpFAAAmAABaAAAIAABKAnKhAmvlAABQAm_FAm-jAmzBAAAmAm1VAAFOAm9HAm6JAm5DAAC6AAFwAm8DAAC6AAFwAAAIAABgAnJHAnIjAnDVAAFOAnHBAnGDAABUAAFWAAICAABgAAGQAAB4AoblAnOnAAEOAnqFAnRBAAAmAnThAABQAnlPAnkjAnjHAnYTAADAAncLAnbDAACYAAIkAneVAAE2AniJAnhDAACYAAIkAAAeAAEEAABgAnpHAnoTAAHmAAB4AAEEAoEVAnthAABQAnvPAAE2AoDjAoCBAoBTAn4LAn1HAAEkAn3DAABWAACcAn6HAAEkAn8pAAEMAoANAn_DAABWAACcAABmAAB4AAAKAABgAoaHAoHhAABQAoZBAoKTAAEkAoYjAoPLAoODAABWAAEoAoXJAoWNAoVPAoUDAABWAAEoAAB4AAASAAAeAABgAAIOAAAyAoxFAoonAofHAABkAohhAAGqAojBAAAmAonPAomTAADEAAFaAAB0AowTAorPAADEAotBAAAmAovHAAHmAAFYAACsApVHApMnAo1hAAGqApLPAo4VAAE2Ao6TAADEApGJApFpApANAo_jAAEiAABqApEDApDjAAIEAABqAAEoAACuApKLApJNAAFsAABGAAAeAAB0ApUTApTVApQPAADEApSBAAEkAAAKAAGCAACsApdnApcTApZPAADEApbhAAGqAAB0AAAwAAGQAyijAu3DArQhApjFAAC6AqbRApmlAABQAp8nAppHAAIEAprPAACmAp1JApuLAAE4Ap0NApxpAAEiApzTAAHuAAGYAAGUAp3TAAHuAp7LAp6BAABUAAAIAABIAqMLAp_PAACmAqBBAABUAqLVAqKTAqFpAAHsAqHJAAE4AqJNAAASAACSAAICAAIcAqaHAqPPAACmAqRBAABUAqZNAqYJAqXTAqWVAAAGAAIcAAICAAJAAAIeAAGQAq1LAqelAABQAqonAqhHAAIEAqnTAqkPAAB4AqmBAABUAAAKAAAwAq0VAqzTAqwPAqtNAAEWAqvHAAB8AAGQAqyBAABUAAAKAACsAAGCArDHAq4nAAIEAq6lAABQArCTArBVArANAq_JAAAGAAJAAAIeAAGCAACsArPNArOJArNVArKPArJTAAD2AAAwArMBAABUAAAKAAH4AABIAAGUAsclArvnArUHAAIEArcRArXPAACmArZTAACsArbBAABWAAAIAreFAACYAroLArhJAABOArnTArkPAAEUArmBAABWAAAKAAAwAruNArtJArsVAAEKAAH4AABIAAGUArxBAABWArzFAACYAsFRAr8LAr3PAACmAr7TAr6HAAJIAAEEAAB4AsENAr_PAACmAsDTAsCHAAJIAAEEAAB4AAIQAsRLAsQVAsPTAsKJAABOAsONAsNPAAEWAAAKAACSAAGwAAIOAsbNAsaJAsZVAsYTAsXHAAAGAAEEAAGwAAIOAAIMAAIQAtiRAs7FAsgPAACmAs0nAsjHAAIEAsvJAsqNAsnVAADwAspBAAAmAAAcAssBAAAmAsuTAAECAAAIAsxBAAAmAszTAAECAAAIAs6TAs3HAAAwAs5BAAAmAAEEAAB4AtFHAtEBAs_nAAIEAtBPAACmAtDTAABMAAB4AABoAtTLAtIPAACmAtSBAtRTAtQVAtNNAAASAtPJAAGSAACSAAF0AABaAABoAthNAtgJAtXPAACmAtfnAtapAAEiAteTAtdVAAEKAAF0AABaAAGQAABIAAGUAuKnAtlHAAIEAt3BAtoFAAAmAt2TAt1VAtwNAttJAAEKAtvPAAGOAAB0At0LAtzJAAGSAACSAAGUAAH4AAAwAuJTAuIVAuBNAt8JAAEKAuALAt_PAAEWAAB0AAF8AuHLAuGFAuFJAAAAAACSAABoAAF-AAF6AAFaAumLAuZFAuYPAuXVAuQNAAEuAuSBAAAmAuWTAuVHAADAAAEEAACsAAGCAAB0AulBAukVAujTAugNAufPAAEWAAB0AuiJAAGSAACSAACsAAGCAABoAu2NAu1TAu0VAuvBAuuJAutPAAAQAAB0AAJAAuzHAuyJAAAGAAJAAAEEAAGCAACsAAIeAyhHAwUFAu7BAAAmAvfTAvOhAu_PAADAAvBRAAAwAvHJAvElAABQAvGnAAHgAAJCAvNVAvKlAABQAvMnAAHgAAJCAAFwAvenAvRlAAGQAvTRAAAwAvXJAvWPAADAAAB0AvdLAvcNAvbPAADAAAB0AACSAAH-AAIkAv_nAvyJAvjLAAG4AvtNAvmpAAEiAvsPAvplAAGQAvrRAACmAACuAAFmAvxRAvwPAACmAAFmAACqAv2RAv1PAACmAAFmAv-LAv9NAv6lAAGQAv8pAABmAACuAACSAAAeAwTPAwCRAACmAwSlAwLJAwGLAABOAwKNAwJhAABQAAIkAACqAwRLAwQNAwPhAABQAAIkAACSAAAeAACsAAFmAxiRAwnlAwYhAABQAwgnAwbBAAEaAwdVAAGCAwfPAACmAAFwAwiPAACmAwmBAwlTAABMAAB4AAIkAxhnAxKBAxDNAw2LAwtVAAASAwvpAAEcAwxhAAEEAwzPAACmAw1TAABMAADIAw4hAAEEAxCJAw7VAAEKAw9pAAEiAw_PAACmAxBTAABMAADIAAAAAxFhAAEEAxJLAxIJAAEgAACSAAEmAxMPAACmAxaNAxTJAxQpAAEiAxSVAAEKAAFwAxZLAxYhAxXTAAHuAAFmAABoAAAAAxgLAxfhAxeJAAE4AACSAABoAAEmAAFWAyOLAx5lAxmJAABOAx4NAxvBAxqnAAEaAxuTAxtVAAEqAAEoAAEyAx3PAxyhAABQAx2TAx1VAAEWAAEoAAEyAAAKAACSAyNnAyMVAyHBAyENAx_PAAAkAyBJAAEKAyDTAAEqAAEyAyGJAAEgAACSAyLPAyKhAAIGAABoAAAKAAEoAAFWAygNAyfJAyUnAyTVAAEKAAEoAyelAyXhAABQAydBAycTAybVAAEsAAEoAAEyAAIkAAFWAAAAAAEmAACcA1knA0rHAzQRAzFhAyoTAAHuAyqBAAEEAyslAABQAy8NAyvPAACmAyxFAAHgAy7DAy2LAy1pAAIAAACoAy6JAy5pAACgAACoAAA-AACYAzEJAy_FAAHgAzDDAzCLAAH0AAC8AACYAACSAzHPAACmAzPTAzKlAACsAzMBAABMAzOFAAAwAABoAABKAz-lAzThAABQAztPAzWFAAGQAzYBAAEaAzkJAzjDAzipAzdNAACgAzfLAAHGAzhTAAEUAACqAACoAABUAzsNAzrLAzoTAAEUAzqpAAGGAACoAABEAACSAz9TAzwFAAGQAz0LAzzBAAEaAAAKAz8JAz7DAz6NAz5BAAEaAAAKAADCAADQAAAqAABKA0qTA0ZPA0CFAADAA0IVA0FhAAB4A0HBAAAIAABoA0QLA0PpA0MhAAB4A0OBAAAIAABoAACoA0YJA0XDA0WpA0VNAACgAAASAACoAACYAAAgA0phA0cFAAHgA0oDA0hJA0gBAAEEAAAKA0nLA0mNA0lBAAEEAAAKAACSAABOAACYAAB0AABqA1LTA06hA0vRAAHuA0xPAAB4A03FA00BAAAmA02lAABQAAF4A05lAABQAAIUA1GlA09RAACsA0_PAAEUA1FVA1EBA1DFAAAmAAISAADcAAD-A1KBA1JFAAAmAAIUAADcA1ZRA1WhA1PlAABQA1VFA1SBAAAmA1UPAACmAAAIAAHMA1YPAACmAABKA1jlA1chAABQA1iPA1hFA1gBAAAmAADcAAAwAABKAABqAABgBDxZA4sfA3hnA1qlAAEOA2oRA13FA1uTAACAA12PA1xBAAAKA1zjAAEGA11HAABkAAA4AACKA15jAAEGA2dhA2aPA19TAAB4A2NLA2AVAAFOA2CpAAIqA2MDA2FBAAHIA2LHA2IJAAAYA2KNAAFsAAIuAAA4AACYA2PVAAFOA2ZDA2SBAAHIA2YHA2XJA2WNAAE-AAI-AABOAAA4AACYA2cTAACAAACKA2nHA2mDA2hTAACAA2lPA2kBAAHIAABoAACKAACYAAGWA3MhA2vFA2sHAABkA2uBAAHkAAA4A3HPA2yTAAB4A20VAAIGA3GHA23jAAEGA3BNA3ApA2_DA28JAACgA2-BAAEEAAD0AACYAACuA3FJA3ELAAAYAAASAAFyAAAwA3LHA3KBAAEEAAAKAAEQA3YHA3PFAABkA3RjAAEGA3XPA3WBA3VTAAAIAABwAABoAAB0A3gFA3fPA3eBA3dTAACMAABwAAA4AAB0AAGWA4rhA38RA3lTAACAA37PA3ojAADGA3qlAAB0A3wFA3tDAAB6A3vBAAAKAAA2A32LA31DA30BAAHIAAI8AACYA36DA35BAAHIAAI8AACYAACKA4alA4FFA4ABAABoA4CjAABsA4EDAAB6AAA2A4VHA4OBA4JTAADgA4LjAABsA4NDAAJQAAECA4UPA4RjAABsA4TVAAD6AAD0AAAKA4ZVA4YPAAD6AAEQAAAyA4qPA4pTA4iFA4fBAACMA4hHAAHmAAA4A4oHA4ljAADuA4nBAAAIAAI8AAGQAACsAACwAAAsA_YhA8NPA6cBA5FRA4yFAAAKA40lAAB0A42jAADGA48nA45HAAEEA47DAAHIAACYA5ANA4_DAAHIAACYA5EJA5DLAAAYAAIeAAIgA5xFA5IlAABoA5enA5LjAAI6A5NTAAB4A5XLA5QVAAIGA5WpA5THAAEEA5VDAAB6AAJIAACuA5dNA5aHAAEEA5cDAAB6AAJIAACqA5wTA5pNA5oVA5jLAAA6A5lJAACQA5njAAI6AABOAAGCA5rjAAI6A5vJA5uLAAAYAAIeAAIgAACsA6DHA50nAAEEA52TAAAIA6ClA55DAAJQA59JA58jAABsAAECA6BNA6AjAABsAAECAAD8AACsA6bTA6GnAAB4A6SNA6RVA6QlA6LJAAESA6NjAABsA6PDAAJQAAIEAAGQAAAyA6aLA6VJAAAYA6ZDA6YjAABUAAIgAACGAABiAAAwA7aFA7ZHA66jA6hnAAI2A6jlAABsA6lRAADGA65TA6wLA6pJAAAYA6rDAAB6A6vVA6uNAAACAADyAAGCA6yDAAB6A64NA63JA62VAAD2AAGCAAJEAAIeAACsA7WnA69TAAB4A6_lAAGQA7RpA7ILA7DNAABmA7FJAAAYA7HDAAB6AADyA7QJA7LNAAJKA7NVAAIGA7PDAAB6AAJOAABOA7VRA7UDAAB6AAJMAACuA7YDAAB6AAA2AAA4A70RA7dlAAB0A7znA7gjAADGA7uNA7tpA7kLAAHcA7mTAAB4A7sHA7rDA7qJAACgAABOAACYAAA4AAGgA7yJA7xLAAAYAADsAAIYAAI8A8MTA73nAAB4A8LlA8CNA8BVA78jAABsA7-JAAESA8ALAADKAAIaAAD0A8KHA8FjAABsA8JJA8ILAAAYAADsAAIgAAA4AAI8AADYA-VBA88FA87TA8mRA8TlAABoA8VnAAGwA8XjAAI6A8fJA8eVA8bNAAB-A8dLAAAYAAIeAAByA8lNA8kVA8jLAAASAABOAAByAAIgA8olAABoA86VA8rjAAI6A85nA80LA8vNAAGsA8xDAAB6A8zHAAEEAAJGA82HAAEEA84DAAB6AAJGAACwAAByAACKA-UTA9xRA9UlA9TVA9CjAABsA9EnAACsA9MNA9HLAAASA9JHAAFaA9LDAAJQAAIEA9SJA9PHAAFaA9RLAAAYAABiAAIgAAByA9ajA9XHAAFcA9ZnAAFGAAGQA9mJA9lVA9eNAAB-A9gLAAAYA9knA9jHAAEEAAGUAAIeAAByA9sNA9rLA9qVAAASAAByAABOA9wnA9vHAAEEAAIWAAIgA-TVA-SHA-HNA98jA93JAADoA95LAADqA97DAABUAAAAA-ElA9_JAADiA-BLAADkA-DDAAJQAAAAA-GnAAEEAACwA-JnAAEEA-RlA-OJA-NLAAAYAACkA-QjAABsAAIgAACwAAEQAAByAACKA_XHA-sFA-rTA-aRAAAwA-ilA-djAABsA-fDAAB6A-hnAAGQAAA2A-qVA-pnA-mjAAI2A-oDAAB6AAImAACwAAByAACKA_WRA_VVA_AlA-_TA-yjAABsA-0nAACsA-6JA-3LAAAYA-5NAAB-AADsA--NA-9LAAASAAIaAAIgAACKA_UTA_LNA_EJAAB-A_GLAAASA_KjA_JnAAFGAAI8AABOA_TnA_OjAAFGA_SJA_RLAAAYAADsAAIYAAI8AACKAAByAAAKAAA4BDwnBBrlA_cjAABsBA6HBAfPA_gFAAGQA_6BA_jRAAFYA_xJA_mLAAAYA_oTAAAIA_wNA_vDA_sVAAAQA_upAACgAACWAADSAACqA_5NA_0TAAAIA_4LA_3pAAGGAACWAAH8AAFoBAQJBAHRA_-LAAAYBAGpBABVAAGCBAFNBAEDAACgAABUAADsAACWBAJLAAAYBAPNBAODBANpAACgAACWAABUAADsBAeNBAXRBAWpBAVLAAGGAABEAACWBAdDBAcLBAbpAAGGAACWAABEAABUAAFoBA5TBAiRAACsBAkFAAGQBAuJBAnLAAAYBAtVBAsNBArDAAAGAADQAACkAAByBA4NBA3BBA2LBA1VBA0pAAGGAACWAAByAAAqAAAKAAFoAACKBBgTBA9RAACsBBTNBBOPBBNBBBCFAAICBBGLBBFpAAGGAACWBBMDBBLJBBKVAAAQAAH4AAH6AACIAAA4BBSFBBRDAAB6AACIAAEQBBfJBBcPBBbBBBYFAAICBBaLAAAYAAGUAAA4BBeLAAAYAACkAAFoBBqPBBpBBBoDBBlRAAHIBBnFAAB6AAAwAACIAAA4AACKBC_RBCqHBCFFBBwjAAI2BB6NBB3PBB0BAAAKBB2DAAB6AABUBB5TAAAwAACKBCEJBCBPBB-BAAAKBCADAAB6AABUBCDTAAAwAACKAAFoBCpBBCWPBCJjAAFMBCNJBCMDAAHIAACYBCVNBCULBCRVAAASBCTpAAFUAACWAABOAAFoBCoTBCZjAAFGBChJBCgVBCdNAAB-BCfLAAAYAACCAAByBCnNBCmLBClVAAASAAByAABOAAFoAACKAABoBC-FBCtDAAB6BC9jBC2NBCxTAAFGBC1PBC0BAAAKAAA4AACKBC8BBC5PAAAKBC7TAAFGAACKAAA4AACIAAGWBDvTBDuVBDnFBDcNBDRHBDGjAAI2BDILAAACBDQJBDLDAAAGBDPBBDOPAAAIAAB0AABUAABOBDZjBDUJAAEKBDWLAAEIBDYDAAB6AACEBDbDAAB6AACIBDmLBDfJAAAYBDljBDiHAAI2BDkDAAB6AACGAAFoAACCBDtBBDsHBDrPAAAIAAB0AAGWAABoAACOAABwAAAsBLBhBIEPBFxBBEunBETFBD4TAAB4BD6RAAAKBD8lAABoBESjBD_VAAIGBEJJBECHAAEEBEIpBEFNAAEiBEHDAABUAACcAACuBERLBEQNBENfAAFsBEPpAAGyAACuAABGAAAeAABqBEVHAAEEBErRBEYlAAB0BEqjBEnNBEgJBEdpAAEiBEfTAAB4AAGYBEmLBEjTAAB4BElpAAHcAAGYAABIBEpDAABUAACcAAIUBEtTAAB4AAAwBE-RBE9jBEylAAB0BE0FAAAKBE4LBE3DAABUAAFWBE8HBE7DAABUAAFWAAGQAABgBFclBFBFAABoBFVHBFUjBFFTAAAIBFHDAABUBFNJBFMfBFLVAAD6AAEoAAEyBFTLBFSfBFRVAAD6AAEoAAEyAAAAAABgBFbDBFaVBFZjAABUAABgAAAyAACcBFwjBFvTBFuVBFhHAAAIBFtFBFoNBFlLAAA6BFnJAAD2AAJABFqfAACMBFsDAABUAACcAAGQAAGCAACsAABgBHTnBHSHBG5FBF2TAAB4BF4lAAGQBGiRBGTNBGELBF9pAABmBF_fAABiBGDjBGCDAADQAAA0AACoBGIjBGHDAADQAAA0BGKVAAAyBGSpBGNfAABkBGRDBGQJAACgAABOAAA0AACoBGVVAAAyBGZjBGYDAADQAAA0BGhJBGgDBGdfAABkBGfLAAAAAAC8AAA0AABGBG4jBGtJBGoNBGnpAAEiAACuBGqLAAG4BGsVAAIGAAASBG3LBG0NBGxfAABiBGzpAABmAACuBG2DAAIEAAA0AAAeAABqBHPRBG8lAAB0BHOjBHLNBHEJBHBpAAEiBHDfAAIgAAGgBHKLBHHpAAHcBHJfAAFsAAGgAAGcBHNDAAIEAAA0AAG6BHRVAAIGAAD0AAA4BIDjBHulBHXRAAB0BHtHBHkFBHbTAABaBHfLBHeDAACYAAA0BHjJBHiDAACYAAA0AAAeBHsVBHnfAAD6BHrTBHqDAAB8AAA0AADYAAD0AAA4BICFBHzRBHyDAADQAAA0BIBTBIAHBH5JBH4DAAB8AAA0BH_LBH-VBH9DAAB8AAA0AAGCAAJAAAA4AACsAAI8AABgBJ8BBJDRBJCTBIJfAACABIhnBIMFAAGwBIOlAACsBIQHAAEEBIaNBIZjBIYVBIVJAAEKBIXLAAASAABIAAByAAIUBIgJBIfjBIeDAABUAACcAAIUAACSBJBjBIolBIlHAAFaBInDAABUAACcBI4NBI3VBI0FBIxJBIuDAABUBIwHAAAwAACcBIzLAAASAAJABI2DAABUAAFWAAByBJAJBI_LBI8FAABEBI-DAABUAAFWAAIeAACSAABgAACKBJflBJGFAABoBJeHBJPfBJKnAAEEBJOjBJNDAABUAAFCAABgBJdDBJWJBJTjAABUBJVnAAEEAABgBJcVBJZjAABUBJbnAAEEAABgAAByAAFCAAEQBJ7jBJ6nBJjHAAEEBJ5FBJuJBJrNBJofAAHkBJqVAAEKAAByBJtDAABUAACcBJ4VBJ3TBJ2LBJzNAAGsBJ1DAABUAACcAAAWAACKAAByAAEQAACwAAGABLAHBKbFBKOnBKBfAABkBKNVBKERAAAyBKMTBKLDBKIjAAIEBKKlAAGQAAGAAAA0AACKAAByBKaTBKRRAAAwBKZlBKYjBKXVBKWDAACYAAA0AAByAABgAACwAACKBK_RBK-VBKplBKoTBKhfAACABKjnAACsBKnjBKmDAAJIAAA0AABgAACKBK9jBKsfAAFOBK8TBK1NBK0DBKxJAAAGBKzLAAASAAGcAAA0BK7DBK6LBK5JAAG8AACSAADsAAA0AACKAAG6AAByAAAKAAA4BONjBOMnBMhlBLGfAAEOBLsHBLJFAAGQBLTRBLQPBLNBAAFYBLPDAAIEAAA0BLSVAAGCAAByBLpPBLWDAAIEBLgJBLfBBLcNBLbpAAEiAACWBLeLAABOAAEmAAA0BLoNBLnBBLmLBLlTAAAIAAEyAAAAAAA0AACSBLrDAAIEAAFCBMWTBLvRAACsBMPVBMENBLzJAAEKBL7FBL6BBL3PAAICBL5DAACYAACcAAA4BMDLBMCBBMBDBMAPAAGOAAEQAACcAAA4AABIBMODBMHFAACYBMNLBMMBBMLJAABOAACSAAA4AAGUAACcBMVPBMUFBMTDAACYAACcAAH4AAByBMgPBMfDBMaFAACYBMeRBMdBAAImAAA4AAAwAACcAACKBNXHBNCRBM_FBMmTAAAwBM-PBMzJBMuNBMrVAAAyBMtpAAEiAACWBMwBAAAKBMyDAAIEAAA0BM1VAAAyBM9NBM8LBM5fAABiBM7pAABmAACWAACaAABGAACKBNBDAAIEAAFABNWVBNVTBNSFBNLNBNIJAAEKBNKLAAACAACaBNNfAABkBNRLBNQJAAG4AACSAACCBNUDAAIEAAFAAABwAACOBOLFBNyRBNxBBNcPAAAKBNwTBNpNBNiJBNhVAAEKAAByBNoLBNlfAACABNnVAAASAAByAACaBNvVBNsfAACABNuDAAECAACcAAByAACKAAA4BOKVBOJTBN-JBN3NAAEKBN9BBN8PBN7DAAGOAACcAAB0AAA4BOILBOHBBOGPBODNAAA6BOFfAACMAACSAAB0AAA4AACaAABwAACOAAGWAAAsAABuB_0dBm5XBYuZBRfhBOUjAABuBOWnAAAsBQClBPNHBOaFAAGWBO0RBOdVAACOBOfTAABwBOrJBOiLAACaBOkBAAA4BOmPAAB0BOqNBOpfAACSAACMAAA6BOzNBOuBAAA4BOwPAAB0BOyDAACcAAGOAAEKBO2BAAA4BPMPBO5TAACKBPBNBO8VAAByBPAfBO_DAACcAAECAACABPJJBPELAACaBPIfBPHVAAByAAASAACABPLVAAByAAEKAAAKBPjRBPQVAACOBPSTAABwBPWFBPVDAAFAAAIEBPeNBPdfBPaLAACCBPcJAACSAAG4AABkBPiJBPhLAACaAAACAAEKBPnFBPmDAAFAAAIEBQBTBPqPAACKBP2JBP1VBPuNAABGBPwLAACaBP0fBPzpAACWAABmAABiAAAyBP8NBP7BBP6DAAA0AAIEAAAKBQAVBP_pAACWAAEiAAAyAAAwBRefBQ5HBQQTBQHPAACKBQJDAACcBQPFBQMRAAAwBQOBAAA4AAImAACYBQ4RBQZVBQUPAAByBQWFAAH4BQYDAACcAACYBQlNBQcDAACcBQkFBQfLAAGUBQhBAAA4BQjJAACSAABOAACYBQ3JBQwFBQpLAABIBQrBAAA4BQtDAACcBQvPAAEQAAGOBQyBAAA4BQ2PBQ1DAACcAACYAAICAAEKAACsBRdFBRURBQ_PBQ-DAAFCAAIEBRTDBRKJBRDNAACSBRFBAAA0BRHLAAAABRJTAAEyAAAIBRMBAAA0BRQNBRPLAAEmAABOBRSpAACWAAEiAAIEBRYPBRXVAAByAAGCBRcBBRbDAAA0AAIEAAFYAAGQAAEOBUdPBSmBBRjHAAA4BSJFBRmRAAAKBRoVAAByBR-lBRrjAAG6BR9fBRuTAACKBR2NBRxDAAA0BRzLAADsBR1JAACSAAG8BR4DAAA0BR8JBR7LAAGcAAASAAAGAAFOBSATAACKBSIfBSHnBSEjAABgBSGDAAA0AAJIAACsAACABSXnBSMTAACKBSWRBSPlAACwBSRjAABgBSTVAAByBSVDAAA0AACYAAAwBSlfBSaVAAByBSkRBSdTAACKBSfDAAA0BSjjBSilAAGAAAGQAAIEAAAyAABkBTgRBTFlBSqjAAGABSsnAACwBTEHBSvFAAEQBS7JBSyVAAByBS0TAACKBS2LAAAWBS6NBS5DAACcAABUAAGsBS_NBS-DAACcAABUBTDfBTCVAAByAAEKAAHkAAEEBTfFBTIHAAEQBTYfBTLDAAFCBTTJBTOVAAByBTSjBTRnAABgAAEEAABUBTXjBTWnAABgAAEEAABUBTenBTbjAABgBTdDAAFCAABUAAEEAABoBTiTAACKBUcfBUFnBTmjAABgBUAlBTxNBTqJAACSBTsLAAIeBTwFBTvDAAFWAABUAABEBTzVAAByBT3FBT2DAAFWAABUBT7JBT6LAAJAAAASBT_DBT-HAACcAAAwAABUBUEHBUDDAACcAABUAAFaBUbFBUalBUZHBUQNBULJAACSBUNjAAIUBUPDAACcAABUBUSjAAIUBUUVAAByBUYJBUXLAABIAAASAAEKAAEEAACsAAGwAACABWxBBVQnBUhjAABgBU3lBUkFAAI8BU0RBUnTAACsBUpHAAA4BUxJBUsLAAJABUuVAAGCBUwDAAA0AAB8BUzDAAA0AAB8BU2DAAA0AADQBVPRBU6HAAA4BVEFBU9VAAD0BVDfBVATAADYBVCDAAA0AAB8AAD6BVOTBVLLBVIJAAAeBVKDAAA0AACYBVNDAAA0AACYAABaAAB0BVSHAAA4BVsFBVXRBVWVAAD0AAIGBVrlBVajAAG6BVeNBVdDAAA0AAIEBVmJBVhLAAGcBVlpBVkfAAGgAAFsAAHcBVqpBVpfAAGgAAIgAAEiAAB0BWwTBWvlBWGRBVxjAABqBV9JBV0LAAAeBV4NBV3DAAA0AAIEBV8fBV7pAACuAABmAABiBWDNBWCLBWBVAAASAAIGAAG4BWFpAACuAAEiBWWNBWVVBWSjBWLJAABGBWNDAAA0BWRfBWQLAAC8AAAAAABkBWUDAAA0AADQAAAyBWmLBWjjBWiVBWbpAACoBWhfBWeDAAA0BWgJAABOAACgAABkAAAyBWlDAAA0AADQBWupBWtfBWqjAACoBWsDAAA0AADQAABiAABmAAGQAAB4BX1nBXmRBXJlBW2jAABgBW4TAACsBW6VAAGCBXIHBW9FAAGQBXDNBXCfBXBDAACcAABUAACMBXHLBXGJAAJAAAD2AAA6AAAIBXlFBXSHBXNDAACcBXPVAAAyBXRjAABgAABUBXUjAABgBXkTBXjDBXeJBXZLAAAABXbfAAEyBXdVAAEoAAD6BXgfAAEyBXiVAAEoAAD6AABUAAAIAABoBXojAABgBX0lBXzFBXwLBXtHAAGQBXvDAAFWAABUBXyDAAFWAABUAAAKAAB0BYRFBYQHBX7RBX6TAAAwAAB4BYPlBX-jAAIUBYCNBYBDAACcAABUBYKJBYFLAABIBYJTBYIpAAGYAAHcAAB4BYOpBYNTAAGYAAB4AAEiAAB0AAEEBYtTBYsRBYrlBYWjAABqBYqVBYhJBYaLAAAeBYcNAABGBYgfBYfpAACuAAGyAAFsBYpHBYkpAACuBYoNBYnDAACcAABUAAEiAAEEAAIGAABoAAAKAAB4Bj0fBdJhBYynAAAsBa4lBZlRBY2TAABwBY4VAACOBZAFBY7BAABoBY9HAAGWBY_PAAB0AAAIBZMNBZDLAACCBZLJBZGjAAFoBZKHBZJDAACGAAB6AAI2AAAYBZYHBZRjBZQDAACIAAB6BZXJBZWLBZVDAACEAAB6AAEIAAEKBZkjBZjLBZcJAABOBZiDBZfBAABUBZhPAAB0AAAIAAAGAAACAAI2BZ7HBZoFAAGWBZ6DBZrjAACIBZzNBZuBAAA4BZyPBZxTAACKAAFGAAAKBZ5TBZ2PAACKBZ4BAAA4AAAKAAFGAAB6BahFBZ-BAABoBaSPBaBTAACKBaRjBaKJBaFNAAFoBaHLAABOBaJVAAByAAASBaMVAAByBaQNBaPLAACCAAAYAAB-AAFGBagjBadJBaWNAAFoBaYLAABOBacVBabpAACWAAFUAAASBafDAACYAAHIAAFMBa3jBauNBalJAAFoBapPBaoTAACKAAAwBatBBasDAABUAAB6AAAKBayPBaxTAACKAAAwBa2BBa1DAABUAAB6AAAKAAI2BdIjBbrHBbGTBa9PAACKBa_BAAA4BbBDAACIBbFRBbEFAAAwAAB6AAHIBbqRBbVNBbKJAAFoBbOPBbNLAACkAAAYBbQBAAA4BbUFBbTLAAGUAAAYAAICBbbPBbYFAAEQBbaDAACIAAB6BbdBAAA4BbpFBbmLBbhDAACIBbjJAAH6BblVAAH4AAAQBbopAACWAAGGAAICAACsBcHPBbuTAACKBcGRBcFFBb8JBbzNAAFoBb1BAAAKBb3LAAAqBb5VAAByBb7pAACWAAGGBcELBb_VAAByBcBNAACkBcDDAADQAAAGAAAYAAGQAACsBdHFBcuBBcZJBcMNAAFoBcURBcPDAABUBcRLAABEBcTpAACWAAGGBcWpAACWBcYLAABEAAGGBcjRBciLBcdNAADsBcfDAABUBchpAACWAACgAAAYBctLBcmpAACWBcsVBcpNAADsBcrDAABUAACgAAGCAAAYBdGRBc5JBcyNAAFoBc4TBc1LAAH8Bc3pAACWAAGGAAAIBdFLBdETBc9NAACqBc_DAADSBdDVBdCpAACWAACgAAAQAAAIAAAYAAFYAAGQAABsBgVPBeOBBdNHAAA4Bd5FBdQRAAAKBdSVAAByBdolBdVTAACKBdfNBdYnAAI8BdejBdbJAAIYBddLAADsAAAYAAFGBdnJBdmLBdjjAABOBdlnAAI8AAFGAAASAAB-BdqTAACKBd4jBd3nBdyJBdvNAAIgBdxLAAIaAAASBd2LBd1NAADsAAB-AAAYAACsAABsBd7TAACKBeNRBeGlBd_VAAByBeBnAACwBeFjBeEDAAImAAB6AAI2BeMjBeLDBeKnAAA2AAGQAAB6AABsAAAwBfoFBeRTAACKBe1RBeUVAAByBeWHAAEQBeiNBehnBealAACwBeeJBedjAAIgAABsBegLAACkAAAYAAEEBeujBenlBemnAACwAAEEBetJBesLBerDAAAAAAJQAADkAADiBe0JBezLBeyDAAAAAABUAADqAADoBfTlBfOjBfDJBe-NBe7nAAIgBe9HAAIWAAEEBfALAABOBfCVAAByAAASBfFVAAByBfNNBfMLBfJnAAIeBfLHAAGUAAEEAAAYAAB-BfSHBfRnAAGQAAFGAAFcBfVVAAByBfnjBfmnBffNBfaJAAIgBfeHBfdLAABiAAAYAAFaBflLBfkHBfjDAAIEAAJQAAFaAAASAACsAABsBfqTAACKBgARBf_lBfuVAAByBf-jBfxnAACwBf3LBf2HBf1DAAJGAAB6AAEEBf9NBf8DBf7HAAJGAAEEAAB6AAGsAAI6AABoBgUlBgTnBgSjBgLJBgGNAAIgBgIVAAByBgKLAABOAAASBgNVAAByBgRNBgQLAAIeAAAYAAB-AAI6AAGwAABoBiHBBhKFBgxRBgaTAADYBgwnBgdlAAI8BgnNBggHAAA4BgmjBgjJAAIgBglLAADsAAAYAABsBgpVAAD0BgvjBguJBgtLAAIaAADKAAESAABsAAB4BhJlBg0nAAI8BhIjBg7NBg4JAAIYBg6LAADsAAAYBg9pAAGgBhHLBhGTBhBHAAA4BhDDAACYBhFJAABOAACgAAB4AAHcAADGAAB0BhMHAAA4BhsjBhRnBhQDAAA2AAB6BhrTBhqlBhZpBhWRAACuBhYDAAJMAAB6BhjLBhcJAABOBhiNBhhVBhgDAAJOAAB6AAIGAAJKBhpNBhoJBhnDAADyAAB6AAAYAABmAAGQAAB4BiGnBiFlBiERBhxTAACsBh7LBh6DBh1NAAIeBh3JAAJEBh5VAAGCAAD2AAB6BiDJBiCDBh_VAAGCBiBNAADyAAACAAB6AAAYAADGAABsAAI2BjfRBi0FBijHBiMTAAAwBiinBiXNBiQLAABiBiWJBiTDAACGBiVjAAIgAABUAAAYBiZVAAAyBiblAAGQBihJBigjBifDAAIEAAJQAABsAAESAAB4BiznBiyTBinlAACsBixDBiuJBirNAAD8BitjAAECAABsBiwjAAECAABsAAJQAAAIAAEEBjelBjJnBi4TAACsBjANBi_jBi8JAAIgBi-LAAIeAAAYAAI6BjCVAAGCBjILBjHJBjGjAABOAAI6AACQAAA6BjdjBjcTBjTLBjONAACqBjSHBjRDAAJIAAB6AAEEBjbVBjWpAACuBjaHBjZDAAJIAAB6AAEEAAIGAAB4AAI6AABoBjzFBjylBjxjBjsnBjpNBjmJAAIgBjoLAAIeAAAYBjrDAACYAAHIBjwHBjvDAACYAAHIAAEEAADGAAB0AAAKBlAnBj3hAAAsBknRBkKlBj7PAACwBj9TAACsBkFFBkAHAAGQBkEjBkDBAAI8AAAIAADuBkJBBkIHAAA4AAHmAACMBkgFBkRHBkOVAAAyBkQPAAEQAAD6BkZBBkUPAAAKBkYjBkXVAAD0AAD6AABsBkfTBkejBkdDAAECAAJQAABsAADgBkmBBkljBkkDAAA2AAB6AABsAABoBk_TBkqPAACKBk-jBk9lBk4FBkzLBkwDAACYBkyBAAI8AAHIBk1DAACYBk3BAAI8AAHIBk8DBk7BAAA2AAAKAAB6AAB0AADGAACABm4lBl7RBlYhBlNHBlGFAAGWBlIPAAB0BlKBAAA4BlMTAABwAACMBlXFBlWjBlRPAAB0BlTBAABoBlVTAABwAAAIAAEGAABkBl2FBlfPBlcHAAEQBleBAAAKAAEEBl1TBl0VBljHAAAwBlzjBlqNBlnJAAFyBlpLAAASAAAYBlspAACuBluDAACYBlyJBlxBAAD0AAEEAACgAAEGAAIGAAB4Bl6HBl5BAAA4AAHkAABkBmtFBmsjBmJhBmAHAAGWBmCDAACYBmITBmFPAACKBmHBAABoAAHIAACABmNPBmMTAACKAACABmrTBmcLBmbVBmSDAACYBmaBBmVHAAA4BmXJAABOBmZNAAI-AAE-AAHIAAFOBmqVBmppBmgDAACYBmoBBmjHAAA4BmnJBmmNAAIuAAFsAAAYAAHIAAIqAAFOAAB4AAEGBm3TBmwPAACKBm2BBm1jBm0HAAA4AABkAAEGAAAKAACAAAEOB2fZBzCfBp_jBm-nAABgBn4HBnZTBnMRBnDlAABqBnLhBnGPAABKBnIFAAAwBnKBAADcAAAmAABQBnQhBnPPAABKAACmBnYlBnTFAAHMBnXBBnWPAAAIAACmAAAmAABQBnrhBnglBndBAADcBnfFAAIUAAAmBnqRBnpPBnkVAAD-BnmBAADcBnoFAAISAAAmAAEUAACsBn3RBn2PBnxFBnwlAAIUAABQBn1BBn0lAAF4AABQAAAmAAB4AAHuBpURBonlBn8TAABqBoOPBn_hAAB0BoNFBoCDAACYBoKJBoFLAABOBoHNAACSBoJBAAAKAAEEBoMBAAAKAAEEAAHgBomFBohVBoaLBoTJAAAgBoVDAACYBoXpAACoBoZNAAASAACgBocpAACoBoghBofBAABoAAAIAAB4BolhBokBAABoAAAIAAB4AADABpThBo6PBorTAABKBo5FBo2LBovJAAAqBoxDAADQBozNAADCBo1BAAAKAAEaBo4BAAAKAAEaAAGQBpSFBpRBBpGJBo_NAACSBpBLAABEBpFTBpEpAACoAAGGAAEUBpIDAABUBpKpAACoBpQNBpPLBpOTAACqAAEUAAHGAACgAAEaAAGQAABQBpghBpfPBpYTAABKBpelBpdBBpcFAABoAAAwAABMAACsAACmBp-TBp9BBp8lBptNBpmJAACSBpsFBppDAACYBprLAAC8AAH0AAHgBp7PBp6FBpxDAACYBp3LBp0JAAA-Bp2pAACoAACgBp5pAACoAAIAAAHgAACmAABQAAEEAAHuBtrDBqCHAACcBsQFBrDRBqYLBqHNAAEmBqJJAAAABqVnBqMlAAFWBqUhBqPBAAIkBqRTAAEyBqTVAAEoAAEsAABQBqXVAAEoAAEKBqulBqbnAAFWBqdVAAEoBqjBBqgPAAAKBqihAABoAAIGBqnNBqmJAACSAAEgBqtPBqsJBqrTAAEyAAEqAAEKAAAkBrCJBqxNAACSBq7BBq0PAAAKBq6hBq3TAAEyBq5VAAEoAAEWAABQBrBnBq-TAAEyBrAVAAEoAAEqAAEaAABOBr_lBrGnAAFWBreBBrdPBrQNBrLLAAEmBrNhAABoBrPJAACSAAE4BrYJBrTLAAAABrVhAABoBrXTAAFmAAHuBrcpBrbVAAFwAAEKAAEiAACmBrmNBrlhBriLAAEmBrkJAACSAAEgAAEEBr0LBrzhBrqJAAAABryVBrxpBrwPBrvTAADIAABMAACmAAEiAAEKAAEEBr-VBr9pBr8hBr7PBr6TAADIAABMAACmAAEEAAEcAAASBsPhBsInBsHPBsEBAAIkBsGTAAB4AABMAACmBsOBBsNVBsMPAAFwAACmAAGCAAEaAABQBtqBBtHTBsonBsVPAAFmBsnRBsYlAACsBsgJBsbLAAAeBsdNAACSBsfhAAIkAABQBsmLBsjNAACqBslhAAIkAABQAABOAACmBs2JBszRBssLAAAeBsuNAACSBsylBsxpAACuAABmAAGQBs1PAAFmAACmBtGLBs9NBs6RAACqBs8PAAFmAACmBtFpBtAPAAFmBtElBtDRAACuAACmAAGQAAEiAAG4BtZhBtKnAAIkBtYlBtXRBtUJBtPLAAH-BtRNAACSBtTPAAB0AADABtWPAAB0AADAAAAwAAGQBtpPBtoRBtjJBteVAAFwBtilBthnAAJCAAHgAABQBtnlBtmnAAJCAAHgAABQAAAwAADAAAAmBxThBwIlBvDRBucnBuBLBtyNAAIeBt0TAACsBt2VAAGCBt8BBt5HAAEEBt7JAAJAAAAGBt-JAAJABuAPAAB0AAAQBuPFBuEBAABoBuGVAAGCBuITAACsBuMNBuLJAACSAAGSBuOPAAB0AAEWBuRPAAB0BuTVAAGCBubNBuaBBuXTAACsBuZHAAEEAADAAAAmAAEuBvCHBuxBBugTAAFaBuiVAAF6BuqNBulLAAF-BunFAABoBupJAACSAAAABuwJButLAAF8BuvPAAB0AAEWAAEKBvBFBu0TAAAwBu2VAAH4Bu8NBu5LAAGUBu7JAACSAAGSBvAJBu_PAAB0AAGOAAEKAAAmAAIEBvrFBviHBvVLBvINAAGUBvKJAABIBvUPBvNnAAGQBvTpBvQTAABaBvSVAAF0AAEKAAEiAACmBvhPBvYBAABoBvaTAABaBvcVAAF0BvgNBvfJAACSAAGSAAASAACmBvkBAABoBvqnBvpPBvoTAAB4AABMAACmAAIEBwHPBv0nBvvTAAB4BvzHBvyBAAEEAAAmAAAwBwGHBv7JBv6BBv5TAAAIAAECAAAmBwBNBwABBv_TAAAIAAECAAAmBwFVBwEBAAAcAAAmAADwAAIEAACmBw2nBw1BBw0FBwjRBwYLBwPNAAIQBwRJAAIMBwTVAAIOBwVTAAGwBwXHAAEEAAAGBwaVAAIOBwcTAAGwBwiJBwfNAACSBwhPAAAKAAEWAABOBwtLBwmNAAIQBwsPBwpTAAB4BwrHAAEEAAJIAACmBwzPBwwTAAB4BwyHAAEEAAJIAACmAACYAABWBxSHBxLRBxKFBxBLBw8NAAGUBw-JAABIBxAVAAH4AAEKBxJJBxETAAAwBxIPBxHBAAAKAABWAAEUAABOAACYBxRPBxQTBxPBAAAIAABWAACsAACmAAIEBzBFByKRBxxLBxkHBxZNAAGUBxbJAABIBxdVAAH4BxhPBxgBAAAKAABUBxjTAAAwAAD2BxwnBxvlBxoTAACsBxqVAAGCBxsNAAIeBxuJAAJAAAAGAABQAAIEByJlByAnBx1VAAGCBx3TAACsBx7PBx6BAAAKAABUBx_NBx-HAAGQAAB8AAEWByIHByDTAAAwByHPByGBAAAKAABUAAB4AAIEAABQBzAlByrnBycLByPHAAGQBybPByaBByTNAAIeByVJAAJAByXTAAICByZVAAIcAAAGAABUAACmByqPBypBBygVAAIcByiTAAICByopBynJBymNAACSAAASAAE4AAHsAABUAACmBy_HBy-PBy1JBy0TByxLAABIByzBAAAIAABUAAHuBy9LBy4NAAGUBy8pBy7TAAGYAAHuAAEiAAE4AACmAAIEAABQAAC6B1WRB0HlBzyFBzPHBzInAAGQBzKTAAAwBzOPBzNhAAB0AAGqAADEBzZnBzSTAACsBzUVAAGCBzYPBzXBAAAKAAEkAADEBzxhBzcPAAB0BzwVBzvTBzkJBzhLAAAeBzjNAABGAAFsBzmpAACuBzsNBzpDAAEoBzrjAABqAAIEBzujAABqAAEiAADEAAE2AAGqBz8nBz1TAACsBz7PBz6BBz5HAAFYAAHmAAAmAADEB0GHB0FhB0EBB0BPAAB0B0DTAAFaAADEAAAmAAGqAABkB1VnB06FB0hVB0MHAAAyB0ghB0PBAAIOB0fTB0SjAABgB0cLB0VJAAAeB0XNAAASB0ZPAAB4B0bDAAEoAABWB0eDAAEoAABWAAEkAABQB05hB04PB0ljAABgB0nBAAAKB0pTAAB4B0zLB0yHB0xpB0uNAABmB0wDAACcAABWAAEMAAEkB03HB02DAACcAABWAAEkAAE2AABQB1UBB1ThB1CPB0_HAAEEB1BTAAB4AAHmB1EjAABgB1GHAAEEB1STB1PLB1OVB1LJAAAeB1NDAAIkAACYAAE2B1RDAAIkAACYAADAAABQAAAmAAEOB2eTB2dPB14nB1bhAAB4B13lB1oFB1fHAAGQB1hjAABgB1nVB1kBAAICB1mDAAFWAABUAAFOB1qjAABgB12BB11VB1uHAAAIB1yJB1xDAAFwAAC6B10DAAFwAAC6AAFOAAAmAABQB2chB2FHB2ElB19jAABKB2DVB2ABAAAIB2CFAABaAAAmAAFOAAEOB2blB2aFB2JjAABKB2RJB2MLAABSB2QVB2PNAABGAAFsAAFOB2ZNB2UBAABoB2YVB2XLAADKAAEgAAFOAAIgAABkAAEOAAGqAACmAACAB8VhB5EPB4HBB3KnB2lHAAEEB2nTAAB4B2xRB2qFAAAKB2slAAB0B2wjB2vDAABUAAB6AABsB3JFB20lAABoB3IfB2_LB24NAAIQB2-jB27JAABEB29VAAIGAAB-AABsB3HJB3GjB3DNAAIgB3FVAAIGAAASAABsAAAYAACAAAAwB3elB3NRAAB0B3PFAABoB3XHB3STAAAIB3WDB3VjAABUAAFGAAB6B3dTB3cjB3bDAABUAAB6AAI2AAAwB4GjB3nRB3iFAAAKB3mHB3lDAABUAAB6AAGQB4FTB3qHAAAIB4EFB35LB34VB3vNAAA6B3xDAABUB3zJAABEB33fB32pAADIAACgAAEOAAGCB4DfB4CVB4BJB3-NAAD2B4ApAADIAAGGAAAYAAGCAAEOAAGQAACsAABsB5DFB4sHB4XlB4MRAAB0B4OTAABaB4QnAAGQB4WfB4VjB4UDAACYAAA0AAFGAACAB4dRB4cjB4bDAADQAAA0AABsB4jnB4ijB4hDAAIEAAA0AABsB4rfB4qjB4pTB4oDAAB8AAA0AACsAABsAAEOB44nB4vTAAB4B43RB4ylAAB0B42DB41jAADQAABsAAA0AABMB5ClB47RAAB0B5BTB5AjB4_DAACYAAA0AAFqAABMAAEaAAAmB7SBB7RRB6eTB5dlB5KFAABoB5MHAAFaB5OnAACsB5cjB5TLB5SDAABUAAB6B5XNB5WDAABUAAB6B5bfB5apAACuAABmAABiAAI2B59FB5gnAAGwB5qNB5pfB5kLAACqB5oJB5njAAIKAABsAAAYAAEOB58jB53LB5uJAABEB52fB5xHAAAwB5zDAABUB51pAAIIAACgAAEOB57fB56pAAIIAAGGAAEOAABsB6djB6UNB6LJB6EHB6DDAABUAAB6B6KnB6HpAAEiB6JfAAIgAAEMAAGQB6TLB6OfAACqB6SnB6RDAABUAAB6AAEOAAAYB6YnB6XDAABUAAB6B6cfB6bDAABUAAB6AAEOAABsB64HB6hnAAEEB63lB6kVAAF6B6wNB6vfB6ujB6pJAAFkB6rFAABoB6tDAABUAAB6AAEYAADEB62JB61LB60jAABOAAEYAAEWAAAMAAEUB7QFB67lAABoB7PnB6-VAAIOB7INB7HfB7GjB7DJAAIgB7FLAAIQAAAYAABsAADEB7OJB7NLB7MDAAAAAAB2AAEWAAAMAAEUAADAAACmB8URB8TFB70HB7XTAAAwB7ZVAAH4B7zfB7sNB7jnB7eLAABiB7iJB7hDAACGAAA0AAAYB7rjB7oJB7nDAACGAAA0B7qLAAGUAAAYAAEYB7yJB7xLB7wDAAAAAAA0AAEWAAAMAADEB8STB8JnB74lAACsB8IDB8FJB7-NB79jAAECAABsB8ALAAAAB8EfB8DjAAECAABsAAFsB8HjAAECAABsAAA0B8RlB8QjB8PVB8ODAACYAAA0AAAkAAFqAAEaAAAIAAAmAACmB_zlB-knB9VRB82FB8bHAAGQB8dTAACsB8lPB8gBAAAKB8kjB8jDAACYAAA0AABuB81jB8oVAAGCB8wNB8vfB8sJAAIgB8uDAACYAAB2AADEB80JB8zLAABOAAEWAAAMAABuB84TAACsB9UBB9BPB88HAAFYB9ADB8_jAAImAABuAAB6B9TjB9SHB9FVAAGCB9NNB9KJB9JfAAIgAADEB9MDAAIEAAB6B9RLB9QJAABOAAAMAAEWAADAAABuAAAmB-jPB-GFB9ZHAAGQB9tTB9sjB9dBAAICB9nJB9kNB9hpAAEiB9jDAACYAAA0B9mDAACYAAA0B9rLB9qDAACYAAA0AAAYAABuB-FBB96LB9xVAAIcB95fB90NAAIeB94JB93jAABOAABuAAB-AACAB-EfB-DJB-CjB9_NAAIgB-BVAAIcAAASAABuAAAYAACAAABMB-iBB-NTB-MjB-LDAAGOAAB6AABuB-hfB-gHB-fDB-YJB-TNAACGB-VVAAAcB-XLAAHGAAASB-aVAAAcB-eLB-dNAAIeAAB-AAAYAAB6AAAwAACAAAAmAACmB_yjB_DRB-0FB-xHB-qTAAAwB-wPB-tBAAAKB-vDAACYAAA0AAB4B-zDAACYAAH2B_CHB_BBB-6PB-5DAAImAAB6B_ATB-_VB--DAAJIAAB6AAIGAAB4AAAmAAHgB_xTB_qFB_pPB_mHB_XLB_ONB_LVAAACB_NfAAGUAAFOB_QJAABOB_WVB_TBAAAIB_VDAACYAAA0AAGuB_lJB_eNB_bDAACYB_dBAAAIAAA0B_kVB_hBAAAIB_jDAACYAAA0AAASAAAYB_oDAACYAAH2AACmB_wBB_vHB_uPAAAIAACmAAHgAAAmAAHuAABuAABQCQ6lCIxRCDMFCAxTB_6HAAAwB_8nAACsCAghCAXjCAAPAAB0CACBAABoCAWVCAFDAACYCALNCAILAAASCAKJAAFyAAGmCARJCAOLAABOCAQpAACuAAGiCAVfCAUXAAGIAAA4AACGAAAcCAZBAABoCAfZCAeDCAdXAAFAAAA4AAIEAABgCAwXCApjCAoBCAlZAAG6CAnDAACYAACcAAEECAvZCAuBCAtDAAA0AAIEAAEEAABgAAAsCCBPCBYnCA1BAAAKCA3HAAGQCBXXCA6hAAB0CBKjCA9ZAAGACBHNCBEJCBBVAAEKCBDDAACYAACcCBGDAACYAACcCBJDAACYAACcCBWZCBNVAAGCCBRNCBQDAAFCAABUCBVJCBULAAAWAAC-AADoAADcAAA4CBkjCBbhAAB0CBjXCBeZAAGACBgDAACYCBiBAAAKAAIkAAAsCBmhAAB0CCAXCB_ZCBwJCBrLAAAWCBtBAAAKCBvDAAFCAABUCB2NCBzBAAAKCB1DAAFCAABUCB4DAAFCCB-HCB9pCB8VAAGKAAEKAAEiAAIEAABgAAAsCDLXCCihCCFBAABoCCJnCCIHAAGQAAAICCdjCCMDAACYCCYVCCTLCCQZAABuCCSfAAGIAAFmCCVfAAGICCXZAABuAAFmCCcHCCbZAABuAAFwAAAICChZCCgDAAFAAAGOAABgCDKnCC_jCCmHAAGQCC0NCCtJCCqVAAEKCCspAAEiAADICCzBCCwZAAG6CCyDAACYAACcAAAICC2DAACYCC4VAAGCCC-JCC9BCC8LAABOAAC-AAAIAAAGCDBHAAGQCDJZCDEVAAGCCDIBCDHDAAA0AAB8AAAIAABKAAB4AACKCF0LCEVnCDQTAACsCDwPCDvHCDUhAAB0CDkjCDXJAABOCDZBAAFYCDjXCDcZAAGACDeVAAGCCDiNCDhDAAIEAAB6AABGAAAmCDmBAAFYCDuXCDtZCDqVAAGCCDsDAAHeAABUAAI6AAAmAAAiCEUXCETBCESHCEDZCD2hAAEECD4JAAGECD6jAAFqCEANCD9VAAASCD_pAAGGAADICECVAAGCAAD2CEFhAAEECERjCEIJAABOCEONCELVAAASCENDAAIEAAB6CEQDAAIEAAB6AABKAAAiAABCAACKCFbhCE4jCEZPAAB0CErTCEqHCEdBAAFaCEpVCEgJAABOCEiDAAJICEkNAAASCEoXCEnZAABuAAB6AAAmAAHWAAAiCE3BCE2XCEvJAABOCExDAABUCE1HCE0ZAABuAAB6AAAiAACKAABCCFaHCE7PAAB0CFLTCFIVCE_NAAASCFHZCFEJCFDDAAG8AAAuCFGpAACuAAEiAABgCFKBAAFaAAHWCFZBCFYZCFXXCFQJAACaCFUNCFTDAAA0AAAuCFWDAAA0AAAuAACKAABgAABCAAAiCFzXCFyBCFtjCFmTCFlHCFiZAAHYCFkDAAJIAAB6AAAiCFsPCFpDAAImCFrZAAGAAAB6AAB4CFxZCFwDAAA0AAAuAABgAAI4AAAsCIwHCH3BCGcnCF5PAAFYCF7TAACsCGbXCGMZCF_hAAEECGHNCGCjAAFqCGGJCGFpAAEeAADIAAFECGJjAAFqCGLVAAGCAAC-CGWNCGPhAAEECGVjCGUJCGTpAAEiAADIAAAYAABKCGafCGZVAAGCAAC-AAC0AACKCHOjCGnTCGghAAFaCGmXCGjZAAHYCGlDAAJIAAB6AAAsCG9PCGyNCGrhAAB0CGxXCGuDAAImCGwZAAGAAAB6AAAsCG0DAAImCG8ZCG7fCG4XAAGACG6hAAB0AAAsAAC0AAB6CHNXCHMhCHHNCHCDAABUCHGJCHFZAABuAAB6AAAACHJZAABuCHLDAABUAAB6AAB4AACKCH2ZCHfNCHYXCHVTCHUDAAA0AAAuCHXDAAA0AAAuCHehCHbTAAFaCHdPAAB0AACKAAAsCH1JCHsXCHrfCHkTAAEkCHqVCHnPAAE2CHphAAGIAAB4AAC-AAC0CH0hCHvPAAB0CHzVCHyTAAFaAACKAAByAAAsAAI0AABgCIvXCIQPCH7hAAB0CIPnCICZCH_jAAGACIBDAAHeAABUCIKNCIJjCIIJCIHDAAIEAAB6AAAYAAI6CIOfCINVAAE2AAC-AAC0AAI4CIuVCItTCIUnAACsCIgjCIfhCIYfAAGICIeNCIbJAAFyCIdDAAJIAAAAAAC0AAI4CIsZCIrhCIkpAACuCIqNCIpDCIoJAAAGAAI0AAAuAAGiAAI4AABgAABCAAHWAAAmAAAiCObFCLoLCJxhCI2BAABoCJSHCJRTCI6PAABaCJQXCJJZCI-nAAGQCJAJAACaCJCfAACyCJIVCJFNAAACCJHjAABuAAIgAAC2CJLnAAGQCJPjCJODAACYAAHIAABgAACmAABcCJwPCJvXCJuTCJtVCJiZCJZjAABuCJbnAAB4CJdJAACaCJfNAADKCJhfAADEAAIgCJknAAB4CJsjCJnJAABOCJpfAADECJrDAACYAACcAABgAAC2AABcAAA4AAFeCK9nCJ0HAAGQCKYPCKXTCJ4BAAICCKGjCKFXCJ8fAADECJ-JAABOCKEVCKBZAAEYCKDDAACYAACcAAC2AAA4CKWXCKJfAADECKVZCKUVCKPNCKODAAFgAABUCKTJCKSDAAAAAABUAAFkAAC2AADcAAA4AABcCK0jCKzXCKyBCKdJAABOCKnfCKgZAAEGCKiNAAIeCKmVCKlDAACYAACcAABGCKpDAACYCKxTCKwNCKvVCKuZAAG6AACcAAC2AACGAABcAAFeAACmCK8XCK7ZCK6BCK5DAAA0AAGkAAFeAADGAACmCLnXCLmPCLlTCLWZCLNBCLMVCLFNAAA6CLHfAADECLJjAAG6CLLJAAGcAAIgAAC2CLVHCLUVCLRjAAHOCLTDAAB2AABUAAC2AAEECLkjCLjVCLgBCLbNAAA6CLdfAADECLfJAABOAACSCLiDAACYAAIkAAC2AABgAABcAAIoAAAsCOaTCNFPCMMHCLthAABaCMJXCLwfAADECMINCL9ZCL8VCL1BAAAICL3jAAHOCL5JAAAMCL7DAAB2AABUAAC2CL_nAAGQCMHjCMGVCMDDAACYCMFBAAAIAAIkAAC2AABgAAC0CMLnAAGQAAAsCNEVCMjnCMQhAAB4CMSBAAICCMiXCMVfAADECMhNCMcjCMZJAAEKCMbDAACYAAGmCMgZCMfJAAAMAAFiAADcAAC0AAA4CM1XCMmfAADECM0NCMvZCMqJAAAMCMujCMtDAACYAAGmAAI0CMzjCMyDAACYAACcAABgAAC0CNDhCNAjCM5DAACYCM_JCM8NAAD2CM-BAABoAAA4AAGmCNCBAABoAAA4AAAsAAC2COZVCNmhCNjHCNiXCNLfAACyCNhNCNUZCNPJAAGaCNRBAABoCNTDAAFAAAAaCNejCNdJCNYnAAEKCNaBAABoCNcDAAAGAAHIAAAYCNgnAAGQAABgAAC0AACmCNlBAABoAAFeCN6jCN5nCNqHAAGQCNwNCNtJAAEKCNvDAACYAAGmCN4fCN3XCN0ZAAEGCN2DAACYAACcAACmAAC0AAIoCOYXCOLHCOGNCOFZCOEJCOBBAAGeCODDAAAGAABUAAAqAADGCOKfCOJpAAGYAAGiAAC0COXBCOWZCORNCOQDAAA0AAGkCOVfCOUpAAGgAAGiAAC0AADGAAFeAACmAAC2AABcCQ5HCPgBCPfTCOgPAAAICPeXCO_ZCOqhCOlnAAEECOnjAABuCOpDAAA0AAAuCO-nCOtfAAEkCO3NCOyJCOxVAAGeAAC2CO0jAAFqCO2DAAA0AADQCO9LCO6JAAGECO8jAAFqAAFKAAC0AAIoCPZjCPYVCPPNCPIJCPFnAAEKCPHhAADoAAIoCPODCPLhAABUCPNnAAIEAAIoAAB6CPRfAAEkCPXLCPWDCPVJAABOAACSAAB6AAC0AAC2CPdnCPchAAEEAADGAABgAACmAABcCQ4PCQ3XCQ2TCQPhCP8ZCPnfAADECP7VCPyNCPrJAAAMCPtnAAB4CPvjAABuCPxDAAB2AAAuCP0nAAB4CP6LCP3jAABuCP5JAACaAAIgAAC0AAC2CQOVCP_nAAB4CQNjCQCfAADECQINCQFJAAD2CQHDAAB8AAB6CQMLCQLDAAB8AAB6AAC0AABgAAC2CQ1nCQkZCQTfAADECQdNCQcVCQXJAAAMCQZjAAEYCQbDAAB2AABUAAC2CQjLCQgDAAB2CQijAAEYAABUAAC0CQ0VCQzjCQuJCQpNAAEKCQrLAABOCQtfAADEAAC0CQwfAADECQyDAAIEAAB6AAI6AAC2AAI4AABcAAAmAAAKAAAiCcanCYBhCWyRCVHFCR4BCRBTAAGwCRhNCRILCRFVAAASCRHpAAGyAADMCRWjCRPJCRMVAAEKCROpAAEiAADMCRRPAAAKCRVXCRUZAABuAAAYAACKCRgZCRZPAAAKCRfXCReJCRdpAAG0AADMAABOAACKAABsCRjVAAIOCR3LCRuJCRnjAABECRrXCRqZAAGcAABsCRtPAAAKAAByCR2jCR1ZCRyXAABuCR0PAAAKAAByAABGAAE8AAC-CTwjCSxPCR8TAAB4CSUNCSBJCSApAAEiAADMCSNHCSGLCSFpAABmAADMCSMZCSJXAABuCSLDAADQAAGSAAAYCSTXCSQZAABuCSSDAADQAACcAAA4CSgfCSXZAAEGCSZVAAIGCSbDAADQCSfJCSeLAAAqAAC-AABGCSwLCSrHCSkJAAAqCSmDAADQCSqZCSpXAABuAADyAACSCStDAADQCSvJAAAqAACGAAC0CTXHCTINCS7JCS2DAAIECS4fAAIgCS6pAAEiAADMCS9TAAAwCTHXCTAZAABuCTGLCTDfAABiCTFpAABmAADMAAAYAACKCTUXCTLfAAGqCTTLCTODAAIECTQZAABuCTSJAAG4AACSAAC0CTWVAAAyAAByCTvXCTafAAGqCTmNCTlpCTeJAAEiCTkTCThLAAHACTjDAAECAAGmAAAIAADMCTuLCTrDCTqTAAECAAAICTtZAABuAACcAAC0AAA4CUgNCUNXCUMZCT5JCT2VAAGuCT4pAAG0AADMCULLCT-PCT9pAAHcAADMCUEHCUBfAABiCUDpAABmAADMCUKTCUHfAACqCUJpAAHAAADMAAAIAABOAABsCUfHCUSLCURpAABmAADMCUeDCUdJCUWTAAAwCUYVAAAyCUcPCUbpAACgAADMAAByAABOAABWAAA4CU8JCUvXCUuZCUrLCUmPAAAWCUoHAAHaCUqTAAG2AAAICUtfAAGqAAC0AABsCUzLCUyDAAAAAABWCU7VCU6fCU5pCU4HAAAyAAA4AADMAAC0AAC-CVGVCVFfCVAXAAGqCVEpCVDHAAAyAAA4AADMAAE0AAE8CWxHCWEjCVtPCVMTAAB4CVcNCVRJCVQpAAEiAADMCVTBAAEECVbXCVWZAABuCVaLCVZpAAHcAADMAAAYAAAmCVifCVfZAAEGCVhDAAIEAAB6CVsLCVlBAAEECVrXCVoZAABuCVqJAAAqAACSAAAmAAC0CVvBAAEECWDXCVyfAAGqCV8NCV7VCV2JAAEKCV4DAAIECV6LAAASAAAAAAHWCWCLCV_ZAABuCWBDAAIEAAB6AAC0AAAmCWGBAAEECWwXCWdPCWcZCWVNCWQJCWNVAAAUCWPpAAG0AADMCWULCWTpAAHcAADMAABOCWXfAAGqCWbLCWaJAAAWAAE0AAC0AABsCWvZCWgfAAGqCWoNCWnVCWkJAAGuCWmLAAASAABOAAHWCWuLCWtJCWsTAAG2AABCAAE0AAC0AABsAAAmAAAiCYATCW1PAAB4CX_VCXijCXNHCW6BAAEECXMXCW9fAAGqCXFNCXAJAAEKCXCDAAIECXEZAABuAAHICXLLCXIDAAIECXKZAABuAAHIAAC0AACmCXhXCXQZAABuCXcJCXTNAAEKCXVfAAGqCXbLCXaBCXZDAABUAACcAAFeAAC0CXgDCXfBAABUAAFeAACcAACmCX-ZCX9XCXqHCXnBAAEECXpDAAH2AAImCX8BCXzNCXyFCXvLAAGsCXxJAAGuAABOAAAiCX1fAAGqCX7LCX6JCX5FAAGcAAAiAAE0AAC0AAFeAACmAABsAAC2AABcCcZXCbGPCaHHCZKZCYVTCYIBAAAICYKfAADECYMjAAEYCYQNCYPDAAB2AABUCYULCYTDAAB2AABUAAC0CZJRCYcjCYZFAAG-CYbBAAFqAABoCY4LCYrFCYgJAAAWCYoNCYjBAAAKCYlVAAASCYnpAABmAADMCYqVAAAyAAE8CY3BCYuJAAAWCY0NCYxVAAASCYzpAAFUAADMCY2DAAA0AACYAABoCZENCY_BCY8DAAA0CY-FAAAKAACYCZDDCZCFAAFCAABoAABUCZIfCZHVAAE2AAC-AAC0AABcCaGjCZzRCZiNCZfFCZUJCZRDAAIECZTpAAEiAADMCZWBAAAKCZeLCZZTAAAwCZbVAAASCZdpAABmAADMAAAYCZhDAAIEAAB6CZwFCZpLCZmBAAAKCZoDAAIEAAJQCZvfCZsTAAAwCZuVAAAyAAC-AAC0CZyDAAIEAAB6CaFVCaETCZ3BAAAICZ5fAADECZ_NCZ8JAAEKCZ-DAAIEAAJQCaDLCaCDAAIEAAJQAAC0AABcAAC2AABsCarZCaORCaNFCaMBAAAKAADUAAAiCaqTCapVCaSfAADECaeNCaVJAAAMCadBCacFCaZLAAA6CabDAAA0AAGmAAAiAADUCaoLCanBCaiDAAA0CamJCalFAAGcAAAiAACGAADUAAC0AAC2AABcCbFFCbEBCavRAAAKCbDTCbCVCazfAADECa7NCa2LAAA6Ca6JCa5jAAEKAABsAAAYCbBLCbAJCa_DAAAAAACcAACSAAC0AAC2AABcAADUAAAiCcYRCbtHCbsTCbLFAAAwCbrBCbOfAAEkCbeNCbdpCbWJCbTjAAEiCbVDAACgAACYCbYLAAHACbcZCbbDAAA0AAAAAAAYAADMCbqLCbljCbiDAAIECbkZAAFqAAB6CbpJCboDAAG8AACYAAE0AAC0AABoAADaCcXTCcWFCcVBCbyfAADYCcGNCcFVCb-JCb3DAACeCb9pCb6jAAEKCb8ZAAGoAABsAADMCcALAAASCcEZCcDDAAA0AAGmAAAYAADWCcULCcNJCcKZAAGcCcMDAAAAAACcCcTVCcSZCcRDAAA0AACGAACSAADWAAC0AADUAAAiAADaAAB0AABQAADO"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2818
