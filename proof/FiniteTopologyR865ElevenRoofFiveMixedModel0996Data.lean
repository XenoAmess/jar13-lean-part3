module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0996

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1728, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [65], [130], [132], [514], [257], [68], [513], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1644, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨1801, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33545, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39824, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨6197, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6297, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨10409, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨11680, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21514, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33683, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10291, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049280, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨869, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨11104, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨403459, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787468, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590592, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨807068, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨36096, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨819212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨787205, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨53258, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53392, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21401, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨20682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨207018, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨21251, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1069200, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231434, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11578, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1626, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41018, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591104, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨13930, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7434, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11881, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622739, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1289, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34825, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨787606, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590995, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨823302, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨525504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589907, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557146, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656394, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786636, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨655562, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨590857, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656131, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨786518, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7568, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12444, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨442474, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11212, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨207004, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨969, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨18633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨403609, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨589925, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨787616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨53414, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393386, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨807082, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨418960, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525420, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655462, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20582, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨19621, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨525402, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799754, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨412821, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537706, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667744, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨602211, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨347296, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216208, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798800, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨798922, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨12458, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19200, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨537955, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (0,8), (4,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨247952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216124, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198032, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197456, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393372, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨597002, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨25750, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨662537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1427, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353427, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨661605, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨19465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18533, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨36924, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231484, ⟨[(2,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362554, ⟨[(1,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346208, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362508, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨214105, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673845, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨673795, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨673945, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310778, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨804869, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨804915, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨805033, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1329203, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨51347, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209065, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18515, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨819350, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨394645, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585258, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412835, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨444579, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585244, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179658, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327731, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨379040, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340121, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656550, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688294, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591013, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51365, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442460, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180240, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1204272, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37478, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨450704, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418713, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨353289, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362656, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610357, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨197898, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404746, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231568, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430240, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨450570, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365872, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨329321, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364601, ⟨[(0,6), (4,6), (1,7), (2,7), (1,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨333830, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨38147, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨24662, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨346198, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨345193, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨624640, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365155, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1148928, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨333980, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1311328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨401001, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨823344, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨25861, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨793514, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨626741, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨206854, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1847440, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399529, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨349084, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346316, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨414981, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1572954, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414732, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446476, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614451, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨413900, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨399365, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365830, ⟨[(1,6), (2,6), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1120266, ⟨[(1,6), (4,6), (0,9), (1,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333994, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067155, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34963, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638547, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1648790, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1648652, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41110, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348259, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1331248, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1331206, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BH0PAdBNAHOnAAFfAAAmAD3HAAIVAACaAAKpAAAwABodAA9XAAOBAADUAAklAAZZAASJAAAqAAUDAABiAAWhAAEiAAYjAABGAAA4AAbFAACmAAdbAAD6AAjDAAgjAACoAAihAAEiAAFSAAD0AAwjAAnZAABGAApDAACoAArhAAEiAAvFAAubAADMAAD8AAB6AA6DAAzZAABiAA5bAA2FAADMAA4hAAEiAAB6AACKAA8hAAEiAAA4ABTZABADAABiABIlABDJAAAqABFFAACmABHLAADQAAAAABShABLjAABGABRFABOBAABgABQbAADMAAA6AAC6AAHCABnhABWBAABgABmDABfFABajAACoABcbAADMABelAACmAACKABhjAACoABlbABklAAD6AAHuAAA2AAAQAAHCACclABzjABsDAACoABuJAACwABwLAADQAByFAACmAAAAACJhAB2BAABgACIZAB5FAACmACBbAB8JAAEKAB-LAADQACADAAEMAAAAACHXACEJAAEmACGLAADQAAGMAAA2AAA-ACbXACMFAACmACaZACTJACQDAAAGACSBAAAYAAA4ACVLAADQACZBACYDAAAQAAAAAAFEAAA-AAF6ADMhAC1jACgBAABgACiDAACoACsZAClXAAC2ACrbACoJAACwACqLAAECAAFaAAGOAC0RACvJAACwACzLACyFAABkAAIKAAIIAAG0ADLZADAJAC5BAABgAC_bAC8FAADCAC-DAAAGAAC6AAGOADKLADDBAABgADJbADGFAABkADIDAAEOAAC6AAGOAAB4AAA-AD2XADnZADmbADVLADSFAABkADUBAAAcAAB6ADbJADYBAAAYADaFAADCAAB6ADhDADeBAAAQADgFAAD0AAB6ADlBADkFAAA2AAAAAAF4AAGOAD1jADqDAACoAD0FADzbADuBAAA2ADwLAABkADyJAACwAAF4AAGOAAIKAAA-AAF6AFNdAD6pAAAwAD8VAAAUAEoXAElBAEWDAENFAEChAAEiAEELAAE0AEGlAAFUAEIJAAFgAEKZAAAQAEMjAAFMAAB4AEPJAAFgAERZAAAQAEVbAEUlAAD6AAA8AADGAEgFAEZLAAE0AEblAAFUAEfJAEejAACwAAF2AAFQAEkZAEjjAABGAAF2AACAAEnhAAEiAAHKAFMBAFLhAE-DAE1FAEuLAADYAEwZAABqAEyJAACeAE0bAAGmAAAaAE3ZAABqAE5JAACeAE9LAE8bAAC0AADGAAE2AFGFAFBLAADYAFFZAFEjAABGAAF2AACAAFKZAFJjAABGAAF2AACAAAHCAACIAFPVAACaAFRpAAAwAGdDAGABAFtFAFghAFXjAAA4AFZlAAB6AFfZAFcLAADYAFeJAACeAAB4AAA-AFsXAFjZAAAQAFrjAFmlAAC6AFoLAADuAFqJAACwAAIIAAA-AAF6AF_bAF2hAFzZAFylAAD8AAA8AF1jAAA4AAA-AF-XAF5ZAAAQAF9lAF8jAAA6AAA-AAA8AAF6AACgAGcXAGRlAGMFAGFjAAC6AGLZAGIJAACuAGKhAAGyAAHKAAA-AGQbAGPhAAC4AAHKAACgAGbFAGabAGVZAAD0AGZjAGYhAAHYAAHKAAA-AAGOAAA8AACIAHNZAG4XAGpbAGojAGjJAACwAGllAACKAGnLAAECAAFQAAF2AG3lAG2FAGvBAGujAAHuAAF2AG1hAGyJAAEmAG0LAADQAAB0AAHKAACgAAGOAHMhAHLBAHEFAHDjAG-LAADYAHAbAAFSAHCJAACwAAB0AAF2AHKbAHJlAHIjAACKAAF2AAA8AACgAACIAAF6AAAiAMSdAHRfAAAWAJvHAHUVAAAUAHWpAADKAIqXAHZBAADUAIBZAHmFAHdbAADMAHllAHghAAHgAHiDAABiAHkjAAHsAAA4AAEeAH0hAHpJAAAqAHvlAHsLAAE-AHuDAABiAAAAAHxDAABiAHzjAAC2AAC6AH2DAABiAIAlAH5JAAAqAH_RAH-LAH9bAAC0AAG8AAAAAAB2AAB6AIZhAIObAIFFAADMAIHlAAC4AINDAIKLAAC0AIMJAAAGAAHQAACSAIYlAIRFAAHgAIXDAIUJAAAGAIWLAAE-AAAaAAD0AAEeAIpDAIiFAIdbAADMAIhlAIgjAAC6AACUAAEeAIobAIlLAAC0AInJAAAGAAHWAAG8AACYAJuhAJJZAI2bAIvFAADMAIxDAABiAIzJAAAqAI1LAAC0AAAAAI4DAABiAJIlAJBFAI8JAAAqAI-BAAB6AJALAABkAAAoAJHBAJEJAAAqAJGLAADoAAAAAAA2AAEeAJdBAJcjAJNJAAEgAJVLAJQFAABkAJSDAAA4AJUbAAC0AAD0AJblAJYFAAB6AJaDAAA4AAAAAAHQAACUAJtDAJmFAJhJAAAGAJjLAABkAJlbAADMAAAaAJsbAJpJAAAGAJrLAAC0AAASAAA2AAAQAAG-ALdhAKwlAKPXAJ0LAAE-AJ8jAJ3JAADcAJ5ZAAC2AJ7bAAC4AAAaAKODAKNZAKAJAAAqAKCpAADKAKEBAAAQAKGVAAAUAKMRAKJFAAGyAKLbAAC4AADGAACGAACUAAFIAKRpAADKAKvBAKeDAKVFAAB6AKXVAAAUAKbZAKabAAD8AADGAKdjAAA4AACUAKujAKlJAKiVAAAUAKkZAAAqAACAAKrbAKoVAAAUAKqZAACKAACAAKtFAAB6AADGAAFIAACIALSjALBJAK0pAADKAK2VAAAUALAFAK5XAADcAK_BAK8DAAA4AK-ZAAAqAACAAACIAAA8ALRFALQbALJXALGLAAC0ALIZAAC2AAHQALPBALMZAAFSALOLAAC0AAHQAACIAAEeAABOALcDALbFALaZALXJAAAqALZLAADwAAB4AACUAABOAAFIAMRBAMQXALzDALiJAAFgALqFALlLAAE0ALnZAAAQALpbAAA2AAAaALylALxbALuLAAC0ALwZAAAQAAE2AADGAABOAMDFAL2VAAAUAMCjAL5pAADKAL7bAAA2AMBZAL-JAAAqAMALAAE0AAB0AACAAACkAMPlAMGpAADKAMOjAMNbAMKJAADgAMMLAAC0AAAAAADGAAFIAABOAAG-AABYAV0HASxZAQCXANTJAMYfAACcANAbAMbLAAAaAMdBAAAYAMfFAADCAMxjAMihAAC2AMqTAMlpAAAuAMnVAAAEAMpRAADAAAB2AMwRAMtDAAAGAMvlAACKAAB6AABCAMzDAAAGAM5TAM4hAM3lAAC4AAC6AAA4AM_RAM-hAM9lAAC4AAC6AAA4AACsANSlANDBAAAYANLFANGDAAAGANIjAAEcANKhAAHGAAA4ANRhANODAAAGANQjAAC2AAGwAAGmAAD6AOnbAN-LANXBAAAcANZDAAEOANtTANcfAAAKANeFAABkANolANhpAAAuANjhAAC4ANlRAAA0ANnVAAAEAAB2ANshANrjAAC2AAC6AAB6AN1hANwlAAC4ANyFAABkAN0jAAC2AAC6AN9RAN4FAABkAN8lAN7jAACKAAA4AAB6AABCAOODAOBBAAAQAOHhAOEjAAC2AOGlAAC4AAB4AOJFAAD0AONjAOMlAACKAAB6AAFEAOSBAORFAAA2AAAAAOYhAOVlAAC4AOXjAAC2AAB4AOmFAOhTAOglAOdfAAAKAOfjAACKAAA4AAF4AOljAOklAACKAAF4AAA4AAAAAQBlAPKhAO1DAOsBAAAQAOufAACAAOwpAAHyAOyjAAC2AO0LAAH0AAGMAO7BAO4LAADoAO6FAAB6AAAAAPDFAO-LAABkAPApAAA8APCjAAC2AAGMAPJLAPGfAAGaAPIjAAC2AAGwAAAAAP2BAPjTAPYLAPPRAADSAPRjAAHcAPTpAAAuAPVfAAAKAPXVAAAEAAB2APaRAADSAPcDAAAQAPiFAPfpAAAuAPhVAAAEAAB2AAAAAPlDAAAQAPxFAPoLAABkAPwRAPrVAACGAPtjAAHuAPvpAAA8AAGMAABCAP1LAP0jAAHcAAGwAAAAAQAFAP5LAABkAP_DAP8pAAA8AP-jAAC6AAGMAAHqAAGmAAD6ASwhARlBAQolAQHLAADoAQbJAQKjAAEgAQMfAACcAQODAAAGAQQFAAB6AQWRAQTTAADSAQVbAAF-AAGwAQaTAQZVAAAEAABMAAEQAQlDAQejAAA4AQgfAACAAQipAAHKAQkbAAD8AAGMAQnFAAB6AAAAARkbAQ1fAQsJAACcAQuTAAAKAQwDAACAAQyFAADGAQ0LAABcAAAAARHjAQ4JAAEgAQ6DAAA4ARCTAQ9RAADSAQ_FAAFSARBLAAFeAAAAAREFAAFSARGLAAFeAAAAARXTARKVAAAEARQFARNLAABkARPJAADCAAB4ARWDARTJAAAGARVLAAEOAAB4AAC6ARdDARaJAAAGARcLAAEOAAB4ARjFARgJAADCARiLAABkAAB4AAC6AAD6ASdbAR6DARpJAAAGARrLAAEOARtFAAD0AR5jAR2TARxfAAAKARzVAAAEAR1lAACKAAFUAR4lAACKAAFUAAFKASEJAR9fAACcASDjASAlAACKASCFAADCAAFUAAFMASYLASRTASIfAAAKASKFAABkASQlASNpAAAuASPjAACKAAFMAAFUASTFAABkASXlASWjAACKAAFMAAFUASclASbjAACKAAFMAAFWASvlASuFAShLAABkASpDASkJAAAGASmpAAA8ASojAAC6AAGMAStJASsjAAEcAAFMAAAoAAA2AAD6AAEiAVzjAUylATvhAS-BAS3JAAEgAS5LAADoAS7DAAA4AS9FAAB6AAAAATKDATBJAAAGATDLAADkATFFAAC6ATJXATIbAAC4AAAaAAASATuXATXJATOFAAEcATUTATRpAAAuATTbAAC4AAD0ATWbAAC4AAD0ATnLATafAAGaATiTATdpAAAuATfbAAC4AThFAABkAAD0ATkFAABkATmbAAC4AAD0ATtFATqfAAFCATsbAAC4AAAaAAAAAAAQAUFDATyJAAAGAT0LAADkAUEXAT3FAAC6AUDBAT-RAT7TAADSAT9bAAA6AAAaAUCTAUBVAAAEAAB2AABCAAGcAAEiAUxBAUcTAUJpAAAuAUbXAUMRAADSAUUbAUPLAAAcAURFAAA2AUTJAADWAAAAAUaFAUXLAABkAUZJAAEcAAAaAAD0AAEiAUwXAUlFAUgLAABkAUiJAAEcAUkbAAA2AAAaAUpLAUobAAAcAAD0AUvJAUuRAUtbAADWAAD0AABCAAAAAAEiAABqAVMhAU_JAU2DAAAGAU-FAU5BAAEgAU9bAU8XAADOAAAQAAD6AABKAVLLAVKbAVDFAABkAVJDAVGXAABmAVIBAAA4AAFUAABKAAD6AABEAVyXAVxbAViBAVRLAAAcAVhJAVcTAVVfAAAKAVXpAAAuAVZDAAAGAVbFAAA2AABKAVeDAAAGAVgFAAA2AABKAABEAVwDAVlJAAAGAVvLAVsTAVpfAAAKAVrFAABkAAB6AVuFAABkAAB6AABEAABqAAD6AAEiAABGAbMfAY5ZAV4TAAAKAXWXAWthAWYlAV9jAAC2AWPDAWABAAAQAWCLAAGaAWEFAAGyAWMVAWHJAACcAWJbAAC4AWLpAAHCAAGMAWObAAC4AACgAWRLAAGaAWXVAWUJAACcAWWpAAHCAAF2AACkAWsbAWbJAACcAWjFAWejAAC2AWgDAAD0AWiLAABcAAB4AWljAAC2AWrDAWqVAWpLAABcAAB4AABAAAC6AAD6AXRBAWwDAAAQAXCjAW5lAW0LAAGkAW2FAAHuAW4JAACcAAAAAXBbAW8JAACcAW-FAAA2AXALAABcAAAAAAD6AXQVAXLbAXGLAABcAXIJAACcAXKFAAA2AAAAAXPlAXORAABMAABCAAD6AACkAXVVAXURAABMAABCAACqAY4hAYXlAXyjAXlBAXcJAACcAXebAACKAXgFAAB6AXiLAAGkAXkDAAA4AAAAAXnLAAGkAXxVAXqJAACcAXsbAACKAXwDAXvFAAC6AAA2AAAoAAEyAYIBAX_DAX2bAAD8AX4JAACcAX6FAAB6AX-RAX9VAAG0AACgAAEQAYBFAAB6AYHbAYELAABcAYGJAACcAAAAAAGwAYWDAYVVAYMJAACcAYQFAYPRAAHwAAEQAYULAYTbAABcAAA2AAFKAAEyAAFMAY3bAYqFAYbDAAD0AYjjAYeJAACcAYgBAAFSAYiLAABcAAFWAYpBAYmJAACcAYoLAABcAAB4AAFMAY2BAYtJAACcAYzDAYwLAABcAYyjAAA4AAB4AY1LAABcAAAAAAFUAAD6AAEiAbLjAaOhAZnlAZEXAY_JAAGiAZBbAAC4AZDLAAGaAAAaAZGTAAAKAZWBAZJDAAA4AZLFAAB6AZPLAZObAABcAAD0AZVJAZUVAZTRAAEYAAEQAAAiAAAAAZmDAZZFAAC6AZlVAZgJAZdLAAB4AZfRAAEYAAEQAZkLAZjbAABcAAA2AAASAAEyAAAQAaNbAZqTAAAKAZ2XAZtJAAGiAZxFAZwLAABcAABEAZ1DAZ0LAABcAABEAABKAaEBAZ5DAAA4AaDFAZ8LAABcAaCJAaBRAaAVAAEYAAAiAAEQAABEAABKAaMDAaLFAaIJAAIEAaKLAABcAABEAAFUAAAQAAD6AbKXAa7BAambAaTTAAAKAabDAaWJAAH8AaYlAAA6AaaLAABcAABEAadFAAA2AallAagLAABcAakRAajVAABMAAAiAABCAABKAa6lAapTAAAKAaxJAasDAAH8AawVAavRAABMAABCAAAiAa5RAa0VAABMAa4DAa3FAAC6AACgAAAiAABCAAD6AbJVAa-TAAAEAbClAbBRAABMAABCAbIFAbHbAbGRAABMAABCAAD6AAB6AACqAAEiAABGAcahAb3lAbkjAbZBAbSDAAA4AbYZAbVFAAB6AbXbAACKAADGAABUAbjXAbcZAAC2AbiDAbfbAAC4AbhFAAC6AADGAABUAACIAb2ZAb1DAbuBAbpXAAAQAbrFAAB6AbtbAAD8AADGAb0XAbxbAAC4AbzFAAGyAADGAACIAAFIAABGAcFZAcEbAcDFAcAjAb9XAAC2Ab_BAAFSAACIAcCDAAD0AAFIAABOAAD6AcZDAcYjAcXFAcQJAcPbAcMBAAA4AcOXAAHYAACIAAD6AcWbAcTBAAA4AcVXAAHYAACIAAD6AABOAABGAABUAdABAc_XAcwZAcnbAcgDAAAQAcmjAcjlAACKAclFAAA2AABOAAFIAcvlAcqDAAAQAcujActFAAHuAADGAAFIAAD6Ac-DAc5lAc4jAc1FAAC6Ac3bAAA6AADGAABGAc9bAc8FAAA2AABOAAD6AABUAAEiAABYAypJAkqLAevfAdGZAACcAd6jAdfDAdKHAAAGAdMlAAB4AdWBAdPXAAH8AdRnAAC8AdTbAABcAdVhAAA4AAC4AdYbAABcAdaFAAAAAdehAddXAAGiAAA2AAB6AdhlAAB4AdjbAABcAdthAdmXAAGiAdsBAdpHAAEgAdrFAAFEAAD0AAAQAd5BAd4XAdxHAACIAdznAAC8Ad3dAd2FAAGGAAD0AAD6AAC4AAD8AeMDAd9bAABcAeLlAeEBAeBXAAH8AeDhAAF4AAC2AeGFAAAAAeKhAeJXAAGaAAA2AAFSAACKAeObAABcAeulAedhAeSXAAGaAecBAeVHAADoAeXnAADeAebdAeaFAAB6AAD0AABGAAAQAefnAADeAetBAekHAejXAACIAAC2AesXAerdAeqVAepFAADyAAD0AACkAABGAAC2AAA4AACKAhVHAgElAezjAAB4AfdZAe2DAAAGAfKdAe5pAABsAe_XAe8BAAAYAe-hAAHEAAA4AfJhAfCVAAAsAfEFAABkAfGbAAAaAfIBAADoAAA2AAHCAfUhAfNBAADoAfPXAAHEAfRFAABkAfTbAAAaAAA2AfYXAfXBAAAYAAA4AfcnAfbpAAF0AAF6AAEiAfxBAfghAADoAfwXAfndAfkVAAEyAfmnAAFYAACUAfvnAfqFAABkAfsDAAAGAfubAAAcAAD0AABGAAC2AfzDAAAGAgDnAgCXAf7dAf4bAAD6Af6hAAEiAAA4Af9FAABkAgBbAgAhAAC4AAA4AAD0AAAQAACUAgkbAgHDAAAGAgJZAAAaAgLFAABkAgjjAgehAgPBAAEgAgTdAgSXAABWAAAQAgdnAgaRAgXVAAB2AgZXAABWAAAQAgcXAABWAAAQAABKAgiXAghBAAAcAAB6AAGyAAC6AgmDAAAGAhABAg1ZAgqXAAAYAg0hAgtjAAEgAgznAgwVAACqAgyFAABkAAC6AAEeAAC4Ag_jAg4hAAEgAg-nAg9XAg8FAABkAAD0AAC4AAEeAACKAhCFAABkAhUZAhThAhKdAhJjAhIXAAC2AAA2AAC6AhSnAhRjAhOVAACOAhQXAAC2AAA2AAC6AAD6AAB6AAD0AjFlAhYjAAB4AigZAiHDAhwBAhndAheXAAAQAhgbAAAaAhinAABEAhkpAABsAhmhAAF4AAG-AhpXAAAQAhrhAAF4AhvnAhupAAF0AAF6AAEiAh6dAhzpAABsAh1VAAAsAh5hAh4XAAHEAACIAAHKAiGXAh9hAAHEAiFnAiAVAADaAiCbAAAaAiEFAAAAAACgAABYAACIAifnAiKdAABEAiUXAiNhAAHEAiTBAiQbAAAaAiSFAAASAADGAAA4AiehAiXVAADaAidBAiabAAAaAicFAAB6AACgAACIAABuAAFIAjEDAivBAiunAilhAAF4AitXAiodAAFWAiqFAAAAAisbAAAoAADGAAC2AACUAjDhAjCXAi3dAi0bAAC4Ai2nAAEiAACUAjBnAi6VAADaAjARAi9FAAAAAi_bAAC4AACgAACGAABGAACIAAHMAACAAkDFAjIDAAAAAkCZAjrjAjadAjTXAjOhAAC2AjQBAAASAjSpAAA-AAHKAjVpAAA-AjZhAjYBAAFEAACIAAHCAjiXAjdbAAAaAjfBAAASAjhhAAC2AAGYAjmhAjlBAAFEAACIAjqnAjppAAFqAAF6AAEiAj3BAjubAAAaAj2nAjxXAAASAj1hAj0dAAGcAAGoAABuAAEeAkBhAj6bAAAaAkAnAj_XAj-dAAEiAAGoAAA6AAEeAAA4AACAAkpbAkGZAAAaAkoDAkXBAkOjAkLXAAAoAkNhAAA4AAFCAkWdAkRXAAAoAkVhAkUnAAHqAABOAAC2AAHoAknhAkgjAkdVAkcXAABWAACIAkfXAABWAACIAkmdAklXAkknAAEiAABOAACIAAHoAAB6AACAAADGAo4ZAnRdAkufAABaAmMHAkxVAAAsAkzpAABsAlhXAk2BAAAYAlUlAlBFAk6hAAHGAk8nAABIAk-DAAAGAlAjAAEcAAA4AlNnAlEbAAD6AlMTAlHhAAEiAlJDAAAGAlLjAABGAAA4AABQAlThAlQjAAC2AlSDAAAGAADuAADYAlgnAlXhAAEiAlfFAlaDAAAGAleTAldjAABGAAA4AAHIAAB6AADQAmLhAl-lAlrFAlmbAADCAlqRAlpTAAHeAABQAABMAl1bAluBAAF-AlwnAAD6AlyDAAAGAl0jAACKAADuAl9BAl4DAAAGAl8RAl7TAABeAABQAABMAAA2AmKnAmJTAmGBAmDDAAAGAmFRAABCAABMAmIRAABCAABMAAHIAADQAAHCAmqnAmPjAABGAmjBAmgDAmTXAAAQAmVhAABqAmbbAmYlAAD6AmaFAAD0AAFCAmfFAmelAABKAAC4AADGAmipAABsAAF2AmpXAmmhAAEiAmopAABsAAHKAACIAnMFAnBBAm2DAmvXAAAQAm1lAmybAAD0Am0hAAB6AAG-AADQAnAjAm_lAm6XAAHuAm8pAAA-Am-hAAB6AAG-AADQAAFIAnLhAnKXAnFjAAC2AnJDAnIlAAGyAADQAAFIAACIAABYAnQlAnPVAAAsAADsAABOAoDHAnoXAnVfAACcAnnbAnYBAAAYAnaFAADCAngjAndhAAC2AnflAACKAAB6AniDAAAGAnmlAnlhAAC4AAA4AAC6AAC0AoCbAnrfAACcAn5hAn2BAnvjAAEgAnxlAAF-AnzDAAAGAn1FAADCAAC6An4FAADCAAE0AoBnAoAlAn9FAADCAn_pAAHaAAF6AAE-AAEiAAC0AoFfAACcAo3FAoiXAohbAoKBAAA2AoShAoNjAAC2AoPDAAD0AoRlAAC4AADEAognAoZVAoWjAACOAoYDAAD0AAA4AoflAocjAACKAoeDAAD0AAA4AAG6AABYAAC0AouhAotBAosbAonjAAFSAopDAAD0AorlAAB6AADEAAC0AACIAo2nAo1lAo0pAozbAAHaAAC0AAF6AAE-AAEiAACWAtwDArDjAo8HAAAGApuBApZnApAhAAA4ApCfAAC8ApQdApFXAAFMApLbApIlAAD6ApKFAAGwAAFCApPFApOlAAC6AAC4AADGApYFApTlAAC6ApXXApWbAAA2AAC0AAE-AACWApdFApclAAC6AADQAptlApmXApjdApiVAAE4AADsAplfAAH8AACWApohAAA4ApsdAprpAAFqAAFsAAEiAADQAqeFAp9fApynAAC8Ap6hAp1XAAGiAp3bAAIEAp5lAAC6AADQAp8lAAC6AADQAqPhAqEVAqBnAACOAqDlAAC6AADQAqOXAqHbAAHYAqNTAqMdAqLRAAEQAACGAAC0AABQAACIAqdnAqSVAACOAqUlAAC6AqcXAqbTAqadAqZRAAEQAACGAAG6AAGsAACIAABYAqwnAqhfAAC8AqjVAACOAqvXAquTAqtdAqohAAEiAqslAqrbAAD6AADGAAB6AACWAAACAACIArChArBVAq6XAq1fAAGiAq5lAq4dAAEIAACWAABOArAlAq_bAq-dAADqAAE0AAA2AADQAADsAADYAtJnAsEBArhhArIfAACEArKVAACQArcdArNXAAEiArXbArQlAAD6ArSpAAH-ArUFAAGmArWHAAAGAAA8ArbTAraRAABCAABMAABQArgbArfpAAH-AAA-AAC0AsDXAr6dArlfAAFcArnVAAE4ArxbArqlAAD6ArspAAH6AruFAAA2ArwHAAAGAAA8Ar5TAr4lAr1FAAFUAr3HAAAGAADGAACKAABQAr8fAAH8AsCbAr_FAAA2AsBHAAAGAACWAAC0AAC2AsGHAAAGAswhAsXXAsKdAAEiAsMfAAG-AsWFAsVbAsSRAsRpAAIAAAA-AsUpAAIAAAA-AAC0AACWAspFAsgVAsdbAscfAAIEAACIAsflAACMAACKAsoRAslbAskfAAIEAACIAsnTAABCAACCAACGAsvdAsubAstlAAD6AAHuAAA2AAE0As4lAs3fAs0bAAEeAs2FAAFiAAFSAAHMAtIFAtHbAtGXAs_VAs-fAAIEAAHMAtFTAtEdAtDRAAEQAACGAAG6AAGsAAC2AACKAAB6AtvdAteBAtPXAtOfAAFcAACUAtdbAtSHAAAGAtWFAtVfAAIEAACUAtclAtbVAtahAAEuAAC2AADsAADQAAECAtgHAAAGAtmFAtlfAtkbAAIEAAECAACUAtuhAttlAtsXAtrbAAC4AAECAAEwAADQAADYAABGAwKjAvRHAucBAt1hAAEgAuFlAt4FAAEcAuEbAuDdAt8fAAGSAt-XAADWAuAVAADqAuCpAAFqAAHCAADwAAD0AubnAuQXAuJdAAFOAuLfAACIAuPFAuObAAA2AAC0AADwAuadAuTfAAC8AuVVAACOAuZFAuYpAAFqAAHCAAGyAAE-AADQAu8FAuflAAEcAurhAuqXAujfAAGiAulbAADOAupnAuodAAEiAAC0AADQAAAQAu7nAu6bAuvfAAC8Au5XAu4TAuzVAACOAu3RAu2dAAEQAAIGAAG0AAHAAAAQAAD8AADQAvQdAvJhAvIXAvBfAAEUAvDnAAEiAvHlAvGbAAC4AAD0AACSAAAQAvPnAvOlAvNbAAD6AAD0AAB6AADYAADwAwJfAvUnAAC8Av2VAvlhAvYXAAGiAveFAvdlAvcBAAB6AAAQAADQAvkdAvjbAvilAADqAADQAAD0AADwAvtdAvslAvpbAADqAvrpAAFqAAFoAADQAv1BAv0XAvzFAvybAAA2AAC0AADwAAEiAABqAwIbAwBhAv6XAAGiAwAFAv_BAv-lAAB6AADQAAAQAADsAwHBAwGFAwFXAAA2AAEkAADsAACqAAEAAACAAx8nAxPhAwudAwPXAAEiAwtBAwcHAwXbAwUlAAD6AwWFAAGmAAC6AwbFAwalAAB6AACKAAD0AwibAwfFAAGmAwhlAAD6AAC6AwsFAwpRAwmTAABCAwolAAB6AACKAwrlAAB6AACKAAD0AAAQAxEHAxDFAw6BAwzfAABYAw1lAAB6Aw5bAw4pAAHKAAA-AACKAxCbAxBXAw-fAADGAxApAAICAAA-AAAQAAC0AADwAxOfAxNFAxIXAAG-AxMBAxLbAAG8AAC0AAAQAADwAABUAxtlAxgHAxbFAxaBAxZXAxWbAAA2AxYdAAFUAAC0AAC2AAA4AxfbAxedAAD6AADwAAD0AxsfAxjbAAEeAxrXAxqdAxpBAxoFAAFUAAD0AAA4AAC0AAC2AACAAx7BAx6XAx1HAx0FAxzbAAA2AACKAAC6Ax5FAx4bAAA2AACKAAC6AAC2AAA4AyoFAyRHAyQbAyHBAyCXAAA2AyGhAyFlAAB6AADQAAC2AyPhAyOdAyNlAyMXAAC4AAAQAADQAABGAAA4AAECAynfAymVAylbAycXAyXBAAA2AybhAyapAAHCAAF2AAA4AykdAyjBAyihAyhlAAB6AADQAAC2AAAQAABGAAECAACkAACAAADuBApLA8unA2HlAyufAADeA0sHAztdAyyVAADaAzSXAy1BAAFYAy3pAAF0Ay_ZAy6DAADmAy8jAABGAy-hAAEiAAA4AzBhAAEiAzJjAzEDAADkAzGFAABkAzIbAAD6AAD0AzRTAzQDAzNFAABkAzPbAAD6AAFSAAA4AAFkAzUpAAF0AzgZAzXDAADmAzfhAzaBAADoAzcbAAD6AzeFAABkAAA2AAHCAzshAzjBAADoAzrDAzqTAznFAABkAzpRAABCAABMAAFkAAAQAAHCA0FhAzwBAADoAz8DAz7ZAz0XAAH0Az2VAADaAz4FAABkAz6bAAEOAAA2AAAqA0EZAz_FAABkA0DXA0CbAAC4AAG2AAFgAAAqA0TjA0IDAADkA0QXA0PZA0MFAABkA0ObAACKAAG2AAAqA0SpAAF0AAF6A0rXA0qZA0XFAABkA0lDA0aVAADaA0cBAAAQA0iRA0fTAAHUA0hpAAF0AAGKA0kbAAEOAAHSA0pBA0obAAAcAAG2AAA4AAAqAADcA1idA0vbAAD6A1FXA0yhAAEiA02BA01FAAFUAADGA08ZA05jAABGA07pAAF0AAHKA1EDA1DTA1CFA1BjAAC6AAHMAADGAAFkAACAA1TZA1SBA1JjAABGA1NhA1MFAAB6AADGA1RDA1QpAAF0AAHCAABuAACIA1hDA1gBA1ZhA1YFAAB6AADGA1fTA1eFA1djAAC6AAC2AADGAAFkAACIAACAA2GDA1xBA1wZA1rhA1oFAAB6A1qbAAD8AADGA1tXAAAQA1vpAAF0AAF6AAAqA2FXA10VAADaA2EZA17hA14FAAGyA16bAAC4AACgA2DRA2CjA1_FAAC6A2BbAACKAACgAAFGAACGAAAqAACIAAFAA6RdA3qbA2LfAAAgA21XA2OhAAEiA2qBA2RVAAH2A2fDA2UZAAAQA2WjAAFMA2eTA2ZFAAA2A2bHAAAcA2dpAAH4AAA8AAFkA2hHAAAcA2ljA2kZAABGAACAA2pTA2oFAAA2AAC6AAByA2uHA2tFAABkAAB6A2yjA2xpAAH4AAHKA20pAAH4AAHKA3NHA24VAAH2A3AZA27jAABGA29DAAEOA2_FAABkAAC6A3CFAABkA3IhA3HRA3GTAABCAAFkAABMA3MDA3LpAAH4AAHCAAGyA3fhA3eBA3RFAAGmA3bDA3UZAABqA3aTA3XRAABCA3ZVAAH2AABMAAFkA3dpAAH4AAA8AACIA3jZA3ipAAH4AAHCA3pDA3oBA3npAAH4AAHCAACIAACAA46hA3tXAAEiA4TZA3wjAABGA4AHA35BA30DAABqA32VAACqA34FAABkAAC6A3_DA38fAABUA3-FAABkAAA2AAA6A4MBA4DDAABqA4LFA4GVAAGEA4KRA4JTAABCAAByAAGgAAC6A4SDA4RFA4QfAADiAACIAAA2AAA6A4tBA4gHA4XVAACqA4fjA4aDAAA4A4cfAABYA4eFAABkAAD0AACKA4kDA4jjAAA4AACKA4sFA4nVAAGEA4rRA4qTAABCAAByAAB-AAD0A45DA44jA4zHA4yFAABkAAA2A43FA42fAAGCAACIAAA2AACKAAAQA5cjA49ZAABGA5PDA5GHA5FXA5CBAAFMA5EFAABkAAB6AAC4A5KBA5JXAAFMAAC4A5OfA5NFAAGCAAB6AAGYA5bXA5aBA5VHA5UFAABkAAD0A5ZFA5YfAAGGAACAAAD0AAD8AAC4A6QXA53BA5mHA5lZA5iDAAAQA5kFAABkAAC6AACKA5yFA5xZA5qDAAAQA5sVAADyA5wTA5vRAAEQAAGeAAByAACKA52DA51ZAAAQAACKAAC6A6BHA6AZA5_DA58fAABUA5-FAABkAAB6AAA4AACKA6PDA6OfA6NFA6IRA6HZAADiAACKA6MTA6LZAADiAACKAAEaAAB6AAGYAAA4AAC4A7xHA7KhA6rBA6WfAABYA6YVAACqA6qZA6jbA6cXAAAcA6ejAAFeA6gDAAEOA6iFAABkAAC6A6pjA6mDAAA4A6oFAABkAAG2AADgAAAqA6_DA66jA6vfAAFIA65ZA6yXAAC2A60VAACkA62bAAEOA64FAABkAAA2AAAqA6-ZA69bAAEOAADgAAAqA7JZA7IXA7DfAAG-A7FFAABkA7HjAAC2AAC6AAFgAAAqA7ojA7ZDA7OfAAFIA7WXA7VZA7SBAAAQA7UFAABkAAB6AAAqA7YpAAF2AAF6A7lXA7gbA7dBAAAcA7fFAABkAAB6A7kZA7jFAABkAAG2AAAqA7nFAABkAAG4A7wXA7vbA7sBAAAcA7uFAABkAAB6AADgAADcA8BfA76hA75ZA72jAACUA74bAABcAADgAAAqA7-jA79ZAACUAAAqA8AbAABcAADgA8tDA8gjA8TBA8GhAAA4A8KXA8JZAAAQAAAqA8SFA8RpA8QZA8PbAAD0AAC4AAAqAAF6AAFCA8fXA8YhA8XZAAC2AAAqA8ebA8dFA8cZAAD0AAAqAAB6AAGYAACIA8sZA8rbA8mXA8lFAAD0AAGIA8qhA8pFAAD0AAGIAADcAADgAAAqAAFAA-QHA91ZA88DA8zbAAEOA83lA82jAADkAACwA87dA86fAABUAAEeAAD6A90jA9XlA9IhA9BBAADoA9DXAAC2A9FbAACKA9HFAABkAAA2A9SdA9LbAACKA9RBA9OXAAHcA9QfAAGkAAG-AACeA9WXA9VBAAHcAACeAAEiA9lbA9iBA9bXAAAcA9dhAAFeA9hdA9gfAAAgAAG-AAEiA9kFAABkAACuA9zdA9shA9pXAAC2A9rFAABkAACuA9yBA9xXA9wFAABkAACuAAC4AACeAAD6AACwA-PdA-OfA95bAAAgA-FXA-ElA99hAAF8A9_BAACIA-DjA-CDAADkAACeAACwAAEKA-NlA-MhA-JBAADoA-LFAABkAAA2AAEmAAEKAACyAAAqBAOfA_tdA-UbAAAgA_IDA-zlA-oXA-ZhAAF8A-dBA-cjAAFwAACwA-hRA-gpAAF0AAHKA-nVA-mjA-lpAAF0AAHKAACwAAB2A-yjA-rZAAGkA-xhA-uFAAC6A-wBAAA4AAA2AAEmAACwA_HZA-8BA-3XAAAQA-7hA-6jAAA4AACwAAC4A_EhA-_FAADiA_DXA_CpAAF6AAA8AAA2A_GFAADiAAB6AAEKA_chA_VlA_MXAAF8A_UjA_PZAAGkA_TFA_SBAAB6AAAQAAD0AACwA_bjA_aZA_ZpAAA-AAHkAAEKAACwA_sjA_jZA_iVA_hpAAA-AAHkAAD2A_rXA_qVA_pFA_oBAADyAACeAAD0AAD2AAEmAACwBAFDA_6hA_3lA_2ZA_zXAAGaA_1jAAGkAACwAAAqA_5bAABcAAD6BAEXA_9bAABcBADlBACjBABZAAGkAAAqAACwAAD6AAEiBANjBAMZBAJlAAGkBALbAABcAAD6AAAqAACwBAoDBAnZBAihBAdlBAYXBAVbAAC4BAXFAAGyAADGBAcBBAbjAAA4AACwAACIBAhbBAgFAAD0AABOAAEeBAmBBAlXAAAQAAG-AABYAACyAACiBE1nBDCdBBpZBAujAABGBBGDBA7hBA6lBAzFAABKBA1BAABqBA3XAAEiBA5bAAD6AAA2AAB4BBFlBA-FAABKBBAbAAD6BBEXBBDBAAAQAAFEAABWAAB4BBYhBBXlBBKbAAD6BBMXAAEiBBSHBBRBBBQFAAB6AAAAAAAoBBWBBBVFAAB6AAAAAAAoAAB4BBolBBbbAAD6BBnXBBiHBBhBBBgFAAFUAAAAAAA4BBmBBBlFAAFUAAAAAAA4AABWAAB4BDBbBBslAAD6BCWhBBvXAAEiBCFFBByBAAGmBB4HBB3jBB2DAAGwAAAQAAB4BCEDBB_TBB8RAABCBB-jAAGwAAB4BCDRBCCjAAGwAAB4AADAAAAQBCVBBCMHBCLDBCKjAAA4AAB4AAAABCUDBCRTBCQjAAA4AAB4BCTjAAA4AAB4AAAAAAASBDAXBCrBBCgHBCbFAAA2BCfjBCeDAAFMAAAAAAB4BCiFAAA2BCqDBCnTBCmjAAFMAAB4BCpjAAFMAAB4AAAABCzHBCyFBCxjBCwDAAGwAAF4AAB4AAB6BC_DBC-FBC5TBC4jAAGwAAB4BC9fBC8jAAGwAAB4AAFkAAB6AAF4AAHEAAAaBE0ZBEzbBD-hBDjDBDOBBDJfAACYBDLjAAA4BDNlAAD8AAB4BDaHBDXXBDSfAACABDUjAAC2BDWlAAC4AAB4BDZFAAD0AAE0BDgXBDdlAAC4BDfjAAC2AAB4BDiFAAD0AAE0BD1HBDuBBDnfAABYBDtFBDqlAAB6BDsjAAFSAAB4AAAABD0XBDxlAAC4BDzjAAC2AAB4AAFgBD9fBD4XAAG-BD8BBD7FAAG8AAAAAAFgAAFABEalBEBjAACKBETFBEMHBEFfAABOBELXBEIDAAD0BEKBAAA2AAA4AADcBEODAAD0BESBBERXAAA2AADcAAA4BEZXBEYDBEXBAAAQAAFEAAAAAADcBEyXBEpDBEeBAAAQBEmHBEljBEifAACABEkFAAD0AAB6AAB4BEoFAAD0AAB6BExBBEuHBEtFAAA2AAAABEwFAAA2AAAAAAF4AAE-AAC0AAAqBGfZBFkDBFjjBFilBE7FAAC6BFPHBFGhBE_BAAA4BFBXAAC2BFFdBFEbAACKAAA2AAE0BFOBBFJXAAAQBFNdBFMfAABUAAG-AAEiAADYBFbBBFSbAACKBFadBFVXAAAQBFZfBFYpAAA-AAFsAADGAAC0BFhhBFeXAAC2BFgbAACKAAA2AADYAADQAACwBGAHBF_jBF-lBF9FBF0BBFrhAAB6BFtXAAHuBFzdBFwVAAHmBFyfAAHoAAG-AAEiBF2bAACKBF8dBF7XBF6hAAC2AACeAAAoAAC0AAAAAADQAACwBGejBGdFBGSBBGRlBGGbAACKBGQfBGJXAAHuBGPdBGOVBGNpAAA-AAHkAAD2AAC0AAB0AADQBGchBGVXAAC2BGbdBGabBGZlAACKAADQAAAoAAFgAACeAAAAAACwBHzlBHGDBHFjBGkFAAC6BG0HBGthBGoBAAA4BGsXBGrfAABuAACyAAASBGzBBGyXBGxbAAA6AAAaAAEmAADYBHEfBG9BBG8bBG5XAAA6BG7hAAA4AAEmAAAaBHDhBHCXBHBbAAC4AAAaAAASAADYAACyAACwBHaHBHRBBHQbBHPFBHMhAAB6BHOXAAA2AAEmAAAAAAAaBHZhBHYFBHXbBHWXAAC4AAAQAAAaAAAAAACeBHyfBHxbBHohBHnFBHgXAAC4BHmdBHlVBHkpAAGOAAHkAAD2AAAqAAAABHwBBHvVBHuXBHtFAAA2AAAAAAEmAAD2AACeAAAaAACAAADQByoNBdBJBPCLBK3nBJOZBH7lAADQBIpDBIWHBH_fAACABIBbAAAaBILhBIEBAACeBIGVAAD2BIIXAAEmBIKFAAAAAAA2BINFAAAABIVXBIQdAAAqBISVAAD2BIUpAAHkAAGOAAC4BIgBBIZhAACeBIbFAAAABIdbAAAaBIfXAAAQAAC4BIibAAAaBIkFAAAABIohBInXAAEmAAA2AAB6BIrjAACwBJNFBI-HBIvfAACyBI3BBIyhAADYBI0XAAASBI2bAAAaAAC4BI5bAAAaBI9XBI8hAAEmAAA4AAA6BJGhBJBBAADYBJDXAAEmBJFbAAAaAAA6BJMBBJJXAAASBJLfAACyAABuAAA4AAC6BKKDBJvHBJSjAACwBJUFAAAABJgBBJXhAACeBJfXBJadAAFgBJcbAAAoBJelAADQAACKAAC2BJilAADQBJubBJlfAAB0BJtXBJodAAC0BJqVAAD2BJspAAHkAAA-AAHuAACKBJxjAACwBJzlAADQBJ1FAAAABJ_BBJ-bBJ5dAAC0BJ7XAAAoBJ9hAACeAAC2AACKBKJhBKIXBKDdAAEiBKHVBKGfAAG-AAHoAAHmAAHuAAB6BKMjAACwBKOlAADQBK2FBKjHBKYBBKThAADYBKXXBKWbAAA2AACKAAC2BKibBKbdAAC0BKhXBKefAADGBKgpAAFsAAA-AAAQAACKBKthBKmBAADYBKsXBKpdAAEiBKrfAAG-AABUAAAQBK1BBK0XBKxdAAE0BKzbAAA2AACKAAC2AAA4AAC6BMrdBK6ZAAAqBK8bAAC0BLyhBLXlBLAXAAE-BLKDBLDBAAF4BLHHBLGFAAAAAAA2BLJFAAAAAAA2BLWBBLPHBLOFAAB6AAD0BLRjAAB4BLVfBLUFAAB6AAD0AACAAAAQBLxjBLgFBLbXAADcBLdDAAAABLfBAAFEAAAQBLoHBLnDBLkBAAA4BLmXAADcAAA2AAD0BLwfBLrXAADcBLvDBLuBAAA4AAA2AAD0AABOAACKBMODBL9HBL2fAAFABL8XBL5BAAFgBL7FAAAAAAG8AAG-BMFBBMAXAAFgBMElBMDjAAB4AAC2AAC4BMNfBMIFAAAABMMlBMLjAAB4AAFSAAB6AABYBMkBBMZHBMUXBMTFAAE0AAD0BMYlBMXjAAB4AAC2AAC4BMdXBMcFAAE0AAD0BMjfBMijBMhlAAB4AAC4AAC2AACABMqfBMpjBMolAAB4AAD8AAA4AACYBOFZBMubAAAaBOElBNbhBMyXAAHEBNIBBNBHBM2DAAF4BM4FAAB6BM-TBM7fAAFkBM9jAAB4AAGwBNAjAAB4AAGwBNDFAAB6BNFjAAB4BNHDAAF4AAGwBNUHBNTFBNMDAAAABNQTBNPjAAB4AAFMBNSjAAB4AAFMAAA2BNaFBNXjAAB4BNZDAAAAAAFMAAA2BODXBNuFBNfBAAASBNpHBNiDAAAABNmTBNljAAB4AAA4BNojAAB4AAA4BNrDAAAABNtjAAB4AAA4BOCBBN9HBNyDAAAQBN4TBN1RAADABN3jAAB4AAGwBN8RBN7jAAB4AAGwAABCBN_jAAB4BOBDAAAQAAGwAAGmAAEiAAD6BPBjBOqDBOZhBOKlAAB4BOYbBONXAABWBOTHBOQBAAA4BOSFAAAAAAFUBOVBAAA4BOXFAAAAAAFUAAD6BOblAAB4BOpbBOoXBOjHBOgBAAAoBOiFAAAAAAB6BOlBAAAoBOnFAAAAAAB6AAEiAAD6BO2hBOtlAAB4BO1FBO0bBOxXAABWBOzBAAFEAAAQAAD6AABKBO4lAAB4BPAFBO_BBO-XBO9bAAA2AAD6AAEiAABqAABKAABGBS-nBRdHBPgfBPHDAACiBPJZAACyBPPhBPMBAABYBPOXAAG-AAAQBPVlBPSbAAEeBPUFAABOAAD0BPbXBPYBAACIBPajAACwAAA4BPfbBPeFAADGAAGyAAC4BQCdBPrDBPkjAACwBPmZAAAqBPqlBPpbAAD6AABcAAGkBP3hBPuXAAEiBP2bBPxlAAD6BPzjAACwBP1ZAAAqAAGkAABcBP7lBP6bAAD6AABcBP9ZAAAqBQBXBQAjAACwAAGkAAGaBRcbBQpDBQWhBQHjAACwBQRZBQKXAAEmBQMVAAD2BQOFAAD0BQQBAACeAADyBQTVAAD2BQVpAAHkAAA-BQelBQZjAACwBQbZAAEKBQdpAAHkAAA-BQoXBQhjAACwBQnZBQkFAAD0BQmBAAAQAAB6AAGkAAF8BQ_lBQsZAAEKBQ4BBQxhBQwFAAB6AADiBQ3FBQ0XAAA2BQ2pAAA8AAF6AADiBQ-XBQ7hAAC4BQ9jAACwAAA4AAAQBRLXBRCjAACwBRKZBRFhAAEmBRJFBRIBAAA2AAA4AAC6AAGkBRbhBRYBBRVRBRQVAAB2BRSjAACwBRUpAAHKAAF0BRXpAAHKAAF0BRajAACwAAFwAAF8AAAgBR5ZBRgdAAAqBRifAACyBR4bBRtXBRmlAAEKBRohAAEmBRsBBRrFAAA2AABkAADoBRvlAAEKBR3hBR2BBRzjAACwBR1DAACeAADkAACIAAF8AAAgBSzDBR8jAACwBSalBSNbBSAdAAD6BSIhBSDBAACeBSFXAAC4BSHFAACuAABkBSMXBSLFAACuAABkAAC2BSRBBSQFAACuAABkBSZXBSYhBSVdAAEiBSXfAAG-AAAgAAFeAAAcBSqhBShdBSeXAAEiBSgBAACeAAHcBSpbBSkBAACeBSoXBSnfAAG-AAGkAAHcAACKBSyBBSxXBSwbBSvFAAA2AABkAACKAAC2AADoBS9bBS6lBS3dAAD6BS5fAAEeAABUBS8jAACwAADkAAEOBZmlBVddBT-HBTvfBTEDAAFABTSjBTHZAAAqBTJbAADgBTPXBTMhAADcBTOFAAGIAAD0BTRFAAGIAAD0BTgBBTVXAACIBTdhBTYbAAGYBTaFAAB6BTcZAAAqAAD0BTfZAAAqAAC2BTuhBTrXBTkFAAFCBTmpAAF6BToZAAAqBTqbAAC4AAD0BTtZAAAqAAAQAAA4BT3hBT0jBTzbAADgAABcBT2ZAAAqAACUBT5ZAAAqBT9jBT8bAADgAABcAACUBUmhBUJjBUCXAADcBUEbAADgBUIBBUHFAAB6AABkAAAcBUZDBUOXBUNFAAG4AABkBUUbBURZAAAqBUTFAAG2AABkBUYBBUXFAAB6AABkAAAcBUlfBUeXBUdpAAF6AAF2BUgZAAAqBUkBBUjFAAB6AABkAAAQAAFIBVGBBUzDBUqZAAAqBUsXAAFgBUyfBUxFBUwjAAC6AAC2AABkAAG-BU5jBU2ZAAAqBU4bAADgAAEOBVFfBU8ZAAAqBVEXBVDVBVCbBVBFAAA2AABkAAEOAACkAAC2AAFIBVcfBVbVBVKZAAAqBVSbBVNjAADgBVRDBVQFAAG2AABkAAA4BVaXBVZjBVYDBVXFAAC6AABkAAEOAAFeAAAcAACqAABYBYFbBW2hBWVjBViXAAC4BV8BBVzHBVmDAAA4BVofAAGYBVqFAAB6BVwRBVtTAAEaBVvZAACKAADiBVyZAACKAADiBV1ZAACKBV3DAAA4BV7fBV6FAAB6AABkAABUBWOHBWDFBWADAAC6BWCZAACKAAAQBWFZAACKBWNDBWMVBWJTAAByBWLRAAGeAAEQAADyAAAQBWQZAACKBWUDBWTFAAC6AABkAAAQBW1ZBWkDBWZXAAC4BWbBAAD8BWhHBWeFAAD0BWgfAACAAAGGBWjFAAD0AABkBWuHBWrBBWofAAGYBWqFAAB6AAGCBWtXAAC4AAFMBWwXAAC4BW0BBWzFAAB6AABkAAFMAABGBYEXBXfZBXGBBW7DAAAQBW9jAACKBXDHBXAFAAA2BXCfAACIAAGCBXFFAAA2AABkBXUHBXRDBXKFAAD0BXQVBXNRAAB-BXPTAAByAABCAAGEBXTjAACKAAA4BXeVBXXjAACKBXdDBXcfBXbFAAD0AABkAABYAAA4AACqBYDjBX0HBXpBBXkDAAA6BXmFAAA2BXofAACIAADiBXzDBXsFAAC6BXyVBXvRAAGgBXxTAAByAABCAAGEAABqBX8BBX3DAAA6BX7fBX6FAAA2AABkAABUBYCDBYBVBYAFAAC6AABkAACqAABqAABGAAEiBZlfBY8XBYlHBYUhBYRZBYMDAACABYOBAACIBYQpAAHCAAH4BYTpAAHCAAH4BYWBAACIBYkFBYbDBYapAAA8AAH4BYjZBYeTAAFkBYiRBYhVAABMAAH2AABCAABqAAGmBY7VBY0ZBYzFBYuhBYrDAAGyBYtpAAHCAAH4BYwRAABMBYyTAAFkAABCAABkBY6jBY5DBY4FAAC6AABkAAEOAABGAAH2BZkhBZJBBZGHBZDjBZCpAAHKAAH4BZFpAAHKAAH4BZIFAAB6AABkBZjVBZWDBZVHBZSjBZPTAAByBZRFAAC6AAA2BZUZAACAAABGAAAcBZiZBZhjBZaTAAFkBZgFBZfHBZepAAA8AAH4AAAcAAA2AAFMAAAQAAH2AAEiAAAgBdAfBbDHBaOdBZrDAAFABaBBBZuXAACIBaAVBZxZAAAqBZ7hBZ0RAACGBZ2jAAFGBZ6FBZ5bAACgAACKAAC6BZ_FBZ-bAACgAAC4AAGyAADaBaDZAAAqBaJhBaIXBaHpAAF6AAF0AAAQBaNFBaMbAADGAAD8AAB6BbCbBatXBagZBaTDAACABaVBAACIBadhBaYTAAFkBaaFAADGBacjAAC2AAC6BafFAADGAAB6BaiBAACIBasjBaphBamDAABuBaopAAHCAAF0BarFAADGAAB6AABGBbBhBa-BBa5ZBayDAACABa0TAAFkBa2FAADGBa4jAAHMAAC6Ba9jBa8pAAHKAAF0AABGBbAFAADGAAFUAAEiAAD6BcDdBbshBbfjBbIXAADcBbKZAAAqBbeFBbRDBbOBAAA4BbQbAAG2AAAcBbdVBbcBBbXRBbWbAAHSAAEOBbbTBbapAAGKAAF0AAHUAAAQAADaAABkBbrDBbkXBbjpAAF6AAF0BbmZAAAqBbqFBbpbAAG2AACKAABkAADkBcCBBb3DBbwZAAAqBb2FBbzXAAFgBb1bAAG2AAC4AABkBb5ZAAAqBcBXBcAVBb_FBb-bAAA2AAEOAABkAADaAAH0AADoBc_VBcgXBcfpBcUZBcJhAAHCBcTBBcMDAAAQBcOTAAFkBcSFBcRRAABMAABCAABkAADoBceDBcXhAAHCBcdBBccbBcbFAAA2AABkAAD6AADoAADmAAF0Bc-BBc9pBc2ZBc1hBcujBcnTAAFkBcpDAAA4BctFBcsbAAFSAAD6AABkBc0DBczFBcybAAD0AAD6AABkAADkAAEiBc8DBc7jBc6hAAA4AAEiAABGAADmAAF0AAFYAADaAADeBrBLBm0ZBh9DBfkjBdznBdIFAADuBdgHBdLfAACABdNVAACkBdPbAAECBdZXBdSdAABGBdUBAAAQBdWhAAC2BdYlAADQAAB6BdfBBdchAAA4BdepAAF2AAHCAAA2BdibAAECBdsBBdlhAAA4BdndAABGBdplAADQBdrXAAAQAAC4BdyXBdvhAAC2BdxlAADQAAB6AAA2BehhBeElBd3BAAA4Bd5XAAC2Bd_HBd8FAAC6Bd-bAACKAAA2BeBFAAC6BeDbAACKAAA2BeSHBeHfAACABeRbBeKXAAC2BeMdAAC0BeOBAAA4BeQFAAD0AAFUAAEeBeYFBeVbAAD0BeXdAADwAAD6BeaBAAA4BecXAAC2BegbBefdAAC0AAFUAAA2BfDdBeuHBelfAABUBenFAADwBetXBeqBAAAQBesbAAC0AAG8AAG-BewFAADwBe6BBezbAAC0Be1XAAAQBe5fBe4pAAA-AAICAADGBfCfBfBlBe-bAACKBfApAAA-AAHKAAB6AABYBfjXBfGBAAAQBfYHBfTbBfKFAAD0BfORBfNlAACKAAB6BfSTBfRlAACKAAB6AABCBfXFBfWlAAC6AAD6AAGmBfebBfbFAAD0BfdlAACKAAB6BfilBfhFAAC6AAGmAAD6AAEiBgeHBfnfAACABgdnBf8VBfrbAAEABfzhBfuBAACqBfwFAADsBfyXAAEkAAA2Bf7XBf2FAADsBf4BAAAQBf6lAADQAAB6AAGiBgOhBgHdBgABAABqBgCXAAEiBgEFAADwBgGbAAC0AAA2BgJlAADQBgNbBgMpAAFoAAFqAADqBgcXBgXFBgSdAADwBgUbAAD0BgWlAADQAADqBgZlAADQBgbBAAAQAAB6AAGiAAC8BhUBBg1FBgidAADwBgqhBglnAADYBgnlAAB6BgpbAAD0AAD6BgsXAAAQBg0fBgznBgwlAACSBgybAAD0AAC4AAEiAAEUBhTlBhIhBg5nAADQBg7bAAD8BhHfBg-XAAAQBhATAAHABhGVBhDRAAG0BhFdAAIGAAEQAACOAAC8BhKXAAAQBhSfBhRbBhOnAADQBhQdAAC0AAEiAADOAAGiAAEcBh8hBhtlBhYnAADQBhkXBhbdAAE-BhjfBhiVBhfFAAGyBhhpAAHCAAFqAACOAAC8BhsdBhrfBhoFAADwBhqbAAC0AAA2AACIAAFOBh7FBhwbAAD0BhydAADwBh6fBh5XBh4VBh3pAAHCAAFqAADqAADWAAGSAAEcAAEgBkrjBimnBiBdAABGBiTBBiSHBiNFBiGhAADYBiIlAADQBiKXAAEwBiMbAAECAAC4BiPfAACUBiRbAAECAAIEAAAGBijXBiWbAAECBiiHBifFBialAADQBicVAADsBiehAAC2AAEuBihfAACUAAIEAAAGBilfAACUAAFcBjsBBjrHBjChBi7lBisFAAB6BiubAACKBiwXAAC2Bi4VBizTAAGsBi1dAAG6Bi3RAACGAAEQBi6fAAHMAAIEBi9fAAHMBjBbBjAFAAFSAAFiAAEeBjcXBjLFBjGdAAE0BjIbAAA2BjKlAAHuAAD6BjVVBjORAACGBjSbBjRTAACCAABCBjUfAACIAAIEBjZbBjYlAACKAACMBjbfAACIAAIEBjqdBjpfBjgFAACWBjibAAC0BjmRBjlpAAA-AAIABjopAAA-AAIAAAG-AAEiAAAGBkQhBjvXAAC2Bj5dBj4fBjzbAAC0Bj3FBj2HAACWAAAGAAA2AAH8BkPfBkOVBkFbBj-TAABQBkAlAACKBkEFBkDHAADGAAAGAAFUBkNlBkMpBkLFBkKHAAA8AAAGAAA2AAH6AAD6AAE4AAFcBkqfBkpVBkYdBkVbAAC0BkXpAAA-AAH-BkoXBkfbBkcTAABQBkeRAABMAABCBknlBkmpBklFBkkHAAA8AAAGAAGmAAH-AAD6AAEiAACQAACEBmzHBmCBBlTFBlCnBkxhAADYBkzVAADsBk7XBk2lAADQBk4bAAA2Bk6dAAE0AADqBlBfBk-lAABOBlAdAACWAAEIAAGiBlSfBlRVBlGXAACIBlITAAACBlKdAACWBlQhBlNlAAB6BlPbAADGAAD6AAEiAACOAAC8Bl1fBlkhBlXnAABYBljVBlilBlbXAACIBldTAAGsBlfdAAG6BlhRAACGAAEQAAC6AACOBlwVBlnXAACIBlvbBlqTAABQBlsdAAC0BluRAACGAAEQAAHYBl0nBlzlAADQAAC6AACOBmBnBl6hBl5lAADQAAC6BmAXBl_bBl-lAADQAAC6AAIEAAGiAAC8BmYnBmVFBmGlAADQBmOXBmNhBmKdAAEiBmMpAAFsAAFqAAA4BmSdBmRfAACWAAH8BmUVAADsAAE4BmXlAADQAAC6BmyhBmxfBmkdBmdFAACWBmjlBmgXAAE-BmibAAC0AAA2AAC6BmwXBmrbBmoFAADGBmqlAAC4AAC6BmvlBmuFAAFCAAGwAAD6AAFMAAC8AAA4AAAGBocdBnrHBnqfBm5FAACWBnPXBnEhBm9nAAEiBm_lAAE-BnBpAAF6BnDbAAC0AAHaBnGBAACIBnIbAAC0BnOjBnNDBnMlAADEAAB6AAD0AAFSBnRbAAC0BnpBBnihBnVnAABYBndVBnYlAAG6BncjBnbDAAA4AAD0AACKBnhjBngDAAA4AAD0AACOBnojBnnDBnmlAADEAAC4AAD0AAC2AAA2AACcBoHXBnubAAC0BoGfBn5hBnynAAEiBn0lAAE-Bn4FBn3pAAF6AAHaAADCBn9BBn8FAAE0AADCBoFjBoElBoDDBoCFAAC6AADCAAAGAAF-AAEgAACcBobfBoKbAAC0BoaBBoZFBoUjBoTDBoQlAAC6BoShAAA4AAC4AAAGBoYhBoXlAAB6AACKAAC2AADCAAAYAACcBrAfBpjHBpGnBolFBoilAABOBokVAADsAAAsBoxBBoohAABYBoqXAACIBowjBotDAAFIBovlAADQAAGyAAC2Bo9DBo0jAAFIBo2lAADQBo8XBo7pBo6hAAG-AAB6AAA-AAHuBpFXBpAlAADQBpEbBpDhAAG-AAB6AAD0AAAQBpijBpPBBpKXAACIBpOhBpNpAAHKAABsAAEiBpTDBpSpAAF2AABsBphXBpghBpbbBpYFAADGBpalAAC4AABKBpflBpeFAAFCAAD0AAD6AABqAAAQAABGBq_VBq-pBqRXBpohAAHCBp2lBprnAADQBptTAAHIBpxBBpwRAABMAABCBp1DBp0RAABMAABCAAAGBqKFBqBbBp6BAAA2BqADBp9RAABMBp_TAABQAABeAAAGBqJBBqInBqHDBqGjAADuAACKAAAGAAD6AAF-BqQbBqNRAABMBqPTAABQAAHeAADCBq9BBqglBqVnAADQBqfhBqYFAAB6BqeDBqbTAAHIBqdjAAA4AABGAAAGAAEiBq0FBqpnBqkhAADYBqojBqnDAADuAAAGAAC2BqzbBqsTAABQBqyhBqxDBqwjAAA4AABGAAAGAAEiAAD6Bq8hBq7nBq6DBq5jAAA4AAEcAAAGAABIAAHGAAAYAABsAAAsAABaBw9fBuYHBsplBrsFBrHbAADGBrrZBrKDAACABrcBBrNhAAB6BrVjBrQdAAHoBrSXAACIBrUnAABOAAEiBrZVBrYXAACIAABWBrbXAACIAABWBrmjBrfdAAHoBrlXBrihAAC2BrknAABOAAHqAAAoBrqXBrphAAFCAAA4AAAoAAAaBsoDBrvZAACABsHjBr8BBrzhAAA4Br7bBr2nAAEeBr4XAAA6Br6dAAGoAAEiAAAaBsGbBr_nAAEeBsFXBsChAABuBsEdAAGoAAGcAAASAAAaBsZdBsSXBsPhBsMnAAEiBsOpAAF6AAFqBsRBAACIAAFEBsYbBsXBBsWhAAGYAAC2AAASAAAaBshXBsgpBsdhAAHCBsfBAACIAAFEAAA-BsnhBsmBBslpAAHKAAA-AAASAAC2AAAABuXjBtQZBstDAACABtDBBswhAAHMBsyXAACIBs-dBs1nAABGBs9VBs4RAACGBs8FBs7bAACgAAC4AAAAAADaBtCbBtBnAACUAAEiAAC4BtFnAACUBtPhBtIXAAC2BtOdBtNFBtMbAADGAAAoAAAAAAFWAAF4BtqDBtTnAAFIBtpdBtgXBtXhAABuBtfVBtaBAACIBtebBtdFAACgAAB6AAAaAADaBtohBtjBAAA4BtnbBtmFAADGAAASAAAaAAHEAABEBuCBBt5dBtuXAACIBt4hBtxnAABYBt3VBt2bBt1FAACgAAAAAAAaAADaAAHEBuBpBuAVBt9hAAHKBt_XAACIAAHEAAAsAABsBuMdBuLXBuKhBuHnAAEiBuJpAAF6AAF0AAF4AAAQBuWXBuVbBuUnBuTpBuShAAG-AAF4AABsAABEAAAaAAAQAAB4BvqlBvLbBvKDBuxBBuwFBufZAAD0BuhhAAB6BurdBuknAAD6BumjAAC6BuqVBupXAAA2AAC2AACOButjAAC6BuvXAAA2AAC2AABkBu9ZBu0jAACKBu8hBu3nAAEeBu5XAAC4Bu7FAAD0AABkAAEgBvJXBvAhAAC4BvIjBvDnAAEeBvHVBvGFAAC6AABkAACqAAEgAAAYAAAGBvpDBvoZBvnFBvQjAAC6BvWhBvTXAAGyBvVBAAB6AAAcBvmBBvjdBvanAABKBveRBvdXAAAQAABWBviVBvhXAAAQAABWAAB2BvlXAAAQAABWAAEgAABkAAAaAAAGBw8jBwTZBwABBv_DBvwnAACUBvyXAAAQBv6dBv5FBv2bAAD0Bv4hAAA4AAC4AABkBv-bBv9hAAA4AAEiAAD6AAAGBwShBwDXAAC2BwNdBwGnAABGBwMFBwLDBwKbAAD0AAAcAAAGAABkBwRVBwQnAACUAAFYAAEyAADoBw7DBwodBwfhBwcXBwZnAAEiBwbpAAF6AAF0BweBAAA4AAAYBwnBBwmXBwlFBwkbAAA2AAAaAABkAAHEAADoBw6pBw1XBwshAAHCBw0VBwzFBwybBwxBAAA2AADoAAAaAABkAAAsBw5BBw4hAAA4AAHEAAAYAABsAAAGAAB4BynZBx0jBxjDBxibBxDlAACKBxVhBxUnBxHBAAA4BxRHBxKXAAC2BxMdAABGBxOVAACkBxQFAAD0AADyBxTXAAC2AACIAADeBxhXBxYBAAAQBxgHBxfnBxcdAABGBxeFAAD0AAB6AADeAADoAAGaAABcBxzbBxmlAACKBxuBBxtFBxqhAAFSBxsXAAA2AAGaAAAABxyXBxxhAAC2AAF4AAH8AABcByQDByPlByObByFhBx6BAAD8Bx8XAAC4ByEHByDnByAdAAD6ByCFAAD0AAGGAAC8AACIByNXByIBAAAQByMHByLFAAD0AAFEAAEgAAGiAABcAAB4BymHByllBycBBybbByaFByXhAAB6ByZXAAA2AAGiAAAAAABcBykXByjnByibByhhAAC4AAA4AABcAAC8AAH8AAB4AAAGAACcCIcnCDZdB54HB0hfBzUhByvBAABYByxXAAEiBzBZBy0DAABUBy6lBy3bAAD6By5FAABOAAA2By8jAABGBzAFBy_bAADGAAA6AAC6BzLbBzElAAD6BzKDBzHjAAFIBzJFAADGAAHuAAAQBzTDBzOjAAFIBzSlBzRFAABOAAA2AACKAAAQBz4lBzrZBzYDAABUBzajAABGBzcFAABOBzkJBzfbAAD6BzjBBziXAACIAAHYAAA4BzmbAAD6BzqBBzpXAACIAAHYAAA4BztbAAD6BzvFAABOBzzjBzyDAAFIAAD0Bz3XBz2BAACIAAFSAAC2B0MjBz7ZAABGBz9DAAFIB0FBB0AXAACIB0EbB0DFAADGAAGyAAC4B0LXB0KFB0JbAADGAAD8AAB6AAAQB0YBB0PXAACIB0XZB0SDAABUB0WbB0VFAADGAAC6AAC4AAC2B0gDB0bZAABUB0fFB0ebAADGAACKAAB6AAA4B21ZB0kjAABGB1ihB0nXAAEiB03BB0qVAACqB02TB0zlB0uFAAB6B0wbAAD6B0yRAABCAABMB01RAABCAABMAAAEB1NbB06lAAD6B1MTB1FJB0-RAABCB1EVB1BDAAAiB1DFAACgAAC6AABMB1LDB1IVAAAiB1KRAABCAABMAAH8AAAKB1hTB1aDB1ZFB1SlAABKB1YLB1VRAABCB1XVAAAiAABMAABcAAA2B1gJB1flB1eLAABEAABcAAA6AAH8AAAKB2KlB1lbAAD6B2JTB1-XB1xBB1qDAAAQB1sFAAFUB1wJB1vLAABEAABcAAIEB19DB10FAABKB18LB13JAABEB15RAAEQB17VAAAiAAEYAABcAAA4B2IJB2FFB2CDAABKB2ELAABEAABcB2HLAABEAABcAAGiAAAKB2uXB2tTB2eBB2PDAAAQB2dFB2SVAAEyB2YJB2VLAAASB2XbAAA2AABcB2cLB2bRAAEQAAEYAAB4AAC6B2sDB2rFB2oLB2jJAAAAB2lVAAAiB2nRAAEQAAEYB2qbAAD0AABcAAB6AAA4AAAKB20JB2zbB2yLAAAaAAGaAAC4AAGiB53TB4aXB25hAAEiB3blB28bAAD6B3KFB2_BAAFUB3JJB3EDB3DLAAAAAABcB3ILB3HjAAB4AAA4AABcAACcB3aDB3TjB3OBAAFMB3SJB3RLAAB4AABcAACcB3ZJB3YBB3XLAAFWAABcAAFSAACcAAD0B4BjB3sBB3fDAAFMB3hVAAEyB3rJB3oFB3lLAAFKB3nbAAA2AABcB3qRAAEQAAHwAACcB32DB31FB3wbAAGwB30LB3zJAAAAAACcAABcAAB6B4AbB3_JB3-FB37RAAEQB39VAACgAAG0AAB6AACcAAD8B4PBB4OLB4FVAAEyB4NJB4MbB4JDAAAoB4LFAAA2AAC6AACKAACcAAGkB4ZJB4YbB4XFB4WLB4VDAAAAAAA4AAGkAAB6AACKAACcB5EhB4hBB4eVAACqB4gRAABCAABMB5DDB4yjB4lVAACkB4rbB4olAAD6B4qRAABCAABMB4xLB4wJB4vFAAAAAAA2AACcAABcB48lB41bAAD6B47JB46FB45LAAAAAABcAAA2AACcB5CLB5BFB5AJAAAAAACcAAHuAAGkAAAQB5alB5HbAAD6B5ZJB5SFB5RjB5MDAAC6B5OVAABAB5QLAAB4AABcAAC2B5YjB5XDB5WLAAB4AABcAAD0AAC2AACcB52jB5lDB5kLB5fVAACkB5jJB5ipAAF2AAHCAACcAAGaB51BB50LB5zFB5sVB5rbAACgAAC4B5yJB5xbB5wpAAGMAAHCAAC4AACcAAGyAAGaAAAQAAC2AAAKB88ZB57jAABGB69lB6khB5_XAAEiB6BbAAD6B6RBB6EDAABqB6QJB6HLAABEB6LTB6KFAAB6AABkB6PfB6OFAAB6AABkAAAKAAAGB6jLB6UJAABEB6aTB6ZDB6YFAABKAAA2AAAGB6ifB6hpB6gDB6fFAABKAAA2AAAGAAAuAAAKAAAcB6yJB6nLAABEB6pbAAD6B6xFB6sDAABKB6wXB6vBAAFUAAA4AABmAABkB68DB61FAABKB67BB64bAAD6B66XAAAQAADOAAEgAAAGB8BhB7sDB7BBAABqB7XTB7EXAAEiB7QFB7NLB7IJAAAAB7KRAABCB7MbAAD0AADWB7PbAAD0AAAcB7WLB7VJB7UbAAAaAAA2AAEcAABkB7rpB7aXAAEiB7qRB7jbB7eFAAD0B7iLB7hJAAAaAAEcAABkB7pLB7oFB7nJAAAAAADWAAA2AAAcAADSAAAuB8AJB7_LB7wXAAEiB7-FB7zBAAGcB75RB72TAABCB74VAAB2AAAEB79TB78bAAAaAAA6AADSAAC6AADkAAAGB8zBB8oDB8FXAAAQB8dJB8OLB8JFAAAAB8NfB8MbAAAaAAC4AAFCB8cfB8VTB8UFB8TbAAD0AAC4AABkB8bpB8abB8ZFAAD0AABkAAC4AAAuAAGaB8nFB8iTB8hbAAD0AAC4B8mpB8lbAAD0AAC4AAAuAAEcB8yJB8xLB8wFB8tXAAASB8vbAAAaAAC4AAC6AADkAAAGB87JB86LB85DB84FAAAAAAB6AAA4AADoAAEgB_sXB8_hAAEiB-LBB9UbB9DlAAD6B9FFAAA2B9TLB9MDB9JJAAAoB9LjAAFMAAEcB9SJB9RpB9QjAAGMAAC6AAA8AAAGAABkB94DB9vJB9cLB9ZlAAFWB9bjAAFMAACKB9kTB9jFB9glAAFUB9ijAAFMAACKAABkB9ufB9tFB9olAAFUB9spB9rjAAFMAACKAAAuAABkAAAKB93fB9yjAAFMB92lB91FAAFUAADCAACKAACcB-KJB-JLB-IFB99jAAFKB-BTB-AlAAFUAACKB-HfB-GVB-FlAAFUAACKAAAEAAAKAAD0AAEOAAAGB_JlB-ObAAD6B--fB-tjB-eTB-ZDB-UFAAC6B-YJB-XLAAB4AABkAADCB-dJB-cLAAB4AAEOAAAGB-sVB-nFB-iDAAC6B-mJB-lLAAB4AAEOAAAGB-rLB-qJAAB4AADCAABkAAAEB-9JB-8DB-1TB-0FB-zLAAAAAAFeAAFSB-7RB-6FB-5LAAAAAAFeAAFSAADSAAA4AAEgB_IJB_HTB_GDB_FFB_ELAAAAAABcAADGAACAAAAKAACcB_rLB_YJB_PDB_OFAAAAAAB6B_XjB_WfB_VpB_UbAAGMAAD8AAHKAACAAAA4B_qjB_pfB_oDB_nFB_iRB_fTAAEQB_hVAABMAAAEB_mTB_lbAAGwAAF-AADSAAB6AAAGAACcAAEgAADoCCcJCBJbB_wlAAD6CAohB_9BB_0FAAGmB_8LB_3DAAHqB_7pB_6jAAGMAAC6AAA8AABkCARTCAQDCAFFCACLAAAACAEjAAGwAAHcCAPLCAIRAABCCAOVCANjCAMpAAGMAAA8AAHuAACGAABkAAAQCAdLCAcRCAbDCAWFAAAACAapCAZVAAB2AAAEAAAuAAAQAADSCAnRCAmjCAlpCAkfCAjVAAB2AAAEAAAKAAAuAAHcAADSCA-DCA5BCAyFCAtLAAAACAxfCAwjAAGwAAC2AAGaCA4LCA3pCA2jAAGMAAC2AAA8AABkCA9LCA8FAAAAAAB6AADoCBIBCBHfCBGpCBFjCBELAAGMAAH0AAC2AAHyAACAAAAQCBzLCBkDCBhBCBchCBPFAAAACBVTCBSjAAA4CBUlAAF4AACKCBXlAAF4CBbfCBajAAA4AACKAAAKCBglCBfjAAB4AAC2AAC4CBjFAAAAAAA2CByBCBthCBsFCBpjAAFECBrlAAB6AACKAAD0CBxjCBwlAAB4AAC4AAC2AAAQCCbBCCaDCCHTCCAhCB5RAABCCB_FCB8lAAB6CB-jAAA4AACKAABkCCGlCCFFCCEjAAC6AAC2AABkAAC4CCZfCCYFCCPlCCMhAAB6CCOjAAC6AAC2CCXpCCWhCCVRCCUVAAB2AAAEAAA0AAC4AAAuAABkAAAKAAEOAAAcCDYfCCxbCCglAAD6CCwBCCpFCCkhAAGmCCoDCCnjAAGwAAC2AAAGCCvDCCujCCthAAA4AAHGAAEcAAAGAAAYCDXLCDWBCDVFCDEjCDDDCC-TCC5RAACsCC7hAAA4CC9lAAC6AAC4CDAhAAA4CDClAAC6AAC4AAAGCDUhCDNTCDIRAABCCDMDCDLlAAB6AACKAAAGCDTpCDSVCDRRAAB2AADAAAAEAAAuAAC2AADCAAAYAAAaAACcCIbfCF-HCERhCDeBAABYCDgXAAG-CD-DCDvFCDklAABOCDupCDnjAAFICDpbAADGCDtJCDsLAAAAAAC0AADgAADKCD9VCDyjAACkCD8pCD7bCD2ZAACACD6JCD5LAAB0AAE0AAAqAAA2AADKAAAUCEQJCEJFCEClAABOCEEbAADGCEILCEHZAAE2AAAQAAC0CEPLCEOZCENbAAAaAAA2AAAQAAE0AAFgCE_lCEejCEVDAAFICEXFAABOCEZZAACUCEdJCEcLAAB4AADwAAAqCEwJCEhFAABOCEjbAAEeCErXCEmBAACICEqZCEpLAAHQAAC0AAFSCEvLCEuZAAHQAAC2AAC0CE-pCE9VCE0FAAA8CE8XCE3BAACICE7DCE6ZAACAAAAqAAA4AADcAAAUAADKCFhXCFgpCFDBAACICFVDCFGjAAFICFQJCFLbCFKFAADGAAB6CFPVCFOZAACAAACKAAAUCFUVCFTZAACAAAAqAAAUCFfFCFeVCFbZCFajAACUAAA4CFdbAADGAAD8AAAUAAB6AADKCF9LCF2jCFlDAAFICFnZAACUCF1JCF0pCFzBCFyVCFtRAACGCFxFCFwbAADGAAC4AAGyAAAUAAAQAADKAAAqCF8JCF7ZCF6bAAAaAAC4AAC2AADcAAE-CIaVCIZpCHGXCGDhAAG-CGpZCGWBCGHDAAAQCGPFCGKbAAA2CGOJCGNLAAASAAC0AAAGCGVJCGULCGTbAAAaAADMAABkAAAGCGYjAACUCGoJCGhLCGclAAHQCGgFCGfDAAAAAAA4AAB6CGnFCGmDCGlbAAD0AAC0AAA4AABkAAEgCG9bCG8DCGtlAAEeCG1FCGwBAAA2CG0JCGzLAAAAAADoAAAqCG7JCG6BCG5LAAAoAABkAAB6AAAqAABiCHFFCHEDCHDJCHCLAAAAAAC0AAAqAABiAADMCIYBCHxZCHahCHLDAACYCHTFCHObAAG8CHSLCHRJAAHWAAAGAAC0CHZbCHWlAAEeCHYjAACUAAC6AADMCHmbCHdlAAEeCHlFCHgDAAD0CHkJCHjLAAAaAAE-AAAGAAHgCHwFCHvlCHqDAACSCHuLCHtJAAHQAAAGAAC0AAC4AADMCINFCIAhCH_DCH2lAAB6CH-JCH5RAAB2CH7LAAAACH9bAAG8AAC0AAAqAABiCIMJCIHlCIGDCIFjAAC6AAC2AABiCILLCIKDAAAAAABiAAE-AAAqCIXbCIQlAAEeCIWhCIVDCIUjAAA4AAHsAABiAAHgAADMAADUAADKAAAUAAAWCPmfCL1HCKgdCKfVCKepCJTDCIkZAAAiCI6XCInhAAF6CIpBAACICIxFCIsbAACgCIulAAA8CIwjAAF2AACKCIzjAAF2CI5LCI4bCI3JAAB0AACwAAFSAADYCJKbCI9lAAGOCI_FAACgCJHBCJChAAHKCJGJCJFLAAB0AADQAAEmCJJjAAF2AAHuCJMjAAF2CJSJCJRlCJQLAAFQAAECAACKAACwCJxBCJWXAACICJilCJZFAAA8CJbbAAGOCJhZCJejAAA-CJghAAHKAAHYAAD0CJoFCJlbAACgCJnhAAHKAAC4CJwjCJrZAAA-CJvJCJuhAAHKAAGyAACuAAC6CKFFCJ0bAACgCJ-hCJ3XAAF6CJ9ZCJ6lAAA8CJ8jAAA-AAA6AAAQCKCZCKBjAAA-AAA4CKElAAA8AAD8CKThCKIXAAF6CKSZCKLjAAA-CKRlCKQLCKPJAAIIAACwAADuAAC6AAAQCKdjCKclCKXZAAA-CKbLCKaJAAB4AACeAADYAAB6AAA4AAAwAACaCL0pCLzVCLIXCKlBAACICKnhAAHCCK1DCKuFCKrZAACACKtjAAF2AABGCK0LCKxZAACACKzjAAF2AABGAADYCK_FCK-ZCK9JCK6LAAE2CK8bAADGAAC0AACeAABqCLHLCLGZCLFJCLEbAAAaAAGmAACeAABqAADYCLMBCLLhAAHKAAEiCLcDCLTFCLQZAACACLSjAAF2AABGCLbLCLalCLXJAAFQCLZjAAF2AACwAAFUAAE0CLmFCLlJCLkZCLhbAADGCLjlAAA8AAD6AAAQAAFgCLyhCLxLCLwlCLvJCLuZCLtjAAB4AAFMAAAQAAFgAAFUAAE0AAEiAAAUAAAwCPlVCPkpCOHdCNUlCMlhCL8XAAF6CMMZCL_jAAA-CMLDCMCFAAIKCMEbAAGOCMKBCMJLCMIJAAF4AACwAABkAAA2AACoCMObAAGOCMgLCMbJCMWDCMTBAAF4CMVFAAAAAAA2CMaBCMZFAAB6AAD0AAAQCMfBCMeFAAB6AADCAAAYCMkFCMjBAAB6AAAcAABkCM9jCMoZAAA-CM0JCMrLAAB4CMzBCMubAAGOCMyFCMxDAAC6AAEOAABkAABgCM8BCM3bAAGOCM7FCM6DAAC6AAAGAADCAABgCNTBCNSDCNJZCNCRAAG0CNIJCNFLAAIICNHFAAIKAABkAACwCNRXCNMbAAGOCNQJCNPLAAFaAAECAACwAAC2AACoAABgCN-jCNphCNYXAAF6CNoFCNbZAAA-CNjJCNiLCNfBAAFECNhDAAAAAAAQAADQCNnDCNmBAAA4AAAYAAAGAACmCN9BCNsZAAA-CN8FCN1bCNwXAAA2CN0JCNzLAAGMAADQAAEmCN7JCN6LCN5DAAAAAAEMAADQAAEKAACmAABgCOGDCOFJCOELCODFAAAAAACmAADQAACwAACoCOzXCOeZCOLhAAHCCOdBCOODAAAQCOWFCOVjCOSbAAA2COUlAAHuAAD6AACoCOcjCObbCOalAACKAACmAADMAACoAABgCOyDCOrlCOihAAHCCOqjCOlFAAC6COpBCOobAAA6AADMAABgAABGCOxJCOwFCOvLAAAAAADQAACmAAAqAABiCPjBCPOlCPDjCO6DCO5hAAA4AAEiCPCZCO9bAACKCPBFCPAhAAB6AAEiAADMAABiCPNZCPMDCPLhCPIFAAB6CPKbAAD8AADMAAEiAACoAABGCPaZCPZFCPYbCPTDAAD0CPXjCPWhAAFSAAEiAACoAAD6AACmCPiJCPhDCPghCPfjAAA4AABGAAEiAABiAAAqAADUAAAwAACaAAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0996
