module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0979

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [65], [132], [513], [516], [260], [514], [130], [68]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1644, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33370, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6297, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55385, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59497, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨864, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨51209, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065068, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1075305, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41110, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨6197, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨18533, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217189, ⟨[(0,6), (2,6), (2,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1148928, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨34963, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114259, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨525420, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1292, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399365, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨622739, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨385033, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨327731, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨525664, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333830, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨418960, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450704, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨13916, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨25856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590857, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361225, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328969, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21514, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53258, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1311488, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨206854, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1179658, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656394, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414976, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1440, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1331248, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1204272, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨19465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨37030, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37478, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨10409, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨854, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨525654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216208, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨353289, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352457, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1073164, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430240, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430688, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨25612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1138693, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨19717, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1329157, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨19205, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨804869, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1394700, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346880, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨347148, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378892, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346208, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨346316, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨13258, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨1180976, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨12458, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨379040, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨444565, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51365, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673845, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1198133, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1198083, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨787468, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33548, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442460, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17498, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393386, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨346198, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨18515, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1312000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨209065, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1331206, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨446476, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21296, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨21564, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨403459, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨207018, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1134645, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1069116, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1067017, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638565, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067173, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069200, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1338, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10291, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨21404, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨807068, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨12444, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨21254, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨21766, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨24662, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨399529, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1134595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1204230, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨34981, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352339, ⟨[(0,6), (1,6), (1,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨450570, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333994, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨198233, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34825, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨656550, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341593, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798800, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨11529, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7769, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨799754, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1847306, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1323018, ⟨[(1,6), (4,6), (1,9), (2,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1583209, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨823344, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430092, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨821253, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1316921, ⟨[(0,6), (4,6), (1,7), (2,7), (0,9), (1,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365155, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨626691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨216074, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨247818, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572954, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413792, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨349081, ⟨[(0,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨610457, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨414464, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨19251, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨804915, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1394746, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1329203, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨1069066, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442474, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨972, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨207004, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1585244, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨655462, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨673795, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨215142, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨340121, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨805033, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨393372, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨630835, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨696368, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨667744, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨787606, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1585258, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11881, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1185801, ⟨[(0,6), (4,6), (0,9), (1,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210185, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333980, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1138739, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1073210, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565334, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨630789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨38192, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨626741, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨20582, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨11209, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨403609, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨36924, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨807082, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨348931, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BMedAgDbAR8HAC5FAAGfAADIAAIpAADEAAKVAADMAB2PAA1ZAAOJAAFEAAklAARDAABQAAbXAAUBAAAoAAWNAADOAAYjAABaAAahAABoAABuAAdjAABaAAfNAADOAAjhAAinAABKAACkAAA0AAmLAABwAA0RAApNAADOAAzjAAsDAABQAAwhAAvnAACUAAF8AAynAACUAAF8AABsAAEYAA3NAADOAA5LAABwABRlAA8nAABKABQJABJXABAjAAHEABIRABDBAAAoABFhAABoABHDAAAOAABuAABeABPhABMBAACSABODAAAOAAAcAAA0AAFiABpJABoRABfXABWBAAAoABYDAAAOABchABbnAACgAAF8ABeTAABSAAGKABnhABiDAAAOABmBABlnAADCAAF8AAAcAAA0AAEYAB1nAB0RABvXABuTAABSAACuABzhAByTAABSAACuAAA0AAEYAAFiACcLAB5NAAAqACVJAB-lAB9nAABKAAB0ACUTACBZAADwACLXACEBAAAoACKnACHjAACcACJRAABSAAEYAAB0ACThACSnACPBAADCACRDAAAAAAAcAAB0AAA0AAAEACbnACaZACZjAACUAAAyAAA2AAB0AC4lACfnAABKAC3NACyJACjDAAFMACrhACmXAABoACoZAAEWACqBAACSAAAcACtZAAEWACxBACwXAAAoAAA0AAGMAC2jAC1ZAABaAAA2AAAyAAB0AADyAItlAEKLADzPADOZAC_JAADwADBDAADuADDNAAAqADFpAABMADHfAAA-ADJVAACyADLjAABaADNnAABKAACkADQfAAA-ADSpAABMADUVAACyADkXADXBAACqADZNAAAqADhJADchAABoADeDAAAOADgjAABsAABuADjnAABKAAFiADmNAAAqADwJADpjAABsADvhADsBAAC6ADuDAAAOAAAcAAA0ADynAABKAAFiAD7ZAD2JAADwAD4jAABaAD6pAABMAAAyAD9NAAAqAEDfAEApAABMAECnAABKAAB0AEJJAEGpAABMAEInAABKAAB0AAA2AFyfAEpDAEOZAACCAEWBAERhAABWAETXAAAeAEVjAAFYAAA4AEYjAAFYAEapAABMAEiJAEdNAAEOAEfnAABKAEhPAAAOAAB0AEknAABKAEoPAEnNAAAMAACkAAAyAFRBAEshAABWAEuXAAAeAEwnAABKAE8NAEzPAAAMAE1pAABMAE7JAE4ZAAEWAE6jAAEeAAA4AAAAAFIRAFHjAFApAABMAFCVAAByAFGPAFFJAABkAAAAAAB0AAG4AFQJAFNPAFMjAABkAAG4AFPpAABMAAB0AAAAAFxJAFejAFVPAABkAFXZAABaAFZnAABKAFbpAABMAFdNAAEeAAB0AFgnAABKAFwNAFjPAAAMAFlpAABMAFvhAFuVAFpRAAByAFrZAAEWAFtXAABoAAAcAAFkAABuAAG4AAAAAGkZAF1pAABMAF3jAABaAGdPAGMJAF7NAAEWAF9VAAFAAGHhAGABAAG-AGCnAABKAGGRAGFDAAAOAAG4AABeAGJDAAAOAGLnAABKAAG4AGcDAGPVAACAAGRNAAHwAGbRAGYhAGVXAABoAGXnAABKAACkAGanAABKAACkAADqAAAAAGjJAGgNAAEWAGinAABKAAB0AAAyAISJAHdPAG8NAGppAAAkAGrVAAAKAG1XAGuBAADAAGwhAABoAGyDAAAOAG0jAAEeAABuAG7hAG4BAAC-AG6DAAAOAAAcAAA0AG-DAAAOAHMhAHJBAHCVAAC8AHEpAABMAHGnAABKAHIjAABmAAG4AHLXAABoAAAcAHajAHPpAAAyAHZXAHSVAABiAHYTAHVnAABKAHXBAAHsAAGMAACoAAA0AHcnAABKAAG4AIRDAH6NAHzXAHiBAAEUAHkjAAEeAHuRAHnpAABMAHphAABoAHrVAAByAHtnAABKAAEyAHwnAABKAHyVAAEMAACWAH1pAABMAH5hAH4BAAFWAAFUAAA0AIKRAH9pAABMAIDXAIAVAAByAICTAABSAAAEAIJhAIGVAAByAIITAABSAAAEAAA0AIQTAINpAABMAIPnAABKAAB0AAAIAACmAIsPAIpNAIeBAIXVAAAKAIZpAAAkAIbXAADAAIdhAAC-AAA0AIgpAAAkAIoXAIjhAABoAIlVAAAKAInnAABKAAHmAAAsAIrnAABKAAFiAAA2ANlLAKuPAIxNAAAqAJRJAI0ZAADwAJIjAI3pAAAyAI9XAI6BAACqAI8hAAC2AACSAI_fAAA-AJBVAACyAJHhAJEBAABmAJGDAAAOAAAcAAA0AJOBAJLXAACqAJNDAAAOAABUAJQDAAAOAABUAJpDAJUZAADuAJWfAAA-AJYVAACyAJapAAE2AJiXAJhnAJeBAACqAJghAACgAACSAAFiAJohAJnRAJmTAABSAACuAAEYAAA0AKDBAJsXAACqAJ-RAJvVAAByAJxfAAA-AJ5ZAJ4jAJ1pAACQAJ3hAAEaAAA0AABUAJ9hAJ8TAABSAACuAABgAKApAAE2AKCVAACyAAEYAKbRAKGVAAByAKajAKTZAKKpAACQAKMfAAA-AKShAKPXAAA4AKRnAACUAAGGAACSAKVfAAA-AKZXAKYTAABSAACuAAAcAABUAKtjAKiZAKfpAACQAKhVAACyAAEYAKkfAAA-AKsnAKrTAKqXAKphAACgAACSAAAcAACsAAFiAABUAKwNAAAqAMODALBZAK0pAAGoAK2fAACCAK4VAACAALATAK7JAADwAK_jAK-nAACUAAB0AAAyAAAEALnJALEpAAHeALWXALHBAAE8ALNRALKVAAByALMTAABSAAAEALVnALQjAACcALUTALThAACgAACSAACEAAB0ALmnALZjAACcALfRALcVAAByALeTAABSAAAEALlhALkBALjVAAB2AAEYAABIAAA4AAB0AMNfAL-jALxBALsXAAAeALunAACMALwpAACIAAB0AL5VAL0RAAByAL2nAACKAL4pAACIAAB0AL7pAACIAL9nAACMAAB0AMGBAMBXAAAeAMFpAMEhAAB-AAA4AAAyAMMpAMLXAMKhAAA0AACSAABIAAAyAAA2ANkjAMnJAMSZAADwAMiXAMfBAMWpAACeAMYVAACiAMafAAAeAMeTAMdnAACcAAB0AAAEAMhhAAC2AACSAMkpAACeAMmnAACcAAB0ANHBAM8VAMrXAACiAMtRAAByAMzZAMwpAACQAMynAACUAAB0AM7fAM6hAM3nAAB2AM5pAAB-AAB0AABgAAA2ANGnAM_ZAACUANFfANCXAAAeANEhAAB4AABgAAA2AAHOANNZANKnAACUANMpAACQAAB0ANjfANWRANRVAAByANVhANUTAABSAAAEAACSANihANhTANgXANbnAACgANfVANepAAA0AAB0AACwAAAcAACsAACSAAA2AABUAP7DAOCZANpfAACCAN_PANspAAGoANuVAACAANwNAAHwAN-RAN9nAN4hAN1jAACUAN3JAAAOAABsAN8BAN7XAAAcAAA0AACSAAF8AAEYAOBpAAGoAADyAO2PAOFJAAAOAOnNAOWBAOJXAADAAOLVAAAKAONpAAAkAOPfAAAMAOVRAOUhAOTjAABuAABsAAA0AAEYAOmjAOZfAAAMAObVAAAKAOdpAAAkAOlRAOkXAOjhAOinAACgAAF-AACSAAAsAAEYAABsAO1jAO0nAOvBAOsXAAG6AOuhAABuAAGEAOzXAOyhAACgAACSAAAsAAF8AABsAPyfAPTBAO6XAAAeAPMVAPBjAO-nAACKAPApAACIAADyAPLJAPENAAEMAPGRAAByAPKhAPJnAAB2AAF8AAA4AABsAPSpAPPjAACIAPRhAAB-AAA4AADyAPbjAPWnAACMAPaVAPZpAACIAADyAAGyAPxJAPeNAAEOAPoRAPhVAAByAPnnAPmXAPlhAACgAACSAABIAAF8APwVAPvpAPuXAPthAAA0AACSAABIAADyAACWAABsAP6nAP5jAP2VAACKAP4pAACIAADyAADGAAG0AQ3PAQ2JAQPNAQAZAAEWAQIBAQDXAADAAQHhAQGjAABmAABUAABgAQOjAQNXAQMhAAEAAACSAAAcAABUAQ1jAQWZAQTpAAAyAQVnAACUAAF8AQmBAQjXAQafAAAeAQcVAACiAQepAAAyAQiRAQhTAABSAACoAAEYAQlhAABmAABgAQ0hAQzXAQqfAAD0AQuRAQtTAABSAACoAQyTAQxnAACgAAF8AAAaAAAcAACSAABUAAAAARfBARYfAQ7XAAAeARPVAROjAQ_RAAByARFhARCnAAB2AREpAAB-AADyARNZARKNARJJAAEWAAAAARMpAACQAADyAABgAABUARXnARWjARTZAACUARVhAAB4AABgAABUAAGyARenARdZARcjAACUAABUAACmAAG0AR7JARqnARlZARkjAACUAABUARpXARohAACgAACSAAAcAR6fAR5VAR4NARvZAAEWAR3hARyRAAByAR2XAR1pAAA0AADyAAAcAACSAAF8AAGyAAG0AAAAAU-lAS_LAScJASBZAADwASDjAABsASFpAABMASbDASOBASJXAAE8ASLNAAAqASNhAABcAAA4ASQNAAAqASWfASTPAAA-ASVnAABKAAB0ASahASZXAABoAAFgAAB-AACIAS4PASfpAABMAShfAAA-ASjNAAAqASlnAABKAS3DAS2ZASxBASqFAABQASuRAStjAABaAACkASwjAABaAACkAS1hAS0jAABaAACkAAB4AAFiAAGSAS6NAAAqAS8nAABKAS-pAABMAAB0AUPFAToDATDZAABQATLBATGXAAAoATIhAACSATKjAABUAAA4ATNjAABUATjfATQpAABMATSnAABKATYNATVPAAAMATXJAAFMAAAyATeRATdhATcXAABoAAHUAAB-ATiJAThPAAAmAAB0AACkATnhATmXAABoAAFgAAGCATqpAABMAUOjATtnAABKATvZAABaAUNfAT2PATzNAAAMAT1JAABkAAGSAUIRAT_BAT6XAAAoAT-NAT9JAAEeAAAOAAB0AUHJAUCVAAByAUGhAUFNAAEeAAB0AAB2AAAOAUMNAULJAAEeAAAOAAB0AAC4AACIAURpAABMAUTnAABKAU9NAU8PAUXfAAAMAUZVAAAKAUrhAUmDAUlRAUeXAABoAUkBAUhZAADsAUjJAAFWAAHuAAFgAABGAUqjAUpJAAEeAAAAAACIAU7BAU2DAU1RAU0XAUxZAAAcAUzJAAEUAAHuAAA0AABGAU6jAU5JAAEeAAAAAACIAAB2AABwAABCAZyLAX3FAV8JAVDDAAAAAVfjAVGZAADwAVUBAVJXAAAoAVLpAACeAVTfAVOnAACcAVQNAAAqAVSPAAA-AAB0AAC4AVefAVXPAAA-AVZNAAAqAVbnAACcAVdpAACeAAB0AAC4AVhZAADwAVxBAVmPAVlfAAA-AAC4AVoNAAAqAVwfAVvpAVshAADQAVuXAAAoAAA4AACIAAC4AV7fAV0PAAA-AV6hAV5pAV4XAAA0AAAcAACIAABuAAC4AXCPAV_NAAAqAWBfAAA-AWhBAWQDAWFpAAE2AWHZAABQAWPnAWKXAAAoAWMVAACyAWOhAADCAAA0AAFiAWSpAAE2AWgnAWZRAWWVAAByAWYTAABSAAAGAWfTAWchAADCAWeXAAAoAAA0AAAGAAGSAWxDAWkZAABQAWmVAACyAWshAWrXAWqnAACgAAFiAAFgAWwnAWvpAAE2AAB-AAB2AXBZAW0pAAE2AXAhAW_jAW8RAW5VAAByAW7XAAA4AAFgAW-XAAA4AAFgAACIAAB-AAC4AX2DAXFZAABQAXdBAXINAAAqAXOjAXLnAAH2AXNpAAFSAAB0AXcfAXbnAXShAADCAXYRAXVVAAByAXXTAABSAAAEAXaXAAAoAAA4AACkAAA2AXfNAAAqAX1fAXujAXjpAAFSAXpRAXmVAAByAXonAAH2AAB0AXtVAXsnAAH2AAB0AAEYAX0hAXzpAXyXAAA0AAAQAAAyAABmAAA2AAAOAX9PAX6fAAA-AX8pAAE2AAEKAY7JAYEjAYBnAACcAYDpAACeAAEKAYcRAYHZAADwAYbfAYKVAAByAYaDAYRBAYONAAAqAYQTAABSAAAEAYZhAYUNAAAqAYYXAYXnAACgAAEEAABIAACSAABUAAGAAY6pAY3fAYgNAAAqAYshAYrDAYkBAAHcAYqVAYnXAAA0AYpZAADwAABIAABGAABUAY2VAY1BAY0DAYxXAAE8AYzZAADwAAA4AABUAACSAABGAY5ZAADwAAGAAAEKAZxjAZaRAY_NAAAqAZVfAZCVAAByAZUnAZFZAACUAZNXAZIhAACgAZMBAZLDAAG6AAAOAACSAZTBAZSDAZRTAABSAAAEAAAOAAAQAAEEAZZZAZYnAACUAAHAAAA2AZwpAZdZAACQAZvfAZuDAZpBAZiXAAECAZkNAAAqAZoVAZnhAABuAAHaAABGAZthAZsXAAA0AAAQAACSAAAOAAA2AAEKAAHEAewFAcZPAaoNAZ9JAZ4DAAFMAZ6ZAAEWAZ8fAAAMAAC4AZ_pAAAkAaBVAAAKAanRAaUBAaTjAaGXAAAoAaMZAaJhAACYAaLfAAAMAAA0AaOfAAAMAaShAaRDAABuAAC4AAA0AABsAamhAaljAaeZAaZDAABQAabXAAA4AadfAAAMAAFgAakXAahfAAAMAajDAACGAAC4AAGIAABsAAB-AAEYAcYnAbVjAasDAAH2AauZAACUAbGBAa7RAa6fAazhAADCAa1VAAByAa3JAABEAa5XAAAoAAGEAAC4Aa9hAADCAbBJAbAfAABEAAC4AbFfAbEXAAAoAAGEAAC4AbUfAbJJAABEAbPRAbOXAbNhAACgAABcAAAcAbThAbSXAACgAAAcAABcAAC4AbxBAbYhAADCAbmRAbbXAAAoAblZAbeDAABQAbkJAbhVAAByAbjpAAE4AACIAABsAAA4AbwJAbtZAbqDAABQAbspAAE4AACIAbvXAAAoAAA4AABsAb_ZAb-JAb5RAb2DAABQAb4pAAE4AACIAb7pAAE4Ab9DAABQAACIAABsAcRhAcCXAACgAcQfAcJRAcIJAcHDAAAmAAAcAABsAcPpAcOJAcNDAAAmAAAcAABsAAHUAAFgAcXfAcWJAcVDAAAmAABuAABsAAGCAAF8AdvDAdIBAc1nAcejAAH2AcgZAABQAc0JAcrRAckNAAFMAcmXAAAoAcqfAcphAADCAAA4AADGActNAAFMAczTAcwhAADCAcyXAAAoAAA4AAAaAABsAc3ZAABQAdHfAdGpAc7XAAAoAdFVAc-RAAByAdAjAAFSAdEJAdDNAAFMAAF8AABsAAGyAADyAAG0AdKZAABQAdUjAdNnAAH2AdTfAdSVAdRpAAFSAADyAAGyAAG0AduJAdtfAdiRAdZNAAFMAdbVAAByAdhnAdgXAdfhAACgAAC6AAFOAAF8AdspAdlNAAFMAdrVAdqXAdphAAA0AAC6AAFOAACWAADyAADGAABsAevjAeWBAeBnAd0ZAACUAd6RAd3XAAAoAd5hAADCAAFaAd8hAADCAeAJAd_XAAAoAAFaAAAOAeFRAeEVAAByAAGyAeVNAeKZAeJpAACQAADyAeUfAeTVAeOXAAAoAeShAeRpAADQAADyAAFaAACWAAC4AAF8AeuhAefZAeanAACUAeeNAedJAAEWAAAOAAF8AetfAeoRAenXAekVAAByAemnAACgAAGyAAAcAespAerXAAA0AAAcAADyAAC4AAC6AAEQAgCPAe3NAe0fAAAMAe2pAAAkAAEKAgBnAfYJAfXpAe8ZAAE4Ae-jAAAyAfWfAfHhAfCXAAA0AfGBAfFDAAA8AABUAABIAfVBAfQRAfLVAAByAfPDAfOTAABSAAACAABUAfUDAfTXAAA6AAA4AABUAACSAAGAAAEKAfuRAftjAfcZAACUAfsDAfnBAfgXAAG6AfmfAfjVAAByAflTAABSAAACAAHuAfrXAfqhAACgAACSAAAsAAAAAABsAgATAf_jAfyZAACUAf-DAf5BAf2XAAG6Af4hAABuAAGEAf9XAf8hAACgAACSAAAsAAAAAABsAAAaAAF8AABwA2jZAqIHAlDfAgIDAACCAiYFAg5lAgULAgNJAAHuAgPPAABwAgRjAAEgAgTpAAEKAAAyAgcXAgXBAAAeAgZjAAEgAgbhAADiAABuAgejAAEgAgwJAghPAAA2AgjNAAEWAgpRAgmpAAEKAgonAAHAAAB0AgrnAAHAAgvVAgupAAEKAAB0AABeAgypAAEKAg4PAg1NAAAMAg3nAAHAAACkAAAyAhdLAg8JAAHuAg-NAAASAhKBAhBXAAAeAhJhAhEnAAB4AhGpAAB-AhIPAABwAAB0AABoAhUjAhNpAACQAhPPAABwAhThAhSnAACUAAB0AAA8AhWPAABwAhcpAhbXAhahAAA0AABuAAEoAAAyAh1PAhgJAAA2AhiNAAAMAhqBAhlXAAAeAhpjAhohAAGCAABoAABsAh0jAhxRAhwXAhvhAAA4AABcAAE8AhznAACUAAF8AABsAh9BAh4XAAAeAh8pAh7hAAB-AABoAADyAiTJAiANAAEWAiKRAiJnAiEjAACUAiIXAiHhAACgAABuAAEoAAF8AiSnAiNjAACUAiRXAiQhAACgAABuAAEoAAF8AiXjAiWpAACQAADyAABsAjqJAibPAAA2Ai7XAieBAAAeAisjAihNAAEWAinLAiklAABsAimhAAA4AACSAipnAACUAirpAACQAAB0Ai6lAizLAiwNAAEWAiyhAAGEAABuAi1NAAEWAi5nAi4hAACgAABuAAG4AABUAjXjAi-NAAEWAjSlAjBLAABsAjLRAjEpAACQAjKBAjHhAAGCAjJnAACUAAB0AAAoAjNnAACUAjRVAjQpAACQAAB0AABeAjUpAACQAjWnAACUAAB0AjplAjgLAjbnAAEmAjdNAAEWAjfpAACaAAB0AjiNAAEWAjonAjnBAjmhAAB4AACGAAAoAAG4AABUAkcBAjtXAAAeAkDjAjwhAAGCAkClAkBLAj0NAAGUAj2PAADGAj8RAj5pAACQAj7nAACUAAB0Aj-nAACUAkApAACQAAB0AAAAAABoAkbLAkMPAkHNAAAMAkLlAkKhAAC6AACGAABUAkahAkPnAAB4AkZNAkYlAkVRAkUpAAB-AAAyAkXpAAB-AAAyAABUAACkAACGAAAAAkujAktLAkolAkhNAAGUAkjPAADGAklpAACQAknnAACUAAB0AkshAkrXAAA4AAAoAACSAAAAAlCLAlBlAk2PAkzNAAAMAk1nAAG0AACkAlAhAk7NAk6XAADkAAAoAk_pAk-XAAA0AAAoAAAyAABuAABUAAAAAl_pAlGDAAGoAlYPAlJJAAE4AlRFAlMlAAEKAlOLAABwAlQjAACQAABsAlTjAACQAlXLAlWlAADyAABUAAAAAl-LAl3FAlclAAEKAleNAAAgAloBAlhXAAEwAljJAAEuAlnnAlmhAAB-AABoAAFwAlqjAACQAlsJAAEuAl2nAl1XAl0TAlxRAABYAlzhAACgAABuAAAIAAA6AABEAl7lAl6JAACaAAAmAl9jAACQAABUAAA-AqHlApqPAmhVAmOLAmFFAABwAmHNAAAKAmJJAAFAAmLnAAGyAmNDAACAAAHgAmQJAAFAAmSDAACAAmgFAmbXAmWBAACiAmYhAADgAmanAAEEAAHIAmfhAmeBAACSAAE8AAA0AAAAAnhLAmkFAABwAnEXAmtJAmoBAAAQAmqhAAGEAmsnAAEmAAHiAm1NAmwhAADkAmyBAADAAm0nAAF8AAHiAm_nAm4DAAHyAm6hAACgAm8jAACUAm-BAAHCAABuAnDDAnCjAAEQAACkAAHgAnMJAnHjAABsAnLhAnKBAAC6AAAoAAA0AnUNAnPjAAGUAnThAnSBAAC6AAAoAAA0AncnAnXDAAHyAnbhAnaBAAC6AAAoAAA0AngDAnfjAAEQAACkAAHgAoNJAn0FAntXAnmhAAHaAnoDAAAOAnqBAAAQAnsjAAHEAABuAnvNAAEWAnzRAnyTAAE-AADWAAHGAn2NAAEWAoMRAoFXAn6BAAAQAn-hAn9TAADeAADWAoADAAAOAoEjAoDTAAGaAADWAABuAoLhAoKBAoJTAAGWAADWAAAoAAA0AAHGAo9jAokDAobXAoSBAAAcAoUFAABUAoaRAoXhAAA4AoZnAACUAAHiAAHGAodFAABUAojRAoiBAohhAABuAAA0AAAoAAHGAoyXAoxFAooBAABIAoqhAAA4AowRAotTAAGaAovnAACUAAHIAAHGAAAAAo8FAo7RAo2TAAGaAo6BAo5hAACSAAA0AAE8AAHGAAAAAppRApSXApJFApInApDBAADaApFDAAFKApHhAACgAABuAAHKApRDApMBAAAcApQhApPnAACgAAHKAAG2AAAAApohApjDApaFApXNAAHwApZnAAFKAACkApcNAAHwApinAphBApgTAAH0AADWAAAoAACkApnFApmBAACSAAE8AAAAAAA0AADqAqGLApxNApuJAAEWApwjAAGUAAAyAp7JAp4FAp1VAAEkAp3nAAEmAAB0Ap6nAAEmAAB0AqFnAqCVAp_FAAEEAqBDAACAAAAmAqEjAACUAAAyAAB0AAA-AAFyAy2fAsrPAqMJAAA2AqONAAAMArOLAqVlAqSjAADGAqUnAAG0AACkAq9FAqoXAqZBAAD6AqhhAqcjAAA4AqeDAACmAqgnAACgAACkAqjDAACmAqnjAqmpAACQAAB-AABuAqqDAACmAq0jAqtpAACQAqxRAqwnAACUAAGSAqznAACUAAGSAq8BAq7nAq6pAq5hAAEyAABoAACIAACkAAEoArNpArAjAACQArMDArHhArEBAAFQArGXAAA0AAAoArLBArKXAAAcAABoAACSAABUAAEKAr-jAr5FAr2lArTDAABUArlXArWBAABIArcRArZpAACQArbhAAA4AAB-ArehAAA4ArgnAACUArkVArjpAACQAAB-AABeArtRAropAACQArsBArrnAACUAAGSAAE8Ar1BArwnAACUAr0VArzpAACQAAGSAABeAAE8Ar4nAACUAAF8Ar7nAACUAr9pAACQAABCAsYDAsLFAsKlAsHBAsEXAAAcAsGhAACSAAC2AsJnAAFKAACkAABsAsXnAsShAsPBAAGMAsRXAACgAAAoAsWBAsVXAAAcAAC2AAG2AACkAsqFAspnAsiXAsfBAselAADaAABsAshhAACgAABuAsoBAsnlAsmhAACSAAC2AABsAAE8AACkAAAAAwjLAuSJAs1lAswNAAEWAsynAAEmAs0pAACaAAB0As3NAAEWAt5FAtEBAs7XAAAsAtDhAs-DAAAAAtApAAEsAtCjAAG2AACIAABoAtWRAtHDAAAAAtPjAtKpAACQAtOhAtNnAACUAAB0AAB-AtVhAtSVAAHkAtUTAAEiAAAEAABuAtopAthXAtahAAA0AtgVAtdjAACQAtfDAAAAAABuAAB8AtnVAtkjAACQAtmDAAAAAAEoAAFsAt4hAttXAtsnAACgAAB0At3VAtwDAAAAAt2jAt1TAt0nAACUAAB0AACEAACIAAEYAAB-AuRpAt8jAACQAuEhAt_XAAA0AuDBAuCDAAFQAABUAAAoAuQBAuPDAuKRAuJXAAAcAABoAuOVAuNXAAAcAABoAABGAABUAACSAAEKAvcjAvbDAuyFAuXlAABUAuZNAAHoAufBAucXAAAcAuehAABuAABoAuhpAACQAunRAumhAulnAACUAAB0AAB-AuxhAuqXAAA4AuwTAuvVAuunAACUAAB0AAEYAACEAAB-AvIBAu1hAABuAvFlAu4NAAGUAu-RAu7pAACQAu9nAACUAAB0AvApAACQAvETAvDnAACUAAB0AABYAvHpAACQAAEKAvYlAvLNAAGUAvRRAvOpAACQAvQnAACUAAB0AvXXAvUpAACQAvWhAAA4AAB-AAAoAvapAACQAAEKAAAOAwiDAvzFAvgNAAHoAvqBAvjXAAAcAvppAvmlAAEcAvohAAFQAABoAAAyAvyhAvxpAvuXAAA0AvwlAAEcAAHsAAAyAABmAwhlAwMhAwFNAv4XAADkAwEBAwBRAv8TAAAaAv-nAAF8AwApAAFQAAAyAwDpAAFQAAAyAAAoAwLpAwIBAAFQAwKXAAA0AAAoAAAyAwgBAwXNAwURAwRVAAAYAwTXAAAcAAGuAwWXAAAcAAGuAwfpAwcRAwbXAAAcAAGuAweXAAAcAAGuAAAyAABmAAHEAAAOAy1FAyMlAxNDAxCBAwpXAAAcAwrjAABUAw1RAwupAAEcAw0JAwxNAAEWAwznAAFKAAB0AAAyAw_JAw4NAAEWAw6nAAFKAw-VAw9pAAEcAAB0AABeAxBpAAEcAAAyAxEjAABUAxGpAAEcAxMJAxJNAAEWAxLnAAFKAAB0AAAyAxrjAxWXAxRBAABIAxThAAA4AxVpAACQAAB-AxqJAxZNAAEWAxhRAxcpAACQAxgBAxfnAACUAAB0AACqAxpBAxoVAxlnAACUAxnpAACQAAB0AACWAACqAAAOAyLJAyCBAxzXAxwnAADaAxypAADUAACIAx1NAAEWAx9VAx8pAx5RAAEYAx7hAACSAAEqAACIAyBRAyAhAACSAAEqAACWAyENAAEWAyKXAyJhAyIpAAA0AACIAABuAACqAAAOAyQjAyPpAACQAADyAy0JAyTNAAEWAyzDAykRAydBAyYXAAAcAycnAybhAAGMAABoAAF8AyjhAyinAyhXAACgAACqAAF8AAC6AyyVAyxpAysBAyphAAFQAyrXAAAcAABoAywXAyvhAAA0AAC6AACqAADyAACWAAEQAABsAABwA2iFA1LlAzyDAzJLAy8JAAAAAy-jAABUAzANAAHoAzGBAzDpAAEcAzFnAAFKAACkAzInAAFKAACkAzfBAzMXAAAcAzOjAABUAzePAzRpAAEcAzbJAzUVAAFAAzaRAzXTAAFGAzZNAAEWAADWAAHGAzdhAACSAAA0AAA-AzxPAzipAAEcAzsVAzlNAAAKAznnAAFKAzrXAzqhAABgAAB4AAFgAzwhAzvXAABgAAFgAAB-AAA-A0ejAz9LAz2JAABsAz4NAAGUAz6pAACQAz8nAACUAAGSA0dPA0ApAACQA0GXA0DhAAA4A0FBAABIAAB-A0cBA0RNA0KVAAAKA0MJAAEWA0QRA0PhAACSAAA0AAE6A0VRA0UTAAGaAADWA0bTA0aVA0ZhAACSAAA0AAHGAAAaAAFgAAA-A0oJA0jLA0ipAACaAACIA0nPA0mpAAE4AACIAAA-A1KPA1JnA1IpA0tNAAAkA07BA0wLAADyA0yXAADUA06TA01RAACEA05VA04hAACSAAC2AAE6AAAGA09LAADyA1HTA1GXA1BRAACEA1FVA1EhAACgAABuAAE6AAE8AAAGAACIAACMAAAOA2VLA1uBA1tpA1WJA1RXAAAsA1TNAAEWA1VhAAEsAABoA1iDA1ZNAAHoA1bjAACQA1hnA1eXAAAcA1ghAAFQAABoAACkA1sPA1lNAAAkA1rnA1oXAAE0A1qhAAEyAABoAAFwAAAOAAFyA2UhA2DNA1yDAAHoA16jA11JAAEWA15PA14pAAAkAAFyAAAOA2APA19VAAAKA1_pAAAkAACIA2CJAAEWAAAOA2HjA2GpAACQAAFyA2PDA2KJAAAAA2OnA2NXAACgAAFgAACkA2TnA2SXAACgAAEoAACMAAFeA2hPA2gpA2ZNAAAkA2fnA2cjAACQA2eJAAE4AABsAAFwAAFyAAA-AAGiBEvfA9oXA45HA2oBAAAeA32FA3LlA24NA2tLAAASA2vhAADiA2xPAAAMA23JA20DAAEOA22jAAEIAABuAADwA26hAADiA28nAAHAA3CLA2_PAABwA3BpAAEKAAB0A3KjA3FpAAEKA3JPA3IJAAHEAADwAAB0AAHMA3ZNA3OLAAASA3QPAAAMA3YJA3TDAAEOA3XhA3WpAAA0AADyAADsAADwA3tLA3sjA3jDA3ePAABwA3gnAACMA3ipAACIAAB0A3lPAABwA3rhA3opAAA0A3qnAACgAAB0AADsAABaA31jA30nA3xDAACMA3zhAACgAADsAAF8AABaA44DA4XjA4IJA37NAAEOA39PAAAOA3_hAAGQA4BnAACMA4FLA4EpAACIAAB0A4HpAACIAAB0A4KhAAGQA4WLA4VlA4OPAAEQA4QNAAGqA4SnAACMA4UpAACIAAB0AACSAADwA4jNA4aPAAAMA4cJAAEOA4iLA4hhA4glAADkAABaAACYAADwA4xLA4wlA4pPA4ohAAD2AACYA4vhA4spAAA0A4unAACgAAB0AACYAABaA43JA42hA41nAACgAAHMAACYAADwAABQA6rPA48NAAAMA5-LA5XlA5KFA5BBAAD6A5DhAAD2A5HjA5GpAADyAAB-A5JpAADyAAB-A5MpAADyA5OnAAG0A5WJA5RhAAD2A5VBA5UDAAA6AABQAAB-AAGwA5xFA5aBAAD6A5ihA5hjA5eJAAD0A5gnAACgAAFqAABaA5wDA5lJAAAAA5rVA5qjA5pnAAFkAAFqAABaA5vRA5uTAAFmAAFoAAB8AADsA59DA58pA57jA52JAAAyA54BAAECA56hAAA0AACSAABaAAEKAABQA6cnA6bJA6CjAABEA6KBA6FDAAA6A6JFA6IlAADaAABaAABQA6MhAACgA6alA6ZFA6YDA6RVAAHOA6XRA6WTA6VpAACEAAB-AAHYAAHWAABuAACYAABaAADwA6qJA6pjA6gpAAAyA6olA6nFA6kBAAD4A6mhAAD0AAB-AABCAAF8AAHMAADwA81FA76lA7JBA6-LA6xnAADaA65DA60JAAAAA62NAAAuA64pAADUAAB0A67pAADUA69NAAAuAAB0A7IDA7BnAADaA7DpAADUA7HNA7GJAAEUAADwAAB0AADuA7rhA7YLA7NNAADkA7PpAAA0A7VDA7SJAAAAA7UjAABUAAAyA7XnAACgAAB0A7qDA7pJA7cNAAESA7iRA7fpAAA0A7hnAACgAAB0A7knAACgA7oVA7njAABUAAHMAABeAADwAADuA7zjA7uDAABUA7yLA7xJAABsAAAOAADuA75DA74LA73JAAAAAABmAAEaAABuA8gLA8TDA8GBA8FjA8ANAAAuA8CJAAAAA8EnAAG6AAFqAABaA8QhA8LNA8KjAAG8AABaA8NpAAA0A8PnAACgAAB0A8SJAAAAAAG-A8fpA8WhAAA0A8eBA8ZNAAAuA8dJA8cjAAD-AABaAAAOAADsAAF4A80DA8zjA8qBA8lnAAG6A8pNA8opAAECAADyAAF8A8yhA8tnAACgA8xNA8wpAAA0AADyAAF8AAC6AABaAADuA9nLA9clA9bJA9CNA87hAADkA89jAABsA9BBA9ADAAEUAABQAACYA9aDA9JBA9GpAAGmA9InAAGeAAB0A9XhA9QRA9NpAAA0A9PnAACgAAB0A9WTA9TnAACgA9VpAAA0AAB0AAGsA9ZjAABsAACYAABQAAFEA9mDA9lpA9ghAAA0A9kBA9jjAAECAABaAACSAAEKAABQAABwBAIHA_FFA-UlA91LA9uNAAASA9wPAABwA9ypAAEKA90nAAHAAAB0A-TJA-CNA95PAAAMA97DAAEOA-BBA9-hAACSA-AjAAEIAAA4AAAcA-EnAAHAA-MRA-HpAAEKA-LjA-KPAAHEAAB0AAHMA-SjA-PPAAHEA-RpAAEKAAB0AAHMAADwA-sLA-XNAAASA-rjA-gDA-bPAABwA-dnAACMA-fpAACIAAB0A-iPAABwA-qBA-phA-mnAAB4A-opAAB-AAB0AABoAAAcAABaA_EJA-5NA-wPAAAMA-yDAAEOA-4BA-3hA-2pAAB-AADyAABoAAAcA_DjA_CnA-9DAACMA_BBA_AhAAB4AABoAAAcAAF8AABaAADwBAHDA_ijA_RJA_KNAAEOA_MPAAAOA_OnAACMA_QpAACIAAB0A_hLA_clA_VPAAEQA_XnAACMA_ZNAAGqA_bpAACIAAB0A_gBA_fhAABuAABoAAAoAADwA_yJA_lNAAEOA_xBA_whA_pPAAAOA_rnAAB4A_vLA_ulAABcAABaAAHMAAA4AAAoBAGLBAFlA_8PA_3NAAAMA_7BA_6hAAC6AAA4AAAoBAEBBADhBAAnAAB4BACpAAB-AAAyAAA4AAAoAABaAADwAABQBCyPBALNAAAMBB3lBA8LBAtjBAQJAABsBAgFBAZBBAUnAAG0BAWDAABUBAYpAADyAAGSBAdVBAcDAABUAAAcBAfDAABUAAAcBAmVBAjpAADyBAlnAAGyAAGwBAsBBArRBAqTAAFmAABqAABGAAAoBA5BBAwnAAG0BA2DBA1JBA0hAABcAAA4AACkBA4pAADyAACIBA7pAADyAAHUBBmFBBLjBBIBBBHJBBCDAABUBBEpAAAyBBGnAABEAAHQAADwBBKDAABUAAAcBBRBBBQJBBPhAACSAAA4AADwBBlpBBcVBBbJBBaDBBXRAAEYBBZnAAHOAAHMAAAcAADwBBkhBBjJBBiRBBhTAACEAAHSAAFsAADwAAA4AAHUBB2JBB1BBBujBBrnAABEBBtpAAAyAABCBB0DBBznBByhAABOAAA4AAHMAABQAAAoAADwBCxjBCEJBB7pAAAyBCDDBCCFBB_LAAAABCBnAABEAAF8AAEKAAF4BCwLBCdFBCUDBCThBCKBAABuBCOVBCNnAAFkAAFqBCSRBCRTAAFmAAFuAAFsAABoBCcpBCbBBCanBCZhAAEyAABoAAFqAAAcAAF4BCvDBCuBBCnRBCiVAACWBCmnBClTAAFmAABqAAEEBCtpBCsVBCrhAABuAABoAABGAAEKAAAoAABQAADwAABaBESLBDhlBDYBBDFFBC8jBC5DAABUBC7JAABsAAAOBDADBC_hAACSAAA4BDEpBDDhAACSAAA4AACIBDXJBDIjAABsBDWDBDTRBDQNBDNVAAAYBDPhAABcAAA4BDShAABcAAA4BDVhAABcAAA4AABQAAFEBDgJBDbjAABsBDfDBDeFAAAAAAAoAAAcAAAQBD7FBDwDBDvjBDmJAAAABDuBBDrNBDqhAABuAABoBDthAABuAABoAAAQAABaBD6BBD5pBD4jBD3JBD2hAAG2AABoAAAOAABaAAF4AAAcBERBBEQDBEPJBEOjBEJRBEGNBEDVAAAYBEFhAABuAABoBEIhAABuAABoBENpBEMhAABuAABoAAEKAABaAAFEAABQAAAoBEuBBEtDBEelBEdFBEYjAABUBEcJBEbhAACSAAA4AADwAABwBEsJBErFBEqjBElNBEkhAABuAABoBEpnBEohAABuAABoAAF8AABaAABwAADwAADuAACqBJzHBIULBHjlBGGFBE1PAABwBFfNBE4pAAAgBFKVBE7nAABABFJJBE-DAAAABFEXBFBBAAAuBFDhAADgAAGMBFIhBFHBAACSAAAcAAA0AAA2BFeJBFVXBFOBAAAuBFQhAADkBFSDAAAABFUjAABsAABuBFXjAABsBFdhBFaDAAAABFcBAACSAAAcAAA0AAA2BGFJBFipAAEKBFuVBFpBBFmhAACSBFoXAACiAAA0BFrDAAAABFtnAAEEAAB0BFwDAAAABF6hBFzBAACSBF5TBF4XBF3RAADeAAHGAAAcAAAEBGEXBGDTBGABBF_nAADaAAB0BGCjAABsAABuAAAEAAA0AAA2BGwPBGbNBGKVAAAKBGMpAAAkBGWXBGPBAADABGRhAADkBGVDBGUjAAEQAACYAABQBGahBGZBAAC6AAAoAAA0BGvDBGeJAAAOBGgjAAEQBGunBGnBBGkhAAC6BGmXAAHCAAA4BGtXBGqVAAGyBGshAACgAACYAAAoAACkAABQBHiJBHhDBHIBBG9XBG2pAAEwBG4NAAEUBG6VAACiBG8nAAGeAAB0BG_hAABcBHFNBHCVAAEMBHEjAABsAAA4BHHjAABsAAA4BHSNBHLVAAEMBHNjAABsBHRhBHQXAADkAAAoAACYBHUjAABsBHghBHfXBHeTBHZRAADeBHbnAACgBHdpAAGkAAB0AAAIAAAoAACYAABQAAA2BIFFBHoNBHnpAAAgAAFyBIAJBH_pBHwBBHtXAAEwBHvhAAB-AABoBHyDAAAABH-hBH1PAABwBH9TBH4RAABYBH8XBH7nAACgAAFwAAAcAAAIAADsAAFyBIEnBIDPAABwAAA2AAFiBITDBIMBBILpBIKjAACIAABaAAFyBISjBIRnBIQpAACIAAFyAAFwAABaAABQBJyJBJxPBI0NBIZpAAAkBIbVAAAKBIzlBIqXBInFBIghAADmBIiBAADABIkDAAAOBImjAAHEAABuBIpDAAAOAABQBIsDAAAOBIyFBIxhBIwBAACSAAAcAAA0AABQAAFyBJilBJfFBI4pAAEKBJIVBJBXBI8BAACiBI-jAAHEBJAnAAEEAAHMBJDjAAHEBJHhBJGnAAEEAAHMAAA0BJKjAAHEBJeRBJVhBJOBAACSBJQDAAAOBJUXBJTTAADeAADWAAAcBJdXBJaBBJZTAADYAADWBJcDAAAOAABuAAA0AAHGBJhDAAAOAABQBJwjBJlDAAAOBJpBBJopAAAyAAFyBJvhBJunBJtXAACgAAAcAAFwAADsAABaAAA-AADwBMdFBLmlBKvLBKUBBKTDBJ6JAAAABKGNBJ9XAAAuBKFPBKAVAAAKBKCpAAAkBKEhAACSAAA0AAA2BKSPBKRnBKKXAADaBKMhAACSBKOVAAGyBKQpAADyAAA0AAFiAAA2AAC4BKuDBKXJAAAABKtPBKiNBKbVAAAKBKfhBKeXAADkAAFgBKhpAAAkAAB-BKsnBKlVAAGyBKrXBKohAACgBKqjAABUAAGCAAFgAAFiAAA2AAC4BLlPBLMBBK9NBK8DBK7JBK2XAAEUBK4pAAAkBK6hAACSAAA0AADwAAC4BLLJBLKDBLFXBLCjAABUBLEnAADaAAHMBLHhAACSBLJjAABUAAA4AAC4AADwBLkDBLZNBLQVAAAKBLWhBLVJBLUXAAESAAFgAADwBLYjAABUAAGCBLbjAABUBLjhBLiJBLhXBLgnAACgAAHMAAFgAADwAAGCAAC4AAA-BMQLBMPDBL-BBLrJAAAABLxNBLwPBLvpAAAkAAFyAAA2BL9nBL8PBL3XBL2jAAG6AABaBL7hBL6jAABuAABaAABoAAA2AAFiBMOhBMBJAAAABMJNBMIPBMFVAAAKBMHpAAAkAAFyAAA2BMNnBMMXAACgAAFgAAFiAAFeAAC4BMcPBMbnBMapBMVNAAAkBMZJBMYjAAAyAABaAADwAAFyAAFwAAA-AAGiB46bBibZBUQfBPNHBMkFAAGiBNclBMzLBMoPAAA-BMqnAAFwBMspAAFyBMyNBMvJAADwBMxjAABaAAAyAAAkBM1DAAC4BNHBBM4hAAFeBNGJBM_NBM8nAAFiBM-XAAFgAACgBNBPAAA2BNFVBNEpAAFyAAAkAAAKAAAABNbJBNWNBNLnAAFiBNNPAAA2BNTXBNQhAABoBNSjAABaAABuBNVjAABaAAG6BNYPAAA2BNapAAFyAAAkAAAABOULBNfPAAA-BN5BBNiDAAC4BNuNBNtjBNmhAAGCBNoJAADwBNqXAAFgBNsnAAHMAACgAABUBN4VBNzhBNyjAAGCAABUBN1JAADwBN3XAAFgAAESAAAKBOJNBN8JAADwBN-DAAC4BOEXBODhBOCjAAA4AABUAACSBOIjBOHnAAHMAADaAABUBOLDAAC4BONJAADwBOTXBOSpBORhAAA0AACSAAAkAAEUBOwBBOXDAAC4BOvJBOaPAAA2BOmNBOdnAAFiBOlVBOgXAAFgBOkhBOjjAAGCAABUAACgAAGyBOuVBOrhBOqpAAB-AAAkBOtXAAFgAADkAAAKAAAABOyDAAC4BPMJBPBNBO2PAAA2BO4nAAFiBPAXBO_hBO-VBO9pAAA0AADyAAGyAACSAADaBPLXBPEPAAA2BPKVBPJpBPIhAAA0AACSAAAkAAAKAAAuAAAABQtLBPQJAADwBPSPAAA-BQQNBPjlBPWjAABaBPiDBPfBBPahAADsBPcnAAFwBPeXAAAcAACgBPhpAAFyAAAyAAAOBPnFBPmDAABQAAAOBQPpBQAVBP_jBPsRAAHGBP2hBPvXAAA0BPzBBPyDAABuAAAOBP1TAADWAADYBP-BBP9DBP6XAAAcBP8TAADWAADeAAAOAACSAAHEBQIXBQHjBQEhAAA0BQGnAAHMAAEEAAHEBQOBBQNjBQMnAAHMAAEEAAHEAACiAAEKBQspBQrVBQUlAAFyBQeXBQdDBQYFAABQBQahAAA0BQcBAAAcAACSAAAOBQiFBQhDAABQAAAOBQqhBQpBBQoDBQnjAABuAAHEAAAOAADAAADmAAAKAAAkBRflBQ-FBQxDAABQBQ5BBQ0jAABaBQ2nAAFwBQ4pAAFyAACIBQ7pAAFyBQ9jAABaAACIBRcNBRFJBRCnAAFiBREPAAA2AABwBRHpAAFyBRXBBRWDBRLhAADsBRVPBROTAAAIBRURBRRXAAAcBRTnAAFwAACgAABYAABwAAAABRbXBRahAABoAAB-AAEwBRepAAFyAAAgBS9FBSUPBRjJAAA2BRlDAABQBR_BBR2NBR1jBRqhAACYBRsXAAAoBRuTAAAIBR0RBRznBRypAAB0AAGkAACgAADeAABsBR-VBR9jBR6hAACYBR8XAAAoAADkAABsAAEMBSLXBSKhBSFNBSEjAAA4AABsBSJVBSIjAAA4AABsAAEMAABcBSTpBSSNBSRVBSQnAAB0AAGeAACiAAEUAAEwBSqNBSXDAABQBSpJBSojBSbnAACkBSjBBSeXAAAoBSiVBShhAACYAACgAAGyBSnhBSmXAAA4AAHCAAC6AAEQAAAOBS8VBS7pBSyXBSvhAAA0BSxBAAAoAAC6BS6BBS5hBS2DAABQBS4jAACYAAEQAADkAADAAAAkAAAKBUPPBTmNBTBJAAA2BTlpBTaVBTZDBTQhBTHXAAA0BTJTAAAEBTNBBTMjAABuAABsBTPnAAB0AADaBTYBBTTTAAAEBTVXAAAcBTXRAAHGAADeAACSAAAABTgBBTfDBTenAAB0AAEEAAAABTkhBTjXAAA0AACiAACSAAEKBUOpBT9VBTqJAAA2BT0XBTzjBTuhAAA0BTyDBTxBAAAcAACSAAAAAABsBT8BBT7hBT6DBT5jAABuAABsAAAAAADkAAAuBUNnBUAJAAA2BUMDBUHXBUEhAAA0BUGBAAAcAACSBULBBUKhAAGMAADgAAAuAAAAAABAAAAgAABwBbYXBY5HBWQPBUxLBUWBAACqBUYDAADuBUolBUbJAADwBUdFAABwBUfjAABaBUlNBUinAAF8BUkhAABoAABuBUnhAABoAABuBUqFAABwBUwjBUtJAADwBUvhAAA4AACSAABUBVjlBVKFBU1BAAAoBU3DAABQBU5JAAFEBU7jAABaBVBRBU-pAAEKBVAhAABoAABuBVFNBVEhAABoAABuBVJVBVIhAABoAABuAAAYBVWDBVNBAAAcBVPpAAF4BVRjAABaBVTJAAAOBVVhAABoAAG2BVYjAABaBViJBVbBAAAQBVfNBVehAABoAABuBVhhAABoAABuAAAABVtBBVmJAAAQBVsjBVpDAAAcBVrFAAAoAAAAAABsBWBFBVwJAAFEBWAjBVzDAABQBV3RBV2hAAA4AABcBV7NBV6hAAA4AABcBV_VBV-hAAA4AABcAAAYAABsBWLjBWIDBWFpAACIBWHhAAA4AACSBWKhAAA4AACSBWPDBWOJAAAOAABsAABUBY4NBXNlBWUjAABaBXCJBWXLAADwBWrFBWaDAABQBWcBAAAoBWkRBWfpAAEKBWhVAABGBWjhAABoAABuBWqVBWnnAAEEBWpTAABqAAFmAACWBW1DBWupAAF4BWwBAAAcBWynAAFqBW0hAABoAAEyBW3hAABoBXBBBW-VBW7RAAFsBW9TAAFuAAFmBXAnAAFqAAFkAABuBXMpBXFDAAF4BXHFAAEKBXLLBXKnAAF8AABEAAAAAAAyBYJLBXgFBXRJAADwBXTBAAAoBXbjBXWDAABQBXYnAAHMBXahAAA4AABOBXfnBXepAABCAAAyAABEBX8jBX3BBXkpAAHUBXuVBXnhAAA4BXpJAADwBXrRAAFsBXtTAAHSAACEBXwJAADwBXyDAAAcBX2RBX1nAAHMAAHOAAEYBX5JAADwBX7hAAA4AACSBYABBX_DAAAcAABUBYCJAADwBYIDBYHpBYGnAAHQAABEAAAyAABUBYZjBYOBBYNpAAHUAADyBYYnBYTDBYSpAACIAADyBYVJAACkBYXhAAA4AABcAAG0BY3JBYoFBYjVBYeBAAAoBYgRAABGBYiTAABqAAFmBYnpBYmnAAGwAAGyAADyBYwBBYtVBYsDAAAcAABUBYvDAAAcAABUBY2nBY1DBY0pAAGSAADyAABUAAG0AABsAAAMBZ9FBY8DAABQBZijBZTJBZALAADwBZClAABaBZMPBZFBAAAoBZHhAAA4BZLnBZKpAAAyAAB-AAB4BZSNBZPBAAAoBZRhAAA4AAC6AAAMBZhNBZWBAAAoBZYhAAA4BZgPBZfnBZcLAAHMBZelAABaAABcAAB4AAAOAAEOBZ0JBZlLAADwBZrlBZoBAAAoBZqhAABoAABuBZzPBZynBZxNBZwpAAB0AACIAAGqAACMAAEQBZ8NBZ7PBZ6nBZ5pAAB0AACIAACMAAAOAAEOBavlBaYLBaBJAADwBaNNBaEjAABaBaGnAAF8BaMDBaJBAAAcBaLhAABoAAB4AACMBaXPBaWDBaRBAAAcBaThAABoBaVpAADyAAB-AAEOAAAMBauNBabjAABaBanDBamPBafBAAAcBahhAABoBalnBakpAAB0AAB-AAB4AABwBatPBasnBarpAAB0AACIAACMAABwAAASBbPLBayJAADwBbENBbDnBa8RBa3jAAHMBa7PBa6pAAB0AAEKAAHEBbCpBa_jAAHMBbBPAAB0AAHEAAEKAAHABbOPBbNDBbIBAAAcBbMhBbLjAAA4AAEIAACSAAEOAAAMBbXNBbWPBbVpBbUnAAB0AAHAAAEKAABwAAASBgIHBeXPBcOFBbdLAABwBbplBbgDAABQBbipAAEKBbohBblBAACSBbnjAABaAAECAAA0BbrJAAFEBcFNBbuDAABQBcABBbzhBbyjAACYAABsBb7RBb2TAAGsBb6nBb5pAAB0AAA0AACgBb_pBb-nAAB0AACgAAA0BcEpBcDnAAB0AAGeAAGmBcNhBcMjBcJBAACYBcLDAABQAAEUAABsAADkBdKlBclLBcSDAADuBcUjAABaBceBBcXhAAC6BcdnBcaNAAF8BccpAADyAAA0AACgBcknBchNAAF8BcjpAADyAAECAAG6BczDBcopAAF4BcyhBcrBAADsBcxNBcuJAAAOBcwjAABaAAD-AAAuAAA0BdBBBc4hBc3JAAG-AAAABc-NBc9pBc8nAAB0AACgAAA0BdAjAABaAAG8BdDjAABaBdJNBdIJBdHnAAFqAAG6AAAAAAAuBd8BBdbhBdUjBdPDAABuBdRLAAEaBdTJAABmAAAABdaDBdXLAADuBdZJAAAOAABsAABUBdvLBdeDAADuBdgJAADwBduNBdpRBdonBdlVAABeBdnjAAHMAABUAACgBdtpBdsnAAB0AACgAAA0AAESBd7NBd6pBd1DBd0nAAB0AACgBd5JBd4jAAAyAABUAAAAAAA0AADkBeILBd_DAADuBeHnBeGpBeDNAAB0BeFJAADwAAEUAADUAADaBeWnBePDBeOpBeNNAAB0AAAuAADUBeVJBeUNBeTpAAB0AADUAAAuAAAAAADaBgHNBfGLBepnBecJAADwBeejAAHMBeopBehlAAF8BejFAABCBenBBemhAAB-AAD0AAD4AAAyBerJAADwBfFjBe-BBe9hBewlAABaBeyFAACYBe0DAABuBe8VBe3RAAHWBe5TAAHYBe7pAAB-AACEAAHOAACgBfEDBfBFAABQBfDlAABaAADaAAA6AABEBfulBfVFBfKDAABQBfMpAAEKBfOjAABaBfUJBfTBBfShAACSAAA0AAECAAAyBftBBfmhBfZDAADsBflJBfgVBfdRAAB8BffTAAFoAAFmBfijAABaBfknAAFqAAFkAAAABfojAABaBfsJBfrnAAFqAACgAAD0AAD6Bf8FBf7pBf6nBfzJAAGwBf5hBf2BAAB-Bf4DAABQAAA6AAD2AAG0AADyBgGBBgFhBgCjBgBpAAB-AADyBgEpAAB-AADyAAD2AAD6AAAMBiaBBhNFBgMDAABQBgujBgjNBgWLBgRJAADwBgThAACYBgVnAAHMAACgBgYlAABaBggPBgbhAACYBgfpBgenAAB0AACgAAA0BgihAACYAAD2BgtPBgsJBgnLAADwBgphAACYBgrlAABaAADkAAEOAAAMBg-JBg9hBgyLAADwBg0lAACSBg8PBg7NBg6nBg5pAAB0AACIAACMAAGqAAEQAAGQBhMNBhLPBhKhBhJnBhGLBhFpAAB0AACIBhIpAAB0AACIAACMAAGQAAAOAAEOBh5lBhsNBhZLBhSjAABaBhUnAAF8BhYDBhXhAADsAACgAACMBhbjAABaBhlDBhkPBhfhAADsBhjpBhinAAB0AACgAAA0AABwBhrPBhqnBhppAAB0AACIAACMAABwBh4LBh3PBhwJAADwBh2DBhzhAADsBh1pAADyAAA0AAEOAAAMAAASBiNNBiMhBiLnBiGLBh_jAAHMBiFpBiCPAAB0BiEJAADwAAHEAAEKBiKPBiJpAAB0AAEKAABwAAHAAADiBiZLBiYhBiXPBiSJAADwBiWDBiVjAABuAAEIAAEOAAAMAADiAAASAAAeBu3HBmKfBifFAAGiBj3lBiuLBijPAAA-BilpAAFyBitNBionAAFwBisjBirJAABsAAE4AACQAAAkBjWBBixhAAFeBjDNBjAjBi5DBi2nAACMBi4XAAEoAACgBi_JBi8nAACkBi-XAAFgAACgAAAABjCpAAFyAACQBjVDBjOjBjJPBjIJAAAOAAEWBjNVBjMpAACIAAAkAAAKBjUJBjRPAAAOBjTpAAFyAAAkAAEWAAHoBjYpAAFyBjwJBjlDBjcPAAAOBjkNBjfnAAFwBjjXBjihAABoAAEyAAE0AAAkBjvNBjujBjpnAACkBjtXBjshAABoAAFQAAAcAACQAAHoBj2XBj1NBj0hAABoAAEsAAEWAAAsBlRDBkmjBkdJBj8PAAAOBj-nAACMBkApAACIBkcNBkPBBkOLBkFTAAAGBkHXAAE8BkNRBkKVAAE6BkMhAABuAACgAACEAADyBkbLBkaXBkTTAAAGBkZRBkWVAAE6BkYhAAC2AACSAACEAADUAADyAAAkBkjLBkgPAAA-BkipAACIAAE4BklpAACIAACaBlILBkpPAAA-BlHpBlCXBktBAAFgBk5NBk2RBkxTAAAaBkzVAAHGBk1hAAA0AACSBk4TAADWAAGaBlBVBlAJBk9RAAE6Bk_hAAA0AACSAAEWAAAKBlGhBlFBAAB-AABIAAA4AACQBlQJBlPNBlOpBlNnAAGSAACUAACQAAGUAABsBl7LBlmBBlVPAAA-BllpBlcVBlZhAAB-BlbXAAFgAABgBlkNBljnBlgXAAFgBlihAAB4AABgAAFKAAAKAAEcBl6XBl5jBlqPAAA-Bl4pBlvJBluhAAA0AACSBl3VBlyRAAHGBl2TBl1NAADWAAEWAAFGAAFAAAEcAABUAAAcBmJJBmIjBmHNBmCBBmBnAACkAAFKBmGpBmFnAACkAAFKAAEcAAHoAABUAAAABsWPBofLBmOFAABwBm4lBm1jBmSJAABsBm0NBmVDAAEQBmlRBmYVAACWBmapAADyBmgBBmdXAACqBmfhAAC6AAA0BmkhBmjXAABoAAAcAAFQBmtBBmohAAC6BmqnAAF8BmsXAACqAACgBmzXBmwnAAF8BmyhAABoAAGMAAAcAAEWBm3pAADyAACQBn4DBnbjBm8JAAAOBnGBBnFNBnAXAACqBnChAABuBnEpAACIAAA0AAEWBnWXBnVNBnOVBnLRAACWBnNhAAEqAACSBnQpAACIBnURBnThAAEqAACSAAEYAAEWBnanBnZpAACIAADUAADaBnxXBneJAAAOBnwNBnpRBniBAACqBnkVAACWBnonBnnpAAB0AACQAACUBnvpBnsBAACqBnunAAB0AACUAACQAAEWBn3BBn2hBn1pAAB-AACQAAA4AABIBoEBBoDjBoCpBn9JAAAyBoBNBoAnAAB0AAFKAAEWAAEcAABUBoeXBodjBoURBoLJBoKpAAAyAAEcBoTNBoSnBoPVAABeBoRpAAB0AAEcAAFKAAEWBocpBoXJAAAyBobNBoanAAB0AAFKAAEWAAEcAABUAAAcBqxJBpojBojDAAAOBpTFBomlAAHEBo8hBopBAABmBozNBospAAAyBowRBovXAAGuAAAcBoyXAAGuAAAcBo3RBo2XAAGuAAAcBo7VBo6XAAGuAAAcAAAYBpENBo_pAAAyBpDBBpCXAAAoAAA0AAFQBpSXBpHBAAAoBpLRBpKpAAAyAAFQBpRTBpQnBpPpAAAyAAFQAAF8AAAaAADkBpnNBpeBBpXhAABmBpZpAAAyBpdXBpclAAHsAAEcAAA0BpmXBphpAAAyBpllBpkhAABoAAFQAAEcAAAcAAHoBpqDAAAOBqUFBp_BBpwlBpvpAAEKAACQBp-NBp5RBp0XAAAoBp4pBp3hAAB-AAA4AACQBp9pBp8nAAB0AACUAACQAAGUBqThBqElBqDpAAEKAACQBqSNBqNRBqMpBqJTAABYBqLnAAB0AACUAACQBqRpBqQnAAB0AACUAACQAAGUAABuBqwlBqvNBqqBBqppBqkRBqbhAAB-BqjXBqeTAACEBqgVAAEYBqinAAB0AACUAAA4BqmhAAB-BqonAAB0AACUAACQBquXBqthAABoAABuAAAcAAHoAABUBsPlBsONBrNFBq2pAAEKBrMjBrFhBq6BAACSBq8DAABUBrCRBq_VAABGBrBXAABoAAAcBrEXAABoAAAcBrLXBrIBAAAoBrKDAABUAAFQAAA0AACQBsDBBryRBrhpBrShAAB-BreXBrVVAAEYBrdDBrYjAACIBraTAACEBrcnAAB0AACUAAAABrgnAAB0AACgBrpXBrkVAAFsBrojBrnDAAEoAAAAAACQBrxhBrsVAAB8BrwjBrvDAABuAAAAAACQAAA0BsCDBr7jBr2hAABuBr6VBr5TAAAEAAEiAAHkBsBpBr-hAAB-BsAnAAB0AACUAACQAAAABsNXBsGhAABoBsMDBsLpBsKjAACIAAG2AAEsAAAAAAAsAAEWBsVNBsUnBsTpAAB0AACaAAEmAAEWBu2JBu1NBt2LBtHjBsuDBsdFAAAABsfnAACkBsnXBsiBAAE8BsklAABsBsmhAAC2AACSBsrBBsqhAABuAACgBstlAABsAADaBs8FBsxnAACkBs3hBs0BAAG2Bs2XAAC2AAAcBs7BBs6XAAAoAACgAAGMBs-lAABsBtCBBtBnAACkAAFKBtGXBtFhAAC2AACSAAAcBtNFBtMnBtLpAABCAACQAACUBtRlBtQnAAF8AACUBt1DBtkXBtdRBtWBAAE8BtcnBtZVAABeBtbpAAGSAACQAACUBtjpBtgBAAE8BtinAAGSAACUAACQBt0BBtvRBtuhBttnBtqVAABeBtspAAB-AACQAACUAAA4BtzpBtyhAAB-AAA4AACQAABIAABUBuwlBuJFBt6pAAEKBuIjBt9DAABUBuDhBuABAACSBuCXAABoAAAcBuHBBuGXAAAoAAA0AAFQAACQBufXBueDBuVjBuOBAAEoBuQnAACkBuSpAACIBuUhAABoAAEyBudpBuaRBuZnAAGSAACUBucnAAGSAACUAACQAACmBuvBBuohBunDBukjAABuBumpAAB-AACQAACmBuujButDBusnAACkAACgAACmAAA4AAD6Bu0jBuznAACkAAG0AADGAAAMAAA2Bz9fBzCpBu7lAAFyBvZPBu-LAAA-BvUNBvLJBvCnAAB0BvGVBvFjAAAyAACUBvKFBvJDAAAmAACAAAEEBvPFBvOnAAB0AAEmBvTVBvSnAAB0AAEmAAEkBvYJBvXjAAAyAAGUAAEWByjVBxkLBw5JBwKjBvfRAADqBv3XBvihAAA0BvoDBvlFAAAABvnBAAE8AACSBvyFBvxNBvsnAACkBvuBAAAoBvwTAADWAAH0AAHwBv2NBv1nAACkAAFKAAHwBwBFBv6DAAAABwABBv9hAAG2Bv_nAAHKAACgAAAcBwDnAAHKBwJBBwIDBwHhAABuAACgAAFKAADaBwkDBwXXBwOFAAAABwQRAAHGBwWTBwTBAAE8BwVhAAA0AACSAAGaBwZFAAAABwjBBwihBwdRAAHGBwhTBwgnAAHIAACUAAGaAAA4AABIBwuXBwtFBwoRAAHGBwqBAAAoBwshAAA0AABuAABUBw4BBw3FBwyRAAHGBw2hBw1nAAHiAACUAAA4AABUAAAcBxTFBxSNBw9RAAHGBxFXBxAhAAA0BxCBAAAoBxETAADWAAGWBxRBBxOhBxNDBxKjAABuBxMTAADWAAGaAAAOBxQTAADWAADeAAAQAAEWBxbXBxaNBxXRAAHGBxZTAADWAAE-AAEWBxjhBxiDBxhBBxgjAABuAAHEAAAQAAAOAAHaByiFByDXBx8JBx1NBxunBxrDAAHgBxtjAACkAAEQBx0DBxxhAAA0BxzBAAAoAAC6AAHyBx7jBx4hAAA0Bx6BAAAoAAC6AAGUByCjBx_hAAA0ByBBAAAoAAC6AABsBybJByUNByLnByIDAAHgByKjAACkAAEQByTDByShByRjByQBAABuAAHCAACUAACgAAHyByahByZBByYnAAHiAAF8AADAAADkByhBByghByfnAAHiAAEmAAGEAAAQAABwBy3LBy2JBy1DByoFAAAAByuXByrhAAA0BytBAAE8AACSBy0BByzhByynAAHIAAEEAADgAACiAACAAAFABzBFBzANBy_JBy-nBy9DAAHgAACAAAGyAAFAAAAKAABwBz8DBzrPBzGLAAA-BzOFBzLlBzKjAABUAACQBzNJAAAmAACaBzqlBzpNBzgBBzfjBzeJBzVnAABEBzXXAAA6BzZTAAAIBzdRBzchAABuAACgAABYAAEuAACQBzoXBznJBzknAAFwBzmhAABoAAB-AAEuAAEwAAAgAAEKBz7JBz0FBzzjBzwLAAAABzylAABUAADyAACQBz6lBz5LBz4jAABsAACQAABwAAEKAAE4AAGoB45DB2qFB1ZJB0oBB0XjB0ELAAAAB0GlAABUB0SPB0JhAABuB0PNB0MpAAAyB0OXAAAoAAA0B0RXAAAoAADkB0WNB0VnAACkAAG0AAAMB0ZLAAAAB0flB0chAACSB0eXAAAoAAA4B0nNB0mPB0lpB0knAAB0AACUAACQAADGAAGUB1YXB1DjB0sLAAAAB08PB0vhAACGB07nB0yNAACkB00lAABUB04RB03pAAAyAAB-B06pAAAyAAB-AAB4B1CNB0_lAABUB1BhAACGAAC6AAAMB1XhB1GlAABoB1ILAAAAB1WNB1VPB1QRB1PnB1OpAAB0AACQAACUB1UpB1TnAAB0AACUAACQAADGAAGUAAGCAAAeB2pPB2KXB1vjB1elAABUB1oLB1nNB1inAAG4B1kBAAAoB1mhAACGAAB4AAEWB1unB1tNB1spAAB0AACaAAEWAAEmB2JNB12lB11pB10nAAB0AACUAACQB2ILB1_RB1-nB17VAABeB19pAAB0AACQAACUB2HpB2CBAAAoB2GhB2FnAAB0AACUAAGCAACQAABsAAEWB2oBB2bjB2OlAABUB2WLB2VNB2SnAAG4B2UhAABuAACgAAEWB2aNB2ZhAABuAAGEAAEWB2nNB2iLB2hnB2gpAAB0AACQAACUB2mlB2lhAACSAAA4AABsAAEWAAAeAAA2B4KlB3nLB3QPB3JBB20JB2xjAABsB2zpAADyAACQB3INB2_RB24nAAF8B2-jB27XAAEoB29hAABuAACgAACUB3BnAAF8B3HjB3EXAAEoB3GhAABuAACgAACUAAEWB3PXB3MpAADyB3OhAABoAAB-AAAeB3mJB3lNB3eBB3VjAABsB3ZRB3YnAAF8AACUB3bXAAE8B3dhAABcAAA4B3kXB3hjAABsB3jhAABoAAGCAAAeAAAMAAA2B4JJB4INB39BB30jB3zPB3upAAAyB3wXAAEoB3yhAABuAAA0AABwB38pB37PB34hAAA8B36nAAB0AACUAABwAACQB4HXB4AhAABoB4GnB4FpB4EPAAB0AABwAAB-AAB4AAAeAAASAAHuB4wLB4pXB4ojB4XJB4WpB4RPAAAyB4VNB4UnAACkAAHAAAAMAAEKB4nPB4mNB4hRB4gnB4dVAABeB4fpAAB0AAEKAAHAB4lpB4knAAB0AAHAAAEKAAEWAAA2AAEgB4vBB4ujB4thAABuAADiAAEgAAAeB44JB43PB42jB41pAAAyAAEKAAEgAABwAAHuAACCCHCHCEBlB_OLB6RFB5APAABwB6MNB5DnAAF8B5tJB5YRB5HTAAAaB5JjAABsB5XZB5MDAAAAB5SBB5PXAAAsB5RhAACSAACgB5WXB5VhAAGEAABuAAG6AACUB5ajAABsB5sZB5dDAAAAB5jBB5gXAAAsB5ihAACSAACgB5rXB5mfAAHuB5qVB5pTAAACAABSAAByAAG6AACUB5vpAAEKB6LZB6KjB5zfAAGAB6DhB52BAACSB58RB55DAABUB57XAAA4AAA6B6CVB5_DAABUB6BTAAACAABSAAByB6JXB6GBAABIB6IDAABUAAA8AAA0AAAyAAE4B6QfB6PpAAEKAAAkAAAMB8pPB7UDB6VjAAEQB6vBB6YhAAC6B6oZB6bfAAC4B6hRB6epAADyB6gXAAAcAAA0B6jXAAAcB6nVB6mnAAGyAACgAAByB6unB6rNAAF8B6tJAAAOAAEWAACUB7FnB7CRB6zNAAF8B6_ZB62fAAC4B64VAACWB6-XB67hAAFaB69pAADyAADQAAAoB7BpAADyAACQB7EVAAGyAAByB7TZB7ORB7NhB7KJAAAOB7MXAAFaAAAoAADCB7SXB7RhAAFaAADCAAAoAACUB78BB77ZB7yjB7ZJAABsB7bfAADGB7nRB7epAADyB7mNB7hVAACWB7jXAAFOB7lhAAC6AAA0AAFMB7xNB7wVB7rnAAF8B7tXAAFOB7vhAAC6AACgAAByAAFMB76nB71fAAG0B73VAAGyB75pAADyAAFSAAH2AABQB8QnB8PZB8AfAAG0B8CpAADyB8OXB8FVAAGyB8NRB8MjB8JJAABsB8LNAAF8AAFMAAFSAAByAAAoAABQB8ojB8nZB8UJAABsB8eRB8dNB8YTAAAaB8chB8bXAAA4AAAoAADCAAFMB8mNB8lXB8ifAADGB8khAAA4AADCAAAoAAFMAABQAAH2B-bNB8snAAF8B9wjB9VBB9IZB83hB8yfAAGCB80JAABsB82DAABuAAAmB9HXB86fAAFgB9CRB89pAAHUB8_JAABsB9BDAAAcAAAmB9EJAABsB9GDAAAcAAAmAACgB9KJAABsB9QRB9PpB9ODAACIAABQAAE4B9UDB9TpAACIAAE4AABQB9vhB9iRB9ZJAABsB9dZB9cXAAA4AAAoB9hDB9gpAACIAAE4AABQB9uXB9lZAAA4B9tDB9oJAABsB9sVB9rpAACIAAE4AAByAABQAAAoAADCB-aDB-ZZB-CBB91fAAC4B-BJB98RB95hAABcB97XAAAcAACgB9-XAAAcB-AhAABcAACgAABEB-ORB-NhB-KJB-HfAAC4B-JXAAGEAAAoB-MfAAC4AABEAADCB-QfAAC4B-YhB-XVB-WJB-VXAAGEAAAoAABEAAByAADCAACUAAH2B_HJB_GpB_FVB-gRAAEYB-0BB-jhAAB-B-ljAABsB-tZB-oXAAGIB-sfB-rDAAC4AACGAAAMB-zDB-yXB-xfAAFgAAAMAAA4AABQB-2jAABsB_EXB-_ZB--fB-7hAAA0B-9DAAC4AABuAAAMB_DhB_CfAAA0AAAMAACYAAAoAAAKAAAkB_NDB_MZB_LfAAC4AAAMAAEWAAFMCBKFCBFPCAIJB_TjAAHEB_rRB_WpAAEKB_qZB_ZfAAA2B_bDAAAOB_hBB_ehAACSB_gXAAAQAAA0B_pXB_oNB_lVAABGB_nhAAHaAABuAAAqAAECAACQCAHNB_yfB_vZAAA2B_xnAAHAAACUCAGVB_1nAAEECAFZB_-XB_5BAAAQB_7DAAAOB_9TAAAEAABSCAEhCABBAACSCADDAAAOAAG6AACgAACUAAByAAAqCBAjCApRCAMpAAEKCAQfCAPZAAGAAADwCAoNCAdhCAUVAABGCAWBAACSCAYDAABUCAcXCAbZAAA4AADwAAE8CAfDAABUCAnBCAiVAABGCAmXCAlZAABIAADwAAA0AAHcAAAqCA_ZCAsfAAGACA-VCAvDAABUCA5BCAyhAACSCA4NCA1XAABICA3nAAEEAACgAAAqCA9NCA8TAAAEAABSAAAqAAByAADwCBEnCBDpAAEKAACeAACcCBJfCBIpAAEKAAE2AAA-CDGJCCBPCBODAAAOCCAZCBpBCBoNCBTfAAA2CBbjCBWhAABmCBYpAAAyCBaXAAAQAAA0CBnpCBiRCBfVAAEYCBhnAAB0AAH2CBmVCBlnAAB0AAH2AAByAAFSAAAqCB_NCB6jCBtfAAA2CBvnAACkCB5hCB0RCBzXAAA4AAAoCB4VCB3TAAAEAABSAAByAADCCB-nCB9pAAB0AAFSAAH2AAAqAABQCDFNCDEfCClBCCWDCCHZAAC4CCVpCCKhAAB-CCMjAACICCQRCCPXAAFgAAA4CCUVCCTXAAFgAAA4AAByAAE2CCkZCCjVCCehCCbnAAB2CCdpAAB-AAE2CCgXAAFgCCinAAFiAACgAACyAABQCC3DCC2pCCpnAAGSCCxRCCsTAAAGCCwhCCvXAAA0AAAoAADCCC1VCC0TAAAGAABSAAByAAE2CDDpCDCZCC7nAAFiCDBXCDAVCC_hAAA0AADCAACyAAAoAABQAAE2AAA-AAAqCEADCDljCDkZCDVBCDMfAAC4CDUPCDPhAABuCDRpAACICDTXAAAcAAA0AAA-CDhPCDgNCDZfAAC4CDbpAACICDfhCDeXAAA4AAAoAADQAAAqCDjfAAC4AAA-AADwCD_ZCDyBCDpfAAC4CDxPCDwNCDvnCDupAAB0AACeAACcAAAqAAA-CD-XCD9pCD2fAAC4CD8nCD7NCD6PAAB0AAA-AAAqAACcAACeAAAoAADwAAAACGBLCEyFCExpCEwnCEHNAABCCEJPAABwCEvfCEuVCEdhCEOBAAB2CEUDCERjAACICETJAAAAAAEeCEWRAABGCEYXAAA0CEcZCEbJAAHuAAEUAAAcCEjDCEgjAACICEiJAAAAAAEeCElRAABGCEtXCEoBAAFgCEsZCErJAAHuAAFWAADsAABoAAAKAAAMAABKAABMCFaDCFZpCE2jAACICFYnCFXZCE6fAAC4CFSPCFBRCE-NAAB0CFAJAAAOAAEeCFLBCFEJAAAOCFKVCFHhAAB2CFJNAAB0AAEeAAByCFRXCFONAAB0CFQJAAAOAAEeAAAoCFWNCFVJAAGSAABkAAAMAABaAABKAABMCGAZCF5BCF4jCFjfCFghAAGCCFiXAAFgAABoCF3pCF2nCFxNCFsRCFpJAACkCFrPAAB0AAAmCFuhAAB-CFwXAAHUAABoCF1PCF0JAAAyAAFMAAAMAABKAABMAABUCF_XCF-hCF9jAAA4AABUAACSAAAoAABQCGlJCGKPCGJNCGInCGHpAAB0AABMAABKAAAqCGkpCGjfCGiNCGhnCGQDAAGSCGSZAAFiCGYBCGVhAAB4CGXjAACkAABaCGgFCGdRCGcjAACkAABaCGfjAACkAABaAABQAABKAAAqAAA-AABMCHBZCHAjCG_pCGqDAACICG4BCG3NCGyfCGvhAAB-CGxXAAFgAABoCG2PCG1nAAB0AABKAAA-AAAqCG-XCG9NCG8hAAA4AABcAAAqAAE8AABMAABsAADwCWGFCQTlCLcLCJHDCIMPCHlBCHKJAAAACHcnCHNfAAG0CHPVAAGyCHRNAAF8CHbZCHUhAACSCHaRCHXXAAAcCHZpAADyAAA0AAByAAEWCHiZCHfXAAAcCHhhAACSAACgCHkjAABUAACUCHtfCHonAAG0CHqZAACmCHsjAABUAACUCILXCH4VCHxnAAGyCHzjAABUCH3ZCH2hAABgAAB4AACUCH6jAABUCIKRCIFhCH-ZAABgCICNCIBpAADyAACQCIEJAAAAAAEWCIJnCIIpAADyAAB-AAB2AAByAAAeCIOJAAAACI2NCIRjAABUCIxZCIiBCIVhAACSCIXXAAAcCIhfCIeRCIbTAAAaCIdnAAF8AACgCIgTAACoAABSAAD0CImXCIlhAABgAABmCIwfCIvVCIupCIrRAAEYCItTAACoAABSAAAyAACiAAAeCI1pCI0nAAF8AACUAAAyCJGZCI_BCI6jAABUCI8XAAAcCI-hAACSAAEACJFXCJChAABgCJEjAABUAABmAADAAAEWCLBZCKOPCJTfCJMnAAG0CJOjAADGCJSVCJRpAADyAACIAACKCJzBCJsjCJXJAABsCJrNCJiRCJbVAACWCJdpAADyCJfXAABICJhhAACSAAA0CJqVCJlnAAF8CJnXAABICJphAACSAACgAAByAAEOCJynCJvVAAGyCJxpAADyAACIAACMCKNXCJ8VCJ3pAADyCJ7jCJ6hAAA4AAB-AACICKIjCJ_JAABsCKHNCKGRCKDhAAA4CKFnAAF8AAB2AAByAAEMCKMnCKLpAADyAACIAACKAAAeCLAJCKfNCKSjAABsCKUnAAF8CKaBCKXXAAAsCKZhAACSAACgCKeXCKdhAAGEAABuAAG6CKxBCKijAABsCKwfCKvVCKupCKnRAAEYCKpXAAAsCKrhAACSCKtnAAF-AACgAAAkAAAKAAAMCK_XCK-VCK9pCK8fCK3RAAEYCK5hAAA0CK7jAABsAABuAAAMAAAkAAAKAADAAAAOCLbfCLGPCLFpAADyAAGoCLapCLZVCLYNCLLRAAEYCLNnAAF8CLThCLQBAACSCLSXAAA0AAAcCLXjCLWJAABsAAAOAACUAAHwAACAAAGoAACCCOUPCOTNCM2DCLhjAABUCMfJCMABCL7ZCLmfAAA2CL0RCLphAACSCLrTAACsCLtXAAAcCLznCLwVAACwCLypAAB0AAA0AACgCL6VCL3hAACSCL5TAAAEAABSAAByCL_nCL-pAAB0AACQAACUCMMVCMDnAAHOCMLZCMGfAAA2CMKXCMJhAABgAAB4AAAeAACUCMeXCMdRCMYZCMRfAAA2CMThAABgCMXnCMWpAAB0AAB-AAB2CMcpCMbnAAB0AACUAACQAAByAACiCM1ZCMmXCMlpCMknAAB0AACcAACeCMqBCMphAACSAAC2CM0pCMzVCMyfCMvTAAAECMxnAAB0AACcAAAeAACiAACeAADwCOEZCNfJCM6fAAA2CNKjCNDBCM-pAAAyCNAXAABICNChAACSAAA0CNJXCNGpAAAyCNIhAAA4AAB-AAAeCNYBCNRVCNQpCNPnAAB0AACMAACICNXRCNWnCNVpAAB0AACIAACKAAByCNeXCNdnCNcpAAB0AACIAACMAAAeCODpCNyXCNjnAAB0CNxjCNsRCNnhAAA4CNpBAABICNrVAAEYAAB2CNwVCNvTAAAEAABSAAByAACcCOCBCN9RCN2nAAB0CN8jCN5TAACECN7hAACSAACgAACcCOBVCOATAAAEAABSAAByAAE8AAHeCOSpCORfCOQVCOJTAAAECOPJCOMjAAAyCOOnAAB0AACUAADwAACAAACCAAGoAAAqCQSNCPzJCPcDCPDBCOsRCObjAABUCOnZCOmfCOfnAAFiCOhTAACsCOjXAAAcCOlhAACSAACgAAA-COrpCOqVAAEYAACyAACQCPCVCOvjAABUCO3ZCO2fCOzXAAAcCO1TAACuAABSAAA-CPBpCPAfCO7hAACSCO_XCO-nAAGGAACUAAA4AAA-AACQAAByCPbXCPKRCPJpCPIVAAEYAACyAAE2CPaVCPZfCPSZCPPhAABgCPRTAACuAABSCPUjAABUCPYpCPXhAAA0AAEaAACQAAA-AAByAACqCPyZCPxfCPwVCPvpCPoXCPjhAAA0CPlRAAEYCPnTAACuAABSCPqnAAFiCPuBCPthAACSAACgAACqAAE2AACyAAA-AADuCQRZCP-jCP5BCP4DAABUAAAOCP9XCP8DAABUAAAOAACqCQQpCQLXCQKfCQJVCQEhAAA0CQIBCQHDAAAcAAAOAABmAACyAAA-CQPBCQOhAACSAAC2AACqAAAyAADwAAAqCU3LCTQfCSfZCQyJCQZPAAA2CQdNCQcnAAFiAABKCQpBCQopCQhXAAAsCQnhCQmVCQlnAAHmAABKAAAKAABoAAAkCQxVCQwpCQvXCQuhAAA0AAC-AADAAAAkAAAKCRoPCQ1DAACmCRNNCQ-RCQ5TAAAICQ9pCQ8nAAB0AABKAABMCRMpCRHXCRChAAA0CRGVCRFTAAAEAABSAAByCRLVCRKTAAAEAABSAAByAABMCRVXCRUpCRRhAAA0CRTBAAFUAAFWAABMCRnBCRmjCRdRCRcnCRbVAACWAAEMAABKCRlpCRkhCRjVCRinAAEyAABKAAByAABoAABMAAEeAAEUCSKNCSJDCR8hCRvjCRunAAG4AABKCR7pCRyXAAA0CR6VCR1TAACoCR5nCR4BAAGMAAHsAABKAABiAAAyCSABCR_XAAAcAABoCSIVCSHpCSGnCSFjAAG4AABmAABKAABMAAC8AAAOCSepCSdVCSUXCSPhAAA0CSTBCSSDAAAcAAAOAAC-CScBCSbhCSaDCSZjAABuAAEeAAAOAABoAADAAAAKAAAkCTPpCTOjCSpPCSkJAAAyCSoNCSnnAAB0AABKAAEWCS7JCSsDAAAACS6VCS5NCSwRAADqCS0hCSznAACkAABKCS4XCS3nAACkAABKAABoAAHwAACACTNNCTMVCTDhCTCDCTBnAAG4AABKAAAOCTLBCTKnCTHRAABeCTJDAAG4AAAOAABKAAG-AAFAAAEWAABaAABMCUaDCTzBCTUJAAAACTojCTnnCTYNAAG4CTmPCTlpCTchAABuCTeVAAFkCTkRCTjZCTiXAAAcAABoAAEWAAByAABMAAAMAABKCTyPCTxZCTwnCTvpCTuNAAB0AAEeAABMAABKAABaAABkCUZhCUYXCUXnCUMNCUBRCT6JAAAACT-PCT9pAAB0AABMCUAjAAG4AABkCUDjAAG4CULpCUKVCUHPAAB0CUJJAAAAAABkAAByAABMCUWPCUVpCUQJAAAACUUZCUTjAAA4AAEeAAEWAABMAAAMAABKAAAeAABWCU2ZCUvBCUujCUtpCUmJCUlnCUiPAAAyCUkNAACkAAAMAABKCUsNCUrnCUqPAAB0AAAOAABKAAEOAABMAAFYCU1hCU0XCUzjAAA4AAFYAAAeAABWAACCCVPPCVIZCVHNCVCfCU9JAAA2CVBpCVAnAAB0AABKAABMCVGpCVFnAAB0AABKAABMAAAqCVOJCVNjCVMpAAAyAABMAABaAADwCV1ZCV0fCVzpCVyVCVjXCViNCVZJCVYnAAFiAABKCVhjCVchAAA0CVgBCVfDAAAcAAAOAAC6AABsAAAqCVxBCVwNCVpJCVonAAFiAABKCVvhCVuDCVtjAABuAABsAAAOAABoAAAqAACqAACyAABMAAA-CWFJCWEDCWDNCWCpCWBfCWAVCV_jCV-nAACkAABKAABaAACyAAA-AABMAAAqAADuAADwCY6fCY5pCY4VCXNPCWoLCWNlAADyCWnnCWQNAAB0CWWJCWTjAAAyCWVZAAA2AABaCWmDCWfhCWeZCWbBAAGMCWdXAAA0AAAoAAEWCWlXCWkZCWjBAAAcAACSAAEWAABoAAFMAABKCXMNCWxJCWsnAAB0CWuZAAA2CWwjAAAyAACUCXJlCW0TAAAECXIZCW_XCW4hAAA0CW6nAAB0CW-BCW9DAAAcAAAAAADCCXHBCXCnAAB0CXGjCXFRAAEYAABSAACcAAAoAADwCXLnAAB0AABKAAAqCYPZCYONCYNLCX2lCXfJCXUnAAFiCXWRAAEYCXcXCXZhAAA0CXbTAACuAABSCXeTAACuAABSCXhRAAEYCXrXCXkhAAA0CXqDCXnBAAAcCXpnAAF8AADCAAAOCX1BCX0DCXxhCXwTAAGKAABSCXznAAF8AACgAAAOAAAoCYMnCX5JAAFiCYBXCX8hAAA0CYABCX_DAAAcAAAOAACSCYLjCYERAABeCYKBCYJhCYIDAABuAAAOAABoAAAoAAHEAABKAABwAADOCY3JCYilCYhLCYURAAEYCYgNCYXjAABsCYfDCYchCYbnAAF8AACUCYenAAF8AACUAABQAADOAABwCY2DCYtXCYsjCYrNCYohAAA0CYqnAACkAABKAADOAABaCY1BCY0NCYzjCYyhAABuAABoAABaAADOAAAoAABQAAFEAADMAADEAADI"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0979
