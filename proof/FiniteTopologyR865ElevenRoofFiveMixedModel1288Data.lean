module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1288

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1664, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 136, 144, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [68], [129], [130], [132], [513], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1638, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33365, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1952, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨166, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1440, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6168, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨6285, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨10280, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12453, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨57504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1286, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨53253, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069061, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1073158, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049280, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51336, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33542, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨378886, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨446470, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨19592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨966, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨10382, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24774, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨209038, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1148928, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨35400, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨12438, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨25606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36136, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1114696, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1180240, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨206998, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1216512, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨38192, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1115432, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393366, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨217160, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨413792, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨18504, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327822, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨804904, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1329192, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1331248, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673816, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1198104, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨688133, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179653, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310726, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656389, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656176, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨13712, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339992, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨688182, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656438, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179702, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17493, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨368776, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353416, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1333, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨557158, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19502, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨590894, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114158, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410725, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442469, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247813, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394501, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394853, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655557, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨393381, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨19240, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨216069, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215973, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196749, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨215237, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨673835, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨1198123, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨196651, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨215856, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨13573, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340109, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787200, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨787462, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨690200, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34952, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442454, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215139, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20579, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨327707, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨10267, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨346208, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨352328, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨36869, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450565, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417989, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨418821, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1572966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049173, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572949, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585238, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525651, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨559176, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨893000, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1312000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨21558, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11656, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610328, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨403597, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨786630, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨434181, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565344, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨329096, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨696323, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨206851, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨806915, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨207013, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨655459, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨600160, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨6187, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨596067, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨661576, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1579085, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1644549, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21509, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590632, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨610347, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1710216, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1638536, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1644707, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368669, ⟨[(1,6), (4,6), (0,7), (1,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20677, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21413, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨21251, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨21667, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34845, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41555, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨217896, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨218248, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41013, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413894, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨346310, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨333827, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348235, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨787603, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787509, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065045, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786515, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨247952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114248, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13925, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨208936, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨379027, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590984, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1621, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362502, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364683, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨614440, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨333974, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨596048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨792651, ⟨[(1,6), (2,6), (0,7), (3,7), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨596165, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1311328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨399400, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨399502, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨216227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215811, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨525664, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨233608, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329294, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1716230, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨796744, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨600147, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1583182, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614427, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨679939, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333989, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1648646, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19485, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590877, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221259, ⟨[(1,6), (2,6), (0,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨24659, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨361245, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114141, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19227, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨1329179, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨804891, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨851, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨346195, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨376910, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨394640, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403480, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨247971, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210312, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BMwPAjzNAIUdACFLAAGbAAE6AAIfAAAeAAKpAAA6AAMVAAAUABaFAAflAAWjAARBAADWAATZAAB2AAVDAAASAAAqAAeZAAZBAAFmAAbnAAE8AAdDAAASAAFAAABoAA_ZAAiBAAFmAA-RAAxXAAmHAAB4AAujAApJAABsAArDAAASAAthAAA-AAECAAwDAAASAACUAA9hAA6jAA1HAAB0AA3JAABsAA5DAAASAAEEAA8DAAASAACUAABWAABKABZjABYRABNhABKBABFXAADgABHJAAAQABJHAADeAAAYABMDAAASAAAqABXXABQDAAASABSHAAB4ABWJABVBAAAQAAAqAACmAABWAABKAABoACEDABzBABeZAAEAAByjABhlAACUABxRABqXABlhAAD-ABnJAAAAABpHAAB4AACmABwhABtJAAAAABvHAADmAAAYAABWAABKAABoACDjACCZAB3JAABsAB9HAB6XAAB4AB8hAAB0AABWACBhACAXAAA-AAFwAAHeAAEKAACYAACAAElJAC0HACJXAAB4ACvhACMnAAFMACmFACPBAAAQACRZAABsACTpAAA6ACZlACWDAACCACYbAAEIAAAqACjDACcVAAAUACefAAAeACiRAChjAABCAABoAAEqACljAABCAACUACoZAABsACqpAAA6ACsfAAAeACujAABCAABoACxfAAAeACzpAAA6AABWADyFAC3BAAAQADRDAC6bAABQAC8fAAAeAC-pAAA6ADAVAAAUADQXADHhADEZAABsADGjAAD0AABoADPRADKZAABsADOjADNlAABwAABGAABoAABKAAAcADTZAABsADpjADWnAAC6ADoXADZhAAD0ADjTADcpAAAyADeVAAAEADibADhlAAHsAABGAAAqADnlADmbAAHsAAAqAABGAAFOADxbADwlADtpAAA6ADvfAAAeAABoAACUAAAqAD0fAAAeAD2pAAA6AEKDAD5ZAABsAEJjAEIBAD9lAACUAD_VAAAUAEHRAECbAAHaAEGXAEFhAAD0AABGAAAcAAEqAAEKAABoAEMVAAAUAEkhAEXjAEWRAERnAAC6AEVlAEUbAAHsAACAAACaAAAoAEjlAEibAEhRAEcnAAC4AEgBAEfZAABsAABoAACWAAAoAACAAACaAADEAGPHAEofAAAeAEqpAAA6AFWFAEtVAAAUAFBZAEwBAAFmAFADAE5lAE0bAABQAE2hAACCAE4XAAB4AABWAE7XAAB4AE_hAE-jAAB0AACOAABWAAAAAFVbAFIlAFFhAAEIAFHXAAB4AABWAFUjAFLXAAB4AFThAFSRAFPBAADeAFRDAABQAAAAAABqAABWAABoAAAiAFYVAAAUAGCDAF3BAFsZAFllAFehAAGAAFgnAAFEAFibAAAqAFkXAAB4AABWAFrjAFohAAB0AFqXAAB4AABWAACOAF2bAF1jAFwhAAHYAFylAACUAF0XAAB4AABWAABoAAAiAGBjAGAZAF7nAAB8AF_bAF-lAACMAAGEAAF4AAEKAACYAGOjAGNRAGMlAGLbAGIhAAEIAGKXAAB4AABWAACAAACaAAAoAACsAHTFAG0DAGTbAABQAGzZAGmjAGXBAAFmAGZpAAA6AGblAAF6AGdVAAAUAGlRAGgfAAAeAGkXAGjhAAA-AABGAAAcAAEqAGylAGpfAAAeAGrpAAA6AGtVAAAUAGxXAGwhAAF8AABCAAAcAACOAAAiAHSBAG3ZAAFmAHJjAHIbAG7lAAEOAG9pAAA6AG_VAAAUAHBfAAAeAHHRAHGXAHFhAADgAABGAAAYAABqAAAiAHRXAHQhAHNpAAA6AHPfAAAeAABoAABCAAAYAAAAAHVpAAA6AHXfAAAeAIJBAH4DAHtZAHkjAHdbAAAqAHjXAHghAAA-AHilAACUAABGAAAcAHshAHrlAHoXAAF-AHqbAAAqAAAcAACOAABCAH3jAH2bAH1XAHyhAAFCAH0lAACUAABGAAAYAAAiAABoAIIjAIHhAH8VAAAUAIGRAIFbAIElAIBXAAByAIDZAACMAAAYAACaAACAAAAoAADEAACsAITDAISjAIRhAIQZAIPXAAA-AAFwAAEKAAHeAACYAAAAANMnAIXfAAHCAK9FAIapAAB6AJIlAIdLAAE8AIljAIgDAAE0AIiBAADUAIkJAAC6AAAAAI3hAIoHAAFMAI2ZAIrDAAE0AIxXAIuBAAGuAIwJAAGqAAAAAI1BAI0JAAAQAACSAADkAABoAJHXAJGZAI7DAAE0AJBHAI-BAAAaAJAJAAAYAAAAAJFBAJEJAAAQAABCAADmAABoAABWAKkjAJ7VAJMJAAC6AJkLAJPBAACeAJRRAAAWAJbhAJUHAAFMAJWDAAASAJaXAJZbAAFKAAESAAHiAJjXAJeDAAASAJibAJhHAAAcAAECAAESAABWAJwHAJnhAAFMAJvXAJqBAACeAJubAJtDAABOAAAAAAESAABWAJ6XAJzBAACeAJ5DAJ4ZAJ3hAAA-AABGAACKAAAAAACGAKRhAJ-HAAFMAKKLAKJbAKCBAADUAKEJAAC6AKGXAAFKAKIDAAASAAHiAAESAKQXAKNJAAC6AKPZAAA-AACKAACGAKjXAKUJAAC6AKeLAKdbAKYBAADUAKaHAAAcAKcDAAASAAECAAESAKiZAKhHAAFSAABGAACKAABWAK8ZAKtLAKsbAKpBAAAgAKrDAAASAACUAAESAK3XAK2JAKxBAAAQAKzHAAAYAK1hAAGqAABGAACOAK7HAK6hAAFMAABWAACGAABoAK_pAAB6AMrBAL8DALblALELAAE8ALGJAAGIALSXALPZALKhAAF-ALMHAAGsALOjAACUAABCALRjAACUAABoALahALVHAAFMALZZALYbAAAqAAAcAAAYAABWALjLALejAAFIALiZALhbAAAqAAESAABoALxJALsXALnjAAC6ALrZALqbAAAqAAESAABoALwhALvHAAFMAACGAABWAL7ZAL2XAL1bAAAqAAESAL6hAL5HAAFMAACGAABWAACKAMqlAL_LAAE8AMpbAMghAMDHAAFMAMRjAMMRAMHJAAC6AMJXAAByAMLZAACMAAAYAMQVAMPTAAAEAAA2AAAoAMTXAAByAMbRAMaJAMZZAMYVAACkAAC-AABoAACSAMfVAMeTAAAEAAA2AAAoAMoXAMljAMkHAAHGAADEAMnHAAHGAADEAABWAAAwAACaANLZANKjAMvJAAC6AM9HAM2bAMzhAAFMAM1XAAFSAABWAM8DAM5hAAFMAM7XAAFSAABWAAAwANJXANCbANBhAAA-AAHeANIDANHLANGlAAE8AAESAAF4AAAwAAFwAACYAAAsAagFAUdTAPiLANRfAAAIANTpAAAyANVVAAAEAOtjAOClANthANaDAAASANkbANdHAABGANfXAAByANhJAACOANjZAACMAAAYANmBAADWANoHAABGANqJAACOANsRAAGUAABKAOBXANwDAAASAN4bANzHAAAcAN1JAACOAN3ZAACMAAEwAN6BAADWAN8JAACOAOAHAN_RAAGUAABKAAHMAABWAOsbAOXXAOGDAAASAOQZAOJHAAAcAOLBAAAgAONJAAAiAOPRAAGUAAEqAOWBAOThAAFGAOVRAAGUAAEqAAFEAOrhAOaDAAASAOiBAOdHAADeAOfJAAAQAOhRAAGUAAEqAOmHAOlZAAGWAAFEAOqJAOpRAAGUAAEqAAHiAABWAAC4APhZAPKbAO9XAOyDAAASAO0BAAAgAO8lAO3HAAAcAO5JAAAiAO7hAAByAABCAACUAO_JAAAiAPJHAPIhAPDDAAASAPFlAABGAPHBAAAgAACUAABWAACQAPglAPNDAAASAPXXAPWBAPRHAAAaAPTJAAAQAPVRAAGUAABKAAFAAPfhAPeBAPbHAABGAPdJAAAQAACQAAFAAABWAAC4AABoAR0JAPlBAAAQAQbDAPofAAAIAPqpAAAyAQElAP5hAPujAABwAP4ZAPxHAACCAPzbAABcAP1RAABMAP3VAAAEAABKAABoAQDXAP8jAABwAQCZAP_bAABcAQBHAAAYAAGmAABoAABWAQabAQRXAQIZAABcAQQjAQLHAABOAQNRAABMAQPVAAAEAAEqAABoAQZhAQYHAQVZAABcAQXjAABCAABoAACEAABWAAC4AQ7HAQsZAQffAAAIAQphAQijAABCAQobAQlpAAAyAQnlAACmAACUAAFAAQrXAAAYAADAAQ6jAQvpAAAyAQ5lAQ2XAQzfAAAIAQ1bAAHwAAAqAQ4hAABCAADAAAFEAAB8ARnjARaZAQ_fAAAIARBpAAAyARRXARKbARFlAACMARHVAAAEARJhAAA-AABGARQlARNVAAAEARPhAAA-AAGmAAC4ARZlARYhARVVAAAEARXbAACMAAAcAABWAACEARmlARlbARepAAAyARkhARhfAAAIARjXAAByAAFOAAFcAAAqAAFEARzZARyXARrfAAAIARxbARwhARvlAAByAACUAADmAAFAAADiAAB8AS6HAR3pAAAyASlZAR6fAAAIASSbASBXAR-DAABOASABAAAaAAAAASRhASIDASFlAACCASHjAABUAACOASQBASLlAADuASNVAAAEASPjAADeAACOAAAAAABWASklASbhASWDAACCASaBASZjAADeAAGkAAAAASjXASgDASfjAAG2AAGkASiBAAAaAAAAAABWAAC4AS5lAS4jASpfAAAIASvhASsDAACCASuBAADeAAAAAS3XAS2bASzDAABOAS1BAAEyAAAAAAAiAABWAAB8AACIAUIXATvZATYDATNlATAfAAAIATCpAAAyATIbATFhAAByATHjAACMAABCATMhATLjAAA-AAGkAAGmATXbATQfAAAIATSRAABMATWhATVjAAA-AACOAABGAAC4ATkjATbhAAA-ATjBATepAAAyATilAThbAACMAAGmAABGAAAAATuBATtbATofAAAIATshATrlAAByAACOAABCAAGkAAAAAUHlAUGjAT7DAT0pAAAyAT6bAT3fAAAIAT5hAAByAAEwAAAiAUFBAUEbAT_fAAAIAUBVAAAEAUDhAAByAAEwAAAiAAAAAAB8AACIAUcjAUblAUWDAUNpAAAyAUVhAUUbAURfAAAIAUTZAACMAAAYAAAcAADAAUaZAUZbAACMAAAcAAAYAACEAACQAYnlAXAjAVHBAUiLAADWAUuHAUlhAADeAUtXAUobAAEyAUqJAAAQAUsZAAAaAAAiAADAAU6bAUxDAACUAUzZAACMAU1JAAAQAU5XAU4hAAByAAEwAAAYAVGRAU9JAAAQAVFZAVApAACYAVEXAVDhAAA-AAGmAAAcAAAiAABSAVzDAVchAVLHAACCAVNJAABwAVPLAAASAVVXAVSbAAByAVUZAAA-AAAiAVbbAVaRAVZZAACMAAAYAADYAAAcAVeLAAASAVqbAVpXAViHAABOAVkJAABwAVoRAVnZAACMAAEwAAFaAADAAVyHAVxXAVuJAABwAVwZAAG2AAAiAADAAAGmAWXbAWGLAV3ZAACMAV_hAV6HAABGAV8JAACOAV-XAAByAAAYAWFXAWCHAAAcAWEJAACOAAEwAADAAWIZAACMAWSHAWNhAWMJAABCAAAAAWRXAWQJAAHwAAAAAADAAWWXAWVhAAByAAFcAAFOAWtLAWsRAWjhAWcHAABGAWeJAACOAWiXAWhZAAA-AAAqAAEEAWlJAACOAWrXAWqHAWpZAAG0AAAqAAHMAADAAABSAW5HAW4ZAWzhAWyJAABCAAAAAW3XAW2JAAAYAAAAAADAAAAqAW_ZAW-XAW9hAAA-AAGmAAAcAAAqAX6hAXXHAXEDAACCAXObAXNZAXILAABGAXKJAACmAXMBAADuAAAAAAB8AXWBAXVZAXSJAAAQAXULAABGAAGkAAB8AAHOAX5ZAXuJAXhLAXcbAAAiAXeDAAASAXgBAAAQAAHOAXnDAXkbAABcAXmXAAGoAAAcAXpBAAAQAXtXAXsbAAByAAHOAADiAX4XAXxbAAByAX3LAX0DAAASAX2BAAHQAAHOAAGkAACQAAB8AYmXAYlZAYSbAYDLAYAJAAAiAYCHAAAcAABCAYLHAYGJAAAYAYIDAABOAYKBAAAaAAAAAYRJAYODAABcAYQBAAAQAADmAABCAYcHAYVBAAAaAYbDAYYLAAASAYaJAAAYAAGkAAHOAYkLAYfDAAASAYjBAYiJAAAQAABCAAHOAAGmAAB8AADAAafbAZULAY_ZAYsBAAAgAYuDAAASAYwJAAAiAY4HAYzXAAAcAY3hAY2jAAGWAACUAADAAY-XAY9hAY8jAAA-AACUAAECAAHkAZBDAAASAZTBAZSjAZLhAZGHAADeAZIJAAAQAZKXAAFGAAAYAZRXAZOHAAAcAZQJAAAQAAEwAADAAAB8AAFEAZ-HAZxZAZiJAZZXAAAYAZhhAZcBAAAQAZejAABCAZgDAABcAACUAADAAZwjAZphAZmBAADeAZoDAABUAAAAAZvXAZsBAAAaAZuDAABOAAAAAADAAACOAZ9JAZ0BAAAQAZ8DAZ3XAABOAZ7hAZ6jAABCAAB8AADAAAFEAACIAaeXAaTZAaOJAaNRAaEBAAAQAaGDAABcAaMhAaJfAACgAaLjAAA-AACUAABGAADwAaSjAaRhAAA-AABGAACOAadJAacjAabhAaYDAABmAaaBAAAQAAFEAABGAAB8AACIAACEAAC4AdefAajTAAAIAb5bAbGZAanLAAD4AazHAawhAarlAACwAatjAAG-AavJAACgAACOAayXAAD6AADAAa9lAa2jAACMAa4JAACgAa8XAa7hAAByAABCAACQAbFXAbEhAbBjAAA-AbDJAACgAACOAABGAACEAbILAAD4AbaHAbRlAbQjAbNhAACwAbPXAAD6AADAAAB8AbZjAbYJAbVXAAD6AbXhAABCAADAAACIAAB8AbwXAbnhAbelAAByAbgpAABWAbmjAblDAbkBAAFCAAAuAACaAAB8AbvJAbuRAbtjAbslAAFoAABGAAB8AAFaAAEwAb4JAb3hAb2lAb1jAAFoAAB8AACEAADAAAAYAddlAdGjAczhAcGHAb_ZAAG-AcBpAAGQAcFDAcEBAACUAAAuAAAwAcYZAcJXAAA-AcXLAcMJAACOAcOpAABoAcWDAcRBAACUAcVRAcUVAAAWAAHUAABSAAAwAAAcAcqDAchLAccBAACUAcgVAcfRAAAWAABSAAFYAcpXAckBAACUAcoRAcnpAABWAAAuAABSAAAcAcyRAcxVAcuLAAAWAcwJAAHuAAAiAABeAABSAdBLAc2pAAEcAdADAc_XAc6JAACOAc8HAAD6Ac-BAACUAAHeAADAAAAwAdFHAdEXAAD6AADAAAGmAdcZAdJJAACgAdbLAdMpAAEcAdaDAdTHAdQXAAD6AdShAABGAADAAdZXAdYBAdXhAAF-AABCAACYAACQAAAwAAGkAAB8AAC4AiGBAfbDAecLAd3lAdkjAACUAdmpAAEcAd2ZAdvXAdqJAAAAAdsHAAFOAduhAAF-AABCAd1hAdyJAAAAAd0HAABGAACQAABWAABoAebbAd6ZAAAqAeajAeLhAd-HAADmAeGTAeBJAAAAAeDRAAGUAeFXAAFCAAAYAeIJAAAAAeKXAAFCAAAYAeZXAeUTAePJAAAAAeRRAAGUAeTHAAAcAAEwAeWHAAAcAeYJAAAAAAEwAADAAAB8AAC4Ae4lAefjAACUAe3ZAeqXAejbAAAqAelhAAF-AepJAeoHAAAYAAGmAAGkAe2hAexHAeuJAAECAewbAAAqAAGkAe1JAe0bAAAqAAAcAACQAADAAAB8AfabAe7ZAAAqAfZJAfKXAfJjAfAHAAEEAfGTAfDpAAAyAfFhAAFCAABGAfIhAAFCAABGAAB8AfSpAfRHAfOTAAAyAfQhAAGQAADAAACEAfYhAfXjAfWHAABCAACEAABoAABWAACIAAC4AiFlAf8pAffLAAEcAflVAfiTAAAEAfkRAAEqAAA2Af7bAf2HAfxJAfqhAAGQAfwXAftjAAHwAfvZAAAYAAB8AADAAf1jAf0ZAACMAAEsAACoAf6XAf5hAAByAADCAAC-AABeAiEbAhRjAgshAgTLAgCHAABGAgMRAgFJAACOAgHTAAGUAgJXAAByAgLZAACMAAAYAgOJAACOAgSTAgRVAAAEAAAoAAA2AgnRAgeVAgXHAAE-AgZZAACMAgbJAAHuAgdXAAByAAAYAggXAAByAgmHAgjJAABCAglZAACMAAEsAAC-AgrTAgqVAAAEAAAoAAA2AhQXAhBLAg4RAgxJAACOAgzHAAAcAg1TAAGUAg3ZAACMAAEwAg6HAAAcAhATAg9JAACOAg_VAAAEAAAoAAA2AhPHAhKRAhFJAAHwAhHVAAEuAhJZAACMAAEsAhOTAhNVAAAEAAAoAAA2AADEAABWAiDZAhuLAhnXAheRAhXHAAAcAhZJAAAiAhbTAAGUAhdhAAByAABCAhgHAAAcAhmTAhjJAAAiAhlVAAAEAAAoAAA2AhthAhqHAABGAhsJAAAiAACQAABWAiCJAh9hAh4RAhzHAACmAh1VAACkAh3XAAByAAC-Ah8TAh7VAAAEAAAoAAA2AiBXAiAHAAAYAADEAABWAACoAABoAAAwAACcAjyjAjxZAi-lAiLbAACMAitLAiOpAAEcAikhAibRAiSVAAAWAiaDAiVHAABGAiXJAACOAiZXAAA-AAFwAAAwAijDAieHAABGAigJAACOAiiXAAA-AAFwAAAwAisXAirDAioJAACOAiqHAAG0AAHeAAAwAABWAi9DAi2hAizHAiyJAABCAAF4Ai1XAAA-AAAcAi8XAi7JAi6HAAAYAAGmAAF4AADAAACAAjwDAjvbAjUhAjNHAjELAAGWAjGJAABCAjMVAjJTAAAEAjLRAAH0AADwAAGEAjPXAAA-AjTLAjSJAAAiAAFwAACEAjuXAjjLAjYJAAAiAjaHAAAcAjeTAjdVAAAEAAHWAjiRAjhVAAAWAAHWAADwAjtHAjmJAAAYAjsVAjpTAAAEAjrRAAEuAADwAAGEAABGAADAAAC4AACcAAAsAACWA33LArmJAm5HAlAlAj5hAABGAkjXAj8jAACOAkSdAj_bAAAcAkBVAABIAkDfAAA0AkJBAkGDAAAAAkIFAAAQAACAAkPFAkMpAACGAkOZAAAYAABoAkRZAAAYAAEKAkUZAAAYAkcFAkXDAAASAkZfAAD6AkbpAAEcAABoAkefAAD6AkiBAkhpAAEcAABoAAAsAkljAACOAk_ZAkwdAkpbAAAiAkrVAADOAktfAACgAkvpAACKAABWAk4FAkzDAAASAk1BAAAQAk3bAAAiAAFCAk6fAACgAk-BAk9pAAEcAABWAADKAAA-AmEbAlDXAAAcAlFZAAAiAljFAlIDAAASAlghAlLBAAAQAlddAlOnAAGmAlWRAlRVAAAWAlTfAAAkAlVjAABCAACUAlYpAAAmAlafAAAkAlcjAABCAABoAlfjAABCAACUAliBAAAQAAF-Al3dAlmfAAAkAlwhAlpnAAGmAlrpAAAmAlvDAluBAAAAAAEKAACaAl2DAl1jAl0BAAAAAAEKAAA-AAGgAl9hAl6jAABCAl8pAAGQAAB-Al_fAAD4AmDBAmCDAAAAAABAAAAsAmYFAmHBAAAQAmJDAAASAmXjAmWZAmRdAmOXAAAYAmQhAABCAAByAmThAABCAmVXAAAYAAByAAAqAACUAmkfAmbXAAD6AmjhAmejAABCAmgpAAGQAmiZAACgAACMAAByAm4DAmnBAAAAAm3jAmwdAmrhAABCAmvXAmuZAAAYAAEKAAByAm2ZAmzhAABCAm1XAAAYAAByAAAsAAE2AACAAoHbAm8fAAD4Am-ZAAAiAnYdAnVjAnClAACOAnMFAnFDAAASAnHnAAGkAnLXAnKhAAGeAAFMAAEmAnOnAAGkAnUDAnTXAnShAAGeAAFMAAEmAACcAnXpAAAmAABoAnwjAnlFAnclAACOAnkXAnfDAAASAnhBAAAQAnjhAAGeAAGAAAB4AnvBAnolAACOAnqDAAAAAnuXAnthAAGeAAHqAAB4AAAsAn8FAn7XAn6pAn1DAAASAn3lAAEcAn5BAAAQAACUAABoAAB4AoGBAoFXAoEpAoBlAAEcAoDDAAAAAABEAABoAAB4AAAsApVlAomFAoLDAAASAoNBAAAQAoPjAACOAolZAognAoTdAACIAoVfAACgAofXAocRAoZVAAAWAobhAAGwAAHYAoehAAGwAAHYAAB4AokdAojfAACgAAFAAAHOAAAqApAnAopVAAEeAorfAAEgAozdAouZAACIAoyDAoxBAAAAAAEKAACAAo_DAo2BAAAAAo-ZAo9XAo6jAACOAo8hAAGwAADMAAB4AAAsAABeApCjAACOApKZApFfAACgApJDApIBAAAAAACWAACAApQBApNpAAEcApPDAAAAAAHEApUdApTpAAEcAACYAAB8AqndApoFApZBAAAQApbDAAASApnZApmjApfnAAB8AphfAACgAplXApkhAAA-AAEoAAEmAACUAAAqAqKnAp9jApsfAAGOApuVAAGMAp8DApxZAAB8Ap7RAp4XAp1hAADAAp3BAAAAAAEKAp6TAACiAABaAABKAACAAqJZAqAVAADOAqGDAqDBAAAAAqFfAACgAAE2AqIfAACgAACAAACMAqafAqNZAACgAqZXAqUDAqThAqSjAAGKAACMAAFMAqYpAqXhAABWAAFMAACaAAHGAqmDAqlXAqeBAAAAAqkjAqjhAqiZAAA-AAEKAAEoAACWAAEmAACAArlnArEFAq9jAqsfAAGOAquVAAGMAq8pAqxDAAASAqzBAAAQAq7XAq6RAq5ZAq4hAAA-AAEIAAAqAABKAAB4AAESArDZArABAAAQArCDAAASAACUAACMArcDArVjArIfAAGOArKVAAGMArMBAAAAArUZArTXArSRArRhAAA-AAEIAABKAAB4AAAsArXBAAAAArbfAraZAACgAACMAAEMArkfArjpArgjAAGOAriZAACgAACMAAAwAACAAAC4AxqHAvzdAsUbArrXAAAcAsPhArulAABGArwpAAAmAryVAAEiAsCFAr1fAAAkAr_jAr4ZAAGWAr6BAADeAr-RAr9TAABSAABYAAEqAsBnAAGmAAC6AsMBAsLDAsGjAADmAsIfAAAkAsKZAAAqAABoAACaAsOnAAGmAAEYAsRfAAAkAsTpAAAmAABWAtqXAsXfAAA0As_FAsaDAAASAsuBAsdZAAAaAspjAsghAADeAsiVAABIAsklAADWAsoRAsnTAADYAABYAABKAstpAsslAACGAACMAABoAs4lAsxnAACEAszpAACGAs3jAs2ZAAG0AAAqAAC6As-jAs9ZAs8nAAB8AAGIAAAqAACUAtVBAtUDAtDZAAFOAtPjAtGhAADmAtIlAACUAtKVAABIAtORAtNTAADYAABYAABKAtTpAtSlAACGAACMAABoAACAAtdpAtYlAACGAtcjAtbZAAB-AAEKAAE2AtpTAtonAthlAACEAtnjAtkRAADYAtmVAABIAABKAACYAAEYAAAGAu2hAttpAAGQAuRFAtwDAAASAuEjAtzBAADeAt9RAt2VAAAWAt8ZAt5TAAF0At7fAAG-AAFyAAAqAuBVAuAZAAF2AAAqAuDlAABGAAEqAuGlAABGAuQBAuPZAuKVAAFYAuORAuNTAAFqAABkAAEqAACMAACUAujBAugDAuVjAADmAuXlAABGAufZAuaVAAFuAueRAudTAAFsAABkAAEqAACMAuilAABGAACaAu1jAu0TAupRAuonAAFaAAEYAutVAusnAAGaAAEYAuzDAuyZAuxfAAG-AABKAADsAAAoAAEWAACYAvqZAvNBAu-FAu7fAAAsAu9pAAAuAABWAvMlAvBpAAEcAvHDAvEnAAFEAvGjAACUAAC6AvLfAvKnAAEgAAHSAABWAAByAvdDAvQFAAASAvWpAvTjAAB-AvVlAAEcAAByAvcjAvbTAvanAAB8AAEYAAEWAACYAvpnAvolAvhfAAEgAvnTAvkRAADwAvmjAAB8AAFCAAFyAAByAAHIAvylAvxnAvufAAEgAvwpAAEcAABWAAGqAAByAwvFAwGhAv3lAABGAwBbAv6DAAASAwAZAv9jAAGWAv_BAAAgAACUAABsAwFjAwEpAAGQAAESAAHsAwaXAwJbAAAcAwTlAwMDAAASAwSBAwPjAADWAwRZAAAaAABsAAHaAwZZAwWBAAAaAwYDAAASAAHaAABsAwujAwllAweBAADWAwgDAAASAwkbAwjZAACMAABsAAHaAwtbAwoDAAASAwsBAwrZAAAgAABsAAHoAAByAAD0AxbBAxAlAwzhAABGAw9XAw8ZAw3bAAAcAw5DAAFOAw7fAAD6AACAAABsAw_pAAEcAADqAxObAxDfAAD4AxHDAxGZAAAqAABsAxLhAxKpAAGQAACaAxNXAAAcAABAAxapAxRhAAGQAxZXAxUfAAD6AxYDAxXZAAFOAABsAACAAAByAAESAxpfAxopAxnVAxghAAGQAxiXAAD6AxklAAEcAxmbAAD4AAByAACuAAGGAAAOA2QdAzPbAxufAAAkAxwpAAAmAykFAyVjAx0VAAEiAx-ZAx3BAAAgAx5nAAB8Ax9hAx8XAAA-AAEmAAFMAyUXAyJhAyCBAAFGAyElAAByAyIRAyHTAABSAABYAAEqAyTTAyOlAyNnAAC4AAFMAyQDAAASAySRAABSAAEqAABYAAAYAyjnAyYVAAEiAyiTAyhZAycBAAAgAyelAAC4AygDAAASAACUAABoAABkAAC6AzABAyvnAyolAAC4AyuDAyrZAAAqAytjAAHOAABoAACaAy_XAy2DAy1jAy0hAAFCAAFMAAC6Ay-lAy7TAy6hAAByAAFMAy9hAAByAABiAACaAAEmAzOnAzNTAzElAAC4AzMhAzHRAABSAzLjAzKXAADAAAFwAACYAAHeAAAGAAEYA03nA0SlAz3FAzUDAAASAzoBAzXjAADWAzjZAzafAAAsAzcpAAAuAziTAzfRAADwAzhVAAEeAABKAABkAzlfAAEgAznpAAEcAABoAz0TAzrRAADwAzzXAzuhAADAAzyZAzxjAAB8AABCAAAqAAEEAz2fAAEgAAFyAz5fAAEgA0HBA0GDAz9ZAAFEA0FXA0AVAAEeA0CpAAEcA0EjAACUAABoAAAYAACAA0RTA0QZA0LpAAEcA0PXA0OhAADAAAHeAAFwAAEKAAAGA0yZA0VjAAB8A0pBA0kFA0ZVAAFYA0bfAAAsA0jXA0epAAAuA0iRA0hTAAFqAABkAABKAAHwA0ohA0nXAADAAAHwAABCA0tFA0sDAAASAACUA0xhA0wXAADAAAHwAABCA02hA01XAADAAAAYAACmA15XA14hA1XFA1QBA1PjA0-ZAAA-A1ADAAASA1CpAACYA1KRA1FVAAAWA1HTAADcA1JfAADKAABYA1MVAADaA1OfAADKAABKAAC6A1SDAAASA1WjA1VZAAA-AAAqAAC6A1ZpAADqA13BA1qDA1pjA1eVAAG4A1mRA1hTAAG6A1jZAAA-A1lfAAHyAABYA1olAACUAAEqAAC6A1wRA1vjA1uZAAA-AAEaAAC6A12lA11jA10ZAAA-AAEaAAC6AACaAAEYAAFMA2PjA2EBA2DlA1-FAADWA2ApAAEcA2CDAACUAAHKAAHGA2ODA2HFAAASA2NfA2MpA2LZAABoAAAYAAEYAAEmAAEEAAC6A32XA29FA2qlA2djA2WBAADWA2YDAAASA2cbA2bZAACMAABsAAHaA2pZA2gDAAASA2kBA2jhAAHQAABCA2obA2nhAAByAABCAAHaAABsA22bA21ZA2uBAAAgA2wDAAASA20hA2zjAAA-AACUAAECAABsA28jA27hA26ZAAA-AABsAAEIAAHsA3pBA3QlA3PZA3GbA3DhAAByA3FjAACMAABCA3MDA3JhAAF-A3LjAACUAABCA3OpAAEcAAAwAABsA3cbA3bZA3UDAAAqA3WfAAD4A3ahA3ZjAAA-AAD8AAHqAABsA3ohA3njA3mpA3hfAABWA3lDA3kZAAA-AABsAACAAAESAAHsAAEIA31fA30pA3zVA3ulAAEcA3wbAAD4A3yhAABWAAEIAACuAAGGAAAOAAB4BFtJA_mHA6PhA38jAABCA5glA4fbA4OFA4BDAACCA4DZAACmA4LdA4GXAAByA4IpAAESA4KfAACwAABoA4NBAAAQAAEAA4adA4RnAAC4A4TVAAC0A4VfAACwA4ZBA4YDAAECAAC8AACWA4cZAACmA4epAAGQAAB-A4tFA4iBAAAQA4kDAACCA4snA4rdA4oXAADAA4qZAAEwAAAqAAE6AAFIA5VfA5UdA4xXAAA0A49VA40ZAACgA42pAAGQA46DA45BAAECAACYA48nAAGaAAEUA5LnA5AZAACgA5CpAAFgA5KBA5FDAAECA5JRA5ITAADwAAACAAAoAACYA5TBA5ODAAECA5SRA5RpAAGQAAEUAAAoAACeAAE6A5fDA5YBAAECA5enA5dZA5cdAAEwAAE6AAEKAACWAACAA6OnA5jpAAFgA57dA5mZAAEwA5yFA5pXAADAA5rVAAGaA5xbA5wRA5vTAABSAAGyAAEqAACMA56BA55DA52XAADAA54bAAHMAACMAACaAACYA6NZA6EFA6DbA6ABAAAQA6CDAABcAACUAAESA6MbA6HVAAGaA6LBA6KDAAAqAACaAACYAAESAAB2AAE8A7nXA6SfAAD6A7AFA6rbA6WDAABOA6YBAAAQA6ijA6fdA6clAAHwA6enAACQAAE8A6hZAAAYAAEAA6kZAAAYA6qdA6plA6onAAC4AAFIAACUAAEAA6_dA6uBAAAQA6yjA6xnAACQAAE4A60ZAAAYA6-DA69lA64VAABIA68RA67pAACaAABoAABKAACMAAAqAAE6A7WDA7HbA7EBAAEEA7GZAAAYAAEKA7VdA7UnA7LjAACQA7RBA7OlAAHkA7QZAAAYAACMA7TZAAAYAAEKAAE4AAE6A7mnA7ldA7ajAACQA7kbA7dVAABIA7flAAC4A7jRA7iTAABSAAACAAAoAACAAACyAAC8A-jdA9wbA8tZA8AFA7tBAAAQA7vDAABcA71jA7ylAACMA70nAAB8AAE8A7_lA78RA75VAACkA77nAAC4AAFIA7-nAAC4AAFIAACUA8alA8DjAACMA8PRA8GVAACkA8InAAC4A8OBA8LDAAAqA8NfAACgAAC8AACeA8RnAAC4A8XDA8UBAAAqA8WVAADOAACeA8ZVAADOAAAoA8snA8djAAB8A8fVAADOA8nDA8iBAAAqA8mRA8lTAABSAADSAADQA8rRA8qTAABSAAACAAAoAAE8A9JlA9IjA83FA8yDAABwA80BAAAQA82nAAC4AAFQA85nAAC4A8_RA88fAAFoA8-pAAESAABWA9FDA9CBAACUA9EfAAFoAAEKA9HfAAFoAAC8AAA-A9lDA9cFA9RRA9OfAACAA9QpAAAwAABWA9bnA9ajA9VBAAAQA9XVAABeA9ZpAAAwAAEqAAA-AAE8A9kjA9jnA9gfAAGOA9iBAAHOAAEKAAE8AAA-A9pFA9oBAAAQAAF-A9vnA9ufA9tjAAGOAAA-AAGgAAE8A-inA-LZA90fAACgA92VAADOA-KlA-DDA96BAAFEA-CpA99jAAB8A-BRA-ATAADwAAA8AABKAABWA-JFA-GBAAAQA-IjAAB8AAFCAACAAAByA-hjA-OfAAGOA-YFA-XlA-SVAAGMA-UDAABwA-WBAAAQAAAqAAByA-gDA-bVAAGMA-fBA-elAACUAAByAAEKAACAAAA-AAFKA_llA_knA-7jA-ofAAGOA-yFA-rDAABwA-tBAAAQA-xbA-wZAACMAAEAAAE6A-6DA-1BAACUA-5ZA-4bAACMAAE6AAAsAACyA_DFA_ADA-_pAACaAADqA_CBAAAQAAD-A_dBA_cpA_bbA_QRA_JVAAEqA_PZA_MDAAAqA_OTAADwAAACAAA-A_UDA_TZAAAqAAA-A_aTA_ZZA_YfAACgAACyAAA-AAGUAAE6AADqA_jZA_iDA_hfAACgAADKAAD-AAA-AADAAAEGBEMnBB3dBAUjA_rZAAB8A_9lA_ubAAC4A_0FA_xDAABwA_zBAAAQAAAqA_2fAAGOA_4VAAGMA_8RA_7TAADwAAA8AABKBAThBAAXAADABACfAAGOBASTBARbBAMBBAHFAAAQBAJRAABSBALVAAGMAABgBAOVAAGMBAQRAABSAABgAAAcAABaAABGBBOlBAXbAAC4BBJZBAuFBAbBAAAQBApDBAefAACcBAgVAADOBAoXBAjhAADABAnRBAmTAADwAAA8AABKAAAcBAtXBAshAADAAADmAAAcBBGDBAxBAAFEBBFXBBEpBA1hAADABA9RBA4VAADOBA6TAADwBA8fAACgAAA8BA_fAACgBBDTBBCVAADOAABKAAA8AACYAAAcBBIfAACgAACABBNhBBMXAADAAAAcAAGWBByZBBbFBBSBAAAQBBaDBBVbAABcBBZXBBYhAADAAABGAAAcAACUBBxhBBeVAADOBBqRBBlTBBiXAADABBkbAABSAAAcBBnXAADABBpfAACgAABaBBwDBBtXAADABBvfAACgAABgAAAoAABGBB2hBB1XAADAAAG0AABGBDNlBCaFBCDDBB8jAABwBCCbBB_ZAABcBCBpAACaAAB-AAE6BCLjBCGBAAAQBCKbBCJZAACMAAEAAAE6BCZXBCUZBCTbBCQBAAAQBCShAAByAADmAAE6BCYhBCXbAAByAAE6AAB0AAB4BDMbBCljBCefAAFoBCkDBChBAACUBCjZAACMAAAsAACyBC9ZBC8XBC1DBCqBAAAqBCwRBCtfAACgBCvhAAByAADMBCyhAAByBC0fAACgAADMBC5RBC4fAACgAACyBC7fAACgAACyAAB4BDDBBDCXBDBhAAByAAB0AAB4BDLpBDKXBDJfBDIhAABWAAB0AAAsAAB4AAAuAAE6BELbBDujBDfFBDSBAAAQBDeXBDXDBDWhAABmAABGBDdZBDafAACgBDchAAA-AABGAAEAAAB4BDhfAAGOBDtDBDsXBDnZBDmhAAA-AABGBDrBBDqhAAFCAABGAAAsAAB4AACyBEKZBD1FBDyDAABcBD0BAAAQAACUBD9DBD4BAAAqBD8VBD7fAACgAADIAADGBEJhBECVBEBfAACgAACyBEIBBEHXBEGfAACgAACyAAB4AACUAABGAAB2AAE6BFslBFTbBEmFBEbDBESZAABcBEUjAABwBEadBEXpAAAwBEZfAACAAABoAAB8BEdBAAAQBEljBEgZAACMBEkXBEjhAAByAAFMAAFOAAFIBE-DBEvZBEqjAACMBEsBAAAqBEufAACgAACWBE3jBE0XBEzhAAByAAFMBE2fAAFoAAEmBE9dBE8XBE7hAAByAAFMAAFSAAB8BFSfBFRhBFCjAAFoBFEXAAByBFQdBFJVBFIZAACgAAFSBFPBBFORBFNTAABSAAACAAAoAACeAAB4AAFMAAC8BFrXBFqhBFpfBFodBFfFBFaDAABABFcBAAAQBFeZAACgAAAqBFhpAABWBFnDBFkBAAGYBFmjAAGKAACYAAEUAAE6AAE4AAFMAAAcAAE8BKjdBIQnBHtHBGyhBFzpAAFgBGdlBF2bAAC4BGOFBF_fBF6DAACCBF-BBF9ZAAAsAAAiAAAABGNZBGCVAAGaBGEDAACCBGMTBGLBBGIXAAAaBGKRAADwAABKAAAAAAA8AAAiBGWBBGVZBGSDAAFEBGUjAAB8AACsAAAiBGcTBGbZBGajAAB8AACYAAAiAAEWBGxjBGgZAAB8BGoBBGjFAADeBGnDBGmbAAHOAAAiAACaBGwTBGrVAAGaBGvRBGubAABSAAAiAAEqAAGyAACOBHEbBG1lAAC4BHDjBG4ZAAB8BHCXBG7fAAA0BHBTBG-VAABIBHARAABSAABqAABYAAGwAACOBHsZBHHjAAB8BHZBBHOFBHLfAAAsBHNXAAAaAAGeBHYXBHRfAAA0BHXDBHWTBHVlAAFEAACOAAA8AACAAAGeBHrDBHmFBHllBHefAACcBHkTBHhRAADwBHjVAADyAABKAAA8AACOBHqfBHpXAAA0AAGeAAF4AAAAAAAiBIBbBHwlAAC4BIAjBH5BBH0ZAAB8BH4hBH3XAADAAAAYAABGBH_hBH8XAADABH-ZAAB8AAAYAABGAACOBIPZBIEjAAB8BIKBBIJhBIIXAADAAAAcAABCBIOhBINXAADAAAAcAABCAAAiBJwHBJBFBI0bBIzlBIiDBIXhAACCBIhjBIaBAACUBIcpAAAwBIeXAABOBIgfAACAAABWAAC6BIyBBIxjBImZAACMBIofAAEMBIqVAAEQBIwRBIthAADeBIvXAAEyAAGqAABqAAC6AAAAAAE8BJAfBI3XAAA0BI_ZBI6BAAAsBI-jBI9hAAG-AAFKAAC6AAAiAAE4BJhDBJgjBJPZBJOlBJHbAACMBJNfBJKhAAG-BJMXAAA0AAFKAAE4AAE8BJZfBJSXAAA0BJYlBJXbBJWhAACwAAGqAAAiAAE8BJfbBJeBBJdlAACUAAE8AAEKAAAiAAC6BJvBBJufBJtpBJmXAAA0BJsjBJpZAABoBJrhAAGQAAGqAAC6AAEUAAC8AAAABKijBKhlBKQbBKJFBJ-BBJ3ZAACMBJ5fAAEMBJ9XBJ8hAAByAAFMAAAYBKIDBKBpAAAwBKDfAACABKHXBKGhAAByAAFMAAEmAAAABKLpAAESBKPBBKODAACUAAEUAAEYBKgfBKfZBKYFBKVBAAAsBKXDAABEAAAABKapAABoBKeDBKdBAACUAAEYAAEUAAAiAAE4AAE8AAC6BMvbBMuZBLZFBK8jBKplAACMBK3HBKwhBKtBAADeBKvDAABUAAAABK2XBKzBAAAaBK1DAABOAAAAAAEGBK7XBK6hAAA-AABGAAB4BLOHBLFDBLElBLBhAACCBLDXAABOAAD0AACOBLNBBLKhBLJlAADuAACOBLMXAAAaAAD0AAAABLYXBLXlBLUDBLThAAByAABCBLWhAAByAABCAACOAAB4BMJBBLcDAAAqBMEnBLvHBLmhBLhpAAFgBLllBLkjAACMAACsAACaBLqXBLpfAAD6AACyBLulBLtjAACMAAD0AAEGBMDXBL8lBLzhAAByBL7pBL4RBL3jAACMAABCBL6jAACMAABCAADEBMCpBMBfBMAhAABWAABGAACyAACaAAB4BMIlBMHjAACMAAC6AAE8BMbjBMQHBMPpBMOfAABoAAAOAAGGBMaXBMThAAA-BMZpBMYVBMXfAABoAAAOAACuAAGGAAB4BMtDBMsVBMrpBMqfBMlhBMiHAAGQBMkXAABWAAB4BMpXBMoHAAD6AABCAAD0AAAOAACYAACuAAAAAABsAAE6B1uNBhrLBT2JBPBdBM2bAAE6BM4ZAABsBOOFBNfBBNOjBM9DAAAABM_VAACuBNBpAACYBNDfAAAOBNJhBNGXAAD0BNIHAABCAAD6BNNHBNMXAAB4AABWAAGQBNaHBNRXAAB4BNZhBNUpAAGGBNWVAACuBNYfAAAOAABoAAA-BNcpAAGGBNefAAAOAABoBONDBNmnBNjlAAE8BNljAAC6AACMBN8HBNpXAAB4BNxlBNspAACaBNufAACyBNwhAABGAABWBN7hBN0pAADEBN4RBN3jAABCAACMBN6jAABCAACMAAByBOGhBODXBOAlAAEGBOCjAAD0AACMBOFfAACyAAD6BOMpBOJlAACaBOLjAACsAACMAAFgAAAqBOsjBObHBOSXAAB4BOUlAACOBOYDBOXhAABCAAByBOahAABCAAByBOlDBOeBAAAABOihBOhXAAD0AAAaBOklAACOAADuBOnlAACOBOrhBOqXAAD0AABOAACCBPAlBOzHBOwXAAB4BOyhAABGAAA-BO7hBO2XAAEGBO6BBO5DAAAAAABOAAAaBO_BBO-DAAAAAABUAADeAACMBRVnBP2HBPFjAAC6BPHlAAE8BPZbBPKfAAE4BPMZAAAiBPUFBPTpBPQDAAEUBPSBAAEYAACUAABoBPYBBPXDAAAAAABEAAAsBPhFBPgpBPdBAAEYBPfDAAEUAACUAAESBPtBBPkDAAAABPspBPrfBPoXAAEmBPqhAAFMAAByAACAAAAwBP1ZBP0fBPxXAAAYBPzhAAFMAAByAAEMAACMBQmFBQHDBP6BAAAABP8fAAC8BP-pAAEUBQGXBQBjAAC6BQFZBQEhAAGqAAGQAABoAAA0BQJjAAC6BQbZBQSfBQNbAAAiBQPBAAEKBQRlAAE8AACUBQaXBQVlAAE8BQXbAAAiBQZhAAGqAACwAAA0BQdlAAE8BQlbBQgfAAE4BQkhBQjXAAFKAAA0AAG-AACMBQ0bBQpfAAE4BQzXBQsZAAAiBQyBBQvjAAC6BQxhAAFKAAG-AAAsAAA0BQ2lAAE8BRIDBQ5BAAAABQ7jAAC6BRHZBRGfBRFVBRARAABqBREhBRDXAAGqAAEyAADeAAEQAAEMAACMBRUhBRLjAAC6BRTBBRSpBRRXBRQfAABWAACAAABOAAAwAACUAACCBR5HBRmbBRZZAAAiBRljBRgBBRdhAABCBRfXAAAcAADABRihAABCBRkXAAAcAADAAAB8BR4lBRpjAACOBRxBBRshAABGBRwXBRvZAAAYAAB8AADABR3ZBR0hAABGBR2XAAAYAADAAAB8AAC4BS1hBSkbBR9ZAAAiBSjjBSSBBSBDAAAABSHFBSEfAAF4BSGXAAGeAAA0BSJlAACOBSRfBSMTAAA8BSQRBSPVAABKAADyAADwAACcBSeFBSVXAAGeBSdfBSYDAACABSaTAAA8BSclAACOAAFEAAA0BSifBShXAAGeAAAaAAAsAAB8BS0lBSnjAACOBSzZBSqXAAGwBSyfBStTAABYBSxVBSwRAABqAABSAABIAAA0AAB8AAC4BT1pBTMlBS5jAACOBTLZBTEBBS9TAAGyBTDVBTARAAEqBTCbAAAiAABSAAGaBTKFBTHDAACaBTJbAAAiAAHOAADeAAB8BT0bBTdFBTWBBTRTAAEWBTTZAAAiBTVjAACYAAB8BTYZAAAiBTcDBTbjAACsAAB8AAFEBTtfBTgZAAAiBTsVBTrDBTkTAAA8BTmBAAAABTqXBTpRAABKAADwAAAaAACCAAGaBTzDBTwBAAAABTyZAAAiAAAsAACCAAC4AAFgBZ-HBVZnBT6lAAE8BUUbBT9XAAAcBT_hAAFMBUBfAAE4BUDdAAE6BUNFBUMpBUHDAAEUBULBBUKjAACYAAGKAAGYAABWBUTDBUSBBURZAAAqAACgAAAQAABABVCFBUrDBUYfAAC8BUahAAFMBUqjBUpXBUedAAB4BUmVBUhBAACeBUjRAAAoBUlTAAACAABSBUoZAAFSAACgAAByAAFoBU7ZBU0jBUvdAAB8BUxXAAFSBUzhAAFMAAByBU4XBU3fAAEmAAFoBU6hAAFMAAByBVBjBVABBU_fAACWAACgAAAqAACMBVODBVNBBVGjAAFIBVMZBVJXAAFOBVLhAAFMAAByAACMAAAQBVYZBVXjBVSdAAB8BVWpBVVfAABoAACAAAAwAABwAABcBXvdBWalBVdbAAE6BV7jBVgZAAB2BV2FBVvDBVkhAABGBVsVBVnBAACUBVpXAAB4BVrfAACyAACgBVufAACyAACgBV1BBVyVAADGBV0fAADIAACgAAAqBV6DBV5BAACUAAAQAABcBWLFBWKfBV_DAACyBWBXAAB4BWHZBWEBAAAsBWGhAABGAAFCBWJhAABGAAA-AAGOBWZBBWOXAAB4BWWDBWRZAAEABWVfBWUhAABGAAA-AACgBWYhAABGAABmAAAQBXOFBWdbAAE6BXFjBWuZBWpBBWipAAAuBWkXAAB4BWmfAAAsBWohAAB0AABWBWrXAAB4BWthAAB0AAByBWwXAAB4BW4DBW1RBW0fAACyAACgBW3fAACyAACgBXEBBW_RBW-hBW9fAADMAACgAAByBXDfBXChAADMAAByAACgAAAqBXNfBXIDAACyBXMBBXLZAAAsAACMAACUAAFoBXmDBXfjBXSXAAB4BXYZBXVhAAB0BXXbAAE6AAByBXabAAE6BXeBBXdhAADmAAByAAAQBXlBBXibAAE6BXkZAAEAAACMAAAQBXujBXpbAAE6BXtZBXspAAB-AACaAABcAABwBZTjBYalBX3ZBX0hAABGBX2XAAG0AADABYPFBX6hAABGBYOVBYDRBX-DAAAoBYCXBYBfAABgAACgAADABYJTBYIXBYHfAABaAACgAADABYNXBYMbAAAcAABSAADAAADOBYZBBYSDAACUBYYbBYVXAAAcBYXhAABGAADAAABcAAAQBZSbBYhZBYehAAGWBYgXAAAcAADABY9FBYmDBYlfAACAAACgBY8BBYpXAAAcBYrpAACYBY7hBY0RBYzfBYwTAAA8BYyVAABKAADOAACgBY6VBY5TBY4fAAA8AACgAADwAADOAADAAAFEBZRBBZEDBZBXAAAcBZDhAADmAADABZQfBZPVBZIXAAAcBZOhBZLRAABKBZNTAAA8AADwAADAAADOAACcAAAQAAC4BZ9ZBZslBZXhAABGBZrXBZqfBZbTAABaBZdbAAAcBZjBBZiVBZhRAABgAABSAAGMBZpFBZoRBZnVAABgAAGMAABSAAAQAAGOAADABZ8bBZ3FBZ2fBZ1VBZyRAABKBZ0TAAA8AADwAAGMAAGOBZ7DBZ6BAAAqAAAQAABwAAC4AAB8BfWhBd_XBbEdBaDlAAEGBaFnAADABavjBaoFBaPBBaKZAAA-BaMDAAD-BaOfAADKAACgBaRpAADqBaTbAAE6BafRBacDBaXTAAGUBaZZAAA-BabfAACyAACgBaeZAAA-AAAqBanVBaiZAAA-BamDBalTAAACAADwAAAqAAEqBasDBarBAAD-AAAQBaupAADqAACaBbDfBa6FBazDAACyBa5BBa2ZAAAsBa4bAAE6AACMAACUBbCDBbBBBa-bAAE6BbAZAAEAAACMAAAQAABwAAGOBb4bBbHnAAFKBbfZBbKjAAA-BbefBbVFBbODAACABbUVBbRBAAEKBbTlAAByAACUAAGMBbXlAAByBbdVBbcDBbbBAAAqAAAQAABwAAGMAAGOBb3fBb2VBbjlAAByBbrDBbmFAACABbqBBbpjAAFCAAB8AAAQBb1BBbupAABWBb0jBbxRAABKBbzTAAA8AADwAAB8AAFEAADOAACgBc8ZBchlBcGDBcDFBb-nAAE8BcAfAAGgBcCjAAA-AAGOBcFBAAF-AAAQBcQFBcJjAAA-BcLnAAE8BcPfBcOBAAEKAAHOAAGOBccRBcTnAAE8BcVjAAA-BcbBBcaVBcZpAAEqAAAwAABeAAAQBcgfBcfpAABWAAAwAACABcjjAAA-Bc1FBc0nBcvRBcqDBcpfAAC8AAFoBcuBBctfAAEKAAFoAACUBczfBcypAABWAAESAAFoAAC4Bc7DBc6BBc5nAAFQAAC4AAAQAABwBdqFBdRlBdAnAAE8BdQjBdPVBdIDBdFRAAAoBdHTAAACAABSBdOBBdLRAADQBdNTAADSAABSAAAqAADOAAB8BdpjBdeRBddnBdYDBdXVAAAoAADOBdcBBdbVAACeAADOAAAqAAC4BdoVBdnnBdiBAACeBdmDBdlfAAC8AACgAAAqAAC4AACkAACMBd-BBd9DBd4jBdvlAACUBdzRBdynAAFIAAC4Bd3VBd2nAAFIAAC4AACkBd8lBd7nAAE8AAB8AACMAABcAAAQBfVfBeoFBeTDBeEnAAC8BeGdAACyBeSjBeJbAACABeRVBeQlBeNRAAAoBePTAAACAABSAAC4AABIAACQBejbBeWdAAE6BeYnAAE4BeijBedBBecZAAEKAAAYBehlBegZAACMAAAYAAHkAACQBenBBemZAAEKAAAYAAEEBe-bBerdAAE6Be9BBe6jBe5ZBewDAAAqBeylAACMBe4VBe1RAABKBe3pAABoAACaAABIAAAYBe8nAAE4AACQAAAQBfUDBfTBBfKjBfJZBfEdAAEABfGlAACUBfInAAFIAAC4AAAYBfOdBfNZAAEAAAAYBfSlBfRnAAE8AACQAAHwAAAQAABOAAD6BhqjBgHlBfanAAE8BgGpBfvdBfeZAAB2BfoFBfhbAAESBfnVBfkBAACYBfmDAACaAAAqAAGaBfqbAAESBfuBBftDAACUAABcAAAQBgFZBf6FBfzBAACYBf1DAACaBf5XBf4bAACMAAHMAADABgEXBgDVBf-bAACMBgARAAEqBgCTAAGyAABSAAGaAADAAAEwAAFgBhJbBg8FBgVfBgMDAACABgUBBgPnAACWBgRZAAEKBgTdAAE6AAEwAAECBgXdAAE6Bg7XBgwVBgjnBgcBAACeBgiDBgfRAAAoBghpAAEUAAGQAAECBgvZBgupBgnBAACYBgtDBgqRAAAoBgsTAAACAADwAAECAAFgAACgBg6ZBg5pBg2DBg1nAAEUAAGaBg4BAACYAAECAAGQAACgAAA0BhIBBhHDBhAnAAFIBhCdAAE6BhGXBhFZAAAqAAEwAADAAACCAAAQBhbFBhQdBhPZBhOpAAB-AAGQAACmBhanBhZVBhYfBhVBAACWBhXDAAC8AAECAACwAAC0AAC4BhpDBhoZBhhdBhgBAAEAAAAQBhnXBhmpBhlfAABoAACwAAESAAByAACmAACCAABCBt9JBn6HBjVdBhwXAAB4BiqFBh_BBh0fAAAOBh2pAAGGBh4VAACuBh-lBh9bBh8hAAEIAABWAAD4AAEcBiZlBiObBiDhAAEIBiFjAAHsBiHpAAESBiNfBiKDAACABiMZAABsAAA-AABWBiQZAABsBiYDBiXfBiUhAAHqBiWjAAD8AAA-AAD4AAAqBibZAABsBilbBigDBifpAAAwAAEcBikhBijjAABCAACUAAF-BiphBiojAABCAACMAAByBi-lBizbBiujAAHsBiwhAAEIBiyZAABsAAA-Bi1ZAABsBi9BBi8DBi5hAAECBi7jAACUAAA-AAASAAAgBjMjBjBZAABsBjLDBjIBBjFbAAHaBjHhAABCAAByBjKhAABCAAHQAAASBjUBBjTDBjQbAAHaBjSZAABsAACMAAASAADWBmXbBkwnBjvXBjajAAC6BjmBBjdDAAEEBjlFBjgfAAEmBjipAAEYBjkZAAAYAABoAAASBjolAAHGBjuFBjtpBjsDAAHKAACUAAEcAADWBjxhAAFMBkTFBkSpBj1BAAEYBkDDBj-RBj5lAACaBj7jAAC6Bj9ZAAEaAAA-BkAjAAC6BkCZAAEaAAA-BkFjAAC6BkRVBkKRBkJlAAEqAACUBkQTBkPZBkOfAABYAAHyAAA-AAG6AAG4AADqBkbBBkaDBkXjAAC6BkZZAAAqAAA-AAASBkdjAAC6BkvZBkuDBktpBkmRBklVBkkfAABKAADKAADaBksVBkrTBkqfAABYAADKAADcAAAWAACYAAASAAA-BlWlBk3ZBk0hAACmBk2XAAAYAADABlVjBlCBBk_FBk8hAABCBk-XAAHwAADABlBDAACUAAASBlIFBlFhAABCBlHXAAHwAADABlUVBlTfBlMXAAHwBlSpBlPRAABKBlRTAABkAAFqAAAuAAAsAAFYAAB8BlyFBlxfBlkBBlbTAAAGBldZAAEKBljpBlgXAAFwBlihAAHeAADAAAEcBlmDAACABlwZBlpXAAAYBlvVBlupBltjAABoAACUAAEcAAEeAAFEAAEgBmWDBmDBBl4TBl3fAAFyAAEgBmCRBl7XAAEEBmBhBl-ZAAAqBmAjAABCAAB8AADAAADwBmVjBmKZBmJfBmIpAABoAAEcAAEgBmUfBmTpBmOTAABkBmSRBmRVAABKAAEeAADwAAAuAAAsAADWAAASBn5fBn4pBnFFBmqBBmdnAAEYBmfTAAAGBmplBmihAAHeBmoRBmljAACYBmnXAAFwAADAAABSAAC4Bm8nBmtXAAEmBm3DBmwlAACaBm0TBmzhAABiAAByBm2hAAFMAAByBm5jAAC6Bm7hAAFMAAFCBnElBm_DAACaBnDZBnCjAABoAAHOAAAqAAC4BnVjBnInAAC6BnUVBnLTAABkBnNZAABoBnTBBnSlBnRDAACUAAASAAC4AAAgAAEiBn3VBnuZBnZXAAAYBnlhBncTAABYBnilBnhDBngRAAEqAABSAAASBnknAAFMAAC4BntBBnslBnpRAAEqBnrTAABYAABSAAByAAFGBn2BBn1nBnyhAAFMBn0XAAEmAAA-AAB8AAAgAAEiAAAmAAAkBpydBo3FBoMBBn_fAAAOBoBpAAGGBoDVAACuBoLhBoKXBoJlBoIbAAByAAD4AAEcAAD6AAGQBoolBobbBoQpAAESBoahBoTXAAByBoZfBoWDAACABoYZAABsAAFOAAD6AAGQBonfBokDBohhBogXAABAAAAcBojpAACaAAGQBomZAABsAAAqAAD4Bo2hBotXBospAADqAAEcBovZAABsBo1bBo0DBozfAACAAAD6AAFOAAAcAABGBphhBpOXBo7jAAD0BpFlBo-bAAByBpEDBpBBAAHoBpDZAABsAAAgAAASBpNBBpMDBpJbAAHaBpLZAABsAACMAAASAADWBpgbBpXlBpSZAABsBpWBBpVDAAHaAAASAAAaBpfDBpaBAAHaBpejBpdZAABsAAAaAADWAAASAAAcBpxlBpobBpljAAHsBpnpAAESAAGQBpwDBprZAABsBpvjBpuBAACUAAAgAAGWAAASAABGBtSbBr9XBqyhBp_ZBp4lAAByBp6nAAGqBp-fBp9pAABWAAEcAAEgBqdBBqODBqDnAAHIBqFlAAByBqNfBqITAAFyBqMRBqLjAAFCAAB8AADwAAEgBqcFBqXpBqSjAACYBqUTAAEWBqWnAAEYAAB8BqbjBqalAAByAAEcAAB-AAASBqtFBqglAAByBqspBqnDBqkfAABWBqmnAAHSAAEgBqrnBqqjAAC6AACUAAFEAAEcBqxfBqwpAABWAAAuAAAsBr8pBrZFBrIBBq3jAACYBq5TAAEWBrFRBrCVBq9DAAAoBq_ZAADsBrBfAABKAAG-BrEnAAEYAAGaBrHnAAEYAAFaBrMDBrLlAACaAABGBrYjBrXlBrQZAACMBrWVBrTRAAEqBrVTAABkAAFsAAFuAABGAADmBr7DBrojBrnlBreBAACUBrgZAACMBrmVBrjRAAEqBrlTAABkAAFqAAFYAABGBr6BBrxRBruVBrtlAAEqAABGBrwZAAAqAAF2Br5VBr0ZAAAqBr4TBr3fAAFyAAG-AAF0AAAWAADeAAASAAGQBtRfBsqFBsVBBsOpBsDTAAAGBsFnAAEYBsNlBsIjAACYBsMRBsLVAABKAABIAADYAACEBsUlBsRjAAE2BsTZAAEKAAB-AACGBsXDAACABspZBsejBsbpAABoBsdlAACMAACGBsohBsnlBsmVBsjRAABKBslTAABYAADYAABIAACUAADmAAFOBtQDBs9BBs0lBsvjAACUBsxZAAAqBsznAAGIAAB8Bs8nBs7pBs4jAAC6Bs6ZAAAqAAG0AACGAACEBtPZBtEjBtBpAABoBtDlAACMAACGBtOhBtNVBtMlBtJRAABKBtLTAABYAADYAADWAABIAADeAAAaAAASAAA0Bt8XBtZhBtYfBtXpAABWAAAmAAAkBt7lBt6pBt5VBtqFBthBBtgnAAEYAAGmBtjDAACaBtpjBtofBtnZAABoAAAqAAAkAADmBt4fBtvjBtunAAC6AAGmBt3ZBt2BBtzRAAEqBt1TAABYAABSAADeAAGWAAAkAAEiAAAmAABGAAAcByrHBxebBwRlBvAdBuDnAAC4BulFBuODBuHfAACABuJpAAAwBuNjBuMZAACMAACgAAGOBuWjBuVBBuSfAAEMBuUZAACMAACgAAAABukfBujVBuiBBubZAAAsBudXAAB4BufRAABKBuhhAAEIAAA-AAAAAAGMAAGOButjBuoZAACMBusBBurDAACUAAASAAAQBu_fBu-VBuxpAAESBu9DBu8BBu1XAAB4Bu3RAABKBu5ZAAAqBu7hAAEIAAA-AAAQAAASAAGMAAGOBwAFBvfnBvQfBvFDAACABvHXAAEmBvPBBvKjAACWBvMhAAEoBvOZAAEKAAA-AAAABveZBvTXAAHGBvZDBvWpAACaBvYhAAFMAABWBvbhAAFMBvdjAACMAAGKAACgBvtjBviZAACMBvsVBvnDBvmfAACAAACgBvrBBvqfAAE2AACgAAAAAADOBv_fBv-VBvxDAACABv9ZBv0RAABKBv4XBv3TAABaAACiBv8hBv7BAAEKAAAAAADAAAB8AAGMAAGOBwQBBwPDBwEZAAAqBwGjAACUBwOnBwNfBwKXAAEmBwMhAAEoAAA-AACgAAB8AAASAAAQBxBFBwonBwnjBwgZBwbBBwYdAAB8BwapAACYAAEcBwfpBweDAAHEAAAAAAEcBwmfBwjDAACABwlBAACWAAAAAACgAACOBxAVBw_fBw4dBwtDAABeBw3BBwwZAAAsBwyXAAB4Bw2jBw1hAADMAAGwAACOAAAABw-ZBw7DAACABw9BAAEKAAAAAACIAAEgAAEeBxdDBxcBBxbjBxGZAAAqBxMnBxJdAAHOBxLfAAFAAACgBxadBxZfBxQXAAB4BxURBxThAAHYAAGwBxYVBxXhAAHYAAGwAAAWAACgAACIAACOAAAQAAASByqfBypZByQdBx5jBxuFBxlBAAAsBxnXAAB4BxppAABoBxtlBxsDAABEAAAAAAEcBxwXAAB4BxypAABoBx4DBx3lBx2BAACUAAAQAAEcAAASByFFBx8BAAAsByElByDDByAXAAB4ByChAAHqAAGeAAAAAACOByPlByIXAAB4ByODByNBByMhAAGAAAGeAAAQAAASAACOByUjByTpAABoAAAmByolByfFByenByZDAACcBybXAAEmBydhAAFMAAGeAAGkBynDBymnByjXAAEmBylhAAFMAAGeAAGkAAASAACOAAAiAAD4B0llBzibBzPFBzEfByxDAACABzDBBy0jAAE2By8dBy3ZAAAsBy7hBy6XAAByAAAYAABCBzChBy_XAAByBzBZAAEKAAAYAABCAAAABzOXBzHhAAByBzNjBzMpBzLZAACMAACgAAGQAABCAAD6BzhBBzgDBzTjAACUBzVZAAAqBzbdBzahBzZXAAByAAAYAABCBzfXBzehAAByAABCAAAYAAASAAAQB0kXB0jZB0GFBzzdBzuhBztfBzqBAAAsBzsDAABAAAAAAAD4BzyjBzxpAAB-AAGQAABCB0FfBz8hBz3DAAGgBz5jAAA-Bz7BAAEKAAAAB0EnB0DpB0ADAACaB0CBAAEKAAAAAAAmAAGmAAAkB0iDB0LhB0KBAAF-AAAQB0hBB0QdB0PjAACUAABCB0gnB0ZRB0YpB0XfB0WjAABoAABCAAAkAAAmB0fVB0efB0djAACUAABCAAAkAAAWAAGmAAAQAAASAAAiAAAcB1thB1EXB1DjB0qZAAA-B06dB0zFB0yfB0vBAADKB0xpAABWAAEcAACgB05DB04BB03bAAFCAAAiAAAQAAASB1CbB1BVB1AfB0_pAABWAACKAACgAADOAAAiAACOB1sjB1XdB1WZB1PFB1OfB1LBAAAsB1NpAABoAAEcAAD6B1VDB1UfB1TpAABoAAEcAAD6AAASAAAYB1rbB1qVB1pfB1kBB1fFB1eZAAEKAAAYB1jpB1iZAABoAAAYAACGB1oDB1nFAACAAAAQAAAAAAA0AABIAAAcAACOAABGCROdCMXnB_EFB8HfB3gBB11jAACWB13ZAAAsB2rlB16DAACcB18bAAC4B2YhB1_XAADAB2LLB2CHAABGB2KJB2FVAAGEB2JTB2IRAADwAAEuAAAEAAAYB2XJB2WHB2TTB2QRAADwB2SVAAHWAAAWB2VVAAHWAAAEAAAcAAAiB2gHB2fXB2cLAACEB2eJAAFwAAAiAAA-B2qLB2pJB2kVAAGEB2oTB2nRAADwAAH0AAAEAABCAAGWB3fbB2-LB2vDAACAB23hB2yXAADAB20JAAF4B22HAAGmAAAYB27HB26XAAAcAAA-B29JAAF4AABCB3epB3JhB3CXAABWB3EDAAAwB3IJB3HHAAHeAAG0AACOB3TRB3MDAAAwB3SHB3RJB3QXAAFwAAA-AACOAABGB3dVB3WDAAAwB3cHB3bJB3aXAAFwAAA-AACOAABGAAAWAAEcAACMB6MDB3jlAACcB5tpB3mbAAAwB4ajB3pZAABoB3_LB3sJAACoB3yhB3vXAABWB3xHAADEAAAYB34RB31TAAA2B33VAAAoAAAEB3-HB39VB38XAAC-AAByAACkAACmB4HXB4ChAABWB4GHB4FJAACQAAAiAABGB4RRB4QHB4LTAAA2B4PJB4OVAAAoAAAEAAAiAAAcB4ZHB4YJB4XTB4WhAABCAAByAAGUAAAiAAAcB5AhB4dXAABWB4tLB4gHAADEB4mRB4jTAAA2B4lVAAAoAAAEB4sJB4rVB4qZAAEsAACMAAEuAAHwB43RB42HB4xTAAA2B41JB40VAAAoAAAEAACOAAAcB4_JB4-HB49TB48ZAAEwAACMAAGUAAAcAACOB5aLB5HRB5ETAAA2B5GVAAAoAAAEB5RVB5QXB5LHAAC-B5PJB5OZAAEsAACMAABCAAByB5ZHB5YZB5XJB5WXAAAYAAByAAHuAACMAAE-B5sHB5jRB5iJB5fTAAA2B5hVAAAoAAAEAACOB5rJB5qTB5pXB5oZAAAYAACMAAByAAGUAACOAABGB6LLB6GVB5xbAABeB53HB50XAAC-B52hAADCAAByB59JB56jAACoB58ZAAEsAACMB6FhB6AXAADAB6EjB6DZAAB8AAAYAAHwAAGQB6KTB6JRAAA2AAEqAAAEAAEcB7MLB6xlB6QbAAC4B6wZB6TJAACIB6jXB6cpB6XhAABWB6ZjAABoB6bHAACEAABCB6eHAACEB6iTB6hhAADAAAGQAAAyB6ljAAB8B6vHB6qTB6phAABGAAFCB6upB6thAABGAAFCAAAyAAEEAAAqB7LjB60ZAAB8B7CXB63hAADAB69HB66JAACQB68bAAAcAAAqB7BJB7AbAAGkAAAqAAECB7KbB7JhB7GJAAGkB7IHAAGmAAAYAAF-AAAqAACUB7ylB7PbAAC4B7xZB7SjAAB8B7ihB7VXAADAB7bTB7aHB7ZJAAEwAAAAAAAcB7hJB7gRB7fHAAEwAAAcAAGUAAAAB7wHB7pTB7oJB7nXAAAYAAFCAAAAB7vJB7uRB7tXAAAYAAFCAAGUAAAAAADmAAAqB8GjB8FpB72ZAABoB7-XB75hAABWB79JB78HAACQAABGAAAAB8EJB8DHB8ChAABCAAF-AAFOAAAAAAEcAACUB_DTB9ubB8LlAAC4B8jjB8OZAAB8B8iJB8RLAAGkB8hpB8UDAAAwB8cHB8XXAACQB8ZBAACYB8bhAABCAAF-B8gXB8fhAADAAABGAAD6AAEcAACgB83hB8qLB8nHAAGmB8pXAADAAAD6B82pB8tDAAAwB8vXAADAB81JB80HB8zBAAHeAACUAAD6AACOAAEcB9lHB9UZB9DDB88RAABSB8-VAABeB9CLB9BJAAAiAAHuAAAWB9NLB9GXAAAcB9MBB9JRAABSB9LpAAAuAABWAACUB9TBB9QVAAFYB9SRAABSAAAWAACUB9kXB9XLAAAcB9jJB9ipB9bDAAAwB9hBB9eRAABSB9gVAAHUAAAWAACUAABoAACOAAA-B9tZB9spB9pDAAAwB9rBAAAuAACUAAGQAAG-B-iZB-hLB-QHB97XB90JAAAYB92hAADAB94lAACEB96jAAB8AAFoB-FhB9-JAAEwB-ARAAFaB-CjAAB8B-ElAABGAAFoB-PlB-OpB-JjAAB8B-LDAACaB-NBAAAuAAFCAABWAAByB-alB-TjAAB8B-VJAACIB-ZXB-YhAADAAABCAAD6B-cjAAB8B-ghB-fXAADAAAD6AACwAAD4B_CLB-3HB-ulB-nXAACEB-phAABGB-tjB-sJAACOAACgAAA-B-2jB-1JB-yXAACQB-0hAABCAAByAACgAACMB-7hB-6XAADAAAD6B_BlB_AjB-_JAACOAACgAAG-AACwAAD4AAAICFITCA_lB_IbAAC4CAULB_rHB_MXAACEB_YZB_PJAACIB_RjAAB8B_ThAABGB_XDB_WBAAFEAAAQAABmB_eJB_bjAACOB_dhAABGAAA-B_gRAADwB_qBB_pDB_khAABGB_ofB_njAACUAAA-AACgAABcAAAQB_5ZB_uJAACIB_4BB_xDAAFEB_3XB_0hAADAB_2jAAB8AABCAABOAAAQCAJJB_8jAACOCAEhB__XAADACADBCACDAAAAAABOAAAaCAIBCAHDAAAAAABUAADeCATXCAMhAADACASBCARjCAQDAACUAABcAABCAAAQAAAYCAqZCApDCAYBAAFECAajAAB8CAihCAdXAADACAhHCAgJAAEwAAAQAAAcCAoHCAnJCAmXAAAYAAFGAAAQAADeAAASCA-BCA9DCA8JCA1HCAwXAAHkCAyhAAECCA0jAACUAAA-CA7XCA4hAADACA6jAACUAAGWAAAcAAAiAAASAAAgCCnjCBuhCBDXAADACBFZAAB8CBZbCBQHCBJLAAGmCBPDCBMBAAHOCBOJAABCAAAQAAASCBYBCBTDAAHOCBXLCBWJAAGkAAAYAAASAAAaCBpLCBiHCBdJAABCCBhDCBgBAADmAAAQAABcCBoJCBnDCBmBAAAAAAAaAABOAAAYCBtJCBsHAABCAAAcAAAiCCSHCBxZAAB8CB9JCB0XAACQCB8bCB3LAAGkCB7DCB6BAAHOAAHQAAASAAByCCLLCCGDCCFBCCCXAADiCCEbAAHOAAByAAAQCCKbCCJXAAAcAAGoAABcCCRbCCQDCCPBAAHOAAAQAAASAAAiCCmDCCdbCCWBAAHOCCYZAAB8CCcJCCbLAAGkAABGAAAQCCfZAAB8CClLCCkJCCjBAAAAAADuAACmAABGAACCCEhBCD2DCDTbCC-LCCzHCCuZAAAqCCwXAAAcCCyhAAGmAAA-CC1ZAAAqCC7hCC4XAADACC6JAAAAAAAYCC9JAAAAAABCCDARAABSCDKhCDJJCDEXAADACDGHAAHMCDIZAAAqAAG0AACOCDSHCDRJCDOXAAEECDQZAAAqAAA-AACOAABGCDlLCDkZCDbHCDYXAAFOCDahAAFcAAByCDhhCDeXAADACDgJAAAAAAHwCDjJAAAAAABCAACMCD1ZCDuhCDpXAADACDtHCDsJAAEwAACOAAAcCD0HCDzJCDyXAAAYAAByAACOAABGAACMCEOhCENLCECbCD7HAAGmCD9XAADACEBJCEAZAAAiAAG2AABwCEEXAADACEMHCELJCEIRAAFaCEKZAAEwAACMAABwAABOAAASCEgHCEfJCEeLCEZXCEUbAAAcCEWRAADYCEYZAAAYAACMCEdbCEcZAAAiAAA-AAByAAASAABwAACCCFHLCE8HCExbCEmRAABSCEwJCEpZAAAiCEvpCEsXAAAcCEuhAAGmAAA-AACYAAAQCE7DCE6ZCE5JCE2XAAAYCE4hAAEwAAByAAAQAACMAACUCFGhCE_XAADACFFbCFEJCFDZAAAiAAAaAAAQAAEyAADeAADWCKELCHzJCGuHCFhXCFOjAACQCFQlAACECFWDCFTZAAAYCFVbAAAcAACMCFgpCFZhAADACFbbAAAcCFffCFeZAAAYAACMAAAIAAAyCF7ZCFklAACICFmjAAB8CFyDCFpBAAAACFrbAAAiCFxfCFwVCFvhAAEwAAByAAAEAAAICF6pCF1bAAAiCF5fCF4hAAEwAAByAAAIAAAyCGTDCGIjCF_BAAAACGBbAAGkCGHfCGEhAABCCGGlAACOAAByAAAICGShCGLBAAAACGRpCGOlAABGCGQbAAGmAACMAAAyAAA-CGflCGWbAAC4CGefCGdRCGahAABGCGcjAACOAAA-AABMAAAICGtfCGspCGnbCGkhAAGmCGmjAAGkAAA-CGrhCGqjAABCAACMAAByAAAyAAAICHypCHFZCGylAACICG0jAAB8CHEfCG_hCG4XAABWCG6bAAAiCG-DCG9BAAAAAAEyAABOCHDDCHCBAAAAAADeAACCAAAICHxfCHabCHJlAAC4CHThCHMXAABWCHQDCHPBAAAAAAAaCHSjAAGkAAG2CHZDCHWBAAAACHYjAAGkAADeAACCCHsXCHdhAABWCHnDCHgBAAAACHmlCHlVCHkjAACOAADeAAAEAADuCHrlCHqjAACOAABUAACCCHwDCHvBAAAAAAAaAABOAAAIAAAyCKDBCJODCIvHCIEjCH5ZAAB8CH7XAADiCIDfCH-bAAFACIAhAADmCIClAACUAAByAAAICISZCIHlAAFECIJbAAAqCIRpCIMhAAFcCIQfCIPXAAFOAAByAAAIAAAyCIufCItpCIeXCIXlAACECIZhAABWCIdVCIcbAAAcAACMAAAECImbCIhlAAC4CIlVCIkhAAGmAAA-AAAECIslCIrVCIqhAABGAAA-AAAEAACMAAAyAAAICI_ZCIyjAAB8CI-pCI1lAAFECI5XCI4hAADAAABCCI9fCI8bAAAqAAHwAAAIAAAyCJNfCJEhCJDXAADAAAAYCJMjCJHbAAFACJLpCJKlAACUAACmAAAyAABCAAAICKCfCKBpCJolCJTbAAC4CJdXCJWhAABWCJYHAACECJcZCJbjAABoAABCAABcCJnZCJgjAABoCJmHCJlRCJkVAAEqAAAEAABMAABOAABcCJ0hCJrXAABWCJzjCJuZAABoCJybCJxHAAGmAAAYAABcAABwCKAjCJ3ZAABoCJ_HCJ-bCJ9RCJ8VAABKAAAEAABMAABcAACCAABwAAAyAAAIAAAQCMWfCMVpCMUVCK9jCKKZAABoCKibCKNlAAC4CKhDCKYXCKRhAABWCKTBAAFACKXHCKWJAACQAAAQAABGCKaBAAFACKgHCKfJCKeRAABKAAGUAAAQAAAaAAASCKwXCKvJCKmHAACQCKohAABWCKuDCKtlCKsBAACUAAAgAABGAAASAAAiCK8DCK7BCK0lAACUCK6HCK5JCK4hAABCAAByAAAiAAAcAAAgAAASCLplCLAbAAC4CLWXCLDhAABWCLVDCLOBCLLHCLIJAAHiCLKRAAEqAAGUCLNZAAFEAAGWCLUHCLTJCLSRAAEqAAGUAAAQAADeAAASCLoDCLfZCLaBAAFECLehCLdRAAEqAAGUAAFGCLnHCLmBCLlJCLkRAAEqAAGUAAAiAAAgAAAcAAASCL_hCLsXAABWCL-DCL3bCL2BCL1JCLyHAAHMCL0RAABKAAGUAACOAADWCL9HCL8JCL7ZAAEwAACMAACOAAAcAAASCMTDCMKbCMJBCMIHCMHJCMGRAABKAAGUAACOAABGAADWCMSHCMRXCMQJCMPZAAAYAACMAACOAAByAABGAAASAAAEAAAyAAAICRNfCOoFCOnpCM8BCMdZAAAsCMfjAACYCM7JCMuHCMjXAAFwCMrbCMmDAAAwCMoLAAF4CMqlAAESAAE8CMthAAHeAAA-CM2bCMxDAAAwCM1hCM0XAABWAAFSAAFMCM6hCM5XAABWAAFSAAFMAAC6CNsDCM_lAACaCNrLCNCbAAAwCNMhCNFXAABWCNJjCNIHAADEAAHGCNLHAADEAAHGCNqHCNdjCNcXCNVRCNSVAAAoCNUTAAA2AAAECNXJAACSCNZZAABoCNbVAAC-AACkAAByCNjRCNgVAAAoCNiTAAA2AAAECNpJCNoXCNnZAAAYAACMAAByAAC6AAFMAAE8COOlCOHLCN6JCNxZAACKCN3XCN0hAABWCN2HAACGAAFMCN5bAAESAAAqCOAXCN9hAABWCN_HAACGAAFMCOGjCODZAABoCOFbAAESAAAqAAC6CONjCOKZAABoCOMbAAESAAAqAAFICOmLCOlJCOaXCOThAABWCOZHCOWZAAAYCOYbAAAcAAAqAAFMCOeZCOdjAABoAACUCOkhCOjHCOijAABCAACUAAGsAAF-AAGIAAE8AAB6CRMpCQflCPEjCOtZAABoCO9LCO0XCOxHAACGCOzhAABWAAFMCO2JAACOCO8BCO7HCO6hAABGAAGqAAAYAAAQCO_bAAESCPDBCPCDAACUAAASAAAgCPuVCPZhCPIXAABWCPYJCPPLCPMZAACKCPOHAABGAAFSCPRbAAESCPXBCPWHCPVDAAECAAASAAAcAADUAAC6CPtHCPiLCPdXAACGCPhJCPgZAACKAAA-AAC6CPkbAAESCPsBCPrJCPqXCPpDAAHiAAASAAFKAAC6AADUAAFMCQeJCQHLCP8HCPzXAACGCP7BCP2DAAAACP4ZAACKCP6hAABGAAA-AACeCQGhCP_XAABWCQFBCQCbAAESCQEDAAAAAABOAACeAAFMCQdBCQcRCQThCQMXAABWCQSDCQPbAAESCQRHAAECAAAcAAASCQbHCQaDCQXXAAHiCQZbAAESAAFKAAASAAFMAAAWAACeAAC6CRLLCREjCQzhCQkXAABWCQmZAABoCQyDCQtHCQqBAADmCQsJAABCAAAQCQxBCQwJAAAAAAAYAAAaAAE0CRDHCQ2ZAABoCRCDCQ9XCQ6BAADkCQ8JAACSAAAQCRBBCRAJAAAAAAGqAAGuAAE0AAFMCRKDCRJBCRIJAAAAAAC6AADUAAE0AAE8AAB6AAHCCXeLCU_JCTWHCSTFCSSpCSRfCRgBCRXDAAAACRZjAACYCRbhAAHeCRdZAAEKCRfXAAFwAAA-CRyDCRjjAACsCRlhAADECRxVCRoRAAAoCRqbAACACRslAACaCRwXCRvZAAAYAACMAAByAAAUCR-ZCR1jAABoCR3bAAAiCR5XAAAYCR9hCR8lAABGAACUAAFCCSIjCSBhAABCCSDlAACOCSHXCSGbAAAcAAAqAAF-CSQbCSLXAAAcCSPhCSOlAABGAACUAAA-AAAqAAAeAAA6CSzDCSWBAAAACSyZCShjCSaXAAAYCSchAABCCSgpCSffAABoAAAeAAA6CSjbAAAiCSxlCSwpCSvVCSufCSpRAABqCSrXAAAYCSthAABGAADgAAAeAAAUAAA6AAEOAAFmCTVbCS2ZAAAiCTEjCS5lAACOCTDfCTCpCTBVCS-XAAAcCTAhAABCAAF8AAAUAAA6AAAeCTUBCTTpCTSlCTRVCTKRAAEqCTQfCTNXAAAcCTPhAABGAAA-AAAeAAAUAAF6AAA6AAFmAABQCU-fCU9pCUSFCURVCToDCTdjAACsCTfRAAAoCThlAACaCTjbAACACTnhCTmXAABWAAB4AAEICT0BCTrjAACYCTtZAAEKCTznCTwbAAF4CTylAAGEAACMAAB8CUAZCT3bAAAiCT5jAABoCT_hCT-lCT9XAABWAAB4AACUAAHYCUIlCUDjAACOCUHhCUGXAABWAAB4AAB0CUQhCUPnCUObCUNXAABWAAB4AAAqAAFEAAGAAAAUCU8VCUpZCUWbAAAiCUklCUZjAABoCUjXCUchAABWCUeRAABqCUiBCUhDAAAAAABQAADeAAB4CUohCUnXAABWAAB4AAEICU7BCUsDAAAACU0lCUzXCUwhAABWCUyjAACOAAB0AAB4CU6bCU5hCU4XAABWAAB4AACCAABQAAFmAAAUAAA6AAAeCWxHCV0FCVzfCVypCVfDCVeVCVHhAADECVVjCVKlAACaCVMbAACACVORAAAoCVUnCVRBAACWCVTZAABoAABsAAC4CVXRAAAoCVdnCValAACaCVcbAACAAAHsAAC6AAAUCVxZCVijAABoCVkBAAEKCVwlCVvVCVoRAAEqCVubCVrXAAAcCVthAABGAAD0AAHaAAAUAACUAABsAAA6AAAeCWwBCWXDCWWZCWBjCV6bAAAqCV8lAACUCWApCV_fAABoAAAeAAA6CWVnCWEXAAFOCWUhCWLTCWIlAABGCWKbAAAqAAHsCWTpCWSVCWPbAAAqCWRlAABGAAHsAAAEAAAyAAD0AAC6AABsCWvbCWufCWtpCWsVCWdXAAAcCWnhCWgRAABKCWmZCWjjAABoCWllAABGAABwAABsCWrZCWqjAABoAAD0AABsAAAUAAA6AAAeAABQAAAQCXdXCW4hCW3fCW2pAABWAAA6AAAeCXcnCXDFCXCZCXBpCXAfCW_jAABoAABCAAAeAAA6AABsCXbBCXaZCXZpCXUlCXLDCXKjAACUAABCCXTVCXSfCXPRAAEqCXRjAABoAABCAAAeAAAUCXYDCXXbAAAqAAEIAACCAAA6AABsAAAQAAFMAAB4CZebCZdfCZcpCZbVCYOFCXlDAACACX3BCXojAACYCXqZAAEKCX2JCXxHCXuhAAHeCXwXAAFwAAA-CX1XCX0hAABWAAB0AAB4AABsCYNZCX6jAABoCYMlCX9RAABKCYFXCYAhAABWCYEJCYDHAAAYAADmAAAACYLhCYKJCYJHAACmAAB4AAAAAAD-AACUAAEACZKlCYrZCYSjAABoCYURAABKCYghCYXXAABWCYfDCYeHCYbJAACmCYdBAAAqAAAQAAB4AAASCYkBCYjDAAAqAAASCYqXCYpJCYoHAAAYAADeAAAQAADgCZJBCYuRAABKCY8XCYxhAABWCY1jCY0DAACUAAASCY7HCY6JCY5DAAEEAAASAABsAAB0CZIHCZBjCZADAACUAAASCZHJCZGDCZFhAAECAAA-AAASAABsAAB4AAFmCZUjCZNZAABoCZTBCZSnCZRDAAFAAAASAAE8AAFmCZaBCZZZCZYDAAAqAAASAAB2AADWAAAUAAA6AAAeAAE6"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1288
