module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0284

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1920, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 258, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [68], [130], [72], [65], [132], [258], [514], [516], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1548, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1424, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17514, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17744, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨17718, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨6917, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨23813, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨7945, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7011, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13152, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21248, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨10243, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨11881, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨19465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18531, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨12442, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18437, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨667654, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨786438, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51209, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049280, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨41478, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨565254, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨525324, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34979, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨232704, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨589829, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨352261, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨33292, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨327683, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨796677, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨661509, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨787466, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799488, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨196693, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨217093, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨17420, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799888, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25610, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418960, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨207002, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨24778, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨419072, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525648, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨6229, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨238851, ⟨[(0,6), (2,6), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨21760, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨208899, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨232016, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨208138, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208474, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238163, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198233, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197897, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1148928, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33680, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1642, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13578, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1155075, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨426912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13914, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨924, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨1180928, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨6297, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1196112, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353289, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨385033, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1702, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨848, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨404745, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405081, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403609, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨230153, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20534, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨34825, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10409, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨6195, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352457, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1049254, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573030, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨557162, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1850, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36922, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786634, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨21562, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨435456, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590857, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394694, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394902, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393302, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨13766, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13974, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12374, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨41158, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049488, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38144, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨198293, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1835018, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798800, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨821251, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨35427, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨428627, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (0,9), (4,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨335114, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310730, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7433, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399363, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨394656, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25392, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨333910, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1347670, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨1347632, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333978, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1345539, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨329381, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585242, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨602195, ⟨[(0,6), (2,6), (1,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨601098, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1648650, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638409, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327781, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1704080, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1716234, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221955, ⟨[(0,6), (2,6), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨614403, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1073162, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨35013, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35333, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨25498, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399461, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨630787, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨624640, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨399529, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1049100, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209065, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨819210, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442458, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378890, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨394080, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1327200, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨410976, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1585302, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361273, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (1,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19353, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1130501, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36956, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1067017, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215808, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨403541, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1372, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10341, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨591011, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208997, ⟨[(0,6), (3,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨655414, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206934, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨230307, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069200, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346118, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨13728, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656442, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33594, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7621, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341445, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340053, ⟨[(0,6), (3,6), (1,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨346314, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨589923, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨413898, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨340121, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1327110, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨1583209, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787248, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨656128, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨218121, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249865, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601248, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600070, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1648800, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1583269, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19619, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨804867, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨413702, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨442518, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180214, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨1114723, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨446474, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430598, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (4,9), (1,10), (2,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BFydAYRNAGAPACzJAAGVAAAGAAIfAACIAAKpAAD6ABqHAA7bAAODAACWAAQZAABwAAgjAATlAADWAAZXAAWBAAECAAYhAAAyAABoAAbnAAA2AAfBAAehAACUAAC-AAE0AAuXAAjBAAECAAtRAAsnAAnlAABcAApTAADkAArFAAAUAAHwAABgAADOAA6hAAzBAAynAAGMAABgAA5lAA4RAA3nAABcAABgAADOAAFCAABqABplABODAA_jAAB-ABHXABCBAAECABEnAAESABGZAABwAABgABJnAAESABNhABMZAABwAABgAAC-ABYBABRXAAECABXhABUFAAAUABWnAAGMAABMAAC-ABohABbZAABwABfjABeXAAAyAAAiABnnABmRABjTAADkABlFAAAUAABKAADOAABgAADGAABIACYnACLbABuZAABwABwjAAA2ACAXAB7FAB0BAAAwAB6RAB3lAABcAB5DAAEMAAE8AADOAB_TAB-RAADkAADOAAAAACKRACDTAADkACJFACGDAAEMACIlAABcAAE8AAAAAADOACXlACOjAAA2ACWDACRFAAA-ACVTACURAADkAADOAAAAAACKAABIACyFACpDACcZAABwACojACjhACgbAAEMACilAAEgAABIACnBACmXAAAwAAC-AAEaAABgACxlACwbACtjAADWACvZAABwAABgAACKAAByAABOADbLAC2bAAAmADKDAC5HAAAIAC7FAAACADHnAC-VAAAGADApAADeADCfAACIADGTADFlAAA4AABIAAAAADJfAACIAABeADUnADNVAAAGADPfAACIADRpAADeADTlAAA4AABIADWfAACIADaHADZFAAAUAABMAACKAExHADeFAAAUAD6nADhpAADeADjfAACIADlVAAAGAD1lADobAABcADqDAAESADwXADthAACSADvBAAECAADGAD0BADzhAAGMAAC-AAAiAD5jAD4ZAABWAAFOAAA0AD8fAACIAEUbAD_DAACWAETlAESjAEDpAAD6AEFVAAAGAELXAEIhAABmAEKBAAECAABUAERhAEOZAAA6AEQBAAD8AAD4AAC-AAGuAAA-AEwlAEvDAEuZAEfXAEaBAAECAEcpAAD6AEehAAHEAABUAEhpAAD6AEthAEkVAAAGAEmjAAHIAEsRAEpBAABoAErTAAAgAAFyAADOAAC-AAAuAABMAABiAFZnAE0fAACIAE2pAADeAFSlAE5bAABcAFRDAE8VAAAGAE-FAAA-AFQTAFHXAFGZAFDjAABWAFFRAAAgAADOAAAuAFPZAFKjAABWAFOhAFNBAABoAAD0AACyAAAuAAAAAACKAFYZAFVVAAAGAFXjAABWAAA0AAFOAFbfAACIAFzDAFyFAFvlAFgpAAD6AFqhAFnZAFkBAABoAFmXAAG2AAD0AFpbAAEMAAAuAFuXAFtBAAAwAAFiAAC-AFxbAAEMAABiAABeAF_lAF-FAF9bAF8ZAF5VAAAGAF7jAAA6AAG6AAEQAACKAABeAAGEANEJAHbLAGEZAABwAGGbAAAmAG2DAGZlAGKnAAA4AGMFAAACAGSHAGPjAAA0AGRfAAHYAABgAGUjAAA0AGYfAGXpAAGQAACaAABeAGjHAGcfAAHYAGeVAAAOAGijAGhnAAA2AABiAAA6AG1jAGmnAAA2AGoFAAACAG0fAGvhAGsXAAAyAGupAADUAACaAGzBAGypAADUAACaAABUAABeAAA6AHMlAG5jAAA0AG7nAAA4AHLFAHAHAG_fAAEKAABgAHEBAHDpAAGQAAFoAHKhAHJfAHIpAAGQAAFoAABgAACqAAA8AHQnAHPjAAA2AAA6AHafAHVHAHUFAAEKAAA-AHZpAHYjAADUAAA6AAEwAABiAHdZAABwAKDbAH6lAHtDAHinAABcAHkFAAEMAHqHAHnfAACKAHpjAADWAABgAHspAAEEAACaAHvjAADWAHxnAABcAH5HAH4fAH1FAAEKAH3pAABIAAEAAABgAAAIAJMDAIZHAH-FAAEMAIAVAACEAIYnAIDjAAA2AINXAIGBAAAiAIMRAIJhAACSAILTAADkAAFUAAFEAIXRAIWhAIRBAAFsAITTAADkAIVfAACKAAFyAABqAAFEAACwAIbFAAEMAI3nAIejAAA2AIsBAIhhAAFsAInRAIkTAADkAImVAAAQAAAAAIrVAIqXAAAiAABqAAFEAIyRAIxXAIwhAACSAADyAAF-AI2XAI1hAACSAADyAAF-AJLVAJKfAJJpAI8jAADUAJEBAI_RAAAQAJBXAAAiAJDhAADGAABqAJIXAJHhAAC-AABUAABuAACaAABeAABOAKCHAJjFAJQVAAB6AJSfAAEKAJinAJVjAAA2AJhRAJcBAJZhAABUAJbXAAAwAABqAJgXAJfhAACSAABoAABQAAEsAACwAKBnAJmjAAA2AJ0XAJvVAJqBAAAoAJsRAAAQAJuhAACSAABoAJzTAJyRAADkAAFEAADiAKABAJ7VAJ4RAAAQAJ6hAAEaAABqAJ_RAJ-TAADkAADiAAFEAAFCAAA-AAAIANDfALcHAKHFAAEKAKdXAKKBAABCAKUnAKNhAACSAKPjAAA2AKTDAKSlAAGEAAA6AACqAKchAKXjAAAyAKbDAKalAAGIAAA6AAA8AABUAKxnAKgjAAA2AKwlAKjDAAGEAKpRAKmVAAAQAKoTAADkAADiAKvBAKuVAKthAAEaAABqAAG4AAAiAAA6ALLDAK6lAK1jAAGGAK5hAK4BAABoAABuAABqALKhALBRALAjAK_VAAAQAACwAAA6ALJjALIBALHVALGTAAC6AAB0AACwAABsAAA6AABmALbBALahALZjALUVALRRAAAQALTpAADUAAEAALYTALXRAADkAAG4AADiAAA8AAHcAAAiAMKXALpnALghAACSALijAAA2ALoBALnDALmlAAE0AAA6AAAIAAGCAMJDAL0hALtjAAAyALzlALwFAAG2ALypAAC-AACaAAA6AMCBAL3FAAAwAMBVAMApAL7RAAAQAL9jAADUAL_lAAFSAAA6AACaAABOAMIVAMHjAMGpAADUAAFiAAGCAAEaAAAIANCBAMhnAMOjAAA2AMYRAMXhAMSFAABUAMUVAAAQAMWTAADkAAAAAABqAMgVAMfhAMeDAMdlAABoAAA6AAAIAABqAAG4ANBDAM6VAM1hAMqFAMnjAAB2AMplAABoAAA6AMsRAAAQAMulAABoAM0TAMzjAMypAADUAACaAAA6AAB0AM5jAM4pAADUAAHeAABqANAhAM_FAM-lAABoAACwAABOAAHaAAAIAAD2AACOATALAQvHANyDANJfAAHYANLVAAAOANTpANOnAAEIANQlAAE8ANSbAAAmAABiANxjANwRANXbAAAmANvlANanAAA4ANmXANdBAAAqANfFAAACANhTAAGOANlZANkhAABqAABUAABGANuhANpFAAACANrTAAGOANtBAABoAAFyAAC-AABIAAAMAAGcAPCnAOBFAN2fAABeAN4VAABOAN6pAACaAOARAN9bAAAmAN_lAAA4AABIAAAMAODbAAAmAO7fAOSXAOHBAABCAOJhAACSAOPjAOMZAABWAOOlAAA4AABoAORlAAA4AABoAOqjAOVZAABWAOhRAOYlAAA4AOgBAOfhAOcVAAC8AOeTAADsAAEkAABmAAAiAOpBAOoVAOlhAAEaAOnlAAA4AABmAAAMAAAiAOslAAA4AO6ZAO1VAOwRAACmAO0BAOzhAAEaAABmAAAiAO5RAO4TAAAgAAEeAAAMAAA6AO9lAAA4APBjAPAZAABWAABGAACMAQKfAPFFAAEKAPHbAAAmAP1jAPcXAPLBAABCAPVRAPQZAPPhAABqAABUAPUlAPTpAAGQAAGUAAA-APbhAPYpAAC-APaZAABqAAGUAABUAP0lAPpRAPgVAAGSAPiTAAGOAPoZAPnBAPmhAAHWAAHcAAAiAAEkAPrpAAGQAPzBAPyVAPxZAPwhAAHUAAHcAAGUAAAMAAAiAAA-AQJZAQIVAQBXAP6BAAAoAP8RAACmAQApAP_hAAC-AABUAAFmAQDRAACmAQHpAQGlAAGQAAA-AAFmAACAAAA8AQujAQNbAAAmAQtFAQcBAQRVAAB6AQbZAQUpAADYAQaRAQXXAAAwAQZhAAB4AAC-AAAMAABGAQslAQpRAQgVAAB6AQohAQjTAAGOAQnZAQmXAABqAAAiAABGAAF6AQrVAAB6AAAMAABiAABMAAF2ARVnAQylAAA4AQ0bAAAmARGjAQ3ZAABWARFDAQ-BAQ7hAAHGAQ9XAAAqAABmAREfARDXARChAACSAAHKAADSAABGAAAsARUDARNBARKXAAAqARMhAAHGAABmARTfARSXARRhAACSAACUAADqAACMAAB-ASLFARYDAAACASAlARbbAAAmAR9jAR8ZARtBARmRARhXAAAwARjhAAB4ARlVAACmAAFeARohAAB4ARqXAAAwARspAADYAAFgAR1RARwVAACmAR0hARzXAABqAAAiAAEaAR3pAADYAR7hAR6XAABqAAAiAAFiAAAsAR_pAAGQAAFmASCbAAAmASKfASJjASIZASHpAADYAAEwAAAsAAB-AABiAS_fAS-pAS9VASQbAAAmASoZASTRAACmASVlAAGQASfXASYjAADYASeDASbBAAAqASdhAAC-AABUAAA-ASnBASmDASlTASkhAAHsAABmAADMAAA-AABsASqlAAGQAS8DAS3BASuXAAAqAS2jASxRAADOAS1TAS0hAAHsAABmAAB0AAA6AS7XAS6hAAC-AABUAABsAAAsAABOAACaAABeAVgHAUxfATEFAAEKAUAnATjlATIbAABcATKDAAGEATiZATNjAABWATTXATQBAABCATShAACSAABkATdVATWRAACmATcpATbBATahAAEaAACyAAAiAAGcAThTATgRAAAgAAAMAADiAAAuAT_jATmZAABWATwXATphAACSATrBAABCATvDATubAACKAAAuAABoAT-bATzDAACKAT9BAT8hAT3VAAEaAT7TAT6RAADsAAAMAADiAADQAAD4AAAuAAA0AUojAULbAUIlAUFDAACKAUHpAABIAAEAAUKDAACKAAA-AUTXAUOBAABCAUSZAURhAABqAABUAAAuAUnZAUeVAUXRAACmAUZpAADYAUdBAUchAAHUAAHeAAHgAUmhAUjDAUilAAHuAACwAUlBAAHWAAAiAAHaAAAuAUwDAUrbAACKAUvlAUupAAE8AAFmAAA0AAGuAVfbAVCnAU1lAABcAU9VAU4FAABOAU8ZAU7jAABWAAA0AABGAVBjAVAZAABWAABGAAA0AVejAVZVAVGDAACEAVQBAVPZAVKRAACmAVMFAAB6AVOpAADYAAEAAABGAVUlAVTZAAA6AABGAVYXAVXFAAB6AAA-AABQAVdlAVcZAAA6AABGAACwAAF2AACOAYQDAWxbAVqlAVlnAABcAVnFAAEMAVppAAEEAACaAWwjAVtFAAEMAWLnAVwZAABWAV8TAV3hAV0BAAFsAV2XAACSAADSAV7XAV6BAAAiAADyAADQAWKfAWDhAWABAAFsAWCXAACSAADSAWJRAWIBAWHXAAAiAADQAADyAADMAABGAWvVAWufAWZRAWQZAACmAWUhAWTpAADOAACaAWYBAWXpAADOAACaAABUAWtpAWkhAWdBAADGAWjTAWgXAAC-AWiZAADYAADSAADMAWsBAWrTAWoXAAAiAWqZAADYAADQAADMAABUAACaAABeAABOAAA0AXzlAXyZAW7jAW2FAAHmAW4nAABWAW6pAADYAACaAXbnAXGXAW_FAAA-AXFfAXCBAAE0AXEhAACSAACUAACOAXSRAXRBAXKFAAA-AXMTAAAgAXQfAXPVAACmAAAAAABaAAD2AXaBAXVFAAA-AXZTAXYhAABoAACyAADMAAD2AXxpAXwfAXvVAXgRAACmAXqBAXjFAAHMAXpTAXmXAAFSAXohAABoAACyAADMAXuhAXtXAAC-AAD2AACUAACAAACOAAFmAAAuAYPjAYOZAX3nAABWAYNfAYMVAX7RAACmAX9pAADYAYLFAYGhAYBBAAB4AYFTAYEXAABqAAD2AAEqAYKBAYJXAAAwAABmAADyAACaAACwAABiAAAuAAA0AAAIAzpnAggFAZ3HAYWfAABeAYYVAABOAYapAACaAZObAYdDAAEMAY_TAY6RAYhlAABcAYtXAYkBAAAwAYmjAAHSAYqJAYphAACSAABoAYshAACSAABoAYvZAAAgAY1JAY0BAYzhAABUAAC-AAFSAY5BAY4hAABUAAC-AAFSAY-jAY9ZAABWAAEsAADOAZNPAZGBAZDXAAAwAZFhAABUAAC-AZIlAABcAZMXAZLhAACSAABoAAFSAAAEAZePAZdlAZSDAAA-AZYBAZVhAABUAZXXAAAwAAC-AZchAZbXAACSAAAiAADGAABIAZ2TAZljAZiZAABWAZkRAAHSAAEsAZ1lAZ0RAZvXAZqBAAAwAZuJAZtLAAHQAACOAAGcAZzJAZyLAAHQAACOAAGcAADOAABIAAAEAcRDAZ6bAAEMAZ8lAAA-Aa4jAZ_ZAABWAaNPAaGJAaDpAAFmAaFfAAF2AABIAaMLAaJfAAGKAaLpAAEAAABIAAAuAaxfAakXAaRhAACSAaZTAaUBAAAwAaYJAaXLAAGuAADyAAHKAafJAacLAAGuAaeBAAAwAADyAajRAaiBAAAwAAHKAADkAasJAanLAAGuAarBAaqhAABUAABmAAD2AawBAavhAABUAABmAADSAa3TAa2JAa1LAAGuAACOAABGAABAAbiPAbRLAa8fAAGKAbOVAbNZAbAJAADwAbGBAbDXAAAwAbFhAABUAABmAbITAADiAbMhAbLRAACmAADkAADuAAA6AbQpAAEAAABIAbhJAbgZAbbRAbWVAAAMAbYfAABGAbaTAAAgAACsAbdfAABGAbfVAAEYAAEWAAA6AAA0AcEJAb5XAb0fAbnhAACSAbzZAbqBAAAwAbwRAbtVAACmAbvTAAAgAAAEAbyLAADwAADyAAA6Ab4LAb3ZAADwAAA6AACOAb9LAb8ZAADwAAA6AcDBAcCfAcBhAABUAABmAACOAAD2AcQfAcLXAcIhAACSAcKBAAAwAACUAcPBAcOhAABUAABmAADqAACMAeVbAcUlAABcAdGPActJAccjAcZZAABWAcbpAAFmAAE8AciZAcfVAAEYAchpAAG0AAE8AcoXAclhAACSAcnBAAAwAABoAcsBAcrhAABUAABqAAFCAc3LAc0XAcxhAACSAczBAAAwAABoAc2pAAFKAAE8Ac7ZAc6jAABWAAA0AdBXAc-hAACSAdABAAAwAABoAdFBAdEhAABUAADQAAD4AdyjAdJZAABWAddTAdQXAdNhAACSAdPBAAAwAABoAdYBAdThAABUAdXJAdWLAAE-AAAIAAFQAdcJAdbLAAE-AAAIAADSAdhJAdgLAAE-AAAIAdxfAdqXAdlhAACSAdpRAdoBAAAwAABoAADkAdwRAdvBAduhAABUAAFQAADSAADkAABAAeUJAeLBAeATAd3XAAAwAd5hAABUAd_ZAd8RAAAgAd-LAAAuAAAIAABqAeKLAeJpAeEhAABUAeGZAAAuAeIXAAAwAABqAABEAAAIAeTLAeQXAePhAACSAABoAeSZAAAuAAFCAAAIAAB-AfZZAeYjAABWAfYfAe1XAechAACSAeeBAAAwAemJAehPAABGAelLAeklAACoAABoAAAIAe0PAetRAeqVAACmAesTAAAgAAC6AezLAeyVAexlAACwAABoAAC8AABkAACUAfBJAe4PAABGAfALAe7lAACoAe_BAe-hAABUAABmAAAiAAAIAfTPAfGhAfFBAABUAAAiAfOVAfJRAACmAfNlAfMLAACwAACyAABmAfSTAfRRAAAgAAC0AAC2AfXhAfWBAABUAAAiAACQAACKAgffAf8XAfdhAACSAffBAAAwAf7jAf0PAfjJAAF2AftTAfmRAAHSAfslAfrLAfqVAACwAADEAAAuAABoAfzLAfyVAfxlAACwAABoAADKAAAuAf6JAf5LAf4lAAA0AABoAAAIAAAsAACqAgeBAgNJAgEPAgBjAAF2AgDhAABUAABqAgGhAABUAgMlAgLLAgKjAAA0AABqAAAIAABmAgPhAABUAgdPAgclAgbLAgUVAACwAgaRAgZTAgYjAADIAABqAADKAADEAAAuAABmAAAsAAAiAACKAnQbAgjlAABcAkbPAjCJAhJLAgoZAAAuAgqjAAE-Ag8XAgzHAguBAAD2AgwDAAAIAgyhAACSAABoAg1VAADaAg3fAACOAg7TAg6RAAFGAAEsAAAAAg-fAACOAhAVAADaAhIRAhDTAAFGAhHHAhGDAAAIAAHwAAAAAAEsAh5jAhMZAABWAhOpAAFmAh4DAhrHAhehAhTBAACUAhVXAACQAhXVAACAAhZfAACKAhdRAhcTAAF0AAFyAAEsAhgfAACKAhiVAACAAhqRAhlTAAF0AhpBAhoXAAAiAAC-AAFkAAEsAh3TAhuRAAHSAhwfAAF2Ah0BAhzVAACAAAEsAh2VAACAAAEsAAGAAAACAjBDAiKHAiDBAh-XAAAiAiAZAAAsAiChAAFsAABqAiFZAAAsAiJXAiIhAACSAAFkAAF4AiuTAiZRAiOZAAAgAiUhAiRBAAFsAiTXAACSAAF4AiYXAiXBAAAiAAFkAABqAijhAicBAAFsAieXAACSAiiZAihfAABGAAD0AAF4AitBAiqZAinVAAEYAippAAG0AADOAisXAAAiAABqAAFkAi4BAixhAAFsAi3VAi0ZAAEYAi2XAAAiAABqAAAAAjAfAi7ZAABGAi_XAi-hAACSAAFkAAF4AABaAAACAkEDAjbHAjQBAjHXAAAiAjJhAAFsAjLLAAAIAjPZAjOjAABWAAA0AADQAjSLAAAIAjajAjVZAABWAjZXAjYhAACSAAFkAACeAAA0Aj3fAjohAjfXAACSAjhBAAFsAjnZAjkjAABWAjmLAACOAAA0AACeAjqLAACOAj2jAjtZAABWAj1BAjyTAjxXAAAiAADQAj0XAAAiAADQAAFkAAA0AkDTAkCZAj7jAABWAkBLAj-VAADaAkARAAAgAAGmAAA0AAGeAABaAkaLAkJZAkIjAABWAAEgAkTXAkMfAACOAkSHAkPhAACSAkRBAAD2AABoAAGeAkVfAACOAkZBAkYpAAFKAAFMAACeAAACAnPHAlcDAk7BAkghAAFsAkiXAAAiAkuZAkljAABWAknVAACEAktTAkqRAAAgAkspAAFuAADOAAAEAkwfAACKAk6JAk5TAk4jAk1RAAHSAk3VAACEAAEsAABqAABAAABGAlLZAk-jAABWAlAVAACEAlKTAlHJAlELAAAuAlGRAAAgAAFEAlJRAAAgAAAMAAAEAlNfAACKAlbTAlaXAlRhAACSAlZJAlYLAlVRAAFGAlXVAACEAAEsAAFkAABGAAFwAABAAmmTAl9jAlgZAABWAlsXAljhAACSAlrBAlmfAABCAlqJAlpLAAE-AAACAABGAABoAl4BAlxJAlwLAAE-AAACAl3hAl0RAAHSAl2VAAEaAAAMAAFIAl8JAl7LAAE-AAACAACeAmlJAmaBAmJXAmCVAAAoAmIRAmFfAABCAmHLAAFGAAACAAEcAmRRAmMZAAAgAmQhAmPLAAFGAAACAABqAmZVAmUhAAEaAmYLAmXZAAAuAABqAAACAAEcAmkLAmdRAAFGAmhXAmghAACSAABoAmjZAAAuAAFCAAACAAEgAm8JAm7LAmqjAAE-AmyXAmxfAmuBAABCAmwhAACSAABoAABAAm0ZAAAuAm6BAm5VAm4hAAEaAABqAAAEAAFCAAACAnOjAnNfAnAZAABWAnGXAnDBAABCAnFhAACSAABoAnMBAnLVAnKhAAEaAAFIAAAEAACeAABAAAEgAAAUAuSfAqLZAnUjAABWAoOJAnXPAABGAoNHAnqXAnbBAABCAnjDAnelAAGEAnghAACSAniLAAEQAAFkAnlhAACSAnpLAnolAACoAABoAAACAn8DAntlAAGEAnvLAAEQAn1RAnyVAACmAn0TAAAgAAAEAn7VAn6BAn5hAAEaAABmAAGoAAFEAoMLAn_lAACoAoHVAoCRAACmAoGBAoFhAAEaAABmAAAiAoLRAoKTAAAgAAAEAAEcAAACAAAUAo2XAoVHAoSBAABCAoUhAACSAAB2Ao1PAoYhAACSAo0BAolDAoclAAE0AoiRAofVAACmAohTAAAgAAAAAokLAABQAAA0AorRAooVAACmAoqTAAAgAAAAAozTAoylAoxVAowLAACwAAACAAGmAAEgAADkAAB2AAAUApoDApPHAo6lAAGEApOLApDRAo-VAACmApAPAAAIApCTAAAgAAAEApFPAAAIApNTApMBApLVApKhAAEaAABmAAAMAAGkAADkAAA0ApVRApSVAACmApUTAAAgAAAAApnPApmVApfLApalAACwApeBApdhAAGqAABmAAGkApllApkBApjhAABoAACyAAGoAAA0AAGmAAAUAqKLAp3VAp2lAptRAACmApvPAACwAp1HAp0BApzhAAEaAAGwAAAiAAAUAAEgAqFPAqEhAqDBAp-HAp9lAADyAAEgAqCRAqBTAAAgAAAAAAGmAAAiAAGwAqJTAqIRAAAgAAAMAAAEAAACAr5XAq0HAqPBAABCAqRhAACSAqpDAqUlAAGEAqoJAqZPAqYjAAF2AAA6AqnLAqiTAqdRAAG8AqhVAqgjAAG6AAA6AAHAAqmVAqljAAG6AAA6AAAEAAFkAAHCAqzJAqyjAqtPAAF2AqxLAqwlAAA0AABoAAACAACqAAEmAr4PArbJAq4jAAF2Aq6hAACSArMDAq_BAq-lAAE0AAA6ArFRArCTAADAArEVAAAMAAAAArLLArKVArJlAACwAAA6AAC8AAGsArURArPTAADAArTLArSVAAAMAAAAAAACAraLArZVArYlAACwAAA6AADEAAACAr3DArehAACSArkBArhlAAE0ArjLAABQAAAuAr2jArvTAruLArpRAAHSArtVArslAACwAAHCAAGmAAAuAr1LAr0VArzlAACwAAHCAAAAAAAuAAB2AAEmAAAUAtdJAsoPAr9jAAF2AsnlAsQDAsBHAAGEAsHRAsETAADAAsGVAAAMAAAAAsLBAsKhAABoAABqAsPVAsOLAACwAAGoAAFAAsmBAsdRAsUTAADAAsWVAAAMAscHAsbhAsaLAADyAAACAABqAAAAAslLAsgVAACwAskHAsjhAADyAABqAADEAAACAAAiAAA6AtcHAtHDAsslAAGEAtGjAs9TAswRAAHSAs4BAs3hAs0LAABkAs2VAAEaAAG4AABmAs8LAs7VAAG6AAG-AAGoAtFVAtCBAtBhAAEaAABmAtELAAG6AAGoAAAEAAA6AtbBAtaLAtVhAtMVAAEaAtURAtTTAtQjAADsAtSlAAGWAAA6AAAEAAEiAtZjAtYlAAA0AABmAABqAAACAAAiAAAUAuRBAuQDAtxHAtilAAGEAtwhAtvLAtmPAAAIAtoVAAEaAtuTAttjAtsRAADsAAAMAAA6AAAEAAAuAABmAuFTAuAjAt1RAAHSAt_PAt-LAt9VAt6hAAGqAt8lAACwAABmAAGmAAAuAAAUAuElAuDhAABoAABqAAA6AuPPAuOLAuNVAuKlAACwAuMhAAGqAABmAAAAAAAuAAAUAAEmAACeAzQTAwxZAuWjAABWAwMPAuvJAuaRAAAgAucVAAEYAuulAuhDAugpAAG0AADOAupXAukhAACSAuoBAunHAADSAACKAACkAutBAuspAAG0AADOAAAiAAEWAvzlAvaDAvFHAu8BAu1VAAByAu3pAAEwAu5hAABoAu7XAAHkAAC-Au-VAAByAvApAAEwAvEhAvDRAAAgAADOAAB2AvRBAvIRAAAgAvQVAvLXAAHkAvNhAABoAvPLAACwAACyAAGmAvTRAAAgAvZVAvYXAvXhAACSAAB2AAD0AAGmAvmhAvlHAviBAvfVAAEaAvhLAADyAAACAvkXAACSAAAiAACKAvyBAvxXAvwHAvrVAAAoAvtRAAAgAvvpAAGgAADOAACKAAGwAAB2AwLDAwAXAv3RAAAgAv_VAv8BAv7LAAHiAAA0Av-hAACSAAB2AAEWAwKhAwJBAwERAAAgAwIVAwHLAAGqAAA0AAEWAAGkAABmAAEgAwwDAwXlAwWHAwRpAAEwAwTVAAByAwVRAAAgAADOAAAUAwvJAwkXAwbRAAAgAwjVAwiHAwfBAAAoAwhLAAEUAACOAAAUAAEWAwuBAwnRAAAgAwtVAwsHAwrhAAEaAABmAAAUAAEWAAFwAACMAAEoAylJAx-PAxDjAw2RAAHSAw4pAAFmAw-DAw9lAw8VAACAAAEsAABIAxClAxBVAACAAAEsAABIAx9lAxqDAxXVAxIHAAByAxKRAAAKAxSXAxNBAAHkAxPLAACwAxRhAACSAAGsAxWBAxVhAABoAABqAAD0AxpRAxgXAxbBAAHkAxdLAAHQAxfhAACSAAGsAxipAAEqAxohAxlBAABoAxnLAAHQAAGoAABqAAEsAxuRAxtLAAHQAAACAx8VAx3BAx2HAxzhAAEaAx1XAAAoAABqAACKAx7XAx6hAACSAACqAAAiAAEsAAA6AykDAyJlAyIHAyHLAyEVAAByAyGRAAHQAAEsAACOAAAUAyXXAyWjAyNRAAHSAyVHAyUVAyRBAAAoAyTLAAG6AACOAAEsAAAUAAA6AyjBAyijAyhhAygHAydVAAEaAyfLAABkAACOAAAUAABmAAA6AAFwAAEoAzPDAy2lAy1HAywBAyrhAABoAytXAAHkAyvpAAEwAAC-Ay0PAyzLAAAIAAAuAABGAAGeAzOjAzBXAzAHAy_LAy8hAACSAy-PAAAIAABGAAAuAAGeAzNBAzMLAzLHAzKhAzHVAAEaAzJPAAAIAABGAABmAAGeAAAuAACeAAA6AAEmAzoPAznHAzmDAzblAzYJAzXLAAAIAACsAzaLAAAIAACsAzjJAzgjAzfpAAFmAABIAziLAAAIAACsAzlLAAAIAACsAABKAABaAABAA9tFA2sHAztfAAEKA2pPA2AJAzxVAAB6A0JpAz4DAz1bAAEMAz3lAAE8AABiAz-BAz7ZAAG0Az9jAAGcAABgA0EbA0BZAAG0A0DjAAGcAABgA0GjAAGcA0IZAAG0AABgA1HbA0MDAAEMA0oXA0PBAAAwA0dLA0SZAAAuA0cRA0VTAADMA0bjA0YhAACyA0alAAA0AABoAABgAAEsA0nhA0iRA0hlAABmAAA4A0mjA0lZAABqAAEsAADOAAHGA1GhA01BA0sjAACUA00RA0zZA0wlAABYA0yLAAAuAAA4AABgAADOA1FlA1ARA05TAADMA0_LA08ZAAAuA0-jAAA0AABgAAE2A1EjA1DZAAA6AAEsAADOAAE0AAC-A1_lA1whA1ZjA1MBAACUA1ODAAB-A1YXA1RZAABqA1XRA1UTAADMA1WLAAA0AACsAAEsAAAiA1vRA1uZA1lXA1eBAAAwA1gDAAFQA1iTAAAgA1kLAADQAACsA1nTAAAgA1tLA1qDAAAIA1sBAADyAAAiAACsAABgAADOA1-XA1zBAAAwA19DA12jAAB-A18RA15LAAAIA17TAADMAACsAADOAADGAAC-AABIA2oZA2DVAAB6A2njA2YlA2HDAAHmA2NBA2KhAAB4A2MXAAAwAAF8A2PbAAA6A2XhA2UTA2TRAAAgAACcA2WXAABqAAAiAAF6A2mbA2fBA2cXAAAwA2ehAAB4AAF8A2hDAAEMA2lXA2khAABqAABoAAE0AABiAAA2AAFcA2rVAAB6AACCA5kDA4lPA4SJA27LA2yZAADwA20bAAEMA22fAAGKA26lA25jAAA0AABgAABiA4RlA2-bAAEMA3eZA3BjAAHmA3RRA3EVAAAMA3GpAAG0A3MBA3JTAAAgA3LfAABGAACsA3QXA3PhAAG2AAEaAAHOA3TpAAG0A3bBA3WXAAAwA3YfAABGA3ahAABoAAC-A3dVAAEYAADOA3wBA3rfA3iXAAAwA3kjAAHoA3oRA3nhAABoAABqA3qhAABoAABqA3thAABoA3vXAAAwAAF8A34RA3zpAAHMA33XA32hAAG2AAFiAAHOA4IXA3_jA38pAAGcA3-hAAG2AAFiA4BhAAG2A4HTA4GVA4FpAAHMAAFiAAC8AAAeA4QfA4PVA4MjAAHoA4OpAAHMAAHOAAFAAAD0AAA4A4UbAAEMA4elA4ZZA4YjAAHmAAA2A4dfA4cLAAGKAAAuAAFcA4kZA4jfA4iLAAGKAAA4AABiAAEyA5DJA4obAAEMA4slA4rpAAHMAADeA5CLA4vZAADwA5BfA5AVA4_pA4-jA41RAAASA47hA44BAABkA46TAAHqAAB0A49TAAHqAAB0AAA6AADeAACCAABiAAA4A5jjA5YZA5HlAAHmA5XVA5KRAACmA5WTA5NbAAEMA5RhA5QpAADYAADeA5VBA5UXAAAwAABmAAGMAADkAACCA5ifA5bbAAEMA5hVA5gpA5flAAHMAAEyAADeAACCAABGAAA2A9ElA6VbA6SPA5zJA5wLA5rjAAA0A5tZAAAuA5vfAACOAABgA5ypAAEEAAEIA6NLA6MjA59RA54VAACYA56ZAAA6A58fAACOAAFcA5_pAAEEA6FhA6CZAAA6A6EfAACOAAFcA6HfAACOA6LXA6KVAADaAACcAAC-AAA2A6RfA6QpAABIAAEIAAEGA6UpAAEEAADeA9DfA8aPA7XJA6aZAABGA66RA6rpA6eTAADAA6gVAAAMA6mBA6jXAAAwA6lhAAGaAAFeA6qhA6pXAAC-AAAiAAEaA6zBA6uTAADAA6yLA6xjAAA0AAFoAAEIA65hA64LA63jAAA0AAFoAAEIAAFiA7IBA7BjA6-pAAGcA7ALAAA0AAEIA7DXAAAwA7HhA7GpAAGaAAFoAABqA7WVA7RpA7MjAAGcA7QhA7PXAAC-AAAiAACqA7VLA7UjAAA0AAFoAAEIAADEA79ZA7qRA7bVAACmA7jBA7eXAAAwA7ijA7hhAAB4AAFeAAA2A7phA7ojA7nXAABqAAAiAAA2AAEaA78jA71BA7uhAAB4A7wXAAAwA70VA7zpAADYAAFgAACcA75hA74XAABqAAAiA77pAADYAAFiAAA2A8FBA8AXAAAwA8EhA8DpAAGaAAFWAAFYA8ZhA8YLA8PRA8OjA8LVAAFEA8NTAADIAADKAAA2A8XVA8WjA8VXA8UpAAC-AAFWAAAiAAA2AACcAAAuAAFaA9CVA9BpA8uZA8fRAACmA8nBA8ijAADYA8mJA8lLAAFOAAAIAAA2A8tLA8qJAAFOA8sjAADYAAA2AAAIA86BA85JA8yXAAAwA84LA81jAAA0A83hAAGaAABqAAAIAAAsA9AJA8_hA8-XAAC-AAAiAAGMAAAsAADeAACCAACKA9sPA9rfA9qpA9dJA9KZAABGA9ORA9NVAAAMAAByA9SbA9RLAACOAAA4A9YBA9VXAAAwA9XhAAGaAABmA9cVA9bjAAGcAAA6AAByA9pLA9gbAACOA9oZA9nVA9kRAACmA9mjAADYAAA2AAByAAEyAAA4AAEwAAGEAAESBEVHBCKDBAPPA-WbA99JA90ZAAAsA92fAACKA98jA95lAAB-A97LAAAIAAA4AABgA-LBA-AfAACKA-KZA-DVAACEA-JjA-GlAAA6A-ILAAAIAAA4AAA2AAFcA-VjA-SZA-PlAAA6A-RLAAAIAAA4A-UfAACKAAFcAAA2A_aJA-xZA-afAABGA-wlA-nXA-eBAADSA-gjAAB-A-iVAAEYA-kpAAE8A-mhAAFQAABUA-ppAAE8A-vhA-sLAAAIA-uBAABoAAGoAAC-AABiA_JlA-0jAAB-A-8BA-5XA-4fAABCAABgA-7hAABoAABqA_IXA_DRA_CfA_BhAAGIAABUAABgA_HfA_GhAAGIAABUAABgAABuA_ZfA_WBA_NXAABCA_VjA_SRA_RhAACUAABmA_ULAAAIAAA4AAA6A_YLAAAIAAA4AABiBAKlA_tBA_kXA_ffAABCA_jZA_ijAAFCAAA2AAFcA_mhAABoA_sZA_rjA_qfAAHuAAF8AAA2AAFYBADZBACjA_5RA_yfAAHuA_2XA_1hAABqAABUA_4LAAAIAAGoA_7fAAHuA__XA_-hAABqAABUBABLAAAIAAGoAAA2BAJXBAIfBAHhAAGIAABUAAFcAACeBAOZBANLAAAIAAA4AAEyBBvfBBuVBATbAACEBA_BBAWXAAAoBAoZBAdjBAaRAACmBAcpAADYAADeBAnJBAgLAAEQBAiRAACmBAmlBAlpAAE8AADeAAA4AAA2BA4JBAtlBAspAAE8AADeBA3jBA2LBAzRBAyhAABkAABmBA1hAABkAABmAAA4AAA6BA-jBA9lBA8pAAE8AADeAAEyAAA2BBNZBBMpBBDRAACmBBFlAAE8BBLLBBIJAAEQBBKjAADYAAA2AAA4AADeBBlXBBSlBBRpAAE8AADeBBkJBBjLBBcRBBXTAAEOBBbpBBahAAC-AABUAABEBBiTBBhhBBgpAAC-AADeAABUAAB0AAA4AAEyBBtJBBsLBBrlBBqjAAA0AABuAABsAAGoAACeAACCBB_JBB0bBBzVAACEAACCBB-lBB9LBB8VBB5ZAAEUBB7jAAA0AABgAACCAACOAABiBCJjBCIZBCHVBCEbAACEBCGpAADYAADeAACCAABGAAA2BDAbBC_lBC8PBChJBCSjBCRLAAA0AAACBCWZBCVLAAAuAAACBCgfBCdBBCaXAABCBCchAADgAABqBCfLAACOAAACAABgBC7jBC0BBCxfBCmhAADgBCoXAABCBCuRBCrVAACYBCtLAACOAAACBCwLAACOAAACBCzZAAA6AAFcBC2ZAAA6BC6LBC5fAACOAAFcAAACAAA2BC-pAAEEAADeAAA-BEUfBDxBBDEXAABCBDiJBDNPBDIZAABGBDMjBDLhAACUAAHcAAA8BDhLBDcZBDbVBDSRAACmBDahBDVjAAHUBDZpBDYlAAFOAAA-AADeAAHcAACCBDgjBDflAAA0AAA-AAA8AAACBDwjBDvZBDqVBDnRAACmBDphAAHUAAHcBDuPBDthAAHWAAHcAACCAAEmAAA2BELZBEKLBD7JBD2PAABGBD6lBD5pAAFOAADeAAA-BEJjBEERBD_VAACmBEDXBEChAABqAABUAAAiBEIXBEHhAABqAABUAAAiAAA2AAACBETJBESLBERjBEQlAAA0AAA-AAA8AAACAAEmAABMBFxPBFwfBE7JBE6pBEbZAABGBEhbBEelAABIBEgLAACOAAA4BEjjAAGcBE5DBE0BBEzlBEoXAAFSBEuRBErTAADABEtVAAAMAAAABEyTBExhAABoAABqAAHSAAA6BE4XBE3hAAC-AABUAABuAAA8AACaBFvVBFkLBE_bAACOBFHZBFCRAACmBFGpBFFjAADYAAA2AACaBFjDBFUBBFLXAABQBFTlBFSjBFPRAAFEBFRhAABoAAFYAAA2AAEyBFijBFhhBFaRBFZXAABSAACeBFgTBFfXBFepAAC-AACaAACeAADkAABUAAA2AAEmBFulBFtpBFobAABIBFsZBFrjAADYAAA2AAAuAACaAAA4AABOAABeAAAUBzUNBX9nBN6FBHTHBF4PAAAUBF6fAABeBGwJBF9VAABOBGJLBGAlAAA4BGCpAACaBGIbBGFZAAAuBGHjAAA2AADYAABIBGvbBGoZBGNDAAEmBGdBBGQjAAA2BGShAABUBGaRBGVTAADkBGXXAACeBGZpAACaAAC-BGcXAACeAABSBGnXBGglAAEyBGijAAA2BGmRBGlhAAFYAABoAAFEAABQBGuRBGrpAACaBGtjAAA2AADYAACmAACOBGypAACaBHSZBHNbBHMjBG3DAAA8BG9BBG6XAABuBG8hAABUAAC-BG_lAAA6BHLXBHGRBHDTAAHSBHFhAABqAABoBHKTBHJVAAAAAAAMAADAAAFSAAGcBHRlBHQLAAA4AACOAABIAABGBJfDBIqbBHXfAABMBH7BBHiZBHbJAAEmBHdLAAACBHfjAAA8BHhlAAA-AAA0BHkLAAACBH0JBHnjAAA2BHtRBHqXAAAiBHshAABUAABqBHzVBHwXAAAiBHyhAABUAABqAACmBH6PBH3lAAA-BH5pAADeAAFOAABGBIpXBIMJBH_jAAA2BIBZAAEmBIHVBIEPAACCBIGhAAHcAAHWBILRBIKhAAHcAAHUAACmBIiPBIPLAAACBIVZBISjAAA8BIUlAAA-AAA0BIXVAACCBIhRBIahAAHcBIgjBIdpAADeBIflAAA-AAFOAAHUAACmBIoZBIljAAA8BInhAAHcAACUAABGAABCBIslAAA-BIwPBIvpAADeAAEEBJMJBIzjAAA2BI7BBI6ZBI3LAAACBI5fAAFcAACOAAA6BI_fBI-ZAAFcAAA6BJLhBJKXBJFRBJELAAACAACOBJJVBJILAAACAACOAACYAABCAADgBJcjBJZZBJQfAABgBJUBBJTLAAACAACOBJYXBJXhAABqAADgAABCBJbLAAACAAAuBJeLAAACAAA0BLbPBJ8fBJtJBJkjAAA2BJmZAABGBJoVAACCBJsbBJrpAADeAADYAACEBJ5bBJwlAABiBJyLAACOBJ0VAACCBJ4ZBJ3jAABgAAA0AAEUBJ7VAACCAACEBJ-VAACCBLabBKvBBKiZBKLXBKEJAACeBKGLAAGoBKIlAABsBKKjAABuAAA0BKflBKOJAAEyBKQLAAA4BKYRBKTTAAB0BKVhAABUBKXpAADeAAC-BKeTBKbpAABEBKdhAABUAAC-AAEOBKhpAADeAAE8BKkpAADeBKuRBKtlBKoLAAA4BKsJBKrjAAA2AADYAAEQAAE8AACmBLZXBLIZBK5JBK0jAAA2BK2lAAEyBK4pAADeAAE8BLFlBK8jAAA6BK-LAAA4BLCRBLBhAABmAABkBLEhAABmAABkBLHpAADeAAE8BLUjBLLJAAA2BLTLBLSRBLPlAAA4BLRpAADeAAE8AACmAAEQBLYRBLXpAADeAADYAACmAAAoAACEBNVbBMSJBLjlBLgZAAEyBLiLAAA4AAAIBMBBBLsZBLnXAACeBLpfAAFcBLrhAABUAAGIBLujAAA2BL4RBL3fBL0XBLzLAAGoAAAIBL2hAABUAABqAAHuBMAfBL9XBL8LAAGoAAAIBL_hAABUAABqAAHuBMLXBMKhBMFZAAFYBMHjAAA2BMJfAAF8AAHuAABoBMRfBMOZAAFcBMQjAAA2AAFCAABCBM8ZBMllBMWfAABiBMaBBMZLAAA4AAAIBMkXBMdjAAA6BMhRBMgLAAA4AAAIBMjhAABmAACUAABCBM7jBM0BBMpXAABuBMvRBMsfAABgBMuhAABUAAGIBMxfAABgBMzhAABUAAGIBM4XBM3hAABqAABoBM6fAABgAABCAAB-BNUfBM_lAABiBNJXBNIpBNDhAAC-BNHLBNGBAAGoAABoAAAIAAE8BNTBBNSjBNRVBNQpBNPhAABUAAFQAAE8AAEYAAB-AADSAABGBNvJBNiBBNZjAAA2BNdZBNcfAAFcAACKBNhlBNgLAAA4AAAIAAA6BNufBNlZAAFcBNtVBNojAAA2BNslBNrLAAA4AAAIAAA6AACEAACKBN5ZBN4fBNzjAABgBN3lBN2LAAA4AAAIAAB-AACKAAAsBU8HBSFDBOmlBN_PAAESBOBfAAGEBODpAAEwBORJBOGLAAA4BOQbBOJZAAEyBOLVAAByBOPRBOOjAAA2AADYAACmAACOBOlZBOiRBOfbBOaBBOXVAAByBOZjAAA6AAGcBOeXBOdhAABmAAGaAAAwBOhLAAA4AACOBOkVAAByAAAMAABGBRWbBOpfAACKBPTPBOsVAACCBOupAADeBPCZBO3BBOyJAAAsBO0hAAGMBO2XAAAiAAC-BO5JAAAsBPBXBO8LAAAIBPAjBO_hAABqAAGaAAA0AAAwBPSRBPLBBPGLAAAIBPKJBPJjAAA2AADYAAFOBPRjBPOJAAA2BPQLAAAIAAFOAADYAACmBQXJBPyZBPrBBPYhAAFaBPaLAAAuBPkRBPdVAACcBPfjAAA2BPhXAAAiBPjpAAFWAAC-BPmjAAA2BPqVBPpTAADKAADIAAFEBPxXBPuhAAFYBPwpAAFWAAGaAAAwBQGRBP1jAAA2BP9BBP6hBP5pAAFiAADYBP8XAAAiAABqBQFhBQEXBQBVAACcBQDpAAFgAADYAAAwAAB4BQWVBQPBBQKhAAEaBQMjAAA2BQOXAAAiAABqBQVXBQSjAAA2BQUhAAFeAAB4AAAwAACmBRVZBQ2RBQpBBQcVAADEBQipBQfLAAEIBQhjAAFoAAA0BQojBQlhAACqBQnXAAAiAAC-AAGcBQxjBQwXBQthAABqBQvpAAFoAAGaAAAwBQ1pBQ0LAAEIAAA0AAGcBRGpBQ_BBQ6hAAFiBQ8LAAEIBQ-jAAFoAAA0BRFTBRCLAAEIBREjAAFoAAA0AADABRUTBRTVBROBBRLhAAEaBRNXAAAiAAC-BRSXBRRhAAFeAAGaAAAwAAAMAADAAABGBRaPBRZpAADeAAEEBR6JBRhLBRefAAEGBRgpAAEIAABIBRjjAAA2BRzRBRypBRthBRsfBRpXAAC-BRrVAACcAADaAACOBRxZBRwfAAFcAACOAAA6AAEEBR5VBR4ZBR3fAAFcAACOAAA6AACYBR-LBR9pAAEIAAEEBSEjBSDZBSCfAABgAACOAAAuAAA0BTFPBSoJBSJjAAA2BSVZBSMfAABGBSUbBSPVAACCBSRpAADeBSTlAAEyAAHMAAEMBSnlBSYVAACCBSmRBSbTAADkBSlbBSihBSfBAAGMBShXAABmAAAwBSkpAADeAADYAAEMAACmAAHmBTEbBTBlBSsLAAA4BTAZBSvfAABiBSxVAACCBSzpAADeBS1jAAA6BS_RBS6hBS5TAAB0AAHqBS-BBS9TAAB0AAHqAABkAAASAADwBTDpAADeAAHMAAEMBTZJBTYbBTPlBTKZAAEyBTMfAABiBTOLAAA4AAGKBTVZBTSfAAFcBTULAAAuAAGKBTXjAAA2AAHmAAEMBUxLBTclAAA4BUwbBURZBUABBT5RBTqXBTjfAAD0BTlVAAFABTpjBTopAAHOAAHMAAHoBT0jBTzhBTuTAAAeBTwVAAC8BTypAAFiAAHMAAG2BT4pBT3hAAFiAAG2AAGcBT_pBT8XAAHOBT-hAAFiAAG2AAHMBUGfBUFhBUEXAAF8AAAwAABoBUQXBUPjBUMRBULhAABqAABoBUOhAABqAABoAAHoAAAwBUvjBUgRBUfpBUYBBUXVAADOAAEYBUeXBUdfBUchAAC-AABoAABGAAAwAAG0BUuVBUtpBUoBBUlXAAHOBUnhAAEaAAG2BUsTBUrfAACsAABGAAAgAAG0AAAMAAHmAAEMBU7ZBU6bBU5fBU2lAABiBU4jAABgAAA0AAGKAAEMAADwBX8fBVBPBVAVAACCAAB6BVrJBVEZAAFcBVqVBVHjAAA2BVXlBVKbAABiBVSBBVRDBVOXAAE0BVQhAABoAABqAAEMBVWXBVVhAAF8AAB4AAAwBVpDBVkBBVjbBVchAAF6BVgTBVfXAAAiAABqBViRAACcAAAgAAA6BVohBVnXAAF8AAAwAAB4AAHmAAB6BX7VBXkpBWnbBVwlAABIBWAhBVzXAAC-BV_BBV2DAADGBV-jBV5RAADOBV9LBV8TAACsAADMAAAIAAB-AAAwBWYjBWDRAADOBWFZAABgBWPXBWOTBWJLAACsBWNDBWMBAAAiAADyAAAIAAAgBWXBBWWDBWVTBWULAACsAADQAAAgAAFQAAAwBWmBBWlDBWcXAAAiBWkZBWfRAAEsBWjTBWiLAACsAAA0AADMAABqAAB-AACUBXjDBXIXBWrhAAC-BW9BBWulAAE0BW0RBWxjAADOBWzZAAEsAAA6BW8TBW3LAAE2BW7ZBW6jAABgAAA0AAAuAADMBXHjBXARAADOBXCZAABgBXGlBXFLAAA4AAAuAABYAACUBXiBBXVLBXMhAAHGBXSRBXPjAADOBXRZAAEsAABqBXUlAAA4AABmBXhZBXYRAAEsBXgTBXbjAABgBXfhBXelAABoAAA0AACyAADMAAAuAAAwAAEMBX2DBXxBBXsbBXrjBXqZAABgAAG0AAGcBXwZBXvjAABgAAGcAAG0BX1ZBX0jAABgAAGcAAG0BX6bBX5lAABiAAE8AAEMAAB6AAEKBrHFBkYbBdXfBYaTBYDPAABABYFHAABaBYHDAABKBYTlBYMJBYLLAACsAAAIBYQjBYPLAACsAAAIBYSpAABIAAFmBYXJBYWLAACsAAAIBYZLAACsAAAIBa6ZBZHJBYeDAAEmBY4lBYhjAAA6BYvXBYkBAACeBYmLAAAuBYoHAAGeBYqhAABmBYuVBYtPAABGAAAIAAEaBYxHAAGeBYzLAAAuBY3hBY2PAABGAAAIAACSBY6HAAGeBZABBY9PAABGBY_LAAAuAAAIBZGhBZFXBZEpAAC-AAEwAAHkAABoBZvPBZKDAAEoBZmlBZZXBZOBAAFwBZQjAAA6BZShAABmBZUHAAAUBZYVBZXLAACOAABkAAEaBZbjAAA6BZlRBZeHAAAUBZgVAAEsBZkBBZjLAACOAAG6AAAoAAHSBZoHAAAUBZqLAACOBZuVBZtRAAEsAAHQAAByBarjBZylAAA6BaGDBaDRBZ2VAAEsBZ8BBZ5XAAAiBZ7hAACqAACSBZ-HAACKBaChBaBXAABqAAAoAAEaBaFLAAACAAHQBaaVBaJRAAEsBaTXBaSpBaNhAABqBaRBBaQLAAGoAAHQAABoAAEqBaZBBaYLBaXhAAGsAACSAAHQAAHkBaqHBapRBaiXBafBAAD0BahhAABqAABoBaoBBanLBamhAAGsAACSAACwAAHkAAAKAAByBa5RBa4pBazDBawlAABIBayVAAEsAACABa1lAABIBa3VAAEsAACAAAFmAAHSBdWjBbhPBa-DAAEoBbYlBbBJAACMBbNXBbEBAAFwBbMRBbHVAAEWBbJHAAAUBbLhAABmAAEaAAAgBbXRBbQVAAEWBbSHAAAUBbWBBbVLAACOAAEUAAAoAAAgBbaHAAAUBbgpBbfVBbeRAADOAAAgAAByAAEwBc_JBb8lBblDAAEgBbxXBbohAABmBbqBAAGkBbwRBbtVAAEWBbvLAAA0AAGqAAAgBb7RBb0VAAEWBb4BBb3hAAB2AACSBb6LAAA0AAHiAAAgBcWDBcLhBcABAAB2BcCXAAGwBcEHAACKBcKVBcJRBcIpAADOAAGgAAAgAAAoBcNHAACKBcRBBcQXAAAiAACSBcVVBcULAAACAADyAAEaBcsHBchBBcgRBcbVAAGmBcdXAAD0BcfhAAB2AACSAAAgBcrRBckVAAGmBcqXBcphBcoLAACyAACwAABoAAHkAAAgBc2BBc1VBc0pBcxhAAB2BczRAADOAAAgAAEwAAByBc-VBc9pBc8hBc7XAAC-AAHkAABoAAEwAAByBdVRBdUVBdDlAAEWBdRDBdKXBdHBAAAiBdJpAADOAAG0BdQhBdNBAACkBdPHAACKAADSAACSBdTpAADOAAG0AAEYAAAgAABWBhfZBfyXBePJBdcBAACeBdeDAAEmBd-HBdrTBdiPAAAUBdkLAAAuBdmVAAAABdqlBdphAABmAAGqAACwBdxjBdulAAA6BdwhAABqAABoBd9RBd0PAAAUBd2LAAAuBd4VAAGmBd8hBd7lAABmAACwAAGqAAHSBeOlBeBhAABmBeDLAAAuBeNPBeMVBeHTAAAEBeJjAAA6BeLRAAAMAADsAAEaAAAIAAGEBfFPBeSHAAAUBeoDBeVBAAAiBeXLAAACBedhBeajAABqBeclAABmAAA0BenVBegRAAEiBeiTAAAEBemjBellAAA6AAGWAADsAAEaBfElBerjAAA6Be1TBeuVAAAEBeyBBexLAAGoAAG6Be0hAABmAAEaBfDRBe8BBe5LAAGoBe7VAAG-AAG6Be-hAABmBfCLBfBVAAG4AAEaAABkAAHSAAGEBfxjBfIlAAA6BfgDBfLBAAAiBfVRBfOLAAACBfUVBfRHAADEBfThAABqAADyAACwBffTBfeVBfZHAAAABfbhAABqBfdLAAACAADyAAAMAADABfwHBfrRBfoBBflVAAFABfnLAAGoAACwBfqhAABqAABoBfvTBfuVAAAAAAAMAADAAAGEAAF2Bg4HBf1PAAAUBgTJBf4DAAEmBgShBgNBBf8jAAB2BgETBf_LAAAuBgBVAAAABgDlAAHCAACwBgGLAAAuBgMRBgJVAAGmBgLlAAHCAACwAAHSBgRlBgQLAAAuAABQAAE0AACSBg3jBg2hBglDBgeRBgZLAAACBgbVAADEBgdlAAA6AACwBgkTBghLAAACBgjVAAAAAAAMAADABgzBBguRBgpLAAGsBgrVAAC8BgtlAAA6AACwBgyTBgxVAAAAAAAMAADABg1lAAA6AAE0AACSAAF2BheBBhdhBhGDBg9JAAEmBg_jAACqBhFPBhCLAAACBhElAABoAAA0AAF2BhclBhJJAAHCBhZPBhMLAAFkBhSTBhPVAAAEBhRjAAA6AAG6BhYRBhVVAAHABhXjAAA6AAG6AAG8BhbjAAA6AAF2AAGEAACSAABCBkXjBjeJBi3XBiGDBhlLAAACBh5VBhsPBhpTAAAEBhrRAAAMAAAgBhuhAAGwBhwBAAAiBh2HBhzRAAGmBh1TAAAAAAAgBh4lAAEgAADyBh7lAAEgBiFRBiEPBh_HAAAUBiBBAAAiBiDhAAGwAAEaAACwAACmBigHBibRBiKPAAAUBiMVAAGmBiULBiPlAAA0BiRBAAGoBiThAACyAABoBialBiXBAAGkBiZhAABmAAGqAACwBifVBieTAAAAAAAgAACmBi2lBijLAAA0BivRBiuPBinTAADkBipBAAGkBirVAAAMBithAABmAAEaAAAIBi1VBi0PBizTAAAEAAAgAAAIAACmAAGEBjZHBi6PAAAUBjYhBi9BAAB2BjNDBjIRBjBTAADkBjDlAAEgBjFVAAGmBjHLAAACAACwBjMVBjLTAAAAAAAgAACmBjXlBjSRBjRLAAA0AABQBjWVBjVTAAAAAAAgAACmAAE0AACSBjdBBjchAAB2AACSAABCBkWPBjhHAAAUBkFXBj0DBjlLAAACBjzlBjsVBjpRAAEcBjrTAAAEAAAgBjyRBjvBAAAiBjxhAABmAAEaAACmAACoBkElBkDLBj-RBj5VAAFEBj7BAAGoBj9hAABmAAEaBkCVBkBTAAAEAAAgAACmAAEQAAGEBkVBBkODBkNhBkKLAAACBkMlAABoAACoAACSBkUlBkThBkSLAAFkAAEQAACSAAGEAABCAABGAABWBrGlBnPPBkcHAAAUBmQDBlHTBkyJBkhjAAEgBkjfAABABkxZBksXBknBAACeBkpVAAAEBkrhAAFIAAEaBkwBBkvhAABoAACSAABCAABWBk0LAAACBlGjBk_XBk-ZBk5BAAFCBk7VAAAEBk9hAABqAAEaAAAuBlBfAABABlFBBlEhAABoAACSAABCAAE-BlxjBlKJAAEgBlWBBlNLAAACBlVRBlSXBlRZAAFCAAAuBlUhAABoAACSAAFGBloXBlhRBlaVAAEcBlghBldLAAACBlfZAABqAAAuAAEaBlnZBlkhAABqBlmLAAACAAFGAAAgBlwVBlrRAAEcBlvfBluLAAACAAFGAABCAAAoBmPZBmEXBl5BBl2JAACeBl4LAAACAAE-BmBJBl8hAAFIBmARBl_VAAAMAAEaAAHSBmDLAAACAAE-BmOhBmHBAABoBmNfBmKJAABGBmMLAAACAAE-AABCAACSAABWBmyBBmjZBmifBmVTAABABmXXAAFwBmhhBmaJAABGBmcLAAFkBmgRBmfVAAEsAACEAAFGAACSAACKBmxjBmwVBmnTAAAEBmrJBmqRAAAMAAAgBmvLBmuRAAFEAAAgAAAuAACEAABWBnOhBnNXBnCZBnBfBm4JAABGBm6TAABABm8jAABqBnARBm_VAAEsAACEAAHSAACKBnMjBnLVBnGTAAAEBnKRBnJpAADOAAFuAAAgAACEAABWAAAiAAFsBopJBnoDBnTLAAACBnlZBncXBnbfBnYBAACeBnapAAFMAAFKAACOBnkfBnfHAAGeBnjhBniBAABoAAD2AACSAACOBnnjAAEgAABWBoSHBn3fBnsTAABaBnuZAAGeBn2jBnxLAAA0Bn1VBn0RAAGmAAAgAADaAABWBoHhBoGLBn7jAAA0BoFZBn-BAAFkBoCTBoBXAADQAAAiBoEXAADQAAAiAABWAACOBoRXBoQBBoLZAACeBoPjBoOLAAA0AACOAABWAAFsAACSBoeBBodLBoWjAAA0BocZBoZXAACeBobhAAFkAACSAABWAAAIBooXBonhBomLBojZAADQBoljAAA0AABWAAAIAAFsAAAiBqjLBp0jBotDAAACBplHBpCTBo5BBoyfAABaBo4ZBo1XAAF4Bo3hAAFkAACSAABGBpBhBo8VAAAABpAZBo_XAABqAAAiAAEYAAFsBpYRBpPhBpGBAAFkBpKZBpJXAABqAAAiBpOVBpNpAADOAAG0AAEYBpXBBpWXBpTZAAF4BpVfAAD0AABGAACSAAFsBpkZBpfhBpcXAABqBpeBAAFkAAAiBpjBBpiXAAF4AACSAAFsAAAgBptBBpsZBppXAAF4BprhAAFkAACSAAAsBpzXBpyZBpxhAABqAAFsAAAsAAAiBqiZBqhpBp4DAAACBqGHBp7TAAGABqFRBqEfBqBBBqAVAAEsAACABqDVAAEsAACAAAF2AAHSBqUhBqTfBqSVBqLRAAEsBqRTBqOBAAFkBqQXAAC-AAAiAAF0AACAAACKBqgBBqfXBqeVBqdfBqaRAAEsBqcTAAFyAAF0AACKAACAAACQAACUAAFmAABWBrFZBrEjBqzXBqyfBqxVBqqRAAEsBqwTBqtHAAAABqvDAAHwAAAIAAFGAADaAACOBq9HBq8VBq7fBq4TAAAABq6RAAEsAAFGAACOAADaBrDBBrCDBrBhAABoAACSAAAIAAD2AAE-AAAuAABcBxxHBvYDBtVbBsSZBrNfAACKBrxXBrQBAAAiBriJBrhhBrUPAAAsBrWlAABmBrYLAAAuBrgVBrbRAADEBrdTAADKBrfjAABqAADIAACwAABUBrsPBrrhBrmlAABmBroLAAAIBrqjAABqAAA0AABUBrwjBrvhAABqAABUAAF2BsRhBsQBBr1jAACqBr9PBr4JAAAsBr6LAAAIBr8lAABoAAA0BsPJBsGTBsBLAAAuBsDVAADKBsFlAABoAACwBsORBsJlAABoBsLLAAAuBsNVAADEAACwAAHSAAF2AAAwAACSBtUjBsVfAACKBs5XBsuJBsdPBsahAACQBscBAAAiAABUBsrhBskVBshTAAC2BsjRAAC0AAAgBsqRBsnlAABmBspLAACyAACwAACmBstBAAAiAABUBs4PBsxLAAAIBs3lBs0BAAAiBs2hAABmAABUAACoAABGBtThBtSBBtLJBs-PAACUBtGRBtBLAABkBtDVAAC8BtFlAABoAACwBtKVBtJTAAC6AAAgAACmBtRPBtOLAAAIBtQlAABoAACoAABGAAAwAACSAABWBvXlBumPBt7jBtaJAAB-BtkBBtdLAAAIBthXBtgZAAFCAAAuBtjhAABoAACSBtwTBtnLAAAIBtppAABEBtvhBtuZBttXAABqAAAwAAAuAABUBt6XBt5hBt0ZAABqBt4RBt3LAAAIAAAuAAAgAABUAAAwBulZBuSTBuPJBuAfAABABuIXBuDRAADkBuFBAADSBuHhAAFQAABUBuOhBuLRAADkBuNBAABoAAAwAACSBuRLAAAIAAE-BugXBuZBBuWJAADSBuYLAAAIAAE-BufhBucJAAFQBueLAAAIAAE-AABUBukhBujBAABoAAAwAACSAABWBvAJBu3LBu0ZBuvXBusBAAD4BuuhAADQAABUBuzhBuyBAABoAAAwAACSBu2jAAA0AABWBu7XBu6pAAE8AAFKBu_hBu-BAABoAAAwAACSBvSjBvNZBvIXBvFBAAFCBvHhAABqAABUBvMhBvLBAABoAAAwAACSBvRVBvQpAAE8AAG0AAEYBvWZBvVpAAE8AAFmAABWAABcBxwbBxvlBw0jBwLPBvqJBvffAACMBvlXBviBAADqBvkhAABmAABUBvphBvoBAACUAAAwAACSBv2XBvzLBvuBAAD2BvwfAACOBvyhAABmAABUBv1ZAAA6AADwBv8fBv5LAACOBv7ZAAA6AADwBwKhBv_ZAAA6BwJBBwERBwDLAADyAADwBwIVBwHTAAAEAAAgAACmAAAwAACSBwdLBwOJAAA0BwQZAAA6BwWRBwVfBwUVAAEWAAEYAABGBwcVBwbfBwaTAACsAAAgAABGAAAMBwzfBwiVBwhpAABIAAEABwkZAAA6BwyJBwtBBwsTBwphAADuBwrRAADkAACmAADiBwxXBwwhAABmAABUAAAwAADwAAGKBxuZBxhPBw-fBw5TAABABw7JAABGBw9LAACOAAGuBxMXBxFJBxCBAADSBxEhAABmAABUBxLLBxIBAAD2BxKhAABmAABUAAGuBxghBxZTBxUJBxRRAADkBxTBAAHKAAAwBxYLBxXBAADyAAAwAAGuBxfBBxcJAAHKBxeLAADyAAGuAAAwAACSBxpJBxkLAAAuBxofBxnpAABIAAEAAAGKBxtpBxsfAABIAAF2AAFmAABWAAA-AAEMBzTfBzSVBzRpByebByPPBx4TAAAEByKjBx7lAABIBx9RAADOByDXByAJAAGcByCLAACOAAHQByJBByGJAAGcByILAACOAAHQAAAwByOZByNRAAEsAAHSAABWByRlAABIBydDByYBByVhAADGByXXAAAiAACSBychBybXAAC-AAAwAABUAAA-BzQDByvTByiPAAAEByqBByplBymXAAFSByohAABoAACSAABcByuXBythAAC-AABUAAAwBy1RByyjAADOBy0ZAAEsAABWBzPlBzEXBzDZBy-JBy7BAAFSBy9hAAC-AABUBzABAAFSBzChAAC-AABUAAAgBzOBBzNjBzKJBzJhAABoAACSBzMhAABoAACSAAHSAAAwAABcAAEMAACaAABOAABeCFmPB-jJB4oLB2JHBzaDAAAIB06bBz5lBzejAAA0BzgZAAAuBz4nBzjfAABiBzlVAACwBz3RBz2pBzpFAACaBzvhBzsBAADyBzuXAABmAAAwBz1BBzyTAAEqBz0XAAD2AABqAAB4AADYAACmAABWBz7ZAAAuB0zjB0UnBz_pAAFmB0BfAACOB0DVAACAB0TRB0KBB0HhAACUB0JXAAD2AAC-B0SFB0NTAADMB0RXB0QhAACyAABoAAFSAAHMAACmB0qXB0fRB0YBAAD2B0eFB0bTAADMB0dhAACyAABoAAA-B0hBAAD2B0pFB0oTB0lfAABaB0nVAAAAAACmAAAgAAA-B0yFB0tfAACOB0xBB0whAACUAACSAAE0AAA-B05FB04nB03pAACaAADYAABWAAHmB2ClB09jAAA0B2BFB1knB1BVAABOB1DfAABeB1ZRB1GpAACaB1QhB1JBAABUB1LTAADMB1PXB1OZAADQAADYAAAiB1YBB1TTAADMB1XXB1WZAADSAADYAAC-AADGB1jZB1ghB1dBAABUB1fpAACaAADOB1ipAACaAADOAACmB2AZB11TB1ofAABGB1whB1rRAADMB1tBAADyB1vXAADQAAAiB10BB1zXAADSAACSAAFsB17hB14XAADQB16BAADyAAAiB1_BB1-XAADSAACSAAFsAABWAAEMB2InB2HFB2GpAACaAAEEAAEMAABcB25fB2MbAACOB2qnB2PjAAF2B2VVB2SlAACwB2UZAABGAAA6B2pDB2gBB2dlB2aXAABQB2cFAAA-AAB6B2fZAABGAAA6B2iZAABGB2oRB2nFB2mpAAEAAADYAAB6AACmAACEB24lB2xVB2ujAAA0B2wZAABGAABWB23FB20ZAABGB22jAAA0AABWAABOAABcB4nFB3snB3FjB2-DAAGuB3EbB3BlAAA0B3DpAAFmAAE8AACKB3jbB3cXB3JZAAAuB3TVB3MhAAHaB3QDB3PBAAAiAAHWB3SlAACwAAHuB3bRB3apB3XBAAHgB3ZhAAHeAAHUAADYAACmB3iBB3fZAAAuB3hhAABUAABqAABCB3nlB3mDAAA-AACKB3rDB3qpAAEAAABIAACKB4KlB3vjAAA0B4JZB4AXB3zbAAAuB3_DB32BAAD4B34hAADQB3-VB37TAADiB39RAAAMAADsAAEaAACKB4IhB4HBB4EDAABoB4GbAAAuAACKAABCAACSAABWB4mbB4lDB4OZAAAuB4kjB4fXB4WVB4TTAADiB4VRAAAMAAAgB4eRB4ZpAAGcB4bBAAAiB4dhAACyAAEaAACmB4jBB4ihAABkAACSAABCAABWAAGEAABcAAEKB66HB6VnB5gFB4tfAABeB4vpAACaB4xVAABOB5fbB5IZB5HlB42DAAAsB48BB45XAABsB47hAABUAAC-B5GXB4_jAAA6B5FRB5CTAAB0B5EhAABmAAHsAADOAAAqAAGQB5eRB5dlB5UXB5NBAABsB5PDAAA-B5RTAADMB5ThAABmAAHsB5cjB5XDAAA-B5bBB5ahAABUAAC-AAAqAADYAAGQAACmAAAmB6UDB5tlB5sbB5lfAABiB5njAAB-B5pZAAAsB5rpAAEwAADYAAAmB6TbB5yjB5xpAAFmAAGQB50ZAAAsB6EBB59RB58pB55hAAFiB57XAAAiAABqAADYB6DVB6AhAAEaB6CXAAAiAABqAACmB6MRB6LhB6KXB6JpAAFgAADYAAAwAAB4B6SXB6RhB6QVAAFeAACmAAB4AAAwAAAmAAACB65lB64bB6njB6aDAAB-B6iBB6dfAACMB6fXAADqB6hhAACUAACSB6mXB6lhAABmAAHGAAAqB63ZB6qDAAAsB6yBB6tfAABGB6vXAADSB6xhAAHKAACSB62hB61XAABmAAAqAAHGAABWAAAmAAA4B94DB8pnB7ifB6_jAAF2B7hbB7CFAABMB7UBB7FlAABiB7JRB7IVAAAMAAB6B7TVB7MhAAF6B7STB7PZAABGB7RXAAAiAABqAAGOAAB6B7gVB7XZAABGB7fpB7aRAAAMB7eXB7dhAAC-AAB4AAAwAADYAAB6AAAmB8oFB8nbB76jB7nZAAA8B7pVAACAB7xXB7wRB7tpAAFmB7vlAAA-AAGQAACmB75BB74RB71pAAFmB73hAABUAAC-AACmAAAoB8UXB79lAAA-B8JRB8IpB8BBAAAiB8DVAAAMB8FZAAGUB8HhAAHcAAHUAAGQB8TVB8STB8NZAAEkB8PBAAAiB8RhAAHcAAHWAAGOAAGSB8mBB8dRB8YhAABUB8cpB8bZAAGUAABqAAC-B8jZB8glAAA-B8ipAAGUAAGQB8lhAABUAABqAABCAAAmAAEKB9rFB9qbB8zfB8ylB8vjAACMB8xZAABGAABWAAA4B9dXB9GjB9FlB84ZAAA6B8-VB87RAAAMB89TAAEeAAAgB9ERB9BBAAAiB9DhAABmAAEaAACmAAA4B9cZB9RRB9KBAAAiB9MVAAAMB9QhB9PlAABmAAA4AAEaB9blB9UBAAAiB9WhAABmB9aVB9ZTAAEkAADsAAC8AAA4AABWB9pBB9ohB9jjB9ilAABoAAA4B9nZB9mlAABoAAA4AABWAACSAABCAAAmB93fB92VB91pB9wRAAAMB90bB9zlAABIAAA4AAAmAACaAABOAABeB-ifB-hVB-apB99jAAGcB9_RAAAMB-ZbB-ClAABIB-YnB-NXB-GhAAC-B-MFB-LTB-KBAAFyAABoAAGOAAACB-XBB-WFB-VTB-SZAABGB-UhAABUAABqAAGOAAACAAAqAAA4AAAmB-gnB-flB-ebAABiAAAmAAE8AAEIAAAOAAHYCENLCEMZCBnbB-ofAACOCAQHB_jXB-sBAAD2B_OnB-vDAAAIB-3VB-yhAAHaB-0FAABOB-2lAACwAABoB-9hB-6jAABqB-8pAAHeAADUB_JFB_IRB_HlB_CTAAB0B_EjAAA6B_GpAACaAADUAABoAAAQB_NjB_MlAAA6AABoAAB2B_ijB_ZRB_SVAAG4B_UhAABqB_WDAAAIB_YlAAA6AABoB_bhAABqB_hFB_gVB_fTAAAAAADkAAAQAABUAAA2CAFnB_mDAAAIB_8hB_vBB_qVAAEaB_sjAAGCB_upAAFiAADUB_7FB_yVAABOB_0pAACaB_6RB_5jB_4lAAA6AAFSAADUAAAQAAAwCAEjB__lAAA6CADFCACpAACaAAC-AAG2AAAyCAPhCAOjCAJBAAGCCALDAAAICANlAAA6AAE0AAA2AACSCBmFCBRXCA-nCAlDCAWBAAAiCAYhAAHcCAajAAA8CAgVCAdTAADiCAfRAAG4AADkCAkRCAjpAAEAAADUAAAQCA3lCAohAABmCAyRCArjAAA6CAtBAABsCAvVAACwCAxTAAB0AAC6CA0jAAA6CA2VAACwAAAQCA9jCA6hAABqCA8BAABuAABoAAGGCBQjCBBlAAA6CBPDCBKRCBFBAAAiCBHVAAG4CBJhAABqAAEaCBOVCBNTAADiAADkAAAQAAGEAAA2CBlBCBcnCBVhAABUCBbjCBYDAAA8CBalAAA6AAGIAAAyCBkhCBjjCBgDAACqCBilAAA6AAGEAAA2AACSAABCAAEKCDxlCCgDCBrHAAAICCLFCBunAAA-CCKjCB9XCByBAAFCCB4VCB1RAAFECB3TAADiAADkCB8RCB7hAABqAAEaAAAQCCDVCCATAADiCCCRAAFEAADkCCJBCCIRCCHhAABoAACSAAAQAAAoAAA2CCfVCCefCCPnAACwCCdjCCSRAAEsCCYBCCVXAABQCCXhAABoAACSCCchCCbXAABqAAAwAABUAAA2AAEKAAB6CDUHCDTFCC4nCClVAABOCCnfAABeCCppAACaCC3jCCwBCCtXAABuCCvhAABUAAC-CC2RCC1XCC0hAABqAADGAAAiAAAQAADUCDSjCDFBCDARCC9XAAF-CC_hAADyAACSCDCXAAF-CDEhAADyAACSCDRhCDMRCDJVAAFECDLXAABqAAAiCDQTCDPVAAAAAAAQAADkAAFsAAA2AAEMCDwFCDvVCDYnAACwCDujCDlXCDcRAAFECDehAABqCDkBCDjTCDifAAFyAACKAADkAAFsCDtBCDoRAAFECDshCDrTAAFUAADkAACSAAAiAAA2AACEAAEMCD_DCD-jCD9nCD2HAAAICD4fAABgCD8FCD7pAAEAAABIAAEKAABcAADWCELnCEKFCEFHCEEpAACaAAEECEJfCEIjAABgAADWAACKAAEMAABcAABwCFlZCFkbCE1DCEglCEdnCEUfAABiCEaHCEXpAAEwCEZjAAA6AADUCEcFAAA-AAEKCEfjAAA6AAA2CE0jCEznCEkFAAA8CEwHCEtBCEohAACqCEqfAABgCEspAAFoAAGQCEvpAAFoAAGQCEyfAABgAAEKAAA4AAA0CFTlCFKHCE5jAAA6CFJnCFIFCE9fAABeCFDhCFABAABUCFCpAACaAADUCFHXCFGpAACaAADUAAAyAAACAAA2CFSfCFRVCFOjAAA6CFQnAABiAAA2AAAOAAHYCFjnCFiFCFdHCFcjCFZfAABeCFbpAACaAAGQAAA0CFhjCFgfAABgAAHYAAA0AAACAAA4AAAmAABwCI0JCINLCG4HCGRnCGQfCF5DCFulAAGECFwFAABeCFybAACKCF0ZAAEQCF4VCF3jAAG6AAA6AAAGCF7FAABeCF_lCF-bAABiAAEMCGPpCGGhCGDXAAC-CGFBAAFiAAAwCGKZCGJbAAAuAAEMCGOBCGNXAAD0AAG2AABoAAD6AACICG3fCG2pCGblCGWZAAFOCGaVCGZjAAA0AABWAAAGCG1bCGeDAACKCG0VCGzFCGiTAAAACGsXCGlZAAAuCGrjCGohAACyCGqBAAD0AABoAABWCGuZAAAuCGyjCGxRAADOAAAgAABWAAA-AAAGAABcAADeAACICIMFCHxnCHwfCHZbCG-lAABiCHADAABMCHCZAAAuCHSXCHRpCHGhAAC-CHQVCHPjCHKRAADOCHOBCHNTAAFyAAAgAABoAAHIAAAGAAD6CHYBCHXpCHWhAABUAAHEAAD6AAECCHvDCHclAAA-CHejAAGuCHupCHtVCHoXCHjhAAC-CHnZCHmBAAD4AAD8AAA6CHshCHrBAABUAAECAABmAAAGAAD6AACWAACICILpCIKfCIJVCH6lCH3jAAA0CH5ZAAFOAABWCIIbCIHDCICXCH_BAAAiCIBhAAC-AAGMCIGhCIFBAADGAAECAACSAAESAABcAAAGAACIAADeAAAUCIzbCIgDCIXnCIWfCITHAACKCIVFAABMAAAUAACICIfVCIefCIdpCIclAABIAAA4AADeAACIAAAGCIyHCIxFCImnCIlfAABeAACICIwVCIvpCIufCIrTAAAACItlAABIAAA4AACIAADeAAAGAAACAAAIAAAmCLiVCLhfCLgpCKBHCJUnCI7FAABOCJFDCI-lAAByCJAbAACKCJEjCJDZAABgAABwAADWCJTZCJIjAABgCJOhCJLBAAEaCJNXAAC-AAAwCJSbCJRlAABIAAEgAAEMAABwCJibCJXlAABICJhjCJaDAACKCJgFCJdTAAAACJfRAADOAADkAAA-AAA2CKAZCJ_jCJwXCJnRAADOCJvTCJqFAAAACJuDCJtlAAE8AABcAAEMAADkCJ2FCJzTAAAACJ1RAADOAADkCJ-BCJ5RAADOCJ9lCJ8DAAE8AAEMAABcAAAwAAA2AABwCKxbCKElAABICKgDCKXBCKIhAADGCKWZCKTjCKMnAABgCKORAADOCKSTCKRFAABKAAAUAADkCKVXAAAiAAAyAABwCKfXCKahAAC-CKeFCKdnAABMAAGMAAAUAAECCKwjCKpXCKonCKlhAAC-CKnZAABgAABwAAESCKvBCKunCKtZAABgAABwAAESAAECAAB-CLfDCLeZCLPjCLCXCK3hAABqCK_BCK6lAAFCCK8RAADOCK-nAABgAABcCLBnAABgAAGMCLOBCLFRAADOCLHnAABgCLNlCLMTCLLFAAHwAAAUAADkAABcAAECCLdlCLYXCLXnCLUBAAE0CLWhAAC-AACUAAA2CLcBCLbhAABoAAAyAAECAADWAABwAACWAAD6AACIAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0284


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0284

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0284
