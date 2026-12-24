module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0269

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1664, 1984, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 68, 72, 80, 130, 132, 136, 144, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [68], [72], [65], [132], [260], [130], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1548, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1642, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨33386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17574, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49318, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064972, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065126, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55445, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1071253, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1579157, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨940, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨1702, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1952, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6965, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨11013, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨33446, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1290, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨197429, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨10341, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196693, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨525324, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525478, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1440, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557222, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨565254, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨327683, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨10243, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1148928, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1073162, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418960, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1388, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨17760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨17670, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨787712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1049280, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589829, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨786438, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525664, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨6195, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨35427, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨352261, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨234083, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨20636, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨417948, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨18437, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨215196, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [72]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430688, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨217093, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨17420, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434768, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨24748, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨346284, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨41728, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨238163, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨208899, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨413868, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20534, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198233, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413702, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨13712, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨590857, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573030, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34825, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346118, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨346208, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨346880, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨328453, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨11881, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1583209, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1311238, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨345349, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1114629, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨25856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨399363, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53392, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414464, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨394140, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨655516, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787200, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨209065, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨804867, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1329155, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨410960, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1180240, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨393302, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨10409, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨19715, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨18633, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨442458, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446474, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11941, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33546, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1583269, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245849, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35333, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨970, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨217289, ⟨[(0,6), (4,6), (3,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨214355, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨787466, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310730, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21402, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨217859, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨218121, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19203, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨215962, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨216208, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247952, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨347146, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378890, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1312000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334748, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨231568, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430090, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨589923, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨403609, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨6297, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨12442, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨340121, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨13212, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [72]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656282, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨1716234, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668416, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨668682, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049354, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601098, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207002, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667654, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨798876, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨661509, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨596124, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨6229, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨787616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11529, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13660, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨210185, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208220, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596048, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨12374, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨591011, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36956, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19619, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340053, ⟨[(0,6), (3,6), (1,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨798800, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨403541, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨394588, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41478, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨206934, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨600070, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1114309, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨11717, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1478, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13914, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208474, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138691, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨614403, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327781, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨399461, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨399529, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨230291, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069200, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630787, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1061776, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨597136, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1585302, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525574, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨655414, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨37430, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨559109, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨34979, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696368, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨35013, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430240, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208997, ⟨[(0,6), (3,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨362506, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602195, ⟨[(0,6), (2,6), (1,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1585242, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13136, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨600266, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24778, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨362694, ⟨[(2,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333910, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨333978, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨394902, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442518, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41158, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310918, ⟨[(2,6), (3,6), (3,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7829, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656442, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21562, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329157, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799888, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨786634, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨796677, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨796873, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BOOdAdXFANeDABNHAA2PAAHLAAAmAAJNAABgAALbAABaAAtlAAOnAACCAAgJAARZAACUAAZRAAUTAAAuAAWVAAA2AAYfAAAOAACmAAbfAAAOAAfTAAeVAAAAAACIAAA4AAmRAAjTAAAuAAlfAAAOAACmAAofAAAOAAsTAArVAAAAAACIAAA4AA1nAAwfAAAOAAyVAABGAA0pAAAUAAGSAAFaAA4bAABaAA6VAACoAA8fAAAOABIlAA_pAAAUABHLABCNAAAGABGTABFnAACCAAAgAAAEAABUABMnABLpAAAUAAGSAAH6ABPbAABaAFbPABkLABTVAAAQABVfAAASABXpAAAWABjlABeBABbhAABcABdXAACYAABkABihABhXAADWAADUAAEwAAGSAB4NABnpAAAcABpfAAD8AB3lABsVAAAkAByBABvXAACYABxhAABcAABkAB2hAB1XAADWAADUAAEwAAGSAEKlAC7RACYBAB9XAACYAB_TAAAuACLZACCjAADIACIJACFVAAB6ACHfAADyAACmACKnAACCAADMACNnAACCACXJACWfACRVAAB6ACTjAAHqACVhAABcAACcAACmAABEACanAACCAC2JACppACeZAAG4ACgTAAAuACofACjVAAB6ACnXACmhAABeAADOAADeAACmACxfACsZAADyACwhACvXAADWAADgAAEwAC1XAC0hAADWAAEwAADUAC6jAC5ZAADIAABEAADMADfXAC-BAACYADAhAADWADQZADDjAADIADLJADGfAADyADKTADJVAADsAAD-AAA4ADPTADOnAACCAADMAAA4ADeTADTnAACCADdVADcJADXjAAHoADbfADapAADiAAEwAAC8AABEAACIAAA4ADxZADijAADIADuJADlfAADyADtTADopAADiADsBADrVAADsAAD-AADUAAA4ADwnAACCAADMAEJTAD0nAACCAEIJAD_BAD8jAD5pAADiAD7VAAHoAACIAD-hAABcAACcAEHVAECjAAHoAEGfAEFpAADiAADgAADUAACIAABEAAA4AFanAElZAEOjAAB0AEkJAERfAADyAEXXAEUBAACYAEWhAAB4AADGAEfRAEaVAAB6AEeBAEdhAACAAACaAADUAEjTAEipAAG4AAGSAAA4AABWAFDXAE8fAEpBAACYAErhAAB4AE1RAEuVAAB6AE0JAEzjAEypAADwAAEwAABsAABEAE7JAE6jAE5pAADwAAEwAABsAABEAFCTAE_BAACYAFBhAAB4AADGAACmAFZhAFORAFHTAAAuAFNfAFKVAAB6AFMBAACAAADeAACmAFYTAFRBAACAAFXVAFWJAFVjAABwAABsAABEAAF8AAA4AACaAAFaAJZlAHmBAFfXAACYAGJRAFinAACCAFkhAABcAF4jAFtNAFoJAAEOAFqZAADIAFsLAAAGAABEAFvTAAAuAF3pAFyZAADIAF2JAF1VAAB6AAAEAAGEAAAgAGEJAF9NAF8ZAAEIAACcAF_TAAAuAGDfAGCVAAB6AAAEAAAKAGINAGHLAAAGAABCAADMAGxLAGMNAAAGAGcJAGPjAABWAGVTAGSZAAC-AGUhAABcAACcAGXnAACCAGbfAGaZAAC-AAFmAAAKAGmTAGfnAACCAGljAGiZAADIAGkhAABcAAGEAADMAGwZAGpjAADIAGvpAGufAGtnAACCAADMAAAKAAB-AAHaAHPTAG0hAABcAHKJAG9jAG4NAAEOAG6nAACCAG8pAADiAAAgAHJfAHIZAHBNAACQAHDnAACCAHHVAHGpAADiAAAgAABOAACcAABUAHOjAHNZAADIAABEAABCAHlfAHkNAHXjAHUZAADIAHWJAAEOAABEAHfJAHeVAHbZAAEIAHdhAABcAACcAAAsAHjVAHihAABcAABCAAAsAAA4AAAMAIULAHpNAAAGAHrnAACCAIThAH-TAHvXAADWAH5JAHyRAAAuAH0ZAAC-AH4fAH3pAADiAAAgAADUAH9jAH8ZAADIAAFWAADMAISpAIBXAABeAIRfAIQVAIFRAAB6AILZAIIjAADIAIKJAAC-AADMAIPJAIOjAABWAAFmAAFWAAAEAAAKAAAgAAHcAIqRAIXnAACCAIbhAIaXAADWAAESAIjjAIiNAIfZAADIAIhJAAEOAABEAAHcAIpJAIoNAInZAAEIAAECAAHcAACkAJCTAJBXAIuhAADWAI4jAIxZAADIAI3JAI0NAAEOAI2nAACCAAHcAABEAJAJAI_ZAI8NAAEIAI-nAACCAAHcAAECAACkAAESAJYfAJXNAJOZAJHjAADIAJNXAJKhAADWAJMJAAEIAACkAAESAJWJAJVXAJShAADWAJUjAAEOAAECAAESAABEAAA4AAAMALpLAKWBAJhnAJeXAACYAJghAACAAACaAJ5RAJkNAAAGAJmTAAAuAJyJAJxpAJqXAACYAJsZAAC-AJwfAJvVAAB6AAAEAAAKAAAgAJ4fAJ3pAJ2VAAB6AAAEAAAgAAAKAKVfAKIZAJ9JAAC-AKFpAKAXAACYAKCjAADuAKENAAAGAADMAKHNAAAGAAAgAKKNAAAGAKUJAKTTAKOXAACYAKShAKRpAADmAAAgAACaAAEAAAGQAAH6ALAJAKZNAAAGAK3nAKufAKdZAAC-AKrhAKgXAAB4AKmRAKjVAAB6AKlTAAAuAAAEAKqVAKpjAAHEAABsAAF8AKtjAAHEAABsAK2hAKzRAKyTAAAuAAAKAK1XAAB4AADUAADGAK_fAK-hAK9pAK8XAABeAAIAAAAgAAHcAAH6ALifALXnALSjALFZAAB0ALNRALIVAAB6ALMhALLXAAB4AAFWAAFcALRXALQhAAB4AAFcAAFWALWhALVXAAB4AAFUAACkALZNAAAGALhhALgjALfZALepAADuAAAgAAGQAADMAAHcALojALnZALmnAAB0AAH6AAFIAAFgANdfAMyBAMHnALuXAACYAL-jALxZAAB0AL1RAL0hAACAAACaAL9JAL4NAADMAL8TAL7hAACAAACaAAA4AABEAMGJAMDRAMChAACAAACaAMFhAACAAACaAABWAMbRAMKXAACYAMUJAMTNAMOZAAEIAMShAMRjAABAAABsAACaAAFaAMajAMZZAMYhAACiAACaAABEAABWAMxVAMwNAMfXAACYAMnZAMiJAAEIAMmjAMlhAACiAACaAABWAMvjAMuJAMtTAMshAABAAACaAAEAAABEAABsAAFaAABOANchANbXAM2nAAB4ANGRAM5pAABeANFNANAJAM9ZAAEIAM_VAAB6AAF6ANEjANDVAAB6AAF6AABWAAAgANaVANJpAABeANZNANSJANRTANOZAACQANQjAAEQAABsAAAaANYjANXTANWZAACcAABEAAAaAABWAAAgAABOAAESAACwAABUASwHARFPANiNAABgAO4nANlVAABGANnfAAAOANppAAAUAOHbANslAABuANyXANvBAACYANxhAAB4AABcAN6ZAN1JAACUAN3jAAB0AN5LAACsAABWAOGhAN9LAACsAN_BAACAAOFTAOEJAODRAAA6AAFGAACKAACMAABkAO3lAOiXAOLhAAB4AOVZAOOjAAB0AOQJAACUAOUTAOTRAAEAAAD-AAEMAOZTAOYRAAEAAAD-AOhJAOgRAOdjAAD6AOfBAACYAAC2AACyAACQAOmTAOlRAAEAAAD-AO2LAOxJAOqjAABWAOsZAACUAOwhAOvBAACAAABiAABkAO1ZAO0jAAB0AAEMAACQAACmAAGSAPibAO7LAACsAPFJAO-ZAACUAPElAPBjAACWAPDfAAAOAAGgAAFaAPhlAPSBAPJhAACOAPLVAACoAPNfAAAOAPPpAAAUAPRXAACYAABkAPUpAAAUAPaTAPXRAAA6APZVAAAAAACIAPgjAPdZAABsAPffAAAOAACQAADMAAFaAPkfAAAOARElAQNJAPoZAACUAP-hAP3RAPyBAPtTAADcAPvVAACoAPxjAACkAAGgAP2XAP1jAACeAAGgAABiAP9jAP6XAACeAP8BAACkAABiAAGgAQMjAQBLAABWAQLBAQEVAACoAQKRAQHpAAAUAQJTAAD4AACmAACIAAFSAAGgAQrLAQehAQRBAACwAQZRAQUTAAAoAQYjAQXXAACuAABiAADMAQdTAQcVAAAAAAD-AACyAQiZAQhjAAC4AADMAQqTAQlVAAAAAQpBAQoXAACYAAGEAAG6AACQARDTAQ4BAQvVAAAAAQ3jAQ2RAQzhAADcAQ1ZAAD2AABEAACIAADMARChAQ7VAAAAARBjARARAQ_XAADaAABiAACIAADMAAFSAACmAAH6ARHVAACoARJfAAAOAR_bARMpAAAUAR2NARPLAAFQAR1RARsJARTZAAEIARjXARclARXBAACYARZnAABuARbhAACaAAGIARinARfBAACYARhhAAB4AABcAAF6ARrhARqBARnlAACOARpjAABAAAHQAAHKAABkAR0jARzZARwlAABsARynAAB0AAF6AAFIAADwAABOAR-TAR9nAR6lAABuAR8RAAA6AAFGAAAgAAAEASvLASCpAAAUASulASnNASSJASLhASIXAADYASKBAAGwAABiASNnAAFaASRBASQXAACYAABkAAG6ASmRASdhASWnAAFaAScjASZBAAGwASbXAADYAABiAABwASljASgnAAFaASkXASjBAACYAAG6AABkAADwAAD-AStTASsnASrRAAEAAAD-AAAgAAAEAAGSAABUAWSbAT_lAS0nAABuATKNATHPAS4fAAD8AS6pAAAcAS8VAAAkATCBAS_hAACOATBXAACYAABkATGhATFXAACaAADUAADOATJLAAFQAAAmAT2PATzLATOpAACEATeRATRVAABOATTfAABUATZhATWXAACaATYBAACOAADUATdBATcXAACYAABkAADOATkJAThfAABUATjVAADCAAA2ATmfAABUATyTATthATqBAACOATsXAACaAADUATxBATwXAACYAABkAAEwAAEeAT1pAACEAACGAT8TAT5RAAA6AT7pAACEAAAgAT-pAACEAAAgAVHPAUENAUDpAAAcAAEuAUOLAULRAUIVAABOAUKpAADEAAEuAUNpAADEAAEuAVGnAUbZAUSjAAB0AUaJAUVfAADyAUZTAUYpAAG4AAEuAAAIAABWAU5TAUiXAUfBAACYAUhhAAB4AABcAUuhAUlBAACAAUnRAAA6AUtjAUsJAUrVAABwAAA2AACKAADqAU4BAUxRAAA6AU3jAU2pAU1JAADwAAByAAEuAACcAABcAVFfAVAXAU9hAAB4AU_BAACYAABcAVERAVDVAADoAAACAAA4AAAIAAFaAWRLAVKNAAFQAWQnAVzTAVgBAVPXAACYAVRRAAA6AVThAACAAVZZAVWjAAB0AVYJAABEAAFEAVffAVeJAVdjAAHMAACcAAHmAAHUAVyhAVjRAAA6AVlXAAB4AVrZAVojAAB0AVqJAABEAAFEAVxJAVwfAVvjAAHMAADqAADUAAFWAABcAWPfAWOpAWDjAV4ZAAB0AV-XAV7hAABeAV9BAACYAABcAWCRAWBVAADoAAAEAAEmAWJXAWGhAABeAWIBAACYAABcAWNVAWMRAADoAAEmAAAEAAB-AAAKAAH8AAAmAdWfAaJPAWWNAAD8AXsZAWZJAADyAXBnAWcjAAB0AWwXAWfBAACYAWhhAAB4AWvLAWoRAWlTAAAMAWnVAABOAADAAWupAWtVAWslAAF6AABcAAA2AAEwAABSAXABAWzhAACAAW_LAW6RAW3TAAAMAW5VAABOAAGqAW-VAW9lAAF6AACaAAA2AABCAABiAXnLAXWRAXFTAAAMAXVjAXOhAXJXAACcAXLlAAHQAXNBAACiAABiAXQlAAHQAXUBAXTVAABOAAEsAABcAADMAXalAXZjAAHQAADMAXmVAXlpAXiXAXfhAABeAXhBAACYAABcAXkjAADuAADMAAEuAAA2AXrjAXqpAADuAACGAADMAYunAYJXAXwhAAB4AXyBAACYAYIlAX_RAX2VAAB8AX4TAAEAAX-JAX9jAX8LAABWAAACAAC2AAGoAYHVAYCLAAF6AYGJAYFjAABwAAC2AABEAAA2AABcAYtBAYcRAYZlAYOVAAB8AYQTAAEAAYYJAYXLAYUjAABWAYWhAACAAACcAAACAAGoAYbhAACAAACaAYehAACAAYslAYlJAYkjAYjVAABwAAA2AACcAYrTAYqLAYpVAAF6AAA2AABEAAHaAACaAABiAZiJAZNjAY6XAYzhAAE-AY1BAACYAY5LAY4lAABWAABcAAFSAZIlAY9LAABWAZHBAZCRAZBpAADwAACGAZGVAZFpAADwAACGAAA2AABiAZMVAZLpAADwAAEuAAEsAZhVAZgpAZVXAZShAABeAZUBAACYAAC2AZflAZYRAAFGAZeBAZdTAZchAADmAACcAAFmAABiAABsAAFkAAFoAaILAZxRAZmVAABOAZshAZrpAZqTAAAMAAGoAAHYAZwBAZvXAACYAAFsAADOAaHlAaGjAZ7XAZ6pAZ3hAABeAZ5BAACYAAHWAAHYAaFVAaEBAaDTAaChAaBpAADmAAHYAAGEAAHaAABiAAA2AADMAAGQAABEAcjBAbQnAaNXAACYAazZAaQjAAB0AamlAabRAaaLAaVNAAFaAaXTAAEAAaZVAAB8AAAEAAAmAalLAaeNAAFaAakTAahJAAGiAajhAACAAAFuAAEmAAAmAayJAapNAAEIAatTAashAACAAACaAaxRAawhAACAAACaAAEmAAFEAbPJAbMlAbBRAa4hAACAAbALAa7NAAFaAa9TAAEAAa_VAAB8AAAEAAAmAbLLAbENAAFaAbKTAbHhAACAAbJjAABWAACcAAEmAAAmAbOhAACAAACaAAFYAcQNAbpJAbUZAAEIAbglAbZhAbYLAAGwAAAmAbdjAbcLAABWAAAmAbfXAACYAACcAboVAbnjAbkXAACYAbmhAABAAACaAABsAAEsAcHlAcGLAbthAAGwAb_jAb-ZAbxXAACYAb3RAb0TAAA4Ab2VAAB2AAFsAb9VAb6TAACgAb8pAADuAAFqAAA2AAFYAcFVAcCRAAB2AcEXAACYAAFuAABwAAAmAcPVAcOjAcNZAcMpAADuAAEuAAFYAAFEAAEsAcilAchpAcUXAACYAccVAcbhAcYRAADkAcaTAADmAAEmAAHeAcghAcfTAADmAAAEAAFsAAAgAAH8AcxhAcwXAcnpAABeAcpnAAB4AcvNAculActLAADYAAAmAAEuAAAgAABiAdNZAc8nAc1jAAB0Ac7JAc6lAc5LAAGiAAAmAABcAACkAdMNAdLVAdKlAdBJAAEIAdJjAdILAdFRAAB2AdHpAADuAAEwAAAmAACkAABcAADOAAHcAdVJAdUlAdTLAdSjAABWAAC2AAAmAABcAAFYAAC6AwnPAgONAe_nAeYbAddLAAFQAdflAABuAdhpAAAcAdzDAdkHAAHgAdmVAAAkAdofAAD8AduhAdrXAAB4AdtBAAGuAADUAdyBAdxXAABiAABkAAEwAeXTAd2VAAAEAd4fAAAKAeWHAeJhAeEjAd9ZAAB0Ad_BAAHcAeBJAADMAeDRAAA6AAFGAeIJAeHRAAA6AAFGAABWAeRJAeMZAAEIAeQXAePBAAEWAABcAABkAeVXAeUBAAEWAABcAABkAAEuAADiAeaVAAAkAecfAAD8AeepAAAcAe-lAe5HAeiDAAH8Ae4TAepXAemhAAB4AeoRAAEAAAD-AerLAAFaAezZAeujAAB0AeyhAexBAAHcAABiAABkAe3hAe2BAAHcAABiAABkAAGYAe9TAe8RAAEAAAD-AAAAAAGSAfBfAAD8AfpbAfEVAAAkAfoHAfHpAAAcAfJDAAHgAfnlAfQXAfNhAACaAfPBAAEWAACAAfmBAfZZAfUJAAEIAfWLAAFQAfYjAABsAAHEAfbLAAFQAfljAfkRAffTAAA6AfjJAfihAACkAABkAAHGAAHCAAGgAAHIAACCAABGAgNDAgMHAftVAAAkAgLlAfwpAAAcAf2BAfzhAABcAf1XAAEWAABkAgKXAgJhAf-JAf7ZAAEIAf9jAAEQAAGgAgALAAAmAgIRAgDTAADaAgHZAgGjAACcAAHMAABEAAD-AACAAAHIAAH6AABIAABYAi6bAhJLAgSVAADCAgolAgVfAABUAglHAgYpAACEAgeBAgbXAAESAgdhAACwAABkAggnAABuAgkXAgjhAACaAACAAAHIAgnnAABuAABGAg8DAgrHAAAmAg7nAgufAABUAgwpAADEAg2BAgzhAAGuAg1XAABiAABkAg6hAg5XAAB4AADUAAEwAABGAhInAg_pAADEAhHTAhCfAABUAhGHAhFRAAA6AAFGAAEuAADiAACCAhnlAhMnAABuAhmDAhjHAhQpAABmAhSfAAC6AhYXAhVBAABiAhXhAACaAACAAhiBAhfZAhcJAAFYAhejAABsAADMAhhhAABcAABkAAHIAhlpAACEAABKAAAGAi5DAi4nAh7ZAhsjAAB0Ah6JAh1RAhwVAADKAhyHAAFYAh0TAAA6AAAAAh3HAAFYAh5VAADsAABqAABWAiZhAh-BAAGuAiAXAAB4AiKRAiDTAAA6AiJfAiGVAADoAiIHAAC6AAAAAAEkAiYJAiTHAiSjAiPpAABmAiRVAABwAAFGAAGyAiXVAiWjAABwAAGyAABqAAF4Ai3BAisRAidXAABiAifTAAA6AirJAiiVAADoAiqHAilfAAC6AipjAiopAABmAABkAACcAAAAAAByAiuXAABiAi2JAi1jAiypAADwAi0VAABwAAFGAACcAAByAAGwAAFaAAAGAs6DAo1lAlcHAkbXAjShAjBBAABcAjDfAAFCAjFVAAFAAjRRAjITAADaAjOJAjLZAAHmAjNLAAAmAACmAjQLAAAmAACmAAD-AjuBAjVVAADSAjjZAjYjAADqAjaJAAFWAjcfAADUAjiRAjfTAAE4AjhpAAEGAAEMAAD-AjlfAADUAjtRAjoTAAE4AjsJAjrLAAAmAACmAACQAAD-AkGJAj9ZAjyjAAFEAj0VAADsAj2fAADyAj8RAj5TAAEyAj7pAAEuAADmAAD-Aj_LAAAmAkDRAkCjAAFEAAHSAkFjAAFEAAHSAkQRAkJLAAAmAkPjAkOZAkNnAAB0AACAAABEAABAAkajAkXZAkUfAAEaAkWnAAB0AACAAkZLAAAmAABEAABAAkdLAAAmAk5JAkgjAAFEAkuRAkpZAkkfAADyAkmpAAEuAkoTAAEyAACmAktBAkshAABcAACcAAA-Ak4BAk1ZAkyfAADyAk0VAADsAAD-Ak3hAABcAACcAAA-AlbBAlaZAlNjAk-fAAEaAlERAlBpAADuAlDhAABcAABkAlMTAlHpAADuAlLVAlKhAABcAABkAAD-AAA4AlXRAlWnAlRVAAA2AlTTAAEAAlVhAABcAABCAADMAlZhAABcAABCAABEAAA-AnQnAmRZAlgjAAB0Al4VAljLAAF6AltXAlmRAAB8AloJAADsAlqhAAB4AlsBAAEEAABAAlvJAADsAl3BAlyRAAB8Al2TAl1hAABcAABCAAA4AAA-AmQTAmFXAl8BAAEEAl-hAAB4AmEJAmBfAADyAmDRAAEAAAD-AABAAmHRAAEAAmPBAmMJAmLfAADyAAD-AmOhAABcAAGCAAF8AAAAAmXRAmUVAAB8AmWTAAEAAAAAAmxBAmsJAmbXAAEEAmjLAmeVAAF6AmgjAABWAmihAABcAACcAmrTAmqVAmnjAABwAmphAABcAACcAABqAAA4AmwLAmvVAAF6AAF-AABEAnFJAnAXAm1hAAB4Am7VAm4jAABwAm6LAAF6AAHSAm_jAm-LAABWAABqAAGAAnEVAnDLAAF6AAA-AAF8AnPTAnOXAnJhAAB4AnNVAnMLAAF6AABEAAF-AAF4AAHaAoOBAnxJAnwfAnVZAADyAnvVAngXAnZRAAEUAnbhAABcAndLAAGMAnfpAAEGAABKAnmRAnjLAABOAnlpAAFGAABKAnsjAnpLAABWAnrpAADwAABKAnuhAABcAACcAABGAABIAoNVAn-RAn1XAAEUAn3LAABOAn9ZAn8jAn7pAADuAABKAADMAABEAoMfAoDXAoCpAAEGAABKAoJZAoIjAoHpAADuAABKAADMAoLhAABcAAGEAABIAABGAo0fAojJAoSZAADyAoihAoZXAoWjAAE-AoYpAABeAABKAohLAoeRAodVAABOAABGAogjAABWAAF0AAA-AACAAozhAooXAonpAABeAABKAoyLAotRAosVAABOAABGAoxZAowjAAHQAADMAAF4AAA-AACAAABIArZnApuZAo_JAo6fAADyAo8VAADsAo-pAAG4AAGSApBjAAB0AptLApcRApRTApGVAAAsApMXApJfAAAMApLpAAAaAAGSApOfAAAMApQpAAAaAAGSApXBApUVAABOApWHAAAmAAAAApbhApaXAAB4AAGUAABAApoBApjVApgXAAGMApihAAGIAACaApnfApmHAAAmAAGWAAD-ApshAprXAAB4AAGUAABAAABWAqsLAqBRApyVAABOAp4TAp1fAAAMAp3pAAAaAAGSAp-hAp7XAAB4Ap9HAAAmAAAAAqAHAAAmAAAAAqZhAqEXAAB4AqOBAqHVAAGIAqJHAAAmAqNJAqMjAABSAABsAAF-AqYJAqRHAAAmAqXVAqWfAqVjAABwAABsAADUAAF8AAF4AqhBAqgXAqdfAAHKAqfVAAGMAAD-AACaAqrJAqkHAAAmAqqfAqpjAqopAADwAAEwAABsAADGAAGOArYJArXjArAhAqxXAAB4Aq_BAq0HAACkAq2VAABwAq-RAq9TAq6fAAG2Aq8pAADwAAGSAAAAAABqAAA-ArWBArNRArMXArFVAABwArHTAAE4ArLfArKHAADUAAAAAACmAACaArPVAABwArVfArUHArTXAADUAACaAABqAAD-AAGwAABsAABEAs5fAsQJArdZAADyAr5XArwRArnHAriBAADUArmhArljAAE-AABsAACAArrhArqjAAE-AABsArvBAruLAAHKAAFaAACAAr0hArzjAAE-AABsAr4BAr3LAAHKAAFaAACAAsPBAsERAr_HAr-LAAAmAAFaAsDLAsCVAABOAABGAAFaAsOLAsNjAsIHAAAmAsMVAsLhAABSAACaAABGAABsAAFaAAH-As4LAshRAsYBAsVHAAAmAsXVAABOAABGAsghAsbHAAAmAsfXAsepAABeAABKAAH-AACAAsvBAskHAAAmAsuVAsnXAAGMAstZAssjAsrpAADuAABKAADMAAGQAABGAs3hAs2XAszpAABeAs1HAAAmAABKAAH-AACAAAFaAAH6AwSnAuVZAtufAs_JAADyAtBjAAB0AttlAtsLAtXRAtGVAABOAtITAAAMAtQhAtLXAAB4AtPBAtOHAACwAAAAAABiAtWBAtVHAtUXAADUAAGaAAAAAABAAtjXAtahAAB4AtiBAtdHAADUAthTAtgVAAF6AAA2AAAuAABAAtrBAtoHAtnhAACwAAGaAtqVAAF6AAA2AABiAAAGAAEOAuUTAuBlAtyRAAEAAuAVAt1JAADsAt7XAt4hAAB4At6LAAF6AAAGAt_BAt-LAAF6AAAGAABiAAD-AuLhAuKpAuFjAAB0AuHXAABeAuJJAAG4AAEOAAGSAuTBAuSpAuPjAAB0AuRJAAG4AAEOAAGSAABcAAGYAwRJAvkTAvBlAuaRAAEAAusVAudjAABwAunhAugXAAB4AumBAujHAADOAulLAAF6AAAGAABiAurBAuqLAAF6AAAGAAC2AvAHAu1hAuwXAAB4Au0BAuzLAACwAAAGAABiAu5jAu4LAABWAAAGAu_BAu-XAu9fAADUAAD-AACcAAC2AAA2AvVhAvEXAAB4AvUBAvJHAvIjAACkAABsAvTfAvSLAvNRAAAMAvRVAvQjAABwAABsAAA2AAAGAAC6AABiAvjBAvijAvZpAADwAvhfAvcVAABwAvgHAvfXAADUAACaAAEuAAGSAABsAABcAwQfAv9XAvohAAB4Av0BAvrHAADUAvzVAvyRAvvlAAB8AvxjAABwAABsAAAuAAAAAv8lAv7LAv4VAAF6Av6jAABWAAC2AAAGAABcAwPBAwOLAwJlAwCVAAF6AwIHAwFhAACwAwHjAABWAACcAAAAAwNjAwMpAADwAADiAABsAAAGAABiAAGYAAGGAwmfAwdJAwWZAADyAwclAwbjAwaLAABWAAAGAAFwAACCAwllAwkLAwjZAwijAAHQAADMAAGGAAAGAACCAABYBB_nA6wNAzrbAwslAABuAwuLAAFQAysDAxlRAxGHAwzVAAA2Aw5ZAw2jAAB0Aw4JAAEIAABWAw7fAAC6AxFJAw-pAABmAxCXAxBjAADMAAHQAxEjAADMAAHQAAFIAxOBAxJhAAGuAxLTAAA6AxNVAADoAAAAAxYjAxRZAAB0AxXhAxUXAAB4AxWJAADMAAFWAACwAxkhAxbXAAB4AxjfAxiJAxfTAAA6AxhVAADoAAAAAABWAADUAACwAyLhAxoBAAGuAx6jAxrZAAB0AxtXAAB4Ax1TAxwJAADMAx0HAxzfAAC6AAFIAAFWAx5HAx4fAAC6AAAMAAAoAyKJAx9XAAB4AyFHAyAfAAC6AyETAyDZAAEIAAHQAAAMAyJTAyIZAAEIAAG0AAAoAABWAynTAyajAyPZAAB0AyRJAADMAyVHAyUfAAC6AAFIAyZBAyYXAABiAAByAACwAymJAydZAAEIAyhHAygfAAC6AAHQAylBAykXAABiAACcAACwAABWAyrHAyqpAABmAAAaAAAoAzcTAzFjAywZAAB0AyyRAAA6AzEHAy1JAADMAy9XAy4hAAB4Ay8BAy7VAADSAABOAABcAzDBAzChAzBVAADOAABOAAByAACKAAAmAzbJAzIRAAA6AzaHAzLZAAEIAzTXAzOhAAB4AzSBAzRVAADSAABOAABcAzZBAzYhAzXVAADOAABOAACcAADqAAAmAABWAzqRAzjjAzgZAAB0AziVAADoAAAqAzpJAzoHAznVAADoAAAqAAAmAABWAAAuA3ZLAzulAAFaA1gjAzxZAAB0A0vRA0KDAz1VAAB2Az3TAAA4Az_hAz6JAADMAz8XAAB4Az-BAAFSAAHwA0JHA0CpAACGA0IfA0HBA0GXAADUAACaAADmAAGSAAAAA0ehA0NXAAB4A0bHA0aBA0RVAAB2A0TJAADMA0VTAAA4A0ZfA0YpAAEwAADiAAFIAABiA0dJAADMAAFYA0qHA0hTAAA4A0pBA0ofA0lVAAB2A0nXAADUAACaAAGYAABcA0ufA0tJAADMAAFYAAC6A0xJAADMA1PHA1OfA09XA02hAAB4A04BAADUA08TA07DAAAIAABcAADcA1HTA1ADAAAIA1GBA1FVA1EhAADOAACaAADKAABiA1NBA1MpA1LhAAEwAACaAAG8AAAyAAFIA1fDA1eTA1dfA1YXA1VhAAB4A1XBAACMAAFcA1cBA1bhAAFSAACaAAFWAAFIAAFeAAFYA2cDA2FRA1kVAAB2A1mTAAA4A16hA1pXAAB4A1rBAAFSA1xJA1wHA1vZAAEIAABsAAAAA15HA14fA13ZA12pAACGAADwAABsAAEkAAAAA2EHA2DXA1-pAACGA2CJA2BZAAEIAABsAADwAACaAAAAA2JJA2IZAAEIAABsA2bfA2OHA2NpAACGAADwA2UhA2RXAAB4A2TBAAFSAAFUA2aBA2ZTA2YXAACMAACaAAD4AACkAAFgA3SHA23XA2ghAAB4A2sRA2rBA2kVAAB2A2mfAADUA2qJA2pTAAA4AAGYAAFgAABcA22TA21ZA2wJAAEIA20fA2zBAADUAABcAAFgAABsAAAuA3FTA3EZA27JAAEIA3DhA2-RAAA4A3CpA3BBAAEwAABiAADwAACaAABsA3RBA3QfA3PRA3KVAAB2A3OJA3NZAAEIAABsAAHoAAAuAAGYAABiA3YJA3XfA3WZAAEIAABsAAC6AAFEA6vfA44ZA3djAAB0A3fJAAEIA4DXA3ihAAB4A3uBA3lHAADUA3tDA3qRA3plAAEEAABWA3slAAEEAABWAAAmA4CHA4BDA36RA35lA30VAAA2A32TAAEAA34pAAEuAADmAABWA4ATA3_lA3-VAAEsAABOAABWAAA8AABSAACkA4nHA4mlA4TRA4ODA4JVAAA2A4LTAAEAA4NpAAEuAADwA4QVAAB8A4STAAEAAAAqA4fTA4YDA4XVAAEsAABOA4eBA4dhA4cVAADOAABOAABCAABiA4lBA4kVA4jDAAEsAAAuAAAsAAAyAABWA43BA42DA41lA4wRA4tVAAB8A4vTAAEAAAAAA40TA4zhAABcAABCAAAoAABWAAAmAAESA6uJA6BXA48hAAB4A5uHA5hDA5SRA5LlA5CVAAA2A5ETAAEAA5GBAADUA5IjAADMA5KpAAEuAADmA5NBAADUA5PTAAEeA5RjAADMAABsA5YlA5VBAADUA5XVAAEsAABOA5gVA5bBAADSA5fTA5ejAADMAABsAADcAABOA5jBAADUA5nTA5mjAADMAAC2A5tRA5slA5rVAAB8AAAqAABcAAAuA6ADA59BA52RA5zlAAEEA51jAADMAABsA58TA55lAAEEA57jAADMAABsAAAoA5_jAADMAAECAAAmA6DjAADMA6bBA6alA6PRA6IVAAB8A6KTAAEAA6ODA6NhAABcAACcAAAqA6ZVA6UHA6ThAADOAACcA6YDA6XhAABcAACcAAAmAABOAABsA6tHA6sDA6lRA6klA6hVAAA2A6jTAAEAAAEcAABsA6rTA6qlA6pVAAEsAABOAABsAAAyAABiAAESAABEAABUBAGTA8ZbA60lAABuA7eDA63RAAA6A7NBA66hAAGuA7MHA69XAABiA7FjA7AZAAB0A7CfAAC6A7EpAABmAABkA7HfAAC6A7LJA7KpAABmAABkAAFMAABgA7dHA7ahA7RXAAB4A7XZA7UjAAB0A7WfAAC6AAHOA7ZfAAC6AAHOA7cpAABmAAGeAABgA7gRAAA6A8YHA79hA7kXAAB4A7yjA7nZAAB0A7rBA7qVAADOAAGmA7xLA7wJA7vfAAHMAAHOAAF4AAAGA78LA77JA74BA73VAADOAAGmA76ZAABEAADqAAEOAAAGA8XBA8MjA8BZAAB0A8LVA8EXAADSA8KJA8JfA8ILAAHMAAAGAAHiAAHkAAGmA8WJA8VVA8QXAADSA8ULA8TZAABEAACcAAAGAAGmAAEOAABcAABgA-1DA9QlA9PHA8eRAAEAA82XA8hhAAB4A8jBAAEEA8pZA8mjAAB0A8opAAEuAAGeA8zJA8wLA8tVAAEsA8vpAAEuAAGeA8yVAAEsAABOA81VAAEsAADKA9MBA85VAAEsA9DZA88jAAB0A9CLA8_pAAEuA9BJAAGiAADwAABOA9LJA9GhAABcA9KLA9JjAABWAACcAABOAADKA9OVAAEsAAGkAABgA96BA95HA9aXA9VRAAE4A9XfAADUA9ZVAADSAAD-A9sjA9dZAAB0A9rhA9gVAADOA9mRA9jfAAEeA9lpAAEwAAGSA9qJA9pLAABSAABOAADKAACaA94hA91fA9wRAAEeA9yVAADOA90pAAEwAAFGA93pAAEwAAGSAACaAABgA-WhA99XAAB4A-VHA-UfA-BRAAEeA-LZA-EjAAB0A-KJA-JVA-ILAAH0AAA-AAGkAAGUA-TJA-SLA-RVA-QjAAHyAABsAAGkAAA-AAF4AAHOAABgA-0HA-njA-aZAAB0A-mJA-hRA-efAAEeA-gpAAFqAAGSA-lVA-kLAAHyAAGwAAH2AAGOA-zJA-yLA-tRA-spAAFqAAGeA-xVA-wZAAH0AABsAAH2AAGwAABAAABgA_nlA-4RAAEAA_mHA_lLA_QZA-9jAAB0A_HXA_AhAAB4A_EBA_DVAADSAAGmA_GJAAGiAABAA_PBA_KJAAGiA_OhA_NVAADOAAGmAAGaAABiA_kJA_bXA_UhAAB4A_YBA_XVAADSAAGmA_ajAABWAAC2A_jBA_iVA_fhAADOA_hjAABWAACcAAGmAABiAAGGAAAGAABgBAFHBAABA__fA_sXAADUA_4jA_vZAAB0A_3hA_yVAADOA_2RA_1pAAEwAAHuAAGmAACaA_-JA_9hA_8pAAEwAAHuAACaAAEOAAHsBAEXBADhAAB4AABcAABiAABgBBKDBAXbBAKlAABuBAWHBATBBASVBAPhAADOBARfAAC6AAAKAAAEBAVfAAC6AAAKAABgBBJfBBIHBApBBAcXAADUBAoVBAflAAEsBAljBAiZAAB0BAkhAADOAACaBAnhAADOAACaAAAEBAxhBAsXAAB4BAwVBAvRAAA2AAAyAAAEBBHpBA0lAAEuBA-ZBA3jAAB0BA9LBA8RBA7VAAA2AAAEAADcAAGwBBGLBBFJBBERBBDVAAA2AAAEAADcAAGOAAGwAAB-AABgAAAKBB-fBB9RBBSlBBPbAABuBBRVAAB8AAAEBB8pBB7HBBmhBBXXAABeBBZBAAEwBBhZBBcjAAB0BBgbBBfVAADoAAAEAABiBBlbBBkVAADoAAAEAABiBByjBBpZAAB0BBxBBBwVBBtbAADoBBvXAADSAACaAAAEAABcBB6BBB5VBB2XAADSBB4bAADoAACaAAAEAABcAABgAAB-AAAuAAAKBLvDBICHBD1bBCEpAABmBD0NBC3RBCIfAAC6BCKVAAA2BCiXBCXJBCOZAAEIBCQLAAFQBCSBAABiBCWhBCVlAACaAAF6AACABChjBCaBAABiBCghBCdlAACaBCfLAAFQAAF6AACAAABwBCsZBClJAAEIBCrjBCqBBCphAAC2AABkAAHIAABwBC2BBC1jBCwLAAFQBC0hBCzlAABcAAF6AABkAAGgAAHIBC5LAAFQBDHlBC8fAAC6BDCXBC_hAACaBDBBAABiAACABDGBBDFhAABcAABkAAHIBDzVBDyTBDbJBDMZAAEIBDOfAAC6BDajBDVXBDSBAABiBDUhAAEQAACABDZBBDYhAADAAABkAAHIAAGgBDxjBDoBBDfXAABiBDlZBDihAAC2BDkfAAC6AABkBDnfAAC6AAFIBDqfAAC6BDwXBDvZBDuhAACcAACAAAFIAAHIAABWAAAaAABOAAAgBFzlBE8fBD9XBD6hAAFCBD8BAADUAACABEZjBEAZAAEaBEWNBEDJAAEYBENRBEGTAAEeBEIVAAA2BEMBBELhAABcAAG-AAHwBEVLBEQTAAAIBEUBBETpAAEuAAG8AAAyAABEBEYpAAEuAAAgBEbpAAEuBE7NBE6JBEpTBEgLAAAIBEiZAACQBEoBBElRAAEeBEnhAABcAACcAAEgBE1BBEyRBEtVAAA2BEvZAAEIBExhAABcAACcBE0ZAAEIAAFmBE5RBE4ZAAEIAAF0AAAyAADwAAAgBFoBBE_pAAEuBFnNBFWRBFDVAAA2BFNJBFMLBFHhAABcBFJZAAEIBFLjAABWAAGgAABUBFVjBFUZBFRXAADqBFThAABcAABkAAFIAABwBFmLBFfJBFahAABcBFcZAAEIBFejAABWAAGgBFlVBFiXAADSBFkhAABcAABkAAD-AABUAAAgBFyXBFrpAAEuBFxNBFwLBFvhAADYAACAAABUAAAgAAHIBIBfBG4RBGhNBF4TAAEeBGQBBF7VAAA2BGHJBGEhBF_jAAEiBGBXAADUBGDZAAEIAABsBGGXAADUAACaBGPjBGOZBGLhAAC8BGNXAADUAACaAAH4AABwBGgXBGfhBGUVAAA2BGaJBGXZAAEIBGZjAAEQAABsBGejBGdZAACcAAH4AABwAACAAAH-BGxBBGkXAADUBGqJBGppBGohAAEwAACaAAAgBGwZBGvjBGuhAAC8AACaAADMAAGQBG3XBG2pBG1hAABeAACAAAAgAAH-BIAVBHjBBG8XAADSBHUNBHJZBHAJAAEIBHIhBHDjAAC8BHHLBHGTAAACAAEAAABWAACaBHTTBHMLAAACBHSJBHRhBHQjAADAAABsAACaAABEAAEABHaZBHZpBHYhAAEwAACaAAAgBHiJBHhTBHghBHfpAAEwAAAgAACaAAEAAAGQBH5NBH4TBHnLAAACBH3XBHwJBHrZAACQBHvhBHujAAEQAABsAACABH2jBH1hBH0ZAACcAABEAACAAABWAAH-AAEABH_hBH-XBH9pAABeAAAgAAH-AACAAAB8AAH6BLuNBKtBBIsbBIJRBIIVAADoAABGBILLAAFQBIPlBIOpAACEAABKBIrVBIqTBIfJBIUZAAEIBIefBIdpBIYhAAGsBIaXAABiBIcjAAEMAACcAABKAABIBIpjBIopBIjhAAGsBIlZAADuBInXAABiAAByAABKAABWAAAoAABGBJ2JBJhlBJKLBIxjAABWBI_XBI0ZAACKBI4RBI3VAAB2AABGBI-fBI7hAABcBI9TAACMAAFmAABIBJJVBJCRAAB2BJEZAAEIBJIfBJHhAABcAACcAABIAABGBJQRBJPVBJOpAAFGAABKAABGBJgTBJffBJepBJVZAACQBJXXAAEGBJdVBJahAABcBJcjAAEMAACcAABGAABKAABIAAAoBJ1fBJ0VBJlZAAEIBJtRBJoXAAEUBJsjBJrhAAEqAACaAABsBJzTBJyjBJxpAAEMAABKAABsAAEAAABGAABIBKclBKbjBKIZBKDRBJ8XAADqBJ-TAAD2BKCVBKBpAADuAABKAAAABKHfBKGpAADuAABKAABIBKQRBKPVBKMXAAEUBKOLAAB2AABEAABGBKaVBKZfBKYpBKVXAAEGBKXhAABcAAF2AABKAABIAABGAAD6BKsfBKrVBKqjBKpZBKmRBKjXAAEUBKlpAADuAABKBKopAADuAABKAAFyAAD6AABGAABIBLtfBLsVBLNbBKyRAADoBLMpBK1lAACEBLLhBK4XAABeBLCJBK7ZAAEIBK9LAAFQBLBTBLAjAAEMAAF0AAAoBLKjBLFLAAFQBLJTBLIZAADuAAFWAAAoAAD6AACAAABKBLrhBLSXBLRpAABeAABKBLeJBLdLBLWRAAB2BLYZAAEIBLcjBLblAABWAAH-AAF0AAESBLqZBLpjBLoLBLjRAAB2BLnTBLmlAACgAAH-AAAyAAESAAD6AAFWAACAAABGAABIAABgBNpLBL6bBLzNAAFQBL5HBL4lBL3pAACEAAAgAACCAABgBNUHBNTfBNSlBMzNBMEXBMBhAADYBMDBAADUAACABMcZBMNjBMITAACgBMMBBMLhAAC8AAGcAABiBMPJAAEIBMTRBMSVAAB2AABwBMbBBMaVBMZhBMYpAAEwAADwAAGcAABwAABiBMyjBMfJAABWBMpRBMoBBMjVAAB2BMnhBMmpAAEwAAHAAAGcAABiBMxBBMwVBMvpBMuhAAEwAAGcAAHAAADKAABiAAFwBNRpBM6XBM3hAABeBM5BAADUAACABNCjBNBBBM-ZAADuBNAJAABWAAGGAABiBNQZBNPBBNIVBNHhAAEwAAGcBNOJBNNRBNMhAAEwAAGcAAGmAABwAABiAAFwAAAgAACCAABYBNofBNnlBNmNBNlVBNeJBNbjAABWBNdZAAEIAAFwBNkZBNjjBNipAADuAABKAAD6AAFYAABGAABgAACCAABIBONHBOMfBOLVBOKpBOJlBNwbAACEBOEBBNzXAADSBN9jBN2ZAADuBN8NBN7JBN6hAAEiAAGcAABEAAAGBODJBOCZBOBNAAEIAAAGAAFwAAHEBOIXBOHhAABeAACAAABiAACCAADQAABMAABQAAAmB_GFBr3PBagnBQxDBO4LBOVHAAAmBOXfAABQBOZVAABMBObpAADQBOdlAACCBO3bBOkBBOhXAABiBOjhAACAAABeBO2XBOtjBOoJAAHEBOqZAAFwBOsNAAAGAAEIBO1ZBOwNAAAGBOyJAABEBO0hAAGcAAEiAADuAADSAACEBQobBPPHBO8fAABIBO-lAACCBPANAABgBPCVAABGBPKJBPFZAAFYBPHjAAD6BPJpAABKAADuBPOjBPNZAAFwAAEIAABWBPRfAABYBPTlAACCBPzNBPWpAAAgBPuXBPnjBPaZAAFwBPcBAABiBPkVBPfJAABwBPhRAAGmBPjhAAGcAAEwBPmhAAGcAAEwBPpBAABiBPtZBPsJAAGGAABWAADuBPyhBPxBAACAAADUAABeBQjXBQMZBP3jAAFwBQLJBQCRBP7BAABiBP9VAADKBP_pAAHABQBhAAGcAAEwBQEBAABiBQKVBQHhAAGcBQJpAAHAAAEwAAB2AABWBQcjBQbJBQYRBQRBAABiBQTVAABwBQVhAAGcBQXpAADwAAEwBQaVAABwAAB2AAEIBQiTBQfBAABiBQhhAAGcAAC8AACgBQnhBQmBAACAAADUAADYBQwNBQrHAABgBQtlAACCBQvpAAAgAACEAAFQBUfHBQ0NAABgBR2BBQ3fAABIBQ5VAABGBRZbBQ8hAACABRWXBRLJBRAZAAFWBRCjAAD6BRELAAESBRKRBRHTAAAyBRJlAAH-AACgAAB2BRNLAAESBRVRBRUZBRRjAAF0BRTlAAH-AABWAAEIAAB2BRYpAABKAABeBR1RBRcpAABKBR0lBRfhAACABRzXBRqJBRjjAAD6BRpLBRmTAAAoBRoZAAFWAADuAAFQBRyZBRxLBRuTAAAoBRwjAAF0AAEMAAFQAAEIAABeAACEAADoBT4bBSvJBSKlBR7fAABIBR9VAABGBR_jAAD6BSBZAAFyBSFRBSEpAABKAADuBSJXBSIpAABKAADuAAEUBSMjAAD6BSgZBSZRBSQVAABGBSSfAABIBSUpAABKBSYXBSXhAAF2AABcAAEGBSbVAABGBSfXBSeLAABEAAB2AAEUBSmRBSjfAABIBSlpAABKAADuBSuXBStTBSqVAAAABSspAABKAADuAAD2AADqBTFlBSyfAABIBS0VAABGBTEZBS9RBS4TAAEABS6jAABsBS8pAABKAAEMBTDXBTAjAABsBTChAACaAAEqAAEUAAEIBTdLBTYRBTJTAAAoBTLfAABIBTNpAABKBTXZBTWXBTRVAABGBTVhBTUjAACcAAEMAABcAAEGAACQBTaVAABGBTcpAABKAAFGBT3jBTqXBThVAABGBTpRBToZBTlfAABIBTnhAACcAABcAAEIAAB2BT2ZBTzRBTufAABIBTyhBTxTAAFmAACMAABcBT1VAABGAAB2AACKAABWBUcRBUbLBUYlBT9VAABGBT_TAAAoBULJBUCjAABWBUEpAABKBUKhBUJZBUIXAAByAABiAADuAAGsBUXZBUOfAABIBUQpAABKBUWhBUVXBUUjAACcAAEMAABiAAGsAAEIBUapAABKAACEAAFQBUeVAABGAADoBYtbBWwlBUjfAAH6BVtRBUmVAAB8BVEBBUvNBUqhAACABUsXAAH-BUupAAAgAABeBUxTAAEABVDLBU0XAAH-BU8JBU3jAABWBU5hAACABU7ZAABEAACcBVCZBU_hAACABVBjAABsAAEQAACQAAACBVsXBVVNBVQZBVJJAAGQBVLTAAEABVNhAACaBVPpAAAgAAEwBVSpAAAgBVUhAACaAAEwBVhZBVYTAAEABVgLBVbJAABEBVdhAACaBVfjAABsAADAAAACBVrJBVkhAACaBVqjBVnLAABWBVpTAAEAAAACAAC8AAEIAADSBWFNBV2BBVxXAAH-BVzpAAAgBV1hAACAAABeBWEXBV_JBV6ZAAGQBV8jAADMBV-hAACaAAC8BWBpAAAgBWDhAACaAAEwAADUBWvTBWYBBWJXAAH-BWLhAACABWXVBWSJBWPjAABwBWRZAAH4AACcBWWZBWVjAABsAAEQAAEIAAA2BWuVBWjJBWcjAABwBWeZAAH4BWihBWhXAACaAADUAAC8BWnhBWmXAACaAADUBWtjBWsXBWrZAABsAAEIAADUAAEiAAA2AAEeBXofBW9BBW0XAAHIBW8pBW3NAAAgBW5LAABUBW7hAACAAADYAAEuBXnpBXANAAAgBXSRBXDLAABUBXLJBXGVAAD-BXKXBXJhAABkAABcAADSBXRhBXQZBXPjAAGgAABWAAEIAABcBXmVBXdJBXWjAABwBXYZAAFIBXcXBXbhAABkAABcAADqBXfLAABUBXlhBXkZBXjjAAGgAABWAAEIAABcAAA2AAEuBYoXBYNjBYMpBXtNAAAgBXvJAADwBYBTBX2BBXzRAAAyBX1ZAAF0AAEIBX6RBX5ZAAFmAAEIBYAVBX_ZBX-hAACcAABcAAEIAAA2BYLLBYKZBYFBAAEgBYJRBYIhAACcAABcAAEeAACQAAAIAAEuBYnZBYSNBYRpAAAgAAEuBYmJBYdRBYWLAABEBYcTBYZBAAAyBYbpAAG8AAEuAAAIBYlTBYkVBYhBAAHwBYjhAAG-AABcAAA2AAEeAAEYAAEaBYshBYrBAACAAADUAAFCBafpBYwNAAAgBZuRBZtLBZglBY1VAABOBY3TAAAaBZPJBY6jAABWBZEBBZDfBY-XAAHIBZAZAAFIBZChAACAAACcAAC6BZOXBZJZBZIfAAFIAAC6BZNhBZMfAABkAAC6AAC2AABiBZfZBZefBZTjAAGgBZZXBZWBAAHIBZYhAABkAADABZdBBZchAACAAAEQAABiAAC6AAEIBZsfBZnXBZkBAAHIBZmhAABkAABcBZrhBZqBAACAAABiAACaAAC6AAFQBaefBadVBaGXBZ9ZBZ0BAAHIBZ2jAAGgBZ8LBZ5hAABkBZ7lAAF6AABcAAFQBaFJBaAjAABwBaCBAAHIBaEhAABkAAC2AAEIBaSJBaJjAABwBaRBBaMhAACABaQlBaPLAAF6AAFQAACaAABiBacZBabLBaaBBaXhAACABaZlAAF6AACaAABiAAFQAAEIAAA2AAC6AABmBhwNBcbTBbYDBalfAAAKBanRAAAuBbTlBaqpAAB-BasHAABgBbChBa3jBawBAABcBayVAAAEBa2XBa1bAACaAADoAADSBbBZBa6BAABcBa8VAAAEBbAbBa_XAACaAADSAADoAAB0BbSXBbRBBbKZBbHbAABiBbJVAAAEAADoBbQjBbNbAABiBbPVAAAEAADoAAB0AAEwAABeBbXbBbWVAAAEAAB8AABuBcMbBbbfAAAKBbdHAABgBb9BBb2hBbhpAAB-Bb1lBbsZBblLAAGwBbnJAAGOBbpRAADcBbrVAAAEAAA2Bb0jBbvLAAGwBbxRAADcBbzVAAAEAAA2AAB0AAEuBb8XBb5VAAAEBb7RAAAyAAA2AAB4BcLXBcAVAAAEBcKlBcFjBcEhAACaAADOBcJZBcIhAACaAADOAAB0AAEsAADUBcalBcPHAABgBcTBBcSfAAAKAAC6BcVVAAAEBcZhBcYfAAAKAAC6AADOAABuBgJbBduDBc9lBcgHAABgBcmBBcjXAABiBclhAABcAAB4BcofAAHsBc8XBcxjBcsJAAEOBcuhAACaBcwpAAHuAAEwBc7ZBc0hAACaBc6VBc3RAAGmBc5pAAHuAAEwAADOAAB0AADUBdtRBdAHAABgBdCLAAAGBdYZBdFJAAGGBdPXBdIBAABiBdKVAAGmBdOhBdNjAACcAABWAADOBdXhBdUBBdTjAAC2AABWBdWVAAGmAADSAAB4BdsjBdjXBdcBAABiBdiJBdfhAAGaBdhVAAGmAADOAAGiBdrhBdoBBdnJAABAAAGiBdqVAAGmAADSAAB4AAB0AAEABfUlBerBBeQhBdzHAABgBeBjBd2JAABABd4LAAGwBd-RBd7VAAH2Bd9ZAABsAAH0BeApAAGeAAFqBePZBeEJAAGOBeKRBeHVAAH2BeJLAAGwAAHyBeOfBeNpAAGSAAFqAAEeAAB0BeqXBeTHAABgBeVfAAHOBepRBegZBeZJAAF4BebLAAA-BedVAAGkBefjAABsAAHyBeojBejJAAGUBelVAAGkBenLAAA-AAH0AAB0AAEeAAB4BetHAABgBfNXBe8jBexhAACaBe1fBe0pAAGSAAEwBe7RBe6VBe5pAAFGAAEwAADOAAEeBfMZBe_hAACaBfLVBfGRBfDJAADKBfFLAABOAABSBfKfBfJpAAGSAAEwAAEeAADOAAB0BfTRBfSfBfRVAAD-AADSAADUAAE4BfWHAABgBgIRBfxXBfcBBfbVAAGkAAEsBfwVBfnZBfgJAADKBfmhBfjLAABOBfljAACcAABWAABcBfvjBfqLAABOBfupBftJAADwAAGiAAEuAAB0AAEsBgHhBgGBBgBZBf4JBf3VAADKAAEsBf8LBf7VAABOAAEsBgAVBf_pAAGeAAEuAAEsBgFjBgEpAAGeAAEuAAB0AAEEAAB4AAEABhvlBhGDBhFRBgOHAABgBgqhBgRBAABcBgdjBgUJAAEOBgWVAAGmBgcXBgZLAAAGBgbZAACcAABEAADSBgpZBggVAAGmBgoXBgjJAAHkBglfAAHiBgnLAAAGAAHMAADSAAB0BhEXBg3jBguLAAAGBgwJAAEOBg0BBgzZAADqAABEBg2VAAGmAADOBhDZBhABBg7LAAAGBg9JAAF4Bg_fAAHOAAHMBhCVAAGmAADOAAB0AAB4AAA6BhuRBhZBBhKHAABgBhOhBhNpAAGeAABmBhYXBhTZBhSfAAHOAAC6BhXjBhWfAAHOAAC6AAB0AAB4BhthBhcHAABgBhsXBhljBhkfBhhJAAFMBhjpAABkAABmAAC6BhrZBhqfBhppAABkAABmAAC6AAB0AABiAAGuAAA6AABuBo2bBlJLBh0fAABUBjsZBh3JAABEBilXBikjBiNBBh8HAAESBh-DAABiBiGRBiBTAAAyBiDlAABsBiFVAABOAAEsBiIlAABsBiMVBiLTAAEcAAEAAAA2BiPlAABsBibRBiSVAABOBiYHBiVDAAAmBiXhAACcAABcBiahAACcAADOBijVBiiTBifDAAAqBihhAACcAABcAAEAAAB8AADMBjrhBi6HBipDAAAmBitBBisjAAECAADMBi1RBiwTAAAoBi0lBizjAABsAADMAAEEBi5lBi4jAABsAADMAAEEBjIDBjHBBjETBi_RAAAuBjBlAABcBjDVAAAqAAB8BjGjAAC2AADMAADUBjYRBjTlBjMVAABOBjSBBjPTAADcBjRjAABsAADMAADSBjXBBjWVAABOAAEsAADUBjglBjfBBjeTBjdjAABsAADMAAEeAADUBjqVBjpTBjoBBjnjBjmpAADmAAEuAADMAADUAAEAAAA2AAB4BlIjBlHJBkkXBkBHBjyBAAESBj0DAAAmBj2lAABWBj8RBj5TAAAoBj7hAABCAABcBkAVBj_TAAAAAAEAAAB8BkDlAABWBkXRBkMTBkHBAAAyBkJVAAAsBkLDAAAuAAEsBkUDBkPBAABiBkRhAABCBkTVAABOAADOBkWVAABOAAEsBkdDBkcVBkbTAAAqAAEAAAB8BkjVBkiTBkhpAADwAAEuAAEAAAA2BlGhBk7BBkoHAACkBkqDAABSBkyRBktTAAA8BkvlAABWBkxVAABOAAEsBk0lAABWBk6VBk5TBk4pAADmAAEuAAEAAAA2BlFHBk-DAAAmBlCRBlBlAABWAAEEBlElAABWAAEEAADUAAB4AAEIAAB0Bo1lBnEjBmJDBlUHBlPJAAFEBlRfAAC6BlTZAABsAAEIBlwXBljTBlYBAABiBlafAAGYBlcRAAAuBliVBlfJAAHoBlhZAABsAAEIAAB2BllZAABsBlvJBlohAACaBluRBlrpAADwBltBAABiAAEwAAA4AAEIBmIhBl9RBl0TAAAuBl2ZAABsBl8JBl5fAAFgBl7BAABcAADUAAEIBl_BAABcBmHVBmGfBmDJAAFgBmFTAAGYAAA4AADUAAB2AAB4BmhRBmeJBmNfAAFgBmbHBmWhBmRBAACkBmTTAAD4BmVXAACaAACMBmaXBmZBAAFUAAFSAAB4BmdpAADwAACGBmgZAABsAAEIBnDVBnCTBmvhBmmHAAAABmoXAACaBmupBmrJAADwBmtZAABsAAEIAACGBnBXBnABBm7JBm0HAAAABm2fAAEkBm4ZAABsBm6pAADwAACGBm9HAAAABm_ZAABsAAEIAAFSAAB4AAA4AAB2Bo0ZBn3RBn2JBnZHBnKDAAFYBnMTAAFeBnOfAAFIBnUXBnRBAAFWBnThAACaAAFSBnYhBnXBAAFcAACMAAB4BnbfAAFIBntXBnkTBnfBAAAyBnhpAAG8BnjhAACaAAEwBnsDBnnBAABiBnpVAADKBnrhAACaAADOAAAIBn1hBn0BBnxTAADcBnzDAABcAAAIAADUAAB4AADMBodDBoKhBn_HBn8fAAC6Bn-JAAFYAADMBoJTBoCBAABcBoEfAAGYBoIVBoHXAACaAADUAAB2AAA4BocXBoPHBoOJAAFYAADMBoRBAABiBobVBoaJBoZTBoWfAAFIBoYpAADiAAEwAAA4AADMAAB2AAB4BozVBoyTBorhBoiHAAAABoqpBolfAAGSBonBAADmBopXAACaAADUAACGBoxJBowXBovBAAHwAAFSAAB4AADMAAA4AAB2AAB0AAFaBr2lBr1LBp4DBpJTBo8RAAAuBpEjBo_JAABWBpBHAAAmBpDVAAAqAADoBpIZBpHVAAAqAADoAAB0BphjBpMJAABWBpgRBpPHAAAmBpfZBpYXBpTBAADqBpVhAACcBpXVAABOAADOBpehBpbBAABcBpdVAABOAADSAAB4AAEIAAA6Bp3ZBp2RBplHAAAmBp1JBpuXBppBAACKBprhAAByBptVAABOAADOBp0hBpxBAABcBpzVAABOAADSAAB4AADMAAA6AAB0BrARBqbhBqATBp9HAAAoBp_pAAAaAABmBqOjBqDJAABWBqNZBqKHBqHBAACwBqJXAACcAABiBqMfAAHQAAC6AAEIBqaZBqZJBqWHBqTBAACwBqVXAAByAABiBqYfAAFIAAC6AADMAAB0Bq_BBqujBqfJAABWBqtXBqmHBqjTAAAoBqlZAAG0AAEIBqsfBqpTAAAMBqrZAAHQAAEIAAC6AAB4Bq-ZBq9XBq2TBqzHAAAoBq1fAAAMAAC6Bq8JBq5HAAFWBq7fAAFIAAC6AADMAAB4AAB0AAGuBrgHBrZBBrQjBrFhAACwBrPXBrIfAADUBrKJAABWBrOTBrNVAAAAAADoAAA6AAB4BrYZBrThAACwBrXXBrWJAAFWAADMAAB4AAB0BrfhBreTBrdVAAAAAADoAAA6AAGuBr0VBrvZBrufBrlJAAFIBrtpBrqXBrpjAAHQAADMBrsjAAHQAADMAABmAAC6BrzjBryJAABWAAEIAAB0AAA2AAFQAABuB8RNB5mbBvnDBsQnBr9fAABYBsHJBsAlAACCBsCLAAAGBsEZAAGGBsGjAADMAAHQBsPZBsKlAACCBsMjAAFwBsOLAAAGAABWAADyBuOZBsTJAAGGBtBTBsWfAAGYBsqXBsZBAABiBsbLAAAGBshlBsejAABsBsgpAADiAADwBspVBskHAAAABsohBsnjAACcAABWAACwAAF6BtAhBs1BBsulAABcBswLAAAGBs0VBszjAAC2AABWAAF6Bs_HBs4VAAAABs6RAAAuBs-lBs9jAABsAABwAAB8AADUAAB4BtllBtShBtFBAABcBtHjAABsBtRpBtKfAAGSBtQVBtNHAAEuBtPXAACaAADUAABwAADwBtkXBtVBAABiBthHBtYfAAC6BtaLAAAGBtgRBtdVAAA2BtfjAABsAABwAAAMBtjjAABsAACkAAB4BuNRBt8VBtpHAAA2Bt1hBtyjBttBAAC2BtvXAACcBtxfAAD-AADUBt0LAAAGAABWBt7XBt4BAABiBt6LAAAGAACwAAB4BuMjBuDhBuABAAC2BuCLAAAGAAF6BuLXBuGBAABiBuKHBuJLAAAGAAF6AADOAAB4AABwAAEABu2fBuRTAAGYBullBuchBuVBAABcBuXpAAGSBubjBuaJAAEOAAG4AAB0BuepAAGSBukjBujXBuiJAAEOAAG4AABeAAB0Bu1RBuoVAAD-Bu0JBuvXBusBAABiBuuLAAAGAAF6BuzhBuyLAAAGAAF6AAB4AADsAAEABvmJBvljBu6lAAEOBu8LAAAGBvSRBvHXBvABAABiBvEHBvDVAAA2AAF6BvGhAAGaAACwBvRhBvKBAABABvQHBvNTAAAuBvPVAAA2AAF6AADUAAB4BvkVBvjTBvchBvXBAABABvZHAAAABvbXAAGaAADUBviXBvfBAABiBvhHAAAAAACwAAB4AAAMAABOAAB0AADyBztlBxKnBvrfAAH6BwVJBvuLAAFaBwGRBv5BBvyhAACABv0XAAH-Bv4pBv3HAABKAAAmAABeBwFHBv8VAABGBwEXBv_ZAAGQBwBjAADMBwDpAABKAADuAAGMAAAmBwQBBwJhAACABwPHBwMXAAH-BwOpAABKAABeAAAmBwUHBwTVAABGAABOAAAmBxJZBwuXBwZBAAH-BwlRBwcLAAFaBwejAABsBwkHBwhVAABGBwjhAACaAABSAAAmBwrHBwoLAAFaBwqVAABGAABOBwtLAAFaAAAmBw4RBw1hBwyBAACABw0LAAFaAAHKBw3jAABsAAE-BxCHBw_hBw8BAACABw-LAAFaAAHKBxBjAABsAAE-BxIBBxFhAACABxHjAABsAAE-AADUAADyBy2ZBx5LBxOJAABEBxQjAABsBxohBxTBAAGwBxdRBxcVBxXfAAD-BxZHAABqBxbXAACaAADUAABwBxfXAACaBxnVBxmTBxjfAACmBxlHAAAAAADUAAE4AABwBx4XBxrBAAA-Bx3HBx2VBxvRAABqBxxTAAAABx1fBx0pAAGSAADwAAG2AABwAACkAAB4BylRByOhByHBBx-JAAGOByGHByBfAADGByDjAABsByFpAAEwAADwAAAmByJXAACaByNfByMVAAD-AAGMAAHKBykXBybBBySJAAF4ByaHByVVAAF8ByXfAADUByZjAABsAABwAAAmByjVByiHByfJAAF-ByhjAABsAABSAAAmAAGIAAB4By1VBywTByrhByqHAAAAAAAmByvXByuHAAAAAAAmAAB4By0fByzpAAGSAAAaAAAMAABOBzmJBzljBy6LAABWBzMRBzBBBy-hAABABzAXAAGUAAB4BzHVBzEfAAD-BzGHAAGWAAAmBzLXBzKhAACaAAGIAAGMBzYTBzTBBzQhAABABzSXAAGUAAB4BzXVBzWHAAAAAAAmAABOBzkVBzfXBzefBzdpAAGSAAAaAAAMBzjfBzipAAGSAAAaAAAMAAAsAAB0BzsfBzrVBzqpAAGSAAG4AADsAADyB3HHB1UnB0XBBzyfAABIB0EJBz1hAACAB0BXBz4LAAA-Bz-RBz7ZAAF4Bz9jAADMAAHQB0AVAABGAABOB0DpAABKAABeB0WZB0HhAACAB0RXB0KLAAA-B0ORB0NjAAF0AABWB0QVAABGAABOB0VjB0UpAABKAABeAAE-AADyB01JB0aVAABGB0qRB0dfAABIB0nXB0iZB0hhAAGEAABcB0kjAADMB0mpAABKAADuB0ppAABKAAEGB00XB0zLB0uZAABEB0wjAADMB0ypAABKAADuAABOAAEUB03fAABIB1TZB06VAABGB1KXB1FRB1AjB0_hAACcAABcB1ELB1DpAABKAADwAABWB1JLB1IpAABKAAFGAABOB1SRB1RhB1QLB1PpAABKAAEGAAGMAABcAAEUAADyB2UZB2PRB12BB1jJB1aTAAHaB1cXAAF4B1ihB1fVAAF-B1hLAABEAAF6AAB4B1pXB1mVAAF8B1oLAAA-AAF6B11hB1wVB1tjAAGAB1vLAABqAABWB10jB1zLAAHSAAF6AABwAAB4B18JB15LAABEB17VAAF-AAF6B2OXB2HLB2ATAAA4B2CVAABqB2GjB2FhAACcAABcAABwB2NVB2MjB2LhAACcAABcAABWAAF6AAEEB2TVB2STAAAAAAEAAAB8B3GjB2vVB2YTAAAAB2kXB2jRB2cBAAF8B2gJB2fhAAGCAABcB2ifAAD-AADyAAEAB2uBB2thB2oJAABAB2sfB2rRAAD-AAEAAADyAAB4AAEEB3FLB28XB27JB20BAAA-B26RB23TAAA4B25hAABCAABcAAB8AADsB3ERB3DJB3ChB3BBAABAAAEEAAB4AADsAAB8AAF6AAB0B4JXB4ILB3tJB3MBAAA-B3OZAABEB3cjB3TRB3ShAABCAABcB3VnAADMB3bVB3aTB3ZhAABCAABcAAEAAAA2B3sfB3nRB3gTAAA4B3mpB3jVAAD-B3lhAABkAABcAADuB3rpB3qhAABkAABcAADuAAEaB4HjB36RB3xBAAA-B31ZB30hAACcAABcB35fB34VAAD-AADsAADyB4AZB39BAAA-B3_hAACcAABcB4GfB4FpB4ETAACmAAEyAAEuAADyAAFEAAAmB5ThB44BB4hJB4YRB4PjAABAB4TZB4SLAABEAAAmB4XfB4WnAACAAAB0AAEaB4gLB4bjAABAB4dZAABEB4fnAACAAAB0AAAmB4rZB4qLB4nRB4mjAAHSAAFEB4pjAAHSAAFEAAAmB43jB42VB41fB4wRAAD-B40TB4zpAADmAAEuAAEyAADyAADsAAFEB5SVB5FZB5EfB49RAAD-B5DTB5AJAACQB5CLAACmAAAmAAE4AADUB5RjB5QJB5PfB5KRAAD-B5OTB5NpAAEMAAEGAAE4AADUAAFWAADqAADSB5lBB5kfB5jVB5YRAAD-B5iTB5dJB5cLAACmAAAmB5hZB5gLAACmAAAmAAHmAADaAAFAAAFCAABcB7YLB67lB5qDAAAGB5snAAFaB6qZB6NhB5wBAAGwB58RB57XB50JAAByB52jAACcB56pB55VAAFGAABwAADwAABiB6MXB6LTB6AJAAByB6KVB6DHAAAAB6JfB6GjAACcB6IpAABkAABmAAC6AADoAAA6AABiB6pBB6oXB6fRB6SJAAF4B6YHB6VVAABqB6XjAAGyAABwB6ajAAGyB6epB6dVAAFGAABwAABmB6nTB6ifAAEkB6mVB6lHAAAAAAC6AADoAAA6AAB4AAGuB66jB6tJAABWB6zRB6yHB6xVAABqAADsAAFYB65VB64HB63TAAAAAAA6AAFYAADKAAB0B7XnB6-DAAAGB7CHB7BpAABKAACEB7WpB7VfB7QXB7HBAAHIB7LZB7KhAABkAABcB7PJB7OjAADMAABsAAFYB7UBB7ThAACAAACaAABiAAC6AABmAABuB8QVB77lB7oDB7dnAACCB7npB7gTAADiB7mfB7jHAAEuB7lRAAFGAAA6AABUAADEB76HB7rnAABGB75fB74pB7zBB7whAAEwB7yXAADUAAB4B73hB72XAABkAABiAAGuAADEAABUAAAmB8PfB8AHB7_nAABGAABuB8OpB8JBB8InB8FXAAHIB8HhAACAAACaAABuB8NXB8MhAABkAACwAAESAACEAABUAADCB9hnB9gfB85bB8WDAABYB8YHAABIB84VB8blAAH6B83pB8yBB8fXAAHIB8hhAACAB8tJB8sLB8lRAAD-B8rTB8oZAABEB8qjAAHMAACcAADaAAAmB8xZB8wjAAGgAAEQAAEIB82hB81XAABkAAEWAABcAAAcAAAkB9fVB88HAABGB9epB9dDB9AlAACCB9YXB9DBAAHIB9RZB9QLB9HjAAGgB9JRAAHCB9PTB9MJAAHGB9OhAABkAACkAAA6AAFQB9XJB9WLB9VjAAHEAABsAAFQAAEIB9chB9bBAACAAAEWAACaAAHgAAAcAAAkAAD8B-JbB-IVB-HfB-GpB9nlAAGSB9tHB9qTAAAAB9sRAAD-AAEAB-FDB9wTAAGYB-AXB9_LB94ZB91hAABkB93BAABiAAHcB9-jB97hAABkB99BAABiAAHcAAB0AAFaB-EhB-DRAAD-AAEAAAB4AAH8AAAcAAD8AAAkB_FLB_ElB_DpB-yDB-PTAADiB-xVB-wfB-THAAEuB-hhB-aJB-XXAABkB-ZBAABcAAEWB-gZB-dXAABkB-fBAABcAAEWAAEIB-njB-kJAABWB-mRAAFGAAA6B-vZB-uBB-tJB-sRAAFGAAA6AADMAAHcAAB0AAAKAAAEB_CHB_BVB_AfB-7hB-4BAAEwB-6XAABkAABiB-_XB--BAADUAAGuAAB4AAD8AAAkAAHgAAAcAABuAAFQCPADCJvHCGObB_LfAAC6CCZPCAABB_zhB_YZB_RJAAFYB_TlAABcB_VLAAAmB_XjAAC2AABWB_qnB_bNAAHcB_dVAADOB_flAABcB_pJB_ijAACkB_kLAAAmB_oRB_npAAEwAADuAAB2AAEIB_yjB_tJAACkB_vlAABcB_xLAAAmAAGiAAB0B_1XAABiB__pB_-nB_5NAAAgB_7lAAEuB_9LAAAmAADYAAB4AABeCBUnCAVNCAElAAH8CAGpAAAgCAUXCANVCAKhAAFsCAMTAAAEAADmCAPhAAHeCATRCASTAAEmAADmAADkAACYCA9JCAglCAZVAAEsCAbjAAFECAdZAAFYCAfpAAEuAADuCAiLAAAmCA8hCArjCAmVAABwCAqRCApXAAFuAACYAAB2CAtZAAFYCA7XCA2RCAxVAAA2CA1TCA0pAAFqAADuAACgCA6TCA5VAAFsAAB2AAA4AACYAAGwCBTZCBIlCBBVAAEsCBDjAABsCBHXCBGhAACaAABAAACYCBQhCBNjCBMXAACcAACYCBPLAAAmAABWCBSLAAAmAAGwAAEICCYXCBzZCBYJAAFYCBclCBbhAACaAACACBoRCBfLAAAmCBnNCBiTAAEmCBmhCBljAACcAABWAACAAAFaCByhCBrLAAAmCBxNCBwTCBvVAAAEAAB8AAEAAAFaAACACCXjCCClCB3JAAFECCBNCB-TCB7RAAEmCB9hAACaAACACCAhAACaAACAAAEICCORCCFLAAAmCCNNCCITAAEmCCMJCCLhAAFuAACAAAGiAAFaCCQLAAAmCCWNCCVTCCUVAAAEAAB8AAEAAAFaAAB0AACYCGNNCE4ZCD3nCDEJCCfLAABECC3RCCilAAGQCCkjAADMCCwXCCnVAAA2CCpBAABiCCrTAAHaCCthAAGECCvpAAHYAADmCCypAAHYCC2hCC1BAAHWAACYAABeCDDVCC-hCC7BAADOCC9XAAFsAACYCDApAAHYCDCTAAGoAAAMAABOCDajCDHVAAFoCDJpAAFkCDVXCDMlAABsCDURCDPBAABiCDRTAAFmCDThAACcAADmAAFGCDZhCDYBAAC2AACYAABeCDuXCDhlCDeVAAEsCDgpAAEuAADwCDtLCDkBAABiCDqRCDnVAAA2CDppAACGAADwCDspAACGAADwAABWCD2hCD1BCDyLAAFSCD0lAABcAABWAACYAAE-CEdXCD6BAABiCEMRCELhCD-lAACaCEGJCEBTAAHaCEDLAABECEFVAAA2AAF6CEIjAACcCEKVAAA2AABwAACACEQlCEPhAACaAACACEcVCEbTCEUJAAGoCEWLAAACCEajCEZhAACcAACAAABWAAEAAAB8CE3hCE2BCEhlAABcCErRCEkVAAA2CEqLCEnJAABECEpjAAC2AABwAAF6CE1VCE0TCEvJAAGoCExjAAC2CEzLAAACAABWAAEAAAB8AACYAAB4CGMJCFlnCFALCE9jAADMCE_pAACGAADuCFSRCFPlCFEVAAA2CFGpAAEuCFKXCFJjAADMAADuCFOhCFNBAABcAACYAABeCFRjAADMAAHQCFkTCFVjAADMCFdhCFclCFZBAABcCFbVAAEsAABOAAHQCFjXCFilCFhBAABiAACiAAHQAACcAAAMCGLjCF4XCFpBAABiCF3hCFsLAABCCFyRCFvVAAA2CFxlAACaAAF6CF2TCF1VAAGqAABOAAAMAACACGKBCGJhCF8LAABSCGERCF_pAAEwCGBVAAA2CGDlAABcAAF6CGITCGHVAADAAABOAAAMAAB4AACYAAB0AADyAAD8CIilCHbPCGSLAAAmCHaNCGVnAAH8CGzTCGYfAAAKCGapAAB-CGmjCGhXCGeVAAAECGgRAAEmAADoCGlhCGkBAABcAACYAABeCGyZCGtXCGqRAAEmCGsVAAAEAADoCGxhCGwBAABcAACYAABeAAB0CHHBCG2hAABcCHGRCHFXCHAZCG7JAAFWCG9fAADUCG_jAADqAAHMCHEjCHDJAAFEAABEAAB0AAB4AAA6CHZXCHYRCHXhCHSZCHNfAAHUCHPJAAHmCHRjAACcAAHMCHWjCHVJAAFEAABEAAB0AACAAAA6AACYAAFQCIfNCIWLCHfnAAFaCILZCHuTCHjfAAAICHpXCHmRAAA4CHoVAAACAADoCHthCHsBAABcAACYAAB4CIGXCH7hCHyBAABcCH6RCH1jAACcCH3pAAEuCH5JAAByAADwAAA6CIFBCIERCH_jAADqCIBJAACKCIDVAAA2AABwAAA6AACACIKBCIJhAABcAAB4AACYCIVjCIOJAABWCIUfCIRTAAAICITpAAEuAAG4AADyAAB0CIaRCIZpAAEuAADECIeVCIdpAAEuAADEAABOCIhpAAEuAAAcCJunCJZNCIuPCIpTCIopAAAgAACECItRCIspAAAgAACEAAA6CIyLCIxpAACGAACECJYpCJJRCJEJCJDfCI4TAAEeCI-hCI7BAAEwCI9XAABkAACYCJCBCJBXAADUAACaAACOAABUCJIfCJHVAAA2AADCAABUCJXVCJWfCJRhCJOBAADOCJQXAABkAACYCJVXCJUBAADUAACOAACaAABUAABOAACECJdPCJcLAAAmAAFQCJtfCJspCJrVCJmBCJjhAADOCJlXAADUAACaCJqhCJpXAABkAACYAACOAAAkAAAcAAD8AABuCLbPCLaVCLZfCKkbCJ1LAABUCKjpCJ4lAAGSCKANCJ7TAAAECJ9nAAAgCJ_RAAD-AAEACKWJCKDRAAD-CKNhCKGjAADwCKMnCKJXAABkCKLBAAG6AACYAAFaCKVnCKQjAABwCKUBCKTXAABiAADYAAGwAAFaCKehCKdnCKaBAAG6CKcXAABkAACYAAFaCKiXCKhBAABiAAGwAADYAAAUCLYpCKvNCKoTAAAECKqnAAAgCKulCKtRAAFGAAA6AABuCLXLCKyRAABOCK8JCK1jAADwCK3ZAAFICK7lCK6nAAF6AAB0AABsCLWZCLHXCLAhAABkCLCBAAHKCLGlCLFjAAHQAABAAACOCLPlCLKnAAF6CLOBCLNhAABcAAB4AACYCLVBCLUnCLThAAGIAACaAABuAACYAAEIAAFQAAAUAAAOAACoCO_NCNqnCNBbCNAfCLhlAAH6CMZJCL8LCLlTAACmCLxBCLohAAFSCLwVCLrjAADMCLtRAACICLvXAABiAADaAAAACL7VCL0jAADMCL2RAACICL6hCL5ZAABEAAD2AADcAAAACMKhCMHZCMATAACQCMGVCMDBAAG6CMFXAAGEAACYAAAACMJjAADMAAC4CMYBCMRRCMOTAACyCMQVAAD-AAAACMXTCMUjAADMCMWXAABiAACuAAAoAACwCM_ZCMqhCMdjAAGgCMpLCMgBAAFSCMoVCMjRAACICMnpCMmTAACmAAD4AAAUAACoAABWCMyRCMtjAAGgCMxXCMwBAABiAACkAACeCM4BCM1XAABiCM3jAAGgAACeCM-TCM9VCM8jAAGgAACkAACoAADcAACUAAAOCNpLCNgJCNFlAAFaCNVBCNUpCNPTCNKjAADMCNOZCNNfAACQAAAOAABsCNTRCNSVAACIAAAAAAA6AAAUCNfhCNeVCNdfCNcpCNbXAABkAACYAAAUAAAOAACoAACOCNoZCNjlAAFaCNnjCNmfAAGgAAAOAACWAACUAACsCO-VCO9fCO8pCOfbCNwlAAGSCOGXCODTCN0LAACmCN6JCN3ZAACQCN5jAAEMAAB0COCjCOBZCN-hAABkCOABAABiAACAAACUAABWCOFRAAD-AAEACOehCOVZCOSTCOLJAACQCONRAACyCORjCOQBAAC2AACYAAD6COURAAD-AAEACOdjCOcJCOZTAAEMCObRAAD-AAEAAACUAAB0AAB4CO7lCO2XCOvZCOkhAABkCOuLCOtBCOoTAACMCOqJAACKCOsRAAFGAAA6AACAAACsCO1JCO0jCOzLAABWAACsAAB0AACUCO6BCO5hAABcAAB4AACYAABuAAAUAAAOAABGAABgCbSHCbRbCXGPCTJlCQ6LCPHfAABUCPzBCPKhAACwCPMXAAESCPynCPjRCPQVAABOCPipCPTNAAAgCPbJCPWjAABWCPYTAAAaCPaZAABEAACcCPdTAAAaCPhZCPgjAABsAAEQAACQAABeCPxpCPmNAAAgCPsJCPpjAABWCPrVAAF6AAB6CPwZCPvVAAF6AAB6AAEIAABeAAB4CQfnCQMRCP3VAABOCP5NAAFaCQLXCQEZCP9jAABsCP_JAABECQBTAAEACQDhAACaAABACQKJCQHjAABWCQJhAACaAACiAAEIAACYCQeXCQVJCQQjAABWCQSZAABECQUhAACaAACiCQXNAAFaCQdZCQahAACaCQcjAABsAABAAAEIAACYCQ5XCQqjCQjJAABWCQnRCQmhAACaAACACQphAACaAACACQ4ZCQ1RCQuJAABECQ0NCQxTAAA4CQzhAACaAACAAADMCQ3hAACaAACAAAB0AACYCSOBCRlJCREfCQ_jAAFgCRBZAAFICRDnAAH6AAB0CRQnCRPNCRIhAAHcCRKjAADMCRMZAAGQCROpAAAgAADuAAAGCRWjCRThAACkCRVXAAFUAAB4CRkZCRdRCRaXAAFWCRchAAFcAAB4CRjVCRghAAFcCRiXAAFWAAB4AAB6AAB0CSNNCRwnCRpfAAH6CRrhAAHcCRtpAAAgCRvXAAIAAABeCR6fCRzhAADGCR3RCR2XAADUAAB4CR5TAAAKAAAuCSMZCR_hCR-jAABsAAHECSLXCSGRCSDVAAF8CSFjAABsAAHECSKVCSJTAAAEAAAuAAB6AAB4AAC-AAAGCTEnCStRCSSfAAH6CSgZCSfNCSWJAAGQCSYTAAEACSeXCSbhAACaCSdpAAAgAADmAACYAAAGCSsJCSlpCSkNAAAgAAAGCSrXCSqjCSpNAADMAAAGAADuAACYAAC-CTDNCTCTCS3JCSyfAAAKCS0pAAAgCS2VAAAEAAB6CS5pAAAgCTBXCTAZCS9fAAAKCS_VAAAEAAB6AAC-AACYAAAuAAAGCTIXCTHhAACaAACAAACYCU9BCUQLCT7RCTkTCTPfAAAMCTRNAAA4CTbZCTUJAABECTWXAAESCTahCTZjAAECAAEOAADWCTjjCTeXAAESCTihCThJAACkAAEIAADWAADICTmXAAESCT6hCTxjCTqJAACkCTsZAAECCTwNCTvnAAHcAACCAAEICT5ZCT0JAABECT4NCT3nAAHcAACCAAEOAADIAADWCUPnCUMhCUFjCUAJAACkCUCNAAHcCUEZAAECAAEICUHNAAHcCULZCUKJAABEAAEOAADICUOXAAESAADWAACCCU8NCU7nCUUhAAHcCUqTCUXpAAAgCUpXCUafAAAKCUcVAAAECUoRCUjZCUgJAAFWCUijAAFmAABWCUnjCUmJAADMAAC-AADIAAB6AABeCU6XCUxJCUujAADMCUwZAAFWAADICU5RCU4ZCU1fAADUCU3pAAAgAADiAAC-AAAuAADWAACCAAAGCXFXCWcRCV1LCVYTCVDfAAAMCVFNAAA4CVTjCVMJCVJVAAAsCVLhAABCAABcCVOVAAAsCVSZCVRhAACcAABcAAEICVXZCVWJAABEAAEOAADICV0hCVfJCVcjAABCCVeZAABEAADICVtjCVifAABUCVkZAACcCVsNCVrnCVoVAABOCVqpAAAgAADiAACCAACQCVzNCVynCVxpAAAgAADiAACCAAEOAABcCWbNCWMJCWDTCV6ZAAHaCWCjCV9pAAB-CV_fAAAKCWBnAADMAACCAADICWLnCWGjAADMCWKZCWJhAAGEAABcAADIAACCCWajCWVTCWUnCWRfAAAKCWTZAAFmAAC-AACCCWZZCWYhAACcAABcAAC-AABWAAAGCXEnCXDhCWwjCWlJCWiNAADMCWkLAABCAAAGCWtNCWsTCWpfAAAKCWrVAAAEAAB6AAAuCWvZAACcAAEICW8NCW7TCW0pAAAgCW6ZCW3JAAGECW5VAAAEAAB6AADIAAAuCXCJCXBZCXALAABEAAAGAADIAAEOAABcAACCAACYCa-LCarNCYalCXLnAAFaCYBZCXkXCXPhAACaCXbRCXSTAAA4CXaBCXVVAAF8CXXJAABECXZjAABsAABwAACACXjTCXefAACmCXiVCXhBAADeAACAAAB6AAAuCXsfCXnTAACmCXrBCXqhAADGAAB4AACYCYABCX_hCX2RCXxJAABECXzjAABsCX1pAAEwAADwCX-VCX5JAABECX7jAABsCX9pAAEwAADwAAB6AAB4AACYCYZjCYEJAABWCYYfCYTXCYMRCYJTAAA4CYLpAAGSAAG4CYSVCYPBAADUCYRhAACaAACAAAB6CYXBCYWhAADGAAB4AACYAADyAAB0CZqRCZHXCY2ZCYfTAAA4CY1nCYiJAABECYsBCYlVAACICYrjCYofAADUCYqpAADgAADiAAHoCYwjCYvhAACcAABcCY0pCYzVAACIAAHoAADiAACCCZGjCY7JCY6nAADMAACCCZFfCY-TAAA4CZEpCZBBAADUCZDVAAD-AADsAADiAADyAADICZpBCZohCZZZCZMTAAA4CZYnCZPVAACICZRJAABECZXjCZUfAAC8CZWpAAEwAADiAAHoAACCCZnjCZgJCZdTAAA4CZfnAADMAACCCZmfCZjTAAA4CZlVAAD-AADsAADyAADIAADWAACYCaOBCaNnCZyJCZvjAADMCZxZAABEAADICaApCZ5fCZ2XAADUCZ4hAAEwAADWCZ_ZCZ8hAAEwCZ-XAADgAADWAADyCaMZCaLTCaEfAACmCaKVCaHXAADeCaJhAADOAABeAAB6AAAuAAG4AACCCaqXCapTCaeZCadnCaUJAABECaWfAACmCacVCabjCaahAACcAABcAAHqAAB6AACCCaojCajJCainAADMAACCCanVCamfAACmAADyAAB6AADIAAAuAACYCa9pCa8fCavlAAGSCa7VCa2BCazhAAEwCa1XAADUAADWCa6XCa5hAABkAABcAACYAAAkAAD8AAAcCbQVCbPfCbOpCbDlAAGSCbJBCbGhAAEwCbIXAADUAADWCbNhCbMXAABkAACYAABcAAAWAAASAAAQAABaCbqPCbpbCboVCbnfCbclCbZnAAH6CbbpAAGSAAAUCbmpCbfLAABUCblNCbiTAAAECbknAAAgAACCAAAGAAAUAAAOAACoAABaCcaLCcZNCcYbCb3lCbwnAAFaCb2fCb1VCb0pAAGSAAAUAABGAAAOCcXnCcGJCcBRCcAfCb9TAAA4Cb_VAACIAAAAAAAOCcFTCcEfAACmAAAOAAAuCcWZCcPRCcOfCcLTAAA4CcNVAACIAAAAAAAOCcVTCcUVCcTfAACmAAAOAAA2AAAuAACUAACCAABaAABgAAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0269
