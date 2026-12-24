module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0168

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [896, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 296, 304, 513, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [68], [129], [130], [72], [257], [132], [516], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨67910, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨67596, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨2646, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨3232, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2704, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3372, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨37520, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨529040, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨7456, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24726, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨52320, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨86678, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (4,8), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨68896, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24656, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨86608, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨52522, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨27142, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨49158, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨43520, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨786438, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655365, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨393312, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨786624, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655520, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨6928, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨528553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82025, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37033, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨49344, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨29194, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78336, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨67753, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6313, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84160, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨589836, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81930, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24858, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨419328, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312960, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1392640, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606400, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨1343680, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1050636, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2844, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72]⟩⟩,
  .edge ⟨37248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4880, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395034, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨67968, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181856, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨3267, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1181891, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨655555, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨75920, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1081356, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1817, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1051008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41244, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨528396, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417840, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨5129, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74000, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418073, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨393514, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26410, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨658432, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨3077, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨26115, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨76288, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨108320, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108041, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27328, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83974, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1181701, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨5408, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115008, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26208, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨26441, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨82240, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29504, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393545, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1573248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312774, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨696368, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨394832, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨41013, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨679990, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨24627, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181798, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨655462, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨1182720, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨3174, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨1313888, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨789600, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1261664, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1228896, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨737376, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨704608, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1359872, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨868352, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨835584, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨84069, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨49253, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42656, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨75552, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393382, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨659465, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6746, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53258, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51792, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53353, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37893, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨657040, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨681664, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨1573066, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6437, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4698, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396480, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6346, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68617, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789507, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨790819, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4764, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29388, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659744, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨480256, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨87136, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨82124, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53568, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99993, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27468, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨49484, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨655660, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨860240, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨729136, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨598102, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [68]⟩⟩,
  .edge ⟨1212518, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨791120, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨660016, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨528982, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨37190, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1212421, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨73884, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393413, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨529568, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1597594, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1599146, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1311040, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179971, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5509, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42501, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨100117, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨472144, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨78896, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1315936, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1184768, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1050793, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179936, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨704515, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨42796, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨786764, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨1573190, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨528677, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573157, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573033, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598069, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨528949, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨786533, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨45113, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4665, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434230, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430646, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1599270, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1597718, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5226, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨721184, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨529413, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨1574677, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1599301, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26278, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨1050917, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨813568, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨475424, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45146, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313360, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1182256, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1351760, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨442668, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨475308, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442528, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨7491, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1337004, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1335452, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422572, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨420512, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨475145, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1685, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨417941, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨2613, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨394902, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38048, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1261734, ⟨[(2,6), (3,6), (1,7), (3,7), (2,9), (4,9), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨87206, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1574553, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49315, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨26309, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨87237, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1051936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1261765, ⟨[(1,6), (3,6), (2,7), (3,7), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1599177, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84131, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1051193, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106553, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53539, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114979, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82211, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1051408, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨704810, ⟨[(2,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨30998, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨420652, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨786595, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨681804, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨657180, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨659562, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310825, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790633, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨827472, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1051657, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1051754, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68714, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨720905, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179657, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44080, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨442373, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨811152, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨812549, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨438330, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655753, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨49546, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨681866, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨786826, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BiiRAeFPAIWXAAvLAAGVAAAaAASFAAJHAAAgAALBAAAQAANhAAB-AAPpAACOAARZAAAGAACYAAUpAACOAAWZAAAGAAYhAAB-AAoHAAnjAAglAAdBAAAWAAfnAABGAAGQAAinAABGAAmdAAlBAAAWAAGQAABuAAFeAAunAAtfAAsjAABGAAFeAABeAABiADVNAAyhAAB-AA0pAACOAA2ZAAAGACgHAA5FAAAgAB5dABWbAA9JAAAwAA_TAACuABNnABCDAAAKABGjABFVAACiAAAMABIfAABUABMVABLlAABEAAGAAAAMABVBABQDAAAKABUjABTlAADAAAA-AAE6AAF2ABsnABZfAABUABnVABcjAACiABeDAAAKABmBABlTABiJAAAcABklAABEAAF-AABYAAFAABrBABqjAAIMAAFeAAECABwJABvTAAAcAABYAB4BAB3jAB0DAAAKAB2lAADAAAA-AAEyAAF0ACflAB8nAABEACSBAB_jAADAACJJACCTAAAcACEDAAAKACIbACHfAABSAAA4AABYACRbACMDAAAKACQTACPfAAA6AAA4AAE6AAEyACYJACXVACWjAAEOAABAAAGQACebACdjACcVAAEOAAGQAABAAAF0AABuADMFADHdAC4BAClVAACkACtJACobAAAwACqDAAAEACsTAAAcAABYAC3jACwDAAAEACylAAFEAC2TAC1bAACuAAFaAAAMAAFeAC-JAC7bAAAwAC9TAAAcAABYADGjADFTADCbAACuADEfAABUAAF6AAF8AAIAADLlADKDAAAEAABkAABuADUnADTfADQdAABUADSlAABEAABuAABeAABiAFLJADYTAAAcADahAAB-ADcpAACOAEcdADzFADgZAAAGADiHAAAgADsBADlVAACkADrlADqDADpjAAA8AAFeAAGGAAFcADyjADxDADwbAAAoAABYAAACAAIAAENHAD2ZAAAGAD6DAD5bAABmAABYAEEjAEDBAD-nAAIMAECbAEBlAACcAAA-AABYAAACAEMBAELlAEKfAEJbAABSAABYAAE2AABCAAACAEbnAEafAERZAAAGAETlAADqAEZBAEYVAEXjAACiAABCAAFcAAHwAABeAABiAE6HAEfZAAAGAE5jAE4lAEjFAAAgAE3VAEuBAEnnAACiAEpDAAA8AEtbAEsfAABSAAA4AABYAE2DAExnAACiAE1bAE0fAABSAADuAABYAAACAAEgAABuAADeAE8ZAAAGAFKBAFJjAFCFAFBVAACkAAEgAFIfAFHnAFGVAACiAAEgAABiAABeAADeAABOAFNZAAAGAGpHAFQFAAAgAFunAFTpAACOAFVhAAB-AFpdAFgVAFZjAACiAFflAFcDAAISAFefAADqAAE2AABCAFolAFjfAADqAFnBAFmDAAISAAGIAAECAAFcAFtVAFsjAACiAADeAAEgAFwhAAB-AGajAGNBAF0pAACOAGClAF3DAAA8AGBTAGAbAF7fAAA6AF_VAF-dAABoAAA4AAGIAAE0AAE8AGMdAGLbAGKTAGJDAGIVAACmAAFcAAA-AAE4AAEwAABuAGZbAGYTAGRfAAA6AGXVAGWdAGVlAABoAAF4AADuAAECAAF2AAF0AGodAGnbAGmBAGlTAGgpAACOAGkDAGjVAACmAAFeAADUAAE6AABAAAEyAADiAHfnAHEfAGtpAACOAGvhAAB-AG9dAG6VAG3BAG0lAADqAG2jAACiAABCAG5lAADqAAHwAG8lAADqAAFcAHDVAHCBAHBjAACiAADeAABOAAEgAHUBAHHpAACOAHTFAHKVAACkAHQdAHPlAHODAAA-AAGGAAFcAHShAAB-AAEgAACKAHedAHXpAACOAHdFAHcDAHblAAA-AAHwAAACAACKAAEAAIBBAIAFAH1jAHkpAACOAHqlAHnDAAA8AHpVAACkAAGGAHshAAB-AH0dAHzbAHyTAHxDAAA2AAFkAAE4AAEwAABuAH3hAAB-AH_dAH-bAH9TAH8DAAA2AAHuAAE6AAEyAADiAACUAIVFAIUjAITDAIGhAAB-AISdAIRlAIKpAACOAIQTAINbAAA2AIPfAAA4AAF6AAF8AAHyAABOAAACAAD4AACUAWsFALvfAIaHAAAgAJaNAIddAABUAI1nAIqBAIhLAAAQAIjlAABEAIlZAAB4AInpAADCAIphAADQAABuAIspAADCAIuZAAB4AIwhAADQAI0VAIzlAABEAABuAACYAJNBAI4ZAAB4AI6hAADQAJMlAI9jAAFEAI_pAAByAJLVAJETAJDDAAAEAABkAJKbAJHLAAAQAJJJAABSAAE6AABYAACiAADoAJPhAADQAJZjAJYlAJTpAAByAJXVAJWDAAAEAABkAAESAADoAAH-AKOLAJdBAAAQAJfZAAB4AKFjAJihAADQAJ0dAJllAAGqAJzVAJsTAJpnAABGAJrDAAA4AAFkAJwJAJvbAABSAABYAJyDAAA4AAD6AACYAJ2pAADwAKEVAJ_TAJ6JAAAMAJ-lAJ9DAAD2AABkAABuAKDJAKCbAABSAABYAAAyAACYAKNVAKIhAADQAKMnAKLpAADCAAIAAAD4AACYALUBALLVAKSZAAB4AKaJAKVTAAG4AKXbAABSAKZhAADQAABYAK8TAKrdAKklAKfnAADqAKhjAAIEAKjDAAA4AAHuAKqjAKnnAABAAKpDAAA4AAFkAABCAK1jAKupAADwAKwhAADQAK0lAKzDAAA8AABkAABuAK3hAADQAK7nAK6pAADCAADeAADiALKDALDjALAlAAA8ALCnAABAAAE4ALJlALGdAAA4ALIhAADQAAAyAABCAAD6ALNpAADwALTjALSlALRDAAA8AAH4AADaAADWALWpAADwALuVALfJALahAADQALedALdDAAA4AAACAABOALtlALqdALpTALknAADqALojALnDAAA4AAACAAIAAAHWALshAADQAABOAAHwAAH2APZnALyHAAAgAMcLAL1BAAAQAL3jAABGAMZVAL6ZAAC0AMADAL9NAAAEAL_pAADCAAIAAMYdAMNNAMEhAABwAMIbAMHlAABEAAA8AMMTAMLlAABEAAA8AAA6AMRTAMQpAADCAAIAAMXJAMWbAMVlAAIGAAA8AAA6AAD6AAD8AMbpAADCAADWAN0NAMflAABEANXBANUdANBTAMwJAMlVAAG4AMnZAAAkAMpDAAAEAMrhAABwAMtjAABAAMvpAADCAADWAM8VAMzZAAFSAM1DAAAEAM3bAAHKAM5hAABwAM7jAABAAAIKAM-jAABAANApAADCAADWANDhAABwANTbANGDAAAEANQVANJZAAFSANLJAAAwANNjAABAANPpAADCAAGiANSJAAAwAAAMAAA6ANWpAADCAADmANZpAADCANzdANoJANdhAABwANnVANkTANhZAAAkANjjAAEEAAIAANmbAAAwAAA6AAESANyVANxTANshAABwANwbANvjAAEGAAIAAAHYAAHWAAH2AADmAPOVAOhBAN4ZAAFSAOMTAN7JAAG4AOFdAOClAN_DAAA-AOBbAAIIAAGeAOEjAABAAABCAOLDAOIlAAA-AOKpAADCAADmAAD8AOaJAOZbAOUdAORlAAIGAOTjAABAAABCAOWjAABAAOYpAADCAADgAAA6AOgDAOdlAAA-AOfpAADCAAGgAAD6AO7JAOudAOrlAOmbAAIGAOqTAOpDAAA-AAACAAA6AOtpAADCAAHwAOwpAADCAO6jAOzTAAEEAO5hAO4lAO3DAAA-AAACAADmAABOAADgAPFdAO-pAADCAPElAPDTAPCDAAA-AAACAAHWAAHwAPHpAADCAPNlAPMTAPLDAAA-AAACAAD-AADmAPQpAADCAPYBAPXdAPWlAPVDAAA-AAH4AADaAAAqAAH2APbHAAAgAR5BAPeLAAAQAQsNAQVdAP6bAPjJAAAwAPvVAPmZAAFSAPoDAAAEAPulAPrjAAFEAPtTAAHKAAE6AAFkAP5jAPylAAFEAP0DAAAEAP4TAP3ZAAC-AAFkAAAMAACiAQOjAP9hAAC8AQNTAQADAAAEAQGVAQDZAAFSAQFlAAFEAAFkAQMJAQJlAAFEAQLZAAB6AAFkAAICAAA6AQUJAQTTAQSVAAG4AACiAAA6AADGAQrlAQYjAAFEAQqVAQjJAQcTAAG4AQibAQfDAAAEAQhZAAFSAAD8AAA6AQpbAQmZAAFSAQoDAAAEAAD8AADGAACiAADqARgVARXdAQ8JAQxTAAG4AQ7bAQ0ZAAFSAQ2DAAAoAQ6lAQ5jAAG6AAHuAAFkAAA6AQ-ZAAFSAROTARHbARCDAACmARGlARFjAABoAAHuAAFkARNlARMjARLDAAA8AAGeAADGAAH0ARWbARVDARUlARTjAAA8AAE6AAE4AAD6AAA6ARflARejARbZAAFSARdDAAA8AAD8AADkAADqAR4dAR3lAR2jARlDAAA8ARtJARobAAG6ARsTARrZAAB6AAGGAAA6AR1TAR0ZARzhARybAABYAAICAAH6AAGGAAAMAACiAADcAAAqAWJjATWLASxlAScVAR_NAABCASRTASCJAAAMASMdASFhAAGcASHDAAD2ASJZAAC0ASLbAABoAAGeASOZAAC0ASQDAAD2AAD8ASTZAAC0ASVDAAD2ASbJASabASZdAACWAAD8AAA6AAD6ASwhASfdAAGcAShNAABCASjDAAD2ASvZASqTASnJAAB6ASpbAABYAAAwASuJAStbAACaAAA6AAAOAACYAAESATVdATMVAS1ZAAC0AS_bAS-DAS5NAAAEAS7JAAAoAS9TAAGWAAE4AAFkATHNATChAAC8ATGTATFDAAAEAAFkAAA6ATLJATKTAAAMAAA6AAH0ATUhATPNAAC8ATTDATSpAAFiAAH2AAEUAAESAADqAUwNAUHdAToJATbbAAAwATnTATkVATfZAAB6AThlAADIATjDAAAEAAFkATmZAAB6AACYAAA6AUAVAT3TATwZATthAAC8ATvbAAC-AAHYAT2bATzlAABoAT1DAAAEAAFkAAF6AT_ZAT6hAAC8AT-bAT9pAAFeAAHWAAA6AAF8AUGbAUFTAUEZAAC-AACYAAAMAAICAUvlAUeVAULDAAAEAUdZAUUJAUPTAAB6AUTbAUShAACaAABkAAA6AUcbAUXpAAFOAUbTAUahAABYAABkAAHWAADOAAD8AUobAUnZAUmhAUjJAACaAUlTAABYAAAMAAESAACYAUuTAUtJAUsZAAB6AACYAAICAAA6AADqAVwVAVbdAVGJAU7ZAU2TAAB6AU6bAU5DAAAoAAACAAA6AVFlAVAbAU_DAAAoAAACAVETAVDDAAG-AAACAAA6AAHyAVUZAVPbAVKpAAFeAVOTAVNlAABoAAHwAAHWAVTlAVShAAEeAAHYAAH0AVaTAVZlAVYbAABoAAF6AAHyAAF8AVvlAVmJAVlZAVgTAAB6AVkhAVjbAACaAAA6AABOAAEAAVuZAVtbAVsTAVrhAABYAABOAAD-AAAwAAEAAADqAWIlAWHdAV-JAV9hAV8DAV3bAAAoAV7TAV6ZAAAsAACYAAA6AAACAAESAWGTAWFhAWEZAWDpAABuAAH2AACYAAESAAAMAAAqAADcAWrVAWgdAWfZAWehAWPLAAC0AWRNAAC8AWZJAWYDAWVTAAAsAWXbAAAoAAA6AAACAWdlAWcpAABuAAIAAABCAAH-AAD4AWqlAWlLAWkZAAC0AAD4AWpNAWoDAAAEAAFmAADkAADqAACiAdWHAYpnAW6LAWxBAAAWAWzjAABGAW3fAW2pAADCAACyAW5pAADCAACyAXoNAW9lAABEAXFfAXAdAABUAXCpAADCAXEDAAAKAADEAXZBAXIDAAAKAXYdAXLjAAIMAXVJAXSTAXPZAAAkAXRpAADCAADEAXUbAAAwAAA6AXXpAADCAADEAAA4AXldAXcDAAAKAXgJAXfpAADCAADEAXkbAXjpAADCAADEAADKAXnpAADCAADmAYCfAXrpAADCAX9DAXudAAIOAX6jAXxBAAIMAX3JAX0ZAAB4AX2hAADQAADsAX5hAADQAADsAX8lAAISAABCAYBjAYABAAIMAAACAADSAYMBAYFjAAIMAYHpAADCAYLDAYKlAAISAABCAADSAYodAYnDAYaJAYRbAABmAYZTAYUlAAISAYYVAYXjAAEEAABCAACkAAA6AYmVAYdlAAISAYfpAADCAYlTAYkjAYjbAAIQAADKAABCAAGgAACkAAACAADuAadfAZQNAYtdAABUAY9BAYwDAAAKAY8lAYzpAAByAY1ZAAB4AY3jAADAAY7VAY6hAADQAACwAACiAAA-AY_DAAAKAZPlAZCpAAByAZOjAZNVAZGLAABCAZKJAZJhAADQAACwAZMhAADQAACwAACkAABAAAA-AZyLAZTBAAAWAZxVAZWZAAB4AZYhAADQAZoTAZhdAZgjAZdlAAGqAZfDAAIOAAA-AABAAZnlAZmjAZlDAACeAACwAABAAADoAZwbAZrJAABSAZvDAZudAAIOAAAyAAAYAABYAACkAZ-DAZ1dAAIOAZ3hAADQAZ9jAZ8BAZ7lAAA8AADoAADsAADiAacBAabjAaalAaDhAADQAaNJAaGZAAB4AaIbAABSAaMTAaLVAACMAADYAABYAaZTAaQpAADwAaYVAaTZAAB4AaXbAaWdAABoAACwAAE0AADYAAAYAAA-AADUAAACAb7BAagLAAAWAa4NAajDAAAKAa3dAa2lAanjAADAAa1VAawbAarTAAC6AatJAAAwAavpAAFOAAGiAa0TAazJAACMAADGAAA6AACiAAA-AAA4AbojAbTlAbQdAa9DAAA8AbPVAbITAbBZAACYAbDJAACMAbFhAAG2AbHbAABoAAE0AbKhAAG2AbObAbNJAACcAAAYAAA6AADYAbSDAAA8AAA4AbndAbmVAbdJAbcDAbZTAACMAbbbAABmAAA6AAA-AblbAbkDAbhTAACmAbjZAACYAAE4AAA-AAH0AADcAADqAb6dAb5DAb4VAbzbAbuTAACmAbwJAABmAbyZAACYAAE6Ab3JAb2TAACMAAA6AADGAACiAADUAADkAdVjAdUVAdJdAckLAcTlAcCNAABCAcEhAAGcAcMTAcHJAAAMAcJDAACeAcLbAABoAAE0AcSbAcPDAACeAcRJAACWAAAYAAA6AcjDAcWNAAAKAcebAcZTAACgAcbJAABmAcdZAAC0AAE4AciJAchTAAAMAAA6AAH0AAA-Ac4JAcvNAcobAAAwAcuTAcrDAAAKActlAADIAAA-AAA6Ac3DAcybAABmAc2TAc1lAAB8AAF4AAA6AAACAdCNAdBTAdAbAc9DAAAKAc_lAABoAAA-AADKAAG8AdITAdHbAdGlAABoAAF4AADKAAG8AdTlAdOLAdNDAACeAAA4AdSNAdRDAAAKAAA4AADuAADqAACkAABAAdefAdbnAdapAADCAAB0AddhAADQAAAUAeEpAdhnAADCAeDZAeChAdzdAdmNAAC8AdsLAdpVAAC0AdrjAAFiAACiAdulAABuAdyVAdxjAAFeAABCAADcAd5LAd2VAAC0Ad4jAAFiAACiAd9NAd8lAAFOAADqAeBVAeAjAAFeAADkAAAqAAAUAAAAAAB0A_dLAsINAl7FAgWHAeLBAAAWAepXAeODAAAKAeQVAAAeAeShAAAUAeUZAAAAAeWpAAB0AeojAeldAeafAAEsAegTAedbAAEqAefJAAB2AABSAekJAejbAAAwAABYAAAiAenlAABCAABuAAFeAe_nAesjAAEuAeuZAACUAewhAABiAeypAABqAe0lAAFqAe-dAe5bAe4DAAAKAAA8Ae9TAe8DAAAKAAA8AABYAABuAfjfAfCdAAEsAfEDAAAKAfelAfHpAACKAfbVAfSTAfLbAAFoAfNJAAAMAfPZAACQAfRhAABeAACIAfUZAACQAfaJAfXbAACSAfZhAABeAABYAAAcAfdjAABCAACiAfiVAfhhAABeAADoAAEUAgDdAf0JAfnbAAAwAfphAAC8AfzTAfsVAAAMAfyjAfvDAAAKAfxlAABCAAEUAACiAAA6AgCTAgBbAf4VAAC4AgAjAf7hAAC8Af9DAAAKAf_lAABCAAEUAACiAABSAAAcAgVlAgGjAABCAgUVAgJZAAC0AgNTAgMDAAAKAAFmAgTJAgSbAgRDAAAKAAFmAAA6AAAcAACiAADqAioBAgZDAAACAhDnAgcZAAFuAgqhAgfdAAC8AghjAABAAgnXAgkVAAAuAgmpAAFwAAFeAgpfAAFGAAD8AgspAAFwAhCdAgvfAADuAg5bAg2VAgzTAAC4Ag1JAAAwAAAiAg4jAABAAAFeAhBTAhAJAg9VAAAMAg_jAABAAAFeAABSAABYAABkAh9dAhcXAhHVAACkAhJhAAC8AhLpAAGYAhNZAAEKAhTJAhQbAAAwAhSTAAG8AABYAhbTAhWfAADuAhajAhZlAABCAAFkAAFeAAAkAhefAADuAhuJAhhbAAAwAhtTAhkVAAAMAhsjAhnhAAC8AhplAABCAhrZAAB6AAFkAACiAAA6Ah8TAh7bAhyVAAC4Ah6jAh1hAAC8Ah3lAABCAh5ZAAC-AAFkAACiAABSAAAcAiHXAiApAAGYAiCZAAEKAiGhAiFfAAFGAAD8AABkAijlAiWJAiTVAiMZAAC0AiOTAAAMAiSbAiRfAADKAAD8AABWAiVjAABCAACiAiiTAiZpAAFOAihbAieVAidhAAD0AABkAigjAABCAACiAAFKAAAcAinhAimfAAFGAADqAABkAkShAirdAAC8AjbVAiuXAAAuAiwZAAC0AjEnAizjAAGOAi1lAAGMAjDDAi8JAi5bAACaAi7pAAFsAAIAAi-fAAGKAjCTAjBpAAFsAADmAAAcAAA8AjQTAjPjAjIlAABCAjOfAjLbAACqAjNDAAGKAAFkAADqAAD4AjaJAjZjAjUlAABCAjYfAjXDAAGKAAFkAADqAAD4AAAcAjxjAjenAAGOAjgpAAFiAjwXAjjDAAASAjpTAjmJAABMAjobAACoAAFKAjvJAjuZAjtbAACaAACmAACYAAHGAAH2AkRZAkIXAj1DAAAIAkBTAj4JAABIAj6bAABYAkAlAj9nAAEmAj_pAAFOAAFKAAA8AkHlAkEnAAEmAkGpAAFOAAIAAAA8AkQnAkLlAAEmAkPpAkODAAFsAAA8AADWAACiAACYAlAZAkVVAAC0AkpjAkoXAkZDAAAIAkndAkcfAAEkAkiJAkfTAABIAkhbAAAwAACsAkmTAklbAAC-AABSAAEoAABkAAESAk_XAksDAAAIAk-dAk3TAkwJAABIAk2lAkzfAAEkAk1bAAC-AABSAAA8Ak5fAAEkAk9JAk8bAAAwAACsAAEoAABkAAESAlcjAlDpAAFiAlbVAlYdAlPTAlIbAAC4AlKJAAAMAlOXAlNfAAAqAABSAACIAlXbAlSJAAAwAlWnAlVXAACiAAAcAAAkAABYAlalAABCAABuAACYAl6VAl5nAlqlAlhXAADcAllbAlkpAAFOAAIAAlpTAlopAAFOAAIAAABYAl4dAl3DAluXAADYAlybAlxpAAFsAAIAAl2TAl1JAAAMAACIAABYAAA8AAG2AAD4AACYApbHAl-BAAAWAnoVAmBZAAC0Am7jAmYhAmFdAAC8AmHXAAAuAmJlAABCAmRJAmMbAACaAmODAAAKAmQTAAAMAAA2AmXTAmUDAAAKAmWbAAD0AAAoAAAcAmalAABCAm4dAmrXAmepAADWAmgfAAAqAmmJAmjbAAAwAmlTAAAMAABYAmqTAmpbAAC4AABSAAAiAmzbAmuDAAAKAmwJAAAwAmyTAAC4AAAcAm3TAm2JAAAMAACIAABYAm6pAAFiAABuAnJXAm-hAAAuAnApAAHOAnIfAnDdAAAqAnHlAnGnAADcAABAAABuAAFAAnXdAnMhAAC8AnSbAnPJAAAwAnRTAAC4AAAcAnWTAnVJAAAMAACIAABYAnllAncJAnbpAAFOAACyAnkTAnfDAAAKAnjbAnihAAD0AACwAAAoAAAcAnnDAAAKAAA8AokjAoLdAnshAAC8AoEZAn3JAnwDAAAKAnylAABCAn0TAAB6An2nAAEcAAA-An5fAAEkAoDTAn8lAABCAn-DAAAKAoCXAoBbAAC-AABSAACkAAG4AoKfAoHlAABCAoJnAADkAAGQAAECAoNlAABCAohnAoWJAoRZAAEcAoThAAGOAoVpAAFiAABuAoYDAAAKAogTAofXAoefAodbAAA6AAAoAAA4AACkAAG4AojDAAAKAAA-ApCdAo1JAouZAopTAAB6AorfAAEkAotbAAAwAAFUAo0pAoxlAAFOAozDAAAKAAA8AAFeApBnAo-lAo5hAAC8Ao7fAADqAo9ZAAEmAAECApADAAAKAAA8AABAApYlApXnApKJApHZAAEmApJpAAFOAAFeApWXApNZAAEmApVfApUTApRbAAA6ApTDAAAKAAAoAAG4AAECAACkAABAApaDAAAKAAA8Aq7hAqaZApfdAAC8AphVAAC0AqFnApkjAAEcApmlAAEmAp4BApxTApqJAAB6ApsbAABYApwpApvDAAACAAAoAAGwApzDAAACAp3bAp2JAACaAAG-AABoAqEpAp_TAp8JAAB6Ap-bAABYAAG6AqDbAqCJAACaAAG4AABoAAIAAqZpAqOTAqJJAAB6AqLlAAFOAqNbAABYAAIGAqQlAAFOAqUBAqTDAAACAAA-AqYbAqXjAAFiAABAAAIIAABqAq6nAqddAAC8Aq5XAqgVAAAuAq4fAqtJAqkbAACaAqmjAAGOAqoTAABMAqsBAqrlAAGMAABoAACYAqvjAAGOAq3TAqybAAA6Aq2BAq1DAAACAAAoAACYAAEYAACQAAAAAACUArPZArOXAq_VAAAmArNnArMfArDdAAEkArFlAAEmArHjAAEcArLBArKDAAACAABkAAG2AABeAABiAAAUAsHXAsGnAsFfArqdArVVAAAqArXjAADkArhJAralAADqArgBArdTAAD-ArfbAAAwAABYAACYArpTArklAADqAroBArnbAAA6AAFCAACYAAEYArwVArtpAAHOArvlAADcAABuAsAjAr7JAr0pAAFiAr2bAADGAr6DAr5BAAACAACYAABkAr_DAr-BAAACAACYAABkAsElAsDpAAFOAAFeAAEeAABeAABiAAAAA32XAzDFAt0HAsNBAAAWAsnnAsQhAAAUAsSZAAAAAsUpAABqAsafAsXjAAEuAsZVAAAeAAFeAsmlAsdjAAEuAshTAsgVAAAeAAFeAslJAskVAAAeAAFeAAAiAAByAspVAAAeAtPJAssTAAB2AtKdAs7DAswhAAAUAsyfAAA4As6lAs1pAAB0As3ZAAAAAs5bAABmAABYAABEAtJjAtIlAs_hAAAUAtBfAAGmAtDpAAB0AtFZAAAAAtHbAACWAABYAABEAACGAtOfAtNhAAAUAABwAABUAtdfAtShAAAUAtcdAtVZAAAAAtblAtYpAAB0AtajAAGmAAFeAABEAABwAtzlAtydAtpDAtihAAAUAtmTAtlbAAA2AABSAtoZAAAAAAAiAtxTAtshAAAUAtwjAtvbAAHmAABSAACGAAAOAABUAABEAvUBAufnAt4ZAAEKAt6pAAFwAuMhAt9fAAFGAuHJAuGdAuBbAACaAuDVAAAuAuFjAABAAAFeAABUAuLdAuKlAADoAAByAABUAuYfAuTdAuQjAABAAuSVAACkAAFeAuVVAACkAuXjAABAAAFeAuedAudDAuclAAA-AAByAAH8AABUAuzJAuiTAAG8AukpAAGYAuudAutDAuohAACwAuqZAAEKAusbAADOAABYAAEIAuyhAuxfAAFGAABUAABwAu_fAu2VAACkAu8dAu5DAAA4Au7pAAGYAAEIAu-hAAFGAABwAvTlAvCZAAEKAvODAvNdAvGpAADEAvMTAvJhAACwAvLbAAA2AABSAAAiAABUAvSdAvRpAAGYAAEIAABUAABEAwAVAvxjAvYpAADWAvahAAAuAvcnAACiAvwdAvfZAAAmAvvlAvqTAvjbAABoAvpDAvmJAAAMAvofAAA4AABSAAEIAvuJAvtbAACWAABYAAAkAABEAABwAvzhAAAuAv_nAv2ZAAAmAv6dAv5pAAHOAAIAAv-DAv9pAAHOAAIAAABkAAH-AxmnAwdjAwIJAwFhAAGOAwHZAAEcAACYAwYdAwLhAAGOAwRfAwODAAA4AwQZAAEcAACYAwXTAwWDAwVbAAA2AABSAAH8AAEoAwcfAwbZAAEcAACYAABUAxFdAwslAwhDAAA-AwnTAwkhAADoAwmfAADqAAH8AwpfAADqAwrhAADoAAH8AxEDAw9JAwyTAwxZAABIAACYAw8pAw1bAAGEAw3hAACwAw7ZAw6fAAA4AACsAABYAAIAAw_fAAA4AxDTAxCbAAA2AABSAADIAAA8AxTTAxSZAxJJAABIAxRbAxMhAABYAxQlAxPDAAA-AABkAAG2AAAwAACYAxflAxWDAAA-AxeZAxdJAxchAxbbAACaAACmAABkAAAOAACYAxlhAxkJAxjbAACaAABoAADIAAG2AySJAyHjAxyTAxrpAAFiAxthAABMAxxdAxwZAABIAACYAABwAyAdAx_lAx2hAAGcAx8DAx5bAACWAx7fAAA4AACsAx-pAAFiAAEIAABEAyGhAyDpAAFiAyFbAACaAAHSAABwAyRhAyKTAABMAyQDAyNdAACwAyPbAACaAAEGAACGAAH-Ay0TAyndAygDAyXbAAA2AyflAyapAADEAyejAydfAAA4AABSAAIAAABEAymjAyllAykpAAFiAAEIAABEAACGAyzlAyuDAytbAyshAACoAABwAAAwAyyfAyxbAAA6AAAwAABUAABEAzCZAy7dAy6jAy5pAAFiAAHGAAEEAzBlAzADAy_pAADEAAHGAAAOAABEAAAkA0FVAzGhAAAuAzoHAzJZAAAmAzLpAAHOAzXdAzWDAzPfAAA0AzVlAzSBAAAWAzUjAACeAAFAAAByAAAEAznlAzgJAzbBAAAWAzfjAzeDAACeAAAEAAHQAzmDAzjBAAAWAzljAACeAAHQAAAEAABuA0EnA0DfAzsZAAAmA0CdAzvjAACiAz5TAzylAADqAz0JAAAMAz4BAz3bAAA6AAFCAAFEA0BJAz8lAADqA0ABAz_bAAICAABYAAFEAAEYAAEiAABeAABiA2znA0sjA0JhAAGOA0VHA0MBAAAWA0OZAAEcA0UdA0TfA0SDAAHiAAAEAAECAAHMA0rfA0qdA0jJA0aZAAEcA0cbAADGA0epAAFiA0iBA0hDAAFmAAAEAACYA0lZAAEcA0pTA0obAAA6AAFCAAEYAAEiAABeA1oBA1JdA1IDA0xhAAHeA03ZA00HAAAWA02fAAHaAABeA05HAAAWA1HfA1AbA09TAAA6A0_JAADOAAEYA1GJA1FpA1ETAAHgAABYAAFeAAFCAABeAAAEA1LHAAAWA1nfA1UTA1ThA1QJAABMA1SbAAA6AAAwAAEiA1gJA1fhA1YbAACaA1eZA1dDA1clAAEWAABoAAAEAAEaAAEiA1mZA1lDA1klAAEWAADIAAAEAAEYAABUA2QfA19TA18lA1tdAADqA1zhA1wJAABMA1ybAAA6AAAwA17ZA12JAABIA16HA15DAAFkAAAEAAEiAAHMAAFEA2BdA2AlAADqAAFEA2PJA2GhA2FbAACaAAHKA2OlA2NHA2MZA2LDAAFkAAAEAAHMAAEiAAFEAAG4A2ydA2fTA2eZA2VJAABIA2dlA2YhAADoA2cHA2bDAAFkAAAEAABeAAFEAAECA2xJA2qHA2plA2khAADoA2oZA2nDAAFkAAAEAAECAAFEA2wpA2vhA2ulAABuAAFEAABeAACKAAG4AABUA3XHA22BAAAWA3WjA3HJA28TA27ZAABIAAGQA3CdA3BlA3ADAACeAAAEAABEA3GlA3FDAACeAAAEAABEA3NdA3MlA3LDAACeAAAEAABEA3VlA3UTA3TbA3SfAAA6AABUAAAwAAG4AABEAABAA31ZA30hA3lTA3cJAABIA3ebAABYA3kdA3jlA3ipAABuAABqAABEAAAwA3zlA3ypA3pdAABuA3rjAAFiA3xBA3wJA3vbAACaAAEGAAEEAABAAABqAABEAABiAACUA90FA6pnA4SHA37BAAAWA39jAAEuA4LfA4AhAABeA4CpAABqA4EZAACQA4KVA4JdA4IDAAA4AACEAABgAADWA4NpAABqA4RlA4QDAAA-AACEAABsA4-BA4VZAAFuA4ffA4YhAAFGA4edA4bjAABAA4dDAAA4AAEQAABgA49dA40JA4phA4kjAABAA4mpAAFwA4olAADoAABsA4zDA4sbAADOA4yTA4vpAAFwA4xlAAA-AABsAAA6AAEQA48TA45lA44DAAA-AAEQA47pAAFwAABsAAAcAABUA6MVA5tJA5OjA5DZAAC0A5FhAAGOA5NdA5MDA5JbAADMA5LTAAAMAABYAAEQAABgA5iDA5bdA5SlAAA-A5apA5VbAAGEA5XTAAAMA5ZfAAA4AAA6AABsA5hhA5eTAAAMA5gbAACaAACuAABgA5mhA5lZAAC0AAEQA5sdA5rpA5qZAAC0AAEQAACEAABgA6FdA54lA5xhAADoA5zfAADqA53bA52DAAA-AAH8AABSA6EpA57ZAAC0A6DTA6CDA5_bAAGCA6BfAAA4AABSAAEQAAAcAABsA6LTA6KhA6JbAAD0AAAwAABgAAAcA6QjA6PhAAGOAAESA6opA6nDA6WdA6VlAAA-AAEOA6mhA6fJA6abAACaA6eTA6dZAAB6AACYAACuA6lTA6kbA6jZAABYAACYAAAwAAAcAABgAACCAADWA8NfA7CHA6thAABeA7BdA7AlA6xjAAGmA6_VA60ZAACQA66TA63bAAFoA65JAAAMAACIA6-JA69bAACSAABYAAAcAACiAABEAABgA7SBA7PdA7GDAAA4A7OlA7JjAAIEA7NVA7MZAAC0AAEQAACiAABEA7RhAAFGAABgA76VA7phA7WZAAC0A7oDA7fTA7abAACqA7cdAAA4A7eJAAAMAAAwA7nJA7mlA7jdAAA4A7lbAACaAACuAABEAAAcAAEQA75dA74jA7tZAAC0A73lA7yTA7xDAAA4AAEQA72JA71bAACWAABYAAAcAABEAAH-AABgA8MjA8LDA7-dAAA4A8KhA8FJA8CbAACaA8EpAAFiAAH2A8JTA8IpAAFiAAH2AAAcAABgAACCAACiA9zdA9ylA8_jA8ShAAGcA8qJA8fHA8WbAACWA8eTA8ZBAAAWA8bVAAAMA8dDAACeAACCAAA6A8pDA8ibAACWA8oTA8lVAAAMA8nBAAA8AAESAAA6AAH8A8-TA81HA80bA8vDAACeA8xVAABoA8zBAAAWAACCAABSA89DA88bA85VAABoA87BAAA8AAESAABSAAH8AAAcA9xVA9cJA9LHA9ETAAAMA9KbA9HBAAAWA9JDAABmAACGAAA6A9ThA9OZAAC0A9SBA9RDAAHeAAEQAAD4A9bBA9WTAAAMA9abA9ZDAADOAAH8AAA6AAH-A9wTA9lHA9kbA9hDAACgA9jBAAAWAACGAABSA9tDA9sbA9pBAACmA9rhAAD0AAH-AABSA9vZAAC0AAEQAAAcAACiAABEAABUA_CHA93BAAAWA-djA-cDA-VdA98lAACeA-KJA9_bAABmA-DZA-CnAAEcAABEA-JVA-GTAAAMA-IhAABkAABYAACkA-UTA-PbA-OVAACgAACkA-TfA-SnAAHiAABEAABSAAAcA-XlAACeA-bnA-ahAAGOAABgAABEAAAEA_BVA_ADA-xdA-wlA-jhAABkA-rTA-mZAAC0A-oJAAAMA-qbAACgAACIA-vbA-uJAABmAAAcAACoAAFEA-_lA--hA-5TA-2bAAD0A-4JAAAMAAAwA-9JA-8bAACaAACuAAAcAABgAAFEAAAEAACkA_chA_bZA_apA_HjAAFiA_JVAAC0A_ZBA_OdA_NlAABuAAEOA_UTA_RJAAB6A_TbAABYAAAwA_YJA_XbAACaAACuAAAcAACkAAB0AAAAAAAUBV3NBKIJBDLHBBMFA__XA_kZAAAAA_mhAAAUA_opAAB0A_udA_rTAAB2A_tbAAAwAABYA_-lA_xnAAFqA_9VA_0TAAB2A_2BAACkA_4DAAAKA_8fA_7bAACSAABYAAHIAAFIAABuBAhnBAMfBADZAACQBAFhAABeBAHpAABqBAJdAAEsBALlAAFqAABuBAOlAAFqBAedBARbAAAwBAdTBAUZAAB6BAcVBAXBAACMBAZDAAAKBAbjAAHsAAA8AAAaAAA6BAgpAABqAADmBAzfBAkdAAEsBAyVBAnZAACQBAphAABeBAxlBAwjBAtBAADABAvDAAAKAAHUAABGAADoAAAaBBLVBBCdBA3bAAAwBBBTBBAjBA7BAACMBA9DAAAKBA_lAADIAAHoAABGAAA6BBKlBBJjBBGBAADABBIDAAAKAAHIAABGAADqAAAaBDKBBBPDAAAKBCNlBBqdBBThAAC8BBdTBBWZAAB6BBYVAACMBBapAAFOBBcjAADAAAFeBBfbAAAwBBpZBBijAADABBoXBBlfAAEkBBnVAACYAADyAACoAABYBB4VBBtjAADABBvTAACMBBzhBBynAAGMAABGBB3XBB2pAAFOAAHCAACwBCMXBCBTBB8ZAABIBB-pAAFOBCAhAABMAAHEBCLbBCInBCFhAACaBCHZAAEmAAHEBCKjAADAAABGAAGWAAAaBCzdBCaTBCRZAAB6BCTVAACMBCZXBCWhAABMBCYfAAD-AAHAAAAaBCyjBCdhAAC8BCpVBCgZAACYBCmXBCjpAADWBClbAAAwAABYBCobAAAwAABYBCrbAAAwBCxXBCwZBCvfAAEkAADyAABYAAAaAAD2BDJjBDAVBC7XBC4pAADWBC6hAAESAABuBC_hBC-nAAH-AAA-AACwBDInBDDhAAH-BDHXBDGZAAD4AAHEAAAaAAA-AAD2AAAQBGZZBFGhBDPTAAB6BDRdAAC8BEZFBDwnBDVlAAEmBDdDBDYXAAAIBDafAAE-BDcbAACaAAA6BDlBBDgVAAGQBDijAABABDkbAACaAABoBDvjBDsVBDppAAFeBDrXAACiAAFgBDubAACaAACmAAA8BEGXBDzDAAAIBD9BBD2VAACkBD4bAACaBD8jBD7pAACyAAFMAABGBEFjBEEpBEBVAADWBEDbAACaAACmAAFyAABGBEYjBEVfBEOpBELDAAE-BENVAAFeAAAaBEUBBERDAAE-BETVAAECAAAaAAFgBEXbAACaAAA6AABGBExpBEclAAFOBEmjBEfVAAFeBEhbAACaBElBBEkDAAFQAAGWAAAQBEwBBEpbAACaBEvXBEuDBEtVAAGsAABoAAD2AAG0AAAQBFFBBE2lBE1nAAEmAABqBFEXBFDfBFCnBE_VBE8DAAGsBE-jAACiAAD2BFBbAACaAAGuAABqAACKAAB0AAAQBGAXBFrFBFKTAABIBFMDAAAIBFWBBFPVAACkBFVdBFSfAAEkBFUbAAAwAADyAABkBFqdBFjnBFalAAEmBFijBFdVAACiBFfbAAAwBFhfAAEkAACsAAA8BFpjBFopBFnlAAFOAAHoAAFyAABGAABkBF_nBFuTAABIBF-fBFxlAAEmBFzdAAEkBF9jBF2VAACiBF8DBF7pBF6BAAFQAAAQAABuAABkAAGoAABeAABiBGYFBGXBBGInBGFlAAEmBGHVAAGQAAAaBGWjBGRdBGMfAAEkBGOTAAB6BGQbAAAwAAA6BGVlBGUDAAA8AABkAADoAABGAABaAAAUBJdBBIgFBHPDBG0XBGfhAAASBGppBGijAACyBGkTAAAYBGmlAADEBGonAAFsAABGBGrVAACkBGvdBGufAAA4AAHABGzlBGynAAA-AAFIAABuBG8nBG3lAAA-BG5pAAFsBG7jAABAAACABHOVBHNjBHAlAAA8BHIdBHDfAAA4BHFbAAAwBHHTAAAOAAA6BHMfBHLhAAGKAADoAADqAABGAAAaBHzdBHShAAC8BHkVBHVXAACkBHXbAAAwBHjTBHejBHblAADIBHdnAABAAAFkBHinBHhpAAGSAACAAABGAABYBHynBHxfBHolAADqBHwXBHrTAAD-BHtjAABABHvbAAAwAABYAAAaAAHAAAFIBIFlBIAVBH_hBH8TBH5XAABMBH7fAAFWAAD8BH-bAACaAABWAABkBIEnBIDhAAGMAABkAAFIBIfnBIIjAABABIUVBITfBIOTBINhAAFWAABkBISbBIRhAACaAABkAABWAAD8BIefBIdhBIcXBIZTAABMBIbbAACaAABWAAAaAABkAAD8AAFkBI4hBI3nBIklAAGMBI2XBI1fBIoTAABMBIqdAAC2BIsbAACaBI0jBIvVAACiBIzDBIypAAFQAAGuAABWAAGyAACQAAAAAACUBJcXBJbnBJafBJHdBI-lAADqBJATAAD-BJEjBJDbAAAwAABYBJGbAAAwAABYBJTlBJSDBJLpAAFOBJNVAAEUBJPbAAH0BJRjAAA8AAFeAABkBJZjBJYDBJXpAAFQAABuAABkAAGoAABeAABiAAAABKHFBKGXBKFnBJshBJjDAAASBJldAAC8BJrfBJobAACaBJqTAABMAABWAABQBKEfBJ1lBJwpAAFOBJydAADqBJ0DAAA-AABkBJ_dBJ4TAAD-BJ6DAAA4BJ-jBJ9VAACiAACYAAA8BKDjBKCVAACiAACYAAG2AABQAABKAABcAAAQBRgFBMXHBLCnBKffBKOhAABeBKQZAACQBKSpAABqBKYXBKVdAAEsBKXlAAFqAABuBKejBKbdAAEsBKdlAAFqAABuAACABKxXBKiZAAAABKkhAAAUBKmpAABqBKwVBKplAAFqBKvdBKuTBKtbAAEqAABSAAAiAABuAAHABKzlAAFqBLBbBK2pAABqBLAjBK5ZAACUBK_dBK-TBK9VAAHqAAAaAAAcAADmAACAAABSBLsfBLZXBLGZAAAABLIhAAAUBLKpAAB0BLYTBLNdAAEsBLXlBLWVBLRBAACkBLTbAAA6BLVDAAAKAADOAAFIAABuAAAkBLbdAAEsBLrjBLmBBLfpAACKBLhZAACQBLjhAABeBLllAADAAABuBLoDAAAKBLqhAABeAAHUAABGBL-XBLvZAAAABL9VBL8jBLzBAACkBL1DAAAKBL7dBL6TBL5bAAEqAABSAAAiAAHIAABGAAFIBMWjBMVVBMUTBMNdBMMbBMFBAAC6BMHZAAC-BMJlAABoBMLDAAAKAAHoAABSBMTlBMQBAADABMSDAAAKAAHIAADqAAAcAAAaAABGBP3BBOWnBNXXBMuDBMdlAAA-BMpfBMgdAAA4BMiVAACkBMkjAABABMmhAAASBMoZAAAIAAEeBMrVAACkBMtZAAAIAAHABMwVAACkBNKfBM_dBM0lAADqBM2hAAC2BM4ZAAEkBM6jAABABM-TBM9bAAA6AAFaAAAMBNBjAABABNFlBNEhAAGMAABkBNJbBNITAAA6AAAMAACWBNWZBNNlAAEmBNTdBNSTBNRbAAC-AABSAAAMBNVjAABAAAGqAAHABN3fBNmdBNblAADqBNlVBNeZAAECBNghAAC2BNkTBNjbAAFUAACIAAAcAAAaBNojAABABN2VBNrZAAECBN1TBNyhBNvlAAGMBNxbAAFUAACWBN0bAAFUAACIAAAcAAAaBOVVBOGlBN7hAAGMBOFbBN-DAAA-BOAZAAEmBOETBODdAAIIAABkAAAcAABSBOUbBORdBOQTBOLZAAC-BONpAAGUBOPjAABAAACAAAAcBOTjAABAAAGqAABSAAAaBP2jBPLfBOidBObDAAA4BOdZAAEkBOhVBOglAAIEAAFkAAFIBO2DBOtXBOmpAACyBOoZAAAIBOqhAAASBOslAAA8AABuBO1VBOwpAAFABOyhAAGKBO0lAAA8AABuAAAaBPAVBO5pAAFABO_bBO8TAAFUBO-ZAAECAAAkAAFKBPKTBPJhBPIXBPFbAAA6BPHpAACyAAFKAAAaAABkAAAMBPfXBPOVAACkBPeZBPRDAAAIBPXdBPWTBPVbAAC-AABSAAAMBPdbBPchBPbTAABYAAAMAABkAABSAAFIBP1TBP0bBPrdBPqVBPllAABoBPnZAAC-BPpDAACmAAFkAAAaBPzlBPuDAAA8BPyZBPxhAABYAABkAAD8AADqAABSAAAcAABGBQ_ZBQoXBP7DAAAIBQRdBQKnBP_lAAEmBQBfAAEkBQJbBQETAAC-BQIVBQHjAACiAAA8AAAMAABSBQQjBQPpBQOlAAFOAAHoAAFyAABGBQfnBQUlAAEmBQejBQXVAACiBQdbBQcTBQbhAABYAABkAAAMAADOAAA8BQnjBQmbBQlpBQklAAFOAAHoAAFyAADOAABGBQ-hBQ9pBQsdAAC8BQulAAFOBQ2DBQxfAAE-BQ1bBQ0nAAFsAADqAABSBQ8bBQ7jBQ6VAAFeAAAaAAA8AADOAAFgAABaBRfnBReXBRdfBRMhBRFdAAC2BRHDAAASBRLTBRKbAAA6AADOAAF8BRcVBRVdBRQlAADqBRSjAACiBRUDAAA4AAA8BRbDBRYpAAFsBRajAACiAAIAAABkAACYAABQAABcAABKBV2BBUHHBSwjBSLVBRmDAAAKBR8dBRplAADABRzXBRshAAC8BRuZAACYBRwpAADWBRynAACiAAA-BR1ZAACYBR7TBR4hAAC8BR6bAAC6AACIAAAcBSEXBR_pAADWBSBnAACiBSDlAADAAAA-BSGlAADABSKbBSJpAAIAAADEAAAoBSNDAAAKBSjdBSQlAADABSYZBSXTBSUbAAC-BSWfAAEkAABSAAAMBSiTBSbhAAC8BShXBSgbBSffAAA6AAHAAAFaAAAaAAAMBSllAADABSvnBSubBSphAAH-BStXBSsZAAD4AAHEAAAaAAAoAAA-BTqVBTPdBS0hAAC8BS2ZAACYBTETBS5bAAC6BTDnBTCXBS_lBS-fAADqAABSBTBDAAAKAAD2AACIAABGBTOnBTNXBTMfBTJlAADqBTLDAAAKAAD2AAAiAAAcAAAkBTnlBTSDAAAKBTcXBTbnBTWhAAESBTYZAACYBTapAAFOAAHCAABGBTmbBTlTBTkhBThZAABYBTjfAACsAAA4AACwAAAcAAAoBTpDAAAKAAD2BUGnBT_lBT2dBTvhAAC8BTxZAAEmBT1XBT0fAADqAAHAAAAaBT-XBT5ZAAEmBT7DAAAKBT9hAAGMAAHEAAAaBUDdBUCDAAAKAAD2BUFDAAAKAAD2AABGBVHZBU0hBULdAAC8BURlBUOnAAEmBUQpAAFOAABqBUtbBUkXBUVTAABYBUfjBUeVBUZpAADWBUdfBUcnAACiAABqAACKAAAMBUjDBUiVAAGsAAAMAAD2BUspBUpjBUoTAABYAAAcBUrTAABYAAAcAAB0BUzjBUypBUxDAAFQAAAoAAGwAACWBVGXBVFnBVEfBU5dAAEkBU7lAAEmBVDjBU-VAACiBVCbBVBTAAA6AAAMAAFCAAGoAABeAABiAAAUBV1nBV0fBVzXBVUdBVNhAAC2BVPlAADqBVTTBVSbAAA6AAFCAAEYBVihBVhTBVYbAAA6BValAAGMBVgjBVfpBVeDAAFQAAAoAAGwAACWAAEYBVyDBVrlBVmVAAEUBVqTBVpbAAA6AAFCAAAMBVxbBVwjBVvTAAA6AAEYAAGoAAFCAABkAAAAAACQAACUAAAQBddXBaYFBXjHBWWnBV9ZAAAABV_hAAAUBWBpAABqBWRdBWMVBWFBAACkBWLDBWIfAAA4BWKlAAA-AAByAAACBWQfBWPlAADqAAFcAAHABWVVBWUjAACiAADeAAEgBW4fBWZhAAAUBWbZAAAABW3dBWepAAB0BWoJBWhbAACSBWnVBWkBAACkBWmDAAA4AAACAAFIBW2TBW1VBWsbAAA6BW0jBWzlBWwBAACkBWyDAAA4AAACAABEAABGAAFIAAAkAABwBXidBXNJBW8TAAB2BW-hAAAUBXAZAAAABXMVBXDBAACkBXLDBXKlBXHpAAB0BXJbAABmAABYAABEAAACAAFIBXhlBXeVBXdjBXSBAACkBXUpAAB0BXWhAAAUBXYZAAAABXcTBXbbAABoAABSAAAiAABGBXgZAAAAAAFIAABEAABUBY7BBYanBXnVAACkBX5dBX2lBXrDAAA-BXtfAADqBX1ZBXyTBXxhAADoAAH8BX0hAADoAAH8AAGGBX4jAABAAABCBYZfBX8jAABABYMTBYDhBYAJAABMBYCbAAA6AAAwBYLZBYGJAABIBYKlBYJDAAA-AABkAABCAAEgBYYlBYPDAAA-BYXZBYWJBYVhBYUbAACaAAC4AABkAAAMAAGGAABCAABUBYkdBYjjBYepAACyBYiDBYhlAAA8AABEAAEIAABGBY6jBY5fBYoVAACkBY4ZBYvTBYsJAABIBYubAAA6AAAwBYxpAACyBY3bBY2hBY1JAACaAAAMAABwAAC4AAFIAABUAABGBZ3nBZgdBZBlBZADAAA-AAACBZfDBZEfAAA4BZSJBZRpBZQZBZJTAABIBZLbAAGEBZPVBZOjAACiAABCAADyAABQAAByBZeZBZdpBZYVBZXjAACiAABCBZcTBZbbAAA2AABSAAAMAAByAABQAAACBZ2fBZ1hBZoTBZlJAABMBZnbAAA6AAAwBZ0DBZrlAAA-BZvVBZujAACiAABCBZzJBZybAACaAAC4AAAMAAACAABOAABUBaXZBaAdBZ_DBZ-pBZ9lAADEAABEAAFyAAACBaWjBaVhBaUpBaNJBaGTAABIBaIVAADWBaMDBaLbAACaAAC4AAACBaTbBaQTAABYBaSVAADWAAAMAAAwAAFyAABOAABGAABKBcenBblfBbkBBa1dBaelAADqBa0jBalHBaiVAACiBakDAAFmAAAEBanVAACiBaxTBauJBarZAABIBatDAAFmAAAEBawDAAFmAAAEBazDAAFmAAAEAABCBbLhBa8TBa5JAABMBa7bAAA6AAAwBbGVBa_HAAESBbBjAACiBbFDBbElAAEUAABCAAAEBbKbBbJJAACaAAAMAAC4BbjHBbSVBbPjAACiBbRpAAH2AADeBbiZBbVjAAD4BbdTBbYJAABIBbcDBbblAAFkAABCAAAEBbhlBbgDAAFkAAAEAABCAAEgAAEiAAAQBcddBccBBb_HBbwVBbrjAACiBbvDBbulAAEUAABCAAAEBb-ZBbzjAAD4Bb9lBb6TBb3JAABIBb5DAAFkAAAEBb8DAAFkAAAEAABCAAHABcbZBcahBcDlAADoBcPJBcGTAABIBcOjBcNpBcKVAACiBcMbAACaAADyAAByAABCBcZjBcYpBcTVAACiBcXTBcWbAABYAABSAAAMAAByAABCAABeAACQAAAQAABUBdcBBdbjBdAHBcrVBcqlBclpAADWBcnhAAESBcpDAAA8AAAEAABEBcxdBcwlBcvDAAA8AAAEAABEBc_lBc-ZBc7TBc2JAABIBc6bBc5hAABYAABwAAAwBc9DAAA8AAAEAAFIAABEBdaZBdZhBdYpBdNTBdGJAABIBdIbAABYBdMlBdLdAABuAAAwAABEBdXlBdQVAADWBdSdAABuBdWbBdVDAAA8AAAEAAC4AABEAABqAABiAACUAABGAAAQBihVBhUBBffFBeqnBdpHBdkZAACUBdmjAABABdopAABqAACABeTdBd8lBdtfAADqBd1TBdwbAAIIBdyDAAA-Bd0ZAAGQAAEQBd7JBd4hAADoBd6DAAA-AAH8AAAcBeAfBd_jAABAAABCBeSpBeJJBeETAAGSBeIbBeHjAABAAABCAAA6BeLZAAGQBeRTBeQDBePbAACmAABSAAEQAAAcAABsBepfBeWZAAECBegTBeZjAABABefhBecJAAFWBeebAAFUAAAwAABgBeoJBenhBekjAABABembAACaAACuAABgAAAcAABUBfGfBfFjBe0HBexdBewlAAIEAABEBezhAABeAABgBfElBe3dAAIEBfDhBe-TBe7ZAAECBe9DAAA8AAEQBfAZAAECBfCDAAA8AAEQAABgAABEAABGBfedBfdlBfcjBfVHBfQJBfNTAACMBfPbAACcAAA6BfUTBfTbAABoAABSAAAcBfXDAAA8BfbZBfahAAEeAAH8AAEQAABGAABEAABUBg3HBgOjBf9dBfolBflhAAG2BfnDAAA8AAAEBf8DBfzJBfsZAACYBfubAABmBfwTAACMBfyhAABkAABYBf7TBf2bAACmBf6fBf5nAAFmAABEAABSAAAcAAAEBgFJBgEhBgBTAACMBgDbAACaAACuAABgBgNTBgMhBgLbBgKfAACsAABUAAAwAABgAAAcBgidBghDBgglBgZJBgUTAACMBgWhAABkBgYbAABmAACoBgfTBgcbAACmBgehAABkAACIAAAcAABCAAAEBg2lBg1DBgsJBgrhBgoTAACMBgqbAACaAACuAABgBg0TBgzhBgyfBgxbAACsAAAwAABUAABgAAAcAAAEAABCBhTDBhShBhRpBhQZBhBdBg-lAABuBhAjAAFeAABCBhDjAAFeBhLbBhKfBhHJAACaBhJTAABYAAAcAABUBhPJBhOTAAB6AACuAAAwAAAAAAB0AAAUAAAEBigFBh7HBh2dBhfnBhclBhbDAAA-AAACBhepAABqAABsBh1lBhkfBhjDAAA4AAACBh0jBhtTBhobAABoBhsJBhrDAAB8AAACAABSBhzJBhybBhxDAABmAAACAAA6AAAcAABGAABEBh6fBh5hAABeAABgAABUBiHdBiGpBiFZBiEhBiBlAABuBiDjAAFeAABCAABaAABcAAFgBifhBieZBidpBiMjAAFeBiclBibfBiaDBiVJBiSTAAB6BiUbAACaAACuBiZTBiYbAABYAAAwAAAcAAACAABUAABCAAFgAABcAABOAAAQAAAaCnAPCFpLBvQNBnrXBioVAAAaBj2BBirFAAAQBjRHBjGdBivhAABOBixZAABcBizpAAFgBjFjBi2lAABCBi4fAABUBi6DAAACBjAJBi9TAAAcBi_bAAAwAABYBjETBjDbAACuAACaAAB6AAFeBjIpAAFgBjKZAABcBjMhAABaBjQlBjPjAABCAAFeAABuBjXdBjUfAABUBjWhAABgAABeBjvnBjalAABEBjsfBjdjAABGBjlTBjgJAAAcBjibAAA6BjkDAAACAABmBjrbBjoJAABSBjqDAAACAAB8AABoBjuDAAACAAA4BjzlBjypAABsAABqBj1DAAACAAA-BlsFBkVHBj6DAAAEBj8hAAAUBj-pAAB0BkAZAAAABkQdBkPjBkIbBkFJAAAwBkHTAACuAAB6BkKfAABUBkOJBkNTAAAcAABYAACaAAFeBkUlBkTjAABCAAFeAABuBk_jBksdBkZlAABCBkbDAAAEBklJBkeTAAAcBkghAABgBkifAABUBkkbAAAwAACsBknhAABgBkrTBkqbAACuAACaAACMBkuDAAAEBkwlAABCBk4JBkzTAAAcBk3bBk2hAACIAABkAACmBk-TBk9hBk8bAACoAABmAABkAACMBlRdBlKJBlDTAAAcBlFhAABgBlHbAAAwBlJfAABUAACsBlMhAABgBlQTBlPbAACuAACaAACMBlnlBlUDAAAEBleJBlXTAAAcBldbBlafAABSBlcnAABEAAFmAACmBlmZBllbBlkTBljhAABYAABkAACMAABmAACYBlrhBlqDAAAEAAA8AAG2BminBmHfBlwdAABUBlylAABEBl0jAABGBl8HBl7DBl4ZAAEQBl6hAAH8AAEeAAA8BmCJBl_TAAAcBmBbAABSAABoBmGTBmFbAAA6AACcAACMBmJjAABGBmbHBmMlAABEBmadBmPhAABgBmVTBmUZBmTDAAEQAAA8AAECBmZZBmYDAAEQAAA8AAECAAIEBmfdBmehAABgAABeBmhlAABEAAIEBnkHBm7dBmmfAABUBm6ZBmxTBmqJAAAcBmshAABgBmwjBmvbAACuAACaAABABm5jBm0hAABgBm4JBm3bAAAwAAFUAAFWAABAAAECBnTlBnQfBm_pAABsBnJJBnIZBnDTAAAcBnFDAAEQBnHbAABSAACmAAGQBnPTBnMbAAA6BnOjAABCAABAAAGSBnSjAABCAABABnjfBncTBnXJAAAcBnbhBnaDAAH8AAA-AADoBnibBnhDBngZAAEQAAGQAAA-AAIIAADqBnqZBnpjBnopAACAAABqAABAAACUBqxFBosnBnvBAAAQBnxjAABGBoNHBn0ZAACUBn2hAABiBn4pAABqBoETBn7lAABEBoDVBoCdBn_bAAC4BoBDAAAEAAA8AABuAADWBoMJBoLbBoIlAABEBoKdAAAwAABuAABYAABIBojVBoedBoRlAABEBoTZAAFIBoXTBoWDAAAEAAA8BodJBoabAAAwBochAABwAABYAABIBoglAABEBoiDAAAEAAA8BollAABEBorpBoqhBopDAAAEAAA8AAESAADWBpmfBovdAABUBoxBAAAQBpPHBo0ZAACQBo2hAABeBpOlBpDJBo6jAABCBo8pAAByBpCVBo_TAAAMBpBbAABSAABYAACiBpNTBpGjAABCBpIpAAByBpMVBpLbAADyAACaAACiAABIAADoBpfVBpSZAAHABpejBpVlAABCBpZTBpYDAAAEAAFkBpdJBpcDAAAEAAFkAABIAAD4BpljBpiDAAAEBpklAABCAAEUAACiBpoBAAAQBqYdBqDhBpsHAAEiBp-VBpvZAAEgBp9jBp2TBpzlAABCBp1DAAAEAAFkBp8JBp5DAAAEBp7lAABCAAFkAABIAAD4BqCjBqBpAADeAAH2AACiBqTTBqKVBqHbAAC4BqJJAAAMAACaBqSHBqRjBqODAAAEBqQlAABCAAEUAACiAAESBqXJBqWbAAAwAAA6AABMBqwlBqbjAABCBqrHBqqVBqhTBqgDAAAEAAFmBqlJBqkDAAAEAAFmBqpZBqoDAAAEAAFmAABIAACiBqvVBquDAAAEAAFmAACiAADqBtnHBsQBBrVnBq2ZAABKBrOdBq5jAABGBq7hAABOBq9pAAFyBrFJBrAbAAAwBrETBrDVAAAMAADWAABYBrNTBrMVBrJDAAACBrLbAAC4AACaAADWAABIBrQDAAACBrSpAAFyBrUlAABEAADEBrtdBrYfAABUBrahAABOBroTBrdDAAACBrnlBrkVBrhJAAAMBrjbAAC4AACaBrmjAABCAACiAAA-BrsJBrrbAAAwAAA6AABMBsNlBrwDAAACBsMfBr_JBr0ZAABQBr2pAAByBr8VBr5TAAAMBr7bAABSAAA2Br-jAABCAACiBsBpAAByBsDZAABQBsLTBsKbBsHVAADyBsJjAABCAACiAAGEAABIAAA4BsPDAAACAAA-BsynBspdBsUjAABGBsWfAABUBsoVBsZZAAFIBsjTBsipBsdbAAC4BsfhAABwBshJAAAMAACaAACyBsnJBsmbAAAwAAA6AABIAACkBsrjAABGBsxpBsuDAAEIBswlAABEAAA8AACyBtmVBtVdBs2fAABUBtUjBtFTBs6lAABCBtEDBs9ZAAGGBs_JAAAMBtBhAABkBtDbAAC4AACaAAA-BtPhBtIZAAEgBtOJBtLlAABCBtNDAABkAAA-AABIBtTJBtSbAAAwAAA6AABMAABABtZlBtYjAABCAABABtlDBtkfBtdZAAGGBthTBtghAAH8AADoBtjhAAH8AADoAADqAAA-AACkBu1nBuUfBtrdAABUBuBJBtulAABEBtyVBtxZAAFIAAAABt0jAABGBuABBt_pBt-hBt9ZBt6TAAAiBt8bAABSAABoAAAAAAAUAAB0AACkBuTTBuShBuRZBuGVAAFIBuQBBuJDAAACBuLlAABEBuPpBuObAABYAABmAAB0AACkAAAAAAAUAAB2Bu0hBuzZBuYdAABwBuypBupJBucTAAAkBueVAAFIBuobBuhjAABGBujlAABEBunBBumDAAACAAA4AACkAAA6BuxbBusVAAFIBuwBBuvDAAACAAA4AACkAACSAAB0AAAAAAAUBvPZBvOhBvNpBu-dBu7VAAEgBu9jAADeAACiBvEVBvBfAAHABvDlAAFcAADqBvMBBvHDAAACBvLfBvKlAAByAAA-AAA4AACkAABqAAAUAAAAB7AJBzpFBvUBAAAQBxEHBwFZBvYnAACUBvafAACQBvcXAAAABv8dBvvhBvgDAABkBvolBvjbAAFCBvljAAGoBvnTAAEYAAA6BvuVBvrTAAAMBvtbAAFCAAA6AAEUBvxTAAEYBv7bBv6lBv1jAACWBv3pAAGwBv5DAAAoAAFQAAGMAAA6BwEhBwDlBwATAAEYBwCbAAFCAAA6AADqAAC2BwZhBwIXAAAUBwKnAABiBwMfAABeBwYdBwXlBwQjAAGoBwWVBwTbAAFCBwVTAAAMAAA6AACiAAEmAAEkBxDdBw-lBwjbBwejAACWBwgpAAGwBwiDAAAoAAFQBwtXBwmpAAB0BwqjBwpTAAAcAABYBwsTAAAcAABYBw9TBw0jBwxDAAD2BwzVAAAMAAGsBw2VAAAMBw8pBw5fAACKBw7nAABqAACiAADWAABYBxCnBxBpAABqAAFOAAEmAAC8BycjBxjVBxInAABGBxQlBxNdBxMDAAD2AAAKBxPDAAD2AAAKBxadBxTXAAAaBxZZBxYDBxXhAAHEAAGMAAAKAAEmBxihBxhZBxeXAAAaBxgfAAHAAADqAAEmAAC8Bx_dBxolBxnDAAD2AAAKBx-DBx1XBxsbAAAoBxuTAAAcBxwhAACwBx0ZBxzfAAA4AACsAABYBx3nAABGBx9hBx8ZBx7pAAHCAAFOAACYAAESAAAKBybhByaZByNTByEnAAAkByGXAAAcByIfAAAiByMlByLDAAD2AAAKAADqByZbByQnAABGBySXAACIByWlByVDAAD2AAAKByYfAABSAADqAAC6AACYAAC8BzCVBzBDBysdByrlByinAAA-BykbAAAoByqhBynXAAAaBypZAAHEAAD4AAH-AADABzAlBy5ZBywTAAAMBy4hByzXAAAaBy1bAAFaBy3fAAHAAAA6AAC8By7TAAAMBy_bBy-fAABSAAEkAAC-AADAAAAKBzoDBzTdBzMXBzLlBzIbAAAoBzKpAADEAAIAAADABzSpBzRnBzQlAAA-AADAAACiAADWBznlBzeXBzdZBzYTAAAcBzchBzbbAACIAAC6AAC8AACYBzmhBzlZBzkpBzjnAAA-AACiAADWAACYAAC8AADAAAAKB4zHB1UBB0NZBzunAABKBzwXAABcBzyfAABQB0EhBz1VAACYBz9dBz4DAABkBz8pBz7jAAIAAACiAAFsB0DlB0CjB0BDAAA8AAA4AACiAADqB0MdB0LDB0ITAAF8B0KbAADOAAA6AAASAAC2B0lXB0QhAABaB0SpAAFgB0kdB0jlB0cDB0XbAADOB0ZjAAA8B0bVAAAaAAFeB0ifB0fbAABSB0hnAADqAAFsAAE-AAFOAAC8B1TDB0-dB0xnB0qjAABGB0sbAADOB0upAAFyB0wlAAHoAAFOB09lB00jAAA8B08VB03bAADOB05TAAAMB07hAABkAABYAACiAAEmB1GnB1BjAABGB1DpAAFyB1FlAAHoAAFOB1SlB1RfB1KbAABSB1QTB1NVAAAMB1PjAAA8AACiAAC-AAEkAAEmAAAIB22nB1XjAABGB2DfB1wXB1bTAAAcB1dbAABSB1ndB1glAADqB1mDB1jZAAD8B1lhAABkAABYAAA8B1pVAAAaB1vlB1uZB1tDAAFkAACmAAC-AABoB2CVB1zZAAFIB2BDB18dB13bAABSB15hAABkB17TAAAMAABYB1-TAAAMB2AbAABSAAC-AAAIAACkB2tdB2aDB2RVB2ITAAAMB2KhAABkB2MXAAAaB2QbB2PpAAFKAACyAAA6B2ZpB2UbAAFKB2YTB2XZAAAkAAECAAFUAAFAB2kXB2dVAAAaB2jpB2ihB2hlAABuAAA8AAGKAAFAB2spB2rZB2qhB2plAABuAAA8AAASAAAIAACyB21DB20ZB2xVAAFIB2zlAAFkAAIEAAEkAAA4B32XB3XfB26VAAAaB3KlB29bAABSB3BdB3AjAAGqAABAB3DTAAAcB3JZB3IpB3HjAACAAABAAAGUAAC-B3WhB3NbAABSB3VDB3UZB3RTAAAcB3TdAABkAAIIAAEmAAA-AAGMB3pdB3ojB3bVAAAaB3nZB3eTAAAcB3ihB3hbAACIAAFUB3mlB3lbAACWAAFUAAGMAAECAABAB31lB3sVAAAaB30ZB3zhB3wTAAAcB3ybAACIAAFUAAC2AAECAADqB4gDB4fVB4GfB37ZAAHAB4FlB4AdB3_jAAGqAABAB4CTAAAMB4EbAABSAAC-AAEmB4SdB4RjB4OlB4LbAACWB4NTAAAMAAA6B4QhAABkAAGMAABAB4elB4dhB4cZB4bjB4YTAAAMB4abAAFaAAA6AABAAAEkAAC2AADqAACkB4ylB4nfB4mVB4lZAAHAAAAIAACkB4xdB4wVB4vjB4uhB4tZAAEeAAAIAAASAABAAACkAAA4AAA-B6JnB5gfB5PXB44jAABGB46VAAAaB48TAAAcB5EdB4_lAADqB5DBB5CDAAHIAAAKAADAB5GbAABSB5OBB5NZB5MlB5LDAAHoAAAKAABoAAC-AAC6B5fZB5SVAAFIB5UjAABGB5eBB5dDB5YdAAHIB5aTAAAiB5cbAABSAAEqAAAKAACkAAAAB50XB5zdB5kjAABGB5qBB5pDB5ohAAHUAABeAAAKB5ypB5xZB5whB5vlAABuAADAAABeAACQAACKAAEsB6IZB6HhB6GpB55TAAAkB6FdB58lAABuB5-VAAFIB6EBB6DbB6CDAADOAAAKAAA6AACkAAEsAAB0AAAUAAAAB6tfB6cXB6blB6ObAABSB6apB6RjAACAB6ZZB6UdAADmB6WTAAAcB6YVAAAaAAHqAACUAABqAAFqB6sZB6rhB6qpB6hVAAHAB6plB6kdAABuB6mTAAAiB6obAABSAAEqAAFqAABqAAAUAAAAB6_hB6-ZB69pB64XB6zjAACAB63dB62lAABuAAFqAAEsB68dB67lAABuAAFqAAEsAABqAACQAABeCB-HB-xZB7uBB7FFAAAQB7HXAABcB7JnAABKB7jhB7MfAABQB7clB7TdB7QjAAG2B7SVAACYAACiB7bTB7aDB7XjAAA8B7ZVAACYAACiAAA4AAD-B7ipB7hdB7gDAABkAAA-AADqAAFOB7tDB7sdB7nfAABQB7rbB7qTAABWAABMAACaAAC8AAASB8sFB8VhB7yXAAAAB70nAABiB72fAABeB8KdB7_lB76jAAGoB78DAABkB7-pAABuAAFQB8BDAABkB8JpB8IVB8HbB8GjAAFeAAA8AAH0AAEUAAFOB8UlB8TTB8QjB8PbAABYAAAwB8SbAABYAAAwAAD-AADqB8XnAACUB8rlB8aXAAAAB8cfAACQB8qTB8pdB8obB8hjAAGyB8nVB8kDAABWB8mpAAGuAAFQAACiAACaAAC2AABMAAGMB9-DB9bdB9KlB8xnAAFkB9JjB8-VB81fAAD8B83hAABkB85XAAAaB89TB88bAABWAACaAABMB9AfAAD8B9GTB9DbAABWB9FhAABkAACaB9IhAABkAAFWAABAB9QVB9NnAAFIB9PhAABkAAGMB9ShAABkB9WTB9VbAABWAACaB9aXB9ZfAAD8AAFWAABMB99hB9sVB9fnAAFIB9hfAAHAB9rlB9kXAAAaB9qTB9pjB9obAABYAAAwAABAAAD-AADqB98XB97bB9wTAABYB92jB9znAABGB91pAACAAAGSB96lB95nAAFkAABAAADIAAAwAACkAAC8B-aXB-TnB-CVAAAaB-EjAABGB-SlB-LdB-IfAADqB-KhAADoAAGKB-RfB-QbB-PTAAA6AAAOAAAwAAA4AAA8B-ZlB-YpB-XjAACAAABAAAFsAAA-B-whB-npB-mVB-jdB-glAABuB-inAAFIAAA-B-lfAAHAAAA4AACkB-vjB-uTB-tlB-snAABGAAFsAADEAAAYAACyAAASCAFhB_MXB-1FAAAUB-3BAABaB_HnB-6jAABGB_AdB-9lAADoB-_DAABkAAA8B_GfB_FTB_EbAAA6AAAwAAB6AAEkB_LlB_KVAAAaAAGQAAEmB_iFB_PnAABiB_hTB_SfAABeB_glB_fdB_WjAAGoB_eVB_ZDAABkB_bpAABuB_dBAAAQAAFQAACiAAEkAAEmAABICAETCADDB_6BB_ndAABkB_vnB_qjAABGB_spAAFyB_ulAAHoAAFOB_5lB_yjAAA8B_4VB_3bB_2fAACsAAEkAAAwAACiAAEmCACVB_9dAABkCABfCAAbAADyAAAwAAEkAACkAAAIAABICB9TCB8dCA1FCAepCALBAAAQCAblCAOXAAB0CAQfAACKCASnAABqCAWVCAVbAAGuAACaCAaDCAZjAAD2AACiAAGsCAdnAABqAAEmCA0lCArjCAiBAAAQCAqbCAlXAAG0CAnDAAD2CApVAABoAAGsAACaCAzVCAybCAvBAAAQCAxDAAGWAAFQAACaAAFeAAFOCBfnCBKXCA5jAABGCA9fCA8bAAA6AACaCBFpCBABAAFgCBEDCBDVAAAaAAECAAE-CBJDCBIVAAAaAAFeAAE-CBeDCBVBCBOjAABGCBQpAAFyCBUVCBTbAACmAACaAADWCBdVCBcbCBZjAABGCBbpAAFMAACyAACaAACkAAAICB7lCB0DCBtBCBkjAAA8CBoVCBnbAACmAACaCBspCBrXAAFgAACiAAFeCBzVCByjCBxbAABoAACaAABAAAGQCB6XCB5fCB4bAAA6AACaAAE-AAAIAAEmAAC8AAB6CD-FCCBBAAAQCD9DCDAlCCbdCCGjAAD2CCQVCCJnAAA-CCPhCCMXAAAaCCOZAAHEAAD4AAH-CCWXCCThAACwCCVnAAA-AAH-CCapCCZhAABuAAESAADWCC1TCCejAAD2CC0hCCpVCCobCCjXAAAaCClZAABYCCnfAADyAAEkAAAwCCzZCCuXCCtbAABYAAAwCCypCCxbAABYAAAwAADWAACYAAC8CC_ZCC-VCC5XAAAaCC9hCC8fAAHAAAD-AABMAACMAAB6CDkdCDXVCDEXAAAaCDQTCDHbAAGWCDLnCDKjAABGAADACDPhCDOZAAHEAAEmAACaCDWZCDVpCDUhAAHEAABMAAFOAABICDjjCDiTCDfhCDcXAACwCDepAAHCAAFOCDhnAABGAAGMAACMAADACD8hCDzTCDybCDpZAABYCDxjCDsXAACoCDwfCDvVAADyAACYAAEkAADAAAAwCD7ZCD6VCD5pCD4jAAFeAADAAAFOAACMAAB6AAC8AAAKCFMXCErnCEafCEDVAAAaCENdCEGlAADqCEIjAABGCEMBCELDAAHIAAAKAADACEZbCEQTAAA6CESjAABGCEYBCEXDCEWlAAHoAADIAAAKAACMAAAwCEqdCEdVAAAaCEpZCEohCEhlAADoCEjjAABGCEnBCEmDAAHUAAAKAADAAABeAACQAAEsCFBfCFAlCExdCEwpAADmAABqCE_bCE0TAAA6CE-ZCE3VAAAaCE9BCE8DCE7jAAA8AAHsAAAKAACMAAB6AAAwAAFqCFLZCFKhCFJpCFIdCFHlAABuAAFqAAEsAABqAABeAACQCFoZCFnhCFmpCFhdCFSlAABuCFgnCFVVAAFICFfTCFeBCFdDCFafAAHICFcbAABYAACSAAAKAACkAAB2AAFqCFlTCFkbAABYAAAwAAB2AAB0AAAUAAAACY_NCNSXCHVFCGIHCFvhAAAUCFxZAAAACFzpAAB0CGHjCGGVCF3BAACkCGDdCF-TCF7JAAAcCF9bAACuAACaCGCJCGBbAAAwAABYAAB6CGFlAAEOAABuAAC0AAFiCHUBCGvjCGMVAACkCGODAAAECGedCGRlAAFECGThAABgCGZTCGWJAAAcCGYbAACuAACaCGdbCGcJAAAwAAAMAAD0CGglAAFECGuhCGnTCGkbAACoCGmJAAAcAABmCGtZCGsJCGrbAACIAACgAAAMAAC0AABkCGxDAAAECG5dCG4lCG1nAABECG3hAABgAAGOAACeCHTlCHGJCG9TAAAcCHDbCHAfAABSCHCnAABEAAHiCHFVAACkAACgCHSbCHPZCHKVAACkCHOTCHNhAABYAABkAAAMCHRnAABEAAEcAABmAACeAAAWCKhnCI-fCHZdAABUCHblAABECIPjCHeVAACiCH0JCHhTAAAcCHtHCHmDCHlZAAEQAAC0CHobAABSCHsBCHrhAAH-AAD0AACmCHvbAABSCHzDCHyBAACGAAAWAACgCIGHCH_hCH4BAAH-CH-TCH7bAAA6CH9DAAH8AADOAAAMCIFZCICBAAD4CIEDAAEQAAHeAAC0CIOTCIJbAAA6CINBCIMDAACGAABmAAAWAAAMCI9hCImJCITTAAAcCIdHCIWDAAH8CIYbAABSCIcVCIbBAAESAAA8AABoCIfbAABSCIlDCIkVCIjBAACCAAAWAABoAACeCIyHCIpDAAH8CIxbCIsTAAA6CIwVCIvBAAESAAA8AAAMAACWCI8bCI1TAAA6CI7BCI6VCI5DAACCAACeAAAMAAAWAACWAAGcCKKHCJ7BCJUVCJDjAACiCJFDAACCCJTdCJIhAABgCJOJCJLTAAAcCJNpAAH2AAFiCJSbCJRpAAH2AAFiAACaAAA4CJmhCJXdAABgCJZjAAH-CJlZCJclAABECJiTCJfJAAAcCJhbAABYAACWCJkDAAEQAAA4AAC0CJ6ZCJpDAAEQCJzTCJsJAAAcCJulAABECJydCJxbAACuAACaAAA4CJ5bCJ4dCJ3JAAAwAAAMAAA4AACqAAC0CJ_dCJ-hAABgAAFGCKJDCKClAABECKIjCKFVAACiCKHZAAEQAAC0AAIEAAA4CKghCKNdAABgCKPlAABECKfjCKSVAACiCKeZCKZTCKWJAAAcCKYbAABYAACSCKdbCKcJAACIAAAMAAFoAACQAAGmAABeCM5HCMOBCLBVCK-jCKnpAADWCKpDAACCCK7dCKshAABgCK0JCKvTAAAcCKxbAAAwCKzZAACYAABYCK6bCK3TAACuCK5ZAACYAAB6AACaCK9lAAEOAAA-CLAhAAESAAGOCLhJCLKdCLFTAAAcCLHhAABgCLJbAAAwAAD0CLYlCLNpAABsCLXZCLQTAAAcCLSDAAEQCLWbCLVfAABSAAA4AAGCAAC0CLghCLffCLcbAABSCLeDAAH8AAA-AADqAADoCMBjCLuDCLrhCLmdAABgCLopAACECLqZAAEQAAC0CLtZAAEQAAC0CL2dCLxhAABgCL1TCL0bAACuAACaAAAMCMAlCL5pAABsCL_bCL-TCL9fAAA6AAA4AAAMAAGEAAA-CMNZCMMhCMFdAABgCMHDAAEQCMLbCMKTAABYAAAMAADMAAGOAAC0CM4ZCMvfCMSdAABUCMcJCMVTAAAcCMZlCMYpAABsAAFwCMbDAAEQAAA-CMohCMfDAAEQCMnbCMiTAAA6CMmpCMllAABsAAA-AAFwAADOCMujCMtpCMslAABsAADoAAFwAABACM3hCMydAABgCM2jCM1DAAEQAAA4AABAAAFGAAFuCNRBCNQjCNDfCNCpCM_lAABsCNBDAACEAAA-AABqCNPhCNOpCNNZCNIVAADWCNKdAABgCNMDAACEAAA4AACQAABqAABeAAEuAAAWCSGFCRFVCOYnCN1HCNYZAACUCNahAABiCNqTCNdlAABECNfpAABqCNpdCNojCNjBAABACNlJAAEECNnbAAEGAACaAAFiAABuCN0JCNzbCNudAAAwCNwlAABECNypAABqAABuAABYAABICOXBCN4jAABACOIJCODdCN8lAABECN-TAAG4COAbAAAwCOCfAABUAAA6COFlAABECOHDAAAEAACeCOUTCOPdCOMlAABECOODAAAEAACeCORlAABECOTDAAAEAACeCOWZAAGQAABIAAAWCQgjCPlBCO-fCOddAABUCOxTCOgJAAG4COoHCOjpAACKCOlhAABeCOnlAAFEAABuCOqlAAFECOwhCOtZAAECCOvDAAAEAAFkAADoCOzZAAECCO9JCO2lAAFECO8hCO5HAABeCO7DAAAEAAFkAADoAABICPSTCPPdCPCJAAG4CPMhCPFlAAFECPHHAAEiCPJZAAHMCPLDAAAEAAFkCPObAAHKAACaCPRlAAFEAADqCPUlAAFECPkdCPfhCPYZAAHMCPeJCPbHAAEiCPdDAAAEAAFkAABICPjJCPibAAAwAAA6AABMAADqCQFdCQEHCPpfAABUCP9TCPyJCPtZAAEYCPvDAAAECPxlAADIAAEWCP0hAAEiCP8bCP3ZAAEaCP5DAAAECP7lAABoAAEWAACaCP_hAAEiCQDJCQCbAAAwAAA6AABMAAAWCQHDAAAECQfhCQaZCQZHCQMfAABeCQUbCQPJAAFCCQRpAAFeCQTTAABYAAHgCQYTCQXJAAEYAADOAAA6AAAWCQeHCQdfAABeAAHaAAAWAAHeCREhCQ5HCQkfAABeCQmdAAEiCQuJCQtZCQqTAAEYCQsbAAFCAAA6AAEcCQ4ZCQ3bCQ2pCQzBAACYCQ1DAAAEAAFmAAFiAADGAAEcCRDBCRCZCQ9dAAHMCQ_fAAECCRBDAAAEAAHiAAEcAAAWAAGOCSFhCRkHCRJnAABiCRLfAABeCRjZCROdAAEiCRijCRZTCRSJAAEYCRYlCRVBAAFECRXbAABYAAICAADqCRhlCRgJCRdBAAFECRfbAAFCAAA6AAAMAADqAACiAAAmCSEZCSDpCR4dCRplAABuCRxJCRsDAAAECRwBCRvjAAHQAACeAAAWCR3BCR0jAAHQCR2DAAAEAACeAAAWCR6DAAAECSCfCR9lAAByCSBBCSAjAAFAAACeAAAWAAA0AAHOAAAmAAAuCXWHCV3BCVMVCTnnCS8JCSbTCSOZAAAkCSWdCSRlAABECSTDAAAOCSVpAAHGAADECSYjAAEECSapAAHGAAFiCSpdCSelAABECSkDCShfAABUCSjbAAAwAAA6CSmbAAAwCSohAABwAACoCSxDCSsjAACGCSulAABECSwpAAEIAAFiCS7bCS0lAABECS6pCS3jAAIACS5fAABSAAA4AADEAAA2CTIjCS_hAAH-CTHTCTCDAACGCTGdCTFbAAEGAACaAACwAABMCTeTCTRdCTMhAABwCTQpCTPbAAHSAACaAAFiCTTlAABECTdhCTYDCTXpAAEIAAFiCTcbCTbfAACsAAA4AACWAAGcCTmpCTlhCTidAABwCTkZAACYAABIAABMAAFiCUxjCUKdCT9TCTylCTthAAG2CTvJAADICTxbAABoAACaCT8DCT1ZAACYCT3JAAAOCT5hAABkCT7bAACmAACaAAA-CT_ZAACYCUJJCUCbAAAwCUIhCUFlAAG2CUHDAABkAAA-AABYAABICUklCUNDAAA8CUVJCUUfCURTAADICUTbAABSAAA2AAA4CUhTCUYpAAIACUgbCUfhCUcZAABYCUefAACsAAA4AACwAAGECUjZAACYAABICUwDCUrTCUqfCUphAAH8AADoAADqCUvhCUufAAH8AADqAADoAAA-CVHJCU4dCU1fAABUCU3ZAACYAAEcCVGhCVBfCU8TAAEoCU-DAAH8CVAbAABSAAA2CVFDCVEZAACYAAEcAAA4AAGOCVLhCVKZAACYAAEcAAGOCVcjCVbhCVQnAAH-CVaZCVXdCVUDAABkCVWpAAIAAAHOCVZpAAIAAAHOAAAmAAAuCV2pCV1hCV0nCVhdAABwCVzZCVklAABECVqTCVnJAAAkCVpbAABYAACWCVybCVtDAAEICVxJCVwfAABSAAA4AAAMAABoAAAmAACiAAAuAADWCWtnCWaJCWPfCV8lAABECWOZCWDDCWAdAABUCWCpAAEIAAGYCWFdAABUCWNpCWITAAAiCWMhCWLbAABSAAA2AACwAADEAAEKCWZVCWUdCWThAABwAAFGCWYDCWXpAAEIAAGYAAA4AACkCWsTCWrpCWidCWfhAABwCWhfAABUAAFGCWkDAAEICWqhCWpZCWobAABYAADOAAEKAACwAAGYAAG8CXVZCXUpCXDhCW4fCWzdAABUCW1DAAH8CW3lAAByAAA-CW-dCW9VCW8jAAFeAABAAACkCXCjCXBVAAFeAACkAABACXTfCXKJCXHdAABUCXJlAAByAADoCXMdAABUCXSbCXRVCXQjAAFeAABAAAAuAACaAAFGAAFwAAEKCY-BCYlnCYkVCX_JCXyfCXdlAABECXfdAABUCXpDCXiTAAAOCXohCXljAACGCXnbAABSAAHmAAAUCXxhCXuTCXtZAAAiAAAACXwbAABSAAA2AAAUCX-hCX1dAABwCX9ZCX4lAABECX8pCX7jAAFeAAGmAAB0AAAAAAAUCYjTCYGdCYDfAABUCYFhAABwAAAUCYWDCYJjAACGCYLlAABECYVhCYUfCYTpCYSZCYRbAABYAACWAAAAAAB0AAGmAAAUCYihCYhfCYalAABECYgpCYfZCYebAABYAABmAAAAAAB0AAA4AAAUAAB2AAAeCY9hCY8ZCY7pCY2fCYrlAAByCY1jCYyTCYvJAAAiCYxVAAFeAAAeCY0VAAFeAAAeAAEuCY6jCY5VAAFeAAAeAAEuAABqAAAAAAAUAAAWCfNFCbuHCaPhCZ8ZCZFXAAAACZHnAABiCZJfAABeCZldCZgVCZRjCZOlAAEeCZQpAAFeAAFOCZXJCZUDAABkCZWBAACYAAACCZfpCZebCZbDAABkCZdBAACYAAACAADGAAFiCZkpCZjlAABuAADcAAHOCZ7VCZ6jCZxJCZqTAAEYCZwlCZtBAACYCZvbAAFCAAA6AADqCZ5lCZ0BAACYCZ4TCZ3bAABYAAAwAAD-AADqAADkAAAqCZ-XAAAUCaOVCaBnAABiCaDfAABeCaNdCaMlCaLjCaIBAAG2CaKDAABkAAACAAEcAAEmAAEkAAAmCaxZCaSnAACUCawdCaVXAAAACavVCaYfAACQCakJCajjCacTAAEYCaibCafBAACYCahDAAAoAAACAAA6AAGOCaubCatjCasTCapBAACYCarlAABoAAGMAABMAAGOAACaAAAuAAC8CbtdCbsVCbJnCa2pAABqCbCTCbBlCa-BCa7bAAIICa9jAABAAAFiCbADAAA-AAACAAFOCbIJCbHlCbGbAAIGAABYAAFOAAB6CbrjCbqlCbZBCbOpAAIACbUTCbRbAABoCbTJAAG4AACaCbYJCbXbAAG6AABYAAB6CbhTCbgDCbdbAABoCbfJAAG-AACaAAACCbpJCbobCblpAAGwCbnDAAAoAAACAABYAAB6AAEmAAEcAAC0AAC8CfMBCdjVCcojCcLdCb2lCb1DAAA8AAAKCb4nAABACcGJCb7XAACkCcFZCb-fAAECCcATAAG4CcEbCcDDAAAoAAAKAAA6AAEmCcKZCcJpAAFeAAFOAAEmCcZJCcOnAABACcSlCcRDAAA8AAAKCcYhCcXfCcWZAAECAAEmAADqAAC8CchZCccpAAFeCcglCcfDAAA8AAAKAAFOCcnTCcmfCclbAAFUAAAwAAEkAAB6CdCdCdBlCcunCctDAAA-AAAKCc6JCc5DCcyTAAG4Cc0XAACkCc2fAAA4Cc4bAAAoAAA6AAAKCdAZCc_hCc-pAABuAAFiAAGOAAEcAABCCdihCdLZCdGfAAECCdKlCdJnAAGQAADkAABCCdZJCdYfCdPTAAG4CdXlCdWDCdTXAACkCdVbAABSAAC-AAAKAABCAAEkCdhDCdglCdfTCdenAAA-AAEcAAB6AABCAAAKAAC8CfLZCeSjCeFXCd4dCdrlCdqDAAA8AAAKCd1JCduTAAAcCd0DCdxbAAAoCdzhAACwAAD0AAAKCd3pAACyAAFOCeEhCd_bCd8TAABYCd-JAACIAAAMCeDJCeCTAAAcAAC4AAAwAAC8CeRhCeQpCeJfAAFACePdCeMlAABuCeOnAABAAADcAAAqAAHOAAAuCe2hCe1lCeYdCeXpAABuAAFiCemXCefbCecTAABYCeeJAACIAAAMCelDCekJCejTAAAcAAC4AAAwAAAKCe0pCezfCeuJCerTAAAiCetbAABSAAC4CeybCexTAABYAAAMAAAwAAAqAADWAABCCfKdCfJXCfIlCfBJCe8TAAAcCfADCe_bAAAoAAD0AAAKCfHbCfGDCfFTAAA2AAAMAAAKAACaAABCAAAuAAC8AAC0AAAWCkzHCiiBCg5hCgMZCfxjCfUVAACYCfWnAAD4CfmlCfZdAAG2CfbDAAA8CflXCfibCffTAABYCfhJAACIAAAMCfkpAAIAAAFsAADYCfwXCftbCfqTAABYCfspAAIAAAFOCfvpAAIAAAFOAADcCgLpCf0VAACYCf4dCf3lAABuAABCCgCTCf7bAABYCgBJCf-nAAAkCgAXAAAcAACiAAAwCgKbCgJJCgGXAACICgIfAABSAAAqAAAMAAC4AAFiCg4VCgljCgQXAAESCgkDCgTdAABkCgbTCgafCgXJAAEoCgZbAACsAAAwAAEkCgjJCgelAAA8CgifCghbAABSAAC-AAEkAABIAAAICgnXAAESCg3DCgqdAABkCg2fCgxJCguTAAEoCgwbAABSAAC-Cg1TCg0bAACsAAAwAABIAAEkAAAIAAC0CihdChyVChdjCg-ZAACYChIXChBnAACiChHlChEpAADWChGDAAA8AAFsAAEmChcDChRTChMlAAA8ChQnChPpAAIAAAFOAAEmChbJChabChVlAAA8ChZnChYpAAFKAAFOAAEmAABYAABIAAAIChxnChwpChhXAAH2ChvDChqTChlJAAHGChnZAACYChpbAACmAACaChuJChtbAAFKAACoAABMAAASAAFiAAGOCigXCifZCiMnCiBTCh4JAAAcCh6jAAD4CiAlCh9fAADqCh_DAAFkAAGKAABCCiDjAAD4CiLlCiGfAADqCiKbCiJDAAFkAAGKAACqAABCCiejCidlCiQDAAA8CiYJCiXfCiUTAAAcCiWpAADmAAFsAAGKCicbCibpAAIAAAFsAACaAAGMAAGOAAC0AAAuAAC8CkyDCkJnCjQdCjHXCislCiphAABkCirfAADqAAFGCi6JCivTAAAcCi5pCiybAAFKCi2VCi1jAACiAABCCi4hAABkAAD0AAFOCi-VCi9jAACiAABCCjGZCjFTCjCbAABWCjEfAAD8AADKAAAMAAC0CjPpCjOZCjLhAABkCjNfAAD8AAFGAAEKAAGYCjyXCjxfCjiJCjVTAAAcCjXbAABSCjhVCjajAACiCjghCjflCjeZAAFkAAC-AABCAAC8AAC4CjwbCjlTAAA6CjvVCjojAACiCjuhCjtlCjsZAAFkAAB6AABCAAC8AAAMAAAwAADuCkIVCkHhCkGpCkFZCkAJCj5TAAAkCj_fCj8jAAFeCj-lAAFkAABCAADuCkEbCkDTAABYAAG8AAAwAAEKAAGYAAC8AACkCkxZCkkhCkjpCkOdAABkCkifCkZbCkSTAABYCkUJAABSCkYVCkXjAAFeAABAAAAMCkdVCkcjAAFeAABACkhTCkgJAAAiAAAwAAC4AADuAAFwCkwdCkvjCkqXCkpfAAD8AAFGCkuVCktpAAFeAAFwAAAuAABAAAC8AAFuAAACCm_BCmiXCmNnClqfClLdCk6lAADqClKjCk9VAACiClJZClGTClBJAAAcClDbAAA6ClFDAAFmAAAKClIDAAFmAAAKAAC0AABCClbJClOTAAAcClQbAABSClaVClTjAACiClZhClYDClXlAAEUAABCAAAKAAC8AAC4ClpbClohClfTAAA6ClnVClijAACiClmDClllAAEUAABCAAAKAAAMAAC8AAAwCmMdCmLDClylClvVAAEUClxhAADoAABeCmKpCl3VCl2jAACiAABCCmBTCmAZCl7JAAAcCl_bCl-hAABYAABeAACSAACQCmJbCmIJCmHZCmGhAACIAABeAACQAAAMAAFoAACKAAAKAAEsCmhjCmgZCmfhCmepCmdlCmUdAABuCmabCmXTAABYCmZDAAA8AAAKCmcDAAA8AAAKAAFqAABqAABiAACUAAEuCm-DCm9VCm8hCm7ZCm6pCmpjAAFeCmtdCmslAABuAABCCm5fCm0TCmxJAAAiCmzbAABYAAAwCm4bCm3JAABSAAB2AAEqAAEsAAB0AAAAAAAUAAAeAAAKAAAWC8wXCubFCnyHCnrfCnGpAAB0CnqnCnJZAAAACnLhAAAUCnbdCnWLCnTNCnQVAAAqCnSjAADkAAFeCnVlAADqAAFOCnaVCnZjAACiAAFiAAC0CnpNCnkLCnjlCngVAADcCnijAABCAAFeAABuCnoVCnnjAACiAAFiAAC0AAC8AADCCnvnCnuhAAAUAADQCnxpAAB0AADCCsgnCqtfCpQBCn3jAABACn5VAACkCoFdCn8lAADqCoCLCn_NAADuCoBDAAA4AAAKCoEDAAA4AACeCorLCoYJCoPNCoKTAAG8CoMbAADKCoOlAAF4AABoCoRTAAG8CoTbAADKCoXDCoWlAAA-AABoAAAKCoiNCobDAAACCohbCoeTAAA6CoglAAF4AAB8AABmCoqbColTAAA6CopDCoolAAA-AADIAAAKAAAwCo9lCouDAAA-Co8NCo1bCoyJAAH0Co0TAAA6AAAMCo7TCo6JCo5ZAAE4AAC0AABmAACgAAAKCpPNCpOhCpHTCpCbAAA6CpGDCpFJAAAYAACWAACeCpNJCpMDCpLbAAE0AABoAACeAAAMAAGcAABCCqsLCqVNCpmjCpVdAADkCpXDAADUCpZVAACiCpfbCpcJAADGCpeTAAA6AACMCplTCpkJCpjZAAE6AACYAABmAACmCp8lCppdAADqCprVAADcCp1JCpubAAH0CpwDAAA-Cp0TCpzZAAE4AACYAACmCp3DAAA-Cp7TCp6bAAA6AABmAACMCqAdCp_DAAA4AAA8CqUDCqDVAADYCqLTCqKhCqHbAAA6CqJJAAAYAACcAAG2CqTZCqSJCqRhCqQbAAE0AABoAAG2AACMAACYAAA8CqrDCqYdAAA4CqalAAA-CqqjCqdVAACiCqjbCqgTAAA6CqiJAADGAACMCqpTCqoJCqnpAAGiAAFOAAAwAAC6AADAAAAKAAAWCr7NCraLCrPDCqyBAAACCq0jAADUCq2lAAA-CrOhCrFJCq6TAAAYCrEpCq9VAADYCrDZCrAbAAE0CrCdAACwAABoAAB4AADwCrNZCrMbCrJTAABYCrLVAADYAACMAABSAAB4AADQCrZdCrYhCrTjAADiCrVBAADsCrXlAADoAAA8AADQAAIOCr6BCrdVAACkCr5ZCr4hCrpTCribAABYCroJCrlDAAAYCrndAAAyAAIOAABSCrxdCrslAADoCrujAABACrwDAACwAACeCrzjAABACr3lCr2DAAA-AAIOAAGqAADQAAB4AAAWCsfdCsQBCsPDCsAlAAA-CsOpCsDjAABACsFVAACkCsNLCsKJCsJhAACwAADQCsMhAACwAADQAABCAAByAAAKCseDCsTlAAA-CsdpCscZCsbjCsYVAACiCsahAACwAADQAADAAAB4AAByAAAKAABUCuQLCtjNCtKfCtBBCsmdAADuCsoDAAACCs2JCsrVAACkCs1lCs0pCsvTAAGgCsxjAABCCszbAADKAAIQAADCAAISCtAbCs5TAAA6Cs_lCs8VAACkCs-jAABCAAEEAAISAABmCtJjCtIpCtFDAADSCtHlAABCAAISAADCAAIMCtipCtRDCtOjAADSCtQBAAACAAIMCthdCtWjCtVlAABCAAISCtgBCtbJCtahAADsAADQCtfZCtehAADsAADQAAB4AAIMAAIOAADCCuPlCuIfCt1BCtqdCtppAADmAADCCt0DCtxJCtubAADKCtwpAADEAADCCtzpAADEAADCAAAKCuHDCt4dAAA4CuGjCt9JCt8pAADEAADCCuBTCuAbAAA6AAAwCuFZCuEpAADEAADCAAAkAAIMAAAKCuOdCuNpCuMDAADEAAAKAADCAABUAABECuaBCuZjCuWfCuVpAACyAADCCuYpAACyAADCAABGAAAWC5ZfC1wnC1vHCzSBCvDjCuiVAACiCuudCullAADqCurLCuoNAADkCuqDAAFmAAAECutZAAD4AAC0CuwZAAD4CuyhAAH-CvCLCvBNCu6JCu3lAABCCu5pAAIAAABuCu8DAAACCvATCu_bAAA6AAAoAAAsAAC8AAC0Cx3LCweNCvfVCvIlAADcCvKdAAAqCvUJCvNTAAAMCvPhAAESCvRZAACYCvTpAAH2AABuCvWhAAESCvYDAAACCvebCvbTAAA6CvdZAACYAAAsAAAoCv1dCvilAADqCvsJCvlZAAEACvnbAAAwCvpTAAD-CvrhAABOAABYCvuZAAEACv0TCvxhAABOCvzbAAA6AACaAAB6CwLJCv-ZCv5TAAF8Cv7lAAHyCv9bAAF6AABoCwEbCwBlAAH0CwDhAAHYAAEeCwKpCwHTAAHWCwJlAAHwAABoAAFeCwXZCwOlAAHyCwUbCwRTAAA6CwTDAAACAAG-CwWDAAACAAAoCwdTCwabAAA6CwcDAAACAAAoAAB6CxIdCwhlAADqCwzVCwqbCwlTAAA6CwnJAAICCwpZAACYAAB6CwsZAACYCwuhAAESCwyJCwxTAAAMAABYAACaCxHDCw2ZAAD8CxAJCw5bAADOCw_pCw8TAAHWCw-hAABkAABYAAFOCxGTCxDbAAA6CxFhAABkAACaAAB6AAAECxoJCxRVCxMbAAICCxOTAAAMCxQZAACYAAC-CxbTCxUZAAF8CxahCxXbAAA6CxZpAAHWAAFeAAC8CxjZCxebAAF6CxilCxhDAAFkAAAEAABoCxnhCxmbAAHYAAC-AAC8Cx2bCxrTAAA6CxvVCxuZAACYAAB6Cx1ZCx0lCxzDAAFkAAAEAADIAAB6AAAwCydlCx6dAADqCyEVCx9hAAESCyDNCyADAAEUCyCpAAH2AAFiAAC8CycZCyTbCyMNCyJJAAH0CyLTAAA6AAAMCyShCyPTAAA6CyRDAAFkAAAEAAC8CyVDAAFkCybNCyaJCyZTAAE4AAGWAAAoAAAEAAC0CyzVCyghAAESCyydCyxNCywDCylZAACYCyrTCyoJAAAOCyqbAAA6AACaCyvJCyubAAAwAABYAAB6AAD2AABCAAGcCzRNCzATCy_ZCy-DCy5JAAD6Cy7bAAA6Cy9dAAD8AACWAAD2AAC0CzQJCzHdCzGZCzFDAAD8AAD2AAC0CzPhCzODCzNZCzMbAAGeAABoAAC0AAD2AAGcAAAMAABCC1uLC0hNCzuVCzXdAAAqCzZlAADcCzbjAACiCztDCzmJCzfTAAAMCzhZAAGGCzjhAAH6CzlbAAICAABYCzsbCzpTAAA6CzrZAAGGAAB6AAG6AAA8Cz4dCzxlAADqCzzjAADkCz3ZCz2DAAD8AAA8AAFSC0UJC0TZC0ETCz9bAAA6Cz_DAAD6C0BlAAE4C0DjAAE6AAA8C0MbC0HlAAH0C0JjAADGC0LDAAGeAAA8C0SDC0PlAAFkC0RjAAHuAABoAACmAAFSC0gTC0XbAAA6C0fZC0eDC0blAAFkC0djAAHuAAG6AAAoAAFSAAG4C05dC0klAADqC04jC0nVAACiC0vJC0qbAADGC0uZC0tDAAD8AAAEAAFSC03TC0ybAAA6C02DC01ZAAD8AAFSAAAEAAG4AAFEC1VbC1CjC09JAADGC0_TAAA6C1BVAACiAAG4C1UhC1FTAAA6C1TDC1OVC1JJAAICC1NlC1MZAAFkAAB6AAFEC1SZC1RlAAFkAAFEAAFSAAAEAAC8C1tJC1iVC1ZjAACiC1hlC1gDC1dTAAAMC1fZAAFkAAC-AAAEAAFEC1sZC1rDC1mlAAFkC1qjC1pTAAE6AAHKAAFEAAAEAAFSAAAwAAAQAAAgC5YHC4vLC3YNC1_VC1-pC13BAAH2C15dAAAqC17lAADaC19DAAH4AAA-AADCC2tBC2UJC2LdC2KpC2FlAADmC2HTAAD-C2JDAAACAAA-AADCC2TpC2OlAAHwC2QTAAHWC2SDAAACAAA-AADCC2idC2hpC2YjAADgC2gTC2bhAABOC2dlAADmC2fDAAACAAA-AAEEAADCC2mlC2lpAAHwAADCC2sbC2pTAAA6C2rDAAACAAA-AAIGC3XZC3ETC23JC2yDAAD6C22lC21pAAGgAADCAAA-C25bAAA6C2_dC2-jC29pAADgAADCAABAC3DlC3CjAABCAABAAAIGC3WJC3NdC3IDAAD8C3MlC3LpAADmAADCAAA-C3RlC3QjAABCAABAC3VDC3UbAAGeAAIIAAA-AAG4AAFSC4ulC33BC32pC3ddAADmC3pJC3gVAAH2C3iTAAHWC3ohC3lbAAHYC3njAAIAAAEGAABwC31hC3sVAAESC3wTC3vbAAA6AAAwC30ZC3zjAAIAAAEEAAAkAABwAADCC37dC36pAADmAADCC4PTC4OhC3_bAAA6C4NDC4EVC4DJAAAMAAAwC4MZC4LJC4KjC4JpAAGiAADCAABAAAAwAAFSAAAEAABwC4hJC4WVC4VjC4UpAADWAADCAABAC4gZC4fDC4ebC4dhC4cjAAIKAABAAABwAAHKAAAEAAFSC4tVC4sZC4rDC4qhC4pjC4opAADWAADCAABAAABwAAAEAAAkAAG4AABEC5XBC5WjC41VC40pAADWAADCC5VZC5QDC45dAAD8C5FNC5CTC49JAAD6C4_bAAA6C5BlAAA8AAIGC5EpAAIAAADCC5PhC5MbC5JTAAA6C5LlAAA8AABEC5OlAAA8AABEAABwC5UNC5TpAAIAAADCAAAEAAC0AABGAAAQAAAgC8vHC7wNC69LC54BC53pC5gVAAH2C5wJC5jlAAHwC5ndC5mhAABOAADQC5pTAAHWC5vnC5sjAAIAC5uDAAACAAA4AADqC52hC5zdAABOC51DAAACAAA4AADQAADwC6CVC6BpC58jAADWC5-lAADaC6ADAAH4AAA8AADwC68ZC61JC6UTC6HDAAD6C6PjC6KlAABCC6OdC6NhAAAyAADQAAA4C6TlC6SnAAE4AABAAAA8C6mdC6djC6chC6ZnAADiC6bpAADeAADCAADQC6lpC6khC6hlAABuC6jDAABkAAA8AADQAADwC6ulC6pjAABCC6tnC6sDAAFkAAA4AABAC60nC6zjC6yDAAHuAAA4AAIEAADqC67TC66bC65hAABYAADQAABSAAG4AAB4C7vBC7uZC7JjC7CVAACYC7IhC7FnAAD4C7HpAAIAAADCAADQC7thC7cdC7bpC7OVAACYC7UTC7RJAAAyC7TbAABYAABSC7aJC7XlAABuC7ZDAABkAAD2AAAMAADwC7slC7fVAACYC7nTC7kJC7jDAAD6AAA4C7mbAABYAABSC7rnC7qDAAFkAAA4AABGAAGqAADQAAB4AAAQC8udC8XnC8ABC7_hC72jAAH-C74lAADoC7-pC77VAAESC79DAABkAAAEAAByAADQC8WZC8VhC8ElAADoC8UjC8TpC8IVAACiC8QTC8LbAABYC8PLC8OJAAE6AABSAAAQC8SDAABkAAAEAAByAAFEAADQAAB4C8jBC8ipC8hZC8ghC8dVAACYC8flAABuAABEAADQAAB4AADCC8tLC8slC8rZC8qpC8phAABuAADQAADCAAB4AABEAAAQAABUAAAgDEYLDBzNC_-JC_9ZC-iHC9tnC9MBC85FAACUC87jAAD4C89DAAACC9LhC9AdAABOC9ClAAHyC9KpC9FTAAF8C9JbC9IfAAF6AAA4AAA2AACOAAB-C9OFAACUC9ajC9ZhC9SdAADiC9UbAAEyC9WTAAE6C9YDAAHuAAA2AAB-C9spC9nlC9mhC9fdAABuC9hbAAEwC9jTAAE4C9lDAAFkAAA2AAB-C9rDC9qVAAGGAACkAAA8AACOC-JfC96BC9xdAAEAC95pC90FAACKC92DAAACC94lAAHwAAA-AACOC-IpC99FAACKC-HVC-CdC-BhAAEgAAB-C-ElAAFcC-GDAAGGAAA-AACkAACOC-hpC-ghC-TdC-OVAAEgC-QBAABOC-SjAADeAACiC-XVC-WlAAFcAADqC-bBC-alAAHwAADqC-flC-ejAABCAACiAADqAAB-AACOC_8FC_fnC_ehC-1jC-odAADiC-qbAAEyC-sBAABAC-uTAAE6C-0pC-xDAADUC-zVAAFeAACmAACOC_DBC-4bAAF0C-6TAAF2C_CfC-9VAAECC-_dAADuC_BlAAF4AABoAAA6C_dpC_QlC_HdAABuC_JbAAEwC_LTAAE4C_NDAAA-C_PVAAFcAACmC_cDC_TTAAE8C_VbAAE0C_bfC_YVAAGIC_adAAA4AABoAAA6AAA8AACOAAB-C_7pC_6hC_ndC_kVAAEgC_mjAADeAACiC_xVC_qlAAFcC_wfC_tBAAECC_vDAAGIAAISAADqC_5jC_0lAABCC_4DC_3fAAE2AADqAAISAACiAAB-AACOAAAgAAAGDByTDBxhDBwpDAxdDAUHDATZDAGBAABODAIjAADeDAQFDALfAABeDANnAABiDAPVAAEgAACiDASVAAEgAACkAAAGDAwZDAXjAADeDAZlAABuDAvFDAcVAAEgDAmBDAfDAAACDAlnDAibAABYDAkfAADuAABSAACiDAunDAtDDAqbAABYDAsfAAA4AABSAAA8AACiAAAgAAAGDBbFDBCHDA1nAABiDA3fAABeDBBZDBAlDA7BAAHwDA9VAAFcDA_jAABCAACiAADqAAAGDBaZDBXDDBOjDBHBAAACDBJlAABCDBLfAAE2DBNbAABYAABSDBQBAAACDBWnDBTbAABYDBVlAAA-AACcAAIMDBZbAABYAABmAAAGDBvZDBuHDBlBDBgjAAIADBiDAAACDBkbAABYAAAoDBtVDBolAAFcDBqDAAGGDBsjAAFeAAA8AACkAAAgAAAGAACOAAB-AAAcDEXhDEWpDEVZDCsHDCBFDB6nAABiDB8fAABeDCAdDB_lAABuAABEAABUDCHdDCElAABuDCGDAABkAAAEDCXBDCSJDCLjAAIADCNTAAF8DCRbDCQfAAF6AABUAACuDCWbDCVTAABYAAAcAAAwDCrVDCkJDCbjAAFeDCjDDCilDCfTAAAMDChbAAFaAACuAAFEAAAEDCqbDCpDDCoTAABYAAAcAAAEAAAwAACkDEUFDDVdDCwlAABuDDUnDC_BDC6JDC1bAAF0DC3jAABADC5VAAGQAAEODC8VAAGQDC-jAABAAAEODDTjDDKJDDDbAAEyDDJDDDGTAAE6DDIfAAA4AAA6AAAKDDSTDDRDDDObAABYDDQfAAA4AABSAAAKAAAcAADAAABEDD5bDDknDDhJDDaBAAF0DDcjAAEyDDgDDDflAAA-AADAAAAKDDjTAABYAAAcDD4fDDrVDDoBAAECDDqjAAFeAAIMDD3jDD2DDDvBAAFADDxTAABYDD1JDD0lAAF-AABEAAAcAAAKAACiAABUDETJDESTDEFnDD-BAAF2DEEDDEBjAAE6DEDlAAA-AADAAAAKDERDDEOjDENfDEKVAAAMDEMlAAGAAABEAABUDEQVAAAMAACiAAAKAACuAAAwAAAgAAAGAACOAAB-DFCVDE3FDE2pDE1ZDE0hDElHDEgnAABiDEifAABeDEkjAAFeAABGDEnjAAFeDEvlDEunDErdAABuDEtBAAGQAAAWAABGDEzBDEynAAGQAABGAAAWAAB-AAAGAACODFBHDFABDE_hDE-pDE9ZAACYAAAGAACOAAB-AAAQAAAgAAAa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0168
