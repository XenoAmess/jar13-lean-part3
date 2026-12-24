module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [130], [72], [136], [132], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590026, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081546, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573066, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1817, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨3075, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨3401, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1081513, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573033, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084617, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576137, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081356, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5125, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨6150, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨5280, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨4752, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9539, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨1081728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨103184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594704, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110592, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82208, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49347, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1093632, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9225, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨49312, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨107525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1090565, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨91136, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94213, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5420, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨3370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨49452, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨94403, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨92163, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨92357, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10560, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨82243, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5222, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨82309, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1086752, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54272, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨108736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081670, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1084710, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52230, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨2611, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1087779, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55299, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨10444, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨6307, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨2842, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨1087498, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55594, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3269, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9605, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨82026, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595978, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88234, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85002, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2710, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨82092, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600070, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨92326, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5513, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨4694, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨94310, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10250, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨9504, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨103433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9388, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨85312, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107680, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55625, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨108550, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600256, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92256, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103747, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87366, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87052, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12457, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨94368, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58380, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨98473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58694, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12614, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨10345, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨9322, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨12490, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88389, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨61449, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨61763, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨52556, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨108707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1091776, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52416, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨5315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12581, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨58752, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨8794, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨58570, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49545, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨6538, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨104739, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59593, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨55392, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨85382, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87242, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87424, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59500, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨6245, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨108645, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52618, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1573157, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10531, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59779, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨103712, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88172, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88451, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10630, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1091590, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59686, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨85196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61546, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨103530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgYPAMBRAFGfACNHAAGFAAA6AA4ZAAJbAABEAALhAAAsAAfXAAODAAEMAAWVAARLAAA4AATBAACyAAVNAAB0AAACAAedAAZLAABcAAbNAAB0AAdBAAEKAAACAABkAAtVAAiLAAA4AAkBAACyAAqDAAnNAAAQAApdAACCAADMAAsdAACCAAByAA3dAAwBAAEKAA2DAAzNAAAQAA1LAABcAABwAAAcAABkABgBAA7LAAASABJNAA-DAAAQABIXABBVAAAiABDbAAB4ABFhAAAsABHdAAEKAABkAAA2ABVVABMdAAEKABObAABaABQhAAAsABUDABTXAAAcAADMAAC2ABfDABeXABZbAAC4ABbhAAAsABddAAEKAABkAABwAAB8AB2DABjNAAAQAB1VABsLABnbAAC6ABphAAAsABrdAABcAABmAB0XABvbAAC4ABxhAAAsABzdAAEgAABmAAEcAAAyACMXACBNAB6bAAB4AB8hAAAsACAVAB_dAAD8AABmAAAyACLLACKVACFbAAC6ACHhAAAsACJdAABcAABmAAAyAAACAAA2ADvbACQZAABEAC-FACThAAAsAClDACWXAAE0ACYNAAAgACeBACbVAACgACdLAAAYAABwACkdAChLAABcACjVAAECAABwAABYACzBACoVAACgACqLAAAYACwXACtNAAB4ACvdAABiAACiACydAABiAACoAC9dAC2VAAECAC8XAC5NAAB4AC7LAABcAAACAAAcAABYADAhAAAsADYVADNXADENAAB4ADGLAAC6ADIdAAECADMDADLBAAAcAABYAACiADPLAAC6ADXDADSdAAECADWNADVBAABAAABYAAEuAAA2ADkXADbNAAB4ADjdADeLAABcADiDADhBAAEoAAAyAAB8AADUADuDADtdADoLAABcADsNADrBAABSAAAyAABwAADUAAA2ADxhAAAsAEfdAEGZAD1VAACCAEFBAD-DAD5LAABcAD7NAABSAD9XAACSAABwAEALAABcAEENAEDXAAB0AAC4AADkAABaAEeFAETDAEKNAAAgAEMBAABiAEOLAABcAESXAERVAACMAABaAADiAEVBAABiAEdXAEcVAEZNAAD8AEbLAABcAAACAABaAAC4AAA-AFFVAEwZAEjLAAA4AErDAEqBAEnNAAD-AEpXAAAcAADMAABYAEvXAEuNAAB0AACiAAC4AFEFAE7DAE6BAE1LAAAYAE3NAAAgAE5XAAAcAADMAABYAFDXAFCBAE_LAAAYAFBNAACeAACiAABYAAC4AAA-AABkAH2ZAFzFAFKHAAA6AFMbAABEAFgBAFXDAFQNAAAgAFSXAAA2AFULAAAYAFWVAAAyAABwAFZLAAAYAFbVAAAyAFfNAFeXAAB0AAC4AADkAFqDAFpVAFkNAAAgAFmXAAA2AFoLAAA4AADiAABaAFyVAFtLAAA4AFxNAFwXAAB0AAC4AAACAABaAF1bAABEAHBHAGUDAGBBAF6XAAEMAF8NAAAQAF-LAAASAGAVAACyAABwAGDXAAEMAGFNAAAQAGNVAGILAAA4AGMhAGLdAAEYAABiAAEeAGThAGSLAGRdAABQAABiAABwAABeAGoBAGXVAACyAGhXAGaLAAASAGcNAAB0AGghAGfdAABYAACIAAEwAGnhAGkLAAASAGmdAABYAACMAADIAG4XAGvVAGsLAAA4AGuNAAB0AAACAGxNAAB0AG3LAG2hAG1dAABQAABiAABeAAACAHAVAG_hAG8LAAA4AG-dAAEYAABiAADIAAAcAHdVAHQXAHFNAAB0AHHLAAA4AHPhAHKdAAEYAHODAHNBAAAcAABiAACIAAAAAHchAHTLAAA4AHbDAHWdAAEYAHaNAHZBAAD-AABiAAEaAAC4AAAAAH1BAHqDAHpdAHohAHjLAABQAHlNAAB6AHnXAAEyAABwAAAAAADaAH0XAHtNAAB0AHzLAHyhAHxdAABQAADaAAAAAADkAAC4AABaAJyFAH5HAAA6AI7bAISXAH9DAAE0AH_NAAB4AIJBAICLAAAYAIEVAACgAIIdAIHhAAB-AAE-AACCAIRLAIMVAAC6AIQdAIPhAABQAAC8AACCAAACAImVAIVBAACgAIfDAIYLAAC6AIaNAAAgAIedAIdhAABkAAFAAAESAIlhAIiLAAC6AIkdAABkAACSAADOAIyDAIpNAAAgAIxLAIsBAAAYAIwdAIvhAABQAAC8AACCAABwAI6BAI5hAI2LAAAYAI4dAAB-AACCAADOAAAcAJxhAJYBAJLDAJALAAAYAJCNAAAgAJIXAJFVAAAcAJHdAAB-AACCAJKdAAB-AAESAJNLAAAYAJXXAJUNAJRVAACeAJTdAAB-AACCAJWdAAB-AAE8AAC4AJkDAJjdAJiVAJdXAAEUAJfLAABQAJhNAAAgAADiAABaAADwAJwXAJvVAJqNAJpdAADCAADwAJuLAJtdAABQAADwAAACAABaAAC4AABKALIbAKbHAKIBAJ_DAJ4NAAAQAJ6VAABaAJ8LAAASAJ-XAAC4AABwAKBVAABaAKDLAAASAKHNAKGXAAB4AAA2AAB8AKSDAKLNAAAQAKRVAKOXAAC4AKQLAAC6AAEcAAAyAKaXAKVNAAB4AKZVAKYLAAC6AAACAAAyAAA2ALHhAKydAKfVAABkAKpXAKiNAAB4AKkLAABQAKoDAKnBAAByAAAyAAB8AKxDAKsLAABQAKwNAKvBAAB6AAAyAABwAAA2ALGVAK9XAK2NAAB4AK4LAAC6AK8DAK7BAAAcAABiAACIALFDALALAAC6ALENALDBAABAAABiAAESAAA2AACCAAAAAMAHAL_hALkBALZDALONAAAQALQLAAASALWVALTXAAAcALVdAABYAAESALYdAABYAACCALbdAABYALjXALiVALfNAAAiALhLAAASAACIAACCAAA2ALyDALxVALoNAAAQALsXALrdAACoAABiALwLALvdAABQAABiAAEcAAAyAL-XAL9VAL4NAL3dAADCAABiAL8LAL7dAABQAABiAAACAAAyAAA2AABKAAA-AWfLAQmNAN9DAMgXAMHZAAB0AMZbAMKHAAC4AMMFAAAgAMUfAMPhAACEAMRBAAACAMTVAABwAAAyAMWBAAACAMYVAABwAAAyAMbVAABwAMdBAAACAMfFAAAgAAAyANSHAM3fAMkhAAAEAMmBAAACAMoFAAAgAMwZAMrbAADmAMtVAAA4AMvdAABcAABkAM0bAMzVAADkAAAyAM2dAABcAABmANFZAM6bAADmAM8FAAAgAM-BAAACANAVAAA4ANEhANDdAACiAABiAABeANHBAAACANJFAAAgANNbANMVAADkAAAyANRhANQdAACiAABiAABKANUFAAAgANWBAAACANqfANhZANaVAAA4ANgbANdhAABKANfdAABcAABYAABaANpVANobANlhAADEANndAABcAABYAAA-AAAyAN0ZANtVAAA4ANzbANyhANxdAADYAABiAAAAAABaAN8bAN7VAN6hAN5dAABkAABiAAAAAAAyAAA-APNXAOAZAAB0AOmbAODVAABwAOTfAOGhAACEAOMHAOJBAADiAOLFAACUAAAyAOOdAABcAOSBAORFAAAYAADUAABYAOdFAOWHAACUAOahAOZdAADMAACCAOcBAAAYAAC8AOlBAOgHAADiAOkhAOjdAADMAACCAAAAAAAyAOoVAABwAO8fAOzBAOsFAAAYAOyHAOvhAADcAOxdAABcAABkAAA-AO7HAO6FAO3hAAAAAO5dAABcAABkAAAyAABaAPMhAPFFAPABAAAYAPEHAPDdAACsAACCAABaAPLHAPKBAPJdAABYAACCAAAyAAA-AABKAP1ZAPibAPRVAAA4APhBAPUHAADWAPWFAAAYAPcfAPZhAABKAPbdAABcAACoAPghAPfdAADYAACMAAAAAAAcAPkVAAA4AP0BAPzHAPoFAAAYAPufAPrhAADcAPtdAABcAABkAPyhAPxdAABYAACMAADIAAC4AAAcAQlFAQOHAQDfAP6BAAAYAP8hAAAAAQCVAP_bAADAAQBdAABcAAByAAAcAQFBAAAYAQNVAQIbAADAAQMhAQLdAACsAACSAABKAAAcAQafAQRBAAAYAQZVAQYbAQVhAADEAQXdAABcAABYAAC4AAAcAQkhAQdBAAAYAQjbAQiVAQhdAABkAACSAAAcAAC4AADOAAA2ASgZAR3bARIHAQrFAAA-AQ7fAQuhAABKAQwBAADWAQyVAAA4AQ4DAQ1XAAC4AQ3dAABcAADCAQ6dAABcAAB6AQ9BAADWARBhARAdAADYAABiARHDAREVAAA4ARGXAAC4AADoAAAuARghARLfAABKARVFARUDARPXAAA2ARRVAAA4ARTBAAAYAAAiAAAQARXVAAA4ARfDARadAADYAReBARdXAACWAAD0AABiAAAQARiVAAA4AR2DARtXARmFAAA2ARsfARpBAACWARrdAABcAABYAAAAAR1BARwFAAAYAR0fARzdAABcAADCAAAAAAAiAAAQAR5VAAA4ASNBASMXAR9DAACWASLHASAFAAAYASGfASDdAABcASFhAADcAABkASKdASJhAABYAAAuAADeAAAQAAB4ASfDASeXASdHASSFAAA2ASYfASVhAADOASXdAABcAABkASchASbdAACmAABiAABeAABaAAB4AABAAUMFATTfAS8HASlBAAAYASnhAAAAASzbASqVAADAASwDAStXAAC4ASvdAABcAADCASydAABcAAB6AS1dAABcAS7VAS6XAS5DAAA0AAB6AAB4AABkAS-BAAAYATSDATJXATCVAAA0ATIbATFhAADIATHdAABcAABYAABaATRVATQbATNhAADEATPdAABcAABYAAB4AAAiAAAQAT3bATiHATXVAADAATbhATadAACsAACCAThXATeBAAAYATgDAAC4AADQAAC-ATuXATtDATmVAAA0AToBAAAYATshATrdAACwAACCAAC8AAAQAT2hATxBAAAYAT1VAT0dAABkAADGAAAiAAC-AULhAT6BAAAYAUEHAT9dAACsAUDDAUCXAUBVAAA0AACCAAB4AADyAUKDAUJVAUIXAAA0AAB4AABaAAAQAABKAVUfAU_HAUkBAURhAADcAUbbAUUVAABaAUWdAABcAUaDAUZXAAC4AADCAADSAUjDAUiXAUfVAAAcAUhdAABcAABkAAB4AADgAU2DAU1VAUubAUphAADEAUrXAAC4AUtdAABcAADqAU0XAUxhAADuAUzdAABcAABmAAB4AAAyAU-bAU9VAU6hAADEAU8dAABcAAB6AAAyAADgAVTbAVSXAVRDAVKBAVFhAAD2AVHVAAAcAVJdAABcAADUAVQVAVNhAADEAVPdAABcAABYAAAyAAAQAADsAAA-AWODAV7HAVqbAVhBAVaXAAC4AVghAVdVAABaAVfdAABYAACCAAC-AVpVAVkXAAC4AVohAVndAABkAABiAAC-AAAyAV6hAVzBAVyXAVvVAAAcAVxdAABYAACCAAB4AV5VAV4XAV3dAACoAABiAAB4AAAyAABKAWNbAWMXAWFBAWEhAWBVAAAcAWDdAAByAACCAAAAAWLVAWKhAWJdAABkAABiAAAAAAAyAADsAAA-AWebAWdHAWchAWXBAWUVAABaAWWdAABYAACCAWbVAWadAABkAABiAAAyAAAuAAAQAADgAcXNAagHAYxbAXKDAWlXAAC4AWnZAADmAWzfAWqhAAAEAWsFAAAgAWydAWvBAABSAWxVAAEGAAAyAABQAXBVAW8hAW3BAABaAW5FAAAgAW7dAABkAABiAW-BAABaAXAFAAAgAAEIAXJhAXEFAAAgAXIBAXHdAABYAACCAAAyAAEqAXyXAXdfAXOhAACEAXQFAACUAXSZAAB0AXYBAXVVAABaAXXdAAEQAABQAXcVAXbdAAD8AABQAAAyAXfZAAB0AXpVAXiBAABaAXkFAACUAXohAXndAABkAABiAAEIAXxhAXsFAACUAXwBAXvdAABYAACCAAAyAAEqAYQZAX1FAAA-AYBfAX4hAABKAX8BAX7dAADwAABQAYAVAX_dAACCAABQAAAcAYJVAYEBAABaAYIhAYHdAABkAABiAAEIAYPBAYOhAYNdAABYAACMAAEsAAAcAYgVAYTBAABaAYbfAYaFAYXhAAAAAYZdAADaAABQAAA2AYfhAYedAABkAACSAAEOAYqfAYpFAYoBAYlhAAAAAYndAABiAABQAAAcAAA2AYwBAYvhAYudAABYAACCAAEqAAAcAZpfAZGDAY1hAAAEAZFVAY4FAAAgAY-ZAY7XAAB0AY9dAACCAABQAZEBAZBXAAAcAZDdAABSAABQAAEAAAC6AZoVAZXXAZOBAZLhAAEmAZNdAAD8AABQAZQZAAB0AZWFAZThAAAAAZVdAAD8AABQAAEAAZfFAZeBAZbhAAAAAZddAABiAABQAAEkAZnZAZmBAZjhAAC8AZldAACCAABQAAEkAAA2AAC6AaHZAZ0FAZtDAAAgAZzVAZwXAAB0AZyBAAAyAAEkAAC6AZ2XAAB0AaADAZ_VAZ6BAAD-AZ-hAZ9dAAEWAABiAAEIAAC6AaGBAaFhAaEdAABYAAE4AADIAAEkAafhAaeVAaRDAaMFAAAgAaQBAaPdAABYAABWAAEAAaZXAaYdAaVBAABYAaXFAAE6AAEAAABWAadBAacdAABYAABWAAEkAAC6AABKAbKFAbJBAakDAAAgAa2XAanVAACeAa1bAaqZAAB0AawfAathAACEAavdAABiAABQAa0hAazdAAB2AACCAAEqAAC6AbIVAa5ZAAAyAbBfAbAbAa9hAABeAa_dAABiAABQAAC4AbHhAbGbAbFdAABkAACcAAC4AADOAABqAAASAb2fAbjZAbabAbPhAABKAbRXAAB0AbZBAbYdAbVDAABSAbXVAACCAABqAABQAAASAbiVAbdXAAB0AbhBAbgDAAD-AAC4AAASAAC6Ab1bAb0VAbrXAbohAACEAbqdAAD8AABQAbzBAbyDAbvhAAD4AbxdAABSAABQAAA2AAASAABoAAA-AcOZAcNBAb6XAAB0AcEDAb9VAAD-AcDbAcChAcBdAABuAABsAAAAAAC6AcMbAcLVAcKhAcJdAABkAABsAAAAAABqAAC4AAASAcWbAcVVAcUhAcTdAABkAABsAAAAAABoAAA-Ae_DAd0XAdLbAccHAAC4Ac2FAcrhAcgfAADIAciZAAA2AcmVAclBAAAcAAASAcqBAcpdAAByAACCAAASAc1BAcuZAAA2AcwVAAAcAc0fAczdAABiAABQAAEqAAASAdKBAdBfAc-ZAc7dAACSAc9hAABKAABQAdAVAAAcAABoAdJhAdEVAAAcAdIZAdHdAAByAABsAABoAAAAAAASAdfZAdeVAdPFAAA2AdRBAAAcAddHAdYfAdVhAADOAdXdAACCAABQAdchAdbdAACoAABiAAEIAAASAAC6AdzVAdiBAAAcAdyFAdrfAdqHAdnhAAAAAdpdAACMAABQAAASAdxhAdwHAdvdAACoAABWAAASAABKAAEAAAC6Ae-bAedZAecVAeJhAd6fAABKAeCHAd9FAAA-Ad_BAABaAeBdAABkAABiAeGFAeFBAAAyAAASAeIdAABkAABsAeTHAeMFAAA-AeOBAABaAeSfAeRdAACCAABQAAEIAebBAeWFAAAyAeafAeZdAACCAABQAAAAAAASAABwAe9VAeuBAehHAABaAetFAeofAelhAABeAendAABiAABQAeshAerdAABkAAESAAC-AADsAe8FAe7HAe2fAezhAAAAAe1dAADaAABQAe6hAe5dAABkAAESAAC-AAASAAEcAABwAAB4AgBXAgAHAflFAfkBAfVbAfGZAAA-AfOfAfJVAABaAfLhAAAAAfNdAABiAABQAfQVAABaAfUhAfTdAABYAACCAAEqAfbfAfYhAAAAAfadAABiAABQAffZAfeVAAAyAAC6AfjhAfidAABYAABWAABKAAACAf_BAf6ZAf1fAfubAfrhAABKAftdAADwAABQAf0VAfxdAACCAfzhAAC8AABQAAC6Af5hAf4dAABYAACIAAAuAf-bAf9VAABaAAB8AADgAAACAAAQAgXHAgWbAgJZAgIVAgHBAABaAAACAABwAgVFAgQfAgPBAgOVAABaAABwAAACAgUBAgTVAABaAABwAAACAAA2AAB4AAAQA0wRAqTLAkcNAh1DAg0XAgfHAAAQAghbAAB4AgvZAgkFAAA2AgqfAgnBAAACAgpVAABwAABaAgsBAAACAguVAABwAABaAgxVAABwAgzBAAACAABaAg2HAAAQAhSFAg5BAAACAg_ZAg8bAADgAg-VAAB8AABaAhFfAhChAAAuAhEdAACIAABYAhNbAhIVAAC6AhMdAhLhAABQAAC8AACCAhRhAhQdAABQAADwAABKAhUBAAACAhkbAhffAhcZAhZhAABKAhbdAABWAABYAheVAAC6AAAyAhjhAhidAABQAABiAAAAAh0ZAhtfAhsVAhphAAEqAhrdAACCAABYAABaAhzVAhyhAhxdAABQAABiAAAAAABaAAA-AjBXAh4bAAB4AiaZAh7VAABwAiLBAh-FAAEcAiAHAAASAiGfAiDhAAC-AiFdAAESAABkAiKhAiJdAABQAADaAAAAAiZHAiOFAADsAiUfAiRhAAC-AiTdAAESAABkAiYhAiXdAABQAABiAABeAABaAicVAABwAiwhAinHAigBAAASAimFAijfAAAAAildAABQAACCAAAyAivFAiuBAirfAAEIAitdAABQAACCAABaAAA-AjAfAi5HAi2FAi1dAABsAABkAi4BAAASAAAyAi_FAi-BAi9dAABiAABkAABaAAA-AABKAjrbAjYZAjFVAAC6AjXBAjIFAAEAAjQfAjLhAABKAjNHAAASAjPdAABWAACoAjSHAAASAjWhAjVdAABQAACMAAAAAAAcAjaVAAC6AjqFAjpBAjeHAAASAjkfAjhhAAEIAjjdAABiAACoAjohAjndAABQAACCAADOAAAcAAA2AkbHAkCFAjvBAAASAj5fAjyhAAAAAj4VAj1ZAABoAj3dAABsAAByAAAcAj9ZAj8VAABoAAAcAkBdAkAhAABQAABKAACSAkOhAkFBAAASAkNZAkMVAkJfAAEqAkLdAABQAABiAAAcAAA2AkafAkZZAkWVAkTBAAASAkVdAACCAAByAkYBAAASAAAcAAA2AADIAAC4AmUHAlrFAlAfAkpZAkibAAA-AkkVAABoAkmhAAAAAkodAABsAABkAkrBAAASAk_XAk2DAkvbAAC4AkxVAABqAkzhAAAAAk1dAABsAABkAk-VAk5bAAC6Ak7hAAAAAk9dAABsAABuAAD-AAB0AlUZAlDbAAA-AlFVAABoAlPXAlIBAAASAlKDAAA2AlOhAlNdAABQAABSAAD4AlThAlSdAABQAAD8AACEAlebAlXVAAC6AldXAlaBAAASAlcDAAC4AAD-AAB0AlqhAlpXAliBAAASAlkdAABQAloDAlnVAABqAACCAABSAAB0AABKAltBAAASAmTDAmCXAlxVAABqAmBZAl6fAl1hAADOAl3bAAC4Al5dAACcAABkAl8bAAC4AmAhAl_dAABQAABiAABeAAAyAmSVAmFbAAC6AmRZAmMfAmJhAAEqAmLdAACCAAB2AmQhAmPdAABQAABiAACEAAB0AACeAAAgAoEbAnNfAmwZAmZhAABKAmbVAAC6AmpDAmiXAmfBAAEkAmhdAABWAABYAmkdAABWAmoBAmnFAAEAAAE6AABYAmvFAmsBAAEAAmudAABWAABYAAAgAnEFAnDXAm6DAm1BAAEkAm3hAADIAm5dAAE4AABYAm8VAAC6AnCBAm_hAAEIAnBdAABiAAEWAAD-AAB0AnMDAnHVAAC6AnLXAnKBAAEkAAAyAAB0AAAgAnxDAnQVAAC6AniXAnbFAnUZAAA2AnWBAAEkAnahAnZdAABQAACCAAC8AndBAAEkAnhhAngdAABQAABiAAAAAnsBAnrZAnmFAAEAAnqhAnpdAABQAAD8AAAAAAB0AnwhAnvdAABQAAD8AAEmAoDhAn0VAAC6AoCFAn9ZAn4BAAEAAn8XAn7dAABQAABSAAAcAoBXAoAdAABQAACCAAB0AAAgAAAEApsDApFXAooZAoZVAoQfAoLBAAAcAoNhAAEqAoPdAACCAABYAoSFAAA2AoUBAAAcAoYhAoXdAABQAABiAAAAAonBAogfAodhAAEOAofdAACSAABkAoiFAAA2AomhAoldAABQAADaAAAAAABaApEFAo5fAoyVAotBAAAcAovhAAEsAoxdAACMAABYAo4BAo1hAAEIAo3dAABiAABkAABaApDhApABAo9VAAAcAo_dAABQAACCApCdAABQAADwAABKAAA-ApbfApaZApRVApKhAAEqApQFApNBAAAyApPdAACCAABYAACUApZBApYFApVhAAEIApXdAABiAABkAACUAABaAAB0AprhApqFAppZApkBAphVAAAyApjdAABQAAD8ApoVApndAABQAAEQAABaAAB0AACUAACEAqSXAqRZAqGfAp5VApyhAAEqAp4FAp1BAAAyAp3dAACCAABYAAAgAp_hAp-BAp9FAAEIAAAgAABaAqFBAqEFAqDdAABiAABkAAAgAABaAqQhAqPFAqKdAABQAqOBAqNVAAAyAAEGAABSAAAgAAAEAADmAAC4AwNNAuUZAspFArifAqpDAqabAADgAqcHAAAQAqehAAAuAqkBAqhVAAAyAqjdAABiAABkAqoVAqndAACCAABYAABaAq9HAqsbAAA-AquXAADsAq2BAqxVAAAyAqzhAAAAAq1dAABiAABkAq4hAAAAAq8VAq7dAACCAAByAAAcArPbArAhAABKArIBArDVAAAyArFXAAB4ArHdAABiAACoArKXAAB4ArOVArNdAACCAABYAAAcArZBArSVAAAyArYXArVhAAC-ArXdAABiAABkAAC4ArhXArchAAC-ArgVArfdAACCAABYAABaAAC4Ar4HArlbAAA-ArnXAADsArpDAAAQArxBArsVAAAyArwhArvdAABYAABcAADEAr3hAr2VAr1dAADUAABcAAAcAAD2AsUBAsDDAr8bAADgAr-VAAAyAsChAsBdAAB6AABcAADEAsFVAAAyAsNbAsIXAAB4AsMhAsLdAABmAABcAADuAsThAsSXAsRdAADqAABcAAC4AADEAsohAsfbAsYDAADgAsaXAAB4AseVAsddAABkAABcAAAcAsnVAsmdAsjDAADSAslXAADCAAC4AABcAABaAADcAtjfAtAbAsthAABKAs_BAs2HAsxDAAAQAszVAABaAs1XAAB4AAA0As-dAs5DAADyAs7XAAB4As9VAACCAAA0AACsAAAYAtWHAtLXAtEhAAC-AtKBAtHVAAAiAtJdAADGAABkAAAYAtNDAAAQAtVVAtUBAtRhAAC8AtTdAACCAACwAAAYAAA0AtiVAtfhAtaXAAC-AteBAtdDAADQAAC4AAAYAthdAACCAACsAADAAt7HAt6BAtnDAAAQAtxXAtqVAAAiAtsbAAB4AtwhAtvdAABYAABcAADEAt5VAt0bAABaAt4hAt3dAABYAABcAADIAAA0AAAYAuTBAuShAuHbAuGdAuBVAABkAuDXAAB4AuFDAAB6AAA0AABcAuRVAuMDAuLdAAB6AABcAuQXAuPdAADCAABcAAC4AADAAAAAAAAYAu-bAu9VAuqBAuZDAABAAubXAAB4AudHAABaAupFAukfAuhhAABeAujdAABiAACmAuohAundAABkAABcAADOAAA2AusXAAB4Au8DAuvHAAAQAu7FAu2fAuzdAADeAu1hAAAuAABYAu6dAu5hAABkAADcAABcAAAYAACWAAA4AvuHAvXhAvWVAvDDAAAQAvNXAvGBAAAiAvMFAvJfAAAAAvLdAADCAABcAAAYAvVFAvQfAAAAAvUBAvTdAABYAABcAACWAAA2AAA4AvtfAvkFAvjVAvcDAAAQAvidAvfBAABiAvhXAAD0AACWAADYAAA4AvmDAAAQAvsXAvrVAvqBAAAiAAAYAAA4AAA2AABKAwMFAv9fAv8BAv5hAv0DAAAuAv4VAv3XAADoAAC4AAA4Av7dAABiAADYAADWAwLhAwKBAwJVAwEDAwDdAAB6AABcAwIXAwHdAADCAABcAAC4AAA4AADWAABKAAA-Ay3DAxoXAxBZAwSFAAA2AwqHAwffAwWhAADOAweBAwZbAAC4AwbVAAAcAwddAACSAABkAAAYAwpBAwiVAAAcAwkbAAC4AwohAwndAABYAABcAADEAAAYAw2fAw1BAwuVAAAcAw0bAwxhAABKAwzdAACSAACsAADAAAAYAxABAw_hAw6VAAAcAw-bAw9dAAByAABcAADAAAAAAAAYAxVbAxUVAxFBAAAcAxHHAAC4AxTFAxOfAxLhAADIAxNdAACMAABYAxShAxRdAABkAABcAADcAAAYAAA4AxnVAxYBAAAcAxmHAxlFAxgfAxdhAAAAAxfdAACMAADYAxkhAxjdAACoAABcAABKAAAYAADWAAA4Ay2ZAyRbAyQVAx9fAxuhAABKAx2FAxxHAAA-AxzBAAAyAx1dAACCAABYAx8BAx5HAABaAx7dAACCAACsAAAYAyHBAyAHAABaAyCFAAAyAyGhAyFdAABkAABcAAAAAyPFAyKHAAA-AyOhAyNdAABkAABcAADcAAAYAABwAy1VAymfAydFAyWBAAAyAycHAyZhAAAAAybdAACCAADMAADiAylHAyihAyhBAAC8AAAYAykdAACCAADMAACUAy0hAyvHAyudAyrBAABYAytFAADUAAAYAABcAyzBAyyFAAAyAACUAADiAACEAABwAAB0A0VXAzkHAzjFAziBAzPfAzGZAy_bAAA-AzBVAAAyAzDhAAAAAzFdAABiAABkAzOVAzJbAABaAzLhAAAAAzNdAABiAADYAAA4AzZZAzSVAAAyAzUbAAA-AzYhAzXdAABYAABcAADEAzhVAzcbAABaAzghAzfdAABYAABcAABKAAA4AAACAAAgA0AfAzzZAzyBAzxFAzubAzrhAABKAztdAABiAACiAzwVAAAyAADkAAAgAAACAz_bAz-FAz9BAz8VAz5hAABeAz7dAABiAACiAAA4AAACAAAgAADmA0UhA0TBA0SFA0LZA0IbA0HdAABmAABcA0KVAAAyAADkA0RbA0QVA0PdAABkAABcAAA4AADmAAAgAAACAAAEA0vZA0ebA0dVA0cBA0bFAAAyAAAgAAACAABwA0uHA0tFA0mfA0lBA0kVAAAyAABwAAACA0shA0rBA0qVAAAyAABwAAACAACEAAAgAAC4AAB0A7sfA49ZA3CFA1tbA02HAAA-A04hAABKA1UBA1HDA08XAAA2A0-VAAAyA1ENA1BLAAACA1DdAABiAABQA1GdAABiAADCA1JVAAAyA1TNA1QXA1NLAAEcA1PdAABiAABQA1SdAABiAACoAAAQA1gDA1fdA1YXAAA2A1aVAACCA1eNA1dLAACIAAASAAAiAABYA1sNA1rLA1mVA1ldAACCAABYA1qXA1pdAAESAABYAAAcAAASAAAQA2bHA1whAAAAA2GdA1zVAACCA19XA12DAAA2A18LA15NAAESA17BAABiAABAAAC6A2FNA2ELA2BDAACIA2DBAABiAAAcAAC6AAB4A2aVA2RXA2KDAAA2A2QLA2NNAABwA2PBAAAyAAB6AABQA2ZNA2YLA2VDAAB8A2XBAAAyAAByAABQAAB4AABkA2vBA2mDA2fXAAA2A2lNA2iVAAAyA2kLAAACAAC6AAB4A2uNA2pVAAAyA2tXA2sLAAEcAAC6AAC4AAAQA25DA24VA23LA20NAAB8A22XAAA2AAB4AAASAABaA3BNA3AVA2_LA2-XAABwAAC4AAASAABaAAAQA48HA37bA3GhAABKA3gBA3VDA3KXAAC4A3MVAABaA3SNA3PLAAACA3RdAADwAABQA3UdAADwAADCA3XdAADwA3ZVAABaA3fXA3eLA3dNAADiAAAgAABQAAEUA3uDA3tLA3kXAAC4A3oNA3ndAAE8AAB-A3sVA3rdAACCAAB-AACeAAAYA36LA35NA30XA3zdAAESAAB-A34VA33dAACCAAB-AAAcAAAgAAAYA4lXA4SVA4HDA4ABAAAcA4ChAADOA4GLA4FdAACCAAB-AAAYA4RNA4KLAABwA4QBA4NdAACCA4PhAAC8AABQAAAYAAAgA4kBA4bDA4WhAADOA4aLA4ZdAACSAABkAAC6A4jLA4iNA4fdAAESA4hhAAFAAABkAAAgAAC6AACgA47DA46NA4xBA4qLAAACA4wVA4tdAACCA4vhAAC8AABQAAC6A45LA44VA41dAACCA43hAAE-AAB-AACgAAAYAAB4AAE0AAA6A7BFA7AbA51HA5aVA5DBAABaA5PDA5GXAAC4A5ONA5JLAADkA5LhAAAAA5NdAADaAABQAAB0A5RdAADaA5ThAAAAA5ZLA5YNA5XXAABwAAEyAAB6AABQA5oXA5dhAAAAA5nLA5gDAAC4A5mdA5jNAAEaA5lBAABiAAD-AAEYAAA4A50NA5zLA5shAAAAA5ydA5vDAACIA5xBAABiAAAcAAEYAAA4AAB0A6jDA6QBA6BXA56VAAAcA58hAADIA6ALA5_dAABiAAEYAAA4A6LVA6KNA6FLAAACA6HhAABeA6JdAABiAABQAAB0A6PLA6ONAAACAAB0AAA4A6iVA6ZXA6UhAADIA6YLA6XdAACMAABYAAASA6hLA6gNA6dhAAEwA6fdAACIAABYAAB0AAASAACyA63BA62XA61NA6uVA6phAABeA6rLAABwA6tdAABiAABQA60LA6xhAAEeA6zdAABiAAEYAAA4AAAQAAEMA6_XA6-NA69LA68VAABwAACyAAASAAAQAAEMAABEA7rHA7qbA7XBA7ODA7HVAABaA7NLA7KNAAACA7MXAAC4AAB0AAA4A7QVAABaA7WNA7VXA7ULAADiAAA4AAA2AAAgA7hDA7gLA7fVA7cNAADkA7eXAAC4AAB0AAAyAAAYA7pNA7oXA7nLA7mVAABwAAAyAAAYAAA2AAAgAABEAAA6A-mHA9FbA9EhA8XdA7yVAABkA8IZA71FAAA-A7_DA74XAAC4A76BAABYA7-LA79NAACiAACeAAAYA8BBAABYA8HLA8GNA8FXAADMAAAcAAAgAAAYA8WLA8PDA8MXAAC4A8ONAACiAAB0A8RBAABYA8VNA8UXAADMAAAcAAD-AAA4A8xZA8aFAAA-A8mDA8lBA8eXAAC4A8gVAABaA8kNA8jLAAACAABcAAD8AABiA8wNA8vBA8uLA8rXAADiA8tVAABaAACMAABcAABiAAAgA9DVA80BAABaA88DA87LA84NAADkA86XAAC4AAB0AABcA9CLA9BNA9AXAABwAACSAABSAABcAACCAAAsA-lZA94FA93hA9gVA9VXA9MDAAA2A9OdAADUA9ULA9RNAABwA9TBAAAyAABSAABcA9fNA9YdAADUA9eLA9bDAAB8A9dBAAAyAAEoAABcAAB4A9sXA9rLA9kDAAA2A9qdA9nNAAEuA9pBAABYAABAAAECAAC6A92NA91LA90dA9xDAACiA9zBAABYAAAcAAECAAC6AAB4AAAsA-khA-TDA-GBA99dAABYA-FVA-AXAAAcA-ENA-DLAAACAABcAAB4AAECA-SVA-RLA-MXA-LdAACoAABiA-QNA-PdAACiAABiAAB4AAAYAACgA-jXA-iNA-dBA-YdAABYA-cLA-bVAABwAAECAABcA-hVA-gLAABwAAAYAACgAAAgAAE0AAAsAABEBAuFA_9ZA_WBA_BDA-sXAAA2A-4NA-vLAAACA-xVAAAyA-3bA-2hA-1dAABmAABcAAAsAAC6A_AbA-_hA-8VAAAyA--dAABmAAD8AAAsAAB4A_VNA_EVAAAyA_OLA_HXAAEcA_NbA_MhA_LdAABmAAEgAAAsAAC4A_UbA_ThA_SdAABmAABcAAAsAAC6AAAQA_8LA_vNA_kVA_bDAAB8A_dXAABwA_jbA_ihA_hdAABkAAEKAAAsAAC4A_udA_tbA_shA_pDAAC2A_rXAADMAAAcAAAsAABaAAEKA_7DA_yXAAA2A_6VA_5bA_4hA_3dAABkAAEKAAAsAAB4AAAiAAAQAAASBAtbBAshBAZXBAMVBADdAABkBALBBAGDAAAcBAKNBAJLAABwAABcAAAQAAEKBAYLBAXBBASDBARdAAByAACCBAWNBAVdAADMAACCAAAQAACyAAA4BArDBAkVBAddAABkBAjLBAiNBAhBAAACAAEKAAB0AABcBAqLBApBBAoNAAACAAB0AACyAAA4AAEMAAAsAABEAAA6"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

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

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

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

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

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

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

theorem checked_weights_020 :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_020 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0205
