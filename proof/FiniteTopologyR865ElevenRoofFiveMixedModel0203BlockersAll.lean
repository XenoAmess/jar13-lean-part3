module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1984, 448, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [130], [72], [136], [258], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨590150, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589836, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨3075, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨5125, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨107525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨599045, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨91136, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49312, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨5315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨107715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨49452, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1090755, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49347, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨82208, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1090565, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12672, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨9539, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨103747, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1086787, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54272, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨82092, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94368, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82243, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110592, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573190, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨6150, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4694, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨12614, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨107680, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1579328, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10560, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨6336, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨98473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081356, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2842, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨10250, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1084182, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1091590, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨52230, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨8860, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [72]⟩⟩,
  .edge ⟨58380, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1081728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58752, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨58694, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9388, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨9322, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨1090662, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨107622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5222, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨9504, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨49545, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨61449, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨59593, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨108736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6538, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨88234, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6307, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨104458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨94213, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨85002, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1093632, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61763, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨108550, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9225, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨82026, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨87052, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85312, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87366, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12457, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12490, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨10345, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1090720, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88389, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨108707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52556, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨92163, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92256, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6245, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52618, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12581, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨108645, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52416, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨5513, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨94310, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3401, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3269, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2710, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨600070, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92326, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55299, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨55625, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10444, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104739, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨9605, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨55594, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨590208, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82309, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600256, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨92357, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10630, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨103712, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573157, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10531, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨87424, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590026, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87242, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55392, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨61546, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨61728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1081546, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58570, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨59686, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59500, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨88172, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5420, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨94403, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88451, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59779, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85382, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgyFAMFHAEibAAFZAAAqAB1PAAIRAAAmAAwfAALhAAAAAARVAAOLAACAAAQdAAB4AAAyAAdNAAUDAAAEAAWXAADuAAcBAAZLAAAQAAbdAAA2AAAyAAAYAArXAAgDAABsAAmBAAjLAAAQAAldAAA2AAAyAAqLAApdAAAiAABGAAACAAvLAAudAAAiAACyAABgABMXAAzNAADuAA7VAA2DAABsAA4BAACsAA6LAACAAAACAA9DAABsABFBABALAAAQABEhABDdAABmAABAAAEGABLhABKLABJdAABCAABAAAACAAA8ABiVABPLAACAABbhABSBAACsABYNABVDAAAEABXdAAAgAADoABadAAAgAAEUABhNABeBAACsABgDAAAEAADyAAC6ABuNABlDAAAEABtBABoLAAAQABshABrdAABmAABAAAEGAAAYAB0hABzLABydAABCAABAAABgAAC6ADPfACmVAB5hAAAAACNRACEXAB9DAABsAB_BAACsACBLAACMACDNAABcAAACACGBAACsACILAACMACMNACLDAAAKAACaAABiACPpAABoACRdAAB4ACbXACaLACVNAABgACXBAACsACZDAABsAABGAAAyAClnACeBAACsACkDACjLACiNAACCAABiAAAyAAEqAAD6AC6XACpDAABsAC5LACshAAAAACyRACvBAAAWACxNAABcAAAkAC4dAC1NAAEiAC3BAAA2AAAkAAEOAABWADONAC9hAAAAADFRADELADBBAAAWADDDAAAKAAAYAABWADNLADMdADJBAAA2ADLDAACGAAAYAAEOAABWAABiADzRADiVADTLAACMADbXADWDAABsADYBAACsADaNAABcAAACADhNADeBAACsADgDAAAKAACaAABiADyLADrNADmDAAAKADoBAAAWADqXAABcAAAYADxXADuBAAAWADwDAABsAAAkAABiAABWAEhhAEKVAD3BAACsAEBXAD6DAABsAD8dAAAgAEALAD_NAABgAAAwAAAiAEJNAEEdAAAgAEILAEHDAACCAADoAAAiAABiAEWXAEVdAEODAABsAEQBAABmAEUNAETLAADMAABWAAAkAABAAEgNAEfLAEedAEbBAABmAEdDAACuAAAYAABAAABWAABiAAAGAH8RAGHhAEmfAAAAAEoPAAAmAFWLAE9NAEsDAAAKAE0ZAEvXAADEAExBAAAWAEzVAAEmAAAYAE2BAAAWAE4dAAAyAE8VAE7XAABgAADoAABAAE_BAAAWAFJVAFCZAAEmAFIXAFFDAAD0AFHdAAAyAAAwAABiAFTDAFQXAFNZAABOAFPdAAAyAABAAFSdAAAyAADYAFVdAAAyAAAwAFwNAFlZAFaDAAAKAFeVAFddAACwAAAiAFgXAADEAFkBAFjdAABmAAAiAAAYAFvVAFoDAAAKAFudAFrXAACyAFtBAABmAACaAAAiAABWAF8VAF7dAF0ZAACwAF6XAF3DAACkAF5BAABmAAACAABiAAAiAGGZAGFXAGADAABOAGEBAGDdAABmAAAiAAACAABgAABWAGJPAAAmAHJZAGiNAGNXAADEAGPDAAAKAGZVAGSBAAAaAGULAAEmAGYfAGXdAABAAADKAADGAGhBAGcLAAAWAGgfAGfdAAA2AAAgAABUAAAYAGwVAGlLAAEmAGrXAGoDAABOAGqBAAAaAAACAGvfAGudAABAAADMAACUAHCXAG7fAG6dAG1DAABOAG3BAAA2AG5LAAAsAAACAAAgAHBLAG-BAAAWAHADAABOAAAoAABUAHIfAHHLAHGdAAAsAAAgAABgAACUAH7fAHkLAHXNAHODAAAKAHQBAAAWAHSdAAAsAHWVAHVXAABgAADKAAAgAHZBAAAWAHjXAHgDAHdVAAD0AHfdAAAsAAAgAHidAAAsAAEoAABiAHwNAHvVAHoDAAAKAHudAHrXAADIAHtBAAA2AACaAABEAABWAH6XAH5VAH4dAH1DAAB0AH3BAAA2AAACAABEAABWAABiAABIAJ-hAH_fAAAAAJPPAIqLAIVNAIEDAAAEAIMZAIHVAABWAIJXAABiAILBAAAQAAAYAIOdAABCAIUVAIRXAABgAITBAAAQAADoAABAAIfZAIYVAABWAIaBAAAQAIeDAIdXAABOAABcAAA6AIhdAABCAIjBAAAQAIpDAIoXAInVAACiAABAAABcAACoAJOVAI7ZAI0NAIvDAAAEAIxXAABiAIzBAAAaAAEMAI6XAI3DAABOAI5BAAAaAAACAABcAJFNAI-DAAAEAJEdAJBXAAEsAJDBAABmAAEMAAEYAJNXAJMdAJJDAACkAJLBAABmAAACAAEYAABcAACMAJ9ZAJkVAJTdAACwAJVBAAAaAJdDAJcLAJZNAACKAJbXAABOAABcAAAiAJjLAJiNAJhXAABgAAEuAAAwAAAiAJ8LAJvNAJudAJpDAACuAJrXAAEkAJtBAABmAAAYAAB8AJ7XAJ6pAJznAAAUAJ1DAABOAJ5BAJ4dAABmAAB8AAA6AAB6AABcAACMAAA4ALWPAKvLAKYNAKLZAKEDAAAEAKGVAABWAKIXAABiAKKBAAAQAAAYAKXfAKODAAAEAKQdAAAiAKWVAKTXAABgAKVBAAAQAADKAAAgAABIAKiZAKbVAABWAKhXAKeBAAAQAKgDAABOAAA6AABcAKufAKldAAAiAKtXAKsVAKpDAACiAKrBAAAQAABGAAAgAABcAABIALVVALAZAK5NAK0DAAAEAK2XAABiAK4BAAAaAAEMAK_XAK8DAABOAK-BAAAaAAACAABcALUfALLNALEDAAAEALKdALHXAADYALJBAAA2AAEMAAAyALTXALSdALPDAAB0ALRBAAA2AAACAAAyAABcAABIAACMAMEfAMDZALudALbVAABAALlXALkLALfNAAEUALhBAAA2ALjDAABOAAA6AACMALtNALsLALpDAACGALrBAAA2AAAYAACMAABcAMCVAL5XAL4LALzNAABgAL1BAAAaAL3DAABOAABGAAAyAMBNAMALAL9DAACKAL_BAAAaAADKAAAyAABcAAAgAAA4AAAGAW5DAQ4BAN_NAMwXAMLPAAAEAMdRAMObAABcAMQZAABOAMYhAMTfAAAIAMVLAAACAMXVAAAYAABWAMaLAAACAMcVAAAYAABWAMfZAABOAMvbAMofAMjVAAAYAMlhAACqAMnLAAACAABWAMuhAMrVAAAYAMtLAAACAABWAAAGAAA4ANURAMzPAAAEAM1LAAACANFVAM4bAAA6AM6ZAAAaANAhAM9fAAAIAM_dAABGAAAiANEfANDdAAA2AABEAABIANTZANIbAABSANOfANLhAAAIANNdAAA2AAAgANShANRdAABGAAAiAABUAABWANWPAAAEANYLAAACANsVANjfANcZAAAaANibANfhAAAcANhdAAA2AAAyAAA4ANrhANmZAAAaANqbANpdAAAgAAAiAAA4AAAGAN2fAN1ZAN0bANxhAABIANzdAAA2AAAyAACMAABWAN-bAN9hAN8ZAN7dAACgAAAiAABWAAAGAACMAPlXAO6bAObfAOEhAACqAOORAOHPAAEEAOJZAABOAOLVAAAYAONLAAEMAABWAOQVAAAYAOSZAABOAOYPAOVLAAAQAOXdAAA2AAAyAOadAAA2AAEOAOpPAOeRAAEEAOgVAAAYAOiZAABOAOkLAAAQAOohAOndAADKAABAAAEGAOxRAOsLAAEMAOuVAAAYAOwZAABOAABWAO5hAO0VAAAYAO2ZAABOAO4dAADKAABAAAAGAO8ZAABOAO-VAAAYAPSfAPJPAPGRAPDhAAAGAPFdAAA2AAAgAPILAAAQAACMAPRRAPQLAPNhAADWAPPdAAA2AAAgAABWAAA4APcPAPbhAPYRAPXdAAD8AABAAPaLAAAQAACMAABIAPkRAPjLAPihAPhdAAAyAABAAABIAABWAAA4AQPPAP8RAPpLAAAQAP7VAPsbAAD2AP0hAPvfAAAGAPxZAAAaAPzdAAD8AAEUAP2ZAAAaAP6fAP5dAAA2AADMAABIAABgAP-LAAAQAQOVAQNbAQCZAAAaAQIfAQFhAAAcAQHdAAA2AAAyAQMhAQLdAAAgAAEUAAC6AABcAABgAQ3ZAQmbAQTVAAAaAQdfAQWhAABIAQaRAQZLAADSAABgAQcdAAA2AACyAQhRAQgLAADSAABgAQlhAQkdAACgAADYAAAGAQ2RAQpVAAAaAQ1LAQwhAQtdAAAyAQvfAADWAADYAQ0dAQzfAAA2AACUAAAgAABgAABcAABiAU-RATLbASAhARPNAQ-XAABcARAZAABSARCfAAAIAREPAAAEARKLARHVAACMARJdAAAyAABAAROVARNdAAAgAAAiAABWARhPARSXAAEEARUfAAAGARWZAAA4ARcLARZVAACMARbdAAAyAABAARgVARfdAAAgAAEUAABgARxXARkfAACqARmZAABOARsLARpVAACMARrdAAAyAABAARwVARvdAAAgAAAiAABWAR_ZAR0fAABIAR6LAR3VAACMAR5dAAAyAADYAR-VAR9dAAAgAAAiAABgAABiASUPASDXAAEEASFNAAAEASHZAAA4ASPfASOdASLLAAAiASNVAAB8AABgAABmASTLASSVAACMAADwAAEyASmNASXZAABSAShfASaXAABcASgdASdLAACGASfVAAB-AABWAABmASlLASkVAACMAADwAABkAS4XASxfASwdASrZAABOAStLAAEeASvVAAB0AABWAABmAS3LAS0VAACMAS2ZAABOAADwAABkATCLAS7VAACMATBfATAZAS_dAAEYAABmAABiAAEgATKfATJZATIVATHdAABAAABmAABgAABiAABkAULhATiNATPPAAAEATbZATaVATTXAABOATVLAACKATXdAAC0ATZfAAAIAAAiAACsATdfAAAIAThLATgdAAAyAACQAAC2AT0PATzVATmfAAAGATsXATpZAABOATrdAAE0AACQATyLATvZAABWATxdAAAyAACQAAC-AACsAUGLAUFVAT-XAT5fAAEwAT7ZAABOAT9dAAAyAACQAUEZAUBdAAAyAUDfAAEGAACSAABiAACsAUKXAUJZAABOAAC2AAC-AUjZAUiVAUPXAABOAUZNAUSLAACKAUUPAAAEAUYdAUXfAABAAABkAABmAUhLAUcPAABWAUgdAUffAABAAACUAABmAAC-AACsAU9fAUwPAUvdAUoNAAAEAUqLAAAiAUuXAUtVAAB0AACsAAC-AABmAU8LAU7VAU2NAU1dAACGAABmAU6XAU5dAAB0AABmAABiAACsAAC2AABIAVqPAVpLAVWXAVDVAACiAVVbAVOhAVHNAAAEAVJZAABOAVLfAACqAVNdAADmAABAAVQZAABOAVUfAVTdAAAiAABmAADwAACsAVYNAAAEAVoVAVbZAABWAVnbAVifAVfdAAAiAVhhAABUAABmAVmdAVlhAAAgAAC6AADqAABcAADeAAAWAWYfAWNbAV6ZAVvhAABIAV5dAVyXAABOAV4LAV1NAACGAV3VAABAAADeAAAWAABmAWMVAWDXAV-hAACqAWCLAWBdAAB0AABmAAAWAWLLAWKNAWHhAACIAWJdAACGAABmAABiAAAWAADaAWXZAWWVAWVLAWSNAACKAWUXAABOAABcAAAWAACsAAA4AWwZAWvhAWmbAWldAWkLAWfNAADcAWhXAABOAWjVAAAgAADeAAAWAACOAWuVAWtLAWqNAACKAWsXAABOAABcAAAWAACsAAAGAW4bAW3hAW2VAW1dAAAgAACOAADaAAAGAAA4AcnBAaYRAYJPAXabAXHhAXAfAAAGAXCZAAA4AXEVAAD2AXGdAAD8AABAAXJVAAD2AXLLAAAQAXNZAAA4AXVfAXQdAAA2AXUNAXTXAABcAACkAACuAXZNAXYXAABcAACcAAEIAXyhAXdfAAAGAXfLAAAQAXpVAXiZAAAaAXoXAXlNAADgAXndAAD8AAEWAABsAXxNAXwXAXtZAABiAXvdAAD8AABAAABsAACCAX8ZAX1VAAAaAX3LAAAQAX7NAX6XAABiAABsAACCAYIfAX_dAAA2AYBLAAAQAYHVAYGNAYFXAADgAABsAACuAAAgAABIAZRbAYihAYTZAYOfAABIAYQLAADSAYSdAACgAAAiAYbVAYWfAAAcAYYLAACMAYadAAAgAAAiAYhLAYefAADWAYgdAAAyAABAAABWAY-NAYvLAYmZAADSAYoVAACMAYqXAABcAYudAYtfAAA2AACcAACkAYxXAABcAY5VAY0ZAAAaAY4fAY3dAAA2AACYAACcAY9fAY8dAAA2AACkAABaAZQfAZHZAZCLAADSAZEVAAAaAZGdAAA2AACuAZNVAZKLAACMAZMdAAA2AACuAZPdAAA2AAESAABeAaBNAaAXAZjZAZWLAADOAZYVAAAaAZefAZbdAAA2AZdhAAC6AAAgAZidAZhhAADCAABUAAAiAZxfAZqhAZnLAADWAZpVAAC4AABWAZsdAAA2AZwLAZvVAABgAAAgAABEAZ5LAZ4hAZ1VAABgAZ3dAAAyAABAAABIAZ_VAZ-hAZ9dAACyAAAiAABIAABWAABsAaNfAaMZAaFVAAAaAaLLAaIhAADWAaKdAAA2AAAgAACCAAC8AaXhAaWZAaRVAAAaAaVLAaUdAAAyAAEcAACCAAC8AABeAbGPAabLAAAQAaxVAawNAafXAADgAavbAaohAajZAAAaAalfAAAcAandAAAgAAD4AaqZAAAaAaufAatdAAA2AAAyAACcAABsAAAKAbFXAbENAbDbAa8hAa3ZAABiAa5dAAEAAa7fAACUAABAAa-ZAABiAbCdAbBfAAA2AAEGAAAyAACMAAAKAAD0Ab6fAbvbAbYZAbLhAABIAbNVAAAaAbXNAbUXAbRLAADOAbTdAAA2AAAyAbWdAAA2AACkAAAKAbkVAbbhAAAcAbjNAbiXAbfLAABgAbhdAAA2AAAyAACWAAAKAbuXAbtNAbsLAbphAADUAbrdAAA2AAEOAABWAAAKAACWAb5ZAbyVAAAaAb4XAb3LAb2NAADOAAAKAACMAABsAAA4AcmhAcbbAcKZAb_VAAAaAcJNAcGXAcDLAADOAcFdAACgAAAiAcIdAACgAADQAAAKAcaXAcTVAcSNAcPLAABgAcRdAAAgAAAiAAAKAcZLAcYNAcXdAADMAABAAAAKAABWAACWAclZAceVAAAaAckNAcjLAciXAADOAABsAACMAAAKAAA4AAAGAfbNAeCXAdZRAcsbAABcAdChAc3PAcwfAAAGAcyZAABiAc2VAc1dAACyAACQAACsAdBVAc6LAABgAdAZAc9dAACyAc_fAAC6AAAiAAC2AACsAdOZAdNVAdGPAABiAdILAABgAdMdAdLfAABAAABkAABmAACsAdYfAdXVAdSLAABgAdWPAdVdAADYAABmAAC2AACsAABIAdvPAduLAddVAABgAdtbAdmhAdhZAABiAdjdAADMAdlfAACUAABAAdoZAABiAdsdAdrfAAAiAADwAABmAACsAAAWAeBLAdyVAABgAeAZAd_bAd6fAd3hAABIAd5dAAEUAABmAd-hAd9dAADMAACOAAAGAACsAADaAAAWAfabAetRAeahAePPAeIfAAAGAeKZAAA4AeOVAeNdAAAgAADoAAAYAeZVAeSLAACMAeYZAeVfAABIAeXdAAAgAAAiAACaAAAYAesVAedLAACMAelPAegZAAA4AekfAejdAAB8AABmAACcAerZAeqfAepdAABAAABmAABkAACaAAAYAfFhAe6ZAe5VAeyfAABIAe4LAe1PAABWAe3dAAAgAACOAAAWAAAYAfEPAfDVAfCLAe_fAABUAfBdAAAgAADoAAAWAAAYAACWAfRPAfQLAfPVAfKZAABWAfOfAfNdAAAiAABmAACcAAAYAAAWAfZZAfYfAfXVAfWdAABAAABmAAAYAAAGAACWAABsAgxRAgCPAgBLAfwVAfhbAACMAfphAfkfAAAGAfmZAABWAfodAAAyAACQAfrZAABWAfvfAfudAAAiAABmAABIAgAbAf5hAf0ZAAA4Af2fAAAGAf4dAAAyAABAAf7ZAAA4Af_fAf-dAAAiAABmAADwAACsAAACAgabAgPhAgOLAgHVAACMAgNZAgKfAABIAgMdAAAyAAAwAAAkAAACAgZfAgYLAgTVAACMAgXZAgWdAAEYAABmAAAkAAACAABeAgmhAglLAgkVAgjZAggfAAEGAgidAAAyAAAwAAC8AACsAAACAgwfAgvXAguZAgtVAgsdAABAAABmAACsAAC8AABsAABeAAAKA1gHAqtDAlABAiNNAg4RAAAKAhoPAhRbAhGhAg9fAABeAg_XAABsAhBZAAC8AhDVAACsAhFdAABmAABAAhILAAACAhKVAACsAhMZAAC8AhQfAhPdAAAwAAAyAAEGAhdhAhUfAABeAhWLAAACAhcVAhZZAAAkAhbdAABmAAEYAACMAhfLAAACAhnVAhiZAAAkAhmfAhldAAAwAAAyAABIAACMAhqLAAACAh8VAhtbAACsAh1hAh0ZAhxfAADwAhzdAABmAAAiAAA4Ah7ZAh6fAh5dAABAAAAyAAAGAAA4AiMbAiFhAiEZAiBfAABIAiDdAABmAAAiAABWAiLfAiKZAiJdAACQAAAyAABWAAAGAACMAjnXAiQbAABsAi-RAinhAicPAiVZAACWAiXfAAAGAiZVAAAYAibdAABmAABAAieLAAAWAigVAAAYAimZAijfAACcAildAABmAAAiAABWAizZAiqPAACWAisVAAAYAiuLAAAWAiyfAixdAADoAAAgAABUAi1VAAAYAi9fAi4LAAAWAi8PAi7dAACOAAAgAABWAABIAjShAjBVAAAYAjRLAjKPAjFZAACaAjHfAABkAjJdAABmAABAAjQZAjNfAACcAjPdAABmAAB8AAA4AACMAjePAjVVAAAYAjdLAjYZAACaAjcfAjbdAAAiAAAgAABIAACMAjmfAjlZAjiVAAAYAjkdAADoAAAgAAA4AAAGAkRRAj8PAjrLAAAWAj7VAjuZAADaAjwbAACsAj2fAjzhAAAGAj1dAACOAADMAj6hAj5dAABmAAEUAABIAABgAj-LAAAWAkQVAkBbAACsAkJhAkIZAkFdAABmAkHfAADwAAAiAABiAkPZAkOdAkNfAABAAACUAADMAABiAABgAk_bAkqhAkfZAkWfAABIAkYVAACsAkeLAkbPAAC2AkddAABmAADYAABgAkhVAACsAkpPAkoLAkldAABmAknfAABkAABAAABgAABiAk2PAktVAACsAk1LAkwZAAC2Ak0dAkzfAAAiAAC6AACyAABgAk-fAk9ZAk6VAACsAk8dAACQAACyAABiAAAGAABcAnQRAmjPAlwfAlFhAAAGAlRbAlIZAAA4AlQVAlLNAAAKAlNLAACMAlPXAABsAADOAAAaAljZAlUXAACWAlcVAlXLAABWAlZNAAAKAlbdAABAAADMAleNAAAKAliLAlhdAAAiAAAgAABgAlvVAlmNAAAKAlqXAlpdAADQAACgAluLAltdAAAiAACgAADOAAAaAl8bAlzZAAA4Al7VAl2XAABsAl4LAACMAl6NAAAKAADOAAAaAmUZAmJVAmAXAACWAmCNAAAKAmELAABWAmIhAmHdAAEOAAA2AADUAmThAmMNAAAKAmOXAACWAmSLAmRdAAAyAAA2AABgAAAcAmihAmhVAmYNAAAKAmcXAmbdAACkAAA2AmgLAmfdAAAyAAA2AADOAAAaAABIAnPLAm6VAmnXAAD0AmpNAAAKAmrbAACMAmzhAmyZAmvdAAAyAmxfAAEGAAA2AABiAm5ZAm4dAm3fAABAAACUAAEAAABiAm8NAAAKAnOXAm_bAABsAnHhAnGZAnDfAACcAnFdAAAyAAA2AAAaAnNZAnMfAnLdAAD4AAAgAAAcAAAaAADgAAAQApgPAoZbAnqNAnffAnWhAABeAnYZAAC8AneVAnbLAACCAnddAAEcAAAyAAAaAnhZAAC8AnpVAnkLAACCAnohAnndAAAgAAA2AADWAAAaAnsXAABsAoKZAn9fAn2LAnxVAABWAnzhAABIAn1dAAAiAACyAn4hAABIAn8VAn7dAABAAAAyAABgAoFhAoEdAoBLAABEAoDVAAAgAABgAAA2AoJLAoIVAABWAAC4AADWAoYLAoXVAoSfAoPdAAAiAoRhAABUAADCAoWdAoVhAAAgAAC6AAA2AAAaAADOApJhAouNAodfAABeAonZAoiVAohdAAESAAA2AomLAoldAACuAAA2AACMAotLAosVAordAACuAAA2AAAaAADSAo-LAo9XAo2VAozfAABaAo1dAACkAAA2Ao8ZAo5fAACcAo7dAACYAAA2AAAaAABcApIZApHVApGXApDdAACkApFfAACcAAA2AABcAACMAADSApZZApSVApNLAABWApRfApQdAABAAAAyAADWApYfApXLApWdAAAiAAAgAACMAAAcApffApeLApddAAAiAACgAADSAABIAqQbAp5hApwZAplfAABIApvdApuLAppVAAAgAprNAACuAptXAABsAADgAAAQAAA2Ap4VAp3LAp0NAACCAp2XAABsAABiAAAQAAAaAqPfAqOLAqFVAp-NAACCAqAXAABsAqEZAqDdAABAAAD8AABiAqNZAqIXAABsAqMNAqLdAAEWAAD8AADgAAAaAAAQAAAGAqkhAqjVAqiLAqhZAqafAqXNAAEIAqZXAACcAABcAqgdAqdNAACuAqfXAACkAABcAAA2AAA4AAAQAAD2AqsfAqrZAqqVAqpdAABAAAD8AAD2AAA4AAAGAwvBAsqRAr_PArSfAq7ZAq0bAAA4Aq2hAAAGAq4VAADaAq6dAACOAAAgAq9hAAAGArHbArAVAACsArCLAAAWArGNArFXAABcAABOAACKArJdAACOArLLAAAWArRNArQXArPVAADeAAAgAABOAADcArebArVZAAA4ArXVAACsArZLAAAWArdNArcXAABcAABOAACKAryZArhVAADaArrXArkLAAAWArmNAABiArqhArpdAABmAACGAACIArxhAruLAAAWArwdAABmAAB0AACqAr-hAr1dAABmAr9XAr4LAAAWAr8NAr7VAADeAABAAACGAABOAABIAsBLAAAWAsVXAsUNAsFVAADeAsTZAsIbAABcAsOfAsLdAADqAsNhAAC6AAAgAsSdAsRhAABmAABUAAAiAABWAAAEAspVAsYbAACsAsghAsfZAscfAADwAsedAABmAAAiAABOAsoNAsnZAsmfAsldAABAAADmAACqAABOAAAEAACiAuebAtfhAtIZAsvfAABIAs9PAsyLAAC2As0VAACsAs6NAs3XAABiAs5dAABmAAB0As8dAABmAACGAs_dAABmAtHNAtGLAtDXAAC-AtFVAACsAAB0AAAiAAAEAtKVAACsAteXAtVNAtOLAAC-AtUPAtRdAABmAtTfAACUAABAAABWAtdLAtcPAtZdAABmAtbfAABkAABAAAAEAACKAABOAuJNAt4PAtnLAtkXAAC-AtmZAAC2AABOAtpVAACsAtxXAtsZAABiAtwdAtvfAACSAAEGAAAyAt3fAt2ZAt1dAACQAAAyAABOAAEwAt6VAACsAuIfAuDXAt-LAAC-AuCZAuBdAACQAAAyAABWAuHZAuGdAACQAAE0AABOAAAGAudPAuSZAuRfAuOLAAC2AuQdAACQAAAyAAAIAuUVAACsAucXAubLAuadAuZfAAAiAAAIAAC0AACKAABOAAAEAvqhAvXPAvGNAu1XAusLAulfAABkAunZAABiAupVAABgAurdAABmAABAAu0VAuvfAAEgAuxZAABiAuzdAABmAAEYAACMAu9fAu4LAABkAu8VAu7ZAADwAABOAACMAu_dAABmAvFZAvELAvDVAABWAAB0AAEeAABOAvWZAvNfAvKLAABkAvMVAADwAACMAvVXAvQdAABmAvULAvTVAABWAAB-AACGAABcAABSAvpXAvoNAvnZAvgfAvdLAAEyAvfVAADwAACMAvidAABmAvmLAvlVAABgAAB8AAAiAAA4AAAEAAEEAwcNAwLPAv8XAvvZAABiAv7fAv2LAvzVAABgAv1dAAAiAAAgAv6VAv5dAADYAAAyAACMAABIAwKfAwJZAwELAwBVAABWAwDdAAAiAAAgAwIVAwHdAABAAAAyAACMAABOAACqAwbXAwafAwZZAwULAwRVAABgAwTdAAEUAAAgAwYVAwXdAABAAAAyAACMAAA4AAAGAAEEAwuXAwtZAwsfAwrPAwmLAwjVAABWAwldAAAiAAAgAwqVAwpdAABAAAAyAACMAAAEAAAIAABSAABcAzpNAyEXAxbPAw0ZAABiAxGbAw3RAABcAxFVAw6LAABgAxAhAw9dAAAgAw_fAACUAAA2AxEdAxDfAADYAADWAAAyAAAaAxaVAxRfAxORAxLhAAAGAxNdAADYAACgAxQLAABgAADSAxZhAxWRAxVdAACyAAA2AxYLAABgAADSAABIAAAaAxvRAxuLAxfVAABgAxhbAABcAxtZAxofAxlhAAC6AxndAAEUAAAgAxshAxrdAAAyAAA2AAAcAAAaAAAQAyDLAxyVAABgAyCbAx7hAx6ZAx3fAABIAx5dAADMAAA2AAAaAyBfAyAZAx_dAAEUAAD8AAAaAAAGAAD2AAAQAywbAyvZAyuVAybfAySPAyLRAAA4AyNLAABWAyPhAABIAyRdAABAAAAyAyUhAABIAyYRAyXLAACMAAAQAyadAABAAAD8AylPAyeRAAA4AygLAABWAykhAyjdAAAgAAA2AADWAypRAyoLAACMAAAQAythAysdAAAgAAA2AAAGAAAYAABOAzQfAzDPAy8RAy1hAAAGAy7VAy6ZAy5dAABAAADKAABOAAAYAzCLAzBVAzAZAABWAABOAAAYAAEMAzPRAzOVAzNZAzMLAzJhAAEGAzLdAABAAADKAAAQAABOAAAYAAEEAzohAzfRAzeVAzdZAzYPAzXdAAEOAAA2AzcLAzbdAAAyAAA2AAAQAABOAAAYAznPAzmZAzlVAzkLAABWAAEMAAAYAABOAAEEAACqA05XA0WRA0VPA0ULA0BVAz4fAzxbAACMAzzhAAAGAz1ZAABWAz3dAAAiAACgAz6ZAABWAz8bAACMA0AhAz_dAAAyAAA2AABIA0LfA0EhAAAGA0KZA0HbAAA4A0JdAAAiAAAgAAAaA0TZA0ObAAA4A0ShA0RdAAAyAAA2AAAcAAAaAAACAAAEA04PA03LA0oVA0bZAABWA0nbA0ifA0fhAABUA0hdAAAiAABGA0mhA0ldAAAgAAA2AAAIAABSA02bA01ZA0whA0tfAABIA0vdAABEAAA2A00fA0zdAAAiAABGAAAIAAAaAAA6AAACAAAEA1fPA1ORA1NZA0-bAAA4A1GfA1BhAAAGA1FVA1ELAABWAAACAAAYA1MVA1LhA1KLAABWAAACAACqAAAYAABOA1ebA1dZA1WhA1VLA1UVAABWAAAYAAACA1cfA1bLA1aVAABWAAAYAAACAAAIAABOAABcAAAEA9EbA5rRA3qhA2TPA1mfAAAGA1oZAAA4A1-dA1rVAAAgA11XA1uNAABcA1wLAAAyA10DA1zBAADKAAAaAACKA13LAAAyA19NA18BA17DAABGAABOAAAaAABgA2SVA2JXA2CNAABcA2ELAACMA2IDA2HBAAAYAAA2AACGA2LLAACMA2RNA2QBA2PDAAA6AABOAAA2AAEUAABAA27LA2WVAACMA2sZA2ZfAABIA2jNA2cXAABcA2edAAAyA2iDA2hBAAACAAA2AAB0A2rDA2mdAAAyA2qXA2pBAAEMAAA2AADYAAAEA20NA2vXAABcA2zDA2yBAAACAAAaAABOA26DA25XA24BAAEMAAAaAABiAAAEA3TNA3KZA2_fAABIA3JdA3CXAABcA3EVAAAgA3IDA3HBAABGAAAQAACiAAAiA3SVA3NXAABcA3RBA3QDAAA6AABOAAAQAABWA3hZA3WfAABIA3gDA3fdA3aVAAAgA3eXA3dBAADKAAAQAABgAAAiAAAEA3pDA3oVA3nXA3mBAAAYAAAQAABiAABWAAAEA5qfA4bPA3uZAAA4A4IVA3xLAACMA3_NA30XAABcA32pAAB6A3-nA39DA36BAAA6A38dAAB8AABmAABOAAAUA4BdAAB8A4HDA4GXA4FBAAAYAABmAAEkAACuA4adA4ZBA4SDA4NLAAAiA4PNAAAwA4RXAAEuAABgA4ULAAAiA4YNA4XXAABcAABOAACKAAAaAACwA5BLA4eVAACMA4yZA4pNA4iXAABcA4kdAAEYA4oDA4nBAAACAABmAACkA4xDA4sdAAEYA4wXA4vBAAEMAABmAAEsAAAEA46NA41XAABcA45DA44BAAACAAAaAABOA5ADA4_XA4-BAAEMAAAaAABiAAAEA5XNA5OZA5NdA5MBA5HDAACoA5JXAABcA5LVAABAAACiAAAQAABCA5WVA5VBA5SDAAA6A5UXAABcAABOAAAQAABWA5pDA5iZA5hdA5cVAABAA5gXA5fBAADoAAAQAABgAABCA5oVA5nXA5mBAAAYAAAQAABiAABWAAAEAAAAA7hhA7gPA6hZA5wfAABIA6ILA59NA50XAABiA52VAABWA54dAABEA58DA57BAAACAAA2AAB0A5_VAABWA6HDA6CdAABEA6GXA6FBAACaAAA2AADIAAAKA6WNA6VBA6MXAABiA6QDA6PdAAEoAAAsA6UVA6TdAAAgAAAsAAD0AAAWA6gDA6fBA6edA6bVAAAgA6dXAADKAABgAAAsAAAWAAAKA7JNA68VA6rXA6mfAACUA6oLAABgA6qdAAAgAAAsA6zfA6uLAABUA6yBA6xDAAAoAABOAAAWA61dAAAgA67DA66BA65LAAACAAAsAAA2AABOA7ILA7DXA7AfAACUA7CdAADMAABAA7HDA7GBAAACAAAaAABOAAEmA7fXA7eDA7VVA7OBAAAYA7ULA7RfAABUA7TdAAAgAAA2AAAWA7dBA7cLA7ZfAADGA7bdAADKAABAAAEmAAAaAAAKAADEAAAmA9DfA9CPA8VLA78NA7xVA7oZAABWA7qXAABgA7wDA7tBAAACA7vdAAAiAABmAABOA7zdAAAiA77ZA72XAABiA76DA75BAAACAABmAACkAACwA8IZA7_VAABWA8HDA8CdAAAiA8GXA8FBAACaAABmAACyAAAKA8UDA8RVA8QXA8NBAAAYA8PdAAAiAABmAADEA8TdAAAiAACwAAAKA8vNA8uBA8lVA8cDA8bdAAAwAAAyA8gXA8fdAADYAAAyA8kZA8jdAABAAAAyAABOA8tZA8oXAABiA8sDA8rdAAAwAAAyAAD0AAEmAAAWA9BDA86ZA85BA84dA81VAABAA83XAADoAABgAAAyAAAWA9AXA8_BA8-VAAAYAAEmAAAWAADEAAAKAAAmAAAABBiZA_zPA-afA93RA9KhAAAGA9iVA9XXA9ONAABiA9QLAABWA9SdAABAA9WBA9VDAAAYAACuAABmA9ZdAABAA9hDA9gBA9dNAAAkA9fLAABWAADMAABmAABsA92BA9tXA9mNAABiA9sdA9pLAAAiA9rDAADoAACCAAAgA91DA90dA9xLAAAiA9zNAAAwAABgAAAgAABsAACsA-JVA96LAABWA-CNA99XAABiA-BBA-ADAAAkAABsAAAWA-IDA-HBA-GXAAAYAABcAAAWAAAKA-ZLA-SXA-NNAABiA-RBA-QDAACaAAAKAACsA-YDA-XBA-WNAAACAABcAACsAABsAACMA_EVA-xXA-eNAABiA-whA-pRA-iLAABWA-kdAAEOA-oBA-nDAAAYAACGAAA2A-rLAABWA-vBA-uDAAAYAAAKAAAWAAAAA_DDA-0LAABWA_ChA-9RA-4dAAEOA-8NA-7BAAAkAAA2AAEiA_BBA_ANAAAkAABcAAAWAAAAAABsA_yhA_fRA_epA_ddA_UXA_LnAAD6A_TBA_ODAAEqA_QLAAAyA_SNAABiAACCAACsA_WLAAAyA_cNA_bBA_aDAABGAABsAACsAABgAAB4AABoA_pXA_oBA_nLA_kNAABiA_mDAACaAAAKAACMAACsA_xDA_wBA_vLA_uNAAACAABcAACMAACsAABsAAAABBhRBA6fBAfXBAKVA__NA_6hAAC6A_8LAABgA_-dAABAAABCBAJDBACBAAAYBAILBAFhAAEGBAHdAABAAABmAAAQAAAEBAeLBAThBAONAAC6BASBBARDAADyAAAEAACsBAdBBAYNBAXdAAEUAAAgBAcDBAbdAADoAAAgAAAEAACsAACABA5NBAyVBAxDBAqBBAlhAAA8BAnLAAACBApdAABAAABCBAwLBAthAAEGBAvdAABAAABmAAAQAABsBA4DBA3BBA2LAAACAACAAACsAABsAADuBBghBBbVBBQNBBDXBBALAABgBBCdAACyAAAiBBPDBBKBBBHLAAACBBJdAABGAAAiBBOLBBNdAAAyAAA2AAAQAABsBBaDBBZXBBUBAAAYBBYLBBXdAAAyAAA2AAAQAADuAAAEBBfLBBedAAAyAAB4AACAAAAAAAAmAAAq"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0203
