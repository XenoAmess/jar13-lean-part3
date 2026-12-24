module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [130], [132], [72], [136], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨1114496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114438, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨1817, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨3075, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1120576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5125, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨10560, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨104458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1120266, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10250, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9605, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨103184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110592, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1126400, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82208, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2134800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2142208, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨61728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3269, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨5280, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨9504, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨12672, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6245, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨6150, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨3370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨49312, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨94213, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2842, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨6538, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨6336, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4752, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨87424, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54272, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨92256, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108645, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92163, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108550, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9225, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨91136, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2136074, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55594, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨2136384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55392, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨92357, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103712, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨5513, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨49545, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49254, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨52230, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨107622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨55299, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨55625, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨3401, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨103433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92326, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107680, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129932, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5420, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨4892, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72]⟩⟩,
  .edge ⟨49452, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨49347, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨107715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52416, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨1114124, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨87052, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5222, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨94310, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94368, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94403, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨6307, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85002, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52556, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨85312, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52618, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12457, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨10345, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨98473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58694, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58752, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨8761, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨61449, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨85382, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10630, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨87366, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2140352, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59593, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12614, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨12490, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8794, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82026, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9322, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨3145740, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9388, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨8860, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [72]⟩⟩,
  .edge ⟨82092, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103747, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10444, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82243, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88389, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58380, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨82309, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88451, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130122, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58570, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨104739, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59500, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨61546, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨61763, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨9539, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨10531, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨85196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59779, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88172, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88234, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114314, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87242, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59686, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12581, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgSHAMHFAEYRAAFPAAAqAB5ZAA2fAAJhAAAAAALbAACOAAdXAAONAACQAAQDAABSAAWVAATBAAAkAAVLAACiAAACAAcdAAZBAAA6AAbLAACmAAACAAByAApVAAgLAACiAAiBAAAkAAkdAABkAAoNAAnDAAASAABqAABmAA1dAAsLAACmAA0NAAvrAACgAAxBAAA6AAzDAAASAAAcAAAeAAByAA4bAACOABUNAA7XAACQABDLAA-VAACiABADAAASABCBAACCAAAcABNhABMdABHDAAASABJVAACwABLBAABGAAAcAABWABTVABQBAAAkABSDAAASAACyAACeABqXABXDAABSABhBABaLAACCABcVAAAkABghABfdAABGAABWAACeABpLABkVAACiABohABndAAA4AACoAACqAAACAByVABtLAACiABxhABwdAACwAABWAACAAB4hAB3LAB2dAAA4AACsAAAeAACAADDfAB8hAAAAACcbACNVACALAABMACCBAABuACIDACFNAAASACHXAAAuAABeACMNACLXAAAmAAC-AAACACbLACQBAACCACWDACTNAAASACVXAAAuAABeACaNACZXAAAmAAAcAAC8AABKACwLACfdAACmAChBAACCACpDACoVAClXAABUACnNAAASAABeAAByACvVACuNACtXAAAeAABqAAC6AAByADCVADBdAC6XAC1BAAA6AC3DAACKAC5NAADCAAACAC8BAAA6ADANAC_DAAASAAC-AABeAAC4AABKADnbADWVADHLAABMADPNADKDAAASADMBAABuADOXAAAmAAC-ADVXADSBAABuADUDAAAuAAACAABeADmLADfNADaDAAASADcBAACCADeXAAAmAAAcADhBAACCADlDADkXAAAuAABeAAC8AABKAEXhAEAdAD1NADsDAAASADuLAAA4AD0VADxBAABGADzXAADEAAC-AABKAD3LAAA4AD_XAD-VAD7BAABGAD9DAADAAAACAABKAABeAEMNAELLAEEDAAASAEKVAEHBAACCAEJXAAAeAACSAABkAABWAEWXAEVLAEUVAERBAACCAETDAABUAACoAABkAABWAABeAAA0AH4bAFzhAEcfAAAAAEeZAACOAFIPAE1dAEiLAAD6AEsNAElXAAD-AEnDAAAIAEpVAAByAErBAABGAAAcAEuVAAByAE0XAExBAABGAEzDAAAuAAACAAAeAFHVAE4LAAD2AFANAE7DAAAIAE9XAAD-AE_BAABuAACSAFGXAFDBAABuAFFDAAAuAAACAAB6AABkAFedAFLVAAByAFVXAFULAFPNAABmAFRBAABGAFTDAAAuAAC8AABKAFdNAFcLAFZBAABGAFbDAADwAAAcAABKAABeAFyVAFpXAFoLAFjNAAAeAFlBAABuAFnDAAAuAACoAABWAFxNAFwLAFtBAABuAFvDAADyAACSAABWAABeAABkAHJPAF2ZAACOAGeNAGJLAF6VAAD2AGCfAF9DAAAIAF_XAAD-AGBBAAAWAAAcAGEBAAAWAGGDAAAIAGIXAAD-AAAcAGVfAGMXAAD-AGODAAAIAGUdAGRVAAEEAGTBAAA6AAAcAAA4AGdVAGYXAAD-AGaDAAAIAGcBAABuAAEOAAB-AG4fAGtLAGiVAAD2AGkBAAAWAGqXAGnDAAAuAGpdAABWAAEAAGsdAABWAADEAG3dAGwVAAEEAG2XAGzBAAA6AG1DAAAuAAACAAAeAAA4AHIXAHBVAG8LAAD2AG-BAABuAHADAAAuAAACAHHLAHEBAAAWAHGDAAAuAAD8AAB-AAAgAH3fAHMZAACOAHiVAHPdAAEEAHZXAHYLAHTNAAAeAHVBAABuAHXDAAAuAAEAAAA4AHhNAHgLAHdBAABuAHfDAADyAAEIAAA4AABeAH2LAHtNAHsdAHnBAAA6AHpDAACIAHrXAAEQAAAcAABiAH1XAHwDAAAuAH0BAHzdAAA6AABiAAC8AABeAABKAAAGAKChAH7fAAAAAJRZAIiPAIRVAIIXAIBDAABSAIDLAABKAIFNAABeAIHBAAAkAAACAIQNAILDAAAIAINLAABKAIPBAAAkAAEYAAAmAIhLAIaNAIVDAAAIAIXXAABeAIZBAAAWAAAcAIgXAIdDAABSAIfBAAAWAAEWAAAmAABMAI6VAIvXAImDAABSAIodAACwAIuLAIrNAAAeAItBAAAkAACoAABWAIxdAACwAI5NAI4LAI1BAAAkAI3DAAC0AAEeAABWAAAmAJGXAJFLAI-DAABSAJEdAJBNAAEgAJDBAABGAAEWAADQAABMAJQNAJPLAJOdAJLBAABGAJNDAADwAAAcAADQAABMAAAmAKBPAJqLAJfNAJWDAAAIAJYdAAD6AJeVAJbXAAAeAJdBAAAWAACSAABkAJhdAAD6AJpXAJoVAJlBAAAWAJnDAACWAAEUAABkAAAmAJ2NAJ1VAJuDAAAIAJ0dAJxXAAEaAJzBAABGAAEYAABEAABMAKAXAJ_VAJ-dAJ7BAABGAJ9DAADAAAACAABEAABMAAAmAABOALUZAKnPAKWVAKHLAABKAKPXAKKDAABSAKMNAABeAKOBAAAkAAACAKVNAKSBAAAkAKUDAAAIAAEYAAAmAKmLAKfNAKaDAAAIAKcXAABeAKeBAAAWAAAcAKlXAKiBAAAWAKkDAABSAAEWAAAmAABMALTfAK-dAKrVAABkAK1XAKuDAABSAK0LAKxNAAB6AKzBAAA6AAEWAABMAK9NAK8LAK5BAAA6AK7DAACIAAAcAABMAAAmALSVALJXALCDAABSALILALFNAAAeALHBAAAkAAEAAAA4ALRNALQLALNBAAAkALPDAAC0AABqAAA4AAAmAAByAAAGAMGfAMFPALudALjNALaDAAAIALcLAABWALiVALfXAACsALhBAAA6AAEYAABMALlLAABWALtXALsVALpBAAA6ALrDAACKAAACAABMAAAmAL6NAL5LALyDAAAIAL4VAL1XAAAeAL3BAAAWAABqAAByAAA4AMEXAMDLAMCVAL_BAAAWAMBDAACWAAEAAAByAAA4AAAmAABOAAA0AWdBAQoDAN1NAMMRAAASAM4bAMjPAMQZAADmAMafAMThAAAEAMVXAAAuAMXLAAACAMZdAACoAAA4AMcVAABuAMeLAAACAMihAMhdAABGAABkAAB-AMlLAAACAMvhAMoVAABuAMuZAMrfAAA0AMtdAABGAABWAABKAM3fAMyVAABuAM2ZAM1dAADUAAA4AABKAAAGANahANJPAM8fAAAEANCZAM_VAAC8ANBLAAACAABMANELAAACANIVANHdAABGAABEAABMANZZANSfANNXAAAoANPVAACaANRLAAACAABMANULAAACANYVANXdAABGAABWAABMAABOANqPANhZANeVAAC8ANgLAAACAABMANpfANkLAAACANoVANndAACoAAA4AABMAAA0AN0ZANzfANuLAAACANyVANxdAABkAAA4AABMAAAGAABOAPRXAN4bAAAuAOkZAONRAN8PAABcAOEfAN_hAAAoAOBVAAAcAODdAACSAAByAOGLAACCAOIVAAAcAOMhAOLdAABGAABWAACeAOZhAOQfAAAoAOSVAAAcAOYLAOVPAAC-AOXdAABGAADQAABMAObVAAAcAOjLAOePAAC-AOifAOhdAACSAAByAAAGAABMAO6RAOnVAAAcAOxhAOqLAACCAOwPAOtfAAAGAOvdAABGAABkAABKAO5fAO0LAACCAO4PAO3dAACGAAByAABKAAA0APGhAO9VAAAcAPFPAPELAPBfAADMAPDdAABGAABkAABMAABOAPQfAPPPAPKVAAAcAPOLAPNdAABWAAByAABMAABOAAA0AP3RAPULAACCAPmPAPlVAPYZAACEAPabAABuAPgfAPdhAAAGAPfdAACGAABmAPkhAPjdAABGAAB6AAA0AAAeAP2VAPpbAABuAP1ZAPwfAPthAACaAPvdAABkAABmAP0dAPzhAABGAACAAABWAABeAAAeAQnbAQQZAQFhAP8fAAA0AP-VAABuAQELAQBPAADIAQDdAABGAACsAAAeAQHVAABuAQPLAQKPAADIAQOfAQNdAADUAADEAAAGAAAeAQchAQTVAABuAQbLAQaPAQXfAADMAQZdAABGAABkAABeAAAeAQmfAQfVAABuAQlPAQkLAQjdAABWAADEAAAeAABeAAAgAAAmASeRAQrLAACCAR1PARIZAQ3fAQwhAAAGAQybAABOAQ0VAACEAQ2dAACGAAByAQ5VAACEAQ7bAABOARDhAQ-dAABGARCNARBXAABeAACKAACIARHNARGXAABeAABsAACMARefARLhAAAGARVVARObAABuARUXARRNAACYARTdAACGAAC2AABSARdNARcXARZbAAAmARbdAACGAAByAABSAAC0ARqVARhbAABuARphARoXARlNAACYARndAABGAACIAABSAAA0AR0dARthAABGARzbARyNARxXAAAmAABSAAC0AAA0AABkASJVASINAR5XAACYAR7bAABuASHZASCfAR_hAACaASBdAABkAACcASGdASFhAABGAABsAABWAABSAAAIASdZAScXASbNASUfASPbAAAmASRhAAAgASTdAACUAAByASWbAAAmASahASZdAABGAABWAACeAAAIAACWAABKAUQbATRhAS6ZASjfAAA0ASvPASmLAADIASoVAABuASqdAABGASuNAStXAABeAACKAACIASxdAABGAS5LAS0VAABuAS4NAS3XAADKAACKAAAIAABWAS8VAABuATQXATHLATANAADKATGPATDfAADMATFdAABGAABkAAAIATPPATONATLfAACAATNdAABGAABkAAC0AABKAABSAT9NATqPATfZATWLAADIATYXAABeATaVAABuATefATddAADUAAA4AADoATpXATiLAADKATmfATldAADgAAA4AToVAABuAAB-AABSAT8fATtVAABuAT3ZAT0LATxXAADKATzdAADUAADWAT2dAADUAAA4AT7LAT6XAADKAABSAABKAAAGAUPfAUGZAUFPAUCLAADIAUEdAADUAAA4AAAIAUIVAABuAUOPAUNLAUMdAABWAADcAAC0AAAIAAAMAVUhAU9ZAUqPAUfLAUWfAADMAUYVAABKAUadAABGAUeNAUdXAABeAACKAADOAUpVAUifAACaAUkdAABGAUoNAUnXAABeAAEqAACIAABMAU8XAUzfAUuVAACaAUyLAUxNAADYAAAIAABMAU1dAABGAU7NAU6LAU5VAAAeAADQAABWAAAIAADaAVTPAVIfAVBLAADMAVHNAVGVAVFXAADiAABSAABMAADkAVKdAABGAVSNAVRXAVQLAVPVAAAeAABkAABEAABSAADkAABOAWIZAV3PAVoNAVZXAABeAVhLAVcVAABKAVgdAVffAABWAABsAAByAVnVAVmdAVlfAABkAABsAAA4AABMAVwLAVrVAABKAVvdAVufAABWAAAMAAByAV2VAV1dAV0fAABkAAAMAAA4AABMAWHfAWGXAWFNAWALAV9VAAAeAV_dAAB6AAByAWEVAWDdAABkAAA4AABMAAAIAADaAAAGAWcfAWbPAWaNAWTLAWSXAWPVAAAeAWRdAABWAAByAABSAWZVAWYXAWXdAACsAAA4AABSAABMAADkAABOAAA0AcPDAaQZAYbPAXYfAWrhAWkNAAAEAWmRAAAGAWoXAAAoAWqbAAA0AAAmAW9RAWuXAABcAWwbAABOAWyNAAASAW4LAW1VAABKAW3dAABWAAByAW8VAW7dAABkAABmAAAeAXNbAXANAADmAXCXAAAuAXILAXFVAABKAXHdAABWAADEAXMVAXLdAABkAAA4AAAeAXTLAXQVAABKAXSdAABWAAByAXXVAXWdAABkAAA4AABMAXuRAXbbAABOAXdXAABcAXnhAXgNAAASAXmdAXjLAAA4AXlVAABiAAAeAAA6AXtVAXqLAABKAXsNAAASAABoAABwAYCbAXxNAADmAX7hAX0XAAAuAX6dAX3LAAC4AX5VAAByAAAeAAA6AYBLAX-VAABKAYAXAAAuAADqAADsAYWhAYNNAYGXAABeAYMdAYJLAADwAYLVAAEoAABMAAA6AYVXAYUdAYRLAAEiAYTVAADAAABMAAA6AAAmAYaLAYZVAABKAABwAADsAZdfAYyXAYfhAAAoAYrRAYqLAYjbAAAuAYlNAAASAYnVAABUAYpdAAB2AAByAAAWAYtbAAAuAYxVAYwdAABkAAEGAAAwAZGbAY1hAAA0AY9RAY8LAY5NAAASAY7VAABMAABIAAAWAZFdAZELAZBNAAESAZDVAABkAABIAAAWAAEGAZSRAZJNAAASAZRVAZQLAZNhAAB-AZPdAABkAAB8AAAWAABIAZcVAZVdAABkAZbhAZaLAZZNAAEcAAAmAAAWAAEGAAAwAZ1RAZ0LAZhNAAASAZrXAZkVAABUAZmbAAAuAZqhAZpdAAA4AAA6AABwAZzVAZubAABMAZydAZxhAAA4AACAAAA6AABIAAAWAaPhAaCbAaBdAZ6XAAAuAaALAZ9NAADwAZ_VAAByAABIAAAWAAA6AaOVAaNLAaIXAaHdAADAAAA6AaMNAaLdAADwAAA6AAAmAAAWAAAwAAAGAa8bAa7VAamNAaVLAADyAalPAaefAaZRAAASAabhAAAEAaddAAEMAAA4AagRAAASAakhAajdAAByAAA6AADsAAAWAaoXAAAuAa6LAarRAABMAazhAayPAavfAACeAaxdAAByAAA6AABeAa5fAa4PAa3dAABWAAECAABeAAAgAABQAAAkAbsRAbVhAbMPAbBfAAAGAbLdAbENAAASAbGLAAA4AbKXAbJVAADAAAAkAABQAAA6AbULAbPNAAASAbTXAbSVAABUAAAkAABeAAAWAbrfAbiPAbhdAbaNAAASAbcLAABWAbgXAbfVAADGAAAkAABQAABYAbqLAbpVAbmXAABUAboNAAASAABeAAAkAAAWAAA0AcGhAcFPAb4fAbxNAAAEAb3LAb2VAb1XAAEkAAAmAAAkAAEsAcELAcDVAb-NAb9dAADwAAA6AcCXAcBdAADAAAA6AAAmAAAkAAEsAABOAcOfAcNPAcMLAcLdAABWAABYAAEsAABOAAA0Ae7NAdqXAdDZAcUPAABeAcsRAchfAcYhAAAgAcgLAcbbAAAmAcdVAAAeAcfdAAB6AAByAAAWAcrLAckbAAAmAcmVAAAeAcqhAcpdAAA4AAA6AABwAAAWAc4fAc3LAcwVAAAeAc2bAczhAAA0Ac1dAAB6AAEGAAAwAAAWAdChAdBLAc8VAAAeAdAbAc_dAABmAAA6AAAwAAAWAAAGAdXbAdWVAdHLAAAeAdVPAdKRAAAmAdQfAdNdAACsAdPhAACAAAA4AdUhAdTdAAByAAA6AADsAAAWAAAkAdpVAdaLAAAeAdoRAdnPAdifAdfhAAAGAdhdAACsAABYAdmhAdldAADEAAA6AAA0AAAWAAEsAAAkAe6ZAeVbAeUVAeBfAd4PAdxRAABOAdzhAAA0Ad1LAABKAd3dAABkAAA4Ad6hAAA0Ad-RAd9LAABMAAAWAeAdAABkAAEGAeLPAeERAABOAeGLAABKAeKhAeJdAAByAAA6AADsAeTLAeORAABMAeShAeRdAAByAAA6AAAGAAAWAAAcAe5VAeqPAehfAeeRAebhAAAGAeddAABkAABqAegLAABKAAEYAejLAABKAepRAeohAendAABiAAA6AABsAAEYAe4RAe3LAeyfAevhAAB-AexdAABkAABqAe2dAe1hAAA4AABsAAA6AAAWAADaAAAcAABSAgRPAfqRAfVZAfKfAfBbAABOAfDhAAAGAfJLAfGVAABKAfIdAABWAAByAAACAfULAfNVAABKAfPbAABOAfThAfSdAAA4AAA6AABwAAACAfpLAfgfAffVAfahAAAGAfcbAABMAfedAABWAABYAAAkAfoVAfjbAABMAfnhAfmdAAA4AAA6AAA0AAAkAAACAf8ZAf7LAfuVAABKAf6bAf1hAfyfAAA0Af0dAAC4AAA6Af5fAf4dAABWAAEAAAAMAAEWAAACAgQbAgPXAgOVAgHhAgGLAgDfAACeAgFdAAByAAA6AAACAgNfAgMLAgLdAABWAAEAAAACAAAMAAAkAABSAADkAAAIA0eFAqJBAkYDAhtNAgYPAAAIAhARAgvZAgcbAADkAgeXAABSAggVAAAkAgohAgjfAAAMAglLAAACAgndAAEAAABWAgqLAAACAgufAgtdAAA6AAByAACeAgxLAAACAg_VAg0bAAEWAg6hAg3fAAAMAg5dAAEAAABWAg-fAg9dAAA6AAC4AAA0AABKAhWZAhDLAAACAhNfAhGVAAAkAhMbAhJhAAA0AhLdAAA6AAA4AABMAhPVAAAkAhVhAhUbAhTdAABYAABWAABMAAAGAhifAhZLAAACAhhVAhgbAhdhAABwAhfdAAA6AAA4AABOAABKAhsbAhrhAhmLAAACAhqVAhpdAAByAABWAABKAAAGAABOAi_XAhwZAABSAiWbAhzVAAAcAiDPAh2RAADaAh4LAAAWAh-fAh7dAAA6Ah9hAABsAAA4AiChAiBdAABqAABkAAB-AiNfAiMLAiHRAAEYAiJhAABsAiLdAAA6AABiAABKAiRRAiQLAAEYAABKAiVhAiUdAABqAABkAAAGAiYVAAAcAisfAijPAicLAAAWAiiRAifhAAAGAihdAAA6AAByAABMAirRAiqLAinhAADsAipdAAA6AAByAABKAABOAi2PAi1hAiyRAixdAAEGAABkAi0LAAAWAABMAAA0Ai-RAi9hAi8LAi7dAAA4AABkAABKAAA0AABOAjnZAjUbAjDVAAAkAjTLAjGRAAEsAjIPAAAWAjOfAjLhAAA0AjNdAAA6AADEAjShAjRdAABYAACsAAAGAAAeAjWVAAAkAjmLAjZPAAAWAjlRAjgfAjdhAADsAjfdAAA6AAByAjkdAjjhAAA4AACAAACsAAAmAAAeAkXPAkARAj1fAjshAAAGAjuLAAAWAj0VAjxbAAAwAjzdAAA6AABmAAAeAj3LAAAWAj_VAj6bAAAwAj-hAj9dAAEGAAB6AAA0AAAeAkMfAkDLAAAWAkLbAkKVAkHhAABwAkJdAAA6AAA4AAAeAAAmAkWhAkPLAAAWAkVbAkUVAkTdAAByAAB6AAAeAAAmAAAgAABeAmYZAltbAk-RAklhAkefAAA0AkgPAABOAkiLAAEsAkkdAABYAABWAknPAABOAk1fAkqLAAEsAksVAAAkAkyNAkvXAAAmAkxdAAA6AADAAk0dAAA6AADwAk9NAk4LAAEsAk6VAAAkAk8XAAAmAAEkAAAEAlWhAlBfAAA0AlLPAlELAAAWAlGVAAAkAlKXAlJNAABeAAASAABUAlNdAABYAlVNAlULAlRXAABQAlTVAAAkAADGAABWAAASAlgPAlZLAAAWAlfNAlcXAABeAleVAAAkAABUAAASAlsfAljdAAA6AlrNAlqLAlnXAABQAlpVAAAkAADAAAA4AAASAAAGAlvVAAAkAmFNAmEXAlzLAABQAmDRAl8hAl3fAAAgAl5PAABeAl7dAAECAABWAl-PAABeAmCfAmBdAAA6AAByAACeAABMAAAuAmXLAmIPAAAWAmQfAmPRAmMhAADsAmOdAAA6AAByAAASAmWRAmVhAmUdAAA4AAEMAAAEAAASAADyAoOPAnNfAm2RAmdhAAAGAmrbAmgVAAAwAmiLAAAWAmoXAmlNAAAmAmndAAA6AADwAmqdAAA6AADAAmtdAAA6Am1XAmwLAAAWAm0NAmzVAABIAAByAADwAAAuAm4LAAAWAnMNAnDXAm8VAABIAnCbAm_dAAA6AnBhAACAAAA4AABMAnLVAnKbAnHhAABwAnJdAAA6AAA4AAAuAABUAAASAn5XAnmbAnbRAnSVAAAwAnadAnVhAAEGAnXLAAAWAnZNAAAmAAEcAABkAnlNAneVAABIAngLAAAWAnkhAnjdAAB8AABkAAB-AAASAn4hAnxRAnqdAAEGAnsLAAAWAnwNAnvVAABIAABkAAESAnzLAAAWAn3NAn2VAABIAABMAAASAAA0AoNhAoCRAoBbAn-VAAAwAoAdAAEGAABkAAAuAoELAAAWAoMbAoLNAoKVAoJdAAByAAB2AABUAAASAAAuAAAoApSfAo9RAoqbAoXhAoULAADsAoWVAABwAABKAohNAoaXAAAmAocdAAA6AogLAofVAABMAADAAAEiAopXAokdAAA6AooLAonVAABMAAEoAADwAABeAo8NAozhAouLAADsAoyVAoxXAADqAAAuAABKAo7XAo2dAAA6Ao6LAo5VAAAeAAByAAC4AAAuAADmApRbApQXApHhApCVAABwApGLApFNAABoAAASAABKApPNApKdAAA6ApOLApNVAAAeAABiAAA4AAASAABcAABOAqAhApvRApgbApbLApYVAABMApadAAA4AABkApfVApedAAByAABWAABKApuNAptXApoLAplVAAAeApndAAA4AABkApsVAprdAADEAABWAABKAAAuAADmAp_XAp-bAp9NAp4LAp1VAAAeAp3dAABmAABkAp8VAp7dAAByAABWAABKAAASAABOAABcAqINAqHRAqGXAqFbAAAmAAA0AAAoAAAGAAAEAv_DAuKRAsZbArWhAqjZAqQfAAA0AqSPAABOAqUNAADkAqcLAqXVAABMAqZXAABSAqbdAAA4AACsAqeXAABSAqiVAqhdAAByAABWAAAeAq1PAqmfAAAGAqoXAADaAqqNAAAIAqwLAqtVAABMAqvdAAA4AABkAq0VAqzdAAByAAB6AAAeArFNAq-LAq5VAABMAq7dAAA4Aq9fAAAMAABkArEVArBdAAByArDfAAAMAABWAABKArVXArOLArJVAABMArLdAAA4ArNfAABsAABkArUVArRdAAByArTfAABsAABWAABKAABeAruZArZPAABOArlfArkdArdNAADkArfXAABSArhLAABEArjVAABkAAAeAABGArtLAroNAADkArqVAABMArsXAABSAADiAADMAsCPArxXAADaAr7fAr6dAr1NAAAIAr3LAABWAr5VAADQAAAeAABGAsBVAr-LAABMAsANAAAIAADYAACaAsOLAsFVAABMAsNfAsMdAsJNAACIAsLXAAEqAABeAABGAACaAsYfAsXVAsWdAsTNAADOAsVXAACKAABeAABGAABKAADMAtZhAsuNAsdfAAAMAsnZAsmVAshPAAAIAsjLAAC0AsldAADcAABWAABuAspPAAAIAstLAssdAAA4AADUAADIAtCPAsxfAAAGAtBVAs4ZAs1LAABKAs3XAABSAADKAs8LAs7dAAA4AADUAtAXAs_dAADWAADUAADKAABuAtOZAtFXAABSAtNLAtKfAtJVAAB-AABuAtMdAAA4AADgAADKAtYLAtXXAtWVAtTfAADoAtVdAAA4AADUAABuAABeAADIAtxZAtwVAtdXAABSAtnLAtgPAABKAtiNAAC0AtmfAtldAABkAABGAACAAtvNAtqPAAAIAtufAttdAABkAABGAADMAADKAABuAuJfAt-PAt9dAt2LAABWAt8VAt5NAAAIAt7XAACKAADKAABuAABGAuILAuHVAuGdAuDNAACIAuFXAACKAABeAABGAABuAADIAAA0Av-LAu1PAuiVAuPZAABKAuRXAACWAuTNAAAIAubfAuabAuXhAACeAuZdAABWAABGAAAmAuhbAughAufdAAByAACUAAAgAAAmAukNAAAIAu0XAuzbAuoZAABSAuufAurdAABWAuthAABsAABGAuyhAuxdAACcAABkAACaAABuAACYAvjZAvOfAvDVAu6dAABkAvChAu9bAAA0Au_NAAC0AvBXAABSAAAmAABGAvNbAvGhAAA0AvIXAABSAvMNAvLdAACIAABGAACYAABuAvihAvZVAvSNAAC0AvUXAABSAvYbAvXdAAByAACGAAAmAvhbAvcXAABSAvgNAvfdAAC2AACGAACYAABuAAAGAv1fAv0VAvzbAvshAvpNAACMAvrXAABsAABeAvydAvvNAACIAvxXAACKAABeAABGAABOAACEAv9hAv8bAv7VAv6dAAByAACGAACEAABOAAAGAACCAyzNAxYXAwzRAwEbAAAmAwcZAwRhAwIfAAAgAwQVAwLPAABeAwNLAAAeAwPdAADEAABWAABuAwbVAwULAAAeAwWPAABeAwafAwZdAABkAABGAADMAABuAwohAwnVAwgLAAAeAwmPAwjfAAAGAwldAADEAADUAADIAABuAwyfAwxVAwsLAAAeAwwPAwvdAACsAABGAADIAABuAAA0AxXLAxGPAw3VAAAeAxFbAw6ZAABeAxAfAw9dAABWAw_hAACAAABGAxEhAxDdAABmAABkAACaAABuAxIVAAAeAxWZAxVbAxQfAxNhAAA0AxPdAAB6AABGAxUhAxTdAABmAACGAAAGAABuAACEAACCAyybAyHZAxyRAxnhAxefAAA0AxgPAABOAxmVAxjLAABMAxldAAByAABWAAAcAxxVAxqPAABOAxsLAABMAxwfAxvdAABkAABGAADMAAAcAyGVAx9hAx2fAAA0Ax8LAx5PAABKAx7dAAByAACGAACCAyFLAyAPAABKAyEfAyDdAABkAABGAAAGAACCAAAcAyfRAyUhAyTVAyMLAABMAySPAyPfAAAGAyRdAAByAACSAAC-AAAcAyefAydVAyYLAABMAycPAybdAADQAABGAAC-AAAcAAAoAyxPAyqfAypLAyoVAylhAACeAyndAABWAABGAAAcAACCAywhAyvVAyudAAByAACSAAAcAAAoAABcAAAuA0dRAzybAzRhAzCPAy5ZAABOAy7fAAAGAzBLAy-VAABMAzAdAAA4AABkAAACAzMZAzFfAAA0AzLLAzIVAABMAzKdAAA4AACoAAACAzQVAzPLAABMAAACAAC8AzjPAzUZAABOAzcfAzbLAzYVAABMAzadAABWAABGAAACAziXAzhVAzgLAABMAAACAACaAAAoAzxfAzsZAzrLAzoVAABMAzqdAABEAABGAAACAzwVAzvLAABMAAACAAC8AAAEA0IPA0HLAz-hAz3fAAAGAz9VAz6ZAABKAz8dAAA4AADUAABuA0GVA0BZAABKA0FfA0EdAABWAABGAAA0AABuAAACA0cZA0TfA0SVA0RLA0OhAAB-A0QdAABkAABGAAACAABuA0bhA0aXA0ZLA0YdAAA4AACoAAACAAAuAAAEAADmAAASA8ORA4vbA2mhA1VZA0kfAAA0A0mPAABOA0-dA0zNA0qXAAAmA0sLAAA4A0uVAAByA0yBA0xDAAEAAACWAAAWA01LAAA4A09DA04VAAByA08XA07BAABqAAAWAAAeAAAIA1KNA1JLA1CXAAAmA1EVAABMA1IBA1HDAAACAACKAAA6AABWA1UDA1TLA1OVAABMA1SXA1RBAAEYAAA6AACsAABWAAAIA2DPA1YfAAAGA1udA1bVAAByA1lXA1eNAAAmA1gLAAA4A1kBA1jDAABqAAC0AAAkA1tDA1oLAAA4A1sNA1rBAAEAAAAkAAAeAABSA2CVA15XA1yNAAAmA10LAABMA14BA13DAAAcAACIAAA6A2BDA18LAABMA2ANA1_BAAEWAAA6AAB6AABSAABkA2VVA2GLAABMA2ONA2JXAAAmA2NBA2MDAAEWAABSAAAWA2UDA2TXA2SBAAAcAAAWAABeAAAIA2lLA2eXA2ZNAAAmA2dBA2cDAAEYAAAIAAAkA2kDA2jNA2iBAAACAAAkAABeAABSAABKA4ufA3ZZA2qPAABOA3CLA23NA2uXAAAmA2wVAABMA2ydAABEA22BA21DAAACAADAAABGA25VAABMA3BDA28dAABEA3AXA2_BAAEYAABGAAEaAAAIA3ONA3NdA3GXAAAmA3IVAABkA3MBA3LDAAEUAACWAAAWAAD6A3YDA3XdA3SVAABkA3WXA3VBAACSAAAWAAAeAAD6AAAIA4JPA3yVA3nXA3eNAAAmA3gLAABMA3idAADQA3mBA3lDAAAcAADwAABGA3pLAABMA3xDA3sdAADQA3wNA3vBAAEWAABGAAEgAABSA3-XA39dA32NAAAmA34LAABWA38BA37DAAEeAAC0AAAkAACwA4IDA4HdA4CLAABWA4GNA4FBAACoAAAkAAAeAACwAABSA4bVA4MLAABMA4UNA4PXAAAmA4TDA4SBAAEWAAAWAABSA4aDA4ZXA4YBAAAcAAAWAABeAAAIA4lXA4eNAAAmA4kDA4jLA4iBAAEYAAAkAABKAAAIA4tDA4sLA4rNA4qBAAACAAAkAABeAABKAABSAAAAA61hA5gPA4zfAAAGA5fZA5KVA43LAABKA5BNA46XAABeA5ADA49BAAC8A4_dAABiAAA6AAAuA5DdAABiA5JBA5IDA5HXAAAcAAEQAACIAAA6A5edA5VXA5ONAABeA5QLAAA4A5UBA5TDAAEIAADyAABuA5XLAAA4A5dNA5cBA5bDAAEAAAAuAABuAAAeAAEEAACOA60ZA6NNA50fA5lXAAAgA5tVA5oLAAB-A5sBA5rDAAD8AAAuAAAWA5zLA5yBA5xDAAACAAAuAABuAAD2A6ALA53dAAA4A5_VA56XAAAeA5-BA59DAAACAAAuAAA6AAEEA6MVA6LBA6GXA6FdAADEAABWA6KDA6JdAAEAAABWAAAuAAAWAAD2A6jLA6YfA6RVAAB-A6XXA6WDA6VBAAEOAABuAAAIAAD-A6iXA6hDA6cdAAA4A6gVA6fBAAAcAAA6AAEEAAAIAAD-A6zVA6sfA6rBA6qDA6pXAAAcAAD-AAAIAAAWA6yDA6xXA6wBAAAcAAAWAAD-AAAIAAD2AACOA8NfA8MZA7jPA7OdA67VAABkA7FXA6-NAABeA7ALAABWA7EBA7DDAACSAADyAABuA7HLAABWA7NNA7MBA7LDAACoAAAuAABuAAAeA7iVA7ZXA7SNAABeA7ULAABKA7YBA7XDAAAcAADwAABGA7bLAABKA7hNA7gBA7fDAAC8AAAuAABGAABmAAByA73dA7mVAABkA72LA7vNA7qXAAB6A7uBA7tDAAACAAAuAABuA71DA70XA7zBAACSAABuAAD-AAAIAAD2A8LLA8CNA8BVA78XAAAeA8ABA7_DAAACAAAuAABGAAByA8KXA8JDA8IVA8HBAAAcAABGAAByAAAIAAD-AAD6AACOAAAABAiPA-vZA9mfA9DbA8UhAAA0A8sdA8hNA8YXAABeA8aLAABWA8cVAABkA8gBA8fDAACoAABUAACCA8jLAABWA8rDA8mVAABkA8qBA8pXAACSAAAeAACCAAASA84NA83LA8wXAABeA8yVAABKA82BA81DAAACAADAAABGAAA4A9CDA9BLA88VAABKA9ABA8_XAAC-AADEAABGAAA4AAASA9VVA9GLAABKA9ONA9NBA9KDAAC8A9MXAABeAAAuAACCA9UDA9TBA9SXAAAcAAAmAACCAAASA9lLA9eNA9ZXAABeA9dBA9cDAAACAAAuAABuA9kDA9jBA9iXAAC-AAAmAABuAAASAABMA-uhA-PbA98LA9rVAABKA9tdAAC4A91XA90BA9xNAABeA9zDAAC-AAASAAA6A97BA96DA95NAAACAADCAACKAAA6A-OdA-NBA-GDA-BVAAByA-DNAAC6A-FXAABqAAAeA-IVAAByA-MXA-LNAABeAAASAABUAACCAACmA-fVA-SLAABKA-eBA-ZDA-WNAAC8A-YXAAAcAAAmA-dNA-cXAABeAAAuAAASAACCA-tLA-sBA-nDA-kNAAACA-mXAAC-AAAmA-rNA-qXAABeAAAuAAASAABuAABMAAAAA_zfA_ybA_XNA_CXA-7VA-2hAACAA-4LAAAeA-6dAACsAAA4A_BLA--hAACAA_AdAABWAACwAACiA_WDA_NBA_GLAAACA_MVA_JhAACqA_LdAACoAAA4AACiA_VLA_UVA_RhAACeA_TdAABWAABGAAAkAACCAABSA_xXA_qLA_hhA_cVAACeA_gBA_fDAACyAAASAAAkA_jdAABWA_pDA_oVA_nBAAAcAABGAACwAAASA_wVA_vDA_uBAAAcAACCAAASAACiAACQAACOBAhhBAgbBAPXBAEVA_5dAAByBADLA_8NAAAeBACrBABBBAADAAAcAAASAAA6AACgAACmBAOLBANBBAMdBAJNAABmBALDAABqAAASAABkAAAkAACiBAfNBAeDBAZVBAUdAAByBAYBBAXLAAACAACmAAA6BAdBBAcLAAACAACiAAAkAABSAACQAACOAAAAAAAq"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0201
