module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [384, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [130], [72], [136], [132], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081546, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590026, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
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
  .edge ⟨589993, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573033, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593097, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576137, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589836, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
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
  .edge ⟨590208, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨103184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1086224, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110592, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1093632, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨61728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82208, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49347, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1578272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9504, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9225, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨103433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨94368, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨4694, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨94310, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49545, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12614, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨5222, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨590150, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87366, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49312, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨87424, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9322, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨595050, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82026, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58752, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨87052, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12490, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨87242, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595267, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82243, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94213, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨85002, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6245, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨6538, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨10250, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081637, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10560, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨91136, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573157, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12581, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨1087808, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55392, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54272, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨82092, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107680, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9388, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨3370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨61763, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58380, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨5513, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨107622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49452, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨5420, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨94403, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8794, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨61449, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨103712, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10630, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨104553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12457, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨10345, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨85382, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52230, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨108550, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52618, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨104768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104739, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10444, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨6307, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10531, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨85196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1087779, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2611, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨55299, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨85312, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52416, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨58570, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨596288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88389, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92163, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨59779, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨108707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92256, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88172, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103747, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59500, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨61546, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨82309, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9605, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨55625, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600256, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨92357, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108645, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1091776, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59593, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨88451, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3269, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨103530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58694, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59686, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨92326, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1087498, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2842, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨55594, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨52556, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595978, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88234, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgKRALlPAEgZAAFbAABEAB_HAA4hAAJfAAAsAALFAAA6AAhBAAWDAAPNAAAQAARXAACcAATLAAASAAVVAADCAAB-AAYVAADCAAaLAAASAAcdAABSAAgNAAfXAABmAADgAACWAAtDAAkXAACcAAmNAAAQAAsdAApLAABWAArVAAB8AAB-AABqAA3dAAwVAAB8AA2XAAzNAABmAA1LAABWAAACAAAcAABqAA6FAAA6ABUVAA9BAADCABFXABADAACcABCLAAA4ABENAABmAAACABHLAAA4ABPDABKNAAAQABOfABNdAACwAAEMAAEiABTfABSdAACwAAEEAADiABoXABXDAACcABZNAABmABhBABcLAAASABgfABfdAABwAACkAADEABnfABmLABldAAB6AACkAAACAADGAB0BABrLAAASABzNABuDAAAQAByfABxdAABwAACkAADiAAB-AB-DAB3NAAAQAB9LAB8fAB7dAAB6AACkAADGAAB-AAAcADPhACkVACDLAAA4ACRNACGXAABmACQDACJBAACOACLFAAAgACNfAAAsACPdAAB8AABqAACeACTdAAB8ACVfAAAsACdFACYBAAAyACcDACbXAAA2AADcAAACACjDACiXAChBAAAcAABqAAESAACWAC6XACnNAABmAC5BACwLACrfAAAsACtFAAAYACvdAABWAADAAC4DACzdAAEoAC1fAAAsAC3FAAA2AADAAACAAABiADOBADDLAC-FAAAYADAfAAAsADCdAABWAADAADNNADMDADHFAAAgADJfAAAsADLdAACSAADAAACeAAB-AABiAD3VADgFADTLAAA4ADVBAAAyADbNADYXAABmADaDAAAgAACeADfDADeXAAA2AADcAAACAD2fADjLAAA4ADtNADmXAABmADsDADpBAACOADrdAACwAABSAACeADvdAACwAD1DAD0XADzBAAAcAABSAAEMAACEAAAAAEfBAEGFAD7LAAAYAEBNAD-DAAAgAEAXAABmAACeAEFDAEEXAAA2AAB-AACAAEefAEVXAEKNAABmAEQDAENLAADuAEPdAAD4AACkAEULAETdAAB6AACkAACAAEddAEYLAAB6AEcNAEbDAABYAACeAAB-AACkAAAAAABiAIAFAEjHAAA6AGHhAEmfAAAsAFUbAE7XAEqNAACiAEyVAEtLAABeAEvBAAEYAExDAADWAAACAE6dAE1LAABWAE3BAAEWAE5DAADWAAACAACwAFJVAE-BAAEYAFALAABeAFGDAFDNAAAgAFFdAACkAACuAFIdAACkAAD4AFTdAFMBAAEWAFSDAFPNAAAgAFRLAABWAAB-AAAcAACwAFuBAFhDAFYNAAAgAFaLAAAYAFcdAAEWAFgVAFfXAAAcAACuAACwAFjLAAAYAFtXAFqNAFnVAAEqAFpdAAEWAACwAFsdAAEWAAEUAACeAF6DAF5dAFyNAAAgAF0LAABWAF4VAF3XAADeAADcAABiAADSAGGXAGFVAGANAF_dAAD6AADSAGELAGDdAABWAADSAAACAABiAACeAHNbAGkBAGTDAGMLAAAYAGOVAAEYAGQNAAAgAGSXAADWAAB-AGVLAAAYAGXVAAEYAGfXAGaNAACiAGedAGdfAABqAAEsAACEAGjfAGidAABqAACYAACmAG4DAGnXAADWAGpNAAAgAGxLAGsVAABeAGwdAGvfAAB6AABkAABSAG3fAG2VAG1dAACGAABSAAB-AADYAHEXAG7NAACiAHDLAG-VAABeAHCdAHBfAAB6AABkAABSAAACAHMVAHLfAHILAABeAHKdAACGAABSAACmAAAcAH_fAHmBAHRLAAAYAHbDAHUNAAAgAHWdAABqAHaVAHZXAAAcAAEMAACkAHlXAHiNAHfVAAEqAHhdAABqAACkAHkdAABqAACEAACeAHyDAHxdAHqLAAB6AHwVAHtNAAAgAHvXAADgAADcAABiAABSAH-XAH9VAH4NAH3dAAD8AABSAH8LAH7dAAB6AABSAAACAABiAACeAABKAJYhAIDfAAAsAIxdAIaHAIHBAABSAIRDAIKNAAAQAIQVAINXAACYAIPLAABWAACaAAAyAIZVAIULAABWAIYNAIXXAAD6AAA2AAACAAAyAIwbAIdVAACkAInXAIgNAACiAIiLAABWAImDAIlBAAEEAAAyAAB0AIvDAIqLAABWAIuNAItBAACSAAAyAAB-AAA2AAA-AJXBAJCHAJBVAI2LAAASAI8NAI5XAAAiAI7DAAAQAAA2AJADAI_XAAAcAACuAACWAACwAJWbAJNXAJGNAACiAJMVAJJDAAAcAJLLAABeAACWAACwAJVDAJUVAJRNAABAAJTLAABeAACuAACwAAA2AAA-AABqAKyHAJ_bAJsDAJdNAAAQAJlBAJgXAACeAJiLAAASAJkVAABiAAB-AJrVAJoXAACeAJqLAABeAACaAAAyAJ2BAJvVAABiAJxLAAASAJ1NAJ0XAACiAAA2AAB0AJ-VAJ5LAABeAJ9NAJ8XAACiAAA2AAACAAAyAKxfAKaBAKPDAKENAAAQAKGLAAASAKMVAKJXAAAcAKLdAABwAAEMAKOdAABwAACkAKRLAAASAKTdAABwAKZNAKYVAKXXAAAiAAA2AACkAABuAKmDAKdNAAAQAKldAKgLAAB6AKkXAKjVAADkAAAyAACaAACUAKwdAKpLAAB6AKvNAKuXAKtVAAD8AAAyAAA2AAACAACUAABKALkbALjfALMVALBXAK4NAACiAK6LAABeAK8dAACGALADAK_BAAAcAABSAACEALDLAABeALLDALGdAACGALKNALJBAABAAABSAAEOAAA2ALYXALPNAACiALXdALSLAAB6ALWDALVBAAEIAAAyAAB0AACIALiDALhdALcLAAB6ALgNALfBAABYAAAyAAB-AACIAAA2AAAAAAA-AWDLAQINANXXAMEDALrHAAAQALtBAAACAL5FALwZAAA2ALybAACiAL2hAL1VAAB-AABiAL4VAAB-AABiAL7bAACiAMDZAMAhAL_VAAB-AABiAMCVAAB-AABiAAA-AMuZAMHbAACiAMJVAAB-AMbhAMMfAADmAMUHAMPFAAEGAMRBAAASAMTdAABWAABqAMaBAMXFAACaAMZdAABWAADAAABiAMlHAMeFAAEGAMifAMhdAACuAACkAMkBAAASAADGAMtBAMoFAACaAMsfAMrdAACuAACkAAAAAABiAMwbAACiAMyVAAB-ANGhAM9HAM2BAAASAM8FAM5fAAAAAM7dAABWAACwAAAyANFFANEBANBfAADoANDdAABWAACwAABiAAA-ANWfANRFANMBANLdAABqAACkANQHANPdAADKAACkAABiANVHANUBAAASAAAyAAA-AABKAOpDANaBAAACANcHAAAQAOCFANvhANkZANhbAAByANjVAAB0AABiANmfAAAuANsbANpVAABeANrdAABWAACwANudAABWAADSAN5bANyZAAByAN0VAABeAN4dAN3fAACWAABkAABSAN9ZAN8VAAB0AABiAOBfAOAdAACWAABSAABKAOWhAONbAOKZAOHfAABKAOJdAABWAABqAOMVAABeAAAyAOVZAOUVAORfAADUAOTdAABWAABqAABiAAA-AOgbAOZVAABeAOfZAOefAOddAABQAABSAAAAAAAyAOoZAOnVAOmfAOldAACwAABSAAAAAABiAAA-APZZAPAbAOtVAABeAO_BAOwFAACqAO4fAOzhAABKAO1HAAASAO3dAABQAACYAO6HAAASAO-hAO9dAABWAADgAAAAAAAcAPUVAPTHAPEFAADMAPMhAPHfAADUAPJBAAASAPLdAABWAABqAPOBAAASAPSfAPRdAACwAAEEAADiAACeAPYBAPXHAAASAACeAAAcAPxHAPcBAAASAPwFAPnfAPghAAAAAPmVAPjbAABeAPldAADKAAEEAAAcAPvVAPqbAABeAPuhAPtdAABWAAD4AABKAAAcAAA2AQHbAP0VAABeAP-hAP9FAP8BAP5fAADoAP7dAABWAACwAAAcAAA2AQGFAQFfAQEBAQDdAABqAACYAAAcAACmAAA2AACeAR8HAQLBAAASARXZAQqFAQPVAADMAQRbAAA-AQdhAQUfAAAAAQaXAQXDAAA2AQZdAABWAABYAQcdAABWAAD8AQlXAQgDAAA2AQkfAQjdAADKAACkAADIAQpfAQodAADKAACkAABgARCfAQ3VAQubAABeAQwhAADUAQ0XAQzDAAC8AAAgAQ2dAACwAAEgARBXARADAQ7bAACeAQ9hAACmAQ_dAAE4AACkAAAgAAEqARWDARNXARGVAAC8ARIbAACeARMhARLdAABWAABqAADGARVVARQbAABeARUhARTdAABWAABqAABgAAEqAAAgAR7XARqDARbVAAC8ARpFARebAACeARkhARhfAAAAARjdAABWAACwARofARndAADKAACkAABKAAAyAR6FAR5VARubAABeAR0hARxfAAAAARzdAABWAABYAR4fAR3dAADKAADOAABKAACOAAAgAABmATwbASthASWZASBfAABKASDVAABeASPDASMXASHBAADwASJFAAA2ASLdAABWAABqASOdAABWAAD8ASVFASSBAACqASUdAABWAABYAAAgASYVAABeASkDASjXAScBAADwASiFASfdAABWAShfAADiAACwAAAyAABmASsBASrFASofAADoASqdAABWAACwAAAgAACOATZDASwVAABeATABAS3FAS0ZAACqAS2XAADwAABmAS5XAADwAS_ZAS-fAS9dAABQAADyAAAAAABmATQFATJXATEZAAA2ATIdATHfAAEwAABkAABSATPfATOZATNdAABQAABSAABmAABaATYXATXZATWfATVdAABQAABSAAAAAAAyAAEqATvfATmZATlFATeBAACqATgVAABeATkXATjdAABQAABSAAAcAAAgATuFATpVAABeATtBATsdAABqAACMAACOAAAgAAAEAU2hAUfZAT-fAT1VAADUAT9BAT4FAADoAT8DAT7XAADqAADsAAAgAABiAUUDAULXAUCFAAA2AUIVAUFBAAAcAUHdAABWAABqAUKdAABWAADAAUNdAABWAUTVAUSFAURBAAAyAAEmAADsAAD8AUeXAUXdAABWAUdVAUcFAUbBAAAyAABYAAAgAAD-AACeAU1DAU0FAUpfAUkBAADoAUoVAUnXAAEcAABmAABiAUzXAUwBAUtVAAAcAUvdAABWAACwAUydAABWAADSAABmAAA-AACKAVuDAVbXAVKZAU7FAAA2AVDBAVCfAU_VAAAcAVBdAAD4AACkAAAAAVJVAVIfAVHdAACwAABSAAAAAABiAVaFAVTBAVSfAVPVAAAcAVRdAABqAACkAABKAVZfAVYVAVXdAADgAABSAABiAABKAAA-AVtFAVsfAVlBAVkZAVhVAAAyAVjdAABqAACkAABmAVrVAVqZAVpdAACwAABSAABmAABiAABgAADsAWCXAWBZAWAfAV_FAV6BAV1VAAAyAV3pAACgAV5dAABqAACkAV-VAV9dAACwAABSAABiAAAgAAAEAACKAACeAbxNAZyZAX_FAXChAWRfAWKXAADmAWMbAABKAWODAAAuAWQHAAAAAACeAWhDAWUHAAAQAWWbAAByAWcBAWZVAAAyAWbdAACSAAB6AWgVAWfdAAB4AAB6AABiAWtXAWkHAAEGAWmbAACiAWsdAWpBAAECAWrVAAD6AABiAAB6AW3HAWwbAAA-AW2dAWzBAABSAW1VAACIAAAcAAB6AXBbAW8BAW7dAACUAAB6AXAVAW_dAACkAAB6AAAcAACeAXaHAXFbAAA-AXHXAAEGAXRVAXKBAAAyAXMDAAAQAXQfAXPdAACwAAEEAAEKAXTDAAAQAXZBAXYfAXXdAABqAACkAAC4AAAcAXsBAXdVAAAyAXnbAXgDAAByAXiXAACiAXmfAXldAABqAACYAAC2AXrfAXqdAABqAACkAAC4AX4bAX3fAXwXAACiAXyDAAByAX2VAX1dAACwAABSAAAcAAC0AX-VAX9fAX8dAACwAABSAAC0AABiAY9fAYWXAYDhAADmAYNHAYMBAYHbAACiAYJVAAAiAYLdAAEaAACkAAAYAYVBAYQbAACiAYUVAYTdAACwAACyAAC6AAAYAY8BAYnbAYahAABKAYgHAYdVAABiAYfDAAAQAAA0AYmdAYjVAACwAYlDAAC-AAA0AACyAYzHAYwVAYrhAABkAYtDAAAQAYvdAACwAAEyAYyDAAAQAAA0AY7VAY6DAY3hAAEQAY5dAACwAACyAACeAAC6AAAYAZVHAZUBAZBDAAAQAZLVAZEXAAAiAZGbAABiAZKdAZJhAABSAADiAAB6AZTXAZObAACiAZShAZRdAABSAAB6AAC4AAA0AAAYAZxhAZkbAZjBAZaXAACiAZeVAZddAACkAAB6AZiDAZhdAACSAAB6AAA0AAAYAZwVAZvBAZqDAZpdAACSAAB6AZuXAZtdAAD6AAB6AACeAAAYAAC6AAAAAagbAafVAaKBAZ3DAABAAZ5HAABiAZ7XAACiAaDhAaCFAZ_fAADGAaBdAACkAAB6AAA2AaJFAaIfAaHdAABqAAFAAACmAAA2AaMXAACiAaeDAaPHAAAQAaXhAaWFAaTdAACkAaVfAAAuAAB6AAAYAadFAacdAabfAAEuAAC0AABSAAAYAADuAAA4AbQHAa5hAawFAalfAAAAAavdAaoDAAAQAauVAarBAABSAatXAAD6AADuAAA4AAB6Aa4BAa3VAa0DAAAQAa2XAAAiAAA2AAA4AAAYAbPVAa8DAAAQAbGXAbFfAbABAAAiAbEFAbDdAAE6AABoAAAYAABKAbOBAbNfAbMFAbLdAABqAABoAAA2AABKAADuAAA4AbohAbnBAbmFAbbfAbWDAAAuAbaVAbZXAAE8AACeAAA4AblVAbgDAbfdAACSAAB6AbkXAbjdAAD6AAB6AACeAAA4AAA-AADaAbwBAbvFAbufAbtdAABqAABoAABKAAA-AADaAehDAdQXAcnZAcQHAcDfAb4hAACmAb6FAAA2AcCBAb9bAACeAb_VAAAcAcBdAAD4AACkAAAYAcFFAAA2AcPBAcIVAAAcAcKbAACeAcOhAcNdAABSAAB6AAC4AAAYAcSFAAA2AcmBAcdfAcWVAAAcAccbAcZhAABKAcbdAAD4AACyAAC6AclhAcgVAAAcAckbAcjdAAEEAAB6AAC6AAAAAAAYAdPVAc8bAcrHAACeActBAAAcAc1hAc0FAcxdAACkAczfAADiAAB6AAAYAc7FAc6dAc5fAADgAAC0AABSAAAYAc-BAAAcAdOHAdHhAdGFAdDfAAAAAdFdAACYAAB6AAAYAdNdAdMfAdLFAADgAAAYAABKAABoAADaAAA4AegZAd5bAd4VAdlfAdWhAABKAdcHAdZBAABiAdbFAAA-AAAYAdiBAdfFAAAyAdhdAACwAACyAdkdAACwAABSAdvBAdoHAABiAdqFAAAyAduhAdtdAACkAAB6AAAAAd3FAdyHAAA-Ad2hAd1dAACkAAB6AAC0AAAYAAB-AefVAeOfAeFBAd-FAAAyAeEHAeBhAABkAeDdAACwAAEMAADsAeNHAeMFAeJhAAAAAeLdAACwAAEMAAAYAADcAeehAeXFAeUHAeTdAACIAAB6AeWBAAAyAADcAedHAecBAebdAABSAAB6AAAYAADsAABgAAB-AABmAfHHAfGFAfFBAe2ZAenbAAA-AepVAAAyAevhAesfAAAAAeudAABSAAB6Ae1XAe0fAezdAABqAACkAAC4AAB-AfEVAe5bAABiAe_hAe8fAAAAAe-dAABSAAB6AfDfAfCdAABqAABoAABKAAA4AAACAAAgAfphAfaZAfTbAfMfAABKAfSBAfRFAfQdAACUAAB6AAAgAAACAfZVAfYBAfXFAAAyAAAgAAACAACAAfoXAfnbAfmVAflFAfkBAfhfAADGAfjdAACkAAB6AAACAAAgAAA4AACKAABmAf9XAf8fAfzZAfyBAfxFAfwdAABqAACEAAAgAAACAf7FAf6BAf5bAf4dAABqAACEAACKAAACAAAgAAAEAgJbAgIZAgHBAgGfAgFFAgEVAAAyAAB-AAAgAAAEAAACAABmAACeA0wPAqTLAkmNAh3DAhSHAgxhAgeXAgTbAACeAgVZAABmAgXBAAACAgZfAAAEAgbFAAAgAgdVAAB-AAAyAggfAAAEAgqZAgjFAAAgAglBAAACAgnbAACKAgpdAACEAABqAgsBAAACAguFAAAgAgwdAACEAABqAhBZAg0XAABmAg2bAACKAg4VAAA4Ag6FAAAgAg8BAAACAhAfAg_dAAB6AACkAADGAhJbAhEVAACAAhGBAAACAhIFAAAgAAAyAhRfAhMBAAACAhOFAAAgAhQdAAB6AACUAABKAhUFAAAgAhWBAAACAhmZAhZVAAA4AhlbAhghAhdfAABKAhfdAABoAABqAhkfAhjdAAB6AABSAAAAAABiAh2bAh1VAhwhAhrXAAB-AhtfAAC4AhvdAACkAABqAh0fAhzdAAB6AABSAAAAAAAyAAA-AjJXAh6ZAABmAiibAh9VAAB-AiPfAiAhAABgAiIFAiDHAADsAiFBAAAYAiHdAAB6AABSAiMHAiLBAADcAAAyAiOdAAB6AACIAiZBAiSHAADcAiUFAAAYAiYhAiXdAAEMAACwAAAAAihFAicHAADsAighAifdAAEMAACwAABkAAAyAikVAAB-Ai4fAivBAioFAAAYAiuHAirhAAC0AitdAAB6AACkAAA-Ai3HAi2FAizhAAAAAi1dAAB6AACkAAAyAABiAjIhAjDHAi-BAi9dAABSAACwAjCFAjBdAACyAACwAAAyAjHBAjGFAAAYAAA-AABiAABKAjzZAjMVAAA4AjgbAjfBAjQHAADaAjYhAjTdAABoAjVfAABKAjXFAAAYAADgAjaFAAAYAjefAjddAAB6AACYAAAAAAAcAjyHAjxBAjqhAjlFAAAYAjndAABSAjpfAAC0AADgAjsFAAAYAjwdAjvfAAB6AADiAACkAAAcAACeAkLHAkKFAj3BAAAYAkBfAj6hAAAAAkAVAj9bAAC6Aj_dAAB6AAEEAAAcAkJVAkEbAAC6AkIhAkHdAACyAAD4AABKAAAcAAA2AkZfAkYFAkPBAAAYAkXVAkWbAkThAAC4AkVdAAB6AABSAACeAAAcAAA2AklhAkkFAkdBAAAYAkjbAkiVAkhdAACkAAD4AAAcAACeAAA2AACmAmmZAl5bAlKHAkzhAksBAADaAkuFAAA-AkwfAABKAkydAABoAABqAk1BAADaAk3FAAA-AlDfAk6VAAA4AlADAk9XAACeAk_dAAB6AAD6AlCdAAB6AACSAlJDAlGVAAA4AlIXAACeAAE8AAAuAlihAlNVAAA4AlhDAlYXAlRBAADuAlTfAABKAlVFAAA2AlXdAABoAABqAlafAABKAlgBAldFAAAYAlfdAABoAAE6AAAiAAAQAlsFAllBAAAYAlnVAAA4AlrDAlqXAAA2AAAiAAAQAl4fAlvdAAB6Al3DAlyVAAA4Al2BAl1XAADuAAD6AABSAAAQAAAAAl7VAAA4AmRBAmQXAl_DAADuAmPHAmIhAmDFAAAYAmFdAABSAmHfAAC0AAEuAmKFAAAYAmOdAmNfAAB6AAAuAACkAAAQAACiAmlDAmkHAmjXAmchAmXFAAA2AmZfAACmAmbdAAFAAABqAmeFAAA2AmifAmhdAAB6AACkAADGAACiAABiAABAAoaFAndfAnGHAmrhAAAAAm5bAmuVAAC6AmwBAAAYAm2DAmzXAACeAm1dAAB6AAD6Am4dAAB6AACSAm7BAAAYAnFXAnCVAm_DAAA0AnBdAAB6AACSAnEdAAB6AACkAACiAnIBAAAYAncDAnTVAnMXAAA0AnSbAnPhAAC4AnRdAAB6AABSAACiAnbXAnabAnXdAAB6AnZhAADiAABSAABiAAAiAAAQAoFXAngBAAAYAn2bAnrHAnkVAAC6AnmDAACeAnqhAnpdAACyAACwAAEQAnvVAnuDAAA0AAAQAn1hAn0DAnzdAAEyAACwAAAQAABkAoEhAn_HAn6dAACyAn-VAn9DAAA0AAC-AACwAoDVAoCDAAA0AAAQAABiAABKAoZhAoQHAoJBAAAYAoPbAoMVAAC6AoOdAACyAACwAACiAoSBAAAYAoYbAoXVAoWdAACkAAEaAAAiAACiAADmApYhApBHAowBAolbAogVAABiAoifAAC0AokdAABSAACwAonfAAC0AovXAouDAorVAAAcAotdAABSAACwAAByAACiApAVAo3bAo0fAAC4Ao2dAACkAABqAo_DAo-XAo7fAAC2Ao9dAACYAABqAACiAAByAAAyApXbApWXApNVApMDApHBAAAcApJfAAC4ApLdAACkAABqAAAQApVBApUDApRfAAEKApTdAAEEAACwAAAQAAAyAAEGAAA-AqKfAp7DApwXApnHApebAACeApkBAphVAAAcApjdAAB6AACkApmdAAB6AACUApvbApqdAAB6ApuBAptVAAAcAACIAABSAAA-Ap6HAp5bAp0dAAB6Ap4BAp3VAABiAAD6AAECAACiAAEGAqJHAqIbAqDBAqAVAABiAqCdAAB6AAB4AqHVAqGdAAB6AACSAAAyAAByAAAQAqSXAqRbAqQDAqPHAACeAAAAAAAuAABKAADmAwPNAucHAspbArkhAqtDAqaXAACeAqcZAACKAqefAAAEAqgFAAAgAqmBAqjVAABiAqldAABSAACwAqsVAqrpAqqdAACkAABqAACgAAAyArBXAqwFAADsAqyfAABgAq6BAq1VAABiAq3ZAABmAq5dAABSAACwAq8ZAABmArAVAq_dAACkAABqAAAyArTZArEFAAA-ArMBArHfAABKArJVAABiArLdAABSAADgArOfAABKArSVArRdAACkAABqAAAcArjFArcBArXVAABiArZfAAAAArbdAABSAACwArefAAAAAriVArhdAACkAAD4AAAcAAA2Ar8ZArnDAACKArpFAAA-Ar1fArsXAABmArwBArvdAADSAABWAr0VArzdAACwAABWAAAcAr7BAr4VAABiAr6XAABmAAEcAADoAsefAsJDAsAXAACeAsIdAsDVAAD-AsFFAAAgAsHBAABYAAAyAABWAsTXAsSdAsNVAAD8AsPFAADsAsRBAAEmAAAyAABWAsdFAsYVAsXdAADAAABWAscBAsbdAABqAABWAAAcAAA2AsoVAshBAABiAsnFAskDAAAgAsmXAADsAADqAADoAADUAtthAtCDAstfAAAEAs3ZAswFAAAgAs2VAszBAACOAs1dAACMAABqAABeAs5FAAAgAtBBAtAVAs9XAAAcAs_dAABSAABQAABeAACqAtsVAtdBAtOFAtHXAAEqAtJZAAAyAtLfAAAAAtNdAABSAABQAtWXAtRfAABaAtTZAABmAtVdAABSAABQAtcZAtZdAABSAtbfAABkAAEwAAA2AtnFAtmXAthZAABmAtjfAAAAAtldAADyAABQAADwAtrZAtqXAABmAADwAACqAABeAuFZAuEVAt5DAtyBAACOAt0FAAAgAt4fAt3dAACwAABWAADoAt7XAABmAuDBAt-FAAAyAuCdAuBfAACwAADiAABWAADwAABeAubfAuaVAuPDAuKFAAAgAuOBAuNdAABYAABWAACqAuTXAuSdAAD8AABWAuZBAuYFAuXdAABqAABWAAA2AADwAABeAABKAwOBAvDZAugXAABmAuyDAujFAAAgAulVAACOAuxbAushAupfAABKAurdAADOAADKAuwfAuvdAABYAABWAAAAAABeAvCVAu1FAAAyAvBbAu8hAu5fAABKAu7dAACkAADKAvAfAu_dAACwAABWAAAAAACeAAC8AvxFAvafAvHDAAAgAvRXAvKVAAEqAvQbAvNhAABgAvPdAABqAABWAABeAvZVAvYbAvVhAADGAvXdAABqAABWAACeAAC8AvmVAvdXAAEqAvfDAAAgAvlbAvkhAvjdAACkAAE4AACmAACeAvwbAvvhAvsXAvrdAAEgAACwAvuDAAAgAAC8AADUAABeAwNVAwMbAwBhAv6XAv3fAABgAv5dAACkAADKAwADAv9fAADIAv_dAACkAADKAAA2AwLfAwGXAwFdAAD8AABWAwKDAwJdAABYAABWAAA2AAAAAAA-AADMAAASAzBXAxwDAxBZAwqHAwVbAACeAwpVAwghAwZFAAA2AwbfAACmAwdBAAAcAwfdAACYAABqAwiFAAA2AwkBAAAcAwofAwndAACwAABWAADoAABeAxABAwtFAAA2Aw3fAwwVAAAcAw2bAwzhAABKAw1dAAD4AABWAABeAw_hAw6VAAAcAw-bAw9dAAEEAADKAABeAAAAAAASAxbbAxIVAxFBAAAcAxHHAACeAAASAxKHAACeAxaFAxThAxSBAxPfAADiAxRdAAEEAACwAAASAxZfAxYBAxXdAABqAABWAAASAADUAADMAxvVAxeBAAAcAxuFAxnfAxmHAxjhAAAAAxldAADgAABWAAASAxthAxsHAxrdAACYAABQAAASAABKAACqAABeAzABAy_HAyaFAyHhAx-bAx3ZAAA-Ax5VAABiAx7fAAAAAx9dAABSAACwAyGVAyBZAAAyAyDfAAAAAyFdAABSAABQAABeAyRbAyKZAAA-AyMVAABiAyQfAyPdAABqAABWAADUAyVZAyUVAAAyAABeAyZfAyYdAABqAABWAABKAyuhAylbAyiZAyffAABKAyhdAABSAACWAykVAABiAAB0AytZAysVAypdAABSAyrfAABkAACWAABeAAByAy6ZAy5fAy0bAyzdAADSAABWAy4VAy3dAACwAABWAABeAAAuAy-bAy9VAABiAAB0AAByAAAQAAACA0VDAzsZAzrbAzqVAzXhAzIfAABKAzOFAzLHAAA-AzNBAAAyAAASAzUBAzRHAABiAzTdAACkAADKAzWdAACkAABqAzhHAzaFAAA-AzcBAABiAzgfAzfdAACwAABWAADoAzpBAzkFAAAyAzofAzndAACwAABWAAAAAAASAAB-AACiA0UbA0TVA0ChAz5HAzyBAABiAz4FAz1fAAAAAz3dAACkAACuAACaA0BFAz-fAz9BAADGAAASA0AdAACkAACuAAEGA0SfA0LHA0GBAABiA0KFA0JdAADAAABWAACaA0RFA0QBA0PdAABqAABWAAASAAEGAADmAAB-AACiA0vHA0uBA0jFA0ibA0bZAAA-A0fhA0eVAABiAAB-A0hVAABiAAB-AACiA0tZA0sbA0phA0oVAABiAAB-A0rVAABiAAB-AACiAAA2AAACAAAQA72ZA4XFA3AhA1nHA02bAAA-A04fAAAAA1QVA1FXA08DAAA2A0-dAACIA1ELA1BNAAB-A1DBAAAyAABYAAB6A1PNA1IdAACIA1OLA1LDAAB0A1NBAAAyAAEIAAB6AACiA1cXA1bLA1UDAAA2A1adA1XNAAEOA1ZBAABSAABAAACGAABeA1mNA1lLA1kdA1hDAACEA1jBAABSAAAcAACGAABeAACiA2bbA1qfAABKA2CBA13DA1udAACUA12LA1xNAAACA1zXAAA2A11VAAAyAAD8AAB6A2BNA16dAACUA2ALA19XAACaA1_VAAAyAADkAAB6AAAQA2ODA2NLA2MdA2HNAABuA2JVAACkA2LXAAA2AAAiAABwAAASA2aNA2ZLA2UVA2TdAACkAABwA2YXA2XdAAEMAABwAAAcAAASAAAQA2vDA2mBA2fVAAAyA2lLA2iNAAACA2kXAAA2AACiAABeA2uVA2tLA2qNAAB0A2sXAAA2AACiAAASAABiA2_NA24BA2zVAAAyA23XA22LAACaAABeAACeA2-XA29LA28VAAB-AABiAAASAACeAAAQA4WfA3pdA3EBAABqA3aHA3HbAAA-A3RXA3KDAAA2A3MVAACwA3QNA3PLAACuAABeAABAA3ZNA3UVAACwA3YDA3XLAACWAABeAAAcAACiA3cVAACwA3oLA3jNA3gDAACWA3iXAACuAAAcA3nXA3mDAAA2AAAQAAAiAAASA4BHA3sbAAA-A4AVA33XA3wDAAA2A32LA3zNAAB-A31BAAAyAACSAABWA3_NA3-LA37DAAB0A39BAAAyAAEEAABWAACiAACkA4VBA4MDA4FVAAAyA4LLA4INAAACA4KXAAA2AAD6AABWA4UNA4PVAAAyA4TXA4SLAACaAABWAACYAAAQAABSAAAsA71HA6ShA5NbA4cfAABKA42BA4rDA4gXAACeA4iVAABiA4oNA4lLAAACA4ndAABSAAB6A4qdAABSAAD8A4tdAABSA41LA4wVAABiA40NA4zXAADcAADgAAAgAAB6A5MLA5DDA46XAACeA4-NA49dAACEAABqA5CVA5BdAACkAABqAAEqA5LNA5KdA5HVAACkA5JXAAEMAAAcAABqAAAgAAAYA53BA5kDA5ZXA5SVAAAcA5UfAACmA5YLA5XdAABSAACGAABeA5jNA5cLAAACA5iVA5fdAABSA5hfAABkAAB6AABeAACiA52XA51NA5uLA5pfAADYA5rVAAB-A5tdAABSAACGA50VA5xdAABSA5zfAABkAAB6AABeAAAgAADWA6JDA6ILA6HVA6AXA59fAACmA5_dAACYAABqA6GNA6DdAACEA6FfAAEsAABqAACiAAEYAAAYA6RLA6QVA6PNA6OXAAB-AADWAAAgAAEYAAAYA70fA7HbA6uBA6jDA6YXAACeA6aVAABiA6gNA6dLAAACA6fdAADSAABWA6idAADSAAD6A6ldAADSA6tNA6sLA6pVAABiA6rXAADcAADeAABWAAAgA68DA67LA6yXAACeA62NA61dAAEUAAEWA66VA65dAACwAAEWAAEqAAAYA7GNA7FLA7EdA7BVAACwA7DXAACuAAAcAAEWAAAYAAAgA7hXA7UVA7LdAACwA7TBA7ODAAAcA7SNA7RLAAB-AABWAAAgAAEWA7gBA7fLA7aDA7ZdAAD4AACkA7eNA7ddAACuAACkAAAgAABeAAEYA7zNA7sVA7ldAACwA7rLA7qBA7pDAAACAADWAAEWAABWA7yLA7xBA7wDAAACAADWAAEYAABeAACiAAAsAAA6BASbA-ZHA9KhA8jVA78BAABiA8WFA7_fAAAAA8JXA8CdAACkA8ILA8FNAAB-A8HDAACeAABYAAB6A8VNA8QDA8NLAACAA8PdAACkAAB6A8ULA8TdAACkAAD4AADuAABmA8iLA8dNA8aDAACAA8cXAAB-AAA2A8hDA8gXAACeAABmAAAgAAAYA87FA8mfAAAAA86LA8xNA8wdA8rDAACEA8tXAAEMA8vBAABSAAAcAACwA85XA80DAACeA84BA83dAABSAACwAACOAABmAAA4A9JLA9IBA9DNA9ADAAACA9CXAADcAAA2A9HXA9GDAACeAAAgAABmAAAyAAA4A92VA9hXA9OBAABiA9aLA9RNAAB-A9TDAACeA9ZFA9YfA9XdAADAAACSAAAsAAAgA9gFA9ffA9edAADAAABWAAAsAAAYA91NA9kBAABiA9uLA9nDAACAA9tdA9sfA9rFAADAAAA2AAAsAAEoA90fA9zFA9ydAADAAABWAAAYAAAsAABmA-YLA-LNA-KdA-JfA-CFA99DAACWA9_XAAESA-BBAABqAAAcA-IBA-FDAAACA-HXAADcAAA2AAAyAAAsAAB8A-XXA-ODAACeA-WBA-VFA-UfA-TdAABqAAB8AAAsAAAgAACOAABmAAA4A_hhA_gFA_HVA-0XA-pBA-gDAAAcA-oNA-jLAAB-A-lfAADGA-ndAACkAAB6AAAQA-zLA-sNAAB-A-yDA-vfAADiA-xdAACkAABwAAAQAAASA_GDA_FNA--BA-5fAADGA-7LAAACA-9dAACkAAB6A_ELA_BfAADEA_DdAACkAABwAAASAABmAACcA_fBA_YXA_XLA_QDA_NfAADiA_PdAAEEAACwA_WNA_TfAAEiA_VdAAEMAACwAAAQAAA4A_eDA_dLA_cNAAACAABmAAA4AACcAADCAAA6BARfBAQFA_7BA_wDA_ndAABqA_vVA_qXAAAcA_uNA_tLAAACAABWAABmAAB8A_6XA_5NA_0dAABqA_4LA_3VAAB-AAB8AABWAAAQAACcBAHDBAGVBAFLBAEdBABNAACWBADXAADgAABmAABSAAASAADCBAPNBAOXBANLBAMVAAB-AADCAAASAACcAAAQAAA6AAAsAABE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0206
