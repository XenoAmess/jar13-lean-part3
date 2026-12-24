module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [384, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [129], [130], [72], [132], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98597, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100117, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨557440, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558869, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557068, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨3168, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3075, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5125, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨101577, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560329, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562185, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨9225, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨6336, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨10560, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨10250, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨58380, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨82208, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327692, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨91136, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49312, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨10444, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55299, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨55392, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨9388, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨54272, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨328064, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨55625, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨9504, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨61763, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨61449, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49347, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨3370, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨12672, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨49545, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨9322, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨58752, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2842, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨6150, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨52416, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨5420, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨59593, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5280, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨59500, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10345, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨52556, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨49452, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨6476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨3401, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨327849, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4752, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12457, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨5513, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨98473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85312, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8761, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92256, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110592, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6245, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨786816, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1685, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨9605, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨104553, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82309, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107680, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88172, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107525, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2710, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨10630, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨103530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨92163, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5222, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨104458, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82243, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88451, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87424, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59779, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5315, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨339968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨94368, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94403, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6307, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨85002, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52230, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨108736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87052, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2611, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108550, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨338112, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92357, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103712, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3269, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨55594, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨557382, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9539, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨88234, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6538, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨107622, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58694, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨566374, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59686, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨98506, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61728, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨12614, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨94310, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786634, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12490, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101670, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566277, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82026, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101701, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10531, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨108645, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87242, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92326, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨561754, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨569344, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8794, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨61546, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨85382, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87366, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82092, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103747, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12581, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨58570, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨4661, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨94213, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52618, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨101546, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104739, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨334144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88389, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AecPALpRAEcbAAFZAABYACDFAA2fAAJhAAAIAALHAAAoAAfBAAOVAACYAAWDAARLAAAGAATNAAAEAAVXAACoAAAcAAYLAAAGAAadAABkAAeNAAdXAAAuAADGAAEEAArDAAqdAAjNAAAEAAlXAACoAAnLAAA8AApVAABeAAAcAACKAA1dAAuVAABeAAwLAAA8AA0NAAzXAAAuAAAeAAACAACKAA4HAAAoABUVAA7BAACYABDXAA-NAAAuABADAACoABCLAABOAAACABNhABGLAABOABIdAAA6ABMDABLNAAAEAABCAABAABTDABQLAABOABSNAAAEAACaAACyABsBABhXABYDAACoABaNAAAuABcLAAAGABghABfdAACcAABGAACqABjLAAAGABrNABmDAAAEABqhABpdAACcAABGAACyAAAcAB4XAB3hABwNAAAuAByDAACoAB2LAB1dAAA2AABGAAACAACkACCDACBhAB8NAAAEACALAB_dAAA2AABGAAAcAACkAAAeADLfACGhAAAIACqVACXHACKBAAAqACMLAABOACSDACPNAAAaACRXAAAyAACSACWXACVNAAAuAAACAABiACZLAABOACbdAABeACjNACiBACfDAADgAChXAAAuAABiAACKACpBACoXACnDAAAeAAEEAACgAACKADKBAC5HACuLAAB6AC0DACxNAAAaACzXAAAyAAAcAC4NAC3XAAAuAABiAACwADJdADCDAC9LAAA8AC_NAABUADBXAAC6AAAcADELAAA8ADINADHXAAAuAABiAACwAADMAAAgADvHADcBADPLAAB6ADRVAAAqADXDADUNAAAaADWXAAAyAAAcADbNADaXAAAuAABiAACwADmDADfNAAAaADlVADiLAABOADkXAAAyAACSAAAgADuXADpNAAAuADtLADsVAABOAAAgAAACAABiAEbhAEGVADzdAAA6AD9XAD2NAAAuAD4LAABOAD8BAD7DAAAeAADsAABkAD_LAABOAEFBAEENAEDDAADgAABiAABCAABkAEaBAERXAEKNAAAuAEQdAENLAAA2AEPDAACuAACwAABGAEZdAEULAAA2AEYNAEXDAAC0AABiAAAcAABGAAAgAAAAAHoHAFzhAEgfAAAIAEiFAAAoAFKZAE3BAEmLAAB6AEoVAACCAEwNAErDAAAaAEtXAAAsAEvdAACKAADIAE2XAEzDAADkAE1dAACKAADsAAAcAFJdAE6VAAC4AFCDAE9NAAAaAE_XAADkAFBLAAA2AAAcAFELAAA2AFINAFHXAAAsAAAeAAACAABkAFiBAFNLAAB6AFZDAFQNAAAaAFWXAFTVAAAeAFVdAACKAABGAFYdAACKAABCAFbdAACKAFhVAFgNAFfXAAB4AABiAADsAABGAFyVAFxdAFmLAAA2AFsDAFpNAAAaAFrXAADGAACSAFwXAFvNAACGAAACAABiAABkAAAgAG5ZAF2FAAAoAGSVAF5BAACCAGBXAF8DAADkAF-LAABsAGANAAAsAAACAGLfAGELAABsAGGdAABGAGKDAGJNAAAaAACOAACuAGRDAGONAAAaAGQLAABsAAEKAADSAGofAGndAGeXAGXDAADkAGZNAAAsAGbBAABaAGdLAAA8AAACAGgBAABaAGmDAGjNAAAaAGlLAAA8AAAcAAAeAAA6AG4BAGxDAGsXAADkAGuNAAAaAGwLAAB6AAAcAGzLAAB6AG3NAG2XAAAsAADSAADmAACiAHnfAG8FAAAoAHSBAG_dAABaAHJDAHCNAAAaAHELAAB6AHIXAHHVAAAeAAA6AACOAHLLAAB6AHRNAHQVAHPXAAB4AABiAAA6AAD6AHmdAHdDAHcVAHXXAAEoAHZLAAA8AHbNAAAaAACSAAAgAHfLAAA8AHlVAHkXAHjNAABmAAACAABiAAAgAAEmAACQAJqhAHrfAAAIAI7ZAIWVAIBXAHwNAAAsAH4FAHzBAAAgAH1DAABiAH3LAABsAAACAH6LAABsAH8dAAC4AIABAH_DAAAeAADsAABkAIDLAABsAINBAIGFAAAgAIMDAIJNAAC8AILdAAC4AABuAAAyAIVNAIUDAIRFAAAEAITdAAC4AABkAAAyAABwAI6BAIlFAIaLAAAGAIgNAIdXAAAsAIfDAAAEAAAyAIkDAIjXAABiAAAcAABcAIxXAIoNAAAsAIsDAIrdAAC2AAA0AIwLAIvdAAA2AAA0AABcAI5DAI4dAI1LAAA2AI3NAAC0AAAcAAA0AAAyAAAqAJpFAJSBAI_dAACcAJJDAJIVAJDXAAAeAJFNAAAEAJHLAAAGAABCAABGAJLLAAAGAJRNAJQVAJPXAADaAAAyAABGAAEWAJoVAJdDAJcdAJXXAAEYAJZLAAA2AJbNAAAEAABwAABSAJnXAJiNAJhdAACGAABSAJmLAJldAAA2AABSAAACAAAyAAAqAAAwAK0ZAKPFAJ8BAJvVAAAgAJxLAAAGAJ3DAJ0NAAAEAJ2XAABiAAAcAJ7NAJ6XAAAsAAAyAABcAKGDAKFVAKALAABsAKCXAABiAKENAAAEAABwAAAqAKOVAKJLAABsAKNNAKMXAAAsAAAyAAACAAAqAKzfAKidAKTVAABGAKVLAAA8AKhBAKcNAKZXAAAsAKbDAABUAAAyAKgDAKfXAABAAAAcAABcAAAqAKyVAKlLAABsAKxBAKsNAKpDAAC8AKrXAAAsAAAyAKwDAKvXAAAeAACOAAEEAACKAAA6AAAAALofALnFALQBALFDAK6NAAAEAK8LAAAGALCVAK_XAAAeALBdAABkAACOALEdAABkAAA6ALHdAABkALPVALKLAAAGALONALNXAADaAAAyAAEEAAA6ALcDALbdALUNAAAEALWLAAA8ALaXALZVAADIAAAqAABwAACKALmdALfLAAA8ALlNALkXALjVAABmAAAqAAAyAAACAACKAAAwAACQAU3LAPYNAM5XALuZAAAsAMQbALxVAAAcAMBBAL0HAABwAL2FAAAGAL8hAL5fAADKAL7dAACOAABGAMAfAL_dAAA8AADMAAAAAMPFAMEHAAA-AMKfAMHhAADKAMJdAAA8AACKAMOhAMNdAACOAABGAACkAAAgAMSVAAAcAMmfAMdFAMWBAAAGAMcHAMZhAAAAAMbdAAA8AAA6AAAqAMlBAMkHAMhhAACEAMjdAAA8AAA6AAAwAAAgAMwFAMpBAAAGAMvHAMuhAMtdAAEcAABGAACQAAAqAM4BAM3HAM2hAM1dAACKAABGAACQAAAwAAAgAOJDAM8BAAACAM-FAAAEANiHANPZANCbAAD-ANEVAABsANKfANHdAAA8ANJhAAD0AAA6ANOhANNdAAEEAABkAACiANZfANYVANTbAABcANVhAAD0ANXdAAA8AAEmAAAgANhVANcbAABcANghANfdAAEEAABkAACQAAAgAN2fANtZANmVAABsANsbANphAACQANrdAAA8AACKAAAqAN1bAN0VANxhAACeANzdAAA8AACKAAAgAAAwAOAVAN5ZAABsAN_bAN-hAN9dAAA6AABkAAAAAAAwAOIZAOHbAOGhAOFdAADAAABkAAAAAAAqAAAgAOvZAOMVAABsAOebAOdBAOQHAACAAOSFAAAGAOYfAOVhAACQAOXdAAA8AADGAOchAObdAADAAADIAAAAAAAeAOuBAOtHAOiFAAAGAOohAOldAACKAOnfAACEAADIAOsdAOrfAAA8AADSAAA6AAAyAAAeAPXFAPGHAOzBAAAGAO9fAO2hAAAAAO8VAO5bAABEAO7dAAA8AACuAAAeAPFVAPAbAABEAPEhAPDdAAEcAABAAACQAAAeAPIBAAAGAPWbAPVVAPQdAPNfAAA8APPhAAA6AACyAPUfAPThAACeAACKAABAAAAeAAAyAABiARCZAPbVAABsAQZbAP2HAPfBAACAAPnhAPiFAAAwAPkfAACQAPmdAADAAABkAPpFAAAwAPxfAPsdAAA8APwDAPvXAAAyAACGAAC0AP1DAP0XAAAyAAEGAAAMAQIhAP5fAACQAQHDAQAFAP9XAABiAP_BAAAGAAB4AQCdAADAAQGXAQFBAADEAABkAAByAAAaAQYDAQPFAQMBAAAGAQOXAABiAAB4AQXfAQSdAAA8AQWXAQVBAADEAACKAACGAAAAAAAaAQtBAQsXAQdDAADEAQfFAAAGAQrHAQmfAQjhAACEAQldAAA8AAA6AQqhAQpdAACKAADoAAAMAAAaAAAuARBDARAXAQxFAABiAQ5fAQ4HAQ1dAAA8AQ3hAACyAAA6AAAqAQ_HAQ-hAQ9dAADiAABkAACiAAAqAAAuAADgASyFAR3fARgHARHhAAAAARVbARKVAABEARMBAAAGARSXARPDAAAyARRdAAA8AAC0ARUdAAA8AACGARfXARYBAAAGARadAAA8AReDARdVAABKAAA6AAC0AAAuARiBAAAGAR2DARtXARmVAABKARsbARpdAAA8ARrhAADSAACKAAAqAR1VAR0bARxhAACeARzdAAA8AACKAAAuAAB4AAAaASbbASGHAR7VAABEAR_hAR-dAAEcAABGASFXASCBAAAGASEDAAAyAAEeAACMASIBAAAGASSVASNXASMDAABKAAAaASRhASQdAAA6AABMAACMASaXASZDASYdASXhAAEOAACkAABGAAAaAAB4ASxhASoHASfBAAAGAShdAAEcASnDASmXASlVAABKAABGAAAuAABQASqBAAAGASwDASvVASuXAABKAAAuAAAqAAAaAACQAT8fATlbATSHATFBAS4hAACEATAXAS7DAAAyAS9VAAAqAS_dAAA8AAEaATCVAAAqATEdAAA8AACGATRVATIhAACeATOXATLDAAAyATNdAAA8AAC0ATQdAAA8AAEyAAAgATkXATbhATWVAACeATaBATZDAADQAAAaAAAgATddAAA8ATjVATiBAThDAAAeAAAaAACKAADMAAB2AT7HATwhATpBAACEATvDATuVATtXAAEqAAAuAAAgAAD4ATydAAA8AT6XAT5VAT4BAT3DAAAeAAD4AAEmAAA6AAAuAAAwAUuhAUbHAUOBAUFbAUCVAAAqAUEdAACKAABGAUNDAUMXAUJVAAAeAULdAACKAABGAAAuAAD4AUaVAUTbAUSdAAA6AABkAUZDAUYXAUXdAADGAABkAAAuAAD4AAAgAUtbAUsXAUlVAUkDAUhBAAAeAUjdAAA6AABkAAAaAUrBAUqDAUpdAACuAABGAAAaAAAgAAB2AAAwAU2bAU1HAU0XAUzDAAAyAAAMAACMAAAAAACQAazNAZCbAXPHAWGhAVPZAU-fAACQAVAFAAAwAVCDAAD-AVEXAAAsAVKBAVHVAAAqAVJdAACKAADIAVOVAVNdAAA6AABkAAAeAVlXAVSFAAA-AVcBAVVVAAAqAVXDAAAyAVZdAACKAVbfAADKAABGAVkVAVfDAAAyAVhdAAA6AVjfAADKAABkAAAgAV1FAVofAAAAAVqDAAAEAVwBAVtVAAAqAVvdAACKAABGAV0VAVzdAAA6AABAAAAeAWFDAV-BAV5VAAAqAV7dAACKAV9fAAD0AABGAWEVAWBdAAA6AWDfAAD0AABkAAAgAABiAWcZAWJDAAD-AWLFAAAwAWVfAWUdAWPVAABGAWRXAAAsAWTBAABSAAAeAAA2AWbBAWYVAAAqAWaXAAAsAAEAAAAKAWyFAWfDAAAEAWpVAWiBAAAqAWkXAAA-AWofAWndAAA0AAA2AAEuAWxfAWsXAAA-AWwBAWvdAABkAAA2AAAeAADYAXABAW1VAAAqAW_fAW6DAW5dAABUAAA2AW-XAW9dAABqAAA2AABiAADYAXOfAXHDAXGVAXFdAAEiAAA2AAAgAXNXAXMVAXLdAABmAAA2AAAgAABiAAAKAYPhAXkXAXTZAAAsAXjBAXcFAXXVAADaAXZdAADWAXbfAADKAABGAXiVAXffAADKAXhdAAA6AAB0AABoAAB6AX4ZAX3BAXuVAXpfAACQAXrFAAAgAXtdAAA6AAB0AX2DAXxfAACQAXzFAAAEAX1dAADCAAB0AABWAAB6AYKVAYJBAYCFAX9fAACiAX_DAAAEAYBdAAA6AADcAYIDAYFfAADwAYHdAAA6AAB0AABiAAB6AYODAYNFAAAEAABoAABWAYpFAYoBAYdVAYUDAAAEAYWXAADaAYYZAAAgAYcfAYbdAABkAAA2AACyAYfDAAAEAYnXAYiZAAAsAYmdAYlfAABkAADYAAA2AABWAAB6AZBfAY2ZAY1dAYuXAAAsAYwVAABGAY0DAYzBAABUAAB6AABWAAA2AZAVAY_BAY-dAY7DAABUAY9XAABmAABiAAA2AAB6AABoAAAAAayVAZrZAZYBAZHDAAC8AZJXAAAsAZLFAAAgAZXHAZSfAZPdAABGAZRhAACkAAA2AZWdAZVhAACKAADSAADyAAAyAZaXAAAsAZqDAZpHAZeFAAAEAZkfAZhdAABGAZjhAAD0AAA2AZodAZnhAAEMAAAKAABkAAB6AAEIAaZFAaEfAZ5BAZwXAADaAZyDAAAEAZ4HAZ1hAAAAAZ3dAABkAAA2AAAyAaDHAZ8hAAAAAZ-DAAAEAaCXAaBdAABmAAA2AAEIAAB6AaGDAAAEAaQXAaPhAaKBAADaAaOHAaNdAAEsAAD2AAB6AACQAaYBAaXhAaWHAaVdAACKAAD2AAAyAACQAAEIAaxBAaqfAapHAaiXAafhAAAiAahdAABmAAA2AaoDAalhAAD0AandAABUAAA2AABiAAAwAawHAavhAaudAACKAAD2AACQAAAwAAEgAABOAdPXAcGDAbhbAa4HAAAyAbKFAbJBAa8VAAAeAa-ZAABiAbEdAbBfAABkAbDhAACuAADYAbIfAbHhAADSAAA2AABGAAB6AbWhAbVBAbOVAAAeAbUZAbRfAACQAbTdAACuAAB0AABoAAB6AbgfAbfBAbaVAAAeAbeZAbddAABAAAA2AABoAAB6AAAAAcFVAb0ZAblBAAAeAbnFAABiAbzHAbudAbrfAABGAbthAADGAAAKAbyfAbxhAACyAAA2AABkAAB6Ab2BAAAeAcEFAcDHAb-fAb7hAAAAAb9dAADIAAA2AcChAcBdAADGAAD2AACQAAB6AAEgAABOAdOHActFAcsBAcZVAcMZAAAgAcObAAAqAcUfAcRhAAAAAcTdAABkAAA2AcYhAcXdAACKAAD2AACQAcjhAcibAcdZAAAwAcffAAAAAchdAACKAABGAABOAcrbAcmZAAAwAcqfAcpdAABkAAA2AADYAABOAAACAdNBAc-bAc5fAc2ZAczhAACQAc1dAABSAAA2Ac4VAAAqAACwAc9hAc8dAACKAADsAAAMAdMZAdLVAdGfAdDdAABGAdFhAACkAAA2AdKdAdJhAACKAAAMAADsAABOAAD4AAACAAAaAebbAd2ZAd1VAdiBAdVHAAAqAdXFAAAgAddfAdahAACQAdcdAABGAAA2AdhhAdgdAAA6AAB0AAAAAdshAdrHAdmFAAAwAdofAACQAdqdAAA6AABkAAB6Ad0HAdvFAAAwAdzfAdydAABGAAA2AAAKAAB6AAAcAeaVAeHBAd6HAAAqAeGFAeBfAd-hAACiAeAdAABkAAA2AeFhAeEdAAA6AABCAACMAAB2AeRhAeQFAePHAeMfAAAAAeOdAAA6AABCAAB6AACSAeZfAeYHAeXFAeWdAAA0AAA2AACSAAB6AACMAAAcAAAuAxQRAoDLAiINAftXAeibAAAuAfIZAelVAAAcAe5BAewhAepfAACMAerHAAB6AetFAACSAevdAAA2AAA0AeyFAACSAe0HAAB6Ae4fAe3dAABCAAA6AAAAAfHHAe8FAAB2AfCfAe_hAACMAfBdAABCAAA6AfGhAfFdAAA2AABkAACiAAAqAfKVAAAcAfeBAfVhAfOHAAB6AfUFAfRfAAAKAfTdAAA2AABGAAAwAfXHAAB6AfdFAfcfAfbdAABkAAA6AACQAAAwAfsHAfrFAfmfAfjhAAAAAfldAAB0AAA6AfqhAfpdAAA2AABGAACQAAAgAAAqAg3DAfwHAAAaAgSFAfzBAAACAgDbAf2ZAAD4Af4VAABOAf-fAf7dAADsAf9hAAAMAACKAgCdAgBhAAA2AACkAABGAgJfAgGhAAAMAgIdAADsAACKAgNZAgMVAACwAAAqAgRhAgQdAAA2AABSAACQAgUBAAACAgoVAgfhAgYbAABOAgeZAgbfAADYAgddAAA2AABkAAAwAghbAABOAgnZAgmfAgldAABGAACKAAAAAAAwAg2ZAg1bAgwfAgthAACQAgvdAAD2AACKAg0hAgzdAAA2AABkAAAAAAAqAAAgAhdbAg6VAABOAhMZAhLBAg-FAAEgAhAHAAB6AhGfAhDhAACQAhFdAAD2AADGAhKhAhJdAAA2AADIAAAAAAAeAhcBAhbFAhQHAAB6AhWdAhTfAABkAhVhAAA2AACyAhafAhZhAAAKAADGAABGAABiAAAeAiHHAh2FAhrhAhifAAAAAhkBAAB6AhqVAhnZAABoAhpdAAA2AABAAAAeAhtBAAB6Ah1VAhwZAABoAh0fAhzdAAB0AACuAACQAAAeAh4BAAB6AiGVAiFZAiAdAh9fAABGAh_hAAA2AADSAiEfAiDhAADYAACuAABkAABiAAAeAAAyAj6bAiLVAABOAjTZAimFAiPBAAEgAiXfAiSHAAAwAiUhAACQAiWdAAD2AACKAiZHAAAwAihXAicDAABiAighAifdAAA2AABUAAD0AilhAikdAAA2AABmAAAiAi8fAi7DAiyXAirBAAEIAithAACQAivHAAAyAixdAAD2AACKAi0hAACQAi6BAi3HAAB6Ai5dAAD2AAEsAADaAAAEAjIBAi_HAAB6AjHhAjGDAjDXAAEIAjFdAAA2AABmAAAEAAAAAjSXAjRDAjMHAAAyAjQhAjPdAAA2AABkAAAAAAAEAADaAjnBAjmXAjXDAAEIAjZHAAB6AjlFAjgfAjddAABkAjfhAAAKAAEMAjkdAjjhAAA2AAD0AABGAAAEAAAsAj5DAj4XAj3FAjsHAAAyAjyfAjvdAADyAjxhAADSAACKAj2dAj1hAAA2AACkAABGAAAgAAAsAAC8AluHAkvhAkWFAj_fAAAAAkLZAkCVAABoAkEBAAB6AkGdAAA2AkKDAkJXAABiAABmAABUAkNdAAA2AkVXAkUVAkRDAABWAkTBAAB6AABUAABGAAAsAkYBAAB6AkkVAkjDAkcXAABWAkiZAkfdAAA2AkhfAADYAABkAAAsAAAEAkuDAktXAksZAkpfAACyAkrdAAA2AABkAAAgAADaAAAEAlbXAlIZAk3VAk0DAABWAk2FAABoAAAEAk5BAAB6AlBFAk8DAABiAlAfAk_dAAB0AAA6AADwAlHfAlGDAlFdAADcAAA6AAAEAACiAlKBAAB6AlUVAlNDAABWAlTfAlSFAlRdAAB0AADCAAAEAACQAlafAlZFAlYdAAB0AAA6AAAgAACQAltZAleBAAB6AlmFAlhVAABoAllfAlkdAAB0AAA6AADKAlsVAlrdAlqfAABGAADKAADWAADaAAAsAm4hAmjZAmOFAmBBAl0fAAAKAl8DAl3XAABiAl5VAAAgAl7dAAA2AABmAl-VAAAgAmAdAAA2AAEiAmNVAmEfAADYAmKDAmHXAABiAmJdAAA2AABqAmMdAAA2AABUAAAqAmiDAmZVAmSfAADYAmYXAmVBAAAeAmXdAAA2AABkAAA-AmhBAmgXAmdfAAEuAmfdAAA2AAA0AAA-AAAqAAAEAm3DAm2FAmtfAmoBAAAKAmsVAmrXAAEAAAAsAAAqAmvdAAA2Am1VAm0XAmzBAAAeAABSAAAsAABGAAAwAAD-AnwZAnbXAnMFAm9DAABiAnFBAnAVAAAgAnEdAnDfAABkAAD0AAA6AnLVAnKdAnJfAABGAAD0AACKAAAqAnafAnZDAnUBAnRVAAAeAnTdAABAAAA6AnYVAnXdAABGAACKAAAqAAAEAAAAAnvFAnmBAnfVAAAgAnlDAnkdAnjfAABkAADKAAA6AAAyAnuVAntDAnsdAnrfAABGAADKAACKAAAyAAAqAAA-AoCfAoBFAoADAn_XAn6BAn3VAAAeAn5dAABkAAA6An-VAn9dAADIAACKAAAqAAAsAAD-AAAwAACQAtjNAr6ZAqLFApCfAoRhAoKbAACQAoMHAAAAAoOXAACMAoQDAAAMAAAyAolHAoUbAAAwAoWXAAB2AoeVAoZBAAAgAobDAAAaAoddAABGAACuAogDAAAaAokBAojdAABkAAA6AAAeAozBAooVAAAgAowbAorDAAD4AotXAAAuAovdAABkAADGAoydAABkAAA6Ao9bAo2DAAD4Ao4XAAAuAo8VAo7dAABGAACKAAAeApBVApAdAABGAACKAAAqApabApFHAAAwApRhApQdApJXAAAuApLVAAA6ApNBAAEmApPDAAD4AAAeAAA8ApZBApUDAAD4ApWVAAAgApYXAAAuAAEqAACEApuHApdXAAB2ApnhApmdAphVAADMApjBAACKAplDAAAaAAAeAAA8AptVApqBAAAgApsDAAAaAADQAACeAp8BApxVAAAgAp7hAp2XAp1dAAEyAAA8Ap6DAp5dAAC0AAA8AAAyAACeAqKhAqDXAqCVAqBdAACGAAA8AAAqAqJDAqIVAqHdAAEaAAA8AAAqAAAyAACEArHfAqkbAqPhAACQAqZHAqYBAqTDAAAaAqVVAAAqAqXXAAAuAABKAAAGAqjBAqidAqdDAABQAqfXAAAuAqhVAABGAABKAAEcAAAGAq6HAq5BAqwVAqpXAAB4AqrDAAAaAqtdAABGAqvhAACkAAEOAq2XAqzhAACMAq1dAABMAAA6Aq4DAAAaAABKAAAGArGVArDhAq-XAACMArCBArBDAAEeAAAyAAAGArFdAABGAAEcAABEArfHAreBArLDAAAaArVXArOVAAB4ArQbAAAuArUhArTdAACKAAA8AACeArdVArYbAAAqArcdArbhAACKAADSAAA8AABKAAAGAr5hArsbArjXAAAuArrBArqdArnDAAC0ArpVAAA6AABKAAA8AAAGAr4VAr3BAryXArxdAACGAAA8Ar2DAr1dAAC0AAA8AAAyAAAGAABEAAAAAtiVAslbAsSBAr_DAADgAsBXAAAuAsRFAsKfAsFHAAAqAsHhAACiAsJdAABkAADiAsMHAAAqAsQdAsPhAAA6AACyAAA8AABiAsUXAAAuAskDAsjFAsYHAAAaAsefAsbhAAAMAsddAADoAACKAsihAshdAAA6AAA8AACEAAAGAADEAtJHAs4hAspDAAAaAszFAssfAAAAAsydAsvXAACGAsxBAACKAADEAAA8As3BAs2XAAB4AABiAAAGAtIfAs7DAAAaAtDFAtCdAs_XAAByAtBBAABkAADEAADAAtHXAtGBAAB4AAAGAABiAACQAthBAtahAtZFAtSfAtPDAAAMAtRXAAEGAAAyAtYdAtVDAAC0AtXXAACGAAAyAAA8AAAwAtgFAtffAtedAABkAADAAACQAAAwAACAAABsAwDXAu0DAuPZAtoFAABiAt6HAt5BAtsbAAAyAtuVAAAeAt0dAtxfAABAAtzhAACKAACeAt4fAt3hAACyAAA6AAA8AAAGAuOBAuFfAt-VAAAeAuEbAuBhAACQAuDdAABAAAEcAABEAuNhAuIVAAAeAuMbAuLdAACuAAA8AABEAAAAAAAGAuzVAuibAuTBAAAeAuVHAAAyAuhFAuchAuZdAAA6AubfAADSAAA8AugdAuffAADIAACEAACKAAAGAukBAAAeAuyHAuxFAusfAuphAAAAAurdAADIAADAAuwhAuvdAADGAAA8AACQAAAGAACAAABsAwCBAwBFAveHAvLfAvCVAu7ZAAAgAu9bAAAqAu_hAAAAAvBdAABkAADAAvKZAvFbAAAwAvHhAAAAAvJdAABkAAA6AABsAvVZAvObAAAwAvQVAAAgAvUhAvTdAACKAAA8AACeAvdVAvYbAAAqAvchAvbdAACKAAA8AACQAABsAvyZAvpfAviVAAAgAvobAvlhAACQAvndAABkAAEEAABcAvrVAAAgAvxbAvwhAvvdAAEmAAA8AAD0AABcAwAbAv_VAv6fAv3hAACiAv5dAABkAAEEAv-dAv9hAAA6AAD0AAA8AABsAAD-AAAEAAACAxPZAwubAwtVAwafAwRFAwKBAAAgAwMHAAAwAwOhAACQAwQdAABGAACKAwZBAwUHAAAqAwWhAACQAwYdAABGAAEcAAAGAwkFAwdBAAAgAwfHAAAwAwjhAwidAAA6AAA8AACEAwsBAwnHAAAqAwrhAwqdAAA6AAA8AAAAAAAGAAAcAxOVAw_BAwyFAAAgAw-HAw5fAw2hAACkAw4dAABGAACOAw9hAw8dAACKAAA8AADKAAA-AxNHAxMFAxHhAxEfAAAAAxGdAADMAAA8AxLfAxKdAABGAACOAADKAAAGAABwAAAcAAAsA4ebA1THAzShAyJZAxWfAACQAxYFAAAwAxwBAxlDAxcdAACKAxkLAxfNAAACAxhXAAAyAxjVAAAqAABmAAA8AxndAACKAxvNAxuLAxrXAABwAxtVAAAqAADIAAA8AAAEAx8DAx7dAx0VAAA6Ax6LAx3NAAEEAx5XAAAyAADaAAAGAABkAyINAyHLAyCVAyBdAAA6AABkAyGXAyFdAACOAABkAAAeAAAGAAAEAyvFAyMfAAAAAyedAyPVAAA6AydLAySBAACKAyYNAyVDAAEEAyXXAACOAAAeAycDAybXAAAyAAAsAAC8AABsAyuVAytLAyiBAAAqAyoNAylDAABcAynXAAAcAABAAysXAyrDAAAyAABUAAAsAAA8AABGAzDBAy6DAyzVAAAqAy5LAy2NAAACAy4XAAAyAAAsAABsAy8VAAAqAzCLAzBXAzANAABwAAAEAABiAABsAzRVAzQLAzLDAzINAABcAzKXAAAyAAAsAzPNAzOXAAAcAABiAAAEAAAGAAAgA1SfA0DZAzWFAAAwAzuBAzZVAAAqAzlDAzcXAAAyAziNAzfLAAACAzhdAABSAAA2AzkdAABSAACGAzndAABSAztXAzsLAzrNAABwAAAEAAA2AAEYA0CdAz5DAz4LAzzNAAEWAz1VAABGAz3XAAAyAADaAAAGAz7VAABGA0BXA0ANAz_LAABCAAAGAAAEAAAeAACcA0pVA0GBAAAqA0cFA0RXA0KDAAAyA0MdAAA0A0QLA0PNAAAcAAC0AAA2A0bNA0YDA0VLAABcA0XdAAA0AAA2A0adAAA0AAC2AAAsA0oLA0jNA0gDAABcA0iXAAAcAABiA0nXA0mDAAAyAAAEAAAsAAAGA0_XA0-LA01BA0uNAABwA0wDAAAyA00FA0zdAABkAAC4AAAEA09FA04DAAAyA08NA07dAABuAAC4AAC8AAAgAABsA1RNA1KFA1JLA1IdA1FBAABkA1HDAADsAAAeAAC4AABsA1QBA1PDA1OLAAACAABsAABiAAAgAAAsAAAIA3JhA2EZA1XfAACQA2DFA1uBA1bdAAEmA1lDA1kLA1fVAAAgA1hXAABiA1jNAAACAABmAAA8A1nVAAAgA1tXA1sLA1rNAACSAAAaAAA8AAEoA2CdA15DA14LA1zNAAD6A11VAAA6A13XAABiAAB4AAB6A2BNA2ALA19XAACOA1_VAAA6AAAeAAB6AAAaAABaAAAoA3IFA2tVA2YfA2JBAACiA2RDA2QLA2NNAADmA2PXAADSAAAsAAB6A2XXA2WNA2VLAAAcAAB6AAAaAADkA2adAAA6A2kXA2jBA2eDAAAeA2iNA2hLAAAcAAA8AAAaAABaA2sDA2rNA2qBA2pLAAACAAA8AABaAAAsAADkA3HBA3AXA23fA2yDAADSA22NA21LAAEKAABsAAAaA2_LA2-dA27DAACuA29NAACOAAAaAABGAABsA3GDA3FLA3ENAAACAAAsAABsAADkAACCAAAoA4dfA4cFA31ZA3eBA3PVAAAgA3RdAABkA3dLA3YDA3VXAABiA3XNAAACAACGA3cNA3bXAACSAADGAAAaAAA2A30LA3pDA3odA3jVAABGA3lNAADsA3nXAABiAAB4AACKA3zNA3uXA3tdAABCAACKA3yVA3xdAABGAACKAAAeAAAaAAB6A4JBA34dAABkA4IVA4BDA4ALA39NAAACA3_XAAAeAAAsAAA2A4HNA4GXA4FLAAAcAAA2AADkAAAaAAC4A4bLA4aVA4TNA4OXAAAcA4SDA4RdAADsAACKAADkA4ZDA4YXA4XdAADIAACKAAAsAAAaAACCAAB6AAAoAAAIA82ZA65FA5yfA5PHA4khAAAAA46VA4nBAAAgA4xXA4qdAABGA4wLA4tNAAAcA4vDAABiAAC0AAA2A45NA40dAABGA44LA43DAACwAACuAAA2AAAuA5OdA5FXA5ELA4_BAABkA5BNAABCA5DDAABiAADgAABOA5NNA5MLA5JBAABkA5LDAADsAAAeAABOAAAuAAA6A5jBA5aDA5TXAABiA5ZNA5WLAAACA5YVAAAgAABOAAAuA5iNA5dVAAAgA5hLA5gXAACSAAAyAABOAAAaA5xLA5wVA5rDA5oNAACwA5qXAABiAAAuA5vNA5uXAAAcAAAyAAAaAAAqAAB6A64hA6VVA52BAAAgA6IHA55dAADMA6BDA6ALA59NAACwA5_XAABiAAAuAAA8A6HLA6GNA6FXAAAcAAC6AABUAAA8A6ULA6PDA6MNAACwA6OXAABiAAAuA6TNA6SXAAAcAAAyAAAaAAB6A6pHA6oLA6ndA6gNA6bBAACKA6dXAACgA6fDAAEEAAAeA6iBAACKA6mDA6lXAABiAAAuAADgAABeAABOA63BA62LA6xDA6uXAABiA6wNAAACAAAuA61NA60XAACSAAAyAAAaAABOAAAqAAAIA8HfA8GHA7rVA7UBA7JXA7ADAAAeA7ChAACkA7INA7FLAAAcA7HdAABGAAA2AAAEA7LhAACkA7TNA7SDA7PLAAACA7RdAABGAAA2AACoAAAuA7gXA7fLA7YNAAAcA7eDA7bhAACyA7ddAABGAACcAAAEAAAGA7qDA7pNA7oLA7lhAACqA7ndAABGAACcAAAGAAAuAACoA8FBA7-XA71hA7wDAACyA70LA7zNAACaAAAEAABOA79LA78dA75DAABAA77NAABCAAAEAAA6AABOA8ENA8DDA8CLAAACAABOAACoAAAuAACYAAAoA81hA80HA8hBA8WDA8NdAACKA8VVA8ULA8RNAAACA8TXAAAeAAAuAAA8AABeA8YdAACKA8gNA8fXA8eLA8dVAAAcAABeAAA8AACoAAAEA8zVA8sDA8rLA8qdA8nNAAEEA8pXAADGAAAuAABkAAAGA8yLA8xNA8wXAAAcAACoAAAEAAAGAACYAAAoAAAIAABY"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0204
