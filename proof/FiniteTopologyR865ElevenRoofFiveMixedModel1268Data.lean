module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1268

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1216, 1984, 1824, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 144, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [68], [40, 528, 544, 1040, 1056], [129], [132], [130], [513], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨204, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨25536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279488, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1292, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨7568, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨285584, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18576, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279402, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1386, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨6224, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨7482, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨26682, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98352, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28864, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28684, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6149, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨20492, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31497, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨793353, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7433, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1472, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨6345, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98473, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨104544, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1446, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨202755, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨6243, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨169984, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨198048, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨165264, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨196704, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨163920, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533440, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787392, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20672, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557200, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163996, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨655552, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409792, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344224, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨202800, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨590022, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344262, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655526, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409766, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨98458, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196780, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨202921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨98390, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557148, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨285603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18595, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793507, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7587, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨534691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311388, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793488, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589932, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344172, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557114, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6198, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨104454, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨655466, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589881, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655449, ⟨[(0,6), (4,6), (0,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196810, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197898, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨344121, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197945, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨222009, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123753, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99689, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨25450, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189193, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165129, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨28838, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279462, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20646, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787366, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409689, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536742, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25433, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1369, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨196691, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1429, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨28821, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279445, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110090, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨20629, ⟨[(0,6), (2,6), (0,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨116746, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536725, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787349, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29952, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283392, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163939, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨296457, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨295685, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328544, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨295779, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨11013, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339974, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨109408, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨11107, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨126304, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨191744, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217235, ⟨[(0,6), (1,6), (0,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11088, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨99674, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨109318, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨105738, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨11834, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨13930, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨329226, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨18490, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296506, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨295760, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨328454, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨98405, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨313344, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨182284, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344211, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394764, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296540, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨224515, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337923, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨222099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198035, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨302604, ⟨[(2,6), (4,6), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨301824, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨413696, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610400, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨207619, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨27909, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20586, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403461, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨26821, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184378, ⟨[(1,6), (4,6), (0,7), (1,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217098, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨820560, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11920, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨315472, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨918784, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787289, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673872, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨27984, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨577635, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨557219, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558435, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566115, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨591200, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598880, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨6300, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨346115, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨346160, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨348243, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13836, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨163894, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨403555, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104620, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨28761, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨192521, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨224560, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207664, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨215130, ⟨[(1,6), (4,6), (0,7), (2,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340064, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨190656, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394841, ⟨[(0,6), (4,6), (0,7), (2,7), (3,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨296592, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨403536, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨175808, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨394944, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨164041, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨11209, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403657, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨307205, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨337968, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨338006, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨19792, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177673, ⟨[(0,6), (4,6), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨923657, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536588, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340021, ⟨[(0,6), (2,6), (0,7), (1,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨400954, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨311493, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177722, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨165178, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨210442, ⟨[(1,6), (4,6), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨338021, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨177808, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202906, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨207770, ⟨[(1,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨338074, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329376, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨338089, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨853254, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨820485, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨175782, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110240, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨26716, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177827, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨165283, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨210592, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨184483, ⟨[(0,6), (1,6), (1,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394918, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨215205, ⟨[(0,6), (2,6), (1,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673797, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨409749, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222112, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25493, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655509, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104650, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨189328, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116896, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217248, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182438, ⟨[(1,6), (2,6), (1,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨192656, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208474, ⟨[(1,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨394858, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨307254, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨295836, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨307356, ⟨[(2,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307280, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨296645, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295881, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨307401, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨403510, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨14016, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BT4dAgvHANAZAAFFAAA2AFbjABUNAAJPAABkAALlAAFOAANnAAFgAATXAAQJAAAoAASfAABWAABsABPbAAuVAAXRAAD2AAdDAAaLAAFWAAchAAFeAAB2AAfTAAAMAAnBAAiJAAGSAAmLAAlfAAGUAABsAADYAAtLAAsfAArJAABeAAD0AAEGAADYABOTAAxRAAB6AA_DAA4BAA1JAAGSAA3fAAGUAABsAA-JAA7LAAFWAA9fAABeAAHcAADkABHBABCJAAGSABGLABFfAAGUAABsAABOABNLABMfABLJAABeAADkAAHcAABOAAAaABTfABSJAABeAACgAADsABWlAAFOADKBABZXAAA-ACtfABcnAACwACAPABvDABghAABQABiLAAAOABkbAAGUABqRABnVAADQABpJAAAGAAG0ABuTABtJAAAGAAG0AAEIABxbAAGUAB_LAB0hAABKAB6VAB3RAADQAB5JAAAGAAG2AB-TAB9JAAAGAAG2AAAWAAACACWRACDVAADQACFbAAGUACPhACIDAABQACOTACNJACMLAAAuAAACAACgAAAWACVJACULACTDAAAAAAB-AAB2AACgACsTAChDACahAABQACgLACdJAAAAACfbAAGUAACgAAB2ACrVACkbAAAMACqhACpJACoLAAAuAAACAACgAAB-AABEAABiACvnAAFgADJbAC2RACzVAAD2AC1TAAB6AAAaADEPAC5JAAAGAC_hAC-TAC9VAAAMAAFkAAEyADDDADCLAAAOAAAuAACOADITADHVAAAMAABEAABiAADsAEKRADNVAAD4ADrDADQhAAFeADefADTnAAFgADdJADWLAAFcADcTADZbAAB6ADbXAABWAAHMAAAaAAA8ADqLADpJADiXAAEuADobADlTAAB6ADnPAAAOAAISAADsAAA8AAE2AD7fADunAAFgAD6LAD5JADyhAAAuAD4TAD1bAAB6AD3XAABWAAFEAAAaAAA8AAACAEJhAD-nAAFgAEILAEHTAECbAAB6AEGXAEFJAAB8AAA8AADsAAAaAAACAABQAE6fAENnAAFgAEpPAEWhAEVJAESDAACIAEULAAAuAAACAAA8AEgLAEfJAEaDAAAOAEcXAAAiAEebAAIEAAFEAAA8AEoTAEnJAEkXAAAiAEmbAAIEAAHMAAA8AAEIAE5TAEyDAExJAEuLAAFcAEwhAAFeAAB2AAA8AE4LAE3JAE2hAAAuAAB-AAA8AAACAABiAFaTAFLDAE-hAAFeAFKLAFJJAFCXAAEuAFIbAFFVAAAMAFHPAAAOAABEAADsAAA8AAE2AFZhAFYLAFPPAAIAAFXVAFSbAAAMAFWJAFVXAAB8AADsAAA8AABEAAACAABQAAEGAKRNAFePAABkAIEBAFhXAAA-AG1RAFkVAAD4AGIlAFnfAACuAF3LAFqTAAD6AFwJAFthAADCAFvDAAAAAACGAF2nAFzhAAFQAF1DAAFWAACGAABsAGBJAF6TAAD6AF8bAAGSAGADAF_hAACsAAHgAAHeAGHnAGGDAGFhAACoAAAuAAGMAABsAGabAGLTAAB6AGTLAGSnAGPDAAFWAGRhAAFQAACGAAAaAGZnAGYDAGXhAACoAAHWAAHsAAAaAGknAGhLAGeDAAFWAGghAAFQAACGAGjfAACwAADsAG0TAGzfAGsDAGpLAAFWAGrhAABQAAB2AGyLAGxJAGwhAAAuAACGAACgAACCAADsAAAWAHfnAG4fAACwAHKhAG7LAAFQAG9DAACoAHJVAHETAHBbAAAMAHDlAAASAADsAHIbAHHJAAGSAAGMAAEUAABOAHWTAHRVAHObAAAMAHQlAAASAADsAHVLAHUDAAFWAACGAABYAHeDAHZLAAFWAHdbAHcJAAGSAAAuAAEUAACGAHnlAHifAACuAHmbAHlJAAGSAABsAAEgAIDVAHybAHvDAHsLAAFWAHuTAAAMAAEKAHxTAAAMAAEKAICfAH5DAH2LAAFWAH4hAABQAAB2AIBLAIATAH_JAH-hAAAuAACGAACgAAEKAACCAADsAAFqAJMRAInLAIIDAAFWAImfAIPXAIMlAAE4AIOhAABMAACGAIblAISTAAD6AIUJAAFoAIWVAAD4AIabAIZhAAGeAACGAAFmAIlbAIeVAAD2AIkhAIhnAAFQAIjJAAAuAAH4AACGAAFYAAEEAI_JAI-fAIrlAAFoAItXAAAoAIvVAAD4AI5DAI0TAIzbAAB6AAFYAI4nAI3hAACoAAHWAAAaAI9TAI8bAAB6AAFYAAHsAAEEAJLfAJKnAJDXAAFiAJFVAAD4AJJDAJIhAACoAAGWAAAAAAH4AAEEAKQfAJ3nAJQXAAFiAJohAJdlAJUDAACoAJWJAAFoAJcVAJZTAAASAJbLAAFQAAAAAADkAJfLAAFQAJhDAACoAJnTAJmVAJlbAAAMAAFYAABOAAEKAJ2DAJrLAAFWAJ1JAJulAAFoAJ0TAJzVAJybAAAMAAFYAABYAAEKAAGWAACGAJ7lAJ6JAAFoAAH4AKPVAKOTAKFLAKADAAFWAKEJAKDhAAAuAACGAAH4AKNJAKMDAKJXAAAoAKLbAAAMAAFYAACCAAH4AAEKAAFqAAEEALnBAKUXAAA-ALCfAKXlAACuAKZnAACwALBPAKsRAKnDAKeJAAAGAKmbAKhVAAD2AKjLAAAOAKlTAAB6AAAaAAGmAKrLAKqhAABKAACGAAACAK4hAKvJAAAGAK3TAK2VAKzDAABQAK1LAABKAAACAAFqAAEKALATAK_VAK-DAK9LAAAOAABcAACGAAFqAAEKAAByALmJALFPAAAGALlnALaVALNTALKlAAASALMbAAAMAADsALPRAAD4ALVhALSDAACoALULAAC4AAACALZDALYLAAAAAABcAACGALgLALdhAAC4ALfDAAAAAACGALkhALjDAACoAAACAABcAAByAABeAM_fAM-JAMVPALsXAAAiALulAABuAMEhALxnAABsAL7RAL6bAL1VAAD2AL3DAACIAL5LAAAuAAACAAFYAMDTAMCVAL_DAACIAMBLAAAuAAACAAFqAAEKAMUbAMNRAMIVAAD2AMMDAMLLAAAOAABcAACGAMPnAABsAMTVAMSTAAAMAAEKAAFqAAFYAM9nAMYXAAFiAMqDAMbhAACoAMnVAMiTAMfbAAAMAMhlAAASAAFYAMkRAAD4AMmLAACqAABcAMpLAACqAABcAM8LAMxRAMuVAAD4AMwhAAAuAACGAM5TAM4VAM1bAAAMAM3lAAASAAFYAABEAM7hAAAuAACGAAACAAByAAA8AAEEAWEXANDBAAA-APjfAOGJANHPAAAiANJnAAFiANLlAAE4ANlNANOjAABeANWRANVbANSVAAF0ANUTAAEeAAAaAAD-ANkVANjbANeDANbLAAAsANdhAADwAAB2ANgFAAHiANiTAAAMAAEKAAD-AAFqAOFbAOEjAN1RANuDANrLAAAsANthAADwAAB2ANwFAAE6AN0LANzhAAAuAAB-AAACAN9LAN4DAAAsAN8TAN7VAAAMAABEAABiAODhAOADAADwAOCFAAE6AAACAAB2AAByAABqAOIlAAE4AOKnAAFiAOqjAONFAAE6AOdbAOcNAORPAAGgAOXRAOUTAAEUAOWVAAEaAAAaAObTAOaVAAAMAADkAAD0AAA8AOpPAOkhAOhDAADwAOjLAAH-AAAAAOoLAOnDAAAOAAEQAAHAAADyAPSPAPLRAO6LAOvDAAAOAO5bAO2NAOzTAAAIAO1VAABEAAAaAO4hAAH-AADiAAD-APGFAO9NAAAEAPFbAPEDAPBTAAAKAPDVAAAcAAAaAAAAAAD-APKhAPJDAADwAAAAAAGWAPRTAPQVAPPbAAAMAAD-AAFqAAEKAPiFAPbRAPabAPXTAAAKAPZVAAAcAAAaAAD-APhVAPgTAPfbAAAMAAD-AAEKAAFqAAH4ATfJAREDAPnLAAEuAQXhAQCjAPrNAAGcAPtlAACsAPvnAACoAP7TAP4bAPzRAAC-AP1VAAAMAP3FAACGAAHcAP6FAACGAAGyAQBVAP-RAADAAQAPAAAiAABiAAAaAQElAACsAQWbAQHnAACoAQRRAQONAQLVAAF0AQNFAAHiAAEEAQQPAAAiAAByAQVVAQUTAAAMAAEKAAFqAAD-AQ7NAQaPAAAiAQejAQdnAAFuAAB2AQuRAQhVAAG4AQlbAQkFAAHiAAEEAQtTAQsFAQrlAQqnAAAYAAB2AAD-AAEEAAHoAQ6VAQ1TAQybAAAMAQ0lAAASAAD-AQ5bAQ4FAAHiAAEEAAB6AABYAQ9PAAAiARDjARCnARBFAABoAAE2AAB2AABcASiFARtNARIPAAAEARKbAAHiARSjARNnAABoARRLARQhAABcAABQAAF4ARiRARVVAAAcARbLARahARZlAACmAAD-AABQARhTARgnARflAAAYAAD-AAF4AAHkARsTARrlARoLARnhAACmAABQARqVAAASAAHmAAD-AAB6ARvPAAAiASLnARyjAABoASATAR5VAR2bAAAMAR4lAAASAAD-AR_RAR8bAAAKAR-lAAAYAAD-AABEASKLASFlASEhAAGGAABQASJRASIVAAAcAAGqAAEKAAEAAShLASgbASXVASQTAAAMASWhASTlAAGGASVRAAAcAABiAABQASblASahAAGGAABQASfRASeTAAAKAAAaAABEAABqAAF4ATejATJNASmPAAAiAS6RASzbASqVAAF0ASsTAAEeASyhASvLAABcASxnAAFuAAF4AABQAS1nAAFuAS5LAS4hAABcAABQAADcATClAS_LAS-hAABcAABQATBnAAFuAAF4ATEnAAFuATILATHhAABcAABQAAF4ATdLATchATNlAAGGATPPAAAiATbbATWRATTTAAGaATVVAAGYAAISATaTATZVAAAMAABEAAEGAAGyAABQAAACAAEEAVJFAUGjATjlAABmATlnAABoAUFPAToNAAAEAT4LATxRATsVAAAcATwTATvbAAAKAAIQAAAaAT3TAT0DAAAOAT2hAACKAABQAAEyAT-RAT9hAT8DAACGAAAAAAAuAUETAUDhAUCDAACGAAAAAAAuAAEyAABsAVINAUJPAAAEAUnVAUaLAUNRAAAcAUTTAUQlAAASAUSbAAAMAAD-AUZlAUWhAACmAUYDAAACAABQAAEKAUmnAUhTAUelAAASAUgbAAAMAAD-AUlDAUkhAACoAAAuAAAAAABsAVHRAU4TAUxLAUsDAAACAUwhAUvnAACkAABsAABQAU3nAU2DAU1hAACoAAAuAAAAAABsAVALAU_lAU8hAACmAU-DAAACAABQAAGkAVGhAVFDAVElAACsAAGkAAAAAAAuAABaAABeAWDNAWCjAVZPAVOlAAB0AVUhAVRLAABcAVTDAAC8AAAAAVYDAVXLAAAOAAAuAABQAWBnAVuDAVpVAVeRAAFwAVkTAVhlAAASAVjbAAAMAAGyAVmhAACoAVoLAAC2AAAuAVrhAACoAVtLAAC2AAAuAWALAV1RAVyVAAFwAV0hAABcAABQAV9TAV8VAV5bAAAMAV7lAAASAAGyAADkAV_hAABcAABQAAAAAABsAAEEAAA8AYolAXpFAWIjAABmAXKNAXJfAWMJAACeAWOPAAAEAWshAWhRAWaTAWTLAACmAWVVAAASAWXBAACuAWZDAACsAAAAAWcLAACmAWeBAACuAWgDAACsAAAAAWrVAWkTAAASAWmBAACuAWoDAACsAWqLAACmAAAAAAAeAW4VAWvTAAASAW3LAWyRAAAcAW0BAACuAW2DAAACAABSAAB8AXIRAXBTAW8BAACuAXALAW_DAAACAABSAAB8AXHLAXEBAACuAXGDAAACAABSAAB8AAAeAABWAXofAXPPAXOJAABuAAAoAXnnAXWTAXTVAAASAXVRAAAYAABEAXYBAACuAXghAXbDAACoAXfJAXeLAAAuAABUAAAoAXmJAXlLAXkDAACqAABSAABcAAAoAAByAABWAYnBAXsfAACuAYAJAX3hAXwLAADCAX2jAXzNAADaAX1DAACsAAACAABWAX_jAX6NAADaAX-LAX9DAAAAAAC0AABMAABWAYmjAYlNAYEPAAB0AYknAYVVAYITAAASAYKRAAFqAYQDAYNhAACoAYPLAAC2AAAuAYUhAYTLAABcAACyAAC0AYbDAYYhAACoAYaLAAC2AAAuAYjLAYiRAYfTAAEKAYhhAABcAAC0AAAeAACyAABsAAAoAABWAAA0AgKbAcbRAZyFAY_jAYunAABoAY6PAYxNAAAEAY5JAY0BAAAGAY2VAAAcAY4TAAAKAAAaAAAoAY8VAAAcAY-TAAAKAAAaAZZNAZCTAAAKAZEVAAAcAZYfAZXnAZIJAACQAZQhAZLLAACkAZNDAACoAZPBAACwAAAAAZWLAZTDAAACAZVBAACwAABSAAB8AAAaAABWAZxJAZcTAAAKAZuPAZfBAAAGAZnDAZiLAAAOAZmfAZlhAACIAABcAABWAZtfAZsLAZrhAAAuAABSAABUAABWAZwVAAAcAAGqAAAoAcaBAbTjAaqNAaHfAZ4JAABeAZ6nAACwAaALAZ9VAADQAZ_TAADOAAAaAaCPAAGsAaETAADOAaGVAADQAAAaAaXnAaKTAAFyAaMJAAC6AaSLAaPhAABcAaRDAAC2AAC0AaWhAaVDAACoAACyAAAuAadJAaaTAADeAacVAADgAAAaAapPAakDAahLAAAOAajhAAC8AAAuAaoLAanhAABcAAC0AACyAABsAbSJAa7fAauPAAAGAawnAACwAa2hAazDAABQAa1LAAAuAAACAa6LAa5DAAAAAAB-AAB2AbNhAbELAa_TAADGAbBVAADEAbDnAAC4AAAaAbMDAbHTAAC-AbJVAADAAbLnAACoAAAaAAACAbRLAbQDAAAAAAC0AABMAAAoAcLNAbwDAbfLAbefAbZnAACwAbbVAAAmAbdTAADMAAAaAABWAbrJAbiPAAAGAbkVAADgAbmTAADeAbqhAbpfAABQAABWAAHWAbvfAbuhAABQAAB8AABWAb-JAbzPAAAGAb9hAb4LAb3fAAAuAABWAb6TAADeAb8VAADgAAHsAACGAcKfAcJLAcIhAcDTAADIAcFVAADKAcHnAACwAAAaAACGAACyAABWAcZfAcULAcPnAACwAcTPAcSJAAAGAAAoAAByAcYDAcXhAABQAABcAAACAABWAAA0AfRjAeINAdHFAcgnAABoAciPAAAEAc4JAcvLAcmfAABeAcoBAAA8AcqDAAACAcuTActhAABcAABQAAFMAcxBAAA8Ac1DAc0hAACGAAB2Ac3fAABeAAF4AdGTAdBLAdAfAc9BAAEEAc_VAAAMAAAeAABsAdFfAdEVAAAMAAAeAABsAACiAeHBAdcfAdLnAACwAdNPAAGsAdPJAABeAdVLAdUTAdTVAAAMAAAeAACiAdbDAdaTAdZVAAAMAAAeAACiAACyAd2JAdpDAdgnAAC6AdiLAAAAAdkPAAAGAdoTAdnhAADiAAB2AAFMAdrnAAC6Ad1TAd0hAdvLAABcAdxPAAAGAdzVAAAMAABOAAC0AAFMAeCPAd9DAd6LAAAOAd8hAAC8AAAuAeBhAeALAABcAACyAAC0AeGTAeFVAAAMAAAeAAFMAAA0AeoFAeLnAABoAejPAeiJAePfAABwAeZLAeSBAAAGAeUDAAAOAeYTAeXhAACKAABQAAFMAehTAeghAedBAAAGAefDAACGAABUAABMAAFMAAAoAenTAemVAAAMAABEAABiAfQJAfPBAe-LAetPAAAGAe3nAewfAACwAeyDAAAAAe2TAe1VAAAMAABEAAFMAe9TAe6DAAAAAe8VAAAMAABEAABiAfAPAAAGAfKhAfJDAfEnAACoAfITAfHVAAAMAABEAABiAAACAfOTAfNVAAAMAABEAAEIAAA0AAAoAgJfAgEnAfrhAfgJAfXBAACwAfZDAACoAfbLAAAuAffFAfeNAACQAABUAAA0AfiBAACwAfqNAfpFAfmDAACoAfoLAACkAAAAAAA0AAAoAf5JAfuBAACwAf4DAfxLAACqAf3TAf0VAAAMAf2PAABsAABYAAEKAABSAgDLAf8BAACwAgCDAgBNAgAFAAACAAA0AAAoAABSAAB8AgIVAgHTAAAMAAEKAAFqAABWAgufAgtjAgeJAgVBAgQNAABeAgSPAAAGAgUnAACwAABqAgdFAgYNAABeAgaPAABwAgcnAABoAABqAAA0AgsNAglPAgiFAAAEAgkBAAGsAAA0AgrnAgoFAABoAgqBAACwAAA0AACgAAAoAAD-AADsA4XPAsOnAktNAg0ZAABkAg2jAAByAi4XAg5fAAFiAhxbAhMTAg9RAAAIAg_VAAAMAhLBAhGDAhDLAACSAhFFAAFaAAAcAhIJAAAiAhKFAAFaAAAcAADQAhOJAAAiAhkBAhXLAhSDAACSAhUhAAB2AhWFAAFaAACGAhZFAAFaAhjDAhihAhdlAAFEAhhRAhgVAABEAAE-AAEKAAAuAAGMAhwFAhrhAhoLAAB2AhqDAAB-AAAAAhvDAhuLAAACAAAuAABQAAEEAi3lAiKTAh1RAAAQAh3VAAASAiBhAh6LAAB2AiAFAh9DAAB-Ah_JAAAiAAHIAAAcAiJBAiIDAiFJAAAiAiHLAACWAAAuAADAAADQAighAiNLAAB2AiXFAiQDAAB-AiSJAAAiAiWVAiVRAABEAAB6AAHGAifVAiaJAAAiAieBAidDAAGEAAGMAAEEAAGKAisVAijJAAAiAirLAioDAinRAABEAAB6AiqRAABEAAB6AAAuAi2DAi1BAi0FAixJAAAiAizLAAACAAAuAAGKAAG6AAHKAAD-Aj0lAjTTAi8RAAAQAi-VAAASAjSfAjJhAjIFAjDDAAB-AjFJAABsAjHLAAB2AAAqAAAcAjLJAABsAjRBAjQDAjPFAAHEAAAcAADAAABCAABWAjzfAjWJAABsAjkhAjZLAAB2AjfFAjcDAAB-AjeBAAHEAAAAAjjBAjiDAABQAACyAAA0AjsBAjnFAAHEAjrDAjqLAAF4AAB8AACGAjyDAjxFAjwLAAACAAB8AAA0AABSAABWAksbAkTRAj4TAAAIAkOFAkDDAj8LAAACAkCfAj_JAABsAkBhAAB-AAB8AABWAkFVAABEAkNfAkIJAABsAkMLAkLhAAB2AAEsAAHCAABWAkSfAkRVAABEAAE-AABWAkrfAkYVAkXTAAAMAAEKAkqFAkhhAkcDAAB-AkeJAABsAkgLAAB2AAAqAkpDAkoBAklJAAA8AknLAAACAAB8AABCAADAAAAcAABWAAD-An_JAkwXAAAiAmYjAkzZAAFgAk1fAABsAljFAk4BAAH4AlOLAlJVAlClAk9TAAASAk_DAACCAlBhAAB2AABQAlERAAFwAlIbAlHTAAAMAAFMAADsAlLDAACCAlNhAAB2AABQAlcVAlVTAlSlAAASAlUbAAAMAADsAlXRAAFwAlbhAlaDAACGAABUAABMAliRAlhDAlghAACGAABMAABUAABCAl_VAl4lAlnTAAASAlpRAAFqAlxhAlsLAAB2AlwBAlvDAAE8AAACAAA0Al3BAl2DAl1LAAAAAABMAAC0AAA0Al-bAl7TAAAMAl9RAAFwAAFMAADsAmXBAmShAmDLAAB2AmRRAmMTAmLDAmIbAAFGAmKlAAEKAADsAAACAmQDAmPlAAE8AAFKAAACAAAcAmWDAmVLAAAAAABMAAC0AAA0AmafAABsAn-ZAnHBAmeFAADuAm0VAmlTAmilAAASAmkbAAAMAADsAmnRAAD4AmvhAmqLAAB2AmulAmtDAAE8AAACAAEKAmzDAmyLAAAAAABcAACGAnCDAm3LAAAAAnBRAm8lAm7hAAE8AABcAnATAm_bAAB6AADsAAE-AAAcAnGhAnFLAAB2AAACAACGAnjVAnOTAnLbAAAMAnNlAAASAADsAnQRAAD4AnYLAnXFAnUDAADWAnWhAAB2AABQAAEEAniDAnhFAngbAnfhAnelAAEQAAEKAABcAAEUAAEEAAEAAn9RAnsLAnrFAnoDAADWAnqhAAB2AABQAAEEAn8DAn7FAn0TAnxlAAD6AnzbAAB6AADsAn6bAn5hAn4lAAEQAAECAABcAAD8AAEEAAEAAADQAABWAqHLAo4jAoDZAAFgAo3XAoGfAAFiAoaFAoJDAACCAoLhAAB2AoXVAoSTAoPbAAAMAoRlAAASAAIQAoURAAFwAoWBAAHwAABQAoZBAAHwAABQAowVAollAoeTAAASAoghAAB2AokBAojDAACWAACOAAA8AovbAooTAAAMAouBAorDAACSAotRAAFwAAEyAAA8AAIQAo2BAozDAACWAo1hAAB2AACOAAA8AAAoAqGfAo7XAAFiApnlAo-hAAB2ApSVApBTAAASApRZApIDApFFAADWApHBAAF4AAA8ApKRAAD4ApQBApPFApObAAGyAAEeAACGAADiAAAoApaDApXFApWZAADWAAAoApZBAAF4AAA8ApmBAplRApkZApfTAAD6ApjFApibAAGyAAIGAACGAAAoAADAAADiAqFbApwVApvZApsRAAD2ApuTAAAMAAEKAAAoAp8BApzDAAF4Ap1hAAB2Ap7RAp6TAp5ZAAB6AAAoAAEsAADAAqEFAqDZAqADAADSAqChAAB2AADiAAAoAAA8AAGmAABeArDjAqKZAAFgArCXAqNfAAFiAqrVAqklAqRTAAASAqbBAqURAAFqAqWFAAHwAqaDAqZhAAGEAAAuAAACAqjDAqeRAAFqAqiFAqhhAACGAAAuAAA8AAAAAqqbAqnTAAAMAqpRAAFwAAEyAAIQAqzFAquBAAHwAqyDAqxhAACGAAAuAAAAArBDArABAq5lAq4hAAGEAAAuAq_TAq-bAq9RAAFyAAAcAAIQAAFAAAA8AAACAAAoAsNfArGXAAFiAsMhArjVAriZArPTArMbAAAMArOlAAASAAGmArRRAAD4ArhbAraBArVDAABQArZFArYlAAGyAAEKAAACArgDArfFArelAAEQAAEKAAA8AAAAAAEeAAAoAr5DArmBAABQAr4FAr3RArwlArrTAAE0ArvZArubAAEQAAD8AAAoAr2bAr1TAr0ZAAB6AAAoAAGiAAGmAADgAAA8AsLBAsKZAsJRAsCTAr_lAAD6AsBbAAB6AAGmAsIlAsHFAsGbAAGyAAEoAAACAAIIAAAmAAAoAAAAAABcAABeAvWlAtXjAsSZAAFOAsUNAAB0AswXAsXfAAE4AsjhAsaLAAB4AsiBAsdDAAGEAshFAsgJAAAiAACqAAACAACwAstFAssBAsnJAAAiAsrLAsqDAACEAACoAAAuAACwAsvJAAAiAACQAtCFAs1BAs0JAAHyAAAoAs7LAs4DAACEAs6hAAB4AACoAtBDAtAfAs_JAABuAAAoAACwAABUAtWJAtVbAtMhAtHLAAB4AtLBAtKDAAE8AAACAAA0AtOfAABuAtULAtTBAtSDAAAAAACoAAA0AABMAAG-AAAoAuxfAtaJAABuAuONAuNFAteBAAHEAtwRAthTAAAQAtjZAABkAtlXAAE4AtrhAtoDAACAAtqLAAB4AAAAAtvDAtuLAAACAAB8AABSAt-hAtzLAAB4At7bAt2ZAAAwAt6VAt5DAACAAAAAAAFwAt9XAAE4AABIAuMVAuJbAuCZAAAwAuEXAADsAuIDAuHLAAACAAB8AABSAuLTAAASAAFyAAFwAABoAumhAuRXAAE4AulBAukFAuZTAuWRAAEGAuYVAAASAAFwAudbAucZAAGyAAAoAujRAugDAABQAuiLAAB4AAC2AAEeAABoAAC6AuwLAuvFAuuDAurXAAE4AutZAADWAAAoAACoAABoAABcAvVBAvUFAu5JAu2ZAADuAu4XAAAiAABWAvTNAu8ZAABkAvSXAvDDAvALAAACAvChAACAAAAuAvLRAvGTAAAQAvIbAAFaAvKVAABEAAAWAvRVAvOTAAASAvQbAAFaAAB6AAFwAABWAABeAABoAACwAzOVAxnbAwWRAvbZAAD2Av1XAveJAAAiAvgNAABEAvwBAvjFAAFUAvrLAvmDAACSAvqfAvphAAH-AACoAACQAvvjAvufAAEaAACQAABoAv0fAvzjAAEaAAC6AACwAwNjAv4NAABEAwMJAwJBAwChAv9DAAFIAv_FAADkAwBLAABYAAACAwEFAADkAwIDAwHLAAAAAACkAACoAwLfAABaAACwAAAoAwVBAwQNAABEAwUJAwTFAADkAABoAAAoAAG8AwYTAAAMAxmFAxFBAwsZAwdJAADmAwfNAAAwAwnLAwiDAADSAwmjAwlfAAEEAAEyAAEKAwrfAwqjAAEEAAEKAAEyAxAXAw1LAwwDAACSAw0hAwzjAAHuAAEKAACoAw3NAAFaAw_jAw-hAw7fAAEEAw9JAAAiAAEyAAEIAAEKAxEfAxDjAAEEAAEKAAFMAxPNAxIZAAAwAxOXAxNfAxMjAAGgAAEKAACwAABAAxlJAxcLAxZZAxUDAADSAxYfAxXhAAAuAACoAACwAxbXAAAiAABAAxkjAxjfAxgXAAAiAxiZAAIEAABAAACwAAEKAAFsAAAYAyhXAx-ZAxrJAAAiAxtNAABkAx5FAxwBAAA0Ax4jAx1LAx0fAABWAACwAx3fAABWAACwAAC6Ax9jAx8fAABWAACQAABoAygFAyBJAAAiAyfjAyQLAyJDAyGfAAICAyINAAACAAIQAyPhAyMfAAH-AyONAABcAAIQAACoAyahAyXfAyUBAAEEAyWDAACGAAAAAyZDAACGAACqAyefAydBAAEEAAC4AAAuAAD-AAG-AzFZAykRAAD4AzEfAy7jAy6BAypFAAEEAyxhAysLAAIAAyuNAABkAywDAABQAAACAyzNAABkAy5TAy4DAy3LAAHqAACkAACoAAAUAABIAzDFAy-NAABkAzCJAzBBAADuAABIAAGmAABoAADsAzNfAzMjAzLFAzKBAAEEAABIAAG-AAD-AADsA26jA1dfA0chAzrLAzUXAAH-AzgBAzXFAAEEAzZZAAIAAzfTAzcJAAAuAzeNAABcAAAoAAAaAziZAAIAAzqTAzpFAzmJAAAuAzoNAABcAAAoAAA0AAAaA0FFAzuBAAEEAz0XAzxJAAAiAzzDAACGAAAAA0EbAz9NAz4ZAAAwAz6JAABeAz8DAACGAAAAAz_DAACGA0DJA0CZAAIEAABUAAAAAABIA0bTA0ONA0JZAABkA0NbA0MRAAAIAAAcAAG-A0aDA0RBAABQA0ZJA0UXAAAiA0YZA0XbAAIEAABIAAA0AAA8AAACAAAaA0-FA0fBAAEEA09DA0sLA0jXAAICA0lZAADWA0rTA0oJAAGMA0qNAAACAAAoAAAaA0wNA0vJAABeAAC4A08RA03bA02JA01TAAH8AAAaAAC4A07XA06JAAAiAAC4AABIAAF-AACoA1cTA1HNA1CZAABkA1GbA1FRAAAIAAAcAAG-A1bLA1aDA1RBA1MXAACWA1OZAAHqA1QJAAAAAAAoA1ZJA1UXAAAiA1YZA1XbAAIEAABIAAA0AAA8AACoAACkAAAaA25BA2WFA15JA1iZAADuA1kXAAAiA14bA1xhA1wTA1pDAACGA1rLAAGWA1tNAAA8A1vRAAH2AAAmAAAaA13DA10NAAA8A12LAAAAAABMAACoAADsA2RLA2AXA19DAACWA1_hAAHuAACoA2QbA2JNA2EZAAAwA2GhAABcA2IDAAACAACoA2PZA2MDAADSA2OhAAIAAACoAAAoAADsA2VDA2UhAACGAAAuAACqA24TA2fNA2aZAABkA2ebA2dRAAAIAAAcAAG-A23JA2sDA2jXAAAiA2rbA2mLAAAAA2qhA2pRAAFGAAAcAACkAADsA22hA21LA2wXAAAiA20bA2zRAAH0AAAcAADsAAACAACoAACQAAAaAACwA4WRA3zbA3ANA2_TAAAIAAAaA3yFA3fBA3IJA3FZAADmA3HTAAH2AAAaA3WDA3PXA3MLAACSA3OTAAEOAAAaA3VZA3SLAADSA3UTAAB6AAAaAAAoA3eLA3dTA3aXAAEOA3cZAAB6AAAoAAAaAAC2A3xJA3qDA3nZA3kLAADSA3mTAAB6AAAaA3pXAAAiAAG8A3wLA3vfA3uhAAAuAACoAACwAAC2AAC6AABoA4VFA3-XA39ZA34BAAA0A36NAABkA38JAAAiAAC6AAD-A4UBA4TfA4ENA4DZAABkAAD-A4SJA4LDA4ILAAAAA4KZAADuAAD-A4RTA4QLA4PZAADuAAD-AAC2AAAWAAGmAADsAABIAABoAAFqBNNnBC0VA7TjA4cZAAFgA5kXA4ffAAFiA4hRAAFwA4zTA4klAAASA4mbAAAMA4uFA4pBAAHwA4tJA4sNAAFuAAIWAAAGA4yJA4xNAAFuAAAEAAIOA5NBA42FAAHwA46JA45NAAFuAAAEA5MlA5FDA4-hAAGEA5ELA5DNA5CbAAGOAAB6AAAEAAAuA5LLA5KNA5JhAABcAACIAAAEAAAOAAIMA5jJA5QNAAFuA5ilA5bLA5UhAAGGA5aDA5ZFA5YbAAIYAAB6AAAEAABQA5hDA5gFA5fhAACGAABKAAAEAAAOAAIUAAAGA60NA5nRAAFwA6ZFA6ATA5xBA5sfAAEEA5ubAAAMA5wlAAASAADsA5zbAAAMA51lAAASA57hA54DAACGA56LAABcAAAOA5_DA5-LAAACAAHYAAFEA6GfA6DBAAEEA6FJAABeAAAGA6MhA6JDAACGA6LLAABcAAAOA6UBA6PJAAA8A6TDA6SLAAACAAAuAACIA6YDA6XLAAACAABKAABQA6jTA6iJA6dbAAAMA6flAAASA6hfAABeAADsAAGCA6zJA6mfAABeA6yBA6tDA6qLAAAAA6shAADiAAGQA6xhA6wLAABcAAAOAAC0AAA0AAGCA7SFA6_TA64lAAASA66bAAAMA6-BA69fAAEEAADsAABGA7RBA7CRAAFwA7EfAAEEA7QJA7LLA7IDAAAAA7KhAAGWAAH6A7PhA7ODAACGAAAOAABMAAAoAABGAAAEA-_fA7WXAAFiA9cZA8hlA7aTAAASA74NA7dJAAFoA7rLA7ghAAFQA7qBA7jDAAF2A7lRAAD4A7pFA7obAAGyAAHSAACGAAAGA73BA7uRAAD4A72DA7xhAABQA71FA70bAAGyAAGaAACKAAAOAAAGA8gFA77RAAD4A8PbA8GDA7_BAAGyA8FJA8CLAAIKA8EhAAEQAABcAAAGA8IBAAGyA8OJA8NLA8MhAAAuAAC8AAAOAAAGA8fBA8YhA8TDAABQA8XJA8WLAAAuAAAOAAEeA8eDA8dJA8cLAAAAAABcAAEeAAC8AAGuAAAEA8nbA8kRAAD2A8mTAAAMAAEKA9LNA86LA8rhAAFQA8xDA8uBAAF2A8wFAAACAAFYA85BA80RAAD4A84FA83JAAA8AAHUAACGAAFEA9EhA9DDA8-BAABQA9CFA9BJAACOAAAGAAFYAAAOA9KBA9JJA9IFAAA8AACKAAG0AAHYA9bBA9UhA9PDAABQA9TLA9SJAAAuAAGmAAAOA9aDA9ZLA9YJAAAAAAGmAABcAAC8AAGwA-WBA93JA9kTA9hlAAASA9jbAAAMAAD-A9qhA9nLAAAuA9pDAABQAAAOA9yNA9tFAAA8A9xDA9wLAAAAAACKAACGA92LA91DAAAAAAC8AABcA-HhA9-TA97lAAASA99bAAAMAAD-A-GNA-BDAABQA-FLA-EFAAE2AAGCAAAOAAAoA-VDA-ULA-TNA-QTA-NlAAASA-PbAAAMAAD-A-SFAAACAAGCAAAoAAB8AAHQA--NA-nhA-eTA-blAAASA-dbAAAMAAD-A-mJA-lFA-iLAAAuA-kDAACOAAAOAAA0AAAGA-9JA-ylA-rTAAASA-xDA-wFA-vLAAACAACMAAA0AABSA-8bA-1TAAAMA-7DA-6FA-5LAAACAACMAAA0AABSAAD-AAAGAABGBBnNBAmJA_3XA_ERAAG4A_MTA_HlAAASA_JbAAAMA_LZAAAoAAD-A_gBA_PZAAAoA_flA_YDA_ThAAGEA_VFAAA8A_XLAAAAAACKA_eLA_bhAAGGA_dFAAA8AACGAAAOAAEKA_2FA_rLA_kZAAAoA_qlA_nhAAGGA_pDAAACAABQAAEKA_tZAAAoA_1DA_0bA_zhA_ylAAG2AAEKAABKAAB6AAAOAAEEBAlZA_-TA_7bAAAMA_9lAAASAADsBAARAAD4BASBBAJLBAEDAAAABAGhAAFQBAIFAAA8AACGBALFAAA8BARDBAQlBAPhAAGIAACKAAEKAAAOBAkFBAbLBAabBAXhAAFQBAZDAAACAABQAAEUBAjbBAiDBAhhBAglAAEQAAEKAABKAAAOAAEUAAEEAABWBBmFBBhhBA2TBArlAAASBAtbAAAMBA1ZBAwLAAFQBA0BBAzXAAA0AADsAAAGAAD-BBGZBA5LAAFQBA7RAAD4BBFBBA-XAAA0BBEbBBDDBBClAAEQAAEKAAAOAAEUAAAGBBURBBJLAAF-BBTDBBMlAAHaBBSXBBRBBBQbAAFUAAD-AAAGAABWAAAOBBgXBBflBBeBBBZDAAGEBBdLBBcbAAHMAAB6AAAOAAAGAAEKAABWBBlDBBkLAAACAAAuAACIAABwBCzBBCyJBB1TBBsbAAAMBBulAAASBB0ZBBzFBByXAAA0AADsAAAEAAD-BCVLBCGZBB5RAAD4BB7DAAAABCFFBB-XAAA0BCEbBCDhBCClAAHAAAEKAAC8AAEUAAAEBCUXBCJDAAAABCThBCMlAAGGBCSRBCRFBCQbAAFUAAD-AAAEAAEKAAC8AABWBCxhBCkZBCZRAAD4BCjFBCcXAAA0BCibBChDBCglAAEQAAEKAAAOAAEUAAAEBCwXBCvDBColAAGEBCuRBCtFBCsbAAFUAAD-AAAEAAEKAAAOAABWAABcAABeAAGsBFUjBC3ZAAFgBEFXBC6fAAFiBDcNBC9JAAFuBDbBBDAFAAHwBDUlBDTRBDKhBDFTAAEKBDHDAAGEBDJLAABcAAAOBDMTAAEKBDSDBDRLBDQbAAGOAAGKAAAuAACIAAAcBDaTBDZbBDYRAAFyAAAcAAIOAAGkAAAGBEEFBDfBAAHwBEDRBDwTBDnhBDklAAEKBDmbAAFyAAIWBDvJBDuLBDrbAAFyBDtlAAEKAAIWAABKAAAGBEClBD7DBD0hAACGBD6JBD5LBD4bAAIYAAIaAABKAAAGBEBLBEAJBD_hAAGGAABQAAAGAAAOAAECAABEAAAEBE_NBEuFBEfJBEKBAAA8BEMfAABeBEahBEZRBEUTBERLAABcBETDAACGAAAOBEWDAACGBEYLAABcAAAOAABCBEeDBEdLAAACAABKAABQBEtBBEifAAEEBEoDBElhAACGBEnLAAACAAAuBEshBErLAABcAAAOAACIAAAGBE-JBExfAABeBE9BBE4hBE1LAABcBE3DAADiAAAOBE8DBE7LAAAAAAGQAAC0AAA0AAGCBFTBBFSFBFRJBFKLBFFfAAEEBFHDAAAABFJhAAGWAAH6BFQDBFNhAACGBFPfAAEEAABMAAAOAAAoAAAEAABGBJEfBFXXAAFiBHnNBGAhBF1JBFcLAAAuBFgFBFfDAACOAAAOBF0RBFplBFkZAAFoBFoBBFnDAABQAAAOAAA0BFzTBFuBBFtDAABQAAAOBFyZBFxbAAB6AAFYAAA0AAE-AAAcBF_BBF8LBF5ZAAFQBF7FAAE2AAGCBF-DAABQAAAOAAAGBHADBGZLBGKBBGFFAAACBGHZAAF2BGJJAAAAAAGCBGMFAAACBGYZBGXJBGQlAAFoBGWTBGVRBGUbAAB6AAFYAAAcAAE-AAAGAAA0BGtJBGsFBGhlBGeZAAFoBGgBAAA8AACMBGjBAAA8BGrTBGqZBGpRBGobAAB6AAHYAABYAACMAAHWAACKBG_BBG-ZBG9RBG2TBGzlAAD6BG1bAAB6AAG0BG8lBG7FBG6bAAGyAAFmAACKAAHWAABYAAB8AAAGBHSJBHRFBHEBAAA8BHQZBHHlAAFoBHPTBHOLBHNRBHMbAAB6AAFEAADAAAAOAAEsAABSAACGBHmLBHlRBHkZBHbTBHYlAAD6BHabAAB6AAHUBHjbBHiFBHhBBHglAAGyAAEsAAAGAACGAAFmAAHQAADAAAAOBIXBBIADBHrhAABQBH_LBHuJAAAABH-ZBH9RBH2TBHzlAAD6BH1bAAB6AAGmBH8lBH7FBH6bAAGyAAFmAAAEAAGqAABEAAAoAABcBIWLBIVhBIEJAAAuBIUZBITRBIMTBIJlAAD6BILbAAB6AAGmBISlBIRFBIQbAAGyAAFmAAAEAAGqAABEAAAoAAC8AAAOBJDJBIuLBItZBIsRBInlBIeTAAD6BIghAAAuBImDBIlFBIkbAAIKAAD8AAAEAAC8BIrTBIqbAAB6AAGwAAGqAABEAABGBJCDBJBZBJARBI7lBI0TAAD6BI6FBI5bBI4hAAEQAABcAAD8AAAEBI_bBI-TAAB6AAGqAAGwAABEAABGAAAOAAAGBMKJBK9BBJyNBJJFAAA8BJthBJaZBJNLAAFQBJZDBJQlAAGIBJYRBJXTBJUXAAAoBJWbAAB6AADsAAE-AAAcAAAOBJilBJhXBJeLAAGGBJgDAAGEAAAOAABWBJsTBJrbBJqRBJnLAAGABJpXAAEeAABWAAAcAAD-AAE-BJxDBJwLAAAAAACKAACGBKYLBJ1DAAAABKXhBKElBJ5XAAGGBKDRBKCZBJ9TAAD6BKBFBKAbAAHAAAGoAAAEAABWAABEBKWTBKVFBKOXBKNRBKKZAAA0BKMbAAEOAAD-AABEBKUZBKTRBKSbAAB6AADsAABEAABWAAAEAAGqAAC8BK8hBK7DBKolBKdXAAGEBKnRBKmZBKhTAAD6BKlFBKkbAAEQAAGoAAAEAABWAABEBK6TBK5FBKyXBKxRBKuZAAA0BKwbAAEOAAD-AABEBK4ZBK3RBK2bAAB6AADsAABEAABWAAAEAAGqAAAOAABcBMJNBMIRBLlZBLWhBLDLAAFQBLLTBLGbAAB6BLIlAAD6BLKXAAAoAADsBLVlBLOXAAAoBLUDBLTFBLSbAAEQAAD8AAEEAAAOAAECBLeTBLdDBLcFBLbLAAACAABKAAEEAABQBLkDBLjLBLiFAAACAAEEAABKAABQBMHFBMChBL3TBLuLBLrlAAEIBLtbAAGAAAD-BL2XBL1DBLybAAEeBL0lAAE0AAD-AAAOAABWBMBbBMAXBL_lBL8LAAGGBL-DAAG2AAAOAAECAABWAAG6BMGDBMFLAAACAABKAABQAAEEAADQAAGsBNMBBNLFBNKNBMpLBMUZBMRhAAFQBMTDAAACAACIBMoXBMXDAAACBMnRBMgTBMbbAAEOBMfhBMelAAEIAAD-AACIBMmbBMlhBMklAAHMAAGkAACIAAHOAABaAABWBNJhBNIDBM3XBMulAAGEBM2TBM1RBMyZAAA0BM0bAAEOAAD-AABaAAGkBNHRBNATBM_ZBM8lAAD6BM-bAAB6AADsAABWBNGbBNFZBNElAAEQAAGkAABWAAFmAABaAAAOAAAuAABeAABwAAAGBRNjBPYfBOTNBNSJAABeBNwXBNVlAAE4BNvBBNYFAAEEBNqDBNbZAABWBNpbBNiRBNfhAABQBNhLAAEAAAB2BNkLAAEABNoTBNnVAAAMAAAcAAAYAAG-BNuhBNtLAABcAAAOAACoAAAGBOSBBNzFAAEEBORZBN2lAAFOBOEVBODbBN6RAAD2BOADBN9LAAEABN_TAAAMAAAYBOCTAAAMAAAYAACgBOQTBOLDBOILAAEABOKhAABQAAB2BOPhBOOLAABcAAAOAACoAAAaAAGCAAAGBPXFBPEXBOXlAAE4BOxhBOaZAABWBOwbBOnRBOeBAAEEBOgTAAEUBOmJBOjLAAAuBOlDAACGAAAOAAAGBOpBAAEEBOvJBOsDAACGBOuLAAAuAAAOAAAGAABqBPDLBO0ZAABWBO8TBO7bBO4RAAEUBO6VAAAMAABEAABqBPCVBPBRBPAbAAEaAABqAABiAAAaAAB2BPGBAAEEBPWbBPVZBPKlAAD-BPQRBPNVAAD2BPPTAAB6AAAaBPUVBPTTAAAMAABiAABEAABGAABIAAAEBRMJBRLBBQaNBP9hBPiXBPfDAADiBPhLAABcAAAOBPkFAAA8BP8bBPtlBPoZAAD-BPqLAABcBPsDAADiAAAOBPzTBPwDAADiBPyLAABcAAAOBP7RBP6VBP3DAADiBP5LAABcAAAOAAAaAAAYAAEgBQTXBQAZAAAoBQQbBQDlAAGmBQLVBQGRAAF0BQKDBQJLAAAAAAB2AACoBQPDBQOLAAAAAAB2AACoBQSFAAA8AAG-BQZbBQYDBQXLAAAAAAB2AACoAAEgBRKFBRFbBQ4hBQnlBQgXAAFYBQiZAAD-BQkDAACGBQmLAAGWAAAOBQzRBQuXBQrVAAFUBQtTAAEOAAAaBQwDAACGBQyLAAGWAAAOBQ1DAACGBQ3LAAGWAAAOBRAlBQ7ZAAD-BQ_LBQ-DAAAAAACoAAB2BRELBRDDAAAAAACoAAB2BRJZBRIXAAA0AAEgAABqAAAEAACwAABsBT3NBT2FBStJBRSBAAA8BSsfBRrlBRWXAAE4BRYZAAFoBRmhBRfTBRcRAAEyBReVAAASAABCBRlbBRiDAACOBRkLAAAuAAAOAABIBRqDBRpLAAACAAB2AABSBSPVBR-XBRvRAAG4BR5DBRyZAAAoBR4TBR1LAAACBR3bAAAMAAD-AAEKBR9LBR8hAAAuAACoAAAOBSObBSNZBSCRAAD2BSIDBSFLAAACBSHTAAAMAAEKBSMLBSLTAAAMAAEKAAAOAAG8AABIBSrRBSehBSXXBSUDAACOBSWLAAAuAAAOBSdbBSaDAACOBScLAAAuAAAOAABIBSqTBSlXBSkDBSjLAAACAAB2AACoBSpDBSoLAAACAAB2AACoAAAaAAFqAACwBT1fBTWXBSxlAAE4BTFVBTEBBS1ZAAA0BTDbBS4RAAFUBS-DBS7LAAACBS9TAAAMAAEKBTCLBTBTAAAMAAEKAAAOAAD-AAAGBTVRBTOLBTNBBTKDAAACBTMhAAE2AACoAAAGBTUhBTTBBTSDAABQAAAOAAAGAAB2AAFqBT0bBTvhBTuBBTnRBTiTBTdlAAEGBTfDAABQBThLAAE2AAAOBTkDAABQBTmLAAE2AAAOBTtVBTqDAABQBTsLAAE2AAAOAAFwAAAGBTzLBTyDAAACAACoAAB2AACgAABsAABoAAByCHCHBvbPBamnBWnjBT-NAAByBUAFAABoBVKJBUDfAABsBUjXBUGbAACgBUMhBUJLAAB2BULDAACoAAACBUOBAAAGBUWRBURVAAFwBUVDBUULAAAOAAE2AABQBUcTBUbDBUaLAAAOAAE2AABQBUilBUhDBUgLAAAOAAE2AABQAAEGBVJlBU2VBUnRAAFqBUvLBUqhAAB2BUsBAAAGBUuDAAAOAABQBUxBAAAGBU1DBU0hAACoAAE2AAACBU4BAAAGBVIZBU7bAAD-BVHRBVCDBU_LAAAOBVBTAAEKAAAMBVGLBVFTAAEKAAAMAAACAAFUAAA0AAE4BWmBBVNfAACwBWPlBVsVBVRRAAFqBVfhBVUTAAAaBVaXBVXDAACoBVZLAAB2AAACBVcDAACoBVeLAAB2AAACBVnXBVibAABIBVmDBVlLAAAOAAAuAACOBVrDBVqLAAAOAAAuAACOBV-XBVvbAABIBVxZAAG8BV9RBV4DBV1LAAAOBV3TAAEKAAAMBV8LBV7TAAEKAAAMAAACAAD2BWORBWFDBWCLAAAOBWEhAACoAAAuBWNZBWITAAEKBWMLBWLbAAD-AAAMAAACAAAoAAG4BWlXBWkZBWXhBWUDAABSBWWLAAB2AAACBWfTBWabAABIBWeDBWdLAAAOAAAuAACOBWjRBWiVAABCAAASAAEyAAFoAAE4AAA8BYdfBWqJAABsBWsBAACwBXeNBWvFAAAEBW1bBWyZAABqBW0XAAEgAAA0BXDhBW8lBW5LAAB2BW7DAACoAAAABXCZBW_LAAB2BXBDAACoAAAAAAD-BXVlBXKRBXJDBXILAAAOAAGWAACGBXQXBXPDBXOLAAAOAAGWAACGBXUVBXTTAAAaAAEOAAFUBXdXBXcZBXbDBXaLAAAOAAGWAACGAAD-AAFYBX8hBXnXBXibAAEgBXkDAACoBXmLAAB2AAAABX7ZBXsbBXrFAAG-AAA8BX6lBXzVBXwDAACoBXyLAAB2AAAABX5RBX2DAACoBX4LAAB2AAAAAAF0AAGmAAAoBYYXBYXFBYAbAAEgBYQlBYLTBYERAAAYBYGVAAAaBYKDBYJLAAAOAABcAADiBYPDBYOLAAAOAABcAADiBYWZBYVLBYUDAAAOAADiAABcAAD-AAA8BYcDBYbLAAAOAABcAADiBZjNBYgFAAAEBY0XBYzBBYkbAABIBYmZAABGBYylBYtRBYqVAABEBYsTAABiAAAMBYxVBYwTAAAaAAB6AAD2AAD-AAEEBZilBZJhBY4LAAB2BZIZBZBTBY8VAAAaBY-RAABiBZAbAABqAAEaBZDbAABqBZHRBZGVAABEAAAMAAEUAABWBZhZBZMbAABqBZWRBZVBBZQJAAAGBZUDBZTLAAAOAAAuAACGAAEEBZgBBZfTBZaJAAAGBZeLBZdDAAAOAACGAAAuAAEUAAEEAABWAAE4BalJBaIXBZnBAAAGBaHFBZqZAAGCBaGlBZ5VBZuTAAAaBZ0DBZxhAACoBZzLAAAOAABcBZ4LBZ3hAAB2AABQAAEABZ7bAACgBaFRBaADBZ_TAAAYAAAMBaELBaDTAAAYAAAMAAEAAAD2AAFOAAEEBaklBaLBAAAGBajFBaSDBaPhAACoBaRLAAAOAABcBaiZBaVbAAG-BadRBacLBaZTAAAYBabVAAAcAAAMAAEABahhBagLAAB2AAEAAABQAABWAAEEAAE4AABeBlAVBihjBeyfBbtJBasBAAAGBauFAABwBawNAABeBbSLBazhAAAuBa1DAAAOBbHXBa4RAABaBbATBa7bAAFmBa9ZAABWBa_lAAGkAAEQBbCZAABWBbGlBbFbAADsAAB6AAD6BbRlBbKTAAGkBbMRAABaBbQZBbPbAAD-AAEOAAA0AAGEBboZBbVXAABWBbnDBbYRAABaBbgTBbbbAAHOBbdhAACIBbflAAGkAAHMBbmbBbjhAACIBbllAAD-AAEIAAEOAAACBbshBbrDAACIAAACAAFQBc7BBbwNAAGsBbyRAADQBcWZBb1FAAEEBb7hBb4DAABQBb6LAABKAAACBcHTBb-bAAG6BcAXAABWBcClAAECBcGLBcFDAAAOAAG2AAGGBcRLBcKXAABWBcMDAAAOBcQbBcPlAAD-AAE0AAEeBcVlBcUbAAD-AAGAAAEIBcmhBcfTBcaDAABQBccLAABKBceFAAEEAAACBchDAABQBcjFAAEEBclLAABKAAACBc6LBczTBcqlAAECBcyXBctDAAAOBcvFAAEEBcxbAAD8AAEQAAAoBc5bBc4lBc3XAADsAAAoAAD6AAB6AAFQBeHNBdiLBc_hAABcBdBDAAAOBdVlBdETAAGqBdGFAAAEBdOXBdJZAABWBdLRAABEBdNbAADsAAB6BdQRAABEBdUZBdTbAAD-AAEOAAA0BdhXBdYRAABEBdaZAABWBdgTBddFAAAEBdfbAAGoAAEQAAD6AAGEBeGDBdlhAAC8Bd5lBdoTAAGqBdqFAAAEBdyXBdtZAABWBdvRAABEBdxbAADsAAB6Bd0RAABEBd4ZBd3bAAD-AAEOAAA0BeFXBd8RAABEBd-ZAABWBeETBeBFAAAEBeDbAAGoAAHAAAD6AAGGAAAABexFBeOhBeLDAACGBeNLAACKAAAABeiZBeblBeSTAAE-BeUbAAD-BeWRAAAcBeaLBeZXAABWAAEeAAGABedXAABWBehLBegDAAAOAAGEAAGGBewLBelDAAAOBevlBeoRAAAcBeqTAAE-BeuXBetbAADsAAB6AAAoAAGIAAFQAAA8BigXBgRNBfiBBe3JAAAGBfNLBe6DAAAOBe8ZAABGBe-RAABEBfElBfBbAAGwBfDTAAGqAAB6BfMTBfHFAAAEBfJbAAD8BfLhAABcAAEQAAD6BfPZAABGBfRRAABEBfXlBfUTAAGqBfWbAAGwAAB6BfhTBfghBfbDAAC8BfdFAAAEBffbAAD8AAIKAAAuAAD6Bf6DBflLAAAOBfnhAAC8Bf5JBfqZAAAoBfsRAABEBf0TBfvlAAGqBfxFAAAEBfzbAAFmAAGyBf4lBf3bAAGmAAB6AAD6AAAuBgQhBf9LAABcBgPJBgAZAAAoBgCRAABEBgKTBgFlAAGqBgHFAAAEBgJbAAFmAAGyBgOlBgNbAAGmAAB6AAD6AAAAAABQBh5hBg6DBgpJBgWLAAAOBgYRAADABgaZAAHQBgkTBgdbAAFmBgfFAACGBghBAAAGBgjlAAEsAAGyBgolBgnbAAHUAAB6AAD6BgrFAACGBg5BBguZAABSBg4lBgxTAAEsBgzLAAAOBg1RAADABg3bAAFEAAB6AAFoAAA8BhiLBhPJBg-BAAAGBhAZAAB8BhCRAABYBhKTBhFlAAHWBhHFAACKBhJbAAFmAAGyBhOlBhNbAAG0AAB6AAD6BhRFAACKBhdlBhcBBhVTAAHWBhXZAACMBhZRAABYBhbbAAHYAAB6AAA8BhhZBhgBAACMAAA8AAFoBhyBBhxFBhmZAAA0BhoJAAAGBhwlBhrTAAE-BhtRAAAcBhvbAAFYAAB6AAFoAAACBh4FBh3ZBh2JAAGCAAAAAAF2AAACBiFJBh8BAAAGBiALBh_DAAAOAABQBiEZBiDFAAGCAAE2AAFQBifLBicFBiJRAAAcBiVlBiMTAAE-BiSBBiPZAAA0BiRbAAFYAAB6BiUDAAAOAABQBibZBiYBAAA0BiaDAAAOAABQAAFoBieDAAAOAACOAAAuAAFiBk_ZBjyXBi5NBimBAABGBioFAAAEBiqJAAAoBiyLBitDAAAOBixhBiwfAABMAAEEAACGBi4fBi3DBi2hAAH6AAGWAAAAAAEEBjLFBi8JAAGCBjKfBi_BAAA0BjFhBjCDAAC0BjELAAGQAAAABjJLBjIDAAAOAADiAABcAABeBjbJBjOBAAAGBjafBjVDBjShAACIBjULAAAOAABcBjZhBjYLAAAuAAACAACGAAEEBjxBBjwfBjjhBjgDAABQBjiLAABKAAACBjlRAABCBjrTBjqDBjpLAAAOAABcAACGBjvLBjuDAAAOAACGAABcAABeAAA8Bk-fBkdNBj2FAAAEBkcBBj5RAABEBkNTBj8lAAECBkEDBj_LAAAOBkBJAAAGBkDhAABQAAGGBkMhBkHJAAAGBkJLAABKBkLbAAIaAAIYAACGBkXhBkQJAAAGBkSLAABKBkWbBkVlAAIWAAEKAAFyBkblBkabAAIWAAFyAAEKAAHwBk9JBkgBAAAGBk8FBkplBkkTAAGkBkmbAAIOBkoRAAAcAAFyBkrRAAAcBk1hBk0TBkvDAACIBkxLAAAuBkzbAAGKAAGOAAEKBk7TBk6DBk5LAAAOAABcAAGEAAEKAAHwAAFuAAFiAAFgBsijBo3fBmQNBlFBAAGsBlHJAABeBmFTBlmLBlLhAABcBlZZBlOXAABWBlQDAAAOBlYlBlTRAAEKBlVFAAAEBlXbAAD-AAFUAAGEBllRBlcFAAAEBlkXBlfbAAEUBlhDAAAOBljlAAEKAAEQAAA0AAD4Bl2ZBlpXAABWBl1DBlshAAC8Bl0lBlvRAAEKBlxFAAAEBlzbAAD-AAFUAAGGAAAABmERBmDDBl6FAAAEBmCXBl9bAAEUBl_hAAC8BmBlAAEKAAHAAAA0AAAAAAD4BmPbBmOlBmJZAAD-BmLFAAAEBmNXAADsAAA0AAASAAAMBnSJBmTFAABwBmZhBmWDAACIBmYLAAAuAAACBnFTBm2ZBmpRBmeXAABWBmglAAEKBmiBAAAGBmoDBmlLAAAOBmnbAAB6AAHMAAGEBm1LBmsDAAAOBm0lBmvXAABWBmxBAAAGBmzbAAD-AAFUAAHaAAF-BnELBnDRBm6BAAAGBnCXBm9bAAEUBm_DAAAOBnBlAAEKAAEQAAA0AAD4AAFQBnRlBnQbBnJZAAD-BnPLBnMBAAAGBnOXAADsAAA0AAFQAAAMAAASBoCXBnVZAABWBn9TBn8RBnrBBnaFAAEEBnkLBndbAAEUBnfDAAAOBnhhAABKBnjlAAEKAAEQBnmbAAEUBnqhBnpDAABQAAACAAFQBn1LBn0FBnvDAAAOBnxlAAEKBnzhAACKAAGIAAA8Bn7DBn6hBn5FAACGAAA8AAFQAAAAAAD4BoBbBoAlAADsAAASAAAMBo2RBovTBocBBoHFAAEEBoTLBoSZBoLDAAAOBoNbAAB6BoPhAABKBoRlAAEKAAG2AAAoBobZBoWlAAEKBoahBoZDAABQAAACAAGGAAAoBouZBoflAAEKBonDBoiLAAAOBomhBolFAACGAAA8AAGGBothBosFBorLAACKAAAAAAA8AAGEAAAoBo1lBo0bBozZAAD-AAAoAAAMAAASAAG4BshXBqcZBpjBBo8NAABGBpUhBo_JAAAGBpLlBpCbAAD-BpKTBpFDAABSBpHFAAA0BpJLAACMAAACAAAMBpTTBpODAABSBpQFAAA0BpSLAACMAAACAAASBpeTBpXJAAAGBpZFAAA0BpdLBpcDAAAOAACOAAAuBpilBphbAAD-AAAMAAASBqDJBp0hBpnDAAHQBppLAAB8BprNAAAoBpvTBpuFAAGCAAACBpzlBpybAAD-AAAMAAASBp-TBp3NAAAoBp9DBp6LAAAOBp8FAAGCAAE2AABQBqClBqBbAAD-AAAMAAASBqXTBqShBqLNBqILAABcBqKDAAC8AAAABqRFBqODAACGBqQLAACKAAAAAAA8BqWLBqVDAAAOAABQAAAuBqblBqabAAD-AAAMAAASBrYlBrTbBqwNBqhBAAGwBqphBqkDAAC8BqmLAABcBqoJAAGmAAAABqvDBqsLAAAOBquJAAGmAAAuAABQBrCLBq5hBq0BAAHYBq2JAAG0Bq4FAACKAAA8Bq7DAAAOBrBBBq-FAAFYBrAJAAAGAACOAABQBrShBrNDBrGBAAFEBrMRBrJFAACGBrLJAAHUAAA8AAD4BrRBBrQFAAFYAAACAAF2AAFQBrXRBrWTAAEKAAAMAAD2BsgTBsDNBrcFAAAEBsCRBrvbBrgBAAGuBrohBrjDAAC8BrlJAAEeBrnLAABcAAAABruDBrrJAAEeBrtLAAAOAAAuAABQBr5DBr4BBrzJAAAGBr1LAAAOBr3hAAC8AAAuAAGyBsBBBr8JAAAGBsALBr_hAABcAAEQAAIKAAGyAAD4BsfJBsSLBsHBAAAGBsRRBsKDAAAOBsQhBsNFAACKBsPbAAGaAAGyAABQAAD4BsehBsVBAAAGBsdDBscRBsZFAACGBsbbAAHSAAGyAAD4AAF2AAFQAAFoAAASAAFiBvaZBuTXBtENBsnFAAAEBs7TBsqBAABGBs6RBs5fBsuJAAAoBs0LBsxhAABMBszDAAAOAACGBs4DBs3hAAH6AAGWAAAAAAEEAAFwBtDlBtCbBs_BAABGBtBfAADsAAEEAAAMAAASBuSRBthFBtYTBtJJAAGCBtXfBtMBAAA0BtSDBtPhAAC0BtRLAAAOAABcBtWLBtVhAAGQAADiAAAAAABeBtaJAAGCBtgbBtflBtefAADsAABeAAASAAAMBt7TBt2fBtxhBtqBBtnDAABQBtpLAABKAAACBtwJBttDAACIBtvLAAAuAAACAAA8Bt1DBt0LAAAOAABcAACGBt6BBt5JAAAGAABeAAEEBuLBBuKbBuJlBuEhBuBDAAFEBuDLAAHYAAACBuIDBuHLAAAOAABcAACGAAASAAAMBuRfBuQbBuPlAADsAAASAAAMAAEEAAFwBvZfBvYRBvHTBuuBBuZJAAAGButNBuclAAIUBukLBufDAAAOBuhFAAAEBujhAABKAACGBushBunDAABQBupFAAAEBurbAAB6AAIYAAGGAAFuBvGFBvDJBuylAAIMBu6DBu1LAAAOBu3NAAAEBu5hAACIAABcBvChBu9LAAAuBu_NAAAEBvBbAAB6AAGOAAGEBvFNAAAEAAFuAAHwBvXlBvWbBvPFBvMJAAIOBvONAAAEAAFuBvVBBvSJAAAGBvUNAAIWAAFuAAHwAAAMAAASAAFwAAFiAAFgB7lnB4elB0nVBw8jBvhRAAFqBwFbBvkFAABoBv8XBvnBAABIBvpfAADsBv5NBvsJAAGmBv0DBvvTAAAWBvxLAAC2BvzZAAD-AADuBv4LBv3ZAAD-AADuAAAABv7ZAAD-AABkBv-ZAAD-BwEBBwDNBwCJAAC6AAAiAABkAAA0Bw5NBwIFAABoBwcBBwLJAAC6BwTDBwOLAAC2BwQfAACwBwShAACoAAAuBwXZBwWXAAG8AAAiBwbLBwaTAAAaAAB6AADSBw0JBwnDBwgLAAC2BwiTAAAaBwmXBwlZAAAoAAB6AAEOBwvXBwqZAAAoBwuLBwtTAAAaAAB6AADSBwzLBwyTAAAaAAEOAACSBw4ZBw3TAAAaAAH2AADmBw7TAAAaAAAIByafBw_BAACwBxjFBxCTAAAaBxcNBxFJAACQBxRDBxIhAACoBxKLAAACBxQXBxNbAADsBxPRAAAcAAH0AAAiBxbXBxUbAADsBxaLBxXhAACkBxZRAAAcAAFGAAAAAAAiBxiZBxfbAAG-BxhRAAAcAAAIAABkByBJBxqLBxnDAACqBxphAAAuAACGBx8XBxtbAADsBx1NBxwZAAAoBx0DBxzhAACoAAIAAADSBx7ZBx6hBx5DAACoAAACAABcAAAwByADBx_hAACoAAHuAACWByZZByYXByFbAADsByNhByIDAACoByMNByLLAABMAAAAAAA8ByPTAAAaByXDByWLByVNByURAAAmAAH2AAA8AAGWAACGAAAiAADuBzchBy7FByeTAAAaBy0NByhLAACkByjDAACoBytBBymJAAA8BysXBypZAAA0ByrbAABIAAIEAAAiByzXByyZByxJAAAoAAAAAAHqAACWBy6ZBy3bAAG-By5RAAAcAAAIAABkBzbBBy-DAACoBzQLBzNNBzCRAAF-BzIbBzFXAABIBzHJAAC4AAAiBzKJAAC4BzMTAAAaAAH8BzPJAAC4AABeBzaXBzZZBzUTAAAaBzYJBzXNAAAoAAACAAGMAADWAAICAAEEB0OLBz1FBzgTAAAaBzuNBzjDAAACBztBBzmJAAA8BzsXBzpZAAA0BzrbAABIAAIEAAAiAABQBz0ZBzxbAAG-BzzRAAAcAAAIAABkB0NBB0IXBz5bAABIB0BNB0ADBz9JAAAABz_ZAABUAAIEAACGB0HZB0GJB0FDAAAAAACGAABeAAAwB0MJB0LDAAAAAACGAAAiAAEEB0mXB0bBB0aZB0TTAAAaB0VFAAA0B0ZJB0YNAAAoAABcAAAuAAIAB0lFB0kZB0fTAAAaB0jJB0iNAAAoAABcAAAuAAIAAAEEAAH-B2PbB1WXB0zZB0sfAADsB0ujAAD-B0wFAAG-B0yBAABIAAEEB1VRB02fAADsB1AjB05FAABoB0_NB08JAAGmB0-BAABIAADuAABkB1CBAABIB1UFB1NhB1MNB1HTAAAUB1JDAACoB1LLAACkAAHqAABkB1TLB1SNB1RDAAACAABQAABkAAIAAAEEAAD4B16ZB1ZFAAG-B15JB1cjAAD-B1sLB1jhB1gfAAAuB1iBAAC4AAEEB1nfB1mDAACqAACGB1rBB1qDAAAAAACGAAEEB10DB1vhAACoB1zfB1yNAAIQAABcAAH-B14fB13NAAIQAAACAAICAAAiB2OJB2NNB2CFB1_jAABoB2BfAACQAABWB2MBB2FjAAC6B2JLB2IfAACwAABWB2LfAACwAABWAAA0AABkAAAiB3hRB3gTB2TFAAAYB21BB2sNB2XJAAFsB2hLB2ajAAEKB2cfAACwB2gXB2fZAABAAAIEAAAiB2lZB2kXAABAAAAiB2rDB2ofAACwB2qhAACoAAAuAADSB20ZB2vXAABAB2xfAACwB2zjAAEKAAGgAAAwB3PZB28XB25fAAFMB27jAAEKAAEEB3ILB3HNB3AjAAEKB3ChAAEIB3GfB3FJAAEyAAAiAAEEAAFaB3ODB3LhAACoB3NjAAEKAAHuAACSB3fJB3eNB3XLB3UfAAEyB3WjAAEKAAEEB3dDB3ajAAEKB3cfAAEyAAEEAADSAAAwAADmAAAMB4dZB4EXB3tjB3mBAAG8B3sNB3pJAAAoB3rFAABoAADkAABEB4DNB3wJAAAoB30BB3zfAACwAABaB38hB37FB34DAACoB36LAACkAAAAAADkB4CDB4BFB4ALAAACAABYAADkAAFIAABEB4cJB4bNB4MBB4JfAACwB4LjAAC6AAEaB4aFB4TLB4QjAABoB4SfAACQAAEaB4ZDB4WfAACQB4YhAACoAAH-AACSAAFUAABEAAAiAAD2B6ejB5FfB4iBAACwB4kFAABoB5AJB4nNAABeB4_ZB4qXAABWB46DB4zRB4uVAAFwB4yTB4xbAAB6AAFaAAASB45TB44bB43VAAAWAABEAAFaAAAQB4-LB49hAAAuAACAAAACAABkB5EZB5DXAABWAAAiAADuB6dJB5qNB5ThB5KLAABcB5MFAABoB5ODAACoB5SXB5RZAAAoAADWAAE4B5pXB5WBAAC6B5YFAABoB5kTB5hbB5cRAAEeB5gDB5fLAAC2AAB4AABQB5jZAAAoAAGyB5oRB5nVAAFwAAASAAEGAAE4B5sFAABoB6cBB6LRB5-hB5xVAAFwB51bB50TAAFyAAASB59ZB58XB55DAABSB57LAAB8AAACAADsAAAwB6KLB6DbB6CXAABIAAE4B6JZB6GVAAFwB6IDAAAAAACAAAAwAAB4B6bTB6aZB6ZXB6UhB6RDAABSB6TLAAB8AAACB6YDB6XLAAAAAAB4AACAAAE4AABkAAAQAAHEAABuB7kZB7jNB7IXB63FB6kJAAAoB6mbAAG-B6whB6vfB6qLAABMB6sBAAA0B6uDAACoAAAAAABuB62LB6zBAAA0B61DAAACAAE8AAB4B7FBB7ALB67DAABUB69fAACwB6_JAAAoAABuB7EDB7DhAACoAAB4AACEB7HJAAAoAAHyB7ifB7XhB7OFB7NJAACQAAAiB7QBAACwB7WJB7TLAAAuB7VDAACoAACEAAAiB7hLB7aBAACwB7gDB7dFAAACB7fJAACqAAAiAAGEAAB4AAE4AAB0AAFOCDHNB_2JB9vLB80jB7rfAABeB8zXB7uhAABcB8YVB8DDB7yBAAAAB70ZAAAoB72RAAAmB7-TB75lAAIIB77FAAACB79bAAEoAAGyB8ClB8BbAAGmAAB6AAD6B8XBB8GFAAA8B8IRAADgB8QlB8LbAAGmB8NTAAGiB8PZAAAoAAB6B8WTB8TZAAAoB8VbAAD8AAEQAAE0AABQB8aZAAAoB8uTB8tRB8ebAAEeB8mBB8hDAAAAB8jFAAA8B8llAAEKAAEQB8sDB8pFAAACB8rlAAEKAAGyAABQAAD4B8ybB8xlAAGmAAASAAAMAAFiB9uZB83XAAAoB9tfB9QVB9JFB88DAAACB8-BAAA8B9GlB9BTAAFAB9DbAAIQB9FRAAAcAAFyB9IhAAAuAAGEB9PBB9MDAAAAB9OhAAAuAACGAAHwB9YlB9TbAAIQB9XTB9WRAAEyAAFwAAAMB9sTB9jBB9cDAAAAB9iRB9fFAAA8B9hhAAAuAACGAAFqB9rRB9qFB9nDAAACB9phAAAuAAGEAAHwAAFqAAASAAFiAAFgB-_jB9yfAABeB--XB-TlB92bAAGmB-MVB-BBB96FAAA8B98ZAAAoB-ADB9_hAADiAAB2AADSB-LDB-KhB-FRAADAB-HTAAEsB-JZAAAoAAB6AAB2AAF4B-OZAAAoB-SRB-RTAAEKAAAMAAD2B-9hB-qVB-jDB-YBAADiB-aRAADAB-cZAAAoB-iTB-fFAACGB-hbAAIGAAGyAAD6B-nFB-mBAAA8AAF4B-pZAAAoAADWB-8TB-tZAAAoB-3DB-2RB-xBAADiB-zFAACGB-1bAAEeAAGyAAD4B-7FB-6BAAA8AAF4AADWAAASAAB2AAFiB_1ZB_CXAAAoB_0fB_hFB_MVB_HBAAA8B_LDB_KhAACOAAB2AACWB_YlB_PbAAIQB_XTB_SBAAA8B_WDB_VRAAEyAAFwAACSAAAMB_gTB_fhB_cBAAA8B_eDAACOAACWAAB2AAASB_zDB_yhB_nVB_mBAABQAAHwB_tTB_sRB_rBAABQAAHwAAFwB_xbB_wlAAIQAAASAAAMAAB2AACCAAFiAAFgCDGXCBfjCBefB_7ZAABWCAzBCAYVB__RAADQCARLCACDAAEACAEFAAEECAMTCAHbAAD8CAJhAABcCALlAAECAAEQCAQlCAPbAADsAAB6AAD6CATFAAEECAXDCAWhAABQAAB2AADWCAuTCAtRCAmLCAdDAAEACAfFAAEECAhbAAEUCAjhAABcCAllAAEKAAEQCAoFAAEECAsDCArhAABQAAB2AADWAAD4CAybCAxlAADsAAASAAAMCBdFCBIVCA7DCA4hAACGCA6LAAACAAB2CBHLCA-RAAAcCBElCBBTAAE-CBDbAADsAAB6CBGhAABcAAE8AAAACBYTCBXRCBQhCBNDAACGCBPLAABcAAAACBWLCBTlAAEKCBVDAAACAAE8AAB2AAD4CBclCBbbAADsAAAMAAASAADuAABsCDFZCDEfCCXFCB8VCBlBAAA0CBrhCBoDAAC0CBqLAABMAAAACB7LCBuRAAAcCB0TCBxDAAACCBzlAAFKAAE8CB2DAAACCB6bCB5lAADsAAEKAAFGAAB2CCElCB_bAADsCCDTCCCRAAFMAAFwAAAMCCWTCCVRCCOhCCJBAAA0CCLDAAC0CCNLAABMAAAACCULCCRBAAA0CCTDAAACAAE8AAB2AAFqAAASCDDBCCuLCChVCCcRAABCCCeDAABUCCghAABMAACGCCpTCCoRCClhAABMCCnDAABUAACGAAFwCCtlCCsbAADsAAAMAAASCC0VCCzDCCyhAABQAAB2AACCCC8lCC7RCC4bAADsCC6TAAFMAAAMAAFwCDCTCDBDCDAhAABQAAB2AACCAAASAAH4AABsAAFgAAAiCHBZCHAjCE_XCEElCDNbAAD-CDnRCDQfAABWCDkVCDTFAAAcCDdhCDWDAADACDYBAABCCDcJCDbLAAB8AAACAAA8CDjDCDiJCDhLAAAqAAB2AABsAAB-CDmTAAEKAAAMCEDTCDuFCDrfAABWCDtVAAE-AABECD6DCD5VCDyfAABWCD4JCD1LAAHCCD3hAAEsAAB2AABsAABECECLCD9fAABWCEBJCEAhAAB8AAB-AABsAAACAAAICEmTCEHfAABWCElJCEYhCERBCEMDAABSCEOFAAA0CEQLAAB8AAACCEXFCEUDAACGCEWLAAB8AAF4AAHECEkLCEfFCEcBAAA0CEeDAACyAABQCEjDCEiBAAAAAAHEAAB-AAB2AABsCE-RCE9VCEqfAABWCE0hCEzJCEuBAABCCEwDAADACEyFAAAcAAHEAABsCE2FAAAcCE8DCE7JCE6LAAAqAAB2AABsAAB-AAASAAAQCG_fCGIbCFDlAAD-CFxTCFchCFRVCFIDAAHKCFKBAAG6CFMFAAGKCFQJCFPLAAAuAAACAAAiCFbJCFULAAAuCFYDCFXRAAB6AABECFaRAAB6AABEAAAiCFwLCFnFCFgVAAGKCFmJCFjBAAEECFlDAAGMAAGEAAAiCFvDCFuJCFrVAAHGCFtRAAB6AABEAAAiAAB-AAB2CGHRCGGVCF9hCF2BAADQCF4DAADACF8JCF7LAAAuAACWAAAiCGFLCGAFAAAcCGEDCGDJAAHIAAAiAAB-AAB2AAASAAAQCGuTCGtJCGYBCGNFAAEECGThCGQDAABQCGSLAAAuAAACCGXLCGWDAAAAAAB-AAB2CGmLCGlFCGcDAAGMCGehAAAuCGklCGhRAAEKCGjVAAE-AABEAAFEAAFaCGsDCGrhCGqFAACGAAFaAAB2AACSAAAiCG-RCG9VCGyBAADQCG4DCG3JCG2FAAAcAAFaAAAiCG8LCG7FAAAcAAFaAACSAAAMAAAIAAFiAAByAABkCayZCRvXCPMlCHrbCHIfAADsCHKjAAD-CHaJCHNNAAAoCHVPCHQnAACgCHUFCHTBAAA0AACwAABoCHZFCHYBAAA0AAGsAAAECHkBCHdFAAA0CHjNCHiPCHhnAABqAABoAABwAABeCHqNCHpPCHonAABqAACwAAAGAABeCLbRCImjCHvfAABWCH1nCHyVAAFqCH0TAAEKAAAMCIPhCICJCH5LAAB8CIBBCH8DAABSCH-NAAAoCIAFAAA0AAACAACwCIOBCIFDAABSCINLCIITAAEKCIMVCILPAABYAABsAAAMAACqAACwCIbJCIaBCITNAAAoCIVFAAA0CIZDCIYLAAAAAACkAACoAACwCIlBCIkDCIjLCIgFAAA0CIiNAABUAACQAAAuAACoAACwCJwNCJRFCIqJAAAoCIsBAAA0CI-LCI9PCI0hCIxTAAEICIzVAABEAAAMCI2DAAACCI8nCI5TAABiCI7VAABEAAAMAACoAAAGCJQPCJHnCJCTAABiCJGDCJFVAABEAAAMAAAACJPfCJODCJLTAAFMCJNVAABEAAAMAAAAAACwAAAGCJvnCJYPCJVTAABiCJXVAABEAAAMCJaJAAAoCJufCJlLCJeTAAFMCJghAABMCJkBCJjDAABUAACGAAAGCJtBCJsDCJpTAAFMCJrhAABQAACKAAAOAAAGAABwAABoCKyFCJzBAAA0CKffCKGJCJ7PCJ4TAAFMCJ6VAAAeAAAMCKBDCJ-hAAC0CKALAACyAABcCKFLCKEhAAAuAAC8AAAOCKUDCKTnCKKTAAFMCKMhAAC0CKSLCKRPCKQVAABOAAAMAAAGAABcAAC6CKenCKdLCKcPCKZTAAFMCKbhAAB2AADiAAAGAAAAAAC6CKxnCKwPCKvJCKqLCKlDAACyCKnTAACiCKpVAAAeAAAMCKsTAACiCKuVAAAeAAAMAABeAAGsAACwCLanCLZPCLEJCK3TAACiCK9LCK6fAABsCK8VAAAeAAAMCK_fAABsCLDBCLCVAAAeAAAMAAEECLOLCLNBCLKDCLJfAAF4AABeCLMhAAB2AACGAAA8CLYfCLXBCLWDCLTTAAFMCLVhAABQAABcAAACAAA8AABeAAAEAABoCOFFCLeBAAA0CMmjCLvNCLifAABWCLoLCLlDAAACCLnhAABcAABQCLunCLrPAAByCLtJAAAoAAAGAACwCMLDCL-JCLzfAABWCL1LAACyCL3hAACGCL9TCL8VCL7nAAAaAACwAADKAADICMKPCMBhAACGCMHLCMGTCMFVAAHsAADgAADeCMJfAABWAAAuAAAGCMdLCMSJCMPfAABWCMRhAAB8AABQCMcPCMbVCMaTCMXhAAHWCMZfAABWAABQAADeAADgAAAGCMffAABWCMlnCMkVCMjTAAAaAADMAAAmAACwCNQNCMpJAAAoCNBfCMwhCMtLAABMCMvDAAC0AAAACM6LCMzDAAACCM5TCM4VCM3nAAAaAACoAADAAAC-CNATCM_VCM-nAAAaAAC4AADEAADGCNPPCNOnCNJhCNGLAAB2CNIDAAB-AAAACNNDCNMLAAACAAAuAABQAACwAAAGCN0fCNlnCNgJCNVPAABsCNbDCNYLAACyCNahAAC0AABcCNfLCNehAAAuAAC8AAAOCNkTCNjVAAAaAADgAADeCNzTCNyJCNtLCNqhAAAuCNsDAACyAACoCNxhCNwDAAC0AAC2AABcAAC6AAFyCOEJCODnCN-LCN9PCN8TCN7VAAAaAADQAADOAAGsCOCVCOBTAAAaAADOAADQAACwAABeCO5jCOgNCOJJAAAoCOfTCOOPCONVAAGqAAAcCOeBCOXDCOSfAABWCOULAABUCOWhAABSAAAuCOdLCOafAABWCOchAABcAACIAAAOAAAGAAAKCO4TCO3VCOkfAABWCOmnAAAaCO2JCOvhCOqLAAB8COuDCOtBAABSAACwAAACCO1LCO0DCOzBAAAAAACwAACoAACkAACQAAAcAAAKCPLnCPAPCO_VCO-TAAAaAAAKAAAcCPKNCPDJAAAoCPJBCPIVCPHTAAAaAAAKAAAcAAAGAAAEAABoCQMFCPPBAAA0CQLfCP4JCPTjAABWCPVNAAAoCP3PCPYnAABsCPoVCPjDCPcLAACyCPeRAAAeCPiTCPhhAAC0AABcAAEKCPnhCPmLAAAuAAC2AACoCP2TCP1RCPwDCPthAAC0CPvLAACyAABcCP0hCPzLAAAuAAC2AACoAAFqAAASAAB0CQChCP7jAABWCQBNCP-LAABMCQADAAC0AAAAAADaCQKLCQFjAABWCQJNCQIDAAACAACsAADaAADCAACuCRujCQtNCQQfAABWCQqPCQTnAAByCQlTCQkBCQdhCQYJAAAoCQaLAABcCQcDAABSAACqCQjDCQgJAAAoCQiLAABUAAAuAACoAACuCQpVCQoRAABEAAAYAAASCQsJAAAoAABuCQvfAABWCRtJCRsPCRPhCREVCQ1RAAAeCQ9TCQ4LAAB8CQ8BCQ7DAABSAAACAACuCRDBCRALAAB8CRCDAABSAAACAACuCROTCRHLAAB8CRNRCRMBCRLDAABSAAACAACuAAAcAAASCRbRCRSVAAAeCRaTCRZBCRYDCRXLAAAAAACmAACsAACuAAASCRjTCRiLCRhBCRgDAAAAAACsAACuAACmCRrLCRqVCRpBCRoDAAAAAACsAACuAAASAACmAAAEAACeAABmCaxBCYSfCUXJCSuFCR1NAAA8CR3jAAEECShPCR6nAABsCSODCR9LAAAACSJRCSCTCSBhAABQAABcCSEVAADkCSIbCSHlAAGyAAASAAAMCSNVCSMhAABQAABcAAFwCSUVCSThCSSLAAAuAAC2AACoCSgRCSbTCSahCSZLAAAuAAC2AACoCSflCSebAAGyAAAMAAASAAFwCStlCSohCSlDAABQCSnLAAAuAAAOCSsLCSrDAAAAAAC8AABcAAB0CTyjCSxNAABeCTxPCTUVCS1RAABaCTFTCS-LCS5hAAAuCS7DAAAACS9lAAGkAACsCTAlAAGkCTEhCTDDAABQAAACAACmCTNLCTInAABsCTKDAAAACTMhAAAuAACoCTTDCTQhAABQCTSnAABsAACkAAACCTiLCTXnAABsCTdTCTaDAAAACTchAAAuAACoCThlCTgbAAD-AAAMAAASCTwRCTrTCTmlAAEKCTqhCTpDAABQAAACAACmCTvlCTubAAD-AAAMAAASAAAcAAAECUWlCUVnCT2PAABsCUUNCUFLCUARCT7TAAEyCT9hAAAuCT_DAAAAAACGCUChAAAuCUEDAAAAAACGCUNRCUITAAEyCUMDCULhAABQAACKAAAOCUTVCUQTAAAaCUSbAAIQAAAKAAAcAAAEAABoAABmCWzDCVWFCUbjAAEECUxNCUeLAAACCUghAABQCUwlCUvPCUkbAAGyCUqRCUnTAAEGCUpVAABEAAAMCUuTCUtVAAISAAGYAAGaAAAiAAGGCVVPCVCRCU7lCU6nCU3LAAF4CU5hAABQAABcAAFuCU_LCU-nAAF4AAFuCVBhAABQAABcCVKbCVJnCVGLAADcCVIhAABQAABcAAFuCVUVCVTTCVOhAABQCVSLCVRnAAF4AAFuAABcAAEeAAF0AAAiCWMNCWLPCVwnCVbLAAF4CVdbAABqCVnVCVklCVhRAABECVjTAAAaAAAKCVmhAABQAAGGCVvTCVqhAABQCVulCVtRAABiAAAcAAGGAAAMCWKjCV9TCV0LAAEACV6lCV3RAAEKCV5VAAGqAAAcCV8hAABQAAGGCWFVCWARAABECWEbCWDlAAD-AAAYAAAKCWJbCWIlAAD-AAASAAAMAABoAAAiCWyPCWxbCWqjCWbRCWSTAAB6CWUlAAD-CWYLCWXVAAHmAAASCWahAABQAACmCWpVCWkLCWfTAAHkCWhnAAF4CWjlAAD-AAAYCWmhAABQCWolAAD-AACmAAAcCWwnCWtLAAF4CWvhAABQAABcAABoAAHiAAAECYRLCXihCW_NCW-PCW5jAABcCW7nAAB2CW9FAAE2AABoAAAiCXhPCXejCXPRCXEVAABYCXKTCXHbAAB6CXJFAAEEAAHiCXObCXNlAAD-AAASAAAMCXdVCXabCXTTAAHoCXVFAAEECXXlAAD-CXZnAAB2AAAYCXcFAAEEAAHiAAG4CXgnAAB2AAFuAAAiCX4jCX3lCXmbAAD-CX2nCXtRCXqVAAFqCXsTAAEKAAAMCXxNCXwPAAByAAAiCX1VCX0FAAEEAAHiAAF0AACoAACsCYQNCYPlCYOnCYDTCX-VAAAaCYCRCYBPAABiAAAiAADACYHbCYGFAAGyAACGCYNRCYMVCYLFAAHcAACGAAAMAAC-AACoAACsAAGcAAEuCZwJCZvlCZunCZPjCYoPCYZFAAH4CYhRCYcVAAFqCYeTAAEKCYgbAAD-AAAMCYjbAAD-CYnTCYmVAAAaAAAcAAAKCYwRCYrTAAEKCYtVAAFqCYvbAAD-AAAMCZCLCY3FCY0hAAGWCY2DAAAAAADwCZBNCY6bAAD-CY8DAAAACZATCY_VAAAaAAAcAAAKAAAECZODCZFbAAD-CZJNCZIhAADiAAH-CZNTCZMVAAAaAABEAAAIAAAOCZtFCZebCZTPAADyCZZhCZWLAAHACZYDAAEQAAAOCZdDCZcLAAAAAAH-AADwCZgNAAA8CZsPCZnRCZkTAAD0CZmVAADkAAAMCZrTCZqVAAAaAAEaAAEUAAGgAAE6AAFiAAE4CawPCavnCaulCaVNCZ2bAABqCZ4jAAByCaIRCaBLCZ8hAAB2CaADCZ_FAAACAAE6AADwCaHDCaETAABiCaGVAABEAAAMAAAsCaQDCaPFCaMLAAACCaOhAAB-AAAuAAE6CaULCaThAAB2AADwAAAsCatjCamRCaZVAAFqCabbAAD-CahDCagFCafTAAEKAAAMAAHiCalLCakhAAB2AADwAAAsCaobAAD-CasVCarTAAAaAAEeAAF0AABeAAE4AAFiAAAiAAA-CnuFCiZjCdkNCcPBCa4fAAEECa6JAAA8CbkPCa9nAAByCbjXCbSDCbBLAAACCbNRCbGTCbFhAACGAAAuCbIVAABECbMbCbLlAAFYAAASAAAMCbRVCbQhAACGAAAuAAD4CbihCbXVCbWLAABcAACqCbdTCbcRCbbLAABcAACqAAD4CbhbCbglAAFYAAASAAAMAACoAAFiCcOXCcNlCb4hCbpbAAFYCbxRCbwnCbtVAAFqCbvTAAEKAAAMAABsCb3VCb0DAACGCb2LAABcAAAOAAD2CcMnCcDRCb8TAAEKCb-VAAFqCcCDCcBLAAACAAAuAACICcFbAAFYCcLVCcKDCcJLAAACAAAuAACIAAD2AABsAABuAAAiCdjXCc2fCcTJAABeCc1PCcWnAAByCciVCcdLCcahAABcCccDAAACAACoCchhCcgDAACGAAAAAAC4CcwTCcvRCcqhCcnDAACGCcpLAABcAAAACcuDCctLAAACAAC4AACoAAD4Cc0lCczbAADsAAAMAAASAAAGCdilCdhnCc6PAAByCdQRCdFhCc-TAAEKCdAVAAFqCdCDAACGCdELAABcAAAOCdPJCdITAAEKCdKVAAFqCdODCdNLAAACAABKAABQAAAGCdWDCdTLAAACCdVhAACGAABKCdgJCdZbAAGmCdfVCdeLCddTAAAaAAB6AAAOAAD2AAAGAACwAACuAAA-CiYPCfzBCesRCdpfAAEECeDnCeAlCdtVAAFqCdvTAAEKCd5LCdyJAAH4Cd0DAACCCd4XCd3bAAFYAAAMAAAoCd_DCd8JAAH4Cd-hAACGAAAuAAFWCeCJAAH4AAFoCerXCeUhCeHDAACGCeTLCeKJAAGWCeSlCeNTAAEKCePVAABYCeRbAAFYAAAMAAFoAAFWCeglCefLCeeDCeZTAAEKCebVAABOCedbAAFYAAAMAACoAAFQCeqDCepJCekVAADkCeoTCenLAAAAAAFQAAASAAFoAACoAAFiCfSLCe7JCewfAAEECeynAAH4Ce6XCe5VCe2DAAAACe4hAAGWAACoAAD4AAFiCe9fAAEECfRlCfQXCfPVCfGDCfDTAAHsCfFbAAFYAAB6CfMTCfJnAAAaCfLhAAHWAACoCfObAAFYAAB6AAD4AAAoAAFoCfyDCfVfAAEECftXCfilCfZbAAFYCfhVCfchAACGCfgnCffJAAH4AAAuAAFQAAD2CfsTCfrJCfqVCfnbAAFmCfphAACGAAGeAAD4AAFoAAD6CfxlCfwhAACGAABMAAE4AAFWCiXXChERCgbnCgUlCf5VAAFqCgLbCf8fAADsCgGDCf_LAACCCgBTAAEKCgDJAACgCgFhAACGAAAuCgKLCgJhAAB2AABQAAFWCgPDCgOTAAEKAAAMCgTLCgSTAAEKAAAMAAFWCgafCgXbAAEgCgZJAABsAAGSAACuChDfCgyhCgnTCggDAACGCgmLCgjbAAEUCglJAAAuAAGSAAFWCgtVCgqLAABYCgsDAACGAAFWCgxbCgwlAADsAAASAAAMChCLChBDCg2VAABOCg8TCg5bAAEUCg7JAAGMAAGSChAbCg_lAADsAAASAAAMAACoAAFQAACwCiWVChzlChibChZnChKTAAAWChMfAADsChUDChPLAACCChRJAACgChThAACGAAAuChYLChXhAAB2AABQAAFWChdLChcfAADsAACwChhDChghAACGAAFQAAFWChyTChrLChmnAAAaChoDAAHsChqhAAHWAACoChtnAAAaChxDChwhAACGAAFQAAFWAAB6CiVfCiGLCh9JCh4nAABsCh6DAAGMCh8hAAAuAACoCiFTCiEbCiBDAAHeCiDhAAHgAACsAAGSAAD6CiUTCiPJCiKnAABsCiOhCiNDAACGAAFWAAFQCiThCiSDAACGAAAAAADCAAD6AACuAAD4AAA-AABkCmhNCmglCktBCjuRCi_fCigTAAEGCiwDCijhAABQCilLAAACCivPCioVAABECiubCirJAAA8CitXAADsAAB8AAAMAAIACi-hCizLAAE2Ci1JAAA8Ci9XCi4bAADsCi8VCi7PAABEAAAOAAAMAAEuAAFeCjtnCjSPCjDTAABiCjLDCjGLAAACCjIJAAA8CjKhAAB-AAAuCjNJAAA8CjRLCjQhAAB2AAFeAAFcCjmhCjdLCjWTAAEICjYJAAA8CjcXCjbbAAHMAAIEAAAiCjfJAAA8CjlDCjkXCjjbAAFEAAIEAAAiAAAOCjoJAAA8CjsDCjrLAAACAAAuAACIAAFgCksVCkPDCkAfCjzhAABQCj_nCj2LAAACCj4TAAAaCj-bCj7XAADsCj9JAAA8AAB8AAB6AAFgCkOnCkDLAAACCkFJAAA8CkNhCkITAAAaCkMbCkLXAAFEAABWAAB6AAAuAAFgCkrhCkefCkTLAAE2CkVJAAA8CkdXCkYbAADsCkcTCkbPAAISAAAOAAB6AAEuCkqnCkhJAAA8CkpLCkkTAAAaCkobCknXAAHMAABWAAB6AAFcAAFgAAFeAAD4CmfXClMfClLnCkybAADsClGRCk5PCk2TAABiCk4VAABEAAAMClFJClAhCk9DAACOCk_LAAAuAAAOClCTAAEyClEVAAFkAAAMAAAGClKVClJTAAAaAAB6AAD2AAFgCmenCl7PClmRClRTAABiCldDClUVAABEClcbClXhAAB-ClZJAACgClbLAAACAAAuAAAMCllhClgLAAB2ClkJCljbAACgAAGUAAAAAABQCl6VCl5bClwhClrJAACgCltLAAB2ClvDAAB-AAAACl4DClzTAAAWCl1JAACgCl3LAAACAAAuAABQAAGUAADQCmNDCmMbCl_LAAACCmLhCmGVCmDTAAAWCmFJAAG2AAAGCmKRCmJJAAG2AAAGAADQAABKAAGUCmdhCmcLCmbbCmWRCmTTAAEICmVJAAG0AAAGCmaVCmZJAAG0AAAGAADQAAGUAAAOAABQAACwAAA-AAFOCntPCnslCnrnCnmXCmrbCmofAADsCmqJAACgAABeCnNVCmuTAAAaCnMRCm_DCm4BCmzLAABOCm1fAAHcCm3JAADkAABeCm-JCm7LAABOCm9fAABsAAGUAAGSCnHBCnCJAADkCnGLCnFfAAHcAABeAAFWCnLJCnKfAABsAAGUAAGSAAB6CnlRCngDCnfTCnYBCnTLAADYCnVfAAEGCnXJAAD0AABeCneJCnbLAADYCndfAABsAAGUAAGSAAAMCnkLCnjhAAB2AAFeAAFWAAD2CnqJCnpfAABsAABWAAAoAAFgAAFOAABkAAA2"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1268
