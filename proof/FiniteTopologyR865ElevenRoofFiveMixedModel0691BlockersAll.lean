module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1728, 1280, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 129, 130, 136, 144, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [65], [66], [72], [129], [513], [130], [260], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532492, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨24768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278720, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1548, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨6298, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (3,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨6313, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨30825, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6192, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨26633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557200, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590022, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨126985, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨28682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209664, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28729, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨294992, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨189193, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98390, ⟨[(1,6), (3,6), (0,7), (3,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327686, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨10320, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18576, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10441, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨608304, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨536736, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608342, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨12460, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨536586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24665, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116896, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344224, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (3,6), (0,7), (1,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨278694, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1625, ⟨[(0,6), (4,6), (0,7), (3,7), (3,8), (4,8)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12371, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1728, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨12490, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨280630, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨280656, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨294966, ⟨[(1,6), (3,6), (0,7), (1,7), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨98352, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278617, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨786521, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118793, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24742, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278540, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20537, ⟨[(0,6), (4,6), (0,7), (1,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327776, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨311440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98473, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨10294, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565302, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,10), (4,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565328, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨6245, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨598022, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨792681, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108550, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨20640, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨569392, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598112, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨20678, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222009, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344121, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6230, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨577622, ⟨[(1,6), (3,6), (0,7), (3,7), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨577584, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨301062, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨301152, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨792726, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98405, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333904, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨282630, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨307248, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨20588, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337968, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨98458, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨819258, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨851978, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534586, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176899, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨307203, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨108716, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨10396, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨327852, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨24725, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108640, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨28819, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164613, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨294917, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨10339, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨108746, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨338074, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344211, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532629, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536723, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557253, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110597, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨110672, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨26787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110748, ⟨[(3,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [72]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨122970, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557148, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118876, ⟨[(3,6), (4,6), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨600067, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨124938, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295068, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [72]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307354, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨164707, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨295011, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨333980, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨596165, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333829, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨197429, ⟨[(0,6), (3,6), (0,7), (1,7), (2,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨327733, ⟨[(0,6), (3,6), (0,7), (1,7), (1,10), (3,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301258, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨189347, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311459, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18524, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792666, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AaMbAJZNADqJAAFXAABOABZnAAIPAAAKAAeLAALZAAA6AARDAAOhAAC0AAQfAACgAAAuAATfAACgAAdBAAWFAAAiAAclAAZHAACEAAbhAACUAAAuAADIAAAgABEHAAhFAAACAAzlAAkBAACEAAsZAAnhAABCAApfAABEAArDAABgAACOAAufAABEAAyhAAxDAADgAAAgAAAuAA_dAA6ZAA3DAAA8AA5hAACsAABMAA8BAABiAA-fAACgAAD2ABDDABCZAABgAACqAABsABYDABRhABIBAAEWABQZABLFAACkABNfAACgABPdAACsAAA2AAAkABTfAACgABXBABWZAABwAAAuAACYAAAMACvdACEHABdBAABiABxDABgZAAA8ABqlABjPAAAIABlhAAC-ABnFAAAAABpfAABEAAAuABsFAAAAABwhABvfAAEQAAD2AAEqAB7lAB0PAAAIAB6ZAB3hAABCAB5LAAA6AABoAAAgAB9FAAAAACDZACChACBfAAEKAAD2AABMAAAgACYlACHPAAAIACPLACKZAAA6ACMfAABEACOhAACUAAAuACXhACWDACTZAABCACVBAAEYAAAkAAAMAABoACuFACjDACcZAACuACeLAAAGACgPAAAIACiBAAAiAAAkAClBAAAiACthACsZACpLAAA6ACrPAAAIAAAMAAAgAADgAACcADPZAC0lACzfAABEAADCADCFAC3BAAAiADBHAC6PAAByAC8LAAA6ADAhAC_fAAEKAADCAABmAAA2ADOHADNfADGhAAEKADMDADJPAAB2ADLLAAA6AABmAABMAADCAACQADphADUlADTfAABEAADCADeFADXBAAAiADdHADcDADbfAABIAADCAAAgAAA2ADoHADnDADmfADjPAADcADlLAAB-AACqAADCAADUAACQAACsAFEPAELLADudAAAIADwnAAAKAD8HADzZAAA6AD7hAD2DAAAMAD4FAAByAD6lAACUAADUAACsAEClAD_ZAAA6AEBhAACUAACsAEKFAEFDAAAGAEJhAEIZAAA6AACIAAC-AACQAENdAAAIAEPnAAAKAEvZAEYlAEThAABCAEXXAEWfAACCAAB-AABWAEkHAEbFAAByAEdDAAB2AEjhAEiXAEhBAABUAAAEAAB4AABMAEuFAEnDAACuAEthAEsBAErfAAEIAADeAAAEAAC-AACQAFDXAE6HAE5fAE0BAABUAE4hAE3DAAD6AAAEAACsAADGAE-lAE9fAACCAADGAFCFAFBBAABcAACSAACQAAAqAHKLAGJHAFqdAFJDAADQAFLFAAAAAFZXAFOBAAAsAFUfAFRhAADwAFTlAACCAABMAFYhAFXlAACUAAD2AACOAFbZAAA6AFjlAFehAACUAFifAFhBAABKAAAgAAAuAFpfAFohAFnnAAC0AADMAABMAADIAGAnAF5lAF4XAFvhAACUAFxBAAAwAFzFAAACAF1fAACCAF3DAACyAACOAABQAF7FAAACAF_XAF-fAACGAACWAABQAGIfAGHXAGEZAAA6AGGhAADwAACsAABQAAAyAGflAGMhAACUAGWfAGPXAACCAGVBAGSDAAEkAGUZAAA6AAAeAAAUAGeDAGZZAAA6AGdXAGcBAAD4AAAUAAAuAADcAG9FAGiDAAAGAG2dAGthAGmZAAA6AGsXAGpfAADwAGrnAAC0AAAyAAAeAG1fAGyXAGxnAACGAADgAG0ZAAA6AAAeAADcAG8hAG7XAG6fAADwAACWAABQAAC-AHJdAHInAHHfAHCXAACGAHEZAAA6AHGhAAC0AAEmAAEeAACcAACQAIudAH1HAHOFAAAAAHiBAHRXAAAsAHhZAHahAHVDAAA8AHXfAAA4AHZlAABCAAB8AHcDAAA8AHgfAHflAABKAABMAAB-AAAqAH0DAHlZAAA8AHthAHolAAC-AHsfAHrXAAEcAAAqAAD2AHzfAHyXAHxnAACGAABoAAAqAAB-AAAEAItDAIehAIBZAH6FAACuAH-fAH9BAACOAAAUAIAlAABCAAEeAIdXAIKfAIFnAACGAIHFAACoAIJlAACCAACcAIOFAINnAACkAAAyAIclAIXTAISVAAAOAIWBAIVnAAEaAAAyAAAUAIbBAIanAAEaAAAyAAAUAAEeAAAqAIsfAIjXAIinAACGAABoAIrZAImFAACuAIqlAIpBAADmAAAUAADsAAAqAAB-AAAMAJGlAJFXAIyfAACCAJEnAI9HAI2FAAACAI4BAAAwAI8hAI7ZAABCAACqAAB-AJDBAJCDAJBhAAEaAAB-AAAMAAAUAAAyAABQAJYhAJXfAJWXAJPDAJMBAACOAJOZAAAuAACqAJVHAJUFAJTBAABcAAAEAABsAAAMAABQAACWAABmAQzFANIlAKfHAJedAAAAAJgnAAACAKAfAJxhAJkZAABCAJmXAACCAJsPAJpJAAEeAJrLAADsAAAqAJwJAJvLAAB-AACqAABQAJ_ZAJ0XAACCAJ6JAJ3LAADWAJ5PAAEeAABoAJ-LAJ9PAABeAABQAABWAACsAKQhAKPXAKEZAABCAKKJAKHLAADaAKJPAADqAACqAKOLAKNPAADsAAAyAADGAADCAKeXAKdZAKYPAKVBAABcAKXDAACuAACOAKaBAABcAKcDAACuAACOAACsAADCALjDAKiZAACuAKkhAABMAK4fAKnXAACCAK1dAKuPAKrLAABsAKtJAACWAAAqAKwBAAD2AK0LAKzJAAB8AAAUAAAkAK3BAAD2AAA2ALedALNLAK8PAABsALAJAK_XAAB4AAAuALITALDVAAAOALHBALGXAABcAAAuAAAUALMBALLXAABcAAAuAAAUALdJALSPALRXAABQAAAuALcBALZTALWVAAAOALYXAABcAAAuALbXAABcAAAuAACYAAB-ALiXALhBAABcAACKAAAuAMXBALmfAAD2AMGPAL5dALqJAADuALyhALtZAABCALvLAABmALxXAABcAAAqAL4LAL1ZAACqAL3XAABcAAAuAAB-AMFZAL8hAABCAMCnAL_JAAECAMBLAABYAAB-AMEXAABcAADCAACIAMWLAMPJAMKZAABqAMMhAAEuAMOXAABcAAAuAMRXAABcAMVZAMUhAABCAADcAAAeAAAMAMzZAMmLAMbhAABCAMlfAMeJAADWAMkPAMhXAACCAMjdAACqAAA2AAAUAACOAMohAABCAMyfAMxPAMwJAMtXAACCAMvdAACWAAA2AAAEAAAMAACOANHXANGdAM3fAACCAM_JAM6PAABQAM-LAM9hAADaAACOAAAMANFPANELANDhAABmAACOAAAEAAAUAACIAAAgAN2HANLdAAAAAN1PANOnAAACANiJANRXAADqANZZANULAABeANYfANXhAAEOAACUAADCANhfANghANdBAAAUANfDAADcAAAgAACsAADCAN0XANrLANmZAABeANqhANpfAADoAABEAACsANzfANyhANvBAABcANxDAACoAAAEAACUAABEAAB6AAASAP0dAPLnAOgPAONJAOELAN9ZAABYAN_XAABQAOBBAADuAODDAACMAAAgAOGBAADuAOIfAAAyAOMDAOLhAACkAACUAAEkAOXLAOQZAABYAOUXAOTfAACGAABEAOWhAABoAADSAOfhAOefAObXAACGAOdZAACsAAAqAABEAACUAO0DAOjhAACkAOzLAOsJAOnZAACuAOpXAACaAOrfAACeAAAuAOwXAOvfAACGAABEAOyZAACuAADSAACUAPKhAO_fAO4XAACGAO6ZAACsAO-JAO9LAAB-AAAMAAAeAPBZAACsAPJXAPEBAABcAPIJAPHLAABWAAAMAAAUAAEwAAD8APzPAPeDAPPLAACMAPXJAPSBAADuAPUXAABQAPWZAACuAACmAPZZAACuAPdXAPcBAABcAACEAAAqAPqJAPpLAPiBAADuAPohAPlXAABQAPnZAACqAAAgAADgAACyAPyLAPxBAPuZAACqAPwXAABcAAE4AACEAACyAAAYAQuJAQXDAQGBAP5LAAAEAQFPAP8nAAECAP-ZAACuAQEhAQBfAACOAQDXAABcAADCAACUAAASAQWfAQNnAQKLAACeAQMPAAAyAAASAQVPAQUXAQRhAACoAQTLAACaAACUAAA2AAASAABKAQtPAQenAQbBAAECAQdfAAAyAABKAQshAQlBAQkZAQjLAABqAACyAACIAQrfAQqZAQpLAAB-AACyAACIAABKAAC-AAASAQyBAQxXAABcAAB6AACAAXhlAUeHAS_DARodAQ5ZAAA8ARBBAQ8XAAAsAQ-hAAC-ARAfAABKAAAuARDhAAC-ARVfARGXAACCARUJARJPAACWARTnARQTARNVAAAOARPLAADeAACiARSLAADeAACiAAEoAAAiARnLARYPAAAMARmnARhTARcVAAAOARgJARfXAADiAAAuAAAiARlJARkXAADiAAAuAAAiAAEGAADOASInARrZAABgAR3XARuBAAAwARwfAACCAR0LARzJAADiAAAiAR2hAADgAADOASBLAR6PAAAMASAJAR9fAADeAR_hAADgAAAuAABQASHJASGPASFBAAAUAACiAACqAAAqASgfASVZASSJASNPAAEgASPhAABCASRLAADWAABoASUBAADmAAAiASfhAScJASZLAAB-ASbPAADcAACqASeBAACOAAAiAACsASwPASvXASoJASlZAAAeASnhAAD-AACsASqLAAAMASuhAStZAABCAADGAAB-AADCAS-JAS5hAS4XAS1ZAABCAS3LAADaAACqAADCAS9LAS8BAAAEAAEGAABoAAAyAUNBATkdATDXAAAsATPZATOLATHJAABAATJhAABCATLPAACqATNfAABKAABIAAAGATjJATSPAAAUATcTATVVAAAOATbLATYhAAC6ATafAABKAAAuAAAGATiLATfhAAC6AThfAABKAAAuAAAGAADAAT2XATnnAAAwATvZATqhAABCATuLATtPAAAkAAA0AAAGAT1PATyJAAAUAT0fAACCAADEAAC2AUIZAT_JAT-LAT7nAABSAT9fAADWAADCAAAGAUBhAABCAUHnAUGLAUFPAABYAABQAAAGAABaAUMJAULPAAAUAAC2AADAAUdLAUcJAUVfAUSZAADWAUUXAACCAAAgAUbhAUYZAABCAUaXAADaAAAgAACOAAAiAAAGAXgPAWXdAVUJAUrLAUkfAACWAUmhAABmAUoZAACqAUqXAABQAAAuAUtfAACWAVDTAUwVAAAOAU6hAUzZAABCAU5DAU2BAAEAAU4XAABQAACiAAAGAVCBAVBDAU-ZAADyAVAXAABQAAAuAAAGAADOAVNBAVMDAVHZAADyAVJXAABQAVLhAAEAAAAuAAAGAVThAVQZAABCAVSXAABQAACiAADOAV2LAVXhAABmAVhfAVaXAACCAVcZAACqAVgBAVfDAAE0AADAAAAiAVtTAVkVAAAOAVmZAACqAVsDAVrBAVqXAAEMAAAuAAAiAABIAV1BAVwZAACqAV0DAVzXAAEMAAAuAABIAAAiAWAfAV5XAACCAV_ZAV-BAV9DAADmAAAGAAAiAAAqAWWhAWDZAABCAWVBAWOTAWHVAAAOAWNDAWMXAWLnAAEaAAESAAAqAAAGAWUDAWTXAWSnAAEaAAESAAAqAAAGAAAiAAB-AW9ZAWqXAWbfAACCAWdhAABCAWlJAWgLAAAqAWkBAWjDAAAgAAAGAADOAWpBAWoDAAAgAABIAAAiAW8JAWznAWuLAABYAWyBAWxDAAEEAAAGAAA2AW7fAW2LAADWAW6BAW5DAADmAAAGAAA2AADCAAE2AXRXAXAfAACCAXKJAXJLAXEhAADaAXIBAXHDAAAEAACIAACKAADYAXQhAXPLAXOnAABoAAESAADYAAEUAXfJAXeLAXZnAXYBAXXDAAAEAACIAAA2AXdBAXcDAAAEAACIAAA2AADYAAE2AAByAZdHAYoDAYFBAX2dAXnZAAA8AXpXAAAsAXxLAXsJAAAEAXwfAXvhAACOAADSAABEAX1hAX0fAACOAADKAACUAYEPAX5JAAAUAYDXAX8nAAAwAX-LAAAMAYCfAYBhAACOAACUAABEAAB6AAASAYnfAYcdAYJZAAA8AYTXAYMnAACGAYSPAYPhAAEcAYRJAABQAAAiAAAYAYbhAYaJAYXPAADcAYZLAAB-AACiAAAiAAEqAYmPAYlJAYgnAAAyAYihAADcAYkLAAAMAACUAAAiAAASAAD2AZOBAZBdAYsXAAAsAY2ZAY1LAYwJAABAAY0hAYzfAAA4AABEAABMAAAGAZAJAY_hAY-LAY7PAAAUAY9fAAB-AADIAAAGAABMAADAAZNPAZEJAAAUAZMXAZLLAZInAAAwAZKZAAAkAADUAAAGAAB6AAASAZcfAZbJAZaLAZXnAZUZAACwAZWXAACGAAAgAZZhAAB-AABMAAAGAAAiAAD2AaLdAaKnAaJPAZ0LAZrJAZkZAABYAZmXAABQAZofAAAyAZqhAABoAAAuAZtZAABYAZzfAZwXAACGAZyhAABoAADSAABEAZ-fAZ3XAACGAZ5JAAAyAZ9hAZ8ZAACsAAAqAACUAaIJAaHBAaGDAaDZAADyAaFXAABQAADKAAAGAAD2AABEAAByAACcAACQArANAjnFAc6lAa_HAaSdAACQAaUnAACcAaWPAAByAasLAajfAaaJAABEAacBAAD2AaeDAAAGAaiZAahXAADKAABQAADyAarXAaqJAanhAACUAapZAAAqAACsAAAyAACGAa2JAa1ZAawfAABEAa0XAazhAADSAABoAACGAABYAa-ZAa9XAa8fAa7hAAAuAABoAAAyAABQAABYAb1DAbQBAbDfAAD2AbFJAAAiAbHLAAAGAbLnAbKhAABMAAB-AbPZAbOXAAAgAACGAACwAbedAbTPAAASAbdJAbWXAAB6AbYLAAAGAbcnAbbZAADUAAAkAAAwAAAUAb0XAbrZAbiJAADAAbkhAABMAbmLAAAGAbqPAbpfAADIAAB-AAAUAbtLAAAGAbzJAbwhAABMAbyfAABEAAA4AABAAAAsAcZBAb4fAAD2AcEdAb7PAAASAb9JAAAiAcDnAcChAcBLAACUAAAMAADcAAAyAcYZAcPXAcIhAAEqAcKJAAAiAcOPAcNLAACiAAB-AADcAcXnAcSPAAAYAcWhAcVJAAAiAABQAAEcAACGAAA8AcpdAccPAAASAcoJAcfXAAB6AcnnAcmLAcjfAABEAclhAACUAACOAAAMAAAwAAAUAc5ZAc4XAcxLAcuhAACUAcwfAADKAACOAc3JAc0fAABEAc2hAADSAACOAAAEAAAsAAA8Af-HAc9PAAByAeHdAdiZAdPXAdCJAAE2AdELAADYAdKnAdHBAAA2AdJDAACIAAAEAdMBAAA2AdODAACIAAAEAdhfAdYJAdThAAEUAdVLAADYAdXnAAESAABoAdaLAADYAdghAddBAACKAdfDAACIAAAEAADaAACCAd2XAdlJAAE2AdvnAdofAADCAduLAdrBAAA2AdtDAAAGAADmAADWAd1LAdyBAAA2Ad0DAAAGAAEEAABYAeGfAeFhAd-JAd7BAAAiAd9DAABIAAAgAeELAeBBAADOAeDDAAAGAAAgAAAqAABCAACCAfLJAeqLAehfAeMhAAB-AegZAePBAAAiAeXTAeSDAAAGAeUXAAAqAeWnAAESAAEaAefVAeaDAAAGAecXAAAqAeenAAESAAEaAAAOAABCAepXAekZAAAqAemBAAAiAeoDAAAGAADmAACCAfKhAfBfAe2TAevBAAAiAe1ZAeyDAABIAe0XAAAuAAEMAACqAfAVAe_ZAe6DAABIAe8BAAAiAe-XAAAuAAEMAACqAAAOAfJXAfIZAfFBAAAiAfHDAADAAAE0AACqAACCAABmAf1LAf0fAffTAfWBAfRhAADOAfVZAfUXAACiAABQAABCAfYDAAAGAfeZAfdXAfchAAAuAAEAAABQAADyAfzVAfqhAfjBAADOAflDAAAGAfpZAfoXAAAuAABQAADyAfyZAftDAAAGAfxBAfwXAACiAABQAAEAAABCAAAOAACWAf9fAf8hAf7ZAf6XAAAuAABQAACqAABmAACWAheDAgRBAgCLAAAGAgEJAAAiAgMfAgHhAACOAgLZAgKXAAAgAADaAABCAgQZAgPXAAAgAACCAADWAg7dAgqXAgZZAgWJAADAAgYPAAC2AAAUAgjJAgihAgdnAABaAgfLAAAGAghPAABQAABYAABCAglLAAAGAgpnAgofAADCAADWAABSAg6nAgzZAguPAAC2AgyJAgxfAADEAACCAAAUAg5hAg2LAAAGAg4PAAA0AAAkAABCAAAwAhdXAhSZAg_JAADAAhRPAhITAhDLAAAGAhHhAhGfAAAuAABKAAC6AhQVAhLLAAAGAhPhAhOfAAAuAABKAAC6AAAOAAAUAhULAAAGAhcJAhbhAhaPAhZfAABIAABKAACqAABCAABAAAAsAi2dAiXnAiAfAhxPAhkJAAAyAhqhAhnLAABoAhpBAAEGAAAEAhsXAADCAhwZAhvLAACqAADaAABCAhzXAADCAh7JAh6LAh3hAAB-Ah5ZAADGAABCAAAMAh_ZAh-hAACsAAD-AAAeAiMZAiDhAACsAiHJAiGBAAAiAACOAiLLAiKPAACqAADcAAB-AiQJAiPBAAAiAADmAiWPAiVhAiULAABoAADWAABCAAEgAi1ZAiqXAihLAicJAAAqAiePAACqAigBAACiAAAUAipPAikJAABQAiofAinhAAAuAADgAADeAAAMAi0BAizfAiwLAivhAADOAADgAiyJAAAiAADiAACCAAAwAABgAjmZAjfBAjehAjNfAi8LAADOAjMPAi_nAAEGAjFTAjCJAAAiAjEXAAAuAADiAjLVAjIJAAAiAjKXAAAuAADiAAAOAAAMAjdXAjQJAAAiAjcPAjTnAAEoAjXTAjWLAACiAADeAjbVAjaLAACiAADeAAAOAACWAACCAAC-AjlXAjkhAjjfAAAuAABKAAC-AAAsAAA8AnTlAmmHAkpdAjwJAjtBAACAAjvXAAB6AABcAkIDAjzPAAASAkDnAj2hAAC-Aj-BAj5fAABKAj7ZAACIAj9LAACyAAB-AkAZAACIAkCLAACyAABqAkHBAkGfAABKAAAyAAECAkaBAkLfAABKAkVnAkOPAAASAkQXAAA2AkUhAkTLAACUAACaAACoAkZLAkYPAAASAAAyAACeAkoLAkdPAAASAknnAkmZAkhhAACUAklfAkkXAADCAABcAACOAACuAAECAAAEAlTnAksPAAAYAlCDAk3JAkwLAACyAkyBAACEAk2ZAk1XAAE4AABcAACqAk5LAACyAlBBAk8hAADgAlAXAk_ZAAAgAACqAABQAADuAlSLAlLJAlKZAlHXAAAqAlJBAACEAABcAACuAlRBAlQXAlPZAACmAACuAABQAADuAACMAl_PAlsDAlXhAAD8AljfAliZAlbXAAEwAlhBAleJAAAUAlgLAAAMAABWAABcAACsAlrXAlqZAlnJAAAeAlpLAAAMAAB-AACsAACGAl-hAlvLAACUAl3JAl0XAlzZAADSAACuAl2fAABEAACGAl9ZAl8XAl7fAAAuAACeAACaAACuAACkAmTJAmKLAmDhAACUAmFfAABEAmJXAmIZAAAqAACsAACGAmSZAmPXAmOhAADSAABoAmRfAABEAACGAABYAmdLAmcBAmbfAmYDAAEkAmahAACUAACkAAAyAADuAmlZAmkXAmjBAmiDAAAgAACMAADuAABQAABYAnSdAmpPAAASAnRnAm-JAmtXAAB6Am3LAmwfAABEAmyhAACUAm2BAm1DAAAEAACoAABcAm9ZAm6hAACsAm8fAABEAADoAABeAnQXAnJZAnCfAADCAnEhAACsAnIBAnHDAAAgAADcAAAUAnPLAnMfAADCAnOhAACUAAEOAABeAADqAAACAAAAAp9HAo6DAoHBAnsZAnZXAAAgAnbdAACIAnrfAnkJAnfPAAAUAnhLAAAEAnjhAACOAABmAnqPAnnLAAAMAnphAACOAADaAABQAACCAn6LAn5hAnwfAACOAnyPAAAMAn0JAAAEAn4XAn3dAAA2AACWAACCAABCAoGhAn9fAACOAoFJAoAPAAAUAoEXAoDdAAA2AACqAACCAADWAABCAo5fAoaPAoLLAAAMAoTJAoSXAoPZAAAeAoRhAADcAABCAABcAoZZAoYhAoXXAAAuAABcAAEuAABqAoodAodZAACIAonhAoinAohXAADCAABcAomJAolLAAB-AABYAAECAABCAo4JAoxhAosLAAB-AowZAovXAAAuAABcAACqAo3ZAo2LAo1XAAAqAABcAABmAABCAADuAAD2Ap8ZAp7hApofApDdApAXAAAuApCBAACKAABcApVLApGJAAB-ApSPApJBAACYApNTApMXAAAuAABcApRVApQXAAAuAABcAAAOApUXAAAuAABQApnPApkJApdTApaBAAAUApcXAAAuAABcApjVApgBAAAUApiXAAAuAABcAAAOApmXAAAuAAB4AABsAp6XAptdApsBAAA2AAD2Ap1PAp0BApxLAAAkApzJAAAUAAB8AAD2Ap5LAp4JAAAqAACWAABsAACCAABMAACuAq_dAq-nAqffAqQhAqDXAADCAqFZAACsAqLPAqKBAqJDAACOAACuAABcAqPBAqODAACOAACuAABcAqSXAADCAqeZAqZJAqWLAADGAqYPAAAyAADsAqdLAqcPAACqAADqAADaAABCAqvhAqiZAACsAquXAqpJAqmLAABWAqoPAABQAABeAqtLAqsPAABoAAEeAADWAACCAq9ZAq8XAq3PAq0JAABQAq2LAACqAAB-Aq7JAq6LAAAqAADsAAEeAACCAABCAAACAAAAAwwJAvXPAtSLArvdArYlArHhAABmArJfAACWArLXAABQArTDArOHAAAMArQFAABsArSBAAAEAABcArXBArWZAACqAAAuAACOAraXAABQArufArdnAAAyArlHArgBAAAUAriDAAAMArkhAAB-AAEaArtFArsBArphAAB-ArrZAACqAABCAAAwAAACAACCAspHAryDAAAMAsChAr1fAAB-Ar_XAr4ZAAAqAr-FAr7lAADsAr9BAAAUAADmAACuAsBnAABoAACGAsgZAsFXAAAqAsZfAsWFAsJlAAEeAsPTAsMBAAAUAsOnAAAyAAEaAsVVAsSBAAAUAsUnAAAyAAEaAAAOAsYnAAAyAACkAsfnAseFAsdlAACcAACCAACoAACGAsoFAslfAsklAAEeAABCAsnBAAAUAACOAACuAtRFAs-BAstDAAAEAs9ZAs2hAsxfAAB-AszXAAAqAs1nAABoAACGAs8lAs5fAAD2As7XAAAqAAEcAAC-AAA8AtQXAtBZAAAqAtJhAtIDAtFfAAB-AtHlAABMAABKAAA8AtPDAtOfAtNlAAB8AABCAAA4AAA8AAAsAAAAAuUHAt_lAtiFAtXdAACQAtZnAACcAtbfAAEeAthXAtgZAtfhAAEmAAC0AAA6AACGAt-DAtrdAtmhAAC-AtoXAABQAtqfAACWAADwAt1hAtufAADcAtyXAtxZAAAeAAA6At0nAADgAACGAt9ZAt4XAAAeAt8fAt7nAAAyAAC0AADwAAA6AAAGAuThAuKfAuDDAADcAuJZAuGXAAAuAuIBAAAUAAD4AAA6AuSXAuNBAAAUAuRDAuQZAAAeAAA6AAEkAACCAACUAu0dAufnAuYfAAAyAuaXAABQAueZAudhAACsAADwAAA6AunlAumFAujXAABQAulfAACWAACGAAACAupXAABQAuzhAuyBAuxFAuwfAuvDAACOAACyAACCAAACAAAwAACUAvWDAvVFAvIXAvHZAvAlAu7fAADIAu9hAABMAu_nAADMAAC0AvGhAvDfAAAuAvFBAAAgAABKAACUAAA6AvUBAvPfAvMhAACOAvOlAAD2AACUAvThAvSlAABMAACCAADwAAAsAAAAAADQAwRLAwQdAwPnAvwZAvdXAAAqAvnHAvklAvhFAACQAvjBAACSAABcAvmfAADGAACCAvpfAADGAvvBAvshAACsAvuDAAAEAAD6AABUAwIlAv9HAv0FAACQAv8DAv3hAAC-Av5BAAAEAv7fAADeAAEIAACuAwHFAwGDAwBhAABMAwDXAAB4AwFBAAAEAABUAAB2AAByAwOhAwLXAABWAwNfAAB-AACCAABCAAAKAAAIAwvdAwunAwjHAwelAwXFAACQAwdDAwahAAC-AwcZAACIAAA6AAAGAwiZAwhhAACsAACUAAA6AwtZAwmhAACsAwsDAwrFAwqlAADUAACUAAByAAAMAAA6AAAKAAAIA0WXAzDnAxudAxPZAw2hAACsAxMlAxDFAw6HAACQAw8DAADUAw-fAADCAxCPAxBLAACqAAB-AADcAxLBAxGHAAA2AxIDAAAgAxKfAADCAABIAAAiAxOfAADCAABEAxrlAxeFAxTHAACQAxVfAADCAxdhAxYDAABMAxcPAxbLAABmAAA6AAB2AAEKAxqBAxhHAAA2AxpPAxoLAxlhAABmAxnfAADCAAEKAAA6AAByAAAiAxtfAADCAABEAyaHAyHlAxyFAACcAx-DAx9BAx2hAADgAx4ZAAAgAx8LAx7PAAAMAAAIAAA6AAAiAyGZAyFLAyEPAyDBAAAkAAAiAAAIAAAGAACuAyZPAySLAyLhAABoAyNDAAAMAyRZAyQBAAAkAAEYAABCAyYZAyXfAyWhAAAuAACUAABEAAA6AAAIAzCBAyvDAymlAylFAygZAAAgAyihAABMAykfAAD2AAEKAAAAAyuPAypZAAAgAythAysLAABoAAA6AABCAAAIAzBZAy4lAy3FAy0hAAEqAy2fAAD2AAEQAAAAAzAPAy_hAy-FAy9fAAAuAABEAAAAAAC-AAAIAAA8AABiA0VPA0ALAzbHAzIDAAAMAzQhAzPfAzMBAACYAzOZAAAuAABwAACgAzaBAzTZAAAkAzZFAzYfAzXdAAA2AACsAACgAACkAAEWAz_FAzulAzjdAzgDAABsAziZAACqAABgAzpZAzoBAznfAAD2AACgAABiAztDAzshAABMAACsAAA8Az-BAz3ZAz2fAzzhAAAuAz1DAAAgAADgAABEAz9hAz8fAz7DAACOAABgAABEAABCAACEAAACA0UZA0PDA0OfA0FBAAAgA0NFA0IlAADIA0MHA0LhAAAuAACUAACEAAAiAACgA0ThA0SfAAAuAACgAAC0AAA6AAAKAABO"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0691
