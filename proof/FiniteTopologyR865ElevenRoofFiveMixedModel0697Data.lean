module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0697

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1216, 1792, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 129, 130, 136, 144, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [65], [66], [129], [72], [136], [260], [513], [130], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278540, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨24768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24742, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532646, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7568, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨7482, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨6966, ⟨[(1,6), (3,6), (0,7), (1,7), (2,8), (3,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨6992, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨10320, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨286032, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1548, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨13760, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨98352, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532492, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10245, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨18576, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589932, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18524, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283392, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨327686, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327776, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21440, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327852, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨189776, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294992, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨222560, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨169984, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116746, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197472, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨202906, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨295011, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨189795, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399516, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨295068, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [72]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164707, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨399365, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨164688, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨294917, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨222547, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197459, ⟨[(0,6), (1,6), (0,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨165264, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨176133, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨208902, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280656, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨730451, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116896, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216368, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216323, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨184329, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨198048, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨534672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198035, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨311440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217098, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217196, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116844, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189328, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197945, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨222009, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24665, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278694, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7433, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨1625, ⟨[(0,6), (4,6), (0,7), (3,7), (3,8), (4,8)], [65]⟩⟩,
  .edge ⟨202800, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨313344, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨202755, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (3,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨344224, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197898, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨278720, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197429, ⟨[(0,6), (3,6), (0,7), (1,7), (2,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨24682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197382, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨278634, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6917, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1685, ⟨[(0,6), (3,6), (0,7), (4,7), (3,8), (4,8)], [65]⟩⟩,
  .edge ⟨532569, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786521, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598022, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨590022, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116934, ⟨[(1,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨656320, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183232, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183552, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578384, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨98473, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨608304, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨608342, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨98390, ⟨[(1,6), (3,6), (0,7), (3,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨598112, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨565328, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨175552, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨165129, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨164613, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨105738, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨105888, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨98458, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨10339, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨337923, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨105222, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨164764, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [72]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7068, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨197548, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨105388, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨208992, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨793488, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨327733, ⟨[(0,6), (3,6), (0,7), (1,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨7621, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344121, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26682, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337968, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨11834, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨329226, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨294966, ⟨[(1,6), (3,6), (0,7), (1,7), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨13580, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨394508, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311354, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308538, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨341258, ⟨[(1,6), (4,6), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨165178, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨404794, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨404745, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨296506, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7587, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨164662, ⟨[(1,6), (3,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨21414, ⟨[(1,6), (3,6), (1,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119702, ⟨[(1,6), (3,6), (0,7), (4,7), (2,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21397, ⟨[(0,6), (3,6), (0,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1642, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨108640, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨110090, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99930, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨176208, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨26787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311459, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202838, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197996, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨7516, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [72]⟩⟩,
  .edge ⟨165212, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [72]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨111962, ⟨[(1,6), (4,6), (0,7), (3,7), (2,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13674, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1702, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨99990, ⟨[(1,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨100005, ⟨[(0,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨165283, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨202921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨24725, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99945, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨197578, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨7113, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨105312, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨532586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198086, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨176284, ⟨[(3,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨164809, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7011, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨98405, ⟨[(0,6), (3,6), (1,7), (3,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨105926, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨165317, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨202853, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨209098, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨10294, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨105418, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344211, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105836, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨557148, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184412, ⟨[(3,6), (4,6), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21260, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118368, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183052, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18490, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557114, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591366, ⟨[(1,6), (3,6), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608259, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨20022, ⟨[(1,6), (3,6), (0,7), (1,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19973, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608357, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨611078, ⟨[(1,6), (3,6), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589971, ⟨[(0,6), (1,6), (0,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557219, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591456, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨611168, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨558691, ⟨[(0,6), (1,6), (1,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578403, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨183146, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21354, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674614, ⟨[(1,6), (3,6), (0,7), (1,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨216421, ⟨[(0,6), (3,6), (1,7), (3,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222470, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189701, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123045, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123030, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨302528, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨394688, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨301824, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨184517, ⟨[(0,6), (3,6), (3,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨399440, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨394602, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨335194, ⟨[(1,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399459, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨399561, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨334595, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨10441, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨338089, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨334746, ⟨[(1,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨338074, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329376, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨175466, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨176329, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨565253, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨923792, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793861, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BUWlAnLdAMMHAAFFAAACAFFNAAIPAADCABcDAALLAADKAANhAADOAAzfAAQXAAC4AASBAAE6AAUJAABWAAkTAAXVAACEAAdRAAaZAABIAAcjAABiAAC2AAjjAAiZAAhbAAB-AABAAAAYAACUAAsRAArVAAojAABcAAqZAAAmAAC2AADQAAyZAAxjAAwbAAB-AABAAADEAADMABbJAA2XAACGAA6BAA5nAADWAAA8ABKTAA9VAACEABDRABAZAABIABCjAABiAABaABJjABIZABHbAAB-AABAAAEEAACUABabABTZABOjAAB-ABSRABRVAAAmAAFoAAD-ABZRABYVABXjAABcAABaAAFoAADMAABAAAA0ADaBABfXAAAqABpJABinAADWABkbAACsABohABnLAABMAAAQAADYACNVABsTAACEAB-jABvRAABcAB1ZABybAAB-AB0nAACSAACWAB9LAB8bAB5fAAE6AB7hAABMAAEMAAAyAAAcACAfAAE6ACILACDhAABMACHRACGZAAAmAABaAADIACMRACLZAAAmAABaAAFCACxnACQfAACYACiLACThAABMACbjACWZAACSACaRACZTAABiAAFmAAAYAChRACgZACfTAABIAAFmAABaAAB8ACqjACpTACmRAABiACoZAACSAAAYAAFkACwRACvZACuTAABIAAFkAABaAAB8ADZbADIhAC9jAC2ZAAB-AC4LAABMAC8RAC7TAABiAAFkAAAYADHRADALAABMADGTADDZAAAyADFfAAE6AABaAAFkAADgADYTADTRADMZAAAyADSLADPfAAE6ADRjAABiAABaAAA8ADXjADWZAAB-AAAYAADgAAGkAACWAEIfADdXAAC4ADfJAABWAEHbAD2TADjVAAAWADtRADmZAAAyADsLADphAABMADrjAABiAAC6AAAGAD1LADwhAABMAD0jADzZAAB-AAAYAACaAAAGAEGLAD5hAABMAEFVAEARAD9ZAAAmAD_jAABcAAC6AEEZAEDjAAB-AADIAADMAADQAAAGAABAAFEhAELLAABMAE1bAEiTAEPVAAAWAEZRAESZAAAyAEYJAEVXAAAiAEXjAABiAABaAAAGAEhjAEgJAEdXAAAiAEfZAAB-AAFAAAAGAAFqAE0JAElXAAAiAEtZAEojAAB-AEsRAErVAAAmAAFkAAD-AEzRAEyVAExjAABcAABaAAFkAADMAAAGAFDnAE-TAE5VAACEAE9XAE8JAACGAAAGAABAAFCJAFBXAACGAABAAAAGAAAQAAA6AIrBAFIfAAE6AGEhAFLDAADOAGDLAFOPAAC-AFmVAFRTAACEAFZRAFUXAAAqAFWjAABcAFYZAAAmAABaAFbJAAEgAFjbAFijAFfXAAAqAFhZAAB-AAAeAAB0AFlXAAAqAAAiAF8bAFpXAAAqAFzjAFyTAFtRAABiAFvZAAB-AFxJAAEgAAAYAAAsAF5RAF4TAF3ZAAAyAABaAAAsAF7JAAEgAAB8AGCnAF_JAAEgAGBXAAAqAAAiAAAMAAAIAHybAGxTAGIVAAAWAGKXAAAqAGeZAGNRAAAyAGPjAAB-AGXPAGSJAABoAGWDAGVLAAASAAA0AADyAGdDAGcLAGbJAAAGAAB8AACUAAF6AGwjAGhRAABiAGpPAGkJAABoAGoDAGnLAAASAAA0AADyAGvDAGuLAGtJAAAGAAAYAAEEAAGEAABaAGzXAAAqAHhDAHKLAG3PAAASAHBjAHAVAG7RAABcAG9ZAAB-AG_JAAAGAAAeAAAsAHHRAHGVAHFZAAAmAABaAAAsAHJJAAAGAAB0AHWjAHNZAAB-AHVRAHQVAABcAHUPAHTJAABoAAA0AAAsAAF2AHgRAHfZAHaVAAAmAHePAHdJAABoAAA0AAAsAABaAABgAHtRAHoVAHlZAAAmAHnjAABcAABaAHsPAHrJAABoAADyAAAsAHxjAHwZAAB-AAEMAADIAIknAIhJAH2XAAAqAIKjAH_VAH6RAABcAH8TAACEAH-ZAACSAAAyAIJLAICPAABoAIEZAACSAIIRAIHTAABiAAAsAAAuAAFMAIgLAIVTAIOVAACEAIQPAABoAIURAITZAABIAABaAAD6AIfRAIYDAAAGAIeZAIbPAABoAIdVAAAmAAAsAABaAAD4AAFMAIjXAAAqAAAiAIqLAIpJAIoDAAAGAADYAAD2AAD0AKLDAIuhAADOAJWfAIxXAAC4AJVJAI0LAAEwAJUbAJFTAI4VAAAWAI-RAI7ZAAAyAI9jAABiAAGIAJAPAACcAJEjAJDZAAB-AAEeAACUAJHPAACcAJTVAJORAJLZAAAmAJNjAABcAAGIAJSjAJRZAAB-AADMAABgAAAsAABAAAC8AKKLAKFbAJuTAJbVAAAWAJtJAJeXAAEiAJkRAJhZAAAyAJjjAABiAABaAJqjAJnZAAB-AJpPAAASAAEeAJsPAAASAAGGAAC8AKEJAJxXAAEiAJ7jAJ0ZAAB-AJ6RAJ3VAABcAJ5PAAASAAAsAADMAKDRAKCZAJ_VAAAmAKBPAAASAAAsAABaAAD-AAC8AKJJAKIXAAGgAABAAAC8AAGCAL5bALCTAKPVAAAWAKpfAKSXAABOAKoJAKdRAKWZAAAyAKYjAABiAKchAKbLAAA0AAAIAAC6AKfPAACcAKnLAKihAAA0AKmjAKlZAAB-AAEeAAF6AAAIAAC8ALBhALALAK1RAKuZAAAyAK0JAKxXAAEkAKzjAABiAABaAAC8AK3PAAC-AK_jAK6ZAAB-AK-JAK9XAAEkAAEeAAC8AAGGAAAIAAA6ALefALFXAABOALdJALIPAACcALcVALTRALMZAAAmALOjAABcALShALRLAAA0AAAIAAC6ALbLALWhAAA0ALajALZZAAB-AADMAADIAAAIAAAsAAC8AL4hAL3LALiPAAC-AL2JALtjALmZAAB-ALoXAAEkALsRALrVAABcAAAsAADMAL1RALwXAAEkAL0VALzZAAAmAABaAAAsAAD-AAC8AAAIAAA6AMFnAMEXAL9fAAA2AMDJAMChAMBLAADuAAAIAAA6AAC8AABAAMLhAMKLAMJPAAC-AAAMAAAIAADYAYGPAMPNAADCAP3fAMSXAAC4AOGFANHDAMWLAACwAMYhAABKAM-bAMtTAMcVAAAWAMeBAAB2AMmRAMhZAAAyAMjjAABiAMlJAACcAAC2AMsZAMpjAAB-AMrJAACcAACoAACyAMvBAAB2AMxJAACcAM9VAM4RAM1ZAAAmAM3jAABcAAC2AM8ZAM7jAAB-AABgAAAeAAC0ANCTANBJAACcAAAiANGnANFJAACcAAAiAAD0ANJBAAB2AN3bANkVANNTAAAWANZRANQjAABcANSZAAAmANYhANVLAAC-ANXJAACcAAAGAAC6ANbJAACcANjLANehAAC-ANiZANhjAAB-AAB6AAAeAAAGANmJAACcAN2LANphAAC-ANxRANwTANtZAAAyANvjAABiAAC6AAC0AN1jAN0ZAAB-AACyAADAAAAGAOFLAOEnAOBVAN8hAAA8AN-TAACEAOAJAACcAAAiAODJAACcAAAiAADUAAEIAPybAO_TAOKVAAAWAOmRAONjAABiAObLAOQhAAC-AOSZAAAyAOYDAOVBAAFWAOXJAACcAAC8AOaJAACcAAFYAOdZAAAyAOfJAACcAOlhAOkBAOjDAAA6AAAIAAC8AAC2AOoJAACcAO0LAOzBAOsDAAFWAOuhAAC-AOyjAOxZAAB-AAFcAADAAAC8AO-ZAO3jAAB-AO9hAO8BAO7DAAA6AAAIAAC8AAFaAAFcAPVLAPCJAACcAPUBAPFDAAFWAPHhAAC-APTVAPORAPLZAAAmAPNjAABcAAFYAPSZAPRjAAB-AADIAAAeAAAoAAC8APxVAPkRAPZjAABcAPbJAACcAPdZAAAmAPjhAPiBAPhDAAA6AAAIAAC8AAC2APmJAACcAPwZAPpjAAB-APvhAPuBAPtDAAA6AAAIAAC8AABgAAAeAAAoAP2nAP1JAACcAAAiAAA-AWhnASuVAP7TAACEARThAP-LAAA8AQmjAQBRAABcAQDZAACSAQTDAQMJAQHBAAGQAQJFAABKAQLXAABCAADMAQSXAQPBAAGmAQRFAABKAAC8AAAeAQdXAQWJAABCAQcBAQbFAQabAABAAAAyAAAIAAAGAQlBAQkJAQjFAQibAAFuAAAyAAAIAAAeAAGAAQ-JAQpXAABCAQzDAQsBAAGQAQuFAABKAQyRAQxZAAAmAABaAAD-AQ3RAQ2ZAAAmAABaAQ9BAQ8bAQ7FAAFuAAAIAAD4AABwARSRARBZAAAmARRbARKDARFFAABKARJBARIXAAEKAABaAAC8ARQBARPFAROXAABAAABaAAAIAAAGAAFSAAB0AR_jARWRAABcARYZAACSARsXARbJAABCARrLARkDARfFAACwARjBARibAAFUAAAyAAC8ARqBARpFARobAABAAAAyAADyAAA6AAA0AR-LAR3FARwDAACwAR2JAR1BAR0bAAFuAAAyAAA6AAAeAR9BAR8JAR7DAAAGAAEMAAAeAADMAAF2ASXRASCZAAAmASWXASFJAABCASVLASOFASJDAACwASNBASMbAABAAAFSAAA6ASUBASTDASSbAAFUAAFSAADyAAC8AAA0AABaAStLASiDASbFAACwAShJASeXAABCASgBAAAGAAD-AAB0ASsJASlXAABCASrFASqBASpbAAFuAAD4AAA6AADIAAB0AABgAUaLASxhAAA8ATfDAS0FAACwATGJAS3XAABCAS5BAAAGATFTATAZAS9RAABIAS_jAACSAAD8ATERATDjAABiAABaAACyAAAoATeTATTRATKZAABIATMjAABiATSbATRBATQXAAFUAABaAAC8AAFSATdjATWZAACSATcXATbBATabAAFUAAEsAAC8AAFcAAFeAAAoAT9JATiXAABCATwZATljAACSATvRAToTAABIATuBATtFATsbAAFuAAFOAAAoAAA6AADAAT8RAT7jAT0TAABiAT6BAT5FAT4bAAFuAAFOAAAoAAA6AABaAAECAUZTAUMjAUBZAACSAUDRAABiAULFAUKXAUJBAUIbAABAAAFgAAA6AAECAADyAUYRAUPZAABIAUXFAUWXAUVBAUUbAABAAAFSAAA6AABaAADyAADAAAFQAVqJAUdXAABCAVJhAUwDAUhBAAGQAUjFAABKAUvTAUqZAUnRAABIAUpjAACSAAD8AUuRAUtjAABiAABaAACyAAAoAVITAU9ZAU0RAABIAU2jAACSAU8BAU7FAU6bAAFuAAHwAAAIAAD8AVBRAVAjAABiAABaAVHbAVGBAVFFAAFuAAAIAACyAAFiAAFKAVjTAVYZAVNRAABIAVPjAACSAVXBAVWDAVVFAVUbAAFuAAFMAAFaAADAAAD8AVijAVbRAABiAVhFAVgBAVfbAAFuAAFMAACyAAGSAABaAVpBAVobAVnFAAFuAAAoAAFMAAFwAWCDAWBhAVuFAABKAWABAVxXAAGmAV5ZAV0jAACSAV4RAV3TAABIAAAoAAFeAV_RAV-jAV9TAABiAAAoAABaAAFcAAC8AAA0AWgTAWTRAWGZAABIAWIjAABiAWShAWRbAWQBAWPFAWOXAABAAABaAAAIAAAGAAFSAAA0AWfjAWWZAACSAWeXAWdFAWcBAWbbAABAAAFiAAAGAAAIAAAaAAE2AAFKAX1bAXOFAWzDAWmLAAAOAWyBAWphAABKAWvTAWsVAAAWAWuJAAFuAAA0AWxJAAFuAAA0AACYAXNBAW2JAAFuAXITAW5VAAAWAXBRAW8ZAAAyAXALAW_hAAC-AAA4AAGiAXHjAXGLAXFhAAC-AAA4AAGiAADgAXMLAXLhAAC-AAA4AAGiAACYAXihAXhJAXaVAXTTAAAWAXVLAAC-AXZBAXYDAAGQAAAIAACYAXgBAXdDAAGQAXfLAAC-AAAIAACYAAGUAX0JAXtVAXmTAAAWAXsBAXrDAXqLAAAGAABEAAA4AACYAXzLAXyDAXxBAAAGAACYAAA4AABEAAGUAYFJAYEFAX_LAX-BAX7hAAC-AX9DAAAGAAA4AACYAYDhAYCDAABKAAF4AAD0AAA-AAD2AeSNAarJAYKXAACGAYMfAABWAZUBAYThAYQDAAEaAYSLAABMAAASAYvVAYWTAACEAYcRAYZjAABcAYbZAAAmAABaAYeFAAC8AYoDAYhLAAAGAYnjAYmZAYlnAACSAAA8AAEUAAESAYujAYtnAYsZAACSAAEMAAA4AADIAZDDAYyLAAAGAY8RAY5TAY2ZAABIAY4jAABiAABaAY7FAAC8AAAoAZCjAZBZAZAnAACSAAA8AAEEAACUAZTnAZORAZLTAZIZAABIAZKjAABiAABaAZNFAAC8AAAoAZSZAZRjAACSAADAAAECAAA4AaqnAZ7VAZYTAACEAZqjAZbRAABcAZdZAACSAZpFAZkhAZhDAABKAZjLAABMAAASAZoDAZnLAAAIAADsAAA6AADMAZ6ZAZtRAAAmAZ5FAZ0hAZxDAABKAZzLAABMAAASAZ4DAZ3LAAAIAADsAAA6AAD-AABaAaPhAZ-LAABMAaKRAaFTAaCZAABIAaEjAABiAABaAaJFAaIDAABKAAASAAAoAaOZAaNjAACSAAD8AACyAadZAaSjAACSAacRAaVTAABIAabDAaaFAaZLAAAIAADsAAAoAAA6AAD8AapRAaojAahTAABiAanDAamFAalLAAAIAADsAAAoAAA6AABaAACyAACYAcZLAauhAABMAcYBAbZfAayXAAC4Aa0DAABmAbYnAbHVAa4TAACEAbAjAa7RAABcAa9ZAACSAa_FAAB2AAEQAbCFAAB2AbGZAbFRAAAmAADIAABkAbJFAAB2AbRZAbMjAACSAbQRAbPTAABIAAAoAADAAbXRAbWjAbVTAABiAAAoAABkAAAYAAA4AcXDAb8VAbdTAACEAbxjAboZAbhRAAAmAbjXAAHgAblbAAB-AbnnAACSAACWAbqRAABcAbwbAbtFAAAIAbvXAAEIAAEQAAAyAbzFAAAIAb7RAb2ZAAAmAb6bAb5XAAEIAABaAAF8AAEOAb-FAAAIAcKRAcJTAcCZAABIAcEjAABiAcIbAcHXAAEIAABaAAF8AAAoAcWjAcRZAcObAAB-AcQnAACSAAA-AcVbAcUXAAEIAAAYAAEsAAB8AAEGAABoAeRDAeQBAdnhAceFAABKAc4XAchfAAA6AczVAckTAACEAcsjAcnRAABcAcpZAAC6AcrbAAEKAAAyAcubAAEKAcyRAcxZAAAmAAF8AAEOAc1bAAEKAc3nAAGmAAA-AdSVAc7TAACEAdDRAc-jAABcAdAZAAAmAdCfAAA6AABaAdRZAdKbAdHjAAB-AdJfAAA6AAEOAdQnAdNfAAA6AdPjAACSAAD4AAA-AAEQAdcRAdbTAdWZAABIAdYjAABiAdafAAA6AABaAAAoAdmZAdjjAdgbAAB-AdinAACSAAA-AdlfAAA6AAB8AAAYAePfAdqXAAC4AeOnAd9VAduTAACEAd2jAdxRAABcAdzZAACSAd1FAAB2AAEQAd4FAAB2Ad8RAd7ZAAAmAAC2AAESAd_FAAB2AeHZAeCjAACSAeGRAeFTAABIAAAoAACUAeNRAeMTAeLjAABiAAC2AAAoAAAYAAA8AAA0AABoAAASAkcnAhhVAeWTAACEAfoRAeZjAABcAfHXAecfAAA2AfGFAezBAegZAAAmAeqhAejDAABKAepLAemJAADuAeobAABAAAFSAAASAesbAABAAeyDAexJAewLAAAGAAEWAAFSAAGKAe7hAe2DAABKAe6JAe5LAADuAAASAABoAe9ZAAAmAfFDAfEJAfDLAfCbAAGMAAHyAADsAABoAAA6AAAgAfJZAAAmAfPBAfOFAfNfAAB2AABaAAAgAfnbAfchAfbFAfUDAABKAfaJAfZLAfYfAAA0AABaAAASAABoAAAgAfmLAflDAfkFAfjJAfifAAEqAABaAABoAAAgAAC6AAFsAAHmAgiXAfrfAAA2AgNjAgMFAf7hAfwDAABKAfyZAACSAf6LAf1JAADuAf5BAf4bAABAAAAyAABoAAASAgBBAf-ZAAByAgAbAABAAAAyAgLDAgEZAACSAgKJAgJLAgIbAAGMAAAyAADsAABoAAA6AAAgAghBAgYhAgXFAgSDAABKAgWJAgVLAADuAAASAAB0AAAgAggFAgfDAgeJAgdLAAAGAABgAAB0AAFyAAAgAAF-AhgFAhJBAgmfAAB2Ag4ZAgpjAACSAgxhAgsDAABKAgwJAgvLAAEcAAASAAB0Ag3JAg2LAg1DAAAGAAFyAABgAAB0AhAhAg_JAg8DAABKAg-LAAEcAAASAAAeAhIjAhHJAhGLAhFDAAAGAAGOAAF2AAAeAABaAhfZAhMjAACSAhWDAhVfAhUJAhRhAABKAhTLAAEqAABgAABoAAF-AhefAhdJAhcLAhbhAAA0AAFyAAASAABoAAF-AAF0AAAgAkbFAiUfAhlXAAA2AhnBAAB2AiTTAh-RAh9bAhsjAABiAhuZAAAyAh2DAhxhAABKAh1JAh0LAAEqAAFsAABoAh8JAh7LAh6hAAA0AAC6AAASAABoAAHmAiSZAiRbAiCjAAB-AiKDAiFhAABKAiJJAiILAAEqAACUAABoAiQJAiPLAiOhAAA0AADAAAASAABoAAHmAACyAAAsAjIhAiXDAABKAjHLAisJAibXAADuAidBAAEcAiljAikTAihRAABiAijZAACSAACyAAAsAirRAiqTAipZAABIAABaAAAsAAD8Ai6jAi5TAiwZAACSAiyRAABiAi4XAi3BAi2bAABAAAAuAABoAAAYAAAsAjGRAjFBAjETAi_ZAABIAjDXAjCbAABAAAFSAABaAAAsAABoAAB8AAASAjqjAjpTAjMZAACSAjORAABiAjgXAjbDAjUBAjTbAABAAAAuAjaJAjZLAjYbAAGMAAAuAADsAABoAjfBAjebAABAAAAuAAA6AjoLAjnJAjmBAjlDAAAGAAECAACyAAAYAAEEAAAsAkSRAkDBAkCTAjvZAABIAj9JAj4LAjzDAAAGAj3XAj2bAABAAAGKAABaAj8bAj7XAABAAABaAAEWAkBXAkAbAABAAAFSAABaAAAsAkRLAkQJAkJZAkITAABIAAAsAkPXAkODAkNbAAGMAAHyAAA6AABaAABoAADsAkaDAkZBAkYJAkXLAAAGAACUAAB8AAD8AADAAAAgAnKbAnJFAmCBAkhXAABAAlTTAkkVAAAWAk6RAknZAAAyAkxhAkqDAABKAksfAAB2AkwLAkvjAABiAABaAAASAkzfAAB2Ak5DAk4LAk3jAABiAABaAAA8AAA4AlGhAk9DAABKAlFLAlAJAAEcAlEjAlDZAAB-AAAYAADgAAASAlSjAlJfAAB2AlRDAlQLAlNJAAAGAlPZAAB-AAAYAAA8AAA4AADgAlrhAlWDAABKAlqVAlZfAAB2AljjAliLAldRAABcAlfJAAEcAlhZAAB-AAAeAAASAlpRAloLAlnZAAAmAABaAAASAADkAAAsAmBLAmADAlvfAAB2Al5jAl4VAlzRAABcAl1JAAAGAl3ZAAB-AAAeAAAsAl_RAl-VAl9ZAAAmAABaAAAsAADkAAA4AAA8AnIfAmpTAmGXAABOAmIVAAAWAmaRAmLZAAAyAmTDAmOhAABKAmSLAmRJAAEqAABoAAA8AmZhAmYJAmXLAAA0AAASAABoAAA4AmiDAmdhAABKAmhLAmgJAAEqAABoAAA8AmohAmnJAmmLAAA0AAASAABoAAA4AmrXAABOAnHVAm6DAm1RAmwhAABKAm0LAmzJAAEqAABoAAA8Am5ZAm4jAAB-AADkAAF0AnGhAnBRAnAJAm_LAAA0AAASAABoAnFJAnELAAA0AAASAABoAAA4AAAsAACYAAAgAAAMBD3bA0ynAqTNApcHAnRFAAAEAnTPAAAMAoFJAnWBAADSAnYfAABWAneLAnbhAABMAndDAAF4AAA6AnyTAnhVAAAUAnpRAnkjAABiAnmXAAAiAnoZAAAyAABaAnrXAAAiAnxhAnwZAnvjAAB-AADoAAAmAACKAn0XAAAiAoEVAn9RAn8hAn5ZAAAwAn7jAADgAABaAACKAoDZAoChAoBjAAB-AAD-AACKAADMAAGqAovLAoIDAAF4AoKhAABMAoeTAoNVAAAUAoXRAoQjAABiAoWXAoTfAABOAoVBAADUAAA6AABCAodXAoafAABOAocBAADUAAA6AABCAoiBAohXAADUAABCAouVAopRAooXAonfAABOAAA6AABCAotZAosjAAB-AADIAAFIAADQApFVAoyTAAAUApEXAo1BAADUAo9RAo8DAo5hAAA4Ao7fAABOAAA0AAAGApDDApAfAABOApChAAA4AAA0AAAGAABCApbXApIBAADUApaTApTRApMjAABiApOfAABOApSDApRhAAA4AAA0AAAGApVfAABOApZDApYhAAA4AAA0AAAGAADQAABCApePAAAMAqCJAphfAABWAp5hApkLAABMAp4DApnBAAEAAppFAABKAp1TApsVAAAUApyRApvjAABiApxXAAAiAAAqAp0XAAAiAAAqAp3XAAAiAAAqAAASAp7XAAAiAqBBAqADAp_LAAAGAACKAABeAAAqAqSXAqRBAqGfAABOAqMhAqJLAABMAqLDAAEKAAASAqQDAqPLAAEIAAA0AAEGAABoAABCAtnFAqWHAAAEAsABAqZfAAB2ArLDAqchAABKAqeXAABAAqwLAqhPAAAQAqtTAqkVAAAUAqqRAqnjAABiAqpJAAAGAABCAqsJAAAGAABCAqvJAAAGAABCAq-TAqzVAAAUAq5RAq2jAABiAq4ZAAAyAABaAq9jAq8ZAAB-AAAmAADoArGRArFVArCZAAAwArEjAADgAABaAAGcArKjArJZAAB-AAF2AABgArNXAABAArrTArQVAAAUArcRArTjAABiArbhArYLArXZAAAyAABaAraZAAAyAABaAABeArqhArlJArgLAAEcArkZArjjAAB-AADoAAAmArpLAroPAAA8AABCAAGgAABeAr_hAryLArvPAAA8ArxJAAEcAABCAr6RAr5VAr2ZAAAwAr4jAADgAABaAAFKAr-ZAr9jAAB-AAG8AAG-AABeAs4DAsDhAABKAs3XAseTAsNRAsIjAABiAsKZAAAyAsMfAABOAACQAsPVAAAUAsRfAABOAsXPAsULAAAQAsWJAACWAAA0AsdjAscJAsbLAAGMAADsAABoAAD8AsmPAshLAAAQAsjfAABOAslJAACWAAA0AsofAABOAs2VAsvRAsuJAstLAAGMAADsAABoAs1jAs0JAszLAAGMAADsAABoAAF-AAAsAAAqAtmXAtTTAtCRAs9jAABiAs_ZAAAyAtBfAABOAACQAtEVAAAUAtGfAABOAtSjAtLJAtKZAAB-AAAmAtRLAtQPAtPZAAB-AAAmAABoAAAGAAD8AtdPAtWJAACWAtYfAABOAtcLAtbhAAA8AAA6AAAGAtffAABOAtlLAtkJAtjhAAEkAAA6AABoAAASAAAqAxlTAtqVAAAUAvCXAuLRAtujAABiAtwfAABOAuEBAtzHAADUAt9DAt2hAAEKAt6JAt5PAACWAAAgAt8ZAAAyAAGWAuDPAuAJAACWAuCZAAAyAAGWAAAgAuKJAuHPAACWAuJZAAAyAAHWAAC8AuNfAABOAujhAuaPAuRJAACWAuZBAuUHAADUAuYjAuXZAAB-AAAmAAFeAAC8AuiHAudBAADUAuhjAugZAAB-AAAmAAGGAAAgAu1jAuwJAunPAACWAurBAuqHAADUAAAgAuvLAuuZAAB-AAAmAAGCAu0BAuzZAAB-AAAmAAC8Au9HAu4BAADUAu8PAu7JAACWAAC8AAGGAvBJAvAPAACWAAAgAAFeAwKRAvFjAABiAvzHAviDAvVBAvKfAACYAvSPAvNJAABoAvPLAAASAvRZAAAyAABaAvUZAAAyAABaAvXhAAA4AvfLAveJAvbZAAAyAvdfAAGiAABaAAC8AvhZAAAyAAGIAvoBAvlfAACYAvnZAAAyAABaAvqZAAAyAvyhAvxJAvwLAvvfAAA0AABaAAAIAAC8AAC6AwJJAv2ZAAAyAwChAwBBAv8DAv7PAAGwAAAgAwALAv_PAAA8AAAgAAAIAAAqAwIBAwHDAwGLAAAGAACgAACeAAAqAABGAxIHAwxPAwcBAwPfAACYAwXDAwSJAABoAwULAAASAwWhAAA4AAA0AwbjAwaZAAB-AAAmAADoAwihAwfDAAA4AwhLAAA8AAAIAwqLAwlDAAASAwpjAwoZAAB-AAAmAACOAwwjAwvDAwuZAAB-AAAmAAAIAAHCAxHZAw0jAAB-AxGfAw9hAw4DAAA4Aw8JAw7LAAA0AAAIAABCAw_BAACYAxFDAxEJAxDLAAGiAACUAABCAACOAADoAAAmAxkJAxjBAxUhAxPDAxOPAAGwAAAgAxTLAxSPAAA8AAAgAAAIAxcDAxXLAAAGAxbjAxaZAAB-AAAmAAFaAxijAxhfAxgZAAB-AAAmAABeAADAAAAqAABGAzdHAyWBAxpXAADUAx9PAx0DAxthAAA4AxvLAAASAxxfAACYAxzJAABoAAA0Ax8LAx3fAACYAx5hAAA8Ax7JAABoAADyAAAIAx_fAACYAyRRAyQVAyJhAyEDAAA4AyGjAADgAyIZAAAwAABaAyPJAyODAyNLAAAGAACKAADcAABCAAAsAyVZAyUjAAB-AADmAABQAzcJAypXAyaPAACWAycfAABOAykRAyjVAygZAAAwAyijAADgAAHWAAAsAyojAynZAAB-AABQAAD-AzbVAzERAy5DAyuhAAA4AywjAADgAy2LAyzZAAAwAy1fAAGiAABaAy4ZAAAwAAGIAy7jAADgAy9ZAAAwAzDhAzCLAzBfAAA0AABaAAAIAAC6AzaZAzRDAzIhAAA4AzOLAzLfAAGiAzNjAAB-AAD-AzQjAAB-AABgAzTjAAB-AzZfAzYLAzXhAAA0AADIAAAIAAD-AADMAAGqAAC8A0xPA0EXAzhJAACWAzjfAABOAzzjAzyVAzrhAzoRAADgAzqZAAB-AAGYAzxDAzuRAADgAzwZAAB-AAGYAADyAAAoA0DRA0CBAz7hAz4DAAEKAz6LAAA8AAAIA0BDA0AZAz_VAAAwAAAoAAGWAADyAAC8AAB0A0wVA0dRA0IjAADgA0KZAAAwA0UhA0TJA0SBA0PDAAGwA0RLAAA8AAAIAAAqAABGA0cfA0bDA0aBA0ZLAAGyAACgAAAqAACeAABaA0vZA0gjAAB-A0ufA0tBA0oDA0lLAAGyA0nhAAA6AABgA0sLA0rhAAA8AADIAAAIAAAqAAGeAAGYAAAoAAAgA-2XA5rZA02jAAB-A04fAABOA3IBA1rhA08DAAEKA0-FAABAA1WNA1BJAAAiA1THA1EPAAHmA1MRA1HTAAAyA1JLAABMA1LVAACyAAFkA1SVA1PLAABMA1RTAADiAAFCAAB8A1VLAABMAAGiA1mHA1lLA1aPAAHoA1gRA1dTAAAyA1fVAACyAAAsA1kTA1jVAADiAADgAADkAAAIA1qLA1pJAAEkAAGUAAAIA2ZRA1uFAABAA2CNA1xTAAAyA17HA10PAAHmA16LA13DAAEIA15VAACyAAGkAAA8A2BDA1-LAAEIA2AJAAAiAAA0AAA4A2SHA2FVAACyA2PDA2MLA2JPAAASA2LTAAAyAAAsA2OTAAAyAAG0A2RTAAAyAAGkA2YDA2XLA2WJAAAGAAGUAABEAAA4A2pNA2cJAAAiA2oLA2fDAAEIA2nHA2mVA2jFAABAA2lTAADiAADIAADgAAA4AAA0A2rFAABAA2_DA24LA2vJAAAGA23HA2yPAAASA22TA21VAADiAAB8AAB0AAGUA2-HA29TA28VAADiAADgAABgAABEA3HHA3GTA3FPA3EJAABoAADyAADaAADIAAA4A5qHA4fhA3uDA3fRA3OVAAE0A3WJA3RPAAHsA3TNAAAiA3VTAAAyAAAsA3YFAABKA3eNA3bPAAHYA3dTAAAyAADQAAC8A3hFAABKA3pNA3kPAAHYA3oVA3nTAAEoAAD-AADgA3tTA3sVAAEoAADgAAD-A4GLA3xNAABMA39RA36FA31TAAAyA33PAABSA35VAAEsAAAsA38JAAEkAAC8A3_JAAEkA4FTA4EVA4DFAAAoAAC8AADgAAB0A4SRA4RJA4KNAAAiA4MTAAAyA4QVA4PFAAEsAAAIAAG4AAAGA4YNA4XPA4WJAAAiAAAGAAGyA4eTA4dVA4cFAAAoAAAIAADgAABwA5pDA5QLA49RA4qVA4lNAAFiA4nJAAAaA4pFAAEsAAC8A40FA4tJAAGMA4vNAAAIA4xPAAASA4zTAAAyAAAsA42TAAAyA44PAAASA48JA47NAAAiAAAsAADQA5HFA5ANAAAIA5GVA5DTAAAoA5FJAAGMAAB0AADgA5PTA5OVA5LNAAFKA5NJAAEmAAC8AADgAAD-A5cRA5bJA5UNAAAiA5WTAAAyA5aVA5ZFAAEsAAGCAAG0AAA0A5iNA5hPA5gJAAAiAAA0AAA8A5oTA5nVA5mFAAAoAAGCAADgAABgAAA6AACYA8NhA5ufAABOA6qBA5xDAAEKA6NLA50JAAEkA52NAABMA6ERA55FAABAA6DHA6CjA59VAAE8A5_PAAHoA6BTAABiAAAsAACSAAGUA6MTA6LVA6IHAADiA6KFAABAAAGUAAAmAADqA6jHA6QFAABAA6iNA6TPAAHmA6bVA6WTAADiA6aRA6ZjAAE8AACSAAFEA6hRA6gTA6fjAABiAACSAAFkAAAmAAAIA6lFAABAA6pNA6oJAAAiAAGiAAAIA8MHA7FLA6uNAABMA7CFA6xDAABKA67RA66jA61PAABSA63TAABiA65VAAEuAAAsAACSA7BVA6-TAAAoA7AJAAEkAADqAAAmA7EJAAEkAAC8A7zDA7yjA7dRA7KFAABKA7UNA7NPAAHYA7PTAABiA7RJAAAiA7TVAADAAADQA7WTAABiA7cJA7ZPAAHsA7bVAADAAAAsAAC8A7pNA7gPAAHYA7oVA7jFAABKA7lJAAAiA7nTAAEoAAFIAAAmA7tTA7sVAAEoAAAmA7xJA7wPAAHsAABQAADqAACSA75NA74PA73JAAAiAAAGAAGyA8DTA8CFA79VAAAoA8BRA8AjAABiAACSAAAmAAAIA8LRA8KFA8JVA8IjAAEuAACSAAG4AAAIAAG6AACYA8PfAABOA-lHA9OBA8pNA8UPAAHmA8oLA8XDAAEIA8ZFAABAA8hTA8cVAADiA8gRA8fjAABiAACSAAAmA8nRA8mVA8ljAAE8AACSAAGkAAGuAAA8A8xTA8sVAADiA8wRA8vjAABiAACSAAAmA9HRA80FAABAA9CDA89LA84PAAASA88VA87jAAE8AACSAAAsA9BPA9AJAABoAAA0AAA8A9GPA9FJAABoAADyAADaA9NLA9MPA9LJAABoAADqAABQAAG2A-kDA-LLA9sNA9fVA9UFAAAIA9WTAAFKA9ejA9ZRAAHcA9bJAAAiA9dPAAASAAFIAACSA9hFAAAIA9rRA9qjA9lJAAAiA9nPAAASA9pTAABiAADQAACSAAAmA-KjA9_RA92FA9xVAAEuA9zPAAASA91TAABiAAAsA9-JA95TAABiA97PAAASA99VAAE4AAAsAAC8A-BPAAASA-JTA-IVA-FFAAAoA-HJAAEmAAC8AAAmAABQAACSA-RNA-QPA-PJAAAiAAA0AAA8A-bTA-aFA-VVAAAoA-ZRA-YjAABiAACSAAAmAAGCA-jRA-iFA-hVA-gjAAEuAACSAAG0AAGCAAG2AAA6A-1DA-0BA-pFAABAA-vNA-sLAAEIA-uJAAAiAAA0A-zLA-yJAAAGAAGUAABEAACYAAA4BD2fBBbhBAaJA-7NAABWA_fFA--BAAB2A_eHA_BDAABKA_DPAABuA_RRA_KTA_HZAAAyA_JjAABiAACSA_QVA_NZAAEsA_PjAAEuAACSAAAsA_ZZA_UjAAB-A_YTA_XVAAAoAADgAADkA_dTA_cVAAAoAAAmAABQAAAqBABHA_-DA_jPAAEGA_xVA_qRA_njAADAA_pZAAE0AACSA_sTAAEoA_wZA_vjAAB-AADkAABQA_9TA_4RA_1ZAAAyA_3jAABiAACSA_8ZA_7jAAB-AADgAAAmAAAsBAALAAA0AAAIBAJTBAELAAA0BAIDBAHBAAA6AAAqAAAIBAZVBAMLAAA0BASZBARDBAQBAAA6AAAqAAAIBAYRBAXDBAWBAAA6AAAqAAAIAAGYAAAoBBIBBAdFAAB2BA_NBAgLAABMBAiDAAA6BA-PBAxRBAqjBAnTAABiBApVAAHSAAGoBAwZBAtTAAAyBAvVAAAuAAGoAACSBA5ZBA0jAAB-BA4TBA3VAAAsAADgAAHABA9TBA8VAAAsAAAmAAAcAABCBBHHBBGPBBDDAAA6BBFLAADsAAAIAABCAABGBBaHBBRFBBMDAABKBBQPBBPLAABSAAAGAABCBBZNBBYPBBVDAAHYBBXLAABMAAAGAABCAAC8AAAqBC7JBBuBBBfFAAB2BBhNAABWBBpHBBkPAABoBBoDBBnLAAAGAAA8AADaBBtDBBsLAAAGAABEAAA4BCYjBBxNAABWBCXHBCEFBB1PAABuBB9TBB4RAABiBB8DBB7LAAEqAAA8AAGmBCDVBCARAAEuBCCZAAB-AABQAAAsBCWDBCVLBCOVBCJRAAE2BCLTAAE-BCNZAAB-AADMBCUTBCRRAABiBCTZAAB-AAAmAAGqAAGsAAGmAAAqBC6DBCxLBCwHBCdFAAEqBCpVBCgTAAE-BCoZBCjNAABWBClPAAASBCnRAAEyAADkAACSBCvRBCuTBCtZAAAyAACSAAGqAADgAAAqBCzNAABWBC5FBC4PBC3HAABuAAAqAAA8AAGsAAGmBDtBBDsLBC_FAAB2BDHDBDCNAABmBDGPBDFHAAASAABGAABCBDrNBDaZBDLjAAB-BDTRBDOTAAAyBDSVBDRPAAAuAABCAAGkBDZVBDYPBDXTAAAsAADIAABCAADgBDqjBDjRBDeTAABiBDiVBDhHAAD8AAA4AAGkBDpTBDoPBDnVAAAsAAAmAABCAAGuAACSAADwAADuBD1DBD0LBDzHBDyPAAASAABCAAAqAADuAAGmAAA2BMLNBH6FBGLHBD8nAAAEBD-PAAAgBEyJBEBfAABWBETVBEKhBEFDAABKBEHBAAC8BEJLAABMAAGyBESXBENBAAC8BERDBEQLAAAIAAA8AAA6AAA2BErRBEqTBEfhBEYjAABiBEaBAAC8BEcDAABKBEeLAABMAAGyBEpXBEiZAAAeBEkBAAC8BEoDBEnLAAAIAAA8AAA6AAA2AAAUBExZBEwjBEvXAAHaAAA2AADgAAAmBGKXBFfVBFKhBE3DAABKBE5LAABMBFJBBFCjBE9RAAEuBE_ZAAByBFBTAAAoAAAyBFETAAAoBFIRBFHZAACyAACSAADeAAAGBFeLBFNDAAAIBFdBBFWjBFRRAAEuBFTZAAByBFVTAAAoAAAyBFYTAAAoBFcRBFbZAACyAACSAADeAAGwAAA8BGJTBF4RBFthBFkDAABKBFmLAABMBFsBBFpZAADMBFrjAABiAACSAAAGBFzBBFwZAADMBFyjAABiAACSBF3DBF2LAAAIAAA8AAGwBGIZBGHjBF8BAAByBGCDBF_LAAAIBGBhAABKAAA8BGGLBGFhAABMAAGwAAAGAADgAAAmAAAUAABCBG1BBGcDBGPhAABKBGRLAAAIBGTJAAC8BGXnBGWfAAB2AAA0BGbXBGafAAB2AAA0AADuBGeJAAC8BGuXBGhfAAB2BGpnBGkPAACuBGohBGnLAABMAAASAAEGBGthBGsLAABMAAGiAAA4BG0LBGxhAABMBGzfAAB2AABeAAEiBH5XBHkDBG5hAABKBHDnBG8PAACuBHCJBG_fAABWBHBLAAAIAADsAABoBHjfBHGJAABWBHWVBHVPBHKTAAAsBHQRBHNZAAHQBHPjAAHSAACSBHUjBHTZAABaAAAyAADeAABoBHiTBHdRBHaZAAHUBHcjAABiAACSBHhZBHgjAABaAADgAAAmAAAUAACYBHwnBHnPAACuBHvJBHqfAABWBHuhBHtLAABMAAASAAA6AABoBH4fBHzJAABWBH3hBH2LAABMAAAGAAA4AACYAAAqBMKHBIjnBH-PAACuBISBBIJDBICJAADWBIELAAHKBIGhAAA4BIIfAACYAAA0BILJAADWBIRLBIOhAABMBIQfAACYAAHOAAAOBIiJBIbLBIWDAAHKBIYhAABMBIafAABWAAA6BIhDBIefAABWBIghAAA4AAHMAAAOAAFuBLJDBJuVBJBPBIohAAHYBIqLAAASBIwJBItBAABoBIvfAABWAAH0BJAXBI_fBI4RBI1ZAAHQBI3jAAHSAACSBI6TAAAsBI-jBI9ZAABaAAAyAADeAAA0AADuBJLJBJEfAABWBJKBBJHhAAEaBJJLAAAGAAA8AAH0BJtXBJsBBJbhBJURBJRjAADABJTZAACyAACSBJWTAAEoBJajBJZZAAC6AAAyAADeBJrLBJkjBJfRAAHcBJhZAAHgBJjTAAFKAAAyBJmTAAFKBJqRBJpZAACyAACSAADeAAA8AAFuAABCBLITBKjRBKUBBJ9hBJ0JAAEaBJ2PAAHYBJ8XBJ5ZAAHkBJ7jAABiAACSAABCBKHLBKAfAABmBKGXBKDZAAGABKFjAABiAACSAAA2BKLJBKKPAABoAAA8BKTXBKOjAABiBKSZBKRPAAF0AAA8AACSAADuBKifBKXJAABWBKhPBKahAAHYBKgXBKdZAAHUBKfjAABiAACSAABAAAFuAAH0BK5fBKmJAABWBKyPBKxZBKqLAAASBKshAAHYBKwXBKvjAABaAADgAADuAAAmBK4XBK3ZBK2jAABaAADgAAAmAABCBLHjBLGXBLFZBLEBBK_hAAC6BLBLAAHgBLDJAAHaAAA0AAH0AAAmAAA2AADgAAAUBMJhBLMLAABMBMIPBLnTBLiBBLRJAABoBLZRBLUjAABiBLYXBLXZAAF0AACSAAGMBLbVAAAsBLhZBLgXBLfjAAHiAADgAAGMAAAmBLmfBLlJAABWAAAGAAH0BMHVBL4RBLzBBLsjAAHSBLuJAABoBLyXBLxZAACyAACSAAGMBL3fBL2JAABWAAAGAAH0BMGjBMBXBMAZBL9BAAHiBL_JAAHaAAAGAAAyBMFBBMEJAABoAAGMAABAAADeAAAUAAAOAADYAAAABSLFBO6nBMPHAAAEBO5PBNoDBM1BBMUhAABKBMWLAAH2BMYfAAB2BM0XBMnZBMgRBMdTAADMBMfVAAH6AAAWBMijAAByBMmTBMlVAAHEAABYAABgBMzjBMuTBMrVAAHEBMtRAABiAAAmBMyRBMxVAADgAAAWAAAyAAEWAAFMBNNVBM4TAAHEBNMJBM7LAAH2BNLXBNEZBM_jAAH4BNBRAAAYBNDhAABKAABgBNKRBNHjAADgBNJhAABKAAEWAAAyAAAqAACsBNnTBNmXBNbRBNaJBNTZAAEYBNVLAAH2BNXjAABiBNZhAABKAAEWAACsBNdLAAH2BNjjBNiZBNhJAAH4AACsAAAmBNlhAABKAABYAAAqAAAWBO4LBNrhAAA8BOTBBOCTBNvVAAHEBN5RBNyjAABiBN4ZBN1XAADMBN3fAAB2AABeAACeBN7fAAB2BOBZBOAXBN_jAAByAADAAABeAAAmBOEfAAB2BOSVBORXBOMZBOJRAAH6BOLjAAByAAGaBOQjBOPRAADgAAAyAACeAABeAAAWBO3XBOojBOfVBOYRAADgBOeJBObZAAH4BOdTAAHEAAAyAACsBOnTBOiRAABiBOmZBOlJAAH4AACsAAAmAAAWBOyRBOxZBOwJBOtTAAEYBOvVAAAYAAAWAACsAACeBO2VBO1TAAHEAAGaAADAAAAqAADGAAAKBSKPBRBHBQGJBPrVBPUhBPBLAABSBPDfAABuBPFTAAAoBPNjBPIRAAEuBPMXBPLZAABsAAAyAAA2BPTRBPSXBPRZAAAYAACSAAA2AADeBPWfAABuBPqXBPhZBPaRAAAYBPcBAABoBPgLBPfDAAASAAA6AAD0BPjTAAAoBPpLBPmBAABoBPoDAAASAAA6AAD0AAA2BQFTBPufAABuBP-RBP3hBPyjAABiBP2XBP1ZAAEQAACSAAA2BP9XBP6ZAAEQBP8jAABiAACSAAA2BQEZBQDXBQCjAABsAADgAAA2AAAmAAAUBQohBQdTBQKVAAAoBQcfBQTRBQOBAAB2BQQDAABKBQSLAABSAAAGBQbZBQWBAAB2BQYDAABKBQaLAABSAAAGAAAmAAD2BQnfBQmVBQhBAAB2BQjDAABKBQlLAABSAAAGAAAUAAD2BRALBQ_fBQwVBQtBAAB2BQvDAAASAAEABQ-TBQ3RBQ0BAAB2BQ2DAAASAAEABQ9ZBQ6BAAB2BQ8DAAASAAEAAAAmAAAUAAD2AAD0BRdBBRUDBRFfAAB2BRTJBRMTBRJLAAAGBRLhAABKAAD0BRSVBRPhAABKBRRLAAAGAAD0AAAUAAD2BRcLBRXfAAB2BRbhBRaJAAEcAAD2AAA4AADGBSJJBSIXBR7DBRoVBRnfBRkLAAEqBRmhAABKAAD0AACYBR6TBRxRBRwfBRtLAAEqBRvhAABKAAD0AACYBR5ZBR4fBR1LAAEqBR3hAABKAAD0AACYAAAmAAAUBSHLBSGhBSBVBSAfAAA0AACYBSFTBSEfAAA0AACYAAAUAAA4AADGAAAqAACsAAAKBUVHBUUPBTznBSiBBSZDBSShAAA4BSULAAASBSWfAACYBSYJAABoAAA0BSbJAABoBShLBSehAAA8BSgfAACYAADyAAAIBTMDBSlhAAA4BSnLAAASBTLXBS4jBS3JBSsZAAH4BSyRBSvVAADgBSxTAABiAAAWBS2TBS1VAAHEAAAmAAAyAAC8BTKfBTBTBTAZBS9RAAHUBS_VAAHEAABYAAEWBTJRBTIJBTHVBTGZAAAYAAEWAAAWAAC8AABgAAGCAABABTyLBTPhAAA8BThjBTgXBTfJBTUZAAH4BTaRBTXVAADgBTZTAABiAAAWBTeTBTdVAAHEAAAmAAAyAAC8AABABTtRBTsXBTrZBTqJBTnTAAEYBTpVAAAYAAAWAAC8AACCAABABTxTBTwVAAHEAAHGAADIAAAIBUPhBUKfBT7BBT4DAAA6BT6LAADsAAAIBUJJBUCVBT_DAAEGBUBLAAA0AAAIBUITBUFDAAEGBUHLAAA0AAAIAAAUAAC8BUOBBUNJAABoAAD2AAH0BUTLBUSDAAASAADYAAD0AAAKAAAACBidBk3bBckNBWlFBUcHAAAABUePAAAKBVAnBUlhBUiLAAD0BUkDAADYAAASBUrfBUoBAAH0BUqJAAD2AABoBU7BBUuJAAC8BU2VBUxTAAAUBU1DBU0LAAAIAAA0AAEGBU6DBU5LAAAIAAA0AAEGBU_DBU-LAAAIAADsAAA6BWSBBVpDBVELAAAIBVohBVXjBVMRBVJTAADIBVLVAAHGAAHEBVOXAABABVQZAACCBVSJAAC8BVWTBVVVAAAWAAAYAAEYBVZXAABABVbJAAC8BVnZBViRBVfTAAAyBVhVAAAmAAHEBVmVBVlTAAAWAABiAADgAAH4AAA8BWRhBWQLBVtXAABABWBjBVwfAAGCBV6TBVzRAABgBV1JAAC8BV3VAAAWBV5ZAAEWAAAYBV8ZAAEWBWARBV_VAABYAAHEAAHUBWDJAAC8BWPZBWKRBWHTAAAyBWJVAAAmAAHEBWOVBWNTAAAWAABiAADgAAH4AAASAAA4BWcDBWbJBWWLAAAIBWahBWZfAADyAACYAAA8AABoBWkhBWjLBWifBWhJAAA0AABoAACYAAASAAA4BZ3nBWoPAAAKBXyHBXXBBWsJAACsBWuXAAAqBW8DBWxLAADGBWzhAAA4BW5VBW2TAAAUBW4fAACYAAA0BW7fAACYAAA0BXQVBW_TAAAUBXJRBXCZAAAmBXEfAACYBXILBXHhAAD0AABKAAEqBXLfAACYBXPLBXOhAAD0AABKAAEqBXSfAACYBXWLBXVhAAD0AABKAAEqBXhDBXaLAADGBXgfBXdhAAA4BXfJAAD2AAEcAAB2BXxfBXkJAAD2BXsTBXnVAAAUBXrhBXqLAAD0AAAGAABKBXwLBXvhAAD0AABKAAAGAAB2BYuJBYNhBX2LAAD0BX4fAAD2BYIVBX7TAAAUBYDRBX-ZAAAmBYCBBYBDAAEAAAASAAB2BYHBBYGDAAEAAAASAAB2BYMBBYLDAAEAAAASAAB2BYZTBYQfAAD2BYSVAAAUBYYBBYXDBYWLAAAGAABSAABKAAB2BYtVBYcfAAD2BYmRBYfZAAAmBYlBBYkDBYjLAAAGAABSAABKAAB2BYsBBYrDBYqLAAAGAABSAABKAAB2AAAoBZKVBYxTAAAUBZJfBY6RBY1ZAAAmBY3XAAA2BY5jAADgAABsBZChBY9XAAA2BZBZBZAjAACSAABiAAEQBZIjBZFXAAA2BZHZAACSAAEQAABiAABuBZihBZhfBZOXAAA2BZYZBZXTBZSLAAD0BZWBBZVDAAA6AAASAABoAAAoBZgRBZfBBZcLAAD0BZeDAAA6AAASAABoAAAYAABuBZ2LBZ1fBZ0TBZtjBZoRAADeBZqXAAA2BZsZAACSAAAYBZzRBZwXAAA2BZyZAAAyAABsAAEuAAAoAABuAABSBcjHBZ6PAAAKBbMDBZ9LAADGBbLhBakBBaBXAAAqBaRjBaIRBaFVAADABaHTAAGaAAHEBaKZAACeBaMJAACsBaQTBaPVAAAWAAAYAAEYBabVBaUTAAAWBaaRBaXZAAAmBaZJAACsAAH4AABiBajRBaeJAACsBaiZBahTAAAyAAHEAAH4AADgBa2TBa1fBaoVAAAWBaqXAABeBawZBatjAACeBavRAAAyAADgBa0RBazjAAGaAAByAAH6AAB2BbKVBbBRBbAfBa7ZAAAmBa9XAABeBa_jAADAAAByAAB2BbJjBbEZAACeBbIXBbHfAABeAAB2AADMAABiAAHEAAA8BcABBbpVBbQTAAAWBbSXAAAqBbeRBbdLBbYjBbXhAABYAABKBbaZAAAmBbcJAACsAAH4AAH2BbgJAACsBboZBbnLBbmjBblhAAEWAABKAABiAAH2AAEYBb_TBbsJAACsBb-LBbvXAAAqBb3ZBbyRAAAyBb2jBb1hAAEWAABKAADgBb9jBb8RBb7hAABgAABKAAAYAAH4AAH2AAHEBcihBchLBcgfBcFXAAFMBcTZBcIjAAEWBcOTBcLRAAAyBcNVAAAWAADgBcSVBcRRAAAmAABiAAHEBcbRBcajBcXTAABgBcZVAABYAAHEAAByBcfTBceVAAAWAAH6AADMAAB2AAH2AABKAAAEBg2FBcnHAAAABgPnBdqDBcrhAADYBdpLBcuPAAAOBdQTBcxVAAAUBdBRBc0jAADeBc6XBc3BAABABc5JAAGMAABoBc8ZAAAyBdABBc_JAAAGAAHaAAHiBdHBBdEfAAH0BdGJAAAGAABWBdPjBdOJBdLXAAGMBdNZAACSAACyAABoAAHSBdWBBdTfAAH0BdVJAAAGAABWBdoJBdhRBdgVBdbZAAAmBddXAAGMBdfjAADgAAHiAAAsBdnjBdkXAAGMBdmZAACSAAF0AABiAABoAABMBfGVBdtTAAAUBeTRBd-fBdxjAADgBdzXAAA2Bd1ZAAAmBd3BAAH0Bd9hBd8LBd7JAAA0AAHaAAHgAAC6BeSJBeHPBeCXAABCBeEZAAAmBeGjAADgAABaBeJZAAAmBeRLBeQhBeNXAADuBePjAADgAABaAAHYAAASAABWBejBBeWfAAH0BeiJBeZPAAFuBehhBecXAABABegZBefjAACSAABiAAHUAAHYAABWBe7hBeyLBevJBeoXAADuBeujBerZAACSBetPAAA8AAF0AABiBexPAAA8AABoBe6fBe1XAAA2Be5ZBe4jAACSAABiAAGAAABmBfFJBfEPBe_XAABCBfDZBfCjAACSAABiAAHkAAHYAAEaBf0PBfrJBfKXAABCBfMBAAFuBfehBfPLAAA8BfXjBfWTBfTRAADeBfVZAACSAACyAAFKBfdRBfcZBfbTAAAyAAFKAAHgAAHcBfmRBflTBfijAADeBfkZAAAyAAC6AAEoBfqjBfpZAACSAACyAADABfzfBfuBAAH0BfyhBfxLAAA8AAAGAAEaAABWBgOhBgNLBgIJBf5XAADuBf7fAAA0BgDRBgCTBf_jAADeBgBZAAAyAABaAAAsBgHZBgGjAACSAAHSAAHQBgMBBgLfAAH0AABWAABoAAASAAHYBg1PBgiBBgTJAAFuBgbLBgWDAAAOBgafBgZhAAHMAAA4AABWBghDBgghBgffAAA6AABWAABMAAHKBgsDBgrJBgmLAAAOBgqhBgpfAAHOAACYAABMAADWBg0JBgzLBgyhBgxfAAA0AACYAAA4AAHKAADWAACuBimHBh9BBg6XAAAqBhQDBhFnBg-fAACYBhEJBhBhAAA4BhDLAAAGAABMAABWBhPPBhIJAABoBhOfBhLhAAA6BhNLAAASAABMAABWAACuBh8hBhznBhUfAACYBhyJBhjVBhYTAAAUBheRBhbZAAAmBhdjAADgAABaBhiZBhhjAACSAABiAAHUBhlPAABoBhxTBhsRBhpjAADeBhrZAAAyAABaBhwZBhvjAACSAAHSAAHQAAAsAABWBh7PBh2JAABoBh6fBh5LAADsAAAIAABWAACuAABKBiXDBiWJBiHXBiCLAAEiBiGhBiFfAABeAAB2AABMBiVfBiOnBiLhAAA4BiNLAAGiAABMBiUPBiRhAAEGBiTLAAASAABMAACuAAB2AAC8BilhBikLBijJBignBidXAADuBiffAAA0AAB2BiifAAA0AAB2AAC8AAAIAABKBk2nBk1PBkCJBirXAABCBjXVBiuTAAAUBjARBixZAAAmBizjAADgBi_BBi6DBi3LAAAGBi5hAAGwAABMBi-LBi9hAAA8AABKAAAIAAByBjMhBjHBBjEDAAGwBjGLAAA8AAAIBjLZBjKjAACSAABiAADMBjWDBjVLBjQBAAAGBjUZBjTjAACSAABiAADMAABMAABKBjthBjaLAAA8BjsDBjdBAAGwBjljBjkTBjhRAADeBjjZAACSAACyAAAoBjrRBjqZBjpTAAAyAAAoAAByAAEuAAAIBkBDBkALBjxBAAAGBj5jBj4TBj1RAADeBj3ZAACSAACyAAAoBj_RBj-ZBj9TAAAyAAAoAAByAAEuAABMAABKBk0fBkjVBkMRBkHZAAAmBkJjAADgBkLXAAA2AAHaBkOTAAAUBkahBkRXAAA2BkZZBkYBBkVDAAA6BkXLAAA8AAAIAAC8AAAeBkijBkhBBkgDBkfLAAGyAABMAABKAAC8AABiBkthBkmXAAA2BksBBkpDAAA6BkrLAAA8AAAIAAC8BkzDBkyBBkxLAAGyAABMAAC8AABKAABWAAAgAAAEBz9nBp6XBk7fAAA2BnXhBl4JBlHBBlADAAGmBlCLAADuBlEHAAAqBlGPAABCAAASBlJLAADuBl3FBlwDBlNNAADwBlfZBlQjAACSBlYRBlTTAAGuBlVPAABCBlXVAAAmAAAsBleTBlbVAAGkBldHAAA4AAD8AABiBlvjBloRBljVAADgBllPAABCBlnTAADIAAAsBluTBlrVAAGkBltPAABCAAAuAAAyAAB-Bl2NBlzPAABCBl1HAABGAAASAABmAAB2BnGBBmdjBl8DAAGmBmGLBmFNBmAFAAGsBmCPAAA8BmEHAAAqAABuAABWBmIHAAAqBmcFBmRVBmMRAADgBmOTAAGqBmQZAACSAAAyBmbTBmUZAACSBmaNBmZPBmYRAADkAAEyAAASAABWAAE-AAEqBnFNBmgHAAAqBm0FBmjDAAGmBmlLAAGsBmtVBmoTAAGqBmsRBmrZAAAmAAB-AABiBmzRBmyTBmxZAADMAAB-AAE-AAE2BnEPBm9TBm4VAAAsBm8RBm7ZAABQAAB-AAEuBnDRBnADAAGmBnCLAAA8AAEqAABiAABuAABWBnWFBnVNBnOHBnLDAAA4BnNLAABEAAAGBnUPBnRDAADaBnTLAAA8AAAGAABoAABWAAB2BoZJBnsBBnbHAAAqBnlFBneNAAC8BngPAABCBnkDBnjLAAAGAABMAAHYBnrDBnoPAABCBnqLAAAGAABSAABKBoYFBn3NBnwHAABGBnyPAABCBn2DBn1LAAAIAADsAAA6BoXLBoWDBn7PAABCBoJRBoCZBn_TAAAcBoBVAAAmAAAsBoIjBoFTAAHABoHVAADgAAAsAAB-BoRjBoMZAACSBoQTBoPVAAGoAAAuAAAyBoVTBoUVAAGoAAHSAABiAAA6AABMAAB2Bp5NBpWFBo1HBouTBofVAAAoBotLBooZBojRAAGYBolDAAAIBonBAAAqAAA6BoqDAAAIBosBAAAqAAA6AAA0Bo0LBoxDAAAIBozBAAAqAAA6AAA0Bo5DBo4LAAAIAAA0BpVPBpIVBo9TAAAsBpDRBpAZAAAmBpCjAADgAAB-BpHZBpGjAACSAABiAAAyBpQRBpPTBpMZAABQBpOjAADkAAB-AAEoBpUjBpTZAACSAAE0AADAAAEGBp4BBpZHAAAqBp3DBp2PBppRBpiZBpfTAABQBphVAAAmAAAoBpojBplTAADkBpnVAADgAAAoAAB-BpxTBpsVAAAsBpwZBpvjAACSAAEuAAEsBp1ZBp0jAACSAABiAAAyAABuAABKAAB2AABWBvGZBslhBskfBqPHBqADAAA4BqCBAACYBqOFBqJNBqGLAABEBqIJAAGUAAAGBqNLBqMJAAA0AAAiAAEIAABABrnBBqSDAAA6BqsLBqnNBqeTBqXRAAG2BqZFAAGCBqbVAAG0BqdjAACSAAEuBqgFAAGCBqmVBqjRAAAmBqljAACSAABiAAAoBqpPAAA8BqrJAAA0AAAiBrMNBqvjAACSBq7RBq6PBqzTAABQBq1VAAAmBq5FBq4JAAC8AAEmAAAoAAASBrFFBq-JAAC8BrETBrDPBrCVAAAsAAE4AAASAABiBrLVBrKPBrJTAAAsAABiAAASAAEuBraVBrZFBrQRAAAmBrSjAACSBrYJBrXPBrWTAADQAABiAAASAAAiAAAIBrmFBrlTBrejAACSBrkRBrjJBriPAAFIAAASAAAiAAHcAAFKAAAIBsNNBsGTBrxRBrsLAAG2BruPAABQBrwJAADqAABoBsFFBr4DBr1PAADaBr3JAADyAABoBr-LBr7PAAA8Br9JAAA0AABoBsEPBsBVAAAsBsDjAACSAAE8AAASAABABsMVBsJRAAAmBsLjAACSAABiAADiBsjPBsQLAAA8BsiDBshFBsaTBsVRAAGuBsXVAAGkBsZjAACSAAE8BsgVBsdRAAAmBsfjAACSAABiAADiAABAAAEIAAHmAABOBvFfBuKBBspHAACYBtxLBtEDBs_NBs2TBsvRAAG6BsxFAAAIBszVAAG4Bs1jAACSAAEuBs4FAAAIBs-VBs7RAAAmBs9jAACSAABiAAAoBtBPAAGyBtDJAAAGAAAiBtGjAACSBtcRBtRNBtOTBtLJAADqBtNPAABQAAHsBtQVAAAmAAEoBtbPBtUVAAAmBtaFBtZJBtYTAAFIAAEoAAAiAABKAAHYBtwFBtnNBtmTBthJAAC8BtlPBtkVAAAsAADAAAHsAABiBtvPBtuTBttJBtsVAADQAADAAAAiAABiAAHYAABKBuJNBt2FBt1JAAC8AAEkBuIDBt_RBt6VAAAmBt-TBt9JAADqAAEkAAAoBuBjAACSBuHPBuGTBuFVAAAsAAEuAABiAABSAABKAABMBvEDBupLBuUHBuTFBuQNAAAIBuSJAAGiAAAiAABABuoFBuXNAAAIBunPBugVBubRAAAmBudTAAFkBufjAACSAABiBumTBujRAAFEBuljAACSAAE8AADiAAHmAABABvDJBvCNBu1RBuuTAADqBuwVAAAmBu0HBuzFAAGUAABAAADiBvBFBu4HAAGUBu6jAACSBvAVBu_PBu-TAAAsAABiAAHoAAE8AABAAABMAAEkAAEKAABOBz8jBz7fBxsBBvLHAACYBwXhBvODAAA6BvoLBvdRBvYNBvTTAABgBvVVAADgBvXFAAGCAAAoBvaPAAA8BvcJAAA0AAAiBvfJAAA0BvnNBvmTBvjVAAG0BvlFAAGCAAEsAAAyAAAiBv8RBvzFBvsTAAD-BvuVAADgBvyNBvxJAAC8AAEmAAFKBv7NBv2VAADgBv6TBv5JAAB0AAGMAAAoAAAIBwQVBwHFBwGTBwFPBwCJAADQBwENAAAsAAAiAAASAAAyBwPJBwONBwNPBwMTAAAsAAAyAAASAAAIAAGMBwWNBwVJBwUFAAC8AAEsAAAaAAFiBxJDBwyLBwnRBwiNBwdTAABwBwfVAADgBwhFAAAIAAAoBwkPAAGyBwmJAAAGAAAiBwpJAAAGBwxNBwwTBwtVAAG4BwvFAAAIAAEsAAAyAAAiBxINBw9RBw8JBw3TAAB0Bw5VAADgBw7FAAC8AAAoAAEkBxBFBxAJAAC8AAEkBxHTBxGPBxFVAAAsAAEsAABSAAAyAABMBxZRBxYFBxRNBxOTAAD-BxQVAADgAAEoBxXPBxUVAADgBxWTAAD-AAEoAAHYAABKBxrVBxkJBxjFBxeNAAC8BxiPBxhTAADQAAAyAAHYAABKBxqPBxpNBxoTAAAsAAAyAAAiAAHsAAE0BzKhBydRByONByNFBx6DBxzHAAA4Bx1TAADIBx3PAADaBx5JAADyAABoByCLBx9HAABEBx_TAABgByBVAADgAADiByMJByFHAAGUByLPByITAAB0ByKVAAB8AADiAAASAAAGAABABycJByRLAAA0BybDByUHAAA4ByWVAADgByaFByZTAADIAADiAABAAAEIAAAiBzJFBy2NBynHByiDAAA4BykLAABEBymJAAGUAAAGBy1VBysDByrTAAGkAAAyBywLByvTAAG0AAAyBy0PByzTAAAsAAAyAAASAACyBzITBy_HBy6DAAA4By-LBy9JAAA0AAAiAAEIBzHPBzCLAAA8BzGDBzFVAAGkAACyAAEIAAHmAAAyAABABz6DBz5FBziNBzTHBzQLAAAIBzSJAAGUAAEkBzVLAAAIBzhPBzcRBzZTAADkBzbVAADgAADiBzgTBzfVAAAsAACyAAAyAAHoBz4JBznHBzmLAAGiAABMBz3PBzwRBzrVAAB8BzvLBzuTAAFCAADiAABMBz2TBz1LBz0VAAFkAACyAABMAAAyAAHmAAAiAABAAAEKAABOAAB-B-dNB7KFB3NTB1WHB0DPAAAgB0xXB0GVAAAoB0aRB0JZAAGYB0ZjB0MfAAGeB0OBAAAqB0UDB0RLAAAIB0ThAADIAAA8B0YLB0XhAABgAAA6AAGyAAB-B0wjB0vZB0mhB0ffAABaB0hDAACeB0jBAAAqB0lLAACgAAGyB0oJAABGB0qBAAAqB0uDB0tLAAAIAAA8AAGwAAAwAADgB1VJB1UfB1FjB02RAAB0B04BAAC8B1AhB07DAADyB09ZAAGWB0_VAAAoAAAwB1EDB1DLAAAIAAA8AAEKB1HVAAAoB1PhB1KDAADyB1ORB1NZAAGYAAB-AADgB1TRB1SZAAGYAAB-AADgAABOAACWB2eBB1ZJAAC8B2NXB1cVAAGqB10RB1fZAADMB1pDB1ojB1jfAAD-B1lLAAAIB1nhAADIAAA0AAB-B1zhB1uLB1tjAABgAAB-B1yfB1xjAAD-AAB-AAGiAAA4B2ADB1_jB1-ZB15hAAC6B17LAAAIB19fAABaAAA0AAAwAADgB2MhB2LjB2GLB2FZAAGIAAAwB2KZB2JfAABaAAGiAAAwAADgAAA4B2dPB2cfB2VRB2SjAAD-B2UZAABQAAB-B2XVAAAsB2bZB2ajAAHWAADgAAAwAABOAACWB3MXB25PB24fB2nRB2kZAABQB2mjAADmAAB-B2pVAAAsB2xhB2sJAABCB2uDAADcB2wLAACKAAAGB23DB22jB21ZAABaAAAwAADgAAA4AACYB3DDB28LAAAIB3CfB3BhB3AJAADyAABoAAA8AACYB3LhB3KLB3JfB3IJAAA0AABoAACYAAASAAA4AADUB7JVB5yXB4rRB3uHB3TJAABGB3VBAAAqB3lhB3eDB3ZjAADAB3bfAABeB3dZAAAmAAB-B3kLB3hjAAFaB3jZAAAmAAB-AAAGB3rDB3oLAAAIB3qPAAAgAAA8B3tPAAAgAAGwB4GPB3xZAAAmB4FjB30fAADoB3-hB39BB34DAACOB36JAABCB38LAACUAAGiAACYB4EDB4BJAABCB4DLAAAIAAA0AAA4AAB-B4cBB4XhB4QLB4LjAAHCB4NDAAAIB4PZAAAmAAB-B4WDB4TjAACOB4VZAAAmAAB-AAASB4bDB4aLAAAIAAA8AAA4B4qfB4jDB4gjAADoB4iZAAAmAAB-B4pJB4oLB4nhAAA0AAA4AAASAABoAACYB5xjB5EHB4vJAABGB5DZB44hB4zBAAAqB41DAACeB43LAACgAAAGB46BAAAqB5ADB49LAAAIB4_PAAAgAAA8B5CPAAAgAAGwAAAyB5WDB5RBB5QZB5JhAAC6B5LJAAC8B5NLAAAIB5PfAABaAAA0AAAyB5VfB5UZAABaAAAyAACYB5kBB5jhB5cLB5bZAAGIAAAyB5eJAAC8B5iZB5hfAABaAAGiAAAyAAA4B5wfB5pPB5oZAABaAAAyB5vJB5uLB5tZAABaAAAyAAASAABoAACYAABiB6qRB6pfB6UhB6DjB58HB55JAAFeB57PAAAgAACWB6CBB5_PAAGGB6BJAAC8AACWAADUB6JJB6GBAAC8B6IZAAAmAAB-B6TPB6QBB6NLAAGCB6PZAAAmAAB-B6SHAAAgAADUAACWB6ePB6XHAAAgB6dBB6ajAAGGB6cZAAAmAAB-AADUB6oJB6hBAAC8B6nHB6kjAAFeB6mZAAAmAAB-AADUAACWAABOB7IjB7HfB60BB6vJAAC8B6zPB6yZAAHWAAAyAACWB7GHB69DB64PAAAgB68JB67ZAAGWAAAyAACWB7FhB7CJB7BZAAGWAAAyB7EPAAAgAACWAAEKAADUAABOAABiAAAUB-cHB8zBB78DB7PXAAAqB7jTB7aPB7ZfB7ULAAASB7WJAABoB7YhAAA6AAEkAABOB7iJB7hfB7eLAAAGB7ghAAA6AAA8AABOAACWB71RB70VB7zfB7ojAAD8B7wJB7rLAAAGB7tPAABoB7vZAAAmAAB-B7yZAAAmAAB-AABOAAAUB77jB76ZB75fAACQAABOAAAyAABiB8yhB7_XAAAqB8ZTB8SPB8RfB8EVAAAsB8MRB8HjAAF-B8JJAABoB8LLAADsAAGMB8OJAABoB8QLAADsAAGMAABOB8YLB8XfB8WJAAA0AACWAABOAAAQB8rRB8qVB8pfB8kPB8fjAAD8B8hJAABoB8jLAADsAAGMB8oLB8nJAAA0AACWAAAQAABOAAAUB8xjB8wZB8vfAACQAABOAAAyAABiAABKB-bfB9qDB9pXB9MTB85hAABeB9HLB9ARB89ZAAG-B8_jAAG8AAB-B9CVAAFKB9GZB9FjAABaAADgAAAwB9LPB9KJAABCAAEcAAA8B9oVB9dRB9QhAABeB9WJB9TLAAGgB9VPAABCAAA8B9cLB9ZZAAAmB9bjAADoAAB-AAEcB9njB9ghAABeB9kLB9jZAABaAAAyB9mZAABaAAAyAABiAAAUAABAB-ahB-ZXB-ILB97TB90RB9xjAABgB9zZAAF2AAB-B92VAAGcB96ZB95jAABaAADgAAAwB-HVB-CRB9_jAADoB-BZAAAmAAB-B-GjB-FZAABaAAAyAABiAAAUB-YPB-NTB-MJAABCAAAGB-XVB-SRB-RJAABCAAAGB-WjB-VJAABCAAAGAABiAAAUAAAQAABAAABKAAB2AAAEB_VHB_UPB-xJB-iXAABCB-kBAABoB-wfB-rhB-oDAAEGB-qLAAA0AAEIB-vLB-uDAAASAAEKAABMAABOB_TfB-8hB-7XB-2BAAAqB-4DAABeB-6LAACKAAAGAAAiB_SLB-_DAAASB_RBB_QFB_FTB_EXAAAqAAAiB_PVB_KRB_JXAAAqAAAiB_OjB_NXAAAqAAAiAABiAAAUAABKAAEAAABMAABWAAAMCBhFCBgPCAvJCAGLB_xVB_cXAABCB_wBB_fTAADQB_nRB_mfB_jDAAAGB_lhAAA0AAA4AABOB_vjB_ufB_rDAAAGB_thAAA0AAA4AABOAABiAADUCAFTB_0XAABCCAEBB_9RB_4DAAAGB_8fB_7hAAA0AAA4AABOB__DAAAGCADhCACfAAA0AABOAAA4AADUAAAUCAuDCAthCAaTCAXBCAMVAADQCASRCAPZAAFICARjAADIAAB-CAUXAABCCAWfAAA6AABOCAZXAABCAADUCAsVCAjRCAeXAABCCAifCAhBAAA6AADUAABOCArjCAmXAABCCAqfCApBAAA6AADUAABOAABiAAAUAABMAAF4CBfBCBefCBZLCBGTCBFXCA2VAAGqCA-RCA5ZAADMCA7hAACKCA9jAAD-AAB-CBAhAACKCBEZCBDjAABaAADgAAAwAAAiCBYVCBRRCBQXCBLhAACKCBNZAAAmCBPjAADoAAB-AAAiCBXjCBWXCBVZAABaAAAyAAAiAABiAAAUCBdhCBcDAAA6AAF4AABMAABWAADSAAAMAAAECciHCQpPCKeNCEVnCBobAAAMCBqFAAAgCCyBCBtfAACYCCNTCCMXCBxVAAAsCB_DCB0hAAA4CB6RCB3JAABoCB5LAAASAAA0CB8JAABoCB-LAAASAAA0CCFRCCCZAAF0CCEjAADkAAB-CCLhCCILAAA8CCKJAABoAAEqAABKAABOCCxXCCwVCCfRCCYDCCThAAA4CCVJAABoCCXLAAASAAA0CCehCCbLAAA8CCdJAABoAAEqAABKCCvZCCoDCCjhAAA4CClJAABoCCnLAAASAAA0CCuhCCrLAAA8CCtJAABoAAEqAABKAAAyAAAWAABOCEUXCDjTCDMhCC3LAAA8CC5DAAA4CDLfCDCjCC9RAADkCC_VAAAsCDBZAABaAAAmCDEVAAAsCDKRCDJJCDIZAAAeAAB-AAAGAABcAAB2CDiDCDPVAAAsCDhfCDYjCDTRAADkCDVLAAASCDXZAABaAAAmCDaLAAASCDgRCDfJCDeZAAAeAAB-AAEcAABcAAB2AABKCETVCD-RCDzhCDojAADgCDyfCDrDAAA4CDtLAAA8CDxJCDwZAAAYAAB-AAAGAAB2CD9DCD2LAAASCD8JCD5jAADgCD7ZAAAYAAB-AAEcAABKCESZCEJhCEIfCEDDAAA4CEFLAAA8CEHjAABaAABiAAB2CERDCEQfCENLAAASCEPjAABaAABiAAB2AABKAAAyAAAWAABACHRVCEYFAAAgCGgfCFthCFMjCElRCEeDAADACEgBAAD8CEiJAAB8CEkLAACUAAAGCE1BCEoLAADsCEqJAABoCEyZCEtXAABaCEvDAAA6CExbAAHyAAGMCE0TAAAsAABICE3TAAAsCFLZCE-JCE7XAABaCE9bAAFSAABACFELCFBbAAEWCFDXAABaAABACFKDCFHXAABaCFJbAAGKAABAAAAGAABICFOTAAAsCFsZCFrRCFaXCFTLAAEECFVJAAAYCFXBAACyCFZDAAECAAAGCFgDCFdBAAA6CFfbAAAuAABACFoBCFjJAABoCFlLAADsCFnbAAAuAAGMCFqbAAAuAABAAABiAACSCGfDCFwLAAASCGMJCF_jCF0RAAB8CF2BAABoCF4TAAAsCF-ZCF7XAABaCF9bAAFSAABAAABICGBTAAAsCGLZCGKRCGFXAAAYCGHBAABoCGJbAAAuAABAAABiAACSCGeXCGdBCGWjCGRRAAD8CGTTAAAsCGVZAABaAABICGYTAAAsCGcRCGbZAACyAACSAABiAAEcAADuAABKCHQXCHPBCGkTAAAsCG6RCGnZAACyCGpbAAHmCG5jCGyDCGtJAABoCGvLAAASCGxhAADAAAA0CG4hCG1JAABoCG3LAACUAAEqAABKAAB-CG8bAAHmCHOjCHNZCHGDCHBJAABoCHDLAAASCHFhAAC6AAA0CHMhCHJJAABoCHLLAAFsAAEqAABKAAAyAABiAAB2AAA2CKdTCJMRCITXCHWFAAAgCHuBCHZZAAF0CHtjCHkDCHdfAAF-CHfJAABoCHhLAAASCHjhAAFyAAA0CHmfAAF-CHoJAABoCHshCHrLAABgAAEqAABKAACSCISfCIBZCH6hCHzjAABaCH1JAAAeCH3LAAF2CH5DAAGOAAAGCH8JAAAeCIADCH_LAAASAAEcAABKCIRjCIKhCIFJAAB0CIHLAABgCIJDAAFyAAAGCIQDCINJAAB0CIPLAAASAAEcAABKAACSAAB2CJLfCIqjCIXBAAF-CIhhCIaFAAAgCIcDAAFyCIeJAAB0CIgLAABgAAAGCIjFAAAgCIpDCImJAAB0CIoLAAASAADuAABKCIsFAAAgCI-hCI5BCIwDAAA6CI4ZCIzJAABoCI1LAADsCI3bAAAyAAGMAACSCI9ZCI8bAAAyAABAAAByCJKDCJJZCJCLAAASCJIJCJFBAABoCJHbAAAyAABAAADuAACSAABKAAA2CKcjCJvXCJuZCJpBCJSbAAHmCJehCJVLAAFsCJXDAAC6CJZFAAAgCJbJAABoCJdfAABaAAEqCJgFAAAgCJoDCJjJAABoCJlLAAASCJnfAABaAAA0AABKCJrFAAAgCJtfAABaAAB2AAAmCKbfCJyFAAAgCKGBCJ_hCJ-ZCJ3DAAA6CJ5JAABoCJ7LAADsCJ9bAAHyAAGMAAAmCKFDCKCJAABoCKELAAASAADuAABKCKaZCKRhCKQbCKLDAAGKCKNJAAFSCKPLAAEWAAAGAABACKZDCKULAAASCKYJCKXbAAFSAABAAADuAABKAAAmAAA2AABcAACECOGJCMZLCKiDAAASCKkBAABoCLOhCKnfAAA0CLNXCKqnAAA8CK8VCK7FCK0ZCKvRAAAYCKxTAAAoCKzjAAC2AABiCK6jCK3RAACUCK5TAAAoAABIAACSAAB2CLMTCLFjCLEFCLBRAAESCLDZAAC2AAAmAAB2CLLRCLKZCLJFAAEQAAB2AACSAABcAACEAAC4CMYFCL_XCLmVCLdRCLUZAAAYCLYjCLXfAAB8AAA6CLcbCLbnAAA-AACSAAB-CLfTAAAoCLlZCLkjCLjfAABaAAA6AABiAABICL-TCL3RCLqZAAEQCLybCLtnAAA-CLxfCLwjAAD4AACSAAA6CL2jCL1fAAEOAAA6AAB-CL9jCL8ZCL7fAABaAAA6AAAmAABcAACECMXfCMGVCMFbCMEnAAA-AAGmAAEKCMWTCMPjCMObCMLRAAEOCMNZAAF8AAAmAAEKCMVRCMUZCMTbAAAyAAEKAAC6AABcAACEAAA6AABKCOFhCMcBAABoCNcfCMfDAAEGCM7VCM6FCMvRCMkjAAB8CMqZCMnbAAEsCMpXAAAYAAEICMubCMtnAAA-AACSAAB-CMxTAAAoCM5ZCM4jCM1bAAF8CM3XAABaAAEIAABiAABIAAAICNbTCNIjCNHFCNARAAEOCNGZCNDbAAF8CNFXAABaAAEIAAAmAAAICNSZCNRRCNMbAAAyCNQFCNPXAAEQAAEIAAAIAABcCNaRCNZXCNYbCNXnAACWAACSAAB-AAHgAAAmAACECOEXCODDCNgnAAA4CNyVCNxFCNqZCNlRAAAYCNnjAABkCNpTAAAoAABiCNwjCNtRAADACNvTAAAoAABIAACSAAB2COCTCN7jCN6FCN3ZAABkCN5RAADIAAAmAAB2COBRCOAZCN_FAAEQAAB2AACSAABcAACEAABmAAC4AABMCQoXCQnfCPgBCOLnAACYCO7VCOohCObZCOQRAACyCOSjAABaCOaTCOVDAAA6COXFAAAoCOZLAADsAAAIAABiCOnjCOeRAAD8COmTCOhDAAA6COjFAAAoCOlLAADsAAAIAABIAACSCO6LCOvRCOsZAACyCOujAAD8AACSCO1TCOyFAAAoCO0DAAASAABKCO5ZCO4jAABaAABiAABIAABMCPfTCPOjCO_ZAABaCPNRCPCFAAD-CPIhCPFDAAA6CPHLAADsAAAICPMDCPLLAAASAABMAABKAAAmCPeRCPdZCPSFAADMCPYhCPVDAAA6CPXLAADsAAAICPcDCPbLAAASAABMAABKAACSAABcAACECQihCQHVCP0DCPlnAAA4CPrRCPoZAAECCPqjAADAAACSCPvTCPuFAAAoAAC8CPzZCPyjAABaAABiAABICQGLCP9RCP4jAACUCP6ZAAEECP8nAAA8AACSCQBTCQAFAAAoAAC8CQFZCQEjAABaAABiAABIAAAGCQhTCQcRCQbFCQSDCQNjAADICQPnAAA4CQRZAAEMAACSCQaLCQVjAAESCQXZAAEUCQZnAAA8AACSAAAGAAC8CQgjCQfZAABaAAAmAABcAACECQmDCQlLAAASAABMAAEaAABWAACGCchNCY6fCSRnCQ-bCQvJAAD2CQxFAAA-CQ3LCQ0hAAD0CQ2DAAF4AABKCQ5BAACYCQ9hCQ8DAAA4AAAGAAC-CRmFCRThCRCJAAGUCRKVCRFLAABECRHDAAA4CRJBAACYAAAGCRSTCRNBAACYCRPDAAA4CRRLAABEAAAGAAAWCRVJAAGUCRdVCRYBAACYCRcDCRbLAAAIAAC-AAGQCRlTCRkLCRhBAACYCRjDAAAIAAGQAAC-AAAWCSCDCRpBAACYCSBJCRwTCRtLAAGiCRvhAAA4AAC-CSAVCR5RCR0jAADgCR2LAAGiCR4hAAA4AAC-CR_ZCR8LAAGiCR-hAAA4AAC-AAAyAAAWAAFuCSQLCSFBAACYCSPhCSKTCSJJAAA0AAFuCSOVCSNJAAA0AAFuAAAWAABKAAAOCWFVCUaLCTLJCS0DCSXTAAFKCSlRCSajAAE2CSkZCSdXAAAaCSfFAAAICShBAAAGCSjbAAFiAABAAACSCSzZCSyjCSphAAA0CSrbAAFSCStBAAAGCSvFAAAICSxXAABaAABAAABiAABICS2hAAA0CTKFCS5BAAC8CTJXCTCZCS9RAAFcCS_jAABaCTBTAAAoAABiCTIjCTFRAAFeCTHTAAAoAABIAACSAAGmAABKCUZXCTuhCTVTCTQBAAFwCTSbAAFMCTUFAAAoAAFuCThZCTYjAABaCTgRCTbFAAGSCTdBAACyCTfbAAFMAAFuAABiCTtRCTsjCTlBAAD8CTnDAADACTpFAAFaCTrbAAFMAAFuAACSAABICUIDCTxTAAFKCT9ZCT6RCT1bAAFiCT3BAACyCT5FAAAIAAFuCT8jAABaAABiCUHRCUGjCUBBAAD8CUDFAAAICUFbAAHwAAFuAACSAABICUYBCUXFCUMTAAAoCUSZCUPRAACyCURjAABaAABiCUWRCUVjAAD8AACSAABIAABKAAGQAABCCWEhCVXDCU6JCUfTAAFQCUtjCUiRAADACUsZCUlFAADyCUnXAABaCUpBAAA6CUrbAAFSAABAAABICU5ZCU4RCUxFAADyCUzXAAECCU1BAAA6CU3bAAFgAABAAABiAACSCVWXCVJZCU-RAAECCVAjAABaCVITCVDBAAA6CVFFAAAoCVHbAAFOAAFuAABiCVVjCVMRAADACVUTCVPBAAA6CVRFAAAoCVTbAAFOAAFuAABIAACSAABCCWDFCVyJCVbTAAAoCVnRCVejAAFeCVmZCVhXAAFcCVjBAAC8CVlbAAEsAAFUAACSCVxZCVwjCVrbAAFSCVtBAAC8CVvXAABaAAFUAABiAABICWCXCWBBCV2TAAAoCV8ZCV5RAACyCV7jAABaAABiCWARCV_jAAD8AACSAABIAAAGAABCAACwAAA8CY5TCXihCW3jCWgRCWLLAABgCWXDCWOJAAB0CWWXCWRFAADICWTBAAA6CWVbAAD4AAFuAABCCWfFCWaJAAB0CWeXCWdBAAD-AAAGAABCAACwCW2ZCWjXAABaCW1JCWmLAAA0CWuFCWpBAAC8CWrDAADyCWtbAAFSAAFUCW0DCWxBAAA6CWzbAAFSAABAAACwAABCAAAmCXhRCXgZCXNXCW8LAAF2CXEFCW_BAADMCXBJAAAeCXDDAAEMAAAGCXMDCXHJAAAeCXJBAAA6CXLbAAAyAAFuAACwCXfJCXQLAAA0CXYDCXTBAAA6CXVFAADyCXXbAAAyAABACXeFCXbBAAC8CXdbAAAyAAFUAACwAABCAACSAABcCY4LCYRjCX6JCXnRAAB0CX5ZCXqbAAFSCXyDCXtBAAAGCXvFAAAICXxXAABaAABACX4FCX1BAAC8CX3XAABaAAEKAABKAAAmCYQXCYHDCYERCX_BAABwCYBbAAD4CYDFAAAIAAFuCYGZAABaAAAmCYPBCYOFCYLRAAD-CYNZAABaAAAmAABKAAGQAABCCY3RCY2ZCYnDCYeXCYXBAAGACYZJAAAeCYbFAAAICYdbAAAyAAFuCYmJCYhBAAAGCYjFAAAICYlbAAAyAABAAABCCYvJCYqXAAAeCYuBCYtFAAC8AABKAAGmCY1BCY0FCYzXAADMAABCAABKAAGQAACSAABcAAA8AACECcgXCatFCZCbCY_nAAA-CZBJAAAiAACcCZ2TCZhLCZGVAAAoCZURCZTJCZKZAAAeCZSjCZNhAABgCZPBAAC8CZRDAAAIAAA6AAB-AACcCZgjCZfJCZeZCZZhAAC2CZbBAAC8CZdDAAAIAAA6AAAmAACcAABcCZ1JCZkBAAC8CZ0DCZzhCZoVAAAoCZuRCZrZAAAeCZtjAADIAAB-CZyZCZxjAAFYAABcAAAmAAC-AAFWAACcCasVCaRRCaQJCaFLCZ8ZAAFcCaEjCZ_hAAFaCaBBAAC8CaDDAAAIAAA6AAB-CaHBAAC8CaPDCaOhCaLjAADACaNZAAFcAAB-AAC-AAFWAACcCarjCaeLCadZCacJCaXhAAC2CaZBAAC8CabDAAAIAAA6AACcAAAyCaqhCapZCakDCajJAAFYAACcCaoBCanJAAC8AACcAAFWAAAyAAC-AABiAAAWCbtDCbsBCa_bCayLAAEICa0nAADUCa4VCa3JAAAiAACcCa-hCa9TCa8JAAAiAACcAACEAAA8CbTVCbSJCbDLAAAGCbRhCbKRCbHjAADACbJZAACyAAB-CbMTAAC0CbQZCbPjAAC6AABiAAAyAAC-AACcCbrTCbgRCbfJCbYLAAAGCbehCbbZAAAeCbdjAAB6AAB-AAC-AACcCbqjCbpZCbkhAAC6CboLCbnJAAAGAACcAAC-AAAmAABcAAAWAAB2CcfLCcehCb5bCb2TCbznAAD0Cb1JAAAiAACcCb4JAAAiAACcCcLTCcKBCcJJCb-VAAC0CcERCcBZAAAeCcDjAABgAAB-CcIZCcHjAAC2AABcAAAmAACcAAB2CcdVCccBCcVRCcQZAACyCcUjCcTJAACoAACcAAB-CcbZCcajCcZJAAC2AACcAABiAAAyAAB2AAAWAABKAACwAAC4AADCCoqFCjrNCgGBCenDCc6bCcvnCcqhAADYCcsLAAAICcuPAAAMAAC-CcxXAABACc5fCc0JAAC8Cc2hAAA6Cc4LAAAIAADuAAA2CdyTCdXfCc-hAAA6CdALAAAICdWPCdDJAAC8CdNjCdGRAAD-CdMXCdJVAAAsCdLZAABaAAAmAAEkCdVZCdUXCdRRAADMCdTVAAAsAABcAAEkAAB-AAC-CdxXCdaJAAC8CdwPCddVAAAsCdnRCdgLAAAICdmhCdjjAADICdlZAADMAAB-AAA0CdvZCdujCdrhAAC6CdtLAAAIAAA0AABcAAAmAACcAABOCemVCeNfCd2hAAA6Cd4LAAAICeERCeDPCd8jAAGGCeCZCd_JAAC8CeBXAAEeAAEkAAB-AAC-CeMZCeHJAAC8CeLXCeKjAABaAABiAAEkAAAyCelXCeQJAAC8CecRCebPCeULAAAICeahCeXjAAF6CeZZAAEeAAB-AAA0AACcCekZCejjCeghAAC6CeiLAAAIAAA0AABiAAAyAABOAAAWCgFhCfefCerLAAGCCexbCeuJAAC8CewXAABAAAGgCfJTCe0JAAC8CfIXCe_jCe4RAAD-Ce6ZAABaCe-VCe9PAAAsAAASAAAmCfHZCfCRAADMCfGVCfFPAAAsAAASAABcAAB-AAEiCfdVCfMJAAC8CfcXCfXRCfSjCfRPAAGGAAASCfWZCfVPAAEeAAASAAB-CfbZCfajAABaAABiAAAyAAEiAAAWCgEXCfhJAAC8CgDLCfkbAABACf0TCfzPCfoVAAAsCfuRCfrjAABgCftZAADMAAB-CfyZCfxjAAGIAABcAAAmAACcCgCVCf9RCf8PCf5jAACUCf7ZAAEeAAB-AACcCgBZCgAjAAGIAABiAAAyAAAWAAEwAAC4AADOCjqfCivhChCbCgRnCgMLAAD0CgOJAAD2CgQDAADYAAAGCgVJCgUXAAAiAAAqChBXCgujCgZLAAFMCglTCgcRAAD4CgkDCgfZAABaCgjPCgiVAAAsAAAmAABoAAAGCgtVCgsPCgpRAAD6CgrZAABaAABIAABoAACECg6VCgxLAAFMCg5PCg4ZCg1RAAAuCg3TAAAsAABiAACSAABoChARCg_TCg-ZAAAyAACSAACEAABcAAAqCiETCiDXChWDChLRChIjAADIChKZAAEMAAB-ChRVChOPAAAsChQJAADyAABoChVZChUjAABaAABcAAAmChuLChjjChaRAABgChcZAABaChiVChfPAAAsChhJAAA0AABoAAAmChtZChmRAAF2ChsVChpPAAAsChrJAAA0AABoAABcAAB-CiCPCh5jCh0RChzJAAB0AAAGCh2VAAAsCh4ZAABaAAAmCh7VAAAsCiBRCiAZCh_JAAAeAAAGAAB-AABcAAASAAAqCiuVCitXCiaZCiJjAABaCiZRCiSPCiNDAAGECiPLAAEECiRJAAAYAAAGCiYJCiVDAADyCiXLAAA0AAASAABoAABiCisRCirjCikPCifDAAF6CihLAACUCijJAAB8AAAGCiqJCinDAADyCipLAAA0AAASAABoAAB-AAAyAAAqAAAWCjpDCiyLAAAICjoPCjRVCi8bCi3nAAAMCi7JCi6XAAAiAAAqAAEgCjQXCjHjCjCRCjBJAAB8AAEgCjETAAAsCjGZAABaAAAyCjJTAAAsCjPRCjOZCjNJAAAYAAEgAAB-AABiAAAqCjnTCjgRCjfJCjYbCjXXAAAiAAAqCjajAAB0CjeXCjdZAAAeAAB-AAAqAAEgCjmXCjljCjkZAABaAAAmAABcAAAqAACEAAC-AADOAAE6CopPCnWDClZBCksfCjxhAAA6CkrLCkCbCj1nAAAQCj7TCj4JAAAGCj6XAABAAACGCkBVCj-XAABACkAJAAAGAACGAACECkWTCkFJAAAGCkVXCkOZCkJRAADMCkLVAAFkCkNjAABaAABcCkUjCkRRAAD-CkTVAAFkAAAmAAB-AAAiCkqVCkhRCkajAAFqCkcJAAAGCkgXCkfZAAFAAAB-AAAiCkpZCkkJAAAGCkoXCknjAABaAABiAAAiAAAyAAAWAABMClYXClXJCkwbAABAClCTCkzLAAAGClBhCk2VAADQCk8RCk5ZAADMCk7jAADIAAB-ClAZCk_jAAC6AABcAAAmAABMClWVClNRClGLAAAGClMhClJjAACaClLZAAAYAAB-AABMClVZClQLAAAGClUhClTjAAC6AABiAABMAAAyAAAWAABWAAC4CnVXCnMJCmpVCmGnClfbAACWClxhCliTAAGkCloRClljAADgClnZAAAYAAB-ClwZClrLAAA8ClvfClujAABaAABiAAE6AAAyCl9jCl0RAADgCl8LCl3TAAFkCl7ZCl6fAABaAAE6AAAyAABMCmFZCmELCmBRAAAYCmDTAAFkAABiAABMAAB-CmofCmXLCmQjCmLRAAB8CmNZAABaCmPTAAFkAABICmSTAAFkCmWRCmVZAAAYAACSAABiCmnhCmgjCmbRAAB8CmdZAABaCmfTAAFmAABICmmZCmjRAAAYCmlTAAFmAABiAACSAABMAACYCnLTCm6jCm5fCmyLCmvRAAFCCmxZAABaAAAmCm4hCm1RAADICm3ZAABaAAAmAABMAAE6CnKRCnFZCm-LAAAcCnAbAAAyCnEfCnDhAAEMAABMAAE6CnJbCnInAACWAACSAAB-AABcAACECnUnCnTbCnQhAADYCnSLAAAQAABMAACsAADWAAAqCooLConhCoCfCnbJAAA0CoBXCn-BCnvTCngbAABACnoZCnjRAADMCnlVAAFoCnnjAABaAABcCnujCnrRAAD-CntVAAFoAAAmAAB-Cn9VCn4RCnzjAACUCn1ZAAEECn3bAABAAAB-Cn8ZCn7jAABaAABiAABIAACECoAnAAA8AADWAACGComXColBCokJCoVTCoORCoJZAADMCoLjAADECoNbAABAAAB-CoQVAADQCoUjCoTZAAC2AAAmAABcCojVCoeRCoZjAACUCobZAAAYCodbAABAAAB-CoiZCohjAAC2AABiAABIAACEAABWAAE6AAC4AADOAADKAADCAAAC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0697
