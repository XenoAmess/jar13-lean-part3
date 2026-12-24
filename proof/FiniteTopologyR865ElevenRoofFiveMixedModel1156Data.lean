module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1156

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1728, 1344, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 136, 144, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [40, 528, 544, 1040, 1056], [66], [68], [136], [129], [513], [130], [260], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨24682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532569, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278720, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨25356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279308, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1292, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨6192, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1429, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨7574, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨10320, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12384, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨18490, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21766, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120069, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27909, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19717, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116896, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨197472, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨118928, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨870, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28819, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨192662, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307203, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨405510, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨853, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨28832, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨972, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨20640, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨169990, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨197578, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨656320, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197459, ⟨[(0,6), (1,6), (0,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20490, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24665, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170156, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨196780, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨98352, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨327776, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨608304, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨280656, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨294992, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨18576, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608259, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨536736, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13984, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨591110, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨609110, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165129, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨20048, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13228, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨6313, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674640, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨19766, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨216368, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨218368, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203600, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨6998, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533414, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217100, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1446, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨19292, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337968, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨12490, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨98458, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13834, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110672, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨12371, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨344224, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202757, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨348160, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403461, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨163996, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11013, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨98473, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨11062, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨328454, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨345350, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨598790, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨281398, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (4,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨337923, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨665654, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨164809, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨403510, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨197898, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨164688, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨165264, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨198048, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨171274, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨170954, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨6298, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨171424, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨170848, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨203721, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨307248, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨204176, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨569347, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨204041, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨569392, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨536633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨99158, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨404745, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13062, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨406794, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨20627, ⟨[(0,6), (1,6), (0,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184470, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295685, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨215205, ⟨[(0,6), (2,6), (1,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108640, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨733196, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852025, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21446, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329226, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨534586, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99173, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨99749, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819258, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19397, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557114, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565328, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨793509, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188508, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7589, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787349, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190476, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189776, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189193, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793494, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221292, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598112, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨222560, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨122985, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨126985, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124938, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨122970, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793957, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787814, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209664, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787366, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163894, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨191744, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7013, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨164707, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨165283, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311354, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1642, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨10339, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨278617, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11920, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨733333, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨564166, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨564486, ⟨[(1,6), (2,6), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨175552, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨590790, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨109318, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨110022, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨99734, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨207619, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨11717, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨208323, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198035, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨345397, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328501, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨312581, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110240, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨279893, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30005, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108746, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110090, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13109, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨22112, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118368, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344211, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563210, ⟨[(1,6), (4,6), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409749, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182284, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨183552, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21356, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25510, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190630, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116746, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20067, ⟨[(0,6), (1,6), (1,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22099, ⟨[(0,6), (1,6), (0,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185603, ⟨[(0,6), (1,6), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨176899, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨216323, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25958, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189795, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189347, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786521, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189328, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176214, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨123798, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25493, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222547, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25941, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111365, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨225429, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206949, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222112, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123813, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409766, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197945, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨557200, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99930, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨26787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1625, ⟨[(0,6), (4,6), (0,7), (3,7), (3,8), (4,8)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165178, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨282720, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨280675, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨112272, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨533397, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312630, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311459, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7770, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10441, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨7785, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨99945, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨202908, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨295011, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨405557, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨295734, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨110793, ⟨[(0,6), (4,6), (3,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨207664, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨11164, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨282707, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨655509, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589971, ⟨[(0,6), (1,6), (0,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨591456, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673797, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨609125, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨338074, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨21813, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335504, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨334748, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨403612, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404880, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨536723, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917670, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535862, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333904, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329376, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328620, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨338089, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨589881, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598837, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨591157, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨295113, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BZWdAYvPAJQJAAFXAACEADDlAAINAAAKABghAALLAADEAANZAADIAAzDAAQHAACcAASBAAGoAAiTAAVVAAAeAAXfAABUAAdjAAaRAABEAAcFAAB4AAAYAAhFAAgRAADWAACQAABCAAyVAArRAAmfAABUAAoFAADYAAqjAADKAABCAAtfAABUAAxFAAwjAAB4AAD4AAFqAAICABfBAA2fAABUABOTABFFAA-RAA7HAAAOAA9nAAFAAAGqABAHAAAOABCVAAAeABEjAAGsAADwABHVAAAeABJHAAAOABNRABMjAABEAABoAAAYABQHAAAOABYFABTjAAGsABXRABWVAAAmAAFyAAD4ABeRABdVABcjAADKAABoAAFyAABOAABkABifAABUADCZABlLAABmACTBABoDAAEUACATAB3FABwRABtnAAFAABvHAAAOAACeAByVAAAeAB0jAAGsAB2HAAAOAADoAB5VAAAeAB7HAAAOAB_RAB-jAABEAAB4AAAYACKFACDjAAGsACJRACGVAAAmACIHAAAOAAFyAABKACSRACNHAAAOACRVACQjAADKAAB4AAFyAABOADBbACwTACXVAAAaAChHACeFACbRAAAUACdDAABwAABAACgDAABwAABAACpjACoDAClRAABEACnFAABYAAAYAABAACvDACuFACtRAAEQAACQAABCAABAADADACzHAABwAC_VAC6jAC3RAADKAC5FAABYAAEsAC-FAC9RAAA0AABKAABCAAIEAABAAAEeAAAsAIjbAEEZADHLAABcADJNAAAEADVDADMBAABQADUhADPHAABwADRfAABMADTnAACoAAEYAAB8AEDhADYfAABMAECBADrFADcjAAHcADkTADfRAAHSADhVAAAaADjnAACoAACgADqRADnVAAAmADpHAAAOAAFyAABEAD3TADuVAAAaADwnAACoAD2RADzHAAAOAD1jAAFeAAE0AAFcAEBRAD6nAACoAD8HAAAOAEAVAD_jAACqAAE0AAAgAABOAAIIAAB8AEGNAAAEAHUhAGFDAEwnAELBAAIYAENHAACeAEhRAEWTAERFAADcAETjAADaAEVfAAHoAABCAEYLAAIiAEgVAEbFAACMAEdfAAHoAEfjAACgAABCAAICAEjfAAHoAErTAEmVAAAaAEqFAEpjAAB4AACQAAAYAEvFAEujAAB4AABEAAEaAFYHAEzLAAASAFJRAE-TAE3jAAFYAE5FAAAUAE7BAAAOAE9fAAC8AABCAFIVAFBfAAC8AFDBAAAOAFFFAAAYAFHjAADoAABCAAAgAFLBAAAOAFTTAFOVAAAaAFSFAFRjAAB4AACgAAFaAFXFAFWjAAB4AABEAAFqAF4RAFpBAFiFAFdLAAAAAFfTAAHSAFhVAAAmAAAgAFojAFlTAAHUAFnVAAGQAAAgAAE0AF3fAFwFAFtTAAHQAFvVAAGIAAAgAF2jAFzTAAHMAF1VAADsAAAgAAE0AAEYAGAFAF7jAAB4AF_TAF-VAAAaAACgAABEAGETAGDVAAAaAAAYAAAQAHTBAGynAGJLAAIiAGhTAGWFAGNRAAHSAGPHAAAOAGRVAAAaAGTfAAHoAGVjAAIWAADwAGYVAAAaAGafAAHoAGcHAAAOAGgRAGfjAADaAABoAAAYAGjHAAAOAGtRAGsVAGnjAACgAGpFAAAmAGrfAAHoAABoAAFyAGxjAGwFAAIWAABOAABEAG0HAAAOAHEFAHDfAG8RAG5TAAHSAG7VAAAmAAAgAG-jAABCAHCTAHBVAAAaAACgAABEAAGqAHORAHNfAHMjAHJTAAHMAHLVAADsAAAgAAE0AAGqAHSVAHRTAAAaAAAQAAAYAABkAIifAHXnAAHoAH9TAHqjAHbRAAHMAHlDAHkLAHfFAAFiAHhHAAASAHjVAAAaAAAYAAB8AHpHAHoBAAAOAABkAACeAH2FAHzRAHuBAAHSAHyDAHxLAAG0AAB8AABkAH1VAAAaAACgAH8DAH7HAH6BAAAOAADGAAE0AAB4AIhVAIQRAIBjAADsAIJFAIEBAAAmAIIDAIHLAAC0AAB8AABkAIPDAIOBAINHAAAOAAE0AADGAAB4AIaFAIZjAIUBAABCAIYDAIXLAAFiAAB8AABkAABEAIgDAIfLAIeHAAASAAAQAAB8AADWAAAgAAAsAI5hAI4fAIvBAIoDAABAAIqnAAHoAIsHAAAOAIuZAABMAAA4AIxnAAHoAI3HAI0DAAC8AI2ZAABMAABkAAEMAABGAJHDAJGZAI9LAABmAI_BAAEUAJFfAJCnAAHoAJEHAABwAAEMAABGAABIAJPBAJOfAJLnAAHoAJNHAAAOAACeAABGAADgAP0LAKzNAJUbAAAEAJWlAAAKAJYZAABmAKyhAJbnAAIiAKLHAJeDAAASAJ2fAJlTAJiBAADSAJkXAAA-AABkAJtjAJsVAJpBAADSAJrXAAA-AABkAAAcAJ1RAJ0VAJxBAADSAJzFAAAYAABYAAAcAABEAKKBAJ7TAJ6XAAAuAABGAKDjAKCVAJ_FAAB2AKBRAADuAAEQAAAcAKJRAKIVAKHFAAAYAABYAAAcAABEAABWAKhTAKgDAKPVAAAiAKVjAKSFAAB4AKURAABKAAAYAKbBAKaFAKZRAABOAACgAAE0AKfFAKeRAABOAACgAAE0AAA4AKxVAKqRAKpDAKmjAADuAKoFAAC0AAE0AAA4AKwFAKvjAKuDAAB4AAA4AABEAAAQAAAcAABIAMFhAK2ZAABmALCDAK5HAAASAK7nAAIiAK9lAADEALBBALAfAABAAACCAAHKAL6bALJXALGfAAA-ALIlAADEAACCALjTALMlAADEALOnAAIiALifALhBALYRALTFAAHiALVjAAHgALXHAADSAAE0ALaHAADSALcVAAAaALgFALfjAABCAACgAAAYAABkAACCALllAADEAL5fAL4BALpHAADSAL3VALyRALtjAADuALvFAAEuALxnAAIiAAE0AL2FAL1jAABCAABEAACuAAH-AABkAACCAMEBAMBfAL-HAADSAMAnAAIiAAA4AMDlAADEAACCAADCAMHZAABmAPTbANwXAM9BAMMHAAAuAMODAAHsAMsVAMRTAAAaAMfFAMURAAA6AMafAMXjAABCAMZlAABGAABEAMejAMdlAADMAACCAADqAMrjAMmRAMjfAAFoAMllAADKAACCAMqfAMplAABGAADWAAEKAAB4AM8nAMvfAACYAM7TAM2jAMzFAAIeAM1RAADaAAAYAM6FAM5RAADQAADoAAB4AAHqAACeANHfANAlAABGANGDANDHAAASANFnAACYAAHKAACaANvDANcTANblANMVAAAaANUFANPRAAG0ANRjAAHkANTHAAASAACQANWHAAASANajANZRAABEAAAYAABCAACCANeHAAASANulANnjANiFAAHkANmRANlVAADKAAHuAABaANtRANsFANrVAAC0AAHuAABCAADqAACCAABAAOoDAOnlAOMTAN1VAAAaAOBFAN4RAAG0AN6jAAHkAN8HAAASAOABAN_fAAH8AAAsAAECAODHAAASAOHjAOGRAABEAAAYAOLBAOKfAAH8AAAsAADGAOajAOPFAAHkAOZfAOSBAAH8AOYRAOVVAADKAOXHAAASAAHuAABaAAAsAOmfAOdBAAH8AOlRAOkFAOhHAAASAOjVAAC0AAHuAADGAACsAAAsAAI6APSfAPRBAOuHAOtlAABgAAI6APATAOxVAAAaAO5jAO0FAABCAO4RAO3lAABEAAI6AAAYAO_FAO-RAO9lAAEaAAI6AADoAAB4APQVAPJjAPEFAABCAPIRAPHlAADKAAI6AACuAPPFAPORAPNlAAGWAAI6AACsAAB4AAH-AABkAAAsAPnDAPmlAPlfAPYBAAH8APaHAAASAPknAPhTAPeVAAAeAPgXAACYAAAqAPjXAACYAAAqAAAGAADAAABIAPzBAPyfAPtHAPslAABgAABIAPxnAPwXAACYAAAqAAA4AADAAADCASyNAP3lAAAKAP5bAAAEARxXAQ4ZAQlDAQchAP_nAACoAQBHAABwAQPFAQEBAABkAQKVAQHRAAA0AQJfAAAsAAEYAQOTAQNfAAAsAAEYAAAcAQVTAQSBAABkAQUfAAAsAAEYAQbRAQaVAQZjAACqAAE0AAAcAAAQAQeBAABkAQinAQhfAACYAAB6AQkHAABwAAEkAQvhAQonAACoAQqfAAAsAQuHAQtBAAAuAAAAAAEwAQ3BAQyHAAAuAQ2nAQ1fAACYAAB6AACeAAAAARwfAQ7nAACYARbHAQ-BAAAuAROTARHFARCRAABiARGDARFhAAG4AABIAAAAARNjARMhARLDAAG4AAAAAABIAAIKARWRARVVARSjAAGwARUFAAAYAAIKAAAcARaFARZjAAGuAABEAAGiARvBARiTARhDARghAABAAABIAAA4ARqRARpVARmjAAGwARoFAAA8AAE0AAAcARuFARtjAABCAABEAAAQAAEGAAD8ASxZASwhASLDAR2nAACoAR4HAABwAR-TAR9BAR8fAABAAABGAAEMASGRASFVASEBASDfAABAAABGAAEMAAAcASKjASJFAAB4AAAQAABEASNnAACoASvHASeFASXTASSRAABiASUjAACyASWVAAAiAACgASdVASaRAAAYAScjAACyAABEAAAcASujASpTASiVAAAiASoBASnRASmfAADkAABGAAI4AAAAAStRASsVAACqAAAcAADUAADiAAEqAAC4AAAkAWUhATxZATEDAS3HAABwAS5nAACoAS_BAS8lAADIAS-fAABAAACCATDbATClAABIAAHKAAAGATGlAADIATwfATJXAAAsATvbATuBATNHAAFSATfTATQVAAAaATYRATTjAAFeATVFAAHaATXnAACoAAE0ATeFATbjAABCATdnAACoAACgAAAYATtVAToRATjjAACqATlFAAA2ATnnAACoAAE0ATsFATrjAABCAABEAABOAAFyAAAAAAAqAACCAWTbAWSXAU9fAT6HAT3DAAFUAT5BAAAuAAAAAUkBAUPFAUERAT_VAAA6AUBTAADQAUDDAABAAAFyAUGjAABCAUIlAABGAUKnAACYAUOTAUNVAAAaAACgAABEAURDAABAAUbVAUUTAAAaAUaRAUXjAAFoAUZnAACYAAE0AABOAUjRAUiTAUfjAAFmAUhnAACYAAE0AAFyAAAYAUsTAUnVAAAaAUpnAACYAUrlAABGAAHKAU8VAU1RAUwjAAFoAUynAACYAU0lAABGAAHKAU7FAU4lAABGAU6nAACYAAHKAABaAAHuAVnBAVAHAAAuAVEDAVDlAADgAACCAVWVAVHTAAAaAVPFAVKRAAA6AVOjAVNlAADMAACCAADqAVVRAVUjAVTlAADKAACCAAFiAABOAVmnAVfFAVajAAIeAVeRAVdTAADQAAFyAAHwAVlRAVkTAVjjAADaAAFiAAFyAAAYAAE2AWRDAVsHAVrlAACcAACCAV-TAVvVAAAaAV3jAV2lAVzRAABEAV1FAAB4AAAYAACCAV9nAV8FAV7RAADcAACQAABCAAEYAWIFAWHlAWGVAWDRAADYAWFjAAB4AADqAAHuAACCAWQRAWPnAWOVAWNjAACgAABCAAHuAAEYAABaAAAAAAAkAAAwAYibAYhfAXaBAWtXAWaHAAAuAWmVAWjRAWejAAFoAWgFAAA6AWinAACYAAE0AWllAABGAAB8AWonAACYAWsDAWrlAABGAAB8AACeAXZlAXGTAWxVAAAaAWzHAABgAW9RAW2jAABEAW4FAAEaAW8DAW7ZAABWAAAkAAB4AXBDAXAZAABWAAAkAXFFAXEjAABCAADoAAAYAXIHAABgAXMDAXLZAABWAAAkAXYVAXTRAXQjAADKAXSFAAGWAAB4AXXFAXWjAABCAABKAABOAAFyAAB8AYglAYLTAXeVAAAaAX2jAXhRAABEAXrHAXkFAABeAXqDAXnXAABGAXpZAABwAAAkAAAAAX1nAXuXAABGAX0DAXzFAXyZAABYAAAkAAAYAAAAAAJEAYKFAYBHAX6RAAAUAX8XAABGAYADAX_ZAABwAAAkAAAAAYJDAYIRAYFXAABGAYHZAAEQAAAkAAHmAAAAAAFkAYNXAABGAYfDAYeZAYRHAABwAYdVAYYjAYVRAADKAYXFAABYAABaAYcFAYbRAAA0AABKAAFkAAHuAAAkAAAAAAB8AAB6AYufAYpBAYoXAYnnAACYAAFMAAAqAYtnAYsXAACYAAAqAAFMAAB6A2THAnCnAdNhAY0DAACeAbIBAaTbAY4XAAAuAY6ZAACoAZmJAY9NAAAGAZTTAZIRAZBFAAAUAZDVAAAaAZFfAAEYAZHjAADaAABoAZKVAAAaAZMLAAJEAZOfAAEYAZSFAZRjAAE0AAD2AAC0AZVLAAJEAZXfAAEYAZfjAZaFAAE0AZeRAZdVAACgAAAiAABOAZlRAZkFAZjVAAAYAAAiAABoAAD4AZ6TAZpVAAAaAZxFAZsRAAAUAZufAAEYAZwjAAE0AADsAZzfAAEYAZ5LAZ4RAZ3jAADaAABoAAAoAAAkAZ8fAAEYAaIjAZ_FAAE0AaHLAaCNAAFMAaGRAaFVAACgAAAiAACuAAAkAaSLAaLNAAFMAaRRAaQFAaPVAAAYAAAiAABoAADqAAAkAbDlAacJAaXLAAEkAaZNAAF2AabZAACoAAAwAaefAABgAagZAACoAawFAajjAABeAapTAamVAAAeAaoRAAAQAADsAarXAAAuAavNAauLAAB8AAAkAAAqAayXAAAuAa8TAa1VAAAeAa7jAa6LAa5NAAB8AAAqAAAkAABoAbCRAbBLAbANAAB8AAAqAAAkAAEQAbFXAAAuAbHfAAEYAABGAbKZAACoAdMXAcTbAbOfAACYAbmTAbRVAAAaAbXRAbUFAAAUAbWjAADaAABCAbfLAbaJAAB-AbeFAbdjAAE0AADsAAAmAblJAbkFAbjjAAE0AAFuAAC0AAAAAb4LAbpNAAFMAbrJAAB-AbzRAbyVAbvjAACgAbxFAAAYAABCAAAiAb3FAb2jAAE0AADqAABaAcEFAb7jAAE0Ab_NAb-JAAAqAAAAAcDRAcCVAAAYAAAiAAFsAcORAcNJAcINAAAqAcMVAcLjAACgAABCAAAiAAAAAcSJAcRNAAAqAABOAAAAAcVfAACYAdLlAcuTAcZVAAAeAcjFAccRAAAQAcejAABeAciJAchLAAB-AAFuAADsAcpJAcmLAAB-AcoNAACAAAAwActLAcsNAAB8AADCAAAAAc8LAc3jAcyFAABeAc0JAAB-Ac2NAAB8AADCAc5NAAB8Ac7JAAB-AADCAdEFAc_jAABeAdDNAdCJAACAAAAAAAAwAdKRAdJJAdINAACAAAAwAAAAAAEQAABWAABkAhTfAdQBAAEYAdSXAACYAf0bAeNTAdWVAAAaAdsFAdZRAAAUAdjJAdgLAddDAAE2AdfZAAEEAABkAdijAAE0AADuAdpZAdmDAAA4AdojAAE0AAGQAdrjAAE0AAD-Ad-DAdvZAAA4Ad3JAdyLAAE2Ad2RAd1jAADaAADGAAE-Ad9LAd8RAd7jAADaAADGAAAmAAAkAeIJAeHZAeCLAAEEAeGRAeFjAADaAAB4AAC0AABkAeMRAeLjAADaAAB4AAAmAezDAeQZAAA4AeiJAeTLAAE2AeVNAAE4AehVAecjAeZFAAE0AebRAACgAAFqAegRAefFAAAYAADGAABKAAAiAeyLAelNAAACAexVAesjAepFAAE0AerRAACgAABaAewRAevFAAAYAADGAACsAAAiAAAkAfNJAe2NAAE4AfCFAe5jAAE0Ae9LAe8ZAAEEAABkAfBRAfAVAAAYAAAiAABKAfGLAfFZAAEEAABkAfMRAfLVAfKjAACgAAB4AAAiAABOAfhFAfQjAAE0AfaRAfZLAfYZAfVNAAAwAfXVAAAYAAAiAABkAAAAAfgNAffLAfeZAAAwAABkAAAAAABuAftRAfsLAfrZAfmNAAAwAfqVAfpjAACgAAB4AAAiAABkAAAAAfzLAfyNAfxZAAAwAABkAABaAAAAAhOlAgjFAf4jAABeAgKTAf7RAAAQAf9VAAAeAgFDAgCJAgBLAAEwAADuAgEZAABwAAD-AgJJAgINAACCAAGOAAGQAgaJAgTDAgOLAAEwAgQZAABwAgSNAACCAAAwAgVNAACCAgZRAgYVAAAYAAAiAAGKAgeRAgdVAAAYAAF4AgiZAghDAABwAAGKAAFeAg7JAgsDAgnLAAEwAgpNAACCAgrZAABwAAAwAguNAACCAg2RAg1jAgyVAACgAg0TAABEAAAiAAB4Ag6TAg5VAAAeAAGMAADQAhJRAhCjAg_VAACgAhBTAABEAAF4AhILAhHZAhGNAAHyAAAqAADGAAFkAhNTAhMVAAAeAAAmAADQAhSDAhRZAABwAABIAADgAkRbAiwBAhXXAAAuAiHJAhaNAAAGAh0TAhdVAAAaAhpFAhgRAAAUAhoZAhjDAAA4AhlLAAEGAhnjAAE0AADuAAAsAhzZAhsDAAA4AhuLAAEGAhyRAhxjAADaAAB4AAC0AAAsAiGZAh3DAAA4Ah5LAAEGAiBRAiAVAh9jAACgAh_FAAAYAAB4AAAiAiFFAiEjAAE0AABKAABOAAAsAivZAicTAiLVAAAaAiTRAiOFAAAUAiQDAAA4AiSjAADaAAB4AiVDAAA4AibLAiaFAiZjAAE0AADsAAGIAAB6AieDAAA4AiuLAihNAAAwAipRAioVAiljAACgAinFAAAYAAB4AAAiAitFAisjAAE0AADqAAEKAAB6AAAsAkQDAjTTAi0VAAAaAjCFAi3RAAAUAi5ZAAA4Ai7jAAE0AjBJAjALAi_XAAAyAAAsAADuAADsAjEZAAA4AjOLAjNXAjIJAAAyAjMRAjLjAADaAABCAAAmAAAsAjSRAjRjAADaAABCAAEuAjVZAAA4AjpLAjoXAjZJAAAyAjbNAAACAjjRAjiVAjfjAACgAjhFAAAYAABCAAAiAjnFAjmjAAE0AADqAABaAAAsAj9jAjsFAAE0Aj2RAjvVAACgAj1JAj0NAjzXAAAqAAAsAAAiAAB6Aj8JAj7NAj6XAAAqAAAsAAEsAAB6AkJRAkIJAkHXAkCNAAAqAkGVAkFFAAAYAABCAAAiAAAsAAB6AkPJAkONAkNXAAAqAAAsAABKAAB6AABAAm5lAlcTAkVVAAAeAktFAkYRAAAQAkajAABeAksJAkjXAkeBAAAuAkiLAkhDAAAyAABAAADuAkrNAkmBAAF2AkqZAkpDAABwAABAAAAsAAGAAADsAlJBAk8JAkxNAAF2AkzXAAAuAk7LAk2DAAAAAk6jAk5RAABEAAGGAAB4AAEeAk-XAAAuAlIZAlBDAABwAlHRAlGLAlFNAAHyAAAqAAB6AAGIAAAsAlbDAlWLAlNZAABwAlVXAlQJAAAyAlURAlTjAABEAABCAAAmAAAsAlaRAlZjAABEAABCAAEuAABAAmOXAlfBAAAuAl7jAliFAABeAluRAllVAACgAlpJAloNAACAAAAiAltZAlsDAABwAABAAAH2Al2JAlzLAlyZAAAkAAHaAl1NAACAAAEsAl6ZAl5DAABwAABAAAHaAmNDAl-ZAABwAmEJAmBLAAAyAmDNAACAAAAwAmMRAmLLAmKVAmJFAAAYAABCAAH2AAB6AAFeAABAAm4ZAmnNAmejAmTFAABeAmVDAABwAmdRAmYVAACgAmcJAmbBAAF2AABAAAF4AAGEAmgDAABwAmmBAmjJAAF2AmlLAAHyAAB6AABAAmxRAmwVAmrjAACgAmtFAAAYAmvDAABwAAB4AAAiAm3jAm0FAABeAm2DAABwAAGEAAFmAAAsAnBXAnAZAm9BAAAuAm_DAABwAABAAABIAABGAv4bAq_lAoYhAnHDAACcAnJZAABIAnzXAnMfAABGAnyJAnPNAAAqAnhVAnSTAAAaAnaRAnVBAAAuAnXjAADKAnZFAAAYAABCAngjAndFAABeAnfLAAC4AABOAABsAnxTAnqRAnlFAAAUAnnjAABEAnpBAAAuAABCAnwjAntFAABeAnvLAAC4AAC0AACgAAAiAAHoAoXBAn2fAABgAoWJAn5NAAByAoJRAoAFAn9TAAAUAn_VAAAYAAAiAoEVAoDjAADKAABoAoITAoHjAABEAABoAAAiAoRTAoMVAAAaAoQFAoPjAABeAACgAAF-AoVFAoUjAABeAABsAAF8AAHoAABkApMBAobfAABgApLJAoeNAAByAo2VAohTAAAaAotRAokFAAAYAomXAAAuAoqDAopZAABwAAAsAosjAADKAAB4Ao1LAowDAAAAAo0FAozjAABeAABsAAGCAAIiApKLAo5XAAAuAo7DAAAAApDFApCTAo_RAAAUApBjAABeAACgAAAiApJRApIjApHTAABEAAAiAAB4AACMAAIiAAHoAqOJAqNLApuDApRNAAACApTfAAFwApjTApcFApXRAAAUApZVAAAaApbjAABeAACgApeVAAAaApgXAAAyApiZAABwAAAsAppjApmZAABwApoXAAAyAAAsAprXAAAyAptZAABwAAAsAqMfApxNAACCApzXAABGAp_TAp2VAAAaAp8FAp5RAAAUAp7ZAAD8AABkAp-ZAAD8AABkAqHFAqGVAqDRAAAYAqFZAAD8AABkAAAiAqLRAqKZAAD8AABkAAGCAABAAAIiAq-DAqlFAqaRAqTTAAAUAqVVAAAYAqZLAqYNAAACAAAiAAIiAqcjAABeAqkVAqfTAAAaAqjLAqiNAAACAABsAAIiAACgAq9LAq0VAqpTAAAaAqzjAqsZAABwAqyfAqvRAADKAqxNAAACAABaAAHoAAIWAq8jAq3NAAACAq7RAq6TAABEAAAiAAAmAAIWAAIiAAIYAv3NAtQVArDTAAAaAr9JArULArHDAAACArJBAAByArPfArMXAAAqArOZAAAwAABkArRZAAAwArTXAAAqAABkArWBAAByAr8hArlfAraDAAFWArgjArdXAAAqArfZAADAAABkArkFArjRAAAYAABEAAI0ArxFAroRAAAYArwjArrDAAB4ArtXAAAqArvZAACyAABkAABEAr7RAr6jAr1DAADoAr3XAAAqAr5ZAACqAABkAABCAAEaAAIiAsfLAsADAAACAsQBAsPfAsEhAAFQAsKFAsHRAAAYAsJjAABCAABEAsORAsNjAACQAAB4AADWAAHoAsYFAsXhAsUjAAFKAsWRAAAYAABEAAIYAseRAsdjAschAAFOAAIYAAIWAAFAAs1FAs0fAsrXAskjAAFCAsmBAAAuAsqDAsphAAFUAAIiAAAAAszZAsyhAsvRAAAYAsxjAACyAABEAAIiAAAkAAHoAtHDAs8BAs7fAs6hAABAAAIiAAHoAtGhAtFfAtAXAAFUAtERAtDZAABwAAAkAAFAAAHoAAIiAtPBAtOfAtNRAtMjAACQAAI0AAFgAAHoAAAAAuiLAt1JAtUDAAACAtWXAAAqAtohAtZfAAB6AthjAtcFAAFKAteZAAAwAtgBAAByAABkAtnRAtkBAAByAtmZAAAwAABkAACgAtuFAtrBAAByAttZAAAwAABkAt0RAtxBAAByAtzZAAAwAABkAACMAt3DAAACAuLhAuKfAt7BAAFQAuDFAt-jAAFKAuCRAuBTAAAUAAAgAACgAuJRAuGXAAEeAuIZAAAwAABkAAAmAAHoAuXRAuWBAuVTAuQFAAAUAuUfAuTjAAFGAAB4AAHoAAAgAAIYAuhFAugjAuffAucXAAFCAueBAABCAAIYAAHoAACgAACMAv2hAvbJAu6DAunfAAFWAupBAAByAu5TAuwRAutFAAAUAuvjAAFYAABCAu4jAuzFAAB4Au1XAAAqAu3ZAABwAAE-AACgAAAgAvOFAvJjAu-fAAE8AvITAvBRAAAUAvDBAAByAvFXAAAqAvHZAACyAABkAAAgAvNRAvMTAAAUAAAgAACgAvaRAvRBAAByAvZjAvYTAvVXAAAqAvXZAAFeAABkAAAgAAI0AAC0Av1fAviDAvfXAAFUAvhZAABwAAAkAvsFAvrBAvmjAABCAvqRAvpTAAAUAAAgAACgAAAAAv0RAvzBAvwXAAAuAvyZAAFSAAAkAAAAAAC0AAHoAAIiAAAMA2SNAxVlAweJAwXLAwQDAv_BAAAAAwBhAAB8AwJTAwEXAAAyAwGfAACCAwIZAABwAAAsAwLXAAAyAwNfAACCAwPZAABwAAAsAwSBAAF2AwUZAAHyAwWfAACCAAEAAwZBAAF2AwdhAwcZAADIAACIAAIiAxQLAw3TAwiVAAAeAwkhAAB8AwoBAwnfAABgAAHoAw2DAwvFAwsRAAAWAwujAABeAACgAw1jAwyZAABwAw0RAABEAAAmAAIWAAIYAw5hAAB8Aw9BAw8XAAAuAAIkAxPDAxAZAABwAxIjAxHVAxEFAABeAxGRAADKAAH4AAAcAxORAxNFAxMVAAAYAAAcAAF6AADaAAIYAxUhAxTZAADIAACIAAIiAzTTAy0JAyJLAxkXAxbDAAAyAxdZAAAkAxfBAAAuAxjfAxihAAB6AABIAABWAxuDAxnVAAFyAxtfAxqhAAB6AxsZAABwAABIAABGAyCBAyBfAxyhAAB6Ax6FAx1RAABaAx3VAAHuAx5jAABCAACgAx8VAAHuAyAjAx_RAADqAACMAAB4AABGAyIZAyHhAyGfAAB6AABGAADgAABkAyzZAycXAyNDAABwAyPVAACSAybhAyWjAyTFAACyAyVRAACsAAC0AyaFAyZRAAC2AACgAAI0AAIiAyeDAABwAyyBAypFAyiRAABaAykVAAHuAyojAynfAABCAABGAACgAyrVAAHuAyxRAywjAyvfAADqAABGAAI0AAC0AAI2AACIAzILAzHXAy4BAAAuAzADAy7ZAABwAy_hAy-fAAG4AAHoAABIAzGZAzFhAzEfAAAsAAHoAAIYAAIyAAIkAzSZAzRXAzQhAzNDAABwAzPBAAAuAAAAAAIiAAIkAACIA2RVA0yRA0BXAzsZAzZDAABwAzbBAAAuAzlhAzejAACqAzgFAAAYAzkJAzjLAAAkAAI0AAIWAzrJAzoFAAAYAzqLAAAkAAIiAAIYAzuBAAAuAz6DAz5LAzyJAAAyAz0FAAAYAz4jAz3fAAGwAAHoAAIWAACIA0AfAz9jAAGwAz_FAAAYAABYAABWA0dZA0EDAABwA0ShA0HFAAAYA0JjAACqA0RJA0QBA0PLA0OfAAB6AABGAAI0AADMAAIkA0cBA0bJA0WFAAAYA0ajA0ZfAACQAABGAAB4AAIkAADgA0xJA0whA0nDA0ijAADoA0mfA0lLAAB6AACIAABGA0vBA0qFAAAYA0ujA0tLAAHmAACIAABYAABkAABIAAIkA1iFA1hjA1KXA0_ZA04hAACyA06fAAGuA08DAABwA0-BAAAuAABAA1BfAAGuA1JLA1EBAAAuA1IDA1HJAAAyAAHoAABWAACIA1WZA1NhAACyA1VJA1QDAABwA1UBA1TfAABCAABGAADgAAIkA1gfA1fLA1aBAABCA1eDA1dJAAFiAAIkAABkAACIAABGAABEA14DA1tBA1mXAAAuA1sfA1phAABAA1rZAABwAABIAABGA13JA12XA1xZAABwA11hA10fAAG4AAEaAABIAADQAAFAA2GBA2FLA2EhA19XAAAuA2DjA2CJA2BfAAB6AABGAAIkAABEAADWAACwA2QJA2PhA2OZA2NLA2MXAAAkAADQAACwAAEQAADWAAFAAAAcAAAIBQhnBD8VA6xhA2YZAACoA4GXA3RbA2cTAAAaA24JA2fLAAB-A2hNAAAqA2tRA2kjAACgA2sDA2nBAACGA2pfAACYA2rFAACMAABCAAASA23DA2wBAACGA2yfAACYA22FA21jAAB4AADkAABiAAASA3QBA27DAACGA29fAACYA3HFA3ARAAA6A3CjAAIeA3GNA3FLAAFMAAASAADqA3PLA3KNAAFMA3ORA3NjAACgAADOAABiAAASAAAOA3rDA3UBAACGA3qJA3XLAAB-A3pNA3aTAACSA3iRA3djAACgA3fFAACMA3hfAACYAABCA3klAACAA3oFA3njAAB4AABEAACUAAAwAAAOA4FLA4ENA3vJAAB-A3xTAAIcA37RA30jAACgA36BA33FAAA8A35fAACYAADOAAAOA39lAAB8A4DBA4CFA4BjAAIeAABEAAEQAAAOAAC6AAASA5gbA4JTAAAaA5JLA4MNAAFMA4yJA4hRA4YBA4RFAAJIA4TDAAAAA4VjAACgA4XfAAB6AABoA4gDA4bFAACMA4dfAAB6A4fjAACgAABCAABkA4jfAAB6A4rBA4mDAAAAA4qjA4pFAAFkAABiAADyA4xjA4wFA4vDAAB4AABkAABiAADkA4-RA49DA42FAACMA44jAACgA48fA47BAABAAAAOAADOAAD0A5IBA5HDA5CfAABAA5GjA5FFAAB4AABiAADqAAD0AAAOA5fDA5eBA5dJA5ONAAIaA5WRA5RFAACMA5TjAACgA5VfAABAAAB0A5cFA5ZjAAB4A5bfAABAAAD4AABiAAAkAACWAAASA6YDA6NlA52RA5lFAACMA5njAACgA5vLA5qNAAB8A5uBA5tJAAAAAAAqAAIAA51BA50JA5zNAACaAAAwAAAkAACWA54TAAAeA6GBA5_JA58LAAAAA5-NAACaAAAwA6FFA6ENA6DLAAB8AAAkAAAqAAISA6MFA6LNA6KLAAB8AACWAAIAAADQA6RBA6QfAABAAABGA6XJA6WfA6VLAAB6AACWAABGAAAOA6wLA6vNA6clAAB8A6uBA6ljA6kJA6hRAACgA6jfAAB6AABGAAD0A6tFA6sJA6pRAAJIA6rTAAIcAABEAAD0AABYAABkAAC6AAASA_llA60TAAAeA88fA63XAACYA8DJA66NAACCA7YRA69jAACgA7NLA7EBA7BDAAAAA7DFAAGWAAB4A7IZA7HbAAD8AAIAA7MDA7LFAAH6AADGAABkA7RBA7QFAAGWAAB2A7XDA7WFA7VZAAA0AACWAAB2AAASA70LA7rbA7cZAAD8A7kBA7fDAAAAA7jFA7ijAABCAABqAABiA7qjA7pDA7oFAAFiAABiAABkAAD6A7zBA7uDAAAAA7yFA7xjAABCAABqAABiAAIAA8CFA8BDA76BA75jAABCAABKA8AZA7_bA7-jAABYAABKAAIAAACWAAASAABiA87BA8URA8HjAACgA8JFAAGWA8TZA8SDA8NbAABWA8RLA8QNAAHyAAAqAAB2AAB4AAIGA8qZA8hbA8YDAABWA8gLA8bNAAAwA8fFA8ejAABCAABqAABiAAASA8pFA8oNA8lLAAHyA8njAABCAAIQAAAqAAISA80FA8tjAABCA8zNA8yLA8xDAAIIAAD0AAAkAACsA86DA85LA84NAAIIAABiAAAkAAD0AAAOA-4BA-LDA9kXA9RFA9CRAAA8A9KJA9FNAACAA9HjAAIeA9JLAAAAAABKA9MjAAIeA9QNA9PLAAH0AAB6AADqA9bJA9UNAACAA9WLAAAAA9aRA9ZjAACgAAB2AABiA9jjA9eRAACgA9iLA9hNAAH0AABiAAB6AADOA-KZA95JA9oNAAIUA9wRA9rLAAAAA9tjAACgA9vFAAA0AAB2A9yLAAAAA94jA93FA92bAABYAAEeAABiAABKA9_RA98jAACgA9-FAAA0AADOA-JLA-CNAAHyA-IFA-HbA-GjAABYAADqAAAqAABiAAB6AAAsA-hjA-ORAACgA-gJA-VXA-SNAACAA-UFAAIeAABiA-fLA-eZA-ZNAAHyA-dFA-cbAAIKAAGeAABiAAAsAAASAAC8A-3FA-2JA-tNA-mXAACAA-oRAAGaA-sZA-rLAAHyAAASAAAsA-1RA-wXAAA8A-0LA-zZAAIoAAAsAAASAABqAAC8AAB4A_kLA_jDA_IRA-9jAACgA_HFA_ANAAFcA_GJA_DXAACkA_FZAAA0AAAsAAAOAABCA_QNA_LZAAHyA_PXA_OJAACAAAAOAAAsA_ijA_hFA_abA_ZJA_WXAADiA_YZAABYAAAsAAAOA_gJA_fXA_eZAAAkAAIOAAIAAAAOAABiAADkAABAAADSBBlbA_oTAAAaBAwNBAFJA_sfAAE4A_yLA_vXAAAqA_xZAAAwAAAsBAEBA_9FA_2RAAHYA_4XAAAqA_8DA_7ZAADCAAAsAAASBADDBAAXAAAqBACZAADCAAAsAAASAADSBAlLBAkBBATXBAKDAAF0BAQFBANRAAA6BAPfAACYAAC8BASfAACYAAC8BAVZAAAwBAjDBAcRBAZjAACgBAbFAAHEAAIGBAiFBAhfBAgjAABCAABEAAAsAAIsAAD0AAAOBAvfBAoXAACYBAuBBAtDBAsZAAEAAAAkAAASAAAOAAB6BBORBBFfBA0XAACYBBEDBA9ZBA4BAAEABA8LBA7JAAEEAAAOAAB8BBDBBBCJBBBLAAAAAAB8AAI6AAJKAAI8BBNBBBMJBBLLBBKDAAAAAAI8AAB8AACCAAJMBBkDBBjLBBaBBBTJAAAABBZfBBWXAACYBBYZAAEAAAI6AACCBBifBBhJBBeXAACYBBgZAAEEAAJKAAAOAAJMAAB8AAI8BCXXBBofAACYBCCBBBtDBBsZAABkAABIBCBNBB4FBB3JBByRAAA8BB0TAACSBB2jAAIeAABEAAC8BCAjBB_JBB8TAACSBB-RAACgAADWAAC8AAB4AAI8BCWNBCVJBCUDBCHTAACSBCNRBCMLBCLZAAAkAABIAADSBCTFBCSZBCRLAAAkAADSAABIAAEaAABAAAAOAAJMBDhBBDEJBCvDBCcLAAAABCuZBCtNBCkRBChjAACgBCjFAAA0AAB2BCmTAAG8BCsjBCrFBCqfAABCAABGAAJAAABEAAB8AABIBDDNBDCZBDBLBC4RBC1FAAIoBC3jAACgAAB4BC6TAAGkBDAFBC_fBC-jAABCAABEAABGAADWAAASAABIAAI8BDgZBDffBDeDBDTjBDKRAACgBDMFAABCBDSLBDRNBDQTAAGkAAISAAAqAAC4BDdLBDcFBDbNBDYRAAA0BDaTAAGkAABEAAAqAAIuAAC4AAImAABGAABIBD7NBD6DBD5LBD4ZBDxFBDoRAAA0BDqTAAGkBDwfBDvJBDujAAFiAABEAAAOAABGBD3jBD0RAACgBD2TAAGkAADQAADMAABIAAJCAADgAAIABH0hBD_ZAACoBFhXBEyLBEDJAAB-BExBBEGDAACGBEcNBEJbAAFMBETFBEMjAAIeBEQRBEPTAAIgAAC-BESlAAB8AAESBEbRBEaTBEXjAABKBEZfAACYAADOAAC-AAAYBEefAACYBEojBEnTBEiFAAIeBEmRBElbAADaAAC6AAAYAAAiBEwRBEvbBEuFBEtTAADQAAAiAADOAAC6AADsAAAOBFgDBE1BAACGBFfJBFMNBE5fAACYBFDFBFARBE9TAACOBE_bAAAqAACKBFCjAAB4AACQBFLRBFKjBFHTAACiBFJbAAAqAACKAABCAAAYBFeTBFPfAACYBFXFBFURBFTbAADcAAAwBFWjAAB4AACQBFdRBFcjBFbbAADaAAAwAABCAAAYAAAiAAAOAAASBHHDBGoBBGHJBFmLAAAABF2NBFpfAABABFrbAAIaBFxRBFwTBFvlAACaAABGAACKBF1jBF0FAAB4AAAYAAD2BGGTBF5fAABABGBRBGAbBF9FAADcBF_jAADaAAB0AAAwBGFjBGEFAAB4AAAYAAD2AAAiBGJfAABABGhbBGWjBGNFAAB4BGRNBGQLAAFMAAAkBGVRBGUTAADaAAAiAAAYBGgRBGfFBGaTAADcBGeNBGdLAAFMAAAkAAAiAADOAADsBGnLBGmNBGllAAB8AABGAAAqAAAkBHGLBGzNBGyJBGtfAAB6BGvbAAFMBGxlAAB8AABGAAAOBHFJBG2fAAB6BHEbBG_RBG-TBG7FAADcBG9jAADaAABCAAAiBHDFBHCjAAB4AACQAAAYAAIAAAAOAACWBHzLBHyJBHdbBHMNAAFMBHOfAAB6BHcBBHXRBHWTBHTFAAJGBHVjAADaAABoAAAiBHbjBHaFAAFkAAAYAADwAABkBHxBBHgfAAB6BHqjBHpTBHoNBHlRAABKBHnFAAFkAAAYAAC6AAC-BHwRBHvNBHulAAB8AABGAAC6AADwAABkAAD0AAASBOEDBL3BBJiLBIbXBIENBH7JAAAABH9fAACYBH_ZAABkBIBbAAF0BIDlAAH0AABIBIGfAACYBIIJAAAABIaTBIRjBIMFAAIeBIQRBIPlAABEAACCAAAYBIZFBIUZAABkBIYbBIXRAADQAADsAADAAADOAAAiBIdJAAAABJHZBIybBIhfAAEABIjNAAAwBIrRBIqTBInjAADaBIpFAAEQAADOAAAiBIxjBIwFBIvlAABYAACCAAAYAADsBJGNBI1lAAHyBI_RBI-TBI5FAABOBI9fBI8jAAFsAAIuAABGAAF4BJFjBJEFBJDfAABCAABGAAAYAAIwAAAqBJhfBJcTBJTjBJQRBJNNAAFsBJPlAABEAAI6BJSFAABCAAAYBJbFBJaRBJXNAABOBJZlAAEaAAI6AAD-AAIGBJglBJfNAAIIAAAiAAIqAAAsBKMXBJlfAACYBKLJBJ4NBJpZAABkBJrbAAAqBJ3TBJyRBJvjAACiBJxFAABaAAB2BJ2FBJ1jAAIeAADuAAAYAACKBKKTBKBjBJ8FAAIeBKARBJ_lAABEAAB8AAAYBKJFBKEZAABkBKIbBKHRAADQAADuAAAwAAB2AAAiAAB6BK4bBKjZBKQfAAEABKiJBKTNAADCBKhTBKaRBKXjAADaBKZFAAEQAAB2BKgFBKfjBKelAABYAAB8AADuAAAYAAAiAAB6BK3JBK2fBKnNAAE4BK1TBKujBKrRAADaBKtFAABCAAAYBK0FBKzRBKylAAEaAAB8AADuAAB2AAAiAAAsAAAkBLkJBLdTBLWfBLJNBLERBK_lAACCBLBFAABaBLDjAADqAAB2BLIFBLHjAABCAADuAAAYBLVlBLQFBLNRAAEaBLPjAABCAADuBLURBLTjAABEAAB2AAAYAAB8BLcNBLbZBLalAAIUAABGAAAsAAEeBLjNBLilBLhZAAIUAACKAAI-AAAiBL2ZBL1fBL0TBLzlBLuFBLrRAAEaBLtjAABCAADuBLyRBLxjAABEAAB2AAAYAAC4AAF4AAB6AAAkBNlLBNkJBMhXBL8fAACYBMMNBL_ZAAAkBMFRBMCbAAAqBMElAACAAABIBMLFBMIbAAAqBMKlAACAAABIAAAYBMYRBMXTBMUbBMRFAADUBMTjAADaAABCBMWZAAAkAAIOAAAiBMgFBMfjBMcbAADiBMeZAAAkAAIOAACQAAAYBNLbBM4fBMlNAAE4BMnZAAEEBMvjBMuTBMrRAADaBMtFAAFiAAAYAAAiBM3RBM2FBM1TBM0lAAIMAAJKAAAiAADGAAECBNKZBM7NAAAwBNDRBNCTBM_jAADaBNBFAAEQAABCAAAiBNJFBNIjBNHlAABYAAJMAACQAAAYAAAsBNjNBNSlBNPfAACCBNRZAAHyAAAsBNcjBNbfBNWFAAFiBNaRBNZTAADqAAEIAAAYAABGBNiRBNhFBNgTAABOAAEIAADMAAEOAAIAAAAOBODfBNoXAACYBOCJBNvNBNsbAAE4BNulAACCAAJCBOBZBOAbBN_TBN4RBN1jAADaBN3FAAEQAAB2BN-FBN9jBN8lAABYAAB8AADuAAAYAAAiAAIAAACWAAAOAADSBQgLBQBJBOuNBOPXBOKbAAAqBOMlAACABOOZAAAkAABIBOnZBOSbAAAwBOUlAAHyBOmTBOlBBOeFBOZRAABaBOdfBOcjAABCAADoAABGBOkRBOjfBOijAADqAAB4AABGAAAYAADgAAEoBOtfBOqbAAE4BOslAACCAABIAAAsBPGXBPFTBOyfAACYBPEBBO7jBO2FAAIeBO6RBO5lAABEAAI8AAAYBO9ZAAAkBPDbBPCFBPBRAADQAADoAAB4AAC6AABAAAAiBPubBPtTBPaZBPLfAAEEBPZBBPSRBPPjAADaBPRFAAGiAAB4BPYFBPXjBPWlAAIKAAI8AADoAAAYAABABPsBBPjjBPeRAADaBPiFBPhfAABCAAAsAAAYBPrFBPqRBPpfBPolAAEaAAI8AAAsAADoAAB4AABkAAAiBQABBP_TBP-fBP9lBP4FBP1RAAEaBP3jAABCAADoBP8RBP7jAABEAAB4AAAYAAI8AAGeAAAiAAIABQffBQEXAACYBQeZBQLNBQIbAAAwBQKlAAHyAAImBQdBBQcTBQVjBQUlBQRRAABEBQTFAABCAAAYAAI8BQblBQaFBQZRAAEaAADoAAB4AAI8AAAiAAAOAAD0AAC8AAASBWHbBTchBSNlBQmZAABIBRYXBRVJBQqNAAAqBRCRBQ3VBQujAADKBQ2FBQxBAAA6BQzDAADYBQ1LAAC4AAASAAE0BRBTBQ6LAAC4BRADBQ9BAADgBQ_fAABGAAEYAAASAAAiBRELAAC4BROTBRHVAAAaBRNDBRKBAADgBRMfAABGAAEYAAASBRUDBRTjBRSFAAB4AABiAABsAAASBRXfAABGAAHoBSGDBR_BBR8JBRdNAACaBRrFBRkRBRhTAADWBRjVAADYAAAiBRmjAAB4BRqTBRpVAAAaAACgAABsBRzTBRuVAAAaBRyjBRxRAABEAAAYAAE0BR7RBR2LAAAABR6jBR5VAADKAAAiAAE0AABiBR-fAABAAAHoBSFJBSEfBSDLAAB6AACWAAEYAAAOBSMJBSLfBSKLAAB6AAASAAGqAAD0BTbNBTOJBShLBSSfAAB6BSgBBSVXAAAqBSbRBSYZAAAwBSaDAAAAAAGqBSdDAAAABSfZAAAwAAGqAAEYBS_RBS-DBSxBBSqjBSnTAABuBSpVAAHWAAAgBSwFBStTAABaBSvVAAHYAAAgAAE0BS9fBS4jBS1TAADqBS3VAAFEAAAgBS6XAAAqBS8ZAADAAACWAAEYAAASBTJFBTIDBTDjAAB4BTHVBTGTAAAaAABEAACgAAASBTNVBTMTAAAaAAAQAAAYBTafBTZBBTSDAABABTYLBTVXAAEeBTXZAAAwAAD0AAASAAAOAAHoAAAMBWGLBWFDBU2NBULJBTiBAAAABTkXAAAqBUKfBTnZAAAwBT5jBTwRBTrTAADqBTtVAAFEBTvlAACCAAAgBTyFAAFiBT4VBT1TAAAaBT3lAACCAAAQAAAYBUJFBUCRBT9TAABOBT_VAAHEBUBlAACCAAAgBUIVBUFTAAAaBUHlAACCAABEAACgAADGAAEYBU1BBUOXAAF0BUQZAAAwBU0fBUlFBUcVBUVRAAHEBUXTAAAaBUZjAABCBUblAAIIAABEBUejAABCBUkRBUhTAABOBUjlAAIIAAAgAACgBUzjBUolAAIIBUuTBUrRAAFsBUtVAAAaAAAYBUyRBUxVAAHGAAAgAAAQAAE0AAAsAAAOBWElBVjJBVWFBVLRBVCVBU9XAACkBU_ZAAA0BVBfAAH6AAAsBVKTBVFXAADUBVHfAAIMBVJZAAEQAAAsAAAiBVRjBVOfAAFiBVQBAAAAAAEYBVVTBVUVAAAaAACgAABsBVijBVdVBVaTAAAaBVcRAADKAABiBVhRBVgTAABEAAAiAAAYAAE0BWDfBWCBBVzjBVoFAABCBVuRBVrVAADKBVtTAABEAAAiBVyTBVxVAAAaAAAYAABiBV7VBV2TAAAaBV6FBV5RAAGWAABsAAE0BWBRBWAFBV_TAAEaAAAiAAE0AACgAAAOAAHoAAAMAACeAAIiBYLJBYKNBXdLBWUlBWNhAAB8BWTDBWQBAAAABWSXAACAAAEMAACeBWsTBWhDBWYBAAAABWgXBWffBWcZAAAkBWehAAB6AABIAAEYAAEMBWrZBWkXAAAkBWqBBWphBWofAAB6AABGAACeAAEMAAA4BXKRBXJVBW8ZBWxXAAAkBW7BBW0FAAIoBW2DAAAABW6hBW5fAAB6AABGAACeAAEMBXIDBW_BAAAABXHXBXCFAACkBXGjBXFfAAGwAAEYAAE0AAEMAAA4AAAcBXcFBXbjBXSDBXPBAAAABXRfAAFiAAEYBXahBXVBAAFkBXZZBXYXAAAkAAEMAAA4AACeAABEAAAQBYJDBYIhBXjlBXiZAADIAACIBXzTBXsBBXrZBXoXAABkBXqfAABAAABGAACIBXyXBXxfBXwZAAAsAACIAAEYAAEMBYHVBYCRBYBZBX8BBX5jAACqBX7FAAA0AAE0BX-jAACqBYAFAAA0AAE0AACIBYGFBYFjAAB4AABEAAAQAAAcAAIiAAASAAAIBZVBBY2DBY1NBYuLBYTlBYSfAAIIAAHoBYtXBYcTBYbfBYYZAABkBYahAABAAABIAAHoBYmRBYlVBYgFAAA8BYkjBYjfAAGwAAHoAAE0AAAcBYsjBYrFBYqfAABCAAHoAAAQAABEAAIkBY0ZBYzhBYyXAABkAAIkAAIiAACIAAAIBZULBZTNBZShBZRZBY8lAAB8BZCTBZBXBZAfAAAsAAHoAAIkBZQVBZJRBZIXBZHfAAAsAAHoAAIkBZPFBZOjBZNXAADGAAIkAABEAAAQAAAcAAA4AACeAAAIAAASAAAOCZ-PB8bHBiOnBcpbBamJBZdBAAAOBZ9DBZgLAAASBZiNAAAIBZkhAACeBZmZAAA4BZ8lBZ3TBZqVAAAcBZyRBZtFAAAQBZvjAABEBZxXAAIkAADGBZ0XAAIkBZ2fAAHoAAAsBZ5XAAIkBZ7fAAHoAAAsAAB8BZ_NAAAIBaHLBaCZAACIBaEhAAIiBaGXAAIkAABkBajlBaKXAAIkBacTBaTRBaOjAABEBaQFAAAQBaSfAAHoAABCBaVVAAAcBabFBaYjAAE0BaafAAHoAAGwAAA8BaefAAHoBaiZBahhAABIAABAAABkBalfAAHoAAIIBaoNAAAIBbWLBarDAAASBathAAIiBbTlBbETBaxVAAAcBa3RBa0FAAAQBa2jAABEAAB4Ba5ZAACIBa_BBa-jBa9FAAE0AAA0AACqBbDjBbCFAAE0AAA0AACqBbMBBbHXAAEMBbJfAAEYBbLZAACIAAAsBbOZAACIBbSXBbRfAABGAABAAABkBbVZAACIAADIBcglBcJTBbsRBbbFAAAQBbdjAABEBbnDBbghAACeBbmBBbjZAAA4BblXAAEMAAAkAAFkBbrBBbqfAAEYAAFiAAAABbuVAAAcBb8ZBbxDAAA4Bb7BBb0XAAEMBb6FBb3jAAE0Bb5fAAEYAAGwAACkAAAABcIXBb_BAAEMBcHFBcGDBcDhAACeBcFfAABGAAB6AAAAAAIoAAAkBcVDBcMZAAA4BcUXBcPBAAEMBcRhAACeBcTfAABGAAB6AAAkBcfBBcYXAAEMBcafAAEYBceZBcdhAABIAAB6AAAkAAAABcohBcjDAACeBcnBBcmXAAEMAACAAAAAAAB8BfVhBcsLAAIiBcuDAACeBd-NBcxlAAAMBdTJBc0fAAHoBc2BAAAOBdGjBc_VBc6RAACgBc8FAAE0Bc-TAAAiAAEaBdFTBdCFAAE0BdERAABsAAGWAAAaBdSFBdNRBdKTAABiBdMVAAAYAAAaBdRVBdQTAAAiAABEAADKAABCBdhFBdWjAAE0BdcVBdZRAAAYBdbTAAAiAABEBdgTBdfRAABiAADKAAAaBdtRBdojBdlTAABsBdnVAACgAAAaBdsfBdrBAAEYAAAAAAFiBd3VBdwTAAAiBd2XBd1fBd0ZAAAsAAEQAAIMAADUBd9XBd8ZBd7fAAAsAAH6AAA0AACkBeqJBeBBAAAOBepXBeoZBeFfAAAsBeVFBeIjAAE0BeUlBePTBeMRAAAQBeOVAAAgAAHGBeTRBeSVAAAYAAAaAAFsAAIIBefVBeejBeZRAACgBedTBeclAAAgAAIIAABOAABCBenRBemTBeljBeklAABEAAIIAABCAAAaAAHEAAAwAAF0BfUBBfTXBeufAAEYBfSZBfBjBeyFAADGBe6RBe1VAACgBe5TBe4lAABEAACCAAAaBfATBe_VBe-lAAAgAACCAAHEAABOBfLRBfKFBfFVAAAYBfJTBfIlAAAQAACCAAAaAAFiBfRTBfQVBfPlAAAgAACCAAFEAADqAAAwAAAqAAAABgllBfYNAAAMBfmJBfbfAAHoBfdBAAAOBflDBfgLAAASBfkXBfjZAAD0AAAwAAEeAABABgULBf3RBfuFBfrVAAAYBftTAAAQAAAaBfwDAAASBf2jBfzVAACgBf1TAABEAAAaAAB4Bf5DAAASBgHBBf8fAAEYBgCjBgBXBgAZAACWAADAAAAqBgGTBgFVAAAgAAFEAADqBgPjBgKFAAE0BgOTBgNVAAAgAAHYAABaBgTTBgSVAAAgAAHWAABuBgkfBgXBAAEYBgjXBgeRBgdDBgcZAAGqAAAwAAAABgiZBghDAAGqAAAAAAAwAAAqAAB6BiNZBhcXBgvDBgqJAAD0BgsfAAGqBguLAAASAAB6Bg3BBgyJAAAOBg0fAAEYBg2LAACWAAB6Bg7JBg6fAAHoAABABhbNBhOFBhHTBhARAABiBhGLBhDjAAE0BhFVAAAiAADKAAAABhNVBhKjAAE0BhMRAAAYAABEAAAaBhWRBhVjBhSTAABsBhUVAACgAAAaAAB4BhaTBhZVAAAiAADYAADWAACaBhgJBhffAAHoAABGBiMNBh1RBh0LBhrTBhmDAAASBhojAABsBhqFAABiAAB4BhzVBhuDAAASBhyBBhxfAAEYAABGAADgAAAaAAC4BiBVBh4TAAAiBiALBh7DAAASBh_BBh-fAAEYAABGAADgAAC4BiLjBiEFAAE0BiKBBiJDBiILAAASAAC4AADYAAA6AADKAAAqAABIBu0VBq9hBkuDBiTLAAASBizJBiWfAAC8BiyXBiZZAAD0BitNBicBAAAOBieTAAAiBimjBihlAAI8BijFAAB4BilRAADoAAEaBiolAAI8BisRBirFAAAYAABCAABEBixbBiwlAAImAAHyAAAwAACYBkHNBjwXBjJbBi4BAAIABi6TAAAiBi8fAAGeBi-lAAI8BjEFBjBRAAAYBjDjAAB4AABEBjIRBjHjAADoAABCAAEaBjLTAAAiBjfZBjOBAABkBjYjBjRFAAB4BjTRAADoBjVfAAAsBjXlAAI8AAEaBjeRBjbFAAAYBjdfAAAsAABCAADaBjvfBjiBAABABjqRBjlFAAAYBjnjAADoBjplAAI8AAIKBjujBjtFAAB4AAGiAADaAAEEBjyTAAAiBkGfBj1BAABABj_jBj-ZBj5bAAC6Bj7FAAB4Bj9RAADoAADQAAAkBkFFBkCRAAAYBkElAAI8AABEAAIeAACYBknXBkQZBkLfAAAsBkPbBkOlAABIAACCAAE4BkmbBkllBkUTAAEoBkWBAADgBkeFBkZRAAAYBkbfAABGBkdjAAB4AADqBkkRBkhfAABGBkjjAADoAABCAABaAAHyAAAwBktbBkslBkrZAABIAAAkAACAAAAqBm8BBlPLBkyfAADSBlOXBk1JAAAOBlJNBk4ZAACWBk6bAAIABk8TAAAiBlERBk_FAAAYBlBjAADuBlDlAAB8AABYBlIjBlHFAAB2AAEQAADaBlNbBlMlAAJCAACCAAE4AACYBlRJAAAOBmVXBlsbBlVNAAIABlnlBlejBlZRAAEOBlbFAADMBldTAAEIAABOBlgfAABGBlmFBljRAAAYBllTAAEIAADqAAFiBlrfBlqZAAAsAAHyAACCBmAfBlvZAAAsBl_NBl4RBlzFAAAYBl1jAACQBl3lAAJMAABYBl6TAAAiBl-jBl9FAABCAAEQAADaAAAwBmUNBmTZBmMjBmFRAAECBmHFAADGBmJTAAAiBmLlAAJKAAIMBmOTAAAiBmSRBmRFAAAYAAFiAADaAAEEAAE4Bm7fBmsNBmhRBmaFAAAYBmcjAACQBmgbBmfZAAIOAAAkAADiBmjTAAAiBmnbBmmZAAIOAAAkBmrFBmqjAABCAADaAADUBm6ZBm1RBmwFAAAYBm0bBmzlAABIAACAAAAqBm5bBm4lAABIAACAAAAqAAAkAACYBpSLBopXBn-bBnTJBnCZAAAkBnEfAAB6BnGTAAF4BnIlAAC4BnOFBnLRAAAYBnNjAAB2AABEBnSRBnRjAADuAABCAAEaBnbTBnWNAAAiBnYlAAI-BnaZAACKAAIUBnjfBneNAAEeBngZAAAsBnilAABGAAIUBnxNBnmlAAB8BnsFBnpRAAAYBnrjAAB2AABEBnwRBnvjAADuAABCAAEaBn3RBn0FAAAYBn2jAADuAABCBn9lBn8FBn7jAAB2AADqAABaAACCBoUZBoBJAAAkBoDfAAAsBoTNBoGTAAAiBoOjBoJFAAB2BoLRAADuBoNlAAB8AAEaBoSRBoRFAAAYAABCAADaAAE4BoofBoXJAAB6BonNBoaTAAAiBoiRBodFAAAYBofjAADuBohlAAB8AABYBomjBolFAAB2AAEQAADaAADCAAEABpRfBosJAAB6BpANBovTAAAiBo5jBoyFAAB2Bo4ZBo1bAAAwBo3RAADuAADQAABkBo_FBo8RAAAYBo-lAAB8AABEAAIeBpQZBpPbBpETAACKBpKRBpHFAAAYBpJjAADuAAIeBpOjBpNFAAB2AABaAACiAAAqAABkAACYBqaXBqZJBpwZBpXfAAAsBpdTBpalAAIqBpcNAAAiAAIIBpnjBpgFAAIGBpiRAAD-BpmNBpllAAI6AAEaAABOBprRBpqFAAAYAABCBpvNBpulAAI6AABEAAFsBqGbBpzNAAAqBqFlBp8RBp3jAAIwBp5FAAAYBp7fAABGAABCBp-TAAF4BqEFBqBfAABGBqDjAAIuAAFsAABOAAHyBqYfBqXNBqQRBqLjAADsBqNFAAAYBqPlAACCAABYBqSTAAAiBqWjBqVFAADOAAEQAADaAAAwAAEAAAAABqyNBqxfBqwJBqfTAAAiBqpjBqiFAADOBqoZBqlbAADABqnRAADsAADQAABkBqvFBqsRAAAYBqulAACCAABEAAIeAAAAAACYBq8JBq7fBq6ZBq5bBq4lAABIAAH0AAF0AABkAACYAAAABuzZBtSXBrtDBrCLAAASBrEJAAD0BrabBrHBAABkBrZfBrQjBrLRAADwBrNNAAC6BrPlAABGAAB8BrSTAAC-BrUNAAC6BrYRBrXFAAAYAAFkAABKAAB6BrsNBrrfBreBAABkBrkRBrhjAADwBrjFAAAYAAFkBrmTAAAiBrqFBrpjAABoAADaAAJGAAB6AAFMBsNBBrwLAACWBsENBrzJAAAOBsDfBr2bAAIABr8RBr5FAAAYBr7jAACQAAB4Br-TAAAiBsCFBsBjAABCAADaAADcAAB6BsGJAAAOBsMfBsLbBsKlAABGAAB8AAFMAAB6BsvJBsufBsXbBsSLAAAkBsUNAAAqBsWlAABGAAB8BsjjBsaRAADsBscFAADOBsiTBsfNAAAiBshLAAAkAAFMAADcBstFBsqNBsnRAAAYBspTAAAiAADaBssLAAAkAAFMAAB4AABABtRLBtCNBszTAAAiBtBfBs6RBs3jAAD2Bs5FAAAYAAB4Bs8bAAAwBtAFBs_jAAB0AADaAADcAABABtQfBtPbBtKRBtHjAAD2BtJFAAAYAAB4BtMTAACKBtOlAABGAACaAAIaAABAAAAABuCLBtVDAAASBuBBBtYJAAAOBtsNBtbTAAAiBtrfBtkFBtfRAAAYBthjAABCBtjbAAAwAADaBtoRBtnjAACQAAB4BtqbAAAwAADcAACYBuAfBt3FBtwRAAAYBtyjAABCBt2TBt1bAACKAAAqAACiBt7RBt6jAACQAAB4Bt_TBt-bAACKAAAqAACOAACYAACGBuyJBuFBAAAOBuxDBucNBubfBuSjBuLRAADsBuNbAAC6BuPFAADOBuRTAAAiAADQBuUTAAAiBuaFBuXRAAAYBuZbAAC6AADaAAIeAACYBuwbBunFBugRAAAYBuiTAAC-BumjBulfAADOAACYAABKBuvjBusRBurlAAESAAB8BuuTAAC-AAIgAAIeAAFMAACGAAB-AACoB4AhBzNlBxObBwdXBvUBBu7NAAIABu9DAADgBu_LAAJCBvBZAABIBvJFBvEjAADMBvIRBvHTAADQAAGkAACgBvTRBvSTBvNfAABGBvPJAAAOBvRjAABEAAFiAAGkAAA0BvyJBvXZAABIBvZfAABGBvbDAAImBvnjBveLAAC4BvgFAAIuBviNAAAqBvmRBvlTAABEAAGkAAA0BvxRBvwFBvrLAAC4BvtNAAAqBvvTAAISAAGkAABCAACgBwIDBv1NAAI8Bv3ZAABIBv5LAAASBwDRBwCTBv9FAADWBv_fAABGBwBjAABEAABCAAGkBwHFBwGjAAB4AACgAAIoBwcLBwLZAABIBwNNAAB8BwXRBwWTBwRjAABEBwTFAAJABwVfAABGAABCAAG8BwbjBwaFAAB2AAA0AACgAAAABxNfBw0BBwhNAAJMBwjJAAAOBwlDAABABwzTBwuRBwpFAAEaBwrZAABIBwtLAADSAAAkBwwLAADSBwyZAABIAAAkAACSBxKDBw3NAAI8BxBFBw6jAAB4Bw8JAAC8BxATBw_RAADWAACgAACSBxDJAAC8BxJRBxITBxHjAABEAAIeAACSAAA8BxMZAABIAABkAACYBzMTByFNBxoRBxTDAAI8BxVLAAB8BxfBBxYfAAJMBxaJAAAOBxeXBxdZAAJKAAEEAACYBxnJBxifAACCBxmXBxlZAAI6AAEAAACYAAAABxyfBxrBAAJMBxtJAACCBxvLAAB8BxxDAAI8AAAAByEXBx1DAAI8Bx9ZBx4BAAJKBx6JAAI6Bx8LAAB8AAAAByDBByALAAB8ByCJAAAOAAEEAAEAAACYByxJBySLByJfAAB6ByRXByMBAAAOByODAAASByQZAAAkAAEAAACYByUBAAAOBymXBylZByYDAAD0BygRBybFAAIsBydfAAAsByfjAABEAABCBykjByjFAAIGAAHEAACgAAAwBywDByrFByqfAAC8AACYByvRByufAAC8AACYAAA6AAF0BzLfBzGLBy1BAADSBy9FBy4DAAASBy8XBy7ZAAAsAADCAAAqBzFRBzEXBzBDAAASBzDZAAAsAADCAAAqAAHYBzKXBzJZAAAsAAAwAAAqAAE4AAAaB3_TB14fBz9BBzSLAADSBzUDAABABzwRBzpNBzYjAADkBzaFAABiBzibBzdJAAAOBzfXAAIABzhZAAIOAAAkBzkJAAAOBzoXBznZAAAsAABYAADiBzvZBzsXAAAsBzuJAAAOAACAAAHyBz8jBzzFAABCBz7NBz2JAAAOBz6XBz5ZAAAsAAA0AACkAAFcAACgB0rDB0WjB0BFAAB4B0DJAAC8B0NNB0GRAABqB0MXB0JLAAASB0LZAAAsAAIoAAA8B0VXB0URB0RZAAAsB0TLAAASAAHyAAGaAACAB0qRB0ZJAAC8B0lXB0cLAAASB0eZAAAsB0kNB0hFAABiB0jbAAGeAAIKAAHyB0pNB0oFAABiAAIeAACAAACgB1TXB0uZAAAsB1AJB07RB0yLAAB6B06NB01FAABiB03bAAAqB05jAADqAABYAAHyB0_jB0-FAADOAAA0AACgB1SNB1LRB1KLB1FjAABKB1HFAABiB1JbAAEeAABYAAAAB1RLB1QjB1PFAAB2AAA0AACgAAAAAAIUB1nFB1eJB1XjAADOB1dRB1aLAAB6B1cNAABiAAH0AACgB1mNB1lLB1iRAABiB1kjAAB2AACgAAAAAACAB13RB1wJB1vjB1sNAADqB1uLAAB6AAH0AAIeB12NB11jB10LAABKAAAAAAIeAACAAAA8B3-XB2zJB18BAAAOB2kRB2PZB2GFB2BDAAD0B2DLAAAkB2FNAABiAAIIB2OjB2JNAACsB2LLAAAkB2NDAAD0AAIIAABCB2ZbB2SFAAISB2UNAAAqB2YLB2XjAAIQAABCAAHyB2jDB2cLAAASB2iNB2fFAABiB2hjAABqAABCAAAwAABWB2yjB2xFB2oZAAIGB2qDAAB4B2wbB2tLAAB2B2vNAAAqAAHyAABWAAGWAACgB39NB3gRB3FLB24FAABiB26DAAASB3CBB29ZAACWB2_bAAIAB3BjAABKAABYB3EjAABKAABCB3PbB3IBAAIAB3ODB3LFAABiB3NjAABqAABCAAAAB3fZB3YBB3TjAAD6B3VDAABkB3XFAABiAAFiB3eDB3bFAABiB3djAABqAABCAAAAAAD8B38jB3tLB3qBB3lDAAASB3nFAAB2B3pZAACWAAA0B3sFAAB2AAGWB33BB30ZB3xDAABkB3zFAADGAAH6B32bAAIAAAD8B37DB36FAAB4AAGWAAAAAACgAACCAACYAAAeB8aZB6tXB5UbB4dDB4GLAAASB4INAAC6B4clB4LBAABkB4VjB4OFAABYB4QJAAD0B4URB4TTAABEAAIcAAJIB4XJAAD0B4bRB4afAABGAAB6AACgAAB8B4plB4mBB4hJAAAOB4jfAABGB4lLAACWAAB6B4ofAABGAABAB5BRB5ATB4zBB4uFAADQB4wNAAIAB4yLAACWAAB8B47JB42FAAISB44NAAAqB46LAAAkAAB8B4_LB4-NAAAwAACaAAAAAAAeB5TFB5SjB5LLB5GBAACWB5IJAAAkB5KNAAAwAACaB5RNB5OBAAIAB5QJAAAqAAAAAAB8AACgAACMB6sTB5tLB5YDAAASB5aBAACWB5cJAAAkB5sNB5lRB5gFAABiB5kjB5jfAAD4AABAAAB4B5rFB5qjB5pfAAB0AABAAACgAACMAAIaB6rNB6GJB57RB5yBAAAOB50DAAD0B56fB53jAADqB55FAABiAAB4AABAB59DAAD0B6FFB6EjB6BfAADOB6DBAAAOAABAAACgAACMB6YRB6XfB6QBB6LjAADkB6NFAABiB6PDAABkAAB4B6WDB6TjAADyB6VFAABiAAFkAAAAAAB6B6iBB6bDAABkB6hFB6gfB6fjAABCAACgAAB6AACMB6qFB6pDB6ojB6nfAABoAAB6AACgAAAAAAJIAAFMAAAaB7jbB7KDB6xLAAASB6zNAAC6B7JJB7ITB6_RB6-lB65BAAAOB67FAAEQB69jAABEAAIeAAB8B7HjB7CBAAAOB7GFB7FfAADOAACYAAA8AACgAAIcAAB-B7iBB7NJAAAOB7hLB7QNAAAwB7gTB7ZRB7YlB7VFAACUB7XjAABEAAB4AACAB7fjB7eFB7dfAABCAACYAACMAACgAACSAAB-AACGB8ZTB7-JB7nBAAAOB79DB78fB7zFB7sLAAASB7yNB7vRAABiB7xjAADOAACgAAFMB77RB76jB73NAADqB75LAAASAAFMAAIeAAA6AACYAACGB8YLB8XNB8MRB8DDAAASB8LBB8KfB8HFAABiB8JjAADkAAB4AACYAACGB8WjB8PDAAASB8VBB8UfB8TFAABCAACMAACYAACGAACgAAAqAAB-AAAaAACoCLtnCC4bB8fNAAAICBdlB_gTB8jVAAAcB-DRB9UFB8_DB8yBB8pJAAFAB8rhAADWB8tZAAEQB8vLAACwB8xXAADQAAAkB80LAACwB82hAADWB8-XB85jAABEB87JAAIkB89fAABGAAB6AAAuB9LBB9CJAAFAB9EXAADQB9KZB9HhAABIB9JfAAEaAAG4AABwB9TXB9OfAABGB9ShB9RZAABIAABwAABAAAAuB9WjAABEB9uXB9jZB9afAABGB9cLAACIB9iBB9fDAABkB9hJAAIkAAFiAABCB9thB9mJAAIkB9sDB9pBAADgB9rfAABGAABCAABwAACyB96ZB95fB9yLAACIB94BB91DAABWB93JAAHoAAAyAAAuAAGuB-ChB-BfB-ADB9_BAABAAAAuAABwAAGuAACyB-1XB-aZB-HJAAIkB-JhAABIB-TDB-MBAABkB-SFB-PjAABYB-RLAACIAAHmAAAYB-ZjB-WfAABGB-YLAACIAAB6AADoB-0DB-nhB-eBAADgB-gJAAIkB-mFB-jjAAB4B-lfAABGAACQAAAYB-zFB-yjB-rJAAIkB-tBAADMB-vLAAI0B-xfAABGAAB6AACqAAAYAABwB_LZB_KBB-_DB-6fAABWB--jB-9FAABYAAAYAAGwB_BLAACIB_JJB_IFB_FjAAIWB_HfAAHoAAGwAAAYAAAyAAAuB_fDB_eBB_VhB_QJAAIYB_UFB_TLAAIiAAAkAAAYB_djB_cFB_ZJAAIWB_bLAAI0AAAkAAAYAACqAAAuAABwCAAJB_tLB_kZAACIB_mXAAIkB_ohAAIiB_sDB_rBAAAAAAAuAABwB_vXAAIkB__BB_4DB_zZAAIyB_1hAAIYB_3fAAHoAAAsB_-ZB_7hAABIB_9fAAHoAAG4AABwAAAuCAsLCADZAACICAbXCAaDCAHBAAI2CARFCAQVCALRAAC0CANjAAI0CAPfAABGAADqAAHuCAZRCAYVCAVjAACgCAXfAABGAABCAAHuAABaAABwCArDCAqVCAfhAAIiCAljCAiFAAI0CAkRAACgAAC2CApFCAoRAAC0AACsAACyAACSAABwCBSXCBJDCA2BCAxZAABkCAzhAADgCA1fAABGAAB6CA4fAABGCBIhCBBFCBAVCA9jAAB4CA_RAACMAADqAAHuCBHRCBGVCBFjAACgAABCAAHuAABaAAB6CBRVCBMfAABGCBQhCBPZAABIAABwAAB6AAFyCBcDCBbZCBaBCBXfAABWCBZhAABIAAB6AAAuAAAkAAAyCCVJCBkLCBhhAAIiCBjZAACIAADICB-TCB9hCB6BCBpDAAIYCB5ZCByjCBtRAADaCBvFAAF6CBxVAAAcAAAYCB0VAAAcCB4FCB3RAAH4AADKAABeAABwCB8XAAIkAAAuAAB8CCUVCCThCCQBCCDDAAIYCCLFCCGjAAIWCCKZCCJRAAAmAABEAABwCCPRCCOjAACgAABeAAAWCCSfAAHoAABgAAB8AAAeCCdLCCcBCCZhAAIiCCbZAACIAADIAAF2CClDCCkBCCjZCCifAAEAAACCAAHyAAF2CC3BCC2hCCvTCCuXCCtfCCsZAAAsAABwAACCAAAyCC1XCC0fCCzZAAAsAABwAACCAAAyAAB8AAAACHylCC7NAAAMCFjVCESLCC_hAAIiCDbJCDCfAAHoCDWDCDNFCDGRAAC0CDIBAAAACDMXCDLZAAAkAAFSAAAuCDPBAAAACDVjCDSRAACgCDUTAAAgAAAUAABCCDaXCDZZAAAkAABwAAFUCD9DCDqFCDfRAAC0CDpBCDijAAI0CDkTAAAgCDoXCDnZAABkAAFeAAAqAAByCDwjCDtRAACgCDvTAAAgAAAUCD8fCDzTAAAgCD7RCD6BCD5XCD4ZAABkAACyAAAqAAByAAAUAAE8CERfCEQBCEBTAAAgCELRCEEjAACgCEKFCEJXCEIZAAE-AABwAAAqAAB4CEPFCEOjAABCAAFYAAAUAAByAAFWCFAJCE_DCEshCEhRCEYFAACMCEajAACgCEcfAAHoCEgXCEfBAAIYAABCAAFCCEjBAAIYCElTAAAgCErFCEofAAHoCEqjAAB4AAFGAAAUCEufAAHoCE-BCE3FCEyRAAAmCE2XCE1ZAABkAAAwAAEeCE9jCE6RAACgCE8TAAAgAAAUAAFKAAFQAAACCFiDCFhXCFQhCFLFCFGRAACMCFKBCFJZAABkAAAwAAByCFPBCFOZAABkAAAwAAByCFgfCFZjCFURAACgCFYBCFXZAABkAAAwAAByCFfFCFeZCFdBAABkAAByAAAwAAFKAAB6AAAqAAACCHxTCG4JCGXLCGCFCFxDCFqBAAAACFsfAAHoCFuRAAFgCFwjAAI0AACQCF9BCF0hAAIiCF2fAAHoCF8XCF5RAAFACF7ZAAAkAABwAAFUCF_fAAHoCGBhAAIiAABACGEfAAHoCGOXCGHZAAAkCGJhAAIiCGNRCGMjAABEAACyAAAYCGWjCGVBCGSDAAAACGUhAAIiAAFUAAAuAAFCCG3DCGoBCGhFCGcRAAFACGejAAIWCGghAAIYAAFOCGjhAAIYCGnjCGmRAABEAAAYAAFKCGqfAAHoCG2hCGxFCGuRAADWCGwjAAB4AACQCG1RCG0jAABEAABCAAAYAAFQAAACCHiLCHhBCG8hAAIiCHUfCHJFCHARAAEaCHCjAABCCHIDCHHXCHGZAABkAACqAAAqAADoCHTRCHMjAABECHSDCHRXCHQZAABkAACyAAAqAAB4AAAYCHgDCHbjCHYFAAI0CHaRAABEAAAYCHfXCHeZAABkAADAAAAqAAFWAAByCHwDCHvBCHqfCHpZCHoXAABkAAAqAAAwCHuXCHtZAABkAAAwAAAqAAByAAACAAAaCKahCJnBCImJCH3DAAIYCIRFCH6LAAIiCIEVCH9jAAIWCIDNCIARAAAmCICTAAAiAABEAAACCIQTCIHjAAIWCIPZCIKfAAHoCIORCINNAABaAAACAADKAABwAAAaCIdRCIcjCIVVAACgCIbTCIYLAAIiCIaNAABsAAACAAAaAABeCIlTCIkVCIhLAAIiCIjNAAAiAAACAAAYAAAUCIoLAAIiCJIDCIrfAABACJHNCJGXCI7TCI0FCIxRAAGCCIzZAABkAAD8CI2VAAAiCI6RCI5ZAABkAAD8AAAYCJFVCJAFCI_ZAABkAAD8CJERCJDZAABkAAD8AAAUAAAaAABGAACCCJmNCJlfCJWTCJRjCJQXCJPZAAAsAABwAAAyCJVZCJUXAAAsAAAyAABwCJeFCJdVCJcXCJbZAAAsAABwAAAyAAAaCJkRCJjVCJijAACgAABeAAAaAAAUAAFwAAACCKZfCJqJAAHoCKYNCKBVCJuLAAIiCKAXCJ_DCJ4FCJzRAACMCJ1jAAB4CJ3TAAAiAABECJ6TAAAiCJ-RCJ9jAACgAABeAAAUAAAAAAAuCKXTCKMRCKFLAAIiCKLDCKIFAAGCCKKjAABsAABeAAAACKWFCKVXCKSDCKRjAAB4AADKCKUZAAAsAABwAAAuAAAYAAAaAAByAABgCLsDCLrZCLCXCKfBAABkCLBfCKiJAAHoCLANCKxRCKqTCKnFAAF8CKpjAABsAABeCKwVCKtFAAF-CKvjAACgAABeAAAaCK7FCK4VCK1TAAAiCK3jAABoAABECK6jAABoAADKCK_TCK-VAAAiAAAYAAAUAAByAABgCLqfCLFJAAHoCLpNCLYVCLJTAAAiCLRRCLMjAACgCLQFCLPLAAC0AAC4AABeCLXFCLWjCLVBAABCAAAuAABEAAAUCLoTCLhRCLcjAABsCLgFCLfLAABOAAC4AABeCLnBCLmjCLlFAABCAAAYAADKAAAuAAAaAAAqAABGAABIAACcCVjhCRefCOhbCL6lCLzXAABGCL1ZAABICL5BCL4DAABAAABwAAAuCNYTCMnXCL-ZAAAsCMQNCMHRCMCjAAFmCMGFCMFDAAGEAABwAABeCMJVAAAiCMPjCMOFCMNDAAB4AABwAAAYAACgCMajCMZDCMUBAABACMYJCMXLAAB6AAHyAAF2AABwCMmFCMlDCMeRAAGECMkVCMhJAAF4CMjBAABAAAF2AACgAABwAABeCNXBCM8jCMrDAABACM7ZCM2JCMvRAAFeCMxLAAB6CMzVAAH2CM1FAABCAAAYCM6LCM5NAAAwAACAAAAyAABwCNWFCNLRCNEJCNBZAAHaCNDDAABAAABwCNILCNHNAAEsAACACNKZAAHaAAAkCNVVCNSJCNPZAAH2CNRDAABAAABwCNUNAAAiAACAAACgAABeAAAuCOgVCOJFCNuBCNdDAABACNjLCNgRAAEuCNijAABCAABECNtZCNmXAAAsCNsJCNpRAAAmCNrjAABCAABEAAAyAABwCN8JCN7XCNyZAAAsCN6DCN1RAAGICN3LAAB6CN5NAAAqAAHyAABwAAAuCOINCOHXCOALAAEeCOGDCODjAAB4COFRAAGGAABEAAAAAAAuAAF2COfRCOejCONJAADsCOXXCOQNAAGACOWBCOTZAAAsCOVDAABAAABwAAF2COdBCOaLAADuCOcDAABAAAAyAAAuAABeAAAQAAAeCQDBCOkDAABACPiTCPhZCPOLCO7jCOwRCOrJAAB6COtNAABKCOvXAAAsAAAqCOyJAAB6CO0XAAAsCO6NCO3VAAAiCO5FAABCAAAYAAAqCPNFCPERCO_JAAB6CPBNAAEsCPDXAAAsAAAqCPMVCPHJAAB6CPJNAAAiCPLXAAAsAAAqAACgAAE0CPQXAAAsCPgJCPfNCPYRCPVFAABaCPXjAADqAAE0CPaVAAAiCPejCPdFAABCAAAYAACgAAACAAAyAAA4CQCVCP1FCP0ZCPrLCPoRAAEuCPqjAABCAADaCPtXAAAsCPzJCPwRAAAmCPyjAABCAADaAAAyAAA4CQBRCQAZCP_jCP6JAADsCP8LAADuCP-XAAAsAAAyAAE0AAA4AAAUAAAaCRdXCQuJCQHZAAAsCQbTCQaDCQLLAAB6CQZNCQSRCQPFAAEKCQRjAADqAAE0CQUVAAAiCQYjCQXFAAB4AAAYAACgAAAwAAA4CQtVCQmRCQlDCQgLAAB6CQiFAAGICQkjAADsAAE0AAA4CQsFCQrDCQqjAAB4AADaAAA4AAAUAAAaCRcNCRDTCQyZAAAsCRCDCRBLCQ6RCQ3FAABOCQ5jAABKAAE0CQ8VAAAiCRAjCQ_FAAB4AAAYAACgAAEGAAA4CRbVCRQFCRHZAAAsCRPDCROLCRLRAAC0CRNjAAB4AADaAAEGAAA4CRaRCRTZAAAsCRZDCRYLCRXjAADuAAE0AAEGAAA4AAAUAAAaAAAGAAAuCViBCVhXCTAbCRnlCRkDAADgCRmZAABIAABwCSTFCR8JCRvRCRsTAADQCRuVAAAmAAAeCR3jCRyLAAFkCR0ZAADGCR2NAAAqAAHyCR7VCR6TAAF4AABEAACgCSMDCSLNCSERCSBTAADQCSDVAAGMAAAeCSGjAAB4CSKVCSJTAAAiAABEAACgAACCCSSLCSRNCSQZAAAwAABwAACCAAEwCS_jCSuTCSfJCScRCSZZAAFeCSbDAAGKAABwCSeVAAF4AAAYCSnDCSmNCSjRAAGKCSlVAAAiAAAYAACCCStLCSsZCSrNAAAwAACCAABwAAEwCS-RCS9VCS2DCSzJAAGQCS1NAAGOAACCCS6JCS5ZAAD-AABwCS8LAADuAAEwAAAeAAAQAABeCUoTCUDDCTqJCTXFCTMRCTHLAAAACTJNAABaCTLZAABkAAAwCTOLAAAACTQZAABkCTWNCTTVAAAiCTVjAAB4AACgAAAwCTpjCTgRCTbNAABuCTdLAAAACTfZAABkAAAwCTiLAAAACTkZAABkCToNCTnVAAAiAAAYAAAwAAE0CUCNCT3FCT0LCTvRAABOCTxVAAAiCTzjAAB4AACgCT2ZAABkAAEECUBjCT-LCT7RAABKCT9VAAAiAAAYCUAZAABkAAEEAAE0AAE4CUnZCUWJCUHLAAAkCUVNCUKVAAAiCUQjCUNRAACsCUPFAADGAAAYCUUFCUTRAABaAACgAAE0AAACCUmLCUlNCUaVAAAiCUgjCUdRAABKCUfFAADGAAAYCUkFCUjRAAFqAACgAAE0AAE4AAE2AAA4CVgVCVLFCU6DCUxJCUuRAAAmCUwjAAB4AADaCUzZAABkCU5LCU2RAAC0CU4jAAB4AADaAAEECVKZCVDJCU-LAAAkCVARAAAmCVCjAADGAADaCVJLCVGRAAE-CVIjAADGAADaAAE2AAA4CVfRCVWJCVRZCVQjAAD-AAE0CVVDCVUjAAGQAAE0AAA4CVaLCVZjAADuAAE0CVeDCVdZAABkAAEEAAE2AAAUAAAaAACYAAEYCZ9DCXqBCXpZCVoXAABkCWibCWhfCVslAABWCWKTCV9LCV2FCVxRAAEQCVzJAAAACV1NAAAwAACACV8jCV5NAAAwCV7JAAAAAACAAABeCWDjCWCNCWBJAADCAAB-AAB8CWJFCWIJCWHNAADCAAB8AAB-AABeCWgVCWXFCWSJCWPLAAAACWRNAADCAAB8CWWLCWVNAAAwAACAAAB-CWfRCWejCWbJAADsCWdLAAFuAAB-AABeAAAQAAAeAACYCXofCXRTCXALCW1FCWsRCWpJAAAACWrNAABOAAAqCWuJAAAACW0NCWxVAAAiCWzjAABCAACgAAAqCW_jCW8NCW5RAAFsCW7VAAAiAAAYCW-JAAAAAAAqAAE0CXQNCXPJCXIRCXFFAABaCXHjAADqAAE0CXKVAAAiCXOjCXNFAABCAAAYAACgAAB-AAFMCXnVCXiRCXbLCXWJAAAACXYFAAC0CXajAAFuAAE0CXhJCXeFAAAmCXgjAADsAAE0AAB-CXmFCXljAABCAADaAAAUAAAaAACYAACoCYgbCXxlCXwXCXvfAABGAAEYAAAuCYZJCYYfCYXZCYIFCYHXCX-TCX5RAAEQCX7LAAAkCX9NAAAqAAB8CYGVCYBjAABoCYDLAAAkCYFNAAAqAAB8AAAeAAAuCYWjCYRTCYQXCYNNAAAqCYPLAAAkAAB8AAAuCYVVCYURAADsAAAQAAAeAABeAACoAABgCYfLCYeNCYdZAAAwAACoAAF2AAEkCZ8XCZ7ZCZQJCY9TCY8fCYxjCYoLAAAkCYwNCYrRAADqCYtFAABoCYvVAAAiAAAYAAFMCY7FCY0LAAAkCY6NCY3RAACuCY5VAAAiAACgAAFMAAE0AAEYCZPVCZIFCZHfCZCLAAAkCZERAAAoCZGjAABoAADaAAEYCZORCZNfCZMjAADsAAE0AAEYAAAUAAAaCZ6NCZlTCZkLCZjfCZcjCZXRAAD4CZZFAABoCZbVAAAiAAAYCZiFCZfRAABOCZhVAAAiAACgAAE0AAEYAAJECZxRCZwVCZvLCZufCZrFAAC0CZtjAAD2AAE0AAEYAAJEAAAaCZ5FCZ4VCZ3fCZ2jAABoAADaAAEYAAAaAAAUAAAGAACoAAAuAACeCpeJCi7LCf-NCcdhCaQbCaFfAAB6CaLBCaInAAFMCaKXAAAqAACYCaNXAAAqCaPnAAFMAACYCaSfAAB6CbaBCaVlAAB8CarTCaqXCaZDAAAACabZAAAkCapHCaeVAAHuCakjCahFAAFkCajRAABKAAA0CaoRCanFAABaAABYAADKAABwAABGCbZVCbCjCavFAAFkCa5HCayDAAAACa0RAAHmCa4XCa3ZAAAkAAEQAABGCbBRCbAXCa9DAAAACa_ZAAAkAABwAABGAAAUCbYRCbPHCbGnAAJECbOXCbJDAAAACbLFAAAYCbNZAAAkAABYAABGCbXFCbSDAAAACbWXCbVZAAAkAABwAABGAABeAABEAAAaCcIXCbdlAAB8CbxTCbwHCbtDCbiVAAFyCboRCblFAABOCbnjAABKAABCCbsjCbrFAAB4AAGWAADKCbvZAAAkAABWAABgCcHVCcGHCb9RCb6DCb3FAAAYCb5jAADoAABCCb8ZAAAkAABWCcFjCcEFCcBDAAB4CcDZAAAkAABWAAEaAABEAABgAAAaCccHCcRVCcQnCcNDAACeCcPlAAB8AABGAACYCcVRCcUlAAB8AABGCcbjCcaFCcZnAAE0AACYAAA6AAFoAAAuCfBZCcgbAAAwCciXAAAkCd4fCdPBCcmDAAAACdMHCc7TCcyFCcrRAABaCctnAAEYCcvVAAHuCcxjAABCAACgCc0lAACCCc2VAAHuCc6RCc5jAADqAAB4AADYCdLVCdEjCc_nAAEYCdBFAABCCdDRAACQAADcCdGlAACCCdKRCdJFAAAYAAB4AABEAAAaCdOlAACCAACcCd3HCd0DCdjVCdUnAAE2CdcFCdXRAAAYCdZTAAFyCdbjAAFiAADaCdijCdfRAAHwCdhTAAFyAADQAAIeCdzTCdsFCdnRAABOCdpjAAFiCdrlAACCAADKCdyRCdvjAADqCdxlAACCAADMAAA6AAAaCd2lAACCAADgAAAuCe8HCeTBCeMTCd9VAAHuCeFRCeAFAABaCeElCeDnAAHKAACYAABGCeLjCeKnCeJlAAHKAABGAACYAAFoCeSVCeRnCeQlAAHKAABGAACYAAAaCepFCeoDCefVCeYRAAAYCeaTAAFyCeejCednAAE0AACYAAFmCenTCeiRAABOCemjCelnAAE0AACYAAFoAAAaAABACe1RCe0jCezlCeynCevTAABECexVAACgAAAaAACYAABGAABCCe7VCe6TCe5DAAFyAABAAADQAAA6CfADCe_BAAAAAAAuAAFUCfvDCfulCfFfAACCCftXCfIbAAAqCfKBAAAACfsHCfbTCfOVAAFyCfURCfRFAABOCfTjAABEAABCCfajCfZFCfYnAAE0AACoAAA2AACqCfrVCfkRCffFAAAYCfjjCfinAACgAACoAABCCfqjCfpFCfonAAE0AACoAAHaAAFeAAAaAAFSAAAsAADICf9HCf8nCf3BCf0bAAAGCf2lAAHKAABICf7lCf6fAACCAABAAADIAACoAABwCi6lCi5bChCXCgDZAAAkCgFhAAC4CgrDCgqnCgJHAAEqCgbFCgMjAADiCgSTCgPRAADUCgRVAAAcAACqCgaVCgVBAAAACgXRAAI4CgZfAABGAADkAAAiCgjTCgeVAAAcCgiRCghjAABEAACyAAAYCgpRCgojCgnVAACgAAAiAACyAABiAACoChBnChAHCg7TCg0RCgxjAABECgzFAAAQAAB4Cg2VAAAcCg4BAAEMCg6fAABGAABACg9BAAEMCg_fAABGAABAAABwAACoCh8ZChFfAAD8Ch7nChcHChJBAAEGChXTChQRChNFAAAQChPjAABEAABCChSVAAAcChWjChVFAAE0AAA8AAGwChZDAAA4ChbhAABIAABACh6BChrTChkRChhFAAGiChjjAABEAAGuChmVAAAcChqjChpFAAIKAAAYAAGwChzFChujAAIKChwhAABIChyDAAAAAAG4Ch5RCh2DAAAACh4hAABIAAG4AABiAAAuAACYCiQDCiHhCiABAAAACiGHCiDnAACeCiFfAAB6AACYAAAuCiPnCiOfCiLHAAEwCiNBAAAAAAAuAAAsAACoCiahCiZBCiWnCiVHAAEkAABwCiYfAAB6AACYAABkCi4nCi3HCiqFCilTCigRAAAQCiiVAAAcCikjAAE0AACqCipBCiofAAEYAAAsAABkCi2BCixVCiuTAAAcCiwfAAEYAAAsCi1RCi0fAAEYAAAsAAA0AABkAABwAACoAAAEAAAKCn9NCmshCmrZCjgbCjNDCjCBAADCCjEfAADACjKHCjHnAAA4CjJXAAAqAACYCjMlAABIAABgCjPlAABICjRfAADACjfBCjeHCjVnAAAGCjZTCjYXAAAqAACYCjdVCjcXAAAqAACYAAAeAAASAAH8ClEXCkNDCjkfAAAsCjmBAABkCkKHCj5TCjqVAAH-CjyjCjtFAAB4CjvRAACsCjxlAAI6AAGWCj4FCj1RAACuCj3lAAI6AADKAABCCkJVCkCjCj9FAAB4Cj_RAADoCkBlAAI6AAEaCkIFCkFRAAAYCkHlAAI6AABEAABCAAAaCkMlAAI6AABgCkPlAAI6CkrTCkejCkTfAAAsCkdBCkWRAACsCkYFAADGCkcHCkbVAAHuAAC0AAASAAH8CkqFCkhfAAAsCkpBCkkRAABaCkoVCknHAAHuAAASAADKAAH8AAHkClDVCk4FCk3HCk0jCkxBAADGCkzfAAAsAAH8Ck2RAAAYAABEAAASClCRClBjClAHCk9BAAECCk_fAAAsAAH8AAASAAHkAAG0AAAaCl4BClvfClIDAABAClcTClbHClMlAACCClUjClPRAADqClRFAABCClTVAAHuAAC0ClaFClXRAABaClZVAAHuAADKAAHkAAASClelAACCCluVClnFClmHCljjAABCCllRAAAYAABEAAASCltRClsjClrHAACQAAASAAHkAAG0AAAaCl3lClyDAACaCl2HCl1nAAHKAACYAAASAABGCmqHCmpDCmMVCl9nAACeCmLfCmATAAHqCmGjCmDFAAB4CmFRAADoAADQCmKFCmJRAAAYAADaAAIeAACYCmoTCmbFCmQjAAB4CmWRCmTfAAEKCmVlAADWAABGCmafCmZlAACCAADKAAFoCmnRCmifCmfjAADqCmhlAACCAADMCmmjCmllAABEAABGAABCAAA6AAAaAAHsAAAuAABmCn8ZCnxDCm6bCmxBAADCCm1fCm0lAACCAADECm5HCm4nAAA4AAIiAADSCnsXCnTTCnSlCm_fAACCCnBBAABkCnRHCnEVAAH-CnKRCnHFAACuCnJjAABEAABCCnQjCnPFCnOnAAE0AAIiAAEuAADuAADSAADECnrlCnqnCnXfAACCCnZBAABkCnjRCniHCnhVCneFAAAYCngjAACgAABCAAAaAADSCnpFCnojCnnHAAE0AADSAAHgAAHiAAIiAADECnwfCnvlAACCAADEAAA-Cn7HCn6nCn5lCn2BAAHKCn4fAACCAABAAADEAAIiAAASAABmCpdbCpclCpbZCoChAABICpanCorHCoWTCoHVAAAcCoPRCoKFAAAQCoMjAABECoODAAA4AAB4CoRDAAA4CoVjCoUFAAE0AAC0AADuCoYDAAA4CoqVColjCogBCodFAAE0CofRAACgAABOCoiFAAE0CokRAACgAABOCopFCooRAAAYAABKAAB4AAAiCpZDCpCfCovBAABWCo_TCo4jCozRAABECo1VAAAcCo3FAABYAAAYCo6VAAAcCo-FCo9RAAEQAADuAAB2CpBXAABGAAAuCpUTCpNjCpGRAABECpIVAAAcCpMBCpLFAABYAAAYAADSCpPVAAAcCpTBCpSXAABkAAA-AADSCpYBCpXXAABkAAA-AADSAAASAAIiAABmAAAKAAAECyqXCvtlCqObCp5hCpsDCplBAADgCpnfAABGCprnCpqHAACeAAAOAAHoCpuZAABICp4LCp3BCpyfAABGCp2nCp1HAAEMAABwAAHoAAEUAABmCp7fAABGCqFBCqEnCp_HAAEMCqDDCqCZAABkAABMAAC8AAHoCqNDCqMnCqLHCqKZAAA4AABMAAAOAAHoAABACuuZCutNCrghCqTfAAAsCrfnCq6TCqXVAAAgCqpRCqgFCqbDAADWCqdLAAB8CqfHAAAQAAASCqijAABECqoBCqlDAABkCqnLAAB8AAFiAABCCq5jCqyFCqtDAAB4CqvBAADGCqxHAAE0AAAOCq4BCq1DAABkCq3LAAB8AAC0AAAmAADsCrOjCrDFCq-DAAB4CrAHAAE0CrCBAADGAAAOCrHRCrGVAACgAAAaCrNBCrKDAABkCrMLAAB8AAG0AAHSCreRCrVDCrSHAACeCrUBAABkAAAOCrXLAAB8CrdFCrcHCrbVAAAYAAAaAAASAAFiAAHMAAHoCswDCrjBAABkCsFnCsEHCr1FCrsRCrpVAAAYCrrTAAAQAAAaCrufAAGqCrwjAAE0Cr0TCrzVAAAgAADsAAHMCr3fAAGqCr_RCr-jCr7TAABECr9VAACgAAAaAABCCsDTCsCVAAAgAAAmAAHSAAAOCsvLCsYTCsXHCsORCsLjAABECsNFAABOAAIWCsQVAAFyCsWjCsVFCsUfAABoAAHoAAAmAACgAAAOCskFCsjVCsifCshHCseRAAAYCsgjAABoAADaAAAOAAHoAAAaCsuRCstHCssVCsrfCsqjAADwAAIWAAHoAAAaAAAOAAHSAAIiCuGnCtfHCtARCs5FCs2TAAAQCs4VAAAYAAAaCs_jCs8TAABECs-VAACgAAAaAAB4CtQBCtDfAAEYCtLFCtGjAAE0CtKTCtJVAAAgAADsAAHMCtPTCtOVAAAgAAGIAAHQCtYFCtTjAAE0CtXTCtWVAAAgAAGQAAHUCteLCtdTCtcVAAAgAAAmAAHSAAAACuFLCtwRCtvBCtoTCtlFAAFqCtnjAABEAAB4CtuVCtrFAAFaCttjAACgAAB4AAAaAAAOCt8TCtzVAAAgCt7fCt6BCt5FCt4jAABCAADoAAAYAAAOAAC8CuEjCuDFCuCBCuBfAABCAAC8AAAOAAAUAAFYAAASCusBCurHCuYRCuXfCuQTCuNFAAEaCuPjAABEAAB4CuWVCuTFAAAYCuVjAACQAAB4AAAaAAHoCukTCujLCucVAAICCuiFCuhfCugjAABCAACgAAHoAACMAAIiCuqFCupjCuofAABCAAHoAADaAADcAACeAAIYAAAECvsLCvrNCvgDCuzhAAB8CvffCu2BAAIICvOFCvDTCu6RAABOCvCnCvBHCu-VAAAgCvAjAAE0AACqAAAOAACoCvNVCvMnCvHRAAFcCvLHCvKjAAE0AAFeAAAOAACoAAAaCvejCvXTCvSRAABECvWVCvVHAAFyAAAOAAAmCvdRCvcVCvbnAACgAACoAAAaAAHSAAHcAABMCvqBCvjhAAB8CvpHCvofCvnnAAEYAACoAABMAABwAABQAAAEAABcCypNCxShCxRfCvyZAAAsCxQLCwjBCv2bAAEeCwITCv5DAABACwHHCv8VAAIECwCjCv_FAABCCwBRAABKAAA0CwGRCwFFAAEsAABYAADKAABwCwiVCwZHCwSjCwNDAABACwPFAABCCwRRAACQAAEQCwUDAABACwYRCwXFAAAYAABYAABECwdFCwcDAABAAABwCwhRCwgDAABAAABwAAAUAAAaCxPDCw4TCwvFCwoRAABOCwuHCwrVAAFyCwtjAAB4AADKAAAOCw3jCwyRAABKCw2VCw1HAAFyAAAOAAAmAAGsCxCFCxBVCxAHCw9RAAAYCw_jAAB4AABEAAAOAAAeCxKRCxJVCxIjCxHHAADoAAAOAAGsAAAeCxOnCxNHAACeAAAOAAFAAAEUAABmAABUCyoLCynZCyCDCxXBAABkCyBfCxqTCxpHCxiFCxdRAABOCxfVAAFyCxhjAABoAADKCxojCxlRAAD4CxnVAAFyAAAmAAGsAAAOCx0FCxzVCxyHCxvRAAAYCxxjAABoAABEAAAOAAAeCx8RCx7HCx6VCx5jAADwAAGsAAAeAAAOCyAHCx_nAAGqAAFAAAAOAABUCymHCylBCyWTCyHVAAICCyPRCyOfCyLFAAFqCyNjAAD4AAB4AABUCyVfCyUFCyTjAABCAADKAADYAABUCykVCyjfCyejCybFAABCCydRAACQAADWCyiRCyhFAAAYAAB4AABEAABUAAAeAAGoAACcAADIAADEAAAKAACE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1156
