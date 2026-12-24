module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0663

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1856, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [132], [72], [65], [258], [513], [514], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨438, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨646, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539781, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨746, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1548, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6789, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨7305, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨1162, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨12928, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20582, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99465, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨165433, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨13834, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨165129, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨20944, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨676224, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨209664, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨278540, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1340, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨174128, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨208944, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨676528, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨21216, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨109708, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [72]⟩⟩,
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨577539, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨13452, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110597, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨590560, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196992, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨197296, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨674179, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨164227, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨19171, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674483, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨557795, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164531, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108550, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655420, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨112137, ⟨[(0,6), (4,6), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨589926, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196662, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197382, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨656140, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598022, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨608259, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨590288, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163929, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨175696, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨109184, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨197898, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198202, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨278998, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294917, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨110090, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨557157, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨577973, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨207619, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10883, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨206899, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨208467, ⟨[(0,6), (1,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20924, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280581, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨18533, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6581, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204041, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨565253, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨204345, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨25046, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202841, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨12720, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨327686, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨171274, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨598448, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨171578, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨344528, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170074, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨328112, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨176899, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨176179, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨177747, ⟨[(0,6), (1,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨590268, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673845, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨675894, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨163893, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨22022, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120325, ⟨[(0,6), (3,6), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19973, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164613, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨337923, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨474, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨327786, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨405594, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12394, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403545, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨10345, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨295017, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨405888, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨6617, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨307673, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨308361, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨175372, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨279376, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210188, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨282630, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨345216, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨328320, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537728, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217148, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217868, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨701699, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21132, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312451, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301696, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170368, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨170672, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨27779, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183052, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793733, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170758, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨676614, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨182332, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170038, ⟨[(1,6), (3,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨7397, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨190544, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182352, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25226, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655754, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124938, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨189193, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787590, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188473, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184403, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188501, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165461, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨171606, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨860, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨25424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21334, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1254, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨98777, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨6889, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨99049, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨25904, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨957702, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123529, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116746, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221904, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118793, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222384, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197840, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨536586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98949, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨117388, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197340, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨197820, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨171196, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨171216, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨170716, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656944, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393606, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨533130, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨597509, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558597, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591366, ⟨[(1,6), (3,6), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11577, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨109882, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨590976, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557909, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨564352, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563936, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590678, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563664, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98741, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨99557, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨558389, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591158, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108650, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨533328, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595977, ⟨[(0,6), (4,6), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202805, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨203525, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨25018, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204373, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨198230, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨295555, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨208988, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨532492, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨174172, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394508, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨393308, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨301062, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨165075, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨307203, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨820355, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535683, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656566, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨662709, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537040, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793225, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578181, ⟨[(0,6), (3,6), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨608901, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨226560, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨225360, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189701, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25734, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨191744, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663942, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (2,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨598656, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BQMnAkvbAM4FAAFHAAHMAEdDAAIhAACMACSPABBVAAMZAABAAAOTAAAMAAUBAARfAADCAATXAABSAABoAAwLAAXNAAFmAAhjAAaRAAGQAAcJAABUAAedAAHwAAglAAFUAAEUAApJAAkRAAAKAAmdAAHwAAolAAFUAAEcAArdAAHwAAvXAAulAAFUAAECAABKAAydAAHwAA0lAAFUABANAA7RAA4jAAGQAA6JAAAaAAD8AA_JAA-jAAA8AAEcAAAOAAAEABDZAABAABJBABGfAADCABIXAABSAABoABbjABMRAAH0ABUNABPLAAGqABRJAAA8ABTTAAAMAAAOABaJABXLAABUABZTAAAMAACQAAAaAB3NABeLAAGqABgTAAAMABwRABpdABkJAADIABoXABnfAAAwAAA0AADGABvXABufABtlAADEAAAoAAF4AABKAB2XAB1fAB0lAADEAAEcAAA4AADAACJfACAXAB7lAADEAB9dAAAwAB_TAAAMAAAoACIJACHRACELAAAKACGTAAAMAACQAADAAADKACRJACQRACNLAAAKACPTAAAMAACQAAA4AACYAC4BACVfAADCACXZAABAAC1TACaVAAAUACoNACndACeLAAACACkRAChJAAFiACjXAABSAABoACmXAABSAABoAAD2ACwjACrRAABEACvJACuXAABSAABoAAAaAC0JACzXAABSAABoAAF-AC3XAABSAABoAD6VAC7TAAAUADZLAC-NAAGqADEJADBjAABUADDRAAAWAABkADQRADHjAAGQADJZAABAADPXADOfADNlAADEAAEeAACYAADKADYlADTZAABAADXXADWfAADEAAFoAAEMAAEeAD5lADcZAABAADsXADffAADEADrNADmjADjJAAA8ADlRAAGQAAAOADqJADpRAAAaAABkAABmAAFsAD4NADzjADwJAAA8ADyRAAGQAAAOAD3JAD2RAAAaAABkAABmAAFqAAEeAD8ZAABAAEcdAEXNAEALAAACAEIjAEDJAAA8AEHXAEGfAAAwAAAsAAAiAEWRAERTAEMJAAFiAEQXAEPfAAAwAAAsAAAiAEVXAEUfAAAwAAAsAAAiAABkAEbfAEaXAAAwAAAiAAAsAAD2AHzVAEgTAAAUAGULAFVJAEkRAAAWAEmjAABUAE6BAE5lAEqfAACkAEsNAAAIAEyZAEvPAAEgAExhAACOAABkAE0XAABSAE4hAE3PAAGiAAEwAABoAAEcAFIPAE9ZAAEgAFHdAFANAAACAFChAAGiAFGXAFFfAAAwAAB-AABaAAB8AFUlAFLNAAAIAFTfAFOXAADEAFSZAFRhAACOAABkAABaAABsAAEcAFXNAAGqAF3ZAFaPAAEgAFyhAFnfAFeBAABgAFgdAAAyAFilAACOAFmRAFlXAABoAABKAAD4AFxRAFqjAAGQAFwBAFtdAAAyAFvXAABSAAFGAACYAAD4AF2RAF1jAAGQAACoAAD4AGFBAF6fAADCAF8XAABSAGEjAGDhAGAPAAGiAGCRAAGQAAD4AABoAADYAGTdAGSXAGJfAAAwAGRhAGMPAAGiAGQRAGPjAAGQAACYAAD4AAB-AABaAAB8AGmPAGXZAAEgAGZhAAGiAGfBAGcfAADCAGeXAABSAABoAGlfAGkXAGjdAAAwAAB8AABaAAB-AHyNAG9jAGudAGrJAAA8AGtRAAGQAAAOAG2BAGxfAADCAGzJAAA8AG1RAAGQAAAOAG8XAG5JAAA8AG7RAAGQAAAOAABKAHZBAHQlAHBfAACkAHDXAABSAHLZAHGhAACOAHKJAHJRAAAaAABkAABmAHPJAHORAAAaAAEwAAEyAHYhAHTfAADCAHXJAHWRAAAaAAEcAAD8AAEeAHrfAHmhAHhXAHeZAABoAHgdAAAwAAB8AHlZAHkdAAAyAABKAABaAHqJAHpRAAAaAABkAABmAHxhAHwJAHvRAAAaAABsAAB0AAB-AAAcAM3PAJchAH3TAAH2AIrLAH6NAAGqAIQJAH9jAABUAH_RAADSAIPlAIIBAIDfAACkAIFZAACOAIHXAABSAADQAIKZAACOAIOXAINfAADEAAA4AABaAAEcAImdAITZAAAyAIdBAIWXAABSAIYfAADCAIcRAIbjAABkAADYAAAaAIlRAIkXAIhfAAAwAIjjAABkAACYAABaAAAaAIqlAIpZAACOAAB8AAAoAJXdAIuZAAAyAJCBAIxfAADCAI7JAI6NAI1RAACWAI3jAAA8AI5XAABSAADQAACQAJBRAI-XAABSAJAjAABkAADUAAAOAJWNAJNJAJGjAAA8AJIRAACWAJMXAJLfAAAwAAA4AABaAJRjAJQRAABkAAAOAJVfAJUXAAAwAABaAAA0AACQAJblAJaZAACOAAB8AAAoALQfAJfBAADCAKXNAKAdAJjLAAACAJvJAJsRAJnTAAFiAJpZAAA6AJrXAAAwAABaAJujAAA8AACeAJ5jAJyXAAAwAJ4ZAJ1RAAA-AJ3TAAAmAAAOAABaAJ_TAJ8XAAAwAJ-ZAAAmAABaAACgAKWZAKNRAKEJAAHiAKGTAAAmAKMlAKJLAAAIAKLXAADEAABKAAAoAKVjAKQLAAGqAKSTAAAmAKUJAAA8AAAOAACeAAB8AK5jAKsXAKjTAKcRAABEAKiJAKfLAABMAKhlAADEAAD6AAAaAKrLAKmJAABMAKodAAAwAKqlAADEAAAoAACQAK4ZAKvTAAAmAK3LAKyJAABUAK2RAK1dAAA-AABKAAAaAACQAABaALPJALGXAK9lAADEAK_dAAAwALFLALERALDTAAAOAAAoAACeAAAEALOZALNRALKLAADMALMTAAAmAACQAACeAABaAACoAMWNAL9dALULAAACALwRALfJALYTAAFiALaZAAA6ALeBALdXAABSAABoAAB-ALnjALiZAAA-ALmBALlXAABSAABoAAB-ALvBALqXAABSALuTALtZAAAmAABoAACgAAB-AL8jAL7BAL0XAABSAL2JAAA8AL6TAL5ZAAAmAABoAAAOAAB-AACeAMVZAMKRAMBJAAHiAMDTAAAmAMFLAAGqAMJBAMIXAABSAAF0AAB-AMUjAMNLAAGqAMTBAMQTAAAmAMSJAAA8AAAOAAB-AACeAAB8AMojAMnBAMaXAABSAMmZAMdTAAAmAMlLAMgJAABUAMkRAMjdAAA-AAF0AAAaAACQAABoAAB-AM2BAMrXAABSAM1JAM0ZAMzRAMwLAADMAMyTAAAmAACQAACeAABoAACoAAB-AAAkAYYTAM7VAAAUAQfPAM-hAAH2AO4DANBHAAGWAN7NANELAAGqANeRANHJAAG6ANJjAABEANVBANMZAAAmANOXAACwANUdANTfANSlAAHIAAD8AABoAAEiANdfANaXANZlAADEAAD8ANcZAAAmAAG-AADoAN2lANrfANiXAADEANkBAAHIANqJANnjAAA8ANpZAAAmAADAAABIAN1JANuZAAAmANwjAAA8AN0BANzXAACwAABoAAA4AABIAN6jAN5JAAA8AABIAAHQAODjAN-RAABEAOCLAOBJAABUAAAaAAAQAOjlAOMBAOHfAAHIAOJXAACwAOLZAAAmAABoAOYfAOPXAADEAOXLAOSZAAAmAOWJAOVRAAAOAADAAADKAAAQAOiJAObZAAAmAOhXAOgLAOfRAAAOAAA4AAAQAABoAACYAO3JAO2dAOvBAOoZAAAmAOqXAACwAOuLAOtRAAAOAAHQAAAQAO1fAO0RAOzLAAAOAAAQAAHQAACkAABGAAHSAQelAPlNAO8LAAAIAPCRAO_JAAF6APBjAABEAACGAPQfAPFXAADEAPLHAPIBAAB2APKZAAAmAABaAPPjAPOJAAA8AABIAACeAPcjAPTZAAAmAPbBAPYHAPXXAAD0AABoAPaJAAA8AABIAAB-APkHAPjBAPgXAAD0APiZAAAmAABoAAB-AACeAP7jAPoRAABEAPqZAAAmAPuLAPtJAABUAAAaAP6HAP1XAPyBAAD0AP0fAADEAAB-AP5BAP4fAAB2AABoAABaAAAQAQJHAQCXAP_BAAD0AQBfAADEAAB-AQEZAAAmAQIBAQHfAAB2AABoAABaAQdJAQMZAAAmAQWXAQPfAADEAQVBAQULAQTRAAAOAACeAAAQAAB-AQcBAQbLAQaRAAAOAACeAAAQAABaAACoAADOAUNNASclAQjLAAAIARVRAQmJAAF6AQojAABEARCHAQvZAQsDAAGAAQuhAACOAACGAQ1XAQyBAAD0AQ0fAADEAADoAQ9BAQ4fAAB2AQ8DAQ7hAAB4AABoAAFAARBDARAhAAB4AAG-AABaARUhARFZAACOARNXARMDARJBAADyARLfAADEAADoAAAkARTBARSDARRfAAB-AAGKAAAkAAAiAAGIASHHARgZARZDAAGAARbhAACOARfJARejAAA8AABkAAAKARyXARjBAAD0ARlfAADEARtJARojAAA8ARsDARrhAAB4AABkAABsARxDARwhAAB4AAGwAAAKAR-JAR1jAAA8AR9fAR4BAAB2AR8DAR7hAAB4AABkAABaAAEwASGBASBfAAB2ASFDASEhAAB4AABoAAAKAAC8ASbJASKjAAA8ASahASNZAACOASZDASUXASRBAADyASTfAADEAAA4ASYBASXfAAB-AAEwAAAiAAAkAABkAABIATQdATDjASgJAAA8AS-HASxDASkZAAB8ASqXASnBAABKASpfAAAwAACkASsLAAACASuRAABEASwhAAB4AADaAS5BAS0XAABKAS2LAAACAS4RAABEAAAKAS7LAAACAS9RAABEAAAKATALAAACATCRAABEAABIATFLAAACATJRATIJAAFiAAD8ATPHATODATNhAAB4AABkAAGUAAHQAUMHATVDATUhAAB4AAEaATxBATkjATZJAAA8ATjZATihATdXAAD0ATfRAABCAThLAAGqAAAKAADOAAD2ATwRATnLAAGqATvhATuZATrXAAD0ATtJAAG6AAD8AAD2AADOAAEqAT_jAT-ZAT9hAT2RAABCAT4JAAA8AT8fAT7LAAGqAAAKAACkAADOAAD2AULRAUKfAUJZAUIhAUFJAAG6AUHLAAGqAAD8AADOAAD2AACkAAEqAABGAW9HAVCDAURZAAGAAVBdAUoXAUVBAABKAUXfAAAwAUZhAAB4AUhRAUcjAABEAUgJAUfLAAAOAAGyAAF-AUnJAUmLAUljAABUAABkAAGyAAAaAUqhAAB4AU2jAUtRAABEAU1JAUwLAABUAU0BAUzfAAB2AABoAAFCAAAaAVAJAU_fAU6BAAB2AU-LAU9RAAAOAABkAAFCAABoAAF-AAD2AV8lAVLjAVGRAABEAVKLAVJJAABUAAAaAAFmAVjBAVOXAAD0AVYZAVRhAACOAVXJAVWLAVVRAAAOAABkAAFmAAF-AVgJAVfLAVcRAAAOAVefAAB2AAEwAAFmAVifAAB2AAGMAVxfAVmXAADEAVwZAVphAACOAVvJAVuLAVtRAAAOAABkAAFmAAF-AABaAV7JAV6hAV1ZAACOAV5LAV4RAAAOAABsAAFmAAB-AAHWAWmdAWPBAWAXAABKAWIjAWDRAABEAWHJAWGLAABUAAFmAAAaAWOhAWLZAAAyAWNfAAB2AAHUAADOAWlfAWcRAWTjAABEAWbLAWahAWXXAAAwAWZZAAAyAABaAADOAAFmAWkJAWjhAWgXAAAwAWiZAAAyAABaAADOAAAaAACkAW8LAW3RAWqjAABEAWuBAWtJAAAOAAECAW2fAW1ZAW0hAWzJAAAOAAECAADOAAD2AACkAW7JAW6jAABUAAEqAAAaAAAEAXFjAXELAXBJAABUAXDRAABEAAAaAAAQAYFJAYEDAXvdAXaBAXVhAXMXAACUAXOZAAAyAXULAXRRAAAOAXTfAAB-AAEwAAAQAXZRAXYLAAAOAAAQAABkAXmfAXdXAAAwAXlZAXghAAAyAXkRAXjLAAAOAAAQAABkAAAiAXuhAXpZAAAyAXtLAXsRAAAOAAA4AAAQAAAsAYDlAX6BAX5ZAX0hAACOAX4LAX3RAAAOAABkAAAQAAD2AYCXAX9fAADEAYBhAYAZAACOAAD2AAAsAABKAABGAAAkAYXlAYWhAYJZAACOAYVDAYQXAYNBAADyAYPfAADEAACYAYUBAYTfAAB-AAGMAAAiAAAkAAF-AAHSAfYLAczlAYcNAAAIAaQJAYfjAABUAZFVAYiRAAAWAY0PAYlZAAEgAYnhAAGiAYzDAYuBAYrXAAHcAYtfAAHaAABoAYyXAYxfAADEAADwAAHAAACIAZEhAY3ZAACOAZDDAY-XAY7BAADyAY9fAADEAADwAZCBAZBfAAB-AAEwAAAgAAAMAABkAaPHAZiDAZJZAAGAAZLhAAB4AZXXAZOBAAD0AZQfAADEAZWPAZVRAZUdAAHCAADsAADwAAGCAZbBAZafAAB2AABoAZhPAZgRAZfdAAHCAADuAAHAAAAgAZ4BAZlXAAD0AZtZAZohAACOAZsPAZrRAADMAACIAAAMAZ3PAZ0RAZxhAADSAZzfAAB2AABoAZ2fAAB2AAE6AAAMAaEhAZ7ZAACOAaDPAZ-RAADSAaCXAaBfAADEAADwAABaAAAMAaOfAaHXAADEAaNZAaMPAaLRAADMAACIAAAMAABaAAB-AAAeAb8HAa7DAaUZAAGAAacBAaXXAAD0AaZfAAB2AabhAAB4AABoAamVAafPAAAkAalXAaifAADEAakhAAB4AAGCAAAgAayXAapfAADEAarhAAB4AaxPAawRAavjAAFKAAFcAAAaAAGCAa0hAAB4Aa6jAa5PAa4RAAFKAAAaAAAgAAHEAbHZAa-hAACOAbGPAbBVAAEgAbFjAbERAAEKAAAaAAHGAAAMAbnBAbKXAAD0AbaVAbNfAAB2AbVRAbQjAAGQAbUPAbThAAGiAABoAAAMAbZPAbYhAAGiAABoAAAMAbcfAAB2AbmjAbldAbkPAbjRAbihAABkAABoAAAaAAAMAADqAAFeAb7XAbqfAADEAbwVAbvPAbuhAAGiAAB-AAAMAb6jAb5dAb4PAb3RAb2hAABkAAB-AAAaAAAMAADqAAFcAABaAcyVAcbPAcAZAAEgAcChAAGiAcWDAcNfAcGBAAHaAcIXAADEAcMRAcLjAAGQAADKAAFgAcVXAcQBAAHcAcURAcTjAAGQAACYAAFgAABoAcajAcZRAAGQAAFgAACoAcxRAcejAAGQAcwhAchZAACOAcpXAcoDAclBAADyAcnfAADEAACYAAAMAcvBAcuDActfAAB-AAGOAAAMAAAgAAGGAAFgAAAeAfDdAeUPAdZVAc4ZAAD2AdGRAc7JAAAWAdDDAc-HAAAkAdAjAAGQAdCNAAACAAHSAdFhAAGiAADOAdYjAdJNAAACAdLhAAGiAdXDAdSXAdPBAAE0AdRfAAAwAACkAdUHAAAkAdWJAABUAAFgAADOAAEcAeTHAeCDAddZAAB8AdfNAAACAdtBAdiXAABKAdoRAdlhAAB4AdnfAAB2AABoAdqfAAB2AdshAAB4AABoAd5RAdwhAAB4Ad4fAdzJAAHCAd1XAAAwAd3jAAFKAAHEAACkAeBfAd8XAAAwAeAjAd_JAABUAAAaAAEcAACkAeENAAACAeShAeHZAAAyAeNBAeKXAABKAeMfAAB2AAHUAeRfAeQXAAAwAABaAACkAADOAAAeAfCDAeZHAeYhAAB4AAEeAevjAecJAABUAeeNAAACAeuhAehZAAAyAenXAemRAelVAAGQAAAeAAFgAetBAesRAerVAAGQAAAeAAFgAAAgAAEeAexNAAACAfBhAfARAe7fAe2BAAB-Ae6VAe5JAAAWAAHSAAAeAe_JAe-VAAAWAAAeAAHSAAEcAAEeAAAMAfXHAfQDAfPVAfIPAAAkAfMBAfLhAAB4AAEeAfOhAAB4AAEeAAAoAfWPAfVVAfUZAAEgAAEYAAAoAAAMAABGAiWHAgdDAfuBAfdZAAGAAffhAAB4AfnPAfiVAAAkAfkXAAD0AfmfAAB2AABoAftlAfqXAAD0AfsfAAB2AABoAAEeAfwZAAGAAgUPAfzVAAAkAgTNAf6jAf3JAAA8Af5RAAFKAAAOAgKRAf9JAAD4AgJfAgEXAgBdAAAwAgDlAADEAAAoAgIdAgHhAAB4AAG-AADuAADoAgSlAgRfAgOXAADEAgQhAAB4AAHAAADwAAEcAACQAgWhAAB4AgcXAgbfAgalAADEAAEeAAGCAAAgAiVPAhAZAghVAAEgAgnhAgkdAAAyAgmlAACOAAAoAg_lAgwjAgvNAgsJAAA8AguRAAEKAAAOAACQAg-JAg5BAg0XAAD0Ag4NAg3RAAHiAACIAACQAg9RAg8NAAHiAACQAACIAACGAADOAiAdAhbXAhEBAABKAhGfAAAwAhahAhRjAhKVAAGiAhQNAhNJAAA8AhPRAABkAAAOAACQAhZJAhYRAhVNAACWAhXVAAGiAACQAADwAADoAAB-Ah1hAheVAAGiAhqJAhpNAhiRAACWAhkjAAA8AhofAhnBAAB2AABaAAE6AACQAhwfAhvRAhuBAAB2AABaAAAOAh0jAhzRAABkAAAOAAFAAh7jAh6fAh5BAAB2AABaAABoAh_fAh-BAAB2AABaAABoAiUlAiLBAiKVAiFfAAB2AiHhAAGiAiJXAAD0AABoAADqAiTVAiOhAAGiAiSXAiRfAADEAAB-AABaAADqAAEYAAAMAkuVAjtPAjYdAibZAAD2AidhAAGiAiljAigRAAGQAikNAijJAAA8AAAOAAAQAjHDAi0BAipXAAE0AitlAisfAAEsAABoAizJAiyNAixRAAAaAAEcAAAQAAD8AjCJAi9fAi4XAAAwAi8RAi7NAAAaAAAQAAHAAjBRAjANAAAaAAAQAADwAjGfAjFXAAAwAAG-AADoAjXJAjSfAjRlAjMXAAAwAjQRAjPNAAAaAAAQAACIAADOAjWRAjVNAAAaAAAQAACIAACGAjslAjbZAAEgAjrDAjkBAjfhAAGiAjhfAAHaAjjXAAHcAABoAjmhAAGiAjqXAjpfAADEAAF4AABKAAB8AABGAktNAj-jAj1dAjyJAAA8Aj0RAAGQAAAOAj9lAj8ZAj5RAAGQAj7JAAA8AAAOAAEoAABGAkohAkZlAkCZAACOAkOXAkNDAkGBAADyAkIfAADEAkMJAkLRAAAaAADwAADoAAAMAkYBAkXDAkSfAAB-AkWJAkVRAAAaAAEwAAEyAAAMAAAgAkndAkmRAkjfAkiDAkfBAAB-AkhJAAAaAAD8AAAMAklJAAAaAAD8AAEcAABGAksRAkrJAAAaAABmAABkAAAQAAAeA6tdAx0lAptFAk0HAAAGAmsVAk3TAAAoAlzPAk6DAAFUAk8hAAEaAlejAk_RAAEqAlRLAlCNAAAEAlKBAlFXAAC4AlHfAACkAlJZAAD2AABoAlMZAAD2AlQXAlPfAAAwAAB-AABaAlXXAlUfAAAwAlWBAAC4AAB-AlbNAlaJAAA8AAAOAldZAAD2AAEAAlgZAAD2AluBAlpLAlkNAAAEAlmfAACkAloXAAC4AABoAlrXAAC4AltfAACkAABoAlyXAlxfAAAwAAB-AABaAmRLAl2NAAAEAmAjAl5JAAD8Al7RAAEqAl_DAl-ZAAEYAAAmAAD4AmQZAmDDAAEYAmFhAAAyAmLBAmKRAmJJAAFOAACoAABkAmPRAmOJAAFOAACoAABkAAAmAmrZAmUDAAEYAmcjAmbNAmYJAAA8AmaRAAEqAAAOAAAcAmehAAAyAmmBAmlJAmiXAAC4AmkfAACkAACcAABmAmqfAmpXAAAwAACwAAB-AAAmAnYDAmvZAAEYAmxhAADOAm3BAm0fAACkAm2XAAC4AABoAnTTAnMNAnBJAm8RAAEUAm-jAAA8AnAPAAAMAABkAnDLAAAEAnFPAAAMAnLRAnKXAnJfAAAwAAAsAAAiAADMAnOPAAAMAnSXAnRfAAAwAAAsAAAiAnXXAnWfAAAwAACCAAAuAoiNAnbLAAAEAoBTAnmJAnfRAAEUAnhjAAA8AnlhAnkPAAEeAAAkAACeAn0BAnzPAnqfAACkAnshAAEeAnuXAAC4AnyjAnxRAAEcAAGgAABMAAAkAn4hAn3PAAEeAAAkAoAfAn7XAAAwAn_jAn-RAAEcAAGeAACyAAB-AohZAoSXAoFfAAAwAoNJAoIjAAA8AoKhAAAyAoMBAAC4AAB-AoPBAAC4AoRhAAAyAAB-AoUhAAAyAocjAoXJAAA8AobBAoafAACkAACmAAAuAogBAoffAACkAACmAAAuAAA2ApGBAo7TAo6PAonhAAEeAopfAACkAorXAAC4AozjAoyLAovJAAD8AoxRAAEcAAAaAAG4Ao5JAo4LAo3RAAAOAACeAAG4AACoAAAkApFLAo-XAAC4ApAfAACkApEZApDhAAAyAACmAAA2AACQApiTAphPApKhAAEeApWjApPXApOfAAAwAAB-ApVLApSJAAD8ApURAAEcAAAaAAEGApgfApZXAAAwApfJApeLApdRAAAOAACeAAEGAACoAAB-AAAkApsXAprZApmfAAAwApqPApphAAAyAAB-AAAkAAA2AAAuAtrTApwVAAAoAruNApzLAAAEAqpJAp2RAAEUAp4jAAA8AqChAp7ZAAAyAqBDAp-HAAB4AqAPAAEeAABeAABAAqWHAqNBAqGXAABKAqIfAAB2AqMZAqLDAAB8AAB6AABoAqVXAqQfAAAwAqUDAqTZAAB8AABgAAB-AABSAqgfAqfZAqeDAqbBAABcAqdXAAAwAABSAACeAAEWAqoXAqnBAqmDAqlZAABaAAEWAACeAAA4AAESArVZAqshAAAyArEDAq5BAqwfAABcAqyHAAB8Aq4RAq1jAAEcAq3XAABaAABMAABIAq7HAAB8ArDRAq-jAAEcArCfArBXAAAwAABSAADoAABIArUjArHRAAEcArTHArOBArLXAABKArNfAAB2AAB6ArSfArRXAAAwAABSAAB-AABIAACGArtDArchArZHAAB4ArbPAAEeAABeArsjArfRAAEcArnBArmHArjfAAB2ArlXAABKAABoAABIArrXArqfAAAwAABgAABSAABOAABAAsIHAr1hAryDAAB4Ar0ZAAAyAABAAr_BAr4XAABKAr6fAAB2Ar-ZAr9DAAB8AAB6AABoAsDfAsCXAAAwAABSAsHDAsGZAAB8AABgAAB-AtQPAsLhAAEeAsTjAsSLAsPJAAD8AsRRAAEcAAAaAAAQAs9JAsgfAsXXAAAwAsfBAsaDAAHIAseLAsdRAAAOAACeAAAQAABSAs0XAsvDAsqBAspLAsmRAAAOAsoZAABaAAEWAAAQAsuRAstLAAAOAAAQAAA4AszRAsyLAAAOAAAQAACeAs8DAs7BAs6RAs5LAAAOAAAQAAESAABSAAB6AtHfAtGZAtFDAtCBAABcAtEXAAAwAABSAACoAAHKAtPXAtODAtNBAtMZAABaAAHKAACYAACoAAHOAtqZAtThAAAyAtpDAtaBAtXXAABaAtZfAABcAABYAtofAtnLAtiJAtfRAAAOAthXAAAwAABSAtmRAtlXAAAwAABSAAAaAAAQAAAsAAAkAABeAwjPAuqVAtvhAAEaAuNjAtyRAAEqAt4NAt1JAAA8At3LAAAEAAAOAt6ZAAD2AuMDAuFfAt-BAAEsAuAHAAAkAuELAuDJAAD8AAFgAAAQAuHHAAAkAuLLAuKJAAD8AAFgAAAQAABAAuPZAAD2AupDAuWfAuTBAAEsAuVXAAAwAABSAuoRAuhJAuaNAAAaAugBAudHAAAkAufLAAFOAAAQAABgAunLAukNAAAEAumHAAAkAAHKAABOAABCAABAAwiHAvrNAuyhAuvDAAB4AuxZAAAyAABAAvQjAu1JAAA8AvDBAu4fAAB2Au-DAu7LAAAEAu9RAAFKAAAOAvALAAAEAvCXAABKAAB6AvJZAvGLAAAEAvIRAAA-AAAOAvPDAvMLAAAEAvORAAFKAAAOAABAAvSLAAAEAvgZAvVDAAB8AvbXAvYBAABKAvafAAAwAAB-AvfBAvefAAB2AAB6AABSAvmBAvjXAABKAvlfAAB2AABoAvqXAvpfAAAwAABgAABSAwFDAv2BAvvhAAB4AvxZAAB8AvzXAABKAv1fAAB2AABoAv4hAAB4Av6ZAAB8AwAjAv_XAv-fAAAwAABgAABSAwEXAwDfAAAwAABgAABSAwhZAwIhAAAyAwUjAwPXAwMfAAAwAwOBAABKAAB-AwTBAwSfAAB2AAB6AABSAwgJAwbBAwYXAABKAwafAAB2AAB6AwfXAwefAAAwAAB-AABSAAHGAABAAAAeAxzDAxyZAwnHAAB8AxNBAwqhAAAyAw8NAw1jAwuJAAA8AwwLAAAEAw0VAwzRAAEqAAAOAAAeAw3LAAAEAw5XAABaAw7fAABcAACcAxMVAxFjAxARAAEqAxEJAxDLAAD8AAAQAAFgAxLJAxIXAABaAxKfAABcAACcAAGGAAAeAxfNAxQLAAAEAxeVAxXjAxUJAAA8AxWRAAEqAAAOAxbfAxaXAAAwAABSAxdhAAAyAAGCAAAeAxxVAxihAAAyAxwfAxvLAxqRAxnjAAEqAxpJAAFOAAGGAxuJAxtXAAAwAABSAAFgAAAQAAGCAAAeAAAmAAAMA2-ZAx3hAAAyA0xDAzqPAx7HAAB8AzNFAx-TAAAMAymjAyVXAyCfAAAwAyMLAyFJAADmAyHNAAAqAyJRAAA-AyLVAAD2AAAaAyORAAA-AyUJAyRNAAA8AyTBAABaAAEIAAAOAyfLAyYJAADmAyaVAAD2AyeBAydfAABcAADEAAAuAyhVAAD2AylBAykfAABcAADEAAAuAzAXAy1LAyqBAABaAysVAAD2Ay0RAyvJAAAKAyxNAAAqAyzfAAAwAACYAAEcAy3fAAAwAy_JAy-RAy7NAAA6Ay9BAABaAAEIAAEcAAD8AzMfAzHLAzEBAABcAzGVAAD2AAAuAzJBAABcAzLVAAD2AAAuAADEAzTfAzQXAAAwAzSBAABcAABSAzljAzkBAzXRAAA-AzZVAAD2AzjTAzeLAzdXAABaAADEAziJAzhNAAA8AAAQAABIAAAeAACkAzpBAzoXAABaAADEAACkA0gfAztBAABcA0FjAzwXAAAwA0EFA0DTAz0RAAE8Az8LAz3JAADmAz5NAAAqAz7VAADqAAAaAz-HAAB8A0CJA0BNAAA8AAEGAADaAAEeAABSA0fTA0cFA0JHAAB8A0TLA0MNAAAqA0QJA0PRAAAOAABkA0SVAADqAAF-A0bJA0aRA0XNAAFkA0ZXAAAwAAEGAABkAAD8A0eXAAAwAABSAAEeA0wTA0rFA0kHAAB8A0mVAADqA0qBA0pXAABaAADEAAAsA0vBA0uXAABaAADEAACkAAEeA2LPA1cXA01fAAAwA1bFA1aBA05HAABKA1JLA08VAAD2A1CJA0_RAAC8A1BjAADkAACeA1ENAAC6A1IRA1HjAAA-AACoAAAaA1LVAAD2A1ZNA1UjA1PJAAA8A1RRAAA-A1TTAAAgAAAOA1YJA1XRAAA6AACeAAD8AAD6AAB-AADOA2KFA2JBA2IfA1hTAAHmA11LA1sRA1lJAACsA1nHAAB2A1pjAAA-A1rNAACqAACoA10jA1vJAADoA1xNAACqA1zVAAD2AAAaAAEcA1_jA14RAAA-A1-JA17NAAA8A19HAAB2AAD6AAAOA2HJA2GRA2DNAAA6A2FHAAB2AAD6AAEcAAD8AADEAADyAADOA29FA28TA2pHA2UBA2RfAAB2A2TXAABKAADEA2kjA2XRAACKA2fJA2aLAACAA2eXA2dfAAAwAAB-AADyA2jXA2ifAAAwAAB-AADyA2ofA2nXAAAwAADyAAB-A2xfA2wVA2tBAAGaA2vXAAAwAADyAAAkA27BA26VA23LA22XAADuAADEA25XAADuAADEAAAkAAB-AAEeAADOA6shA5bDA48PA3DHAAB4A4HFA3GTAAAMA3qLA3ZjA3KJAACGA3MVAAGiA3SBA3PXAACUA3RfAAB-AADEA3YXA3VNAACEA3XRAABkAAAaAAAuA3bNAACEA3pRA3eJAAAKA3kXA3hBAACUA3jfAAAwAACYA3oBA3nfAAB-AADEAAEEAAEcA30jA3tRAABkA3vVAAGiA3zNA3yJAAA8AAAOAACQA4AXA33BAACUA3_JA3-RA37NAACWA39VAAGiAACQAAEcAAD8A4GfA4DBAAB-A4FVAAGiAAAuAADEA4xjA4eBA4LRAABkA4VJA4ONAAA8A4ULA4RTAABmA4TVAAGiAAAeAAAQA4XVAAGiA4dLA4cNA4bTAABiAAAeAAAaAABIA4gVAAGiA4wXA4nNA4kJAAA8A4mfAAAwAACkA4vLA4qRAABkA4uJA4tTAABmAAAeAAAaAAAQAABSA43fA40BAAB-A42XAAAwAABSA47BA46XAACUAADEAACkA5OXA4_HAAB4A5JFA5CBAACUA5ITA5FVAAGcA5HfAAAwAAEQAAAmA5LfAAAwA5NBAACUAACkA5afA5RBAAB-A5THAAB4A5ZFA5YTA5XVAAGcAAAiAAAmAABSAADEA53PA5qfA5nBA5mFA5hTAAGCA5jHAAB2A5lVAAGiAAA2AABAA5pXAAAwAABaA52BA51XA50FA5vTAAHoA5xHAABKA5zVAAGiAAA2AABAAADEAAHYA6rFA6qTA6dHA6SfA59BAAB2A6HjA6ARAACKA6EJA6DXAAAwAABaA6GXAAAwAABaA6RRA6OJA6LLAAAOA6NXAAAwAABaA6QXAAAwAABaAAEKA6YjA6XBA6WXAABKAADEAAHYA6cBA6bXAABKAADEAAHYA6lBA6kVA6hfAAGaA6jXAADuAADEAAAkA6pfA6oXAAAwAABaAAHYAAAmAABAAACOBIDFBCuTA8PlA6yVAAC-A60HAAAGA78DA63PAAAMA65hAADOA7bjA7KBA69RAAEcA7DJA7ALAAD8A7CNAAA8AAACA7JZA7ILA7HNAAAIAAAaAAFuAAD2A7aZA7TLA7OJAAD8A7QRAAEcA7SNAAAIAAAaA7ZNA7WRAAEcA7YJAAA8AAFuAAACAAD2A77ZA7sBA7lNA7gLAAAIA7kJA7jRAAF6AABkAAF8A7rJA7qRA7pLAAAOAAACAABkAAF-A76fA71LA7wNAAAIA70JA7zRAAAOAABkAAF-A75JA74XAAHUAABKAAF8AAAsAAD2A8OPA7_hAAEeA8HfA8GZA8DBAACkA8FXAAEuAABKAAB8A8NXA8MZA8LBAAAgAAB-AAB8AAFMAAAkA_zLA9yVA8THAAAeA83hA8WDAAGcA8YNAACQA8wJA8jBA8cfAAGaA8ejAAGSA8iZA8hXAAGYAADEAAB8A8vZA8mjAAGSA8uXA8pPAAGiA8rRAAAOA8tfAABoAABsAABKAAB8A82jA8zPAAGiA81RAAGQAAD4AAECA9VfA86BAAGaA9IJA89jAAGSA8_RAAAOA9HPA9CDAAAMA9GXA9FZAAGmAAB8AABKAABkA9KNAACQA9UjA9TZA9SXA9PPAAGmA9RRAAGQAADWAABKAACOAAECA9xXA9wZA9jJA9ePA9bBAAAgA9dDAAAMAAB-A9gRAAAOA9ijAAGSAABkA9lNAACQA9vjA9sPA9pBAAAgA9rDAAAMAAB-A9uRAAGQAADWAAECAACOAADEA-wPA-BhA92NAABiA98jA95RAABkA97JAABmAAAaA-AJA9_RAAAOAAEqAAECA-DDAAAMA-pfA-cjA-RBA-IJAADoA-KHAAB2A-QZA-NNAACqA-PRAADwAAAaAAB8A-bXA-aZA-VJAAEyA-XNAAGoA-ZRAAEwAAAaAACOAADyA-oZA-jNA-gBAACqA-iXAAGoAADyA-nJA-mRAAAOAAEqAAECAACOA-vXA-uZA-tBAAAgAAB-AACOAADEA_yhA_LDA_EjA-1JAACGA-3HAAB4A_DZA--XA-7RAACIA-9NAACEAAAaA_CBA_BfAAB-AADEAABKAAD2A_GNAACEA_KRA_JJAAAOAAECAAEqA_xHA_gjA_XBA_QJAACAA_SfAAB2A_URAACKA_WNAAAQAAAaA_ZJAACAA_fZA_eXA_dfAABoAAEsAAE0AAD2A_qfA_jNAAAQA_pRA_mBAAB2A_oJAAAOAAECAAEqA_wRA_tJAAAOA_vNAAAQAAECAAEqAAAkAAEaBCtNBBcVBAbhA_4DAAGcBACjA_7RAAGQA_9HAAAeA__PAAGiBABJAAA8AAHCBAMfBAFBAAGaBAHHAAAeBALZBAKXAABoAABKAAB8BAaJBAPRAAAaBAXZBAWXBATBAAGYBAVPAAGiAABsAADEBAZPAAGiAAEKAAD8BAdHAAAeBA5fBAsJBAhBAAGaBArZBAqXBAljAAA8BAnPAAGmBApRAAAaAABkAABKAACOBA4ZBAvBAAGaBA3XBAyPAAGmBA2RBA1jAAGQAAD8AADaAABKAACOBBbXBBaZBBLJBA-RAAAaBBEBBBBPAAAgBBDjAAA8AABkBBKDBBHPAAAMBBJjAAA8AABkAAB-BBZjBBSDBBPPAAAMBBRRAAGQAADaBBURAAGQBBYPBBXBAAAgAAB-AADaAAD8AACOAADEBCOPBB3jBB0RBBhhAABkBBjHAACKBBrfBBmBAADwBBqXBBpZAAEwAACOAABKBBtDAAAMBBzXBByZBBxBAAAgAAB-AAB8AADEBB2JAAA8AAFuBCNRBCMJBB7hAACWBB9DAAAMBCFfBCABAAGkBCEXBCDZAAGuAACOAADyBCLXBCKZBCJBAAAgAAB-AACOAADEAAD8AAEqBCshBCnRBCWDBCTjAACIBCVJAAGsAAD8BCmHBCdBBCajAACKBCcJAAFgAAD8BClfBCgJAAFgBCkXBCjZAABoAAD2AAE0AAEsAAAkBCrjBCqJAAA8AAFuAAEqAAEaAAACBICVBFbPBDSHBCzlAAAGBC1hAAGiBDDjBC4RAAGQBC-NBC7LAAAQBC9JAAA8AAAOBDCJBDBLAACAAAACAAEUBDLNBDGLAAAQBDKJBDJRAAAaAAEcAAD8BDRJBDQLBDPRAABIAAEcAAACAAECBEaNBDVhAAGiBDvDBDYlAAFUBDojBDbJAAA8BDnZBDiXBDfLAAFmBDhRAAGQAAAOBDkLAAFmBDmRAAGQAAAOAACOBDuRBDrLAAFmBDtJAAAaAAD8AAEcBEFfBEEZBDzXAAGmBEDBBD2LAACqBD-RBD5JAAAaBD7jAAGQBD9lAACkAAD8BECjBEBJAAA8AAAOAAFSAABKAAB8BEZXBEYZBEXBBEKLAAFCBESRBENJAAAaBEPjAAGQBERlAAE4AAD8BEWjBEVJAAA8AAAOAAFSAAB-AAB8AAFMBEulBEdDAAFUBEfhAAGiBEnfBEmZBEjBAACkBElXAAGmAABKAAB8BEtXBEsZBErBAAE4AAB-AAB8AAFMBFaLBFFjBEyRAAGQBFEJBE1DAAHeBFDZBE-XBE5BAAHgBE7fAAGmBE9hAAGiAAB-BFCfBFBBAADoAABKAADEAAB8AAEUBFZJBFYRBFJhAAGiBFLDAAAKBFTXBFSZBFPBAAC8BFRfAAGmAAB-AAB8BFXfBFWBAAG0AABKAADEAAEcAAECAAACBGflBFeHAAAGBGeDBGFLBFihAADOBF0fBFpJBFmjAAD8BFoRAAFOAABkBFrNAAAIBFzZBFyRBFvXAAHUBFxBAACkAABKAAFiAAAmBF-jBF3JAAD8BF9BBF8ZBF7XAABaAACcAAAmAAFyBGERBGBJAAFOBGDNAAAIAAF2AABkBGdNBGIhAADOBGOjBGLRAAGQBGNJAAA8AAAOBGcZBGXfBGSBAACkBGWJBGVRAAAaAABkAABmBGbBBGaXAABaAACcAAFyAAAmAAACAAFIBIBhBHcNBGzDBGsjBGlJAAA8BGnHAAB4BGpLAACEBGrRAAGQAAAOBGuLAACEBGyRBGxJAAAaAAD8AAEcBHbHBHIfBG3BAAB2BG_RBG6JAAAaBG-XBG9ZAABoAAAmAACwBHHZBHCLAAAQBHGJBHFXAABoAACwAAAOAAAmBHSjBHRZBHMJAAA8BHQBBHPXAAG8AADEAAHIAAAmBHaRBHZBBHWJAAAaBHYLAAAQAAD8AAHIAAEcAAFIBIALBH3RBHkDBHhJAAG2BHjjAAGQAAECBH2HBHvfBHoBAAB2BHqJAABIBHuXBHtZAABoAAAmAACwBH1XBH0BBHzZAAG8AAAmAAHIAADEAAFIBH_JBH-jBH7DAACGBH9HAACAAAFIAAEcAAEUAAACAAEeAAASBQLHBNADBKTVBIIPAAAkBIKhAAB4BJWlBINTAAC-BIzjBIiBBIZNBISfAAB2BIUJAAA8BIYZBIXXAABaAACcAAAmBIbRAAGQBIhZBIgJBIfLAAD8AAACAAFiAAAmBIyZBIrLBImJAAD8BIoRAAGQBIqNAAAIAAFiBIxNBIuJAAA8BIwRAAGQAAAOAAACAAAmBJVZBJEBBI9NBI4LAAAIBI8JBI7RAAAaAABkAABmBJDJBJCRBJBLAAFOAAACAABkAAF2BJUfBJNLBJINAAAIBJMJBJLRAAFOAABkAAF2BJTJBJSNBJRRAAAaAABkAAACAABmAAGCAAAmBKSTBJ7jBJqBBJbfAAB2BJjLBJeJAAGSBJiZBJhXAABaAADEAACOBJpNBJmJAAA8BJoRAAGQAADaAAACBJ6XBJzLBJuJAAGSBJwRAAGQBJyNAACQAADWBJ5NBJ2JAAA8BJ4RAAGQAADaAAACAABSBKNJBKEBBKDRBKALAAAOBKCNAAAaAAACAABkBKMXBKLRBKILAAAOBKKNAAAaAAACAABkAABSBKRLBKQNAACQAAECAAD8AAEeBM_TBKWhAAB4BL6lBLFNBKaLAAAIBKwRBKdjAAEcBKfJAAF6BKvZBKoBBKnPBKkXAABaBKmfAAB2AABMAAF8BKuXBKtPBKsfAAEuAADoAAF8AABSAABOBK0jBKzJAAA8AAFuBLEZBK9BBK8PBK5XAABaBK7fAAB2AAHyAABkBLDfBLCPBLBXAAEuAABSAABkAAHuAAHqBLNjBLIRAAEcBLMLBLLJAAD8AAAaAAACBLrJBLeBBLZZBLSXAABaBLUfAAB2BLYRBLXLAAAOAAACAAHyBLdRBLcLAAAOAAACAAHqBLqLBLhRAAAOBLpZBLoXBLnPBLmfAAEuAAHuAABkAABSAAHqAAACBL5ZBL0fBLzPBLwBAAB2BLyXAAEuAABSAAF-BL4XBL3BAABaAAFaAAFEAAHsBM-PBMXBBMENBL_fAAB2BMDXBMCZAABaAACOAADEBMQjBMPLBMIfAAB2BMKRAAFKBMOXBMNZAABaAACOAADEAAACBMWJBMVLBMURAAAOAAEqAAACAAECBM9XBMqNBMjjBMcJAAA8BMiZBMfLAAAcBMhRAAFKAAFuAACOBMpRBMmJAAD4BMoLAAAcAAD8AAEqBM2jBM1LBMuRAAFKBM0ZBMzJBMyfAAEyAACkAAAaAACOAAACBM8JBM7LBM6RAAAOAAEqAAACAAECAABSAAEaAAASBOWlBNzTBNEVAAC-BNyPBNXLBNIhAAEeBNQfBNPZBNMXAAEuBNOBAAB2AABSAABABNWXBNVBBNUZAAHkAABAAAB-AAB6BNxZBNgXBNbfAAEuBNdBAAHkBNfhAAEeAAB-BNwBBNjfAAB2BNrjBNmRAAEcBNqJBNpNAAA8AAACAAFuBNvJBNuhAAEeAAB6AABMAABSAABAAAHwBOVPBOUVBN3hAAGiBOTZBN-fBN7BAAB2BN9XAAGmAABSBOOjBONBBOGJBODNAAA8BOFLAAD8AAACBOIRAAGQBOMLBOLNAAAIAAFiAAAOAAB-BOSXBORBAAAiAAB-AAB6AABAAAASAAAMBQKZBPVBBPAVBO_hBOcPAAGiBOujBOfRAAGQBOnJBOiNAAA8BOmLBOlTAAGSAAAMAAACBOtNBOsLBOrTAACQAAAMAAAKAACiBO2NBO1RBOyXAAG8BO0fAAB2AADEAAGUBO-JBO9LBO8RBO7TAAAOAAAMAAGUAAACAAECAADOBPUTBPTPBPKNBPJhBPGXAAG8BPIfAAB2AADEAADOBPSLBPNfAAB2BPRXBPQhAAG8AADOAADEAAACAAHwAAASBQJXBPmPBPlfBPaVAAGmBPkTBPfLBPehAABoAADOBPjNBPihAABoAADOAAACAAASAACkBQIVBP5RBP4TBPxLBPsJAAAOBPwfBPvhAABoAADOAACkBP3NBP0JAAAaBP2jAAGQAAD8AAACAAAMBQHTBQCJBQBjBP-LAAGSBQANAAA8AAACAAGUBQGNBQFLAACQAAAKAACiAAAMAAHwAABSAABAAAAAB7qbBltdBYYFBQRHAAAABTdDBSIlBQVZAABABRLBBQYXAABSBQ8PBQbVAAHwBQrRBQeTAAAMBQkJBQhNAACiBQjLAAAKAACQBQmjAAGUBQqLBQpNAAACAAA8AAGSBQtTAAAMBQ1LBQwNAAACBQ0JBQzjAAD8AAGQAAAaBQ7JBQ4fAACkBQ6hAADOAABoAAAOBQ-fAACkBRKVBRBTAAASBRHLBRENAAACBRGhAADOAABoBRJhAADOAABoAAGmBRhVBROTAAASBRQPAAHwBRaNBRTLAAACBRZfBRWXAADEBRYhAADOAAG8AAB2BRchAADOBRgXBRffAADEAAB2AAG8BRjhAADOBSHPBR2jBRvNBRoJAAECBRqLAAACBRsRAAGUBRuTAAAMAAAOBRxRAAGUBR1XBR0fAADEAAB2AAG8BSGRBR_JBR6NAACiBR8LAAAKBR-TAAAMAACQBSFNBSCLAAACBSETAAAMAAGSAAA8AAGQAAGiBSsTBSLPAAAMBSNVAAASBSrhBSQZAABABSmfBSXjBSUXAAB6BSWBAAB-AAAiBSZBAAB-BShJBSgRBSdLAAAOBSfNAAFiAAAIAAGQBSlNBSkLAAACAAD8AAA8BSqBBSpXAABSAAGmAAB2AAGiBTcVBSvPAAHwBTLLBSyZAABABTEXBS1BAABSBTDfBS8jBS5JAABMBS7hAAB6AAEeBTCRBS_JAAFuBTBNAAACAAA8AAEcAAB2BTKfBTJBBTIhAAB-AAEeAAHkAAEuBTbhBTUfBTPXAAB6BTRBAAB-BTTZAABAAAHkBTWZAABABTaXBTZBAABSAAB2AAEuAAEeAAC-BWLVBTgTAAASBWKhBUnlBTkPAAEaBUMBBTnXAABSBT7NBTwjBTrJAAECBTtLAAACBTvRAAEqAAAOBTyLAAACBT6RBT1ZAACOBT3JAAAaBT5fAACkAAEyAAFKBUDjBT-RAAEqBUCJBUBLAAD8AAAcAAD4BULJBUGZAACOBUKLBUJRAAFuAAFKAAAcAAA8BUgNBUVjBUQJAAECBUSLAAACBUURAAEqAAAOBUXLAAACBUffBUeRBUbXAADEBUdZAACOAABaAAFKAAB2BUmfBUjXAADEBUlZAACOAABaAAB2BVdNBVWjBU5JBUsZAAHsBUyfBUvXAAFEBUxBAAFaAABaBU0PAAF-BU4BBU3XAABSAAEuAAB2BVHBBU8LAAACBVGRBU_ZAAHqBVBXAABSBVDPAABkBVFfAAHuAAEuAAAOBVNZBVKRAAHqBVMLAAACAAAOBVVXBVUfBVRRAAHyBVTLAAACAAAOAAB2AABaBVcRBVZLAAACBVbJAAAaAAD8AAEcBWJLBV0RBVxjBViZAAHqBVqBBVlfAAHuBVnPAABkBVpXAABSAAEuBVsPAABkBVwXBVvfAAHyAAB2AABaBVzJAAFuAAA8BWIjBWHJBV4ZAABOBWABBV7XAABSBV9PAAF8BV_fAADoAAEuBWCPAAF8BWGXBWFfAABMAAB2AABaAAF6AAEcAAAIAAB4BYXPBYWhBXLlBWQTAAEeBWojBWXJBWULAAD8BWWNAAECAACQBWhBBWaXAABSBWcRAABkBWgLBWfNAAACAAAaAAAOBWjRAABkBWnLBWmNAAACAAAaAAAOBW6BBWrXAABSBWzLBWuNAAACBWyJBWxRAADaAAGQAAA8BW5JBW4RBW3NAADWAACQAAGQAAGSBXKfBXDLBW-NAAACBXCJBXBRAADaAAGQAAA8BXJJBXGZAACOBXIXAADEAABaAAGSAAB2BYVTBXwjBXPZAAAmBXhBBXSfAAGCBXaLBXVJAABmBXXNAAACBXZRAABkAAAaBXgNBXdJAAF2BXfRAABkAAFOAAAIBXpNBXkJAAF2BXmRAABkBXoLAAACAAFOBXvLBXsJAABmBXuRAABkAAAaAAAIBYCBBXzZAAAmBX7LBX2NAAACBX6JBX5RAAAOAAGQAAA8BYBJBYARBX_NAAFiAAAIAAGQAAD8BYMNBYLRBYGZAAAmBYIJAAFiBYKLAAACAAD8AAGQBYUfBYTJBYQZAAAmBYSXAACcAABaAAA8AAB2AAC-AAB4AAAkBduTBYbVAAASBbDPBaAlBYfhAAEeBZFNBYiLAAACBYsRBYlJAAEUBYnjAAEcBYrDBYqHAAFIAACAAACGBZADBYvHAAFIBY3fBYyXAADEBY0BAAHIBY2ZAAAmAAG8BY_BBY-JBY7XAACwBY9ZAAAmAABoAABIAAB2BZEJBZDjAAECAAGQAAG2BZvDBZIHAAFIBZcfBZTjBZMRAAEcBZOBAAHIBZSJBZRLAAD8AAAQAAAaBZVZAAAmBZbJBZYBAAHIBZaXAADEAAG8AAA8BZuBBZnRBZgZAAAmBZmLBZjJAAAOBZlXAACwAABoAAAQBZtJBZqXAACwBZsZAAAmAABoAAAaAAB2BZ3jBZ2LBZzRAAEcBZ1JAAD8AAAaAACEBZ_JBZ-HBZ9LBZ8RAAAOAAGQAACEAAB4AAA8BbCHBaDDAAFIBadLBaGNAAACBachBaXjBaKZAAAmBaQfBaNBAAFyBaPXAACcAABaBaWBBaTJAABmBaVRAABkAAAaAACkBabRBaaJAAAOAAA8AAGQAADOBbBhBawfBanjBaiRAABkBamJBalNAAF2AAAIAAFOBavJBaqBAAFyBasZAAAmBauXAACcAABaAAD8Ba8JBa7NBa0ZAAAmBa2RAAFiBa6XBa5BAABKAACkAAHUAAAIBbAjBa_RAABkAAFOAAD8AADOAAAGBdNHBcGNBbzlBbILAAACBbejBbLJAAECBbNRAAEcBbdhBbcDBbVXBbSfAADEBbUBAABKAAG0BbXZAAB8BbbBBbafAAB-AAGmAAC8AAAKAAGiBbyRBbhJAAEUBbxDBbkZAAB8BbqXBbnfAADEBbpBAABKAADoBbwBBbvfBbuhAAB-AAGiAAGmAAHgAAHeAAGQBcFDBcEhBb9fBb4XAAFMBb6ZAAB8Bb8BAAB-AAE4Bb_ZAAB8BcDBBcCXAABKAAGmAACkAAGiAAFUBdMhBczDBcefBcLXAAFMBcNZAAB8BcPBAAB-BcdLBcWRBcTjAAFSBcVJAAAOAAA8BccJBcbjBcalAAD8AAE4AAGQAAAaAAFCBcgZAAB8BcyXBcjBAABKBcxLBcqRBcnjAAFSBcpJAAAOAAA8BcwJBcvjBculAAD8AACkAAGQAAAaAACqAAGmBdLlBc8jBc3RAAEcBc7LBc6JAAD8AAAaAAFmBdKJBc_ZAACOBdFXBdELBdDRAAAOAAGQAAFmBdJLBdIRAAAOAAGQAAFmAAA8AAFUAAGiBdtlBdshBdfjBdYNBdTJAAECBdVLAAACBdXRAAEcAABIBdeLBdbJAAD8BddRAAEcAAAaAAAQBdrRBdmNBdjJAAEUBdlLAAACAACABdqLBdpJAAAOAAA8AAAQAAGQAAGiAAAGBkOlBgrLBdyNAAACBfEVBeTPBd2hAAEaBd8RBd5jAAEqBd7JAAFuAAA8BeODBd_HAAAkBeJBBeCfAAEsBeIJBeFXAAE0BeHZAAD2AABoAAFgBeNjBeMJAAD8AAFgAACKBeSjBeRJAAD8AAGsAACIBerjBeWRAAEqBeYJAAD8BeqhBepDBeifBedXAADEBefZAACOBehBAAB-AAAgBeoBBelXAADyBenZAACOAAGuAAGkAAAMAACWBevRBeuJAAFuAAA8BfDhBfCHBe7fBe6DBe1XAADEBe3ZAAB8Be5BAAB-AAAgAAAMBfBBBe-XAABKBfAZAACOAAEwAADwAACKAABkBgGhBgFHBfqfBfJXAADEBfLZAACOBfbJBfOjAAD8BfWDBfVRBfSPAADaBfUBAAB-AAAgAAGQBfaPBfZRAADaAAGQAAAMBfpRBfkBBffDAAB-BfjPBfijAABkAAA8AAAMBfoPBfnjAABkAAA8AAAgAAAaBf4JBftZAACOBf3BBfwXAABKBf2PBfzRAADaBf1jAAD8AAGQAAGmAAGaBgEBBf7ZAACOBf9XAABKBgDjBgCPBgBRAABkAAAaAAGmAAA8AAGaAAAeBgqDBghjBgYfBgLJAAD8BgXRBgQZBgPPAAEKAAGiBgSXAADEBgWBBgVPAABsAAGiAAGYAAAaBggBBgfHBgcZAAB8BgeXAABKAABoAAAeAAGaBgpRBgoHBgnPBgmJAAHCAAA8AAGiAAAeAAGQAAGcBitVBhwPBgvhAAEaBhXDBgyHAAAkBhEjBg7fBg2RAAEqBg6JBg5NAAECAAAQAAAOBhDNBg-RAAEqBhCBBhBJAAECAAAOAAB2AAAQBhOBBhNJBhIZAAD2BhKXAAE0BhMfAAEsAABoAACABhWJBhVfBhURBhTNAAAaAAAQAACKAAB2AACABhfjBheNBhbRAAEqBhdJAAECAAAOAACEBhvJBhuHBhjZAAD2BhpXBhmBAABKBhofAADEAAB-BhtRBhsNAAAaAACEAACIAAB4AACGBighBifDBh6fBh1XAADEBh3ZAACOBh5BAAB-AAAgBiIjBh9ZAACOBiDNBiAJAAECBiCRAAEqAAAOBiHBBiGXAADyAAGoAACqBiUBBiLXAADyBiNZAACOBiTJBiSNBiRRAAAaAAEwAAGoAAEyBieJBidHBiYZAAB8BicNBibRAAAaAADwAACqAAB2AADoAAAMBisNBinjBikJAAECBimRAAEqAAAOBirRBiqJAAAaAABmAABkAABiBkNHBjqhBjNfBiyXAADEBi0ZAACOBjCJBjBNBi4jAAECBi8PBi7RAADWAAGQBjABBi_DAAB-AAAMAAAgAACQBjIPBjHRBjGjAABkAAGSAAAOBjMBBjLDAAB-AAAMAAAgBjpBBjcJBjbNBjSjAAECBjUZAACOBjWXAABKBjaPBjZRAADWAAGQAAGmAACQBjojBjnRBjgPAABkBjmDBjjXAABKBjlZAAB8AAGmAAAMAAAOAAGSAAGaBkMDBkLNBj0JBjvjAAECBjzPBjyRAAD4AAGQAAGiBkCBBj3ZAAB8BkBjBj6XAABKBkAPBj_RBj-fAABsAABoAAAOAAGiAAGSBkKfBkJjBkGZAAB8BkIXAADEAAGYAAGSAAGaAACQAAGcAAAeBlsVBlrHBkkDBkTPAAAkBkjhBkcfBkXXAAFMBkZZAAB8BkbBAAB-AAAgBkeZAAB8BkiBBkhXAABKAAEuAACkAAEeBlqPBlphBlIjBkpZAAD2Bk5BBksfAAAsBkyLBkvJAAF8BkxXAABKAAHUBk4NBk1JAAF-Bk3RAABkAAAOAAAIBlBNBk8JAAF-Bk-RAABkBlALAAACAAAOBlHLBlEJAAF8BlGRAABkAAF6AAAIBlaBBlLZAAD2BlTLBlONAAACBlSRBlRJAAFuAAA8AAEcBlZJBlYRBlXNAAAaAAAIAAEcAAD8BloRBljJBleZAAD2BlgLAAFuBliNAAAaAAAIBlnLBlmNAAACAAA8AAD8AAEcAADOAAAMAAAGAAC-BunlBpeZBlxhAACOBnDDBmoPBl1FAABABl3TAAAmBmFHBl-BBl7fAAHYBl9XAABaAAAwBmAVAAAkBmEfBmDXAADEAADuAAGaBmRfBmMjBmJBAAHYBmLXAADEAABKBmOBAAHYBmQXAADEAABKBmnBBmejBmVRAAEKBmZJBmYXAABaAAAwBmdLBmcXAABaAAAwAAAOBmmRBmjJBmiXAABaAAAwBmlXAABaAAAwAACKAAB2Bm2fBmrBAAHYBmtXAADEBmvFAABABm1TBm0HBmzVAAA2AAGiAABKAAHoBm6BBm5XAABaAAAwBm8FAABABnCTBnBHBnAVAAA2AAGiAAB2AAGCBnjPBnSXBnHfAADEBnRBBnQHBnLFAABSBnNTAAAmBnPVAAAiAAGcAAB4AAB-BniHBnZFBnYfBnXBAACkAACUAAAwBnhBBncTAAAmBngVBnffAAEQAAAwAAGcAACUAAB4BpdHBoaFBnxjBnsfBnpBAACkBnrXAADEAACUBnwBBnvXAABSAAAwAAB-BoFBBoEVBn1XAABSBn_NBn4LAAAQBn-RBn7JAAAaBn9TAAAeAABmAABkBoDJBoCfAACkAAAwAAA8AAGiBoZRBoQJBoPVBoKLAABIBoMNAAAaBoOTAAAeAABiAAGiBoYNBoTLAAAQBoXTBoWVAAAeAAGiAABmAAA8AABkBpcTBo5LBowjBolXBogfAADEBokBBojVAAAuAAGiAAB-BovBBooJAAD8BoqRAAEcBouNBotVAACQAAGiAACWAACUBo4RBo3VBo0NAACQBo2JAAAOAAA8AAGiAABkBpLjBpKNBo9RAAEcBpJJBpEXBpBBAAEEBpDfAADEAAB-BpIBBpHfAACYAAAwAACUAAAKAACEBpbJBpaVBpVBBpQXAAAuBpUNBpTRAAAaAABkAACEBpZXBpYfAADEAAB-AACUAAGiAACGAAAMAAB4BumhBrtDBqUPBpjFAADOBplTAAEeBp5HBpyfBppBAAB-BprVAAAkBpvLBpuXAADEAADuBpxXAADEAADuBp0VAAAkBp4BBp3XAADyAAAwAAGaBqPBBqAjBp9fAAB-Bp_XAADyAAAwBqORBqHJBqEXAADyBqGfAAB-AAAwBqNLBqKXAADyBqMfAAB-AAAwAACAAACKBqTfBqSXAADEAABKAAB2BrEXBqXFAADOBqZBAADyBqbfAADEBrDTBqwLBqnjBqgJAAD8BqiRAAEcBqmNBqlHAAD6AAB2AAA6BqvRBqqJAAAOBquNBqtHAAD6AAB2AAA8AAA-Bq6RBqzjAAEcBq5JBq4NBq3VAAAaAAD2AACqAADoBrCJBrBHBrAjBq_NAACoAACqAAA-AAB2AACsAAHmBrsfBrHFAADOBrJBAAB-BrrHBrcLBrbVBrONAAD6BrUjBrRJAAD8BrTRAACeAAA6BraJBrZRBrYTAAAOAAAgAAA-AAA8AAD2BrqVBrlJBrkNBrhRAAAaBrjjAACoAAA-AAC6BrpRBrojAACeAADkAAC8AAD2AABKAAAwBs1PBsAfBrxTAAEeBr3FBr0BAACkBr2XAADEAABaBr_HBr-VBr7BAAAsBr9XAADEAABaAADqAAB8Bs0BBsdjBsETAAEeBsIFBsHXAABSAAAwBscHBsTLBsMJAAD8BsORAABkBsSNBsRXAAEGAAAwAAFkBsbNBsYJBsXVAAF-AADqBsaRAABkAAAOAAAqAAB8BszXBsgFAABSBsiTAAEeBsyRBsrLBsqHBsnJAADaBspNAAEGAAA8AAB8BsxJBswNBsvVAAAaAADqAAAqAADmAAE8AAAwAABcBulHBtUFBtPfBs-jBs7BAACkBs9XAADEAABaBtABAACkBtORBtNVBtETAAAeBtKLBtHJAABIBtJNAAAQAAA8BtMXAADEAABaAAD2AAA-BtTXBtSBAABSAABcAAAwBukTBt9jBtkXBtZfAADEBtfLBteBBtdVAAAuAAD2AABcBtjBBtiVAAAuAAD2AABcBtwLBtvfBtoJAAD8BtqRAAEcBtuNBttBAAEIAABaAAA6AAAwBt8BBt7VBt0RAAEcBt6JBt5NBt4fAACYAAAwAAAqAAAKAAD2AABaBuPXBuGLBuFVBuCBAAAuBuEfAADEAABcAAD2BuOJBuNVBuKBAAAuBuMfAADEAABcAAD2AADmBujfBuaLBuZRBuUJAAAOBuYNBuXBAAEIAABaAAA8AAA-BuiJBuhNBugRBufVAAAaAAD2AAA-AAAqAADmAAAwAAAMAAB8AAAyB2vFByyTBv7PBusDAAAMBuuZAAAmBv6HBvVBBvENBuzVAAAeBvDhBu2fAAGCBu4LAAAQBu-RBu7JAAFgBu9XAABSAAAwBvCjBvBJAAGGAAFOAAEqAAAyBvULBvHVAAAeBvPjBvMfBvLhAAGCAAAyBvOXAABSAAAwBvTJBvSRAAAOAAEqAAA8AAAEBv5hBvoNBvZVAAAeBvhjBvcJAAGGBvgXBvffAACcAABcAABaBvnRBvkJAAFgBvmLAAAQAAD8AAEqBvwjBvvLBvuXBvtfAACcAABcAABaAAAEBv4JBv3LBv0VAAAeBv2RAAAOAAEqAAAEAAA8AAAyAAB8Bx1VBv-HAAAeBw2NBwdDBwCZAABABwchBwRjBwGJAAHGBwMBBwJXAABSBwLfAAB-AAAwBwQXBwPfAAB6AAB2AABKBwXXBwUBAABSBwWfAAB6AAB2BwbfBwaBAAB-AABKAAAwAAAyBwtBBwshBwrZBwmjBwjXAABSBwlfAABgAAAwBwoXAABSBwqfAABgAAAwAAB8AAB4Bw1hBw0ZBwzXBwyfAABoAAB2AABKAAB8AAB4BxwhBxTjBxSLBxFZBxABBw9XAABSBw_fAABgAAAwBxEXBxDfAABoAAB2AABKBxRDBxMXBxJBAABSBxLfAAB6AAB2BxQBBxPfAAB-AAAwAABKAAB8AAAEBxvJBxiBBxdZBxYDAABABxcLBxbRAAAOAAFKAAAEBxhLBxgRAAAOAAA-AAAEBxufBxpDBxoLBxnXAAB6AABKAAAEBxtLBxsRAAAOAAFKAAAEAAB2AAA8Bx0DBxzZAABAAAAyAAB4ByxhByUjByTZBx6DAABAByOfBx9RAABCByFJByALAABOByENByDHAAHKAAAkAAAEByNNByIBAABgByMHByLLAAAQAAFOAAAkAAAaBySBByRXAABSAAAwAAEsAAD2BywRByrNByqZByZDAABAByhfBygHBydLAAAQByfJAAFgAAD8AAAkBypBByoHBylLAAAQBynJAAFgAAD8AAAkAAEsAAD2ByvJByuLAAAOAAAEAAA8AAEqAAEaB2uVB0xNB0YHBzRPBy4ZAABeBzQhBy7DAAAkBzLBBy-fAAAsBzALAAAQBzGJBzDRAAAaBzFXAABSAAAwBzKRBzJXAABSAAAwAAAOBzPXBzOfAABYAABcAABaAAAyB0XhB0QjBznJBzefBzXXAAHOBzZDAACoBzbBAACYBzdZAAHKAABaBzgZAAHKBziDAACoBzmBBzlXAABSAAAwAABcB0FfBzyXBzrDAAB6BztBAABSBzvRAAESBzxLAAAQAAAOBz4DBz1RAACeBz3LAAAQAAAOBz-BBz7RAAA4Bz9LAAAQAAAOB0ALAAAQB0ERB0DZAAEWAABaAAAOB0PXB0IBAABSB0ODB0LLAAAQB0NRAACeAAAOAAHIAAAwB0SLAAAQB0WJB0VRAAAaAAEcAAD8AAEeB0shB0jBB0gfB0dDAAB-B0fZAABgAAB8B0iXAABSAAAwB0rXB0qfB0nZAABoB0pDAAB6AAB8AAB2AABKB0wDB0vZAABAAAAyAAB4B2tLB14JB1NZB02DAABAB1IhB05jAABOB1HRB1ABB09XAABSB0_fAABgAAAwB1CHAABIB1GfB1FXAABoAABKAAB2AAEcB1MHB1LPAABeAAEeAAB4B13hB1gDB1RjAACGB1fRB1UHAABIB1aBB1XfAAB-B1ZXAABSAAAwB1eXB1dfAAB6AAB2AABKAAEcB1sBB1rHB1kRAABIB1qjB1nfAADoB1pXAABSAAAwAAEcAAB8B12fB11HB1wRAABIB10jB1zXAABMAABaAAEcAAB8AABcAAAyB2sRB2rjB2ihB2PHB2GfB1_XAAESB2BBAAA4B2DDAACeB2FZAAEWAABaB2IZAAEWB2KDAACeB2OBB2NXAABSAAAwAABcB2ZBB2SXAABSB2YfB2VDAAB-B2XZAABgAAB8AAAwB2hXB2gfB2dZAABoB2fDAAB6AAB8AAB2AABKB2qZB2lDAABAB2pHB2oPAABeAAEeAAB4AAAyAAA8AAEUAAAEAAAoB7pHB5yVB5HDB3-NB3bBB3ATB23XAAAuB25ZAAA2B2_fB28PAAAkB2-hAAB-AAAyAAAwB3CPAAAkB3ahB3PjB3GfAAB-B3OXB3JJAACoB3LLAAEGB3NRAACeAAAOAAAwB3XXB3SLAAEGB3WJB3VRAAAaAAEcAAD8B3ZfAAB-AAAwAAEeB3nTB3eLAACQB3mXB3lfB3iZAAA2B3khAACmAAAyAACkAAC4B3pPAAAkB39hB38fB37XB30jB3vJAACoB3xLAAG4B3zRAACeAAAOB32LAAG4B36JB35RAAAaAAEcAAD8AAC4AACkAAEeB5GLB4hTB4CZAAA2B4SXB4RhB4KjB4HBAAAuB4JfAACmAACkB4QJB4NBAAAuB4PfAACmAACkAAA8AAAyB4gfB4ZJB4YBB4XhAAB-AAAyAAC4B4fjB4ehB4dBAAB-AAC4AAAyAAA8AAAwB49JB4wBB4thB4mfAAB-B4sXB4pjAACyB4rRAAGeAAEcAAAwB4vPAAAkAAEeB4yPAAAkB48fB47hB46XB43jAABMB45RAAGgAAEcAAC4AAEeAACkB5FRB5EjB5BhAACeB5DPAAAkAAEeAAA8AAEUAAAEB5xZB5whB5rBB5QTB5NXAAAuB5PfAACCAAAwB5YNB5XPB5UXAAAiB5WfAAAsAAAwAAAMB5kJB5jLB5iPB5dRAADMB5fXAAAiB5hfAAAsAAAwAAAMAAAEB5qRB5pjB5oPAABkAAAMAAA8AAEUB5vfB5uXAABoAAC4AACkAADOAAEYB7oTB6tPB6QLB53ZAAAmB6PDB6IjB6HhB6ABB59fAAB-B5_XAACwAAAwB6CJAABmB6GXB6FfAACcAACkAAC4AAAyB6KNAAAcB6OJB6NRAAAOAAEqAAA8AAEYB6sNB6jjB6UZAAAmB6iDB6hhB6cBB6ZRAABkB6bJAACoAAFOB6eRAABkB6gJAACoAAFOAAAyAAEYB6rJB6qRB6nDAAD4B6pZAAAmAAEYAAEqAAD8AAAEB7nDB7mhB7FjB7EZB63BB60XAABaB62fAAB-AAAwB69LB68XB67fAABoAACkAAC4B7DNB7CfB7BXAABoAAC4AACkAAAEAAD2B7lRB7ULB7PXB7MNB7LZAAEAAAD2B7OJAAAOAAA8B7TfB7SBAAB-AAC4AAAwB7kNB7dBB7cZB7ZXAABaB7bfAAB-AAAwAAD2B7jXB7ifB7hZAABoAAD2AACkAAC4AAAEAAEqAAEaAAFUAAAoAAAGCTiFCIDTCBELB-HHB7wVAAAeB8yPB7zNAAAQB8jjB76hB73RAABkB75JAABmAAAaB8KlB79dAABGB7_RAAEcB8DfB8CJAAD8AAAaB8FDAAAMB8JBB8IJAAD8AAAaAAB-B8iZB8XXB8OBAAAgB8QDAAAMB8WfB8TJAAEyB8VRAAEwAAAaAAB-B8ZDAAAMB8hBB8gfB8dJAADoB8fRAADwAAAaAADEAADyAACOB8tdB8mlAABGB8oZAAEoB8sRB8rJAAAOAAA8AAGQB8xJB8wRAAAOAAGQAAA8B9IdB81lAABGB9HZB84DAAB8B9ABB8_hB88XAABKB8-fAAF4AADEAAGiB9GhB9FfB9EXAABoAAHcAAHaAAGiAAEgB-GZB-FhB9-jB9dDB9OJAACGB9UfB9RRAACIB9TNAAAQAAAaB9WlAADOB9cXB9ZRAACIB9bNAAAQAAAaAAAwB9xBB9kJB9hfAADoB9jXAAG-AAAwB9qfB9nRAADwB9pNAAAQAAAaB9wXB9tRAAHAB9vNAAAQAAAaAAAwB99XB96lB91JAAD8B93NAAAQB95RAAEcAAAaB98fAABoAAEsAAE0B-ERB-BNAAAQB-DJAAAOAAA8AAGQAAGiAAD2CABDB-KPAAAMB_gZB-hdB-OlAAEYB-YBB-RVAADqB-XhB-UXAABaB-WfAAB-AADEAAGiB-aVAADqB-gfB-fhB-eXAABoAAD0AAGiAAB2B_HXB-uhB-pjB-mfAABoB-oBAABaAAB2B-rfAABoB-tBAABaAAB2B_GVB-7JB-2fB-zjAAFAB-1RAAAOAABkB-4RAAAOB-6BAABaAAB2B-9NAACQB_FRB_EjB_BfAAE6B_DBAABaAAB2AAA8AACWAAGiB_fBB_efB_LhAAB-B_VjB_OJAADoB_QRAADwB_UNB_TVAACQAAGiAACWB_dVB_YNAACQB_cJB_bRAAAOAABkAAA8AAGiAAAwAABKCAAVB_7hB_klAADOB_0jB_nJAACGB_tBB_qRAACIB_sNAACQAAHiB_zXB_wNAACQB_yRAACIAAHiAAD0B_2NAACQB_6JB_5RAAAOAAEKAAA8B__dB_-lAAAoAACOAAAyAAEgCAxBCAwZCANPCAMhCAHXAAAgCAJfAAGCCALlAAEeAADEAAB4CAvVCAQNAACQCAqjCAbRCAUlAAEcCAWfAADwCAaXCAZhAAHAAAB4AADECApJCAefAADoCAkXCAhdAADuCAjhAAG-AAB4CAodCAnlAAAoAADEAAAwAAD4CAuJCAtRAAAOAAFKAAA8AAAkAAGACBDZCBChCA7PCA2lAAEeCA6XCA5fAABoAAB2AAD0CBBVCBAXCA_fAABoAAB2AAD0AAAkAAB4AAGACDqlCBbdCBIHAABGCBQDCBLPAAAMCBNVAAAoCBPZAAEYAAEgCBSVAAAoCBaPCBXBCBWhAAEeAAB4CBZhAAEeAAB4AAAkCCLPCBeDAAAMCCIHCBzjCByNCBjhAAEeCBlRAAEcCBrfCBoJAAHSCBqVAAAeAAAWCBxBCBuVAAAeCBwJAAHSAAAWAAB-AAACCCHJCCGNCB3hAAEeCCFZCCAXCB7BAAAgCB9RAAFgCB_VAAAeAAGQCCCRAAFgCCEVAAAeAAGQAAAyAAACAABUCCKhAAEeAAB4CDHVCCOHAAAeCCgDCCfNCCShAADOCCeZCCZBCCWfAACkCCYXAABaAAAwCCdXCCcfAAHUAAB2AABKAAAyAAACCDGZCDFNCC4BCCtRCCmfAACkCCsXCCpjAAEcCCrJAAAaAABUAAAwCC3hCCwfAACkCC2JCC1XCC0jAAHEAAFKAAAwAAHCAAB4CDEXCC_RCC-fCC9hAABoAAB4AAB2CDDhCDCfAABoAAB2AAB4AABKAAACAAB8CDpZCDcRCDLjAAEcCDbNCDahCDPDAADOCDVXCDUHCDTJAAFgAABUAAAkCDZBCDYfAACkAAAwAAE0AAGiAAACCDoJCDhDCDghAADOAAGiCDnHCDmjCDlNAAHSAAACAAGQAAAkAAAWAAD2CICNCGPJCEkHCDvVAAAeCEHPCDyRAAFgCEGjCD1hAAGGCEFZCD-XCD5BAAAgCD7DAAAMCD9fAAGOAAB-CEADAAAMCEEBCEDfAACYAADEAADyAACOAAGQCEjZCEihCEPDCEMjAACoCEORAAFgAAGQCEZfCESXAABoCEYBCEVRAAFgCEXjAACYAAGQAAHcCEhBCEgXCEdRAAFgCEfjAADKAAGQAADEAAHaAAGiAAEgCFmDCFbZCE8BCEpXAABaCE7fCE2VCEtjAAFcCEvdAADqCExPAAAMCEzRAAAaCE1hAAB-AABkCE4PAAAMCE6hAAB-AAGiAADECFaXCFLVCFKfCFBjAAFeCFDdAADqCFFPAAAMCFHRAAAaCFJhAABoAABkAAB2CFZfCFSRCFPPAAAMCFRhAABoAAGiCFYjCFVPAAAMCFXhAABoAAGiAAGQAAB2AAD0CFlhCFePAAAMCFkVCFhjAAHGCFjRAAAaAAEKAAEgAACOCGOZCGHBCF-VCFzXCFyhCFtjAAHECFvPAAAgCFxRAAAaAAFKAAB4CF9fCF8hCF3PAAGCCF5RAAAaCF7jAAFcAAFKAAB4AADECGGPCGBXAAAgCGFfCGEhAAGCAAB4AADEAAAkCGNXCGMfCGLhAABoAAB4AAB2AAD0AAGACIBjCHcVCGTHAAAeCHBDCGsBCGhhCGYfAAB-CGgXCGbZAABaCGdPAAAMCGfRAACIAADMAADECGrZCGkPAAAMCGqRCGnXAABaCGpfAADwAADEAADSAACOCHAXCG5ZCGwPAAAMCG0RCGzfAAE6AAB2CG4hCG3fAABoAAB2AADSCG_hCG8PAAAMCG-RAACIAADMAACOAAD0CHbZCHahCHPXCHMBCHHPAAAgCHJRAAHACHLdAADuAAHCCHOfAABoAAB2CHZBCHYfCHTPAAGCCHVRAADwCHXdAADsAAHCAADEAAD0AAB4AAGACIARCHvPCHghAABkCHuZCHjDAAAMCHpXCHmBAAAgCHofAAEwAAB-CHtBCHsfAADwAADEAADyAACOCH_ZCH-hCHzDAACICH5BCH2XAAHACH4fAADwAADECH9XCH8fAABoAAHaAAHcAAGiAAEgAAAWAABUAAAICThVCP-PCMRNCJiHCJbjCIcJCILlAAHSCINhAAF-CIbZCIQDAAAkCIWXCITBAAAiCIVfAAGMAAB-CIaBCIZfAACYAADEAADyAACOCIeDAAAkCI0dCIhlAABGCIrBCIkXAABKCIqfCInhAAAsCIpZAAD2AACOAADECItZAAD2CIzhCIwLAAAQCIyRAABkAAAOAACOCJKBCI_fCI4hAAAsCI-ZCI7LAAAQCI9RAAA4AAAOAAAyCJJXCJCZAAAiCJIhCJFRAABkCJHLAAAQAAAOAAAyAAAwCJQhCJNRAABkCJPLAAAQAAAOCJaXCJZZCJULAAAQCJYRCJXfAAEwAAB-AAAOAAAyAACUCJdLAAAQCJhJCJgRAAAaAABEAABUCLeDCKllCJ8dCJnLAAAECJtRCJqJAAAaCJsjAAEqAABUCJ7jCJ4BCJxfAACkCJzZAAD2CJ1hAADOCJ3JAAECAAAOCJ6JAAECAAAOAABECKUBCJ_fAACkCKJRCKCJAAAaCKEhAADOCKIXCKHZAABaAAAyAAAwCKTjCKMLAAFmCKOhAADOCKSXCKRZAABaAAAyAAAwAABECKkXCKdjCKYhAADOCKcZCKbfAAHUAAB2AAAyCKjRCKgJAAAaCKiLAAFmAABUAABEAABKCLXjCLABCKzfCKqJAAHWCKshAAB-CKyZCKvLAAFmCKxRAABsAAAOAACOCK_XCK2ZAABaCK-hCK5JAAF-CK7LAAFmCK9RAABkAAAOAACOAADECLWXCLNZCLGJCLFfAAGMAAB2CLILAAFmCLMRCLLfAAEwAAB2AAAOCLVhCLQJAAF-CLSLAAFmCLURAABkAAAOAACOAAD0CLdRCLaLAAFmCLcJAAAaAABUAABECMQZCLhdAAD2CL7XCL6hCLvjCLmJAAF-CLofAABoCLuBCLrLAAFCCLtRAABkAAAOAAB2CL5RCLyJAAAaCL4LCL1BAAFCCL3fAABoAAB2AABUAABEAAB4CMPBCMOfCMNhCMGRCMBJAAAaCMDLAAGyCMFjAABkAABUCMMjCMJJAAF-CMLLAAGyAAAOAABEAAB4AAAwAABKAAGACODlCNQdCMVHAABGCNNDCMyBCMljCMaRAAEqCMcfAACkCMeZAAD2CMghAADOCMkJCMjLAAD8AAGqAAG6CMnZAAD2CMphAADOCMxRCMwJCMtfAACkCMvLAAAKAAGqAAA8AABCCNAjCM1RAAEqCM_LCM4hAADOCM6ZAAD2CM-XCM9JAAD8AAG6AAD0AAGqCNMJCNDZAAD2CNFhAADOCNLXCNKRCNJLAAAKAAGqAABCAAD0AAA8CNPhAAEaAAB4CNejCNdLCNaRCNVHAAHQCNXDAAGUCNZhAABkAAB4CNcJAAD8AAFiAAACCOCJCNlHCNkLCNjRAABIAABEAAACCNzDCNsBCNrLCNqRAAAKAABEAAACCNyXCNxLCNwRAAAKAABEAAACAABKCOBZCN8XCN7LCN6RCN5hAADaAAB4AABEAAACCOABCN_fAACkAAAwAABKAAB8AAA8CP9LCPMRCObHCOIJAABICOajCOLhAABkCOZZCOODAAAkCOUXCORBAAAiCOTfAAEwAAB-COYBCOXfAAA4AADEAADyAACOAAA8CPDZCOyXCOnJCOgBAAC8COmfCOjDAAAKCOlhAABoAAB4AAB2COxjCOqfAAEwCOwBCOtDAABaCOvhAABkAAB4AAB2AAA8CPCBCPBfCO6JCO3DAAAKCO5hAAGwAAB4CPAjCO9DAABsCO_hAABkAAB4AAA8AADEAAD0CPLDCPKhCPHJAAAKCPJjAABkAAA8AACOAAGACP8JCP7jCPiHCPRhAAGICPhZCPaXCPVBAAAiCPXDAAAkCPZfAAGKAAB-CPcDAAAkCPgBCPffAADoAADEAADyAACOCP2ZCPxXCPqBCPnDAABaCPphAAG-AAB4CPwfCPtDAAFACPvhAABoAAB4AAB2CP1BCP0fAADoAADEAAD0CP6DCP5hAACGAACOAAGAAABEAAF6AAAICTghCRnDCQClAADOCQ8NCQnjCQaHCQHJAACoCQZZCQQXCQLBAABaCQNLAAAQCQPRAACeAAAOCQYfCQTBAAB-CQVLAAAQCQXRAACeAAAOAADEAAAmCQiXCQhZCQeBAABaCQgfAABoAAB2AAAmCQmBCQlfAAB-AADEAAD0CQ7RCQ6ZCQ3LCQsHAAAQCQyXCQvBAABaCQxfAABoAAB2CQ2BCQ1fAAB-AADEAAD0CQ5JAAAaAABUAAAmAABECRmLCRhRCRUfCRJjCRCHAACeCREBAAB-CRIXCRHZAABoAAAmAAD0CRTZCRMBAAB-CRQHCRPJAABIAAA8CRSXAABoAAD0AAAmCRgXCRbHCRYjAACeCRaJAABIAAA8CRfBCReZAABaAAAmAAB2AADECRlJCRkjAACGAABEAAF6AAAICTfHCSmNCSfjCSAlCRtJAAHSCRvdAABGCR3BCRyfAACkCR0RAAHQCR2LAAAQAAAOCR_ZCR-XCR7LAAAQCR9RAAHQAAAOAACwAAAmCSYBCSNfCSEJAACYCSMZCSHXAABoCSJLAAAQCSLRAAA4AAAOAAAmCSXXCSQLAAAQCSWZCSTJAADKCSVRAADAAAAOAAAmAADECSefCSdXCScZAABoAAAmAACwAAHICSlRCSiLAAAQCSkJAAAaAABUAABECTeLCTFRCSulCSrjAAHQCStJAABIAAA8CS6fCSxJAABICS5ZCS4jCS1BAAA4CS3XAABoAACwAAA8AAAmCTEXCTDBCS-JAABICTCjCTBZAADAAAAmAAA8AAHIAADECTdJCTcjCTRBCTKfAADoCTOXCTNZAAG-AAAmCTQlAAD8AADECTbZCTaXCTVdAAEiCTXfAABoCTZlAAD8AAHIAACwAAAmAABEAAG6AAGqAAGWAAH2AAAUCgWHCb_DCYqVCTnPAAAkCXDhCVQfCULNCT6jCTtBAAB-CT5XCTwJAACoCTyZAABoCT0RAACeCT4LCT3TAACQAAAmAADMAABSCT8BAAB-CUKXCT_ZAABoCUJTCUCLAACQCUIJCUFRAAAaCUHdAAF0AAA-AABUAAAmAABSCUldCUOZAAB8CUaRCURjAACeCUZLCUUBAAB-CUYTCUXJAAAOAAA8AAAmAAGqCUkJCUjTCUiLCUfBAAB-CUhXAAF0AABSAAGqAAAmAAHiCVPLCU0RCUpjAACeCUrBAAB-CUzXCUyJCUvTAAAOCUxZAABoAAAmAAA8AABSCVGJCU_jCU4BAAB-CU-XCU7TAACgCU9ZAABoAAAmAABSCVFZCVCBAAB-CVEXAABoAABSAAA-CVOTCVNZCVKBAAB-CVMXAABoAABSAAA6AAFiAAACCXCBCWLNCVqjCVVJAACoCVfXCVYZAABaCVaRAACeCVeLCVdTAACQAAAmAADMCVplCVodCVjLAAAECVlRAACeCVnTAAAoAAAOAAAwAADECV4XCVtZAABaCV3TCVwLAACQCV2JCVzRAAAaCV1dAABKAAA-AABUAAAmCWCTCV7LAACQCWBJCWAdCV_lAAAoAADEAAAwAABMCWKRCWFJAAAaCWJLCWIlAAD6AADEAABMAABECWjdCWOZAAB8CWYRCWRjAACeCWXLCWWTCWVJAAAOAAA8AAAmAAGqCWiJCWhTCWclAAAoCWgLCWfXAABKAADEAAAIAAAmAAHiCXBLCW2JCWtjCWoTAACgCWsXCWrZAABaAAAmAAAwCW1XCWwZAABaCW0RCWzTAAAOAAAmAAA-AAAwCW6RCW5jAACeAAA8CXATCW_ZCW-XAABaAAAwAAA6AAFiAAACAADCCYpTCX2LCXLdCXIlAAAoCXKZAAB8AACOCX1ZCXiBCXPNAACQCXZJCXWjCXTfAAA0CXVXAABaAAAwCXYRAAAOAABkCXhjCXgRCXdXAABaCXffAAA4AAAwAACWAAA8CX0fCXrJCXmRAAAOCXqXCXpjAADUAABkAABSCXtNAACQCXzRCXyjCXxXAADQAABSAAA8AACWAADCAAAyCYoNCYTJCX-dCX7lAAAoCX9ZAAB8AACOCYSZCYJBCYCRAAAaCYEXAABaCYIfCYHjAACYAABkAAAwCYRXCYQfCYNRAAAaCYPjAADYAABkAADCAABSAAAyCYnjCYmRCYXlAAEcCYfBCYeZCYbXAABaCYdfAAA4AADEAACOCYlfCYkZCYjXAADQAABSAACOAACkAADSAABUAAGqAAH2Cb-TCaLLCZ6PCYvNAAAcCZljCZKBCY5fCY0hAAB-CY2JAAB0CY4RAABsAAAaCY_hCY8JAABmCY-RAABkAAAaCZFXCZCZAABaCZEdAABKAAAyCZJZCZIdAAB8AAAwAABoCZUlCZNhAAEeCZTfCZQJAAD8CZSRAAEcAAAaAADCCZkfCZjXCZcZCZZJAAEyCZbRAAEwAAAaCZihCZfJAABmCZhRAABkAAAaAACOAABSAACkCZ1dCZuBCZpXAABKCZtJCZsRAAAOAAGQAAA8CZ0fCZzJCZyRAAAOAAGQAAA8AADCCZ5JCZ4RAAAOAAGQAAA8CaKZCaJhCaEBCZ_fAAB-CaBXAABaCaDdAAB8AAAwCaIfCaHXAABoAABSAADCAAGiAAEgCbLJCbKNCarZCaeBCaRdAAB8CaTXAABaCadfCaWhAAB-CacPCaZRAAD4CabjAACYAAGQAAGiAAAwCaqfCapXCaijAADYCakhAABoCaoPCanRAAD4AAGQAAGiAABSAADCCbJPCayhCavRAAD4CaxjAACoAAGQCa-fCa1RAAD4Ca9jCa4BAACYCa8dCa7XAAFGAABSAAAyAAGQCbIBCbHdCbGlCbDRAAD4CbFXAABKAABoAACOAAAyAABgAAEgAAGqCb9RCb8jCbpBCbcPCbRlAAEcCbbNCbUfAABsCbaXCbXZAABaCbZhAABkAACOAADEAAAICboZCbfdAAB8CbnNCbmhCbjXAABaCblfAAB-AAAwAAGiAAACAAEgCbrlAAEcCb7fCb6NCb1ZCb0XCbxhAABoCbzPAAEwAAGiAABSCb5PCb4hAABkAACOAAEgAAAIAACkAABUAAAWAAAUCgVhCeMPCdnBCcmVCclZCcGdAAD2CcMNCcJfAAAsCcLXAAAiAAAwCckLCcdjCcQRAABkCcWTCcTXAAAiCcVfAAAsAAAwCccJCcZXAAAiCcbfAAAsAAAwAAFiCcjJCcgXAAAiCcifAAAsAAAwAAA8AAACAABACdmTCdJLCcqlAAEeCdIZCc5XCcuNAAFqCc0jCcxJAABmCczRAABkAAAaCc4JCc3RAAAOAAGQAAA8CdHfCc8NAAFsCdCjCc_JAABmCdBRAABkAAAaCdGJCdFRAAAOAAGQAAA8AADEAABACdlNCdgJCdVRCdOlAAEeCdUZCdRXAAEMCdTfAAFoAADEAABACdfjCdeZCdZXAADKCdbfAACYCddlAAEeAADEAABAAAGQCdkjCdjRAABkAAAWAABUAAGqAAAUCeLfCeKZCdtTCdsXAABoAABSCeJVCd8NCd1jCdyJAAF-Cd0XAABoAABSCd7RCd4JAAAaCd6XAABoAABSAABECd-dAAD2CeILCeDRCeCXAABoAABSCeHJCeGXAABoAABSAAFiAAACAAAUAABAAADCCfeVCfdZCfYBCfHjCesNCebfCeUJAACYCeWRAAA4CeaLCeZTAACQAAAMAAAKCelXCeeJAADKCegRAADACekLCejTAACQAAAMAAAKCerlCeqdCepTAAAoAAAMAAAwAADECfGLCfFTCe2RCexXAADACezfAAA4Ce1lAAEcAADECe-dCe5XAABKCe7fAAF4Ce9lAAAoAADECfEJCfBXAADGCfDfAAA0AAAwAADIAAAMAAGqCfXRCfQNCfLJAAAaCfPLCfOTAACQAAAMAABUCfWLCfVJCfUTAAAOAAAMAAA8AAGqAAH0CfcfCfbXAABoAABSAADCAABACgUZCgTTCgOBCfzLCfydCfxlCfmNAAAECfsRCfpJAAAOCfrjAAEcAAA8CfwjCfvJAAD8AAAaAAGQAAFUAAHwCgNNCgEjCf9JCf8dCf5XAABKCf7lAAECAAFUAAHwCgDRCgCdCgBlAAEcAAFUAAHwAAAKCgMRCgLJCgKdCgJlAAEUAAFUAAHwAABUAAGQAAFmCgSfCgRXAABoAABSAADCAAAMAABAAACMAAHM"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0663
