module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1984, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 258, 260, 264, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [130], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [129], [513], [258], [132], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15372, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1315852, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795660, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575948, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1836044, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6156, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12374, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275616, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨276373, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795808, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨796565, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20492, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532566, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨535702, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540822, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540684, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541589, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨6202, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2621452, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621600, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6294, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795706, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263690, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25098, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3594, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105866, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14528, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542314, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2623082, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16906, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3014752, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1085445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨16016, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21136, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540730, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621498, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263258, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3162, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1363, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2101904, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1315472, ⟨[(2,6), (3,6), (1,8), (4,8), (1,9), (2,9), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12880, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053264, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨543840, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100618, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨114954, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105536, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327690, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99786, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196810, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162698, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106954, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052876, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨172, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨16649, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98457, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162832, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨12492, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4357, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨533040, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨532998, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1065552, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102826, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨541232, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨601098, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557061, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4521, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨589994, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨594179, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297525, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165429, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨5324, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨532741, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2623749, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨98357, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨15625, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198144, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1122816, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275721, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨568329, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨828425, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129929, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115209, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162748, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16956, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2163465, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327740, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327824, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328457, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨17040, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨921, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15763, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196710, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114214, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163941, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081445, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨568467, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655456, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197477, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114981, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4403, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1114314, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164041, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081545, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557107, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨655564, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573068, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197577, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115081, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101260, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201420, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201312, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052758, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20640, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102917, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2106022, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133210, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17062, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393306, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8806, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17600, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2167296, ⟨[(2,6), (4,6), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590597, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2130085, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115365, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107109, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101029, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99941, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163621, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16805, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8549, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2469, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295077, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328613, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8906, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2570, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532684, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨592396, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1738, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591564, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107209, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100873, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8649, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2313, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100041, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1481, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591456, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨23648, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨405664, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103081, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1608851, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨698515, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1738899, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨828563, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10348, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2620, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3180, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1056147, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨145811, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1186195, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275859, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332300, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2655120, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2622357, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2106000, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263589, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154192, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197891, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8531, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329987, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2451, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327846, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162854, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16787, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100774, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565913, ⟨[(2,6), (3,6), (0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨561817, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨165529, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨557225, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨917664, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨561667, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨166403, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297475, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨172547, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2726, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532905, ⟨[(2,6), (3,6), (0,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨786592, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨535712, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨558432, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨172288, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1082214, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164710, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130854, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295846, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082314, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133712, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330037, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨791050, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100668, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1606480, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4778, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨197941, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541190, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130832, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295824, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557830, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨113721, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621590, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2624006, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨164810, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2654986, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295690, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101513, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99686, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106854, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115110, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115004, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559372, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328784, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134021, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2130698, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118214, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1118256, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨198041, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133734, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨601232, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081427, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130067, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295059, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163923, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295740, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130748, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨596112, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "ByGPA3pNAYGJAMzTAHIHAAHDAAA6AC_hABYZAALLAACmAAxFAAOVAADGAAQbAAB2AAgfAATBAACiAAVXAAAUAAXpAAB4AAZrAAByAAbdAAAkAAdjAACYAAflAAD6AACSAAinAAD-AAkjAACYAAwRAAnpAAB4AAprAAByAArdAAAkAAtXAAAUAAvlAAD6AACSAADQAAzbAAB2ABHRAA2fAABYAA4BAAECAA6VAADGAA8pAAB4AA-XAABgABArAAByABCdAABeABEjAACYABGlAAD6AACSABJVAADGABVfABMBAACiABOXAABgABQpAAB4ABSrAAByABUnAAD-AADSABXjAACYAADQABoBABbRAAECABdfAACiABnnABgLAABwABiVAADGABkbAAC6ABmjAACYAADQAACsACUnABrLAABwABtVAADGABvbAAC6ACNFAByjAACYACARAB1fAABYAB3dAAAuAB5XAABgAB7lAAD6AB9pAADsAB_rAAA8AACSACCdAAAuACEXAABgACGlAAD6ACMfACJpAADsACLrAAA8AACSAACOACTRACQfAABYACSpAADsAABaAACqACWVAADGACqfACZRAABYACbbAAC6ACpFACeXAABgACgdAAEAACilAAD6ACkrAACkACmjAACYACopAADsAACSAACqAC-FACtbAAC6ACvjAACYAC9RACyLAACcAC0dAAEAAC2XAABgAC4lAAD6AC6pAADsAC8rAACkAACSAACsAAC8AE_ZADCLAACmAEAFADFbAAB2ADHdAAAkADzfADaBADLRAACqADNpAABaADPrAAByADRVAADGADTXAAAUADVnAAC8ADXjAAEaADZlAAD2AACSADcVAADGADoRADfpAAB4ADhXAAAUADjrAAByADljAAH4ADnlAAH8AACSADqXAAAUADspAAB4ADurAAByADyjADxlAAB-AAGuAAGoAD1VAADGAD5RAD4BAACqAABsAD_jAD8XAAAUAD-lAAB-AACOAADQAECbAAB2AEwfAEVRAEGBAAECAEIpAAB4AEKVAADGAEMXAABgAEOrAAByAEQdAABeAESjAAH4AEUlAAH8AACSAEjBAEYdAABeAEaVAADGAEcjAAEaAEepAAB4AEgrAAByAEinAAG8AADMAEldAABeAEnXAABgAEvlAEqVAAAaAEunAEtjAAB-AAGoAADMAAGuAEydAABeAE-BAE1RAAECAE3VAADGAE9jAE6XAABgAE8lAAB-AACOAADQAABsAGXnAFWLAFDFAACcAFFbAAASAFNfAFIRAADWAFKdAAA0AFMBAAHAAACqAFPdAAA0AFRjAAEQAFVBAFURAAECAAHaAABsAF4FAFjBAFaRAAECAFcbAAC6AFefAAC8AFgVAADGAFijAAEgAADQAFlVAADGAFnbAAC6AFpjAAEgAF3RAF2fAFtpAAEiAFvrAAA8AFxXAABgAFzdAAAuAF1lAAGIAACSAABsAAGoAGOBAF7RAAECAF9VAADGAGDfAGAbAAC6AGCpAAEcAAIeAGFbAAC6AGNjAGIXAABgAGKdAAEAAGMlAAB-AACOAADQAGWfAGVRAGSbAAC6AGUpAAHuAAIeAACqAABsAGxBAGaRAAECAGwfAGvFAGeLAACcAGgVAADGAGibAAC6AGkjAAEaAGmdAAEAAGoXAABgAGqlAAD2AGspAAEcAGurAADqAACSAADMAACsAHHFAG0XAABgAHGRAHFfAG4dAAEAAG6lAAH8AG8bAAC6AG-VAADGAHArAAH6AHCjAAH4AHEpAAH2AACSAABsAADCAADMAJGZAHLLAACmAHrhAHObAAB2AHefAHRRAABYAHTlAAD6AHbFAHWDAACaAHYdAABeAHaBAAEyAACeAHdnAAD-AAGIAHglAAD6AHinAAD-AHqFAHlXAABgAHpRAHoBAACqAAD2AACOAAGIAIbDAHubAAB2AHwdAABeAICfAH7BAH0RAAA2AH2FAACaAH4lAAIsAH6nAAHEAAAuAIBRAH-FAACaAIAnAACsAAAuAACeAIEFAACaAIanAIHXAABgAIVlAIKVAAAaAISRAINpAAB0AIPBAAA2AIRrAAByAADqAIUjAAB-AADQAIZRAIYBAAA2AAD2AACOAAAuAIddAABeAIfbAAB2AI5fAIkRAIjlAAH8AACEAI4lAInVAAAaAIpXAABgAI3BAIwFAItpAABaAIvrAAByAACKAI2nAIzpAAB0AI1rAAByAACKAAAuAACeAACEAJFRAJElAI9VAAAaAI_XAABgAJDnAJCrAAByAACKAAC4AACEAACAAMiFAJ9LAJYnAJLDAAAMAJNhAABwAJTRAJQfAADWAJSBAADOAABsAJVdAAA0AJXlAAHSAACEAJqRAJbBAADOAJjfAJehAABYAJgDAAAMAJilAAH8AACEAJlDAAAMAJphAJolAAD6AAD2AABsAJsDAAAMAJ2hAJ1fAJwBAADYAJyVAADGAJ0XAABgAAFyAACsAJ8BAJ7fAJ6lAAFcAACEAACsAADCAKzhAKYRAKBfAABYAKDVAADGAKFbAAC6AKVBAKIXAABgAKKdAAEAAKMnAAFGAKOjAACYAKQlAAD6AKSpAADsAKUrAACkAACSAKXlAAD6AAD2AKaVAADGAKcbAAC6AKwBAKtfAKgDAABsAKiXAABgAKkdAAEAAKmjAACYAKolAAD6AKqpAADsAKsrAACkAACSAKvjAACYAADQAKyXAABgAADaAL7DALYBAK3RAAA2ALJfAK6bAAC6AK8XAABgAK-dAAEAALAlAAIsALCrAAIqALEVAADGALGjAAIuALIpAAIoAACSALLbAAC6ALXnALOdAAAsALQXAABgALSVAADGALWjALVlAAB-AACOAADQAACsALadAAEAAL6RALtfALenAAH-ALgjAAH4ALiVAADGALkbAAC6ALmXAABgALolAAH8ALqpAAH2ALsrAAH6AACSALvbAAC6ALxVAADGALzXAABgAL5lAL4nAL3rAAICAADqAADmAAD2AACeAMRRAMAfAL_lAAH8AACEAMCVAADGAMEbAAC6AMQBAMHXAABgAMJdAAEAAMPlAMOnAMNrAAGgAACKAAC4AACEAABsAMTXAABgAMhBAMgfAMXdAAEAAMflAMaVAAAaAMcbAAC6AMenAAC8AAC4AACEAAB8AAFyAMunAMrhAMmVAADGAMobAAC6AMqXAABgAAAAAMtdAAEAAAAkAMwVAADGAMyXAABgAAAUAS9hAO2DAM3HAAA6AN3FAM6LAAAMANYBAM9fAABsANRRANAbAAGqANCXAAGwANEVAABqANGpAADsANInAADMANKjAACYANMdAAG2ANOlAAD6ANQrAACkAACSANTnAADMANXbANWZAAAYAACsAAHWANanAADMANclAAD6AN2fANtRANgbAACWANiVAABuANkpAADsANmXAACMANodAACgANqjAACYANsrAACkAACSANxZANwXAABAAAFyAN1dAN0rAACkAAIMAACeAAD2AOlnAN6LAABwAOOBAN9fAABsAOFRAOAXAAGwAOCVAABqAOEZAADCAAAUAOLXAOIVAAAmAOKjAACYAADQAONlAAD6AACOAOYZAORXAAI0AOXRAOUfAACsAOWlAAD6AAD2AAFyAOkRAOhfAOcbAACWAOeVAABuAOgXAACMAAAAAOjrAACkAADqAACqAOpBAOolAAD6AAGIAOtZAOslAAD6AAGIAO1RAO0fAOxVAABuAOzXAACMAAAUAAC8AACqASAHAQ_FAO6LAACcAP0nAO9bAAFkAPZBAPAfAACiAPIVAPDlAAAaAPFRAAF2APHXAAAmAACOAPKjAACYAPYRAPNZAACqAPPdAAAuAPRrAAA8APTlAAD6APVpAADsAPXXAAFyAACSAADQAPblAAD6APlXAPeZAAAUAPgjAACYAPkRAPjfAACMAAHMAAA2APzfAPodAAAuAPqpAADsAPsrAAA8APujAACYAPyRAPxVAABuAACSAAA2AAHIAQUZAP_BAP4RAACqAP6fAACiAP8VAADKAP-bAACoAAHWAQBVAADKAQDbAACoAQFjAACYAQTfAQIpAACUAQSRAQLXAAAUAQNdAAAkAQPrAACkAQRlAAD6AACSAAA2AAHMAQqfAQXBAACiAQpRAQaVAABuAQcbAACWAQeXAACMAQgdAACgAQijAACYAQklAAD6AQmpAADsAQorAACkAACSAAA2AQ-RAQ9BAQuVAAF2AQwbAAFwAQyjAACYAQ0dAACeAQ2XAAFyAQ4lAAD6AQ6pAADsAQ8rAACkAACSAAHEAACsARtnARCLAABwARgBARFfAACiARNVARIRAAF2ARKlAAAaARMXAAAmAACOARPbAAHKARRjAACYARfRAReZARVXAAFyARXrAACkARZdAACeARblAAD6ARdpAADsAACSAACaAADQARibAAHKARkjAACYARsfARrRARoVAABuARqZAACsAACaAAA2AAHMAR5BARwfAACiAR4RAR3ZAR0VAAF2AR2bAAFwAACwAACaAAH-AR_fAR-RAR9bAACWAACwAAA2AAC8ASUnASDLAABwASTXASGbAAHKASIlAAD6ASSdASPfASMRAACMASOVAAAmAABEASRrAACkAABKAABGAAFiAS0FASnfAScRASZVAABuASbXAACMAABIASmBASfLAADYAShlAAD6ASldASkVAAFAAABEAABUAAA2ASplAAD6ASzRASyBASxdASuLAAFUASwVAAFAAABEAABUAAD2AAIKAS8ZAS7dAS6XAS5bAABMAACwAAFiAAAuAACaAVtDATAHAAA6AUUBATfFATELAAAMATOfATLZATIbAAAYATKpAABaAADgATNnAAC8AAD-ATeRATRbAAGqATTVAABqATVZAACqATXXAAGwATdlATadAAG2ATcjAAB-AADcAADeAABYAUFZATsLATpnATkbAAAOATmVAAGAATojAAEQAADcATrXAAAyAAFmAT2XATvRAAGwAT1fATyVAAAmAT0jAAFEAADcAABYAUElAT5fAAIsAUDRAT8VAAAaAT-bAAGqAUCnAUBjAAB-AADcAAFmAABYAADiAUTnAUSlAUJLAAHSAULfAAIsAUNVAAAaAURRAUQXAAGwAAAUAABYAAGaAAD-AUwFAUpZAUYLAAAMAUaXAABAAUofAUnRAUebAAAYAUiVAUhlAAAaAADiAUmlAUlpAAEuAADgAADeAAFyAAFuAUvnAUsLAAAMAUurAAICAAFCAAD-AVcZAVPnAU4LAU1lAAHSAU3XAAAyAADiAVERAU7fAACsAVDXAU-VAAAmAVAbAABOAVCjAAFEAADcAAFuAVOXAVHVAAAmAVNfAVKbAABOAVMjAAFEAADcAABYAAFyAVbXAVSVAAAmAValAVZRAVWbAABOAVYfAACOAAC8AAFGAADeAAFmAVsnAVrlAVqrAVhLAAA-AVpXAVodAVlVAAAaAVnjAAB-AADcAAAkAAAUAAEoAAGaAAD-AXTHAWgFAWJZAVyLAACcAWABAV1VAADKAV9fAV4nAAC8AV6pAABaAV8bAACoAADgAV_RAACqAABYAWCVAADKAWEbAACoAWIjAWHlAAB-AADeAADcAWfnAWMLAACcAWYBAWPfAAC8AWXRAWSbAADSAWUVAAF2AWWjAAEgAADcAABYAWalAAGIAWeXAWdVAAAmAADeAADiAAD-AXSnAWrLAWqZAWlbAAAOAWnVAAGAAWpjAAEQAADcAACaAXFBAW8RAWvVAAF2AWxbAAFwAW7ZAW0fAACsAW2XAAFyAW6lAW5jAAB-AADcAADeAACaAXEfAW_lAAD2AXDVAXCXAAAmAADiAADeAABYAXRfAXQRAXJbAAHWAXNVAXMZAACsAACaAXPZAACsAACaAAA2AABsAADMAYFlAXinAXXLAAHSAXhXAXgdAXfrAXcVAAAaAXejAAB-AADcAACKAABUAAFiAYEFAX9BAX8ZAXvLAXoVAAAaAXqbAAAOAXsfAAFcAXuRAACqAABYAX7XAXybAABOAX0RAACqAX6fAX3VAAAaAX5jAAB-AADcAABYAAFiAAD-AYDfAYCRAYBXAACOAAFiAAA2AABsAADMAACEAnsLAdBnAZuFAYLHAACcAY5DAYkTAYPhAADMAYRbAAASAYTdAAA0AYdBAYWfAAC8AYYXAAHOAYalAAHSAYcRAAA2AACOAYjRAYgfAAH-AYilAAHSAAD2AACeAYmhAADMAYyBAYpbAAASAYrfAAC8AYxRAYuVAAFaAYwjAAEQAADcAABYAY0lAAHSAY4XAY3VAAAmAADeAADiAZZBAZIRAY9bAAASAZDTAZAhAAFGAZClAAHSAACEAZFVAAFaAZHlAAHSAABEAZKfAAC8AZMlAAHSAZYTAZXhAZQZAAD-AZSVAAF4AZUbAAASAZWjAAEQAADQAACEAAIKAZblAAHSAZpTAZohAZfZAAD-AZhVAAF4AZjbAAASAZnRAZmfAABYAAD2AADkAACEAZtXAZsdAAA0AABUAAFiAbIZAZxbAAAOAZzVAAGAAZ1jAAEQAajTAaIHAZ5DAAHwAZ_BAZ8fAAHAAZ-RAAC-AADQAaBhAAD-AaHRAaEdAAA0AaGfAACsAABsAAGoAaWRAaLhAAD-AaNdAAA0AaPfAACsAaRlAAHSAaVBAaUDAAA2AACEAAD2AaifAaZdAAA0AabhAAD-AahBAaeDAAHEAaglAAHSAACEAACeAADQAbHhAa2DAanHAADAAapdAAA0AaxRAasBAADCAaufAACsAawlAAHSAAD2Aa1fAa0BAABsAACeAADQAbEHAa9BAa6RAAC-Aa8fAAHAAADQAbDfAbAdAAA0AbCRAACsAAA2AAHMAbGdAAA0AABGAADcAc8HAcFDAbuTAbNVAAFoAbjfAbQBAAHAAbiRAbTbAAASAbVhAABYAbXjAAEQAbZrAAA-AbbdAAA0AbdlAAHSAbfpAAAWAbhXAAFiAACSAACqAblbAAASAbnjAAEQAbtRAbqBAAA2AbspAAAWAABaAADQAbwhAADAAbylAAHSAb8BAb1bAAASAb3fAAHAAb7RAb6VAAF2AADeAABYAcEfAcDVAcAbAAASAcCXAAAmAADiAADeAAEyAcnBAcIfAAHAAcgRAcLbAAASAcNVAAF2AcPjAAEQAcfTAcSdAAA0AcchAcVlAAD8AcXpAAAWAcZrAAA-AcbXAAFyAACSAcepAAAWAAIeAACaAcijAAEQAcmVAclbAAASAAHaAADQAcplAAHSAc7TAcsbAAASAc4fAcxVAcwRAAHYAACqAczpAAAWAc3RAc2hAABYAAIeAACqAc6pAAAWAABaAACaAc-lAAHSAdAdAAA0AAAkAipFAeoZAdFHAACcAeBDAdITAACaAdcBAdRhAdMfAABsAdORAACqAdQbAAAOAAHWAdTVAAGAAdZfAdWbAAAOAdYpAAAQAADgAdbRAACqAABYAd0hAdfbAAAOAdhVAAGAAdxfAdkpAAAQAdmXAAAyAdodAAEwAdwRAdrjAAEGAdtlAAGyAdvrAAG0AACSAACeAdzlAAGyAADoAd2XAAAyAeAlAd5bAAAOAd_fAd8VAAAaAd-pAAAQAADgAAFuAADiAeTBAeERAACqAeQfAeLTAeIhAAEyAeKlAAFcAACEAeNVAAGAAePXAAAyAABIAeSbAAAOAAHWAeVXAAAyAenTAeghAeZVAAGAAebbAAAOAeffAeeRAABYAAFyAADmAemlAejVAAAaAelbAAAOAAC4AACEAAFiAgiDAfjTAesHAACcAfKRAevBAAA2AfDfAeyhAABYAe0jAAHeAe2VAAE8Ae4bAAE-Ae6XAAHOAe8dAAE4Ae-lAAHiAfApAAHcAfCrAAHgAACSAfFVAAE8AfHbAAE-AfJXAAHOAADmAfifAffBAfOhAABsAfQXAAHOAfSbAAE-AfUVAAE8AfWdAAE4AfYjAAEKAfalAAFcAfcpAAEMAferAAFIAACSAfhXAAHOAAFyAACsAghhAfmHAACcAf8BAfpfAABsAf7RAfsVAAFaAfuXAAFYAfwbAAFWAfydAAFUAf0jAAEGAf2lAAGyAf4pAAEIAf6rAAG0AACSAACsAgSRAgPfAgAVAAIOAgCbAAIQAgEXAAG4AgGdAAISAgIjAAEGAgKlAAGyAgMpAAEIAgOrAAG0AACSAgRlAAGyAAD2AggfAgfdAgWVAAFAAgYbAABMAgeXAgbjAAEGAgdlAAGyAADkAADaAACeAACsAAD-AhkBAglHAACcAhZTAhCRAg7hAgqfAABYAgsVAAFaAgubAAFWAgwXAAFYAgydAAFUAg0jAAESAg2lAAFeAg4pAAEUAg6rAAFSAACSAg9VAAFaAg_bAAFWAhBXAAFYAAC4AhYfAhVhAhGVAAFQAhIbAAFMAhKXAAFOAhMdAAFKAhOjAAEKAhQlAAFcAhSpAAEMAhUrAAFIAACSAhXlAAFcAACEAACsAhjlAhgRAhdVAAAaAhfXAAFYAABIAhifAAFcAACsAAHqAhmHAACcAigTAiLRAh8hAhvVAhslAAAaAhufAABYAAD2AhxfAABYAh3bAh2lAh1rAACCAADqAAD2Ah7lAh6XAADiAADmAADoAiKfAiJlAiAVAAAaAiCXAACOAiIbAiFjAAB-AiHrAACCAACKAAC4AACEAABsAifhAiUVAiPlAAAaAiTfAiSdAAFAAACeAACsAiefAidXAiabAiZdAABMAACeAiclAADiAADkAAFyAACsAADCAioRAinfAimlAilXAACOAAFiAAHqAAHEAAA2Al9HAjqZAjNDAiuTAAHwAi8hAi1RAiyBAAC-Ai0fAAC0AAC8Ai3bAAAOAi7fAi6BAABsAADSAAHWAi-VAAGAAjAbAAAOAjGRAjDBAAC-AjFpAAAQAADgAjMfAjLBAjKpAAAQAADgAADSAABYAjbBAjQRAAC-AjYfAjTbAAAOAjXTAjWhAAF-AADMAACwAjabAAAOAAHWAjdbAAAOAjpTAjohAjhVAAGAAjnRAjkXAAAyAjmfAABYAAC8AADSAADMAACwAlIDAkbTAkEBAjvRAAA2AkDfAjyhAABsAj0VAAFoAj2bAAFgAj4XAAFiAj6dAABUAj8jAAEaAj-lAAD2AkApAAEcAkCrAADqAACSAACsAkafAkZRAkIhAABYAkKVAAFoAkMbAAFgAkOXAAFiAkQdAABUAkSjAAIGAkUlAAIKAkWpAAHkAkYrAAIcAACSAACqAAC8AlHhAkyBAkffAABsAkxRAkiVAAF2AkkXAAFyAkmbAAFwAkodAACeAkqjAACIAkslAACEAkupAAEYAkwrAACKAACSAACsAlGfAlFRAk2VAACGAk4bAACQAk6XAAB8Ak8dAACAAk-jAACIAlAlAACEAlCpAAEYAlErAACKAACSAACqAAC8AAD-Al0BAlzTAlyhAlfRAlOfAABYAlQVAAF2AlSbAAFwAlUXAAFyAlWdAACeAlYjAAEkAlalAAD8AlcpAAEmAlerAAD0AACSAlxfAliVAAF0AlkbAAFsAlmXAAFuAlodAADuAlqjAAEaAlslAAD2AlupAAEcAlwrAADqAACSAACsAADMAACaAl8TAl7hAl6fAl5RAABYAACqAAC8AADMAACaAmxZAmAXAAAyAmeTAmDVAAGAAmFbAAAOAmdlAmQRAmLhAmKdAAEwAAAuAmPDAmOdAAEwAAAuAAC4AmcfAmbBAmWhAmVdAAEwAAAuAmaDAmZdAAEwAAAuAAC4AADSAAHWAAAGAmwDAmvlAmiVAAAaAmkbAAAOAmoBAmnpAAAQAAAIAmuRAmtfAmspAAAQAAAIAAC8AADSAAGIAAFiAnNTAnMXAnLlAnKdAm3VAAAaAnBfAm6RAACOAnABAm9DAAHIAm_hAADiAADMAACqAnJBAnIRAnFhAADiAnHDAAA2AADMAACsAAC8AAAkAAGIAAAUAnrDAnqhAndBAncdAnTVAAFAAnbXAnalAnXRAAGuAnZfAABsAACsAAGIAAAUAAAkAnpRAnofAnjVAnidAAFAAAAkAnnXAnmlAACOAAGIAAAUAAC8AACqAAD-AACaAviHAsTFAqCnAohZAoKTAnzDAACaAn1hAAD-An3bAACoAoBBAn6fAAC8An8VAADKAn-RAACqAoAjAAEgAADQAoDVAADKAoFjAAEgAoJRAoIfAACsAABsAAGoAoMbAACoAoOpAACUAoWBAoRRAACqAoTfAAC8AoVjAAEgAAHaAoghAoZDAADMAobjAAEgAoffAoeRAACsAAA2AAHMAADgAqBTApADAolhAADMAonbAACwAopVAAFoAo1fAosRAAH-AoudAAAuAowBAAC8AoyXAAFiAo0pAAEiAAIgAo3dAAAuAo5jAAEgAo_RAo8XAAFiAo-pAAEiAAIgAADQApcBApRRApEhAAFGApGbAADSApIfAAC8ApKVAAF2ApMdAAAuApOXAAFyApQpAAEiAAIgApTfAAC8ApZVApWlAAAaApYXAAAmAACOApbjAAEgAADQApsVApflAAAaAphhAAFqApjXAAAmAprRApmdAAAuApobAAFkApqpAAEiAAIgAAEWApubAAFkApwjAAEgAqARAp9hAp0XAAFmAp2dAAAuAp4lAAGIAp6pAAEiAp8rAAA8AACSAp_pAAEiAAIgAAEWAACmAqqZAqnTAqGDAACaAqSBAqRhAqKfAAEyAqMRAACqAqOVAADKAqQbAACoAAHWAABwAqmhAqVVAADKAqXbAACoAqlfAqaXAAAUAqcrAAEoAqedAAAkAqgjAAEqAqilAAGaAqkpAACUAACSAAEeAABwAqpbAACoAACuAsSTArZDArYhArDfAqwBAABsAqyRAABYAq0VAAFoAq2bAAFgAq4XAAFiAq6dAABUAq8jAACIAq-lAACEArApAAEYArCrAACKAACSArFVAAFoArXRArIBAAA2ArKbAAFgArMXAAFiArOdAABUArQjAACIArSlAACEArUpAAEYArWrAACKAACSAACsAABwAsDBAsChArvRArefAABYArgVAAF2AribAAFwArkXAAFyArmdAACeArojAAEkArqlAAD8ArspAAEmArurAAD0AACSAsBfAryVAAF0Ar0bAAFsAr2XAAFuAr4dAADuAr6jAAEaAr8lAAD2Ar-pAAEcAsArAADqAACSAACsAABwAsRhAsMVAsHlAAAaAsLRAsKfAABYAAEeAAEWAsQRAsPfAABYAAEeAAEWAABwAACmAvhDAt2TAs5hAsiBAsZRAAA2AsbfAABsAsdVAAFoAsfbAAFgAshjAACIAADQAskVAAFoAsmbAAFgAs0RAspfAABYAsrlAACEAstpAAEYAszZAswrAACKAsynAAD-AAC8AABaAs4nAs3ZAAD-AACqAADSAtZBAs8RAAA2AtMfAs_bAAFgAtBVAAFoAtDXAAFiAtFpAAEcAtHlAAD2AtLZAtKnAAHEAABwAAIgAtObAAFgAtQVAAFoAtYjAtXnAtUXAAFEAtWlAAB-AACOAABwAADQAtbVAAFoAt1fAtqRAtfbAAFgAthlAAIKAtjpAAHkAtpnAtmrAAIIAtoZAACsAAIgAABwAtsbAAFgAt0nAtvXAAFiAtzlAtyZAAHqAACqAAHoAABwAADYAu0hAuXBAuIRAt7fAABsAt9VAAF2At_bAAFwAuBXAAFyAuDdAACeAuHnAuGZAADCAACmAACuAuKfAABsAuWnAuNjAACIAuVVAuUbAuRXAAAmAuTlAAAaAACOAAHaAADQAADWAuzRAumfAubbAACQAudVAACGAufXAAB8AuhdAACAAulnAukZAACsAACmAACuAuojAACIAuyVAurdAAFAAuxnAuulAAAaAuwXAAAmAADEAAC2AADIAADOAvSBAvHRAu4VAAF2Au6bAAFwAvGZAvFnAu-fAACsAvAXAAFyAvElAvDjAAB-AADcAADeAABwAACmAvRfAvKlAAD2AvQZAvPVAvOXAAAmAADiAADeAACmAABYAvgZAvfnAvaVAvXXAAAmAvZlAAAaAADiAveRAvdfAACsAADYAADOAABwAACmAAAMA1AFAzFTAw-DAwbhAvyBAvpnAADMAvrfAABsAvtRAAA2AvxbAvwZAACaAACsAAHWAv0nAADMAv-VAv3lAAAaAv9fAv6RAABYAv8dAAFAAACeAAD2AwORAwBfAABYAwJbAwEZAACaAwIlAwHrAACCAADqAAD2AwNlAwMXAADiAADmAADoAwQZAACaAwafAwZXAwWbAwVdAABMAACeAwYlAADiAADkAAFyAACsAw9nAwqBAwffAAC8AwhbAACwAwjRAAA2AwpjAwmXAAFEAwolAAB-AACOAAHaAwsdAAH0Aw8RAwvfAAH-Aw7lAw6rAwzXAAIEAw1bAACCAw3ZAACaAw5VAAAaAAIAAADqAAD2AACeAABwAyQhAxrBAxSZAxDnAAD-AxFfAAEyAxLVAxIlAAAaAxKdAAFAAABiAxPbAxOrAACCAABkAxRRAACqAAHWAxenAxdXAxWRAAFGAxYVAAAmAxajAAFEAxcfAAC8AADQAAA4AxiVAxhXAAAmAAA4AxmbAxldAABMAABiAxqXAxplAADiAABCAAA4Ax1VAxulAAAaAx0fAxxRAABYAxzdAAFAAACeAAD2AyBRAx4fAABYAyAnAx7ZAAD-Ax_XAx-lAADiAAD2AAA4AAEeAyPZAyEnAAD-AyOfAyNdAyIbAABMAyMXAyLlAADiAABCAAFyAABiAAEeAAEWAyoBAynnAyUfAAC8AygRAydXAyYbAADSAyaVAAAmAycrAADUAACKAyfZAACqAAA4AymXAyjVAAAmAyljAAFEAADQAAB8AABwAzEfAy3RAy2nAytbAAHWAy1lAywVAAAaAyyXAACOAy0ZAACsAAA4AACEAABwAzDXAzCZAzBdAy8VAAAmAy-bAABMAzAjAAFEAAGoAACeAAEWAAFyAABsAz3DAzOhAzJnAADMAzNbAzMdAABMAAC2AACuAz2ZAzXBAzWnAzTfAAC8AzVRAACqAABYAABwAzpfAzgRAzdbAzcnAACsAABwAzfnAACsAABwAzoXAzjVAAAmAzlbAABOAznjAAFEAADcAAFyAz1RAz0XAztVAAAmAzvbAABOAzzlAzyjAAB-AADcAADeAAFuAABYAACmA0dhA0cdA0bXAz8bAABMA0IfAz_VAAAmA0HnA0CBAAC8A0GRA0FlAACOAABEAAA2AACuA0URA0LVAAAmA0TnA0QBA0PZAACqAACmA0SjAAFEAAHMAACuA0anA0XVAAAmA0ZjAAFEAADQAACuAAFiAABUA0_nA0yBA0xXA0mbA0jRAADSA0lfAAC8AABYA0oVAAAmA0wlA0rfAAC8A0vRA0urAADUAABKAABYAABEAAFiA0-RA09fA08XA03bAAHWA05VAAAmA07lAACOAABEAAFiAABsAAA2AABwA2cTA1lhA1OZA1FnAAD-A1NlA1IVAAAaA1KXAADiA1MrAAFCAAA8AAGIA1kXA1RlAADiA1jnA1eBA1VVAAAmA1dDA1YfAABsA1cdA1bpAAGsAAAEAAAkAAAMA1iRA1hfAABYAAD2AACqAAGIAAAUA2bnA2CZA11fA1qRAACsA10DA1tBAAHEA1zXA1wVAAAmA1yjAAFEAAHyAAFyAAAMA2BBA2ADA15RAAA2A1_XA18VAAAmA1-jAAFEAADQAAHsAAAMAADYA2aDA2RBA2QXA2PlA2IjAAB-A2KVAAAaA2MRAAA2A2OfAAHIAADQAAD4AAAUA2ZRA2YfA2XXA2WlAACOAAD4AAAUAADYAACqAAAMAABwA3oDA3JhA3IdA3HXA2iVAAAmA2ufA2lbAABMA2tnA2sZA2pRAACsA2rBAABsAADOAACmAACuA3ARA23BA22ZA2zbAABMA21nAADCAACuAACmA2_ZA26bAABMA2-nA29jAAFEAADIAACuAACmA3GnA3FBA3EjAAFEAADQAADOAADWAAGOAADyA3nnA3mZA3ZRA3OfAACsA3YXA3RVAAAmA3XBA3UbAABOA3WjAAFEAADcAADYAAGOA3lfA3kXA3dVAAAmA3jBA3gbAABOA3ijAAFEAADcAADOAAGOAABYAACmAABwAAAMBQ1JA8gLA5rTA4enA3_FA3wDAAAMA3yHAACcA30hAABwA36RA33BAADOA35fAADWAABsA38dAAA0A3-lAAHSAACEA4BZAACmA4ZHA4EDAAA6A4GhAABwA4UBA4JfAAHAA4LdAAA0A4NbAACuA4PRAAECA4RlAAHSA4TXAABgAACOA4YfA4XRAADWAACqAABsA4blAAHSA4drAAA-AAEoA5IFA4hZAACmA4jDAAAMA43hA4uRA4nBAADOA4pfAABYA4rHAACcA4tlAAD6AAD2A42fA4xBAADYA4zHAACcA41XAABgAAFyAACsA45HAACcA5BRA48BAADOA5AfA4_lAAH8AACEAABsA5HBA5GfA5FlAAFcAACEAACsAADCA5KZAACmA5aHA5NDAAA6A5ZhA5UfA5RRAABYA5TBAACiAACqA5YRA5XBAAECAAC8AACsAADMA5mRA5hfA5ehAABYA5glAAH8AAGIA5lBA5kXAABgAAAUAAC8A5qBA5pXAABgAAAUAACqA7BhA6MDA5vFAAAMA5xHAAA6A5znAABwA59ZA56BA53RAAEWA55lAAD6AAGIA58lAAD6AAGIA6FBA6AfAABsA6ERA6DXAAGwAAAUAACsA6LRA6KfA6JXAACMAAAUAAC8AACqA6kHA6PFAACcA6RnAABwA6ZBA6WRA6VZAAC-AACaA6YfAACiAAH-A6jfA6iRA6hZA6eXAAAyA6gdAACgAAH0AACaAAA2AAC8A6mnAABwA68FA6xBA6qfAADYA6uRA6tXAAFYAAFiA6wlAAD6AAIKA63fA62RA61XAACMAAFiAAA2A67RA66lAAD6AAD2AAA2A7AZA6_dAAEwAAAuAACaA7xDA7enA7FHAAA6A7RBA7IFAAAMA7OZA7LRAAEWA7NfAAEeAABYA7QlAAHSAAGaA7ZZA7UlAAHSA7YRA7XfAACsAAD2AAD8A7bFAAAMA7dlAAHSAAGaA7gFAAAMA7iHAAA6A7wZA7nBA7mXAAAyAAFmA7vRA7ufA7tlA7sXAAAyAAFmAAGIAAC8AAFGAAD-A8HHA70FAACcA8GnA7_BA7-ZA75RAAC-A77lAAHSA79fAAHAAABYAACaA8FZA8ClAAHSA8EXAAAyAADiAACaAADMA8LnA8KlAAHSAACEA8fFA8WBA8VZA8QRAACqA8UfA8TlAAFcAACEAABYAAD-A8efA8dRA8clA8bXAACOAAFiAACEAAA2AABsAADMBEuTBAbZA9whA8lnAAD-A9THA8oDAAA6A8qrAAByA8slAAD6A9AfA8vBAACiA8xRAABYA87FA80dAAAkA82XAAAUA86jA85VAADcAAB6AABWA8_bA8-XAABgAADUAAASA9ORA9DBAAECA9NFA9GdAAAkA9IXAAAUA9MjA9LVAADcAAB6AABWAAC8A9SbA9RXAABgAACOAAASA9tFA9gfA9XRAABYA9ZrAAByA9blAAD6A9dBAAEyA9fdAABeAACeA9ilAAD6A9krAAByA9sBA9nRAACqA9rjA9qXAABgAACOAABWAADqA9vlAAD6AAGIA-cDA9zHAAA6A91FAACaA-LnA-CBA95fAAHEA97XAABgA99RAAA2A-BVA-AlAAGcAACOAAGQA-IRA-FfAACsA-HrAAByAADqA-KXAABgAAFyA-RBA-OXAABgA-QdAABeAAAuA-bfA-WRA-VlAAH8AAGIA-abA-ZdAABeAAAuAAASAAC8A_2FA_lHA-4nA-rBA-iRAACqA-kfAAC8A-mdAAAkA-oXAAAUA-qlAAGIAACOA-tdAAAkA-vrAAA8A-xXAAAUA-zlAAGIA-3RA-2fAACsAABsAAGuA_SBA-7RAACqA_JfA--rAAByA_AdAAAkA_CXAAAUA_ElAAD2A_IjA_HVAAG-AAB6AABWA_LXAAAUA_NdAAAkA_RVA_QlAAGcAACOAAB6A_UXAAAUA_WdAAAkA_YrAAByA_clA_bVAAGcAAB6A_kjA_jRA_ifA_hVAADQAAB6AABsAAGuAABWA_vfA_sRA_pnAACsA_rrAAByAACKA_urAAByAACKA_zRA_yBAACqAABsA_1XAABgAAB8BAanBAJfA_6RAACsBAABA_9HAAG8A__rAAByAACKBACXAABgBAIHBAHVBAGlAAGcAAGuAAFaAAFyBAZBBAQRBANHAAECBAPrAAByAACKBASXAABgBAYHBAXVBAWlAAGcAACOAAIOAAB8AABsAADMBC3HBAeDAAA6BBohBBDRBAifAABYBAkBAAECBA-FBA1nBAolAAD6BAqXAABgBAsdAAAuBA0VBAvrAAA8BAzbBAypAADgAAAQAAAOAAF6BA9VBA4lAADeBA8bBA7pAADgAAAQAAAOAAGABBCpBBBbAADgAAAOAAAQBBbnBBaVBBHlAADeBBNBBBKfAACiBBMXAABgAACOBBZFBBQXAABgBBSrAAA8BBUdAAAuBBYbBBXpAADgAAAQAAAOAACqAAGABBnfBBeBAACiBBmbBBlVBBilAADeBBkpAADgAAAQAAGAAAAOAACsBCgnBCHFBB2BBBtRAAECBBvfAAC8BB1VBBylAAGIBB0XAABgAACOAAGABCGVBB5lAAGIBCFfBCCRBB9rAAA8BB_XAABgBCBbAAHWAAAOBCEXAABgAAGuAABsAAGABCZBBCKRAAECBCOfBCNbAAG6AAAOBCYVBCXbBCWpBCTXAABgBCVlAAGcAACOAAAQAAAOAAGABCffBCeRBCdbAAHWAAAOAACqAABsBCqRBCjBAAECBCpfBCobBCnjAAHaAAEQAAAOAABsBC2FBC1fBC0BBCzVBCybBCxjAAG-AAEQAAAOAAGAAADCAACsAADMBErFBD2nBDLDBDCBBC9RAAA2BC_fAAC8BDBbAACwAAAOBDIRBDFfAAH-BDHrAAICAADqBDKdAAAsAACeBDjhBDURBDPfAABYBDRBAAFGBDTlAAD6AAD2BDiVBDXlAADeBDfBBDebBDbXAABgBDdfAAC8AACOAAAOBDhXAABgAAFyAAGABDtRBDofBDnrAAGeAACKBDsBBDrrAAGgAACKAABsBDzBBDwfAAC8BDyXAABgAAB8BD1XAABgAAFyBEQRBD_fBD6hAABYBD-bBD9jAAHaAAEQAAAOBEPbBEGhBEDlAAD6BEFpAADgAAAQBEMBBEJDAAA2BELrAAGiAACKBEOrAAGiAADqAAAOBEqfBEhBBEgbBEZhBEWlAAD6BEYpAADgAAAQBEdDBEcjAAHMAAEQBEfrAAGiAACKAAAOBEpbBEmhBElrAACkAAIMBEoXAABgAAFyAAAOAACsBEtXAABgAAAUBJ4DBG7hBFinBEzFAADMBFLBBE2HAAA6BFAZBE5RAADCBE7fAABsBE9XAAI0BE_lAAD6AACOBFKXBFDfAABsBFFRAAGwBFJVBFIbAAImAAAOAAGAAAAUBFNHAAA6BFZZBFWRBFRfAACsBFTXAAI0BFVlAAD6AAD2BFYXAAI0AAFyBFhRBFefBFdXAACMAAAUBFgrAACkAADqAACqBFkHAAA6BGcFBF5BBFwZBFpRAACqBFrfAABsBFvbBFupAAIeAAAWAAASBFyfAABsBF4RBF3VBF2jAAGoAAEQAAGAAACsBGJZBGGfBGDRBF-XAABABGCjBGBbAAHaAAASAAEQBGFXAABAAAFyBGIlAAD6AAD2BGVRBGQfBGPbBGOjAAHaAAEQAAAOBGUbBGTlAAD6AAD2AAAOBGbfBGabBGZrAACkAAIMAAAOAACsBGoBBGhZBGglAAD6AAGIBGnXBGkRAAGwBGmfAABsAACsAAAUBG6fBGzRBGsXAACMBGyVBGxZBGwjAADQAAEQAAAUAAGQBG5ZBG4bBG3rAACkAAA8AAASAACqAAC8BJFnBHkFBG_HAAA6BHNBBHGZBHDfAAC8BHFRAACqAABYBHIfAAC8BHMRBHLbAADSAAAOAABYBHbRBHUfBHRZAACsBHTbAAHWAAAOBHYZBHXXAABAAAFuBHarAAICAADqBHhZBHgfBHfXAABAAAFyAABYBHjrAAICAAD0BIOBBIBZBH0RBHpfAACsBHrXAAGwBHtHAAA6BHzVBHybBHxlAAGYAADiAAGMAAGQBIAfBH3lAAIsBH_XBH-VBH7bAAEOBH9pAAGCAADgAADeAADiAABYBIDHAAA6BINXBIKfBIJVBIIbAAEOAAAOAAGABIMRAAGwAABYAAAUBI6ZBIlRBISfAACsBIUHAAA6BIkVBIjXBIibBIhdBIgjBIflBIepBIdrAACSAADqAAEMAAD2AAEKAADuAAFMAAFuAAFQBI5fBIoHAAA6BI4VBI3XBI2bBI1dBI0jBIzlBIypBIxrAACSAAD0AAEUAAD8AAESAACeAAFWAAFyAAFaAABYBI8HAAA6BJEfBJDRBJCVBJBbAAHWAAAOAAGAAACqAAEyBJ3ZBJgFBJJHAAA6BJRBBJMRAACqBJQfBJPpAABaAAAWAABYBJbfBJYRBJXVBJWjAADQAAEQAAF4BJaXAABAAAFyBJfRBJeXAABAAAFuAABYBJsBBJjHAAA6BJrXBJmRAAGwBJqfBJplAAIsAAGIAABYAAFmBJ2RBJvHAAA6BJ1fBJ0VBJzjAADQAAEQAAF4AAC8AAFGAAD-BOEhBMrFBLoHBKznBKQZBKHBBKAfAACiBKCRAACqBKEXAAAUBKGlAAD6AACOBKJXAAAUBKLlAAD6BKPfBKORAACsAAA2AAHIBKiBBKTfAACiBKhVBKWlAAD6BKcRBKZXAAFyBKbbAADSAAAOBKgXBKfbAAImAAAOAACOAAGABKklAAD6BKyRBKrfBKoXAACMBKqbAAHWAAAOBKxXBKwVBKvbAAImAAAOAAGAAAHIAAA2BLVZBLCBBK3RAACqBK5fAACiBLBbBLAVBK9XAAAABK_lAAD6AACOAAHYAAASBLEXAAAUBLQfBLHrAACkBLJdAAAkBLPjBLORBLNVAADQAAB6AAA2AAEQBLUjBLTlAAD6AAHIAAEQBLffBLYBAACiBLeRBLdbBLcjAAHaAAEQAAAOAAA2BLnRBLmBBLlVBLkjAAIiAAEQAAGAAAHEAACsBL-nBL3RBLufBLtXAACMAAFiBL2XBLxZAAI0BL1bBL0VAAImAAGAAAAOAAFiBL9BBL6fAAC8BL8lAAD6AAIKAAA2BMafBMRVBMGRBMFbBMEjAADQAAEQAAASBMQBBMPbBMOpBMLZAABaBMNlAAD6AAHqAAAWAAASAAA2BMZdBMYZBMVRAACgBMXrAACkAABSAAGAAABQBMoRBMlVBMkbBMflAAD6BMjBBMiZAACqAAHqAAD2AAASBMnlAAD6AABEBMqrAACkAAIIBNpHBNQBBMvfAACiBNFRBNEZBM7nBM0XAAFyBM2rAACkBM6VBM5jAAIiAAIkAAE8BNDbBNCVBM_XAADaBNBjAAIiAAEQAAE8AAASAACaBNPnBNOZBNNjBNKXAAI0BNMlAAD6AACOAAHeAACaAAH-BNgnBNfRBNWfBNVZAACsAACaBNeZBNZXAAI0BNdjBNclAAD6AAHIAAEKAACaAAA2BNofBNnRBNmbBNljAAHaAAEQAAASAAA2AAC8BNvnBNuZBNtXAAI0AAFiAACaBODbBOCVBN5fBN4dBN1RAACgBN3rAACkAAA8AAAuBOBRBOABBN_dBN-rAACkAAA8AAAuAAC8AAH-AAE8AAASBPsFBO_HBOqZBOTnBOOBBOLRAACqBONfAAC8AABYBOSfBORRAACsAAA2AABsBOfBBOWRAACqBOefBOZrAADqBOdVBOcpAABaAAAWAAF4AABYBOpVBOiXAAAUBOofBOnRBOmjAADQAAEQAAA2AABsAAF4BO-nBO1BBOufAAC8BO0RBOzVBOybAADSAAAOAAGAAABYBO9VBO8fBO7RBO6bAAHWAAAOAAA2AABsAAGAAAD-BPbBBPQnBPHZBPEfAAC8BPGRAACqAABYBPPVBPObBPLRAADSBPNfAAC8AABYAAAOAAGABPaVBPZZBPURAACqBPYfBPXrAAIaAACKAABYAAD-AAF4BPrRBPqfBPjnBPgZAACsBPibAAHWAAAOBPpVBPobBPnjAADQAAEQAAASAAF4AABsAAA2BQ0nBQzZBQURBP_HBPyfAACsBP-BBP9VBP2XAAFyBP8bBP7jBP6lAADkAADiAAEGAAE-AAE8AABsBQBfAACsBQTBBQSVBQRbBQQXBQPdBQOjBQNlBQMpBQLrAACSAACKAAEIAACEAAEGAABUAAFiAAE-AAE8AABsBQyfBQxBBQgHBQfVBQebBQblAADoBQdXAADmAADiAAE-AAE8BQwVBQvbBQuXBQtdBQsjBQrlBQqpBQprAACSAACKAAEIAACEAAEGAABUAAFiAAE-AAE8AAA2AABYAACaAADMBiDLBaeTBVlDBSMFBQ7HAACcBRVhBRGBBQ_fAABsBRBRAAA2BRDnAADMBRFZAACaAACsBRInAADMBRKZAACaBRQRBRNfAABYBRPlAAGyAAD2BRUfBRTXAAHOAAFyAACsBRnnBReBBRZfAAC8BRbRAAA2BRdbAACwAACWBRgdAAA0BRmRBRjfAAH-BRllAAHSAAD2AACeBR3RBRqBAAA2BRwfBRvbBRujAAHaAACYAAHKBR2bBRzZAACaBR1rAAE0AADqAAHKBSHfBSCBBR7ZAACaBR9XAAHOBSBbBSAjAAHMAACYAAHKBSEZAACaBSGXAAHOAAFyBSLbBSKZAACaAACsAACWBToHBShhBSYBBSRfAABsBSTRAAA2BSVnAADABSXZAAHwAACsBSanAADABScZAAHwBSgfBSfRAABYAACqAAC8BTHnBSklAAHSBS6RBSnBAAA2BSpdAAA0BS1fBSsrAAA-BSuZAACsBS0VBSxXAABIBSzjAADQAACYAAIYBS3ZAAHwBS5rAAA-AAIaBTCfBS9BAAHABS_dAAA0BTBZAAHwAACqBTGVBTFXAABIAACOAABuBTVRBTKBAAA2BTUfBTTbBTOlAAIKBTQdAABGBTSjAAHaAACYAAHKAAC8BTjfBTibBTZZAAHwBThBBTcXAAFiBTedAABGBTgjAAHMAACYAACqAAHKBTnbBTmZAAHwAACsAACWBUwnBT_ZBTshAAD-BTulAAHSBT2fBTxRAACsBTzdAAA0BT1BAAHEAACeBT6RBT5BAAA2AAD2BT-VBT9XAAAyAACOAABuBUhBBUUhBUDlAAHSBUFfAABsBUPVBUIRAAA2BUOXBULbAAHUBUNdAAA0AAAkAAAUBUTXBUSdAAA0AAAkAAAUBUWlAAHSBUgVBUZRAAA2BUfXBUcbAAHUBUedAAA0AAAkAAAUAAIYBUvRBUsfBUllAAHSBUnhAABYBUrVBUqjAADQAACYAAIYBUurAAA-AADqAACqBVKZBVDhBVClBU1XAAAyBU9BBU4VAADeBU6fAABsBU8RAAA2AAIWBVBRBVAfAABYAAC8AAFyAAGIBVJlBVIbBVHjAAF8AACYAAHKAAGIBVaBBVRhBVOfAABsBVQRAAA2AACsBVTRAAA2BVZfBVYXBVXlAAHIAAGIAAAUAACsBVkRBVjfBVehAABYBVilBVhXAACOAAAUAAGIAAC8AACqBY5hBXgBBWRFBVqHAACcBV4RBVtfAABYBVvlAAFeBVxnAAFGBVzXAAFYBV3VBV2jAADcAAE2AABmBWCfBV7ZAAEyBV9lAAFcBWBVBWAjAADcAAE6AABmBWMlBWFnAAHSBWLZBWIVAADeBWKXAAAyAABoAACsBWQjBWPVAADcAABmAAE6BXJHBWmZBWVRAAC-BWXfAAF-BWZnAAD-BWlbBWilBWdVAAAcBWfXAAAyBWhjAAF8AADQBWkXAAAyAACOAAAoBWyfBWpRAABYBWrnAAHABWxbBWulAAD2BWwpAADgAAEuAAAYBXARBW5nBW2lAAD8BW4bAAHQAAAYBW_bBW8lAAD8BW-pAADgAAEuAAAYBXInBXDlAAHSBXHbBXGpAADgAAEuAAAYAACsBXTZBXMnAAD-BXSlBXPXAAAyBXRVAADeAABoAAGIBXbnBXWlAAHSBXaVBXZjAADcAAE6AABmBXflBXeXAADiAAAUAAGIBYIZBXjnAAD-BX1HBXmFAACcBX0bBXzfBXqRAABYBXyVBXtlAAAcBXvXAAAyBXxrAAFCAADUAABqAAC8AAAoBX9lBX4XAAAyBX8RBX7VAADeAABoAAFyBYHfBYARAABYBYGFBYFVBYEXAAAyAAFyAABmAAGIAAD2BYgFBYLHAACcBYXRBYOfAABYBYWlBYRnAAHSBYTVAADeBYVXAADiAABoAAD2BYfVBYalAADeBYefBYdjAADcAAE6AAD2AABqBYsHBYlfBYkRAABYAACqBYrnBYqpBYpbAADgAAAYAABaAAC8BY0nBYzRBYwfAABYBYylAAHSAAD2AACqBY4RBY3fAABYAAC8AACqBZxHBY8FAACcBZwnBZdBBZKZBZBRAAC-BZDfAAHABZFlAAHSBZJVBZIXAAAyAACOAABuBZMfAAHABZSRBZRpBZQbAAHQAAAYAADsBZcbBZbVBZWlAAAgBZapBZZXAAHUAACOAADsAABuAAAYBZpZBZofBZhRAACsBZjlAAHSBZnVBZmXAAAyAAGuAABqAABsBZvfBZuRBZtbAAHWAAAYAACqAABsAADMBZ1nBZ0lAAHSAACEBadFBaIBBaHlBZ-RBZ7XAAFYBZ9VAAGkAABoBaAfAAFcBaGbBaFZBaEVAAAcAABuAACsAACWAACEBaURBaTfBaSlBaNXAACOBaRjBaQbAAHaAAHKAACYAACEAABsBacfBabVBaaZBaZXAAAyAAFyAADCAABqAABsAADMBfehBd1DBboFBajHAACcBa5BBamfAABsBayRBapZAACqBarnAADMBatXAAFYBaxVBawjAAGoAAHmAADGBa0nAADMBa4ZBa3pAAIeAAHuAACsBa7nAADMBbXRBbOfBbHZBbAXAAAyBbCdAAEwBbGjBbFbAAHaAAC6AAHmBbNbBbKXAAG4BbMjAAHaAAHmAAB2BbSZBbRlAAGyAAD2BbWbBbVlAAGyAAD2AAB2BbhfBbcZBbbXAAAyAAFyBbgbBbfrAAG0AAIMAAB2BbnZBbmbBbllAAGyAAD2AAC6AACsBciHBbrnAADABcHRBb8BBbvZAAC-BbxfAABsBbzXAAFyBb7bBb2dAACeBb6jBb5VAAGoAADGAAGmAAB2BcGfBb_ZAAC0BcFbBcCXAAB8BcEjAAHaAAHmAAB2AAC8BcVfBcKBAABsBcUZBcTbBcOXAAAyBcQlAACEBcSrAACKAADUAAC6AACqBchZBcgbBcfjBcalAACEBcepBcdXAAAyAACOAAHuAAH4AAC6AACsBdEZBc3nBcsRBcnfAACsBcplAAHSBcrBAADCAAD2BcudAAA0BcwlAAHSBc0fBczBAABsAACeBc2XAAAyAACOBc7fBc6dAAEwAAAuBdBRBdAlBc_dAAEwAAAuAAGIBdDXAAAyAAIWBdWnBdVbBdUXBdNfBdKRAAHWBdMdAAA0AAAkBdRBBdQVAAHUAADGBdTrAAA-AADqAAAUAAB2BdmfBdlXBdkbBdjdBdeRBddlAACOAAGIBdirBdhBAABsAACqAAA8AAAkAAB2AAAUBd0RBdzBBdyVBdxdBdwXBdvbBdulAAGuAAGIAAB2AAAUAAAkAADGAAC8AACsBepHBd4FAACcBeoZBeVnBeIBBd9RAAC-Bd_fAAHABeHjBeClAAHCBeEdAAA0BeGXAAAyAACOAAH4BeURBeLfAACsBeTjBeOlAAHCBeQdAAA0BeSXAAAyAAHIAAIuAAA2BenbBeeBBeZRAAC-BedfBecdAAEwAAH0AAH-BemfBelRBeiXAAAyBekjAAHaAAHmAAA2AAC8AAAoAACaBetZBesXAAAyAAFiBfdFBfEBBfDXBeyRAAFYBe8fBe1lAAFcBe7VBe6bBe5nAAC8AAHqAAB2AABEBfCnBfBbBfAlAAHSAAIKAAB2AACsAAFiBfcRBfTfBfSbBfRVBfKnAAHWBfMjAADQBfQXBfPlAACOAAE6AAE2AADGAAB2BfbXBfabBfZlBfYnAAHSAAHEAAD2AAB2AAFiAAA2AACaBg6nBgLHBfiFAACcBf4ZBfvRBfmBAAC-BfolAAHSBfuVBfrfAACsBftXAAAyAADiAADGBf3fBfylAAHSBf2VBf1XAAAyAADiAADGAABYBgEfBgDbBf8lAAHSBgCVBf_BAAHABgBRAAHWAACqAADGAAB2BgKRBgJBBgIbAAHQAAB2AAEyAABYBg3DBgiZBgPlAAHSBgZRBgYVBgTfAACsBgXBBgWXAAAyAADiAAD2AADGBghfBggVBgfBBgeXAAAyAADiAAD8AADGAABYBgklAAHSBg2VBgvBBguFBgtbBgqRAADSBgsfAAC8AABYAAB2AAGaBg1RBg0fBgzbAAHWAAB2AAD2AAD8AADGBg5lAAHSAACEBiCZBhVHBg-FAACcBhIRBhHbBhCBAAC-BhGjBhFfAAHaAAC8AACYAAC6BhUfBhTbBhSVBhRBBhOlAAAcBhQXAAAyAADiAAFGAADGAAC6AABYBh_DBhsRBhlFBhaBAACqBhkbBhjVBhgfBhfjAADQAACYBhiXAAAyAAFuAADGAAC6BhrlBhqbBhpjAAF8AACYAAC6AAGIBh-fBh7FBh4BBh3bBhylAAFcBh2VBh1XAAAyAADiAADGAAC6Bh6XAAAyAAFyBh9XAAAyAAFmAABYBiBXAAAyAAFiAAD-BrDTBmkhBk1DBjiHBinnBiKFAADMBiYBBiNfAABsBiPRAAA2BiRZAAD-BiXVBiUlAABEBiWXAABIAACOAAGABiaZAAD-BimRBidfAABYBilVBiglAABEBikpBijbAADgAAAOAAAQAAGAAACqBjDfBiqBAABsBisRAABYBi6ZBivFAACaBi5bBiyrAABKBi4VBi1lAABEBi3XAABIAADUAAFaAAASBjCbBjBVBi-lAABEBjApAADgAAAQAAGAAAAOBjVZBjGFAACaBjUBBjJRAAA2BjTbBjSVBjNlAABEBjPrAABKBjRXAABIAACOAAHYAAASAAC8BjhRBjYBAAA2BjgVBjblAABEBjfbBjepAADgAAAQAAAOAAGAAACsBj6FBjlnAADMBjnZAACaBjvRBjqfAABYBjuVBjtjAADcAAEQAAGABj5fBjyBAABsBj4VBj3bBj2pAADgAAAQAAAOAAGAAACsBkQZBj9nAAD-BkFBBkElBkBXAADiBkDVAADeAAGQAAGIBkPfBkIRAABYBkObBkNVBkMlAADeAAGIAAFaAAASAAC8BkmBBklVBkgnBkVRAAA2BkfXBkYlAADeBkebBkbfAABsBkdpAADgAAAQAAAOAAAUBkiRAAA2BkkfAABsAACsAAGABk0RBkpfAABYBkznBkypBkxVBkwrBkvbAADgAAAOAADqAAGAAAAQAAC8AACqBlrZBk4nAAD-BlWHBlJBBlIFBk9fAAEyBk_RAACqBlHVBlClAADeBlGbBlFXAAAAAACOAAASAAHYAAAMBlVFBlUfBlRVBlOlAADeBlQjAADcAAEQBlTRAABYAABqAAEeAAAMBlqFBlhBBlafAAEyBleVBldjAADcAAEQBlgRAACqAAHYBlpfBlkRAABYBloVBlnjAADcAAEQAABqAAEeAAAMBmjFBmenBmJHBl6BBlxRAAFGBlzfAAC8Bl5VBl2lAADeBl4XAAFmAACOAAGABmIVBl9lAADeBmHRBmAfAABYBmGpBmDXAAAIBmFbAADgAAAOAAAQAAEWAAGABmVBBmUVBmNRAAFGBmTXBmQlAADeBmSjAADcAAE6AAA4AAGABmdRBmYfAABYBmcVBmbjAADcAAIuAAGAAAEWBmiVBmhjAADcAAEQAAGAAAAMBo8DBo7nBm8FBmtHBmqZAACaBmsbAACwAAAOBmvZAACaBm5RBmyfAAH-Bm4pBm1BAAA2Bm3bAACwAAAOAAAQBm7bAACwAAAOBnuHBndBBnSfBnBRAAA2BnDZAAHEBnRVBnGXAABIBnQbBnJlAABEBnPpBnMdAABGBnOjAAHMAACYAAAQAAAOAAGABnURAAA2BncVBnbbBnYXAABIBnalAABEAACOAACWAABuBntfBnkRBnhZAACsBnjbAAHWAAAOBnsVBnrZBnoXAABIBnqlAABEAAHoAACqAAFaAADYBoaZBoFfBnyRAACsBn0BAAHEBoEVBoDXBoCbBoBdBoAjBn_lBn-pBn9rAACSAADwAADsAAD4AACYAACeAAFWAAFyAAFaBoZBBoIRAAA2BoYVBoXXBoWbBoVdBoUjBoTlBoSpBoRrAACSAADwAADsAAD4AACYAAIUAACWAAHsAABuAADYBoyBBoxXBowpBohfBogjAAHGAACYBojRAAA2BovVBoubBotdBosrBorjBoqlAACSAAD4AACYAADwAAAkAAAOAABuAAAQAAAUBo6RBo5fBo4VBo3bAAHWAAAOAAGAAADYAACqAABwBrCFBrBnBpyHBpXZBpMBBpDRAACqBpFfAAC8BpLVBpIXAAAUBpKlAAGIAACOAABuBpWfBpPRAACsBpVVBpSXAAAUBpUlAAGIAAGuAABqAABsBpnBBpafAAC8BpmpBplVBpkbBpflAAAGBphRAADSBpjXAAAIAACOAAAOAAGAAAAQBpxpBpwVBpvRBpufBptbAAHWAAAOAABsAAEWAAGAAAAQBqiBBqJZBp2fAAC8Bp4RAACqBqIVBqHjBqGXBqFbBqEdBqDlBqCpBqBrAACSAACKAADsAACEAACAAACWAAB8AACYAABuBqhVBqgpBqNfAAC8BqTRBqSXBqRbAADSAAAOAAA4BqfXBqebBqdjBqcdBqblBqarAACSAACKAACEAACAAACYAAAOAAA4AAAQAAGABqsRBqrfBqmZAACsBqqVBqpjAADQAACYAAGAAABsBrAfBq_ZBq-VBq9XBq8jBq7bBq6dBq5lBq4pBq3rAACSAACKAADsAACEAACeAAGqAACYAAFyAABqAAEWAABsAABwAAAMBvthBtwDBtvZBsUnBrJFAADMBrxRBrcHBrNBAADCBrPfAACsBrbjBrSlAACEBrapBrZVBrYXBrXbAAC4AAC6AADEAADGAAEMAAEKBrefAACsBrgBAADCBrwXBrvVBrudBrtbBrsjBrrlBrqpBrprAACSAADqAAEMAAD2AAEKAAC6AADyAADGAAGOBsTBBr0fAABsBsCHBsBjBr4lAACEBsApBr_VBr-XBr9bAAC4AAC6AACOAADGAAH2AAH4BsSXBsRjBsQdBsPVBsObBsNlBsMpBsLrAACSAAIyAAH2AAIwAAC6AADGAADyAAH4AAGOAADOBs6FBslHBsgRBsZBAACqBsfbBscXAAAUBsedAAAkAAC2AAASBskfBsjpAAIeAAAWAADWBszfBsybBspBAABsBsxjBssRAAHaBswdBsvpAAIeAAAWAACeAAEQAAASBs5RBs4bBs3pAAIeAAAWAAASAADWBtUHBtPRBtIBBtHbBtAfAABsBtGVBtDXAADaBtFjAAGoAAEQAADGAAASBtOfBtNbBtMjAAHaAAEQAAASAAC8BtTfBtSBAABsAADOAADWBtifBthbBtgdBtfXBtcRBtbjAAHaAAEQBteBAABsAADOAAGOAAAuAAASBtuRBttBBtsbBtrdBtqXBtplAAGuAAGIAAGOAAAuAAASAAC8AADWAACmBvsFBulHBukZBuLnBuABBt3RAACqBt5fAAC8Bt_VBt8XAAAUBt-lAAGIAACOAADGBuKRBuDfAACsBuFXAAAUBuJjBuIlAAGIAAHIAAHGAAA2BuXBBuORAACqBuWfBuVbBuSrAADqBuUpAABaAAAWAAASAADWBujfBuibBuhVBucXAAAABugjBufRAADQAAA2AAEQAADGAAASAAEeAACmBvTnBvSZBu9BBuqfAAC8BusRAACqBu8VBu7jBu6bBu5XBu4dBu3lBu2pBu1rAACSAAIcAAH2AAIKAABUAAFiAAC6AAH4AADGBvRRBvAfAACsBvQXBvPbBvOlBvNdBvMVBvLjBvKpBvJrAACSAADqAAIoAAIuAADGAABUAAD2AAC6AAFiAAA2AACmBvrbBvqVBvjfBviZBvhdBvgjBvbRAADQBvfBBvepAABaAAAWAAA2AAEQAABUAACmBvpRBvoBBvnZAACqAACmAAEeAADWAADGAAASAAAMByFnBxAFBw_ZBwIHBv9RBv0BAACqBv8VBv3XAAAUBv5fAACsBv7lAAGIAADiAADGBwHfBwGVBwFpBwCXAAACBwElAAAEAADiAADsAADGAABYBw0DBwffBwMRAACsBwOBAAC8BweVBwdXBwcpBwbbBwadBwZjBwYlBwXrAACSAAD0AAD8AACYAACeAAC6AADsAAFyAADGBwzRBwiBAACqBwyVBwxXBwwpBwvbBwudBwtjBwslBwrrAACSAADqAAD2AACYAADuAAC6AADsAAFuAADGAABYBw6fBw3RAACsBw5BAAC8AAA2Bw-RBw9BAACqAABsAABYAACmByEZByDDBxkRBxFfAACsBxjBBxSHBxRVBxKXAAFyBxQbBxPjBxOlAADkAADiAACYAAC6AADGBxiVBxhXBxgpBxfbBxedBxdjBxclBxbrAACSAADwAAD4AACYAADyAAC6AADsAAGOAADGAADYByCfByBBBxwHBxvVBxubBxrlAADoBxtXAADmAADiAAC6AADGByAVBx_XBx-pBx9bBx8dBx7jBx6lBx5rAACSAADwAAD4AACYAADyAAC6AADsAAGOAADGAADOAABYAAAMAACmAABwCskNCTZJCCMLB5NTB0khByNnAABwBzTFByQZAACmBySDAAAMByyRByVfAABYByXBAADOBypHByaVAADGBycXAAGOByepAADsBygbAAC6ByidAADyBykjAACYBymlAAD4ByorAADwAACSByrVAADGBytbAAC6ByxlBywXAADiAADmAADoBzSfBy1BAADYBzHHBy4VAADGBy6XAAGOBy8pAADsBy-bAAC6BzAdAADyBzCjAACYBzElAAD4BzGrAADwAACSBzJVAADGBzRXBzMbAAC6BzOjAACYBzQlAADiAADkAAFyAACsBzVZAACmB0NHBziDBzdfBzaRAABYBzcBAABsAACqBzhRBzgBAAA2AAC8AACsBz4fBzlRAABYBz3BBzoVAADGBzqXAAFuBzspAADsBzubAAC6BzwdAADuBzyjAACYBz0lAAD2Bz2rAADqAACSAACqB0MRB0LBBz8VAADGBz-XAAFyB0ApAADsB0CbAAC6B0EdAACeB0GjAACYB0IlAAD8B0KrAAD0AACSAAC8AACsB0ZRB0QfAABYB0SVAADGB0UpAADsB0YXB0XlAADiAAAEAAACB0jBB0cVAADGB0iXB0hfB0glAADiAAGIAACsAAAUAACqB2iDB0nFAAAMB1vHB1CnB0rbAAASB0tVAADGB01fB0wRAADWB0yBAAEeB00ZAACmAACqB03ZAACmB05dAABUB07jAAEQB1BRB0-BAAA2B1ApAAAWAABaAADQB1EZAACmB1aBB1HRAAA2B1ZfB1KXAAFiB1MbAAC6B1OlAAD2B1QdAABUB1SVAADGB1UjAAIuB1WpAAIoB1YrAADqAACSAACsB1ufB1tRB1eVAADGB1gjAAH4B1ibAAC6B1kXAAFiB1mdAABUB1olAAIKB1qpAAH2B1srAAIcAACSAACqAAC8B1xZAACmB2LnB2ABB11fAAEeB13bAAASB15VAADGB1_XB18jAAEQB1-RAAA2AADQAAAAB2KRB2DfAADWB2FbAAASB2JrB2IpAAAWAABaAADqAACqB2XBB2ORAAA2B2WfB2VXB2SjAAHGB2UlAAHIAAGIAAAUAACsB2hRB2gfB2bVAADGB2fXB2elAACOAAGIAAAUAAC8AACqB2kZAACmB4AnB3bFB3CHB21fB2qRAADWB2sBAAC8B2ubAAASB2wdAAAuB2yXAAGOB20lAAGIAAGuB23bAAASB25dAAAuB27XAAGOB2_RB2-BAADOAABsB3BjAAEQAAHaB3IRB3FfAADWB3HBAADOAABsB3QBB3LfAAC8B3NbAAASB3PjAAEQAAHaB3SbAAASB3afB3VVAADGB3ZXB3YjAAEQAAGoAADaAABsB3xHB3kfB3fRAADWB3hbAAASB3jpAAAWAAIeB3mbAAASB3wBB3pjAAEQB3vRB3sdAACeB3upAAAWAAIeAAHaAABsB33RB30fAADWB32pAAAWAAIeB3_BB36bAAASB3-XB39dAAC2AAAkAAAUAACqB5MFB4lRB4EBAADOB4kfB4XHB4IXAAGOB4KjAAH4B4MdAADyB4OVAADGB4QbAAC6B4SlAAIwB4UpAAH2B4WrAAIyAACSB4ZjAAH4B4jlB4cpAAH2B4eVAADGB4gXAACOB4ibAAC6AAC4AACEAABsB47HB46fB45BB4qXAAGOB4sVAADGB4udAADyB4wbAAC6B4yjAAEKB40lAAD2B42pAAEMB44rAADqAACSAADCAACsB5LBB5KfB4_jAAEKB5JlB5CpAAEMB5EVAADGB5GXAADEB5IbAAC6AAC4AACEAACsAADCAADMB9thB7WDB5RFAAAMB5TnAABwB6jHB50BB5rRB5YfAABsB5aZAAEWB5cVAABqB5eXAAFyB5gjAACYB5ibAAGqB5kdAACeB5mlAACEB5opAADsB5qrAACKAACSB5tfAABsB5zZB5wVAAGAB5yjAACYAADQAACsB6OZB53VAAGAB55pAAAQB6NfB6IRB59XAAA4B5_bAAAOB6BjAACYB6DdAACAB6FlAACEB6HrAACKAACSB6KXAAA4B6MbAAAOAADSAAC8B6ifB6hRB6SVAABuB6UjAACYB6WXAAB8B6YbAACWB6adAACAB6clAACEB6epAADsB6grAACKAACSAACqAAC8B6_ZB6wBB6npAAAQB6pVAAGAB6rRAAEWB6tfAABsB6vbAAAOAAHWB6-fB6zpAAAQB61VAAGAB63bAAAOB69lB68RB67XAACOAAAIAADSAAAGAAC8B7LBB7CfAABsB7KRB7FVAABqB7JXB7IlAAGuAAGIAAAUAACsB7VRB7UfB7PVAABuB7TXB7SlAACOAAGIAAAUAAC8AACqB7YnAABwB9YFB8nHB78ZB7lBB7eRAACqB7gfAADYB7iVAAGAB7kbAAAOAAHWB7nXAAAUB7ppAAAQB75fB74RB7tVAABuB7vbAAAOB7xdAAAkB7zrAADwB71jAACYB73lAAD4AACSAAA2B77jAACYAAHGB8SfB7_BAADYB8RRB8CVAABuB8EXAAHsB8GbAACWB8IdAAIUB8KjAACYB8MlAAD4B8OpAADsB8QrAADwAACSAAA2B8mRB8lBB8WVAAFaB8YXAAFyB8abAAFWB8cdAACeB8ejAACYB8glAAD4B8ipAADsB8krAADwAACSAAHEAACsB85BB8qfAADYB80RB8tVAAFaB8vZAACqB8zXB8ylAAHoAABEAABIB84ZB83bAAAOAAHWAACsB9FfB9ERB89VAABuB8_bAACWB9DXB9ClAACOAABEAABIAAA2B9XRB9WZB9JVAAGAB9VXB9MbAAAOB9UlB9PpAAAQB9TdB9SjAACYAAHMAABGAABEAABIAAHEAAA2B9oHB9nZB9eRB9dbAAAOAACwB9mfB9hpAAAQB9lBB9kbAAAOAACwAAA2AAH-AACaB9sZB9rbAAAOAACwAACaB_dDB-oZB9xFAAAMB93nB90VAAGAB92jAAEQAADcB-NHB-CBB97RAAEWB-BfB9-VAAGAB-AjAAIuAADcAABYB-EVAAGAB-MRB-HXAAA4B-LlB-KjAAE6AADcAADeAAFGB-dBB-QVAAGAB-clB-TRAAEWB-bfB-WpAAAQB-aXB-ZbAAAOAADgAAAIAABYAADeB-nRB-mfB-hVAAGAB-llB-kXAACOAAFmAADeAAC8AAFGB_cnB-_HB-sFAAAMB-2BB-vfAAEeB-1RB-yVAABqB-0jAAEQAADcAABYB--fB-7VB-6RAAHYAACqB-9jAAEQAADcAAEyB_NBB_CFAAAMB_EfAAEeB_IVB_HRAABqAABYB_MlB_LjAAEQAADcAADeB_PFAAAMB_bfB_aRB_TVAAHYB_ZlB_WbAAASB_YXAACOAAAAAADeAACqAAEyAAD-CAxHCAaFCAFZB_wBB_jRAACqB_vfB_mnAAC8B_opAAAQB_qVAAGAB_srAADqB_ubAAAOAADgAABYB_yVAAGAB_4nB_3RB_2fAACsAABsAAA2CAERB_7XAAAUCADlB_-bAAAOCACfCABpAAAQAADgAABsAADeAAA2CAZnCASBCAJfAAC8CARRCAMbAAASCAOVAAFaCAQlAAGIAADeAABYCAUlAAGICAYXCAXVAAGQAADeAADiAAD-CAwnCAvZCAoRCAffAACsCAnBCAiVAAGACAkbAAAOCAmpAAAQAADgAABsCAufCArVAAGACAtjAAEQAADcAABYAACaAADMCBtnCBSfCBBZCA2RAACsCBABCA5VAAGACA_lCA8bAAAOCA-pAAAQAADgAABEAAA2CBRFCBEBAAC8CBQRCBHbAAASCBJVAAHYCBPlCBOrCBNXAACOAABIAABKAABEAAA2AACaCBsBCBrRCBeZCBXbAAAOCBZVAAGACBdlCBcpAAAQAADgAABECBqFCBhbAAASCBprCBkVAAFaCBolCBnXAADUAABIAABEAABKAACaAABYAABsCCLFCB-BCB9ZCByRAACqCB8fCB1VAAGACB7lCB4pAAAQCB6bAAAOAADgAABEAABYAAD-CCKfCCJRCCIZCCDVAAGACCHlCCGXAACOAABIAABEAAD-AAA2AABsAADMCJyTCEzhCDYnCCRZAAD-CC_HCCWDCCVXAAFiAAAyCCqRCCZfAABYCCdFCCcXAAFmAAAyCChBCCgXAAFyAAAyCCjbAAC6CCplCCmVAADGCCoXAADiAAAyAAFcCCyFCCtlAAGICCvbAAC6CCxjAACYAAF8CC-BCC1bAAC6CC3VAADGCC7fCC6XAAFuAAAyCC9jAACYAADQAACqCDXFCDORCDDfAABYCDFbAAC6CDHVAADGCDJBAAFGCDNlCDMXAADiAAAyAAAcCDQbAAC6CDWBCDTjAACYCDVfAAC8AAHaAAC-AACcCEIHCDdDCDclAACEAAHSCDzZCDylCDhVAADGCDpBCDkRAAD8CDmfAAD2CDobAAB2AAHWCDrFAAGaCDtbAAB2CDxRCDwfAABYAAC8AADSAAHSCEHlCD-RCD3fAABYCD5VAADGCD7BAAD8CD9XAADiAAAyCEAVAADGCEGfCEDBAAD2CEFXAADiAAAyAACsAAHSCEyFCEdZCESfCENRAABYCEPBAAEyCERbAAB2AAHQCEUbAAB2CEclCEXVAADGCEbBCEaRAACqAAHWAAHAAAHSCEnRCEgfAABYCEmlCEjVAADGCElXAADiAAAyAAHSCExBCEwlCErVAADGCEvfCEuXAADiAAAyAACsAAHSAAC-AACcCGdDCFqHCFnZCE4FAACaCFSBCE7RAAA2CFFfCE-XAAFiCFAbAAB2CFClAAD2CFEnAAHEAAHSCFHbAAB2CFJVAADGCFRnCFQjCFNXAAE2CFPlAAE6AACOAADQAAHWCFUXAAFiCFmRCFdfCFYnAACsCFabAAB2CFclAAIKAAHSCFllCFgVAABECFibAAB2CFknAAHqAAC8AAFcAAFYCFpXAAFiAAAyCGcFCFtZAACaCGBnCFwbAAAoCF6BCFzfAAC8CF1RAAA2CF5XCF4jAAHmAAHaAAAyCGARCF9fAAH-CF_dAAH0AAEwAAC-CGPBCGERAAA2CGOfCGHjAAIuCGNlCGMdCGLXAAHIAAAyAAA0AAHCAACsCGbRCGafCGTjAAH4CGZlCGYdCGXXAACOAAAyAAA0AAHCAAHAAAC-AACcCIrFCHyHCHRZCHAnCGxfCGkRAACsCGmBAAC8CGoVAADGCGqdAAAkCGsXAAAUCGubAAB2CGwlAAGIAAGuCGzXAAAUCG1bAAB2CG3dAAAkCG9RCG6rAAA8CG8BAACqAABsCG_lAAGIAACOCHCbAAB2CHEXAAAUCHMfCHJBCHIrAADqAAA-CHLVAADGAAHUCHQRCHPdAAAkAAA0AAHWCHfnCHcfCHXRCHWXAAIWAAAyCHZlAAGICHbdAAAuAAEwCHedAAAuAAEwCHrRCHqdCHplCHmfCHlXAACOAAAyCHoBAACeAABsAAHSAAA0CHxfCHwlCHvBAAD2AADCAAHSAACsCIqnCIPRCICfCH3ZAACsCH5bAAC6CH7jAAH4CIBlCH-pAAHuCIAXAACOAAAyAACECIOBCIFZAACqCIHbAAC6CINXCIMlCILrAADUAACKAACEAAAyAABsCIbBCISfAAC8CIaZCIVbAAB2CIZXCIYjAAHmAAHaAAB8AAC0CIpZCIofCInXCIgbAAB2CImdCIjjAAGmCIlVAADGAAGoAACeAAFyAABsAAC-AADACJxHCJcBCJbnCJARCI3fCIyZAACsCI0bAAC6CI2lAAD2AAGyCI9ZCI6bAAB2CI8rAAIMAAG0CI_XAAFyAAAyCJKfCJHZCJEbAAB2CJGlAAD2AAGyCJJlAAD2AAGyCJSZCJNbAAB2CJRXCJQjAAHmAAHaAAG4CJaXCJZdCJWjAAHmCJYbAAC6AAHaAAEwAAAyAADMCJwfCJlRCJknCJhZAACsCJjpAAHuAAIeAADMCJvZCJunCJtXCJqVAADGCJsjAAHmAAGoAAFYAADMAACqAABsAACcCOsDCLZhCKiHCKfnCJ4FAADMCKOBCKDRCJ8fAABsCJ-VAABqCKAZAADCCKCXAAFyAAAyCKFfAABsCKHlAACECKNXCKKjAACYCKMbAAHKAAHaAACOCKQlAACECKaRCKZfCKUbAACWCKWZAACsCKYVAABuAAAcAAFcCKeXCKdVAABoAAGkAAFYCKhlAACEAAHSCLYFCKlnAADMCK5BCKuZCKpfAABsCKrRAACqCKtbAAAYAAHWCKwfAABsCK4RCK3lCK0VAABqCK2XAAGuAAAyAAHSAACsCLNZCLMfCLHRCK-bAAAYCLAVAABuCLGlCLDpAADsCLFXAACOAAHUAAAgCLJpAADsCLLbAAAYAAHQAAHACLXRCLWfCLVlCLSVAABuCLUXAACOAAAyAAHSAAHAAAC-AACcCMzBCMMZCL1FCLqHCLjnCLgRAACqCLifAAC8AABYCLlRAACqCLpfCLolAAD2AAHSAABYCLyfCLtnAAC8CLvpAABaCLxbAAAYAADgCL0RAACqAABYCMLHCMARCL5VAABqCL_lCL8fAAD2CL-jAAE6AADcAADeCMKfCMDlAAD2CMJnCMIVCMHXAABoAADiAADeAAHSAABYAACcCMynCMhHCMalCMRfAAD2CMZRCMUFAAGICMWVAABmCMYXAAFyAAAyAABYCMgXCMdRAAFyCMfVAABoAADeAAAyCMxFCMkbAAAoCMmfAAC8CMwRCMpVAABqCMvlCMuXCMtrAADUAAFCAAAyAAAcAABYAACcAAD-CODFCNMHCNDZCM8nCM5lAAGICM7XAAAUAADiCNClCM_VAABmCNBjAAE6AADcAAHSCNLnCNGlAAGICNKXCNJVAABoAADeAAAyAAD-CNwZCNlfCNYRCNRnAACsCNXlCNUbAAAYCNWpAAEuAADgAAHSCNgnCNbbAAAYCNflCNepAAEuAADgAAD8CNklCNjbAAAYAAHQAAD8CNvRCNunCNpbAAAYCNtlCNspAAEuAADgAAD2AAHAAABYCOCRCOBfCOAnCN1bAAAoCN5lCN4XAACOAAAyCN_VCN-XCN9jAADQAAF8AAAyAAAcAAD-AAF-AAC-COrHCOeRCOVfCOMlCOJjAAE6COLVAABmAADcCOUnCOPZAACsCOTVCOSXAABoAAAyAADeAAHSCOdZCOclCOZVAABmCObjAAE6AADcAAFcAAEyCOqfCOplCOonCOnXCOkVAABmCOmjAAE2AADcAAFYAAFGAAFeAABYAACcCSGFCQrHCPknCPLZCO8BCOzRAACqCO1fAAC8CO7hCO4lAAGICO6XAAAUAACOAABYCPGhCPFRCPAfAACsCPCXAAAUCPElAAGIAAHIAAA2CPKfCPJRAACsAAA2AABsCPThCPOlAAGICPQbAAHKCPSjAACYAAF8CPVlAAGICPjXCPcBCPZRAAFyCPbfAAC8AABYCPiVCPhfCPgRAAIWAAA2AABsAADeAAAyCQWZCP1BCPoRAACqCPsfCPrrAADqAAA-CP0lCPzhCPwVAAIYCPyjAACYAADQAABYAAHSCQDhCQClCP5VAAIYCQBRCP8XAAAUCQAbCP_dAAAkAAA0AAHUAAA2AAHSCQVlCQUfCQLVCQIXAAAUCQKdAAAkAAA0CQTRCQOXAAAUCQSbCQRdAAAkAAA0AAHUAAA2AABsAAHSCQqhCQplCQifCQfRCQcVAABuCQeXAACOAAAyCQhBAAD2AAA2CQoRCQndCQmBAACeAAHEAAA0AACsAAHSAAD-CRzhCROnCRBRCQ0fCQxbAACWCQzZAACsAAHwCQ2bAAHKCRAZCQ5BAACqCQ_XCQ-dCQ9jAACYAAHMAABGAAFiAAHwCRNBCREfAAC8CRGbAAHKCRMlCRLdCRKjAACYAAHaAABGAAIKAAA2CRylCRdRCRWfCRTVAABuCRVXAACOAABICRcBCRbdCRaZAACqAAHwAAA0AAHACRxBCRwdCRlfCRkZCRjrAAIaAAA-AAHwCRvrCRuZCRpVAAIYCRtXCRsjAACYAADQAABIAACsAAA-AAA0AAA2AAHSCR9BCR8nCR7ZCR4fAAC8CR6RAACqAABYAAHwAADACSFfCSERCSDnCSCZAACsAAHwAADAAAA2AABsCTYHCS_hCSunCSfRCSQfCSNbAACWCSPZAACsAACaCSWBCSVZCSUXAAFyAAHOAACaCSeZCSdXCSabAAHKCScjAACYAAHMAAHOAACaCStBCSofCSjbAAHKCSnZCSmrAADqAAE0AACaCSqbAAHKCSsjAACYAAHaAAA2CS4BCS3dCSyRAACeCS2fCS1lAAD2AAHSAAH-AAA0CS-fCS9RCS8bAACWAACwAAA2AAC8CTPBCTOnCTNZCTIRCTFfAACsCTHXAAFyAAHOCTMfCTLlAAD2AAGyAABYAACaAADMCTXfCTWRCTVnCTUZAACsAACaAADMAAA2AABsAACcCnvLCfiTCaZDCWOhCUnFCTgnAADMCTiZAACaCUCRCTlfAABYCTnBAAA2CT5HCTqVAAE8CTsbAAE-CTuXAAFiCTwdAABUCTyjAAEGCT0lAACECT2pAAEICT4rAACKAACSCT7VAAE8CT9bAAE-CUBlCUAXAADiAADmAADoCUYHCUXfCUGBAABsCUIVAAE8CUKbAAE-CUMXAAFiCUOdAABUCUQjAAEGCUSlAACECUUpAAEICUWrAACKAACSAACsCUmfCUbBAABsCUdVAAE8CUlXCUgbAAE-CUijAAEGCUklAADiAADkAAFyAACsCVVHCU6BCUrRAAA2CUtfAABsCU1nCUwVAAF4CUybAAASCU0jAAEQAADQCU5ZCU4bAAAOAAHWAACsCVGnCU9VAAF4CU_ZAAD-CVFRCVCfAABYCVErAACKAAIaAACqCVQZCVJVAAGACVLbAAAOCVPRCVOfAABYAAC8AADSCVUfCVTRAABYAACqAAC8CVrZCVYnAAD-CViBCVbVAAGACVdfAABsCVfRAAA2CVhbAAAOAAHWCVqfCVlRAABYCVnVAAGACVpbAAAOAADSAAC8CWDnCV4BCVvVAAF4CV3XCVyfAABsCV0RAAA2CV2jAAEQAADQAAAUCWCRCV7fAABYCWBrCV-VAAF4CWApAAAWAABaAADqAACqCWJBCWGfAABsCWIRAAA2AACsCWNRCWMfAABYAAC8AACqCXoFCWrHCWmnCWTbAAASCWVVAAE8CWffCWYRAAH-CWaBAAC8CWcdAAAuCWerAAA8AACkCWhdAAAuCWlRCWkrAAA8AACkAACgCWoZAACaCWqXAAFiAAI0CXFBCW2nCWvfAAC8CWxRAAA2CWzbAAASCW1jAAEQAAHaCW4RAAA2CXCfCW7ZAACaCXBXCW-jAAEKCXAlAAHIAAD6AAI0CXEZAACaAACsCXnfCXSRCXJnAAH-CXLZAACaCXNjAAHeCXRXCXQlAACOAAD6AAI0CXUZAACaCXenCXXbAAASCXZVAAE8CXdXCXcjAAEQAAIiAADaCXmXCXlrCXiVAAE8CXkjAAIkAAIiAACkAAFyAACiCYsHCYXnCX8fCXvRCXurAAIIAACkCXzVCXylAABEAAD6CX1bAAASCX7lCX4BAAD2CX6ZAAHqAACqAAD6CYGVCX_dAABQCYBZAAGACYFRCYErAABSAACkAACgCYSRCYJBAAA2CYLbAAASCYNpAAAWCYRZCYQlAAHqAAD6AABaCYUbAAASCYWjAAEQAADQCYfRCYaBAAA2CYefCYdlAAIKAAD6AAC8CYpfCYiXAAFiCYoZCYlbAAAOCYnVAAGAAAImAAI0CYrXAAFiAACMCZinCZBZCY4fCYxRAACsCYzBAAHECY1VAAGACY3jAAEQAAIiCZABCY7RAAA2CY9bAAAOCY_jAAEQAAHaAACiCZVBCZUXCZJfCZGjAAEQCZIlAAHIAAD6CZTrCZSdCZNjAAEQCZPRAAA2CZRVAAB6AADQAAAkAACkAAAUCZhRCZgfCZZbAAASCZbVAAHYCZfXCZelAACOAAD6AAAAAACiAACqCaGZCZ1BCZ0lCZnRAAA2CZvfCZqXAAHICZsVAAGACZubAAAOAAImCZzXCZybAAAOAAHWAACMAAD6CaFfCZ4VAAGACaElCZ_RCZ8XAACOCZ-bAAAOAAImCaDXCaCbAAAOAADSAAFyAAD6AACiCaQBCaPXCaOlCaLfAAHICaNRAAA2AACsAAD6AAAUCaYfCaXRCaWXCaVlAACOAAD6AAAUAACqAACiCdXhCbOnCadZAAD-Ca1FCaqBCahRAAFGCapHCakfAAC8CamVAAF4CaojAAEQAADQAAA6Ca0HCatXAAFmCazRCawfAABYCaylAAGIAAIsAAGwAAA6CbNHCbGBCa9fCa6RAABYCa8XAAFuAABACbBRCbAXAAFyAABACbDVAAF4CbFjAAEQAADQCbMRCbJfAABYCbLpAAAWAABaAACqAAA6CcwFCcHBCbcZCbbHCbUfAAEyCbWRAACqCbYVAAGACbabAAAOAAHWAAA6CbyRCbffAABYCbxHCbiVAAFaCbkXAAFyCbmbAAFWCbodAACeCbqjAAESCbslAAD8CbupAAEUCbwrAAD0AACSAAA6CcGfCcFHCb2VAAFQCb4XAAFuCb6bAAFMCb8dAADuCb-jAAEKCcAlAAD2CcCpAAEMCcErAADqAACSAAA6AACsCcVZCcUHCcLXAAAUCcPfCcORAABYAAGwCcRVAAGACcTbAAAOAAEOAAA6CcjRCcYfAABYCcilCcbXAADiCcdVAADeCchbCcgpAADgAAGCAAEOAAIsCcvfCcuXCctHCcoVAAGQCcqbAAGMCcslAADiAAGYAAA6AAGwAACsCdWHCdJBCc8RCc3ZCc2rAAD0AAICCc5fAABYCc7XAAFyAABACdEfCdBZCdArAADqAAICCdDXAAFuAABACdIZCdHbAAAOAAHWAACsCdRZCdQfCdNRAABYCdPbAAAOAADSAAC8CdVfCdURAABYAACqAAC8AAA6CexnCewHCd5FCduBCddfAAC8CdlRCdgZAACqCdibAAASCdkrAAA8AACkCdtXCdoVAAGQCdqZAAAUCdsjAAEQAADQAACMCd2ZCdxXAAAUCd1RCd0fAACsAABsAAGwCd4lAAGIAAD6CedBCeOZCeDRCd-fAACsCeAbAAAOCeCrAAIMAACkCeJfCeGbAAAOCeIlAAD2AAD6CeLbAAAOCeNjAAEQAAHaCeSfCeRlAAD2AAD6CeWRCeVXAAFyAABACecXCeZjAAEQCebbAAASAAHaAABACenZCemfCehRAACsCejVAAGACeljAAEQAAGoAABsCevRCeufCerbAAASCetpAAAWAAIeAABsAACqAAA6CfhFCfKBCfJHCe-ZCe3RAACqCe7fCe6rAADqAACkCe9XAAAUAACMCfCRCfBXAAFyAAI0CfIfCfHXCfGlAAD2AAD6AAI0AACsAAA6CfgHCfXZCfOXAAAUCfWfCfVRCfSVAAGACfUbAAAOAAImAAGwAABsCffRCfefCfdXCfclAACOAAD6AAI0AABsAADCAAA6AADMCj2ZChbHCfoFCfnXAAAUAABgCgenCgFRCfsfAACsCf2BCfvbAAAOCfzhCfyXAAFyAABgCf1rAAIMAACkCf4bAAAOCgAhCf9DCf8rAACKAAGiCf_jAAEQAAHMCgElCgDpAAAQAADgAAD6CgXfCgIbAAAOCgShCgNBCgMrAADqAAGiCgRDCgQrAACKAAGiAAA2CgWlCgVpAAAQAADgAAD6CgdhCgabAAAOCgcjAAEQAAHaAABYChKDCgzhCgqRCglBCgkXAAFyAABgCgpfCgoXAAB8AABgAAC8CgwfCgtBAABsCgvrAACKAAGgCgyrAACKAAGeChDRCg2VAAGAChClCg7BCg6XAAFyAABgCg9bAAAOChBXChAfAACOAAC8AABgAADeChJfChIBChHlAAD2AAD6AAFGAABYChUBChPRChOdAACeAAAsChTfChSrAADqAAICAAH-ChaRChZfChYbAAAOAACwAAC8AAA2Cj1DCishCh1nChsRChhFAADMChjfAACsChlBAADCChnVAAGAChpbAAAOChrjAAEQAAG-Ch0BChvfAABsChxbAAAOChzjAAEQAAHaAAECCiPFCh-BCh5fAABsCh7RAACqCh9bAAAOAAHWCiORCiLfCiCVAAGACiEbAAAOCiGpAAAQCiKXCiJlAACOAAGcAABgCiNbAAAOAAG6AAECCihBCiSVAAGACiglCiVfAABsCiZRCiYXAAGuAABgCifrCieXCidbAAAOAAHWAABgAAA8AAGICirRCiqfCilVAAGACiplCioXAACOAABgAAGIAAC8AAECCjSRCi7nCiwfAACsCi6BCizbAAAOCi1VAAGACi5lCi4pAAAQAADgAADeAACiCi9VAAGACjRlCjMBCjBFAACqCjLXCjKrCjJdCjGbAAAOCjIpAAAQAADgAAAuAAA8AABgCjQfCjPXAACOAABgAACiAADeCj0fCjzBCjaFCjXpAAAQCjZbAAAOAADgCjknCjdVAAGACjjlCjgbAAAOCjipAAAQAADgAADeCjylCjxXCjwdCjpVAAF6CjvrCjsbAAAOCjupAAAQAADgAAA8AAAuAABgAAD6AAECAABYAAA6CmihCl3DCkeFCj7nAADMCkNfCj-BAABsCkIRCkHXCkCHAAB8CkEVAAIOCkGlAACOAAGcAABgCkMHCkLrAACKAAByAAECCkdRCkYBCkXXCkSHAAFyCkUVAAFaCkWlAAGuAAGcAABgCkcHCkbrAACKAAByAAG8AACsCkwHCknfCkkRCkjXAAB8AABgCkmBAABsAACqCkrRCkqrAACKAAByCkvnCkurAACKAAByAACsClenClFBClEXClDdClCrCk_lCk4jAABWCk6RAAGuCk8fAABsCk-VAAB6AADQClBVAAB6AAGcAAByAAAkAAAUCldRClQfClPXClOdClLVAAB6ClNlAACOAAGcAAAkAAAUClcrClbdClaXClZlClWjAABWClYVAAB6AAG-AAD2AAAUAAAkAAByAACqClsBClrdClqrClpXClolCllRAAGuClnfAABsAACsAAGIAAAUAAA8AAAkCl2RCl1fCl0dClzXClylAACOAAGIAAAUAAAkAAC8AACqCmhHCmgFCmLnCmGBCl9fAAC8CmDRCmAbAAASCmCdAAAuAABeCmFlAAGIAAH8CmKXCmJdAAAuAABeAABgCmVBCmQRCmPXAAFyAABgCmUfCmTrAADqAAByAACsCmffCmeXCmdRCmaVAAGQCmclAACOAAGcAAA2AABgAAHEAACaAAA6CnunCnBHCmoFCmnlAAGIAAD6Cm2fCm1lCm0rCmtBAADqCmzRCmwjAABWCmyXAACOAABgAACqAAByAAD6CnARCm_rCm-lCm9BCm8dAACeAABeAAEyAAD6AAByAABYCntDCnsrCnrlCnYfCnLRCnIbAAASCnKXAACOAABgCnXBCnOFAAC8CnWdCnVXCnSjAABWCnUVAAB6AADcAAAUAAAkAAECCnqBCnpRCngFCndbAAASCnfXAADUAABgCnodCnnXCnkjAABWCnmVAAB6AADcAAAUAAAkAABYAACiAAD6AAByAAA6AAD-CqlTCpQhCohDCoMHCoJnCn2FAADMCoABCn5fAABsCn7RAAA2Cn9lAACECn_XAAFiAACOCoCZAAD-CoIRCoFfAABYCoHlAACEAAFcAACqCoLlAACEAAHSCogFCoPnAADMCoXBCoSZAACaCoWlCoVXAADiAAAyAAHSCoZZAACaCofRCoelCodfAABYAAHAAAHSAAC-AACcCo1nCo0FCozHComZAAD-CowBCopRAAFGCorfAAC8CotlAAGICovXAAFmAAAyCoyXAAFmAAAyAAA6AAAMCpPHCpEBCo9ZCo8FCo7lAAGaAAHSAAAMCpDlCpARAAD8CpCfAAD2AACsAAHSCpOFCpJZCpIlAAGaAAHSCpNRCpMfAABYAAEeAAEWAAAMAAA6CqGDCpvHCpunCpZFCpWZAACaCpYdAAAuAAEwCplBCpgfCpdRAAA2CpflAAD2AAD6CpiRAAA2CpkXAAFiAACMCptfCpqRCpplAAIKAAD6CpsXAAFiAAFYAADYAABwCqFFCqEnCp9BCp0fAAC8Cp2RAAA2Cp4ZAACaCp8XCp7dAAH0AACgAAAyCqBRCqAfAAH-AACiCqDZAACaAAC-AABwAACcCqkFCqjHCqinCqZZCqSBCqNRAACqCqPfAAC8CqRXAAAUAACMCqYfCqVRAACsCqXXAAAUAAGwAABsCqdBCqclAAGIAAD6CqhRCqglAAGIAAD6AAEWAABwAAA6AAAMCrznCrKFCrJZCq6HCqvRCqsBAACqCquXAAAUAABgCq1fCqyBAAC8Cq0XAAAUAABgCq5hCq4lAAGIAAH8AABYCrIDCq9hAADMCrDfCrARAACsCrCBAAC8AAECCrHRCrGBAACqAACiAABYAAA6AACmCryZCrxDCrehCrdHCrWRCrRBAADCCrTfAACsCrVlAACEAAFcCrcBCrZfAABsCrblAACEAAH8AADOAACcCroRCrhfAACsCrnBCrmHCrlXAAFyAABgAACcAADYCrwBCrvfCruHCrtlAAD2AAD6AACcAABYAADOAAAMAACmCsTFCsSZCr7HCr6lCr5rAAEoAAA-AAHSCsRDCsQhCsDBCsAfAABsCsCRAACqAADWCsPfCsOdCsNbCsMRCsLlCsKXAACOAABgAAHSAAECAACuAAA0AAHAAABwAAA6AACmCsjDCsiHCshhCscRCsbdCsalAACEAAHSAAA0CsgBCsffAABsAADWAADOAABwAACcAAAMDMIJC8jLC0uHCvRFCt2TCsrDAAAMCtLhCsunAABwCswZAACmCs-RCszfAABYCs1XAAGOCs9VCs4BAADOCs8bCs7jAADcAAFEAABOAAAmCtKfCtBXAAGOCtJVCtEBAADYCtIbCtHjAADcAAFEAABOAAAmAACsCtNdAADyCtPXAAGOCt1VCtqfCtZRCtUnAADWCtWBAADOCtYjAADQAAFECtjBCtcZAACmCtibCtfnAACuCthjAADIAAFEAABMCtlZAACmCtpbCtonAACuAADCAABMCt0bCttnAACuCtvZAACmCtzRCtyBAADOAABsAACsAABMAAAmCuuhCt5nAABwCuTZCt8DAAAMCuGBCt_RAACqCuBfAADYCuDXAAAUCuFlAAD4AACOCuIXAAAUCuKlAAD4CuSjCuRVCuQRCuPfAADQAAHIAAA2AAAaAAB-CuhfCuWBAADYCuYDAAAMCugRCubXAAHsCufVCuejAADQAAFEAAAmAAA2CutRCukDAAAMCusBCunXAAFyCurVCuqjAAHyAAFEAAAmAAHEAACsCvGZCuxXAAAUCvFlCu0nAAGICu6BCu3RAACqCu5fAAD2AABYCvEVCu9DAAAMCvDfCvAdAAAkCvCpAAAEAAGsAABsAAAmAADiCvQnCvJlAAGICvPVCvOXCvNrAAA8AAFCAADiAAAaAAD-CxNTCwcDCv3hCvWnAABwCvkBCvZRAAA2CvbfAABsCvdXAAFiCvjbCviVCvhlAABEAACOAAAmAAHWCvmXAAFiCvybCvxVCvqlAABECvwfCvtRAABYCvvrAABKAADUAAC8AAAmCv2RCv1fAABYAAC8AADSCv5dAABUCv7XAAFiCwbbCwQfCwFRCwAnAACuCwEVCwDjAADQAAFEAAAmCwPVCwInAACuCwMBCwLjAAHMAAFECwOZAACmAACqAAAmCwaVCwTnAACuCwZBCwWRAAA2CwYlAABEAACOAAC8AAAmAABMCxGhCwfZAACmCw_BCwufCwjRAABYCwlXAAFuCwtVCwsbCwplAADeCwrjAADcAAB-AABOAAAmCw4RCwxXAAFyCw3VCw2bCw1jAADcAAFEAABOAAAmCw8bCw7nAABwAACsCw-nAABwAACsCxBnAABwCxFfCxERAABYAACqAAC8CxMnCxJbAACuCxLdAAC2AABMAADMCzVDCyEhCxtBCxSfAABsCxgRCxVXAAFyCxXZAAEWCxZdAACeCxfVCxebCxdjAAGoAAFEAABMAAAmCxinAABwCxsbCxllAACECxrVCxqXCxpZAAA4AACsAACOAAAaAAHWCxvnAABwCyDfCx4RCxzXAAB8Cx3VCx2jAADQAAFEAAAmCx8XCx7ZAAA4AACqCyCbCyBVCyArAACKAADUAAAmAADSAAC8CyqBCyhVCyWRCyJZAAEWCyVnCyMfAAEeCyOdAABiCyUbCyRXAAFyCyTlAABCAADiAABMAAD-CygfCyZnAAEeCyfZCycXAAA4CyelAAD2AADiAAD-AABYCyplCykfAAD2CyoRCyndAACeAAFAAABYAAAaCzEZCy5nCy2VCyzbCywXAAA4CyylAABCAADiCy1dAABiAABMCy4XAAA4AAAmCy7XAAA4CzDRCzCVCzBjCzAfAADQAAC8AAFEAAAmAAFGCzUnCzTfCzOVCzLbCzKRAAHWAACqCzNrAABkAACCCzSlCzRdAABiAAFAAAAaAAEyAAD-Cz5hCzYnAABwCzsBCzrdCzcRAACeCzqfCzflAAD2CzhrAADqCzpXCzobCznZCzmVAAIAAAAaAACaAACCAAIEAAH-AAH0Cz4fCz3bCz2RCzxjAAHaCz1XCz0lAACOAAB-AAFEAAA2AACwAAC8C0jBC0inC0ZVC0KRC0JZC0AfAACsC0CXAAFyC0GbC0FlAADkAADiC0IdAACeAABMAACaC0YfC0RbC0OlAADoC0QXAADmAADiC0XZC0UlAAD2C0WrAADqAACCAACaAABYC0hlC0cfAAD2C0gRC0fdAACeAAFAAABYAAAaAADMC0tnC0sfC0rRC0obAAHWC0qZAACsAACaAAA2AABsAADMC3-FC0xDAAAMC2dTC1ghC1DBC02ZAACmC04nAABwC0-VC07RAADOC09fAADYAACsC1CXC1BlAADiAAAaAAAmC1PRC1GfAABYC1OlC1JZAACmC1LVAADeC1NXAADiAAAmAAD2C1fVC1ebC1TZAACmC1VnAABwC1dfC1cXC1ZlAADeC1bjAADcAAB-AAFyAACsAAFwAAF2C1-BC1jRAADOC1xfC1wjC1nVAADIC1vdC1qnAAC2C1ulC1tXAADEAAAmAAAaAAFAAACIC19bC18VC17XC16dC13nAACuC15ZAACmAACsAACAAAB8AACGAACQC2ORC2NfC2CnAADWC2MjC2FVAADQC2HbAAHaC2LXC2KlAACOAAAaAAAmAACIAABsC2cfC2bVC2abC2ZXC2YdC2VnAACuC2XZAACmAADCAACeAAFyAAFwAAF2AABsC3bhC28BC27VC2ifAADYC2uRC2tbC2mnAABwC2sXC2plAAHoC2rZAACqAAHqAAFiAAFgC26bC25lC24pC2znAABwC23rC22ZAAIgAACsAAIIAAHkAAIKAAFgAAFoC3aRC3LfC3KbC3JVC3CjAADQC3EnAABwC3IXC3HlAACOAAB-AAFEAAFoAAFgC3ZbC3YVC3XXC3WpC3VlC3SZAAIgC3UnAABwAAHEAAD2AAEcAAFiAAFoAAFgAAA2C3zBC3yVC3xbC3kRC3hnAADSC3jZAACqAAD-C3wfC3vlC3upC3pZAABaC3trC3snAAC8AAD-AACKAAEYAACEAABYAAFgAAFoC39RC38fC37VC36bC35jAADQAACIAAFgAAFoAABsAAA2C6QnC5pZC4CTAACmC48DC4TBC4GhAABwC4MVC4JRAAEWC4LfAAEeAABYC4SlC4PRAAEWC4RfAAEeAABYAAAaC4VhAABwC4pRC4YfAACsC4oVC4nbC4mXC4ldC4kjC4jlC4ipC4hrAACSAADqAAEcAAD2AAEaAADuAAFuAAFsAAF0C47fC46VC45bC44XC43dC42jC41lC40pC4zrAACSAAD0AAEmAAD8AAEkAACeAAFyAAFwAAF2AABYC4-hAABwC5UfC5TVC5CRAACsC5SBC5RbC5QXC5PdC5OjC5NlC5MpC5LrAACSAACKAAEYAACEAACIAABUAAFiAAFgAAA2AAFoC5oBC5nRC5mVC5lbC5kXC5jdC5ijC5hlC5gpC5frAACSAACKAAEYAACEAACIAABUAAFiAAFgAAFoAABYAABsC5tTC5sbAACuAACoC6PDC6EBC5xhAABwC6DVC6CbC51fAAEeC6BXC6ArC5_dC5-jC59lC58pAACSAACUAAGaAAEqAAAkAAEoAAAUAACoAADKC6GhAABwC6OfC6NRC6MVC6LbAAHWAACoAADKAACqAAEyAACaC7yZC6TTAACmC7VDC66BC6rVC6qbC6pjC6aRAAEWC6ehC6dpAAIgAAEiC6oXC6ndC6mlC6lpC6krAACSAAA8AAEiAAGIAAAuAAFmAAEgAAFkC65lC64hC63XC6wRAAEWC62dC61bC60pAAIgAAEiAAFkAAAuAAAmAAFqAAAaC7GRC7FfC7AVC6_jAADQAAEgC7ElC7DXAACOAAAmAAAaAAC8C7UhC7TbC7SfC7RVC7QdC7PXC7OpAAIgAAEiAAFyAAAuAAF2AAC8AADSAAFGC7xhC7wbC7vVC7kfC7jdC7ijC7dRAADQC7hXC7gpAAIgAAEiAAFiAAEgAAAuC7uRC7tdC7sBC7rXC7qpAAIgAAEiAAFiAAC8AAAuAAH-AAFoAACwAADMC8KTC8JbC8IpC8BBC74hAADgC8ADC7_jC78fAAHMC7-RAAA2AACsAAEgAADMC8HRC8GfC8FjAAHaAAEgAAC8AACqAACUAACoC8iDC8hhC8gbC8XBC8WVC8VjC8SRAAGoC8UfAABsAACsAAEgAADKC8ffC8eVC8dRC8cjAADQAAEgAACqAADKAAC8AACoAAD-AACaDHPnDBoFC-VHC9iZC9HTC8qDAACaC8shAAD-C86BC8vRAACqC8xfAAC8C83VC80XAAAUC82lAAGIAACOC85dAAAkAAFAC88dAAAkC9GVC8_XAAAUC9BlAAGIC9FRC9EfAACsAABsAAGuAAFAC9JXAAAUC9LlAAGIC9NdAAAkC9hVC9YfC9RBAAC8C9TRAACsC9XhC9WDAADMAAA2AADiC9gRC9bBAACqC9fDC9ehAADMAADiAAHIAACOAAAaC-UXC93TC9mDAAFiC9olAAGIC92VC91bC9yBC9tRAADSC9vfAAC8C9xpAAAIAAAQC90pAAAIAAAQAAAOAAAaC-TVC-SbC97lAAAGC-JRC9-fAAHWC-ABAADSC-GhC-DDAAC4C-FdAAAuAAEwC-IdAAAuAAEwC-PhC-MDAAC4C-OdAAAuAAEwC-RdAAAuAAEwAAAOAAGAAAAyDApZC_MDC-hBC-aTAACaC-chAADMC-efAAC8C-gRAACqAABYC-jTAACaC-lhAADMC-5RC-ofAACsC-4VC-3bC-2XC-1dC-0jC-zlC-ypC-xrAACSAADqAAEcAAD2AAEaAADuAAFuAAFsAAF0C_LfC_KVC_JbC_IXC_HdC_GjC_FlC_EpC_DrAACSAAD0AAEmAAD8AAEkAACeAAFyAAFwAAF2AABYC_6TC_PhAAD-C_lBC_SfAAC8C_URAACqC_kVC_jbC_iXC_hdC_gjC_flC_epC_drAACSAACKAAEYAACEAACIAACAAAB8AACQAACGC_5fC_oRAACsC_4VC_3XC_2bC_1dC_0jC_zlC_ypC_xrAACSAACKAAEYAACEAACIAACeAAFwAAFyAAF2AABsDASBC_9fAAC8C__RAACqDARhDAQVDAPbDAOXDANdDAMjDALlDAKpDAJrAACSAAIcAAHkAAIKAAIGAABUAAFiAAFgAAFoAABYDAoRDAVfAACsDAnhDAmVDAlbDAkXDAjdDAijDAhlDAgpDAfrAACSAADqAAEcAAD2AAEaAABUAAFiAAFgAAFoAABsAAA2DBHDDA6BDA5bDAuTAACwDAwhAADMDA4VDAzRAADSDA3XDA2fAAC8AABYAAAyAAGAAAAODBGRDA_fDA-bAAHWAAAODBFbDBCTAACwDBEhAADMAAF-AAAOAAC-DBnTDBahDBZVDBYbDBTRDBOfAABYDBQBAADSDBSpAADgAAAQDBXBDBWpAADgAAAQAAC-AAAOAAGADBiRDBhbDBefAAHWDBgBAADSAABsAAAODBmBDBlfAAC8AAC0AAC-AAHwDFqZDDxDDCwBDCvHDB2TDBvRAAA2DBxfAAHEDBzlAAHqDB1XAAFiAACODCMRDB5hAADCDCFVDB8fAACsDB-XAAFyDCCbDCBlAADkAADiDCEdAACeAABMDCLlDCIfAACsDCKdAACeAAFAAAAaDCchDCPfAABsDCRlAACEDCbVDCaXDCVbAAC4DCZjDCYrAACKAACCAAB-AACOAAAaDCqVDCpfDCkbDChlAADoDCjXAADmAADiDCmlAAD2DCorAADqAACCAABYDCulDCtfAAD2AABYAAAaAACcDDwHDC9TDC0lAAHqDC4RDC3fAACsAAFcDC8VDC7XAABIAAFYAAAaDDVRDDAfAACsDDEhDDDlAACEAAFcDDUVDDTbDDSXDDRdDDQjDDPlDDOpDDNrAACSAAFIAAEMAAFcAAEKAAFKAAFOAAFMAAFQDDdhDDcVDDbbDDaXAAC4AAFYAAFWAAFaDDvfDDuVDDtbDDsXDDrdDDqjDDplDDopDDnrAACSAAFSAAEUAAFeAAESAAFUAAFYAAFWAAFaAABYAACcDExTDD0hAAD-DEwHDEbBDEGRDD5fAACsDD7dAACeDEFVDEEbDD_XAADaDEDjDEClAADkAAGyAAEGAABMAAFADEKfDEJlAAD2AAGyDEaVDEZbDEYXDEXdDEWjDEVlDEUpDETrAACSAAG0AAEIAAGyAAEGAAISAAG4AAIQAAIODEvfDEeRAACsDEuVDEtXDEsbDErdDEqjDEplDEopDEnrAACSAAG0AAEIAAGyAAEGAAFUAAFWAAFYAAFaAABsAACcDFpHDFMRDE1fAACsDE5BDE4XAAFyAAHODFLhDFKXDFJbDFIVDFHdDFGjDFFlDFEpDFDrAACSAAFIAAEMAAFcAAEKAAE4AAE8AAE-AAHOAABsDFoBDFVfDFUVDFTbDFSXAADmAAHOAAE-AAE8DFnhDFmjDFlVDFkbDFjXDFidDFhlDFgpDFfrAACSAAHgAAHcAAHiAAE4AAHOAAE-AAE8AAHeAABYAAA2AACcDHOHDGTDDGCBDGBXDFwTAAFiDF4hDFzlAACEDF3VDF2bAAC4AAAOAAAaDGAVDF_bDF8fAADmDF-RAAFyAABYAAAOAAGAAAAyDGSRDGHfDGGbAAHWAAAODGNTDGMVDGLXAABIAAAyAAGADGRhDGQlAACEAAFcAAEyAACqDHNTDG6BDGjhDGiXDGZlAADiDGhbDGcfAAFuDGgVDGfpAADgAAAQAAAaAAAOAAAyDG5bDG4VDGpfDGolAADoAAGyDG3pDG2XDG1dDGuRAACeDG0jDGzlDGyrAACSAAG0AAGyAAEGAAEwAAAyAAAQAAGAAAAODHGhDHFVDHAfDG_RAABYAACqDHEbDHDpAADgAAAQAAAOAAGADHMfDHLRDHKbAAHWAAAOAACqAABsAACaAACcDKjFDJKZDHXHDHWlDHVdAAAkAAA0AAHSDIPDDHuBDHtlDHcTAACaDHsbDHhfDHgpAABaAAAWDHpVDHopDHlRAACqDHnhAAIeAABYAAAWDHrRAACqAAHYAAASAAHSDIOfDH3RDH2jDHzVAADQDH1bAAHaAAASAAEQDINbDIMVDILjDH8TAACaDIKdDIBhDIApAAIeAAAWDIJlDIIpDIHrDIGXAACSAAFyAAA-AAAWAAD8AAA0AAEQAAF2AAASAAHADInTDImhDIllDIcBDIVfAAEyDIXVAADeDIbbDIaXAADiAAAmAAASDIkbDIjfDIgRAABYDIiVAADeAAF2AAHAAAASAAHSAADADJJVDI0fDIzbDIyjDItRAADQDIxBDIwpAABaAAAWAAA2AAEQAAASDJIBDI3RAACqDJHbDJGhDJFjDJErDJDdDJClDJBpDJAXAACSAAFiAAAWAAHSAAA0AAA-AAEQAABYAAASAAHAAAFoDKibDKhVDKgjDJzTDJQhAADcDJiDDJVHDJUdAABGAAA0DJdBDJYfAAHMDJcdDJbRAAA2AACsAAA0DJhRDJgfAADQAAHAAAC-DJyHDJxdDJqRDJnfAADQDJpBAACeAABsDJwBDJvfDJulAAD2AAHSAACsAADCAAA0AADADKPHDKCRDJ3fAADQDKBdDKAhDJ7BAACeDJ_DDJ-lAACEAAHSAAHEAAD-AAA0DKOhDKNdDKMfDKLlDKIBAAD2DKKDAACEAAA2AAHSAACsAAA0AAD-DKfDDKaBDKZhDKURAAGoDKYdDKXfAABsAACsAAA0AAD-DKefDKdRAADQAAC-AAHAAAHwAAEQAAGAAAAODMHHDLaDDK7BDK6lDKtTDKqXAAFiDKsdAABUAAA0DKvhAACEDK5ZDK4VDK3bDK0RAADkDK2fAAD2AABYAAASAAF4AAD-AAHSDLNRDLMfDLLlDLATAAIKDLChAACEDLKZDLJVDLIbDLHjAADQAAEQAAASAAF4AAD-AAHSAAC8DLZbDLUTDLTVDLSlAABEAAHSAAFaDLYhDLXlAACEAAHSAAFGAAASDLwTDLvhDLkBDLjlDLgXAADiDLiVAADeAAAmAAHSDLubDLtfDLoRAABYDLsVDLrjAADcAAEQAAFaAAC8AAASAADMDMGhDMFbDMEdDL7BDL2RAACeDL6fDL5lAAD2AAHSAAH-DMDfDMCXDMBlDMARAACOAAA2AAHSAAHOAAC8AAA0AAASAADMAACcDXcTDRThDOkDDM_HDMOlAACEDMynDMRFAADMDMZBDMUfAABsDMWRAAA2DMYXAAFiAACODMbZAAD-DMpLDMeXAAFiDMobDMnRDMifAABYDMmVDMljAADcAAB-AAAaAACqAABODMxVDMwbDMvfDMuRAABYAACqAAFcAAAOAAAaDM-LDM1XAAFiDM3dAABUDM5rAACKDM9VDM8jAADcAAB-AAAaAAHSDNzFDNCnAADMDNqLDNRBDNGfAABsDNIRAAA2DNQbDNNVDNMZAACaAACsDNPZAACaAACsAAHWDNbRDNUfAABYDNalDNXVAADeDNZXAADiAAAmAAD2DNpVDNobDNfZAACaDNnfDNmXDNjlAADeDNljAADcAAB-AAFyAACsAAFwAAF2DNsZAACaDNybDNxVDNwjAADcAAEQAAGAAAAODOLZDN2nAAD-DOKLDN_BDN-lDN7XAADiDN9VAADeAAAmAAGIDOJfDOCRAABYDOIbDOHVDOGjAADcAAEgAAF2AADSAAC8AACcDOjLDOWBDOVVDOUbDORjAADcDOTlAADeAAB-AACoAADKDOiVDObfDOaRAABYAACqDOhnDOgpDOfbAADgAACoAABaAAC8AADKAACcDRSHDP_BDPkFDO5ZDOqnAAD-DOslAAGaDOurAAEoDO4LDOxXAAAUDOzdAAAkDO3VDO2jAADcAAB-AAAaAAA-DPHnDO8XAAFmDPGVDO_lAADeDPBRAAFGDPFbDPEfAAC8AACOAABOAAAmDPfLDPURDPLXAAFyDPTVDPOfAABYDPSbDPRjAADcAAFEAABOAAAmDPefDPXXAAFuDPdVDPcbDPbjAADcAAFEAABOAAAmAACsDPjlDPiXAADiAAAyAAHSDPsZDPnnAAD-DPrLDPqrAAFCAAICAAAMDP-LDP9XDPwfAAFuDPyRAAFyDP8bDP5VDP2lAADeDP4pAADgAAEuDP7lAADiAAAaAAAYAABAAAAMDQ1FDQQZDQDnAAD-DQFlAAGaDQPLDQOfDQNVDQKRAABYDQMXAAAUAAGwAAAaAAIsAAHSDQqLDQhXDQUlAADiDQgfDQXRAABYDQfVDQebDQbnAAFmDQdjAADcAAB-AAGqAAAaAAIsDQpRDQkfAABYDQoVDQnjAADcAAFEAAAmAAGwDQunDQtXAAFmAAAyDQ0bDQzVDQyjAADcAAEQAAGAAAAODRRLDRIfDQ5RAABYDRHbDRGVDRFZDREXDQ_lAADeDRDdDRCjAADcAAB-AAG2AAGwAACqAABqAAGqDRMZDRLnAAD-AAC8DRQbDRPpAADgAABaAAAYAAAMAAA6DVbDDSSHDR_nDRgFDRZZAACaDRbdAAAuDRdXAAFiDRfbAACwAABMDRufDRtlDRkRAAIKDRmBAAD2DRodAABUDRsLDRrVAABEAAFAAAFUAAD6DR6RDRxBAAA2DR5LDR4lDR1dAABUDR3VAABEAAFAAAD6AADYDR-VDR9XAABIAACMAABuDSRLDSCXAAFiDSQbDSPlDSGdAABGDSKfDSJrAABKAACkDSORDSNVAABEAAAmAACMAAD6AAHKAABwDTUFDSnnDScBDSXfAAC8DSZRAAA2DSbbAACwAACWDSmfDSfRAAH-DShZAACaDSlVDSkbAACwAAFwAAF2AACiDTTLDS2BDS1bDS0jDStfAAHMDSvRAAA2DSzVDSyZAACaAACsAABuAACYAAHKDTSfDTLVDTKbDTJjDS8RAADQDS-ZAACaDTIXDTHrDTGdDTFlDTEpAACSAADsAAD6AACeAACkAAFyAACYAAHKDTRRDTQlDTPXAACOAAAmAAAaAAF2AACiAABwDVaLDUhnDUCZDTtfDTaRAACsDTcBAAHEDTsVDTrbDTqjDTpdDToXDTnlDTmpDTlrAACSAACkAADsAAD6AAFyAACeAACYAAFwAAF2DUBBDTwRAAA2DUAVDT_bDT-XDT9dDT8jDT7lDT6pDT5rAACSAACkAADsAAD6AACYAACgAACMAACWAABuAACiDUYBDUXVDUWbDUVjDUIfAAHMDUUpDULRAAA2DUTXDUSdDURrDUQlAACSAAD6AACkAAAkAAAUAACUAACYAACoAADKDUgRDUffDUeVDUdbAAHWAACoAADKAACiAACqDVZbDU-BDU9lDU0XDUnfAAHIDUzdDUypDUxrDUwjDUtRAAA2DUvVAACSAABuAACYAAA8AADsAAAuDU8ZDU7jDU4RAAA2DU6fAAHMAACMAACYAAAUAAD6DVYfDVRVDVQjDVDRAADQDVPZDVOdDVNrDVMlDVLpDVKXAACSAAFyAADsAAD6AAA8AAAuAACqAACYDVXlDVWRDVVXAACOAAAmAAF2AAAaAACiAAFkAACcDXbHDWcFDVvnDVsBDVpZDViRAACqDVkfAAC8DVoVDVnXAAAUAACMAABuDVrlAAGIAAD6DVulAAGIAAD6DWbLDWIBDV_ZDV0RAACqDV4fDV3rAADqAACkDV-bDV9VDV8XAAAAAACMAABuAACWDWHXDWCRAAFyDWGfDWFlAAD2AAD6AACsAAI0DWafDWTRDWOXDWNlAACOAAD6DWSVDWRjAADQAACYAAAmDWZXDWYVDWXZAAAUAADCAABqAAGwAABsAABwDXaLDW9BDW8nDW7lDWifAAD2DWsRDWpZDWmdAACeDWorAAIMAACkDWrXAAFyAABADW6bDW5VDW4pDW3XDW2dDW1jDW0rAACSAACkAACYAACgAACMAADsAABuAACWAAD6AADMDXZfDXGRDXFnDXCbAAHWDXEZAACsAAAYAADMDXYbDXXXDXWVDXVpDXUnDXTjDXSdDXRlDXQrAACSAACkAAD6AAG2AACYAADMAADsAABqAAGwAAGqAABsAAAMAAA6DdIHDbLZDXwFDXlnDXkVDXjXAAAUAABgAADGDXphDXodAAAkAAEADXvVDXubDXtXAAAAAABgAAC6AADGDaWLDZhhDYaDDYFRDYEXDX3BAAFyDX5fAAB8DYDdDX8lAACEDYCVDYBbDYAnAAC4AAC8AAC6AAAaAAEAAABgDYXfDYWVDYVbDYKBAABsDYUXDYTdDYOlAACEDYQnAAC4DYSrAACKAAGgAAEAAABgAAC6AADGDYZlAACEAAH8DY-BDY9dDYeRAACeDYsfDYrbDYqVDYpXDYklAAD2DYmnAADmDYorAADqAAICAABgAADGAAC6DY8nDY7jDY6VDY5bDY4XDY3lDY2pDY1rAACSAAH6AAH2AAH8AABgAAC6AADGAAH4AAH-AAEADZgRDZPfDZObDZDnAACsDZNdDZMXDZLVDZIjAADQDZKlAACOAAB-AADGAABgAAAsAAC6DZfbDZeXDZddDZclDZbrDZaVDZZjDZYpAACSAAIoAAIuAADGAAIqAAIsAAEAAABgAAC6AAA2DZ9RDZ8VDZ7bDZoBDZnXAADaAABgDZsfDZrjAADQAACYDZ6DDZ5XDZ4dDZ3jDZ2lDZ1pDZ0rAACSAACkAADsAAD6AACYAAEAAABgAABsAAC6AADGDaVfDaUVDaTbDaEBDaDlAAD2AAD6DaSXDaRdDaQnDaPjDaOlDaNpDaMrAACSAACkAADsAAD6AACYAAFGAAEAAABgAAC6AADGAABYDa8nDarRDaqDDahhDacBAADCDaefAACsDaglAACEAAFcDajfAACsDapBDaoVDanXAAFyAABgAADGAADYAAAMDa7BDa0fDazDDawhAABsDaylAAD2AAD6AAAMDa6hDa5DDa4lAACEAAH8AAAMAABYAADODbKDDbJhDbERDbDdDbClAACEAAHSAAA0DbIfDbHBAABsAADOAADWAABwAAAMDdHLDcohDb5DDb4dDb3bDbefDbTRAACADbVlAACEDbdVDbcXDbZnAAC4DbbrAACKAAByAABgAAAaDb0RDbhlAACEDbzVDbyXDblBAACeDbtFDbonAAAuDbspDbrrAACKAAByAAB0DbxpDbwrAACKAAByAABaAABgAAAaDb2lAACEAAH8AAB2AABeDcnbDcmdDcVfDcUFDb_nAAAuDcTXDcGlDcDRAACODcFBAAD2AAA2DcSVDcLRDcKjAADQAAB-DcRpDcQBDcPrAADqAAByAAA2AAB0AAAaAABgAACaDcdBDcYRAACeDccFDcbnAAAuAACsAACaDclRDckFDcjlDcinAAAuAAHEAAIsAACaAAA2AABeAAB2DdGbDc3fDc2lDc1nDcuFAAGIDc0XDcxRAACODczBAAD2AACqAABgAAD-AAD6DdFRDdElDc9FDc8nAAGIAAD-DdDDDdCdDdBBAACeAAEyAABeAACaAAD6AABYAAB2AACmDkKDDhThDfUZDd9nDdkBDdPFAADMDdjXDdSRAADCDdUfAABsDdidDdhlDdgbDdfVDderDddjDdcpAACSAAH2AAH4AAH6AADGAAC6AAH8AAEAAABgDd8RDdnfAACsDdpFAADMDd7LDd6VDd5bDd4jDd3dDd2XDd1lDd0pDdzrAACSAADqAAEcAAD2AABgAAEAAAEaAAC6AADGAACcAAECDe_LDeeFDeJBDeCfAABsDeERAACqDeIbDeHpAAIeAAHuAAC6DedRDecVDeXfDeWbDePjAADQDeVXDeUdDeTlAACOAAB-AAEAAABgAAC6DebbDeapAAIeAAEcAAC6AADGAAECDe0BDezVDeybDexjDekRAAGoDemfAABsDewpDevrDeuXDetdDeslAACSAAGIAAAuAABgAAA8AAEiAAEgAAC6AADGDe-RDe9bDe8fDe7VDe6jAADQAAEgAADGAAC8AAC6AAECDfTFDfSbDfLfDfKdDfJjDfGBAABsDfIRAAHaAAECAAEQAAA0DfRRDfQdDfPBAACqAAHAAAA0AADWAAASAACcDhSLDgVFDgUbDfnfDfmdDfbBAABsDflRDfkVDffjAADQDfjXDfilAACOAAB-AABgAADGAAECAABeDgDRDf2BDf1dDf0XDftlAAGuDfzVDfwnAADMDfyjAAGoAAB-AAAaAABgAABeDgCdDgBVDgAjDf_pDf-rDf9nAADMAAG8AAByAAB4AAEaAADGAABeDgTBDgSpDgRVDgQXDgPrDgOdDgNjDgMlAACSAAH8AAH4AABeAAByAABgAADGAAB4AAECAAB2DhRbDhQdDglfDgkVDghRDgcjAADQDggXDgflAACOAAB-AAAUDgjBAABsAACqAADGDg_BDg-VDgzRDgyXDgxpDgwrDgtjAAGoDgvlAAGuAAB-AAByAAB4AAAUDg9pDg8XDg7rDg6jDg5lAACSAAH8AAH4AAByAAAUAAB4AADGDhPRDhOpDhNrDhMVDhLXDhKnDhJjDhIlAACSAAD2AAEaAAC8AAAUAADGAAByAABaAACqAAAkAAB2AACmDi7ZDisBDiBnDiAVDhtfDhaFAAC8DhsbDhrjDheRAACsDhqLDhpdDhoXDhnlDhmpDhlrAACSAACkAADsAAD6AABgAAEAAACcAACYAAC6Dh_RDh-bDhxFAACqDh9XDh8dDh7lDh6rDh5jDh4pAACSAADsAACYAACkAAD6AAEAAABgAAC6AABYAADGDirLDiqVDipbDiMFDiHRAACqDiLfDiKpAABaAADsAABYDiojDibRDiadDiZXDiYlDiTfAACODiXpDiWrAACSAAA8AADsAAD6AABgAAAuDinfDimdDilXDiklDijpDiirAACSAAA8AADsAAD6AABgAAAuAABYAACYAAC6AADGAABwDi6RDi5fDiwnAACsDi4LDi3VDi2bDi1jAADQAACYAAC6AADGAABwAACiAAECDkJLDjkFDjjbDjQRDjPVDjEfDjDjAADQAACYDjOBDjNXDjMpDjLrDjKnAADSAAD-AAByAAB4AABgAACiAADGDjifDjhBDjgVDjfpDjeXDjdrDjcdDjbjDjalAACSAAD6AACYAABeAAByAABgAAB4AADGAAECAABYAAB2DkIVDkHbDj4fDj3nDj2jDjrRAADQDj1pDj0rDjzdDjyXDjxlAACSAAD6AAAUAAAkAAByAAB4AACYAAD-DkGBDkFXDkEpDkDrDkCdDkBjDkAlAACSAAD6AACYAAAkAAByAAB4AAAUAACiAAB2AADGAACmAAA6"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07100
