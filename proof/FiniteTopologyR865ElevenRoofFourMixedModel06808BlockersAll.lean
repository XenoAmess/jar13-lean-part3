module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1792, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [258], [136], [514], [513], [129], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨15370, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055754, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572870, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨535562, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575946, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1705994, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133132, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6154, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055904, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨145568, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1185952, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101408, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12460, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13109, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053493, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052933, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨111109, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1151493, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨204, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨8649, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨655562, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102704, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨110645, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨565253, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197577, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164041, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205312, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨921, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12549, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨23558, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557059, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨24768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4355, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1064972, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573449, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1379, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163939, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20745, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540682, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541232, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨3145740, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621600, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573036, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1053264, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201222, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21696, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4694, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨532652, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24588, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085443, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2313, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590761, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨99845, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100873, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557225, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1085696, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨163845, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168198, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20678, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053129, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20490, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12490, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21084, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217612, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4762, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨201418, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1097737, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532486, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2467, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590595, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨819, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨5322, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨168394, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨184588, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081545, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98457, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102810, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨21516, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162780, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129929, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2134272, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2132224, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327824, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162832, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295824, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130832, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17040, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795658, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨315648, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2165077, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2501, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8453, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16837, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328645, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163653, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114885, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2179584, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨853, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨197381, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1481, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328457, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115081, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163465, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16649, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101258, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133226, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327738, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162746, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8547, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263433, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115648, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨393322, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601232, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114979, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197475, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23648, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153696, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12956, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053340, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1692, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561817, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨5126, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589978, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330035, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨598172, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082624, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1081443, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295075, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2138211, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594329, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨98355, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297523, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196764, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨673888, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134019, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨4521, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨98389, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2132565, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2166870, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨589910, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨263824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165529, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨153606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557157, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4453, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨315493, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348208, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨348672, ⟨[(2,6), (4,6), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨198041, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨295109, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081349, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198800, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117328, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20588, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1130640, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨107013, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101061, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130117, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115397, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101904, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2652, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16988, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16954, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115209, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99939, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107107, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3238, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263334, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165427, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8860, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114166, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨208944, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99638, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541270, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨1590, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133686, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164662, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8758, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082166, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130083, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659717, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164764, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082268, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295772, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130780, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084579, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114268, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99740, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295738, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130746, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573637, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100700, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115036, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327772, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107209, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532739, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100041, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨542147, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532682, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106908, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105536, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263587, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨609360, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197939, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196662, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16803, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106806, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101027, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115363, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540870, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133286, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393382, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24742, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328611, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163619, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673798, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541029, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨100666, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115002, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101701, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BvyPArxNAPwHAAFFAAA4AIRBADaDAAJLAABcABHZAAMRAABkAAufAAXJAAQTAAC2AAShAADOAAUdAACuAAWrAADWAAEGAAZdAACuAAbrAADWAAdnAABgAAtTAAshAAhVAADEAAjjAABQAAlpAACIAAnXAAAaAApbAACwAArlAAGQAADcAABIAAB4AAwVAADEAA8TAAzJAAC2AA7jAA2hAAC4AA4XAAAYAA6nAABCAABIAABmABGhABBJABAjAAA8AABmABFnABEjAABCAABmAACEAABAAB5fABghABLJAADOABfTABORAABAABQdAAGWABSjAABQABUVAAHeABWbAAHaABYXAACgABalAAGQABcpAADMABerAADWAADcAAAsABinAABgAB4TAB3JABmRAABWABoVAADuABqdAADyABsjAABQABubAABUABwXAACAABylAAGQAB0pAADMAB2rAADWAADcAABIAAA-AC5RACkhACRJAB-TAABWACAnAAE8ACCVAAEOACEdAAEWACGjAAA8ACIbAAA6ACKXAACaACMlAADeACOpAADKACQrAADiAADcACjTACUbAAA6ACWVAAEOACYjAABMACadAAEWACcXAACaACelAAEQACgpAAESACirAAEUAADcAAAsACwTACnJAABWACpbAAA6ACrVAAEOACvjACunAABCAABIAAGqAC4nACzbAAA6AC1dAAB0AC3jAABCAABSAAA-ADLJAC-hAC9nAAE8AABOADKTADBVAADuADDdAADyADFXAACAADJlADIjAAH4AABmAAD2AABAADZnADOjAABCADYVADRbAAHiADXhADUXAAAWADWlAAGkAAGsAABEAABmAABOAFKRAEHfAD2ZADpJADgTAABWADihAADOADkdAAByADmpAACkADorAADWAAEGADrLAAFYADtpAACkAD1hADwTAABAADydAAByAD0VAAEOAAGyAAGoAD-hAD5JAADOAD7TAABAAD9VAAEOAAE6AEETAEBJAABWAEDVAAEOAAE6AEGVAAEOAAE6AE1ZAEKLAAFYAEiJAENTAABWAEZhAEQdAAByAESVAAEOAEUjAAA8AEWnAAFKAEYpAACsAAAGAEbdAAByAEdVAAEOAEfbAAA6AEhpAACsAAEkAEkdAAByAEyTAEthAEopAACIAEqlAAEQAEsnAAA-AAAGAEvVAAEOAExpAACsAAGoAE0VAAEOAAGyAE_TAE4JAABWAE8hAE7VAAEOAAE6AE-bAAA6AAAAAFHhAFEJAFDVAAEOAAE6AFGVAAEOAAE6AFJbAAA6AAAAAGkfAF1JAFOhAADOAFeTAFbZAFSLAAAsAFUdAADyAFWVAADuAFYpAACKAFanAAE4AAAGAFdVAADuAAE6AFyZAFnLAFidAAAiAFkpAAASAFmrAAAkAAEGAFtdAFqpAAC6AFsVAACOAAEkAFvjAABQAFxrAADWAAEGAF0pAADMAACIAGFLAF-ZAF5dAAAiAF7nAACiAF9pAAASAAAGAGAnAACiAGEbAGDpAADMAAAGAAAAAGXTAGUhAGJdAAGWAGLVAAHeAGTZAGOjAABQAGQpAACIAGSnAAA-AAAGAAE6AGWjAABQAAHuAGZjAABQAGjhAGedAGdbAABiAAG4AGiVAGhXAAAWAAG0AAGyAAHuAHsZAGtLAGoXAAAuAGqdAAAiAGsrAAAkAADaAHFJAG6TAG1hAGypAACIAG0VAADuAAFCAG3VAADuAG5pAACKAAFCAHEhAG9pAADKAHDVAHAXAAAWAHClAADeAAGsAAFCAABAAHdTAHShAHPVAHKXAAAWAHMdAACOAHOlAAGkAAGsAHRpAACIAAFCAHcVAHVXAAAWAHbbAHYdAABiAHalAAGkAAGsAAHyAAGuAHrhAHqVAHhXAAAWAHjdAACOAHpnAHojAHnlAAGkAAGsAAG0AAB4AAGyAABAAH6JAH1hAH0VAHxXAAAWAHzlAADeAAGsAAE6AH5TAH4VAADuAAE6AABAAIELAIDnAH-dAAB2AICVAIBlAAGkAAD2AAE6AABOAIQTAIPhAIOVAIJXAAAWAINbAIMrAAHmAADYAAAAAAE6AABEAAAsAMHZAJKDAIVLAABcAIXVAADEAIpTAIaJAAC2AIoRAIhfAIehAABAAIgnAABOAABIAInjAIkhAAC4AImnAABCAABIAACmAACWAJBhAIyJAIxRAIufAADQAIwjAAA8AACmAACWAJARAI5fAI2dAACuAI4nAABOAAB4AI7bAACwAI_jAI-nAABCAABKAACmAACWAJJfAJIRAJFdAACuAJHrAADYAAEGAACWAACeAJmLAJjnAJYJAJPhAABIAJRTAAAsAJTdAAAiAJVpAAASAJXVAAFQAAEkAJadAAAiAJcpAAASAJebAAAQAJiRAJhfAABOAAF2AAD8AJlbAACGAAC8ALOJAKLTAJyhAJrpAACIAJxfAJuRAABAAJwbAABUAAD8AAF2AKAfAJ9RAJ2pAACKAJ4rAADYAJ6VAADuAJ8nAABOAAAGAJ_VAADuAACWAKCVAADuAKEbAABUAKKnAKJRAKIpAACKAAF2AACWAABKAKnhAKkfAKVRAKQpAACkAKSXAADgAKUnAABOAAAGAKjbAKiVAKZXAAAWAKbdAABiAKdlAADeAKfnAAGmAKhjAAA8AAIGAACWAAD8AKmpAADKAAF2ALBRAK2fAKzVAKsXAAAWAKudAACOAKwjAABmAKynAABOAAIGAK1pAACkAAEkALAbAK_VAK6dAABiAK8XAAAWAK-lAAGkAAGAAACeAAGCALNfALMbALLVALGdAABiALIXAAAWALKlAAGkAAGAAACWAAD8AABAALwfALVRALSpAACkALUnAABOAAAGALvTALkhALjbALadAABiALiVALdpAACIALfXAAAWALhnAAA-AAAGAACWAAD8ALuVALtbALodAABiALqXAAAWALslAAGkAAE-AAD8AACWAADCAL2TAL1hAL0nAAA-AABgAAFMAMGRAMFhAMEjAMDbAMCVAL9dAABiAL_XAAAWAMBlAAGkAAFOAAGyAAG4AACmAAFMAADCAORDANcJAMnhAMMnAAE8AMkRAMhfAMQTAABAAMSXAADgAMUdAADoAMWlAADeAMYVAADmAMarAADiAMcbAADkAMejAAA8AMgpAADKAADcAMjjAAA8AACmAMmjAAA8AAG-ANLTANIRAM9fAMsLAABcAMuVAADuAMwXAACAAMybAABUAM0dAADyAM2jAABaAM4lAADqAM6pAADwAM8rAADsAADcAM_LAABcANBbAABUANDVAADuANHjANGnAABCAABKAACmANKbAABUAABYANVRANUnANPbAAHiANTfANSjAABCAABSAAA0AAA-ANbfANanANZbAAHiAABYAAA-AABAANsnANfLAABcANhbAAHiANrRANkjAABCANqhANpfANoTAABAAAAsAACmAAGqAABYAOERAN1fANwLAABcAN0TANzhAABAAABIAAAsAN_hAN-jAN5LAABcAN9TAN8bAABSAABKAAAsAACmAODTAOCLAABcAABIAAA-AOQfAOPbAOILAABcAOOTAONjAOMhAABSAABIAAG-AAAsAABYAABOAPvRAPGfAOjJAOahAOXTAABAAOZVAADmAAE6AOeTAOdVAADuAAE6AOiVAOhjAABmAACMAAE6APFVAOmjAABmAO2hAOpXAAAWAOrTAABAAO1LAOwnAOvbAAAQAAAAAO0bAOzdAABiAAFmAAAAAAAsAPELAO7nAO6bAAAQAAAAAPDTAO-XAAAWAPCbAPBdAABiAAFmAAAAAAA-AAHuAAE6APYhAPLJAPKpAADKAACYAPXnAPQLAPPpAAAUAACYAPWTAPVpAPUVAAEkAAE6AACYAAAsAABgAPiTAPhbAPcJAABUAPgLAPfnAAAQAABgAAFMAAAAAPubAPtpAPmdAABiAPsjAPrVAPqlAAGkAAFwAACeAACMAAA2AAAAAABkAeMZAQlLAQgFAQHBAP2DAABuAP4RAAFqAP-fAP7dAAAiAP9nAAFoAAB0AQAXAAAuAQCdAAAiAQGnAQFrAAAkAADaAAB0AQJdAAAiAQLDAABuAQfnAQWJAQPhAABIAQRTAAAsAQVfAQURAABOAAEWAAGWAQYXAAAuAQeRAQbfAABOAQdrAAAkAADWAACaAAB0AQidAAAiAQkpAAASAABoAXBJASSTARBhAQ8FAQzBAQsRAAEIAQufAAFaAQwVAADuAQypAACIAAFCAQ1dAADyAQ5fAQ4RAABAAAEWAQ7pAACIAAC6AQ-pAACIARAdAADyAABoAR7FARgBARFRAAEIARHDAACQARJVAADuARbfARMbAABUAROXAACAARQpAACKARanARTdAADyARVrAAGGARXjAACmARZlAAF0AADcAAAIARdXAACAARfpAACKAAFCARidAADyARwfARvRARmVAADuARorAADYARqpAACKARsDAACQARunAABOAAB0AAEWARyVAADuAR6RAR1DAACQAR5nAR4rAAGKAADWAABgAAEWAR9VAADuASNRASEfASBpAACKASDrAADYAAB6ASGdAADyASKBASJXAACAAAAwASMpAACKAABoASRBASQXAACAAAAwAACWAUihATzFAS-BAStRASYfAAFaASaDAABkAScXAAD6ASebAABYASgpAAAyASiVAACWASsnASljAAA8ASnrAADiASpdAAD-ASrlAADeAADcAAAIASvfAAFaAS1DASyVAAE6AS0jAAA8AABmAS7VAS4XAAAWAS6lAADeAAGsAS9jAAA8AABmATYdATBDAACqATRfATERAADoATGVAACOATIpAADKATQXATLjAAAYATNbAABiATPlAADeAAEiAACaATTVAACOATVpAADKATXlAADeAAGQATufATtRATcVAADmATerAADYATgnAABOATiXAADgATsDATljAAA8ATnbAAAAATppAACkATrlAADeAADcAAB0AAEWATynATxlAADeAAGQAABqAT1pAADKAUHfAT8RAT5XAADgAT7VAADmAAAwAUAVAT_dAACOAABoAUGBAUDjAAA8AUFrAADiAAB6AACWAUhBAUOVAULXAAAWAUNdAACOAABoAUQjAAA8AUgXAUfRAUWbAUVrAADiAAB6AUYDAABkAUenAUddAUclAADeAACCAABoAAAGAABmAAAOAAF2AWCBAVPFAU8RAUtfAUoDAABkAUqpAAAyAUsVAACWAAEkAUvbAABYAUxVAACWAUzdAAD-AU7jAU2XAAAYAU4DAABkAU6nAAG-AAAIAABSAVOfAVDDAVAdAACqAVCrAAFWAAEGAVJdAVGVAACOAVIpAAEMAAEkAVLjAACmAVNrAAGGAAEGAABAAVlVAVSdAACOAVUXAAAWAVifAVbDAVYRAABkAVarAAFWAAEGAVhjAVeRAABmAVglAAGkAAGAAAAOAVklAAGkAAGAAWBpAV0fAVpDAACYAVzXAVsRAACkAVudAAEMAVybAVxrAAHmAAEGAACUAAAwAWAXAV3dAAEMAV_bAV-RAV7DAABkAV9rAAHmAAEGAABAAACUAAAwAAEkAWqfAWVRAWSVAWHdAACOAWJXAAAWAWPFAWMDAAE6AWOlAAGkAAGAAWRpAACkAABoAWUpAACkAAEkAWlFAWkdAWZDAACqAWbVAACOAWjlAWebAABiAWinAWhjAAH4AABSAADAAAEQAAEWAWpVAWodAACOAAEWAACWAW6FAW5dAWuDAACqAW4RAWxVAACOAW3XAW0bAABiAW2jAAAYAABSAACgAABAAAGWAXARAW_dAW-VAACOAACeAAGWAABAAbLFAZoBAXpRAXQfAXHDAABkAXNhAXKTAABAAXMdAAD-AAGUAXPrAADYAAEeAXSDAABkAXUdAAD-AXoTAXdhAXYpAAAyAXabAABYAXcnAAA-AAB0AXnnAXgbAABYAXiVAACWAXkjAAG-AXmrAAIOAAEeAABIAAGUAYpfAYCDAXtdAACqAXvnAABgAYBTAYAhAXzpAAA2AX1bAAAAAX3VAACeAX5jAACMAX7rAAFWAX9XAAGEAX_lAAF0AADcAABIAAB4AYghAYPTAYGdAAGIAYIbAAA0AYKpAAA2AYMXAAGEAYOnAAA-AAB0AYfdAYSVAACOAYUbAABiAYeXAYXjAAAYAYZpAAEMAYblAAF0AYdnAAHSAAD0AAGSAAGUAYkdAYjlAAF0AAEcAYonAYnlAAF0AAEcAABIAZHDAYsdAACqAYuVAAE6AY6TAY5jAYyhAACMAY0XAAAYAY2bAAAAAY4lAAH4AAGsAABmAZGnAY9bAAAAAZFhAZEjAZBXAAAYAZDlAAH4AAGsAABmAABAAAB4AZdTAZUhAZRVAZMdAACOAZOXAAAWAZQlAAGkAAGsAZTpAACIAAFCAZcXAZXVAAAWAZbdAZajAAAYAABmAAIMAAIKAZnhAZmdAZhVAACOAZlXAZkjAAAYAABmAAGSAAGUAABAAaIDAZrdAACqAZ3fAZ2RAZvnAABOAZxVAAE6AZ1TAZ0hAABAAABIAAB4AAEWAaHRAaGnAZ7bAAAAAZ_TAZ-pAAAGAAC6AaFhAaCVAAE6AaEpAAAGAAC6AAGWAABqAAEWAa2fAajRAagdAaNVAACOAadhAaQTAABAAacXAaTlAAD2AaVrAADYAaXpAACkAaZbAABiAabnAABOAAD0AAGSAaflAAD2AAEcAainAABOAAB0Aa1TAashAardAaoVAACOAaqlAAFwAAEiAAEWAa0lAazdAawVAACOAayjAAH4AAHsAAEWAAEcAADCAbKhAa_TAa8dAa7lAAFwAAGQAa-nAAA-AABgAbJdAbIRAbDVAACOAbHXAbGjAAAYAAGgAAGSAADCAAGUAAFMAc3DAb-BAbfdAbQVAACOAbYfAbTRAABkAbVpAACYAbXrAAFWAAB6AbaRAABkAbeXAbdpAAEMAAFCAAAwAblfAbiRAABkAbkpAACYAABoAbnRAABkAbxVAbqXAAAWAbuTAbtlAAGkAAGsAbwlAAGkAAGsAb9XAb8pAb5TAb2hAACIAb4jAAAYAABmAb7jAAAYAABmAABoAAAwAcQfAcLRAcGVAcDdAACOAcFpAACkAABoAcKXAcJlAAGsAACCAAAwAcPVAcOdAACOAAEWAACWAckdAcTVAACOAcjRAcchAcblAcYTAAFwAcajAAH4AACmAACCAciTAchjAcglAAH4AACCAACmAACeAACWAc2RAc1pAcuTAcphAACIActjAcslAAH4AAGQAACmAc0hAczjAcylAAH4AAGQAACmAAGWAABoAAEWAd3TAdChAc_dAc8VAACOAc-lAAFwAACCAdBnAAA-AAB0AdefAdHRAdGpAACkAAGoAdVVAdKdAACOAdUnAdNXAAAWAdTBAdSjAdRlAAGkAAEcAAAOAACaAABIAddBAdcnAdbjAdalAAH4AACCAAHuAABIAACWAd2BAdtVAdidAACOAdkXAAAWAdsnAdrRAdqjAdplAAGkAAEcAAAOAAIKAABIAd1RAd0nAdzjAdylAAH4AACCAAHuAABIAAGuAAFMAd9fAd8dAd7VAACOAAGyAAGUAeDBAeCdAeBVAACOAAGyAAGUAeLRAeKhAeJdAeIVAACOAAGyAAGUAAFMAADCApWDAjLFAgkBAeRLAABuAfDfAeqhAeVJAAFaAepTAeYRAABAAeadAAGIAecbAAGCAeeVAACeAegXAAGEAeijAACmAekpAAF2AemlAAF0AeorAAGGAADcAAAsAesnAABgAfCTAfBJAewRAAEIAeyVAADuAe0XAACAAe2bAABUAe4dAADyAe6jAACmAe8lAAF0Ae-pAAF2AfArAAGGAADcAABIAAA-AgLRAfsJAfbhAfITAAEIAfKnAAFgAfMXAAD6AfOdAAD-AfQlAADeAfSbAAD8AfUVAACWAfWjAAA8AfYpAADKAfarAADiAADcAfdTAAEIAffdAAD-AfhbAAD8AfjVAACWAfrpAfmXAAD6AfqlAfpjAAH4AABSAAFwAACIAfudAAD-AgKTAf_hAfybAAD8Af0VAACWAf2XAAD6Af4jAAEKAf6pAAEEAf8lAAEAAf-rAAECAADcAgBbAAD8AgDVAACWAgJjAgGXAAAYAgIlAAH4AAFuAAGqAAAsAgfJAgQhAgPnAAFgAABOAgeTAgTdAADyAgVVAADuAgXXAACAAgdlAgcpAgbnAAAGAABOAACkAAD2AABAAgjnAgipAAAGAACkAABOAhidAhHJAhChAgpnAAFgAgrTAADyAgtpAADKAg7fAgwRAADoAgyjAAA8Ag0lAADeAg2bAABiAg6VAg5XAAAWAACaAAEiAhBRAg-jAAA8AhAlAADeAAGQAABOAhETAADyAhGnAAH6AAA-AhJLAABuAhLnAAH6AhhhAhYfAhXTAhQRAABAAhWXAhTVAAAWAhVlAAGAAAEiAACaAAAsAhgRAhflAheTAhdrAAEGAADWAAAsAAGQAABOAABIAjKRAitJAh-hAh5fAhoTAABAAhqLAABuAhsXAADgAhuVAADmAhwbAADkAhyjAAA8Ah0pAADKAh2lAADeAh4rAADiAADcAh7LAABuAh9nAAFgAABqAigTAiRfAiCLAABuAiEVAADuAiGXAACAAiIbAABUAiKjAABaAiMpAADwAiOlAADqAiQrAADsAADcAiTLAABuAiVVAADuAiXbAABUAiZXAACAAiflAienAidpAAAGAAC6AABqAAGQAisfAirlAikVAAGkAimjAAH4AiqnAippAAAGAACIAAA-AAFwAAGWAivLAABuAjBfAjATAizhAABAAi_lAi2VAAGkAi4XAAGsAi-nAi7bAAC8Ai9jAAH4AAGqAABIAAFuAAAsAjJTAjIlAjHnAjGpAAAGAAC6AABqAAGQAAAsAAByAnxBAkyLAkRfAjeRAjZhAjSJAAFMAjUTAABAAjWVAABsAjYdAAHwAADSAjbVAABsAjddAAHwAADSAjwhAjhJAAFMAjrdAjkTAAH2AjmnAABgAjopAAEMAjqrAAG8AAB6AjvVAjupAAFEAABoAADSAkIdAjznAABgAkHTAj8VAj3JAADuAj5pAAEMAj7rAAG8AAB6AkGXAj_JAACAAkBjAAAYAkDpAAEMAkFrAAG8AAB6AAAwAAA-AkOTAkNVAkMpAAFEAABoAADSAkQpAAFEAABoAkXRAkUdAAHwAkWVAABsAADSAkbdAkanAAB2AABOAkxVAkqhAkjJAkgXAAAWAkilAADeAAD2AkppAkmXAAAWAkolAAGkAAD2AABoAkwTAktXAAAWAkvlAAGkAAD2AABAAADSAmCJAlxhAlUVAk3TAADuAk5XAAAWAlLRAlEdAk9fAADmAk_pAADKAlBbAABiAlDjAAA8AAAOAlKbAlHfAADkAlJjAAA8AAAOAACUAlRfAlOpAADKAlQjAAA8AAAOAlTlAADeAAGsAlwdAlXpAADKAllRAlaTAADyAlkXAldfAADgAlfjAAAYAlhbAABiAljlAADeAACCAAAwAlvfAluXAlpTAACAAlrjAAAYAltrAADiAAB6AAAwAACkAADSAl3TAl0VAADuAl2dAADyAADSAl7dAl6pAAEMAACIAmBVAmAjAl_lAAGkAAFwAAC0AADSAnUdAm3VAmaRAmHnAAHgAmZhAmYTAmLXAAAWAmNpAAEMAmXjAmQbAABSAmSfAABAAmUlAAGkAmWrAAEGAAB6AAAOAAAsAABIAmufAmtTAmeXAAAWAmgbAABiAmmhAmjpAAEMAmlrAAEGAAB6AmsjAmplAAGkAmrnAABgAABIAAAOAAAsAm2hAmxXAAAWAm1rAm0TAAEGAAAsAADYAABEAnTTAnERAnDXAm-hAm9lAAGAAACCAnAbAABiAnCjAAAYAAGqAAAwAnQfAnPXAnIbAABiAnMhAnLlAAGAAACCAnOjAAAYAAGqAAAwAnSpAAEMAACkAAAsAnwTAnvVAngRAndhAnaXAAAWAncpAAEkAABoAnflAAGkAAFuAnsfAnjXAAAWAnrbAnohAnnjAABSAAAOAnqlAAGkAAFuAACUAnulAAGkAAD2AADSAAAsApLRAocfAoLJAn8hAn3TAABAAn5XAADgAn7VAADmAAAwAoCTAn_VAADuAoBdAADyAADSAoGdAoFpAAEMAACIAoKVAoJjAABmAAC0AADSAoVVAoOpAAFCAoQXAAAWAoUdAoTjAABmAAAOAABoAobdAoaXAoZlAAGsAACCAAAwAADSAoydAolhAoiJAohpAADKAAF2AokpAAEMAAF2AovTAooJAADyAoqbAABiAouLAotnAAB2AABKAABGAoxpAAEMAAA2Ao-hAo9pAo2JAADKAo8VAo7jAo6lAAGkAAGQAACmAADSAABoApKTApJVApIpApDJAADuApHbApGlAAGkAAGQAACUAABoAADSAAGWApRfApQdApPbAABiAABYAAByApVdApUpAAEMAAAyAAByArSFAqdBAp-fApvhApcJAAFaApiTApfRAABAAphdAAGIAACuApudAptXApmRAAD6AponAAHSApqjAAAYApsrAAGGAAEYAAAaAACuAp9dApynAAHSAp8XAp1RAAD6Ap7TAp4JAACAAp6rAAGGAAEYAAA-AAAaAACuAqCRAqBdAAD-AACuAqcXAqNJAqKhAqJdAqIpAADKAACkAACuAqMTAACAAABAAqTLAqSnAqRdAAB2AACuAABOAqbhAqaTAqZdAqYrAAEGAADYAACuAAAsAABEAAAaArRRAq2fAqvJAqkhAqjXAADgAAAaAqoTAqnXAACAAAAaAquXAqtdAqspAAEMAACIAACuAAAaAq1XAq0dAqzrAADaAAEYAACuAAAaArQdArPrArEJAq7hAADiAq9TAADyArDXArCnArBpAAEMAACIAAA-AAAaArOXArJLArInAAB2AABgArNhArMTAAEGAAAsAAFMAAAaAADWAACuAABkArwdArtJArahArZXArYVAAAWAAE6AAAaArcTAADyAriBArhXArgpAAEMAACIAAAaArsRArpfAroXArnVAAAWAAE6AAAaArrpAAEMAAA2AABkArvbAABiAAAAAACuBM3LA6qJAv3ZAr2TAAAsAtghAsrDAr6HAABcAsQFAsFBAr-fAAFMAsARAABkAsCXAAAuAsElAADeAAGsAsHXAAAuAsPRAsKfAABEAsMdAAAiAsOrAAAkAADWAACaAscBAsTfAAFMAsVXAAAuAsXdAAAiAsZrAAAkAsbRAABkAADaAsifAsfRAABEAshXAAAuAACaAskdAAAiAsmXAAAuAsqRAsprAAAkAADWAACaAstnAABIAtbHAtEFAs1RAsyfAABEAs0BAAFYAABgAs3XAAAuAs_fAs6BAADOAs8dAAAiAs-bAAAmAAHcAtBdAAAiAtDrAAAkAADaAtOBAtHRAAFYAtJXAAAuAtLfAADOAtNrAAAkAADaAtafAtRRAABEAtZbAtUXAAAuAtWdAAAiAtYjAAGqAAIGAAC8AABgAtdXAAAuAtfdAAAiAAB0AuaHAtjDAABcAt1FAtuRAtnBAAFYAtpdAAAiAtrXAAAuAttrAAAkAAEGAt0fAtxdAAAiAtzrAAAkAAEGAABAAuDBAt4RAAFYAuCfAt7nAACiAt9XAAAuAt_dAAAiAuBrAAAkAAEGAABAAuRRAuKfAuHrAAAkAuJdAAAiAAEGAuQnAuNdAAAiAuPrAAAkAAEGAABgAuZfAuYnAuVdAAAiAuXrAAAkAAEGAADAAABAAvWBAvPFAuqDAufRAABkAupfAuiXAAAuAukrAAAkAumbAAAAAuolAAFGAAGAAABAAvCRAu1fAuupAAAyAuwnAABOAuyXAAAuAu0VAACWAAAKAu3bAABYAu9nAu6dAAAiAu8rAAAkAAEGAu_VAACWAvBXAAAuAAAIAvOfAvFXAAAuAvLnAvIdAAAiAvKrAAAkAAEGAvNdAAAiAAB0AABAAvRXAAAuAvTdAAAiAvVrAAAkAAEGAvufAvjRAvaXAAAuAvcdAAAiAvgFAvfrAAAkAAEGAvipAACkAABoAvrFAvoDAvnXAAAuAACaAvqXAAAuAACaAvtXAAAuAACaAvyFAvxdAAAiAAGWAv2RAv1dAAAiAAGWAABAA1vDAyKhAv7HAABcAxFFAwYBAv_fAAFMAwVRAwCTAADCAwEnAABIAwGVAACWAwIXAAC-AwKdAAHwAwMjAAHuAwObAAD8AwQlAADeAwSpAAGoAwUrAADiAADcAwXnAABIAABOAw0RAwvfAwcTAABAAweXAADgAwgnAABIAwiVAAGuAwkdAADoAwmjAAHuAwobAAHyAwqlAADeAwspAAGoAwurAADiAADcAwxnAABIAwzlAADeAAGQAxEdAw3nAABIAxDXAw6TAACAAw8jAAF4AxCfAw_VAAGcAxBlAADeAAEiAABOAACaAAByAxhBAxIfAAFMAxURAxLTAADCAxNdAAHwAxTVAxQXAAC-AxSjAAHsAAAOAADSAxYdAxXnAABIAABOAxgVAxdXAxcpAAF6AABoAxfrAADiAADYAADSAx7RAxufAxlTAABAAxnXAADgAxpdAADoAxtVAxspAAFCAABoAAAwAx0dAxxnAABIAxzlAADeAAGQAx6pAx5VAx4nAABIAABqAADSAABoAyJdAyGfAyFXAyATAACAAyCnAABIAyEpAAF-AAAyAACaAyIpAAF-AAAyAAByA0ITAzZFAyOHAABcAyyRAyRBAADCAylfAyUXAACAAyWnAACEAyYVAAGyAyabAAG4AycjAAG2AyedAADyAyglAADqAyipAAG6AykrAADsAADcAyndAADyAypVAAGyAyxnAysXAACAAyubAAC8AywpAAAGAAC6AABqAzKfAzHBAy2nAABgAy4VAAGyAy6XAACAAy8bAAG4Ay-jAACmAzAdAADyAzClAAFGAzEpAAF2AzGrAAG8AADcAzJdAADyAAByAzMdAADyAzYBAzPVAAGyAzRXAACAAzXlAzWnAzVpAAAGAACkAABOAAD2AAByAzbHAABcAzxBAzeRAADCAzofAzhdAADyAznVAzkXAACAAzmjAAGgAAAOAADSAzqdAADyAzwVAztXAACAAzvlAAFiAAD2AADSA0FRAz8fAz1dAADyAz7VAz4XAACAAz6pAAFCAABoAADSAz-dAADyA0EpA0DVA0ClAAFiAAGQAADSAABoA0HdAADyAAByA0oFA0nnA0MHAABcA0aBA0PfAABgA0ZRA0SbAAC8A0UdAAB2A0WVAACWA0YpAAAGAACIAABAA0cdAAB2A0mRA0lfA0klA0hVAAGeA0jpAAAGAACIAAFwAAGWAAByAAA-A1EBA0rHAABcA0zdA0uRAAHwA0yfA0xnAABgAAA-AABAA09fA08VA07pA04RAAFCA06lAAFGAAFwAABoAADSA1DRA1CVA1BlAAHoAAFwAADSAABAA1kRA1XfA1IHAABcA1SdA1NVA1MpAAFCAACIA1RXA1QnAAB2AAA-AAAwA1WVA1VpAAFCAABoAADSA1ZHAABcA1jdA1ipA1hbA1gXA1fnAAB2AAA-AACgAAA0AAA2AAGWA1ufA1nHAABcA1tdA1spA1rnAAB2AAA-AAAyAAByAABAA59HA4AFA2phA2MfA11BAADOA2LRA14TAABAA16XAADgA18pAAHKA1-nAABIA2AVAAHMA2CbAAHkA2EdAADoA2GjAAFSA2IlAADeA2KrAADiAADcAABkA2mRA2jBA2QTAABWA2SnAABIA2UVAACWA2WdAAEWA2YXAACaA2apAAHKA2cbAAD8A2ejAAFSA2glAADeA2irAADiAADcA2lnAABIAABgA2onAABIAABOA3rTA3WfA3BBA2uRAABWA2wnAACiA2yVAAE2A20dAADyA22XAACAA24pAAF2A26bAAGiA28jAACmA2-lAAGQA3ArAADWAADcA3VRA3EVAAE2A3GnAACEA3IXAACAA3KdAADyA3MpAAHCA3ObAAGiA3QjAAHAA3SlAADqA3UrAADsAADcAABkA3iRA3ZBAABWA3hnA3cdAAB2A3eVAAE2A3gpAAB-AACYAABgA3qnA3ldAAB2A3nVAAE2A3ppAAB-AACkAABOA37BA3wfA3vnAACiAAA-A36RA3zdAAEWA31VAACWA35pA34nAAB-AAA-AACIAABAA3_nA3-pAAB-AACIAAA-A5ABA4XfA4EhAADOA4UTA4HRAABWA4JnAACiA4TVA4SbA4NdAADyA4PXAACAA4RjAAFkAAFmAAAAAAE6A4WnAACiAAA-A4xRA4aTAABWA4mhA4dnAABIA4lVA4gXAACaA4idAAEWA4kjAAFyAAFmAAE6A4odAAEWA4qXAACaA4wVA4vjA4ulAAEiAAFwAACMAABeA4_nA40hAABIA4-TA43dAAB2A49VA46XAACAA48lAAFiAAD2AAE6AABAAABOA58RA5lfA5QhA5FTAABAA5HXAADgA5JdAADoA5PVA5MnAABIA5OjAABmAAFmAABeA5eTA5TnAACEA5dVA5WXAACAA5cbA5ZdAADyA5bjAABmAAFmAAAAAAE6A5knA5jVA5ijAABmAACMAAE6AAA-A57nA5ohAABIA5yTA5rdAAB2A5xVA5wpA5vrAAB8AAFWAACYAAE6A56pA55bA52dAAB2A54rAAB8AAEGAAAAAAA2AABgAABkA6pdA6AnAAB2A6oXA6lhA6YfA6FRAADgA6RFA6ITAACAA6QBA6LpAAF2A6NjAACmA6PrAADiAAEYAABkA6XBA6UTAACAA6WpAAF-AAAGAABkA6kBA6bTAACAA6hFA6gRA6frAADiAAEYAABOA6jpAAF-AAAGAABgA6nTAACAAAA-AAAaAACuBByZA_dFA72DA6vHAABcA7TBA6yRAABkA7KfA61pAACYA7JhA7GTA65bAAAAA67XAAAuA69rAAAkA6_dAAAiA7BVAACeA7DjAACMA7FlAAFGAADcA7IbAAAAAABUAADKA7MVAAE6A7ShA7RTA7QjAACMAABmAADuAADmA7VXAAAuA71RA7kfA7ZnAABOA7fhA7cTAABAA7eVAAE6AADuA7hVAAE6A7jbAAAAAAGmA7mdAAAiA7uhA7rTA7qnAAA-AABqA7tVAAE6AADuA70TA7znA7ypAAAGAAC6AABqAACgAACaA9WHA8xBA76RAAFYA8WfA79dAAAiA8ThA8QTA8BpAAA2A8DbAAAmA8FXAAAuA8HrAAAkA8JnAAA-A8LVAACeA8NjAACmA8PlAAGQAADcA8SbAAAmAABUA8VpAAF2AADKA8qhA8hTA8adAAAiA8cXAAAuA8epAACIA8grAAAkAADaA8pVA8kXAAAuA8mdAAAiA8orAAAkAADaAADuA8wVA8tXAAAuA8vbAAAmAADkAADmA8zdAAAiA81XAAAuA9DnA84rAAAkA8-TA87hAAA-A89pAAB-AADKA9ChA9BbAAAmAABUAAEGA9ThA9SfA9PRA9ITAABAA9OVA9LpAACkA9NbAAAmAABUAADuA9RbAAAmAAHcAABgA9VbAAAmAAGmA-4BA95RA9kfA9bpAAAyA9dnAABOA9fbAABYA9jhA9iTAABAAABUAADKA9mbAABYA9unA9tTA9qhAAA-A9spAAAyAADKAABUA94hA93TA9ypAAAyA90XAAAuA92VAACWAAAIAABUAAGmA-ZfA-ShA-HTA9-pAAA2A-AnAAA-A-CbAAA0A-EXAAAuA-GVAACeAAAIA-LnA-KbAABKAABUA-NXAAAuA-RVA-QdAAAiAAB0AADuA-WnA-VjAACmAAA8A-YpAAF2AADKA-phA-iTA-dXAAAuA-fnAAA-A-hdAAAiAAB0A-kXAAAuA-oVA-nrAAAkAADaAADuA-3TA-sXAAAuA-wnA-vrAAAkAADaA-2VA-1bA-0dAAAiAAB0AADkAADmAABAA_IfA_FRA-8nAABOA--XAAAuA_ApAACkA_EhA_DdAAAiAAB0AADKA_HXAAAuAACaA_cnA_PTA_MhAAA-A_OrAAAkAADWA_XRA_SdAAAiA_WhA_VrAAAkAADWAAGWA_bhA_aXAAAuAACaAABAAABgBA9HBAOBA_hDAABcA_jRAAFYA_zfA_mnAACiA_yhA_vTA_qdAAAiA_sXAAAuA_upAACIAAAGA_xdAAAiAAGwAAFgBAFhA_8TA_3XAAAuA_5nAAA-A_7pAACIAAAGA_-XAAAuBACnBABrAAAkAADaBAEdAAAiAAGwBANTBAMnBAJXAAAuBALrAAAkAADaAAFgAABABAQDAABcBAonBAdRBAUfAABOBAchBAXTAAA-BAZrAAAkBAbXAAAuAAFcAAFaBAnTBAghAAA-BAmfBAjrAAAkBAlXAAAuAAD4AAFaAAEIBA8hBAzTBAyfBAtRAABABAxbBAwpAACIAAAGAAC8AABgBA7fBA6RBA3XAAAuBA5dAAAiAAGwAAEIAABgAAFgBBHhBBETBBBdAAAiBBDpAACIAABoBBGdAAAiAAGOBBdfBBMRBBLrAAAkAADUBBYBBBRDBBQrAAAkAADUBBXnBBUdAAAiBBWrAAAkAADUAAFgBBcTBBbXAAAuAACaAAEIBBxBBBsRBBhXAAAuBBjdAAAiBBrTBBonBBnrAAAkAADUBBqDAABkAAB0AAGMBBwTBBvXAAAuAAHUAABAAAFaBIQFBE5DBCinBB3HAABcBCPBBB6fAABgBCMRBB9bAAC8BCLTBCAhAADABCCVAACWBCEdAAB2BCKjBCHXAAC-BCJpAAAGAADKAAA8AABUBCOpAAAGAACkBCbRBCSpAAAGBCaTBCXfBCWhAABAAADKBCZdAAB2AAC6AACKBCffBCedAAB2AAByBChdAAB2AAByBD6RBDJBBC-hBC7TBCofAABABCqHAABcBCsVAACWBCujAAEKBCwdAAHwBCyXAAC-BC0bAAD8BC2lAAICBC4pAAEEBC6rAAIEAADcBC9VAACWAADuBDAVAACWBDITBDDHAABcBDFXAAC-BDHbAAD8AAGmAAA-BDLHAABcBDnhBDWfBDPTAABABDVVBDSXAAGcBDUpAAFCAACKAADuBDiTBDhdBDglBDbVAAGeBDdjAAH-BDfrAAEGAADWAAGQAABqBDmVBDllAAGeAAGQAADuBD5TBD0fBDzjBDsVAABmBDuXAAH8BDybBDxdAAIAAAHqAAGmAAA8BD4dBD3bAAIAAAGmAABqAAA-BE4fBEdBBEahBERTBEAHAABcBECVAACeBEEjAACmBEGdAAH2BEIXAAH0BEKbAAGCBEMlAAFGBEOpAAF2BEQrAAG8AADcBETHAABcBEZVBEWlAAFGBEYpAAF2AACKAADuBEcpAAF2AADKBEfHAABcBEvhBEudBEpTBEoXBElVAAGcBEnlAAGAAAEiAACaBEtVBEsXAAGcAACaAADuAAByBE3TBE2dBE1XBE0jAAH8AAA8AACaAAByAAA-AABOBGbHBF-BBFVfBE-pAAF2BFUTBFThBFCRAABABFEnAACiBFGXAACgBFIbAAGCBFKVAACeBFMdAAGWBFOjAACmBFQlAAGQBFSrAADWAADcAADKAACKBF5RBF2TBFrhBFaVAACWBFcdAAEWBFenAACcBFgXAACaBFibAAD8BFkpAAEEBFmjAAEKBFolAAEQBFqrAAEUAADcBFtVAACWBFvdAAEWBFznBFypAAB-AADKBF1XAACaAAHqBF4VAACWAADuBF9pBF8nAAB-AABOAACkBGSpBGBnAAB-BGRRBGQfBGFVAAFCBGPTBGIhAABABGMXBGLjAAAOAAA8BGOdAABoAAHqAADuAABgAABkBGafBGZTBGYhBGXRAABAAABkAADKAACKAACYBHxBBHUTBG3hBGsfBGhRAABABGjbAAGCBGlVAACeBGrXBGqdBGprAAEGAAEYAACuAAACBGyRBGxdBGwrAAEGAAEYAACuBG2rBG1dAAEGAACuAADYBHHfBG8nBG7pAAF2AADKBHGXBHBRBHAjAACmAAA8BHFdBHEjAACmAAA8AAB0AAAaBHPRBHMnBHLdAAB2AACuBHObAAD8AAGmBHTnBHSrAAB8AADYAABOBHohBHdfBHcVBHZRAACWBHbpAAF2AACKAADuBHhRBHgVAACWAADuBHnpBHmrBHlnAAB8AABOAADYAACKBHwpBHrfAAF2BHvRBHubAAD8AABUAABAAACIBIPRBIKfBH7TBH2hAABABH6XBH5rAADaAAEYAAAaBIDhBICVBIBXBIArAADaAAEYAAAaAADuBIJpBIInBIHdAAB2AACuAAA-AACIBIOnBINrAAB8AADWAABgAABkBLQDBITHAABcBJpBBJKTBIzhBIiRBIZfAABABIbdAAHwBIhVBIelAAHoBIgpAAEkAABoAADSBIqfBIldAAH2BIpVBIopAAEkAABoAADSBIudBItrAAEGAADYBIyVBIxpAAEkAABoAADSBI3fBI2rAAG8AADUBJDRBI6dAAHwBJCVBJBpBJAbBI_lAAHoAAHYAACUAABoAADSBJJdBJIrBJHnAAB2AABOAADUAAHWBJodBJNRAAHwBJdfBJYhBJRnAABgBJXVBJWXBJVpAAHIAACKAAGMAADuBJcpBJbnAABgAAA-AACIBJnhBJmpBJlXBJkrBJjnAAB2AABOAADYAAGMAACKAABAAACyBKnRBKCTBJ3fBJuhAABABJyVBJxpAAFCAADKBJ2XBJ1lAAGsAACCAAAwBKBhBJ8dBJ7rAAEGAADWBKApBJ_VAAEkAADSAABoAAFaBKehBKddBKMfBKLVBKKXBKJpAAFCAACKAAGMAADuBKcXBKbpBKQnAAB2BKabBKZVBKYjBKXlBKWrAADcAADWAAGQAACmAADuAABKAACKAAGMAACyBKmfBKldBKkpBKjVAAFCAADuAACIAACyAAFaBLFfBLETBLDdBKyhBKxVBKwbBKvpAAEkAAAyAABYAACWBLCVBLBbBLApBK_XBK4nAAB2BK-jBK9lBK8rAADcAADUAAHYAAA8AACaAAAyAABYAACWAAByAAEIBLPTBLOdBLNhBLMpBLLVAAEkAACWAAAyAAFaAAByAAEIBMgHBMJBBMITBL5hBLkfBLXRAABABLZdAAGWBLbXAACgBLdnAACiBLjVBLibBLhjAABSAAFmAAAAAABeBL0RBLnnAACcBLzbBLyVBLrlAAEQBLtdAAEWBLvXAACaBLxjAABSAAFmAAE6AAAABL4nBL3rAAB8AADYAABOBMHnBL8fAACiBMERBL_dAAB2BMDVBMCrAAB8AAFeAAE6BMGrAAB8AADYAAFgAACQBMfRBMUfBMTTBMOhAABABMSnBMRrAAB8AAFeAAFgAACQBMehBMdTBMcnBMbpBMarAAB8AAFWAACYAABgAACQAAFaAABkBM2TBM1dBMyhBMrRBMqVBMnfAABABMprAAEGAAEYAAE6BMxBBMwVBMvrAAEGAAEYAAE6AABkBM0nAAB2AAFgAACuAACQBg7JBaqZBRrHBQgFBN7TBNUhBNJBBNARAABWBNCfAADOBNEpAACIBNGDAAC2BNIVAAE2AAFCBNLDAAC2BNNpAACIBNTfBNQRAABABNSbAAEyAAEgAAFEBNWDAAC2BNkBBNZRAABWBNffBNcpAAE0BNenAAE4AAAUBNhVAAE2BNjpAAE0AAFCBN0fBNxRBNopAACkBNqVAAE2BNsrAADYBNubAAEyBNwnAABOAAAQBNzbAAEyAAEgBN2bAAEyBN4VAAE2BN6pAAE0AAFEBOpDBOQhBOLRBOAfAADQBOCBAABkBOEnAAE8BOGXAAAaBOIdAACuBOKpAAHKAAAUBONnAAE8BOPpAAHKAAAUBOSdAACuBOUXAAAaBOeRBOXBAABkBObnBOarAAEYAAEGBOdrAAEYAAEGBOofBOjBBOirAADWAAEGBOlbAAAABOnrAAEYAAEGAABABPfBBPERBO1fBOuhAADOBOwdAAByBOypAAAyBO0VAACWAAEkBO7hBO4pAAAyBO6nAAFKAAAUBO9dAAByBO_VAACWBPBbAABYBPDpAAAyAAEkBPQhBPHfAADOBPJpAAHKBPPVBPMXAAAwBPOlAACCAAGsAAFCBPefBPTpAAF2BPdnBPcVBPXdAABqBPZlAACCBPbXAAAwAAGAAAEkAAAUAABABP7hBP4fBPrRBPkpAACkBPmXAADgBPodAADoBPqnAABOAAAUBPtpAAHKBP3bBP2VBPxXAAAwBPzdAACUBP1nAAFAAAAUAABsAAEgBP6pAAHKAAFEBQTRBQIfBP_pAACkBQHVBQCXAAAwBQEdAADSBQGnAABOAAAUAAEkBQSVBQRbBQMdAACUBQOXAAAwBQQlAACCAAGAAAGaAAGYBQffBQeVBQdbBQYdAACUBQaXAAAwBQclAACCAAGAAAEgAABsAABABRqDBQ5BBQkRAABkBQwfBQnTAAC2BQphAADOBQrnAABgBQtrAADWBQvpAACYAAAUBQyTAAC2BQ4hBQ1XAAAaBQ3rAADiAADaAABABQ7TAAC2BRFhBQ-nAAE8BREfBRBRAADQBRDdAACuAAIIAAFoBRbfBRORBRJXAAAaBRLnAABOBRNpAACkAAAUBRQdAACuBRanBRZVBRUXAAAaBRYbBRXlAAD0AAGAAAD8AACWAAIIBRpRBRonBRnVBRgXAAAaBRidAAB0BRmbBRllAAD0AAGAAAGCAACeAAFoAABAAABuBVHBBUQFBSdRBR-fBRxDAABkBR5TBR0hAABABR2pAAAyBR4nAABOAAAUBR7pAAAyBR9nAABOAAAUBSADAABkBSQTBSHhBSEpAAAyBSGnAAA-AAAUBSJbAABYBSPnBSMjAAG-BSOXAACAAAEaAAAQBSSbAABYBScnBSZhBSWjAAG-BSYlAADeAAEmBSbjAAG-AABSAAAQBTbTBSshBSlfBSipAAA2BSknAAA-AAAUBSnXAACABSppAACIBSrnAAA-AAAUBTADBSzfBSwnAABgBSypAACYAAAUBS1VAAE6BS3XAACABS9nBS6bAAAABS8pAAAGAAFCBS_bAAAAAAAQBTCXAACABTMnBTHfBTGjAACmAAEaBTLjBTKrAAGKAADaAAEaBTajBTPfAACmBTTVBTSdAADyAAB0BTZpBTYbBTXdAADyAAB0AAAIAAAKAAEaBTxDBTifBTfnAABgBThpAACYAAAUBTwhBTlVAAE6BTvpBTonAAAGBTsXBTrjAAF4AABmBTubAAAAAAAQAAFCAABABUFhBT6jBT1fAACmBT3XAAF4BT5lAADeAAGsBT-nBT9lAADeAAEmBUEXBUDpBUClAADeAAEmAAAUAAEaBUPfBUIjAACmBUMnBULbAABKAABSBUOpAAF2AAAUAABABVGDBUZfBUURAABkBUWpAACYBUYrAAFWAAB6BUrTBUihBUdXAACABUfdAADyBUhpAACIAABoBUkXAACABUmRAABkBUqVBUprAAGKAADaAAAwBVDhBU8XBUzpBUwVAAF6BUylAADeAACCBU1RAABkBU7VBU6nBU5rAADiAAB6AAAUAAFCBU-RAABkBVCVBVBrAADiAADaAAAwBVFRAABkAABAAABuBX3fBWARBVjTBVMhAABABVOrAADYBVgFBVZDBVSnAABOBVUVAAE6BVWXAACABVYbAAAAAAAQBVblAADqBVdnAABOBVfpAACkAAAUBVipAACkAAB6BV3hBVmXAADgBVyFBVtDBVqnAABOBVspAACkAAAUBVvnAABOBVxpAACkAAAUBV0pAACkBV2nAABOAAAUBV5pAACkBV9FBV8nAABOAAAUBV_nAABOAAAUBXQFBWnDBWKTBWHhBWGdAADyAAEWBWJXAACAAACaBWYhBWXXBWOVAAE6BWWdBWRjAAFmBWTbAAAABWVlAADeAAEiAAEWAACaBWabAAAABWcVAAE6BWmlBWlnBWkdBWjXBWijAAFmAABSAACaAAEWAAAQAAEQBWvTBWshBWrXAACAAACaBWuXAACAAACaBW9hBW8XBW7VBW6bBW5dBW2pAAF6BW4nAAEoAAAUAAEWAAEgAABsAACaBXPnBXOjBXNVBXMXBXLdBXKbBXJlBXIpBXHrAADcAAEUAAEqAAEQAAEgAAEWAACaAABsAAEsAADABXUTBXTdAADyAAEWBXkhBXjDBXidBXhVBXgXBXbpAAF6BXfbBXenAAEoAAAUAAD8AACaAACWAAEWAABuBX2DBX1dBX0VBXzXBXybBXxpBXwjBXvlBXurAADcAAEUAAEQAAEKAAEEAAD8AACaAACWAAEWAABuBZxFBZADBYLTBYAhBX9dAADyBX_nAAA-AABqBYCdAADyBYKnBYJRBYGbAAAABYIpAAAGAAC6AAEWAABqBYzhBYknBYdXBYQVAAE6BYWdBYTjAAFmBYVlAADeAAGQBYcRBYZbAAAABYblAADeAAGQAAEWBYjRBYgbAAAABYilAADeAAGQAACaBYydBYtXBYoVAABeBYqjAAFmBYslAADeAAGQBYxRBYwbAAAAAAAQAACaAABqBY_RBY-dBY9XBY4VAABeBY6bAAAABY8jAAFmAABSAACgAAGWAABABZMTBZLnBZEhAAA-BZIRBZHrAAGKAADWBZKXAACAAACaAABgBZchBZbnBZURBZTjBZSrAADiAADWAABwBZaXBZZVBZYpAAF6AAFEAABsAACaAABgBZwRBZvnBZujBZtdBZsVBZrXBZqbBZplBZopBZnrAADcAADWAAFEAAGQAAGaAACgAAGYAAGWAABwAABgAABABapnBaCTBZ1hAAA-BZ9RBZ8pBZ7jBZ6rAAGKAADWAACmAAF2BaBVBaAXAACAAACaAACWBaUhBaTpBaMXBaHVAAF6BaLRBaKlAADeAACCAACWBaSRBaRjBaQlAADeAAGQAAAOAACaAAF2BaoRBanDBamdBalVBakXBajbBaipBahjBaglBafrAADcAADWAAGQAACmAAF2AAGCAACgAACeAAGWAABuAABAAAFoBeMFBbfHBa8hBa5fBawBAADOBa2RBazTAABABa1pAAHKAAASBa4pAAHKAAASBa7pAAHKAAASBbATBa_VAAE2AAFQBbepBbLBBbEfAAF2BbKRBbHdAABoBbJVAACWAAFQAABABbPDBbOnAAAGAAA-BbdRBbUfBbTVAAFCAAFQBbcbBbXdAABoBbbVBbarAAB6AAEGAAFQAACGAABkAAASBdJDBcQfBbzhBbqRBblTAABABbppBboVAAFCAAFQAAASBbuBBbtpAAF2AAASBbydBbxpAAF-AAASAAByBcDTBb6RBb5VBb4pAAFCAAASAAFQBcABBb9nAABgBb_pAAF2AAASBcCdAADyAAByBcPpBcGBAAF2BcKRBcJnAAAGAAA-BcOdBcNnAAAGAAA-AAByAAASBcuRBcfhBcepBcZBBcWTAAEEBcYbAAD8AACGBcbdAAF-BcdnAAAGAABqAAASBcpTBcobBcjBAAD8BcldAADyBcnnAAC8AABqAACGBctpBcsnAAAGAAA-AAASBdIpBc9hBcydAAF-Bc4XBc3BBc2VAAF6AAFQAAByBc8BBc7nAAAGAABOAAByBdHTBdAdAADyBdGBBdDXAACABdFnAAAGAABOAAByAABAAAASBdnBBdmXBdbhBdUfBdPRAADgBdRTAACABdTpAAF2AAASBdapBdXTAACABdZVAAF6AAFQAAASBddTAACABdlpBdgfAAF2BdkRBdjbAAD8AACGAABAAAASAAAaBd1fBd0RBdzXBdshAADgBduTAACABdypBdxVAAFCAAFQAAASAAAaAABkBeLRBeKpBeJdBd6hAAF-Bd8TAADyBeIbBeHXBeGrBeFVBeEjBeDlAADcAAGQAABwAAFQAADWAAAaAACGAACuAAASAABkBg6DBftBBfYHBevhBeSfAADOBeiRBeVTAABWBeXnAAE8BehpBegVBebXAACaBeddAAEWBefjAAFyAAEwAAFQAAASBeupBenXBemnAAE8AABOBepdAAF-BetVBeslAADeAAD2AAEuAAASBfLTBeyRAABWBfAfBe1nAABgBe_pBe4dAAC6Be-VBe7XAACABe9jAAFkAAEwAAFQAAASBfKpBfDXAACABfFdAADyBfJVBfIlAAFiAAD2AAEuAAASBfXnBfOfAABgBfWRBfRdAAB0BfVVBfUbAAHcAACGAAFQAABAAAA-BfsdBfdhBfcpAAF-AAASBffTAADyBfrpBfqnBfpVBfkfAABgBfoRBfnbAAHcAACGAABAAAFQAAA-AAASAAF8Bg5RBgEfBf5hBfyXAADgBf0dAADoBf4VBf3pAAFCAAASAAEuBf_TBf-VBf9pAAFCAAASAAFQBgDpBgCVAAFCAAFQAAASBggHBgfnBgIhAAE8BgSTBgLdAAB0BgRVBgOXAACABgQlAAFiAAFsAAFQBgepBgdbBgcVBgXXAAAIBgZdAAB0BgblAAD0AAFsAACeAAA0AAASAAFoBg4dBglhBgkpAAF-AAASBgnTAADyBg3pBg2bBg1VBg0XBgznBgyjBgxlBgwrAADcAADWAAGQAACmAAA-AACgAACeAAA0AAASAAF8AAFqAABuBr7ZBmyDBjFFBiGnBhXHBhMBBhDRAABkBhFfAABgBhHVAAE6BhLTBhKhAAA-AADmAADuBhOVAAE6BhQdAAB0BhWTBhThAAA-BhVpAAAGAADKAADuBhlBBhaRAABkBhcfAABgBhiTBhfhAAA-BhhVAAE6AADmBhkVAAE6AADuBhxRBhofAABOBhuTBhrhAAA-BhtpAAAGAADKBhwbAAAAAABUBh9TBh0hAAA-Bh6fBh3bAAAABh5pAAAGAADKBh8VAAE6AADmBiBfBiAbAAAAAABUBiFhBiEVAAE6AADuAABABjEhBirTBiUBBiLRAABkBiPfBiOpAAA2AAAUBiRVAAE6BiTjAACMAABmBicHBiXdAACuBiZXAAAaBibpAACIAAAUBimfBifRAABABildBiiVAAE6BikbAAAAAAAQAAEWBiqdBiplAAFwAAGQAABqBivHBiudAACuAAB4Bi7RBiyBAABkBi2fBi1VAAE6AADuBi6dBi5bAAAAAAAQAABqBjDfBjABBi_bAAAAAAAQBjCbAAAAAAAQAACEAABIBknHBj4BBjJRAABkBjXfBjMnAABgBjWhBjRTBjQpAACIAAAUBjTrAADWBjVdAACuAAB4AABIBjrhBjgTBjbXAAAaBjdnAAA-BjfpAACIAAAUBjqnBjpVBjkXAAAaBjmdAAB0BjorAAEYAADaAADuAACEBj3TBj2nBj1VBjwXAAAaBjydAAB0Bj0rAAEYAADaAADmAABIAABABkUnBkHRBj8fAABOBkGhBj_TAAA-BkBXAAAaBkDdAAB0BkFrAAEYAAFcAAFaBkTTBkKhAAA-BkSfBkNXAAAaBkPdAAB0BkRrAAEYAAD4AAFaAAEIBkmfBkfRBkehBkZTAABABkbXAAAaBkddAACuAAB4AABIBklhBkkTBkjdAACuAAIIAAEIAABIAAFoBlnfBk0RBkxhBksTAABABkupAACkBkwnAABOAAAUBkzpAACkAADKBlIBBlFhBk8TBk5pAACIBk7nAAA-AAAUBlEdBlDVBlApAACYBlCnAABgAAAUAADuAAGOBlHnAABgAABIBlmTBlThBlSdBlRVBlOpAACIBlQnAAA-AAAUAACWAAEWBllnBlkVBljXBlidBlhpBlgbBlfjBlelBldrAADcAADUAAHYAAA8AAD8AADKAAEWAACaAACWAABIAAEIBmXBBmChBlvTBlspAACIBlunAAA-AAAUBlxRAABkBmBXBmApBl_VBl-bBl9dBl8jBl7lBl6rAADcAAHGAAHEAABaAAGOAABUAADuAADwAAGMBmERAABkBmWTBmVXBmUpBmTbBmSVBmRdBmQjBmPlBmOrAADcAADUAAHYAAA8AAHWAADmAADkAADKAAHUAABABmxhBmcTBmbpAACIAAF2BmwRBmvdBmuXBmtnBmsVBmrpBmqbBmpjBmolBmnrAADcAADWAAGQAACmAABUAAF2AADuAAFoAAGMAAGOAAEIAAFaBr6FBpxBBoWHBnVRBnCfBm5pAAAyBnBhBm8TAABABm-dAAByBnAnAABOAAAUAADKBnEdAAByBnOhBnLTBnIpAAAyBnKnAAA-AAAUBnNVAACWAADuBnUnBnRVAACWBnTpAAAyAADKAABIBnxfBnuhBnhTBnapAAA2BncdAAGWBnebAAA0BngnAAA-AAAQBnndBnkpAABoBnmVAADSAADuBntnBnsVBnrbAABKAABUAADuAAB4BnwpAAF2AADKBoJhBn-TBn1pAACIBn9VBn4XAAAwBn6dAADSBn8nAAA-AAAUAAFCBoIVBoBXAAAwBoDdAADSBoHnBoGlAACCAAGsAAB4AADuBoVTBoUVBoNXAAAwBoTnBoQdAADSBoSlAACCAAGsAABIAADmAABABpOhBorTBogRBobfAABABodpAAAyBofnAAA-AAAUBomfBojpAAA2BolnAAA-AAAUBoonAAA-BoqpAACIAAAUBovRBoubAABYAABUBo7fBo0nBozbAABKAABUBo6dBo5bBo4pAAF2AAAUAAAQAAB0BpNnBpMXBpLVBpKjBpJbBpIdBpHlBpGpBpFrAADcAAHQAADwAAHOAAGUAABUAABaAADuAAGSAACEBpWRBpVnBpSfAABOBpUjAAG-AAA8AABIBpcfBpbnBpajAACmAAA8AABIBpwTBpvnBpuXBptVBpsjBprbBpqdBpplBpopBpnrAADcAAEeAADKAAEcAAIMAADkAAA8AADmAAIKAABIAABABrNfBqQRBp9HBp2pAACkBp8hBp5TAABABp7nAABOAAAUAADKBqNhBqATAABABqCnAABOBqMdBqLXBqGlAAD2BqKVBqJpAACkAAAUAADuAAGSAAB0BqPnAABOAABIBqsHBqfhBqeTBqXdBqWVAADSAABsBqZnAAA-BqdbBqcpAACIAAAUAAAQAADCBqrTBqqnBqpVBqkXAAAwBqmdAADSBqolAACCAAE-AABsAABIAADCBq4hBq3TBqwnAAA-Bq2bBq1dBq0pAACIAAAUAAB0AAAQAADCBrMTBrLnBrKjBrJlBrIVBrHXBrGbBrFdBrEpBrDrAADcAAEeAADKAAEWAAEgAACaAABsAAEcAAA8AABIAADCBr5hBrWTBrTHBrSpAACIAAFEBrVnAAA-AABgBrkHBrjRBriVBrbdAADSBrhnBreXAAAwBrglAACCAAFOAABgAADuAADCBr4RBr3nBr2jBr1XBr0bBrzdBryVBrxlBrwpBrvrAADcAADWAAFEAAGQAADuAAGUAABUAAGSAABwAABgAADCAAFMAABuBvxTBuYhBtLBBsqHBsVfBsGFBsDRAABABsFpAAF2AAASBsIRAABABsUDBsLdAAGWBsNXAACgBsTVBsQnAABgBsSpAAEkAAASAAEuAABuBslRBsaFBsZVAACWAAFQBskDBsdnAADABsjbBsipBshVAAEkAAFQAAASAAAQAABuBsppBsoVAAEkAAFQAAASBtCFBsvfBsubAAGCAACGBs3RBs0DBszbAAD8AACGBs2VAACWAAFQBtBpBs8DBs7nAAAGAABOBtAXBs_VAAEkAAFQAAAaAAASBtKDBtJdBtIpBtHVAAEkAAFQAAASAAF8AABuBt9RBtOfAABABtuDBtfFBtWHBtVpBtUVAAEkAAFQAAASBtepBtZnAAAGBtdbBtcVAAEkAAFQAAAQAAASBtnHBtmnBtlpBtkVAAEkAAFQAAASAAFoBttdBtspBtrVAAEkAAFQAAASAAF8Bt8FBt1HBt0pBtzVAAEkAAFQAAASBt7pBt6rBt5dAAEGAACuAADWAAASAABuBuXFBuWDBuFHBuEpBuDVAAEkAAFQAAASBuPfBuOdBuNbBuMpBuLVAAEkAAFQAAASAACGAAByBuVdBuUpBuTrAAEGAADWAAASAAByAABkAAFqBvEDBvDnBueFBudpAAAGAAASBuwHBunBBuifAABgBumRBulbAAHcAACGAABEBuvRBuufButVBuspAAFCAAASAAFQAAFaAAFqBu-RBu9dBu4fBu3VBu2pAAFCAAASAAFQBu8BBu7bAAHcAACGAAFaAAF8BvCfBvBBAABgAAFqAABEAABIBvwFBvbHBvQBBvLfBvKpAAF2AAASBvPRBvObAAD8AACGAABEBvafBvZbBvYpBvXVBvWRAAFCAABkAAFQAAASAACGAAFMBvpfBvonBvhBBvgjAACmAAA8BvnRBvmXBvllAAGsAAEcAAAaAABkAABIBvvRBvuBBvtbAAD8AACGAAFMAABEAABuAAAsCz0NCSvLB-sJBztZBv4TAAAsBxShBwnDBv8FAABuBwSHBwFfBwARAABEBwCBAAFMBwEbAACGAAD8BwHnAABIBwPBBwKRAABkBwMXAAAaBwOlAAEcAAGsBwRjAAA8AACmBweBBwVfAAFMBwXbAACGBwZpAAASBwbVAAFQBwdRAABkAAFCBwkfBwhRAABEBwjbAACGAAD8BwmpAAASAAF2BwpnAABIBxPFBw-HBwxRBwufAABEBwwBAAFqAABgBwzdAAF8Bw5fBw2BAAFaBw4bAACGAAHcBw7VAAFQBw9pAAASAAFCBxIBBxBRAAFqBxDfAAFaBxFVAAFQBxHpAAASAAFCBxOfBxLRAABEBxNbAACGAAHcAABgBxRpAAASAAAGBygBBxvRBxWFAAFqBxYDAABkBxqHBxhfBxcdAAByBxepAAASBxgrAADWAAEGBxjdAAByBxlbAACGBxnpAAASBxpVAAFQAAEkBxspAAASBxuVAAFQAAEkByffByADBxzFAABuBx7HBx2pAAASBx4rAADWBx6dAACuAAEGBx9pAAASBx_VAAFQAAEkByQFByJHByEdAAF8ByGpAAASByIVAAFQAAEkByLnAAFoByNpAAASByPVAAFQAAEkByaHByTpAAASByZnByWbAAAQByYVAAFQAAEkAAAGBycpAAASByeVAAFQAAEkAABABzCHByrFBykDAABuBymdAAF8ByopAAASByqVAAFQAAEkBy_fBy4RByvpAAASBy1DByyXAAAaBy0VAAFQAAEkBy3nAABOAAAGBy8DBy7VAAFQAACWBy-bAACGAAD8BzBbAACGAAGCBzYfBzJRBzGpAAASBzIVAAFQAAEkBzVFBzMDAABuBzUnBzPbAAAQBzRpAAASBzTVAAFQAAEkAADABzXVAAFQAACWBzoFBznRBzcDAABuBzmdBzlXBzgVAAEuBzknBzjpAAASAAEkAABgAACgAAGWAABABzsRBzrpAAASAAF2AABAB43DBzwFAABuB16BB0ffBz0hAAFMB0YTB0LHBz4RAADCBz6nAABgBz8jAABwBz-XAAGSB0AbAABUB0CdAAGUB0EVAADuB0GlAAGQB0IpAAFEB0KrAADWAADcB0NRAADCB0PVAADuB0XdB0SnAABgB0WXB0VlAAFOAACCAAAwAADSB0cHB0bnAABgAAA-B0epAAFEAACIB1dRB1CHB03hB0kTAADCB0mnAABIB0ojAAA8B0qlAAEcB0sVAABsB0uXAACaB0wbAAEgB0ydAAEWB00pAADKB02rAAEeAADcB05TAADCB1BnB08bAAAQB0-dAAB0B1ApAAAUAACIAAA-B1QhB1FTAADCB1HnAABIB1JVAABsB1PXB1OdB1NlAAE-AACCAADSAAAwB1STAADCB1adB1ZnB1WbAAAQB1YpAAAUAACIAAA-B1cVAABsAADSB1xHB1ihB1hnAABIAABOB1wTB1vnB1mdAAB0B1oXAAGSB1ulB1rVAADuB1tpAAAUAACkAAD2AABOAABAB15pB10hAADKB14TB13nAAAUAABOAABAAACkB3WHB2fhB2YRB2TfB2ATAABAB2CnAABIB2EXAAIKB2GVAADmB2IjAAA8B2KbAADkB2MdAAIMB2OlAAEcB2QpAADKB2SrAAEeAADcB2VnAABIB2XjAAA8AACmB2anAABIB2efB2djAAA8AAG-AABOB3DTB3ARB21fB2knAACEB2mXAAGSB2oVAADuB2qjAABaB2sbAABUB2udAAGUB2wlAAHOB2ypAADwB20rAAHQAADcB29nB24dAAB0B26bAAAQB28pAAAUAAF2B2_bAABUAABKB3CbAABUAABYB3PRB3KfB3JnB3IpAAAUAACIAAA-B3OpB3NnAAAUAAA-AAA2B3VfB3UpB3TnAAAUAAA-AAAyAABAB4YRB39fB3mhB3bTAABAB3dVAADmB3lXB3gnAABIB3kdB3jlAAGsAACCAADSAAAwB3yTB3pVAADuB3xXB3wdB3tnAAB4B3vlAAGsAACCAADSAAAwB38pB31VAAFCB37XB36dB35nAAAUAAA-AADSAAAwAACIB4BhB4ApAADKAAF2B4PTB4KdB4FnAAB4B4HVAADuB4JbAABUAABKB4OpB4NVAADuAADSAABoB4XpB4WdB4VbB4UnAAAQAAA-AAA0AAGWAAA2B4sfB4rdB4ihB4dnAABIB4hVB4gpAADKAAAyAACWB4mTB4lVAADuAACWB4qpB4pnAAAUAAA-AAAyAAByB42pB4vhAADKB41TB40dB4znAAAUAABOAAByAABAAAAyB8lFB7EHB6FfB5WBB49hAAFaB5TTB5ARAAEIB5CdAAGOB5EXAAGMB5GnAAFoB5IVAADuB5KpAAF2B5MbAABUB5OjAACmB5QlAAGQB5SrAADWAADcB5VpAAF2AACIB5shB5rRB5aTAABAB5cXAAHUB5epAADKB5gbAADkB5iVAADmB5kdAAHWB5mjAAA8B5olAAHYB5qrAADUAADcAABkB6ATB5_RB5wXAAGMB5ypAADwB50VAADuB52bAABUB54dAAGOB56jAABaB58lAAHEB5-rAAHGAADcAABkB6EpB6DnAAAUAAA-AACIB65RB6mBB6JTAAEIB6dhB6MnAABIB6OVAACWB6QXAACaB6SdAAEWB6UpAADKB6WbAAD8B6YjAAA8B6alAAHYB6crAADUAADcB6fdAAEWB6hVAACWB6lpB6knAAAUAAA-AACIB6qhB6pnAABIAABgB60TB6tdAAGOB6vVAADuB6zpB6ynAAAUAABgAACYB64pB63nAAAUAAA-AACIB69hB68pAADKAACkB7DTB7CpB7BnAAAUAABOAACkAABAB70BB7ZnB7IfAAFoB7QRB7LhAABIB7NTAAEIB7PdAAIIAACuB7ShAABIB7YTB7XXB7WdAAB4AACuAAAaAABAB7nRB7cTAAEIB7mhB7ffAAFaB7lXB7kdB7jrAAD4AAEYAAB0AAAaAAA-B7zfB7qhAAFaB7yTB7xXB7wdB7vrAAFcAAEYAAB0AAAaAAA-AABOB8kRB8XfB8EhB75TAABAB77nAABIB79VAADmB8DXB8CdB8BrAADaAAEYAAB0AAAaB8QTB8HnAACEB8JVAADuB8PXB8OdB8NrAADaAAEYAAB0AAAaB8WXB8VnB8UpAAAUAACIAAA-AAAaB8jnB8ahAABIB8gTB8frB8edAAB4AACuAADWB8ipAAAUAACIAABgAABkB9lnB8ohAABIB9CTB8_HB80RB8tfAACEB8xBB8wbAAAQAAAAB8zbAAAQAAAAB8-BB87fB84dAABqB86bAAAQAAAAB89VAADuAAE6AABkB9BdAAB4AACuB9aBB9THB9KfB9HdAABqB9JlAAGQAAFwB9SRB9NdAAEWB9RVB9QbAAAQAAAAAAE6AABAB9ZdB9YXB9XpAAAUAACIAAAaAACuB9kRB9hfB9gVB9fjAABmAACMAAE6B9jpAAAUAAA2AABkB-VHB-IBB99RB9yTB9vfB9shAABAB9uVAADuAAE6B9xbAABUAAAAB98hB93fB92VAADmAAE6B97bB96pAADKAAAGAAAAAAA-B-HfB-CTB-BbAABUAAAAB-GhB-FpAADKAAAGAAA-AABOB-URB-TfB-OTB-NVAADuAAE6B-ShB-RVAADmAAE6AAA-AABgAABkB-hBB-gVB-fdB-aTAADuB-ehB-dpAADKAAAGAAA-AAB0AAE6B-rRB-qfB-pVB-mTAADuB-ohAADmAAA-AAE6AABgAABkCE-ZCBdFB-wDAABuB_-BB-zRAAFqB_pfB_OHB-3dAAF8B_LhB_KTB-7pAAASB-9bAAA0B-_VAACeB_BXAACgB_DnAAA-B_FjAACmB_HlAAGQB_JrAADWAADcAADyB_NpAAASAAF-B_QnAAFoB_ohB_fTB_UpAAASB_WbAAA0B_YVAACeB_eXB_ddB_clAAFsAAD0AAB0AAAIB_ndB_iVAAFQB_mXB_llAAFsAAFiAACAAAB0AAE8B_1hB_wTB_tpAAASB_vVAAFQAAFCB_yVAAFQB_0pAAASAAFCB_9XB_8dB_5VAAEuB_7pAAASAAFCAADoAADgCAUHCABdAAF8CARhCAQTCAFpAAASCAHnAAA-CAJVAAFQCAPfCAMRAABACAObAACGAAHcAABgAADyCATpAAASAAF-CA-hCAjTCAYnAAA-CAifCAbRAABACAhdCAeVAAFQCAgbAACGAAHcAAB0AABgCA9RCAwfCAnpAAASCAvXCAudCArVAAEuCAtlAAD2AAFiAADyAACACA8nCAzpAAASCA7dCA2VAAFQCA6XCA5jAAEwAAFkAACAAAC6AABgAABWCBcfCBNRCBCpAAASCBKXCBJdCBGVAAEuCBIlAAD2AADeAAF-CBMnAABOAAE8CBbTCBanCBRpAAASCBTVAAFQCBZXCBYdCBXjAAEwAAFyAAEWAACaAAE8AABWAADOCELHCCiDCCFBCB4fCBjRAABkCBlpAAASCBndAACuCB3hCB2TCBrbAACGCBtXAAAaCBvrAADWCBxVAAFQCBzjAABwCB1lAAGQAADcAADyAAF-CB6RAABkCB8XAAAaCCEhCCDTCCApAAASCCCVAAFQAAFCAACAAADgCCHXAAAaCCThCCSTCCLpAAASCCRfCCORAABACCQbAACGAAD8AAF2AACACCbfCCWpAAASCCaTCCZVAAFQAAF6AACACChRCCgTCCfpAAASAAF2AACAAADgCDcfCC_RCCmpAAASCCyhCCpTAABACCxdCCsBAAByCCwXCCvnAABOAAAGAACAAADyCC-dCC5XCC2BAAByCC4nAABOAAAGCC7BAAByCC9VAAFQAAF6AAF-CDPhCDGTCDDpAAASCDFnAAA-AAAGCDIbAACGCDOBCDNdCDMnAABqAAC8AADyAAD8CDRpAAASCDXBCDWdCDVnAABqAAAGAAF-CDbTCDabAACGAAD8AAEECD6hCDrTCDgpAAASCDqBCDnRCDkdAAByCDmnAAA-AAAGCDpnAAA-AAAGAAF2CD1RCDwBCDvdAAByAADyCD0nCDzpAAASAAF2AABgCD3VAAFQCD5pAAASAAFCCEERCEBBCD-dAAByCEApAAASAAF-CEDpAAASAAF2CEKTCEHpAAASCEJVAAFQAAFCAABACEvhCEsTCEPpAAASCEjBCEgDCETRAABkCEdfCEWbAACGCEcdCEZVAAFQCEbrAAEGAAB6AABoCEfVAAFQAAFCCEinAAA-AAAGCErfCEmRAABACEqdCEpVAAFQAACWAABoAAF2CEuVAAFQAAE2CEzfCEypAAASAAHKCE9BCE4RCE3pAAASAAHKCE8TCE7pAAASAAHKAABAAADOCN-HCKjBCH0fCF7FCFEnAAFoCFsTCFbhCFIRAABACFKDAABuCFMdAAGWCFOVAACeCFQXAACgCFSbAAGCCFUpAAF2CFWjAACmCFYlAAGQCFarAADWAADcCFdpAAF2CFlXCFgRAACaCFijAAAOCFklAAGQAADeCFrVCFoRAACWCFqlAACCAADeAAF6CF6hCFzRCFwVAACWCFyXAACaAACACF1pAAF2CF3jAACmCF5rAADWAAGKAAA-CGtDCGiTCGThCGARAABACGCnAABgCGEjAABwCGGdAAGWCGIVAAGYCGKXAACgCGMbAAGaCGOlAAGQCGQpAAFECGSrAADWAADcCGVnAABgCGdRCGYXAACaCGaVAABsCGcpAAFEAAF6CGfjAABwCGhrAADWAADiCGknAABgCGshCGpRCGoXAACaAACACGrrAADWAAGKAAA-CHjTCG8hCGxRAABACGzdAAGWCG1XAACgCG7VCG6bCG5jAABSAAFmAAAAAABeCHMnCG_dAABqCHFXCHCRAACaCHEbAAAQAAAACHLVCHKjCHJlAAGQAADeAAFmAABeCHUXCHPRAACaCHTbCHSlAAGQAADeAAAACHiVCHddCHYRAAEWCHcbCHblAAGQAADeAAAACHhjCHglAAGQAADeAAFmAAE6CHvhCHudCHnnAABqCHpRAAEWCHtbCHspAAC6AAAGAAAAAADyCHzdCHynAABqAAA-AADyCJsRCIdFCIaTCILhCH6DAABuCH8dAAEWCH-VAACWCIAXAACaCICbAAD8CIEpAAEECIGjAAEKCIIlAAEQCIKrAAEUAADcCINDAABuCIPdAAEWCIRVAACWCITXAACaCIZpCIWbAAD8CIYnAAAUAAEoAAF6CIcdAAEWAADyCJHDCJATCIzhCIinAADACIkjAAEsCImVAABsCIoXAACaCIqdAAEWCIsbAAEgCIulAAEQCIwpAAEqCIyrAAEUAADcCI1XAACaCI3VAABsCI5bAAEgCI7dAAEWCI_pCI-nAAAUAAEoAAF6CJEhCJDXAACaAACACJGXAACaAACACJlTCJYhCJXbCJWVCJNlAAEQCJPnAAAQCJRdAAEWCJTXAACaCJVjAABSAAFmAAE6AAAACJaXAACaCJkVCJddAAEWCJjjCJibCJhlAAEiAADeAAAAAAFmAAE6CJphCJoXAACaAACACJrdAAEWAADyCKKTCJ3hCJ2pCJzFCJynAAAUAABOCJ1nAAAUAABOAACkCKJXCJ-FCJ9pCJ8nAAAUAABOAACkCKEDCKDnCKCpAAAUAACkAABOCKInCKHpAAAUAACkAABOAADgCKihCKhrCKQFCKPpAAB6AACkCKYDCKXlCKWnCKVpAAAUAACkAABOAADqCKgnCKfVCKeXCKdbAAAQAAAAAACAAAE6AABOAADYAABACLbFCKmDAABuCLUfCLDTCKshCKrRAABAAABkCK0XCKzRCKwVAAAwCKyrAADaAADiAABkCK-pCK9RCK4VAAFCCK6nAAAUCK8rAAB6AADiAABkCLCVCLBlAACCAADeAAF6CLNhCLMXCLLRCLIVAAAwCLKrAADaAAGKAABkAACACLTXCLSdCLRpAABoAACIAADyAACACLaRCLZpCLYrAAB6AAFWAACYAABkCNPRCMSTCL9DCLqhCLhfAABACLpjCLmnCLlpAAAUAAF2CLobAABSAABKAACmCL2jCLznCLuXAAEaCLwpAAAUCLylAAEmAADeCL1lAAEmAADeCL8fCL7XCL6lAAGsAADeAAF4AACmCMNfCMAhAABACMMVCMDpAAFCCMLnCMIXCMHbAAAQAAAACMKjAABmAAF4AAAGAAE6CMRnCMQpAAAUAACYAABgCNChCMvDCMuXCMlnCMYjAAEaCMkfCMhVCMcpAAAKCMebAAAICMgdAAB0AADyCMjdAAB0AADyAACmCMrfCMojAAEaCMqrAADaAAGKCMtjAAEaAACmAACACM9fCM8VCM7XCM2nCM1bAAAQAAAACM6bCM5pAAFCAAAGAAAAAACAAAE6CNBnCNApAAAUAACYAABgCNKfCNJXCNIpCNHnAAAUAAA-AACIAACACNOpCNNnAAAUAAA-AAA2CNvfCNuDCNfTCNebCNVnAAAQCNZhCNYjAABSAAG-CNdjCNclAAEmAADeAAG-AABYCNphCNobCNjnAAAQCNnjCNmXAAEaAACAAAG-AABYCNtpCNsnAAAUAAA-AAAyAABkCN9DCN2TCN1pCN0nAAAUAABOAAAyCN8hCN7pCN6nAAAUAABOAAAyAABAAABkCPKFCOBDAABuCOzBCOyTCOphCOUfCOHRAABACOJnAAFoCOLVAACeCOTXCOSdCOPbAAGCCORlAAGAAAD0AAB0AAAaCOiRCOhdCOYnAAIICOaVAACWCOgXCOdbAAD8COflAAGAAAD0AAAaAACuCOoXCOnnCOmpAAAUAACkAABOAAAaCOxnCOsfAAFoCOwRCOvdAAIIAACuAADQAAE8AAC2CPJRCO-fCO9TCO4hAABACO8XCO7rAADaAADiAAAaAAC2CPITCPHhCPGnCPFrCPEpAAAUAACYAADWAABgAADOAAC2AABkCRwTCRDDCQOBCPzhCPcRCPRfAABACPTVAABsCPVbAAEgCPbdCPaXCPZlAAGAAACCAAAwAACUCPofCPfVAAGYCPhbAAGaCPndCPmXCPllAAGAAACCAAAwAACUCPypCPrVAAEkCPxXCPwdCPvnAAAUAABOAADSAAAwAACkCP3fCP2pAAFEAAHKCQFRCQEpCP7bAAEgCP9VAABsCQDXCQCdCQBnAAAUAAFAAACUAAAwAAHKCQNpCQMXCQLdCQKnAAAUAABOAADoAADgAACkCQqRCQfhCQSfAABACQepCQVnAAAUCQXVAAEkCQddCQclCQbXAAGAAAAwAACCAABqAAF2CQpfCQopCQjVAAFCCQnXCQmlAAGsAACCAAAwAAHKAADOCQ6fCQ1hCQ0dCQzVCQybCQxpAAEkAAAyAABYAACWAAByCQ5pCQ4nAAAUAAFKAAAyCRChCRBdCRApCQ_VAAEkAACWAAAyAAByAADOCRdhCRcdCRbXCRSRCRJfAABACRPBCRObCRNrAAEGAAEYAAAACRRrAAEGAADWCRaBCRXnCRWrAAEGAAEYCRZrAAEGAAEYAABkAAAaAACuCRjRCRinCRhpAAAUAAHKAAE8CRvfCRuBCRtnCRsXCRrdCRqpAAAUAAHKAACuAAAaAAE8AABkAADQCSYhCSXDCSKBCR7fCR6bCR5VCR4pAAFEAAE0AAE2AAEyCR_RCR-bAAEgAAEyCSJpCSIVCSHrCSGbCSFnAAAQAABOAAEyAADYAAE2AACkCSWRCSRfCSQVCSPpAAFCAAE0AAE2CSVpCSUnAAAUAAE4AAE0AABWAAC2CSkBCSjDCSipCSdfAAFECShRCSgbAAEgAAEyAABAAACIAAC2CSuRCStfCSspCSrDCSqVAAFCAAE2AAC2AACIAADOAABWCk9JCd2ZCXZFCUaDCTLHCS2TAACQCS4dAACuCS8hCS7nAAFgAAB2CTERCS_BAABkCTBVAAE6CTDrAAEYAAEGCTGVAAE6CTKfCTJrAAEYAAEGAABACTjBCTORAABkCTafCTRhAAFaCTTTAACQCTVnAABgCTXpAACYCTZrAAFWAAB8CTcTAACQCTihCTfnAAFgCThrAAFeAAB8AABACTlTAACQCT1hCTonAAFgCT0fCTtRCTsrAADYAAB8CTzdCTwVAAE6CTyrAAFeAAB8AAB2AACiCULfCT8RCT5nAABOCT7rAADYAAB8CUKnCT_bAAAACUBVAAE6CUJlCUIdCUHXCUGjAAFmAABSAACaAAEWAAEQAACcCUZRCUYdCUXXCUWnCURVAABeCUTbAAAACUVjAAFmAABSAACiAACgAAGWAABACXYHCWDBCVGRCUpfCUgTAAEICUidAAByCUkhAAFaCUmpAAAyCUoVAACWAAEkCUrTAAEICUtdAAByCU_hCUwVAACWCUybAABYCU0pAAAyCU2XAACaCU-nCU5jAAA8CU7lAAHYCU9rAADUAADcAAB2CVBVAACWCVDbAABYCVFpAAAyAAEkCVsTCVRhCVKfAAFaCVMdAACyCVOpAACICVQVAADuAAFCCVTdAACyCVlfCVWXAAGMCVYpAACKCVknCVbbAABKCVdVAADuCVfjAACmCVhlAAGQCVjrAADWAADcAAB2CVnVAADuCVpXAAGMCVrpAACKAAFCCV4fCVvhAAFaCV1dCVypAABoCV0VAADSAAEkCV3rAADWAAEGCWChCV_VCV8XAAAwCV-lAACCAAGsCWBpAADKAAFCAABACWjTCWGdAACyCWiRCWTfCWKhAABACWMpAACKCWOXAAGMCWQrAADYCWSnAABOAAB2CWZhCWWpAACICWYnAAA-AABgCWhnCWcVAADuCWeXAAGMCWgpAACKAAHIAABgAAHwCW7hCW4fCWtRCWodAAHWCWqrAADUCWsnAABOAAB2CW3dCWwVAADSCWypAABoCW0bAACUCW2lAAHYAAHoAAHwCW6rAADUAAG8CXNRCXGfCXDdCXAVAADSCXCpAABoAAEkCXFrAADYAAEGCXMdCXJVAADSCXLpAABoAAEkAAH2CXXfCXWdCXRVAADSCXVlCXUpAABoAAEkAAHoAAHwAABAAABcCaxDCZQHCX7BCXeRAABkCXkfCXhnAABgCXjrAADWAAB8CX0TCXthCXopAACICXqnAAA-CXsdAACuAAB2CXvVAADuCXxXAAAaCXzrAAEYAADaCX6hCX3XAAAaCX5rAAEYAADaAABACYZTCYGhCX_pAACICYFfCYCRAABACYEbAABUAAD8AAF2CYSfCYPRCYKpAACKCYMrAADYCYOnAABOAAB8CYRVAADuAACWCYUVAADuCYYRCYXpAACKAAF2AACWCY3hCYofCYhRCYenAABOCYgrAADYAAB8CYlnCYkbAAGmAAD8CYndAACuAAB2CY0nCYrXAAAaCYxRCYudAAB0CYwjAAA8AACmCYzjAAA8AACmCY2pAADKAAF2CZDfCY-RCY7rAADYCY9dAACuAAEGCZAdAACuCZCrAAEYAAEGCZPRCZObCZNVCZIXAAACCZKdAACuCZMrAAEYAAEGAACeAAGCAABACZuBCZbpCZUfAACYCZWTAACKCZYhAADKCZaRAABkAABACZtnCZeRAABkCZgfAABgCZsVCZjTAADuCZrhCZoXCZndAAHqAABoCZqjAAA8AAAOAABAAAFCAAB-CaYfCZ1RCZypAACkCZ0nAABOAAB-CZ5TCZ4VAADuAACWCaFhCaEVCaDdCaAnCZ_XAAHqAACaCaCpAADKAAB-AAEWAACWCaXVCaWdCaVnCaUXCaTbCaSpCaRjCaQlCaPrAADcAAEUAAEQAAEKAAEEAAD8AACaAACcAAEWAACWCawpCabTAACKCadhAADKCavRCaunCatXCasbCarVCaqdCapjCaolCanrAADcAADWAAGQAACmAAGWAACeAAGCAACgAACiAABAAAF2CdJnCbyRCa1fAABOCbRBCbQHCbBhCa6TAAA-Ca8dAAByCa-XAACaCbAjAAA8AAH8CbDdAAByCbJTCbGVAADuCbIXAACaAAGcCbLXAACaCbPVCbOlAAEiAAGAAAGcAABcCbVhCbUpAADKAAF2CbfTCbeHCbZVAADuCbdlCbcpAACKAAF2AAFGAABcCbxHCbwVCbvjCbudCbtXCbsbCbrlCbqpCbprAADcAAG8AAF2AAFGAAGCAAH0AAH2AACmAACeAABcCckBCcjHCcIhCb3TAAA-Cb9fCb6dAABqCb8bAAGmAAIACb_jAAA8CcHVCcGXCcDbAAGmCcFdAAHqAAIAAAH8AABmCcafCcPTCcMVAADuCcOlAAGQAAGeCcRdAABqCcTlAAGQCcZVCcYjCcXrAADWAAEGAAH-AAGeCciTCcdVAADuCchXCcgpAACKAAFCAAGcAABAAABcCcwhCcvVCcoTAAA-CcuHCctXCcsbAAGmAAD8AAC-AABcAACWCc0TCczVAADuAACWCdIfCdHHCdGVCdFjCdEdCdDXCdCbCdBlCdApCc_rAADcAAIEAAEEAAICAAD8AAC-AAHwAAEKAACWAABcAABACd1HCdeBCdTRCdQfCdPdAAByAAB2CdSdAAByAAB2CddpCdWTAACKCdafCdZdAAC6AAB2CdchAADKAABAAAAGCd0fCdjRCdipAACkAAAGCdzbCdmTAABUCdyhCdxVCdwdCdrjAAA8CdvXCdupAADKAAAGAAC-AAB2AACWAADAAAC8AABgAABcCgMFCetHCekhCePfCd8BAAFaCeCRCd_TAABACeBXAAHUAAAuCeOXCeNdCeGTAAGMCeKnCeJDAAB0AABkCeMrAADUAAAkAAAiAAAuCehRCeWBCeTTAAEICeVXAACaAAAuCeeDCeZnAAFgCeddCecrAADUAAAkAAAiCegrAADUAAAkCejrAADUAAAkCeoTCendAAGOAAAiCesdCerpAABoAACIAAAiCfdBCfcDCfFnCeyhAAFgCe8TCe1fAABgCe3RAAEICe7XCe6dAAGwAAAiAAAuCe-fAABgCfERCfBbAAC8CfDpAAAGAACIAABACfRRCfITAAEICfQhCfLfAAFaCfPrCfOXAAD4AAAuAAAkAAA-CfbfCfUhAAFaCfaTCfZrCfYXAAFcAAAuAAAkAAA-AABOAABcCgLDCgKRCf7fCfqhCfjTAABACflnAAFgCfpXCforAADaAAAkAAAuCf0TCfzXCfwnCfvdAAGwAAAiCfyrAADaAAAkAAAuCf6XCf5nCf4pAAAGAACIAAA-AAAuCgJnCf-hAAFgCgCTCgBdAAGwAAAiCgIdCgHXCgGpAAAGAACIAAAuAAAiAACiAAFYAABcCj0DCiVHCg0BCglfCgSnAABgCggTCgZRCgWhAABACgYXAACaAAAuCgfdCgchAAGWCgerAADWAAAkAAAiCgkhCgjrAADWAAAkAAA-CgpRCgoXAACaAAAuCgznCgyXCgxpCguhAADKCgwdAAB0AAAiAACkAAAuAABOCh0RChVfChGhCg5TAABAChFXChCnCg9VAADmCg_bAADkChBdAAB0AAAiChErAADaAAAkAAAuChOTChNXChKVAADuChMrAADaAAAkAAAuChUXChTnChSdAAB0AAAiAAA-AAAuChdhChanChZpAADKAAF2ChcjAAA8AACmChpTChmnChlXChiVAADuChkdAAB0AAAiAAAuChobAABUAABKChzpChynChxbChwXChvVAAAIAACeAAAuAAA0AAA-AAA2CiKfCiJbCiCnCh5hAAGmCh7TAABUCiBpCiAXCh_VAAAIAACWAAAuAAAyCiETAABUCiIhCiHpAADKAAAyAAA-AABYCiUpCiTnCiSbCiPhAADKCiRTAABUAABAAABYAABOAAAyCi7BCi6dCi5XCisnCidhCicbAAGmAAAmCiffAABgCijRCiibAAHcAAAmCirTCimVAADuCiqpCipbAABUAAAmAACkAABACi4rCizTCiwhAAEGCiybAABUAAAmCi3hCi2pAADKAAB-AAA-AAAkAAAuAAAiCjzRCjYfCjFhCjAVAADmCjEXCjDbAADkAAAmAAAuCjPTCjIVAADuCjOXCjNdCjMrAADaAAAkAAAiAAAuCjXdCjWXCjVpCjUrAADaAAAkAACIAAAuAAAiCjydCjdhCjcpAADKAAF2CjhTCjgbAABUAAAmCjxpCjwbCjvXCjurCjtnCjsVCjrjCjqlAADcAAGQAACmAACeAAA-AAAkAAAuAAAmAAA2AAAiAAFYCk8HCkZBCkYXCj5RAACaCkLfCkKdCkDhCj-TAACgCkAnAABqCkCpAAC6AAAGCkHTCkGVAADuAAE6CkJnAABqAAA-AAAiCkXnCkShCkRVCkQbAAGmAAAAAAE6CkWTCkVVAADuAAE6AABAAABOAAAuCk7RCkkfCkjVCkehAADmCkgTAADuCkijAABmAACMAAE6Ck6pCknhAADKCkrTCkqbAABUAAAACk5bCk4XCk3rCk2dCk1VCk0jCkzlAADcAAFGAACMAACeAAAiAAAkAAAuAAAAAACYAABkAABcCvxZCp6DCltHClCdAACuClsnClFXAAAaClJhClITAAA-AACAClXfClMBAABgClWTClRFClQpAAAGAAF-ClTRAABOClVrAAEYAADiAACAClrRClgFClbBAABkClfTClepAAAGAAF-AACAClqTCljBAABkClppClojClnrAAEYAADiAACmAAF2AACAAADgAAB2CnrFCmsBClxRAABkCmJfCl0nAABgCmIhCl_TCl4pAAA2Cl6bAAAACl-dCl9rAAEGAAB8AAB2CmHdCmCVAAE6CmEpAACYCmGrAAFWAAB8AAB2AABICmfhCmSTCmNnAAA-CmPVAAE6CmRjAACMAABmCmenCmVVAAE6CmdXCmYbAAAACmcdCmbjAAFmAABmAADyAACAAACECmrTCmqXCmpdCmkVAABeCmonCmnjAAFmAABmAABIAADoAADgAABACnWfCm9RCmwnAABOCm8hCmzTAABACm7dCm2VAAE6Cm6XCm5lAAD2AAFiAACAAAB2AABICnVTCnKhCnJdCnIXCnDVAABeCnFjAACMCnHlAAFwAAEiAACaAAEWCnUnCnNVAAE6CnTXCnSdCnRjAAFmAAFyAAEWAACaAABIAABWCnqhCnbTCnanAAA-AACiCnpRCnonCnfVAAE6CnhbAAAACnndCnmXCnljAAFmAAFkAACAAADyAACiAABWAADOCpDhCoCTCnzBCnwnAAA-CnypAACIAAB-Cn_fCn2RAABACn-dCn9VCn6pAACICn8nAAA-AAB-AACWAAEWCoBnAAA-AACiCoYfCoNRCoGnAABOCoMdCoLVCoKpAACkAAB-AAE2AAB2CoXBCoQnAABgCoWdCoVVCoUpAACYAAB-AAE2AAB2AABWCouBCobRAABkCotVCosnCorXCoqdCoppCoobConjComlColrAADcAADsAADqAAHAAAGiAAHCAADyAACAAACEAAE2CpCRCpBnCpAVCo_dCo-XCo9pCo8bCo7jCo6lCo5rAADcAADWAAGQAACmAAGiAAF2AACAAADyAAE2AACiAABWCphfCpIRCpHnAABOAABICpMBCpLnAABgAABICpgTCpfnCpeVCpddCpcXCpbpCpabCpZjCpYlCpXrAADcAADiAADeAAFSAAD8AAHKAACaAAEWAACWAABIAABWCp5BCpkRAABkCp4TCp3XCp2pCp1nCp0VCpzbCpydCpxjCpwlCpvrAADcAADiAADeAAFSAADoAAHkAAHMAABIAAHKAADgAABAAADOCtghCrjTCrEFCqpBCqKRCqBfAABACqJHCqEdAAByCqGpAAAyCqInAAA-AAB2AABcCqYfCqXHCqOdAAGWCqQpAAA2CqSbAAA0CqUXAACgCqWnAAA-AAB2AABcCqoHCqfdCqcVAADSCqepAABoAAFCCqlVCqiXAAAwCqknAAA-AAB2CqnpAACIAAFCAABcCrDHCq8dCqzfCquRAABACqwVAADSCqylAAFwAAHoCq1VAADSCq3pAABoCq7RCq6lAAFwAAFGAAFCCrCRCq_fAABACrBnAAA-AABgAAHwAABcCrGnAAA-CriHCrVBCrUdCrLRAAByCrNfAAGWCrPlAAFwCrTVCrSpAACIAAAGAAGeAAB2CrhfCrYRAABACrgbCrfdCreVCrdpAACIAAAGAACWAAB2AAC8AABgAABcCsTFCsSHCr9BCrqRCrpdAAByAADyCr0fCrzdCrupAABoCrwVAADSCrylAAGQAAFiAADyCr8dCr3VAADSCr7XCr6pAABoAAFCAACAAADyCsRRCsIfCsHdCsCVAADSCsGXCsFlAAD2AAFiAACAAADyCsQdCsLVAADSCsPXCsOjAAAOAAGgAACAAADyAADCAABcCtfHCs8RCslfCskdCsZBAAByCsjVCsiXCsdlAAD2CsfnAABOCshpAACkAAAGAACAAAGyAADyCspBCsodAAByAADyCs7nCs6VCs5XCs4bCs3jCs2dCs1lCs0pCszrAADcAAG8AAF2AAFGAADyAACmAAG4AACAAAGyAABgCteBCtLfCtKdCtJVCtCnAABqCtIXCtHbCtGpAAC6AAAGAAC8AACAAAGyAADyCtdXCtcnCtbVCtabCtZjCtYdCtXlCtWpCtVrAADcAADsAAG6AADqAADyAAG2AAG4AAGyAACEAACAAADCAABcCvwHCunFCuMBCtzRCtmdAAByCtqfCtppAAAyAAF-CtsXAACaCtyTCtxnCtwpAAAyAAF-AABIAACACuBfCt8dCt3pAABoCt5VAADSCt7nAABqAABICuAnCt_lAAGQAADeAABICuLTCuKXCuJdCuGVAAAwCuIpAABoAAFCAADoAADgAABACumfCubRCuYdCuRVAADSCuVXCuUrAADYAADiCuXpAABoAAF6CuanAABOAABICulTCukdCufVAADSCujXCuijAAAOAAHsAAC-AAHwAADCAAFMCvVBCu6RCurdAAByCu5nCuuXAACaCu4TCu3jCuyfAABOCu2VCu1lAAEiAADeAAGcAAF4AACAAABICvAfCu_nCu-lAAGQAADeAABICvUTCvTXCvSnCvRVCvQdCvPjCvObCvNlCvMpCvLrAADcAADiAAGoAADeAAHyAAHuAADoAAGuAABIAADgAABACvvfCvaRCvZnAABOAABICvuTCvtnCvsVCvrXCvqdCvpjCvobCvnlCvmpCvlrAADcAADiAAGoAADeAAD8AAHuAAHwAAC-AACWAABIAADCAAFMAABcCzzTCyKhCxRHCwWBCv_fCv8FCv5RAABACv7dAAGWAAAiCv-dAAGWAAAiCwLRCwEFCwDXAACaAAAuCwIDCwHXAACaAAAuCwKXAACaAAAuCwVXCwUdCwRFCwQpAABoAACkCwTrAAEGAAAkAAAiAAAuCweFCwdXCwcdCwbrAAEGAAAkAAAiAAAuCxEDCwtRCwifAABACwsXCwnnCwmdAAB0AAAiCwrdCwqrAAEGAAAkAAAiAAAuCw7fCw6bCw1nCw0VCwzXAAAIAAAuAACWCw5dCw4rAAEGAAAkAAAiAABYCxDpCxCnCxBXCxAVAAAKAACWAAAuAABOAAAyCxQRCxHfAABACxPXCxOrCxNbCxMlAAGAAAFGAAAAAAAkAAAuAABkCyJDCx4FCxrBCxeRCxXfAABACxZnAADACxddCxcrAAEGAAAkAAAiCxmfCxhnAABgCxldCxkrAAEGAAAkAAAiCxqrCxpdAAEGAAAiAAAkCx3RCxufAABACx2nCx1XCx0dCxzrAAEGAAAkAAAiAAAuAACiAAFYCyARCx7fAABACx_dCx-rAAEGAAAkAAAiCyIBCyHdCyGXCyFrAAEGAAAkAAAuAAAiAAFYAABcCzADCy_nCySHCyRXCyQdAAB0AAAiAAAuCyqFCyhBCyWfAABgCygRCyZbAAC8CyfXCyedCydjAAIGAAGqAAAiAAAuAABECypRCyoXCynfCymrAADaAAAkAADOAAAuAAFYCy6RCy5XCyyfCyxdCywrAADaAAAkAAAiCy4BCy3dCy2bAAHcAAAmAAAiAADOAAAuCy-fCy9BAABgAAFYAABEAABICzyHCzdFCzSBCzNfCzMdCzLXCzIRAACaCzKrAADWAAAkAAAuAAAiCzRRCzQXAACaAAAuAABECzcfCzbXCzadCzZrCzYRAADaAABkAAAkAAAiAAAuAAFMCzpBCzoXCzhRAACaCznfCzmdCzlrAADWAAAkAAAiAABEAAAuCzxfCzwRCzvXCzulAAGsAADeAAAuAABkAAFMAABcAAAsDP2HDBbZC2SDC0XFCz6dAACuCz-JCz9bAAAAAABiC0ShC0RTC0MBC0DRAABkC0HfC0GpAAA2AAEMC0JXAAAaC0LVAAE6AAAWC0OXAAAaC0QpAACIAAEMAADyC0UXAAAaC0WVAAE6AAAWC1NBC0aRAABkC02fC0ddAACuC0frAADWC0rJC0iXAAAaC0oLC0lhAAFMC0nTAAAsAAEGC0qnAABgAAB2C01hC00TC0vXAAAaC0xnAAA-C0zpAACIAAEMAADyAADiC0-JC05XAAAaC07dAACuC09rAAEYAADaC1KhC1HTC1CXAAAaC1EdAACuC1GpAACIAAEMC1JXAAAaAACAC1MXAAAaAADgC1tfC1qRC1RXAAAaC1hJC1cLC1VhAABEC1XTAAAsC1ZdAACuC1brAADYAAEGC1enAABOC1gdAACuAAB2C1lhC1kTAABAAACAC1ndAACuC1ppAACkAADKC1sdAACuAAD-C19hC1wdAACuC18nC1zXAAAaC17RC12TAAA-C16JC15rAAEYAAGGAACAAAD6AAHSC2RJC2MTC2BdAACuC2DXAAAaC2LRC2KnC2JjC2IrAAEYAAGGAAAYAAHSAAD6C2QRC2PdAACuAAGIAABAAAFaC8eFC35BC2gRC2bfC2YdAAByC2apAAAyAAEMC2ddAAByC2fbAABYAABiC3QfC27dC2whC2lTAAGWC2nVAADSC2ppAABoC2vJC2sbAACUC2ulAAGQAAGkAADuC2ypAABoC26JC21VAADSC23jAACmC25lAAGQAAGkAADKC3JhC3ATC2_pAAA2AAEMC3IJC3HbC3ELAABGC3GnAABKAAB2AABiAADyC3NJC3MpAAF2AAEMC3PpAAF2AADKC3iJC3ZVC3UdAADSC3WXAAAwC3YlAACCAAGsC3hpC3gXC3ddAABoC3fjAAAOAABmAAAWAAFCC3yhC3tTC3qdC3nVAADSC3pjAAC0AABmC3spAACIAAEMC3xVC3wdAADSAADyAADuC34TC33XC32VAAAwAADmAADgAABAC65LC5qJC4ZdC3-TAAAsC4AVAADSC4QRC4FfC4ElAAD2AAGkC4PXC4IbAACUC4MhC4LlAAFuAAGkC4OjAAAOAABSAAAWC4UhC4TlAAFuAAGkC4YXC4XpAABoAAEkAAAWC43VC4cTAAAsC4sRC4hfC4gpAACkAAEMC4jXAAAwC4rbC4ohC4njAAGqAAAYC4qlAACCAAGAAABiC4uXAAAwC40hC4zbC4yjAAGqAAAYAABiC42lAACCAAGAC5VRC5CfC47hAABEC5BXC4-rAADYC5ATAAAsAAEGAAAWC5ETAAAsC5UXC5TbC5OhC5JjAAAOC5NlC5MnAABIAABgAAGkC5SpC5RrAAB6AAEGAAEMAABiAAAWC5pnC5YhAABIC5aTAAAsC5oXC5npC5ejAAAOC5mbC5lfC5klC5jrAAB6AAEGAAGkAABAAABSAAEMAAAWAAHgC58hC53TC50dC5vVAADSC5xjAAC0C5zlAAFwAAGkC52pAACIAAEMC57VC56dAADSAADyAADuC6aVC5_dAADSC6ZpC6MRC6DfAACkC6FXAAAwC6LTC6KjC6JrAAB6AADiAAAYAACAC6YTC6PXAAAwC6XfC6WjC6VbC6UlAACCAADeAABiAAAYAADgAADyAADKC64TC63XC6mRC6hfC6glAAGsAADeC6lpC6kjAAAOAAA8AADKC6udC6pbAACUC6tfC6sjAAAOAAA8AADkC62fC61pC60bC6zjAAAOAAA8AABiAADKAADmAAAWAADuC7bfC7WRC7TdC6-VAADSC7GhC7BTAABAC7FXC7ElAAD2AAGkAAAWC7OJC7JpAABoC7NXC7MlAAD2AAGkAAAWC7SXC7RlAAD2AADeAAAWC7VnAABOAAB2C7adC7ZVAADSAABsAAHwC8PRC7-hC7ndC7iTC7hpAABoAAFEC7kVAADSC7mpAABoAAFEC79nC7qTAAA-C72VC7tXAAAwC71JC70jC7zpC7yrAAB6AAG8AAEMAAAYAACAC78JC77pC76rAAB6AAG8AAEMAADuAABgC8OJC8FdC8CVAADSC8EpAABoAAFEC8NTC8MnC8LpC8KrAAB6AAG8AAEMAABgAAH2AAFMC8VhC8UVC8TdAADSAAHwAABsC8dJC8cTC8bVC8adAADSAAHwAABsAABAAAFMC_GBC-JdC8iRAAByC9AJC8_LC8ufC8nTAAAsC8plAAGQC8rnAABqC8tpAAC6AAAGC8wTAAAsC8-hC8zlAAFuC89VC88XC83nAABIC87bC86jAAGqAAH4AAC8AAGsAAGkAABAAABuC9whC9PTC9EfAAGWC9GlAAFwC9OVC9NjC9KnAAA-C9MpAACIAAAGAAH4AAGkC9ffC9eLC9dVC9cbC9bXC9WlAAGQC9YnAABqC9apAAC6AAAGAACAAABUAADuAABuC9vLC9uVC9tXC9sbC9rjC9qpC9plC9orAADcAADsAADqAADwAABaAABUAACAAADuAABuC92fC91LC90nAABqAAFgAABuC-ITC-HLC-GXC-FVC-EbC-DjC-CpC-BlC-ArAADcAADiAADeAADKAAA8AADkAADmAADgAABuAABAC-lJC-kLC-jnC-OhAABIC-YfC-RRAABOC-TlAAGQC-VTAAAsC-XrAADWAAEGC-aTAAAsC-iRC-dXAACaC-hVC-glAAEiAAGAAAAWAABAAAH6AABuC-rhC-qTC-pnAAA-AAH6AADyC_FnC_ETC_DpC-2fC-xRAABOC-1jC-0lAAGQAADeAAA8C_CRC_BjC_AlC-_bC-8VAAEiC--XAACaAAAWAABiAADeAAA8AADoAADKAADyAAFgDBaLDApfC_iRC_PJC_MnAABOC_OpAACkAAAGC_fhC_STAABAC_edC_dVC_cXC_XlAAD2C_ZpAACkC_bnAABOAAAGAACAAADuAADyC_hnAABOAAFgDACJDABdC_mTAAAsC_yhC_xbC_wVC_rjAAGqC_vXC_ulAAFuAAH4AAAYAACWAAD8DAAbC__VC_-XC_9jC_8pC_7lC_6rAADcAAECAAEAAAEEAAEKAAD6AACWAAD8AAD-DAUhDATTDASdDARbDAQVDAJpAACIDAPXDAMlAAFwDAOjAABSAAH4AAD6AACWAAD8AAD-AAEIDAoTDAnnDAmXDAldDAklDAjbDAiVDAhjDAgpDAfrAADcAADiAADKAAA8AACWAAD8AADeAAD-AAD6AAFgAAEIDBDhDBCnDAtTAAA-DAvJAABIDBBRDBAVDA_XDA-bDA9dDA8jDA7lDA6pDA5rAADcAAGGAAF2AAF0AACmAADyAABUAACAAADuAAEIAABgDBZJDBGTAAAsDBYRDBXdDBWbDBVVDBUXDBTjDBSpDBRlDBQrAADcAAGGAAF0AAF2AACmAAGEAACeAAGCAAGIAABAAAFaAABuDPDLDIoJDEfFDC0DDB1TDBwfDBrBDBkRAADCDBmhAAFMDBodAAGUDBqVAAGyAACODBtdAAGUDBvVAAGyAACODBydAAGUDB0VAAGyAACODCrhDCQfDB5BAAFMDCDVDB8RAAGuDB-nAABIDCAjAAHuDCClAACCAAH4DCPdDCOXDCHnAABIDCJRAAIKDCLjAAAODCNlAAEcAAGkAAAWAACODCoRDCbVDCUBAACWDCWnAABIDCYjAAHuDCalAACCAAH4DCndDCenAABIDCmXDChBAACaDCjjAAAODCllAAEcAAGkAAAWAACODCqpAAGoAACkDCvdDCunAAB0AAA-DCzVDCylAACCAAFwAACODDuBDDdfDDKdDC5RAAEWDC7pAABoDDDTDC-hAAGWDDAjAACmDDClAAGQAAH4DDJhDDGjAACmDDIlAAGQAAH4AACIDDcVDDNRAACWDDVhDDQTAACeDDSjAACmDDUlAACCAAH4DDXlAACCDDbTDDajAACmAAH4AAFwAACODDjRDDgVAACWDDidAAEWAACODDpVDDmXAAAwDDolAACCAAGsDDtdDDspAABoAACkAACODEOdDEJfDEIRDD_VDD0XAAAwDD2pAABoDD6TDD5jAABmAAAYDD-hDD9jAABmAAAYAACIDEHXDEETDEDlAAGsAAGkDEGlAAGsAAGkAAAWAABkDENRDEMpAABoAACYAABkDEeVDEXfDEWRDETXAAAwDEVpAAFCAAEMAABkDEdRDEcpDEbrAAB6AAFWAACYAABkAACODGDBDFkDDE3fDEkhAAFMDEwTDEndAAGUDEpRAADCDEvVDEsXAAGSDEujAAGgAAAYAACODE0dDEznAABgAAA-DE2lAAGQAAFwDFLRDE6TAADCDFEhDE9lAAEcDE_dAAEWDFDVDFCjAAHsAAH4AACODFGdAAEWDFKVDFJlAAEiAAFwAACODFPdDFOnAAB0AABODFjVDFUhDFTlAAEcAAD2DFiTDFXXAAGSDFhlDFgrDFfpDFebDFdnAAD0AABOAABiAACkAADYAAD2AABAAACODGCdDF3fDFoRAAEWDFqnAABqDF2bDFzTDFuhAAGWDFyVDFxpAAC6AAAGAAE6DF1pAAC6AAAGAAAADF5RAAEWDGBnDGAVDF9TAAB4DF_hAABIAABAAAE6AABOAACqDIDRDHEfDGnDDGSTDGJhAABADGLdAAGUDGRVDGOXAAGSDGQjAABmAAAYAACODGchDGVXAAIKDGbVDGYdAAIMDGajAABmAAAYAAAWDGgVDGfpAAFCAACIDGmdDGlXDGklAAGsAAGkAAAWAACODHDdDHCVDG3TDGsnAAB4DG2bDGvhAABADGxjAABmDG1XDG0lAAGsAAH4AAAYAAAADG5jAABmDHBhDHAXDG_bDG-lAAGsAAH4AAAAAAAYAACMAAE6AACqDHsDDHPhDHMdDHJnAABIDHLlAAEcAAF0DHOlAAEcAAF0DHhTDHSdAAGUDHgVDHfbDHWXAAGSDHejDHdpDHclDHbnAAD0AAHSAAF0AAEMAAAYAABiAACODHrdDHqbDHppDHoXDHnnAAB0AAA-AAGEAAA2AAA0AAGIDICdDIBnDHwTAAB4DHyhAABIDIApDH_bDH-VDH9jDH8rDH7XDH6lAADcAAF0AAGEAAFWAACMAACeAAAAAAA2AABgAACqDIdfDIcDDIbdDIITAAGUDIUhDILnAABIDITbDISVDIRjDIQrAAEeAAIOAAG-AACWAABYDIapDIZbDIYnAAB0AAA-AABYAAAyAAD-AABkDInDDIihDIhrAAEeAADYDImTDIldAAGUAAD-AABAAABkDNYTDLJhDJqBDJDfDI0FDIvRAABADIxdAAGWDIzVAACeAACODI2dAAGWDJCDDI5RAABADJBVDI8XAACgDJAbDI_jAABSAAAYAABiAACOAACqDJZRDJKFDJHVAACWDJJdAAEWAACODJMdAAEWDJYDDJXVDJQlAAEQDJWbDJTnAADADJVjAABSAAH4AABiAACOAACqDJdVDJcpAAEkAACkDJpdDJoXDJjFDJipAABoAACkDJnDDJmlAAGAAAGkAAE6AAAWAACODKeFDKJVDJupAAEkDJ8fDJxXAAAwDJ7dDJ0bAACUDJ2RAABADJ6DDJ5rAAEGAAHmAABkAAEMDKIDDJ_XAAAwDKHRDKGdDKDbAACUDKFrAAEGAAHmAAEMAACkAACYDKddDKcXDKPfDKOlAAGAAAGkDKXDDKSjAAAODKWRDKVlAAGAAAGkAABmDKbRDKarAAEGAAFWAABkAAAWAACODKyRDKhfAABADKtDDKodDKnjDKmrAAEGAAGGAACmDKsVDKrpAAEkAAEMAACODKxdDKwrAAEGAAFWAACqDLCfDLBbDLAVDK_dDK4jAABSDK-XDK9DDK8nAAAIAAG-AABkAAAYAAD-AACWAABYDLIDDLHpDLGVAAEkAACWAAAyAABkDL5FDL4pDLnfDLOBAAF2DLiVDLhjDLSXAAAODLURAABmDLebDLdDDLYnAAAGDLadAABoDLclAACCAADeAABkDLgrAAB6AADiAAA8DLmXDLldAABoAACOAAAWDLzRDLwVDLrBAACWDLvjDLurAAB6AADiAAA8DLydAABoAACODL3XDL2VAAAwAADmAADgAADKDMvBDMWdDMBfDL-nAABqDMAlAAGQAADeDMDRAAEWDMVVDMUrDMTnDMSXDMJDAAB0DMRjDMQbDMPpDMOlAADcAADeAACkAAAAAAA8AADgAABOAADYAADmDMuDDMffDMeVDMdpDMclAAGQAADeAADKAACODMtRDMsVDMrpDMkXAACaDMqjDMpbDMolAAEiAADeAABiAAAYAADKAACOAADoAACqDNBRDNAfDM7DDM2VDM1jAABmAAA8DM6XDM5lAAGsAADeAAAWDM_VDM-jAABmAAA8AAE6AAFaDNXfDNWDDNVXDNUbDNTpDNSVDNJnAAAIDNRjDNQrDNPdDNOlAADcAADeAAD-AADiAAA8AACWAAAyAABYAAD6AABkAAFaDOqhDNxFDNwVDNhRDNeBAACWDNgXAAAwAACADNrfDNqdDNnBDNmpAABoAACKDNpXAAAwAACAAADyDNvpDNurAAB6AADYAACKAADuDONBDOMdDN_fDN-VDN3RAAEWDN9DDN6nAABgDN8rAADWAAGKAACQAADuDOBRAAEWDOLVDOKrDOJpDOIDDOHnAAB0AABOAACQAACKAADYAADuAADyDOpRDOoDDOnVDOWfDOVXDOUpAAFCAACKAACADOmbDOlXDOkpDObnAAAIDOjdDOirDOhjDOglAADcAAF0AACmAAGGAADyAACKAACAAABUAADuAACQAAEIDOwFDOvpDOudAABoAADyAACIDO6BDO5dDO2fDO1pAAC6AACIDO4RAAEWAABAAADyDPCRDPBfDPAVDO_pAAFCAACIAADuAAFaAAEIDPJFDPIdDPHpAABoAAASAAAiDPjBDPidDPhDDPOnAAB0DPYJDPXXDPSRAACaDPWfDPVrAADWAAAkAABOAAAuDPghDPfTDPcfAAGWDPeRAAEWAABOAAAsAABIAABuAAAiDP1DDP0RDPvfDPuXDPtdDPqnAAB0DPsrAADaAAAkAAAiAAAuDPzdDPynAAB0AAFoAAAiAAFqAABuDfiFDXXBDTiZDRZDDP8RAABkDQmfDQVhDQMTDQBbAAAADQDpAAA2DQLdDQGjAACMDQIVAACeDQKlAAFwAAGkAABiDQObAAAADQUJDQRLAAFMDQTnAABgAAAQAABUDQjJDQYnAABgDQgLDQbTAAAsDQdpAACYDQfVAAE6AAEkDQipAACYAAAUDQlpAACYAADKDRKJDQpVAAE6DRJjDQ6hDQtLAAHuDQ3nDQwTAAA-DQ2XDQzbAAAADQ1dAAFmAABiAAAWDQ5bAAAAAAAQDRIXDRHTDQ-LAAAsDREnDRBbAAAADRDdAAFmAABiDRGbAAAAAAAQAABAAAAWAABmDRUhDRRTDROVAAE6DRQjAACMAABmDRTVAAE6AADuDRYTDRXVAAE6AADmAABADSPJDSAnDRpRDRefAABODRgbAABYDRoLDRjTAAAsDRljAAG-DRnhAABIAABSAABcDR5fDRwhDRtTAAA-DRvLAABIAABcDRyjAACmDR4LDR1TAAAsDR3bAABKAABSAABcDR_LDR8TAAAsDR-hAABIAABAAABcDSOLDSNbDSERAABYDSMjDSHhAAGqDSJfAACmDSLTAAAsAABAAABCAAHiAABcDTFhDSiTDSZRDSUfAABADSWnAAA-DSYbAABYAAHiDSbnAAA-DShbDSefAAA0DSgjAABSAABCAAHiDSmRDSlbAABYAABUDSyfDSxLDSwbDSvVDSsjAACmDSunAABKAABCAADuAABUAABcDTELDTDVDTCXDTBbDTAdDS_jDS-lDS9pDS8rAADcAADsAADwAADqAABaAADyAABUAACAAADuAABcDThnDTKRDTJjAAG-AAA8DTOfDTNjAACmAAA8DTgTDTfXDTedDTdlDTcVDTbrDTabDTZjDTYpAADcAADKAAA8AADkAADiAADmAADeAADoAADgAABAAAE8DWgDDWFLDUeJDT9fDT4TDTpRAADCDTrhAAFMDTtjAACmDTvbAAG4DTxVAAGyDT3dDT2XDT1lAAFOAAGkAAAWAABiDT6hAAFMDT8nAABgAAA-DUZRDUATAADCDUMhDUDVAACWDUFbAAD8DULdDUKXDUJlAAE-AAGkAAAWAABiDUObAAD8DUYdDURVAACWDUXpDUWXDUVnAAAGAAA-AAAWAACIAABiDUdpDUcnAAAGAABOAACkDViTDVHhDUuRDUjfAABADUlbAAD8DUnVAACWDUtdDUsXDUrlAAGAAAGkAAAWAABiDU6fDUxbAAGCDUzVAACeDU5dDU4XDU3lAAGAAAGkAAAWAABiDU-VDU9pAAEkAACkDVGXDVFdDVEjDVDnAAIGAABOAABmAACOAAAWDVLfDVKpAAF2AADKDVbRDVObAAD8DVQVAACWDVaXDVZdDVYlDVXnDVWjAAIGAAA8AAGmAADeAABiAAAWDVhpDVgXDVfnAAAGAABOAADgAACkDV8hDVvfDVuVDVtbDVonAABKDVqRAACWDVspAAF2AACKAABUAADuDVzRDVyVAACWAADuDV7pDV6rDV5VDV4nAAAGAABOAADuAADYAACKDWEpDV_fAAF2DWDRDWCbAAD8AABUAABAAACIDWJnDWIbAAC8AACGDWVJDWUdDWTpDWSbDWPRAAD8DWRfAAF2AABOAAAQAAASAAAiDWfhDWeTDWddDWcpDWbVAAEkAAFQAAASAAAiAAAsAABIDXWLDXVVDXETDWthDWmfAACeDWoRAACWDWsdDWrrAAEGAADYAACuDW9JDWwRAACWDW4fDW3bDW0jAACmDW2nAABKAABCAACwDW8dDW7nAAB4AABOAACuDW_RAACWDXDfDXCjAACmAAA8AADQDXUJDXHRAACWDXPfDXKjAACmDXOhDXNnAABIAABCAAC4DXThDXSnAABIAABOAABAAAC2AADEAABcDcPDDagRDZHfDYAZDXzJDXqLDXfTAAAsDXhhAABEDXjVAAE6DXpXDXmbAAAADXorAADYAAHmAAAWDXsnAABODXydDXvVAAE6DXxlAAD2AAGkAAB2DX5hDX2TAABADX4VAAE6AADuDX7VAAE6DX_XDX-lAAGsAADeAAAWDZALDYpJDYSTDYFhAABADYHVAAGyDYRXDYQdDYLnAAB4DYNjAAG0DYPlAAGsAAGkAACOAAAWDYehDYVVAAGuDYdXDYYbAAHyDYcdDYblAAGsAAGkAABiAAAWDYiVDYhpAAFCAACIDYoXDYndDYmlAAGsAAGkAACOAAAWDY1TDYshAABADY0pDYvVAAFCDYzXDYylAAGsAADeAAAWAADKDY7hDY6VDY5pAAFCAACKAADuDY_pDY-VAAFCAADuAACIDZGXDZFdDZErAADaAAAkAAAiAAAuDZ3JDZoLDZXTDZWjDZNhAAHuDZTdDZQVAAGyDZSXAAG0AAAWDZVbAAG4AABiAABQDZbhDZajAAHuAABQDZndDZmVDZfZAAE6DZljDZkpDZjnAAAGAAA-AACIAABQAAHeAAGWDZwZDZvnDZsbAAAADZupAAAGAADMAACiDZ2dDZ1nDZ0pAAAGAAASAACiAAAiDafhDaQTDZ9ZDZ8pAACIAADMDaJLDaEdDaDjDaCrAAEGAADWAABQDaIpDaHVAAEkAACOAAC6DaPdDaOpDaNrAAEGAAAkAAASAAAiDaUZDaTVAAE6AADuDaeLDaddDacVDabpDaanAAAGAAE4AACKAADuAADyAAAsAADODbkfDa3ZDauTDanhDambAAAAAAA6DarJDaqVAAE6AAEODatVAAE6AAEODa2JDazhDaybAAAAAAA6Da1VAAE6AAEOAABWDbjLDbMJDbLdDa-TDa9VAAGyAAEODbEhDbDVDbCpAAGoAACsAAEODbKpDbJlDbInAAAGAAA-AAEQAACIAAByDbiTDbXhDbWdDbVVDbUbDbTpAAEkAACsAAA6AAEOAAByDbhdDbgVDbfjDbenDbdpAAAGAACsAAFKAAA8AAEOAAByAABWAAFYDb2ZDbvhDbqTDbpVAAE6AAEODbuJDbtVAAE6AAEOAABWDb1JDb0TDbzVAAE6AAEOAABAAADODcEJDcDLDcCpDb7hAAGoDcBTDcAdDb_VAAGyAAEOAAByAABAAACkAAFYDcOTDcNhDcMdDcLpDcKrAAEGAADWAACkAAByAADOAABWDfhLDekZDdzfDc0RDcjJDcWnAABODcijDcZVAABmDchbDcchAABEDcgXDcflAAGsAAGkAAAWAAHiAABCDcxhDcmTAABADcwVDcvdDcuXDcrlAAD2DctjAABmAAH4AACAAADyAADuDcznAABOAAE8DdKhDc_TDc4nAAA-Dc-bDc9dDc8jAABSAABCAAB0AAA6DdJJDdIbDdHVDdEjAAGqDdGnAABIAABCAAEOAAA6AABWDdeJDdNTAAAsDddbDdcVDdbjDdadDdZXDdYlDdXpDdWrAADcAAEUAAESAAEQAACaAAEWAABMAAEOAAA6DdyTDdxnDdwVDdvdDdujDdtbDdsXDdrlDdqpDdprAADcAADiAADKAADeAACaAAA6AAA8AAEWAAEOAAE8AABWDeNhDeMnDd3TAAA-Dd5JAABIDeLRDeKVDeJdDeIjDeHbDeGXDeFlDeEpDeDrAADcAADWAADMAAGQAACAAABUAABQAADyAADuAABWAABgDejJDeQTAAAsDeiRDehdDegjDefVDeebDedXDeclDebpDearAADcAADWAADMAAGQAACgAAHaAAHeAABQAAGWAABAAADODfgRDe_fDe-VDezTDeqhAABADewJDetnAACEDevjAABmAABCDeyjAABmAAA8De9JDe2jAABmDe8hDe7XDe6nAABIAABCAAAYAAC4AAC2AADEDfXJDfWdDfVrDfUnDfFTAAB4DfHhAABIDfTVDfSjDfRpDfQXDfPbDfOlAADcAAGQAACwAAAaAACIAABQAADEAABgAADWAACuDffTDfehDfddDfcrAAEGAADWAACuAADOAAC2AABkAABcAAA4"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_033 : witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_034 : witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06808
