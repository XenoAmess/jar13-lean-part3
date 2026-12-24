module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1408, 1984, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [129], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [130], [132], [257], [513], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15372, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨15466, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535658, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575948, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055850, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576042, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576025, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573056, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1055756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12480, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052864, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263321, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275562, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275468, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275776, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1316160, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1836352, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263689, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12437, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨24746, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065130, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065344, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨298, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1056265, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21001, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20492, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20800, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21264, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101260, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨12684, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053068, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4892, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨2102032, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨594480, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557061, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨12944, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053328, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨594714, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨561664, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2171040, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4688, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨98586, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨589920, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨540684, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15930, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨276026, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786752, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨145978, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534848, ⟨[(2,6), (3,6), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133290, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21050, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540992, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573449, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4662, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨606218, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4613, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨590154, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨557385, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2101354, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4707, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨540949, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2621717, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103212, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨589907, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨557136, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨263372, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393420, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103008, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨601363, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606483, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨698640, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573712, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101568, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4937, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3146112, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101769, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13193, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053577, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2569, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98601, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨598531, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨543936, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606723, ⟨[(2,6), (4,6), (0,7), (1,7), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨573952, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨541264, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨541189, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨594435, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨5312, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25360, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1680, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17168, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2832, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196768, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162976, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114272, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198192, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨153792, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106128, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163984, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295184, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130192, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081488, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165376, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198666, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084425, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165897, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1085952, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2134528, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨297472, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311808, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨601376, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8901, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1733, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105548, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15637, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2884800, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621452, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16905, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327737, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162745, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2652, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16988, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327788, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162796, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330288, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15680, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1606025, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2654217, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9097, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164233, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573260, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532876, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655756, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559628, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558988, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1929, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786444, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15449, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105728, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1090048, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨275545, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10624, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102918, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨145497, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1185881, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131840, ⟨[(3,8), (4,8), (0,9), (3,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532646, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6438, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101152, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5286, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100000, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17187, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130211, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164003, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081507, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295203, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8867, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2851, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1699, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3178821, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130245, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164037, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17221, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081541, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295237, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2885, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115488, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107168, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133273, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98390, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨601145, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115526, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163014, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114310, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196806, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328006, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107206, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100038, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655552, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085520, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1118723, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198147, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨198245, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1118304, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨197002, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114506, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162698, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557155, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1085445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589877, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨107402, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1118214, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨115210, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118261, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1081737, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2129929, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198230, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199254, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨533046, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨541238, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨330326, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨330243, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨5516, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590124, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨557340, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541283, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨330341, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1052838, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134021, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨12454, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨110757, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198426, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2134115, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2166880, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨295004, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130012, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨568611, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573731, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606496, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6464, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196755, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114259, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100874, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294970, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16954, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129978, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119077, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795754, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1084741, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨315397, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨198944, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20774, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348166, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨275750, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327955, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162963, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨576656, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166160, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176208, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨308304, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨795942, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨315472, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨24729, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100234, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2132480, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1052821, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17578, ⟨[(1,7), (4,7), (1,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558784, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨559722, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118874, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100972, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573013, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101190, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115308, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198441, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨296080, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5269, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532997, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨557110, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1085494, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨315446, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨165980, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨276259, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24780, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨568378, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573498, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BtGRAzPPATuHAG_FAAGNAABSAC6JAAJBAAAkAB3TAAMZAABYAA4fAAPnAAHMAAlhAASLAABcAAUDAAByAAWVAADcAAYbAADoAAaXAADgAAcdAADeAAejAAD0AAgpAAD6AAilAAD2AAkrAAD4AADsAAnXAADgAAplAAD2AArrAAD4AA3LAAudAADeAAwVAADcAAybAADoAA0jAAD0AA2pAAD6AADsAAB0ABQLAA7DAABEABPhAA-nAAHKABAXAADgABCbAADoABEVAADcABGpAADqABIjAADkABKdAADeABMlAADiABOrAADmAADsAABmABinABTbAADoABdhABWDAAB2ABYVAADcABadAAB4ABcrAAEcAAHcABfVAADcABhpAAE4AAGiAB2hAB1DABmVAADcABobAADoABqjAAGkABspAAGmABuXAADgABwdAADeABylAAD-AB0rAAGoAADsAAGqAAB0ACXfAB6nAAHMACADAB9LAABEAB_hAAByAAB0ACSZACDXAACiACPhACGrAABQACIlAAD2ACKpAABWACMdAABKACOLAABcAAHOACRlAAD2AAHGACWhACVLAABcAACcAADWACvZACmDACbLAABEAChnACepAABWACgbAABUAAFKACjXAACiACldAABKAADQACsnACpXAACiACrlAAFEAAEMACudAABKAADQAC5nAC2hACzLAAHKAC1DAAB2AACcAC4pAAE4AAEIAABqAEuZADpBAC-TAACUADafADBnAABgADNLADEDAABEADGpAABWADIrAABQADKXAACiADMdAABKAADSADPpAABWADRrAABQADTXAACiADVlAAEEADZhADYdAABKAADSAAB0ADonADjLADeDAABEADgbAABUADipAABWAAFKADlXAACiADnlAAFEAAEMAACqAEJDADsLAABEAD6hADvnAAB2ADxpAABWAD5fAD0TAAFQAD2XAACiAD4dAABKAADSAACqAEInAD9bAABUAD_pAABWAEHfAECTAABqAEEVAAHIAEGjAAE8AADuAABcAAB0AEfnAEMbAABUAEOpAABWAEafAERTAABqAEZLAEUhAAHKAEWVAAHIAEYjAAE8AAGeAAACAEehAEdLAAHKAAACAABmAEthAEsLAEjXAACiAElrAABQAErfAEoTAACmAEqdAABKAADSAACqAAACAACoAFinAFNfAEyBAABgAE4hAE1LAAHKAE3DAAB2AAACAFMTAE7XAAE-AE9dAAB4AE_rAAEcAFLLAFCVAAFAAFEbAAE6AFGjAAE8AFIlAAFEAFKpAAE4AADsAAHeAABwAFhTAFchAFRDAAB2AFTLAAHKAFbBAFWbAAE0AFYdAAB4AFalAAFEAAIYAAACAFebAAE6AFgpAAE4AAGaAABwAG-fAG9TAGQBAF7LAFoDAABEAFqhAADIAFsXAADGAFuVAAFCAFwbAAE0AFydAAEeAF0jAAE2AF2pAAG4AF4lAAEEAF6rAAG6AADsAGPhAF-DAABmAGAXAADGAGCVAAFCAGEbAAE0AGGdAAEeAGIjAAE2AGKpAAG4AGMlAAEEAGOrAAG6AADsAAB0AG4hAGlLAGUDAABEAGWXAAFcAGYbAAGCAGaVAAFgAGcdAAGAAGejAADkAGgpAADqAGilAADiAGkrAADmAADsAG3DAGoXAAHyAGqVAAIcAGsbAAGwAGudAAG0AGwjAAGkAGypAAGmAG0lAAD-AG2rAAGoAADsAAACAG8LAG7DAABEAACoAAB0AABwAACqAM5BAKiTAHDJAAAkAIzfAH2DAHHLAABEAHJhAABmAHdZAHMNAAC8AHOpAADEAHQrAADAAHSdAABIAHUXAADGAHWVAAFCAHYbAADCAHajAAE2AHclAAEEAADsAHjnAHgNAACYAHirAAEyAAHeAHlXAADGAHnVAAFCAHppAAG4AH1NAHsbAAE0AHulAAEEAHwdAAEeAHyjAAE2AH0rAAG6AADsAAB0AIOZAH5NAAC8AH7rAADAAH9pAADEAH_dAABIAIBXAADGAIDVAAFCAINLAIGhAADIAIIbAADCAIKjAAE2AIMlAAEEAADsAAASAIenAIRdAACMAITNAACYAIVXAADGAIXrAAEyAIdLAIahAADIAIclAAEEAAIGAAASAIyhAIhLAADIAIjXAADGAIlVAAFCAInbAAE0AIpdAAEeAIrjAAE2AItpAAG4AIvlAAEEAIxrAAG6AADsAAB2AJvNAI2ZAAC8AJODAI5LAABEAJNhAI8nAACWAI-XAADGAJAVAAFCAJCbAAE0AJEpAAGmAJGjAAGkAJIdAAEeAJKlAAD-AJMrAAGoAADsAABcAJanAJRbAABCAJTlAAB-AJVdAACKAJZLAJYhAAB0AAIGAAI-AJuLAJthAJeVAAFCAJgbAAE0AJijAADkAJkpAADqAJmXAADGAJodAAEeAJqlAADiAJsrAADmAADsAAB2AAI6AKLDAJyLAABEAKKhAKFZAJ2pAADEAJ4bAADCAJ6VAAFCAJ8dAABIAJ-XAADGAKArAADAAKCjAAGkAKElAAD-AADsAKHbAAE0AKJjAAGkAAISAABcAKhLAKghAKPbAAE0AKRjAADkAKfZAKUpAADEAKWVAAFCAKYdAABIAKarAADAAKcXAADGAKelAADiAADsAAISAAGGAAASALkfAKlJAAAkAK3LAKoDAABEAKqhAADIAKuNAKtnAACYAAB2AKwjAAE2AKypAAG4AK2XAK1VAAAeAAG8AAG-ALPNAK6nAACYALKZAK9XAAHsAK_pAAAaALBlAAEEALDrAAC6ALJhALGDAABmALIbAAAYAAHAAAEsALODALNhAABmAABeAACQALjDALShAABmALinALVpAAEwALXjAAE2ALZrAAEyALhZALgVALdlAAAiALfXAAAeAAEsAADuAABwAAB0AAASAMKNAL9ZALoXAAHsAL8lAL1hALsLAADiALunAAB-ALwDAAD-ALyVAAAiAL0dAABMAADQAL3VAAAiAL5nAAB-AL7dAABMAADQAAEMAMJnAMGhAMBDAACWAMDLAAB0AMFpAAAQAAEIAMIpAAAQAAEIAABqAMMJAAAkAMyhAMdLAMQDAABEAMcZAMZXAMUjAACOAMWbAAFOAMYpAADqAAFKAMblAADiAAEMAABwAMxDAMwZAMtXAMijAACOAModAMlbAAA8AMnpAABAAAFKAMsnAMrVAAAeAAD8AACqAMvlAAD-AAEMAABwAAASAM4ZAM3DAM2LAABEAABcAAGGAABwARvTAPiJAOJfANWZAM_NAABwANFhANCLAABcANEDAAByAAASANHdAABOANJrAABaANLXAADgANNpAABkANPlAAD2ANRbAABiANTVAADcANVjAAD0AADsANwhANZLAABcANbDAAByANdVAADcANfbAADoANhdAADeANjXAADgANvNANmnAACqANojAAD0ANqpAAD6ANslAAD2ANurAAD4AADsAAASANydAADeAN0XAADgAN2lAAD2AN4rAAD4AOIDAOFNAN8nAACqAN-VAADcAOAbAADoAOCjAAD0AOEpAAD6AADsAOHLAABEAAHeAAIGAO1ZAOMNAABwAOiLAOPDAABEAOhhAOSbAABiAOUVAADcAOWdAABOAOYXAADgAOapAABkAOcrAABaAOejAADkAOglAADiAADsAABmAOkbAABiAO0DAOzhAOoVAADcAOqdAABOAOsjAAGkAOupAABkAOwrAABaAOynAABoAABgAABsAAASAPRhAPALAO5DAABEAO7bAADoAO9lAADiAO_dAADeAAIAAPGDAPDdAADeAPFlAAD-AAIAAPIbAADoAPQNAPPnAPMdAACKAPOlAAB-AAIAAABgAAASAPTdAADeAPhDAPWXAADgAPglAPZVAAAiAPfrAPcbAADoAPepAAC-AAGsAAHUAAIAAABmAROfAQlhAP-LAPnDAABEAP9NAPqZAACwAPsnAAB0APuXAAFcAPwbAAGCAPyVAAFgAP0dAAGAAP2jAADkAP4pAADqAP6lAADiAP8rAADmAADsAAA4AQkDAQjNAQCnAACWAQEXAAHyAQUZAQHpAAAaAQJrAAC6AQLVAADYAQNdAABMAQPbAAAYAQRjAAGkAQTlAAD-AADsAQWVAAIcAQYbAAGwAQadAAG0AQcjAAGkAQepAAGmAQglAAD-AQirAAGoAADsAAA4AAACARNNAQ4ZAQpnAABqAQrXAAHsAQtpAAAaAQvrAAC6AQxVAADYAQzdAABMAQ3DAQ2LAABEAAGuAAB2ARInAQ7dAACKAQ9VAAIkAQ_bAABCARBlAAB-ARHDARELAABEARGpAAAQAAG2AAIGARMDARLLAABEAAGuAAB2AAA4ARuNARtnARkZARXhARULAAB0ARWDAACWAAACARZbAAAYARbpAAAQARdVAADYARfjAAGYARjDARiLAABEAABcAABmARqhARnLAAB0ARpDAACWAAACARspAAAQAAGsAABgAAA4ATBfASWJAR5NAR0nAACqAR4ZAR3bAAAYAAI4AACUASHDAR8LAABEAR-hAAByASAjAAD0ASGVASDlAAAiASFXAAAeAAHQAAGgASLhASKLAABcAAASASVnASOjAAD0ASUVASRlAAAiASTXAAAeAAHGAAGeAAB2ATANAStnASsZASbbAAAYAShhASeLAAB0ASgDAACWAAACASjVAADYASljAAGYASnpAAAQASrDASqLAABEAADuAAGeAACUAS_ZAS8LAS5hASyrAAC6AS0pAAAaAS2XAAHsAS4bAAAYAAI4AS7DAABEAAB2AS-bAAAYAAI4AACUAAA4ATtZATKNATJnATGXAAHsATIlAAB-AAEMAABgATohATbLATODAABEATanATXXATSjAACOATUbAAFOATWpAADqAAFKATZlAADiAAEMAABgATnDATmnATjXATgjAACOATiVAAAeAAD8ATllAAD-AAEMAABgAAASATsDATrLAABEAABsAABmAACUAlGTAZZJAV8fAUfZAT0NAABwAUKLAT3hAABcAUHDAT6FAACQAT8rAABaAT-dAABOAUAVAADcAUCpAABkAUEXAADgAUGnAABqAAAIAUJrAABaAAGoAUMrAABaAUOdAABOAUcFAURpAABkAUTVAADcAUVXAADgAUXnAABqAUbDAUahAAFQAAB0AAAMAUenAABqAAB4AUhXAADgAV7FAVMNAUlnAACqAUnBAAA4AU7hAUqLAABcAUsDAAGGAUuVAADcAUwbAADoAUydAADeAU0jAAD0AU2pAAD6AU4lAAD2AU6rAAD4AADsAU9lAAD2AU_bAADoAVLDAVCVAADcAVEpAAD6AVGdAADeAVIjAAD0AVKrAAD4AADsAAD-AVmLAVPhAABcAVhDAVSBAAACAVUbAADoAVWVAADcAVYdAADeAVajAAD0AVcpAAD6AVelAAD2AVgrAAD4AADsAVjdAADeAVlrAAD4AAGoAVodAADeAVqrAAD4AV6hAVtVAADcAV5DAVwBAABmAVybAADoAV0jAAD0AV2lAAD2AV4pAAD6AADsAACaAAHeAACiAXaZAV_NAABwAWxBAWCFAACUAWchAWRDAWGLAAACAWIbAABiAWKpAABkAWMVAADcAWOnAADWAWQXAADgAAAIAWbLAWUbAABiAWWVAADcAWYdAABOAWanAABeAAB4AAASAWebAABiAWqDAWhLAAACAWjVAADcAWldAABOAWpnAWorAABaAAEqAAB0AWwnAWtVAADcAWvrAABaAAGoAAB2AWzbAABiAXHhAW8LAW3XAADgAW5dAABOAW7nAABeAACMAW-VAADcAXEnAXBpAABkAXDXAADgAAECAXGdAABOAACMAXZDAXSFAXLVAADcAXNdAABOAXPXAADgAXRpAABkAAECAXYnAXVVAADcAXXrAABaAAG6AABgAABmAYwBAYtFAXeNAAA4AYQhAX1DAXiLAAACAXknAAB2AXmVAADcAXobAADoAXqXAADgAXspAAHwAXujAAHuAXwdAADeAXylAAIKAX0rAAIMAADsAYJLAX4bAADoAX6VAADcAX8nAAGuAX-XAADgAYApAADqAYCjAADkAYEdAADeAYGlAADiAYIrAADmAADsAYLbAADoAYNVAADcAYPXAADgAAAEAYSbAADoAYUVAADcAYeDAYXLAAACAYdnAYadAACeAYcpAAIsAAGiAAB0AYoLAYhdAADeAYjXAADgAYnrAYmnAACgAACSAAGoAYsnAYrrAACgAACaAAB0AYvXAADgAACiAZUFAYzXAADgAZTrAY2bAADoAZMhAY5LAADmAZFNAZElAY9nAAB-AY_VAAAiAZBDAAGMAZDdAADeAACMAAEEAZHVAADcAZLDAZKpAAC-AAECAAAEAZSlAZPVAAAiAZRpAAC-AAECAAEEAAG6AZYrAZXXAADgAACiAABQAfrfAcGNAZxZAZenAABqAZuFAZhBAACUAZnhAZkLAACwAZmDAAFQAAACAZprAAC6AZtDAZsLAAASAAEiAAGoAZwrAAC6AAEcAbzFAaiBAZ1nAABgAaLhAZ4LAABsAZ6DAABmAZ8XAAF-AZ-pAAF6AaAVAAEUAaCbAAESAaElAAF8AaGdAAF4AaIjAAF2AaKrAAF0AADsAaNXAAF-AafDAaQLAAASAaSpAAF6AaUVAAEUAaWbAAESAaYlAAF8AaadAAF4AacjAAF2AaerAAF0AADsAahrAAF0AAGoAbOhAa5LAamnAAB0AaoDAAASAaqXAAFcAasbAAGCAauVAAFgAawdAAGAAayjAADkAa0pAADqAa2lAADiAa4rAADmAADsAbNDAa8nAAB2Aa-XAAIuAbAVAAGWAbCbAAGUAbEdAAGKAbGjAAGQAbIpAAGOAbKlAAGSAbMrAAGMAADsAAACAbcnAbRlAAB-AbTbAABCAbVVAAIkAbbDAbYdAACKAbaLAAASAAEgAAD-AbulAbfXAAEMAbrDAbiVAAAiAbkLAAASAbqbAbndAAA8AbprAAFIAAEiAAGIAbtdAAEOAACSAbyDAbxLAAASAAEgAAD-Ab3nAb2dAACKAABKAcBhAb8LAb7XAAFcAACiAcAXAb_rAAIeAABQAACiAcFrAcEXAAIeAACiAABQAeeLAc5hAcmBAcLDAABmAcNrAADmAcPdAAGAAcfFAcSXAAFcAcUZAACUAcWVAAFgAcYbAAGCAcajAADkAcclAADiAcepAADqAADsAchXAAFcAclZAcknAABqAAB4AABKAcoXAAFcAcyZAcrpAADqActnAABqAcxFAcwVAAFgAAAOAAA4Ac4FAc1bAAGCAc3VAAFgAAFGAAA4Ad_DAdaBAdPFAc-ZAACUAdAbAAFsAdCdAAFiAdEVAAFwAdGXAAFuAdIjAAFmAdKpAAFoAdMlAAFqAdOrAAFkAADsAdRXAAFuAdTdAAFiAdZZAdWrAAEKAdYnAABqAAB4AABKAd-FAdnZAdebAAHWAdgVAAFeAdipAAEIAdkXAAFaAdmnAABqAAAOAdvXAdqbAAFOAdsVAAAeAdulAAEMAAFMAd5bAdypAAFKAd2VAd1jAAD8AAFUAd4nAAFYAAAOAd9VAd8jAAD8AAFSAAFGAAA4AeVFAeUrAeDXAAIeAeFZAAEKAeHbAAFIAeRBAeMdAeLlAAEOAAD-AeOVAAFWAeQnAABgAACSAeTVAAFWAAFGAAGoAednAeYZAABqAecXAebrAAIeAABQAACiAAB2AfeFAepZAeiBAACUAekrAAEKAeohAenDAAFQAAACAAEiAfXhAe2XAetbAAFOAevlAAEMAexVAAAeAe1DAe0BAABmAAFMAAAqAfGBAe5nAABgAe_VAe8rAAFWAe-DAABmAACaAfBDAABmAfFbAfEpAAFKAAAKAAAEAfOVAfJjAAD8AfNbAfMpAAFKAAFUAAFSAfWbAfRpAAFKAfVDAfUnAAB2AAAOAAACAAFGAfdrAfaXAAIeAfcpAAC-AAGiAAHeAfkrAfhXAAIeAfjZAAEKAACiAfqhAfpZAfonAABqAAEcAABQAAEqAi7NAhAnAgNZAf-LAfxhAAB0AfzbAAAYAf7BAf2DAACcAf4dAABMAf6lAAB-AAD-Af9lAAB-AAEEAgKBAgBbAAAYAgDdAABMAgFlAAB-AgJDAgIhAADWAABcAAH0AgMlAAB-AAEEAgtFAgkBAgRbAABCAgbhAgULAAB0AgWDAAB2AgYdAACKAgalAAB-AAH0AgddAACKAgflAAB-AgjDAgiLAAASAABcAAD-AgqhAgnLAAB0AgpDAAB2AAACAgslAAB-AAEEAgvlAAB-Ag_BAg4LAgzhAAB0Ag3DAg2dAACKAABKAAD-Ag-DAg7bAABCAg9dAACKAABKAAH0AAEEAiMFAhzBAhEZAACUAhaDAhHLAAASAhZhAhKXAAF-AhMVAAEUAhObAAESAhQpAAGOAhSjAAGQAhUdAAF4AhWlAAGSAhYrAAGMAADsAABcAhwhAhtLAheXAAF-AhgbAAESAhiVAAEUAhkpAADqAhmjAADkAhodAAF4AhqlAADiAhsrAADmAADsAhvdAAF4AAJIAhydAAF4AACSAiBhAh8LAh5ZAh4rAAC6AAEyAh7rAADmAAEyAiADAh_rAAGMAAEyAAACAiLDAiGZAiFLAAASAABcAiKrAiJLAAASAABcAAEyAABmAigZAifBAiWLAiThAiSrAAC6AAEcAiVDAACcAAB2AieDAiZXAAHsAibpAAAaAidVAADYAAAIAAI6AABgAi6BAizDAiyXAilLAAFuAixdAiwrAipbAAA8AivlAisVAAAeAiuhAAHGAABcAAFEAABQAABKAACiAi5hAi4LAi3rAADmAABQAAI6AAB2AABgAkfFAkCLAjpBAjQDAjBZAACUAjDbAAFsAjHhAjGjAADkAAISAjJVAAFwAjLdAAFiAjPlAjOjAACkAAISAAIUAjchAjXbAjUrAABuAjWnAAI4AACqAjZjAADkAjbZAACUAAISAjmdAjfbAAA8AjhZAACUAjljAjklAACkAAD-AAISAjoZAACUAAIoAjthAjsrAADmAAG6AkBDAj4ZAjxXAAFaAjzbAAHWAj1pAAHSAj3VAAFeAAECAj8bAj7nAAFYAACqAkAlAj_jAACkAAISAAEEAABmAkYBAkXhAkIDAkHnAAB2AACqAkMbAkLnAAI4AACqAkOZAACUAkWlAkRVAAAiAkVXAkUjAACOAAISAAAEAAH0AABcAkeDAkdhAkcnAAB2AACqAABcAAACAlFBAk2LAklhAkkrAADmAAHiAk1DAkoXAAFuAk0ZAkzlAksVAAAiAkudAAFiAkynAkxjAACkAAJAAAB4AAHgAACiAAGGAlEDAlDhAlCnAk7ZAADWAlBXAk-bAADKAlAlAAHGAAHgAACiAACqAABcAAASAAA4AtgfAopNAmuZAlZJAlMnAACqAlWFAlPBAAA4AlRpAAAaAlTlAAD2AlVXAAHsAADGAlYlAAD2AAFEAmPBAlyFAllLAleDAAASAlghAABsAlipAAAaAlkrAAC6AAGoAlnpAAAaAlpXAAHsAlrlAAF8AltrAAC6AlxDAlwhAABmAAEsAAHqAmMnAl9LAl2hAAB0Al4DAAGqAl6bAAAYAl8lAAB-AAD-Al_XAAHsAmBlAAB-AmDdAABMAmLDAmGbAAAYAmIpAAAQAmKhAABmAAEsAAHqAmOrAAC6AAEcAmTnAmSXAAHsAADGAmhhAmeLAmbFAmYDAAASAmaXAAHsAADGAmdrAAC6AAEcAmgdAABMAAEeAmrDAmoFAmlLAAASAmnXAAHsAADGAmqdAABMAAB4AmtdAABMAACSAoCBAnPFAmynAABgAm0JAAA4Am8LAm3hAABsAm5DAAASAm7rAAF0AAGoAnADAm_hAABmAABeAnOXAnNdAnEpAABAAnGbAAA8AnIlAAF8AnMhAnLVAAAeAAB8AABeAACIAAHqAnjnAnSJAACqAneLAnVhAAB0AnXDAAGqAndXAnabAABCAnclAAB-AAD-AACiAniXAnhdAACKAABKAACiAn3DAn2rAnnJAAD4AnpLAAFkAn1XAn0dAntbAAA8AnzlAnwVAAAeAnyhAABmAABeAAFEAABKAACiAABQAoBhAn8JAn7rAAD4AABQAoALAn_rAADmAABQAACQAAB2AoInAoFJAACqAoHdAACKAABIAooFAoZhAoOJAoNrAAD4AADAAoSLAoRrAADmAADAAoYDAoXdAoWrAAGMAADAAABIAAACAonDAokJAojXAoejAACOAoidAohrAAD4AADAAABIAADGAomLAAASAABeAADWAACUAqdJApqBApbFAo0LAovDAAACAoxhAABcAozrAAD4AAGoAo2nAABgApahAo5DAABmApHZAo8pAAD6Ao-VAAI2ApAbAAA2ApGXApDjAACOApFlAAD2AAH8AAAGApNVApKlAAAiApMrAAD4AACaApVXApQjAACOApSbAAFOApUlAAD2AAAqApZbApYpAAD6AAAKAAAEAAB0AphhApeLAABcApgDAABmAAASApnDApkLAAACApmrAAD4AAEqApplAAD2AAD-AqcdAqbXAqGLApvhAABcApxjAACOAqDDAp-FAp1ZAAFaAp3VAAAeAp5bAAA8Ap7pAABAAp9lAAD2AAA0AqArAAD4AqCnAAC4AAEcAqFVAAAeAAGeAqIjAACOAqKrAAD4AqaZAqNVAAAeAqRhAqQlAAD2AAA0AqZFAqYDAqVbAAA8AqXlAAD2AAA0AAGeAAEqAADAAADGAAEeAslFAruLArFBAq0DAqzZAqkhAABmAqmpAAFoAqobAAHWAqqdAAIEAqsVAAFeAqujAAFmAqwrAAFkAqynAABgAADSAABwArAhAq_ZAq4dAAH6Aq6rAADmAq8jAADkAq-nAABgAADSAABwArErArDZAAHUAABwAAGoArbhAraZArLDArKdAAIEAAEeArZXArOjAACOArYdArRbAAA8ArTpAABAArVVAAAeArXlAADiAAA0AAEeAADGAABwArhDArgZArfXAAFaAADGAABwArtXArsdArlbAAA8ArnVAAAeArrZArqjAACOAAGeAABwAAEeAADGAsIBAsHZAr2DArzhAABmAr1nAABgAAB0AsGXAsFdAr6bAAA8Ar8lAAIAAr-pAABAAsEhAsBVAAAeAsDnAABgAAH8AAD-AAH2AAHqAABwAskDAsjZAsYhAsXdAsWXAsPbAAA8AsRlAAIGAsTpAABAAsVVAAAeAAA0AADGAAEeAsiXAsbVAAAeAshdAsebAAA8AsgjAACOAADuAAEeAADGAABwAAACAtfBAtMLAszhAsydAsxXAssjAACOAsurAADmAswnAAHoAAEcAAEkAAEmAs9DAs8dAs7XAs4rAAFkAs6nAAHmAAEcAAEkAAEmAtLXAtKdAtJrAtCbAAA8AtIlAtFVAAAeAtHjAACOAAG8AAD-AAGoAAEmAAEkAteDAtPhAABmAtdZAtcXAtbdAtUbAAA8AtalAtXVAAAeAtZjAACOAADuAAEoAAEmAAEkAABwAAASAAA4Ax2ZAtrNAtonAtlXAAHsAtnlAAB-AAEMAtqdAABMAADQAwxBAvMFAuZJAt8DAtxLAAACAt3hAt0pAAGyAt2bAAA2AAFKAt5bAAA2At7pAAIgAAFKAuQhAuDLAuApAADqAuCbAAA2AAFKAuJXAuGbAAA2AuIpAAIgAAFKAuPnAuMpAAIgAuObAAA2AAFKAAImAuYXAuTbAAA2AuXdAuWpAABAAAFKAAG0AAHyAu1LAugDAudbAAHWAufpAAHSAAFKAushAupXAukjAACOAumbAAFOAuopAADqAAFKAurlAADiAAEMAu0XAuzdAuwbAAA8AuypAABAAAFKAAG0AAHyAvBDAvAhAu9dAu6pAABAAu8bAAA8AAFKAu_nAAB2AACqAABcAvLXAvKdAvFbAAA8AvJhAvIpAABAAAFKAABcAAH2AAHqAwAhAvpJAvcLAvRlAADiAvbXAvUjAACOAvadAvXbAAA8AvZpAABAAAFKAAEOAAEMAvoDAvflAAIKAvnXAvmdAvjbAAA8AvlpAABAAAFKAAEOAAEMAAASAv_XAvyLAvxdAvujAACOAvwrAADmAAHiAAEmAv-dAv1bAAA8Av9DAv8lAv5VAAAeAv7jAACOAAD8AAHgAAASAAEmAAEkAwqXAwhdAwWJAwFbAAA8AwPDAwILAAACAwOlAwLVAAAeAwNjAACOAAD8AAEoAwVlAwSVAAAeAwUjAACOAAD8AAD-AwgDAwZbAAA8AwflAwcVAAAeAwejAACOAAD8AAHgAAGGAwpnAwoJAwnDAwmLAAACAAIwAAG0AAEmAAB4AwwDAwvJAwuLAAACAAIqAAEkAAHyAx1XAx0dAxPLAxAhAw9FAw4DAAFaAw6jAACOAw8rAADmAAG6Aw_rAADmAAG6AxODAxDFAAFaAxFbAAA8AxNnAxMlAxJVAAAeAxLjAACOAAD8AAEEAABgAABmAxnhAxcFAxblAxUDAAIGAxWbAAA8AxYVAAAeAxajAACOAAD8AAEEAxmnAxllAxgbAAA8AxiVAAAeAxkjAACOAAD8AAEEAABgAxzFAxyDAxrbAAA8AxxlAxuVAAAeAxwjAACOAAD8AAEEAABmAABsAAEeAADGAyyBAyxnAycNAyPhAx8LAAB0AyGDAx_FAAB2AyFXAyCbAABCAyEpAAAQAAEIAACiAyKJAyJpAAAQAAEIAyOXAyNdAACKAACIAAHqAyVXAySbAABCAyUpAAAQAAEIAybDAyaFAyZlAAB-AAEMAACiAAHyAywJAynhAymrAyhLAADmAyjDAAIMAylFAACgAAASAAEKAyrFAyqrAACgAAEKAyvDAyuLAAACAACwAAFQAABwAABqAzOFAzNrAzGhAy3LAADmAy9NAy8nAy7lAAB-AAEEAABqAzFdAzEXAzBbAAA8AzDpAABAAAEIAADGAABIAzMDAzLdAzKpAABAAAEIAABIAABmAADAAACUBLzNA6KJA2RTA0yfAzVZAABwA0DHAzYFAABSAzsDAzbhAAByAzdLAABEAzfnAACqAzhXAADgAzjlAAD2AzlrAAD4AzrbAzodAADaAzqpAAFKAADqAABuAzunAACqAzyLAzxhAABcAAB2Az0XAADgA0CbAz3dAADaA0BhAz6rAADyA0AVAz9lAAAoAz_pAAFKAAHSAAFeAAB2AAFYA0tFA0GnAACqA0YhA0JDAAGGA0LLAABcA0NXAADgA0PdAADeA0XVA0SlAAAoA0UrAAD4A0WjAAD8AACGAACCA0aXAADgA0qDA0dBAAA4A0fLAAASA0lbA0idAADaA0kpAAFKAADqA0nlAAD2A0prAAD4AABuA0sdAADeAACSA0vnAACqA0xXAADgAACiA1EBA01ZAABwA03FAAA4A05HAAAkA1BDA0-nA09dAACKAABKA1AXAADgAACiA1DdAADeAABKA1GZAABwA1sFA1JHAABSA1ZDA1SnA1NhAAB2A1PdAACKA1RlAAB-AAEEA1YrA1VhAAGMA1XdAADeAACMAAEyA1rhA1gLA1dnAAB0A1frAADmAAEyA1idAADeA1kXAADgA1qVA1pjA1olAAAoAAEEAACGAACCAABmA2MHA19DA1yhA1xnAACWAABgA10LAABEA12dAADeA18bA17lA16nAAB-AABgAAIAAAHYA2DLA2ChA2BnAAB0AABgAABmA2LpA2KnA2HdAACKA2JlAAB-AAIAAABgAAFoA2QnA2PdAACKAABKAABgA39fA2sBA2VFAAA4A2XHAAAkA2ZnAACqA2dZA2crAAC6AAEcA2hDA2grAAD4AABQA2rhA2kLAABcA2qdA2pXA2orAAD4AABQAACiAABKAAB2A3OHA2vFAABSA2xnAACqA3NZA3ChA21LAABcA23DAAByA3BbA3AVA27lAAAuA29XAAEuA2_dAABMAADUAAFwAAFYA3MDA3FLAABEA3LbA3IlAAD2A3KjAAISAADkAAI4AAB2AACUA3kZA3RnAACqA3XhA3ULAABcA3WdAABMAAEeA3hDA3eFA3bLAAASA3dXAAHsAADGA3gdAABMAAB4A3jdAABMAACSA38FA3zhA3oLAABcA3qDAAGGA3ydA3tnAACKA3xXA3wrAAD4AADAAADGAABIA35DA32nAACqA34rAAD4AADAA37nAACqAADWAACUA5BBA4chA4TnA4CDAACoA4ELAAB0A4GFAAA4A4MZA4JXAAHsA4LlAAB-AAEMA4OHAAAkA4SXA4RdAACKAABKAACiA4bZA4WHAAAkA4YFAAA4A4aXAAHsAAE-AABqA4yZA4fHAAAkA4vDA4iLAAACA4qnA4pbA4mXAACEA4olAAB-AAEMAAGCA4sFAAA4A4uXAAHsAAE-A4xdAABMAAG0A40FAAA4A42HAAAkA5ADA4_nA46LAAACA4-XA49bAACEAAGCAACiAABqAAFQA5hHA5eZA5FFAABSA5dnA5MLA5JhAAB0A5LDAABEAABmA5UhA5PDAACWA5RXAAHsA5TlAAB-AAEMA5cbA5bVA5YXAACEA5alAAAuAAEMAAFgAAGCAABgA5gFAABSAACUA5xZA5unA5phA5mLAAB0A5oXAAHsAADGA5tDA5sXAAHsAADGAABmA5wdAABMAACMA6JFA58DA57rA56nA53hAAB2A55lAAB-AAEEAABqAADAA6IhA6BLA6AnAAB0AABqA6HdA6GXA6FnAACKAABqAADGAABIAABmAACUBCILA9LZA7ShA6jFA6QHAABSA6YfA6TBAABsA6VTAACwA6XXAAHsAADGA6gBA6bTAACUA6dlAADiA6fXAAHsAAEMA6ilAADiAAEEA6lnAAB0A6_fA6oTAACwA64HA6rBAADIA6trAAC6A63bA62VA6xXAAEuA6zlAAAuA61dAABMAADUAADcAADoA68BA67rAAC6AAEcA6-dAABMAAB4A7JHA7ETA7DBAAC8AABgA7GrAAC6A7IXAAHsAAIeA7RBA7OTA7NrAAC6AAEcA7QrAAC6AAEcAABgA72HA7VFAABSA7nBA7YTAAC8A7efA7bDAABEA7dnAACYAAB2A7mVA7hXAAHsA7llA7kbAAAuAADoAAEMAADcA7pDAABEA71nA70fA7tTAABqA7zVA7wlAAB-A7yXAAHsAAHGAADcAABmAAB2A8kBA8PfA8AFA77TAACUA79DAAASA7_rAAC6AAGoA8IDA8DTAACcA8FnAAGqA8HrAAC6AAEcA8OnA8LTAABqA8NlAAB-AAD-AAB2A8ZTA8SDAACcA8UFAACUA8YnA8XlAAB-AAD-AAB2A8bXAAHsA8jDA8ilA8fnAAB-A8hFAAASAAE-AAEMAAHyA8-fA8zTA8onAABqA8wDA8rFAAASA8tXAAHsA8vpAAEIAAIsA8yrAAC6AAGoA83DA82XAAHsAADGA87nA86XAAHsAADGA89dAABMAACSA9KDA9BXAAHsA9JTA9GnA9FlAAB-AAEEA9IFAAASAABgAADGAABmA_VFA-eTA95fA9aBA9RhAABsA9TnAABgA9VHAABSA9XDAAASA9ZlAAF8AAD-A9qhA9dHAABSA9fXAAFcA9hdAAGAA9jlAADiA9pVA9mDAAASA9ojAAD8AAGEAAAcA9sHAABSA9uDAAASA94lA9xXAAEMA93jA90dAAEOA92VAAD8AAAcAAEAAAD-A97HAABSA-VBA-KhA9_nAAB0A-BDAAASA-DXAAF-A-HVA-GjAAGgAAD0A-JdAAF4AAIOA-MDAAASA-SnA-PdAACKA-RlAAB-AAD-A-UdAAF4AACSA-bhA-YnAAB0A-alAADiAAEEA-dDAAASAABmA_AfA-rBA-inAABgA-khAABsA-mHAABSA-oDAAASA-qrAAF0AAGoA-tHAABSA-3hA-wnAAB0A-2VA-1bA-0rAADmAADAAABiAADcA-5DAAASA-_dA--XA-9nAACKAADWAADGAABIA_CHAABSA_OBA_NnA_GhAAB0A_MpA_JlAAB-A_LDAAASAAD-AABkAABqA_ShA_RnAAB0AABqA_UDAAASAABmBBNBBAIHA_nfA_gTA_bDAABEA_dhAADIA_fnAACYAAB2A_inAACYA_khAADIA_mDAABEAAB2A_9TA_qDAABEA_2hA_tnAAB0A_1jA_wVAAIyA_yXAADGA_0dAAEeAAIOAAD0A_8nA_5lAAB-A_7dAACKAAIGAAB2BAHnBAAhAAB0BAGpBADlAAB-BAFDAABEAAFQAABkAABqBAunBAVTBAMhAAB0BASDBAPfAAGqBARdAACKAABKBAUlAAB-AAD-BAffBAYhAAB0BAaDAAGqBAebBAdXAACEAACiAABiBAhhAAB0BAtpBAklAAB-BAsDBArVBAqXBApbAACEAABiAACiAADcAAD-AABkBBCTBA5hBA0fBAzXAAFcAACiBA4XBA3lAADiAAFEAACiBBBDBA-fBA9XAAFuAACiBBAdAAFiAABKAAB2BBMfBBHhBBGrAADmAABQBBLDBBKrAAFkAABQAAB2AABqBCHTBB4fBBnHBBchBBTnAAB0BBVXAAFcBBbpBBYDAABEBBabAAFKAAA2AAIgBBeDAABEBBmpBBlnBBidAACKBBklAAB-AAIGAAB2AAGyBBvnBBqhAAB0BBuXBBtdAACKAABKAACiBB3XBByhAAFcBB2DBB1lAAEMAAFEAAB2AACiBCCHBB9hBB8nAAB0AABgBCBpBCADAABEAABmAAD6BCGnBCFlAAB-AAEEAABgAACUBHSTBFLfBDoBBCvHBCOFAABSBCQZAAC8BCSnAACYBCiDBCVhAABmBCXXAADGBCZlAAEEBChjBCgpBCdbAAFKBCfrAAG6AABuAADqAADkBCuhBClXAADGBCtbBCsVBCplAAA0BCrpAAFKAAHSAAFeAAFYAAB2BDLFBCyZAACUBC0nAABgBDADBC3hAABmBC5rAAF0BC7lAAF8BC_pBC-bAAFKAABuAADqBDCXAAF-BDEdAAF4BDKhBDJVBDIjAAD8AACGAACCAACSBDVZBDOnAABqBDSDBDRrAAC6AAEcBDUdAABMAAB4BDfDBDanBDZdAACKAABKBDeXBDdlAAEMAAFEAACiBDndBDinAACKBDmXBDllAAEMAAFEAACiAABKBEMZBD5HBDsFAABSBDunAABqBD4hBD3DBDyXAAHsBD0rAAC6BD2pAAEIAAIsAAACAAGuBEFhBEEDBD9FAAFQBD_nAABqBEBXAAHsBEDpAAEIAAIsAAACBEHnAABqBELDBEKrAAC6AAEiAAACBEoFBEPHAABSBEbhBEaDBETXAAIuBEVdAAGKBEZVBEYjAAD8AAGEAAAcAAACBEnDBEmlBEfXAAEMBEhdAAEOBEljBEkVAAD8AAAcAADkAAEgAAACBE8HBE7DBE0hBEtnAACWBEvXAAHyBEzpBEybAAFKAAA2AAIgBE6pBE5nBE4bAAFKAAA2AAGuAADqAAACBFKDBFDnBFCXBFBdAACKAABKAACiBFJpBFIXBFHlAAEMAAFEAACiAAIgAAACBGrBBFmHBFPZAAC8BFRFAABSBFdDBFchBFVnAACWBFXlAAD-BFbjBFaVAAGeAAI0AAD0AABcBFlpBFknBFhlAAB-BFjdAACKAAI-AAI6AAD6BGODBF1FBF0hBFrnAAB2BFtZAACUBFvlAAGSBFzVBFyjAAGeAAD0AAI0AABcBGBZBGAhBF5nAADWBF_lBF8XAAHGBF-pAAGcAAD6AAFEAABcBGHnBGGhBGFdAACKAABKAABcBGNhBGMXBGLlAAHGAAFEAACiAABcBGeFBGRdAAF4BGdhBGUXAAF-BGcVBGbpBGalBGZnAAAyAAJIAAH0AAA-AACCAABcBGkZBGjnBGilAAB-AAH0AAI6BGqnBGppBGolAAB-AAH0AAD6AAI6BG9HBGuFAABSBG2ZBG1DBG0hBGznAACWAABgAABcAAACBG8DBG7hBG6nAACWAABgAABcAAACBHRDBHEFBHDhBHClAAGSAAEEAABcBHKZBHJnBHIlAAB-AAEEAABgBHQnBHPpBHOlAAB-AAEEAAD6AABgAAACBKQfBI_BBH2HBHXFAABSBHZnAACYBHxZBHohBHdDAABmBHnbBHmVBHhXAAEuBHjlAAAuBHldAABMAAHCAADcAADoBHwbBHvVBHsXAAEuBHulAAAuAAEsAADcAADoBH1DBH0hAABmAABeAACQBIeZBIFFBICDBH7hAABmBH9rAAC6BH_lAAF8BIBXAAHsAAEsBIEdAABMAAH2BIbDBISnBIJhAABmBIRVBIQbBINXAACEBIPlAAAuAAEsAADoAADcBIUhAABmBIaVBIZbBIYlAAAuAAFEAADoAADcBIddAABMAAH2BI0FBIlDBIihAABmBIknAABgAABeBIzdBIyXBIpnAABgBIxhBIwbBIvpBIuVAAH-AADcAABkAABiAABeAAHqAACIBI-DBI7nBI6bBI5XAACEAACiAABiBI9hAABmAABeAACQBJzZBJeHBJDFAABSBJdDBJShBJHnAACWBJRbBJQVBJLXAAEuBJNlAAAuBJPdAABMAADUAADcAADoBJcnBJbVBJabBJXXAACEBJZlAAAuAAEsAADoAADcAAGuAAACBJyDBJvhBJoFBJjlAAGSBJnVBJmXAAHsAADGAAAgBJsnBJrXAAHsAADGBJudAABMAAB4BJxXAAHsAADGAAACBJ3HBJ2FAABSAACUBKPDBKOFBKFhBKEdBKDVBJ-nAAB2BKCbBKBrAAGMAADAAABiAADcAABIBKNVBKMbBKLnBKKXAACEAADGAABeAABiAADcAACUAAACBLEZBKnHBKmhBKVFAABSBKhnBKYDAACWBKgVBKfbBKcXAACEBKelAAAuAAEMAADoAADcBKlDBKkdAABMAADQAAI6AABcBK_DBK-hBK3BBK0lBKtnAAB-BKvFAAGSBKzVBKyXAAHsAAE-AADcBK2XAAHsAAEMBK7nBK6lAAB-AAEEBK9dAABMAACMAABcBLDBBLCdAABMAAH2AAACBLgDBLfhBLKHBLJnAACWAABqBLaBBLZnBLYpBLPFAAB2BLRlAAB-BLXVBLWXBLVbAACEAABiAACiAADcAABkAABqBLeFBLdlAAGSAAEEAACUAABcBLyBBLlHBLkFAABSAACQBLxFBLwhBLvdBLuXBLtpBLsnAACKAABqAABkAAHqAACIAABcAACQAAACBdzJBTuTBOlfBNIHBL5BAAAkBMPZBL8nAABqBMGLBL_DAABEBMBrAABaBMDhAABcBMFFAABYAAB2BMIrAABaBMOhBMLDAAByBMNFAABYAAASAAB0BMpLBMShAABcBMgnBMVdAAC4BMXXAADgBMZDAABEBMbFAAHMBMfpBMebAAFKAAAYAAAaBMiDAABEBMkXAADgBMobBMnpAAFKAAAQAAAYBM7nBMsdAAC4BMuXAADgBM0hBMxDAAByBMzFAAHMAAASBM6pBM3FAAHMBM5bAAFKAAAYAAAaBNHhBM-DAAByBNGbBNFVBNCXAAAmBNEpAAFKAAAQAADYAAAYAAB0BNkZBNLnAABqBNhFBNULBNPDAACQBNRhAABcBNTrAABaAAGoBNWrAABaBNghBNZDAAFQBNbdAABOBNfVBNepAAEIAAAQAAIiAAB0BNjrAABaAAEcBOCLBNnhAABcBN_FBNynBNrdAAC4BNtXAADgBNvDAAI6BNxrAAD4AAGoBN0XAADgBN2dAADeBN-DBN9VBN8bBN7jAAD8AADwAAAYAADMAACSBOBdAADeAABKBOgFBOTnBOGdAAC4BOMDBOJhAAB2BOLrAAD4AAHeBOOXAADgBOSVBORrAAD4AACaAACCBOfhBOWXAADgBOeVBOdbBOadAADaBOcjAAD8AADwAAAYAADYAAB0BOkDBOjXAADgAACiAAASBQnBBOoHAAAkBP2FBPJnBO2DBOthAAB2BOvLAAACBOxZAACUBOzdAACeBO1bAAI4AAAYBO4dAACeBPCLBO7hAAGuBO9ZAACUBO_XAADgBPBbAAI4AAAYBPEZAACUBPIVBPHbAAI4AAAYAADYBPLZAACUBPfLBPODAAACBPahBPZVBPSXAAAmBPYbBPVdAADaBPXjAADuAADwAAAYAADYBPebBPddAADaAACSAAAYBP1hBP0VBPzbBPkXAAAmBPqDBPndAADaBPpjAAGeAADwBPsdAADaBPyjBPxpBPwrAADyAACaAAAQAACGAAAYAADYAAB0BQQDBQBhBP-nBP7ZAADWBP9dAAC0AABKBQAlAAIKAAFEBQDLAAACBQJZBQInBQHrAABaAAEqAAB0BQPrBQOVBQNdAADeAABKAADYAABQBQmLBQbhBQYZBQVnAABeBQXdAABOAAB4BQaXAADgAACiBQjZBQinBQfdAABOBQhrAABaAAGoAAB2BQldAADeAABKAAASBSrFBReHBQrZAABYBRBLBQynBQvhAAHKBQxDAABEAABmBQ0DAABEBRAbBQ_VBQ-hBQ5XAAAmBQ7dAADaBQ9jAADuAADwAABmAADYAAAYBRPnBRKhBRFDAAB2BRHdAAB4BRJrAAEcAAHcBROpBRNrAAEcAAHeAAAaBRdhBRcDBRbVBRabBRVXAAAmBRXdAADaBRZjAAHaAADwAAAYAADYAAGqAAB0BR6LBRznBRshBRjZAABeBRlXAADgBRndAADeBRrVBRqlAAAoAAEEAADYBRyDBRvZAACQBRxbAAHAAAAYAABmBR5rBR2ZAABaBR4bAADyAAAYAAEyBSSDBSLnBSCZBR_hAAB2BSBrAABaAAG6BSEhAAB2BSKpBSJrBSIbAADyAAAYAAG6AAAaBSRrBSOZAABaBSQbAADyAAAYAAEyBSqnBSdZBSWdAABOBSYXAADgBScjBSbrAABaAAG6AACGBSprBSgXAADgBSoVBSnjBSmpBSlbAADyAAAYAAAaAACGAACCAACaAAGqBTRHBTALBSvDAABEBS_hBS0ZBSznAABeAABgBS-pBS3XAADgBS5dAADeBS9jBS8VAADuAADYAADwAAAaAABmBTQDBTPhBTGZBTFnAABoAABgBTOpBTJdAADeBTNjBTMVAAHaAADYAAF2AAAaAABsAAASBTfZBTenBTZLBTWhAABeBTYrAABaAAG6BTdDBTcrAABaAAG6AAASAABgBTlLBTknBTjXAADgAACiAABgBTtDBTsrBTrpBTqdAADeAABKAAAaAABQAAASBXofBUxBBTyHAAAkBUWFBT1nAABgBUDLBT4DAAACBT6hAABcBT-ZBT9rAAD4AAGoBUCjBUBlAAD2AAD-AAGYBUVhBUGDAABmBUKZBUJpAAGsAAAQBUUVBUTbBUSpBURjBUQrAAD4AACaAAGYAAAQAAAYAADYAAB0BUkLBUZhAABcBUbDAAACBUjnBUgZBUflAAD2AAD-BUilAAD2AAD-AAB2BUwDBUnhAABmBUvnBUsZBUrlAAD2AAEoBUurAAD4AABQAAB0AAASBWLLBVQHBVDnBU2FAAHMBU4hAABcBU6DAABEBVCZBVBjBU-XAAIQBVAlAAD2AAHGAAGQAACUBVFDAABEBVHhAABcBVPFBVOZBVLXAACiBVNdAABKAADOAADWAAB2BV0FBVThAABcBVjDBVaZBVXnAAI6BVZXAAFaAADGBVcnAAI6BVidBVhpBVgrAAD4AADAAAAQAABIBVtnBVoZBVnlAAD2AAD-BVsXBVrdAAC4AABIAADGBVzZBVydBVxlAAD2AAD-AACSAADWBWKZBWBnBV4hAABcBV6lAAD2BWAVBV_DBV-dAAC4AAEeAAD-AAA0BWDhAABcBWJDBWIbBWHlAAD2AAFEAABCAAB2AACUBXJFBWeHBWPnAAHMBWdhBWSDAAByBWcZBWbbBWaVBWXXAAAABWZdAABKAAHOAAFwAABCAACcAAB0BW2DBWtZBWmnBWjhAAB2BWldAAC4AAEeBWshBWplAAD2BWrpAAGyAAAQAAB0BWxnBWwdAAC4AABIBW1pBW0rAAD4AADAAAAQBXIZBW7nBW6dAAC4AAEeBXHhBXGVBXFdBXEXBXDbBXCjAAIQAAGYAABCAADGAAEeAAFwAAB0AACcBXnDBXYHBXNhAAByBXXnBXWZBXVjBXSXAAIQBXUlAAD2AAHQAADkAACUAAB0BXmZBXjnBXclAAD2BXiVBXhhBXgdAAC4AAEeAAEoAAA0BXllAAD2AAFEAACUAAASBaSBBY7hBYanBXtHAAAkBYDFBXwLAAGuBXyDAAB2BYAZBX1dAACeBX_VBX6XBX5bAAEYAAA6BX-lBX9rAACgAAIeAAEMAAIiBYCrAACgAACaBYRZBYKLBYHlAADiBYJdAAHoAAEOBYQDBYNlAAIKBYPdAAC0AAEOAAASBYVLBYUrAADmAABQBYZDBYYrAAIMAABQAAASBYcHAAAkBY6ZBYzFBYoDBYhLAAACBYjlAAIKBYnVBYmpAAGyAAAQAAIkBYsLBYrpAAG2AAAQBYyVBYxXBYwbAAEYAABCAAImAAIkBY5lBY2LAADiBY4DAAIKAAASAAFEAABqBZpLBY-DAAACBZSFBZFnBZCHAAAkBZErAACgAAGoBZHHAAAkBZRdBZQZBZPXBZOVBZNbAAEYAABCAAIkAAHyAABqAACSBZUHAAAkBZonBZnZBZmXBZlbBZklBZjVBZidBZhjBZgpBZfrAADsAAGoAAGOAAGQAAG0AAGWAAD-AAGUAAHyAAFQAAB2BaRZBZsHAAAkBZ8FBZ7nBZ4DBZ3bBZ2VBZzXAAEYBZ1rAACgAAIeAAFgAAGCBZ6dAACeAAG0AAB0BaQDBaPnBaObBaNlBaMVBaLXBaKdBaJjBaIpBaHrAADsAAEqAADqAADkAAIwAAIqAAFgAAEoAAGCAAB0AAASAACwBcsFBbNHBa4nBarZBaghBaZDAAB2BabLAAHKBadXAACiBafrAABQAAIeBakLBajDAABEAABmBaqDBanrAABQBapXAACiAAIeAABmBaxhBauLAAHKBawDAAB2AACcBa3LBa2pBa1DAABEAABmAAAaAACwBbMZBbDDBa8LAABEBbChBa_XAACiBbBdAABKAADQAAB0BbLLBbKhBbHXAACiBbJrAABQAAIeAABmAAGqAABqBcFDBbwZBbnnBbShAAB2BbWLBbVXAAFaAADGBbmXBblVBbkbBbjdBbijBbhlBbgpBbfrAADsAAG6AADqAAEEAADkAAEeAAGCAAFgAADGBbvdBbqLAAIEBbuhBbtlAAIGAAEEAAB0AACMBcEnBcDrBb0hAAB2BcCpBcBdBcAVBb_LBb-XBb9bBb8lAAIWAAEEAAAYAADGAACwAADYAABIAAAaAADAAABqBcVLBcUhBcRnBcQXBcNZBcMlAADiAAEEBcPrAADmAADAAADGBcTrAADmAAEyAABmBcrhBcqZBcpnBcoXBcndBcmVBclbBckjBcjlBcipBchrAADsAAG6AAFoAAEEAAFmAAFsAAFwAAEeAADGAAGqAACcAABmBdyZBdxnBdYhBdDHBc6LBczDAABEBc5jBc2XAAICBc4lAADiAAEMAAF2BdCDBdBjBc-XAAEABdAlAAD-AAEMAAF2AAASBdXlBdGLAADiBdWDBdVXBdUbBdTVBdSdBdRjBdQpBdPrAADsAAG6AAF6AAF2AAEeAAEUAAESAADGAAASAAEEBdwLBddHBdcDAABEAABmBdvDBdulBdtXBdsbBdrVBdqdBdpjBdopBdnrAADsAAG6AAF6AAF2AAEeAAEUAAESAADGAAEEAABmAABsAABgAACUBm_fBiYTBgTBBe8HBeHZBd6FAACUBeAhBd9DAABmBd_LAADIAAASBeCnAABqBeGLBeFDAABEAAB2AAB0BennBeQhBeLDAABmBeNFAABgBePLAADIAAASBeSFAABgBegLBeVDAABEBeXdAACMBefpBeaXAADGBeejBedVAAD8AADYAADwAAAaBempBejdAACMBelrAAEyAAHeAAAaBexhBeqDAABmBesLAADIBewbBevpAAFKAAAQAAAYBe7LBe0DAABEBe6pBe3XAADGBe5bAAFKAAAYAAAQAAB0BfkFBe_ZAACUBfBnAABgBfZLBfMhBfFXAAFcBfHdAAGABfLVBfKjAAD8AADwAADMBfUDBfPXAAFuBfTbBfSpAAFKAAAQAAAYBfYbBfXpAAFKAAAQAAAYBfjhBfcDAABmBfiVBfhbBfgpAAFKAAAQAAAYAADYAAB0Bf2ZBfnnAABqBfvhBfsLBfrlAADiAAFEBfuDAABmAAASBf1DBf0LBfzlAAFqAAFEAAB0AAB2BgGLBf7hBf6XAAFcAACiBf_DBf-dAAFiAABKBgFnBgEXBgDlAAEMAAD-AACiAAB2BgSDBgJhAABmBgRrBgQpBgPlBgOXAAEMAACiAAEoAAAaAABQAAASBg5ZBgWnAABqBg4FBgnhBgeHBgbDAAFQBgdLAACmAAACBgkLBghXAAFcBgjpAAEIAAAQBgmDAAFQAAACBgtHBgsLBgrDAABEAACoAAB0Bg3DBg2LBgxXAAFaBg1VBg0jAAD8AAGEAAAcAAB0AACoAAA4BiXFBhihBhVHBhCnBg_LAAHKBhBDAAB2AAACBhMDBhFXAAHyBhHdAAG0BhLVBhKjAAD8AADwAADMBhULBhPXAAFcBhTbBhSpAAFKAAAQAAAYAAACBhdXBhYLAAFcBhcbBhbpAAFKAAAaAAAYBhhVBhgjAAD8AAGEAAAcBh-HBh3nBhyLBhndAAB4BhpXAAE-BhrDAABEBhxjBhwpBhvVAAD8AADYAAAaAADwBh2pBh1rAAEcAAHeAAAaBh9LBh8pBh7bAAFKAAAYAAAQAAB0BiQLBiLXBiClAAEMBiKDBiJVBiIbBiHpAAFKAAAaAAAYAAAgAAD-BiPjBiOVAAD8AAAcAAGEBiWDBiVpBiUbAAFKAAAYAAAaAAACAAA4Bk8BBk7ZBjSFBitHBienAABgBimLBihDAABEBijrAABQBildAABKAADSBishBiprAABQBirdAABKAADSAAB0Bi_LBi0DBixnAABgBizdAAIEAADSBi2nAABgBi6hBi5dAAH6AADSBi-dBi9lAAIAAAD-AACSBjFDBjChAABmBjEnAABgAAB0BjHnAABgBjRdBjQhBjPVBjObBjNpAAGsAAAQAABCAADcAAB0AADSBj4HBjZhBjWLAADIBjYDAABmAAASBjznBjoDBjdLAABEBjfrAAEyBjnbBjmjBjjXAAEGBjllAAEEAAEsAADkAABuBjyjBjrrAAEyBjxLBjuXAAEGBjwlAAEEAAHEAAASAAGQBj3DBj2LAABEAAB0AAB2BkonBkTLBj-hBj9dAAHoAAEmBkCDBkBdAAHmAAEmBkSXBkRVBkQbBkPjBkOdBkNlBkMpBkLrAADsAAGoAAGOAAD-AAEmAAGQAADoAADcAAEkBknDBkWhAABmBkmVBklbBkklBkjXBkidBkhjBkgpBkfrAADsAAEqAADqAADkAAEmAAEkAAEoAADoAADcAAASBkyDBkxdBkuLBktlAAFqAAFEBkwhAABmAAB0AAB4Bk6LBk5hBk4dBk3lAADiAAFEAAB4AAB2AAASAABwBm-FBm9ZBluHBlZnBlGhBlDDAAB2BlFLAAHKAAACBlQLBlJDAABEBlPVBlMXAACiBlOlAAFEAAHGAADcBlYDBlXVBlUXAACiBlWlAAFEAAEsAADcAAACBlhDBlcLAABEBlghBlfdAABKAADSAAB0BlthBlsLBlrbBlqVBlnXAAAABlpdAABKAADSAADcAABCAAACAACoBmWDBl9hBlynAAB2Bl8dBl7VBl2LAAIEBl6bBl5pAAGyAAAQAABCAADcAADSBmDLBmCVBmBdAAIEAAEeAADcBmVVBmUnBmTXBmSbBmRdBmQjBmPlBmOpBmNrAADsAAEiAADqAAEgAADkAAEeAADoAADGAAB0AADcBm8LBmphBmoVBmfnBmeXBmdbAAEQAADoAADGBmnbBmmXBmldBmkjAAICAAGYAADSAADGAABCAADcBm7nBm6VBm5XBm4bBm3dBm2jBm1lBm0pBmzrAADsAAGoAAHwAAD-AAHuAAEeAADoAADGAADcAACoAAACAABwAAA4BqPTBpEBBn_HBneZBnFFAACUBnZhBnKDBnJnAADWAACqBnYnBnXLBnOdAABIBnUVBnRXAADGBnTjAAIyAAD0BnWlAADiAAI0AAASAACqBndLBncDAABEAAGGAABcBn-nBnzhBnmDBnjdAACSBnllAAD-AAIYBnsFBnpdAAB4BnrlAAFEAAIYBnyLBnxVBnwjAAIyAAD0AADYAAASBn9LBn6FBn3dAAB4Bn5lAAFEAAIYBn8DAABEAAGGAABcAACqBoXFBoWnBoDZAACUBoPLBoKhBoHdAADUBoJbAAI4AAAYBoOpBoNbAAI4AAAYAAAaBoVhBoSDAAB2BoUbAAI4AAAYAABcAACqBo3DBo2nBorZBochAADWBoqLBoplBogXAAFuBoojBonVBokbAAJCBomdAAFiAAJEAAAWAAD0AAHgAABcBoxhBowlBovXAAHGAACiAAHgBo1LBo0XAAFuAACiAABcAACqBpDLBpChBpBnBo-ZBo9lAADiAAHgBpAlAADiAAHgAACqAAGGAAASBqOFBphHBpgnBpTZBpOhBpLDAAB2BpNLAAHKAAACBpSLBpRDAABEAABmAABcBpZhBpWLAAHKBpYDAAB2AAACBpfLBpepBpdDAABEAABmAAAaAABcAACqBqHLBqGnBprhBpoZBpnlAADiAAEEBpqlAADiAAEEBqFDBp6ZBpvXAAFaBp5VBp4jBp3lBp0bAAIIBp2dAAIEAAIaAAEEAAD0AAAcBqEVBqDjBqCpBqBbBqAlAAIWAAEEAAAYAAAaAAD0AADYAABmAACqBqNDBqMhBqLnAAB2AACqAABcAAACAAA4BtFZBr0FBrznBqqHBqfhBqWDAAB2BqYLAAHKBqeVBqbXAACiBqdlAAFEAAEMAADcBqpLBqiDAABEBqoVBqlXAACiBqnlAAFEAAEMAADcAABcBraLBq5hBqulAADiBq4BBq3VBq2XBqzDAAB2Bq1bAAEQAADoAAEMAADcAAEEBrVBBrEDBrDVBrCbBq_lAAIIBrBXAAFaAAEMAADoAADcBrUXBrTVBrSbBrRdBrQjBrPlBrOpBrNrAADsAAGoAAD6AAD-AAD0AAG0AADoAADcAAHyBrZDBrYXAAFaAADGAABmBreDBrdhAAB2AABcBryBBrxhBrwVBrvXBrudBrtbBrsjBrrlBrqpBrprAADsAAH4AAD6AAH0AAD0AADoAAH2AAHqAADcAABcAAACAACqBsWHBsVnBsQhBsPBBsELBr7lAADiBsDVBsCXBr_DAABEBsBbAAEQAADoAAEMAADcBsODBsHlAAD-BsNVBsMXBsLdAACSAAEOAAEMAADcAAASAAA4BsUDBsTLAABEAABcAAGGAACqBtEBBtDnBsuhBstlBscLAADiBssDBsrXBsqbBspVBsodBsnjBsmpBslrAADsAAHiAAD6AAD0AAEmAADcAADoAAEkAAASAAHgBtCDBtBLBtAlBs_XBs-bBs9VBs8dBs7jBs6pBs5rAADsAAHiAAD6AAD0AAEmAADcAADoAAEkAAHgAABcAAGGAACqAAA4AABwCm-PCObNB8cJBzRfBwCTBtNZAABwBufFBt-HBtRBAAA4BtTnAACqBtphBtWDAAGGBtYLAABcBtalAAHgBtcXAAEkBtebAADoBtgVAADcBtidAAEmBtkjAAD0BtmpAAD6BtorAAHiAADsBtrlAAHgBt9LBtuDAAASBtwXAAEkBtybAADoBt0VAADcBt2dAAEmBt4jAAD0Bt6pAAD6Bt8rAAHiAADsAADiBuAnAACqBuGhBuDDAAGGBuFLAABcAABEBuIBAAA4BuULBuLDAAASBuTlBuOVAADcBuQXAAEMBuSdAAEOAACSAAD-BuelBuXVAADcBuZXAAEMBudDBucbAADoAAEQAABEAADiBuhnAACqBvrHBu8LBu5DBumBAAACBuohAABcBuqVAADcBusXAAHqBuudAAH2BuwbAADoBuyjAAD0Bu0lAAH0Bu2pAAD6Bu4rAAH4AADsBu7hAABcAAB2BvehBvDBBvADAABmBvCXAADGAAFaBvVDBvGXAAHyBvIVAADcBvKbAADoBvMdAAG0BvOjAAD0BvQlAAD-BvSpAAD6BvUrAAGoAADsBvXVAADcBvZbAADoBvdlBvcXAAEMAAFaAAIIBvqlBvhBAAEEBvjVAADcBvlXAAEMBvpDBvobAADoAAEQAAB2AADiBv3hBvuLAABcBv2DBvxVAADcBv1XBv0lAAEMAAFEAACiAABEBwBDBwALBv7VAADcBv_XBv-lAAEMAAFEAACiAAHKAAB2BxOBBwFFAAA4BwzHBwOLBwJDAAACBwLhAABcBwNnAACqAAB2BwQnAACqBwshBwTDAABmBwfZBwWVAADYBwYjAAD0BwapAAAaBwcbAAAYBwelAAEEAAIWBwrXBwiVAAAcBwkjAAD0BwmlAAEEBwqbBwpdAAIaAAIEAAIIAAFaBwwZBwvlAAEEAADiBwylAAEEAADiBw1nAACqBxDZBw-hBw5LAABcBw7pAAAaBw9DAABmAABEBxCLBxBDAAACAAB2AAHKBxJhBxGLAABcBxIDAABmAABEBxNDBxMLAAACAAHKAAB2ByUHBx9FBxeDBxTLAAASBxVhAAGGBxXnAACqBxbZBxalAAHgAADiBxdlAAHgAADiBxgnAACqBxsZBxnhBxkLAABcBxmXAACiAAFuBxplAAHgBxrXAACiAAHGBx8hBxvLAABcBxxlAAHgBx7XBx0jAAD0Bx2VAAAWBx6bBx5dAAJEAAFiAAJCAAFuAADWBx_nAACqByTZByILByDhAABcByHDByGbAAAYAAI4AAB2ByOhByLpAAAaByNbAAAYAAI4BySdByRbAAAYAAI4AADUAACUBy2ZByXnAACqByjhByaLAABcByeFBydDAAGGAABEByidByhlAAIYAAFEAAB4ByxDBysFBynLAAASBypVAADYByrjAAD0AAIyBywdByvlAAIYAAFEAAB4By1dBy0lAAIYAAD-AACSBzQFBy9hBy6LAABcBy8DAAGGAABEBzNDBzAnAACqBzCLAAASBzMdBzHVBzGlAAI0AADiBzLXBzKjAAD0AAIyAADGAABIBzPnAACqAADWAACUB35TB1WBBzVFAAA4BzXZAABwB0nHB0ADBzbLAAACBzvhBzenAACoBzgVAADcBziXAADGBzkbAADoBzmdAAEeBzojAAHuBzqlAAD-BzspAAHwBzurAAGoAADsBzxVAADcBz7nBz0bAABCBz2XAADGBz4dAADSBz6jAAGYAAICBz9XAADGBz_bAADoAAEQB0ahB0VLB0EVAADcB0GnAAB0B0IXAADGB0KbAADoB0MdAAEeB0OjAADkB0QlAAEgB0SpAADqB0UrAAEiAADsB0XVAADcB0ZdAAEeAAIEB0mnB0ddAADSB0fVAADcB0lLB0ibAABCB0kpAAAQAAGyAAIEAAB2B09nB02DB0rhAACoB0tLAAACB0vbAABCB0xVAADcB01XB00dAADSAABKAAAAB08LB05hAAB0B07dAADSAABKAABEB1RhB1ILB1BDAAACB1DVAADcB1HXB1GlAAEsAAFEAACiB1QDB1LVAADcB1PXB1OlAAHGAAFEAACiAABEB1VDB1ULAAACAAHKAAB2B1YZAABwB3CFB2dHB1unB1lDB1eLAAASB1ghAAB2B1idAAB4B1klAAFEAADiB1ndAAB4B1rLB1qhAAB0AABmB1tlAAFEAAFqB2ELB1xDAAASB2DhB10VAADcB12bAADoB14lAAEoB16XAAEkB18dAAEmB1-jAADkB2ApAADqB2CrAAEqAADsAABmB2ahB2XDB2IXAAEkB2KVAADcB2MbAADoB2OjAAGQB2QdAAEmB2SlAAD-B2UpAAGOB2WrAAGoAADsB2ZdAAEmAAHmB2cdAAEmAAHoB29hB2knB2hDAAB2B2jLAAB0AABEB2wDB2njAAGQB2vrB2qLAAASB2uXB2tlAAHEAAEEAAEGAAEyB28LB27rB20bAABuB22jAADkB26XB25lAAEsAAEEAAEGAAEyAABEB3BLB3ADAAASAABmAADIB3oHB3XLB3SDB3RnB3IdAADSB3KhAAB0B3MVAADcB3ObAABCB3QpAAAQAAGsAABgB3WhB3VnAAB0AABgAABmB3jDB3inB3fhB3cdAACSB3elAAD-AAIAB3hdAADSAAH6AABgB3nnB3mdAADSAAIEAABgB34nB3xLB3shAAB0B3wrB3vdAADSAABKAABQB33DB32rB31dAADSAABKAABQAABEAABgB5_BB5aZB39FAAA4B4zhB4YHB4HLB4CDAAACB4EpAAAaB4GbAAAYAAFKB4NXB4KjAAGEB4MVAAAcAAD8B4XlB4QDAAD-B4SVAAAgB4UbAAAYB4WpAAAaAAFKAAEMB4gnB4bLAAB0B4dpAAAQB4fbAAAYAAFKB4mLB4jpAAAaB4lrAAHeAAEcB4ydB4xXB4wDB4rjAADwB4tpAAAaB4vVAADYAAD8AABEAAE-AAB4B5BHB46XB43VAAAcB45jAAGEAAD8B5ALB49bAAAYB4_pAAAaAAFKAAFcB5VnB5MDB5FLAAACB5LXB5IbAAAYB5KpAAAQAAFKAAFcB5UXB5TdB5QVAADMB5SjAADwAAD8AAG0AAHyB5ZLB5YDAAACAAB2AAHKB5-nB5dFAAA4B5vhB5qHB5hDAACoB5jLAAB0B5pXB5mVAAAcB5ojAAGEAAD8AAFaB5sLAAB0B5uDAACoAABEB55HB50LB5zDAAACAAFQB54XB53pAAAQAAEIAAFcB59DB58LAAACAACmAAFQAABqB7XHB6wFB6fZB6QLB6FDAAASB6PhB6IrAABQB6KpAAAaB6MlAAEoB6OXAACiAAEMAABmB6chB6ZDB6UnAAB2B6WXAACiB6YlAAD-AAEMB6bdAABKAAFiB6eXAACiAAFcB6vnB6ohB6jDAAB2B6lLAAB0B6nlAAFEAAFqB6sLB6rDAAASAABmB6ulAAFEAADiAABqB7WZB7VnB6-LB61hAAB0B69DB64VAADYB66bAAAYB68pAAAQAAFKAABmB7MhB7FDB7CbAAAYB7EpAAAQAAFKB7LXB7IbAAAYB7KpAAAQAAFKAAFuB7UXB7TdB7QVAADMB7SjAADwAAD8AAGAAAFcAABgAACUB8NZB7unB7lhB7cLAAB0B7kDB7fpAAAQB7jXB7ibAAAYAAFKAADGAABEB7tDB7sLB7pbAAAYB7rpAAAQAAFKAADIAABmB8GhB8FFB74LB7zpAAAaB73dB72rAAHeAAEyAACMB8EDB8DdB78pAAAaB8CXB7_jAADwB8BVAADYAAD8AADGAACMAABEAABgB8MDB8LFB8KLAAASAADIAABgAABmB8bFB8WhB8VnB8SLAAB0B8UDAAB2AABEAABqB8aDB8ZLAAASAADIAABmAACUCGiTCCpfCAABB9nFB8iZAACUB8knAABgB8-hB8nLAABsB87HB8qDAABmB8slAAEEB8uXAADGB8wbAAESB8yVAAEUB80dAAEeB82jAAF2B84pAAF6B86rAAG6AADsB89DAABmAABEB9UHB9BlAAEEB9TLB9EDAAASB9GXAADGB9IbAAESB9KVAAEUB9MdAAEeB9OjAAF2B9QpAAF6B9SrAAG6AADsAADiB9eLB9XDAAASB9ZjAAF2B9dXB9clAAEMAAD-AAEAB9mDB9hjAAF2B9lXB9klAAEMAADiAAICAABEB_HHB-QDB-BLB9shAABmB9uZAACcB9wnAAGqB9yXAADGB90dAAEeB92VAAFwB94bAAFsB96jAAFmB98lAAEEB9-pAAFoB-ArAAG6AADsB-DhAABmB-HnB-GrAAEyAADmB-JXAADGB-NZB-MrAADAAADmB-PlAAEEAADiB-mZB-TnAABqB-VrAADAB-lhB-YpAAAaB-adAABIB-cVAADYB-eLAACwB-gXAADGB-ibAAAYB-klAAEEAAIWAAB2B-wnB-pdAACMB-vLB-shAAB0B-ulAAEEAAIGAAIEB_GhB_DLB-0XAADGB-2VAAFgB-4bAAGCB-6dAAEeB-8jAADkB--lAAEEB_ApAADqB_CrAAG6AADsB_FXAADGAAFaAAB2B_dnB_KZAABqB_UDB_NLAAGqB_PhAABmB_TXB_SrAAIeAABQAACiB_cLB_XhAAB0B_bXB_adAADQAABKAACiAABEB_rZB_mhB_hLAACwB_jpAAAaB_lDAABmAABEB_qLB_pDAACcAAB2AAHKB_3hB_0LB_vDAABmB_zrB_yXAAIeAACiAABQB_2DAABmAABEB__DB_-LB_9XB_8rAAIeAABQAACiAAHKAAB2CBYhCArLCAEZAACwCAqHCAbFCAIDAAASCAKnAAB0CAMbAAGCCAOlAAEoCAQVAAFgCASXAAIqCAUdAAIwCAWjAADkCAYpAADqCAarAAEqAADsCAdnAAB0CAhDCAgdAAG0AACeCAjbAAGCCAlVAAFgCApXCAorAAIeAACgAAEYAAAkCBXDCBEFCBDHCAwnAAB2CAyZAAFQCA0XAAHyCA2bAAGUCA4lAAD-CA6VAAGWCA8dAAG0CA-jAAGQCBApAAGOCBCrAAGoAADsAAAkCBSnCBRHCBIdAACSCBKZAABqCBMXAAHyCBOVAAIkCBQbAABCAAEYAAAkCBWHCBVrAAGoAACgAAAkAAACCB6nCB5HCBcZAABqCBkFCBflAAFECBjLCBiDAAASAAIKAADiCBwDCBtLCBoVAAIkCBqXAAImCBsbAABCAAEYCBvpAAAQAAG2CB4LCB3lCB0VAAIkCB2pAAAQAAGyAAIKAAACAAAkCCoHCCTFCCGZCCDLCCADAAASCCCrAABQAAIMCCFrAABQAADmCCOLCCJDAAASCCNlCCMdAAEOAAC0AAIKCCSlCCRdAAEOAAHoAADiCCnLCCmDCCZZCCYrAACaAACgCCldCCcVAAIiCCiXCCflAAEMCChrAAIeAACgCCkbAAA6AAEYAACeAAB2AAGuAAAkCFhBCEILCDLFCCuDAAASCC-HCCxZAACUCC1nCC0lAAFEAAD2CC9lCC4VAAA0CC6hAAEoCC8dAAEeAAC4AAD2CDKhCDBnAAB0CDDZAACUCDFjAADkCDJXCDIlAAHQAAD2AAIQAAByCD3HCDgDCDPZAACcCDdnCDShAAB0CDUVAAFwCDWdAAEeCDYXAADGCDabAABCCDcjAAGYAAIQCDfdAAEeAAC4CDqZCDnnCDkpAAAQCDmrAADAAAD4CDpdAABIAAC4CDynCDthAAB0CDxlCDwpAAAQAAGyAAD2CD2hCD1dAAEeAAC4AAB2CEHnCD6hAAB0CEGDCD9ZAACcCD_bAABCCEBVAAFwCEFXCEEdAAHOAABKAAAAAAByAAHMCFEHCEhFCEMZAACUCEWnCEVhCEQDAAB2CESbAABCCEUlAAFEAAD2AABcCEghCEflCEaVAAA0CEcDAAD-CEedAAEeAAC4AAD2AABcCFDhCE0DCErnCEmZAADWCEodAACSCEqlAAD-AAD2CExZCEuXAADGCEwdAABIAAC4CEzlAAD-AAD2CE-ZCE9nCE4dAABICE6pAAAQCE8rAADAAAD4AAI6CFCnCFBXAADGAAFaAAI6AABcCFSnCFRDCFQhCFJFAAB2CFLZAADWCFPXCFOdAADOAABKAACiAABcAABECFgFCFfhCFeDCFXZAACUCFZjAAGQCFdXCFclAAHGAAD2AAIQAABEAABcAAHMCGhHCF-FCFxLCFmDAAASCFwhCFpnAAB0CFtZCFsrAABQAAD4CFvlAAEoAAD2AABmCF9hCF8DCF1nAAB2CF5ZCF4lAAD-AAD2CF7lAAD-AAD2AAACAABcCGgnCGTLCGChAAB0CGSDCGPZCGGVAADYCGIbAAAYCGKpAAAQCGMjAAGYCGOrAACaAAD4CGRpAAAQAAGsAABmCGfDCGehCGbZCGYjAAGYCGalAAD-AAD2CGdrAAGoAAD4AABcAAACAABgAAAkCLsfCJrBCHoFCHDHCG2ZCGxLCGqDAAASCGsrAABQCGupAAAaCGwdAABKAADeCGznAABgCG1XAACiAADgCG4nAABgCG-LCG7DAAASCG9rAAG6AABaCHChCHBrAAG6AABaAABeCHVLCHGDAAASCHIhAABsCHSZCHLpAAAaCHRdCHOjAAF2CHQVAADYAAHaAADeCHUnAABgAABoCHnDCHYhAABmCHkZCHbpAAAaCHjXCHidCHfjAADwCHhVAADYAADuAADeAADgCHmnAABgAABeAABECI2HCIbLCIEDCHtnAAGqCH7ZCHwrAACaCH6XCHzVAACCCH1jAACGCH3pAAAaCH5bAAAYAADyAADgCIDdCICXCH_jAACGCIBrAAG6AABaAADgAABOCIMnCIHrAAEyCILZCIKbAAAYAADyAABaCIWZCIVhCIQpAAAaCISrAAG6CIUbAAAYAADyAAB2CIahCIZrAAG6AABaAAB2CIjnCIerAAEyCIiZCIhbAAAYAADyAABaCIrhCImDAABmCIqZCIpbAAAYAAHAAACQCI1ZCI0XCIzdCIwVAADYCIylAAEEAAAoAADeAADgAABeCJqZCJVLCJInCI7hAAB0CI9DAAGqCI_VAADYCJBbAAAYCJHXCJGdCJFjAADwAAHaAADaAAAmCJOhCJLpAAAaCJNrAAHeAAEcCJUDCJTdCJSrAAHcAAEcAAB4AAB2CJlnCJkDCJZbAAAYCJbVAADYCJdhAABmCJjXCJidCJhjAADwAADuAADaAAAmAABECJphCJoDAABmAABEAAHKAABYCLrHCKeFCKFDCJwLAAASCJ8hCJ1ZCJ0dAABKAADeCJ3nAAB2CJ7dCJ6rAAGoAABaAABOCKAZCJ_XAACiAADgCKEnCKDdAAB4AABOAABeCKVhCKULCKPZCKKrAABQCKMVAADYCKOdAABKAADeCKRnAAB0CKTrAAEqAABaAAACCKZnCKYlAAFEAAIKCKdZCKcdAABKAAC0AADWCLMnCLLZCK4LCKjhAAB0CKlVAADYCKnbAAAYCK3XCKyDCKxdCKsjAACGCKupAAAQCKwrAACaAADyAADaCK2dCK1jAADwAAGeAADaAAAmCLKDCK_hCK8bAAAYCK-dAACSAADaCLBVAADYCLJXCLEbAAAYCLIdCLHjAADwAADuAADaAAAmAAACAACUCLgDCLfdCLWLCLVZCLSVAADYCLUbAAAYAAI4AACUCLehCLdZCLcXCLbbAAAYAAI4AADgAACUAAGuAACeCLqhCLpLCLoZCLndCLmbAAAYAAI4AACeAACUAAACAAB2AAAkCNKHCMvZCMSLCL1FCLyDAAASCL0XAACiAADgCMDnCL4hAAB0CMCXCL7VAADYCL9bAAAYCMBdCMAjAADwAAD8AADaAADgCMRdCMMDCMLXCMIVAACCCMKrAACaAAD4AADgCMQhCMPrAAHeAAD4AAB2AAC4CMuhCMXFCMWdAABKAADeCMlnCMkXCMjdCMcDAACSCMeVAADMCMgbAAAYCMijAADwAAD8AADeAADgCMtdCMsXCMrDCMqrAAGoAAD4AAI6AADgAAC4AABcCNJnCM0FCMzrAAEcAABaCNCLCNBrCM4hAAB0CNADCM_dCM8VAAIiCM-pAAAQAAEIAABOAAFQAABaCNIDCNHhCNGrAAGoAABaAABcAACQAABqCOaBCOFZCNsLCNbnCNQhAAB0CNaDCNTbAAAYCNVVAADYCNZXCNYpAAAQAAFKAAAmAAByCNrdCNqXCNlhCNgpAAAaCNkFCNjbAAAYAAFKAAHMCNpDCNoFAAASAAHMAAByAADgAAC4COEhCN3nCN2DCN1XCNybAAAYCN0pAAAQAAFKAADgAABECODdCOCXCOBDCOAFCN9pAAAaCN_bAAAYAAFKAAHMAABEAADgAAC4AABcCOZnCOQLCOPrCOKhAAB0COODCONFAAASAABYAAByAABaCOYDCOXrCOWhCOVFAAB2AABYAABcAABaAABEAABqAAAkCgFJCYILCS_TCQCfCPPZCO0DCOjBAAACCOxHCOmFAACQCOohAABcCOqdAACICOsXAAHqCOupAABkCOwnAABqAACKCOzFAACQAABSCO2hAABcCPMHCO9BCO6FAACUCO8lAAEEAAGSCO_nAABqCPBpAABkCPLFCPKlCPFVAADcCPHXAACiCPJbAABiAACEAAB-AAB2CPOnAABqAACWCPtHCPWDCPTBAAACCPVdAAH2AABMCPYhAABcCPgBCPdnCPcdAACMAABMCPflAAEEAAB-CPklCPjXAAEMAAHsCPsnCPrFCPoVAADcCPqXAAE-AAHsAAGSAAB-CPvhAABcCQBFCP2nCPzDAAI6CP1dAADQAABMCQADCP5VAADcCP7bAADoCP_XCP-lAAEMAAAuAACEAACWAABSCRUBCQhZCQeHCQHDAAACCQJFAACUCQThCQMVAADcCQObAABiCQQnAABeCQSXAADGAACECQVdAABICQXVAADcCQdnCQabAABiCQcrAADAAAGMAAB2CQgFAACUAABSCQ3HCQkDAAACCQohCQnXAADGAAHsCQwFCQtnCQsdAAB4AABMCQvXAADGAAHsCQ2lCQzVAAAgCQ1XAADGAAHsAAGSCRTFCQ6DAAACCRGhCQ9nAAGuCQ_VAADcCRBbAADoCRFXCRElAAEsAAAuAACECRSnCRJbAADoCRLVAADcCRRXCRQlCRPdAADUAABMAAAuAAEuAACWAABSCSeHCR3ZCRiFCRZDAACQCRdnCRchAABeAABmCRfbAABiCRhXAACiAACECRyDCRldAACICRnXAAHqCRxnCRqhAABeCRsbAABiCRupAABkCRwVAADcAAH-AABgCR2hCR1nAABeAABgAABmCSRFCR8DCR7dAAH2AABMCSGnCSFhCSAVAADcCSCbAADoCSElAAFEAAAuAABmCSQhCSJVAADcCSLbAADoCSPXCSOlAAEsAAAuAACEAABmCSVDCSUdAAH2AABMCSdhCScrCSblCSaXAAEsAAHsAAF8AAC6AABmCS-FCS9nCSmZCSjDAACQCSlhAABeAABmCSwhCSpbAADoCSrVAADcCSvXCSulAAEsAAAuAAEuCS8DCSzbAADoCS1VAADcCS7XCS6lCS5dAAHCAABMAAAuAAEuAABmAACYAABSCVHfCToBCTXHCTEDAAACCTSFCTNZCTInAABgCTKpAAD6CTMlAAEEAAB-CTPnAABgCTRlAAEEAAB-CTUhAABcCTWlAAEEAAGSCTnFCTgZCTbDAAACCTdhAABcCTfnAABgAACWCTiDAAACCTkhAABcCTmnAABgAACWAABSCUuHCUHDCT4FCTzZCTunAAI6CTwpAAD6CTylAAH0AAB-CT1nAAI6CT3lAAH0AAB-CUGdCT7hAABcCUFXCT-VAACCCUApAAA-CUClAAH0CUEnAAJIAAAyAAF-AAF4CUhFCUWZCURnCUMhAABcCUOXAACiCUQlAAFEAAHGCUThAABcCUVdAABKAACKCUYhAABcCUgnCUblAAFECUfXCUepAAD6AAGcAAHGAADWCUjhAABcCUtnCUsZCUrlCUoVAAI0CUqjAAD0AAGeAAGSAACUAAB2CVGZCVFFCU6DCUzpAAD6CU1nAAI6CU5lCU4dAAI-AACKAAB-CU8hAABcCVEnCVDlCVAjAAD0CVCVAAI0AAGeAAD-AACWAABSAAC8CWrBCWIZCVtFCVaHCVNDAAACCVVnCVQpAAIgCVSXAACiCVUlAAFEAAEMCVXXAACiCVZdAABKAACKCVcDAAACCVkhCVfpAADqCVhnAAGuCVjbAAA2AAFKCVsnCVrXCVopAAIgCVqbAAA2AAFKAAHyAACWCWHHCV8hCVxDAAACCVzlAAEgCV7XCV6dCV3jAADkCV5VAAAcAAD8AAEOAAEMCV-DAAACCWGXCWFdCWCVAAAcCWEjAAGEAAD8AAGKAAIuAABSCWcHCWRhCWQnCWNDAAACCWPrAAEiAAC6AABqCWTDAAACCWbFCWanCWZXCWYpAAIsAAEIAAHsAABqAAFQCWqFCWpnCWghAAGuCWiDAAACCWoXCWnrCWmpAAIsAAEIAAC6AAHsAABqAABSCXlHCXKFCXBZCW4DCWxdAABKCW3nCW0XAACiCW2lAAFEAAEMAACKCW-nCW7XAACiCW9lAAFEAAEMCXAdAABKAACKCXJnCXGDCXFdAAB4AABMCXIrAAEcAAC6AABqCXkZCXjnCXYDCXXXCXWdCXRhAACSCXTVAACCCXVjAACGAAD8AAF4AAF-CXihCXhrCXglCXdpAADqCXfbAABuAAFKAAF8AAF0AABmAABgAACUCYHFCYGZCYFnCX2DCXrhAAB2CX1XCXubAAFYCXwVAAFeCX0lCXzpAAHSAAFKAAA0AADGCYEhCYDXCYClCX7jAADkCX9pAADqCYBbCYArAABuAAG6AAFKAAEEAADGAABmAACYAAC8AABSCdGZCa9FCZGBCYNTAACUCYdfCYUHCYRnAABgCYTlAAEEAAB-CYahCYXpAAD6CYZDAABmAABECYcnAABgAAB0CYvHCYonCYhXAACiCYnhCYkDAAB2CYmlAAFEAAEMAAFcCYuhCYrXAACiCYtdAABKAACKAAB0CY7hCY6DCYzpAAGyCY1nAAB2CY5dCY4lAAIGAAB-AACKAABECZFnCZEXCY_pAAIgCZDDCZCbAAA2AAFKAABEAAFcAAB0CaMHCZnnCZUTCZLfAABqCZRhCZODAAB2CZQrAABQAAFkCZTrAABQAADmCZehCZXDAAB2CZbfCZadAABKAAFiCZdXAACiAAFuCZkfCZhXAACiCZjlAAFEAADiCZmXAACiAAFcCaBTCZ4fCZ3hCZspAABkCZ2lCZvDAAD-CZxVAADcCZzXAACiCZ1bAABiAACEAAB-AAB0CaAhCZ_DCZ8bAABiCZ-XAACiAACEAAGqAAB0CaLhCaGDCaFlAAD-AAB-CaKfCaJdAABKAACKAAGqAAB0CaufCaZTCaQnAABqCaYhCaTpAABkCaXlCaWDAAFQAABEAAB-AAB0CatDCaihCadnAAB2CahlCagdAAIGAACKAAB-CasnCaljAAD0CarVCaqXCapdAAIOAAEeAADGAAIyAAB0AABECa2TCa1nCa0hCazDAAB2AABEAADIAACYCa8DCa7hCa6nAAB2AACYAADIAABECb1TCbUfCbTHCbIBCbFhCbEDAABmAAASCbHnAABqAAB0CbKnAABqCbShCbNpAABkCbRlCbQDAAD-AAASAAB-AAB0AABSCbqBCbpHCbghCbfDCbadAABICbcXAADGCbenAADWAACKAAASCbonCbjVAADcCblbAABiCbnrAADAAADmAAB0AABSCb0nCbzhCbyHCbxDCbwrAAGoAAF0AAASAABSAABsAABgCcbfCcaHCcBBCb8hCb7DAABmAAASCcAnCb_lAAEEAADiAAB0CcNhCcMDCcHnCcGdAACSAAF4CcLdCcKlAAD-AAB-AACKAAASCcZnCcYDCcXXCcUVCcTdAAIOAAF4CcWjAAD0AAGgAAF-AAASAAB0AABSCc7BCcshCcrHCcqDCchlAAD-CcpXCckjAAEACcodCcnVAAAcAAD8AAEOAAEMAAASAABSCc6HCc5XCc4dCc3lCcyVAAAcCc2DCc1jAAGEAAD8AAASAADiAAGAAAFcAABSCdFhCdEnCdDHCdCDCdBlAAD-AAF8AAASAABSAABgAABsCfAhCedHCdwBCdXfCdMDAABmCdWXCdPTAADGCdTnCdSFAABgAAASCdVlAAEEAAB-AAHsCdjTCdgDCddnCdcdAACSAABMCdfXAADGAAHsCdiXAADGAAHsCdvnCdoDCdnrAAGoAAC6CduFCdtXCdspAAIsAAEIAAHsAAASAABqCeGfCd9TCd8XCd1DAAHyCd3lAAEMCd7nCd6FAAE-AAASAAB-AAHsCeFDCeEFCeBnAAB2CeDlAAD-AAB-AACUAACcCeWFCePDCeKnAAB2CeOTCeNlAAD-AAB-AABqCeVTCeUnCeTrAAEcAAC6AAGqAACcCecTCebDCearAAGoAAC6AAASAACUCe_FCeuBCetDCeinAAB2CekfAABmCesTCenVAADcCerlCeqXAAHGAAHsAAB-AABqAABECe-TCe5fCeyVAADcCe4XCe1lAAEMCe3bAADoAAAuAAHsCe9DCe8nAAB2AACYAABEAAC8AABSCfwFCfvnCfWfCfNHCfGBAABgCfKTCfJrAAEcAAC6CfMrAAEcAAC6CfTTCfSrCfRXAAIeAAHsAAC6CfVBAABgAAC8CfuTCffHCfcBCfbdAAB4AABMCferAAEcAAC6CftBCfsrCfjbAADoCflVAADcCfrXCfqlCfpdAADUAABMAAAuAAEuAAC6AADIAACwAAB0CgEHCf9fCf2BCf1lAAEEAADiCf8TCf7lCf6XAAEMAAHsAADiAACUCgDBCgCTCgBXAADGAAHsAACwAABsAABSCj_TCiUfChRBCgyHCgjZCgMFAACUCgaDCgPhAABmCgXLCgSdAABICgUXAADGCgWnAABqAACKCgZnAABqAAB0CgcrAADACgenAABqCgihCghlAAEEAAB-AAB2CgnnCgmdAACMAABMCgthCgqDAABmCgsXAADGAAHsCgxLCgwXAADGAAHsAAB0Cg2ZCg1FAACUAABSChQFCg5nAABgChLLChEhCg9bAAGCCg_VAAFgChDXChClAAEMAAAuAACEChKDChJXChIlAAEMAAB-AAHsAACWChPhChODAABmAABEAAB0AABSCh3hChiZChhFChgHChXDAAFQChZnAABqChfLChcXAACiChebAAGCAACEAAACAAAkAAA4Ch2HChnDChmdAAG0AABMCh1LChunChtFChsXAAE-AAHsAAA4ChwbAAGCCh0XChzlAAEMAAB-AACEAAACAAAkCiBnCh6ZAABqCiAHCh_FCh-XAAE-AAHsAAA4AAAkCiTDCiSLCiRFCiMZCiLHCiIXAACiCiKdAABKAACKAAAkCiQXCiPlAAEMAAB-AAHsAAA4AAB0AACoCjmBCjFHCiwZCiZFAACUCijhCieDCidnAADWAACqCiinCihrAADAAAD4AACqCivLCiuDCindAABICitnCiqXAADGCisrAADAAAD4AACKAAGGAABcCjEnCi_hCi2DCi1dAACSAABMCi6FCi5dAAB4AABMCi-LCi9XAADGAAHsAAASCjDLCjCdAAEeAABMAABcAACqCjlFCjknCjJZAACUCjVhCjMDAAB2CjULCjPbAAI4CjTlCjSjAADkAAISAAD2AABECjjLCjiDCjZbAAFYCjbVAAFwCjhlCjgXCjfdAADUAABMAAEuAAAuAAByAABcAACqAABSCj-FCj9HCj8nCj5ZCj2DCjthAAB2Cj1LCjwdAABKCjyXAACiCj0rAABQAAD4AABcCj4rAABQAAD4Cj7rAAEcAAC6AACqAAAkAAA4ClffClOBClNZCkoFCkJHCkGnAABgCkIdAABKAACKCkZDCkULCkNpAAFoCkPnAABgCkTdCkSlAAIAAAB-AACKCkWhAABmCkYnAABgAAB0CklhCkkLCkjdCkebAAHYCkglAAIACkinAABgAAB-AADeAABECknnAABgAACWClMHCk9DCkshAABmCk4LCk3dCk2XCkxVAACCCkzjAACGCk1lAAEEAAAoAADgAADeCk8nCk7rAAEyAADmAAB0ClFnClArAAEyClEhClDdAACMAADeAAGMClLhClKdClJlAAEEAAB-AACKAAB2AABSAABwCleZCldFClcHClVDClUdAABKAADeClZnClYXAACiAADgClbdAABKAACKAAAkAAA4AABwCm9ZCmQHClnFClmnCllXAACiAADgAACqCmPnCl-hCl9XCluDCltdAACSAADeCl8BCl7LCl2bCl1lCl0rAABuAAD4AAD2Cl6dCl5pAADqAAFKAADaAAASAAA4AADgCmODCmNLCmMXCmLdCmEVAACCCmKlCmJrCmIjAACGAAD8AAD4AAAoAADeAADgAABcAAGGAACqCm8FCmpDCmonCmlLCmkXCmXbAAFYCmjdCmahAAB2CmirCmdVAAFeCmhlCmgpAAHSAAFKAAAoAADyAADaAADgCmnhAAB2AABcAACqCm7hCm6LCm5nCm4XCm3lCm2rCmxbAABuCm1dCm0pAADqAAFKAADaAAD4AAD2AADgAACqAABEAAByAABSAABwDGgHC1JTCswfCobZCngBCnFFAACUCnHrAADACnPhCnKDAABmCnMdAABICnOpAAEIAABACnfLCnaNCnTdAABICnVXAADGCnZbCnYpAAEIAABAAAA8CncnAABqCnelAAEEAAB-AADmCninAABqCn4NCnlJAABwCnvhCnsFCnpDAAFQCnrLAACwAAACCnurAAEKAACgCnxrAAEKCn3LCn2DCn1FAAASAACgAAIMAADmCoGhCoBXCn8DAAHyCn-FAACiCoAlAAEMAAB-CoFbCoEpAAEIAAAQAABCCoaLCoRDCoOJCoLXAAHqCoNdAACIAACKCoQpAAEIAAAQCoZFCoUXAACiCoYbCoXpAAEIAAAQAABCAAB2AAB0CsnNCpiBCofXAADGCohdAAEeCpHLCowhColFAABsConDAABmCovbCoqlAAEECouVCotjAAD8AACOAAAeAAA8Co8FCoznAABgCo1lAAEECo7bCo6VCo5jAAD8AACOAAAeAAA8Co-lAAEECpGDCpFbCpEVCpDjAAD8AACOAAAeAAA8AAIGCpXhCpKDAABmCpWFCpVbCpOnAABgCpQlAAEECpUVCpTjAAD8AACOAAAeAAA8AAFaCpbFCparAAG6AADmCphDCpgjCpfrAAG6AADmAACOAAFaCrIFCqVhCpsXCpnDAAHyCppJAAEkCprLAAIqAAACCp2dCpvnAAB4CpxJAAEmCpzDAAG0Cp1LAAIwAAACCqCJCp5DAAGGCqBbCp8lAAHgCqAVCp_jAAD8AACOAAAeAAA8CqUbCqLDCqGlAAD-CqKVCqJjAAD8AACOAAAeCqTLCqOlAAEoCqSVCqRjAAD8AACOAAAeAAACAAA8CqtJCqYXAAEkCqmLCqbdAAEmCqlbCqeDAAASCqglAAHgCqkVCqjjAAD8AACOAAAeAAA8CqodAAEmCqsjCqrrAAHiAADmAACOCq7LCqwDAAASCq6lCqzXAAEMCq1dAAEOCq5bCq4pAAFKAABAAAA8AAIKCrHlCq-XAAEMCrGjCrBdAAEOCrFbCrEpAAFKAABAAAA8AACOAADiCr8JCrhLCrWDCrNXAAHqCrPdAAH2CrVbCrShAABcCrUpAAFKAABAAAA8CrYhAABcCrcdCrbnAACqAAB2CrgpCrfbAAFKAAA8AABACr3DCrshCrlXAAHyCrndAAG0CrrbCrqpAAFKAABAAAA8CrwXCrvlAAEMAADiCr2jCr1bCr0pAAFKAADqAAFOAACOCr7bCr6pAAFKAAHSAAHWCsaDCsHhCsAXAAHyCsGbCsDdAAG0CsFpAAFKAABAAAA2CsVLCsQXCsLnAAImCsPpCsObAAFKAAA2AAIgCsUbCsTpAAFKAAIgAAA2CsZpCsYbAAFKAAA2AADqCsmLCshhCsgbCsfpAAFKAAIgAAA2CslpCskbAAFKAAA2AAGyAAACCsrnCsqdAADQAABMCsvXCsulAAEMAAB-AAHsCxoNCv1JCtuFCs1BAAA4CtJLCs4DAAASCtIhCs7ZAABwCs9XAAEkCs_dAAEmCtHbCtClAAEoCtGVCtFjAADuAACOAAAeAAA8AABmCtjhCtaDCtNXAAEkCtPdAAEmCtRrAAGoCtZbCtUlAAD-CtYVCtXjAAG8AACOAAAeAAA8CtcdAAEmCteXAAEkCtirCthnAAEcAAHmAAFkCtldAAEmCtnXAAEkCttjCtsrCtrnAAEcAAHoAADmAACOCumLCuNBCtyDAAACCt0ZAABwCuAhCt3XAADGCt_VCt6dAAEeCt-bCt9jAADuAACOAAA8AAAeCuCdAAEeCuEXAADGCuMbCuLlCuKpCuJVAAA0AAAeAABAAAIGAAA8CuPZAABwCuhDCuSXAAHqCuUdAAH2CugbCuflCuepCuZhAAD-CudVCucnAAH8AABgAAAeAABAAAIAAAA8CulhCuknAAB0AABgAABmCvQBCu7hCu2DCurXAADGCutdAAEeCu1bCu0VCuxZAABwCuzjAAGeAACOAAAeAAA8Cu4ZAABwCu6XAADGAAFaCu9ZAABwCvNDCvAXAADGCvMjCvDdAAEeCvLbCvKpCvJVCvIlAAA0AADiAAAeAABAAAA8AACOCvPdAAEeAAIECviDCvXhCvUrAAGoCvWZAABwAAHUCvZZAABwCvhdCvgrCvfjCvenAADSAABgAADkAADmAAH6CvkZAABwCv0hCvzpCvybCvxdCvwVCvvjCvurCvtnAADSAABgAAFkAAFmAAFeAAIEAAHWAAFoAABmCwpBCv4dAAEeCv6XAADGCwQLCwPjCwOrCv_ZAADACwNVCwKhCwDFAAEqCwFDAAGeCwJbCwIlAAA0AAD2AAA8CwMlAAA0AAD2AAAeAAD4AACOCwohCwnjCwWDCwVVAAGeAAAeCwcFCwbrCwanAAEcAAC4AAD4CwmZCwlVCwkbCwjpCwilAAA0AAD2AABAAAA8AAAeAAFaAACOAABcCw5FCw0hCwvDCwulAAD-AAD2CwzLCwyrAAEqAAD4AAACCw4LCw3DAAASAABmAABcCxhLCxgnCw9hAAB0CxfDCxSZCxNVCxGXCxDbAAAECxFpAAAKAAD6CxMjCxLbCxKlAAAqAAD2AAFOAACOCxRlCxQrAACaAAD4AAAiCxepCxdVCxcbCxXXAAAGCxbjCxalAAH8AAD2AACOAAA2AAI2AAD6AABmAABgCxnDCxmhCxlrAAGoAAD4AABcAAACCzkZCyRBCyMnCxtFAACUCx9hCxwDAADWCx0JCxzLAABeAAASCx2XAADGCx8jCx5dAABICx7rAADAAAD4AACOCyJJCyGLCyBDAAACCyDdAABICyFrAADAAAGMCyIrAADAAADmCyLrAADAAAD4CyQJCyPdAABIAACKAACqCzFFCyynCyfDCyWhAAB2CycJCyZLAACQCybrAABQAADmCyerAABQAAD4CyhrAABQCyxJCywLCylXAACiCyndAABKCyvbCyqlAAFECyuVCythAABeAABmAAAeAAA8AAFkAAD4CzEJCy5LCy2XAACiCy4dAABKAACKCzDhCzCDCy9XAACiCzBbCzAlAAD-AAB-AABCAAGqAAB0AACqCzjnCziJCzbLCzYDCzLXAAHqCzNdAACICzXpCzWbCzVlCzShAABeCzUVAAB8AAAeAAF8AAA8AABACzahAABeAABmCzhhCzgDCzfrAAGoAAF0AAASAABsAAA4AABgC06JC0FBC0CnCz1hCzsDCzrdAACSAABMCzwFCzvdAAB4AABMCz0LCzzXAADGAAHsAAASCz5LCz4dAAEeAABMCz9FCz8rAAEcAAC6C0BDC0AXAADGAAHsAAASC0EXAADGAAHsC0jFC0KnC0JrAAEcAAC6C0aLC0ZXC0YlC0XdC0QDAAHqC0WbC0VpC0UhAAEsAABmAAAQAAAYAABMAAB-AAHsC0ihC0hDC0gbC0flAAD-AAB-AAAYAAGqAAB0C0xLC0wpC0vXC0ulC0trC0qDAAHqC0shAAEsAABmAAC6AAF8AAHsAAAaC05DC04hC03pC02rAAGoAAC6AAAaAABsAAASC1InC0_FC0-lAAFEAAD2C1HBC1GpC1FlC1EXAADGAAHsAAD2AAAaAAA4AACqDA3JC6mfC3XNC10FC1PBAAA4C1fLC1SDAAASC1UhAABcC1WnAACqC1eZC1ZXAACiC1dbC1clAAHgAAHGAADKAADWC1xhC1iDAAGGC1wXC1lZAACiC1nlAAHgC1vVC1udC1rnAAB4C1tjAAJAAACkAAFiAAAiAAFuC1zrAAHiAADmC2SLC19BC14DAAACC16hAABcC18nAACqAAB2C1_hAABcC2PDC2MbC2LZC2ElAAH0C2KVC2HXAAAEC2JjAAISAACOAAAiAACUC2OnAACqAAI4C2RnAACqAAB2C2sBC2phC2WDAABmC2gZC2dbC2alAAEEC2cjAAISAACkC2fnAACqAAFYC2oXC2nbC2mpC2lVAAECAAFeAAHSAAHWAAFaC2rrAAG6AADmC3GDC27hC2ydC2xZAAIoAACUC26bC25ZC22jAAISC24lAAD-AACkAACUAAA8C3BbC3AjC2_ZAAISAACUAADkC3FrC3EnAACqAAI4AABuC3WZC3VbC3ShC3RVC3QdC3NlAAIUC3PjAAISAACkAAFiAAFwC3UjAAISAADkAAFsAACUC5TnC4IFC31ZC3cBAABgC3kDC3fhAAB2C3hLAAI6C3jrAABQAADmC3mXAACiC30LC3pdAABKC3rrAABQC3zbC3ulAAFEC3yVC3xhAABcAAHGAAAeAAA8AAFuC33BAABgC4BLC36DAAI6C4AXC3_pC3-VAAAIAADYAAAaAAHsC4FhC4EDAAB2AACcC4HrAAEcAAC6C4iBC4VhC4MDAABmC4SZC4PrAAEyC4RLAABcAAASC4ULAABcAAASC4bLC4YDAAACC4arAAEyAAGMC4fZC4erAAEyAADmC4hrAAEyAAC6C5SZC49DC4ohC4ndAACSAAF4C4sLC4rdAAJIAAF4C48XC47bC46VC45pC44jC43dC42lC41rAADsAADmAADiAAF4AADkAADqAAEUAAESAAF-C5RLC5AhAABcC5QXC5PVC5ObC5NpC5MjC5LdC5KlC5JrAADsAAGMAAGSAAF4AAGQAAGOAAESAAEUAAF-AAASAACUC6HZC5oFC5nlC5YBAAEEC5gLC5bDAAH0C5fbC5edAABKAACKAABCC5mhC5jDAAD-C5ldAABKAACKAAB0AAB-C5yBC5thC5slAAEEAAB-C5xLC5wDAAACAAB2AAB0C6GbC59hC58dC57lC54DAAD-C56LAABcAAASAAB-AACKC6FLC6EDC6DdC6ClAAH0AAB-AACKAAB2AAB0AABCC6XLC6MBC6LlAAEEAAB-C6WbC6VdC6UlC6RDAAH0C6ThAABcAADWAAB-AABMAAAYC6lhC6kbC6dBC6clAAEEAAB-C6jDC6idC6hlAAD-AAB-AABMAACcAAAYAAB0C-MNC71LC62FC6xrC6shAAEqC6uZAABQC6wnAAEcAABqC61XC60ZAACiAAEKAAIeC7sZC6_hC66rAAHeC6-XC69pAAGiAAC-AAIeC7hXC7SBC7LVC7EbAAFGC7KpC7HDAAACC7JnAAAOAAB2AAFKC7RjC7ObAAFSC7QpAAFUAAFKAAD8C7gnC7bVC7aDC7XbAAAEC7ZpAAAKAAFKAABmC7frC7eDAACaAABmAAFWAABgC7rbC7qlC7pVC7mDAAAqC7oBAAFMAABmAAAeAAEMAAFOC70BC7zrC7whAAEiC7yDAAACAAFQAAEKAACUC9bhC8WDC8BFC76nAAB2C8AZC79XAACiC7_rAABQAAIeAABqC8DrAAGoC8VXC8UZC8TbC8KBC8JVAAFGAAFWC8QdC8PVC8OnAACSAABgAAFWC8SlAAD-AAEOAAFIAAEKAAIeC88BC8ZFAAA4C8xZC8qXC8hbC8eVAAFGC8gjAAFSAAD8C8ppC8mVC8lnAAAOAAFYC8ojAAFUAAD8AAFKC8wbC8vVC8ulAAFMAAEMAAAeAAFOC87bC86VC85pC84XC83nAAAOAABqAAFaAAEIAAFeAAHWC9IFC9HXC9GdC9BZAABKC9FrC9EnAAB4AABqAAEKAAFiAAFuC9aZC9ZbC9YdC9XVC9WXC9VjC9UpC9TlC9SrAADsAAFkAAFqAAFoAAFmAAFuAAFwAAFiAAFsAACUC9vBC9uXC9lZC9gFAAA4C9kbC9jVAAFGAAFgAAGCC9tpC9snC9pFAAA4C9rVAAAOAAFgAABqAADqAAFcC-LDC-KrC-JdC96FC95XC92ZAABKC94nAAB4AABqAAFcC-IXC-HZC-GVC-FbC-EjC-DlC-CpAADsAADqAADiAADkAAGCAAFgAACUAAFcAAGAAADmAABmDAiZC-hFC-enC-VhC-SrAABQC-UXAACiAAIeC-bLC-YXAACiC-arAABQAAIeC-dXAACiAAFcC-gdAABKAACKC_zBC_IhC-7nC-qlC-nDAAD-C-pLAAEgAAASC-6XC-vDC-udAACSAAEOC-5VC-4LC-zbAAGIC-3dC-2rAAEiAAFIAAA8AAASAAAiAAEMC_HlC_GbC_FVC_ADAAD-C_EdC_DLAAEgAAASAACKAAIkAABCAAB-C_eLC_LDAAACC_dnC_cXC_bVC_abC_ZdC_YjC_XpC_WlC_VrAADsAAGMAAGSAAGOAAGQAAGKAAGUAAGWAAIuAAB2C_ynC_xDC_wXC_vbC_uVC_tdC_sjC_rpC_qlC_prAADsAADmAADiAADqAADkAAGAAAFgAAGCAAFcAAASAAB0DAhnDAMhDALXC_6DC_5rAAGoAAF0DAKLDAJpDAIVDAHbDAGlDAFdDAEjDADrAADsAAF0AAF2AAF4AAF8AAESAAEUAAF6AAASAAF-DAgLDAfDDAeXDAdpDAcVDAbbDAalDAZdDAYjDAXrAADsAAF0AAF2AAF4AAF8AAESAAEUAAF6AAF-AABmAABsAABgDA2nDAnFDAmrAAEcAAC6DA1BDAwhDAvrDAsDAAGoDAuLAAEiAAASAAC6DA0LDAzDAAACAAFQAACwAACUAABqDEVfDC4ZDBjBDBAFDA9rAABQDA_XAACiAADgDBiXDBDrAAG6DBhbDBMhDBHlAAEEDBLVDBKpAAECAAC-AAAiDBgLDBVNDBUVDBRDAAAEDBTpAAECAAC-AADcDBXlAAEEDBfnDBeVDBdDDBcdAACMAADeAAGMAAAiAAB-AADmAADoAADgDBnFDBmXAACiAADgDC3NDCGhDCFbDCEVDB7DDByLDBvnAAB0DBxrAACaAACgDB6dDB5XDB2rAAGoDB4nAACSAACgAADgAADeDCDLDB-nAAB0DCCdDCBpAAGiAAIsAACeAAACAADcAADoDCiDDCPLDCObDCNVDCMXAAAEAADgAADcAADoDChbDCgVDCfnDCeXDCdpDCcjDCbdDCalDCZrAADsAADmAADiAADeAADkAADqAADgAAGuAADcAADoDC2LDC1nDC0VDCzbDCyXDCxpDCwjDCvdDCulDCtrAADsAAIMAAIKAADeAAHuAAHwAADgAADoAADcAAB2AAACAAA4DEUNDDjBDDibDDPhDC-DAABmDDGFDDBnAABgDDFVDDErAAG6AABaAADcDDOVDDNdDDMXDDLpAAECAABkAADgAABOAADcDDbLDDaVDDVnDDUdAACMAABODDZpDDYXAAECAADgAABkAADcDDhXDDgdDDfnAACMAABeAABOAADgAABiDETFDD6hDD5bDDuDDDpnAAB2DDtVDDsrAAGoAABaAADcDD4LDD3VDD2dDDznAAB0DD1rAAEqAABaAABOAADcAAACAABiDEGDDD9LAAASDEFbDEEVDEDdDECnAAB4AABeAABOAADcAABiDESLDERbDEQpDEPVDEOnDENXAAAIAADgAADWAADcAABkAABiAAACAACUAABwDFzZDFyXDEZFAACiDFJNDEwLDEvdDEurDEfhAAHeDEtVDEiDAACaDEsBDErbDEqjDEplDEopAADsAAD6AAD2AAD0AADoAABmAADcAAD4AADeDFIhDE3DDE2dDE1rAAGoAAD4AADeDFHBDFGbDFFVDFEdDFDjDFCpDFBlDFArAADsAAD4AAD2AAD6AAD0AADeAADcAADoAAACAABcDFxnDFwBDFdhDFclDFbbDFQDAAD-DFaVDFZpDFYdDFXjDFWrAADsAAD4AAD0AADeAAD6AADcAADoAAD2DFvLDFuDDFtVDFsbDFrdDFqjDFppDFolDFnrAADsAAD4AAD2AAD6AAD0AADeAADoAADcAAGGAABcAAA4AACqAADgDGfNDGKLDGJrDGIdDF7FDF6nAAB4AABqDGHpDGGVDGFXDGEnDGBDAAAMDGDhAAB0AAFQAABqAADgAADcAABkAABOAABaDGehDGPDDGOrAAGoAABaDGdFDGcrDGbdDGaVDGZpDGYXDGXnAAAIAABqAADgAABkAADcAABOAABaAACQAABcAABwDTQFDNXBDIiTDHRfDGmZAACUDHKNDGthDGqDAABmDGsLAABsAABEDG7LDGwDAAASDGynAABgDG2XDG1lAAEMAAD-DG6jDG5VAAD8AAAeAACODHJDDG-nAABgDHCXDHBlAAEMAADiDHIjDHHbDHGpAAFKAADqAAFOAACOAABEDHMnAABgDHQXDHPlAAEMAAB-AAHsDH9JDHUNAAA4DHonDHXZAACUDHbLDHabAAI4AAAYDHfhDHeDAAB2AABEDHnrDHmpDHlXDHkbAAI4AAAYAAHsAAAaAAC6DHqZAACUDH8bDH3hDH2VDH1jDH0pDHxDAAGeDHzLAADuAABEAAAQAAGYAADYDH7LDH6DAAACAACWAAB0AAAYDIbNDIODDILhDICnAAB2DIKjDIFVAAGeDIJlDIIXAAHGAAAeAAAiAAD0DINLAAASAABcDIaLDIZhDIYjDITVAAGgDIXlDIWXAAHQAAAeAAAiAAD0AAByAABEDIhnDIeZAACUDIgbAAI4AAAYAACqDKwJDJFfDImNAAA4DIonAABgDIyZDIthDIspAAGsAAAQDIxLDIwDAAACAACWAAB0DJAhDI_bDI-pDI9VDI8jDI5DAABmDI7LAABcAABEAAGYAADYAAAQAAAYDJELDJDDAAACAACWAAB0DJvhDJINAAA4DJeZDJPnDJMDAAB2DJOLAAGuAABEDJddDJcVDJbbDJalDJVDAAIGDJZLDJYpAAG2AAAQAABEAAB-AABCAAIkAACKDJunDJtXDJspDJrrDJqVDJpdDJmDAAB2DJoLAAGuAABEAABMAADYAAC6AAAaAAHsAABqDKXLDJyDAAACDJ0NAAA4DKWnDKVXDKGZDKFVDKEbDKDdDKCjDKBpDKAlDJ_rAADsAAGoAAD-AAGmAAGkAAG0AAGwAAIcDKUpDKTrDKSVDKRdDKQbDKPjDKOlAADsAAD-AAGkAAAYAABMAADYAAC6AAAaAAHyAACWDKvDDKaNAAA4DKuZDKtnDKsXDKrbDKqVDKpdDKojDKnpDKmlDKlrAADsAADmAADiAADqAADkAAGAAAFgAAGCAAFcAAB0AACwAABEDMKfDLfZDLEhDLDdDK2DAABmDLCXDK5lAAIADLBVDK8rAAHUDLAbDK_pAAGsAAC-AADoAAAiAADgAADeDLWLDLRDDLQbDLJNAAASDLLnAABgDLPdDLOlAAIAAAB-AACKAADoDLVdDLUlAAIAAAD-AADeDLeDDLdbDLclDLbdAAIAAADeAADiAADoAABEDMJNDL0LDLzbDLkDAAASDLmhAABsDLyVDLxdDLwjDLvpDLurDLtnAABgAABoAABaAABkAAGkAABOAADcAABiDMIDDL3hAABmDMHbDMGVDMFdDMEXDMDpDMCrDMBjDMAlAADsAADiAADkAABaAABkAADgAABOAADcAABiAABEAABwDM-ZDMlhDMkdDMjXDMilDMhrDMSDAAIGDMWNDMVLAAHeAABEDMgnDMfVDMebDMdjDMcpAADsAAD6AAD0AADoAADcAACqAAD4AAD2AADgAADeDM9LDM8DDM7VDM6bDM5dDM4XDMtNAAASDM3nDM2jDM1pDM0lDMzrAADsAAD4AAD2AAD6AAD0AACqAADgAADeAADoAADcAAByAABcDNWNDNRhDNQdDNPrDNOXDNNpDNMlDNLbDNKVDNJjAADsAAD0AADcAABiAAD2AABkAADgAABaAABODNVLDNUDAAASAAByAABcAABwDPvTDOufDOJNDOIJDNjhDNeZAABwDNgDAAGGDNiLAABcAABEDN5LDNmDAAASDNoZAABwDNsXDNrlAAEMAAD-DN4jDNzdDNwnAACqDNyVAAD8AAAeDN3bDN2pAAFKAABAAAA8AACODOHDDN8ZAABwDOAXDN_lAAEMAADiDOGjDOFbDOEpAAFKAADqAAFOAACOAABEAAAkDOXZDOMnAABqDOQhDOPpAAEIAAAQDOWDDOVLDOUpAAEIAAAQAAB0AACWDOtXDOalAAEMDOihDOhVDOgnDOfdAADQAABMAAB-AAAiDOsLDOrnDOqDDOpVDOodAADQAABMAAAiAAD-AAB-AADiAAHsDPuJDPdLDPGNDOzDAAASDPFhDO2nAAB0DPEpDPDjDPCrDO7ZAABwDO9VAADuDPBlDPAXAAEsAAAeAAAiAAEyAAE2AAEwAABmDPcnDPNZDPKDAACQDPMhAABeAABmDPbXDPapDPZlDPYrDPThAAEsDPXDDPWbAAHAAAAYAABmAAC6AAEEAAAaAAHsAACYDPtDDPshDPpNDPojDPnpDPkXAAG-DPmVAAG8AAAeAAG4AAE2DPrnAAB2AACYAADIAABEAAAkDTPJDRgfDQlNDQKDDP1LAAASDP3hAAGGDQJbDQIjDP7ZAAISDQHpDQGVDQFdDQErDQDXDQClAADsAADiAADGAADAAABIAAFCAADEAADkAAE0DQkLDQNhAABcDQTZDQSbDQRjAAISAAGkAAE0DQjpDQibDQhVDQgdDQfXDQerDQdjDQclAADsAAD-AAGkAADAAADGAABIAAFCAADCAADEAABEDRfZDRIDDQ9nDQqLAAI6DQshAAB2DQ8VDQ7bDQ6jDQ5pDQ4XDQ3dDQ2lDQ1rAADsAADmAADiAAEeAADGAADqAADkAAE0AAFCDRHbDRGlDRFdDRCLAAI-DREhAAIGAAB0AACKAAB-AABCDReLDRLhAABcDRdnDRcXDRbVDRabDRZpDRYjDRXdDRWlDRVrAADsAAGoAAD-AAEeAAGkAAGmAAE0AAFCAADGAACWAABEAAC8DSeDDSHZDR4nDRlhAAB2DR3LDR2XDR1VDR0bDRzdDRyjDRxpDRwlDRvrAADsAAG6AAEEAAG4AAE2AAEeAAE0AAFCAADGAADIDSGdDSFNDSEXDSDrDR-LAAASDSChDSBlAAIGAAEEAADIAAEyAADGAACYAACMDSdNDScrDSbpDSadDSZXDSYVDSPLAAASDSXhDSWbDSVjDSUlAADsAAEEAAE2AADCAADIAAFCAADGAABIAADEAADAAAC8DTOLDTNhDS6ZDS1nDS0XDSzVDSypDSnNAAB0DSxbDSwlDSvdDSujDStrAADsAAG6AAE2AAEeAAEEAAE0AAG4AAFCAADGDS5NDS4rAAHeAAEyAACYDTMNDTLpDTKrDTJdDTIXDTHVDTGbDTFjDTElAADsAAEEAAE2AADCAAFCAADGAABIAADAAADEAAC8AABmAABEAAAkDaKNDXXJDVkZDUxnDTWfAACqDTYTAABwDUGBDTfhDTcLAAB0DTeDAACoAABEDTzLDTiDAAACDTyXDTxVDTwbDTvdDTujDTtpDTslDTrrAADsAAGoAAD-AAGmAAGkAAG0AAGwAAIcAAHyDUFDDUEXDUDbDUCVDUBdDUAjDT_pDT-lDT9rAADsAADmAADiAADqAADkAAGAAAFgAAGCAAFcAABEDUcLDUJhAAB0DUbDDUaXDUZVDUYbDUXdDUWjDUVpDUUlDUTrAADsAAG6AAEEAAG4AAE2AAEeAAE0AAFCAADGAABmDUwDDUvhDUuXDUtVDUsbDUrdDUqjDUppDUolDUnrAADsAAG6AAEEAAG4AAE2AAEeAAE0AAFCAADGAADIAABEDVHfDU0TAABwDU6hDU5bDU4pAAGaAAE4AAE6DVGDDVFLDU-BAAACDVEbDVDdDVClAAIYAAFEAAB4AAE0AAHKAAB2DVjBDVehDVLTAABwDVdXDVcdDVbrDVQLAAHeDVaVDVZbDVYjDVXlDVWpAADsAAE4AAFEAAE8AAE6AAFAAAEcAAB4AAE-DViLDVhDAAACAAB2AAHKAABgDWqBDWLDDV2nDVphAACoDVrLAAACDV1XDV0rDVvfAACqDVzTDVydAADSAABKAACmAABQAACiDWKbDWJpDV-fDV7hAABmDV9LAAACAAHKDWITDWBLAAACDWHhDWGVDWFjAAGeAAE8AAHIAAHKAABqAABWAABUDWpLDWchDWPnAAB0DWbbDWapDWTfAABcDWZTDWYVDWXjAADuAAE8AAHIAABqAABWAABUDWonDWnpDWgfAACqDWmTDWlXDWkdAADSAABKAACiAAFQAABWAAB2AABEDXWTDW7fDWunAACqDW0LDWzXDWylAAEMAAFEAACiDW6DDW5bDW4pAAFKAABWAABUAABEDXVnDXKLDXJpDXIrDXHXDXGlDXDhAAB0DXFdAADSAABKAAEEAACiAABQAABWDXUDDXTpDXSrDXRXDXQdAADSAABKAACiAABQAABWAABEAABgAACUDaJBDYcTDX9fDXmZDXdnAABqDXhhDXgpAAEIAAE4DXlLDXkDAACcAAB2AAHKDXwDDXrnDXqdAADQAABKDXvXDXulAAEMAAFEAACiDX8LDX3nDX2XDX1dAADQAABKAACiDX7pDX6bAAFKAABUAABWAABEDYbnDYWDDYFZDYChAADWDYELAACcAABcDYVXDYKhDYJlAAHGAAD2DYUrDYTlDYSpDYRdDYQLAAHOAABcAABKAABWAAD2AABQAACiDYaLDYZhAAB0AAByAABEAAHMDaIZDZdfDZGLDY1nDYihAAB0DYkDAAGqDY0VDYzbDYyjDYxpDYwXDYvdDYulDYtrAADsAAGoAAD-AADeAADgAAGmAAGkAADoAADcDZFbDY8hDY7VDY6pAAGiAAE4AADcDZEDDZDVDZCdDZBrAAHcAAEcAAB4AADcAAB2AADoDZcDDZJhAABmDZbnDZaXDZZbDZYVDZXpDZWjDZVdDZUlDZTrAADsAADmAADiAADeAADkAADqAADcAADoAADgAAHKAABEDaHnDZyhDZxXDZwlDZvrDZkLAAB0DZudDZtVDZsbDZrjDZqpAADsAAD6AAD0AADoAADcAADeAAD4AAD2AADgDaGLDaFDDaEVDaDbDaCXDaBdDaAjDZ_pDZ-lDZ9rAADsAAD4AAD2AAD6AAD0AADeAADgAADoAADcAAByAABcAAHMAABYAAAkAABS"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07097
