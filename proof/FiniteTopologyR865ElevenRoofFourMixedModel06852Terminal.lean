module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel06852MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [132], [257], [258], [513], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12291, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3078, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨535557, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨15520, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535712, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3728, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263174, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨795653, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263733, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6339, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275461, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055749, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1315845, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20485, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨589907, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨557096, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2440, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98328, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589973, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨327824, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573061, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1835200, ⟨[(2,6), (3,6), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572867, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨534533, ⟨[(2,6), (3,6), (2,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20582, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101350, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393222, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102952, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨568456, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10432, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2101253, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573576, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102704, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨295048, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557197, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557131, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨559365, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559555, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786592, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨592389, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592579, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534688, ⟨[(2,6), (3,6), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12880, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨592544, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601232, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598528, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨102024, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101000, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10403, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064966, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145734, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053264, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21078, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101846, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565320, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12616, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1122816, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨10246, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1124496, ⟨[(1,8), (4,8), (3,9), (4,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162832, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166024, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084552, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2166272, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1082624, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨397909, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561688, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1573030, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1576096, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594200, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1089792, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2133248, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1097864, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130056, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559520, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2382, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8520, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2646, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606294, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1607942, ⟨[(2,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100694, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2654286, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100942, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1605704, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133126, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12454, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541267, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨540677, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621445, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532483, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328984, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330008, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨197448, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16776, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163592, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114952, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328584, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115416, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨107080, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082904, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163912, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17040, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081416, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297496, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨115336, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99912, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130832, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295824, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4427, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨4493, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨1053000, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨294990, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨315467, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5123, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20675, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5317, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6149, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201413, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332293, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4757, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨168389, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299269, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168195, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101443, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299459, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4691, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨201219, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332483, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052675, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052869, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115030, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162774, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16982, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130774, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114997, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162741, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16949, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130741, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16685, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163501, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16718, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163534, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115278, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129998, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115245, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129965, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295766, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295733, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294957, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327766, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327733, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328526, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328493, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606352, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101640, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659784, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655363, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621635, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540867, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655557, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660048, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101904, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791184, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12485, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105536, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786437, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786627, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790920, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558339, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591363, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558533, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨591557, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595024, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨596112, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8755, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8854, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163883, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081387, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163982, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081486, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99635, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328784, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100661, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2613, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2349, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100909, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12686, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170960, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2166832, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨348243, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨2134056, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1686, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598166, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2138184, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1323, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1422, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨275616, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99883, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164659, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164758, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197419, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197518, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1587, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082163, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99982, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196659, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114923, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196758, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99734, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082262, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114163, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114262, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115022, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133712, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540774, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8491, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8590, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106902, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106803, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540968, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2623819, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨541232, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107051, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107150, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bq6NAphPASCJAHTTACshAAznAAIZAAAwAAcDAALFAABgAANBAAA2AAPbAACIAAXfAASHAABAAAURAAAuAAWXAABCAAEyAAZlAABGAAbXAABCAAEyAAebAACIAAqfAAhHAABAAAjRAAAuAApBAAmFAABEAAoXAABCAACiAAAAAAsVAACaAAyBAAvFAABEAAxXAABCAAACAAAAABrfAA2HAABAAA4RAAAuABIFAA7DAABgABBZAA-BAAE4ABAbAACAAADoABDVAACaABHBABGLAAB2AAAsAAEsABeBABTZABMDAAFEABOVAACaABQbAACAABSXAABCAAACABVVAACaABXbAADQABbDABaLAAAQAAAsABdXAABCAAACABgbAADQABiVAACaABqDABnZABmXAABCAAAGABpXAABCAAAGAADoACLZAB0FABvDAABgABxBAAE4ABzbAACAAADoAB2bAACAACCBAB5DAAFEAB7VAACaAB9pAAAyACBRACAXAABCAAACAABaACEVAACaACKRACHHAAASACJXAABCAAAGAABaACZFACODAABgACYRACRHAAASACVBACULAAB2AAA4ACXbAADQAAAAAAA0ACpBACoRACdHAAASACfVAACaAChbAADQAClDACkLAAAQAAA4ACnXAABCAAACAAA0ACrXAABCAAEyAD-ZADLFACwDAABgACyBAAE4AC0bAACAADKnAC_HAC4fAAC0AC6RAAASAC8VAACaAC-pAACUAACwADBLAAAaADDVAACaADJRADGfAAA0ADIjAAGKAAGsAAHSAADoADNbAACAAD1nADmDADRBAAFEADbHADUfAAC0ADWRAAASADYVAACaADapAACUAACwADdLAAAaADflAAGOADlfADiRAAA0ADkXAABCAAG8AAFyADwHADpfAAC0ADrRAAASADtVAACaADvpAACUAACwADyLAAAaAD0XAABCAACiAD7BAD4DAAFEAD6XAABCAACiAD9XAABCAABOAFoFAEBDAABgAFlBAEunAEFLAAB2AEbfAEIHAABqAEaRAELVAACaAENbAABaAEPXAABCAERlAAEcAETdAADkAEVjAAEYAEXpAABIAEZrAADmAAA6AAAsAEdVAACaAEfbAADQAErRAEidAADkAEkXAABCAEmlAAGUAEorAADmAEqHAAASAAHIAEtpAABIAACwAFcfAFFHAEyRAAASAE0XAABCAE2VAACaAE4bAADQAE6LAAB2AE8dAAEKAE-jAAEIAFAlAABoAFCpAAEMAFErAADGAAA6AFZRAFIVAACaAFKXAABCAFMbAADQAFOLAAB2AFQdAAEKAFSjAAEYAFUlAAEcAFWpAAEeAFYrAAEaAAA6AFbLAAB2AAAsAFkRAFfXAABCAFhHAAASAFjLAAB2AAA4AAA0AFnbAADQAAAAAFqXAABCAHSBAHFDAGWnAFvLAAAQAGDfAFyHAABsAGCRAF1bAABaAF3VAACaAF5dAADiAF7lAAEcAF9jAAEYAF_pAABMAGBrAAEaAAA6AAAsAGFdAADiAGHVAACaAGRRAGKbAADQAGMlAAGWAGOrAAGEAGQHAAASAAHIAGTbAADQAGVpAABMAACwAG-fAGpHAGaRAAASAGcVAACaAGebAADQAGgpAAEMAGijAAEIAGkdAAEKAGmlAABoAGorAADGAAA6AG7RAGsVAACaAGubAADQAGwLAAAQAGydAAEKAG0jAAEYAG2lAAEcAG4pAAEeAG6rAAEaAAA6AG9LAAAQAAAsAHERAHBHAAASAHDLAAAQAAA4AAA0AHPfAHMHAHJRAAASAHLbAADQAACiAHOVAACaAAACAHRVAACaAAACAAEyANlhAJCnAIDDAHYFAABgAHaBAAA2AHcbAAC8AHuHAHffAABAAHnRAHiZAAC-AHklAABGAHmdAADwAAAoAHplAABGAHtZAHspAAEGAADAAAE8AHwLAACCAH6ZAHzlAABGAH5fAH2RAAA0AH4XAAGmAAG8AAFyAH8lAABGAICRAIBfAIAVAAEWAAAiAAFyAAAsAIFbAAC8AIfFAIIBAABEAISHAILfAABAAIPRAIOZAAC-AAAAAIRpAAEGAADAAIULAACCAIeZAIXVAAGkAIdRAIafAAA0AIcpAAEGAAGuAAHSAAAAAIvHAIifAABAAIsRAIlZAAC-AInVAAD0AIrBAIqXAAA8AAACAAAAAIupAAEGAADAAIxLAACCAI5BAI0lAABGAI4XAI3VAAAOAAAWAACiAJBZAI8VAAGkAJARAI_XAAGmAAACAAHSAAAAAK6FAJFDAABgAKfBAJsZAJfRAJKHAAEkAJMLAAB2AJefAJPVAAEWAJRbAAEgAJTXAAA-AJVdAAAoAJXjAAEEAJZlAABGAJbpAAEGAJdrAABiAAA6AAA4AJhbAAGQAJrfAJkHAABAAJmLAAB2AJoVAAEwAJqdAAAoAAIGAABaAKGfAJvHAABAAKDRAJyVAAEWAJ0bAAEgAJ2LAAB2AJ4XAAA-AJ6dAAEUAJ8jAAEEAJ-lAABGAKApAAEGAKCrAACmAAA6AKFLAAB2AAAsAKeRAKbHAKKVAAD0AKMbAADMAKOLAAB2AKQXAAA8AKSdAADwAKUjAAEEAKWlAABGAKYpAAEGAKarAACmAAA6AKdLAAB2AAA4AAA0AK5bAKofAKjHAABAAKlRAAEgAKnpAAEGAABMAKuRAKrHAADMAKtpAAEGAABMAK4VAK3ZAKyLAAAEAK0lAABGAK2XAAAOAABuAAA0AAGaAADoANOBAMTDALgZAK_LAAAQALHHALCRAAEiALEfAABAALGbAAAAAABaALJbAAAAALffALaRALNVAAEWALPlAABGALRXAAAgALTdAAEUALVjAAEEALXpAAEGALZrAACmAAA6ALcVAAEsALedAAEuAAIGAAA4AL6fALjHAABAAL3RALmbAAEgALoVAAEWALqLAAAQALsXAAA-ALudAAEUALwjAAEEALylAABGAL0pAAEGAL2rAACmAAA6AL5LAAAQAAAsAMSRAMPHAL-VAAD0AMAbAADMAMCLAAAQAMEXAAA8AMGdAADwAMIjAAEEAMKlAABGAMMpAAEGAMOrAACmAAA6AMRLAAAQAAA4AAA0AMvfAMWHAABAAMmVAMZRAAEWAMblAABGAMjbAMerAACmAMgXAAAOAMijAAEEAABWAMlXAAAOAACiAMqbAMpXAABeAAACAMuXAMtlAABGAAAWAAACANFRAM4HAMzVAAD0AM1bAADMAM3XAAA8AAACAM-bAM7rAACmAM9pAAEGAACSANAlAABGANEXANDVAAAOAAAWAACiANNbANIXAABeANMVANLlAABGAABuAAACAABaANSbANRrAACmAADmANkDANffANWHAABAANcVANZRAAEWANblAABGAAGUANelAABGAAAcANjRANilAABGAAGUAABaAADoAQpnAOwBANvDANqFAABgANsbAADoANupAABMAACgAOPFAN2ZANzbAAGQAN1pAABIAACgAOCfAN5HAABqAN_bAN8XAABOAN-lAAGUAAB4AOBpAABIAAAyAOELAAB2AOORAOLbAOIXAABOAOKlAAGUAAB4AONpAABIAAAyAAAuAOfbAOSLAAAIAOYHAOVfAACcAOXRAADMAAAuAOaXAABeAOelAOdVAAGiAAACAAB4AOvpAOoHAOjfAADcAOnRAOmXAAA8AACiAAAuAOqlAABKAOuXAOtVAAAOAAAWAAB4AACgAPMHAO3fAO0bAACcAO2pAADcAACgAPLRAPCZAO7bAACeAO9LAAAsAO_VAAD0APBlAAGYAAD6APIFAPFDAABgAPHbAADMAAAAAPKXAAA8AAEyAAAuAPSLAPPbAAAIAPRpAAHYAACgAP0FAPVDAABgAPnfAPcRAPZbAABaAPbZAAA0AAAAAPmbAPlVAPgXAAAOAPkZAPjlAAGiAAB4AAAsAAHSAAH-APzRAPyZAPxbAPwVAPtXAAAOAPvlAAGiAAB4AAHaAAIMAABYAAAuAQcZAQJRAP4fAAA0AQEDAQDlAQCXAP9bAABeAP_VAAAOAQBpAABKAACgAAG-AAFyAQIXAQHVAAAOAAHaAAG-AQbfAQWDAQVlAQUXAQPbAABeAQRVAAAOAQTpAABKAACgAAG8AAF6AQaXAQZVAAAOAAHSAAG8AAAuAQofAQnRAQiVAQhXAAAOAAEyAQmlAQlXAABuAAEyAAD6AAAsAABYASBZARSBAQxFAQuDAABgAQwbAAGQAACIAQ1DAQ0bAAAAAACIARRbAREHAQ5RAACeARDfAQ8XAABeAQ-rAADGARCVARBlAABoAAB4AAACAAAuAROVARHLAAAEARJXAAAOARNfARMlAAGiAAB4AAA4ARQXAABeAAACAACIASAbARnHARWRAACeARmfARjFARaDAABgARiVARdXAAAOARfLAAAEARhlAABoAAB4AAGcARlrAADGAADmAAAuARpLAAAEAR7FARsDAABgAR6VAR5fAR0RARxXAAAOARzpAACwAABMAR2XAAAOAR4dAAAqAAIGAAA4AAGcAR_fAR-XAABeAAB6AAA4AACIAAAwAdeHAW3fATgnASfBASIDAABsASKFAABqASMbAACcASOpAADcASeXASRRAAA8ASZTASUhAACMASWlAABoASYjAACoAABWASblAABoASdjAACoAABWAACiASrRASibAABaASkZAAA0ASqDASnFAABgASpXAAA8AAEyAAAAAStLAAA4AS9FASwDAABgASybAACcAS0pAADcAS8TAS7hAS4VAAESAS6ZAAAwAAAAAAH0AAGoAS_bAACcATBpAADcATZDATOTATLhATGVAAESATIZAAAwATKXAACMAAAkATNlAABoAAF2ATYZATRlAABoATXhATWXATVVAAAOAAAeAAG6AACgAAAaATfZATeTATdhAAAwAAH0AAGoAAAAAUqFATjDAABgAUjBAUCZATnRAAEkATpLAAB2ATrbAAGQATtpAAEMAUBhAT8TATxVAAESATzXAACMAT1dAAAoAT3jAAEIAT5lAABoAT7rAABiAAA6AT-VAAEwAUAdAAAoAAIKAACCAUMRAUJTAUGhAAAuAUILAAB2AACCAULLAAB2AAAaAUOLAAB2AUiTAUhhAUSXAACMAUUbAAEAAUWVAAESAUYdAAEQAUajAAEIAUclAABoAUepAAEMAUgrAADGAAA6AACCAAAaAUpbAUmRAADMAUopAAEMAABMAADoAWgBAVPRAU2ZAUvDAAEiAUxbAACeAUzVAAD0AU1XAAA8AAACAVCTAU5hAAAuAU7XAAA8AU_DAU-LAAAQAACCAVBVAAD0AAACAVEbAADMAVGVAAD0AVOhAVLDAVKLAAAQAAAaAVNXAAA8AAACAAAwAWBDAVqZAVTLAAAQAVVbAAAAAVphAVmTAVZVAAESAVbpAAAyAVdXAAAgAVfdAAEQAVhjAAEIAVjlAABoAVlrAADGAAA6AVodAAEuAAIKAACCAVsLAAAQAWATAV_hAVwXAACMAVybAAEAAV0VAAESAV2dAAEQAV4jAAEIAV6lAABoAV8pAAEMAV-rAADGAAA6AACCAAAaAWZXAWEVAAAOAWGbAABeAWQhAWJTAACMAWLpAAEMAWNjAACoAWPlAABoAAAWAWSpAAEMAWYTAWVjAACoAWXlAABoAAAWAACIAWfbAWcrAADGAWepAAEMAACSAACiAWwbAWtZAWkRAACeAWmLAAAEAWshAWpTAAEAAWrdAAAqAADkAACCAWvrAADGAABiAW2XAWzVAAAOAW1lAABoAAAcAABOAaNRAXyZAXDBAW8FAAEkAW-DAAEiAXAbAACeAXCXAAA8AACiAXFbAACeAXhnAXILAAAsAXYTAXLhAAAwAXRDAXOFAABgAXQlAAGYAAF2AXTlAAGYAXXFAXWjAAGAAAHqAAF2AXgDAXbFAABgAXdlAAGYAXfVAAD0AAAeAAGoAXlFAXkDAABgAADoAXxDAXoLAAAsAXwhAXtTAXslAAD4AAGUAXvXAAA8AABOAACCAADoAYuFAX1DAABgAYrBAYUnAX5LAAB2AX7bAADMAYTTAYMhAX_lAAD4AYBVAAD0AYDXAAA8AYFdAADkAYHjAADuAYJpAABIAYLrAADmAAA6AYOVAAD0AYQdAADkAYSrAADmAAHEAAAaAYWLAAB2AYqTAYphAYabAADMAYcVAAD0AYeXAAA8AYgdAADwAYijAADuAYklAAD4AYmpAAD2AYorAADyAAA6AACCAAAaAYtbAADMAAAAAZmBAZhDAZKnAYzLAAAQAY1bAADMAZJTAZGhAY5lAAD4AY7XAAA8AY9VAAD0AY_dAADwAZBjAADuAZDpAABMAZFrAADyAAA6AZIrAAGEAAHEAAAaAZMLAAAQAZgTAZfhAZQbAADMAZSVAAD0AZUXAAA8AZWdAADwAZYjAADuAZalAAD4AZcpAAD2AZerAADyAAA6AACCAAAaAZjXAAA8AZlbAADMAACiAaGnAZxLAZqbAAAIAZsVAAD0AZwDAZvdAAC6AAAoAAAAAaFTAZ8hAZ1bAACIAZ3VAAD0AZ7DAZ6lAAD4AAAiAAAAAaCDAaBrAaAXAAA8AAEyAABiAaEVAAD0AAEsAAAaAaIbAADMAaMDAaLXAAA8AABOAAAAAchnAbEBAarFAaSDAABgAaYZAaVbAAGQAaXpAABIAADAAaaLAAB2AaqhAahbAaeXAABOAaglAAGUAABuAanVAaklAAGUAamTAAGgAAAaAappAABIAACwAABmAaxDAaubAADoAawpAABMAADAAa_XAa4LAa1bAAAIAa3pAAHYAADAAa6VAAAOAa-pAa9lAABKAAAWAACwAbDVAbClAAGiAABuAAACAbKLAbHbAAAIAbJpAAHYAADAAbqFAbNDAABgAbdhAbUTAbRbAACIAbTZAAAwAAAAAbcVAbbbAbYXAAAOAbalAAGiAABuAAGoAAHkAbpTAboVAbnbAbiXAAAOAbmZAbllAAGiAABuAABmAAIEAAG0AAAuAcOTAb7hAbuZAAAwAbyVAbxlAAD6AAE8Ab0bAACIAb6DAb5lAb4pAABKAACwAAAiAAAAAcNZAcIDAcHXAcAVAAAOAcCbAABeAcGpAcFlAABKAAF2AACwAAG4AcMVAcLXAAAOAAG4AAG0AABmAcghAcbDAcalAcTVAAGiAcZXAcWbAABeAcYpAABKAACwAAG6AAFwAcfVAceXAAAOAAG6AAHkAAAuAc9BAc8ZAcpFAcmDAABgAcobAAGQAABaActDAcsbAAAAAABaAc7bAc4VAcxLAAAEAczXAAAOAc3TAc2lAAGiAABuAAHQAc6XAABeAAACAABaAAA0AdRFAdADAABgAdQbAdPVAdOZAdFLAAAEAdNTAdMhAdJXAAAOAdLlAAD6AABuAACCAAHQAAA0AAGaAABaAddZAdcbAdVLAAAEAdbTAdahAdZXAABeAABwAACCAAHQAABaAAA0AiELAexnAd4BAdjDAAAQAdlFAAB2AdnbAAAIAdppAAHYAdtVAdsXAAAOAACiAd3XAdyRAdxlAAB0AAAWAd2hAd1TAACEAAASAAD-AAACAd6bAAAIAd8pAAHYAemZAd_VAABUAeTRAeCfAAA0AeSTAeJDAeGFAABgAeIhAAAwAABAAeNFAeMhAAAwAABAAeRXAeQhAAAwAABAAAACAAECAelfAekhAebDAeYFAABgAeaTAAAwAAASAefFAeeTAAAwAAASAejXAeiTAAAwAAASAAACAAD-AACwAewDAepFAABgAetVAesXAAAOAAEyAevlAAB0AAAiAAAAAf5ZAfWBAe1FAAB2Ae3DAAAQAe5VAABUAe7bAAAEAe9pAAD8AfLRAfKXAfJlAfGTAfDfAABuAfFhAAB4AABAAfIfAABuAAECAAAWAAACAfVfAfUhAfTXAfSlAfRTAAB4AAASAAAWAAACAAD-AABaAfYbAAAEAfcFAfbDAABgAADoAfeVAABUAf4DAf3XAf2lAftRAfqhAflTAAB4AfnfAABuAfppAAD8AAECAfsfAABuAABAAf1fAf0TAfxhAAB4AfzpAAD8AAD-AAASAABaAAAcAAAGAADoAhXBAg6hAf9DAAAQAf_FAAB2AgTXAgCVAAAOAgEbAABeAgMfAgLlAgIRAABuAgKTAAB4AAASAAAWAgSRAgRTAgQlAAB4AAAWAAC0AAA0AgpfAgoVAgnbAgcRAgZpAACwAgbjAACuAADeAgmTAgflAAD6AgljAgipAACgAgkdAAAqAACQAABWAAASAACiAAACAg5RAg4VAgtlAAGiAg3TAg2bAg1jAgypAACgAg0dAAAqAACQAABWAACiAAC0AAACAAA0AhWTAhVRAg-DAAAQAhAFAAB2AhKXAhDVAAAOAhFbAABeAhJlAhIfAABuAABAAAAWAhUVAhTbAhSfAhPpAACwAhRjAACuAADeAABAAACiAAACAAC-AAAwAhtFAhaDAABgAhsbAhrVAhqpAhlRAhgfAACwAhkTAhjhAACgAABAAAC0AhphAhoTAACgAAASAAC-AABMAAEsAAAAAh_DAh-XAh9lAh4TAhzhAAB4Ah3RAh2fAABuAABAAAC-Ah8fAh7RAABuAAASAAC0AAGUAAEyAiDbAiCXAABeAAEyAAAAAmGBAkjnAi6FAiJDAABgAidZAiMVAAEwAiObAAGQAiQpAABIAiYRAiTfAAA0AiXTAiWhAAAwAABAAAECAichAibTAAAwAAASAAD-Ai5RAiufAihbAABaAijVAAGeAitTAimXAABwAiolAAGUAiqrAADmAishAAAuAAHEAAAaAi4TAi3hAiybAACIAi0lAAGUAi2rAADmAAHIAABAAAAaAAAsAjsDAjPZAi-bAAAAAjApAABMAjCVAAEsAjKRAjFfAAA0AjJTAjIhAAAwAABAAAECAjOhAjNTAAAwAAASAAD-AjrRAjgfAjTbAABaAjVVAAGaAjfTAjYXAAByAjalAAGWAjcrAAGEAjehAAAuAAHEAAAaAjqTAjphAjkbAACIAjmlAAGWAjorAAGEAAHIAABAAAAaAAAsAkMXAjvVAAAOAj9RAjybAABeAj8lAj1fAABuAj3pAABKAj7TAj6hAAB4AABAAAECAAAWAkFhAkETAkBbAABeAkDlAAB4AAAWAAASAkLfAkKlAkJpAABKAAD-AAAWAABAAkQlAkPVAAGiAAACAkcRAkVfAkUbAABaAACiAkbTAkabAkZhAACIAABAAACiAAEOAkihAkhTAkgbAACIAACiAAASAADsAl9ZAk4FAknDAABgAkpVAAEwAk3fAk2hAkzTAkubAAGQAkwRAAAuAkydAAAoAAIGAk1dAAAoAAIKAACCAAA4AlSDAlRfAlGRAk9VAAEsAk_bAAAAAlFhAlCTAAAuAlEdAAEuAAIKAACCAlQhAlPTAlKbAAAAAlMVAAEsAlOdAAEuAAIGAAASAACCAAA4AlmXAlVVAAAOAllfAlkhAlbTAlalAAB4AAAWAljdAlebAAAqAlilAlhRAABuAAASAAAWAAIKAACCAAA4Al8fAl7VAlwRAlvbAlspAACwAludAAAqAACQAACiAl6TAl5hAl4bAl1pAAAyAl3dAAAqAACQAACiAACCAAASAAACAAA4AmFfAmERAmDTAmChAAAuAACCAAAaAAAsAAA4AnYFAmJDAABgAm1RAmgfAmXbAmOnAABaAmWhAmRTAAAuAmVVAmUpAACwAABMAAHkAACCAmfTAmahAAAuAmenAmdZAAA0AAAAAACCAAGoAm0hAmpTAmonAmlbAACIAmnZAAAwAAAAAAA4AmznAmyVAmxbAmuXAAAOAmwlAAGiAAEOAAGoAAHkAAA4AABAAnPfAnOTAnDhAnCbAnBVAm8nAACIAm-XAAAOAnApAACgAABMAAHSAAH-AnNnAnMVAnLbAnIXAAAOAnKlAAGiAADsAAH-AAHSAACCAAASAnXhAnWTAnVnAnUbAACIAAH-AAA4AAASAABAAoyTAn9hAnqnAndZAAAwAnfbAACIAnpDAnklAnjXAAB4AAEyAnoRAnnfAAAuAAFyAAAsAAAAAn2DAn1fAnuRAAAuAn0XAnzdAnylAAB4AAGUAADkAAG8AAA4An8bAn7fAn6pAACgAABMAAA4AADoAodDAocnAoRRAoQfAoDZAAA0AoPrAoGbAABaAoKVAoJXAAAOAAEyAoOlAoNXAABuAAEyAAAiAABiAABAAobfAoaZAoZlAoWVAAGiAoYpAABKAAD-AAF2AAAsAABAAACCAopRAoonAonfAoiZAAA0AomVAolpAACwAAFKAAEsAABAAACCAoxfAownAovVAouXAAAOAAG8AAHSAACCAABAApYhApLDApKRAo_fAo-XAo5VAAAOAo7bAABeAo9lAABuAAAeAAG6ApJnApIZApHlApEVAAGiApGpAABKAAECAAFyAAAaAAA4AAASApXRApWVApRfApQXAAAOAAG6ApVnApUXAAAOAAG6AAA4AAHkAAASApgfApfRApenApdZAAA0AAAaAACCAAASAABABJLJA12HAulTAqYhApnfAABAAppRAAASAqRnApsZAAAwAqABApvDAAA2ApxbAACIAp5FAp0LAACCAp2VAACaAp4XAAB6AAAKAp7VAACaAp_XAp-pAAEGAACwAAACAqCbAACIAqKFAqJDAqGVAACaAqIpAAEGAACwAAAAAqMVAACaAqQDAqPpAAEGAACwAAAAAqXZAqULAAAaAqWbAACAAABaAAA0AsQLAqbZAAAaArhfAqeRAAASArABAqhDAAAQAq1FAqknAAA4AqmVAACaAqoXAAG6AqqbAADQAqsdAAFaAqujAAEIAqwlAAFyAqypAAEMAq0rAAFsAAA6Aq3pAAEMAq5bAADQAq_XAq8jAAEIAq-lAAEOAABWAACiArCnAAA4ArYFArVDArGXAADOArIpAAEMArKlAAEoArMbAADQArOVAACaArQdAAFSArSjAAEIArUrAAFoAAA6ArXbAADQAAAAAreDArdXArclAAEOAAGUAAEyArgbAADQAAAAArjRAAASAr5BAr4nArnDAAAQArxFArqbAAAIArsdAADkAruVAACaArwpAAHYAACwArzVAACaAr3XAr2pAAHYAACwAAACAAA0AsPnAsIFAsFDAr-XAADOAsAdAAFSAsCVAACaAsEpAAHYAACwAsHbAAAIAAAAAsKVAACaAsODAsNpAAHYAACwAAEsAAA0AsSRAAASAtcfAsznAsmDAsjFAsYBAABsAsapAADcAscbAACcAseXAADOAsgZAAC0AsiVAACaAAAKAslBAABsAAB2AsobAACcAsqZAAC0AsyFAsxBAsuVAACaAswlAAGUAAHWAAAAAADgAtLFAtADAs3XAADOAs7ZAs6bAACAAAB-As9VAACaAs_bAADQAAAKAtCbAADQAtKBAtJXAtGZAAEyAtIlAAEOAAB0AAB-AADoAtbBAtYDAtPZAAFEAtRbAADQAtTVAACaAtXXAtWlAAEOAAB0AAAKAtapAAEMAAC2AAB2AuinAuJBAtyDAtpFAtiZAAFEAtkXAADOAtmVAACaAtobAADQAAAKAtrZAAFEAttbAADQAtvVAACaAtxpAABMAACwAuCFAt5ZAt2bAACAAt4pAACUAADAAt7VAACaAt9bAADQAuBXAuAjAAH6AACuAAAKAuEVAACaAuIXAuHjAAH6AACuAAACAuVZAuMbAACAAuUFAuRDAuQpAACUAADAAuTpAACUAADAAAB2AuhFAueDAuZXAADOAubVAACaAudbAADQAAAKAugVAACaAAEsAAB2AukbAADQAABaAyvhAwcLAupfAABAAvzRAusZAAAsAvMBAuvDAAAQAvDFAuynAACCAu0VAAD0Au2XAAG8Au4bAADMAu6dAAFeAu8jAAEEAu-lAAF2AvApAAEGAvCrAAFYAAA6AvFVAAD0AvHbAADMAvLXAvKlAADsAAAWAAACAvmFAvhDAvQnAACCAvSVAAD0AvUXAADKAvWpAAEGAvYbAADMAvajAAEEAvcdAAFiAvelAAF0AvgrAAFQAAA6AvjnAACCAvlVAAD0AAEsAvonAACCAvqVAAD0AvyDAvtbAADMAvxXAvwlAADsAAAcAAAGAAEsAv1nAACCAwHBAwGZAv5DAAAQAwBFAv8rAABiAv-VAABUAwApAAD8AACwAwDpAAD8AwFVAABUAACwAAA0AwXFAwSDAwRZAwMrAABSAwOVAABUAwQpAAD8AACwAAA0AwWZAwVbAAAEAABaAAA0AwbZAwabAAAEAABaAAA0AxynAwffAABAAw9RAwiZAAC-Aw2FAwtDAwmBAAA2AwoVAAD0AwqbAAC8AwsXAADKAAAKAwvbAAC8AwxVAAD0Aw1BAw0lAAGUAAHWAAAAAw8BAw5DAAA2Aw7bAAC8AADgAAB2AxdBAxADAAA2AxQFAxLVAxEbAAC8AxGZAAGkAxIlAAGUAxKpAAEGAADAAxNbAAC8AxPpAAEGAACwAxWVAxTbAAC8AxVpAAEGAADAAxYbAAC8AxcXAxbpAAEGAACwAAACAxxFAxoDAxlVAxilAAAWAxkXAAACAABuAxnpAAEGAACwAxqbAAC8AxwZAxtVAAGkAxvpAAEGAACwAAAAAAB2AyMRAx1bAADMAx3VAAD0AyFFAx8DAx7XAADKAAAMAyEBAyDXAyAZAAEyAyClAADsAAB0AAAMAADoAyLBAyKXAyJlAADsAAB0AAAMAAB2AyOfAABAAyiFAyVDAyUXAyTlAAF0AAB0AADIAybBAyaXAyZZAAEyAAA0AADIAyhbAygVAyfjAAEEAAGCAAGaAABaAyuBAytXAympAAEGAysDAyrbAyqZAAAAAAA0AABaAAC2AADIAAB2A05nAzWfAy3RAy0bAABaAy2pAADcAACgAy5pAADcAzJFAzABAy9DAABsAy_bAACcAACgAzEDAzDbAACcAACgAzIZAzHbAACcAACgAAAyAzRDAzMBAABsAzQZAzPLAAA4AAB2AAAyAzVZAzUbAACcAACgAAAyA04RAzzZAzaLAAAsAzoBAzdDAAEiAzjFAzgbAACeAzipAAEmAACgAzlbAACeAznpAAEmAACgAzqbAACeAzyFAzvDAzupAAEmAACgAzxpAAEmAACgAAB2A0XBA0ADAz7FAz4bAADMAz6pAABMAAAyAz9bAADMAz_pAABMAAAyA0MFA0DbAADMA0LpA0GLAAHYA0IVAAD0A0KlAAGUAAD6AAAyA0ObAADMA0WpA0RVAAD0A0VXA0ULAAHYAADgAAACAAAyA0rFA0oDA0bXAADKA0npA0edAACQA0gVAAD0A0mlA0jLAAHYA0lbAADMAAAKAAB4AAAyA0qbAADMAAAAA01DA0uVAAD0A00lA0zLA0ypAAHYAAAyAAB2AAD6A03VAAD0AAEsAAAuA11ZA1QLA1NBA0-RAAAsA1MfA1BDAAAQA1JFA1ErAABiA1GpAAD8A1IbAAAEAACIA1LbAAAEAACIAAAuA1PbAAAEAACIA1gBA1fbA1URAACeA1efA1XDAAAAA1bFA1aXAAEyAACEA1dpAAEMAAC2AAAuAACIA10FA1rDA1qXA1lRAADKA1pfA1olAAEoAAB0AAAuAACEA1zbA1uRAACeA1yfA1xpAAEMAABMAAAuAACIAAB2AAAwA-aLA47TA16ZAAAaA3WBA19DAAAQA25FA2QnA2BhAACCA2HfA2ERAAHQA2GdAADkAADwA2JdAADkA2LXAAG6A2PRA2OlAAGUAABoAAA8A2sfA2lRA2UhAAAuA2WVAACaA2YXAAG6A2abAADQA2cdAAFaA2ejAAEYA2glAAFwA2ipAAEeA2krAAFcAAA6A2phA2olAAF2AAGYA2rXAAG6AAA8A24RA2xhA2wlAAF2AABoA2zXAAG6A21VAACaA23dAAFaAABkAAA0A3TRA3GfA29hAAAuA2_pAAEeA3BjAAEYA3FXA3ElAABuAABWAADeA3SpA3JhAAEGA3RjA3MnAAHYA3OVAACaA3QXAAH6AAACAAGwAAGyA3VbAADQAAHAA4YFA4HDA3ohA3bnAACCA3hfA3eRAAAuA3gXAADOAAA8A3jXAADOA3nRA3mlAAF0AABoAAA0A3qXAADOA3-fA39RA3upAAEeA3wnAAHQA3yVAACaA30jAAEYA32bAADQA34dAAFSA36lAAFuA38rAAFUAAA6AAA8A4GRA4BdAAFSA4FpA4EnAAHYAABkAADEAAA8A4LnA4KbAAAIAAAAA4TfA4QRA4PpAAEeAABMA4SbAADQAAAAA4XRA4WbAADQAAAAAAA0A4snA4rRA4cfAAHQA4ebAAAIA4qDA4hVAACaA4jpAAHYA4pXA4olA4ndAAIKAAAoAAAiAAAkAAAAAAEkA46RA45fA4wVAACaA4ybAADQA44DA43XA42lAABuAAAcAAAGAAAAAABqAAEkA7zhA4-nAACCA7MfA6HRA5gBA5DDAAAQA5XFA5GZAABmA5IVAAEWA5KbAAEgA5MXAAG4A5OdAAFWA5QjAAEEA5SlAAF2A5UpAAEGA5WrAAFYAAA6A5ZVAAEWA5bbAAEgA5fXA5elAABuAAAWAAACA56FA51DA5kVAAEWA5mZAABmA5oXAADWA5qpAAEGA5sbAAEgA5ujAAEEA5wdAAFOA5ylAAF0A50rAAFQAAA6A53ZAABmA55bAAEgAAAAA58ZAABmA5-VAAEWA6GDA6BbAAEgA6FXA6ElAABuAAAcAAAGAAEsA61ZA6WBA6LDAAAQA6TFA6OrAABiA6QpAAD8A6SXAAEyAAA8A6VVAABUAAHUA6iFA6fDA6arAABSA6cVAABUA6edAABQAADwA6hpAAD8AABMA6yDA6lbAAAEA6nVAABUA6xXA6wdA6vlA6spAAD8A6urAAHEAADmAAAcAADkAAAGA60bAAAEAADoA7DBA64DAAAQA68FA67lAAF2AAGYA7CbA7BVA7AlAAG2AAGYAAHUAAHAA7LFA7IDA7HlAAF0AAGYA7KpAAEGAABMAAEkA7oFA7XDA7UZA7RBAAAQA7TrAABSAADGA7WlAAF0AABoA7fZA7cBA7brAABiAADGA7epAAD8AABMA7nRA7kBA7jlAAF2AABoA7mpAAEGAABMAAA0A7yBA7rDAAAQA7vRA7upAAEGAAGyA7xpAAEGAAGyAABqA9dfA8URA8LZA74nAAA0A8IBA77DAAAQA8BFA7-VAABUA8AbAAAEAACIA8DVAABUA8HXA8GlAABuAAAWAAACA8KbAAAEAACIA8TnA8QBA8PpAAHYAAAyA8SpAAHYAAAyAAAwA9AZA8rDA8YBAAAQA8gFA8fXA8cbAAAEA8epAAD8AACgAAA8A8mnA8jbAAAEA8lpAAD8AACgA8qXA8pbAAAEAACIAAA8A89FA80BA8xnA8wXAAEyAAA8A8zXAAEyAAA8A86nA83bAAAEA85pAAD8AACgA88bAAAEAACIA8_bAAAEAAIAA9QFA9PnA9IDA9FBAAAQA9HpAAHYAAAyA9MBA9LlAAGUAAD4A9OpAAHYAAAyAAAwA9cBA9TDAAAQA9bbA9alA9ZpA9YnAAAIAAAwAAAyAAD4AAHAAAEkA-ZRA98nA9hpAAHYA9xFA9wXA9nBA9mbAAAIAACgA9rDA9qbAAAIAACgA9vZA9ubAAAEAACgAAAyAACMA97DA90BAAAQA96ZA95XA94bAAAEAACgAACMAAAyAAGyA-OFA-NZA-GDA-FXA-CBAAAQA-EdAABQAABkAACMA-MXA-JBAAEyA-LbAAAEAACIAACMAAAwA-YBA-RDAAAQA-XXA-WpA-VZAAD8AAAwAAGyAACMAABqAAAuBFsfBCbRBAETA-fhAAAuA_dFA_ADA-tZA-kBAAFEA-mXAADOA-opAACUA-qnAAA0A-sVAACaAAC4A-vXAADOA-7nA-2BA-zVAACaA-1bAABaAAAKA-4VAACaA-6bAABaAAAKA-9VAACaA-_bAADQAAAKA_QnA_LBA_EZAAA0A_GbAABaA_IVAACaA_KXAABwAAAKA_NbAABaA_PZAAA0AAAAA_SbAADQA_cBA_bXA_WZAAEyA_YVAACaA_alAABuAAB0AAB-AADoA_znA_gZAAA0A_yBA_vDA_kbAABaA_mVAACaA_ojAAEYA_qpAABMA_uXA_tlAABuAAHWAAAKA_xbAABaAADgAAB2BADBA_2pAAEeBACDA_5VAACaA_7bAADQBABXA_-jAAEYBAAlAABuAAB0AAAMAAC2AAB2BBIhBAnnBAIbAABaBAYDBAVFBAMBAAA2BAOVAAEWBAQXAADWBASdAADSBAUZAAA0AAAKBAXBAAA2AAB2BAaVAAEWBAkFBAhBBAeZAAA0BAgXAABwAAAKBAjZAAA0AAAABAmZAAA0AADgBA9FBAwDBArVAAEWBAtXAADWBAvbAAEgAAAMBAybAAEgBA8BBA1VAAEWBA7XBA4ZAAEyBA6lAABuAAB0AAAMAADoBBHBBBAVAAEWBBCbAAEgBBGXBBFlAABuAAB0AAAMAAB2BB-nBBtBBBWFBBNZAAA0BBPXAABwBBTVBBSpAACwAAAyBBVbAABaAAAKBBiDBBZVAAGaBBbbAABaBBdZAAA0BBhlBBgpAABMAAAyAAD6BBoVBBlpAACwBBnbAABaAACgBBsXBBrlAABuAAAWAAACBBvZAAA0BB9FBB6DBB5pBB0XAADUBB2VAACwBB4bAABaAAAKAAAyBB8bAABaAAAAAAB2BCaXBCNBBCMZBCDFAAEyBCJDBCGVAAEsBCIbAAAAAACIBCLlAABuAAB0AAAwBCZFBCUDBCRVAAACBCTlAABuAAB0BCYVBCXpAACwAABMAAGcAAB2AACEBEtFBDUDBDTZBCqTBChBAAFEBCnhBCknAAAwBCmXAADOAAA8BCpXAADOAAA8BC-hBCxBBCunAAA2BCwdAAAoAAC6BC3nBC0VAAGkBC2dAADSAADwBC9XBC8dBC7lAAF0AAB0AAC6AAA8BDGBBDDnBDCXAAEyAAA8BDFXAAEyAAA8BDSXBDRlBDQdBDLVAAACBDNbAACiBDPpAACQAACgAADwAAD4AAA8AAAsBDyBBDlnBDkZBDdTBDahAAAwBDcXAAEyAAA8BDhhBDgXAAEyAAA8BDjXAAEyAAA8AAAsBDxZBDqTBDpXAAEyAAA8BDuhBDtdAAAoAAC6BDwXAAEyAAA8AAAsBEQnBEPZBD6TBD3hAAAwBD5bAACAAAH-BD-hBD9bAAC8AAH-BEOXBENVBEMbBELdBEKjBEJlBEIpBEHrAAA6AADyAAHsAAD4AAHgAADwAAH-AAHSAAA8AAAsBEsbBETTAADQBEbhBEadBEZZBEYpAAEGAABMAAAsAAC6BErZBEqVBEpdBEoXBEnjBEmlBElpBEkrAAA6AADyAABMAAB0AAGCAAA8AAC6AAGcAAAsAADoBFrBBFMDBE7nBE6ZBEzTAAFEBE1hAAA2BE3bAAAABE5pAABMAACgAAAsBFLZBE-TAAFEBFEhBFDdBFClAAHGAAB0AAC6BFKXBFJdBFIbAAAAAACIAAC6AAA8AAAsBFqbBFPTAADQBFZhBFSnAAC8BFYdBFXlBFWVAAG2AAHUAAB0AAC6BFplBFopBFnXBFmdBFlZBFkVBFjjBFirAAA6AADyAAHiAAHUAAAsAADwAAA8AAH4AAD4AAIAAAB2BJKnBHrBBGgDBFxhAAA2BGRTBF0ZAAFEBF-FBF3XAADOBF5dAADiBF9RBF8lAAGUAABoAAAsBGQRBGBbAADQBGDVAACaBGPXBGGjAAGCBGOlBGNrBGKdAADiBGMpAABMAADEAADGAABoAAAKAAAsBGfXBGWFBGVZAAEyAABYBGeZBGZpAABMBGdRBGcbAAAAAACgAAAuAABYAACMBHAFBGzZBGqTBGlhAAAwBGnXAAEyBGplAAGUAABoBGwhBGtVAAGkBGvrAABiAADGBGyXAAEyAACMBG7hBG2bAAC8BG6RBG5lAAGUAABoAAAsBG_TBG-rAADmAADGAABYBHIhBHDbAAC8BHHRBHGpAAEGAAGyAAIABHWTBHTRBHSjBHRpBHOZAACUBHQbAADQAADgAAGyAAGwBHVVAACaAAHUBHqRBHpXBHopBHnlBHmZBHlVBHkbBHjdBHijBHhrAAA6AADGAAGwAAEQAAIOAAHoAABYAABoAAGyAACMAAAuBJJFBIcDBH7hBH4TBHxZAAAwBHzXAADOBH1bAACIBH3VAACaAAAKBH6lAAF0AABoBILTBH-XAADOBIEZBIBdAACWBIDpAACUAADEBIKRBIHVAACaBIJbAADQAAAKAAAsBIbXBIaRBIZlBISpBIRrAACSAADGBIYZBIVVAAACBIXbAACiAACgAAAyAABoAAAuAACMBImhBIjZBIgTAAAwBIipAAEGAAGuBIlbAAC8AAAABI0TBIvZBIqbAACABIuRBItjAAGKAAGsAAH-BIzRBIybAADQAAAAAAAsBJIRBJHZBJGXBJFpBJEVBJDbBJCdBJBjBJAlBI_rAAA6AADGAABoAAGsAAEQAAIMAAHaAAGuAACMAABYAAAuAAB2AAA4BcPHBSaLBMjfBJQnAAA4BKYZBJtBBJUDAAAQBJkFBJXRAAAsBJhhBJaTAABYBJcrAABiBJeVAABUBJgXAAEyAAAUBJjrAABiAACmBJqhBJnTAABYBJpVAABUAAHKBJsbAAAEAAHMBKBFBJ-DBJxRAAAsBJzrAABSBJ9hBJ2TAABYBJ4VAABUBJ8XBJ7dAABQAAEKAAAUAACmBKAbAAAEAADoBKXhBKETAABYBKGbAAAEBKWDBKJVAABUBKVXBKUlBKNRAAAsBKTdBKQpAAD8BKSrAAHIAADmAADkAAAYAAAGAADoAABEBLgBBLFTBK4hBKdRAAAuBKfDAAAQBKxFBKibAAEABKklAAFyBKmVAAESBKoXAAG-BKqdAAFqBKsjAAEIBKupAAEMBKwrAAFsAAA6BKzVAAESBK3XBK2lAAB4AAAWAAACBK6DAAAQBLCFBK_RBK-XAAG8AAGmBLBrAAFsAACmBLEpAAEMAAH2BLfhBLIDAAAQBLSFBLPRBLMVAAD0BLOXAAG8AAAUBLRlAAFyAAGOBLeVBLVRAAD0BLdXBLYpAAEMBLcrBLbbAAHOAAGqAACSAABCAAHKAAAwBMUFBMFDBL-TBL3hBLmRAAAuBLoXAADaBLqlAAEoBLspAAEMBLubAAEABLwVAAESBLydAAFmBL0jAAEIBL2rAAFoAAA6BL9XBL6RAADKBL8lAAEoAABGAAGmBMEhBMDXBMClAAEoAAGOAABCAAAwBMPTBMKhBMJbAAEAAAAABMObBMNpAAEMAABMAAAABMThBMSpAAEMAABMAAAwBMiTBMhhBMYbAAEABMgDBMbVAAESBMfXBMelAAB4AAAcAAAGAAAAAABEAAE4BPpRBMmZAAAsBOABBMpDAAAQBNjFBNInBNFTBM-hBMvbAAAIBMxdAADkBMzlAAF6BM1XAAB6BM3pAAD2BM5rAADmBM7VAAD0BM9jAADuAAA6BNAbAAAIBNCdAADkBNElAAGUAABGBNHdAADkAAEKBNeTBNbhBNMlAAF6BNObAADMBNQVAAD0BNSXAAG8BNUdAAFeBNWjAADuBNYpAAD2BNarAAFgAAA6BNdXAAG8AAGmBNihBNhXAAG8AABCAAAwBN3TBNuhBNnbAADMBNpVAAD0BNtXBNslAAB4AAAWAAACBNynBNxpAAHYAAH2BN2XBN1bAADMAAHMAAGmBN7hBN6VAAD0AAHKBN_nBN-VAAD0AAHKAAAwBO4FBOjDBOgTBOVhBOGXAADKBOIpAAD2BOKlAAF4BOMbAADMBOOdAAFiBOQVAAD0BOSjAADuBOUrAAFkAAA6BOXXAADKBOfnBOadAAFiBOcbAAAIBOepAAHYAACkAAGmBOiXAADKAABCBOrnBOoTBOnbAAAIAAAABOqVAAD0AAEsBOzTBOwhBOvbAADMAAAABOybAADMAAAABO3hBO2VAAD0AAEsAAAwBPYnBPXTBPIhBO9bAAAIBPHDBPAVAAD0BPCpAAD2BPGXBPFlAAB4AAAiAAAkAAAABPUDBPLbAAAIBPNVAAD0BPTlBPSXBPRdAAIGAAAoAAEyAAAiBPWpAAHYAAFKAAE4BPoTBPnhBPkDBPdVAAD0BPfbAADMBPjXBPilAAB4AAAcAAAGBPmbAADMAAAAAABEAAE4BRlTBQShBPxZBPupAAAyBPwVAABUAACwBQRnBQCBBP1bAAAIBP3DAAAQBP9FBP6XAAB6BP8lAAGUAABuBQBXBQApAAHYAADAAACiBQEbAAAIBQQDBQJFBQIpAAHYAADABQPlBQMVAAD6BQOpAAHYAACwAAE8AAAAAAA0BRGnBQvDBQWBAAAQBQeFBQZpAAHYBQdXBQcVAAACAACwAAA-BQkZBQhpAAD8BQjbAAAEAADABQuXBQtlBQsdBQppAAHYBQrbAAAIAADAAAAoAABGAAA-BRDFBQ6BBQ5XBQ0ZAAEyBQ2bAAAIBQ4pAAHYAADAAAA-BRAZBQ9pAAD8BQ_bAAAEAADABRCpAAHYAAFKBRFpAAHYAAH2BRaFBRZZBRSDBRLVAABUBRRXBROBAAAQBRQbAAAEAABaAAA-BRWBBRVXAAEyAAA-BRYbAAAEAABaAAA0BRkBBRdDAAAQBRjbBRiVBRhZAAAEAAA0AAHwAABaAABEBSZhBR4ZBRpVAABUBRtDBRspAAD8AACwBR3FBR2XBRxBAAEyBR1nBR0pAAD8AACwAAGaAAAUAAHKBSOFBSNnBSEDBR9BAAAQBSDXBSAVAAACBSCpAAHYAACwAABCBSIBBSHlAAGUAAEcBSMVBSLbAAAIAAAAAAEsAAA0BSYBBSRDAAAQBSXVBSWpBSVnAAHYAAA0AAHyAAHKAAE4AAAuBZATBWXhBTkfBSfRAAAuBTBnBSibAACIBSyDBSvFBSmBAABsBSopAADcBSqVAAESBSsXAADaBSuZAAAwAAAKBSxBAABsAAB2BS-FBS7BBS2ZAAAwBS4VAAESBS6XAAB6AAAKBS9ZAAAwAAAABTAZAAAwAADgBTTFBTIDBTFXAADaBTHbAAEAAAB-BTKbAAEABTSBBTRXBTOZAAEyBTQlAAB4AAB0AAB-AADoBTjBBTWbAAEABTeDBTZVAAESBTdXBTclAAB4AAB0AAAMBTiXBThlAAB4AAB0AAB-AAB2BU6RBUTnBToZAAAwBUCFBT5DBTyBBTtXAAB6BTvbAACIBTxVAAD0AAAKBT0XAADKBT2bAACIBT4VAAD0AAAKBT7bAACIBUBBBT-VAAD0BUAXAAB6AAAKAAAABUSBBUPDBUGbAACIBUIVAAD0BUOXBULjAADuBUNlAAB4AAHWAAAKBURbAACIAADgAAB2BUrFBUcDBUXXAADKBUZpAAD2BUbVAAD0AAC4BUebAADMBUqBBUjZBUiXAAEyAAB-BUlVAAD0BUpXBUolAAB4AAB0AAAKAADoBU5BBUupAAD2BU4DBUxVAAD0BUzbAADMBU3XBU2lAAB4AAB0AAAMAAC2AAB2BV4nBVhBBVIFBU_ZAAAwBVBXAAB6BVFVBVElAAD6AABuBVHbAACIAAAKBVQDBVLVAAGcBVNbAACIBVPpAABMAACwBVYVBVTbAACIBVXXBVWZAAAwAADgAACiBVgXBVfpBVcZAAAwBVebAACIAADgAACwAAACBVjZAAAwBV3FBV0DBVrVBVoXAAACBVqlAAAWAABuBVtbAACIBVzXBVypBVxjAADeAACuAACwAAAKBV2bAACIAAAAAAB2BWWXBWFBBWEZBV9FAAEyBV_pAAAyBWDDBWCVAAEsAACwAAC2AAA0BWVFBWODBWJVAAACBWNpBWMbAACgAABaAACwBWUVBWTbBWSlAAB4AAB0AABaAAGaAAB2AADIBY_nBXAfBWtBBWcDAABsBWqFBWfbAACcBWnZBWiRAAA0BWkpAADcBWmrAABiAACmBWprAADmAACmBWspAADcAAH2BW_FBW6DBW3RBWybAABaBW0pAADcBW2XAADKAACkBW5rAADYAACmBW8bAACcBW-pAADcAAH0AAB2BYARBXpBBXYDBXNFBXGZAAEiBXIXAADKBXKbAADMBXMlAAGUAABGBXPZAAEiBXRbAADMBXXrBXUVAAD0BXWXAAIIAAAKAACmBXiFBXfZBXcbAACeBXerAABiAACmBXhrAADmAACmBXkbAADMBXopBXnZAAEmAADgAAH2BX_FBX2DBXtXAADKBXvbAADMBX1pBXyZAAEmBX0VAAD0AAAKAACkBX8ZBX5bAACeBX7pAAEmAAH0BX-bAADMAAAAAAB2BYiBBYHFBYGZBYFXAAEyAAA-AABmBYPDBYOZBYLpAABMBYNbAAAAAADAAABmBYhXBYgpBYfVBYeZBYdjBYcbBYbdBYalBYZrAAA6AACmAABGAAEUAAICAAHuAABmAAHwAAH2AAA-BY-FBYrDBYqXBYnVAAACBYpjAADeAACuAAA-BY9ZBY8XBY7VBY6bBY5dBY4jBY3lBY2pBY1rAAA6AACmAAH0AABGAAHqAAEUAAIEAAG0AAA-AABmAAB2AACCBbGnBaDBBZWDBZFfAABsBZJRBZIZAAEiAAAaBZVZBZOFBZNXAAEyAABCBZUhBZRVAAEsBZTpAABMAACwAAAuAAAaBZmFBZlZBZeRBZbfAAA0BZdXAAEyAABCBZifBZhXAAEyAABCBZkXAAEyAABCAAAaBZqfBZpbAACcAAGqBZuRBZtVAAD0AAHKBaChBaBVBaAXBZ_pBZ-ZBZ9jBZ8bBZ7dBZ6lBZ5rAAA6AAEaAAEcAAEKAAGqAAHeAAAaAAHyAABCAAHKAAAuBbFFBamDBaXfBaKRBaJXAADKAABCBaMrAADYBaWXBaPlAAEoBaVhBaSpAADcBaUVAAACAAAYAABGAABCBabRBaaXAADKAABCBalhBakXBafVAAACBajlBaijAABWAACuAAAYAABCAAAuBaqfBapbAACcAAGoBawRBavZBaubAACeAAGoAAAaBbEhBbDVBbCZBbBXBbAbBa_dBa-jBa9lBa8pBa7rAAA6AAEaAAHmAAEcAAHcAAEKAAGoAABCAAAaAAHkAAAuAAB2BcOhBbtFBbSDBbRXBbMRAADKBbQfBbPlAAEoAAB0AAHQAABCBbeBBbdZBbYRBbXXAAEyAABCBbcfBbbdAAAoAAC6AAHQAAAaBbsbBbhRAADMBbrfBbqdBbpZBboVBbnjAAEIAAGCAAHkAAAaAAC6AAHQAADoBcNBBb-DBb9ZBbyRAAEiBb8fBb7dBb2VAAEsBb6XBb5lAAEqAAAYAAAUAAC6AAHQAAAaBcMXBcDRBcCVAAD0AAHKBcLfBcKdBcJlBcIpAAEMAAC2AAB0AAC6AAHQAABCAAB2AACCBlVfBhGRBeNnBdUBBcnFBcWZAAA0BcYXAABwBcmTBcbbAABaBchDBceVAAGaBcgLAAAQAAAKBcjhAAAuBclrAADmAACmAABCBdBDBcqZAAA0Bc4TBcthAAAuBcvbAABaBcxVAAGaBczLAAAQBc3lBc2XAABuAAAKAABGBc6VAAGaBc8bAABaBdAXBc_lAABuAAAYAAAUBdPTBdEhAAAuBdOpBdHbAABaBdJVAACwBdNXBdMlAABuAAAWAAACAAH2BdTVBdSbAABaAAGqAAHKBdWZAAA0Bd8TBdZhAAAuBdtFBdqDBdjpBdeXAADUBdgLAAHYBdirAACSAACmBdnXBdmlAABuAABGBdpbAABaAACkBdsbAABaAAAABd3DBd2LBdxbAAAIBd1XBd0lAABuAABGAAEyAAB2Bd7pBd6LAAHYAAB2AAFKBeMFBeHDBeGXBeBpAADUBeDVAAACBeFlAABuAAAYAABCBeLVBeKbAABaAAAAAAEsAAE4Bf3hBeQTAAAuBfSLBe1ZBeeBBeVDAAAQBebFBeYVAABUBeaXAAEyAAAUBedVAABUAAHKBegVAABUBeuFBepDBeoXBelbAAAEBendAABQAAEKAAAUBetXBesbAAAEAADoAAAUBe0DBezXBeylAABuAAAYAAAUAAHKBfDBBe-VBe9XBe6DAAAQBe8lAABuAAGOAABCBfCXBfBlAABuAAAYAAAUBfRFBfMDBfLXBfIVAAACBfKlAABuAAAYAABCBfQVBfPpAACwAABMAAEsAAE4BfoBBfnZBfmXBfXFAAEyBffDBfaVAAEsBfedBfdlAABuAAAYAAC6BflVBfkdBfjpAACwAAC2AAC6AAHKAABCAAAaBf2FBfvDBfuXBftlAABuAAB0AABCBf1VBf0bBfzpAACwAABMAADoAAHkAAB2BhFLBgwTBgjFBgQZBgHDBf-BAAAQBgAVAABUBgCbAAAEBgGXBgFdAABQAAF8AACGBgNBBgKVAABUBgMlAAE8AABGBgPpAAD8AABMBgYDBgXXBgUVAAACBgWlAABuAABGAAGmBgeBBgdXBgclAABuAABGAAGmBgipBghbAADAAAAAAABMBgvBBgmDAAAQBgupBgpVAACwBgtXBgslAABuAAAWAAACAAH2AABEBhEZBgzVAABUBg_FBg-XBg7DBg4BAAAQBg6lAABuAAAYBg9BAAEyAAGcAAAUBhDDBhCBAAAQAABEAAHKAAAwAACCBjgLBiTZBiSTBhthBhgDBhNBAAAQBhZFBhQpAAAyBhYXBhTVAAACBhVbAAAEBhXdAABQAADwAAA8BhbnAAAwBhfXBhelAAB4AAGUAAA8BhqFBhjnAAAwBhnBBhmXAAEyAAA8BhppAAAyAABMBhsbAAAEAAIABiFFBh0DBhxBAAAQBhzdAABQAADwBh8BBh5nBh4XAAEyAAA8Bh7XAAEyAAA8BiCnBh_pAAD8BiBVAABUAAD-BiEpAAD8AABMBiPDBiIBAAAQBiOnBiLpAAD8BiNVAABUAAD-AABEBiRpAAD8AAH2AAASBjfTBjEhBitBBignBiZDAAAQBidFBicXAAB6AAA8BifbAAAIAAHABiiDAAAQBioFBinlBimXAAB4AAA8AAGYBisXBirlAAB4AAGYAAA8BjDFBi6DBi5XBiylAAB4Bi4nBi1bAAAIBi3dAAH8AADwAAGYAAA8Bi-nBi9bAAAIAAAABjCbBjBpAACgAABMAAAAAAEkBjenBjXFBjQDBjJBAAAQBjPXBjMVAAACBjOpAAHYAAD-AAA8BjUBBjTlAAGUAABGBjWpAAHYAAFKBjbDBjaBAAAQAAEkBjdpAAHYAAH2AAC-AAASBlUTBkLhBkKZBj5BBjmnAAAwBjqFBjpXAAEyAAA8BjyDBjxdBjwXBjvlAAB4AAB0AAA8AAC6Bj4XBj3dBj2lAAB4AAB0AAC6AAA8Bj7nAAAwBkJFBkEDBkDXBkCdBkBlAAB4AAB0AAC6AAA8BkIbBkHpAAAyAABMAADoAAB2AAAsBlTnBkyBBkXFBkWZBkTDBkSXAAEyAAA8BkVXAAEyAAA8AAAsBkfDBkeZBkbpAABMBkdVAAEsAAD-AAAsBkxXBkwZBkvVBkupBktjBksbBkrdBkqlBkprAAA6AACmAABGAADwAAIAAAHuAAH2AAHUAAAsAAA8BlSFBk_DBk-XBk3VAAACBk9lBk8rBk7pAACSAAD-AACmAABGAAA8BlRZBlQXBlPVBlObBlNdBlMjBlLlBlKpBlJrAAA6AACmAAH0AABGAAHqAADwAAH-AAHSAAA8AAAsAAB2AACCAAASBqBRBoCLBnDTBnChBl9nBlcZAAAwBloBBlfDAAAQBllFBlibAAAIBlklAAGUAABoBlnpAAHYAAGyBlqpAAHYBl2FBl1DBlwXBlvlAAB4AABoBl0lBlzVAAAWAACqAABoAAFKBl8DBl7XBl6lAAB4AABoAAEyAAFKBmlBBmKZBmBDAAAQBmHFBmEpAAAyBmGlAAE2AABoBmJpAAAyAAGyBmMDAAAQBmYFBmXlBmQXAAB4BmSVAAD6BmWpBmVbAACgAABcAACqAABoBmcXBmblAAB4AABoBmkjBmjpBmiVBmhbAACgAACiAAACAAGyAACoBnBFBm6DBmrXBmqlAAB4AABoBm1pBmuZAAAyBm0lBmxVAAAWBmzbAACgAABcAABoBm5VBm4lAAAWAABoAACqBnApBm9ZAAAyBm_bAACgAAAAAABMAABqAABABoBhBnmZBnZFBnODBnJBAAAQBnNXBnMdAABQAAEKAABCBnYXBnRBAAEyBnTpAAD8BnXnBnWVAABUAAECAABMAABCBnjDBncBAAAQBninBnfpAAD8BnhVAABUAAECAABqBnlVAABUAAHKBoAnBn5FBnwDBnvXBnsBAAAQBnudAAH8AAEKAABCBn2BBn1XBn0rAADmAADGAABCBn4pAAHYAAFKBn9DBn8BAAAQAAE4Bn_pAAHYAAGyAAC0AABABo6TBo5hBo4nBohBBoOFBoJZAAAwBoLXAAB6BoNlAAGUAABoBoaDBoRZAAAwBoTbAACIBoVVAAGcBoZXBoYlAAB4AABoAAAKBogpBodbAACIBofZAAAwAADgAAGyBo3FBoyDBonXBomlAAB4AABoBotpBoqZAAAwBosrAACSAADGBoxlBowVAAAWAACqAABoBo0ZAAAwBo2bAACIAAAAAAB2AAA4AABABqAhBp_nBpeBBpDFBpCXBpBZAAEyAAAaAABCBpLDBpKZBpHpAABMBpJVAAEsAAECAAAaBpdXBpcpBpblBpaZBpZVBpYbBpXdBpWjBpVrAAA6AADGAAGwAAEKAAGqAAHKAAAaAABoAAGyAABCBp-FBprDBpqXBpjVAAACBpplBpopBpnrAACSAADGAAECAAAYAABCBp9ZBp8XBp7VBp6dBp5bBp4jBp3lBp2pBp1rAAA6AADGAAGuAABoAAGsAAGoAAEKAAHkAABCAAAaAAB2AAA4AABABq5TBq4hBqpnBqGZAAAwBqYBBqRDBqQXBqLFAAB6BqNbAACIBqPpAABMAADAAAA8BqVFBqUXAAB6AAA8BqXbAACIAAHABqoFBqjDBqiXBqdVAAACBqhpBqgLAAHYAAAsAACwAAA8BqnLBqmpAAHYAAFKAAAsAAEkBq3LBq2ZBqtpAAAyBqxFBqwVAABUAACwBq1DBq0BAAAQAABqAAGyAAA0AAA4AABAAAASCsUPCMrJB5oHBwjfBr4RBrBTAAASBrDhAABABrTnBrGLAAA4BrIZAAA0BrSpBrPFBrMDAAGyBrOBAABqAAAQBrRVAACwAABUAAAyBr3ZBrmBBrXFAAEkBrdDBraLAAAsBrcpAAFKAAHYBrfXAAA8BrlVBripAACwBrkLAAAsAAHYAAACBruDBrrFBrqbAAHAAACIBrtXAAA8AAB6BrwXAAA8Br2FBr1bBr0pAADAAABMAACIAAB6AAAwBt4LBtBTBr8hAABABr-nAAA4BsgBBsBFAAB2BsVDBsEZAAAaBsGXAABCBsIVAAHkBsKdAAEKBsMbAAGoBsOjAAGsBsQlAABoBsSpAAGuBsUrAADGAAA6BsXXAABCBsfVBsalAAAYBscpAAECBserAADGAACSAAACBs8FBs1DBskXAABCBsmpAAGyBsolAABoBsqZAAAaBssVAAHKBsubAAGqBswdAAEKBsyjAAGwBs0rAADGAAA6Bs3ZAAAaBs7pBs6VAAECAAEsAABMBs-XAABCBtAZAAAaAAEyBtDhAABABtFnAAA4BtdBBtIFAAB2BtODBtNZBtMbAAAAAACIAAAwBtaXBtVpBtSlAABoBtUVAACqAAAWBtZZBtYrAADGAACSAAAwBtclAABoAAB4BtxFBtmDBthpAAGyBtlbBtkZAADgAAAwAACIBtwZBtvbBtuVBtrXAAAKBttlAABoAAB4AAGcAACIAAAwBt3ZBt2XBt1lAABoAAGUAAB6AAAwBu4TBt7hAABABuXZBt-nAAC0BuGFBuDDBuCpAAGyAAHYBuFBAAE4AAAQBuQDBuLBBuKpAAFKAAHYBuNXAABCBuPrAADGAADmBuSXAABCBuWBBuVdAAEKAAH8AAAQBulFBucDBubVAAHKAABUBukBBufnAABqBujpBuiVAAECAABUAAD8AAAQBuxDBuoXAABCBuwBBuvpBusnAABMBuuVAAECAABUAAD8AAEyBu3BBu0XAABCBu2dAAEKAABQAAAQBu6hAABABwAnBvZBBu-FAABqBvGDBvBpAABMBvFZBvEbAAAAAACgAAAyBvWXBvNpBvKVAACqBvMlAABoAAAWBvVZBvQlAABoBvUVBvTbAABcAACgAAAWAAAyBvYlAABoAAB4Bv1ZBv0DBvpFBvmXBvfjAACoBvhpAAGyBvjVAAACBvlbAACiAACgBvolAABoAAB4BvrlAABoBvzXBvyVBvvpAACqBvxbAABcAACgAAD6AAB4AAAQBv_DBv6FBv5pAAGyAAAyBv-pBv9lAABoAAE2AAAyAAAQBwiZBwXBBwWpBwLFBwGDAAFKBwIXAAEyBwKlAABoAAB4BwNDAAFKBwTXBwQlAABoBwSVAACqAAAWBwVlAABoAAB4AAHYBwhDBwcFBwbpAAGyAAHYBwgbBwflAABoAAGUAAAIAAAQAAAwB0zRByaLBwnTAAASBxxhBwqnAACCBxMBBwtFAAB2BxBDBwwZAAAsBwyXAAA8Bw0VAAHSBw2bAAH-Bw4dAADwBw6jAAHqBw8lAABGBw-pAAH0BxArAACmAAA6BxDXAAA8BxLVBxGlAABGBxIrAACmBxKpAAD-AACSAAACBxoFBxhDBxQXAAA8BxSZAAAsBxUVAAHUBxWpAAH2BxYjAAHuBxabAAIABxcdAADwBxelAABGBxgrAACmAAA6BxjZAAAsBxnpBxmVAAD-AAEsAABMBxqZAAAsBxuDBxtXAAA8AAEyBxwXAAA8AAEyBxzZAAAsByFBByEnBx3FAAB2Bx9DBx6bAADoBx8pAABMAAAyBx_XAAA8ByBdAAC6ByDlAAB0AAB4AAAwByZnByWFByPDByKXAAA8ByMdAAC6ByOlAAB0AAB4ByRdAAC6ByTXAAA8ByVlAAB0AAB4ByYXAAA8AAEyAAAwBzoZBydTAAASBy5hBygnAAC-ByoFBylDBykpAAH2AAHYBynBAAEkAAAQBywDBytBByspAAFKAAHYByvlAABGAAGUBy4BByzXAAA8By3VBy2pAAD-AAHYAAACAAAQBzRBBy8FAAEkBzGDBzDnBzAbAAAABzCpAABMAACgBzFbAAAAAAAIBzIXAAA8BzQlBzLnAAGYBzPbBzOdAADwAAH8AAAIAAB4BzfnBzeDBzZFBzWXAAA8BzYlAAGYAAB4BzblAAGYBzdXAAA8AAB4AAAQBznDBzkFBzjbAAHAAAAIBzmXAAA8AAB6AAAQBzqTAAASB0QhBz5FBzwDBzvpAAH2AAD8Bz4BBzznAABEBz3pBz2VAAD-AABUAAD8AAAQB0LDB0EBBz_nBz-pAABMAAD8B0DpB0CVAAD-AABUAAD8B0InB0HXAAA8AAEyB0KXAAA8AAEyB0PBB0OdAADwAABQAAAQB0eDB0VFB0UbAAIAAAAEB0dnB0aBB0ZpAABMAAAyB0cXAAA8AAEyAAAwB0yBB0nFB0mnB0jXAAA8B0llAAGUAAB4AAAwB0xpB0qXAAA8B0wVB0vbB0udAADwAABQAAAEAAACAAAyAAAQB3tnB2EhB03LAACCB1NTB06ZAAAwB1MVB1BFB0-DAAHKB1ABAABEAAAQB1DXAAAUB1HDB1GBAAGcAAEyB1LBB1KlAAAYAABuAAAQAABUB1bFB1QBAABEB1aDB1TpAAH2B1ZVB1WXAAACB1YlAAAWAABuAACwAAAQB1vZB1oDB1jBB1gpAABMB1ibAAAAAADAB1lXAAGmB1nlAABGAABuB1qXAAGmB1uVB1tlAABGAABuAAACB15DB10BB1zpAABMAAD8B14VB13lAABGAAE8AABUB2DBB2CVB2BbB1-XAACGB2AdAAF8AABQAAAEAABUAAAQB3sTB2rLB2WBB2JFAAB2B2RDB2MVAAHkB2ObAADoB2QpAABMAACwB2TXAABCB2VlAAB0AABuB2YZAAAaB2aXAABCB2qFB2jDB2eVAAHKB2gdAAC6B2ipAAC2AACwB2pVB2mdAAC6B2olAAAYAABuAAEsAAEyB3JZB28BB2vFAAE4B21DB2yVAAEsB20pAABMAACwB23XAABCB27VB26lAAAYAABuAAACB3CVB2_XAAAUB3BlAAAYAABuB3EXAABCB3IDB3HlAAGOAABuAAAQB3hBB3gVB3TFB3ODAAHKB3QXAAAUB3SlAAAYAABuB3ZDB3WXAAAUB3YbAADoAAAEB3bXAAAUB3fbB3edAAEKAABQAAAEAABUB3rDB3mFB3lVAAHKAABUB3qVB3pXAAAUAAEyAABUAAAQAAAuB4nBB4mZB4BTB3yFAAE4B34DB31VAAEsB33bAAAAAABaB36XAABCB4ApB3_VB3-lAAAYAABuAAACAADUB4lhB4SFB4JDB4GpAAFKB4ILAAB2AAHYB4LLAAB2B4RbB4OXAAEyB4QlAABGAABuAAAIB4WDB4VbAAAAAABaB4epB4bXB4abAACkAABaB4dlAABGAABuB4kXB4jLB4irAACmAACSAAHYAADUAAAuAAA0B5VFB48DB4vTB4sVAAHKB4ubAAGqAABaB47hB4ypAAH2B46bB45VB42XAAACB44lAAAWAABuAACwAABaAAAuB5UZB5HTB5GVB5FbB5CXAAAUB5ElAAAYAABuAABaAAGaB5ThB5SbB5RVB5QLB5NlAABGB5PXAAAKAABuAAAQAAGaAABaAAAuAAA0B5nZB5mXB5ZTAABCB5lbB5gDB5fhB5erAACmAADmAAAuB5kVB5jLAAAKAAAQAAGaAABaAABwAAA0CDeLB85TB60nB5thAACCB6PFB5wBAAB2B6ADB5zXAABCB59RB52fAAHQB54dAAC6B56lAAB0B58pAAC2AAEMB5_VAAHKAAD0B6CZAAAaB6ORB6FfAAHQB6HdAAC6B6NVB6KXAAAUB6MlAAAYAAEqAAEsAAEiB6rDB6gBB6TbAADoB6fRB6WfAAHQB6YdAAC6B6aZAAAaB6cVAAHkB6ejAAGCAAEIAADMB6iZAAAaB6oRB6lfAAHQB6ndAAC6AAAoB6qXAABCAAEyB6tXAABCB6zRB6wfAAHQB6ylAAB0AAEoAADKB74BB63FAAB2B7XDB7UfB7PRB68hAAAuB6-VAAHkB7AZAAAaB7CXAABCB7EbAAGoB7GdAAEKB7IjAAHcB7KlAAEcB7MpAAHmB7OrAAEaAAA6B7RZAAAaB7TbAAGoAACeB7WbAAGoAACcB7nfB7kRB7bhAAAuB7dXAABCB7jVB7glAAAYB7ijAACuAABWAAACB7mXAABCAADKB71RB70rB7rXAABCB7zlB7uhAABGB7ypB7xVAAAYAAACAADcAAEoAADYB73XAABCAADKB8mDB8XFB8UfB8RRB7-hAAAuB8AVAAHKB8CXAABCB8EpAAHyB8GZAAAaB8IjAAHeB8KbAAGqB8MdAAEKB8OlAAEcB8QrAAEaAAA6B8TVAAHKAAD0B8WbAAGqAACcB8ZZAAAaB8hRB8efB8dXAABCAAEyB8gXAABCAAEyB8lfB8kXAABCAAEyAAA0B84fB81RB8qZAAAaB8yFB8thAAAuB8xVB8wpAACwAABMAAEsB80XAABCAAEyB83ZAAAaAAEiAABsB_jhB88nAACCB-8fB99RB9cBB9BFAAB2B9VDB9EZAABmB9GXAAA-B9IVAAG0B9KbAAIEB9MdAAEUB9OjAAHqB9QlAABGB9SpAAH0B9UrAACmAAA6B9XXAAA-B9bVB9ajAACuAADeAAACB94FB9xDB9gXAAA-B9ipAAH2B9kVAAHwB9mZAABmB9ojAAHuB9qbAAICB9sdAAEUB9ulAABGB9wrAACmAAA6B9zZAABmB93pB92bAADAAAAAAABMB96ZAABmB98XAAA-AAEyB-VBB-AFAAB2B-KDB-FZB-EbAAAAAADMB-JbB-IpAAH0AAEmAACeB-UXB-TbB-OpAACkB-SZB-RVAAAKAAD0AAEmAADMAADKB-nDB-eFB-dbB-apAAH2B-cZAADgAAEmAADMB-iZB-hrAACmAADmB-mbB-lrAACmAABiAACeB-zFB-yZB-xbB-srAACmB-wVB-vXAAAKAAIIAAD0AADMAAEiB-7ZB-6XB-5bB-4lAABGAAGUAADMAADKAAEiB_QBB-_FAAB2B_FDB_EbB_DpAAH0AADcAACcB_JRB_IrAACmAADYB_PbB_OpB_NXAACkAADKAADcAABaB_iDB_VFB_UpAAH2AADcB_hbB_aZB_ZrAACmAADmB_gRB_fpB_erAACmAABiAADcAAA0AACcAABsCCXfCBCRCAFnB_oXAADIB_6BB_rFAAB2B_zDB_uVAAGaB_wbAABaB_ylAAB0AAB4B_5VB_2pAACwB_4bAABaAACgAAACB_8ZAAA0CAEFCADpCAADAAC2CACVAACwAAEsAAAyAAEyCAdBCAcZCAJFAAB2CANDCAMbAAAAAACICAXVCAWbCARXAAAKCATpAACwCAVjAACuAADeAACICAbXCAalAABuAAAWAAACAAAwCA3FCAwDCApVCAiXAAACCAkpAACwCAoZCAnbAADgAACIAAAwCAvbCAsXAACiCAuZAADgAAAwAACICA2VCA1bCA0pAACwAABMAACIAAGcCBBZCBAXCA9VCA8bAAAKAACICA_lAABuAAD6AAB6AAAwCBqnCBTFCBGBAAB2CBSpCBJDAAC2CBRVCBQbCBNXAAAMCBPlAAB0AAB4AADMAAD0AAD2CBjDCBibCBXBAADoCBfZCBeVCBbXAAAKCBdlAAB0AAB4AAD0CBhXAAB-AAEyAADMCBpXCBopCBnVAAC4AAD0AAD2AADKCCWZCB9FCBuBAAB2CByDCBxbAADgAACICB8bCB7VCB2XAAAKCB6jCB5lAAHWAAB4AADuAAD0AACICCHDCCGbCCBBAAAACCFVCCEXAAAKAAB6AAD0AACICCPBCCOXCCNbCCMVAAAKAAD0AACIAADKCCVXCCUbCCTVAAAKAAD0AACIAAB6AAAwCDdRCC8nCCrFCCcBAAB2CCqbCCjDCCgXAAB-CCilAAB0AAB4CCpVCCmXAAAMCColAAB0AAB4AAESAAEACC3DCC2bCCvBAADoCCxXAAB-CC1ZCC0lAAB0AAB4AAEyAAEACC7XCC6bAAB-AAEAAADaCDcbCDNDCDCFCDBZAADgAAAwCDGBCDFZAAAAAAAwCDMZCDLVCDKXAAAKAAB6AAESAAAwCDRFCDQBAAB2AABsCDbBCDapCDZVCDYXCDXZAAAKAAAwAADaAAESAADcAABsAACIAAAuCJWfCGRRCEWTCDjhAAAuCEFZCDwFCDnBAAE4CDvDCDqVAAHKCDspAAHyCDunAAA0AAHYAAAQCDynAAA0CD8DCD5BCD2VAAEsCD4bAAAAAAAICD7lAAEcAAGUCEEBCD_XAABCCEDVCECpAACwAAHYAAACAAAQCEVVCESDCEJFAAHKCELXAAAUCERBCEOnAAGaCEQpAACwAAD8AAEyCEUpAACwAAD8AABUCFqhCE3nCEkFCEbBAABECEjDCEebAABaCEgVAAHwCEiZAAA0AAAEAAAQCEmZAAA0CEuDCErBCEqbAABaAAAECEtXAAA-AAEyCE2VCExXAAA-CE1BCE0bAABaAAAEAAAQAABUCFPDCE8FCE7pAAH2AAHYCFGBCFBZCFApAAFKAAHYCFFpCFEbAADAAAAEAAD8CFIXAAA-CFOZCFNbCFMpAADAAAHYAAAIAAEyCFpBCFiFCFdZCFUXAAA-CFWlAABGCFYdAAAoCFcpCFbbAADAAAAIAAHYCFhpCFgbAADAAAAEAAD8CFopCFlXAAA-CFnVAACwAAACAAHYAAAQCGMZCFtnAAA0CF9BCF8bCFxDAAAACF5FCF0lAAE8CF4VCF3pAACwAAHYAAD6CF7pAADAAAHYAAAICGLbCGKDCGFFCGCXAACiCGEpAADAAAHYCGJXCGIlAABuAAGUAAB6AAAQAAAICGQpCGPVAACwAABUAAAyCJVZCH8BCHFFCGmnCGXTAAE4CGZhAABECGdDCGcbAAAAAADMCGlVCGkbCGhXAAAGCGjlAAAcAAB4AADMAAD0CGoTAAE4CG4hCGtDCGspAAFKAAHYCG3bCG2VCGxlAAAiCGzXAAEyCG1dAAAoAAIGAAD0AAAICHEbCG7DAAAACHDVCHCpCG_XAAAkCHBlAAAiAAB4AAD2AAD0AAAICHbDCHUnCHNTCHKhAAAwCHMVAAEsAAD0CHRhCHQbAAAAAADMCHTbAAAAAADMCHYTCHXVAAEsAAD0CHabAAAAAAAICHfTCHeXAABCAADKCHrhCHqXCHjnAAGmCHpdCHobCHnpAACkAAHYAAAIAAFiAADKCH7XCH6pCH5lCH4bCH3dCH2VCH1jCH0rAAA6AAFkAADuAAD0AAFiAADMAAF4AAD2AADKCJUDCIbFCIITCIFhCICnAAAwCIEVAAHKAAD0CIHVAAHKAAD0CIShCIPnCIMXAAGmCIObAAHMAADMCIRpAAH2AAHYCIabCIZVCIWXAAACCIYlAAAWAAB4AAD0AADMCI3nCIiTCIfhAAAwCIhXAABCAAG8CImhCIlXAAGmAAG8CI2lCI1bCI0VCIzXCIydCIxjCIwpCIvrAAA6AAFgAAD2AADuAAFeAAG8AAD0AADMAAF6CI7TCI6dAAEKAADkCJDhCJCbCJBdCJAlAABGAAGUAADkAAAICJTbCJSdCJRlCJQXCJPpCJOrCJNVCJMjAAA6AADuAAD0AADmAAD2AAB6AAF6AADkAAAIAAAQAAAsCMqnCLjZCKcBCJpFCJcTAAE4CJehAABECJobCJhDAAAACJnVCJkXAAAGCJmlAAAcAAB4AAESAAEACJ5DCJwTCJthAAAwCJvpAABMAAEMCJ2hCJzbAAAACJ1pAABMAAEMCJ4bAAAAAAEACKBTCJ8hAAAwCJ-XAABCCKAlAAGOAAEoCKJhCKEXAAGmCKIRCKHlAABGAAEoAADKCKbRCKaXCKZlCKYpCKXbCKWVCKVdCKUjCKTrAAA6AAFoAAEIAAFmAAESAAEAAAEMAAEoAADaAAAuCK4TCKfhAAAwCK3DCKuFCKjVAAHKCKtRCKmXAABCCKspCKprAACSCKrbAAGqAAHOAAEMAAD0CKyRCKxlAAGOAAFyCK2VCK1XAAAUAAG8AAD0AAAQCLGhCLFDCK-FCK9pAAH2AAEMCLCRCLBrAACmAAFsCLEXAAGmAAG8AAAQCLiRCLhDCLQFCLPVCLMXAAACCLOlAAAWAAB4AAESCLgbCLflCLeVCLdXCLcdCLbjCLapCLZrAAA6AAFsAAEMAAEIAAFqAAG-AAESAAFyAAEAAAAQAAAuCMPBCL8FCLnhAABECL7TCL6bCLrDAADoCL5VCLuXAAAGCLwlAAAYCL4RCLzdAADkCL3pCL2rAADmAAHIAAD8AAAsAABUAAAEAABYCMADCL_bAADoAAAECMORCMNrCMEhAACmCMMTCMLVCMIXAAAUCMKdAAEKAABQAABUAABYAABSAAAsCMpDCMaFCMVhCMUbAAHMAAAECMZTCMYVAAHKAABUAABYCMoRCMfhCMerAACmAABiCMnTCMmrCMlVCMkXAAAUAAEyAABUAABiAABYAAAsAAAQAAA4CgBHCXeLCQNfCMwnAAA4COQBCMzFAAB2CNhDCNYhCNLTCM4RAAAuCM6ZAABYCM8XAACMCM-pAAGuCNAVAAHaCNCbAAIMCNEdAAEQCNGjAAGsCNIlAABoCNKrAADGAAA6CNRZCNORAAAsCNQbAAAAAADQCNXbCNURAAH-CNWjAAGsAAGKAACACNcZCNbbAAAAAAC8CNgTCNfpAAGuAAEGAAAwCODhCN0TCNlXAACMCNnRAAAuCNplAABoCNxpCNsZAAAyCNwVCNvbAACgAACiAAACCNzrAADGAACSCOCXCN9ZCN4RAAAsCN8VCN7bAAAKAADQAACaCOBdCOApAADEAACUAACWAADOCOHTCOGlAABoAAF0COPZCOOXCONbCOMVAAAKAACaAACIAADOAAAwCPcDCO9FCO2hCOpTCOWRAAAuCOYXAACMCOapAAGyCOclAABoCOeZAABYCOgVAAHoCOibAAIOCOkdAAEQCOmjAAGwCOorAADGAAA6COtRCOsVAAHUAACaCOvjAAGwCOxpAAGyCO1ZCO0bAADgAADQAACUCO8bCO5RAAIACO7pAAGyAAEGAAC8CPLZCPEhCPBTAABYCPDrAADGAADmCPKbCPHRAAAsCPJlAABoAAGUAAC8CPVTCPQhCPPXAACMAAEyCPUVCPTrAADGAABiAAGkCPbhCPaXCPZlAABoAAGUAAEyAAAwCQMhCPtTCPgXAACMCPqFCPjZAABYCPppCPmRAAAuCPobAACgAAAAAABMCPsZAABYAAEyCQLZCQCFCPxRAAAsCQBbCQAVCP1XAAAKCP_jCP4lAABoCP6rAADGCP-dCP9pAADEAABMAADiAAGCAACaAADQCQKXCQJdCQGRAAAsCQIlAABoAAGUAADiAADOAAFEAAA2CTfRCROFCQRBAAB2CQxDCQUbAAIACQwTCQnhCQYlAAD4CQapAAH4CQcXAAA8CQedAADwCQgZAAAsCQiVAAHUCQkjAAHiCQmrAADyAAA6CQvnCQqdAAC6CQslAAB0CQuVAAHUAAG2AAC8AADQCRDnCQ0ZAAAsCRCTCQ9hCQ4XAAA8CQ6dAAC6CQ8bAACIAAAACQ_dAAC6CRBlAAB0AAHGAAFECRFZAAAsCRNTCRMhCRLbCRKpAACgAABMAAAAAAA2AAFECSoDCSLBCRunCRTbAADoCRtTCRmhCRXZAAAsCRZVAAGcCRbdAAC6CRdXAAA8CRfjAAGCCRhlAAB0CRjpAABMCRlrAADyAAA6CRodAAC6CRqZAAAsCRspAABMAAEGAADQCRwZAAAsCSGTCSDhCR0XAAA8CR2VAAHSCR4bAAH-CR6dAADwCR8jAAHgCR-lAAD4CSApAAHsCSCrAADyAAA6CSFbAAH-AAC8CSKhCSJbAAH-AACAAAAwCSZnCSOZAAAsCSWTCSThCSSXAAA8AAEyCSVdAAC6AAAoCSYXAAA8AAEyCSbZAAAsCSjTCSghCSfXAAA8AAEyCSiXAAA8AAEyCSnhCSmXAAA8AAEyAAAwCSqZAAAsCTUTCTBhCS6BCSvXAAA8CSxlAAD4CSzdAADwCS5VCS4bCS3pAACgAACQAACiAAACCS-nCS9XAAA8AAEyCTAXAAA8AAEyCTPBCTKnCTFXAAA8CTHdAAC6CTJlAAB0AAF0CTOVCTNdAADwAADSAAGkCTTnCTSdAAC6AAAoAAA2CTeBCTZhCTYXAAA8AADOCTdnCTcXAAA8AADOAAAwAAFECV3TCU0hCT_nCTkXAACECTyBCTnFAAB2CTtDCTqVAAGcCTspAABMAACwCTxVCTwlAAB0AABuAAACCT0ZAAAwCT-FCT5DCT4lAAB0AABuCT9VCT8bAACIAAAAAAEsAAEyCURBCUQZCUDFAAB2CUHDCUGbAAAAAABaCUJpAAAyCUPXCUOVCUNbAAAKAABaAACwAADUAAA0CUpFCUeDCUZVCUWXAAACCUYlAAAWAABuCUdpCUcbAACgAABaAACwCUoVCUnbCUmZCUjlAAD6CUlpAAAyAABMAAA0AABaAAGaCUzZCUyXCUvVCUubAAAKAABaCUxpAAAyAACwAABwAAA0CVWnCVBFCU4BAAB2CVAVCU_bCU8XAAAMCU-lAAB0AABuAAEgAAEWCVPDCVObCVFBAADoCVNVCVIXAAAMCVMZCVLlAAB0AABuAAEyAAEWAAEgCVVVCVUXCVTbAAAMAAEgAADWAAEWCV2bCVnDCVmVCVdFCVcZAADgAAA0CVhBCVgZAAAAAAA0CVlZCVkXAAAKAABwAAA0AAEWCVrFCVqBAAB2AAA2CV1BCV0VCVzXCVydCVxZAAAKAAA0AADSAADWAAEWAAA2AABaCXdhCWgFCWLnCV8BAAB2CWKpCV_DAAC2CWJVCWIbCWDXAAAMCWHjCWGlAAB0AABuAAEYAADQAACaAAEeCWfZCWOBAAB2CWSDCWRbAADgAABaCWebCWdVCWcjCWbpCWYXAAAKCWalAAHWAABuAABMAAEYAACaAABaAAA0CW-DCWvnCWubCWlBAADoCWnXAAB-CWtZCWsVCWrlAAB0AABuAACaAAEyAADQCW1BCW0bCWzZAAAAAAA0AABaCW9ZCW8bCW7VCW6XAAAKAABwAACaAABaAAA0CXSZCXRXCXGnCXFVCXEbAAAKAADQAACaCXMBCXLVCXKbAAAKAABaAACaCXQVCXPbAAAKAABaAACaAADOCXcBCXbXCXapCXZnCXYVAAC4AACaAAA0AACUAADOAAFEAAAuCc-TCaHhCYefCXjRAAAuCYBnCXwFCXnBAABqCXvDCXqXAACMCXspAAGyCXuZAAAwAAD8AAAQCXyZAAAwCX6DCX1XAACMCX5BCX4bAACIAAAEAAEyCX8XAACMCYABCX_dAABkAABQAAAQCYdpCYOFCYFDAAGyCYNBCYIZAAAyCYKXAACMCYMbAACgAAAEAAAQCYQXAACMCYaBCYXDCYUZAAAyCYWbAACgAAAECYZbAACgAAAICYcbAACgAAAIAAHYCZoRCY9ZCYuFCYjBAAEkCYtDCYmbAAHACYolAAD4CYqpAAAyCYsnAAAwAAAIAAAQCYwnAAAwCY4DCY1BCY0pAAAyAAHYCY3lAAD4AAGUCY8BCY7pAAAyAAHYAAAQCZTDCZCFCZBbAAIAAAAECZMBCZHnCZGbAACIAAAECZLbCZKpAACgAAD8AAAECZQnCZPXAAA8AAEyCZSXAAA8AAEyCZnBCZgFCZbnCZYXAAA8CZabAACIAAAECZfbCZepAACgAAD8AAAECZiXAAA8CZmbCZlpAACgAAD8AAAEAAAQCZyZCZrnAAAwCZvBCZupAAAyAAHYCZxpAAAyAAHYCaGnCZ3BCZ2bAACIAAAECaFDCaAFCZ_VCZ8XAAACCZ-lAAAWAABuAABUCaEVCaDbAACIAAAEAABUAAAQAAA0Cc9nCawfCaVFCaMBAABqCaUDCaRRCaQpAAGyAAEGCaTpAAGyAAEGAAAQCanDCagZCaZRAAA0CadBCacpAABMAAEGCaflAABoAAF2CakBCajpAABMAAD8CamrAADGAABiCarZCaqlAABoAAF0CavBCaurAADGAABSAAAQCb2RCbJZCa8BCa1FAAEkCa5DCa4pAABMAAEGCa7lAAGYAAF0CbIDCbFFCbAbAAHACbCVAAHUCbElAAGYAAG2CbHlAAGYAAF2AAAQCbpBCbeFCbPDCbObAADoAAAECbdbCbcVCbTXAAAGCbVdAADkCbXlAAAcCbbpCbarAADmAAHEAAD8AABUAAAECbiDCbhpAABMAAD8CborCbnVCbmdAADwAABQAABUAABSCb1DCbuFCbtVAAHUAABUCb0rCbzpCbyXAAA8AAEyAAD8AABiAAAQCceBCcFFCcEZCcDVCb8DAAEsCcCbCb_XAAAGCcBlAAAcAABuAAEgAAEWAABmCcLDCcKZCcJbAAAAAAEgAABmCcdVCccZCcbXCcapCcZbCcYjCcXdCcWlCcVrAAA6AAFQAAF0AAFOAAEEAAEgAAEGAADWAABmAAEWCc8DCcpFCcoVCcnbCckXAAACCcmlAAAWAABuAAEgAAEWCc7ZCc6VCc5bCc4XCc3dCc2jCc1lCc0pCczrAAA6AAFYAAEGAAF2AAEEAAFWAAG4AAEgAAEWAABmAAAQAACCCgAZCelBCdkFCdRnCdERAAEkCdGfAABqCdQVCdPbCdKDAAAACdMXAAAGCdOlAAAcAABuAADQAACaCdTRAAEkCdjfCdibCdXDAAAACdhVCdgpCdbXAAAkCddlAAAiCdfdAAAoAAIKAAHYAACaAAAIAAHQCd2DCdznCdsfCdpRAAA0CdrbAAAAAADQCdwRCdvbAAAAAADQCdypAABMAAEeCd1bAAAAAAAICeWhCeVXCeCfCd7RAAA8CeBdCd-pAADECeAnAABkAAHYAAFSCeERAAA8CeUpCeTnCeSVCeRjCeQbCePdCeOlCeNrAAA6AAFUAAFuAAFSAADQAAEYAACaAAHQAAEeAADOCeknCeffCeeXCebRAAA0CedlAABoAAF0AADOCejRCeiXAAA8AADOAAAuAACCCf_DCfEFCerRCeqbAAHAAADQCe5fCeupAAGyCe4hCexjAAGwCe3nCe2VCe1XAAACAAH6AACaAAHYAAEGCfDhCfCpCfBjCe-XAADeCfAlAABWAABuAAEYAAEeAAAuCfunCfTfCfIRAAA0CfQhCfPXCfOVCfNdAABkAAFaAACaAAG6CfSlAABoAAF2CfbRCfYhCfXXAAA8AAG6CfalAAGYAAF2CfthCfsVCfrXCfqbCfpdCfojCfnlCfmpCflrAAA6AAFcAAEeAAFwAAEYAAFaAADQAAG6AACaAAAuCf-hCf5fCf4dCf3XCf0RAAA8Cf2lAABoAAGUAAG6AADkCf9RCf8dAADwAADkAAHQAACCAAAQAAAaCnTTCjKhChBnCgGZAAAwCgsLCgdBCgKFAAB2CgUDCgNbAACICgTRCgQfAAAuCgSpAABMAAEMAACeCgWXAACECgcRCgZfAAAuCgblAAB0AAEoAADKCgfbAACICgrRCgifAAAuCgqDCgnFCgmpAAC2AAEMCgpXAACEAAEyAAAAAACeCgwBCgvbAACIAAAEChARCgzfAAAuCg_DCg4FCg3bAACIAAAECg-rCg9pCg8bAACIAAAEAAD8AABiAAAQAAAsCilfChERAAAuCiKZChnBChUFChLDChKVAAEsAAD0ChTVChOlAAD6ChQLAAB2ChSpAAAyAAHYAAD0ChYDChXbAAAAAADMChmXChbpAAAyChldChkVChflAAB4ChjLChibAAAKAADMAAHYAAD0AACQAADKCh_DCh0FChzbChspAAAyChyVChvXAAACChxLAADgAAHYAAD0AADMCh-bCh3pAAAyCh9LCh8VCh7lAAD6AAGUAAD0AAHYAADMCiFFCiEbCiDpAAAyAABMAADMCiJbCiIpAAAyAABMAADMCikLCiXBCiWbCiPFAAB2CiTDCiSpAACgAAEmCiVpAACgAAEmAACeCijDCieFCidbCicpAACgAAEmAACeCiibCihpAACgAAEmAACeAAEiAAAsCjFRCjEpCi1FCiuDCirZAAAyCitbAACgAACcCi0BCixZAAAyCizLAAB2AAA4AABsCi_BCi8DCi5ZAAAyCi7bAACgAACcCi-bAACgAACcCjDDCjCbAACgAACcAABsAADcCjJbCjIpAACgAADcAABaCleLCkJnCjwRCjvfCjcFCjRBAAB2CjTXAADICjbpCjWDAAC2CjYbAABaCjaZAAA0AAAAAAEGCjqDCjlBCjgbAABaCjiVAAGaCjkjAAGCAAEECjnXAADICjpZAAA0AAEyCjsXAADICjulAAB0AAF0AABACkIbCkHVCj6FCj1BAAB2Cj3XAAAMCj5lAAB0AADsCkEDCj9BAADoCj_XAAAMCkDZCkClAAB0AADsAAEyCkGXAAAMAADKAAD0AADMCldfClARCkhBCkOFAAB2CkYDCkXbCkSZAAAACkWVCkVpAACwAAEGAAGkAAC8CkcVCkbpAACwAAEGCkglCkfXAABuAAACAAAWCk_DCkwFCkrVCkqbCknXAAACCkppAACwAAEGAAC8CkvbCkupAADAAAEGAAC8Ck2VCk1bCk0pAACwAAEGAAC8Ck-bCk9ZCk8lCk7pAADAAAEGAAGUAAGkAAC8AAA2ClcZClJFClEBAAB2ClIDClHbAADgAAC8AAA2ClTDClSbClRVClOBAAAAClQlAAHWAAGUAAD0AAC8ClbBClaVClZbClYXAAAKAADKAAC8AAD0AAA2AAC-AABACnSfCmJRCmInCl3BCloFCllZAAA0ClnbAABaAAAECluDClrZAAA0CltbAABaAAAEClwZAAA0Cl2rCl1VCl0pAACwAAD8AABUAABSCl5ZAAA0CmHDCmAFCl_pCl-VAACwAABUAAD8CmGrCmFVCmEpAACwAAD8AABUAABiAAAQAACCCnRZCmyBCmZFCmYnCmXVCmQDAAEsCmWbCmTXAAAGCmVlAAAcAADsAADMAAD0AACCCmfDCmenCmdVAAEsAAD0AACCCmxnCmwVCmvXCmupCmtbCmsjCmrdCmqlCmprAAA6AAFQAAF0AAFiAAEEAADMAAEGAADKAAD0AACCCnQDCm9FCm8VCm7bCm4XAAACCm6lAAAWAADsAADMAAD0CnPnCnOVCnNXCnMbCnLdCnKjCnJlCnIpCnHrAAA6AAFYAAEGAAF2AAEEAAFeAADMAAG8AAD0AACCAAAQAAAsAABACrhhCpqLCppRCogfCnbnCnabAABaAADQCn1BCnqZCnfFAAB2CnjDCniVAAEsAACaCnpXCnoVCnnbAAAKAADQAACaAADOCn0bCntFAAB2CnxDCnwpAADAAACUCnzpAADAAACUAACACoNDCn-FCn9VCn6XAAACCn8jAACuAAH6AACaCoIZCoHVCoGbCoDXAAAKCoFjAACuAAH6AADQAACaCoMbCoLpAADAAACUAACACoXFCoWZCoVbCoUVCoTpAACwAABMAACaAADQAAFECofZCoeXCodVCocbAAAKAADQAACaAADOAAFECpKnCozFCokBAAB2CooDConpAAC2AAEMCoyZCoxbCowVCotXAAAKCovlAAB0AAEOAACaAADQAAFECo_DCo-bCo3BAADoCo5XAAB-Co9ZCo8lAAB0AAEOAAEyAADQCpJXCpGZCpFVCpEbAAAKAADQAACaCpIbAAB-AACAAADOCpYDCpXbCpWZCpPFAADgCpRBAAAACpVVCpUlAAHWAAGUAACaAAC0AACcCpcFCpbBAAB2AABsCpoBCpnpCpmbCplXCpkZCpjVAAAKAACaAAC0AADOAACcAADcAABsAAASCrgZCqbfCqaRCqFBCpwnAAA0Cp4FCp3VCp0DAAEsCp2pAACwAAHYAACaCp8DCp7bAAAAAAAICqEXCqDdCqCVCqBpAACwAAHYAACaAAFSAADOCqHnAAA0CqZDCqQFCqPVCqMXAAACCqOpAACwAAHYAACaCqYbCqXdCqWVCqVpAACwAAHYAACaAADkAAAIAAAQAAASCrfRCq-BCq9nCqoFCqjDCqibAAAAAADQCqlXAAEyCqnlAAGUAAEOCqsDCqrbAAAAAADQCq8XCq7pCq6lCq5bCq4VCq3dCq2jCq1rAAA6AAFoAAEIAAFSAACaAADQAAEoAAEMAADOAAA4CreDCrLFCrKpCrJbCrEXAACiCrIjCrHlAABWAAEOAAEIAADQAAEMCrdnCrcVCrbXCrabCrZdCrYjCrXlCrWpCrVrAAA6AAFsAAEMAAFyAAEIAAFaAADQAAG6AACaAAA4AAAQAAASAAAaCsTfCsSRCrrnCrmZAAA0CrqLCrpbAABaAACAAAAaCsRZCr-BCr9bCr2FCr1VCryDAAAACr0pAACwAAEGAACaCr4DAAAACr8VCr7pAACwAAEGAACaAACICsQDCsPbCsIFCsHVCsEXAAACCsGpAACwAAEGAACaCsOLCsNVCsMXAAAKAAB6AACaAACCAACIAAA2AAAwAAASAABADD0JC4ZHCz0LCvzBCuiFCtJTCskhCsdfAABACsfRAAASCshnAACCCsjZAAAaAAA0CsyDCsnRAAASCspVAAHkCsvfCssnAAA4CsuXAAG6AAAOCsxXAAG6AAAOCs0RAAASCtAfCs3nAAA4Cs5ZAAAaCs7lAAFyCs_VCs-pAAECAABKAAGiCtCXAAG6CtIVCtHbCtGlAAAeAABuAABeAAAOCt_hCtgDCtVRCtOfAABACtQnAACCCtSVAAHSCtUXAAG8AAAOCtXnAACCCtZfAABACtfZCtcVAAEsCtepAAFKAACwAAA0CtinAACCCtuRCtlfAABACtnZAAAsCtplAAF2CttVCtspAAD-AABKAAGiCtwfAABACt-ZCtzrAABiCt9bCt6VCt3lAAAiCt5XAAEyAABuCt8XAAEyAAAOAABaAAA0CuTnCuIDCuDbAADoCuFfAAA4CuHpAABMAACgCuKfAAA4CuSRCuNXAAG8CuPdAADkCuRlAAGUAAB4AAAuCuhZCugbCuXDAAAACudlCuaRAAAsCucfAAFyAAAuCufXAAEyAAB4AACIAAAwCvyDCvHRCuufCunhAABACupTAAASCurnAAA4CutbAAH-AACICuwTAAASCu8hCuznAACCCu1VAAHSCu3bAAH-Cu7XCu6lAADsAAGiAAAOCu-bAAH-CvAVAAHSCvGnCvFXCvEpAABMAACgAAAOAACICvdfCvKhAABACvWTCvNnAAA4CvPVAAHkCvRbAAGoCvVXCvUlAAEOAAGiAAAOCvYnAAA4CvcbCvbZAAAAAAAwAACICvnbCvgTAAGoCvmhCvjnAACCCvlZAAAAAAA0AAAuCvxnCvqhAACCCvwTCvtVAAHkCvvpAABMAACwAAAuAABaAABgCxXnCv-ZCv3fAAA4Cv5RAAAsCv7TAAAaCv9hAACCAAAuCxEFCwrDCwYXCwDfAAA4CwFVAAACCwRRCwITAAASCwKhAACCCwMbAACiCwQpCwPdAACQAAAqAAAyCwTbAACiCwXpCwWdAACQAAAqAACwCwqVCwbfAAA4CwdhAACCCwnTCwgdAAIKCwmbCwjlAAAWCwlRAAASAABuAAAqCwplAAAWAAB4AAAOCwtfAAA4Cw5RCwwhAACCCwyTAAASCw4bCw3VCw2dAAIGAAEuAAEsAAAACxDVCxCbCw9hAACCCxBTCxAdAAIKAAEuAAAuAAAAAAEsCxWDCxVVCxIfAAA4CxKhAACCCxOTCxNdAAIKAAAoCxUbCxTRCxSdAAIGAAAoAAAuAAGQAAEwAABgCzBFCyQDCxxXCxulCxjRCxehAADsCxgTAAASCxibAACiAACICxrfCxmTAAEOCxobAACiCxqhAABAAACICxtbAACiAABaCxwVAAACAAGiCyPVCyCRCx7hCx2fAABACx4lAAAWCx6pAAD-AABKCx9TAAASCyBbCyAlAAAWAAB4AABeCyObCyFlAAAWCyNfCyMpCyJTAAECCyLhAABAAAB4AABKAABuAABeAAAOCyuZCyTRAAAsCyffCyWTAAAaCyYhAABACyebCydlCycrAAHIAAGEAAGWAACICytbCysVCyjTAAAaCyrXCyqlCyprCyohAAHEAAAuAAGEAAGWAAByAAGaAABaCzAbCy_pCy-VCy3RCy0hAAD-Cy2TAAASAAAwCy9fCy6TAAECCy8hAABAAAAwAAA0AAEsAABMAAAACzzDCzgZCzFRAAAsCzRfCzITAAAaCzKhAABACzQbCzPlCzOrAAHIAADmAAGUAACICzfbCzeVCzVTAAAaCzdXCzclCzbrCzahAAHEAAAuAADmAAGUAABwAAGeAABaCzyVCzxbCzwpCzpRCzmhAAD-CzoTAAASAAAwCzvfCzsTAAECCzuhAABAAAAwAAA0AABIAAGQAAEwAABgC3InC2BZC0kBC0PFCz-DCz7bAAAACz9XAAEyAABeC0AXAAEyC0ClAAGUC0ITC0FfAAC0C0HRAAASAABuC0OhC0LRAAC-C0NfAABAAABuAAB4C0jDC0SbAAAAC0UVAAEsC0WpAABMC0cRC0ZhAAC-C0bTAAASAACgC0ifC0fTAAC0C0hhAABAAACgAACwAABgC1ChC0nTAAAwC0pRAAC-C1BDC1AFC03XC0uVAAACC0wbAACiC0yfAABAC02pC01jAADeAACuAACwC0_VC0-bC07lAAAWC09fAABAAABuAABeAAAOAAB2AAAQC2ADC1_FC1sXC1XfC1IRAAA0C1KVAAACC1WlC1NTAAC0C1PbAACiC1RjAABWC1VpC1UdAACQAAAqAACgAAGiC1ZVAAACC1bbAACiC1nRC1eTAAASC1mlC1hjAABWC1lpC1kdAACQAAAqAACgAAD6C1rpC1qjAADeAACuAACwC1-VC19bC12fC1xRAAA0C1zTAAC0C11lAAAWAAB4C14lAAAWC18RC17TAAASAAB4AABuAABeAAAOAAB2AAAQC2lBC2kbC2hFC2gVC2HDAADoC2JXAAAGC2LlAAAcC2VRC2OfAABaC2QTAAASC2UhC2TpAAD-AAD8AAB4C2ZhC2YfAABAAABuC2fTC2efC2dpAAECAAD8AABuAAB4AABUC2jDAADoAABgAAAEC3HFC3GDC3FVC3EbC3DpC22RC2tfAABaC2vhAAD-C2xXAAACC2zlAAAWC21TAAASAAB4C24XAAACC26lAAAWC2-TC29fAAECAABuC3CfC3BhAABAAAB4AABuAAD8AAAEAABUAAAQAAB2C4CBC4BbC4ApC3XZC3ODAAAAC3WFC3TVC3SlAAAiAAB0C3VXAAEyAAAOAABgC3_VC3sRC3bfAACwC3dhAAD-C3nDC3kFC3hXAAACC3jTAAASAAAwC3mTAAASAAAwC3rFC3qTAAASAAAwAABgC3-fC3vTAAECC35DC32FC3zXAAACC31hAABAAAAwC34hAABAAAAwC39FC38hAABAAAAwAABgAAA0AABUAAHYAAAIC4YDC4XFC4WbC4VpC4SVC4JXAAACC4PRC4MhAAD-C4OTAAASAACEC4RlAAAWAAB0C4UXAACiAAAOAAHYAAAIAAB2AAAQC_BfC7sRC5ZnC4-BC4rFC4gZAAA0C4ibAABaC4qLC4lTAAHQC4nhAACCC4pXAABwAABeAAAEC49DC4ubAABaC4wVAAGaC4yZAAA0C48LC41TAAHQC43hAACCC47XC46lAABuAAD6AAAOAAAEAABgC5AZAAA0C5UFC5RDC5EbAABaC5IVC5HXAAACAABeC5QLC5PXC5MTAAHQC5OlAABuAAGiAAAOAAAEC5TbAABaAAAAC5YDC5XbAABaAAGQAABgC63BC6yLC6TFC5wTC5fhAAAuC5lDC5iVAAHkC5kXAAG6AAAOC5nlAAFwC5vVC5qXAAG6C5ubC5tpAACwAABKAABeAAGiC6EhC5zZAABmC55DC52VAAG0C54XAAG4AAAOC57XAAG4C6DVC6CbC5_pAACwC6BlAAF2AABKAABeAAAOC6SZC6PVC6ObC6JDAAAAC6LlAAAiC6NpAACwAABKAACIC6RlAAE8AAD6AAAwC6xDC6ihC6XTAAAuC6ZVAAG0C6bbAAIEC6hXC6eZAABmC6glAABuAAGiAAAOC6sTC6lVAAHkC6nbAAGoC6rXC6qlAABuAAGiAAAOC6wbC6vZAAAAAAAwAACIAABgC62bC61pAADAAAHYAAAIC7RFC7MDC6_XC68VAAACC6-lAABuAAGiC7HLC7GVC7DpAACwC7FlAAAWAABKAAAOC7LbC7KpAADAAAHYAAAIC7QbC7PpAADAAABMAADoC7rDC7mZC7lLC7WhAABmC7gbC7bVC7apAACwAABIC7flC7eTAAAaAAGgAAGUC7kXC7jlAABuAAGUAABOAAB2C7qbC7ppAADAAABIAAGQAABgC-IZC9NFC8WBC73nC72bC7zDAAAAC71XAABOAAA8AADMC8NLC76TAAAaC8EhC7_DC7-VAAEsAAD0C8BrAABiC8DXAAEyAAA8C8MbC8LVC8IDAAAAC8KlAAAiAAD4AAD0AACIC8VbC8UVC8RDAAAAC8TdAAAoAAC6AAD0AAAIC8cDC8bXC8abAACiAADMAAA8C80nC8zLC8gTAAAaC8ihAACCC8ybC8xVC8wXC8vdC8ujC8tlC8spC8rrAAA6AADyAAD2AAD4AADuAADwAAA8AAD0AADMAAAQC9MLC9LbC84TAAAaC88hC87rAAHEAAGEC9KlC9JXC9IVC9HdC9GjC9FpC9ErAAA6AADyAABMAADuAADwAAD0AAA8AAD4AADMAAAQC-HDC9SBC9RbAAAAAADMC9qnC9pLC9WTAAAaC9YhAACCC9obC9nVC9mXC9ldC9kjC9jlC9ipC9hrAAA6AADyAAD2AAD4AADuAADwAAA8AAD0AADMAAB2C-GLC-FbC9uTAAAaC92hC91VC90dC9zrAAHEAADmAADkAAD0C-ElC-DVC-CXC-BdC-AjC9_pC9-rAAA6AADmAABIAADuAADkAAA8AAD0AAD4AADMAAB2AABgC-4BC-3bC-cnC-ZFC-ODAADoC-YLC-RhAACCC-VTC-UXAABOAAA8C-XlAAGUAAD4AAAsC-bDAADoAABgC-2LC-nTC-gDAAGoC-mFC-llC-kVAAAeAAD0AAGYAABgC-1hC-wDC-vlC-sFAAF2C-ujAAHqAAGAAAGYC-0FC-zlAAF2AAGYAABgAAAwAAAsAACeC_AFC-_DC--bC-9XAACiAAA8AACeAAEiAAEkDCZnDBQFC_bBC_MbC_HXAABOC_LVC_KlAAAcAABoAAAOC_QZC_PrAABiAADGC_aRC_ZLC_UhAACCC_YTC_XdAADkAAAqAAEAAAAEAACeDAtRC_8DC_lXC_gbAACiC_krC_jpAACSAAEMAADGC_7VC_6bC_xhC_wpC_rTAACIC_vjC_ulAAAWAABoAACoAAEMC_5TC_4pC_3jC_2lAAAWAABoAACoAAEMAACMAABeAAAODAUZDATLDAATAAAaDAChAACCDASXDARbDAQVDAPdDAOjDANlDAMpDALrAAA6AADGAAEMAABoAAEIAAEQAAESAAEAAACMAAAQDAsLDArbDAYhAACCDAcTDAbdAAIKAAEuDAqVDAppDAoXDAndDAmjDAllDAkrAAA6AADGAABoAAEIAAEQAAAgAAAyAAESAAAAAAAQDBHZDA8TDA7bDA6VDAzhAAAwDA3DDA2XAAACAAA8DA5LAAAaAAAQAAD0AADMDBGhDBFXDBCDDBBVAAACAAD0DBELAACCAAAQAAA8AAAuDBPDDBObDBNVDBMXAAACAAA8AAD0AACeAAEiDCYDDBZBDBUbAADoDBYRDBXpAABMAAEMAADMDB7ZDByRDBxLDBeTAAAaDBghAACCDBwXDBvbDBuVDBtdDBsjDBrlDBqpDBprAAA6AADGAAEMAABoAAEIAAEQAAESAAEAAACMAAB2DB2TDB1LAAAaAAB2DB6hDB5LAACCAAB2AAAuDCXRDCWLDCVbDCUpDCBhAACCDCHTDCGVDCFdAAIKAAAoAAEwDCTVDCSXDCRdDCQjDCPlDCOrAAA6AABiAABoAAEIAAAoAACMAAESAAEMAAGQAAB2AAEkAABgDDbBDDQRDDPLDDAFDC_bDC-pDCnDDCiZAAAADCkTAAGoDCmhAAH0AAAwDCzTDCqZAAAaDCylDCthAACgDCvXAAG6DCxVAAAeAAAOAABoDC3hDC2lAAF2AABoDC9VDC8ZDC7XAAAkAACMAAAwAAESAADcAACcDDODDDNbDDMpDDFTAAGoDDHhAAH0DDLVDDKZAAAAAAAwAAESAADcAACcAABgAAA4DDabDDZZDDUDAAAADDYFDDXXAAEyAAA8AABgAAA0AABaDDzDDDyFDDxbDDwpDDhXAACiDDvRDDoTDDnlDDmjAABWAACoAABoDDuhDDtlDDsjAABWAACoAABoAACMAAA8AADcAACcAABqAABsDOkTDIThDFQnDD5ZAAAwDEpBDD8bAACIDEWHDEVLDEEFDEBfAAA4DEDXAAB6AABeDEUDDEHVAAGcDEJfAAA4DEPRDEOXDENdAAIGAAAqAAAODETXDESpAABMAACwAAAOAABgAAAEDEoRDEZfAAAuDEdFDEcrAADmAADGDEnDDEgVAAGcDEmXDElLDEklAAB4AABoAAAEAAAOAABgAACeDFLFDFIDDEtbAACIDE7HDEyVDExXAAACAABeDE6LDE5XDE2fAAA4DE4lAAB4AAGiAAAOAAAEDFHRDE-fAAAuDFGXDFFrDFCVAAACDFElAAB4AABoAADGAABeAACeDFKbAACIAAAADFPDDFObAACIAAGQAABgDHKBDGvHDGqLDGJFDFiZDFXfAABYDFZRAAAsDFfVDFclAAD6DFeXAAEyAABuDFhXAAEyAAAODF2RDFlfAAAuDFrDDFoXAAG8DFqVAAHSAAAODFtlAAF6DFvXAAG8DF1bDF0VDFzpAACgAABKAAAOAABeDGIfDF9DDF6XAAG-DF8VAAHaAAAODF_lAAFyDGBXAAG-DGHbDGGVDGFpAACgAABKAAAOAABeAAA0DGpDDGYfDGNRAAAuDGPZAABYDGRbAAIMDGTVAAHaDGXXDGWlAAB4AAGiAAAODGkRDGbbAAH-DGdVAAHSDGjXDGgZAAAsDGilAAB4AAGiAAAODGobDGnZAAAAAAA0AABaAABgDGubDGtpAACgAAHYAAAIDHFfDGyRAAAuDG8ZDG3FDG2XAAEyAAA8DG7DDG6bAAAAAADMAABgDHEbDHDLDHCVDHBlAAD6AAGYAAD0AAAsAACeDHJbDHIpAACgAADcAACcDIMDDHtFDHebDHPpAACgDHXHDHWlDHTXAAB4DHVVAAAWAAAOAABKDHdfDHaRAAAuDHcXAACiAAA8AADcDHsLDHnHDHmXDHjlAAB4DHlVAAACAAGiAABeDHrfDHqRAAAuAADMAACcAAAIDIHZDH8fDH7LDHyRAAAuDH2bDH1pAAAyAABIDH6XDH5lAAB4AAGUAABOAAB2DIGHDIBbDIApAAAyAABIDIFXDIElAAB4AAGUAABOAABqDILbDIKpAACgAABIAAGQDISFDIRbDIQpAACgAABMAADoAABgDM3nDLAFDItBDIqbDIZDAADoDIffDIcRAABaDIelAAGUAABGDIpHDIkVDIjlAAAcAABGDIoRDInlAAGUAABGAAEWAABADIsrAADmAACmDJpDDJOfDI5RDIybAABaDI4XDI1VAAACDI3lAABuAABGAABeDJHHDJCbDJBlDI-XAACiDJAVAAAWAAAOAABGDJGrDJFpAACSAAEGAACmDJNVDJMbDJLXAAACAAA8AADMAAD0DJoHDJZVDJWbDJTXAAACDJVlAAAWAABGDJYXAAACAABeDJnRDJmlDJfbDJeXAACiAAAODJlrDJkXDJjjAABWAAEEAAAOAACmAABGAAEWAABADKdZDKEfDJtRAAA0DJxHDJwLAAA4AAAQDKDVDKCbDKBLDKAXDJ_dDJ-jDJ9lDJ8pDJ7rAAA6AACmAAEGAABGAAEEAADwAAA8AAAQAADMAAD0DKcHDKJRDKILAAAsAAAQDKbbDKaVDKZLDKYXDKXdDKWjDKVlDKUpDKTrAAA6AACmAAEGAABGAAEEAAEUAAA-AAAQAAEWAAEgAABADK_LDK4HDK3bDKifAAA4DKoRDKnVDKmdAAIGAAEuAAEsDK2VDK1lDK0XDKzdDKyjDKxpDKwrAAA6AACmAAEGAAEEAAEUAAAgAABGAAEWAAAADK-RDK9fDK8bAABaAAAAAABAAAEiAAAQDM2DDLdBDLEbAADoDLWfDLRRDLIVAAGaDLKZAAA0DLQLDLPlDLOXAABuAAAOAABGAAAEDLVHDLUpAABMAAEGAADMDLcHDLbRDLapAABMAAEGAAEgAABADMRZDL4fDLhRAAA0DLlHDLkLAAA4AAB2DL3VDL2bDL1LDL0XDLzdDLyjDLxlDLwpDLvrAAA6AACmAAEGAABGAAEEAADwAAA8AAB2AADMAAD0DMQHDL9RDL8LAAAsAAB2DMPVDMObDMNLDMMXDMLdDMKjDMJlDMIpDMHrAAA6AACmAAEGAABGAAEEAAEUAAA-AAB2AAEgAAEWAABADMfRDMebDMVfAABaDMdHDMcLDMbVDMadAAIGAAAoAAEwAAB2AABAAAGQDM1HDM0LDMjfAAA4DMzVDMybDMxXDMwdDMvjDMulDMtpDMsrAAA6AABiAAEGAABGAAEEAAAoAAA-AAEgAAEWAAB2AAEkAABgDN3DDN2bDNdFDNOHDNNLDNGBDM_ZAAAADNFVDNCRAAHSDNEXAAACAAGmAAGkDNMlDNJXAACiDNLVAAAWAAAOAABGAACCDNcfDNTRDNSpAADAAAEGDNbZDNaVDNXBAAAADNZXAAACAAA8AAD0AAC-AABADN1BDNsHDNrLDNiZAAAADNqVDNlRAAHSDNpfDNopAAGuAAEGAAA0AAGkAACCDN0fDNxRDNwpAADAAAEGDNzZAAAAAAC-AABAAABEAAC8DOjFDOiBDOhbDOQHDOPLDOGZDOFlDOARAAAsDOCfAAFyDOEVAAAiAAEWAABGDOOlDOJfAAFyDONRDOMXAAG8AAGmAAA0AABGAACCDOgfDOZRDOYlDOVZAAE8DOXpAADAAAEGAABGDOfZDOelDOddAAAoAADwAABGAAC-AABAAAC8AAA2AABgDTMhDR7ZDQSFDQRXDOqBAAEyDO4DDOvfDOuVAAACAACaDOzHDOyVAAACAACaDO3RDO2bAACiAADQAAASDPonDPBfDO8RAAA0DPAHDO_LAAA4AAAQAAASDPXHDPGRDPFLAAAsAAAQDPWVDPVbDPULDPTdDPSjDPRlDPQpDPPrAAA6AAEaAAEeAAEcAAEYAAEKAAAQAADQAACaDPnRDPmVDPlbDPkpDPjjDPidDPhlDPgrAAA6AADGAABoAAEKAAEIAAEMAADQAACaAAASDQQLDP9fDP8dDP7VDPyRDPxbDPwpAACwAABMAADQDP6bDP5lDP4rDP3HAAHIAAASAAGEAAGWAADQAACaAADiDQPHDQARAAAsDQObDQNVDQMdDQLlDQKjDQJpDQIrAAA6AAEaAABMAAEYAAEcAADiAACaAABaAABsAAAQAABCDR6DDQXBDQWbAAAAAADQDRPnDQifDQbRAAA0DQhXDQgHDQfLAAA4AAB2AAASAABCDQ6HDQnRDQmLAAAsAAB2DQ5VDQ4XDQ3bDQ2LDQ1dDQ0jDQzlDQypDQxrAAA6AAEaAAEeAAEcAAEYAAEKAAB2AADQAABCAACaDRORDRNXDRMVDRLbDRKLDRJdDRIjDRHlDRGpDRFrAAA6AADGAAEMAABoAAEIAAEKAAB2AADQAACaAABCAAASDR5LDRkfDRjVDRibDRXRDRWpAACwAABIDRhdDRgXDRflDRerDRdHAAHIAAASAADmAAGUAABCAADkAADQAACaDR4HDRnRAAAsDR3VDR2bDR1XDR0lDRzdDRyjDRxpDRwrAAA6AADmAABIAAEYAADkAAEcAABCAABaAACaAABqAAB2AABgDSvFDSubDSHnDSCBDSBXAABOAABCDSGDDSFXAACiAABCAAFEDSXDDSOHDSNLDSMXAACiAABCAAAaDSWfDSVRDSUVDSTpAACwAACUAACaAAASAAC0DStBDSkHDSjLDSilDSdfAAFyDShRDSgXAAG8AABCAAA0AAGOAAAaDSsfDSrRDSqVDSppAACwAACUAACaAAASAAC0AAFEAACADTLDDTKBDTJbDS0nAADoDTAHDS_LDS-VDS5RAAHSDS9fDS8jAAGsAAGKAAA0AACaAAAaDTIfDTHRDTGVDTFpAACwAACUAACaAAASAAC0AACAAAE4AABgDVGnDUPfDTwZDTjFDTUBDTTXAAEyAABCDTWRAAA0DTiHDThVDTgbDTdDDTcXAAACAABCDTfLAAA4AAAQAADQAACaAAASDTvDDTmRAAA0DTuHDTrBDTqbAAAAAADQDTtLAAA4AAB2AAASAABgDUIFDUHbDT8BDT7VDT2RAABaDT6HDT5XAAAGAABCAAASAACaDUGDDUFVDUEpDUBRAABaDUDXAAACAABCAAAyAACaAAFEAACADUODDUNBDUMbAADoAACAAAE4AABgDVFHDVERDU1FDUgBDUfbDUeVDUXDAADoDUbZDUaXAAAGAABCDUdXAAAGAABCAACaAADQDUsZDUrVDUqbDUnDDUmXAAACAABCDUpLAAAsAAAQAADQAACaDU0DDUzVDUybDUxXAAACAABCAACAAACaAAFEDVDDDU-ZDU9VDU6BAAEsDU8LAAAsAAB2AACaDVCBDVBbAADoAACAAAE4AABgAAAuAABADVyZDVfDDVebDVTfDVSVDVNBAAAADVRFDVQXAAACAABCAABEAACaDVdHDVcRDVXBAAAADVbFDVaXAACiAABCAABEAAAuAABAAACIDVxFDVwBDVvbDVofDVnlDVmXAAEyAABCAABGDVuHDVtRDVsXAAEyAABCAAAuAABAAACIAAA2AABgAAAw"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06852
