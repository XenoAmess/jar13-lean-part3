module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel05528MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1952, 1984, 1632, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 258, 260, 264, 513, 514, 548, 560, 584, 592, 1025, 1026, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [129], [130], [257], [258], [132], [514], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15372, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨273420, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨15466, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨273514, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402538, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660492, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨531562, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨660586, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨789516, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨918540, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨918634, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨922, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨816, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨15552, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨15760, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨144576, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨144784, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660672, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660880, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨918720, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨918928, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1542, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨273574, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4665, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1285, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨50438, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1632, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4496, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4618, ⟨[(1,7), (3,7), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨144396, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1360, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨5132, ⟨[(2,7), (3,7), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨79884, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨208908, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨725004, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4444, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨204, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨4361, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨71692, ⟨[(2,5), (4,5), (2,7), (3,7), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53612, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨544259, ⟨[(2,5), (4,5), (0,7), (1,7), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨560640, ⟨[(2,5), (4,5), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165376, ⟨[(2,5), (4,5), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨99840, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨83459, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨148995, ⟨[(2,5), (4,5), (0,7), (1,7), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨49253, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨83200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨544000, ⟨[(2,5), (4,5), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨148736, ⟨[(2,5), (4,5), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49200, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1619, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨53514, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83504, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨544304, ⟨[(2,5), (4,5), (0,8), (1,8), (1,9), (2,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨149040, ⟨[(2,5), (4,5), (0,8), (1,8), (1,9), (2,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4410, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543824, ⟨[(2,5), (4,5), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨148560, ⟨[(2,5), (4,5), (0,8), (2,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨49238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨4768, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨338112, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨854208, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨544777, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (3,7), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨467136, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨983232, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨152585, ⟨[(2,5), (4,5), (0,7), (3,7), (2,9), (3,9), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨87049, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨80208, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨209232, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨596304, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨725328, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549545, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨149161, ⟨[(2,5), (4,5), (0,7), (3,7), (1,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨83625, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨209088, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨725184, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨80133, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨209157, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨596229, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨725253, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4549, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67845, ⟨[(2,5), (4,5), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨71872, ⟨[(2,5), (4,5), (2,8), (3,8), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53702, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨549379, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨544410, ⟨[(2,5), (4,5), (1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨149146, ⟨[(2,5), (4,5), (1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨83610, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨80182, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨596278, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨209206, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨725302, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨550089, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148681, ⟨[(2,5), (4,5), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1738, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨80038, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨596134, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨549120, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨209062, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨725158, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1481, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨80480, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨209504, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨596576, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨725600, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨80437, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨596533, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨209461, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨725557, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨80021, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨209045, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨596117, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨725141, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149760, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49306, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98357, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨112800, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨241824, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨628896, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨757920, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50528, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨49321, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1379, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5312, ⟨[(2,8), (3,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨282880, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨545024, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨337932, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨466956, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨854028, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨983052, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨112650, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨628746, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨241674, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨757770, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨112787, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨241811, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨628883, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨757907, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨869, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨98387, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨937, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨16019, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532115, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨145043, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨661139, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1436, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨50604, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨96314, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨612410, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨225338, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨741434, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82019, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨96419, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨612515, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨225443, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨741539, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨96400, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨612496, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨225424, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨741520, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨15779, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨531875, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨144803, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660899, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50768, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4515, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565760, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨166400, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨81974, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨50693, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨50844, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨295059, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨543798, ⟨[(2,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨549462, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨99587, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨148534, ⟨[(2,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148485, ⟨[(2,5), (4,5), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨294969, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨150019, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨150102, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨148579, ⟨[(2,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨99632, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨273600, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨789696, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549477, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨543749, ⟨[(2,5), (4,5), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨549893, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨543843, ⟨[(2,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨150117, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨82121, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨886944, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1015968, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4806, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨983129, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨531622, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67920, ⟨[(2,5), (4,5), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨598352, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨327769, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1016585, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99077, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨854, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨99152, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨15509, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨64677, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53957, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53904, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨68192, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨205408, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1334, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨165168, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨560432, ⟨[(2,5), (4,5), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨4755, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166245, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨565605, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨565507, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨166147, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164960, ⟨[(2,5), (4,5), (1,8), (2,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨566368, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨64662, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨580758, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598624, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨789904, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨983958, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4716, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨205318, ⟨[(2,5), (4,5), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨82694, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨82076, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨99738, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨99228, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (3,7), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨176138, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561162, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨176275, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561299, ⟨[(3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨112697, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨241721, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨628793, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨757817, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨15449, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨306229, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨822325, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨560181, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨435253, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨306259, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨822355, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨560211, ⟨[(2,5), (4,5), (0,7), (1,7), (0,8), (2,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨435283, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨164947, ⟨[(2,5), (4,5), (0,7), (1,7), (0,8), (2,8), (1,10), (4,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164917, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1589, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨306182, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨560134, ⟨[(2,5), (4,5), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨164870, ⟨[(2,5), (4,5), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨531605, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨144473, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660569, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨531545, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨283222, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨53852, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53769, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨283184, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨271008, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5209, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99273, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1708, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨789152, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨289797, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨283139, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨64602, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨289872, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨283728, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨545366, ⟨[(3,6), (4,6), (1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AxsVAZjdAG6RACfBAAGFAAA6ABQNAAJJAABGAAnDAAMLAAEOAAOTAAAgAAaZAARHAABWAATnAAEUAAVhAABqAAXlAAESAAZjAABuAAEcAAmPAAdHAADeAAfhAABqAAlXAAijAABuAAknAABsAABQAABYAACGAA7HAAqPAADeAAsZAABWAAyLAAvfAAEKAAxhAABqAAD6AA0hAABqAA2jAABuAA6nAA5bAADYAADaAADcAA9hAABqABHZABGfABBjAABuABDnAAEUABFlAAESAAEcAAD6ABPfABKjAABuABObABNnAADYAABQAABOAAD6ABwZABTHAABWABlDABWTAAAgABkPABZLAAFoABbhAABqABdnAAEUABfjAABuABjbABifAAC2AAEoAAG-AABUABvLABsfABpTAAD8ABrPAAC8AABUABuhAABqAAD6AABKAB4TABzDAAAgAB1fAAD8AB3hAABqAAD6AB6hAABqACWLACNHACCPAB_fAAEMACBDAAAYAAD6ACEjAABuACMDACHfAAC2ACLnACKXAABsAAC4AACoAAGgACPjAABuACVDACUnACTbAADYAABOAABQAABCACeXACZjAABuACdbACcnAABsAADmAADiAAG8AD9JACiNAABGADkLAClfAABwAC_ZACoTAAAcACqnAAEUAC2FACtHAABIACvjAABuACxhAABqACzlAAESAC1PAABAAACSAC4jAABuAC6hAABqAC8lAAESAC-PAABAAACSADBTAAAcADVDADEFAAHAADGjAABuADIhAABqADQHADLPAAAYADPnADOXAABsAAC4AACoADUXADTnAABsAABQAABYADjHADYhAABqADajAABuADePADdFAAFAAAD6ADibADhnAADYAACoAACmAABCADmhAABqADwZADpPAABAADrnAAEUADtlAAESADvjAABuAACSAD0TADzfAAD8AAEoAD8XAD3jAABuAD7bAD6nAABsAADmAADiAAG8AE7fAEATAAD8AEWZAELHAEEFAABIAEKNAEHLAAEKAEJDAAB0AAAEAAAyAEVPAEONAAEQAEQhAABqAESnAAEUAEUlAAESAAGqAAA0AEiLAEZNAAEKAEhFAEcDAAA8AEgHAEfPAAFCAAHGAABCAAAyAE6DAElFAAA8AEnhAABqAEtXAEqjAABuAEsnAABsAADuAE5NAE4HAE3PAEyjAABuAE2bAE1nAADYAADqAADoAACGAAA4AAAyAAAEAFVZAFMNAE_PAAEQAFLHAFCFAABIAFILAFFDAAEeAFHhAABqAAD6AFKhAABqAAEAAAA0AFUFAFPHAABIAFRhAABqAFTlAAESAAGqAAAyAFXhAABqAGjDAGILAF1FAFcNAABKAFuPAFfHAAAYAFhjAABuAFjTAAAwAFnnAFmXAABsAAFsAFtlAFsXAFrbAAA2AAFqAAFsAAGiAFwjAABuAF0nAFzXAABsAAC4AACoAGBHAF4PAAAYAF6jAABuAGANAF_nAF-bAADYAADyAAD2AAAyAGHXAGEjAABuAGGnAABsAABQAABYAGKjAABuAGWnAGNbAADYAGVFAGUNAGTHAGSPAABUAAEEAAH2AAEoAAEAAGiPAGhHAGcTAGbFAAAwAAEAAGgNAGfFAABUAADuAADmAAH6AAEIAGzPAGqHAGpNAGoFAABUAAD6AAE0AGyLAGtjAABuAGxnAGwbAADYAAEkAAEmAAAEAG1jAABuAG5nAG4bAADYAAEsAAEwAQgBALTJAIENAHZDAHATAAByAHCfAAC2AHKHAHFZAAIsAHHLAAAEAHJPAAA0AACGAHMFAAAyAHOhAAB-AHQjAACCAHYXAHTnAACAAHXZAHWlAAI8AAEcAABQAAFsAHpHAHcZAAIsAHeFAAAyAHghAAB-AHofAHjLAABwAHlPAAA0AHnTAAFmAACGAAD6AHrFAAAyAHthAAB-AH_ZAH-fAHxTAAFmAHzjAACCAH1lAAI8AH9bAH8nAH5LAABwAH7PAAEQAAAYAAEcAAEYAAD6AIDfAICTAAFmAABCAAD6AJUFAIZTAIIDAAAwAISHAILLAAISAINZAABIAIPfAAFyAIRhAAFwAAEoAIUfAAFyAIWLAAISAIYhAAFwAAEoAIbhAAFwAI7LAIefAABwAIsHAIhjAAGAAIrXAIknAAGSAImPAAA0AIqbAIplAAACAACSAAFqAAFsAIuDAAAEAI6ZAI3XAIynAAGSAI2bAI1lAAI0AAHqAAFqAI5jAAGAAAFsAABCAJLZAI-HAABIAJKXAJHbAJGfAJDDAAC2AJFPAAG0AAAYAAEoAJJnAAGSAAHYAAG8AJTXAJOjAAGAAJSbAJRnAAGSAADmAADiAAG8AKCTAJxDAJkHAJZZAABCAJbPAAA0AJdfAAC2AJfhAABkAJhjAABmAJjLAAAEAAEoAJmhAABkAJojAABmAJsZAJrPAAHGAABUAJwnAJvbAAC-AABOAABQAKBLAJ8HAJ1fAABwAJ3ZAAA4AJ5PAAA0AJ7hAAB2AAD6AJ-fAABwAKAhAAB2AAD6AABKAKeHAKPLAKGfAABwAKIDAAAEAKMZAKLhAACWAAD6AKOPAAA0AAGgAKVhAKSZAACWAKUPAAA0AACGAKXPAAA0AKdZAKcfAKbDAAC2AABKAAEoAACGAK2LAKhDAAAEAK1ZAKkfAABwAK0hAKzPAKsXAKpbAAFWAKrnAAFYAAFqAKyjAKvbAAFaAKxnAAFcAAFqAAFsAABUAAD6AABCALMhALLDALKPALJZAK8fAAC2ALCXAK_bAAFWALBnAAFYAAFqALIjALFbAAFaALHnAAFcAAFqAAFsAAHeAABUAABKALSZALRDALQfAAC2AAEoAABKAAHeAOLTAMEDALXFAAAwALnHALaZAABCALeNALdPAADSAABAALghAABkALmXALjjAABmALlnAABcAACeAAGmALphAABkAL5NALsjAABmAL0ZALvlAAI2ALznALybAAC-AAEYAAEcAL4nAL3bAAC-AABOAABQAMDZAMCXAL9jAABmAL_nAABcAMBlAAI2AAEcAAGmAABSANEHAMVFAMIZAABIAMUPAMLNAABUAMNhAAFwAMTXAMQnAAGSAMSjAAGAAACeAAGmAABAAMjZAMeNAMZPAAEQAMbfAAImAMdhAACWAAD6AMgfAAImAMihAACWAAD6AMrhAMqPAMnLAACkAMpNAAGaAABKAABAAM3NAMuLAAA-AM2PAMxjAADQAM1nAM0bAADOAADKAADMAABAANDXAM8jAM7fAABgAAD6ANCnANBbANAfAABeAAD6AACaAACeAAGmANefANHFAAFyANPNANKLAAA-ANOZANNPAAEQAAAYAAB8ANRhAABiANdZANcXANVjAABgANXnAABeANbPANaLAACGAABKAABUAAGmAABSAN6ZANlNANiPAAEQANkLAAA-AAAYANzFANohAAFwANyLANxXANsnAAGSANwlANvbAAI0AAGoAAHqAAGmAAEoAN5hAN4LAN3PAACGAABUAABKAAD6AOChAN9FAAFwAOBNAOALAAA-AAB8AABSAOKFAOJnAOGbAAGUAOIjAAGAAAEkAAHuAAD6APlZAOoHAOPFAABIAOhNAOSPAAEQAOgLAOVDAAEeAOXhAACWAOZjAACUAOffAOcnAACMAOelAACOAAHcAAD6AAAcAOjhAACWAOnfAOmDAAC2AAGwAAGyAO2NAOrPAAEQAO1LAO0DAOvFAABKAOxfAAC2AOzhAAFMAAHoAAAaAAAcAPKFAO5hAAFwAPJfAPIXAO9DAAC2APDbAPCPAPBLAAG2AAAcAAAaAPHLAPGnAAGSAAGoAAAcAAGmAAGyAPghAPfDAPeLAPdPAPQfAAC2APWXAPTbAAFOAPVnAAFQAAFqAPcjAPZbAAFSAPbnAAFUAAFqAAFsAABUAAAcAAGwAPkDAPjfAAC2AAGyAAGwAQDNAQCLAP3DAPqFAABKAPuHAPtPAAAYAABAAPwhAAFMAPyjAAGIAP2XAP1nAAGWAABQAABYAQBHAQAPAP7FAABUAP9fAAEMAP_hAAGaAAD6AABAAABCAAAcAQPhAQGFAAFwAQOHAQNDAQMLAQLPAAAYAABAAAAcAAGwAABSAQfLAQYFAQXXAQUnAAGSAQWjAAGAAACeAAGmAQeHAQdPAQcfAAEMAAGyAABAAABSAAAcAWuJASLNARUTAQlLAAA-AQ_ZAQoPAAEQAQqfAAFmAQ4DAQtFAAAwAQvhAAB-AQ3XAQylAAI8AQ0jAACCAQ2nAACAAAGeAAC0AQ-HAQ7FAABIAQ9hAAB-AAD6AAAYARBfAAFmARDhAAB-ARNDARGFAAAwARMXARJjAACCARLnAACAAACwAAC0ARTHARSFARRPAABUAAFoAAD6AABWARyZARXPAAEQARxDARgLARbFAABKARdfAABwARfhAAB-AAGuARwHARjFAABIARtfARmlAAHqARqXARpbAAI4AAIqARshAAB-AAC0ARvhAAB-AAGuAAE2AAAgASKDAR7FAR2LAABKAR6PAR5HAABUAABWAACGAR9hAAB-ASJXASAjAACCASIHASHfASELAABwASGPAAD-AACGAAGuAABWAAC0AAAgAUhTAS0fASdFASQDAAAwASSLAABwASYHASVZAABIASXPAAF0AAFoAScPASbZAAG6AABWAAAYASfhAABiAStZASiLAABwASsDASlHAABCASrXASojAABgASqPAAG6AABUAAC0AABKASzXASwjAABgASynAABeAACwAAC0ATmLATLZAS-FAS5HAABIAS7DAAAwAS9lAAIoAAHqATAhAAB2ATCPAACGATElAAIoATKXATJHATIDAABCAAD6AABUAAC0ATNhAAB2ATbFATQDAAAwATaHATTPAAIwATVjAAB6ATZXATYnAAB4AACoAAC4AABWATlXATejAAB6ATkHATjPATinAAB4AACwAACyAABWAAC0AUGFATxHATwhATrZAABIATtDAAAwATvPAAHkAAFoAAEoATzDAAAwAUFZAUEPAUDhAT8XAT5bAAFWAT7nAAFYAAHMAUCjAT_bAAFaAUBnAAFcAAHMAAHOAAEoAAAYAABWAUghAUfDAUOHAULPAADEAUNZAABCAACyAUePAUdZAUWXAUTbAAFWAUVnAAFYAAHKAUcjAUZbAAFaAUbnAAFcAAHKAAHIAABWAABUAABKAAEoAV_FAVKHAUvhAUmZAABIAUuDAUpfAAD6AUrLAAFuAUtPAAHkAACGAAAgAU_LAU-DAUzfAABwAU1jAAF-AU9XAU4nAAF4AU6PAAAYAU8ZAABIAACoAAFsAAAgAVBZAABIAVJPAVIXAVHfAVGDAAD-AAAgAAEoAAG8AACGAV-DAVdLAVOfAABwAVQhAAFuAVcPAVTjAAF-AVbXAVWnAAF4AVabAVZlAAA2AAGsAAFqAAFsAAIuAVxhAVwPAVhfAAD6AVvZAVoXAVlbAAFWAVnnAAFYAAFqAVujAVrbAAFaAVtnAAFcAAFqAAFsAABWAAE2AV9PAV8fAV7XAV6ZAV3bAAHUAV5nAAHWAAHYAABWAAG8AAEoAAE2AAAgAWtLAWqhAWpDAWWHAWFfAABwAWHPAAAYAWVZAWOXAWLbAAFEAWNnAAFGAAFqAWUjAWRbAAFIAWTnAAFKAAFqAAFsAACyAWoPAWnZAWafAABwAWgXAWdbAAFWAWfnAAFYAAFqAWmjAWjbAAFaAWlnAAFcAAFqAAFsAABWAABUAAAgAWsfAABwAAGuAAEyAYCZAXHNAWyPAAEQAXGHAW7DAW2FAABIAW4LAAEeAW6TAABCAAAcAW9FAABIAXFTAXCfAXBLAAA-AAAEAXELAAA-AAAEAAAgAAA0AYBFAXKHAABIAXeTAXXfAXOhAABiAXWXAXRDAAAwAXVPAXULAACGAAAEAAA0AAGmAXZDAAAwAXdLAXcPAACGAAA0AAAEAYADAXzhAXyLAXxPAXkfAAD6AXqXAXnnAADWAXpbAADUAAFqAXwjAXtbAADaAXvnAADcAAFqAAFsAAA0AAAcAX_fAX-LAX9XAX4nAAIWAX8lAX7bAAIUAAGoAAGqAAGmAAAcAAGyAAAgAAAyAYohAYXTAYGfAABiAYWHAYVPAYONAYLLAAA-AYNDAADSAAAEAYUFAYRDAAAwAYTLAAIwAAAEAAAyAABAAABWAYnDAYmLAYlHAYgFAYdfAAD6AYfPAAAYAABAAYkNAYjPAAAYAABAAAAyAABWAAAcAAAgAZOFAY3NAYyDAYtLAABKAYxHAYwPAABUAABAAABWAY2HAY1PAABUAABAAABWAZNPAZGTAZFHAY8DAAAwAZEXAZDfAZAnAABeAZCjAABgAACeAAE0AAGmAABWAZMLAZLDAZKHAAAYAABWAAAgAAAcAABAAZiNAZZLAZYHAZXPAZUTAAA-AZWDAAAYAAAgAABAAABWAZhDAZgHAZfTAZePAADSAABAAAAcAABWAAAEAAAyAk5ZAcmNAZnPAAEQAa7HAZqFAABIAaUDAZtLAAEeAaLfAZ2BAZxJAAIsAZzTAABCAZ1RAABWAAAcAZ4TAABCAaKhAZ7nAAHuAaFbAZ-jAAEkAaAXAAEgAaERAaDlAAHqAAIyAAD4AaJRAaIlAAHqAAIqAADYAAFwAaTJAaOBAAIsAaQRAABGAaSTAABCAAD8AABwAasBAaXJAAIsAajLAaaTAAA-AagfAadRAABWAafhAAEoAAHiAaiRAABWAAD8AarfAaoTAanhAABiAAFuAaqRAABWAAAcAABwAa6fAaxTAawhAABiAAFwAa5RAa0JAABGAa4LAa3hAAEoAAFwAAAEAAAgAAC2AbnLAa-TAAA-AbefAbTBAbKJAbDRAABGAbFFAAAyAbHDAAAEAbJhAAEoAAHiAbQFAbNRAAA6AbPDAABKAAAaAbShAAEoAAHkAbVhAAEoAbdFAbYDAABKAbcRAbbJAABGAAA0AAAgAAFwAbmRAbhJAABGAblBAbkDAAEOAAD-AAA0AAD8AcXBAcEJAbrRAABGAcDDAcAfAbvTAAByAbxFAAAyAb9XAb0nAAIKAb8bAb3jAAIOAb5hAAE0Ab7lAAIGAAEcAADYAb_jAAIOAAD4AcCTAAByAAD8AAAYAcWfAcNTAcMDAcJFAAAwAcLhAABiAAHkAAAYAcVRAcQFAAA6AcUDAcThAAF8AAHkAAAYAAAcAABwAclfAcgTAcbhAABiAcfFAceDAAAwAAAYAAFwAckRAcjJAABGAAA0AAE2AAEMAgiFAcpHAABIAe7BAcsRAAA6AeYfAdDTAcwDAAAwAcyhAABiAdCJAc1LAAISAc_XAc4nAABeAc6jAABgAc-PAc9bAAG0AADYAAAYAdBjAABgAAD4AAB-AeDJAdYLAdHDAAAEAdVXAdKnAAICAdUbAdNPAAG0AdPjAAIQAdRhAAEAAdTlAAH-AACSAADYAdXjAAIQAAD4AdyPAdjDAdchAAD6AdiXAdfnAAHyAdhbAAG0AADYAAG8AdpXAdmbAAG0AdonAAIaAADYAdxhAdwjAdtbAADyAdvnAAD2AADYAAD4AAG8AeCDAd1hAAD6AeBXAd-bAd5jAAIYAd7lAAIUAd9nAAIWAACSAeAnAAIWAADYAAG8AAAYAeXhAeGDAAD6AeWLAeVPAeOnAeLXAAEGAeNjAAEIAAD4AeUbAeRXAAECAeTjAAEEAAD4AADYAAAaAAAcAAB-Ae6TAexJAecLAAISAeeDAAAwAewPAenXAemhAejbAADwAelnAAD0AADYAAEoAevhAeujAerbAADyAetnAAD2AADYAAD4AAEoAAAYAe5hAe0DAAAwAe4LAe3PAACGAAD-AABwAAB-AAD8Af3fAfahAe_DAAD6AfBTAABiAfZRAfUPAfFJAABAAfTLAfMnAfJXAAEGAfLjAAEIAAGEAfSbAfPXAAECAfRjAAEEAAGEAAC-AAAEAfYLAfXJAAGKAAA0AAAYAAAgAf2JAflTAfkPAffRAABAAfhDAAAwAfjLAACGAAFMAAGaAf1PAfoRAABAAf0DAfxXAfsnAAIWAfwbAfvlAAIUAACOAADYAfzjAAIYAAD4AAAgAAGaAAB-AghDAgYLAgPPAf8TAAAwAgORAf_JAABAAgNhAgGXAgDnAADWAgFbAADUAAFqAgMjAgJbAADaAgLnAADcAAFqAAFsAAB-AAD8AgXhAgSTAAAwAgWRAgVJAAHAAAA0AAD8AAGaAggJAgfPAgcRAABAAgeTAAAwAAD8AAEMAABwAAC2Aj6hAi9fAgmTAABiAiCDAhLHAg0BAgrRAABWAgtnAAHuAgzbAgwjAAEkAgyXAAEgAAD4AADYAhCLAg3nAAHuAhBJAg6RAAB8AhAbAg9jAAEkAg_XAAEgAAD4AADYAAAyAhEnAAHuAhKbAhHjAAEkAhJXAAEgAAGYAAGQAhpBAhoPAhPRAAF8AhZJAhSnAAHyAhYbAhVjAAEsAhXXAAEqAAD4AADYAhnLAhgnAhdXAAEGAhfjAAEIAAD4AhmbAhjXAAECAhljAAEEAAD4AADYAAAcAABUAiBPAh8LAh7JAhuRAABAAh0nAhxXAAEGAhzjAAEIAAD4Ah6bAh3XAAECAh5jAAEEAAD4AADYAAAyAiARAh_JAABAAAAyAAEyAABUAi8LAinJAiGRAAGKAimBAiXHAiKPAAA0AiQXAiNbAAH0AiPnAAH4AADYAiWjAiTbAAH2AiVnAAH6AADYAAD4AilPAienAibXAAEGAidjAAEIAAD4AikbAihXAAECAijjAAEEAAD4AADYAABUAAAgAi7BAi6RAi3PAiwnAitXAAEGAivjAAEIAAGGAi2bAizXAAECAi1jAAEEAAGGAAF6Ai5HAABWAABUAAGwAAAyAABKAjlBAjUDAjJRAjGPAjDJAABAAjFLAAFoAABwAjIHAABWAABUAjTTAjQPAjNJAAHGAjPLAACGAABwAjSHAABCAABUAAD8AjkJAjbRAjYPAABAAjaHAABWAABUAjjTAjiLAjfHAAA4AjhPAACGAABUAABKAAD8AACEAj5DAj4LAjvHAjqTAABCAjuRAjtJAAB8AAAyAAD8Aj3PAjyTAACGAj2RAj1JAABAAAAyAAD8AABUAABoAAC2Ak4BAk3JAkWPAkPDAkARAABAAkCTAAHGAkOfAkFHAAA0AkHnAAHyAkNbAkKjAAHwAkMlAAF2AAEcAADYAAD8AkRRAABAAkVTAkULAACGAABKAAHiAkgLAkfHAkaDAAAEAkcRAABWAkeTAAA4AAHiAABUAk2DAklTAkkHAABCAABUAk1fAk0HAkxbAkqnAAHuAkwXAktjAAHsAkvlAAHqAACSAAG8AkzlAAHqAAIqAABUAAEoAABKAAB-AAFwAsnRAnOTAmFfAk-hAABiAlaFAlJNAlCLAAA-AlEDAAAwAlGJAABGAlIBAAA6AAAEAlZJAlMBAAA6AlSPAlPDAAAwAlRLAAAcAAFMAlUjAABgAlYnAlXXAABeAAC4AACoAAB-AlsNAldJAABGAllHAlgLAAA-AlkDAljBAAAgAAFwAAFuAlnjAABgAlrnAlqbAAFqAABOAABQAmEJAl7HAlwLAAAcAl6DAlzPAAAaAl1jAABgAl5nAl4bAAFqAACmAACoAABKAl9jAABgAmDPAmCnAmBXAABeAABYAABQAABUAAB-AmbDAmSLAmJNAAA-AmLFAAAwAmNBAAAgAmRhAmQJAAAcAAAyAAFwAmUBAAAgAmaJAmXNAABGAmZFAAAwAABoAABwAmxhAmwBAmjNAmgJAABGAmiLAAA-AABwAmlFAAA6AmrHAmqLAmpJAAAcAACEAABKAmvLAmuJAAAcAACEAABKAAC2AnDHAm-LAm1JAAAcAm5PAm4FAAIwAAD6Am9BAm8NAAA-AAB-AAC2AnCJAnBNAABGAAEoAABwAnJJAnIFAnHBAAA6AAC2AAD6AnNBAnMFAAA6AAD6AAC2ApcBAnvJAnSNAABGAncLAnVFAAA6AnXDAAAEAnbHAnaPAAA0AAGgAABCAnohAnfFAAA6AnnPAnmDAnjfAAF8AnlHAAA0AAHeAABKAACGAnuPAnrFAAA6AntHAAA0AAHeAACGAozhAoMfAnzDAAF8An1FAAA6An_NAn4LAAEoAn-PAn9lAn8HAADeAABCAAIoAACGAoLLAoKPAoJnAoIlAoFXAAGcAoHjAAGeAAGGAAIiAAI-AAGgAABKAoOFAAA6AoqNAopPAoilAoXnAoUXAACKAoWjAAAsAAFsAohbAoaXAACIAocHAADeAogDAofLAAEOAABwAABCAAFqAooLAolDAAEOAonHAADeAABCAABwAAG6AoyDAoxLAowHAovPAAAYAAG6AAIkAABwAACEApbNApMPAo3HAADeApLDAo6FAAA6ApKXApBjAo-LAAEOApAfAAHOAABwApJbApInApFLAAEOApHlAAGMAAIoAABQAABOAABYAABCApaLApZfApQFAAA6ApYHApTjAAHQApXbApWnAAHSAAFcAAFaAAHkAAG6AACGAAB-ArGJAqpHApgNAABGAp6LAprDApkFAAHAApofApnhAAGKAAFwApqPAAAYAAG4Ap5fApuhAAGKApyPApxFAAFAAAFwAp0jAAHCAp4XAp3nAAHEAACoAAC4AAC2AqkhAqdFAqYlAqHnAqAXAAASAqCjAAAUAqGDAqFfAAD6AAFsAAGEAqRDAqKfAAD6AqQbAqNXAAACAqPPAAFAAACGAAFqAqXbAqUXAAACAqWjAAEYAAGEAAC-AqcDAqbPAAFAAACGAAI2AqjDAqifAqhPAAHmAACGAABoAABKAqoPAqnFAAFAAAFwAACGArFDAqsNAABGAq0LAqvFAAHAAqzhAqyfAAGKAAImAAFwAq6hAq5FAq4fAAD6AAImAAHeArEPArDFArCnArBfArAXAAIWAAG8AAEoAACMAAFwAACGAABCAr6DArpLArcHArTFArMNAABKArShArPfAAD6ArRPAAAYAAG6AAB-ArVPAAAYArbhArafArZNAAEoAAAyAAG6AAFwArkhArjfArgNAAEoAriFAAD6AAAyAAImAroFArnNAABKAAB-AAFwArxhArwHArvfArulAAHqAAIoAABwAAA4Ar5HAr4NAr3PAr2FAABUAAFwAACGAAB-AAA4AsmfAslLAsQNAsPHAsOPAsNlAsGnAsDhAAEoAsFFAABUAAFwAsMbAsJhAAEoAsLFAABUAAFwAAC-AAI2AAHGAABCAskFAsjHAsihAshlAsanAsXXAAASAsZjAAAUAAGEAsgbAsdXAAACAsfjAAEYAAGEAAC-AAI2AAB-AABCAAAyAAAEAAC2AvXTAtUfAsrhAABiAtTnAsuXAABeAtGFAtBNAsyLAAA-As0DAAAwAs8PAs3HAABUAs7JAs6BAAAyAABWAAB8AtAJAs_BAAAyAAFoAABAAtFJAtEjAABgAAD4AAB-AtSBAtLNAtKjAABgAAD4AtRJAtQHAtPPAAA0AAC4AABYAAB-AAC0AAEUAuWDAttLAtYNAAA-AtaFAAAwAtohAtjBAteJAAAEAtiPAthHAAAYAABSAABAAtnHAtmPAAAYAACyAABWAtsJAtrBAAAEAAFwAAB-AuFhAtwFAAAwAt8NAt7PAt6lAt5nAt2XAACKAt4jAAAsAAD4AAEUAAESAAC8AuEBAuDHAuCJAuBPAAA0AAC8AABwAABaAABoAuVPAuUNAuJFAAAwAuTBAuMHAADSAuSXAuRnAuQlAAGOAAESAAEUAABYAAFwAAEoAAC8AvWHAvDhAusLAubNAAA-AulFAuklAujnAugXAAASAuijAAAUAAD4AAEUAAESAurBAuqPAupJAAA0AACEAAC6AAC2AvCBAvBPAvAlAu3NAu2nAuzXAACKAu1jAAAsAAD4AAEUAu_FAu-nAu7XAAASAu9jAAAUAAD4AAEUAABKAAESAAC8AAC2AvNPAvMFAvHNAABUAvLJAvKBAAA0AAC2AAB-AAD6AvVLAvUJAvTFAvSBAAISAAC2AAD6AABAAAC8AAB0AxrfAw4DAwLLAvoFAvdNAABKAvfhAAD6AvnJAviBAAAEAvmHAvllAAHqAAESAABWAAB-Av4hAvrNAAEoAvzHAvuPAAAYAvyBAvxJAAAEAABAAACyAv3BAv2JAAAEAABSAABWAwKBAv7JAAAEAwJNAwAHAv_PAAAYAABAAwInAwHPAwGXAwFlAAGOAAESAABYAABAAAEUAAB-AAFwAw3JAwqBAwXNAwWlAwVnAwSXAAIIAwUjAAIOAAD4AAEUAAESAwfhAwaFAAD6AwePAwdHAAA0AAHeAACGAwpXAwonAwjFAAIWAwnPAwmHAAA0AAHeAACGAAEUAAG8AwwFAwvHAwulAAHqAAESAABWAw2HAw1hAw0lAAHqAAESAAFwAABWAAAcAxqBAxLJAxGLAxBFAxAlAw_HAAGCAABCAAESAxFHAxElAAGCAAESAABCAxKPAxJHAAA0AABCAACGAxpLAxaNAxZPAxYnAxXlAxShAAEoAxUjAAAsAxWXAAGOAAD4AAESAAEUAABAAxohAxnFAxmHAxllAxknAxhXAAASAxjjAAAUAAD4AAEUAAESAABCAAGwAAB-AAAcAAAgAAD8BJ2dA-hZA20RA0FTAxyfAAD8AymDAx1BAAAgAyVJAx4LAAAcAyINAx7hAAB-Ax9FAAGwAx_HAABCAyBlAAESAyDnAAEUAyHXAyGjAAD4AAAUAAASAyKPAABAAyMnAAEUAyOlAAESAyUhAyTjAySXAAD4AAGOAAAsAAEoAybLAyYPAACGAyaHAABCAAA0AyhFAyeHAABCAyglAAESAAGCAyjlAAESAylHAABCAAGCAzULAypJAAAcAy3BAyyFAytHAABWAyvhAAFwAyxlAAESAAHqAy0HAABWAy2lAAESAAHqAzLNAzEhAy7XAAG8Ay9nAAEUAzDFAzAPAACGAzCHAAHeAAA0AAIWAzKFAzHPAACGAzJHAAHeAAA0AAD6AzNlAAESAzPnAAEUAzTXAzSjAAD4AAIOAAIIAz4FAzphAzYBAAFwAzoJAzbNAAB-AzlHAzenAAEUAzgPAABAAziXAABYAzklAAESAAGOAznPAABAAAAYAAAEAz3NAzwHAztBAABWAzvJAABSAAAEAz2PAzzBAACyAz1JAABAAAAEAAAYAAEoA0ENA0DhAz8JAAB-A0CBAz_HAABWA0BlAAESAAHqAAAEAAD6AABKA2JfA1IDA0JHAAB0A0dhA0UPA0NLAAC8A0PJAABAA0RFAAD6A0TBAAC2AAISA0WFAAD6A0cNA0ZJAAB-A0bBAAC2AAA0AABUA01LA0gBAAC2A0iPAAC8A0klAAESA0uNA0nFAABKA0pnAAEUA0tXA0sjAAD4AAAUAAASA0wnAAEUA00XA0zjAAD4AAAsAACKA1HNA0-FA05BAAC2A07PAAC6A09JAACEAAA0A1AlAAESA1CnAAEUA1GXA1FjAAD4AAAUAAASAAA-A1yLA1bhA1MPAAC8A1ONAAEoA1aFA1RBAAFwA1ZHA1UXAABYA1WnAAEUA1YlAAESAAGOAADSAAAwA1xFA1mNA1fBAABoA1hHAABaA1jJAABwA1lPAAC8AAA0A1oPAAC8A1qlAAESA1snAAEUA1wXA1vjAAD4AAAsAACKAAAwA2INA2HFA16hA13JAAB-A15BAAFwAAAEA2ABA19HAABWA1_PAACyAAAYA2GJA2DPAABAA2FHAABSAAAYAAAEAAAwAAA-A2zhA2MnAAEUA2yXA2bFA2QBAAC0A2YNA2TJAAB-A2VHAABYA2XPAAC4AAA0A2ajAAD4AABgA2hNA2eJAAB-A2gjAAD4AABgA2xLA2wDA2pPA2mJAABAA2oBAAFoAAAyA2vHA2sJAAB8A2uBAABWAAAyAABUAAAwAAA-AABeAABiA8OTA6BBA4YJA3lDA26fAAC2A28LAAAEA3SNA2_FAAAyA3BHAABCA3DhAAB-A3FlAAI2A3NnA3IbAAC-A3MXA3LjAAGEAAEYAAACA3RXA3QjAAGEAAAUAAASA3UHAABCA3WPAAHGA3YlAAI2A3gnA3bbAAC-A3fhA3eFAAFwAABUAAEoA3khA3jFAAFwAABUAAEoA33LA3whA3pHAAA4A3rNAAB-A3tPAACGA3vFAAFwAABUA3yHAAA4A30fAABwA32lAAIoAAHqA4FHA3-hA37FAAFwA39NAAB-AABKA4AfAAImA4ENA4DFAAAyAAD6AAEoA4PFA4OPA4JhAAFwA4LfAAG6A4NNAAAyAAEoAAAYA4XNA4ShAAB-A4WfA4VPAAG6AAAYAAD6AABKA42HA4bDAABCA41NA4uLA4phA4gPAACGA4iFAAFwA4knAACMA4mfAAEoA4oXAAG8AAIWA4rFAAHeA4tfAAImAAD6A40FA4xhAAFwA4zfAAImAAGKAAHAAABGA6ANA5nLA4-hA47PAACGA49FAAFwAAFAA5GFA5BDAABKA5DfAABoA5FPAACGAAHmA5MlA5JDAAI2A5LPAACGAAFAA5enA5VDA5QbAAC-A5UXA5TjAAGEAAEYAAACA5dfA5YbAAFqA5cXA5bPAACGAAFAAAACAAD6A5mXA5ljA5iDAAGEA5kfAAFsAAD6AAAUAAASA53DA5qfAAC2A52hA5zPA5yjA5vXAAC4A5xnAACoAAHEAAHCA51FAAFwAAFAAAGKA5_FA58fA57PAAG4AAAYA5-hAAFwAAGKAAHAAABGA7vJA6shA6FNAAB-A6VPA6ILAACGA6KfAAG6A6UFA6NHAAHkA6TjA6QbAAFaA6SnAAFcAAHSAAHQAAA6A6rHA6YDAABCA6qFA6bXAABYA6ljA6ebAABOA6gnAABQA6kLA6jlAAIoAAGMAAEOA6pLA6ofAABwAAHOAAEOAAA6AADeA7UfA7TFA64NA6xDAACEA6zLAABwA61HAAIkA63PAAG6AAAYA66PAAG6A7ClA69LAABwA7BDA7AHAABCAADeAAEOA7OnA7FbAAFqA7NXA7MHA7JDAABCA7LLAABwAAEOAADeAACIA7SXA7RjAAFsAAAsAACKAAA6A7uDA7tFA7kNA7ZLAABKA7bPAAGgA7dnAAI-A7flAAIiA7jXA7ijAAGGAAGeAAGcA7sLA7nPAACGA7plAAIoA7rHAABCAADeAAEoAAA6AAF8A8NNA8ELA75hA70PAACGA74FA73HAAHeAAA0AAA6A8DFA78PAACGA7-DAABKA8CfA8BHAAHeAAA0AAF8AAA6A8MFA8LDA8IHAABCA8KPAAGgAAA0AAAEAAA6AABGA9YfA9DDA8uhA8dHA8YJA8VBAAC2A8XFAAD6AAA6A8aFAAD6A8cBAAC2AAA6A8jLA8gJAABwA8iNAAEoAABGA8tJA8qPA8nBAAC2A8pNAAB-AAA-A8sFAAD6AAIwAAAcA8wBAAC2A8-NA89FA84HA81LAABKA83JAACEAAAcA86LAABKA88JAACEAAAcAAA6A9CJA9BLAABwAAA-AABGA9NLA9MBA9HJAABwA9LNA9KFAABoAAAwAABGAAAgA9XNA9WFA9VBA9ShAAFwA9UJAAAyAAAcAAAgAAAwAAA-A-ghA-FFA90NA9dJAAB-A9nHA9mjA9hPAABUA9jnAABQA9lXAABYAABeAABgA9zLA9qDAABKA9yPA9xjA9unAACoA9wbAACmAAFqAABgAAAaAAAcA-EJA99HA98jA95nAABQA97bAABOAAFqAABgA-DLA-ADAAFuA-CBAAFwAAAgAAA-AABGA-XNA-IJAAB-A-WBA-RPA-QjA-NnAACoA-PXAAC4AABeAABgA-VDA-ULAAFMAAAcAAAwAAA6A-fLA-eDA-dJA-cBAAAEAAA6AABGAAAwAAA-AABiBG1NBC6FA_jhA-mBAAFwA-oJAAB-A_KPA_BLA-sDAABKA--TA-vfAAEoA-xHAABUA-1bA-0lAAIqAAHqA-9nA-4XAAG8A-8jA-7lAACSAAHqAAHsAAHuA_AHAABUAABCA_DHAABUA_JDA_IRA_HTAAHiAAA4AABWAAAEA_SDA_RRA_OTAAHiA_QLAABKAACGAABAA_iRA_hTA_WfAAD8A_gHA_fnA_abAADYA_ejA_dlAAEcAAF2AAHwAAHyAAA0AAHGAABABAhfA_6BA_nDAAC2A_pLAABoA_zHA_sPAABUA_yTA_vRAAD8A_xJAAAyAABAAACGA_5TA_2RAAD8A_4JAAAyAAB8AABCBAMDA_9JAACEBAHRBAATAAD8BACLAABKBAGHBAFPAABUAACGAAA4BALPBAKHAABUAABWAABABAYRBAPTAAD8BATPBASHAABUAABCBAXJBAWLAABwAACGAAHGBAcPBAbHAABUAABWBAgJBAfLAABwAAFoAABABC5TBBeDBAlLAABKBA7JBAoBAAAyBAqRAAGwBAuPBAtHAABUAABWBA2nBAxbAAF6BA1XBA0jAAGGAAEEAAECBA6XBA5jAAGGAAEIAAEGBBdRBA-BAAAgBBOHBBBPAABUBBJnBBEbAADYBBIXBBHjAAD4AAEEAAECBBNXBBMjAAD4AAEIAAEGBBcPBBXXBBSjAAD4BBWbBBVnAADYAAH6AAH2BBbbBBanAADYAAH4AAH0AAA0AAGKBCWHBB5BBBiPAABUBBoLBBlRAAEyBBnJAAAyAABABBqJAAAyBB4RBBznBBubAADYBByXBBxjAAD4AAEEAAECBB3XBB2jAAD4AAEIAAEGAABABB7PAABUBCVRBCMJBB_LAAAcBCHnBCCbAADYBCGXBCFjAAD4AAEEAAECBCLXBCKjAAD4AAEIAAEGBCUnBCPbAADYBCTjBCSXAAD4AAEqAAEsAAHyAAF8BCuBBChLBCgnBCbbAAGQBCfjBCeXAAGYAAEgAAEkAAHuBCtnBCkJAAAyBCsRBCnbAADYBCrjBCqXAAD4AAEgAAEkAAB8AAHuBC4RBC3nBCybAADYBC2jBC1XAAD4AAEgAAEkAAHuAABWAABiBG0HBEjBBDofBC_DAAC2BDJLBDCJAABwBDEPAAEMBDIRBDHTAAD8AAAwAABABDTPBDMhAAGaBDSTBDPRAAD8BDRJAAA0AAHAAAAwBDnTBDWRAAD8BDmJBDZhAAB-BDhXBDcjAAFsBDgbBDfnAAFqAADcAADaBDlnBDkbAAFqAADUAADWAABAAAAwBEGhBDrJAAB-BD9TBDuPAAGaBD8RBDxDAAAgBD1XBD0jAAD4AAIYBD7nBD4bAADYBD6lAACOAAIUAAIWAABABD_PAAGaBEFRBEEDBEDLAAFMAACGAAAwAABABEiDBEhTBEKRAAAgBEQPBENLAAAYBEPJAAA0AAGKBEgJBETLAAAEBEbnBEWbAAC-BEaXBEZjAAGEAAEEAAECBEfXBEejAAGEAAEIAAEGAABAAABiAAD6BGzRBFIfBEnTAAD8BExJBEqhAAB-BEwDBEtLAABwBEvPAAD-AACGAAAwBFHLBFGDBE1PAAAYBE_XBE4hAAEoBE6jAAD4BE-bBE9nAADYAAD2AADyBFBhAAEoBFFbBFEnAADYAAD0AADwAAAwAAISBGeTBFfJBFMhAAB-BFeDBFPLAAAcBFRPAAAaBFZnBFUbAADYBFYXBFXjAAD4AAEEAAECBFdXBFcjAAD4AAEIAAEGAAD6BGLLBFyPBFjDAAAYBFxhBFmXAAG8BFqbBFpnAADYAAIWBFwjBFvlBFunAACSAAIWAAIUAAIYAAD6BGCDBF9XBF2hAAG8BF4jAAD4BF8bBF7nAADYAAD2AADyBGBbBGAnAADYAAIaAAG0BGKhBGFXAAG8BGJnBGIbAADYAAG0AAHyAAD6BGdDBGQXBGPjAAD4AAIQBGcnBGTbAADYBGbPBGajBGZhBGYlAACSAAH-AAEAAAIQAAG0AAICAAAEBGyDBGxhBGiJAAB-BGwLBGnXBGmjAAD4AABgBGvnBGujBGrPAAAYBGtbAADYAAG0AABgAABeAAISAABiAAAwAAA6AABIBJ1PBIiHBH3LBHIBBG7fAAEMBHBTBG-RAAE2BHAJAAA0AABGBHHhBHEFAAFwBHGDAAAYAAAwAABiBHcJBHLfAABwBHVTBHORAAAcBHUFBHRDAAAYBHThAAHkAAF8AAA6BHXDAAAYBHbFBHahAAHkAABiAAAwBH2RBHfDAAAYBHjfBHiTAAD8AAByBH1TBH0FBHpXBHojAAD4AAIOBHznBHsbAADYBHyjBHxhBHwlAAEcAAIGAAE0AAIOAAIKAAAyAAByAABGBIhTBICfBH7RAAD8BIBJBH-BAAA0BIADAAD-AAEOAABGBIOBBINhBIGFAAFwBIMDBIJRAAAgBILJAAA0AABGAABKAAEoBIYJBITFBIShAAHkAAEoBIXRBIWDAAAaAABKAAA6BIgRBIfFBIeDBIdhAAHiAAEoAAAEAAAyAABGAAA-BJ0FBJLDBI0BBInfAAC2BIxTBIqRAAAgBIwJBItLAAAEBIvhAAFwAAEoAABGBIzhAAFwAABiBJKJBI_LBI4fAABwBI8TBI7RAAAcAABWBI-hAAFuAABiBJJTBJEfBJDRAAD8AABWBJIRBJHhAAHiAAEoAABWAAA-AAIsBJzLBJWfBJPJAABwBJVBBJURBJTTAAD8AABCAABGAAIsBJsBBJrTBJahAAFwBJqnBJhbBJeRAADYBJglAAIqAAHqBJpjBJoXBJlRAAD4BJnlAAIyAAHqAAEgAAEkAAHuAABCBJyJBJxTBJwRAAAcAABWAABCAAIsAAEeAABIAAEQBcgRBS7BBMuJBLbZBK2hBKRFBJ-NAAAyBKILBKBDAAAEBKDHAABWBKFTAAAcBKHPAABAAADSBKKHAABWBKMPAABABKQTBKPDAAAgAAAYAAA-BKpNBKUPAABABKcTBKXLAAAcBKZDAAAgBKbHAABWAAAYBKeHAABWBKoDBKhXAAGmBKjfAAE0BKnnBKmjAACeAABgAABeAAAwBKvDBKsHAABWBKuPAABAAABUBK1LBKyHAABWBK0PAABAAABUAABKBLITBK5DAAAgBK7LAAAcBK9HAABWBLDFBLANAAAyBLCPAABAAAAYBLHfBLGPAABAAAAYAAD6BLafBLLHAABWBLNPAABABLVNBLQFAAAyBLUDBLTLAAAEAAIwAAAwBLZLBLYDAAAEAADSAAA-AABiBMXNBLeFAAAyBMWHBMDTBLiDAAAgBLwhBLlfAAGyBLnLAAAcBLpXAAGmBLvnBLslAAGqBLubAAGoAAIUAAIWBLyLAAAcBL0PAAA0BMCfBL9XBL4jAAFsBL8bBL7nAAFqAADcAADaBMBnBMAbAAFqAADUAADWAAD6BMLfBMKDBMHLAAAEBMJPAAA0AACGAAAwBMVhBMOXAAGmBMUDBMRPAAA0BMTLAAAEAACGAAAwAABiAABIBMtPBMaHAAA0BMmDBMlFBMeTAAAgBMifBMhLAAAEAAA-BMkLAAAEAAA-AABIBMsFBMrLBMqTAAAcAABCAAEeAABIAAEQBRSNBO9TBNgFBMzLAAEyBM3hBM2fAAGuAABwBM5DAAAgBNNHBM8PAABUBM-ZAABWBNMfBNHXBNCjAAFsBNGbBNFnAAFqAAFcAAFaBNLbBNKnAAFqAAFYAAFWAABwBNffBNePBNRZAACyBNZXBNUjAAFsBNYbBNXnAAFqAAFKAAFIBNdbBNcnAAFqAAFGAAFEAAAYAABwBOWHBNjDAAAgBOFLBNyhBNnPAAE2BNpfAAEoBNrXAAG8BNtZAABWBNxbBNwnAAHYAAHWAAHUBN0PAAE2BOEfBN3ZAABWBN_XBN6jAAFsBN-bBN9nAAFqAAFcAAFaBODbBOCnAAFqAAFYAAFWAAD6BOVfBOUhBOJPAAIuBOTjBOMXAAFsBOSnBOPbAAFqBORlAAGsAAA2AAF4AAF-AAFuAABwBOyhBOjLBOiZBObPAACGBOdXAAG8BOffAAEoBOhDAAAgAAD-AABIBOlDAAAgBOxfBOwjBOpXAAFsBOvnBOuPBOtZAACoAABIAAAYAAF4AAF-AABwBO8ZBO1DAAAgBO7fBO6LBO5PAACGAAHkAAFuAAD6AABIBQrfBP6LBPbFBPChAAEoBPEDAABKBPWHBPHPAABUBPJZAABWBPRXBPMjAAHIBPQbBPPnAAHKAAFcAAFaBPVbBPUnAAHKAAFYAAFWBPaPBPZZAACyAABCAADEBPxHBPwDBPfZAABWBPhPAAAYBPjhAAEoBPrXBPmjAAHOBPqbBPpnAAHMAAFcAAFaBPvbBPunAAHMAAFYAAFWAAAwBPzhAAEoBP5ZBP4DBP3PAAFoAAHkAAAwAABIBQWZBQVhBQIFBP_XAAC0BQHjBQCHAABWBQEPAACyBQGnAACwAAB4AAB6BQUDBQLHAABWBQTPBQSjBQPXAAC4BQRnAACoAAB4AAB6AAIwAAAwAAB2BQkFBQjhBQiPBQhlBQcXAAC0BQeHAABUBQgDAAD6AABCAAIoAACGAAB2BQqHBQpDBQolAAHqAAIoAAAwAABIBRDFBRChBQ1ZBQwXAAC0BQ0jBQznAACwAABeAABgBRBLBQ4DAABKBRAHBQ7XAAC0BQ_jBQ-PAABUAAG6AABgAABCAABwAABiBRRDBRQLBRLHBRIPAAAYBRKZAABWAAG6BRPZBROPAAFoAAF0AABIAABwAAAwBSKTBRtZBRWDAAAgBRmFBRlhBRaXAAC0BRkjBRdHAABWBRffAAGuBRjLBRiPAACGAAD-AABwAACCAAB-BRsLBRpPAACGBRrHAABWAABUAABKBSJPBRwDAAAgBSCLBRzHAAE2BSBFBR4fBR3hAAGuAAB-BSAlBR9XBR8hAAC0AAB-BR_bAAIqAAI4AAHqAABIBSIFBSHfBSGhAAGuAAB-AABwAABKAAEQBS6LBShZBSgfBSfhBSWDBSRHAABWBSTFAAD6BSVPAAFoAABUBSeFBSZXAAC0BSdjBScnAACwAACAAACCAAAwAAB-AAFmBS5PBS4fBSrDBSmHAAAYBSqFBSphAAD6AAB-AABIBS3FBS2hBSvXAAC0BS1lBS0jBSznAAGeAACAAACCAAI8AAB-AAAwAAFmAAEQAAA-BYJJBVSTBT5ZBTcNBTRhBTCLAAAcBTKFBTFHAABSBTHPAABABTJfAAGyAAEMBTMXAAGmBTQnBTPjAACeAAGAAAGSBTbFBTUHAABSBTWDAAGwBTYLAAAcBTaPAABAAAAYAAFwBTeLAAAcBTqDBThHAABCBTjPAABABTpFBTofBTnhAAD6AAGaAAEMAABUBT4FBT1HBT0hBTzjBTwXAABYBTynAABQAAGWAAGIAAFMBT3PAABAAAAYAABKBU3HBUqNBUXFBUChBT_DAAGwBUBfAAGyAAC2BUEDAAGwBUGLAAAcBUIPAABUBUWfBURXBUMjAAFsBUQbBUPnAAFqAAFUAAFSBUVbBUUnAAFqAAFQAAFOAAC2BUphBUafAAGyBUcXAAGmBUoDBUjbBUgLAAAcBUinAAGoAAGSBUlPAAAaBUnLAAAcAAG2AAC2AAFwBU2PBUtLAAAcBUvDAAAaBU1FBU0fBUzhAAHoAAFMAAC2AABKAAEQBVRFBVANBU_hBU8fAAGyBU-DAAGwAAC2AACWBVQPBVDLAAAcBVPDBVOhBVNjBVIfAAD6BVMnBVLlAAHcAACOAACMAACUAACWAAEeAAEQAABIBXaDBWbHBWCfBVnZBVghBVZFAAD6BVbnAAHuBVfbBVejAAEkAAGAAAGUBVmFBVjNAABSBVlLAAB8AAA-AAFwBV9NBVwFBVrhAAD6BVtLAABKBVvPAABUAACGBV8hBVzLAAEoBV1XAAGmBV7nBV4lAAHqBV6bAAGoAAI0AAGSAAFwBWBPBWALAAAYAAA-AAEQBWaFBWTNBWShBWHZAABSBWJXAAGmBWRjBWQnBWNPAABUBWPLAABKAACGAABeAABgAABiBWZLBWWZAAB8BWYPAAAYAAEQAAA-AAFyBXLFBW-ZBW3hBWsNBWhXAAGmBWpjBWknAACeBWmbAACaBWofAAD6AABeBWrfAAD6AABgBW2LBWvPAABABW1jBWynAADMBW0bAADKAADOAADQAAA-BW5PAABABW9LBW8NAABKAAGaAACkBXENBXDfBXChAAD6AACWAAImBXKPBXJfBXIhAAD6AACWAAImAAEQBXZZBXOPAABABXYNBXXhBXSXAAGmBXWnBXVjAACeAAGAAAGSAAFwAABUAABIBYIFBX5HBX4hBXpNBXgZAABSBXiXAAGmBXojBXnnBXmlAAEcAAI2AABcAABmBX3jBXwZBXtnAABQBXvbAABOAAC-BX2lBXznAAEcBX1bAAEYAAC-AAI2AABmAABkBYHZBYENBYDhBX-XAAGmBYCjBYBnAACeAABcAABmAABkBYGPAABAAADSAABCAAAwBbZNBaKFBZdTBZCHBYrLBYWhBYRZAAHeBYTDAABKBYVfAAEoAAC2BYYDAABKBYaPAABUBYcZAAHeBYqfBYlXBYgjAAFsBYkbBYjnAAFqAAFcAAFaBYpbBYonAAFqAAFYAAFWAAC2BZBDBYuZAABCBZAfBYxhAAD6BYzPAABUBY7XBY2jAAFsBY6bBY5nAAFqAAFcAAFaBY_bBY-nAAFqAAFYAAFWAABwAAAEBZSLBZNhBZMPBZHZAACGBZJfAAEoBZLDAABKAAC2AAA0BZRZBZQPAACGAAA0AACWBZcfBZbDBZYZBZXPAAGgAAA0BZahAAD6AACWAAAEAABwBZvDBZgLAABKBZmHBZlfBZkhAAD6AAB2AABwBZufBZtZBZsPBZrhAAD6AAB2AAA0AAA4AABwBZ9HBZ8hBZ7jBZ4ZBZ1nAABQBZ3bAABOAAC-BZ6PAABUAAHGAABmAABkBaJZBaIPBaHfBaGhBaFjBaELAAEoAAAEAABmAABkAAC2AAA0AABCBbGTBbFhBamLBaXZBaQXAAG8BaWjBaTbAADiBaVnAADmAAGSAAGABalHBaaXAAG8BaebBadnAAHYAAGSBagfAAEoBakDBajPAAAYAAG0AAC2AABIBbEfBa3HBa2DBarZAABCBavXBaujAAFsAAGABa1nBaybAAFqBa0lAAHqAAI0AAGSAAAEBbDjBa6XAAFsBbCnBbBPBa-bAAFqBbAlAACSAAACAAA0AAGSAAGAAABwAAFwBbYDBbPHBbOfBbNLBbMhAAEoAAFwAAISAAFyBbXLBbWZBbVfBbUhAAEoAAFwAAFyAABIAAISAAAwBcFDBb2HBb1FBb0hBbjZBbgfAAD6BbiTAABCAAFmBblfAAD6BbzTBbyjBbxlBbqbAAEYBbsnAAEcBbwLBbvPAAAYAAEQAABwAAI8AACCAAFmAAB-AAAyBcEZBcDFBcChBb7fAAD6BcBLBcAPBb_TAACGAAFmAAA0AABwAAB-AAAyAAIsBcfTBcefBcXHBcWFBcVhBcUjBcNXAAFsBcTnBcQZAABQBcSlAAEcAAI8AACAAACCAAB-AAAyBcdZBccLBcbPAACGAAA0AAAEAAIsAAC2AAByBg8BBffJBeifBeJZBeIhBc9DBcuPBctjBcqnAAEwBcsbAAEsAADYAABuBc4HBcxLAAAEBc3jBc0nAAEmBc2bAAEkAADYAABuBc6NAAE0Bc8FAAD6AABUBdZLBdYjBdNnBdCPAAEIBdEHAAH6BdKTBdHNAADmBdJFAADuAABUBdMFAAEAAAAwBdXbBdQFAAEABdSNAAEoBdUHAAH2BdWPAAEEAABUAADYAABuBdtFBdiHBddXAABYBdhjBdgnAABQAABsAABuBdsPBdrjBdmNAAAyBdonAAD2BdqbAADyAADYAABuAAAYBeHNBd2PBd1jBdynAACoBd0XAAC4AABsAABuBeGHBeFjBeETBeBnBd8lAAGiBd-XAAFsBeAbAAFqAAA2BeDXAAFsAABsAAAwAABuAAAYAABKAABqBeTNBeMFAAAyBeSHBeRhBeQlAAGqAAESAABqAABIBehPBeWHAAA0BegFBebLBeahAAEAAABqBefDBeehAAD6AABqAAEeAABIAAEQBfeTBfJZBe-LBenDAAAEBe9FBe8hBe3XBesNAAAyBeuHAAA4BewPAACGBe2jBezbAADoBe1nAADqAADYAABuBe7jBe6nAADuAABsAABuAABqAAA8BfINBfBFAAAyBfHDBfEHAABCBfGPAAHGAAFCAAA8AAEKBfVHBfMPAAA0BfUNBfThBfSnBfRlAAGqAAESAAEUAABqAAEQBfdFBfYNAAAyBfcLBfbDAAAEAAB0AAEKAABIAAD8Bg7NBf6LBf5hBfwZBftTBfmXAAG8BfsjBfpbAADiBfrnAADmAABsAABuBfvfAAEoAAD8Bf4PBf3nBf2lBf1jAACSAABuAAESAAEUAABAAABqBg6fBghZBggTBgNDBgAHAABCBgMhBgLjBgIPBgFbAACmBgHnAACoAADYBgKFAAD6AAFAAABuAABqBgfFBgejBgdhBgWHBgTXAABYBgVnAABQAABsBgcPBgZnAACoBgbXAAC4AABsAAAYAABqAABuAAHAAAAcBg5TBg4nBgtFBgsjBgrhBgqlBgpPAACSAABAAAESAABqAABuBg3HBg2jBg1hBg0lBgzPAACSAABAAAESAABqAABuAABIAAEUAAAcAABwAABGBjWFBiNNBhuZBhnTBhmhBhLLBhEXAAG8BhKjBhHbAADiBhJnAADmAABsAABuBhVHBhUjBhPDAABCBhRnAABQBhTbAABOAADYAABuBhhPBhgjBhZDAAGgBhffBhcnAACoBheXAAC4AABsAAC2AABuBhlfBhkDAAD6AAAYAAEMAABqBhtDBhsfBhrhAAD6AABqAAD8AAAgBiMHBh7DBhyLAABKBh2fBh1hAAD6AABqBh6TBh5PAABUAAC8AAD8BiLTBh-PAABUBiKLBiJhBiInBiHjBiEbAAG-BiGfAAEoAAC2AABuAAEUAABqAAFoAAAgAABWBjVJBi4DBilHBikhBibZBiUfAAD6BiajBiXbAABOBiZnAABQAADYAABuBidfAAD6BijjBiinBihlAAEcAAESAAEUAABuAABqBi3PBi2ZBixLBiwhBivjBisnAADcBiubAADaAADYAABuAABqBi1fBi0hAAD6AABqAAEKAABWAADeBjULBjTTBjIZBi9PAACGBjHHBjGhBjBXAABYBjFjBjEnAABQAABsAABuAABqAADeBjSHBjRnBjQhBjPlBjOjAAEcAABuAAESAABqAAEUAABWAAAgAAEOAABGAAA6"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 9), (2, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

theorem checked_035 : witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034
#print axioms checked_035

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05528
