module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel10554MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1936, 2016, 2032, 1152, 1792, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 132, 146, 152, 257, 258, 292, 296, 324, 328, 513, 514, 548, 552, 580, 584, 1025, 1042, 1048, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[18, 136, 144, 1028, 1032, 1040, 1056, 1088], [129], [257], [130, 136, 144], [258], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨131129, ⟨[(1,4), (3,4), (0,7), (3,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨236, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131304, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨221, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨202, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨134360, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3120, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨5200, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨4238, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4509, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7580, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130, 136, 144]⟩⟩,
  .edge ⟨6284, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5123, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨262342, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨411840, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6240, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨589904, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196613, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨660485, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393440, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨403456, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327685, ⟨[(1,4), (3,4), (0,7), (1,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨13325, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3077, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨791557, ⟨[(1,4), (3,4), (0,7), (1,7), (0,9), (2,9), (2,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1048650, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1119232, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨778, ⟨[(2,6), (3,6), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33034, ⟨[(2,6), (3,6), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4194570, ⟨[(2,6), (3,6), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131178, ⟨[(1,4), (3,4), (2,7), (3,7), (1,8), (2,8)], [130, 136, 144]⟩⟩,
  .edge ⟨5285, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨791561, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨18438, ⟨[(1,7), (2,7), (1,9), (2,9)], [130, 136, 144]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196694, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨655520, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5257, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1048669, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310805, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4234, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8285, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1123328, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6229, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨330912, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1117344, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655445, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199680, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨786442, ⟨[(2,7), (3,7), (2,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572874, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨201738, ⟨[(1,4), (3,4), (2,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130, 136, 144]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6304, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1052682, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨137226, ⟨[(1,4), (3,4), (2,7), (3,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨17488, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨34000, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨196824, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,10), (1,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3292, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨661504, ⟨[(1,9), (2,9), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1048684, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8300, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨812, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33068, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4194604, ⟨[(1,4), (3,4), (2,6), (3,6), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196656, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨533507, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨14348, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨527523, ⟨[(2,5), (3,5), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨524426, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8270, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3158, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130, 136, 144]⟩⟩,
  .edge ⟨1118211, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨200867, ⟨[(2,5), (3,5), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1051740, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131240, ⟨[(1,4), (3,4), (1,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3241, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541833, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205984, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7925760, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34976, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4263072, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162691, ⟨[(0,7), (2,7), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17411, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨10400, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4259849, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨33801, ⟨[(0,7), (3,7), (0,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9225, ⟨[(0,7), (3,7), (0,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114121, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨541840, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨4259984, ⟨[(0,8), (3,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33936, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2162842, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨17562, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9360, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1114256, ⟨[(0,8), (3,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5264, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨18636, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10252, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34828, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7865280, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [292]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13840, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨5392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2167808, ⟨[(0,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4273152, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨594944, ⟨[(0,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨35360, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3363, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨62400, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,9), (3,5,9), (2,6,9), (3,6,9)], [292]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4263456, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4293632, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1117728, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1147904, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10784, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4269056, ⟨[(0,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589827, ⟨[(0,7), (2,7), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨607232, ⟨[(0,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨556, ⟨[(1,4), (3,4), (1,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨294, ⟨[(1,7), (2,7), (1,8), (2,8)], [130, 136, 144]⟩⟩,
  .edge ⟨2129934, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214022, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨205832, ⟨[(1,4), (3,4), (0,9), (3,9), (0,10), (1,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262692, ⟨[(1,4), (3,4), (1,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295988, ⟨[(1,4), (3,4), (0,8), (1,8), (0,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨794630, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3612, ⟨[(1,4), (3,4), (0,8), (3,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590096, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9276, ⟨[(1,4), (3,4), (0,8), (1,8), (0,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨230408, ⟨[(1,4), (3,4), (0,9), (3,9), (0,10), (1,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2097678, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197144, ⟨[(1,4), (3,4), (0,8), (3,8), (0,10), (1,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196886, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨12302, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792580, ⟨[(1,4), (3,4), (1,9), (2,9), (2,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨592992, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18528, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2165856, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573149, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541, ⟨[(1,4), (3,4), (0,7), (1,7), (0,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1591308, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1054732, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8281, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1048665, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨145416, ⟨[(1,4), (3,4), (2,5), (3,5), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨139368, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162768, ⟨[(0,8), (2,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9283, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨33987, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1114179, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327875, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260035, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1054777, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨14393, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1591353, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨275, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1573395, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1607686, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534534, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨2228275, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4337715, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12819, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨655411, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1183795, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨274438, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6195, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655456, ⟨[(1,8), (2,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179744, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨534579, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨172, ⟨[(1,4), (3,4), (1,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260368, ⟨[(0,8), (3,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4294704, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16915, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨18483, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114640, ⟨[(0,8), (3,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1148976, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4270128, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1124400, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨624698, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨590362, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [130, 136, 144]⟩⟩,
  .edge ⟨608304, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3171, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4263018, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [130, 136, 144]⟩⟩,
  .edge ⟨34922, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589925, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12298, ⟨[(2,5), (3,5), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨35014, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨49166, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210702, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5174, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130, 136, 144]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨600069, ⟨[(2,5), (3,5), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053756, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10310, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [130, 136, 144]⟩⟩,
  .edge ⟨2162893, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨589965, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨165896, ⟨[(1,4), (3,4), (1,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨149514, ⟨[(1,4), (3,4), (2,7), (3,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨1641484, ⟨[(1,4), (3,4), (2,5), (3,5), (0,9), (1,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592902, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589961, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨598025, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1835014, ⟨[(1,4), (3,4), (2,5), (3,5), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327888, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6432, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2168880, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2174989, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393760, ⟨[(1,4), (3,4), (1,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1969155, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (2,7), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2175036, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨327732, ⟨[(1,4), (3,4), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1114172, ⟨[(1,4), (3,4), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨598076, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨590117, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589989, ⟨[(2,5), (3,5), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨262372, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2097674, ⟨[(2,6), (3,6), (2,7), (3,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨537, ⟨[(0,7), (3,7), (0,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3350, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130, 136, 144]⟩⟩,
  .edge ⟨6291470, ⟨[(1,4), (3,4), (2,6), (3,6), (1,7), (2,7)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3228, ⟨[(1,4), (3,4), (0,8), (3,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162742, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4272182, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12838, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130, 136, 144]⟩⟩,
  .edge ⟨1118262, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589878, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4272131, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4262, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130, 136, 144]⟩⟩,
  .edge ⟨4243, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1576220, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (2,8), (0,9), (1,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200854, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130, 136, 144]⟩⟩,
  .edge ⟨1704232, ⟨[(1,4), (3,4), (2,5), (3,5), (1,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨134153, ⟨[(1,4), (3,4), (0,7), (3,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨655509, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨266645, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,8), (2,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262293, ⟨[(1,4), (3,4), (0,7), (1,7), (0,8), (3,8)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨665600, ⟨[(2,5), (3,5), (1,9), (3,9), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17462, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130, 136, 144]⟩⟩,
  .edge ⟨33852, ⟨[(1,4), (3,4), (0,8), (1,8), (0,9), (3,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨595973, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1590332, ⟨[(1,4), (3,4), (2,5), (3,5), (0,8), (1,8), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨596016, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1590285, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664581, ⟨[(2,5), (3,5), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨267397, ⟨[(1,4), (3,4), (2,5), (3,5), (0,7), (1,7), (0,9), (2,9)], [18, 136, 144, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ap2HARdDAHQFADrLACAJAAHBAAACAAzXAAKPAAFYAAehAANVAAAQAAPbAADMAARnAAHIAATTAADyAAVNAAAaAAXfAADOAAZZAAHaAAbRAAD0AAddAABOAADgAAgZAAHaAAiVAAAQAAkbAADMAAmfAADOAAypAAxtAAqNAAAaAAsRAABEAAudAABOAAwnAABsAADaAADYAAA-AA1PAAFYABRhAA-VAA5ZAAGAAA7jAACKAA9nAAHIAAB-ABATAADyABCNAAAaABERAAD0ABGnAAHIABOZABJbAAEQABLpAAByABNjAACKAAHgABQjAACKAAB-ABhVABUNAAAaABWRAAD0ABYZAAGAABaTAADyABcdAAHiABefAAHkABgbAAEGAADgAB1bABkNAAAaABmZAAEQABoRAAD0AB0nABrlAABqABzrABuTAADyABwfAAD2ABypAABsAAA-AADWAADaAB_pAB4NAAAaAB6RAAD0AB8nAABsAB-ZAAByAADaAABeACCPAAFYACiXACFZAAHaAChVACYhACJBAAA4ACLNAAAaACNTAADyACPfAADOACRnAAGSACTbAADMACVdAABOACXRAAD0AADgACaNAAAaACcTAADyACgnACfpAABsAADGAAAqAADIADahADTVACsBACnbAAC2ACpnAADuACrjAAAsAAHgAC8bACvZAAEQACxNAAAaACzRAAD0AC1jAAD6AC7nAC4lAABqAC6dAADwAAAmAAB-ADKjAC_RAAD0ADBNAAAaADDTAADyADFZAABuADHfAAEIADJdAAD4AADgADMRAAD0ADSnADPpAABsADRlAABqAAAyAAHgADVNAAAaADZZADYbAAEQAADEAAASADkVADdNAAAaADfTAADyADjnADipAABsAADGAAAqADmNAAAaADqZADpbAAEQAADEAAASAGDXADuZAAHaAEyVADxBAAA4AEDNAD0JAACWAD2bAACUAD4PAAAAAEAhAD7fAADOAD9nAAGSAD_jAABoAABSAECpAAA8AADGAEfnAEGhAAGSAEUJAEJPAACSAELfAADOAENbAADMAEPTAAECAERdAABOAETRAAG6AADgAEWpAABsAEejAEZbAADMAEbfAADOAEdPAACSAADGAACKAExjAEihAABoAEwJAElfAADOAEndAABOAEpTAAECAErbAADMAEtRAAG6AEvPAAG-AADgAAAqAAFSAFuhAFpJAE-BAE3NAAAiAE5nAADuAE7TAAEcAE9jAAAsAAFSAFGNAFBPAAAAAFDnAAAqAFFjAABQAABSAFUnAFJTAAFsAFLfAADOAFNbAADMAFPPAACSAFRdAABOAFTRAAEEAADgAFojAFXTAAEMAFZfAADOAFbdAABOAFdbAADMAFlPAFgtAAC8AFipAADGAFkrAADAAACmAFnRAAEOAADgAAFSAFtNAFsPAAAAAADIAAASAF-JAF5NAFyBAAAiAF0bAACUAF2PAAAAAF4pAAA8AAA-AF9nAF8pAABsAAA-AADaAGCNAGBPAAAAAADIAAASAGnhAGcBAGNPAGIJAAG2AGKZAAAUAGMNAAAAAAAoAGRVAGQZAAAeAABwAGbJAGUNAAAiAGWTAAEcAGaZAGZbAAEQAACwAAAoAAAQAGiPAGfZAAAUAGhNAAAAAAAoAGmZAGlbAAEQAACwAABwAHDJAG0PAGrBAAG2AGtZAAAUAGxVAGwNAAAAAAAoAGzNAAAAAAAoAG-VAG5BAG4bAAC2AACwAG9ZAG8bAAEQAACwAABwAHCbAHBZAAEQAABwAACwAHPVAHKZAHHPAAAUAHJbAAEQAACwAHOnAHNPAACSAABwAAHqAAAQAMWBAJxJAIchAHVPAAG2AHpVAHYZAAAeAHgLAHbXAAAQAHdnAADuAHfjAAAEAAB-AHiNAAAiAHoXAHljAABoAHnnAADuAABSAAAoAILLAH-XAHtjAAAEAHvnAADuAHxpAAC4AHzTAAG4AH1ZAAFQAH3NAAAiAH5tAACyAH7RAAE8AH9rAACsAADQAIAjAAAEAICnAADuAIEpAAC4AIGTAAG4AIKbAIJZAAF4AAB-AAHgAINTAAG4AIPNAAAiAIZXAIWjAITnAADuAIVlAABMAAD8AIYlAABMAAAwAIblAABMAAD8AJCVAIfPAAG2AIzLAIiXAAAQAIkNAAAiAImZAAAeAIwnAIpjAAAEAIrTAAG4AItbAACMAIvlAABqAAAyAIyjAAAEAAB-AI1NAAAiAI_XAI4jAAHWAI6TAAG4AI-lAI9nAABqAABSAAAwAJBZAAAeAAAoAJULAJFjAAAEAJJZAJIXAAFQAABoAJTXAJMNAAAiAJSnAJPTAAG4AJRpAABsAAA-AADaAABoAJWPAAG2AJoXAJhjAJaZAAB0AJgpAJdNAAAiAJfnAABsAADaAAA-AJjNAAAiAJnnAJmpAABsAAFUAABSAJqNAAAiAJwZAJtTAAG4AJvpAAByAABkAAAoALJhAK0VAJ1ZAAAeAJ3nAADuAKhXAKYLAJ7NAAFwAJ9jAABoAJ_PAACgAKPTAKCfAAC0AKEbAAC2AKGtAACyAKIpAAC4AKKrAACsAKMRAABAAKOdAACuAACmAKRfAAC0AKTbAAC2AKVRAADeAKXdAACuAADgAKajAABoAKgNAKdpAAA8AKfPAAAMAABSAAFSAKtLAKsjAKlNAABGAKnbAAC2AKpfAAC0AKrlAABMAAESAAB-AKzNAKwbAAC2AKyPAAAMAABwAAAoAK6PAK3NAAAMAK5ZAABaAAASALIZAK9pAAByALBLALAbAAF4AADEALHXALEjAAB0ALGnAADuAABSAAAQAADIAL7VALwLALTPALOXAACgALQnAACSALSNAAAMAAAqALZNALWXAAFwALYpAAA8AADGALvnALsXALdjAAHWALfZAAAeALpTALiRAABAALkbAACMALmfAAC0ALolAABqAAGaALrpAABsAADGALupAABsAADGAAAqAL0XALzjAAHWAACKAL2ZAAAeAL6nAL5PAACSAABwAAHqAMLLAMCPAL_ZAABaAMBNAAAMAAASAMKZAMHNAMGpAAA8AADGAMJpAAByAADGAADIAMVXAMQZAMPjAAB0AACKAMUPAMTnAACSAADaAADIAAAQAPwhAOhJANeVAMtPAMcZAABaAMkLAMfXAAAQAMhjAACKAMjnAACSAAB-AMmNAAAMAMonAACSAMsjAMrXAABoAAAoAAFSAM7ZAMwjAABuAM4LAMzXAAAQAM1nAADaAM3bAAF4AAHgAM6nAADaAABSANRLAM-XAAAQANAjAACKANQnANDTAAFsANFNAAAqANHRAAEEANJlAABqANPbANMpAABeANOdAADwAAAmAAAyAAB-ANdXANUjAABoANcnANXNAAAqANZTAAFsANblAABqAAAwAABSAABwAN-PANhnAACSAN7jANkLAACKAN6XANnZAABaANpNAAAMANrTAAEMAN5lANufAAGMANwtAAC8ANybAAAyAN0dAAGOAN2pAADGAN4rAADAAACmAAA6AAA4AN9ZAABaAAAuAOULAOTXAOCjAACKAOOnAOFZAAHqAOHTAAFsAOJNAAAqAOLfAAFqAONlAABqAAHwAOSZAORbAAF4AAHuAAAuAAA4AOgXAOZjAOYZAAB0AABIAOfnAOcTAAFsAOelAABqAAD8AABSAAA4APVVAOsjAOrLAOmXAABoAOoZAABuAOqNAABGAABgAAACAPGnAOvZAADaAPFLAO-XAOzPAACSAO1NAAEUAO7TAO4pAABsAO6lAABqAABYAO9lAABqAAHeAPApAABsAPClAABqAPEPAACSAAHeAAACAPULAPPXAPOPAPLZAABaAPNNAAAMAABmAAHYAPTZAPSbAAF4AAHgAAB-AAACAPdPAPcLAPZNAAAMAPbZAABaAAASAAACAPvZAPuLAPtXAPijAAB0APkNAAAoAPsnAPrfAPoRAABCAPqbAAF4AADEAAB4AABmAAA4AAACAADIAQwLAQvjAQMXAP1PAACeAP3ZAAB0AQDVAP6NAABGAP8JAAAQAQClAP_TAAGiAQBnAABqAAAqAAA0AQLJAQKnAQHNAABGAQJlAABqAAA0AADaAADIAQONAABGAQinAQRPAABSAQdJAQcVAQZRAQWpAABsAQYlAABqAAA0AQblAABqAAA0AAA4AQhVAQglAABqAAA0AAA4AQuJAQtVAQsZAQnPAABaAQpRAADUAQrbAAF4AAGCAAHmAAA4AAAqAAAsARcJARNVAQ8PAQ1ZAABaAQ3nAACSAQ7XAQ6NAAAMAAF2AAHmARGXARFjARAZAAB0AREnARDlAABqAAA0AAGwAAAsARMnARLZARKlAABqAAA0AABwAAGwARbXARWnARVjARSZAAB0ARUlAABqAAA0AAAsARaZARZjAAB0AAAsAADaAAA4AAACAcrBAWsFATHJARiLAAACARkPAAG2ASSXARnVAAA4AR7hAR0NARrbAABcARtpAABWARvnAAAqARxTAAEcARzjAAAsAABSAR2jAAAsAR6nAR5pAAC4AAFUAABSAR9bAADMASRpASANAABWASQjASDZAAEgASFfAADOASPtASOnASJTAAEcASLRAAEaASNdAAEeAADgAADaAADYAACkAABeASkhASXNASWbAABcAACwASZjAAAsASjnASiZASdVAADaASfTAAEcAShlAAA0AAAwAAAoAABSASuVASpNASobAABcAACwAStZASsbAAA2AACwAAAoASyNASxbAABcAACwATGjATFZAS2TAAEcATEpATDtATCbATBfATAnAS_dAS-rAACmAAEYAAEWAAEUAACoAACwAACqAABkAAAoAABoAUthATsVATLXAAA4ATbLATWnATPPAAFYATRbAAC2ATTlAAA0ATVjAAAsAAAyATYbAAC2ATajAAAsAAHgATjZATebAAA2ATgnAADaATijAAAsAAHgATlbAAC2ATrPATonAAGKATqjAAAsAAB-AABwAUKLATvPAAFYAUJbATyXAADMAT0NAACCAUIZAT3lAAA0AUHfAT6RAACGAUGdAT9nAAGWAT_TAADyAUBpAAC4AUDrAAGgAUFtAACyAADQAAB2AAB4AAASAADEAUsXAUTZAUOnAAHmAUQPAAAcAUSjAAAsAABSAUrPAUWnAAGKAUqNAUZlAAA0AUbjAAAsAUdbAADMAUpTAUgdAADKAUifAADOAUkpAAC4AUmrAAGIAUotAACyAACmAADSAAASAADIAAAQAVrVAVOLAUxPAAFYAUzXAAA4AU5NAU2bAACCAU4pAACAAADGAVNnAU8TAADyAVMpAVLtAVKlAVBZAAA6AVDRAACIAVFbAAC2AVHdAAHsAVJfAAC0AADgAAGaAAC8AADGAAAqAVQXAAA4AVWZAVTbAAA2AVVPAABUAACwAVqnAVpPAVabAAC2AVoTAVnNAVmpAVfdAACiAVltAVkRAVjrAADQAAGeAAGcAAFmAAFoAAAoAADqAABwAAHqAWLLAVuPAAFYAWKZAVzXAVybAACOAADEAV3NAV2pAACAAADGAWJfAV6TAADyAWItAWHnAWGpAV_RAACGAWFbAWEdAWDrAACmAAEqAAB2AADEAADGAAAqAAC8AAB4AADIAWrXAWSZAWPbAACOAWRPAAAcAADEAWqPAWpNAWWbAADMAWopAWntAWmnAWbdAADKAWljAWefAADOAWkRAWjTAWirAADQAADWAADSAADUAACKAADaAADYAAA-AAASAADIAAAQAZohAXpVAXAJAWxPAAG2AW7LAW0XAAAQAW2bAAC2AW6nAW5NAAAqAAGGAAFCAW_NAW-ZAAASAAHMAAAaAXiXAXTLAXEjAABoAXGPAACgAXIbAAC2AXQZAXLnAADaAXNpAAA-AXPlAABMAAEAAXSlAABMAAFOAXVjAABoAXdnAXYZAADaAXabAAC2AXclAABMAAFOAXflAABMAXhpAAC4AAGYAXkbAAC2AXoZAXnnAADaAAFCAAHaAYfJAYQLAX_XAXujAAAEAXwPAAG2AXypAAC4AX8nAX1NAAAqAX3ZAAHqAX5TAAG4AX7lAABMAAAkAX-lAABMAAGYAYBjAAAEAYJnAYENAAAqAYGPAAGUAYIlAABMAAAkAYPbAYMpAAC4AYOlAABMAAGYAAFCAYeNAYTPAAAgAYbXAYWnAAAqAYYTAAG4AYalAABMAAD8AYdbAAEiAACwAAAaAZPLAY4XAYrPAYkjAACeAYmZAABwAYobAACwAYqlAABMAAFOAY3ZAYuNAAAoAY2bAYxjAAEmAY1fAY0lAABMAAAkAAB4AADEAADIAZONAZDnAY8jAAFSAY-PAAGUAZCZAZBbAAGWAADEAADIAZNbAZGjAAEoAZMZAZJpAAC4AZLlAABMAAGYAAB-AAFCAACWAZnXAZmZAZTlAABMAZlNAZcnAZXjAAB-AZZPAAGUAZbbAAGWAADEAZgPAZfpAAC4AAGYAZkbAZjjAAEmAABSAADEAAAaAAGAAAAQAbCJAaFVAZsPAAG2AZ6LAZvXAAAQAZ3NAZybAAC2AZ2nAZ1ZAAASAAHaAAFCAZ5bAAC2AAGGAaAXAZ_NAZ-ZAAASAAHMAAAaAaENAaDZAAASAABwAAAaAa1XAamLAaJjAAAEAaPZAaMbAAE4AaOpAAE2AABeAadbAaSPAACwAaUNAAEiAaWTAADqAacnAabpAaadAAE6AAD4AAA-AADaAalpAakdAahNAAEWAajnAAE6AADaAAD4AAA-Aa0NAapbAAEiAaxZAasPAAAgAawjAavpAAEkAABeAACkAazPAAAgAAHMAAAaAa5LAa4jAAAEAABoAbBNAa8PAAAgAbAZAa_bAAEiAACwAABwAAAaAcSLAbvVAbOXAbHPAACgAbJjAAHWAbNNAbMZAAAoAAHSAABQAbejAbRPAACeAbXNAbUnAAFSAbWbAAC2AAFCAbdlAbcnAbbZAABKAAHaAAAqAAAkAbsnAbjPAbiZAABUAAHaAbrNAbqZAbnbAAC2AbplAABKAAAyAAHSAABQAbubAAC2AAFCAcLXAcCPAbzjAACeAb1ZAABwAb3bAACwAcBNAcApAb_tAb-RAb9dAAEWAAD4AADUAADYAAA-AAASAcKZAcFNAAAoAcJjAcInAAB-AAAqAABQAADIAcRNAcQjAcPnAAFSAAGSAABoAACWAciVAcXXAcWjAAHWAACKAchZAcgnAcbPAABUAcfNAcebAAC2AACwAAAaAAHIAAHaAcqXAcpZAcojAcnnAAB-AAHIAACKAAGAAAAQAl9FAfeLAe5JAdohAc_VAcyXAAAQAc0PAAFYAc2bAAEGAc4jAACKAc-nAc7pAAGqAc9lAAGoAAAyAAHgAdJXAdCPAAFYAdEbAADMAdINAdHnAAAqAACMAAEsAdTNAdMjAACKAdOPAAAGAdQnAAAqAdSbAACCAACMAdVTAADyAdXPAAFYAdnbAdanAAGsAdmZAdlfAdeRAACGAdgjAACKAdilAAGoAdkpAAGqAAGkAAEuAAAeAAEsAeMVAdrXAAAQAdtPAAFYAd3NAdwbAACCAdyZAAASAd2nAd1pAACAAACYAADuAeLlAd6TAADyAd8fAAD-AeKpAeJnAeAZAAGEAeItAeDRAACIAeFbAAEGAeHdAAHoAADgAAE0AADuAAEwAAEyAeWXAeVZAeQPAAAcAeSbAACOAeUNAAAoAAEsAAAeAeiNAehjAeaPAAAGAecpAACAAegZAefbAACCAABeAAAeAABoAe4ZAelPAAFYAe3bAe2fAepTAADyAe1nAesRAACGAe0dAezpAeyrAextAACmAAE0AACsAAEwAACuAADuAAEuAAEsAAAeAfdNAe8PAAAGAfSVAfNhAfCXAfBZAAAoAAHOAfEbAACCAfGTAADyAfMZAfJpAAA-AfLnAADaAAE-AAFIAfPTAADyAfRpAACAAADGAfcZAfVXAAAoAfZhAfYbAACCAADEAfbbAACCAADEAAAeAAAiAh0XAg9JAgWVAfthAfkPAAG-AfmjAABoAfsnAfppAAGQAfrNAAAqAAFUAABSAfvPAAG-Af9ZAfyNAAASAf4jAf1bAACOAf3nAAB-AADuAf8nAf7pAAEgAAEwAABSAgVjAgENAgBbAADMAgDpAACcAACYAgGbAADMAgUpAgJfAADOAgTnAgStAgNRAAHQAgPTAAECAgRdAAEeAADgAAE0AADuAACYAACaAg0hAghjAgabAADMAggNAgdPAAB6AgfnAAAqAACMAAEsAgpNAgmPAglZAAAcAAAeAgonAAAqAABSAgtPAgsZAAAcAAAeAgznAgyZAgxbAACOAAEsAAAeAABSAg8ZAg3bAACOAg7nAg6pAAEgAABeAACMAAAeAhThAhKVAhBjAABoAhFZAhEnAADaAAFKAhJnAhIpAAGQAAFMAAFKAhSZAhNbAACOAhRNAhQPAAAcAADEAAAiAAAeAhZZAhYnAhXjAAB-AACKAADuAhzVAhyjAhxNAhebAADMAhwPAhvTAhifAADOAhunAhldAADKAhtRAhspAhrrAhqtAADQAAHKAACsAACYAAE8AADuAAFIAAHOAAAiAACKAAAeAkyJAjRVAiShAiHPAh6ZAADIAiGNAh9fAAB4Ah_bAADEAiFTAiCnAAAqAiEjAAB6AAB-AADcAAAoAiRZAiQbAiLNAAASAiNjAAD6AiPnAADaAABSAACwAABwAiqPAiVZAADIAipNAiYbAADEAionAibfAAB4AinTAiedAAB2AimRAilpAikrAijtAADQAAHKAACsAACYAAGcAADcAADuAAAoAjQZAitNAAASAi_jAi-bAixTAADSAi9fAi8nAi7dAi6pAi5rAi4tAACmAAE0AACsAAEwAAEWAADuAACoAACwAjPnAjOlAjNbAjMpAjLfAjKdAjJrAjItAACmAAE0AACsAAEWAACoAAEwAACwAAAwAABSAABwAjxhAjwNAjtPAjiTAjXjAAB6AjZnAAAqAjhZAjgbAjdpAADGAjflAAGaAAGkAACMAAAeAjknAAAqAjmjAAB6AjsbAjrZAjqlAAGaAAGiAAAeAACMAjvnAAAqAACQAAFwAkxZAkwNAkhPAkUbAkFTAkEdAkDRAj6fAADgAkCnAkBpAkArAj_tAADQAADkAACsAADoAADuAADeAACuAkTfAkSnAkRjAkQdAkPpAkOrAkNtAACmAADiAACsAADmAACuAABoAADuAADcAkgnAkfTAkepAkdtAkcRAkbrAADQAACsAADeAADsAABeAADqAACMAkvbAkunAktfAkspAkrtAkqdAkprAACmAACsAACuAACqAABkAACoAACQAACwAAFwAAAeAlAhAk_VAk-ZAk7bAk4jAAD6Ak6nAADaAAFKAk9nAADaAAFWAAFQAAAQAl8VAl7ZAl6nAl5NAlqTAldPAlcjAlbRAlUbAlTdAlMfAADgAlSpAlRrAlQtAADQAAFcAACsAAFkAAFgAlapAlZtAlYrAADQAACsAAFmAAFoAAE8AACKAlpbAlofAlnrAlmdAllpAlktAACmAAC8AADGAAFgAACsAACoAACwAl4bAl3fAl2dAl1jAl0pAlztAlyrAACmAACsAAFaAAFiAACKAAFeAADcAADqAAAiAADuAAFQAAAQAolhAniJAmxVAmgLAmDXAAAQAmFjAACKAmfZAmcbAmJPAADEAmLNAAASAmNpAAA-AmPnAADaAmRtAADYAmblAmafAmVRAADUAmXTAADSAmZrAADWAADQAAFAAAAkAmenAADaAAFCAAHaAmkZAmjNAAASAAAaAmwXAmvPAmojAABoAmuNAmrbAADEAmtlAAGaAAFOAAAaAAHMAAHaAnhXAnMLAm1jAACKAnLZAm4nAAHqAnKbAm7PAABwAm9NAAAoAm_TAADqAnBpAAFoAnJlAnEtAAFmAnGRAAGcAnIrAAGeAADQAAAkAACMAAAeAngNAnPnAAAqAnfZAnUjAnTbAAEmAACMAnePAnXlAAGaAndTAncbAnbpAADGAAGYAACMAAD8AABSAAAeAAAaAAA4AoYVAoXLAn6XAnnjAABoAn1PAnqZAABwAnsbAACwAn0NAnzTAnwfAACoAnylAABiAAFOAAFIAAAiAn5ZAn4NAAAoAAAiAAHOAoWZAoBjAn-bAAD6AoAnAADaAAFCAoDnAADaAoVbAoGpAAA-AoUNAoJtAADYAoTPAoSTAoRRAoQdAoPfAADgAAFAAABOAAE8AAE-AAHYAAAiAAFCAAHaAAACAokLAojXAoePAodZAABwAAAeAoiZAohNAAAoAAAiAAAeAAA4AAACApnJApWVApLLAoqXAAAQApKnAovNAoujAAFSAAAsAozPAoyZAADIAAHaApJlApIZApHjApGbAo5TAADSApFpAo8RAADUApEdApDfApCrApBtAACmAAE0AACsAAF6AABOAAEwAAGGAAAsAAHaAAAkAADuApVNApOZAAASApUXApTPApSjAAAOAAAsAAHMAAHaAAAaApmXAplZApgLApfjApcNAAAoApebAAEmAAEsAAAsApknApjjAAB-AAAsAADuAAAeAAA4Ap1LAp0NApzjApwXAptPAAAIApvZAAAoAAHOApynAAFSAADuAAAsAAAiAAACBCQDA3DBAtyFArLhAqKJAp9LAAACAp_NAAAiAqBjAAAsAqFXAqEnAADuAAFSAqJPAqIZAAHOAAAoAAAIAqcVAqNXAAA4AqPZAAAeAqVLAqSnAADuAqUjAAAsAAB-AqXjAAAsAqbNAqabAAEsAAEmAAAoAqoLAqfNAAAaAqnZAqiXAAHaAqkPAAHMAqmjAAAsAAAOAAASArKXAqrnAADuArHNArEPAqvlAAAkAqxZAAHaAqzjAAAsAq1bAAGGArDTAq4pAAEwArCRAq7dAABOAq9fAAF6Aq_rAACsArBtAAE0AACmAADUAADSArGZAAHaAADIArJjAAAsAAFSAAAQAsPJAraVArPLAAACArRXAAA4ArXPArUZAAAeArWNAAAiAAAoArZZAAAeAABwArcLAAACAr6XArfZAAHaAr1jAr0nArjbAAFCArzpArmNAAAiArytArpPAAHYArrTAAE-ArtRAAE8ArvdAABOArxfAAFAAADgAADYAAA-AADaAr5bAr4nAAFCAADaAAD6AsOjAsBPAr-ZAAHOAsANAAAiAAAoAsNZAsMbAsFNAAAiAsHTAAFIAsLfAsKlAAFOAABiAACoAACwAABwAABoAtBVAsSXAAA4AsoLAsVNAAAaAsnnAsYZAAAeAskjAsbPAABSAsjlAseTAAD8AsgbAACMAsipAAGYAADGAAGaAsmbAACMAAEmAAAqAtAjAsrZAAAeAs_nAsubAACMAs-PAs9NAs8TAs7pAs0lAAAkAs6tAs5RAs4rAADQAAGeAAGcAAFmAAFoAADqAAAoAABwAAHqAACKAtTLAtQZAtFXAAHaAtHPAAHMAtPjAtKNAAAaAtObAtNlAAFOAAGaAADEAABoAtSNAAAaAAASAtxXAtwjAtXZAAHaAtbbAtanAAFCAADaAtvPAtuNAttpAtsnAtrtAtilAAAkAtkfAAFAAtqRAtpTAtorAADQAADWAADSAADUAADYAADaAAA-AAASAADEAACKAAAQA0SLAx9XAvAJAuzhAt4VAAAQAt6ZAAFQAt8nAADuAt-NAAAiAuOTAuBbAADqAuDfAADcAuFdAAFeAuHjAACKAuJpAAFiAuLtAAFaAuNrAACsAACmAucPAuRbAACwAuTfAACoAuVrAACsAuXdAAFgAuZpAADGAubtAAC8AACmAuejAACKAugRAAE8AuobAujpAAFoAultAAFmAunrAACsAADQAuqdAAFgAuyfAutpAAFkAuvrAACsAuxtAAFcAADQAADgAu1VAAAQAu3ZAAFQAu7bAu6nAAFWAADaAu_jAu-nAAFKAADaAAD6AwiVAwDhAvEZAAAeAvGNAAFwAvWPAvJbAACwAvLnAACQAvNfAACoAvPpAABkAvRtAACqAvTdAACuAvVrAACsAACmAvkbAvZnAACMAvbTAADqAvdpAABeAvftAADsAvhRAADeAvjrAACsAADQAv0TAvnfAADcAvpnAADuAvrjAABoAvtdAACuAvvpAADmAvxrAACsAvztAADiAACmAv2dAACuAv4RAADeAwCfAv7nAADuAv9pAADoAv_rAACsAwBtAADkAADQAADgAwFNAAFwAwJPAwInAACQAAAqAwVTAwUnAwTjAwObAACMAwQZAAAeAwSlAAGiAAGaAAB6AAAqAwhjAwgnAwZZAAAeAwbbAACMAwfpAwelAAGkAAGaAADGAAAqAAB6AxihAxLPAwmZAABwAxKNAw5jAwqnAABSAwslAAAwAwubAACwAwwpAAEwAwyfAACoAw0dAAEWAw2rAACsAw4tAAE0AACmAw7bAACwAxJTAw-fAACoAxAnAADuAxCdAAEWAxEpAAEwAxGrAACsAxItAAE0AACmAADSAAASAxhZAxONAAAoAxgbAxRnAADuAxffAxUTAADcAxedAxXRAAGcAxZpAACYAxbrAACsAxdtAAHKAADQAAB2AAB4AADEAADIAxuPAxlZAABwAxnbAACwAxtNAxsjAxrnAABSAADaAAD6AAASAx8ZAxxNAAAoAx7fAx6bAx1TAADcAx5nAx4jAAB-AAB6AAAqAADEAAB4AADIAy1JAyghAybZAyCVAAAeAyEjAACKAyGNAAAiAyabAyJPAAHOAyLTAAFIAyZfAyOnAADuAyYdAyRRAAE8AyTpAACYAyVrAACsAyXtAAHKAADQAADKAADOAADMAydnAADuAyfjAACKAAB-AyqVAyjZAAAeAypbAymNAAAiAyoPAADEAAAcAACOAy0jAyxZAyunAAFKAywpAAFMAAGQAyznAAFKAADaAABoAzdVAzAhAy5ZAAAeAy_bAy8nAACMAy-pAABeAAEgAACOAzUjAzNNAzKPAzFnAABSAzHZAAAeAzJbAAEsAACOAzMZAAAeAAAcAzRPAzQnAABSAAAqAzTZAAAeAAAcAzcbAzXNAAEsAzbPAzanAACMAAAqAAB6AADMA0HhA0GPAz5ZAzijAACaAz0NAzzbAzmpAACYAzyfAzpnAADuAzrtAAE0AzxRAzwTAzvdAADgAAEeAAECAAHQAADOAADMAz4bAz3pAACYAACcAADMA0FNA0AjAz9nAABSAz_pAAEwAAEgA0EbA0DnAADuAAB-AACOAAASAAG-A0RPA0QjA0LnAABSA0PpA0ONAAFUAAAqAAGQAABoAAG-A04JA0VNAAAiA03PA0iVA0ZZAAAeA0hXA0ehA0dbAADEAACCA0gbAADEAACCAAAoA0ohA0nTA0mpAADGAACAAADyA00XA0zbA0yTA0tZAAFIA0xpA0wnAAE-AADaAAA-AADyAACCA02ZAAHOAAAoAAAGA2KhA1nVA1eXA1TNA0-ZAAAeA1SPA1BbAAEsA1DfAAEuA1RTA1GnAADuA1QRA1JdAACuA1LpAAEwA1NrAACsA1PtAAE0AACmAACGAADyAAFYA1VjAABoA1dPA1cpA1ZZAAAeA1bbAABeAACCAACAAAAGA1gZAAAeA1mPA1lbA1kNAAEsAAAoAACOAAAcA2JXA2IPA1_NA1slAAEyA1-TA19fA1wpAAEwA1ynAADuA18ZA11tAAE0A17RA16bA15dAADgAAHoAAEGAACIAAGEAAD-AADyA2HbA2GZA2DnAADuA2FpAACYAACAAAASAACCAAFYAAAQA20VA2rXA2iNA2hTA2gPA2RbAAEsA2fnA2UZAAAeA2WfAAEuA2eRA2djA2clA2bpAAGkAAGqAAGoAACKAACGAAGsAAFYAADyA2qjA2pPA2onA2nbAACMAACCAAAqAAAGAACKA2zPA2ybA2vNAAEsA2xnAACMAAAqAADMAAFYA3CXA3BPA3AbA2_jA26nAAHgA2-pA29lAAAyAAGoAAGqAACKAAEGAAFYAAAQA9DFA6IhA4vJA3gLA3RVA3KXAAAQA3MZAAGAA3OjAACKA3QnAAHIAAB-A3dXA3UZAAHaA3WnAAHIA3cPA3ZNAAAaA3bbAACwAAC2AABUA3fjAACKAAHWA4EVA3pXA3kNAACWA3mjAABoA3onAAGSAAFSA3zPA3sZAADIA3yNA3vjAABQA3xnAAAqAAB-AAAoA4DjA4CZA4BbA34NAAASA36pAAA-A38tAADYA3-RAADUA4AdAAD4AAEWAACwAABwAACeA4mXA4XjA4KnA4JbAAFCAAC2A4UPA4NNAABQA4PZAAHSA4TbA4SlAAAyAABKAAC2A4WZAAHaAABUA4lPA4gNA4blAAAkA4dnAAAqA4fZAAHaAABKA4knA4jbAAFCAAC2AAFSAACeA4uPA4tjA4qNAABQA4sZAAHSAAAoAAHWAACgA5tVA4-XA47LA40NAAAaA46PA43ZAABwA45bAACwAAEiAAAgA49jAABoAAAEA5OLA5BNAAAaA5NbA5GZA5FPAAHMAAAgA5MPA5JjAACkA5LpAABeAAEkAAAgAAEiA5sjA5nZA5abA5TpAAA-A5VdAAD4A5ZNA5YnAADaAAE6AAEWA5mPA5lNA5kTA5fnAADaA5hpAAA-A5jdAAD4AAE6AADqAAEiAACwA5rbA5qpAABeAAE2AAE4AAAEA6HPA56LA51XA5yNAAAaA50ZAABwAAASA53NAAAaA55ZAAHMAAASA6GXA5_NA5-bAAGGAAC2A6FbA6CnAAFCA6EZAAHaAAASAAC2AAAQAAG2A8IVA7TJA6kLA6NXAAAQA6PZAAGAA6jlA6SNAAAaA6cnA6ZPA6WbAADEA6YjAABSAAEmA6bpAAGYAAC4A6ijA6hPA6gbAADEAAGWAAGUAAB-AABMA68XA6nNAACWA6znA6qbAAFCA6yjA6tZAAB-A6xpA6wlAAGYAABMAAC4AAEoA67jA66PA63ZAADIA65bAADEAAGWAAGUAAFSA7KPA6_ZAADIA7JNA7CbAADEA7IjA7FfAAB4A7HlAAAkAABMAAEmAAAoA7SjA7RZA7QbA7PlAAFOAABMAACwAABwAACeA7jLA7WNAAAaA7iPA7bXA7abAACwAAEiA7hnA7gTA7flAAD8AABMAAG4AAAqAAAgA71XA70jA7tnA7obAAFCA7spA7rlAAGYAABMAAC4A7zNA7yPA7xlAAAkAABMAAGUAAAqAAAEA8HjA8GPA8FpA78nA77lAAGYAABMA8ENA8DZA8CTA8BlAAAkAABMAAG4AAHqAAAqAAC4AAG2AAAEA8yJA8RXA8QbA8NZAAHaA8PnAAFCAADaAAC2A8hLA8gjA8ZnA8YlA8XpAAGYAAC4AABMA8fZA8ebA8dlAAFOAABMAAC2AADaAABoA8xjA8wPA8vbA8oZA8nlAAFOAABMA8unA8tpA8slAAEAAABMAAA-AADaAAC2AACgAABoA9CPA85LA82NAAAaA84ZAAHMAAASA9BXA9AbA89nAAFCA8_NAAGGAAAqAAC2AAAQAAG2BApJA_EhA-HVA9oLA9JXAAAQA9jZA9MPAADIA9ONAAASA9ibA9RpAAA-A9TtAADYA9VnAADaA9hdA9YjAACKA9gfA9bRAADUA9dTAADSA9frAADWAADQAADOAADKAADMA9nbA9mPAADEAAAcAACOA-GPA9rZAADIA-DXA-ANA9vfAAB4A9_TA9ytAAC8A90nAAAqA92pAADGA9-RA95bAADEA97dAAB2A99rAAEqAACmAACGAADyA-CpAADGAACAA-FbAADEAACOAAFYA-lLA-kXA-fZA-MnAAHqA-OPAABwA-ebA-RTAADqA-TNAAAoA-VpAAFoA-ddA-YtAAFmA-aRAAGcA-crAAGeAADQAACiAAC2A-jbA-iPAACwAABUAAA2AAA4A_DPA_CXA-9NA-qnAAAqA-8TA-tpAADGA-vtAAC8A-xlAAGaA-7ZA-6RA-5bA-4dA-3fAADgAAC0AAHsAAC2AACIAAA6AADyA_BbA_ApAADGAACAAACCAAA4AAFYBAGVA_pLA_IXAAAQA_iZA_LPAADIA_hnA_ONAAASA_glA_fjA_ebA_TTAADSA_ddA_cfA_bpA_arA_ZtAACmAACyAAGIAAC4AADOAADKAADMAAAsAAA0AAGKA_onA_nPA_mjAABSAAAsAAAcAAHmBAFPA_sbAADEBAEXBADNA_wZAAASBAClA_zfAAB4BABRA_2dAAB2BAAnA__TA_-pA_9rA_8tAADQAACyAAGgAAC4AADyAAGWAACGAAA0AACCAADMAAFYBAoXBAZLBASZBARbBAMPAABwBAQnBAPjAAB-AAAsAAGKAAC2BAYbBAXnBAWjAAHgAAAsAADaAAA2BAfnBAebBAdjAAHgAAAsAAC2BAnPBAmbBAllBAkjAAAyAAAsAAA0AAC2AAFYAAA4BCPLBCOPBBhXBBQhBBHVBBENBAxjAABoBAzZAAAoBBDTBA2pAABkBA4tAACqBA6bAACwBA8fAACoBA-nAAEUBBAdAAEWBBCrAAEYAACmAAEcBBGbAACwAABcBBNNBBKZAAAoBBMbAACwAAA2BBPbAACwAABcBBeNBBdjBBUnAABSBBWZAAAoBBcVBBbTBBalAAAwAAA0AAEcAADaAAAsBBgbAACwAABcBCNVBB6hBB5bBBmpAABeBB4NBBpjAACkBB3ZBB2fBBttAADYBBvnAADaBB1TBB0RBBzdAADgAAEeAAEaAAEcAADOAAEgAABWAADMBCCNBCBjBB-nAABSBCApAAFUAAC4AAAsBCMbBCLpBCKnBCJTBCIjAABSAAAsAAEcAAAqAABWAABcAAA4AAG2AAACBMeFBHZBBEAhBDBLBCWJAAACBCmVBCZXAAA4BCfnBCcZAADaBCejAAAsAAB0BChjAAAsBClZBCklAAA0AABqAAB0BC4PBCvXBCqnAAGwBCsZAABwBCulAAA0AABqBCxjAAAsBC3ZBC0nAAGwBC2lAAA0AABqAAB0BDAZBC_nBC8XAAHmBC-NAAF2AAAMAACSAABaBDDjAAAsBDnXBDmNBDTnBDIJAAAqBDKVAAA4BDMZAAHmBDSPBDRRBDQbAAGCAAF4AADUAABaBDlPBDaJBDXVAAA4BDZlAAA0AABqBDcVAAA4BDgRBDflAAA0AABqBDkpBDjlAAA0AABqAABsAABSAABGBD_PBD-ZBDzVBDsJAADIBDunAADaBDyNBDxlAAA0AABqAABGBD9NBD8JBD3lAAA0BD7TBD6nAAAqAABqAAGiAAAQAABGAAB0AACeBFQJBEdVBEWPBEFZAADIBEHLAAACBEJXAAA4BEVjBEUNBENnAABmBEPfAAB4BETRBESbAADEAAF4AABCAAAoAAB0BEYLAAACBEcNBEbZAAASAABaAAAMBFHjBEunBEhLAAACBEnXBEkZAAB-BEmbAAHgAAF4BEpPAAHYBEtZBEsNAABmAAAMAABaBFGZBExLAAACBE5XBE4pBE3lBE2PAAHeAACSAABqAABsBFFPBFENBE_TBE-lAAHeAABqBFDpBFClAABYAABqAABsAAEUAACSAADaBFJLAAACBFPXBFOZBFNNAABgAABGAABuAABoBGUVBF1PBFgLBFVXAAA4BFdjBFYnAABSBFcTBFblAAD8AABqAAFsBFfZAABIAAB0BFiXAAA4BF0jBFpnBFmZAAAuBFobAAHuAAF4BFzZBFyTBFxNBFwfBFvlAAHwAABqAAFqAAAqAAFsAAHqAACKBGTnBF6jBF5ZAAAuAABaBGSLBF9XAAA4BGRZBGQNBGPTBGClAAA6BGOfBGNtBGMbBGLdBGKpBGJrAACmAADAAADGAAGOAAAyAAC8AAGMAAEMAAAMAABaAACKAACSBHGPBG5ZBGkLBGZXAABwBGjjBGcnAABSBGiNBGhTBGglAAAwAABqAAFsAAAqAABoBG4XBG3jBGonAAB-BG2TBG1NBG0RBGzlBGubAAAyBGypBGxdAAAmAADwAABeAABqAAEEAAAqAAFsAACKAAAQBHFjBG-LBG9nAABSAADaBHEXBHDnBHCbAAHgAAF4AADaAAAQAABuBHYZBHRLBHQNBHPnBHMjAAFSBHOXAAAoAABoAACSAAAMBHXXBHWjBHVnAAB-AACSAACKAAAQAABaBJ_JBIohBH3VBHoLBHfXAAAQBHlZBHiPAADIBHknAADaAACSBHnjAACKAAB0BHyPBHrZAADIBHvNBHupAADGAAByBHxpAADGAAA8BH2ZBH1NAAASAAAMAABaBIDLBIAXBH_ZBH8nAAHqBH-PAABwAACSAAAeBICjAACKAAHWBIhPBIcNBIHnAAAqBILXBIKpAADGAABsBIbjBIaZBIRTBIQpAADGAABsBIZRBIYbBIXfBIWlAAGaAABqAAC0AACMAABAAAAeAAHWBIgXBIfpAADGAAA8AAFwBInXBImnBIlNAAAqAAAMAACSAACgBI-VBI5PBIsZAADIBI4pBI1LBIwXAAAQBI0jBIznAABSAADuAAB0BI3bAADEAAF4AAByBI9NBI8ZAAASAABaAAAMBJ-ZBJ9nBJUXBJJLBJENAAAoBJIbBJHPAABwAAAMAAC2BJLjAAB-BJTNBJSbBJRfBJQlAAESAABMAAC0AAC2AABGBJeLBJdjBJYNAAFSBJcpBJbPAABSAAAMAAA8AABoBJ8NBJ7jBJ6PBJrTBJqfBJpbBJoRBJndAADgAACuAADeAAC2AAC0BJ5fBJ4bBJ3tBJ2pBJ1rBJ0RBJzdAACmAACuAABAAACsAAC4AACyAAC2AAC0AACgAABoAAFwAADuAAAeBLVhBKwVBKfLBKePBKNXBKMNBKHZAAAoBKLTBKKpAABkAAByAAG4AAAiBKVjBKUNBKRnAABSBKTpAAFUAABsAAAiBKdZBKYpAAA-BKcNBKbnAADaAABsAAAiAAB0AAG2BKvjBKsZBKjXAABoBKrNBKmnAADaBKqTBKppAAA-AABsAAG4AAAiBKuXAABoAAFQAAAEBLUPBLBLBLANBK3XBK2ZAAAoAAAeBK_jBK-TBK7lAAAwBK9nAABSAABqAAG4AAHWAAAiBLTXBLSNBLRZBLInBLHjAAB-AAAEBLQjBLPTBLObBLNlAAAyAABqAACMAAG4AAAEAAAeAAAiAAAQAAG2BMdPBMKVBLpLBLoTBLnNBLeXBLdlAAD8AABMBLijBLhlAAAwAABMBLmnBLllAAD8AABMAADuAAAiAAG4BL3XBL2jBL1nBL0pBLzTBLwbAAHgBLyZAAB-AAF4AAG4AAC4AADuAAAEBMJjBMInBMHpBMGTBMFZBMENBMDtBMCRBMBrAADQAACsAAE8AACyAAAiAAFQAAG4AAC4AADuAAAEBMcZBMVLBMUNBMPXAAAoBMTjBMSnAABSAADuAABoAAAiBMbXBManBMZjAAB-AAAEAADuAAAQAAAeAAG2BQELBNtXBNKhBMvJBMkVAAAQBMqZBMnnAAHqBMpPAABwAACSBMuPBMtbAACwAAEQAAAUBM_PBM2VBMzbAACwBM1ZAABwAAEQBM8BBM5ZAABwBM7bAACwAAEQBM-bAACwAAC2BNJBBNIZBNFVBNENAAAoAAAABNHNAAAoAAAAAAAUAAG2BNWBBNRPBNOZAABwBNQbAACwAAEQBNVZBNUNAAAoAAAAAAAUBNmPBNjVBNaJAAAQBNiNBNhTBNeZAAAoBNgbAACwAAEQAAEcAAAiBNlZAABwAAAeBNsJBNrZBNqNAAAoAAAAAAAUAAG2BQDZBPAVBOFhBN2JBNzNAAASBN1PAADIAAAABN8NBN5nAADaBN7pAAA-AABsBOEBBODbBOCPBOBpAAA-AAA8AAAAAACUAAAiBOLJBOINAAASBOKPAADIAAAABO3BBOwNBOjnBOQjAAFSBOiTBOhfBOgdBOfbBOYPBOXRAADgAAEOBOetBOdpBOcrAACmAADAAADGAAC8AADMAABOAADOAAEMBOvTBOufBOtbBOsPBOrdBOqRAADgAAEEAABOAACSAADMAADOAAFsBO2PBO1nBO0jAABSAABQAAAqAAAABO_NBO-nBO9TBO8jAAFSAAAsAAEcAADuAAAiBQCBBPxNBPWnBPFjAAFSBPVhBPIJAAAqBPUfBPTdBPSTBPRbBPQRBPPPAADgAAG-AAG6AADMAAECAABOAADOAABoBPwhBPjJBPipBPbjAACKBPhbBPgfBPfPAADGAACSAADOAADMAABsBPvPBPufBPtbBPsTBPrdBPqRAADgAAG6AABOAAECAADMAADOAACSAAGSBQBJBQAbBP_PBP4hBP3pAADGAAA8BP-fBP9nBP8jAABSAABoAAGSAADOAAAAAACUAACWAAA4AAHaBRwJBRvPBRQXBQZhBQQVBQPNBQMZAAASBQObAADEAAEQAAAaBQYNBQXTBQUnAAAqBQWpAADGAABsAADyAAAaBQhVBQgNBQdZAAASBQfbAADEAAEQAAAaBRJBBQ6bBQtjBQsRBQnnAAHgBQrpBQqlAAAyAABqAABsAAD0BQ5RBQ4NBQ3TBQ2ZBQ1fBQ0dAADgAAD4AAEIAABuAADyAAAaAAD0BRIZBRHNBRGRBRFjBRAnAAB-BRElBRDdAAAmAADwAABqAAD6AAD0AAAaAAEQBRPbBROnBRNjAAHgAAAsAADuAAC2BRuZBRTVAADIBRdhBRcNBRbTBRYnAAAqBRapAADGAABsAADyAAAaBRtBBRsNBRrTBRqfBRpnBRobBRndBRmRAADgAAD0AABOAADMAAGSAADOAADyAAAaAAA4AAHaAAFYBTqBBS_XBS-PBSjhBSUVBSBbBR4pAABeBSANBR_RBR-nBR9ZAADaAAByAABsAAD0AAAaBSTNBSSZBSRRBSGnAADaBSQlBSJrAADWBSPTBSOfBSNpAAA-AABsAAD2AADyAABqAAD0AAEQAAAaBSiNBShRBSgZBSfTBSedBSdfBScbAADgAAEGAAHkAAHiAADyAAGAAAD0AAAaBS3VBS2TBS1NBS0RBSznBSsZBSrjAAB-AACKBSybBSxpBSwjAAHgAACKAAByAAEQAAHIAAD0AAAaAADyBS9ZBS8jBS7nAAB-AAHIAACKAAGAAAFYBTpPBTWhBTVZBTUVBTTbBTSfBTHpAAA-BTJtAADYBTRNBTQRBTPdBTOnAADaAABsAABOAABEAAAaAADOAADMAAAQAAHaBToVBTnbBTmnBTlTBTkNBTjfBTiZBThRBTgdAADgAABOAAD0AAHaAADOAAAaAADyAAHIAADMAAAQAAFYAAAC"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 4, 7), (1, 4, 10), (2, 5, 8), (2, 5, 9), (2, 5, 10), (2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 10), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10554
