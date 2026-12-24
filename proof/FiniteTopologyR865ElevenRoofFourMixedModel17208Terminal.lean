module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel17208MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1936, 1936, 2016, 2016, 1152, 1792, 1792, 0, 0, 0, 0]

def facets : List Nat := [132, 136, 145, 146, 257, 258, 292, 296, 324, 328, 513, 514, 548, 552, 580, 584, 1041, 1042, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 72, 264, 288, 520, 544, 1032, 1056], [17, 130, 144, 1026, 1040], [258], [129, 130, 144], [257], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨60, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨65592, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨131124, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨196656, ⟨[(0,4), (1,4), (0,8), (1,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨238, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨234, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨199680, ⟨[(0,4), (1,4), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨131302, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨6240, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨65625, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [129, 130, 144]⟩⟩,
  .edge ⟨4526, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨4227, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129, 130, 144]⟩⟩,
  .edge ⟨174, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨12590, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3084, ⟨[(0,4), (1,4), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨14350, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨9296, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨6432, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨6304, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨399360, ⟨[(1,9), (2,9), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨6428, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327760, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨13318, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨335878, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨401414, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨528686, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨529414, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨589904, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨786435, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786734, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨803846, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨33798, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨917510, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨301, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨8259, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨4269, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨262317, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270893, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨528941, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨786989, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129, 130, 144]⟩⟩,
  .edge ⟨17413, ⟨[(0,7), (2,7), (0,9), (2,9)], [129, 130, 144]⟩⟩,
  .edge ⟨820229, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129, 130, 144]⟩⟩,
  .edge ⟨393221, ⟨[(0,4), (1,4), (0,7), (2,7), (1,10), (2,10)], [129, 130, 144]⟩⟩,
  .edge ⟨202832, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5420, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨5292, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨4265, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨214, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨393225, ⟨[(1,7), (2,7), (1,10), (2,10)], [129, 130, 144]⟩⟩,
  .edge ⟨262313, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨6157, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5200, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨17708, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨279724, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨271660, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨9388, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨398340, ⟨[(0,4), (1,4), (0,9), (2,9), (1,10), (2,10)], [513]⟩⟩,
  .edge ⟨393504, ⟨[(1,8), (2,8), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3120, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393376, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨327952, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨337968, ⟨[(2,5), (3,5), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1184772, ⟨[(0,4), (1,4), (0,9), (2,9), (1,10), (2,10)], [513]⟩⟩,
  .edge ⟨660484, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (2,9), (1,10), (3,10)], [513]⟩⟩,
  .edge ⟨10000, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨387, ⟨[(2,7), (3,7), (2,8), (3,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨9360, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114216, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1179744, ⟨[(1,8), (2,8), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨655456, ⟨[(2,5), (3,5), (1,8), (2,8), (1,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨8302, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1126406, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨589830, ⟨[(0,7), (3,7), (0,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨2162694, ⟨[(0,7), (3,7), (0,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3933120, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [292]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114408, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨594216, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (2,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1118376, ⟨[(0,4), (1,4), (2,5), (3,5), (1,8), (3,8), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨589992, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨109, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨12845, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [129, 130, 144]⟩⟩,
  .edge ⟨593925, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129, 130, 144]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2174981, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129, 130, 144]⟩⟩,
  .edge ⟨332800, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1182800, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1572867, ⟨[(2,7), (3,7), (2,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨5651, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨2167811, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨1119232, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨5392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨528387, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨1185792, ⟨[(1,9), (2,9), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨33964, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2162856, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3993600, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9772, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨599040, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨34348, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨623616, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨590376, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨62400, ⟨[(2,5,8), (3,5,8), (2,6,8), (3,6,8), (2,5,9), (3,5,9), (2,6,9), (3,6,9)], [292]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2171904, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2163240, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2196480, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨9222, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨1131520, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨17516, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨327784, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨345088, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5228, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨16899, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨105, ⟨[(1,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨262293, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129, 130, 144]⟩⟩,
  .edge ⟨12291, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨554, ⟨[(1,7), (3,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1081347, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨524374, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨655444, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2113539, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨82953, ⟨[(0,4), (1,4), (1,7), (2,7), (0,9), (2,9)], [129, 130, 144]⟩⟩,
  .edge ⟨74762, ⟨[(0,4), (1,4), (1,7), (3,7), (0,9), (3,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨534, ⟨[(0,7), (3,7), (0,8), (3,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨33027, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨277, ⟨[(0,7), (2,7), (0,8), (2,8)], [129, 130, 144]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16917, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129, 130, 144]⟩⟩,
  .edge ⟨166036, ⟨[(0,4), (1,4), (0,8), (3,8), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨141460, ⟨[(0,4), (1,4), (0,8), (3,8), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨150, ⟨[(0,7), (3,7), (0,8), (3,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨589968, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨137221, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨4245, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129, 130, 144]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33046, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨18716, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10254, ⟨[(0,4), (1,4), (0,7), (3,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨34830, ⟨[(0,4), (1,4), (0,7), (3,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1132552, ⟨[(0,4), (1,4), (1,9), (2,9), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1114384, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨35356, ⟨[(0,4), (1,4), (0,8), (3,8), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2197512, ⟨[(0,4), (1,4), (1,9), (3,9), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18445, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2163216, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨10780, ⟨[(0,4), (1,4), (0,8), (3,8), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2172936, ⟨[(0,4), (1,4), (1,9), (3,9), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨346120, ⟨[(0,4), (1,4), (1,9), (2,9), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨624648, ⟨[(0,4), (1,4), (1,9), (3,9), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨590352, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨600072, ⟨[(0,4), (1,4), (1,9), (3,9), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨804878, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨786710, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨821261, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨786965, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129, 130, 144]⟩⟩,
  .edge ⟨272397, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨624688, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨18485, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129, 130, 144]⟩⟩,
  .edge ⟨600112, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨721440, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨131365, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨593440, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨3365, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129, 130, 144]⟩⟩,
  .edge ⟨804918, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨790053, ⟨[(2,5), (3,5), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129, 130, 144]⟩⟩,
  .edge ⟨271365, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129, 130, 144]⟩⟩,
  .edge ⟨272437, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129, 130, 144]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨721056, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨593056, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨265381, ⟨[(2,5), (3,5), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129, 130, 144]⟩⟩,
  .edge ⟨280732, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨280736, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1245472, ⟨[(0,4), (1,4), (1,8), (2,8), (0,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨131622, ⟨[(0,4), (1,4), (0,7), (3,7), (1,8), (3,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨148772, ⟨[(0,4), (1,4), (1,8), (2,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2294304, ⟨[(0,4), (1,4), (1,8), (3,8), (0,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨165412, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨140836, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10784, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2166304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨35360, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2197552, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2172976, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33850, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨17465, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨9274, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨270339, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨288822, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨1146886, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨6153, ⟨[(1,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1049091, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34870, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨327685, ⟨[(0,7), (2,7), (0,10), (2,10)], [129, 130, 144]⟩⟩,
  .edge ⟨346160, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3622, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨331040, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨336896, ⟨[(2,5), (3,5), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨10250, ⟨[(1,7), (3,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨66074, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2097411, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨65817, ⟨[(0,4), (1,4), (1,7), (2,7), (0,8), (2,8)], [129, 130, 144]⟩⟩,
  .edge ⟨65690, ⟨[(0,4), (1,4), (1,7), (3,7), (0,8), (3,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨262275, ⟨[(2,5), (3,5), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨18441, ⟨[(1,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨607235, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨593187, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨2165920, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34976, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3238, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨140452, ⟨[(0,4), (1,4), (1,8), (3,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10400, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨131173, ⟨[(0,4), (1,4), (0,7), (2,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10317, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨139366, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10336, ⟨[(2,5), (3,5), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨529466, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨9285, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129, 130, 144]⟩⟩,
  .edge ⟨149702, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨1197060, ⟨[(0,4), (1,4), (0,9), (2,9), (1,10), (2,10)], [513]⟩⟩,
  .edge ⟨672836, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (2,9), (1,10), (3,10)], [513]⟩⟩,
  .edge ⟨402436, ⟨[(0,4), (1,4), (2,5), (3,5), (0,9), (3,9), (1,10), (2,10)], [513]⟩⟩,
  .edge ⟨8278, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨393354, ⟨[(2,5), (3,5), (1,7), (3,7), (1,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655433, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [129, 130, 144]⟩⟩,
  .edge ⟨527450, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3161, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨10313, ⟨[(2,5), (3,5), (1,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨803898, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨804874, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3610, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨34826, ⟨[(1,7), (3,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789786, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3353, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨3226, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨5177, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨149509, ⟨[(0,4), (1,4), (0,7), (2,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨141381, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨398384, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨401418, ⟨[(2,5), (3,5), (1,7), (3,7), (1,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨35021, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨2162885, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129, 130, 144]⟩⟩,
  .edge ⟨33989, ⟨[(2,5), (3,5), (0,7), (2,7), (0,9), (3,9)], [129, 130, 144]⟩⟩,
  .edge ⟨659465, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [129, 130, 144]⟩⟩,
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2245680, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨49155, ⟨[(2,6), (3,6), (2,7), (3,7)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨6286, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114310, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨3155001, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨18524, ⟨[(0,4), (1,4), (0,8), (2,8), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨5254, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨17606, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩,
  .edge ⟨3155977, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨393492, ⟨[(0,4), (1,4), (0,8), (2,8), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨659732, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (2,8), (1,10), (3,10)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393364, ⟨[(0,4), (1,4), (2,5), (3,5), (0,8), (3,8), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨524398, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,8), (2,8)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨530446, ⟨[(0,4), (1,4), (2,5), (3,5), (0,7), (3,7), (1,9), (2,9)], [17, 130, 144, 1026, 1040]⟩⟩,
  .edge ⟨527462, ⟨[(2,5), (3,5), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [36, 72, 264, 288, 520, 544, 1032, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AsiFATZDAHWBADBHABILAAPXAAIVAAAiAAKPAAAcAAMbAAEaAAOJAAACAACOAARPAAAcAAvVAAmhAAVJAAACAAXbAADcAAZnAACaAAbdAABYAAdRAABIAAfTAAAgAAhNAACoAAjZAABWAAlfAABEAADUAAoJAAACAAqNAACoAAulAAtnAAA-AAA8AAAwAA_hAAyJAAACAA0NAACoAA2RAABIAA4TAAAgAA-bAA7lAAA0AA9ZAADuAABwAAAmABBJAAACABDNAACoABHlABGnAAA-AAA8AAAwACEXABpJABghABNVAAAiABPlAAGIABRNAAAUABTZAABuABVfAAEcABXdAAEmABZPAAEOABbTAAEAABdRAAEEABfbAAEaAADUABiVAAAiABkbAAEaABolABnnAAA-AADMAAGQABrbAAEaAB7hABuVAAAiABwZAABuABydAAEmAB0fAAEcAB2lAAGIAB6NAB5PAAAAAACOAAAmAB9VAAAiAB_ZAABuACDlACCnAAA-AADMAACyACkhACVJACIPAAEOACKlAAGIACUZACNVAABWACPnAACaACRTAAEAACTbAADuAAFsAAAqACjVACYbAADcACaZAABWACcdAABYACiPACflAAGIAChNAAAAAAASAAAqAAB-AC0JACrVACoZAABWACqPAAEOAAAqACtPAAEOACznACwlAAA-ACyZAADAAAAqAAFYADAVAC5lAC4jAABcAAAIAC7ZAABWAC_NAC-PAAAAAAAqAAASAAB-AFrhAEcVADbJADGlAAGIADIZAABWADKNAAAaADQLADNXAAB-ADPjAAAGAAAsADaXADTdAABYADVfAABEADXPAAEOADZjAAAOAACAAAASADdZAABWADflAAGIAEHLAD4jADjNAAGuADlTAAFiADndAABYADpRAAFIADrfAABEADtbAADcAD3PADwnAACaADyXAAAOAD0pAACsAD2rAACcAADIAADUAEGXAD7fAABEAD9bAADcAD_nAACaAEBrAACcAEDdAABYAEFpAACsAADIAAAsAEJfAABEAEXXAEMdAABYAEObAADcAEQpAACsAESjAAAOAEWNAEVPAAAAAACAAACSAEbPAEaNAAAAAAASAAAqAFYJAEflAAGIAEhNAAAaAE9LAEkjAAAGAEmPAAEOAEoTAAEAAEqpAACsAE0XAEtfAAGGAEvrAACcAExnAACaAEzRAAEEAACeAE8ZAE3nAACaAE5RAAEEAE7rAACcAACeAAAsAE_PAAEOAFRXAFCpAACsAFQjAFFTAAEAAFHZAAESAFJRAAEEAFLdAAHeAFNnAACaAFPrAACcAACeAACAAFXZAFUnAACaAFWbAADuAAGsAAASAFmbAFblAAA0AFdZAADuAFhLAFgNAABKAABwAFlXAFkNAABKAABwAAB-AFqPAFpNAAAAAAAmAACOAGrJAGIVAF9LAFwjAAAGAFyXAAB-AF0ZAABWAF2bAADcAF4dAABYAF8lAF7nAAA-AAE0AAAsAF_PAAEOAGHnAGCZAAA6AGElAAA-AGGNAAAaAADiAACmAGeLAGLjAAAGAGdXAGOPAAEOAGWbAGRNAAAaAGTlAAFUAGVdAAFCAADkAGYfAAGGAGcnAGblAAA-AAGQAADMAAAOAGgPAAEOAGqnAGjlAAA-AGnXAGmNAAAaAADiAGpZAADAAAAqAACmAHJVAHILAGzjAGwlAABcAGyNAAGuAAAwAG_XAG2PAAGoAG-nAG5ZAAA6AG7lAAA-AG9NAAIMAAAwAAEQAHBZAABWAHHlAHEbAADcAHGnAAA-AAE0AAAsAAAEAHVLAHQbAHNNAABKAHPlAAF8AAAwAHUlAHTnAAA-AADMAAGQAAAEANYHAJjLAIyVAHbXAAAiAIVhAHeJAAACAHgPAAAcAHibAADcAHknAACaAHmTAAAgAHypAHpZAAC8AHrdAADeAHtfAABEAHvNAACQAHxRAACgAADUAH8ZAH1lAACyAH3RAABgAH5NAADmAH7rAACcAACeAIIdAH_lAADkAIHjAICRAAByAIErAACcAIGNAADgAACeAAAsAIKfAABEAISlAINNAADiAIRRAIQjAAB8AADCAADUAIUrAACcAADIAIXJAAACAIZPAAAcAIjjAIcTAAAgAIinAIfNAACUAIhlAABGAAAwAAEQAIrNAImZAADmAIoTAAAgAIqnAAIIAAEQAItTAAAgAIxnAIwZAAA6AABeAAA8AJUhAI1JAAACAI3PAAAcAJTbAI6XAAEaAJMjAI9NAACWAI_TAAAgAJBlAAA0AJLZAJERAAAeAJGpAACYAJInAACaAJKrAACcAACeAABwAJONAACWAJSZAJRpAACYAAC0AABwAACOAJWJAAACAJYPAAAcAJibAJbXAAEaAJdNAACWAJhlAJgjAAA2AAAOAAAwAACOALrXAK4JAKbhAJoVAAAiAJqnAACaAJsbAAEaAJuPAAEOAJwfAAEcAJ-lAJzNAAAwAJ1RAACCAJ3TAAEAAJ9jAJ6ZAAAsAJ8dAAEuAADUAACUAKajAKBTAAEAAKLpAKENAAHuAKGRAAEgAKIZAADCAKKdAAEeAADUAKNrAACcAKTNAKQZAABeAKSdAAH6AADIAKZRAKWZAAAuAKYdAAEYAADIAACeAACAAKdVAAAiAKfbAAEaAK3lAK2nAKjjAABGAKldAAE2AKnfAAEcAKpZAAIKAK1pAK0rAKtNAAD2AKvPAAEOAKxRAAE4AKzTAAEAAADUAADWAAC8AADMAAGQALghAK7VAAAiAK9bAAEaAK_fAAEcALFZALCnAACaALEPAAH0AACOALfNALQlALJdAAEuALPPALMjAAHEALOrAACcAAHwAACOALejALdPALUdAAG6ALcRALXnAACaALZpAAH2ALbrAACcAADIAAC-AACOAAHiAAAmALiVAAAiALkbAAEaALqlALpnALojAABGAAAIAADMAAGQAMphAMIJALvPAAEOAMHbALyVAADcAL0lAAA0AL2NAAHCAMGZAL5TAAEAAMFfAL8pAACYAMEjAL_RAAEWAMBnAACaAMDrAACcAACeAACAAAFwAAASAAGsAMoVAMLbAADcAMRZAMOnAAA6AMQPAAH8AAGsAMnPAMmNAMVfAABEAMXdAAH-AMlTAMijAMblAAHEAMdnAACaAMfpAAH2AMhrAACcAADIAMkpAAH2AADCAAFsAAASAAAqAAB-ANNJAM4VAMxjAMubAADcAMwPAAEOAAGsAMzPAAEOAM3ZAM2bAAAyAAGsAAAqANMjAM_lAM8PAAEOAM-bAAA2AAGsANBPAAEOANLbANKZANJnANGNAAD2ANIRAAIEAAGOAAFYAAAqAAGQAAAOANXVANWjANRbAADcANVnANUlAABGAACEAAFEAAAIAAB-ARGhAOPJANuVANnLANejAAAGANgXAAB-ANmZANjbAAAyANlNAABwAAHMAAGCANtNANqPAABoANslAAAwAABsAADqAOILANxjAAAGAN_XAN0nAACaAN-NAN3bAAG0AN5PAABoAN7fAAGGAN9lAAAwAABqAAHGAOFNAOCnAAA8AOElAAAwAABqAOHnAACaAAHGAOONAOLPAABoAONlAAAwAABsAADqAPPVAO2LAOfjAOUXAAAOAOWbAADcAOYnAACaAOcpAObZAACGAAGCAOerAACcAAIAAOrXAOibAADcAOknAACaAOqZAOnPAAAqAOplAACyAABqAAHsAO1ZAOubAAAyAOwnAAA6AOypAAC8AO0lAACyAABqAAGCAPGZAO5bAAAyAPDjAO8XAAAOAO-nAAA6APApAACGAPCPAAH8AAGsAPFlAACyAABqAPOXAPJjAAAOAPNlAPMnAACaAAHsAABqAAGCAQdLAQCXAPrjAPYNAPVPAAAQAPXbAAGyAACOAPqbAPblAAA0APdTAAFiAPpZAPgPAAAqAPipAACYAPkRAAAoAPmnAACaAPorAACcAACeAABwAAAmAP3bAP0ZAPvPAAAqAPxNAAASAPzlAAA0AABqAP2NAAG0AABwAP7ZAP6PAAAqAACOAQBNAQAPAP_nAACaAAHsAACOAAAmAQOjAQNNAQGnAACUAQIbAAGyAQKpAACSAQMrAACcAAIAAAHKAQcNAQbZAQUbAQTlAAA0AABqAQaPAQXpAAH2AQZrAACcAAIAAACOAAGCAAHKARFXAREZAQ1jAQsbAQjlAAAsAQlpAACYAQrNAQqPAQpdAAG6AAF4AABsAADqAQ0NAQzPAQwpAADCAQydAAG6AAF4AACOAAAmARDNARClAQ5bAAA0AQ7rAACcARBdARApAQ_PAAH2AACOAAH4AAF4AABqAADqAAHcAAB-ASsLARtJARUVARLjAAAGARNXAAB-ARTZARQbAAAyARSnAAA6AAE0AAGCARqXARXjAAAGARhbARaNAAG0ARcfAAGGARglARfdAAF-AAD8AABqARplARonARlPAAEOARndAAFOAAD8AADMAABqARsjAAAGAAAOASPVAR-XAR3jAR2NARzPAAAQAR1nAACUAAEQAAAUAR9NAR6PAAGoAR8nAAIMAAEQAAAUASGjASBbAADcASFNASEnAACUAAE0AAAUASOZASJnAAA6ASNNASMbAAAyAAE0AAAUAAGCASjXASiNASTbAAG0AShlASgPASXjAAAQASZZAAASASfRASenASddAAFeAAD8AADMAAC-AACOAAGQAAAUASrNASqjASnbAAGyASpnAACUAADMAAAOAAAUATYJAS5VASwPAAEOAS4ZAS1jAS0nAAA6AACmAS3nAAA6AACmAABmATLXATCjAS9PAAEOATBlATAnAABGAACmAABsATInATHlATGNAAD2AADqAABqATKPAAEOAACmATNPAAEOATXnATWlATVZATUrATTNAAD2AADqAADGAAAqAABsAACmAAAEAe1BAZCHAVfLATuXATfVAAAiATnhATiJAAACATkZAABuATmNAACoAABwATpJAAACATrNAACoATtZAABuAABwAU-VAUrhATyJAAACAT0lAAGIAT2ZAABWAUqjAT5NAACoAT7RAABIAUJTAT-bAADKAUAfAADOAUCdAABYAUEnAADSAUGrAADYAUIpAACsAADIAUXPAUMbAAB4AUOdAABYAUQnAACmAUSfAADEAUUpAACsAUWrAADGAADIAUZdAABYAUhbAUcnAADMAUerAADWAUgpAACsAACeAUpfAUknAADQAUmpAACsAUorAADaAACeAADUAAAsAUtJAAACAUvNAACoAU9lAUyjAABcAU0PAABOAU2RAABIAU8nAU5TAABUAU7ZAABWAABeAAA8AAAwAVWhAVBJAAACAVDNAACoAVVZAVGPAABMAVIRAABIAVUbAVLTAACqAVNlAAGIAVPnAACuAVRpAACsAVTrAACwAACeAAAmAABwAVYJAAACAVaNAACoAVelAVdjAABcAAAOAAAwAXhXAW6JAWZhAVkVAAAiAVmNAAAUAVolAAGIAVqZAABuAVsdAAEmAVuRAAEEAWYjAV7bAVyrAAEsAV0nAAE0AV2PAAEMAV4TAAEqAV6pAACsAACeAWHfAV-PAAEIAWATAAEiAWCnAAEwAWEpAACsAWGrAAEkAACeAWPPAWKnAAEQAWMrAAEKAWOpAACsAADIAWXTAWSnAAEyAWUpAACsAWWrAAEoAADIAADUAAB8AWbVAAAiAWhjAWeZAABuAWglAABcAACyAWjdAAEmAW5lAWmbAAE-AW4nAWpZAABuAW3pAWsfAAE6AW2rAWvNAAAaAWxPAADsAWzRAAEEAW1TAAE8AADUAADWAAC8AADMAADkAXYhAW9VAAAiAW_ZAABuAXDbAXCNAAGwAABwAXFdAAEmAXXNAXIlAAGIAXWjAXVPAXMfAAHmAXURAXPnAAHGAXRpAACsAXTrAAHoAADIAAC-AACOAAHiAAAmAXgjAXbVAAAiAXdZAABuAXflAABcAACyAAAIAYbhAYAJAXlNAAAUAXnlAAGIAX_ZAXqVAABWAXsPAAEUAXuRAAEEAX-jAX9bAXynAACuAX2TAX1dAAEGAAFeAX8fAX5pAACsAX7rAACwAACeAAFwAAGsAAB8AAASAYaVAYDZAABWAYFlAAGIAYZjAYIdAABYAYYPAYXNAYMbAAG4AYOfAAHqAYWTAYRnAAHGAYTpAACsAYVrAAHoAADIAAFsAAASAAAqAAAsAAB-AY1JAYqVAYljAYgZAABWAYilAABcAYkNAAAaAAASAYnZAABWAYpNAAAaAAASAY0jAYtlAABcAYzZAYwnAAHsAYyPAAEUAAFYAACyAAAOAZBVAZAjAY5lAABcAY_NAY8nAAHGAY-bAAG4AACEAAAwAAAIAAB-AcwhAaRJAZcVAZHlAAGIAZPLAZKjAAAGAZMXAAB-AZOZAABWAAAsAZRNAAAaAZbPAZUZAABWAZaXAZXjAAAOAZZnAAEQAACUAAASAAAMAZuLAZfjAAAGAZnXAZilAAGIAZmPAZlbAAGsAAHkAAHEAZplAAGIAZtPAZsZAAEUAAAsAAHEAaQPAZxlAADsAaLXAaGjAZ1ZAAESAZ3NAAAaAaFTAZ6dAAEGAZ8nAAEQAZ-rAAEKAaApAACsAaCbAAEMAaEfAAEIAADIAADwAaINAAAaAaKnAAEQAACUAaNNAAAaAaPZAAEUAAASAAD0AbPVAa2jAapLAaWXAAAOAaYlAABcAagnAabZAABWAadNAACUAafbAADMAAGSAaipAACsAaobAalrAADWAandAABYAAHQAAGSAarZAABWAatXAAAOAa1bAawlAABcAa0PAazNAAG4AAASAAAqAAGSAa4lAAGIAbCLAa_XAa-bAa9PAAGsAAHEAAHkAbBZAABWAAAsAbOPAbNbAbGZAABWAbINAAG4AbMXAbLnAADMAACUAAASAAHkAACAAcPLAbqXAbXjAbUZAAESAbWNAAGuAABwAbjbAbeZAbbPAAAqAbdlAAGIAAHEAbgPAAGsAbiNAAG0AABwAbnZAbmPAAAqAACOAbplAAGIAAHkAb2jAbtNAAGuAbvlAABcAb1nAb0bAbzZAACuAABwAAAmAAHIAcObAcLZAb6lAAGIAb8nAACuAcKPAcJNAcArAACwAcIRAcHTAcGdAcFfAADUAAHUAAHQAAHSAAHWAAHIAAHEAcNlAAGIAAAsAAGSAcvXAcYjAcTZAAESAcXbAcWNAAHgAABwAAF6AcalAAGIAcuPActZAcsbAcfnAACuAcrNAcirAACwAcqdAcpRAcoTAcnfAADUAAF2AADwAAB8AAHOAACUAAF6AAHiAACAAAB-AeCJAdNLAdAVAc1jAAAGAc3XAAB-Ac_bAc6NAAAaAc8lAAFSAc-ZAABWAAAsAAGSAdKXAdDjAAAGAdJbAdGPAAGsAdIlAAFUAAHEAAD-AdMjAAAGAAAOAdnVAdmPAddjAdYXAdTZAABWAdVlAABcAdXNAAAaAADiAdalAABcAdcNAAAaAADiAdfNAAAaAdjXAdilAADsAADiAdlbAACOAAGSAAD0Ad5XAdwjAdvPAdslAABcAduZAAESAACyAAD0Ad4PAdzlAADsAd3bAd2NAAAaAADiAAD-AAD0AeBPAd8lAADsAeAbAd_ZAAEUAACyAAD-AAD0Ae0LAejVAeUXAeLjAeIlAABcAeKNAAGuAAAwAeTPAeOlAAFaAeSNAeRbAAGsAAHkAAAwAAGaAeajAeXlAABcAeZNAAGuAAAwAeelAedbAAFSAAGSAeibAehNAAG4AAAwAAGSAerXAeqbAenNAAG0AepPAAGsAAGaAAD-AezbAeyjAevlAABcAexNAAGuAAAwAAAOAAD-AAAEAlnHAg6LAfjhAe6JAAACAfIVAfDPAe-XAAAiAfAZAABiAfCbAAB4AADuAfHZAfGlAACyAAGcAAAYAfWPAfPXAfMZAAAqAfObAAGsAADuAfRnAACmAfVpAfUZAACkAADAAAC2AfiNAfhZAfaXAAASAfcpAACQAfgTAffnAADSAAC2AAGEAAAYAAAAAfxVAfmJAAACAfsPAfpbAAB4AfrZAABiAADuAfwNAfvZAADmAAAYAAAAAfzJAAACAgtZAggbAf7XAf4PAAAqAf6NAAASAAAAAgXnAgOpAgJlAgIjAgFrAgCNAACSAgEPAACAAAAAAgHPAACAAAEKAAAOAgNNAgMjAACSAAAOAAAwAgWRAgVNAgUdAgTjAACUAAAOAADeAAHuAAEgAgfpAgelAgdPAgcjAACAAAAOAAEQAAA-AAC2AgslAgrNAgqPAglXAAASAgpnAgojAACAAAAOAADMAACOAAAmAAF8Ag5bAg4nAg3NAg2RAgzXAAG0Ag1jAACUAAAOAAC-AABwAADAAADuAjWXAhthAhQJAg_VAAAiAhFnAhCPAAEQAhENAAA8AAAAAhPlAhIRAACCAhKNAAAwAhOPAhNjAAIGAACUAAAAAAA-AhSVAAAiAhoZAhdbAhadAhXpAAEeAhZnAAE0AAC2AhcrAAEsAAD6AhnlAhgdAAEuAhmNAhlfAhkrAAEkAAD6AAHyAAAmAAF8AhsbAhrnAAE0AADAAADuAibJAhwVAAAiAiQlAh3jAh0ZAAAsAh2PAAIGAAAYAiLnAiCdAh7RAAEYAiBpAiArAh_PAAFcAACMAAGWAAFgAiKpAiJrAiITAiHfAAEiAAHyAADoAAD6AADeAiPdAiONAAH6AACUAAGgAiabAiZdAiYPAiVjAAEMAiXRAAEYAAB8AAGcAADkAAF8AidVAAAiAjDZAi-nAirlAiopAilrAikjAAAsAAAIAinjAAAsAAAIAiqjAAAsAAAIAi9bAi8RAi7dAi6PAizpAiyjAADCAAAIAi5NAi4TAi3fAADUAADyAAGEAAAwAAGcAADkAACCAAF8AjClAjBjAAAsAAAIAAA-AjVnAjUlAjTrAjSpAjRbAjQPAjPRAjOTAjNNAACeAABwAAC4AAC-AAAYAADuAAC8AAC6AACyAADAAkEhAj3ZAjkVAjblAACyAjjPAjinAjfJAAEQAjhbAADMAAF8AAA-AAGcAj2JAjxPAjonAAEQAjwlAjrNAAAwAjtRAACCAjvrAAEKAAGWAAA-Aj1lAj0NAAAwAAAAAAGcAAB-AkDPAj8JAj7nAAEQAADAAkCVAkBbAkAnAADMAADAAADuAAB-AAAYAlEVAkfJAkaZAkRjAkObAkLlAAB6AkNPAACOAAGcAkQNAABwAABKAkXPAkUbAACOAkWNAABwAABKAkZNAABwAAAAAkePAkdbAACOAADuAAAYAk9PAk8jAkzbAkwnAklZAACIAkvRAkqdAkpNAAG-AAASAkuTAktlAAHAAAGKAADoAAAoAkylAAHAAAA-Ak7nAk6NAk5lAk4ZAAB6AADuAACEAABKAAFEAAAIAlDlAlCZAlBjAAB6AAAIAAAYAAGcAlmJAlfnAlSPAlRjAlKlAAIGAlQbAlPZAlORAAIEAAGOAACyAAF8AAAOAleZAldlAlcrAlbfAlajAlZNAAD4AAAAAAAOAAGmAAGkAAGcAAAYAllPAlklAljjAAIGAAAOAAA-AAFYAAB-ApvLAnKXAmNjAl6hAltJAAAGAlvVAAAOAl1ZAlyPAAAqAl0NAAASAAAAAl5PAl4bAAGsAADuAAAYAl8JAAAGAmEVAmDPAmAZAAAqAmCbAAGqAADuAAGaAmIZAmHPAAAqAAGaAmMbAmLPAAGsAAAYAADuAmthAmslAmbJAmSVAAB-AmYnAmVPAAEQAmXNAAAwAAAAAmaNAAAwAAHGAmhVAmeZAACyAmgbAAGQAADuAmnZAmkPAAAqAmmNAAASAAAAAmrbAmqPAAGsAAAYAADuAABqAm9JAmwVAAB-Am8bAmzPAAGsAm7lAm6ZAm5dAm4NAAASAAAAAAD8AAAYAABqAAD-AnJPAnAbAAGsAnIVAnHlAnGNAnFZAAASAADuAAAUAABqAAD-AAGaAoAhAnfjAnOJAAAGAnWVAnVbAnSlAAGQAnUnAADMAAA-AAGSAneNAndRAnanAACUAncpAACSAAC2AAHYAAHKAn_lAnkVAnjZAACyAAGCAnuJAnnNAAAwAntbAnsnAnrPAAEQAAAAAAHGAABKAn-NAn9ZAn8RAn7dAn6bAn5fAn4TAn3PAADUAAHaAAHSAAHUAAGSAAGeAAHYAAGCAAHKAABqApWVAoRJAoEjAAAGAoQbAoPZAoOdAoNfAoKNAAAmAoMPAACOAAAAAAHUAAGeAAGCAAGSAoXjAoWbAoVPAAGqAAGaAAGSApVlApEnApDNAo0rAolpAokPAojdAoiRAohTAACeAAGUAAGYAAGeAAGaAozRAoyZAoxdAowTAovfAouPAotbAADUAAGSAAGaAADyAAGEAAEeAADCAAEgApCRApBdApAbAo_PAo-TAo9fAo8ZAADUAAGCAAEkAAEoAAEKAAEsAAD6AAGWAAAUApUNApTZApSfApRTApQPApPbApORApNdAADUAAGeAAGYAAE0AAEQAAEyAAEwAADAAAAUAABqApeJApdbApcdApbjAAAGAAAOAAD8AAD-ApubAptdApsNAprRApqZAppPApoTApnfAADUAAHUAAGUAAGaAAGCAAGYAAAUAAD8AAD-AqphAqoPAp5JAp4NAp1nAAA8Ap3lAAAwAAA-AADqAqLVAqAbAp9lAAGQAp_nAADMAAA-AqKXAqDjAAAOAqJlAqINAqHZAACyAADuAABKAABqAAGSAqnXAqmZAqlbAqkdAqbjAqSpAADCAqafAqZTAqYRAqXNAADUAADqAABkAADwAADyAqjNAqiRAqhTAqgfAADUAAF2AADwAABkAADqAAF4AAF6AAHcAAB-AAD0AshJAsgPAsFXAq6jAq3VAq0ZAqxlAAAsAqzNAABwAADiAq2bAACOAADuAq5bAAEMAAD-ArGVArFNArERArDTArAbAAAmArCZAABwAADuAADwAABkAADqAr0nArzlArkpArVrArUbArTdArSRArRNArQTAACeAADwAADqAABkAAD8AAD-ArjTAribArhRArgdArfNAreZArdfAADUAADaAAC6AADqAAD6AABkAADWAADYAryRArxNArwTArvdAruZArtbArsfAADUAADyAAD-AAC8AADeAADwAACQAABkAABqAsElAsDTAsCNAsBZAsAdAr_RAr-bAr9fAADUAADQAADMAABkAAD8AADAAACUAADSAAA-AsfbAsIVAACOAsSnAsRdAsQRAsPjAsOZAAIEAAGCAAAOAABkAAD8AsedAsdZAscTAsbfAsaRAsZNAADUAADqAABkAADQAADSAADAAAD8AAGSAAD0AAAEBFsDA6RBAzgHAvZLAughAspJAAAEAsrPAAD0AtHXAsubAAGSAtGVAs9nAsydAAD8As0ZAADAAs2TAADSAs4fAADQAs6RAABkAs8NAADqAADUAs_dAAD8AtBRAABkAtDjAAAOAtFZAAGCAAIEAACOAuTjAuIVAtbnAtMlAAA-AtOTAADSAtQNAACUAtSZAADAAtUdAAD8AtWRAABkAtYbAADMAtafAADQAADUAtdlAABqAttpAtgRAABkAtiNAACQAtkTAADwAtmdAADeAtoZAAC8AtqbAAD-AtsfAADyAADUAt9rAtwTAADYAtybAADWAt0RAABkAt2dAAD6At4NAADqAt6ZAAC6At8fAADaAADUAt_bAAD-AuBdAAD8AuDRAABkAuFNAADqAuHTAADwAACeAuKNAADqAuMRAABkAuOTAADwAuSbAuRZAADuAABwAAAmAuXVAuWbAAD-AAEMAubZAuabAADuAACOAuflAueNAADiAABwAAAsAuiPAAD0AvSJAvBVAumXAAB-AuoZAAHcAuqbAAF6AusdAAF4Au2jAuvNAADqAuxRAABkAuzTAADwAu1fAAF2AADUAvApAu5fAADyAu7TAADwAu9RAABkAu_NAADqAADUAADCAvNbAvEXAAGSAvMjAvHlAABqAvJNAABKAvLZAADuAACyAAAOAvRlAvQnAAA-AADMAAGQAvUNAADqAvYnAvXlAAA-AAAwAAA8Ax_XAxKhAv1VAvuJAvfbAAD-AvhdAAD8AvjNAAAUAvlRAAGYAvnZAAGCAvpPAAGaAvrTAAGUAvtfAAHUAADUAvwbAAD-AvydAAD8Av0jAAAOAAAGAw7JAw2jAv5lAABqAwLnAv8NAAAUAv-ZAADAAwAfAAEwAwCTAAEyAwEPAAEQAwGbAAE0AwIRAAGYAwKdAAGeAADUAwNNAAAUAwdrAwQRAAGWAwSdAAD6AwUbAAEsAwWPAAEKAwYTAAEoAwafAAEkAwcZAAGCAADUAwtpAwgRAAEgAwiZAADCAwkdAAEeAwmTAAGEAwofAADyAwqPAAGaAwsbAAGSAADUAwvPAAGaAwxdAAGeAwzRAAGYAw1TAAGUAACeAw4bAAGSAw6PAAGaAAGqAxJjAw-bAAGSAxAZAAGCAxCdAAGeAxEfAAHUAxINAxHPAAAAAACOAAAmAAAGAxsjAxNlAABqAxpVAxgJAxRNAAHKAxTZAAGCAxVRAAHYAxXdAAGeAxZbAAGSAxbfAAHUAxdTAAHSAxfPAAHaAADUAxoNAxjbAABKAxlnAAHGAxnPAAAAAAEQAAAwAxrZAAGCAACyAx-JAx3VAxwNAAHKAxyRAAHYAx2nAx1pAAC2AACSAACUAx5bAAGSAx9lAx8nAAA-AADMAAGQAAAGAy9jAyehAyPJAyEPAAGaAyObAyHVAAD-AyJlAABqAyLNAAAUAyNZAADuAAASAAGsAydVAySbAAD-AycPAyVlAABqAyXZAAAYAyZdAAD8AybNAAAAAAASAAGsAAB-AyglAABqAyyJAytVAyoZAylbAADuAynPAAAYAAGsAysPAyrNAAAAAAASAAAqAyxZAywbAADuAAGQAACyAy8VAy3nAy2NAAHGAAAwAy7PAy6NAAAAAAAwAAEQAAB-AzRhAzQJAzJVAzGZAzDbAADuAzFPAAAYAAGsAzIPAAGaAAAqAzLPAAGaAzPZAzObAADuAAGqAAAqAAAGAzfJAzeVAzZZAzWPAAAYAzYbAADuAAGsAzdPAzcNAAAAAAASAAAqAAAOAAAGA4OLA1zXA1GhA0HVAzmJAAB-AzunAzpPAAFYAzrlAAA-AztjAAAOAAIGAz8PAzxZAAAYAzzlAAGcAz1rAAGkAz3fAAGmAz5jAAAOAz7NAAAAAAD4Az-jAAAOA0GlA0BbAAF8A0DZAACyA0FRAAGOAAIEAAIGA0tJA0QPA0LlAAGcA0NZAAAYA0PjAAAIAAB6A0SjAAAIA0cbA0VnAAFEA0XNAABKA0ZlAACEA0bZAADuAAB6A0gnA0flAAA-AAHAA0sZA0jRAAAoA0pdA0mTAADoA0olAAGKAAHAA0rNAAASAAG-AACIA0zZA0wPAAAYA0ybAADuAACOA09jA04PA03NAAAAAABwA08bA07NAABKAABwAACOA1BbA1ANAABKAABwA1FlA1EPAAGcAACOAAB6A1UZA1JPAAAYA1RJA1MVAAB-A1ObAADuA1QnAADAAADMA1TnAADAAAEQA1oVA1XJAAB-A1dPA1alAAGcA1cNAAAAAAAwA1nnA1glAAA-A1mNA1lRA1krAAGWAAEKAACCAAAwAAEQA1ylA1rPAAGcA1tnAAA-A1xJA1wbAAF8AADMAAEQAACyA3dhA2wJA2vVA2KZA15nAADAA17lAACyA19rAAC6A1_pAAC8A2BbAADuA2DPAAAYA2FRAAC-A2HTAAC4A2JNAABwAACeA2QnA2NlAAA-A2PjAAAIAAAsA2klA2TbAAF8A2VRAACCA2XdAADkA2ZPAAGcA2hpA2cNAAAwA2eTAAGEA2gfAADyAADUA2jjAAAIAADCA2opA2njAAAIAAAsA2srA2rjAAAIAAAsA2ujAAAIAAAsAAAiA3cVA29lA20bAAF8A22dAADkA24PAAGcA28jA27RAAB8AAEYAAEMA3XjA3EnA3BdAAGgA3DNAACUAAH6A3OdA3HpAADeA3JrAAD6A3LTAADoA3NfAAHyAAEiA3WRA3RpAAFgA3TrAAGWA3VPAACMAAFcAAEYA3bZA3aPAAAYAAIGAAAsAAAiA37JA36VA3lZA3ibAADuA3knAADAAAE0A3xbA3olAAF8A3wdA3rNAAAmA3tfAAHyA3vrAAD6AAEkAAEuA31dA30rAAD6AAEsA35pA34nAAC2AAE0AAEeAAAiA4NVA4InA3_lAAA-A4HRA4GNA4DPAAAAA4FjAACUAAIGAAAwAACCA4MPA4LNAAAAAAA8AAEQAAAiA5mhA5ZVA5YJA4fZA4UbAADuA4WnAADAA4YNAABwA4aRAAC-A4eXA4djAAAOAACUAAG0A4tbA4ilAAF8A4kNAAAmA4mPAACOA4sXA4pnAADMA4rjAAAOAACAAAASA5TXA44nA4xpAAC2A4zlAAA-A41PAAEQA43jAAAOAACAA5CpA47RAAEgA49NAAHuA4_dAADeA5BjAAAOAACUA5IlA5FNAAAwA5HjAAAOAACSA5KjAAAOA5OrA5NPAAEKAACAA5SNA5RPAAAAAACAAACSA5XPA5WNAAAAAAASAAAqAAACA5lJA5gPA5dNAAAAA5fZAAAYAADmA5kbA5jZAADuAABiAAB4AAACA6QJA6DVA52PA5rNAAAAA5tZAAAYA51XA50pA5xTAAGEA5znAAC2AADSAACQAAASA5-XA59nA56pAAC2A58ZAADAAACkAACmA6CZA6BbAADuAAGsAAAqA6JPA6GZAAAYA6IlAAGcAACyA6PXA6OZA6NbAADuAAB4AABiAAAiAAACBAFHA8YhA7HJA6WLAAAEA6oVA6hXA6abAAD-A6cjAAAOA6glA6fNAAAwAAGuAABcA6jbAAD-A6nNA6mPAAGaAAGsAAG0A64XA6zjA6wlA6tbAAGSA6vNAAAwAAG4A6ybAAGSAAFSA63lA62NAAAwAAGuAABcA7CjA67PAAGaA7BlA6-NAAAwA7AbAAHkAAGsAAFaA7GlA7FNAAAwAAGuAABcA79LA7kVA7TXA7MPAAD0A7SlA7PbAAD-A7RZAACyAAEUAADsA7djA7WPAAD0A7clA7ZbAAD-A7bNAADiAAAaAADsA7fPAAD0A7jlA7iZAACyAAESAABcA7mPAAD0A7wjA7vNA7sXA7rbAAGSAACOA7ulAADiAADsAAAaA72XA71lA70NAADiAAAaAABcA78ZA77lA76NAADiAAAaAABcAABWA8LVA8CXA8BjAAAOAAAGA8KjA8FbAAD-A8JPA8IlAAHEAAFUAAGsAAAGA8XjA8WXA8PbAAGSA8VNA8UlA8TZAAAsAABWAAFSAAAaAAB-AAAGA-4JA97VA88LA8dXAAB-A81jA80lA8hPAACAA8jZAAHiA8lbAAF6A8znA8oNAACUA8yrA8rdAAHOA8tRAAB8A8vTAADwA8xfAAF2AADUAACwAACuAAGIA87ZA84bAAF6A86NAABwAAHgAAESA9iXA9XjA9AbAAGSA9EZA9DlAAAsAAGIA9WlA9VnA9IPAAHEA9KNAAHIA9UrA9NRAAHWA9PTAAHSA9RdAAHQA9TfAAHUAADUAACwAACuAAGIA9hNA9glA9bnAAHIA9dbAAAmA9fZAABwAACuAABcAAGuA92jA9rbA9oZA9nlAAHkAAGIA9qPAACOAAAqA9xZA9wPA9vNAABwAAG0AAGsA91PA90lAAHEAAGIAAAqA96ZA95NAABwAAGuAAESA-VjA-UlA-LLA-APAACAA-CbAAHkA-KZA-JNA-GXAAASA-InAACUAADMAAG4AABWA-PXA-OZAAAsAABWA-RbAAHkA-TPAAHEAAGsAAGIA-jLA-iZA-hXA-abAAGSA-glA-dPAAAqA-fNAAASAAG4AABcAAAOAABWA-3XA-2lA-vnA-upA-pbAAGSA-trA-sdAAHQAABYAADWAACsA-1ZA-0NA-zbAAGSAADMAACUAABWAABcAAAOA_uVA_dLA-8PAAD0A_clA_DXA_CNA_BZAAASAAEUAAAaA_JjA_INA_HnAACUAAEQAAAaA_bZA_aNA_NTAADwA_ZdA_YnA_XrA_WpA_VbA_UfAADIAAEIAAEMAACsAAEKAAEQAAEGAAAaAAESAADsA_tjA_mXA_llA_iPAAHEA_kZAAAsAAEUAAGIA_slA_pPAAHEA_rbAAHkAAGsAAGIAAAGBAElA_9LA_8NA_zPAAAMA_7ZA_2XAAASA_6jA_5nAACUAAEQAAAOAABWAAAaBADjBACXBABZAAAsAABWAAB-AAAGAAGIBDpLBBoXBAvhBAWJBALVAAB-BANjAAAIBAVlBAQNAAAwBAUnBATbAACEAAG4AAHGAABcBAiVBAZjAAAOBAhlBAcZAACyBAgnBAfPAAFYAAEUAAHsAABcBAojBAnZBAmNAAASAAAaAABWBAuZBAtlBAsNAAASAAAaAABcAABWBBLJBAyVAAB-BBKZBBJlBA2jAAAsBBIdBA5PAAAqBA7NAAASBBHbBBGfBA_TAAFsBBFnBBEpBBDrAADIAAHoAACsAAHGAAHqAAG4AABYAAGIAABWBBnNBBmlBBPZAAASBBlVBBkPBBjRBBUjAAB8BBWbAAGsBBinBBfTBBafAAFwBBepBBdrAACeAACwAACsBBhdAAFeAAEGAACuAAEEAAEUAABWAAGIAAAUBCQJBBzhBBsjAAAIBByVBBxZBBwlAACyAABcAABuAAAiBCPVBCOZBCLbBCKdBB5NAAAmBCJlBB8jAAHiBB-PAACOBCIfBCBRAAC-BCHnBCGpBCFrAADIAAHoAACsAAHGAAHmAAGIAAEmBCNNAABwAAGwAABuAAAiBCyhBCxVBCsjBCrdBCWlAADkBCqbBCZnAADMBCpZBCcpAAC8BCofBCfrAADWBCnNBCmPBClRBCkTAADUAAE8AAEEAADsAAAaAAE6AABuAAE-AAEmBCwZBCvlAACyAABcAABuAAAiBDoVBDnNBDmlBDlZBDkdBDjRBC6jAAB8BDYbBDNfBDGPBC_TAADUBDFnBDEpBDDrAADIAAEoAACsAAEyBDMnBDLrBDKpAADIAACsAAEKAAEQBDXPBDWTBDVnBDUpBDTrAACeAAEkAACsAAEwAAEiAAEIBDirBDhnBDgPBDfTBDepAACeAACsAAEqAAEMAAE0AAEsAAEEAAEmAABuAAGIAAAUAAAiBFbXBEMVBD1hBD0JBDzNBDwlAAAwBDyjAAAOAABcAACoAAACBELJBEKNBD5ZAABwBEJPBEIRBD9bAAAmBEHTBEGlBEFnBEEpBEDrAACeAACwAACsAACuAAGIAACqAABIAABMAACoAAACBEghBEfJBEeNBERlAAAwBEdjBEcPBEbRBEWnAAA8BEaTBEZZAABeAABWAABUAABIAABOAABcAACoAAACBFaJBFZlBFYZBEljAAAsBFXNBFWRBFJTBE8PBE7dBE0bBEtfAADUBEznBEypBExrAACeAADaAACsAADQBE6nBE5rBE4pAACeAACsAADWAADMAABYBFIbBFHdBFGnBFFfBFEpBFDrAADIAADGAACsAADEAACmAABYAAB4BFVbBFUfBFTdBFSnBFRrBFQpAADIAACsAADYAADSAABYAADOAADKAABIAACoAABWAAGIAAACBFrVBFkhBFjJBFiNBFhZAABwAABuAACoAAACBFqJBFpZBFoNAABwAACoAABuAAACAAAiBRwBBLvHBIChBGdLBFyJAAAEBGSVBGBXBGAPBF3nAACmBF5lAABsBF7ZAAAqBF9rAADGBF_NAADqAAD2AAEOBGLjBGGnBGFPAACmAAEOBGIlAABqBGKNAADqAAD2BGRPBGOlAABsBGQnAACmAABGAAEOBGcPBGVZAABmBGZjBGYnAACmAAA6BGbnAACmAAA6AAEOBHdJBG8VBGpXBGiNAAAUBGkjAAAOBGobBGnnAADMAACUAAGyBGrNAAAUBG7bBGulAAGQBGwPAACOBG6jBG5ZBG0RAAC-BG2nAADMBG4dAAD8AAFeAAASAAAQAAG0BHOXBHHjBHAZAAGCBHGnBHDNAAAUBHFbAAE0AAAyAAA6BHNbBHKNAAAUBHMnAAE0AACUAADcBHWjBHRNAAAUBHVPBHUnAAEQAAIMAAGoBHYNAAAUBHcPBHbnAAEQAACUAAAQBH3VBHiXBHhjAAAOAAAGBH2jBHtbBHmlAABqBHonAADMBHsPBHrdAAD8AAFOAAEOBH1NBH0fBHxlAABqBHzdAAD8AAF-AAGGAAG0AAAGBIBjBIAXBH7ZAAGCBH_bBH-nAAE0AAA6AAAyAAB-AAAGBK6JBJ7VBIuLBIHXAAB-BIJZAAHcBIZjBIMNAADqBIOlAABqBIYbBIXrBISdAAF4BIUpAAH4BIWPAACOAAH2AACcAAA0BIjbBIcNAAAmBIePAACOBIipBIhdAAF4AAG6AADCBItlBIspBInNAADqBIpPAABsBIrdAAF4AAG6AACYAAAsBJKXBI_jBIyNAAHKBI0ZAAGCBI8bBI3PAACOBI7pBI6rAAIAAACcAAH2BI-lAABqAAA0BJBNAAHKBJJnBJIbBJHpBJGrAAIAAACcAACSAAGyAACUBJijBJXbBJUZBJPNAAAmBJRPAACOBJTnAAHsAACaBJWPAACOAAAqBJbZBJaNAABwAAG0BJhPBJgNBJflAABqAAA0AAASAAAqBJ2NBJlbAAAmBJ1lBJ0TBJpZAABwBJzPBJypBJxRBJwnBJvrAACeAACcAACaAAAoAACYAAAqAAFiAAA0BJ6PBJ5bAACOAAGyAAAQBKVLBKGZBJ_XAAGCBKFjBKClAABqBKEnAAHsAACaAAAOBKUbBKLjBKKlAABqAACyBKTXBKSnBKRpBKQPAAGsAAH8AACGAAA6AAAOAAAyBKtjBKiXBKZZAAGCBKhbBKgnBKfpBKelAABqAACyAAC8AAA6AAAyBKsbBKrnBKmZAAHsBKqPBKplAABqAACyAAAqAACaAADcBK5XBK4bBK3nBK0pBKzrAAIAAACcBK2ZAAGCAACGAACaAADcAAAOBLcVBLDLBK-NAADqBLCPBLBlAABsAAAwAABoBLbjBLOXBLJNBLInAAHGAACaBLNnBLMlAABqAAAwAAA8BLanBLRNAAHGBLZbBLYPBLXfBLWlAABqAAAwAAGGAABoAAG0AACaAAAGBLkLBLfNAADqBLjPBLilAABsAAAwAABoBLujBLtXBLoZAAGCBLsbBLrNAAHMAABwAAAyAAB-AAAGBPlLBNeXBMhhBL-JBL1VAAB-BL3jAAAIBL9bBL6nAAFEBL8lAACEAABGAADcBMUVBMBjAAAOBMPlBMOPBMFbAAGQBMHZAAAqBMJnAAFYBMNNBMMRAAGOAAIEAAD2AAEOBMTPBMSbAAGsAAA2AAEOBMcjBMbPBMYZAAAqBMabAAGsAAAyAAEOBMgbBMfPAAGsAAEOAADcBNDJBMkVAAB-BNCbBM9ZBMoPAAAqBMqNAAASBM8fBM7dBMuTAAFsBMyjBMxpAADCAAH2BM6lBM5nBM4pBM3rAADIAACcAAH2AACaAAHEAAH-AABEBNBnBNAPAAGsAAH8AAA6AADcBNdPBNGbAAGsBNcVBNblBNaNBNLZAAASBNZTBNOfAAFwBNYpBNRjAACABNXRBNWnBNVrAACeAACcAACaAAEWAACYAAEAAAHCAAA0AADcAAEOBOSJBNrhBNqVBNpbBNklAAGQBNmnAADMBNojAAAIAABGAAEaAAAiBORVBOQbBOPfBOKZBNxNAAAmBOBlBN0jAAHiBN2PAACOBOAdBN5RAAC-BN_nBN-pBN9rAADIAACcAAH2AACaAAG6BOJdBOEPAACOBOIjBOHrAAHwAACcAAHEAAEuBOOnBONPAACOAAH0AACaAAEcAAEaAAAiBOwhBOvVBOubBOXlAAGQBOZnAADMBOtjBOsdBOrfBOqZBOfpAAC8BOhrAADWBOpNBOoPBOnRBOmTAADUAAEAAAE4AAEOAAD2AAIKAAEcAAE2AABGAAEaAAAiBPkVBPjnBPibBPhPBPgfBPTlBO4jAACABPSTBPJpBPIrBPDNBO-RAACeBPCZBPBdAADIAAEYAAAuBPHZBPGdAADIAAH6AABeAACcBPRNBPQRBPPZBPOdAADUAAEeAADCAAEgAAHuAAEABPfNBPeRBPdTBPYjAACUBPcZBPbdAADUAAEuAAAsAAEAAACCAAAwAAEcAAEOAAEaAACaAAAiBQXVBP2hBP1JBP0PBPrbAACOBPzXBPyNBPvlAAAwBPxjAAAOAAA2AACWAAEaAAAcAAACBQWJBQVPBP6bAACOBQUXBQDjBQCNBP_ZAABwBQBpAAC0AACYAACWBQTNBQSTBQRlBQIZAABwBQQRBQPpBQOnBQNrAACeAACcAACaAACYAAAeAAA0AAAgAACWAAEaAAAcAAACBRvXBQ2hBQ1JBQ0PBQrjBQkNBQjTBQgnAAA8BQiZAABeAAA6AAAgBQqZBQpTBQonAAEQAAIIAAAgAADmBQzTBQunAAEQBQyNBQxlAAAwAABGAACUAAAgAAAcAAACBRuJBRtPBRsbBRrnBRqTBRfpBRWZBRLdBRKfBRDlBRCrAADIAACcBRJNBRGRAADUBRIjAADCAAB8AADiAABEBRVlBROjAAAsBRURBRTrBRSNAACeAADgAACcAAByAADkBRelBRdRBRcNBRbrAACeAACcAADmAABgAACyBRpZBRodBRnfBRmNBRlRAADUAACgAACQAABEAADeAAC8AAAgAACaAADcAAAcAAACAAAiBWGHBTdhBSeJBSBVBR2LAAAEBR8bBR5lAAGQBR7nAADMAAA-BSANBR_lAAAwAAF8AABKBSDLAAAEBSZjBSOXBSNZBSIlAAAsBSMbBSLnAAE0AAA-AADcAABWBSYPBSRnAAEQBSXZBSWlBSVNAAAwAAIMAAA-AAA6AAGoBSdlBScNAAAwAAGuAABcBTCVBStLBSsPBSjnAACmBSrlBSoXBSnZAAAqAADABSqNAADiAAAaAAA-AAEOBTBjBSwXAAAOBTAPBS5bBS4fBS1nAADMBS3lAAGQAAA-AAGGBS_NBS-lBS9dAADkAAFCAAFUAAAaAAEOAAAGBTOLBTNPBTGnAACmBTMZBTLlBTKNAADiAAAaAAA-AAA6AAEOBTcjBTbXBTaZBTZbBTYdBTVlAAAsBTXnAAE0AAA-AABYAADcAABWAAB-AAAGBUtVBTyJBTlbBTiPAACOBTkNAAAmAAAABTxlBTwZBTtLBTqXAAB-BTsNAABwAABKBTvNAABwAABKAADuAAA0BUslBUrNBUQLBUPPBT-XBT5ZAAASBT9nBT8bAAGsAADuAACaBUOpBUBjAACABUNTBUMZBULRBUKdBUJnBUIrAACeAACcAACaAAHeAAEEAAESAAEAAACsAAEOBUqjBUpPBUoTBUnpBUeXBUXZAAAsBUdnBUcRBUbrAACeAACcAAEEAACaBUmfBUlrBUknBUjRAACeAAEEAACaAACcAAGGAACsAAEAAAEOAAAGAAAaAAGIBVvJBVuZBVtlBVGLBVFfBU4XBU1PAAAqBU3NAAASAAAABVEdBVDbBVCpBVBjBU-NAACSBVAPAACAAAAAAAAOAACsAADcAABYAABEBVWjBVJXAAAsBVVfBVUbBVTnBVSrBVRdBVQpAADIAACsAABYAACcAACaAADcAABEBVsNBVrTBVqdBVpRBVofBVnbBVePAADUBVmnBVlXBVkpBVjrAADIAACcAACsAAAOAACaAADcAABEAAFIAABYAAFiAAGuAAGIAABWBWFlBWEZBWDNBV-LBV1XAAASBV9dBV8fBV7PBV6jAACAAAAOAAEOAABEAABYBWCXBWBjAAAsAAAGAAB-AAAaAABWAAGIBYALBXFXBWmhBWXJBWMVAAB-BWUlBWTZBWQNAAASBWSPAAAqAAAAAABWBWWjAAAIAABcBWhVBWgPBWbnAAFYBWflBWeZAAAqAADAAAA-AAEOBWlZBWkPAAAqAAEOAABWBW2JBWpVAAB-BW1bBW0ZBWzdBWuPAAAqBWylBWxNAAASAAAAAAGIAABYAABWAADcBXEPBXDlBW6ZAAAqBXCVBXBnBXATBW_bAAFsAADuAAEAAACaAABWAAGIAAEOBXhJBXgbBXRhBXQVBXPZBXMlAACyBXOnAADMAAA-AABuAAAiBXfVBXeZBXddBXcfBXblBXYNAAAmBXaPAACOAAAAAAGIAAEcAAEmAABuAAAiAAEaBXrhBXqVBXpbBXmlAAGQBXonAADMAAA-AAEaAAAiBX_VBX-lBX9NBX8ZBX7fBX6dBX5PBX4TBX3RBX2bAADUAAEaAAEEAAEAAAEOAAEmAAEcAABuAAAUAAGIAAAiBY6XBY5PBYcVBYNhBYMJBYLNBYIlAAAwBYKnAAA8AAA-AACoAAACBYbJBYaNBYZRBYYTBYTbAAAmBYXlBYWZAABwAADuAAA0AAAgAABIAACoAAACBYmhBYlJBYkNBYhlAAAwBYjnAAA8AAA-AACoAAACBY4JBY3bBY2nBY1dBY0RBYzTBYyNBYxZBYwfAADUAABEAABWAACoAAAgAABIAABYAACaAADcAAACAAAcBZCVBZBPBZAbBY_JAACOAAACAAEaAAAcAAAi"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(0, 4, 7), (0, 4, 10), (1, 4, 7), (1, 4, 10), (2, 5, 8), (2, 5, 9), (2, 5, 10), (2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_036 : witnesses036.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses036.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model17208
