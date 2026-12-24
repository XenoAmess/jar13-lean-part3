module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel13752MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1984, 1984, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 552, 560, 578, 580, 584, 592, 1025, 1064, 1072, 1090, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [129], [68, 516, 1028], [130], [132], [513], [257]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532486, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572870, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1068044, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23609, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨287756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1328140, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283658, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨283705, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2104377, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2364473, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10252, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2368524, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3408908, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3408985, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081356, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41049, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081433, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12384, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2105536, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨1052768, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065152, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145920, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨20640, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10346, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101408, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6154, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20627, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101395, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130304, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4611, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨8784, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21136, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1311040, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10560, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4198410, ⟨[(1,6), (4,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6291840, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101904, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41481, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20874, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101642, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨9033, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨41066, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24073, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2104841, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154121, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2234889, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37385, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133273, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49305, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130073, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065356, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨3146124, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2102153, ⟨[(1,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41280, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8803, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨417804, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081664, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4202508, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12805, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4211472, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2832, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081936, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2885, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24725, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2105493, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2851, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065571, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081955, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33289, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨33372, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33338, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨933898, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541066, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25232, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2621834, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106000, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540832, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621600, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1680, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17040, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589827, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25481, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2106249, ⟨[(2,6), (3,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1068352, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5243200, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24742, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨2498572, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105510, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨133290, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393386, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4210858, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25251, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6291626, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2106019, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨37152, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8709, ⟨[(0,7), (2,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37190, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23827, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37139, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052755, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4198688, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4905, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12588, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨284169, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49536, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4198921, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨327952, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557382, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34176, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2195728, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557331, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2166085, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544032, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨328005, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4718880, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4211072, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2166051, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327971, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114211, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114441, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532810, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170960, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1053189, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532563, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4890, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1572960, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13084, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2170979, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨44224, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨4268131, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9408, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 516, 1028]⟩⟩,
  .edge ⟨4268112, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557164, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543852, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198665, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2165769, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4259849, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18636, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543754, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557066, ⟨[(1,6), (4,6), (1,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18602, ⟨[(1,7), (4,7), (1,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4198726, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4694, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨532780, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4718918, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589910, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33552, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196752, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260112, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨6736896, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198144, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨170144, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨40096, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8758, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨174272, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨133324, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23660, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36972, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1122816, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨557616, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨1081910, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330240, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨590121, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨8988, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2166885, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589925, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4264037, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2195781, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622917, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052678, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2166787, ⟨[(1,6), (3,6), (0,7), (1,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4263939, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2170885, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4268037, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨804128, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572917, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532533, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557113, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12341, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17289, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2569, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197001, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163081, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1929, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393369, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263321, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33605, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275628, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405676, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1733, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196805, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260165, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17093, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162885, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨36921, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196771, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1699, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260131, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17059, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162851, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33571, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405706, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1068121, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27737, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨287833, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118256, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨589872, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4709, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1146938, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4263984, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1114166, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327738, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114396, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2166832, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨5280, ⟨[(1,8), (3,8), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6432, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590106, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1118505, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1118490, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573164, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49356, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283923, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2652, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4259932, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327772, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27925, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2108693, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2179584, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4202602, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205504, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [68, 516, 1028]⟩⟩,
  .edge ⟨288021, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨336490, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4259898, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33996, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨157973, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2238741, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145894, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 516, 1028]⟩⟩,
  .edge ⟨288265, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053264, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41254, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1328234, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1198186, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263689, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5242986, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨284252, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283756, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6291660, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4718700, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532995, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨288547, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4203299, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533289, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1053513, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1065477, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1328422, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨157990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4202790, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BW4RAo_PAM4HAFlBACsTAAHJAABcABDLAAKDAABgAAuFAANNAACiAAPZAADqAARbAADeAAlhAAUdAAGWAAWVAAGgAAYrAAGcAAaXAAGYAAcnAAFyAAefAACgAAgjAAGaAAilAAGeAAktAAE4AAFWAAndAAGWAApVAAGgAAtrAAspAAB4AAEaAAEWAAwZAADqABCbAAzNAABeAA_hAA2dAADAAA4VAAGgAA6rAADCAA8nAAFyAA-pAAFqAAAEABBnAAIsAAFOAAAAAB3NABGFAACiABIbAABeABYZABLDAABEABVhABOpAAESABQVAAGgABSrAAB6ABUnAAD0AAACABXpAAIuAAHWABuhABbpAAESABtDABeVAAGgABgdAAGWABiXAAGYABkrAAGcABmfAACgABojAAGaABqlAAGeABstAAE4AAFWAAAAAB2pABxfAACGABzdAAAuAB1rAAAwAAHcAAHMACVhACIZAB7DAABEACHFAB-bAACKACAVAAGgACCpAAEYACErAAB6ACGnAAD0AAA6AACCACUbACLFAADeACNdAADAACPVAAGgACRrAADCACTpAAFqAAAsAAAmACfZACYDAABEACeFACbbAACKACdpAAEYAAEaAACCACrbACiFAADeACqpAClfAABWACndAADAACprAADCAAHcAAAsAAAmAEChACvJAABcADTLACyDAABgAC-NAC1FAACiAC3pAAESAC9ZAC6bAAAmAC8nAAFyAAACAAGCADOZADDFADCbAADsAABGADFrAAA2ADHnAAFyADJXAAHgADLfAADcADNpAAHkAAAEADSFADRpAAFIAAISAAFEADvNADWFAACiADoDADZrAAGcADdfADcZAAEeAAEEADnZADgtAABQADiXAAA4ADklAAGeADmnAAC-AAFsAAEEADqpAAESADubADtfAAB8AAFuAAFeAD5DAD4ZADzrAABaAD1nAAC-AD3fAAEeAAFsAAEEAEBFAEAbAD9pAAFIAD_fAAFKAACSAABGAACCAEuLAEFDAABgAEXNAEIFAACiAEQZAELfAADcAENpAAAsAEPbAAAmAAFqAEWbAETfAAB8AEVnAAA6AAD0AAAAAEZJAABcAElZAEkbAEdFAADsAEfVAAHeAEhdAAAyAEjrAAA2AAH4AABGAEtFAEspAErbAEqnAAFGAAD0AABGAAEaAAFEAEwJAABcAFINAEzFAACiAFHZAE8DAE3fAAEeAE5dAABYAE7rAABaAAH4AFGpAFFbAFAfAAB8AFCdAAAoAFErAAAqAAH4AAFeAAHWAAEEAFkZAFXDAFWbAFNFAAAAAFPfAAEeAFVnAFSdAABYAFUrAABaAAH4AAFsAABGAFjFAFibAFbfAAFKAFhpAFedAAB2AFgrAAB4AAH4AACSAABGAACCAAEEAIZLAFoDAABgAHIFAFrNAACiAGVZAGGJAFvTAAEEAF9hAFyrAAA2AF0tAADoAF2bAADsAF4pAAHMAF6VAAHeAF8nAAHOAAImAF_bAADsAGFnAGCdAAAyAGErAAA2AAH4AAC-AGIbAADsAGUnAGLdAAAyAGNrAAA2AGThAGQVAAHeAGSTAAD0AABGAAEWAAEcAG5JAG4TAGthAGadAAC6AGcrAAC8AGeVAAC4AGgbAAF0AGinAAHOAGkXAACQAGmfAAFQAGojAAFSAGqlAAD2AGstAAFUAAFWAGvdAAC6AG3rAGybAACyAG0fAABCAG2nAAC2AAC-AAGEAABEAHHpAG8nAAHoAHGbAG_fAAAeAHFhAHCdAAB2AHETAAFqAABEAAC-AAEcAADmAHwZAHfJAHMTAAEEAHWhAHPrAAA2AHRtAADoAHTpAAHMAHVnAAHOAAAEAHebAHZNAAAmAHbdAAAyAHdrAAA2AAH4AADeAHvNAHibAAAmAHkpAAAsAHunAHndAAAyAHprAAA2AHthAHsTAAD0AADeAAFIAAACAAAkAIYTAILJAIChAIBbAH2NAABGAH4dAACuAH6rAACyAH8VAAC4AH-nAAHOAIApAAFqAAAEAAAAAIKbAIFNAABGAIHdAACuAIJrAACyAAGEAAAAAIXNAIWbAIVpAIQdAAAoAISrAAAqAIUhAAFqAAGEAAGCAAAAAAAkAABEAKpNAIcFAACiAJsJAJVTAIgbAABGAJChAIjpAAEaAI3DAImZAAEgAIodAAC6AIqVAAC4AIsrAAC8AIuXAACQAIwfAAFQAIyjAAFSAI0lAAD2AI2tAAFUAAFWAI5VAAC4AI7dAAC6AI9rAAC8AJBZAJAnAAD0AAACAAAAAJODAJFZAAEgAJNpAJIfAACGAJKdAAAuAJMrAAAwAAGIAAFIAJUpAJRfAACGAJTtAADGAAGKAAFIAJrbAJihAJZrAAAqAJbpAAEaAJfDAJedAAAoAAIwAJhdAAAoAAIwAJqpAJlfAAB8AJndAAAoAJprAAAqAAH4AAFIAADeAKYbAKNpAJwfAAB8AKMDAJzdAAAoAJ1rAAAqAJ_hAJ4TAAFqAJ6XAABMAJ8lAABKAJ-nAAEUAAFsAKLZAKCXAAA4AKElAABKAKKTAKHtAABQAKJnAAEUAAHOAAFwAAHcAAB-AKXDAKUZAKRfAAB8AKTnAAEUAAGOAKWnAAEUAAGOAAB-AKoDAKnZAKmnAKddAABYAKfrAABaAKlhAKifAAEeAKkTAAD0AADeAAGIAAGQAAGUAAB-AMVJALcTALDhAKudAAC6AKwrAAC8AKyVAAC4AK8ZAK1DAAEgAK7FAK4bAAEkAK6nAAD0AAA6AACCALCbAK_FAAF0ALBpAAFqAAAsAAAmALRDALGZAAEgALKFALJbAAF0AAAmALMdAAC6ALQrALPnAACwAAF4AAF2ALbFALUbAAF0ALapALXdAAB2ALZrAAB4AAEmAAEQAACCAMCDALxFALoZALhpAAGCALjbAAAAALnhALmnAAHiAAA6AAFqALshALrpAAHaAAAsALwnALvbAAACAAAmAAD0AMBZAL8hAL1rAABaAL3dAABYAL5nAAHiAL7pAAHmAAEiAL-dAABYAMArAABaAAH4AAHQAMUFAMLhAMGpAAHaAMKbAMJfAAFKAACeAACAAMTbAMSpAMPrAAB4AMRdAAB2AAH4AAEQAACAAACCAM3DAMoZAMnFAMabAAAAAMcpAAGCAMmnAMffAAEeAMhdAABYAMlTAMkhAAD0AAEaAABGAAA6AAAkAM2FAM1pAM0bAMtnAAACAMvfAAAeAMzTAMyhAAFqAAHOAAEEAAAmAAAsAAAkAAB-AYENAPnbAN6LAM9ZAAAmANbBANSDANBFAACCANDTAACAANPhANGrAAAqANIpAAEQANKnAAA6ANMVAAEsANOlAAEOAAAaANRnAAA6AAD0ANYFANVJAAAkANXfAAB8AAEeANafAAB8AAEeAN3TANeJAABGAN0DANhFAACCANtpANkdAAAoANmrAAAqANohAAFqANqXAABMANsVAAEsAAE2ANvVAAEsANxdAAAoANzXAABMAAAGAN2fAAB8AAEeAN5fAAB8AABsAOaJAN9TAABGAOLhAOIBAOBFAAAkAODrAAAqAOFpAAEaAOHfAAB8AAAeAOKfAAB8AACgAOXBAOOfAAB8AOQFAAAkAOWpAOTdAAAoAOVrAAAqAAH4AAAeAOZfAAB8AACgAOcfAAB8APQBAOxFAOqhAOhTAADeAOpDAOktAAGKAOmrAAAqAOonAAACAAFsAACmAOsTAADeAOwDAOvZAAAAAAEEAACmAPPpAPIDAO9TAO2hAAFqAO4rAAAqAO6dAAAoAO8ZAABEAAHcAO_rAAAqAPBdAAAoAPHhAPEVAAEsAPGnAAC-AAFsAAH4APOTAPLhAAFqAPNtAADGAAICAACmAAAeAPmDAPlTAPchAPVpAAFqAPXVAAEsAPbFAPaZAAAAAAG2AAAeAPgpAPftAADGAAE4APkFAPjZAAAAAAG2AAAeAACgAAB-AVnFASSBARXhAQQLAPtDAACCAP9ZAPwJAAAkAPyrAAA2AP0pAAAsAP2fAADcAP4tAADoAP6TAAHQAP8nAAF4AAE-AP_JAAAkAQPfAQCrAABCAQEpAACGAQGnAAF4AQIVAAD6AQKdAADwAQOXAQNlAAEGAAAOAAA4AAEeAQSJAAAkAQufAQVpAACGAQXTAAGmAQZrAABCAQfDAQcnAAC-AQeZAADgAAEEAQtXAQiVAABOAQkjAAGAAQmdAADwAQsZAQplAAEGAQrnAAF-AACoAAEEAAIEARMTAQxpAAFIARDDAQ0tAAGwAQ2VAAGsAQ4XAACUAQ6rAAG0AQ8jAAGuAQ-ZAABEARAdAAGyARClAAEGAAFWARFXAACUARLZARIdAAGyARKnAAD0AAE-AAA4ARWDARPpAAFIARRtAAGwARTjAAGuARVnAAC-AAFsAACmAR7TARaJAAAkARiLARdZAAHQARfDAACCARhfAAGmAAEeAR0pARtDARmZAABEARodAAAuARqfAACGARstAADGAAHUARvdAAAuARxfAACGARzZAAEYAAEeAR4DAR3ZAABEAAHMAR6fAAGmAAHSASFLASAZAR_pAAAsAAFqASEpASDnAAEiAAD0AAFqASHJAAAkASNDASMpASLZAAGCAAEEAAFqASRfASQpAACGAAFqAACmAUsTATfJAS0ZASXLAAEEASnhASapAAEaAScdAABIASeVAAC4ASgDAAFEASirAABUASkXAACQASmnAAD0AAE8ASppAAISASrdAABIAStDAAFEASvVAAC4ASxXAACQASzrAABUAAE2ATMhAS3fAAFQATLDAS6pAAEaAS8tAAFUAS-VAAC4ATAXAACQATCLAACCATEdAAC6ATGjAAFSATIlAAD2ATKrAAC8AAFWAAEeATcDATPfAAFQATbtATSdAACOATUXAACQATWpAADGATYVAAC4ATarAABSAAE2AAE4ATefAAFQAAEeAUFLATwZATjpAAAsATlfAADcATntAADoATvhATqnAAD0ATsVAAHeATuDAACCAAE-AAE4ATyDAACCAUEtAT1nAAEIAUDfAT4dAADwAT6VAAD6AUCXAUBlAT-pAABKAUAhAAFwAAC-AAAOAAA4AAEeAABQAUrDAUYfAUJpAACGAUVhAUMVAAD6AUOZAADgAUQdAADwAUUXAUTlAAFwAAAQAAAIAUXZAADgAAHMAUkhAUdpAUcZAAGCAAG2AUjZAUgtAAFCAUinAAD0AAGSAAG2AUqtAUnpAADGAUpZAAFCAAG2AAE4AAB-AVGZAUxLAUwfAADcAABWAVFfAU0DAADgAVAhAU_JAU4pAACGAU6rAABCAU8VAAD6AU-lAAD2AAIaAAB-AVElAVDpAABKAAFqAAGeAABWAVmfAVhhAVgDAVLpAACGAVVJAVOrAABCAVQVAAD6AVUXAVTlAAD2AAIaAABmAVXVAAD6AVZdAADwAVfXAVelAVdLAACCAAEEAADuAABkAABEAVlDAVkpAACGAAFqAABEAABWAVrpAVqfAACGAAFKAXZBAW2DAWHLAV0ZAVxJAAB-AVzfAADcAAAeAWChAV3JAAB-AV7VAV6fAAD6AAAeAV9lAAEOAWBdAWArAAHAAAAYAAAKAWGTAWFfAAHCAAAeAAFqAWVJAWUfAWLTAAFQAWThAWOrAABCAWQlAAD2AWSVAAD6AAAYAAFqAAAeAW1fAWqhAWZVAAD6AWbdAADwAWplAWoXAWfTAAFwAWnZAWirAABCAWkjAACsAWmtAAGGAACIAAEEAAAGAAAKAWsVAAD6AWudAADwAW0lAWzTAWyZAABEAAHMAAFqAAAKAAAeAXYZAW7LAW6fAADcAAAeAXJJAXIfAW_TAAFQAXHhAXCrAABCAXElAAD2AXGVAAD6AAAYAAFqAAAeAXXfAXWhAXNVAAD6AXPdAADwAXVlAXUXAXTTAAFwAAFeAAAGAAAKAAHWAAAeAAAAAYDTAYChAXfJAXefAAFQAAAeAX3LAXkZAXjfAADcAAAeAX2DAXpVAXofAAD6AAAeAXxdAXsrAAH4AXwlAXvfAADwAAAeAAAYAX1lAX0XAAFwAAAGAAAKAAAAAYBfAX6VAAD6AX8dAADwAYAlAX_XAAFwAAAGAAAKAAAeAAFIAADeAgyLAbjJAYuZAYJTAAEEAYlhAYiBAYNDAAB-AYPrAAA2AYRtAADoAYXFAYUnAAHOAYWfAADcAAE-AYZVAAHeAYhbAYcpAAHMAYedAAAyAYglAAD2AAAMAACIAYkfAADcAACgAYrBAYodAAAyAYqrAAA2AAH4AYtfAADcAACgAZ6TAZzDAYyBAAB-AZUhAY1dAAC6AZJFAY4rAAC8AY6VAAC4AY8bAAFeAY-nAAHOAZAXAACQAZCfAAFQAZEjAAFSAZGlAAD2AZItAAFUAAFWAZLVAAC4AZNrAAC8AZPlAAD2AZTbAZSpAAFqAAAMAAAKAZkFAZXbAAFeAZZVAAC4AZbdAAC6AZdXAACQAZjrAZgfAABCAZitAABSAAE4AAE2AZmdAAC6AZoVAAC4AZubAZrrAACyAZtXAACQAAE2AZylAZxXAACQAAAWAAAKAZ3hAZ2fAAFQAAEeAZ5fAAFQAAEeAauBAaZhAZ-DAAB-AaMFAaBnAAHOAaLfAaErAABCAaGdAADwAaIVAAD6AaKlAAD2AAAOAAEeAaYfAaPrAABCAaRlAAD2AaXbAaUdAADwAaWVAAD6AAAOAAAAAAEeAabDAAB-AatnAaiFAafdAAC0AahrAAC2AAH4AakdAAC0AasbAapVAaoXAABOAAA4AarrAAC2AAH4AAAAAAD0AbChAbBfAayrAABCAa0VAAD6Aa-FAa9DAa4dAADwAa8XAa7lAAD2AADuAABkAABEAbAlAAD2AAIaAABsAbiDAbTFAbSXAbRfAbIVAABOAbKbAAIUAbMdAADwAbQlAbPrAABCAAH4AADuAABsAAGYAbhbAbgXAbffAbYVAABOAbadAADwAbelAbdjAACsAAFYAADuAABsAAGYAACKAABEAdDZAcyBAb7DAboTAABEAb0hAbxFAbsrAAA2AbutAADoAbwbAAAAAABGAbzfAADcAACkAb4FAb3bAAAAAABGAb6fAADcAACkAclFAb-fAADcAcKTAcDhAcCnAAD0AAE-AcFdAAAyAcHbAACKAcJrAAA2AAEWAcMtAADoAcYhAcXnAcQVAAHeAcSrAAA2AcUdAAAyAcWpAAFIAACSAAE-AckbAcbVAAHeAcddAAAyAcfXAAHgAcjnAcirAAA2AAH4AAE8AABGAcnfAADcAcxnAcqtAADoAcwbAcvTAcuhAAD0AAHwAACkAACIAAE-Ac0fAADcAdCFAdBbAc4DAAAAAdAnAc7tAADoAc_hAc-TAAD0AACgAAE4AAE-AAAgAAAkAflBAe2DAeLTAdcbAdJFAADeAdVhAdMdAADWAdOVAAG6AdQrAADaAdSlAAEOAdUpAAFqAAAMAdXdAADWAdZVAAG6AdbtAAIqAAHwAd2hAdfVAAG6AdxFAdidAAG-AdkrAAHAAdmXAACaAdonAAC-AdqjAAG4AdsfAAHCAdulAAEOAdwtAAG8AAFWAdzdAAG-Ad1lAAEOAAAKAeAFAd5dAAG-Ad_rAd8VAAG6Ad-pAAIOAAEaAAEWAeKtAeDdAAEKAeFVAAG6AeJlAeIXAACaAAAWAAAKAACIAejhAeYFAeXbAeQrAADMAeStAAGKAeUnAAACAeWpAAFIAAISAABGAeifAebrAABCAedlAAEOAefVAAD6AehdAADwAAIeAACkAepFAeobAennAAACAAD0AABGAe1bAe0fAetVAAD6AevdAADwAezlAeyrAABCAAH4AAHyAACkAABGAfSFAfRfAe6dAADwAe8VAAD6AfIhAe_rAABCAfHXAfETAfDlAAFwAAAOAfGpAAFIAAISAAA4AfOTAfLrAABCAfNbAADeAAEWAfQrAABCAAH4AAEeAfkfAfjbAfWVAAD6AfYdAADwAfipAfhTAfchAAFqAfgtAffnAAEIAAFOAABQAAFEAAGCAAAAAAEeAgpTAgYhAgLDAgKFAf7bAfsdAADIAfurAADMAf0VAfxfAAD6AfzpAAFqAAAiAf2pAAFqAf6XAf5lAAFwAAAcAAHGAf_VAf-fAAD6AAAgAgFdAgCrAAH4AgEfAADwAAAgAgJXAgIlAAFwAAHKAAHIAAAkAgXfAgOVAAD6AgQdAADwAgWFAgVXAgUlAAFwAAAOAAA4AAAkAAEeAgoFAgjDAgebAgdtAAI2AAE4AgitAghrAABSAAEWAAEuAgntAgmnAAEIAAC-AABQAAAkAgxFAgwDAgvfAgubAAIUAABGAABsAABEAAAkAmCJAizTAh8bAg3dAACuAhThAg6rAACyAg8VAAC4AhMFAhFDAhABAADeAhCpAAFqAhEZAAAAAAAsAhHpAAFqAhLZAhKlAAD2AAIWAAAsAhOpAAFqAhSDAhRlAAD2AAAMAACCAhdBAhWFAADeAhcDAhZfAAFQAhbZAABEAAFoAACCAhtDAhmFAhhVAAC4AhjrAACyAhlXAACQAAE2AhoVAAC4AhqXAACQAhsrAACyAAE2Ah3ZAhwVAAC4Ah2pAhzrAABUAh1XAACQAAE2AAEQAh7FAh6XAACQAAA4AACCAimDAilZAiQhAiBdAABIAiDrAABUAiLFAiGBAABEAiIVAAC4AiKnAAD0AAA6AiNVAAC4AiPlAAD2AAAKAiSBAABEAicFAiVdAABIAiXVAAC4AiZXAACQAibrAABUAAE2AiktAifdAABIAihVAAC4AijrAABSAAGIAACIAAAmAiyFAirhAiqfAAFQAABiAixZAiudAABIAiwXAACQAAA0AAAmAACCAknBAkEDAjhhAjIFAi5rAAC8AjBZAi8nAAC-Ai-dAAA8AjApAAFIAAEiAjDnAAC-AjHbAjGpAAFIAAAsAAAmAjafAjLrAABCAjNnAAC-AjPVAAD6AjRdAADwAjTlAAD2AjZbAjYpAjXZAADkAAIgAAAMAAAKAjgZAjdtAAFUAjfnAAC-AAEwAAFoAjvFAjqZAjlbAAAAAjndAAA8AjprAAA-AAH4AjubAjtnAAACAAD0AAAmAj7fAjyZAADkAj0VAAD6Aj2dAADwAj6bAj5nAAD-AAD0AAAmAkDZAkCbAj_dAAA8AkBrAAA-AAH4AAFKAAFoAkmFAkTbAkOhAkJrAACYAkLtAAFUAkNpAAFIAAIcAkQdAACWAkSrAACYAAH4AkZhAkYfAkXtAAFUAAH6AABiAklZAkkfAkdVAAD6AkfdAADwAkjXAkijAAGAAAFYAAA0AABiAAAmAACCAlJhAlIfAk7ZAksrAABCAkybAkvVAAD6AkxlAAD2AAIaAk6FAk5DAk2VAAD6Ak4lAAD2AAIaAACAAADeAlHFAlGDAk_rAABCAlBVAAD6AlFXAlElAAD2AAIaAABmAABEAAHQAACgAlzDAlkFAlZZAlYXAlPVAABOAlRbAAAAAlXfAlWlAlVjAACsAAFYAAGeAABWAAGYAljXAlifAldVAABOAlhlAlgjAACsAAFYAAGeAABsAAGYAlyZAlxbAlwXAlvfAlqVAABOAlulAltjAACsAAFYAAGeAACgAAGYAADeAAHQAmBbAmAZAl_pAl-XAl9fAl6VAABOAl8jAAGAAAFYAACgAAGYAAEQAABEAACAAoQBAnRFAmcDAmPZAmIbAAAAAmMhAmLTAABEAABGAmOTAABEAABGAmVhAmUTAmTbAADeAAAmAAEEAmbpAmaTAmZbAADeAAAmAAEEAAAsAmyhAmnTAmgbAADeAmmZAmjpAAEYAmlnAAD0AAA6AAAmAmxfAmwbAmrpAAFIAmvZAmutAAGKAAIcAAAsAABGAACmAnIZAm7TAm2bAACKAm6tAm5pAAEYAAEaAAEuAnHfAnGbAm_VAAD6AnBdAADwAnFXAnEjAAGAAAFYAAIEAABGAACmAnQTAnPtAnOpAnNbAADeAAAmAAAsAABQAAEEAoPDAnuhAnjTAnWZAABEAnibAnZnAAC-AnhfAncVAAD6AnedAADwAngpAAFqAAAsAAEwAAAmAntfAnsZAnntAAGGAnrbAnqnAAC-AAIkAABGAAEEAACkAoIbAn7TAnyZAABEAn6pAn5tAn4fAn3rAABCAAHcAAFoAAHUAAAsAoHfAoGZAn_VAAD6AoBdAADwAoFXAoErAABCAAH4AAHuAAEEAACkAoOTAoNtAoMZAABEAAAmAACIAABGAACCAo-FAo9DAooZAolfAoghAoXVAAD6AoZbAAAAAofTAocdAADwAoenAAD0AAA6AABGAoibAAAAAokpAAGCAAEaAonbAAAAAAAgAo8TAo1hAo0fAotVAAD6AovdAADwAozXAoylAAFwAAAQAAAIAAG2Ao7pAo6bAo5nAAACAAHOAAAmAAAsAAEEAAB-AAAkA9RLAwENAq_JApiHApFBAABcApHFAACiApJDAABgApXZApShApNpAAAsApPTAAEEApRbAAAmAADeApUTAAEEApWbAAAmAADeAphTApchApbpAAEaAAGCApgpApfbAABGAAAAAAFIAABEAp2BAplFAAAkApnDAAB-ApvZApqpAAAsApsbAAAmApufAADcAAAeAp1bAp0pApzfAAB8AAEeAAGCAAAAAqUTAqFhAp6ZAAEEAp8bAABGAqCFAp_DAACCAqBfAAFQAAEeAqEfAAFQAAFKAqHZAAEEAqRDAqKFAACCAqMbAABGAqQtAqPpAADGAAFIAACIAqTfAAFQAAEeAqmZAqfhAqYbAAAmAqapAAAsAqeFAqdfAADcAABWAADeAqhbAAAmAqlFAqkpAAAsAAFqAADeAq0hAqvbAquDAqrFAACCAqtpAAEaAAEYAABEAqzFAqyDAACCAABEAACKAq-DAq3FAACCAq9bAq8pAq7XAABMAAGYAAEYAACKAABEAsJHArCFAACiArqBArLTArGDAABgArIZAADqArKbAABeAAAAArXhArODAABgArQpAAESArWZArTbAAAmArVnAAFyAAACAAGCArdZArabAAAmArcpAAAsAAFqArjbArgDAABgArinAAA6AAD0ArppArodArnDAABgAAAAAABIAAFqAr4bArtDAABgArvZAAAmAr3pAr2TArzhAAFqAr1nAAA6AAC-AABEAAGCAsEZAr7pAAAsAsDTAsChAr_DAABgAsBnAAD0AAACAAFIAADeAsITAsHDAABgAAAAAACKAuNBAs8FAsNDAACCAsfZAsQTAAHQAsahAsTtAADoAsVbAAAmAsXpAAAsAsZrAAF2AACyAscbAAAmAsepAAAsAAFqAsnTAskhAsjfAAGmAAEeAsmfAAGmAAEeAszhAsqnAAF4AsyfAstbAAB8AsxdAswrAAF8AABUAABIAAEeAs7dAs6nAs3pAAEiAs5bAAA6AAFqAAD0AABIAtabAtRDAtATAACAAtMhAtDZAAAmAtFpAAEQAtLdAtInAAA6AtKrAAEmAABUAABIAtOZAAAmAtQnAAA6AAD0AtTZAAAmAtZpAtWnAAA6AtYfAAB8AAEeAAGCAt-DAtrTAtipAtfhAAEQAthfAACGAAFKAtohAtlZAABEAtnXAACaAAAWAtqfAAHCAAAeAtzhAtupAAEQAtydAtxtAAG8AACIAACuAt9pAt8dAt3ZAAAsAt7rAt6nAAEiAAD0AABUAACuAAFqAuMZAuBpAAAsAuLnAuGTAuFfAADcAAAeAuKdAuJfAADcAAAeAACuAAACAAAAAu1ZAuQbAAAmAusFAupTAuUDAACCAuehAuXpAAAsAuZXAAHgAubfAADcAudnAAD0AAE-AugXAAHgAuojAujfAADcAunnAumtAADoAAE4AAC-AABwAurfAADcAABWAu0TAuxhAuwfAADcAAFKAuzpAAAsAAFIAADeAv5TAvcDAu5FAACCAvLbAvAhAu9pAAFqAu_fAAB8AAAeAvKpAvDXAABMAvJjAvGfAAB8AvIlAABKAAGeAABwAAFIAvVhAvQlAvPXAAFwAAAWAvUVAvTjAAFYAAGiAAGkAvbrAvatAvZpAADGAAFIAACIAACYAv0hAvjbAvgpAAFqAvifAAB8AAEeAvzFAvyfAvxXAvolAAFwAvwdAvvVAvspAACGAvujAAFYAAGiAAGkAAA8AAA4AAEeAAAAAv4tAv3nAAEIAAC-AABQAv_bAv-DAv9fAAB8AABsAABEAwDFAwCDAACCAABEAACKA2KJAx9HAwIBAABcAw2hAwLDAABgAwdTAwOZAAEEAwUbAwRFAAF0AwTpAAFqAAGCAwcFAwXpAAHaAwbdAwarAAH4AAAqAAAoAAAAAwpFAwibAwhZAADsAABEAwoZAwlpAAHMAwnrAAHcAAAqAABEAw1ZAw0bAwttAADoAwvpAAHMAwzdAwynAAHOAAAEAAAuAADeAABEAxaFAw_bAw6DAABgAw8TAAF0Aw-ZAADsAABEAxRTAxCDAABgAxEZAAEEAxQnAxHfAAFQAxPVAxOdAxLXAACMAxNtAACOAAGGAAAoAAEsAAC-AxTDAABgAxZZAxYpAxXnAAHoAAC-AAFqAABEAxoTAxdDAABgAxfZAAEEAxnbAxmpAxlnAxktAAEIAAGGAAC-AAFIAAAAAx8bAx5ZAxsDAABgAx4pAx3VAx2dAx1nAxyXAAECAx0lAAGMAAFwAAC-AAGyAAGsAAFIAx7DAABgAABEAADeA0XFAy8BAyBDAAB-AydZAyEbAAGUAyOhAyHTAAEEAyJtAADoAyLpAAFIAyNrAAHcAAAqAyQTAAEEAycdAybVAyYnAyVXAAECAyXpAAGOAAFqAyafAADcAAE-AAEsAAAoAyrbAymhAyhTAADeAyjnAAGQAyltAAFUAABQAyoTAADeAyqnAAGQAAD0AyzhAyyfAyvTAAFQAyxrAAD8AAAqAAEeAy3TAy2fAAFQAAEeAy7nAy6pAAGOAAFqAAD0AziTAzNhAzAZAAEEAzKDAzDbAAFeAzFpAAHWAzJdAzIrAAH4AAAqAAAoAzMfAAFQAAEeAzbDAzQbAAFeAzSXAACQAzUfAAFQAzaVAzZdAzYtAACOAAE4AAAoAAEoAzdZAAEEAzhtAzgXAACQAAA4AABQAz4ZAzvhAzsbAznDAAAAAzptAADoAzrfAADcAACgAzufAADcAABWAz1bAzyDAAAAAz0XAAHgAAGYAz3XAAHgAAGYA0EhA0DDAz-bAz9fAAIUAABsA0CfA0BrAAD8AAAqAABWAABEA0WDA0LbA0KXA0JtAAI2AADyAAGYA0VVA0UfA0TdA0SnA0RXAAECAAGYAAD0AAAoAABWAAEsAABEA1FBA0aDAAB-A0yZA0dfAADcA0xbA0ihA0hpAAHMAAAeA0kXAAHgA0wdA0vVA0unA0ptAADoA0rTAAEEA0tlAAGMAAFwAAE-AAFkAAE6AAFKA1EbA1DfA1CXA03TAACQA07hA06tAAFUAABQA1BpA1AtA0_nAAEIAAD0AABQAAGCAAA4AAEeAAAAA1pTA1chA1JZAAEEA1ZbA1MXAACQA1OfAAFQA1YdA1XDA1StAACOA1WVA1VpAAFqAAAeAAFkAAA4AAE6A1bXAACQAAAWA1eXAACQA1obA1hfAAFQA1npA1mtA1ldAACOAAE6AAE4AAAeAAAWA15hA1wZA1vbA1ufAADcAACgAADeA14bA13fA12XA11tAAFUAADyAAGYAABsAACKA2JbA1-ZA19XAAHgAAGYA2IXA2HpA2GtA2FfA2EnAAEIAAD0AABsAADyAAEYAAGYAADeA6yTA4rBA3AHA2fbA2QFAADeA2SDAABgA2YhA2VZAADqA2XpAAFqAAGCA2aZAADqA2epA2dnAAIsAAFOAAEaA2xhA2iZAADqA2kDAABgA2wFA2npAAFIA2pXAAGYA2vVA2udA2trAAH4AAAqAAAoAAEsAAAAA2zZAADqA21DAABgA2_FA2-pA29rA28VA27dAAIwAAAoAAEsAAAqAAEaAAAAA3yFA3DbAADeA3bhA3ODA3HZAABEA3JpAAFIA3NdA3MrAAH4AAAqAAAoA3WZA3RpAAEYA3VdA3UrAAH4AAAqAAAoA3adA3ZrAAH4AAAqAAAoA3fZA3epAAEYAAEaA3nDA3mrA3lpA3kdAAIwAAAoAAEaAAAqA3xrA3wdA3vtA3ufA3tpAAIwAAEaAAEeAABQAAAoAAAqA4IDA4BhA3-bA33XAACaA35tAAG8A39dA38rAAH4AAIiAAE6A4AXAACaAAAWA4FbA4EtAAIqAAHwA4HXAACaAAAWA4ibA4XhA4UZA4NXAAHgA4PpAAFqA4TdA4SnAAD0AAAEAAAuA4WpAAFqAAGCA4hpA4cZA4btAADoAAHwA4gtA4fnAAEIAAFOAABQAAEaA4qZA4nhA4mXAAHgAAAWA4ptAADoAACIAAAAA5PHA5OFA47bA4wDAABgA4yZAADsA46pA41hAAFqA45rA44nAAFGAAC-AAA-AADmA49DAABgA5HhA5CZA5BnAAD0AAEcA5GdA5FrAAH4AAAqAAAoA5NrA5MpA5LnAAHoAAC-AAEaAAAqAAAkA6xFA5yhA5hbA5YDA5VpAAFqA5XfAAIUAAAiA5eZA5bfAADcA5dpAAFqAAAiA5gpAAFqAADmA5xfA5kZAADcA5sDA5rVA5qdA5prAAH4AAAqAAAoAAEsA5wdA5vrAAH4AAAqAAAoAAAgA6WDA6DbA6CpA53ZAAAAA6BjA56nAAACA58fAAIUA6ArA5_tAAI2AAE4AAB0AAFSAAEaA6VrA6UVA6TpA6StA6JZAADoA6RjA6QdA6NnAAAEA6PlAAIyAAGeAAAoAAFSAAEuAAEaAAEsAAAqA6oZA6lbA6aXAAHgA6kjA6dfAADcA6jpA6inA6htAADoAAE4AAC-AAAiAABwA6nfAADcAAAgA6wrA6vtA6udA6tnAAEIAAC-AAA8AABQAAA-AAAkA9QbA8FFA7GHA63ZAADsA65DAABgA6_hA6-BA69pAAFIAAISAABEA7FpA7EdA7DnAAFGAAD0AABIAAEaA78BA7jZA7KDAAAAA7UhA7NtAADoA7PpAAFIA7TdA7SfAADcAACSAAAuA7idA7hVA7YXAAHgA7afAADcA7gpA7fnA7elAAGMAAFwAAE-AACSAAC4AAC6A7rhA7oDA7npAAFIAAISA7qpAAFIAAISA7xDA7wpA7vnAAACAAD0AAEaA77dA76pA75nA74VA73XAAECAAA4AAC4AAD0AAEaAABIA8AZA7_fAADcAACgA8EDA8DfAAIUAABsAABEA8vHA8iZA8RhA8QBA8LDAABgA8NpAAHkA8PnAAFyAAAEAAAkA8hBA8UDAABgA8gpA8fVA8edA8dnA8aXAAECA8clAAGMAAFwAAFOAAC6AAC4AAEaAAAkA8uBA8nhA8mDAABgAAFEA8tpA8sdA8rDAABgAAFEAABIAAEaAAAkA9PBA84ZA81hA80fAADcAACkA83XAAHgAAHuA9ODA9DhA9CdA9BVA9AXA8_rAAEMAABUAAHuAAC4AABIA9NdA9MpA9LVA9KXA9JnAAECAAD0AAHuAAC4AAEaAABIAAFEAAAkAABGBKlNBDcJA_NHA9WBAABcA9YFAACiA-iDA95ZA9cTAAEgA9uhA9fpAAEaA9tbA9inAAEUA9ktAABQA9mfAAB8A9sdA9pXAAA4A9rrAAEWAAC2AAC0AADeA94bA93pA9yfAAB8A90XAAA4A92lAABKAAFwAAFIAADeA-VTA-IhA99fAAFQA9_XAACQA-BbAABGA-HdA-GVA-FrAAH4AAA2AAFcAAAyA-KfAAFQA-MXAACQA-ObAABGA-UrA-TdA-StAACOAAGKAAAyAAA2A-bhA-abA-ZpAAEaAAEYAACKA-hbA-gpA-fnAAEUAAD0AAEYAACKA-0TA-thA-mpAAEaA-obAABGA-sZA-rnAAD0AAACAAAAA-zpA-wbAABGA-yZAAISAAAAAAFIA_MbA-9hA-4pAAEaA-8ZA-7rAAEWAAIOAABEA_LZA_KpA_JdA_IVA_DXAABMA_FfAAB8A_HlAABKAAFwAAG6AAG-AAFIAABEAADeBBNDBAEFA_RBAAAkA_vTA_UZAAFEA_ghA_XpAAEaA_ZbAABGA_bnAAFOA_fdA_erAAH4AAA2AAAyA_ifAAFQA_kXAACQA_uVA_pnA_otAAFMAAE4A_tdA_stAACOAAE4AAAyAAFcA_3ZA_0hA_zfAADgAACgA_2fAADgAACgA__hA_-fA_7nAAD4A_9rAAD8AAA2AABsBADfBACnAAD4AAD0AABsBAqbBAHTAABGBAdBBAUhBAPZBAMpAADmBAOfAAB8AAAeBARfAAB8BATpAAEaAAAeBAaZBAXfAAB8BAZpAADmAAAeBAcnAAEcAAD0BAlhBAgpAAEaBAkZBAjfAAB8AAAeAAEYBAppBAoXAABMAAGYAAFIBBABBAxZBAupAADmBAwfAADkAAAeBA_fBA0pAACGBA-VBA3TAAFQBA9hBA6nAAC-BA8rAAD8AAA2AAFqAAHeAAFKBBMTBBHhBBEpAAEaBBGfAAFQAAAeBBLpBBKtAADGAACIAAFIAADeBCJTBBohBBfFBBSBAAAkBBUXAACQBBeZBBXpAAEaBBddBBarAAH4BBctAACOAADYAAFAAAA4BBhbAABGBBnZBBkpAAEaBBmXAACQAAAWAAAABB0BBBrFAAAkBBtbAABGBBzZBBwpAAISBByXAACQAAAWAAAABB2XAACQBCIZBB5pAAISBCHFBCGjBCFdBCErBB_fAAFQBCDnBCCtAACOAAE4AAC-AAHAAAFAAADOAAFIAAA4BC7BBCMFAAAkBCkbBCXpBCQhAAEaBCSXAABMBCWZBCVlAABKAAFwAAA4BCjZBCirBCbhAAEWBCdXAABMBChdBCgfAAB8AAAeAAFAAAIOAAGCBC6ZBCxpBColAABKBCwdBCvrBCuXBCtfAACGAAFKAAAWAADMAADIBC5rBC4dBC3fBC2hAAD8AAFqAAAeAADIAADMAAAABDbZBDMhBDBbBDAXAABMAAGYBDLFBDKdBDJfBDGpAACGBDIrAAD8AADaAABWAADWAADeBDQbBDPXAABMAAGYBDaFBDZdBDYVBDXXBDWpAADEAAFqAAGYAAG6AADWAADeAABEBIiBBGRTBEaHBDhFAACiBDxZBDshBDlDAABEBDnpAAESBDpbAABeBDrnAAD0AAACBDuDAABEBDwpAAIuAAHWBEDhBD0bAABeBECDBD3XAAGYBD5fAACgBEBVBD8lAAGeBEAdBD_rAAH4AAA2AAAyAAFcAAAABEFbAABeBEZDBEYrBEXpBEKfAACGBEWVBEVdBEOXAADEBEUjBERlAABKBETtAADGAAHUAAFSAAAyAAHeAAHMAAA2AAAABFMFBE5hBEoDBEfZAABEBEhnAAC-BEnrBEkbAADeBEmdAAH4AAAyAAA2BE2ZBErpAAEYBEtbAACKBEvXAACUBExnAAD0BE1dBE0rAAH4AAC2AAC0BE4XAACUAAA4BFBDBE8ZAABEBFAnBE_pAAAEAAHMAAHOBFJZBFEpAAEYBFGXAACUBFIfAAGmAAHSBFLXAACUAAA4BFyDBFPZAABEBFhhBFabBFTpAAFqBFVnAAC-BFZdBFYrAAH4AAA2AAAyBFgVBFfdBFerAAH4AAA2AAAyAAHeBFrbBFqrBFppBFmfAAB8BFonAAImAAHOAAHMAAA2BFxrBFwpBFvtAADGAACIAAHMAAA2BGIZBF_bBF6hBF3pAAFqBF5nAAD0AAAEBF-pBF9lAABKAAHYAAHWBGDhBGCnAAD0AAACBGHpBGGlAABKAAHYAAHWBGQbBGPpBGMhAAFqBGOtAADGAABQAAGCAAAABHRhBGqFBGVHAACiBGfDBGeZBGZnAAC-BGbtAAFCBGdrAAGEAAC2AAEEBGpZBGofBGnXBGkbAABMBGmrAAF8AACyAAIEAACmAAEEBHADBG_ZBG0HBGvnAAC-BGxtAABQBGzfAAEeAAFsBG6bBG3fAAB8BG5nAAC-AAFsBG-dBG9rAAGEAACyAACuAAEEBHKHBHJbBHEpAAESBHIZBHHfAAB8AAFuAAEEAAFeBHQbBHPZBHOfAAB8AACmAAEEAAFeBIhZBICDBHZFBHWbAAAABHYpAAGCAAFqBHtbBHsnBHdHAAEUBHnpBHgfAAB8BHmVBHjXAABMBHllAABKAAFwAAC4BHrVBHqfAAB8AAAeAAC4AAHOBH5HBH4dBH3nBH2VBHzXAAA4BH1lAAAOAAFwAAC4AAHOAACuBIBdBIApBH_rBH-fAACGAAFKAACyAAFqAACuBIUHBIFFAACiBITbBISpBIJfAAB8BIRnBIQVBINXAABMBIPlAABKAAFwAAC4AAFsAAHWAAFeBIYbBIXfAAB8AACmBIgFBIfdBIepBIdlAABKAAHYAAFqAACuAAFeAAEEBJUHBJTDBImFAACiBJEZBIzbBIqnAAEUBIypBItfAAB8BIxTBIwhAAFqAAHOAAFsAAGOBJDTBI4hBI3nAAD0AAGQBJCnBJBrBJApBI9fAACGBI_tAABQAAGKAAFIAACYAAGQAADeBJSTBJNhBJMbBJJnAAEUBJLpAAFqAAGOAAGUBJRbBJQnAAEUAAHOAAGUAAEEAAB-BKkDBKDZBJiFBJZfAADgBJhTBJgnBJdhAAD0BJftAAFCAAE4AAGSAACgBJ2bBJlfAAB8BJ1TBJqhBJppAAFqAAAeBJ0pBJtXAABMBJzjBJynBJxlAABKAAGeAAGSAABwAAAeAACgBKCTBJ7hBJ6nAAD0AAGQBKBrBKApBJ_tAADGAACIAAFIAACYAADeBKjTBKUhBKTfBKIbAAB8BKSFBKRVBKMnAAD4BKQdBKPrAAH4AAA2AAAyAAHeAAGUAAG2BKirBKbFBKafBKZnAAD4AAHOAAG2BKhbBKgpBKffAAB8AAG2AAFIAAGUAAA2AAEEAAB-BSRJBMyHBKpBAABcBMFbBLQFBK3DBKuZAAAABK2pBKxnAAACBKzTAAF0BK1hAAHaAAD0AAAsBK5TAAF0BLDhBK8pAAHaBLCdBLBZBLAfAAFKAACeAAAsAAAuBLPpBLOZBLNdBLMVBLJlAAAKBLLXAAAGAAFwAAG6AAG-AABEAAEQBLihBLZTBLWZBLVDAAEgAACCBLYpAAFqAAAsBLhDBLgZBLdnAAHiBLfpAAHmAAEiAAHQAACCBMEDBLxZBLmTAAEgBLwdBLvnBLuVBLrXAAA4BLtlAAAOAAFwAAGsAAF4AAGyBMDTBMCrBMBpBMAdBL3XAACQBL5fAAFQBL_jBL-VBL9tAACOAAF6AAFcAAFaAAAyAAAsAAA2AAHQAACCBMTDBMSZBMLhBMKnAAHiAAA6BMNTAAEgBMRFBMQpAAGCAAFqAADeAAAmBMxTBMehBMdFBMYpAAHaBMcZBMbnAAD0AAA6AAAmAACCBMwFBMvrBMupBMtVBMsdBMlXAAAGBMnfAAAeBMrjBMqtAACOAAEqAAFgAAAoAAEsAAEQAAAqAACCAACABP-DBORFBNkZBNBBBM4bAAAABM6pAAGCBNAnBM9hAAC-BM_TAABEAAFqAAA6BNDbAAAABNbTBNIhBNHnAAD0AAA6BNanBNLpAAAEBNNXAACQBNZdBNYrBNRfAAFQBNXVBNWjBNVtAACOAAE4AAE0AAEoAAAqAAAoAAA6BNhhBNgfBNfrAAD8AAAqAABWBNjpAAGCAAFqBOQbBNvBBNonAAACBNupBNrhAAFIBNtTAADeAAD0AAAsBOHTBN0hBNzpAAFqAAAsBN2nAAACBOGdBN5XAACQBOFrBN8fAAFQBOEVBODjBOCpBOBtAACOAAE4AAAsAAE0AAFcAAA2AAAyBONhBOMfBOLrAAD8AAA2AABsBOPnAAACAAD0AAAmBO1BBOmZBOVfAADkBOlbBOknBOZTAABEBObhAAC-BOjdBOiVBOfXAADiBOhlAAHsAAFwAAIGAAHqAAEwAAFKBO0bBOzfBOqnAAD-BOydBOxrBOuTAAFQBOwhAAD8AAD0AAA2AAAyAAFoAAAmBPdTBPChBO_bBO6fAAFQBO-dBO9pAAFqAAAeAAHqBPBfAAFQAAFKBPYbBPFXAACQBPXdBPWrBPJfAAFQBPVZBPUjBPTnBPSVBPRpBPQtAACOAAE4AAAeAAFkAAEwAAE0AAFoAAG0AAE6BPcrBPbXAACQAAAWAAAqBP9ZBP8bBPphBPodBPnfBPkrAAD8BPmtAAFUAAIiAACgAAGyBP7dBP6VBP5nBP4XBP3rBP2fBP1jBP0lBPztAAFWAAE4AAGeAAGuAACgAAG0AAGYAAF4AAGsAAGyAADeAAHQBRsbBRrFBQuBBQjZBQETAACKBQWdBQLhBQIrAAGIBQKtAAFUAADYBQRXBQOVAAH0BQQjAAIIAAFYBQVVBQUlAAH-AAFwAAIMBQahBQZtAAFUAADUBQiXBQhrBQeVAAH2BQgjAAIKAAFYAAH4AAFABQtXBQsdBQnTAACQBQrrBQqVAAH0AAHeAAA2AAAyAAA4BRKTBQ7hBQyXAACQBQ6ZBQ5dBQ2rAAH4BQ4tAACOAADYAAFAAAA4BRHZBQ-XAACQBRGjBRFdBRErBRDtAACOAAE4AAHAAAFAAADOBRJXAACQAAA4BRqZBRXhBRWdBRVVBRUfBRRrAAD8BRTtAAFUAADYAACgAAG6AAG-BRpdBRoVBRnpBRmXBRlrBRkfBRjjBRilBRhtAAFWAAE4AAGeAAG4AACgAAHAAAGYAAEQAAG6AAG-AABEAACCBSQFBRxTBRwXAACQAAA0BSPBBSOZBR7hBR6dBR5rBR4fAAD8AABiAAAqAAAoBSNdBSMXBSLrBSKVBSJnBSIjBSHtBSGfBSFlAAFWAAIAAABiAAH6AAH8AAA6AAEsAAAqAAA0AAAoAAAmAACAAACCBVrbBT6HBTVZBSwFBStBBSYTAACKBSghBSbDAAAABSdpAAFIBSfrAAGIAAAwBSspBSjDAAAABSrdBSqVBSnlAAAKBSpXAAAGAAFwAAC4AAC6AAEaBSvDAAAAAAB-BTUBBS5TBS2hBS1DAABEAACCBS4DAABEAACCBTFhBTEDBS9nAAC-BS_tAABQBTDdBTCrAAGEAAC2AAC0AACCBTTDBTSnBTRdBTQVBTLXAAA4BTNfAAEeBTPlAAAOAAFwAAC4AAC6AAHOAACCAAAkBT5TBTghBTdBBTaFAADeBTcpAAFqAAAsBTfpAAFqAAAsBTwBBTvpBTkFAADeBTurBTtnBTofAABWBTsVBTrDAAImAACCAAHeAAHOAAA2AAAsBT4FBT3DBT2pBT1nAAACAAHOAAAsAAB-AAAkAAEEBVYBBUjFBUgZBT_DAAAABUBTAACKBULhBUEpAAFIBUKdBUJfBUIrAAGIAAAwAACSAAAuBUfpBUedBUdVBUcnBUbXBUajBUZrBUYfBUXlBUWtAAFWAAICAAHYAACmAAC8AAFSAAIEAAHOAAC4AAC6AAEaBUiTAADeAAEEBVXDBVIZBUxhBUoTAABEBUqnAAC-BUwfBUvdBUurAAGEAAC2AAC0AACkBUzTAABEBVHnBVGpBVFXBVEVBVDdBVCrBVBfBVAjBU_lBU-tAAFWAAHwAAHyAAFSAACkAAC8AAC6AAC4AAHuAAEaAAHOBVWTBVRhBVMnAAC-BVQdBVPrAAH4AAA2AAAyBVVpBVUnAAImAAHOAAAsAAEEAACCBVqDBVpFBVcZAAAABVoTBVhhBVgpAAFqAAAsBVnpBVmrBVlnAAACAAHOAAA2AAAsAAEEAAAkAAB-BW3TBWSHBWDBBWCZBV5hBVyDAABEBV4FBV1pAAEYBV3nAAD0AAA6AACCBV7DAABEBWBrBWAFBV_pAAEYAAEaAACCAAAqAAAmBWJhBWIZBWHnAAD0AAA6AAAmBWRFBWQDBWPZBWOpAAGCAAEaAAAmAAB-AAAkBWwFBWhDBWgZBWXBAABEBWbhBWanAAD0AAA6BWfrBWepAAGCAAEaAAAqAAAmBWvBBWuZBWrhBWmpAAEYBWqdBWprAAH4AAAqAAAoBWtpAAEYAAEaAAAmAAB-BW2DBW1BBW0ZAABEAAAmAAAkAACCAABGCEyPBwhLBjONBbjJBYKbBW_TAABGBXlHBXIFBXDDAACCBXFBAAAkBXHZAAAmAABEBXYDBXLBAAB-BXNZAAAmBXRhBXQpAAEaAAEYBXXpBXUdAAAoBXWrAAAqAAH4AAEYBXaZAAAmBXkBBXhhBXerAAAqBXgpAAEaAAGCBXjnAAA6AAD0AABEBX1BBXwhBXpFAAAkBXrDAAB-BXtZAAAmBXvpAAEaAAGCBXyZAAAmBX0nAAA6AAD0BX3ZAAAmBYBhBYADBX7rAAAqBX9FAACCBX_pAAEaAAEYAABEBYJDBYEFAACCBYIpBYHnAAA6AAD0AAEYAABEBZ8HBYfBBYODAAB-BYQFAAAkBYeZBYTTAAEEBYbhBYWpAAAsBYYrAAA2BYanAAHOAAACBYdpAAAsAAFqAAAABZVFBYiDAACCBYyZBYlTAAEEBYrhBYopAAAsBYqnAAHOAAImBYxnBYudAAAyBYwrAAA2AAH4AAC-BZKhBZJTBY2nAAHOBY4pAAEaBY6XAAHuBY8VAAC4BY-dAAC6BZArAAC8BZCfAACkBZEjAAFSBZGlAAHyBZItAAHwAAFWAABEBZUTBZTnBZOfAACkBZQdAAC0BZSrAAC2AAGEAAC-AABEBZZZBZYTAAEEAADeBZ7DBZ6TBZxhBZepAAEaBZgdAAC6BZiVAAC4BZknAAHOBZmXAAIEBZojAAFSBZqrAAC8BZsfAACmBZulAAHYBZwtAAICAAFWBZ5pBZ0dAAAuBZ2fAACSBZ4rAAAwAAGIAAFIAACKAAAABaiZBZ_TAAEEBaZhBaKBBaDFAAAkBaFDAAB-BaHpAAAsBaJnAAHOAAACBaMpAAAsBaYFBaPrAAA2BaRnAAHOBaXfBaUVAAHeBaWDAACCAAImAABWAADeBadBBacpAAAsAAFqBahFBagpAAAsAAFqAADeBbIFBalBAAAkBbBTBa2hBapDAACCBarnAAHOBatdAAC6BavVAAC4Ba1XBa0fBazlAAFwAAAOAAEeAAA4Ba4DAACCBbAnBa_tBa8dAAC0Ba-rAAC2AAGEAABQAAC-BbFhBbEDAACCAABEBbHDAACCAABEBbMBBbLDAAB-AAAABbiTBbbhBbQpAAEaBbaDBbTdAAC6BbVVAAC4BbZlBbYXAAFwAAAGAAAKAAAABbhDBbgpBbfrAAAwAAGIAAFIAAAAAACKBhDHBd4DBcLbBboFAACCBcITBbrBAACABbtZAAAmBcBhBbwdAAAoBbyXAAA0Bb0rAAAqBb2VAAEsBb4nAAA6Bb6jAAH8Bb8tAAH6Bb-fAABiBcAlAAIAAAFWBcDdAAAoBcFrAAAqBcHfAABiAAD8BcKXAAA0AACQBcNFAACCBdLBBcwTBcRZAABEBclhBcUdAAG-BcWVAAG6BcYpAAEQBcaXAAGYBccrAAHABcefAACgBcgjAAG4BcilAAGeBcktAAE4AAFWBcndAAG-BcpVAAG6BcrfAACgBcvrBcutAADYAAFUAAD8BdAhBc1ZBc0XAAA4AACQBc_XBc4jAADOBc6dAAFABc8rAAHABc-tAAE4AACOAACQBdKXBdDZAAA4BdFdAAFABdJrBdItAADYAACOAAH4AACQBdXZBdOXAAA4BdQdAAAyBdWTBdTrAAA2BdVVAAHeAAH0AACQBd3TBdmdBdjhBdcXAAFABderAAH4BdiVBdhjAAFYAAIKAAH2BdltAADUAAFUBdyhBdtXBdqVAAIMBdslAAFwAAH-BdxVBdwjAAFYAAIIAAH0Bd2rBd1tAADYAAFUAAGIAACKBfmFBfDBBecTBd9ZAAHQBd_bAADeBeThBeCdAAGyBeEVAAGsBeGnAAF4BeIXAAGYBeKrAAG0BeMfAACgBeOjAAGuBeQlAAGeBeStAAE4AAFWBeVdAAGyBeXfAACgBebrBeatAAIiAAFUAAD8Be4hBejbBegrAAAqBeiXAAAWAACQBe3XBemdAAE6BeorAAG0Be2fBerZAAFoBetjAAE0BevnAAEwBexVAAFkBezpAAAeBe1tAAE4AACOAAFQAACQBe8bBe7fAAFKAAFQBfCfBe_dAAHqBfBpAAAeAAFqAAFQBfTZBfGbAAAmBfIfAAFoBfSnBfLdAAAyBfNrAAA2BfRTBfQhAAD0AAD8AAFQAAD-BflfBfWbAAFKBfYnAAEwBfkTBfjhBfcdAAHqBfeVAAIGBfiXBfhlAAFwAAHsAADiAAC-AABEAADkBgUZBfpbAAAmBgLBBf0TBfvhBfunAAD0AAACBfxfAABsBfzrAAA2AAD8BgIhBgHnBf4dAAAyBgGXBf7rAAA2BgFfBf-VAAFcBgAjAAE0BgCpAAAsBgEtAAE4AACOAAFQAACQAAACBgKpAAAsAAFqBgTnBgOpAAAsBgShBgRTAAD0AADeAAFIAAACBg4BBg3bBggTBgbhBgapAAFqAAGCBgdfAABWBgfrAAAqAAD8Bg0hBgjnAAA6BgzpBgyXBgndAAAoBgprAAAqBgxfBgsVAAEoBgujAAE0BgwtAAE4AACOAAFQAACQAAAEBg2nAAA6AAD0AAAABhCbBhBpBg8nAAA6BhAhBg_TAAFqAABEAAC-AAGCAAAABjNBBhybBhlDBhITAACABhchBhLFAACCBhNrAAAqBhPpAAEQBhRVAAEsBhTdAAAoBhbXBhafBhXjAAFgBhZtAAEqAACOAAAeAAAGBheFAACCBhkpBhhZAAAmBhjnAAA6AAD0AAHaBhnZAAAmBhvhBhuTBhrFAADeBhtpAAFqAAGCAAEgBhxnAAA6AAHiBioFBiXhBh2DAACCBiKZBh5TAAHQBh7rAAA2Bh9pAAAsBh_dAAAyBiJXBiIfBiDjAAFaBiFVAAFcBiHtAAF6AACOAAFQAACQBiWTBiNdAAGyBiPnAAF4BiRVAAGsBiVXBiUlAAFwAAAOAAA4AAEgBihTBiaDAACCBicZAAHQBignBifpAAEiAAHmAAHiBilZBikpAAAsAAFqBinDAACCAAEgBjCDBjBTBi4hBitpAAEQBivZAABEBixdAAG-BizVAAG6Bi3lBi2XAAFwAAAGAAAKBjApBi7dAAAuBi9ZAAAsBi_fAACeAAFKAAHaAAF0BjMZBjFpAAAsBjLnBjKTBjJhAAD0AAHaAAF0AAACAAAAAABcBqYJBlTBBkiHBjTDAAB-Bj1ZBjWTAAEEBjmhBjZrAAA2BjhFBjcbAAGUBjepAAFIBjgfAAG2AAB8BjjfAAG2BjlnAAHOAAD4BjofAAG2Bj0bBjrFAAGUBjtVAAHeBjznBjwdAAAyBjyrAAA2AAH4AAD4AAB8BkXFBkEbBj5TAADeBkBhBj8rAACYBj-pAAFIBkAtAACIAADGBkDnAAGQAAD0BkWfBkHTAACgBkThBkKpAAAeBkSXBkNjAABwBkPnAAGSBkRlAAGeAABKAABMBkVpAAAeAAFqAAB8BkhfBkaTAACgBkcnAAGSBkghBkftAAE4AAFCAAD0AADgBkkDAAB-BlSFBk1ZBkoTAAEEBkuhBkrbAAGUBktnAAHOAAEUBkwbAAGUBk0nBkzpAAGOAAFqAAEUBlHbBk4TAADeBlEhBk7nAAGQBk9rAACYBk_pAAFIBlDfBlCtAAGKAABQAACGBlGnAAGQAAD0BlRnBlKpAAGOBlQfBlNTAAFsBlPhAAHOAAFqAAB8AAEUAACiBnlTBmmhBlXZAAEEBl3DBlmHBljbBlcFAAFeBledAACuBlgpAAFqBlilAAHYAABKBllfAACmAAB8Bl2FBlpbAAFeBlrpAAHWBl1fBlunAAFsBlwVAAC4Bl0XBlzlAAFwAABKAABMAAB8AACiBmhFBmObBmDHBl8dAACuBl-pAAFqBmArAACyBmCfAAFKAACGBmFdAACuBmHnAAHOBmJVAAC4BmNXBmMlAAFwAAAOAAA4BmQnAAHOBmgHBmXpBmUVAAC4BmWfAAAeAAB8BmffBmaVAAC4BmeXBmdlAAFwAABKAABMAAB8AAEUBmlbBmkpAAFqAAGCAAAABnOFBm5DBmwHBmrbAAFeBmtZAAEEBmvfAACmAAB8BmybAAFeBm4pBm1ZAAEEBm3fAAFuAAB8AAESBm7ZAAEEBnHHBnCbBm_dAACuBnBrAACyAAGEBnGfBnFnAAFsAAC-AAB8BnNnBnMtBnLfAAFsAAEeAABQAAC-BnkHBnbDBnSZAAEEBnUfAACmBnWXAAIEBnabBnZrAACyAAF8AABMBndZAAEEBnjnBnitBnhrAAC2AAGEAAFCAAC-AACiBpdHBosFBoHDBnyZBnrbAAAABntpAAGCBnxhBnwtAABQAADGAAFqBn8bBn5hBn2pAAHWBn4lAAHYAABKBn7nAAACAAD0BoChBn_pAAHWBoBlAAHYAABKBoGpBoFnAAAEAAD0AAFqBorZBoahBoRbBoMrAAA2BoOpAAHMBoQtAACIAADGBoTrAAA2BoVpAAHMBoZfBoYnAAHOAAImAAB8BoibBodVAAHeBofdAAAyBohrAAA2AAH4BoqpBopnBomdAAAyBoorAAA2AAH4AAC-AAFqAABEBpAhBo5DBoyZBoxXAAA4AACUBo4pBo3XBo2fAAHSAAGmAACUAAEYBo_ZBo8nAAHOBo-pAAHMAAAEAABEBpSDBpFZBpEXAAA4AACUBpRpBpQbBpPXBpOnBpLdAAC0BpNrAAC2AAH4AAD0AACUAACKAAEYBpcZBpbnBpWrAAA2BpabBpZdAAAyAAH4AADeAAC-AABEBqXFBqIZBp3hBp2bBpjDAAAABplrAAA2BpnpAAHMBp1fBpqVAAHeBpsdAAAyBp0XBpvjAAFSBpzlBpytAAHUAADGAABKAADEAACGAABeBqHbBp6DAAAABqGXBqFfBp-VAAFcBqElBqBdAAAyBqDrAAA2AAH4AAGeAACgAAGYAABeBqOhBqNDBqMpAAHWAAIuAABEBqWDBqVpBqUbBqTnAAACAAD0AABeAAESAABEAACiBuoHBspDBruTBq9BBqeZAABEBquhBqrbBqiFAADeBqkdAADWBqmVAAG6BqoXAAGYBqqpAAFqAADEBqtXAAGYAABMBq6bBqxFAADeBqzdAADWBq1fAABWBq5pBq4rAADaAAD8AACGBq8XAAGYAABMBrtFBrWbBrBZAAAABrLpBrErAADMBrGdAADIBrIfAAAeBrKhAAFqAAD8BrVlBrOdAADIBrQrAADMBrSXAAAWBrUfAAFKAACGAABKBrkpBrZZAAGCBrbrAAIOBrjhBriXBrfdAAFABrhfAAAeAAB8AABMAAEWBrshBrrXBroZAAA4BrqlAAFwAABKAABMAAEaAAAkBsQhBsFBBsEXBrzZAAA4BsDpBr2FAAFIBr4jAADOBr6dAAFABr8rAAHABsCfBr_nAAC-BsBtAAE4AACOAAFQAAISAACQBsPFBsObBsJZAAAABsNpBsMXAAAWAACQAAISAABGAAAkBsaFBsZbBsUZAAAABsYpBsXXAAAWAACQAAEaAABGBsoBBsnXBseZAAA4BsmpBshdAAFABslrBsktAADYAACOAAH4AAEaAACQAAAkBtzFBtObBs5BBsuTAADeBs0hBsxpAAFIBsztAACIAADGBs4pBs3fAAAeAAFQAAEaBtJZBs8fAAFKBtIpBs_VAAHeBtHTBtChAAFqBtGnBtFrAAA2AAD8AAC-AAFQAACGBtNpBtMfAAAeAADkAADmBtyTBtdBBtWhBtTpAAFIBtVXAAGYAABMBtcpBtZZAAEYBtbfAAAeAAB8AAEaBtnhBtiZBthnAAD0AAEcBtmfBtlpAAAeAADmAAB8BttZBtsfBtrpAAAeAAEaAAB8BtxpBtwfAAAeAAB8AADmAABGBunBBuKTBuDZBt8hBt5fAABsBt7nAAD0AAD4Bt-fAABsBuCnBuBrAAA2AAD8AAD4BuHhBuGfAACgAADgBuJfAACgAADgBumZBubhBuafBuZXBuQVAAFcBuWnBuTdAAAyBuVtAAE4AACOBuYtAAE4AAFMAACQAAFQBulpBukbBujnBugdAAAyBuirAAA2AAH4AAFOAABGAAEaAAFEAAAkBwgBBwfFBvWDBvFTBuubAADeBu-hBuxZAABEBuzpAAFIBu1dAAG-Bu3VAAG6Bu9XBu8fBu7lAAFwAABKAAB8AABMBvEpBvBZAABEBvDrAAIOAAEWAAEaBvNhBvIpAAFIBvMbBvLZAAAAAAISAABGBvVpBvUbBvRZAAAABvTnAAACAAD0AABGAAEaBwAZBvlTBvghBvbbAACKBvdpAAEYBvfnAAD0AAEUBvibAACKBvkpAAEYAAEaBvzhBvyfBvxXBvwbBvrrAAA2BvtdAAAyBvvtAAGKAACOAABGAACQAAFQBv_fBv-XBv9bBv4dAAAyBv6VAAFcBv8rAAA2AAH4AABGAACQAAFQBweTBwNhBwEbAADeBwGpAAFIBwMfBwLXBwKlAAFwAABKAAA4AAB8BwdpBwQbAADeBwcnBwbtBwafBwVdAAC0BwZXBwYrAAC2AAEWAAA4AAB8AABQAAEUAAEaAAEgAACiAABcB9vNB3qJBzDTBwmbAABGBxyFBxJHBwqBAAAkBxCZBwtDAAFEBw5hBwwdAABIBwypAAEaBw0VAAC4Bw2XAAHuBw4nAAD0AAECBw7dAABIBw9VAAC4Bw_XAAHuBxBrAABUAAEMBxGhBxFXAAHuAAHgBxIfAACkAADcBxXZBxMBAAAkBxUhBxPpAAEaBxRdAABIBxTDAAFEAABgBxWDAAFEAABgBxphBxaBAAAkBxoDBxdpAAEaBxfVAAC4BxhdAAC6BxjnAAFOBxnXBxmlAAFwAAGMAAECAABgBxrBAAAkBxxDBxwpBxvnAAAEAAFyAAHkAABgByyHBx9BBx6ZBx3DAABEBx5fAABsAAIUBx8fAACgAADcByXZByQhByLDByCdAABIByEpAAEaByGnAAD0ByIVAAC4ByKXAAA4AAECByNpAAEaByPnAAD0AAACByUDByTpAAISAAFIByWpAAISAAFIByxDByohBybdAAC6BydVAAC4BynXBymfByhpAACSByjnAAE-ByllAAFwAAGMAADcAAHgBywtByvpBysdAAAuByufAACSAADcAAFIAADoAAAABzCZBzBDBy8hBy3pAAEaBy5dAABIBy7nAAD0AAFGBy-BAABEBzApAAISAAFIAABgAADsB1LBB0oHBzHFAAAkB0HhBzkDBzTZBzMrAAA-BzOtAABQBzQdAAA8BzSnAAC-AAEIBzXbBzWfAAAgAADcBzjXBzajAABwBzifBzdpAAAiBzfnAAC-BzhtAAE4AADoAADcAAHgBz4bBznrAAAqBzpVAAEsBzrpAAEaBzttAAEuBz3ZBzwjAAFSBzydAAAoBz2nBz1lAAGeAAIyAAAEAADoBz6pAAEaB0GZBz9jAAFSB0FnB0EfB0BrAAB0B0DtAAE4AAI2AAIUAAACAAAAB0ZbB0KfAAAgB0YZB0RDB0OdAAAoB0QrAAAqAAH4B0TVAAEsB0VdAAAoB0XrAAAqAAH4AADcB0jDB0eZB0dpAADmAAFqB0ifB0hpAAAiAAFqAADcB0npB0mfAAAiAAIUAAFqB0qFAAAkB0-bB09DB00hB0vrAAAqB0xpAAEaB0znAAC-AAHoB06ZB03dAAAoB05rAAAqAAH4B08nAAEcAAD0AABgB1KDB1JZB1CpAADmB1IhB1FrAAA-B1HnAAC-AAFGAAFqAADsAABgB23HB2GFB1xDB1YbB1RZAAAAB1VhB1UtAACIAADoB1XXAAAWAAHgB1khB1bpAAEaB1hZB1etAABQB1gnAAFOAAEIB1jtAAHwAADoB1oZB1npAAGCAAFqB1wXB1vpB1sdAAAuB1unAAAEAAD0AAFqAAHgB15hB12bB11XAAAWAACaB14tAAHwAAIqB19bB18XAAAWAACaB2FXB2EtB2BdAAE6B2DrAAIiAAH4AAG8AACaB22bB2fhB2cZB2VDB2MrAAAqB2OdAAAoB2QtAABQB2SfAAEeB2UpAAEaAAIwB2XrAAAqB2ZpAAEaB2bdAAAoAAIwB2epAAEaAAEYB2tDB2mZB2jdAAAoB2lrAAAqAAH4B2spB2pdAAAoB2rrAAAqAAH4AAEYB21ZB20pB2xdAAAoB2zrAAAqAAH4AAFIAABEAADeB3ZbB3IhB3HZB3GDB29FAAAAB2_pAAEaB3BrAAAqB3DVAAEsB3FdAAAoAAIwAABgAADqB3YZB3XDB3MFAAAAB3WpB3VXB3QVAAEsB3SdAAAoB3UrAAAqAAH4AAGYAAFIAABgAADqB3pFB3oDB3jhB3iZB3fpAAEaB3hnAAFOAAIsAADqB3nZB3mpAAGCAAFqAADqAABgAADeB74HB5fFB4yBB4PTB4AhB3xbAADeB39ZB30XAAGYB32pAAEYB34tAADyB36fAABsB38nAAD0AAEIB3_XAAGYAAHgB4KZB4DbAACKB4FfAABsB4HXAAGYB4JtAADyAAFUB4MbAADeB4OfAACgAADcB4dhB4cXB4TbAAAWB4bfB4WpAAAeB4YtAAE4B4adAAE6AACOAAFQAACQB4xZB4ibB4hXAAAWAACQB4wXB4vfB4mdAAE6B4oDAAA4B4utB4rVAAFkB4tpAAAeAAFqAACOAAFQAACQAAEEB5eDB5HZB42bAAAAB44fAAEeB46XAAA4B5GTB5DhB4-pAAGCB5AtAABQB5CnAAD0AAEIB5FtAABQAAFUAACQB5dfB5KbAAFKB5ahB5ZXB5OdAAE6B5QVAAFkB5SnAAE-B5YtB5XTB5WlAAFwAAGMAAEEAADoAAHgB5cpAAAeAAHMAADcAAB-B67BB6WTB6BZB52hB5lDAABEB5xbB5oVAAEsB5qfAABWB5sdAAAoB5unAAD0B5wXAAGYAAECB5zXAAGYB51tAADyAAI2B54DAABEB5-bB57fAABWB59rAAAqAAD8B6AfAABsAAIUB6LhB6GbB6FXAAGYAAHgB6KDB6JXAAGYAAHgAAAAB6PbB6OfAABWAADcB6VDB6UtB6TfAACgAADcAADoAAAAB6shB6fDB6eZB6btAABQB6dXAAA4AACQAAEEB6rbB6qXB6pfB6kVAAEoB6mdAAAoB6otAAE4AACOAAFQAACQAAFeB66ZB6xDB6wfAAEeAAFQB65bB64pB61dAAAoB63rAAAqAAH4AAHWAAFeAAEEB73DB7cZB7PbB7IhB7FTB7CnAAD0B7EpAAFqAAGOB7HfAAEeAAFQB7KfAAEeB7OTB7NrAAAqAAD8AAFQB7VhB7UTB7TnAAD0AAGQAADeB7bTB7anB7ZtAABQAAFUAAGQAADeB72bB7thB7sTB7hdAAAoB7jVAAEsB7nnB7mfAAE-AADcB7rXB7qpAAFqAAGOAAECAAEEB71TB70tB7zpB7yrAAAqAAHcAAFIAADoAAEEAAGUAAB-B9uBB9BhB8eFB8RTB7-bAADeB8CZB8BDAABEAABgB8QDB8FpAAFIB8HVAAGsB8JdAAGyB8LnAAC-B8PXB8OlAAFwAAGMAAECAABgB8dDB8cZB8VbAAAAB8XpAAFIB8ZnAAC-B8btAAGGAAEIAAEEAABgB86bB8pTB8oDB8jZAABEB8lpAAFqB8nnAAC-AAHoAABgB85DB84ZB8tnAAC-B83fB8wVAAEsB8ydAAAoB82XB81tAAGGAACOAACMAAFQAAEEAABgB9ADB8_TB8-ZAABEAADsAAF0AABgB9tDB9cTB9RFB9GZAABEB9IbAADeB9QtB9PpB9MdAAAuB9OnAAAEAAHOAAHMAADoB9ZbB9UZAABEB9YpB9XrAAAqAAHcAAHMB9bZAABEAADsB9sZB9nbB9gFAAAAB9mpB9jdAAAoB9lrAAAqAAH4AAHaB9rFB9qpAAGCAAFqAAF0AAEEAABgAABcCC1JCBsHB_pBB_CZB9_TB96bB93FAACKB95DAABEAACCB98DAABEB9-fAABsAAB8B-dDB-GhB-DtAABQB-FnAAC-AAEIB-YbB-JFAAAAB-LfAAEeB-NXAAA4B-XlB-QdAAA8B-SVAAGkB-WpB-VjAAGiAAFYAACGAAFwB-cpB-bfAAEeAAB8AAFqB_BFB-wbB-nhB-irAACYB-ktAACIB-mpAAFIAADGB-tlB-qVAAGkB-sjAAGiAAFYB-vXAAAWAAFwB-8hB-zpAAFIB-7XB-2jAABwB-6fB-5lAAGeAABKAAB8AABMB_ApB-_fAAAeAAB8AAFqAACCB_obB_NFB_GTAADeB_KhB_JpAAFIAAAsB_MfAAFKAADcB_RTB_QfAABWAADcB_nDB_ehB_dXB_WjAABwB_cfB_ZnAAC-B_btAAE4AADoAADcAAHgB_mpB_lXB_kfB_jnAAE-AAD0AADcAAHgAAAsAACCAAAmCA7FCAebB_7DB_uZAAAAB_6pB_xnAAACB_3TB_0dAACuB_2fAAAeAADcB_5fAAAeAADcAAAsCAPTCAIhB__pAAFqCABdAACuCAHZCAErAABUCAGnAAD0AAEiAAAsCAOpCALdAACuCANtAACIAAG8AAEQCAZpCAUhCATfAAAeAAHCCAYZCAXXAAAWAACaAABECAdhCAcfAAFKAACGAAEQCAoDCAnZCAipAAGCCAmnCAlfAAEeAAB8AAA6AAAmCA6TCAvhCAuZCAtnAAD0AAA6AAAmCA5ZCA4pCAzdAABICA3nCA2rAABUAAEmAAA6AAEQAAAmAACACBrDCBaZCBTTCBIhCBBdAABICBDnAAD0CBHpCBGbAAFqAAA6AAEiCBSnCBLfAAEeCBRbCBOdAABICBQrAABUAAF8AAB8AAF4CBXhCBWfAAEeAAGmCBZfAAEeAAGmCBqTCBhhCBgbCBfpAAFqAAAsAAAmCBptCBobCBnpCBmrAACyAAF2AAAsAAAmAADoAAHQAACCCC0FCCNBCCAbCB1ZCByTAACKCB0DAAAAAABgCB_pCB4TAADeCB6hAAFICB-DCB9nAAACAAD0AABgAAAsCCMDCCLZCCEpAAGCCCGTAABECCKhCCJnAAC-AAA6AAFqAAAmAABgCCtTCCihCCdZCCYbCCTpAAFqCCVdAABICCXDAAAAAABgCCcDCCbnAAD0AAA6AABgCChbCCgpAAFqAAAsAAAmCCsDCCrpCCmZAAGCCCqbCCpnAAACAAFyAAAmAAESAABgCCzDCCyZCCxbAAAAAABeAADqAABgAACiCETHCEABCDjTCDSZCDFhCC8DAABECDEFCC_bAACKCDBpAAEYCDDXAAGYAABMAACCCDLbCDIFAACKCDKDAABEAACCCDNDAABECDRFCDQpAAEYAAEaAACCCDahCDZbCDWFAADeCDYpAAFqAAAsAAAmCDibCDhpCDeFAADeCDgfAABWAADcAAAsAAAmCDzhCDyZCDpDCDofAAEeAAFQCDxFCDwbCDttAACICDvpAAFIAADGAABGAACCAAEECD_ZCD-bCD5FCD4fAAFKAAFQCD9DCD8fAAEeAAFQAACCAABGAAEECESFCERDCEKZCEFbAAAACEHpAAGCCEJfAAEeAAB8CEQpCEPbCEOfAAAeAADcAAAmAAAsAAB-AAAkCExBCEwFCEvDCEiZCEZTAABECEfhCEcpAAFICEebAAAAAABGCEhpAAGCAAEaCEohCEnTCEmbAADeAAAmAAEECEupCEtTCEsbAADeAAAmAAEEAAAsAABgAACiAABcCg6HCVvNCNCLCHzJCFmBCE5FAAAkCE7DAAB-CFRZCE-TAAEECFGhCFBpAAAsCFDbAAAmCFFnAAHOAAACCFIfAAG2CFQVCFPdCFMXAAAICFOlAAAQAAFwAADwAAD6CFVfCFUbAAAgAAAACFbhCFabCFZpAAEaAAGCAAAACFlVCFkbCFfTAABGCFjdCFinAAA6AAD0AADwAAAAAAD6CGmFCFpDAACCCGLhCFybCFtTAABGCFvtAACICFxZAAAmAABECGATCF1fAACkCF3ZAAEECF_VCF-dCF7XAAHuCF9rAAH4AABCAADwAAD6CGKZCGDpAAAsCGFtAAHUCGHfAAFoCGJrAAHcAABCAABECGXTCGOfAACkCGQZAAEECGWtCGTbAABGCGVnAAIkAAC-AAGGCGlZCGabAAAmCGknCGdfAAEwCGjVCGidCGhpAAAsAAFqAADwAAD6AAC-AABECHcDCHHhCGyZCGrTAAEECGttAABQCGvpAAAsCGxbAAAmAADeCHATCG1fAACmCG3bAABGCG_VCG-dCG7XAAIECG9jAAFYAAGAAADwAAD6CHGbCHDtAAEuCHFpAAEaAAEYAACKCHTTCHKfAACmCHMbAABGCHSpCHPZAAAsCHRtAAIcAAGKAAFICHbbCHWZAAAmCHapCHZnAAA6AAD0AAEYAADeCHqZCHlhCHgpAAAsCHiTAAEECHkbAAAmAADeCHnTAAEECHpbAAAmAADeCHybCHvhCHuTAABGAABECHxTAABGAABEAAAACLDTCJQBCIvhCIGDCH5bAACACH7ZAABECH9pAAEQCH_XAAGYCIBfAACgCIFVCIEjAAFYAAGAAABOCIWFCIJZAAHQCILbAADeCINXAAGYCIPfAACgCIVVCISlAAGeCIUjAAFYAACsAABOCIiZCIZXAAGYCIbfAABsCIhVCIelAAGeCIgjAAFYAACsAABOCIkXAAGYCIuVCItbCIofAABWCIqlAAGeCIsjAAFYAACsAAAAAABOCIxfAACgCI_ZCI0FAAHQCI2DAABECI-rCI9VCI6XAABmCI8lAAIaAAD2AAD6AABCCJPrCJKbCJDFAADeCJFDAACACJJVCJIlAAIaAAD2AAD6CJOVCJNlAAIaAAD2AAD6AABCCJ0DCJTFAACCCJnbCJihCJXZAAAmCJZfAABiCJhVCJgdCJdXAAA0CJfjAAFYAAGAAADwAAD6CJkfAABiCJmtAAH6AAFUCJthCJsdCJrrAAH4AACYAACWCJzrCJytCJxpAAIcAAFIAAFUAACYCKYhCKLFCKAfCJ5ZAAFoCJ7bAAFKCJ_dCJ-rAAH4AAA-AAA8CKKZCKJVCKIdCKFbAAAmCKHnAAD0AAD-AADwAAD6AADkCKRZCKObAAAmCKQnAAD0AAACCKXbCKWdCKVrAAH4AAA-AAA8AAAACKyFCKhfCKcZAAFoCKgtCKfnAAEwAAC-AAFUCKxrCKwnCKvVCKudCKtlCKobAAAKCKqpAAAMCKsZAAIgAADkAAD2AADwAAD6AAC-AABCCLCrCK7ZCK6nCK3bAAAmCK5pAAAsAAFIAAC-CLBnCLAdCK_pAAEiAAFIAAA8AAC-AAC8CL7bCLSDCLHFAACCCLPhCLKZAAAmCLOdCLNXAAA0AACQAABICLRfAABiAAFQCLUZAAAmCLqhCLpBCLgFCLZtAACICLfdCLeVCLdrAAGIAABSAAC4AABICLodCLnVCLmXCLlrAAE2AABUAACQAAC4AABIAABECL6dCL5rCLyFCLxVCLwlAAAKAAD2AAC4CL4BCL3VCL2nAAA6AAD0AAC4AABEAABUAABICNBdCMmhCMdBCMODCMFZCMCFAACCCMEXAAA4AACQCMNVCMIpAAEQCMMrCMLXAAE2AACQAABUAAC4CMWFCMVVCMUXCMTrAAE2AACyAACQAAC4CMcVCMbrCMaXAAE2AACQAACyAAC4CMlFCMgDAACCCMkfCMjZAAFoAABEAAFQAADeCNArCM_VCMwFCMvpCMsDAACCCMulAAAMAAD2AAFqCM4DCM3pCM0ZAAAsCM2lAAIWAAD2AAFqCM-BCM9pCM8ZAAAsAAAAAAFqAADeAAC4AACyAACuCSSJCQzZCOSBCNPTCNIFAAAkCNKDAABECNMfAABsCNObAABGAAIUCNhhCNSFAAAkCNYDCNVtAABQCNXnAAC-AAEICNebCNbtAAEuCNdrAAEWAABSCNgtAAE4AAI2CNvDCNkfAAEeCNuVCNtdCNoFAAAkCNqXAAA4CNslAAAOAAFwAADwAAD6CNxFAAAkCOBbCN-VCN5dCN2XAAHICN4lAAHKAAFwCN9rCN8fAAAgAADwAAH4COAfAAAgAAD6CORdCOQrCOLVCOKpCOHXAAHGCOJlAAAcAAFwAAFqCOPfCOOpAAAiAAFqAAD6AADMAADICPCDCOnFCOWfAAEeCOYbAAAACOmVCOldCOcpAAGCCOeTAAFECOkhCOhtAABQCOjnAAFOAAEIAAFqAADwAAD6COpfAAEeCPBdCPAVCO1hCOwTCOvrAAH4AABCCO0rCOzbAAEWAADeAABCCO_rCO4XAAA4CO8TCO7pAAISAAFICO-lAAAOAAFwAABCAAD6AADwCPuTCPXhCPSFCPHbAABGCPJfAACkCPRVCPQdCPNlAAHyCPPrAAH4AABCAADwAAD6CPUbAABGCPWnAAD0AAACCPjFCPafAACkCPirCPhlCPgVCPfdAAIeAADwAAD6AAEOAABCCPlbAABGCPtrCPstCPrnCPqpAAISAAFIAAACAAGKAADMCQebCQFhCP8FCPztAACICP7dCP6VCP3lAAAKCP5XAAAWAACaAAG6AAEKCQEdCP_rAAEWCQDVCQCpAAEaAAIOAAG6AAG-CQdVCQMFCQLdCQKlAAAKAAEOAAG-CQcdCQbrCQaXCQZnCQYjCQXfCQWlCQVtAAFWAAG8AAEOAAHCAAG4AAC-AACaAAHAAAG-AAG6CQyFCQnhCQmdCQlVCQktAAHwAAIqAAG6AADWCQxdCQwVCQvrCQulCQtpAAAMAAFqAAEOAADaAAG6AADWAADeCRFBCREfCQ3FAAAkCQ5bAAAgCRDDCQ8nAAE-CRCtCQ_hAAE4CRBTAACgAAD0AADoAAAAAADcCR9DCRUFCRTfCRKnAAE-CRStCRNbAACICRPTAACkCRRhAAHwAAD0AADoAADcCR8fCRxTCRwtCRlhCRabAABGCRkVCRjdCRiXCRfnAAE8CRhrAAH4AAA2AAHgAAAyAAHeCRnnAAE-CRvVCRurCRtdCRspAACSAAFIAAAyAAA2AAHeAADoCR5hCR4dCR3bCR2rAAEWAAA2AACKAAAyCR7nAAE-AAD0AADcCSRTCSGhCSDFCSCfAACkAADcCSFbAABGAAAACSKFCSJfAACkAADcCSQrCSPtCSObAABGAAAAAADoAAA2AABECVIZCT9TCTKBCS3hCSYDAABECSoFCSbbAACKCSdXAAGYCSffAABsCSnVCSmdCSjlAADuCSljAAFYAACsAADwAABOCSqXAAGYCSsfAABsCS2VCS1bCS0dCSxlAADuCSzrAAH4AABCAADwAAIUAABOCS5fAABsCTJrCTIVCS_FCS-lAAIaAAD2CTBDAABECTHdCTEXAABkCTGlAADuAAD2AADwAAD6AABCCTghCTfDCTOnAAD0CTaFCTZdCTSbAAAACTWVCTVrAAH4AAC2CTYXAAA4AABOAAC0CTedCTdrAAH4AAC2AAC0AAB-CT8DCTvFCTkfAAEeCTurCTtlCTobAAAACTsdCTrVAAAOAAD6AADwAAD2AABCCT7nCTyfAAEeCT6rCT5dCT4VCT3lAAAOAAD2AAD6AADwAABCAAHOAAB-CUFDCUChCUBfAAEeAAFQCUEfAAEeAAFQCVHBCUmhCUXFCUWdCUVVCUQbCUNlAAAKCUPXAAAWAACQCUUrCUTXAAE2AACQAACyAAC4AAC6CUlbCUkVCUjdCUiXCUdrAAE2CUhfCUgtAAE4AABSAABCAACQAAC6AAC4AAFeCVGdCUzFCUyVCUxrCUwlCUtbAAAKCUvpAAAMAAFqAAD2AAC8AAC4CVFrCVEVCVDbCVCnCVBXCVAfCU_jCU-lCU9tAAFWAAFUAAD2AAFSAAFQAACQAAHOAAFeAAC4AAC8AAC6AAB-CVuTCVThCVOBCVNfAACgAADcCVSdCVRrAAH4AAA2AAAyCVXBCVWfAACgAADcCVtDCVsrCVrtCVmFCVlVCVebAACICVkpCVjdCVilAAAMAAD2AAAyAAHMAAHeCVqnCVpfAAE-AADcAAHOAADoAAA2AAB-AAEECeNbCYOFCYLpCWeBCV1TAADeCV3hAAFICWbJCWELCV7fAAAeCWDVCWCdCV_lAAAKCWBXAAAGAAFwAADwAAD6CWYZCWHDAAAACWVVCWOdCWLlAAAKCWNXAAAGAAFwCWUrCWRlAAAYCWTfAAAeAADwAAH4CWXfAAAeAAD6CWafAAAeAADcCWdfAAAeAAFQCXCDCWhZAAAACW_LCWyJCWlfAAAeCWnhAAHWCWxVCWwdCWrlAAAKCWtXAAAGCWvTAAFeAAFwAADwAAD6CW0fAAAeCW-TCW3hAAFqCW9rCW8lCW7VAAAYAAD6AAD2AABCAAFQCXBfAAAeAADcCXyLCXlJCXGfAAAeCXShCXRVCXQdCXLlAAAKCXNTAAFqCXPZAAHMAABEAADwAAD6CXkVCXjdCXWlAAAKCXYXAAAGCXiTCXbZAAEECXhrCXgjCXftAACIAAGGAACsAABCAAFwAADwAAD6CXnfAAAeCXxTCXqhAAFqCXwrCXvlCXuVAAAYAAD6AAD2AABCAAFQCYGZCX5hCX2TAAFqCX4fAAAeAAHCCYFJCYCVCYBlCX-dAAAKCYArAAAYAAHAAAEOCYEfAAAeAAD6AAB-CYKJCYJfAAAeAADcAAB-CYNfAAFKAACGCbkBCZLTCYyZCYTfAABWCYZhCYWDAABECYYpAAFqAACGCYbDAABECYxpCYoJCYnVCYmdCYhXAABkCYjlAADuCYlLAAEEAACCAADwAAD6CYwrCYvVCYsXAABmCYulAAIaAAD2AAD6AABCAACGCZILCY1fAABWCZHDCY8hCY5lAAGeCY7pAAFqAABKCY-JAAB-CZGpCZFrCZEVCZDlAAIaAAD2AAD6AABCAACGAADgCZKfAABWAADcCaZJCZ0LCZPDAAB-CZjfCZYhCZTtAAE4CZXpCZWZAAG2AAFCAADGCZgpCZbZAAG2CZftCZenAAGSAAD0AAFCCZiZAAG2AAGCCZzpCZohCZnZAAHMAADgCZyVCZxZCZwdCZtXAAAICZvlAAAQAAFwAADwAADgAAD6AACGCaKZCaJDCZ4tAABQCaInCZ7fAAEeCaHdCaGVCZ_XAAA4CaBlAAAOCaFpCaEhAAC-AAFwAABKAAD6AADwAAEIAACCCaYpCaXfCaWtCaPhAAE4CaVnCaUVCaTDAAE-AACCAAHeAAD0AADoAADcAAAsCbFZCauhCafDCaefAAEeAAFQCatfCaitAAE4CasdCarXCaqpCapVCaorAAE2AABSAAC4AADGAACQAACOAAFQCbEfCaxDAAEeCbDpCbCtCbBVCbAXCa_LCa-dCa9jCa8lCa7rAAFWAAC8AAD2AAFSAAC6AACCAACQAAC4AAFUAAEaAAFQCbjLCbUhCbTpCbSdCbRDCbQVCbPXCbOrAAE2AABUAACQAAC4AAFEAABIAAISCbipCbhdCbgVCbfDCberCbdXCbcnAAE8AAD0AACQAABUAAFEAAC4AABIAAEaAAEECcghCb9TCb0LCbzJCbuDCbrfAACmCbtpAAFqAACGCbwpAAFqCbyZAAEEAAGCAAAkCb6ZCb3pAAFqCb5nAAD0AAEiCb8pAAFqAAAsCcfJCcYLCcHpCcEDCcDfAAHSAAGmCcGZAAHMAABECcPDCcOdCcNfCcMZAAEeAAEYAACGAAAuCcXZCcWdCcVfCcUtAAHUAADGAACGAAAuAABECceZCcdDCccfAAEeAAGmAACCAAHQAAAkCdoLCdnJCdMfCcvTCcmDAACmCcupCcttCcsjCcrnAAFsAAC-AAGuAAGwAAFICdLpCc6DCc5XCc0ZAAA4Cc4dCc3nAAE-AAD0AAGyAACUCdKtCdJVCdIXCdHrCdGjCdFZCdEdCdDlAAFWAAEGAAGyAABEAAGuAAG0AACUAAGsAAGwAAFICdmpCdlTCdkrCdfDCdSXAAIECdeVCddjCdcdCdXZAAEECdblCdanAACoAAF-AAEGAADwAAGAAABOCdjnCdiZAAEEAADgAAC-AABCAAGmAACGAAAkCeMDCd9ZCd8JCdtfAAEeCd7rCd6pCd5nCd4VCd3dCd0XAAA4Cd2lAAAOAAEGAADwAAD6AAF4AACGAABCAAAkCeLJCeKrCeJpCeIfCeHtCeGTCeFnAAE-AAF4AAHQAADoAADcAAAsAAA2AAAkAACCCf7LCfcJCfbfCeoBCeTDAAB-CeVTAACgCefhCecpCeZFAAAeCebZAAG2AAAACeetAAE4AADGCenpCemVCejFAAAeCelZAAG2AAAAAAEsAAFqCfIFCerpAAAeCezDCeuTAACmCeyhCextAAICAADGAAFqCe_TCe-rCe9dCe4hAAH4Ce8VCe7nAAFsAAC-AAEsAAAoAAAqCfHhCfGrCfFdCfEZAAHcAABEAAAoAAAqAAFqCfQhCfPTCfMDAACmCfOZAAEEAAAAAADeCfaTCfTDAACmCfZtCfYrCfXnAAFsAAACAAAqAAGKAADeAAB8Cf6TCfthCfiBCfhfAACgAAB8CfsfCfrFCfmpAAAeCfqdCfprAAH4AAAqAAAoAAAkAAB8CfxBCfwfAACgAAB8Cf5FCf4rCf3pCf2fAAAeAAB8AAEaAAAqAAAkAABGCg5ZCgcBCgBTCgAfAABsAAB8CgbJCgGDCgFfAAEeAAB8CgaFCgPpCgOVCgNdCgMXAAAGAABMAAAoAAEsCgZdCgYrCgXhCgWXCgVVAAE2AAEsAABMAAFqAAAqAAAoAACCAABGCgmDCghFCggfAAEeAAB8CglJCgkfAAEeAAB8AAAkCg4FCg3TCgshCgrnAAD0AAA6Cg2rCg1pCg0nCgzVCgylAAAaAAEOAAEsAAA6AAEQAAAqAACAAACCAAAmCoOBClbLCjMNChhJChADAAB-ChQZChDFAAAkChFpAAAsChHbAAAmChPnChOfChLTAAEEChNhAAHOAAFqAAAeAAACChSFAAAkChgbChfpChWnAAA6ChefChddChaTAABGChchAAEaAAD0AABYAAEeAAGCAAAACibTCh2DChlFAACCChvhChobAACAChqpAAEQChurChtdAAH4AAB2AAB4Ch1pChybAACACh0fAACeAAFKAAHaCiIFCh5ZAAHQCh_hCh-dCh9rAAH4AABaAABYCiHrCiGdCiFnCiEpAAEiAAHmAAHiAABYAABaCiSZCiPhCiMnAAD0CiObAAAmAAACCiRpAAAsAAHaCiapCiZbCiWhAAFqCiYnAAA6AAHiAAAAAAGCCi1hCioDCifFAACCCinbCiipAAEQCimdCilrAAEmAAB4AAB2AAF0Ci0ZCixFCiwdCitrAAF2CivnAAF4AACwAAC6CizbAAAmAAF0AAEgCjLdCjKrCjJVCjAZCi7bAAAmCi_FCi-pAAAsAAFqAAF0CjIDCjDFAACCCjHbCjGnAAA6AAD0AAEkAAEgAAC4AAC8AAC6ClaFCkLJCjgbCjRDAAB-CjTZAAGUCjVnAAGQCjfdCjerCjZhAAGICjdfCjcTAADeAAD0AAEeAABaAABYCjspCjjDAAB-CjnZCjmnAAGOAAEUCjrfCjqnAAGOAAEUAAB8CkKfCjvDAAB-CkJdCkIrCj_hCj0ZAAHcCj-XCj9lCj4TAAFwCj8tCj7nAAHOAAEUAABQAABKAAA4CkHTCkGXCkFlCkEnAAFsAAEUAABKAABMAAFqAAAqAAAoAAB8CkjTCkObAADeCkYhCkRpAAFICkXfCkWdCkVrAAH4AAAqAAAoAAB8CkirCkhpCkeDCkddAAIwAAAoCkgdAAIwAAAoAAEaAAAqClZbCk4hCktDCkopAAFICksfCkrtAAGKAADGAACGCk3ZCkwpAAFICk2fCk1dCk0rAAGIAAAwAAAuAACGAAEgClYpClFDClEVClDdClCrCk_ZAAAAClBnAAACAAD0AAC8AAC6AAC4ClXZClWdClVVClUrClTXClSfClRjClQlClPtAAFWAAFUAAD2AAFSAAFQAACQAAC8AAC4AAC6AAEgAAEaAABGAACiCoNDCmuFCmHZClgTAABECluJCljNAAAkCllbAAAAClnpAAGCCltdClsrClrhAAGEAAFqAAAqAAAoCl4hClxbAAAACl3NCl2dCl1rAAGEAACyAACuAABGCl6bAAAACmGNCmFdCmErCmDVCmCnCmBpAAAEAAFqAAHOAAC4AACyAACuAABGCmZJCmKNAAAkCmYbCmXpCmOnAAACCmWdCmVrCmShAAFICmUTAADeAAD0AAA2AAAyAAAsAAAmCmtTCmkhCmdbAADeCmjNCmidCmhrAAH4AAA2AAAyAAAmCmsrCmrtCmqpCmpnAAAEAAHOAAHMAADoAAA2AAEECoMNCnjZCnAJCmzpAADmCm_nCm2bAAEcCm-fCm5hAAC-Cm9dCm8TAABEAAFqAAB2AAAeAAHoCnCTAABECnOhCnNdCnGrAAGECnMbCnLfCnKnAAC-AAC2AABCAACyAAC6CnidCnhrCngVCnfbCnenCndXCncfCnbjCnalCnZtAAFWAAFUAAD2AAFSAAFQAACQAAHOAAF0AAC4AAC8AAC6CnzJCnybCnnnAAEcCnxdCnwrCnrhAAEWCnvVCnuTAABGAAD0AAHeAAA2AAAyAADsCoLTCn-hCn9bCn4nAAC-Cn8dCn7rAAH4AAA2AAAyAADsCoKrCoJtCoIbCoHpCoGVCoFnAAImAAHOAAHeAAHMAADsAADoAAA2AAEEAACiAABgCrITCpzhCpILCpHJCowNCoVZAAEECojDCoYFAACCCoabAABGCoifCodpAACSCohdCogrAAH4AAB4AAB2AAFKColbAABGCovFCoufCopnAAFsCotdCosrAAH4AABaAABYAAEeAAAACpGFCozZAAEECo_DCo2pAAHWCo4bAAFeCo-fCo9dCo8rAAH4AAAqAAAoAAB8CpFfCpEdCpDrAAH4AABaAABYAAEeAACiAABcCpyDCphNCpgJCpVZCpOFAAFECpQpAAEaCpSbAABGCpUnAAD0AAFGCpXbAABGCpfFCpeVCpddCpcrAAH4AAA2AAAyAAHeAADsAABcCpxFCpqZCplbAAAACppfCponAAD0AAA6AAB8CpwfCpvpCpubAAFqAAAmAAAsAADcAACiAABgCrHJCqkLCqJNCqADCp5FAACCCp7bAABGCp_pCp-fAACSAAFKAAFICqCZAAEECqIrCqHnCqGfAAFsAAEeAAC-AABaCqjFCqSDCqRpCqObAAFeCqQfAAFuAAB8AAESCqirCqffCqWZAAEECqetCqdXCqclCqbnAAFsAAC-AAGeAAA4AABQCqhZAAEEAAEeAAGcAACiCrGDCq7NCqsZCqpFAAFECqrpAAISAAFICq4FCq3rCq2nCq1XCq0fCqzpAAAEAAHkAADcAAHgAAFyAAA2Cq6bAABGAADsCrFFCrEpCq_ZAAGCCrDbCrCnAAACAAFyAAAmAAESAACiAABgAABcCtuJCszLCsANCrjhCraZCrPbAAAmCrZFCrSpAAAsCrYfCrXdCrWrAAHcAADCAADAAABWAADeCriDCrdFAACCCrhbCrgpAAEaAAEYAACKAABECrxZCrmbAAAmCrwFCrvdCruVCrtrCrspAAAsAAFqAADCAAGgAADAAADeCr_DCr0FAACCCr-bCr9VCr8pCr7rCr6nAAA6AAD0AAB6AAEYAAGgAACKAABECsyFCsxbCsiZCsNhCsGpAAHMCsMfCsLdCsKrAAHcAAAwAAAuAACGCshpCsQDAAAACsgVCsfdCseXCsdrCscfCsbjCsalCsZtAAFWAAE4AAGeAAGaAACgAAGcAAGYAAGWAAGgAAESCswDCsnhCsmpAAHWAAIuCsvpCsuVCstrCssnAAACAAD0AAB6AAGgAAESAABEAABeAACiCttDCtKFCtJZCs4bAAAACtINCs9hCs8nAAFOAAIsCtHdCtGVCtFrCtEnCtDpAAAEAAFqAAFyAADCAAGgAADAAABeAADqCtsNCtrZCtqbCtXhCtWdCtVVCtSrAAEWCtUpAAEaAAB4AAGgAAGWCtpdCtoVCtnrCtmXCtlnCtkfCtjjCtilCthtAAFWAAE4AAGeAAGaAACgAAFyAAGYAAGcAAGgAAGWAADeAADqAACiAABgAABc"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 6, 9), (1, 6, 10), (2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model13752
