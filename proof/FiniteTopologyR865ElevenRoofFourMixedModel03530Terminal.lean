module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03530MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1408, 1408, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [40, 80, 528, 544, 1040, 1056], [257], [132], [258], [260], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨263321, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398096, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263772, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49200, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨332, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨3593, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263689, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50848, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨98400, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1680, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨52746, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312842, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345706, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133290, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137737, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219754, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94826, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052842, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9600, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6314, ⟨[(1,7), (4,7), (1,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84586, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393386, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573034, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532650, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86720, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨590016, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨90730, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327786, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198933, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨152064, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨51722, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨150016, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨196757, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨281088, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨459029, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98357, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨458764, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532864, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52000, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨165898, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198149, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4752, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨589973, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1114389, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8976, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2832, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327957, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330245, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560138, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149562, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147600, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨557216, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨103077, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨149776, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107301, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081632, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100005, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨409658, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409872, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101157, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295200, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543802, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278586, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540816, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨164000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨279696, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨201221, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨393600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8762, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065018, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198976, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨459072, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81974, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨264005, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114124, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589990, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨149829, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114218, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2885, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84492, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2569, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12458, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83622, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨86694, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨90636, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1699, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4771, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨540835, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8713, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83648, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨148992, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6528, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82204, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨165424, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨100954, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409925, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84800, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98634, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198668, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨49253, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨149513, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9029, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4805, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1733, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨542208, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58144, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53920, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨133273, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196800, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨198745, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065251, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8995, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198224, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201296, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨199248, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨278819, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278800, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149596, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114432, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133324, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114406, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327974, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90918, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90944, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137820, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2652, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82019, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147653, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨263738, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362044, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327692, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107068, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98604, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨165379, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨168451, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166403, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨166163, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163987, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨590220, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨86924, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83852, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨5001, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1929, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166214, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114201, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081401, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327769, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294969, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨164038, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49449, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨541065, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨165462, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨168534, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨166486, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨82249, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨168496, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨166448, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196774, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨198198, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨201270, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199222, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨557450, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1081354, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147619, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279715, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540869, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279749, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨165658, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨164234, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨296096, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨12492, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295020, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51820, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98387, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨426259, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85193, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328896, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨426310, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85148, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8796, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278620, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065052, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166176, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166501, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨107098, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57866, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557254, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨557203, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨51082, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54154, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨50886, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53958, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨49434, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨138019, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081452, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57964, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58182, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081670, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065285, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52038, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393369, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053193, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179801, ⟨[(0,7), (4,7), (0,8), (3,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295238, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198473, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165673, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨198428, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨197004, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨101548, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330320, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨328853, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨296083, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨297475, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296134, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨297520, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨297573, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨278853, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2851, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198243, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨165477, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨107331, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103107, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨100035, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨101187, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198950, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081619, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393420, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100924, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84774, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149795, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198762, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101578, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52378, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328870, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨263971, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165945, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165996, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330339, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨147849, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297558, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨295187, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330294, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨52393, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Be6RAq3PASmHAGbBAAGJAAD0AEcTACDdAA4DAALLAAAQAANfAADYAAjNAAQFAAAcAASVAAFQAAUhAAFsAAWXAADIAAYZAAFOAAabAADcAAcjAAIUAAelAAFcAAgnAAFkAAipAADaAABwAAlVAAFQAAnjAAIUAA3hAAqFAABYAAsZAAFOAAuXAADIAAwbAADcAAylAAFcAA0nAAFkAA2pAADaAABwAAAmABcFAA7NAAAcAA9hAABYAA_VAAFQABBXAADIABDZAAFOABRLABGfAAFiABIbAADcABKjAAIUABMlAAFcABOnAAFkABQpAADaAABwABTbAADcABVjAAIUABXlAAFcABZnAAFkABbpAADaAABwABeVAAFQABgjAAIUABiZAAFOAB0LABlfAAFiABzhABoNAAFsABqXAADIABsbAADcABulAAFcABwnAAFkABypAADaAABwAABqACCNAB3hAAFsAB5XAADIAB7bAADcAB9lAAFcAB_nAAFkACBpAADaAABwAAACACzDACGLAAAQACyfACdNACKFAAAcACMhAADuACOXAADIACQVAAFQACSZAAFOACUjAAGIACWbAADcACYlAACEACanAAF6ACcpAAF8AABwACfjAAGIAChVAAFQACjZAAFOACxhACmFAABqACoXAADIACqbAADcACslAACEACunAAF6ACwpAAF8AABwAAAuAAAaADXFAC2NAAAcADWhAC5VAAFQAC7jAAHWAC9ZAAFOADLLADAfAAE8ADCXAADIADEbAADcADGlAAE4ADInAAFIADKpAAC8AABwADNXAADIADPbAADcADRlAAE4ADTnAAFIADVpAAC8AABwAAAuADZVAAFQAEJNAD2hADdjAAEIADfZAAFOADhnAABKADtLADkfAAAmADmXAADIADobAADcADqlAAEgADspAAEeAABwADvXAADIADxbAADcADzlAAEgAD1pAAEeAABwAD4ZAAFOAEILAEHfAD8jAACkAD-bAADcAEAXAADIAEClAACcAEEnAACKAEGpAACSAABwAABqAAC4AEbLAEafAENZAAFOAEPjAACkAERbAADcAETXAADIAEVlAACcAEXnAACKAEZpAACSAABwAAFeAAACAFkdAE5LAEgDAAAQAEoNAEjFAAAcAElhAAFsAEnfAAFiAABqAEqfAAFiAEsjAAIUAE0FAEvhAABYAEzVAEyXAAAIAAEUAAEQAE4XAE3VAAAIAAFmAAFqAFNNAE8FAAAcAE-hAAFsAFAjAAIUAFIDAFDfAADYAFHVAFGXAAAIAAFwAADmAFMXAFLVAAAIAAF0AAF4AFPjAAIUAFbfAFSDAADYAFWhAFVFAABYAAACAFaXAFZVAAAIAAEQAAEUAFjhAFeFAABYAFiXAFhVAAAIAADmAAFwAAAmAGKjAFnlAACqAGJXAF2LAFrDAAAQAFtfAACkAFzhAFwFAADyAFyNAACyAAFeAF1VAAAIAADwAGANAF5FAAAcAF7hAACyAF_DAF-fAABsAAAaAAC4AGIfAGDDAABsAGHFAGGhAADyAAAuAAACAAAaAABcAGaVAGXLAGODAAAQAGUNAGRlAAAOAGTXAAAIAABWAGWXAAAIAABWAGZXAAAIAABWAADgAMJDAGeLAAAQAIqfAHhFAGiNAAAcAHEdAG5TAGmVAAGwAGojAAGIAGqJAAG4AGshAABqAGuXAABUAGwbAAGqAGyZAAGyAG0lAACEAG2nAAF6AG4pAAF8AABwAG7JAAG4AG9hAABqAG_jAAGIAHDVAHCXAAAIAAEUAAEQAHGjAAGIAHcTAHZJAHKVAAAoAHMhAABqAHOZAAByAHQbAAB4AHSXAAB6AHUlAACEAHWnAAF6AHYpAAF8AABwAHbhAABqAAAuAHgVAHfXAAAIAABWAADgAIJdAH6TAHlJAAG4AHnVAAGwAHpjAAGIAH5NAHshAADuAHuXAABUAHwbAAGqAHyZAAGyAH0lAACEAH2nAAF6AH4pAAF8AABwAAAKAH8JAAG4AH-jAAGIAIChAIBNAADuAAAKAIIVAIFXAAAIAIHlAAAOAACAAABuAILjAAGIAIlTAIgJAIPVAAAoAIfhAISNAADuAIUZAAByAIWbAAB4AIYXAAB6AIalAACEAIcnAAF6AIepAAF8AABwAABYAIkNAIjhAADuAABYAAAKAIpVAIoXAAAIAABWAADgALMJAJ3dAJYTAJDhAIwNAAAuAIyVAAAoAI0FAADkAI2jAACIAI4XAAB6AI6bAAB4AI8ZAAByAI-lAAEaAJAnAACiAJCpAAEYAABwAJFVAAAoAJHjAACIAJXNAJKFAAAcAJMXAAB6AJObAAB4AJQZAAByAJSlAAEaAJUnAACiAJWpAAEYAABwAAAmAJmhAJbFAADkAJdNAAAuAJfjAACIAJlVAJilAAAOAJkXAAAIAAGmAAHuAJolAAEaAJyXAJrjAACIAJtVAAAIAJxFAJwNAAAcAAAmAABuAJ2FAJ1NAAAcAAAmAACAAKlTAKQNAKNhAJ8jAAEIAJ-VAAAoAKAFAAAcAKCXAAB6AKEbAAB4AKGZAAByAKIlAAEgAKKnAABKAKMpAAEeAABwAKPFAAAcAABYAKSVAAAoAKkFAKjhAKWjAAHWAKYZAAByAKabAAB4AKcXAAB6AKelAAE4AKgnAAFIAKipAAC8AABwAAAmAAD2AK7FAKwhAKpjAAHWAKvVAKsNAAAcAKuXAAAIAABWAADgAK2VAKzXAAAIAK1lAAAOAABcAK6jAK5NAAAcAAAmAADgALFVALENALDhALAlAAAOALCXAAAIAABcAABYAAD2ALLjALKNALJhAAEIAABYAAD2AADgAMEhALpNALQjAAEIALkTALjdALUFAAAcALWVAADeALYXAADsALabAAEqALcZAABIALelAAEgALgnAABKALipAAEeAABwAAAaALoVALnXAAAIAAFwAADmAMDFALsjAAHWAL-TAL9dALwVAAFMALyXAADGAL0bAADQAL2ZAAFKAL4lAAE4AL6nAAFIAL8pAAC8AABwAAAaAMCVAMBXAAAIAAFwAADmAAAKAMINAMHFAAAcAABgAAAmAPlhANUNAMNFAAAcAMPjAAEIAM_TAMmdAMTJAAAuAMVVAADeAMlLAMYfAAAmAMaXAADsAMcbAAEqAMeZAABIAMglAAEgAMinAABKAMkpAAEeAABwAAAAAM6JAMpVAAAoAM5fAMsLAAAmAMuXAAB6AMwbAAB4AMyZAAByAM0lAAEgAM2nAABKAM4pAAEeAABwAADYAM-LAM9fAAAmAADYAAAAANLdANCJAAAuANGfANFLAAAmAAAAANKVANJXAAAIAAFCAAE-ANTfANSVANPlAAAOANRXAAAIAABWAADgAADYAOeFAN5dANYJAADkANuTANbVAAFMANdjAAHWANtLANgfAAE8ANiXAADGANkbAADQANmZAAFKANolAAE4ANqnAAFIANspAAC8AABwAAAAANwjAAHWAN0fANzLAAE8AAAAAN4XAN3VAAAIAAE-AAFCAN7jAAHWAOVTAOQJAN_VAAAoAOPfAOCLAAE8AOEZAAByAOGbAAB4AOIXAAB6AOKlAAE4AOMnAAFIAOOpAAC8AABwAADYAOULAOTfAAE8AADYAAAAAOdfAOcVAOZLAAE8AObXAAAIAABWAADgAADYAPkJAPBdAO2TAOjVAAAoAOljAACIAO1LAOofAAAaAOqXAAB6AOsbAAB4AOuZAAByAOwlAAEaAOynAACiAO0pAAEYAABwAAACAO4jAACIAO8fAO7LAAAaAAACAPAVAO_XAAAIAAFCAAE-APXTAPEVAAAoAPWLAPVfAPIjAACkAPKXAAB6APMbAAB4APOZAAByAPQlAACcAPSnAACKAPUpAACSAABwAADYAAACAPjfAPiLAPfVAPclAAAOAPeXAAAIAABcAPhjAACkAADgAAACAADYAAAKARrJAQ2dAQZTAPqVAAAoAPsjAACIAQIfAPvLAAAaAPxbAAB4APzXAAB6AP_FAP2NAAAcAP4ZAAByAP6lAAEaAP8nAACiAP-pAAEYAABwAQBZAAByAQDlAAEaAQFnAACiAQHpAAEYAABwAQYFAQLNAAAcAQNXAAB6AQPbAAB4AQRZAAByAQTlAAEaAQVnAACiAQXpAAEYAABwAABqAQbjAACIAQtfAQeLAAAaAQoVAQhlAAAOAQjXAAAIAQnFAQmNAAAcAAISAACAAQsFAQrNAAAcAAHsAABuAQ1FAQ0VAQxlAAAOAQzXAAAIAAFCAAE-AABqARUTAQ5VAAAoARTfAROLAQ9jAACkARNFARANAAAcARCXAAB6AREbAAB4ARGZAAByARIlAACcARKnAACKARMpAACSAABwAABYARSFARRNAAAcAAEwAABYAADYARqfARfLARYjAACkAReVARblAAAOARdXAAAIAABWAADgARlVARiXAAAIARklAAAOAABcARpjARolAACqAADwAADgAADYAShfASgLARvjAACkASRTASMdARzVAAAkAR1bAAECAR3XAABoASDFAR6NAAAcAR8ZAAEEAR-lAACcASAnAACKASCpAACSAABwASFZAAEEASHlAACcASJnAACKASLpAACSAABwASQFASPNAAAcAAAuAABYASbVASUlAAAOASWXAAAIASaNASZFAAAcAACAAAEUASfNASeFAAAcAABuAAEQAAAAASlFASkNAAAcAAGSAABqAkGTAYxJAUsdASrlAAEaAStjAACIATxfASwLAAAaATGNASzhAAAuATFFAS2BAAAKAS4DAAFeAS6VAAAoAS8ZAAByAS-bAAB4ATAXAAB6ATCnAACiATEpAAEYAABwAABiATghATJVAAAoATLZAAByATNnAACiATXDATQBAADYATSXAAB6ATUbAAB4ATWpAAEYAABwATfFATapAAEYATcXAAB6ATebAAB4AABwAAACATiXAAB6ATwDATvFATmbAAB4ATonAACiATqpAAEYATsVAAAoATuZAAByAABwAABiAABOAUrDAUWhAT1NAAAuAUHLAT4BAAAAAT6FAAC4AT8VAAAoAT-ZAAByAUAbAAB4AUCXAAB6AUEnAACiAUGpAAEYAABwAUJVAAAoAUVFAUMZAAByAUOnAACiAUQpAAEYAUSXAAB6AUUbAAB4AABwAAGOAUqFAUdBAUaLAAAAAUcNAAAKAAAmAUfVAAAoAUhZAAByAUjbAAB4AUlXAAB6AUnnAACiAUppAAEYAABwAABiAAB-AYoBAXFfAVWDAUxLAAAAAUzjAAFGAU1lAAIYAVFFAU4NAAAKAU6VAAAoAU8ZAAByAU-nAAGuAVApAAH6AVCXAAB6AVEbAAB4AABwAVVhAVINAAGSAVKVAAAoAVMZAAByAVObAAB4AVQXAAB6AVSnAAGuAVUpAAH6AABwAABiAWUhAVtFAVaNAAAKAVcLAABgAVeVAAAoAVgjAABaAViXAAB6AVkbAAB4AVmZAAByAVolAAB8AVqnAAB0AVspAAB2AABwAWBNAVwjAAEIAVyVAAAoAV0LAAAmAV2XAAB6AV4bAAB4AV6ZAAByAV8lAAEgAV-nAABKAWApAAEeAABwAWTLAWEVAAAoAWGjAACkAWIXAAB6AWKbAAB4AWMZAAByAWOlAACcAWQnAACKAWSpAACSAABwAAACAWqLAWXVAAAoAWZjAACkAWnFAWcXAAB6AWebAAB4AWgZAAByAWilAACcAWknAACKAWmpAACSAABwAWplAACcAABiAWsVAAAoAW6FAWvNAAAKAWxZAAByAWzXAAB6AW1bAAB4AW5jAW4lAACqAABOAAIEAXElAW9ZAAByAXDNAXAXAAB6AXCjAACqAADyAAACAAE4AYJhAXeFAXJNAAAKAXLlAAB8AXdDAXOLAAAAAXQVAAAoAXSZAAByAXUXAAB6AXWbAAB4AXYjAABaAXanAAB0AXcpAAB2AABwAACEAXyNAXhlAAEgAXjXAAB6AXxDAXmbAAB4AXoVAAAoAXqZAAByAXsjAAEIAXunAABKAXwpAAEeAABwAACEAX0VAAAoAYCDAX3LAAAAAX5ZAAByAX7XAAB6AX9bAAB4AYBjAYAlAACqAAGOAAIQAYEXAAB6AYIjAYHlAACqAACEAABsAYLVAAAoAYdDAYOLAAAAAYSFAYRNAAAKAAAmAYclAYVZAAByAYbNAYYXAAB6AYajAACqAADyAAAmAAE4AYnFAYgNAAAKAYiXAAB6AYmjAYllAACqAACEAABsAABqAYwlAYrVAAAOAYtjAACqAYvXAAB6AAD4AAFcAfddAcSNAaPhAZgBAY3FAABYAZLDAY6LAAEwAY8VAADeAY-XAADsAZAZAABIAZCbAAEqAZEjAAEIAZGlAAEgAZInAABKAZKpAAEeAABwAZNlAAEgAZffAZQLAAAmAZSVAADeAZUXAADsAZWZAABIAZYbAAEqAZajAAEIAZcnAABKAZepAAEeAABwAACEAZ4fAZjLAAAmAZlVAADeAZnjAAEIAZ3DAZqFAABqAZsXAADsAZubAAEqAZwZAABIAZylAAEgAZ0nAABKAZ2pAAEeAABwAAAAAZ6lAAEgAZ8jAAEIAaODAaNLAaAFAAACAaCVAADeAaEZAABIAaGbAAEqAaIXAADsAaKnAABKAaMpAAEeAABwAAFaAAB-Ab3FAa8BAanfAaUDAADYAaWLAAD2AaYVAAD-AaajAAEyAacXAADEAaebAAD6AagZAAD8AailAAHoAaknAAGCAampAAHEAABwAaplAAHoAa7DAasLAAACAauVAAD-AawXAADEAayZAAD8Aa0bAAD6Aa2jAAEyAa4nAAGCAa6pAAHEAABwAACEAbkfAbRDAbALAAACAbCVAAG0AbEjAAFgAbGXAAHGAbIbAAHAAbKZAAG2AbMlAAHOAbOnAAGsAbQpAAHCAABwAbjLAbUVAAAkAbWXAABoAbYZAAEEAbabAAECAbcjAACkAbelAACcAbgnAACKAbipAACSAABwAAAAAbylAbnVAAAOAbpXAABcAbvDAbsLAAACAbujAACqAAIOAbxjAACqAABsAb2DAb1LAAACAAFaAACEAcRlAb6VAAAOAcCfAb9LAACcAb_XAABcAcBjAACqAADyAcQDAcLBAcGLAAEWAcIXAABcAcKjAACqAADyAcNXAABcAcPjAACqAADyAABqAAE4AeWLAdLfAcWVAAAkAc0BAcZDAADYAcbXAABoAcdjAACkAcfbAAECAcpFAciZAAEEAcklAACcAcmnAACKAcopAACSAABwAczhAcsZAAEEAculAACcAcwnAACKAcypAACSAABwAADyAc2jAACkAdIhAdHFAc6DAABqAc8XAABoAc-bAAECAdAZAAEEAdClAACcAdEnAACKAdGpAACSAABwAAAKAdKXAABoAAEKAeNDAdwBAdPVAADSAdRjAAF-AdhFAdUhAABYAdWXAAHqAdYbAAEOAdaZAADUAdclAAEWAdenAADWAdgpAAEMAABwAdjXAAHqAdvhAdmbAAEOAdoZAADUAdqlAAEWAdsnAADWAdupAAEMAABwAADyAeEhAeDFAd0VAADMAd2XAAIAAd4ZAADOAd6bAAEoAd8jAAFyAd-lAAEmAeAnAAC-AeCpAAEkAABwAAAKAeMlAeHVAAAOAeJXAABcAeLjAACqAAEKAAFYAeVlAeQVAAAOAeSXAABcAeUjAACqAABsAACEAe4lAeZVAAAOAebXAABcAedjAACqAevfAeqhAelBAeiDAADYAekFAABYAAACAepDAeoFAABqAAAKAAAAAeuBAetDAADYAAIEAAEKAe3DAe2BAe1FAe0hAABYAAAmAAIQAAIOAABsAfWfAfRhAfGBAfBjAe-DAADYAfAFAABYAAACAfDDAADYAfFFAABYAAACAfMVAfLDAfKFAABqAAAKAAAAAfQDAfPFAABqAAAKAAAAAfVBAfUDAADYAABOAAFYAfchAfbBAfaFAABYAAGOAAFaAAAmAiLLAgefAf9NAfihAAAmAf6FAf3BAfmDAAACAfoVAAD-AfqXAADEAfsbAAD6AfujAACkAfwZAAD8AfylAACcAf0nAACKAf2pAACSAABwAf5lAACcAAFcAf8lAACcAAE4AgbBAgGDAgDFAgChAABqAAAuAgFlAACcAAGgAgIlAACcAgaFAgZhAgMVAACUAgOZAACMAgQXAACaAgSbAACQAgUjAACkAgWnAACKAgYpAACSAABwAAAuAAGgAgdlAACcAAFcAhsDAhdBAg2FAgjNAAACAg1hAgmVAADSAgoXAAHqAgqZAADUAgsbAAEOAgujAAFyAgwlAAEmAgynAAC-Ag0pAAEkAABwAAAuAhUhAhJNAg6VAADSAg8XAAHqAg-bAAEOAhAjAAEIAhCZAADUAhElAAEgAhGnAABKAhIpAAEeAABwAhLVAADSAhNXAAHqAhPbAAEOAhTjAhSlAACqAAGgAAEcAhclAhXVAAAOAhZXAAHqAhbjAACqAADyAAE4AhnhAhiNAhhlAAEgAAFcAhmFAhllAAEmAAFcAAAKAhrFAhqNAAACAAAuAABYAiKlAh9NAhwhAAEgAh8BAh7FAh0VAAAOAh2XAADEAh4bAAD6Ah6jAACqAABsAABqAADYAiJBAiIFAiBVAAAOAiFXAiEhAACAAAAuAiHjAACqAABsAAFeAADYAACEAjfNAjUBAilhAiQlAAEgAikDAijfAiUFAABqAiWXAAH2AiYbAAHwAiajAAEIAicVAAH0AieZAAHyAignAABKAiipAAEeAABwAAAaAACgAjHFAi6DAi5fAiqVAAD-AisjAAFgAiuXAADEAiwbAAD6AiyZAAD8Ai0lAAHOAi2nAAGsAi4pAAHCAABwAAAaAjGlAi9VAAAOAi_XAADEAjFfAjCbAAD6AjEjAACqAACGAAAaAACgAjTDAjSlAjLVAAAOAjRfAjOXAAHgAjQjAACqAADyAAAaAAE4AAC4AjelAjXhAAEgAjdDAjcFAjbfAAHOAAAaAABYAAAAAAFcAj1DAjuBAjtfAjmFAjlhAABqAAAuAjslAjpXAAHgAjrjAACqAAEcAAGgAAAaAj0FAjzfAjyhAABqAAAuAAAaAAAKAkFfAkEhAkDlAkCBAkBFAj8VAAAOAj-XAACAAkAjAACqAACGAAACAAAAAACgAAAuAAAaAqqdAlVJAkyBAkLlAAEaAkfDAkWFAkPLAAAAAkRNAAAKAkTfAADYAkVhAABYAAAmAkYLAAAAAkafAADYAkehAkdNAAAuAAGOAAE4AkpFAkiNAAAKAkofAklLAAAaAknhAABYAABOAACEAkxfAkwhAktLAAAaAkvNAAAuAAACAAE4AACEAk0lAAEaAlUXAk3jAACIAlHfAlAhAk7LAAAaAk9NAAAuAk_VAAAIAAAiAlGFAlDLAAAaAlFVAAAIAAAiAABiAlTDAlOhAlLNAAAuAlNVAAAIAAAiAlSFAlRVAAAIAAAiAABiAAB-AADIAobBAmwNAlzFAlmDAlbLAAACAldjAAEyAlffAADYAllVAlilAAAOAlkXAAAIAAFwAADmAlolAAHoAlyfAlrLAAD2AlxXAluhAABYAlwVAAAIAAE0AACsAACEAmThAl8LAl3lAAEgAl5DAAEwAl7fAAAmAACEAl-lAAEgAmKDAmHXAmCjAACyAmEVAAAIAmGfAADYAADmAmJfAADYAAHkAmSXAmNjAACyAmRfAmQVAAAIAAE0AAB-AACsAmbLAmalAmXDAAEWAmZfAACcAABqAAE4AmnDAmefAADYAmmXAmhVAAAIAmllAmkjAACqAADmAAE2AAH-AmvXAmulAmrVAAAIAmtjAACqAAF0AAE4AACsAn4LAnHDAm0lAAEWAm-FAm3hAABYAm5jAAF-Am9XAm8VAAAIAAEQAAEUAnGXAnBjAAF-AnFhAnEVAAAIAAAYAABiAAEuAnffAnKlAACcAnWFAnTXAnOjAACkAnQVAAAIAnShAABYAAEQAnVhAABYAAHaAneXAnZjAACkAndhAncVAAAIAAAYAABiAAEuAnvFAnihAABYAnuXAnlVAAAIAntjAnsbAnpZAABkAnrlAACqAACEAAGoAAEQAADoAn3XAn2lAnzVAAAIAn1jAACqAAFmAACEAAEuAoMFAn_DAn8fAADYAn-hAABYAAAmAoBhAABYAoLXAoEVAAAIAoKfAoJlAoIjAACqAAEQAABOAAAmAACsAoaDAoPfAADYAoZXAoSVAAAIAoYhAoXlAoWjAACqAADmAAAYAAAmAAEuAAACAqpXApghAozNAoglAAEgAoqfAojLAAAmAopDAomFAABqAooVAAAIAAAiAAAAAoyDAoxLAouFAAACAowVAAAIAAAiAAFaAACEApRLAo-fAo3lAACcAo9FAo6DAABqAo8VAAAIAAAiAAAKApKDApJFApCVAAAIApEjAAFyApGZAADiApIlAAEmAAAiAAAKApMVAAAIApQlApPjAACqAAE-AAAiApTVAAAIApfDApeFApXfAABqApZZAADiApdjApclAACqAAAiAADmAAAKAAAAAqGfAptLApklAACcApsFAprNApoDAAACApqVAAAIAAAiAAFYAAE4Ap_NAp-DAp1FApylAAHOAp0VAAAIAAAiAp3VAAAIAp9lAp6ZAADiAp8jAACqAABuAAAiAAAAAqFlAqCVAAAIAqEjAACqAAEQAAFYAqgFAqZDAqKVAAAIAqULAqNNAAACAqPZAADiAqTjAqSlAACqAAAiAAEQAqYlAqXjAACqAADmAAAiAqflAqcVAAAIAqejAACqAAE-AACEAqoLAqnlAqkVAAAIAqmjAACqAABuAAE4AABgAADIAqylAqtjAACqAqxXAqwVAAAIAADgAABWAq2XAq1VAAAIAADwAABcBAXJAzuTAtXdAsGHAq9BAAD0ArZfArADAAG4ArCLAAAaArIhArFNAAAuArHFAADkAAACArKlAAEaArUFArNNAAAcArTjArQXAABWArSVAADgAAGYAAEIArYjArXVAADgAAIKAAFyArvhArcNAAAuAreFAADkArglAAEaArqDArjLAAAQArpjArmXAABWAroVAADgAAGKAACkArujArtVAADgAAHiAAFgArxlAAEaAr9LAr0DAAAQAr4NAr3FAAAcAABqAr8jAr7VAADgAAGYAAEIAsFNAsAFAAAcAsEjAsDVAADgAAGKAACkAAAmAsIlAAEaAskLAsLfAAAaAsjDAsYhAsPFAAC4AsRNAAAuAsTXAAB6AsXjAsWVAADgAAAEAAEiAsaXAAB6AsiFAsdNAAACAshVAsgjAADgAAEIAAGYAAE4AACEAtMDAszNAsohAAAuAsyFAsrfAAFeAstXAAB6AsxVAswjAADgAACkAAGKAAE4AtFjAs2XAABWAtAfAs5BAADYAs7VAADgAs_hAs-FAABqAAAEAAGYAtEFAtDVAADgAAGKAAGOAtLFAtKfAtJhAABqAAEIAACkAAH8AtWjAtThAtQXAABWAtSVAADgAAAgAtVVAADgAAAgAABCAwbBAtaHAAD0AuyDAuDfAt2jAtfXAAB6AtrFAtihAABqAtkNAAAKAtmlAAGUAtoLAAAAAtqVAAE-AAGYAttlAAGUAt1hAtwNAAGSAtyLAAAAAt0VAAE-AAAEAAE4At8FAt5NAAAKAt7hAABqAAEIAt-lAAIYAuChAuBNAAGSAAH8AABiAuFLAAAAAudNAuShAuRjAuKlAAC0AuMXAAB6AuOFAAAKAuQVAAEQAAGKAACkAuUFAAAKAuclAuXXAAB6AubjAuaVAAAUAAHYAACkAAE4AunFAumhAuljAuilAABeAukVAABuAAGKAACkAAAmAuxhAuqXAAB6AuwjAuvlAuuVAAAUAAAEAAGOAACkAAAmAvwLAvRfAvAhAu3FAABgAu5NAAAmAu7XAAB6Au_jAu-VAADmAAAEAAEiAvCXAAB6AvMFAvFNAAAKAvLjAvIlAACcAvKVAADmAAGYAAEIAvQjAvPlAACcAAE4AADyAvhFAvUNAAAKAvYhAvXlAAB8AACEAvaXAAB6AvgjAvfVAvelAAAUAACEAAIGAABsAvvhAvmNAvllAAEgAACEAvoXAAB6AvujAvtVAvslAAAUAACEAAAEAABsAABqAwEhAv7NAv0lAAEgAv6jAv3XAAB6Av5VAAEQAAAgAABCAwDFAv-lAAB8AwCjAwBVAABuAAAgAABCAAACAwQFAwHNAAAKAwPlAwKXAAB6AwOjAwNZAAAWAAA-AAAyAABOAwaNAwZlAwUXAAB6AwYjAwXZAAAWAAA-AAAyAAE4AAACAxfLAxAHAwfDAAAQAw_fAwuFAwjhAAE8AwlNAAAcAwtjAwoXAAB6AwqlAACcAwsVAADmAAGYAAEIAw6jAwxXAAB6Aw5hAw0NAAAmAw2lAACcAw4VAADmAAGEAABYAw-NAw9hAAAmAABYAAEyAADYAxelAxDfAACcAxRhAxGNAAEgAxQDAxJFAAEmAxLXAAB6AxPjAxOVAAAUAAAEAAD4AADYAxdFAxUXAAB6AxcDAxXNAAACAxbjAxaVAAAUAAGWAAD4AADYAABYAAFcAyZNAx4HAxjFAAAcAx3hAxyjAxnXAAB6AxplAAC0AxvDAxsfAADuAxuVAAEQAAGKAxxVAAEQAAGAAx2DAx1fAADuAACkAAF-AABYAyMDAx9hAx8lAAEgAAFcAyLFAyCfAyBlAAHOAAFcAyEXAAB6AyKjAyJlAyIVAAAUAAIcAAFcAACkAABYAyYlAyPXAAB6AyXjAyShAAC0AyWfAyVZAAAWAAA-AADYAAAyAAFcAzXDAzCfAyrHAymjAyflAAB-AyhVAAGGAylFAykhAABqAAGYAAGEAyqFAyphAABqAAEIAAEyAy3FAyuhAABqAywXAAB6Ay2jAy1lAy0VAAAUAAGWAAFcAAD4AzBhAy6XAAB6AzAjAy_lAy-VAAAUAAAEAAFcAAD4AABYAzWFAzVhAzMHAzLjAzIlAABiAzKVAAHUAAGKAACkAzOXAAB6AzUjAzTlAzSVAAAUAAIcAAFcAACkAAAmAAD2AzjHAziFAzhhAzgjAzdlAABiAzfVAAHUAAGAAAF-AAEwAAACAztFAzslAznXAAB6AzrjAzqVAAAUAAC2AAAyAAFcAAACA3ydA0bBAzyHAAD0A0IDAz1fAADYAz3LAAAAAz_NAz6FAAAKAz8hAAAuAz-lAAEaAAE4A0DFA0ChAABYAAAmA0HjA0GlAACYAAGOAACkA0OLA0LfAAAaA0NlAAEaAACEA0QlAAEaA0WFA0TNAAAKA0VhAABYAABOA0ahA0ZNAAAuAAACAAE4A17HA08DA0fLAAAQA0hfAAG4A0vhA0kFAADkA0mNAAAuA0ujA0plAACYA0tVA0sXAACOAAHmAAD-AACkA07NA0yFAAAcA06jA01lAACYA05VA04XAACOAACAAACUAACkAAAmA1YFA0_hAADkA1BNAAAcA1NfA1ELAAAaA1MjA1HlAACYA1LVA1KXAACOAAISAADSAAEIA1XjA1QlAACYA1WLA1VVA1UXAACOAAHgAAGYAAAmAAEIA1qNA1bhAAAuA1fLA1efAAAaAABqA1pjA1ilAACYA1ofA1nVA1mXAACOAACAAADSAABqAAFyA1ufA1tLAAAaAAACA16jA15LA1ylAACYA14hA13VA12XAACOAAHgAAD-AABqAAACAAFgA2bLA1-fAAAaA2AlAAEaA2aDA2NFA2EhAAC4A2GNAAACA2MVA2LXA2KjAACOAAEIAADIAAAiA2ZhA2QNAAAuA2YXA2XVA2WZA2VjAACOAAH8AAD8AAAiAADIAAE4AACEA3TDA2uNA2fhAAAuA2rFA2ifAAFeA2klAAEaA2qVA2pXA2ojAACOAACkAADIAAAiA2tlAAEaAAE4A3AFA2xlAAEaA2_VA26fA21hAABqA25XA24jAACOAAEIAADIA2-jA29XAACOAADIAACkAAAiA3KjA3DlAACYA3JVA3IfA3HXAACOAADIAAGOAAAiA3ShA3RXA3QfA3PlAAEaAAH8AACkAADIAAEIA3VlAAEaA3xfA3ihA3hVA3gZA3bNAAAuA3fjA3eXAACOAADIAABCAADUAAAgA3wFA3vVA3uXA3npAAEYA3tZA3sNA3rjAACOAABCAABOAAA6AADIAAAgAAE4AACEA7yBA5zfA4ohA33HAAD0A4DDA36FAABqA38lAAIYA3-NAAGSA4CjA4BXAAFEAABcAAH8A4PLA4GlAACcA4KjA4JXAAGkAABcA4MFAABgA4ONAAAmAAH8A4fjA4WlA4TFAABeA4VNAAC0AAACA4eVA4dXA4aFAABQA4cNAACyAAACAABcAAAgA4nXA4mlA4jFAAB8A4lNAAEgAAACAABCAAAyA4qHAAD0A44DA4tlAAIYA43FA4wNAAAKA42VA41jA40XAAFEAABcAAEIAADeAAE4A5MLA5FFA48NAAAKA5EVA5DjA5AXAAGkA5ClAACcAABcAAEIAADeA5JjA5IlAACcAAE4A5LlAACcAABiA5gNA5PFAAAKA5fjA5eVA5dZA5cnA5bXA5abA5ZlA5YpAABwAAC8AAE4AADQAADGAAC-AADOAADMAAFyA5yFA5xVA5wXA5vZA5unA5tjA5sbA5rlA5qpAABwAADCAABOAABMAAEIAABKAABIAABAAADeAAACA51HAAD0A61DA54LAAAAA6WNA6DhA6CjA59lAAC0A6BVA6AXAACyAABcAAAkAACkA6FFAAAKA6VVA6UjA6TXA6SZA6RbA6QlA6PnA6OpAABwAAC8AACKAAE4AADQAAEEAADGAACkAAAkA6iFA6hhA6gjA6blAABeA6fVA6eXAABQAABcAAAkAACkAAAmA60hA6zjA6yVA6xXA6wZA6vbA6ulA6tnA6spAABwAAG8AACKAAGOAAG-AAEEAAGQAAAkAACkAAAmA7jLA7MFA7LlA66hAAB8A68NAAAKA7KVA7JjA7IXA7HZA7GbA7FnA7EpAABwAAF8AABKAAGqAABIAABUAAEIAADeAACEA7ihA7RNA7QlAAEgAACEA7hVA7gjA7fXA7eZA7dbA7clA7bnA7apAABwAAF8AAGsAACEAAGqAAG2AABUAAFgAAG0AABqA7rNA7qlA7nhAAEgA7pFAAAKAABqAACEA7xFA7whA7vlAAB8AACEAAAmAAACA9wHA81DA8MNA77fA74FAAAcA76hAADuAABYA79LAAAQA8HhA8GjA8BlAAC0A8FVA8EXAACyAABcAAAkAACkA8LVA8KFAAAcAABYAAAkA8oFA8bhA8QfAABqA8SLAAAQA8ajA8VlAABiA8ZVA8YXAADyAABcAAAkAACkA8lfA8kjA8flAAB-A8jVA8iXAABsAABcAADeAAEIA8nLAAAQAAAmA80VA8xfA8wjA8tlAAB-A8vXAABsAABcAAEyA8zLAAAQAAD2AAD-A9VLA9UfA89NA86hAAAmA88FAAAcAABYA9JFA9AhAAE8A9IVA9HjA9EXAAGkA9GlAACcAABcAAEIAADeA9TVA9SjA9RhA9OXAAGkA9QlAACcAABcAABYAAEyAAD-AADYA9jFA9ijA9fhA9alAABiA9eVA9dXAADyAABcAADSA9hNAAAcAAEwAAF-A9vNA9uhA9tjA9olAAC0A9sVA9rXAACyAABcAADSAAF-AABYAAACA_iDA-5FA-4XA-3lA-INA93fAAHOA95LAAACA-HjA98hAACyA-GVA-FZA-EbA-DnA-CpAABwAADaAACKAADcAAEEAAAkAACkA-ahA-LLAAEmA-NfAABqA-ZVA-YZA-XbA-WjA-VnA-UpAABwAADaAACKAACkAADcAAEEAAAkA-2jA-pLA-efAACcA-oVA-nZA-mbA-lnA-kpAABwAADaAABKAADcAABIAADeA-1fA-0VA-zZA-ybA-xnA-wpAABwAADaAABKAADcAABIAADeAAAmAAEIAAFcAADIA_hhA--NA-9lAAEgAAFcA_gVA_fjA_QLA_PXA_OZA_FfAAGkA_NbA_MlA_LnA_KpAABwAADaAAGCAAFcAADcAAD8AADIA_efA_dZA_cXA_bbA_alA_ZnA_YpAABwAADaAAGCAAFcAADcAADIAAD8AAD2AAEyAAD-AABYA_qLA_pfA_oXA_nlAACcAAFcAADIAADYBAWfBABhBAAVA__jA_-ZA_zNA_ylAAC0AAFcA_9nA_8XA_7bA_6lA_5pAABwAADaAAFcAADcAADIAADWAADUAAF-AADSBAVNBAUFBATVBASXBARZBAQnBAPjBAObBANlBAMpAABwAADaAAFcAADcAAF-AADWAADUAADIAADSAABYAAEwAADYBPzLBHCNBCVhBBGHBAdDAAAQBAffAAAmBA3BBAidAAFsBAuTBAlFAAAcBAtjBAoXAACyBAqlAAC0BAsVAAHQAACmAACIBA2jBAxlAAC0BA1VBA0XAACyAABcAAAoAACIBBFjBA6lAAC0BBEdBBBTBA-XAABWBBAVAADgAAHeBBDXAACyAAHgAADYAAFGBB4BBBXdBBQTBBLDAAEwBBNfAAAmBBPlAAEgAACEBBSDAAEwBBUfAAAmBBWlAAEgAACEBBpTBBafAAAmBBmDBBdFAAACBBflAAEgBBljBBiXAACyBBkVAAHsAACmAACIBBolAAEgAACEBBrfAAAmBB1DBB0jBBvlAAC0BBzVBByXAACyAABcAAAoAACIBB3lAAEgAACEBB6fAAAmBCQDBCHTBCEdBB_XAADsBCDjBCCVAADgAAAGAAEGBCGlAAEgAAFcBCJlAAEgBCPVBCOjBCNXAACyAADIAAHIAAAMBCUjBCTlAAC0AACEAAFGBEZFBDGfBCZHAAAcBCxBBCcdAAD2BCoTBCfDAAACBChXAADEBCjlAACcBCnVBCmjAAHuAACIAACmBCwjBCrlAACcBCvVBCuXAAGkAABcAAAoAACIBC9TBC6dBC1XAABoBC5jBC4VAADgAAAGAAEGBC8lAACcAAFcBC_lAACcBDFVBDEjBDDXAAGkAADIAAHIAAAMBD4BBDXdBDQTBDLHAAAcBDNDAAACBDPlAAHoAACEBDSDAAACBDUHAAAcBDWlAAHoAACEBDjTBDaHAAAcBDcDAAACBDilBDfXAADEBDhVAAC6AAIIAACEBD3VBDmDAAACBDoHAAAcBD2jBD1XBD0ZBDzbBDylBDxnBDwpAABwAAF8AACiAACEAAGqAAByAABUAACIAAAoBD6HAAAcBD8DAAACBEYjBEHTBEGdBEBVAADgBEFlBEEXAABWAAAGAAAMAADYBEXVBEWdBEVXBEUZBETbBESlBERnBEQpAABwAAF8AAGuAACEAADcAAByAADIAADYAAAoAAFGBGBBBFGHBEvTBEidBEfDAAAQBEhfAAFiAABqBEkDAAAQBEufBEnXAADIBEplAACcBEtVBEsjAAHSAACIAACmAABqBE1dBEyDAAAQBE0fAAFiAABqBFFVBFAfBE_jBE6DAAAQBE8XAAGkBE-lAACcAABcAACIBFEjBFDDAAAQAABqAACIAAAoBFYdBFPDBFMTBFLlAAEWAAE4BFOlAAEWAAE4BFXfBFUTBFTlAACcAAE4BFWlAACcAAE4AABqBFqTBFlDBFkjBFdXAAHqBFjVBFgfAAE-BFilAAIMAAE4AAGcAACIBFpfBFolAACcAAE4AABqBGAjBF_VBFwfBFvXAAGkAADGBF-DBF9XBF8ZBF7bBF6lBF5nBF4pAABwAAC8AACiAAE4AADQAAByAADGAABqAAAoAACIBGfHBGcfBGbdBGQTBGHDAAAQBGPjBGKXAABWBGMVAADgBGOlAACcAAHcAABaBGajBGTDAAAQBGVlAACcBGZVBGYXAAGkAACAAAAoAABaAABYBGeDAAAQAABqBHBjBHAdBGvTBGofBGlXAABWBGnVAADgAAAGBGqVAADgBGulBGtXAABWAAAGAAAMBG_lBGyfAACcBG-VBG9pBG8nBG7XBG6ZBG5bAABwAADcAAByAADIAAB0AAC8AAAoAAE4AABYAABaBMqdBJnTBIYBBHhHBHIDAAAQBHKfAAFiBHYFBHNhAABYBHPXAADIBHVVBHSlAAAiBHUjAADgAAEIBHXlAAFcAAGYBHgjBHbXAABWBHdVAADgBHflAAFcAAHiAAFgBHzDBHkXAAHqBHuFBHnhAABYBHplAAEWBHtjBHsVAADgAAGYAAEIBHyjBHxVAADgAAAEAAEiBIFfBH2XAABoBIAFBH5hAABYBH9VBH8jAADgAAEIBH_lAACcAAGYBIEjBIDVAADgAAAEAAEiBIRjBIIVAADgBIOFBILhAABYBINXAABWAAIGBIQXAABWAAAEBIXFBIWlBIVhAABYAAEIAAB-AAFgBI0fBIpHBIcDAAAQBIghBIfFAAE8AAAKBIojBIjXAABWBIlVAADgBInlAACcAAGYAAEIBIvjBIsXAABWBIuVAADgAAAGBIzhBIylAACcAAHIAAEIBJajBJPhBJOFBJBHBI6XAABWBI8DAAAQBI-lAABiBJAVAADgAAHeBJHDBJEXAABWBJGVAADgAAAGBJJVAADgBJNlBJMXAABWAAAGAAAMAAAKBJRVAADgBJZDBJUHAAAQBJYlBJXXAABWAAAGAAAMAAGSBJeHBJdDAAAQAAFGBJmhBJlDBJkFBJjlAAEmAAHIAAAKAAFGAAEIBLRBBKGHBJrDAAAQBJ5hBJuFAABYBJwfAAFiBJ4jBJzlAAFcBJ3VBJ2XAAD4AAIWAAAoAAFgBKFjBJ8fAAFiBJ-lAAFcBKEFBKDVBKCXAAD4AAHaAAAoAABqAAEIBKoFBKJhAABYBKnjBKQDBKNlAAEWBKPXAAICAAHaBKYfBKTlAACcBKXVBKWXAAGkAAHaAAAoBKmVBKlXBKkZBKjbBKilBKhnBKgpAABwAAF8AABKAACEAAGoAAByAADoAAAoAAEIBLCjBKtDBKsXAAICAAEuBKxfBKwXAAGkAAEuBLBhBLAVBK_XBK-ZBK9bBK8lBK7nBK6pAABwAAF8AAGsAACEAAGeAAByAAEuAAAoAABqBLQhBLJDBLIXBLHlAAEWAAH8AAEiBLPfBLOXBLNlAACcAAH8AAEiAAFgAAEIBLvHBLihBLhFBLWDAAAQBLYfAAE8BLgjBLblAABiBLfVBLeXAADyAAHgAAAoAAFGAAAKBLsfBLrjBLmlAACcBLqFBLpXAAGkAAHaAAAKAAEIBLuDAAAQAAGSBMpFBMShBMRXBL6DBL1lAAEmBL5VBL4jAAH4AAHIAAAMBMCfBL9lAACcBMBVBMAjAAGkAAHIAAAMBMQjBMPVBMOZBMNbBMMlBMLnBMKpAABwAAF8AAGuAACEAADcAAByAAAoAAFGAADIBMojBMXfBMWlAACcAAFYBMnDBMmVBMlXBMkZBMjbBMilBMhnBMgpAABwAAFUAABKAAFYAADcAAByAADIAAAoAAGSAAEIAAAKBOOTBN3BBNGHBMvDAAAQBNFhBM6FBM5jBM0XAADIBM2lAABiBM4VAABuAACmAACIBNEfBM9XAADIBM_lAACcBNDVBNCjAAHSAACIAACmAAFeAAAuBNoFBNnhBNUDBNLfAABqBNTjBNOXAAHqBNQVAABuBNSlAAEmAACmAACIBNefBNdjBNYXAACaBNaVAABuBNclAACcAACmAACIBNmjBNhVAABuBNllBNkXAACAAAIIAACEAACIAAAuBN2jBNxDBNsXAAHqBNwVBNvlAAIMAAGgAAAEBN1fBN0lAACcAAGgAAFeAACIBONFBOAHBN_hBN8DAAAQBN-fAAE8AADYAAAuBOMhBOLjBOGDBOFlAAEmAAFcBOKfBOJlAACcAAFcAADYAACIAAAuAAAKBPyhBPLFBOeHBOdjBOUlAABiBOWDAAAQBOcVBOZfAAE8BObXAADyAABcAAAoAACIBPCBBPBVBOqDBOpjBOkfAABqBOmXAAH4BOolAAEmAABcAACIBOyfBOxjBOuXAAGkBOwlAACcAABcAACIBPAjBO_XBO-ZBO9bBO8lBO7nBO6pAABwAAF8AACiAACEAAGqAAByAABUAACIAAAoBPKjBPJlBPGDAAEmBPIfAACcAADYAAFcAACIBPZHBPWfBPVjBPQlAACcBPUVBPTXAAGkAABcAAAoAACIBPYDAAAQAAFeBPxBBPwjBPffBPelAACcAAGgBPvDBPuVBPtXBPsZBPrbBPqlBPpnBPopAABwAAGiAACiAAGgAAGeAAByAAEuAAAoAAFeAACIAAAKAAAuBVfHBTgdBRlTBQwBBQTNBP6FAAAcBP8hAAFsBQKDBP_fAADYBQBXAADIBQHVBQElAAAiBQGjAADgAACkBQJlAAFcAAGKBQSjBQNXAABWBQPVAADgBQRlAAFcAAIKAAFyBQjfBQWDAADYBQahBQZFAABYAAACBQijBQdXAABWBQfVAADgBQhlAAFcAAGYAAEIBQvhBQmFAABYBQujBQpXAABWBQrVAADgBQtlAAFcAAGKAACkAAAmBRMhBQ_FBQ2fBQ1DAABqAAAABQ-jBQ5lAABiBQ7XAABWBQ9VAADgAAGKAACkBRLNBREfBRDDAADuAAAABRKjBRHlAAC0BRJVAADgAAGKAACkAAAKBRgfBRfDBRQlAACEBRaFBRTNAAAcBRZjBRWXAABUBRYVAADgAAGYAAEIBRejBRdVAADgAAHcAABaAAAABRkFBRjNAAAcAAAmAABgBSjBBSANBRpFAAAcBRrhAAFsBR3DBRufAADYBR2jBRxlAAFcBR1VBR0XAAD4AAHkAAAoAACkBR_jBR6lAAFcBR-VBR9XAAD4AAIaAAAoAAFyBSUfBSHhBSEDAADYBSGFAABYAAACBSJDAADYBSTjBSMlAAFcBSSFBSRVBSQXAAD4AAHaAAAoAAACAAEIBSijBShhBSYFAABYBSalAAFcBSgDBSfVBSeXAAD4AAHkAAAoAAACAAAmAACkBTDfBTCDBSzNBSoFAAAcBSqhAADuBSyjBStlAAB-BSxVBSwXAABsAACAAAAoAABaBS3hBS2FAABqAAAKBTBjBS6lAAB-BTAFBS_VBS-XAABsAAHaAAAoAAAKAAEIAAAABTZhBTYjBTNFBTIlAABiBTMDBTLXAADyAAHkAAAABTXNBTQlAAC0BTWDBTVVBTUXAACyAAHkAAAoAAAAAAAKAACkBTfFBTeDBTdNAAAcAAAmAAAAAABgBVefBUjDBUCNBTllAACEBT3TBTyBBTpXAADIBTrhAADuBTxjBTuFAAAcBTwVAAE-AACmAACIBT0FAAAcBT2hAADuAABYBUBVBT6FAAAcBT8hAADuBUAjBT_XAABsAABcAACIAAAoBUWTBURBBUQjBUHXAABsBUJlAAB-BUPhBUMFAABqBUOVAAE-AACmAAAuAACIBUVFBUUhAABqAAAuAAAKBUihBUhjBUalAAB-BUgVBUdFAABqBUfXAABsAABcAAAoAACIAAAuBVRhBVQBBU9TBUyFBUxjBUqlAABiBUsXAADIBUuNAAAcBUwVAABuAACmAACIBU8NBU7jBU2XAACyBU4lAAC0BU6VAAHQAACmAACIAAACBVPjBVElBVBFAABiBVDNAAC0AAACBVOVBVJFBVIXAADyAABcBVNNBVMXAACyAABcAAACAAAoAACIAAAABVZTBVYBBVXFBVWNAAAcAAAuAAC4AAAABVdFBVcNAAAcAAAuAAC4AAAaBcBDBY6BBXrNBWufBV7FBVmdAADYBVyTBVxjBVqhAABqBVsXAADEBVulAAGaBVwVAAE-AACmAACIBV6jBV1lAAGaBV5VBV4XAAFSAABcAAAoAACIBWThBWITBV_dAADYBWHjBWCXAACyBWElAAC0BWGVAAE-AACmAACIBWKdAADYBWSjBWNlAAC0BWRVBWQXAACyAABcAAAoAACIBWVdAADYBWdTBWcjBWZVAAE-BWbXAAFCAAGcAACIBWtVBWsjBWrXBWqZBWpbBWolBWnnBWmpAABwAAC8AACiAAE4AADQAAByAADGAACIAAAoBXqdBXLTBW6FBW5jBW0lAADqBW2XAABWBW4VAADgAAGKAACkBXEhBXDjBW-XAABWBXAlAAC0BXCVAADgAAGKAACkBXKjBXHVAADgBXJXAABWAAHYAACkBXpjBXSFBXPlAADqBXRXAADAAAHkBXahBXVlAAC0BXZVBXYXAACyAAHkAAAoBXoVBXnXBXmZBXlbBXklBXjnBXipAABwAAC8AACKAAE4AAE6AAByAAH-AAAoAACkAAAaBYPfBXudAADYBX6TBX5jBX4hBXzFAABqBX1VAAE-BX3XAAFCAAAEAAAuAACIBYOhBX9FAABqBYNjBYMVBYLXBYKZBYJbBYIlBYHnBYGpAABwAAGiAACiAAGgAAGeAAByAAEuAAAoAACIAAAuBYZFBYYdBYVTBYUhAABYAAAmBYXhAABYAAAmAAAaBYlTBYkdBYjjBYeVAADgBYihBYhXAABWAAAEAAAmAACkAAAaBY5dBY4hBY3jBY2VBY1XBY0ZBYzbBYylBYxnBYwpAABwAAG8AACKAAGOAAGeAAByAAEuAAAoAACkAAAmAAAaBa8NBaVfBZmTBZddBZUjBZHFBZCXAABWBZElAAGaBZGVAADgAAAGBZNhBZKXAABWBZMVAADgAAAGBZPVAADgBZTlBZSXAABWAAAGAAAMBZYFBZXlAAHOAAHIBZchBZblAAEgAAHIAABaBZljBZklBZhFAAGaBZjhAAC0AABYAAFcAACIBaGjBZ7lBZqFAAGaBZshAAC0BZ6dBZ5VBZ4ZBZ3XBZ2bBZ1nBZ0pAABwAAC8AAB0AADcAADIAAByAAAoAABYBaFVBaAFBZ_XAAFSAADIBaEhBaDXAACyAADIAAE4AAAMBaUdBaNFBaMXBaLlAAHOAAHIAADIBaThBaSXBaRlAAEgAAHIAADIAABaAACIBalTBakdBajjBachBablAAC0AAFaBaeVAADgBailBahXAABWAAAGAAAMAACkAAAaBa7jBa6lBaphAAC0Ba5FBa4dBa3VBa2ZBa1XBa0bBaznBaypAABwAAFWAACKAADcAADIAAByAAAoAAAaAABgAAFaAACkBcAFBbRTBbMdBbHjBbCVAADgBbGlBbFXAABWAAAGAAAMBbLfBbKhAABqAAEIAACkBbQfBbPhAABqAAAuAAAaBb3jBb2VBblfBbWhAABqBbkdBbjXBbiZBbhbBbglBbfnBbepAABwAAFUAABKAAFYAADcAAByAADIAAAuBb1dBb0hBbzXBbyZBbxbBbwlBbvnBbupAABwAAFWAACKAAFaAADcAAByAADIAAAmAAAaAAAoBb_dBb-XBb9fBb8hAABqAAEIAACkAADIAACIAAAKBe5BBdydBcxTBcgNBcRlBcIFAAHoBcKhAAEgBcQjBcNVAADgBcPXAABWAAC2AAFyBcfjBcYFBcVXAABWBcXVAADgAAAgBcehBcbXAABWBcdVAADgAAAgAAE4AABCBcsjBcrFBckhAABYBcmVAADgBcqlBcpXAABWAAC2AAAgAAACBcwFBcvhAABYAAEIAAACBdbNBdIlBc1FAAHoBc3hAAEgBdHjBdGfBdFZBdEnBdDVBdCXBdBbBdApAABwAAC8AACuAACsAAAoAAC-AAByAABqAAFyBdafBdZVBdQFBdPXBdOjAADAAABCAACsBdYhBdXXBdWZBdVjAACyAABCAAByAACsAAE4AAAgAACEBdxFBdehAABYBdwfBdvXBduVBdtZBdsnBdrjBdqbBdplBdopAABwAADCAABOAACuAAEIAABKAAByAAAoAACsAAAmAAACBeMTBeLlBeANBd3hAAEgBd_FBd6XAADEBd-jBd9VAAC6AAC2AAAyAAC4BeKFBeJhBeEXAACABeIjBeHVAABuAAC2AAAyAAAuAAACAACgBe4fBejhBeilBehXBeSNAAEgBegZBefnBeeFBedVBecbBebjBeapAABwAACwAACIAACuAAAoAAACAACiAAByAACsAACgBe3NBe2FBe1VBe0jBezZBeynBexXBewbBevlBeupAABwAACwAACgAACuAACsAACiAAByAACIAAAoAAC4AAAuAAAaAAAACS-PB9fJBuELBoZHBh4DBfBBAAAABgJdBfwTBfFfAAAaBfbhBfINAAAuBfKFAAC4BfMVAAAoBfOjAACIBfQZAAByBfSnAACiBfUXAACsBfWbAACuBfYlAACgBfapAACwAABwBfdlAACgBffXAACsBfvNBfiZAAByBfknAACiBfmFAAACBfoVAAAoBfqbAACuBfsjAACIBfupAACwAABwAAEgBfylAACgBf-NBf1FAAACBf3hAAAuBf9XBf6jAAAyBf8VAAC2AABuAACABgIhBgBFAAC4BgHXBgEjAAAyBgGVAAC2AAC6AADEAAEgBhLTBgiNBgNFAAACBghhBgQfAAAmBgSXAACsBgUVAAAoBgWZAAByBgYnAABKBgajAAEIBgcbAACuBgelAABOBggpAADCAABwAABYBg2lBglfAACEBgnVAAAgBgxFBgqhAAE4BgsXAACsBguZAAByBgwjAABCAACyBgzXAACsBg1jAABCAADABhKFBhJhBg6jAAFyBg8fAABqBg-ZAAByBhAnAAC-BhCVAAAoBhEXAACsBhGbAACuBhIpAAC8AABwAAEgAAHoBhdNBhSjBhPFAAACBhRhAAEIAABYBhUFAAACBhchBhbVBhYlAAAgBhaXAAC2AABWAADgAABYBhtlBhgjAABCBhoFBhjhAAE4BhnXBhmVAAAgAADgAABWBhsXBhrVAAAgAADgAABWBh3FBh2hBhxjAAFyBh1VBh0XAAC2AABWAADgAAEgAAHoBlABBi_NBh8FAAAKBisTBiHjBiAdAACIBiCXAADIBiEfAACkBiGhAAEIAABqBiJVAAAoBibfBiMdAAAaBiOhAAAmBiQXAADIBiSZAAByBiUbAADcBiWlAAFaBiYnAACKBiapAAFWAABwBirhBiedAAAuBigXAADIBiiZAAByBikbAADcBimlAAFYBionAABKBiqpAAFUAABwAABqBiydBivfAAAaBixhAAAuAABqBi4jBi1fAACkBi3hAAEIAABqBi-VBi7lAAAMBi9XAAAGAABWAADgBjnfBjYTBjDjAACkBjFlAAFaBjXhBjIFAABgBjKdAAAaBjMVAAAoBjOZAAByBjQXAADIBjSbAADcBjUnAACKBjWpAAFWAABwAAC0BjadAAAaBjcjAACkBjkhBjjVBjglAAAMBjiXAAAGAABWAADgBjmlAAFaAAC0BkXTBj4jBjrdAACIBjzFBjuhAABaBjwXAADIBjylAAHIAAEgBj1XAADIBj3lAAHIAAHOBkElBj7VAAAMBkBFBj-hAAE4BkAXAADIAACyBkDXAADIAAFSBkWFBkVhBkIdAABYBkKVAAAoBkMZAAByBkOXAADIBkQbAADcBkSnAAB0BkUpAAC8AABwAAC0AAGaBkhdBkajAACIBkclAAFcBkgFBkfhAABYAAC0AAGaBkrjBkoFBklhAABaBknlAAHIAAEgBkqlAAHIAAHOBk5FBk0hBkzVBkwlAAAMBkyXAAAGAABWAADgBk4XBk3VAAAGAADgAABWBk_XBk-lBk9VAAAGAADgAAGaAABWBmQNBltfBlkFBlZTBlGdAAAaBlIhAAAmBlKjAACkBlMVAAAoBlOXAAEuBlQZAAByBlSbAAGeBlUlAAGOBlWnAACKBlYpAAG8AABwBlbdAAAaBldjAACkBljVBlghAAAmBliXAAAEAABWAADgBlmdAAAaBlqTBlphAAAmAABYBlshAAAmAABYBmPdBmETBlxhAAAuBmDFBl0jAACIBl2VAAAoBl4XAAEuBl6ZAAByBl8bAAGeBl-lAAGgBmAnAACiBmCpAAGiAABwAABqBmGjAACIBmIhAAAuBmOFBmNVBmMXAAAEAAFCAAE-AABqAADYBnOfBmTdAAAaBmzTBmWjAACkBmuFBmnhBmaVAAAoBmcXAAH-BmeZAAByBmgbAAE6BmilAAE4BmknAACKBmmpAAC8AABwBmtlBmqVAAAoBmsXAAHkAACyAAC0BmylBmxXAAHkAADAAADqBnFFBm8hBm3jAACkBm7VBm6XAAHYAABWAADgBm-jAACkBnEXBnDlBnCVAAGKAADgAAC0AABWBnHjAACkBnNlBnMXBnLVAAGKAADgAABWAADqBoCFBnrhBnqdBnjTBnUVAAAoBnWjAACIBnYXAADGBnaZAAByBncbAADQBnelAAE4BngnAACiBnipAAC8AABwBnljAACIBnpVBnoXAAGcAAFCAAE-AADYBn3TBn2dBnvjAACIBn1lBnyVAAAoBn0XAABcAACyAAC0AADYBoBdBn6jAACIBoAXBn_lBn-VAACmAAE-AAC0AACyAADYBoYdBoNTBoGjAACIBoMlBoJVAAAoBoLXAABcAAFSAAGaBoPjAACIBoXhBoWXBoVlBoUVAACmAAE-AAGaAADEAABqAADYBqZdBocfAAAaBpYDBorhBokTBohFAAC4BojNAAAuAAAcBomBAAAABooFAAC4BoqNAAAuAAAcBotBAAAABpBTBowjAACIBo8lBozVAAAoBo5FBo2NAAACBo4XAABcAACyBo7XAABcAADyBpAFBo_NAAACAAC0AABiBpNFBpENAAACBpGjAACIBpMXBpLlBpKVAACmAAHQAAC0AACyBpPjAACIBpXlBpWXBpVNBpUVAACmAABuAAAcAADIAABiBp6NBpnTBpchAAAuBpejAACIBpmlBphVAAAoBplFBpkXAABcAABsAABqAAB-BptBBpqFAAAKBpshAAAuAABqBpvjAACIBp5XBp4lBpzhAAAuBp3FBp2VAACmAAE-AABqAAB-AABsBqYlBqHTBp-VAAAoBqGFBqFhBqCjAACIBqEXAABcAABsAADuAAAcBqNBBqMFBqLhAABYAADuAAAcBqXXBqWhBqRjAACIBqVFBqUVAACmAAE-AAAcAADuAADIAACEBsVTBrYBBq5fBqkhBqfFAABgBqhDAAAABqjNAAAmAAAcBqmjAACkBqyFBqpNAAAKBqxlBqsDAAAABquVAAAoBqwXAAHkAACyAAC0Bq4lBq1DAAAABq3XAAHkAADyAABiBq7DAAAABrLNBrIhBq_jAAEIBrHlBrCFAAAKBrEVAAAoBrGXAAHaAABsAAB-BrKFAAAKAABqBrXFBrWhBrPjAABaBrVlBrSVAAAoBrUXAACAAABsAAB-AADuAAAcBr8NBrpfBrcjAACkBrehAAAmBroFBrnlBriDAAACBrkVAAAoBrmXAAHkAAD4AAFcAABYBr3hBr2DBrtjAAEIBr1lBrwFAAACBryVAAAoBr0XAAHaAAD4AAFcAADYBr7DBr6FAAACAABYAADYBsUFBsThBsIDBsBjAAFyBsHlBsEVAAAoBsGXAAIaAAD4AAFcBsSfBsLjAACkBsRlBsOVAAAoBsQXAAHkAAD4AAFcAADYAAFsAAAcBtLBBswhBsdfBsaFAABgBscNAAAmAAAcBsfDAAAABsvlBsmFBsjjAABaBslVAAHcAADgBsuNBspjAAEIBstXBssVAAGYAADgAABUAAAcAACEBs-FBszNAAAKBs7fBs2jAACkBs6lBs5VAAGKAADgAAC0Bs9DAAAAAADuBtIfBtBjAACkBtHlBtGXBtFVAAGKAADgAABWAABiBtKDAAAAAABqBtpNBtafBtPhAAAmBtZFBtSjAACkBtYXBtXVBtWlAAGKAAFcAADgAABWAABYBtoDBtlhBtejAAEIBtkXBtjVBtilAAGYAAFcAADgAABWBtnFAAACAABYAADYBuDFBuChBt1DBtujAAFyBt0XBtzVBtylAAIKAAFcAADgAABWBuBfBuAXBt7VBt6lAAGKAAFcBt_lBt-jAACkAADgAAAiAADIAADYAAFsAAAcB22NBxPdBvsTBuJhAAAuBuxFBukHBuNBAAAKBuPjAACIBuhfBuSDAAFeBuUVAAAoBuWXAAEuBuYZAAByBuabAAGeBuclAAGgBuenAACiBugpAAGiAABwBujlAAGgAACcBuofBunDAAFeAAAQBuqjAACIBuwlButVAAAoBuvXAABcAAGkAACcBvfHBu8BBu1jAACIBu3lAAFcBu7DBu6fAADYAACcAAEmBu-VAAAoBvWDBvPfBvCjAACIBvEXAABUBvGZAAByBvIbAAGqBvKlAACEBvMnAACiBvOpAAF8AABwBvRjAACIBvVXBvUlAABcAACcAAGkBvYjAACIBvefBvdXBvclAABcAAEmAAH4AABqBvhjAACIBvrlBvqDBvlVAAAoBvpfBvoXAABcAADyAAE8AAAQAABiBwEBBvvFAAAKBv9HBvyhAAAuBv0jAACIBv6DBv3fAADYBv5lAAFcAACcBv8lAAFcAAEmBv_hAAAuBwDDBwCfAADYAAE8AAAQBw2HBwVFBwIjAACIBwODBwLfAAFeBwNlAAGgAACcBwUXBwRVAAAEBwTlAAGgAAIMAAHqBwXhAAAuBwrDBwifBwbjAACIBwhVBwelAACEBwgXAAIIAACAAABuBwkjAACIBwqXBwpVBwolAACmAACcAABuAACaBw1fBwujAACIBw0XBwzVBwylAACmAAEmAABuAAHqAABqBxODBw5hAAAuBxFFBw8fAAFeBxEXBxDlBxAVAACmBxCjAACIAAHSAACcAADIBxHjAACIBxNXBxMlBxLVAACmAABuAABiAADIAAAQB0TTByqBByNHBxUFAAAKBxshBxXjAAEIBxpfBxaDAAGSBxcVAAAoBxeXAADIBxgZAAByBxibAADcBxklAAFYBxmnAABKBxopAAFUAABwBxrlAAFYAACcBxuXAADIByGDBx_fBxyjAAFGBx0VAAAoBx2ZAAByBx4bAADcBx6lAACEBx8nAAGuBx-pAAF8AABwByFlByCVAAAMByEjAAHIAAGkAACcByMlByJVAAAMByLjAAHIAAH4AAEmBybhBySfByRDAAGSAAAQByUjAAEIByalByXFAAAKByZXAAHaAAGkAACcBydFAAAKBypDByofByhjAAFGBynlBykVAAAoBymXAAHgAADyAABiAAE8AAAQBz2HBzVFBy8jByvhAAEIBy3DByyfAAFgBy0XAAEiBy2lAAH8AACcBy5XAAEiBy7lAAH8AAEWBzSDBzPfBzAhAABqBzCVAAAoBzEXAAEuBzGZAAByBzIbAAGeBzKlAACEBzMnAAGsBzOpAAF8AABwBzRXAAEuAAGkBzUXAAEuAAICBz1hBzYjAAEIBzwDBzpfBzcVAAAoBzeXAADoBzgZAAByBzibAAGoBzklAACEBzmnAABKBzopAAF8AABwBzvlBzsVAAAoBzuXAAHaAAGkAACcBz0lBzzXAAHaAAICAAEWAABYB0SDB0FhBz6jAAEIB0EfB0DlBz-FAABqB0AVAAAoB0CXAAHaAAD4AAFcAAFiB0RFB0QfB0JjAAFgB0PlB0MVAAAoB0OXAAIWAAD4AAFcAAFiAABYAAAQB1jBB1IfB0jjB0gHB0ZhAAEIB0bDAAFGB0dFAAAKB0flAAHIAAEmB0iDAAFGAAAQB0vhB0uVB0nDAAGSB0tHB0qlAAAMB0sXAAAGAABWAAAQAADgB0xFAAAKB0_HB06DB05VB02lAAAMB04XAAAGAABWAADgB0-XB09VAAAGAADgAABWB1HXB1GDB1FlB1EVAAHeAADgAABiAAAQAABWB1UHB1PjB1MhAAEIB1OlAAHIAACcB1TXB1SVAAAGAADgAABWB1iDB1fhB1YjAAEIB1eXB1dVB1clAAGYAACcAADgAABWB1hFAAAKAAE8AAAQB2bHB2KDB15fB1ujB1pFAAFgB1rlAAB-B1thAAEIAABYB14VB1zFB1yXAAAEAABWB13hB12XAAIGAABWAABYAADgB2JXB2AFB19jAAEiB1_VAAAEAADgB2IhB2FVB2ElAAGYAACcB2HjAAEIAADgAABYAABoB2aXB2RFB2OjAAEiB2QVAAAEAADgB2ZhB2YlB2VjAAEIB2XVAAGYAADgAAEWAABYAAHqB21DB20fB2nFB2gjAAFgB2mXB2lVB2klAAHiAAFcAADgAABWB2zhB2yXB2tVB2slAAGYAAFcB2xlB2wjAAEIAADgAAAiAADIAABYAAFiAAAQB7khB5hFB36BB3dHB28jAABaB2-dAABYB3QTB3BlAAE4B3PfB3EVAAAoB3GpAAC8B3InAAB0B3KXAADIB3MZAAByB3ObAADcAABwAACcB3YfB3XVB3UlAAAMB3WXAAAGAABWAADgB3cXB3bVAAAGAADgAABWB3hfB3gDAABqAAAQB3jdAABYB3vTB3mjAABaB3uDB3tlB3qVAAAoB3sXAACAAAGkAACcAAAQB35DB3yjAABaB34XB33VB32lAAHcAACcAADgAABWAAAQB42HB4ldB4UTB3_jAACIB4BVAAAoB4RfB4EDAABqB4GXAADGB4IZAAByB4KbAADQB4MlAAE4B4OnAACiB4QpAAC8AABwB4TXAADGAAGkB4aDB4XfAABqB4ZlAAE4AACcB4cjAACIB4kXB4fVAAGcB4jfB4ilAAE4AAIMAAE-AAHqB4vDB4ofAABqB4sTB4rlAAE4AACcB4ulAAE4AACcB4zTB4ylAAE4AAEWB41lAAE4AAEWB5OTB5JdB46VAAAoB5AfB49jAACIB4_DAABqAAAQB5CjAACIB5IDB5HXB5GlAABcAACcAAGkAAAQB5NDB5MfAABqAAFiAAAQB5cdB5bDB5SfAABqB5aXB5ZlB5WVAACmB5YjAACIAAHSAACcAADIAAAQB5gDB5ffAABqAAFiAAAQB61fB6EBB6DHB6CDB5njAAFGB55TB5qVAAAoB5sdAADYB5uXAADIB5wZAAByB5ybAADcB50lAACEB52nAAGuB54pAAF8AABwB57dAADYB6BVB5-lAAAMB6AXAAAGAABWAADgAAACAAAcB6mdB6bTB6IVAAAoB6aDB6ZHB6MjAACIB6OXAABUB6QZAAByB6SbAAGqB6UlAACEB6WnAACiB6YpAAF8AABwAAAcAAACB6lHB6kDB6flAACEB6jXB6iVAAIIAAC6AADEAAACAAAcB6uTB6tDB6sHB6rlAACEAAHoAAAcAAACB60HB6zDB6ylAACEAAHoAAACAAAcB7jHB7MBB7BTB7AlB67VAAAMB69jAAHIB6_XAADIAAGkAACcB7FdB7ElAAFcAACcB7LXB7IjAAEGB7KVAAAGAADgAABoB7idB7XTB7QjAACIB7WlB7TVAAAoB7VXAABcAAGkAACcB7hDB7gXB7flB7cVAACmB7ejAACIAAHuAACcAADEAAACAAD2AAAcB80HB8DBB8CfB7tDB7qjAAFGB7slAACEAAC0B73TB72lB7xVAAAMB7zjAAHIB71XAADIAACyAAEgB77dB76lAAFcAAEgB8BXB7-jAAEGB8AVAAAGAADgAADsAAAmB8ldB8UTB8TfB8KDB8JlAACEAAEgB8MjAACIB8SlB8PVAAAoB8RXAABcAACyAAC0AAAmB8kfB8ZDB8YlAACEAAEgB8jFB8ilB8djAACIB8hXB8gVAACmAAHsAACyAAEgAAACAAAmB8tTB8sDB8rfB8qlAACEAAEgAAAmAAEwB8zDB8yfB8xlAACEAAEgAAAmAAEwB9eDB9dfB9GBB85jAAFGB9FlB88dAADYB9ATB8_XAAHgAACyB9EXB9DVAAHeAADgAABWAAC0B9cdB9RTB9KjAACIB9QlB9NVAAAoB9PXAABcAACyAAC0B9bFB9UjAACIB9aXB9ZlB9YVAACmAAHQAAC0AACyAAAcAAFsAAAmAAAQCKJTCGGdCCHBCAKHB-ZDB-SLB9nfAADYB99hB9qNAAEwB9sFAABYB9uVAADSB9wXAADIB9yZAADUB90nAADWB92jAAF-B94bAADcB96lAAFcB98pAADaAABwB9_VAADSB-BjAAF-B-DZAADUB-PNB-GnAADWB-IXAADIB-KbAADcB-MlAAFcB-OpAADaAABwB-RlAAFcAAC0B-UfAADYB-WXAADIB-YlAAFcAACcB_DFB-chAABYB_ANB-fVAAD-B-hjAAEyB-xLB-kfAAD2B-mZAAD8B-oXAADIB-qbAADcB-slAAFcB-unAAGCB-wpAADaAABwB-zXAADIB-1ZAAD8B-_fB-4bAADcB-6lAAFcB-8nAAGCB--pAADaAABwAAGkB_ClAAFcAAEgB_FXAADIB_HlAAFcB_3NB_mhB_LjAAEIB_ZLB_OfAAAmB_QVAADeB_SZAABIB_UbAADcB_WnAABKB_YpAADaAABwB_lfB_cVAADeB_eZAABIB_gbAADcB_inAABKB_kpAADaAABwAACcB_2LB_1fB_qVAAAkB_sZAAEEB_ubAADcB_wjAACkB_ynAACKB_0pAADaAABwAABqAAEmCAJfCAILB_7jAACkCAHhB_-VAAAkCAAZAAEECACbAADcCAEnAACKCAGpAADaAABwAACyAAACAAHOCBGDCAnLCAaFCAPNAAACCARhAABYCATjAAF-CAZlCAWVAADSCAYXAABcAACyAAC0CAcjAAF-CAghCAfNAAEwAAAcCAmlCAjVAADSCAlXAABcAADyAABiCApfAADYCBBNCA2FCAtVAAD-CAvjAAEyCAxhAABYCA1XCA0lAABcAACcAAGkCBAhCA5VAADeCA7jAAEICA_XCA-lAABcAACcAAGkAAE8CBFhCBEFAABYAAAcAAAmCBwNCBVFCBKVAAD-CBOfCBNLAAD2AAAQCBQjAAEyCBUlCBTXAABcAABsAAB-CBjhCBafCBZLAAAmAAAQCBcjAAEICBilCBfVAADeCBhXAABcAABsAAB-CBvfCBuLCBnjAACkCBtlCBqVAAAkCBsXAABcAADyAABiAAAQAABqCCCfCCBLCB4hCB1VAAAkCB3FAABYAAAcCB6jAACkCCAlCB9VAAAkCB_XAABcAACyAAC0AAAQCCGFCCFhAABYAADuAAAcCEHfCEGHCDHDCCaLCCTNCCOFAAACCCQhAAAmCCSlAACEAAB8CCVlAACECCZhCCYFAABqAAAKAAEgCCyFCCdhAABqCCvNCCgVAAG0CCijAAFgCCkXAABUCCmZAAG2CCobAAGqCCqlAACECCsnAAGsCCupAAF8AABwCCxlAACEAAEgCC0lAACECDGhCDFNCC4VAADeCC6jAAEICC8XAABUCC-ZAABICDAbAAGqCDCnAABKCDEpAAF8AABwAAAKAAB8CEFLCDoNCDdFCDMhAAAmCDOjAACkCDQVAAAkCDSXAAGQCDUZAAEECDWbAAG-CDYlAAGOCDanAACKCDcpAAG8AABwCDfhAAAmCDhjAACkCDnlCDkVAAAkCDmXAABcAABQAABeCD8hCD7FCDsVAAAkCDujAACkCDwXAADGCDyZAAEECD0bAADQCD2lAAE4CD4nAACKCD6pAAC8AABwAAAKCD-jAACkCEElCEBVAAAkCEDXAABcAACyAAC0AAAAAAD0CFThCFSHCFFDCEyLCEfNCEOFAAACCEQVAADeCESXAABACEUZAABICEWnAABKCEYjAAEICEabAABMCEclAABOCEepAADCAABwCExFCEijAAFyCEkVAADMCEmZAADOCEonAAC-CEqXAADGCEsbAADQCEulAAE4CEwpAAC8AABwAAAKCE6FCE3jCE2lAABiAACcCE5lAAE4AACcCFENCE9VAADeCE_jAAEICFDXCFClAABcAACcAAGkAAAKCFRlCFIFAAE4CFQNCFLVAADeCFNjAAEICFPXAABcAAFEAAAKAAIYAAD0CGFHCF6DCFvLCFgjCFZXAAAyCFblAABCCFfFCFeNAAACAAEgAAB8CFqlCFjVAAAgCFlXAABcCFpFCFoNAAACAACyAABQCFuFCFtNAAACAAC0AABeCF5lCF2jCF1FCF0NAAH8AAAmAABgCF4XAABcAAGkAACcCGEFCGDlCGCNCF_jAAH8CGBXAABcAAFEAAGSAAIYAABqAAD0CJeBCH_HCHgLCGpDCGolCGNfAACECGdhCGQFAAE4CGSVAAAgCGUXAADICGcpCGXZAAA6CGZNAABOCGbjAABCAACOAAEYCGfVAAAgCGhZAADUCGnNCGkjAABCCGmXAADIAACOAAAuAAEaCHPNCG-FCG1jCGuhAAEICGwXAADICGyfAACkCG0lAAH8AAEaCG9lCG4VAAAiCG6fAAGOCG8XAADIAACOAACYCHOlCHBVAAAiCHHfCHEjAACkCHGXAADIAACOCHNhCHKXAADICHMjAAEIAACOAABqAAEaCHfhCHUFCHTlAAE4AAEaCHefCHdlCHYVAAAiCHaXAADICHcjAACkAACOAAEaAAFeAAAuCH-fCH9lCHkDAACECHyFCHnhAAE4CHxNCHqXAADICHsVAAAiCHuZAAD8CHwjAAH8AACOAAAuCH8hCH7NCH2VAAAiCH4XAADICH6jAAEIAACOAAACAAC4AAEaAAAaCI_DCIkFCITNCIQfCIFjAAFgCIHLAAACCIPlCIKhAABqCIMVAAD-CIOXAAHgAACOAACYCISLAAACAAAaCIjhCIgLCIXjAAFyCIflCIafAABqCIcVAADSCIeXAACAAACOAACYCIifAABqAAAaAAAuCI-hCI9NCIyfCIpjAAEICIxlCIsLAAAmCIuVAAGYCIwXAAHgAACOAACYCI8LCI1jAAEICI7lCI4VAADSCI6XAAISAACOAACYAAAaAAAcAADkCJdLCJcfCJPhCJENAAAmCJOFCJHjAACkCJNlCJKVAACUCJMXAACAAACOAACYAAAcCJbFCJaNCJTjAACkCJZlCJWVAAD-CJYXAAHmAACOAACYAAAuAADkAAG4AAAQCKIHCJzDCJuLCJtlCJoFCJlhAAE4CJnNAAACAAAuCJsNCJrhAABOAABYAAAKAAEaCJyfCJxlAACEAAEaAAAaCKHfCKGLCJ_NCJ8FCJ5jAACkCJ7lAAGOAACYCJ-hAAAmAABYCKFFCKEhCKDlAAE4AAEaAAAuAAAKAAAAAADYAAD0CQhdCNeBCMbLCLiNCKlDCKaHCKRFAAACCKTlAAFcCKZXCKWjAAAyCKYVAAC2AAAUAAB6CKcFAAACCKehAAEwCKgjAAF-CKklCKjVAAGAAAHUAABiCK7fCKoFAAD2CKqhAAAmCK0HCKzXCKujAACkCKwlAAFcCKyVAAIcAAAUAAB6CK2jAACkCK6lCK5VAAGKAAHUAABiCLTHCLIFCK_hAABYCLHXCLCjAAD4CLElAAFcCLGVAAAEAAAUAAB6CLShCLRXCLMjAAD4CLOlAAFcCLQVAAGWAAAUAAB6AABqCLZjCLWFAAEyCLYhAAEIAABqCLhlCLgVCLdFAAGECLfhAAGYAABqAAGGAAB-CMEHCLxDCLmlAAFcCLwXCLpjAAAyCLvhCLsfAADYCLuZAAA-AAAWAAC0AAB6CMBhCL0FAABYCL-fCL9XCL4jAACkCL6lAAFcCL8VAAIcAAAUAAB6CMAlAAFcAAHOCMDlAAFcAAEgCMaFCMHhAABYCMNjCMKDAAF-CMMfAACkAADuCMZXCMYlCMTDCMSVAAGAAAEQCMXfCMWVAAGKAAEQAADuAAC0AAB6AAAcCM7HCMelAAFcCM6fCMthCMiFAABYCMsXCMlDAADYCMrNCMojAAD4CMqVAAGWAAAUAAACAAB6CM5NCMwDAADYCM4FCM3XCM0jAAD4CM2VAAAEAAAUAAB6AAEmAAEgAACcCNdDCM-fAADYCNQFCNFjCNCNAAEyCNEhAABYAAAmCNPXCNIhAABYCNONCNNlCNMVAAGEAADmAACcAAAmAAB6CNchCNbNCNUjAAEICNaXCNZlCNYVAAGYAADmAACcAAB6AAAcAAE8AAAQCQgHCPJDCOMLCN5hCNuFCNlNAAACCNnlAAE4CNtXCNqjAAAyCNsZAAA-AAAWAAB6CN4NCNxlAABOCN3XCN0jAAAyCN2ZAAA-AAAWAAB6AAAKCODNCN8FAAACCOClCN_jAABCCOBVAAAgAABuAAB8COLlCOGjAABCCOKXCOJVAAAgAAEQAAB6AAEgCOsfCOdFCOQhAABqCOaNCOZXCOUjAABsCOWVAAAECOYlAACEAAAUAAB6COclAACEAAEgCOrNCOohCOnXCOijAABsCOkVAAIGCOmlAACEAAAUAAB6COqlAACEAAB8AAAKCO-hCO9XCO0FCOxjAADyCOzlAAE4AACcCO8NCO3jAAEICO7lCO6VAAGYAADmAACcAAAKAAB6CPIFCPHNCPGXCPDjAAEiCPFVAAAEAADmAAB6AAAmAABgCP5fCP4LCPhNCPYFCPPhAAAmCPXXCPSjAACkCPUlAAGOCPWVAAAEAAAUAAB6CPahAAAmCPcjAACkCPglCPfVAAGKAABuAABeCPthCPsFCPllAAE4CPrXCPojAACkCPqVAAHYAAAUAAB6AAAKCPvjAACkCP3lCP2XCP1FCP0VAAGKAAEQAAAKAAB6AAC0AAAACQHjCQCFCQBlCP-hAABiCQANAAH8AAGSAAIYCQGNCQFhAAEIAABqAAAKCQfXCQUFCQTlCQMhAAE4CQSNCQRLCQQVAAAEAAE-AAAAAAGSAAGUCQehCQdNCQclCQbLCQaVAAGYAAE-AAAAAAGUAAAKAABqAAB6AAD0CRzHCRylCRXLCQwDCQnjAABCCQrhCQqVAAAgAADgCQvXCQuVAAAgAADgAABWCRKNCQ5jCQ0FAAH8CQ2fAACkCQ4hAAEIAABqCRJXCRAfCQ9FAAGOCQ_VAAGKAADgCRIBCRHVCREhAAGYCRGFAAAEAABqAADgAADYAABWCRWhCRNFAAE4CRVfCRUXCRRVAAGKCRTjAACkAADgAAB6AAFeAAAuCRxfCRaDAACECRmhCRlXCReFAAE4CRkNCRhVAAGYCRjjAAEIAADgAAACAAB6CRwFCRvNCRuXCRrjAAEiCRtVAAAEAADgAAB6AAAuAAC4AAAaAAEaCS9BCSifCSNhCSMlCSBLCR6NAAAmCSAFCR9jAACkCR_VAAGKAADgAAAcCSLDCSINCSFjAAEICSHVAAGYAADgCSKFAABqAAAcAAAQAAEaCShNCSgFCSflCSWDCSTjAAFgCSVVAAHiAADgCSeLCSZjAACkCSdXCScVAAGKAADgAABWAAAQAAEaAADkAAAuCS8DCS7LCS2hCS1lCSsFCSpjAAFyCSrVAAIKAADgCS0NCSvjAAEICSzXCSyVAAGYAADgAABWAAAcAAEaCS6NCS5FAAACAADkAAAuAAAaAAG4AAD0CrQHCZxTCTOdCTHlCTEXAABcCTGVAADwAAAICTNjCTKXAABWCTMVAADgAAAIAACqCYkJCVfBCTSXAADICUchCT3fCTeFCTXLAABgCTZlAAE4CTdVCTcjAABuAACqAAAICTmDCThlAACECTlVCTkjAAE-AACqAAAICT2VCTtLCTqlAAAiCTsjAADmAACqCT1NCT0ZCTxjAAEQCTzlAAAiAACqAADiAAACAAAICURLCUANCT7lAAFYCT_VCT-jAAEQAACqAAAICUCDAAAACUMFCULVCUGlAAAiCUKZCUJjAABuAACqAADiAAAICUQlCUPVAAAiAAAIAAHOCUblCUUFAAE4CUWNAAFYCUaDCUZVAAAiAAAIAAACAACcCVKNCUtLCUsVCUhDAAAACUjFAAAKCUrfCUqZCUnjAADmCUplAAAiAACqAADiAABqAAAICVBfCU2DCU1VCUylAAAiCU0jAAE-AACqAAAICU4FAAAKCVAVCU_jCU-ZCU9lAAAiAAEmAADiAAFyAAAICVJlCVEFAAAKCVIDCVHVAAAiAAAIAABqAACcCVelCVVfCVODAACECVQLAAFaCVUFCVTVAAAiAAAIAAACCVdLCVYDAAAACVcFCVbVAAAiAAAIAABqAAAmAAEgCXLNCWELCVxFCVkDAAACCVwfCVnXAAEuCVvVCVqhAAAmCVslAAAYCVujAADmAACqAAAIAADYCV_DCV-hCV1XAACsCV9VCV4fAAAmCV6lAABOCV8jAAEQAACqAAAIAABYCWDfCWChAAAmAABYAADYCW2DCWffCWQFCWJXAAEuCWLlAACECWPVCWOjAAFmAACqAAAICWehCWTXAADoCWdVCWWjAAEQCWYbAAGoCWcZCWblAACEAACqAABkAAAIAABYCW1lCWqFCWjXAAEuCWpjCWmhAABiCWoVAAAYAAAIAACkCWuXCWthAAHaAABYCW0jCWzVCWyhAAEQAABYAAAIAACkAACcCXKlCXBFCW6XAAEuCXAjCW9hAABiCW_VAAAYAAAIAAF-CXJhCXIjCXFXAAEUCXHVAAEQAAAIAAF-AABYAAEWCYJFCXqhCXjLCXYDCXRXAACsCXTlAAE4CXXVCXWjAAF0AACqAAAICXifCXbXAAH-CXhVCXelAAE2CXgjAADmAACqAAAIAADYCXllAAE4CXpDCXofAABqAACcAAEWCYCLCYBlCX2DCXvXAACsCX1jCXyfAAB-CX0VAAE0AAAIAACyCX6XCX5fAAHkAADYCYAjCX_VCX-fAADmAADYAAAIAACyAAEgCYIlCYHDCYGfAACEAAAmAAEwAAEgCYXDCYWlCYNfAACECYVLCYQXAACsCYUhCYTVAAE0AAAIAABYAAD2AAHoCYjLCYijCYhfCYcVAADmCYglCYfXAAFwAAAIAAAOAADYAAEyAAACCZIBCZHlCYoXAADICZGjCY3fCYsDAAB-CYyhCYvFAABiCYxVAAAiAAAICY2NCY1VAAAiAAAIAAAuCY_hCY6FAABiCY-LCY9VAAAiAAAIAAAaCZFLCZENCZDVAAAiAAAIAAAuAAAaAACIAAEaCZwlCZdDCZUFCZNfAACECZPhAAE4CZTLCZSNAAACAAAuAAAaCZcNCZXfAACECZbLCZahAABOAABYAAAaAAAKCZnFCZmLCZlfCZihAAE4CZkNAAGOAAAuAADYAAAACZvLCZuNCZtfCZshAAAmAABYAADYAAAKAAAAAAEaClHJCecdCbvLCacNCaHDCZ4fAAAaCZ6hAAAuCZ8lAACgCZ-BAAAACaAFAAACCaGVCaFXCaEjAACGAACqAACAAAAOCaPBCaKFAAAKCaMfAAAaCaOhAAAuAABqCaRfAAAaCaZFCaUlAAGgCaYXCaXjAAEcAACqAAHgCabhAAAuAABqCaoBCaflAAFcCanhCaiDAAAACakFAABYCamfAAAaAAHOAAEgCbYhCa3FCasDAAC4CaulAAE4Ca2VCaxfAAAaCa1XCa0jAADyAACqAAHgAAAOCbFDCa6lAACgCbEVCbDXCa-fAAAaCbCbCbBjAACGAACqAAD6AADEAAAOCbHfAAAaCbXVCbWjCbVXCbUbCbTZCbSlCbRnCbQpAABwAAHCAAGsAAHOAAD8AAD6AADEAAFgAAD-CbulCbbDAACgCbdfAAAaCbtFCbsXCbrbCbqjCbpVCboZCbnnCbmpAABwAAEeAABKAAHyAAH0AAEIAAHwAAH2AABqAAEgCddfCcQDCbzlAACECcBNCb2BAADYCb4FAAFeCcAVCb9XCb8jAABsAACqCb_hAAAuAACAAAAOCcPhCcEBAADYCcGFAABqCcOVCcNXCcMbCcLjAABsAACqAAD6AADEAAAOAAEgCcgBCcXhCcUFAABYCcWNAAAuAAACCcdNCcaFAAAKCcclAAFcAAEmCcflAAFcAAEgCdIFCcrhCcklAAE4CcqVCcpXCcojAADyAACqAAHqAAAOCc3NCc2VCc1XCc0bCcxjAAEcCczlAAGgAACqAAEOAAHqAADSCdHVCdGXCdFbCdEjCdDZCdClCdBnCdApAABwAAEeAABKAAEgAADUAAEIAAEOAAHqAADSCdcNCdLhAAAuCdbVCdaXCdZZCdYbCdXjCdWlCdVnCdUpAABwAAEkAAC-AAEmAAFyAAEOAADUAAHqAADSAAACCd_NCdiBCdhlAAFcAACcCd4DCd3lCdmFAAGgCdohAAAuCd2VCd1ZCd0XCdzbCdyjCdxnCdwpAABwAACSAACKAACkAACQAACaAACMAACUAACcCd8FCd7lAAGgAACcCd-hAAAuAABqCebhCeEFCeDlAAE4AACcCeIBCeHlAAFcAACcCeaDCeZVCeYXCeXbCeWjCeVZCeUlCeTnCeSpAABwAACSAACKAACcAAD8AACkAAD6AADEAAD-AAACAAAmChoNCflLCfElCenfCeihAAAmCekBAAFaCemFAAGOAABYCethCeqBAAFYCesDAABOAADYCe5BCe0VCexDAAAACezFAAAKAABqCe2DAAAACe4FAAAKAABqCe_jCe-DCe9FAAACAABYAADYCfDDCfCFAAACAABYAADYCfkVCfjXCfijCfRfCfKDAABsCfMBAAIOCfOFAAIQCfQhAAAmAABYCfXhCfUBAAEKCfWDAAIEAADYCfdBCfaDAAAACfcFAAAKAABqCfhDCfgFAAACAABYAADYAACqAABcAAAOCgxfCfwDCfplAACECfvVCfuXCftjAABsAACqAABcAAAOCgOBCf7hCf0lAAFYCf6VCf5XCf4jAAEKAACqAABcAAAOCf9FAAAKCgNVCgMXCgLZCgKbCgJjCgIlCgHnCgGpAABwAAEkAAC-AAEmAAFyAAEoAADOAAIAAADMCgwVCgvjCggFCgfXCgUhAADyCgebCgdZCgclCgbnCgapAABwAAEMAADWAAEWAADUAAEOAAHqCguhCgtXCgsbCgrZCgqlCgpnCgopAABwAAEMAADWAAEWAADUAAEOAAHqAABYAAF-AADSChnVChKBChJjCg4hCg3XAAEKAABoCg6FAAAKChIDChHXChGbChFZChElChDnChCpAABwAACSAACKAACcAAEEAAECAABoAABqAACkChmDChlXChkjChjbChaFChRhAADyChZZChYlChXnChWpAABwAACSAACKAACcAAEEChiZChhlChgnChfpAABwAACSAACKAACcAAEEAAECAACkAABoAADYAAAkCjshCiFFChslAAE4CiEVCh9fChwDAABqCh2BCh1XCh0jAADyAACqAABcCh8LCh7XCh6jAADyAACqAABcAAEWCiDLCiCXCiBjAADyAACqAABcAACcAAAOCjBBCiafCiNlCiKDAACECiMLAAFaAAACCiZVCiYXCiTDCiSjAABsAACqCiXLCiWjAAIOAACqAAACAABcAAAOCiuDCidLAAAACitVCisXCirZCiqbCipjCiolCinnCimpAABwAACSAACKAACcAACkAAECAAEEAABoAAAkCjALCi_VCi-jCi9XCi8bCi7ZCi6lCi5nCi4pAABwAAHCAAGsAAHOAAG2AAHAAAHGAAFgAAG0AAACCjXfCjWlCjFDAACECjVLCjUVCjTXCjSZCjRbCjQjCjPnCjOpAABwAAHEAAGCAAEyAAD6AAD8AADEAAD-AAACAAHoCjrDCjqLCjpVCjojCjnXCjmbCjlZCjklCjjnCjipAABwAAHEAAGCAAHoAAD8AAD6AADEAAEyAAD-AAD2AADYCkcBCkFfCkElCkDjCjyDAAB-Cj0LAAFaCkCFCkBVCkAZCj_bCj-XCj9nCj8pAABwAAEeAABKAADsAAEqAABIAADeAAACAAEIAAEgCkbLCkaVCkZjCkKDAAAACkYFCkXXCkWbCkVZCkUlCkTnCkSpAABwAAEeAABKAAEgAABIAAEqAADsAABqAAEIAADeAAAmClGFCkzDCkylCkhfAACECkxLCkwVCkvXCkuZCktbCksjCkrnCkqpAABwAAEeAABKAAEIAAEqAABIAADsAADeAAAmAAEgClFLClEVClDXClCZClBbClAjCk_lCk-nCk9pAABwAAEeAABKAAEgAAEIAAEqAABIAADsAADeAAEwAABYCpNdClSBClLlAAFcClRVClQjClPXAAD4AAB6AACqAAAOCm2fClzhClyVClhDClYFAABqClgNClfXClcjAABsClelAACEAACqAAB6AAAKClxLCluFClllAAE4CltZCloNAAAmClsXClrjAADyAACqAAB6AAByClwNAAAmAAAKAAAAAAAoCmfFCmMNCmLVCl-DCl9XCl6jAABsCl8lAACEAACqAAB6CmKLCmJZCmIXCmHbCmEjAAIQCmGlAAGOAACqAAB4AAB6AAByAAAAAAAoCmelCmdXCmQDAACECmcbCmbVCmaZCmZjCmYnCmXpAABwAAEeAABKAAEIAAByAAAoAAB4AAB6AAEgCm1NCm0lCmjDAACECmzLCmyVCmxZCmwXCmvbCmujCmtnCmspAABwAAB2AAB0AABaAAB4AAB6AAByAAAoAAAAAAB8AAAKComDCnphCnULCnTVCnGFCm9lAAE4CnFZCnANAAACCnEXCnDjAADyAACqAAB6AAByCnSNCnRZCnQXCnPbCnMjAAIECnOlAABOAACqAAB4AAB6AAByAAAKAAAoCnoVCnnjCnaFCnZlAABiAACcCnmXCnlbCnkZCnjlCninCnhpAABwAACSAACKAACcAAByAAB4AAB6AACkAAAoCoRFCn-NCntLAAACCn9VCn8jCn7XCn6bCn5ZCn4lCn3nCn2pAABwAACSAACKAACcAAByAAB4AAB6AACkAAAoCoQjCoPVCoOLCoNXCoMbCoLZCoKlCoJnCoIpAABwAAEeAABKAAEgAAByAAB4AAB6AAAmAAAoAAEIColNCokLCojVCoijCohXCogbCofZCoelCodnCocpAABwAAB2AAB0AAB8AAByAAB4AAB6AABaAAAoAABgAAAKCpMLCpLjCpKlCo7FCoshAABiCo6NCo5VCo4ZCo3bCo2XCo1nCo0pAABwAAH6AAGuAAB6AAB4AAByAAAoAAGSCpJNCpIVCpHZCpGnCpFpCpEXCpDbAABwAAB4AAB6AAH6AAGuAAByAAAoAAAKAAIYAAFGAAAACrPlCrOjCqLfCpSDAAB-CpohCpVFAABiCpjBCpiVCphZCpgbCpfXCpenCpdpAABwAAEYAACiAAB6AAB4AAByAAAoCpnLCpmNAAAmAAAKAAAACqKNCp5LCp4VCptFAAGOCp3ZCp2nCp1pCp0XCpzbAABwAAB4AAB6AAEYAACiAAByAAAoCqJBCqIFCqHVCqGZCqFbCqEXCqDnCqCpAABwAAEYAACiAAB6AAB4AAByAAAoAAC4AAAAAAAuCrNLCq4NCqfhCqeXCqRDAABOCqTFAABiCqdbCqcnCqbpCqaVCqZZAABwAAByAAAoAAEYAACiAAB4AAB6Cq3VCq2ZCq1nCqsDCqlFAAACCqrpCqqXCqpbAABwAAB4AAB6AAEYCq0BCqzXCqybCqxpAABwAAEYAAB4AAB6AADYAACiAAByAAAoCrMhCq7FAABiCrLBCrKDCrJVCrIZCrHbCrGXCrFnCrEpAABwAAEYAACiAAB6AAB4AAByAAAoAAFeAAAKAAAuAAAaAACIAAEaC3cBCxvDCuUhCsPJCrafCrXFAABqCrZNAAGSAAAcCrcLAAAACsOjCrtTCrkVCrhNAAEQCrjFAABuAAAcCrslCrrXCroNAAEUCrqFAACAAAAcAAAIAAAOCrzdCrwFAABYCryNAAAuAAAcCsNVCsMbCsLXCsAFCr_ZCr-lCr9nCr8pAABwAACSAACKAACcAAEECsKNCsJZCsIlCsHnCsGpAABwAACSAACKAACcAAEEAAAcAABoAAECAAAkAACkCtFdCsoTCsTfAADYCsfLCsaVCsXjAADgCsZlAADwAACqCseXCsdlAABcAAAOAAAICsnjCsiVAADgCsmlCslXAABWAAAIAAAOAACkCtEVCsrfAADYCsxLCsuFAABYCswNAAEwAAAcCtDjCs0FAABYCtCNCtBXCtAbCs_ZCs-lCs9nCs8pAABwAACSAACKAACcAAByAAB4AAB6AAAcAACkAAAoCtjTCtijCtRfCtKFAABqCtMVAAE-CtQlCtPXAAFCAAAIAAAOCthLCtYVCtVFAABuCtXNAAHsAAAcCtglCtfXCtcFAACACteNAAISAAAcAAAIAAAOAAAaAACICuTVCuSjCt3fCtoFAABqCt2NCt1XCt0bCtzZCtylCtxnCtwpAABwAAEYAACiAAEaAAByAAB4AAB6AAAcCuRLCuQbCuPXCuEFCuDZCuClCuBnCuApAABwAAEYAACiAAEaAAByCuONCuNZCuMlCuLnCuKpAABwAAEYAACiAAEaAAByAAAcAAB6AAB4AAAaAACIAAAoCwmNCvdFCuYJAAAKCu8dCunTCucfAADYCueLAAACCuiVCuhjAADgAACkCumlCulXAABcAAAIAAAOCu7VCuqLAAACCusfAADYCu6jCu5XCu4bCu3ZCu2lCu1nCu0pAABwAACSAACKAACcAAByAAB4AAB6AACkAAAoCvITCvHjCvEfCvBVAAE-CvDXAAFCAAAICvGLAAACAAAaAACICvcVCvbjCvMLAAACCvafCvZXCvYbCvXZCvWlCvVnCvUpAABwAAEYAACiAAEaAAByAAB4AAB6AAAaAACIAAAoCwDdCwCjCvpTCvifAADYCvkVAADgCvoLCvnXAABWAAAIAAE8CvvJCvsLAAAACvufAADYAAE8CwBVCvyfAADYCwALCv_ZCv-bCv9XCv8lCv7nCv6pAABwAAC8AAFIAAE4AAB6AAB4AAByAAE8AAAoAAHWCwlJCwQTCwPjCwMfCwJXAAFCCwLVAAE-AAAICwOLAAAAAAE8AAHWCwkVCwjjCwULAAAACwifCwhXCwgbCwfZCwelCwdnCwcpAABwAAC8AAFIAAE4AAFKAADQAADGAAE8AAHWAAFMAADkCxuFCxtjCw-TCwzdCwsfAADYCwuVAADgCwylCwxXAABWAAAIAAAOCw9JCw6fCw3VAAE-Cw5XAAFCAAAICw8LAAAAAAAmAAAuCxYdCxFJCxCLAAAACxEfAADYAAAmCxXVCxIfAADYCxWLCxVXCxUbCxTZCxSlCxRnCxQpAABwAAEeAABKAAEgAAByAAB4AAB6AAAmAAAoCxsJCxrVCxcLAAAACxqfCxpXCxobCxnZCxmlCxlnCxkpAABwAAEeAABKAAEgAABIAAEqAADsAAAmAADeAAAuAAEIAAAcC3bLC1QfCyvJCx4hCx1NAAAmCx3FAABgAAAcCyUNCx7FAAAKCyTjCyCTCx_VAADmCyBXAAFwAAAICyEdAAAaCySVCyRXCyQbCyPZCyOlCyNnCyMpAABwAAC8AAFIAAE4AAFKAADQAADGAAFMAAHWCyujCybTCyYVAADmCyaXAAFwAAAICyddAAAaCytFCysVCyrXCyqbCypZCyolCynnCympAABwAAEeAABKAAEgAABIAAEqAADsAADeAAAcAAEIC0FdCzYTCzDFCy6VCy1jAADgCy3NAAD2Cy5hAABYAAEICy8NAAD2Cy-hAABYCzClCzBXAABcAAAIAAAOCzPhCzKVCzHjAADgCzJNAAAmAAAcCzOXCzNlAABcAAAOAAAICzXjCzSVAADgCzWNCzVXAABWAAAIAAAcAAHWCzuNCztVCzcFAAD2CzehAAAmCzsjCzrZCzqbCzpXCzolCznnCzmpAABwAAC8AAFIAAE4AAB6AAB4AAByAAHWAAAoCzyhCzxFAABYAAAcC0EjC0DVC0CFC0BXC0AbCz_ZCz-lCz9nCz8pAABwAAEeAABKAAEgAAByAAB4AAB6AAAcAAAoAAEIC0lTC0YhC0XlC0OXC0LFAACAC0NNAAAmAAAcC0WjC0VVC0SFAABuC0UNAAAmAAAcAAAIAACIAAEaC0kFC0jNC0ijC0dVAAHuC0hlC0gXAAGmAAAIAAAOAACIAAAuAADkC07hC06VC05jC0qNAAAmC04FC03XC02bC01ZC00lC0znC0ypAABwAAEYAACiAAEaAAByAAB4AAB6AAAcAACIAAAoC1PNC1OVC1NFC1MjC1LXC1KbC1JZC1IlC1HnC1GpAABwAAEYAACiAAEaAAByAAB4AAB6AACIAADkAAAoAAAuC2aFC1zdC1yjC1ZTC1WVAADgC1YXAABWAAAIC1fJC1cNAAAKC1ehAABYAADuC1xVC1ihAABYC1wNC1vZC1ubC1tXC1slC1rnC1qpAABwAAF8AAF6AACEAAB6AAB4AAByAADuAAAoAAGIC2DTC2CJC2BjC1-hC15VAABuC19XC18lAACAAAAOAAAIC2ANAAAKAADuAAGIAAG4C2ZJC2YVC2XjC2INAAAKC2WhC2VXC2UbC2TZC2SlC2RnC2QpAABwAAF8AAF6AACEAAGyAAGqAABUAADuAAGIAAGwAAG4C3aNC25dC24jC2jTC2gVAADgC2iXAABWAAAIC2nJC2mhAAAuAABqC23VC22hC21ZC20bC2zXC2ylC2xnC2wpAABwAAF8AAF6AACEAAB6AAB4AAByAABqAAAoAAGIC3FTC3EJC3DhC3CjC2_VAAEQC3BXAAEUAAAIAAGIAABqAAG4C3ZVC3YjC3XJC3WhC3VXC3UbC3TZC3SlC3RnC3QpAABwAAF8AAF6AACEAAGyAAGqAABUAABqAAG4AAGIAAGwAAAcAAAQC9yJC5dTC4WdC3xjC3iVAADgC3mLC3lXAABWAAAIC3wDC3rNC3qXAABWAAAIC3vlC3uXAABWAAAIAAAOAAAQC4VlC30XAABcC4ILC3_NC34fAAAaC3-DC37FAAACC39hAAAuAADyAABsC4HFC4GhC4DDAAC4C4FfAAAaAABsAACyAAAcC4UDC4TfC4OhC4NVAADwAAAIC4SFC4RNAAFeAACyAADyAACkAAAQAACqC5CLC4vNC4ujC4jfC4chAAAmC4iFC4fXAAFwC4hVAADmAAAIAABYC4tDC4qhC4nXAAEUC4pVAAEQAAAIC4sFAAACAABYAADYAAIUC5BFC5AhC4_jC44DC41XAAF4C43VAAF0AAAIC4-fC47VAADmC49XAAFwAAAIAADYAAIUAAFsAAAcC5cDC5VNC5UfC5TjC5MFC5JXAAFqC5LVAAFmAAAIC5ShC5PVAAEQC5RXAAEUAAAIAABYAAIUAAFiC5bFC5ahC5ZfAABqAAFiAAFsAAAcAAAQC73dC7IDC6lFC6kVC51NC5kLAAACC5mfAAFeC50ZC5zjC5ybC5xXC5wlC5vnC5upAABwAACSAACKAACcAADIAADcAACkAAFOC6JhC6IZC55LAAC4C57fAABqC6HjC6GbC6FXC6ElC6DnC6CpAABwAACSAACKAACcAADIAADcAACkAAFOC6jjC6iZC6hnC6WLC6VXC6UbC6TlC6SpAABwAAEeAAEgAADcAADIC6gfC6fXC6ebC6dlC6cpAABwAAEeAAEgAADcAADIAAAmAABKAAFOAAEIAAFQC7HNC6ohAAAuC7GVC7FjC7EZC63LC62XC61bC60lC6znC6ypAABwAAC8AAFIAAE4AADcAADIC7DfC7CXC7BbC7AlC6_nC6-pAABwAAC8AAFIAAE4AADcAADIAAE8AAFOAAHWAAFQAAAcC72LC7LfAAAaC7hNC7gjC7fVC7eZC7RhAAAuC7dFC7cXC7bbC7alC7ZnC7YpAABwAAF8AAF6AACEAADcAADIAABqAAFOAAFQAAGIC71FC70hC7zXC7yVC7xZC7wjC7vbC7ulC7tnC7spAABwAAF8AAF6AACEAADcAAGIAAFOAAFQAADIAADuAAAcAAAQC9DDC8gFC8fVC8ejC8dZC8MLC7_NAAACC8LhC8KXC8JbC8IlC8HnC8GpAABwAADaAAFkAAFcAADcAADIAAFsC8cfC8PhAABqC8bNC8aXC8ZbC8YlC8XnC8WpAABwAADaAAFkAAFcAADcAADIAAFsAAFiAAFOAAIUAAFQC9CNC9BhC9AVC8_XC8-ZC8xLC8wbC8vjC8ulC8tnC8spAABwAADaAAFkAAFcAAIUAADcC89fC88bC87jC86lC85nC84pAABwAADaAAFkAAFcAAIUAADcAAFiAAFOAADIAAFQAABYAAAcC9xLC9wfC9bNC9aVC9ZjC9KhAAAmC9YFC9XZC9WXC9VbC9UlC9TnC9SpAABwAADaAAFkAAFcAADcAADIAAFOAABYAAIUAAFQC9vFC9uVC9thC9sXC9rZC9qbC9pjC9olC9nnC9mpAABwAADaAAFkAAFcAAIUAADcAAFOAADIAAFsAAFQAAAcAADYAAAQAAD0"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03530
