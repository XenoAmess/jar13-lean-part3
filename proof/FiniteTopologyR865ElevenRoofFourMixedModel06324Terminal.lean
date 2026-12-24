module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel06324MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1984, 2016, 2016, 1664, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 168, 176, 257, 258, 324, 328, 336, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [129], [130], [258], [257], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨458, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨32970, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49164, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨602, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3642, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4500, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53268, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101524, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨37012, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134036, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨65062, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2129932, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2142790, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2145830, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨18624, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2654228, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2662982, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨6154, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2097420, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6291468, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16652, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4194444, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210700, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨13856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨22802, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨19781, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨585285, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4746821, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨425, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17413, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨582181, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨18533, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨5536, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨5129, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3269, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2100549, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2666053, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2130949, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨6827589, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨6824965, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨2163717, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨10816, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨396288, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359562, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228384, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨655776, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨7867973, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2362373, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨6815764, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2228229, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393642, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2379786, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2383882, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7505, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2359834, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2359488, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4401, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20682, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨524692, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660, ⟨[(2,6), (4,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21066, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨24778, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393312, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨33925, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2261098, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2392074, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨706656, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4343904, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨5509, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2359302, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨533893, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1639813, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨393219, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2246752, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2377728, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨4434, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228512, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2359616, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨17696, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨50282, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2394112, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34080, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨17568, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨18752, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨35136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4456768, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228419, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3370, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4325699, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨569, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33801, ⟨[(0,7), (3,7), (0,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9225, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨66585, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨789513, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4459529, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1313801, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8653849, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨14266368, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨32908, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨65692, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8388764, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3238, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨34826, ⟨[(1,7), (3,7), (1,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10250, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67610, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786442, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4456458, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8405020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310730, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8650778, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2232593, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨54289, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17603, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨34115, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4342784, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨81948, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨20492, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24588, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨411653, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2262016, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨399369, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨428041, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403465, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨460825, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655369, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325385, ⟨[(0,7), (3,7), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179657, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519705, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2245632, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨6249, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34921, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10345, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨67705, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2363666, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4330496, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2396178, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨55314, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325536, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411936, ⟨[(2,6), (3,6), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨10485788, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2359397, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4474880, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨786537, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4456553, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1310825, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8650873, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨2231302, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨4456611, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4456739, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨658442, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4328458, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2359459, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨18438, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1182730, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8522778, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18595, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨398346, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨427018, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨402442, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨459802, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6435, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18723, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨2246659, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4331523, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4343811, ⟨[(2,6), (3,6), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4462592, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33898, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9322, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66682, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2228326, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨655466, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179754, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8519802, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4325482, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2376707, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4473859, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2393091, ⟨[(2,6), (3,6), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨18698, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2097478, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨4456582, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨573460, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1103392, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨4472838, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨786450, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791648, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨16933, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨68056, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2231488, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨427200, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨410944, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨16710, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨17510, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427142, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨410630, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨460096, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1311552, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨8651072, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨403264, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨786752, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1310738, ⟨[(1,7), (4,7), (1,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402450, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨398656, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨427328, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨393382, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨3529, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨409894, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨34950, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨428192, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17673, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨399648, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4328582, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨655749, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨6534, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨428165, ⟨[(2,6), (3,6), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393673, ⟨[(2,6), (3,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2100518, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨67904, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨8523072, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨1183552, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨1182738, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10258, ⟨[(1,7), (4,7), (1,9), (4,9)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨658752, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4328768, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨6464, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9640, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨67000, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2362528, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨393413, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨409925, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2097445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2261001, ⟨[(2,6), (3,6), (0,7), (3,7), (0,10), (2,10)], [68, 264, 272, 320, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AwSHAUjDAJ6lADlXAA8BAAHVAABsAAJjAACeAARRAAMNAAAKAAOdAAF2AAQrAABgAAEQAA1LAAYFAAVdAAFCAAXrAACYAAEQAAqJAAbNAAACAAjrAAefAACQAAgtAADkAAidAACiAAD0AAltAADkAApdAAoZAAAqAAEcAAD0AAsNAAACAAyrAAvdAACiAAxZAAAqAAASAA0ZAAAqAAAWAA7dAA4FAAFCAA6rAACiAACmAACqACaFAA_dAAFCABBrAACYABZPABERAAAAABKjABHVAABeABJLAAGqAACqABSJABNfAADUABRVABQLAADaAACmAAD-ABUfAADUABYVABXLAADaAACmAAD-AB3VABcjAABeAB2LABfNAAA6ABxJABibAADeABknAADiABmpAADoABoZAAAqABqfAADcABshAADgAButAADkABwvAADqAADSABzZAAAqAB1RAAC-AADsAABiACZjAB-NAB7RAAAKAB9LAACKAACqACSJACRLACCZAAAqACEbAADeACGnAADiACIpAADoACKfAADcACMhAADgACOtAADkACQvAADqAADSAACyACUZAAAqACYLACXfAADcAADuAACyAAEQACoRACdNAAAKACjVACgjAABeACirAABgAABuAClrAABgACndAAF2AABEADUVACrjAABeADHJADGrACvfAACQAC9LACyNAAA6AC0dAACiAC2nAADiAC4bAADeAC6pAADoAC8PAAHYAAG6AC_dAACiADBnAADiADFPADETAAB4AAGGAABkAABuADTrADQPADLdAACiADNfAACQADPZAAAqAAASADSZAAAqAAAQAABuADYrADXdAACiAABEADiJADhLADgjADdNAACKADffAADcAABUAABuAAHeADkZAAAqAAAWAGjNADoRAAAKAFQFAEjLADsBAAACADujAACKAEGdAD7JADyPAAE0AD0rAACYAD2VAAGSAD4tAAA0AD6ZAAD4AAEcAD9PAAE0AD_rAACYAEBVAAGSAEDtAAA0AEFZAAD4AADsAEIrAACYAEiVAEdJAEMPAAE0AEOnAADiAEQpAADoAESZAAFeAEUbAAFiAEWfAAFgAEYhAAFkAEatAADkAEcvAADqAADSAEfPAAE0AEhZAAFeAADsAAEQAElPAAE0AEnrAACYAFPjAFCVAErdAAGWAEtBAACeAE_JAEwbAAFOAEynAADiAE0pAADoAE2ZAAFKAE4fAAFMAE6hAAFQAE8tAADkAE-vAADqAADSAFBZAAFKAAB8AFOdAFJJAFGtAAA0AFIZAAD4AABKAFLtAAA0AFNZAAD4AABKAACqAABiAF6BAFTLAAACAFVjAACeAFrVAFiJAFhrAFafAACQAFcdAAFwAFenAADiAFgPAAB6AABkAACmAFmPAFlrAAB6AACmAFqrAFpZAABMAAAQAABiAF5rAFuPAAB6AF0JAFzdAFyZAAByAABKAACqAF4ZAF3dAAByAACqAAAQAACmAGeLAGPVAF-jAACKAGIJAGHrAGCfAACQAGEnAADiAGGPAAB6AAG6AABuAGKZAAFeAGOrAGNPAAB6AAAQAAAWAGRjAACKAGdrAGUPAAB6AGYJAGXnAADiAAG6AGcZAGbnAADiAACAAAAQAABuAGiPAGhrAAB6AAHeAACGAHZFAHSdAGnrAACYAHBVAGqBAABEAGsRAAAwAGujAAGWAG8JAG1PAGytAAAyAG0fAAAIAAC2AG3tAAA0AG7LAG6fAAAIAAC2AABiAG-tAAA0AHAZAAD4AADsAHDRAAAwAHPjAHGtAAA0AHKJAHJfAAAIAAC2AHMBAACeAHOZAAD4AAB2AHRtAAA0AAHQAHUrAACYAHYPAHXRAAAAAAC0AAAkAIPBAHcjAACeAHoRAHlVAHgLAAC6AHirAABgAHkdAAG0AACgAHnLAAC6AAA6AH6VAHzJAHydAHtrAAFwAHxLAHwZAABMAAHSAACmAAC0AH5dAH2rAAFwAH4ZAABMAAAWAAC0AIOLAIDJAIArAH_tAADkAAHQAICtAADkAAHQAIJrAIIdAIHZAAByAAHSAAC0AINZAIMnAADiAAHOAAAWAAA6AJnVAJERAJBjAIiLAIVrAABgAIXPAABwAIdJAIabAAFOAIcdAACqAAAkAIffAACwAIhZAAFKAAAYAI4JAIlrAABgAInbAAFOAI3dAIqtAADkAIsnAADiAIupAADoAIwZAAFKAIyfAAFMAI0hAAFQAI2vAADqAADSAABIAJAdAI7rAABgAI9tAADkAI_nAADiAABqAABIAJDrAABgAABuAJUjAJRJAJQdAJJrAAEQAJLtAADkAJNbAAFOAJPZAAFKAAHSAAC0AJTZAAFKAAHSAJmrAJldAJeJAJZnAADiAJdPAJcZAAByAAHSAAG6AJiPAJhZAAByAAHSAJkZAAByAAAQAAC0AABuAJxRAJqrAABgAJwPAJvjAJuLAABwAAA6AABuAABOAJ5dAJ4rAJ3PAJ2ZAAByAAHSAABOAABQAAA8AP8NAMrXAJ-RAAAKALKLAKBVAAA6AKxFAKEdAAFCAKijAKHBAAACAKJPAAE0AKLrAAFmAKdJAKObAADeAKQZAAAqAKSfAADcAKUhAADgAKWnAAFoAKYpAAFqAKatAAFuAKcvAAFsAADSAKfZAAAqAKhfAADcAADuAKkfAADcAKsJAKnBAAACAKrrAKqtAAAuAAD0AAD-AKuBAAACAKwZAAAqAADuAKzBAAACAK_jAK4PAK3dAAAkAABEAK8JAK7fAADcAACMAK-ZAAAqAAAQALDPALCdAAAkAABEALHJALGfAADcAACMALJZAAAqAAAQAL-FALNPAAE0ALPdAAFCAL9VALsjALTBAABsALnJALWrAAE2ALYbAADeALapAAFEALcZAAAqALefAADcALghAADgALinAAE8ALktAAE-ALmvAAFGAADSALprAAE2ALrZAAAqAAB8AL8rALvBAABsAL3JALyfAAAeAL0bAADeAL2tAAAuAAEiAL5fAAAeAL7ZAAAqAAB8AABiAACqAMQBAMBVAABsAMJjAMIdAMFPAAAkAMHZAAAqAABKAACqAMNPAMMdAAAkAACqAMPZAAAqAABKAMqPAMTdAAAkAMpVAMmJAMdjAMYbAADeAMafAAAGAMcTAAAMAAGGAMlrAMgbAADeAMifAAAGAMkTAAAMAAGGAABuAMoZAAAqAAASAABEAACGANrFANQdAMvRAAAKAMxPAAE0AM9LAM0VAAGSAM8jAM3rAAFmAM5BAAACAM7fAAAIAACuAABeANLjANIVANBBAABEANDrAAEQANFZAAD4ANHtAAA0AAFcANKfAAAIAACwANPrANOfAAAIAAGyAABiANqrANTRAAAKANfLANWjAAFmANeVANZfAAAeANbBAAACANdtAAAuAAEqAABeANhPAAE0ANpVANojANlBAABuANntAAAuAAEqAAEkAACqAACiAOpBANuLAAACAOejAODVANyfAADEAN8dAN1ZAABMAN5JAN4tAAD0AAFcAN7PAADwAAAYAOAJAN_tAAEKAAEqAOCZAABMAAAUAOFRAAAKAOLPAOKdAOJfAAAGAACwAACqAOXJAOWdAOVZAOUfAORTAAAMAOTrAAHgAAHYAACwAABKAACqAOdZAOcdAObnAAEIAACAAACqAAAQAOoVAOhRAAAKAOlPAOkdAADwAAEkAOnZAABMAAG2AABeAPdVAPALAO5jAOufAAFgAOwZAAFeAO0JAOztAAFuAAFcAO4dAO3PAACyAAAYAAAUAO_dAO8PAACyAO-fAACsAAG-AAD8APcPAPLdAPERAAAEAPKrAPHZAAB-APJjAAEQAAG2AAHeAPNRAAAEAPbrAPajAPRfAAAGAPVZAPUtAAEcAAEqAPZJAPYTAAAMAAGGAAASAAD8AACiAACGAP7rAPsPAPrdAPqjAPjLAABiAPlRAAAEAPnZAAB-APpfAAAGAACwAABeAABEAP6LAP5jAPwRAAAKAP0JAPzfAACOAACMAP4ZAP3nAAFoAACAAAAQAABeAACGAABoATAXARJRAQGFAQBdAAAwAQDPAAAAAQFrAAAsAAB6AQcBAQJVAABsAQZjAQMLAAC6AQOZAAAqAQQdAAF2AQWJAQTbAADeAQVnAAEIAAGEAQYfAADcAAAUAQbLAAC6AACKARCVAQfLAAC-ARBjAQ4JAQjdAAF2AQlbAADeAQnpAAFEAQ3rAQqfAADcAQsZAAAqAQunAAE8AQ2TAQxhAADgAQztAAE-AQ1vAAFGAADSAABGAAEoARArAQ7dAAEQAQ9fAADcAQ_ZAAAqAAAUAAEoAACKARGrARFdAAF2AABEARIfAADcAABUAR_FARmVARNBAABsARRjARQrAAE2AACoARfPARaJARVfAADUARXdAAFCARZLAADaAACKARcfAADUAReLAADaAACKARlrARidAAFCARktAAAuAAC4AAB6AR8jARpdAAFCARxPARsfAADUARwLARvtAAAyAAC4AACqAR7rAR0BAABuAR6LAR3fAAAeAR5tAAAuAAC4AACqAAB6AR-dAAFCAAGOASvjASSVASDBAABsASJJASIrASHtAAE-AAC4AACoASRrASMZAAAqASQPASPdAAEQAAASAAAQAACoASeBASXJASWtAAEKAAC4ASZZAAAqASdrAScdAAFWAAASAAAWASurASrPASiLAABiASqdASlZAAAqASnbAADeASpfAADcAACwAABEAStZAAAqAACWAACoAS7VASyBAABsAS6rAS5PAS4LAS3dAACyAAHcAACKAAHaAABuAS_rAS-ZAAAqAAGmAACoAT2RATHFATEdAAAwATGPAAAAAAAkATbBATKLAAC6ATajATZVATOdAAG0ATYrATRfAADEATTZAABMATXJATWtAAEKAAEqAAAUAACiAAA6AACKATvVAToLATlPATgdAACqATkjATjrAABiAACiAAD8ATndAACqAAAkATujATtdATsrAAEQAAEoAABIAACKAT1rAT0jATzLAACmAAA6AABeAABoAUSjAURrAT-FAT9dAT8fAAAIAAC2AAC0AUIBAUDVAUCfAADEAAC2AUHLAUGtAAEKAAC4AAA6AUQdAULVAAEQAUPPAUOLAABiAAA6AABOAAC0AACoAUiVAUhdAUYFAUXfAAAIAAC2AUgLAUdBAUcZAABMAAHSAUfPAACyAAHaAACKAAC0AABeAhFFAb-BAYbVAVuRAUpdAAAwAUrPAAAAAUtrAAAsAVTXAVMNAU1lAUyjAABeAU0LAAA6AABiAU3LAAA6AVLjAU6ZAABMAU8fAAC2AVKJAU_hAADIAVBnAAEIAVDtAAEKAVFvAAEOAVHbAADGAVJpAAEMAADSAAEeAABiAVSlAVPjAABeAVRLAAC6AABiAAB6AVtlAVsNAVXLAAC6AVrjAVaZAABMAVcfAADEAVqJAVfhAADIAVhnAAEIAVjtAAC4AVlvAAEOAVnbAADGAVppAAEMAADSAAEgAABiAAAkAACiAVwdAABEAXEXAWPlAV0jAABeAV2rAABoAWOLAV5NAAA6AV7PAACGAV9ZAABMAWNJAWAbAADGAWCfAADEAWEhAADIAWGnAADKAWIpAADOAWKtAADMAWMvAADQAADSAACkAACmAWnrAWSfAAAeAWcNAWVjAABuAWXLAAA6AWZPAABOAWbtAAAuAAEiAWiJAWfjAABuAWhtAAAuAAC4AWkjAABuAWmtAAAuAAC4AXDNAWqLAAA6AWsPAABOAXCjAW_JAWwZAABMAWybAADGAW0fAADEAW2hAADIAW4nAAEIAW6pAAEMAW8tAAEKAW-vAAEOAADSAXBZAABMAAEaAABiAACoAYaNAXnrAXIfAAAeAXaJAXLjAABuAXRLAXOlAAEoAXQtAAAuAAEqAXXPAXUtAAAuAXWlAAB6AAEkAXZtAAAuAAEiAXilAXdLAAEoAXfjAABuAXhZAABMAAA4AXkjAABuAXmZAABMAAA4AYZlAYCLAXrPAACGAX_JAXujAACKAXwZAABMAXybAADGAX0fAADEAX2hAADIAX4nAAEsAX6pAAEwAX8tAAEuAX-vAAEyAADSAYBZAABMAAA4AYYjAYFPAAHaAYHZAABMAYXJAYKbAADGAYMfAADEAYOhAADIAYQnAAEIAYSpAAEMAYUtAAEKAYWvAAEOAADSAAA4AACmAACiAAC0AaNjAYkRAYfLAAC6AYhdAAAwAYjPAAAAAACyAaILAZhNAYolAACKAZAdAY3JAYsXAABIAYufAAAIAYwtAAA0AYyvAADmAY0PAACGAY2ZAAD4AAFcAY5XAABIAY7rAABuAY9tAAA0AY_ZAAD4AAEaAZYJAZDrAABuAZXXAZGPAACGAZIbAAEWAZKZAAESAZMfAAEUAZOhAAEYAZQnAAEIAZSpAAEMAZUtAAEKAZWvAAEOAADSAACiAZeXAZbrAABuAZdZAAESAAEaAZgrAABuAACiAaFlAZ8XAZldAAD8AZnPAACGAZprAABuAZrZAAEAAZ7JAZubAAEEAZwfAAECAZyhAAEGAZ0nAAEIAZ2pAAEMAZ4tAAEKAZ6vAAEOAADSAACkAaEdAaBJAaAfAAAIAAC2AaDfAAAIAAC2AAC0AaHrAABuAACoAaMdAaLfAAAIAACwAACqAaTRAaQdAAAwAaSrAAAsAAEQAbVNAbGLAaxdAamJAaZfAAAIAabXAABIAallAaetAAA0AagvAADmAaiPAACGAakZAAD4AAEcAABeAaoXAABIAawlAartAAA0AatfAAAIAavrAAEoAAD-AABeAa1lAa0rAAEoAAEQAbFXAbAJAa5PAACGAa_rAa8fAAAeAa-tAAAuAAD0AAEQAbErAbDtAAAuAAD0AAEQAABeAbUdAbPPAbMJAbLfAAAIAACwAbOfAAAIAACwAbTrAbSfAAAIAACwAABiAACqAbzlAbuXAbndAbafAAAIAbctAAA0AbmLAbjJAbgPAACGAbirAACiAAD-AblZAAD4AACkAACwAbtLAbsrAbrtAAAuAAD0AAEQAACqAbydAbxfAAAIAAC2AAC0Ab9XAb8dAb5JAb4fAAAIAAGoAb7ZAAD4AACkAAGOAABeAeOdAcBRAAAwAdNJAcEfAAAIAc-NAcXPAcItAAAyAcKXAAAkAcSlAcRVAcOLAACyAcQZAAD4AAFSAABsAcWVAcVZAAD4AAFcAABsAcxLAcatAAA0AcoXAcdVAAA6AcjjAcgrAACgAcilAACKAAF0AcnrAcmZAAD4AAEcAAD-AculAcrjAACKActZAAD4AAFYAcwZAAD4AAFcAcztAAA0Ac9lAc8jAc7VAc4XAABeAc6ZAAD4AAFSAACwAAEiAAE4AdIlAdHXAdCtAAA0AdGVAdFjAABeAADAAADyAAC2AdMVAdLtAAA0AAC4AADyAdzlAdmXAdRtAAA0AdfNAdUrAACiAdaLAdXjAACKAdZZAAD4AADsAdejAddZAAD4AAB8AACmAdhfAAAIAdljAdkVAABeAADyAADAAdwNAdpZAAD4AdvLAdsjAACKAdutAAA0AAFYAAB8AdyZAAD4AACkAeJNAeIjAd3tAAA0AeHLAeAXAd7rAACgAd9fAAAIAd_ZAAD4AAEaAeCfAAAIAeGrAeFVAAEQAABsAACuAAE6AACeAeNjAeMZAAD4AACkAACeAe4RAeRPAAAAAeTrAAAsAevlAeoNAehXAecVAeZjAABeAebLAAA6AABiAegjAefLAACKAACyAAEQAenjAemVAelLAACKAAFIAABsAAFWAeuXAetjAesVAABeAADwAAC8AAAkAe3XAe2VAe1NAe0LAAA6AAFAAAB6AAFwAACiAg0XAf7lAfiVAfRrAe-fAAAeAfGPAfBNAAB6AfDtAAAuAfFLAAHYAAACAfItAAAuAfOLAfLNAAA6AfNjAABeAADAAfQjAABeAAEiAfTjAABeAfhLAfWNAAA6AfgPAfbJAfatAAAyAADAAffZAfetAAAyAADAAACkAAC8AACmAf6LAftrAfmfAAAeAfotAAAuAfsNAfrjAACKAAD0AADyAf5jAf2PAfxfAADUAfztAAAyAf1NAACKAADyAf4NAACKAADwAAEQAACqAglNAggVAgTJAgMPAgHrAgCfAAAeAgEtAAAuAgGLAAA6AAE6AgJLAAA6AgLtAAAyAAE6AgOLAAA6AgSrAgRtAAAuAAE4AAFAAgVLAAA6AgZrAgYtAAAuAAE6AgfjAgeZAgdtAAEcAAE6AAB8AACeAgkrAgjtAAAuAAFyAAFwAgrVAgqrAgptAAAuAAC4AACoAgzjAgyrAgxLAgwPAABiAADwAAACAACoAACeAhENAhDLAg-lAg5jAACKAg9rAg8tAAAuAAFaAAFWAhCrAhBtAAAuAAEqAACiAAFUAAC0AszBAnElAj_XAicNAhvRAhcVAhNjAABeAhPLAAA6AhRdAAC0AhTZAABMAhVfAAC2AhbJAhYPAAGsAhatAAC4AAEiAAAUAheLAAC6AhqjAhhfAAC2AhjZAAEAAhldAAC0AhpJAhoPAAHAAACyAAAUAhsrAACoAhudAAC0AAEQAiFLAhyjAACKAh0VAAA6Ah-JAh3tAAEuAh9dAh6rAACiAh8ZAAESAAEcAAD0AiAZAAESAiErAiDdAACiAAASAAAWAiTVAiIjAABeAiSrAiLPAAB6AiPJAiOtAADMAAEiAiRZAABMAAAQAACmAiXjAiWfAAECAACwAibrAiadAACiAACqAACmAjOjAifVAABeAivLAiiRAAC6AisJAirrAimfAACuAiotAAEKAiqPAABiAAE0AAF4AiuZAAEAAACkAjNdAiyrAACiAi0ZAAEAAjIJAi3tAAEKAjHRAi6bAAEEAi8fAAECAjGTAi_hAAEGAjBnAAEIAjDpAAEMAjFvAAEOAADSAAAgAAF4AjMRAjLfAAECAAAaAAAWAAGSAjyVAjtRAjSLAAC6AjsrAjVdAACiAjXfAACuAjpJAjatAADMAjoPAjdZAABMAjfbAADGAjhhAADIAjjnAADKAjlpAADOAjnvAADQAADSAAEiAjrZAABMAAAUAAFmAjxrAjwdAACiAAGQAAF4Aj6rAj1dAACiAj5LAj4RAAC6AAGQAAGSAj-LAj9RAAC6AAF4AAFmAl7NAkURAkDLAAC6AkNVAkKjAkHfAADEAkJdAAGOAAFCAkMdAAG0AAFCAkRjAkQPAAHAAADaAkTrAACoAAE2Ak-LAkXjAACKAknVAkgJAkbZAABMAkfPAkedAACyAAFCAAG8AkiZAABMAkmPAkldAACyAAASAAAQAkvJAkqtAAEuAkuPAktrAAB6AAE2AAG4Ak3ZAk2rAkzPAAB6Ak1tAAEuAAG4AAE2Ak9dAk8PAk7rAAB6AAAWAAAQAAASAl2VAljjAlYJAlDfAADEAlFZAABMAlXPAlWdAlJtAAD0AlLrAAB6AlNbAADGAlPhAADIAlRnAAEIAlTpAAEMAlVvAAEOAADSAAFCAAGwAlaZAABMAlcfAADEAlidAlhPAlgrAAB6AAAWAAAQAAASAlvPAloJAlnrAAB6AACmAlqZAABMAludAltrAAB6AAAWAAASAlzJAlyZAABMAAG8Al1ZAABMAAAQAl6PAl5rAAB6AAHCAADaAmJRAmGVAl_LAAC6AmDjAmCdAAG0AAFCAmFdAAG0AAFCAmILAAC6AAA6AmPVAmOdAmNZAABMAAHSAAC0AmZjAmYdAmXPAmWLAmVrAABiAAF4AAA6AAE0AAC0AnDdAnCrAnBPAnAZAm_LAmwJAmhTAADCAmvbAmufAmthAmsnAmrpAmqtAmpvAADSAAHGAAHQAAHIAAHOAAHEAAC2AABcAm-bAm9pAm8fAm7hAm6nAm5tAm4vAADSAAHGAAHQAAHOAAHEAAC2AAHKAAHMAAA6AAHSAAE0AAE2AAC0AosRAnzVAnILAAC6AnqjAnnXAnYNAnNdAAC0AnTJAnQZAABMAnStAAEKAAGAAnVfAAC2AnXZAABMAAAUAnmrAnbfAADEAnhJAnetAAEKAngdAAEQAAGAAnjdAAEQAnlZAABMAAAUAACYAnpdAAG0AAFCAnyPAnvXAnuNAAGsAACKAnxdAAG0AAFCAAGqAohjAn2LAAC6AoSXAoFNAn-JAn7dAAC0An9tAAEKAAGAAoAfAAC2AoCdAAC0AoEZAAHSAAAUAoPJAoOrAoNdAoKZAADsAoMnAAEIAAGEAAGSAACYAoRnAAEIAAGCAogPAofdAoerAobJAoYZAADsAoatAAEKAAFcAodnAAEIAAGCAACYAAFCAADaAorXAooNAolLAAC6AondAAC0AAGWAoqLAAC6AACKAABeArcNAqJXApQLApBJAoyVAAA6Ao6jAo1tAAEKAo5rAo4dAACgAAGAAACYApAdAo9fAAEUAo_PAAAkAAGUAAGWApDZAAESApPrApIjApHPAABiAAAQApKVAAA6ApOdApNPAAAkAAAQAAASAAAWAp4jAplVApcJApVtAAEKApbrApYfAADEApaPAAGKAAF6AACYApkrApffAADEAphPAAGKApjZAABMAAAQAACYAptJApsdAppPAAAkAprtAAEKAAF6AACqApxZApwnAAEIAAGCAp3PAp2rAp1dAAAkAAASAAAWAAAQAqEVAqDPAp-JAp9dAAAkAAGuAqCrAqBdAAAkAAGuAACYAAGqAqIdAqHPAAAkAAGqAACqAq_jAqmJAqTVAqOtAAEKAqSdAqRrAAEQAACYAAEqAqdLAqWtAAEKAqcdAqbPAqarAABiAACYAAF6AAEqAqldAqkrAqjPAqifAAHgAACwAADaAACYAACqAq0ZAqpVAABMAqzrAqwPAqvdAqunAAEIAAGCAAFCAqynAAEIAACAAACYAq-rAq9dAq8PAq5VAAEQAq7tAAEKAAFcAAAQAAASAAAWArbVArQJArJLArIdArFZAABMArHPAACyAAG8AAFCArPdArOPArNZAABMAAG2AAGqAAEkArSZAABMAradArZPArYrArXbAADGAAHMAAAWAAAQAAASAABeArsjArrrArqdArhVAAEQArpPArkLAABiAroXArnnAAEIAAGgAAA6AAE0AAGQAACYAsGVAsFrAr-XAr3JAr2LAr1dAr0PAACyAAE0AAGQAACKAr9PAr8dAr7ZAABMAACkAAGQAAE0AsEdAsDPAsCZAABMAAHSAAE0AAC0AACYAsyXAsxrAswdAsvPAsuZAsfJAseLAsPTAADCAsdbAscfAsbhAsanAsZpAsYtAsXvAADSAAGcAAC4AAGaAAGgAAGYAAGoAAGeAACKAstnAssbAsrfAsqpAsphAsotAsnvAADSAAGcAAC4AAGYAAGiAAGoAAGkAAGCAAGmAAE0AAGOAACYAABeAvRVAuQlAtxNAtORAs_XAs6jAABeAs8LAAA6As-rAACoAABuAtFjAtCLAACKAtEdAAGOAAFCAtJLAtIdAACqAAFCAtNPAtMrAAB6AABuAACGAtWXAtRLAAA6AtVrAtUPAAB6AACGAAHeAtsLAtZjAACKAthZAtgdAtdPAACyAtfnAAGEAAG6AAFCAtnJAtmPAtldAACyAAFCAAG8AtrdAtqPAACyAAAQAAASAtwPAtvrAAB6AAHeAACGAuBXAuALAt1jAABeAt7RAt6PAt5rAAHYAABuAAE0At_rAt-PAAHYAAE0AABuAAACAuJRAuILAuHPAuGdAACqAAFCAAE0AAACAuPdAuOPAuNLAACyAAACAAE0AAC0AvALAulRAukjAudPAuWdAACqAucXAuZNAAA6AubrAABiAACYAAFCAuhXAugNAAA6AAE0AujdAACqAAFCAACeAu5NAuoXAAA6Au4dAurPAACyAuxJAuwjAuvtAAD0AAF6AACeAu3ZAu2jAu1rAAEQAACYAACeAAAQAAFCAu_rAu-dAu9PAACyAAE0AAGQAACYAvQjAvPrAvEdAAEQAvOXAvNNAvKRAvJPAAGKAACGAvMPAAGKAACGAAACAAFCAACYAACeAwRXAvwlAvlNAvYRAvXdAAC0AABEAvgrAvbPAAB6AvfLAvedAACiAABEAACGAvkLAvjjAACKAABuAAHeAvvdAvorAACiAvuRAvtjAvsLAAEkAAACAABuAAF4AABEAv-NAv9dAv0PAAAkAv2RAAC0Av8LAv7rAv6jAACgAACeAACYAACGAABEAwIRAwHrAwGPAwFjAwELAABiAAACAACeAAE0AACYAwQjAwPrAwOPAwNLAABiAAACAAE0AACYAACeAABsBMCDA_hFAz0BAxXVAwYXAABsAw6lAwtNAwkRAwdjAACeAwfrAACYAwhPAAE0AwjLAAACAABiAwmrAACYAwoPAAE0AwqjAACeAwsLAAACAABiAwvdAABEAw5PAw4RAwzLAACGAw1rAACYAw3jAACeAACgAAC0AAAkAxGNAw9dAABEAxFrAxARAAF4AxCjAABuAxELAAACAAEkAACiAxURAxNrAxKLAAHeAxMjAABuAACKAxTPAxQLAACGAxSdAABEAACiAAB6AxWdAABEAAC0AyZlAxqLAxbjAACeAxdrAACYAxpdAxgXAAFCAxiNAAACAxmRAxlPAACGAAGKAxoPAACGAAGKAAEQAyGRAxzNAxurAACYAxwdAAGQAxyPAAE0AACyAyFXAx2dAAFCAyEPAx_JAx6ZAAAQAx8jAACeAx-rAACYAAEQAyBjAACeAyDtAAF6AAD0AACyAAA6AyIjAACeAyQPAyNXAyMdAAFCAACqAyPNAAE0AAA6AyYdAyTXAAFCAyXNAyWrAACYAABiAAA6AACqAy5NAyqXAyjRAyedAAC0AygPAAE0AyiLAAACAACyAylLAAACAynPAAE0AypdAAFCAACqAysLAAACAy4jAyzRAywrAABuAyyPAAE0AAHYAy1PAAE0Ay3rAABuAAHYAABeAzdRAzWXAzBLAy-PAACGAzArAAHeAAB6AzVjAzOZAzJJAzGdAAASAzIPAAAQAACyAzLPAAG8AzNdAAFCAACyAzQdAAFCAzUPAzTnAAG6AAGEAACyAACKAzcLAzZrAAHeAzbPAACGAAB6AAA6AztXAzojAzlLAziPAACGAzkrAABuAAB6AzndAAFCAACqAzsLAzrdAAFCAAGOAACKAzzjAzyLAzxrAABuAACoAAA6AABeA5klA39RA1ONA0_jA0mVAz7XAABeAz9rAACYAz_dAAGOA0BPAAE0A0DZAAGmA0TJA0GnAAGCA0IbAAGkA0KfAAGoA0MpAAGiA0OhAAGYA0QtAAC4A0SvAAGcAADSA0VLAACKA0lTA0YbAAGeA0afAAGoA0chAAGYA0enAAGgA0gpAAGaA0itAAC4A0kvAAGcAADSAADCA0orAACYA0wXA0rdAAC0A0tPAAE0A0vZAAHSAABMA04JA0zPAAE0A01dAAGQA03ZAACkAABMA06LAACKA08dAAGQA0-PAAE0AACyA1BrAACYA1DdAAGQA1NVA1GPAAE0A1MLA1JXAAA6A1LnAAGgAAEIAABiAAEQA2iXA1tjA1SVAABeA1eJA1dZA1WdAAASA1YPAAAQA1arAAAWA1cbAAHMAADGAABMA1mLA1hdAAEkA1jPAAGqA1lZAAG2AABMA1odAAFCA1sZA1rPAAG8AACyAABMA2HJA16ZA1xrAAAWA1zdAAASA11PAAAQA15VA14tAAFcAAEKAAEQA2GVA19rAACYA2BPA2AnAACAAAEIA2DdAAFCA2FnAAGCAAEIAABMA2bVA2SLA2LdAACqA2NrAACYA2PPAADaA2RfAACwAAHgA2atA2VdAAEqA2XPAAF6A2ZrAACYAABiAAEKA2htA2edAAEqA2grAACYAAEQAAEKA3cLA21jA2qVA2ndAACqA2pPAAGqAAAkA2sPAAGqA2yJA2vrAACYA2xdAAGuAAAkA20dAAGuAAAkA3JVA3CJA2_ZA26PAAAQA28rAAAWA2-dAAASAAAkA3BnAAGCAAEIA3EdAACqA3IPA3HtAAF6AAEKAAAkA3TJA3MrAACYA3SfA3RPA3QZAAAQAABMAAGKAADEA3btA3WrAACYA3afA3ZPAAF6AAGKAADEAAEKA3sJA3rZA3grAAAWA3ojA3nVA3kdAAASA3mPAAAQAAAkAAA6A3qPAAAQAABiAAESA38VA31jA3wdAAGWA30fA3zPAAGUAAAkAAEUA37tA34rAACYA36dAAGAAACgAAEKAAA6A43VA4KjA4BXAABeA4FNA4ELAACKAAC6A4JLA4IdAAGWAAC0AAC6A42LA4bXA4OPAADaA4QdAAFCA4SrAACYA4WJA4VnAAGCAAEIA4aZA4ZtAAFcAAEKAADsA4pNA4gJA4fnAAGCAAEIA4irAACYA4kdAAGSA4oZA4nnAAGEAAEIAADsA4xJA4wfA4vdA4uZAAAUAAHSAAC0AAC2A41dA40tAAGAAAEKAAC0AAC6A5jLA5CjA47PAAGqA4_XA4-dAAFCAAG0A5BNAACKAAGsA5GXA5FdAAFCAAG0A5WNA5JrAACYA5VfA5QJA5PdA5OZAAAUAABMAAEQA5UtA5TdAAGAAAEQAAEKAADEA5idA5dJA5cfA5bZAAAUAABMAAC2A5hZA5gtAAGAAAEKAABMAAC0AAC6A8qXA6vNA6iRA6dVA6UjA5rdAAC0A5trAAE2A5vPAAE0A5xZAAHSA5zLAAA6A6DJA52bAAHMA54pAAHKA56fAAC2A58hAAHEA5-nAAHOA6AtAAHQA6CvAAHGAADSA6TTA6GbAABcA6IfAAC2A6KhAAHEA6MnAAHOA6OpAAHIA6QtAAHQA6SvAAHGAADSAADCA6WdAAC0A6YPAAE0A6aLAAA6A6crAAF4AABiA6fdAAC0A6hZAAHSAABMA6mVA6lLAAA6AAC6A6uLA6rjA6qdAAFCAAG0A6tdAAFCAAG0AAC6A8XRA7uLA63VA60PAADaA62rAAHCAAB6A7LjA7APA69JA68ZAAAQAABMA6_ZAAG8AABMA7IJA7HZA7EdAAASA7GrAAAWAAB6AABMA7KrAACmAAB6A7XJA7WZA7VfA7QdAAASA7SPAAAQA7UrAAAWAAB6AADEAABMA7tfA7sZA7bPAAGwA7ddAAFCA7rtA7qrA7pbA7ohA7nnA7mpA7lvAADSAAEOAAEMAAEIAADIAADGAAB6AAD0AABMAADEA8WjA8HVA8AJA75ZA70dAAASA72PAAAQA74rAAAWAAB6A77rAAE2A7_PA7-tAAG4AAEuAAB6A8GtA8DPAAG4A8FrAAE2AAB6AAEuA8PJA8OZA8LPAAAQA8NdAAASAACyAABMA8VZA8SPAAG8A8UdAAFCAACyAABMAACKA8pLA8gVA8djA8crAAE2AACoA8fPAADaAAHAA8kjA8jdAAFCAAG0A8ofA8ndAAFCAAGOAADEAAC6A-ONA9djA86VA8zrA8wLAAFmA8yRAAF4AAC6A85dA82LAAGSA84RAAGQAAC6AACiA9ARA89rAAF4A8_dAAGQAACiA9cLA9DrAAFmA9bdA9afA9JJA9IZAAAUAABMA9ZtA9MPAAEiA9YZA9XbA9WhA9VnA9UpA9TvAADSAADQAADOAADKAADIAADGAABMAADMAACuAACiAAC6A-NVA9-LA9hdAAGSA99rA98ZA9pJA9mRAAAWA9ofAAAaAAECA97tA9sRAAF4A96bA95fA9wTAAAgA94hA93nA92pA91vAADSAAEOAAEMAAEIAAEGAAECAAEEAAEKAAEAAACiA-MRA-DJA-CZAACkAAEAA-FrAAF4A-LfA-KtA-JPAAE0AABiAAEKAACuAAC6AABeA-8RA-nLA-aVA-XjA-UrAACmA-WdAACqAACiA-ZfAACwAAECA-mjA-drAACmA-lPA-iJA-hZAAAQAABMA-ktAAEiAADMAAB6AABeA-7jA-6VA-xJA-wZA-trAAAWA-vdAAASAACiAAESA-5tA-0dAAD0A-4rA-3ZAAEcAAESAACiAAEuAAA6AACKA_QVA_PLA_EjA_DrA_CdAAEQAAC0AACoA_OfA_NZA_MdA_JJAAAUA_LPAACyAAHAAAC0AAEAAAC2AAC6A_gjA_fLA_edA_dZA_cfA_XJAAAUA_bPA_atAAEiAAC4AAGsAAC2AABMAAC0AAA6AABeBEpBBCadBBxRA_2XA_nNAAC0A_pLAAFUA_vlA_srAACiA_utAAEqAAAuA_1jA_yrAAFWA_0tAAFaAAAuAACKBAwlBAHNBACVA_7jAACeA_9rAACoA__LAAACBABPAADwAABiBAErAACoBAGtAAC4AAAuBANVBAKrAAFwBAMtAAFyAAAuBAbJBAaLBAXrBASjAACeBAUZAAB8BAWtAAE6AAEcBAZtAAE6AAAuAAA6BAjPBAiLBAfrAAFABAhtAAE4AAAuAAA6BAprBAoLBAntAAE6AAAyAAA6BAvfBAutBAtLAAE6AAA6AAAuAAAeBBKVBAzLAACqBBBrBA2jAAEQBA6PBA5NAADwAACKBBAfBA_tBA-NAADyAACKAAAyAADUBBJfBBItBBFNAADyBBHjAAD0AACKAAAuAAAeBBcrBBbjBBOLAACmBBaNBBRPAAC8BBXJBBUZAACkBBWtAADAAAAyBBZtAADAAAAyAAA6AABeBBwfBBpPBBotBBjLBBijAAEiAABeBBnNBBmjAADAAABeAAA6AAAuBBvNBButBBtLAAACAAHYAAAuAAB6AAAeBCZPBCYrBB9lBB2XAACiBB4VAAFwBB6NAAB6BB8LAAFAAAA6BCFNBCAXAAAkBCCjAAC8BCEVAADwAABeBCNXBCIjAAFWBCKVAABsBCMLAAFIAACKBCTVBCQjAAEQBCSLAACyAACKBCXjBCWLAABiAAA6AABeAAAsAAAABEoRBDdJBC4lBCjNBCgjAACeBCiZAACkAAD4BCljAACeBC3tBCoLAAE6BCwXBCvfBCsrAACuBCuVAABsAAEQAAAIBC2rBC1fBC0ZAAEaAAD4AAAIAACgAAA0BDGXBC9NBC8ZAACkAAD4BDFZBDALAAB8BDEjBDDtAAFYAAA0AACKAAD4BDctBDPNBDOfBDLjAADABDNVAADyAABeAAAIBDbrBDWLBDTjAACmBDVZAAB8AAD4BDajBDZZAADsAAD4AACKAACiAAA0BEnfBDuNBDllBDiVAADyBDktAAC4AAA0BDnXAAC2BDttBDqVAADyBDsjAADAAABeAAA0BEWPBD9LBD8tBDzlAAE4BD1jAAEiBD3VAACwBD7XBD6ZAAFSAAD4AABeAAA0BEVtBEIXBEDlBECZAAFcAAD4BEHjBEGZAAFYAAD4AACKBEUVBEPjBEMrAAD-BEOZAAEcAAD4BETrBESlAAF0AACKAACgAAA6AAA0BEmtBElXBEelBEbVAABsBEdZAAFcAAD4BEgVAABsBEkLBEjZAAFSAAD4AACyAAAkAAAyAAAIAAAwBINVBGcjBGXRBFWNBE5lBEwXAABeBEydAAGOBE2JBE1ZAACkAAD4BE4fAAGoAAAIBE_XBE8dAAC0BE-fAAC2AAAIBFHdBFCLAACqBFErAAEQBFGtAAD0AAAuBFVfBFUtBFLLAACwBFPJBFOZAACkAAD4BFTPBFSrAAD-AACiAACGAAA0AAAIBFmLBFZdAACqBFfPBFcrAABiBFefAACwAAAIBFjJBFifAACwAAAIBFlfAACwAAAIBF8dBF5lBFqXAABeBFwJBFtrAAEQBFvtAAD0AAAuBF4PBFzrAAEQBF3fBF2tAAD0AAAuAAAeAACGBF7rAAEQAAEoBGIJBGHXBGAlAABeBGGtBGFfBGErAAD-AAEoAAAIAAA0AABIBGWfBGVXBGMlAABeBGUtBGTvBGSPBGRZAAEcAAD4AACGAADmAAA0AABIAAAIBGbdBGarAAEQAAAsAAAwBIGRBGjLBGgdAACqBGifAACwAAAIBHLNBGolBGnrAACoAABuBGyXBGrdAAC0BGvJBGufAAC2AAAIBGxfAAC2AAAIBHKdBHJPBHIrBHHZBG4JAACkBHGbBHFfBHEhBHDnBHCpBHBtBHAvAADSAAEOAAEKAAEMAAEIAAEGAAECAAEEAAEAAABuAACGAAD8BIFlBHudBHXJBHSXBHRrAACiAABuBHWrBHVZAAEaAAESAABuBHtrBHaXAACiBHsPBHrbBHqZBHpfBHohBHnnBHmpBHltBHkvAADSAAEOAAEKAAEMAAEIAAEYAAEUAAESAAEWAACGAABuBH4JBH3XBH2rBH1tBH0ZAAEaAAD4AAA0AABuAABIBIEXBIDfBICtBIBvBIAPBH_ZAAFcAAD4AACGAADmAAA0AAAIAABIAACKBIMLBILdBIKPAACyAAAAAAAwAAC6BK7RBK6dBJnXBISNAAC0BJGrBIVlAACiBItLBIYjAACmBIsPBIrZBIcJAAA4BIqbBIpfBIohBInnBImpBIltBIkvAADSAAEOAAEKAAEMAAEIAADIAADEAADGAABMAAHaBJFPBIyJBIxZAAA4AABMBJEjBJDZBJCbBJBfBJAhBI_nBI-pBI9tBI8vAADSAAEyAAEuAAEwAAEsAADIAADEAADGAABMAACKAACGBJmfBJVJBJOlBJNjBJMZAAA4AABMAABuBJULBJTjBJSZAAA4AABMAABuAAEoBJljBJgLBJbPBJatAAEiAAAuBJftBJelAAEkAAB6AAAuBJklBJjtAAEqAAAuAAEoAABuAAAeBKdlBKGrBJrNAACoBKFLBKEPBJvjAABiBJzJBJyZAAEaAABMBKDZBKCbBKBfBKAhBJ_nBJ-pBJ9tBJ8vAADSAAEOAAEKAAEMAAEIAADIAADEAADGAABMAABOAAA6BKcfBKTNBKOJBKNjBKMtAAC4AAAuAABuBKSjBKRtAAC4AAAuAABuBKbjBKaLBKZPBKYtAAEiAAAuAABOAAA6AABuAAAeBK5jBK4rBKhLAACmBK3NBK2PBK1ZBKmJAACkBK0bBKzfBKyhBKxnBKwpBKvtBKuvAADSAADQAADMAADOAADKAADIAADEAADGAABMAACGAAA6AABoAABeAABEBMBdBMAPBL_rBLaXBLBlAACiBLDNAAAkBLZLBLGjAABiBLYZBLXfBLKJAAEgBLWhBLVnBLUtBLTvBLSbBLRpAADSAAEMAADGAAEOAAC4AAEIAADIAADEAABMAAC6BLiNBLdlAAB6BLhjBLgLAABiAAC6AABeBL6lBL5LBLmjAABiBL4ZBL3fBLqJAAEeBL2hBL1nBL0tBLzvBLybBLxpAADSAAEMAADGAAEOAAEKAAEIAADIAAC2AABMAAA6BL-jBL9LAABiAAA6AABeAAAsAAAAAAAwBWslBQrNBNoXBMzRBMYjBMJVAABeBMLdAAC0BMVFBMOLAACKBMSBBMRPAAHaAACyBMUZAAHSAABMBMXfAAC2AAAIBMarAACoBMuFBMlBBMedAAC0BMkVBMhPAABOBMjLAAA6AABiAAEQBMrVBMoLAAA6BMqtAAC4AAEKBMtfAAC2AADEBMwdAAC0BMyfAAC2AAAIBNjFBNQBBM9VBM4rAABoBM6jAABeBM8LAAA6AACmBNFLBNAjAACKBNCdAABIBNErAAEoAAEQBNJPBNIdAAAkAACqBNPdBNMjAAD8BNOrAACiAABiAACqBNiLBNTjAACKBNVVAAA6BNhdBNYrAACiBNgfBNfZBNcJAAAUBNetAAEqAAEKAABMAADEAAG0AAC6BNndBNmPAAAkAAAAAAAwBPgRBOrFBN8jBNxVBNurAACoBNwZAAGmAAAqBN7BBN0rAABuBN2PAAHaBN4LAACKBN6dAAHcAACyAABsBOaVBOPBBOArAACoBOEPBODZAACWAAAqBOOLBOHdAABEBONZBOMbBOLfAACwAADcAADeAAAqAABiBOXJBOWZBOTrAAAWBOVdAAASAAFWAAAqBOZtAAC4AAEKBOqBBOlJBOerAACoBOkZBOhPAAAQBOjdAAASAAEQAAAqBOnrAACoBOptAAC4AAE-AABsBPFVBOwjBOvdAAGOAAFCBPEdBO9PBO0rAAB6BO8BBO3LAACqBO7fBO6tAAC4AAAuAAAeAABuBPDfBPALAACqBPCtAAC4AAAyAADUAAFCBPfBBPcjBPPPBPKrAAB6BPOdBPNtAAC4AAAuAAFCBPVJBPUfBPTLAACKAADaAADUBPbfBPadBPZLAACKAADaAAFCAADUBPerAACoAAE2AABsBQkFBQPBBPqVBPnrBPmfAABUAADcBPpdAABEAAF2BQOLBPtjAACKBP3JBPwrAAEoBP2dBP1fBP0ZAAAUAAAqAADcAAEQBQNdBQMbBQLpBP8rAAEoBQKfBQJZBQInBQBTAABGBQHhBQGtBQFvAADSAAFGAAE-AADgAAE8AAAqAADcAAFEAADeAAF2AAC-BQjVBQUjBQTLAACKAAC6BQiLBQhZBQgdBQbJBQafAAAUAADcBQfbBQenAAGEAAEIAADeAAF2AAAqAAC6AABsBQqdBQpPBQorAAB6AAAsAAAAAAAwBT9XBS-FBSBBBROVBQxrAABoBRBPBQ0LAACGBQ2jAABeBRARBQ9JBQ6ZAAAQBQ8nAACAAAFoBQ_fAACMAACOAAAKBRDdAABEBRFjAABeBRNLBRMRBRLZBRKfAACwAAAGAAB-AAAEAABiBRsLBRRPAACGBRjdBRiRBRVrAACiBRXjAAD8BRhfBReZBRbJAAASBRdTAAGGAAAMBRgtAAEqAAEcAAAGAAAEBRrRBRmrAAHeBRqZBRpjAAG2AAEQAAB-AAAEBR0jBRvdAAD8BRzPBRyfAAG-AACsAACyBSAfBR_ZBR8JBR5dAAAUBR7PAAAYAACyBR-tAAFcAAFuAAFeAAFgBS9LBSOjBSFVAABeBSNRBSKPBSJZAAG2AABMBSMdAAEkAADwAAAKBSqVBSpRBSkPBSZJBSUZAAAQBSWdAACqBSYnAACAAAEIBSbdAACqBSdZAABKBSffAACwBSjTBSirAAHYAAHgAAAMBSmdAACqBSofAACwAAAGAAAKBS8fBSzdBSwJBSvZAAAUAABMBSytAAEqAAEKBS7ZBS4JBS3PAAAYAADwBS6tAAFcAAD0AABMAADEAAACBTadBTBrAACiBTZRBTOLBTNPBTGVAACqBTIjAAEkBTMBBTLtAAEqAAAuAABuAAE0BTYjBTRVAABeBTXfBTWBBTVtAAEqAAAuAAACAAAeAAFmAAAKBT8RBT7PBTwLBTjjBTgrAABiBTifAAGyAAAIBTnVBTmfAACwAAAIBTvBBTurBTtZBTstAAFcAAA0AAD4AAEQAABEBT6VBTzjAABeBT5rBT4BBT3fAACuAAAIAAACAAFmAAGSAAE0AAAKBWrRBVgLBUtFBUcBBUDPAACGBUbdBUGVAABEBUKJBUJZAAASAAAqBUUjBUNrAABuBUTbBUSfBURTAAGGAAAMAAAGAADeBUabBUZfBUYTAAGGAAAMAAAGAADeAAAkBUsVBUljBUiPBUhZAABKAAAqBUkdAACqAAAkBUndAACqBUrPBUqZAABKAAAqAAAkAABsBVfPBVedBUxVAACqBVDjBU0rAABiBVCBBU7JBU6fBU5ZAAB8AAAqAAAeBVBfBVAbBU_tAAEiAAAuAADeAAAeAABsBVdBBVKJBVJrBVIZAAB8AAAqAAE2BVcrBVbbBVapBVZZBVYfBVXhBVWnBVVtBVUvAADSAAFGAAE-AAE8AADgAADcAAAqAAFEAADeAAE2AABsAAFCAAE0BWqVBV7FBV6BBVvjBVsPBVpJBVoZAAAQAAAqBVrfAACMAADcBVudAABEAAAkBV3PBV0JBVzZAAAQAAAqBV2fAACMAADcBV5dAABEAAAkAAACBWpdBWMjBWLfBWEJBWDBBWCZAADuAAAqAAACBWKBBWHrAAD-BWJtAAD0AAAuAAACAADcBWoBBWnPBWmrBWVJBWUZBWTfAADuAADcAAAqBWlbBWkZBWjfBWihBWhnBWgpBWftBWevAADSAAFsAAFuAAFqAAFoAADgAADcAAAqAADeAAFmAAE0AAACAAFCAAA6AAAKBdCXBaFNBZQFBYbBBXEVBW7RBW0dAAA8BW2rAABQBW4PAABOBW6ZAAHSAAByBXDrBW-PAABOBXAjAABuBXCLAAA6AABwAABgBXoRBXZjBXIrAABuBXKdAAC0BXSJBXPPBXOZAAAQAAByBXRZAAHSAAByBXYnBXVPAAG6BXXZAAHSAAByAADiBXdJBXcZAAHSAAFKBXfdAAC0BXnrBXmtBXlbBXkZAAHSAAFKAAFOAADkAAEQBXsjBXrrAABuAABgBYMLBX3JBXwdAABIBX2rBX1tBX0nAABqAADiAADkAABgBYLrBYKbBX7dAABIBYJtBYInBYHpBYGZBYFfBYEhBYDvAADSAADqAAFQAAFMAAFKAADoAADiAADkAAFOAABgBYarBYZPBYUJBYTfBYSZAAAYAAFKAACwBYYbBYXdAAAkAACqAAFOAABwAABgBZPjBZERBYzVBYgLAAA6BYsJBYnrBYkZAAAWBYmnAAHOAADiBYpdAAC0BYrZAAHSAAByBYwrBYvtAAHQAADkBYytAAHQAADkBY7JBY2dAAC0BY6rBY5ZAAAWAABMAAFwBY9dAAC0BZDrBZALAACmBZCZAAHSAABMAAFwBZIVBZHLAAA6AAC6BZOLBZNrBZMdAACgAAG0AABgAAC6AACeBZYdBZXrBZUPAAAkBZWRAAC0AAAAAACYBaErBZrVBZqRBZfjBZetAAHQAAA0BZptBZmJBZlBBZkZAAB2AAD4AACeBZofAAC2AAAIAAA0AAAwBaDBBaCRBaBjBZ0JBZztBZyZAADsAAD4AAA0BZ8PBZ7tBZ4LAABiBZ6fAAC2AAAIAAA0BaAtBZ_fAAC2AAAIAAAyAAGWAAAwAABEAACYBdBRBbaFBaxBBaOLBaLPAACGBaNrAAHeAAB6BaeVBadjBaSrAABuBacPBaZJBaWZAAAQBaYnAACAAADiBabnAAG6AADiAAB6AACKBawjBanJBamZBajrAAAWBalPAAAQAAB6AAFeBaprAABuBavfBaunBatPAAG6AAB6AADiAACQAACKBbZLBbYjBbDVBa2rAACmBbCPBa9JBa6ZAAAQBa8dAACqAAByBa_dAACqBbBZAABKAAByAAB6BbNJBbKPBbHrAABiBbJZAAAQAABMBbMrAACmAAB6BbPrAACmBbXfBbWdBbVnBbUPAABkAAB6AADiAAFwAACQAACeAAACBcILBcHPBcGrBbfjAABiBbtVBbidAACqBboJBbntBbmZAABKAAD4AAA0BbstBbrZAABKAAD4AAA0BcFdBcEBBbzJBbyZAAB8AAFKBcDbBcCnBcBpBcAZBb_fBb-hBb9tBb8vAADSAADqAADkAAFQAAFMAAFKAADoAADiAAFOAACeAAGWAACYAAE0BdABBc_jBcodBcnrBcOVAAEQBcUJBcTPBcSZAADsAAFeAAE0BcmPBclnBckpBcjZBcibBchfBcghBcftBcevAADSAADqAADkAAFkAAFgAAFiAAFeAADoAADiAAE0AACYBc0JBczPBcyrBcxVBcwtBcvZAADsAAD4AAA0AAGSAACYAAE0Bc-PBc9rBc8VBc7tBc6ZAAEcAAD4AAA0AAGSAACYAAE0AACKAAACAAAKBfsBBePFBeCRBdXVBdUrBdLJBdKZAAAWAAAqBdNLAAHeBdPjAABuBdTNBdSfAABUAADcAACKBdWdAABEAACiBeBjBdmJBdbrAABuBdfPBdeZAAAQAAAqBdldBdkfBdjZAAASAAAqAACQAACiBdorAABuBeAfBdzLBdydBdxnBduPAABkBdwTAAGGAAB4AADiAACiBd_NBd-dBd9nBd8bBd7pBd6PAAG6AAHYAADoAADeAADiAACiAAA6AACQAABeBeONBeJVBeIrBeHdAABEAAF2AABgBeNjBeMrAABuAABgAABeAAAKBfrdBfqrBfTPBe2VBeVjAAEQBexNBeeJBedZBeaLAACyBecfAADuAADcAAAqBegLAACyBewZBevbBeunBetpBesfBerhBeqtBepvAADSAADqAADkAADgAADcAADoAADiAADeAAAqBe1RBe0LAACqAACKAAAKBfSjBe5LAABiBfRNBfAJBe_ZBe-RAADsAAC-AAAqBfQbBfPnBfOpBfNZBfMfBfLhBfKtBfJvAADSAADqAADkAADgAADcAAAqAADoAADiAADeAAA6AABeBfpRBfkjBfdJBfcfBfZVAAD-BfbLAACmAADaAADUBfjfBfgVAAD-BfiLAACmAADaAADUBfoVBfnLAACqAAGqAABeAAAAAACYAAFCBgiVBghjBgaRBf3LBfydAACqBf2FBf1rAACmAACiAAFCBgVFBgEJBgDNBf-rBf9ZAAAWAAAqBgCdBgBZAAASAAAqAACiAAACBgUNBgNrBgMtBgJdAAD0BgLZAAEcAAAqAADkBgTfBgStBgRdAAD0AACiAADkAACQAAACBgZdBgYrAAEQAACYAAFCBggNBgfdBgerAAEQAABgAAF2AAAKAACeAABs"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 5, 7), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 7), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

#print axioms checked_030
#print axioms checked_031

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06324
