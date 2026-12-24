module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03360MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1664, 1792, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 136, 144, 260, 264, 272, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [129], [130], [513], [516], [514], [260], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393228, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133216, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨858, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13114, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533306, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3926, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3664, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12880, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137482, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3338, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12554, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4358, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨101712, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1157, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨94547, ⟨[(3,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84307, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148608, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨198144, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨94416, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2314, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532742, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84176, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147461, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨159753, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2406, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100688, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327760, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409609, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263305, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541824, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨279680, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨151811, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨149763, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨541955, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨279811, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨201216, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨790665, ⟨[(0,7), (4,7), (0,9), (3,9), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12425, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198736, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328329, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591360, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨133382, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨151680, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149632, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨165120, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨83461, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86533, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540677, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨90633, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114761, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8329, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590469, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨4229, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114172, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589872, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1584, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨108, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1114192, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589916, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨81973, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨82009, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196656, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨197253, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨196700, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨1081354, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114890, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164995, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨107018, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557062, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨102918, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨8458, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590598, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328458, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100874, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98947, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨82691, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨336384, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨263434, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨165898, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163846, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨84489, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2185, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52489, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197382, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨52362, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50437, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨279557, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558336, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨296192, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨296067, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨295942, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨50310, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨168067, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨166019, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨426377, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168192, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166144, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1286, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨99846, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨401541, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨164229, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨409994, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147846, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1386, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨148275, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨147561, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨328752, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨4656, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4458, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨541491, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨540777, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83120, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨394042, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85077, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨822, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1573690, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148144, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147946, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨541360, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨278922, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065354, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541162, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨82394, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨86323, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327740, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86192, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨83251, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨133680, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨197978, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2277, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨329909, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨729, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨98777, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨98394, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨102579, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1081737, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102704, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨295305, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57609, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51465, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557872, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨557747, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨50009, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4700, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨8784, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8764, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2620, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557162, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4329, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨557545, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨53609, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨53482, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57482, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082172, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295740, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106812, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100668, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263760, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨8421, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081829, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557445, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1065061, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53509, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨57701, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49973, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨98741, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1052768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303360, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨295397, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278629, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51557, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102748, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨106832, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557916, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨1082192, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295760, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541062, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1065446, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8550, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90320, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065680, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541404, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨86236, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨90451, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065811, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82358, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨90300, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065660, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨336182, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨532613, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨280835, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨281141, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨279379, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279248, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98358, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨49846, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1053264, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303670, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨297091, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨295635, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082067, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106707, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100563, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53382, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨49882, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨51338, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84156, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279228, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1085446, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165466, ⟨[(1,7), (4,7), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1081446, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149081, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨295014, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57574, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51430, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197849, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨279014, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163946, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨164329, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨101462, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148188, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨394070, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393941, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50537, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨543753, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50410, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393913, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1257, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨85049, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110650, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164700, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨164656, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨164531, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83164, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨1628, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨99676, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨99632, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨417920, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨99507, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BjCHAkrFAOODAHXRABEfAAPBAAIPAAAOAAKdAAAuAAMVAADsAAOjAADIAAA2AARVAADsAAvLAAUNAACOAAmTAAXJAAESAAZhAACkAAbjAADIAAhPAAedAAAqAAgXAAA8AABkAAldAAkXAAA8AABkAAA2AAsJAAphAAG6AArjAADIAAA4AAuXAAA8AAAcAAxjAADIAA7TAA0hAACkAA4NAA3JAAAQAACYAA6lAACyAAAIABDJABChAA_NAAE8ABBlAACyAAAIAAA4AACMAEkdAB3BABIPAAAOABKVAADsABgTABNhAAC8ABXLABQNAACOABSJAAESABUjAABCABWXAAA8AABkABZjAABCABdNABcJAAAQAACYABfXAAA8AAAGABqNABjLAACOABljAABCABphABoJAACWAACMAAA4ABsjAABCAB0JABzhABwLAACUAByXAAA8AAAGAAA4AB2XAAA8AAAcAClPACONAB7LAACOACFJAB-TAAAQACAhAAEkACCVAADsACEjAAD2AAA4ACHjAAD2ACJVAADsACNTACMhAACwAACYAACMACQlAAEeACSXAAA8ACcTACZLACWJAAESACYhAACwAABKACbjAAD2AAAGACkJAChLACghAAGmAADGACjVAADsAAAIAAAgACnVAADsADrTADGLACrJAAESACtNAACOAC9hACwZAAAoACylAAC0AC0nAACuAC2XAAA8AC4bAACsAC6jAADQAC8pAACgAAB2AC_XAAA8ADBbAACsADFjADElAAAEAABKAABkADiNADJJAAAQADZhADMZAAAoADOlAAC0ADQnAACuADSXAAA8ADUbAACsADWjAADQADYpAACgAAB2ADbZAAAoADhjADeXAAA8ADglAAAEAAD-AACYADohADlZAAAoADnlAAC0AAAIADqXAAA8AAEIAEHNADuLAACOAEAhAD_JADyXAAA8AD0bAACsAD2jAACcAD4nAACSAD6ZAAAoAD8lAABKAD-pAACQAAB2AACMAECZAAAoAEGjAEFlAAAEAABqAAA4AEhJAEKZAAAoAEeLAEZhAEObAACsAEQjAACYAESnAACKAEUXAAA8AEWlAAEoAEYpAACIAAB2AEdjAEclAAAEAABqAAA4AEgXAAA8AAEIAEjXAAA8AAAcAEmVAADsAGuPAFzTAFILAErJAAESAEtZAAAoAEvNAACOAE_hAEyBAAAOAE0lAAC0AE2nAACuAE4XAAA8AE6bAACsAE8jAADQAE-pAACgAAB2AFBXAAA8AFDbAACsAFHjAFGlAAAEAABKAABkAFghAFLZAAAoAFdNAFOJAAAQAFQBAAAOAFSlAAC0AFUnAACuAFWXAAA8AFYbAACsAFajAADQAFcpAACgAAB2AFflAAC0AAAIAFuNAFjJAAAQAFlZAAAoAFnbAACsAFpXAAA8AFtjAFslAAAEAAD-AACYAFwZAAAoAFybAACsAAAMAF1ZAAAoAGNNAF4LAACOAGIhAGHJAF8jAACcAF-bAACsAGAXAAA8AGCnAACSAGElAABKAGGpAACQAAB2AACMAGMjAGLlAAAEAABqAAA4AGpJAGmLAGdhAGSbAACsAGUXAAA8AGWjAACYAGYnAACKAGalAAEoAGcpAACIAAB2AGlnAGgbAAA-AGkjAGjlAAAEAABqAAA4AABoAGobAACsAAAMAGtLAGsbAACsAAAeAACMAHETAG5JAGyLAAESAG0NAAAQAG4jAG3XAAA8AAEIAAA2AG9hAG8jAADQAAA2AHDLAHANAACOAHCXAAA8AABAAAEKAHWhAHPJAHOjAHJNAACcAHLLAACYAHNXAAA8AAEIAAA2AHTNAHSLAACOAACMAHVXAAA8AAAcAACwAODfALGPAILBAHcdAAAuAHelAACyAHyNAHhLAACOAHpTAHkhAAC6AHmJAAE4AHojAADIAACYAHvhAHsJAAE8AHuZAACGAAEAAHxVAAAwAABqAH8TAH1hAAC6AH5LAH4JAAE0AABKAH7jAADIAAAKAH-ZAACGAIIJAIFLAIChAAG6AIEVAAAwAABqAIHjAADIAAAKAIKVAAAwAAFsAI7dAIiNAIPLAACOAIZJAISTAAHOAIUhAAE8AIWVAADgAIYjAADIAAA4AIbVAADgAIdjAADIAIhTAIghAACwAACYAACMAIkVAADgAI4LAItJAIoTAAG8AIqhAAG6AIsjAADIAAA4AI1TAIwhAACwAIyjAADIAI0XAAHQAABkAI3XAAHQAAAcAI6XAAHQAAEIAJ_NAI-LAACOAJaJAJBhAAE8AJTTAJEVAAIKAJGZAAFQAJIjAADIAJKnAACoAJMXAAAgAJObAAFSAJQlAACyAJSpAACeAAB2AJVlAACyAJZVAJYXAAAAAADGAABqAJclAACyAJ2hAJtTAJgZAACqAJiVAADuAJkXAAC4AJmnAACoAJobAACmAJqjAADIAJspAACeAAB2AJ1ZAJwXAAC2AJypAACeAJ0jAADIAAEuAAEAAJ6TAJ5jAADIAACYAJ-VAJ9XAAAAAADGAABqAKBlAACyAKvTAKahAKVLAKGJAAG6AKIZAACqAKKVAADuAKMXAAC4AKOnAACoAKQbAACmAKSjAADIAKUpAACeAAB2AKXZAACqAKZVAADuAAAIAKsLAKrJAKeXAAFWAKgZAAEAAKinAACoAKkVAACMAKmbAAFUAKojAADIAKqpAACeAAB2AABKAKujAADIAAAKAK7JAK4LAKzhAAG6AK3VAK2XAAAAAADGAABqAK6jAADIAAAKALFhALEXAK_ZAAC2ALDLALCpAACeAAG-AAEAAAAgAABKALIlAACyANWdAMNNALMLAACOALuhALhTALQJAAE8ALSBAAAuALUZAACqALWVAADuALYXAAC4ALanAACoALcbAACmALejAADIALgpAACeAAB2ALjJAAE8ALlBAAAuALtZALoXAAC2ALqpAACeALsjAADIAAEuAAEAAMETAMBJALyZAAFQAL0VAAIKAL2BAAAuAL4XAAAgAL6nAACoAL8bAAFSAL-jAADIAMApAACeAAB2AMDjAADIAACYAMGjAADIAMMVAMLZAMKXAAAAAADGAABeAAA4AM1hAMoTAMjLAMSJAAG6AMUBAAAuAMWZAACqAMYVAADuAMaXAAC4AMcnAACoAMebAACmAMgjAADIAMipAACeAAB2AMlZAACqAMnVAADuAAAIAMyLAMrJAAG6AMxXAMuZAAC2AMwpAACeAAG-AAAgAM0jAADIAAAKANVJANSLANJTAM6XAAFWAM8BAAAuAM-ZAAEAANAnAACoANCVAACMANEbAAFUANGjAADIANIpAACeAAB2ANLjAADIANRVANQZANPXAAAAAADGAABeAAA4ANUjAADIAAAKAABKANshANZjAADIANjNANcJAAE8ANeLAACOANiTANhVAADuAAA2AAEWANrLANoTANnVAADuAAA2ANqJAAG6AAG4AAAKAOCTAN5NANwLAACOAN0JANzVAAIKAABSAN4VAN3jAADIAACYAABSAOBJAN-LAN9XAAFWAAGyAOAjAADIAAAKAABKAACwAOJVAOGlAAACAOIXAAAAAAFuAONlAOMjAAAEAAByAADaAXiBAS5PAO4dAOTlAABUAOlNAOWLAACOAOeJAOZhAACWAObTAAE4AOdVAAAwAABqAOgVAAAwAOkhAOjTAACwAACMAAD-AOvTAOohAACwAOsLAOrJAAE0AABKAOuVAAAwAAAIAOxVAAAwAO3JAO2hAO1LAACUAAAIAABqAAFsAQmNAO7LAACOAPtJAO-TAAE4APkhAPBVAAAwAPTRAPEfAAE6APGZAACGAPIjAACcAPKnAACSAPMXAADMAPObAACCAPQlAABKAPSpAACQAAB2APVjAACcAPjfAPYZAACGAPanAACSAPcXAADMAPebAACCAPglAABKAPipAACQAAB2AAByAPmVAAAwAPoZAACGAPsjAPrlAAAEAABqAAA4APvVAAAwAQlTAQQhAPzZAACGAP1lAABmAQDRAP4fAACkAP6nAACEAP8XAADMAP-bAACCAQAjAACaAQCpAACAAAB2AQPfAQGnAACEAQIXAADMAQKbAACCAQMjAACaAQOpAACAAAB2AADaAQSZAACGAQaRAQZlAQWfAAFEAQYjAAAEAACYAAD-AQkfAQjnAQebAACCAQijAQhlAAAEAAD-AACYAACKAAFCAACMARalAQpVAAACARJTAQshAABmARELAQvJAAE0AQ7RAQyfAAFEAQ0ZAACGAQ2bAACCAQ4XAADMAQ6jAAAEAABkAQ9bAACCARDfARAXAADMARCjAAAEAABkAAGMARGbAACCARIXAADMAAEIARLZAACGARVJAROjAAAEARUhARRLAAEoARTXAADMAAAGAAA4ARZLARYbAACCAAAeAACMASITAR_LAReJAAE0AR-hARhZAACGARjVAAAwARxRARmfAACkARonAACEARqXAADMARsbAACCARujAACaARwpAACAAAB2AR9fAR0nAACEAR2XAADMAR4bAACCAR6jAACaAR8pAACAAAB2AADaAABKASFhASCZAACGASEVAAAwAAAIASHVAAAwAAAIAS2JASzhASuLASdRASOfAAF-ASQZAACGASSnAACKASUVAAAwASWXAADMASYbAACCASajAACYAScpAACIAAB2ASfbAACCAStfASiXAADMASknAACKASmVAAAwASoZAACGASqjAACYASspAACIAAB2AAGCASwbAACCASyVAAAwAAAIAS1VAAAwAABqAS4VAAAwAAFsAWNdAUmNAS9LAACOATrJATAhAACWATkTATDVAAIKATFZAAFQATVRATIfAAFOATKjAABCATMnAAB8ATOXAAAgATQbAAFSATSlAABUATUpAAB6AAB2ATXjAABCATjfATanAAB8ATcXAAAgATebAAFSATglAABUATipAAB6AAB2AAByATmlAABUATqVATpXAAAAAADGAABqAUBVATulAAACAT8hATxTAAB0ATzXAAAAAT5RAT2fAADUAT4jAABCAAEuAT7jAABCAAEuAT-XAAAAAUAjAABCAACYAUlTAUihAUFZAAB4AUHlAABUAUVRAUKfAACkAUMnAAB8AUOXAADKAUQbAAB-AUSjAABCAUUpAAB6AAB2AUhfAUYnAAB8AUaXAADKAUcbAAB-AUejAABCAUgpAAB6AAB2AADaAUkjAABCAACYAACMAUolAABUAV4TAVPhAVMLAUtJAACUAUvVAAB0AUxZAAB4AU_RAU0fAACkAU2nAAB8AU4XAADKAU6bAAB-AU8jAABCAU-pAAB6AAB2AVLfAVCnAAB8AVEXAADKAVGbAAB-AVIjAABCAVKpAAB6AAB2AADaAVOVAAB0AAAIAV1LAV0JAVjRAVUfAAF8AVWXAAFWAVYZAAEAAVanAAB8AVcVAACMAVebAAFUAVgjAABCAVipAAB6AAB2AVlXAAFWAVzfAVoZAAEAAVqnAAB8AVsVAACMAVubAAFUAVwjAABCAVypAAB6AAB2AAFuAABKAV3jAABCAAAKAWIJAWDhAV8LAACUAWCVAV_XAAAAAWBjAABCAAAGAAAIAWHVAWGXAAAAAADGAABqAWMVAWLXAAAAAAAgAAFsAXdVAWyJAWbTAWSNAAIKAWULAACMAWWlAAACAWajAWZXAAAAAAGyAAAKAWxhAWkLAWfNAACOAWhlAAACAWjXAAAAAAGyAWqNAWnXAAAAAWplAAACAAGyAWsXAAAAAWwjAWvlAAACAAGyAAAGAACwAXMNAW1LAACOAXDjAW4lAAACAW-TAW7hAAA4AW9XAAAAAAGyAXChAXBXAAAAAAGyAACwAXLTAXKhAXHlAAACAXJXAAAAAABwAACYAAEWAXYTAXVhAXQlAAACAXSjAAA4AXUXAAAAAABwAXXXAAAAAABAAXchAXbXAAAAAAAgAACwAXhjAXglAAAEAABSAAA2AfCJAbBNAZaTAXnLAACOAX9hAXqVAAIKAXsZAAFQAX2RAXvfAACkAXzPAXydAACwAAAuAX1jAACcAACiAX6dAX5PAACwAAAOAX8jAACcAABWAX_VAAIKAY5RAYgfAYDZAAFQAYFlAAGSAYTPAYIdAAAqAYKXAAAgAYMnAAGOAYObAAFSAYQjAAICAYSpAAGQAAB2AYfdAYWXAAAgAYYnAAGOAYabAAFSAYcjAAICAYepAAGQAAB2AABSAYyPAYxdAYkZAAFQAYmjAAHuAYoXAAAgAYqnAAGeAYsbAAFSAYulAAG4AYwpAAGcAAB2AAAuAY0ZAAFQAY4jAY3lAAAEAADcAACiAZNdAZMPAY9ZAAFQAY_jAAHuAZLfAZCXAAAgAZEnAAGeAZGbAAFSAZIlAAG4AZKpAAGcAAB2AAByAAAOAZZfAZQZAAFQAZYPAZTXAAAgAZXjAZWlAAAEAABcAABWAAAOAAAuAa2hAZdLAACOAZfjAACcAabPAaAdAZjVAAIIAZlZAAGgAZzRAZofAAAqAZqXAABAAZsnAACSAZubAAGaAZwlAABKAZypAACQAAB2AZ_fAZ2XAABAAZ4nAACSAZ6bAAGaAZ8lAABKAZ-pAACQAAB2AAByAaSRAaRfAaEVAAIMAaGXAABIAaIbAAGMAaKnAACSAaMZAAGKAaOlAABKAaQpAACQAAB2AAAuAaafAaZXAaWVAAAAAaYZAAC2AABWAABYAAAuAavfAauRAafVAAIMAatdAaiXAABIAakbAAGMAamnAACSAaoZAAGKAaqlAABKAaspAACQAAB2AAA2AAAOAa1RAa0VAazXAAAAAADkAACiAAAOAa8VAa5lAAACAa7XAAAAAADGAbAlAa_jAAAEAAA4AABqAeLLAcoTAbXhAbGVAACMAbQRAbJfAACkAbNPAbMdAACwAAAuAbPjAACYAACiAbUdAbTPAACwAAAOAbWlAAEoAABcAbZXAAFWAcPRAb4fAbdlAAFmAbfjAAIEAbrPAbinAAFKAbkZAAEAAbmpAAFkAboVAACMAbqbAAFUAAB2Ab3dAbunAAFKAbwZAAEAAbyVAACMAb0bAAFUAb2pAAFkAAB2AABwAcKPAcJdAb8VAACMAb-jAAEWAcAZAAEAAcCnAAEcAcEbAAFUAcGlAAHUAcIpAAGqAAB2AAAuAcOjAcNlAAAEAAHCAADkAcjdAciPAcTVAACMAcVjAAEWAchfAcYZAAEAAcanAAEcAccbAAFUAcelAAHUAcgpAAGqAAB2AAByAAAOAcnlAcmjAAAEAABYAAGwAeAhAcrlAAEoAdlRAdKfAcvVAAIOAcxZAAFCAc9PAc0XAAFqAc2bAAFoAc4nAACKAc6jAACYAc8pAACIAAB2AdJdAdAXAAFqAdCnAACKAdEbAAFoAdGjAACYAdIpAACIAAB2AABSAdcPAdbdAdOVAAEKAdQZAAEqAdSXAAHSAdUnAACKAdWbAAGoAdYjAACYAdapAACIAAB2AAAuAdejAACYAdkdAdjXAdiVAAAAAACiAADkAAAuAd5dAd4PAdpVAAEKAd3fAdsZAAEqAduXAAHSAdwnAACKAdybAAGoAd0jAACYAd2pAACIAAB2AADaAAAOAd_fAd-XAd9VAAAAAABcAAGwAAAuAeGVAeDlAAACAeFXAAAAAADGAeKlAeJjAAAEAAA4AABqAefVAeOlAAACAeQXAAAAAeejAeZRAeUfAAByAeYPAeXdAAA2AAAuAAHCAeddAecPAAA2AAAOAAGwAAAGAfBlAeijAAAEAfAXAelZAAC2AezfAeoRAAFuAeydAetTAesPAAGyAAAOAexhAewPAAGyAAAOAAA4AABWAe_PAe-RAe5TAe4dAAGyAAAuAe9hAe8dAAGyAAAuAAA4AAByAACiAAAGAAAIAhQNAfFLAACOAgVVAfqjAfJlAAACAfbRAfMfAAByAfQPAfPdAAA2AAAuAfWTAfThAAA4AfVXAAAAAAHCAfahAfZXAAAAAAHCAAC6AffdAfePAAA2AAAOAflTAfihAAA4AfkXAAAAAAGwAfphAfoXAAAAAAGwAAC8AgETAgDhAfulAAACAfwXAAAAAf8PAf5RAf0nAABoAf2dAACwAf4fAACkAAAuAf7dAACwAABYAgCfAgBdAgARAACkAAAOAABwAADkAACYAgOPAgJRAgIXAAAAAAEuAgNdAgMXAAAAAAEuAAD6AgUfAgTdAgSXAAAAAAEuAAEWAAIGAgzhAgyTAgjRAgafAACkAgePAgddAACwAAAuAgijAghlAAAEAADcAACiAgndAgmPAACwAAAOAgxlAgqjAAAEAgwPAgvfAguXAADGAABYAAAuAAAOAABcAACMAhPTAhERAg7PAg6jAg5lAAAEAAD-AACYAhDfAhCdAhBjAhAlAAAEAAD-AACYAAEKAAISAhOfAhNdAhMjAhLPAhKlAAAEAAD-AAAOAACYAAEsAAIOAACMAjsTAijhAhwVAhVlAAACAhXjAAA4AhZXAAAAAhnPAhkRAhdnAABoAhjLAhgdAACwAhifAACkAAAuAAAGAhmdAACwAABYAhvfAhudAhtLAhsRAACkAAAOAAAGAABwAADkAiIlAhzjAAAEAh1XAADGAh_fAh4RAACkAh-dAh9LAh8PAACwAAAOAAAGAABYAiHPAiGRAiFLAiEdAACwAAAuAAAGAAByAACiAiaRAiXPAiWLAiRZAiOdAACwAiQfAACkAAAuAiTdAACwAiVfAACkAAAuAAAIAiZfAACkAADcAiifAihdAigLAifPAACwAAAOAAAIAABcAADaAjZLAjCXAjBlAioVAAAAAiyRAirfAAFuAivPAiudAAGyAAAuAixjAAAEAACiAi2dAi1PAAGyAAAOAjAPAi5ZAAC2Ai_fAi-bAi9jAAAEAABWAAAyAAAuAAAOAABKAjQRAjJPAjIlAjHjAAAEAABkAABKAjPfAjOlAjNjAAAEAABkAABKAAHKAjYfAjXdAjWlAjVjAAAEAABkAABKAAA0AABIAjfVAjejAjdlAAACAABKAACYAjrlAjkRAjjjAAAEAACYAjqdAjpfAjojAAAEAACYAAIOAAEsAAAIAkUhAjxVAjwXAAAAAAAgAkTLAkSlAkRXAkARAj3fAAFuAj7PAj6dAAGyAAAuAj9ZAAC2Aj_jAAAEAACiAkEdAkDPAAGyAAAOAkQPAkHZAAC2AkPfAkOpAkNbAkMjAAAEAABWAAAeAAGkAAAuAAAOAAAcAAFsAACMAkqlAkbRAkYVAAACAkajAAAEAAA4AkpdAkofAkfVAAACAknXAkiZAAC2AkmLAkljAAAEAAA4AACMAAAcAACkAAC8AABKBEdDAw-BApVRAlcfAkxPAAAOAkzdAAAuAk1lAACyAk5jAk4XAAA8AAGyAlLhAk8TAACkAlEJAk_NAAE8AlDLAlCVAAIOAAA2AAAKAlKNAlJLAlIVAAD4AAA2AAEWAAG4AlbTAlUJAlPNAAAQAlTLAlSVAACMAAA2AAAKAlaNAlZLAlYVAAD4AAA2AACYAABKAACwAnmdAlfPAAAOAlhlAABUAmpNAmCTAllJAAAQAl3LAloXAAA8AlqZAAECAlsnAAEGAluhAAC8AlwVAAD4AlybAACsAl0jAAD8Al2pAAB6AAB2Al5hAAC8Al7XAAA8Al9bAACsAmBVAmAnAABaAACKAAD-AmYLAmVhAmGJAACWAmIXAAA8AmKZAAECAmMnAAEGAmOVAAD4AmQbAACsAmSjAAD8AmUpAAB6AAB2AmXVAAD4AABqAmkhAmbJAACWAmdXAAA8AmjZAmgbAAAmAmijAABWAAEuAAEAAmoVAmnXAAAkAADGAABqAnJTAmshAAC8Am-LAm9JAmwXAAA8AmyZAAEAAm0nAAEEAm2VAACMAm4bAACsAm6jAAD6Am8pAAB6AAB2AABKAnAXAAA8AnIjAnHVAnEZAABWAnGpAAB6AAGAAAAIAAAGAnLXAAA8AnlJAncLAnbhAnQZAAEmAnSVAAEsAnUbAACsAnWjAACYAnYnAACKAnapAAB6AAB2AADGAnkVAnfbAACsAnjjAniZAABWAAAMAAAGAAAIAAAgAnoPAAAOAogVAoLTAnwhAntlAABqAnvXAAAkAAGyAn-JAnzNAAAQAn1LAACMAn3XAAAkAn9jAn6bAACsAn8lAADAAAGyAAAGAoINAoBLAAD4AoDXAAAkAoHjAoGlAADAAAGyAABwAoKXAAAkAABAAoNXAAAkAobNAoQLAAD4AoahAoVJAoUlAABKAAGyAoZjAoYlAADAAAGyAABwAACwAofJAoelAADAAAGyAAAgAo4TAo3lAokhAAC0AouJAonNAAAQAorLAoqjAAEMAAA2AotXAAA8AAEIAo2LAozNAoyjAAAKAAA2Ao1XAAA8AABAAAEKAABSApUhApHJApGjAo9LAACYApDNApAXAAA8ApClAABKAABSApFXAAA8AAEIAAA2ApRNApQLApPjApMXAAAGApOlAAAKAABSAAA2AACMApTXAAA8AAAcAACwAt3fArgPApZdAAAuApblAACyAqlNAp4TApfJAAE4ApvLApijAAHoApkbAACCApmpAACeApoXAADMApqnAAFYApsVAAH8ApuZAAFaAAB2ApxhAAC6Ap3jAp0XAADEAp2VAACiAAD-AACYAqQLAqLhAp8JAAE8Ap-jAAHoAqAZAAFaAqCnAAFYAqEVAAH8AqGXAADMAqIbAACCAqKpAACeAAB2AqNjAAHoAqPVAAH8AAA4AqahAqTJAAE8AqVXAADMAqZZAqYjAADiAAEuAAEAAqejAqdXAADEAADGAqkVAqjJAqibAACCAAC-AACYAAA4ArBTAqohAAC6Aq6LAq5JAqsjAAIGAquZAAEAAqwVAACMAqyXAADMAq0bAACCAq2nAAFMAq4pAACeAAB2AABKArAjAq9XAADEAq_VAACiAAAIAAAKArdJArWLArThArGjAACYArIZAAE-ArKVAAISArMXAADMArObAACCArQnAACKArSpAACeAAB2ArVXAADMAADGArcjArZXAADEArbVAACiAAAIAAAKArfXAADMAAAgAridAAAuAsyjAsJNArmLAAHoAr4hArvTArqJAAE8ArslAACyAruVAAA4AABSArxJAAE8Ar3VAr0XAADEAr2lAACyAAGyAACMAsITAsBJAr8VAAHYAr-XAAAgAsAlAACyAABSAsHVAsEXAADEAsGlAACyAAGyAAEKAACwAshTAsQhAsNVAAA4AsPlAACyAABSAseJAsXLAsUXAADEAsWlAACyAAGyAsZlAACyAsdVAscXAADEAAGyAAAIAsglAACyAABKAstJAsshAslLAACYAsnlAACyAsrVAsqXAADEAAGyAAAIAACwAsxhAswlAACyAAG4AACwAtWhAs1lAACyAtDNAs4JAAE8AtCVAs9LAs8XAAEIAABwAtBTAtAXAAC4AABwAAEWAAA2AtVLAtKTAtJVAtIXAAC4AABwAAA2AtUJAtTVAtSXAtRZAtQbAAIAAAIQAABuAABwAAA2AAG4AAAKAt2TAtnJAtgNAtfVAtcLAACMAteXAAAcAABwAAA2AtkLAtjVAACMAAA2AtmlAACyAAAKAt1LAtwNAtvVAtslAAAIAtuXAAEIAABwAAA2At0XAtzlAACyAABKAABAAACYAACwAuzlAt6dAABUAuyPAubTAt-hAABmAuMJAuBNAAE4AuHLAuEVAABOAuGjAAH6AAByAuJVAABOAuLXAADMAAEIAuYLAuVNAuQVAAAIAuSZAAFaAuUjAAAKAAByAuXXAADMAABIAuaVAABOAAIOAudVAABOAupJAuohAuhNAABKAulLAukjAACYAAByAunXAADMAAEIAACkAuxLAuuNAutjAAAKAAByAuwXAADMAAAcAACMAAAqAw9VAv8TAvZPAvINAu5JAAE4Au7LAAH8AvBhAu-dAACwAvAXAADMAAFuAvHjAvEdAAA2AvGbAACCAAGCAACYAvShAvLdAACwAvNjAAA4AvRLAvQXAADMAADqAAAKAvYJAvVLAACMAvXbAACCAAGCAABKAv7dAvehAvdXAADKAAFuAvuJAvjNAviXAAAcAAFuAvlLAACMAvtjAvsbAvppAAB6AvrZAABEAAGAAAGCAAAKAv6NAvzLAvyXAAEIAAFuAv5jAv4XAv3nAAH2AACKAAFuAACYAABKAAAqAweNAwFLAwAPAAH8AwEdAwDXAAEIAAFuAAAqAwdhAwOJAwJdAACWAwNPAwMXAADMAAFuAAAqAwcjAwVPAwSdAAA2AwUbAACCAAGCAwbdAwaXAwZnAAH2AAFKAAFuAAAqAAIEAACkAw8JAw7hAwsLAwndAwkPAAEKAwmXAAH-AAFuAwrPAwqXAADMAAFuAAAqAw6jAwxPAwwbAACCAAGCAw5dAw4bAw1pAAB6Aw3ZAABEAAGAAAGCAAAqAAAKAACkAAGSAADaA36RAx_fAxClAACyAx6dAxFPAAAqAxfTAxSNAxJJAAAQAxNLAxMZAAECAACGAxPhAACkAxRXAAA8AAE2AxcLAxVhAACkAxbJAxYjAAIEAxabAACsAADwAABKAxeXAAA8AAEyAx1hAxqNAxnLAxkJAAE8AxmZAAECAACGAxpJAAE8AAE0AxyLAxvJAxuZAAFCAACGAxxXAAA8AAAgAx0XAAA8AAEyAx5jAx4XAAA8AADGAACaAx-VAx9jAAByAABCAADWA2RPAz4dAyDlAAEeAzDNAyqLAyNJAyITAAAQAyKhAAEkAyMVAAD4AABqAyPVAAD4AyRZAAECAydTAyUXAAA8AyWnAAEiAyYpAAEgAyabAACsAycjAAEaAAB2AyphAygXAAA8AyinAAEiAykbAACsAymjAAEaAyopAAEgAAB2AABqAy0JAytTAAAQAyvhAAEkAyzVAyyXAAAkAADGAABqAy-hAy3TAACwAy5XAAA8Ay9VAy8jAAA2AAEuAACMAzCVAzBjAAA2AACYAAD-AzzLAzaTAzXJAzIhAACwAzKjAAEWAzMbAACsAzOVAACMAzQnAAEcAzSXAAA8AzUZAAEAAzWpAAEgAAB2AzZhAACwAABKAzuhAzrJAzejAACYAzgVAAEKAziZAAEqAzkXAAA8AzmbAACsAzonAACKAzqpAAEgAAB2AztXAAA8AAAgAzyVAzxXAAAkAADGAABqAz3VAz2jAAA2AAAKAAAIA1ATA0RNAz8JAAAQA0ILAz_VAAD4A0BZAAECA0HlA0EhAAC0A0GjAAAKAABCAADWA0QhA0LlAAC0A0PVA0OjAAA4AABCAADWAACUA0xLA0chA0VlAAC0A0bVA0YJAACMA0ajAAA4AABCAADWA0oJA0fVAACMA0hbAACsA0njA0kXAAA8A0mlAAEMAADWAABCA0qXAAA8A0wVA0vjA0ulAADAAABKAABCAAEOA0_lA00hAAC0A02XAAA8A0-JA05bAACsA09nA08VAADAAAEIAAAYAACUAAGGA1uVA1bNA1ELAAD4A1QhA1HXAAAkA1LJA1KjAAEwAABCA1PjA1OlAADAAAG0AABCA1SXAAAkA1aJA1ZZA1WbAAAmA1YlAADAAAC-AAB4AACUA1dXAAAkA1tJA1qLA1jhA1ijAACYAABCA1pZA1mbAAAmA1olAADAAAC-AAB4A1slAADAAAGGAAAgA2QhA2BNA18LA17jA10JAACYA12ZAAECA14XAAAGA16lAAAKAADWAABCA2AJA1_lAABKAADWAACMA2JLA2GJA2FjAACYAABCA2IXAAA8AAAcA2PJA2OlA2NXAAA8AAEIAAAIAACMAAB0A35VA3ETA2pNA2WJAAAQA2YLAAD4A2ghA2blAABqA2djAAA4A2fbAACsAADwA2odA2jXAAAkA2lbAACsA2nlAADAAAE2AACUA21hA2slAABqA2yLA2vjAAA4A2xbAACsAADwA20jAAA4AAAKA3BLA24JAACMA26XAAAkA3AdA29bAACsA2_lAADAAABKAABAA3DXAAAkAAEyA3iLA3HNAAD4A3XhA3UJA3LXAAAkA3NlAADAA3TdA3QbAACsA3SjAACYAADwAAGyA3WbAACsAAFSA3hdA3aXAAAkA3gJA3dbAACsA3flAADAAAC-AAAgAACwA34JA3lXAAAkA33NA3whA3plAABKA3vdA3sbAACsA3ujAAEwAADwAAGyA32dA3zbAACsA31lAADAAAC-AACwAAEyAAE0AAAwA-ufA7XPA5udA3_XAAHQA47NA4kLA4JJA4ETAAHOA4GhAAE8A4IlAACyAADGA4LVAAH4A4NZAAFgA4PnAAFYA4ZTA4SbAAFiA4UjAAHoA4WlAACyA4YpAACeAAB2A4jhA4cjAAHoA4ebAAFiA4glAACyA4ipAACeAAB2AABoA4sJA4nTAAHOA4phAAE8A4rlAACyAADGA42TA4vhAACwA41jA4yVAAA2A40lAACyAAD-AACYA46VA45jAAA2AAEuAACMA5pLA5iJA5PhA5ATAACwA5CVAAEKA5EZAAEqA5GbAAFiA5IjAACYA5KlAACyA5MnAACKA5OpAACeAAB2A5fTA5SVAACMA5UjAAEWA5WZAAEAA5YbAAFiA5alAACyA5cnAAEcA5epAACeAAB2A5hlAACyAADGA5oTA5lhAACwA5nlAACyAABKAAAgA5tVA5sjAAA2AAAGAAEIA6gNA5zLA5yjAAHoAABCA6NJA6ATA53hAAE8A59VA56XAAAcA58jAAHYAABCA5_lAACyAADWA6ChAAE8A6MVA6LZA6GlAACyA6KXA6JjAADEAABCAADGAAB4AAB0A6fhA6WTA6RlAACyA6VjA6UVAAA4AADWAABCA6ejA6ZlAACyA6dVA6cXAADEAAG0AACMAABCAACUA7ULA65TA6shA6rjA6mJAACYA6olAACyA6qVAAA4AADWAABCA62JA61jA6wXAADEA6yVAACMA60lAACyAADWAABCA64lAACyAABKA7DhA6-JA69jAACYAABCA7CXA7BjAADEAABCAAAgA7TVA7OJA7NZA7IlAACyA7MXA7LjAADEAABCAADGAAB4A7SZA7RlAACyAABKAAB4AAB0A7WlAACyAAGGA97dA8kNA71LA7cjAAHoA7qTA7jJA7ghAAE8A7iVAACMAAAwA7lnAAFYA7pbA7oZAAAMAACGAAGuA70hA7tnAAFYA7vlAACyA7zbA7yZAAAMAACGAADwAACaA8PJA8ETA75hAAE8A8DVA78XAAAcA7-bAAFSA8AlAACyA8CjAAHYAADwAAAwA8GhAAE8A8OjA8JlAACyA8NVA8MXAADEAADGAAAwAACaA8jTA8ahA8TlAACyA8ZVA8WjAAA4A8YbAACmAADwAAAwA8clAACyA8iVA8hjA8gXAADEAAE2AACYAAAwAAE0A9aLA83TA8whA8vVA8qlAABqA8sjAAA4A8ubAACmAADwAAAwA80JA8zVAACMAAAwA82lAACyAABKA9PhA9CJA87jAACYA89lAACyA9BbA9AZAAIAAACGAADwA9ObA9NVA9MXA9LZA9IjAADEA9KlAACyAAHyAACGAAAgAAAwAAFSA9RlAACyA9ZJA9YVA9XjA9WXAADEAADGAACaAAAwAABKA9sTA9fhA9ebAACmAAFwA9hlAACyA9rJA9qbA9pVA9oXA9njAADEAAAKAAEyAAAIAAFwAABKA96JA95bA94VA93XA9yjAADEA92ZA91lAACyAAAKAACGAAEyAAAwAAFwAAE0A-tjA-WhA-HNA-ALAAHoA-ETA-DVAAA4AAAwA-GJAAE8AAE0A-LTA-KVAAA4AAAwA-RLA-OJAACYA-QlAACyAAG4A-VJA-UlAACyAAGGAAE0A-sTA-fNA-aLAAHoA-eJA-dVAAHYAAAwAACUA-nLA-kJA-jVAACMAAAwA-mlAACyAABKA-rJA-qlAACyAAGGAACUAACwAABCBCUPBALdA_kVA-zjAAA2A_HTA-2lAABSA--JA-7NA-6XAAAcAADqA-9LAACMAAAKA_AhAACwA_GNA_FLA_EXAAEIAADqAACYAABKA_VJA_UhA_LLAAEKA_RNA_OlAABKA_QXAABAAADqA_TlAABSAAAKAACkA_dNA_cLA_ZlAAAIA_bXAAEIAADqAAIEA_jhA_iLA_hlAABSAAGSAAIEAACkBAKjBAJlA_4hA_pTAACwA_xJA_sNAABKA_uLAACYA_wXAABwAAEIA_1NA_0LAAAKAACMA_3XAABwAAAcBACJBABTA_8NAAG4A_-LAAEWBAAXAABwAAEIAACkBAGNBAFLAAAKAAIOBAIXAABwAAAsAADaAAByBCTVBBOLBAhNBAYTBARJAACMBAXjBAUlAAAIBAWXAAAGAAFuAABCBAghBAfjBAclAAAIBAeXAAAGAAFuAABCAACkBA3TBAmhBAljAAA4AABCBAoJAACMBA2XBA1ZBA0bBAzjBAylBAxnBAwpAAB2AACQAAB8AABKAABCAAGMAAF4AABIBA9JBA8hBA7jAACYAABCAACkBBNhBBMZBBLXBBKbBBJjBBIlBBHnBBGpAAB2AAGQAAB8AAGSAABCAAFSAAAgAAF4AACkBBwNBBlTBBgJBBXhBBUlAABKBBWXAAAcAAFuBBZXAAAcBBfZBBcbAAAeBBelAAFsAAFuAAF4BBkhBBjjAAA4AABCAACUBBvJBBuhBBtjBBqlAABKBBsXAABkAAFuAABCAACkAAF8BCMJBCLjBCKZBCJlBCATBB3hAAA4BB_nBB-XBB9bBB8pAAB2AAF2AAF6AAGIAAB8BCInBCHXBCGbBCFpAAB2AAF2AAF6AAGIAAB8AAGGAAF4AABCBCSTBCRhBCQjAAA4AABCAACUAAF8AADUBEcdBEbjBDYLBCrNBCqVBCjTBCcJAACMBCelAAAIBCinBChXAAAGAAFuAAF0BCllAAAIBCphBCoXAAAGAAFuAACkAAAwBCzJBCuhAACYBCyTBCxVAACMAAAwAACkBDHTBC4hBC3VAAA4AAAwBDGVBDFbBDEXBDDZBDClBDBnBDApAAB2AACQAAF0AABKAACGAABIAAGMAAAwBDXhBDWVBDVbBDUXBDTZBDSlBDRnBDQpAAB2AAGQAAF0AAGSAACGAAAgAAFSAAAwAACkBD2NBDvJBDmTBDlVBDehAAA4BDgXAAAcBDibAAFSBDklAAFsAAFuAAAwBDuhBDplAABKBDtVBDsXAABkAAFuAAAwAACkBD1hBD0TBDzVAAA4AAAwAAE0AAF-BEUJBETVBESbBEHTBD8hAAA4BEGpBEFXBEEZBEDlBECnAAB2AAF0AAGEAACGAAEyAAFyBERnBEQXBEPZBEOlBENpAAB2AAFyAAGEAACGAAEyAAF0AAFwAAAwBEaTBEZhBEYVAAA4AAAwAAF-AAE0AADyAAAqBaLBBQyRBJ5fBGgPBEjdAAAqBEllAAFEBFrNBFMLBEvJBEqTAAE4BEshAAE6BEuVAAH8AABqBExZAAFaBEzVAAH8BE_TBE2XAADMBE4nAAFcBE6pAAFABE8bAACCBE-jAAHqAAB2BFLhBFCXAADMBFEnAAFcBFGbAACCBFIjAAHqBFKpAAFAAAB2AABqBFWJBFPTAAE4BFRhAAE6BFVVBFUXAADMAADGAABqBFghBFZTAACkBFfVBFcjAAByBFeXAADMAAEuAACMBFmTBFljBFkVAAByAAD-AACYBFqVBFpjAAByAACYAABqBGbLBGATBFvhAACkBF_JBFyjAAIEBF0VAACMBF2ZAAEABF4XAADMBF6bAACCBF8nAAFKBF-pAAFAAAB2AABKBGUhBGRJBGEjAACYBGGVAAIOBGIZAAFCBGKXAADMBGMbAACCBGOnAACKBGQpAAFAAAB2BGTXAADMAAAgBGaJBGZVBGYXAADMAADGAABqAABKBGfVBGejAAByAAAKAAAIBIedBGjlAABUBHlNBHKLBGtJBGoTAAFOBGqhAACWBGsVAAH0AABqBGvVAAH0BGxjAAD8BG9TBG0bAAFGBG2pAAB6BG4XAAFIBG6ZAAFeBG8nAAEGAAB2BHJhBHAZAAFeBHCnAAEGBHEXAAFIBHGbAAFGBHIpAAB6AAB2AAA4BHUJBHNTAAFOBHPhAACWBHTVBHSXAADOAADGAABqBHehBHXTAACkBHdVBHaXAADOBHcjAAByAAEuAACMBHkVBHhXAADOBHjjAAByAACYAAD-BH_TBHohAACkBH6LBH5JBHsjAAIEBHuVAACMBHwXAAFIBHyZAAEABH0bAAFGBH2nAAFKBH4pAAB6AAB2AABKBH-jBH9VAAByAAAIAAAKBILVBICXAADOBIKJBIHLBIGhAAIOAADGBIJjAAByAAAGAAAgBIdJBIchBIbLBIQjAACYBISXAAFIBIUZAAFCBIWbAAFGBIYnAACKBIapAAB6AAB2AAAIAABqAAFsBJGVBIhjAAByBIjlAADaBI1hBIsJBIpNBIoXAAAsAABwBIrLAAIOAAAKBIuTAACkBI0NBIzLBIyXAAEIAABwAAEWAAG4BJFTBI-JBI7NBI6XAAAcAABwBI9LAACMAAAKBJENBJDLBJCXAAEIAABwAACYAABKAACwBJ4jBJlTBJYJBJRNBJMhAACkBJOLAAIEBJQlAAGSAABSBJTLAAIEBJXlBJWXAADqAAEIAAAIBJahAACkBJkLBJfNBJelAAAKAABSBJjlBJiXAADqAABAAABKAAEKBJ3lBJwJBJvhBJqNAABKBJsLAACYBJuXAADqAAEIAACwBJ0NBJzLAAAKAACMBJ2XAADqAAAcAABSAAA2BNHPBK2dBJ9lAABUBKbNBKMhBKBJAACWBKFLBKEjAAD8AADIBKHTAACwBKLVBKKjAAA2AADIAACMBKUTBKPJAAE4BKTLBKSjAAD8AADIAAG6BKaVBKXLAAH8BKZjAAA2AADIAABqBK1LBKkTBKfhAACwBKjJBKijAAEWAADIAABKBKuhBKpJBKoVAAEKAADeBKtVBKsbAACCAAFSAADeBK0VBKzZBKyjAAA2AADIAACqAABqAAHeBL4NBLRLBK6VAAH8BK8ZAAFaBLGTBK_JAAE4BLFlBLChAABmBLEjAAAKAADIAADeBLQhBLPjBLKJAACYBLMXAAAGBLOlAAAKAADeAADIAACqBLlJBLUTAAE4BLchBLXlAABKBLbjBLaVAAHkAADeAADIBLkVBLjZBLgbAABiBLilAABOAAC-AACqAADuBL3hBLuTBLplAABmBLtVBLsjAAA4AADIAADeBL2ZBLxbAABiBL1lBL0VAABOAACMAAHAAAEAAAG6BMoLBMXTBMEhBL9lAABmBMDjBMAJAACYBMCVAAA4AADeAADIBMQJBMHZAAEABMJVAACMBMPjBMMXAADMBMOlAAH6AADeAADIBMWlBMTXAADMBMVVAABOAAHsAABKBMfhBMcJBMbnAACKAACoBMebAACCAAFSBMnVBMmZBMjbAABiBMllAABOAAC-AACqAADuBNGlBM5TBMshAABmBM4nBMvZAABgBM3pBMyXAADMBM2jBM1VAABOAAEIAAAGAAGAAACoBM9ZBM8nAABgAACoBNFJBNEpBNDhBNCbAACCAAAMAACqAAGAAAEAAAHeBOndBNKlAABUBN-NBNhhBNOJAACWBNSLBNRnAAEGAACoBNYTBNXVBNWnAABoAACoAADeBNgVBNfZBNejBNdbAABEAAHAAADIAAEAAACMBNvTBNmLBNljAAD8AADIBNuJBNtVBNqXAAAcBNsjAAHcAADIAADeAAG6BN9VBN0LBNznAAEGAACoBN8JBN7ZBN6XBN5nAAH2AACoAADGAACqAAG6AABqBOmLBOLTBOGhBOFVBOEjAAA4AADIAADeBOKJBOJVAACMAADeAABKBObhBOQJBOPjAACYAADIBOaVBOTpAAB6BOZZBOYXBOXnAAH2AACoAAAgAAG-AADeBOlVBOkJBOjZBOiXBOhnAAH2AACoAADGAACqAABKAABqAAHeBQxVBPqLBO9NBO8jBO1TBOuJAACMBOwlAAAIBO0ZBOzXAAAGAAGyAAHMBO7hBO4lAAAIBO6XAAAGAAGyAACwAADIBPFJBPATAACMBPEhBPDjAACYAADIAACwBPZTBPKhBPJjAAA4AADIBPYjBPXZBPWXBPVbBPUlBPTnBPSpAAB2AACQAACoAABKAAGaAABAAAHMAADIBPphBPoZBPnXBPmbBPljBPklBPjnBPipAAB2AAGcAACoAAG4AADIAAFSAAAgAAHMAACwBQONBQDTBP-JBPzhBPwlAABKBPyjAAA4AADIBP1XAAAcBP9ZBP4bAAAeBP8jBP7lAAFsAAGyAABwAAHMBQChBQBjAAA4AADIAAG6BQNJBQMhBQLjBQIXAABkBQKlAABKAAGyAADIAACwAAG8BQqJBQpjBQoZBQnnBQeTBQVhAAA4BQdXBQcbBQblBQapAAB2AAHaAAHeAAHgAAHiBQmlBQlXBQkbBQjpAAB2AAHaAAHgAAHiAAHeAACoAAHMAADIBQwTBQvhBQujAAA4AADIAAG6AAG8AADgBYqfBTzPBR-dBQ3lAABUBRZNBRGTBQ7JAAE4BQ_LBQ-ZAAFaAAAoBRBhAACwBRFVBREjAAA2AACYAADsBRQhBRNLBRKJAACWBRMZAAFaAAAoBRPJAACWAAESBRULBRTVAAH8AABqBRYVBRXjAAA2AADQAABqBRpTBRkLBRdhAACwBRjJBRgjAAEWBRiVAACMAADsAABKBRmhAACwBRobAACCAAGYBR5JBR0LBRvhBRuVAAEKAADsBRzVBRyjAAA2AADQAABqBR4VBR3jAAA2AAAKAAAIBR9VBR8jAAA2AAHwAADsBS6TBSZNBSCJAAE4BSGLBSFVAAH8AADsBSQhBSJlAABmBSPZBSMbAABiBSOnAADCAAA-AAAoBSSbAACCBSYlBSXnBSWVAABOAADsAAA-AAGsBS3LBSohBSnVBSelAABOBSmZBShJAACMBSjbAABiBSlnAABoAAA-AAAoAADsBSsJBSrZAAEAAAAoBSuXAADMBSwbAACCBS2jBS1lBS0VAABOAADsAABKAABkBS5bAACCAAGYBTWNBS_LBS-VAAH8AADsBTNhBTMJBTLVBTElAABKBTGXAADMBTIbAACCBTKjAAHkAABsAADsAAESBTVVBTUZBTRbAABiBTTlAABOAAC-AAAoAADsBTuJBTrLBTihBThVBTclAABOBTebAACCBTgnAACKAAA-AADsBTqVBTpZBTmbAABiBTolAABOAAC-AAAoAADsBTtbAACCAAGYBTyLBTxXAADMAAAgAAESBWjdBVCNBURLBT4jAAD8BUGTBT9JBT8VAACMAADsBT_nAAEGBUFVBUClAAAIBUEXAAEIAABsAADsBUQhBUJnAAEGBUPVBUMJAACWBUOXAAEIAABsAADsAADQBUpJBUcTBUVhAACWBUbVBUYXAAAcBUajAAHcAABsAADsBUehAACWBUojBUhlAABMBUnVBUmnBUlXAAH2AADGAACuAABqAADQBVBTBU0hBUtlAABUBUzVBUwnAABoBUybAAB-AAA-AADsBU2lAABUBVAVBU_nBU-jBU9ZBU8bAABEAAGsAAAoAACYAACKAADsAAESBV6LBVXTBVQhBVPVBVIlAABUBVKJAACMBVMnAABoBVObAAB-AAA-AADsBVUJBVTVAACMAADsBVWlAABUAABKBVvhBViJBVhVBVclAABUBVeXAAH-BVgjAACYAABsAADsBVuVBVtZBVsXBVrbBVojAABEBVqlAABUAAHwAAFSAAAgAAAoAADsBVxlAABUBV5JBV4VBV3nBV2XAAH2AADGAACuAABqAABKBWOTBV_hBV-XAADKAABGBWBlAABUBWNJBWMVBWLbBWKXBWJZBWIjAABEAAAKAAAoAABGAAGYAAAIAABKBWiJBWZjBWYbBWTlAABMBWXVBWWZAABEAAAoAAAIAAGYBWhXBWghBWfbBWelAABUAAAKAAGYAADQAAAGAAESBYpjBXmLBW5NBW4VBWxTBWqJAACMBWslAAAIBWwnBWvXAAAGAAGyAAGUBW3hBW0lAAAIBW2XAAAGAAGyAACwAADsBXBJBW8hAACYBXATBW_VAACMAADsAACwBXVTBXGhBXFVAAA4AADsBXUVBXTbBXSXBXRZBXQlBXPnBXOpAAB2AACQAAGUAABKAAAoAABAAAGaAADsBXlhBXkVBXjZBXiXBXhbBXglBXfnBXepAAB2AAGcAAGUAAG4AAFSAAAgAAAoAADsAACwBYGNBX_JBX2TBX1VBXshAAA4BXuXAAAcBX0ZBXxbAAAeBXzlAAFsAAGyAAAoAADsBX-hBX9VBX6XAABkBX8lAABKAAGyAADsAACwBYFhBYETBYDVAAA4AADsAAESAAGmBYiJBYhVBYgnBYfZBYWTBYNhAAA4BYVXBYUbBYTlBYSpAAB2AAGWAAHmAAGYAABGBYelBYdXBYcbBYbpAAB2AAGWAAGYAABGAAHmAAAoAAGUAADsBYoTBYnhBYmVAAA4AADsAAGmAAESAAD2BaKVBZTPBYulAABOBZCNBY5TBYyJAAE4BY0LAAH8BY4hBY3jAAA4AADIAAG6BY7LAAH8BZBhBZAJBY_jAAHkAADIAAESAACkBZSLBZLTBZIhBZHjAAA4AADIBZKJAACMAABKBZRhBZQJBZPjAACYAADIAAGSAACkAAHeBaJdBZwTBZZhBZYjAAA4AADIBZjNBZeLBZdjAAD8AADIBZiJBZhjAAHcAADIAAG6BZrLBZmJAACMBZqjBZplAABMAABKAADIBZvjBZulAABMAAHeAADIBaIhBZ9LBZ2NBZ1jAAD8AADIBZ6JBZ5jAACYAADIBZ8lAABUAAGSBaBNBaAJAACWAAESBaHJBaGjBaFlAABMAAHeAADIAAESAACkAAAqAADsBfrRBcYfBbHVBaQjAAByBaSlAADaBaWPBaVdAAAqAABCBbGdBazTBasNBahJBachAACkBaeLAACMBagbAAFSAADwBajnAADYBapLBaobBanZAAAMAACGAADwBarhAACkAACKBayLBavJAACMBaxhAACkAABKAAAKBbFhBa8JBa3LAAIOBa7NBa6bAAGMAADwAAAKBbENBbDLBbCbBbBZAAAMAACGAADwAAE0AAHyAACaAABCBcXPBbKdAAAqBbyTBbfNBbWJBbPhAACkBbVjBbSLAAIEBbUlAAGSAADWAABCBbYhAACkBbeLBbdjBbclAAAKAADWAABCAACUBbrLBbihAACkBbmJBbljAAIEAABCBbqlBbpXAAFuAAEOAABKBbxlBbuhAACkBbwXAAFuAAEIAAAIBcWhBcHJBb-NBb9jBb4LAACYBb6XAABIBb8lAABKAADWAABCBcCLBcBjAACYAABCBcGlBcFXAAFuAAEIAAAIBcPNBcOLBcNjBcMlAAAKAADWAABCAACMBcVLBcUXBcTlAAFuAADWAAAcAACMAAB0AAAwBdYPBdXdBdWjBcdVAAA2Bc7TBcuJBcnNBcihAACwBckLAAEWBcmlAAG4AADeBcpLAAEWBctlBcsXAABwAAEIAAAIBcwhAACwBc6LBc1NBc0lAAAKAADeBc5lBc4XAABwAAHsAABKAAG6BdVhBdKNBdFJBdALAACYBdCXAABABdElAABKAADeBdJLBdIlAAAKAADeAACMBdQLBdNJAACYBdPXAABwAAAcBdUlBdTXAABwAAEIAAAIAADuAADIAAAuBfqdBevTBeuVBeDNBdwJBdfLAACMBdlhBdilAABKBdkjAAA4AADIBdnXAAAcBdvZBdqbAAAeBdujBdtlAAFsAAHCAADIAACGBd-LBd9jBd0lAAAIBd8ZBd7nBd4hAAA4Bd6XAAAGAAHCAACoAACGAADIBeChBeBjAAA4AADIAAG6BeZLBeIhBeHjAAA4AADIBeKJAACMBeYjBeXXBeWZBeVbBeUlBeTnBeSpAAB2AACQAACoAABKAAHIAACGAAHKAADIBedhBecjAAA4AADIBetJBesjBerZBeqnBepXBeobBenlBempAAB2AAHaAAHeAAFwAAEyAACoAACGAADIAAG6AAAwBfphBfMJBfLjBe0LAACYBe8NBe3lAABKBe7VBe6XAABkAAHCAAAwBfKVBfJZBfInBfHXBfGbBfFlBfEpAAB2AAHaAAHeAAFwAAEyAACoAACGAAAwAADIBfoLBfXNBfWjBfVVBfSXAAAGBfUlAAAIAAHCAAAwAADIBfnlBfmZBflVBfkXBfjbBfijBfhnBfgpAAB2AAHGAACoAADIAAFSAAAgAAAwAACGAAHEAAE0AAC6AAAuBi5fBgydBgxPBgwVBgVTBfyhAACwBgIJBf_NBf2LAACMBf4lAABSBf6XAAAcBf-ZBf9jAAA2AABsAAAoBgBLAACMBgDjAAA2BgHXBgGlAABSAAAKAAAGBgKjAAA2BgULBgPNBgOXAAEIAABsBgTXBgSlAABSAABKAABkAACYBgXjAAA2BgvhBgkJBgbLAAEKBgfNBgeXAABAAABsBgjXBgilAABSAAAKAAAGBguLBgpNBgoXAAEIAABsBgtXBgslAABSAAHwAAAgAAESAADQAADsAAAOBi4PBh9TBh8VBhRNBhGJBg5XAAAcBhFjBg8hAAA4Bg-LAACMBhEZBhBbAAAeBhDlAAFsAAGwAAAoAABCBhQjBhJhAAA4BhPLBhMXAAAGBhOlAAAIAAGwAACUAABCBhnLBhWhBhVjAAA4AABCBhYJAACMBhmXBhlZBhkbBhjjBhilBhhnBhgpAAB2AACQAAB8AABKAABCAAGiAAAoAAA0BhrhBhqjAAA4AABCBh7JBh6jBh5bBh4pBh3XBh2ZBh1lBh0nAAB2AAB8AAGGAAAoAABGAAF2AAGYAABCAACUAADsBi3hBiaJBiZjBiCLAACYBiKNBiJVBiGXAABkBiIlAABKAAGwAADsBiYVBiXbBiWpBiVXBiUZBiTlBiSnAAB2AAB8AAGGAAAoAABGAAF2AAGYAADsAABCBi2LBilNBikVBijjBigXAAAGBiilAAAIAAGwAABCAADsBi1VBi0jBizZBiyXBixbBiwlBivnBiupAAB2AAGkAAB8AAG2AAFSAAAgAAAoAABCAADsAAESAAC8AAAOBjBPBjAdBi_VBi-jAAA2AADIAADsAAAuAAAOChaFCBpDBr8BBmdRBjQfBjJPAAAOBjLdAAAuBjNVAADsBjPjAADIAAA2BlYdBjTPAAAOBkPTBjWhAAC8Bj0JBjZLAAESBjrNBjcVAADsBjejAABCBjgZAAAoBjiXAAAgBjkbAAFSBjmlAAG2BjonAAB8BjqpAAGkAAB2BjtVAADsBjvjAABCBjzXBjylAAGwAAAIAAAGBj2jAABCBkOLBkHNBj6VAADsBj8bAAGYBj-pAAF2BkAXAABGBkCZAAAoBkElAAGGBkGnAAB8AAB2BkJVAADsBkNXBkMlAAGwAABKAABkAACYBkRVAADsBk9NBkoLBklhBkWJAACUBkYjAABCBkabAAGYBkcpAAF2BkeXAABGBkgZAAAoBkilAAGGBkknAAB8AAB2BknjAABCAAA4Bk6hBk5JBksXAAA0BkuZAAAoBkwbAAGiBkyjAABCBk0lAABKBk2nAAB8Bk4pAACQAAB2AACMBk8jAABCAAA4BlJJBlAjAABCBlIhBlDLAACUBlHXBlGlAAGwAAAIAAAGAAA4BlXXBlMjAABCBlWhBlVLBlQZAAAoBlUbBlTlAAGwAAFsAAAeAACMAAA4AAAcBlaPAAAOBlcVAADsBl4TBl3jBlghAADQBlsJBljLAAESBlpNBlmXAAAgBlolAAHwAABSBlrXAABsAAEIBl2LBlzNBlwXAAAGBlylAAAKAABSBl1XAABsAABAAAEKAAA2BmchBmHJBmGjBl9LAACYBmDNBmAXAABkBmClAABKAABSBmFXAABsAAEIAAA2BmRNBmQLBmPjBmMXAAAGBmOlAAAKAABSAAA2AACMBmbLBmalBmZXBmWZAAAoBmYjAABsAAA2AAAcAABSAACMAACwBpxfBoyPBmhdAAAuBndTBmkhAAC6BnCJBmnLAAE0Bm5NBmqlAAHEBmsZAACGBmuVAAAwBmwXAAAgBmybAAFSBm0jAADIBm2nAACoBm4pAAHGAAB2Bm7jAADIBm9VAAAwBnBXBnAlAAHCAAAIAAAGBnEjAADIBncLBnVNBnIVAAAwBnKZAACGBnMnAACoBnOXAAEyBnQbAAFwBnSlAAHeBnUpAAHaAAB2BnblBnYVAAAwBnaXAAHCAABkAABKAACYBnfVAAAwBoLNBn2LBnzhBnkJAAG6BnmjAADIBnoZAACGBnqnAACoBnsXAAEyBnubAAFwBnwlAAHeBnypAAHaAAB2Bn1jAADIAAA4BoIhBoHJBn6jAADIBn8XAAHKBn-ZAACGBoAbAAHIBoClAABKBoEnAACoBoGpAACQAAB2AACMBoKjAADIAAA4BofJBoSLBoPhAAG6BoRjAADIAAA4BoUjAADIBoelBoXZAACGBoZnAACoBodhBocXAAHCAAAGAAA4AAAIBoxLBoshBorXBokZAACGBoqbBonjAADIBoplAAHCAAFsAAAeAAAcBowlBovjAADIAAA4AABKAACMBo0dAAAuBo2jAADIBpwVBpTTBo6hAADuBpGNBpBLBo-lAAAIBpAXAAEIAABwBpFJBpEXAAAcAABwAACYBpMJBpJLAACMBpLlAADeAAAKBpSLBpRXBpQlAADeAABKAABAAACYBphJBpghBpXLAAG6BpdNBpalAABKBpcXAAHsAABwBpflAADeAAAKAACwBppNBpoLBpllAAAIBpnXAAEIAABwAAEWBpvhBpuLBptlAADeAAG4AAEWAACwAAA2BrDVBp0PAAAwBrCdBqbTBp4hAAB0BqIJBqBNBp8LAACMBp-XAAAcBqAlAADWAAFuBqDLAACMBqFjAABCBqHlAADWAAAKBqSNBqPLBqMlAAAIBqOXAAEIAAFuBqRjAABCAACYBqUjAABCBqaLBqZXBqYlAADWAABKAABIAACYBqvNBqkLBqflAAAIBqjhBqiXAAEIAAFuAACkBquhBqrJBqolAABKBqqXAAEOAAFuBqtjAABCAAIEAACkBq5JBq4hBqzLAACUBq1jAABCBq3lAADWAAAKAACkBrBhBq8jAABCBrALBq_lAADWAAGSAAIEAACkAAAqBr7jBr6lBr3PBrIdAABCBrcTBrLhAACaBrVJBrONAAHyBrQLAAE0BrSbAADwBrUZAACGAAAMBrbLBrYNAAAKBrabAADwAAGMAAIOBrkNBrfLAAAKBrjJBrihAABKAACkAACMBrwJBrvnBrqLBrphAACKAACkBrsbAADwBruZAACGAAAMAADYBr2hBr1LBr0bAADwAAFSAACMAACkBr5dAABCAAAqAADaAAByB1WRBtffBsAVAADsBs4PBsDdAAAqBsdTBsGhAACkBsSLBsPNBsKJAAESBsMjAADIBsOlAAHeAABMBsRJAAESAACWBsaNBsXJBsWlAAGSAABUBsZjAADIAACYBscjAADIAAD8Bs1hBssNBslLBsijAADIBsklAAHeAABMBsrJBsojAADIBsqlAABKAABMAACMBsyLBsvJAAG6BsxjAADIAAHcBs0jAADIAAD8Bs3jAADIAAA4BtelBtLNBs8LAAHeBtETBs_hAACkBtBJAAGSBtDjAADIAACYBtIhBtHJAABKAACMBtKjAADIAAA4BtVTBtULBtPhAACkBtRJAAESBtTjAADIAAHkAAH8BtdJBtcLBtZhAAG6BtbjAADIAAA4AAH8AAE4AABOByXPBvodBtjjAAD2BunLBuINBttJBtoTAAESBtqhAAGmBtsVAADsAAA4BtvVAADsBtxnAAGUBtzZAAAoBt9TBt2lAAHmBt4XAABGBt6bAAGYBt8pAAGWAAB2BuHhBuAXAABGBuCbAAGYBuElAAHmBuGpAAGWAAB2AAA4BuQJBuLhAAGmBuNTAAESBuPVAADsAAA4BuaTBuThAACwBuVVAADsBuZXBuYlAAGyAABKAABkBucVAADsBumhBulXBugZAAAoBukbBujlAAGyAAFsAAAeAAAcAAA4BvVNBvOJBu7TBushAACwBuuVAADsBuwZAAAoBuyXAAAgBu0bAAFSBu2lAAG4Bu4nAAGUBu6pAAGcAAB2BvLhBu-VAADsBvAbAAGaBvCXAABABvEZAAAoBvGlAABKBvInAAGUBvKpAACQAAB2BvNVAADsAAA4BvUhBvRTAACwBvTVAADsAACMAACYBvXVAADsBvfTBvahAACwBvelBvdXAAGyAAAGAAAIBvnJBvmlBvjnAAGUBvlXAAGyAAAGAAAIAACMBxKNBwTLBwATBvtJAAESBv3jBvwXAAAGBvyhAADQBv0bAAGYBv2lAAAKAABUBv5bAAGYBv_lBv8VAAAIBv-ZAAAoAABEAABMBwQhBwPlBwEJAABKBwGVAAAIBwIbAAGYBwKXAABGBwMZAAAoBwOjAAAKAABEAABUBwSXAABGAADKBw3TBwghBwflBwYJAABKBwaVAABqBwcnAACuBweXAADGAAH2AABUBwuJBwjVAADsBwlZAAAoBwnXAAAgBwpbAAFSBwtjBwslAAHwAABUAABEBwwVAADsBw2lBw1XBw0jAABsAACYAAH-AABUBw_hBw8JBw7lAABKAABUBw-VAADsAACMBxBVAADsBxJlBxIJBxHnBxGbAAA-AAB-AABoAACMAABUBx8LBxlJBxOTAAESBxchBxblBxSVAADsBxUnAACKBxWjAACYBxYZAAAoBxabAAGsAABEAABUBxklBxfVAADsBxjnBxibAAA-AAB-AABoAABUBxzTBxyhBxpjAADQBxxlBxsVAABqBxunAACuBxwXAADGAAH2AABMAACWBx7hBx2VAADsBx6XBx5jAABsAAHcAAAcAACWByWjByJTByAhAADQByInByDVAADsByHJByGXAABsAAEIAACWAAEGByTJBySnByNVAADsByRlByQXAABsAAEIAAAIAAEGByVVAADsAACMAAD8B0NdBzSTBy3NBygJBydLAAESByfXAAAgAADMBykLByjbAAGYAACCByuhBynVAADsBypZAAAoBytbByslAAC-AABOAABiBywVAADsBy2lBy1bBy0nAAA-AACKAACCAABOBzPLBzChBy7VAADsBy9ZAAAoBzBbBzAlAAC-AABOAABiBzEJAAESBzGVAADsBzOlBzNXBzMbBzLjAABsAAHkAACCAADMAABKBzRVAADsAAH8Bz0NBzXLBzWbAAGYAACCBznhBzkJBzjXBzibBzdjAABkBzflAABKBzhVAADsAABOAACCAADMBzmZAAAoAAEABzpVAADsBzzlBzsZAAAoBzyJBzxbBzwnAAA-AABoAABiAACMAABOB0MJB0JLB0AhBz_bBz6lAAGsBz8nAAA-Bz-VAADsAABOAACCB0IlB0DZAAAoB0HbB0GnAAA-AADCAABiAABmB0LVAADsAAH8AAE4B1VlB00NB0lTB0WJB0TVAADsB0VjAAHwAAA2B0cLB0ZVAAAIB0bjAAAKAAA2B0ihB0fVAABqB0hjAADQAAA2B0kVAADsAAEKB0rLB0qhB0pbAAGYAACCAACwB0zhB0uJAABKB0yjB0xVAADsAACMAAEWAACwB1ITB0_hB08LB05VAABqB07jAADQAAA2B0-VAABqAAH8B1DLB1CJAAESAACWB1HJB1GZAAAoAAFaAACWB1UJB1RLB1QhB1NVAADsB1PjAACYAAA2AACwB1TZAAAoAAFaAAE4AABUB8QfB5DPB3kdB1bVAADgB2jLB2ANB1lJB1gTAAG8B1ihAAG6B1kjAADIAAA4B1njAADIB1pZAAHMB1rnAACoB11TB1ulAAHeB1wXAAHiB1ybAAHgB10pAAHaAAB2B1_hB14XAAHiB16bAAHgB18lAAHeB1-pAAHaAAB2AAA4B2MTB2DJAAG8B2FhAACwB2HjAADIB2LXB2KlAAGyAABKAABkB2SJB2PhAAG6B2RjAADIAAA4B2ehB2dXB2WZAAHMB2cbB2ZjAABwB2blAAGyAAFsAAAeAAAcB2ilB2hjAADIAAA4AABKB3RNB3KJB23TB2ohAACwB2qZAAHMB2sXAAAgB2ubAAFSB2wjAADIB2ylAAG4B20nAACoB22pAAGcAAB2B3HhB26jAADIB28ZAAHMB2-XAABAB3AbAAGaB3ClAABKB3EnAACoB3GpAACQAAB2B3JjAADIAAA4B3QTB3NhAACwB3PjAADIAACYAACMB3TjAADIB3bTB3WhAACwB3alB3ZXAAGyAAAGAAAIB3jJB3ilB3fZAAHMB3hXAAGyAAAGAAAIAACMB5ClB4PNB3oLAAHeB4ETB31hB3sVAABqB3uJAABKB3wZAACqB3yXAADGB30nAACoAAH2B4BJB34VAADeB4ApB37ZAAG-B39XAAAgB3_nAACoAAH2AAB6B4DjAADIAACYB4KhB4HJAABKB4JVAADeAACMB4MVAADeB4OjAADIAAA4B4thB4gTB4TVAABqB4dLB4WJAAG6B4YZAACqB4aXAADGB4cnAACoAAH2B4fnAACoAAEGB4qLB4jJAAG6B4lVAADeB4pXB4ojAADIAAHcAAAcB4sjAADIAAD8B5BJB4-LB45TB4yVAACMB40ZAAEAB42jAADIB44bAAHAAABEB47VAADeB49nAACoAABoB5AnAACoAAEGAACWAABUB7VdB6UNB5lLB5IlAAHeB5WTB5TZB5MJAAEAB5OpAAGAB5QhAACqB5SbAAAMAACCB5VnAACoAABgB5khB5ZnAACoB5jZB5cpAAGAB5iXB5fjAAAGB5hVAAEIAABOAADMAABgAABmB53TB5whB5pVAADuB5rZAACqB5vbB5ulAAC-AABOAABiB50JB5zbAAFSAACCB52nAACoAACKB6LhB6AJB57lAABKB5_XB5-VAAHsAABOAADMB6KZB6JVB6EjAADIB6IXB6HlAADeAAH6AADMAACMAAEAB6TlB6OjAADIB6SJB6RVAADeAAA4AACYAABmB68LB6pJB6YhAAG6B6iTB6bZAAEAB6hbB6elAAHAB6gVAACMAABOAABiB6olB6lVAADeB6njAADIAAA4AABmB67TB60hB6tVAADuB6vZAACqB6zbB6ylAAC-AABOAABiB66lB63jAADIB65VAADeAAHkAABKAAE4B7UVB7TZB7KTB7BhAACqB7DjAADIB7JJB7IXB7HlAADeAAAKAAAGAACYB7SJB7NlAADeB7RhB7QjAADIAAAKAABmAAE4AAFaAAH8B8PlB7yNB7ZLAAHeB7rTB7ihB7dVAABqB7fZAACqB7hjAADIAAA2B7oJB7lVAADeB7nbAAFSAACCB7qVAADeAAEKB7xhB7uJAABKB7wjAADIAAEWAACwB8ChB77TB72VAABqB76LB75jAADIAAA2AAH8B8BJB7-LAAG6B8AjAADIAAD8AAE4B8OJB8LLB8KTB8HVAACMB8JjAADIAAA2AACwB8NjAADIAAD8AACWAABUB_qPB9tdB9GVB8VjAAA2B8pTB8YlAABSB8gJB8dNB8cXAAAcAADqB8fLAACMAAAKB8ihAACwB8oNB8nLB8mXAAEIAADqAACYAABKB83JB82hB8tLAAEKB8zNB8wlAABKB8yXAABAAADqB81lAABSAAAKAACkB8_NB8-LB87lAAAIB89XAAEIAADqAAIEB9FhB9ELB9DlAABSAAGSAAIEAACkB9sjB9rlB9ahB9LTAACwB9TJB9ONAABKB9QLAACYB9SXAABwAAEIB9XNB9WLAAAKAACMB9ZXAABwAAAcB9kJB9jTB9eNAAG4B9gLAAEWB9iXAABwAAEIAACkB9oNB9nLAAAKAAIOB9qXAABwAAAsAADaAAByB_plB-oNB-PTB-EVB9zJAAFsB91hAABqB93LAAAIB-DjB-CXB-BZB-AbB9_nB9-pAAB2AAB6AACKAAFGAAFCAAFIAACYB-OXB-HJAAAgB-LLB-KjAAAGAAByB-NhAADGAAIOAADOB-nhB-WLB-TjAAAKB-VVAAAIAAByB-YJAABKB-mjB-lVB-kXB-jZB-ibB-hnB-gpAAB2AAB6AAFKAAFGAAEAAAFIAACMAAIEAACkB_ELB-7JB-yhB-tVAAD-B-xXB-wjAACYAAByAADOB-6TB-1VAACMB-5XB-4jAAEuAAByAADOAACkB_DTB_ChB-_VAABqB_BXAADGAADOAACWAAFOB_iJB_hVB_gjB_VTB_KhAAA4B_UZB_TnB_SXB_RbB_QpAAB2AAB6AAFGAAFIAAEGAAFeB_fbB_epB_dXB_cZB_bnAAB2AAEGAAFeAAFIAAB6AAFGAAD8AAH0B_oTB_nhB_mVAABqAAH0AACWAAFOAABUCBodCBnlCAiNB_zLB_wVAAAIB_yjAAAKAAByCAPTB_8hB_3JAABKB_5VAABqB_7XAADGAADMCAAJB__XAAAgAADMCAOjCANVCAMZCALXCAKbCAJnCAIpAAB2AAFAAACKAACCAADMAAFCAAIOAACYCAhhCASJAABKCAgjCAfVCAeZCAdXCAcbCAbnCAapAAB2AAFAAAFKAACCAADMAAEAAACMAAIEAACkCBCLCA5JCAwhCArTCAoVAABqCAqjAACYAAByCAtjAACYCAvVAAD-AAByCA4TCAzVAACMCA3jCA2XAAEuAADMAAByAACkCBBTCBAhCA9VAABqCA_XAADGAADMAAE6AAE4CBgJCBfZCBeVCBTTCBIhAABqCBSXCBRnCBQbCBPjCBOpAAB2AAFAAAHqAACCAAFcAADMCBdXCBcnCBbpCBabCBZjAAB2AAHqAACCAAFAAAFcAADMAAH8AAFaCBmTCBlhCBkVAABqAAH8AAE6AAE4AAFEAAAqCVJBCOORCHbfCD2PCBvdAAAqCBxjAADyCC1LCCYNCB7JCB2TAAE0CB4hAAF-CB6VAAAwAAA4CB9VAAAwCB_bAAFwCCLTCCCnAAF0CCEXAAEyCCGZAACGCCIlAAGECCKpAAFyAAB2CCXhCCOpAAFyCCQXAAEyCCSZAACGCCUlAAGECCWnAAF0AAB2AAA4CCgJCCbhAAF-CCdTAAE0CCfVAAAwAAA4CCqTCCjhAACkCCplCCmVAAAwCCoXAAFuAABkAABKCCsVAAAwCC0hCCzXCCybCCxlAAFuAAFsAAFSAAAcAAA4CDjNCDcJCDJTCC6hAACkCC8VAAAwCC-bAAFSCDAXAAAgCDCZAACGCDElAAGSCDGnAAF0CDIpAAGQAAB2CDZhCDMVAAAwCDObAAGMCDQXAABICDSZAACGCDUlAABKCDWnAAF0CDYpAACQAAB2CDbVAAAwAAA4CDihCDfTAACkCDhVAAAwAACMAACYCDlVAAAwCDtTCDslCDphAACkCDrXAAFuAAAGAAAICD1JCD0lCDxnAAF0CDzXAAFuAAAGAAAIAACMCGAdCD5VAADUCE_LCEeNCEDJCD-TAAF8CEAhAACUCECjAABCAAA4CEFjAABCCEHZAAF4CEJlAAGGCETTCEMnAAB8CEOXAAGICEQbAAF6CESpAAF2AAB2CEdhCEWnAAB8CEYXAAGICEabAAF6CEcpAAF2AAB2AAA4CEqTCEhJAAF8CEjhAACkCEljAABCCEplCEoXAAFuAABkAABKCEwJCEthAACUCEvjAABCAAA4CE6hCE5XCE0ZAAF4CE4bCE3lAAFuAAFsAAAeAAAcCE-lCE9XAAFuAAAcAABKCFtNCFYTCFTJCFEhAACkCFGZAAF4CFIXAAAgCFKbAAFSCFMjAABCCFOlAAGSCFQnAAB8CFSpAAGQAAB2CFVhAACkCFXjAABCAACYCFqhCFpJCFcXAABICFeZAAF4CFgbAAGMCFijAABCCFklAABKCFmnAAB8CFopAACQAAB2AACMCFsjAABCAAA4CF3TCFwhAACkCFyjAABCCF2lCF1XAAFuAAAGAAAICF_JCF6jAABCCF-lCF9XAAFuAAAGAAAIAACMCGoVCGDjAAByCGFlAADaCGXhCGOJCGLNCGKXAAAsAABwCGNLAAIOAAAKCGQTAACkCGWNCGVLCGUXAAEIAABwAAEWAAG4CGnTCGgJCGdNCGcXAAAcAABwCGfLAACMAAAKCGmNCGlLCGkXAAEIAABwAACYAABKAACwCHajCHHTCG6JCGzNCGuhAACkCGwLAAIECGylAAGSAABSCG1LAAIECG5lCG4XAADqAAEIAAAICG8hAACkCHGLCHBNCHAlAAAKAABSCHFlCHEXAADqAABAAABKAAEKCHZlCHSJCHRhCHMNAABKCHOLAACYCHQXAADqAAEIAACwCHWNCHVLAAAKAACMCHYXAADqAAAcAABSAAA2CKzPCIQdCHfjAABCCH3hCHiTAACwCHwNCHpLCHmJAACUCHolAAGGAACyCHtJCHslAABKAACyCHvVAAAwAACMCH2LCHzJAACUCH1VAAAwAAHYAAHoCIHNCIETCH_LCH8JAAE0CH-lAAGGAACyCIDJCIClAAG4AACyAACYCIGVAAAwAAA4CIPLCIMTCILJAAE0AAE8CIOVAAAwAAA4AAHoCJoNCIzLCIiTCIVJAAE0CIXbAAFwCIZVAAAwCIbXAAEyCIhjCIeZAACGCIglAAAKAACyAADECIwhCIvlCImJAABKCIobAAFwCIqVAAAICIsXAAEyCIujAAAKAADEAACyCIybAAFwAACmCJXTCJAhCI_lCI4JAABKCI6VAAAwCI8jAACaCI-XAADGAADEAACyCJOJCJDbAAFSCJFVAAAwCJHXAAAgCJJZAACGCJNjCJMlAAHyAACyAADECJWjCJVlCJSbAADwCJUZAACGAAIAAACyAACYCJfhCJcJCJblAABKAACyCJeVAAAwAACMCJhVAAAwCJnlCJmjCJlbAADwAACmAAA4AABqCKYLCJ_JCJsTAAE0CJ2hCJ1lCJwVAAAwCJyjAACYCJ0XAAE2AADEAACyCJ-lCJ5VAAAwCJ9jCJ8bAADwAACmAAA4AACyCKLTCKKhCKDjAACaCKJlCKGVAAAwCKIXAADGAADEAACyAAE8CKXhCKOVAAAwCKWXCKVbCKUlCKTjAADwAAHYAACyAAFSAAAcAAE8CKyjCKlTCKchAACaCKknCKjlCKgbAADwCKiZAACGAAAMAACyAAFYCKtJCKsnCKpbAAGuCKrZAACGAAAMAAFYCKxhCKwVAAAwAACMAAE8AAHoCMddCLsNCK5LCK4lAAGGAACyCLVTCLMhCK9VAAB0CLDJCLAZAAB4CLClAABKAACyCLFZAAB4CLLlCLIXAADGCLKjAABCAADEAACyCLSJCLPXAAAgCLRjAABCAADECLUjAABCAACYCLjhCLaJCLZlAABKAACyCLcjAABCCLiXCLhVCLglAADWAACyAACMAADECLljAABCCLrJCLqlCLpVAADWAAA4AACyAACYCMaLCMBJCLwhAACUCL6TCLzjAABCCL5lCL2VAACMCL4XAAG0AADEAACyCMAlCL9jAABCCL_VAADWAAA4AACyCMPTCMOhCMFVAAB0CMHZAAB4CMNlCMKXAADGCMMjAABCAADEAACyAAE8CMZhCMUVCMTlAADWAACyCMYXCMXjAABCAAHYAAAcAAE8CMcjAABCAAHoCONXCNSNCMlLCMiVAAEICMkjAAAGAAA2CMtJCMoTAAAgCMshCMrlAABKAACyAACwCNBhCMyTCMxlAADGAACyCNAVCM_jCM-ZCM9bCM8lCM7nCM6pAAB2AACeAAEcAACyAAFiAAEAAAEWAACMCNRTCNQVCNPZCNObCNNjCNMlCNLnCNKpAAB2AACeAACKAACyAACYAAFiAAEqAAEKAACwCNqLCNjJCNaTCNXVAACMCNZjAAEuAAA2CNihCNdjAACYCNhVCNglAAD-AACyAAA2AACwCNpTCNohCNnlAADGAACyAAE8AAHOCOGJCOFVCOEZCODnCN6TCNxhAABoCN5jCN4bCN3lCN2pAAB2AACeAACyAAFiAAHoCOCbCOBjCOAlCN_pAAB2AACeAACyAAHoAAFiAAFYAAFgAAH4COMTCOLhCOKlAADGAACyAAE8AAHOAAHQCUKfCP5PCOSVAAAwCPITCOrLCOWJAAE0COqXCOZNAAEyCOhhCOcdAACwCOgbCOflAAC-AADAAACsCOplCOkdAAGyCOobCOnjAADwAAEwAACsAABKAAAkCPHNCO4hCOvdAACwCO3XCOyJAAAgCO2bCO1lAAC-AADAAACsAAAkCO8JCO7bAAFSAACsCPGXCPFlCPAdAAGyCPEbCPDjAADwAACYAACsAADAAAAkAAD4CPkNCPZhCPOLCPNXAAEyAAAkCPYJCPXXCPSdAABACPWbCPVlAABKAADAAACsAAAkAACMCPjlCPeLCPdjAAAKAAA4CPijCPhbAADwAACsAAA4AABqCP4JCP3LCPwhCPpdAACUCPvXCPubCPtlAAE2AADAAACsAAAkCP2lCP1jCP0bAADwAACsAAA4AABqAAD4AAAQCSTdCRMTCQfVCP-hAAB0CQONCQHLCQCJAACMCQElAAAICQGXAAEIAAA8CQLJCQKXAAAcAAA8CQNjAABCAACYCQULCQRJAACMCQTlAADWAABKCQWjAABCCQeJCQdZCQcXCQblAADWAAAKAAAGAAECAACYCQzNCQyXCQjJAAAgCQnLCQmlAAGGAADACQvhCQqZAAB4CQubCQtlAAC-AADAAAAmCQxjAABCAACYAAAkCRLLCRAhCQ_XCQ4JAACUCQ6ZAAB4CQ-bCQ9lAAC-AADAAAAmAAAkCRKXCRHJCREjAABCCRGlAAG0AADACRJjAABCAAEwAAAkAAD4CR8NCRdLCRQlAAGGCRchCRbXCRUJAACUCRabCRXnAAAYCRZVAAEIAADAAACsAAA8AAC0CRzhCRoJCRnXCRiVAAEOCRkjAABCCRmlAABKAADAAAA8CRyVCRxbCRsjAABCCRwXCRvlAADWAAEMAAA8AACsAACMCR7lCR2VAADWCR6JCR5jAABCAAA4AACMAAC0CSSJCSHLCSAhAACUCSGlCSDVAADWCSFjAABCAAA4AAC0CSRVCSQZCSLlAADWCSPhCSOjAABCAAAKAAC0AAECAAD4AAAQCUJlCTKNCSbLCSYVAAAICSajAAAKAAA2CS1TCSihCSfVAABqCShXAADGAAAkCSmJCSlXAAAgAAA8CS0jCSzVCSyZCSxXCSwbCSvnCSupAAB2AAEgAACKAACsAAA8AAEqAAEKAACYCS5JCS4hAABKAACwCTJhCTIjCTHbCTGVCTFnCTEXCTDZCTCpAAB2AAEgAAEAAAA8AAEcAACMAACsAAEWAACwCTkLCTbJCTShCTPVAAD-CTRjAACYAAA2CTaTCTZXCTWVAACMCTYjAAEuAAA2AAA8AACwCTjTCTihCTfVAABqCThXAADGAAAkAAEkAAAQCUCJCUBVCUAZCT1TCTqhAABqCT0XCTznCTybCTxjCTwpAAB2AAEgAAEaAACsAAEiAAA8CT_XCT-nCT9pCT8bCT7jAAB2AAEaAACsAAEgAAEiAAA8AAECAAD4CUITCUHhCUGVAABqAAD4AAEkAAAQAAEeCVIlCURdCUOVAADWCUQjAABCAAByCVHPCUuTCUZhCUWjAACaCUYXAADGAAA8CUlNCUeLCUdXAAEyAAA8CUiJCUhXAAAgAAA8CUkZAACGAAFCCUpLCUoJAAE0AAE8CUtJCUsZAACGAAECAAE8CU8NCUzLCUyXAAEyAAA8CU7hCU2JAABKCU6jCU5bAADwAACsAAIEAACkCVGJCVDLCVChCVBXAAE2AAA8AACkCVFZAACGAAECAAAQAAAqAACyCczRCYSfCXXlCVOVAADaCWQTCVvNCVSJAAGSCVUhAACkCVkLCVXjAAAKCVhPCVadAAAqCVcbAAGCCVgpCVfZAAGAAABEAAB6CVjbAAGCAACCCVqdCVnPAAAqCVpXAAFuAADMCVuPCVtXAAFuAAH-AAEKCWJLCVyhAACkCWCJCV1jAAIECV9PCV4dAAAqCV6XAAFuCV8nAAFKAAH2CWBdCWAbAAGCAACCAAA2CWIdCWFPAAAqCWHXAAFuAADMAACWCWPPCWMdAAAqCWOXAAFuAAEIAAH8CW0PCWTdAAAqCWxhCWiJCWXNAABKCWfLCWajAACYCWcXAAFuCWenAACKAAH2CWhXAAFuAAEICWuNCWtLCWmjAAAKCWobAAGCCWspCWrZAAGAAABEAAB6AACMCWwXAAFuAAAcCWzXAAFuAADKCXGNCW9hCW4JAABKCW8LCW7bAAGCAACCAACMCXFdCXEjCXBLAAAKCXDXAADqAADMAAA4AACwCXWJCXVLCXQhCXLjAACYCXPdCXObAAGCAACCAAA2CXUdCXTXAAFuAADMAACwAAH8AAE4CYRdCXaPAAAqCXyTCXxVCXmJCXfLAACMCXjNCXiXAAAcAADMCXljAAByAAAKCXohAACkCXwNCXtLCXsXAAEIAADMCXvjAAByAACYAABKAABOCYQhCYDJCX4LCX3VAAIOAABOCX8NCX7XAABIAADMCYCVCYBZCYAjAAByAAAKAAFaAAAICYPNCYKLCYJVCYIXAAEIAADMAABOCYOVCYNjAAByAAH6AABOAAE4AABmAABUCaqPCapdCZajCY3hCYYTAACwCYoJCYbLAACYCYhNCYeXAABACYglAABKAACyCYjVAAA2CYnlCYmXAABwAAEIAAAICYwNCYtLCYslAAAKAACyCYvVAAA2AACMCYyVAAA2CY2LCY1XAABwAAAcAACMCZZlCZMNCY7LAAAKCZHTCY-JAAG4CZAVAAA2CZCXAABwCZEZAABuCZGbAAIQAAIACZJVAAA2CZLXAABwAAC4CZYJCZPVAAA2CZVLCZSTAAEWCZUXAABwAAC4CZXXAABwAAEIAAE8AACyCaENCZtTCZiJCZfhAACwCZhlAAG4AACyCZkhAACwCZsLCZrlCZoVAAAICZqXAAGyAADEAACyAACYCZ_hCZyJCZxlAABKAACyCZ6LCZ5lCZ2VAAAICZ4XAAGyAADEAACyCZ-XCZ9lAAGyAACyAADECaDVCaClAABSAACyAAA4CaoLCaXhCaITAACwCaQJCaLVAAEKCaPXCaOlAAGyAACyAADECaWVCaVXCaUlAABSAACyAAAgAAHYCahTCagJCabVAACMCafXCaelAAGyAACyAADEAAE8CanJCamlCalVAABSAAA4AACyAAE8AAHoAAAuCcydCcxlCboNCbNTCayJCaxXAAAgAADMCa6LCa1jAAAKCa5XCa4VAAAIAACiAADECa-hCa9XAADGAADMCbMjCbLZCbKVCbJXCbIbCbHnCbGpAAB2AACeAACKAACCAADMAAISAAE-AACYCbnhCbWLCbRjAAAKCbVXCbUVAAAIAACiAADECbYJAABKCbmjCblZCbkVCbjXCbibCbhnCbgpAAB2AACeAAFMAACCAADMAACMAAEAAAIGAAC6CcWTCb_LCb2hCbzjCbuVAAA4CbwJAACYCbybAAC-AACCCb1XAADGAADECb-JCb9XCb6ZAAEACb8jAAEuAADiAADMAAE8CcFhCcEjCcDVAAA4AAH8AAHoCcVJCcUjCcTZCcSnCcRVCcQXCcPbCcOpAAB2AACeAACCAADMAAH8AAFYAAFaAAHoAAE8CcwJCchLCcghCcbjAACYCcfXCceVAAD-AACiAADEAAC6CcvjCcubCctpCcsXCcrnCcqVCcpZAAB2AAFaAAH8AAFYAADMAACeAACCAAHoAAE4AACyAAAuCgtfCekdCejPCdsVCdVTCc6hAACwCdIJCc_NCc-XAAAcAAA8CdBLAACMCdDjAAA2CdHXCdGlAABSAAAKAAAGCdKjAAA2CdULCdPNCdOXAAEIAAA8CdTXCdSlAABSAABKAAA8AACYCdXlAABSCdrhCdiJCdbLAAEKCdfNCdeXAABAAAA8CdhjAAA2AAAKCdqNCdnLCdmXAAEIAAA8CdpjAAA2AAEMAAAQAAC0CeCTCeBXCd0NCdxJAAAgCdzlAAGyAADACeALCd3hAACwCd9JCd6jAABwCd8lAAGyAADACd_lAAGyAABKAAD4AAAkCeehCeRJCeINCeHXAABAAAAkCeQLCePXCeMjAABwCeOlAAGyAADAAAAkAAD4CedNCecLCebXCeWjAAAGCeabCeZlAAGyAADAAACsAAAkAACMAAAQCeilCehXAAGyAAAkAABqAAAOCgsPCgrlCfkNCfFTCfEXCerJAAAgCe1LCeuVAAAICe0bCexjAAAGCezZAAAMAABWAACsCe3hAADGCfDZCfCVCfBbCfAjCe_nCe-pAAB2AAB6AACKAACYAACsAAEsAAEmAAA8CfjhCfSLCfRXCfKjAAAGCfMVAAAICfQZCfPpAAGAAAB6AABWAAA8CfUJAABKCfiXCfhZCfgnCffVCfebCfdjCfcpAAB2AAB6AAD6AACsAACMAAEEAAEAAAA8AAC8CgMTCf3LCfshCfpVAABqCfrXAADGAAAkCf2JCf1XCfwZAAEACf0bCfzjAAEuAABWAAAmAAA8AACWCf7hCf6VAABqAAD4CgLJCgKXCgJZCgInCgHVCgGbCgFjCgEpAAB2AAB6AAD8AACsAAD4AAEGAAECAAA8AACWCgqJCgZLCgYhCgXXCgWbCgTVAAD-CgVnAACKAABaAACsAAA8AAC8CgpXCgoZCgnnCgmhCglVCgkbCgjjCgipAAB2AAB6AAD8AACsAAD4AAC8AAEGAAECAAA8AAAQAABUAAAOChZPChYdChXlChUjChDhCg0TAACwCg8JCg3NAABKCg5LAACYCg7VAAA2AAD4ChCNCg_LAAAKChBVAAA2AACMAAAQChTTChMJChHNAAG4ChJLAAEWChLVAAA2AAD4ChSNChPLAAAKChRVAAA2AAIOAAE8AACkChWXAAGyAAA8AACyAAAuAAAOC34DCulBCnGJCk5NCieTCh3hChilAABKChyRChldAAC8ChnfAACkChxVChqXAAAcChwZChtLAACMChvjAAA4AAAEAAC2AAACCh2VCh1jAAA4AAAEAAACCibVCh6LAACMCh8lAAFsCh-XAAAcCiQRCiNdCiCPAAAOCiMZCiFfAAAuCiHpAAGkCiJbAAAeCiLjAABWAAAEAAC2CiPPAAAOAAGyCiafCiXPCiWZCiVjAACiAAAEAAC2CiZdAAAuAAGyAAFuCidXAAAgAAAACjohCizLCiuVCijlAAAICirRCimdAAEsCiofAAIOCiqjAACYAAAECitjAACYAAAECiwjAACYCiylAABKAAACCjLXCi-RCi3fAABICi5dAAA0Ci7lAABKCi9jAABkAAAECjGPCjBfAAHKCjDlAABKCjFjAABkAAAECjIlAABKCjKjAABkAAAECjNlAABKCjnVCjeRCjbdCjSPAAAOCjaZCjVfAAAuCjXbAAAyCjZjAABWAAAEAAC2CjdPAAAOAAGyCjmfCjjPCjijAACiAAAECjldAAAuAAGyAAFuAAAACkcVCkFlCj0RCjtfAADaCjvdAABcCjxLAAAICjzPAAAOAACwCj4PCj3fAADcAACkCj6LAAAICkAZCj_dCj-fAAAuAACkAACwCkEdCkDfAAAuAACkAACwCkbjCkaXCkRfCkKPAACiCkMRAAByCkOLAAAGCkQdAAAuAACwCkZRCkUdAABYCkWLAAAGCkYPAAAOAACwAACkAADGAAAECk4lCk3jCk2XCkpPCkifAADkCkkdAABwCkmLAAAGCkoRAAAOAACkCktRCksdAABYAACwCk1nCkwLAAAGCk0dCkzfAAAuAACkAACwAABoAAAAAAA4AAACCnFLCl2VClZhCk-TAACMClKRClBfAAIOClDdAAEsClFjAACYClHPAAAOClJlAAD-AAAEClUPClNfAAISClPdAAEKClRjAACYClTlAAD-AAAEClWjAACYClYlAAD-AAAEClbTAACMClrRClodClflAABcClnjCliPAAAOClkfAAAuClmXAABYAADGAAAEClqPAAAOAACwCl1fClyPClvjAACiClxlAADcAAAECl0dAAAuAACwAACkCmijCmJTCmAPCl7fAAIGCl9dAAEWCl_XAAEuAAAACmGRCmDdAAD6CmFXAAEuAAAACmIXAAEuAAAACmLhAACYCmhlCmgXCmVPCmQfAADkCmSdAABwCmURAAAOAACkCmZRCmYdAABYAACwCmfnCmedCmdfAAAuAACkAACwAABoAAAAAAACCnElCmzRCmwdCmrTCmohAAC8CmqXAAGwAAAACmvhCmuXAAGwAAAAAAA4CmyPAAAOAAA2CnDfCnAPCm7TCm4hAAC6Cm6XAAHCAAAACm_hCm-XAAHCAAAAAAA4CnCdAAAuAAA2AAByAAACAACOCrINCn_LCnsVCnLlAAAICnrjCnOXAAAGCnqZCndfCnSPAACiCnURAAByCnaTCnXhAAA4CnZdAAAuAAGyCncdAAAuAAGyCnpRCngdAABWCnmTCnjhAAA4CnlPAAAOAAGyCnoPAAAOAAGyAAFuAAC2AAAECn-lCn9XCnwjAAAGCn2RCnzdAAGwCn1PAAAOAAA2Cn8fCn5PAAHCCn7dAAAuAAA2AAByAAAAAAACCpjTCoMhCoHVCoElAABqCoGjAAA4AAAECoLlCoKXAADGAAAAAAACCpilCopRCoWdCoRfAAAuCoTXAAGwCoVVAABcAAAACoYPAAAOCooVCobfAADaConZComXColnCokbCojjCoipAAB2AACIAACYAAGoAACKAAHSAAEqAAEKCpFfCo0PCozjCoudAAAuCowXAADkCoyVAACiAAAAAACYCo2dAAAuCpEVCpDZCpCXCpBnCpAbCo_jCo-pAAB2AACIAACYAAGoAACKAAHSAAEqAAEKCphVCpgZCpVPCpKdAABSCpUXCpTnCpSbCpRjCpQpAAB2AACIAACYAAFoAACKAAFqCpfXCpebCpdnCpcjCpbpAAB2AACIAACYAACKAAFoAAFqAAFCAAIOAAEoCq1hCq0XCp_RCpsdCpplAAGwCprjAABYAAAECpuPAAAOCp-VCp9jCpyfAAByCp8ZCp7nCp6bCp5lCp4pAAB2AAGqAAHUAAFUAAEcAAEAAAEWAACMCqXfCqGPCqDjAADkCqFlAAHCAAAECqIdAAAuCqWVCqVjCqUZCqTnCqSbCqRlCqQpAAB2AAGqAAHUAAFUAAEcAAEAAAEWAACMCqzlCqyjCqnPCqcdAABwCqmnCqlZCqkVCqjbCqipAAB2AAFkAAFUAACMAAEAAAFKCqxnCqwZCqvpCquVCqtbAAB2AAFUAACMAAFkAAEAAAFKAAIEAAFmAAFWCrHVCq-RCq7dCq6lAABcAAEoCq9PAAAOAACwCrGfCrDPCrCjAACiAACYCrFdAAAuAACwAACkAACMCswTCrVhCrQVCrNlAABqCrPjAAA4AAAECrUlCrTXAADGAAAAAAACCsvLCsujCrzPCrgfCrbRAAAOCrdVAACiCrfXAADkAAAACriRAAAOCryVCrldAAA2CrxXCrwbCrvnCruZCrtlCrspAAB2AACQAABKAAGKAACSAAGMAABIAAIMCsPdCr-RCr3fAAAuCr5XAABYCr9VCr8ZAABWAAC2AAAACsAfAAAuCsOVCsNXCsMbCsLnCsKZCsJlCsIpAAB2AACQAABKAAGKAACSAAGMAABIAAIMCstVCssZCsfRCsUfAAByCseXCsdnCscbCsblCsapAAB2AACQAABKAAGaAACSAABACsrfCsqXCspnCsobCsnlCsmpAAB2AACQAABKAAGaAACSAABAAAAqAAGgAAIIAACcAACOCukLCuPhCuOVCtVRCtCdCs3fAAAuCtBZCs6PAAAOCtAXCs9jAABWCs_lAABcAAAEAAAgAAFQCtEPAAAOCtUZCtTjCtIfAAByCtSXCtRnCtQbCtPlCtOpAAB2AAGcAAG4AAFSAAGeAAAgAAHuAAFQCtvfCtePCtdZCtajAACiCtclAADcAAAEAAFQCtgdAAAuCtuZCttjCtsXCtrnCtqbCtplCtopAAB2AAGcAAG4AAFSAAGeAAAgAAHuAAFQCuNZCuMlCt_PCt0dAABSCt-XCt9nCt8bCt7jCt6pAAB2AAGQAAICAAFSAAGOAAAgCuLdCuKXCuJnCuIbCuHjCuGpAAB2AAGQAAICAAFSAAGOAAAgAAAqAAGSAAFQAAIKCujVCuiZCuZRCuWdCuVjAABWAACcCuYPAAAOAACwCuhfCuePCudjAACiAACcCugdAAAuAACwAACkAAFQAAIKAACOCzPPCv8dCutVCuqjAAA2CuslAABSAAAECvZJCvANCu1TCuyhAACwCu0XAAAgAAAACu5hCu4XAABAAAAACu_lCu-jCu9XAABwAAAAAAA4AAACCvYLCvLjCvETAAEWCvGhAACYCvKlCvJXAABwAAAAAAACCvXlCvSTCvPhAACwCvRXAAGyAAAACvWhCvVXAAGyAAAAAAA4AAACAACOCvxTCvchAACwCvqLCvlNCvkXCvhjAAAGCvjlAAGyAAACAAAACvpXCvolAAGyAAACAAAACvwNCvvlCvuXAAGyAAAAAAACAACOCv7NCv6LCv5lCv2jAAAKCv4XAAGyAAAAAAACAACMAAIKCxkNCxjlCwUTCwFJCwCVAAFsCwEXAAAgAAAACwLhCwIVAABqCwKXAADGAAAACwTLCwOVAAAICwSXCwRjAAAGAABCAAAAAACUCw-hCwZLCwYjAAAKAABCCwbJAABKCwtRCwsXCwffAAFuCwrZCwqnCwpVCwobCwnjCwmpAAB2AAB6AABCAAFUAACMAAB8AAEAAAFWCw9fCw8XCw7ZCw6nCw5VCw4bCw3jCw2pAAB2AAB6AABCAAFUAACMAAB8AAEAAAFWAAF8CxCLCxBVAAAIAAB0CxiJCxhVCxgZCxTRCxIfAADaCxSnCxRXCxQbCxPjCxOpAAB2AAB6AABCAAB-AADKAAB8CxffCxenCxdXCxcbCxbjCxapAAB2AAB6AABCAAB-AADKAAB8AACkAAB4AAB0AACUAABUCzOLCyhJCyMVCxpTAACMCxthCxsjAACYAABCCyLZCyKlCx9RCxyfAADaCx8nCx7XCx6bCx5jCx4pAAB2AAB6AABCAAB-AADKAAB8CyJfCyInCyHXCyGbCyFjCyEpAAB2AAB6AABCAAB-AADKAAB8AACkAABUAAB4CyglCyThCySXCyRjAACYAABCAAAACyfTCyeXCyZRCyYjAAEuAABCCydfCycjAAEuAABCAADUAAAAAAB0AAACCzNhCyqTCyplCymVAABqCyoXAADGAAAAAABUCzMVCzLZCy8RCy7jCywfAAByCy6nCy5XCy4bCy3lCy2pAAB2AAB6AABUAAFSAAAgAAB8AABCCzKfCzJjCzInCzHXCzGbCzFlCzEpAAB2AAB6AABUAAFSAAAgAAB8AABCAAFOAAFQAAIKAACWAACOC3RdC1kNC0xlC0ETCzXJCzWVAAFsAAAwCzbhCzaVAABqAAAwCzhLCzgbCzfVAAAIAAAwAACCCzzRCzybCzlfAAGCCzxXCzwnCzvVCzuZCztjCzspAAB2AACIAACYAACGAAAwAACKAADMAACCC0DfC0CZC0BnC0AVCz_XCz-bCz9jCz8pAAB2AACIAACYAACCAADMAAAwAACKAACGAAF-C0OLC0JhC0IVAAAIAAAwC0NZC0MVAAAIAAAwAACGC0wJC0RhAABKC0vZC0uVC0hRC0WfAADaC0gnC0fXC0ebC0djC0cpAAB2AACAAACaAACCAADMAACEC0tfC0snC0rXC0qbC0pjC0opAAB2AACAAACaAACCAADMAACEAACkAAAwAACGAAE0C1jVC1ETC1DZC06JC03LAACMC05bAAAeAACCC1CjC09hAAA4C1BLC1AXAAAGAADMAAEoAAAEAACGC1ihC1LLC1KbC1JXAAEIAADMAACCC1hJC1WRC1VbC1QfAAGMC1UXC1TjAABkAAAEAADMAACCC1gfC1fZC1ebC1dXC1cjAABkAAAEAADMAACCAACGAAFEAAE0AABmAAACC3QLC2fJC2eVC1pTAACMC1_hC1-ZC13RC1ufAAFCC1wnAACKC12bC1zjAACYC11lAAD-AAAEAACCC15lAAD-C19fC18jAACYAAAEAAFEAACGC2dZC2clC2PRC2EfAADaC2OnC2NXC2MbC2LjC2KpAAB2AACAAACaAACCAADMAACEC2bfC2anC2ZXC2YbC2XjC2WpAAB2AACAAACaAACCAADMAACEAACkAABmAACGAAAwC3PTC2qhC2pVC2oZC2ljAAA4C2nlAABqAAAEAACGAAAwC3OVC29RC28jC2vfAAByC27ZC26nC25XC24bC23lC22pAAB2AACQAABKAACCAADMAACSAACGAACcC3NfC3MZC3LjC3KnC3JXC3IbC3HlC3GpAAB2AACQAABKAACCAADMAACSAACcAACGAAE6AAAwAAE4AACOC33lC3mNC3dTC3cVC3XJAAFsC3ZhAABqC3bLAAAIAACUAAAwC3lhC3iLC3hVAAAIAAAwC3kJAABKAAE0AACwC32LC3vJC3uVC3rhAAD-C3tTAACMAACwAAAwC31hC30TC3zVAABqAAAwAAE4AACWAACOAABUC-wRC4FfC4AVC39lAADaC3_jAAByAAAEC4ElC4DXAAFuAAAAAAACC7DPC7ClC41dC4ghC4LTAACwC4VNC4OJAABKC4SLC4RjAAAKAADIC4UXAAGyAAFWC4fLC4cJC4ZVAABSC4bjAACYAADIC4eVAABSAAIKAACOC40jC4rNC4kLAAAKC4oTC4nJAAG4AAG6C4qVAAA2AADuC4zJC4yLC4vTAAEWC4xVAAA2AADuAACOAAE8AADIC5_NC5YhC45JAABKC49LC48jAAAKAADIC5HTC5GjC5BVAAA4C5DZAABeC5FXAADGAAAAAADIC5XXC5WBC5VZC5UnC5TVC5SbC5RjC5QpAAB2AACeAADIAAFUAACMAACoAAEAAAAuAAFWC5mTC5dLC5cjAAAKAADIC5lJC5gXAAAgC5kZC5jpAAG-AACeAAC2AAG6C5sLC5rZC5qVAAAIAADuAACqC5-JC59BC58ZC57VC56XC55nC54bC53jC52pAAB2AACeAADIAACmAACoAAC4AADuAACqAAAuAAG6C7BLC6ghC6LTC6KjC6FVAAA4C6HZAABeC6JXAADGAAAAAADIC6PJC6OjAACYAADIC6fZC6eVC6dBC6cXC6bnC6abC6ZjC6YpAAB2AACeAADIAAFSAACoAAAgAAAuAAIKAAFQC6uTC6tJC6sBC6lZAAEAC6rXC6qpC6pjAAEuAADIAACeAAC2AAAuAAE8C7AJC6_BC6-ZC69VC68XC67nC66bC65jC64pAAB2AACeAADIAACmAACoAAC4AADuAACqAAAuAAE8AACOAACyC9_BC9QdC8NNC8MlC7fTC7UJC7LhAABKC7NXAAAgC7TZC7QLAAEAC7SpAAG-AACeAAC2C7YLC7XjAAAKAADIC7ehC7bVAABqC7dXAADGAAAAAAG6C71hC7kLC7jjAAAKAADIC7mJAABKC70XC7zZC7ynC7xVC7wbC7vjC7upAAB2AACeAADIAAFUAACMAACoAAEAAAFWC77LC76ZC75VAAAIAADuAACqC8LJC8KZC8JVC8IXC8HnC8GbC8FjC8EpAAB2AACeAADIAACmAACoAAC4AADuAACqAAG6AACyC9PLC80JC8zlC8ahC8XTC8UVAABqC8WXAADGAAAAC8ZjAACYAADIC8kTC8dZAAEAC8jXC8ipC8hjAAEuAADIAACeAAC2C8yZC8xVC8wXC8vnC8ubC8tjC8spAAB2AACeAADIAACmAACoAAC4AADuAACqAACyC9OhC89TC88lC85VAABqC87XAADGAAAAAACyC9NVC9MZC9LjC9KnC9JXC9IbC9HlC9GpAAB2AACeAACyAAFSAAAgAACoAADIAAFQAAIKAAE8AACOC9qNC9pVC9WLC9VXAAEIAAHQC9iJC9bTC9aXAAAcAAHQC9hhC9gjC9fXAABkAAHQAADIAACwC9oTC9nhC9mjAAA4AADIAAG6AAG8AADgC9-LC91JC90VC9zjC9wTAACMC9yhAACYAACwAADIAADgC99TC98hC97VC96jAAA4AADIAADgAAE8AAHOAACOC-vdC-ulC-bNC-STC-RZC-IJC-HVAAFsAAAwC-MLC-LjAAAKAADIC-QhC-PVAABqAAAwAAG6AACGC-ahC-XLC-WjAAAKAADIC-ZJAABKAAE0AAC6C-tLC-mTC-hhC-gVAABqAAAwC-lJC-kZAAEAAACGAAE8C-shC-rJC-qjAACYAADIAAE4AAC6AACOAACyAAAuDFEfDBldDBkVC_dPC_ITC-3hAACwC-_JC-8NC-7XAAAcAAA8C--LAACMAACOC_BjAAA2C_HNC_GLC_FXAAEIAAA8AACYAACcC_UJC_RhC_MLAAEKC_QNC_PXAABAAAA8AACOC_TjAAA2AADQC_cLC_bNC_YjAAA2C_aXAAEIAAA8AAAQAAESDAZTDAYZDABNC_mJC_jLAACMC_lbAAAeAACsC_qLC_pbAAAMAACsC_0hC_tnAABoC_zbC_wjAAA4C_ylAABqAAAEAAA-DAAbC__XC_-jC_9nC_8lC_7pAAB2AACIAAEoAACKAACYAAA8AACsDAXLDAIhDAFjAAA4DAHlAABqAAAEDAKJAACMDAWjDAVbDAUXDATnDASlDARpAAB2AACQAABKAACSAAA8AACsAACcAACOAAAoDBFLDAuhDAhNDAgZDAfbAAAMAACsAAAoDAtJDAsZDArbDAqXDAnjAACYDAplAAD-AAAEAAA8AACsAAAoAAAQDBEZDAzNDAylAAAIAAC0DBDJDBCBDBBlDBAnDA_XDA-bDA9jDA8pAAB2AACgAADQAACsAAA8AACuAAC0AAAOAAAQAAAoDBjJDBiZDBhNDBShDBRXDBQbDBNjAABkDBPlAABKAAAEAACsAAA8DBgBDBflDBenDBdXDBcbDBbjDBapAAB2AACgAADQAACsAAA8AACuAAC0AAAOAACOAAAoAAESAADsDETBDDmPDDlVDCiTDCHNDBuJDBtXAAAcAAA8DCGZDBzLDByXAAEIAAA8DB5hDB2jAAA4DB4lAABqAAAEDCFbDCEjDCDnDCCXDCBlDCApAAB2AACIAAEoAAA8AACKAACYAACsAAAoDChLDCQhDCPZDCMjAAA4DCOlAABqAAAEAAAoDCSJAACMDCgXDCfbDCejDCdnDCcZDCblDCapAAB2AACQAABKAAAoAACSAACcAACsAAA8AACODDILDCtNDCohDCnXAAEIAAA8DCsZDCrlAAAIAAC0AAAoDDHJDC4hDC3ZDCyjAACYDC2XDC1lAAD-AAAEAAA8AAAoDDGZDDFlDDEnDDDXDDCbDDBjDDApAAB2AACgAADQAACsAAA8AACuAAC0AAAoAAAQDDkJDDjNDDUhDDTXDDSbDDPjAABkDDRlAABKAAAEAACsAAA8DDiZDDhlDDgnDDfXDDebDDdjDDcpAAB2AACgAADQAACsAAA8AACuAAC0AAAoAACOAAESAADsDD-NDD9lDD8XDDzTDDsJAAAgDDwLDDvVAAAIAADsDDyhAADGAAGmDD3LDD2jAAAGAAD2DD7JDD6hAABKAACwAAESAAA8AAEeDESLDEJJDEIjDEHVDEETAACMDEGhAACYAACwAADsAAD2DERTDEQhDEPVDEOjAAA4AAD2AADsAAEkAAAQAACODFDPDFCVDEtTDEkNDEjjDEcJDEbXAAAcAAA8DEehAAA4DEiLDEhXAAAGAAA8AACUAABCDEsLDErjDEohAAA4DEqJAACMAACWAABCAACODFBhDE4LDE3jDE0NDEzXAAAGAAA8DE2JAACYAAAQAABCDFANDE_JDE-jDE9XAABkAAA8AABCAAESAACOAAC8AADsAAAODF6BDF5VDFcLDFbjDFSTDFLJAACMDFNhAAA4DFRNDFQlAAAIAACyAAE8DFahDFXNDFWlAAAIAACyDFZJAACYAAAQAACkAADIDF4NDFnTDFiJDFhXAAAcAAA8DFmhDFljAAA4AADIAAG6DF3JDF2hDF1jDFwPDFtdAAA2DFvXAABkAAA8DF0dDFzXAABkAAA8AAAqAADIAACkAAESAACOAADsDGCPDGBdDGAVDF_jAAA2AADIAADsAAAuAAAO"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03360
