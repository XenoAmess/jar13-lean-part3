module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03550MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1408, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 144, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[130], [40, 80, 528, 544, 1040, 1056], [129], [513], [258], [260], [514], [132]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3180, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨921, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3728, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3337, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨102048, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85408, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82089, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨198816, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2570, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨85097, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149513, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨198668, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279440, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨541520, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4688, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1065872, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨540755, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81971, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨591408, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨151808, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨137481, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133228, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2313, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149760, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165376, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166400, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4435, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1363, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨8595, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557136, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1081488, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295056, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065107, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278675, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨82694, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨82736, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨50512, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨57744, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53584, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨197893, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨3493, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114170, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589920, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨8714, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327738, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589910, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114124, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327692, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137637, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2469, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200965, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨198917, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081354, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149669, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57610, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065738, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279306, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8457, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278693, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49205, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨328597, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99077, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨165898, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4453, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨133477, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165123, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨168195, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨166147, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨163942, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨82844, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨8764, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065788, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279356, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540873, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨540773, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨166054, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57865, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90681, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90380, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081404, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294972, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107020, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98460, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨49305, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨147557, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1082121, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295689, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114937, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328505, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590677, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨198150, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨201222, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨199174, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1638, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨4710, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨133734, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨3750, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨137894, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2726, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148995, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4553, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1481, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨152067, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨150019, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨99669, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102741, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨57660, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163920, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨83555, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨90787, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86627, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114272, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165948, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83296, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨90528, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86368, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨166032, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279462, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065894, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541542, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨8870, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065125, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99683, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨50534, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨133712, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨3644, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9408, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102755, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨106915, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103008, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨107168, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99936, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨3162, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133210, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99241, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨91241, ⟨[(0,7), (4,7), (2,8), (3,8), (3,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590028, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557258, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨147539, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨133459, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨149045, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨152117, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨150069, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨50634, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53706, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4810, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1738, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨86476, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83404, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨198192, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨201264, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨199216, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨197939, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201011, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨198963, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨103116, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨100044, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨149651, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557158, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨3475, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9324, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98474, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨198714, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558025, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨53961, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨50889, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨198806, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53861, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨50789, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557925, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨295845, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082277, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58021, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8613, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196694, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨107626, ⟨[(1,7), (4,7), (2,8), (3,8), (3,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53606, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295078, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081510, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57766, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328800, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨329264, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12480, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨281091, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨84643, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101024, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205836, ⟨[(2,7), (4,7), (3,9), (4,9), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51877, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297472, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨393306, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51721, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84384, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263433, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280832, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨148304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨263690, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨402000, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨100771, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394073, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148326, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨418048, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393324, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558339, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨296195, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2451, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297219, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263740, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101781, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591109, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨328965, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨329989, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨51466, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51600, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85398, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨593046, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327830, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164709, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨330246, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨165173, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨197461, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨51622, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100876, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84236, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330288, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨165273, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨263571, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263589, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84537, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2620, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281141, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196812, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨164042, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨147657, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨149145, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨296038, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨263824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198057, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨279653, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296016, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨558389, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨296245, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨297269, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨148426, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨541642, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨198314, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨279635, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164809, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨591155, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨329011, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨83286, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨328790, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨52313, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51516, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101468, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263846, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BtOPAl7JAPyTAHjNADAfABhHAAIDAAAGAASBAALRAAAIAANdAADSAAPjAAECAARVAAAyAAA6AA6hAAVLAAAWAAXFAADQAAZXAAHCAAbVAAAyAArRAAedAAASAAgbAAAwAAijAAECAAkZAAA2AAmlAABeAAonAABaAAqpAABcAAAsAAtjAAECAA5dAAwbAAAwAAyZAAA2AA0lAABeAA2nAABaAA4pAABcAAAsAAA6AA8XAAHCAA-lAABeABQRABBdAAASABDbAAAwABPFABGVAAAyABIpAABcABKZAAA2ABMjAAECABOnAABaAAAsAAAiABgFABTbAAAwABVjAAECABfdABYpAABcABaVAAAyABcZAAA2ABenAABaAAAsAABMAAHWABjXAAHCACZRABmdAAASACQBAB7FABqLAAAMABshAACkABuVAAAyABwbAAAwAByZAAA2AB0jAAECAB2lAABeAB4nAABaAB6pAABcAAAsAB9VAAAyACNhACALAAAWACCbAAAwACEZAAA2ACGjAAECACIlAABeACKnAABaACMpAABcAAAsACPjAAECAAAqACWhACTLAAAWACVlAABeAACMACYlAABeAACMACbjAAECAC_BAC-dACjLACgFAACgACihAAAWAAAqAClDAAAUACnVAAAyACpbAAAwACzFACsZAAA2ACulAABeACwnAABaACypAABcAAAsAC9hAC2ZAAA2AC4lAABeAC6nAABaAC8pAABcAAAsAAAqAABMAABKAFIDADDHAAAGAEBBADGRAAAKADwdADJjAAFAADTLADMFAAAAADOhAAA-ADQVAAAyADSbAAAwAAGkADVVAAAyADXbAAAwADjFADalAABiADcnAAA8ADeXAAHCADgZAAA2ADipAABgAAAsADvhADmXAAHCADoZAAA2ADqlAABiADsnAAA8ADupAABgAAAsAAGkADyXAAHCAEAjAD5hAD2LAAAoAD4lAAGYAAGyAD_FAD8bAAAwAD-lAAGYAAGyAAHuAABMAEDXAAHCAFHRAEudAEZhAEILAABoAEKjAAG0AEMVAAAyAEObAAAwAEQFAABmAESZAAA2AEUlAAAuAEWnAAA0AEYpAAA4AAAsAErFAEcLAAAAAEebAAAwAEgjAAG0AEiVAAAyAEkZAAA2AEmlAAAuAEonAAA0AEqpAAA4AAAsAEtjAAG0AAAqAE6hAE1LAEyVAAAyAE0jAAAoAAAmAE5lAE4jAAGYAAAmAACMAFGFAE9bAAAwAE_VAAAyAFBZAAA2AFFjAFElAAGYAACMAAAmAAAiAABKAFKXAAHCAGWRAF1HAFOBAAAIAF0dAFjhAFSLAABoAFUFAAC2AFWbAAAwAFYjAAG0AFaVAAAyAFcZAAA2AFelAAAuAFgnAAA0AFipAAA4AAAsAFlbAAAwAFnjAAG0AFzFAFqlAAAuAFspAAA4AFuVAAAyAFwZAAA2AFynAAA0AAAsAABSAAAUAF5dAF4jAAG0AACmAGVBAGIhAGBLAF-VAAAyAGAjAAAoAACmAGHlAGEVAAAyAGGjAAGYAACmAACQAGUFAGLbAAAwAGNVAAAyAGPZAAA2AGTjAGSlAAGYAACQAACmAABSAAAUAHEHAG_BAG6dAGfLAGcFAABkAGehAAAcAABSAGhbAAAwAGjjAAICAGllAACMAGxFAGohAAAiAGqVAAAyAGsZAAA2AGunAAC-AGwpAACKAAAsAGzVAAAyAG1ZAAA2AG3nAAC-AG5pAACKAAAsAG-jAG9lAAGYAAGyAABMAHDjAHClAAGYAAHMAACyAHiBAHhdAHUhAHLLAHKlAACeAACQAHNbAAAwAHTlAHQVAAAyAHSjAAGYAACmAACQAHgFAHflAHYLAACcAHabAAAwAHcVAAAyAHejAAGYAACmAACQAABSAAHYAABKAKTLAImhAHnXAAHCAIDHAHqFAABkAHsDAAAGAH0RAHvBAAAIAHxdAABoAHzfAAAWAAAUAH2fAAAWAH-BAH5dAAAcAH9jAH8lAACeAAGyAABMAICjAIBlAACeAAHMAACyAIVRAIGdAABoAIQBAIJFAAAMAILDAAAKAINfAAAWAIPlAACeAACQAISfAAAWAIUlAACeAACMAIlBAIedAIZDAAA-AIbfAAAWAIdlAACeAACQAIgfAAAWAIkDAIjlAACeAAGyAAHYAABKAJQFAIpXAAHCAIrHAABkAI_BAIuRAAAMAI2dAIxDAAAAAIzfAACgAI1lAACcAACQAI4DAAAAAI-fAI9jAI8lAABeAAGyAABMAAHYAJPRAJIdAJDDAAAAAJFfAAASAJHlAAAuAACQAJKDAAAAAJOfAJNlAABeAACMAAAUAABKAJyHAJjBAJURAAAIAJadAJXDAAAGAJZfAADSAABSAJcXAAHCAJilAJfDAAAGAJhfAABeAABSAAGyAJlDAAAGAJxfAJoXAAHCAJsRAJrdAAASAAAiAJwjAJvlAABeAAHWAACIAABSAJ0XAAHCAKGRAJ9dAJ4fAAASAJ8DAJ7lAAAuAACAAABSAKFBAKADAAAKAKEfAKDlAABeAACAAABSAAAiAKSBAKRdAKMDAKLlAABiAACAAKQfAKPlAABeAACAAABSAAHuAABKAMxRALGBAKXHAAAIAKZDAAAKAKtfAKcXAAHCAKoFAKfhAACkAKhdAAASAKjlAABeAKnVAKmjAABOAAAoAAGUAKsjAKrVAABOAAACAABGAK7FAKyhAKxlAACiAACQAK6lAK1dAAAuAK3VAAIIAK5bAAAwAAGKAACQALFjALElAK_dAAAuALBVAAIIALDbAAAwAAFsAACQAAC0ALudALJfAAASALdDALMHAAAGALOXAAHCALYFALRhAABmALXjALUlAAAuALWVAAA6AAGUAAAoALcjALbVAAA6AAACAABGALflAAAuALpFALoHALjhAAC2ALnjALmVAAA6AAGUAAAoAACQALtjALsVAAA6AAIGAAC0AMKHALxDAAAGAMJfAL-FAL1hAADQAL3XAAHCAL5lAABeAL9VAL8jAABOAAAoAAGUAMAXAAHCAMClAABeAMIhAMHVAMGjAABOAADUAAIMAAAiAAAUAMeFAMNXAAHCAMRfAMQlAABeAACMAMdDAMWhAMVlAAHgAACMAMcVAMbjAMalAAIIAACMAAAmAAAkAAAUAMwjAMlfAMiXAABQAMkVAABOAAACAMvhAMqVAMplAAIIAACMAMuDAMtXAAHCAAACAAAUAAAiAADUAMzXAAHCAObHAM2DAAAGANcfANPdAM6BAADSANEFAM9hAADQAM_lAABeANDVANCjAABOAAAoAAGUANKhANJVANIjAABOAACsAACoANOjANNVAABOAACoAAAoANXhANSFAADQANWjANVlAABeAAGyAABMANbjANaVAABOAAEOAAAoAOEBANxdANoFANhhAAAiANjlAACMANnVANmjAAIEAAAoAAGUANqlAACMANwhANvVANujAAIEAAC0AAIGAABSAODjAN8FAN3hAN2lAACAAAGyAN7VAN6lAAIIAAGyAAEOAOCVAOBhAOAlAAIIAAGyAABSAAEiAABMAOQFAOJhAOIlAACAAAHMAOPVAOOjAONlAAIIAAHMAAAoAAEgAOajAOZVAOYdAOXhAOWlAAIIAAHMAABSAAAUAACoAACsAPxBAPSdAOtDAOoFAOhhAAAiAOjlAABiAOnjAOmVAADyAAGUAAAoAOsjAOrVAADyAAACAABGAO9fAO4FAOxhAAAiAOzlAABeAO3VAO2jAABOAAAoAAGUAO8jAO7VAABOAAACAABGAPJFAPAhAAAiAPIjAPHlAPEVAAIIAPGbAAAwAAGKAACQAAAoAPRjAPQVAPPhAPOlAAIIAACQAABSAAACAABGAPwjAPjhAPYfAPXlAABeAAGyAPiDAPdFAPclAAHgAAGyAPhVAPglAAIIAAGyAAACAAHYAPvFAPofAPnVAABOAAEOAPuDAPtVAPslAAIIAAGyAAEOAAHYAAHuAABMAABKAbKfAUbDAP2HAAAGASCBARBRAQKLAP7FAAAAAP9hAAAWAP_XAAHKAQHNAQCdAAAUAQEVAABWAQGjAAECAAAqAQJlAABeAACAAQwNAQNVAABWAQPjAAECAQRdAAAUAQhFAQUhAABSAQWbAABYAQYXAAHKAQaZAABUAQclAABeAQenAABaAQgpAABcAAAsAQjbAABYAQvhAQmXAAHKAQoZAABUAQqlAABeAQsnAABaAQupAABcAAAsAAGkAQyXAAHKAQ8FAQ1hAABSAQ3lAABeAQ7jAQ6VAACuAAGUAAAoARAjAQ_VAACuAAACAABGARDdAAAUARdjARGNAAECARQhARJLAAAWARLFAABSARNXAAEUARPlAABeAAGyARaFARTLAAAAARVlAABeARZVARYXAAEUAAGyAAEOARcXAAEUAAHuARrhARglAABeARiLAAAWARqXARnNARmVAAAEAAA6ARpFAABSAAHEAABMAR3FARuLAAAAAR2NAR1VARylAABeAR0XAAAEAABMAAA6AAAoASBXAR8NAR7VAAAEAAA6ASALAR_lAABeAACAAAAoAAAqAS-FASFLAAAAASjNASIjAAECAScRASZdASMVAABqASObAABsASQlAABeASSnAABaASUXAAHaASWZAABuASYpAABcAAAsASblAABeAACMASiXASfVAAAEAShlAABeAAGwAABKASlhAABSAS1dASwRASvjASqXAABMASslAABeASuVAAA6AAGUAAAoAS0XASzjAAEUAAAoAABKAS5RAS4lAABeAACMAS9XAS8jAAEUAAAoAABKAT6hATfNATCjAAECATYRATVdATGLAAAWATIVAABqATKbAABsATMXAAHaATOZAABuATQlAABeATSnAABaATUpAABcAAAsATXlAABeAACMATeXATblAABeATdVAAAEAAGwAABKAThLAAAWATvRATqdATlXAAHaATpjAToVAAA6AAACAABGATujATtlAABeAACMAADUAT5XATylAABeAT4dAT3VAT2jAAEUAAHEAACoAACMAABKAUORAUNdAUENAT_jAAECAUBVAABqAUDbAABsAAGkAUKjAUHXAABMAUJlAABeAACAAUMXAAHaAAAqAAAiAUaXAUVNAUSjAABIAUUVAAAEAABwAUZdAUYlAABeAACAAAAiAABKAXTNAWgHAVdFAUgLAABkAVCBAU3RAUkdAADSAUmhAADQAUoVAAD2AUqjAAECAUsbAACaAUuXAABKAUwZAAD0AUylAABeAU0nAABaAU2pAABcAAAsAU5dAADSAU7jAAECAU9lAABeAVBXAVAVAAAEAAA6AABMAVEjAAECAVYdAVXRAVIhAADQAVKVAABqAVMbAABsAVOXAAHaAVQZAABuAVSlAABeAVUnAABaAVWpAABcAAAsAAAKAVcVAVbXAAAEAAD6AADyAVfjAAECAV5dAViBAADSAV4RAV1hAVmLAAAWAVoVAABqAVqbAABsAVsXAAHaAVuZAABuAVwlAABeAVynAABaAV0pAABcAAAsAV3VAABqAADgAAAKAWXRAWOBAV9VAAD2AWNhAWALAAAWAWCbAACaAWEXAABKAWGZAAD0AWIlAABeAWKnAABaAWMpAABcAAAsAADgAWWhAWVVAWSlAABeAWUXAAAEAAD6AADyAAAiAWfhAWalAABeAWeXAWdVAAAEAAA6AABMAABmAXSXAWjjAABIAW5RAWmdAAHaAWoVAAAEAW4BAWvFAWsLAACEAWulAABeAAG2AW3hAWyLAAAWAW2bAW1lAABeAAG2AAB4AADgAADyAW7VAAAEAXRdAXGhAXFBAXALAAAWAXEbAXDlAABeAAG2AAB4AAAKAXQFAXPBAXKLAACgAXObAXNlAABeAAG2AAB4AAAKAADgAAA6AAAgAYXLAXyHAXXFAABkAXZhAAAWAXlBAXcdAADSAXkRAXfXAABKAXjjAXilAABeAAHkAADkAABmAXxRAXwdAXtjAXqXAABMAXslAABeAAHkAXvXAAHaAADkAAAiAAAKAX0hAAAWAYKFAX_BAX6RAX5XAACEAAAgAX8dAACgAX-lAABeAACYAYJRAYEdAYDXAAHaAAAgAYIXAYHlAABeAACMAAAgAAAKAYWXAYRRAYOdAAHaAYQlAABeAACAAYVdAYUlAABeAACAAABmAAAgAZ1FAZIHAYbhAADQAYpdAYeBAADSAYoRAYnjAYiXAABMAYklAABeAYmVAAA6AAGUAAAoAAAKAY9RAY0BAYtXAABKAYvlAABeAYzVAYyjAAHyAAAoAAGUAY8jAY3lAABeAY7VAY6XAAEUAAGeAAEEAAAoAZHjAZAlAABeAZGBAZFVAZEXAAEUAAGyAAEOAAAKAAAoAZkRAZNdAZMXAAHaAAAgAZfBAZWhAZVXAZSVAAHQAZUlAABeAAG2AAAgAZYlAABeAZeVAZdXAZcjAAEUAAAoAAAgAAGUAZjXAZilAABeAACMAAAgAZ0BAZxdAZohAAAiAZqlAABeAZwVAZvXAZujAAEUAAAoAAAgAAGUAZzlAABeAACYAAAKAapjAaURAaBdAZ6XAABMAaAHAZ9BAADSAZ_VAAA6AADmAAAgAaPHAaGBAaFVAAHyAADmAaOhAaJlAABeAaNVAaMXAAEUAAGeAADmAAAiAaTVAaSXAAEUAAAgAADmAaoBAafHAaYdAADSAaehAabXAAEUAadlAABeAAGyAABmAajhAaiXAAEUAAAgAandAamlAABeAACAAABmAAAKAbJhAa8dAazHAauBAADSAayRAaxXAAHaAADqAAAKAa7XAa2RAAHaAa6BAa5lAABeAAHEAAAKAAAgAbIBAbHRAbCHAbBXAABKAADqAbGXAbFlAABeAAHEAAAgAAG-AADUAAAoAggDAdbBAcURAbPXAAHKAb3NAbSHAAAGAbmhAbZLAbWVAABWAbYjAAAoAABOAbbVAABWAbljAbedAAFAAbgFAAGIAbibAABYAbklAAGYAAGoAABOAb2FAbtdAbqLAAAAAbsjAAFAAABQAbvVAABWAbxbAABYAb1jAb0lAAGYAAGoAABOAAHsAcFhAb8LAb7lAACeAAGoAcElAb_FAAHgAcBHAAAGAcDVAAH0AAACAAGoAcHHAAAGAcTFAcKLAAAAAcSjAcRlAcOdAABiAcQVAAH0AAEyAAGoAAAoAAHsAdadAcxNAcYjAAFAAcaHAAAGAckFAcdLAAAAAcjVAcglAABiAciXAAAEAABQAABOAcshAcrVAcolAABiAcqXAAAEAABQAABOAcwXAcvVAAAEAABOAAAqAc9LAc0hAAA-Ac2FAAAAAc4HAAAGAc8XAc7lAABiAACAAAHsAdNhAdAHAAAGAdCFAAAiAdIXAdFjAAFmAdHlAABiAAHEAdMjAdLlAABiAAGoAABGAdPHAAAGAdZjAdSlAABiAdYFAdXVAdWXAAFmAAGoAAEyAACAAAAoAAASAddHAAAGAfhRAekdAeBhAdyjAdjXAABMAdpNAdmLAAAoAdolAAGYAAGoAdxlAdsLAACeAduFAAHgAdwVAAA6AAACAAGoAd2LAd1XAAGuAABQAeAXAd_VAd6FAAHcAd8NAAAEAd-lAAGyAAHEAABOAABQAePjAeEXAABMAeOFAeJNAeIlAAGYAAGoAeLLAAAAAeNVAAA6AAEyAAHsAeZFAeSLAAAAAeYNAeXXAeWVAAAEAABOAABQAAAoAejXAeeNAedVAAAEAABOAeiLAehlAAGyAACAAAAoAAAqAfgXAe1NAeshAepjAABIAerVAAAEAABOAe0bAevVAAAEAezFAeyjAABIAABOAAAiAADEAfNhAe6LAe5lAACeAACMAe-FAe9lAAHgAACMAfMVAfLjAfKZAfJbAfIlAfHnAfGpAAAsAACKAADAAACMAADEAAF6AADUAAF8AffFAfQLAAAAAfeVAfdZAfcbAfbjAfalAfZnAfYpAAAsAACKAAB2AACMAAAoAADEAAEuAAEyAAAiAAGsAgfXAgChAfpNAfmjAABIAfoVAAAEAABOAftLAfslAACeAADYAfxFAfwlAAHgAADYAgBdAgAVAf_jAf-ZAf9bAf8lAf7nAf6pAAAsAADWAAF-AADYAACaAACqAAHiAACoAAASAgeFAgLNAgKbAgHVAAAEAgJjAABIAABOAACaAgNLAAAAAgddAgcVAgbZAgabAgZjAgYlAgXnAgWpAAAsAADWAAB2AADYAAAoAACaAAEuAAEyAAASAACkAABKAjoHAifBAhkFAhLRAgmLAABkAg0hAgpXAABKAgzjAgsNAAH-AgudAAAiAgwVAABwAgylAACAAAGoAABQAhANAg3XAABKAg_jAg6dAAICAg8bAACaAg-lAAGYAAGoAABQAhCXAABKAhKjAhJlAhGdAACMAhIVAAGwAAEyAAGoAAAoAhjdAhOLAABkAhYNAhRjAAICAhThAAAiAhXVAhWXAAAEAABQAABOAhahAAAiAhijAhdlAACMAhhVAhgXAAAmAAGoAAEyAAAoAAASAh-NAhvjAhodAAICAhuRAhrXAABIAhtlAAGYAAGoAAASAhzRAhyVAAD2AABOAh9dAh8hAh3LAAAcAh7VAh6XAAAEAABQAABOAABSAAASAiKLAiJhAiCdAAAcAiIRAiFXAABKAiHlAACeAAGoAAASAABSAiejAiTRAiOXAABKAiSlAiRVAAGwAADmAAGoAiddAichAiXlAACMAibVAiaXAAAmAAGoAADmAABSAAASAAC0AjnRAjmdAjLhAiuLAilXAAGuAipNAiojAAAoAABQAitjAislAACeAAGoAABQAi6FAi3jAiyXAAAqAi0NAAH-Ai2lAACAAAGoAi5XAAHuAABQAjEjAjBNAi-XAABIAjAlAAGYAAGoAjDVAAA6AADmAjKNAjJXAjIVAAAEAABOAABQAAC0AjbjAjSNAjPXAABIAjRlAAGYAAGoAjYLAjVXAABMAjXFAABkAABSAjaVAAA6AAEyAjlFAjeLAABkAjkNAjjXAjiVAAAEAABOAABQAAAoAABSAAAUAAAKAl6XAk5RAkAdAjtjAABMAjzhAjwLAAGuAjylAAGyAACQAj_FAj6LAj3BAACEAj5lAAGyAACQAj-NAj9VAAAEAABOAAAoAABSAk4BAkdFAkELAACEAkKNAkHVAAAEAkJjAABIAABOAkOhAkNlAAHWAACQAkcVAkbZAkabAkZjAkYlAkXnAkWpAAAsAACOAAB2AACQAAAoAAB4AAEuAAEyAk3hAkkNAkhjAABIAkjVAAAEAABOAkoLAknlAACeAACQAk2VAk1jAk0ZAkzbAkylAkxnAkwpAAAsAACOAAFoAACQAAB4AADoAAC0AADmAABSAAAUAl5BAl4dAldFAlGLAlDNAlAjAABIAlCVAAAEAABOAlFlAACcAACQAlMNAlJVAAAEAlLjAABIAABOAlOhAAAiAlcVAlbZAlabAlZjAlYlAlXnAlWpAAAsAACOAAB2AACQAAAoAAB4AAEuAAEyAl3hAlkNAlhjAABIAljVAAAEAABOAloLAlnlAACeAACQAl2VAl1jAl0ZAlzbAlylAlxnAlwpAAAsAACOAAFoAACQAAB4AADoAAC0AADmAABSAAASAAAKAAAgBKBNA5MLAuDhAn4FAmBHAABkAmxBAmWRAmFdAAAiAmHXAACEAmNfAmKDAABSAmMTAACkAAAgAmPVAACoAmRjAAAoAmVTAmUDAAAKAACmAABOAmYdAAAiAmiDAmbjAAAoAmfTAmeVAADmAAA6AmhfAABSAAASAmkjAAAoAmsfAmpTAmoVAAEyAAA6AmrlAACeAACYAmwXAmvVAAAEAAA6AABMAnVDAm-TAm1XAADwAm9RAm4dAABmAm6fAABSAm8jAAAoAAAmAABKAnAfAABSAnORAnHdAnEjAAAoAnGVAAEOAABOAnNXAnKjAAAeAnMVAAAEAABOAAGsAnUXAnRjAAAeAnTVAAAEAABOAABKAntRAngdAnZXAAGuAnbjAAAoAnffAneTAAASAAAgAACmAnijAAAoAnoTAnnfAnmXAAGiAAAmAAAUAnsXAnrVAAAEAADyAAAgAn3XAnyfAnxTAAGiAAAKAn0jAAAeAn2VAAAEAACuAABKAn6jAAAoArWdApbRAoyHAn_BAAAcAoTfAoCDAAFuAoEVAAEOAoGTAAASAoIbAAEQAoKXAAGuAoMZAAESAoOlAACeAoQnAAB2AoSpAAEKAAAsAoVVAAEOAoxTAokDAoZbAAB4AobXAAAgAodZAAESAoflAACYAohnAAB2AojpAACWAAAsAombAAEQAooXAAGuAoqZAAESAoslAACeAounAAB2AowpAAEKAAAsAABOAo0VAAEOApKTAo3fAAASApHDAo6BAAAKAo8bAAEQAo-XAAGuApAZAAESApClAACeApEnAAB2ApGpAAEKAAAsApJXAAGuAACmApMXAAGuApafApZDApQbAAEQApSZAAESApUlAACeApWnAAB2ApYpAAEKAAAsAAAgAABOAqTBApeHAAAcAqETApxfApiVAAEyApkDAAAUApmbAAEwApoXAAGiApqZAAEuApslAACeApunAAB2ApwpAAEKAAAsAqBDAp0VAAEEAp2bAAEGAp4XAAGgAp6ZAAEIAp8lAACeAp-nAAB2AqApAAEKAAAsAqDlAACeAACQAqMDAqHfAAAUAqLVAqKXAAAEAABQAABOAqSXAqPVAAAEAqRlAACeAAG2AAAgAqzfAqoHAqXDAAFuAqnTAqaVAAEyAqcbAAEwAqeXAAGiAqgZAAEuAqilAACeAqknAAB2AqmpAAEKAAAsAAAKAqyXAqrTAAGiAqxbAquVAAAEAqwlAACeAAGwAACaAABKArRDArKHArFTAq4VAAFQAq6bAAB4Aq8XAAAgAq-ZAAFOArAlAACeArCnAAB2ArEpAAEKAAAsArJVArIXAAAEAABQAABOArQXArNVAAAEArPlAACeAAGwAABKArVVArUXAAAEAACyAACuAt2RAs1BAsWfArtHArcDAAFuAreTAAE4ArgVAAD2AribAACaArkXAABKArmZAAD0ArolAACeArqnAAB2ArspAAEKAAAsAr_DArwVAAEgAryTAAAKAr0bAAEsAr2XAAG6Ar4ZAAEqAr6lAACeAr8nAAB2Ar-pAAEKAAAsAsPTAsCVAAEyAsEbAAEwAsGXAAGiAsIZAAEuAsKlAACeAsMnAAB2AsOpAAEKAAAsAsVbAsSVAAEoAsUlAACeAAG2AAB4AsqHAsZVAAD2AspTAscbAACaAseDAAAKAsgXAABKAsiZAAD0AsklAACeAsmnAAB2AsopAAEKAAAsAABOAsyDAstTAAAKAsxVAswXAAAEAABQAABOAs0lAACeAACQAthTAtMfAtJHAs6DAAFuAs8VAAEyAs-bAAEwAtAXAAGiAtCZAAEuAtElAACeAtGnAAB2AtIpAAEKAAAsAtLXAAGiAAAmAteHAtdDAtQVAAFQAtSbAAB4AtUXAAAgAtWZAAFOAtYlAACeAtanAAB2AtcpAAEKAAAsAAAUAtglAACeAACMAtxDAtqHAtlfAAFuAtpVAtoXAAAEAABQAABOAtwXAttVAAAEAtvlAACeAACMAAAmAt1XAt0VAAAEAADyAAD6At-fAt9XAt6TAAGiAt8VAAAEAAA6AABMAuCXAuBVAAAEAAA6AABMAznFAw6BAvNRAuIHAABkAusDAuffAuMTAAAKAuOdAAAUAuQVAACoAuSjAAC0AuUbAAGGAuWXAACEAuYZAACqAualAAGOAucnAAFoAuepAAGQAAAsAuhTAAAKAujXAACEAurjAumdAADUAuobAAGGAuqlAAGYAAGoAABQAuuXAACEAvMTAvBfAuydAAASAu0VAACoAu2bAAGGAu4jAAHiAu6ZAACqAu8lAAGAAu-nAAF-AvApAAGCAAAsAvLlAvEdAACcAvGVAACoAvIbAAGGAvKjAAGYAACmAACQAAAgAwLdAvQHAABkAvuDAvlTAvUfAAAUAvWXAADwAvYVAADmAvaZAADoAvcbAAEcAvejAADUAvglAACcAvinAADAAvkpAAEeAAAsAvnfAAAUAvpjAADUAvtVAvsXAAAEAABQAABOAvwjAADUAwIfAwBTAv0VAAF8Av2bAAGEAv4XAAGmAv6ZAAF6Av8lAACcAv-nAADAAwApAAEeAAAsAwHbAwEVAAEoAwGlAACcAAG2AAB4AwKlAACcAACQAwpDAwajAwPfAAC0AwZTAwSXAABIAwUHAABkAwWbAAEcAwYlAAGYAAGyAAASAweTAwdVAADmAAA6AwofAwnVAwiHAABkAwklAAGOAwmXAAAEAABMAAA6AAASAwrHAABkAwxXAwujAABIAwwVAAAEAAA6Aw5fAw4jAw3TAw2lAAGYAAGyAAAgAABMAAHYAyYDAw9HAABkAxfTAxAXAADwAxeRAxTdAxEfAAASAxGbAAEcAxIjAAG-AxKVAADmAxMZAADoAxOlAAEWAxQnAAEaAxSpAAEYAAAsAxdlAxWVAADmAxYfAAGOAxabAAEcAxcjAAGYAAAmAACMAABKAyBfAxijAAC0Ax2RAxzdAxmVAAEiAxobAAGSAxqXAAHqAxsZAAGMAxulAAGOAxwnAAFoAxypAAGQAAAsAx1lAAGOAACMAyAXAx5VAAAEAx_dAx-bAx9lAAGOAAGwAACaAAA6AABKAyPXAyIRAyFjAABIAyHVAAAEAABOAyObAyLVAAAEAyNjAABIAABOAACaAyXRAyWdAyVjAyUlAAGYAAGoAABQAAGsAABKAyaHAABkAzORAy5dAymjAyfXAABIAylTAyifAAASAyklAAGYAACQAAAgAyyfAypTAAASAyxbAysVAAEoAywXAyvlAAGyAAG2AAAgAAB4Ay4XAy1VAAAEAy3lAAGyAACQAACmAzFXAzEfAy9jAABIAzBTAzAlAAGoAACMAzDVAAAEAADyAAAUAzNTAzMfAzLjAzKlAAGYAACMAAAmAAAUAAAgAzmXAzdfAzcTAzTjAABIAzbbAzWVAAAEAzadAzZlAAGoAAGwAAA6AACaAAAKAzldAzgVAAAEAzklAzjjAABIAACuAACQAAAUAABKA33HA2IBA0rRA0ODA0BfAzudAAAUAzwTAAAKAzyVAAD2Az0jAAIAAz2bAACaAz4XAABKAz6ZAAD0Az8lAACQAz-nAAE-A0ApAACOAAAsA0DTAAAKA0FXAABKA0NjA0IdAAICA0KbAACaA0MlAAGYAAGoAABQA0QXAABKA0kTA0jfA0UdAAASA0WVAAD2A0YbAACaA0ajAAIeA0cZAAD0A0elAADYA0gnAAFyA0ipAADWAAAsAABSA0qjA0ndAAICA0plAAGYAAHkAADkA1jdA1KDA1BTA0wfAAAUA0yjAAICA00VAAFQA02bAAB4A04XAAAgA06ZAAFOA08lAACMA0-nAAC-A1ApAACKAAAsA1DfAAAUA1FjAAICA1JVA1IXAAAEAABQAABOA1MjAAICA1eTA1dfA1QbAADEA1SXAAGsA1UVAAF2A1WZAAF0A1YlAACMA1anAAC-A1cpAACKAAAsAABSA1iXA1hVAAAEAADgAADkA11jA1wDA1nfAAIAA1vTA1qXAAAgA1sbAAB4A1ulAAGYAAGyAAASA1yXAABIA10lAAGYAAGyA2BDA16TA15VAAFQAAA6A2AfA1_VA1-XAAAEAABMAAA6AAASA2HTA2GXA2FVAAAEAAA6AABMAABmA3SDA2pTA2gRA2fdA2OfAAASA2QjAAIWA2SVAAFQA2UbAAB4A2WXAAAgA2YZAAFOA2alAACYA2cnAAIYA2epAACWAAAsAAAiA2mjA2jXAAAgA2llAAGYAAHWA2oVAAFQAABwA3DfA2sjAAIAA2-RA29dA2wbAACUA2yXAAHYA20VAAFKA22ZAAFMA24lAACQA26nAAE-A28pAACOAAAsAAAiA3CVA3BXAAAEAACIAABwA3RRA3MjA3LdA3IXAABIA3KlAAGYAAGoAAAiA3QXA3PVAAAEAABOAABQAACkA3mjA3fRA3edA3XXAABIA3ZlAAGYA3dTA3cfAAASAABSAAHkAAAiA3lfA3iXAABIA3klAAGYAAHWAABSA3yRA3tTA3sdA3rfAAASAABSAAAiA3xXA3wVAAAEAADgAADkA32VA31XAAAEAACIAABwA4tXA36jAABIA38VAAAEA4WRA4JTA4IlA4BdAAGyA4HBA4EDAAAKA4GfAAGoAABSAAAiAACAA4VDA4UbA4TlA4OdAAGyA4SBA4RfAAHMAABOAAAiAACAAAGkAADgA4sBA4rdA4iDA4hbA4cfAAAUA4gTA4flAAGeAACAAABOAAGkA4qTA4pfA4obA4nlAAGoAACAAAGkAABSAADgAAA6AABwA4zRA4yjA4xlAAGYAACAAAAqA5LBA5KdA5BDA5AjA49TA46VAADyA48lAAGYAACAA4_fAAAUAAHsAAAqA5JTA5IfA5HjA5GlAAGYAACAAAAqAABSAAAgAAHuAABKBCsHA9ZBA7ORA5pdA5SjAAICA5cTA5VfAAASA5XDAAAKA5bFA5ahAAAiAAAWAAAAA5mhA5fFAAAiA5hVAAD2A5lfA5kDAAAUAAAAAABOA5oVAAD2AAFWA5rVAAD2A6XTA6CfA5vDAAAKA6BFA5yhAACkA50XAABKA52bAACaA54jAAIeA56ZAAD0A58lAADYA5-nAAFyA6ApAADWAAAsAAAAA6EDAAAKA6WFA6VhA6IjAAH-A6KbAACaA6MXAABKA6OZAAD0A6QlAACAA6SnAAE8A6UpAAB-AAAsAAAWAAAAA7HhA6mjA6bFAAH-A6dXAABIA6lDA6gfAAIAA6ibAACaA6klAAGYAAGoAAAAA7GfA63DA6qFAABSA6sbAACaA6uXAABKA6wZAAD0A6ylAACQA60nAAE-A62pAACOAAAsA7FFA66bAACaA68XAABKA6-ZAAD0A7AlAACAA7CnAAE8A7EpAAB-AAAsAAAAAABOA7NjA7KXAABIA7MlAAGYAAGWAAFWA8SdA7RjAAICA8BTA7ofA7VDAAAUA7nFA7YhAAAiA7abAADEA7cXAAGsA7eVAAF2A7gZAAF0A7ilAACMA7knAAC-A7mpAACKAAAsAAAAA78DA7rVAAFQA77hA7uFAAAiA7wbAAB4A7yXAAAgA70ZAAFOA72lAACMA74nAAC-A76pAACKAAAsAAAWA8AFA7_hAAAiAAAWAAAAA8NhA8EFAAAiA8IfA8HDAAAUAAAAA8MVA8LXAAAEAABQAABOA8RVA8QXAAAEAAFaAAFWA80jA8rTA8iDA8XfAAIAA8ZXAAAgA8hhA8cFAAH-A8ebAAB4A8glAAGYAAGyAAAWA8qFA8lhAAH-A8nXAABIA8plAAGYAAGyAAAAA8zhA8uFAAH-A8yfA8xDAAIAAAAAAAASAABoA9GTA85DA84VAAFQAAA6A9FFA9AhA8_XA8-VAAAEAAA6AABMA9EXA9DVAAAEAAA6AABMAAAAA9YhA9XfA9QDA9LlAACQA9PXA9OVAAAEAAA6AABMA9WFA9VVA9UXAAAEAABMAAA6AAAAAAASAABoBAnDA_oTA-nfA9ejAAIAA-CRA9hdAAASA9zFA9khAABSA9mVAAFQA9obAAB4A9qXAAAgA9sZAAFOA9ulAACQA9wnAAE-A9ypAACOAAAsA91VAAFQA93bAAB4A95XAAAgA97ZAAFOA99lAACQA9_nAAE-A-BpAACOAAAsA-EVAAFQA-WFA-HhAABSA-VdA-KbAAB4A-MXAAAgA-OZAAFOA-QlAACQA-SnAAE-A-UpAACOAAAsAAA6A-mhA-ldA-abAAB4A-cXAAAgA-eZAAFOA-glAACQA-inAAE-A-kpAACOAAAsAAA6AABwA_PFA_OhA-rjAAH-A-9RA-udAABmA-wVAAFQA-ybAAB4A-0XAAAgA-2ZAAFOA-4lAACAA-6nAAE8A-8pAAB-AAAsA-_VAAFQA_NdA_CbAAB4A_EXAAAgA_GZAAFOA_IlAACAA_KnAAE8A_MpAAB-AAAsAAA6AAAWA_RVAAFQA_jRA_idA_VjAAIWA_XbAAB4A_ZXAAAgA_bZAAFOA_dlAACYA_fnAAIYA_hpAACWAAAsAACgA_njA_mlAAGYAAISAAHmBAMfA_rjAAIABAHhA_uFAABSBAAdA__RA_ybAACUA_0XAAHYA_2VAAFKA_4ZAAFMA_6lAACQA_8nAAE-A_-pAACOAAAsAAAMBAGRBAFVBAEXAAAEAAFIAAFEAAAMBALVBAKXAAAEAAFaAAFWBAmhBAVFBAQjAAH-BAUXBATVAAAEAABOAABQBAfjBAeRBAddBAaXAABIBAclAAGYAAGoAACgAAAMBAldBAkVBAjXAAAEAABQAABOAACgAAAWBB_hBB-FBArjAAH-BBjRBBMdBAvbAADIBAxXAAHuBA_TBA0fAAASBA2VAAFUBA4ZAAFSBA6lAACABA8nAAE8BA-pAAB-AAAsBBLfBBCVAAFUBBEZAAFSBBGlAACABBInAAE8BBKpAAB-AAAsAABQBBeTBBdfBBQbAADOBBSXAAHsBBUVAAFkBBWZAAFiBBYlAACABBanAAE8BBcpAAB-AAAsAAAUBBiXBBhVAAAEAADyAAD6BB3fBB2TBBnXAAHsBBpbAADOBB1dBBsVAAFkBBuZAAFiBBwlAACABBynAAE8BB0pAAB-AAAsAABMAAAKBB9dBB8VBB7XAAAEAACyAACuAAAUAAAABCZjBCYdBCLRBCEXAABIBCGlAAGYBCKTBCJfAAASAAAWAAHwBCVVBCOXAAAEBCUFBCTTBCSfAABOAAAWAAAKAAAABCXlAAGYAAIiAAA-BCnRBCgTBCfdBCefAAASAAAWAAA-BCmdBClVBCkXAAAEAAFaAAFWAAA-BCrVBCqXAAAEAAFgAAFcBHWTBEhfBDejBCxXAABIBDFRBC0dAAASBC-BBC3DAAAKBC9FBC6hAACkBC8lAAGYAAB6AAAABDChBDBlAAGYAACMBDElAAGYAACMBDdBBDUDBDJdAAAUBDPFBDMVAABOBDOlAAGYAAGyBDThBDSlAAGYAAGyAAHuBDWlAAGYBDchBDbFBDadAAAiAAGyAAAAAAB6AABKBD6RBDpDBDiBAAAKBDkdAAASBDoXBDnlAAGoAACMAAAmBD1hBDsdAAASBDwBBDvFAACkAAAABD0XBDzlAAGoAACMAAAmBD5XBD4lAAGoAAB6AAFwBEOBBEJdBD-DAAAUBEChBEBFAAAiAAAABEIFBEHXBEGlAAGoAAB6AAFwAAAABENXBEMVAAAEAAA6AABMBEgXBERVAAAEBEVhBEUlAAGoAAGwBEfFBEeDBEddBEcbBEblAAGoAAGwAACaAAA6AAFcAABwAABKBGbDBFmFBE5BBE4hBEvjBEoXAABIBEqRAAAKBEsdAAAiBEulAAGYAAGyBExRAAAKBEzdAAAiBE3XBE2VAAAEAAA6AABMAAAWBFZXBE8jAABIBFObBE_VAAAEBFHdBFGhBFDRAABmBFFlAAHkAAGwAAAWBFNRBFMhBFLlAAHkAACMAAAWAAA6BFYRBFTdBFShAABmAAAWBFXhBFWlAAHkAACMAAAWAACaBFlRBFedBFdhAABmAAAWBFkjBFjhBFilAAGYAACMAAAWAAAmAABKBGEBBFxjBFudBFrXAABIBFtlAAGYAADMBFwlAAGYAADMBGDXBGChBF1RAAAKBF9bBF4VAAAEBF8dBF7lAAGeAADMAAA6BGBdBGAlAAGeAADMAAEAAAAWAAEMBGSRBGRdBGKjBGJlAAGYAADMBGQhBGPXBGOlAAGyAADMAAEMAAAWAACgBGaXBGVVAAAEBGZlBGYjAABIAAHmAADMAABKBHVFBHABBG_hBGsjBGnRBGiXAABIBGkVAABwBGmlAAGYAACQBGpXAABIBGrdAAAiAAHYBGudAAAiBG4RBGzVBGyXAAAEAACmBG3XBG2lAAHWAACQAACmBG-XBG9bBG8VAAAEAAA6AACUAABMAAAWBHMRBHLdBHGjBHFlAAGYAACQBHKXBHJlAAGyAACQAACmAAAUBHUXBHPVAAAEBHTlBHSjAABIAACuAACQAABKAAAABJUXBI9hBIYFBHtBBHmRBHdjAABIBHfVAAAEBHjDBHifAABSAABOBHllAAHWAAG2BHodAAAiBHqjAABIBHsVAAAEAAA6BINRBH6dBHxjAABIBHzVAAAEBH3DBH2fAABSAABOBH5lAAGyAAG2BIGDBIDbBH-VAAAEBIAjAABIBICfAABSAABOBIFfAABSAADEBIMbBIJVAAAEBILjAABIAADyAAB4BIXDBIQfAABSBIWbBITVAAAEBIVjAABIAABOAACaAAAKBIsRBIbjAABIBIdVAAAEBIrDBIqfBIjBBIilAAHMAAHOBIpdBIobBInlAAGyAAHOAAC4AAFEAABOAAAABI8BBI7bBIwVAAAEBI6lBIzjAABIBI5dBI4fBI3DAAAUAAAAAABOAAA6AAHOAAC4AAAMBJDFBJAVAAAEBJCjAABIAAFWBJJRBJGjAABIBJIVAAAEAAFWBJTBBJSDBJRdBJOVAAAEBJQfAAAUAAAWAABoAAAAAAAMBKAFBJ_DBJwhBJlBBJafAABSBJkjBJhRBJeVAABwBJglAAGYAAGoBJjdAAAiAAASAABQBJvRBJofAABSBJudBJtjBJslAAGYAAGoAABQAAGsAABKBJ2BBJ1jBJ0lAAGYAAHwAAFaBJ-RBJ9jBJ8dBJ7lAAGYAAHwAAH4AAFaAABKAAAgAAH6BdBLBUITBPJDBLgfBKfFBKIXAADwBKSRBKLBAAAKBKNHAABkBKPdAAASBKRlAAGOAACMBKUHAABkBKeBBKXdAAAUBKdjBKahAABSBKclAAGOAAGyAABMAABKBK3HBKqBBKjRAAAKBKldAAAUBKnXAAAgBKplAACQAAGyBKshAAFuBKwRBKvdAAASAAAiBKyXAAAgBK2jBK1lAACQAAHWAACIBLLhBK6XAAGiBLEBBK9RAAAKBK_dAAAUBLDjBLClAACeAAGyAABMBLKRBLHdAAASBLJlAACeAACMAABKBLXBBLORAAAKBLQdAAAUBLWXBLTjAABQBLVlAAGoAACAAAHuBLbRBLadAAASAAAiBLfXBLelAAGoAACAAABKBMaFBLjXAADwBL_RBLydBLnBAAAKBLphAABmBLrlAAEWBLxjBLuHAABkBLwVAAA6AAIOAAECBL0HAABkBL2BAAAKBL-jBL9VBL6hAADgBL8lAAIuAACMAAIoAAAmBMNdBMCHAABkBMMBBMFhAAAiBMLjBMIVAADyBMKlAACcAAIOAAECAABKBMPHAABkBMZjBMYBBMXVBMUhAADgBMWlAAIuAAGyAABqAABKAABMBNkhBNDdBMqBBMfHAAAcBMpjBMiXAAAeBMkRAAAKBMmVAADyBMolAACeAAIOAAECBM0RBMtXAAGuBMzjBMwlAACeBMyVAAA6AAIOAAECBM-HBM9jBM4VAAIaBM6XAAAeBM8lAACeAAIOAAECBNCXBNBjAAAeAAECAABKBNVRBNQHBNHBAAAKBNPjBNKVAAIaBNMXAAAeBNOlAACeAAIOAAECBNSBAAAKBNUlAACeAACMBNjjBNaHBNZVAAIaAABqBNclAACeBNiBBNhVBNgXAAAeAAGyAABqAACMAAECBOOHBN7BBNoRAAAKBNydBNxjBNsXAAAgBNuVAADyBNwlAACMAAIOAAECBN6jBN5VBN2XAAAgBN4lAAG2AAGyAABqAAECBOFRBOEdBODjBOAlAACYBOCVAAA6AAIOAAECAAAiBONVBOMjBOJXAAAgBOLlAAG2AAHWAAECAAD8BOqBBOpjBOYdBOTRAAAKBOVVAADyBOXXAAD6AAIsBOaRAAAKBOoVBOnXBOmZBOlbBOklBOjnBOipAAAsAAB-AABaAACAAADIAABuAAHuAABqAAECBO2RBO1dBO0jBOzlBOwXAABMBOyVAAA6AAIsAACAAAECAAAiBPIVBPHdBPGXBPFZBPEbBPDjBPClBPBnBPApAAAsAAB-AABaAACAAAECAACaAAD-AABKAAAiAAD8BRrfBQGhBPNXAAGiBPpBBPaHBPRRAAE4BPTdAAAcBPZjBPWFAABkBPYlAACeAAGyAABMBPkRBPdFAACkBPjjBPgdAAASBPiVAABOAAE0AAE2BPojBPnVAABOAAE0AAE2BP9HBP2RBPtdAAASBPvFAABkBP1jBPyVAABOBP0lAACeAAIcAAFABP8jBP5FAABkBP7VAABOAABWAAFCBQFRBQAdAAASBQEjBQDVAABOAAE0AAAmAABKBRCFBQtBBQURBQLXAACEBQNHAABkBQPdAAASBQTVBQSjAABOAAE2AAE0BQedBQXHAABkBQZXAAGmBQdjBQcVAABOAAE0AAE2BQmjBQhXAABQBQjHAABkBQlVAABOAAE0BQsXBQplAAGoBQrHAABkAAGqAABMBQvHAABkBQ5RBQydAAASBQ4jBQ1VAABOBQ3XAABQAAE0AAFABRBXBQ8jAABQBRAdBQ_lAAGoAAGqAAFAAABKBRqjBRVRBRGdAAASBRUBBRPHBRKXAABKBRMVAABOBROlAADYAAImBRRVAABOBRTXAABQAAE0AAAiBRnBBRiHBRfdBRaXAAAmBRcVAABOBRelAACMAAImBRhVAABOAAIkBRkXAABQBRmVAABOAAE0BRpVAABOAABWAAGIBTBBBSGHBRvFAABkBSFhBRydAAAcBR8RBR1XAABKBR3lAACeBR7VBR6jAAIKAAECAAIOBSEjBR_lAACeBSDVBSCXAAAeAAGyAABqAAECAABSBSghBSfjBSYRBSPFBSMXAAAeBSOVAABwAAE0BSVdBSSXAAAeBSUlAACeAACQBSXlAACeAACQBScdBSblAACeAACQBSeXAAAeAAHYAAECBTAFBS_jBSsRBSlXAACEBSrlBSodAACcBSqVAAH2AAE0AACQBSwdBSvlAACcAACQBS-VBS9XBS8ZBS7bBS6lBS5nBS4pAAAsAACOAABaAACQAACUAABuAAHYAABqAAECAABSBThRBTgdBTThBTSjBTHXAAAeBTPHBTKFAABkBTMlAACeBTOVAAA6AAIOBTRlAACeAACQAAECBTfjBTeFBTXHAABkBTdlBTaXAABMBTcVAAA6AAE0AACQAABSAAECAAAUBUHjBUGVBTxHBTuhBTnFAABkBTtdBTqXAAAeBTslAACeAAHMAAAUBTwFAABkAABSBUFdBT2hBT1XAAAeAABKBUEFBUDXBUCZBUBbBUAlBT_nBT-pAAAsAACOAABaAACQAACaAABUAABKAABSAAAUAABWAAECBYyRBWnXBVIBBUNFAACEBUPHAABKBUdhBUafBUTDAAG6BUVdAAGuBUXlAACeBUZjAAAeAAGqBUcjAAAeAAECBU1DBUkfBUhjAACyBUjlAAHMAACABU0jBUndAABMBUzVBUyZBUxbBUwlBUvnBUupAAAsAAB-AABaAACAAADOAAA2AAAyAAECBVHjBVGlBU5dAABMBVFfBVEVBVDZBVCbBVBnBVApAAAsAAB-AAB8AAB4AAA2AAAyAABSAACAAAGIBVedBVLhAAGuBVNjAABMBVdfBVWDBVRFAAHqBVTHAAHYBVVlAAGyAACABVcFBVZHAABkBVblAAGyAAGqAAGIAAECBWODBVvfBVmHBVjFAABkBVlhAAFuAAAiBVqFBVplAAGOAACMBVuhBVtlAACeAACMAAAiBV5HBV0hBVzjAAAeAAECBV4VBV3FAABkAAAiAAAyBV9hBV8jAAAeAAECBWNFBWMVBWLbBWKZBWJjBWIlBWHnBWGpAAAsAACKAABaAACMAAECAAA2AADEAAAyAAAiBWmjBWRhAAAeBWVHBWUFAABkAAAiBWlfBWklBWjFBWiVBWhZBWgbBWfnBWepAAAsAACKAAA8AAB4AAA2AAAyAAAiAACMAAAUAAFABYxjBX4HBXHBBWyhBWtFAABkBWvdAAAcBWxVAAIKAAAyBW0FAABkBXADBW5fBW4VAACuAAAyBW_lBW8dAACMBW-VAAGwAAAyAAGoBXGlBXDdAACMBXFVAAGwAAAyAAHkBXjdBXUhBXLFAABkBXRfBXODAAFuBXQVAAA6AAAyBXTlAACeAAGoBXgfBXbDBXYFAABkBXaVAAA6AAAyBXdFAABkBXfVAAA6AAAyBXiVAAA6AAAyBXxDBXqfBXnFAABkBXphAAFuAAAiBXwlBXthAACeBXvFAABkAAAiAAGoBX3lBX0hAACeBX2FAABkAAAiAAGeBYwDBYZfBYCBBX_FBX-VAACuAAAyBYBVAACuAAAyBYQdBYJFBYGhAABSBYIVAAA6AAAyBYNhBYMVAAA6AAAyBYPVAAA6AAAyBYUFBYTlAAGOAACMBYYhBYXlAACeAACMAAAiBYjdBYehBYdlAACeAAGoBYiFBYhVAAA6AAAyAAHsBYvBBYohBYnlAACeAAGoBYuFBYtVBYslAAH2AAGoAAAyAAHsAAGsAAAgAAEkBbodBaRBBZOHBY3FAABkBY5hAAAcBZFDBY8fAAAUBZEjBY_lAACMBZDVBZCXAAAmAAGoAAAyAAECBZNjBZIlAACMBZMVBZLXAAAmAAHkAAAyAAGIBZwDBZRfAAAUBZvjBZYFBZVlAACcBZXXAACSAAGoBZghBZblAACeBZfVBZeXAAAeAAGoAAAyBZuVBZtXBZsZBZrbBZqlBZpnBZopAAAsAAB-AABaAACAAADOAAA2AAHsAAAyAAECBaQXBZ3FBZ0lAACcBZ2jAACSAAGqBZ_hBZ6lAACeBZ-fBZ9jAAAeAAGqAACQBaPfBaOjBaNVBaMZBaLbBaKlBaJnBaIpAAAsAAB-AAB8AACAAAB4AAA2AAAyAAGIAABSAAAgBbnDBbCfBahHBaWFAABkBaYhAAFuBagjBafVBacXAACmBaelAACQAAHWAAAyAAHoBapFBaoXBallAAGOBanjAADCAAG8AABKBaxhBawXBatlAACeBavjAAAeAAG8AABKBbBjBbAVBa_XBa-ZBa9bBa8lBa7nBa6pAAAsAAB-AADeAACAAACaAAA2AABKAAAyAAHoBbShBbPHBbOjBbHFAABkBbJlAACeBbNVBbMXAAAeAAGoAAAyAAECBbRlAACeAADYBbmFBbVHAABkBbljBbkVBbjXBbiZBbhbBbglBbfnBbepAAAsAADWAABaAADYAACaAAA2AABKAAAyAAECAACkAAAKBdAjBc_fBcaDBb3HBbuFAABkBbwhAAFuBb2BBbzXAACmBb1lAACQAAGyAAAiBb_FBb6XAADCBb-BBb9lAAGOAAGyAABKBcJhBcGBBcDXAAAeBcFlAACeAAGyBcIXAAAeAABKBcZBBcYXBcXVBcWZBcVbBcUlBcTnBcSpAAAsAAB-AAA0AACAAADIAAA2AAAyAAHuAAAiBcoHBclhBckBBcfFAABkBchXAAAeBcjlAACeAAGyAAAKBcnFAABkAABmBc-BBcthBcsXAAAeAAAgBc9FBc8VBc7XBc6ZBc5bBc4lBc3nBc2pAAAsAACWAAA0AACYAAB4AAA2AAAgAAAyAABmAAAKAAASAAG0BlNTBhMfBfZDBeIHBdbBBdIRAAAKBdKdAAAUBdUhBdNXAAAgBdTjBdQFAABSBdSlAACQAAGyAABMBdajBdXXAAAgBdZVAABOAAEOAAAoBdxhBdeFAABSBdqRBdhdAAASBdjXAAAgBdllAACQBdpVBdojAABOAADUAAIMBdsXAAAgBdwjBdvVAABOAACoAACsBd9RBd0dAAASBd8jBd3XAAAgBd5VAABOBd7lAACQAAGUAAAoBeHjBeAXAAAgBeCVAABOBeGFBeFlAACQAAGUAACoAAAoBemBBeZjBeMRAAAKBeOdAAAUBeWhBeRFAABSBeTXAABQBeVVAABOAAACBeYVAABOAAEOBelhBecFAABSBeeRAAAKBegdAAAUBekXBejlAAGoAAHEAABGAAAoBe-FBephAABSBexdBesRAAASBewXBevjAABQAAAoAABKBe5RBe4jBe1VAABOBe3XAABQAAAkAAAoBe9XBe8jAABQAAAoAABKBfKRBfBdAAASBfJjBfEVAABOBfIhBfHXAABQAAACAAAiAADUBfYXBfThBfOjAABQBfSdBfRlAAGoAAHEAADUBfXVBfWjAABOAAAoAACoAABKBgdhBgcFBf5HBfoBBffRAACkBfhdAAAiBfjXAAHsBfnjBfmlAACAAAGyAABMBfqXAAHsBf0RBftdAAASBfzjBfwVAABOBfylAACAAAIcAAFABf4jBf3VAABOAABWAAFCBgJBBf8RAACkBgCjBf_XAABQBgBVAABOAAE0BgEdAAAiBgIXBgHlAAGoAAGqAABMBgTRBgMdAAASBgSjBgPVAABOBgRXAABQAAE0AAFABgbXBgWjAABQBgadBgZlAAGoAAGqAAFAAABKAAAABhLjBg2dBghRAAASBgzBBgsHBglXAAAmBgrFBgoVAABOBgqlAACMAAGUAAAABgyFBgvVAABOBgxXAABQAAE0AAAABg1VAABOAABWBhKBBhDHBhARBg7XAABKBg9VAABOBg_lAADYAAGUBhCVAABOAAEOBhJFBhGVAABOBhIXAABQAAE0AAAAAAA-AAAoBjgDBjfhBh6FBh5jBhkRBhTBAAAKBhdHBhWdAABmBhYXAAAgBhaVAADgBhclAACAAAIOBhfdAABmBhhVAADgBhjXAADkAAIoBhwHBhnXAAAgBhpVAADgBhvdBhsBAAAiBhulAACAAAIOAABqBh2BBhzdAAAiBh1VAADgAABqBh4XAADkAABKAAECBimHBiRBBh-RAAAKBiIdBiHjBiCXAAAgBiEVAADyBiGlAACMAAIOAAECBiQjBiPVBiMXAAAgBiOlAAG2AAGyAABqAAECBibRBiadBiZjBiWlAACYBiYVAAA6AAIOAAECAACgBilVBikdBifXAAAgBijjBiilAAG2AAIUAACsAACgAACoBjABBi_jBiudBirVAADyBitXAAD6AAACBiwRAAAKBi-VBi9XBi8ZBi7bBi6lBi5nBi4pAAAsAADKAABaAADMAAEAAABuAAIqAABqAAECBjMRBjLdBjKjBjFVAAA6BjJlBjIXAABMAAACAADMAAECAACgBjedBjdVBjcXBjbjBjaZBjZbBjYlBjXnBjWpAAAsAADKAABaAADMAACaAACqAAECAABKAACoAACgAAAWBlMFBlLhBkSHBj7BBjwRBjvjBjoXAAAqBjqVAABwBjsdAAAiBjulAACAAAIOAAECBjydAAAiBj6jBj5VBj2XAAAqBj4lAACAAAGyAABqAAECBkHRBkGdBkFjBkAXAAAqBkCVAAA6BkElAACAAAIOAAECAAAUBkRjBkQVBkPdBkMXAAAqBkOlAACAAAHMAAAUAABWAAECBksBBkrjBkaRBkXVAABwBkZXAACIAAE0BkcdAAAiBkqVBkpXBkoZBknbBkmlBklnBkkpAAAsAACOAABaAACQAACUAABuAAHYAABqAAECBk4RBk3dBk2jBk1lBkyXAABMBk0VAAA6AAE0AACQAAECAAAUBlKdBlJXBlIVBlHjBlGZBlFbBlElBlDnBlCpAAAsAACOAABaAACQAACaAABUAAECAABWAABKAAAUAAAWAAAABqxhBoMFBmZHBl6RBlZBBlUXAABKBlYjBlXVAABwAAAyAAEkBlxjBlgdBldXAAAqBlfVAAA6AAAyBlqDBljfAABSBlpVBlmXAAAqBlolAACAAAGoAAAyBlslAACABlwVBlvXAAAqAAGeAAAyBl5fBl0DAABSBl4dBl3XAAHuAAEkAAFAAAECBmKdBl9BAAAiBmJDBmAfAABSBmIjBmHVBmEXAAAqBmGlAACAAAGoAAAyAAECAAAKBmYjBmXfBmODAABSBmWBBmVVBmSXAAAqBmUlAACAAAGyAAAyAAAKAAASAAG0BnLDBmcfAABSBm2RBm1jBmiBBmhVAABwAAAyBmmdBmlVAAA6AAAyBm0VBmzXBmyZBmxbBmwlBmvnBmupAAAsAACKAABaAACMAADEAAA2AAGsAAAyAAECBnKdBm5BAAAiBnJjBnIVBnHXBnGZBnFbBnElBnDnBnCpAAAsAADWAABaAADYAACaAAA2AABKAAAyAAECAAASBntBBnkjBnRRBnQVAABwAAAyBnTdAAAiBnjfBniVBnhXBngZBnfbBnelBndnBncpAAAsAACWAAA0AACYAAB4AAA2AAAgAAAyAAASBnsXBnrlBnoRAAHWBnqdAAAiAAG0AAGqAAAgBoLRBn4dBnzjBnyVAAA6AAAyBn3XBn2lAAGyAAGqAAAgBoKjBoJfBoIVBoHXBoGZBoFbBoElBoDnBoCpAAAsAACKAAA8AACMAAB4AAA2AAAgAAAyAAAUAAFAAAAKBqwDBptfBo2HBojBBoaRBoTXAABKBoZVBoWlAACQBoYjAACuAAEkAAAyBocdAAAUBoijBofXAACmBohlAACQAAGyAAG0Bo1RBosdBonXAAHYBorjBoqVAAA6AAAyAAEkBo0jBovlAACQBozVBoyXAACmAAH8AAAyAADUAAAMBpSBBpRVBpARBo7jAACuBo_XBo-lAAHIAAHEAABGBpCdAAAUBpQjBpPXBpOZBpNbBpMlBpLnBpKpAAAsAAC6AAA0AAC8AAC4AAA2AAH6AAG0AAAyBpsRBpbdBpaXBpXjAABMBpZlAAGyAAHEAAH6BprjBpqVBppXBpoZBpnbBpmlBplnBpkpAAAsAACKAADAAACMAAC4AAA2AAH6AAAyAADUAAAMBqnBBqEHBqDjBp6RBpzXAABKBp5lBp2dAACMBp4VAAGwAAAyAAGoBqCdBp9lAACMBqBVBqAXAAAmAAGoAAAyAAASAAECBqmXBqlVBqWRBqVjBqKdAAA6BqUZBqTbBqSlBqRnBqQpAAAsAADKAABaAADMAAC4AAA2AAECBqkdBqjjBqiZBqhbBqglBqfnBqepAAAsAADKAABaAADMAAC4AAA2AAECAAASAAAyAAH6BqvRBqudBqtjBqsVAAA6AAAyAAECAACgAAAMAAAABsfFBsejBsdVBrmRBq3dAAA6BrPBBrOfBq7DAACuBrBHBq-XAAAQBrAlAAGwAAHwBrNXBrMZBrLbBrKlBrJnBrIpAAAsAAB0AAB2AAB6AAB4AAA2AAAgAAAWBrlDBrkfBrXHBrUXAACmBrWlAACQAAHwBrjXBriZBrhbBrglBrfnBrepAAAsAACKAAB2AACMAADGAAA2AAH4AAAWAAA-BscdBr5HBr4fBrxBBrsDAAAUBruXAAAmBrwlAACMAAHwBr3DBr0XAACmBr2lAACQAAHwAAAKAAAWBsLBBsKfBr9DAAAUBsJXBsIZBsHbBsGlBsFnBsEpAAAsAAB0AAB2AAB6AAB4AAA2AAAgAAAWBsbDBsafBsZXBsYZBsXbBsWlBsVnBsUpAAAsAADaAAB2AADcAACaAAA2AABKAAAWAAAKAABoAAAyAAAoBtNDBtMfBs5HBsuBBsrRBsqjBsnXAABKBspVAACuAAAyAAAoBstdAAAUAABoBs4RBs3jBs2dBszXAABMBs1VAAA6AAAyAAAiAAAoAAAMBtDBBtCjBtBVBs-RAACuBtAdAAAUAABoAAAyAAAoBtLRBtKjBtJdBtIVAAA6AAAyAAAiAAAoAAAMAAAWAAAAC0iJCQdNB9eLB1TTBvwhBuDFBtWDAAAABtYfAAAWBtsHBtjBBtcRAAAMBtejAAAoBtgdAAAiBtiVAAAyAAA6BtljAAAoBtnVAAAyBtrRBtqdAABoAAAUAACuBt4BBtvRAAAMBtxjAAAoBtzdAAAiBt3XBt2VAAAyAAA6AABMBt8RBt7dAABoAAAUBt-jAAAoBuCXBuBVAAAyAACuAABKBuFjAAAoBuHVAAAyBu_RBuKdAABoBuuHBudBBuODAAAKBuQfAAAWBuSXAABKBuUZAAA2BuWbAACaBuYlAADcBuanAAB2BucpAADaAAAsBuffAAAWButDBuiXAAAgBukZAAA2BumbAAB4BuolAAB6BuqnAAB2BuspAAB0AAAsAAAUBuwfAAAWBu4BBuzDAAAKBu3XBu2lAAHwAACQAACmBu-DBu9XBu8lAAHwAACMAAAmAAAUBvvdBvYBBvDDAAA-BvFfAAAWBvTHBvIXAAH4BvKZAAA2BvMbAADGBvOlAACMBvQnAAB2BvSpAACKAAAsBvXXBvWlAAHwAACQAACmBvafAAAWBvuDBvpHBveXAAAgBvgZAAA2BvibAAB4BvklAAB6BvmnAAB2BvopAAB0AAAsBvtXBvslAAHwAAGwAAAQAACuAAA6ByWFBvzDAAAABw3fBv-BBv3RAAAMBv5dAACgBv7jAAECBv9VAAAyAAA6BwiHBwBXAAH6BwDVAAAyBwTRBwGdAAASBwIjAAECBwKZAAA2BwMbAAC4BwOlAADMBwQnAABaBwSpAADKAAAsBwVjAAECBwhdBwYZAAA2BwabAAC4BwclAADMBwenAABaBwgpAADKAAAsAAA6BwkjAAECBwuRBwndAAASBwtlBwqVAAAyBwsXAAGoAAAmAACMBw2XBwxlAAGoBw1dBw0VAAAyAAGwAACMAABKBxvHBxUBBw7RAAAMBxNdBw-jAADUBxAVAAAyBxCXAAH6BxEZAAA2BxGbAAC4BxIlAACMBxKnAADABxMpAACKAAAsBxPXAAH6BxTjBxSlAAHEAAGyAABMBxWVAAAyBxoRBxndBxajAAG0BxcXAAH6BxeZAAA2BxgbAAC4BxilAAC8BxknAAA0BxmpAAC6AAAsAAAUBxujBxrXAABGBxtlAAHEAAHIAACuByDBBxyRAAAMBx8dBx1jAADUBx7lBx4VAAAyBx6XAAH8AACmAACQByCXBx_jAAEkByBVAAAyAAA6AAHYByNRByMdByHjAAG0ByLXByKlAAGyAACQAACmAAAUByVXByQVAAAyByUlByTjAAEkAACuAACQAABKB0KHBzZDBy4BBybRAAAKByvdByejAAFABygfAAAUByiVAAAyBykXAAAgBymZAAA2ByobAAB4ByqlAACMBysnAAA8ByupAACKAAAsBy1jByyXAAAgBy0lAAGqAAGyBy3VAAAyAAA6BzCjBy7XAAAgBy9lAAGqBzBRBzAdAAG0AAAiAAHWBzWRBzVdBzGfAAASBzIVAAAyBzKXAAAgBzMZAAA2BzObAAB4BzQlAACYBzSnAAA0BzUpAACWAAAsAAAiBzYVAAAyAABwB0JfBzwRBzddAAASBzvBBzgjAAECBziVAAAyBzkXAABKBzmZAAA2BzobAACaBzqlAADYBzsnAABaBzupAADWAAAsAAAiBzyjAAECB0GBB0DdBz2VAAAyBz4XAAGsBz6ZAAA2Bz8bAADEBz-lAACMB0AnAABaB0CpAACKAAAsB0FVAAAyAAA6B0IVAAAyAABwAABSB0qRB0bdB0OjAAG0B0QfAAASB0aDB0TBAAAKB0VVAAAyB0ZXB0YlAAGyAACAAAAqAABSB0pBB0eDAAAKB0ofB0hjAAECB0jVAAAyB0nXB0mlAAGoAACAAAAqAABSAAAiB1MBB01jB0ufAAECB00DB0xdAAFAB0zXAAEkAAHuAABSB1HdB0-DB09lB06VAAAyB08XAAGeAAAqAACAB1GfB1BVAAAyB1FXB1ElAAGoAACAAAAqAABSB1LXB1KVAAAyAAA6AAAqB1SXB1PjAAEkB1RVAAAyAABwAABKB5VfB3CDB1XFAAAAB1ZhAAAWB2THB16BB1vRB1edAAAUB1gXAABKB1iVAABWB1kjAAECB1mZAABUB1obAACaB1qlAACQB1snAABaB1upAACOAAAsB1xdAAAUB1zjAAECB11lAACQB15XB14VAAE0AAA6AABMB18jAAECB2ORB2NdB2AVAABqB2CXAAHYB2EZAABuB2GbAACUB2IlAACQB2KnAABaB2MpAACOAAAsAAAiB2SVB2RXAAE0AACIAABwB2rBB2gRB2XjAAECB2ZVAABWB2bdAAAUB2fXB2elAAHMAACAAAAqB2idAAAUB2kjAAECB2qXB2pVB2olAAIOAACAAAA6AAAqB23RB22dB2vjAAECB2xVAABqB21XB20lAAGyAACAAAAqAAAiB25jAAECB3BXB3AVB2_dB2-lAAIOAACAAAAiAABwAAAqB3EhAAAWB4qFB3_HB3mBB3bRB3KdAACgB3MVAACoB3OXAABKB3QjAAECB3SZAACqB3UbAACaB3WlAADMB3YnAABaB3apAADKAAAsB3ddAACgB3fjAAECB3lVB3ilAADMB3kXAAACAABMAAA6B3ojAAECB36dB35RB3sVAABqB3uXAAIqB3wZAABuB3ybAAEAB30lAADMB32nAABaB34pAADKAAAsAAAKB3-VB39XAAACAAD6AADyB4VBB4MRB4DVAACoB4FdAACgB4LXB4IjAACsB4KlAAIUAAG2AAAgB4OdAACgB4QjAAECB4UlB4TVAAIOAAA6AACYB4pRB4gdB4ZjAAECB4bVAABqB4fXB4elAAGyAAG2AAAgB4ijAAECB4oXB4nVB4mlAAIOAACMAADyAAAgAAAKB4sjAAECB5CRB43HB4yBB4xXAABKAADkB42dB41VAABqAADgAAAiB5BXB5AVB47dAABqB4_BB4-lAAIOAACAAAAiAADgAAAgB5UBB5LHB5KdB5JVB5IXAAIoAADkAADgAABmB5TdB5SXB5RVB5QlAAIOAACAAADgAAAgAABmAAAKB7JDB6GhB5ZjAAAoB5vdB5cBAAA-B5kHB5fFAAAAB5jVB5iXAAE0AABQAABOB5oRB5nVAAEOAABOB5uXB5tVB5slAAGUAADYAABOAABKB6FRB50BB5zVAABWAABOB58HB53FAAAAB57VB56XAAE0AABQAABOB6EXB5_FAAAAB6DVB6ClAAGUAACMAABOAAAmAAASB6IFAAAAB6sHB6dBB6URB6NXAABKB6TjB6QdAAFAB6SlAAGqAAGoAABQB6cdB6XjAAFAB6bVB6aXAAE0AABQAABOAAASB6rRB6mjB6ldB6iXAABMB6klAAGqAAGoAAAiB6qXB6pVAAE0AABOAABQAACkB6-BB69XB60RB6xjAAFCB6zVAABWAABOB68dB63jAAFAB67VB66lAAIcAACAAABOAAASAAHsB7IRB7HdB7GXB7DjAABMB7FlAAGyAACAAAHsAAAiAACkB8bHB7-BB7nFB7cRB7PXAABKB7VhB7SVAACoB7UjAAAoAABOB7bjB7YdAADUB7alAAHEAAGoAABQB7mdB7fjAADUB7lVB7ihAAAiB7kXAAACAABQAABOAAASB79hB72dB7vRB7sXAABKB7ujAAAoAABQB7xjAAAoB71VB70XAAAkAABQAABOB78RB75XAABKB77jAAAoAABQAAASAABSB8MjB8BhAAAoB8LFB8KRB8JdB8GXAABGB8IlAAHEAAGoAAAUAAAKAABSB8aRB8ZdB8ShB8RVAAEOAABOB8YFB8XXB8WVAAACAABOAABQAABSAAAUAAAKB9JBB80hB8pRB8gjAAAoB8oXB8nVB8kFAACoB8mlAAGUAACQAABOAAAgB8zdB8sjAAAoB8yXB8xVB8wlAAGUAACQAABOAAAgAAASB9IFB89RB88XB85jAACsB87VAACoAABOAAAgB9HdB9GXB9FlB9CVAAIMB9EjAADUAABOAACQAAAgAAASAABSB9dRB9cdB9ThB9OjAAAoB9SXB9RVAAEOAABOAAAgB9bXB9WjAABMB9aFB9ZlAAGyAACQAABSAAAgAAAUAAAKCGYTCBvRB-6dB9jjAAG0B9lfAAASB-LDB9-HB9pBAAAKB97hB9sFAABmB9uVAAAyB9wXAAAgB9yZAAA2B90bAAB4B92lAACYB94nAAA0B96pAACWAAAsB99XAAAgAAAeB-ChB-BFAABmAABkB-EBAAAKB-KFB-JXB-IlAAGyAACeAAAeAABkB-vHB-oFB-fhB-QBAAAiB-SXAAHuB-UVAAAyB-WZAAA2B-YbAADIB-alAACAB-cnAAA0B-epAAB-AAAsB-jBB-iXAABKAAAeB-nXB-mlAAGyAACeAAAeB-uXB-rBAABKB-tlAAGyAAGOAADCB-5FB-4hB-zBAAAiB-3XB-2lAAGyAACQAACmAAFuAABkCASBB-9DAAAKB_jfB_UhB_BFAACkB_THB_EjAAECB_GVAAAyB_IXAABKB_KZAAA2B_MbAACaB_OlAADYB_QnAABaB_SpAADWAAAsAABkB_YHB_XlAADYAACeB_ajAAECB_iFB_hlB_eVAAAyB_gXAAGoAAAeAACeAABkCAFHB_-FB_3hB_ojAAHoB_qVAAAyB_sXAABKB_uZAAA2B_wbAACaB_ylAACAB_0nAADeB_2pAAB-AAAsB_5XAABKB_9lB_8jAAG8AAAeAACeCAAXAABKCAElCADjAAG8AADCAAGOCARFCAQhCAJjAAHoCALVAAAyCAPXCAOlAAHWAACQAACmAAFuAABkCBWHCA1DCAWXAAAgCAwFCAphCAafAABSCAcjAAGICAeVAAAyCAgZAAA2CAibAAB4CAklAACACAmnAAB8CAopAAB-AAAsCAvlCAsfAACQCAujAAGqAAAeAACeCA0lCAzjAAGqAACSAACcCBVfCA4jAAECCBQFCBJhCA8VAAAyCA-XAAHsCBAZAAA2CBCbAADOCBElAACACBGnAABaCBIpAAB-AAAsCBPlCBMVAAAyCBOXAAGoAAAeAACeCBUlCBTXAAGoAACSAACcAAAUCBuFCBthCBiDCBbjAAGICBhlCBeVAAAyCBgXAAHkAAAmAACMCBsfCBljAAECCBrlCBoVAAAyCBqXAAGoAAAmAACMAAAUAAAcAABkCD7XCByjAAEkCCsHCB1DAAAgCCNfCCEdCB5BAAGsCCBhCB8FAAHsCB-VAAAyCCAlAAGoAAH2CCDlAAGoAACeCCKhCCHFAAHsCCJVAAAyAAA6CCMlAAGoAACeCClBCCYdCCVFCCShAAAiCCUlAACMAACeCCXlAACMAAGOCCgFCCdhCCcVAAAyAAA6CCfVAAAyAAA6CCkhCCjVAAAyAAA6AABSCCpFCCoVAAAyAACuCCrVAAAyAACuCDeBCDDdCC2DCCxlAAGeCC1hCC0FAAAiAABkAACeCC-fCC5lAAGoCC9hCC8FAAAiAABkAACeCDCFCDBhAAAiAAFuAABkCDThCDIfCDHVAAAyAAA6CDODCDNFCDMVAAAyAAA6AABkCDSFCDRVAAAyAAA6AABkCDdFCDYfCDXlAAGoAACeCDcDCDbVAAAyAAA6AAFuAABkCD0hCDzFCDoDCDjlAAHkCDndCDmVAAAyAAGwAACMCDwfCDrlAAGoCDvdCDuVAAAyAAGwAACMCDyVAAAyAACuAABkCD6FCD5dCD4VAAAyAAIKAAAcAABkCFbBCFGdCEXDCEAjAAFACEWhCETHCEEfAAAUCEGlAACMCEIFAAAiCEKVAAAyCEMZAAA2CEObAAB4CEQnAAA8CESpAACKAAAsCEVFAAAiAABkAAAeCE3fCEuHCErhCEcFAAAiCEeVAAAyCEgbAADECEiZAAA2CEkjAAECCEmlAACMCEonAABaCEqpAACKAAAsCEtjAAECAAAeCE0hCExVAAAyCEzFAAAiAABkCE2jAAECAAAeCFBHCE-FCE7hAAAiCE9lAACMAACeCFAlAACMAAGOCFFFCFEhAAAiAAFuAABkCFahCFZjCFKfAAECCFSDCFNFAAGICFRHCFQlAAGqAAGyAABkCFYFCFXHCFWlAACAAAGyAAHYAAHqAABMAAGuCGXFCGWHCGJhCFyDCFhjAAGICFjlAACACFxdCFmfAABSCFoVAAAyCFqZAAA2CFsbAAB4CFunAAB8CFwpAAB-AAAsAABMCGEfCF1jAAECCGDdCF4VAAAyCF6ZAAA2CF8bAADOCF-lAACACGAnAABaCGCpAAB-AAAsAABMCGIjCGHlAACAAAHMAACyCGNfCGMjAAECAAAeCGVDCGUdCGTlCGSjAAGqAAAeAACeAAGuAAG6AABKAACECLYDCI3fCHiBCHDRCGejAAECCGgVAABWCG2HCGjdAAAUCGzhCGmFAABSCGoXAABKCGqZAABUCGsbAACaCGulAACQCGwnAABaCGypAACOAAAsCG1XAABKAAAeCG6hCG5FAABSAABkCHCFCG9dAAAUCHBXCHAlAAHMAACeAAAeAABkCHFdAAAUCHThCHIjAAECCHKFAABSCHSHCHNlAACQCHRXCHQVAAE0AAA6AABMAABkCHVjAAECCHhXCHaHCHZlAACQAACeCHgFCHflCHeVAAIOAAA6AACeAABkAAAeCIeHCIFhCHmFAABSCHojAAECCH8RCH5dCHsVAABqCHuXAAHYCHwZAABuCHybAACUCH0lAACQCH2nAABaCH4pAACOAAAsCH7lAACQAACcCIEXCH_lAACQCIDdCICVAAE0AAH2AACcAACECIHjAAECCIPRCIMdCILXAAHYAAAeCIOlAACQAACeCIZFCIUdCITlAACQAACeCIYXCIXlAACQAACeAAAeCIdXCIcVAAE0AABwAAAeCI2FCIhhAABSCI1dCIsRCIljAAECCIrlCIoVAABqCIqXAAGyAAAeAACeCI0XCIzlCIwVAAIOCIyjAAECAAIKAACeAABKAAAcAABkCKdhCJiFCI7jAAGICJRRCJABCI_VAABWAABOCJGHCJFXCJEVAAE0AABOAABQCJKdCJJVAAIkAABOCJQXCJPVCJOlAAImAACMAABOAAAmCJhdCJUBAAAiCJaHCJZVCJYXAAE0AABQAABOCJgXCJfVCJelAAImAADYAABOAABKAAASCJ4BCJ3HCJuRCJnXAABKCJtjCJqdAAFACJslAAGqAAGoAABQCJ2dCJxjAAFACJ1VCJ0XAAE0AABQAABOAAASAABkCKSRCKJdCKCjCJ9XAABMCKBlCKAHAAGqAABkAAGoCKIXCKHHCKGVAAE0AABOAABkAABQCKRHCKQXCKNjAAE2CKPVAAE0AABOAAGmAABkCKcXCKbHCKadCKXVAAE0CKZjAAE2AABOAAASAABkAACECLXXCK8BCKpHCKiRAABKCKodCKljAAAmCKnVAAE0AABOAAASCKxRCKsjAAFCCKwFCKvVAABWAABOAABkCK7dCK6FCK1jAAFACK5VCK4lAAIcAACeAABOAABkAAASCLMHCLDRCLAjAAE2CLCVAAE0AABOCLLFCLGjAAE2CLKdCLJVAAE0AABOAAASAACkCLWRCLVdCLQjAABMCLUFCLTlAAGyAACeAABkAAAcAAE4AAGiCPCfCOJFCNAhCMXHCL8BCLxRCLgVAAD8CLidAAAiCLkXAABKCLmZAAD-CLobAACaCLqjAAECCLslAACACLunAABaCLwpAAB-AAAsCLzdAAAiCL1jAAECCL3lAACACL7XCL6VAAIsAAA6AABMCL-jAAECCMQdCMPRCMCVAABqCMEXAAHuCMGZAABuCMIbAADICMKlAACACMMnAABaCMOpAAB-AAAsAAAKCMWRCMVVCMUXAAIsAAD6AADyAAAKCMrBCMiRCMbVAAD8CMdjAAECCMhXCMglAAHWAAG2AAAgCMkdAAAiCMmjAAECCMqlCMpVAAIOAAA6AACYCM_RCM2dCMvjAAECCMxVAABqCM1XCM0lAAGyAAG2AAAgCM4jAAECCM-XCM9VCM8lAAIOAACMAADyAAAgAAAKCNidCNRRCNEjAAECCNOHCNNlCNIBAACMCNKVAABqCNMXAAGyAAAeAACeCNQVAABqAAIaCNXHCNWBCNVlAACMAACeAAAKCNhBCNajAAECCNgVCNfXCNelAAIOAACeAAAeAAIaAAAKCN8BCNzRCNqHCNnXAABKCNpjAAECAAAeCNsjAAECCNyVCNxXCNwlAAIOAACeAAAeAAIaCN7XCN2jAAECCN6lCN5VAAIOAAA6AACeAAGuCOIHCN_jAAECCOHXCOGRCOFVCOElAAIOAACeAADyAAAKAAAeAAAcCPBXCOmRCOZdCOYHCOPjAABMCORBAABKCOTVAABqCOXhCOWlAAGyAAIuAADgAABkCOlHCOcBAABKCOkhCOfjAAECCOjVCOilAAIOAACcAADyAAAiAABkCO0dCOzHCOyBCOrjAAAmCOtVAAIoCOxhCOwlAACMAAIuAADgAAAKAABkCPABCO_hCO-lCO5jAAECCO9HCO8VAAIOAAA6AABkAAEWAABmAAAKAADwCQEFCPtHCPahCPPBCPMRCPJXAABKCPLlAACAAAGoCPOdAAAiAAASCPZRCPYdCPTXAAHuCPXjCPWlAACAAAGoAABQAAAUAAAKCPsXCPjBCPeRAABKCPidCPhlAACMAACeAAASCPrRCPqdCPnjAABMCPplAAGyAACeAAAUAAAKAAGiCP7BCP6hCP3RCP2XCPzjAACICP1lAAHWAACQAAAgCP5dAAAiAAASAAFuCQDRCQCdCQBXCQAlAAGyAACQAAAgAAAUAAAKCQcXCQTRCQSHCQJBAABKCQRdCQMjAABMCQQhCQPlAAGyAAGOAABSAAAUAABkCQbBCQaHCQZdCQYlAACMAAGOAAASAABkAAAKAADwChTLCX0HCTLTCROXCQjFAAH6CQlDAAAgCQ1hCQwBCQpRAABKCQrjAAFaCQtdAAH4CQvlAAHwAAGYCQyjAAFaCQ0lAAHwAAGYCRBBCQ4RAABKCRAfCQ7dAAGsCQ9jAABQCQ_lAAGoAAGYAABSCRNfCREjAABQCRIRCRHdAAASAAAiCRMVCRLlAAGoAAGYAABwAABSCRmhCRhFCRcRCRTBAAAMCRVDAAAACRXdAABoCRbVCRafAAAWAAAUAAAECRgjCRfVAAFWAAAEAABICRlVCRkjAAFWAABIAAAECSMFCR5RCRqBAAAMCRsbAAC4CR4VCRvlAAHOCR3jCRydAAA6CR0fAABOCR2DAAAAAAAUAABIAAAECSLjCSKVCR9DAAAACR_fAABOCSHBCSCdAAFECSEbAAC4CSGlAAHOAAGyCSJlAAHOAAHMAAAEAABICS4BCSZRCSQDAAAKCSYfCSTbAACaCSXVCSWjAABOAABIAAAEAABSCStdCSiDCSdbAAB4CShVCSgjAADyAABIAAAECSmbCSlfAADEAABSCSsVCSrjCSqfAABOAABSAABIAAAECS3jCS2VCSzDCSylAAG2AAGyCS1fAABOAABSAAAEAABICTARCS_dCS-jCS9VAAA6AAAEAABIAAAiCTKjCTJVCTGDCTFlAAG2AAHWCTIfAABOAABSAAAEAABICWBfCUIDCTPFAAAACTlBCTaRCTTXAABKCTZVCTWlAACQCTYjAACuAABIAAAECTcdAAAUCTijCTfXAACmCThlAACQAAGyCTklAACQAAGYCTnhAAAWCT7jCT6dCTxRCTsXAABMCTubAACUCTwVAAA6AAAECT3VCT0XAACmCT2lAACQAAHWCT5XAACmAAAEAAAiCUBRCUAXCT_dAAHYAAAiAABICUHXCUGVCUFlAACQAAGYAABwAABICU-FCUhBCUURCUNXAABKCUTVCUQlAADMCUSjAAHmAABIAAAECUWdAACgCUejCUZhAAAWCUbXAAEMCUdlAADMAAGyCUglAADMAAGYCU1jCUkXAAEMCUmhAAAWCU0RCUtbCUqdAAEACUslAADMAAGeCUzVCUwdAAA6CUylAADMAAGeAAAEAAAKCU5dCU4lAADMAAGYCU9XCU8lAADMAAGYAABICVsBCVNXCVCRAABKCVKdCVFjAAAmCVHhAAAWCVJlAACMAAGYCVMhAAAWAABmCVrjCVabCVRRAACaCVXdCVUhAAAWCVWlAACMAAHkCVZhAAAWAABmCVqVCVjdCVeRAAA6CVghAAAWCVilAACMAAHkCVlhAAAWCVpRCVolAAGwAAHkAABmAAAEAABICVuhAAAWCV4jCV3RCV2dCVzXAABMCV1VAAA6AAAEAAAiAAAKCWAXCV_RCV-dCV9lAAGyAAGYAAAiAAAKAABICXFjCWqRCWXBCWGXAABKCWWVCWThCWKFAABwCWMDAAFcCWOdAAA6CWQbAACaCWSlAAGwAAGoCWVlAAGwAAGoAAAECWddCWaXAABMCWcVAAA6AAAECWpDCWmhCWhFAAAACWjXAAFwCWllAAB6AAGoCWoFAAAAAAAiAAAUCW8DCWxhCWuXAAFwCWwlAAB6AAGoCW7dCW4BCW1XAAAmCW3lAACMAAGoCW6FAAAAAACkAAASCXEBCXDdCXAXAAAmCXClAACMAAGoAAASAAAKCXzXCXgRCXJBAABKCXTDCXSlCXNhAAB6CXPFAAAACXRdAAGyAAAiAAGYCXfdCXaFCXXhAAHuCXZlAAGyAAGYCXeVCXdlAAGyAAGYAABOAAAUCXydCXpBCXmhCXllAACMAAGYCXolAACMAAGYCXxDCXsFAAAACXwhCXvlAAB6AAGYAACkAAAKAAASAABICdIBCZ7DCYkhCYLjCX-RCX7VAAFcCX9XAAFgAAAECYGTCYBdAAA-CYDVAAFWCYFXAAFaAAAECYIdAAA-CYKfAAAWAAASCYNdAAA-CYbRCYSVCYRlAAIiAAGYCYaXCYVFAAAACYXTAAAKCYZfAAAWAABOAAAECYjXCYilCYfTAAHwCYhfAAAWAAASAAGYAABICYmFAAAACZ6jCZDRCYwfCYrdAAAUCYtVAACuCYvXAACyAAAECYyTAAAKCZCXCZBbCY2dAABMCZAVCY_ZCY-lCY9nCY8pAAAsAAB-AAE8AACAAAFiAAFkAADOAAHsCZbdCZKTCZHXAAD6CZJVAADyAAAECZMfAAAUCZabCZZXCZYVCZXZCZWlCZVnCZUpAAAsAAB-AAE8AACAAAFiAAFkAAHsAADOCZ5bCZ4XCZrTCZgfAABQCZqVCZpZCZolCZnnCZmpAAAsAAB-AAE8AACAAAFSAAFUCZ3fCZ2VCZ1ZCZ0lCZznCZypAAAsAAB-AAE8AACAAAFSAAFUAAASAAHuAADIAAH-Ca7TCaYfCZ_hAAAWCaRFCaIjCaDdAACgCaFVAABOCaHXAABQAAAECaKRAAAMCaMdAACgCaQXCaPlAAGoAAGYAABICaXjCaUXAABQCaWVAABOAAAEAAH-Ca6jCafhCacVAAFWCaeXAAFaAAAECa5FCaodCajRAAAMCalVAAFECanXAAFIAAAECaqRAAAMCa4bCa3XCa2VCa1ZCa0lCaznCaypAAAsAACOAAE-AACQAAFMAAFKAAHYAACUAABSAAIACb9fCbWFCbVVCbERCbBjAAHmCbDlAAISAAGYCbGdAACgCbUjCbTbCbSXCbRZCbQlCbPnCbOpAAAsAACWAAIYAACYAAFOAAAgAAB4AAIWAAFQCbYhAAAWCb8jCbrRCbqVCbddAAA6CbpbCboXCbnZCbmlCblnCbkpAAAsAAB-AAE8AACAAAFOAAAgAAB4AAFQCb7dCb6VCb5bCb4XCb3ZCb2lCb1nCb0pAAAsAAB-AAE8AACAAAFOAAAgAAB4AAFQAABmAAH-CdHjCckRCcjVCcSFCcDhAABwCcFdAAA6CcRbCcQXCcPZCcOlCcNnCcMpAAAsAACOAAE-AACQAAFOAAAgAAB4CcihCcVdAAA6CchbCcgXCcfZCcelCcdnCccpAAAsAACOAAE-AACQAAFOAAAgAAB4AABSAAFQCdGdCc1FCc0VCczbCcyXCcxZCcwlCcvnCcupAAAsAACOAAE-AACQAAFOAAAgAAB4AAFQCdFhCdEVCdDbCdCXCdBZCdAlCc_nCc-pAAAsAACOAAE-AACQAAFOAAAgAAB4AAFQAABSAAASAAIACfURCeRdCdwjCdfTCdOhAABoCdQfAAASCdYDCdTFAAAACdVVAAA6CdXXAABMAAAECdelCdbXAABMCddVAAA6AAAEAACQCdtDCdiFAAAACdohCdlXAABMCdnVAAA6AAAECdqXAABMCdsVAAA6AAAECdvVAAA6AAFQCd6TCdzhAABoCd5FCd2fAAASCd4DAAAAAAIAAAH-CeEDCd9FAAAACeDhCeCXCeBlAAGyAAGYAABIAAH-CeQfCePXCeIhAAAWCeOFCeNbCeMlAAGyAAGYAAB4AAH-AAAgAAIACfTjCekTCeZhCeWVAAFWCeYXAAFaAAAECejFCegfCedVAABOCefXAABQAAAECeiDAAAAAAAUAAAiCe-fCerDCeoFAAAACeqhAAAWAAAiCe9VCeuhAAAWCe8FCe7bCe6XCe5ZCe4lCe3nCe2pAAAsAACKAAC-AACMAAFOAAAgAAB4AAAiAAFQCfSDCfBFAAAACfRhCfQbCfPXCfOVCfNZCfMlCfLnCfKpAAAsAACKAAC-AACMAAF0AAF2AAGsAADEAAAiAAAUAAICCg6dCg5VCgOTCffhCfajAAFWCfeXCfdlAAGWAAGYAABICgBjCfifAABOCfyDCflFAAAACfxbCfwXCfvZCfulCftnCfspAAAsAAB-AAE8AACAAAD0AABKAACaCgAFCf_bCf-XCf9ZCf8lCf7nCf6pAAAsAACOAAE-AACQAAD0AABKAACaAABSCgNFCgMXCgFDAAAACgLfCgKbCgJlAAGoAAGYAACaAAIAAABIAAH-CgkfCgjDCgSFAAAACgUhAAAWCgijCghbCggXCgfZCgelCgdnCgcpAAAsAAB-AAE8AACAAAD0AABKAACaAAH-AAAKCg4DCgnFAAAACg3hCg2XCg1bCg0jCgzZCgylCgxnCgwpAAAsAADWAAFyAADYAAD0AAIeAACaAABKAACkAAAKAAD2ChSjChJTChAhCg_VAAFWAAD2ChIFChHVChEfAABOChGDAAAAAAAUAAD2AAAiChRfChQDChNFAAAAChPhAAAWAAAiAAAKAAASAAICCsdhCm6FCirHCh2XChxRChaBAABKChcdAAHuChmDChfTAAAgChhfAABSChjjAAAqChllAACAAAGYChojAAAqChsTChrfAAHsAAAUChwVChvlAACAAAGYAADyChzjAAAqCh1lAACAAAGYCiqjCipVCiQRCh7BAABwCh9dAAA6CiHDCiATAADgCiCfAABSCiEbAAGkCiGlAACAAAGoCiJbAAGkCiPfCiMTAABOCiOlAACAAAGeAAAUCieTCiTDAADgCiVbAAGkCiXlAACACiddCiaBAAAiCicfAABOAAHMAAGyCiglAACACiodCijBAAAiCinDCimfAABSAAGoAAAKAAGyAAAEAABICkbBCjSDCi_jCi0RCixVAABwCizXAACIAAAECi6TCi3XAADkCi5VAADgAAAECi8dAAAiCi-fAABSAAASCjHRCjCfAABSCjGXCjFlAAHWAAGYAABICjJdAAAiCjRXCjQlCjNTAAHkCjPfAABSAAASAAGYAABICj8TCjjfCjWRAACkCjcjCjZXAABQCjbVAABOAAAECjedAAAiCjiXCjhlAAGoAAGYAABICj7jCjqRCjnVAABwCjpXAACIAAAECjsdAAAiCj6bCj5XCj4VCj3ZCj2lCj1nCj0pAAAsAACOAAE-AACQAAFMAAFKAAHYAACUAAIACkGRCkBjCkAVAABwAAFQCkFXCkElAAHWAAGYAAAgCkIdAAAiCkafCkZjCkYVCkXbCkWXCkVZCkUlCkTnCkSpAAAsAACWAAIYAACYAAFOAAAgAAB4AAFQAAIWAAASCl5RClCdCkxjCkmDCkhTAABmCkjXAABMCklVAAA6AAAECkuTCkpfAAASCkrVAAA6CktXAABMAAAECkwVAAA6AAFQCk3DCk2XCk1lAAGyAAGYAABIClBfCk6TAAASClAXCk_bCk-lAAGyAAGYAAB4AAAgAAIAClcDClbjClKTClHXAADkClJVAADgAAAEClMfAABSClabClZXClYVClXZClWlClVnClUpAAAsAACKAAC-AACMAAF0AAF2AAGsAADEAAICClmTCllfClkjClhVAABOCljXAABQAAAEAAICAAAUCl4fCl3jCl2VCl1bCl0XClzZClylClxnClwpAAAsAACKAAC-AACMAAFOAAAgAAB4AAFQAAICAAAUCmXDCmWXCmDTCl-jAADkCmCdCmBlAAHkAAGYAAICCmFfAABSCmVdCmUVCmTbCmSjCmRZCmQlCmPnCmOpAAAsAADWAAFyAADYAAD0AAIeAACaAAD2AAASAABKCmlfCmkTCmjXCmcjAABQCmidCmhbCmglAAGoAAGYAACaAAICAABKAAAKCm5dCm4TCm3VCm2jCm1bCm0XCmzZCmylCmxnCmwpAAAsAACOAAE-AACQAAD0AABKAACaAAIAAAD2AAAKAAAUCpoBCoLDCoKHCnXRCnAXAABKCnKfCnDdAAAUCnJVCnGlAACQCnIjAACuAABIAAAECnMTAAAKCnWjCnPbAACaCnVVCnSdAAA6CnUlAAGwAAGoAAAEAABICntdCniXCnbTAAAgCndfAAAUCnfjAAAmCnhlAACMAAGYCnkfAAAUCnsjCnpTCnoVAADyAAAECnrlAACMAAGoAABICoBjCn2fCnxXAACmCn1VCn0lAACQAAGyAAAECoATCn5bAAB4Cn_VCn8XAAAgCn-lAAG2AAGyAAEoAAASCoJXCoETAAAgCoIfCoHlAACQAAGYAAASAABIAABkCpnHCpGTColfCoYXCoRRAABKCoTdAAGsCoVjAABQCoXlAAGoAAGYCogRCobbAACaCofVCoejAABOAABIAAAECokjCojVAABOAAAEAABICpFjCoyRCopXAABKCoxVCosdAAA6CoubAACaCowlAAGwAAGOAAAECo2dCo1lAACMAAGOCpEVCpDbCpCXCpBZCpAlCo_nCo-pAAAsAAGQAAFoAAGOAAGMAAHqAAGSAAEiAAC0CpmXCpJRAABKCpVdCpMlAACMCpUVCpTfCpSbCpRjAAAmAAGYAAEcAAGOAADmCplfCpkbCpjjCpiVCphZCpglCpfnCpepAAAsAAEYAAEaAAEWAADoAADmAAG-AAEcAAASAADwAABkCrWRCqZdCp8DCp7HCp2XCpvfAAHYCpxjAABMCpzTAAAgCp1lAAGyAAGYCp6jCp5VAAA6AAAEAABIAABkCqMjCqJTCqAfAAASCqCVAAA6CqIHCqHlCqGXAABMAAAEAAGOAABkCqLVAAA6AADmCqYfCqPTAAASCqXXCqWHCqVbCqUlAAGyAAGYAAEcAABkAABIAAC0CrVHCq4DCq3jCqgfCqflAACQAACcCqoTCqjbAAB4CqnVCqmlAAG2AACcAAEoCq2VCq1bCq0XCqzZCqylCqxnCqwpAAAsAAEeAADAAACcAAF6AAGmAAGEAAF8AADUCrCTCrBfCrAjCq9VAABOCq_XAABQAAAEAADUAAAUCrUfCrTXCrSVCrRZCrQbCrPjCrOlCrNnCrMpAAAsAAEeAADAAACcAADUAAEcAADoAADmAADwAAAUAABkCscHCr5DCr4XCrbTAAAgCrnfCrelAACQCrmdCrlVCrkbCrjjAACmAAGYAAGGAACoAACcCr3dCr2VCr1bCr0jCrzZCrylCrxnCrwpAAAsAAGCAAF-AAGAAACqAAHiAAGGAACoAAASAACECsHfCsGTCsFXCr-jAABQCsEdCsDbCsClAAGoAAGYAAGGAADUAACEAAAKCsbTCsadCsZVCsYjCsXbCsWXCsVZCsUlCsTnCsSpAAAsAAGQAAFoAAGOAACqAACEAAGGAAC0AACoAAAUAAAKAABkCypFCyojCvNdCsuRCsnfCskXAABMCsmVAAA6AAAECspXAABMCstTCssVAAA6AAAEAAGiCtwBCtFTCs2DCszXAAD6Cs1VAADyAAAECs-HCs5XAAAmCs9VCs8lAACMAACeAAAECtEfCtBVAABOCtDXAABQAAAEAAFuCtbfCtKHCtJlAACMAACeCtMDAAAUCtaVCtZbCtYXCtXZCtWlCtVnCtUpAAAsAAEKAAB2AACeAAFOAAAgAAB4AAFQCtfHCteXAAAmAAGiCtvDCtuVCttbCtsXCtrZCtqlCtpnCtopAAAsAAEKAAB2AACeAAEuAAGiAAEwAAEyAAFuCuQfCt9HCt2DCt1lAACQAACeCt8TCt5VAABOCt7XAABQAAAEAAAKCuPVCuATAABOCuObCuNDCuMXCuLZCuKlCuJnCuIpAAAsAAEKAAB2AACeAAD0AABKAAAKAACaAAD2Cu6HCupDCuaTCuVbAAB4CuZVCuYlAAG2AACeAAEoCuoVCunbCumXCulZCuklCujnCuipAAAsAAEKAAB2AACeAAEuAAGiAAEwAAEyCu5VCu4TCu3bCu2XCu1ZCu0lCuznCuypAAAsAAEKAAB2AACeAAEqAAG6AAEsAAAKAAEgCvMDCvLTCvKVCvJbCvIXCvHZCvGlCvFnCvEpAAAsAAEKAAB2AACeAAD0AABKAACaAAD2AAE4AAFuCxJRCwSBCvzfCvWDCvTVAACuCvVXAACyAAAECveHCvZXAABKCvdVCvclAAGwAACeAAAECvkTCvhVAABOCvjXAABQAAAECvyVCvxbCvwXCvvZCvulCvtnCvspAAAsAAEKAAB2AACeAAFOAAAgAAB4AAFQCv_HCv2XAABKCv-TCv5bAACaCv9VCv8lAAGwAACeAAAEAAGiCwRDCwCTAAAKCwQVCwPbCwOXCwNZCwMlCwLnCwKpAAAsAAEKAAB2AACeAAEuAAGiAAEwAAEyAAFuCxIHCwjTCwcDCwXXAAAgCwbVCwalAAG2AACeAAAECwifCwfVAABOCwhXAABQAAAEAAAUCw3fCwoDCwnlAACQAACeCw2VCw1bCw0XCwzZCwylCwxnCwwpAAAsAAEKAAB2AACeAAEIAAGgAAEGAAEECxHVCxGDCxFbCxEXCxDZCxClCxBnCxApAAAsAAEKAAB2AACeAAEuAAGiAAEwAAAUAAEyAAAcCxzHCxyVCxdTCxcXCxPfAABOCxRDAAAgCxbbCxaZCxZlCxYnCxXpAAAsAAEKAAB2AACeAAESAAEQAAGuCxxfCxiDCxhXAACmAAGuCxwBCxvbCxuXCxtZCxslCxrnCxqpAAAsAAEKAAB2AACeAAESAAGuAAEQAAAKAAASAAEOCynBCyUfCyTVCx4TAABOCyGDCyFbCyEXCyDZCyClCyBnCyApAAAsAAEKAAB2AACeAAESAAGuAAEQCySbCyRXCyQZCyPlCyOnCyNpAAAsAACWAAB2AACYAAESAAAgAAB4AAEOCymDCylVCykTCyjbCyiXCyhZCyglCyfnCyepAAAsAAEKAAB2AACeAAESAAGuAAEQAAASAAEOAAFuAAAcAAAoC0hHCzyBCzPDCy4RCyvXAABKCy1fCy0jCyzVAACuAAAEAAAeCy3TAAAKAAGiCzGdCzFjCzATCy9XAAAgCy_VAADyAAAECzCfAAAUCzEXAAAmAAGiAAAoCzOXCzNjCzKfAACmCzMTAAAgAAASAAAoAAGuCznTCzmfCzZRCzUXAABKCzYjCzXVAABOAAAEAAAeCzhdCzcXAAGsCzgjCzfVAABOAAAEAAAeCzljCzkVAABOAAEOAAAoAABSCzxXCzqRAABKCzwdCzvfCzujAAAmAAAoAABSAABmAADwC0ORC0NdC0EDC0DjCz8fCz5XAABMCz7VAAA6AAAEC0ATCz_lAACYAACeC0CVAAA6AAEyAAAoC0MjC0JTC0IfAAASAABSC0LVAAA6AADmAAAoAAAiC0gdC0fXC0afC0ZVC0YjC0VTAABOC0XDAACmAAAKAAAoAACoC0eDC0dTAAAgAACkAABSAACEAAAiAABkDKsTC_VfC6ADC25HC0oXAAAgC1qRC0rBAAAKC0tdAAASC1JFC0whAABSC1ENC1BLC00VAADmC02jAAC0C04ZAADoC06bAAB4C08lAACQC0-nAAFoC1ApAACOAAAsC1DlAACQAACeC1IjC1HVAABOAAAEAABIC1hLC1cNC1bhC1OVAAEyC1QZAAEuC1SbAAB4C1UjAAAoC1WlAACQC1YnAAB2C1apAACOAAAsAAAiC1gVC1fjAABOAABIAAAEC1lNC1klAACQAACcC1pjC1oVAABOAAAEAABIC2kdC1tBAAAUC2JFC1whAABSC2ENC2BLC10VAADmC12jAAC0C14ZAADoC16bAAB4C18lAACQC1-nAAFoC2ApAACOAAAsC2DlAACQAACeC2IjC2HVAABOAAAEAABIC2jLC2eNC2bhC2OVAAEyC2QZAAEuC2SbAAB4C2UjAAAoC2WlAACQC2YnAAB2C2apAACOAAAsC2dlAACQAAHWC2iVC2hjAABOAABIAAAEAACEC24jC2zhC2oFAABSC2uLC2rNAAAoC2tVAABOAAAEC2yBC2xlAACQAAGyAACEC23LC22lAACQAAGyAAGuAABMC4DBC28RAAAKC2-dAAAUC3ahC3LjC3CFAABSC3KLC3FNAAAoC3HXAABQC3JVAABOAAAEAABkC3VNC3QLC3PVAAEyAAA6C3UXC3TFAABSAABkAABMC3ZXC3YlAAGoAAGYAABIC34LC3tFC3kjC3fNAAC0C3hXAABQC3jVAABOAAAEC3oNC3nVAADmAAA6C3sXC3rlAAGoAAGYAABIC3xjC3wXAABQAAHuC33XC32NC31lAAGoAACAAAH-AAAqC4CXC3_NC38jAABQC3-lAAGoAACeC4BjAABQAAAoAAGuC4_FC4mNC4bLC4IjAAC0C4URC4LdAAASC4NhAABSC4TlC4QVAADmC4SXAAGoAAAmAACMC4aXC4XlAAGoC4ZVAADmAAGwAABKC4dhAABSC4ldC4gRAAASC4kXC4jlAAGoAACeAABKAAAcC42jC4zRC4qdAAASC4shAABSC4yLC4vVAABOC4xXAABQAAAEAAAcC41VAABOAAD2C4-dC45RAAASC49XC48lAAGoAAGYAABIAAICC5ZRC5CdAAASC5YLC5PNC5OhC5HjAAAoC5NlC5KVAAEyC5MXAAGoAAAmAACMAAAiC5XjC5WhC5TVAABOC5VXAABQAAAEAAAiAAICAABkC5_LC5yhC5nNC5mXC5fjAAAoC5hlAAGoC5ldC5kVAAEyAAGwAACMAABKC5xXC5qjAABQC5wdC5vbC5ulAAGoAAGYAACaAAICAABKC5-XC51jAABQC59NC58dC57VC56lAAGoAACAAABwAAAiAAH-AABKAABkC9GBC9FHC7CRC6FXAABKC6jhC6IFAACkC6cNC6bLC6MdAAASC6OVAAEyC6QZAAEuC6SbAACaC6UjAAAoC6WlAADYC6YnAAB2C6apAADWAAAsAAAAC6ebAACaC6iVC6hjAABOAABIAAAEC69NC66LC63FC6odAAASC6qVAACoC6sjAAHiC6uZAACqC6wbAACaC6ylAADYC60nAAF-C62pAADWAAAsC65lAADYAAHgC68lAADYAACeC7BjC7AVAABOAAAEAABIC8AdC7FXAAGsC7xNC7ahC7JFAAAiC7ZLC7MVAAEyC7OZAAEuC7QbAADEC7SjAAAoC7UlAACMC7WnAAB2C7YpAACKAAAsAAAAC7uLC7rFC7eVAAF8C7gjAADUC7iZAAF6C7kbAADEC7mlAACMC7onAADAC7qpAACKAAAsC7tlAACMAAHgC7wlAACMAACeC77hC70bAADEC76VC73FAAAiC75jAABOAABIAAAEC7_jC7-VAABOAAAEAABIC8khC8XjC8OFC8FXAAAqC8LNC8ILAAAoC8KlAACAAAGyC8NVAABOAAAEC8WLC8RNAAAoC8TXAABQC8VVAABOAAAEAAAAC8jXC8aFAAHsC8gNC8fLC8eVAAEyAAA6AAAAC8ilAAGoAAGYAABMC80jC8xLC8oXAABQC8qVAABOC8wFC8vNC8ulAAHEAAGyAAAEAAHcC8zXAABQAAGuC9EXC8_NC84lAAGoC8-LC89FC88VAAACAAA6AAHgAACeC9DLC9ClAAGoAAGYAAAoAABMAAAGC-ORC9JdAAASC9zNC9oLC9ZhC9YHC9PjAAAoC9XlC9SFAACAC9UVAAEyC9WXAAGoAAFmAABiAAAGC9nHC9mFC9hXC9ejAABGC9glAAGoAABiC9ljC9klAAHEAABiAAFmAAAiAAAGC9yhC9xFC9wHC9tXAAHsC9vlAACAAABiAAAGAAAAAAA-C-NjC-MHC-DFC98hC95XAAAqC97VAABOAAAEC9-VAABOC-ClC-BXAABQAAAEAABiC-LLC-GVAABOC-KlC-JXAABQAAAEAABiAAAAAAAGAAFAC_UXC-tNC-ghC-fHC-UFAAHsC-eLC-XjAAAoC-ZlAAGoC-ddC-cVAAEyAAH0AABiAAAAAAAGC-qLC-jlAAGoC-pFC-oHC-nVAAACAAH0AAAGAAHgC-slAAGoAACeC_THC_AhC-xFAAHsC-7dC-6VC-5bC-2jAABOC-4lAAGoAAGYAABYAABWC-_LC--jAABQAAFAAAAAC_OLC_NVC_EjAABOC_MdC_LFC_KbC_JlAAGoAAGYAABYAAGIAAFAAABWC_SVC_RjAABOAAAoAABWAAAGAAHKDGFDDDONDCLLDAuFC_7jC_chAAAoC_qdC_fBAADUC_hRAAG-C_nHC_kXAAAgC_mlAAHEAABeC_pXAADqAABKC_0HC_tXAAAgC_zRC_wBAAAKC_ylAAHEAABeAAHaC_6BC_3RAAAKC_5XAADqAAHaAADSDARRC_-BAAAKDAIHDAFhDACdAABmDAElAACAAABeDAHXAAAgAAEUDAQdDALhAABmDAPXDAOlAAGyAABeAAEUAADSDAldDAYHDAVVAADmDAXXAAAgAAEUDAiBDAbhAAAiDAhlDAeVAADmDAgXAAGeAAEUAABeDAkVAADmAAHyDAtXDAoHAAAgDAsBDArVAADmAAA6AADSAABMDBcHDBBRDAyBAAAKDA2dDA1lAACYAABeDBAhDA_lDA6VAAGUDA8XAAAgDA-jAAAoAAEUAABeAAAiDBZdDBIBDBFXAAAgDBHlAACMAABeDBShDBRlDBMVAAGUDBOXAAAgDBQjAAAoAAEUAABeDBUXAAAgDBYVDBXlAAG2AABeAAHQDBbXAAAgAAHaDCKhDB9dDBqRDBhjAAAoDBplDBkBAAAKDBmVAAEODBoXAAGyAAEUAABeDB0BDBtjAAAoDBzlDBwVAAEEDByXAAGeAAEUAABeDB8XDB7lDB4VAAGUDB6jAAAoAAHyAABeAABKDCJBDCARAAAKDCCjAAAoDCIXDCHlDCGVAAGUAAA6AABeAABMAADSAADQDCxHDCwhDCbFDCQXAAAgDCWRDCTdAABmDCVlAACAAABeDCadDCZlAACAAABeAAHaDCnBDCeRAAAKDCkdDChXAAAgDCjlAACMAABeDCmXAAAgAAHaDCtRDCsdDCrlAACYAABeAACgDCvXAAAgAACEAAAWDDNFDDMhDDBBDC2RAAAKDC4dAAAiDC8jDC7XAADkAAHaDDAXDC_lAAHkAABeAABMDDLdDDERAABmDDKXDDHjAADkDDJlAAHkAABeAABKAADSAAAWAABkDECHDDRXAAAgDEBjDDsRDDrVDDWdAAA6DDihDDZFAADgDDbBAAAKDDhLDDebAAB4DDglAAG2AABeAACgDDkBAAAKDDqLDDnbAAB4DDplAAG2AABeAAAWAAAEDEAdDD_VDDwBAADyDD6FDDzhAADgDD5LDD2bAAB4DD4lAAG2AABeAAAWDD-LDD9lAAG2AABeAACEAAAEAAHaAABIDFGFDFFjDEsdDEPRDEIhAABmDEOlDELXAABMDENVAAA6AAAEAABeDEZBDEShAAAiDEUVAADyDEYlDEXXAAD6AAAEAABeDErVDEchAADgDEqLDEpbDEoXDEnZDEmlDElnDEkpAAAsAABcAABaAABeAAD0AABKAACaAAAWAAD2DFEBDEvRAAAKDEzhDEyVAADgAABqDFDLDFCVDFBbDFAXDE_ZDE-lDE9nDE8pAAAsAABcAABaAABeAABuAAHaAABsAABqAAAWAADSAAECDGELDFjBDFijDFPdDFMVAADyDFOXAAD6AAAEDFRRAAAKDFhhDFgVDFfbDFeXDFdZDFclDFbnDFapAAAsAABcAABaAABeAABuAAHaAABsAABqAADQAAECDFvRDFudDFtjDFslDFpXAABMDFrVAAA6AAAEAABeAAECAADSDGDdDGChDGBVDGAjDF_bDF-XDF9ZDF8lDF7nDF6pAAAsAABcAABaAABeAAD0AABKAACaAAECAAD2AADQAADSAABkDKrHDIgBDHlFDGqhDGXRDGMXAABKDGSNDGPdAAAiDGRlAACAAABeDGWjDGVVAABwAAAEAABIDGZdAAAiDGjNDGejDGdXAAAqAAHaDGiXDGhlAACAAABeAABMDGpjDGoVDGnbAAGkAABsAABqAAECDHGNDHFLDG4RDGvXAABKDG3lDGydAACMDG0VAACoDG2jAAHEAAEUAABeDG-dDG7jAADUDG9lAACMAABeDHEXDHBjAABGDHDVAAACAAA6AAHaAAAWDHkjDHPRDHKXAABKDHOlDHNVAAGwAAAEAABeDHTdDHSlAACMAABeDHjLDHiVDHhbDHgXDHfZDHelDHdnDHcpAAAsAABcAABaAABeAABuAAHaAABsAABqAAAWAAECDIfLDICNDIBhDHydDHvRDHsXAABKDHujAAAoAAEUDHxlAACMAABeDH4RDH1XAABKDH3jAAAoAAEUDH6jAAAoDIAXDH_lDH-VAAGUAAA6AABeAABMAABSDIejDILRDIGXAABKDIKVDIJlAAGwAABeAAAEDIPdDIOlAACMAABeDIdVDIcbDIblDIanDIZXDIYZDIXpAAAsAABcAABuAAHaAABaAABeAABsAABqAAECAAAADJiRDJhdDJIjDI7hDIwFDInXAAAqDItNDIqLAAAoDIslAACAAABeDIvVAAA6AAAEDI6LDIzNAAAoDI1VAAA6DI5lDI4XAABMAAAEAABeAAAADJHlDJGLDI_XAABMDJDNDJCFAAHEAABSDJFVAAA6AAAEAAAWAABeDJgNDJXhDJOFDJNXAAHuAAEUDJWLDJVlDJSVAAEODJUXAAGyAAEUAABeAAAADJfLDJeFDJdXDJclAAGyAABeAAEUAABSAAAWAAECAAAUDKaLDJ1NDJ0XDJrFDJojAABGDJqVAAACAACuDJzhDJylDJvjAAAoDJxVAAGUAACuAABeAABSAAHKDKZVDKYjDKXdDKIFDKHbDJ8hAAGkDKGXDKFZDKElDKDnDKCpAAAsAABcAABaAABeAABUAAHKAABYDKWhDKVbDKUXDKTZDKSlDKRnDKQpAAAsAABcAABaAABeAABUAAHKAABYAABSAAAUAAECAABWDKqFDKphDKoXDKhNDKglAACAAABeDKndDKmVDKljAAAqAAECAABWAAAUAAHKAAAWAAAAAAAGDS8NDQNLDNwRDNvXDMIHDKzBAABKDLTdDK2jAABMDLEhDK5FAAHuDLBfDK8DAAHYDK-VAAEODLAlAAGyAAIIDLDVAAEOAABODLQfDLHDAAHYDLNFDLKVAAACDLMlAAGyAAIIDLPlAAGyAAHgDLSlAAGyAABeDL5DDLqfDLfFDLYjAABGDLaVAAACDLchAABSDLelAACQAAIIDLphDLijAAAoDLklAACQDLoVDLnbAAGKAAAwAAIIAAAiDLwFDLtjAABGDLvVAAACAABODL4hDL3lDL0VAAGUDL2jAAAoAABOAABeAAAiDL_FDL8jAABGDL-VAAACAADyDMHhDMGlDMDjAAAoDMFVAAGUAADyAABiAAAiDNuDDNJfDMiBDMXFDMOjAACsDMQVAACoDMSdAAAUDMUhAABSDMWlAAHMAAIIDMfhDMaVAAEgDMcjAAAoDMelAAHMAAIIDMhlAAHMAACADM2dDMljAABMDMtFDMoVAAEiDMqhAABSDMslAAGyAAIIDMzhDMwVAAEODMylAAGyAAIIDM1lAAGyAACADNAFDM_lDM6hAABSDM8VAAIGDM-jAAC0AAIEAACMDNIhDNHlDNEVAAGUDNGjAAAoAAIEAACMAAAiDNXdDNQhDNNjAAAoDNPVAAEOAABODNWFDNTjAABMDNVlAAGyAABeAADQDNtBDNkFDNfhDNcjAAAoDNeVAACoAABODNhVAACoDNjjAACsAABODNshDNrlDNoVAAGUDNqjAAAoAABOAABeAADQAADSAAAGAAHCDPcBDO1dDOaHDOHFDN2jAADUDOCfDN5hAAAiDN_VDN8DAAAUDN-XAAACAAHCDOBlAACMAAIIDOGXDOFVAAACAABOAABQDOZXDOWfDOLDAAAUDOThDOOVAAAkDOQjAAAmDOSlAACMAAIIDOVlAACMAAHgDOYlAACMAABeAAHCDO0DDOdfAAAUDOpFDOoXDOnlDOihAAAiDOkVAAIMDOmjAADUAABOAABeAAHCDOzhDOyXDOxlDOuVAAGUDOwjAAAoAABOAABeAAHCAADQAAAGDPbfDPIDDPHlDO-FDO7jAAC0DO9VAAIGAAA6DPAHAACQDPGhDPDjAAAoDPFVAAGUAAA6AAC2AAAuDPaHDPZXDPQFDPNjAABGDPPVAAACAAA6DPYhDPTjAAAoDPXlDPWVAAGUAAA6AAAuAABmAAHCAAAGAAASDQMHDQLDDP4fDPrFDPijAAC0DPklAACQDPqdDPpVDPobAAFsAAAwAAIIAAAuDP1hDPulAACQDP0dDPzVDPybAAGKAAAwAAIIAAAuDP3lAACQAACiDQKXDP_FDP8jAABGDP-VAAACAABODQJhDQIdDQHlDQEVAAGUDQGjAAAoAABOAABeAAASAACkAAHCAAAKAAAIDR7hDRSFDQxHDQwXDQfRDQUBAABKDQWdAAHuDQcDDQZfAABSDQblAACAAABeDQelAACAAABiDQpdDQiBAAAiDQoDDQlfAABSDQnlAACAAABeAAAKDQvfDQsDAABSDQulAACAAAAuAAASAAHCDRBBDRADDQ1fAABSDQ_XDQ8RDQ5jAACIDQ7lAAHWAABeDQ-dAAAiAAASAAHCAAAGDRRRDRMdDRLXDRGlAAGyDRKDDRJfAABSAABeAAAGAAHCDRQDDRPfAABSAADSAAAGAAAIDR6XDR5HDRmBDRXRAABKDRfdDReDDRbfAAAUDRdlAACMAABeAAAADRlDDRkfDRjlAACQAAAuAAASAAAADR4RDRxdDRwDDRrfAAHYDRtjAABMDRvlAAGyAABeAAAADR3DDR2fDR1lAACQAACcAACgAAAAAAAMAABkAAHCDS7XDSgHDSPRDSABAABKDSIdDSHfDSEDAAHYDSGlAAGyAACeAAAWDSODDSNfDSMlAACQAACeAAAWAAA-DSfdDSWBDSVfDSUlAACMAACeAAAWDSeFDSdDDScfDSblAACQAACeAAAWAAAKAAAMAABoDS6FDS5DDSyRDSxfDSqBDSnjAACyDSplAAHMAACeDSwdDStjAABMDSvlAAGyAACeAAAcAAAWDS4BDS3dDS2fAAAUAAAWAABoAAAIAAAGAABkAAHCDXgfDVZDDVYXDUNRDTgHDTDBAABKDTFdAAHYDTThDTIFAABSDTKlAACQDTSLDTRbDTQVDTPjAACmAAGYAAAyAAAwAACcDTdLDTcbDTXlAACQDTbVDTajAACmAAGYAAAyAAAwDTflAACQAACeDTmBDTjjAACyDTllAAHMAAGYDTsdDTpjAABMDTrlAAGyAAGYDUILDUHbDUGjDUFlDT6FDT5VDT4ZDT3nDT2pAAAsAACKAAC-AAA2AAAyDUEhDUDVDUCZDUBnDUApAAAsAACKAAC-AAA2AAAyAAAiAACMAAICAAAwDUMFDULhAABSAAAcAABkDUvHDUsdDURBAAAUDUfhDUUFAABSDUebDUdVDUcZDUZjAACmDUblAACQAAGYAAA2AAAyAAAwDUnLDUilAACQDUmVDUljAACmAAGYAAAyDUrVDUqjAACmAAAoAAAyDUujAACmAAG0DVXBDUydAAAUDVEhDVDbDVCjDU3FAABSDVBlDVApDU_VDU-ZDU9nAAAsAAA0AAA2AAAyAAA4AAAuAAG0AAAwDVWLDVVFDVUbDVTjDVSVDVRZDVQlDVPnDVOpAAAsAAA4AAA0AAAuAAA2AAAyAAG0AAAwAAC2AABoAAAIAAHCDXfHDWiBDWhXDVeRAABKDV4dDVthDViFAAAiDVsbDVrVDVqZDVnjAAAmDVplAACMAAGYAAA2AAAyAAAwDVzLDVwlAACMDVyjAAAmAAGYDV3VDV2jAAAmAAAoAAAyDWOhDV9FDV8jAAAqAAG0DWNLDWMbDWLjDWKVDWJZDWIlDWHnDWGpAAAsAAA4AAA0AAAuAAA2AAAyAAG0AAAwAAAADWgLDWfjDWeVDWdbDWcFDWbZDWalDWZnDWYpAAAsAAA4AAA0AAAuAAA2AABmAAAwAAAyAAG0AABoAAHCDXeRDW1dDW0XDWnjAABMDWvhDWqFAAHuDWubDWtlAAGyAAGYAAAwDWzLDWylAAGyAAGYAAAoAAHCDXdjDXULDXTVDXSbDXHFDW8hAAGkDXGXDXFZDXElDXDnDXCpAAAsAABgAAA8AABiAAA2AAHCDXRlDXQnDXPXDXOZDXNpAAAsAABgAAA2AAHCAAA8AABiAAAwAAAyDXcFDXbhDXaVDXZbAAGkAAAwAAAyAAA-AAAAAAFAAAAKAAAGDZAHDY_XDYKRDYJjDXmBAABKDXodAABMDYELDYDDDYCVDYBbDX4FDXvhAAAqDX3ZDX2lDX1nDX0pAAAsAABcAABaAABeAAA2DYAZDX_lDX-nDX9pAAAsAABcAABaAABeAAA2AAAwAAAyAAAUDYIFDYHhAAAqAAAWAACgAAECDY-dDYVBDYQhDYPlAACMAABeDYULDYTlAACMAABeAAAWDYrFDYqVDYbhDYajAAAqAAECDYpLDYobDYnZDYmjDYllDYknDYjpAAAsAABcAABaAABeAAECAAA2AAAwAAAWAAAyDY9LDY8hDY7VDY6bDY5ZDY4jDY3lDY2nDY1pAAAsAABcAABaAABeAAECAAA2AAAwAAAyAACkAAAMAAASAAHCDaaDDaRBDZqhDZpXDZolDZXRDZIFAAHWDZWbDZVjDZMdAABMDZUpDZTVDZSZDZRnAAAsAABaAAA2AAAyAABcAAECAAAwDZndDZmbDZbFAAAiDZlVDZkpDZjZDZijDZhnAAAsAABaAAECAAA2AABcAAAyAAAwAAASAABeAAHCDaQLDaPFDaOXDaNVDZ-RDZ9jDZydAAA6DZ8bDZ7ZDZ6lDZ5nDZ4pAAAsAABcAABaAABeAAA2AAAwAAECDaMdDaLbDaKjDaJZDaIlDaHnDaGpAAAsAABcAABaAABeAAA2AAECAAAwAAASAAAyAAHCAADQAAAWDaZRDaYdDaXjDaWVAAA6AAAyAAECAADSAAAIAAAG"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03550
