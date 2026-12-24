module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03234MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1792, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [132], [129], [136], [258], [513], [260], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨819, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨921, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨134037, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨137872, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨1285, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4357, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4688, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨133132, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393228, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397968, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8848, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263433, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107018, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397577, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82021, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98458, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨8457, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90378, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50693, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨458762, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446864, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99936, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨426128, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410512, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409609, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165376, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨151808, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨84384, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149760, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90528, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458912, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12480, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99846, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨133226, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393322, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2313, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163920, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨83206, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨3728, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨402000, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨148304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨394073, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81923, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101526, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426761, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168448, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166400, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨94373, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85157, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081488, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589830, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨106899, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100755, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86278, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨57744, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51600, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨451077, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147461, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨85258, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557212, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨147555, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨53660, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨50588, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨1081436, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557136, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149667, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98390, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨409763, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51548, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53584, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨57692, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50512, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨6156, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280832, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨295056, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295004, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114122, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263334, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84234, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102739, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨590675, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨541520, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨82736, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1114937, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589920, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4553, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨163894, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065872, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8796, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114220, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨853, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1065820, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107116, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102918, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨103008, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082121, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557829, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨3491, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49237, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1064969, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540677, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨53765, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨57865, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263587, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2652, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100874, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100972, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51721, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065157, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3642, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263738, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426042, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58053, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114310, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8645, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114272, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082309, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90566, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86368, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨84422, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2501, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51909, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198192, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨82774, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨99173, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨99075, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065123, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58019, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51875, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107168, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101024, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082275, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8611, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2467, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49203, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨557110, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨541494, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨4662, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨53558, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨86581, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4764, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨1379, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197891, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨589996, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨541596, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨49305, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨82842, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨196614, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨82089, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨592906, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨593056, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133381, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨540873, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279440, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1481, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1590, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨53961, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201264, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨199216, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨133686, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨50889, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨12394, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94313, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540771, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨53859, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1608192, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨340064, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨290915, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨297472, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨196780, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨393382, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50787, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨328800, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279651, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨3178, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85097, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196810, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨279557, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨281139, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨330288, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨278691, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83509, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨198298, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨281173, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨533046, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨149513, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296016, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨164613, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164809, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨295990, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨50486, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨328710, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨99241, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨198057, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨147657, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297267, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329987, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨12454, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115027, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590645, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨4451, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨133475, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1692, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨328595, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295689, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103084, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨100012, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨295843, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573781, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166032, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8762, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57658, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081402, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294970, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065786, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279354, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279388, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573721, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557923, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨327788, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86474, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨90681, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328505, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590026, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨327878, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558025, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨99667, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨83402, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83296, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1117280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨148380, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨278725, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165171, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165273, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨330326, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨149145, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨149043, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330085, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨163996, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨297301, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨295877, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197429, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨12300, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9408, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279808, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨165946, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197459, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨148278, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨51514, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2618, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101466, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84537, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164707, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BlMPAeRNAOGHAAFFAAASAHDBACodAAzRAAcDAALLAAAIAANhAABuAAPjAAGqAAVTAASJAAAMAAUfAAAaAAAcAAXVAAFYAAbfAAaJAAFEAAEWAABEAAejAAGqAAoTAAhJAAAMAAjfAAAaAAnLAAmhAAFKAAFIAADMAAqVAAFYAAyfAAtJAAFEAAxLAAwhAAFKAAFIAAFaAABEAA7LAA2DAAAIAA4hAAFKAA6jAAGqAAFIAA9jAAGqABxfABAJAAFEABiTABDVAAFkABTDABGhAABuABIXAAD2ABKZAAFcABMnAAFSABObAADsABQlAAFUABSpAADmAAB8ABVnAAFSABhhABYXAAD2ABaZAAFcABcbAADsABelAAFUABgpAADmAAB8AACAABqDABlhAABuABpVABoXAAAEAAFgAAEWABwhABvVABuXAAAEAAFiAAFaAAFIACZTACUJAB1VAABIACFDAB4hAABuAB6ZAAAYAB8nAAFSAB-XAAEAACAbAAAmACClAAFUACEpAADmAAB8ACHnAAFSACThACKZAAAYACMXAAEAACObAAAmACQlAAFUACSpAADmAAB8AACAACYDACXhAABuAAAcAADMAChDACchAABuACgVACfXAAAEAAB2AABEACnJACmVAClXAAAEAAB2AABEAADMAF-RAEPDACsLAAAIADOJACvTAAAMADDfACyhAAAwAC0VAAFYAC2jAABgAC4ZAADKAC6nAACcAC8XAABeAC-bAAAyADAlAACyADCpAAB-AAB8ADFVAAFYADNjADIhAAGEADKXAAAGADMlAABQAAF0AABEADyhADRlAACuADTXAABeADjTADWfAAEcADYVAAFYADaZAADKADcnAAHqADebAAAyADgjAAGEADipAAC4AAB8ADljAAGEADxfADobAAAyADqnAAHqADsVAAFYADuZAADKADwpAAC4AAB8AAB2AD0VAAFYAD-jAD9fAD4TAAGeAD6XAAAGAD8lAABQAAGKAAAcAEOTAENfAECXAABeAEEZAADKAEGnAAHuAEIbAAAyAEKlAAG-AEMpAADeAAB8AAAcAAEWAFFTAESJAAAMAEofAEVjAAGeAEnhAEYLAAGmAEaVAAFYAEcXAABeAEeZAADKAEgnAAHuAEibAAAyAEklAAG-AEmpAADeAAB8AAFIAEqVAAFYAFALAE7hAEujAABiAEwZAADKAEynAADIAE0XAABeAE2bAAAyAE4lAAGOAE6pAAEIAAB8AE_jAE-lAABQAAGkAAFIAFEjAFDlAABQAAGgAADMAFHVAAFYAFbjAFUhAFLLAABiAFTJAFOfAABgAFQXAAAGAFSlAABQAAF0AAFaAFafAFXJAABgAFZlAABQAAGkAABYAF9fAF8hAFtLAFgJAAAcAFiZAADKAFknAADIAFmXAABeAFobAAAyAFqlAAGOAFspAAEIAAB8AF7JAFwZAADKAFynAACcAF0XAABeAF2bAAAyAF4lAACyAF6pAAB-AAB8AAFaAAFIAABEAG-jAGdhAGCLAABiAGEDAAGEAGOJAGHfAABgAGNTAGKXAAAGAGMlAABQAACwAAAaAGUVAGRXAAAEAGTlAABQAACwAGcfAGbTAGYXAAAGAGalAABQAACwAAFaAAGiAGnJAGgfAABgAGmTAGjXAAAGAGllAABQAACwAAAaAGvDAGqLAAAIAGslAABQAGuXAAAGAACwAG9VAG2TAGzXAAAEAG1lAABQAACwAG8LAG5XAAAEAG7lAABQAACwAADEAABkAHCVAHBXAAAEAABOAABGAK9hAH4LAHHjAABiAHPVAHKXAAAEAHORAHNdAAH0AACOAAFQAH3dAH2RAHTDAAAIAHlTAHWJAADEAHYfAAAaAHaZAAEOAHcXAABMAHenAADIAHgbAABSAHilAAGOAHkpAAEIAAB8AH1fAHoJAAAcAHqZAAEOAHsXAABMAHunAADIAHwbAABSAHylAAGOAH0pAAEIAAB8AABEAAAUAACOAJYJAIXfAH8jAABgAIWdAIRRAIADAAAwAICTAAAaAIEVAACqAIGXAACKAIIZAACmAIKnAACcAIMbAACIAIOlAACyAIQpAAB-AAB8AIVVAIUXAAAEAAFQAAAUAACOAIzTAIaVAABIAIyRAItdAIejAABqAIgDAAFGAIiXAAEAAIkZAAAYAImnAADCAIobAAAmAIqlAAFWAIspAADOAAB8AIxjAIwlAABQAAGGAACOAAAUAJNjAJGdAI9RAI4DAAGEAI6XAAAGAI8lAABQAAF0AI_DAAGEAJFVAJCXAAAEAJElAABQAAF0AAAUAJIlAABQAJMVAJLXAAAEAAF0AAA2AJXRAJWdAJVVAJSDAAHyAJUXAAAEAAB2AABEAACOAAGcAKADAJbjAAGEAJ_dAJ6RAJfVAAHyAJhXAAC8AJtTAJkbAAA0AJmnAAHqAJoZAAHkAJqlAACuAJspAAC4AAB8AJ5fAJwZAAHkAJynAAHqAJ0bAAA0AJ2lAACuAJ4pAAC4AAB8AABEAJ-VAJ9XAAAEAAFQAAAUAACOAKgVAKTjAKEXAAAEAKGlAABQAKOTAKJfAABEAKNRAKMdAABGAAEuAAGsAKSRAKRdAABGAAGIAAAKAKfdAKcTAKbfAKYRAAAaAKaXAAAEAAFQAADMAKeXAAAEAAFiAACOAK8TAKxfAKsjAKlXAAAGAKrRAKodAAAaAKqlAABQAAGGAAAUAKwRAKvdAAAaAACOAAAUAK7RAK6dAK5jAK2XAAAGAK4lAABQAAGgAADMAAEuAAAUAAFaAMhJALefALBjAABgALddALYRALFTAAAaALHVAACqALXDALKLAAAIALMXAACKALOZAACmALQnAACcALSbAACIALUlAACyALWpAAB-AAB8AAFIALcVALbXAAAEAAFQAAAUAACOAMATALhVAABIAL_RAL2dALljAABqAL1DALoLAAAIALqXAAEAALsZAAAYALunAADCALwbAAAmALylAAFWAL0pAADOAAB8AAFIAL-DAL9jAL6XAAAGAL8lAABQAAGGAACOAABuAAAUAMYjAMRDAMIVAMFXAAAEAMHlAABQAAF0AMQdAMPRAMMXAAAGAMOlAABQAAF0AAAUAAA2AMXVAMWRAMVdAABGAABuAAEcAABYAMgRAMfVAMedAMdXAAAEAAB2AACOAABEAAGcANhDANAjAMlLAAAIAMvVAMoXAAAEAMqlAABQAMuTAMtfAABEAAAcAAGKAM7dAM6RAMzXAAAGAM5fAM2TAAAaAM4lAABQAAGKAAAcAAAUAM_TAM-lAABQAAGGAAGQANUVANDLAAAIANPTANOdANLRANIlAAHKANKfAAAaAAAcANNXAAAEAAFQAACOANTRANSXAAAEAAFgAAIOANgdANdTANcRANZfAAAaANbLAAAIAAAcAAAUANfLAAAIAAEWAACOAOFjAN0VANzdANmRAABGANsTANpXAAAEANrlAABQAAGuANyLANvXAAAEANxlAABQAAGuAAAKAABuAOEdAODRAN4XAAAGAN-TAN7fAAAaAN9lAABQAAGkAOCLAOBlAABQAAGkAAFaAAAUAABuAAFIATOlAPBJAOKfAACyAO2TAONXAAEAAOzFAOgRAORdAAFWAOTBAADUAOZhAOWLAAGOAOYjAABQAAGYAOfDAOcLAAACAOejAABQAAGYAABuAOqhAOjLAAGOAOljAABQAOpdAOoBAAH6AABeAABOAOudAOtBAAH6AABeAOyDAOxjAABQAABOAAC8AO1jAABQAAAeAO4jAABQAO8FAO7VAAHKAABEAPAXAO_VAAAEAABEAAAeAQrLAPEhAAGOAPkDAPVBAPIdAAGMAPQRAPLFAAACAPNVAADuAPPXAAEsAAAAAPSjAABQAPUVAAHKAABGAPXFAAACAPhXAPaVAAAEAPcjAAAGAPgRAPfdAACwAACOAAAUAPjjAABQAAAeAQkFAQHBAPodAAH6AQARAPrXAAESAPtVAAAUAP3TAPwfAAIMAPyZAAAWAP2nAP1pAAHIAAC4AAFMAP_fAP6ZAAAWAP-nAP9pAAHIAAC4AAFMAADyAQGXAQDjAAAGAQFVAAAEAABGAAC8AQjdAQcRAQLVAAHKAQNXAACwAQPjAABQAQVTAQUnAQTpAAHIAAC4AAFMAQbfAQanAQZpAAHIAAC4AAFMAABEAQiXAQfVAAAEAQhjAAAGAAE-AABeAABuAQoXAQnjAAAGAAFIAQqjAABQAAAeASlFARcBAQvdAAH6ARHRAQyXAAESAQ8DAQ1hAAHsAQ5TAQ4fAAIMAAAcAQ7jAABQAAFgARGTAQ_fAAIMARBVAAAUARFhAREjAABQAAIWAAAcAAIeARRDARKhAAHsARMjAABQARQTARPVAAHKAABGAADEARXXARUjAAAGARWVAAAEAABGARbTARajAABQAABOAAIeAR6DARfhAAHsARhjAABQARxTARoXARlVAAAEARnfAAF0AAAcARwRARvdARsVAAHKARufAAAaAAAcAAGYAABeAR1dAR0VAAHKAAEWAR5XAR4VAAAEAAEWAAFgASSXASHdAR-RAACwASGTASBjAAAGASDVAAAEASFfAAF0AAH8AAAKASLTASKfAAF0AAEuASRRASOVAAAEASQjAAAGAAIEAAAKASkTASddAScRASXVAAHKASZfAAAaASbjAABQAAIWAABeASjRASifAShjAABQAAGYAAEuAABeAAIeATLXASojAAAGASqVAAAEAS8TAStfAAF0AS7DAS2BAS1hASyRAAGuAS0dAABuAABGAAAcAS6RAS5dAACwAACOAAAUAADMATKDATFBATEhATBRAAGuATDdAABuAABGAAEWATJRATIdAACwAACOAAAUAAFaATNjAABQAAAeAcoFAX_BAWARAUnDATULAAACATuJATXTAADUATrfATadAADkATchAACgATeXAAESATgbAAEGATinAACcATkVAAAUATmZAAAWATojAABgATqpAAB-AAB8ATtXAAESAAF0AUShATxdAABuATzjAAFIAUDTAT2fAAEcAT4VAAAUAT6ZAAAWAT8nAACAAT-XAAESAUAbAAEGAUCpAAEEAAB8AUFXAAESAURfAUIbAAEGAUKnAACAAUMVAAAUAUOZAAAWAUQpAAEEAAB8AAB2AUUXAAESAUmTAUlfAUYdAAAaAUaVAAAUAUcZAAAWAUenAADgAUgbAAEGAUijAAGcAUkpAAEKAAB8AAAcAAGKAVVTAUqJAADUAVAfAUtdAAAaAU_hAUwLAAEaAUyjAAGcAU0VAAAUAU2nAADgAU4ZAAAWAU6XAAESAU8bAAEGAU-pAAEKAAB8AACuAVULAVThAVEdAAAuAVGXAAESAVIbAAEGAVKnAADIAVMVAAAUAVOZAAAWAVQjAABiAVSpAAEIAAB8AACuAAHUAVXXAAESAV_fAVsJAVbdAADkAVrhAVeLAAAcAVgbAAEGAVinAACcAVkVAAAUAVmZAAAWAVojAABgAVqpAAB-AAB8AACuAV-LAV9hAVwdAAAuAVybAAEGAV0nAADIAV2VAAAUAV4ZAAAWAV6jAABiAV8pAAEIAAB8AACuAAIeAAF0AXydAW9DAWELAAACAWifAWHJAADkAWZTAWKjAACOAWMhAABuAWOVAAA2AWQnAADoAWSZAADqAWUXAAEUAWWbAAECAWYpAAD4AAB8AWbhAABuAWdjAACOAWhXAWgVAAAEAAEWAAFgAWkhAABuAW2TAW1JAWoXAAEAAWqbAAAmAWsnAADoAWuVAABIAWwZAAAYAWyjAACOAW0pAAD4AAB8AAAcAW4jAACOAW8XAW7VAAAEAABEAAB2AXxhAXALAAAuAXaJAXDfAADkAXTTAXGXAAEAAXIbAAAmAXKnAADoAXMVAABIAXOZAAAYAXQjAACOAXSpAAD4AAB8AXVjAACOAXZXAXYVAAAEAABEAAB2AXwfAXrTAXejAACOAXgVAAA2AXinAADoAXkZAADqAXmXAAEUAXobAAECAXqpAAD4AAB8AXvVAXuXAAAEAAIeAAD8AAHUAACuAX4DAX3XAX2VAAAEAAIUAACwAX-XAX9hAX8VAAAEAAIUAACuAACwAcndAbQRAaFhAYsLAYFDAAACAYNJAYITAADEAYKfAAAcAYMXAABMAAF0AYPXAABMAYRjAABiAYfTAYUbAABSAYWfAAAaAYYnAADIAYaVAAH0AYcZAAEOAYepAAEIAAB8AYrfAYibAABSAYknAADIAYmVAAH0AYoZAAEOAYqpAAEIAAB8AAB2AZeJAZBTAYwfAAAaAYyDAAEYAY0XAAEAAY2VAABIAY4ZAAAYAY6nAADCAY8bAAAmAY-jAABqAZApAADOAAB8AZTfAZEDAACgAZGjAABgAZIVAACqAZKZAACmAZMnAACcAZOXAACKAZQbAACIAZSpAAB-AAB8AZXjAZWXAAAGAAF0AZdXAZaDAAEQAZcVAAAEAABEAAB2AZ8DAZhjAAFIAZjVAABkAZvTAZmZAACGAZonAACAAZqXAAEQAZsbAAEMAZupAAEEAAB8AZ7fAZyZAACGAZ0nAACAAZ2XAAEQAZ4bAAEMAZ6pAAEEAAB8AABEAaEfAZ_TAAAaAaDVAaCXAAAEAAIeAAD8AAHUAa5JAacTAaJfAAAaAaLjAABqAabDAaOVAABIAaQLAAACAaSZAAAYAaUnAADCAaWXAAEAAaYbAAAmAaapAADOAAB8AAA4AawfAafjAABgAavDAaiLAAACAakVAACqAamZAACmAaonAACcAaqXAACKAasbAACIAaupAAB-AAB8AAA4Aa4XAazjAAAGAa3DAa2VAAAEAABEAAA4AAF0AbPDAbEjAa9XAAAGAa_LAAACAbDTAbCfAAAaAAAcAAGKAbGLAAACAbKTAbJfAAAaAAAcAbOXAbNVAAAEAAEWAAFgAACuAb-DAbnTAbYJAbVLAAACAbXXAAEAAABeAbihAbbLAAACAbhVAbejAAFIAbgbAAISAAAyAAAoAbmXAblVAAAEAAAoAABeAb9fAbyhAbrLAAACAbtJAACgAbxVAbwXAAAEAABeAAAoAb6JAb1jAABgAb5VAb4bAAISAAAyAAAoAb8LAAACAAHoAAG-AcmhAcTTAcEJAcDXAAEAAABeAcKLAcJXAcIVAAAEAAAoAABeAcSfAcRXAcOjAAAGAcQVAAAEAAAoAABeAAHUAclfAceJAcXjAABgAcdVAcaLAAAcAccbAAISAAAyAAAoAckLAcjVAciXAAAEAABeAAAoAAAKAAG-AACuAAFUAeQjAePVAcsXAAAEAdiTAcvJAABIAdHRAcydAABGAdGBAc_DAc2LAAE8Ac-ZAc5fAABEAc7bAABWAc9hAAE-AAAcAACsAdFhAdCLAABiAdEfAABEAAHUAACuAAFUAdhBAdWhAdLLAABiAdNfAABEAdVDAdUZAdRbAABWAdTdAABuAACwAACsAAHUAdgDAdfZAdafAABEAdeLAdddAACUAACwAAAcAACsAACuAABeAeOfAdlJAABgAd1LAdohAABiAd0DAdvBAdsRAAE8AdudAACUAACwAdzRAdydAABGAAFUAABeAACuAeNDAeIBAeHZAeARAd7dAABGAd9bAABWAd_hAAE-AAGKAeCbAABWAeGdAeFhAABuAAGKAACwAACsAeMRAeLdAABGAAFUAABeAAIeAAF0AAAgAAAiBBVJAu4LAl5TAf0fAfFDAeYHAAAIAewFAejBAecRAAAKAeedAAEuAegjAADMAeiVAAFaAABGAeljAADMAenhAAAcAetdAeqRAAAaAesXAAEAAABeAevlAACyAABCAeyXAAEAAe8BAe1RAAAKAe7jAe4lAAA-Ae6VAABEAAAAAAAeAfEjAe_lAAA-AfDRAfCdAAAaAAFUAABeAAAeAfHhAAAcAfdjAfKXAAB2AfaHAfNFAAIIAfTRAfQdAAAaAfSBAAAMAABuAfVlAAA-AfZdAfYBAAFEAAGuAACwAfclAAA-AACuAfxHAfwFAflRAfiBAAAMAfkdAAAaAABuAftdAfoBAAFEAfqXAAEAAfsVAAG6AAE-AfvXAAEAAABOAAFIAfzlAACyAAA4AhgDAf3HAAAIAg3FAgaBAf7RAAAKAgPdAf-hAABuAgAjAACOAgCVAAFaAgEbAAAmAgGXAAEAAgIZAAE0AgKlAAGMAgMnAADoAgOpAAEeAAB8AgXjAgShAAFIAgUXAAEAAgWlAAF4AACwAgZVAAFaAABGAgcXAAEAAg2RAgvdAgghAADEAgijAAIaAgkVAAFaAgmbAAAmAgoZAAE0AgqlAAFWAgsnAAEyAgupAADOAAB8Ag1lAgyhAAGOAg0jAAF4AAGYAAFUAABeAhLBAg6XAAEAAg8RAAAKAhKjAhFlAhAhAABUAhCdAACiAhEZAAAkAACsAhJVAhIdAAIEAACwAAAAAAAeAhNXAAEAAhfRAhWdAhVjAhSlAABAAhUVAABGAAAAAAAeAhejAhdlAhahAABUAhcZAAAkAACsAAFUAAAeAABeAjchAhjXAAEAAihHAiARAhnBAAAMAhpdAADEAh5FAhsjAAF2AhuVAAG6AhwZAAE6AhynAAFAAh0bAAAmAh2lAAGOAh4pAAEIAAB8Ah_jAh8lAABUAh-VAAEWAAGGAACOAiUFAiDjAAF2AiTdAiGBAAFKAiIVAAG6AiKZAAE6AiMnAAFAAiObAAAmAiQlAAGOAiSpAAEIAAB8AABOAicdAiXBAAFKAibjAiaZAAFeAAAWAAFQAigjAiflAABUAACwAABOAi3jAiklAABUAiuRAindAADEAirFAiqBAAIOAAFUAitVAAEWAAAAAi2BAizFAiydAACOAACwAi1VAAEWAAAAAABeAjbFAjKdAi7RAADEAjJBAi-VAAGQAjAZAAE4AjCbAAAmAjElAAGOAjGnAADoAjIpAAEIAAB8AABeAjaRAjZBAjOnAAG0AjQVAAAUAjSZAAAWAjUbAAAmAjWlAAGOAjYpAAEIAAB8AAGYAABOAAAeAlCHAkVFAj6BAjhRAAAMAjzdAjkjAACOAjmVAAG6AjoZAAE6AjqnAADoAjsXAAEAAjubAAAmAjwlAAFUAjypAADmAAB8Aj1XAAEAAj5jAj4lAAAiAACwAABOAj8XAAEAAkUdAkNRAkAjAAH4AkCVAAG6AkEZAAE6AkGnAAFCAkIbAAAmAkKlAAFWAkMpAADOAAB8AkTlAkQVAAAgAkSjAAAiAAE-AAGuAABuAktBAkYRAAAMAkidAkhjAkcXAAEAAkelAABCAkgVAAICAAGkAAFIAksVAklXAABmAkrjAkqZAkplAAAkAACwAACGAABOAABkAlBdAk4RAk3jAkylAABAAk0XAABOAk2VAABGAAGkAAFIAk6XAAEAAlAjAk_lAk-ZAAAkAAAWAAGuAAFIAABuAlEXAAEAAliFAlTdAlKRAlJlAAFWAACuAlSBAlRlAlOVAAGGAlQnAADoAAFMAACuAABeAlhRAlgBAlflAlYVAAAUAlaZAAAWAlenAldpAAHGAAC4AAFMAACuAABuAAC8AlsRAlrlAlmdAAFWAlqjAlpZAAAkAACsAAAeAACuAl4dAl3jAl2BAl1VAl0ZAlzlAAAkAACuAACsAAAAAABeAAAeAAC8ApDfAngDAl9HAAAIAm5FAmAlAACyAmcBAmDdAAEuAmVRAmGhAAAcAmIXAAEsAmKVAAAUAmMZAAAWAmObAAEqAmQjAADMAmSnAAEwAmUpAAB-AAB8AmXjAADMAmbVAmaXAAC2AABOAABGAm4dAmvRAmghAAAcAmijAADMAmkVAAGiAmmZAAE2AmoXAACKAmqbAACIAmsnAAEwAmupAAB-AAB8AmxhAAAcAm3XAm0jAADMAm2VAAC2AAAoAABeAAFUAnNBAm8lAACyAnEXAm_RAAEsAnBdAAEuAnDjAAHMAAAiAnGdAAEuAnMRAnLVAnKjAAH8AAAeAAAAAACwAnPlAACyAnfdAnYRAnTXAACKAnXjAnWVAABGAAAAAAAeAneVAndXAncjAAHMAAAiAABeAAAUAAFUAnihAAAcApAHAoXFAnmjAAIIAoAdAnpBAAFEAn5RAnsVAACYAnuXAACKAnwZAACWAnynAACSAn0bAACIAn2lAACyAn4pAAB-AAB8An_VAn8lAAAgAn-XAAAAAAGuAAE-AoSRAoRBAoEVAAAUAoGZAAAWAoInAACSAoKXAABeAoMbAAAyAoOlAACyAoQpAAB-AAB8AABuAoWVAoVXAAAAAABOAABGAorBAoadAAFEAoiRAohjAoelAAA-AogVAAH-AAGkAAFIAoqjAollAAA-AopVAooXAAHMAACwAABkAAFIAo_dAo2RAo1jAowlAAA-AoyXAABOAo0VAABGAAGkAAFIAo-jAo5lAAA-Ao9VAo8XAAHMAAGuAAAUAAFIAABuApClAACyAACuAqtHApcFApXjApIhAAF2ApSBApLdAACOApRRApOXAAAeApQlAAAiAAF0AAAaApUXAAAeApWlAAAiAAF0ApbXApaVAAAAAABEAAB2Ap-BApfDAAAIApthApidAAFKApsRAppjApmlAABUApoXAABeAAF0AprXAABeAAB2AAAaAp9jAp0dApxlAABCApzXAAGYAAF0Ap8RAp7VAp4lAAAoAp6XAABeAAF0AABYAAAaAAFIAqihAqVdAqIRAqDXAABMAqHjAqGlAABUAAF0AAB2AqUjAqLlAABUAqNpAAEIAqTXAqSVAqRnAAFOAADgAAAUAAF0AAGcAqhjAqYlAABUAqgRAqfVAqeXAqdnAAFOAADoAAF0AAA2AAAaAACOAqkDAAAIAqsRAqrdAqqjAqpVAABGAABYAAFIAABuAAEcAtDBAreDArHFAq6dAqzjAACOAq5VAq2lAAC6Aq4XAAC2AAB2AABEArGRAq9VAAAUArFjArAhAAFIArCXAAEsArElAAF4AAF0AABEAAAaArRXArKRAAEsArQdArNjAACeArPlAAGMAAAiAAAaArdjArclArVdAACiArXhAABUArbRAraVAADuAAAAAAAaAAF0AAAeAsQhAr9jArilAABUArqFArldAACOArpRAroXAAFQAAF0AAAaAr8XAr1RArudAABMAr0VArxnAAFOArzpAAEIAAHWAAAgAr7VAr4nAAFOAr6pAAEIAAHWAAAgAAF0AsPXAsGdAsDFAsCVAAB6AABEAsFlAAGOAAAiAsORAsLFAsKVAAAUAABEAsNlAAGOAAAiAAAaAAB2AskFAsjXAsaRAsVjAAFQAsZlAsYVAAAUAABEAAA4AsidAsdjAACOAshlAsgVAAGGAABEAAA4AAAaAADyAtCXAtBjAtAVAs1RAsqdAABGAs0ZAsznAsybAsxlAswpAAB8AAC4AACuAAAqAACAAADaAs_ZAs-bAs9nAs8lAs7pAAB8AAC4AACuAACAAAAqAADaAABYAAFIAADyAuRRAtsdAtNhAtIXAABMAtMjAtLlAABUAAF0AAB2AtbjAtYDAtRXAABOAtVFAtUlAAF4AAF0AtXVAABGAAAAAtaXAABOAADyAtlDAtkXAtjVAtglAACwAtiFAAC2AAAiAABEAAB2AtrFAtqXAtplAACwAAA4AAB2AAFIAt6FAt5lAtwhAAGOAt4DAtzjAAF4At3XAt2VAAC2AABEAAB2AABuAAFUAuQjAt_hAt-lAABUAAFUAuPDAuOXAuNVAuMZAuLnAuKbAuJlAuIpAAB8AADmAAFUAADsAADoAADqAAA2AAD2AABuAACOAu3dAugFAuflAuWhAAGOAueDAuZjAAF4AudXAucVAAC2AABEAABeAAEcAAG-Au2jAulhAuklAABUAAG-Au1DAu0XAuzVAuyZAuxnAuwbAuvlAuupAAB8AADeAAG-AAAyAADgAAAWAAAUAABeAAEcAAGcAAAaA2YHAzJFAwIfAu9jAAIIAvxRAvWdAvBTAAAaAvDBAAFEAvVhAvGDAAAwAvIVAACYAvKXAACKAvMZAACWAvOnAACSAvQbAACIAvSlAACyAvUpAAB-AAB8AABiAvsBAvZTAAAMAvrhAvcDAAAwAveVAAAUAvgZAAAWAvinAACSAvkXAABeAvmbAAAyAvolAACyAvqpAAB-AAB8AABiAvwhAvvDAAAwAACUAABiAv_dAv0BAAFEAv-hAv3DAAAwAv9XAv6TAAEAAv8VAAAAAAE8AAG4AABiAwHhAwCDAAAwAwGXAwFVAAAAAABGAABOAABiAyGTAxDRAwMBAAAMAwidAwPjAAH4AwhhAwSDAAFGAwUVAAG6AwWXAAEAAwYZAAE6AwanAAFCAwcbAAAmAwelAAFWAwgpAADOAAB8AABiAwkVAAG6Aw8hAw1DAwojAAFIAwqZAAE6AwsnAACAAwuXAAEAAwwbAAAmAwylAACuAw0pAAC4AAB8Aw3ZAAE6Aw7jAw6lAAAiAAF-AACUAxCjAw_XAAAeAxBlAAAiAAF8AABiAxFVAAG6Ax3dAxaBAxJjAACOAxZhAxMDAABuAxOZAAE6AxQnAADoAxSXAAEAAxUbAAAmAxWlAAFUAxYpAADmAAB8AABiAxshAxrDAxejAAFIAxgZAAE6AxinAACAAxkXAAEAAxmbAAAmAxolAACuAxqpAAC4AAB8AAE8AxuXAAEAAx2DAxxZAAE6Ax1lAx0jAAAiAABiAAF8AAE8AyFhAyEjAx7DAAFIAx9ZAAE6AyDBAyAXAAAeAyClAAAiAACwAAE8AABGAAH0AysjAyRBAyKdAACOAyQRAyNXAAAeAyPlAAAiAAF0AAAaAylhAyUDAAFIAyedAyXXAAAeAybRAyalAAAiAAF0AydlAAAiAAF0AykVAyhXAAAAAyjlAAAgAAF0AAF6AyrVAyoXAAAAAyqlAAAgAAF0AAA8AzIhAyzDAyyXAyxVAAAAAABEAAB2Ay_BAy4RAy3VAAAUAABEAy-dAy9XAy8VAAAAAABEAAB2AAAaAzHRAzGdAzFXAzEVAAAAAABEAAB2AACUAAIkAABiA0pBAzmhAzlDAzYRAzPdAABuAzRTAAAMAzTfAAAwAzVlAACuAzXXAABeAAF0AzadAABuAzcfAAAwAzkTAzfXAAEAAzjjAzilAAA4AACwAABOAAAaAAACAz8dAzpfAAFEAzzTAzsRAAAMAzyjAzvlAABCAzxVAAICAAF8AABiAz7jAz2lAABCAz6VAz5XAAGYAAF0AAA8AABiA0SRAz_TAAAMA0HfA0GjA0DlAAA-A0FVAAH-AAF8AABiA0RVA0QjA0PZA0MlAAAoA0OXAABeAAF0AADcAABiAAA8A0oVA0njA0eTA0XXAABmA0ZfAABEA0dZA0clAAAkAACwAAEOA0mfA0hlAAA-A0lDA0kXAAHMAACwAAACAAAaAABiAAH0A1jhA1iDA0tfAAAwA1BTA04RA0xdAAFGA03jA00lAAA4A02VAAGSAAGGAACOA08jA07VAAGSAAAUA1AdA0_XAAEAAAFQAACOA1VdA1KRA1FXAAC8A1JjA1IlAAA4AAF0AAB2A1UjA1NlAAA4A1TXA1SVA1RnAAFMAADgAAAUAAF0AAGcA1hjA1YlAAA4A1gRA1fVA1eXA1dnAAFMAADoAAF0AAA2AAAaAACOAAACA2XdA1-RA1vTA1ujA1pfAAAaA1rlAABAA1tVAABGAAF8AABiA15fA14jA1zlAAA-A11XAABOA13VAABGAAF8AABiA19jA18VAABGAAA8AABiA2WDA2LTA2CXAAEAA2KjA2JlA2GfAAA-A2IZAAAkAAAWAAIGAABiA2VfA2OlAACyA2UVA2TXA2SjAAHMAABiAAIGAAAUAAEaAAACAAAuA9whA55BA4oFA3bDA3MRA2zTA2gfAAEcA2idAABuA2kXAAEAA2mVAAAUA2onAACAA2qZAAAWA2sbAAAmA2ujAAFIA2wlAAG8A2ypAAGyAAB8A21dAABuA3HfA24XAACEA26VAAAUA28jAAFIA2-ZAAAWA3AbAACCA3ClAACyA3EnAACAA3GpAAB-AAB8A3JjAAFIA3LVAAAUAABEA3OdAABuA3QjAAFIA3UTA3TXAAEAAABOA3afA3ZVA3YXAABwAABOAABGAAAaA4PjA36TA3nfA3gXAAB2A3idAACOA3kRAAGcA3mlAAA-AACwA3vRA3qXAAAOA3sdAACOA3uVAAAUAAGAA3xXAAEAA3zdAACOA35lA32ZAAAkA34bAAAmAAFmAACwA38dAACOA4IfA3_lAAA-A4FRA4CXAAFQA4EVAAAUAAGAA4HXAAHMAACwA4ORA4LXAAFQA4NVAAAUAAGAAAAaA4nXA4STAAEAA4cfA4ZRA4WdAACKA4YlAACyAABcA4blAACyAABcA4gRA4fVAAAUAABEA4mdA4lVA4klAAGGAABcAABEAAAaAABaA5OXA4rTAAEAA41fA4ulAACyA40DA4xRAACEA4zjAAHMAAAiAAACA5FjA5ARA45dAABOA4_DA48VAAE-A4-lAAGuAAAgAAACA5EDA5DdAABuAAAaAAACA5NlA5MDA5JRAAGuA5LdAABuAAAaAAACAAAiA54jA53DA5gfA5XRA5UTAAEcA5WVAAE-AAAAA5ZlAAA-A5fVA5cTAABEA5edAABuAACwAAAAA5wTA5nRA5kdAABuA5mVAAE-AAAAA5vZA5qlAAAkA5uVA5tdAABuAACwAAAAAACsA52VA5zRAAE-A51dAABuAAAaAAAAAAACAAAeA8ddA7KRA6LXA5-TAAEAA6AjAABOA6CfAACKA6ElAACwA6KFA6JDA6IVAABkAABEAABcAAAiA7FFA6yDA6fTA6QfAAAaA6SjAAFIA6UVAABkA6WZAACGA6YbAAAmA6alAAFWA6cnAACAA6epAADOAAB8A6vfA6ijAAFIA6kVAABkA6mZAACGA6obAACIA6qlAACyA6snAACAA6upAAB-AAB8A6xjAAFIAAB2A7EjA67TA62fAAAaA64lAABAA66VAABGAAGAA7BfA6-lAAA-A7AVAABGAAGAA7DVAABGAAGAAABaA7JjA7IVAABGAAAAAAAeA8AFA7nDA7afA7RTA7QXAAEAAABeA7TlAACyA7ZXA7WjAAFIA7YVAABwAAAoAABeA7eTA7dXAAEAAABeA7gjAAFIA7mlA7lXA7kVAAGkAABEAABeAAByA7_XA7qTAAEAA7wfA7tlAACyA7vjAAHMAABcA7-jA79VA78ZA77bA76lA75nA74pAAB8AADeAAHgAAG-AAAyAAG2AAE8AAIkAABeA8cXA8DTAAEAA8LfA8GlAACyA8KVA8JjAAHMAAAiAAAUA8bjA8aDA8ZVA8YZA8XnA8WbA8VlA8UpAAB8AADeAAG-AAAyAADgAAAWAAAUAAACAAGcAABeA9djA8ifA8hlAAA-AAFUA86TA8xFA8mDAAFIA8oXAAEAA8wRA8vlA8sZAAAkA8ubAAAmAAFmAAFUAABeA8zXAAEAA85RA84lA83ZAAAkAACsAAFUAABeA9cRA9NFA8-DAAFIA9MXA9LZA9KVA9JbA9IlA9HnA9GpAAB8AADmAAFqAAFUAADsAAF6AAFsAAD2A9bVA9aZA9ZnA9YXA9XbA9WlA9VpAAB8AADmAAFUAADsAAD2AADoAADqAAA2AAAaA9vFA9uDA9tlA9ifAACyA9mTA9lXAAEAAAGYA9sXA9rRA9qVAAGkAABEAAAaAAB2AABCAACUAACOBAWFA-xBA-wjA-ZTA-KRA93fAAGcA95XAAAOA97dAACOA99VAAAUA-JDA-AZAAAWA-CbAAAmA-IlA-HnA-GpAAHGAAH2AADIAAFwAAGAA-MXAAEAA-OdAACOA-YVA-XlA-SfAAA-A-WDA-VZAAAkAAEOAAC8AACwAAH0A-pfA-cdAACOA-elAAA-A-iRA-hVAAAUAAF8A-oVA-nDA-mXAAHMAACwAACuAAF8A-rdAACOA-vRA-uVAAAUAAA8AAAaAABiA_xdA_IRA_HjA-8TA-3lAABAA-5XAABOA-7VAABGAAF8A_EfA-_lAAA-A_BXAABOA_DVAABGAAF8A_GVAABGAAA8AABiA_oDA_NTA_MXAAEAAABeA_XfA_QlAACyA_WVA_VjA_UXAAHMAABeAABiAAAoA_nlA_mjA_lXA_kVA_jZA_ibA_hnA_gpAAB8AADeAADIAAAyAADcAAA8AABeAABiAAG-A_wlA_rfAACyA_vTA_uXAAEAAABeAAEcAACuBAVDBAUlA_1fAACyBADTA_4XAAEABACRBABjBAAVA_9ZAAAkA__bAAAmAAFoAAGCAABiAABeBATRBASXBARZBAQVBAPbBAOjBANnBAMpAAB8AADmAADIAABiAADsAAA8AADcAAD2AAAaAAFUAABuBBUDBBTlBAafAACyBAuTBAdXAAEABAndBAgRAAFWBAmBBAljBAkZAAAkAACsAAAeAABeBAtBBAsjBArZAAAkAACsAAAeAAAuBBMBBBLXBBKjBA_RBA0dAABOBA-ZBA9nBA8VBA7bBA6pAAB8AADSAADYAAA8AADIAADcBBJZBBIVBBHnBBGbBBFpAAB8AADSAADYAADIAAA8AADcAABiAAD0BBSdBBRRBBQXAACwAAD0AAEaAAAuAAHiAAACBUrLBM8FBFThBCkHBBbDAAAIBBdjAAF2BCjfBCGTBBnBBBidAAFKBBkRAAGmBBmXAAEmAABOBBpXAAEmBB3RBBsbAAEkBBuVAAHCBBwnAAFABByZAAHABB0lAAGOBB2pAAEIAAB8BCFdBB6VAAHCBB8ZAAHABB-nAAFABCAbAAEkBCClAAGOBCEpAAEIAAB8AABOBCUdBCJBAAFKBCTVBCMlAAAgBCOXAAAABCSbBCRZAAIQAAAYAABoAABIBCiRBChVBCYBAAAUBCalAAAgBCcXAAAABCgZBCfbAAIQAABoAAAYAABIAABqAABgBEgBBDVdBCoDAABuBCyRBCrjAACOBCxfBCuTAAAaBCwVAAAUAABIAABgBDSfBDFTBC2jAACOBC4XAAEmBC6VAAA2BC8ZAADqBC-bAAEkBDAlAAGOBDCnAADoBDEpAAEIAAB8BDRVBDIlAAGGBDKXAAB6BDQZBDNbAAB4BDPjAACOAABoAAAYAABIBDUjAACOAABgBD9RBDgDBDZVAAAUBDfTBDcfAAEcBDejAAFIAABgAABIBD2fBDzTBDkjAAGcBDmXAAEmBDoVAAAUBDqZAAAWBDsbAAEkBDulAAGOBDwnAADgBDypAAEIAAB8BD1VAAAUAABIBD8jBD5lAABUBD7VAAAUAAGaAABgBEZjBEAlAABUBEOfBEFTBEEXAAB2AACwBENVBEIDAAFIBEMXBELnAAFOAADCAACwAABIBEYVBEXTBESDAAFIBEWXBEVnAAFOAACcAACwAAAaAACqBEfTBEefBEdXAAEmAABOAABgAABqBEilAAGOBE2RBE1dBEwfBEnTAAAaBEvVBEqDAABkBEsjAABGBEubAABSAABoAABIBE0jBEzVAABGAAGaAABgAAFUBFSdBFDTBE8fBE7XAAEmAABeBFCVBFBXBFAnAAFOAACcAABeAAAoBFRfBFQVBFPjBFIDAAFIBFOXBFLnAAFOBFNpAAEIAAHeAABeAABsAAAoAAG-AAFUBHfHBGoBBF9dBFYjAACOBF8fBFtTBFcRAAAaBFeDAAAIBFgXAAD2BFiVAAA2BFkZAADqBFmnAADoBFobAADsBFqlAAFUBFspAADmAAB8BF7VBFwlAAAgBFyRAAAUBF0DAAAIBF6ZBF3XAAAABF5bAAIQAABoAAAYAABIAABgBGdRBGAVAAAUBGcTBGTfBGEjAAGcBGGDAAAIBGIXAABeBGKZAAAWBGMnAADgBGObAAAyBGQlAAG-BGSpAADeAAB8BGVXAABeBGXbAAAyBGbjBGalAAAiAAGaAABgAABIBGjjBGglAAAiBGiXAAAeAACwBGnVBGmXAAAAAABOAABGBGqDAAAIBHAjBGtXAAAeBG5RBG4dBGxVAABGBG3TBG0fAAAaBG2lAAAiAAGaAABIAABuBG9fBG8lAAAiAAGuBG_lAAAiAAGuBHSRBHRfBHGTBHFdAAAaAABuBHQVBHJlAAAgBHPZBHMXAAAABHObAAIQAABoAAAYAABIAABgBHeTBHdVBHWXAAAABHcdBHbfBHalAAAgAAGuAABgAABOAAE-AAIYBKrBBJEDBIJdBHsRBHljAACOBHnVAAAUBHrfBHqTAAAaAABIAABgBHujAACOBIIfBH_TBHyVAAA2BH0XAAEiBH2ZAADqBH4bAAEgBH6lAAGMBH8nAADoBH-pAAEeAAB8BIHVBIClAAC6BIGZBIFbAAGwAABoAAAYAABIAABgBIlRBIMVAAAUBIkTBIdfBIQjAAGcBISXAAEsBIUZAAAWBIWbAAEqBIYlAAHEBIanAADgBIcpAAEoAAB8BIjjBIgXAAEsBIilAAF4AAGaAABgAABIBI9jBI0fBItTBIqlAAF4BIsXAAB2AACwBIzVBIwlAAC6BIyXAAC2AACwAABIBI8VBI3lAAC6BI7TBI6XAAC2AACwAAAaAACqBJDTBJCVBJBXAAC2AABOAABGAABqBKCfBJnTBJUdBJJjAACOBJTlBJMRAAAaBJOVAAA2BJQXAAF0BJSnAADoAAFMAAA4BJgRBJXjAAGcBJflBJaXAAF0BJcVAAAUBJenAADgAAFMAAA4BJmXBJjjAAB2BJllAAF0AAA4AAC8BJrRBJqVAAAUAABIBJxdBJwlBJvVAAGGAABIAACuBKBjBKAVBJ_XBJ-ZBJ9bBJ8lBJ7nBJ6pAAB8AAC4AADCAACuAAA0AAAYAAC8AABIAABqBKiTBKNRBKMjBKHdAACOBKJVAAAUBKLXAAFQAAIgAABgBKRdBKQjAACOAABgBKhVBKgjBKfXBKeZBKdbBKclBKbnBKapAAB8AAC4AACcAACuAAA0AACmAAC8AABgAACqBKqjBKldAACOBKpRBKoXAAFQAADyAAAaAABgBL9DBLUlBLDRBK4dBKxVAAC6BKzjAAF4BK3TBK2fAAAaAABgAABIBK6jAAF4BLCfBLBXBK-VAAC2BLATAAF0AABIAAGYAABgBLLTBLGjAAF4BLKXBLJfAAF0AABgAABeBLPdBLOVAAC6AABIBLTfBLSjAAF4AABqAAAaBLoRBLndBLifBLZTAAAaBLhVBLcjAABGBLgZBLfbAAGwAABoAAAYAABIBLmjBLlVAABGAAGaAABgAAFUBL8dBL1TBLwfBLvXBLuVAAC2AAAoAABeBL0VBLzXAAC2AABeAAAoBL7fBL6VBL5XAAC2AABeAAAoAAG-AAFUBMPRBMOdBMHfBMCTAAAaBMGlBMFVAAIUAABIAACuBMNjBMKVAABGBMMXAABOAAIgAABgAABuBM7dBMoTBMXfBMWlBMVXAAF0AABeAACuBMnVBMmlBMlXBMkZBMjbBMijBMhnBMgpAAB8AAC4AACcAABgAAAyAAC-AABeAACuAAHwBM6fBM5lBM4VBM3nBM2XBM1ZBM0bBMzjBMypAAB8AAC4AAIYAAAyAAAYAABeAADAAABIAACuAAEcAABuBQMHBOpBBNADAAAIBN6hBNDdAAFKBNZRBNSfBNHTAAGmBNJlAAGOBNRVBNMXAABeBNObAAAyBNQjAAGoAABoAABIBNYjBNVlAABUBNXVAAGoAAGaAABgBNtfBNiTBNdXAAEmBNhjBNglAABUAACwAABOBNsjBNllAABUBNrVBNqXBNpnAAFOAADCAACwAABIAABqBN5jBNwlAABUBN4VBN3TBN2XBN1nAAFOAACcAACwAAAaAACqAABgBOofBOXTBOIRBN_dAAAaBOHjBOClAAByBOEXAABeBOGVAABEAAGkAAFIBOSdBORjBOMXAAB2BOOlAABCBOQVAABEAAGkAAFIBOWjBOVVAABEAABkAAFIBOfdBOalAAFUBOejBOdXAAGYAAIAAAFIBOnRBOmVBOjlAAAoBOlXAABeAAIAAABIAAEYAACgBPzhBPadBPFRBOuDAAAIBO8jBOxXAABMBOzlAABUBO5TBO2fAAAaBO4VAABGAAGaBO7VAABGAABIBPEfBO_TAAAaBPBlAAGOBPDbAABSAABoAABgBPZTBPQfBPJXAAEmBPPjBPMDAAAIBPOVAABEAAAUAAFQBPSlAAGOBPYVBPXXBPWnAAFOAACcAAIKAAAUAADUBPyfBPlTBPkjBPflAABUBPhXAAB2BPjVAABEAAGGAACOBPxRBPolAAGOBPwVBPrDAAAIBPvXBPunAAFOAADoAAGUAABIAADUAADkBP1DAAAIBQBRBQAdBP_fBP6TAAAaBP-jBP9VAABGAABIAAFIAACgAABuBQLdBQKfBQJTBQIjBQHVAABEAAAUAAFIAADUAACgAABuBTQfBRPTBQoXBQRhAAEmBQlDBQcBBQVRAAEsBQXdAAEiBQZjAAB2BQblAAF0AAAiBQejAAB2BQkdBQhRAAAaBQjlAAF0AAAiAACOBQnjAAB2AAFIBROjBQ_RBQsdAAAaBQ0hBQvlAABUBQzBBQyVAABEAAAAAAFUBQ8DBQ5BBQ4VAABEAAAABQ7VAABEAAAABQ-VAABEAAAABRNBBRGhBRDlAABUBRFVAABEAAAABRKDBRJVAABEAAAABRMVAABEAAAAAABeAAAeBSRRBSQXBRfdBRUhAABMBRcDBRXBAAEsBRZjAABOBRblAACwAAAiBRelAACwAACuBR9BBRiDAAEsBRuhBRllAAGOBRtVBRsbBRpnAAFOBRrpAAEIAAHWAADQAAAgBR8lBR7ZBR6nBR5VBR4bBR3jBR2pAAB8AAC4AAFIAADQAABIAACAAAAYAACuBSPlBSAhAAGOBSODBSNZBSMnBSLVBSKbBSJjBSIpAAB8AADmAACOAADQAABIAADoAAAYAABuAAFUAADwBTPBBS6dBSbDBSWlAAGMBSaXBSZjAACeAAAiAADwBSphBSoXBSflAAGOBSnVBSmbBSjnAAFOBSlpAAEIAAHWAADQAAAgAADwBS5lBS4XBS3ZBS2nBS1VBS0bBSzjBSypAAB8AAC4AAFIAADQAABIAACAAAAYAADwAACuBTOlBS9hAAGOBTNDBTMXBTLZBTKVBTJnBTIbBTHjBTGpAAB8AADWAABqAADQAADCAABIAAAYAADwAAEYAAHcAADUBUSTBURlBTwdBTVhAAGOBTvDBTYBAAGMBTgRBTbXAACwBTfjBTeVAABGAAAAAAAeBTuXBTtZBTsnBTrVBTqbBTpjBTopAAB8AACaAABgAAAyAAAUAACcAAAWAABeAACgBT8RBT7BBT0hAAGOBT6DBT3XAAEsBT5VAADuAAAAAACgAADkBUQBBT_hAAGOBUPDBUOXBUNZBUMVBULnBUKbBUJjBUIpAAB8AACaAABgAACoAACcAACqAACmAACkAACgAADkAAC0BUgRBUfXBUelBUXdAACwBUdBBUaDAAEsBUchAAGOAACgAADkAAC0AADwBUqBBUpdBUolBUlDAAGMBUnhAAGOAACgAAC0AAAaAADUBdZTBZyfBW9jBVyFBVDBBUyRAAGcBU0dAACOBVAhBU3DAAFIBU5XAAB2BU7VAABEBU_lBU-HAAAiAAGAAACwBVCVAABEAAH0BVXHBVGXAAAeBVShBVJDAAFIBVLVAABEBVRRBVOdAAAaBVQlAAAiAAF-AAE8BVUVAABEBVWlAAAiAAF8BVlhBVaDAAFIBViRBVddAAAaBVfXAAB2BVhVAABEAAGABVkVAABEAAE8BVrdBVoRAAAaBVqXAAB2AABeBVxDBVuVAABEBVwXAAB2AAGCAABuBWwHBWXBBWARBV3dAAAaBV5lAAByBV9hBV8DAAEcAAACBV_VAABEAAF8BWMdBWDXAAB2BWHhBWGDAABuAAACBWJlAABCBWLVAABEAAF8BWUhBWTDBWQXAAB2BWSlAAA4AACwAAACBWWVAABEAAH0BWvDBWohBWbXAAB2BWjRBWedAAAaBWglAAA4BWiVAABEAAGGBWllAAA4BWnVAABEAAAUBWudBWrRAAAaBWtVAABEAAAUAAAuAAACBW2hBWzXAAB2BW1VAABEAAAABW4VAABEBW8lBW7XAAB2AAAAAAAgBZxhBYcDBX1HBXWRBXDBAAEcBXTFBXGXAADyBXIVAABYBXKZAADaBXMbAAAqBXOnAACABXQlAACuBXSpAAC4AAB8BXVdAAAaAACOBXsFBXpdBXaBAABuBXcXAADyBXeVAABYBXgZAADaBXinAACABXkbAAAqBXmlAACuBXopAAC4AAB8BXrXAADyAABOBXydBXvBAABuBXxXAADyAAFQBX0XAADyAABOBYNFBX-BBX5RAAEcBX7dAABuBX9VAABYAABGBYIdBYBRAAAaBYDVAABYBYHlBYGXAAF0AABeAAAoBYMlBYLXAAF0AAGYAABCBYTBBYSXBYRlAAF0AAAiAAAeBYbdBYWRAAAaBYaXBYZlAAF0AAAiAAAeAACOBZgBBZLHBYyRBYxFBYidAAAaBYkXAABeBYmVAAAUBYoZAAAWBYqnAADgBYsbAAAyBYulAAG-BYwpAADeAAB8AAACBZEdBZDFBY2XAAD2BY4VAAA2BY6ZAADqBY8nAADoBY-bAADsBZAlAAFUBZCpAADmAAB8AAACBZKXBZJFBZIVAAAAAABGAAACAABOBZfFBZUdBZPRAAAaBZTXBZSlAAF0AABcAABaBZaRBZZXBZYlAAF0AABcAABaBZeXBZdlAAF0AABcAABOAAACBZwdBZjRAAAaBZrHBZqFBZpXBZoVAAAAAAE8AAG4AAACBZvXBZulAAF0AABcAABaAACUAABiBbyDBbxhBaOFBZ5HBZ4jAAFIAABgBaDdBZ8BAABuBaARBZ_jAAFIAABgBaCjAAFIAABgBaLRBaIBBaHjAAFIAABgBaKjAAFIAABgBaNjAAFIAABgBa4HBajdBaSBAABuBaaRBaZjBaWlAAA4BaYVAABGAAGaAABgBaclAACuBaiVBahXBagnAAFMAACcAAIKAAAUBa3BBasRBanlAACuBarVBaqjAAE-AABgAAGaBa2jBavlAAA4Ba1VBa0XBaznAAFMAACcAACwAACqAABgAADkBbUBBbTlBa8dAABuBbERBa_XAAGuBbDjBbCVAAE-AAAAAAAeBbSXBbRZBbQVBbPnBbObBbNjBbMpAAB8AACaAABgAACoAACcAACqAACmAACkAAC0BbwdBbfRBbejBbZVAABGBbdlBbcXAABOAAAAAAAgAABgBbvlBbuXBbtZBbsnBbrVBbqbBbpjBbopAAB8AACaAABgAAAyAAAUAACcAAAWAABeAAC0AADkAAAcBdYFBcdHBcIBBcHjBb4dAACOBcARBb7XAAAeBb9lAAAiBb_VAAAUAAGaBcGVBcDXAAAABcFlAAAgAACwAACqAABgBccdBcbjBcURBcNXAAAeBcPVAABGBcThBcSlAAAiAAGaAAAcBcaVBcXXAAAABcZlAAAgAAGsAAE8AABgAAEuBc7BBc6jBchdAACOBcpRBcohBclVAAAUBcnXAAFQAAGAAAAcBc5hBc4VBc3XBc2ZBc1bBc0lBcznBcypAAB8AAHSAACcAAHUAAHQAACmAAIcAACqAAAcAABgBdXdBdWjBdFRBdElBdBVAABGBdDXAABOAAGAAAHUBdVhBdUVBdTXBdSZBdRbBdQlBdPnBdOpAAB8AAHSAACcAAHUAAAyAAG2AABeAAE8AAAcAABgAAEuAAACBilhBgaDBeXFBdejAAFIBd6dBd5VBdwHBdjlAAAgBdlXAAAABdvfBdoBAABuBdqRAABkBduZBdtbAAIQAABoAAAYAABgBdyRAABkBd0BAABuBd4fBd3lAAGkAABsAABgAABIBeWRBeLHBeKVBd_lAAAgBeBXAAAABeJfBeEBAAAUBeIZBeHbAAIQAABoAAAYAABgAABIBeVfBeQBBePVAAAUAABIBeUlBeTVAAGkAABIAABCAABgAABqBfXHBe6BBebdAABuBetRBeelAACuBeofBenVBeiXAABeBekbAAAyBemjAAE-AABoAABIBesjBerVAAE-AABIAABgBe5jBewlAAA4Be4fBe3VBe2XBe1nAAFMAADCAACwAABIAAAaAABqBfWRBfLdBfEjBe_XAABOBfBlAAA4BfDVAABGAABIBfKfBfHlAACuBfJbAAA0AABoAABgBfVfBfOlAACuBfUVBfTXBfSnAAFMAADoAAGUAABIAADkAADUBf9BBf0fBfzXBfcdAABuBfkRBfflAAGuBfjVBfijAAE-AAAiAAAgBfyjBfxVBfwZBfvnBfubBftlBfspAAB8AADWAAHcAADQAADCAAAYAABIAABqAADwBf8jBf3dAABuBf7RBf6VAAE-AABIAAAaAABgBgZRBgGdBgFXBgCjAABOBgElAACwAAAiAADwBgYfBgXlBgWXBgVZBgUnBgTVBgSbBgRjBgQpAAB8AADmAACOAADQAABIAADoAAAYAADwAAFUAADkAADUBikFBhfHBhABBgtjBggdAACOBgmRBgjXAAAeBglVAAAUAABIBgsVBgpXAAAABgrlAAAgAACwAABIBgxRBgwVAAAUAABIBg_dBg-fBg9VBg2lAAAgBg8ZBg5XAAAABg7bAAIQAABoAAAYAABIAABgAABqBheRBhVdBhIjBhFXAAAeBhHVAABGAABIBhUfBhTVBhMlAAAgBhSZBhPXAAAABhRbAAIQAABoAAAYAABIAABgBhdfBhcVBhZXAAAABhblAAAgAAGIAABIAAEuAAAKBiDBBh6fBh5VBhkRAAAUBhqdBhnjAACOBhplAAGGAABcBh4jBh3XBh2ZBh1bBh0lBhznBhypAAB8AAHYAADCAAHaAAHOAAAYAAIeAABqAABIBiCjBh9dAACOBiBRBiAVAAAUAABIAAAaAABgBijRBiQdBiJjBiIVAABGAABIBiPfBiOXBiNlAACwAABcAABaAABgBiifBihlBigXBifVBieZBidbBicjBibnBiapAAB8AADmAAFqAACUAAHOAAAYAABIAAIeAAFUAAEuAAAKAAACBlLfBkgDBkfjBjodBjHFBisBAACOBi0HBizVBiwXAAAABiylAAAgAAGKAABIBi4RBi3VAABGAABIBjGlBjFpBjEVBjDXBjCZBjBbBjAnAAB8AADIAAAyAAAYAABeAABIAADGAAHoBjTHBjOBBjLlAABCBjNXAAGYAAGKBjSRBjRVAABGAABIAADUBjXRBjWVAABGAABIBjnBBjmVBjlZBjkXBjjnBjibBjhlBjgpAAB8AADSAAHiAADQAADIAADwAAAYAABIAADUBkeRBkDFBjwHBjtXAAAeBjvlAAAiAAGKBj0BBjzVAAAUAABIBkCVBkBZBkAXBj_bBj-lBj9nBj8pAAB8AADmAADIAAFUAAHmAAIiAAAYAABIBkNHBkMBBkLVBkIlAAAoBkKXAABeAAGKAABIAAAuBkdBBkcVBkbZBkaXBkZnBkYbBkXlBkWpAAB8AADSAAHiAADQAADIAADwAAAYAABIAAAuAADEAABiBlKFBk3HBkuBBktjBkmdAACOBksRBkpXAAAeBkrlAAAiAAGKAADEAABiBk2jBk1RBk0dBkzVAABGAABIAABuAAAKAABiBlBBBlAjBk7dAACOBk_RBk-VAAAUAABIAADEAABiBlJRBlIdBlHjBlGVAABGAABIAABiAABuAAAKAAACAAAcCsINCJFJB1wLBtDTBn4hBlTfAAAcBl_DBlWFAAACBlqHBlhBBlaRAAAKBlcdAABuBlejAABiBlgVAABIAABGBljjAABiBlpdBlmRAADEBloVAABIAAAUAACOBl0BBltjAABiBlvRAAAKBlxdAABuBlzVAABIAABGBl2jAABiBl-dBl5RAADEBl9XBl8lAAGKAAAiAAAeAACOBmBjAABiBm5dBmERAADEBmgFBmXHBmIBAAAuBmKVAABIBmMZAAAYBmOXAADwBmQnAADIBmSbAADQBmUlAAHiBmWpAADSAAB8BmZBAAAuBmbVAABIBmflBmeXAAGKAABeAAAoBm0HBmxBBmkVAABIBmmZAAAYBmoXAAIiBmqbAAHmBmslAAFUBmunAADIBmwpAADmAAB8BmzVAABIAAAUBm4XBm3lAAGKAAAiAAAeBnbFBnQHBnNRBm-BAADUBnAVAABIBnCZAAAYBnEXAADwBnGnAADIBnIbAADQBnKlAAHiBnMpAADSAAB8BnPVAABIAABGBnWBBnTRAADUBnVVAABIAABGBnalBnZXAAGKAAGYAABCBn3BBnwHBntRBnglAAHoBnipAADGBnkVAABIBnmXAABeBnoZAAAYBnqbAAAyBnsnAADIAAB8BnvVAABIAABGBnyVAABIBn2XBn1lAAGKAAAgAAAAAACOBqEDBn7FAAACBpBHBoeBBn_RAAAKBoTdBoCfAAEuBoElAAFUBoGXAAIeBoIVAABIBoKZAAAYBoMbAAHOBoOjAACUBoQnAAFqBoSpAADmAAB8BobjBoWfAABgBoYXAABaBoalAABcAACwBodVAABIAABGBoofBohjAABgBondBokRAAAaBomVAABIAAAUAACOBoqVAABIBpARBo7dBoujAABqBowXAAIeBoyZAAAYBo0bAAHOBo2lAAHaBo4nAADCBo6pAAHYAAB8Bo_jBo-lAABcAAGGAACOAAAUBphBBpERAAAKBpOdBpHfAAEuBpJVAABIBpNXBpMlAAGIAAAgAAAABpcjBpRfAABgBpTVAABIBpblBpWZAAAYBpaXBpZbAABoAAIQAAAAAAAgBpgXBpfVAABIAABGAAAeBp1jBpyRBpldAABqBpnfAABgBppVAABIBpxlBpsZAAAYBpwXBpvbAABoAAIQAAAAAAAgBp0VAABIAAAUBqDdBp-RBp5VAABIBp9XBp8lAACwAAAgAAAABqCXBqBVAABIAAAUAAAeAACOBsIFBrJHBqkBBqJRAADUBqddBqMfAADkBqOlAAFUBqQXAADwBqSZAAAYBqUnAADoBqWVAABIBqYbAADQBqajAACOBqcpAADmAAB8BqfXAADwBqjjBqilAAAiAACwAABOBqufBqnjAABgBqtdBqqRAAAaBqsVAABIAAE-AABuBqwXAADwBrIdBrBRBq0jAABqBq2VAABIBq4ZAAAYBq6nAADCBq8bAADQBq-lAAHcBrApAADWAAB8BrHlBrEVAAAgBrGjAAAiAAE-AAGuAABuBrnBBrMRAADUBrYdBrPfAADkBrXlBrSVAABIBrUXAAGUBrWnAADoAAFMAACuBrgjBrbfAABgBrflBrebAABoAAA0AACuBrmXBrllBrkVAABIAABGAAA4AABOBsHdBr2RBrrjAABqBr1lBrufAAAaBrwVAABIBryXAACwBr0nAADCAAFMAAA4BsGlBr9fBr6jAABgBr8VAABIAAE-Br_VAABIBsFXBsEbBsDjAABoAAE-AAAyAABeAACuAABuBtCjBsndBsMRAABqBsYHBsPfAABgBsVBBsSlAABCBsUVAABIAAGkBsXVAABIAAAUBsaVAABIBsmlBslXBsefAABgBskBBshZAAAYBsjbAABoAAIQAAAUAAAAAAAgBspVAABIBszHBsyRBsxBBsufAABgBswlAABsAAGkAABuAABkBtBlBtAXBs3fAABgBs_BBs-RBs7ZAAAYBs9bAABoAAIQAABkAABuAAAAAAAgAAFIBwrfBusDBtHFAAACBuDHBtmBBtLdAAEuBtNjAABgBtfRBtQhAAAcBtSVAAE8BtUXAABeBtWZAAG2BtYbAAAyBtalAAHUBtcnAACcBtepAAHSAAB8BthlAAHUBtlVBtkXAAGAAABOAABGBtojAABgBuCdBt7RBtshAAAcBtuVAACqBtwXAAIcBtyZAACmBt0bAAHQBt2lAAHUBt4nAACcBt6pAAHSAAB8Bt9hAAAcBuBVBuAXAAGAAAFQAAAUAACOBuZBBuGdAAEuBuIjAABgBuQRBuLVAAE8BuPXBuOlAAGsAAAgAAAABuYXBuXVBuUhAAAcBuWlAAGaAAAiAABGAAAeBubjAABgBurdBukRBufVAACqBujXBuilAACwAAAgAAAABuqXBuplBuoVAAGaAAAUAAAiAAAeAACOBuuhAAAcBwSFBvpHBvOBBuzdAADkBvFRBu2lAAC0Bu4XAABeBu6ZAAAWBu8nAACcBu-VAAAUBvAbAAAyBvCjAABgBvEpAACaAAB8BvHjAABgBvNVBvKlAAAgBvMXAAAAAABOAABGBvQlAAC0BvodBvhRBvUXAACkBvWZAACmBvYVAACqBvanAACcBvcbAACoBvejAABgBvgpAACaAAB8BvnXBvkjAAAeBvmVAAAAAAE-AAGuAABuBv_dBvsBAADkBv4RBvvjAABgBv3lBvyVAACqBv0XAACwBv2nAACcAAFMAAA4Bv-lBv7VAAGaBv9jAABgAAE-AACuBwRBBwKRBwJlBwEVAAAUBwGXAAIKBwInAACcAAFMAACuBwMjAABgBwQlBwPVAAGaAABGAAA4AABuBwoHBwfdBwYRBwXjAABgAAFIBwcBBwbjAABgAAFIBwejAABgAAFIBwnBBwkRBwjjAABgAAFIBwmjAABgAAFIAABuBwqjAABgAAFIBzhjBwuhAABiByEDBxBBBwydAACUBxARBw5HBw2XAABaBw4lAABcAAF0Bw7FAAACBw9XAAG4Bw_VAAE8AAAAAAAaBxXHBxEFAAACBxQdBxLRBxIXAABOBxKlAABcAAF0BxNXAABaBxPlAABcAAF0BxWRBxTXAABaBxVlAABcAAF0AAAaBxxRBxgdBxbXAABOBxdFAAACBxfVAABGAAAABxiFAAACBxwXBxvVBxuZBxtnBxsbBxrlBxqpAAB8AADmAAFUAADsAADoAADqAAA2AAD2BxzFAAACByDdByCXByBVByAZBx_nBx-bBx9lBx8pAAB8AADeAAG-AAAyAADgAAAWAAAUAABeAAAaBysHByVFByQBByJdAACOByPRByMXAAAeByOlAAAiAAF0AAAaBySXAAAeByUlAAAiAAF0BylBBycdByZlAABCBybXAAGYAAF0BykRByjVByglAAAoByiXAABeAAF0AABYAAAaByrRByqdBypVAABGAABYAABuAAEcBzMRBy3FByydByxXAABOAADyBy2BBy1XAAFQAADyAABuBy7dBy6XAABOAADyBzLBBzKXBzJVBzIZBzHnBzGbBzFlBzEpAAB8AAC4AACuAAAqAACAAADaAABYAADyAABuBzgBBzRFBzQdAACOAAAaBzfXBzeVBzdZBzcbBzbnBzalBzZpAAB8AAC4AACuAACAAAAqAADaAABYAADyAAEcB0tFBzwHBzrhBzqVBznlAAAgBzpXAAAAAAB2AABEBzvXBzuVAAAAAABEAAB2B0KBBzzDAAACBz7hBz2dAAAuBz6RBz5VAAAUAABEAAAaB0JXB0CRB0BlB0AVAAAUAABEAAA4B0IdB0HlB0GVAAGGAABEAAA4AAAaAAB2B0iRB0XdB0QhB0PVAAH0AABEB0SDAAACB0WXB0VlAACwAAA4AAB2B0hXB0ehB0dlB0cVAAF8AABEAABCB0gDAAACAABuAAB2B0sdB0rlB0ohB0nVAAF8AABEB0qDAAACAAEcAAByAAAaB1dBB1KHB09hB04dB0zDAABuB03VB02XAAGCAAB2AABEB08RB07XAABeAAB2AAAaB1JDB1CRB1BVAAE8AABEB1IdB1HXB1GVAAGAAABEAAB2AAAaAAFIB1cXB1RhB1QVB1PlAAF8AAAiAABEB1bDB1aVB1VRAAE8B1ZdB1YlAAF-AAAiAAAaAABEAAFIAAAeB1vRB1udB1jhB1iVAAH0AABEB1tDB1sXB1rVB1olAACwB1qHAAGAAAAiAABEAAB2AAFIAACOAAGcB9gFB6RHB3OfB2NTB2ARB13BAADUB15dAAAaB17lAAC0B1_DB1-hAACgAAGOAAGMB2CXAADwB2ElAAC0B2MdB2HBAADkB2LDB2KhAACgAAGOAAEsAACwB2PlAAC0B2xdB2mRB2TBAADkB2lhB2WDAACgB2YXAACkB2aZAACmB2cVAACqB2enAACcB2gbAACoB2ijAABgB2kpAACaAAB8AAGOB2oBAADkB2whB2rDAACgB2vXB2uVAAAAAADuAAEsAAGOB3NhB20DAACgB3MBB3FRB24XAABeB26ZAAAWB28nAACcB2-VAAAUB3AbAAAyB3CjAABgB3EpAACaAAB8B3LXB3IjAAAeB3KVAAAAAABGAACwAAGMAAGOB5QTB4PRB3SBAADUB3odB3VlAAHcB3nhB3YDAAEYB3aXAADwB3cZAAAYB3eVAABIB3gnAADCB3ibAADQB3kjAABqB3mpAADWAAB8AAGOB4IDB37hB3slAACuB3uXAADwB3wZAAAYB3ynAACAB30VAABIB32bAADQB34jAAFIB36pAAC4AAB8B39XAADwB4HlB4AVAAAgB4CbAADQB4GnB4FpAAHWAAEIAAFOAAGOB4OlB4LXAADwB4NjAAAiAACeAAGMB4RXAADwB5DdB4mBB4VlAAFUB4lhB4YDAABuB4aZAAAYB4cnAADoB4eVAABIB4gbAADQB4ijAACOB4kpAADmAAB8AAGOB5CDB43hB4qlAACuB4sZAAAYB4unAACAB4wVAABIB4ybAADQB40jAAFIB42pAAC4AAB8B5BlB46VAAAgB48bAADQB5AnB4_pAAHWAAEIAAFOAAGOAAEsB5PhB5IDB5HlAACuAACwB5OBB5NjB5MlAAAiAACwAABOAAEsAABMB54XB5TjAAAeB5jRB5WBAABeB5ehB5bDB5aVAAAAAABEB5dVAAAAAABEB5ilB5hVAAAAAABEAABUB53dB5whB5pDB5oVAAAAAABEB5tBB5sVAAAAAABEB5vVAAAAAABEB52lB5zBAAFUB51VAAAAAABEAABUAAAaB6QhB59DB58jAAFIAAB2B6HBB6GjB6BdAACOB6FRB6ElAAAiAAF0AAAaAAB2B6PRB6OdB6NjB6MlAAAiAAF0AAB2AAEiAAEsAAEmB71BB6shB6rDB6gRB6XdAABuB6ZfAACgB6bTAADUB6djAAFIB6fVAAAUAABEB6idAABuB6kfAACgB6qTB6njAAFIB6pVAABIAABGAAAaAAAIB7GdB6vfAADkB69TB6yRAADUB68lB61VAABIB67DB64XAAGUB66nAADoAAFOAAAIAAGOB6_jAACOB7FlB7EXB7DVAAGGAABEAAB2AABUB7cRB7JTAADUB7TfB7SlB7NVAAAUB7PXAAIKB7RnAACcAAFOAAGOB7bXB7WjAAFQB7aDB7ZVAAAUAABEAAAIAAEmB70DB7njB7gfAABgB7mTB7llB7kbAABoAABSAAGOAAAaB7zXB7ylB7tTB7sVAABIAABGB7xfB7wVAAGaAABGAAAaAABUAABMAAAIB9fDB8mhB75fAACgB8LTB8EdB79RAAEYB7_VAABIB8DlB8CXAAIAAABeAAAoB8KlB8HjAAFIB8JXAAIAAAGYAAFUB8bRB8SdB8PjAAFIB8RVAABkAABEB8UjAAFIB8aXB8ZlB8YVAAGkAABEAABCAAB2B8ldB8ejAAFIB8klB8jXB8iVAAGkAABEAABeAAByAAAaB9edB9JRB82fB8rjAABgB81lB8uVAACqB8wTAAAaB8yXAACwB80nAACcAAFOAABUB9CTB85jAABqB9BlB88VAABIB8-XAACwB9AnAADCAAFOAABUB9IXB9FjAABOB9HlAACwAABUAAEmB9RfB9MjAABgB9QlB9PVAAGaAAGoAABUB9dTB9clB9VVAABIB9bXB9abB9ZjAABoAAGoAAAyAABeAAGOAAGmAAFKAAAICFKhCC_HB_0BB-jDB-SRB9ndAABuB97TB9qfAAEcB9slAACuB9uVAABIB9wnAADAB9yXAABeB90ZAAAYB92bAAAyB94jAAIYB96pAAC4AAB8B-NfB9-VAAHwB-AlAACuB-CXAABeB-EZAAC-B-GbAAAyB-IjAABgB-KnAACcB-MpAAC4AAB8B-PlAACuB-RXAABeAAF0B-UdAABuB-cfB-XjAABgB-bVB-aXAAIgAABOAABGB-iTB-flAACuB-hVAABIAAIUAAAaB_NlB-6RB-ndAAFUB-vTB-qfAAG-B-sVAAAoB-uXAABeAAC2B-1fB-yVAAAoB-0XAABeAAC2B-3XAABeB-5VAAAoAAC2B-8dAAFUB_CfB-_jAABgB_BVAAGaAABGB_MTB_FVAABIB_LjB_IZAAAYB_KbAABoAAGwAABGAAAaB_fRB_YTB_VdB_SfAAAaB_UjAABqAAF4B_XVAABIAAC6B_ejB_bXAABeB_dfAABgAAF0AAF4B_rdB_qjB_jfAABgB_lXAAGYB_pVB_oTAABIAAF0AAC2AAF4B_zVB_yjB_vTAABIB_xfAABgAAAaAAF4AAC6CBcDCAffCAATB_5jAABgB__dB_8RAAAaB_-XAADyAAFQAACOCAWRCATdCAEVAACqCAGjAABgCAIXAAC8CAKZAACmCAMbAAA0CAOlAACuCAQnAACcCASpAAC4AAB8CAVjAABgAACOCAYjAABgCAedCAdVCAcXAAIgAAFQAAAUAACOCA7TCA4RCAzdCAkjAABqCAmVAABICAoXAAC8CAqZAAAYCAsbAAA0CAulAACuCAwnAADCCAypAAC4AAB8CA1lAACuCA3VAABIAAGGCA6VAABIAAAUCBPdCBERCA_XAAC8CBDjCBClAAA4AAF0AAB2CBOjCBHlAAA4CBNXCBMVCBLnAAFMAADgAAAUAAF0AAGcCBbjCBSlAAA4CBaRCBZVCBYXCBXnAAFMAADoAAF0AAA2AAAaAACOCCYdCB9RCBmjCBhTAABqCBjVAABGCBlXAABOAAC2CBwfCBpVAACqCBvlCBsTAAAaCBuXAACwAAC2AAC6CB4TCBzVAABICB3lCB2XAACwAAC2AAC6CB8lCB7XAACwAAB2AAF4CCXVCCATAABICCIfCCDjAABgCCHXCCGlAAGaAAF4AAEsCCWjCCVXCCUZCCTbCCSlCCRnCCQpAAB8AAEoAADgAAHEAAEqAAAWAAEsAAGcAAAUCC2RCC1jCCcfAABgCCmTCCfVAABICCllCCiZAAAYCCkbAABoAAGwAAC6CC0VCCzXCCyZCCxbCCwlCCvnCCupAAB8AAEeAADoAAGMAAEgAADqAAEiAAA2AACOCC-jCC9VCC6fAABgCC8TAABIAAAaAAAUAACOCD3BCD2DCDhjCDQRCDFTAAIYCDHVAAE-CDPXCDKdAABOCDMfAABgCDOlAAGuAAAgAAAACDSfAABgCDeTCDVVAABICDdlCDYZAAAYCDcXCDbbAABoAAIQAAAAAAAgCDgdAABuAAAaCD1XCDqRCDnfCDmlAAGuAAAiCDplAAGuAAAiCDsdAABuCD0VCDvTAABICDzfCDylAAGaAAAiAAAaAABGAAAeAAAICEjdCEERCD_jCD8VAABGCD-XAABOAAAACEDlCECXAACwAAAeAAAiCEiVCEHTAABICERfCEQXCEPbCEMjAABgCEOlAAGaAAAiAAAyAABeCEhjCEgDCEfXCEeZCEdnCEcbCEblCEapAAB8AADeAAG-AAAyAADgAAAWAABeAAAIAAGcAAAUCFJjCEmfAABgCE2TCEpVAABICE1lCE0RCEzDCEuZAAAYCEyXCExbAABoAAIQAAAAAAAIAAAUAAAgCFIRCFHDCFGXCFFVCFEZCFDnCFCbCFBlCFApAAB8AADmAAFUAADsAADoAADqAAA2AAD2AAAIAAAaAACOCH6HCF_BCF-lCFrRCFQdAAFUCFgTCFTfAAG-CFVVAAAoCFXjAABsCFfDCFaXAABeCFenCFdpAAHeAAEIAAFOAAFICFofCFjVAAAoCFlXAABeCFnnAACcAAFOCFqXAABeAAEmCFtdAAFUCFzfCFwjAABgCFyVAAGaAABGCF9TCF2VAABICF8DCF7jCF6bAABoAABSAABGAABkAAAaAAGOCHLdCGkRCGJjCGETAABqCGGfAABgCGIXAABOAAEmCGjlCGWfCGNVAACqCGPTAAAaCGVDCGSXAACwCGUnAACcAAFOAAFICGgTCGZVAABICGfDCGcXAACwCGenAADCAAFOAAFICGiXAACwAAB2AABUCHCDCGtfCGojAABgCGslCGrVAAGaAAAUAABUCGxTCGwVAABIAAAUCHBjCHAXCG_VCG-ZCG9bCG8lCG7nCG6pAAB8AAEIAADgAAGOAAEkAAAWAAAUAAEmAAGcCHKVCHFTAABICHJfCHIjAABgAAFIAAEcAAAUCH5DCHwRCHRfCHQjAABgAACOCHfTCHUVAABICHelCHdXCHYZAAAYCHcbCHbjAABoAACOAAB4AAB6AAGGCHvjCHuXCHtVCHsZCHrbCHqlCHpnCHopAAB8AAEIAADoAAGOAAEkAADqAAA2AAEmAACOCH4jCHzfAABgCH3TCH2VAABIAAAUAAAaAACOAABuCJEDCJDjCH-fAABgCIcTCIPdCICRAABqCIEVAABICIOBCINlCIMXCIJZAAAYCILbAABoAAIQAAAAAAAgAAAUCIbBCISVAABICIalCIZXCIWbAABoCIYZAAAYAAIQAAAAAAAgAAFKCI8BCI7XCIuRCIhdAABOCItVCIsZCIrnCIqbCIplCIopAAB8AAEIAAGOAAEkAAFAAAHAAAHCCI6bCI5VCI4nCI3ZCI2lCI1pAAB8AAEIAAGOAAHAAAFAAAHCAAEkAAEmCJCdCJBRCJAXAABOAAEmAAGmAAFKAAF2AAAICbjLCUEHCMthCKIFCJLDAAACCJNlAAHiCKHfCJ0TCJXBCJSdAAAuCJURAAEaCJWXAAD0AACwCJZXAAD0CJbjAABiCJnRCJeZAADcCJgVAAA8CJinAADICJkbAADYCJmpAADSAAB8CJzdCJqZAADcCJsnAADICJuVAAA8CJwbAADYCJypAADSAAB8AABOCKGXCJ9dCJ4BAAAuCJ6jAAAeCJ8ZAACsAAAkCKFRCKABAABeCKCjAAAeCKEZAACsAAAkAAFWAAEAAACyCLuBCKvdCKMDAABuCKOlAAFUCKufCKhTCKSRAAAaCKUXAAD2CKWZAADcCKYVAAA8CKabAADsCKcjAABiCKenAADICKgpAADmAAB8CKtXCKkRAABeCKmjAABiCKoVAAGCCKsZCKrbAAFoAAAmAAAkAAEAAACyCLZRCK6DCKzlAACuCK5fCK2TAAEcCK4XAABeAAEAAACyCLWTCLNfCK-lAAG-CLAjAABiCLCXAABeCLEVAAA8CLGZAADcCLIbAAAyCLKnAADICLMpAADeAAB8CLVlCLQVAAAoCLSjAABiCLUXAABeAAHMAACyCLYXAABeAAEACLbjAABiCLnTCLgfCLfVAAA8AABGCLmlCLlXCLkVAAF8AABGAABOAAA-CLtlCLsXCLrVAAF8AABGAABOAABACLwjAABiCMITCL5fCL4dCL1RAAAaCL3VAAA8AAAUAACOCMHdCMGlCMDRCL-VAAF8CMADAACuCMCXAACwAAHMCMFVAAF8AAAUAAA-AACOCMYRCMXXCMWdCMNVAAH0CMPlAACwCMVfCMSDAAC8CMUZAAEOAAAkAAA-AACOAAEACMsfCMrXCMqdCMpVCMeDAAGACMoZCMnbCMilAAFwCMknAADICMmpAAH2AAHGAAAmAAAWAAAUAACOAAAOAAGcCQlBCOCdCNDjCMyFAACOCM0DAACUCM2lAABCCNCfCM_TCM6XAAB2CM8RAAAaCM-VAABEAAGkCNBXAAGYAAEAAACyCN_fCNoTCNHRAAAaCNXFCNKVAAA2CNMZAADqCNOnAADoCNQXAAD2CNSbAADsCNUlAAFUCNWpAADmAAB8CNnDCNaXAAD2CNcZAAFsCNeVAAF6CNgbAADsCNilAAFUCNknAAFqCNmpAADmAAB8AAFICNyFCNxXCNsRAABeCNulAAFUCNwZAACsAAAkAAEACN-DCN9XCN2RAABeCN4lAAFUCN8ZCN7bAAFmAAAmAAAkAAEAAAFICOBlAAFUAAA-CPWRCOhFCOGXAABeCOgTCOZfCOKjAAGcCOMDAAACCOOVAAAUCOQZAAAWCOSnAADgCOUbAAAyCOWlAAG-COYpAADeAAB8COflCOcVAAAUCOejAAAiAAHMAACyAAEACO7DCOkXAABeCO6TCO1fCOojAAIkCOqVAAE8COsZAAG2COubAAAyCOwlAAG-COynAAHgCO0pAADeAAB8CO5lCO4jAABcAAHMAACyAAEACPJfCPGTCPFjCPAlAAByCPCXAABeCPEVAABEAAGkAAFICPIXAABeAAEACPTTCPSlCPNXAABeCPRjCPQVAAAoAABwAAFIAACyCPVXAABeAAEACQWXCPdFCPajAAAeCPcVAAAAAABGCPxDCPgjAABaCPqTCPlfCPkVAAGAAABGCPplCPoVAAGAAABGAAA-CPwfCPvlCPuVAAGAAABGAABAAAAaCQFTCP2fCP1jAAB2AAFICQEjCQDVCQCZCQBbCQAlCP_nCP-pAAB8AAB-AACAAACyAACIAACGAABkAAFICQVfCQUjCQTVCQSZCQRbCQQlCQPnCQOpAAB8AADOAACAAAFWAAAmAACGAABkAAFIAAAaCQkTCQjjCQifCQhlCQcFAAAiCQeDAABcCQgVAABEAABkAACwAACKAABOAAEACR3FCRSXCQpjAAAeCQrDAAACCRDfCQ0TCQvVAAAACQzRCQydAAAaAABuAAE-CQ-RCQ3ZAACsCQ9lCQ6VAAAACQ8dAACwAABuAAAkCRCdCRBVAAAAAAE-AABuCRNRCRMlCRHVAAAACRLTCRKdAACwAABuAABEAAA-CRRTCRQVAAAAAAE-AAEcCR2TCRtfCRejCRXlAAAiCRZDAAACCRdRCRcdAAAaAABuAAGuCRkRCRhDAAACCRjdAAAaAABuCRsdCRnDAAACCRrVCRqlAAAgAAGuAAE-AABOCR1lCRwDAAACCR0RCRzjAAAiAAHMAACEAACyAAEACTFDCSSjCR7XAABaCSRTCSIfCSFRCSAdAAAaCSCVAABECSElAABcAAGGCSHVAABEAAAUCSMRCSLlAABcAACyCSQdCSPlAABcAACyAACKAAEACSoTCSndCScfCSXRAAAaCSbXCSaVAAGAAAAUAAFQCSmlCShRCSgXAACwAAHMCSlXCSkVAAGAAAAUAAFQAAA-AACOCS8fCS1RCS0XCSzdCSulAACwCSyZCSxbAAFmAAAmAAAkAACOAAEACS7XCS6dCS5VAAGAAAAUAACOAAAOCTEXCTDdCTCRCTBlAACwAAA-AAGcAACOAAB2CTVRCTUdCTTjCTQTCTLfAAAaCTNVAABGCTPXAABOAABwCTSXAABOAAEAAAFIAABuCTvTCTudCTdfCTcjCTbVAABEAAAUAAFICTtXCTsVCTrjCTqZCTpbCTolCTnnCTmpAAB8AAB-AACAAACyAACCAAAWAAFIAAAUAACEAABuCUDfCUCdCUBXCUAVCT_nCT-ZCT9bCT8jCT7lCT6pAAB8AAGyAAG8AAFIAAAmAAAWAACAAAAUAAEAAABuAAEcCXUFCV1BCU8hCUJdAAAuCUjRCUMDAAACCUYTCUPfAAEaCUXlCUSVAAAUCUUXAAIGCUWjAABiAAHMAACyCUiXCUbjAABiCUdlAAIGCUhfCUgZAAAWAAAkAAA-AAEACUzTCUqfCUnjAABiCUpVAAA8AABGCUsjAABiCUylCUxXCUwVAAF8AABGAABOAAA-CU1jAABiCU7fCU6lCU5VAAF8AABGAABAAAAaCU-DAAACCV0fCVhTCVOdCVDjAACOCVNlCVGRAAAaCVIVAAA2CVKXAAF0CVMnAADoAAFMAAA4CVaRCVRjAAGcCVZlCVUXAAF0CVWVAAAUCVYnAADgAAFMAAA4CVgXCVdjAAB2CVflAAF0AAA4AAC8CVrRCVojCVldAACOCVnXAAFQAAEACVqVAAAUAAGSCVzdCVujAACOCVylCVxVAAGGAAGSAAA4AAFGAAAwCW5hCWkdCWPRCV6VAAH0CV8jAABiCWGTCV_fAAAaCWFlCWCDAAACCWEXAACwAAHMAAA-CWOXCWNfCWKZAAEOCWMlAACwAAAkAABEAABmCWjTCWcfCWTVAAA8CWVjAABiCWXZAADcCWblCWaXAAF0AABeAAAoCWejAABiCWilCWhVAAF8AAH-AAA-AAAMCW4fCWvTCWojAABiCWulCWrVAAA8CWtXAAF0AAGYAABCCW3RCWyjAABiCW2lCW1VAAF8AAICAABCAAAMAAFECW7DAAACCXJRCXIdCXHfCXATAAAaCXGXCXDjAABOCXFlAACwAAA4AAEAAAAwAABuCXTdCXSTCXRfCXQlCXPXAAF0AABeAACuAAAwAAAMAABuCaWfCYZTCX0jCXZhAABiCXvDCXkBCXdRAAIkCXfdAACUCXhXAAB2CXjVAABEAAAACXsRCXndAAAaCXpXAAB2CXrVAABEAAAACXuVAABEAAAUCXxXAAB2CXzVAABEAAAACYQBCX9hCX4VAAA8CX8XCX7lAAF0AAAgAAAACYPDCYGdCYBVAAF6CYFXCYElAAF0AAAgAAAACYOXCYLRCYKlAAF0AAAiCYNlAAF0AAAiAAAeAAFICYYdCYTRAAAaCYXXCYWlAAF0AAAiAAAeAACOCZdRCZcVCYrdCYehAAH0CYgjAABGCYqDCYpZCYkBAAE8CYoXCYnlAACwAAAiAAAeAAE6AAFICZJBCY4hCY3XCYwDAAE8CY2ZCYzlAAF8CY1jAABiAAAiAAE6AAEACY6DAAE8CZIjCZHZCZGnCZFXCZEbCZDlCZCpAAB8AAC4AACuAAAmAAEAAACAAAE6AAFICZbjCZMhAABiCZaDCZZZCZYnCZXXCZWbCZVlCZUpAAB8AADmAAFUAAAmAAEAAADoAAE6AABuAACOAAG6CaVBCaAdCZ_VCZohCZjjAABiCZnXCZmlAAF8AAAiAAAeCZwDCZvZCZsjAACUCZulAAF-AAAiAAE6CZ-jCZ9ZCZ8nCZ7XCZ6bCZ5lCZ4pAAB8AAC4AACuAAAmAAEAAACAAAE6AAFIAAG6CaUjCaDhAABiCaTDCaSVCaRXCaQZCaPnCaObCaNlCaMpAAB8AADOAAFWAAAmAAFCAAE6AAEAAAG6AAFGAAH4AAAMCbijCavRCaidCabhAABiCahDCaeXAABOCagVAABGAAAAAAAwCauBCalhAABiCatDCaoXAAG4CasTCarVAAE8AAAAAAEAAAAwAAFECbLdCa2BCazhAABiCa1DAACUAAAwCbKTCa5hAABiCbJDCbIVCbHZCbGnCbFXCbEbCbDlCbCpAAB8AAB-AACyAAAyAABeAACSAAAWAAAUAAAwAAAMCbhTCbgBCbPhAABiCbfDCbeVCbdXCbcZCbbnCbabCbZlCbYpAAB8AAB-AACyAACIAACSAACWAACKAACYAAAwAAFEAAAaAAIICkjTChafCfxHCdcBCcPRCbqdAAAaCcCFCbtjAAGcCb_hCbwDAAEcCbyXAABeCb0VAAAUCb2ZAAAWCb4nAADgCb6bAAAyCb8lAAG-Cb-pAADeAAB8CcBlAAG-AABUCcElAAG-CcOhCcHDAAEcCcNjCcKXAABeCcMVAABEAAC2AAF4AAGOCc1dCcoFCcTjAACOCclhCcWDAABuCcYXAAD2CcaVAAA2CccZAADqCcenAADoCcgbAADsCcilAAFUCckpAADmAAB8CcnlAAFUAABUCcqlAAFUCc0hCctDAABuCczjCcwXAAB2CcyVAABEAAC2AAF4AAGOCdVhCdIjCc_DCc6FAAFICc8XAAB2Cc-lAAA4AACwCdBXAAB2CdDVAABECdHlCdGFAAAiAAC2AACwCdMDCdLXAADyAABOCdUXCdRFCdQVAAAAAABGCdTlAAF0AAF4AABOCdbXCdYjAAB2CdalAAF0AABUAABMCfCDCeRhCd-FCdhXAADyCdjjAAFICdlVAABYCdxRCdoZAADaCdqbAAAqCdsnAACACdulAACuCdwpAAC4AAB8Cd9dCd0ZAADaCd2nAACACd4bAAAqCd6lAACuCd8pAAC4AAB8AABGCeAXAADyCeKRCeDdAAAaCeJjCeGlAAA4CeIVAABEAAGGAACOCeQjCeNlAAA4CePVAABEAAAUAAFQCeljCeUXAAB2CeedCeXRAAAaCebFCealAAAiAAGOCedVAABEAAAUCeiFCehlAAAiAAGOCekVAABEAAB6CfBlCe6FCepXAAF0CexRCesVAAAgCewnCevpAAHWAAEIAAFOCe5dCe0VAAAgCe4nCe3pAAHWAAEIAAFOAABMCfAdCe9RAAAaCe_XAAF0AAFQAACOAABUCfaFCfRXCfGjAAAeCfIlAAF0CfQdCfPhCfMRAAAaCfOVAAAAAADuAABUAACiCfZRCfUdAAAaCfYjCfXlAAAiAAGMAACeAAEsCfodCfdRAAAaCfnVCfgjAABECfmhCflXCfklAAF0AAF4AAEsAAFIAAAUCfwjCfrVAABECfvlCfuXAAB2AAC2AAC6AACOChDFCgiBCf_hCf-DCf3RAAEcCf5dAABuCf7jAAFICf9VAABYAABGAAAICgNdCgCjAACOCgMlCgFRAAAaCgHVAAA2CgJXAAF0CgLnAADoAAFOAABUCgbRCgQjAAGcCgalCgZpCgUXAAF0CgWVAAAUCgYnAADgAAFOAAEIAABUCghXCgejAAB2CgglAAF0AABUAABMChCDCg1hCgmjAAFICgwdCgpRAAAaCgrVAABYCgvlCguXAAF0AABeAAAoCg0lCgzXAAF0AAGYAABCChBdCg4RAAAaCg8jCg7XAAB2AABeChAlCg_XAAF0AABeAABUAAFKAAAIChJjChGXAAB2ChIVAABEAAAAChZhChQBChPXChOlAAF0AAAiAAAeChYdChTRAAAaChXXChWlAAF0AAAiAAAeAACOAAF2Ci-DCi9hChgHChflAACuAACyCiKFCh3BChkdAABuChuRChnjAAFIChtlChqVAAAUChsXAAGuAAHMAAA-ChwjAAFICh2lCh1XCh0VAAGkAABGAABOAAA-CiJdCiCRCh7jAAFICiBlCh-VAABkCiAXAACwAAHMAAA-CiEjAAFICiIlCiHVAAGkAAH-AAA-AAFECi8jCijdCiSRCiPVAABGCiRXAABOAAAACiUBAABuCiiVCihZCignCifXCiebCidlCicpAAB8AAB-AACyAAAyAABeAACSAAAWAAAUCi7BCisRCinVAAE-CirlCiqXAAGuAAAAAAAgCi6VCi5XCi4ZCi3nCi2bCi1lCi0pAAB8AAB-AACyAACIAACSAACWAACKAACYAAFEAAIIAAAcCkiHCjnFCjUBCjTlCjEdAAFUCjMRCjHVAAAUCjJXAABeCjLjAAAiAAHMCjSXCjPjAAAeCjRVAAAAAABGAACKAACyCjmlCjfXCjedCjZRAACwCjbVAAAACjdjAAAeAAH8AAEuCjlRCjkdCjjjAAAiAAHMAAEuAAEsAACyCkhlCkGBCjrdAAFUCj1RCj0hCjvXAABeCjzjCjyVAAAoAAC2AADMAAAcCkFhCkEjCkDVCkCZCkBXCkAbCj_nCj-pAAB8AAB-AAEwAACIAACKAAE2AAGiAADMAAAcCkgdCkPRCkOjCkLVAABGCkNXAABOAAC2AADMCkfhCkeXCkdVCkcZCkbbCkajCkZnCkYpAAB8AAB-AAEwAADMAAEqAAAWAAAUAAEsAAAcAAEuAACyAAAICqpfCo-DCnDhCleHCldXClAFCk3RCksdAAC8CkujAAAeCkwBAABeCkyVAAAACk0ZAACsCk2lAACuAAAkCk5lAACuCk_dCk8jAAAeCk-ZAACsAAAkAAFWClQdClDRAAC8ClFBAABuClHlAACuClPVClOZClLnAAFMClNpAAC4AAHGAAAWAAAUClaRClTBAABeClVlAACuClZVClYnAAFMAADoAAGGClclAACuAAFWAAEACmMFCl1BClidAABuClsRClrXClmjAAFIClolAAGuClqZAAAWAAAkAAEAClujAAFICl0lClzXClyVAAGkAABGAABOAABACmLRCmCdCl5VAABkCmBXCl8jAABOCl-ZAACGCmAlAACwAAAkAABmCmEjAAFICmKXCmJlCmIVAAGkAAICAABCAAEAAAAMCmoBCmnXCmQdAABuCmYRCmTlAAGuCmXVCmWjAAE-AAAiAAAgCmmjCmlVCmkZCmjnCmibCmhlCmgpAAB8AADOAAFWAAAmAAFCAAE6AAG6AAH4AAEACnCRCmxdCmwXCmtjAABOCmvlAACwAAAiAAEACnBjCnAVCm_ZCm-nCm9XCm8bCm7lCm6pAAB8AADmAAFUAAAmAAEAAADoAAE6AAG6AACOAAAMCo9XCoAHCnrjCnIFAAAeCnadCnLRAABOCnNBAAGYCnZnCnYVCnXZCnWbCnVlCnUpAAB8AAEIAAGOAAAmAAAWAAAUAAG0CnqRCndBAABeCnpVCnoZCnnbCnmlCnlnCnkpAAB8AAEIAADoAAGOAAAmAAE4AAGQAADECn_lCn2RCnvBAABeCnzFCnyVAAAAAAEWCn1dAACwAACOCn-dCn7FCn6VAAAAAAEWCn9BAAFUAAIOAADEAABUCoiRCoPFCoIdCoFjAABOCoHlAACwAABUCoOBCoLjAAFQCoNZAAAWAAFeAAFKCohjCoSdAABOCogBCofVCoeZCodnCocbCoblCoapAAB8AAEIAAGOAAAmAAFAAAE6AAG6AAFKAAF2Co8BCo7dCosFConjAACOCorlCoqVAAGGAAEWAABUCo6jCo5VCo4ZCo3nCo2bCo1lCo0pAAB8AAEIAAGOAAAmAAFAAAE6AAG6AAF2AADEAAAMAAEACqoHCppFCpWBCpVXCpERAABeCpOdCpHjAAAeCpJlAAFUCpNhCpMZAACsAAAkAABUCpQjAAAeCpUlCpTVAAAAAABGAABAAAEACpoXCpnRCpajAAAeCpglCpdVAAAACpfdAACwAAIECpmhCpldCpkZAACsAAAkAACiAABUAAAKAAEACqHBCqGXCptRAABeCp1dCpwlAAFUCp0hCpzjAAGYAAF4AAGOCqFhCqEjCqDVCqCbCqBZCqAlCp_nCp-pAAB8AADOAAEyAAFWAAE0AAAmAAFaAAIaAADEAAEACqnRCqUdCqNjCqMVAABGAAFaCqThCqSXCqRlAACwAAF4AAEAAAFICqmhCqljCqkVCqjbCqiXCqhZCqglCqfnCqepAAB8AAEeAADoAAGMAAE0AAEAAAAmAAFaAACOAABuAAAKAAAICrZDCrYhCrDjCqwHCqvlAAA4AACyCqyFAAFICq-RCq3dCq2XAABOAAEACq9BCq8XCq7VAAE-AAG6AAEAAAFECrCBCrBdAABuAAAaAAAMCrXXCrIHCrHlAACuAAA-CrWFCrRRCrQlCrNdAACwCrPBAAGuAAFEAAA-CrVdCrUBAABuAAAMAAAaAAIIAAB2AAAcCsHHCrwFCrvXCrmBCrfjAAAeCrllCriRAABeCrkdAAFUAAAaAAA-CruRCrpjAAAeCrtlCrsVAAAAAABEAAA-AAAKAAEACr-BCr9jCr8hCr3dCr2lAABCAACyCr7RCr6XAABeAAEAAAAaAAAcAADMCsGRCsFdCsEjCsDVAABGAAFaAADMAAEuAAAKAAAIC8UHC3NlCt0FCsNjAAAiCsPVAAAgCtzXCs-TCsTfAAF0Cs9JCsuLCsXDAAIeCsdBCsaRAABeCscdAAFUAABGCsfZAACsCsnRCsmbCsjdAACwCslhAAGKAABuAABWCstdCssbCsrhAAGKAAE-AABWAABGCs8hCsxDAACuCs3BCs0RAABeCs2dAAFUAABGCs7RCs6dAACwAACUAAE8AABiAABgCtyJCtbRCtCBAABeCtOhCtFDAACuCtHZAACsCtNfCtKLAAAcCtMdAACwAACUAABECtaLCtZfCtSDAAHUCtUZAACsCtYbCtXdAACwAABuAABWAABEAABiCtxdCteBAAFUCtmDCthhAACuCtlLCtkfAAHUAABEAABiCtwLCtpZAACsCtvfCtubCtthAAAcAAE-AABWAABEAAE8AABGAABIAAAECyeBCt3dAAFUCvPRCuiDCt7hAACuCuPTCt-fAAG-CuGJCuBLAAAKCuDVAAAoCuFXAABeAAAECuOjCuJVAAAoCuNLCuMbAAAyAAISAAAcAABgCufJCuaLCuTfAAHUCuVXAABeCuZjCuYVAAAoAAAEAAAGCucXAABeCueVAAAoAAAECuhXAABeAAEACu6TCulfAAG-CuxhCuqJCupLAAHoAAACCuwjCutVAAAoCuvbAAAyAAISAABgCu5LCu4JCu1VAAAoCu3XAABeAAAEAACgAAACCvKJCvBhCu-XAABeCvAVAAAoAAAECvJLCvEVAAAoCvIjCvHbAAAyAAISAAFIAAACCvOLCvNXAABeAAEAAAACCwbhCvoJCvTDAACuCvfjCveLCvbTCvYXAAFgCvaVAAEWAAAECvdfAAAcAAAaAAACCvnXCvmLCvjTAAGKCvlfAAAcAAAaAAACAAAGCwGTCvzfCvsXAAF0CvyjCvvDAAA4CvxVAABEAAAEAAAGCwFjCv2DAAA4CwELCwDVCwCZCwBnCwAXCv_bCv-pAAB8AAB-AACIAACKAACcAACmAACqAAACAABgCwafCwZjCwKDAAA4CwYVCwXLCwWZCwVnCwUXCwTbCwSpAAB8AADOAAAmAAEAAADCAAAYAAACAABIAABqAAAaCx1LCxEJCwnDCwgfAAHUCwmTCwjVAAD8CwlXAAIeAAAEAAAaCxDjCxCVCw3TCwsfAABECw2ZCw1nCw0XCwzbCwypAAB8AAEEAAEMAAEQAACAAACGCxBZCxAnCw_XCw-bCw9pAAB8AAEEAAEMAAEQAACAAACGAABkAAFICxiTCxRfCxOjCxJXAAB2CxNDCxMVAABEAAAEAAEQCxQXAAF0AAAGCxhDCxgjCxfVCxeZCxdnCxcXCxbbCxapAAB8AAB-AACIAACKAACcAACmAACqAABgAACgCx0fCxzDCxyXCxxVCxwZCxvnCxubCxtjCxspAAB8AADOAABqAAAmAADCAAAYAABIAAEAAAEYAAAaCydDCyWJCyVXCyUjCyHTCx8fAAB2CyGbCyFnCyEVCyDZCyCpAAB8AAEIAAEOAAH0AADIAABSCyTbCySfCyRnCyQVCyPZCyOpAAB8AAEIAAEOAAH0AADIAAAaAABSAABiAABMCycTCybfCyaXAAF0AABMAAAcAADEAAACC0eRCytdCyoDCyjXAACwCylhAACuCynVAAIUAAAECyqXAACwCysVAAIUAAAECzjDCywhAACuCziLCzJJCy0fAAHUCy6TCy3VAAD8Cy5XAAIeAAAECzIjCzHVCzGnCzFZCzEXCzDbCzCpAAB8AAD4AAECAAEUAADqAADoAAA2AACOCzhfCzSTCzRjCzOXAAB2CzQVAABEAAAEAACOCzgXCzfbCzenCzdVCzcZCzbjCzapAAB8AAD4AACOAAAYAABIAADoAAAmAAEAAADkAAAuC0dLC0AfCz_hCzuTCztjCzqXAAB2CzsVAABEAAAEAACOCzwJAAAcCz-XCz9bCz8nCz7VCz6ZCz5jCz4pAAB8AAD4AACOAAAYAABIAADoAAAmAAEAAABuC0cJC0LTC0KhC0JjC0GXAAFgC0IVAAEWAAAEAACOAABuC0bjC0ahC0ZVC0YnC0XZC0WXC0VbC0UpAAB8AAD4AAECAAEUAADqAADoAAA2AABuAACOAADkAAACC14DC1LTC1KXC0jfAAF0C03JC0mLAAIeC0ohAACuC02dC01bC00nC0zVC0yZC0xjC0wpAAB8AAEIAABiAAAWAAAUAADIAAEGAAAuC1JdC06hAACuC1ILC1HbC1GnC1FVC1EZC1DjC1CpAAB8AAB-AABgAAAWAAAUAACcAAEGAAAcAADkAAESC13JC1ifC1PLAAHUC1RhAACuC1hdC1gXC1fbC1enC1dVC1cZC1bjC1apAAB8AAEIAABiAAAWAAAUAADIAAEGAAESAAAuC12dC1lhAACuC11LC10jC1zVC1ynC1xZC1wXC1vbC1upAAB8AAEKAAEGAAESAAAWAADgAAAUAAGcAAEaAAAaAADUC3MLC2zJC2QhC2PXC1-TAAGKC2AfAAAcC2OdC2NVC2MZC2LnC2KbC2JjC2IpAAB8AAEKAAGcAAEGAADgAAAWAAAUAAAaAAESC2ydC2xjC2iTC2hXC2WfAAB2C2gbC2fnC2eVC2dZC2cpAAB8AAEEAAAWAAAUAACAAAEGAAESC2wfC2vVC2uZC2tnC2sXC2rbC2qpAAB8AAEEAAEGAAESAACAAAAWAAAUAAEcAAFIAABuC3LTC24fC23XAAF0AAESC3KdC3JhC3IXC3HbC3GnC3FVC3EZC3DjC3CpAAB8AAB-AABgAAAWAAAUAACcAAEGAAESAACgAADkAADUAAACC7bJC5yLC35FC3UXC3TjAAAeAABQC34jC33VC3mTC3ZDAAFaC3fBC3cRAAAUC3edAACOAACwC3hhAAEWC3lRC3kdAABGAABuAAGuC32fC3pDAADMC3vBC3sRAAAUC3udAACOAACwC3xhAAAcC31RC30dAABGAABuAAGuAAF0AAAEAAAGC5DBC4mDC4PXC3-TAAIeC4GdC4BRAABeC4DfAAEuC4FjAAGYAABQC4IRAABeC4OVC4NfC4MjAAIWAABQAAAaAAHKC4bdC4YTC4TRAAAKC4XVC4WjAAIEAAAGAAAEC4afAAEuAAF0C4lRC4eTAAAKC4kjC4jVC4ifAAH8AAF0AAAEAAAGAACwC5ChC5BjC4yTC4vdC4sXAAFgC4uVAAEWAAAEC4xVAAEWAAHKC48XC41RAABeC43dAAGYC47VC46fAAAcAAAaAAHKC5AVC4_fAAAcAAF0AAAEAABQAAHsC5xdC5aRC5RDC5MXC5JTAAIeC5LjAABOAABQC5QjC5PVAABGAAAEAAAGC5ZhC5YjC5VTAADEC5XVAABGAAHKAABQAAHsC5wXC5nDC5eTAAIeC5mfC5lVC5ihAAAcC5kjAAIWAABQAAAUAAIMC5vhC5sTC5rjAAFgAABQC5ufAAAcAAIMAAHsAAESAAH6C7ahC67DC58FC55XC54jAAAeAABQC57jAAFIAAAGC6aBC5_dAABuC6HRC6CXAABeC6GVC6FjAAE-AAAGAAAEC6ZVC6YXC6XjC6STC6NfAABEC6PnAAFMC6RpAAC4AAHIC6UnAAFMC6WpAAC4AAHIAABQAACwAAHKC66dC6jRC6eXAAC8C6ijC6hVAABGAAAEAAAGC65XC64VC6vTC6ofAADyC6uZC6rnAAFMC6tpAAC4AAHIAAAWC63fC62ZC6znAAFMC61pAAC4AAHIAAAWAAIMAAAUAAESAAH6C7LBC7KFC7BXC7AjAAAeAABQC7JVC7IjC7FRAAAUC7HdAACOAACwAAAGAAAEAAACC7ZdC7SRC7RjC7QVAABGAAHKAABQC7YFC7XVC7WXAAAAAAEsAADuAAACAAGMAAGOC8TfC7oTC7njC7kFC7hXAAAeC7jVAABEAAAEC7mVAABEAAHKAABQC8SXC7tFC7sjAAAeAABQC8BRC74hC71dC7yDAAC8C70jAABOAABQC73BAABeAAH6C8ALC7_jC78dAABOC7-BAABeAAH6AABQAAGOC8RdC8QBC8LhC8GDAABuC8KLC8JjAAGYAABQAAACC8PLC8OjAAGYAABQAAGOAADUAAFWAAEAAACyDKWFDDZBC_ghC99JC8-DC8bjAAFIC8tVC8edAABuC8gRAAAUC8sXC8nTC8kLAAFaC8mlAAGkAABQC8rfC8qlAAGkAABQAAAaAAAGC8vdAABuC89RC84TC8zLAAAKC83XC82lAAGuAABQAAAEC88XC87lAAGuAABQAAAEAABGC9gjC9NVC9CdAACOC9GTC9FLAAEWAAAIC9IRAAAUC9MfC9LLAAAcAAAIAAAaC9fLC9UTC9RRAAIOC9TXAAFgAAAEC9WdAACOC9aRC9ZXAAFQAAAEC9elC9dfAAAcAAAaAAHKAAAIC98LC9zVC9odC9lTAAGQC9nlAAGGAABQC9qRAAAUC9yXC9tfAAAcC9xTC9wlAAGKAABQAAAaAAAGC97XC96lC93TAAGKC95fAAAcAABEAABQAAAEAAAIC_BfC-gTC-JjC-CRAAGcC-EVAABEC-GdAACOC-IXAAB2AAAEC-RDC-MVAABYC-ORAAEcC-QdAABuAABGC-bVC-UdAAA2C-WRAAAUC-aXC-ZlAAF0AABQAAAGC-fXC-elAAF0AABQAAAEC_AVC-jRAAAUC-tdC-mDAABuC-ojAACOC-sXC-rlAAGGAABQAAAGC-_jC-wDAAFIC--LC-9XC-8ZC-7nC-6bC-5lC-4pAAB8AADOAAFWAAAmAADCAAAYAAEAAAAIAABqAABIC_fjC_EdAACOC_KRC_HVAAAUC_JXAAFQAAAEC_eTC_dVC_ODAAFIC_cLC_bXC_aZC_ZnC_YbC_XlC_WpAAB8AAB-AACyAACIAACcAACmAACKAAAIAACqAAAaAABgDCmLDBHJDAgDDABVC_mTAAFaC_yfC_pRAAAUC_rdAAEuC_tjAADMC_xXC_wlAAGgAABQAAAGC_4jC_1RAAAUC_3dAACOAAAaDAAXC_7RAAAUC__dC_-lAAGGAABQAAAaAAAGDAPjDAEdAACODAITDAHXAAFiAAAEDAKfAADMDAORDANXAAFQAAAEAAAaDAfXDAelDAXTDAURAAAKDAWdAAGIAABGDAdfDAaRAAGsDAcdAAEuAABGAABEAABQAAAEDBGjDAjdAACODApRDAmVAAAUDAoXAAFQAAAEDBFVDBEXDA5TDAufAABEDA4ZDA3nDA2bDA1lDA0pAAB8AAC4AACuAAA0AAHqAAHkDBDbDBCnDBBZDBAlDA_pAAB8AAC4AACuAAHkAAHqAAA0AAC8AAHyAAGEDCJfDBuTDBVjDBMRAAGcDBOdAACODBQVAABEDBUDDBTXAAB2AAAEAAHyDBddDBclDBZVAAA2DBbXAAF0AAAEAABQDBnRDBmDDBhVAAAUDBlXDBklAAF0AABQAAAEAAGEDBtDDBsXDBrlAAF0AABQAAAGAAGEDCIVDBxRAAAUDB3dDB0jAACODB2lAAGGAABQDCHjDCGDDCFXDCEZDCDnDCCbDCBlDCApAAB8AADOAAFWAAAmAADCAAAYAAEAAAFGAABqAABIDCljDCMdAACODCSRDCPVAAAUDCRXAAFQAAAEDCkDDCjTDCiVDChXDCgZDCfnDCebDCdlDCcpAAB8AAB-AACyAACIAACcAACmAACKAACqAAAaAAAwAABgDDYjDDRVDCqdAACODCsRAAAUDDQDDC_TDCwfAABEDC-JDC9ZDC8XDC7nDC6bDC5lDC4pAAB8AAEIAAGOAABSAADIAABMAAEOAAAcDDPJDDOfDDNZDDMXDDLnDDKbDDJlDDIpAAB8AAEIAAGOAABSAADIAABMAAEOAAAaAADEAAAIDDXXDDURAAFQDDWdAACOAAH0AAAEAABiDH1dDEgRDDhjDDeVAABGDDgXAABOAAAEDEDhDD6JDDzDDDmVAABkDDuTDDpLAADEDDtXDDslAACwAABQAAAEDDyXDDxlAACwAABQAAAEDD5LDD4lDD3XAACwAAAGAABQAAAIDECfDD9TAAAaDEBXDEAlAACwAABQAAAGAABgDEfLDEeDDEVJDEQVDEJfAAGiDELTAAFaDEPXDEOlAACwAABQAAAGDEUXDETlAACwAABQAAAEDEdfDEYTAAAaDEcXDEblAACwAABQAAAGAABgAAGEAABiDGQDDFbTDFaVDFHjDEmfAABEDEohAAFIDE4LDErJAAFaDE3ZDE2nDE1XDE0bDEzlDEypAAB8AAB-AACyAAAyAABeAACcAADKDFGJDFFZDFEnDFDXDFCbDFBlDFApAAB8AAEIAAGOAAAyAABeAADIAADKAAAcDFPhDFKfAABYDFOJDFNlAAGkAABQAABgDFZLDFSJAAFaDFYfDFXXDFWlAAF0AABQAAAGAABgAABiAAFYDGPJDF6fDF5VDFkLDFhjAADMDFjlAAGgAABQDFqhDFnjAAFIDFplAAGkAABQDF4jDF3ZDF2nDF1XDF0bDFzlDFypAAB8AAEIAAGOAAAyAABeAADIAADKAABiAAFYDGOjDF9hAAFIDGNLDGMVDGLXDGKZDGJnDGIbDGHlDGGpAAB8AADeAAG-AAAyAAHuAADKAABeAAFYAAGmAAGeAAAMDH0LDHTJDGwhDGvVDGmjDGXTAAEWDGZfAAAcDGlXDGkZDGjnDGibDGhlDGgpAAB8AADeAAG-AAAyAAHuAADKAABeDGofAAAcDGuTDGtXDGslAAGKAABQAAAGAAGeAAFYDHSlDHRXDHCTDHBjDG2fAAB2DHAbDG_nDG-VDG9ZDG8pAAB8AAC4AADKAAFYAAHqAAAyAAGEDHQfDHPVDHOZDHNnDHMbDHLjDHKpAAB8AAC4AAGEAAAyAAHqAADKAAFYAAEcAABeAACuDHzTDHgfDHfVDHYjAABEDHehDHdXDHclAAF0AABQAAAGAAGEAAFYDHyhDHxVDHwjDHvZDHunDHtXDHsbDHrlDHqpAAB8AAB-AACyAAAyAABeAACcAADKAABgAAFYAAAwAAAMAAAIDJrRDJkLDJjjDIwfDIJTDICDDH9JAADMDH_VAABEDIBXAAB2AAAEDIIhDIFVAABEDIHXAAB2AAAEAABuDIPJDIMDAADMDIOhAAAcAABuDIvVDIgDDIfnDIUhAACADIeZDIdXDIcbDIblDIapAAB8AADmAAFUAAAmAAEAAAAYAAFSDIuhDItZDIsnDIrXDIqbDIplDIopAAB8AADmAAFUAAAmAAEAAAFSAAAYAABuAABIDJiJDJBTDI6DDI1hAAFIDI3VAAFaDI5XAAFiAAAEDJAhDI9VAAEWDI_XAAFgAAAEAABuDJhVDJSDDJRnDJGhAACADJQXDJPZDJObDJNlDJMpAAB8AADmAAFUAADsAAFcAAD2AAFSDJghDJfXDJeZDJdnDJcbDJblDJapAAB8AADmAAFUAADsAAFSAAFcAAD2AABuAAFkAAFEAAGqDJqDDJphDJojAAFIAAGqAAFKAAAIDKDDDKCjDJ5TDJ4VDJxfAABEDJ3JDJ0LAAFaDJ2hAAFIAAFKAAFEAAFYDKBJDKAfDJ9LAADMDJ_hAAFIAAFKAAAaAAAMAAGqDKVLDKUhDKTjDKOTDKNVDKKfAABEDKMJAAEWAAFEAAFYDKSJDKRfAAAcAAAaAAAMAAGqAABuAAAIAAAS"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03234
