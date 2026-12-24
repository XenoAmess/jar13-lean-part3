module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03757MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1664, 1920, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 144, 257, 260, 264, 272, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [130], [132], [257], [513], [260], [516], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3126, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133174, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133216, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨461, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨3501, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨771, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨86, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨718, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨137734, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4264, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨49795, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨3272, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81944, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨853, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨86192, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨53427, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨151680, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨198144, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨12384, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4656, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨532534, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133680, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨532576, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533040, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2566, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨263429, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8710, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591107, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨394037, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98307, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1065606, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393270, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148144, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨541360, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279174, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8453, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278917, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065349, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨198736, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198662, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1638, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨165893, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166144, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨199168, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨263264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82307, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨2640, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83120, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨82389, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨589872, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4453, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨541157, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨57477, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98389, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨294917, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081349, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50405, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53477, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨49229, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨557157, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨165379, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨90246, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327686, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114118, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168451, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨83174, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨166403, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨86246, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨81998, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨589926, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨163941, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196656, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨307456, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨561408, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨393312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147941, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨345296, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90320, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458832, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6240, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295760, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299360, ⟨[(3,8), (4,8), (1,9), (3,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294995, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561667, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨196710, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨307715, ⟨[(3,6), (4,6), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨299619, ⟨[(1,7), (2,7), (3,8), (4,8), (2,9), (3,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84102, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434691, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨163891, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨434432, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨164656, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨401968, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨51333, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397830, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594432, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨340480, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨263760, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8784, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410320, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6198, ⟨[(2,7), (4,7), (2,8), (3,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52435, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨4710, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨327760, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328453, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100688, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨401715, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨147891, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨2387, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332131, ⟨[(1,7), (2,7), (3,8), (4,8), (1,9), (3,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332384, ⟨[(3,8), (4,8), (2,9), (3,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201216, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨263507, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8531, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410067, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100869, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102704, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4403, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨332085, ⟨[(1,7), (4,7), (2,8), (3,8), (1,9), (3,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340227, ⟨[(3,6), (4,6), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨198915, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨200963, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨397573, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148198, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨1118256, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨104501, ⟨[(1,7), (4,7), (2,8), (3,8), (3,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594179, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨541414, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨49877, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1572960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197477, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197288, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨278558, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49179, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨278600, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541979, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨279835, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨99941, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨103013, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8392, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107013, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2248, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114192, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1192, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨590504, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1114824, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨151835, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590693, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114885, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149787, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨83496, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨86568, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨90696, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065032, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540712, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168091, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨166043, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2206, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328392, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149534, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149576, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165971, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52552, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560211, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560133, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147496, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨558235, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨296091, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨50472, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨52269, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164264, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393645, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84552, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263368, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397470, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426440, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99021, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨279592, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨133288, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295987, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨82765, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3168, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51787, ⟨[(1,7), (2,7), (0,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197784, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨51528, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98712, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨149016, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨152088, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨99632, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨106832, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081800, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557480, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨295368, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542232, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨280088, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165120, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨150040, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8350, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106653, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598096, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49944, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1114525, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281112, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328093, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57672, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83243, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨90443, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064990, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197838, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨53544, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1114571, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51741, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297475, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨197973, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨590251, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨165069, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨328139, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86315, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148813, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨84299, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57885, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065757, ⟨[(1,7), (4,7), (0,8), (2,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082192, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557872, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨200856, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨279325, ⟨[(1,7), (4,7), (0,8), (2,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198808, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1081427, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557107, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1082059, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557739, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨57931, ⟨[(1,7), (2,7), (0,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50731, ⟨[(1,7), (2,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53803, ⟨[(1,7), (2,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295627, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329987, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨329880, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨100509, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393902, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85038, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165461, ⟨[(1,7), (4,7), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197035, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨152142, ⟨[(2,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨164523, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨168141, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨151885, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨397512, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bb0NAopLAJsJAFxhACITAAHjAACiAAPHAAKdAAAgAAMPAAAQAAOZAAAwAAAqAARZAAAwABNRAAUfAADyAAwFAAXDAAAOAAZBAAAiAAbVAAAkAAdnAAB2AAfXAABwAAnPAAibAADYAAklAADmAAmpAAE4AABQAAplAADmAAvdAAsbAADYAAupAAE4AABQAAAqAAyVAAAkAA0nAAB2ABKBAA3DAAAMAA5XAABwABBPAA8bAADYAA-lAADmABApAAE4AABQABDlAADmABJdABGbAADYABIpAAE4AABQAAAqABMXAABwAABkABPlAADmACFfABqFABTDAAAOABVBAAB-ABXnAAB2ABZVAAAkABhPABcbAADYABeXAABwABgpAAE4AABQABjXAABwABpdABmbAADYABopAAE4AABQAAAqACEBABtnAAB2AB5PABwdAAAcAByVAAAkAB0pAAE4AB2XAABwAB4bAADYAABQAB7XAABwACDdAB-pAAE4ACAVAAAkACCbAADYAABQAAAqAAEQACHbAADYAACkADuDACLFAAAOADBBAC0RACPfAABGACZHACSPAAAKACUdAAAgACWZAAEGACYjAACiAAAqACbZAAEGACdjAACiACfVAADsAChnAAB2ACjXAAD0ACrPACmbAAD-AColAADmACqpAAE4AABQACtlAADmACzdACwbAAD-ACypAAE4AABQAAAqAC2fAABGAC4jAACiAC6lAADmAC-ZAC9XAACyAABmADAnAAB2AACmADDlAADmADNXADGjAAAEADKRADJfAADqAACAADMZAACyAAEQADtRADsfADVHADSPAAGOADUdAAAgAAA8ADXZAAEEADZnAAB2ADbVAAGUADjPADebAAGWADgjAACiADipAAE4AABQADljAACiADrdADobAAGWADqpAAE4AABQAAAqAACAAABYADwjAACiAEqfAEXRAD0ZAAEEAEUFAD3BAAB-AD9HAD6PAAGOAD8dAAAgAAAqAD_nAAB2AEBVAAGUAEDXAADqAELPAEGbAAGWAEIlAADmAEKpAAE4AABQAENlAADmAETdAEQbAAGWAESpAAE4AABQAAAqAEWXAADqAAAUAEbFAEaBAAB-AAAMAEnZAEepAABsAEiPAEhbAAAuAABAAEmdAElbAAAuAABAAABIAEplAADmAADQAFsBAFDZAEupAABsAE6PAExHAAAWAE3RAE0FAAB4AE2bAAAuAABAAE5XAACyAABmAFARAE9FAAB4AE_bAAAuAABAAFCXAACyAABmAFFlAADmAFlRAFkFAFXPAFKHAAAGAFMnAAB2AFOdAAB0AFQVAABcAFSXAABYAFUbAABUAFWpAAE4AABQAFZnAAB2AFjdAFcVAABcAFepAAE4AFgXAABYAFibAABUAABQAAAqAADQAFrXAFqbAFpnAAA2AACmAACkAABmAFwXAFvZAACyAACUAACYAI5TAHSDAF1FAAAOAGlBAGafAF5RAAAMAF7jAADGAGDHAF-PAAAQAGAdAAEmAGCZAAAwAAAqAGFZAAAwAGHVAAAkAGJnAAHmAGLXAABwAGNlAAC4AGTPAGQbAADYAGSpAAHkAABQAGZdAGWbAADYAGYpAAHkAABQAAAqAGcRAAAMAGeXAABwAGklAGhVAAAkAGjjAACoAABmAAHGAGnXAABwAHRRAHKfAGxHAGsdAAGsAGuPAAAQAGwlAAC0AAA8AGzlAAC0AG1nAAHcAG3ZAAAwAG5jAADKAHBPAG8VAAAkAG-bAADYAHApAAHaAABQAHJdAHEVAAAkAHGbAADYAHIpAAHaAABQAAAqAHQlAHNVAAAkAHPjAACoAABkAACAAABYAHUXAABwAIERAH5fAHYlAAC0AH4FAHbBAAAiAHhHAHedAAGsAHgPAAAQAAA8AHjnAAHcAHlZAAAwAHnjAADKAHvPAHqVAAAkAHsbAADYAHupAAHaAABQAH3dAHyVAAAkAH0bAADYAH2pAAHaAABQAAAqAACQAH9FAH8BAAAiAABGAIDlAIAVAAAkAICjAACoAABgAACQAIQlAIHjAACoAIJVAAAkAIPBAIOfAINFAACAAABgAABmAAEMAI4BAI3fAI2FAIldAIWHAACIAIYPAAEcAIabAADYAIcpAACCAIeVAAAkAIgZAAAwAIijAACgAIknAACKAABQAInbAADYAI1PAIqHAAAQAIspAACCAIuVAAAkAIwZAAAwAIyjAACgAI0nAACKAABQAAA8AACQAAHGAAH0AJTDAJAXAI9jAAAEAI_VAAGGAAAsAJSlAJJBAJEfAAC4AJIRAJHjAACoAABoAADyAJLFAAAOAJRfAJQRAJPjAACoAABoAABYAAECAADiAJZXAJWZAACyAJYjAAAEAAD6AJrFAJmBAJllAJiRAJffAACAAJhjAACoAABoAJkfAACAAADyAADiAJqlAJpjAACoAABoAADiAAA6AaQHAQpPALGdAJxXAAE2AKbTAJ0hAAAcAKGfAJ3RAAAYAJ_BAJ6DAAAaAJ8FAACIAJ-lAAEoAACQAKDDAKCFAAASAABYAKFlAAEoAAH0AKQFAKJDAAASAKNRAKMBAAAGAABGAKPlAAEoAAHGAKSlAAEoAKaBAKVZAAAWAKZRAKYDAAAMAACQAAHGAACAAKxRAKefAAAYAKoBAKhFAAAGAKlhAKkDAABuAAA6AKnlAAEoAADiAKqlAAEoAKwDAKvhAKuFAACcAACAAADiAAHEAKzlAAEoALFhAK8FAK3DAACcAK7fAK6BAACIAAAMAAHGALEBAK_ZAAAWALDfALCDAABGAAA6AAHGAABYAADiALIXAAE2AOUTAMXhALMlAAFYALyFALTBALQfAAF8ALSRAAAGAAHGALVDAAASALXZAAAWALlRALafAADyALcnAAE8ALeVAAE6ALgbAAEyALijAAEiALkpAAE-AABQALxfALonAAE8ALqVAAE6ALsbAAEyALujAAEiALwpAAE-AABQAAHGAMERAL1fAADyAMDBAL4ZAAAWAL6nAAE8AL8jAAEiAL-pAAE-AMAVAAE6AMCbAAEyAABQAACAAMWfAMVBAMIZAAAWAMKDAABGAMMnAAE8AMOVAAE6AMQbAAEyAMSjAAEiAMUpAAE-AABQAABYAAHGANRFAMaDAAASAMwRAMtfAMeBAAAGAMglAAGcAMiZAAAWAMknAAGaAMmVAAE6AMobAAEyAMqjAAFwAMspAAGYAABQAMvBAAAGAABGANIBANBfAM0ZAAAWAM2VAAE6AM4nAACKAM6jAACgAM8bAAEyAM-lAACAANApAACCAABQANHlANEVAABqANGjAACoAABmAAHGANKZAAAWANQlANNVAABqANPjAACoAAEMAAH0AN_fANkRANVlAAGcANjDANYnAAGaANajAAFwANcZAAAWANepAAGYANgVAAE6ANibAAEyAABQAACQAN-BAN1DANoZAAAWANqlAAHyANsnAAHqANuVAAE6ANwbAAEyANyjAAIEAN0pAAHoAABQAN9lAN4VAABqAN6ZAAAWAN8jAACoAABgAACQAABYAOPBAOKlAODVAABqAOFjAACoAOJRAOIDAAAMAABgAABmAOORAONDAAAMAACQAAHGAOTlAOSjAACoAABkAACAAO-lAOXjAACoAOtRAOaZAAAWAOshAOlDAOeBAAHOAOgVAABqAOiFAACQAOkfAAGcAABkAOrFAOoBAAAGAOqfAAGcAACUAAAUAABoAO9hAOwVAABqAO8fAO3FAO0BAACAAO2DAACQAAAMAO7DAO6BAABGAABYAAA6AABmAABoAQohAP_FAPgRAPDBAAAGAPRfAPGnAAGaAPIjAAFwAPKZAAAWAPMpAAGYAPOVAAE6APQbAAEyAABQAPfDAPUZAAAWAPWnAACeAPYVAAE6APabAAEyAPcjAAC8APepAACSAABQAAHEAP-fAPvBAPkjAACgAPmnAACKAPoZAAAWAPqpAACCAPsVAAE6APubAAEyAABQAP9DAPyZAAAWAP0nAACeAP2VAAE6AP4bAAEyAP6jAAC8AP8pAACSAABQAAAMAAHGAQVfAQQRAQPDAQEnAAGaAQGZAAAWAQIjAAFwAQKpAAGYAQMVAAE6AQObAAEyAABQAAA6AQUBAQTDAABGAAA6AABYAQnBAQmRAQlDAQaZAAAWAQcnAAHKAQeVAAE6AQgbAAEyAQijAAIAAQkpAAHAAABQAAA6AAHGAACAAADiAWhdAQsjAAFmAT6hAR1TAQwZAAFKAQyVAAFIARURARDFAQ2BAAGEAQ4DAACcAQ6XAAF0AQ8bAAFMAQ-nAAFQARAlAAEoARCpAAFOAABQARFfAADyARRBARIXAAF0ARKbAAFMARMnAAFQAROlAAEoARQpAAFOAABQARTXAAF0AABkAR0fARlFARYBAACIARaDAACcARcnAAFQAReXAAF0ARgbAAFMARilAAEoARkpAAFOAABQARxBARoXAAF0ARqbAAFMARsnAAFQARulAAEoARwpAAFOAABQARzlAAEoAAA-AAGiASzDASeRASJBAR6FAACcAR8ZAAHQAR-VAAG2ASAXAAHUASCbAAG4ASEnAAFQASGlAAEoASIpAAFOAABQASZfASMZAAG-ASOVAAFsASQnAAFQASSlAAEoASUpAAFOASWXAAGMASYbAAG0AABQASbFAACcASdlAAEoAACAASgFAACcASilAAEoASqfASlBAABGASpZASoXAACyAABYAAEQASyXAStZAACyASxBASwnAAFQAACmAACAAABmATVfATKRAS3ZAAG-ATHFAS6BAACIAS8VAAFsAS-nAAFQATAXAAGMATCbAAG0ATElAAEoATGpAAFOAABQATJXAAGMAAAUATOFATNBAACIAAAMATUXATRlAAEoATTZAACyAADQAAA6AT1BATYlAAEoATsRATnFATcZAAB4ATenAAFQATgVAABcATiXAABYATkbAABUATmpAAFOAABQATrZATqXAACyAAA6AADQAT0XATvZAACyATzbATynAAA2AACmAACkAABmAT5XAT4ZAACyAACUAACYAVifAUfRAT-ZAAG-AUAVAAFsAUeTAUPFAUEBAACIAUGXAAGMAUIbAAG0AUKnAAFQAUMlAAEoAUOpAAFOAABQAUbDAUSXAAGMAUUbAAG0AUWnAAFQAUYlAAEoAUapAAFOAABQAUdXAAGMAABgAAAsAVBBAU4TAUzDAUkFAACIAUmZAAHwAUoVAAHuAUqnAAFQAUsXAAGIAUubAAHsAUwlAAEoAUypAAFOAABQAU1FAACIAU3lAAEoAACQAU6FAACIAU8lAAEoAVAXAU_ZAACyAAD6AABoAVDlAAEoAVdTAVYDAVTFAVIZAADkAVKnAAFQAVMVAABiAVOXAAA6AVQbAABAAVSpAAFOAABQAVXZAVWXAACyAABYAAEQAVcXAVbZAACyAAEOAAEMAVhZAVgXAACyAABoAAD6AWaTAVllAAEoAWLRAWGFAV3BAVqZAAB4AVsDAAAMAVunAAFQAVwVAABcAVyXAABYAV0bAABUAV2pAAFOAABQAWFDAV6ZAADkAV8nAAFQAV-VAABiAWAXAAA6AWCbAABAAWEpAAFOAABQAABGAWKBAWJDAAAMAACQAACAAWZXAWOZAACyAWUFAWRDAAA6AWTnAAFQAACmAWYBAWXnAAFQAACmAACAAABmAWclAAEoAWgXAWfZAACyAAD6AABoAY1FAXuBAXJfAW6TAWxhAWoDAABGAWqRAADyAWsXAAECAWuZAAEwAWwlAACAAAA8AW3XAW0jAAAEAW2ZAACyAAAqAW5lAACAAAA8AW8jAACgAXIhAXHZAXARAAB4AXCpAABsAXElAACAAXGXAACyAAA8AAAqAAAcAXtRAXMZAAB4AXghAXVDAXQTAAAMAXSXAABYAXUlAACQAAA8AXXVAABcAXfjAXaTAAEgAXcXAAAEAXelAACoAAA8AAAqAXsTAXjVAABcAXlXAABYAXnbAABUAXrjAXqlAACoAAA8AAAqAAAcAAAYAYGDAX7TAXyZAADkAX6jAX1hAAC8AX3XAAAEAX5lAACoAAA8AAAqAYFhAX-jAAC8AYEZAYBlAACQAYDXAACyAAA8AAAqAAAcAYYZAYJXAACyAYXlAYSTAYNhAAD4AYRRAYQfAAC2AABGAABuAYWfAYVRAAC2AAAMAAAaAAA8AYqTAYhhAYgjAYdXAAAEAYflAACoAAA8AAAqAYpRAYojAYlXAAAEAYnlAACoAAA8AAAqAABuAY0hAYzfAYyjAYvXAAAEAYxlAACoAAA8AAAqAAAaAAAcAZXXAY8lAY5ZAACyAY7jAAAEAAAqAY-ZAACyAZITAZDRAZCjAAAEAAAqAZHBAZGjAAAEAAAqAABWAZWhAZPBAZODAZNjAAAEAAAqAABSAZVRAZUfAZTjAAAEAAAqAACAAABWAAAcAaPlAZ6hAZlTAZcZAAD4AZgfAZfjAACoAAAqAZkBAZjjAACoAAAqAADOAZxBAZwDAZtZAZqRAAD2AZsfAABGAAAYAZvjAACoAAAqAAA6AZ5fAZ4RAZ1ZAAC2AZ3jAACoAAAqAABYAADOAaODAaHfAaEZAZ_RAAC2AaDBAaCTAADAAAAcAABYAaGjAACoAAAqAaNBAaMTAaLRAAAMAAAYAAAcAADOAADCAAA8AjmTAfFhAd0FAbdDAaiBAaXfAABGAaZRAAAMAabjAAC8AadZAADkAaflAACQAahXAAA6AABmAakZAADkAamjAAC8AaolAACQAbCPAardAAAcAatnAACeAa3RAawVAABiAayXAAA6Aa0bAABAAa2pAACSAABQAbBfAa6VAABiAa8XAAA6Aa-bAABAAbApAACSAABQAACmAbEXAAA6AbQRAbHnAACeAbPdAbKVAABiAbMbAABAAbOpAACSAABQAAAqAbcfAbTnAACeAbbdAbWVAABiAbYbAABAAbapAACSAABQAAAqAABmAcxBAb8RAbhfAADyAbjlAADoAblZAAB4AbnjAAEgAbpnAAFCAbrXAABYAbzPAbupAAFEAbwVAABcAbybAABUAABQAb7dAb2VAABcAb4bAABUAb6pAAFEAABQAAAqAcYfAb_XAAECAcBZAAEwAcDVAAEuAcFnAACKAcHjAACgAcPPAcKbAAE0AcMlAACAAcOpAACCAABQAcRlAACAAcXdAcUbAAE0AcWpAACCAABQAAAqAcgZAcbjAAD6AcdlAAD4AcfXAACyAABmAcmjAcjXAAAEAcllAACoAAHGAcqlAcpVAABqAAGiAcwXAcvbAcunAAA2AACmAACkAABmAdJZAc0lAAD4Ac2XAACyAdARAc5fAADyAc9PAc8dAAAcAAEmAc_jAAD6AAFUAdCjAAD6AdIfAdHdAdGPAAAcAAAKAAFGAABmAdhjAdMXAAAEAdOlAACoAdYRAdRfAADyAdXdAdUPAAAcAdWVAAAsAAFqAAEmAdgfAdfPAdcVAAAsAdedAAAcAAEsAAAKAAHGAdpRAdkfAADyAdoPAdndAAAcAAEmAAFSAdvfAdudAdtPAAAcAAAKAAFAAdzPAdydAAAcAAEmAAAKAeSlAd3ZAAD4Ad5XAADiAd7jAACoAeHfAeCDAd_BAABGAeBRAADyAABYAeGdAeFPAAAcAAFWAAFaAeRBAeQRAeLDAAAMAePPAeOdAAAcAAFaAAFWAABmAABkAe6BAerDAeeZAeXjAAD6AeZRAAAMAebfAABGAedXAACyAABmAegRAAAMAeifAABGAeqXAeljAAAEAepbAeonAAA2AACmAACkAAHGAe1XAeujAAAEAewZAACyAe0PAezdAAAcAAEkAAF4Ae5dAe4PAAAcAAFWAAEkAe-RAe9fAADyAACAAfEXAfBZAACyAfDjAAAEAAEQAABYAhdDAf0FAfJZAADkAfLXAAA6AfvPAfudAfVBAfQfAAAaAfSRAAAMAfUlAABSAAHGAfXlAABSAfZnAAEaAfjRAfcVAABiAfebAABAAfgjAAESAfipAABIAABQAftfAfmVAABiAfobAABAAfqjAAESAfspAABIAABQAACmAAAgAfzjAfylAACoAAH2AAHeAggBAgPfAgAZAf5lAADAAf7XAACyAf_PAf-dAAAaAAAgAAH2AgKjAgDXAAAEAgFlAACoAgJPAgIdAAAaAAAgAAH2AgOPAgNdAAAaAAAgAAHeAgRRAAAMAgbXAgUZAACyAgWjAAAEAgaPAgZVAAGGAAGiAAGOAgfjAgelAACoAAHGAABmAhCXAgtlAgkjAAAEAgmZAACyAgsPAgpVAABqAgrdAAA8AAAgAAHeAg5RAg4fAgxjAAAEAgzZAACyAg3PAg2dAAAYAAAgAAHeAACAAhBPAg8ZAACyAhAfAg_VAAGGAAA-AACAAAGyAhUfAhTRAhOlAhHZAAC2AhJjAACoAhNPAhMdAAAYAAAgAAHeAhSPAhRdAAAYAAAgAAH2AABYAhcPAhbRAhalAhZjAACoAABkAACAAABYAAH4AjTFAisBAiDRAhqfAhjXAABYAhllAACAAhpPAhodAAAYAAAgAAH2AhsXAABYAh-PAh9dAhwZAAB4AhylAABWAh0nAAB6Ah2VAABcAh4bAABUAh6jAACqAh8pAABaAABQAAAgAiClAiBjAACoAAHiAAH2AidfAiGjAACgAiYPAiXdAiKXAADOAiMZAACGAiOnAACKAiQVAACEAiSbAAB8AiUlAACAAiWpAACCAABQAAAgAicXAibZAACyAAHeAAHiAinXAigZAACyAiijAAAEAimPAilVAAGGAAGiAAGOAirjAiqlAACoAAHGAABmAjIRAjHfAi4XAixjAAAEAizZAACyAi3PAi2dAAAYAAAgAAHeAjClAi7ZAAC2Ai9jAACoAjBPAjAdAAAYAAAgAAHeAjGPAjFdAAAYAAAgAAH2AABGAjOjAjLlAACoAjNXAAAEAAH0AjSZAjRXAACyAAEMAAEOAjfXAjelAjXjAAAEAjZZAACyAjdPAjcdAAA8AAAgAAHeAACQAjlPAjklAjjjAACoAABgAACQAAFWAoehAmNDAkgFAjrjAAC8AkRdAkQPAj1BAjwRAABuAjyfAABGAj0XAADCAABmAj3XAADCAj5ZAACaAj7nAACeAkFRAj-VAACWAkAbAACOAkClAACQAkEpAACSAABQAkPfAkIVAACWAkKbAACOAkMlAACQAkOpAACSAABQAABmAAAQAkfZAkaRAkVBAAB4AkXlAACQAkZXAACyAAGkAkefAkdXAACyAAGkAAGsAAGSAlSBAk3ZAksRAkllAAD2AknXAACyAkrdAkqPAABuAAAQAAGwAkuXAACyAkwfAABGAk2dAk1jAk0lAACoAAHGAABmAAGsAlFjAk6XAAAEAk8lAACoAlEdAk_fAABGAlDRAlCPAABuAAAQAAHGAAGwAlRdAlKRAlJPAABuAAAQAlMfAABGAlQXAlPVAAGGAAGiAABmAAGSAlyXAldlAlWjAAAEAlYZAACyAlcdAlbPAAA8AAAQAAGSAlpRAlofAlhjAAAEAljZAACyAlndAlmPAAAYAAAQAAGSAACAAlxdAlsZAACyAlwfAlvVAAGGAAA-AACAAAHgAmEdAmDRAl-fAl7ZAl4lAAC2Al6PAAAYAAAQAl9PAAAYAAAQAmClAmBjAACoAABkAACAAABYAmMfAmLlAmKRAmJjAACoAAGkAABYAAGwAAHCAoLFAngBAm3RAmafAmTXAABYAmVlAACAAmZdAmYPAAAYAAAQAAGwAmcVAABcAmudAmtPAmgZAAB4AmiXAABYAmknAAB6AmmjAACqAmobAABUAmqlAABWAmspAABaAABQAAAQAmwZAAB4Am2jAmzXAAAEAm1lAACoAAGgAAGQAnRfAm6jAACgAnMdAnLPAm-XAADOAnAZAACGAnCnAACKAnEVAACEAnGbAAB8AnIlAACAAnKpAACCAABQAAAQAnQVAnPXAAGGAAGkAAGQAnfdAnaXAnVZAACyAnXjAAAEAnZVAAGGAAGiAnejAndlAACoAAHGAABmAAGsAn8fAn7RAnsXAnljAAAEAnnZAACyAnrdAnqPAAAYAAAQAAGSAn2lAnvZAAC2AnxjAACoAn1dAn0PAAAYAAAQAAGSAn6dAn5PAAAYAAAQAAGwAAAMAoEjAn_lAACoAoDdAoCXAAAEAAHEAAEmAoKdAoJZAoIXAACyAACYAACUAAEmAodXAoWdAoPZAACyAoTlAoSPAAA8AAAQAoVjAAAEAADQAoclAoZjAAAEAobZAACyAAGSAAEkAAA6AokjAohlAACoAojXAAAEAADiAooXAonZAACyAAD6AABoA9dJAtiHAqThAo2TAovdAAAgAoxPAAAQAozlAADmAo1XAABwAAA8ApmDApLPAo6FAAAOApCRAo9BAAAKAo_fAAGOApBlAADmAACAApElAADmApGXAAE2ApKfApJBAABGAABYAAHGApNdAAAgApXBApQfAABGApWRApTlAADmApVXAAD0AAA8AAAYApZFAAAOApjRApgfApdXAADqApflAADmAAA8ApilAADmAACAApllAADmAABWAp6PAppXAAE2ApxfApsRAAGOApwFApvBAAB-AAAMAAA6ApzlAADmAp5BAp4RAp3FAAAGAAA6AAHGAAHEAp8dAAAgAqQFAqHfAqABAAB-AqGRAqDXAADqAqFlAADmAAA8AAAMAqPBAqORAqLlAADmAqNXAABYAAA8AAAYAAAaAqSlAADmAABSAr3TArKDAqpdAqYFAAAOAqgfAqbBAAEmAqdRAAGsAqfXAABwAABYAqiXAABwAqklAAEoAqoRAqnBAAAMAACAAAHGAqrPAAAQAq3BAq0fAqvRAAAMAqxXAABwAqzlAAC4AAA8Aq2RAAAMAAAYAq5FAAAOArDRArAfAq9lAAC0Aq_XAABwAAA8ArCXAABwAADOArJfArIlArHXAABwAABYAABWAAAYAredArNlAAEoArVRArQfAAGsArUFArTBAAAiAABGAACQArXXAABwArdBArcfArbFAACIAACQAAHGAAH0ArgPAAAQAr0FArrRArkBAAAiArqfArnlAAC0ArpXAABwAAA8AABGArzBAryfArvXAABwArxlAACAAAA8AAAYAABuAr2XAABwAADCAspDAsMPAr7XAAE2AsLlAsEfAr_BAAC4AsBRAAGcAsDFAAAOAABYAsGFAAAOAsKBAsJRAAAKAADyAAECAADiAsodAsXBAsQfAAEmAsWRAsTlAAEoAsVXAAD0AADiAADyAsZFAAAOAslRAsgfAsdXAAGMAsflAAEoAADiAskXAsjlAAEoAACAAAECAsnlAAEoAADoAAAcAtZFAtIBAs9RAsuPAAAGAs8dAsxfAACIAs3jAs0lAAEoAs2XAABYAADiAs5lAAEoAs7XAABYAABoAAAcAtHfAtAdAACIAtGPAtDXAAE2AtFlAACAAADiAAAcAADyAtYfAtXRAtQPAtNlAAGcAtPXAAE2AADiAtWdAtTXAAGMAtVlAAEoAADiAAAcAAAMAABGAthXAtglAtdPAAE2AtfdAAEoAAAcAACQAAA6AzghAvRTAtmlAADmAucfAtpRAADyAt9FAtsBAAB-AtuXAABwAt4PAtxdAAAcAtzbAADYAt3jAt2VAAAsAAF-AAFmAt8jAt7VAAAsAAE6AAGAAuTBAuMjAuBXAABeAuDDAABGAuJPAuGdAAAcAuIVAAAsAAF-AuLVAAAsAAE6AuSdAuPPAAAcAuRXAABwAAGAAAFmAuXjAuWXAABeAABYAubPAuadAAAcAAFmAAFyAvIRAu1BAugDAAAMAuujAujXAABeAulFAAAiAurPAuodAAAcAuqVAAAsAAF-AutVAAAsAAE6Au0dAuxPAAAcAuzXAABwAAGAAAFmAvHFAu4XAABwAvCPAu7dAAAcAu9bAADYAvBjAvAVAAAsAAF-AAFmAvGjAvFVAAAsAAE6AAGAAACAAvMjAvLXAABeAAHGAvQPAvPdAAAcAAFmAAFwAw_DAwKBAvtRAvWfAABGAvYFAAAOAvalAADmAvkdAvdPAABuAvfXAAD0AvjZAvijAAEOAAGAAAAWAvsjAvnXAABeAvrnAvqVAABCAAF-AAFQAAFmAvvfAABGAwBjAvylAACwAv8dAv5PAv2FAAAOAv4XAABeAAHGAv7XAABeAAHGAwAPAv_XAABeAAHGAAAYAwJPAwIdAwFlAADmAwHbAACuAADIAAFmAAFwAwMFAAAOAwmRAwjfAwcjAwRlAACwAwTXAABeAwZPAwWdAAAYAwYVAAGiAAF-AwbVAAGiAAE6AwidAwfPAAAYAwhXAADqAAGAAAFmAwllAADmAACAAwolAADmAw-fAw1PAwudAwtbAACuAABUAw0VAwzjAwyXAABeAABYAAFmAAA-Aw9dAw8VAw7jAw6XAABeAABYAAFyAAA-AABWAACAAx3fAxcRAxDXAADqAxbFAxGBAAB-AxUPAxJdAAAYAxLlAADmAxTnAxObAAGWAxSVAxRjAAGiAAFmAAF-AAFQAxajAxXlAACwAxZVAAGiAAE6AAGAAAA6AxgFAxfBAAB-AAAMAxilAADmAxuPAxtBAxodAxnbAACuAABAAxsjAxrXAABeAAA6AAFmAAAMAx2dAx1jAx0BAxzXAABeAAA6AAAMAAH6AABSAy3BAyeRAyLFAx8lAADmAyGdAx_PAAB0AyBXAABYAyFVAyEjAAHIAAGAAAE6AyKjAyJVAAHIAAF-AAFmAyNlAADmAyXPAySdAyRbAACuAABAAyWjAyVXAABeAAA6AAFmAyddAycjAybXAABeAAA6AAH6AABSAyujAyhlAACwAypdAymPAylXAABeAAHGAyoXAABeAAHGAytPAysXAABeAAHGAAAYAy2PAy1dAyylAADmAy0bAACuAADIAAFmAAFwAzTjAzGdAy7lAACwAzFFAzAPAy_XAABeAAHEAzEnAzDXAABeAAHEAAHqAACAAzIlAACwAzSPAzRRAzQFAzPVAzOXAABeAAHEAAF-AACAAAAMAAAaAzfPAzWlAADmAzeFAzdRAzcdAzbbAACuAADEAAFmAAAMAACAAAIEA34TA1TDA0gBAz5fAzmRAAAMAzoFAAAOAzqXAABwAzslAAC4Az0PAzvdAAAaAzzjAzyVAACMAAF-AAFmAz4jAz3VAACMAAE6AAGAAz7RAAAMA0RPA0GdAz_FAAAOA0BXAABwA0FjA0ElAADaAAHGAABmA0IXAABwA0QjA0PlA0MFAAAOA0OVAADWAAFsAAHGAABmA0fjA0edA0VFAAAOA0dZA0cVA0ZXAABwA0blAADWAAHGAAE6AAAWAAAYAAFwA0iFAAAOA1MRA01fA0mlAAC0A0wdA0pPAAAYA0rXAABwA0vVA0ujAAGiAAGAAAE6A00jA0zVAAGiAAF-AAFmA03XAABwA1DdA1CjA09PA08lAADaAACAA1BVA1AlAADWAACAAAE6AABkA1LPA1KVA1JjA1IlAADWAACAAABkAAFuAADOA1QfA1PXAABwAABYA1SXAABwAABYA2JRA1qfA1XlAAC0A1pFA1aBAAAiA1kdA1dPAAAYA1fXAABwA1jVA1ijAAGiAAGAAAE6A1ojA1nVAAGiAAF-AAFmAACQA1uFA1tBAAAiAABGA1wXAABwA1-dA19BA18jA13PA12lAADaAACQA17VA16lAADWAACQAAE6AABgAABGA2IPA2HBA2GVA2FjA2ElAADWAACQAABgAAH8AABGAADCA3VBA22fA2fFA2YPA2PdAAEcA2XjA2SVAAH-A2UXAABkA2WlAACAAAF-AAFmA2eVA2bXAABwA2djAAH-AAGAAAE6A2hXAABwA2tdA2sjA2nPA2mlAADaAACQA2rVA2qlAADWAACQAAE6AABgA21PA20VA2zjA2ylAADWAACQAABgAAH8AADCA3MdA3BPA2-lA27XAAA8A29jAADaAABmA3AXAABwAAHGA3LjA3KZA3JVA3GlAADWA3IXAABwAAHGAAE6AAAWAAFwA3UPA3TVA3QlAADWA3SXAABwAAHGAAFsAAAYA3lPA3YXAABwA3kFA3jjA3edA3dlAADaAAH0A3iVA3hlAADWAAH0AAG2AAEMAABYA33dA32jA3xFA3wnA3rXAABwA3vlA3uVAADWAAE6AAH0AAHKA31lA30VAADWAAE6AACQAAIAAABuA6cDA5fPA4odA4TfA4KBA3_RAAAYA4HXA4CFAAAOA4ElAAA8A4GVAADeAADgA4JlAAC4AADiA4MRAAAYA4OFAAAOA4SlA4RXAAA8AABYAADoA4nRA4gBA4dlA4YFAAAOA4ajAAEAA4cXAAA8AABoA4fXAAD0AADiA4iFAAAOA4mXA4llAAA8AACAAAECAADyA5eVA5DRA4wBA4tXAAD0A4vlAAD8AADiA5CjA4zfAAGiA41FAAAOA5BZA5AXA4_bA4-lA49nA48pAABQAACCAAFQAACAAAE0AAECAAFKAAFmA5dfA5MBA5LjA5IXAAFeA5KlAAC4AADiAAFmA5OFAAAOA5cZA5bXA5abA5ZjA5YlA5XnA5WpAABQAAFEAAFQAADoAAFmAABUAABYAAFKAADyAAFIA6bjA5-fA5nBA5klAAC4A5mXAAFeAADiA5rRA5qVAAGiAAE6A5tFAAAOA59dA58lA57VA56ZA55XA54bA53nA52pAABQAAFEAAE8AABUAABYAAAWAAE6AADoAAAcA6aRA6HBA6GVA6DlAAD8A6FXAAD0AADiAAE6A6JFAAAOA6ZdA6YlA6XnA6WVA6VXA6UZA6TbA6SpAABQAACCAAE0AAAWAAECAAE6AAE8AACAAAAcAADyAAEiA8wBA7dFA7GPA6vdA6oRA6jfAAAYA6llAABWA6nXAABYAADiA6ufA6rXAADOA6tlAACAAADiAADyA7FVA68RA67jA60fAAGiA66ZA63lAAA-A65XAABYAADiAAFKAAFmA7EfA7DjA7AXAABkA7ClAACAAADiAAFmAADyAAFIA7cjA7PfA7KlAACAA7OVA7NXAABkAADiAADgA7bRA7adA7ZZA7UlAAEQA7YVA7XXAABYAADiAADgAAAWAAAcAADyAAEiA8LPA8EjA7ldA7klA7jXAAA8AAA6AACQA8DlA72RA71XA7qfAABmA70ZA7zVA7ybA7xnA7wpAABQAACSAAFQAABAAAFIAAFKAAA6A8CZA8BVA8AXA7_bA7-nA79pAABQAACSAAFQAABAAAA6AAFIAAFKAACQA8KXA8JdA8IlAAA8AACQAAFmAAA6A8vdA8ujA8tlA8gRA8TfA8SXAABmAAA6A8fZA8eVA8dXA8cbA8bnA8apAABQAACSAAE8AABAAAA6AAE6AAAWA8snA8rVA8qXA8pZA8obA8npAABQAACSAABAAAAWAAA6AAE6AAE8AACQAAEiAAAcA9cfA9bRA9WjA9HdA9ClA83PAAAYA85XAABmA9BZA88bAACkA9AFA8_VAAGiAAE6AAA6AAAWA9EPAAAYA9GVAAGiAADgA9TlA9SPA9LXAABmA9RFA9QZA9PVAAGiAAFIAAFKAAA6AAAcA9VVAAGiAADgA9aPA9ZdAAAYAAFmAAEiAAAMAABGBQFHBHyTBA5hA-oDA9zFA9kPAAASA9sBA9nRAAAMA9pfAABGA9rdAACcAAAYA9udAACcA9wXAAA6A9ylAACQAAA8A-FBA92fAABGA94RAAAMA9-PA97lAAFYA99XAAE2AAHGA-EdA-BXAAF0A-DlAAEoAAHGAAAYA-PPA-IlAAFYA-KXAAE2A-ORA-NfAADyAACAAABYA-ZdA-SXAAF0A-YRA-VfAADyA-XlAAEoAACAAABYA-hRA-cfAADyA-gXA-flAADiAACAAADOA-nfA-mlA-lXAADiAABYAABWAAAYA_UPA-rlAAFYA-tXAAE2A_HFA-8fA-xBAAF8A-zRAADyA-7ZA-2dAAAcA-4jAAD6A-6bAAEyAADuAAEGA_GRA-_BAAAGA_FjA_CdAAAcA_EVAAAsAAGCAADGAAHGA_TjA_ORA_LfAADyA_NZAAD6AADcA_SBA_RZAAD6AADcAABYAAACA_6dA_XXAAF0A_1FA_gBA_bRAAGEA_dfAACIA_flAAEoAAHGA_sfA_jRAADyA_rZA_mlAAEoA_ojAAD6A_qbAAFMAADuAAEGA_ulAAEoA_0RA_zjA_yVAAAsAAGCAADGAAHGA_5jA_4VAAAsAAAAAAACBAejBALfA_-RAADyBAIBBABXAABoBAFFBAElAACAAAA8BAHZAAD6AADcBAKVAAAsAADsBAXBBAOXAABoBAWRBATFBASlAADoAAA8BAVZAAD6AADcAAAYBAbFBAaZAAD6AAAoBAdXAABoAADOBA0BBAvFBAoRBAjlAADoBAlfAADyBAnXAABYAAA8BAufBArlAACABAtXAAECAAA8AAAYBAzXBAylAADiAABKAAACBA4fBA3RAADyAADwAADGBEXDBB-PBBlfBBOBBA_FAAASBBBdAAAaBBDlAAHyBBNjBBGXAACYBBIRAAAMBBKZAACUBBMpAAHoAAEUAACiBBgRBBRdAAAYBBTlAAGcBBVXAAE2BBXbAAEyBBfjBBenBBbZAACmBBdpAAGYAAEUAAB2AACiBBiFAAASBBkXAAE2AABYBBnFAAASBBzRBBqXAAE2BBsBAAAMBByjBBxZBBwlAAIKAACAAAEWAABkBB1XAAE2BB9BBB8jBB7ZBB6lAAIKAAHGAAEEAABmAABYBDQdBCvfBCOBBCDXAAGIBCFFAACIBCNjBCIRAAAMBCKZAACUBCMpAAFOAAEUAACiBCcRBCRXAAGMBCbjBCUbAAG0BCYZBCXnAACmAAB2BCapAAFOAAEUAACiBCmFBCljBCgXAAA6BCiZAAICBCkpAAFOAAEUAACiBColAAEoBCuZBCtXBCsjAAFcAACiAABYAAEIBDBRBC8FBC7jBC0BAAAMBC2XAAA6BC4ZAAICBC6pAAFOAAEUAACiBC-BAAAMBDApAAFOAACCBDPjBDOZBDFFAAICBDLBBDIXAAFcBDKlAAEoAAHGBDNlAAEoAACAAAEEAACiBEWZBD5fBDWBBDVjAACUAACiBDiRBDhjBDaXAABmBDglBDdbAACkBDfVAAGiAAByAAA8AACiBDqFBDlXAAA6BDpjBDolAADQAAA8AACiBD4lBD3VBD2XBD1bBD0jBDznBDypAABQAABaAAB2AACiAABUAABYAAByAABWBEVRBEEFBD9XAAA6BD_BAAAMBEDjBEClAADQAAA8AACiBEGBAAAMBEUXBETVBESbBERjBEQlBEPnBEOpAABQAACCAAB2AACAAACiAAB8AAByAADOAAAYAAAmBGhFBFiBBE3RBEcPAAAGBEodBEffAACIBEnjBEiXAABYBEkZAAIIBEmpAAFOAAEUAACiBE2ZBEvfBEslAACABEuXAABYAAA8BE1VBEylAAA-BE0XAABYAAA8AAByAAAmBFNfBE6dAACIBFEPBFDjBE-XAABkBFAZAAIGBFCpAACCAAEUAACiBFMZBFLjBFIXAABkBFKlAACAAAA8AACiAAAmBFXPBFQXAAE2BFWjBFVZBFUlAAIKAAHGAAEEAABmBFhdBFgjBFfZBFcXAAFcBFelAAEoAAHGAAEEAACiAAAYBGKRBGJfBF0PBFnlAAGcBFpdAAAYBFrXAAE2BFzjBFynBFvZAACmBFxpAAGYAAEUAAB2AACiBGCdBF3XAAGMBGBjBF6bAAG0BGAnBF9ZAACmBF_pAAFOAAEUAAB2AACiBGIZBGHjBGGVAAGiAAByAACiAAAmAABGBGgfBGfZBGUPBGPXAAE2BGTjBGSlAAIKAAH0AACiBGedBGdjBGcVBGZXAAFcBGblAAEoAAH0AADsAACiAABuAAEGAABGBHVXBGkPAAE2BGwdBGrfBGoRAAGMBGqlAAEoAACQBGvBBGujAAFcAACiAABGBHOBBHNZBHMjBHBRBG2fAABmBHAbBG_VBG-lBG9nBG8pAABQAACSAAB2AACQAAByAACOBHLVBHKbBHJlBHInBHHpAABQAACSAAB2AACQAACOAAByAACiAAAmBHURBHTfBHSjAABmAACiAABGAABuBHjBBHijBHdPBHclBHbZAAIKAADcAACQBHhdBHgpAAFOAACSAADCAAACBHxRBHwfBHvjBHqPBHplAAF6AACQBHudBHtlAAEoAACQAADCAAACAABGAABYBN-hBK9DBJCPBIjRBIEBBH5dAABuBH7lAAHOBH9XAAE2BIDjBIAFAAAGBICZAAEOAAAwAAA0BIQfBIHdAAAYBIJlAAGcBILXAAE2BIPjBIOVAAGiAAAkAAA0BIaFBITdAACcBIZVBIWXAAAeBIYjAAG8AAA0AAAkBIcXAAE2BIijBIhlBIgVAAF2AAAkAACAAAA0BI1FBImXAAE2BIwfBIpdAACcBIvjBIsBAABGBIuVAAG8AAAkAAA0BI0jBIzlAACQAAHGAAA0BI3XAAE2BI7fBI6BAABGAABYBJBjBJAlBI_ZAAIKAAAwAAHGAAA0BJ4dBJhRBJQBBJHFAACcBJJXAAHUBJLbAAG4BJPZBJOnAAEYAAA4AAAwBJcfBJTXAAGMBJVbAAG0BJbjBJYFAACcBJaVAAGiAAAkAAA0BJeFAACcBJglAAEoAACABJjFAACcBJvfBJmBAABGBJolAAEoBJujBJtVBJsXAAFcAABYAAAkAABEBJ3jBJylAAEoBJ2BBJ1XAAFcAAHGAACAAADKBK8jBKdRBKABBJ9XAAEMBJ_ZAAEOAAAwBKIfBKDXAABmBKHlBKGVAAGiAAAkAAA8BKOFBKLXAABgBKNlAACQAAA8BKcXBKbbBKaVBKZZBKYlBKXnBKWpAABQAACCAABOAACAAAAwAAAkAAB8AADOBKnFBKmfBKhBAABGBKjXAABgBKllAACQAAA8AAAYBKrBBKqfAABGAAAYBK7fBK6lBK5bBK4VBK3XBK2ZBK1nBK0pAABQAABaAABOAAAwAABYAAAkAABUAABWAAAYAABMBMffBL4FBLlRBLOPBLDBAAAGBLFXAAE2BLHlAAGcBLJbAAEyBLNjBLMVAAGiAAAkAAA0BLadBLRXAAGMBLTBAACIBLVbAAG0BLZjBLYVAAGiAAAkAAA0BLkjBLdXAABmBLjlBLgBAACABLiVAAGiAAAkAAA8AABMBL3BBLodAACIBLwPBLvVBLsXAAAeBLujAAHMAAA0AAAkBL2jBLzXAABkBL1lAACAAAA8AABMAAAMBMeXBMBRBL8PAAE2BL-dAAGMBMAjAABmAABMBMDPAAE2BMNdBMMBBMLbBMIjAAFcBMKlAAEoAABKAABAAAAMBMdBBMcjBMbbBMaVBMZZBMYlBMXnBMWpAABQAABIAABOAABSAAAwAAAkAABAAABMAAAMAAA6BNhBBNIFBM1RBMkPAAAGBMsdBMpjBMoVAAHSAAAkBMrXAABYAAA0BM0jBMzVBMwlAAA-BMyXAABYAAA8AAAkAABMBNHjBM-PBM5XAAE2BM9ZBM8lAAIKAAHGAAAwBNGdBNFnBNClAAEoBNEXAAFcAAHGAAHcAAAYAADKBNgXBNLPAAE2BNRdBNOjAAFcBNQlAAEoAABKBNfjBNenBNdZBNcVBNbbBNalBNZpAABQAABIAABSAABAAAAkAAAwAABOAABMAAA6BN9jBN2FBN1ZBNqPBNnlAAIKBNpXAAE2AAHEBN0dBNtlAAEoBNzRBNyVBNxXAAFcAAHEAAAkAAAMAAAaAAAwBN8XBN5PAAE2BN7dAAFcAAAaAAA6AADGBQEjBPDRBOaPBOHfBOElAAF6BOGXAABmAADiBORFBOKBAAAGBOQZBONlAAIKBOPXAAE2AADiAAAwBOTXAAE2BOZDBOYZBOXlAAIKAADiAAAwAAA6BPCdBOhfBOeXAABmBOglAAEoAADiBOxFBOmBBOlZAAIIAAAwBOolAAEoBOwDBOvZBOuVBOtXAAFcAADiAAAkAAAwAABGBO9DBO0lAAEoBO8BBO7ZBO6VBO5XAAFcAADiAAAkAAAwAACABPBBBPAXAAFcAAA6AABGAAAcBQDfBPgFBPPBBPMPBPJXAABkBPLZAAIGAAAwBPOdAACIAAAcBPfZBPWPBPTlAAIKBPVXAAE2AADiBPedBPdVBPaXAAFcBPclAAEoAADiAAAkAAAcAAAwBP4DBPrPBPmlBPlZAAIKAAAwBPqBBPpXAAE2AADiAADoBP3dBPulAAEoBP2BBP1ZBP0VBPzXAAFcAADiAAAkAAAwAADoAAAcBQCBBP9PBP8XAAE2AAA6BQBdBQAXAAFcAAA6AAAcAAAMAADyAACiBXdTBTGhBR_DBQyFBQdBBQMfAABGBQORAAAMBQYjBQRXAAA6BQTZAAD6BQXdBQWPAAAcAAAWAAG-BQcPBQbdAAAcAAFmAAFwBQrjBQgXAAA6BQilAACQBQodBQlPAAAcBQnZAAD6AAAWBQqVAAAsAAF-BQxdBQuPAAAcBQwXAAA6AAGAAAFmBREBBQ1fAABGBQ3RAAAMBQ_jBQ6ZAAD6BQ-dBQ9PAAAcAAAWAAG-BRDPBRCdAAAcAAFmAAFwBRaRBRHfAADyBRRjBRKVAAAsBRQPBRNdAAAcBRPXAABoAAFuAAE6BRZdBRUPAAAcBRYXBRXlAADiAACAAABkAAFmBRwfBRnPBRedAAAcBRmjBRhVAAAsBRllBRkXAABoAABYAAA-AAFmBRrjBRqVAAAsAAE6BRvlBRuXAADiAABYAAFyBR4jBR1dBR0XAABoAABYBR3VAAAsAAFsBR-PBR9lBR8XAADiAABYAACAAAFwBSpjBSCVAAAsBSgBBSdFBSQfBSHRAADyBSJXAABkBSPPBSMdAAAcBSOlAACAAAF-AAE6BSYRBSTlAADoBSXPBSWdAAAcAAF-AAE6BScdBSbPAAAcAAE6AAFsBSfXAABoAAAABSoRBSjfAADyBSnPBSmdAAAcAAEmAAE6AADsBTFdBSsPAAAcBTAFBS7BBS2RBSxfAADyBSzlAADoBS1XAABYAAGABS6fBS5XAAECAAGAAAFwBS_fBS-RAADyAAAKAADGBTEXBTDlAADiAABKAAACAAFmBVODBUFPBUEdBTjFBTUBBTNfAAAaBTPRAAAMBTTZBTSjAAAqAACiAAEEBTijBTXZAAAqBTdRBTafAAAYBTcpAABIAAEUBThfBTgpAABIAAEUAAEEAACiBTxfBTmBAAAaBToRAAAYBTsZBTrjAAAqAACiBTwlBTvXAAA8AABYAAEIBT_RBT0BAAAMBT-jBT3ZAAAqBT9pBT8XBT7lAAA8AACAAAEWAACCAACiBUDZBUCjAAAqAACiAAEEAAAgBVNjBUwfBULBBUKZAACUAAAWBUVRBUUZBUPXAABmBUTlBUSVAAGiAAE6AAH2AAAWBUfFBUeZBUZXAAAUBUddBUclAADQAAH2AAAgAAAWBUvdBUulBUtVBUsZBUrXBUqbBUpnBUopAABQAAGuAAB2AABUAABYAAAWAAE6AAGyAAAgBVMRBU5FBU4ZBU1XAAAUBU3lAADQAAH2AAAWBU7BAAAMBVLdBVKXBVJZBVIVBVHbBVGlBVFnBVEpAABQAACCAAB2AACAAAGoAAE6AAAWAAH4AAAgAAGOAACiBWUPBWTdBV4FBVtBBVeRBVVfAAAYBVXlAABWBVdjBVaZAAAqBVcpAABaAAEUAACiBVofBVhXAADOBVnjBVkZAAAqBVmpAACCAAEUAACiBVsZBVrjAAAqAACiAAEEBVxRBVwfAAAYAABGBV3fBV2ZBV1jAAAqAACiAAEGAABGBWSjBWFRBV8fAAAYBWEBBV_ZAAAqBWDXBWClAAA8AACQAADcAABGBWPBBWIZAAAqBWOfBWNXBWMlAAA8AACQAADcAAEEBWRZAAAqAAEGAACiAAAgBXcdBXbjBXCRBWtFBWkfBWbXAABmBWjlBWeBAACABWiZBWhVAAGiAAE6AAAWAAH2BWsBBWrZBWolAAEQBWqXAABYAAH2AAAWAABGBWxfBWwXAABmAAFWBXBBBXAXBW_ZBW-bBW9VBW8lBW7nBW6pAABQAACSAAB2AACQAAE6AAGmAAAWAAFWAABGBXaBBXZfBXKFBXHXAABkBXJlAACAAAH2BXYXBXXZBXWbBXVVBXUlBXTnBXSpAABQAACSAAB2AACQAAE6AAGmAAAWAAFWAAGOAAAKAACiAAAgBblhBZedBYXDBYWPBX1FBXuBBXlRAABuBXnfAABGBXtjBXqXAABgBXsZAAAqAAAwAADKBXwXAADCBX0jBXzZAAAqAAAwAAA0BYDRBX4BAABuBX6fAAAYBX-XBX9lAAA8AACABYCjBYBZAAAqAAAwAAA0BYRfBYGBAABGBYQXBYJlAAA8BYPjBYOVBYNZAAAqAAAwAAAkAABEAABYBYVjBYUZAAAqAAAwAADKAAAQBZdPBY-FBY1BBYmRBYdfAAAYBYflAABWBYhbAABUBYljBYkZAAAqAAAwAADMBYwfBYpXAADOBYrbAAB8BYvjBYuZAAAqAAAwAAA0BY0jBYzZAAAqAAAwAADKBY5fBY4RAAAYAAAMBY9jBY8ZAAAqAAAwAADGBZcXBZPRBZCfAAAYBZMBBZLbBZKZBZHjAAAqBZJlAAA8AABKAAAwAABABZOlAAA8AACABZbBBZabBZZZBZUjAAAqBZYfBZXlAAA8AABKAADKAAAwAABAAAAMAAA6AAAQBbkjBafDBaCRBaBVBZoBBZlXAAEMBZnZAAEOAAAwBZqfAAGiBZyFBZxPBZuXAABgBZwlAACQAAGwAAAQBaAPBZ_XBZ-bBZ9ZBZ8lBZ7nBZ6pAABQAACCAAFQAACAAAAwAAHWAAHCAAAQAAAkBaefBaLFBaGlAACQBaKVBaJXAABgAAGwAAAkBaNBAABGBadPBacVBabXBaabBaZZBaYlBaXnBaWpAABQAAHYAAFQAAHgAAAwAABUAABYAAAkAAAQAAGsBbFfBauFBatVBakRAAGiBasBBarnBaoXAABkBaqlAACAAAGwAAFQAAAMAAAkBbEPBazRBayVAAGiAAAkBbDBBbCVBbBXBbAbBa_ZBa-lBa9nBa8pAABQAAG6AAFQAAEkAAAwAABAAAA6AAAkAAAMAAAQBbjBBbiRBbRFBbQVBbLlAAA-BbPPBbOXAABYAAGwAAAQAAAkBbhPBbgVBbfXBbebBbdZBbclBbbnBbapAABQAAG6AAFQAAEkAAAwAABAAAA6AAAkAAAQAAGsAAEmAAFmBbzdBbyjBbxPBbuRBbrfAAAYBbtZAAAqAAAwBbwZAAAqAAAwAAAQAACiAAAgCPALB6NJBnmHBgPTBcIhBb7dAAAgBb9jAACiBb_PAAAQBcDRBcCZAAAwAAAqBcHfBcGZAAAwAAAqAAAYBeQdBcLjAAFmBdRDBcsfBcPBAAEmBcRRAAGsBcjFBcUPAAAQBcWVAAAkBcYXAAA6BcabAABABccZAAAwBcelAAEkBcgnAAFQBcipAAG6AABQBclVAAAkBcrlBcoPAAAQBcqXAAGwAABYAAA-BdEFBcvPAAAQBdBRBcyBAAAMBc0VAAAkBc2XAAA6Bc4bAABABc6ZAAAwBc8lAAEkBc-nAAFQBdApAAG6AABQBdDVAAAkAAGiBdGVAAAkBdQRBdJBAAAMBdLnAAFQBdPXBdOlAAGwAACAAABkAAGiBdvRBdUfAAGsBdoFBdnBBdYPAAAQBdaVAAAkBdcXAABYBdebAABUBdgZAAAwBdilAAHgBdknAAFQBdmpAAHYAABQAABGBdulBdrVAAAkBdtXAAGwAABgAACQBdxVAAAkBeLBBeKfBeDFBd2PAAAQBd4XAAHCBd6bAAHWBd8ZAAAwBd-lAACABeAnAAFQBeCpAACCAABQBeFPAAAQBeJXBeIlAAGwAACQAABgAAGiBePXBeOZAAAwAAEOAAEMBfYDBeTPAAAQBezFBeWXAAA6BekRBeZBAAAMBebbAABABedZAAAwBejjBegfAADKBeilAABKAAA8AAAqBeyfBepBBeolAACAAAA8BerbAABABetZAAAwBexjBewlAABKAAA8AAAqAAAYBe9BBe6fBe3jAADGBe5ZAAAwAAAqBe8RAAAMAAAYBfNRBfEfBfBjAADKBfDZAAAwAAAqBfMXBfLbBfIjAAA0BfKZAAAwAAAqAAB8AADOBfXfBfWlBfVbBfSjAADMBfUZAAAwAAAqAABUAABWAAAYBfaPAAAQBf8FBfvRBfifBffjAADKBfhZAAAwAAAqBfuBBflXAABYBftlBfojAABEBfqVAAAkBfsZAAAwAAAqAAA8AABGBf7BBf6fBf3XBf0jAAA0Bf2ZAAAwAAAqBf5lAACAAAA8AAAYAABuBgEBBgDXBgAjAAA0BgCZAAAwAAAqAADCBgORBgNfBgIjAADKBgMXBgLZAAAwAAAqAABgAABGAABuBknhBigDBhbPBgUdAAAgBgWjAACiBgwRBgZBAAAKBgbfAAGOBgrFBgeXAAFWBggZAAAWBgibAAGmBgkVAAE6BgmlAACQBgonAAB2BgqpAACSAABQBgvXBgulAAH2AACAAABkBhGFBhDfBg0BAABGBg2XAAFWBg4ZAAAWBg6bAAGmBg8VAAE6Bg-lAACQBhAnAAB2BhCpAACSAABQBhFXAAFWAABmBhQfBhJBAABGBhLZAAAWBhPlBhOXAAH2AABYAAEQBhaXBhTlAAH2BhZBBhWZAAAWBhYVAAE6AAGiAACAAABmBhddAAAgBh5FBhgjAACiBhuRBhlBBhkZAAEGAAAqBhtZBhofAAEEBhqXAADcBhslAACQAAA8AAAqBh4fBhxBAABGBh3ZBh0XAADcBh2lAACQAAA8AAAqAAAYBiFBBiCRBh9fAABGBh_ZAAEGBiBjAACiAAAqBiEfAABGAAAYBiVRBiMfBiJZAAEEBiLjAACiAAAqBiUXBiPjAACiBiTZBiSpAAEUAACCAAAqAADOBiffBielBiZjAACiBidZBicpAAEUAABaAAAqAABWAAAYBjqPBijjAACiBjBfBimRAAGOBi6FBi5BBiqdAAAgBisXAAH4BiuZAAAWBiwVAAE6BiybAAGoBi0lAACABi2nAAB2Bi4pAACCAABQAAAMBi8ZAAAWBjAXBi_lAAH2AADQAAAUBjnBBjeRBjVFBjGdAAAgBjIlAAGyBjKVAAE6BjMZAAAWBjOXAABYBjQbAABUBjSnAAB2BjUpAAGuAABQBjXZAAAWBjdXBjadAAAgBjclAAH2AADQAAAUBjgZAAAWBjmXBjjlAAH2BjlVAAE6AAGiAABmBjpZAAAWAACUBjsdAAAgBkOFBkBfBj0RBjxZAAEEBjzjAACiAAAqBkABBj3jAACiBj_ZBj6pAACCBj8XAAEWBj-lAACAAAA8AAAqAAAMBkNBBkMRBkJZBkGlAAEIBkIXAABYAAA8BkLjAACiAAAqAAAYAAAaBkeBBkRjAACiBkdZBkYRBkVfAAEEBkXpAAEUAABIBkcfBkbpAAEUAABIAAAYAAAqBkmfBklRBkiZAAEEBkkjAACiAAAqAAAMAAAaBlvDBlGjBkrdAAFmBlFPBkyFBkvXAAACBkxlAABKAADiBk4BBk1fAADGBk3RAAAKAADyBk-RBk7fAAFwBk9XAAGAAAECBlEfBlDlBlCXAAGAAABYAADoAADyAAAcBluVBlRBBlKRAADsBlQfBlNPAAE6BlPdAAEmAAAcAADyBlVFBlUXAAAAAABoBljfBlcRBlZdAAFsBlbPAAE6AAAcBlilBlfPAAE6BlhdAAF-AAAcAADoBltRBlsXBlnPAAE6BlrdBlqlAAF-AACAAAAcAABkAADyAAAsBm9FBmsBBmXRBmCfBl7jBl2PAAFwBl4lAACABl6XAABYAADiBl_dBl-VAAFsAAAsBmBXAABYAABoBmMPBmJjBmGlAAFyBmIXAABYAADiBmLVAAE6AAAsBmWdBmPjAAFmBmVVBmSlAAA-BmUXAABYAABoAAAsAAAcBmrfBmijBmbdAAFmBmhPBmeXAABkBmglAACAAADiAAAcBmqVBmlPAAE6BmpdBmoXAAFuAABoAAAcAAAsAADyBm8fBm7RBm0jBmxPAAFwBmzdAAFmAAAcBm6ZBm3dAAG-Bm5PAAAWAAAcAAD6AAAMAABGBnTBBnGjBnBdAAFmBnFPBnEXAAGAAAA6AAAcBnSXBnRlBnMdBnLVAAF-AAAsBnQPBnPZAAAWAAD6AAAcAACQAAA6BnlfBnkRBnbjBnYPAAFwBnadAAFmAAAcBnjXBniZBnfdAAG-BnhPAAAWAAAcAAD6AAA6AAAMAABGBv6TBpvhBnqjAACiBosRBntfAADyBoRFBn6DBnxBAAAMBn3PBn0dAAAcBn2XAAA6AAFcBn5XAAA6AAE2BoIPBn9dAAAcBoHlBoABAADoBoCZAAAwBoEVAAAkBoGXAADiAAFcAAEoBoOlBoLBAADoBoNXAADiAAE2BoQZAAAwAAIKBojBBoUZAAAwBoePBoXdAAAcBoZVAAAkBodXBoclAADiAAEoAAFcBoilBohXAADiAAE2AAIKBonPBomdAAAcAACIBorXBoqZAAAwAAIGAABkBpWPBovdAAAcBpRfBpCFBo3DBo0BAABGBo2XAAA6AAFcBpBlBo6BAACABo8ZAAAwBo-VAAAkBpAXAADiAAFcAAEoBpOBBpNlBpGDAABGBpIZAAAwBpKVAAAkBpMXAADiAAFcAAEoBpQZAAAwAAIIBpVXBpUlAADiAAEoAABmBpqfBphFBpgXBpbDAAA6BpdZAAAwBpflAADiAAIKAAE2BppBBpkZAAAwBpolBpnXAADiAAE2AAIKAAAGBpulBptXAADiAABmAAF6BsxDBrQfBqPBBp0jAADGBp8FBp3XAAA6Bp7PBp6dAAAaAAFcAAE2Bp-ZAAAwBqKPBqBdAAAaBqJlBqERAAAMBqGVAAAkBqIXAAHEAAFcAAEoBqOlBqNXAAHEAAE2AAIKBqpFBqSXAAA6BqoPBqjdBqWjAABMBqYnAABOBqaZAAAwBqcVAAAkBqebAABABqglAABSBqipAABIAABQBqnjBqmlAABKAAEoAAFcAAE2Bq9RBqsjAADKBq2PBqvdAAAYBqxnAAHcBq1lBq0XAAHGAAFcAAEoBq8XBq5ZAAAwBq7lAAHGAAIKAAE2BrPPBrIdBrBjAABMBrDVAAAkBrHlBrGXAAA8AABYAAA-BrMjBrLXAAA0AABYBrOVAAAkAAHSAAAGBr4FBrTXAAA6BrxRBrwPBrndBrYBAAAMBrajAABMBrcbAABABreVAAAkBrgZAAAwBrilAABSBrknAABOBrmpAABIAABQBrpBAAAMBrrbAABABrvjBrulAABKAAEoAAFcAAE2Br3PBr2dBr1jAABMAABmAAGMAAE2BsMRBr7BAAAMBsLdBsEPBr_jAABMBsDXBsClAAA8AACAAABkBsGVAAAkBsKXBsJjAAA0AAHMAAAeAACIBskPBsZdBsQjAABMBsYXBsTlAAA8BsXBBsWVAAAkAAGiAACAAABmBsjXBsiBBshbBsejAAA0BsgVAAAkAAGiAAG0AACIAAGMBswBBsvXBsulBstbBsqjAAA0BssVAAAkAAGiAAEyAAGcAAE2AAAGButPBt4dBs1jAABMBtVRBtMFBtJBBs6fAAAYBs8lAABWBs-bAABUBtAVAAAkBtCXAABYBtEZAAAwBtGnAABOBtIpAABaAABQBtLfAAAYAABGBtOfAAAYBtUBBtTXBtSlAAA8AACQAABgAABGBtzBBtsfBtnFBtaXAADOBtcbAAB8BteVAAAkBtgZAAAwBtilAACABtknAABOBtmpAACCAABQBtrXBtqlAAA8AACQAABgBtyXBtvlAAA8BtxVAAAkAAGiAABmBt3XBt2ZAAAwAAEOAAEMBuQRBuPFBuEfBt9jAADKBuDlBuABAACABuCXAAHGAAFcAAEoBuOBBuNlBuIjAABEBuKVAAAkBuMXAABYAAFcAAEoAABGAACcBuiBBuXfBuWFBuVlAACAAAEoAACcBuhXBugbBubjAAA0BufFBueVAAAkAAGiAACcAAG0AAGMBusFBurXBuqbBunZAAAwBupnAAA4AAEYAAG4AAHUAACcBvNRBu8FBu7XBu4fBuzjAAA0Bu1lAAHGBu3ZAAAwAAIKBu6BAABYAABGAAE2BvMXBvDfBvAjAAA0BvClAAHGAACQBvLdBvGjAAA0BvKBBvJVAAAkAAG8AABGAACcAAE2BvtBBvifBvZFBvYXBvTjAAA0BvVlAACABvXVAAAkAAF2AAE2BvhdBvcVAAAkBvgXBvfjAAA0AAG8AAAeAACcBvsdBvrlBvqXBvnjAAA0BvpVAAAkAAGiAAE2AAGcAAAYBv5dBv4lBv3XBvyjAAA0Bv2FBv1ZAAAwAAEOAAAGAAE2AAHOAABuB20hBzXDBxOFBwbXBwOBBwBRAABYBwDfAABGBwFjAAACBwLPBwIdAADCBwKlAACQAAEoBwNlAACQAAF6BwQjAAACBwWPBwTdAADCBwVpAACSAAFOBwYlAACQBwaZAADcAAIKBxNPBxCdBwlBBwgRAABuBwifAABGBwkjAACiAABmBwnZAAAmBwpjAACiBw1RBwsVAAByBwubAACOBwwlAACQBwynAAB2Bw0pAACSAABQBxBfBw4bAACOBw6VAAByBw8lAACQBw-nAAB2BxApAACSAABQAABmBxIfBxFBAABGBxHjAACiAAFcBxMRBxLlAACQAAEoAAGMAAE2ByOBBxnRBxSfAABGBxUZAAEGBxgPBxXdAABuBxZjAACiBxbVAADsBxfXBxelAAH0AAEoAAFcBxmXBxjjAACiBxllAAH0AAIKAAE2BxpfAABGBx_PBxydBxtZAAAmBxvjAACiBxxVAAByAAGiBx-XBx1jAACiBx9bBx4nAAB2Bx8ZBx7pAAEUAAFOAACmAAG0AAGMByNlByMdByLXByEjAACiByGnAAB2ByKZByJpAAEUAAGYAACmAAE2AAAYAAGcBy6RBylfBycPByTdAAAYByVjAACiByXZAAEEBybXByalAAHGAAEoAAFcBykXByfjAABmByhZAAEEByjlAAHGAAIKAAE2By5dBywPBypZAAAmByrjAACiByvXByulAAA8AACAAABkByyjAACiBy4XBy3ZBy2pAAEUAACCAAIGAABkAACIBzWPBzLdBy-ZAAAmBzGfBzBVAAByBzFlBzEXAAA8AABYAAA-BzKlBzJXAAA8AABYAACABzVfBzOjAACiBzUXBzTZBzSpAAEUAAFOAAIIAABYAACIAAAGB1xPB0gdBzbZAAAmBz5fBzeRAAAYBzwFBzvBBziXAADOBzkVAAByBzmbAAB8BzojAACiBzqlAACABzsnAAB2BzupAACCAABQAAAMBz4XBz3BBz0jAACiBz2lAAA8AADQAAAMAAA6B0dBB0SRB0LFBz-lAABWB0AVAAByB0CXAABYB0EbAABUB0GjAACiB0InAAB2B0KpAABaAABQB0RXB0OjAACiB0QlAAA8AADQAAA6B0UjAACiB0cXB0XlAAA8B0bbB0aVAAByAAGiAACkAABmB0fjAACiAACUB1CfB0xRB0kjAACiB0mZAAEEB0wFB0rBB0qlAACAAAEoB0vXB0ulAAHGAAEoAAFcAAICB03FB02BB01pAACCAAFOAAAMB05jAACiB1BBB1AXB0_ZB0-pAAEUAAFOAAICAAA6AAAMB1kBB1XRB1OFB1NlB1IZAAEIB1KXAABYB1MjAACiAAFcAAEoB1QjAACiB1WXB1VZB1UpAAEUAAFOAAICAAA6B1jXB1ajAACiB1ibB1fZB1epAAEUAAFOB1hnAAB2AACmAAG0AAGMB1wXB1vFB1ojAACiB1uRB1tZB1spAAEUAAFOAACUAAAMAACIAAGIB2LfB2KFB1_RB1-XB13BAABYB15jAABmB17ZAAEEB19lAAHGAAIKAAE2B2JXB2IBB2DjAABkB2FZAAEWB2HlAACAAAIKAAAMAAE2AAASB2jBB2SRB2RFB2QXAABYAAE2AAASB2idB2hlB2gXB2fbB2YjAACiB2anAAB2B2eZB2dpAAEUAAGYAACmAAEyAAE2AAGcAAAYB2zFB2ydB2xlB2ojAACiB2wXB2vRB2uZB2tpAAEUAAHoAACUAAAMAACYAAHyAAAaAAASB5GDB4bPB32dB3TjB2-BB27fAADGB29RAADwAADyB3EFB3BXAAACB3DlAABKAADiB3MRB3HfAAAYB3LlB3KXAAA8AAECAACAB3SlB3RfB3QXAAA8AABYAADyAADoB3nfB3cBB3ZFB3YXAADOAABoB3bZAAAoAAD6B3mXB3fRAAAYB3jFB3iZAADcAAD6B3llAAA8AADoAABoB31RB3sBB3rVAADsAAAsB30XB3xFB3wZAADcAAD6B3zlAAA8AACAAABoAADyB4aXB39FB36jAAACB38VAAAAAAAsB4TBB4IfB4HlB4CRAAHGB4EjAADGB4GVAAGCAAAsAAEoB4SRB4LZAAEGB4RlB4QjB4PbAADuAAFMAAD6AAEoAADyB4ZRB4YfB4XlAAHGAAEoAACIAAGEAAF0B5FlB5EXB4rFB4gjAAACB4mRB4jBAABYB4lZAADcAAD6B4qfB4pZAADcAAD6AADyB43fB4uRAAHGB42BB4xjAADGB41dB40VAAGCAAAsAAAcAAAGB5DBB5CRB47ZAAEGB5BdB5AjB4_bAADuAAEyAAD6AAAcAADyAAF8AAE2AAFYB58FB5rBB5iPB5ZdB5SRB5NfAAAYB5PlAABWB5RXAABYAADiB5YfB5VXAADOB5XlAACAAADiAADyB5hXB5cRAABYB5gfB5flAACAAAEoAADyAAF0B5qlB5pXB5mRAABYB5ofAACAAADyAAE2AAFYB57fB56RB51PB5wdAAAYB50XB5zlAAHGAAEoAAF0B55lB54XAAHGAAE2AAFYAAAMAABGB6MPB6FBB6EdB6DXB6ClAAA8AACQAAA6AACcB6LRB6KfB6JdAAAYAACcAABGAAAMAAASCKJHCEMhB_1TB9SDB6_BB6UfAABGB6WRAAAMB6cjB6ZPAAEiB6bdAAFmAAAYB6sdB6hlB6gVAADgAAGiB6jPAAAcB6rXB6mFAAA6B6oZAAFKB6qVAAFIAAGiAABmB6ylB6xPB6wVAADgAAGiAAAYB6-PB69XB62ZAAAWB68bB65FAAA6B67VAAE6AAGiAACkAABmAAAYB8TFB7mPB7DdAAAcB7FjAAEiB7HlAACQB7VRB7KnAAE8B7MVAAE6B7OXAAA6B7QZAAAWB7SbAABAB7UpAACSAABQB7jfB7YZAAAWB7aVAAE6B7cXAAA6B7ebAABAB7gnAAE8B7ipAACSAABQB7lXAAA6AABmB7ujB7pXAAA6B7rdAAFmB7tlAACQAAA8B8OdB7xlAACQB7_RB70ZAAFKB72VAAFIB74XAAA6B76bAABAB78nAAFQB7-pAACSAABQB8BXAAA6B8NfB8EZAAFKB8GVAAFIB8IbAABAB8KnAAFQB8MpAACSAABQAABmB8QlAACQB8SXAAA6AAA8B8rPB8WjAAEiB8kfB8ZRAADyB8bdAAAcB8dZAAAWB8jlB8gVAADgB8iXAADiAABYAAEQB8qlB8nVAADgB8pXAADiAABkAACAB9DdB8uVAAFIB84RB8xfAADyB8zjAAFmB83XB82lAADiAACAAABkB86jAAFmB9CfB89ZAAFKB9BlB9AXAADiAABYAAA-AAGiB9LRB9GfAADyB9KXB9JlAADiAACAAADOB9RfB9QlB9PXAADiAABYAABWAAAYB-QPB9VjAAEiB9zfB9YRAADyB9sBB9rFB9cdAAAcB9elAACAB9gnAAE8B9iVAAE6B9kXAAECB9mZAAAWB9obAAE0B9qpAACCAABQAAAOB9uVAAE6B9ylB9xXAADiAAD0AAD8B-LBB-IRB-HFB94dAAAcB96lAADoB98VAAE6B9-ZAAAWB-AXAABYB-CbAABUB-EnAAE8B-GpAAFEAABQAAAOB-KVAAE6AAGiB-PlB-OXAADiAAFeAAC4B_IdB-TVAAFIB-vRB-WfAADyB-oBB-nFB-aZAAFKB-cXAABYB-ebAABUB-gjAAFmB-ilAADoB-knAAFQB-mpAAFEAABQAAAOB-qjAAFmB-uXB-tlAADiAAC4AAFeB_DBB-yjAAFmB_CfB_BFB-2ZAAFKB-4XAAECB-6bAAE0B-8lAACAB--nAAFQB_ApAACCAABQAAAOAAGiB_HXB_GlAADiAAD8AAD0B_efB_LRAADyB_TBB_SFB_PXAAECB_RlAACAAAA8AAAOB_XlB_WXAADiAAD0B_dFB_cjB_bXAABoAAA8AAEAAAAOB_oBB_nRB_mFB_jlAADoB_lXAABYAAA8AAAOAAAYB_0RB_tXB_slAADiAAC4B_zFB_ylB_xVAADgAADeAAA8AAAOAAAYCCbDCBmRCAbBCAMPB_7dAABuB_9jAAIACADFCAAlAACQCACVAAE6AADWCAFnAAHKCALXCAIlAAH0CAKVAAE6AADWAABwCAaXCAPFAABYCARjAAEMCAXdCAUVAAG2CAWlAAH0AADWCAZlAAH0AADaAABwCA7fCAmdCAfPAAAYCAhVAAFsCAllCAkXAAHGAABwAADWCAyPCApjAAFwCArZAAAWCAtVAAE6CAxlCAwXAAHGAABwAADWCA2lCA1XAAHGAABwCA6XCA5jAABmAADaAAA8CBTFCBSXCBHdCBAPAADCCBCVAAH8CBEjAABgCBGlAACQAADWCBJjAABgCBPPCBMVAAE6CBOlAACQAADWCBRlAACQAADaAABwCBbPCBWVAAE6CBaXCBZjAAGAAAH-AABwCBldCBejAAFmCBkVCBjXCBilAAF-AACAAABkAAH-AAEcCCGfCCDFCCCXCB1dCBsPAADCCBuBAABGCBwVAAH8CByjAABgCB0lAACQAADWCB3BAABGCB5jAABgCB_PCB8VAAE6CB-lAACQAADWCCBlAACQAADaAABwCCFBAABGAAAiCCalCCJFAACQCCZBCCQdCCNjAAFmCCPVAAF-AAGiCCYPCCXXCCUVAAE6CCWjAAGAAAGiAABwAAAYAAAiAAC0CDPBCDOFCClRCCifCChXAABYAABwCCkXAABYAABwCC9fCC8XCCxdCCqPAADOCCsVAAFuCCujAABkCCwlAACAAADWCCzjAABkCC5PCC2VAAE6CC4lAACAAADWCC7lAACAAADaAABwCDNlCDEdCDBjAAFmCDDVAAF-AAGiCDMPCDLXCDIVAAE6CDKjAAGAAAGiAABwAAAYAAC0AAAOCD3fCD2RCDhPCDUjAAFwCDWdAAAYCDgFCDZZAAAWCDbVAAE6CDfXCDelAAHGAADWAABwAAAOCDtdCDsXCDljAABmCDnlAAHGCDrFCDqVAAFsAADWAAAOAABwCD1FCD0XCDxjAABmCDzlAAHGAADaAABwAAAOAAAMCELRCEKFCEJXCEIlCEBPCD-jAAGACEAVAAE6AACMCEHdCEEjAAFmCEGVAAF-AACMAAAaAAC4AABwAAAOAAAMCIcTCGvDCF4fCE5BCEejCETPAAIECEdlCEWFAACACEYRAAAMCEadAAFmCEcbAADEAACuAADmCEsdCErlCEiPAAAaCEkRAAAMCEmFAACACEoVAAF-CEqXAAHEAABeAACwCE4lCEvFAACACE1PCEynAAHqCE0XAAHEAABeCE3XAAHEAABeAACwCFTRCFEjCE9PAAFwCE_dAAFmCFDlCFCbAADIAACuAADmCFSlCFLdCFIPAAAYCFKXAAHGAABeCFPPCFOXAAHGAABeCFRXAAHGAABeAACwCFnFCFmlCFdPCFYdAABSCFajAAH6CFcXAAA6AABeCFjdCFgjAAFmCFiXAAA6AABeCFlbAABAAACuAADmCF3lCFudCFrjAAFmCFtVAAF-AAHICF2PCF1XCFyVAAE6CF0jAAGAAAHIAABYAAB0AADmCGURCGRFCGQlCGFPCF-dAABSCGAjAAH6CGCBAAAMCGEXAAA6AABeCGHBAAAMCGNdCGKjAAFmCGMXAAA6AABeCGPbAABAAACuAADmCGTBAAAMAAB-CGuXCGXFAAA6CGtBCGgPCGbjAAGACGflCGeVAAE6AAGiAACwCGsdCGrlCGknAAFQCGqbCGnVAAF-CGpjAAFmAAGiAAGWAADmAAAYAAB-AADqCHlBCHkFCHLRCHKlCG1fAACACG_PCG4dAABWCG6VAAA-CG8jAAFyCG-XAABYAABeCHHdCHCVAAA-CHEjAAFmCHGXAABYAABeCHJbAABUAACuAADmCHPfCHOlAACAAADmCHXjCHSdAAFmCHWPCHVXAAGAAADqAAAYCHjlCHiXCHdPCHcVAAE6AAGiCHhdCHgVAAF-AAGiAAAYAABeAACwAAAOCIDRCICfCHxjCHqPAAFwCHsdAAFmCHwlCHvbAADIAACuAADmCIBlCH4dCH1PAAAYCH3XAAHGAABeCH8PCH7XAAHGAABeCIAFCH_XAAHGAABeAAAOAACwAABGCIbfCIaFCIZlCIQdCIJjAAFmCIPXCIMnAAFQCIOVAAF-AABCAABeCIYPCIXXCIUZAAAWCIWjAAGAAAEOAAD0AABuAADmAAAOAABGCKIlCJTfCIoRCIljCIiPAAFwCIkdAAFmAAAcCInXAAHGAABeCI8BCIrFAACACI7XCIyPCIvjAAGACIxVAAE6AAAsCI6dCI5bCI2jAAFmCI4VAAF-AAAsAADYAAAcAABwCJSDCJFjCJAdAAFmCJEPCJDXAAGAAABwAAAcCJRXCJQFCJLPCJKVAAE6AAAsCJPdCJOVAAF-AAAsAAAcAAAiAABeAAAMCKHRCJ0FCJfBCJcjCJZPAAFyCJbdAAFmAAAcCJeXAABYAABeCJnjCJidAAFmCJmPCJlXAAGAAABwAAAcCJzXCJyDCJtPCJsVAAE6AAAsCJxdCJwVAAF-AAAsAAAcAABGAABeCKGBCKFXCJ8PCJ5jAAGACJ7VAAE6AAAsCKEdCKDbCKAjAAFmCKCVAAF-AAAsAADYAAAcAABwAAB-AADyAADmCNZhCL2TCLFDCKWFCKPXAAA6CKRlAACQCKVPCKUdAAAcAAEoAAE2CKoBCKZfAABGCKbRAAAMCKjPCKedAAAcCKiXCKhlAADiAAEoAAGMCKnlCKmXAADiAAE2AAGcCK0RCKrfAADyCKzdCKuPAAAcCKyXCKxlAADiAACAAAE2AACICLEPCK3dAAAcCLDfCK-jCK9lCK8XAABoAABYAAEoCLClCLBXAADiAABYAAEoAACIAAAGCLjPCLIdAAAcCLaBCLZFCLORCLNlAADoAAEoCLUfCLRXAAECCLTlAACAAAEoCLYXCLXlAADiAAEoAAGMAAAOCLifCLdRAADyCLhlCLgXAADiAAD0AAEoAAEmCL1XCLmlAADiCLufCLtFCLqBAAECCLsRAADyAAAKAAAOCL0BCLzRCLyFAABYAAAOAAGcAAC4AAE2CMkDCMRdCMQPCL9FCL8XAADCAABwCMHRCMABAABuCMCfAAAYCMGXCMFlAAA8AACAAABwCMPBCMKfAABGCMOlCMNXAAA8AABwAAC0AAAiAAAQCMjlCMcRCMbXCMWBAAH0CMYfAAHGCMaFAACQAACIAABwCMifCMfFAACQCMhBAABGAAAiAAGsAAEoCNGdCNFPCM6BCM5FCMwRCMrfAAAYCMtlAABWCMvXAABYAABwCM0fCMzXAADOAABwCM4lCM3XAAA8AABwAAC0AAAOCM-fCM9RAAAYAAAMCNERCNDXCNClAAA8AAC4AABwAAAMAAAQCNYFCNRfCNQXCNPlCNMRAAHGCNOBAACAAAAMAAEoAABwCNXBCNWRCNVXAABYAABwAAGsAAEmAAAOCO3TCOIDCN1PCN0dCNhFCNglAABSAADmCNrfCNkBAAAaCNmRAAAYCNqlCNpXAAA8AABYAADmCNzBCNuRAAAMCNyXCNxlAAA8AADmAADqAAB-AAAgCOHXCOAfCN_lCN6BAAHECN8RAAHGCN-FAAA6AAAGAADmCOGRCODFAAA6COFBAAAMAAB-AAGOAAE2COkPCOjdCOaBCOZFCOQRCOPlAABWAADmCOUfCOTlAACAAADmCOYXCOXlAAA8AADmAADqAAAOCOifCOdRAAAYCOhlCOgXAAA8AAD0AADmAABGAAAgCO2FCOvRCOulCOtXCOqfAAHGCOsBAABYAABGAAE2AADmCO1BCO0fCOzlAACAAADmAAGOAAAKAAAOCO_dCO-PCO9lCO8XAAA8AABwAADmAAAQAAAgCt-JCdbHCUGTCPPhCPKjCPHXAABoCPJZAAD6AACyCPOlCPNXAADiAAAEAACoCRhDCPkFCPTXAAA6CPbdCPWlAAEkCPajCPZZAAGSAACyAAAECPjZCPglCPfjAADQAAAECPiPAAAQAAA8AACyCQQBCP1fCPujCPpdAAEmCPrZAACUCPtXAACYAACyCP0lCPxdAAEmCPzXAAHEAAAEAACoCP3RAAAMCQHXCP-lCP7dAAGwCP9PAAAQAAAYCQGZCQFjCQCdAAGSCQEPAAAQAAAYAACoAAC2CQPjCQOZCQLdAAGSCQNPAAAQAAAYAACyAAAECQ6RCQhfCQUdAAGsCQaXCQXjAABmCQZlAAHGAACoCQgZCQfjCQeVAAGiAAGGAAAEAACyCQ5jCQodCQlVAAGQCQnXAAGkAAGGCQqPAAAQCQ4XCQ3ZCQ2nCQ1VCQ0bCQzlCQypAABQAACCAACAAAB8AACEAACKAACGAADOAACgCRYfCRXVCRGdCRFZCRAjAAGQCREXCRDlAAGgAACoAAAEAAB4CRIPAAAQCRWZCRVXCRUnCRTjCRSbCRRlCRQpAABQAABaAABWAABUAACqAAB6AABYAAB4AABcCRgXCRflCRcdAAGwCRePAAAQAAAYAACAAABYCTPFCSeBCR_XCRudCRnfAAHCCRplAAGwCRrRAABYCRtjAAGkAACoCRwRAABYCR2fCRzlAACACR1jAABkAACoCR6ZCR5PAAAQAAAYCR-lCR9PAAAQAAAYAAC2CSVlCSKRCSDdAAHgCSJZCSGfAACACSIVAAA-AAGGAACyCSMfAACACSUjCSTZCSQdAAGSCSSPAAAQAAAYAACyAAAECSdjCScZCSZdAAGSCSbPAAAQAAA8AACyAAAECS6ZCStjCSidAAGSCSqRCSpfCSmXAABmCSoVAAGiAAGGAABGCSsPAAAQAABuCS5XCS4lCSxdAAGwCS3fCS0RAAHGCS2PAAAQAABuAABGAACoAAAECTGRCTFXCTEfCS_dAAGsCTBjAABmCTDlAAHGAACoAABGAACyCTOlCTNXCTKdAAGwCTMPAAAQAABuAACyAAD2CUFjCTgdCTTZAAGSCTZRCTWfAAGsCTYXAAGkAACyCTfBCTelCTdXAAGkAACyAACQAAB4CTiPAAAQCT-BCT9XCT8ZCT7nCTyRCTpfAABmCTxVCTwbCTvlCTupAABQAACSAACQAACOAACWCT6VCT5bCT4lCT3pAABQAACSAACQAACOAACWAACeAACaAADCCUERCUDfCUCXAABmAADCAABGAABuAAC8CYohCWRDCUcFCURXCUMPAAFWCUOlAACQCUQjAABgAACoCUTlAACQCUbjCUaZCUXPAAHeCUZdAAAgAAA8AACyAAAECVEBCUpRCUkjCUhZAAEOCUjXAAEMAACyCUolCUnXAAH0AAAEAACoCUrfAABGCU7XCUylCUvPAAH2CUxdAAAgAAAYCU6ZCU5jCU2PAAHeCU4dAAAgAAAYAACoAAC2CVDjCVCZCU_PAAHeCVBdAAAgAAAYAACyAAAECVuRCVVfCVMXCVJjAABmCVLlAAHGAACoCVUZCVTjCVQPAAGOCVSVAAGiAAGGAAAEAACyCVtjCVcPCVZXAAHiCVbZAAHeAACyCVedAAAgCVsXCVrZCVqnCVpVCVobCVnlCVmpAABQAACCAACAAAB8AACEAACKAACGAADOAACgCWIfCWHXCV2PCVzlAAH2CV1jAAHiAACoCV4dAAAgCWGZCWFlCWEnCWDVCWCbCWBjCWApAABQAABaAACqAABUAABcAAB6AABWAAB4AABYCWQXCWPlCWMPAAH2CWOdAAAgAAAYAACAAABYCX7FCXQBCWvXCWefCWXPAAH4CWZRAABYCWblAACACWdjAABkAACoCWgRAABYCWmlCWjPAAH2CWldAAAgAAAYCWuZCWtjCWqPAAHeCWsdAAAgAAAYAACoAAC2CXFlCW6RCWzPAAGyCW5ZCW2fAACACW4VAAA-AAGGAACyCW8fAACACXEjCXDZCXAPAAHeCXCdAAAgAAAYAACyAAAECXPjCXOZCXJPAAHeCXNVCXMdAAAgAAA8AABqAACyAAAECXifCXhRCXYXCXVjAABmCXXlAAHGAACoCXgZCXfjCXcPAAGOCXeVAAGiAAGGAAAEAACyAAAMCXyZCXpjCXmPAAHeCXodAAAgAAAaCXxXCXwlCXtPAAH2CXvdAAAgAAAaAACoAAAECX6lCX5XCX2PAAH2CX4dAAAgAAAaAACyAADACYnZCYmXCYDPCYAjAAHeCYClAAH2AACoCYFdAAAgCYfBCYelCYdnCYURCYLfAACmCYTVCYSbCYRjCYQpAABQAABIAAESAABAAABiCYcVCYbbCYajCYZpAABQAABIAAESAABAAABiAAEaAABSCYlfCYkRCYjlAAHGAABSAAAMAAAaAAA6AADkCZ6FCZdlCY2BCYzRCYuXAABYCYyZCYxjAAEQAAAEAACyCY1fAACAAADyCZGDCY9XCY6dAAEkCY8PAAFWAAAcCZFjCZEZCZBPAAF4CZDdAAEkAAAcAACyAAAECZUZCZTRCZSfCZLXAAHGCZRjCZObAACkCZQnAACmAAA2AAAEAABGAAAMCZcjCZbRCZafCZZXAABmAACyAABGAAAMAAD6CZ5ZCZ4XCZ3jCZsfCZjBAABkCZlRAABmCZrDCZoPAAFWCZqdAAFaAAAcAAAMCZyDCZvdAAFaCZxPAAFWAAAcCZ2BCZ1RAABYAADyAABGAACoAADiAAD4CcSDCa_BCaoZCaRjCaKRCaFfCaCPAAAKCaEdAAEmAAAcCaHdAAFACaJPAAAKAAAcCaQfCaNPAAFSCaPdAAEmAAAcAADyCanXCamlCadRCaWfAAHGCaYPAAAKCacVCabdAAEsAAAcAAAsCalfCagdAAEmCakPCajVAAFqAAAsAAAcAADyAACoAAAECa-lCa9XCa0RCazjCaufAABmCawdAAFGCayPAAAKAAAcAAD6Ca8fCa5PCa4jAAFUAAD6Ca7dAAEmAAAcAADyAACyAAD4Cb1RCbafCbTZCbOjCbLlCbGXAABmCbIbAACkCbKnAACmAAA2CbNVAAGiAABqCbSXCbRlAAHGAACoAAAECbZjCbYlCbXXAABmAACyAAD4AAD6Cb0XCbzZCbyVCbxnCbwjCbpPCbolCbjdAAAqCbnbCbmpAABQAACCAAE0AACACbvbCbulCbtpAABQAACCAACAAAE0AACgAACKAAEuAAEwAAECCcRfCcQlCcPZCcOjCcNnCcMXCcFPCb-dAAAqCcEVCcDbCcCpAABQAAFEAABUAABcCcLpCcKVCcJbAABQAABUAABcAAFEAABYAAFCAAEgAAB4AADoAADyCdOBCdNZCdMjCdLlCcyPCcxXCcmRCcbfAABmCclnCcedAAAqCckVCcjbCcipAABQAACSAABAAABiAACeCcwnCcpdAAAqCcvVCcubCctpAABQAACSAABAAABiAACeAAA6CdKdCdJnCdARCc3fAACmCc_VCc-XCc9bCc8pAABQAACSAABAAAA6AABiCdIVCdHXCdGbCdFpAABQAACSAABAAAA6AABiAACeAAAcAACQAAC8AADkCdafCdZRCdYjCdXZCdWlCdVXAABmAAA6AACQAADkAAC8AAAMAABGCnDPChMdCe5FCeYXCdhlAAA8Cd3hCdkDAADCCdsfCdnBAADOCdpTAAAcCdrRAAAYAAAMCdwZCdvjAAAqAACoCd2RCdzBAABYCd1TAAAcAADAAAC2CeNTCeCBCd7fAADOCd9RAABYCeBZCeAjAAAqAACoAAC2CeEDAAA6CeIZCeHjAAAqAACoCeMRCeLfAAAYAABGAAD2CeXZCeUfCeRBAADOCeTjAAAqAACoCeWjAAAqAACoAAD4Ce0lCezZCeqTCedhAAAcCelBCegRAABWCeifAACACekjAAAqAAAECenDAABSCepjAAAqAAAECewRCetBAABWCevjAAAqAAAECeyjAAAqAAAEAACyCe4ZCe3jAAAqAAAEAACyCgBBCfqDCfZZCfITCe_hAAAcCfBfAAAaCfDjAAAqCfHXCfGlAAA8AACoAAAECfShCfLRAABuCfNjAAAqCfRXCfQlAAA8AACoAAAECfUjAAAqCfYXCfXlAAA8AACoAAAECfpXCfclAAA8CfiTCfffAAAaCfhRAAAMAAC2CfohCflRAABuCfnfAABGAAC2AAD4AACyCf2TCfthAAAcCf1jCfwZAAAqCf0lCfzXAAA8AACyAACQAAC8CgAZCf5jAAAqCf_hCf-XCf9lAAA8AACoAAAEAAC8AADkCgnfCgERAAAYCgmZCgThCgITAAAcCgSVCgRXCgQbCgNjAAAqCgPlAAA8AACoAABUAABYAABcCgfDCgeVCgXjAAAqCgdTCgcXCgblAAA8AACoAAAEAAEgAABcCglTCgkXCgjlAAA8AACQAABYAAAMAAB4Cg3TCg2jCgrhAAAcCgtZAAAqCg1RCg0pCgzlCgyXAAA8AACyAACAAABsAAB4AACgChBhCg8XCg7lAAA8AACAChAjCg_ZAAAqAACyAAAEChLDChKRChJXChIZChHlAAA8AACAAAEwAAECAADyAABGCnCjCj1hCiOfChXTChWlChTXAABoChVZAAD6AACyAAEoCiNlChoRChbXAABmChnZChiFChfBAACAChhnAACmAAFQChmDChlnAACmAAFQAAA6AACyChuFChrBAACAChtDAACQAAAMCh-BChxDAABGCh9ZCh8nCh7VCh6XCh5bCh4pAABQAAFOAABAAAA6AABiAAFQAADkCiMZCiLDCiKnCiJVCiIXCiHbCiGpAABQAAFOAABUAABYAABcAAFQAAAMAAB4AAEoCjSRCixBCiwlCiXTCiUZAAD6CiWXAABoAACyCidDCiaXAAEMCicZAAEOAACyCijFCigZAAEQCiiXAABYAACyCivZCiunCitVCisXCirbCiqpAABQAAFOAABAAAA6AABiAAFQAADkAAEoCi7TCi6FCi5lCi2XAABoCi4ZAAD6AACyAAEoAACICjBDCjAFCi_lAACQAAEoAACICjRFCjQZCjPVCjOnCjNXCjMbCjLlCjKpAABQAAFOAAEoAAHsAAGIAAFQAAHuAAHwAACICj0ZCjzVCjWTAAAsCjmFCjbDCjaXAABgAAGMCjlXCjkbCjjnCjilCjhpAABQAAFOAAEoAAFQAAG0AAGMCjyBCjxXCjwbCjvnCjulCjtpAABQAAFOAAEoAAFQAAG0AAGMAACIAAFsAAG-Cl7TCk-DCkdfCj-BCj7XAACYCj9ZAACUAACyCkclCkJRCkCXAABmCkIZCkFbAACkCkHnAACmAAA2AACyCkPFCkMZAADQCkOXAAA6AACyCkbZCkanCkZVCkYXCkXbCkWpAABQAAFOAABUAABYAABcAAFQAAB4AAEoCkpRCkmFCkhXAAA6CkllCkkZAADQAACyAAEoCkoBAAAMAACICk9ZCkuFCktXAAAUAAGMCk8BCk7VCk6nCk5XCk4bCk3lCk2pAABQAAFOAAEoAAG0AAGMAAFQAAFsAACIAAG-ClURClTFClSlClLfClEXAABmClKZClHBAACAClJnAACmAAFQAACyClRBClOZAAEQClQXAABYAACyAABGAAEoAACcClqBClbfClaFClZlAACAAAEoAACcClpZCloVClnnClmlCllpClkXCljbAABQAAG0AAGMAAFOAAEoAAFQAAFsAAG-Cl6FCl5ZCl4VCl3XCl2bCl1nCl0lClzpAABQAAFOAAEoAAFQAAG4AAHUAAG2AAHQAACcCnBZCnAVCmfRCmAfAAGiCmQFCmFBCmElAAA-AAEoCmPXCmObCmNnCmMlCmLpAABQAAFOAAEoAAFQAAFMAAF0CmeBCmdDCmcnCmbXCmabCmZlCmYpAABQAAFOAAEoAAFMAAF0AAFQAACcAACICmxFCmwfCmlBCmkXAABkAAF0CmvXCmubCmtnCmslCmrpAABQAAFOAAEoAAFQAAFMAAF0AADyCm_BCm-DCm9XCm8bCm7nCm6lCm5pAABQAAFOAAEoAAFQAAFMAAF0AACcAAGEAAFIAAFKAAFmCsndCsmXCpbTCoylCnJhAADiCnzFCnefCnNBAACACnPRAAHGCnRDAAA6CndZCncnCnbVCnabCnZjCnYpAABQAAHAAAIAAAEyAAE6AAHKAAAWCnkRCnhBAABYCnjDAAA6AABGCnmDAAA6CnynCnxZCnwjCnvpCnuVCntbAABQAAEyAAE6AAGYAAFwAAAWAAGaCoTRCn2fAAHGCoGBCn5DAAAMCoFZCoEnCoDVCoCbCoBjCoApAABQAACSAAC8AAEyAAE6AACeAAAWCoSjCoRnCoQZCoPpCoOVCoNbAABQAAEyAAE6AACCAAAWAACKAACgCoxBCokfCoXDAAHECojZCoinCohVCogbCofjCoepAABQAACSAAC8AAEyAAE6AACeAAAWCownCovjCouZCotpCosVCorbAABQAAEyAAE6AAGYAAAWAAFwAAGaAAAGCpajCpFRCo2hAABoCpEVCo5fAABmCo_FCo8DAAA6Co-BAABYAABGCpDBCpCDAAAMAACQAACAAABqCpZZCpIhAABoCpQDCpLFAAAUCpPBCpOfAACUAAGcAAAGCpYBCpXVCpWFCpVfAABkAAGcAACQAABqAAHOAAAWAACoCrZhCqgFCpzfCpkBCphlAACACpjjAABkAACoCpqlCpnRAAHGCppDAACQAAAMCpyVCpxjCpuRAABmCpwDAABgAAAMAACoAABqCqPRCp2BAABYCqADCp5lAACQCp_VCp-ZCp9jAABgAACoAAAWAABqCqOZCqNlCqMnCqLVCqKbCqJjCqIpAABQAAHoAAIEAAEyAAE6AAHqAAHyAAAWCqflCqSDAACQCqenCqdjCqcZCqbpCqaVCqZbAABQAAEyAAE6AAGYAAAWAAFwAAGaAAGcCrYDCrDRCqsBCqrZCqmlAAH0CqqVCqpjAAEMAACoAABqAAAWCq0fCqvlAAHGCqzVCqyjAABmAACoAABqCrCZCrBVCrAnCq_jCq-bCq9lCq8pAABQAACCAACAAAEyAACgAACKAAE6AAAWCrHfCrGBAABGAAAGCrXBCrWlCrVZCrUnCrTVCrSbCrRjCrQpAABQAAGYAAFwAAEyAAE6AAGaAAAWAAGcAAAGAAASCsllCsAFCrvRCrefAAHGCrgBAABYCruZCrtDCrsnCrrVCrqbCrpjCropAABQAAE-AAEiAAEyAAE6AAE8AABGAAAWCr_fCryBAACACr-ZCr9nCr8jCr7pCr6VCr5bAABQAAEyAAE6AAE-AAEiAAE8AAAWAADyCsgBCsfDCseZCsRRCsGfAAHGCsQnCsPVCsObCsNjCsMpAABQAAE-AAEiAAEyAAE6AAE8CsdfCscnCsbVCsabCsZjCsYpAABQAAE-AAEiAAEyAAE6AAE8AADyAAAWAAASCskfCsjRAAHGAAAGAAF8AAFYAAE2Ct9XCtUTCs_RCs-lCsthAADiCs3FCswBAABYCs2ZCszfAAHGCs1DAAA6AABGAAAWCs9DCs6fAAHGCs8BAAAMAACIAACcAAEoCtTfCtKBCtJlCtEDAAHECtGhAADiCtIFAACAAACcAAEoCtSFCtPhCtOlAADiAAEoCtRDAAA6AABuAAAGAAAYCt8hCtrfCtiFCthlCtaBAACACtgZCtdRAAHGCtfDAACQAAAMAAAWAAEoCtqDCtnRCtmlAAHGAAEoCtpBAABGAAAGAAASCt7RCt0BCtxDCtwlAAH0AAEoCtzFAABYAAASCt6DCt5FCt4lAACQAAEoAACIAAAaAAAYAAAcAAE2Cx6hCuzTCuaDCuVXCuEFAAA6CuKBCuHlAADiCuJjAABoAACoCuMlAADiCuQRCuPfAADyAACACuUfCuTjAABoAACoAACACuZZCuYjAAD6AAAEAACyCuuXCudlAADiCunBCumFCuhfAAECCujRAABYCuljAABoAACoAAAOCutfCuqRAADyCusjAABoAACoAAC4CuyjCuxVAAAsAAGGAAAECwbDCwaXCvrRCvglCu5BAAH0Cu7fAAHGCu9FAACQCvPdCvObCvBPAAA8CvNHCvMpCvLVCvKZCvJjCvInAABQAACKAACgAAAwAAAkAACCAAAQAADYCvfHCvePCvdbCvcpCvbVCvaZCvZjCvYnAABQAACKAACgAAAwAAAkAACCAADYAAEcAACICvqjCvpVCvkBAAEMCvmfAABmCvoFAABgAACAAAAkAACoCv3fCv0FCvvlAACQCvzVCvyjAABgAACoAAAkCv2BAABGAAAiCwZlCv6FAACQCwYBCwTHCwSnCwRZCwQjCwJPCwCdAAAqCwIVCwHbCwGpAABQAAHaAADYAAAkCwPVCwObCwNpAABQAAHaAADYAAAkAADKAAAwAAHcCwXdCwWPAAA8AAAQAAGsAAAiAAC0AABwCx5FCxKBCxJXCwgRAABYCwofCwjlAACACwnVCwmjAABkAACoAAAkCxCHCxBlCxAnCw_ZCw-jCw3PCwwdAAAqCw2VCw1bCw0pAABQAAHaAADYAAAkCw9VCw8bCw7pAABQAAHaAADYAAAkAADKAAAwAAHcAAC0CxIdCxHPCxGlAAA8AAC0AAAQAAGsAABwCxWfCxVRCxUXCxPlAAHGCxTVCxSjAABmAACoAAAkAABwAAAMCx4RCx3jCxwHCxvZCxuVCxtnCxsXCxrlCxmPCxhdAAAqCxlbCxkpAABQAAHkAADYCxqbCxppAABQAAHkAADYAAC4AABwAAHmAAAkAAAwCx2PCx1dCx0ZAAAqAAAwAAEmAAAQAADGAAAMAAAOC1kTCz_DCz-jCzFfCyEBCyBXAACYCyDZAACUAACyCyuZCytlCyORCyJXAABmCyLbAACkCyNnAACmAAA2CyQFAADQCyePCydnCyUdAAAqCycVCybpCyaXCyZbAABQAABUAABYAAE4AABcAAB2CysHCyrnCyqdCypVCyoXCynbCympAABQAAE4AABUAABYAABcAAB0AAB2AAAGAADmCzEpCy5PCy0RCyzXAABmAACyCy4FCy3bAABAAAAuAAB4CzDHCy-RCy9XAABmAACyCzCFCzBbAABAAAAuAAB4AAAWAABsCzZRCzWFCzLZCzKlAADQAADmCzVpCzSPCzPdAABICzRbAABAAAAuCzUbAABAAAAuAABsCzYBAAAMAAB-Cz9ZCzeFCzdXAAAUAADqCz8BCz3HCz2nCz1VCz0XCztPCzslCzndAAAqCzrbCzqpAABQAAE4AAGWAADmCzzbCzylCzxpAABQAAE4AADmAAGWAADqAAGUAAB2Cz7PCz6dAAAqAAAgAAGOAAB-AAEEAACiC1jFC0uBC0tlC0kXC0FRAABYC0HfAACAC0fHC0eZC0dnC0cVC0VPC0UjC0PdAAAqC0TbC0SpAABQAAE4AAGWAACiC0bbC0ajC0ZpAABQAAE4AACiAAGWAAGUAAB2AAEEC0jPC0idAAA8AAAgAAGOC0sjC0pRC0oZAAEQAACyC0rfAACAAADqAAAEAADmC08RC07fC06jC05lC02ZC01nAACmAAB2C04XAABmAACyAADmAACiAABGC1ifC1ZHC1YZC1XjC1WVC1VnC1UXC1NPC1MlC1HdAAAqC1LbC1KpAABQAAE4AAD-AADmC1TbC1SlC1RpAABQAAE4AADmAAD-AAD0AAB2AADsAACiAAEGC1hPC1gdC1fZC1ejAAAqAACiAAEGAAAgAAAKAABGAAAOC3mjC3fHC3eZC2jRC2ilC1tfC1sbAACkAADYC2JFC1wBAAEQC2InC19PC18XC11dAAAqC17pC16VC15bAABQAADYAAAkAAE4AABwC2HdC2GVC2FpC2EXC2DbAABQAADYAABwAAE4AAAkAAAcAAB2C2hDC2gBC2fnC2eVC2XPC2WXC2RdAAAqC2VbC2UpAABQAAE4AADYAABwC2dbC2cXC2bpAABQAAE4AABwAADYAAAkAAB2AAB-AAAOAADmC3dfC3CFC3BVC3AnC2rBC2qXAABkAABwC2_DC2-XC23PC22lC2xdAAAqC21bC20pAABQAAE4AADYAADmC29bC28lC27pAABQAAE4AADmAADYAABwAAAMAAB2AAAkC3cDC3bBC3aVC3ZnC3YXC3RPC3QlC3LdAAAqC3PbC3OpAABQAAE4AADYAADmC3XbC3WlC3VpAABQAAE4AADmAADYAABwAAB2AAAkAAAiAAAOAADyAAAwC3ldC3kPC3jZAAAqAAAwAAAQAAAgAACi"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

#print axioms checked_033

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03757
