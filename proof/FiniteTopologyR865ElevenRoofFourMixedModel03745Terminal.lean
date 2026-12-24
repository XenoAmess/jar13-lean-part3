module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03745MaskWindow011

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1920, 1408, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[130], [40, 80, 528, 544, 1040, 1056], [257], [132], [513], [260], [258], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3174, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263253, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨166, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨3464, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137608, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397704, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12680, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397968, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨12480, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12944, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12805, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨532672, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052864, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532582, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50760, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨99936, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨631392, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4424, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨168216, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168448, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨532565, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133712, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨4688, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨533072, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82736, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨198192, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147528, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨159880, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589920, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨163920, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨909, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2440, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263560, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99112, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8584, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99214, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨3157, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133205, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101894, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111110, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9408, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100870, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102048, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165376, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨101024, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166400, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨107014, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458758, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279624, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨196806, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278557, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164680, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨278664, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103110, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨590022, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨327686, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100038, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1114118, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84230, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49176, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨86470, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨90374, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83398, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨166168, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨82062, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149760, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨8848, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82838, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨133448, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨98454, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨148304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨52624, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨61840, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1102224, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51600, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85395, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85408, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541952, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨279808, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨425989, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨393301, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560272, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295056, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394061, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81947, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨410373, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558592, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296448, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨557136, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1081488, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263685, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2565, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589907, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨327827, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165893, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82691, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1114259, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541520, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨197928, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨279440, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81960, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1065872, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540744, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065096, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198662, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49195, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨165163, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨149550, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3374, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163939, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114272, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133222, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50512, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨53584, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨57744, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2350, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199171, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨150059, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨133731, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨198952, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨295816, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082248, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557896, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨8709, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4805, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨57992, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53832, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨149533, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8867, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295075, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1635, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1081507, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4707, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨557155, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨294917, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107168, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103008, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1733, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1081349, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557253, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200987, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197915, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨198939, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨3357, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2333, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328587, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165942, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279301, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279459, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115019, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590667, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨83531, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨86603, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨90763, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065891, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541539, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199216, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨50531, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53603, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57763, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨150040, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨3638, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49293, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2614, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83296, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨86368, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨90528, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065733, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541637, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨50629, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53701, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57605, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196691, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨198816, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8494, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295726, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198803, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57902, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278574, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294966, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3747, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149640, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57654, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081398, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065006, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082158, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106782, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8477, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328800, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨393318, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84619, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2723, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280832, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨84384, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330288, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨591144, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329000, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨330024, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨164037, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨591363, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨329219, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨591131, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨328987, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨328787, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83283, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨198030, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1118304, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨12390, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165261, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨281131, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨281112, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨84510, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330243, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨85070, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149016, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨166051, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51619, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1064989, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297472, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1572966, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263470, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296235, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨565528, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨296216, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨148421, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨148323, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨197451, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨532808, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296035, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨296016, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨51461, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51510, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101462, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100638, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297240, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨149133, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149035, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨198294, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨8758, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065782, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51848, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51758, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90654, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263843, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52301, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279350, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263734, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263453, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166032, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297259, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BdaPAr_NAcaTAJLJACufABbRAAIHAAAQAAKdAAAgAAMVAAA6AAOjAABWAA0LAARhAAA-AAhFAAUBAAAOAAWbAACmAAYpAADWAAaXAABKAAclAADIAAeZAABGAAgnAADUAACQAAxDAAkBAAAAAAmZAABGAAonAADUAAqXAABKAAsbAACmAAulAADIAAwpAADWAACQAAzlAADIAAB6ABIFAA3BAAAOAA5ZAABGAA7nAADUABHhAA-DAACsABAXAABKABCbAACmABElAADIABGpAADWAACQAADsABYDABLZAABGABNnAADUABXhABQlAADIABSpAADWABUXAABKABWbAACmAACQAADsABaXAABKAAD8ABdVAAA6ABfjAABWACtdABiHAACWACILABlhAAA-AB1FABoBAAAOABqbAACmABspAADWABuXAABKABwlAADIAByZAABGAB0nAADUAACQACFDAB4BAAAAAB6ZAABGAB8nAADUAB-XAABKACAbAACmACClAADIACEpAADWAACQACHlAADIAAB6ACshACbFACMBAAAOACODAACsACQZAABGACSnAADUACUXAABKACWbAACmACYlAADIACapAADWAACQACdbAACmACrDACgBAADCACiXAABKACkpAADWACmZAABGAColAADIACqnAADUAACQAAGGAADoAACkAGEBACxFAAAOAETDADchAC1LAAAAAC_HAC4RAAAQAC6dAADMAC8VAAA6AC-jAAGCAACkADBVAAA6ADDjAAGCADFZAABGADHnAADcADRRADKlAADeADMpAADkADOXAABKADQbAACmAACQADbdADUXAABKADWbAACmADYlAADeADapAADkAACQAACkADeXAABKAD0RADhHAAAQADjLAAAAADzdADmVAAA6ADobAACmADqpAADuADsjAACuADuZAABGADwlAADqADynAADmAACQAADsAD2VAAA6AEMdAD5bAACmAEFHAD8ZAABGAD-jAABQAEAnAADwAEClAACEAEEpAADyAACQAEHLAAAAAELjAEKlAAAMAAGyAADoAEOLAAAAAESjAERlAAAMAAC-AACiAEVXAABKAFRRAEYHAAAQAEudAEbVAAA6AErhAEeLAABMAEgbAACmAEipAADuAEkjAACuAEmZAABGAEolAADqAEqnAADmAACQAEtjAACuAAD0AFIhAE_LAEyVAAA6AE0ZAABGAE2nAABUAE4jAAEAAE6bAACmAE8lAAD2AE-pAAEEAACQAFBbAACmAFHlAFEVAAAIAFGjAAAMAAD8AAGOAFQlAFLVAAAIAFNZAABGAFPjAAAMAAD0AACKAFllAFUVAAAIAFidAFXHAACEAFhLAFahAAD2AFcZAABGAFebAACmAFgjAAAMAAD0AAD-AFkjAAAMAACiAGDhAGCdAFpbAACmAF1LAFspAAEEAFujAAEAAFwnAABUAFyVAAA6AF0ZAABGAACQAGBHAF4pAADyAF6VAAA6AF8ZAABGAF-jAABQAGAnAADwAACQAAEQAAGqAACKAGGXAABKAHuRAGvdAGKHAAAQAGMlAADqAGuFAGfhAGQLAABMAGSDAACoAGUbAACmAGWVAAA6AGYpAADuAGaZAABGAGcjAACuAGenAADmAACQAGhbAACmAGjpAADuAGlVAAA6AGtDAGoZAABGAGqjAACuAGsnAADmAACQAADCAAE2AGxbAACmAHHlAG0VAAAIAG2jAAAMAHGFAG_hAG6LAAD2AG8DAACKAG-HAAAQAAD4AHBHAAAQAHFDAHELAAASAADsAADCAADgAHtFAHmhAHXLAHMpAAEEAHOVAAA6AHQDAAASAHSZAABGAHUjAAEAAHWnAABUAACQAHZHAAAQAHlDAHcpAACOAHeVAAA6AHgZAABGAHijAAB-AHknAACIAACQAAD4AHoHAAAQAHsDAHrLAAASAADsAADCAAE2AIIlAHxVAAAIAHzjAAAMAIHdAH2HAACEAIALAH5bAACmAH7hAAD2AH_FAH-DAAASAADCAADgAIGhAIFFAIEDAACKAAD6AADgAADoAACiAJKFAILbAACmAJJdAI2hAIbLAIQpAAEEAISjAAEAAIUnAABUAIWDAAASAIYVAAA6AIaZAABGAACQAIpDAIeHAACgAIgpAACOAIiVAAA6AIkZAABGAImjAAB-AIonAACIAACQAI1HAIspAADyAIuVAAA6AIwZAABGAIyjAABQAI0nAADwAACQAAIcAJEHAI5pAADyAI7VAAA6AJDDAI-ZAABGAJAjAABQAJCnAADwAACQAADCAJILAJHDAAASAADCAAG0AAGqAAE2AQfHANARAJ3dAJQfAAAgAJSVAAAoAJUjAABQAJmBAJbDAJYhAADiAJaLAAEOAAA-AJdFAABYAJjhAJgLAADsAJiXAABaAAFOAJllAACEAAB6AJ0FAJthAJqLAADsAJsDAACgAAAAAJvbAABgAJzDAJyLAAASAAA-AADCAJ2lAACEAADAALHfAJ6VAAAoAJ8jAACCAKiLAJ_hAABeAKPDAKCBAAEOAKEbAABgAKGpAAEcAKIXAABaAKKlAAEaAKMZAAA4AKOnAAEeAACQAKfFAKSBAABYAKUZAAA4AKWnAAEeAKYXAABaAKabAABgAKclAAEaAKepAAEcAACQAKhlAAEaAAB6AKkZAAA4AKmnAAEeAK8BAKpFAABYAKrlAAEaAKzDAKupAAEcAKwXAABaAKybAABgAACQAK7hAK2XAABaAK4bAABgAK6pAAEcAACQAAB6ALGDAK_XAABaALBbAABgALDlAAEaALFpAAEcAACQAAAAALJXAABaAMDBALMFAABYALgDALPLAAEOALRbAABgALfhALUlAAFMALWnAAFWALYZAAA4ALaVAAAoALcjAAHuALepAAFUAACQAAA-AL6hALxLALkVAAAoALmZAAA4ALonAABUALqjAAEAALsbAABgALulAAD2ALwpAAEEAACQALzbAABgAL5lAL2VAAAIAL4jAAAMAAFOAAGQAMClAL9VAAAIAL_ZAAA4AMBjAAAMAAD0AACKAMFbAABgAMdlAMShAMJLAAD2AMRDAMMFAACKAMOVAAAIAMQjAAAMAADgAAAAAMUVAAAIAMcDAMXjAAAMAMbFAMaLAAASAAA-AADgAADCAM_FAM6hAMtLAMipAAEEAMkVAAAoAMmDAAASAMoZAAA4AMqjAAEAAMsnAABUAACQAM5DAMwpAACOAMyVAAAoAM0ZAAA4AM2jAAB-AM4nAACIAACQAAAAAM-DAM9LAAASAAA-AADCAAE2AP-dAObfANEVAAAyANGjAABQANuLANJhAADsANbDANMBAAD4ANOFAAASANQZAAEmANSnAADwANUXAAIKANWbAAEkANYlAACEANapAADyAACQANrFANeBAAFuANgZAAEmANinAADwANkXAAIKANmbAAEkANolAACEANqpAADyAACQANtlAACEAAB6AOCFANxBAAFuAOBDAN0hAACgAN2ZAAEmAN4nAADwAN6XAAIKAN8bAAEkAN-lAACEAOApAADyAACQAAAAAOEZAAEmAOGlAACEAOQDAOJnAADwAOLXAAIKAONbAAEkAOPpAADyAACQAOahAOTnAADwAOVXAAIKAOXbAAEkAOZpAADyAACQAAB6APLLAOehAADsAO2DAOhFAAASAOzBAOkXAAGoAOmVAAEuAOoZAAEyAOqnAADwAOsjAABQAOubAAEqAOwlAACEAOypAADyAACQAO1lAACEAAE2AO4lAACEAPKFAPJBAO8ZAAEiAO-VAAE8APAXAADaAPCnAADwAPEbAAEgAPGjAABQAPIpAADyAACQAADCAACKAPnFAPiBAPPVAAE8APhhAPSDAACgAPUZAAEiAPWjAABQAPYnAADwAPaXAADaAPcbAAEgAPelAACEAPgpAADyAACQAAA-APmDAPlhAACgAAA-AAAAAPplAACEAP9DAP8BAP7hAPuXAAGmAPwbAAFcAPynAADwAP0ZAAFaAP2VAAFYAP4jAABQAP6pAADyAACQAAA-AAE2AAGQAQYVAQBXAAAEAQFfAQElAAAIAAGqAQJFAQIlAAAIAAGqAQXBAQQDAQNLAAEuAQPlAAAIAAGqAQWhAQVLAQUlAAAIAAGqAAH4AACUAAH2AQejAQbXAAAKAQdlAAAMAAC-AACkAXJLATEhARpfAQ0DAQlBAADCAQnFAAASAQpVAAA0AQrXAAB0AQzRAQuZAAE6AQwdAAAgAQyjAAEAAAEoAAFIAQ2VAAA0AQ4XAAB0AQ6ZAAE6AQ8nAABUARSRAQ_dAAAgARBjAAEAARJBAREbAAE4ARGlAAD2ARIpAAEEAACQARRFARMbAAE4AROlAAD2ARQpAAEEAACQAAEoARodARdBARWjAAEAARYbAAE4ARalAAD2ARcpAAEEAACQARnFARgjAAEAARibAAE4ARklAAD2ARmpAAEEAACQAAFIAAC8ASdFARsDAAASAR2VARvlAAAIARxXAAAEAR1RAR0dAAFyAACWAAH-ASWRASVdAR6XAAGsASIBAR9ZAAEiAR_jAAEAASBnAABUASDbAAEgASFlAAD2ASHpAAEEAACQASKZAAF0ASMnAABUASOjAAEAASQbAAF2ASSlAAD2ASUpAAEEAACQAACWASYjAAEAAScZASbXAACSAACeAAA8ATBBASsXAShDAAGoASjjAAAKASlVAAAEASpRASodAAGsAACWASrZAACSAAA8ASulAAD2ATARAS_dASyDAADiAS0VAAFyAS2ZAAF0AS4nAABUAS6bAAF2AS8jAAEAAS-pAAEEAACQAACWAAH-ATDlAAD2AAE2AVsBAUJDATsfATJFAAASATLVAAEuATNjAAECATdRATQdAAAgATSZAAEyATUnAAE0ATWXAAGoATYbAAEqATalAAEsATcpAAEwAACQATfXAAGoATrdATiZAAEyATknAAE0ATmbAAEqATolAAEsATqpAAEwAACQAACiATuFAAASATwXAAGoAUCRAUBdAT0VAAEuAT2ZAAEyAT4nAAFgAT6jAAHsAT8bAAEqAT-lAAFSAUApAAFeAACQAACWAUEVAAEuAUIlAUHjAAAMAACeAAHoAVJFAUufAUNVAAE8AUPjAAG2AUfRAUSdAAAgAUUZAAEiAUWnAAFAAUYXAADaAUabAAEgAUclAAE2AUepAAE-AACQAUhZAAEiAUtdAUknAAFAAUmXAADaAUobAAEgAUqlAAE2AUspAAE-AACQAACkAUwVAAE8AVCRAVBdAU0XAADaAU2ZAAEiAU4jAAHqAU6nAAF6AU8bAAEgAU-lAAFQAVApAAF4AACQAACWAVEXAADaAVIlAVHjAAAMAACeAAHoAVdXAVclAVNVAAAEAVPjAAAKAVXRAVSZAACSAVUdAAGqAVWfAAHeAACWAVZfAAHeAVbZAACSAAA8AACKAVrlAVkfAVhVAAAIAVjjAAAMAAD0AVqRAVnVAAAIAVpjAAAMAAD0AAH8AACKAWMFAVvDAAASAWLfAV6VAVzjAAByAV1XAAAEAV5RAV4dAAAgAADMAAFGAWERAWBXAV-jAAAKAWAdAAAgAADMAWDdAAAgAADMAWKjAWHXAAAKAWJlAAAMAAG-AAFEAADCAWufAWXVAWQlAAAIAWSXAAAEAWWdAWVRAAAgAAFKAACAAWpRAWadAAAgAWgjAWdXAAAKAWflAAAMAACAAWoDAWnXAWkZAACSAWmlAAHeAACAAAEoAADMAWtXAWslAAHeAAIYAAFIAW6RAW5lAW4dAWzVAAAIAW1XAAGqAW3jAAAMAADgAACWAAE2AXIXAXHlAXGbAW_VAAAEAXBjAAAKAXFDAXEZAAAiAAA8AADCAAGgAAE2AAFKAaDfAYsFAX3BAXOVAAE8AXQjAAG2AXkRAXTdAAAgAXVZAAEiAXjhAXYDAADCAXanAAFAAXcXAADaAXebAAEgAXglAAE2AXipAAE-AACQAADsAX2hAXnDAADCAXpZAAEiAX1dAXsnAAFAAXuXAADaAXwbAAEgAXylAAE2AX0pAAE-AACQAACkAADoAYZhAYYDAX7VAACMAX9jAAB-AX_ZAACGAYLRAYCXAABuAYEbAAB4AYGnAACIAYIlAACKAYKpAACOAACQAYXdAYOnAACIAYQXAABuAYSbAAB4AYUlAACKAYWpAACOAACQAACkAAAAAYjVAYcXAAAEAYelAAAIAYiRAYhdAAAgAADsAAG0AYnRAYmdAAAgAADsAYrjAYqlAAAMAAGyAADoAZEVAYvXAAAEAYxlAAAIAY9dAY0RAAAgAY8DAY3bAABsAY7BAY6hAADCAAG0AAFKAAEQAZDDAZCBAZBhAADCAADsAACAAAGOAZqRAZHdAAAgAZfDAZUXAZLjAAAKAZNZAACSAZRBAZQhAADCAADsAZTlAAHeAACAAZYBAZXhAADCAADsAZejAZbZAABAAZdlAAAMAACAAAEoAZjjAZilAAAMAAGOAZphAZoXAZnlAAHeAAGOAAD8AADsAZ4XAZtlAAHeAZ3DAZwjAAAKAZ2dAZ1hAZ0BAADCAAIYAADoAACkAAHiAaCDAaBBAZ8hAADCAaAjAZ_lAAAMAAGyAADoAAFIAAD-AbFFAamBAaHVAAE8AadRAacdAabhAaMDAADiAaOXAADaAaQZAAEiAaSjAAHqAaUnAAF6AaWbAAEgAaYlAAFQAaapAAF4AACQAAA-AACWAalhAagXAADaAaklAajjAAAMAACeAAHoAAA-AbEhAbDDAaqjAAB-Aa8RAa7dAauVAACcAawZAACYAaynAACIAa0XAACUAa2bAACaAa4lAACKAa6pAACOAACQAACWAbCXAa_VAAAEAbBZAACSAAA8AACeAAAAAAA-Ab9DAbkBAbjhAbUXAbLVAAAEAbNjAAAKAbRRAbQdAADiAACWAbTZAACSAAA8AbcRAbZVAbYdAADiAACWAbbdAADiAACWAbilAbfVAAAIAbhjAAAMAACeAAH-AAA-AbwRAbvdAbulAbpVAAAIAbrXAAGqAbtjAAAMAADgAAE2AACWAb8XAbzVAAAEAb7lAb6dAb3jAAAKAb5ZAACSAAA8AACWAAE2AAFKAcJRAcIdAcHlAcCVAAAIAcEXAAGqAcGjAAAMAAFOAAGQAACWAcZXAcYlAcXbAcOVAAAEAcWhAcRjAAAKAcVdAcUZAAAiAAA8AACWAAA-AAGGAAGQAAEQAr0fAhLJAeoBAcfFAAAOAd_RAdGHAcjdAACWAcljAABWAcnVAAAoAcpnAADUAc3hAcsLAAA-AcuZAAA4AcwlAADIAcypAADWAc0XAABaAc2bAABgAACQAdDDAc6ZAAA4Ac8lAADIAc-pAADWAdAXAABaAdCbAABgAACQAdFlAADIAAB6AdydAdJVAAEIAdTLAdMhAAA-AdODAAAAAdQXAAC2AdSpAADWAACOAdVXAAC2AdXZAAEKAdlDAdahAADCAdcnAADUAdejAABWAdgbAAEMAdilAADIAdkpAADWAACQAdnjAABWAdxhAdqnAADUAdsbAAEMAdulAADIAdwpAADWAACQAAD0Ad4DAd1LAAAAAd3hAADCAADsAd6lAADIAd-hAd9LAAA-AAGOAACKAeVDAeCLAAAAAeEhAADCAeGjAABWAeQVAeJlAAAIAeLXAAAEAePHAeOdAACWAACiAAEYAeUHAeTdAACWAACkAADoAeXlAADIAenhAeaLAAA-AeiHAeddAACWAehXAegVAAAEAAC-AAGqAemXAelVAAAEAAHiAAEQAACKAgaRAfRHAesXAABaAeudAACWAewlAADIAeybAABgAfQFAfDhAe2LAAA-Ae4DAACsAe6ZAAA4Ae8nAADUAe-VAAAoAfAjAABWAfCpAADWAACQAfPDAfGpAADWAfIZAAA4AfKVAAAoAfMjAABWAfOnAADUAACQAAHSAADaAf7dAfUXAAC2AfWVAAEIAf6FAfphAfaDAACsAfcLAAA-AfeZAAEKAfgnAADUAfijAABWAfkbAAEMAfmlAADIAfopAADWAACQAf3DAfsbAAEMAfupAADWAfwlAADIAfyZAAEKAf0jAABWAf2nAADUAACQAf5lAADIAAG6AADaAf9lAADIAgTFAgEDAgBLAAASAgDhAACsAADsAgOXAgHjAAAKAgJVAAAEAgNhAgMLAAA-AAICAAG6AgShAgRLAAA-AAHMAAHSAgZXAgWjAAAKAgYVAAAEAADYAADaAgclAADIAhCFAgrhAggDAACsAgiLAAA-AgmdAglHAACWAAEOAgqXAgpVAAAEAAC-AAGqAg5XAguVAAAEAgwjAAAKAg4dAgzHAACWAg3LAg2DAAASAAG6AADoAACkAhBdAg8HAACWAhALAg_DAAASAAHSAAG0AAGqAhKdAhJXAhGjAAAKAhIVAAAEAADYAADaAAFQAmpHAkGRAhPXAABaAi9LAhkdAhThAADsAhbBAhWDAAD4AhYFAAFuAhalAACEAACKAhdlAACEAhfbAABgAhjFAhiDAAASAAHSAADaAiIhAhnVAAAoAh3FAhqDAAASAhsZAAA4AhunAABUAhwjAAEAAhylAAD2Ah0pAAEEAh2bAABgAACQAh5bAABgAiHBAh8pAAEEAh-DAADCAiAjAAEAAiCZAAA4AiElAAD2AiGnAABUAACQAADaAikFAiLDAAASAibBAiObAABgAiQlAAE2AiSpAAE-AiUVAAAoAiWZAAA4AiYjAAG2AianAAFAAACQAidVAAAoAifbAABgAijlAiijAAAMAAESAAG6AimbAABgAi8BAi1DAiqlAAEsAispAAEwAiuVAAAoAiwZAAA4AiyjAAECAi0nAAE0AACQAi7lAi4VAAAIAi6jAAAMAAD0AACKAADaAj3FAjKdAjBBAAFuAjDVAAAoAjHhAjGDAACgAAAAAjJjAABQAABOAjeBAjNlAAE2AjPbAABgAjdhAjSDAADCAjUpAAE-AjWVAAAoAjYZAAA4AjajAAG2AjcnAAFAAACQAAGuAjgbAABgAjwhAjvDAjklAACKAjmpAACOAjoVAAAoAjqZAAA4AjsjAAB-AjunAACIAACQAAAAAj2lAjzVAAAIAj1jAAAMAABOAAGuAj5VAAAoAkFDAj8bAABgAkEBAj_hAADCAkDjAkClAAAMAAGuAABOAADaAAFsAlWdAklFAkKjAABQAkaLAkNDAAASAkPhAADsAkRBAAFuAkXVAkUlAAAIAkWXAAAEAAESAkZnAADwAAG4AkcBAAFuAkghAkfDAACgAAAAAkkVAkjXAAAEAAFiAABOAk3LAkohAADsAkqlAACEAk2DAktBAAD4Ak1bAk0XAkxjAAAKAkzVAAAEAADYAADaAAEgAACKAlNXAk6jAAAKAk8VAAAEAlKDAk_ZAACSAlDBAlChAADCAABOAlJbAlGnAAAqAlIlAACEAADYAAAmAlMlAACEAAIWAlVDAlQlAACEAlUBAlThAADCAAGuAADaAAFwAlwFAlljAlaBAAG2AlghAldDAAB-AlfLAAEAAAAAAlkDAljLAAASAABMAADiAlvVAlsLAlpDAAASAlrXAAAEAACiAluXAAAEAACiAACkAmSlAmHLAl0hAAD2Al-BAl3DAAEsAl9XAl6VAAAEAl8jAAAKAACkAACUAmGXAmBVAAAEAmFbAmEjAAAKAACkAAEgAADaAmNXAmKVAAAEAmMjAAAKAACkAmRDAmQjAAAMAACiAAFwAmoBAmfDAmeXAmbLAmYjAAAKAmaVAAAEAACkAmdVAAAEAAC-AAGqAmnLAmmhAmlXAmkVAAAEAAC-AAGqAACKAAIUAAFQApRFAn-LAmtDAAASAnJhAmwjAAEAAnCdAnBRAm0VAAFyAm2ZAAF0Am4nAABUAm6XAAGsAm8bAAF2Am-lAAD2AnApAAEEAACQAAAQAnIVAnFlAAAIAnHXAAAEAAFqAAHWAnjBAnMjAAG2AnedAndRAnQVAAF8AnSZAAF-AnUnAAFAAnWXAAH2AnYbAAGAAnalAAE2AncpAAE-AACQAAAQAniVAnhXAAAEAAFqAAHWAntVAnmXAAAEAnsdAnrRAnqlAAAIAAHSAAAQAADMAn9RAn4XAn3dAnyjAAAKAn0ZAACSAn2lAAGqAAG6AADMAn8lAn7jAAAMAAESAAG6AAAQAoiBAoBjAAG2AobhAoWdAoVRAoGDAADCAoIVAAF8AoKZAAF-AoMnAAFAAoOXAAH2AoQbAAGAAoSlAAE2AoUpAAE-AACQAAAQAoaVAoZXAAAEAAFqAAHWAohRAogdAofVAAF8AABOAADsAAAQAo-hAo9DAomjAAB-Ao4dAo3RAoqVAACcAosZAACYAounAACIAowXAACUAoybAACaAo0lAACKAo2pAACOAACQAAAQAo8VAo7XAAAEAAFqAAHWAAAAApQRApFXApCVAAAEApEjAAAKAABOApPdApKVApJlAAAIAAGuApOjApNlAAAMAAGuAABOAADsAAAQArBLAqmBApzhApWjAAEAApgVApZlAAAIApfRApcdAAFyApeXAAAEAAFqAAAQApydApxRApkDAADCApmZAAF0AponAABUApqXAAGsApsbAAF2ApulAAD2ApwpAAEEAACQAAAQAAHWAqRDAp2jAAECAqAVAp5lAAAIAp7XAAAEAp_dAp-RAAFkAAAQAAFqAqQdAqPRAqEZAAFmAqGnAAE0AqIXAAHaAqKbAAFoAqMlAAEsAqOpAAEwAACQAAAQAAHWAqdXAqclAqVVAAAEAqXjAAAKAqbdAqaRAAGqAAAQAAHWAACKAqldAqklAqhVAAAIAqjjAAAMAAD0AACKAAHQAqyhAqxXAqwRAqrdAAGsAqtjAAAKAqvVAAAEAAHWAAAQAADaArAXAq1VAAAEAq_RAq-lAq5dAAGqAq9bAq8jAAAKAAHWAAEgAADYAAAQAADaArhDArWXArFVAAAEArVRArIjAAAKArUdArLZAACSArPBArOhAADCAABOArTbArSlAAGqAADYAAAmAAHWAAAQArgBArZhAADCArfRArejArdlAAAMAAGuAAFiAAAQAADaArzXAryRArpdArmVAAAEArolAAGqAAIWArxlArwbArtVAAAEArvjAAAKAAHWAAIGAAGOAAAQAAFwAr6XAr3VAAAEAr5jAAAKAAByAr-lAr9jAAAMAAB2AAHeBB3JAzeHAuBRAtMfAsFTAAAQAsHXAABaAsrBAsKFAAAOAscDAsNhAADCAsPLAAAAAsRdAACWAsTlAADIAsVbAABgAsbjAsYZAAA8AsapAADWAAHGAAEAAselAADIAsqhAshLAAA-AsjbAABgAspjAsmdAACWAsoZAAA8AAHIAAEGAACKAstlAADIAtLFAs8hAsxDAACsAszLAAA-As1dAACWAs7ZAs4bAAAaAs6jAAA8AAEWAAEyAtKDAs_LAAASAtBdAACWAtDbAABgAtJjAtGZAAA8AtIpAADWAAHGAAEAAAHSAADaAtOTAAAQAtQXAABaAtqFAtplAtchAtVDAACKAtXVAABcAtZBAAAOAtbLAAD2AAEuAtiLAtfBAAAOAthDAAASAADCAtkBAAAOAtojAtnVAABcAAA0AAB2AAHeAuABAt1hAt0lAtvVAABcAtxDAADeAtzLAAD2AAACAAHeAt_DAt4LAAAAAt-VAt9jAt8lAABcAAHeAAB2AAA0AABuAADaAwXdAuEfAACWAvKTAulBAuIFAAAOAuWDAuLhAADMAuNLAAAAAuVjAuQXAABKAuSlAACEAuUVAAHWAAGiAAEAAuYlAACEAukhAubLAADsAujjAueXAABKAugbAACmAuiVAAHWAAACAAGkAACKAuvLAuohAADsAusFAurDAAASAADCAuulAACEAAE2AvBjAuyXAABKAu0lAACEAu8DAu7FAu4hAACgAu6VAAHWAAGiAAE2AvAFAu_VAAHWAAHyAAE2AvJDAvElAACEAvIFAvHhAACgAAEAAADAAAECAv0BAvZhAvODAADMAvQlAACEAvUjAvTXAAGUAAHeAvWFAAAOAvYLAADsAAGkAvbFAAAOAvpDAveLAAAAAvojAvnVAvmZAvjXAAGUAvllAACEAAHeAAE6AAA0AAEAAvtjAvsXAAGUAABuAvzLAvyXAvxlAACEAAB6AABuAAEAAwUFAv7LAv4DAAASAv6hAADsAADCAwHhAv-DAACgAwGjAwFVAwCXAAGUAwElAACEAAHeAAEuAAECAwTDAwSjAwRVAwQZAwNXAAGUAwPlAACEAAHeAAE6AAA0AAEAAADCAwWlAACEAAE2AyHTAwefAwbXAABKAwdlAADIAAGqAxSBAwtLAwiDAAAAAwkFAAAOAwqhAwnXAABKAwplAAD2AAGqAwsXAABKAACUAxBhAwwFAAAOAw2DAwzlAADeAw1XAABKAAGqAw4XAABKAxAjAw_VAw8bAACmAw-lAAAcAAGqAAACAACiAxDFAAAOAxPDAxOVAxNZAxIXAABKAxMjAxLlAAAcAAGqAACiAAF0AAFyAxRXAABKAACUAxgLAxdFAxWDAAASAxchAxZXAABKAxblAAD2AAGqAADCAxfXAABKAAH2Ax2DAxzFAxohAxllAACKAxnXAABKAAGqAxyVAxxZAxsXAABKAxwjAxvlAAAcAAGqAACiAAF0AAFyAx1XAABKAAH2AyCFAyBVAyAhAx7XAABKAx_jAx-lAAAcAAGqAACiAADCAAFkAyGhAyFXAABKAAH2AADCAzdfAy6BAyTLAyMDAAAAAyOFAAAOAyQhAAA-AySlAADIAACKAynhAyWFAAAOAyYDAADCAyiXAyfVAycnAADGAyepAADWAAHgAyhjAAIaAACkAymjAyllAADIAAGqAACiAypFAAAOAy1DAy0VAyvXAyujAAIaAAEAAyzjAyylAADIAAGqAACiAAFyAy5jAy4lAADIAACKAAEAAzaFAzBLAy-DAAASAzAhAAA-AADiAzNhAzEDAACsAzMjAzLVAzIXAAIaAzKlAADIAAGqAAEuAAHsAzZVAzYDAzTXAzSjAAIaAAEAAzXjAzWlAADIAAGqAACiAADiAAFyAzclAADIAAFQAAAgA54LA1vTA0QfAzjXAABKAzllAADIAz5RAzodAAAgAzqhAAA-AzyFAztBAAAOAzxVAzwjAAByAABQAAB8Az4DAz3VAz2jAAByAABQAAB8AACKA0PdAz8hAAA-A0GFAz_bAACmA0BpAADWA0FVA0EjAAByAACqAAAoA0ODA0JbAACmA0NVA0MjAAByAACqAAAoAACKAAGqA1ABA0TDAAAAA0VFAAAOA0phA0iRA0ZdAABMA0hjA0cXAABKA0elAAD2A0gVAABOAAB8AABQA0kXAABKA0oVA0njAABOAACqAAAoA03RA0udA0tlAADqAACKA02lA0xXAABKA01jA00VAAAcAAHUAABQAACKA09dA08lA07VAAAcAAAoAACKA0_XAABKAACUA1YFA1DDAAASA1XhA1QRA1HdAABMA1PjA1KXAABKA1MlAAD2A1OVAABOAAB8AABQA1SXAABKA1WVA1VjAABOAACqAAAoAADCA1ulA1bhAAD2A1lRA1edAADqA1gXAABKA1kjA1jVAAAcAAISAABQA1nXAABKA1tdA1sjA1rZAAAeAAA4AACqAAH2AAE2A3NfA2MBA1zDAAAAA11FAAAOA13hAAA-A2BRA1-dA17XAAC2A19lAADIAACKA2AlAADIAACKA2FdA2ElAADIAACKA2LXA2KVA2JjAAIaAABQAAAoAACUA2OhAAA-A2uDA2RFAAASA2fRA2WdA2VXAAC2AADaA2YlAADIA2eVA2dXA2cjAAIaAABQAADaAAB8A2rdA2qXA2pVA2obA2ljAAIaA2nlAADIAADKAAEgAAAoAADaA2tlAADIAAFQA3ARA21dA2yXAAC2A20lAADIAAHSA23lAADIA2_VA2-FA29XA28jAAIaAABQAAHSAACKAAB8A3MdA3LjA3ElAADIA3KFA3JVA3IXAAIaAAHSAAAoAACKAAHuAADiA41RA3wdA3VhA3SXAAGsA3UlAAD2AAHeA3jFA3eVA3ZjAACkA3bBAAAOA3dDAAASAADCA3gBAAAOA3iDAAASAADCA3rBA3mDAAAAA3qXA3plAAGqAACKAABuA3vlA3uXAAGqAADaAAE2A4OBA4NVA30DAAAAA38hA37jA34XAAGEA36lAAD2AAHeAABQA3-FAAAOA4MjA4LXA4KZA4JbA4IlA4HnA4GpAACQAACOAADwAACKAAB4AAEmAABuAABQAAAyA4eFA4dVA4ahA4ZjA4UDAAASA4WXAAGEA4YlAAD2AAHeAABQA4cDAAASAADCAAAyA40VA4zjA4khA4jXAAGEAADaA4yDA4xXA4wZA4vbA4ulA4tnA4spAACQAAE-AADwAAE2AAEgAAEmAADaAADCAABQAAAyA53dA52jA5NhA5CFA47DAAASA5BVA4-XAAGEA5AlAAD2AAHeAAAoA5KBA5FlAAD2A5JVA5IXAAGEAAHeAAAoA5MlAAD2AAE2A5TFA5QBAAAOA5SDAAASAADCA5lBA5WDAAAAA5kVA5jbA5iXA5hZA5glA5fnA5epAACQAACOAAEeAACKAAA4AABuAAB4AAAoA51DA50VA5zbA5yXA5xZA5wlA5vnA5upAACQAAE-AAEeAAE2AAA4AADaAAEgAAAoAADCAACCAAAgA-uRA8DdA6kfA59TAAAgA5_XAAC2A6RFA6CBAAAOA6MDA6FhAACsA6JVA6IjAACkAAEAA6LlAADIAAGiA6QVA6PjAACkAAEWAAEuA6dDA6cBA6VhAADCA6ZVA6YjAACkAAEAA6blAADIAAGiAADaA6jBA6ijA6hVAACkAAACAAEGAADaA7MTA6nlAADqA63FA6qBAAAOA6yhA6tDAACoA6xVA6wjAACkAAECAAHyA62VA61jAACkAAEAAAGiA7BDA7ABA67hAADiA6_VA6-jAACkAAEAAAGiAAE2A7LjA7KhA7JBA7GXAABKA7IVAACkAAACAAE2AACKAAGkA7oVA7PjAACkA7nhA7cBA7VDA7UXAAC4AAB2A7XFAAAOA7bXA7alAAC-AAGkAAB2A7iFA7hDA7gXAACUAAB2AAECA7mXA7llAAC-AADAAAB2AAEAA8ChA71BA7uDA7tlAADeAADSA70jA7xXAACiA7zFAAAOAAACAAByA8BDA78FA75XAACUA77lAACKAADSA8AlA7_XAAGqAADaAADSAAEuAAA0A9NTA8cfA8HlAADIA8bhA8SFA8LDAACsA8RjA8OXAABKA8QVAAByAAB8AABQA8aDA8ZjA8WXAABKA8YVAAByAAB8AABQAAGOAADsA84BA8fFAAAOA8rDA8qhA8jlAADeA8lXAABKA8pVA8onAAG4AADwAAB8AADsA83hA82jA8vbAACmA81lA80nA8zZAAAeAAHIAAAwAAGOAABQAADsA9MDA9LhA9CFA9BjA8-lAAB6A9AVAAIEAAB8AABQA9KlA9FXAABKA9JjA9IVAAAcAAISAABQAAE2AADsAAD4A9vfA9uhA9dDA9SFAACsA9UBAADCA9WlAADIA9cVA9bXA9ajAAIaAABQAADaAAB8A9pFA9gBAAAOA9ojA9jlAADIA9nVA9mXAAIaAAHMAAB8AABQA9tjA9slAADIAAGOAABQAADsA-XDA-WhA97FA96jA91lAAB6A95VA94XAAD0AAHeAAAyAABQA-FBA-EVA-DjA-AXAAGKA-ClAADeAAHeAABQAAAyA-VVA-UjA-TXA-SZA-RbA-QlA-PnA-OpAACQAAE-AADwAAE2AAEgAAEmAADaAABQAAAyAADsA-tBA-aFAAAOA-shA-rjA-qVA-pbA-oXA-nnA-mZA-llA-kpAACQAAGaAAGOAAEmAADwAAIMAAGMAAAyAABQAADsAAD4A_yTA_xVA-2fA-zXAABKA-1jAAByAACqA_SFA-5BAAAOA_JhA_ADA-9jAAIEA-_XAABKAACqA_IdA_DXAABKA_HjA_GlAAAcAAIcAACqAAD4A_RdA_MXAABKA_QjA_PlAAAcAAG0AACqAADsA_uDA_nhA_gBA_XlAAAcA_ZXAABKA_fdA_cbAACmA_enAAG4AAHwAAGqA_iXAABKA_mjA_llAAAcAAE2AACqA_pXAABKA_tjA_slAAAcAAG0AACqA_wXAABKAAEQAAAoBA4fBAbhBAIDA_3FAACsA_5BAADCBAFdBAEXBADVBACbA__jAAIaBABlAADIAADKAAEgAAAoAADaBAHlAADIAAFQBAMFBALBAAAOAAEOBAaXBAZBBAYVBARnAADGBAXbBAWdBAVpAADWAAHgAADwAAAwAAAoAAEOAAEQBA3dBA2jBApFBAgBAAAOBAoVBAnnBAkXAADGBAmlAADIAAG0AABUAAAoBAxDBAwVBAtXAAIaBAvlAADIAAG0AAAoBA1VBA0XAAIaAAEQAAAoAAEAAADsBB2hBBfDBBejBBDFBA-lAAB6BBCVBBBXAAD0AAHeAAAoBBNBBBMdBBLVBBIXAAGKBBKlAADeAAHeAAAoAAAgBBddBBcVBBbbBBaXBBZZBBYlBBXnBBWpAACQAAE-AAEeAAE2AAA4AADaAAEgAAAoAAAgAACCBB1BBBiFAAAOBB0dBBzVBByjBBxbBBwXBBvnBBuZBBtlBBspAACQAAGcAAGIAAA4AAEeAAEQAAGGAACCAAAoAAAgAAEOAABeBR7HBJKLBDvRBDWTBCXfBB-dAAAgBCAhAABeBCIBBCDDAAEOBCFFAABYBCHlAAEaAACKBCKlAAEaBCSFBCNDAAASBCRjBCQVAAByAAHAAAGCBCWjBCVVAAByAAAGAADEBC3BBCaDAAEOBCidBCdlAACEBCfhAADsBChFAABYAACKBCkFAABYBCuhBCnXAABaBCplAAD2BCtVBCsjAADoAABWAAH0BCwXAABaBC2jBC1lBC0VAABcAAH6AACKAABWBDJhBC6XAABaBDGFBC9lAAD2BC_dAADsBDFVBDCDAAASBDEjAADoAABWAAH0BDIlAAD2AAE2BDNFBDMDAAASAADCBDVlBDQXAABaBDUjBDTVAABcAABkAABWAAE2BDYXAABaBDuVBDtjBDclAABcBDehAADoBDmFBDlfBDiBAAHKBDkDAAASAAHSAAHeBDsBBDrDBDqfAAD6AAHeAACKAADaAABEAAA6BGBdBE6TBERfBD8BBD1DAAD4BD3FAAFuBD5hAADsBD7lAACEAACKBD-hAADsBEKjBEBXAAB2BEDVAAByBEJFBEGDAAASBEIlAACEAAHAAABkBEQDBENFAAASBEPlAACEAADEAAGCBExBBEgDBEVhAADsBEXFAAASBEZXAAGoBEblAACEBEfjBEeVAAICAAH0AABWBEihAADsBEuFBEtjBEmVAAIABEoXAADaBEqbAAEgBEslAACEAAH0AABWBEwlAACEAACKBE3FBE0DAAASBE2hAADsAADCBE5lAACEAAE2BFifBFFBBE-DAAD4BFAFAAFuBFChAADsBFElAACEAACKBFTFBFIDAAASBFKhAADsBFSjBFRVBFOXAAGUBFQlAACEAAHSAAA6AAGCBFVhAADsBFXlAACEBFhDBFgVBFfbBFejBFdXAAGUAADaAADEAAEgAAAGAACKBGAjBFlhAADsBFxFBFoDAAASBFwVBFvnBFsXAAGUBFulAACEAAHeAADUAAA6BF9BBF8VBF5DBF2XAAGUBF4lAACEAAHeBF7XAAGUAABuAAA6BF_lAACEAAE2AABWBH_TBG0fBGdXBGGhAAB0BGOBBGJDAAGoBGLFAADaBGNlAAHeAACKBGYVBGRjAAByBGXDBGUlAADSBGWFAAASAADEAAGCBGcDBGbjAAB2AACkAAHCBGhVBGglAADSAAGqBGrBBGqlBGlFAAE2BGnDAAEsBGphAAD2AACUAAC-BGzFBGwhBGvlAAD2AAC-BGyDAAASAAHCAABkBHaBBHZVBG8DBG5XAAGSBG7lAAIQAAGqBHCFBG_XAADaBHBlAADYAAGqBHKhBHJjBHGXAAGEBHIlAAD2AAGqAABWBHYXBHXjBHWZBHVbBHUlBHTnBHSpAACQAACOAADUAACKAACaAAEKAABWAACUAAEIBHqFBHpVBHmhBHljBHgDAAASBHiXAAGEBHklAAD2AAGqAABWBHoDAAASAADCAAEIBH-lBHthAAD2BH9DBH8XBH7VBH6bBH5ZBH4jBH3nBH2pAACQAAE-AADUAABWAAEKAAGAAAEIAAH2AADCAAE2BJJfBImBBIljBIWlBIFFAADABIHDAAEsBIJhAAD2BIVnBIUVBITXBISZBIRbBIQpAACQAACOAACaAABGAACUAAA6AADmBIaDBIZXAAHYAAGqBIkVBIfFBIeXAADgAAGqBIjhBIiXAAGEAAGqAACKAAA6AACuBI0FBIxhBIwjBIrlAAD2BIvVBIuXAAGEAAGqAAA6AACuBIzDAAASAADiBJIlBI3hAAD2BJHDBJGXBJFbBJEVBJDZBJCjBJBnBJApAACQAAF4AADmAACuAABGAAA6AAEgAADaAADiAAFQAAAgBN8TBLXfBJyRBJPdAAAgBJdFBJSBAABYBJWhBJVDAABiAAAABJcjBJZVAAByBJblAAEaAAGiAAEABJflAAEaBJrjBJiVAAByBJkXAABaBJqDBJpBBJohAADCAAGiAAAGAAACBJxDBJwBBJvhAADCAAEAAADEAAGkBKedBKDFBJ2BAAFuBJ6hBJ5DAACgAAAABKCjBJ9XAAB2BJ_VAAByBKBlAACEAAGiAAEABKTjBKGXAAB2BKIVAAByBKSDBKRBBKMhAADCBKOZAABABKQlAACEAAGiAABkAAACBKbDBKahBKXBAADCBKZlAACEAADEAAEABKdlAACEAAGkBK8VBKhjAAByBK7hBKuFBKpBBKmlAADSBKoXAADaAACiBKtDBKsXAABoAACiAAAABK2DBKxBAADCBK1XBK0lAADSAADEAABmBK6XBK5lAADSAAGkAACiAAEABLWhBLLFBLEBBLBXAADaBLDlAAE2AAC-BLKDBLHXAABuBLJlAACKAAC-AAAABLPXBLOjAAB2AACkBLVjBLUBBLTDAADCAAACAABkAACiAAFyBNBBBL6RBLbFAABYBLpDBLohBLfdAADiBLhlAAFMBLjXAABaBLnVBLmnAAG4AADUAAH0AAA-BL5jBL4lBLtdAACEBLvXAABaBL3hBLybAABgBL2nBL1VAABcAAACAAAwAAA-AAGQAABWBMadBMZhBMIDBL_FAACgBMBXAAGmBMDlAACEBMHVBMGnAAG4AADUAAH0BMUFBMTjBMMVAAIABMOXAADaBMQbAAEgBMSlAACEAAH0AABWBMYjBMXlAACEAAGQAABWAAA-BNAhBMjFBMiVBMflAADYBMhXAADaAAGqAAEIBMvDBMuVBMpXBMojAAESAABWBMtjBMslAAG6AAGqAABWAAEIBM_VBM-XBM9bBM8jBM7nBM6ZBM5lBM4pAACQAAGYAAGQAAEKAADUAABWAAGWAAH4AAEIAAA-BN7DBNaFBNZhBNGdAACgBNQRBNPjBNKlAAB6BNMXAABaBNOVAAHEAAH0AABWBNYVBNXjBNUlAAB6BNWXAAD0AAGqAABWAAEIAAA-BN6jBNlRBNklBNfdAACEBNhXAABaBNjVAABcAABkAAE2BNpdBNolAACEAAE2BN5VBN4hBN3XBN2bBN1ZBN0lBNznBNypAACQAAE-AADUAAE2AAEKAAGAAAH2AAA-AAEIAABWAAAABQwfBPTFBOuhBOXBBOCdAAFuBOORBOLjBOGlAADABOIXAABaBOKVAAHKAAA6BONXAABaAABEBOWjBORlAADABOVVBOUXAADgAAGqAAA6AACuBOtDBOadAACgBOkRBOdXAABaBOjjBOglAAB6BOiVAAHEAAA6AABEBOsjBOnlAAB6BOrVBOqXAAD0AAGqAAA6AACuAAAABO6BBOxdAAFuBO5RBO4jBO1lAADABO3XAABaAAGuAAEAAABMBPSDBPFRBO-XAABaBPEjBPDlBPCVAABcAAA6AAGuAABEBPRdBPQjBPPZBPKlAACEBPOVBPNXAAGUAAGuAAA6AABGAAEAAABMAAAABQPDBPiRBPXXAABaBPhBBPahAADCBPgjBPflBPeVAABcAAA6AAGuAABEAADaBP6dBPxBBPmhAADCBPwjBPvZBPqlAACEBPuVBPtXAAGUAAGuAAA6AABGAAEABP5XBP4bBP1jAAGUBP3lAACEAADEAAEgAADaBQOhBP9BAADCBQNVBQMjBQLbBQKXBQJZBQIlBQHnBQGpAACQAAF4AADmAAFQAABGAADaAAEgAACuAAA6AABMBQvBBQuXBQTRAABaBQddBQWlAACEBQchBQbbBQajAAGUAAGkAAIGAACKBQthBQsVBQrbBQqjBQpnBQoZBQnlBQmpAACQAAIIAAIUAABGAADmAACuAAIGAAA6AABMAAFwAAAABR6hBRRFBRQjBRBRBRAVBQ3dAACkBQ5DAAHEBQ7XAAAUBQ_ZBQ-lAAAYAAHeAABGAAA6BRPdBREDAACgBROVBRNZBRMnBRJXAAGUBRLlAACEAAHeAADUAABGAAA6AAAgAABWBRrBBRqVBRbRBRWXAAAUBRajBRZlAABcAAHeAABEBRpdBRojBRjDBRgXAAGUBRilAACEAAHeBRnbBRmXAAGUAAFwAAIGAABWAAAgAAA6BR5DBR4jBRzRBRyVBRxXAAAUAADaAAA6BR3dBR2lAACEAAE2AAAgAABWAAAAAAA-BaNTBV0fBUTBBTSLBSZDBSCXAAGoBSElAAEsBSQRBSHdAAAgBSJFAAASBSPVBSMhAADCBSOjAAByAABQAAB8BSYdBSTbAAEqBSXVBSWjAAByAACqAAAoAAGqBStFBScXAADaBSmRBSfdAAAgBShlAAE2BSlVBSkjAAByAABQAAB8BSsVBSplAADSBSrjAAByAACqAAAoBS_hBSwXAAB0BS6RBSzdAAAgBS3VBS2jAAByAABQBS5lAAD2AAB8BS-VBS9jAAByAACqAAAoBTJjBTCVAAByBTIRBTFdAAAgBTHXAAB2AAHUAAAoBTRdBTQlBTNRAAAgBTPXAAHeAACqAAB6AABQBTyFBTphBTWDAADCBTYlAAE2BTiRBTbdAAAgBThjBTeXAAB2BTgVAAByAAB8AABQBToVBTljAAByBTnXAADaAACqAAAoBTtRBTsdAAAgAADsBTxVBTwjAAByAAEAAAAoBT-DBT1hAADCBT5RBT4dAAAgAADsBT9VBT8jAAByAAEAAAAoBUKRBUBdAAAgBUJjBUEVAAByBUIhBUHXAAB2AAACAADsAABQBUSVBUNjAAByBURXBUQlAADSAAGkAACqAAAoBVThBU8FBUpDBUYXAABuBUiRBUbdAAAgBUdlAACKBUhVBUgjAAByAABQAAB8BUojBUllAAB6BUnVAAByAAAoAACqBU7LBUsXAAB0BU2RBUvdAAAgBUzVBUyjAAByAABQBU1lAAD2AAB8BU6VBU5jAAByAACqAAAoAAAABVKXBU_LAAB0BVBlAAHeBVJdBVERAAAgBVIVBVHjAAByAADEAAAGAACABVSRBVNdAAAgBVRjBVQVAAByAABkAABQAAFKBVlRBVWdAAAgBVkjBVZVAAByBVjDBVilBVdXAAB2BVhFBVgLAAASAADsAABkAAB8AADMAABQBVzVBVojAAByBVyDBVxXBVwLBVtFAAASBVvlAADSAADEAAEAAACqAAGCAAAoBXyRBXxdBW8BBWjLBWGDBV7hAADiBV9lAAFSBV_FAAASBWFVBWCXAAGSBWEjAACkAABWAAH0BWSFBWJlAAFQBWLXAADaBWRVBWObAAEgBWQjAACkAABWAAH0BWchBWVXAAGsBWZVBWYjAACkAABWBWblAAD2AAH0BWijBWfVAACkBWhXAACiAAH6AABWBWvFBWuhBWnlAAFQBWpDAADiBWtVBWsjAACkAABWAAH0AAA-BWzDBWyhAADiAAA-BW7jBW2VAACkBW6hBW5XAACiAAACAAA-AABWBXaLBXNhBXKFBXBXAAGsBXDlAAD2BXJVBXGDAAASBXIjAACkAABWAAH0BXMlAAD2AAE2BXRFBXQDAAASAADCBXZjBXUVAACkBXYlBXXXAACiAABkAAAGAABWBXwDBXnFBXmhBXljBXgXAACUBXilAAB6BXkVAACkAAH0AABWAAA-BXvjBXqVAACkBXulBXtXAACiAABkAAAGAABWAAAAAACWBaMdBZNBBYiLBYNXBX4DAAGoBX6FAADaBX-hBX9jAAGEAABWBYMlBYLbBYKZBYJVBYIjBYHnBYGpAACQAACOAADUAABWAAAoAAA4AAGeAACKBYhjBYglBYVDBYSFAAASBYUVAAIQAAAoBYXhAAD2BYfFBYabAAEgBYenBYdVAADYAAAoAADUAAH8AAH-AABWBZMhBYzFBYmXAADaBYyjBYxlBYqDAAB6BYsbAAEgBYwnBYvVAADYAAAoAADUAAH-AABWBY7DBY6VBY5jBY4nAAG4AADUAABWAAAoBZLXBZKbBZJlBZIZBZHnBZGVBZFjBZEpAACQAAGYAABWAAAoAADUAAA4AAGQAAGGAAEQAAA-BZnFBZihBZhjBZYDBZTlAAB6BZXVBZWXAAD0AAH-AAAoBZgLBZblAAD2BZfVBZeXAAGEAAH-AAAoAAAAAABWBZmLBZlDAAASAADCAAA-BaLjBaKVBaDDBaCnBaBXBZ4LBZvhAAGEBZ3ZBZ2bBZ1lBZ0pAACQAAE-AAE2AAGgAAA4BaAZBZ_bBZ-lBZ9pAACQAAE-AAE2AAGgAAA4AAFKAADUBaJLBaIhBaHXAAGEAAFKAADCAAAAAAAoAABWAACWBdZRBbOdBarLBaqVBanXBaUhAAC6BaWjAACiBamfBafBBaaDAAHaBacFAAH2BaelAAC-AAB6BahlAAC-BalFBakDAAASAAGCAADEAABWBapjAACkAABEAAA6BbNVBaujAACkBbMfBa9FBa8hBa3BBa0DAADCBa2XAAH2AABEBa7DBa6XAACUAABEAAAAAAEABbHDBbGXBbBlAAC-BbFBBbEhAADCAAEAAADEAABEBbLXBbKlAAC-AAGkAABEAABWAAA6BdYfBcVBBb2LBb1jBbYDBbVlAAEsBbXXAAHYAAHOBbeFBbblAADABbdXAADgAAHOBbmhBbhlAAD2BblVBbkXAAGEAAHOAAA6Bb0VBbzXBbybBbxZBbwlBbvnBbupAACQAACOAADwAACKAABGAAIOAAHQAAA6AABQBcUjBb_FBb6lAADABb-hBb9XAADgAAHOAADsBcDDBcChAADCAADsBcThBcSVBcRbBcQXBcPnBcOZBcNlBcMpAACQAAGaAAGOAABGAADwAAFwAAIGAAA6AADsAABQBctFBcohBcnjBceDBcblAAB6BcdXAAD0AAHOBcmLBchlAAD2BclVBckXAAGEAAHOAAA6AAAAAABQBcsDBcrLAAASAADsAADMBdPDBdOjBdNlBdMbBc_LBc-XBc1hAAD2Bc9VBc8ZBc7nBc6pAACQAAHcAADwAABGAAA6AADaBdLhBdKVBdJXBdIZBdHnBdGpAACQAAHcAADwAABGAADaAAA6AADsAAEgAACAAABQBdXLBdWhBdVXBdUlAAD2AACAAADaAADMAAAAAACWAAAQCO2NB4_JBo8HBgrTBdgRAAAQBfsdBdjfAACWBenBBeQFBdvDBdoLAAAABdqhAADMBdsXAADaBdulAACAAAD2BdxjAABQBdzlAACABd1bAAEgBeDLBd4hAADsBd6VAAA6Bd8XAADaBd-ZAABGBeAnAADwBeCpAAHcAACQBeFXAADaBePhBeIVAAA6BeKZAABGBeMnAADwBeOpAAHcAACQAAD2BeWhBeTDAADMBeVLAADsAAASBeYjAABQBeiDBebLAAAABehlBeeVAAA6BegXAAHOAAGEAAD2BemlBelXAAHOAAD0AAB6BfHLBeqjAABQBfAFBe9DBeuhAADsBewVAAA6BeybAAIGBe0XAAFwBe2nAADwBe4ZAABGBe6lAAGOBe8pAAGaAACQBe_hAADsAADCBfGlBfDhAADsBfFXAAHOAADgAADABfJjAABQBfnDBfiFBfbhBfOVAAA6BfQXAAHQBfSbAAIOBfUZAABGBfWlAACKBfYnAADwBfapAACOAACQBfhlBfeVAAA6BfgXAAHOAAGEAAD2BfmlBflXAAHOAADgAADABfrlBfqXAAHOAAHYAAEsBgQLBfvVAAA6BgPjBfyfAABWBgCFBf5DBf2XAABEBf4lAAGkAAC-Bf7XAABEBgBlBf-BAADEBgAhAAEAAADCAAC-BgEhAAEABgKBBgHDAAAABgJXAABEAACUBgODBgNXAABEAAH2AADCAACkBgSVAAA6BgWXBgVjAABEAACkBgqhBgpjBgafAABWBgiBBghlBgeFAADEBggDAAGCAAASAAC-BgoDBgnFBgmlAAB6AAC-AAH2AAHaAACiAAC6BlFfBjIRBgvdAACWBhvBBhWFBgzjAABWBg1VAAAoBg9DBg4LAAAABg6hAADCBg8XAAFKAAGEBg_nAADUBhBXAAFKBhLLBhEZAAA4BhGbAAGgBhIlAAE2BhKpAAE-AACQBhVhBhOZAAA4BhQbAAGgBhSlAAE2BhUpAAE-AACQAAGEBhchBhZLAAA-BhbDAADCAAASBhejAABWBhoDBhhLAAAABhnlBhkVAAAoBhmXAAH-AAGEAAD2BhulBhrVAAAoBhtXAAH-AAD0AAB6BibLBhyhAAA-BiMFBiFDBh2XAAEQBh4bAAGGBh6lAAGQBh8ZAAA4Bh-nAADUBiAVAAAoBiCjAABWBiEpAAGYAACQBiHVAAAoBiJjAABWBiLnAADUAAG4BiaXBiPjAABWBiRlAAH-BiZDBiYbBiVnAADUBiXVAAAoAADYAAEgAAB6AADaBixXBiejAABWBiglAAH-BisDBirhBikFAAH8BiqbBinnAADUBipVAAAoAADYAAEgAAD2BiwFBivVAAAoAAIQAAASBjHDBjGFBjDhBi2lAACKBi4bAAGeBi6ZAAA4Bi8VAAAoBi-jAABWBjAnAADUBjCpAACOAACQBjFjAABWAAGEAADaAAGoBjKdAACWBkABBjjLBjODAAAABjYFBjRjAABWBjXVBjUlAAAGBjWXAABkAACiAACkBjahAAA-BjcjAABWBjiXBjhlBjgVAAH0AACkAAB6AACUBjxhBjuFBjnjAABWBjtVBjqlAAAGBjsXAABkAACiAACkBjwDAADCAAASBj1FBj0lAAE2AAD2Bj_XBj-lBj5VAAH0Bj9DBj8jAABWAACkAAASAAD2AAGsBkaLBkPFBkMDBkFjAABWBkLVBkIhAAA-BkKXAAACAACiAACkBkOhAAA-AADiBkRhAAA-BkZlBkYDBkVVAAH0BkXjAABWAACkAADiAAFQBk4DBktFBkkhBkfjAABWBkjVBkiXAAH6AACiAACkBksXBkpVBkolAAH0AAD2BkrjAABWAACkAAGsBk3lBk2XBkxVAAH0Bk1bBk0jAABWAACkAAEgAADaAAFQBlEhBlDlBlCFBk9VAAH0BlBXBlAjAABWAACkAAGSAAASAAFSAADiBmnBBlohBlXRBlKVAAAoBlWjBlNDAAGCBlPXAACqBlRLAAEABlVFBlUlAADEAADSAAASAAByBlndBlajAABQBlmVBldDAADMBlflAAB8BllXBliFAABkBlkLAADsAAASAAB2AAByAAAgBmAFBlzXBlsRAAFKBlydBlvjAABQBlxVAABkAAByAAAgBl_LBl-lBl3dAACABl9RBl6VAAAGBl8jAADEAAByAAAgAAHeAAB0BmUDBmDLAAAABmTXBmKRBmHVAAAoBmJjAACqAAByBmSdBmPVBmOlAAB8AAD2BmRjAABQAAByAAAgAAB0BmmXBmdRBmYjAACqBmclBmbVAAAoAAByAAB6BmldBmklBmhVAAB8BmjjAABQAAByAACKAAAgAABuBnpLBnKFBm_DBm0RBmtVAAAoBmzjBmwXAACqBmylAAGkAADSAAByBm-dBm3jAABQBm9VBm6hAADsBm8XAAACAAB2AAByAAAgBnJhBnGRBnDVAAAoBnFjAAEAAAByBnIdAADsAAAgAADCBnUhBnRRBnOVAAAoBnQjAAEAAAByBnTdAADsAAAgBnoDBnnlBneRBnZVAAAoBndjBncXAACqAADaAAByBnmdBnhjAABQBnlXBnkVAAB8AAByAAB2AAAgAAE2AADCBojDBoQFBn_hBn2jBnvdAABQBnxlAAB6Bn1RBn0XAACqAAHeAAAgBn-VBn5RAAAoBn9dBn8XAAHUAAB2AAAgAAByBoPXBoGRBoDVAAAoBoFjAACqAAByBoOdBoLVBoKlAAB8AAD2BoNjAABQAAByAAAgAAB0BoiXBoZRBoUVAAAoBoYlBoXjAACqAAByAADSBohdBoglBodVAAB8BofjAABQAAByAAE2AAAgAADaBo7XBo6lBovRBoodAAGqBoubBorVAAAoBotjAACqAAByAAEqBo5dBo4FBozVAAB8Bo3hBo2jAABQAAByAADCAAASAAAgAAEsAAGoBxuLBs9TBqKfBpBhAAA-BprFBpSBBpFDAAAABpHjAABWBpNRBpKdAAAgBpMlAAE2AACEBpPVAAA6BpRXAADaAAAUBpUVAAA6BpkRBpXdAAAgBpZjAABWBpfDBpcbAAIGBpeXAAFwAAGUBpjXBpilAAHeAACEAAGUBpqXBpnjAABEBpplAAHeAABcAAAUBptjAABWBp9RBpwdAAAgBp8DBpzVAAA6Bp1ZAABGBp3nAADUBp7XBp6lAAHeAACEAAGUAACgBp_VAAA6BqJdBqIDBqHXBqEZAABGBqGlAAHeAAAYAAAUAAHEAACkBroFBqtDBqOBAAAABqQXAAFwBqsRBqjdBqUhAABMBqWVAAA6BqYbAAIGBqajAACuBqcnAADmBqeZAABGBqglAAIUBqipAAIIAACQBqrlBqmhAACKBqobAAIGBqqjAAGkAAGUAACEAABaBrbRBrEdBqxhAABMBrDBBq0VAAA6Bq2jAACuBq4bAAEgBq6XAADaBq8ZAABGBq-lAAFQBrAnAADmBrCpAAF4AACQAADCBrOBBrHXAADaBrJbAAEgBrNjBrMlAADEAACEAAGUBrahBrRjAAEABrTZAABGBrZlBrWVAAA6BrYXAAGuAAGUAACEAADCBrnXBreBAADaBrmhBrhjAABEBrjlAAGuBrlVAAA6AABcAADCAABaBsOhBsDBBrsDAAAABr6RBrvdAABMBrxjAAEABrzZAABGBr5lBr2VAAA6Br4XAAGuAAGUAACEBsCXBr9jAABEBr_lAAGuBsBVAAA6AABcAABaBsNdBsGRAABMBsIjAAEABsMlBsLXAAGuAABaAADAAAFuBsmBBsRDAAAABsldBscRBsVjAACuBsblBsYVAAA6BsaXAAGqAAD0AAB6BskXBsfjAABEBsjlBsiVAAA6AAHEAAB6AABaAACgBs8dBsxRBsqjAACuBswlBstVAAA6BsvXAAGqAADgAADABs1jBs0XAABEAABaBs7lBs6XBs5VAAA6AAHKAABaAADAAAFuBvjfBt6BBtBDAAAABtjFBtEjAABWBtaRBtXdBtIVAAEIBtKhAAA-BtMXAAH2BtObAAGABtQZAAEKBtSlAAE2BtUnAADUBtWpAAE-AACQBtZlAAE2AACEBtclAAE2BtidBthXBtgVAABkAABcAABaAACEBtlhAAA-Bt5dBtwRBtpVAAEIBtrjAABWBtvlBtuXAAGqAAD0AAB6BtyjAABWBt4lBt3XBt2VAAH0AAHEAABaAAB6AACgBvCRBujdBt-hAAA-BucFBuRDBuCVAAEIBuEXAAH4BuGbAAGWBuIjAABWBuKnAADUBuMZAAEKBuOlAAGQBuQpAAGYAACQBuTVAAEIBuZXBuWjAABWBuYlAAGqAAG6BubjAABWAAESBueVAAEIBuilBuhXAAGqAADaAADYBulhAAA-Bu3DBusFBupjAABWBurlAAGQAACEBuujAABWBu2VBu1XBu0bBuzlAAH0AACEAAEgAADaAAIABvBFBvAXBu_lBu8VAAH0Bu-nAADUAAG4AACEAAGmAACgBviFBvVDBvGjAABWBvIlAAGQBvUdBvTXBvMhAAA-BvSbBvPnAAAwBvRVAAACAABcAABgAABaAACEBvXhAAA-BvhdBvglBvfXBvcVAAH0BvenAADUAAG4AABaAAFMAADiAABYBxJRBwedBwBVBvohAAFyBv0FBvxXBvsjAACiBvuBAABkBvwDAAACAADCBvzjAACkAAB2Bv8BBv3DAAAABv7XBv6lAAC-AACKAABuBwAXBv_lAAC-AAE2AADaBwdjBwEhAAEABwSFBwLDBwIXAACiBwKlAAGkAADSBwRBBwOXAABmBwQlAADEAADSAADCBwYBBwVDAAAABwXXAACiAABoBwclBwbXAACiAADaAADSAAByBw6FBwrjBwkDBwjlAAGkAACEBwmhAAEABwqBBwplAADEAACEAADCBw5XBw4VBwvDAAACBwxBAABkBw3hBw2ZBw1lAAGiAACEAABAAADCAAByAAB2BxIBBxFhBw-jAAEABxEXBxDVBxClAAGiAACEAAByAAB2BxHDAAAAAACgAAFuBxtdBxgFBxflBxUjBxPDAAGkBxRBAADEBxThAAEAAADCBxeVBxdXBxYDAAACBxaBAAAGBxchAAGiAADCAABaAAByAAEaBxsBBxphBxkjAAEABxoVBxnlAAGiAAEaAAByBxrDAAAAAABiAABYAAAgB3KRB05dBy8TBxzfAAAgByXBByKFBx3lAAFQByJhBx6DAADiBx8XAADaBx-bAAEgByAVAAA6ByCZAABGByEjAACuByGnAADmByIpAAF4AACQAAD2ByOhByNDAADiAAASByQjAACuByWlByTVAAA6ByVXAAGqAAGEAAD2ByZjAACuByplBymDBydVAAA6ByjFByghAACKByiXAAGqAAGEBylXAAGqAADgByoXAAGqAAHYBy7FBy6DBy5hByunAADmBywVAAA6ByyXAACUBy0ZAABGBy2bAACaBy4pAACOAACQAAD2AAEsAADAB0IfBzjBBzUFBzBlAAE2BzThBzEDAADCBzGXAAH2BzIVAAEIBzKbAAGABzMZAAEKBzOjAABWBzQnAADUBzSpAAE-AACQAAD2BzWVAAEIBzahBzZDAADCAAASBzcjAABWBziDBzhXBzglAAGqAAD2AAGEAAASBzlVAAEIB0DDBz-FBz3hBzqXAACUBzsjAABWBzuZAAEKBzwbAACaBzylAACKBz0nAADUBz2pAACOAACQBz5jAABWBz9XBz8lAAGqAAD2AAGEB0CXB0BlAAGqAADYAADaB0HXB0GlAAGqAAIQAAGSB0gXB0dVB0UBB0NFAABkB0RhB0QDAAHCAAASB0TlAAC-AAD2B0WlAAC-B0cFB0bDB0ahAACUAAD2AAEsAAE2B0flAAGqAADSB04hB0xBB0oVB0lDAAHCB0njAACkAAB2B0wjB0rDAAGCB0vlB0uFAADEAAASAADSAAByB03DB02FB01lAACKAAHeAADaAAGoAAB0B2BTB1afB09jAABWB1ZhB1OFB1DBB1ClAAE2AACEB1FVAAA6B1JDB1IXAABuAAGUB1NXB1MlAAHeAACEAAGUB1YDB1RVAAA6B1TnAADUB1XXB1WlAAHeAACEAAGUAAASAADsB14BB1rFB1qhB1plB1gDAACKB1iVAAAGB1kbAAEgB1mjAADEB1oXAADaAAGUAACEAADsB13DB12hB1vjAAGCB1xVAAA6B11XB10lAAHSAACEAAGUAADsAAASB2ADB1_FB1-hB19lAACKAACEAADsAAFuAAD4B2rfB2MBB2HFB2GlAAE2AACEB2LDB2KhAADCAADsAAASB2eDB2dhB2SFB2RlAACKAACEB2UjAABWB2cVB2bXB2abB2ZlAAH0AACEAAEgAADaAAIAAADsB2qhB2pFB2oXB2nlB2kjAABWB2mVAAH0AAICAACEAAGoAAASAADsB3BBB3AhB21jB2wDAAGCB20FB2zlAADEAACEAAASB2_XB2-VB25FAABkB29DB28lAAHAAACEAAASAAByAAB2AADsB3JDB3IFB3HhB3GlAACKAACEAADsAAFuAAD4B3kTB3jXB3OVAAA6B3QjAABEB3ilB3hhB3aFB3VBAADaB3XDAACKB3ZfAAHeAAD6B3cfAAHeB3gBB3fDAAHSAAASAAHKAADoAABcAABaB4kfB4FBB30hB3xFB3qlAAE2B3wXB3tjAABWB3vVAABkAABcAABaB3zDAADCAAASB4EXB35FB34lAAE2AAD2B4DlB4CdB39VAAH0B4BDB4AjAABWAADoAAASAADsAAD2AABaB4jDB4cdB4bFB4ShB4RXB4MjAABWB4OlAACKB4QVAAH6AABcAABaB4aXB4ZlB4WVAAH0B4YjAABWAADoAAD2AABaAABYB4ilB4hhB4gFAACKAABYAADsAACEAAEOB4-dB49hB42BB41lB4uFB4rjAADEB4tVAAAGAAByB40DB4xjAAGCB4zVAAHAAAByAAASAAEaB48DB47FB46lAACKAAEaAABYAAEOAABeAAAgCHZHCBALB8LRB7ITB6DfB5GhAABeB5eDB5JBAAEOB5dFB5MdAAAgB5OVAAAoB5QjAACCB5SbAAGGB5UXAAEQB5WnAAEeB5YZAAA4B5alAAGIB5cpAAGcAACQAAAOB5gjAACCB58FB5zBB5kdAAAgB5mVAAAoB5obAAEgB5qXAADaB5sZAAA4B5ulAAE2B5wnAAEeB5ypAAE-AACQB51dAAAgB53VAAAoB57XB56lAAHeAADeAAGKB6ClB5_VAAAoB6BXAAHeAAD0AAB6B6hhB6GdAADsB6IjAAEAB6WFB6PDB6MVAAAoB6OXAAEQAAIaB6RVAAAoB6VXB6UlAAG0AADIAAIaB6gBB6ZVAAAoB6bnAABUB6fXB6elAAG0AADIAADGAAAOB61DB6yFB6lXAAEQB6nBAAEOB6pVAAAoB6xnB6sbAAAwB6udAADwB6wpAAHgAADWAADGB60BAAEOAAAOB7HFB7GBB67dB66lAAFQAADIB69XAADaB6_VAAAoB7BbAAEgB7FjB7ElAADKAADIAAIaAADCAACsB7KVAAAoB8GfB7rFB7QDB7PXAAEQAABKB7YhB7XXB7UjAACqB7WlAAG0AAAcAABKB7gBB7fXB7cjAACqB7elAAE2AAAcAABKB7qlB7pXB7kdAAGqB7obB7nnAAHwAAG4AACmAABKAAAcB8FBB72hB7vdAADsB71XB7yjAACqB70lAAG0AAAcAABKB8ADB75dAAD4B7_XB78jAACqB7-lAAIcAAAcAABKB8EjB8DXAACqAABKAAIEAAAOB8KXB8JjAACqAAByAABKB-3dB9uTB9NfB8mDB8RBAAD4B8lFB8UhAADsB8WjAABQB8YVAAAyB8abAAGMB8cXAAIMB8enAADwB8gZAAEmB8ilAAGOB8kpAAGaAACQAAAOB8ohAADsB9EFB87BB8sVAAAyB8ujAABQB8wXAADaB8yZAAEmB80bAAEgB82lAAE2B84nAADwB86pAAE-AACQB89VAAAyB8_jAABQB9DXB9ClAAHeAADeAAGKB9GjAABQB9MlB9JVAAAyB9LXAAHeAAD0AAB6B9PhAADsB9hDB9WFB9TjAABQB9VlAAGOAADIB9gBB9ZjAABQB9flB9cVAAB8B9eXAAHMAAIaAADIAAAOB9tFB9sBB9rlB9mVAAB8B9oXAADaB9qjAABQAAIaAADIAADCAACsB-gfB-FBB9yDAAD4B90hAADsB9-FB93lAAE2B99XB96jAABQB98VAAISAAAcAABKB-AjAABQB-ElB-DVAAB8AAIEAAB6B-fFB-UDB-JhAADsB-LjAABQB-TbB-OlAAGOB-QnAAAwB-SZAAHIAAAeAACmB-WhAADsB-elB-dXB-aVAAB8B-cnAADwAAG4AABKAADeAAAOB-2lB-jhAADsB-tFB-mDAAGOB-ojAABQB-sXB-rVAAB8AAByAABKB-1DB-wjAABQB-0XB-zVAAB8AAByAABKAACsAADICAXfB_wTB_VVB-8hAAA0B_KBB-_DAAEuB_FFB_ClAADSB_EXAADaAAGqB_JXB_IlAADSAACKAACUB_SDB_NjAAByB_RXB_QFAAACAAAOAACiB_UlAADSAADeB_vjB_YhAAEAB_kBB_fFB_cXAAB2B_elAADAAAC-B_hDAAECB_jXAAB2AACUB_sDB_rFB_oXAAB2B_qlAAGkAAC-AAAOB_uXAAB2AAC4AACkCAWlCAHFB_-DB_1jAAGkB_3hAACKB_5BAAE2B_9XB_8VAAACAACkAABKCAABAAE2CAGhCADVAAGiCAFjAAEAAACkAADiCAVBCAOhCALVAAGiCANjAAEAAACkCAUDCARVAAHyCATjAAECAACkAACoAAAOAADqCA_TCA-XCAtFCAiDCAdBAADaCAfjAAEGCAhVAAACAACkCAkBAADaCAshCApVCAolAAGiAADICArjAAEAAACkAADCCA9BCA0DCAxVAAEuCAzjAAEWAACkCA8hCA5VCA4lAAGiAADICA7jAAEAAACkAACsAAAOAAC2AAAgCFKTCDtfCCGRCBFdAAAgCBHjAACCCBxhCBsFCBbBCBMDAADCCBOVAAAoCBQbAAEgCBSXAADaCBUZAAA4CBWlAAE2CBYnAAEeCBapAAE-AACQCBrDCBeVAAAoCBgbAAB4CBiXAABuCBkZAAA4CBmlAACKCBonAAEeCBqpAACOAACQAAAACBwBCBvDAADCAAASAAAOCB9FCB2BCB1lAAE2AAD2CB8lCB5VAAAoCB7XAAHeAAGEAAD2CCFDCCAVAAAoCCEXCCDlAAHeAAD2AAGEAAASCDMdCCvBCCgFCCLVAAAyCCNjAABQCCdhCCQDAADCCCSXAADaCCUZAAEmCCWbAAEgCCYlAAE2CCanAADwCCcpAAE-AACQCCfXAADaAAGECCiVAAAyCCmhCClDAADCAAASCCojAABQCCuDCCtXCCslAAHeAAD2AAGEAAASCCxVAAAyCDLDCDEhCDDFCC2jAABQCC4XAABuCC6ZAAEmCC8bAAB4CC-lAACKCDAnAADwCDCpAACOAACQAAAOCDGjAABQCDKXCDJlAAHeAAD2AAGEAAAACDohCDbFCDUBCDRlAAE2CDTXAADaAAGqCDaDCDXXAABuCDZlAACKAAGqAAAACDhVCDgBCDfDAADCAAASAAAOCDnjCDmBCDlDAADCAAASAAAOAACkCDsXCDrlAAHeAAD2AAGsCEvBCEuhCEPDCD-RCDzdAADiCD1jAAHuCD9lCD4FAACKCD6VAAAoCD8XAAHSAAIaAADICEKdCEJlCECVAAB8CEEFAACKCEGXAAHSCEIjAABQAAIaAADICEOXCENlAAHSAADIAAC2CEtFCEgRCEVdCEUlAAFQAADICEXXAADaCEZVAAAoCEbbAAEgCEfjCEelAADKAADIAAIaCEqdCEplCEkVAAB8CEmXAADaCEojAABQAAIaAADICEsXAADaAAC2AAASAAA-CFJDCFIFCFHhCE-RCE7dCE2XAACUCE4VAAAoCE6jAABQAAIaCE9lAACKAADICFCdCFBlAACKAADICFGXCFFlAACKAADIAAC2AAA-AAAOAAAACGqfCF7BCFkFCFPlAAE2CFjhCFaRCFZXCFUdAAH2CFWjAACqCFYZAAA4AAAeAABKCFidCFhXCFejAABQCFgVAAISAAAcAABKAADqAAD2CF6DCFnhAADCCFvRCFuXCFrVAAAoCFtjAACqAABOAABKCF5dCFyjAABQCF4XCF3lCF2VAAB8AABOAAD2AABKAABMAAASCGpDCGoFCGVhCGIRCGDdCGCXAACUAABKCGFlAACKCGHVAAAoAAAcCGSdCGLlAACKCGRXCGOjAABQCGQVAAHUAAAcAABKCGUlAACKAADqCGdRCGcXCGZVAAAoCGbjAACqAABOAABKCGndCGgjAABQCGmXCGllCGkVAAB8AABOAAD2AABKAABMAAAOAAAACHYXCHXlCHERCGvdAAGqCHDhCG6FCGzDAACKCG5bCG2VAAAoCG4jAACqAAByAACmCHCbCHBpCG-VAAAoCHAjAACqAAByAADWAACmAAA-CHWdCHVhCHOFCHJDAACKCHLVAAB8CHNjAABQAAByCHUBCHRVAAB8CHTjAABQAAByAAAOAAA-AAAgAADIAABKCM3RCKidCIzTCHefAAAgCICBCHjFCHilAAFQAADICH9LCHyhCHnVAAFyCHpDAADiCHvXCHsjAACiCHulAAGqAADICHxjAAEAAAIaCH8DCH1jAAHsCH3VAAEuCH7XCH6lAAGqAADIAAIaAACsCIBDCIAhAADiAAA-AAASCIqLCIXhCIWFCILDCIIjAAEACIKlAACKAADICINVAAFyCITXCIQjAACiCISlAAGqAADICIVjAAEAAAIaAAAOCIpFCIoDCIfXCIcjAACiCIelAAGqAADICIjVCIijAACkAAIaCInnCImpAAHgAADWAADGAADCAAAOCIyDCIxFCIwhCIvlAACKAADIAAA-AAAOAAAACKdfCJqBCJdLCJIDCI9FCI6hAADCCI8XAAH2AABKCI_VAAFkCJBhAADCCJHXCJEjAACiCJGlAAGqAAAcAABKCJMFCJLXAAH2AABKCJYhCJPVAAFyCJRZAAF0CJXXCJUjAACiCJWlAAGqAAAcAABKCJclCJbXAAGqAABKAACKCJhFCJgXAAH2AABKCJpDCJkhAADCCJoXCJnlAAGqAAD2AABKAAASCKQLCJ9hCJ8FCJxDCJwXAACUAABKCJzVAAFyCJ1ZAAF0CJ7XCJ4jAACiCJ6lAAGqAAAcAABKAAAOCKPFCKKDCKJXCKCjAACiCKEVAAACCKIbCKHlAAGqAAAcAACmAABKCKOlCKNXAAGqAABKAADeAAAOCKcDCKbFCKWhCKVXAACUAABKCKaXCKZlAAGqAAD2AABKAAAOAAAACKhXCKglAAGqAADIAABKCM2fCLxTCLIBCKpFCKolAAE2AACECLDLCK4hCKtDAADCCKvjAAEACKxVAAA0CKzZAAE6CK3XCK2lAAHeAACEAAGUCLCDCK7jAAECCK9VAAEuCLBXCLAlAAHeAACEAAGUAACgCLHDCLGhAADCAADsAAASCLkhCLjFCLWDCLTjCLOLAAEACLQXAABuCLSlAAB6AACECLVXAABuAAGUCLiLCLZjAAEACLbVAAA0CLdZAAE6CLhXCLglAAHeAACEAAGUAAAAAAAOCLwDCLvlCLsjCLrFCLqLAAGkAADsAAAOCLuXAAHeAAGUAACEAADMCMXBCMOLCL9jCL2DAAECCL8lCL5FAADACL7hAAEAAACgAACECMNXCMMlCMFDCMCFAAE2CMEVAAHyAAHWCMHFAAE2CMLhCMKVAAGiAAHWAACgAACEAABKCMWhCMTFCMSlAAE2AACECMVDAADCAAASAADsCM1FCMoDCMnlCMchAACKCMmLCMfjAAGkCMlXCMkbCMjVAAACAAHWAACmAABKAADsAACECM0hCMzLCMsjAAEACMyXCMxlCMwVAAGiAAHWAACEAABKAAAAAADMAAAOAACWCNtfCNsTCNrXCNSFCM9BAADaCNJhCNADAABuCNILCNDVAAA0CNFjAAB2CNHlAAHeAABcAAAACNLlAAHeCNRVCNQDCNPLAAACAAD2AADeAABcCNUlAAHeCNihCNdLCNcBCNZjAAB2CNbVAAA0AABcAAAOCNhBCNgDAADCAAASAAAOCNqDCNpVCNoBCNnLAAEuAAD2AAAOAABcAACKAABaAAAQCO1TCO0XCORBCOQlCNzFAADaCODhCN2DAAHSCOCLCOBdCOAbCN7jAAEACN_ZCN-pAAHGAADWAAA8AABgAACWAAASCOPDCOOLCONdCOIZAAEyCOMbCOLjAAEWAAA8AAAaAACWAAA-AACsAADICOzFCOiDCOhlCOWhAACKCOgLCOfbCOajAAEGCOedCOdZAAHIAAA8AACWAABgAAA-AADICOyhCOxLCOwdCOvlCOubCOpjAAEACOtZCOspAAHGAADWAAA8AABgAADIAACWAAAAAADCAAAOAABaAAAQCecTCPDfCO-XCO7lAAHeCO9jAAB2AAAMCPCVCPBjAAByAAAKAAAECZtJCUQHCRpFCP6LCPbDCPKXAAFwCPMRAAAQCPWdCPPlAAGOCPRbAAIGCPVVCPUjAAHWAAAKAAAECPaVCPZlAAIWAAGqAAAECPnXCPeBAADaCPmhCPhRAAAQCPjjAAFiCPllAAGuAAAMAADCCP5VCPqRAAAQCP4jCPtdAAHWCP3ZCP0BCPxbAAAmCPzlAADYAAGqCP2hAABOAADCAACSAAAKAAAECQWBCQLhCP-XAADaCQKVCQBRAAAQCQDlAADYCQJdCQGbAAEgCQIjAAHWAAAKAAGqAAAECQNXAADaCQPRAAAQCQVdCQUjCQTVAAHWAAAEAAAKAAGsCRKhCQtDCQiXCQbdAAHQCQdlAACKCQhVCQgjAAD0AAAMAAAICQklAACKCQsVCQrjCQodAAHWCQqRAAAQAAGqAAAKAAAECRJjCRAVCQxdAAHWCQzRAAAQCQ_ZCQ-nCQ9XCQ8bCQ7lCQ6pAACQAAEwAAEsAAFoAAHaAAE0AAFmCRIlCRHXCREdAAFqCRGRAAAQAAFkAAAEAAAIAAECCRojCRfVCROdAAHWCRQRAAAQCReDCRdZCRcnCRbXCRabCRZlCRYpAACQAAEEAAD2AAF2AAGsAABUAAF0AADCCRnlCRiRAAAQCRmdCRlXAAFqAAAEAAFyAAAIAAEACS9LCSaBCR_hCRuRAAAQCR6XCRxdAADsCR3VCR0jAABOCR2lAAGuAAAMCR5lAAGuAAAICR-VCR9jAABOAAAKAAAECSBDAAAACSZjCSIdCSFVAAHWCSHXAAFqAAAECSKRAAAQCSYVCSXZCSWnCSVXCSUbCSTlCSSpAACQAACOAACKAACaAACUAACIAACYAACcAAB-CS8jCSjhCSeRAAAQCSgdAADsCSiVAABOAAF8CSpdCSmVAAHWCSoXAAFqAAAECSrRAAAQCS7DCS6VCS5ZCS4nCS3XCS2bCS1lCS0pAACQAAE-AAE2AAGAAAH2AAFAAAF-AAF8AADCAAG2CUPDCT0hCTbBCTSVCTDRAAAQCTJXCTGlAAG6CTIjAAESAAAMCTLdAADMCTRjCTQZCTPlAAG6AAGqAACSAAAKCTaXCTVdAADMCTXRAAAQCTZlAAHSAAAIAAAECTzjCTidCTfVAAHWCThXAAFqAAAECTkRAAAQCTyVCTxZCTwnCTvXCTubCTtlCTspAACQAAE-AAE2AAGAAAH2AAFAAAF-AAF8AAG2CUOjCT9dCT4VAAHWCT8lCT7XAAFqAAAEAAAICT_RAAAQCUNVCUMZCULnCUKXCUJbCUIlCUHpAACQAAEEAAD2AAF2AAGsAABUAAF0AAFyAAEAAAASCW0RCVldCVMFCUrlCUWBAAFQCUgDCUZLAAIUCUbhAACKCUdXAAGqCUfVAAC-AAAECUiXAAGqCUmLCUlVAAC-AAAECUqjCUpVAACkAAAEAAAKCU3LCUyXCUvDAAFwCUxjAACiAAAMCU2VCU1jAACkAAAKAAAECVLhCVCBCU7XAADaCVBVCU-bAAEgCVAjAACkAAAKAAAECVKDCVFXAACUCVJVCVIjAACkAAAKAAAEAAEsAAD2CVYjCVPVAACkCVTLCVSXAACiAAAECVXDCVWXAACiAAAEAAASCVkBCVfhCVcDAADiCVeLAABMAAASCVjDCViLAAAAAAEAAAB-AAG2CWXFCWGLCVxXCVqDAAFwCVwlCVtBAADaCVvhAAGuAADCAACECWFjCWEVCV3DCV2lAAIWAACECWDZCWABCV7bAAAmCV_nCV-lAADYAACEAAAqCWChAABOAADCAACSAAAEAAAKCWWhCWVlCWKDAACKCWUBCWNbAAEgCWPXAADaCWTjCWSVAADYAAAEAAAKAAD4AACEAADsCWzjCWkLCWjBCWghCWdVAABOCWfXAAFiAAAECWiDAAAAAACgAAFuCWyDCWxhCWwBCWrVCWqnAAG4AADwCWvlCWuXAAESAAAEAAAIAAFuAADsAAASAABQCZsXCX_LCXGFCXFVCW6DAAFsCXEbCW9BAADaCXDhCXAjAABOCXClAAGuAAAMAADCAABgAAAoCX0dCXhBCXgbCXRhCXMlAAGuCXQVCXPjAABOAAAMAAAICXTDAAAACXflCXepCXdVCXcZCXbjCXanAACQAACIAAB-AAA4AAAoAACOAACKAABgCXzlCXybCXlhAAGuCXxDCXwpCXvVCXuZCXtjCXsnAACQAAFAAAG2AAA4AAAoAAE-AADCAABgAAE2CX-BCX9VCX6hCX5jAABOAABQCX8DAAAAAACgAAAoAAFuCZZdCY2hCYbFCYabCYFBAADaCYNDCYIlAACKCYMVCYLjAAD0AAAMAAAICYZlCYYpCYXVCYWZCYVjCYUnAACQAAE0AAECAAA4AAAoAAEwAAEsAABgCY1DCYmBCYlVCYkbCYhlAAG6CYjjAAESAAAMAABgAAAoCY0bCYzlCYypCYxVCYwZCYvjCYunAACQAAFAAAG2AAA4AAAoAAE-AAE2AABgAAASCZYVCZJFCZIbCY7BAADaCZHpCZGDCZFjCZEZCZDlCZCnAACQAABUAAD2AAA4AAEAAADCAAEEAABgCZXDCZWZCZVnCZUjCZTlCZSpCZRbAACQAABgAAEEAAD2AAEAAABUAAA4AAASAAAoCZrhCZkBCZjlCZibCZfFAADaCZhDAAHSAAASAABgAACECZqDCZpFCZolAACKAACEAAFuAAD4AADsAABaCcRBCagRCaflCZ6FCZzdAAFQCZ1XAADaCZ5jCZ4VAADYAAAEAAAKCaShCaFXCZ-dAAGqCaEHCaBLAAG0CaDDAAHSAAASAACWCaRVCaQjCaJdAACkCaPHCaMLAADoCaODAAG6AAASAACWAAAKAAAECaeDCadLCaadCaXXAAGqCaZVAAC-AAAECacHAAEOAACWAAA-AACsAADICbqHCbBdCbAlCarFCamXAADaCaqjCapVAADYAAAEAAAKCa7DCayXCavhAAHSCaxLAAHMAAA-Ca6jCa5VCa2hAAG6Ca4LAAICAAA-AAAEAAAKCa_LCa-hAADsAACsAAASAADICbpXCboVCbFFAADaCbXhCbKDCbJlAAG6AADICbWbCbVpCbUlCbTZCbSjCbRnAACQAADUAABWAAEKAADIAADWAAEMCbnDCbmLCblZCbknCbjjCbibCbhlCbgpAACQAADWAADIAAEMAABWAADUAAEKAAA-AACsAAEIAAC2CcQXCcPdCcOlCcNbCbwFAADaCb-hCbzDAAHSCb9pCb8ZCb7VCb6jCb5nAACQAADUAABWAAAoAAA4AADWCcMLCcLDCcKZCcJnCcIVCcHjCcGpAACQAADWAABWAAAoAADUAAA4AACsAAA-AABgAADIAACWAABaCebFCc8RCcnDCcmlCcXhAACKCclLCceHCcbXAAEQCcdVAAHiAAAECckdCchXAAGqCcjVAAC-AAAEAACWAAA-AADICc7LCc6hCc5jCcwVCctHAADoCcvdAACkAACWCc4lCc3XCc0HAAEYCc2dAACiAACWAAAEAAAIAABWAADCAAAACd2HCdLdCdGDCdFlCdChAACKCdELAAGOAAA-AADICdKLCdJhAADsAADCAAAACd1VCdsLCdrXCdqZCddDCdcjCdThAAD0CdbnCdabCdZlCdYpAACQAADWAADIAAEMAADUAABWCdphCdonCdnjCdmbCdllCdkpAACQAADWAADIAAEMAABWAADUAADCAAEKAAC2Cd0hCdzDCdyXCdxpAACOAADWAAC2AAAAAAA-AAEICeadCeZjCeYVCeXnCeKhCd_DCd-lAAB6AADICeJZCeIlCeHpCeGXCeFbAACQAABgAABaAADWAADIAAA4CeWLCeVZCeUlCeTpCeSXCeRbAACQAABgAABaAADWAADIAAA4AAA-AADUAAAoAABWAACWAAAOCxsJCqZHCjwLCg3fCf2FCe_DCe0RCelXAAEQCenlAAGQCepbAAGGCezVCeshAAA-CeyjCevdAACWCexZAAA8AAAiAAAKAAAECe2dAACWCe4lAAGQCe-VCe9XCe8jAAFOAAAMAAGqAAAICfZBCfORCfDXAAFKCfNVCfGlAAE2CfIdAACWCfMjCfLZAAA8AACSAAAKAAAECfQdAACWCfSlAAE2CfYVCfXXCfWjAADgAAAMAAGqAAAICfbhAAA-CfrXCfkRCfflAAH-CfjVCfijAACeAAAMAAAICfoVCfndAACWAADiCfqdAACWAADiCf1VCf0jCfxRCfwZAAA8AACSCfzdAACWAADiAAAKAAAECgWBCf5hAAA-Cf7DAAAACgVjCgERCf_XAACeCgDVCgCZAAA8AACSAAAECgGdAACWCgUVCgTZCgSnCgRXCgQbCgPlCgOpAACQAACOAACKAACaAACUAACIAACYAACcAAB-Cg2VCghRCgahAAA-CggXCgdlAAHoCgfjAACeAAAMAADaCgjdAACWCglhAAA-Cg1DCg0XCgzZCgyjCgxnCgwbCgvlCgupAACQAAF4AAFQAAEgAAF6AAHqAAEiAADaAADiAAE8CiPFCh4VChTRChGXCg9DAAD-Cg_BAAFIChFhChCjAADoChElAAGyAAAMAADCChSlChJDAAHiChRjChMdAACkChOhAADoChQBAAIYAADCAAAKAAHeCh3dChgDChdjChYhAADsChaXAAD8ChclAAGOAAHeChflAAGOAAAMChsXChpBChkjAAEoChoZChnlAACAAAAMAABAChrhAADsAADCCh2jCh1ZChyBChxlAACAAAHeCh0hAADsAADCAACSAAAKAAAgCiOXCiNlCiCdCh9DAAGOCh_BAACACiBhAADsAADCCiMRCiFDAAEQCiLbCiIBAAFKCiKhAAG0AADCAABsAAAgAAAIAAAECjFBCikhCibVCiYRCiVjAADoCiXlAAGyAAAMCiadAADsAAAgCijXCiilCifRAAG0CihdAADsAAAgAAAIAAAECimDAAAACjEVCjDjCjCZCi3RCisdAACkCi2nCi1XCi0bCizlCiypAACQAACOAACKAAB4AABuAACICjBXCjAbCi_nCi-lCi9pAACQAACOAACKAACIAAB4AABuAACGAAB-AACMCjvVCjujCjbRCjKhAADoCjaDCjZZCjOdAACkCjYnCjXXCjWbCjVlCjUpAACQAAE-AAE2AAEgAADaAAFAAAEiAADCCjtdCjsZCjfhAADsCjrDCjqnCjpXCjobCjnlCjmpAACQAAE-AAE2AAEgAADaAAFAAADCAAEiAAAgAAG2AAE8Cn2hClPBCkwFCkPfCkERCj3XAAFKCj5lAAE2Cj7bAAGgCkDVCkCjCj_DAADCCkBZAAA8AAAiAAAKAAAECkGlAAE2CkIdAACWCkOVCkNXCkMjAADgAAAMAAGqAAAICknVCkWRCkTXAAFICkVlAAIYAAHeCkmdCkhjCkaDAADMCkcXAAEoCkgZCkflAACAAAHeAACSCklXCkklAACAAAAMAAAKAAAgCkvlCkuXCkrdAACACktRAAFKAAAgAAAEAAAIClODCkzfAADCClFVCk8RCk3jAAFECk7XCk6lAAG-AAAMAAAKClAXCk_dAADMAAAgClEjClDdAADMAAAgAAAKClNjClMXClJRAAFGClLdAADMAAAgAAAEAAByAAASCmzDCl0FClhXClUlAACKClcfClXRAAH8ClbVClajAAD0AAAMAAAIClgVClfjAAD0AAAMAAAICljlAACKClzVClyjClrRClqfClpZAAA8AACSAAHeClxZClwdClvfAACWAAHeAAGqAACSAAAKAAAECmQfCmPVCl-RCl9XCl6lAAHoCl8jAACeAAAMAADaCmAdAACWCmOXCmNZCmMjCmLnCmKbCmJlCmIpAACQAAF4AAFQAAEgAAF6AAHqAAEiAADaAAE8CmyVCmxjCmiRCmhZCmWdAACkCmgnCmfXCmebCmdlCmcpAACQAAE-AAE2AAEgAADaAAFAAAEiCmwdCmvZCmunCmtXCmsbCmrlCmqpAACQAAE-AAE2AAEgAADaAAFAAAEiAAAgAAG2AAE8CnRfCnQFCnPXCm-RCm9VCm6lAAHoCm8jAACeAAAMAAEuCnAdAACWCnOVCnNZCnMnCnLjCnKbCnJlCnIpAACQAAFeAAFSAAEqAAHsAAFgAAEyAAEuAAGoAAASCn1FCn0VCnzjCnkRCnjXCnYdAACiCniZCnhnCngbCnflCnepAACQAAEwAAEsAAEqAAE0AAEyAAGoCnydCnxZCnwnCnvXCnubCntlCnspAACQAAEwAAEsAAEqAAGoAAE0AAEyAAAgAAECAAEuAAASCpSfCofFCn8BCn7lAAE2AAD2CoSXCoRlCoARAAH-CoCdAACWCoQDCoPVCoOZCoNnCoMbCoLjCoKpAACQAAEEAAEAAAF2AABUAAF0AAFyAADiAAD2CoeDCodjCocVCoZRCoYZAAA8AACSCobdAACWAAGsAAAEAAAKAAGoCpRDCpIVCopRCoojColZAAA8ConXAACeAACSAAEACordAACWCpHXCo6BCo5ZCo4nCo3jCo2bCo1lCo0pAACQAAEEAAD2AAF2AAEAAABUAAF0CpGZCpFjCpEnCpDbCpClCpBpAACQAAEEAAD2AAEgAABUAAEAAAEiAAGsCpQlCpPXCpMRAAH-CpOdAACWAAFyAAAEAAAIAAASCqIDCqHVCqGXCqFZCqEnCpvRCpadAAC8CpmBCpdFAAFICpljCpkbCpjlCpipAACQAAEEAAD2AAE4AAEACpujCptbCpslCprpAACQAAEEAAD2AAE4AAEACqDdCqCjCp7BCp0FAAEoCp6bCp5lCp4pAACQAAEEAAD2AAE4CqBbCqAlCp_pAACQAAEEAAD2AAE4AAEAAAAgAABUAAE6AAB0AAA0CqYBCqXFCqWVCqVXCqORAAFICqUZCqTdCqSjAAEoAAEAAAAgAAE6AAB0AAA0AAASAADCCt5RCq8dCqjVCqejAACkCqiXCqhlAAC-AAAMAAAKCq7XCq4fCq1FCqoBAAH2CqwDCqrhAACUCqtLAAH4CqvlAAGqAAAICq0LCqzlAAGqAAAIAAEuCq3lAAGqAAAICq6lAAGqAAAIAAAECsgfCrxLCrWFCrVlCrCDAAGQCrEBAAE2CrGhAAA-CrUXCrTbCrSnCrRZCrQVCrPjCrOpAACQAADyAABQAAFYAAFaAADwAAFcAAGmAACECrcBCrZDAAAACrbhAAA-AACgCrwVCrfhAAA-CrvDCruZCrtjCrsnCrrXCrqbCrplCropAACQAADyAACEAAEgAADaAADwAABQAAEiAACgAAE8CsfhCsIDCsHlCr2FAACKCr4BAADCCsGZCsFVCsEXCsDnCsCbCsBjCsApAACQAADyAABQAAEgAADwAADaAAE8AAEiAACECseFCsNBCsMlAAE2AACECsdXCscVCsbZCsanCsZjCsYbCsXlCsWpAACQAADyAACEAAEqAABQAADwAAEyAAEuAAGoAAASAADsCt4VCt3jCtQLCs9FCs8ZCs7lCsyDCsphAAB6CsxnCswXCsvbCsupAACQAADyAAEkAAIKAADwCs6nCs5XCs4bCs3pAACQAADyAAEkAAIKAADwAACEAAEmCtPBCtADAAAACtOhCtNZCtMnCtLXCtKbCtJlCtIpAACQAADyAACEAAEkAAIKAADwAAEmAACgAAFuCt2hCtlDCtWFCtVlAAB6AACECtkBCtjZCtinCthXCtgbCtflCtepAACQAADyAACEAAEkAAIKAADwAAEmAAFuCt1BCt0FCtzZCtynCtxXCtwbCtvlCtupAACQAADyAACEAAEkAAIKAADwAAEmAAASAAD4AADsAABQAAAyCxDdCv0fCvzXCu6BCu5bCuilCuBFAAE2CuHhCuEDAADCCuGLAAA-AAASCuVLCuKDAAAACuUpCuTVCuSZCuRjCuQnAACQAACIAAB-AAA4AAAoAACOCuhpCugVCufDCueZCudjCucnAACQAABUAAEAAAA4AAASAAAoAAEECuuhCutVCumDAADCCusjCupFAADgCurLAAA-AAASAAAMAAAICu4LCuxDAAAACu3FCu2VCu1jAADgAAAMAAAIAACKAAD2AABgCvyFCvfDCvGhCu_lAACKCvFVCvEZCvDjAAD0AAAMAAA4AAAICvQLCvPbCvKlAAGQCvOVCvNjAAFOAAAMAAAIAABgCveVCvdZCvcnCvbjCvabCvZlCvYpAACQAAEEAAD2AABgAAEAAABUAAA4AAAoCvxLCvwbCvjhAAA-CvvlCvunCvtZCvsVCvrjCvqpAACQAAFUAAHuAAAoAAA4AAFWAAFMAABgAAEOAABYAABaCxCVCxBjCwcLCwbZCwanCwFBCv8DAAAACwEXCwDbCwClCwBpAACQAAEcAAEaAABgAABaCwZFCwYlCwRDCwKhAAB6CwQXCwPbCwOpAACQAAEcAABgAABaCwXpCwWXCwVbAACQAABgAABaAAEcAAEaAABYAAEeAAA4CxAhCwxDCwiFCwhlAAB6AAEaCwwBCwvZCwunCwtXCwsbCwrlCwqpAACQAAEcAAEaAABgAABaAAEeAAA4AABYCw_BCw-bCw9pCw8XCw7lCw6ZCw5nAACQAAEeAAA4AAEaAABaAAEcAABgAAEOAABeAACCAAAoCxrfCxqVCxpjCxYBCxLFCxKlAADAAACECxThCxSbCxPDAADCCxRLAAA-AAASAABgCxXLCxWDAAAAAACgAADsCxkDCxjFCxehCxdlAAB6AACECxiLCxhXAAFOAABaAADsAABYCxohCxnLAAA-AAEOAADiAABQAAAoAAAgC4KfC01BC00XCzNRCy0lCxzFAAE2CyzbCx2dAAGqCyKhCx9HCx6LAAG0Cx8DAADCAAASCyJpCyIVCyBDAADCCyHZCyGjCyFnAACQAADwAABQAABGAAA6AADyCymLCyZDCyOHAAIcCyYpCyXVCyWZCyVjCyUnAACQAADwAABQAABGAAA6AADyCylHCykpCyjVCyiZCyhjCygnAACQAACIAAB-AABGAAA6AACOAACgCyypCyxjCywnCyvDCyuVCytZAACQAABGAAA6AAASAABUAAEAAAEEAACmCzMVCzLjCy4dAACiCzKHCzBLCy8hAADoCy-FAADgCzADAAD6AACKCzJbCzIhCzFFAADgCzHDAADCAAASAAD2AACmAACEAAAMAAAIC0NdC0MbCz3lCzSFAAE2CzahCzZHCzWDAADCCzYLAADsAAASAAAQCzqLCzpHCzeDAAD4CzopCznVCzmZCzljCzknAACQAACIAAB-AABGAAA6AACOAAAQCz2pCz1VCz0DCzzZCzyjCzxnAACQAABUAAEAAABGAAASAAA6AAEEC0LVC0KjCz7FAADgC0DhC0CHCz_DAADCC0BLAADsAAASAAAQC0JLC0IDC0HHAAD4AAAQAACKAAD2AAAMAAAIAACmC0zHC0ylC0RFAAE2C0hhC0gbC0fpC0eVC0XDAADCC0dZC0cjC0bnAACQAADmAACuAABGAAA6AADuAACmC0xLC0wDC0vbC0uVC0tpC0sZC0rjC0qnAACQAADmAACuAABGAADuAAA6AACmAACoAABMAADqAAAQAABKC4JFC2oDC2nXC1sRC1ZlC08hAACKC0-dAAGqC1YbC1NLC1CHAAEQC1MpC1LVC1KZC1JjC1InAACQAADwAABQAABGAAA6AADyC1XpC1WjC1VnC1UVC1TZAACQAABGAAA6AABUAAEAAAEEAACmC1rVC1edC1djAACiAAAMC1qHC1hLAAD-C1phC1oZC1nbC1mjAAD0AAAMAACmAABGAAD2AACEAAAIC2mHC2RdC14hC1xlAACKC13VC12ZC11jAAD0AAAMAABGAAAIC2CLC2BbC18lAAGOC2AVC1_jAAD8AAAMAAAIAACmC2QVC2PZC2OnC2NjC2MbC2LlC2KpAACQAAEEAAD2AACmAAEAAABUAABGAAA6C2lVC2WhC2VjAAD0AACuC2kLC2jbC2ipC2hjC2gZC2flC2enAACQAADmAADqAABGAACuAADuAACmAABMAAA6AAAQAABKC3ghC3fXC3KRC3JVC20dC2zLC2wjAACiC2ylAAC-AAAMAAAAC3IbC29HC28LC25jAADoC27lAAGyAAAMAAAAC3HZC3GjC3FnC3ElC3DpAACQAADyAACEAADwAABQAABGAACmAAA6C3eHC3dLC3OdAADsC3cVC3bbC3apC3ZjC3YZC3XlC3WnAACQAADmAADqAABGAACuAADuAACmAAA6AAAAAAAQAABKC4ILC3_HC3-VC39jC38ZC37nC3yRC3pdAACkC3xXC3wbC3vlC3upAACQAADkAADeAACmAABKC36lC35pC34XC33bAACQAACmAABKAADkAADeAADcAABGAAGCAAA6C4HRC4GdC4FVC4EjAACkAAGCAAA6AADMAAAQAAAAAAAOC5eRC5dVC5cjC4PdAACkC5bHC42LC4ThAADoC4lFC4kbC4XDAAGGC4jBC4iXC4hpC4gZC4flC4enAACQAADUAADIAABGAADWAABKAADCAACmC41BC40DC4zZC4ynC4xXC4wbC4vlC4upAACQAADWAADIAACmAABKAADUAABGAACsAAAOC5ahC5LFC48DC47lAAB6AADIC5KBC5JZC5InC5HXC5GbC5FlC5EpAACQAADWAADIAACmAABKAADUAABGAAAAC5ZBC5YbC5XpC5WXC5VlC5UZC5TnAACQAADUAABGAADIAABKAADWAACmAAAOAAA-AACWAABWAAA6C6yHC6xdC6wVC6vjC6KLC53FC5oDC5nXAAD8AABKC52ZC51nC5shAADsC50lC5zpC5yXC5xbAACQAACmAABKAADWAADIAADUAABGC6JBC6IZC6HnC58hAADsC6GDC6FXC6EbC6DlC6CpAACQAADWAADIAACmAABKAACsAADUAABGAAAOC6uhC6fFC6QDC6PlAAB6AADIC6eBC6dZC6cnC6bXC6abC6ZlC6YpAACQAADWAADIAACmAABKAADUAABGAAAAC6tBC6sbC6rpC6qXC6plC6oZC6nnAACQAADUAABGAADIAABKAADWAACmAAAOAAA-AABWAAA6AAAgAAAQ"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03745
