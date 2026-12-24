module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel03343MaskWindow011

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1408, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [132], [257], [258], [513], [260], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133126, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133221, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263269, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393222, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨397968, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12294, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12480, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12944, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨49920, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49176, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2440, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312629, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61749, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨345349, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94469, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1052678, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50512, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨53584, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨8584, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052864, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98453, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1323, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨4395, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨594216, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4424, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨52624, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312720, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340064, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51600, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426128, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨333920, ⟨[(2,8), (3,8), (3,9), (4,9), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨84229, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148736, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨51509, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149760, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3373, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541952, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨279808, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨163920, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨532486, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2613, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165376, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1686, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8848, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053328, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82837, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨168448, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166400, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨397704, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨479493, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82061, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨90373, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458757, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296448, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨410512, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328800, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨99936, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨198, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨4688, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨541520, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨279440, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065872, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297472, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨196805, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨81960, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨196611, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨278573, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327685, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279595, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨328707, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1085491, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨557107, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨4659, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨281112, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨164680, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨565301, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294965, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118211, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589827, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨198661, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147499, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨149549, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295056, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114272, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589920, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1081488, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557136, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨149016, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨6336, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101024, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103008, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107168, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082248, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557896, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨100869, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101059, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98387, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1114117, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590021, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114307, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100037, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨99843, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨103109, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨107013, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102915, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨107203, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86469, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86275, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨90563, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165144, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨81995, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨57744, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198192, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨163891, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨1587, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263733, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84384, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83296, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨133683, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨86368, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨90528, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2349, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133419, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198952, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨166168, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨50760, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨199216, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨53832, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨532672, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540744, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨57992, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065096, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51848, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197928, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨84419, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263469, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83203, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83397, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨533043, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨147528, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨329000, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨329264, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨280832, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨297240, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨557206, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨4494, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨102683, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53654, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨53555, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨540814, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨53902, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨540715, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨53803, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨557966, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨99112, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557867, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨99213, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨295816, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278664, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149640, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2646, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330288, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨533072, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330323, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨294998, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147598, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨327875, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨286976, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨786624, ⟨[(3,8), (4,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133448, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨295987, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4758, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨12451, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1422, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨50830, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨541590, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨50731, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨82736, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨50582, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3235, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591245, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨166032, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198816, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295725, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082157, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8493, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065005, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57901, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨94347, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99147, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨106781, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081397, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99611, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨86555, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨83483, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8757, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90653, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065781, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279349, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82771, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨57653, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541491, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨50483, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082190, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295758, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8526, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081430, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57686, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065814, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279382, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8790, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065038, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278606, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57934, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163990, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨330024, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨2382, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330059, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨263331, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51790, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198293, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨94285, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51757, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3173, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148374, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨279624, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393379, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148275, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨164651, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨296016, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨164750, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨110677, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101523, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100637, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51542, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨151808, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨434688, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨84509, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bi2PAjnNANAJAGNfACATAA3RAAIdAAAeAAKHAAAQAAMlAADGAAghAAPLAABAAAZBAASFAAA-AAUDAADkAAWZAACOAAYjAABmAAAIAAbjAABmAAfDAAeFAACMAACiAADAAAsFAAjDAACMAAlZAACOAApBAAoLAAAMAACeAArjAABmAACgAAujAABmAA2BAAxZAACOAA1DAA0LAAAsAACeAAAIAACCAA5lAADGAA7jAABmABbFAA-DAACMABOhABBBAAA-ABJdABEHAAAgABGLAABAABIZAACOAABEABLLAABAABNVAAAcAABaABYdABRHAAAgABXBABULAAAMABWXAAA8AAEaAACgABaVAAAcAABaAB1dABohABnDABgBAADkABiHAAAgABkLAABAABmbAABwAAGWAAAIABqHAAAgAB0BABtZAACOABzDABwLAAAsAByVAAAcAAEuAAAIAACCAB7hAB4LAABAAB6XAAA8AABeAB_BAB-ZAACOAAH8AACCACClAADGAE2RADZdACGHAAAgACwFACJDAACMACdhACMBAAA-ACOXAABQACQLAABAACSZAAAyACUnAADQACWVAAAwACYbAAECACajAABmACcpAADOAACYACfXAABQAChnAADQACvBACkZAAAyACmLAAAMACoVAAAwACqbAAECACsjAABmACupAADOAACYAAC6ACyXAABQADIhADFDAC2BAADkAC4LAABAAC6ZAAAyAC8nAADQAC-VAAAwADAbAAECADCjAABmADEpAADOAACYADHjAABmAAACADKjAABmADYBADXDADOZAAAyADQnAADQADSVAAAwADUbAAECADWpAADOAACYAAACAACCAELFADcDAACMAD2BADfhAAA-ADlXADiHAAAiADkLAAAMAACeADnLAAAMAD1HADqZAABIADsnAADQADuVAADMADwbAAA0ADyjAABmAD0pAADOAACYAACeAD4jAABmAEKhAEHHAD8ZAABIAD-nAADQAEAVAADMAECpAADOAEEXAAAiAEGbAAA0AACYAEJLAABAAADAAACgAENjAABmAE1DAEiBAERhAADkAETLAAAsAEhHAEWZAABIAEYnAADQAEaVAADMAEcXAAAiAEebAAA0AEgpAADOAACYAACeAE0hAExHAEmZAABIAEonAADQAEqVAADMAEspAADOAEuXAAAiAEwbAAA0AACYAEzLAABAAACiAACCAAAIAE4jAABmAFsdAFTFAE8DAACMAFIhAE_BAAA-AFBHAAAgAFDLAABAAFHZAFGXAADUAAEYAABEAFSBAFLLAAAMAFNHAAAgAFRXAFQVAAAWAAEuAAEaAACgAFrDAFghAFXBAADkAFZHAAAgAFbLAABAAFfXAFeVAAAWAAEyAAEWAFqBAFjLAAAsAFlHAAAgAFpXAFoVAAAWAAEuAAEaAACCAAAIAGCBAF3DAFwhAADkAFyLAAAsAF2VAF1XAAAWAABeAABaAGBFAF6LAAAMAF8hAAA-AGAVAF_XAAAWAABeAABaAAAIAGIhAGHXAGGVAAAWAABaAABeAGMFAGLDAACMAACgAACCAMxTAK4dAHnRAGSHAAAQAGUlAACUAG-FAGXDAACMAGrhAGaBAAB0AGcLAAGGAGeZAACOAGgnAACSAGiXAAA8AGkVAAAcAGmbAABwAGojAACQAGqpAACWAACYAGtZAACOAGvnAACSAG9BAGyXAAA8AG0LAAAMAG2VAAAcAG4bAABwAG6jAACQAG8pAACWAACYAAC6AHAZAACOAHWhAHDLAAGGAHTDAHGBAAGyAHInAACSAHKXAAA8AHMVAAAcAHObAABwAHQjAACQAHSpAACWAACYAHVjAACQAAAIAHYjAACQAHmBAHlDAHcnAACSAHeVAAAcAHgXAAA8AHibAABwAHkpAACWAACYAAAIAACCAIzHAHqlAAFgAIQFAHtDAACMAH_BAHwhAAB-AHyXAAA8AH0bAABwAH2pAAEqAH4VAAAcAH6ZAACOAH8jAAE6AH-nAAEmAACYAIBZAACOAIDjAAE6AIPhAIGnAAEmAIIVAAAcAIKpAAEqAIMXAAA8AIObAABwAACYAACgAISjAAE6AIyDAIjBAIWZAACOAIYnAAEmAIaVAAAcAIchAAEAAIeXAAA8AIgbAABwAIipAAEqAACYAIxhAImZAACOAIonAAEmAIqVAAAcAIspAAEqAIuXAAA8AIwbAABwAACYAACCAAAIAI1ZAACOAJ9LAJYhAI5lAAC-AJJFAI8BAAAMAI-XAAA8AJAbAABwAJCVAAAcAJEnAADKAJGjAABUAJIpAADIAACYAJLjAABUAJXDAJOnAADKAJQVAAAcAJSpAADIAJUXAAA8AJWbAABwAACYAAAIAJgBAJbFAAAMAJdDAAAsAJfbAABwAAAUAJuDAJjFAACMAJtlAJmVAAAcAJonAAF0AJqXAAA8AJsjAAAOAAC8AACkAJ4FAJ3nAJybAABwAJ0VAAAcAJ2lAAF0AACoAAC6AJ8jAJ7bAABwAAAUAACgAKXDAKAFAACMAKCXAAA8AKWBAKRhAKGlAAFwAKInAAC6AKKVAAAcAKMbAABwAKOjAACgAKQpAADqAACYAKVlAKUnAAF0AABGAAHSAAEWAK3BAKyFAKphAKcjAACcAKenAADoAKgVAAAcAKiXAAA8AKkbAABwAKmlAACkAKopAADmAACYAKrVAAAcAKxnAKubAABwAKwlAAF0AAE8AABGAK0XAAA8AK2bAABwAAAUAABEAK6ZAACOAK8VAAAcAMsRAK_XAAA8ALxFALCbAABwALkhALRBALGlAACkALIDAACMALKLAAAMALMnAADoALOjAACcALQpAADmAACYALbLALUlAAC-ALWnAADKALYjAABUALapAADIAACYALdDAACMALfHAAAQALjlALinAAF0AAFSAACmALmDAACMALsBALpLAAAMALrHAAAQAACeALwlALvnAAF0AAC6AACoAMrDAMchAL_nAL2BAAC6AL4bAABwAL6LAADKAL8HAAAQAL-lAAF0AACiAMLBAMCLAAAsAMEbAABwAMGjAACgAMIlAAFwAMKpAADqAACYAMNHAAAQAMXLAMQjAABUAMSbAABwAMUlAAC-AMWpAADIAACYAMbjAMalAAAOAACiAADCAMkBAMfbAABwAMhLAAAsAMjHAAAQAACeAMqlAMnHAAAQAMpjAAAOAAC8AACkAAAAAMwjAMvlAAAOAABkAABaAM3jAM0lAAAOAM2XAAA2AACaAM7lAM6VAADEAABsAM_XAM-VAAAWAABsAAB4AWSHAQTdAOMRANlhANGLAACeANQBANJFAAB-ANLDAAEAANNjAAE6ANPlAAFgAAAIANSjAAE6ANUlAAFgANgfANXTAAAeANdDANaFAACMANcVAADMAAEKANfXAAAiAAEQANkDANjFAACMAAC2AAEGANnjAAE6ANplAAFgAN7FANsDAACMAN0TANvfAAAeANzBANyLAAAMAABAAACgAN6BAN3LAAAMAN5VAADMAAEEAACgAOLBAOETAN_fAAAeAODDAOCLAAAsAABAAAAIAOGXAAAiAOKLAOJDAAAsAAACAAEgAACCAOOlAAFgAPUFAORDAACMAO1hAOUBAAB-AOWLAACeAOyfAOnTAOaXAAEsAOcZAAEiAOenAAEmAOgVAAEeAOibAAEoAOkjAAE6AOmpAAEqAACYAOrXAOqZAADUAACuAOtnAAEmAOxZAOwbAAAYAAE4AACuAO0jAAE6AAEGAPRBAO4LAAAMAPKTAPJfAO8XAAEsAO-ZAAEiAPAnAAEmAPCVAAEeAPEbAAEoAPGjAAE6APIpAAEqAACYAABAAPQXAPNjAAA2APPVAAAWAAEEAAFmAPTjAAE6AACgAP2hAPXLAACeAPzDAPaBAAEAAPyfAPrTAPeXAAEsAPgZAAEiAPinAAEmAPkVAAEeAPmbAAEoAPojAAE6APqpAAEqAACYAPxXAPujAAA2APwVAAAWAAEKAABqAAC2AP1jAAE6AAAIAQSBAP5jAAE6AQRDAP8LAAAsAQMTAQLfAQAZAAEiAQCnAAEmAQEVAAEeAQGXAAEsAQIbAAEoAQKpAAEqAACYAABAAQQXAQPVAAAWAAEEAAEgAAAIAACkAVbRASILARhhAQiBAQZFAAAMAQbDAAAsAQdXAAAiAQflAAC-AQhjAABUAAACAQkXAAAiAQmlAAC-ARGTAQpfAAFYAQrZAABIAQ3DAQubAAA0AQwVAADMAQynAADKAQ0jAABUAQ2pAADIAACYARDFAQ6nAADKAQ8VAADMAQ-bAAA0ARAjAABUARCpAADIAACYARFjAABUAAACARIZAABIARKjAABUARgfARVDARObAAA0ARQVAADMARSnAADKARUpAADIAACYARfFARYnAADKARaVAADMARcbAAA0ARepAADIAACYAAACAAB2ARtBARkFAAAMARmDAAAsARoXAAAiARqZAABIARsbAAA0AAAUAR3DARwFAACMARyXAAAiAR2lAR1jAAAOAAC8AACkASHjAR6XAAAiAR8lAAAOAR-ZAABIASGFASDTASCVAADMAACoASFVAADMAACoAACkAACgASKXAAAiATqFASNDAACMATHBASwhASRlAACkAShTASUfAAFcASWnAADoASYZAABIASaVAADMAScbAAA0ASejAACcASgpAADmAACYASvfASknAADoASmZAABIASoVAADMASqbAAA0ASsjAACcASupAADmAACYAACaATCTATBfAS0lAAFeAS2ZAABIAS4nAADeAS6VAADMAS8bAAA0AS-jAACyATApAADcAACYAABAATGlATFjAAAOAAEgAAFmATjTATafATLlAAFeATNZAABIATPnAADeATZhATSVAADMATUbAAA0ATWjAACyATYpAADcAACYAAC6ATcZAABIATinATflAAF0AThVAADMAAF4AACsATpjATmlAAAOAToVAADMAAEIAAEQAU2TAUNfATulAAFeATwjAACyAUMDAT_BAT0hAAGeAT2ZAABIAT4nAADeAT6VAADMAT8bAAA0AT-pAADcAACYAULhAUCZAABIAUEnAADeAUGVAADMAUIbAAA0AUKpAADcAACYAACCAAACAUlBAUgDAUfhAUSlAAFwAUUZAABIAUWnAAC6AUYVAADMAUabAAA0AUcjAACgAUepAADqAACYAABAAUiZAABIAUkbAAA0AAAUAUxDAUwlAUpZAABIAUrnAAF0AUtVAADEAUvbAAA0AAC0AAC2AU1lAU0jAAAOAAACAAC2AVaBAVBlAU6jAAAOAU8VAADEAVADAU_hAAFwAAEEAAAAAVZhAVSDAVFZAABIAVRfAVInAAC6AVKVAADMAVMbAAA0AVOjAACgAVQpAADqAACYAACaAVUZAABIAVYjAVXbAAA0AAAUAAACAAFmAABqAVhlAVejAAAOAVgVAADEAABaAVpBAVoXAVljAAA2AVnVAAAWAABaAAFAAWHhAVyLAVxXAVujAAA2AVwVAAAWAABaAAFAAV6FAV1DAACMAV5VAV4XAAAWAAFAAABkAWGfAWFTAWAjAV_XAAA2AAFAAWEXAWDVAAAWAABaAABeAAGwAAC2AWRFAWKDAACMAWQVAWPZAWOXAAAWAAFAAAD6AABkAACkAb0LAY1hAWWlAAC-AW0XAWZjAAA2AWfBAWcDAAAsAWeFAAAMAAAIAWhVAAAWAWtRAWqTAWlZAADUAWndAAEMAWpfAADWAAAgAWsdAAEMAADSAWzdAWyTAWxfAADWAAD-AAAQAABaAYORAXrdAW-BAW5DAAAsAW7FAAAMAW9jAABUAAACAXAZAAESAXCVAAEOAXWTAXFbAAEUAXNDAXInAADKAXKjAABUAXMpAADIAACYAXVFAXQnAADKAXSjAABUAXUpAADIAACYAAAAAXqfAXZnAADKAXhDAXcbAAEUAXejAABUAXgpAADIAACYAXpFAXkbAAEUAXmjAABUAXopAADIAACYAAAAAACEAYNTAYMfAX1BAXwDAAAsAXyFAAAMAX0jAABUAAACAX3ZAADYAX5nAADKAX7jAABUAYDDAX-VAACKAYAbAADaAYCpAADIAACYAYLFAYGVAACKAYIbAADaAYKpAADIAACYAAACAAAgAACwAY0fAYzTAYYBAYTDAAAsAYVFAAAMAYXjAABUAAACAYajAABUAYydAYdZAADYAYnDAYgnAADKAYiVAACKAYkbAADaAYmpAADIAACYAYxFAYqnAADKAYsVAACKAYubAADaAYwpAADIAACYAAACAABeAAAQAAFCAaXBAZglAY5jAAAOAY7VAADEAZPRAY-DAAAsAZAFAAAMAZOXAZDZAADUAZFdAAFAAZNTAZInAAF0AZMbAZLfAACaAAAgAAAUAADSAAAAAZfdAZefAZTDAAAsAZVFAAAMAZdXAZYZAADUAZanAAF0AZcTAACaAAAQAAAAAAD-AABaAZoXAZjFAAAMAZlDAAAsAZnjAAA2AAAIAaCRAZrDAAAsAZtFAAAMAaBjAZ2ZAZxdAAH8AZ1TAZ0fAAB2AAAgAACwAaAVAZ5dAABaAZ_TAZ-bAZ9fAABsAAAgAAAUAACwAAAAAAACAaWdAaVfAaGDAAAsAaIFAAAMAaUjAaNZAaMTAAB2AAAQAaTbAaSTAaRVAABsAAAAAAAQAAAUAAACAAFCAAFAAbTFAaaDAACMAbEVAavZAaujAafXAAAWAahlAAAOAapRAakdAABaAaoTAanfAABsAAAgAACwAatTAasfAABsAAFCAAAQAACgAbDjAaylAAAOAa0XAAAWAa8RAa3dAABaAa7TAa6fAABsAAAgAACwAbCdAbBfAbATAABsAAAQAAFCAAD6AACgAbKRAbJjAbIlAAAOAACoAACgAbSdAbRfAbQjAbPlAAAOAACoAACgAAGkAAE0AbzlAbwXAbXjAAAOAbZVAAAWAblRAbcdAAFAAbkTAbfZAADUAbjDAbifAACaAAAgAACgAADSAbvdAbufAbpZAADUAbtDAbsTAACaAAAQAACgAAD-AABaAbyjAAAOAAC8AACkAgkBAfxhAdQFAb5DAACMAb7jAACcAczRAcadAb_lAACkAcBZAAD4AcNTAcEVAAE2AcGbAACAAcIXAABYAcKnAADoAcMpAADmAACYAcZfAcQnAADoAcSVAAE2AcUXAABYAcWbAACAAcYpAADmAACYAAB2AcyfAcrTAcelAACkAcgZAADwAcinAADoAckVAADsAcmXAADgAcobAADyAcqpAADmAACYActlAACkAcxXAcwVAAAWAADSAACwAAAgAdJfAdITAc3lAACkAdFdAc6ZAADwAc8nAADoAc-VAADsAdAXAADgAdCbAADyAdEpAADmAACYAdHVAADsAABaAAAQAdPdAdOXAdNVAAAWAAD-AAEcAAAgAeqDAdTlAAFwAdrXAdWjAAA2AdYZAADUAdiRAdbdAAEwAdhfAdeTAADiAdgVAAAWAADSAAAgAdqTAdlVAAAWAdpdAdofAADiAAD-AABaAAAQAeXRAeGdAdvZAAD6AdxVAAE0Ad7TAd0bAAD8Ad2nAAC6Ad4jAACgAd6pAADqAACYAeFfAd-nAAC6AeAbAAD8AeCjAACgAeEpAADqAACYAACEAeWTAeVfAeKZAAD0AeMnAAC6AeOVAADuAeQbAAD2AeSjAACgAeUpAADqAACYAAAgAACwAepdAeofAenTAecZAAD0AeenAAC6AegVAADuAeibAAD2AekjAACgAempAADqAACYAAAQAAFCAAFAAfKXAetjAAA2AevZAADUAfJlAeyVAAAWAe-RAe1dAAFAAe9TAe4nAAF0Ae8bAe7fAACaAAAgAAAUAADSAfIdAfHTAfCnAAF0AfGbAfFfAACaAAD-AAAUAAAQAABaAAAIAfwjAfNlAAAOAfhRAfWZAfRdAAH8AfVTAfUfAAB2AAAgAACwAfgVAfZdAABaAffTAfebAfdfAABsAAAgAAAUAACwAAAAAfvdAfuTAfnZAfmfAAB2AAFCAftbAfsVAfrfAABsAAFCAAAAAAAUAAAQAAFAAAACAgDXAf0jAAA2Af2VAAAWAgCRAgBTAgAdAf7lAAFAAf9ZAADUAf_fAAAeAABAAACeAAEEAAEuAgfRAgYlAgXdAgIVAABkAgKjAAAOAgWTAgNbAAFyAgRDAgQfAAAeAABAAgVFAgUfAAAeAABAAAAAAAEEAACeAgeTAgddAgcfAAAeAABAAACeAAFmAgjlAgijAAAOAAEaAAHSAh2FAgnDAACMAhRRAg8dAgzjAgsVAABaAgulAAAOAgyTAgxfAAAeAAF4AAEIAg3TAg2fAAAeAAEGAg7VAg6XAAAWAAEQAAEIAhGTAhFfAhEjAhBlAAAOAhDVAABsAACmAADAAAAgAhQfAhPhAhOVAhLXAAAWAhNlAADEAACwAAEIAACeAAAgAhtdAhifAhhTAhajAhXlAAAOAhZZAAB2AABEAhghAhfVAheXAAAWAAEYAABCAACgAAAQAhsjAhrhAhqZAhnlAAAOAhpXAAA2AAFCAABEAABAAAEGAh1VAh0TAhzjAhyfAABsAAAgAADAAAAQAABCAjCRAifdAiMlAh7XAAFAAh9jAAAOAiLTAiKDAiBVAABkAiDbAAFyAiFfAAAeAiJhAiInAAF0AAC0AABAAAACAABqAiefAiTjAiQTAAAeAiSXAAA2AABqAidhAicDAiXTAAAeAibVAiaXAAAWAABqAAEKAAAIAACCAAC2AixDAiwlAivfAioTAiljAAAOAinXAACaAADCAiuXAirVAAAWAitjAAAOAADSAABqAAAgAACiAi5TAi4jAi3fAi2lAAAOAACiAAAgAADAAjBfAjAhAi_XAi-VAAAWAAEIAABqAACeAAAgAjedAjdXAjMfAjJlAjITAACaAAAQAjLVAAAWAAEyAjWDAjVlAjUbAjRjAAAOAjTVAAAWAAD-AAGWAAC2AjchAjbTAjaZAADUAABEAAAQAABAAAEWAjmfAjllAjkXAjjTAACaAAAQAAEWAACiAAAgBDXJAvAfAmfTAkaRAjtdAAAeAjvHAAAQAkHLAjyhAABAAj-BAj3DAj2jAAEGAAE6Aj5FAAAMAj9jAj8lAABSAAHMAAE6AkGjAkBlAABSAkFDAkEFAAHQAACkAAEAAAE6AkZjAkKlAABSAkSFAkNDAAHQAkRhAkQBAAA-AAAsAACeAkYBAkXDAkWhAACgAACeAAHMAACiAAE6AlsLAkdhAABAAlDBAksDAkhFAAAMAkjjAAEGAkpdAkmHAAAgAkoVAAEIAADMAkrVAAEIAABaAkuFAAAMAk6jAkxlAABSAk3HAk0dAAAgAk2XAAA8AAFAAk5XAAA8AAHUAlAHAk9dAAAgAk_XAAA8AAACAlCXAAA8AAACAlZdAlGHAAAgAlQjAlJlAABSAlNDAlMFAAHQAACkAlPXAAA8AAHWAlYDAlVFAlUZAAF6AABIAlXlAADGAACCAACgAljjAlclAABSAliFAlfDAAHQAlhVAABsAABkAACkAlpFAloDAlnVAABuAABaAACgAlrlAADGAACCAmEHAlvdAAAgAl1jAlylAABSAl0XAAA8AAFAAmDhAl4lAADGAmAFAl7BAAA-Al_DAl-VAABuAABaAAAsAmCXAAA8AABeAABUAmKjAmHlAABSAmJVAABsAADMAmehAmVBAmOFAAA-AmSDAmRVAADuAADMAmUXAAA8AAACAmbFAmaDAmZZAAF6AABIAAAsAmdXAAA8AAAEAABUAqPdAoeRAmjHAAAgAmllAADGAndLAnCBAmpFAAAMAm7DAmshAABAAmuVAAG4AmwZAAFMAmyXAABQAm0bAAECAm2jAAEGAm4nAACsAm6pAADOAACYAm9XAABQAnBjAnAVAABaAAAAAAACAnEhAABAAncFAnVDAnIXAABQAnKZAAFKAnMVAAGIAnObAAECAnQjAAHQAnSnAAFEAnUpAADOAACYAnbjAnYXAABQAnaVAABaAACoAACgAACkAn_FAn0DAnxhAniBAAA-AnkXAABQAnmZAAFKAnoVAAGIAnqbAAECAnsjAAHQAnunAAFEAnwpAADOAACYAnzjAAHQAABUAn4hAn3BAAA-AAAsAn-jAn7XAABQAn9VAABaAACIAABUAoLjAoCXAABQAoEVAABaAoKBAoJhAoIDAACgAAAAAACIAAAGAodBAocDAobhAoQVAAE0AoSZAAD6AoUXAABQAoWbAAECAoYnAAC6AoapAADOAACYAABUAAAIAAAKAogHAAAgApYLAo3BAokFAAAMAowDAonhAABAAopjAAEGAovVAoslAADGAouXAAGKAAF2AADMAo2XAozjAAGOAo1lAADGAAAIAAHUAo5hAABAApJDApGFAo9jAAHQApFZApApAAAuApEVApDXAAAAAAF2AADMAABIApIlAADGAACkApTFApSjApNlAABSApRVApQXAAGOAAHWAACoAACgApXjApWlAABSAACkAACgAqGhAptBApcFAAA-ApkDApfjAACgApjVApiXAAH2AAF2AADMApsXAprZApojAAGOApqlAADGAAAIAABIAAHUAp7FAp6DApxjAAHQAp5ZAp0pAAAuAp4VAp3XAAAAAAF2AADMAABIAAAsAqFXAqEDAp_lAADGAqDVAqCjAAGOAAAKAAAGAAAsAAEWAqOjAqJlAABSAqNVAqMXAAGOAAHSAACIAABUAsfLArqRArVHAqyBAqVFAAAMAqpDAqYhAABAAqajAAEGAqcVAABCAqeZAABEAqgXAAAiAqibAAA0AqklAADGAqmnAACsAqopAADOAACYAqrXAAAiAqxjAqulAABSAqwVAAD-AAAAAAACAq0hAABAArAjAq3lAABSAq_FAq6DAAHQAq8XAAAiAq-VAAD-AACoAACkArUDArRFArEXAAAiArGZAAFGArIbAAA0ArKVAAF-ArMlAADGArOnAAFEArQpAADOAACYArTlAADGAACCAACgArXlAADGArhFAraBAAAMAreDArdjAAHQAAE6ArghAABAAAEAArpDArmBArljAAEGAAE6ArohAABAAACkAAHMArslAADGAsIjAr1DArwBAAEGAryFAAHQAr0hAABAAACkAr3hAABAAr_BAr6FAAAMAr-HAr9XAAGOAAFAAAHMAsHFAsGVAsFHAsEXAAGOAAFAAAEAAABkAACkAsUFAsTVAsMBAAAMAsQDAsPXAAAAAABeAsShAABAAACgAABaAseDAsXhAABAAsdBAscVAsbXAAGKAABeAABaAACCAAAIAuXHAtuRAtBjAskXAAAiAsmlAABSAs2hAsvDAsqFAAHQAssBAACgAsuVAAD-AAAGAszFAsyBAAA-AAAsAs1VAAD-AAAAAs8FAs5DAAHQAs7VAAD-AACIAtABAs_VAAD-AACIAACkAtthAtWFAtFBAAA-AtVDAtIXAAAiAtKZAAFGAtMbAAA0AtOVAAF-AtQlAADGAtSnAAFEAtUpAADOAACYAAAsAtqDAtnBAtaVAAGkAtcXAAAiAteZAAFIAtgbAAA0AtilAADGAtknAAC6AtmpAADOAACYAtpXAAAiAAAEAtsXAAAiAAACAABUAtwlAADGAuQhAt9jAt6BAt1DAACgAt3FAAA-At5XAAGOAAFAAt8XAAGOAAFAAuHFAuGVAuDDAuCXAAAAAABeAuFBAAA-AAAsAABaAuPVAuODAuNBAuMXAAH2AABeAAAKAAAIAABaAuWVAuVjAuUXAAGOAAFAAABUAABkAurRAuqjAublAABSAujFAueDAAHQAuihAuhBAAA-AAAsAACeAupBAuoDAunhAACgAACeAAHMAACiAAE6Au_hAu2BAu1jAuwlAABSAuyDAACgAu0FAAA-AAHMAAE6Au8FAu7DAu6jAAHQAAE6AAAsAu-lAADGAACiAACeA5gTAzzLAxaRAwJdAvGhAAGGAvsBAvdDAvKFAAAMAvMHAAAQAvOjAAHsAvQVAAEIAvSbAABwAvUXAAA8AvWZAACuAvYlAACUAvanAAG2AvcpAACWAACYAvfFAAAMAvhlAACUAvrjAvkHAAAQAvmZAAH8AvoXAAA8AvqVAABaAAAAAAAIAvulAACUAwIFAwBDAvyHAAAQAv0ZAAF6Av2VAABuAv4XAAA8Av6bAABwAv8jAAHmAv-nAAGCAwApAACWAACYAwHjAwEHAAAQAwGVAABaAACoAACgAACkAwLHAAAQAw9DAweBAwPFAAAMAwThAwSjAACgAAE6AwVZAACuAwXVAAEIAwdjAwaXAAA8AwclAAHqAAHoAAE6AwqFAwhZAAF6AwjXAAA8AwlVAABuAwplAwojAAAIAAE6AAHoAw0hAwzjAwuXAAA8AwwlAAC-AwyVAAEEAAHoAAE6Aw8jAw5ZAw4lAAASAACkAw7bAABwAAHeAAE6AxLFAxABAAAMAxKhAxJjAxEXAAA8AxGlAAC-AxIVAAEEAAHoAAE6AAEAAxPhAxOlAAC-AAHMAxZBAxSbAABwAxYZAxXjAxWlAAASAAHMAAE6AAAUAAEAAzUdAyfHAx8BAxfFAAAMAxzDAxihAACeAxkjAADAAxmVAAEIAxoZAACuAxqXAAA8AxsbAABwAxulAAFgAxwnAAFSAxypAAEqAACYAx1XAAA8Ax3bAABwAx7jAx6VAADSAAAAAAACAx-hAACeAyUDAyRFAyCZAAF6AyEXAAA8AyGjAAFuAyIbAABwAyKVAABuAyMlAAFgAyOnAAFOAyQpAAEqAACYAyTlAAFgAACkAyejAyXlAAFgAyZpAAEqAydFAycVAADSAACoAACkAACgAy7DAymBAyjFAAAMAylZAACuAABIAy6ZAypFAAF6AyxhAysXAAA8AywVAyvjAAEEAAF2AADMAyzXAAA8Ay5jAy2bAAAaAy4lAAASAACkAAC8AABIAzRFAy-BAAAMAzIhAzBXAAA8AzHZAzGVAzFjAAEEAAF2AADMAABIAzQZAzLXAAA8AzPjAzOlAAASAAHWAACgAABIAzTXAAA8AAHUAzWXAAA8AzyjAzxlAzoBAzbDAAHqAzdFAAAMAznHAzgZAAASAzmVAzjhAAC-AzlbAABwAAAUAAAAAAHUAzqhAAC-AzwFAztDAAAIAzvZAAASAAD6AABYAAFAAABeA2PHAz2RAAAQA1SdA0lFA0QDA0NhAz8BAAB-Az-ZAAF6A0AXAAA8A0CjAAFuA0EbAABwA0GVAABuA0IlAAFgA0KnAAFOA0MpAAEqAACYA0PjAAFuAABUA0UhA0TBAAB-AAAsA0WlAAFgA0kBA0ZXAAA8A0jZA0cbAAAaA0epAAByA0iVA0hjAADSAABUAACIAABWAAAsA0nlAAFgA1LBA1ChA05DA0sZAAGmA0ujAACgA0wVAAGoA0yXAAA8A00bAABwA02nAAC6A04pAAEqAACYA07XAAA8A09bAABwA1BjA1AVAADSAAAAAAACA1KjA1FXAAA8A1JZA1IVAADSAACIAABWAABUA1RhA1QjA1PVAADSAAAGAAAKAACkA10hA1xjA1mBA1dFA1YDAACgA1alAACCA1cXAAA8AAFAA1fDAACgA1hbAABwA1lZA1klAAASAAFyAAAUA1obAABwA1wlA1vDA1sFAAAIA1uZAAASAAHgAAAsAAFyA1zXAAA8AABeA2OZA2NVA2AFA15DAABuA17bAAAaA1_jA1-lAAASAAFyAABUA2IBA2DbAAAaA2HjA2GlAAASAAFyAABUA2MjA2LbAAAaAACAAABUAAEOAAESA4TRA3edA2TlAACUA23FA2sDA2nhA2YBAAB0A2aZAAF6A2cVAABuA2eXAAA8A2gbAABwA2ijAAHmA2knAAGCA2mpAACWAACYA2pZAAF6A2rVAABuAACIA2whA2vBAAB0AAAsA22jA2zZAAH8A21VAABaAACIAABUA3ZBA3ShA3JDA28ZAAD6A2-VAAE0A3AXAAA8A3CbAABwA3EjAACgA3GnAAC6A3IpAACWAACYA3RjA3MZAAH8A3OXAAA8A3QVAABaAAAAAAAIA3YjA3VZAAH8A3XXAAA8AABWAABUA3djA3cVAABaAAAGAAAKA4ShA35BA3sFA3lDA3kjAACgAAE6A3rjA3olAACCA3qVAAHcAAHoAAE6A3wDA3vjAACgAAE6A3ybAABwA34ZA33jA32lAAASAAHMAAE6AAAUA4HFA4GDA39ZAAF6A3_VAABuA4FjA4CXAAACA4ElAAAIAAHoAAE6AAAsA4RDA4QjA4PlA4MZAAASA4ObAABwAAHgAACiAAE6AAAsAACeA5FdA5EZA4tFA4YDAAF6A4khA4jBA4gjA4dlAAASA4fVAAHcAADMA4iXAAA8AAF2AAAsA4sjA4nlAAASA4rVA4qXAAA8AAHSAACIAABUA5BBA46hA43DA4ybAAAaA40jAACgA42XAAA8AAF2A45XAAA8AAHUA48XAAA8A5AjA4_lAAASAAHSAABUA5DXAAA8AAEWAABIA5fhA5UBA5TjA5OFA5LlAACCA5NVAAHcAABkA5QDAACgA5SbAABwAAG-AAE6A5aFA5ZDA5YZAAF6AABIAAAsA5eDA5dXAAA8AAEWAAAsAACeA9aHA7XLA68dA6HRA5mhAACeA54BA5vjA5qDAADAA5sXAAAiA5ulAAFgAACaA5xlAAFgA5zFAAAMA53DA52VAABCAABsAAAIA5-jA57lAAFgA59XAAAiAACaA6AlAAFgA6GFA6FDA6EVAAF-AABsAACgAACCA6dBA6KFAAAMA6UDA6NjAADAA6PlAAFgA6TVA6SXAAGKAAB4AABsA6ajA6XXAAFiA6ZlAAFgAACaA6clAAFgAAAIA6fhAACeA6vjA6mDA6jFAAFuA6llAAFgAACkA6olAAFgA6uFA6tVA6sXAAFiAACaAACEAACkA67DA64FA6zlAAFgA63VA62XAAAAAAB4AABsA66lAAFgAACCAACgA7WRA6_XAAAiA7VjA7UlA7DhAAC-A7NBA7GDAAHqA7IFAAAMA7KZAAB6A7MbAAA0AAAUA7TFA7QDAAAIA7SZAAB6AAD0AADgAACaAAB4AAAeA89hA8cjA71dA7gRA7dlAAFgA7fXAAAiAACaA7mFA7jDAAFuA7lBAAB-AAAsA7wDA7pBAACgA7rlAAFgA7vVA7uXAAFiAACaAAAGA7yXAAFiA70lAAFgAACaA8bRA8KBA7_FA76DAACgA78lAACCA7-XAAAiAACaA8BDAACgA8DXAAAiA8FbAAA0A8JZA8IlAAB6AACaAAAUA8aDA8RFA8OXAAACA8QlAAAIAACaA8TXAAAiA8ZlA8WZAAB6A8YbAAA0AAHgAACaAAAsAAAeA84dA8flAAFgA8pFA8iBAAB-A8oDA8nVA8mXAAAAAAB4AABsAAAsA83XA82BA81DA8uRAAAiA80VA8zZA8ybAAGcAAH-AAB2AABsAAAIAAAKAAB4A88RA87XAAAiAAB4AAAeA9ZjA9GdA9BlAAFgA9FVA9EXAAFiAACaAACEA9YRA9TlA9ODA9LFAAAIA9NZAAB6AADYA9SBA9RZAAB6AADYAAAsA9XVA9WXAAAiAACaAACEAAAeAABUBBMRA_JdA-OjA93hA90lA9pBA9iFAACCA9kDAACgA9mXAABeA9oVAABaAAAAA9rLAAC-A9tVAABaA9vXAABeA9zFA9yDAAAIAAAsAAHkA92XAABeAACaA95VAABaA-NlA-EDA99FAAAIA-DLA-ABAAHqA-CXAABeAADgAACKA-MBA-LLA-IXAABeA-KFAAAMAAAAAACKAADuAACEA-whA-flA-aBA-TFAACkA-XDA-WVAABkAABsA-ZXAAFAAAACA-cLAAC-A-eXAAFAAAB4A-vXA-uVA-nBA-kDAAE0A-mFAABYAAAIA-pLAAEMA-tFA-sDAAAAAAAsAAAKAABsAAB4A-0lA-zVAABkAABsA_ABA-_LA--VA-9XA-6DAAGKA-8FAAAMAAAIAAB4AABsAABUA_IFA_HVA_GDA_FXAAAAAAB4AACgAABsAACCBANLBAMjA_rDA_glA_PBAAHqA_RFAAAIA_ThAAC-A_fZA_eVA_dXA_cbA_bnA_apAACYAADmAAEmAADyAADgAAEeAAEiA_qVA_pXA_kFAAAAA_mhAAGQA_oBAAGKAACkAACaAACEA_3FA_0hA_vlAAC-A_zVA_yXAAGQAACaAACEA_2BAAAMAAEAA_7hA_6lAAC-AAHMBALBBAKVBAJZBAIXBAHbBAGlBAFnBAEpAACYAAHKAAEmAAHMAAHOAAHaAAEiAAEeAAEAAAE6BBLhBAqBBApjBASDAACgBAaFBAVlAACCBAZVBAYXAAC8AACaAACEBAoVBAnZBAmXBAlbBAklBAjnBAipAACYAAHKAAEmAAHMAAHOAAHaAAEiAAEeAAE6BA4FBA3DBA2jBA1VBAwXAAAABA0ZBAzlAAAIAACaAAEiAAEeAAE6AAAsBBKDBBJjBBIVBBHXBBGZBBFbBBElBBDnBBCpAACYAAGYAAEmAACiAAGaAAEiAAHiAAEeAAE6AAAsAACeBDWdBCXLBCWjBB3DBBaBBBThAACgBBVlAAHqBBZVBBYXAAGKAACaAACEBBgFBBdXAAACBBflAAAIAACaBBohBBjlAAC-BBnVBBmXAAGQAACaAACEBB2lBB1VBB0XBBzZBBybBBxnBBwpAACYAADmAADeAADyAABIAADgAADMAACkBCBFBB-hBB7lAAC-BB9XAAGQAACaBCABAAAMAAGeBCFhBCEXAAGQAAHUBCVBBCUVBCTZBCSXBCRbBCQlBCPnBCOpAACYAAG6AADeAAG8AAG-AAHUAABIAADMAAGeAACyBDVhBC0BBCzjBCcDAACgBCkFBCflAACCBCjVBCiXAAC8AACaAACEBCyVBCxZBCwXBCvbBCulBCtnBCspAACYAAG6AADeAAG8AAG-AAHUAABIAADMAACyBDCFBDBDBDAjBC_VBC6XAAAABC-ZBC9lAAAIAACaAABIAADMAACyAAAsBDUDBDTjBDSVBDRXBDQZBDPbBDOlBDNnBDMpAACYAAGUAADeAAGSAAGWAABIAAEWAADMAACyAAAsAAFYAAAeBW_HBM-LBHhRBEOdBDdhAACeBDzBBDgFAAAMBDqDBDjjAADABDpfBDmTAAAeBDoVAABCAAAcAABmBDslAAFgBDyfBDvTAAAeBDxXAAAiAAFkAAFsBEFfBD2TAAAeBD4lAAFgBD-DBD9FBD8VAAF-AAAcAACkBEEFBEDVBECjAABaAACgAAAcAACkBENjBEMDBEJFAAFuBELlAAFgAACkAADkAABmBFQhBElBBESFAAAMBEcDBEVjAACgBEbfBEYTAAFYBEaVAABCAAAcAABmBEeXAAAiBEkTBEhfAAFYBEjlAAC-AAFsAAFkBExTBEofAAFYBEqlAAC-BEwjBEtXAAAiBEvVAAEuAAHwAABmBEzXAAAiBFLfBFKVBE3lAAC-BFBDBFAZBE7FAAFGBE9bAAA0BE_nAABGAAFoAACOBFJFBFIZBFFbAAA0BFHnAABGAAFoAACOAAFkAAAcBFPjBFOlAAC-AACaAABmBGCBBFTFAAAMBFtDBFWVAABCBFsTBFnfBFajAAHuBFcXAAAiBFeZAABEBFgbAAA0BFilAAFeBFknAAFaBFmpAADcAACYBFrjBFqlAAHqAAHwAABmAAAcBF_TBF2fBFxXAAAiBF1jBF0VAABsAAAAAAACBF-jBF5bAAA0BF9ZBF8lAAB6AAFsAAAUAABmBGBbAAA0AAHIBHCDBGlFBGiTBGXfBGIjAAHyBGKVAAF-BGMZAAFGBGOXAAAiBGQbAAA0BGSlAAFeBGUnAAFWBGWpAADcAACYBGZZAAFGBGbVAAF-BGhjBGeXAAACBGglAAAIAAHwAABmBGkZAAFGAACOBGzfBGqTBGplAAFeAACkBGylBGtXAAAiBGxZBGwjAAB6AAC8AACOAACkBG9TBG8jBG7lBG4ZAAB6BG6bAAA0AAH0AACkAABmBHBjBHAbAAA0AADyAABmBHgfBHNTBHMjBHHlAAFeBHLFBHKVAABsAACoAACkAACgBHdFBHcZBHbVBHSXAAAiBHUbAAA0BHanBHZjBHYlAAB6AAFqAACgAAC6AAAcAACOBHfXAAAiAAFkAADkBJtdBIoBBHlFAAAMBIJDBHohAACeBHqlAAFgBIGfBH7TBHujAADABHwVAAGEBHyZAAFUBH0XAAEsBH2bAAEoBH4nAAFSBH6pAAEqAACYBIFVBH-XAAGKBIEZBIBbAAF8BIDnAAFSAAFoAACOAAAcBIIjAADAAABmBIXTBIUfBINXAAEsBIPbAAEoBITjBISVAABsAAAAAAACBIWlAAFgAAFsBIlfBIkXBIjbBIchAACeBIiZBIfjAAFiBIhlAAFgAAAIAACOAAHIAAFkBInlAAFgAAFsBIqhAACeBJSDBJHFBIujAAFuBJGfBI_TBIyVAAGABI0ZAAFQBI2XAAEsBI4bAAEoBI6lAAFgBI8nAAFOBI-pAAEqAACYBJFZBJCbAAAUBJEnAAFOAAFoAACOAABmBJPfBJMTBJLlAAFgAACkBJOlAAFgAACkBJRlAAFgAACkBJsfBJfTBJejBJXXAAB4BJZlAAFgBJdFBJcVAABsAACoAACkAACgBJpFBJilAAFgBJoVBJnXBJmjAAFiAACgAAFqAAAcBJrlAAFgAACkAADkBL5TBKufBKPjBJ2hBJzlAAC-BJ1XAAB4AAFABKIlBJ5VAABsBKBBBJ8DAAHqBJ-XAAB4BKAFAAAMAAAABKHDBKEFAAAIBKGXAAB4AABYAAE0BKMBBKLVAABsAABkBKOVAABsAABkBKVhBKSlAAC-BKUXAADWAABeBKhBBKgVBKZlAACEBKfXBKcDAAGKBKeFAAAMAAAIAABeAABaBKpFBKoDBKnVBKmXAAAAAABeAABaAACgBKtlBKsXAACaAABYAACCBL4VBLVDBK2BBKzlAAHYBK1XAAGKAAFABK-FBK9jBK6XAAAABK8lAAAIAAFAAABmBLGhBLFjBLClAAC-BLEXAAGQAAFAAABmBLUjBLTbBLSXBLRZBLQlBLPnBLOpAACYAADmAADQAACkAAAyAABYAACAAABmBLhFBLehBLdjBLalAAC-BLcXAAGQAAFAAABmBLgBAAAMAADkBLnhBLmjBLllAAC-AAFsAABmBL3BBL2jBL1bBL0XBLzZBLylBLxnBLwpAACYAAHAAADQAAFsAAAyAAH6AAHCAABmAADkAAAwBM9fBM8jBMbDBMQlBL_BAAHqBMBFAAAIBMDhAAC-BMPbBMOVBMNXBMMZBMLnBMKpAACYAADmAACSAACOAABYAAAcAACABMaVBMZXBMUFAAAABMWhAAGQBMYBAAGKAACkAAFAAAAcBMnFBMkhBMflAAC-BMjVBMiXAAGQAAFAAAAcBMmBAAAMAAGyBMrhBMqlAAC-AAHGBM7BBM6bBM5VBM4XBM3ZBM2lBM1nBM0pAACYAAHEAACSAAHGAACOAAFkAAAcAAHIAAGyAACQAAAeBSwTBQdfBOQdBNDRAAAeBNjjBNGXAAB4BNUDBNJFAAFuBNPhBNMBAACgBNOVAABsAAHkBNRlAAFgBNTVAABsAACIBNWlAAFgBNehBNbFBNaBAAB-AAAsBNdVAABsAAAABNiBBNhZAAB2AABWAAAsBOPhBN4FBNnBAAB-BN3DBNqVAAGABNsZAAFQBNuXAAEsBNwbAAEoBNylAAFgBN0nAAFOBN2pAAEqAACYAAAsBOMDBOJBBN8lAAFgBN-ZAAD0BOAVAADuBOCXAAEsBOEbAAEoBOGnAAC6BOIpAAEqAACYBOLlAAFgAAAKBOOXAAEsAAACAABUBPaRBOTlAAFeBOzFBOqDBOnhBOYBAAFcBOajAAHyBOcZAAFGBOeVAAF-BOgbAAA0BOiXAAAiBOknAAFWBOmpAADcAACYBOpjAAHyAABUBOuhBOtBAAFcAAAsBOyjBOxVAABsAACIAABUBPTBBPMhBPFDBO4jAACgBO6ZAAD0BO8VAADuBO-XAAAiBPAbAAA0BPCnAAC6BPEpAADcAACYBPLjBPIXAAAiBPKVAABsAAAAAAAIBPSjBPPXAAAiBPRZAAB2AABWAABUBPZjBPYhBPXVAABsAAAGAACkAAAKBQAjBPzlBPwhBPnBBPgFAACCBPiDAACgBPkVAABsBPmXAAB4AAAABPpVAABsBPrXAAB4BPvFBPuDAAAIAAAsAAHkBPyVAABsAAEOBP9hBP6BBP3DAACgBP5XAAB4AAFABP8VAABsAABkBP_VAABsAABkBQchBQJlBQGBBQFVAACEAABaBQIXAACaAABeBQTBBQSVBQNDAADuBQRFBQQXAADgAABeAAAIAABaBQbFBQaVBQZXBQYDAAAAAAAsAABeAABaAAAKAABUBRvBBRuhBQ9FBQidAAB-BQyRBQnDBQmjAACgAABmBQxjBQqlAACCBQsXAAAiBQwVBQvnAAGMAADQAAHwAABmBQ8jBQ1lAACCBQ7VBQ4DAACgBQ6XAAC8AAFAAAAwAABmBRPDBRGdBRDRBRCjAACgAABmBRFjAACgAABmBRKRBRJjAACgAABmBROVBRNjAACgAABmAAAwBRTdBRSlAAFgAAFsBRdRBRcjBRXbAAA0BRbZBRalAAB6AAFsAAAUAABmBRtVBRsjBRrbBRqXBRpZBRolBRnnBRmpAACYAAHAAADQAAFsAAAyAAH6AAHCAABmAAAwAABABSvDBSOFBR1dBR0jAAFuAABmBSDRBSCjBR5ZAAFGBR7XAAACBSBhBR-VAAF-BSAlAAAIAAHwAABAAABmBSNVBSMjBSLZBSIXAAAABSKlAAAIAAFAAAAyAABmAAAwBSulBSRdAAFgBSdRBSchBSVXAAAiBSbjBSYbAAA0BSaZAAB6AAHgAAAEAABABSthBSsjBSrbBSqVBSpXBSoZBSnnBSmpAACYAAGiAADQAAAyAABcAAAwAAG0AABmAABAAAC2AAAsBWIfBVRhBUOBBTRFBS2dAAB-BTGRBS7DBS6ZAAFGAACOBS9lAACkBTFVBTAXAAAiBTCbAAA0BTEnAAGMAAFoAAAcBTQjBTJlAACCBTLDAACgBTPVBTOXAAC8AAFAAAAcAACQBTxDBTkdBTXRBTWVAAE0AAAcBTjZBTapAAC4BTiVBTdlAACoBTfbAAGcBThnAAC6AAFoAAAcAACOBTuRBTtZBTsVBTpbAAA0BTrnAAC6AAFoAAAcAACOBTwjAACgAACQBUNbBT0RAAA0BT-dBT9XBT8ZBT5jAAFiBT7lAAFgAAAIAACOAAFkBUMjBULVBUKXBUJZBUIlBUHnBUGpAACYAAHEAACSAAHGAACOAAFkAAAcAACQAAHIBVQDBUtFBUgdBUXRBUUjAAFuBUWVAAF-AAAcBUZjAAFuBUfZBUcbAAAUBUenAAFOAAFoAACOBUkRBUjZAAFGAACOBUsjBUrVBUoXAAAABUqlAAAIAAFAAAAcAACQBU7dBU6XBUxRAAAiBUzlAAFgBU5VBU4bBU3jAAFiAAAKAAGqAAAGAABqBU_RBU-XAAAiAABqBVPVBVOjBVNbBVMXBVLZBVKlBVJnBVIpAACYAAGuAACSAAGwAACOAABqAAGqAACQAAAcAAAsBVzBBVcdBVVlAAFgBVbVBVaXBVZjAAFiAABUAAFmAAAcBVyRBVxVBVgXAAAiBVwjBVvZBVoDBVlFAAFGBVnlAAB6AAFmBVqbAAA0BVuFBVtlAAB6AAFmAAFkAACOAABUAAAcAAGGBWHDBV-FBV5dBV4jAAFuAABUBV9RBV8VAAF-AAAcAAGGBWGlBWBdAAFgBWFRBWEXAAAiAABqAAGGAACkAAAsBW-hBWpBBWWdBWNFAAB-BWRDBWQjAACgAABmBWVjBWUlAAFgAAFsAABmBWoRBWnjBWiFBWbDAACgBWdlAACCBWhVBWgXAAAiAACaAAAcBWkDAACgBWmbAAA0AAHIAABmAAAeBW9DBW0FBWzjBWudAAFuBWyRBWxVAAF-AAAcAAAeAABmBW8lBW3dAAFgBW7RBW6XAAAiAABqAAAeAAC2AAAsAABABexRBamdBYtLBXqhBXFlAAC-BXjfBXITAAAeBXKXAAEMBXaDBXPBBXOZAAD6AACOBXZVBXYZBXTbAAEUBXVjAABaBXXnAABiAAFoAACOAAAcBXiFBXdbAAEUBXhVBXgnAABiAAFoAAAcAAFkBXpjBXmXAABeBXoVAABaAAHwAABmBYGjBXtVAABaBYFTBXwfAAAeBYElBX9DBX0FAAAIBX2BAAHqBX4XAABeBX6ZAAH8BX8bAAFyAAH0BYDBBYAFAAAMBYCXAABeAAAAAADkAAHwAAAcBYsfBYNlBYKTAAAeBYMVAABkAAAcBYdBBYQFAAAMBYcDBYTTAAAeBYbVBYaZBYXbAAF8BYZnAABiAAFoAACOAAAcAAAIBYrFBYqDBYhTAAAeBYpVBYoZBYlbAAAUBYnnAABiAAFoAACOAAAcAACgAACCAABmBadhBZyBBZPFBYylAACkBZAjBY1DAACgBY3XAABYBY9TBY6fAAAeBY8VAABaAAHwBY_VAABaAAAcBZOfBZDTAAAeBZNZBZGDAAD6BZIbAAAqBZMVBZLnAABiAAFoAAAcAACOAABmBZZDBZSVAAE0BZYTBZVfAAAeBZXjAACgAABmAAAcBZnjBZkTBZdfAAAeBZfVAABaBZjlBZiXAABeAAAAAAFsBZmVAABaAAAcBZxfBZqTAAAeBZwXBZvbBZulAAFAAAAIAAHIAAACAABmBaITBZ1fAAAeBaHjBaAlBZ_DBZ6FAAAIBZ8VAABaBZ-XAABeAAHkAAAsBaGFBaFDBaEVAABaAAHwAAAsAAC2AABmBacVBaLjAABaBabDBaWFBaVfBaUZBaRbAAAUBaTnAABiAAFoAACOAABmBaafBaZlAABkAAAKAABmAAAsAAAcBalfBagTAAAeBakVBajjAABaAABUAAAcAABABdCLBdBfBbmTBa9hBa8jBatXAAB4BavlAAC-Ba1DBayBAACgBa0VAABsAAHoBa7FBa4BAAAMBa6VAABsAAHoAAHMAAE6BbljBbWlBbNDBbCFAAAIBbEVAABsBbGBAAHqBbIXAAB4BbKZAAB2BbMbAAH-AAHeBbVBBbQFAAAMBbSVAABsBbUXAAB4AAAAAAEABbgDBbbFBbaVAABsAAHoBbfBBbeVAABsAAHoAACkBbkFBbjBAAAMAAEAAAHMAAE6BcaDBb3BBb2VBbvhBbslAACoBbuXAAGKAACwBbxFAAAMBbzlAAHYBb1XAAGKAACwAAAcBb_FBb-jBb7XAAACBb9lAAAIAACwAAE6BcJhBcIVBcHjBcEXAAGQBcGlAAC-AACwAAE6AAAcBcZjBcYbBcXlBcWVBcVXBcUZBcTnBcSpAACYAADmAAEmAACOAAIAAAAcAACkAAGsAAE6BcqFBcnhBcelAAC-BcmVBchBAAAMBclXBckjAAGQAAE6AACwAAAcBcpBAAAMAAEABcuhBctlAAC-AAHMBdABBc_VBc-bBc9XBc8ZBc7jBc6lBc5nBc4pAACYAAHKAAEmAAHMAAE6AACOAAFkAAHIAAAcAAEAAAAgBewfBdvTBdujBdblBdahBdRBBdKFAACCBdMDAACgBdOVAABsBdQXAAB4AAAABdZDBdUFAAAIBdWVAABsBdYXAAB4AAHkAAAsAACeBdthBdmBBdfDAACgBdlFBdiXAAB4BdkVAABsAAHoAAHMBdsFBdrDBdqVAABsAAHoAAAsAACiAACeAAE6BeRBBeQhBd1DBd0jAACgAAE6Bd_FBd-jBd5lAACCBd9VBd8XAAC8AACwAAAcAAE6BePVBeObBeNXBeMZBeLjBeKlBeJnBeIpAACYAAHKAAEmAAHMAAE6AACOAAFkAAHIAAAcAACeBevDBecFBebjBeWlAAAIBeaVBeZXAAAAAACwAAAcAAE6BeuhBetVBesXBerbBeqjBepZBeolBennBempAACYAAGYAAEmAACiAACOAAE6AAGqAABqAAAcAACeAAAsAAAgBibdBg2LBfrfBfqTBfLhBe4XAADWBfCDBe9BBe8jAACgAAF2BfBjBfAVAABsAADMAAF2BfKFBfFBAAAMBfJjBfIVAABsAADMAAF2AAHUBfPjBfOVAABsAADMBfdBBfSFAAAMBfYDBfXVBfWXAAGKAAF2AADMBfcXBfblAACaAAAIAAACBfpDBfkFBfjVBfiXAAAAAAF2AADMBfolBfnXAACaAAC8AACCAACgAAAQBg1TBg0jBgVDBf4BBfxhAACgBfzlAAHqBf3VBf2XAAGKAAFCAADMBf-FBf7XAAACBf9lAAAIAAFCBgGhBgBlAAC-BgFVBgEXAAGQAAFCAADMBgUlBgTZBgSVBgRXBgQbBgPnBgOpAACYAADmAADQAAGgAAH4AADMAABIAACkBgfFBgchBgZlAAC-BgbXAAGQAAFCBgeBAAAMAADkBgjhBgiXAAGQAAHUBgzBBgyVBgxZBgwXBgvbBgulBgtnBgspAACYAAHAAADQAAFsAAG-AAHUAABIAADMAADkAABmAAAQBhafBhZTBg8jBg7VAABsAADMBhYhBhLBBhCDBhBVAADuAADMBhGFBhFXAADgAAF2BhKXBhJlAACaAAAIAAACBhTFBhSDBhRVBhQXAAAAAAF2AADMAAAsBhXXBhWlAACaAAAKAAAEAABUAAAQBiaTBh5BBh4hBh3jBhgDAACgBhoFBhjlAACCBhnVBhmXAAC8AAFCAADMBh2VBh1ZBh0XBhzbBhylBhxnBhwpAACYAAHAAADQAAFsAAG-AAHUAABIAADMAABmAABABiZDBiGFBiFjBh-lAAAIBiEhBiDVBiCXAAAAAAFCAADMAABAAABmBiYhBiXVBiWXBiVbBiUjBiTZBiSlBiRnBiQpAACYAAGiAADQAAC2AABIAABmAAGWAAEWAADMAABAAAAsAAAQBi1fBi0TBizjBiwlBithBioBBijFAACCBilDAACgBinXAAB4AAHUBiqLAAC-BisVAABsAADMBivVAABsAADMBiyVAABsAABkAAE6AAAQAAAgCiGNCCXJBuwHBm_RBjWdBi9fAAAgBi_TAAAQBjBjAAE6BjFlBjEVAABkAABsBjJhBjIVAADMAABsBjPBBjOLBjNVAADMAABsAAC-BjVFBjUDBjTXAAHUAAB4AACgAACCBk8LBkZfBjaTAAAQBj8BBjdDAAAsBjxFBjghAABABjiVAADMBjkXAAEWBjmbAAGWBjojAABmBjqZAABIBjslAAC2BjunAADQBjwpAAGiAACYBjzjAABmBj7lBj2hAABABj4VAADMBj6XAAFCAAAAAAAIBj-hAABABkAjAABmBkYDBkRFBkEVAADMBkGZAABIBkIXAAHUBkKbAAG-BkMlAAFsBkOnAADQBkQpAAHAAACYBkXlBkUVAADMBkWXAAFCAAC8AACCAACgBkbTAAAQBk5jBkehAABUBksBBklFBkiXAAAEBkklAAAKAACaBknDAAAsBkpVAADMBkrXAAF2AAAABk2DBkzFBkwXAAACBkylAAAIAACaBk1XAAF2AADgBk4VAADMAADuBk7VAADMAABsBmIfBk_TAAAQBlBjAABmBlhDBlYFBlVhBlGBAADkBlIVAADMBlKZAABIBlMXAAHUBlObAAG-BlQlAAFsBlSnAADQBlUpAAHAAACYBlXXAAHUAAGQBlchBlbBAADkAAAMBlglBlfXAAFCAAGQAAC-Bl_BBl6FBlzhBlmlAACkBloZAABIBlqVAADMBlsXAAH4BlubAAGgBlwnAADQBlypAADmAACYBl5lBl2VAADMBl4XAAFCAAGQAAC-Bl-XBl9lAAFCAAAIAAACBmHhBmGlBmDVAADMBmFXAAFCAAGKAAHqAACgBmKTAAAQBmqhBmnjBmaBBmPDAACgBmVFBmSlAACCBmUXAAC8AACaBmXVAADMBmZXAAF2AAAABmmFBmhDBmeXAAACBmglAAAIAACaBmjVAADMBmlXAAF2AAGKAAAMBmpVAADMAABsBm-XBm1DBmuFAAHUBm0BBmxjAAF2BmzVAADMAABsAAAMBm7BBm4jAAF2Bm6VAADMAABsBm9jAAF2AACgAADWBrLdBowLBnDfAAAgBoFTBnkBBnHDAAAsBnbFBnKhAACeBnMVAAAcBnOXAABqBnQbAAGqBnSjAAE6BnUZAACOBnWlAACiBnYnAAEmBnapAAGYAACYBndjAAE6BnjlBngVAAAcBniXAACwAAAAAAAIBnmhAACeBoCDBn5FBnqVAAAcBnsbAAHIBnuXAAFkBnwZAACOBnyjAAE6Bn0lAAHMBn2nAAEmBn4pAAHKAACYBn7jAAE6BoBlBn-VAAAcBoAXAACwAAC8AACCBoEjAAE6AACgBoHjAAE6BoblBoKhAACeBoSBBoNFAACiBoPDAAAsBoRVAAHoAABsBoaDBoVFAAHMBoZXBoYVAAHoAABsAAB4AACgBodhAACeBonBBogDAAAsBomFBolVBokXAAHkAAB4AABsAAAIBovFBouDBotVBosXAAAAAAB4AABsAACgAACCBoyfAAAgBqOTBpbDBpMFBpJhBo4BAAEABo6VAAAcBo8bAAHIBo-XAAFkBpAZAACOBpCjAAE6BpElAAHMBpGnAAEmBpIpAAHKAACYBpLlAAHMAAC-BpQhBpPBAAEAAAAMBpalBpTVAAAcBpZBBpWXAACwBpYjAAE6AAGQAAAMAAC-Bp_BBp4FBpvhBpgjAAE6BpibAAGsBpklAACkBpmVAAAcBpoXAAIABpqZAACOBpsnAAEmBpupAADmAACYBpxVAAAcBpzjAAE6Bp3XBp2lAACwAAC-AAGQBp6jAAE6Bp-XBp9lAACwAAAIAAACBqBVAAAcBqJhBqIFBqHlBqGXAACwAAGKAAHYAAAMBqNlBqMXAACwAAGKAACoBq4hBqRjAAE6BqhlBqYDBqVFAAHMBqXBAAEAAAAMBqeFBqbBAACkBqdVAAHoAABsBqgVAAHoAABsBqrDBqkBAAEABqqFBqpVBqoXAAAAAAB4AABsAAAMBq3FBq2VBq1BBq0XBqzZBqybAAHeAAH-AAB2AAB4AAHqAABsAAAIBq6jAAE6BrKXBrJlBrEDBq_FAAHMBrDBBrCVAAHoAABsAAAMBrIBBrHVAAHoAABsAACgAAC-AAB4BtFLBrWhBrPfAABABrVTBrSVAAAcBrUjAABUAABaAAAeBsCBBrtTBraVAAAcBrsjBrdDAAAsBrjFBrgfAABmBrilAAAKAABkBrlfAABmBrnZAACOBrrbBrqnAAFoAABiAAAUAABaBsBfBrwjAABmBr4lBrzFAAC2Br1DAAAsBr3VAAHwAABaBr6DAAAsBsAFBr_VBr-XAAHkAABeAABaAAAIAAAeBsmFBsdDBsQjBsHfAABmBsPTBsKXAAACBsMbAAHIBsOlAAAIAAFAAAAeBsUTBsTVAAAcAABaBscfBsbVBsYlAAFsBsaXAAAAAABeAABaAAAeBslVBsgTAAAcBskfBsjjAABmAACgAAAeAAE0BtElBs3jBsqfAABmBs2TBstZAACOBs1DBs0bBsxVAAAcBsznAAFoAABiAAAqAAD6AAAeBtDDBtCXBs9TBs8VAAAcAABaBtBfBtAVAAHwAABaAAAeAABYAACgAACkBuJhBtujBtJfAABmBtplBtaBBtNFAACCBtPDAACgBtZTBtSVAAAcBtUZAACOBtYbBtXnAAFoAABiAAAUAAAeBtoFBtdDAAAIBtnTBtgVAAAcBtiZAACOBtmbBtlnAAFoAABiAAF8AAAeAAAMBttTBtsVAAAcAABkAAAeBuIVBtxTAAAcBuHfBt0lAAHwBt8DBt3BAADkBt7FBt6XAAAAAABeAAAMBuGFBuFBBuEXBuDZBuCbAAH0AAFyAAH8AABeAAHqAAAIAAAeAABaBuvlBuSfBuNjAABmBuRXBuQVAAHwAABaAABeBuuTButXBueDBuXFAAFkBudbBuaVAAAcBucnAAFoAABiAAEUBuqBBuhVAAAcBujZAACOBupbBuojBunnAAFoAABiAABaAAEUBusZAACOAAD6AAEMAAAeAAC-B4yLBzBTBvqfBu1hAABABvLBBu4DAAAsBvCFBu7lAAC2BvBdBu-RAAAeBvAXAABqAAAiAAFgBvEjAABmBvKdBvHRAAAeBvJVAAAcAAF-AAFuBvfdBvORAAAeBvQjAABmBvWFBvVDBvUbAAHIAAA0AACgBveDBvdlBvaVAAAcBvcXAACaAAAiAACCAACgBvpFBvmDBvjjAABmBvllAAFsAAFgBvojAABmAACgAAB-BwihBwBBBvuDAAAsBv4FBvxlAACkBv3dBv0RAAGGBv2XAABqAAAiAAFgBv-dBv7RAAGGBv9VAAAcAAF-BwAjAABUAAFuBwZdBwERAAGGBwGVAAAcBwYXBwJjAABUBwLZAACOBwTDBwSbBwPFAAFkBwRlAAFmAAB6AAA0BwXFBwWlAAFmAAB6AAFGAAAiBwhlBwcVAAAcBweXAAFmBwgjAABUAAFiAAFgBxmBBwlDAAAsBxJFBw8dBw5RBwqVAAAcBwsjAACQBwubAAGqBwwXAABqBwyZAACOBw0lAAGwBw2nAACSBw4pAAGuAACYBw7XAABqAAAiBw-XAABqBxIRBxHlBxCVAAAGBxEbAAGqBxGjAAAKAAFiAAFgAAAiBxXdBxURBxNjAACQBxPVAAAcBxTXBxSlAAFAAAAIAAAABxWZAACOAAFGBxhRBxgjBxbZAACOBxfbBxenAAFoAAFOAAAUAAFuBxljBxkVAAAcAAF-AAFuBykFByFDBxqbAAHIByERBx7dBxujAACQBxwVAAAcBxyXAAFkBx0ZAACOBx2lAAHGBx4nAACSBx6pAAHEAACYBx9XAAFkBx_ZAACOByDjByClAAAIAAFgAAFiAAA0ByTdByKRByJjAACQAACgByMZAACOByOVAAAcBySbByRnAAFoAAC6AAA0ByhRByWZAACOBygpByZVAAAcByflByebBydnAAFoAAC6AAGcAACoAAC4ByjVAAAcAAE0BzAdByxRByojAACQBywlByvDBysVAAAcByuXAAFAAAC8AACgAACCBy9DBy8lBy1VAAAcBy7XBy6bBy5nAAFoAAGMAAA0AAAiAACkBy_ZAACOAAFGAAB-B1VfB0EBBzFDAAAsBznFBzIlAAC2BzmdBzbRBzMhAABABzOjAABmBzQbAAG0BzSVAAAwBzUXAABcBzWZAAAyBzYnAADQBzapAAGiAACYBzdhAABABzlXBzgjAAAEBzkbBzjZAAHgAAB6AAA0AAAiAAFgB0BdBz0RBzrVAAAwBztjAABmBzvZAAAyBzzXBzylAAFAAAAIAAAABz2jAABmB0AZBz_XBz6hAABABz-VBz9lAAHwAAAIAAF-AAACAAFGB0DjAABmAAFuB0GhAABAB04FB0nDB0kdB0bRB0MVAAAwB0OjAABmB0QbAAHCB0SXAAH6B0UZAAAyB0WlAAFsB0YnAADQB0apAAHAAACYB0djAABmB0jbB0gZAAAUB0ilAAFsAAB6AAA0B0mlAAFsAAFgB0xdB0uRB0rVAAAwB0tjAABmAACgB0wjAABmAACgB01RB00jAABmAACgB03jAABmAACgB1UdB1FRB08jAABmB1ElB0_VAAAwB1DDB1CXAAFAAAC8AACgAACCB1RDB1IjAABmB1QlB1PXB1MVAAHwB1OnAADQAAGMAAAiAACCB1TjAABmAACgAAB-B3jdB2aRB11jB1ahAABUB1ulB1lBB1eFAAAKB1gVAABaB1iXAABeB1kDAAAsAAAAB1nVAABaB1tDB1qFAAAIB1sXAABeAADgAADuB1yBB1xXAABeAACaB10VAABaAACEB2DlB16hB15VAABkAABsB1-BB19VAABkAABsB2CDB2BXAAFAAAB4AACgB2HhB2GVAAEOAABsB2RBB2QVB2PXB2MFAAHkB2ODAAAsAAAIAAB4AABsB2ZFB2YDB2XVB2WXAAAAAAB4AABsAACgAACCB3ilB3DFB2kBB2fjAAAKB2hhAACkB2jVAAAGAABsB2shB2njAABUB2rXB2qZAABWAAB2AAAiB20DB2vjAAAIB2zXB2yVAAAAAABsAAAiB3CjB3BZB3AVB2_XB2-bB29nB28pAACYAADcAAC6AAA0AAAiAADuAAD0AACgB3NDB3KhB3HjAABUB3JVAACIAABsB3MBAAAsAAFcB3RhB3QjAABUAAHyB3hBB3gjB3fZB3eVB3dbB3cXB3bnB3apAACYAADcAAFWAAAiAAA0AAF-AAFGAAHyAAFcAAFeB4xRB4SjB3nhAABUB3_FB3sDB3rXAAACAAEsB3wBB3vlAAAKAAFgB3-lB39ZB38VB37XB36bB35nB34pAACYAAEqAAC6AAEoAAEsAADuAAD0AAFgB4RBB4CDAAAsB4QVB4PZB4OXB4NbB4MlB4LnB4KpAACYAAEqAAFOAAFgAAEoAAEsAAFQAAGAAAB-B4wXB4jDB4ilB4bhB4YBAAAsB4aZAABWAAB2B4fFB4eVAAAAAABsB4hBAAAsAAB-AAFgB4vFB4qhB4plB4oVAACIAABsAAFgB4uBB4tVAAHkAABsAACgAAFuAAB4AAAeB-QRB8FdB56TB43fAAAeB45jAACQB5bDB5QFB5NhB4-BAAGyB5AbAAHIB5CVAAAcB5EXAAFkB5GZAACOB5IlAAHGB5KnAACSB5MpAAHEAACYB5PlAAHGAAC-B5UhB5TBAAGyAAAMB5alB5XVAAAcB5ZXAAFAAAGQAAC-B5nlB5eVAAAcB5gXAAFAB5mFB5lhB5kBAACkAAGKAAGQAAAAB55BB54FB53hB5sbAACAB5uVAAAcB5wXAABYB5yZAACOB50nAACSB52pAADmAACYAAC-AAAIAAHqB7GfB59VAAAwB6hDB6WFB6RhB6CBAADkB6EjAABmB6GbAAHCB6IXAAH6B6KZAAAyB6MlAAFsB6OnAADQB6QpAAHAAACYB6TjAABmB6VlAAFsAAC-B6ahB6ZBAADkAAAMB6cjAABmB6glB6fXAAFAAAGQAAC-B7BBB66FB6zhB6mjAABmB6obAACAB6qXAABYB6sZAAAyB6ulAACkB6wnAADQB6ypAADmAACYB61jAABmB65lB64XAAFAAAGQAAC-B68jAABmB7AXB6_lAAFAAAAIAAAAB7FlB7EXAAFAAAGKAAHYB7mjB7hhB7WBB7PFB7MlAACCB7OXAABYAACaB7RDAACgB7TVAABaB7VXAABeAAAAB7YVAABaB7glB7bXAABeB7fDB7eFAAAIAAAMAAGKAACEB7llB7kXAABeAADWAAC-B8AhB7vlB7sBB7rVAABkAABsB7uVAABkAABsB7_VB74BB7zDAAE0B73FB72XAABYAAB4AAAIB7-DB79XB78FAAAAAAAMAAB4AAHqAABsB8ElB8DXAAFAAAB4AAC-B9LBB9KhB8jDB8KfAADkB8YTB8PFB8OlAACkAAFgB8XlB8SVAAAcB8UXAAFqB8WjAACgAAFiAAFgB8ajAACgB8iXB8hlB8eFAACkB8gVAACoAABsAAFgAAB4B8vFB8ofB8nlAACkAAFgB8sTB8rlAACkAAFgB8ulAACkAAFgB9JjB8yfAABmB86TB81ZAACOB85bB84nAAFoAAFOAAAUB9IVB9HZB9GXB9FbB9ElB9DnB9CpAACYAAEqAAFOAAFgAAEoAAEsAAFQAAGAAAFuAACeB-PFB9sDB9fTB9SfB9RlAAFsAAFgB9UXAAFkB9WbAAHIB9ehB9ZZAACOB9djB9clAAAIAAFgAAFiAACeB9jfB9ilAAFsAAFgB9rXB9qbB9njAAACB9pVAAAAAABsAAEoAAEsB-OhB-NlB9yfB9xjAABmAADAB9-TB91VAAAcB99XB94ZAACOB98bB97nAAFoAAFSAAF8AAGKB-MjB-LVB-KZB-JXB-IbB-HnB-GpAACYAAEqAAFSAAEoAAEsAAFUAAGEAADAAAFgAACeAAAMCBkdCAjhB_yBB-zDB-WfAADkB-qTB-bFB-aXAAFkAAAiB-dZAACOB-fVAAAcB-pXB-obB-jnAAC6B-ljAACgB-nlAAFqAAB6AAA0AAAiB-sjAACgB-ylB-vFAACkB-xVAACoAABsAAFeB_RFB_EfB-7TB-4jAABmB-6bAADyAAA0B-9jAABmB-_lAACkB_DZB_CbAAH0AAA0AAB6B_OTB_HlAACkB_NXB_KZAACOB_MjAAC8AAB6AAAiB_QlAACkAAFeB_VTB_UZAACOAAFGB_hfB_gZB_fVB_ajAABmB_eXB_dlAAHwAAAIAAACAAF-AAFGB_xjB_wVB_vZB_uXB_tbB_slB_rnB_qpAACYAADcAAFWAAFeAAA0AAAiAAFGAAF-AAHyCAiFCAJDB_4TB_3bAAHIAAA0CACfB_7jAABmCABbB_-ZAAAUCAAlAAFsAAB6AAA0CAIXCAFjAAACCAHVAAAAAABsAAAiCAhVCAMTAAAcCASfCAPjAABmCARlAAHwAAHqCAgjCAfXCAeZCAdbCAclCAbnCAapAACYAADcAAFaAAFeAAA0AABEAAAiAAHuAABCAAAMCBPBCBETCBDXCAsfCApjAABmCArlAACaAAC-CAuVAAAcCBClCA5DCAyFAAFkCA0ZAACOCA4bCA3nAAFoAABGAAA0CA7ZAACOCBBFCBAbCA_nAAFoAABGAAA0AAFGAAC-AAAiCBOfCBNlCBIjAABmCBMXCBLVAAHwAAEuAAAiAAC-AAFYCBjFCBaDCBZXCBUTAAFkCBYfCBXlAAFsAAC-AAFYAAAiCBijCBdfAABmCBhTCBgVAAAcAABCAAFYAACgAAAMCCWhCCBBCBwfCBpjAABmCBrDAADkCBvFCBulAACkAAFgAAFuCCATCB_lCB6DCB1FAACkCB3VAAAcCB5jAACgAABaCB8FAACkCB-VAAAcAAF-AAFgAAAeCCVFCCMDCCLlCCGfAAFsCCKTCCJXAAFkAAAiAAAeAAFgCCUjCCPfAABmCCTTCCSVAAAcAABCAAAeAADAAAAMAACeCWvfCMQTCIXHCEmRCCddAAAeCDdLCCghAAFYCDCBCC1FCCkDAAAsCCmjAACyCCoVAADMCCqXAAEWCCsZAABICCubAAGWCCwlAAGSCCynAADeCC0pAAGUAACYCC3DAAAsCC5jAACyCC7VAADMCDBXCC-ZAABICDAlAACaAAAIAAAACDEjAACyCDcDCDVFCDIVAADMCDKZAABICDMXAAHUCDObAAG-CDQlAAG8CDSnAADeCDUpAAG6AACYCDblCDYVAACECDaXAACaAAC8AACCAACgCDfjAACyCD_DCD2FCDzhCDkBAAGeCDmVAADMCDoZAABICDqXAAHUCDsbAAG-CDulAAG8CDwnAADeCDypAAG6AACYCD1XAAHUAAGQCD6hCD5BAAGeAAAMCD-lCD9XAACaAAGQAAC-CEdBCEYFCERhCEElAACkCEGVAADMCEIXAADgCEKZAABICEMbAADyCEOnAADeCEQpAADmAACYCEXlCEUVAACECEWXAACaAAGQAAC-CEcXCEblAACaAAAIAAACCElhCEklCEhVAACECEjXAACaAAGKAAHqAACgCGqdCFnLCEqhAACeCFMBCE_FCEuDAAAsCEwjAAE6CEyVAAEeCE0XAAHiCE2ZAAEiCE4bAAGaCE6lAACiCE8nAAEmCE-pAAGYAACYCFBDAAAsCFDjAAE6CFFVAAEeCFLXCFIZAAEiCFKlAACaAAAIAAAACFOjAAE6CFmDCFfFCFSVAAEeCFUZAAEiCFWXAAHaCFYbAAHOCFalAAHMCFcnAAEmCFepAAHKAACYCFllCFiVAACECFkXAACaAAC8AACCAACgCFpjAAE6CGLDCGAFCF9hCFuBAAEACFwVAAEeCFyZAAEiCF0XAAHaCF2bAAHOCF4lAAHMCF6nAAEmCF8pAAHKAACYCF_lAAHMAAC-CGEhCGDBAAEAAAAMCGKlCGHVAACECGJXAACaAAGQAAC-CGXlCGOVAACECGQXAACaCGWFCGVhCGUBAACkAAGKAAGQAAAACGpBCGoFCGnhCGcZAAEiCGeVAAEeCGgXAADgCGibAADyCGknAAEmCGmpAADmAACYAAC-AAAIAAHqCHmjCHFhCHClCG3BCGwFAACCCGyVAABsCG0DAACgCG2XAAB4AAAACG5LAABUCG7VAABsCG9XAAB4CHBDCHAFAAAIAAAMAAGKCHEVAABsAABkCHXlCHIXAAB4CHKVAABsCHSBCHRLCHOFAAAKCHQDAAAsAAAAAAEMCHWDCHVFAAAIAABYAAE0CHdBCHcLCHbXAAB4AAFAAAC-CHlFCHiDCHhXAAACAAFACHkVAABsAABkAACkCH-hCH9VCHqlAACECH0DCHtBAADuCHvLAACKCHzXCHyFAAAAAAAMAABeCH8FCH3LAACKCH7BCH6XAADgAABeAAHqAAAIAABaCIClCIBXAACaAABeCIOBCINLCIMVCILXCIIFAAHkCIKDAAAsAAAIAABeAABaAAC-CIWFCIVDCIUXCITVAAAAAABaAABeAACgAACCCKbLCI2hCIbjAABUCIvdCIeRAAAeCIklCIhVAACECIjXAACaAAAiCIqDCInBAAAsCIpZAADYAAB6CIuFCItZAADYAAB6AAAICI1lCIyVAACECI0XAACaAAFiAAFgCJYjCI9dCI6RAAAeCI8XAAB4AAAiCJXlCJOFCJBXAAB4CJDBAAAKCJFDAAAICJNRCJIVAABsCJKZAAB2CJMbAAH-AAGcAAAiCJWBCJRDAAAsCJTVAABsCJVXAAB4AAAAAAB-AAFgCKAdCJbRAAAeCJtBCJeDAAAsCJoFCJnXCJilAACaCJmZCJlbAAHgAAA0AAB6AAAiCJsXCJrlAACaAAAIAAACCJ5FCJ4DCJ3XCJ2bCJzZAAAUCJ1lAACaAAB6AAA0AAAiAACgCJ_DCJ-lCJ9XAACaAAAiAACCAACgCKWRCKRFCKIDCKHXCKGlAACaAAFgAAFiCKQBCKPlCKMVAAAGCKOXAACaAAFiAAFgAACgCKVDCKUBAAAsAAB-AAFuCKalCKZXAACaAAAiAAFgCK3dCKeRAAAeCK2XCKhjAAB4CKjlAACaCK1hCKsBCKnFAADgCKrDCKqZAAD0AAB6AAAICK0DCKzFCKyZCKxbAAAUAAA0AAB6AAAMAAHqAAC-AAAiCLtRCLYBCLXhCLIjCK9DAACgCLBFCLAlAACCAAFgCLHlCLEVAABsCLGXAAB4AAAAAAFgCLSDCLRlCLMFAACkCLOVAACECLQXAACaAAFiAAFgCLWFCLVlAACkAAFgAAFuAACeCLsFCLjDCLejCLdlAAAIAAFgCLiXCLhlAACaAAFgAAFiCLrjCLqlCLnVAABsCLpXAAB4AAGKAAFgAADAAAAMCMPhCL-BCL5jCL4lCLzFAACCCL1DAACgCL3VAABsAAF-AAFgCL9lCL8XAACaAAAiAAFgCMIjCMHlCMGFCMDDAAAICMFVAABsAABCAAAMAAFgCMODCMNXCMMlAACaAAFgAAAiAADAAACeCR-LCPjHCNgRCMvdCMWhAACeCMiBCMdFCMaDAAAsCMcXAAEWAAA8CMfDAAAsCMhZAABIAAF6CMkjAAE6CMqFCMpDCMobAAG-AABwAACgCMulCMtVAABkAAHcAACCCMxZAABICNJFCM2BCM1XAAEWAAA8CM-hCM9XCM6jAABUCM8lAAHSAAASAAA8CNCDCNBXAAHUAAA8CNIbCNHjCNGXAAF2AAA8AACgAAAaCNfDCNUhCNNjAABUCNTlCNQVAACICNSXAAHSAAA8AAASCNWBAAAsCNajCNZXAAF2AAA8CNelCNdVAADMAAHcAAASAAF6COWdCNjhAACeCN9BCNwFCNnDAAAsCNpjAAE6CNrlAACiCNvZCNubAAHgAABwAAASCNyDAAAsCN8ZCN7VCN2jAAE6CN6XCN5lAAHoAAAIAAACAABuAAF6COLFCOIDCOHbCOCZAAAUCOEjAAE6COGlAAHMAAASAABwCOKjAAE6AACgCOTDCOOjAAE6COSlCORVAAHoAAHcAACCCOVjAAE6AACgCPilCO_FCOeBCObjAAAKCOdVAAAGAABaCOmhCOhjAABUCOlZCOkXAABWAAA8AAH8COwDCOpjAAAICOvZCOuXCOtVAAAAAABaAAA8AAH8CO-ZCO9VCO8XCO7bCO6jCO5nCO4pAACYAACWAAC6AACgAABwAAA8AAE0AAD6CPLDCPIhCPDjAABUCPHZCPGVAACIAABaAAH8CPKBAAAsAAB0CPRhCPQZCPPVAACIAABuAAF6CPhBCPgZCPfVCPeXCPdbCPcjCPbnCPapAACYAACWAAGCAAHmAABwAAA8AABuAAF6AAB0AACUCR9RCQidCQBhCPoZAAESCPqVAAEOCP4FCPxBCPujAABUCPwbAACAAAAaCP3bCP0jAABUCP2lAAFyAAASAAAaCQADCP_bCP8jAABUCP-lAAFyAAASAAAaAABuCQFjCQEXAABeAAA8CQRBCQQbCQJlAAFyCQLDAAAsCQPFCQOZAAHgAAASAAAIAABwCQbFCQaDCQZbCQWZAAAUCQYlAAFyAAASAABwAACgCQhDCQglCQfXAAFAAAA8AACCAACgCRQFCRPlCQsBCQnhAACkCQpjAAAKCQrVAAAGAADSCQ2hCQvjAABUCQ1XCQyZAABWCQ0VAACIAADSAAA8CRADCQ_XCQ-bCQ7jAAACCQ9VAAAAAADSAABwAAA8CROZCRNjCRMVCRLXCRKbCRJnCRIpAACYAAEqAAC6AABwAAA8AAGoAACgAAGmAAFgCRmDCRjhCRilCRVBAAAsCRhXCRYZAABWCRgbCRfpCRcVAACICRejAABUAADSAAByAAAaAAA8AAFgCRlBAAAsAAB-CRqhCRpjAABUAAFuCR8BCR7ZCR6XCR5jCR4bCR3VCR2lCR1nCR0pAACYAAEqAAFOAAFgAABuAABwAAFuAAA8AAF6AAB-AAAQCUYRCSfdCSeXCSDjAABeCSFlAAFACSPBCSOhCSJFAABYCSNDCSMZAAD6AAASAAAIAAC-CSdDCScFCSTHAAHUCSbZCSWVAAAACSahCSZbAAAUAABwAAC-AAASAAAMAAHqAAA8CTVHCS6DCSlFCSkXAAHUAAA8CS5BCSwhCSpZAABICSvXCSsjAACgCSulAAHWAAASAAA8CS4XCSzZAABICS1VAADMCS3jAAF2AAEEAAA8AAAMCTQBCS9ZAABICTPFCTIhCTHXCTCjAAC8CTGbCTFlAACkAAASAAAaAAA8CTOXCTLVAADMCTNjAAF2AAEEAAA8AAF6CTUFCTTZAABIAACuAAAMCT5BCT4hCTjDCTajAACgCTilCThpCTeFAACkCTgVAACoAADSAAEqAAFgCTnFCTmlAACkAAFgCT3ZCT2XCT1jCT0bCTzVCTylCTxnCTwpAACYAAEqAAFOAAFgAABuAABwAAFuAAA8AAF6AACeCUXFCUEDCUDXCUCbCT_jAAACCUBVAAAAAADSAABwAAA8CUWhCUVjCUUVCUTZCUSXCURbCUQlCUPnCUOpAACYAAEqAAFSAAFgAABwAAA8AACuAAEIAADAAACeAAAMCVqdCVpHCU4DCUrFCUohCUfBAAEACUnbCUiZAAAUCUkjAAE6CUmlAAHMAAASAABwCUqlAAHMAAC-CU3BCUuhAAEACUwjAAE6CU2XCU1lCU0VAAHoAAEEAAC-AAA8AAAMCVYBCVNFCVEhCU9jAAE6CVBZCVAbAAHeAABwCVDlAACkAAASCVGjAAE6CVMXCVLlCVKVAAHoAAEEAAC-AAA8CVXZCVWXCVVVCVSlAAHoCVUjAAE6AAAIAABuAAA8AAF6CVoFCVlhCVkZCVjVCVejAAE6CViXCVhlAAHoAAHqAAA8AAEIAACuCVnjAAE6AACgAAAMAAAQCWuhCWJBCWIlCVvFAACkCV3DCVyjAACgCV2HCV1VAACoAABaAAAQCWHHCWGZCWFVCWEXCWDbCWCjCWBnCWApAACYAACWAAGCAAHmAABwAAA8AABuAAF6AAAQAACUCWZDCWYFCWXlCWOjAAAICWWHCWVZCWUXCWTVAAAAAABaAAA8AAH8AAAQAACUAAAMCWtFCWsHCWrjCWqVCWpbCWoXCWnZCWmlCWlnCWkpAACYAACWAAG2AACUAACuAAA8AABwAAEIAAHsAAAQAAAMAAGGCfRTCbidCZTLCXcHCXJRCW2hAACeCXABCW7FCW6lAACiAADGCW9DAAAsCW_jAAE6AAHQCXCjAAE6CXIlCXHDCXGFAAHMAAA-AACgAABSCXLjAAE6CXblCXUFCXPBAACiCXRDAAHMCXThAACeAACgCXaDCXXhAACeCXZBAAAsAAA-AAHQAABSCYGRCYFlCXmhCXhVAABkCXjjAABUCXlXAAFAAAGOCX6jCXxFCXqVAABaCXsDAAAICXuBAAAKCXwXAABeAAH2CXzVAABaCX3DCX2BAAAsAAA-CX5XAABeAAAACX-BCX9XAAFAAAGOCYEDCYDFCYCXAAFAAAGOAAA-AACgAADGCY0jCYJhAABUCYhFCYODCYNXAAACAAAiCYSBCYRXAAAEAAAiCYgVCYfXCYeZCYdbCYclCYbnCYapAACYAADOAAC6AADGAAA0AAFIAAAiAAGkCYzBCYkDAAAsCYyXCYxZCYwbCYvVCYulCYtnCYspAACYAADOAAFEAADGAAF-AAA0AAFGAAAiAAA-CZSXCZRlCZChCY9FCY6BAACkCY8VAACIAAD-CZBDCZAVAACIAAD-AAHQCZKDCZHFCZGVAAAAAAD-CZJBAAAsAAA-CZQFCZPBCZOVAAAGAAD-AACgAAHQAABSAAAiCaJRCaIlCZtjCZiFCZZDAAAICZhhCZcBAACCCZeVAABaCZgXAABeAAGKAABACZkVAABaCZsBCZpDCZohAACgAABACZrXAABeAAAAAAAMCaBDCaAhCZ5BCZyFAACkCZ0VAABkCZ2HAAEACZ4XAAFAAAGOCZ_FCZ8HAAHMCZ-XAAFAAAGOAAAMAABACaHBCaGFCaFhAACkAABAAAHQAAEGAADGCafHCaelCaVFCaODAAHMCaSBCaRhAACkAABACaUjAAE6AAEGCadBCaaDCaZhAAEAAABACacjAAE6AAHQAAAMAADGCbDBCbChCa3jCakDAACgCaoFCanlAACCAADGCa2XCa1ZCa0bCazVCaylCaxnCawpAACYAADOAAFEAADGAAF-AAA0AAFGAAAiCbBlCa6FAACkCbADCa_XCa-VAACoAAD-AAAiAAHQAABSAABACbhFCbODCbNXCbIjAAACCbMlCbLVAAAAAAD-AABSAAAiCbghCbfjCbeVCbdZCbcXCbbbCbalCbZnCbYpAACYAADOAACsAADGAAA0AAAiAABEAABCAAEGAABAAAAMCdURCdTHCccLCbvhCbojAABUCbulCbrVAACICbtXAAHSAAGOAABSCcJBCb8FCbzXAAEWCb1DAAAsCb7lCb4VAAAGCb6jAAAKAAGOAADGCb-DAAAsCcIjCcBZAABICcHpCcEVAADMCcGXAAF2AAAAAAAuAAHQCcbFCcUDCcNXAAHUCcPZAABICcTjCcSlAAAIAADGAAGOCcajCcXVAADMCcZXAAF2AAH2AACgAAA-Cc-BCc9hCcuDCclFCcijAACgCcklAACkAABSCcnjAACgCctlCcqVAACoCcsXAAHWAAGOAABSCcyFCcxlAACkAADGCc8jCc1ZAABICc7pCc4VAADMCc6XAAF2AAAAAAAuAAHQAABACdSFCdHDCdCXAAHUCdGjCdFlAAAIAADGAAGOCdRhCdQjCdLVAADMCdPlCdOXAAF2AAGKAADGAAEGAABAAAAMAAAgCfQHCfPlCeYLCd3FCdsjCdbBAAAKCddDAAAICdfhAABUCdrVCdqZCdpXCdobCdnnCdmpAACYAADOAAC6AAECAABQAAD6AAE0Cd2XCd1VCdwBAAAGCdyhAACICd0DAAAAAACgAABaAABQCeDDCeAhCd7jAABUCd_XCd-VAACIAABaAABQCeCBAAAsAAA-CeHhCeGjAABUAAHQCeXBCeWXCeVZCeUVCeTbCeSjCeRnCeQpAACYAADOAAFEAAHQAAECAAGIAAFKAABQAAA-Ce0BCezhCecFAACkCekDCefjAACgCejXCeiVAACoAABaAABQCeyXCexZCewVCevbCeujCetnCespAACYAADOAAFEAAHQAAECAAGIAAFKAABQAABACfOFCe9DCe8XCe5jAAACCe7VAAAAAABaAABQCfNhCfMVCfLZCfKXCfJbCfIjCfHnCfGpAACYAADOAACsAAEGAAECAABQAAFMAAG4AABAAAAMAADGAAAgChXRCgGLCfvHCfqjCfXhAABUCfhBCfcFCfbXAAAEAAA8CfeDAAAsCfgZAABIAAF6CfpFCfmDCflXAAACAAA8CfoVAADMAADuAAA-CfulCftVAADMAABsAABSCgFdCgAjCfzhAABUCf_lCf4FCf3XAABeAAA8Cf-BCf7DAAAsCf9VAABaAABuAAA-AADGCgElCgDXAAFAAAA8AABSAAAgChWhCgxBCgcdCgTjCgOFCgNlAACCAADGCgQDAACgCgSVAABaAABuCgblCgWFAACkCgaDCgZVAABkAABsAAHQAABSCgwHCgnjCggDAACgCgkFCgjlAACCAADGCgmZAABIAAF6CgvlCgsDCgrXAAHWAAA8CguFAACkAAHQAABSAAAgChJDChIFCg9jCg4HCg3XAAACAAA8Cg8dCg7XAAACAAA8AAAgChHlChCHChBXAAHUAAA8ChGdChFXAAFAAAA8AAAgAABSAAAMChVFChUjChPdChOVAABaAAEIChTHChSVAADMAAEIAAAgAAEGAAAMAABACiFdCiEHChtLChcjAAE6ChslChlFChgBAACiChiDAAHMChkhAACeAACgChrDChohAACeChqBAAAsAAA-AAHQAABSCiDhCh4BChxjAAE6Ch3lCh0DAAEACh2FAACkAAHQAABSCiADCh_FCh8jAAE6Ch-lAAHMAABSAAAMCiCjAAE6AAEGAABAAAAQAAAeC4uJCvdHCp8LClNBCj8FCixRCiWdCiPfAAAgCiRlAACiCiTXAAEWCiVTAAAQAACaCiYXAAEWCiqfCihDCichAABACieTAAAQCigZAABEAADUCijlAAC2CilbAAGWCipjCioVAAD-AAAWAAAOCiulCitVAAEyAAAWCiwTAAAQAACaCjVdCjEDCi9TCi2fAAAgCi4hAACeCi6XAABqCi8VAAEIAAAWCi_jAADACjBfAAAgCjDlAACiAAAOCjGlAACiCjIfAAAgCjQTCjLXAABqCjPVCjOjAADSAAAOAAAWCjUjCjTXAADCAACaAAAOCjplCjYfAAC2CjkjCjbhAACCCjdDAAAICjjTCjgVAAEKCjiXAABqAAAWAAAeCjoTCjnXAABqAAA2AAAeCj7XCj6jCjtTAABqCjvDAAACCj5VCj4bCj3fCj0hAABACj2nAAC0AAF0AAAeAAFyAABkAAAOAAFAClMDCkjRCkIdCkBVAABCCkDTAAAQCkFjAADACkHfAAAgAABsCkUfCkLjAAEGCkNhAABACkPZAABECkTlCkSXAAFCAAA2AAAOCkWTAAAQCkejCkZhAACgCkbVAABCCkdXAAEYAAAWCkilCkhZAABEAAB2AAAOCk5dCkwTCknfAAAgCkphAACeCkrVAAEICkvXCkulAACwAADEAAAWCkyfAAAgCk0jAADACk4lCk3VAACmAABsAAAOClDjClATCk9VAAEICk_XAAEQAAAWClCfAAEGAAAeClLVClKlClHTAAEIClJfAAF4AAAeAAAOAABaAACMCmBhClwXClVRClSlAAHSClUjAAEaAAAOCldlClYTAAFmCladAACeClcfAABAAAAeClfdAACeClvVClujCljTAAEECltbClqDClnFAAAAClpfAABAAAAeClsfAABAAAAeAAFyAAAOAABkCmAjCl_VCl0RAAEuCl2TAAEECl4dAACeCl-lCl9ZCl8fAABAAAAeAADUAAFAAAAWAAA2CojFCnKDCmrXCmGjAAACCmqlCmXRCmKdAAFACmMTAAAQCmUZCmPbAAAUCmRVAAAACmTfAAFCAABsCmWfAAFCAAB2CmjZCmaVAAAACmidCmdTAACwCmfbAAAUCmhfAAAgAABsAABaCmpdCmmTAACwCmofAAAgAAB2AAH8AAAOCnJjCnIZCmvlAAAICnHVCm8RCmzdAABaCm1TAAAQCm7nCm4bAAAUCm6fAAD-AACaAAF0CnGdCm_TAADSCnFnCnCbAAAUCnEfAAAgAACaAAF0AAFAAAAWAADUAAA2CoilCoLXCngRCnPdAAFACnRfAAFCCnTTAAAQCnfZCnenCndVCncbCnbjCnapAACYAADqAACgAAD2AADuAAC6AAD0CnydCnjTAACwCnlfAAAgCnxZCnwnCnvVCnubCntjCnspAACYAADqAACgAAD2AADuAAC6AAD0CoKZCoJVCoATCn3fAACECn_nCn-bCn9jCn8pAACYAADqAACgAAD8AAC6CoIbCoHnCoGjCoFpAACYAADqAACgAAC6AAD8AAE0AAD6CohjCogZCoXRCoQTAAAQCoWVCoTdAABaCoVfAAD-AADiAAAWCofdCoafAAAgCoeTCodVAADSAAAWAADiAAEwAADUAAA2AAFwCp7DCp6jCpDRCoufCopdAAAgCorXAAEcCotVAAD-AAAWCowTAAAQCpClCo1dCo0VAABaAADsCpBZCpAnCo_VCo-XCo9bCo8pAACYAADmAADyAADgAADsAADoAADwAACkCpddCpGfAAAgCpOTCpNlCpKXAACwCpMVAADSAAAWAACkCpclCpbZCpanCpZVCpYXCpXbCpWpAACYAADmAADyAADgAADsAADoAADwAACkCp5lCp4ZCptTCpifAAB2CpsnCprVCpqXCppbCpopAACYAADmAACAAABYAAE2AADoCp3VCp2bCp1XCp0nCpzpAACYAADmAADoAABYAACAAAE2AAD4AACkAACcAACMCs8hCrbBCqgFCqBlAACkCqFXCqEjAAC8AAAOCqfjCqeVCqTRCqKdAABaCqMfAAD-CqSZCqPDAACgCqRTAAAQAACaAADUCqddCqWTAADSCqcZCqZDAACgCqbfAAAgAACaAADUAAFAAAAWAAAOCraDCqxVCqsRCqldAAE0CqnfAAGkCqpjAACgCqrlAACoAAAOCqujAACgCqwlAACoAAAOCrHZCq0jAACgCrGlCrFXCq-RCq5dAAD6Cq7fAAFCCq9TAAAQAABsCrEdCrBTAACwCrDfAAAgAABsAABaAAAWAAAOCrJjAACgCrZXCrYlCrRRCrOTAAAQCrQfAAFCAABsCrXdCrUTAACwCrWfAAAgAABsAABaAAAOAAAWAACMCsTlCsMXCrzRCrgdAAFACrifAAFCCryDCrxFCrmjAAACCruZCrpbAAAUCrrTAAAQCrtVAAAAAABsCrwTAAAQAAB2AAAMAAAsCsLDCsKFCr3jAAACCsDZCr6VAAAACsCdCr9TAACwCr_bAAAUCsBfAAAgAABsAABaCsJdCsGTAACwCsIfAAAgAAB2AAH8AAAMAAAsCsSFCsRDCsQjAAAIAAA2AAAsAAAMCs7jCs6VCsnRCsYdAABaCsafAAD-CsmDCslFCseXAAAACskZCsjnCsiTAAAQAACaAAF0AADUAAAMAAAsCs5DCs4FCsrXAAAACs3ZCs2dCsvTAADSCs1nCsybAAAUCs0fAAAgAACaAAF0AAFAAADUAAAMAAAsAADEAAAOCvclCu_XCtmRCtBfAAFCCtDTAAAQCtfBCtejCtHdAABeCtdZCtUDCtLFAAACCtTnCtSVCtRbCtQpAACYAADIAADaAACKAADKCtcnCtbVCtabCtZpAACYAADIAADaAACKAADKAADYAABUCtlDCtkFCtjjAAACAABUAAAMAAAsCuKdCtpTAACwCtrfAAAgCuDBCuCZCuBnCuAjCt5DCtyFAAACCt4VCt3bCt2pAACYAADIAADaAACKCt_VCt-bCt9pAACYAADIAADaAACKAABUAADKAADYCuJDCuIFCuHjAAACAABUAAAMAAAsCu4BCu3ZCu2VCujTCuQfAACECuinCubDCuUFAAAACuabCuZjCuYpAACYAADIAABUAAEUCuhbCugjCufpAACYAADIAABUAAEUAADKCu1bCuuDCunFAAAACutnCusjCurpAACYAADIAABUAADKCu0nCuzjCuypAACYAADIAABUAADKAAEUAAEOAAESCu-DCu9FCu8jAAACAABUAAAMAAAsCvbjCvWBCvVVCvKRCvFdAABaCvHTAAAQCvJfAAD-AADWCvOTCvNdAADSAAEMCvUZCvTdCvSfAAAgAADWAAEMAADUAAAWCvaDCvZFAAAIAAAMAAAsAAA2AAC-C1ddCwWRCwRlCwKBCvthCvkFAACkCvsDCvnVAABkCvpZAAD6CvrXAAFAAAAWAACMCwDLCv8FCvxfAAC2CvzTAAGwCv5jCv2XAABeCv4VAABaAAAWCv7XAAFAAAA2CwCDCv_VAABkCwBXAAFAAAAWAACMCwFXAAFACwJjCwIVAABaAAAWAAA2CwMXAAFACwQjCwPVAABaAAAWAAA2CwVjCwUVAABaAADEAAAOCzqLCzpXCyKFCw_TCwcBAABqCw2lCwfhAAFmCwnDCwmZCwjjAAACCwlbAAAUAAA0AABICw1ZCwqfAACaCw0nCwzVCwybCwxjCwwpAACYAADqAACgAAA0AADMAAC6AABICw-jCw9VCw6DAAAACw8hAAEEAAFwAADEAAAOCxpfCxSBCxHDCxElAAC2CxGjAAACAAAOCxJlAAC2CxRZCxQnCxPVCxObAAC0AAA0AADEAAF0AABICxYDCxXZCxWbAAAUAAA0AABICxahAABACxolCxnZCxmnCxlVCxkbCxjjCxipAACYAADqAACgAAA0AADMAAC6AABIAAFwCyJlCyIjCxtDAAACCx7BCxwhAACCCx6ZCx5nCx4VCx3bCx2pAACYAADcAAA0AADMAADeAABICyHhCyGZCyFnCyEVCyDbCyCpAACYAADcAAA0AADMAADeAABIAAGeAACyAAFeCzoDCyvBCyUTCyPjAAEQCyTlCySVAAEIAADMAAAOCyefCydZCyYnAACsCyclCybVAAF4AADMAAF0AABICyulCytZCysnCyjhAAC6CyrVCyqbCypjCyopAACYAADcAACyAAA0AADMAADeAABIAAFeCzHhCy2TCyzlAAFmCy1jAAEgAAAOCy4fAABACzGlCzFZCzEnCzDVCzCbCzBjCzApAACYAADcAACyAAA0AADMAADeAABIAAFeCznlCzYTCzLfAACaCzXnCzWZCzVVCzUbCzTjCzSpAACYAADmAACcAAA0AADMAABIAADoCzmfCzlnCzkZCzjVCzibCzhjCzgpAACYAADmAACcAAA0AADMAABIAADoAAFcAACkAACMAAAiC0ShC0HBCz-DCzvjAACgCz9XCz8lCz7ZCz0FAACkCz4TCz3VAACoAADMCz6VAACoAADMAABIAAAOAAAiC0GFC0FXC0ClAACkC0EjAAC8AAAOAAAiAACMC0RFC0QDC0PXC0OZC0NbAAAUAAA0AABIAAAiAAAsAAAMC1SBC1RXC1QlC0xTC0wZC0vjC0afAAB2C0mDC0dFAAACC0lnC0kVC0jbC0ipAACYAADIAAA0AADMAADKC0ubC0tVC0snC0rpAACYAADIAADKAADMAAA0AABUAABIC1PfC1OZC1DDC04FC03jAAACAABUC1CnC1BVC1AbC0_jC0-pAACYAADIAABUAAA0AADMAADKC1NbC1MVC1LnC1KjC1JpAACYAADIAABUAADKAADMAAA0AABIAAFYAAC-AAAiC1cFC1bDC1aXC1ZlC1YjAAACAABUAAC-AAAiAAAsAAAMC3lRC3klC2fFC1-hC1jBAACkC19jC1mDAAAIC18LC1tTC1qXAAEgC1sVAAEEAAAWC1vfAABAC17ZC16nC15VC14XC13bC12pAACYAAEqAAEoAAEsAAEeAAEmAAEiAAAsAAE6C2eLC2DDC2CjAAAIAAE6C2dBC2GfAAC2C2OTC2JXAABqC2NjC2MVAAEKAAAWAAA2C2cXC2bZC2anC2ZVC2YbC2XjC2WpAACYAAEqAAE6AAEoAAEeAAEmAAEiAAEsAAEAAACeC3jDC3AhC2lBC2kjAACgAAE6C2_LC2uTC2pXAAFmC2tjC2sVAAEEAAAWAAA2C2wfAABAC2-XC29ZC28nC27VC26bC25jC24pAACYAAEqAAE6AAEoAAEeAAEmAAEiAAEsAAAMC3iBC3hLC3GfC3FjAAEGAAE6C3STC3PXC3OnC3LZAACuC3NbAAE4AAAYAAEmC3RZAACuAADUC3gXC3fZC3enC3dVC3cbC3bjC3apAACYAAEqAAE6AAEoAAEeAAEmAAEiAAEsAACeAAB-AACMAAFgC4NhC4MjC4LlC36FC3rBAACCC3zTC3yXC3vLAAEgC3xDAAACAAAsAAAiC35fC32DAAAIC34LAABAAAAsAAAeC4KDC4DTC3-BAACgC4CLC4BVAAEEAADMAAAMC4JfC4GBAACgC4ILAABAAAAMAAAeAACMAAFgAAE6C4tLC4kBC4jjC4ilC4XfC4UDAAEGC4WFAAC2AACMC4hTC4cDC4bXAAEQAAAiC4gFC4fVAAEKAADMAACMAAAeAAFgAAE6C4sFC4rDC4qjC4plAAAIAAFgAAE6AAEAAAB-AACeC_ifC4_TC46jC43lC40XAAB4C42VAABsAAAWC45VAABsAADEC4-lC49XAACaAAA2AAAOC65dC64ZC63VC5IRC5FjAABaC5HlAABkAAAOC62XC6FFC5MDAAAAC5chC5VBC5QlAACkC5UHC5TjAAC8AAAOAAAQC5bbC5aLC5ZHAACeAAAQAAAsAABwC56nC5vBC5uHC5lLC5ijAADCC5klAACiAAAOC5tjC5sbC5rlC5qpAACYAADIAAC-AABwAABUAAAQC55LC54bC53jC52lC51pAACYAADqAAFwAACgAABwAAAsC6EBC6DbC6CLC6BHC6AlAACiAAF0AAAQAADKAABwAAC6C61bC6UhC6TDC6OBC6LlAACoC6NnAAC6AAF0C6SLC6RHAACeAAAQAAAMAACMC6oBC6fLC6eDC6dHC6alAACmC6cnAAFSAAF0AAAQAACMC6nlC6mnC6ljC6kpAACYAADIAABUAADKAAC-C60lC6zDC6yLC6xnC6wjC6vpAACYAADmAACcAADoAAAMAACMAACkAABwAAA8AAAcAACOC-LRC9AHC8_ZC74LC7fDC7ABAABEC7GFC7FXC7EbAAAUAABwAAA8C7QhC7PVC7KnAABGC7ObC7NlAAE8AAF0AABwAAAcC7ejC7dnC7cVC7bXC7abC7ZlC7YpAACYAADmAACkAABwAAA8AAAcAADoAACcC73FC72XC7jBAAEWC7phC7mlAAHSC7onAABGAAF0C71lC70nC7zVC7ybC7xjC7wpAACYAADqAACgAABwAAAcAAC6AAFwAAA8AACMC8ehC8XBC8KDC8BFC7-jAACgC8AbAAAUAABwC8DnAAC6C8JbC8IVC8HlAACoAAF0AAAcAABwC8WFC8NlAACkC8VVC8UnC8TXC8SjAAC8AAAOAAA8AAF0AAAcAACMC8dFC8cDC8bbAAAUAABwAAAsAAAMC8-lC8vFC8ujC8jDAAAIC8tnC8sVC8rpC8qXC8pbAACYAABwAAA8AADIAAAcAADKAABUC89BC88XC87bC86VC85nC84jC83pAACYAADIAABUAADKAAAcAABwAAA8AAAMAAC-AACOC-KlC9lFC9kjC9FDAAAIC9VBC9IhAACCC9UZC9TnC9SVC9RpC9QXC9PbAACYAABwAAA8AAEqAAAcAAEmAACOC9jZC9inC9hVC9ghC9fXC9ebC9dpAACYAAEqAABwAAA8AAEAAAAcAAEmAACOAAE6C-JDC94BC93ZC92jC9rhAACgC91nC90VC9zpC9yXC9xbAACYAABwAAA8AAEqAAAcAAEmAAE6AACOC-IhC-HXC-GbC-FpC-EVC-DZC-CjC-BnAACYAAEmAAE6AACOAAAcAAEqAABwAAA8AAB-AACMAAFgC_hHC_glC-3FC-2ZC-hhC-gjC-TBAACCC-VDAAAIC-fnC-eVC-dXC-cbC-bpAACYAACWAABwAAA8AAAcAACSAACQC-1LC-mDC-ljAAAIAACQC-0BC-znC-yXC-xVC-wbC-vjC-upAACYAACWAACQAABwAAAcAAA8AACSAAGyAAGGAACOC_fDC_MhC_LZC_KnC-9BAAC6C_JXC_ILC_HVC_GbC_FjC_EpAACYAACWAACQAABwAAAcAAAMAAA8AACSAACOC_eBC_dLC_cZC_bnC_aXC_ZVC_YbC_XjC_WpAACYAACWAACQAABwAAAcAAA8AACSAACOAAGGAAB0AACMAACUAAAQDDwTDDvlDA8RDA7jDAIdC_zBC_uhC_rFAACCC_tDAACgAACMC_wXAABeC_yVAABaAAAWC__DC_2FAAAIC_-LC_9hC_6VAABaC_8XAABeAAAWAAA-AAAMDAHhDAGLDADVAABaDAFXAABeAAAWAAAsAADkDAiFDALDAAAIDAXhDAOBAACCDAWLDAVHDASXAAEaDAUVAAEuAAAWAAAgAAAsDAhBDAgHDAfLDAcXAAEWDAeVAAEyAAAWAABAAAAgAADkDA6DDAvhDAmBAACgDAuLDAtHDAqXAAEaDAsVAAEuAAAWAAAgAAAMDA5BDA4HDA3LDA0ZAABEDA2XAAEYAADUAABAAAAgAAA-AACMAABmDCadDBpFDBojDBBDAAAIDBVBDBEhAACCDBIHDBHLAACiAABADBUZDBTnDBSVDBRpDBQXDBPbAACYAAA0AAAiAADOAADMAADQAABIDBnhDBmLDBZHAACeDBlZDBknDBjVDBiXDBhbDBgpAACYAADOAAA0AAAiAADMAADQAABIAAAsAADkAABmDCZDDCABDB_jDBuhAACgDByHDBxLAADAAABADB-ZDB9nDB8VDB7pDB6XDB5bAACYAAA0AAAiAADOAADMAADQAABIAABmDCYhDCTXDCSLDCFHAACeDCRZDCQnDCPVDCObDCNjDCMpAACYAADOAABmAAA0AADMAADQAABIAAAMDCXHDCWLAACeAAAMAAAiAAA-AACMDDuHDDFFDDEXDCvhDCujDChBAACCDCjDAAACDCtZDCsnDCrVDCqbDCppAACYAADOAAECAAAwAADQAAAyAABmDCzDDCyjAAACAABmDDDBDDCLDDBZDDAnDC_VDC-bDC9jDC8pAACYAADOAABmAAECAAAwAADQAAAyAABAAADkAABQDDtDDDahDDZXDDYnDDLBAAC6DDXZDDWLDDVVDDUbDDTjDDSpAACYAADOAABmAAECAAAwAAAMAAAyAADQAABQDDsBDDrXDDqLDDpZDDonDDnVDDmbDDljDDkpAACYAADOAABmAAECAAAwAADQAAAyAABAAABQAAA-AACMAAAgAADGDE6RDE5lDE4jDEZFDEAdDD7hDD4BAACCDD6ZAAH8AACODD_LDD-XAABeAAA8AABADEOhDENHDEEBAACCDEMZDEHDAAAIDELLDEKVAAEuAAAcAAAsAACOAAAgDEQDAAAIDEYBDEXHDEWLDEVbAAGWAABwAABAAAAgAADkDE3DDEohDEfdDEeVAABaAAAcDEnHDEiBAACgDEmLDElXAAEaAAA8AAAMAAAgDE2BDEvdDEuLDEtVAABaAAAcAABADE1HDE0LDEzZAABEAACOAABAAAAgAAA-AACMAABmAADGDFqdDFpHDFolDFVhDFKFDFJjDFCBAACCDFIZDFFDAAAIDFHLAACeAAAsAACOAABmDFUDDFTZDFQBDFPjAACgAABmDFSLAACeAAAMAACOAACMDFnLDFeBDFdjDFaDAADADFcFAACiAACMAABmDFmFDFlDDFkZDFjjAAAIAABmAACOAADkAAA-AABAAADGAAAQAAAe"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model03343
