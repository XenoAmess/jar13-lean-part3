module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofThreeMixedModel00334MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1728, 1984, 1984, 1536, 1536, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 272, 288, 513, 514, 516, 584, 592, 608, 648, 656, 672, 1025, 1026, 1028, 1096, 1104, 1120, 1160, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 144, 528, 1040], [257], [258], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1560, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨99, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨198, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨165, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨908, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨809, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨842, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49248, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82080, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨49993, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98496, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨82825, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263192, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨344457, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49155, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨215689, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨477321, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨86153, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨345225, ⟨[(4,6), (5,6), (0,8), (4,8), (2,9), (5,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83345, ⟨[(3,6), (5,6), (0,8), (5,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨216209, ⟨[(3,6), (5,6), (0,8), (5,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4170, ⟨[(1,8), (4,8), (1,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1362, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82569, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨83601, ⟨[(4,6), (5,6), (0,8), (5,8), (2,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262474, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196992, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1114496, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨328064, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨395338, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2188681, ⟨[(3,6), (5,6), (4,7), (5,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10322, ⟨[(3,7), (5,7), (1,8), (5,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨81925, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨590208, ⟨[(3,6), (5,6), (2,9), (3,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨524882, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105368, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨92305, ⟨[(3,7), (5,7), (0,8), (5,8), (2,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90257, ⟨[(0,8), (5,8), (2,9), (5,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6291480, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨4210705, ⟨[(0,8), (5,8), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2113545, ⟨[(0,8), (4,8), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7091712, ⟨[(4,6,9), (5,6,9), (4,7,9), (5,7,9), (4,6,10), (5,6,10), (4,7,10), (5,7,10)], [592]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨149536, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨7448, ⟨[(3,6), (5,6), (3,7), (4,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨12312, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨1329, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148000, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨10289, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8241, ⟨[(0,8), (5,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148035, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413763, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨148547, ⟨[(3,6), (5,6), (0,8), (1,8), (1,9), (5,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨148512, ⟨[(3,6), (5,6), (0,9), (5,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨671858, ⟨[(3,6), (5,6), (1,8), (5,8), (0,9), (1,9), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨671761, ⟨[(3,6), (5,6), (0,8), (5,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4198424, ⟨[(4,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨6185, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4137, ⟨[(0,8), (4,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2099241, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162857, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4196401, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260017, ⟨[(0,8), (5,8), (0,9), (2,9), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5505304, ⟨[(3,6), (4,6), (3,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨262441, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5243185, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4259860, ⟨[(2,8), (5,8), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3146025, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162700, ⟨[(2,8), (4,8), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1116230, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1116288, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨197190, ⟨[(3,6), (4,6), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨197248, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨328320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨328262, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4260934, ⟨[(1,8), (2,8), (1,9), (5,9), (2,10), (5,10)], [258]⟩⟩,
  .edge ⟨4260992, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨8274, ⟨[(1,8), (5,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589844, ⟨[(2,8), (5,8), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327692, ⟨[(2,8), (4,8), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨586, ⟨[(1,8), (4,8), (1,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1106, ⟨[(1,8), (5,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162890, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590034, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327882, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4260050, ⟨[(1,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2164806, ⟨[(3,7), (4,7), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨2164864, ⟨[(3,7), (4,7), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1585, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524849, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590150, ⟨[(3,6), (5,6), (1,8), (2,8), (1,9), (3,9), (2,10), (5,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279072, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1428, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10388, ⟨[(3,7), (5,7), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1172, ⟨[(2,8), (5,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786456, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨524692, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8340, ⟨[(2,8), (5,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4236, ⟨[(2,8), (4,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1067141, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨540689, ⟨[(0,8), (5,8), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541216, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨262540, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨652, ⟨[(2,8), (4,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨409609, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨278537, ⟨[(0,8), (4,8), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82022, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1069088, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2117664, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨541728, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨296000, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨279584, ⟨[(4,6), (5,6), (0,9), (5,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨182857, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨55369, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98310, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49737, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1102153, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53321, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨59473, ⟨[(3,7), (5,7), (0,8), (5,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1106257, ⟨[(3,7), (5,7), (0,8), (5,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨57425, ⟨[(0,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨296070, ⟨[(4,6), (5,6), (1,8), (2,8), (2,9), (5,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨458921, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327849, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133673, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨395305, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨426089, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨553, ⟨[(0,8), (4,8), (0,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1083456, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨295017, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130822, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557446, ⟨[(3,6), (5,6), (1,8), (2,8), (2,9), (3,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨425994, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3178506, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨294922, ⟨[(1,8), (4,8), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557376, ⟨[(3,6), (5,6), (1,9), (3,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨1073, ⟨[(0,8), (5,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165923, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨164899, ⟨[(3,6), (5,6), (0,8), (1,8), (0,9), (5,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1083427, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1089571, ⟨[(3,7), (5,7), (0,8), (1,8), (0,9), (5,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨206868, ⟨[(3,7), (5,7), (2,8), (5,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1122324, ⟨[(3,7), (5,7), (2,8), (5,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557347, ⟨[(3,6), (5,6), (0,8), (1,8), (0,9), (3,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨4229155, ⟨[(3,7), (5,7), (0,8), (1,8), (0,9), (3,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨2105385, ⟨[(4,7), (5,7), (0,8), (4,8), (0,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨558115, ⟨[(0,8), (1,8), (0,9), (5,9), (1,10), (5,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295232, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨295488, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1115412, ⟨[(3,6), (5,6), (2,8), (5,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98467, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨328724, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨688146, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5275666, ⟨[(3,7), (5,7), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557074, ⟨[(1,8), (5,8), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164131, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4227090, ⟨[(1,8), (5,8), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2129930, ⟨[(1,8), (4,8), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨657556, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524948, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196901, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1114405, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨2163493, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590117, ⟨[(3,6), (5,6), (0,8), (2,8), (0,9), (3,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨263308, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295116, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98405, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨198693, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1116197, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4261925, ⟨[(3,7), (5,7), (0,8), (2,8), (0,9), (3,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨5243218, ⟨[(3,7), (5,7), (1,8), (5,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197669, ⟨[(3,6), (5,6), (0,8), (2,8), (0,9), (5,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1122341, ⟨[(3,7), (5,7), (0,8), (2,8), (0,9), (5,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨590885, ⟨[(0,8), (2,8), (0,9), (5,9), (2,10), (5,10)], [257]⟩⟩,
  .edge ⟨1082642, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295954, ⟨[(4,6), (5,6), (1,8), (5,8), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263242, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨688241, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5275761, ⟨[(3,7), (5,7), (0,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557169, ⟨[(0,8), (5,8), (0,9), (1,9), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨721073, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (2,9), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590001, ⟨[(0,8), (5,8), (0,9), (2,9), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3178601, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164160, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2130025, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4227185, ⟨[(0,8), (5,8), (0,9), (1,9), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164928, ⟨[(3,6), (5,6), (1,9), (5,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1089600, ⟨[(3,7), (5,7), (1,9), (5,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4229184, ⟨[(3,7), (5,7), (1,9), (3,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨558144, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨4196434, ⟨[(3,7), (5,7), (1,8), (5,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295558, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨295203, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨2130752, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨2130124, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4227284, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557268, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524824, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨197157, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨164882, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨108690, ⟨[(3,7), (5,7), (1,8), (5,8), (2,9), (3,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102538, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106642, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98954, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99474, ⟨[(1,8), (5,8), (2,9), (5,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨108628, ⟨[(3,7), (5,7), (2,8), (5,8), (1,9), (3,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102476, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106580, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98892, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99412, ⟨[(2,8), (5,8), (1,9), (5,9), (1,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2164773, ⟨[(3,7), (4,7), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1118245, ⟨[(3,7), (4,7), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨328229, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨1082122, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557578, ⟨[(4,6), (5,6), (1,8), (4,8), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1083526, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨558214, ⟨[(1,8), (2,8), (2,9), (5,9), (1,10), (5,10)], [258]⟩⟩,
  .edge ⟨2132003, ⟨[(3,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨164387, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1085475, ⟨[(3,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨295459, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1114892, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590348, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨148497, ⟨[(3,6), (5,6), (0,8), (5,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1066257, ⟨[(3,6), (5,6), (0,8), (5,8), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨279569, ⟨[(4,6), (5,6), (0,8), (5,8), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨147845, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278917, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨149637, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2115717, ⟨[(3,7), (4,7), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨148101, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1069189, ⟨[(3,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨279173, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨49349, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨49962, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065283, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨278851, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1067075, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1069123, ⟨[(3,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2115651, ⟨[(3,7), (4,7), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨279107, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨82732, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨93740, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82476, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49318, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨82115, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨4982858, ⟨[(4,6), (5,6), (3,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨409706, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨794698, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨794764, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨409772, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50513, ⟨[(3,6), (5,6), (0,8), (5,8), (1,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50257, ⟨[(0,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83089, ⟨[(0,8), (5,8), (2,9), (5,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨83252, ⟨[(3,6), (5,6), (2,8), (5,8), (0,9), (3,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨462976, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨50482, ⟨[(3,6), (5,6), (1,8), (5,8), (0,9), (3,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3425347, ⟨[(4,6), (5,6), (3,7), (4,7), (0,8), (1,8), (1,9), (5,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨10776, ⟨[(3,7), (5,7), (4,8), (5,8), (3,9), (4,9)], [80, 144, 528, 1040]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8728, ⟨[(4,8), (5,8), (4,9), (5,9)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨49706, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541061, ⟨[(3,6), (5,6), (0,8), (2,8), (2,9), (3,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨541829, ⟨[(0,8), (2,8), (2,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨541763, ⟨[(0,8), (1,8), (1,9), (5,9), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨4196500, ⟨[(3,7), (5,7), (2,8), (5,8), (2,9), (3,9)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5259444, ⟨[(3,7), (5,7), (2,8), (5,8), (0,9), (2,9), (0,10), (3,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨278700, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541193, ⟨[(4,6), (5,6), (0,8), (4,8), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4228618, ⟨[(4,6), (5,6), (1,8), (4,8), (1,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2113642, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210802, ⟨[(1,8), (5,8), (0,9), (1,9), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540786, ⟨[(1,8), (5,8), (0,9), (1,9), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨53290, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨57394, ⟨[(1,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨50226, ⟨[(1,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86060, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨90164, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨82996, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2113708, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4210868, ⟨[(2,8), (5,8), (0,9), (2,9), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540852, ⟨[(2,8), (5,8), (0,9), (2,9), (0,10), (5,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4197144, ⟨[(3,6), (4,6), (3,7), (5,7), (4,8), (5,8)], [80, 144, 528, 1040]⟩⟩,
  .edge ⟨1067040, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278634, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [72, 144, 160, 528, 544, 576, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A-KJAb5BANuLACLdAA8HAAdfAAIDAAAcAAKNAAAOAAUFAANPAAAGAAPhAABAAARTAAD8AATlAADQAACQAAWTAAD8AAahAAZPAAAQAAAEAAclAADQAACSAArFAAghAABAAAiPAAAGAAkTAAD8AAqNAAnDAAACAAplAADQAACQAAAUAA3NAAuDAAACAAwTAAD8AA0PAAzhAAAQAADiAA2lAADQAAF8AA5TAAD8AA7lAADQAAEmABWDAA_fAAAcABBNAAACABHFABEhAABAABGPAAAGAAAUABJVAAEOABRPABMhAAAQABQTABPnAACwAAF4AAGeABVlABUTAAC0AADMAADaABuFABZhAABAABbPAAAGABnNABefAAAOABmTABhVAACuABjnAACwABllAAC0AAEKAAGUABtlABqVAADcABsTAAC0AACeAACmAB8NABxfAAAOAB1PAB0hAAAQAADiAB7TAB4VAACuAB6lAAC0AADwAADMACKPAB_hAAAQACJTACCVAACuACIfACFnAACwACHlAAC0AACcAADiAACeAAAEAIPHAFgfADHDACQNAAACACSTAAD8ACmhACVPAAEqACXFAADiACZVAAEOACbrAAE4ACdlAAEKACftAAE2AChZAAByACjbAABgAClnAAEyAABSAColAAEKADGPAC5XACsrAAB0ACuFAAAGACwtAAB4ACyVAAEOAC0ZAABwAC2bAABeAC4nAAEyAABSAC7VAAEOAC9bAABgAC_tAAE2ADBnAAEyADDZAAByADFrAAE4AABSAACQAEXFAD6hADLPAAAGADNNAAFKADPTAAD8ADfXADSbAABeADUtAAB4ADWVAAEOADYrAAB0ADaZAABwADclAACcADenAACaAABSADhVAAEOADjbAABgADvRADmlAAB-ADotAACCADqnAACaADsZAAByADurAACGAABSADxZAAByADzlAACcAD1rAACGAD3nAACaAD5tAACCAABSAD8PAAAGAD-TAAD8AECNAEBlAAEAAACQAEGRAEFlAAB-AACQAEWlAENXAEKbAABeAEMjAAD4AAA0AEPVAAAYAERbAABgAEVjAEUnAAC8AABCAAA0AAA4AEzNAEaTAAD8AEclAAEAAEerAAFuAEgtAAFwAEinAAFkAEqPAElbAABgAEnVAAEOAEpZAAByAABSAEyhAEtbAABgAEvVAAEOAExZAAByAABSAACQAE1TAAD8AFHhAFGPAE5lAAD0AE7rAAB2AE9tAAB6AE_ZAAByAFBnAAFoAFDVAAEOAFFbAABgAABSAAAEAFfPAFSXAFLbAABeAFRlAFOVAAAYAFQtAAB4AACUAACSAFerAFVbAABGAFdlAFYRAAB-AFaVAAAYAFctAABMAACUAACSAACqAAAEAFiTAAD8AHahAGfFAFmPAAAGAF6XAFpbAABeAFrVAAEOAF3NAFutAAB4AFwrAAB0AFyZAABwAF0lAACcAF2nAACaAABSAF5lAACcAADaAGWNAF9VAAEOAF_bAABgAGLRAGClAAB-AGEtAACCAGGnAACaAGIZAAByAGKrAACGAABSAGNZAAByAGPlAACcAGRrAACGAGTnAACaAGVtAACCAABSAGcRAGZVAABaAGbpAAFAAAD-AGelAACcAAEkAG1PAGyNAGjDAAACAGllAAD0AGnrAAB2AGptAAB6AGrZAAByAGtnAAFoAGvVAAEOAGxbAABgAABSAG0lAAD0AAEmAHJNAG4DAAACAHIlAG7RAAB-AHDXAG-bAABeAHAVAAAYAHCnAAC8AAEEAHFVAAAYAHHnAAC8AAEEAAF8AHZlAHMRAAB-AHUXAHPbAABeAHRVAAAYAHTnAAC8AAEMAHWVAAAYAHYnAAC8AAEMAAEmAH2NAHhPAHeFAAAGAHgDAAACAADiAHjDAAACAH1lAHmRAAB-AHsXAHpbAABeAHrjAAD4AAA0AH0rAHvbAABGAHxVAAAYAHznAAC8AABCAACsAACQAIOPAH5FAAAGAINlAH8RAAB-AIEXAH_bAABeAIBVAAAYAIDjAAD4AAFsAIMDAIHVAAAYAIJbAABgAILnAAC8AAEMAADiAAEmAAAUAKJDAJMfAITNAAACAIpFAIWhAADiAIYPAAAGAIaVAAEOAIeXAIdtAAB4AACWAIkRAIhnAAEcAIjtAAE2AACWAIopAInnAAEyAABCAAA2AIrVAAEOAJBPAIuhAAEqAIwnAAEyAI8XAIztAAB4AI1bAABeAI7TAI4jAAEQAI6lAAG2AACcAAG6AJATAI_lAAG2AACcAAG6AJHhAJGTAJFlAAG2AAFGAADMAJLlAJKTAAG2AADMAACcAJONAAACAJoFAJlhAJSPAAAGAJUVAAEOAJeXAJXbAABeAJbRAJapAAFAAAF0AJdnAACaAAEMAJiRAJhpAAFAAAD-AJknAACaAAEMAJnPAAAGAAAUAJ-PAJ1hAJwRAJtVAABaAJvnAABCAAF4AJyVAAEOAJ0nAAFoAAEMAJ9TAJ4VAACuAJ8lAJ7nAACwAAF4AACcAAGeAKIhAKBVAAEOAKHlAKGTAKFnAACwAAF4AADMAADaAAAUAMFFALAhAKNPAAAGAKpNAKQfAAFKAKSVAAEOAKepAKVbAABgAKXtAACCAKdTAKaRAAFAAKclAAGmAAEKAAIWAKmTAKlrAKiXAAGiAKklAAGmAAEKAAEIAKotAACCAAIWAKrVAAEOAK7fAK2XAKvbAABeAK1TAKytAAB4AK0lAAGmAAFeAACeAK6TAK5lAAGmAAFeAACeAK_lAK-TAAGmAACeAADaALCPAAAGALuNALPfALKRALHVAABaALJtAAFwAACWALMVAAEOALOtAAFwAACWALtTALSVAACuALgRALXXALWtAAB4AACWALfrALelALdpALctAACAAACWAACKAAEKAACsALslALnXALkbAABeALmnAACwAABCALrpALqnAACwAABCAAA2AAA4AAGUAMEfAMDlAMCTALzVAACuAL3XAL2tAAB4AACWAMBrAL-RAL9pAL8tAACAAACWAACKAMAnAACwAABCAACiAACeAACmAAAUANBNAMofAMVPAMKhAAAUAMMVAAEOAMOnAAFkAMQtAAFwAMUTAMTlAAEmAACcAAG6AMbRAMYVAABaAMalAAEkAAFGAMjhAMiTAMfVAACuAMhlAAEmAADKAAAIAMnTAMmlAAEmAAA4AAAIAM2PAM1hAMuTAMtlAACQAAEKAMyRAMxnAABCAAGqAM0nAAFoAAGqAADiANAhAM_TAM6VAACuAM-lAM9nAACwAAGuAADwAADMAADiANlfANkPANPhANKRANHVAABaANJlAAA4AAFeANOTANNlAACQAAAyAAAMANjTANSVAACuANilANXXANWtAAB4AACUANhrANanAACwANgRANfpANetAACAAACUAACIAACyAACGAACcAACeAAAEANtPANshANrlANqTAACQAACeAAEKAADiAAAEAWOdAR_HAQSPAOlFAN0hAABAAOQNAN3fAAHQAN5DAAAEAN7nAADGAN9lAADQAN_TAADMAOBZAADCAODrAABQAOFVAAC6AOLXAOIbAAC4AOKtAABOAABSAONbAADAAOPtAABOAABSAOSlAADQAOUnAADGAOifAOXTAADMAOZrAABQAObVAAC6AOdtAABOAOfZAADCAOhbAADAAABSAOkVAAC6AADaAPRhAOwDAOpNAAHoAOrfAAAcAOtVAAH4AOvlAADQAADaAOyVAAH4AO0TAAAuAO2lAADQAPENAO5fAAAUAO7bAABKAO9nAADGAO_rAABQAPBZAAAiAPDtAABOAABSAPQfAPHbAABKAPJnAADGAPLrAABQAPNZAAAiAPPtAABOAABSAADaAPxDAPmNAPVfAAAcAPXlAADQAPZTAACeAPbVAACgAPdtAABOAPfbAACYAPhZAAAqAPjnAADGAPlrAABQAABSAPofAAAcAPqlAADQAPwTAPtnAADGAPvVAAAAAADaAAEmAQFNAQEfAP1VAAH2AP3TAADkAP5bAADuAP7lAADQAP9tAABOAP_nAADGAQBZAADoAQDrAABQAABSAADiAQHlAADQAQRTAQKnAADGAQQfAQNtAABOAQPVAAAAAACUAADiAACSAReNAQrDAQWfAAAcAQYlAADQAQaTAACeAQqhAQdFAABAAQfVAACgAQhtAABOAQjbAACYAQlZAAAqAQnnAADGAQprAABQAABSAACQARFfAQuVAAH2ARAhAQxFAABAAQzTAADkAQ1bAADuAQ3lAADQAQ5tAABOAQ7nAADGAQ9ZAADoAQ_rAABQAABSARCTAADkARElAADQAACQARRhARIFAABAARKlAADQARQTARNnAADGARPVAAAAAADwAAF8ARTlAADQARdTARWnAADGARcRARZVAAAAARbtAABOAACWAAA4AACQARyfARhDAAAcARlhARkFAABAAAAEARnlAADQARxTARqnAADGARwRARttAABOARvVAAAAAACWAAA4AACQAR-hAR1lAADQAR3FAABAAR9TAR6nAADGAR8VAAAAAADaAAEmAAAUATdDAS2NASDfAAAcASRPASGhAAHoASIFAAAEASKVAACgASMnAADGASQTASPlAAHeAACcAAG6ASbhASUFAABAASWVAACgASaTASZlAAHeAAFGAADMASdVAACgASvlASgRAAHWASiTAAHeASuFASpXASojASnnAABsAABCAAA0AStjASsnAABsAABCAAA0AAAIAS1FAS0RASztAABOAACWAAA4AACcAS4fAAAcATSPATBFAS8hAABAAS-VAAC6ATAnAADGAAF4ATLhATEVAAH4ATIRATHnAABCAAF4ATKnAADGAAEMATRlATOnAADGATQVAAHAAAF4AACcATchATVFAABAATblATYVAAHAATanAADGAAF4AAFIAAAUAUxFAUCPAThhAABAATtNATkfAAHQATmnAADGAToVAAC6ATsTATrlAAHOAAEKAAGqATvnAADGAT9fAT2lATzVAAC6AT1TAAHOAACeAT6XAT5VAAC6AAFeAT8VAAC6AAFeAUBlAUAVAAC6AAF4AAEKAUEhAABAAUiNAUTfAUIVAAH2AUQRAULbAADuAUNnAADGAUPtAABOAACWAUSnAADGAABCAUhlAUgTAUXVAAHAAUZnAADGAUfRAUerAUdtAABOAACWAAE4AABCAAGUAAEKAUwfAUvlAUmVAAHAAUqRAUptAABOAACWAUuTAUtnAADGAABCAAAMAACmAAAUAVpNAVQfAU1VAAH2AVBPAU4hAAAUAU6nAADGAU8bAADuAVATAU_lAAEmAACcAAG6AVFRAVElAAEkAAFGAVLhAVKlAVJTAAEmAAAIAADKAVPlAVOTAAEmAAAIAAA4AVePAVdhAVUVAAH4AVclAVXRAAA4AVZTAACQAVbnAADGAAGqAAEKAADiAVohAVnlAVinAADGAVmTAVlVAAHAAAGuAADMAAEKAADiAWBfAWAPAV1hAVuVAAH4AV0lAVxRAAA4AVzTAACQAAAMAAFeAV_lAV-TAV5VAAHAAV7nAADGAV9tAABOAACUAACeAACcAAAEAWNPAWMhAWLlAWGVAAHAAWIRAAA4AWKTAACQAAAMAAEKAADiAAAEAYUHAW9DAWqNAWZfAWUVAACgAWWTAACeAWYlAAEKAAC0AWbTAACeAWplAWeVAAAYAWkPAWhhAACmAWjnAAC8AADIAWohAWnnAAC8AADIAAAQAAC0AW8fAW5TAW0PAWvFAADMAWxVAAAAAWznAAEyAADYAW2VAAAAAW4nAAEyAADYAW7lAAEKAAC0AAAOAXVFAXKPAXBTAADMAXJlAXEhAACcAXGVAAAYAXInAAC8AADIAAC0AXUhAXRTAXOVAAAAAXQnAACaAADYAXTlAACcAAC0AAAQAXtTAXYVAAAAAXkfAXdNAXclAAEmAADcAXjhAXiPAXhlAACQAADcAAAEAADSAXsNAXrPAXqhAXplAACQAADcAADiAAHmAAAOAYTlAYCNAX1fAXyVAAAYAX0nAAC8AADIAYBPAYAhAX_jAX6RAAA0AX8ZAAH8AX-nAAC8AADIAABcAADiAAHmAYShAYRPAYGRAAA4AYQfAYJVAAAYAYPjAYMZAAH8AYOnAAC8AADIAABcAAAOAAAEAADSAAC0AaQDAYvFAYiPAYffAYaNAAAEAYcVAAC6AYenAAEyAADYAYhNAAAEAAAOAYuhAYrNAYmfAADiAYoVAACgAYqnAACaAADYAYtfAADiAAAOAAAQAZrPAZChAY7fAY0NAAAUAY2VAAGWAY6jAY5nAAEuAADYAABoAZBNAY-VAACgAZAnAACkAADYAAAOAZqTAZfNAZKfAZHVAACgAZJnAABEAADYAZMVAACgAZWXAZVZAZQbAAA-AZUlAZTnAABEAADYAACcAAIkAZeZAZdjAZclAZbnAABEAADYAACcAABUAAIkAZpfAZmVAZlZAZklAAFcAACcAAIkAZonAAEyAADYAAAOAAHkAaPhAaOlAZ5fAZ0NAZxVAACgAZzTAAEmAADMAZ2VAAFcAZ4nAAEyAADYAaNNAaMTAZ9VAACgAaFXAaEZAaBbAAA-AaDnAABEAADYAADCAaLZAaKjAaJnAABEAADYAABUAADCAADMAAAOAAISAAAQAbWFAa7NAaifAabPAaWhAAAUAaYVAAC6AaanAAGGAADYAahhAaeVAAGgAagnAACaAADYAAAQAa6TAavPAaqhAanVAAC6AapjAACOAABoAasVAAC6AaunAAE8AADYAa5hAa4lAazVAAEsAa3ZAa2nAACaAADYAAIeAAEKAAAQAAIGAbVfAbUlAbJPAbChAbBTAACQAACeAbITAbFVAAC6AbHnAAE8AADYAACeAbThAbSTAbNVAAEsAbRZAbQnAACaAADYAAAqAACeAAAQAAI0AAAOAbuNAblfAbgPAbbhAAAUAbfTAbelAAEmAACcAAHkAbklAbjTAAEmAADMAAISAbtPAbshAbrTAbqlAACQAAEKAAIGAADiAAHmAb4fAb3hAb2PAb1lAb0TAACQAACeAAI0AAAEAADSAAAOAsfHAjKDAebFAdONAcHfAcAPAAAEAcChAADiAcElAAEKAcGTAACeAACQAcJPAAAEActhAcMTAACeAcOlAACcAceLAcRdAADSAcTbAACYAcVtAACCAcXVAACgAcZnAACaAcbrAACGAcdZAAAqAABSAcsdAchbAACYAcjtAACCAclVAACgAcnnAACaAcprAACGAcrZAAAqAABSAAC0AcvTAACeAdNlAcyVAAAYAdALAc1dAAI0Ac_tAc4RAAAyAc6XAAF6Ac8ZAAAqAc-nAAC8AABCAACWAdMdAdLtAdERAAAyAdGXAAF6AdIZAAAqAdKnAAC8AABCAACWAAAQAACQAeAfAdzPAdShAADiAdUTAADMAdWVAAC6AdYnAAEyAdmLAdbdAAHmAddtAAE2AdfbAADAAdhlAAEKAdjrAAE4AdlZAADCAABSAdydAdptAAE2AdrbAADAAdtlAAEKAdvrAAE4AdxZAADCAABSAADIAd1hAADiAd9TAd4nAAEyAd6VAAAAAd8tAAE2AACWAd_lAAEKAACQAeQPAeHhAeElAACcAeGTAADMAAEmAeJTAADMAePlAeMVAAAYAeOnAAC8AAF4AAEmAeahAeTlAACcAeZTAeWnAACaAeYVAAAAAADaAAEmAAAUAgpNAeufAeflAAEKAehTAACeAepLAekdAAAOAeoPAenhAAAUAABAAAHOAethAesPAAAUAAAGAAGmAewTAACeAf6LAfRdAe0lAAI0Ae2ZAAAqAfEPAe5hAAAQAe7VAACgAe9tAAIaAe_bAACYAfBnAAIcAfDrAAIYAABSAfQhAfHVAACgAfJtAAIaAfLbAACYAfNnAAIcAfPrAAIYAABSAACQAftPAfshAfVlAACmAfXtAACoAfZbAACYAfjRAfcVAAAsAfenAABCAfgrAACiAfiZAAAqAABSAflrAACiAfnVAACgAfpZAAAqAfrnAACkAABSAABAAf5lAfwVAAAYAf0XAfznAAC8AAIKAf4hAf3nAAC8AAIKAABAAAHOAgYhAgXPAf-lAACmAgWdAgBtAACoAgDbAACYAgNRAgGVAAAsAgInAABCAgKrAACiAgMZAAAqAABSAgPrAACiAgRVAACgAgTZAAAqAgVnAACkAABSAAC0AAAGAgodAgnlAgcRAAAyAgmjAgfXAAA6AglpAgiVAAAYAgknAAC8AAFEAAFAAAE-AAGmAABAAiLfAhqLAhLdAguTAAIGAgwVAAIiAgyZAAIeAg0lAAEKAhAPAg3hAAAQAg5rAAE4Ag7nAAEyAg9tAAE2Ag_bAAIgAABSAhKhAhDrAAE4AhFnAAEyAhHtAAE2AhJbAAIgAABSAACQAhfPAhehAhPTAAGUAhRlAAEKAhTrAAE4AhVtAAE2AhXbAAGSAhZnAAEyAhbVAAGWAhdZAAGQAABSAABAAhhlAAEKAhpTAhknAAEyAhoRAhnVAAAAAAIKAAHEAAHOAiAhAh_PAhuTAAGUAhwlAAEKAh-dAhzrAAE4Ah1tAAE2Ah3bAAGSAh5nAAEyAh7VAAGWAh9ZAAGQAABSAAC0AAAGAiGTAiDnAAEyAiFVAAAAAAFYAiKjAiJlAAEGAAGmAAGKAixLAiadAiTTAiQVAAAAAiSnAADIAAF4AiZlAiWVAAAYAiYnAAC8AAF4AAEmAiwPAivhAikRAiflAAA4AijTAiiVAAAAAADaAAEmAioTAinlAACQAAEkAiulAirVAAAYAitnAAC8AAEMAAEkAABAAAHQAjJhAjIdAjHPAi8RAi3lAAA4Ai7TAi6VAAAAAADaAAEmAjATAi_lAACQAAEkAjGlAjDVAAAYAjFnAAC8AAEMAAEkAAAGAAAOAAFKAogFAk1PAjehAjPTAADMAjRlAACcAjZLAjUdAAAQAjYNAjXfAAAUAAAcAAHeAjdfAjcNAAAUAAACAAG2AjgTAADMAkYLAj_dAjklAAISAjmtAAIsAjoVAAC6Aj0NAjrfAAAOAjtZAADCAjvbAADAAjxnAAIuAjzrAAIqAABSAj-fAj3ZAADCAj5bAADAAj7nAAIuAj9rAAIqAABSAADaAkRNAkQfAkDlAAFIAkFbAADAAkHtAAGEAkJnAAGGAkLVAAC6AkNZAADCAkPrAAGCAABSAAAcAkXlAkUVAAAYAkWnAAC8AAIMAAHeAksfAkrNAkclAAFIAkqdAkfbAADAAkhtAAGEAkjnAAGGAklVAAC6AknZAADCAkprAAGCAABSAAC0AAACAk0dAkzlAkwVAAAYAkynAAC8AAEiAAG2AAAcAmZhAl2LAlZdAk6TAAHkAk8VAAIoAk-ZAAIkAlAbAAImAlMNAlDfAAAOAlFlAACcAlHrAACGAlJnAACaAlLtAACCAABSAlWfAlPlAACcAlRrAACGAlTnAACaAlVtAACCAABSAlYlAACcAADaAltNAlsfAldbAAGcAlfVAAGgAlhTAAGeAljtAACCAlllAACcAlnnAACaAlpZAAGaAlrrAACGAABSAAAcAlvlAACcAl1TAlynAACaAl0VAAAAAAIMAAHeAmOfAmNNAl6TAAGeAl8VAAGgAmKdAl_bAAGcAmBtAACCAmDlAACcAmFnAACaAmHZAAGaAmJrAACGAABSAmMlAACcAAC0AAACAmYNAmVTAmSnAACaAmUVAAAAAAEiAmXlAACcAAG2AAACAnxfAnENAm3lAmeVAAAYAmgRAAEkAmiTAAEmAm2pAmtLAmmXAAD-AmsrAmpbAABGAmrtAABMAACWAACsAm1dAm0tAmxXAAD-AmzrAABMAACsAACWAAAQAAA2AnDTAnCRAm_XAm8VAAAAAm-tAAF2AACWAnBrAAGAAACsAAA4AACQAnwdAnZTAnYLAnJVAAAAAnLnAADIAnXRAnQXAnPtAAIwAACWAnWrAnTZAADWAnVtAABMAACWAACsAABCAAACAnvlAnuLAndVAAAYAnnpAngZAADUAniXAAIyAnmrAnltAABMAACWAACsAntRAnsXAnrjAABUAACOAACKAAA2AAACAACQAAHoAofLAoeNAoHTAoGdAn3VAAAAAn5nAADIAoFRAn-XAn9tAAIwAACWAoErAoBZAADWAoDtAABMAACWAACsAABCAAAcAodlAocdAoLVAAAYAoVpAoOZAADUAoQXAAIyAoUrAoTtAABMAACWAACsAobRAoaXAoZjAABUAACOAACKAAA2AAAcAACQAAAUAAEqAqyLApvdApITAolVAAAAAo9fAooNAAAOAoshAorPAAAQAAAEAo0XAovnAADIAoztAoyRAAIwAACyAACUAo8PAo3nAADIAo7rAo6tAABMAACUAACqAAAEApFNApCPApBhAAAQAADiApEnAADIAAGuApHnAADIAAF4ApYNApLfAAAOApPPApOhAAAQAADiApXlApSVAAAYApWhApVnAAC8AAGuAADiAAF8ApchApbPAAAQAAAEApufAptPApiVAphlAAAYAACSApstAplZAABuAppXApojAABUAACMAprrAABMAACqAACUAAAEAADiAqRNAqQfAp1PAp0hAAAUAABAAqJRAqGTAqBXAp6VAAAAAp8tAAF2Ap-bAAICAqAnAAEMAAIKAqDlAAEkAqFrAAGAAAHIAqIlAAEkAAHOAqPlAqMVAAAYAqOnAAC8AAIIAAHEAAAcAqxPAqwhAqnlAqWRAAA4AqYTAACQAqmfAqbVAAAYAqljAqeZAAH8AqkpAqhXAACKAqjnAAC8AAIMAAHUAABiAAAcAqvTAquRAqrVAAAAAqtjAAA0AABmAAHWAAHeAABAAAAEArihAq5fAq4NAq3PAAAUAAAGAAACArhPArgNArLTArIXArDRArAVAAAAArCnAABCAAEiArFVAAAAArHnAAGIAAEcArKjAACOAAEQArfdArQRArPlAAA4AAG2ArelArdjArYXArVZAAH8ArXnAAC8AAEcAraZAAH8ArcnAAC8AAEcAAE0AAF-AAAcAAACAAAGAsefAsdNAsETArzRArsXArpVAAAAArrnAAEMAAFYAruVAAAAArydArxnAAEMAAFYAABAAsDPAr2VAAAAAr8XAr5bAAICAr7nAAGIAAFEAsCpAsBjAsAnAAGIAAFEAAE-AAFAAAAGAscdAsJRAsIlAAEkAAGmAsbPAsajAsZpAsOVAAFyAsYnAsRXAAD-AsXrAsUbAABGAsWtAABMAAFQAAFCAAFEAAFAAAE-AAAGAABAAAACAADiA0fLAwUdAurDAtiFAsvPAsmhAAAQAsofAAHmAsqNAAAEAssVAAC6AsunAAIuAAF4As5hAsyNAADSAs0fAADiAs2VAAIoAs4nAACaAAF4AtRNAs8fAAAOAs-VAACgAtKTAtBnAABEAtFXAtEtAAF6AACWAtJRAtItAAIaAACWAABCAtOXAtNtAAF6AACWAtQtAAIaAACWAthfAtUVAAIiAtajAtXnAAEuAtZtAAE2AACWAtgTAtfRAtetAAE2AACWAAA0AACOAAAUAt8fAtlNAAAOAtnVAAIiAtxPAtqhAAAQAtsnAAEyAtwTAtvlAAC0AACcAAG6At3hAt2TAt1lAAC0AAFGAADMAt7TAt6lAAC0AACcAADMAueNAuTPAuAhAAAQAuCnAAIcAuEVAACgAuSTAuPXAuItAAF6AuKbAAA-AuMjAABUAuOlAAC0AACcAuRlAAC0AACcAAG6AudTAuWnAABEAuYlAAC0AuchAubVAACgAAFGAACcAADMAumPAuhhAAAQAulTAuklAAC0AACcAAGeAuqlAupTAAC0AADMAAFIAv5FAvKPAuvhAAAQAu7NAuyfAAAOAu0nAAIuAu2VAAC6Au6TAu5lAAC0AAEKAAGqAvFfAu-nAAIuAvAVAAC6AvElAvDTAAC0AACeAAFeAvJlAvITAAC0AACeAAEKAvqhAvNVAAIoAvfNAvQfAAAOAvUTAvTlAAC0AAEKAvapAvXbAAEaAvZnAACaAAGqAverAvdnAACaAAGqAAEIAvlfAvkTAvjlAAC0AAFeAACeAvplAvoTAAC0AACeAADaAvyNAvtfAAAOAvxTAvwlAAC0AAEKAAGUAv4fAv3lAv2TAAC0AACeAACmAAAUAwFNAv8fAAAOAwAPAv_hAAAQAADiAwETAwDlAAC0AAEKAADMAwPfAwOPAwJhAAAQAwNTAwMlAAC0AACcAACeAAAEAwTlAwSTAAC0AACeAAEKAzODAx_FAw8PAwlfAwaNAAAEAwchAADiAwenAAEyAwgVAAC6AwklAwjTAAF8AAIUAADQAwnNAAAEAwzRAwuhAwrVAAC2AwtnAABCAAF4AwwVAAC2AwynAAC-AAF4Aw7TAw6lAw3hAACQAw5nAAE8AAEMAADQAAASAxWhAxLNAxAfAADiAxCVAACgAxEnAACaAxGbAACYAxKTAxJlAACSAADQAAIUAxNfAADiAxVlAxUTAxRVAAEsAxTnAACaAAF4AADkAADQAx0NAxzlAxgfAxbVAACgAxdRAAEkAxfTAAEmAAAWAxyTAxvRAxkVAAAsAxoXAxntAAF6AACWAxurAxtpAxstAAFSAACWAACKAABQAxxnAABEAABCAAAuAADQAx-fAx9lAx8TAx5VAAFcAx7tAAE2AACWAAAuAADQAAAUAyrPAyqhAyPfAyENAAAUAyOlAyHVAAFcAyJRAAA4AyLTAACQAyNnAAEyAAIUAADQAyhNAyglAyTRAAA4AyVTAACQAydXAyYtAACoAyabAAA-AycnAACkAAIUAyfnAACkAAIUAADQAylRAyklAAA4AADQAypTAyolAACQAADQAAASAABAAzNhAzCNAzBlAy0fAyxVAACgAyznAAEyAAIKAzATAy7XAy4VAACgAy6nAABEAAIKAy9VAACgAy_nAABEAAIKAADMAADQAzMfAzLlAzGnAAEyAzKTAzJVAAFcAAIKAADMAADQAAHQAABAAz6NAz5fAzgPAzdFAzUhAAAUAzWnAAGGAzclAzZVAAC6AzbTAAEmAAIUAADQAzfhAAAUAABAAz0hAzvFAzulAzlVAADaAznbAAGcAzpRAAEkAzrTAAEmAztnAACaAAIUAADQAzzlAzyTAAEmAADMAADQAz4lAz3TAAEmAAAuAADQAAAcA0efA0RPA0QlA0HhA0EFA0BRAAA4A0DTAACQAAAMA0GTAACQAACeA0PFA0OTA0LVAAC6A0NnAAE8AAIMAACeAABAAADQA0dhA0cFA0blA0aTA0XVAAEsA0ZnAACaAAIMAACeAADQAAAEAAHoAAAcA6lDA30FA19PA1IfA0lNAAAEA0nhAADiA0pVAAC6A1FdA0snAAEyA06XA0vbAAC4A0xtAAE2A05TA04rA01RAAECA03lAAF8AAB-AAEgAAD8A1ETA1DrA1CZA0_lAAF8A1BRAAECAAB-AABwAAB0AAD8A1HnAAEyAADYA1KNAAAEA18dA1lRA1ShA1PVAAC2A1RlAAA4AADaA1cXA1VVAAC2A1XbAAC4A1blA1anAAC-AAF4AADaA1eVAAC2A1klA1jrA1inAAC-AAF4AAB0AADaA17lA1yXA1rhA1qTAACQAAAKA1xTA1ubAAC4A1wnAAE8AAEMAAAKA16TA11hAACQA15rA14nAAE8AAEMAAB0AAAKAAB-AAAOA2xhA2kNA2BfAADiA2jTA2QXA2FVAACgA2HbAAA-A2NdA2KnAABEA2MrAACqAAEgA2PlAACSAADQA2SVAACgA2gdA2VnAABEA2fZA2YbAACYA2erA2blAACSA2djAACMAAD4AAB0AABwA2ilAACSAADQAAD8A2mfAADiA2wdA2vlA2urA2rVAAEsA2tnAACaAAF4AAFuAAEAAAAOA3zdA3mNA3XRA2-fA23VAAAsA27XA26tAAE2AACWA29lAAEkAAD0A3IXA3HTA3CVAAAsA3EbAAA-A3GtAAF6AACWAAD8A3WrA3VTA3MVAAAsA3UZA3TlA3SpA3RtAAFSAACWAACKAAD0AABwAAD8AAB0A3llA3efA3bVAACgA3dTAAEmAAAKA3kTA3jrA3inAABEAABCAAB2AAAKAAA4A3yfA3xlA3wrA3vTA3sVAAFcA3utAAE2AACWAAD8AAB2AAD0AAAUAAAQA5ChA5BPA4WfA35NAAAUA4RdA4MRA39jAAA0A4JXA4ApAAA2A4CbAAGOA4EVAAGWA4GnAABCA4IrAACsAAEgA4LlAAA4AAD4A4QTA4PlAACQAAB-AAAKA4VlA4UTAACQAAD8AADQA44NA43TA4uXA4rRA4cVAAAsA4elAAA4A4qdA4hnAABCA4jbAAA-A4lpAAA2A4njAAA0A4prAACsAAEgAADQA4tlAACQAAB-A4wlAACQA42dA41RA40jAAA0AAD4AAB-AADQAAD8A5AdA4_lA48RAAA4A4-TAACQAAAKAAEAAAAOAAAGA6kPA6jdA6GNA5nRA5QfA5JVAAAsA5NXA5MnAAEMAAFYA5PjAAFsAAFMA5aXA5ZTA5UVAAAsA5WbAAA-A5YnAABEAAFYAAD8A5mTA5lrA5eVAAAsA5kZA5jjA5inAABEAAFYAAFMAABwAAB0AAD8A6FTA52XA5vfA5sVAACgA5unAABEAAFEA5xbAAA-A51pA50nAABEAAFEAAFAA6ErA6DjA5-fA57VAACgA59nAABEAAFEA6CpA6BnAABEAAFEAAFAAAE-AAB0AAAKA6ifA6hTA6WXA6LnAAEyA6VRA6UVA6PpAAFaA6TZA6SlAAFcAACcAAByAAFYAAFEA6grA6fjA6epA6bnAAEuA6dVAAGMAAFYAAFOAAFMAAB0AAD8AAFKAABAAAAGA8XfA8WNA8LFA7ePA6rhAAAUA7HXA6unAAGGA7CdA6xbAAC4A6ztAAF2A69RA62VAAC2A68TA65lAAEkA67rAAGAAAEgAAD8A7BTA7AlAAEmAAB-AAAKA7GTA7FVAAC6AADYAADIA7ZdA7URA7LnAAC-A7NVAAC2A7TTA7QlAAEkA7SrAAGAAAB0AAD8A7YTA7XlAAEmAAB-AAAKA7dTA7clAAEmAADQAAD8A8ChA7hVAAGgA79dA7kbAAGcA70RA7vXA7uTA7plAAEkA7rnAACaA7trAAGAAAEgAAD8A7zTA7yrAAGAAAB0AAD8A78TA75XA74lAAEmAAB-A77lAAEmAAB-AAAKA8BlA8ATAAEmAAD8AADQA8KdA8JlA8GRAAEkA8ITAAEmAAAKAAD0AAAQA8PhA8OPAAAUAAAGA8VPA8UTA8TlAAEmAACcAAD8AAAGAAACA-JNA90FA9zdA9SPA81XA8qRA8jhA8gnAABCA8iVAAC2AAEiA8pTA8mVAAC2A8onAAC-AAEiAAD8A80TA8zlA8uhAACQA8wbAAC4A8ynAAE8AAEcAAB-AAAKA9FRA86hA85jAAA0AAEQA9ErA9DTA8-VAAC2A9CjA9BnAAC-AAEiAAEQAAD8AAB0A9RTA9QlA9PrA9KhAACQA9OZA9NnAAE8AAEcAABwAAB0AAB-AAAKA9yhA9xTA9kXA9jlA9cpA9ZVAAEsA9bnAACaAAEiA9irA9fVAAEsA9hnAACaAAEiAAEIAAEKA9wrA9vlA9upA9pVAAEsA9tjA9snAACaAAEiAAEQAAEUAAEKAAB0AAD8AAEqAAAcA-IdA-HhA-GPA-BRA9-XA99TA98lAAA4AAEKAAD8A-AjAAA0AAEQA-FTA-ElAACQAAB-AAAKAAAGAADiAAAcAAACBgcBBP3HBH4LBBzDBACfA-RNAAACA-nFA-UdAAAcA-WhAADiA-YPAAAGA-eRA-bTAAAKA-dlAAB-AACQA-iXA-hjAAEQAAA0A-kTAAD8A-mlAAEKAAA4A-pdAAAcA_LPA-shAAEqA-uTAAD8A-8XA-xrAAB0A-zlAAEKA-1pAAEUA-7VA-4jAAEQA-6nAAEiAACaAAEsA--lAAEKA_GpA_BrAAEIA_FVA_EnAAEiAACaAAEsA_KVA_JnAAEiAACaAAEsA_pXA_aRA_PTAAAKA_RlAAB-A_TrAAB0A_ZhA_WZAABwA_YnAAEcAAE8AACQA_mhA_drAAB0A_fTAAD8A_lVA_ijAAEQA_knAAEiAAC-AAC2A_ojAAEQAAA0A_1RA_sTAAAKA_ulAAB-A_0hA_zbA_ynAAEcAAE8AAC4AACQA_9hA_4TAAD8A_8VA_7nAAEiAAC-AAC2BABnBAAVAAEiAAC2AABCBAENAAACBAQFBANhBAIPAAAGBAKTAAD8BAMlAACcAAEmBAPPAAAGAAAUBA-PBAbhBAUdAAAQBAWlAAD0BAaRBAZTAAAKAAEmAAEkBA9VBAidBAflAADQBAhTAAD8AAEmBA8bBAtRBAmTAAAKBAqXBAplAAB-AAEmBAslAAB-AAEmBAzXBAwTAAD8BAyrAAB0AAGABA1TAAD8BA7lBA6nBA5rAAEgAAGAAACaAAEkAAGcAAGgBByhBBXXBBGdBBDTAAD8BBFlAADQAAEmBBMRBBJTAAAKBBLlAAB-AAEmBBWnBBVVBBQTAAD8BBUlBBTrAAB0AAGAAAEkAAC2AAC-BBxnBBedBBbTAADIBBdVAADYAAC6BBwbBBvtBBmRBBjTAAAKBBllAAB-AAEmBBuVBBpTAAD8BBtlBBsrAAEgAAGAAAEkAAC2AAF2AAC4AAGGAAAUBElFBDYhBB3PAAAGBB5dAABABCXNBB8fAAFKBB-TAAD8BCKXBCBrAAB0BCDjAAFMBCFpAAFOBCJnBCIVAAFYAAGMAAEuBCWnBCNRAAFEBCPVAAFYBCVpBCSZAAByBCUlAACcAAFcAAFaAAEyBC3RBCaTAAAKBCqXBCdrAAB0BCfjAAE-BClfBCipAAFABCknAAFEAABEBCpVBConAAFEAABEAACgBCyfBCxbBCupAAFABCwnAAFEAABEAAA-BC2VBC1nAAFEAABEAACgBDPfBDGXBC7TAAD8BC9rAAB0BDFVBDAZAABwBDCjAAFMBDEnAAFYAABEAAAsBDITAAD8BDOVBDNbBDMnAAFYAABEAAA-AAAsBDXVBDUXBDTjAAFMAAFsBDWnAAFYAAEMAAAsBDaPAAAGBEGfBDlNBDedAAAOBDglAAEABDkRBDjTAAAKAACQAAA4BDnTAAD8BDxXBDwlBDrdAADQBDtRAAB-BDvjAAD4AAA0AACQBD1RBD0lAAB-AACQBEFVBEElBD5dAADQBEDnBECbBEBpBEAjBD_rAAEgAACsAAA0AAA2AAA-AABCAAA4AAAsBEkNBENdBEKlAADQBEMTAAD8AACQBETRBEQTAAAKBESlAAB-AACQBEjjBEYXBEXlAAD4AAA4BEipBEhbBEgVBEfnBEerAAEgAACsAABCAAGWAAGOAAA2AAA0AAAUBGdPBFqhBEpdAAAQBE3NBEsfAAAUBEulAAD0BEwrAAB2BEyTAAD8BE2VBE1tAACWAAE2AAFcBFHRBE6lAAA4BFCfBE9TAAAKBE_rAAB2BFBnAABCAABEBFGVBFFTAAAKAAEmAACgBFhfBFYXBFLrAAB0BFNTAAD8BFXVBFQZAABwBFSlAAD0BFUpAACKBFWtAACWAAFSAAAsBFaTAAD8BFgVBFfbBFetAACWAAF6AAA-AAAsBFpVBFmXBFllAAD0AAEkBFotAACWAAE2AAAsBF4NBF3fBFudAAAOBFwlAAEABFyrAAFuBF2VBF1nAAF4AACaAAEsAADiBGcfBF7TAAD8BGPXBGOVBGBdBGAlAADQAACSBGNnBGEZAABwBGMbBGHrAAB0BGLlBGKjAAD4AACMAACSAACYAABEAACgBGbVBGabBGVdBGUlAADQAACSBGZnBGYrAAEgAACqAABEAAA-AACgAADiBHTfBHSNBGhdAAAOBG5RBGklAAB-BGuXBGnTAAAKBGthBGqrAAB0BGsnAAEMAAE8AACQBG2hBGxTAAAKBG1bBG0nAAEMAAE8AAC4BG4TAAAKAACQBHNhBHEXBHDVBG-lAADaBHArAAB0BHCnAAF4AAC-AAC2BHMVBHLbBHIlAADaBHKnAAF4AAC-AAC4AAC2BHRVBHQlAADaAAA4AAC2AAAEBH3NBH2hBH1VBHadBHZnAADYAAEyBH0nBHnXBHeTAAD8BHgrAAB0BHiZAABwBHmlBHlRAAB-AAECAAF8BHzbBHytBHrTAAD8BHtrAAEgBHxRBHwlAAB-AAF8AAECAAE2AAC4AAEyAAC6AADiAAAEBMEdBJLDBIgNBH9fAAAcBILPBIAhAAHoBICFAAAEBIElAADQBIGTAACeBIKVBIJnAAIMAACaAAEsBINlAADQBIXhBIQFAABABISTAACeBIWVBIVnAAIMAAE8AAC6BIbFBIaTAACeAACQBIfRBIeTAAAMAACQAAA4BIifAAAcBI8PBIphBImlAADQBIoTAAAuAAEmBIvFBIslAADQBIuTAADMAAEmBIxlAADQBI7VBI6bBI5RBI4TBI3nAAIUAACaAAEmAAEkAAGcAADaBJAFBI_hAABAAAAUBJKhBJJnBJElAADQBJIVBJHTAAIUAAEmAAC6AAGGAAAUBKbFBJwPBJPhAABABJbNBJSfAAHQBJUlAADQBJanBJXTAADMBJZVAAIKAAFcAAEyBJdlAADQBJrfBJgTAADMBJmXBJlVBJknAAIKAABEAACgBJqVBJpnAAIKAABEAACgBJvVBJunAAIKAAEyAACgBJyhAABABKOfBJ9NBJ6RBJ3TAAASBJ5lAADQAACQBJ8lAADQAAA4BJ_lAADQBKNRBKMTBKFXBKEnAAIUAACkBKLtBKKbBKJnAAIUAACkAAA-AACoAACQAAA4BKaNBKRlAADQBKZVBKYRBKXTBKWnAAIUAAEyAACQAAA4AAFcAAAUBLfPBLGhBKpNBKgfAAAUBKilAADQBKkTAAAuBKoVBKntAACWAAE2AAFcBKrlAADQBK_fBKuTAAAuBKyRBKxnAABCAABEBK-VBK7XBK2rAABQBK4pAACKBK6tAACWAAFSBK9tAACWAAF6AAAsBLFVBLERBLDTAAAWAAEmAAEkAACgBLSNBLRfBLKlAADQBLMTAADkBLQVBLPnAAF4AACaAAEsAADiBLefBLdVBLcnBLbbBLYTAAIUBLalAADQAACSAACYAACaAACgAADiBL3fBL2NBLrRBLkTAAASBLmlAADQBLqhBLpnAAEMAAE8AACQBLxhBLwVBLvnAAF4AAC-AAC2BL1VBL0nAAF4AABCAAC2AAAEBMDNBMChBMBnBMAVBL9lAADQBL_TAAIUAAF8AAC6AAEyAADiAAAEBNuDBMhFBMWNBMNfBMKlAAEKBMMTAACeAAC0BMPPAAAEBMVhBMSTAACeBMUlAACcAAC0AAAQBMgfBMdPBMaTAADMBMclAAEKAAC0BMfhAADiAAAQAAAOBNRPBMyhBMrNBMmfAAAUBMolAACmBMqTAACeAAC0BMxfBMuTAAGUBMwlAAEKAAC0AAAOBNQVBM_NBM6fBM3lAADaBM5TAACeAAC0BM8TAACeBM-lAAFeAAC0BNPfBNMTBNHpBNErAAEIBNGnAAGqAACaBNLbBNKnAAGqAACaAAEaBNOlAAEKAAC0AAAOAAIoBNthBNiNBNZfBNWlAAEKBNYTAACeAAC0BNhnBNgVBNdlAAFeBNfTAACeAAC0AAC6AAIuBNsfBNrnBNqVBNnTAAGqBNplAAEKAAC0AAC6AAIuAAAOAAAQBO4FBOffBN-NBN3PBN0lAAFIBN2TAADMAAC0BN9hBN6TAAGeBN8lAACcAAC0AAAQBOKPBOBTAADMBOJnBOIlBOFhAACcBOHVAAFGAACgAAC0AABEBOehBOdnBOcVBOPTAAG6BOTXBOSlAACcAAC0BObtBOabBOZjBOYlAACcAAC0AABUAAA-AAF6AACgAAIcAAAQBO3NBO2VBOtPBOohBOlTAADMBOnlAACcAAC0BOqTAADMBOslAAFGAAC0BO1hBO0nBOxTAAG6BOzlAACcAAC0AAEyAAAQAAIiAAAOBPsPBPjhBPMNBO9fAAAUBPLVBPGjBPBTAACOBPDRAAA0BPFtAACWAAE2BPKnBPJtAACWAAE2AAEuAAIiBPifBPhVBPWTBPTXBPStAACWAAIaBPVtAACWAAF6BPgnBPdXBPaRAABCBPctAACWAAIaBPftAACWAAF6AABEAACgAAAOBPrNBPqfBPpVBPonAAF4AACaAAIoAADiAADSBP2hBP1fBP0NBPzVBPynAAF4AAIuAAC6AAAEAAHmAAAQBZNDBT4FBRnLBQ4hBP9fAADiBP_NAAACBQZTBQCdAABABQWRBQFPAAAGBQHjAAE-BQJpAAFABQVVBQMnAAFEBQUXBQPrAAFCBQTbBQStAAFQAABMAABGAAD-AAFyBQYlAAGmAAEkBQrRBQcPAAAGBQqVBQlXBQgpAAFABQijAAE-BQknAAFEAAGIBQpbBQonAAFEAAGIAAICAAAABQzXBQyVBQvdAABABQxnAAFYAAEMAAAABQ3VBQ2nAAFYAAEMAAAABRifBQ7PAAAGBQ9NAAACBRTTBRAdAAAcBRQRBRDlAAF-BRFjAAE0BRLXBRKZBRJnAAEcAAC8AAH8BRPZBROnAAEcAAC8AAH8BRSlAAG2AAA4BRXXBRWjAAEQAACOBRdRBRcVBRbnAAEcAAGIAAAABRhVBRgnAAEiAABCAAAABRkNAAACBRmPAAAGAAAUBSrdBSKNBRrPAAAEBRthAABABR3lBRwTAAHeBRyRAAHWBR2VBR1jAABmAAA0AAAABSJRBSITBR7fAAAcBSHVBR-jAABiBSGZBSBpAAHUBSFXBSEnAAIMAAC8AACKAAH8AAAYAACQAAA4BSMfAAAcBSoPBSVRBSQlAAHEBSUVBSTnAAIIAAC8AAAYBSZTBSYlAAHOAAEkBSfXBSelBSdrAAHIAAGAAAEkBSnVBSmtBSlbBSknAAIKAAEMAAICAAF2AAAABSqhAABAAAAUBTTTBTENBTBhBSwfAADiBSyPAAAEBS-VBS1tAACUBS9ZBS6XBS5rAACqAABMBS8jAACMAABUAABuBTAlAACSAAAYBTDPAAAEAAAQBTSfBTPPBTIlAAF8BTOVBTLhAADiBTNnAAGuAAC8AAAYBTRhAADiAAAQAAAOBT3VBTgfBTZNBTYnAAF4AADIBTdPBTcnAAGuAADIBTfhAADiAAAQBT2NBTzhBTsXBTlPAAAEBTrnBTorAACqBTqtAACUAABMAADIBTynBTvtAACUBTxRAACyAAIwAADIBT1PAAAEAAAQAAAOAAAABXkPBWBhBUqfBT9LAAEqBT_NAAAUBUXTBUClAACQBUEdAAAcBUWVBUNpBUIRAAA2BUKXAACKBUMjAACOAABUBUVZBUUXBURrAACsBUTtAACWAABMAAIyAADUAAAYBUZdAAAcBUpVBUonBUdRAABCBUlXBUgrAACsBUkZBUjtAACWAABMAADWBUntAACWAAIwAADIAAAABVYNBUtdAAHoBVFTBUwlAACQBUyLAAACBVEVBU7pBU2RAAA2BU4XAACKBU6jAACOAABUBVDZBVCXBU_rAACsBVBtAACWAABMAAIyAADUAAAYBVHLAAACBVXVBVWnBVLRAABCBVTXBVOrAACsBVSZBVRtAACWAABMAADWBVVtAACWAAIwAADIAAAABVmlBVbTAACQBVdRAAA4BVhXBVgrAACsAAGABVlVBVktAACWAAF2AAAABWAVBV_RBV-TBVrpAAA2BV1LBVudAAAQBVwtAACWBV0XBVzrAACsAABMAAD-BV9XBV4rAACsBV8bBV7tAACWAABMAABGAAD-AAEmAAEkAAAYBWlLBWOfBWFNAAACBWJTBWIlAAG2AACcBWNnBWMVAAEiAAAAAACaBWQNAAACBWkTBWjVBWWdBWVlAAC0AACcBWibBWhtBWglBWfnBWeZBWdrAABSAACGAAGaAACaAACcAACCAAGcAAGgAAGeBXDdBWwNBWvlBWqTAAHeBWunBWtVAAIMAAAAAACaAACcBWyfAAAcBXCbBXBVBXATBW_tBW-lBW9nBW8ZBW7rAABSAACGAAGaAACaAACcAACCAAGeAAGgAAGcBXjTBXiVBXhZBXgbBXVNBXMfBXLlAADaAACcBXUlBXTrBXSnBXRtAABSAACCAACaAACGAACcBXffBXelBXdrBXcnBXbtAABSAACCAACaAACGAACcAAAOAAImAAIkAAIoAAHkBY8hBY7TBYELBXxfBXqdAAAcBXslAAG2BXwVBXvnAAEiAAC8AAAYBXzNAAACBYDlBX2dAAC0BYCbBYBtBYAnBX_VBX-ZBX9rAABSAAGCAADCAAC6AAGGAAGEAADAAAFIBYedBYNNBYIlAAHeBYMVBYLnAAIMAAC8AAAYBYPfAAAcBYdlBYcbBYbtBYanBYZVBYYZBYXrAABSAAGCAADCAAC6AAGGAAGEAADAAAFIBY6lBY5tBY4VBYtNBYkfAADaBYsZBYrbBYqnBYprAABSAAIqAAIuAADAAADCBY3fBY2ZBY1bBY0nBYzrAABSAAIqAAIuAADAAADCAAAOAAC6AAIsAAISAADMBZMTBZLlBZELBZBfAAG2BZDNAAACAAAUBZKdBZHNAAHeBZJfAAAcAAAUAAAQAACcAADMBd9FBbwNBaPfBZqLBZThAAFKBZVdAAAOBZXPAAAGBZjRBZgTBZblAAEkBZfVBZenAAEMAAC8AAAYBZilAAEkAACQBZplBZmTAAEmBZoVAADaAAAAAAA4BaCdBZtPAAHQBZvhAABABZ7RBZ4TBZzlAAEkBZ3VBZ2nAAEMAAC8AAAYBZ6lAAEkAACQBaBlBZ-TAAEmBaAVAADaAAAAAAA4BaKTBaFlAAEmBaJVBaInAAF4AAC8AAAYBaOVBaNnAAF4AADIAAAABaxLBachBaXTBaUjAAGKBaWlAAGmAAEGBabnBaaVAAFYAAAAAAEyBaePAAAGBawTBavlBaidAAC0BaurBattBasbBarnBaqVBapZAABSAAGQAAGWAAEyAAGSAAE2AAE4AAEKAAGUBbRdBa-PBa9lBa2TAAHOBa8nBa5RAAHEBa7VAAIKAAAAAAEyAAEKBbAhAABABbQTBbPlBbOrBbNtBbMbBbLnBbKVBbJZAABSAAGQAAGWAAEyAAGSAAE2AAE4AAEKAAGUBbvTBbuVBbtZBbslBbhPBbYhAACQBbgrBbfnBbetBbdbAABSAAIgAAE2AAEyAAE4BbrhBbqrBbpnBbotBbnbAABSAAIgAAE2AAEyAAE4AAAQAAEKAAIeAAIiAAIGBdsfBdrTBciLBcFhBb2dAABABb4lAAGmBcERBb7jAAE-BcDXBb-pAAFABcCVBcBnAAFEAAC8AAAYAAA6AAAyBcHPAAAGBchlBcKdAAC0BcgtBcfbBcWRBcVrBcUVBcTZBcSnAABSAACkAAAqAACgAACiBceVBcdnBccrBcbZAABSAAAqAACiAABCAAAsAACYAACoAACmBdMdBcxPBcmlAAHOBcwVBctXBcqhAABABcsnAAIKAAC8BcvnAAIKAAC8AAAYBczhAABABdLlBdKtBdJbBdARBc_rBc-VBc9ZBc8nAABSAACkAAAqAACgAACiBdIVBdHnBdGrBdFZAABSAAAqAACiAABCAAAsAACYAACoAACmBdqlBdpZBdcPBdRhAACQBdbVBdatBdZbBdYnBdXrAABSAAIYAAIcAACYAAIaAACgBdohBdnVBdmtBdlbBdknBdjrAABSAAIYAAIcAACYAAIaAACgAAAQAAAqAAI0AACeBd8lBd7TBd0LBdxhAAGmBdzPAAAGAAAUBd6dBd3PAAHOBd5hAABAAAAUAAAOAACeAAEKBfLNBeafBeLPBeChAAAUBeKlBeFTAAEmBeJnBeIVAADaAAAAAACaAACcBeVhBeUTBePlAAEmBeTVBeSnAAF4AAC8AAAYAADMBeZlBeYTAAEmAADMAACcBeoPBenhBegTBeflAACQAAEKBemnBelVBektAACWAAE2AAAAAAEyAADiBfKhBfJTBfIVBfHnBe6LBevdAADIBe5tBe4bBe3lBe2rBe1ZAABSAADCAAE4AAEKAADAAAE2BfGdBfFtBfEbBfDlBfCrBfBZAABSAADCAAE4AAEKAADAAAE2AAHmAAEyAAC6AADMAADiBgTfBgSPBfvhBfuTBfRlAACQBftVBfgLBfVdAAAQBfXtAACWBffRBfeXBfdZBfcnAABCAAC8AAAqAAF6AAAyBfsdBfjtAACWBfrRBfqXBfpZBfonAABCAAC8AAAqAAF6AAAyAAI0AAAYAACeBgRTBgQlBgBLBf0dAAC0BgAbBf_tBf-VBf9nBf8rBf7ZAABSAAAqAACGAACaAACgAACCAACYBgPdBgObBgNtBgMVBgLnBgKrBgJZAABSAAAqAACGAACaAACgAACCAACYAADSAACcAACeAAAEBgbPBgahBgZlBgYTAACQAACeAAEKAADiAAAEBuoLBmJdBkEHBiJDBhEFBgtNBgkfAAAOBgmhAADSBgoPAAAEBgqlAAI0BgsTAACeAACQBg3fBgwPAAHmBgyhAADiBg0TAAIGBg2lAAEKAACQBg9PBg6lAAISBg8TAADMAAEmBhDhBhATAAHkBhClAACcAAEmAAAUBhgNBhHfAAAOBhJlAAI0BhVPBhMhAAAQBhOTAACeBhUVBhRZAAAqBhTnAADYAACaAAEsBhdhBhYTAACeBhcVBhbnAADYAAE8AAC6BhfTAACeAACQBh6fBhjTAAIGBhvPBhmhAAAQBholAAEKBhuVBhrZAAIeBhtnAADYAACaAAEsBh1hBh0VBhznAADYAAE8AAC6Bh5VBh4jAABoAACOAAC6BiCPBh9hAAAQBiBVBiAnAADYAACaAAGgBiIhBiHVBiGnAADYAAGGAAC6AAAUBjrFBiwPBiNhAAAQBiPlAAISBilfBiSNAAAOBiUTAADMBikVBidXBiYZAADCBiajAABUBicnAADYAABEBifZAADCBijbBiinAADYAABEAAA-AACgBirNBiqVBipnAADYAAEyAAFcBivVBiuTAADMAAEmAACgBjahBizTAAHkBi_NBi2fAAAOBi6VBi5nAADYAAEyBi8ZAAIkBi-lAACcAAFcBjVfBjUVBjLXBjEZAAIkBjGjAABUBjIlAACcBjKnAADYAABEBjNZAAIkBjTbBjQlAACcBjSnAADYAABEAAA-AACgBjZVBjYnAADYAABEAACgBjifBjdNAAAOBjhVBjgnAADYAACkAACgBjqNBjpVBjmjAABoBjonAADYAAEuAAGWAAAUBj5PBjuhAAAQBjyNBjxfAAAOAADiBj4fBj3VBj2nAADYAACaAACgAADiBj9fBj8NAAAOAAAEBkDNBkCVBkBnAADYAAEyAAC6AAAEBlcDBlFFBkuTBkJlAAC0BkbNBkMhAADSBkOPAAAEBkaRBkRfAAAOBkZVBkUjAABcBkYZBkXnAADIAAC8AAH8AAAYAAA4BkpfBkePAAHmBkghAADiBkijAABcBkoRBknZBkmnAADIAAC8AAH8AAA0BktVBksnAADIAAC8AAAYBlEVBk5fBkyNAAAOBk0PAAHmBk2hAADiBk4lAADcAACQBlBNBk8hAADSBk-PAAAEBlAlAADcAACQBlDlAADcAAEmAAAABlRPBlIhAAAQBlMTBlLlAAC0AACcBlQVBlPnAADYAACaAAAABlbTBlUlAAC0BlahBlZVBlYnAADIAAC8AAAYAACcAADMBlwNBlffAAAOBljTBlilAAC0AAEKBlpPBloVBlnnAADYAAEyAAAABlvFBluVBltnAADYAAEyAAAAAADMBmCfBmBTBl0lAAC0BmAVBl7PBl4hAAAQBl6nAADIAAC8Bl_hBl-nAADIAAC8AACmAAAYAACeBmIVBmHTBmGlAAC0AAEKAACeAACgBqZHBo8DBnpFBmyNBmbfBmQPAAAEBmShAADiBmUlAAEKBmaVBmZRBmYTAAAMAACQAAA4AAHABmdPAAAEBmphBmglAACcBmiTAACeBmoVBmnnBmmtAACUAABOAADGAAHABmxVBmslAAFeBmwRBmvTAAAMAACQAAA4AAH4BnMfBm_PBm2hAADiBm4lAAEKBm-nBm7TAADMBm9VAAGuAAHAAADGBnBhAADiBnLVBnElAAEKBnKRBnJTBnInAAGqAADGAACQAAA4AAH4BnoVBndPBnaRBnVhBnSlAAA4BnUTAAAIAAEmBnXlAADKBnZTAAAIAAEmBnclAAFGAAEkBnnhBnmnBnlbBniTAAG6BnklAACcAAEmAADuAADGAAAUAAH2BoZPBoYhBn7NBnufAAAUBnwlAACmBn6VBn3RBn0TAAAMBn2nAABCAADGBn5tAACWAABOAAHABoLfBn-lAAEKBoATAAGUBoKVBoJnBoERAABCBoGrAAE4BoItAACWAABOAADGAAHABoXVBoQRBoPnAABCAADGBoWbBoVnBoUtAACWAABOAADGAADuAAH2AABABo7hBowNBovnBoifBoflAAEKBohVAAF4AAC6BoqlBonXBomVAAFeAAC6BopVAAFeAAC6BouVBotTAACeAAHOAAC6AADGBo6fBo5nBo4VBo1TAAGqBo3lAAEKAAHOAAC6AADGAAHQAABABpkNBpjfBpKPBpBhAAAUBpJFBpElAAFIBpIVBpHnAAF4AADGAAHAAABABpcFBpThBpOlAACcBpSnBpRVAAF4AAHAAADGBpbVBpYRBpXnAAEMAADGBpanAAF4AABCAAH4BpihBphVBpgnAAF4AADGAAC6AABAAAAcBqYfBqLPBqChBqBVBpwlBprFAACcBptRAAA4BpvtAACWAABOBqARBp_TBp0FAAAIBp6XBp3jAAA0Bp5nAABCAABsBp8jAAA0Bp-nAABCAABsAAHeAAHWAACgBqKFBqJVBqGTAADMBqIlAAFGAAHeAACgAABABqXhBqWFBqVVBqUnBqRTAAG6BqTlAACcAAHeAADGAACgAAAEAAHoAAAcBsHPBq8NBqpfBqehAAAUBqolBqnFBqiTAAEmBqmnBqlVAADaAAAAAADGAABAAADQBq7DBq4hBq3lBquTAACQBq2nBqxRAAA4Bq1tBq0VAACWAAAAAABOAADGAADQBq6FAAAEAABAAAAcBrwDBrXfBrMhBrLlBrCTAACQBrKnBrFRAAA4BrJVBrItAACWAABOAAAAAADGAADQBrWFBrVlBrQTAAF8BrUnBrTVAADwAAAAAADGAADQAABABrvVBrehBrdTBrclAACQAADQAADkBruFBrtTBrsbBrrlBrqtBrpnBroZBrnrAABSAABQAADoAADGAABOAADQAADuAADkAABAAAH2BsGfBsFlBsETBr1hAACQBsDFBsCVBsBtBsAbBr_ZBr-nBr9rAABSAABQAADGAAAqAACYAABOAACgAABAAACeAADQAAAcBt1FBtKhBsrDBsYNBsXlBsOTAACSBsWnBsRfAADiBsVtBsUVAACUAAAAAABOAADGAADQBsafAADiBsqVBspTBsobBsnlBsmtBslnBskZBsjrAABSAABQAADoAADGAABOAADQAADuAADkAAH2Bs3NBs2fBs1lBswTAAEmBs0nBszVAADaAAAAAADGAADQAAAcBtJfBtIlBtHTBtGVBtFtBtEbBtDZBtCnBtBrAABSAABQAADGAAAqAACYAABOAACgAACeAADQAAAcBtsDBtrVBtqTBtplBtcNBtRfAADaBtbbBtanBtZrBtYZBtXtAABSAABOAAAiAABQAADGAABKBtofBtnbBtmnBtlrBtkZBtjtAABSAABOAAAiAABQAADGAABKAAAUAADQAAAuAAH4Bt0NBtzfBtyVBtxlAADaAADQAAH4AAAcAAHoBunhBuMNBuLlBuKnBt9fBt8VAADaAAC6BuJTBuIrBuHVBuGtBuFZBuEbAABSAADAAADCAABOAAC6AABQAADMAADGAADQBumfBulDBuknBujlBuiTBuhZBugrBufVBuaXBuZbBuYtAABSAABOAADABuebBudtAABSAABOAAC4AAC6AABQAADCAADMAADQAADGAAAEAAHQAABAB6MdB0JHByQDBwVFBvaNBu3fBuwPAAAEBuyhAADiBu0lAAEKBu2TAACeAACQBu5PAAAEBvPhBu8TAACeBvOVBu_lAACcBvLXBvCrAACGBvKnBvFRAACyBvHpAACIBvJtAACUAACAAACwBvNtAACUAAB4AACuBvVRBvSTAAAMBvUlAAAyAACQBvZVBvYlAAFeAAA4AABaBv0fBvnPBvehAADiBvgTAADMBvmVBvjlAADwBvlnAAGuAACwAACuBvphAADiBvxTBvuRBvtnAAGqAAFoBvwnAAGqAABCBvzlAAEKAACQBwIPBwDRBv8hBv5TAAAIBv7lAAA4AAEmBv-TAAAIBwCVBwBlAADKAAEmAACuBwHVBwGlAAFGAAEkAABaBwUhBwTVBwSnBwRtBwOTAAG6BwQlAACcAAEmAAFwAAFkAAEOAAAUBxbhBxaPBwvNBwafAAAUBwclAACmBweTAACeBwuVBwrXBwirAACiBwmRBwlnAABCAACwBwopAACKBwqtAACWAACABwttAACWAAB4AACuBxPfBwyTAAGUBxOVBxBRBw2lAAA4Bw8XBw5pAAA2Bw7nAABCAACwBxAbBw_nAABCAACwAABeBxLXBxErAACsBxGlAAEKBxIpAACKBxKtAACWAACABxNtAACWAAB4AACuBxVRBxUVBxTtAACWAAFwAAEOBxZVBxYtAACWAAFwAABaAAAGByPPBx0NBxzVBxkfBxhlAADaBxjTAACeAAGmBxqXBxnTAACeBxplAAFeAAGmBxybBxtTAACeBxxtBxwlAAFeAAGmAAB4AABeAAEOByOfByNVByCpBx7TBx6tAAIWAACCBx9rAAEIByBXByAlAAEKAAGmAAGiByMbByLtByGTAAIWByKRByJlAAEKAAGmAAFAAACCAABgAAEOAAFKAAAGBzOfBzNNBy0FByfPByWhAAAUByeVByZlAADaBybTAADMBydnAAF4AACwAAEOByphByiTAAGeByoVByllAACcBynnAAF4AACwAACuByvRByuVBytnAAEMAAFoAAEOByzVByynAAF4AABCAABaBy4hBy3PAAAUAAAGBzMPBzLVBzCXBy_RBy-nAAEMAACaBzBpAAD-AAFABzKbBzHRBzGnAAEMAACaBzJpAAF0AAFAAABeAAEOAAAGAAACB0INBzzFBzyVBzdPBzYhBzVlAACcBzXTAADMAAG2BzaTAADMBzclAAFGAAG2BzxhBzwnBzlXBziTAAG6BzklAACcAAG2BzvtBzubBzpTAAG6BztjBzslAACcAAG2AAEQAABeAAB4AAEyAAEqAAEOB0HhB0GPB0FVB0CXBz9RBz6pAAA2Bz8nAABCAAEyB0BnB0AtAACWAAE2AAEcB0EtAACWAAB4AAEOAAAGAADiAAACB25fB24TB1BhB0mNB0PPAAAUB0lFB0SlAAEmB0kRB0dXB0WDAADiB0cVB0bbB0anAAEMAAC8AABgAAAYB0jbB0iVB0hjAAFsAAD4AAAYAABeAAB-AAAGB08PB07DB0qlAACQB06RB01XB0urAACsB00bB0zVB0ynAABCAAC8AAAYAABGB05bB04jAAA0AAD4AABeAAB-AAACB1AFB0_DAADiAAACAAAGB19FB1oPB1VNB1GlAAEmB1URB1NXB1MVB1LnAAEMAAC8AAAYB1TbB1SVB1RnAAEMAAC8AAAYAABeAAB-B1nDB1YlAAF8B1mRB1fXB1eVB1dnAAEEAAC8AAAYB1lbB1kVB1jnAAEEAAC8AAAYAABeAAB-AAACB1sNB1rlAAEmAAD0B18DB17lB16rB15tB14ZB13nB12VB11bAABSAABgAAEOAAFoAAByAAB6AAB2AAD0AAACB23PB2kXB2JNB2ERB2DlAAEkAACcB2IVB2HpAAD-AAFAAABaB2jVB2ibB2XRB2WZB2VlB2UrB2TnB2StAABSAACCAACaAACGAACcAAByB2hlB2gtB2fnB2eZB2drAABSAACGAAByAACaAACCAAB-AABgAAEOB22bB21VB2qNB2plAADaAACcB20tB2zrB2yZB2xlB2wnAABSAACaAACcAABwAAB0AAB4AAEOAABeAAAGAAD8B5TDB4EFB3pNB3oTB3XhB3APAAAEB3OXB3DrAACqB3NbB3GlAACSB3MRB3LVB3KtAACUAABMAAAYAAB-AABGB3WbB3RlAACSB3VVB3UtAACUAAB4AAAYAABeB3ZPAAAEB3nlB3mrB3ltB3kZB3jnB3iVB3hbAABSAABgAAEOAAFoAAByAAB6AAB2AAD0AAD8B4DTB4ClB4BrB4AtB3_nB34PB3xhAACQB33bB32VB31ZAABSAAByAAEOAABgB3-bB39VB38ZAABSAAByAAEOAABgAAFkAAFwAAFuAAEAAAD8B4ihB4hPB4gTB4dNB4aRB4LlAAA4B4VXB4UVB4TbB4QjAAA0B4SnAABCAAC8AABgAAAYB4ZbB4YjAAA0AAD4AABeB4clAACQAAB-B4flAACQAAEAAAD8AAAGB5SPB5RNB5QTB5BXB5AVB4_bB40RB4zZB4ylB4xrB4wnB4vtAABSAACCAACaAACGAACcAAByB4-lB49tB48nB47ZB46rAABSAACGAAByAACaAACCAAB-AABgAAEOB5PbB5OtB5NVB5MrB5LZB5KlB5JnAABSAACaAACcAABwAAB0AAEOAAB4AABeAAD8AAFKAAAGB6LNB6KTB53hB52lB5ZPAACQB5nXB5mVB5lbB5ktB5jnB5iZB5hrAABSAAE4AAByAAEyAAE2AABgAAEOB51rB50FB5ztB5yVB5xZB5wbB5vnAABSAAEyAABeAABwAAEOAAB4AAAGAAB0AAEKB6JPB6IFB6HVB6GrB6FlB6EtB6DZB6CbB6BnAABSAAEyAABgAAByAAE2AAEKAAE4AAEOAADiAAEqAAD8AAACB7cHB7DDB6sFB6fNB6SPAAAEB6ehB6VTAACeB6dVB6YfAADiB6cnB6blAACcAAC0AACwAACuAAAQB6rfB6oPB6jTAADMB6nVB6mlAADwAAC0AACuB6qhAADiAAAQAAAOB7ChB7BPB62NB6xlAACmB61VB60TAACeAAC0AADcB7AfB65TAAGUB6_VB6-nB69lAAEKAAC0AACwAACuAAAOAAAGAABAB7bfB7aNB7VFB7UVB7NPB7KlAADaB7MTAADMAAC0B7ThB7QTAAGeB7SnAAF4AACwAAAQAAEOB7ZhB7YPAAAUAAAGAABAAAACAAAcB78fB7vFB7kNB7jTB7ilAAEmAADQAAD8B7uDB7tTB7qPB7plAAF8AADQB7shAADiAAAQAAD8AAACB77hB76PB75TB70NAAAUB74DB73lAACQAADQAAACAAD8AAAGAABAB8SDB8RNB8IFB8HTB8EhB8DlAACSAADQB8GPAAAEAAAQAAD8B8QPB8PhB8OTB8NlAACQAADQAAD8AABAAAAGAAAOAAAc"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 6, 9), (3, 6, 10), (3, 7, 9), (3, 7, 10), (4, 6, 9), (4, 6, 10), (4, 7, 9), (4, 7, 10), (5, 6, 9), (5, 6, 10), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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

theorem checked_037 : witnesses037.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses037.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036
#print axioms checked_037

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334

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
      simp only [maskClauses, Array.map_map, Function.comp_def]; rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00334
