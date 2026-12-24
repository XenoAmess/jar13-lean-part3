module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel05394MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1952, 1984, 1888, 1536, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 258, 260, 328, 336, 513, 514, 548, 560, 584, 592, 1025, 1026, 1060, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[36, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [129], [130], [132], [257], [513], [258], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6540, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨6634, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6592, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨14698, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6464, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6438, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨204, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨7958, ⟨[(2,5), (4,5), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143628, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135445, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨137110, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136982, ⟨[(2,5), (4,5), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨151744, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153238, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨30732, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3078, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨160774, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨160336, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨17568, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143722, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1192042, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1054912, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨18572, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨8762, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2640, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨8473, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨31241, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨129546, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6928, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨31754, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨23184, ⟨[(2,5), (4,5), (3,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨166400, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨225290, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3168, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1690, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨10010, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨9226, ⟨[(1,7), (3,7), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨10025, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8713, ⟨[(0,7), (3,7), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9376, ⟨[(1,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1705, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨10432, ⟨[(2,8), (3,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10252, ⟨[(2,7), (3,7), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨526121, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨547337, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557200, ⟨[(0,8), (3,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨805385, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295312, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143552, ⟨[(2,5), (4,5), (2,8), (3,8), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655552, ⟨[(2,8), (3,8), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1579529, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1179840, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081488, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1837068, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1837577, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9414, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨307344, ⟨[(0,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨524569, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨2565, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2659, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1188870, ⟨[(3,6), (4,6), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨136198, ⟨[(2,5), (4,5), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664582, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1179814, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143526, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (3,8), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655526, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196704, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨98458, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨100960, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196614, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163996, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨199171, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196780, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨272746, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103824, ⟨[(3,6), (4,6), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332800, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107664, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨30826, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214165, ⟨[(3,6), (4,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205973, ⟨[(0,7), (2,7), (0,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9363, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163845, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨199216, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨107717, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨337152, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1123328, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨599040, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨206016, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393664, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨530700, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264976, ⟨[(2,5), (4,5), (0,8), (4,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5536, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300133, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨295331, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557219, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081507, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨307363, ⟨[(0,7), (1,7), (1,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295365, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨805898, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1838090, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557253, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081541, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨307397, ⟨[(0,7), (2,7), (2,8), (3,8), (3,9), (4,9), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨136288, ⟨[(2,5), (4,5), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨173379, ⟨[(3,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨193539, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨393536, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135488, ⟨[(2,5), (4,5), (2,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2716, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨9504, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨172361, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨176137, ⟨[(2,5), (4,5), (0,7), (3,7), (3,9), (4,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8524, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨8490, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨307209, ⟨[(0,7), (3,7), (3,9), (4,9), (0,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1191948, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100870, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨98473, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨164041, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨163920, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2614, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨196810, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨143372, ⟨[(2,5), (4,5), (2,7), (3,7), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557328, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2761, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨557114, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨300080, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨393493, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264640, ⟨[(2,5), (4,5), (3,6), (4,6), (2,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3274, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨136245, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨196661, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨151701, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨143509, ⟨[(2,5), (4,5), (0,7), (2,7), (0,8), (3,8), (3,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨129114, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135685, ⟨[(2,5), (4,5), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨198149, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨402181, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨205477, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393612, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8867, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393638, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165382, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1183884, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨434944, ⟨[(2,5), (4,5), (3,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨168448, ⟨[(2,5), (4,5), (0,9), (4,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨589984, ⟨[(1,8), (3,8), (1,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114272, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨459168, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205100, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨393510, ⟨[(2,5), (4,5), (1,7), (2,7), (1,8), (4,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨135734, ⟨[(2,5), (4,5), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨17040, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5008, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨198300, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨30809, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165548, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨303872, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨565760, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1090048, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨299520, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨573952, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨561920, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨115360, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103328, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107168, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨804953, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1837145, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99840, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨395158, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8976, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598576, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3155, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨196691, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨557065, ⟨[(0,7), (3,7), (0,10), (3,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨264614, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨101036, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨5446, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541706, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98390, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨265123, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7075, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨207008, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨199337, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨199680, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨265632, ⟨[(2,5), (4,5), (3,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨22677, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1054869, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1312917, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8901, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1637, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨10406, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨174224, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3244, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨166960, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨296965, ⟨[(2,5), (4,5), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1967706, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1087493, ⟨[(2,5), (4,5), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨563461, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8796, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨167081, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨933900, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1966092, ⟨[(2,5), (4,5), (3,6), (4,6), (2,7), (3,7)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨174243, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166915, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨167066, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨225337, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17606, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165578, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨7571, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨265619, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨160355, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1966186, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨172736, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103200, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114310, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨31801, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115398, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨103366, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107206, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103306, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1515530, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨174138, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1611830, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨163894, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨104854, ⟨[(2,5), (4,5), (3,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨600070, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨201107, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5408, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165472, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨217235, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17696, ⟨[(1,8), (4,8), (1,9), (4,9)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨459155, ⟨[(2,5), (4,5), (3,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [36, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨163939, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A0aPAXDLAIOVAAFbAABiAD_TAAIJAAA2ABwNAAzjAAMfAAHiAAkRAAPZAADOAAZFAASDAAAIAAUHAAAQAAWhAACYAAYBAAGUAACmAAbXAABOAAjHAAehAACYAAgBAABkAAilAADIAAGeAABoAAsFAAnDAAAIAApBAAGUAArHAAAQAAA8AAuXAABOAAyHAAxnAAB2AAEOAABoABPFAA2XAABOAA4BAAGUAA6DAAAIABIfAA9hAAFoABFRABAZAADOABCdAAAqABEHAAAQAABKABHHAAAQAAA8ABKHAAAQABORABNZAADOAAD2AAA8ABnHABSBAABkABgRABVZAADOABXXAABOABffABadAAAqABchAAFoABeDAAA0AACeAAC6ABmfABjhAAFoABlDAAA0AACeAAC6ABvZABqRAADOABuBABtXAABOAABoAAA8AAEMADKRABzZAADOAC5FACgjACBDAB4XAAAkAB6hAACeAB8HAAA0AB-BAABSACAdAAAqAAFOACLhACEHAACoACGfAAFoACIBAAEoACKlAAFAAAD8ACTHACOBAABkACQdAAAqACSfAAFQAACmACVdAAAqACbBACYXAACIACafAAC6AAEkACffACeXAABIAAFOAACmACsBACjDAABSAClHAABkACndAAAqACrhACqfAAFoAAEGAABKAC4fACvdAAAqACxhAAFoAC3DAC0XAAAkAC2HAAA0AAFOAAFyAAEGADJBAC8HAABkADIjADHXADAhAAGIADCDAABSADEdAAAqADGfAABIAAF-AABoAAEMAABcADkHADXfADOBAABkADWFADRjAAFQADThAAFoADVDAAA0AAFyAABcADjjADgFADbDAAA0ADdhAACoADfBAABkAACmADiBAABkAABcAAEGAD-FAD9BADyjADpfAAC6ADrDAABSADthAAEoADvXAACIADxZAAEmAAAMAD8fAD1hAAFoAD3DAABSAD7ZAD6lAAFYAADsAADuAAEGAAA8AAD4AGtfAFYJAExBAEYFAEFjAAC6AEHDAAACAEJNAABcAETRAEMZAADOAEOHAABQAEQhAACkAESdAAAqAABKAEXZAEWlAAEUAADsAADuAEaDAAACAEojAEdNAAEGAElRAEghAACkAEinAABuAEkXAAGcAAHcAEnHAABQAAD4AEqHAABQAEwZAEtRAADOAEvhAACkAACeAAEMAE9jAE0NAAEGAE8HAE3FAACgAE5hAACkAE7XAAGcAACIAABgAFLRAFAZAADOAFKHAFDDAAA0AFJFAFGXAAGaAFIhAACkAACiAAEmAABgAFXHAFODAAA0AFUFAFRXAAGaAFThAACkAACiAFWhAACkAACeAABgAGKNAGJRAFsjAFdZAADOAFlFAFgDAAAIAFiBAAC6AFkHAAAQAABgAFnXAABOAFrHAFqBAAEEAACIAABoAFuXAABOAGAFAF7BAFyDAAAIAF0hAABMAF2ZAADOAF4dAAAqAF6HAAAQAABKAF9DAAAIAF_HAAAQAABgAGIHAGHBAGEDAAA0AGGhAAECAACeAACIAABoAAFsAGsRAGbFAGaXAGPDAAAkAGRHAAGaAGTZAADOAGVdAAAqAGZjAGYBAAC6AABgAAAoAAA6AGrBAGqHAGfDAAA0AGhhAAECAGpXAGkZAADOAGmdAAAqAGojAAGoAAAoAAA6AAGmAABcAAFsAHNRAGwZAADOAHMjAHLlAG0NAADIAHCFAG3DAAEyAG5HAAEuAG7hAAFAAHBBAG-dAAAqAHAXAAGKAABAAABgAHEXAAGKAHKHAHJBAHIJAABQAAA6AACIAABoAAFYAAE6AH1jAHSNAHRnAAB2AAFUAHoFAHnnAHWDAACWAHYhAAE8AHmJAHlBAHcZAAEcAHklAHfHAABQAHjXAHipAAGQAAFWAAAMAAFSAACmAAFsAAFUAH0HAHzJAHynAHtDAAA0AHvhAAE8AHxBAABQAACmAAFUAAFsAAD4AINZAIMXAH5NAABOAILJAIKlAIDHAH-FAAGaAIADAAA0AIChAACuAACeAIJBAIIFAIHpAAGOAAFWAAD4AABgAADsAAEGAABIAAE6AQCDALHhAJYfAIfjAIUFAACeAIWNAACYAIYJAACkAIcTAIbBAACmAABcAIeBAACmAABcAIhJAACkAIjBAACmAJFTAI4FAInNAAAIAIzRAIqZAAFgAIsbAAFiAIuXAAEAAIwdAAFeAIyHAAA0AAFOAI1bAAFiAI3HAAA0AAA8AJARAI7ZAAFgAI9bAAFiAI_HAAA0AAEMAJCbAAFiAJEHAAA0AAA8AJPFAJMXAJJHAAA0AJLbAAGWAABgAJONAAAIAAA6AJRHAAA0AJXbAJWXAJVNAABmAABcAACIAABgAKCjAJbFAACeAJdNAACYAJxTAJoJAJhBAAACAJjbAABaAJlXAAC8AJnHAAA0AABoAJwBAJrHAAA0AJtXAACiAJvbAAEwAABoAABcAJ7bAJ4BAJ1JAAACAJ3XAAGEAAA6AJ6XAAGEAACIAJ9HAAA0AKBBAKAJAAACAAGmAABgAKmTAKZJAKKXAKHFAAEIAKJBAAACAAC6AKMbAABaAKOHAAA0AKYFAKRBAAACAKTNAAAIAKXRAKWZAAFKAAD2AAD0AABoAKlNAKcFAAAIAKkBAKfXAACKAKhHAAA0AKjbAAEwAABoAAC6AAEGALGXAKxbAKqFAAGWAKsNAABmAKwBAKvJAAACAAEGAAC6AK9RAK8ZAK1NAAAGAK3FAAAOAK7BAK6JAAACAAEGAAC6AAE6AK_HAAA0ALFBALEZALDJAAACAAFsAAE6AABgAABIAM3bAL-TALLJAABaALfNALcjALPFAAAIALRfAAHCALTZAAB0ALVBAAEwALblALYRAADIALanAAB2AAEOAACuALeXAABmAAGIALxfALiBAAEwALwFALtjALmZAACUALslALpRAAEyALrXAABIAAAMAACuALvXAAGWAAGIAABcAL7FAL6jAL1HAAA0AL3BAAEwAL5nAACWAAF0AAEGAL9BAAEwAABcAM2fAMbjAMIFAMDNAAAIAMFJAAHYAMHXAAGWAAA6AMONAMLBAAHqAMNXAABmAACIAMUJAMRBAAACAMTXAAGYAACIAMaBAMXHAAA0AMZXAAGuAAA6AABcAMxBAMeJAAACAMwXAMhFAAGWAMjHAAA0AMlNAABmAMrlAMoRAADSAMqZAADYAADuAMtnAADUAMvpAADWAAGsAAGIAM1XAM0FAAGWAAEoAAGIAAFoAOdFANojANNfAM8BAAC6AM-JAAHYANKRANBNAAAIANDlAAEyANJZANGHAAA0ANITAAE6AABgAACuANMHAAA0AAA8ANnTANcRANRNAAAIANTlAAEyANbZANWJAAFGANYXAAAOANapAACSAADCAACuANkJANfNAAAIANhZAAFGANjXAAEIAAAMANmnAACWAADEAAFoAOUfAN5BAN4XANtJAAACANzRANwZAAAOANylAADSAACuAN1NAAAIAN3lAAGeAADAAAGIAOHJAOGXAOBRAN-ZAAAOAOAlAAByAACuAODTAAEIAOFHAAA0AABgAAGIAORRAOQXAOLZAAAOAONHAAA0AOPlAAF2AACuAAGIAOTHAAA0AAA8AOcTAObXAOYJAAEIAOaNAAAIAAEGAAGIAAFoAPffAPCBAOhHAAA0AOrjAOkNAAHqAOmJAAACAOqTAOpXAABIAABoAAGmAO3RAO2XAO1ZAOwTAAGCAOyJAAACAO0NAAAGAAGmAAEMAABoAPBZAO6JAAACAPAXAO_NAO-pAAAwAADCAAD4AABoAAAUAPKJAPHTAPGnAABuAADEAPJHAAA0AABgAPMHAAA0APeTAPdRAPWZAPVNAPSjAADuAPUXAAAGAABoAABcAPcjAPbNAPalAADIAACuAABcAAEMAAA8AABgAQBTAPiHAAA0AQAXAP3RAPsZAPnNAAAGAPpJAABCAPrBAAGCAABcAP2jAP1lAPwNAADIAPyBAAGAAP0JAADMAABcAACuAAEMAP_NAP6BAACKAP-jAP9nAAB2AADEAAC6AAD4AABoAAFoATchARNjAQGNAACYAQyTAQTfAQKJAACkAQMbAAFiAQSHAQPFAACoAQRBAAECAABcAABYAQfJAQcFAQXHAACoAQZBAAEeAQbbAABaAABYAQeXAAC8AAAkAQpFAQiHAACoAQmBAQlbAAEsAABYAQonAAE8AAF0AQxXAQwBAQtHAAGGAQvbAAGEAABYAABcAAAkAREJAQ1fAACkAQ7HAQ4FAACoAQ6BAABQAABSARDbARCBAQ_FAAEeARBXAAGEAAAkAABSAABYARMFARHHAACoARLbARKXAAGEAAA6AABYAAAgASNfARoTARRJAACkARTbAAFiARjFARiHARXXAAF4ARZNAAAQARfRARcZAAFgAReBAAECAAFwARhBAAECAAFwAABYARnZARmnAAE8AACQAACOASAFAR_BARsJAACkARuNAABMARwHAAECAR-XAR5RAR0nAAE8AR2pAAE-AR4lAAGeAAGgAR9bAR8lAAGeAADsAABWAAA6AABSASCJAACkASMBASFHAAECASLbASKXASJNAABmAAAgAAAkAABYAABSAS_TASsFASdJASWXASTHAADwASVbAABaAABYASYbAABaAScHASbBAABQAAGwAABYASrNASgHAAAQASoBASjXAACIASlnAAE8ASnbAAGSAABYASqnAAE8AAF0AAEGAS2bASvJAABaAS1BAS0NASzXAABmAAAkAAEGAAC6AS-HAS9BAS6JAABQAS8nAAE8AACQAAC6AABYATbFATaXATRbATENAABmATGHAABoATInAAE8ATQZATPBATOJATNdAAGMAAFaAAEGAABSAAE6ATZHATWRATVZAAAAAAE6ATYnAAE8AAFUAABYAABIAAE0AV-jAUVNAT6bATtfATiTAAHCATkZAAB0ATmJAAEGAToXAABmATsFATrBAAC6AABSAAAkATvZAAB0AT5TAT4BATzJAABaAT1FAAGSAT3XAABmAAAkAACmAAFoAUCfAUBHAT-FAAAQAUAnAAB2AADEAABYAUUTAUPXAUKRAUHZAAAGAUJlAADIAACuAUOHAUNBAAEQAACmAABYAUTFAUSHAAAQAABYAAAkAAFoAVjTAUyfAUjbAUaJAABaAUcZAAE6AUeXAABIAUiBAUhFAAC6AAAkAAFwAUvFAUmZAAE6AUuHAUpJAACgAUrXAABIAUtBAAC6AAFwAABYAUxXAABIAAAkAVAJAU1bAABaAU_HAU6FAU5BAABQAACmAU-XAU9BAABQAACmAAAkAABYAViFAVVHAVIbAVFZAAEMAVHBAABgAACmAVUBAVLZAAEmAVTlAVSnAVPXAACIAVRRAAEuAAAMAADEAACuAACmAVhBAVgbAVZZAAEmAVbXAACIAVfRAVelAAEqAACuAAAMAABYAACmAAF-AV9fAVwJAVvBAVoFAAC6AVqHAABQAVubAVtXAAGYAAAkAABYAABSAV8FAV5HAV4XAV1bAABoAV3BAAC6AABSAAA6AV7BAAC6AABSAAAgAAFoAXCFAXBXAWmbAWLTAWEJAABaAWGNAABmAWKfAWJBAACIAAFyAAEGAWlfAWONAABmAWkBAWRHAABoAWTlAAGeAWjZAWcJAWXpAAB8AWZnAABuAWbdAAGMAAF8AWiRAWfnAAGkAWhpAAGiAAGgAADsAACuAABSAAFoAWwTAWvHAWqJAADwAWsNAAAQAWuBAACIAAFyAABYAXAfAW_HAW-BAW1JAABQAW3NAAAQAW9RAW6ZAAAAAW8lAAGeAACuAAFsAABSAABYAAFoAAGIAACeAkBNAckJAYhjAXIfAAEGAX-TAXfFAXMbAABaAXWRAXPZAADuAXRlAADIAXTHAAAQAXVBAABcAAD8AXeVAXZDAAAgAXbBAABcAXdHAAAQAAD6AADyAXhXAAA6AXjbAABaAXtRAXmZAADuAXsHAXpBAABQAXrlAADIAAGeAABoAX9VAX8HAXxDAABUAXzBAABQAX7ZAX2dAAAcAX6hAX5lAACuAAGeAACmAAAOAABoAADyAYUZAYBbAAB0AYDRAADuAYTVAYKFAYHDAACOAYJHAAAQAAD6AYOXAYNnAAB2AAFUAYSBAYRHAABQAABoAACIAADyAYYRAYXlAADIAAFYAYgVAYdbAYchAADGAAHEAYfnAAB2AAFUAAHgAZ9TAYkbAABaAZgFAYnXAAA6AZHVAY8fAYrDAAAgAYtBAABcAY5RAYwnAABuAYyZAAFKAY0HAAAQAY2hAAFoAY4dAAFIAABKAY7HAAAQAAD6AY-DAAAgAZAHAAAQAZCBAABcAZGZAZFRAAFKAAD6AAD2AZTfAZSRAZLnAABuAZRhAZODAAF-AZQHAAAQAABYAADEAADyAZVHAAAQAZfDAZehAZdRAZaBAABcAZcZAAFKAAD2AADyAAGIAABYAZiXAAA6AZ8HAZvVAZsfAZnDAABUAZpnAABuAZrhAAFoAACeAZuBAABQAAC6AZ7DAZ4fAZ3RAZ0nAABuAZ2hAACaAADEAADyAZ6BAABQAAC6AAAkAABoAb5fAaeFAaBBAABcAaDHAAAQAaNVAaMbAaHhAACwAaJXAABmAaLDAACCAACiAABgAaZRAaSXAaRbAABmAABgAaUnAABuAaYDAaXhAAF-AAGIAABSAadbAacnAABuAABqAABeAbCRAapXAaiZAAAGAaoBAalHAABQAanbAABmAAEMAAEmAbBBAasHAABQAbAbAa3VAawhAACwAaynAABuAa0lAAByAa2pAAB8AAB-Aa5nAABuAa7lAAByAa_DAa-pAAB8AAB-AAAkAABoAACIAbcbAbNVAbKDAbHBAAC4AbJXAABmAACIAbMhAACwAACeAbZBAbYZAbRHAABQAbTXAABmAbXDAbWhAACmAAGIAAAkAAHgAbbXAABmAACIAbuHAbtVAbgBAABQAbkDAbjXAAEaAACIAbsXAbrlAbqZAbphAACuAACeAAEmAAEqAACIAADyAb4VAb3ZAb2DAb1BAb0XAAFwAABoAABgAAD6AAAUAADyAcJFAcIXAb9bAABmAcHZAcARAAAGAcGVAcDBAABcAcFHAAAQAABgAADyAAE6AABIAcjBAcObAcNXAABmAABIAccVAcbZAcaXAcTRAAAGAcZlAcWHAABQAcYDAAFwAAD6AAE4AABIAAE6AciRAchXAcgZAAAGAAE6AABIAADyAAC6AfajAeVRAcoZAADuAcqlAADIAdwfAdJTAcubAAHCAc2BAcxFAAC6AczHAAEEAc1XAABIAABoAdIDAc_VAc6FAAE0Ac8HAAG4Ac-XAABIAABoAdHhAdCFAACeAdEHAAEKAdGXAABIAABoAACuAAACAddBAdMFAAC6AdOHAAEEAdcVAdXbAdShAADGAdUXAABmAdWDAADoAAEIAdbXAdaDAAGwAAA4AABoAAA2AdvVAdmbAdlDAdiFAACCAdkXAABmAACIAAACAduHAdtDAdqFAAAQAdsXAAEaAACIAAACAABgAAA2AeUVAd1bAd0hAADGAACkAeTTAeKBAd5DAABSAd9FAd8hAAEoAACkAeBXAeAhAAGIAACkAeDnAAB2AeJHAeIhAeHpAAB6AAHWAACkAABoAeSHAeRDAeOFAAAQAeQXAAEaAAGeAAACAAD8AAFYAAEUAezbAemfAeZTAAHCAelVAegFAedDAACCAefBAAC6AAACAeiXAABmAekZAAB0AABCAAA2AewVAetDAeqFAACCAeshAADGAACkAevhAADGAACkAeyZAAB0AAHgAfZTAfYVAfDfAe-BAe5FAAC6Ae7HAAEEAe9XAABIAABoAfCDAfBHAAG4AAA8AAACAfTHAfGFAAAQAfMDAfJXAAEaAfLnAAB2AAEOAfQXAfPBAAEQAAACAfSnAAB2AAEOAfXBAfWDAABSAAD6AAA8AADyAAFsAh2FAgFXAfeHAAAQAfgbAABmAgARAfjZAAAGAf7fAfwBAfrDAfoTAACIAfqVAAAkAAA2AftlAADaAfvTAACIAAA4Af6DAf5TAf0hAAEAAf2VAAAkAf4lAAEYAACuAABgAAACAf_TAf-BAACIAAD2AAE6AgETAgDBAACIAAA8AAFsAhdTAhIfAgZbAgKBAAGSAgOVAgNDAACCAAACAgURAgTDAgShAAHOAAGIAAACAgYDAgXhAAHOAAGIAAACAg3VAgqBAgdDAABSAgfHAAAQAgpRAgilAADaAgknAADgAgmhAAFoAgopAADiAAHSAAD6Ag2DAgthAAFoAgvHAAAQAg1RAgyZAAF6Ag0dAAG2AAG0AAA8AAACAhHhAhEDAhDRAg8BAACmAg-ZAAHMAhAdAAHKAhCHAAAQAAHIAADyAhGHAAAQAABYAAGIAhcVAhVDAhMbAACCAhOHAAAQAhQBAABSAhURAhTZAAF6AAD2AAA8AhXHAAAQAhbbAhaBAAGSAAACAAHUAAGcAh1fAh0VAhtBAhkbAhjhAAC-AAC8AhsRAhrhAhoDAACmAhqHAAAQAAA4AAC8AAFsAhzDAhwbAACCAhyHAAAQAABgAAACAAA2AABIAiqXAiNZAh6RAAAGAh8bAABmAiMTAiHDAiCBAiBVAABSAADyAiGVAiFHAAEaAAA8AADyAiLBAiKHAAEQAAD6AAACAAFsAidVAiQbAABmAicHAiXTAiUBAAEQAiWDAAEaAAACAibfAiaDAAEaAAFGAAE6AAEMAifbAABmAipRAioDAinBAimTAilHAAEQAAEMAAA2AAEcAACOAADyAj4TAjxfAjYbAi1VAiwhAAFoAi0BAizDAABSAACeAAEeAjXDAjEBAi5nAAFUAi7HAABgAjBlAi-RAAFSAjAZAAFYAADKAjDpAAFWAAB-AjSRAjRZAjInAAFUAjKlAAFSAjQhAjNHAAHQAjPpAAFWAAB-AAEeAAEcAjWZAjVlAAFYAAEWAAAWAAAkAjkVAjjHAjgDAjdBAABSAjfhAAFoAAEeAjihAAFoAACeAABoAjwDAjvRAjuhAjtHAjqZAAHQAjsBAACmAAEcAABoAAGIAADyAAAkAj3DAj2BAj1VAABSAAGcAAC6AAHYAkAfAj_DAj-BAj9hAACmAAC8AACIAAEIAABIAvpJAoSTAm1RAk2fAkHbAABaAkJZAAFKAkxVAkYHAkNDAABUAkXFAkQjAACgAkSnAABuAkUXAADwAkWhAAFoAACYAAAIAksFAkjjAkcBAAC6AkeDAAE0AkgXAABIAkidAAFIAACyAkpDAkmXAAAkAkohAAFoAACYAkrhAAFoAACYAkwjAkvXAABIAABoAAEMAk1jAk0XAABIAABOAADmAliBAk5bAABaAlTFAk8XAACIAlIjAk_ZAAAWAlHVAlCHAABQAlEDAABSAlGdAAFIAACyAABOAlSVAlLHAABQAlNDAABSAlPZAAFKAlRdAAFIAACyAABOAlhDAlWVAABSAlgXAlZZAABCAlfjAlchAACiAlelAADMAACuAADmAABOAAAIAmcFAl5XAlmHAADwAloZAABCAlqbAABaAl4jAlxVAluDAAAkAlwhAAGIAACmAl1hAl0DAACeAABYAl3lAADMAACuAAD2AmRjAmQVAmFDAl-ZAAAYAmAbAABaAmCHAABUAmElAAFqAAD8AmHbAABaAmLHAmKhAAFMAACmAmNZAAFKAmPdAAFIAACyAABOAmbVAmUbAABaAmaDAmXHAABUAmZZAAFKAAD2AAHqAABOAm0DAmfbAABaAmhZAAFKAmtHAmkVAABUAmshAmrXAmqjAmplAADMAADQAAC6AABOAABMAmzjAmyXAmxlAADMAAD8AABoAAC6AAAIAoPVAncfAm5bAABaAnFjAnAFAm9DAAE0Am_HAACgAAD6AnEHAnDDAABUAAAIAAD4AnRHAnIDAABUAnQFAnLXAADwAnPZAnOhAAFoAACYAAAMAAAIAnbFAnaDAnVXAAAkAnZZAnYhAAFoAACYAAAMAAD6AAD4AoIFAn5jAnmBAnhDAABSAnjHAABQAnlbAABaAAD6AnuHAnpDAABUAnrXAADwAnthAAFMAACmAn2DAnxbAABaAnzZAACOAn1XAAAkAAAMAn4bAABaAAD6AoBHAn8XAADwAn-DAABUAoABAABQAAHqAoDbAABaAoHDAoGBAABSAAD0AAD6AoODAoLHAABUAoNbAABaAAD4AAAIAoRbAABaAADyAr-fAp_BApKRAoXHAABQAo1FAoajAAC6AomVAolhAoebAACwAogZAACsAoiDAACmAokpAAB8AAAuAACYAo0XAozZAoqpAAB8AosnAABuAoyhAovDAACmAoxlAAByAAHAAACYAADmAABOApJDAo4hAACmApAVAo7bAAC4Ao_XAo-jAAGwAACYAABoApIjApDnAABuApHbApGXAAGYAABOAADEAACYAAAIApejApNFAAC6ApVVApUDApRHAABQApTbAAC4AAD4AAAIApdbApcZApZHAABQApbXAAGYAABOAAHgAADyApwVAphHAABQAplbApkhAACwAACYApvFApuDAppXAAAkAptZApshAACmAACYAAAMAAD6AAD4Ap-ZAp9bAp8XAp5FAp2HAABQAp4lAACEAADsAp7lAACEAADsAABOAADyAADmArRVAqYbAqDhAACwAqXjAqUFAqHHAACgAqRDAqKnAABuAqMXAAAkAqOZAACOAqQpAAB8AAB4AqTXAAGYAACKAqWXAAGYAACIAACYArQHAq_FAqcjAACgAquRAqpXAqgnAABuAqohAqjZAAAAAqlDAAAkAqndAAAyAAG-AACYAqthAqsDAACaAACKAACYAq4XAqxDAAAkAq3ZAq2lAq1hAACuAACYAADsAADuAq-DAq9ZAq8hAACaAACYAAAMAACKArPDArEjArDXAAGyAACIArIRArHhAACaAACYArOZArNlArMhAACaAACYAADsAADuAAAIAABgArrRArqFArbHArWjAACgAraXArZZAAAAAADmAABOArpDArenAABuAroXArnbArijAAGYArmZArlhAAHaAACYAADmAABgAABOAABSAAGUAr9bAr8FArzjArwHAACgAryXAAGYAABOAr7ZAr6XAr3HAABoAr5nAABuAABqAABOAADmAAGUAADyAumjAtPBAskFAsPZAsEbAAEiAsGRAAAWAsOVAsJdAAEgAsLDAACOAsNHAABQAAD6AADyAsTRAsSlAAEWAAFYAsjVAsYbAsXhAAC2AAHEAsiXAshnAsglAsdHAABQAsfhAAGIAAHEAAFSAAFUAAAMAAHgAs8RAs7DAsyVAspbAAC4AsvXAssZAAG6AsulAAG8AAFYAsxHAABQAABoAs6hAs1HAABQAs3ZAAHeAs5lAAHoAAFYAAFoAAAIAtEVAtBbAtADAAC4AAAIAtDHAABQAAD4AtObAtNZAtMDAtLhAtKdAAHkAAHmAAFoAAAIAAHgAADyAufFAuGHAtzVAtabAtVDAABYAtXZAAEMAtZXAABoAACKAtqXAtpnAtilAtfDAAAkAthpAAB-AAFWAtoZAtlDAAAkAtnRAAAAAAFSAAFYAAFUAtyDAttZAACOAtxRAtwlAAEuAAFYAAAMAACKAt5bAt2ZAAEMAt4XAABoAABOAuFRAuEhAuDXAuCnAt_ZAAAAAuBlAAEuAAFYAAFUAABOAAFoAADyAuWVAuVbAuQDAuLhAACeAuNZAACOAuPnAACQAAF0AuUhAuTnAADEAAF0AACmAABgAuebAudnAuchAubDAACeAABSAAFoAAF0AABgAulXAukVAujhAAGIAABMAAGUAACIAvoVAvXBAu8bAu7hAu6ZAutHAABQAuvlAACuAuxDAAC4Au5FAu4XAu1pAADCAu3nAADEAAHAAABIAAAIAAE6AACYAvWZAvVXAvMFAvHRAvCHAAAAAvEDAAAkAvGpAAGOAAFWAvLlAvKpAAGOAAFWAADsAvQRAvPDAAG6AAAIAvUlAvTHAABQAAD4AADsAABIAAE6AvnFAvebAvdXAvcDAAAkAAHqAABIAvmZAvlXAvkHAvjDAAAkAAHqAABgAABIAAE6AAC6AAHiAyrTAxQfAwXjAv8FAvvBAAC6AvzVAvyDAAE0AAACAv3bAv2XAABIAABOAv7RAv6XAABIAABOAADyAwKbAwJBAwCVAwBDAABSAAAIAwEZAAE6AwIRAwHXAABIAABOAAHgAABcAwUVAwNXAABIAwTHAwSDAwRBAABSAABcAAAIAABoAwWXAABIAABOAwbVAwahAAFoAACYAxPZAw8bAwtBAwsXAwhHAABgAwjFAACIAwllAAFYAwnnAAFUAwrDAwqhAACmAACYAAAIAABOAw7FAw6XAwxHAABoAwznAAFUAw5DAw4RAw3hAAEAAACYAACGAAACAABOAABcAxORAxHDAxGhAxFXAxCFAAEAAxEBAACmAABcAABOAACYAxNFAxMXAxLBAACIAAACAABOAAAIAADyAADmAyqjAyTFAx0HAxnVAxeDAxXbAABYAxZXAAAkAxbZAACOAxdhAACeAACkAxmBAxhXAACIAxjZAAEmAxlhAAEoAACkAAACAxvZAxqbAAEMAxuXAxtRAAAAAADyAABOAxzRAxylAAEuAAEUAAHgAx-VAx5DAx4hAACeAACkAx9BAx8hAAEoAACkAAACAyGBAyDRAyCXAACIAABOAyFZAAEmAAHgAySDAyLRAyKhAACeAACkAyRnAyQbAyPhAACeAACkAAA8AACGAAACAypBAyoDAyXVAABSAydRAychAybXAACiAABOAACkAynbAymZAylXAyiHAABgAykhAACiAACkAABOAAHgAADyAAAIAABcAAEGA0ZVA0YXAzxFAzObAy7jAyyDAAAkAy0HAABoAy4fAy3BAAC6AAACAy6hAAGIAACkAzNfAy-HAABoAzMhAzBDAAAkAzFlAzEBAAGeAAACAzLRAzInAADEAzKpAADCAAHAAADsAACYAAEGAzgfAzRDAAAkAzfHAzWjAzVBAAC6AAACAzeBAzdRAzaZAAAAAzcdAAAyAAAoAAFsAAACAAA4AzwjAztHAzsnAzlDAAAkAzrRAzoZAAAAAzqlAAEuAAFYAAFsAAFUAzvDAAAkAAA4AAEGA0HjAz8bAz1hAAGIAz7fAz6DAz5BAAGwAABcAAAIAACkA0EfA0DHA0CBA0BDAAGwAAAIAABcAAGmA0GhAAGIAACkA0XfA0WBA0PbA0ODA0NhAACmAACYAAAIA0VHA0UDA0ThAACmAACYAAAIAAGmAABcAAEGAAA6AAA2BRyLBE1NA5OJA2NTA0gVAAA2A0iXAAA6A1KFA01jA0mfAAEGA0oBAABcA0wbA0rHAAGmA0tDAAAIA0vhAACYAACmA0yDAAAIA00hAACYAACmA1BbA06fA05hAACkAAGIA08HAAGmA0-BAABcA1ADAAAIAAGwA1JhA1EfAACkA1GDAAAIA1IBAABcAAGwAAGIA1ubA1dfA1OjAAEGA1SHA1RDAAA4AAAkA1UnAAFUA1cDA1XRAAFsA1bZA1alAAFYAAEuAAAAAAAkA1tDA1gHAAA4A1qjA1jBAAACA1lRAAFsA1pZA1odAAAoAAAyAAAAA1sBAAACAAC6AAAkA2CjA1xfAAEGA2BHA10hAACYA2ADA19lA14RAADsA18nA17pAAHAAADCAADEA1_BAAACAAGeAAAkAABoA2MDA2LHA2IfA2HhAACkAAGIA2KBAAACAAC6AABoAAAkA3pfA2QjAAEGA2oFA2TBAABcA2VDAAAIA2nVA2iRA2ZbAADyA2bZAAHgA2dXAABOA2hHA2ghAACkAACiAABgA2khAACkA2mXAABOAACiAABSA3IHA2_VA24BA2tDAAACA21RA2wnAACGA2ybAAA8A20hAACkAACeA23hAACkAACeA28RA27ZAAHgAAEmA2-XAABOAACIA3FDA3CBAAACA3EhAACkAAEoA3HhAACkAACeA3WVA3PZA3MRAAHgA3OlAAEUAAEuA3VbA3SXAABOA3URAADyAAAAAAEMA3gDA3ZBAAACA3fXA3eZA3dhAACkAAEoAAEmAACIA3obA3nXA3mZA3lhAACkAACeAACOAAAkAABYA4jjA4gVA3tZAADmA4BbA3wRAADyA34DA3zFAAAIA31XAABOA33BAAACAACIA36hAACYA38XAABOA4AFA3_BAABcAACmAAEAA4RBA4EFAABcA4GXAABOA4QHA4PnA4KDAAACA4MRAACGA4OhAACYAAEAAAFUAABoA4TXAABOA4fHA4eFA4dlA4cnA4ZDAAAIA4bhAACYAACmAAFUAAFYAACIAABgA4ihAACYAAFoA4_FA4ybA4pVA4oXAABOAABIA4xXA4sHAABoA4uDAAAIA4wBAABcAABSAABIA40BAABcA48VA47ZA44RAAHgA46XAABOAABIAAE6A4-DAAAIAABSA5NBA5KVA5HbA5ERAADyA5GXAABOAABIA5JXAABOAABIA5MDAAACAAE0AAC6BAmTA87fA6UjA5TVAAHiA5lBA5WFAAC6A5gbA5ZZAAE6A5bXAABIA5dHAABgA5fDAAHqAAAkA5iXAABIA5kDAAHqAAAkA6BbA5oZAAE6A5qXAABIA50FA5xRA5ulAADsA5wHAAD4AABQA5zDAAAIAAG6A56RA53lAADsA55pAAFWAAGOA6AHA5_DA5-pAAFWAAGOAAAkAAAAA6DhAACYA6FZAAE6A6THA6SlA6RDA6KFAAAIA6MXAABIA6QpA6PnAAHAAADEAADCAAC4AACuAABQA7sBA6dFA6YXAACIA6aVAAGUA6chAABMAAGIA63HA6oVA6hbAABgA6jnAAF0A6lhAAFoA6nDAABSAACeA6qbAABgA6wDA6thAACmA6vnAAF0AADEA62hA61ZA60nAAF0AACQAACOAACeA7LVA7GbA67RAADyA69hAAFoA6_XAABOA7BnAAFUA7FZA7ElAAFYAAEuAAAAA7KZA7JXAABOAABoAAEMA7lbA7WXA7PDAACKA7VZA7SRAAAMA7UlAAFYAAEuAACOA7YnAAFUA7glA7bZAAFYA7fDA7eRAAFSAAAAAAAkA7kDA7jpAAFWAAB-AAAkA7rDA7qZA7pXAACKAABoAAEMAABYA8YFA8BRA76VA7xbAADyA7zZAAHgA71DAAAIA73hAAFoA75dAAHmAAHkA7-bA79HAAD4AABQA8ADAAAIAAC4A8DDAAAIA8NVA8GhAAFoA8MHA8LZA8KlAAFYAAHoAAHeAABQA8XbA8SXA8RHAABoAABQA8WZA8VlAAFYAAG8AAG6AAC4A8uZA8rRA8cVAAHgA8obA8fXAAAMA8hnAAFUA8jlAAFSA8nHA8mhAAHEAAGIAABQA8qhAAHEAAC2A8tlAAFYAAEWA86bA85RA8yVAADyA84dA83DA82HAAD6AABQAACOAAEgAAAWAAEiA-7BA9qVA9RRA9AbAADyA9CFAAGUA9MjA9FZAADmA9HXAABOA9LHA9KnAABqAABuAABoA9QHA9PXAABOAAGYAACgA9TFAAGUA9jHA9WDAABSA9inA9ZXAABOA9bbAABgA9hjA9eZAADmA9ghAACYAAHaAAGYAABuA9pjA9mXAABOA9oZAADmAAAAAACgA-kbA9tHAABgA9_FA9wDAAAIA98jA95RA90ZAADuA92lAADsA94hAACYAACaA97hAACYAACaA9-XAACIAAGyA-jjA-SRA-JXA-EDAACKA-GZAAAMA-IhAACYAACaA-RDA-MZAADuA-OlAADsA-QhAACYAACuAAAkA-YXA-VhAACYA-XDAACKAACaA-inA-bhAACYA-hZA-gDA-fdAAG-AAAyAAAkAAAAAABuAACgA-6hA-njAACYA-rFA-qXAACIAAGYA-5HA-wDA-vXAACKAAGYA-4nA-3XA-2ZA-1pAAB4AAB8AACOAAAkAABuAACgAACwA_xRA_ejA_NVA_AZAADmA_CbAADyA_EXAABOA_IFA_HlAADsAACEA_MHA_LlAADsAACEAABQA_dHA_abA_RFAAD4A_TDAAD6A_ZXA_WZAAAMA_YhAACYAACmAAAkA_chAACYAACwAABQA_wFA_pVA_ibAADyA_kZAAHgA_oHA_nXAABOAAGYAABQA_rDAAAIA_vHA_ubAAD4AAC4AABQAAC6BAlHBAIFA_1DAAAIBAHhBAAVA_5jAACYA__nA_8bAADEA_-XAABOAAGYAABuBAGbBADXAABoBAFjAACYAAGwAAC4AACmBAkjBAZVBAMXAABOBAOZAADmBAYpBAXnBAShAACYBAWDBAVlAAHAAAByAACmAABuAAB8BAbhAACYBAjbBAiZBAhDBAgpAAAuAAB8AACmAACsAACwAAC6AABQBCERBArVBAqbAADyAABaBBffBA0FBAvDAAAIBAzHBAybAAD4AABaAABUBBEjBA9HBA8bBA5DAAD6BA7BAAD0AABSAABaBBDXBBCDBBBBAAHqAABQAABUAADwBBYBBBRHBBKDBBJbAAD6AABaBBQbBBPZBBOXAAAMAAAkAACOAABaBBXDBBWXBBVhAACmAAFMAADwAABUBBeDBBdHBBcbAAD6AABaAABQAABSBCDbBB4jBBtHBBkFAAD4BBmDAAD6BBsXBBpZAAAMBBrhAACYAAFoAAAkBB3DBBwFAAAIBB2XBBzZAAAMBB1hAACYAAFoAADwAABUBB-FBB7HAAD4BB9DAAAIAABUBCCDBCBHAAD6AACgAAE0AABaBEEfBDZBBCgFBCJDAAAIBCfbBCeZBCTHBCOjAAC6BCQXAABoBCSlAAD8AADMBCdVBCWhAABMBCYXAABOBCajAAC6BCclAADQAADMAABUAAFKAABaBDEXBCtjBCkVAABOBCsbBCnDAAHqBCrHBCqZAAD2AAFKAABUAABaBCvVAABOBC7DBC6bBC3HBC2ZBC1dAACyAAFIAAFKBC5hAACmAAFMAABaBDDZBDCbBDBHBDAlAAD8AAFqAABUAABaAAAYBDYHBDXZBDWbBDJjAAD2BDRVBDOhBDNlAACuAADMBDQDAABYAACeBDVDBDUhAACmAAGIAAAkAABaAABCAADwBEDbBDqFBDdDAAAIBDpVBDgXAABOBDoZBDjjAADmBDnhBDmlAACuAADMAACiAABCAABSBECXBD3jBDuVAABOBD2HBD1DBD0ZBDzdAACyAAFIAAFKAABSAABQBEBZBD6VAABOBEAHBD_DBD-dAACyAAFIAABSAABQAAAWAACIAABaBE0bBEzZBEMVBEJjAADmBELXAABOAABIBEmHBETFBEQjAAEMBESXAABoAABIBEdjBEYDBEXhAACYAAFoBEcXBEbhAACYAAFoAAAkBElBBEkDBEjXBEidAACyAAFIAABIAAE0AAC6BEyDBEpFAAAIBExjBEwnBEvXBEuhAACYAAFoAADwAABuAACgAABUAAFKAABaBMTJBJejBHDFBGQXBFDTBE8fAABIBE-DAAEIBFABAACIBFChAAC8AACmBFLfBFGDAAHYBFIBAAC6BFKVAAGcAABSBFlbBFaVBFPDAAAkBFRRAADyBFThAAGIBFVHAABoBFZZBFYBAAEcAACmAAHQBFcHAABoBFgDBFfhAACeAAFoBFkBBFjhAAEeAAFoAABSBGJVBFoDAAAkBF8BBFvRBFsZAAAWBFulAAEWAAFYBFxZAAEcBF7nBF6lBF1hAAEeBF5HBF4pAAB-AAFWAAHQAAFSAAFUBGInBGHHBGClBGBpAAB-AAFWBGGRBGFZAADKAAFYAAFSAABgAAFUBGPhBGMBAAEeBGODAACeAABSAAFoBGuZBGfVBGebBGVRAADyBGXDAACOBGZBAAEcBGbTAAA2BGdHAAEMAAEQAABmBGtbBGiHAAEMBGoTBGlfAAE6BGnDAAFGAAEaBGsBBGrDAAACAAEaAAEQAABmBHCRBHBbBGyTAAFsBG4DBG1BAAACBG3HAAD6AAEQBG-BBG7VAADyBG9HAAA8AAEaBHAVAADyAABSAABmAAAGBI1XBHeTBHHfAABIBHJVAAA2BHRBBHMDAAACBHQbBHPHAABgAAAQAACCBHbbBHURAAFsBHWhAAC8BHaDBHZHAAA4AAAQAACmBHdhAAC8AAC-BH0fBHhVAAGcBHpDBHoHBHlbAAHUBHnBAAACAAGSAAAQBHzbBHyHBHxBBHuRAAA8BHwZAAD2AAF6AABSAAAQAACCBIkbBIHVBH4hAAGIBH8DBH7HAABYAAAQBH-RAADyBIGBBIFZBIEdBIDHAAHIAAAQAAHKAAHMAACmBIVBBIKDAAACBIUhBITHBIORAAA8BISZBIRdAAG0AAG2AAF6AAAQAAFoBIjDBIiHBIZRAAD6BIhlBIgnBIfhBIepAAHSAADiAAFoAADgAADaAAAQAABSBI0BBIxVBIsRBIpDAAACBIrhAAGIAAHOBIuDAAACBIwhAAGIAAHOBIzDAAACAACCAAGSBJdHBJcbBI9RBI6TAAFsBI8BAAA8AACIBJbZBJEfBJBTAAE6BJDBAAD2AACIBJQBBJHDAAACBJJTAABgBJPhBJOVBJNlAACuAAEYAAAkAAEABJWDBJVlBJUTAAA4AACIAADaBJaTBJZVAAA2AAAkAACIAAAGAABmAAAQBKkRBKHbBJiTAAFsBJkVAADyBJ6fBJrHBJoBAAA8BJqDAAD6AABSBJ5FBJ0DBJxXBJwnAAEOAAB2BJzBAAACAAEQBJ4XBJ3nAAEOAAB2AAEaAAAQBKABBJ9DAAACBJ_HAAA8AAG4BKGFBKFHBKEXAABoAABIAAEEAAC6BKVfBKMVBKLZAAHgAAB0BKQDBKPhAACkAADGBKUFBKThAACkAADGAACCBKjTBKYVAAA2BKeFBKdXBKcZAABCAAB0AABmBKiDBKhBAAACAAC6AACCAAHCBMSZBMRlBLMfBKpVAAEUBLJbBKsTAAFYBK2BBKvHAAD8BKxDAAACBK1FBK0XAAGeAAEaAAAQBLIDBLFFBLCXBLBnBK8HAABoBK-hAACkBLApAAHWAAB6AAB2BLEhAACkAAGIBLHhAACkAAEoAABSBLLhAACkAADGBL0TBLhBBLQVAAA2BLabBLTHAABgBLVDAAACBLZFBLYXAACIAAEaAAAQBLcDAAACBLgFBLfXAACIAABmAACCBLzFBLyHBLlVAAA2BLrbBLoXAABoBLqDAAA4AAGwBLxhBLwXBLvDAAEIAADoAABmAADGAAEEAAC6BMQbBMJBBL4DAAACBMCVBL7hAACuBMBFBMAHBL_XAABoAABIAAEKAACeBMIFBMHHBMGXAABoAABIAAG4AAE0BMPFBMOHBMNXAABoAABIAAEEAAC6AAHCAADIAADuBQXjBO8TBNBfBMyFBMZBAAC6BMvbBMiVBMdRAADyBMfXAABIBMhZAAE6AAAGBMkZAAE6BMmXAABIBMuRBMplAAE4BMtHBMsDAAD6AAFwAABQAAAGBMxXAABIAABmBM0XAABIBNAbBM3ZAAE6BM_RBM6VAADyBM-BBM9HAABgAAAQAABcAAAGAABmBOdFBN6RBNhbBNQHBNHVAADyBNJZAAAUBNLDAAD6BNNBAABgBNPXAABoAAFwBNSVAADyBNgBBNdDBNWXAACIBNYlAAEqBNaZAAEmBNchAACeAACuBNfXAACIAAEaAABQBNxVBNmBBNlXAACIAABmBNoZAAHgBNwHBNvXBNsDAAAkBNuhAAGIAACmAABmAABQBN1DBN0hAACeAACwBN5BBN4XAACIAABmAAC4BOUXBN9BAACIBOTHBOAbAABoBOKVBOJnBOIlBOFDAAAkBOHpAAB-AAB8AAByAABuBOShBORnBOQlBOPpAAB-AAB8AAByAABuAACwAABQBOcZBOXBAAEmBObHBOabAAEMAABmAABQAAAGBO7BBO6HBOxVBOmRBOjbAABeBOlnAABqAABuBOuXBOtnBOqDAABSBOshAAGIAAF-AABuBOwbAABgAABmBOzbAABgBO5hBO4XBO3DAACiAACCAABmAACwAAAQAABcBQWbBPbFBPaXBPBHAABoBPPVBPEDAAAkBPIfBPHBAAC6AABQBPKRAADyBPOnBPNhAADEAACaAABuBPTfBPSBAAC6AABQBPZDBPYnBPXhAACeAAFoAABuAABUAAA6BQVXBP2VBPrfBPqHBPhDAABYBPjhAAGIBPlRAADyBPpBBPoZAAD2AAFKAABcAAAQBPtRAADyBP1nBPwhAADEBP0DBPzHAABYAAAQAAF-AABuBQCfBQBDBQAHBP_BBP8ZAAD2BP-RAAD6AAFKAABcAAAQAAAgBQUDBQTBBQIRBQHHAAD6AAAQBQSnBQRZBQQHBQPhBQOdAABKAAFIAAFoAAAQAAFKAABuAABcAAAgAAA6AABaBRxfBQ8TBQnZBQkRBQdVAAHgBQhbBQgnAAFUAAB2BQjhAAHEAADGBQmlAAFYAADIBQ7bBQ6RBQrVAADyBQ1FBQyXBQvBAACIBQxHAABoAABQBQ0nAAFUAAB2BQ5DBQ4HAAD6AAAQAACOAADuAAB0BRcFBRbXBRabBRRRBRCVAADyBREHAABoBRQDBRPBBRIZAAAOBROdBRLhAACmBRNlAAGeAACuAAAcAABQAABUBRZZBRUHAABoBRYBBRXlAAGeAADIAABQAADuAABaAAA6BRwbBRnRBRgVAADyBRmDBRlBBRkHAAD6AAAQAABcAAAgBRvZBRulBRtHBRsBAAD8AABcAAAQAADIAADuAABaAAEGBgoVBY1DBVchBS7jBR4FAACeBR6XAAGIBSWbBSNTBR-fAAFoBSAHAABYBSCBAABSBSMJBSLNBSGRAAFsBSKZBSJlAACuAAGeAAAAAAAQAABQBSPHAABYBSVJBSUNBSTBAAFyAACIAAAQAADwBSyTBSZfAAFoBSxNBScBAABSBSwHBSvlBSgZAACuBSoJBSjRAADsBSnnBSmpAAGgAAGiAAGkBSupBStnBSsdAAF8AAGMAABuAAB8AAGeAABoAABmBS6JBS5NBS2fAAEGBS4BAAFyAACIAABmAABaBUlNBTYTBS_fAAFoBTNJBTCFAAAgBTGHBTFBAABSAAC6BTIXAAA6BTMbBTLBAABSAAC6AABoBTPBAABSBTXFBTWHBTTbAABYBTVXAAAkAAGYAABQAAC6BUKfBT9JBTcFAAF-BTqHBTfBAACmBThbAABYBTpZBToXBTlRAAAMBTnlAACuAAEqAACIAAEmBT4bBTtBAACmBT3ZBTwlAACuBTynAADEBT2XBT1RAAAMAAEuAACIAAEmBT8ZBT7BAACmAABgAAEMBUJbBUAHAABYBUGFBUDXAAAkBUFBAACmAABQBUIBAACmAABQAABaBUabBUPFBUOXAAAkAABIBUZZBUSHAABYBUYJBUXXBUWBAAFwAAC6AABIAACgAAE6BUkJBUjZBUiXBUfBAAFwBUhFAAAkAAC6AABIAAE6AABaBVBbBU6fBUpTAAFoBUvXBUsFAAAkBUuHAABYAAAQBU1RBUyHAABYBU0BAACmAAEQBU5ZBU4lAACuAADIAAAGBU8HAABYBVAFBU_nAADEAAB2AAAQBVPfBVOZBVFTAAFoBVHBAACmBVNJBVMFBVLXAAAkAABmAAGSAABaAAB0BVbTBVaZBVZJBVYXBVVFAAAkBVXBAABSAAC6AABmAAEGAAB0AAHCBXsjBWtfBV8TBVhFAAE0BVjXAABIBVtbBVmHAABYBVqRBVpnAAFUAAE8BVsZAAE6AAAABV7NBV6HBV5nBVyZAAE6BV0BAABSBV2JAAEGBV4dAAFaAAGMAAE8AABoAABmBWQFBWHbBWAHAABYBWCBAAC6BWGJBWFnAACQAAE8AABQBWPJBWKBAAC6BWMNAAEGBWOXAAAkAABmAABaBWgJBWTNAAEGBWfHBWYBBWXnAAF0AAE8BWeXBWdnBWcbAABYAAGSAAE8AACIAAAQBWoXBWnbBWkHAABYBWmBAAGwAABQAABaBWsHBWrbAABYAABaAADwBXTTBW8FBW7JBWyBAABSBW6HBW1bAABYBW3XAAAkBW5NAAAgAABmAAECAACkBW-BAABSBXSJBXRNBXQHBXDXAAA6BXJRBXGbAABWBXIlAADsAAGeBXPnBXOpBXNlAAGgAAGeAAE-AAE8AAECAABMAACkBXrJBXqbBXbFBXYZAACOBXanAACQAAE8BXdHAABYBXpXBXoNBXjRBXiBAAFwAAECBXnZBXmBAAFwAAECAAFgAAAQAAF4AAFiAACkBY0NBYJTBX4JBXxFAAAgBX3HBX0bAABYBX2XAAA6AAGEAACoBYIfBYDHBX8bAABYBX-BAABSBYCFBYBXAAAkAAGEAAEeBYHFBYGBAABSAABQAACoAACkBYpfBYeJBYVFBYOXAAAkBYQBAABcBYUHBYTbAABYAAGEAAGGBYdHBYaBBYZnAAF0AAE8BYcbAABYAAEsAACoBYiFBYhXAAAkAAC8BYoHBYnBBYmbAABYAABaAAEeAACoBYzJBYybBYtHAABYBYxFBYwBAABcAAECAACoAAFiAACkAACYBdxhBcCbBadFBZcfBY7TAAFoBZbHBY-XAABoBZIRBZBNAAD4BZHBBZEjAAC6BZGnAADEAAB2AACKBZUZBZLjAAEMBZNlAACuBZTNBZSBBZRJAABcAADMAAGAAADIBZaNBZZJBZYBAABcAAGCAABCAAAGAAA0BZ6BBZzJBZyHBZhTAABgBZjRAAA8BZrZBZmjAAEMBZoNAABcBZqlAACuAADIBZtNAABcBZxjBZwXAABoAAAGAADuAAA0BZ3TBZ2HAABgAAA0BZ5nAADEAABuBacHBaTjBaIRBZ_ZAAAUBaHJBaCXAABoBaENAAD4BaGpAADCAAAwAAACBaKXAABoBaMZAAEMBaSTBaRJBaQNAAGmAAAGAAACAAGCBabNBaaJBaXTAAGmBaZXAABoAABIAAACAAHqAAA0BbTjBaofBahTAAFoBajXAAGIBanJBamNAAEGAAAIAAEIBbEBBa3JBauRBatHAAA8AAA0BawXAAGIBa2ZBa1HBa0lAACuAAF2AAA0AAAOBa5XAAGIBa_RBa-TBa9HAABgAAA0AAEIBbDZBbClAACuAAByAAAOBbGXAAGIBbSJBbNRBbMNBbLlAADAAAGeAAAIBbRZBbQlAACuAADSAAAOAAACBbvfBbWTAAFoBbiRBbbJBbanAADEAACWBbhNBbgZBbfXAAAMAAEIAAFGAAAIBbuNBbtlBbmZAACuBbsJBbrXBbqpAADCAACSAAAOAAFGAAEyAAAIBcBBBcAJBb1RBb0HAAA8AAA0Bb_NBb-lBb5ZAACuBb9HBb8TAABgAAE6AAA0AAEyAAAIAAHYAAC6Bc8TBcFfAAFoBchjBcMBBcJXAAGIBcLFAAEoAAGWBcgJBcPXAAGIBcfFBceHBcdNBcYlBcXnBcWpAAGsAADWAADUBccRBcbZAADuAADYAADSAABmAAA0AAGWAAACBc1FBcwNBcrJBcmBAABcBcqHBcpXAAA6AAGuAAA0BcvBBcuXAACIAAGYAAACBc0BBczXAACIAABmAAHqBc7NBc6JBc5XAAA6AAGWAAHYAAAIBdwJBddNBdMfBdDFBdCBAABcAAEwBdFjAAEGBdLHBdKBBdJnAAF0AACWAAEwAAA0BdcBBdPFAABcBdTjBdSXAAGIAAGWBdbZBdWlAACuBdaRBdZXAAAMAABIAAEyAACUAAEwBdhjBdgXAAGIAABmBdvFBdufBdtZBdsBBdnlAACuBdrRBdqnAAEOAAB2AADIAAEwAAB0AAHCAAAIAABaBfhfBe4jBeVTBd2XAABIBeMbBeBRBeAHBd7BAABgBd9ZAAE6Bd_JAAFsAAACAAA0BeDZAAE6BeLNBeKFBeHBAAC6BeJJAAEGAAACAAAOAAAGBeUFBeTNBeQBAAC6BeSJAAEGAAACAABmAAGWBejJBeYNAAEGBeiFBebBAAC6BehXBegHBefbAABoAAEwAAA0AACKAAAIBezXBeybBexHBeoFAABoBewBBevNBesRAAD0BeuZAAD2AAFKAAAIAAACAAA0AABaBe3FBe2BAAC6AAACAAEIBfgFBffNBfMTBfDbBfCHBe_BAABgBfBJAAGmAAACAAA0BfHBBfGXAACIAAGEBfLJBfKXAAA6AAGEAAACBfWJBfPBAABcBfVHBfUXBfTbAABoAAEwAACiAAA0BfeBBfdbBfcXBfbHAABoAAA0AAC8AABaAAACAACYAACeBgbjBgaJBgZBBf4TBfvFBfuHBfpbAABgBfrXAACIBftNAABcAABmAAA0BfzXBfyNAAA6AAAIBf3HBf2bAABgAAGWAAA0BgGFBf_RBf-bBf9HAAA8AAA0AAFiBgFZBgEbBgDHAAEMAAA0AAFiAAFgBgYNBgNRBgMbBgLHAAA8AAA0AAFiBgXZBgWbBgVXBgUdBgTHAAFOAAA0AAFeAAEAAAFiAAFgAAAIAACmAACkBgnFBgmNBglJBgiTBghBAABcAACmBgkBAABcAACmAACkAACYAACeBoybBk5TBiMfBhtRBhGjBgvZAAE6BgxXAABIBhFNBg0JAAEGBg2lAADsBg-HBg5BAABgBg7FAAD4Bg9pAAFWAAGOBhEFBhDDBhChAACeAACuAAA0AAGaAABOBhqNBhVFBhKHAAD4BhMJAAFsBhOnAAFUBhUDBhThBhSBAACmAABQAAE8AAA0BhXnAAFUBhpDBhohBhbJAAFsBhdBAACmBhnZBhglAAFSBhmHBhjXAAAMBhlpAAFWAAGQAABQAAEcAAE8AACWBhsnAAFUAAB2BiLZBhwjAAE6BhylAAFYBiKNBh9FBh8XBh3HAABoBh5BAACIBh7JAAA6AABQAAGKBiJDBiIHBiHhBiCBAABgBiGdBiFXAABAAAGKAAAqAAFAAAEuAAEyAADIAADOBjiJBixNBiQRAAFsBiiFBiTBAABcBiVHAAGmBihDBighBiZXAAA6BifZBiedBidjAAAoAAGoAAAqAADOAAECAAA0BikXAAA6BiwDBivHBiuZBitdBiqjAAAoBisBAABgAAC6AAAqAADOAAGaAAAkBizRAAFsBjRjBjQXBi_FBi4HAABoBi6BAACIBi-DBi9hAACeAAECAAA0BjFBBjEDBjDHAABgAAAQAAAIBjPDBjOhBjNZBjMdBjLHAABKAAAQAAAqAADOAABMAAAIAABOBjhZBjaFBjZXBjWHAABoBjYBAACIAAEEAABOBjgDBjfBBjeHAABgAAAQAAC6AAAIAADOBkKBBj_jBjyRBjnHAABgBjxDBjsFBjrhAACeAACkBjwXBjvhAACiAACkAAGaAAA0Bj-ZBj1HAABgBj9DBj4FAAEmBj8XBj7hAACiAACkAAGaAAA0AADOBkJNBkCHAABgBkIFBkHhBkGXAACIAAGcAACkAACgAAEGBkkFBkjDBkWjBkVHBkQZAAEMBkURBkThAACeAACkAADOAABQBkiNBkbRBkaHAAD4AABQBkhhBkgnBkfXAAHcAAGcAABuAACkAAEGAAACBk4jBk3DBk2NBktRBkqZAADuBkslAADsAAEUBk1ZBk0HBkzhBkydAABKAAAqAACkAABQAADOAABcAAACAAC6BoxJBnKNBlxRBlYHBk_FAAD4BlBBAAA8BlNjBlEfAAEGBlMhBlLDBlIZAADuBlKlAADsAAFYAABSAAFoBlXfBlWDBlVhBlUXBlTZAAAMAAEmAACIAAEoAABSAAC6BlmfBlbjAAEGBlfFBleBAABcAABkBllDBlkhBljBAACmAABkAACoAAA0BlwBBlpFAABcBlvjBluhBltDAAFyAAA0AAFoAAFQAABkBnJZBmEFBl1BAABcBmDHBl4jAAEMBl6XAABoBmChBmBDBmAdBl_fAAF-AABIAAAqAABSAAGIAABkBmejBmTBBmIfAAEGBmSdBmRhBmMDAAFyBmQXBmPHAAFOAAA0AAAkAAFoAAAqBmdDBmcHBmbdBmYhAABKBmafAAEGAAFoAAAqAABkAABSBm-DBm1hBmuHBmtdBmoBBmlfAACmBmnXAAFOAABIBmsXBmrfAAEkAAC6AACIAAAqBm0BBmzdBmyfAACmAAFQAAAqAABkBm9HBm8fBm7BBm6lAAD8AAFAAAEoAAFoAACoBnIXBnHhBnGHBnFBBnEdAAFOAAAqAABSAAA0AACeAAAkAADOBoIjBntFBnWHBnPZAAEMBnVRBnSBAAA8BnUXAABoAABOAADOBnsBBnfRBnafAAC6BnehBndDAACeAAA0AAFoBnrZBnqXBnjfAAC6BnpdBnohBnnDAACeAAA0AAFoAAAqAABOAADOAABkBoHXBoGBBoFDBn4fBn3HBn0RAAA8Bn2ZAAD2AADOAAAQBoEhBn9RBn8HAAA8AAAQBoDZBoCdBoBHAABKAAAQAAAqAADOAAFoAAAIAAGUAABOBowfBoZRBoSFBoRXBoOHAABoBoQnAAEOAAB2AABOBoYDBoXBBoWHAAA8AAAQAAGUAAAIBovZBomFBolXBoeHAABoBokhBojBBoilAAGeAADIAABkAACYAABOBouDBotHBoshBorBAACmAAGUAACYAAAQAAAIAADOAAHiAAA2AABi"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 5, 9), (2, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

#print axioms checked_030

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model05394
