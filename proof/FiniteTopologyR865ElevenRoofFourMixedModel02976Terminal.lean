module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel02976MaskWindow011

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1408, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 258, 260, 328, 336, 513, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 272, 528, 544, 1040, 1056], [130], [132], [129], [260], [258], [516], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6168, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨204, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1541, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1737, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1635, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨9408, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨8713, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨6673, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101024, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨8867, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨107168, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199840, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨205984, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨266761, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨98473, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨364721, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨464032, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨199690, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨267456, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨398336, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨9228, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨196614, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨330758, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨266418, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨267430, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨332806, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303616, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨434, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5140, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17574, ⟨[(3,6), (4,6), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨99846, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨402432, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3264, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨104978, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165376, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨198147, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨393228, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1117190, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2569, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨592902, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨203794, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1182720, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨658432, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨297472, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨299520, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨166592, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1083904, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨559616, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨3084, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199363, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1116675, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨592387, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨267276, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨296460, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨394761, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨196704, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨393408, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327840, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨18456, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨397632, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨468, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332064, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨3238, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨306, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25620, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17428, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2106388, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163845, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3145752, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179660, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655380, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228244, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3962880, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5414, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨1081617, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17548, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨1097745, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299025, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8977, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25105, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202016, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295075, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨408, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1048856, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589842, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162706, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114122, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨5440, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99936, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1114220, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨589940, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162804, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082892, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨558612, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131476, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081353, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557073, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129937, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9492, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98405, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨100276, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6442, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨393322, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115360, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨101541, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨107685, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨115877, ⟨[(3,6), (4,6), (0,7), (2,7), (1,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1114272, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨592032, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨327690, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1179840, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228416, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨17033, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨561664, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨172736, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨2130057, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨164041, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨625957, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨655576, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4625, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨527680, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨168664, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327788, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨330243, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨6947, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨163939, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨559267, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17059, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨181411, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨166412, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨24600, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168468, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨180756, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172556, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨16913, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332291, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2001, ⟨[(3,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6322, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081507, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨173219, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨168977, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨167075, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1181347, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2097330, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656913, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114865, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2295473, ⟨[(3,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2723, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2131596, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨2162848, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨100012, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2229897, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨198313, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨173065, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨16536, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166921, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨527173, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨660480, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨5336, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181193, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨590008, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1083072, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨558808, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2097304, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103096, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102930, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196810, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨205834, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨527654, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨203557, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨296640, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨2131648, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨2162826, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨5516, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨557449, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558988, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨2228364, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨655756, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨5001, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨180876, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨168844, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨659973, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨107018, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201912, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201746, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214154, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨196780, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨526865, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671884, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1873, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795153, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨853617, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591882, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨17522, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917618, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨836096, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3178, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨6356, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181265, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526548, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨331794, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8472, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3416, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101481, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393620, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179924, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172820, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393382, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨295109, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨266949, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨198449, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2229777, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081541, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨559301, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2757, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17728, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨214034, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105368, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9322, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1179754, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨655474, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5234, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228338, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104625, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105076, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨820850, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170313, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114386, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201539, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨526514, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4899, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1083156, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6476, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨296614, ⟨[(1,7), (2,7), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨203052, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨300037, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨166506, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨100874, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨168562, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨180850, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨527380, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103537, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104745, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨327878, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨397332, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202932, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107625, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115825, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329321, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨657574, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1115753, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨591473, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2164337, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296554, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨170193, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657925, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨2961, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166804, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591980, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨100972, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨395781, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨115218, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131570, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082986, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨558706, ⟨[(1,7), (4,7), (1,8), (2,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172650, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨297989, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨170816, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨105248, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨657420, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BrWJAzhHATYPAFTFADMVABXjAAINAAAIAA0TAALfAABQAANBAAAKAAPXAABuAAlhAASDAAA2AAUbAAA0AAWZAABEAAYrAACeAAadAACSAAcRAAC0AAeLAAGIAAglAABWAAinAACcAAkpAACaAACgAAnRAAC0AApdAACSAArrAACeAAtlAABWAAvZAABEAAzDAAyLAAAMAACKAAAeAA2XAABuAA4lAABWABWfAA7BAACWABJhAA-DAAA2ABArAACeABCRAAC0ABEdAACSABGLAAGIABIZAABEAAEMABLRAAC0ABNdAACSABPrAACeABVDABSZAABEABULAAAMAACKAAEKAABkABZNAAAIABbXAABuACtfAB8TABfBAAAKABxhABiDAABIABkLAAFAABmbAAA0ABorAADOABqZAABEABsdAACSABuRAAC0ABwlAAB4AACGABzRAAC0AB1rAADOAB3dAACSAB5lAAB4AB7ZAABEAACGACOBAB_rAADUACBdAACSACDRAAC0ACFlAABSACLhACILAAAmACKZAABEAACGACNZAABEAACGACeDACRLAAAMACdhACUrAAC8ACWdAACSACYRAAC0ACalAADuACcZAABEAACGAAB8ACgRAAC0ACidAACSACkZAABEACshACrLACorAAE-ACqlAACAAACGAAEMAAHcADHTACwdAACSACyRAAC0AC0rAAFaAC2ZAABEADAhAC_lAC6DAADuAC8LAACAAC-BAAAKAAEOAACGADCBAAAKADGLADFDAAAMAAAeAAB8ADJRAAC0ADLZAABEAAIqAD0jADPNAAAIADRRAAC0ADTnAACcADVrAACeADfTADcfADZBAACWADbdAAEcAAHCADedAAFIAAHCADtfADiBAACWADoDADlhAAA2ADndAAFIAAHCADsXADrZAAAAAADAAAEEADvlAABWADzXADyZAAAAAABmAABkAEqXAELBAD4TAABaAEKfAD7NAAAIAEFLAD-DAAAMAEAhAAAmAECRAAC0AEEZAAAAAADAAEHRAAC0AEJZAAAAAADAAABQAEjhAEWLAEPDAAAMAERNAAAIAETnAAACAEVZAAAAAAFOAEcDAEZnAAACAEbZAAAAAAFOAEeNAAAIAEgRAAC0AEiZAAAAAADAAElNAAAIAEnRAAC0AEpZAAAAAADAAEsRAAC0AFSlAFDhAEwDAADuAEyLAACAAE8BAE1fAABSAE7TAE4dAAD0AE6NAAAIAAHCAABQAE-NAAAIAFCTAFBnAAAEAABiAAAQAFNBAFGfAABSAFMTAFJdAAD0AFLNAAAIAAHCAABQAFPNAAAIAFRnAAAEAABiAAAuAL_BAISTAGPfAFuDAFZLAAAMAFbhAAAeAFhVAFeNAAAOAFgjAABQAAB8AFjXAABaAFllAABSAFtjAFoRAAC0AFqdAAD0AFsNAAD8AAHCAAAuAGCVAFxNAAAOAFzjAABQAF1XAABaAF3dAAD0AF5lAABSAF7RAAC0AF9rAADUAGBLAGAhAAAmAAA2AAAGAGEXAABaAGGlAABSAGOjAGJRAAC0AGLNAAD8AGNdAAD0AAHCAAAuAHPDAGSLAAAMAGUXAABaAG4VAGnjAGYNAAAOAGahAABUAGcbAAAUAGerAAFCAGgZAAECAGidAAD0AGklAAB6AGmRAAC0AACKAGpRAAC0AGrdAAD0AG1hAGurAAC8AGwlAADuAGyNAAAOAG0ZAAECAACGAG3NAAAOAAB8AG6RAAC0AG8dAAD0AHIjAHHNAHAhAAFgAHCrAADyAHElAAB-AHGZAAECAACKAAHCAHOlAHLhAADuAHNZAAAkAACwAAAuAH5VAHSNAAAOAHojAHVXAABaAHXbAAAUAHZrAAFCAHbZAAECAHddAAD0AHnLAHghAAFEAHilAAB6AHkpAAFSAHmnAAE0AACgAAAGAHqdAAD0AHsRAAC0AHuXAABaAH4LAH3hAHyrAAE-AH0lAACAAH2ZAAECAACGAAA2AAAGAH7XAABaAH9RAAC0AH_dAAD0AINjAIMNAIDlAAB-AILhAIGrAADyAIILAAB8AIKZAAECAACiAAA4AAHCAIRlAIQnAAAEAABiAAAuAKKfAI_DAIWLAAAMAIYhAAAeAIarAADUAIcRAAC0AIujAIpVAIgNAAD8AIiXAAFKAIklAABSAImdAAFIAIoZAAEsAACKAIrNAAD8AItdAAFIAAHCAI4VAI3NAIydAACEAI0ZAAFQAI2lAABSAACKAAB8AI-ZAI7XAAAAAI9lAABSAAAuAACwAJBrAADUAJ1VAJajAJFNAAD8AJHXAAFKAJJlAABSAJLdAAFIAJNRAAC0AJZLAJQhAAAmAJSZAAEsAJUbAAFGAJWnAADSAJYpAADQAACgAAAGAJwNAJdRAAC0AJfdAACEAJvhAJiLAAAmAJkZAAFQAJmnAADSAJoXAABMAJqbAAASAJslAABSAJupAADQAACgAAA2AJ0LAJzhAAAmAAA2AAAGAJ3RAAC0AJ5lAABSAKBXAJ8ZAAAAAKAjAJ_NAAD8AADAAAAyAKJjAKENAAD8AKIhAKHLAAAmAAAGAAA4AAAuALKDAKNLAAAMAKhhAKeXAKXVAKSjAAAsAKUnAAACAKWZAAAAAAD2AKZnAAACAKbrAAC8AKdZAAAAAAD2AKglAADuAABkAK1XAKsVAKlNAABMAKrjAKolAAAuAKqZAAAAAABmAAB8AK0jAKzNAKwlAAB-AKyZAAAAAABmAADCAABQALJlALANAK5jAAB-AK_VAK8RAAC0AK-ZAAAwAAIsAABQALCRAAC0ALIVALHZALGjAAAyAAB8AAIsAADCAABkALmXALfVALONAABMALWjALRnAAACALTlAAAuALVZAAAAAABmALeLALdhALanAAACALcZAAAAAAD2AAA2AAAGALlhALinAAACALkZAAAAAAD2AABIAL6VAL5lALyNALrjAAB-ALtRAAC0ALvZAAAwALxnAAAEAABsAL4LAL1hAACAAL3nAAAEAABsAAAGAABkAL-lAL9nAAAEAABsAABkAPZDANchAMDLAAAMAMxjAMiVAMHNAAFgAMJXAAAsAMLrAAC8AMNdAAFIAMPlAADuAMbTAMSRAAC0AMUZAAGEAMWbAAFiAMYnAAC6AMapAAC-AACgAMhfAMeRAAC0AMgnAAC6AAFMAABkAMkrAAC8AMmNAAFgAMoRAAC0AMuXAMrnAAACAMtdAACCAAHCAMwnAAC6AAEEAM_XAM0nAAACAM2ZAAAAAM-VAM5rAAC8AM9TAM8fAAHuAACWAAF-AAFOANZVANCrAAC8ANWTANVfANGlAADuANIdAAFIANKRAAC0ANMZAAFeANUNANPbAAASANRnAAC6ANTpAAC-AACgAACGAACWANYlAADuAAIcANblAADuAAAuANeLAAAMAOqNAOJVAN2jANjXAABMANllAAB-ANnRAAC0ANvTANqfAABQANsrAADyANuZAAFQAACKAN1fANyrAADyAN0ZAAFQAACKAABkAN4XAABMAOETAODfAN8lAAFoAN-RAAC0AOArAAFaAOCZAAFQAACKAACWAOGZAAFQAOIRAAC0AAFmAOdjAOMrAADyAOOlAAB-AOYfAOXTAOSXAABoAOURAAC0AOWZAAEGAACKAAAKAOcXAObZAAAAAAHqAAIoAOlXAOgZAAAAAOklAOjnAAACAAFOAAAyAOplAOonAAAEAABiAAAuAOsRAAC0AO-XAO7VAO6jAOxlAAAuAOznAAACAO1dAACCAO5fAO4ZAAAAAACKAADaAAB8AO9ZAAAAAADAAPSVAPRjAPQfAPHlAPETAABQAPGnAAAEAAFMAPJrAAFaAPPZAPMTAABQAPOnAAFOAAFMAACKAADaAAB8APYjAPXfAPWdAAFIAAHCAADaAAB8AR7VAQiNAP_jAPeXAABMAPglAAB-AP2TAPjfAABQAPlrAADyAPnRAAC0AP1hAPqLAAB8APsdAACEAPuZAAFQAPwbAAASAPynAAEAAP0pAADwAACgAAAeAP-hAP5LAAB8AP7RAAC0AP9ZAAFQAAEMAAEKAQBXAABMAQZTAQYfAQFlAAFoAQHdAACEAQJrAAFaAQLRAAC0AQXhAQOLAADCAQQZAAFQAQSbAAASAQUnAAFYAQWpAAFWAACgAAA2AACWAQhhAQglAQdZAAAwAQfnAAAEAAF-AAIcAAA2ARejAQ5XAQ4LAQnhAAAgAQpnAAACAQrlAAAuAQtdAACCAQ3fAQwpAABgAQyRAAC0AQ0TAABQAQ2ZAAAAAAEiAAAeAAAGARVhARULAQ9lAACAARLTARAbAAAiARCZAAGCARErAAE-ARGdAAFIARIpAADqARKnAAFUAACgARTfAROrAAE-ARQRAAC0ARSnAAFUAAFMAABkAAAGARZTARYfAABQAAAeARdlARcnAAAEAAB0AAEKAR6hAR5LARinAAFUAR0TARzfARmXAAAYARobAAAcARqrAAE-ARsZAAFcARudAADiARwRAAC0ARylAACAAACGAACWAR4XAR3ZAAAAAAF-AAISAAAGAAA2AS9jAScNASThASALAAB8ASCRAAC0ASSTASJfASGXAABoASInAAEAAAFkASLrAADyASPXASOZAAAAAACiASRlAAB-AAIoAAAKASZXASYTASXfAABoAAAeAAAKASblAAB-AAA4ASqhASpLASgRAAC0ASmXASjnAAACASldAACCAAHCASonAAFUAAEEAAAGAS0XASzTASyfASvZAAAAASxRAAC0AADAAAAeAAAKAS8TAS3RAAC0AS7lAS6nAAAEAABcAAA4AAAKATLXATKhATFLATCnAAACATEZAAAAAAFOATHZAAAAATJRAAC0AACiAAA2ATXhATWlATPLAACAATVTATSRAAC0ATUnAAAEAABiAAAKAAAuAAA2AnGVAZrFAU8jATdXAABuAUPTATgfAABQATiBAAAKAT6DATlhAAA2AT3LAToNAAAGATqbAAA0ATsZAABEATupAACaATwlAABWATydAACSAT0nAACcAT2rAACeAACgAT5lAABWAACAAT8lAABWAUOLAT_bAAA0AUBpAACaAUNhAUENAAB8AUGZAABEAUIdAACSAUKnAACcAUMrAACeAACgAAAeAACyAURlAABWAU7fAUUBAACWAUoDAUXhAAA2AUnLAUaNAAAGAUcbAAA0AUepAACaAUgZAABEAUidAACSAUknAACcAUmrAACeAACgAACAAU6LAUrbAAA0AU5hAUuNAAB8AUwpAACaAUyZAABEAU0dAACSAU2nAACcAU4rAACeAACgAAEKAAE6AABkAU-XAABuAXCTAVBBAAAKAVrfAVElAAB4AVqNAVXLAVIDAAAGAVKbAAA0AVMpAADKAVOZAABEAVQhAADCAVSdAACSAVUnAADMAVWrAADOAACgAVphAVabAAA0AVcDAABIAVeRAAC4AVgZAABEAVipAADKAVkdAACSAVmnAADMAVorAADOAACgAACAAAB-AWjNAWCLAVvDAAAGAVxbAAA0AWBhAV0RAAC4AV2lAAEIAV4pAADEAV6ZAABEAV8dAACSAV-nAADGAWArAADIAACgAAAeAWEbAAA0AWchAWTDAWIZAABEAWKpAAC-AWMdAACSAWOlAADuAWQnAAC6AWSrAAC8AACgAWVRAAC4AWblAWYZAABEAWanAAAEAAEQAACyAWilAWfRAAC4AWhnAAAEAADsAACAAWlbAAA0AW3DAWqhAWplAADuAAB-AW2LAWtZAABEAW1lAW0pAWxRAACOAWzrAACYAADyAADwAAB-AAB8AXBLAXAlAW7ZAABEAW_pAW-rAACYAADyAADwAAB-AAEOAZMfAXxBAXuNAXbhAXILAADaAXKRAAC4AXMlAABSAXObAAA0AXQpAADQAXSDAAAeAXUZAABEAXWdAACSAXYnAADSAXarAADUAACgAXdRAAC4AXflAABSAXtLAXibAAA0AXkdAACSAXmZAABEAXopAADQAXqnAADSAXsrAADUAACgAACAAXwlAABSAAB-AYjDAYQNAX1LAAAGAYFhAX4bAAA0AX6ZAABEAX8pAAC-AX-dAACSAYAlAADuAYCnAAC6AYErAAC8AACgAYHbAAA0AYJRAAC4AYPlAYMZAABEAYOnAAAEAADsAACAAYUhAYTlAADuAAB-AYWbAAA0AYiLAYZZAABEAYhlAYgpAYdRAACOAYfrAACYAADyAADwAAB-AAB8AYlbAAA0AZLLAZANAY3hAYqRAAC4AYslAAEIAYupAADEAYwZAABEAYydAACSAY0nAADGAY2rAADIAACgAY5ZAABEAY_lAY8RAAC4AY-nAAAEAAB0AAEKAZKlAZDZAABEAZJhAZIpAZHrAACYAADyAADwAABwAAB-AAAaAZqNAZbLAZQDAAAGAZSbAAA0AZalAZVhAAEIAZXZAABEAZZnAAAEAABsAABAAZphAZebAAA0AZolAZhDAADuAZnBAZkZAABEAZmnAAAEAABsAAAaAABAAAAYAABoAf9BAccTAa3jAZwfAABQAZyXAABaAaUhAZ1DAABUAZ3bAAAUAZ5ZAAECAaHNAZ8LAAB8AZ-pAAFSAaAdAAEgAaClAAB6AaEnAAE0AaGrAAG6AACgAaJpAAFSAaLlAAB6AaTLAaOdAAEgAaQnAAE0AaSrAAG6AACgAAAGAaWlAAB6Aa2LAaZbAAAUAapNAacDAAAQAaeRAAGOAagZAAECAaipAAFSAakdAAEgAamnAAE0AaorAAG6AACgAarpAAFSAatZAAECAa1DAawdAAEgAaynAAE0Aa0rAAG6AACgAAH6AACAAa5XAABaAcDNAbULAa9DAAAQAbBfAbAhAADCAAA2AbDbAAAUAbThAbGlAAIEAbIRAAGOAbKpAAIIAbMZAAECAbOdAAEgAbQnAAIKAbSrAAIMAACgAAA2Ab4hAbpDAbYfAAAeAbaRAAGOAbclAADuAbebAAAUAbgpAAC-AbiZAAECAbkdAAEgAbmnAAC6AborAAC8AACgAbrbAAAUAbvfAbulAABSAAGyAbxRAAGOAb3lAb0ZAAAkAb2nAAAEAAIGAAGyAcClAb7fAABSAb9bAAAUAb_RAAGOAcBnAAAEAADsAACAAcblAcGfAABSAcIbAAAUAcShAcLDAADuAcNZAAAkAcRpAcQrAACYAADyAADwAcaLAcVZAAAkAcZpAcYrAACYAADyAADwAAB8AAB-AeWfAdPjAcgXAAFKAcyhAcjDAAAeAclZAAEsAcnbAAFGAcppAADQAcrdAAGgActlAABSAcvnAADSAcxrAADUAACgAc0lAABSAdOLAc3pAADQAc5bAAFGAdFDAc8NAAEOAc-ZAAEsAdAdAAGgAdCnAADSAdErAADUAACgAdHZAAEsAdJdAAGgAdLnAADSAdNrAADUAACgAACAAd_hAdSDAAAeAd8NAdnRAdWXAAGoAdYpAACkAdalAABSAdmLAddbAAGmAdfZAADAAdhdAAHCAdjnAADSAdlrAADUAACgAAGyAd5LAdqXAAGqAdsbAAIAAdulAABSAdwpAADQAdyZAAH2Ad0dAAICAd2nAADSAd4rAADUAACgAd7lAABSAAGyAd-pAADQAADwAeBpAADQAeVNAeULAeTDAeGXAAGcAeIbAAHIAeKZAAHOAeMdAAGWAeOlAABSAeQnAADSAeSrAADUAACgAAA2AADqAADwAfeXAetjAemDAebhAAAsAejLAeeNAAGcAeglAAAuAeiZAAAAAABmAellAAAuAACAAeolAAAuAeqnAAACAesZAAAAAABmAfJNAewRAAGoAe-DAe3hAe0nAAACAe2ZAAAAAAD2Ae5LAAGcAe9lAe8dAACCAADiAACAAfElAfBnAAACAfDZAAAAAAD2AfILAfHZAAAAAABmAAGyAfdlAfUhAfNDAADuAfTbAfQnAAACAfSrAAHGAADyAAD4AfcLAfbbAfYnAAACAfarAAHGAADyAAD4AAB8AAB-Af8lAfthAfiDAADuAfojAflZAAAyAfnnAAAEAABsAfsNAfrnAAAEAABsAABoAf7LAfyjAfxnAAAEAABsAf6NAf5DAf2RAACOAf4nAAAEAABsAAA2AABoAAAYAABkAkHDAhQhAgpjAgCXAAAsAgiNAgFLAAB8AgHlAADuAgJbAAFiAgVTAgMZAAGEAgOpAAC-AgQdAAHEAgSnAAC6AgUrAAC8AACgAghfAgYpAAC-AgaZAAGEAgcdAAHEAgenAAC6AggrAAC8AACgAABAAgklAADuAgofAgnTAABQAAHAAAG0AhNNAg2XAgtRAAGoAg1fAgwTAAHuAgynAAACAg0ZAAAAAAF-AACWAhKTAhJfAg6LAADCAg8lAADuAg-bAAGAAhApAAC-AhCZAAFeAhEdAAIeAhGnAAC6AhIrAAC8AACgAACWAhMlAADuAAIcAhPlAADuAAB-AjULAibNAh6jAhVXAAGcAhXlAADgAhpTAhafAABQAhcRAACOAhebAAHIAhgZAAHOAhipAAHKAhkdAAGWAhmnAAHMAhorAAHQAACgAh5fAhsRAACOAhubAAHIAhwZAAHOAhypAAHKAh0dAAGWAh2nAAHMAh4rAAHQAACgAABkAh8XAAGcAiQTAiPfAiAlAAIOAiCRAACOAiEbAAHIAiGZAAHOAiIpAAIiAiKdAAGWAiMnAAIkAiOrAAIgAACgAACWAiafAiTRAACOAiVbAAHIAiZnAiYlAAAEAAIcAAISAACWAi1jAiqXAiflAAAuAipfAiinAAACAikRAACOAimTAABQAioZAAAAAAG2AAG0Ai0TAitfAABQAizlAiwbAABKAiynAAAEAAG-AAG0AAHAAjDXAjCfAjBlAi6TAABkAi8nAAACAi-RAACOAjAZAAAAAAF-AAB-AACWAjTTAjSfAjRlAjIbAABAAjKnAAAEAjQpAjNRAACOAjPrAACYAADyAADwAAB-AACWAAHAAjoXAjZjAjYlAAAuAACAAjnNAjcRAAGoAjmfAjllAjgTAABkAjinAAACAjkZAAAAAAF-AACAAACWAAB8Aj0fAjzlAjwjAjtTAABQAjvnAAAEAADsAjynAAAEAADsAACAAkGTAkFNAkElAkDjAkARAj7ZAAAyAj9bAABKAj_pAAC2AADqAkCnAAAEAADsAACWAACAAADaAAAYAlVXAkwjAkLlAAAuAkhfAkOTAABQAkYLAkRZAAAAAkXNAkURAAGoAkWhAAB8AAEiAAG2AkaZAAAAAkghAkfNAkeRAAGoAAHgAAAGAACAAkvLAkuNAklRAAGoAknnAAACAkrTAkqhAAB8AAAeAktZAAAAAABmAAG0AACyAlINAkzRAAGoAlHfAk-TAk3lAABkAk9LAk6nAAACAk8hAADCAAA2AAGyAlELAlBnAAACAlDZAAAAAAF-AlGZAAAAAAHgAACWAlUfAlTlAlMTAABkAlSLAlPnAAACAlRZAAAAAAF-AAAGAAB-AACWAmfTAl2fAlZjAABQAlplAlcnAAAEAloLAlfbAABAAljNAlihAADCAAA2AlnpAlmrAACYAADyAADwAAIGAl1NAl0LAlxRAlubAAGmAlwhAADCAAA2AlzhAADCAAA2AAGyAAB-AmMLAmLjAmENAmBRAl8ZAADAAl-bAAGmAmAhAAB8AAAeAmDhAAB8AAAeAmKlAmHbAABKAmJnAAAEAAG-AAG0AACWAmeNAmdhAmcjAmblAmYRAmTZAAAyAmVbAABKAmXpAAC2AAEoAmanAAAEAAEQAACyAACWAAAeAAAGAnFLAmwjAmplAmknAAAEAmoNAmnhAAB8AAB0AAHAAmvfAmuhAmtNAAB8AAHAAAEKAABkAnENAnDfAnChAm9RAm2ZAADAAm8nAm5bAAGmAm7lAAAEAAIcAAF-AnBnAnAlAAAEAAIcAAISAAA2AACWAAHAAAE6AwKjAqRFApwNAoPLAnMDAAAGAnqBAnPfAACWAnhTAnSXAABaAnUbAAAUAnWlAABWAnYpAACaAnanAACcAncrAACeAneZAAECAngdAAEgAACgAnjlAABWAnpXAnmnAAACAnoZAAAAAABmAABkAnshAAB8An6XAnvnAAACAn5fAnyTAAEWAn0RAAC4An2ZAAAAAn4lAABWAAEiAAAeAoMTAoLfAn-bAAEeAoAlAABWAoCpAACaAoEZAAEaAoGdAAEcAoInAACcAoKrAACeAACgAAAeAoOlAABWAAEKApJTAooBAoTfAACWAoVXAABaAoXlAABWAonhAoabAAAUAocpAACaAoeDAAA2AogZAAECAoidAAEgAoknAACcAomrAACeAACgAACAApAfAorXAAEWAo9hAouDAAA2AowbAAEeAoylAABWAo0pAACaAo2ZAAEaAo4dAAEcAo6nAACcAo8rAACeAACgAo_lAABWAACAApGhApDDAAA2ApFpAACaAAEoApIlAABWAACAAphhApMDAAA2ApYBApPfAACWApRlAABWApXXApUnAAACApWZAAAAAABmAABkApgXApbnAAACApdRAAC4ApfZAAAAAAHgAAE6AprfApkBAACWApoXApnlAABWAACAApqlAABWAACAApvXApulAABWAACAAAAYAp-TAp9XAp0BAABaAp2fAAEWAp4nAAACAp6pAACaAp8dAACCAACEAABMAqOfAqBBAACWAqNXAqEnAAACAqKRAqHpAACaAqJbAAGmAAASAqMdAACCAACEAABMAqQlAABWAAFoAtbBArmTAqVXAABaArNDAqgfAqZhAAAeAqfNAqcLAAEOAqelAABSAACAAABMArMNAqzLAqklAADgAqmbAAAUAqohAAB8AqqpAAHKAqsZAAECAqudAAEgAqwnAAHMAqyrAAHQAACgArDhAq2bAAAUAq4ZAAECAq6pAAC-Aq8lAADuAq-dAAEgArAnAAC6ArCrAAC8AACgArFbAAAUArLlArIZAAAkArKnAAAEAADsAACAAABMArdlArQbAAAUArSfAABSArcNArbLArWZAAAkArYhAAB8AranAAAEAABcAACMAAASArlLArkNArhbAAAUArjhAAB8AAA4AABMAACMAsYfAr9DArqhAAAeArwNArtLAAEOArvpAADQAADqArypAADQAr8XAr1lAABSAr7LAr4RAACOAr6dAACCAACEAACAAABMAsPXAsAlAABSAsMNAsDpAADQAsJLAsGZAAAAAsIhAAB8AAA-AsLZAAAAAAA8AsOZAAAAAAAwAsXNAsWLAsTpAADQAsVhAAB8AABYAACMAABMAtMNAs3DAskLAsdlAADgAsjXAsgnAAACAsiZAAAAAABmAABkAsuhAsnlAADuAstXAsqnAAACAssZAAAAAABmAABkAs2XAs1lAs0bAszdAACCAADiAAAcAACAAAAYAtFXAtAlAs_hAs8ZAAAAAs-nAAACAAD2AABIAtELAtDZAAAAAABmAAHmAtLLAtKlAtJhAAB8AABIAABkAACMAtaXAtZlAtUhAtRDAADuAtTdAACCAACEAtYLAtXdAACCAACEAADCAAFoAABMAvPDAuwNAt7LAtghAAB8AtilAADgAt6TAtzfAtmXAAHsAtobAAImAtqpAAHKAtsZAAHwAtudAAHyAtwnAAHMAtyrAAHQAACgAt5XAt2RAACOAt4ZAAAAAAHqAAIoAAAKAubhAt-lAADuAuKXAuJTAuCfAAHuAuEnAAACAuGpAAC-AuIZAAAAAAHqAAAKAuafAuZTAuObAAGAAuQpAAC-AuSZAAFeAuUdAAIeAuWnAAC6AuYrAAC8AACgAAAKAAIoAupfAuiXAuhTAuglAABkAACAAAAKAuolAunTAumnAAAEAADsAAAKAACAAuvXAuubAutdAACCAADoAADmAADkAu6hAu5XAu4TAu1fAAHuAu3lAADuAAG0AAAKAABMAvEfAvDXAvCTAu_lAABkAvBZAAAAAAAwAAAKAABMAvOXAvNLAvMlAvJRAACOAvLdAACCAACEAAG0AADaAABMAv1LAvmNAvThAAB8AvdXAvcTAvbfAvYlAABkAvaZAAAAAAA-AAAeAAAKAvlTAvklAvjfAvinAAAEAABcAAAeAAA4AAAKAv0XAvvfAvuTAvrlAABkAvtZAAAAAAAwAAAKAvzlAvydAACCAACEAAG0AABMAwJXAwITAv9fAv6lAABkAv8ZAAAAAAA8AwHNAwGhAwBZAAAAAwFlAwEdAACCAABGAAA8AAAeAAAGAAAKAACMAymXAxPTAwOBAABaAwUfAwRlAABkAwTZAAAAAAAyAw-NAwphAwcDAwZnAAACAwbZAAAAAAFOAwkLAwjFAwgnAAACAwiZAAAAAAFOAACWAwolAwndAACCAAEUAACyAwzLAwyFAwtRAAC4AwvZAAAAAwxnAAACAAFOAACWAw9lAw8FAw7bAw4RAAC4Aw6ZAAAAAACwAAAiAACWAACAAxOlAxJDAxChAADuAxILAxFRAACOAxHdAACCAACEAAB8AxNLAxMdAACCAACEAAEOAAB-AyRNAxyhAxXDAxUnAAACAxWZAAAAAAFOAxxfAxkBAxblAABSAxhFAxenAAACAxgZAAAAAAAyAxjZAAAAAAAyAxwFAxrLAxonAAACAxqZAAAAAAFOAxtZAAAAAxvRAAC4AAHgAAAKAABQAyCLAyBfAx6BAx3ZAAAAAx5nAAACAAFOAx8ZAAAAAyADAx_FAAAGAAAKAABUAABQAyQfAyHBAyGlAABSAACAAyJZAAAAAyPlAyODAyNnAAACAAFOAABUAAAqAABQAylfAyklAyVBAABSAyfDAyYhAADuAyeLAybRAACOAyddAACCAACEAAB8AyjLAyidAACCAACEAAAQAAB-AABQAzgNAzDhAzClAyrDAADuAy1BAyufAABSAy0TAyxbAAAUAyznAAAEAABiAABQAy7LAy4FAAEIAy6nAAAEAABiAzBTAzAfAy_nAAAEAABiAAEuAAE6AAAuAzfLAzSBAzRlAzIfAABSAzQTAzLbAAAUAzNZAAAkAzPnAAAEAABiAABQAAAuAzYFAzXlAzWnAAAEAABiAAAuAzeTAzdlAzcnAAAEAABiAAAuAAAKAAAgAABMBThFBBeVA6BBAzmTAAAKA16fAzpjAACWA0hNA0GPAz3LAzuhAADaAzwDAAAGAzyXAABMAz0RAACIAz2lAAG0AADuAz5RAACIAz7XAABMAz9ZAABEAz_dAACEA0FDA0ChAAAeA0ElAAG0AACKAADeA0MhA0JDAAAeA0LLAADaAAAMA0YLA0PDAAAGA0RRAAC4A0XlA0UZAABEA0WrAADUAAFsAADuA0aRAAC4A0glA0dZAABEA0frAADUAAE-AACAA09DA0khAAAeA08LA0zPA0oRAABCA0qZAABEA0sXAACMA0udAABGA0wrAADUA0ylAACyAACGA01RAACOA07lA04ZAABEA06rAADUAADyAAB-AAB8A1tPA1chA1RLA1CdAACSA1EXAADkA1GZAABEA1IrAADUA1KbAADmA1MlAACAA1OpAADqA1QnAADSAACgA1blA1UZAABEA1WXAAIoA1aRA1ZpAACkAAHKAADeAADgA1slA1fZAABEA1hXAAIoA1rpA1kdAACSA1mRAACkA1qLA1pnAADSAAGUAAB8AAC-AADuA15hA14lA1xZAABEA13pA10dAACSA12rAADUAADyAADwAAB-AAFgA38DA2tjA1-hAAA2A2SLA2BNAAAGA2JXA2EnAABiA2GlAAAuA2IZAABEAABmA2RlA2MZAAAyA2OPAAGyA2QnAACcAABsAABkA2oPA2ZNA2WXAABMA2YlAAB-AABkA2hlA2cXAAAuA2eZAAAyA2gRAAGsAAIsA2nXA2knAABiA2mZAABEAABmAABkA2sXA2rlAAAuAACAAAAYA3NNA2wLAAAGA28PA2zXAABMA21RAACIA27lA24ZAAAwA26hAAH6AAIsAABkA3IhA3DXA3AnAABcA3CZAABEAAD2A3FZAABEA3HnAAC6AABsA3MXA3LdAACSAADiAAAYA3lPA3WLA3RXAACMA3TZAABEA3VRAABCAAIqA3khA3dXA3anAABcA3cZAABEAAD2A3fZAABEA3jlA3inAAC6AABsAABkAAB8A3rhA3qXA3plAAA4AAB-AABoA37LA36XA35bA3wRAACOA3yZAABEA34lA31dAACQA33nAAH0AAD2AABmAAD4AABoAAB8A5aXA4TjA4KPA4BNAABMA4DlAAAuA4FnAABiA4JhA4IZAABEAABmAADuA4MlAAAuA4OnAABiA4ShA4RZAABEAABmAADuA4tNA4WPAABMA4ehA4ZRAAC4A4bnAAH0A4dZAABEAAD2A4sLA4rbA4iRAAC4A4kdAACQA4mZAABEA4qlA4pnAAH0AAD2AABmAAGAAAAMA5PPA5CLA41hA4ylAACAA40ZAABEAABmA5BbA44ZAABEA5AlA47RAADWA49dAACQA4_nAAH0AAD2AABmAAGAA5ObA5NlA5GdAACQA5IRAADWA5KZAABEA5MnAAH0AAD2AADgAAImA5ZhA5YbA5XlA5UdAACQA5WrAACUAADyAAB-AAD4AAFgA6AhA5rjA5qlA5fZAAAyA5nPA5iNAAB-A5kLAACAA5mRAAGsAADeA5pnAACcAABsAABkA55NA5uRAAC4A5wZAABEA54LA53lA50PAACAA52nAADGAABsAABkAADeA5_PA5-LA59lAACAAABkAAHsAABoAAHuA9dDA7MjA6FhAAA2A6xPA6UNA6JLAAAGA6LRAACIA6NXAABMA6TTA6QfAABQA6SZAABEAAH4AABaA6kXA6XLAACMA6ZlAAAuA6jfA6cTAABQA6enAABiA6gRAADYA6iZAABEAAAkAABSA6wTA6nfAABQA6vlA6qZAAAyA6sLAAGyA6uRAAGsAAH4AABSAABaA7BLA68TA61fAABQA63NAAAGA65nAACcA67RAACOAAFwA6-ZAABEA7ARAACOAAF4A7LfA7ETAABQA7GZAABEA7KXA7JlAAAuAAAkAABaAAAmA8aPA7lLA7QNAAAGA7SXAACMA7kTA7ffA7WhAABIA7YZAABEA7aRAABCA7cdAABGA7elAAHmAACGA7hRAABCA7jZAABEAAHYAABaA7_NA7oXAABMA7-TA7zfA7sRAACIA7uhAABIA7wlAAFoA7yZAABEAACKA71RAACIA73ZAABEA79hA76dAACEA78lAAH6AABSAAH4AABaA8ZhA8QTA8DfAABIA8HXA8GlAAA4AABSA8JZAABEA8PRA8MbAADWA8OpAAHaAADQAAHYA8YXA8TlAAA4A8VnAABcA8XZAABEAAAkAABaAAB8A8-NA8dLAAAGA8thA8mTA8hfAABIA8jRAAC4A8lnAAC6AAFwA8sXA8pRAAC4A8rZAABEAAF4AABaA89fA84TA8xnAADMA8zRAAC4A83lA82XAABkAADsAACAA86RAAC4A88ZAABEAAF4AAAmA9cfA9NTA9ChAABIA9MLA9LlA9GnAADMA9IRAACOA9KrAADOAADyAAB-AAB8A9VhA9QZAABEA9UXA9TlAAA4AAAkAABaA9bLA9YRAACOA9aZAABEAAF4AAB8AAD8A_pPA-CNA9hXAABMA-BTA9wfA9ljAABQA9nRAACIA9thA9qLAADCA9sZAABEAADeA9vlAAFoAADuA9yRAACIA-AhA93jA92lAAB-AABSA99LA96dAACEA98lAACAAABSA9_ZAABEAADeAAAeAABaA-ejA-TTA-GfAABQA-SlA-JZAAAyA-LXAAAuA-RhA-OLAACAA-QRAAGsAADeAAAeAABSA-dXA-WlAAAuA-chA-ZnAABiA-bZAABEAAAkAADuAABaA_ifA_FTA--hA-xLA-kXAAAYA-mbAAAcA-oZAABEA-qdAACSA-srAADOA-uRAADcA-wlAACAAACGA-9lA-0XAABkA-2ZAABEA-4bAABAA-8RA-7pAAHiAAHKAADeAADgA_ElA_BXAABkA_DnAADMAAGUAADuA_ZhA_SLA_RXA_QbA_LRAADWA_NZAABEA_PlAACAAAAkAAAUAABaA_UZAABEA_YRA_XbAADWAAAUAAHgA_hXA_cZAABEA_glA_fRAADYAAHcAAAkAABaA_ohA_nLA_mlAACAAABSAAEOAAAeBAxfBAMTA_tjAABQA_9NA_yhA_xLAADCAAAMA_0nAADMA_8LA_3RAAC4A_7lA_6XAABkAAGUAADuAAAMBALlBAKhBABZAABEBADXAABkBAFbAABABAJLBAIrAADOAADyAAAMAAFgAAB-BAWjBAVXBAQZAABEBAULBATlAAAuAAAkAAAMAABaBAmhBAlLBAeNBAbRAAC4BAdZAABEAAF4BAgZAABEBAkbBAjdAACQAAD0AAAUAAAMBAwLBAvNBAuXBArRAAC4BAtZAABEAAF4AABaAAFgAAAMBBLTBBAjBA_hBA-lBA3ZAAAyBA5XAAAuBA9LBA8rAACeAAD6AAAMAABSAAAeBBKNBBJhBBILBBFRAAC4BBHnAADGAAFwAAAMAAAeAAD8BBdhBBUjBBTlBBQZAAAyBBSXAAAuAABaAABSBBcNBBbLBBYRAAC4BBanAADGAAFwAAAMAAD8AAAeBKYjBFBNBDOPBCXBBBkfAACWBCCTBB1DBBoLAAAGBBqXAAHABBsRAACIBBulAAB-BBwrAACeBByZAAECBB0hAAA2AACKBB3XAAHABB5RAACIBB_hBB8LAAB8BB-ZAAECAADeBCBlAAB-AADuBCElAAB-BCODBCHLAAAGBCJnAACcBCNXBCMZAAGeAABmAABkBCWhBCRnAACcBCVXBCUZAAGeAABmAABkAADuBCxDBCaLAAAGBCclAAB-BCwfBCnTBCgRAACIBCihAAA2BCkXAABoBCmZAAEaAACKBCpRAACIBCrrAACeBCvXBCuZAAGeAAAkAABaAABSBDFhBC0LAAB8BC2RAACIBDATBC9fBC6XAABoBC8ZAAEaAADeBC_lAAB-AABSBDEZBDDXAAGeAABaAAHgBDLTBDKfBDJlAAB-AADuAAAeBDNlAAB-AADuBEKBBDRfAACWBDxTBDiDBDVhAAA2BDXLAAAGBDZnAACcBDbZAAECBDdRAAC4BDhlBDgXAAIcAADsAACABDohBDlnAACcBDnLAAB8AAAMBDqnAACcBDwLBDtZAAECBDvrAACeAAFsAAAMBD3hBD0DAAA2BD2LAAB8AAAMBEDLBD6DAAAGBEClBEBXBD-ZAAH8BEAnAACcAAD2AAHuAADuBEJlBEIXBEHrAACeAAE-AAAYAACABEiDBENLAAAGBEPhAAA2BEhfBEaTBEZlBEUZAABmBEWXAABkBEYnAACcAADsAACABEglBEdRAAC4BEfZAAH8AAF4AACAAAAmBEmhBElLAAB8AAAMBE0TBEzfBEylBErZAABmBEtXAABkBExLBEwnAACcAAGUAAAMAADuAAAeBFAfBE_LBE-lBE9XBE6RAAC4BE8ZAAH8AAF4AABaAADuAAAMAAAeBHhBBGaTBFFfAACWBF1DBFmPBFPLBFKXAAE6BFMRAABCBFOZAAECAADABFRnAACcBFjRBFUhAAA2BFWXAAIUBFYZAAECBFabAACsBFcdAAEgBFelAAGsBFgpAAGuBFirAACeAACgBFlZAAECAADABFoZAAECBFqhAAA2BF0RBFzXBFunAACcBFwLAACOBFylAAIcAAAwAABMAADABGBXBF4ZAAAWBF8PBF7RAAIUAADABF-nAACcBGAdAAEgAACEBGZPBGWRBGFlAAGsBGVhBGULBGJpAADqBGLrAACeBGNZAAECBGPbAACsBGRdAAEgBGTnAACcAACgAAGcAADuBGYZAAECAADAAABMBGcfAACWBHIPBGtDBGqLBGhlAAGyBGjnAACcBGlRAABCBGpXBGoZAAEmAABmAABkBGshAAA2AADCBG_lBG4hBGxLAACABGzRAAGsBG3XBG2ZAAH8AADAAAGcBG-XBG7RAAGsBG9ZAAH8AADAAAHuBHHhBHGLBHFXBHEZAAH-AABmAABkAAIOAADuBHYhBHXlBHMDAAA2BHWXBHPZAAH8BHVLBHURBHTnAACcAAD2AADAAAAMAABMAAFoBHgLBHflBHeXBHdrAACeAAFqAABMAAFoAADCBJrPBIeDBHzLBHmhAAA2BHoRAABCBHyZBHrlAAA6BHtXAAEmBHxTBHwfAAEaAABSAABaAADABH1hAAA2BIVTBIMfBIJRBH6lAAGsBH8XAAIWBH-ZAAEaBIAbAAGwBICdAAEcBIEnAACcBIGpAAGuBIIrAACeAACgBILZAAEaAADABIQRBIPlAAGsAABSBIUZBITlAAH8AABSAADABIdfBIclBIZRAAGsBIbZAAH8AADAAAIEAADCBJUTBJDfBIsXBIjlAABkBIrhBImLAAAYBIoRAAIWBIqZAAEaAADAAADuBIuZAAEaBJCRBJBLBI-hBIzlAACABI1bAAAcBI3dAADiBI5pAADqBI7rAACeBI9nAACcAACgBJAlAAGsAADuAAGcAADABJThBJILBJHlAACAAABSBJMRBJLlAAGsAABSBJSXBJRZBJQlAAH8AABSAADAAAGcAAAeBJghBJfLBJYlAACABJefBJdXBJcZAAH-AAAkAABaAABSAAAQBJqfBJplBJoXBJlRAAGsBJnZAAH8AADAAABaAADuAAAeBKXTBJ-fBJvZAAEaBJ5DBJyhAAA2BJ4RBJ3XBJ2lAABkAAAwAABMAADABJ9XBJ8lAABkAAAwAABMBKOhBKBDAAA2BKNLBKKRBKJlBKGZAACKBKIpAAGuAADQAABSBKMnAACcAAFwAAAMBKWLBKVDBKSRAACOBKUnAACcAAFwAAAeAAAmAAAOBPMBBMxNBL2TBLDXBKePAAHABKyhBKnfBKiDAAAeBKknAABsBKmZAAAWAAFOBKtDBKqnAAB0BKsZAAAWAAFOBKvZAAAWBKxnAAGKAAFOBK0ZAAAWBK6LBK3DAAAGBK5nAAGKAAFOBLClBK9fAABkBLBDBLARAAC4AACwAAAMAAAqBLnhBLQfBLPlBLIDAAAeBLKZAABmBLMLAADaBLOnAADSAABiAAAuBLaDBLTLAAAGBLZlBLWZAAECBLYnAAC6AABiAAAuBLmlBLhLBLePAACABLgnAADGAABiBLjRAAC4BLlZAAECAADeAAAuBL1DBLqLAAAGBL0PBLzlBLufAAG0BLwRAACIBLyZAAECAACwAAAuAAAgAAAsBMwfBMHhBL6LAADaBL8DAAAeBMGPBMDXBMAnAADSBMCZAAGeAAFOBMFlAAG0AAAuAAAMBMZPBMUDBMLLAAAGBMNlAAG0BMTXBMQRAACIBMSZAAGeAAAyAAAuBMYXBMXlAAG0AADuAAAsBMlLBMcDAAAGBMkXBMjlBMipBMhdAACoAAGGAAC-AADuAAAsBMvDBMulBMtXBMqZAACqBMsRAAC4AACwAAAgAACAAAAMAABQBOTPBNeDBNNLBNATBM3XAAE6BM_lBM6fAACyBM8RAABCBM-ZAAA6AADAAAAuBNMfBNDhAAAeBNFRAABCBNLZBNIXAAEmBNKlAAA6AAAuAADAAABQBNZTBNQZAAECBNYRBNTXAAIUBNXnBNWhAAC6AAB8AABiAADABNdfBNchAAAeAAB8AABQBOGXBNrTBNmfBNjZAAAWBNllAABkAAAyBNoZAAAWBNqRAAIUAADABOFfBN8LBNzhBNwZAAHSBNylAACAAAAyBN7lBN2ZAACqBN6RBN5pAACkAAC-AADAAADuBOElBODpBOAZAACqBOCRAACkAADAAAHKAADgAABQBOSLBORhBOMfBOLlAACAAAAuBOQTBOPlAACAAAAuAABQAAAsAAGcBOxhBOkTBOjXBOYZAAAWBOilBObDAAEKBOdfAABkBOhbBOgdAACuAACEAAASAAAwAABMBOwfBOvlBOoDAAAeBOupBOrRAACkBOtdAACoAACEAADwAAB-AABQBPLLBPKDBO_TBO2ZAAECBO-lBO9XBO6fAABkBO8RAACOAADAAABMAAAwBPJfBPIlBPDRAACOBPHXBPGZAACqAADAAABMAAB-AABQAAFgAAB8BR-PBQ9DBP2LBPnXBPYhBPTlAACABPXTBPWfAAAYAABSAAB6BPaZAAEmBPcRAABCBPmlBPjTBPgfAABkBPiNAAAGAADABPlNAAAGAADAAAAyBP1lBPqhAACABPsRAABCBP0fBPzTBPwZAAA6BPyNAAAGAADAAABaAAFKAAAuBQmTBQPfBQCZBP7hAAFeBP_XBP-NAAGeAAB8BQBlAABmAAAuBQOlBQFXAABkBQJhBQInAAC6AABiBQNNBQMRAACIAACwAAB8AAAyBQlXBQaNBQZlBQUhAAH6BQWRAACIBQYZAAGeAACwAABSBQkhBQjlBQeZAAGkBQiRBQhnAAC6AAFOAADAAABSAAB8AAFKBQ8lBQ7XBQwNBQrhAAH6BQtRAACIBQvZAAGeAACwBQ6hBQzZAAGkBQ5fBQ4RBQ3nAAC6AAFOAADAAABQAAB8AABaAAB6BR1hBRILBRBlAACABRHTBRGfBRFXAAAYAAAuAABSAAB6BRsNBRhXBRaTBRRfBROlAABkBRQZAAGeAAAyBRTZAAGeBRZlBRWRAACIBRYnAAGiAAFOAAAyBRglBRdRAACIBRfZAAGeAAHgAAB6BRrTBRqfBRplBRmRAACIBRoZAABmAADeAAAuAAFKAABaBR0TBRzfBRyXBRxlAABkAADgAAGcAAEOAAAQBR9TBR8XBR7fBR6lAABkAADuAAAeAAAsAABUBTYNBS7TBSkfBSXhBSIDBSFZAAFeBSHnAAC6AAFOBSQXBSLlAABkBSPLBSOZAAHUAAAyAAAMBSWlBSVnBSULAADGAAAMAABiAAAuBSfLBSaDAAAGBSeXBSdlAABkAADuAAAsBSjlBSiXAABkAAAgAACABS2hBStDBSslBSpnAAC6BSrRAAC4AAFwAABSBS1LBS0lBSxnAADGBSzRAAC4AAFwAABSAAAMBS6LBS5DAAAGAAAeAAAmBTXfBTShBTJDBTIlBTBLAAAGBTHXBTEZAAGkBTGRAAC4AAF4AABaAAB6BTRLBTQlBTPXBTOrAADIAAFCAABaAAB6AAAMBTWDBTVLAAAGAAFEAABUAABQBTgTBTffBTelBTdXAABkAABMAAB-AAD8AAAOBh_VBbejBY9BBVQTBTnfAABQBURDBTqhAABUBT2LBTtNAAAQBT1PBTwXAAE6BTyZAAECBT0RAABCAAHkAAAIBUKNBUBPBT6RAAEkBT8lAAB-BT-XAABMBUAZAAECAACKBUDZAAECBUFnAAE0BUJlBUIXAAAuAADsAACABUOXBUNlAAAuAAEIBUQnAAE0AAIYBUrNBUgPBUVRAAEkBUXXAABMBUdhBUaLAAB8BUcZAAECAADeBUflAAB-AADuBUkhBUjLAAB8AAAMBUmnAAE0BUqlBUpXAAAuAAGUAADuBU3XBUunAABiBU2PBU1LBUyhAAAgBU0lAAAuAADuAAAGAAAIBVFhBVELBVDPBU8ZAAECBU-rAAE4BVAbAAAiBVCRAAG4AAHkAAAIAAAGBVPLBVOlBVJZAAAyBVLbAABKBVNnAAE0AAGUAADuAAAGBXcfBWNDBViLBVfPBVWhAAAeBVYNAAEOBVaXAAEuBVcZAAEsBVeRAABCAAHkBVhNAAEOAAAIBVkhAAAeBWCNBV3PBVoZAAEsBVqdAACEBVsXAABMBVulAAB-BVwrAADUBVypAADwBV0bAAASBV2nAADSAACgBV5ZAAEsBWBlBV8XAAAuBV-dAAGgBWAnAADSAADsAACABWMlBWFZAAAyBWHXAAAuBWLPBWKnAADSAAIYAAAIAAEIBW7NBWqPBWRZAAEsBWjhBWULAAB8BWWXAABMBWYdAACEBWarAADUBWcbAAASBWepAADwBWglAAB-BWinAADSAACgBWlXAABMBWndAACEBWplAAB-AADuBWsZAAEsBWwhBWvLAAB8AAAMBW6LBW5pBW0XAABgBW2dAACoBW4nAADSAAGUAAC-AAAMBXRhBXQLBXPPBXAZAAEsBXCXAAAgBXEdAAE2BXGrAADUBXIbAAAiBXKpAADqBXMlAACABXOnAADSAACgAAAIAAAGBXblBXUZAAAyBXWXAAAuBXaLBXZnAADSAAGUAAAGAADuBYKXBXflAAAuBXzhBXkDBXjZAABeAABmBXqPBXnNAABMBXpLAAAgAAAGBXyNBXtnAABiBXxZBXwLAAB8AAAMAABmAAAIBX_PBX2NAABMBX-DBX9LBX6nAABiBX8ZAAEmAABmAAEIAADuBYJLBYIDBYHNBYEnAABiBYGZAAHOAABmAAAIAADuAACABYihBYhlBYOZAAAyBYYNBYRPAAB-BYVDBYUnAAC6AABsBYXLAAB8AAAMBYcDBYbnAAC6AABsBYgLBYfPAACAAAAIAAAGAABkBY2LBY1DBYuNBYtlBYoPAAB-BYqZAAAyBYsnAAGYAABsAABkBY0lBYxZAAAyBYzRAACOAAHkAABkAAHuBY8PBY7NBY6lAAB-AABkAAIaAAAYBaLPBZINBZBlAAB-BZFTBZEfAABQAABSBZHXAABMAABaBZuhBZXLBZMXAAAgBZOlAACABZWTBZTDBZSfAABQAABSBZVfAABQAABSAABaBZtDBZaZAAGEBZoTBZdfAABQBZhXBZglAAAuAABSBZnlBZmRBZlpAAHaAADQAAHkAABSBZsXBZrlAAAuAAAkAABaAAAGBZ8XBZxlAAAuBZ7fBZ6DBZ5LBZ2TAABQBZ4ZAAEmAAAkAAEIAADuAABSBaKTBZ_fAABQBaJLBaIDBaHlBaEZAAAyBaGRAABCAAHkAABSAAAeAADaAABaBbDDBamhBaPZAAGEBafTBaSfAABQBaeNBaVLAAB8BaXnAAC6BadlBacRBabpAAHaAADQAAFwAABSAAAIBalNBaklBajXAAAuAABaAAAkAAAIBa6LBa5NBayTBarfAABQBaxlBaunAAGYBawRAACOAAFwAABSBa0ZAAHOBa4lBa3XAAAuAABaAAAkAAAIBbCfBa9TAABQBbBXBbAlAAAuAACAAABaAAAmBbRfBbGTAABQBbQXBbJlAAAuBbPhBbOLBbNNAAB8AAAIAAAMAADuAABaBbdhBbclBbVXAAAuBbbTBbaNBbZLAAB8AAAMAAAIAABaAABSAAAeBfYPBeLBBc4TBcJNBbsfBbpLBbmDAAAQBbohAADCAAA2BbrlAAFoAABWBb8DBbvLAAAQBbxRAAEkBbzXAABMBb1ZAAECBb3dAACEBb7hBb6nAAC6AAIuAAHoBb-RAAEkBcIhBcDLBcClAACAAABWBcFXAABMBcHZAAECAADeAAA2BcnDBcYLBcNXAAE6BcTfBcQhAAAeBcSlAACyAABWBcVRAABCBcXZAAECAAHkBcmhBcbfAAAeBcfXBcelAAEKAABWBchZAAECBclRBcknAAC6AAIuAAHkAAB8Bc3hBc2LBcvfBcsXAAAYBculAACAAABWBczXBcylAACAAABWBc1lAACAAABWAAAGAAA2BdqfBdXDBdGLBc9hAAAeBdDNBdARAABCBdClAACyAABWBdFlAACyAABWBdIhAAAeBdWNBdVlBdMZAAAwBdOXAABMBdURBdRdAACEBdTnAADSAAIuAAHoAABWAAB8BdphBdcLBdblAACAAABWBdoNBdfXAABMBdjZBdilAAAwAABWBdldAACEBdnnAADSAAIuAAAGAAA2BeKXBdtNAABMBd_LBd6DBd5lBdyhAACABd0ZAAA6Bd2RAABCBd4nAAHeAAD2AABWBd-hBd9lAACAAABWAAA2BeJDBeIhBeHlBeEZAAGkBeGnAAC6AAD2AABWAAB8AAAGAAEWBfXfBe0TBeRNBeQlAAFoAABWBenhBecLBeZDBeWXAAAYBeYlAACAAABWBeblAACAAABWBemDBefZAAFeBellBeiXAABkBeknAAC6AAIuAABWAAAGBezLBeyDBexlBesXAABkBeuZAAA6BewRAABCAAHkAABWAAA2AAB8BfWXBe3NAABMBfLLBfGDBe9hBe8lAACAAABWBe_ZAAEmBfBRAABCBfFlBfEnAAHeAAF-AAAkBfKhBfJlAACAAABWAAA2BfVDBfUhBfTlBfQZAAGkBfSnAAC6AAF-AABWAAB8AAAGAABaAACWBh-NBgvBBfyTBfnDBfkhBfffAAAeBfhnAAC6BfjRAAGOAAF2BfmLAAAQAAGIBfxhBfunBfrfAADSBftLAAIKAAAMBfwRAAGOAAF2AAA2BgGfBf9hBf2DAAAeBf4nAADSBf8LBf7dAAICAAGMAAAMBgFLBgEDBgBRAACOBgDnAADSAAF2AAA2AAGIBgkhBgdnBgKDAAC6BgclBgPRBgOXAAEEAAEWBgbXBgaZBgZbBgYdBgXpBgWrAACgAAF0AACaAAF6AAEeAAF8AAEWAABWBgjXBgidBghRAAHCAAF2AAF6AABsBguLBgtDBgsXBgpRAACOBgrZAAHOAAF8AAEWAAA2AAGIBh9fBhQTBhBDBg4LBg1nAAIkBg3RAACOAAF2BhAhBg7nAAC6Bg9ZAAFeBg_dAAIeAAGMAAGIBhPhBhOlBhLnBhGXAABkBhIZAABmBhKLAADCAAAMBhNXAABkAAIuAABWAAA2BhiDBhbnBhUhAAC6BhaLBhXRAACOBhZZAAHOAAF4AAGIBhhXBhgRBhfdAAHCAAD0AAF2AABaBh8LBh7hBh6XBhrRBhoZAADABhqdAAHCAAD0Bh5ZBh4dBh3bBh2lBh1nBh0pBhzrAACgAAF0AACaAAF2AABWAAAUAAD0AAF4AABaAAA2AAAMAACWAAAIBnrPBmijBkxDBjGLBilBBiMTBiJfBiIXAAE6AABuBiLXAAE6AABuBiYfBiPhAAAeBiRNAAEOBiTRAABCBiXXBiWZAAEmAADAAABuBiklBibNAAB-BidhAACABijXBigZAAA6BiiRAABCAADAAABuAAB4BjFTBi4fBithBiqNAAB8BisXAAAYAABuBixNBiwXAABoAABuBi3XBi0ZAAEmBi2RAABCAADAAABuBjElBi7NAAB-Bi9hAACABi_RAABCBjDXBjCZAAA6AADAAABuAABSAAAKBkOBBjlTBjkXBjTfBjMhAAAeBjOZAAAWBjQNAABoBjSlAABkAAB2BjbhBjWZAAAWBjYNAABwBjaRAAIUAADABjdZAAAWBjhNBjglAAB-AAB2BjjRAAIUAADAAABuBj_fBjyNBjplAAB-BjrrAADUBjtpAADwBjxZBjwXAAIQAABuAAB2Bj0hAAAeBj-lBj9XBj8pBj5RAACkBj7ZAACqAADAAADEAABuAAEIBkNlBkCNAAB-BkMhBkLXBkGZAAGkBkKRBkJnAAC6AAD2AADAAABuAADCAAB4BkwTBkhfBkUNBkTXAABoAABuBkchBkXZAAFeBkbXBkalAABkAAB2AABuBkgXBkflAABkAAEIAABuBklNBkklAAB-AABSBkvhBkulBkrRBkqpAAHaAADQBktZAAGkAADAAABSAADaAAAKBlnTBlmXBlJfBlABBk3ZAAAWBk5NAABoBk_LBk8hAAAYBk-lAABkAAA-AAAGBlCNAABoBlILBlFhAAAYBlHlAABkAADuAAAGBlbBBlMZAAAWBlQNBlPlAAB-AAB2BlaLBlVhBlURAAIUAADABlZlBlYRAAIUAADAAAA-AAAGBllhBlgLBlflAACAAABSBlkNBljlAAB-AABSAAAGAAAeAABuBmZfBmYBBmJhBl6LBltNAAB8BlzZBlwlAAAoBlyXAAHSAABuBl5RBl2pAACkBl4lAACAAAB2AADABmINBmBZBl-lAAB-BmAXAAIQAABuBmHRBmEpAACkBmGlAAB-AAB2AACiAAAGBmNNBmMlAAB-AADuBmXXBmWlBmVpBmSRAACkBmUZAACqAADAAAC-AADuAABuAAAKBmhhBmglBmdLAACABmfNAAB-AAAGAAB4AABIBnqXBnFTBnABBmzDBmoLAAE6BmqZAAAWBmylBmthAAEKBmvfAABkBmxRAAIUAACwAAAyBm_lBm2fAABkBm-hBm5LAACABm7ZAAAWBm9RAAIUAACiAAA2AABWBnEfBnDlAABkAABWAACWBnpfBnoBBnZDBnOLBnLhAAAeBnNlAACyAABWBnQhAAAeBnYlBnXpBnUZAACqBnWRAACkAACwAACaAABWBnnhBneLBndlAACAAABWBnmlBnlpBniZAACqBnkRAACkAACiAACaAABWAAA2AAAKAABQAABuBqXjBqWNBphDBo4BBoZTBn8fBnzZAAECBn1hAAAeBn3LAAEOBn7lBn6XAABkAABuAAB2BoKhBn_ZAAECBoJXBoCnAAB0BoIRBoFLAAB8BoHbAACsAAA0AAFuAABuBoQLBoNZAAECBoPdAAEgAACmBoSZAAECBoYlBoXbBoWdAACuAACmAAA0AAB2BonfBocLAAEOBoehAAAeBomlBohZAACqBolpBokRAACkAAFuAADqAACABovLBoulBornAAGYBotRAACOAAFyAAB4Bo3hBo2lBozZAAGkBo1nAAC6AAD2AAB4AAFABpgTBpNfBpALBo9ZAAHwBo_dAAHyAACmBpIhBpDZAAFeBpHXBpGlAABkAAB2AABuBpMlBpLXAABkAABuAACABpVLBpUlBpRnAAGYBpTRAACOAAFwAABSBpfhBpelBpZZAAGkBpdRBpcpAAHaAADQAAFuAABSAAAmAAAKBqFBBpmhBplLAAB8AAAMBp2TBp1XBpqZAAAWBp0lBptfAABkBpzLBpybBpxdAACuAACmAAA0AAAMAAA-AABuBqEfBqDLBqClBqBXBp8ZAACqBqApBp_RAACkAAFuAAC-AABuAADuAAAMAABIBqVTBqQfBqPXBqKlAABkBqOhBqNLAAB8AAAMAADuAABuBqULBqThAAB8AAAeAAAMAAAKAAAIBq1TBq0XBqzlBqcfAABkBqyBBqpDBqghAAEKBqoLBqjZAAAWBqnNBqmnAAGKAAFOAAAIAAGIBqxNBqwhBqtZAAAWBqvdAAEgAACmAAA2AAAIAACWAABWAABuBrVfBrUBBrFhBrENBq7DAAAeBrDlBq-nAADSBrCXBrBZAACqAAFOAABiAABWAAAIBrTDBrSNBrRLBrQlBrLnAADSBrPXBrORAACOAAF2AABiAABWAAGIAAAIAAA2AAAKAABQCjMHCDNFB0wVBvFPBsajBr9TBrefAABQBrgBAAAKBrwhBrjDAAA2BrlNAAAIBrnLAAGIBrplAABWBrvnBrsXAABiBruRAAF2AACOAADSBryNAAAIBr8DBr1lAABWBr7nBr4XAABiBr6ZAAFOAACqAADSAAAeBr_XAABuBsBlAABWBsZfBsEBAACWBsODBsHNAAAIBsJhAAA2BsNZBsMdAACmAAEgAAAWBsYhBsRLAAGIBsXZBsUNAAAIBsWnAAFOAAGKAAAWAAEKAABkBscNAAAIBtSDBsvBBsgTAAAKBsmfBsjLAAAMBslhAAAeAAB8BsoXAABuBsulBsrhAADuBstLAAAMAAB8AABkBtPhBtATBszfAABIBs1LAAAMBs3lAADuBs5XAABuBs_ZBs8pAAC-Bs-RAAFuAACkAACqBtCXAABuBtOZBtFlAAA-BtNfBtILAAAMBtKbAAA0BtMdAACmAACuAABkAAAWBtRLAAAMAAB8Bt8BBtVTAAAKBtpfBtiLBtZhAAAmBtblAABSBthZBteRAAFuBtgpAADQAAHaAAGkBtklAABSBtonBtnRAAFwAACOAAGYBt3LBtwhBttlAACABtvXAABuAABkBt2ZBtzXAABuBt1lAAB2AABkAAFeBt7ZBt6dAACmAAHyAAHwBucTBuPfBuILBuBhAAFABuDlAAB4BuHZBuGnAAD2AAC6AAGkBuKlAAB4BuOnBuNRAAFyAACOAAGYBubLBuahBuTlAACABuZZBuWpAADqBuYRAAFuAACkAACqAAAeAAEOBu6fButhBuoLBunZBuilAAB2BukbAAA0BumdAACmAACuAAECBusZBurdAACmAAEgAAECBu5ZBuwXAABuBu4nBuzRAAFuBu3LBu2bAAA0AACsAAB8AAB0AAECBvEZBvDhBvCLBu_lAAB2BvBXAABuAABkAAEOAAAeAAECBwPjBvIXAABuBvuTBvLfAABQBvNBAAAKBvdDBvQhAAA2BvaLBvTlAABWBvVpAACaBvZZBvYRAACiAACkAACqBvclAABWAACABvpLBvohBvhlAABWBvjpAACaBvnZBvmRAACwAACkAACqAAAeBvthBvslAABWAACyAAAeBv0BBvxfAACWBvzlAABWAABkBwCDBv3lAABWBwBfBv6hAAA2BwALBv_ZBv-RAACiAAIUAAAWAACAAABkBwOLBwNZBwGlAAAyBwMhBwLfBwKRAACwAAIUAABkAAEKAAAWAAE6ByBDBxMTBwbfBwUhAABIBwWlAAB4BwaLBwZNAAAGAAB-AACABwdBAAAKBwthBwqNBwhXAABuBwjlAADuBwlpAAC-BwpRBwoZAADAAACqAACkBwslAADuAAB-Bw9LBwwNAAAGBw4ZBwzRAACiBw3pBw2lAAB2AAB-AACkBw8lBw7XAABuAAIQAAB-BxLNBxGZBxBRAADABxFpBxElAAB2AACAAACkBxKlBxJXAABuAAHSAAAoAAB8BxOXAABuBxsfBxbBBxShAAAeBxYLBxVNAAAGBxXlAABSAAB-BxalAABSAACABxrZBxoNBxfLAAAGBxlhBxilAAA-BxkRAADAAAIUBxnRAADAAAIUBxqlAAB2AAB-AAAWBx2BBx1NBxwLAAAGBx0hBxzlAADuAABkAAAYAABoByAZBx_NBx6LAAAGBx-hBx9lAAA-AABkAAAYAABoAAAWBztLBymBByFTAAAKByVfBySNByJhAADaByLlAABSByPRByOZAADAAAGkByRpAADQAAHaByUlAABSAAB-ByjNBychByZXAABuByblAAEIAABkByiZByfXAABuByhlAAB2AABkAAFeBylXAABuAABoBzQTBy3fByqlAAB4By2NBythAADCByvXAABuBy1ZByyRAADABy0nAAD2AAC6AAGkAAB-BzFNBzEhBy7lAAEIBy9XAABuBy_pAADEBzDRBzCZAADAAACqAACkAAAeBzPlBzOrBzNpBzKZAAB2BzMXAABuAAIQAADwAADUAAB-BzSXAABuBzkfBzdhBzcZBzZNBzYRAADAAAIUBzblAAB2AAB-AAAWBzjZBziNBzhRAADAAAIUAABwAAAWBzshBzrZBzqNBzplAAB2AABkAABoAAAWAAAeB0PBBzwTAAAKBz-fBzzlAABSBz9NBz8hBz7RBz4XAABuBz6ZAADAAAA6AABCAACAAAB-B0KhB0HNB0CXAABuB0GZB0FRAADAAABCAAEmB0JXAABuAABoB0ONB0NXAABuAAAYAAB8B0pTB0efB0TlAAB4B0dNB0chB0XXAABuB0bZB0aRAADAAABCAAA6AACAAAB-B0ohB0nNB0mRB0jXAABuB0lZAADAAAEmAABCAAEOAAAeB0tfB0sXAABuAAE6B0vXAABuAAE6B7SjB3ZPB00NAAAIB2EBB03fAACWB1lTB1UDB07LAAAMB09hAAA2B0_XAABaB1PRB1CZAAF4B1EdAAD0B1GbAAAUB1IlAABWB1KnAAF2B1MpAACaB1OrAAF0AACgB1TZB1SdAAD0AAHCAADAB1cnB1XXAABaB1ZRAAF2B1bdAAD0AAHCB1khB1fLAAGIB1jRB1iZAAF4AAHOAACOAAC6B11DB1ohAAA2B1qlAABWB1unB1tXAAIuAABkB10XB1zZB1yLAAAMAADCAABmAABkB1_LB14hAAGIB1-nB19ZB18dAAGMAAIeAAFeAAC6B2DnB2CRAAF2AACOAAIkB3CTB2vfB2ShB2JLAAGIB2LDAAA2B2NXAAEWB2RRB2QZAAF8AAHOAACOB2anB2VXAABsB2XdAAF6B2ZRAAF2AAHCB2uDB2dlAABWB2rRB2gXAAEWB2iZAAF8B2kbAAEeB2mdAAF6B2opAACaB2qrAAF0AACgB2tXAAEWAAEEAAC6B25hB2yLAAGIB20DAAA2B24RB23nAAF2AADSAACOB3BDB3AnB29LAAAMB2_dAAGMAAICAADSAAAeB3ODB3FhAAA2B3JnB3IRAAF2AAGOB3NfB3MLAAAMAAIKAADSB3ShB3RLAAGIAAAQB3YfB3XnB3WRAAF2AAGOAAC6AAAeB4nBB3cfAACWB4ATB3fXAABaB3_NB3sLB3jDAAAGB3lhAAB8B3nlAABWB3rZB3qnAAF-AAC6AAGkB3yDB3vhAAA2B3xlAABWAACAB38hB37ZB36RB33lAAAkB35nAAF-AAHeAABCAAEmB3-lAABWAACAAABMB4kNB4PhB4ELAAB8B4GDAAA2B4IlAABWB4OXB4NZB4MRAAHkAABCAAA6AABkB4bLB4SDAAAGB4aZB4VlAABWB4ZXB4YnAAIuAAC6AABkAAFeB4fDB4elAABWAACAB4jXB4ilAABWAACAAAAYB4mlAABWAAFoB57TB5KfB4rXAAEWB5JNB44LB4vDAAAGB4xhAAB8B4zlAABWB43ZB42nAAD2AAC6AAGkB4-DB47hAAA2B49lAABWAACAB5AlAABWB5IhB5HZB5GRB5FnAAD2AAHeAABCAAA6AACAAABMB5eDB5NhAAA2B5bLB5QNAAAGB5aXB5XZB5WdB5VnAAIuAADSAACEB5ZlAABWAAAwAABMB5dlAABWAACAB5wLB5vhB5iNAAB8B5klAABWB5uZB5tXB5oRAAHoB5sdB5rnAAIuAADSAACEAABMAAAwAAAeB56hB51NB50lAABWAACyB55RB54lAABWAACyAABCAAAeB6rNB6ODB5_hAAA2B6BLAAAGB6JfB6GXB6FlAABWAACAB6IlAABWAACAB6NXB6MlAABWAACAAAAYB6eLB6RhAAB8B6dfB6aXB6ZZB6WRAAHkB6YnAAIuAAC6AAECB6clAABWAAEKAAAeB6qXB6lfB6kRB6jZAAHkAAECAABCB6phB6olAABWAACyAAAeAAE6B7JfB66DB65RB6whAAA2B62LB61XB60ZAADeAAECAABMB64lAABWAACAAAEkB7ILB7HRB7GXB7FZB7EdB7BhAAHoB7DnAAIuAAC6AACEAAECAABMAAEkAAAQB7NLB7MlAABWAAFoB7RDB7QhAAA2AADCAAAQB90BB8nPB7wDB7jfB7YhAAAeB7alAABSB7iXB7dTAABaB7fNAAAIB7hLAAAMAAB8AAAuB7vTB7mXAABaB7ulB7phAADuB7rLAAAMB7tNAAAIAAB8AAAuAABQB8OhB77LB70fAAAmB76TB73XAABaB75lAACAAAAuAABQB79NAAAIB8FTB8EZB8BlAAAkB8DXAABaAAAuAAHOB8NfB8IlAABSB8MnB8LRAAFwAACOAAGYAABQB8mZB8XTB8SNAAAIB8UlAAAkB8WXAABaAAAuB8lfB8aNAAAIB8kLB8jnB8elAABSB8gRAAFwB8ipAADQAAHaAAC6AAB8AABQAAGEB9rNB9GhB85XB8sTAABaB84fB8vLAADaB8xDAAAeB8zlAABSB83ZB82RAAHkAABCAAAyAABQB9FlB88fAABSB8-DAADuB9ALAAEIB9ETB9DZAAAkAAEmAABQAAAuB9eLB9JDAAAGB9dZB9QTB9NXAABaB9PlAAAkAAAuB9cfB9ZXB9UlAABSB9WRAAHkB9YpAADQAAHaB9blAABSAAAuAABQAAGEB9qXB9plB9iTAABaB9mDB9lfAABSAABQB9ofAABSAABQAACAAAAgB9zlB9wTB9vXAABaAABMB9yfAABSAABQAAB-CBiTB_XfB-qXB-ThB-ALB97PAAAYB99NAAIaB9_lAABkAAB-B-CDAAHuB-KNB-FlAABkB-JZB-IRAAHkAACOAAAyB-MlAABkB-SPB-RZB-QnAABsAAGYAAAyAAB-B-VlAABkB-pZB-gNB-dDB-aLAAAGB-cPAAAIAACAB-fnAABsAAC6B-oPB-lDB-kLAAAMAAB8B-nnAABsAAC6AAB-AAAyB_WlB_DhB-4PB-vLAACAB-xDAADuB-zNAAAIB-3nB-2ZAABmAAHOAABiB_CNB-7DAADuB-9LAAEIB_BnB_AZAABmAAEmAABiAABMB_TDB_OPB_HNAAAIB_NnB_KZAABmB_MLAAAMAAB8AABiB_SNB_RLAAAGAAAgAABMB_VZAABmAABeAAAuCAnDB_6NB_lhB_clAADuB_kZB_jXB_gLAAAGB_inAAGUAADSAAAuAAAyB_nLAAAGB_pPAAAIB_5ZB_4XB_3dB_2rB_1bB_0pB_zlB_ynAACgAADSAACAAADqAAAiAADUAAE2AAAgAAEsCAMPCALZCAIhB__LAAAMCABpAAC-CAHXCAGdCAFnAAGUAADSAACoAABgCAKLAAAMAAB8AAEsCAmZCAVhCAUXCATdCASlAADuAAB-AACEAABMCAlLCAkXCAjdCAirCAhbCAgpCAflCAenAACgAADSAAB-AADwAAASAADUAACEAABMAAB8AAEsCBTLCBShCA1NCAslAAEICA0ZCAzXCAwPAAAICAynAAIYAADSAAAuAAAyCBBPCBAZCA5lAACACA_XCA-dCA9nAADsAADSAAGgAAAuAAEsCBRZCBQdCBPXCBOlCBNrCBMpCBLbCBKnAACgAADSAAASAADwAADUAAB-AABMAACEAAEsAAAeCBXPCBWNAAAIAAEOCBhhCBgNCBfXCBeZCBdRAAHkAABCAAEsAAEuAAEOAAAeCDMfCCjDCCKNCB_XCByhCBpLAAAGCBrlAADuCBxZCBwbCBvnAAGUAAE0AABKAAAyCB0LAAAGCB2PAAAICB-ZCB9rCB8bCB7RAAHkAAG4AAAiAAE4AAECCCJnCCCPAAAICCELAAAGCCIhCCHlAADuAAAuAAAgAABiCCWPCCThCCSnCCPlAADuCCRXAAGUAAAuAAE0CCVLAAAMAAB8CCiRCChXCCchCCblAADuAAB-CCgLCCfZAADeAAECAAB8AABMAAEkCDLhCDALCCtNCCqXCCpnAAIYAAE0CCslAAEIAAAuCC3PCC2ZCC1nCCylAACACC0XAADsAAAuAAE0AAECCC_RCC-lCC9XCC8ZAACKAAECAABMAAB-AAEkCDKNCDDPAAAICDJXCDIZCDHRAAHkAABCAAECAAE6AAAQAABUAABQCVRVCMYjCHlBCE0PCDbNCDUTAAAOCDWfAAD8CDYlAAB-CDaXAABMAABkCD5TCDefAABQCDkhCDhDAABUCDjLAAFEAAAGCDuDCDnLAAAMCDplAAB6CDrXAABaCDtrAAFCAADICDwlAAB6CD4LCDzXAABaCD3ZCD2RAAF4AAC4AAGkAAAGCERfCEAhCD9LAAAmCD_DAAAeAAAGCEKDCEDLAAAMCEFlAABSCEJnCEIRAAFwAAC4AADGCEMlAABSCEQnCEPRAAFwAAC4AAC6CEfhCEYLCEVlAACACEXXAAAgAABkCEeDCEbXAAAsCEdlAADuAABkAAAGCEvDCEoXCEjlAAAuCElnAABiCEnLAAAMAADGCEulCErLAAAMCEtZAAAyAAHUAABkCEzZCEynAAFOAAC6AAFeCF2DCE_hCE4TAABUCE6XAAAsCE8fAAAeCE-lAADuAABkCFtLCFKNCFDTAAAQCFFfAAEOCFHXAAGcCFJlAADgAABkCFWXCFNTAABaCFPfAAFKCFRlAAAuCFVRCFUZAADeAABmAACICFeTCFZlAAB6CFdRCFcZAAHgAAGeAACICFofCFnZCFilAAAyCFmRCFlnAAFOAAGiAACIAAGeCFslCFrZAAAyAAGeAABkCF1lCFwTAAB6CFyfAABSCF0XAAAuAAAYAACACG-LCGPTCF6lAAB6CF8XAABaCGINCF_hAAB8CGHZCGCfAABQCGERAADACGGnAAFOAAC6AAGkCGOhCGNRCGMZAACwAAGeAACIAAH6CGnfCGSXAAFKCGeNCGVhAAB8CGXlAABSCGdZCGaRAADACGcnAAFOAAC6AAGkCGglAABSCGmhCGlRCGkZAACwAAGeAACIAAH6CG1ZCGqlAAAyCG0XCGxhCGuNAAB8CGwRAACwAACICGznAABiAAC6AABkCG9hCG6XCG5lAAAuAABmCG8NAAB8AAGeAAFeCHOXCHBlAAAuCHNhCHMRCHFfAAFKCHHTAABaCHLZCHKNAADAAAAGAAA6AABCAACACHehCHdZCHcRCHTlAAAyCHXTCHWNAADAAAAGCHbfCHaNAADAAAAGAABkAABCAAEmCHklCHhTAAB6CHjfAABSAAAYAACACKBNCIgPCIDhCHqLAAB8CHsDAAFgCH4TCHvfAABQCHxlAAB-CH3RCH0XAABMCH2ZAADAAACqAACOCICZCH7lAAAwCH9XAABMCIBfCIARAADAAACOAABkAAECCIRTCIGfAABQCIIlAAB-CIQDCILpAADwCIPRCIOdAACEAACoAACkAAAeCITXAABMCIfZCIWlAAAwCIeDCIdfCIabAAASCIcdAACEAACuAABkAAEKAAAWCJWDCIvXCIkLAAGcCImhAAAsCIsfCIpTAABQCIrlAAAuAACACIulAAAuAACACJLTCIyfAABQCI8LCI1lAADgCI3pAAHKCI7ZCI6RAADAAACkAACqCJGhCI_lAADuCJFZCJCRAADACJEpAAC-AACkAACqCJKZCJJlAAAyAACAAAHSCJRfCJQZCJPRAADAAAIUAAAWCJVZCJUlAAAyAABkAAAWCJoLCJdTCJafAABQCJchAAB8AAAeCJnZCJgRAADACJmXCJjnAABiCJlhAAB8AAC6AAIUAAECCJ2TCJrfAABQCJ1hCJ0RCJvZAADACJzXCJylAAAuAAA6AAEmAABCAAAeCKAXCJ5lAAAuCJ_fCJ-RCJ9ZAADAAAA6AABCAACyAAE6CK9TCKEfAABQCKuhCKdPCKSLCKJDAAAMCKLlAACACKNXAAAgCKRZCKQRAACwAAC4AACqCKcDCKVXAAAsCKXlAADuCKZpAAC-CKbdAAGGAACoAAAGCKjDCKgXAAAsCKilAADuAAG0CKtLCKslCKnXAAAuCKrRCKqZAAAyAAGeAACIAAG0AAAGCK8LCK7DCKyPAAAMCK2XCK1lAAAuAAG0CK6nCK5ZAAFOAAGeAADSAAAeAADaCLxXCLOhCLBDAAAsCLNLCLEPAAAgCLGlAAAuCLMfCLLRCLKZAACwAAECAACIAAG0AAAGCLmfCLdDCLSlAAAuCLYLCLXRCLWZAADeAAECAAC4CLcPCLbnAABiAADGAACACLlLCLglAAAuCLkZCLjnAABiAAC6AAECAAAGCLolAAAuCLwDCLvZCLuLCLtnAABiAADSAADaAABmAAAeCMXPCMEhCMDZCL-LCL3lAAAqCL9fCL6DAAAMCL8RAACwAAC4AABkCMCDCMBnAAFOAAGKAAAGAAAWCMQfCMLDCMKZCMJnAAFOAAGKAAAWCMPnCMOZAAFOAAAWAAB0CMWDCMVnCMUZAAFOAAAWAABsAAAeAAHACRwNCPRBCNIPCMdTAAAOCM3fCMohCMhLAAAmCMjDAAAeCMnRCMmnAAFwAACcAACOCM2DCMrLAAAMCMvRCMunAAFwAACcCMxlAABSCM1ZCM0pAADQAAGuAACKAAA2CNHZCM-DCM7XAABMCM9lAAAwAABkCNGhCNBRAADACNDXAABMCNFlAAAwAABkAAA2AAEaCOWDCNhTCNWhCNNfAAAeCNPlAADuCNRXAABaCNVRCNUZAADAAAH8AAGsCNYLAAAQCNglCNbfAABSCNdXAABaCNfZAAAkAAH-AACACNzfCNkhAAAeCNwLCNtRCNoXAAGcCNqZAADACNslAABSAAH8CNvlAABSAAGsCNylAABSAACACOLXCOKZCN3RAADACN5LAAGcCN9hCN8lAADuAAGsCOJlCOIbCOHdCOGpCOFrCOEnAACgAACcAACeAADqAADiAAAcAACAAAEaCOVlCOOhAADuCOULCOTRCOSZAADAAAEaAAIWAAAYAABkCPCLCPBhCOiTCObfAADCCOdlAAIECOhRCOgZAADAAAH8AAGsCOsfCOpRCOmZAADACOolAABSAAH8COrlAABSAAGsCOwRCOvZAADAAAEaCPAlCO_XCO-ZCO9bCO8dCO7nCO6pCO5rAACgAACeAAGuAACcAAEcAAGwAAEaAAIWAAGsAAA2CPQhCPPRCPGZAADACPOlCPNXCPKTAABaCPMfAABSAAEaAAEmAAA6AABCAAA2CQZTCQYfCPtPCPehCPXLAADCCPZlAAFoCPbXAABMCPdrAAFqAACeCPglAAFoCPsDCPjXAABMCPrZCPmLAAAMCPoRAADACPqnAAD2AACcAAH8AAA2CQJDCP4lCPxhAADuCPzLAAIOCP1XAABkCP3ZAABmAAH-CQAhCP7XAAHuCP_RCP-ZAADAAAH8AAGsCQILCQHRCQEXAAGcCQGZAADAAAH8AAGsAACACQNLCQMhAADCAAA2CQXlCQWnCQVRCQSXAABkCQUZAABmAAEmAABCAACcAAGyAACWCRvfCRADCQ1XCQePAABMCQiRCQhZAADAAAECCQ0lCQlhAADuCQnLAAGcCQzpCQyrCQxZCQwbCQvdCQunAACgAACcAAEgAACsAAECAACeAADqAAGsCQ_ZCQ8PCQ7nCQ6dAACEAAEgAACcCQ-RAADAAAIUAAAWCRQPCRPZCROhCRFRAADACRHXAABMCRNnCRMLCRLlAAAwAAIcAACOAACcAAA2AAECCRoLCRnnCRWRCRVZAADAAAECCRmhCRlXCRkZCRjbCRidCRhlCRgpCRfrAACgAACeAAGuAAGsAAEgAACsAAECAAIUAAA2AACcCRuXCRtRCRsZAADAAAECAABCAAE6AACWCTkPCSpBCSSDCSPhCSCTCR3fAAAeCR5LAAAMCR7lAADuCR9XAABaCSBRCSAZAAF4AAH8AAC4CSEfAAAeCSGlAADuCSOZCSNXCSKLAAAMCSMnAAGUAACcAABkAABmCSRLAAAMAAB8CSoLCSnhCSWfAAAmCSeTCSZlAACACSdRCScZAAF4AAH8AAC4CSglAACACSmZCSlXCSknAADsAACcAABkAABmAAA2AAAGCTjfCTETCS_hCS0LCSvlAACACSxXAAAYCSzrAAE-AACeCS-DCS3lAADuCS5XAAHuCS9ZCS8nAAD2AACcAAH8AAAGCTDDCTCLAAAMAAB8AAA2CTUDCTPhCTOnCTJLAAAMCTNZCTMrAAFsAACeAAECAACcCTTnCTSLAAAMAAB8AACcCTihCThLCTgnCTfZCTeRCTblAACACTdXAADsAAIcAAC4AAECAACcAAAGAAA2AACWCUcBCUDDCTwhCTrTCTqlAADuAAB-CTtfAAAeCTvlAADuAAB-CUCLCUBRCT4TCT1ZAAHgCT3XAABaAAGeCT8fCT7lAABSAAB-CUAXCT_ZAADeAAEaAABoAACIAAB8CUbLCUalCUHfAABSCURTCUQRCUPrCUMXAABaCUOZAAAkAAGeAACeAACICUZRCUYhCUXXCUWZAACKAAEaAABoAAA2AACIAAB-AAAGCVQfCUzTCUylCUpDCUihAADuCUonCUlXAABkCUnZAABmAAGeAACcCUxLCUwnCUtXAABkCUvZAABmAAGeAACcAAAGAAB-CVBDCVAXCU_RCU6hCU5lAADuAAB-CU-LCU9ZAADeAAECAAB8AACIAAHACVPLCVOXCVNRCVMlCVLrCVKZCVJhAACKAAA2AAECAACeAAB-AACIAAHAAAAGAACWCcvBCZUDCXJPCWCfCVpTCVYhAAAeCVijCVbNAAD8CVdLAAAMCVhRCVgnAAFwAADGAAC4CVklAABSCVoZCVnXAABaAAAuAAAyCV1jCVsNAAD8CVuhAAAeCVwLAAAMCV0RCVznAAFwAADGAAC4CV3hAAAeCV5lAABSCWBZCWAXCV9LAAAMCV_rAAD6AACeAAAuAAAyCWoTCWfjCWQhCWHLAAAMCWJNAAFgCWLXAABaCWPRCWOZAAF4AABEAAC4CWSLAAAMCWaNCWZZCWWbAAAUCWYdAAD0AACQAABECWeRCWdZAAF4AABEAAC4CWhXAABaCWnZCWkLAAAMCWmlAAAkAAAuAABECXIjCW5NCWslAAB-CWuhAAFgCW4ZCW3XCW2bCWzLAAAMCW1rAADyAADOAABAAABkAABECXFhCXEnCW9LAAAMCXDRCXAlAADuCXCXAAGUAABkAAC4AADMCXHLAAAMAADCAABQCYxNCYWjCXTfCXOhAAAeCXQLAAEOCXSlAABSAACACXxTCXehCXXXAABaCXdZCXalAAAkCXcRAAHcAADYAABECXmLCXlZCXiRAAHgCXkbAAAUAADWAABECXoXAABaCXqbAAAUCXwRCXvZCXulAAAkAACAAABEAADWCX5hCX0lAADuCX4XCX3nAAGUAADMAABkCYHLCX8lAADgCYGXCYFZCYEbCYBRAADeCYDpAAHKAAHiAABAAABEAABkCYVXCYUbCYTZCYSdCYRrCYQRCYPlAACGAACAAADcAADOAACSAABEAAAcAAAYCYiTCYZXAABaCYhlCYchAADuCYgnCYfZAAAkAABEAABiAAAuCYwfCYllAABSCYvZCYuXCYphAAAeCYtLCYsRAADeAAGsAACAAAAuAAAyAABQCZTXCY0TAABaCZGfCZFRCY4hAAAeCZCjCY9LCY8ZAADeAABECZBdCZAlAABSAACAAACECZElAABSAAB-AACICZSjCZRRCZMhCZLlAADuAAFoCZQLCZPZAADeAABEAADCAACIAABQAABMCbmjCaZPCZ2NCZZfAAD8CZpTCZihCZdLAAB8CZhRCZgZAAF4AABEAACOCZoZCZlXAABaCZnlAAAkAAA4AABECZ1hCZsLAAB8CZulAAB-CZ0nCZzRCZyrAADyAADOAACOAADMAABICaYLCaJhCZ6fAAAmCaATCZ_RCZ-ZAAF4AABEAAC4CaInCaHRCaElAACACaGXAADsAABkAAC4AADMCaRTCaMXAABaCaQRCaPZAAF4AABEAAC4CaXfCaWRCaVnAAFwAAC6AAC4AABIAAAGCbPLCa2NCadhAAB8CanTCagXAABaCamlCalnCakZAAAkAABEAABcAAA4Ca1fCayXCaxZCasRAAHYCawbCavpAADQAAHaAADWAABECa0lAABSAAA4AABICbOXCa5TAABaCbFfCbERCbDZCa-hAAH4CbCdCbBlAABSAAH6AACEAABEAACICbNRCbMhCbLlCbKZAACKAABEAAFoAABIAACIAABMCblNCbkXCbTTAABaCbZfCbYRCbXZAAHYAABEAABCCbjhCbiZCbhRCbgdCbflAACGAAHmAABGAABCAABEAABIAACMAAAGCcuhCcDPCb0LCbrfAAAmCbzTCbyZCbvXAABaCbxlAAAkAAAuAABEAABQCb6TCb5ZCb4RAAF4AACOAABECcCfCcBNCcAnCb_RAAFwAACOAACcAAAGAABQCchNCcSXCcHTAABaCcRfCcKlAABSCcQZCcPLCcORAAH4AAGsAAGyAAAyAABQCcgLCcflCcWfAABSCceTCcdnCccRCcbZAAAkAABEAADYAABiAABQAAAuAACMCctLCcsRCcrXCcmTAABaCcqfCcpZAAH4AABEAABQAABMAACIAAAGAAA2CjLTCg4fCe3DCdaXCc1hAAHuCdLjCc-NCc5PAABoCc7LAAHsCc9lAABkAACACdKRCdJZCdCLAADeCdElAABkCdIPCdHnAABsAADGAACAAABEAAC4CdNlAABkCdZZCdSPCdRnAABsAACcCdYNCdXLCdWRAADeAAGsAACAAAB-AAAyCeijCeJNCdoPCdfhAAFgCdhbAAD4CdjlAAB-CdndCdmrAADyAACUAACQCd2LCdrbAAImCdtlAADgCd1dCd0RCdzZCdynAAD2AAH0AABEAADWAACQCeEhCd5bAAGACeDZCd8lAABmCeCRCeBdCeAnAAD2AAH0AACQAADWAABECeIlCeHZAABmAABEAACACehPCeahCeNLAAAMCePbAAGACeZRCeYdCeXZCeUlAABmCeWnAAD2AAH0AABEAACQAAC4CegRCefnCeeZAAD2AABEAAH0AAC4AABMCesPCerlCeqnCenhAADuCepZAABmAABEAABiAAAuCe2NCe1lCe0nCexhAADuCezZAABmAABEAABiAAAuAABMCgHjCfoNCfRPCfMhCe9LAAB8Ce_XAABoCfBbAAD4CfLRCfKZCfFlAABmCfJdCfInAAD2AAH0AACQAABEAACOCfOXAABoCfQlAAB-AAA4CfhLCfUhAAB8CfcXCfbZCfYlAABkCfanAABsAAC6AABECfgnCffZAAD2AABEAABcCfnXCfmZCflRAAIqAABCAABEAACMCgGLCf7PCfwhCftXAAAYCfvdAADiAACSCf2XCf1ZCf0nAABsAAC6AABECf6nCf5ZAAD2AABEAABcCgFXCgERCf_lAABkCgDZCgChAAIsAAH6AAAwAACIAABMAAAGCg3hCgkLCgPPCgMXAAAYCgOlAACAAAAuCgfNCgYlCgTXAABkCgXnCgWZAABmAABEAABiCgeXCgdZCgcRAAIsAAGsAAAyAAAuCgjXCgilAABkAAB-AABMCg2NCgvXCgolAABkCguZCgtPCgsnAABsAACcAAGyAAAyCg1nCg0lCgzZAABmAABEAAAuAABiAAAGAAA2CjKjCiTNCh4DChJPCg-hAAFgChAlAAB-ChIZChDpAADwChHdChGrAADyAADUAACSAABEChbhChMlAADuChaZChZXChQpAAC-ChYdChXRChULAAB8ChWnAAGUAADSAACkAACSAAIoAABEChnLChelAADgChmZChlXChiRAADeChkpAAHKAACkAAIoAABECh3dCh2XCh1ZCh0rChzbChylChxpChwnAACgAADSAADqAACAAADmAADUAABEAADkAACSCiShCh7LAAB8CiFPCiERCh_lAAB-CiDZCiCrAADyAADUAABEAACOCiRRCiQZCiPXCiOdCiNrCiMlAACGAACyAADUAABGAACMAABEAABCAAAeCivPCiqhCifLCieRCiZlAACACidZCicrAAE-AADUAABEAAC4CipDCioRCijlAADuCinZCimrAAFsAADUAABEAAC4AAAGCiuDCitLAAAMAADaAAAeCi_LCi-RCi9XCi8ZCi7dCi2DAADeCi6hCi5lAACKAAG0AAAeAACEAABEAABMAACICjJhCjIDCjHXCjGRCjFlAADuAAG0AACIAABMAAAGAADaAACWAAAKDDWPCvpVCmmjCkLXCjSNAABMCjwhCjVLAAAgCjjBCjeFCjZTAAAKCjblAAAuCjdnAABiAAAECjglAAAuCjinAABiAAAECjllAAAuCjvfCjoTAABQCjubCjtZCjsnAABiAAAEAAAkAAAUAABSCjylAAAuCkKDCkBBCj8LCj3TAAE6Cj5fAAEuCj7nAABiAAAECkAFCj_nAABiAAAEAAEICkJfCkETAABQCkIbCkHnAABiAAAEAAAUAABSAADuCljTCkiNCkPfAABQCkRlAAB-CkhBCkYDCkVLAAAQCkXdAACEAACCCkghCkbLAAB8CkfRCkedAACEAACCAACOAADuAABSClChCkzLCkmfAABQCkwBCkvZCkqlAAAqCksDAABUCkunAAFOAAACAAAACkylAACAAABSCk1fAABQCk9BCk8ZCk5DAABUCk7FAAAKAAAGAAAAClBZClAnAAFOAAACAAAACleDClFfAABQClTBClIFAAAKClOLClNZClMRAAHgAAC4AAAAClSnClRZAAFOAAAAAAACCldlClYFClXZAAAyAAAAClcnClbZAAAyAAAAAAACAABSClinClhZAAFOAAAAAAACCmlBCmgfCl3NClolAAB-CluDClrLAAEOCltdAACEAACCCl2hClxLAAB8Cl1RCl0dAACEAACCAACOAADuCmNhCmELCl7lAACACl9FAACWCl_bAAAiCmDRCmCZAACwAAAAAAC4CmGFAACWCmMRCmLZCmKnAAFOAAACAAAAAAC4CmbDCmULCmRlAACyCmTdAAEUAACCCmWFAACWCmanCmZZAAFOAAAAAAACCmfnCmeZAAFOAAAAAAACCmklCmjZAAAyAAAAAABkAABaCsgFCpXBCnkDCm_LCmsXAACMCmuTAAAKCm6fCmxNAAAGCmzhAAAeCm5ZCm2lAAA8Cm4dAABGAACCAAAACm-lCm9ZAAA8AAAAAABkCnPNCnCXAABMCnIfCnFlAAG0CnHdAACEAACCCnKTAAAKCnOlCnNZAAAwAAAAAABkCnjhCnaXCnTTAAAKCnVlAAA4CnXfAAAeCnZnAABcAAAECncTAAAKCnefAAAeCnilCnhZAAA-AAAAAABkAAB8CoENCn7hCnyfCnpXAABMCnrLAADaCntlAAG0CnxRCnwdAACEAACCAACOCn0XAABMCn2TAAAKCn6lCn5ZAAAwAAAAAABkCn9XAABMCn_TAAAKCoDfCoClAAG0AADuAAHuCo6LCobhCoOfCoJXAADkCoLbAADmCoNdAADoAACCCoWXCoRlAACACoTTAAAKCoVnAADsAAAECoYTAAAKCoalAACAAABkCo5lCouXCoffAAIoCohTAAAKCotbCospCorZCoqdCopnCoorAACgAAC8AAC6AAIeAAFeAAC-AAGACowTAAAKCo4fCo3nCo2pCo1ZAAHqAAAAAAC-AAACAAHuAADuCpWhCpVlCo-TAAAKCpGfCpBXAAIoCpFRCpEZAAHqAAAAAACOCpUXCpTbCpSpCpRZCpQdCpPnCpOrAACgAAHQAAHMAAHyAAHwAAHKAAImAAHsAADgAAB8CrNTCqcfCppNCpcXAABMCpelAAFoCpkhCphLAADCCpjdAACEAACCCpoDCpndAACEAACCAADuCp_DCpyXCptLAACMCpvlAABkCpxhAABIAAB8Cp4lCp1LAAHmCp3ZAABmAAAACp6hAABICp-ZCp9nAAD2AAACAAAACqTLCqKhCqDXAAAYCqFlAACACqHbAAAcCqJdAADiAACCCqSlCqNXAABkCqRnCqQZAABmAAAAAAACAADuCqblCqWXAABkCqanCqZZAABmAAAAAAACAADgCq4DCqnXCqgNAABMCqiLAACMCqmpCqlhAABYAAB8AADQCq3lCqsNCqrZAAAwAAAACq2pCqxLCqwZAAA8AAAACq1ZCq0hAAA-AAB8AAAAAADQAABSCrMhCrHNCrGpCq9XAABMCrFlCrALAACACrERCrDdAACEAACCAACOAABSAADQCrLLCrKpAADqAADQAAEOAAAeCsfXCroDCrZlCrSLAACMCrUNAABMCrYbCrXhAAA4AAB8AAAUCrnbCrmfCrdNAAASCrfLAACMCrlZCrkhCrjnAABcAAAEAAB8AAAkAABSAAAUCsWfCrrNAABMCsFLCr2hCr1bCrwlAACACr0ZCrznAADsAAAEAAAkAAAUCsEbCsDZCsCpCsBlCsAdCr_nCr-rAACgAAC8AAC6AAEgAADuAAC-AAECAAAUCsVlCsUbCsThCsSpCsRZCsQdCsPnCsOrAACgAAHQAAHMAAEgAAECAAHKAAB8AAAUAADgCsehCsZNAABMCsdLCsclAACAAABSAAEOAAAeAABaCtCNCs1TCsmfCsllAAFoAABWCs0BCspXAABMCsznCsuRCstdAACEAACCCsypCsxbAAASAAGmAACaAAACAACWCs3XAABMCtBBCtAfCs_nCs-pCs9dAACEAACCAACaAAACAAEWAABaCukLCtrTCtUhCtLfCtIXAAAYCtKlAACAAABWCtTBCtQXCtPlAACAAABWCtSlAACAAABWAACWCtqDCtfBCtYXAAE6CtenCtdRCtcZAAHgAAAAAAC4AAACCtpfCtolCtjXAABkCtnnCtmZAABmAAAAAAACAABWAACWAAA2CuNBCt2fCtxhCtwlAACAAABWCt1DCt0pAAEoAACaAAA2CuMXCt7hCt6lAACAAABWCuLDCuKbCuJlCuIpCuHZCuGdCuFnCuErAACgAACeAACcAAEcAAEaAACaAABWAAEeAAA2AAEWCujfCuiXCuhlCuShAACACugbCufpCueDCudZCucdCubnCuarAACgAACeAACcAAEgAAECAAA2AACaAAAUAABWAABaAACWCvoDCvLBCvKhCu9XCusTCurlAAEKAABWCuufAAAeCu8bCu7lCu6pCu5ZCu4dCu3nCu2rAACgAACeAACcAAEcAAEaAACaAABWAAEeCvJnCvAfAAAeCvITCvHRCvGZCvFlAAEiAABWAAAAAAC4AAEWAAACAAB8CvnfCvWTCvVlCvQXAABkCvUnCvTZAABmAAAAAAACAABWCvmXCvlbCvklCvjpCvinCvhrCvgZCvfdAACgAAEgAAECAACeAACcAACaAABWAAAUAABaAACWAAAGC9FFC20BCyrDCxeXCwVTCvwLAAE6CwGjCvzNAAHACv1fAACWCv3hAAA2Cv9RCv6nAAISCv8lAAIcAAAECwFZCwAnAAF-CwEbCwDlAAIcAAAEAAGmAADACwOlCwJfAABkCwLhAAEKCwNNAAHAAAB8CwUnCwRNAAHACwThAAB0AAB8AAAECw_fCwqLCwZNAAAGCwbhAAAeCwdjAACWCwflAACyCwjRCwinAAEQAAAECwpZCwobCwnpAAEoAAC2AABKAAAyCwsjAACWCw0NCwvlAAG0CwzbCwynAAG-AAAEAABKCw4RCw3hAAAeAAB8Cw-ZCw9bCw8hAAAeAAB8AAGmAADACxdjCxOlCxDNAAB-CxFLAAGyCxJRCxIhAAA2AADCCxNbCxMhAAA2AADCAAGmCxcnCxRLAAIGCxbbCxYNCxVpAADwCxXrAADyAACYCxahAAA2AADCAABAAAAEAABQCyEjCxtNCxifAACWCxklAAB-CxsTCxnLAAAGCxrnCxqZAAF-AAAAAAACAABkCyDRCxwfAACWCx6TCx1LCx0ZAAHgAAAACx5nCx4ZAAF-AAAAAAACCyClCx9LAAGyCyBnCyAhAAA2AADCAAACAABkAAGoCyqlCyVfCyILAACyCyKNAAG0CyURCyTnCyQTCyPZAABmAAAACyShAAAeAAB8AAACAAGoCypTCygLCyfZCyahAACACycNAAAGCyeRAAHgAAGoAAAACyoZCyjNAAG2CynRCymhAAEiAAB8AAGoAAAAAABQAAAuC1jhCzgLCzNXCzCfCyxTAAAYCyzNAADaCy1lAACACy3jAACWCy7RCy6nAADsAAAECzBZCzAbCy_pAADqAAC2AABKAAAyCzElAACACzIjCzHnAADsAAAECzMTCzLnAADsAAAEAABQCzdjCzQNAAB8CzcRCzTfAACWCzVlAACACzbTCzanCzZZAAF-AAAAAAACAABkAAGoCzflAACAAAAuC0aNC0BjCz0XCzlTAAHACznfAACWCzplAAB-CzzbCzynCztpAADwCzxRCzwrAADyAACYAACOAAAEAABACz2fAACWCz4lAAB-C0ATCz_nCz-RCz9ZAAF-AAAAAACOAAACAABkC0NXC0ETAAHAC0MfC0HlAAG0C0LbC0KnAAG-AAAEAABKAABQC0ZlC0QfAAG0C0YnC0XRC0WTC0VZAAG2AAAAAABQAACOAAACAAAuC08jC07XC0oTC0ffAACWC0nRC0mbC0jnAAISC0llAAIcAAAEAAHIAACOC0qfAACWC06lC05RC04bC03ZC02pC01dC00nC0zrAACgAAIgAAIkAAGWAAIiAAHOAAHIAACOAAIOAAGcC1iXC1hlC1QTC1BfAABkC1PRC1ObC1NZC1MpC1LdC1KnC1JrAACgAAHQAAHMAAGWAAHKAAHOAAHIAACOC1gfC1fRC1ebC1dZC1cpC1bdC1anC1ZrAACgAAHQAAHMAAGWAAHKAAHOAAHIAACOAABQAADgAAGcC2LjC1oNC1nlAAB-AADuC2AXC1tTC1slAAIcAADuC1vfAACWC1_LC1-lC19bC18pC17ZC16dC15nC14rAACgAAC8AAC6AAIeAAFeAAC-AAGAAADuAADCC2KRC2DfAACWC2JTC2InC2HZAAF-AAAAAAACAAHuAAGoC2zXC2UNC2TlC2QfAAG0C2STAAHAAABQAADuC2yLC2xlC2wbC2lTC2afAABAC2kpC2jZC2idC2hnC2grAACgAAC8AAC6AAHEAAGEAAC-C2vZC2upC2tdC2snC2rrAACgAAC8AAC6AAHEAAC-AAGEAAFiAADuAAB8AAAsC6WTC4dfC3WXC25lAABkC3JhC28LAAAYC3GjC2_NAABoC3BDAAA2C3FRC3EnAABsAAAEAACOC3InAABsAAAEC3VDC3QjC3NNAABoC3PnAABsAAAEC3UZC3TnAABsAAAEAAAyAADuC4IjC3tNC3alAAB-C3khC3dLAAB8C3fbAAD4C3jnC3irAADyAAHGAAACC3sDC3nbAAD4C3rnC3qrAADyAAHGAAACAADuC4HRC36DC31lC3yLAAGyC30ZAABmAAAAC35nC34ZAAD2AAAAAAACC4ChC4BLC3-lAACAC4AdAADiAACCAAGcC4GnC4FZAAD2AAAAAAACAAGoC4QDC4PlC4OnC4NZAABmAAAAAAACAAAuC4chC4VLC4UlAACAAAAuC4bNC4alC4ZZAABmAAAAAAAuAAGcAAAsC5ljC42hC41pC4iNAADwC4kLAADqC4mDAAA2C40XC4zbC4yZC4xdC4wlC4vnC4urAACgAADUAADSAABSAAGWAAHOAAHIAAGcAADQC5kDC47NC46pAADwAADQC5RRC5ALC4_lAAGyAABSC5QXC5PbC5OlC5NpC5MZC5LdC5KnC5JrAACgAADUAADSAAICAAH2AADQAABSAAIAAAGqC5jXC5ipC5hlC5WLAAGyC5gbC5fZC5edC5dnC5crAACgAADUAADSAAHCAADAAAGmAABSAACkAAGoAAAeC6VXC6EhC6DlC5qLAACAC6CpC6BbC52DC51ZC50dC5znC5yrAACgAADUAADSAAGgAAEsC6ANC5_ZC5-dC59nC58rAACgAADUAADSAAGgAAEsAAEOAAFGAADQAABSC6UDC6TZC6SbC6RpC6QdC6PlC6OnC6NrAACgAADUAADSAABSAAGgAADQAAFGAAEsAAAeAAFKC78jC77XC6yNC6blAAB-C6xfC6wbC6nhC6gLAAB8C6mZC6jpAADwC6lrAADyAACYAAAkC6vDC6uZC6rpAADwC6trAADyAACYAAAkAADuAAAUAABSC7iLC6_hC62lAACAC6-fC69bC68RC67nAADsAAAEAAGOAAAUAABSC7PDC7ObC7LfC7KRC7FlAAGyC7JZC7InAAIGAAAEAAAkAAGOC7NlAAGyAABSAAAUC7hfC7gRC7flC7ebC7dpC7cZC7bdC7anC7ZrAACgAAC8AAC6AAEgAAECAAC-AAAUAADuAAGOAAAeC76DC73fC72bC7nhAAA2C71lC70RC7zpC7yZC7xdC7wnC7vrAACgAAIMAAIKAAEgAAECAAIIAAGOAAIEAAAUC75hAAA2AADCAAAQAABaC9EfC9DXC8ihC8hlC8CLAACAC8gbC8RNC8QpC8PZC8IDAAH6C8OdC8NnC8MrAACgAAG6AAE0AAEgAAECAAFSC8fDC8eRC8dZC8cpC8bdC8anC8ZrAACgAAG6AAE0AAEgAAFSAAECAAGOAAAQAAAUAAB6C9CDC9BbC9AZC8zNC8ypC8xlC8qLAAAGC8wdC8vnC8urAACgAAG6AAE0AAEgAAB6AAFSC8_LC8-pC89dC88lC87nC86rAACgAAG6AAE0AAB6AAEgAAFSAAB8AAECAAAUAABUAABaAABQDB1jDB0XC_xTC9ofC9LNAABoC9bLC9OhAAAYC9abC9RlAABAC9ZDC9UBAAAaC9YZC9XnAABsAAAEAABEAADuAAA0C9nDC9mbC9flAABAC9lhC9kZC9jnAABsAAAEAABEAAEIAAA0AAAGC_EBC-TDC-SbC9tLAAAaC95NC9wlAAB-C94ZC9zhAABwC91pAADwC93rAADyAACYAABEC-DhC-CZC99lAAEKC-BRC-AnAAB0AAAEAAC4AABEC-RRC-QlC-PpC-OZC-NdC-MnC-LrAACgAADIAADGAACSAABEAADEAAEIAAC4AAA0C-nNC-khC-jbC-YLAAB8C-iZC-blAAB-C-dpAADwC-hRC-grAADyAACYAACOAABEAAA0C-mlAAB-AADuC_DLC-0hC-zbC-yRC-tlAACAC-xZC-wnAADsAAAEAABEAAC4AAA0C_CbC_BZC_ApC-_dC--lC-9nC-8rAACgAAC8AAC6AADuAACSAAC-AABEAAA0AAAGC_INC_HlAAB-AABSC_chC_bRC_alC_NLAACAC_ZbC_YdC_XZC_WpC_VnC_UrAACgAADUAADSAADQAABEAACSAAA0AABSAAC4C_wLC_vRC_ulC_tbC_spC_rDC_qZC_pdC_onC_nrAACgAADUAADSAACSAABEAAAeAADQAAA0AABSAAC4AADaDBzBDBKfDATNDASbDABDC_4LAAEOC_6lAAB-DAAZC_9pAADwC__rAADyAACYAABEDAPhDAELAAB8DAOZDAHlAAB-DAJpAADwDANRDAMrAADyAACYAACOAABEDARlAAB-AADuAAA0DA1LDA0bDAdhDAYlAACADAcRDAbnAADsAAAEAAC4DAnDDAmRDAhlAACyDAlZDAknAAEQAAAEAABEAAC4DAzZDAypDAxdDAwlDAvnDAurAACgAAC8AAC6AADuAACSAAC-AABEAAA0DBJDDBIbDA5hAAAeDBHRDBGlDBFpDBEZDBDdDBCnDBBrAACgAADIAADGAACSAABEAADEAAEIAAC4AAA0AAAGDBylDBNNAAB-DBhLDBQhAACADBgbDBfDDBeRDBdZDBcpDBbdDBanDBZrAACgAADOAADMAACSAADKAABEAAC4AABIAAA0DBxDDBwbDBvpDBuZDBthDBsdDBrnDBqrAACgAADOAADMAACSAADCAABEAADKAAA0AAAGAAB4AAAKAABuDDVXDCkTDCjlDB6fAABkDCiBDCPDDB-LAAE6DCObDCBhAAEKDCNNDCMpDCLZDCKdDCJnDCIrAACgAACeAACcAACSAABEAACaAAB8AAA0DChhDCSLAACADCgNDCfbDCepDCdZDCcdDCbnDCarAACgAACeAACcAACSAABEAACaAAA0AAAGAAA2AACWAABWDDUfDDTBDC8DDC7lDCqLAACyDC6bDC5pDCuhAAAeDC4NDC3ZDC2dDC1nDC0rAACgAACeAACcAACSAABEAAB8AACaAAA0AABWDDShDDBLDDAlAACAAABWDDRNDDQbDDPZDDOpDDNlDDMdDDLnDDKrAACgAACeAACcAACSAABWAACaAABEAAA0AAAGAAA2AAAKAABQAABuDRcFDKxBDHYDDE3VDD2jDDpXDDehAAA2DDglAAAuDDoLDDjTAAAKDDnRDDmnAABiAAAEAAC0AACADDrhAAA2DDxLDDwZDDvRAACiAAC0AAAADD1nDD0ZAAFOAAAAAAACDEYNDELhDECXDD7TAAAKDEBRDD-lAAA4DEAnAABcAAAEAAC0DEETAAAKDEGfAAAeDEKZDEJRAADAAAC0AAAADENLAAAGDEXRDESXDERnAAEEAAFUDEWnDEVdAAHCAACCAAACAAC0DEihDEdXDEclAAA4AAB-DEfTAAAKDEhfAAAeAABoDE2LDE1RDEmTAAAKDEwfDEvrDEsXDErlAAIoAAB-DEuZAACiAAAAAADyDE0XDEznAAFkAAEAAABoAAC0AAB8DGRNDFWjDE7hAAA2DE9LAAAGDFVnDFETDFBXAAISDFDZAAF-AAAADFGfAACWDFUXDFTbDFSrDFRZDFQdDFPRDFOlAACGAACAAAC0AADiAAFcAAE-AAAcAAAYAAFUDF8XDFhhDFeTDFblAAEKDFdnAAB0AAAEDFgfAAAeAABQDFjLAAAGDF7lDFuTDFnfAABkDFtrDFsRDFrnAAFMAAFUAAC0AAE-DF6bDF5ZDF4rDF3dDF2pDF1nAACgAAFUAADqAAFIAAE-AAGCAAAiAACADF-LAAAGDGQhDGPnDGOlDGNdDGEfAAAeDGMpDGLRDGKTDGJZAAEiAAAAAABQAAC0AABgAACCAAAuAAACAAAgDG1jDG0XDGdTDGWhAAA2DGYlAAIcDGcZDGbnAAF-AAAEAAAwDGffAACWDGzlDGydDGxrDGwRDGlhAAA2DGvLDGuZDGtbDGsnDGrpAACgAAFWAAFYAAASAAFQAADCAAC0AAFaAACEAAFoAABMDHXXDHWlDHBTDG6hAAEKDHALDG_RDG-ZAAEMAAFQAAC0AAB8DHVfDHUrDHTRDHGhAAAeDHSLDHRdDHQZDHPbDHOnDHNpAACgAADwAAEAAAASAAFQAACEAAB8AAC0AADyAABQAAB-AABMDJWhDJVLDIKNDIJRDH4XDHlVDHgjAAB8DHifAADaDHkdAAHCAAFIDHnjAAB8DHpfAADaDHzlDHyrDHtZAACKDHxTDHwnAAFMAAFOAABQAAFaDH3TDH2nAAFMAAAEAABQDH8VDH7ZAADAAAAADH-jAAB8DIIlDIHnDIGdDIDfAADaDIFZAACKAAAAAACCAAACAAAuAAC0DIsVDIZjDISXDIPlAAAuDIRnAABiAAAEDIYZDIVlAAAyDIXnAAFOAAACAAAADIrrDIqlDIhfDIeXAAIoDIgZAAHqAAAADIjTAAAKDIpXDIoRDInZAACKAAEGAAC0AABoAAB-AADyDJAjDI_XDI0TDIzZDIyRAAFmAAC0AAFQDI2fAACWDI-lDI9RDI8rDI7ZAACKAAFQAAFaAAC0AAFoAABMDJUXDJTlDJSRDJLTDJGfAABkDJKrDJJZAACKAAFQAADyDJRfDJQrDJPZAACKAAFQAADyAABQAAC0AAB-AABMAAAMDKwLDKDjDJ2XDJdVDJclAAAuAADuDJ1rDJiTDJhlAAIcAADuDJkfAACWDJ0lDJzdDJyRDJxZDJqNAACGDJwbDJvnDJupAACgAAC-AAC6AAASAAFeAAC0AAFIAADuAAC8DKCnDKBZDJ6VAAFODKArDJ9TAAF-DJ_fAACWAAHuAAC8AAAAAAACDKTVDKSrDKRNDKQRDKLXDKKnAAEEAAC6DKPnDKOdAAHCAACCAAACAAC0AAFgAAC8DKvNDKuXDKtrDKsdDKrlDKgTDKbfAABkDKfRDKenAAFMAAC6AAC0DKqRDKpZDKobDKnnDKmpAACgAAC-AAC6AAFiAAGEAAC0AADuAAFIAAC8AAAsAAFgAAAMDOfTDMofDLpDDLOXDK7VDK4lAABkDK6nAABsAAAEDK9lAABkDLFNDLALAAAGDLEhDLDnAABsAAAEAACADLNjDLMRDLLZDLKnAABsAAAEAAAwAAC0AAB-DLWVDLRhAABIDLVnDLUZAAD2AAAAAAACDLoNDLhjDLaLAAAGDLchAAA2DLgnDLfZAAD2AAAAAAACDLnnDLmlDLlZAABmAAAAAAAuAAACAABMDMnLDMUhDMBXDLulAABkDL4NDL3RDLyVAADCDL0ZAAIsDL2jAAB8AAAyAAC0DMAjDL7VAABQDL_RDL-ZAAIsAAAwAAC0AAB-DMLVDMEjAABQDMGNAADCDMKlDMJZAABmAAAAAAB-DMTNDMOjAAB8DMSlDMRZAABmAAAAAAAuAABMDMYXDMXlAABkAADuDMgVDMfnDMerDMdZAAD2AAAAAAC8AAACDMmjDMlnDMkZAAD2AAAAAAACAAAsAAAMDN0DDNzrDNAVDM_RDM-lDM3XDMwjAAAuDM2NDMzhAAA4DM1LAAAGAAAmAAD8DM9ZDM6jAAAyDM8NAADAAAD8AAAAAABSAAC0DNcjDNHNDNELAAAGDNGhAAA2AAAmDNbRDNadDNLhAAA2DNZLDNYZDNXnDNWXDNVbDNUlDNTpAACgAADQAABSAAASAABMAADSAAFQAAAmAACEAAC0DNyNDNxXDNwlDNvdDNuRDNjLAAAGDNthDNsZDNrbDNqnDNppAACgAADQAADSAAFGAAEsAAAmAAC0AAFIAABSAAFKAAD8AADUDOeLDOdhDOcrDObRDOKjDOBVDN8ZAACwDOAXDN_lAAAuAABSAAAADODNAAB8DOJdDOIZDOHlAACKAABSAAFQAACEDOQVDOPNDOOdAAHCAAFIAAD8DOaNDOZXDOYlDOXdDOWZAACKAAEsAAFIAABSAAFKAAD8AAC0AADUAAAeAAAMDQjfDPkDDO7VDO6XDO5RDO4dDOrjDOolAAAuDOqnAABiAAAEDOtNAAHCDO3lDOwhAAA4DO2rDO1LDO0ZAACiAAECAAB8AADyAAB-AAD0AAC0AABaDPjNDPOjDPNdDPMRDPLXDPCLAAAGDPEhAAA2DPKrDPJlDPIZAACGAAECAACAAAE-AABaAAC0AAD0DPiXDPhbDPgrDPfZDPedDPVLAAAGDPdhDPclDPbpDPanAACgAAE0AAFSAAB6AAFEAAD0AAECAAFCAAAUAABaAAAODQiLDQhXDP-VDP9RDP8dDPxjDPslAAAuDPwhDPvZAACwAAAkAADuDPzNAAHCDP7hDP6rDP5lDP4ZAACKAAECAAB-AADyAAFgAAD0AAC0DQQjDQPRDQOdDQFhDQENAAB8AAAODQNrDQMlDQLNDQKZAACGAAECAAAOAADuAAC8AAD0AAC0DQgNDQfhDQebDQdrDQcZDQbdDQalDQZRAACKAAC0AAB6AAD0AAECAAFCAAAUAABUAAAOAABaAAAMDRFDDQyVDQxXDQwlDQpjAAAuDQvRDQuNDQtdAAHCAAD0AAD8AAC0AABSAABaDRENDRDjDRCXDRBdDRAlDQ_RDQ-rDQ7LAAAGDQ9hAAA2AAAmAADUAAC0AABSAAD0AABaAABQAAAODRbLDRahDRVVDRUXDRTlDRMjAAAuDRSRDRRdDRQNAAHCAAD8AAD0AAC0AABSAABaDRZNDRYjAAB8AABQAAAOAAAeAAAMDTkVDS9jDSIXDSHRDRilAAAuDRyhDRpBDRoNDRnnAABiAAAEAAAIDRxfDRsTAABQDRwdDRvNAAHCAAAIAAD0AABSDSGDDSFLDR8BDR7NDR4TAAAQDR6nAABiAAAEAAAIDSEfDR_TAABQDSDdDSCNAAHCAAAIAAD0AABSAACAAADuAAC0DSoBDSRhDSQNDSPRDSOZAADAAAAAAAC0AAAIDSfLDSaDDSZNDSYRDSXZAADAAAAAAAC0AAAIDSenDSdZAAFOAAAAAAACDSnDDSmNDSlnDSkZAAFOAAAAAAACAAAIAAAMDS8TDSrfAABQDS7NDSyLDSxRDSwZAADAAAAAAAC0DS6DDS5hDS4RDS3ZAADAAAAAAAC0AAAmAAAMAAAIAABaDTjNDTiRDThnDTgrDTXTDTKfDTJlDTGXAABkDTIZAABmAAAAAABWDTWBDTRDDTOXAAEEDTQZAADAAAAADTVhDTUdAAHCAAFIAAA2AACWDTbfDTadAAHCAAFIDTfBDTedAAHCAAEcAACWAACeAACcAAC0AAAIDVajDVZNDVYXDUHfDTuTDTtRDTsZAAIqAABEAAC0DUGdDUFRDUErDUDZDT6hDT5BDT2LAAB8DT4DAAAeAAAMAAAKDT8lAACGDUCDDUBLDUABAAEOAAAKAACAAADuAABEAAFaAAC0AACSDU5TDUoBDUZDDUYRDUXdDUWZDUPhAAHcDURLAAEMDUVrDUUlAACGAACAAAE-AABEAACSAAC0DUnLDUchAAB8DUmrDUldDUkRDUjlDUiZAACGAABEAADuAAC0AACSAAC8AAAMDU4rDU3dDU2RDU1lDUwhDUvZAACGAABEDU0LDUzZAACGAABEAAAmAABSAAC0AACSAADUDVXBDVGhDVFRDVErDVDdDVClDVBZAACGAABEAAB4AACSAADOAAC0DVWDDVVLDVUbDVTrDVSZDVRdDVQRDVPlAACGAAB4AAC0AACSAABEAADOAAA0AAFAAABIAAAKAABuAAAIDWqNDV_TDV-XDV9lDVgfAABkDV8BDVvhDVuRDVtdDVsrDVnDAAEKDVrZDVqLAACKAAAMAABEAACeAACSAAC0DV7DDV6rDV5RDV4dDV3LDV2ZAAEMAABEAAGIAACSAAC0AACeAAA2AACWAABWAABuDWpfDWoBDWnXDWShDWRRDWQdDWPrDWOlDWNZDWKDAAAeDWMLAACKAAAMAABEAABWAACeAACSAAC0DWmDDWlbDWkZDWjrDWidDWhRDWgLDWflDWenDWdpAACgAACaAACcAABWAAGIAAC0AACSAACeAABEAAA0AAA2AABuAAAKAABQAAAI"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02976
