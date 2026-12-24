module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel00333MaskWindow012

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1664, 1792, 1408, 1984, 1984, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 136, 144, 160, 260, 264, 272, 288, 513, 514, 516, 592, 608, 1025, 1026, 1028, 1032, 1104, 1120]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[80, 544, 576, 1056, 1088], [136], [129], [130], [513], [516], [514], [264], [260], [144]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12312, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨204, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨12672, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨528768, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨340, ⟨[(3,7), (5,7), (3,8), (5,8)], [136]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3174, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨528408, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨531754, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨14624, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨530720, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨789802, ⟨[(4,6), (5,6), (1,7), (4,7), (2,8), (5,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨789289, ⟨[(4,6), (5,6), (0,7), (4,7), (2,8), (5,8), (0,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨838953, ⟨[(4,6), (5,6), (0,7), (4,7), (2,8), (5,8), (1,9), (2,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨13330, ⟨[(4,6), (5,6), (1,7), (5,7), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54281, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨12620, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9234, ⟨[(1,7), (5,7), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529221, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨50688, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨578885, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨111904, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨628000, ⟨[(4,6), (5,6), (2,8), (5,8), (1,9), (4,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693568, ⟨[(4,6), (5,6), (3,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨147461, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨207064, ⟨[(4,7), (5,7), (3,8), (4,8), (2,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨206868, ⟨[(3,7), (5,7), (2,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165381, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨84480, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨8721, ⟨[(0,7), (5,7), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529426, ⟨[(4,6), (5,6), (1,7), (5,7), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨693268, ⟨[(4,6), (5,6), (3,7), (5,7), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨600064, ⟨[(2,9), (5,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨4617, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨786456, ⟨[(4,6), (5,6), (4,7), (5,7)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨333824, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨270668, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨270720, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨271370, ⟨[(4,6), (5,6), (1,7), (4,7), (1,9), (5,9)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨435212, ⟨[(4,6), (5,6), (3,7), (4,7), (1,9), (5,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨5130, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨168972, ⟨[(3,7), (4,7), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨330249, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨163846, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨300032, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨278537, ⟨[(0,7), (4,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨88073, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨96273, ⟨[(4,6), (5,6), (0,7), (5,7), (2,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨595968, ⟨[(4,6), (5,6), (2,9), (4,9), (2,10), (5,10)], [516]⟩⟩,
  .edge ⟨173376, ⟨[(3,8), (5,8), (1,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨88261, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨435392, ⟨[(4,6), (5,6), (3,8), (4,8), (1,9), (5,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨88465, ⟨[(0,7), (5,7), (4,8), (5,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨202944, ⟨[(3,8), (4,8), (2,9), (4,9), (2,10), (3,10)], [264]⟩⟩,
  .edge ⟨147793, ⟨[(0,7), (5,7), (3,8), (5,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84995, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨320010, ⟨[(4,6), (5,6), (1,7), (4,7), (0,9), (5,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨434506, ⟨[(4,6), (5,6), (1,7), (4,7), (3,8), (5,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨164042, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨418316, ⟨[(4,6), (5,6), (3,7), (4,7), (0,9), (5,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨199505, ⟨[(0,7), (5,7), (3,8), (5,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨5009, ⟨[(0,7), (5,7), (4,8), (5,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨200018, ⟨[(1,7), (5,7), (3,8), (5,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5522, ⟨[(1,7), (5,7), (4,8), (5,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨786816, ⟨[(4,6), (5,6), (4,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786764, ⟨[(4,6), (5,6), (3,7), (4,7), (3,8), (5,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨211264, ⟨[(4,6), (5,6), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨101376, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨104850, ⟨[(1,7), (5,7), (4,8), (5,8), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨270857, ⟨[(4,6), (5,6), (0,7), (4,7), (0,9), (5,9)], [129]⟩⟩,
  .edge ⟨164178, ⟨[(1,7), (5,7), (3,8), (5,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199173, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨199686, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨100867, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4805, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨156480, ⟨[(3,8), (5,8), (0,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨5318, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨418496, ⟨[(4,6), (5,6), (3,8), (4,8), (0,9), (5,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨283136, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196704, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨294922, ⟨[(1,7), (4,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨3378, ⟨[(1,7), (5,7), (2,8), (5,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨209196, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (5,8), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨393228, ⟨[(3,7), (4,7), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨336160, ⟨[(4,6), (5,6), (2,8), (5,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨401728, ⟨[(4,6), (5,6), (3,8), (5,8), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨529734, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52325, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2661, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨562176, ⟨[(4,6), (5,6), (1,9), (4,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨660486, ⟨[(4,6), (5,6), (1,7), (3,7), (1,9), (4,9), (3,10), (5,10)], [130]⟩⟩,
  .edge ⟨352928, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨148998, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2865, ⟨[(0,7), (5,7), (2,8), (5,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52529, ⟨[(0,7), (5,7), (2,8), (5,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨167220, ⟨[(3,7), (5,7), (2,8), (5,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨169364, ⟨[(3,7), (5,7), (4,8), (5,8), (1,9), (4,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨352876, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (0,9), (5,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨167008, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨169152, ⟨[(3,8), (4,8), (1,9), (4,9), (1,10), (3,10)], [264]⟩⟩,
  .edge ⟨165713, ⟨[(0,7), (5,7), (3,8), (5,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨677187, ⟨[(4,6), (5,6), (0,7), (1,7), (3,8), (5,8), (1,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54673, ⟨[(0,7), (5,7), (4,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨676672, ⟨[(4,6), (5,6), (3,8), (5,8), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨149330, ⟨[(1,7), (5,7), (3,8), (5,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨270548, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨82021, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨418001, ⟨[(4,6), (5,6), (0,7), (5,7), (3,8), (4,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨57874, ⟨[(1,7), (5,7), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨90740, ⟨[(3,7), (5,7), (2,8), (3,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6456, ⟨[(4,7), (5,7), (2,8), (5,8), (2,9), (4,9)], [144]⟩⟩,
  .edge ⟨408, ⟨[(4,7), (5,7), (4,8), (5,8)], [144]⟩⟩,
  .edge ⟨98406, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨434386, ⟨[(4,6), (5,6), (1,7), (5,7), (3,8), (4,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨152076, ⟨[(3,7), (4,7), (0,9), (4,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨271045, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (4,8), (0,9), (5,9)], [129]⟩⟩,
  .edge ⟨369315, ⟨[(4,6), (5,6), (0,7), (1,7), (2,8), (4,8), (0,9), (5,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨353443, ⟨[(4,6), (5,6), (0,7), (1,7), (2,8), (4,8), (1,9), (5,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨369824, ⟨[(4,6), (5,6), (2,8), (4,8), (1,9), (5,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨271558, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (4,8), (1,9), (5,9)], [130]⟩⟩,
  .edge ⟨53770, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨150324, ⟨[(3,7), (5,7), (2,8), (5,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨52018, ⟨[(1,7), (5,7), (2,8), (5,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨369772, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (1,9), (5,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨327788, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [136]⟩⟩,
  .edge ⟨557074, ⟨[(1,7), (5,7), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540689, ⟨[(0,7), (5,7), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨543416, ⟨[(4,7), (5,7), (2,8), (4,8), (0,9), (2,9), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨51882, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨327840, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨278725, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨13638, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (1,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨287045, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨2729, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295110, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨13125, ⟨[(4,6), (5,6), (0,7), (3,7), (3,8), (5,8), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨303430, ⟨[(4,6), (5,6), (1,7), (3,7), (3,8), (5,8), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨3242, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨52393, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨152771, ⟨[(0,7), (1,7), (3,8), (4,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨283651, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨393408, ⟨[(3,8), (4,8), (3,10), (4,10)], [264]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨658726, ⟨[(1,7), (3,7), (2,8), (5,8), (1,9), (2,9), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨560416, ⟨[(2,8), (5,8), (1,9), (2,9), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨658213, ⟨[(0,7), (3,7), (2,8), (5,8), (0,9), (2,9), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557450, ⟨[(1,7), (4,7), (4,8), (5,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨557382, ⟨[(1,7), (3,7), (3,8), (5,8), (1,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨593222, ⟨[(1,7), (3,7), (3,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨592709, ⟨[(0,7), (3,7), (3,8), (5,8), (0,9), (2,9), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨655756, ⟨[(3,7), (4,7), (4,8), (5,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨593290, ⟨[(1,7), (4,7), (4,8), (5,8), (1,9), (2,9), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨592777, ⟨[(0,7), (4,7), (4,8), (5,8), (0,9), (2,9), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9029, ⟨[(0,7), (3,7), (3,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨104458, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨10528, ⟨[(2,8), (5,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨541065, ⟨[(0,7), (4,7), (4,8), (5,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨9542, ⟨[(1,7), (3,7), (3,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨58693, ⟨[(0,7), (3,7), (3,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9097, ⟨[(0,7), (4,7), (4,8), (5,8), (0,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨172867, ⟨[(0,7), (1,7), (3,8), (5,8), (0,9), (5,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨335988, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨401428, ⟨[(4,6), (5,6), (3,7), (5,7), (3,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨156995, ⟨[(0,7), (1,7), (3,8), (5,8), (1,9), (5,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨147657, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨9610, ⟨[(1,7), (4,7), (4,8), (5,8), (1,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨14452, ⟨[(4,6), (5,6), (3,7), (5,7), (2,8), (3,8), (2,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655680, ⟨[(3,8), (5,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨165577, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨58761, ⟨[(0,7), (4,7), (4,8), (5,8), (1,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨10356, ⟨[(3,7), (5,7), (2,8), (3,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨590112, ⟨[(2,8), (5,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨100009, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨82089, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨98474, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598697, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (5,9), (2,10), (5,10)], [129]⟩⟩,
  .edge ⟨551081, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (5,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨196780, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨298144, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨95008, ⟨[(4,6), (5,6), (2,8), (5,8), (0,9), (4,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨304128, ⟨[(4,6), (5,6), (1,9), (5,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨296457, ⟨[(0,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨160276, ⟨[(4,6), (5,6), (3,7), (5,7), (0,9), (4,9), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330762, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨150112, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨152256, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [264]⟩⟩,
  .edge ⟨298092, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [136]⟩⟩,
  .edge ⟨12500, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨327992, ⟨[(4,7), (5,7), (2,8), (5,8), (2,10), (4,10)], [144]⟩⟩,
  .edge ⟨298296, ⟨[(4,7), (5,7), (2,8), (5,8), (1,9), (2,9), (1,10), (4,10)], [144]⟩⟩,
  .edge ⟨272492, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (2,9), (5,9)], [136]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594028, ⟨[(4,6), (5,6), (3,7), (4,7), (2,8), (3,8), (2,10), (5,10)], [136]⟩⟩,
  .edge ⟨6252, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [136]⟩⟩,
  .edge ⟨103532, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨103584, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨659468, ⟨[(4,6), (5,6), (3,7), (4,7), (3,10), (5,10)], [136]⟩⟩,
  .edge ⟨664069, ⟨[(0,7), (3,7), (0,9), (5,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨664582, ⟨[(1,7), (3,7), (1,9), (5,9), (3,10), (5,10)], [130]⟩⟩,
  .edge ⟨107299, ⟨[(0,7), (1,7), (2,8), (5,8), (0,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565763, ⟨[(0,7), (1,7), (0,9), (5,9), (1,10), (5,10)], [129]⟩⟩,
  .edge ⟨196916, ⟨[(3,7), (5,7), (2,8), (5,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨664265, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (5,9), (3,10), (5,10)], [129]⟩⟩,
  .edge ⟨566272, ⟨[(1,9), (5,9), (1,10), (5,10)], [514]⟩⟩,
  .edge ⟨592401, ⟨[(0,7), (5,7), (0,9), (2,9), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨199369, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨168643, ⟨[(0,7), (1,7), (3,8), (4,8), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨53958, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104646, ⟨[(1,7), (3,7), (3,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨51814, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨166499, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨98610, ⟨[(1,7), (5,7), (2,8), (5,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨399456, ⟨[(2,8), (3,8), (2,9), (4,9), (3,10), (4,10)], [260]⟩⟩,
  .edge ⟨54162, ⟨[(1,7), (5,7), (4,8), (5,8), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨545280, ⟨[(4,6), (5,6), (0,9), (4,9), (0,10), (5,10)], [513]⟩⟩,
  .edge ⟨549376, ⟨[(0,9), (5,9), (0,10), (5,10)], [513]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594080, ⟨[(4,6), (5,6), (2,8), (4,8), (2,10), (5,10)], [260]⟩⟩,
  .edge ⟨176338, ⟨[(4,6), (5,6), (1,7), (5,7), (3,8), (4,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨108562, ⟨[(1,7), (5,7), (2,9), (5,9), (1,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨10424, ⟨[(4,7), (5,7), (2,8), (4,8), (2,9), (5,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨567466, ⟨[(1,7), (4,7), (2,8), (4,8), (2,9), (5,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨528913, ⟨[(4,6), (5,6), (0,7), (5,7), (0,9), (4,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨567398, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (5,9), (1,10), (5,10)], [130]⟩⟩,
  .edge ⟨665696, ⟨[(2,8), (3,8), (2,9), (5,9), (3,10), (5,10)], [260]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58250, ⟨[(1,7), (4,7), (4,8), (5,8), (0,9), (5,9), (0,10), (1,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨90912, ⟨[(2,8), (5,8), (0,9), (5,9), (0,10), (2,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨272544, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨665772, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (5,9), (3,10), (5,10)], [136]⟩⟩,
  .edge ⟨150188, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨544777, ⟨[(4,6), (5,6), (0,7), (4,7), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨551013, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (5,9), (0,10), (5,10)], [129]⟩⟩,
  .edge ⟨598629, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (5,9), (2,10), (5,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540997, ⟨[(0,7), (3,7), (3,8), (5,8), (0,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨278929, ⟨[(0,7), (5,7), (4,8), (5,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨393620, ⟨[(3,7), (5,7), (4,8), (5,8), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨167084, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨655380, ⟨[(3,7), (5,7), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨655576, ⟨[(4,7), (5,7), (3,8), (4,8), (3,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨207168, ⟨[(3,8), (5,8), (2,9), (5,9), (2,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨589940, ⟨[(3,7), (5,7), (2,8), (3,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590008, ⟨[(4,7), (5,7), (2,8), (4,8), (2,10), (5,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨281400, ⟨[(4,7), (5,7), (2,8), (5,8), (0,9), (2,9), (0,10), (4,10)], [144]⟩⟩,
  .edge ⟨83762, ⟨[(1,7), (5,7), (2,8), (5,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨280074, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨82225, ⟨[(0,7), (5,7), (2,8), (5,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨150627, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨83558, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨303122, ⟨[(4,6), (5,6), (1,7), (5,7), (1,10), (4,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398342, ⟨[(1,7), (3,7), (1,9), (4,9), (3,10), (4,10)], [130]⟩⟩,
  .edge ⟨397829, ⟨[(0,7), (3,7), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨330641, ⟨[(0,7), (5,7), (4,8), (5,8), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨177172, ⟨[(4,6), (5,6), (3,7), (5,7), (1,9), (4,9), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨786644, ⟨[(4,6), (5,6), (3,7), (5,7), (3,8), (4,8)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨789682, ⟨[(4,6), (5,6), (1,7), (5,7), (2,8), (4,8), (1,9), (2,9)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨176458, ⟨[(4,6), (5,6), (1,7), (4,7), (3,8), (5,8), (1,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩,
  .edge ⟨203096, ⟨[(4,7), (5,7), (3,8), (5,8), (2,9), (4,9), (2,10), (3,10)], [144]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393560, ⟨[(4,7), (5,7), (3,8), (5,8), (3,10), (4,10)], [144]⟩⟩,
  .edge ⟨202764, ⟨[(3,7), (4,7), (2,9), (4,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨284977, ⟨[(0,7), (5,7), (2,8), (5,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨399668, ⟨[(3,7), (5,7), (2,8), (5,8), (2,9), (4,9), (3,10), (4,10)], [136]⟩⟩,
  .edge ⟨332593, ⟨[(0,7), (5,7), (2,8), (5,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨281248, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨100145, ⟨[(0,7), (5,7), (2,8), (5,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨395941, ⟨[(0,7), (3,7), (2,8), (4,8), (0,9), (2,9), (3,10), (4,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99941, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨83626, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨199882, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨149194, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨330437, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨398161, ⟨[(0,7), (5,7), (3,8), (5,8), (0,9), (4,9), (3,10), (4,10)], [129]⟩⟩,
  .edge ⟨160073, ⟨[(4,6), (5,6), (0,7), (4,7), (3,8), (5,8), (0,10), (3,10)], [80, 544, 576, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BpIZAxNnAP2RAAFPAAAGAHrHAAIJAAAOAEcbABhNAAMFAAAiAAOjAAFQAA2XAARhAABCAATLAAASAAldAAWTAAGsAAcVAAZfAAC2AAbDAABSAABYAAeBAAHKAAkDAAjfAAilAACiAAEGAAA4AAAKAArVAAofAAC2AAqDAABSAABYAA1BAAuTAABEAA0DAAzfAAylAACiAAEGAAAoAAC8AAAyABCTAA5dAAGsAA_VAA8fAAC2AA-BAABEAAAyABBBAABEAAAyABIVABFfAAC2ABHDAABSAABYABWBABLdAAHKABVhABOLAAFYABUfABTDABSlAACiAAIKAAC8AAAoAAA6ABghABffABaLAAFYABeDABdlAACiAAIOAAAKAAA4AACQACVXABkhAABCABmLAAASACUlAB5VABqfAABaABsDAABOAB0dABvTAACeABzFAByjAACoAACgAADkAB4FAB3jAACoAACgAADkACDTAB8dAACeAB-BAABEACCFACBjAACoAACgAADYACHFACGjAACoAACgACPBACKdAABcACODACNfAACiAAAoAAHsACTfACSDAACiAAAKAAIQAAEGAC_VACYfAAC2ACgTACbdAAGsACdDAABSACfBAABEAAAcACiDAABSACyFACljAAGIACtLACohAAFYACsBACrdAAHKAAA6AACUACxdACwBAAHKAAGkAAFyAC6BAC1dAAHKAC5LAC4hAAFYAAA6AAGiAC-LAC9hAAFYAACUAACyADpTADCdAAGsADEBAABEADYFADHjAAGIADRLADKhAAFYADQDADPfADOlAACiAAEeAACIAABwADXfADWDADVlAACiAAEeAAHqAADIADiLADbhAAFYADhDADglADffAACiAACIAAEIAABwADofADnDADmlAACiAAEIAAAMAACwAEBLADshAAFYAEAdADvBAAHKAD5FADyjAAGIAD4DAD3fAD2lAACiAAEeAACIAAAKAD_DAD-fAD9lAACiAAIYAACIAAAKAAA6AEPdAEEBAAHKAEOFAEHjAAGIAENfAEMlAELDAACiAAAKAAEeAADIAACyAEbjAESFAAGIAEafAEZBAEYDAEXlAACiAAIKAAAMAACyAAAoAAFyAG2lAFLVAEgfAABaAEiDAABSAEodAElBAABcAEnTAACeAAA8AE6FAEzXAEshAABIAEujAACoAEyBAExTAABEAADcAAAcAE5TAE2jAACoAE4BAABEAAAcAADcAFGXAE9hAABIAFFBAFALAAAUAFENAFDTAABEAADcAADkAAAcAFKTAFJBAABEAAAcAADcAGBTAFOdAACeAFkXAFRhAABIAFZFAFUjAACoAFWNAACEAFYLAAAUAACgAFbBAABEAFjDAFeLAAAUAFiNAFhjAAFQAAAyAADYAAAkAFyFAFnjAACoAFpNAACEAFxDAFsfAACiAFwLAFvhAAFYAACIAADIAAAkAGADAF1BAABEAF_jAF4NAAFQAF-LAF7fAACiAF9hAAFYAACIAAFWAAAyAAAkAGZXAGEhAABIAGYBAGHdAABcAGXDAGQFAGLjAACoAGNNAACEAGPLAAAUAACgAGSLAAAUAGWNAGVfAACiAAAoAADeAAAkAAA8AGnFAGmBAGddAABcAGlfAGgjAACoAGiNAACEAGkDAACiAAAkAAAoAAA8AG1BAGqdAABcAG0DAGzhAGuLAAFYAGyNAGxfAACiAAAoAAFWAAA6AAAkAAA8AHmFAG5jAAGIAHlNAHQLAHBVAG-fAAC2AHADAABSAAHuAHDhAAFYAHFXAAAUAHPfAHMBAHJdAAHKAHLTAAAmAAA6AHODAAEoAAAkAACIAHWVAHTDAABSAHVfAAC2AAHuAHkfAHhBAHadAAHKAHcTAAAmAHgXAHfhAABiAAC6AAHEAHjDAAEoAAAkAAFqAAEeAHqNAHpjAAFQAAFGAADWALLLAHuXAAAUAJONAIbVAHyfAAC2AIGFAH1DAACuAH_BAH4TAAAmAH6JAAAIAH8dAAHQAH-hAAFYAAA6AIBhAAFYAIFTAIEdAAGsAAAcAACUAIIjAAFQAIaDAILJAAA-AIRTAIOdAAGsAIQBAAAKAAAyAIThAAFYAIZBAIYlAIXdAAEcAAA6AACoAACQAABYAIdhAAFYAI3TAIgdAAGsAIuBAIjFAAAmAIljAAFQAItDAIoJAAG6AIsbAIrfAAGQAACIAAA2AACSAI2DAI1fAIyFAAEoAI0jAAFQAAAyAACIAABwAJDDAJCfAI7FAAEoAI9jAAFQAJBBAJAdAAAcAAA6AACQAACIAJNlAJMBAJLdAJIFAAHQAJKjAAFQAACSAAA6AAAKAAFwAJQhAAFYAKAVAJTfAAC2AJpDAJoFAJXjAAC4AJfTAJaJAAA-AJcdAAGsAJeBAAAKAAFKAJnBAJiJAAA-AJmdAJllAAEcAAEeAAA6AAGaAAACAJ_lAJ0TAJtdAACeAJzjAJyBAJxFAAHyAAACAAAcAAB2AJ-jAJ9BAJ8FAJ5JAAHYAJ7dAAAyAAA6AAACAACUAAB2AACiAKkTAKZlAKEdAACeAKOjAKNFAKIBAAHyAKMDAKLfAABYAACIAABwAAACAKYDAKXBAKSJAAG6AKWbAKVfAAGQAACIAAA0AAFKAAIUAKjDAKijAKddAAGsAKhFAKgfAABYAACIAAACAAEeAAFwALAlAK1jAK0fAKrDAKqFAABYAAACAKzBAKyFAKvJAAHYAKxdAAAyAAA6AAACAAAKAACIAK_DAK-BAK9fAK6JAAD-AK8dAAAcAAA6AACIAAGaAAIUALKBALJDALIfALHjALGFAABYAAACAAEeAACIAAFwAABWANbNAMEVALPfAAC2ALtDALSFAACuALUjAAFQALslALhdALYTAACeALaJAAA-ALeXALdhAABIAAFkALgBAAEcAAEOALrhALkXAABIALmJAAA-ALqBALpTAAAKAAHIAAAyAAFkAACoAL3TALwdAAGsAL2BALzFAAAmAL1jAAFQAABYAAAcAMDhAL6XAABiAMCdAMBBAL-FAAHQAMAjAAFQAABYAAEOAAEEAAFeAMmTAMHdAAGsAMZBAMKFAAAmAMMjAAFQAMYhAMPXAABiAMXfAMSJAAG6AMWbAMVDAAGQAAEWAAG2AAHWAAFkAMlhAMcXAABiAMkfAMjDAMgFAAEoAMijAAFQAAAyAAEWAAEYAAFcAM8XAMphAABiAM7lAMsjAAFQAM6FAM1DAMwfAAEoAM0BAMzdAAHQAAAoAAFaAM5BAM4dAAHQAAISAAAKAAFkAAEGANSlANRDANIfANBFAAEoANDjAAFQANHBANGdAAAcAAHIAAEOANQBANPdANMFAAHQANOjAAFQAAHWAAAoAAEOAAEWANafANZDANYBANXdAAAcAAIKAAEOAAEWAAFmAPjlAOSVANffAABaAN7DAN6FANjjAAC4ANvdANmTAACeANoJAAA-ANsXANrhAABIAACgANuBAAEcAAEOAN5hANyXAABIAN0JAAA-AN4BAN3TAAAKAAFyAAFKAACgAAACAORhAN-XAABIAOITAOBdAACeAOHjAOGFAOFBAAHyAAAcAAACAAB2AOQdAOPBAOOFAONjAAAyAAB2AAACAAEOAAEEAAFeAO2XAOVhAABIAOpdAOYTAACeAOeBAOdFAOcjAAAyAACgAAACAOofAOnDAOmFAOjJAAD-AOljAABYAACgAAACAAAKAAFaAO1BAO0FAOzjAOuTAAHyAOyDAOxfAABYAAAoAAISAACgAAACAAFcAPQTAO5dAACeAPHBAPGFAO9jAAHyAPFDAPAJAAG6APEbAPDfAAGQAADIAAG2AAEWAAACAPPDAPOFAPNjAPMfAABYAAEYAAFKAAACAAEWAPiDAPhBAPcjAPbFAPWJAAHYAPYdAAAyAPafAABYAAAoAAACAPgfAPfdAAAcAAFyAADIAAEOAAEWAP1FAP0jAPrVAPoDAAC4APqfAAC2AACiAPvXAPuhAABiAAEGAPzfAPyDAABYAAEWAAFmAAEeAAACAaaJAYBbAP6HAAAAAS6VAP9fAAC2AP_DAAAeARbFAQqBAQDTAAA8AQTXAQGhAABCAQMNAQJLAAFOAQLPAAF4AAFeAQOjAAHYAQSPAQRLAAC0AACgAAB2AQVdAAEAAQhPAQglAQZNAADWAQbjAAFGAQfLAQehAAEGAAA6AAFyAACiAQpLAQkjAAHYAQoNAQnhAAHeAAA6AAB2AAEEARalARFPAQuNAADWAQ6hAQxXAABCAQ5dAQ0TAACeAQ2LAAEGAQ4jAAFGAAGkAAAcAREdAQ9TAACeAQ_jAAFGARDLARCXAAC0AACUAACgAAAcARHjAAFGARZdARKTAACeARSXARNhAABCARRLARQNAAFOAAB2AAFeARYLARXNARWhAAFEAACUAAB2AAEOAAAcAACiASLdAReTAAGsAR0hARhXAABCARzjARsPARlLAAGwARnBAAEAARrNARqlAAEeAACiAACyARyNARvBAAEAARxLAACgAAEOAAACAABYASKjASJlASANAR5PAAEeAR_LAR8XAAGoAR-BAAEAAACUAAFeASILASHPASEXAAC0ASGBAAEAAACUAAACAADkAACiAABYAS5BASihASPXAABCASRTAAA8ASbPASULAAGwASajASZNASYlAAEeAACiAAGiAABYAShNASgLASfjAACgAABYAAEEAAACASuLASlTAAA8AStjASsXASpNAAG-ASrPAAC0AAACAAA6AABYAS4PASxTAAA8AS3NAS2jAS1lAAEeAACiAABYAADkAAFeAAAcAU8TAS9dAAGsAS_BAAA8ATpXATChAABCATWFATNLATGNAAFOATMlATJjAAFGATLPAAC0AAFKAABcATVPATUlATRNAADWATTjAAFGAACgAABcAAFcATgLATflATaPAAC0ATejATdNAAGoAAACAAAyAABcAToNATnlATmPATljAAEeAAAyAAFcAABcAADYAURFAUQlAT9PATuNAADWATwjAAFGAT4DATzfAAD-AT3LAT2hAAEGAACIAADIAT8LAT7hAAEGAABwAAHqAT_jAAFGAUJDAUCfAAD-AUILAUHNAUGhAAFEAACIAAFKAAEYAUPLAUONAUNhAAFEAABwAAFKAAEWAABcAUnDAUUfAAD-AUeLAUdjAUchAUZPAAGwAUbNAACgAAACAACIAAAyAUmNAUlPAUkjAUjlAAEeAABcAAAyAAEYAACwAU7hAUwLAUvjAUsPAAGwAUuNAACgAAACAAAyAU6fAU5NAU4jAU3PAU2lAAEeAABcAAEWAAAyAAAMAAAcAABwAWgXAU_hAABCAVlFAVSNAVDLAAFOAVFPAAF4AVNDAVIfAAD-AVMBAVLdAAEAAAAoAAFaAVRdAVQBAAEAAAAKAAISAVUjAAHYAVYPAVXLAAC0AACgAVgDAVbfAAD-AVfBAVedAAEAAAAoAAFSAVkdAVjBAAEAAAAKAAIWAWHDAVofAAD-AV0BAVxLAVsPAAC0AVwNAVvdAAEAAAAoAAACAVzdAAEAAAAoAV-LAV9jAV8lAV5NAAGoAV7PAAC0AAACAAFsAAA4AWGNAWFPAWEjAWDlAAEeAAFsAAA4AAFaAAIQAWLdAWKBAAEAAAAKAWVLAWUjAWTlAWQNAAGoAWSPAAC0AAACAAHmAAC8AWfBAWeNAWdPAWcjAWblAAEeAAHmAAC8AAISAAHsAAAKAXUDAWjfAAD-AW9FAW8dAWnBAAEAAW7lAWyPAWrNAADWAWtjAAFGAWxLAWwhAAEGAACIAADIAW0jAAFGAW6LAW5NAW4hAAFEAACIAAFSAAEOAAFsAAAoAXBBAXAdAAEAAAAoAXLLAXKhAXJjAXGPAAGwAXINAACgAAACAAA4AACIAXTPAXSNAXRjAXQlAAEeAAFsAAA4AACyAAEOAYABAXXdAAEAAXtFAXslAXjPAXcNAADWAXejAAFGAXiLAXhhAAEGAAA6AAFyAXljAAFGAXrLAXqNAXphAAFEAAA6AAIWAAEWAAHmAX3LAX2hAX1jAXyPAAGwAX0NAACgAAACAAC8AAA6AX_PAX-NAX9jAX8lAAEeAAHmAAC8AAAMAAEWAAAKAYDHAAAOAaNlAYoVAYHfAABaAYJDAAA-AYPTAYMdAACeAYOBAAG6AAAcAYjPAYWhAYTLAAEGAYVXAABIAAE4AYeBAYZdAAEAAYdLAYcXAAC0AAA6AAHCAYiLAYhXAAC0AACUAAGOAYnBAYmdAAEAAAHAAAFAAZMTAYrdAACeAYtBAAG6AZHPAY0hAYxLAAEGAYzXAABIAAE4AY6NAY3FAAH4AY5jAAEeAAAyAZCjAY9FAAHYAZBDAZAfAAD-AAE-AAE8AZGDAZFfAAD-AABkAAFIAZLDAZKfAAD-AAFUAAFMAaEPAZThAZQLAAEGAZSXAABIAAE4AZtNAZWFAAH4AZmXAZZjAAEeAZhdAZcBAAEAAZgDAZffAAD-AAA4AAAKAZlDAZkfAAD-AAAoAAC8AZsdAZpBAAEAAZrjAAEeAACQAAA6AZ5jAZwFAAHYAZ4BAZzdAAEAAZ3LAZ2XAAC0AAA6AAHCAAE0AaDdAaCfAZ9BAAEAAaBXAaADAAD-AAAKAAHcAABkAACYAaMBAaHdAAEAAaLDAaKfAAD-AAAoAAFMAAFAAaZPAaUVAaRfAAC2AaTDAAA-AACiAaYfAaXDAAD-AABOAAFqAABMAo2bAfhVAaefAAC2AcqDAahHAABSAbRFAakjAAC4AbQPAanNAACaAa7hAaqXAABCAa0dAatTAAGsAavLAAGwAazBAaylAAEcAAIAAAC-Aa2LAAGwAa6BAa5TAAAKAAFyAABuAbHdAa-TAAGsAbGLAbBXAAC0AbFBAbElAAEcAAIAAAB6AACgAbPLAbOBAbLXAAC0AbNTAAAKAAA6AABuAACgAADiAcpPAb2hAbVXAABCAbjdAbYTAAGsAbaLAAGwAbiBAbhNAbejAAEaAbglAAEcAACoAAAIAAC-AblLAAGwAbvBAboTAAAKAbujAbtNAbslAAEeAAHiAAAIAAD2Ab1jAb0NAbzlAAEeAABcAAAIAAAyAcSdAb5TAAGsAcLLAb8XAAC0AcEBAcDNAcAjAAEaAcClAAEcAACoAAAIAcKjAcJNAcIlAAEeAABWAAAIAACQAcRlAcQNAcPjAAEeAAGSAAAIAAF6AcgLAcVXAAC0AcZBAcYTAAAKAAA6AcfjAcelAcdNAAEeAAAIAABcAAAyAcoBAcnjAcmlAclNAAEeAAAIAAF6AAGSAAHoAADiAeEhActXAABCAdbdAcwTAAGsAdEHAc7FAc0BAAHKAc6LAc3NAAGAAc5jAAGIAACOAAC-Ac9BAAHKAdDLAdCNAdBjAACgAABYAAAIAAC-AdaPAdHLAAGwAdRjAdQBAdLFAAAyAdPNAdOlAAEeAACiAAAIAAC-AdZNAdYFAdXBAdWlAAEIAACiAAC-AABYAACOAADiAeDBAdwHAdnFAdgTAABEAdmLAdjNAAGAAdljAAGIAACOAAD4AdpTAABEAdvLAduNAdtjAACgAABYAAAIAAD4AeCPAdzLAAGwAeBTAd6FAd3NAACWAd5jAAGKAACOAeAjAd_NAd-lAAEeAACiAAAIAABYAAD4AADiAAAcAfgLAe3dAeITAAGsAecHAeTFAeMBAAHKAeSXAePNAAGCAeRjAAGIAACOAACUAeVBAAHKAebXAeaNAeZjAAG-AABYAAAIAACUAeqjAepPAegXAAC0AeoBAejFAAAyAenNAemlAAEeAACiAAAIAACUAADiAe2NAe1lAe0PAevXAAC0AezBAeyFAAEIAABYAACUAADiAACiAACOAffBAfMHAfDFAe8TAABEAfCXAe_NAAGCAfBjAAGIAACOAAA6AfLNAfGTAABEAfKXAfJjAAG-AABYAAA6AAAIAfePAfdlAfQXAAC0AfYFAfXTAfUNAACWAfWjAAGKAACOAAA6AfcNAfbjAAEeAABYAAAIAACiAADiAAAcAAGmAjLXAfkhAABCAg0LAf_TAfodAAGsAfuBAfrHAABEAftPAAC0AADiAfwPAAC0Af4NAf3HAf0FAAGCAf2jAAG-AAAyAADiAf-jAf9FAf8HAAGIAADiAAAIAABuAgBPAAC0AgbNAgaHAgFFAAGCAgHjAAG-AgRBAgKdAAHKAgQDAgPfAgOlAACiAAHUAAAoAAC8AgZdAgYDAgXfAgWlAACiAAHUAAA4AAAKAAAyAADiAgzHAggjAgfFAAGIAAAIAgqBAgjdAAHKAgpDAgolAgnfAACiAAAoAAEeAADUAgydAgxfAgwlAgvDAACiAAAKAAEeAADMAABuAADiAiGdAg3TAAGsAhTHAg6BAAHKAhSfAhHFAg-jAAGIAhGNAhFDAhCPAAACAhElAACiAAEGAAAKAACgAhRjAhQDAhPNAhMPAAB2AhOlAACiAAEGAAAIAAAKAAGSAAIMAhxfAhoFAhnlAheBAhZjAAAyAhdNAhcPAAEIAADiAACgAhmDAhlPAhiNAAEQAhkjAABYAACgAADiAAAKAAF6AhwjAhvNAhuPAhtlAAEeAAF6AADiAAAIAAGSAiFBAh8FAh7lAh6PAh3NAAEIAh5jAAAyAACgAADiAAF6AiEjAiDNAiCPAiBlAAEeAAF6AADiAAAIAAGSAAIMAjKBAidTAiKHAABEAiUFAiTlAiOjAAGKAiSNAiRPAACWAADiAACgAAF6AicjAibNAiaPAiZlAAEeAAF6AADiAAAIAAGSAjJDAi2FAirHAiijAAGIAiqNAilPAAACAipfAiolAACiAAEGAAAoAACgAi1lAi0fAizPAiwNAAEQAiyjAABYAACgAADiAAAoAAF6AjIjAjBHAjAfAi_NAi8PAAB2Ai-lAACiAAEGAAAIAAAoAjHNAjGPAjFlAAEeAAF6AADiAAAIAAGSAAHkAAHoAlzTAjOdAAGsAkCBAjRHAABEAjlFAjkPAjVNAACWAjXjAAGKAjfLAjahAAGwAjeDAjdfAAGQAACIAAB-AjjfAjiDAAGQAACkAADIAADiAj1LAj0PAjphAAGwAjtDAjsfAAGQAACIAjzjAjylAjxNAAEeAAAIAAFwAACSAADiAkBDAj4fAAGQAkAjAj_lAj-NAj9PAAEeAADiAAAIAAF8AADCAACkAlCLAkVhAkGPAAGwAkONAkNHAkKFAAGAAkMjAACgAAAyAADiAkUjAkTFAkSHAAGIAADiAAAIAABuAlBDAkujAkjHAkaFAAGIAkiNAkhfAkePAAB2AkglAACiAAHSAACIAAAIAktPAksfAknFAABYAkrNAkqlAAEeAABcAAAIAACIAADiAlANAk_FAk4HAkzPAAACAk3fAk2lAACiAAHSAACIAk-PAk9fAk8lAAEQAABcAACIAADiAAAyAABuAABwAlyfAlxhAlcjAlRHAlIFAAGIAlQDAlPNAlMPAAB2AlOlAACiAAHSAAAIAACkAlbPAlaDAlVFAABYAlZNAlYlAAEeAABcAAAIAACkAADiAlwNAlnHAlmFAllDAliPAAACAlklAACiAAHSAACkAAAyAlvPAluFAltDAlslAAEQAABcAACkAAAyAADiAABuAAHoAADAAnzLAmohAl3PAAGwAmnHAmQFAl7NAAGAAl9jAAGIAmHBAmAdAAHKAmGDAmFfAmElAACiAAEeAAAoAADUAmPdAmODAmNfAmMlAACiAAEeAADMAAAKAABuAmUjAmTNAACgAAAIAmeBAmXdAAHKAmdDAmclAmbfAACiAAAoAAHUAAC8AmmdAmlfAmklAmjDAACiAAAKAAHUAAA4AAAyAADiAnEBAnDdAmsHAAHKAmwDAmvfAAAcAACIAm6jAmzFAAAyAm5NAm4lAm3PAAEeAADiAAFwAAAIAnCNAnBFAnAlAm_PAAEIAADiAAFwAACSAAB-AAA6AnejAndDAnSHAnJFAAGIAnRfAnMlAACiAnQPAnPNAAB2AAAIAAH0AACIAnclAnbfAnWFAABYAnaNAnZPAAEeAADiAAAIAACIAABWAAAKAnyNAnxDAnwFAnpHAnofAnlPAAACAnnlAACiAAH0AACIAnvlAnufAntPAAEQAADiAACIAABWAACQAAAKAAB6Ao1BAoMdAn3HAAHKAoLDAn6fAAAcAoKlAoDFAn-jAAAyAoCNAoBPAAEIAADiAADIAoJjAoINAoHPAAEeAADiAAAIAADCAAF8AACkAo0DAojjAoifAoZHAoSFAABYAoUlAACiAoYPAoXNAAB2AAAIAAIKAohlAocFAABYAogNAofPAAEeAADiAAAIAAHiAAAoAozFAoyNAoxfAoslAopHAACiAorPAAEQAADiAowHAovPAAACAAIKAAHiAAAoAAFyAAD2AACkAAC-AvOlAr_XAo6hAABIAqcTAo9dAACeApnVApAfAABaApWDApLFApEjAAC4ApGBAAAKApKLApJNAAAMAABuAAHoApNBAAAKApVLApUNApRPAAC0ApTHAABSAADiAAAIAAHoApmLApfjApcFApbBAAHyAAAcApeNAAGoAAAIAplBApkNApjFAACyAABYAACOAAAcAAGmAqDNAp4HApxFApsjAACoApuBAABEApwLAAGCAAHoApzBAABEAp3jAp2LAAGoAAHoAAAyAqCPAp7LAAC0AqBBAp-FAACWAqAjAAEeAAGSAAHoAADiAqbFAqQjAqHHAACoAqPPAqKBAAHyAqODAqNLAAC0AAHoAAAkAADiAqaBAqZDAqUHAABEAqYLAqXPAAC0AADiAACgAAAkAABuAAAIArQVAqffAABaAq7DAquFAqjjAAC4AqlHAABSAqtBAqqNAqpPAACaAADiAqsdAAEcAACYAAA8Aq6BAqxdAAEcAq5LAq4NAq1PAAC0Aq3HAABSAADiAAAIAAHCAAA8ArPLArGNAq_PAAC0ArFHArEBArDdAABcAADcAAA8AADiArOBArNdArKHAABcArMPAAC0AADiAADcAAA8AAGmAr-BArpdArUHAABcAroPArfNArYjAAEeAreDArbFAAEIArdLAAC0AAGSAAAkArnDArmFArjjAAAyArlLAAC0AACgAAAIAAAkAADiAr9DAr8LAr1NAruPAAC0Ar0HArxFAAGCArzfAACiAAAoAADiAr7fAr6FAr5jAABYAACYAAAIAAAoAAHCAAAkAAA8AtbVAsyTAsDdAACeAsFfAABaAshDAsUFAsJjAAC4AsLHAABSAsTPAsONAACaAsSLAsRhAAEGAAHcAAE4AADiAsgLAsXHAABSAsfPAsahAAEGAsejAsdNAAEeAAAIAAA2AADiAAE4AsxhAswLAslPAAEGAsvHAssFAspjAACoAsrNAAD8AACOAsuBAABEAAAcAADiAAE4AAG0AtaLAs1fAABaAtLhAs4PAAEGAtKHAtDFAs8jAACoAs-NAAD8AtCBAtBdAABcAACYAAA8AtJBAtGdAABcAtIDAABSAADcAAA8AADiAtZDAtUjAtPFAAC4AtTBAtSdAAEcAAA6AAA8AtYBAtXdAAEcAAA6AAA8AAG0AAE4AvNLAuKhAtfPAAEGAuJHAtyFAtjjAACoAtlNAAD8AtrdAtoBAABcAtqTAACeAAA8AtxDAtwTAtvBAABEAABuAACYAAAkAt-TAt1dAACeAt9NAt8DAt5BAABEAt7jAACgAAAyAAAkAAAIAuIBAuBdAABcAuHDAuGNAuFfAACiAAAoAAAIAAAkAAA8AADiAuwTAufjAuOdAACeAueDAuVFAuSHAACoAuUfAABYAACIAudNAuYPAAEeAucHAubfAACiAACIAADiAAAIAAAkAuvDAuidAACeAuuNAutFAuoHAunfAACiAACIAusPAurfAAEQAACIAADiAAA2AAHcAAAkAvMDAvBjAu4HAu1FAACoAu3fAACiAACIAvAPAu_fAu8FAABYAu-NAAEeAAAIAACIAADiAvLBAvKdAvFHAABcAvJNAvIfAAAcAACIAAHcAAA6AAA8AAAkAAE4AvyHAvbFAvSjAAGIAvaNAvXLAvWPAAACAABMAvZPAAACAABMAACsAvxNAvwPAvvjAvkfAvhVAAC2AvjDAAB2AAAkAvqhAvnXAABiAvpLAACgAAE4AvuDAvtVAABSAAFqAAHuAAFGAABMAAAIAxMPAw9NAw4LAwNVAv4fAAC2AwMDAv7FAACaAwLjAv-hAACgAwETAwBdAAF0AwDBAAAKAABcAwKBAwHXAAC0AwJdAAEaAAA6AAA8AACoAACiAw3DAwkTAwZjAwSdAAF0AwUhAACgAwYfAwXBAAGcAABcAAFqAwjFAwcXAAC0AwifAwfdAAGeAwhBAACWAABcAAFqAACoAw2BAwnhAAGwAw1fAwuFAwrdAAAcAwtXAAC0AAA6Aw0jAwxXAAC0AwzdAAAcAAA6AACoAAFqAAA8AAAkAw8hAw7XAABiAAE4AACqAxLFAxKjAxFDAxCVAAC4AxEfAABYAAFqAxJfAxIVAAC2AAAkAACiAACsAAAIAABMBKhbA9QRA2zJAxSPAAAEAxUHAAAAA0cLAxXXAAASAyflAxahAACqAx2VAxdDAAAeAxffAABaAxrjAxmTAxjFAAFGAxlNAACsAAACAxoFAAFGAxqNAACsAAACAxxBAxwFAxvNAAAIAAB2AABYAx1FAx0NAAAIAAB2AABYAyKTAyBNAx6jAACsAx8FAAAIAyADAx_fAAHuAACIAACSAyJFAyEjAAFGAyIDAyHfAAHuAACIAAIUAAACAyUjAyTfAyODAAHuAyQFAAFGAySNAACsAAACAACIAyYDAyXfAAHuAACIAyeBAydFAycNAAAIAAIUAACSAAAKAzjNAy-DAyjVAAAeAyvhAymFAAAIAysdAypTAAFoAyrjAACgAACoAyujAACgAACoAy3TAyyBAAA8Ay2dAy1fAADcAACIAABcAy9fAy8BAy7dAAAcAAA6AABWAACIAzOhAzHdAzCTAAFoAzEjAACgAzGFAAAIAACoAzNBAzKFAAAIAzMjAACgAACoAABcAzaBAzRFAAAIAzZjAzUTAAA8AzYVAzXdAABuAAA6AAFwAACoAziTAzhdAzejAACYAzgFAAAIAACoAABcAABWA0JDAzmVAAAeAz6BAzxhAzqdAAHoAzwFAztfAAGmAzvTAAA8AAAoAAACAz5fAz4FAz1dAAAcAz3TAAA8AAA6AAACAACIA0IdA0DTAz-hAAFoA0CFA0BfAADcAACIAAACA0HhA0GfAAGmAAFsAABWAABcA0bjA0aFA0NhAAGSA0VBA0QTAAA8A0UVA0TdAAAyAAA6AAFwA0ZTA0YdAAFuAABcAABWAAACAAEeA1yNA03lA0gjAACsA0iFAAAIA0oVA0lDAAAeA0nfAABaAABYA02hA0rXAABIA0xTA0wfA0vDAAHuAAEWAAHWA01fA00DAAHuAAEWAAHWAAFkA1XDA06VAAAeA1IBA09TAAA8A1FjA1AdAABuA1EXA1DhAACGAAEGAAIKA1HFAAAIAACoA1WhA1PXA1MjAACGA1OFAAAIAACoA1VfA1SjAACOA1UFAAAIAACoAAFmAAEGA1xhA1eXA1bjAACGA1dFAAAIAACoA1oTA1hBAAA8A1nfA1mdA1lVAAAoAAEWAABcAACiA1wdA1vBA1sFAAAIA1ujAABuAACoAAEOAAIKAAEGA2OlA19VA12DAAAeA14fAABaA18jA17FAAFGAAACAAB2A2FXA2AhAABIA2EFA2DjAAFGAACgAAACA2NDA2IfAAHuA2MjA2LFAAFGAAACAADIAAEWA2yFA2xjA2gDA2TVAAAeA2VfAABYA2bBA2aXA2ZhAAA2AAEGAAFmA2fTA2edAAFuAABcAAFsA2whA2jXAAA2A2pTA2ofA2nVAAH2AAEWAACiA2vVA2udA2tBAAAyAAEOAAIKAAEWAAEGAAEeAAACA7RlA22PAAAEA48HA3lFA26NAAAiA3AVA29fAABaA2_DAABOAAD-A3GTA3DdAACeA3FBAABEAAEAA3OXA3JLAAASA3LhAABIA3NjAACoAACgA3cdA3RBAABcA3bhA3aDA3VjAACoA3XLAACqA3ZfAACiAADIAAAKAAGYA3kfA3jhA3gjAACoA3iLAACqAAFyAAA6AAAoA4TfA3oVAABaA3-BA3rTAABEA39jA3uNAACsA30XA3xLAAASA3zhAABIAAHeA32DAACiA38LA35dAABcA37hAACqAAA6AAAMAAHYA4SjA4BNAACsA4LLA4EXAAASA4KdA4HTAACeA4JDAACiAAAKAAEAA4NDAACiA4RhA4QXAABIAAAMAAHeAAHYA4jBA4WTAABEA4iDA4ZVAABOA4fXA4cLAAASA4edAABcAAAoA4hdAABcAAAoAAD-A47DA4mVAABOA46jA4vXA4qLAAASA4sNAACsA4uhAABIAAHeA45hA44dA4zLAACqA41NAACsA43TAACeAACyAAEAAACIAAHYAAD-A6ELA5fNA5AXAAASA5ChAACqA5MVA5FfAABaA5LDA5IFAAEKA5KjAACsAAHYAAD-A5WTA5PjAACsA5VFA5SBAAESA5UdAACeAAEAAAHYA5eBA5ddA5aFAAEMA5cjAACsAAHYAAA6AAGYA5hXAAASA5jhAACqA6DjA50fA5nVAABaA5vBA5uFA5rdAAAyA5tTAAHyAAA6AAACA5zTA5ydAACeAAEAAAGYA58dA53TAACeA57BA56FAAAyAAACAAGYA6CBA6BTA6AFAAHyAAACAAA6AAEAAAHaA62NA6HjAACsA61FA6gBA6VDA6MVAAEKA6OTAAESA6QdAAEMA6UXA6TfAAEUAAAoAAECA6XTAAESA6ffA6aVAABaA6eXA6dhAABIAAHgAAEWAAD-A6sDA6jVAAEKA6rdA6qhA6nTAACeA6pXAABIAAEOAAHgAAEAA60fA6vVAABaA6zTA6ydAACeAAEAAAAKAAD-AAHYA7QhA65XAABIA7PjA7OFA7BVA6-fAABaA7ADAAHwAAD-A7JdA7EBAAAyA7IDA7HTAACeAAEOAAEWA7NBA7MTAAHyAAECAAEAAAACAAHaAAHgA9PHA7UPAAAEA8INA7XFAAAiA8HjA7eXA7bhAACGA7dLAAASAAEGA70dA7pfA7iTAACYA7kBAAIcA7mVAABkA7oDAAH8AAAKA7rTAACYA7zDA7uVAABSA7yhA7xLAACgAAFmAACIAAD-A7-fA79BA74TAABEA78LA77hAACgAAA6AAIKAAEAA8GBA8BTAABEA8FLA8EhAACgAAA6AAIKAAEAAAHYA9OFA9NjA8uhA8NXAAICA8fdA8QTAADoA8YfA8TVAABUA8VDAABYA8XBAAAyAAAKA8eDA8bLAACmA8dVAABSAAFmAAD-A8nfA8iVAABUA8kLAACmA8mDAABYAAH6A8tDA8qVAABSA8sLAACmAAFmAAD-A9EdA87fA8yTAADoA80BAAAyA82DAABYA86LA85XAAASAAGYAAEGA9DLA8-XAAASA9ATAADoA9CBAAAyAAGYAAEGA9IXA9HLAAASAAEGA9MTA9LBAABEAAEAAAA6AAEeAAH4AABGBCuJBAxlA9UHAAAAA-yPA-BNA9YFAADWA9ajAAEeA9gVA9dfAABaA9fDAAAeAABYA9mXA9jLAAC0A9lhAABIAAFYA90TA9vDA9qfAAHuA9uLA9thAAEGAACIAAEiA9zhA9yLAAEGAAEgAACSA98DA93fAAHuA97hA96LAAEGAAEiAACIA-AhA9_LAAEGAAEgAACSA-LVA-EfAABaA-GDAAAeA-KFA-JjAAFGAAFQAAEoA-RXA-OLAAC0A-QhAABIAAFYA-pLA-cTA-VdAACeA-XBAAA8A-bFA-ajAAFGAAFQAAHQA-ehAAEGA-kFA-jfA-ijAAFGAAFQAACIA-oDA-nfAAHuAACIAAEqA-xjA-sFAAFGA-wfA-vDAAHuAAAMAAEiAAFQA_4DA-1VAAAeA_HFA-4jAAFGA-6fAAHuA_GNA_BLA--XAAFOA_AhAAFEAACIA_FXA_EhAABIAAFYAAEiAAFQA_hBA_KfAAHuA_WXA_NhAABIA_VjA_QTAAA8A_ULA_TNAAGoAAACAAFYAAEuA_gLA_ZTAAA8A_fNA_ehA_djAACgAAEuAACIAAACAAEiA_3dA_kTAACeA_uXA_tjA_ohAABIA_sLA_rNAAGoAAACAAFYAAEuA_2jA_1LA_0hA_zNAACgAAACAAEyAAEOAAEuAAE6BAwfA_7VAABaBAPFBAGXA__jAAFGBAFNBACLAAFOBAEhAABIAAFYAAFQBAOhBAJjAAFGBANNBAMLAAFEAAEWAAFQAAEwBAnXBAcdBAThAABIBAbjBAWTAACeBAaLBAZNAAGoAAACAAFYAAEuBAmBBAljBAghAABIBAkLBAjNAAGoAAACAAFYAAEuAAE6BAvhBAujBAtLBAsNAACgAAACAAEWAAEuAAEwAAEmBAzHAAAABCtPBB0FBA3NAAF4BBzjBBUDBA7VAAAeBA9fAABYBBJXBBEBBBBTAAA8BBDdAAAyAAAoBBITBBHdAAFuAABcAAFsBBPBBBMTAAA8BBOdAAAyAAAoBBTTBBSdAAFuAABcAAFsBBkBBBXTAAA8BBdXBBahAAA2BBcLAAC0AAFYBBhVBBgfAAH2AACiBBjdAAAyAAHmBByfBBnVAAH2BBtXBBsTBBrdAAFuAABcAAAKBBxTBBwdAAFuAABcAAAKAACiAAFQBCUDBB3VAAAeBCTNBCSjBB7fAAGyBCHXBCCTBB_dAAF0BCBBAAA8AABcBCEhAABsBCGLAAC0AAFYBCNTBCMLBCLhAACgAACIAAEiBCRhBCQLAACgAAEiAACIAACoAACEBCsNBCrjBCcXBCZhAABsBCbLAAC0AAFYBCgVBCffAADKAACiBCmTBClhBCkLAACgAAAWAAFwBCqhBCpLAACgAAAWAAFwAACoAACEAACCBH-lBFjHBEWfBCzVAABaBDjFBDMBBC3TAABEBC5jAACoBDLNBDCLBC9XAAF-BC_hAAD8BDBdAABcAAA6BDEDAACiBDGdAABcBDKhBDJXAABIAACkAAFYAAFQBDOjAACoBDiNBDbLBDSXAAF-BDUDAACiBDWhAAD8BDaTBDZdAACeAABwAAAKBDdDAACiBDhhBDgXAABIAACkAAFYAAFQBD_BBDmTAABEBDyhBDpXAABIBDrDAACiBDxjBDwLBDvNAACgAAAIAACkAAHYBD-LBD9jBD8NBD3PAAEeBD5dAABcBD7XAAGoAAA6AAAIAAHYAAFYBEVdBECTAACeBEOXBEFhAABIBENLBEMNBEJPAAC0BELDAACiAAAKAAAIAAFYBEULBEThBESDAACiAAAKAAGYAAC-AAEABE4FBEhBBEaTAABEBEgDBEdVAABOBEfdAABcAAAoAAD-BE3DBEkVAABOBEyLBErXBEoNAAF-BEqjAACoAAFQBExhBEujAACoBEwNAAD8AAFQAACIBE2XBE1hAABIAAFYAAEiAAD-BFiDBFPBBE8VAABOBE-TAABEBFKXBFBhAABIBFJLBFINBFFPAAC0BFHdAABcAAAoAAAIAAFYBFOLBFNdAABcAAAoAAEiBFRVAABOBFbLBFajBFZNBFWXAAGoBFYhAACgAACIAAAIAAHYBFhjBFghBFfXAABIAAEiAAFYAAHYAAD-BH9PBHCNBGTLBFoXAAC0BF-fBFrVAABaBFtjAAEeBF9FBF2BBFxTAACWBFzdAAEIBF1hAAEGAAA6BF4hAAEGBF8TBF7dAACeAAEAAAGYAAHYBGAjAAEeBGSFBGLBBGETAACWBGGdAAEIBGKVBGJDAACaAAD-AAAoBGRDBGOVAACaBGQhAAEGAACIAAD-AAHYBGVjAAEeBHBFBGuBBGjDBGaVAACaBGcTAACWBGefAAEQBGiXBGhdAAEIAAAoAAEiBGlTAACWBGtfBGoVAABaBGshBGrXAABIAACkAAFYAAD-BG4fBGxVAABaBG3hBG0DAAEQBG2XAABIAACkAAFYBHADBG7VAACaBG_XBG-hAABIAAFYAAEiAAD-AAHYBHmLBHFXAAC0BHHhAAEGBHljBHkFBHXfBHMVAABaBHSBBHPdAAAyBHRTAAHyAAA6BHWTBHVdAACeAAEAAAGYBHdBBHaTAAHyBHcdAAAyAAA6BHjDBHiTBHhVAAHwAACIAAGYAAD-AAAIAAFQBH8hBHpXAABIBH7jBH6FBHxVBHufAABaBHwDAAHwAAD-BH5fBH2BBH1DAABYAACkBH4DAABYAACkAAEiAAAIAAFQAAFYAADiBKgHBKfPBJUNBIDFAAACBJTjBIoBBIZfBIIVAADKBIKDAAB2BIULBINXAAC0BIPdAAFKBIRTAABEBIThAACgAAA6BIYhBIXXAABsAACkAAFYBIbdAAFKBIhXBIeLAAC0BIghAABsAAFYBInDBIkVAABSBImTAABEAAAoAAD-BI-DBI1LBIsXAAC0BIufAAB2BI0dBIxTAAF0BIzhAACgAAGYAAEABI9hBI4XAABsBI6VAABSBI8fAAB2AAEiAAFYBJKLBJJfBJCVAADKBJEXAAC0BJITBJHdAAF0AAEAAAAKAAD-BJSfBJRhBJOVAADKBJQXAABsAACkAAFYAAD-AAHYBJ-LBJ9jBJ8FBJZXAAC0BJrfBJcVAABUBJkBBJfdAAAyBJhhAAFkBJjTAABEAAA6BJmDAABYBJqTBJpdAADoAAEAAAAKBJ1dBJuBAAAyBJ0DBJxTAADoBJzhAAFkAAGYAAD-BJ7BBJ4TAABEBJ6hAAFkAAA6AAEAAAAIAAFQBKeFBKdjBKUfBKLBBKEVAABUBKGDAABYBKKhBKJXAAICAACkAAFYBKThBKOXAAICBKQDAABYBKSVAABUAACkAAFYBKchBKXXAAICBKbDBKaVAABSAAEiAAD-AAFYAAFQAAAIAACCAABGBbLlBR8XBOdTBKmdAACeBMQBBKphAABIBLdLBLCVBKtHAABEBKvPAAC0BK1jBKyFAAHyBK0NAAGoAAACBK9NBK4FAACyBK8JBK7RAAC-AAEuAAHYBLBRBLAJAAC-AAHaAAFQBLMjBLFFAAHyBLHNAAGoBLJHAABEBLLPAAC0AAACBLOHAABEBLQPAAC0BLYRBLTJAAC-BLXFBLWNAACyAAHaAAHYBLcNBLbFAACyAAEuAAFQBL9jBLgFAAHyBLyfBLjHAABEBLrNBLmPAAEeBLqJBLpRAAIaAAFYAAHgBLxJBLwRBLvPAAB8AAACAAFYAAHeBL2DBL1VAAAKAAGWBL8JBL7RBL6NAAIaAADkAAFYAAD-BL_HAABEBMPRBMIJBMDPAAB8BMHFBMGNAAAIAACgAAFkBMOFBMNPBMMNAACWAACgAAHgAAHYAAFYBNgjBMThAABIBM5LBMsfBMXVAABaBMZNAAGoBMjFBMiJBMdHAACoBMfPAAC0BMhRAAIGAAE6AAEABMrRBMqJBMnHAADgBMpPAAC0AAACAAEAAAHQBM4DBM3VBMwFAAHwBMyPAAC0BM0HAABSBM2NAAGoAAACAAGWAAAcBNPfBNEFBM9HAACoBNDPBNCJBNBRAAHUAAFYAAEAAAFcBNONBNHPAAEeBNNHBNMJBNLRAAIAAAFYAAEAAAFcAADYBNfJBNeRBNXFBNUPAAHUBNWHAACoAAFcBNdNBNaHAAIABNcPAAEeAAFcAADYAAFYAAEABOcFBOBfBNkhAABIBN6LBNnVAABaBNxNBNqHAAGCBNsPAAC0BNwJBNvRAAAIAAE6AAEABN5RBN4JBN1HAADgBN3PAAC0AAFKAAEAAAFQBOANBN_JBN-RAAAIAAFYAAEAAACgBObDBOONBONVBOGHAABSBOIPAACaBOMJBOLRAAAIAAE6AAEAAAGWBOaRBOTHBOSVAABSAAGWBOZPBOWLAAC0BOYhAABIAACgAAFKAAFQAAAcAAAyBP1VBOgfAABaBPIDBOjhAABIBOxLBOmHAABSBOoPAAC0BOsBBOrdAAEcAAGuBOwRBOvJAACkAAA8AAFABPHdBO0BAAEcBO-FBO3HAABSBO9PBO6NAACaBO8jAAHwAACgAAFgBPGNBPFjBPCHAABSBPEPAAEeAAFgAAGKAAHOAAGuBP0BBPzdBPMhAABIBPgjBPXLBPQNAAGoBPSFAAAyBPWRBPVJAAIEAAD-AAEoBPZFAAAyBPfNBPcHAABcBPePAAEeAAFeAADkBPyJBPpRBPkLAAIEBPmPAAHSBPoHAABcAAFeBPxNBPsHAABcBPwPBPvFAAEIAABYAAEmAAFQAAD-AAGuAAGQBRHBBRGdBP5HAABcBQbPBP8hAABIBQOjBP_NAAEeBQBFAAAyBQJJBQERAAHSBQIDBQHLAAC0AAFYAAE8BQNDBQMLAAC0AAHeAAAkBQQLAAC0BQaNBQTFAAEIBQZDBQYJBQXRAAHSAAFYAAHYAAGMAACgBQ3RBQyJBQfLAAIEBQpFBQofBQjjAAAyBQlNAAAIBQnhAABIAACgAAGWBQxfBQwNBQtjAABuBQvDAAAcAAGMAAACAAGWBQ2DBQ1fAAAcAAGWAAAkBRFDBQ8jBQ7fAAAcAAGWBRENBQ_hAABIBRDFBRCfAAAcAAGWAAEuAAFQAAFMAAGuBR7DBRmjBRLhAABIBRZLBRYfBRPNAAGoBRRFAABYBRXRBRUHAACiBRWPAAC0AAACAAE0AAGWBRldBRkfBRdFAABYBRjNBRgHAACiBRiPAAEeAAFgAAHOAAGWAAGuBR6FBR5fBRqhAABIBRsHAACiBRyPBRvNAAEQBRxLAAC0AACgBR4RBR3JBR2NAAAIAAGUAAA8AAFAAAGWAAGKAAAKBXQTBUPVBSAdAACeBTSBBSDHAABEBSljBSGFAAHyBSSPBSJNAAEeBSNLBSMhAAEGAABCBSRJBSQRAAB8AAE4AAFWBSeJBSVfAABaBSXDAAAKBSdLBScNBSbRAAIaAAEmAAACAAG4BSkLBShDAAAKBSjfAABaAAD-AAG2BSzPBSyhBSpLAAEGBSxNBSsFAACWBSuDAAAKBSwfAABaAABYAAG-AABCBTJLBTAJBS5RBS4hAAIIAABCBS_NBS8fAABaBS-DAAAKAAEmAAFQBTINBTHFBTEfAABaBTGDAAAKAAD-AAHYAAHaBTRJBTQNBTPFBTORAAAIAAE4AAHGAAG-AAG2BTujBTVfAABaBTtDBTYFAAHwBTmLBTdNBTchAACgAABCBTlRBTgHAABSBTkPBTjJAACAAAEAAAACAAHQBTsNBTpHAABSBTrPAAEeAAFiAAHMAAAcBUOFBT_NBTyfAABaBT-DBT1PAACaBT3HAABSBT9LBT8JBT7RAAAIAAE6AAEAAAFiAAAcBUNRBUGHBUDDAABSBUFfAABaAAAcBUMPBULhBUKLAAEGAAG-AABCAAFKAAFQAAAyBVvjBVufBUtHBUUFAACoBUWDAACiBUiNBUhJBUaRAAIABUcdAACeBUghBUfLAACgAAE4AABCAAAkBUsRBUrJBUmBAABEBUqLBUphAAF6AABCAAAMAAAkAAE8BVLPBUwNAAEeBU-FBUzBAAHyBU9hBU6JBU3RAAHUBU5LAAEGAAE4BU8DAABYAAAkAABCBVCLBVBhAAEGAABCBVKRBVJJBVGdAACeBVIBAAB8AAHMAAFWAAE4BVhLBVUDBVPFAABYBVTNBVShAACgAABCAAACBVgRBVfJBVehBVZBAAIIBVbFAAGSBVdNAACgAAACAABCAAAkAAFMBVtRBVsJBVpBBVmFAAHyBVoNAAIaAAACBVrdAACeAAFiAAG2AAE4AAGWBWhLBWghBWHDBWGfBV1HAACiBV3PAAEGBWBRBV6JAAGmBV8dAACeBWAFBV_NAADkAAHaAAHYBWFNBWEFAADkAAEuAAFQAAGWBWfFBWeJBWXRBWMBAAIIBWOHAAF6BWQdAACeBWWfBWTNAAAIBWVPAAEGAAFKAAAcBWdNBWaHAAD8BWcPAAEGAAFMAAFQAAAkAAGMAABCBXPNBW-FBW9fBWuPBWnDAAEQBWpBAACWBWtJBWsRAAAIAAE4AAAkBW4HBWxdAACeBW3RBW0JAAAIBW2BAABEAAEAAAE4BW8RBW7JAAAIAAG2AAE4AAGWBXODBXNfBXCHAACiBXMPBXLJBXKRBXHdAACeBXJBAAB8AAAyAAE4AAHYAAHGAAGWAAGMAAG-BZIBBZHdBYYVBXVHAABcBXzPBXmNBXZjAAEeBXbFAAEIBXlJBXeRAAHSBXkLBXhfAABaBXjDAAEcAABYAAE4AAHYBXuRBXpJAAHSBXrDAAEcBXtfAABaAAD-BXyLBXxhAAEGAABCAAE4BYBjBX2DAAEcBX4fAABaBYALBX_JBX-RBX9hAAHoAABCAAEmAAD-AAG4BYPLBYEDAAEcBYGfAABaBYOJBYNRBYMFBYLNAAAIAAB2AABYAAEmAAD-BYXJBYWNBYTDAAEcBYVfAABaAAG4AAG-AAG2BZGfBYbDAAAcBYxjBYeFAAAyBYoNBYhPAAEeBYjHAABcBYnRBYmJAABuAAAkAAFMBYwRBYvJBYsHAABcBYuPAAHSAAACAAAkAAE8BZFFBY8NBY1PAAEIBY3HAABcBY7RBY6JAAAIAAAkAAFMBZERBZDJBZCLBZBhAAHoAABCAAG-AAAkAAFQAAGMAAGWAAGuBbKhBabLBZ0fBZjjBZOPAAEGBZYHBZRFAACoBZXJBZURAAF6BZWNAACgAAE0AAA8BZiRBZhJBZcDAAGmBZeFAAGSBZgNAACgAAACAAA8AAFABZzFBZqNBZnDAADkBZpVAABaAAAKBZsPAAEGBZyHBZxJBZwRAAF6AAFQAAA8AAGUAAGKBaaDBaFjBaEVBZ5FAAHwBZ7NAACgBaDRBaCJBZ_HAABSBaBPAACAAAACAAA8AAE0AAGWBaZFBaQNBaJHAAD8BaLPAAEGBaPRBaOJAAAIAAA8AAFABaYRBaXJBaUHAAF6BaWPAAEGAAGUAAA8AAFQAAGKAAGQBbBjBayfBaxJBamFBahHAACoBalPBakRAAHUAAE4AAEOBawNBapPAAEeBavHBasDAACiBauRAAIAAAE4AAEOAACyAAA8BbADBa_VBa2FAAHwBa-NBa9JBa6HAABSBa8PAAEeAAEOAAA8AACyAAGWAAGQBbJFBbINBbHJBbGRAAAIAAE4AAA8AAG-AAGKAABCBjdHBgIPBfBfBdqjBbvNBbSVAADKBbUDAAB2BbaBBbXTAABEBbZdAAFKAAGuBbuJBbjXBbeLAAC0BbghAABsBbiRAADiAACqBbthBbmFAAACBbsTBbpLAACgBbrRAADiAAE4AAAKAABCAAAkBcZFBbyVAABUBb-hBb1XAAICBb3DAABYBb9JBb6LAAFkBb8RAADiAAE4AAAkBcMTBcBdAADoBcLXBcELAAC0BcKRBcHJAADiBcJBAABEAAEAAACqAABCBcYdBcPBAAAyBcXJBcSRAADiBcWLBcVDAABYAAAKAACqAAA8AAGuBdDLBcoBBcdXAAC0BcnhBcgVAAGGBciDAAFeBcmJBclRAADiAAE8AAAkAABCBc6RBcrJAADiBc5TBcyDBcvXAAC0BcxdAAD0AAEABc4VBc1XAAC0Bc3dAAAoAAEAAAAkAAA8BdCdBdBTBc-DAAD0BdAVAAAoAAE8AAE0AAEMBdlhBdaXBdPdBdIBAABeBdKTAAA6BdMDAAE2BdOVAACIAAAKBdVBBdSDAAE2BdUTAABEAAGuBdZRBdYJAADiAAEAAAEMBdgBBdfJBdeRAADiAAE4AAFWBdkRBdjJAADiAAFWAAE4BdpRBdoJAADiAAFEAACqBegFBdtNAAACBefRBeCXBdxLAAC0BeBhBd0DAAE2Bd6BBd3dAABeBd5TAABEAAGuBd8JAADiBeATBd_VAACIAAAkAAA8AACgBeUTBeFBAABEBeLDBeIJAADiBeKdAAD0AAEABeNJAADiBeTVBeSLBeRdAAAoAAEAAAG-AAAkBeedBeXJAADiBedBBecLBebhAAFcAABCAAG-AAA8AAGuAACsBfAJBejRAADiBe_NBeuLBenXAAC0BethBeqVAAGGBesDAAFeAAGMAABCBe-hBe9XBe2dBezBAABeBe1TAAA6AAGKBe4DAAE2Be8TBe7BAABEAAAyAAGuAAE4AACqAACsAAFGBgHVBfEDAABSBgGJBfHRAADiBfvNBfcLBfLXAAC0BfTBBfOFAAACBfShBfRjAACgAABYAABCBfbTBfWFAAACBfajBfZdAAF0AAAcAABYAAGQBfuhBflBBfkXBfhjAABsBfjFAAACAABYAAE4BfnFAAACBftjBfsTBfrXAABsAAE4AAGQAABYAACqBgFFBgEjBf7hBf0XAAICBf4BBf3LAAFkAAE4Bf6LAAFkAAE4BgDLBgATBf_XAAC0AABCBgCXAAC0AABCAACqAACsAAEUAAD-AAFqBjcRBiZJBhMLBgNXAADgBhLhBgwfBgRDAAGmBgXFBgUjAAGSBgWNAAAIAAEeBgdBBgadAAHoBgcTAABEAAGuBgnjBggNAACgBgmTBglVBgkdAAAoAAEIAADyAADqBgvTBguNBgtVBgsdAAAoAAAyAAGMAAEeAAGKBhKVBgzDAABSBg_BBg6jBg3FAAGSBg5NAACgAAEQBg-NBg9FAAAIAABYAAEeBhFFBhCjAAGSBhENAAAIAAEeBhJNBhIjAACgAABYAAEQAAFqAABCBiYXBiXhBh4fBhhjBhSDAAE2BhUFAAICBhaBBhXdAABeBhZTAABEAAGuBhcNAAH-BhgTBhfVAACIAADyAADqBhtdBhkBAABeBhmTAAA6BhoDAAE2BhsFBhrNAAAIAAEeAAGKBh3TBhwDAAE2Bh0FBhzNAAAIAAEeBh2BAABEAAAyAAGuBiWVBiHjBh8DAABSBiCBBh_FAAICBiBNAAH-AAEQBiEFAAICBiGNAAH-AAEQBiPBBiKDAABSBiONBiNFAAAIAABYAAEeBiRDAABSBiVFBiUNAAAIAAEeAABYAAFqAAEGAAHEBizFBiufBipdBiiVBifTAAAoBihBAAAgAAA8BioDBilTAAD0BinBAAAcAAA8AAAkBitTBisBAABEAAEAAAGuBiyDBixVAABSAAFqAAD-BjbNBjajBjVfBjMTBjBXBi-dBi7DAAD0Bi9VAAAoAAAkBjABAABEAAEABjDBAABEBjLLBjKdBjHDAAD0BjJVAAAoAAAkAAEAAAHEBjUdBjTBBjQVAAAgBjSDAAAcAAAkAAA8AAGuBjZDBjYVAABSAAFqAAD-AAFGAADWAABMBm3PBlufBktFBkcBBj5DBjuNBjlTAACWBjrhBjoXAAGgBjqdAAAcAAGuBjtdAAAcAAGuBjwjAABYBj4RBj3JBj0dAAAcBj2TAAB8AAGuAABGAACsBkbVBkGjBj9TAAA4BkDhBkALAAGGBkCdAAAyAAGuBkFdAAAyAAGuBkORBkNJBkKTAAB8BkMdAADQAAGuAABGBkaNBkVLBkSXAAC0BkUhAAGGAABCBkZhBkYXAACIAAE4AACqAACsAABOBksTBkrdBkgVAAAoBkqDBkjNAAGeBknRBkmJAAGqAABGBkpjAABYAACsAABOAABcAACMBltjBlINBkxVAADKBlHDBk4TBk1BAAGcBk3dAAF0AABcBlGBBlDhBlCJBk9RAACOBk_LAACgBlBXAABsAAE4AABGBlFdAAAcAAGuAACMAABOBlsRBlrJBlULBlNXAAC0BlThBlQVAAGGBlSDAAGmAABOAABCBliBBlbDBlYdAAAcBlaTAAB8AAGuBlhVBledAADQBlgTAAB8AAGuAABOBlqTBlpdBloXBlnhAAA6AAD8AAF-AABcAACMAABGAABKAACoBm2DBm1VBmcFBmJBBl0NAACaBl4RBl3JAACAAABGBmIjBmBhBl8XAACSBl-TAAAKBmAdAAAyAAGuBmHLBmETAAAKBmGXAAC0AABCAACqAACsBmbJBmMRAACABmONAACaBmajBmZTBmUXBmTdAAC8AABcBmYLBmXdAAC8AABcAAE4AACMAACsAABGBm0JBmfRAACABmzNBmyjBmtLBmkXAAC0BmqTBmnBAAAKBmpdAAF0AABcBmshAACgAABCBmxhBmwXAABsAAE4AACqAACoAABKAABGAAFqAACiBpHRBpGJBoNLBnmNBnRfBnOjBm_DAACOBnHBBnGVBnDTAADMBnFdAABuAAGuAABOBnNVBnKXAADIBnMhAACgAABCAABOBnQFAAAIAACoBnlVBnkDBnVXAACkBndTBnchBnZdAAHkBnbBAAAKAABcAABCBnjhBniBBnhdAAHoAAGuAACMAABCAACiAAFqBoMjBoLFBn6fBnrDAABYBn5VBnyBBnvTAAA4BnxdAAAyAAGuBn4TBn1XAADCBn3dAAAoAABcAACMAABOBoKVBoJDBoETBn_XAACkBoBdAAC8BoDBAAAKAABcBoGhAAGSBoIXAACkAABCAACiAAFqAAACAAEeBpFXBpEhBopfBoaTBoTVAACIBoZDBoWBAACUBoYdAAA6AABcAABOBooBBondBoeDAAAcBokFBohNAAAIBojVAACIAABOBomVAACIAABOAAGuAACMBpDVBpCDBo3jBoyBBovTAAAKBoxdAABwAAGuBo0FAACSBo2NAAB-AAACBo9BBo6TAAAKBo8dAABwAAGuBpBFBpANAAAIAAEeAACoAACiAAFqAAEGAAHEAABGAABMChEnCHxbB3IlBu3HBrePBpPRAABMBpRJAABGBqLLBpUXAAHEBpWhAAEGBpyfBpZVAAFqBpbDAACiBpnjBpiBBpfFAACoBphNAAEeAAAIBpmTBpldAAGuAABwAAAKBptBBpsFBprNAAACAAB-AACSBpxTBpwdAAGuAABwAAAKBqCTBp1BAACMBp3dAAGuBqBDBp8FBp7VAABOAACIBqANBp_VAABOAACIAAAIAAAcBqKVBqFDAABOBqJBBqIdAABcAAA6AACUAACIBqzNBqOjAAEeBqQFAAACBqifBqTVAAFqBqVDAACiBqbTBqahBqZXAABCAACkAAGSBqhXBqgdBqfBAABcAAAKAAC8AACkBqyDBqlVAABOBqtBBqoTAACMBqsXBqrdAABcAAAoAADCBqxTBqwdAAGuAAAyAAA4AABYBrJfBq2VAAFqBq4DAACiBrIXBrBTBq8hAABCBq-BAACMBrAdAAGuAAHoBrDhAABCBrHdBrGBAABcAAAKAAHkAACkBrNjBrMFAACoAAAIBrdDBrWBBrRVAABOBrVXBrUhAABCAACgAADIBrYVAABOBrcTBrbdAAGuAABuAADMAACOBsofBrhDAACiBrjVAAFqBr9FBrmJAABGBr8RBrpNAABKBrrjAACoBrxLBruhAACqBrwXAAE4AABsBr7XBr2TBr1hAABCAACgBr6BBr5dAABcAAF0AAAKAAC0AACABsRBBsAJAABGBsQRBsPNBsEjAACsBsGTAACMBsMXBsJLAAE4BsLdAABcAAC8BsOdAABcAAC8AACaAACABsnNBskRBsVjAACsBsdhBsYLAACqBscTBsbXAABCAAC0AAAKBsjXBsiTBshdAAGuAAAyAAAKAACSBsmJAABGAACAAACaBtqFBsrjAACoBtRNBsuRAABKBswJAABGBtILBs7BBs0TAACMBs2dAABcBs4XAAF-Bs6hAAD8AAA6BtDDBs-VAABOBtCdBtBTAAGuAAB8AADQBtHdBtGTAAGuAAB8AAAcBtQXBtLhAABCBtPVBtODAABOAAGmAAGGAAC0BtpVBtUDAABOBtkTBtXBAACMBtbhBtadAAGuAAAcBtdJAABGBtjRBtiLBthXAAE4AABsAACgAACOBtoBBtndAABcAAF0AAGcAADKBt8BBttTAACMBtvdAABcBt7VBtyDAABOBt6NBt3RBt2jAACsAABYBt5JAABGAAGqAAGeAAAoBugDBt_VAABOBuVjBuORBuDNAACsBuJLBuGhAACqBuIXAAE4AACIBuNXBuMhAABCAAGGAAC0BuQJAABGBuUTBuTdAAGuAADQAAB8BufTBuahBuZdAAGuAAAyBueLBuddAAGuAAAyAAGGAAA4BusNBurjBukRAACsBumJAABGBuqdBupTAAGuAAB8AAAcAABYBu2TBuxhBuwdAAGuAAAcBu1XBu0dAAGuAAAcAAGgAACWByNPBu6RAABMBv-JBvlFBu-NAADWBvAjAAFGBvGfBvDDAAD-BvFVAAFqAABSBvQTBvJdAAGuBvLBAAA8BvPVBvODAAAkAAAcAAAgBvcXBvbBBvULAAHEBvWdAAEABvaDBvZVAAAkAAAoAAD0AABEBvgdBvfBAAEAAABEBvkDBvjVAAAkAAAoAAD0BvrfBvoDAAD-BvqVAAFqAABSBvxdBvuTAAGuBvwBAAEAAABEBv5VBv0DAAAkBv4TBv3BAAA8AAAcAAD0Bv9TBv8BAAA8AAAgAAAoBxMLBwBXAAHEBwDhAAEGBwjfBwGVAAFqBwWjBwPBBwODBwLFAABYBwNNAAEeAAAIAABSBwVDBwSNAAEeBwUFAABYAAAIAABSBwiDBwdBBwcFBwbNAAEQAAH-AAICBwhFBwgNAAEQAAH-AAICAABSBw7jBwwdBwnTAAGuBwvDBwsFBwrBAAAyAABEBwuNAAEeAAAIAAE2Bw6BBw5TBw4DBw1FAAGKBw3NAAEeAAAIAAE2AAA6AABeBxLDBxKFBxFBBxENBxBTAADqBxDVAADyAACIAAH-BxJdBxITAAGuAABEAABeAAICAAE2ByMXBxPhAABCBxrfBxSVAAFqBxqDBxfBBxaFBxXNAAEQBxZjAABYAACgBxejBxdNAAEeAAAIAAGSBxljBxiNAAEeBxkFAABYAAAIBxpFBxoNAAEQAACgAAGSAABSByLDByGFByBBBx4jBxxTAAGKBxzNAAEeBx1VAAGMBx3dAAAyAAAoByANBx7TAADqBx9VAADyBx_dAAEIAAAoAACgByFdByETAAGuAABEAAHoByKjByJNAAEeAAAIAAGSAAGmAADgBzVfByQVAAFqBzUDByTJAAD-BzTRBysNByXFAAEUByZjAACsByjhBycLAACqBygTByfXAABCAAC0ByiXAABCAAC0ByrXByoBBynLAAE4AAFkByqLAAE4AAFkAAICBzALByvhAACqBy5BBy4FByzjAABYBy1TAAGQBy3XAAE4AABsAAACBy7XAAE4By_jBy-FAABYAAACAABsBzSXBzLBBzETAAGQBzKFBzHjAABYBzJdAAAcAAF0AAACBzRFBzOhAABCBzQjAABYAACgAAACAAC0AADiAABSB0tjBz4FBzZJAAFGBz3RBzcNAACsBzuLBzfhAACqBzhXAAE4BzpdBzoDBzlTAAGuBznBAAAyAABEAAE2BztBBzsTAAGKAAA6AABeBz2XBzxhAABCBz1VBz0DAAGMAAFeAAGGAAC0AADiB0sNBz7RAACsB0ZXB0ITBz_dAAGuB0HJB0CBAAA8B0ELAAG-B0GhAABCAAFcAADiB0YBB0TDB0SJB0NVAAAkB0PLAAG-B0RdAAEAAAAoAADiB0XJB0WdAAEAAAD0AADiAABEB0rLB0chAACgB0qDB0lBB0kJB0hTAAA8B0jVAAAkAACIAADiB0pdB0oTAAGuAABEAABeAAE2AAC0AAACB2pNB2AFB1XLB02hB0zRAACqB01JAAFEAADiB1CXB09BB06RAAE4B08JAAFWAADiB0_JAAFWB1BRAAE4AADiB1OdB1JBB1GRAAEMB1IJAAEAAADiB1NDB1MTAAGuAABEAAE2B1WBB1VTB1UDB1TVAAAKAACIAAE2AAA6AABeB1zBB1iRB1bdAAEMB1dTAAE0B1hDB1gVAAE8AAAoAAD0B1yJB1lTAAA8B1tDB1oVAAAkB1sXB1rdAAEAAAAoAAC0B1xXB1wdAAEAAAD0AAC0AADiB1_XB12hAABCB1-VB19DB16JAAAkB18RAAE8AADiAAFeAAGGAAC0B2oVB2dhB2QTB2FdAAGuB2PBB2IJAAA8B2ORB2LLAACqB2NDAAAKAABYAADiAAAyB2cdB2TXAABCB2bLB2WRAACqB2aJB2ZBAAEAAABEAADiAAC0AADoB2nXB2mDB2hJAAAkB2lLB2kRAAE4AADiAAFkAABYAAICAABUB3HVB3GDB3BBB2uJAAAkB26XB2xhAABCB25FB20TAAAKB24LB23RAAE4AADiAACgAAACB3ALB2_hB2-RAACqAADiAABsAAC0B3FTB3EdAAGuAAFKAABEAAB2AADKCAYXB7FTB5OBB3NhAABCB39LB3YjB3RFAAGKB3TNAAG-B3VJAAA8B3XRAAE4AAAIB3ofB3bDAAGQB3dVAAGWB3nFB3gNAACyB3iJAAA8B3mHB3lPAAEOAAEeAABSAAHwB3qJAAA8B32FB3tNAACyB31PB3wHAAEOB30DB3zRAAE4AAIAAACiAAEeB38HB35PAAEOB37RAAE4AAHUAACoB4lfB4ADAAGQB4WjB4DFAAGKB4NNB4GRAAFQB4IJAAA8B4MHB4LPAAGUAAEGAAF6B4VHB4UPB4RRAAFAB4TJAAA8AAAIAAEGAAD8B4YVAAGWB4kFB4jNB4cRAAE0B4eJAAA8B4iHB4hPAAACAACAAABSAACgAAHwB43jB4oFAAGKB4yNB4xPB4sHAAGUB4uJAAA8B4wRAAFQAAF6AAEGB42DB41VAAAKAABaAADkB5NPB5EHB47RAAFAB49JAAA8B5DDB5CFB5BNAAACAACgAAGSAAGmB5MFB5HJAAA8B5LRB5KNAAE0AACgAAF6AACoAAEGB5QdAAGuB6AVB5TfAAGWB5_DB5qjB5XFAAGMB5hNB5aRAAFQB5cJAAAkB5eLAAG-B5ghAABCAAHoB5pPB5oHB5lRAAFMB5nJAAAkAAAIAABcAAEIB5-FB51NB5uRAAE8B5wJAAAkB50HB5zPAAACAAHSAABcB59PB58HB55RAAFMB57JAAAkAABuAABcAAEeAAAyAAAcB7EHB6nPB6ajB6NLB6GJAAG2B6INAAG-B6MDB6LfAAG4AABaAAEcB6ZDB6YfB6RJAAD-B6TRAAEmB6VFAABYB6XNAAB2AAAIAABaAAEcB6mDB6lfB6eLAAG4B6gJAAD-B6iRAAEmB6khAABCAAHoAABaAAEcB61NB6uRB6rLAAE4B6thAABCAAEGB60JB6zDB6yfAAD-AABaAAEcAAHSB7DjB7CFB65JAAHYB7BRB68LAAE4B7AfB6_DAABYAAEcAABaAAHSAAEIAAEeAABcB-HVB8ojB73LB7KNAAG-B7cFB7NDAAGMB7PfAAGWB7bHB7SPAAHGB7UJAAHYB7WRAAE4B7adB7ZBAAAyAAB8AACeAACiB7efAAGWB7uPB7lHB7iRAAE4B7kJAAG2AAAIB7tdB7oRAAE4B7sJB7rBAAEAAABEAAAIAACeB72DB71BB7yJAAAkB70RAAE4AAAIAACWAAEQB75hAABCB8TDB78FAAGMB7-JAAAkB8GRB8BNAAFQB8FHB8EPAAFMAAEGAAD8B8SBB8RHB8QdB8LfAAAcB8PNB8OPAAFKAAEGAAAIAACeAAF6AAIIB8VfAAGWB8nHB8mPB8dRB8aNAAFQB8cFAAEuAADkB8lJB8kdB8hFAAHYB8jNAAHaAADkAACeAAGmAAEGAACiB8qfAAGWB9sHB9PPB86LB8vRAAE4B8xJAAG2B81BB80dAAFiAACeB85FB84NAAACAAIaAAHyB9IDB89RAAFMB8_JAAAkB9BhAABCB9HBB9GFB9FNAAACAACgAAGSAAIIB9OFB9LNAAACB9NhAABCAACgAABYB9rNB9eFB9bLB9URAAE4B9WJAAFWB9adB9ZBAAHMAAB8AACeB9dhAABCAAEGB9qBB9hhAABCB9lJB9kDAAAkAABYB9pRB9oLAAE4AAEGAAHUAAHyAAEeB-GFB-FDB96NB9xRAAE8B9zJAAAkB95BB92LAAAMB94hAABCAAF6AABEB98JAAAkB-ERB-DdB-AhAABCB-CLAAE4AACgAACeAAIAAACiAACoCAXdB_GBB-rjB-MFAAAyB-cNB-PRAAFQB-XHB-SPAAFKB-UhAABCB-WLAAG-AAEGB-bDB-afAAAcAABaAABSB-qfB-fDAAAcB-pPB-oHB-jLAAFiB-lJAAEAB-nRAAE6AAAIAABSAACaAABaB_FfB-uDAAAcB_EFB-3LB-yNAAHMB-2HB-1PAAFiAAEeAABSB_BNB-6RAAHQB_AHB-9PAAACB-_JAAEAAACAAABSB_DhAABCAACgAAHwAABaCAWHB_1jB_oPB_TLB_MJAAG2B_ONAAG-B_QFAAHGB_SRAAE4AAAIB_dJB_WNAAHaB_YFAAHYB_cfB_bDAAD-AAAKAABaB_lRB_gNAAFQB_kfB_jDAAEmAAAKAABaB_nhAABCAAIIB_qhAABCB_0LB_tNAAG-B_zFB_yDB_xfAABYAABaAAAKAACWAAEGCAVFCAKPB__JB_6LAAG2B_-DB_9fAAD-AABaAAAKCAJfCAIDCADLAAG4CAFNAAACCAHRAAEmAAIaAAAKAABaCAUNCARLCAOJAAFWCAQRAAE4AAB8CAThAABCAAEGAAEeAAHyAABEAACeCD4TCChVCBQBCAdDAAAKCAzjCAgFAAGKCAifAAGWCAyhCAxHCAsPCAnRAAFACApJAAA8CArNAAGUAAAICAwNCAvLAACgAAC0AAEQAACiAABICBPhCBCLCA3dAAGuCA5fAAGWCBBFCA8NAAHOCBAHCA_PAAFgAAEeAACiAABYCBEfAAGWCBONCBNFCBIRAAE0CBMHCBLPAAACAAC0AACiAABYAAGoAABICBSdAAGuCCgHCB_PCBkRCBXDAAFMCBhjCBaNAAFQCBghCBdFAAEuCBffAAGWAAAcAABICBjfAAGWAAAcCBqJCBnDAAAkCBpfAAGWAAAcCB-LCB1FCBufAAGWCBwNAAACCB0jCBzDAAGMAAAcAABuCB3fAAGWCB9jCB8NCB7hAACgAABIAAAIAAAyAAIECCfhCCOjCCNLCCENAACgCCMFCCHDAAGMCCJJAAHYCCLRAAFYAAHSAAEIAAC0CCeNCCdFCCWJCCTDAAAkCCVLAAHeAAC0CCcRCCZDAAE8CCbLAAFYAAC0AAHSAAAyAAEeAABIAABcCD3fCDQDCClBAAGQCCndAAGuCDPhCC8jCCrJAAD-CC1RCCuNAAFQCC0HCCxPAAEmCCzFAABYAAEIAABcCC7LCC6PCC5HAAFeAABcAAHSAAIECDGLCDFFCDANAADkCDEHCDDPAAFeAAEeAABcAAAyCDONCDNFCDKRAAEoCDMJAAD-AAIEAAAyAAGoAABICD2hCDpLCDUdAAGuCDoBCDfFCDYNAAHOCDajAAGKCDeHCDdPAAFgAAEeAABSCDnHCDiPAAFgCDmNCDljAACgAAHwAACaAABSAAEcCD1HCD0PCDxBCDuRAAFACDwJAAA8AACkCDzdAAGuAAEcAAC0AABSAABIAABaCHwdCGHBCE4jCD9FAAAyCEZfCEADAAAcCEONCEDRAAFQCELHCEGPAAFKCEKLCEJhAACgAABIAAC0CENVAAGWAABSCEQVAAGWCEYHCEXPCEUJAAEACEWRAAE6AAAIAACaAABSCE3hCEiLCEdNAACgCEfJAAEACEhRAAFYAAAICE2VCEtNCEmRAAFQCEoJAAEACEsHCErPAAFKAAC0AADgCE1HCE0PCExJAAEACEzRAAE6AAAIAAC0AAGCAABaAABICGGhCFhLCFMfCE9JAAEACE_RAAFYCFHFCFCNAADYCFGHCFFPAAFcAAEeAAIACFLPCFKHAAFcAACoAAHUCFYFCFPNAADYCFXPCFSHAAFcCFUJAAEACFWRAAFYAAIAAAEeCFgHCFbPAAFcCFdJAAEACFfRAAFYAAHUAACoCFvfCFkDAAAcCFmVAAGWCFuFCFtPCFsHCFrNAAACAAGoAABSAAC0AAHwCGFVCGENCF7FCF0RAAHQCF2JAAEACF6HCF5PAAACAAC0AADgCF9JAAEACGDHCGCPCGBRAAE6AAIGAAC0AACoAAGoAABaAABICHvhCG8LCGdjCGcHCGNRAAFYCGVJCGQFAAHYCGSPAAHgCGUNAACgAACWCGbPCGYFAAFkCGaNAACgAAAIAAB8AABECG7FCGqfCGnDCGiJAAD-CGkRAAFYCGmNAADkAAIaCGpVAAGWAAAKCG6HCGzNCGuJAAHeCGwRAAFYCGyPAAACAAB8CG5PCG2JAAHgCG4RAAFYAAIaAAEeAABEAAHyCHYVCHPjCHOHCHNPCHGRCHDNAAFQCHFFAAEuAACyCHMJCHJFAAHYCHLNAAHaAACyAAC-AAC0AABECHXFCHWNCHVHCHUPAAACAAC0AABEAAGoAAHyCHuHCHtPCHojCHhNCHeRAAFQCHgJAAHaAAC-CHnFCHkJAAHYCHmRAAEuAAC-AACyCHsFCHrNAAACAAGoAAHyAAC0AABEAABIAACeCVDRCPmJCKXlCH2HAABGCH4PAACCCJENCIbLCH8FAAAICH-jAAFQCIIfCIBhAAFYCIHXCIEDAAD-CIGVAAEiAABSAAICCISBCILhAAFYCIRXCIQDCIPVAACkAABUAABYAAICCIaVCIZDCIWhAAFYCIYXAACkAAICAABYAABUCIdjAAFQCIfFAAAICJDXCIyfCIpdCIkBAAEACIoTCInhAAA6AAFkAABECIxBCIsDAAD-CIwTCIvhAAGYAAFkAADoAAAyCJCVCI7BCI6DCI3TAAAKCI5dAAEAAADoAABYCJBdCJAhCI_TAAA6AABEAAFkAAAyAABUAAC0CKWFCJHjAAHYCJzBCJeDCJTLCJMfAAD-CJOhAAFYCJSVCJRXAACkAABsAADKCJVfAAD-CJdVCJcXCJZTAAAKCJbdAAEAAAF0AAC0AADKCJoLCJhhAAFYCJnXCJmVCJlfAAEiAAB2AABSAABsCJyXCJxfCJsdAAEACJwTCJvhAAGYAACgAAF0AAB2AAC0CKDfCKCdCJ9XCJ4DAAD-CJ8VCJ7TAAAoAABEAABSCKBLCKAhAAFYAABsAAC0AAFKCKVVCKUDCKLLCKIhAAFYCKKXAACkAABsCKTXCKSdCKRTCKQhAAA6AACgAABEAAFKAAC0AAB2AADKAAACCMzHCKaPAADiCLWNCKzLCKehAAFYCKyXCKhjAAFQCKjFAAAICKtVCKmfAAEiCKqBCKpDAACkAABYCKsDAACkAABYCKxfCKwDAAD-AAHwAABaAABICLVXCLUhCK3jAAFQCK5FAAAICLHfCLCBCK9DAAD-CK_TAAGYCLBVAACIAAHwCLGTCLFdAAA6AAAyAAHyCLTVCLOBCLLTAAGYCLNdAAEAAACeCLSdCLRTAAA6AAHyAAAyAABaAAEGAAC0CMGLCMFjCLaFAAHYCLuBCLlfCLeDAAD-CLkVCLhXAAEiCLjhAAFYAABIAACaCLtVCLohAAFYCLsDCLrXAACkAABIAAEQAABaCL6DCL5TCLyfAAD-CL4VCL1hAAFYCL3XAACkAABIAABaAACWCMEVCMDTCMCfCL_XAAEiCMBdAAAoAAEIAAEQAACWAACaAAEeCMyXCMdfCMcjCMLFAAHYCMTBCMODAAD-CMSVCMRhAACIAAEGAACaCMbTCMadCMXVAAAoCMZDAAD-AACaAAEIAACWAAEeCMxVCMwjCMhFAAHYCMpBCMohCMlTAAGYCMndAAEAAACeAAEGCMvTCMudCMthAAA6AAEGAAEIAACWAAEeAABaAAC0COBfCNgFCM3DAAD-CNLBCNKVCNBLCM8jAAHYCM-hAAFYCNAXAAEiAABICNDjAAHYCNFNAAAICNJXCNIhAACIAACgAAGoAABOCNfVCNeTCNTXCNQLAAEiCNSdAAAoAABcCNdhCNWLAAFYCNYNAAAICNcPCNbdAAAoAABcAAC0AABIAABEAABOCN4BCNjDAAD-CN3VCNqLCNnXAAEiCNphAAFYAABICNyXCNthAACICNxjCNwNAAFQAAD8AACoCN2NCN1jAAFQAACoAAF-AABOCOATCN7DAAD-CN_VCN-dAAAoAABcAABOAABECPlVCO2FCObBCOGdAAEACOaTCOPXCOKLAAC-COMhAAGYCOODAAAKAACiCOZhCOSLAAFYCOUNAAAICOYPCOXDAAAKAACiAAC0AABIAACeCO1TCOqhCOfLAAFYCOhjAAHYCOjNAAAICOpPCOodCOnXAAA6AAGoAABcAAEeCO0XCOzDCOujAAHYCOwLAACkCOyNAAAIAACgAACiAABIAABECPOBCPNjCO6NAAFQCPCLCPBDCO-hAAFYCPAXAACkAABIAACiCPMXCPLDCPKhCPHTAAAKCPJdAABwAACeAAD8AACiAAF-AACoCPkTCPjjCPSNAAFQCPcLCPbDCPadCPXhAAFYCPZXAACkAABIAABcAACiCPiXCPhhCPgdAAA6AABcAAD8AAF-AACoAABEAABaCRklCRjHCPqPAACCCQkFCQFDCPuNAACECPwjAACoCQAXCP9VCP4TCP1hAAFwCP3LAAAWAACgCP6hAAFwCP8LAAAWAACgCP_fAACiAADKCQEhCQDLAAFYAAC0AABsCQjVCQINAACECQKjAACoCQifCQXXCQSTCQPhAACICQRLAAEiAACgCQULAAEiCQWhAACIAACgCQdTCQchCQbLAAFYAAC0AABsCQhdCQgBAABcAAA8AAF0AAGyAAAeCRiNCQnjAAFQCRHDCQ4BCQrfAACiCQ3VCQyXCQvTAAAKCQxdAABcAAFuCQ0TAAAKCQ2dAABcAAFuAAH2CRGTCRBXCQ-VCQ9dAAHmAAAyCRAfAACiAAH2CRFhCRELAAFYAAC0AAA2AAA8CRhVCRgfCRVXCRQBCRNTAAFsCRPdAABcAAFuCRUTCRTdAAAoAAAyAAA8CRbBCRYTAAFsCRadAABcAAFuCRfTCRedAAAoAAAyAAA8AABYAAAeAAF4AAAACVCHCTlPCSgDCRpfAAEmCSfVCSMFCR1XCRuhAAEwCRwjAAEuCRyLAAEWCR0NAAACAACgCSBdCR4BAAE6CR6jAAEuCSAhCR9LAAFYCR_NAAACAAGoAABICSLhCSEjAAEuCSKTCSHLAAFYCSJNAAACAAGoAACeAABICSWXCSPhAAEwCSVjCSSNAAFQCSULAAEWAAFEAAFGCSejCSZNAAFQCSdLCSchAAFYAABIAAFOAAFGAABaCTkVCTTFCS6BCSldAAE6CS5TCSwXCSpjAAEuCSrLAAEOCSthAAEyCSvNAAACAACgCSyjAAEuCS4hCS1LAAFYCS3NAAACAAGoAABIAACeCTSfCTHXCS-LAAEiCTGTCTBNAAACCTDhAACICTFjAAEuAACgAAA8CTRhCTKjAAEuCTQTCTNLAAFYCTPNAAACAAGoAAA8AABIAAHuCTjjCTifCTXNAAFQCTdLCTaXAAEiCTchAAFYAABICThXCTghAACIAAFEAAFOAAHuAAFGAAAeCUXNCUOVCUJXCTyLCTrjAAFQCTxFCTufAAEiCTwDAAAMAAHuAAFGCUATCT_hCT6FCT3DAAEqCT5fAACIAAHuCT8fAACICT-jAAFQAAFGAAEGCUIdCUHBCUEFAAHQCUGjAAFQAAFGAAA8AACeCUNLCUMhAAFYAABIAAC0CUWfCUVDCUSFAAEoCUUjAAFQAAFGAAAeAABaCVBFCVAjCU7VCU2XCUpTCUiDCUfhAACSCUhLAAEgAAEGCUofCUlhAACICUnLAAEiAAEGAAHuCUvDCUshAACSCUuLAAEgAAEGCU1fCUyLAAEiCU0hAACIAAEGAAHuCU6LCU5hAAFYAABIAAC0CU_fCU-DAABYAAAeAABaAAEeAADWAAAACbhJCXElCVHHAABGCXDPCWQNCVLFAAH4CVNjAAEeCVthCVYdCVVXCVSTAAA6CVUBAAEAAABECVXLAAEGAAASCVifCVbLAAEGCVhXCVgTCVfBAAGYAAAyAADoAAASCVsTCVrBCVqDCVnLAAEGCVpXAAGYAAASAABYAAAyAADoCWPXCV-dCV3fCVyDAAD-CV2VCV1LAAFmAACmAABSCV9VCV8LCV7DAAH6AABYAACmAABUCWOTCWHfCWCDAAD-CWGLCWFVAAFmAABSAACmCWNVCWMDCWLBAAAKAAAyAABYAABUAADoAAICCXCFCWTjAAHYCW9XCWodCWffCWYBAAEACWeTCWbLAAIKCWdhAAA6AACgAABECWhBAAEACWnTCWkLAAIKCWmhAAA6AACgAABECW0fCWzTCWsDAAD-CWyVCWvhAACICWxLAAFmAACgAABSAACYCW8TCW7BCW6VCW5DAAAKAAH8AABkAAIcAACYCXBhCXALAAEGAAASAACGAAAiAAAECbgPCZbHCYULCXjNCXKhAAHgCXiXCXNjAAHaCXPFAAACCXdVCXWdCXTBAAEACXVTAAECAAHyCXcBCXZDAAEWCXbTAAEOAACeAAAyCXhfCXgDAAD-AAHwAABaAABICYTjCXmFAAHYCX8BCXxDCXqfAAD-CXwVCXtTAAAKCXvdAAEAAACeAABaCX7VCX0dAAEACX2hAAHgCX6TCX5XAAEOAABIAACeAAEKCYIDCYHTCYAfAAD-CYGVCYDXAAEWCYFhAAHgAABIAABaAAESCYSVCYRTCYQdCYNXAAECCYPfAAAoAAEUAAEMAAESAAEKAACsCY6NCY5XCY4hCYZjAAHaCYpfCYidCYdBAAEACYfTAAA6CYhFAAACAAHyCYoTCYlBAAGYCYnFAAACAAAyAACeCY3VCYwBCYtTAAGYCYvdAAEAAACeCYyFAAACCY2dCY1TAAA6AAHyAAAyAABaAACqAAASCZaXCZZhCZQVCZHTCZABAAGYCZCdAAA6CZGFCZFjAAHYAACsAAEMCZPjCZKFAAHYCZOBCZNdAAEAAACeAAESAACsCZYfCZTDAAD-CZXFCZWjAAHYAACsAAEKAABaAACqAAASCazFCaGfCZ3BCZgDAAD-CZ2VCZjjAAHYCZvXCZmhAACICZodAAEACZuLCZtNCZsTAACyAACeAACsAACqCZ1LCZ0NCZzhAAHeAABIAACsAAASAABOCaFTCZ6DAAD-CaEVCZ_XCZ-dAAAoAABcCaDLCaCdAAAoAABcAAASAABOAABECayVCadBCaKjAAHYCacNCaTLCaSDCaPhAAHeCaRXAAAMAABIAACiCabXCaWdAAEACaaTCaZDAAAKAACiAACeAAASAACsCaxTCagjAAHYCawNCarXCaqDCalLAAAMCapdCaohAAA6AACqAABcAACiCavLCauhAAHeAABIAAASAACsAABEAABaCbfNCbaVCbVTCbOXCbBdCa6fAAAoCa8hAAA6CbAjCa_LAAFyAACqAACoCbNBCbEhAAGYCbGDAAAKCbMjCbLLCbKfAADIAACiAACqAACoAABcCbULCbThCbSjAACgAACoAABIAAASCbZdCbYBAAEAAABEAACeCbefCbdDAAD-AABOAABaAAAiAAAEChDPChCHCd7LCcmNCcLlCboFAAACCbqjAAEeCb8DCbthAAEGCb7XCb2TCbxVAAEWCbzdAAIKCb1BAAEOAAAyCb4fAACiCb6VAAEWAAH2AAA2CcKVCcJfCcEBCcBTAAFsCcDdAABcAAFuCcGXAAFmCcIhAAEGAAA2AABYAAAeCcdVCcWXCcPDAAEWCcVfCcSjAADICcUFAAACAAFGAAHuCcchCcZFAAACCcbjAACgAAFGAABICclDCckfCchjAAB2CcjFAAACAAFGAABaAAAeCdilCdDDCcqhAAEGCc-XCc1TCcudAAIKCcwBAAEOCc0FCczjAACoAABuAAAICc9BCc4fAACiCc6dAABcCc8VAAEWAAAoAAA8CdCjCdBFAACoAAAIAACGCdhVCdUBCdHhAAEGCdPXCdKfAAFmCdOjCdNFAACoAAAIAACOCdTjCdSFAACoAAAIAACGCdgTCdZjCdYFAACoAAAICdfdCdcXAAIKCdehAAEGAACGAABuAAA8AAAeCd6jCd5FCd0VCdnhAAFkCdzXCduTCdrfAAHWCdtDAAEWAAHuCdwfAAHWCdyDAAEWAAHuAABICd4DCd3fAABYAABaAAAeAAAIAACsChBXCf6lCe3NCeSDCeBjAAEeCeDFAAACCeRhCeKBCeHTAABWCeJdAABcAAFuCeQTCeNVAAFwCePdAAA6AAAyAAA8AAGSCe2VCejBCeWdAABcCecTCeZhAABWCebfAAFsAAGmCeihCefFAAACCehfAACIAADcAAFoCethCemfAACICeoFAAACCesdCerTAAA6AAA8AAAcCe1dCewFAAACCe0fCezTAAAoAAA8AAGmAAHoAAAeCfdDCfOhCfDBCe8TAABWCe-dAABcCfCjCfBFAACoAAAIAACYCfNFCfGjAACoCfMTCfJVAAFwCfLdAAA6AABuAAA8AAAICfWdCfRBAABcCfVFCfUjAACoAACgAAAICfcTCfbjCfaFAACoAAAIAACgAAFoCf5VCfuhCfnTCfifAACICfkBAABWCfmdAAA6AAAcCftBCfqdAABcCfsfAACIAADcAAA8Cf4FCfzdCfyjAACoAACgCf3TCf2jAACoAACgAAFoAAAIAAAeChAhCglVCgSTCgJjCgGDCgBBAAAKCgDFAACSCgFNAAIUAAAICgIfAACIAAHuCgLfAACICgRDCgQFCgPNAAACAACsAAFGAAHuCgcNCgVFAAACCgbjCgYDAAIUCgafAACIAAHuAAFGCgkjCgjFCggDAACSCgifAACIAAHuAAAIAACsCg_DCg-fCgzjCguBCgrFAABYCgtNAAB2AAAICgwFAABYCgyNAAB2AAAICg5TCg4FCg3NAAACAACsAAFGCg9FCg8NAAACAACsAAFGAABaAAAeAACqAAASAAAAAAAEDCcRC35JCpebCjHlCikHChLPAABMChbNChOFAAAIChQjAACsChWDChTfAACiChVVAAAkAAC2ChaVChZfAAFqAABYAAC4ChhLChehAACqChgXAAE4AABiCiNVChkDAAAkCh4TChnBAAA8Ch3hChqfAAFqChyFChtjAACoChxXChwdAAA6AAAcAAC0Ch2dCh1XAAA6AAC0AAAcAAGwCiEjCh7FAACoCiDXCh-fAAFqCiCdCiBBAABcAACWAAGeAAC0CiMdCiLhCiIfAAFqCiKBAABcAAGcAACgAAF0CijfCiQDAACiCiiFCiTjAACoCihhCicTCiXBAAA8CibXCiadAAA6AAEaAAC0CigdCifBAABcAAAKAAF0AACgAACaAAC2Ci8FCinNAAAICipPAABMCirjAAFGCi3fCiyhCivDAAHuCixVAAFqAABSCi2XCi1LAAE4AACgAABiCi7VCi6DAAAkAAB2AAC2CjGjCi_NAACsCjDLCjCPAABMAAACCjFPAABMAAACAAGICmXXCk8VCjLLAAE4CkPhCjqTCjPDAAAkCjbjCjSBAAA8CjUdAAA6CjaHCjXNAAHcCjZfAACIAAAcAABcCjlHCjePAADiCjgfAACICjkFCjjNAAAIAAEeAABYCjpFCjofAACIAACiAACoCj8jCjtDAAAkCj7dCjwNAAHcCjyFAAA2Cj4HCj1PAADiCj3fAACIAAEQCj6fAACIAACiAACeCkOdCj_DAAAkCkJFCkCNAAAICkIPCkFHAADiCkHfAACIAACiAAEeCkNHCkMfAACIAABYAACoAACeCk7PCkSHAADiCkqFCkfTCkWBAAA8CkedCkZDAAAkCkbNAAAICkdfAAAoAACiAABcCkpdCkiNAAAICkkDAAAkCkoBCknjAAAyAACgAABEAACeCk6jCk5NCk0dCkvDAAAkCkxTAACYCkzBAABuAABECk4BCk3TAAA8AACeAABcAAD8AACoAAEGClmTCk_LAAE4CllfClQhClDDAAG0ClJjClGBAAA8ClIdAAA6AAEcClPFClMBAAA8ClOdAAA6AAEcAAC4ClkPClTHAADiClbFClWBAAA8CladClZDAADcAABSAABcCljjCliNClfBAAA8ClhdAACYAABcAAD8AACoAAEGAABaCmWdCmVfCl6DClrhAAG0CltLAAE4Cl5PClwHAADiCl0FClzBAAAcAABECl4jCl3NAACOAAD8AACoAAEGCmIFCl9LAAE4CmHHCmAPAADiCmGhCmDjAAA2CmFNAAAIAAEeAAEGAABSCmUjCmTHCmMPAADiCmSNCmPLAAE4CmRhAAHcAAEGAACaAABSAAC4AABaAACeCpdhCn8TCnJVCmcBAAA8CmydCmfDAAAkCmhLAAHCCmpNCmkfAAAoCmmFAAAICmojAACYAABYCmxPCmsHAADiCmwFCmvfAAAoAACiAAGCAAC0CnIHCm1PAADiCm_NCm4DAAAkCm6FAAAICm-jCm9LAACgAAC0AAAyCnHjCnCDAAAkCnGFCnFLAAGSAAC0AAEIAAEeAABcCn7fCngDCnNLAAGmCnXNCnQBAAA8CnSdAADcCnWHCnVPAADiAAC0AABcCnfPCnaHAADiCncBAAA8CnedAADcAABcAAC0CnuFCnjBAAA8CntdCnmLAAHCCnoNAAAICnsPCnrHAADiAABSAAC0AAEcCn6jCn5HCnyBAAA8Cn2NCn1dAACYAAEcCn4PAADiAACaAABSAAC4AABaCpcdCozVCoYNCoBFAAAICoNjCoEBAABuCoGDAAAkCoMHCoJLAACgCoLPAADiAAC0AABECoXHCoQPAADiCoWBCoTDAAAkCoVLAAHoAAC0AAHyAACoCokHCobPAADiCojLCoeBAAHoCoiFCohjAAGSAAEeAACWAAC0CosFCorBCoojAAAyCoqLAAHoAAGoAABECoyjCoxBCowLAAHoAAGCAABEAACoCpbfCpGDCo3LAAGmCo_jCo6BAAAcCo8NAACOCo-FAABYAACyCpDFCpCNAAAIAAGoCpFBAAAcAAHyCpSFCpRBCpKLAAHoCpMNAAAICpQPCpPHAADiAABSAAC0AAAKCpajCpZBCpWLAAHoCpYNAABuAAAMAAAKAAC4AABaAACeAABICy0VCvLXCskTCqlLCpkBAAC-CqOdCpnDAACkCp5jCpqFAAD2CpsNAAFyCpufAAAoCp0lCpxHAAHiCpzPAAIKAAACCp4HCp3PAADiAAEQAACiCp7fAAAoCqFHCp-lAAHiCqEFCqBNAAAICqDPAADiAAEeAABYCqNFCqMlCqJPAAIKCqLNAAAIAAB2AACiAABYCqkHCqRDAACkCqjfCqUlAAF8CqcFCqXjAADCCqZNAAAICqbPAADiAAEeCqijCqfNAADICqhPAADiAAEIAAAyAAAcAAHKCrxhCrWBCq9jCqqNAAB6CqsDAAAKCquFAACQCq2HCqxlAABWCqzfAACICq1PAADiAAEQCq4fAACICq8PCq7lAAH0AACiAAACCq_DAAAKCrLHCrClAABWCrEfAACICrKFCrHNAAAICrJPAADiAAEeAABYCrVFCrOfAACICrUlCrRPAAH0CrTNAAAIAAB2AACiAAGICrYdAAA6CrwHCrtDCrkjCrdNAAB-CrfFAACSCrhlAAFwCrjPAADiAAEICrsFCrnNAAAICrplAAFwCrrPAADiAAEeAAAyCrvfAACIAAAcAAHKCsjPCr0HAADiCsMFCsJjCsABCr5dAAAyCr7fAAA4Cr9lAAHUCr_DAAAKAACiCsIdCsDDAAC8CsFlAAHUCsHfAAAoAACiAAHKCsLNAAAIAACgCsiNCshjCsYBCsRdAABuCsTDAAAKCsVfAADMCsXlAAEeAACiCsgdCsbDAADUCsdfAAAoCsflAAEeAACiAAHKAAGIAAGAAAGwCvKdCuXBCtYLCspfAADACsrhAAHoCtBjCsuNAABuCs4HCsxPAADiCszFAAAyCs1DAACkCs3lAABcAAEQCs6FAAAyCs8DAACkCtAPCs_lAAHSAACiAAACCtNHCtEPAADiCtGDAACkCtMFCtJNAAAICtLlAABcAAEeAABYCtXFCtQDAACkCtSNAAAICtWPCtVlAAHSAACiAAB2AAGICuGhCtbDAABwCtvjCteNAABuCtgFAAAyCtoHCtjPAADiCtlfAACICtnlAABcAAEQCtuPCtrfAACICttlAAHSAACiAAACCt7HCtyPAADiCt0fAACICt6FCt3NAAAICt5lAABcAAEeAABYCuFFCt-NAAAICuAfAACICuEPCuDlAAHSAACiAAB2AAGICuWPCuPNCuKjAABuCuMFAAAICuOHAADiAAGICuRHAADiCuVFCuUjAAAyAACgAAGAAAGwCvJHCu2FCunLCucDAACkCumfCufjAADCCuhlAAF8CujNAAAICulPAADiAAEeAAGQCupPAADiCu1hCuyDCutjAACSCuvlAAFwCuxNAAAIAAEeCu0fAACIAAGQAAGwCu4PAADiCvINCvHjCvALCu9fAADICu_DAACkAAGQCvGhCvDDAAB-CvFfAACIAAGQAAGwAAGKAACWAABEAAGsCyzhCxkLCwTdCvQBAAHoCv-TCvTDAAHkCvnFCvWjAAGSCveHCvZNAAAICvbPAADiCvdlAAF6AAEeCvgfAAAoCviNAAAICvmPCvllAAEGAACiAAB2CvzHCvqlAAF6CvsfAAAoCvuPAADiCvyNCvxjAACgAABYAAEQCv9jCv2NAACgCv8PCv5fAAAoCv7lAAEGAACiAAACAAGICwSHCwJFCwCjAAGSCwENAAAICwGPAADiCwIlAAF6AAEeCwLlAAF6CwRjCwONAACgCwQPAADiAACWAAGKAABECxjTCxIHCwrfCwYBAAIMCwiFCwbjAAGSCwdNAAAICwfPAADiCwhlAAF6AAEeCwklAAF6CwmPAADiCwqNCwpjAACgAAAyAAEICw1FCwujAAGSCwwNAAAICwyPAADiCw0lAAF6AAEeCw3lAAF6CxBBCw6DAAAKCw8PAADiCxANCw_jAACgAABYAAEQCxHjCxENAACgCxGPAADiAAEIAAAyCxiBCxLfAAIMCxXFCxOjAAGSCxQDAAAKCxSNAAAICxWPCxVlAAEGAACiAAB2CxhjCxaNAACgCxcDAAAKCxgPCxflAAEGAACiAAACAAGIAAHKAAGsCyaTCyZPCyANCxpHAADiCx9jCx0BCxtdAABuCxvfAADMCxxlAAEeCxzDAAAKAACiCx8dCx3DAADUCx5lAAEeCx7fAAAoAACiAAHKCx_FAAAIAAGICyCHAADiCyYFCyXjCyOBCyHdAAAyCyJDAAAKCyLfAAA4CyNlAAHUAACiCyWdCyRDAAC8CyTfAAAoCyVlAAHUAACiAAHKAAG-AAGCAAC0CyydCytBCysPCylNCygjAABuCyiFAAAICykHAADiAAGICynHAADiCyrFCyqjAAAyAAG-AAGCAAC0CyxHCywPAADiAAC0AABEAAGsAABCC34fC1tDC0UhCy5LAAGmCzjdCy8BAAAcCzQHCy_PAADiCzBlAACiCzPXCzIFCzFNAAAICzHjAABYAAEeCzKTAAA6CzONCzNjAACOAAGKAACWAAC0CzaFCzTNAAAICzZTCzWXAAA6CzYjAABYAAG-AABECziTCzdXAAA6CzhNCzgjAACOAAGIAAGCAABEC0TTC0AHCzzjCzoNAACOCzqlAACiCzsPAADiCzyXCzvBAACUCzxFAABYAAEIAAC0Cz1PAADiCz_XCz4BAACUCz-FCz7NAAAICz9lAACiAAEeAAAyAAC0C0KFC0JBC0EXAACUC0GNAAAIC0IjAABYAAG-AAHKC0SBC0NXAACUC0RNC0QjAACOAAGIAAGCAAHKAAGsC1sXC0_dC0YBAAAcC0sHC0bPAADiC0rLC0eTAAD4C0mFC0hjAABYC0jNAAAIC0llAACiAAEeC0qNC0pjAACOAAGKAACWAAGwC02FC01TC0wLAAD4C0yNAAAIC00jAABYAACgAABEC0-TC05LAAD4C09NC08jAACOAAGIAAGAAABEC1rTC1YHC1DPAADiC1XLC1OjC1HNAACOC1JFAABYC1LBAAC-C1NlAACiAAEIC1QBAAC-C1WFC1TNAAAIC1VlAACiAAEeAAAyAAGwC1iFC1hBC1cLAAC-C1eNAAAIC1gjAABYAACgAAHKC1qBC1lLAAC-C1pNC1ojAACOAAGIAAGAAAHKAAGsAABCC33HC3IFC1xPAADiC2lhC2KdC19LC12BAAHoC14jAAGSC16lAAF6C18NAAAIAAEeC2JXC2GBC2BjAAAyC2DlAABcC2FNAAAIAAEeC2ITAAA6AAAKAAC0C2kTC2TLC2OlAAF6C2QNAAAIC2SjAAGSAAEeC2jXC2cBC2XjAACQC2ZNAAAIC2blAABWAAEeC2eNAAAIC2ijC2hlAACoAAEcAAEaAAC0AAGsC3HXC26dC25LC2wBC2rjAAAyC2tNAAAIC2vlAABcAAEeC24TC2zjAAD2C21NAAAIC23lAAHiAAEeAAAKAAGwC3GTC3FLC2-BAAC-C3ANAAAIC3EjC3DlAACoAAEcAAEaAAGwAAGsAABCC32jC3LPAADiC31NC3ihC3XdC3QLAACgC3SBAABuC3WXC3VTAAA6AAAKAAC0C3hTC3aLAACgC3gXC3dBAAB6C3flAAIAAAEcAAC0AAGsC30XC3rdC3qLC3nBAABuC3pTAAFyAAAKAAGwC3zTC3yLC3vBAAC-C3xlAAIAAAEcAAGwAAGsAABCAACaAAC4AABSAAC2C6TbC6SHC4JlC3-PAABMC4EVC4BfAAFqC4DDAABOAAD-C4IfC4HDAACiAAA-AAC2C5vVC5MTC4VPC4OBAAFAC4UdC4RDAAFMC4TfAAAoAAD-AAEAC5HhC4uNC4jjC4adAACYC4cfAABkC4iBC4fXAAHcC4hDAAAKAAD-AAEAC4tFC4mBAAE0C4sdC4pLAAHCC4rXAAA6AAC0AAEAAAHYC5GFC43XC4ydAAA6C42BC41jAACQAAEeAAEAC5FjC4-dC47DAAC8C49fAAAoAAD-C5EBC5BDAAAKC5DfAAA4AAD-AAEAAAEeAAH4C5LLC5KXAAE4AABIAAEGC5udC5tBC5UPC5RDAAFMC5TfAAFUAAD-C5ohC5jNC5cjC5ZDAAFIC5bfAABkAAD-C5iFC5fDAAE8C5hfAAE-AAD-AAHYC5nFC5mjAAAyAAEeAAH4C5sLC5rXAAE4AABIAAEGAAG6AACeC6RfC6QDC6LTC54PC51BAAFAC53dAAHAAAEAC6GhC5_BC58LAAGOC5-XAACUAAC0C6FdC6CLAAHCC6EXAAA6AAC0AAEAC6KLC6JXAAE4AABIAAEGC6PdC6OBAAAcAAG6AACeAAA-AABaAAAODCbHC_cVC9bTC74XC7FDC6aBAAAKC7EdC6vFC6mLC6fPAAEWC6hNAAAMC6jjAAC8C6llAAHmAAEeC6ohAAA6C6qjAAC8C6uPC6tNAAACAACgAAGwC6xlAAHmC67PC66jC61LAAEWC63NAAIWC65hAAA6AAFEAAFGC7DNC7CjC6_LAAFyC7BhAAA6AAEGAAFGAADWAAEAC73fC7eFC7bBC7SLC7LPAAEOC7NNAACyC7PjAAA4C7RlAAFsAAEeC7UhAACIC7WjAAA4C7aPC7ZNAAACAACgAAGwC7ddAAAoAAEAC7gdAAAoC72BC7jlAAFsC7tPC7sjC7nLAAEOC7pNAAFSC7rhAACIAAFEAAFGC71NC70jC7xLAADIC7zhAACIAAEGAAFGAADWAAEAAAD-C9ahC81FC8UDC8RdC8ILC7_BAAAKC8BNAAHsC8DPAAISC8FjAAC8C8HlAAHmAAEeC8KjAAC8C8MlAAHmC8QNC8PPAAACAAC0AAGoC8TBAAAKAAEAC80fC8pBC8gLC8ZNAAIQC8bPAAFaC8djAAA4C8flAAFsAAEeC8ijAAA4C8klAAFsC8oNC8nPAAACAAC0AAGoC8tLC8sdAAAoAAEAC8zPC8wNAAACC8ydAAAoAAEAAAC0AAD-C9JNC9IjC9FPC8-DC87dAAIWC89BAAAKAAEAC9EfC9BBAAFSC9DdAAAoAAEAAAD-C9HLAACgAAC0AAHYC9ZLC9YPC9RDC9OdAAISC9QBAAAKAAEAC9XfC9UBAAFaC9WdAAAoAAEAAAD-AAF4AAFOAABCC_bdC_aBC-xXC-KFC91DC9ihAABwC9uLC9lfAAAcC9nNAAAMC9pjAAAyC9rPAAEWC9tlAABcAAEeC9wjAAAyC90PC9zNAAACAACgAAGwC-JfC-ALC95NAACwC97PAAEYC99jAAAyC9_lAABcAAEeC-CjAAAyC-EhAACIC-IPC-HNAAACAACgAAGwAAD-C-MlAABcC-gPC-fjC-WDC-RLAAEWC-TNAAFKC-VhAABwAAFEC-efC-ZLAAEYC-bNAAFKC-dhAACIAAFEAAD-AAFGC-wNC-vjC-oDC-lLAAHqC-nhAABwAAEGC-ufC-rLAADIC-thAACIAAEGAAD-AAFGAADWC_ZhC_GFC-9LC-2NAADYC-4lAABcC-6PAAFcC-8jAAAyAAEeC-_lAABcC_FPC_CjAAAyC_ENAAACAAGoAAC0C_QLC_JPAAFcC_LlAABcC_PNC_OjAACgAAFGAADWC_YNC_TlAABcC_XjC_WPAAFKAAC0AAFGAAFOAABCAAA8AAGsDCafDCZDDA-FDAPdC_iBAAAcC_6hC_vLC_mPAAFeC_uTC_pNAADkC_rjAABYC_tlAACiAAEeAAA8C_5TC_yjAABYC_0XAAA6C_4NC_3PAAACAAC0AAG-AAA8DAOXDANTDAEPC__NAAACDABLAAEEDADjAABYAACgDAMLDAHjAABYDAJNAAGiDALlAACiAAEeAAGwAAA8AABCDA9TDAohDATjAABYDAVlAACiDAfNDAYLAADkDAaPAAACDAeXDAdBAACUAAEAAAC0DAnPDAiLAAFeDAmXDAlBAACUAAEAAAGoAAEeDA8XDArjAABYDAzPDAuNAAACDAyBDAxLAAEOAACgAAEADA7LDA6BDA3NAACyDA5lAACiAAEeAAEAAAGwAABCAAGsDBwBDBBlAACiDBXPDBWjDBFdAAAcDBVTDBOXDBJLAAEODBLNAAB2DBNhAACUAAFEDBUhDBRLAAFeDBTNAAB2AAFOAABCAACeAAFGDBvNDBkhDBbdAAAcDBjTDBijDBfLAACgDBhXAACUAAC0AAFGAACeDBuXDBndAAAcDBtTDBsLDBrjAAGkAAFGAAEGAACeAABCAADWDCYTDCJXDCIdDB9PDB2LAAEEDB8jDB5NAAB2DB7hAAA6AAHeAAHYDB_lAACiDCHNDCGjDCDLAAFyDCFhAAA6AAEGAAFGAADWAAEADCXhDCSNDCRjDCOPAAB2DCQLAACgAAC0AAHYDCWLDCVPAAFeAAF4AAFOAABCAAA8AAAeAAC2AAAADSOPDKpHDHKLDE7NDC0lDCjFAAACDCljAAEeDCvVDCsXDCpfAAFmDCrDAAEWAABYDCuhAAEGAABiDCzDDCyfAACiAAC2AAC4DEGVDDjXDDKTDC5DAAEWDC7BAAEODDBjDC-fAADIDDAdAAFyAAAcDDDFAAACDDJJDDIdDDHfAAAoAABYAAAyAAHYDDidDDVBDDODAAEWDDQFAAACDDSjAAFKDDUfAAEYAABYDDXFAAACDDhjDDaDAAEWDDgJDDdbAAG2DDffAADIAAGQAAG6AAHyAACeDEFhDDydDDnBAAFcDDpFAAACDDrjAACgDDxTDDuDAAISDDwfAAAoAABYAAHyDEETDD_BDD2fAAFaDD4DAAAKDD6FAAACDD-JDD9jAACgAABYAAD-DEBFAAACDEDjAACgAAAyAACeAABIDE6fDEfDDEKhAAFeDEeXDEVTDEOdAAEEDEQBAAEODESFAAACDEUjAAB2AAAyDEddDEYjAAB2DEaFAAACDEcBAAAcAAHyAACeAABIDEhFAAACDE5jDEudDElhAACgDEtXDEsJDEpBAAFKDErTAAFyAAAKAAA-AABIDE4TDE3JDE0XDEzBAAEOAAEcDE2hAACgAABIAAA-AACeAAC4AABaDGTVDFyTDFdXDFIlDFBfAAFmDFDDAAEWDFFBAAEODFHdAAIKAAAcDFKDAAEWDFUfDFNBAAEODFPdAAAoDFTFDFSjAAHWAAFQAAHQDFcFDFbjDFYBAAEODFadAAHIAAAcAAFQAAEoDFxhDFglAAEGDFwjDFjFAAFkDFpDDFmBAAAKDFodAAISAAHQDFvfDFsBAAFaDFudAAAoAAHQAAEoAAFQAABiDGSdDGBBDF2hAAFcDGAXDF5fAAEYDF7DAAEWDF_FDF-jAAAyAAFQAAEoAABiDGRFDGQjDGFhAAFkDGPXDGIfAAHWDGOJDGLbAAG2DGNDAAEWAAGQAAG6AABiAAFQAAAmAAGsDHJfDGsDDGjTDGYhAAFeDGiXDGbdAAEEDGdBAAEODGhFDGgjAABYAAFQAAHQAABiDGrdDGmBAAAcDGqFDGpjAABYAAFQAAAmAAGsDHIFDHHjDGwlAACoDG8dDGzhAAFkDG7XDG6JDG3BAAAyDG5TAAHIAAAKAAA-AABIDHGTDHFJDHCXDHBBAAEOAAEcDHEhAAFkAABIAAA-AACeAAFQAACuAAC2DKoXDJJNDJIhDIZVDH2TDHblDHSBAABWDHUDAAFwDHWfAACIDHYjAAEeDHaFAAACAABYDHnjDHeDAAIUDHgBAAGaDHifAACIDHmJDHldAAA6AAAcAAD-DHpfAACIDHzDDHsBAAAKDHuFAAACDHyJDHxdAAA6AAAyAAHYDH1FAAACAABYDIClDH5DAAFwDH7jAAEeDIBdDH-FAAACDIAfAACIAABYAAGsDIYdDIPjDIGDAAIUDIIBAAFKDIOJDILbAAA0DINfAACIAAGQAAG6DIRFAAACDIXBDIUDAABwDIWfAACIAABYAAHyAACeDJHfDIyDDIdlAACiDIpTDIgjAAB2DIiBAACUDIkFAAACDIoJDIndAAA6AAAyAAHYDIxdDIsjAAB2DIuBAAAcDIwFAAACAAHyAACeDI0FAAACDJGjDI_TDI4BAAGaDI-JDI7dAAA6DI9lAAEeAAEcAAA-DJFJDJEdDJDBAAFKAAAKAAGsAAA-AAC4AAC2AAFYDJ9VDJ8hDJjTDJYDDJPlAAFwDJRBAAAKDJTdAAA6DJXFDJWjAACSAAFQAAHQDJafAACIDJiFDJhjDJeBAACQDJgdAAA6AAAcAAFQAAEoDJ7dDJuBDJnDAABwDJpfAACIDJtFDJsjAAAyAAFQAAEoDJ6FDJ5jDJyDAACSDJ4JDJ1bAAA2DJ3fAACIAAGQAAG6AAFQAAAmAAGsAAFYDKnfDKUFDKTjDKCDAABYDKSJDKNTDKMhDKHBAACQDKJlAACoDKLdAAA6AAEcAAFYDKRdDKQBAAAyAAAKAAGsAAA-AAFQDKmDDKdBDKchDKZTAACUDKbdAAAcAAGsAAFYDKlTDKkJDKjdDKihAAA6AAFYAAHQAAAIAAAmAACuAAC2AAAUDSNJDN6bDLhlDKyFDKvNAADWDKxjAAFGAAFQDLgjDK1NAAEeDLLLDLGVDK5fAAFqDK9BDK8DAAAkAAEoDLFdDLETDLBXAAHEDLDhAAC6AABiAAAmAAHKDLKDDLJfAAHuAAC2AABSDLbVDLahDLZXDLQfAACIDLUBDLTDAAAkAAEoDLYdDLXTAAA6AAAmAAHKAAAUAAFYDLffDLeDAAHuAABSAAC2AAGIDNNVDMYTDMBXDL0FDLnBAAA8DLzdDLqDAAAkDLshAAA6DLyLDLvNAAFWDLxfAAAoAACiAAFYAABcDL2BAAA8DMAdDL5fAAAoDL_jDL-NDL9DAAAkAACiAACEAACoAABcDMXhDMEBAAA8DMWdDMHDAAAkDMPFDMOLDMLNAADeDMNfAAAoAACiAAAUDMVjDMUNDMTLAACgAAAUAACEAACoAABcAABIDNMdDM3XDMqFDMdDAAAkDMpBDMgjAAAyDMoNDMjLAAFWDMnfDMmhAACIAAFYAACiAAFQAABEDM2jDM1NDMuDAAAkDM0fDMxLAADIDMzhAACIAAFYAACiAACEAACoDNLhDNEFDNDBDM8DAAAkDNCLDM_NAADYDNBjAAAyAAFQAAAUAABEDNKjDNJNDNILAACgAAAUAACEAACoAABIAACeDN5fDN4DDNzdDNiFDNXXDNUTAADcDNWBAAAcAABEDNhhDNaBAAAcDNgLDNdNAADkDNfTAADcAABEAAAUAABIDNqXDNlTAADcDNpjDNoBAAAcAABEAACoDNyhDNxjDNuBAAAcDNwTAADcAABEAACoAABIDN3BDN2TAAA8AACeAABcAABSAABaDQ2NDQDXDPaVDOxTDOaLDONdDOCjAAFyDOMFDOFfAAAoDOHBAACyDOJDAAAMDOLlAAIKAACiAAGIDOZBDOQFAACyDOYjDOTfAADIDOVlAAEeDOXDAAAKAACiAAGIAAHKDOwhDOddAAA6DOvBDOmFDOhDAAAKDOjfAACIDOllAAIYAACiDOujDOpDAAAKDOrfAACIDOtlAAEeAACiAAGIAAHKAAFYDPZdDPYBDPFFDO8LDO3fAACwDO5DAAAMDO7lAAEIAACiDPEhDO_DAABwDPBlAAEIDPDfAACIAACiAAFYDPXjDPOLDPJfAADIDPLDAAHqDPNlAAEeAACiDPWhDPRDAABwDPTfAACIDPVlAAEeAACiAAFYAAGIAABEAAGsDQCfDP7TDP6DDPrFDPkBDPhLAACyDPjhAACUAAFYDPqdDPnLAAGiDPphAAA6AAFYAAHKDP5jDPyLDPvdAAFyDPxBAAGkAAHKDP4hDP1BAACUDP3dAAA6AAHKAAFYAAGIAABSDQBdDQADDP_BAAAcAABEAABSAAGsAAC2DQ1hDQ0LDQHlAAEGDQjVDQaTDQXFDQQBDQNfAAIQDQPDAAAKAACiDQWdDQTDAAHsDQVfAAAoAACiAABcDQZjAACgAACoDQidDQhBDQeFAADYDQgjAACgAACoAABEAACeDQzfDQyDDQrdDQoFAADkDQqjAACgAACoDQxTDQuFAADkDQwjAACgAACoAACeAABOAABaAAASAABCDSMFDSLjDRkXDRZTDRUVDRHBDQ-hAACQDRAfAAA4DRGLDRDDAAAKDRFlAAIOAACiAAFYDRTdDRKhAAA6DRSLDRNfAAAoDRPDAAC8DRRlAAIKAACiAAFYAAHKDRYfDRXDAABYAABSAAC2DRjdDReVDRdBAAAyAABEDRifDRhBAAAyAABEAAC2AAGsDSKhDSJLDR4dDRzVDRqBAAAyDRyTDRtDAAC8DRvfAAAoDRxlAAEGAACiAABEDR3fDR2DAABYAABSAAC2DSITDSDVDSCBDR9DAAAKDR_fAAA4DSBlAAEGAACiAAHKDSHfDSGDAABYAABSAAC2AAGsAAASAABCAAFQAAAiAAAOAAAG"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model00333
