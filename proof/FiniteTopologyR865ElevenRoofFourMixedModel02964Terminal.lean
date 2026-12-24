module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel02964MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [896, 1408, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 328, 336, 513, 516, 552, 560, 584, 592, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 272, 528, 544, 1040, 1056], [129], [130], [132], [257], [258], [516], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12312, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨3232, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3372, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨5408, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨270360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17696, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨270889, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨288288, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨3465, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨16009, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270922, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨3077, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨5129, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨17417, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨16937, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨1049129, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9760, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12692, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14356, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081368, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33809, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145752, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨6470, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196771, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨399360, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1185792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1114432, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨594240, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨661504, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨595974, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨333830, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨18964, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨6528, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨9233, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24600, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206866, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114122, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨231442, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199683, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2113560, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589842, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207395, ⟨[(0,7), (1,7), (0,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨916, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162706, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215050, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327690, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3993600, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196614, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨804884, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10260, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34836, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917524, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18444, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨272396, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨821260, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393228, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨289317, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨10789, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨792, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659840, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨852081, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180032, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨327785, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12626, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1083404, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨3155980, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨196709, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨850, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114642, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335890, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨209298, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179660, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655380, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228244, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593930, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨197002, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨660, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨803857, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨852180, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨203072, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3174, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨12593, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10822, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨17937, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10880, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨288389, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9861, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨332803, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨327884, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨594947, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1114316, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨590036, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162900, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5443, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨327971, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨594211, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨9396, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49176, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33972, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17580, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨215570, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨203043, ⟨[(0,7), (1,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨5226, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨1049112, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5688, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202762, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨17797, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨16920, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328070, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199776, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨332896, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨202857, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114502, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨594310, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2231313, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1182729, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨658449, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396297, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2162801, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231537, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215145, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114217, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨589937, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2231410, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33906, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17514, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨1182826, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨658546, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396394, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨206961, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9330, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2097432, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33048, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590168, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1183008, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨658744, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396576, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨12940, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨411648, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨215360, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1183249, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨270641, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24914, ⟨[(1,7), (4,7), (1,8), (3,8), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5292, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨336899, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨271683, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨2163008, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨2162954, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨529952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨530053, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9528, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨336448, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨211520, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨12874, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨16970, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨9795, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨207424, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12841, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨34057, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨200009, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2231561, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨2231584, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨199978, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨403456, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨665600, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨231690, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨852544, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨852515, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨918053, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨18981, ⟨[(3,6), (4,6), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨333925, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨529987, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨398341, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197204, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210501, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨17952, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨210036, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51410, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276977, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14546, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398496, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2114577, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398531, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨3267, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨210098, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330860, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨18816, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨393509, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨394004, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6932, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨271369, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨820233, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨330953, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨401428, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209236, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35084, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨196940, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨335985, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346118, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨337926, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨393385, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨393880, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228434, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179850, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨655570, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393418, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197266, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230578, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214186, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨201898, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨206002, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179941, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨659749, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6346, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨35026, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18634, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨10450, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410629, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨402437, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1184773, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨660485, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6808, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334016, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨655768, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206467, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨10417, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6313, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨18601, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨34993, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789812, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179817, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨655537, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228401, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179974, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨659782, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨3729, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117385, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨593105, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393542, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2165969, ⟨[(0,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨855156, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205940, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3892, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117478, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨331046, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨593012, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1146898, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5905, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201836, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨659468, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨209484, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨2228492, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1184928, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402048, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨213642, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨656000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BhOJAthHAPQFAHnXADqjABNRAAIPAAAIAAKlAACEAAmVAANBAAAiAAPLAAAQAAVhAASDAAB0AAUNAAGiAAACAAXZAABQAAZfAAB6AAbrAACqAAdTAACKAAfbAAB4AAlNAAiDAAAMAAknAACoAAFoAAFIAA6hAApDAAB0AArNAAGiAAtTAACKAAvbAAB4AAxfAAB6AAzrAACqAA5LAA2ZAABQAA4BAAAKAAFQAAAuAA8TAACKAA-bAAB4ABAfAAB6ABCrAACqABEZAABQABMLABHBAAAKABLDABKNAAAMAAFIAADIAAAuABPlAACEACdhABSDAAB0ABuBABVVAAAiABrLABYPAAAGABaTAAAsABcNAACcABeZAABQABgpAACmABidAAB-ABkbAAB4ABmfAAB6ABonAACoABqrAACqAAByABtZAABQAAASABwZAABQABydAAB-ACMNAB1PAAA8AB3pAACmACBLAB6bAAB4AB8nAACoAB-fAAB6ACArAACqAAByACLVACEbAAB4ACGfAAB6ACInAACoACKrAACqAAByAAASACcVACPpAACmACRbAAB4ACbLACUPAAAOACWfAAB6ACYnAACoACarAACqAAByAAACAADUACfZAABQADHVACiBAAAiADGNAC1DACmPAAAEACodAAB-ACqpAACmACsLAAC6ACubAAB4ACwfAAB6ACynAACoAC0rAACqAAByAC3dAAB-AC5pAACmADFLAC8PAAAOAC-bAAB4ADAfAAB6ADCnAACoADErAACqAAByAADWAABUADpNADKdAAB-ADoLADRPADOBAAAGADQDAAAEAADIADTpAACmADVbAAB4ADfBADYDAAACADafAAB6ADcnAACoADerAACqAAByADnDADifAAB6ADknAACoADmrAACqAAByAADIAAASAABUAGCPADtRAAAIADvbAAB4ADxdAAB-AE5VAEYNAEHhAD2BAAAiAD4DAAAEAD6lAADKAD8pAADOAD-LAAAOAEAZAABQAECfAAB6AEEnAADQAEGrAADSAAByAEJLAAAOAELBAAAiAENDAAAEAEPfAAB6AERTAACwAEXlAEUZAABQAEWnAAA0AADYAADWAEaBAAAiAEshAEpDAEepAABeAEgZAABQAEifAAB6AEklAABwAEmnAABmAEorAABsAAByAErLAAAOAAACAEuLAAAOAE4lAE3pAEyfAAA2AE0TAACwAE2rAAA6AAE-AABGAABUAGBLAFaNAFNhAE-DAAAEAFABAAAGAFClAADKAFEpAADOAFGZAABQAFIfAAB6AFKnAADQAFMrAADSAAByAFPBAAAGAFRDAAAEAFTZAABQAFZlAFWfAAB6AFYnAAA0AADMAADIAFwhAFrDAFepAABeAFgZAABQAFiBAAAGAFklAABwAFmfAAB6AFonAABmAFqrAABsAAByAFtBAAAGAFvTAACwAAFQAFyBAAAGAGAlAF_pAF2fAAA2AF4TAACwAF6ZAABQAF-DAF9nAAA0AABIAADUAABGAABUAAAWAGwRAGFTAACKAGHbAAB4AGJfAAB6AGhhAGODAGNlAABwAAIUAGYVAGRLAAAQAGTBAAAiAGXNAGWnAAEkAAIYAAACAGgLAGdNAGcnAAEkAAIYAGfBAAAKAAFQAAAuAGrVAGkLAAAQAGmBAAAiAGqNAGpDAAAMAABAAAA8AGvlAGunAAA0AAIYAAIUAGybAAB4AG0dAAB-AHKhAHJpAG4DAABeAG6TAADoAHCVAG9fAAA2AHBlAHAnAAA0AAIYAACWAHILAHHlAHGnAAA0AAIYAACWAAAWAACQAHmNAHZVAHOBAAAiAHYpAHRfAAA2AHTTAADoAHXlAHWnAAA0AAIYAACWAACQAHlLAHkpAHdTAADoAHffAAA2AHjlAHinAAA0AAIYAACWAACQAAAWAAA8ALfjAJqPAHrRAAAIAHtlAACEAIthAHwDAAB0AIOLAHzBAAAGAH1NAAA8AIHVAH4TAACwAH6ZAAE4AH8dAADgAH-pAACmAIAbAADaAICfAADeAIEnAACoAIGrAACqAAByAIJTAACwAINbAIMZAAAAAADUAAE8AIQTAACwAImVAIjBAIUZAAAkAIWdAAAmAIYpAACmAIaNAAA8AIcbAABYAIefAAA4AIgnAACoAIirAACqAAByAIlNAAA8AAACAIsdAIpNAAA8AIrbAABaAAAuAAAWAIvTAACwAJpNAJKLAIzBAAAGAI1DAAAEAJFVAI4ZAAE4AI6dAADgAI8pAACmAI-bAADaAJAfAADeAJCnAACoAJErAACqAAByAJJZAJIbAAAAAAE6AADIAJgVAJdBAJOZAAAkAJQdAAAmAJSpAACmAJUDAAAEAJWbAABYAJYfAAA4AJanAACoAJcrAACqAAByAJfDAAAEAADWAJodAJjDAAAEAJnZAJmbAAAAAAAuAAASAAAWAABUAK-RAJtlAACEAKZNAJwDAAAMAJyhAAGiAKMVAKBBAJ2LAAAKAJ4rAACqAJ6fAAA4AJ8ZAAAkAJ-TAACKAKAbAABYAADCAKDrAACqAKFTAACKAKLbAKILAAFGAKKnAACoAAFoAADCAKOrAACqAKQTAACKAKYLAKTBAAAKAKXbAKWZAAAAAADIAADCAAAOAKbrAACqAKdTAACKAKxVAKmBAKhZAAAkAKjfAAA4AKlbAABYAADCAKwbAKpLAAFGAKrnAACoAKvhAKuDAAB0AAACAAFmAADCAK9LAK0BAAAKAK8DAK3hAAB0AK7bAK6ZAAAAAAHWAADCAAGIAAAOALAlAACEALQhALDDAAB0ALPdALGTAADwALMVALJBAAAmALLbAABaAADCALObAABaAADCAAGOALeNALddALUTAADwALaVALXBAAAmALZbAABaAADCALcbAABaAADCAAGOAABUAMZRALiTAACKAMSbAL7VALmBAABYALoPAAAIAL2hALxDALsNAAAMALulAAAUALwZAAAAAABCALzZAAAAAL1lAAAUAABCAL4ZAAAAAL6lAAAUAABCAMNhAMCDAL_lAAAUAMBZAAAAAABCAMINAMFlAAAUAMHZAAAAAABCAMKZAAAAAMMlAAAUAABCAMPZAAAAAMRlAAAUAABCAMWhAMVPAAAIAADCAMYPAAAIAADCAOhPANcVAMdTAACwAM3hAMwlAMlBAMibAAAUAMknAAA0AAFiAMnDAABwAMpNAADKAMrbAAAUAMvLAMunAAA0AAFiAAACAM2ZAMzLAAE4AM1bAAAAAAFgAABCANXNANELAM7bAADaAM9dAADgAM_ZAAE4ANDlANCnAAA0AABKAABCANOBANHbAABYANJdAAAmANNlANMnAAA0AAFiAAEuANUlANRbAAAUANTDAAAEAABoANWDAAAEAADWANbbANaZAAAAAAC2AAFSAOChANvlANgNAADKANiDAABwANqLANlTAACwANnbAAAUANpBAAAGAAFQANsTAACwANubAAAUAAAuAOBLANyTAACwAN8NAN1pAADOAN7ZAN4DAAAEAN6bAAAAAAFgAABCAOAZAN_bAAAAAAFgAABCAAEqAOYLAORNAOGTAACwAOMlAOJbAAAUAOLnAAA0AAFiAOQZAOPbAAAAAAFgAABCAOTTAACwAOXbAOWZAAAAAAC2AAFSAOgNAObTAACwAOflAOebAAAUAAAuAAEqAAD0APPlAPGhAOlDAABwAO1VAOsBAOpbAAAUAOrdAAAmAAGOAO0ZAOvbAAAAAOzTAOydAADwAAGOAADCAABWAPFLAO8BAO5TAAAsAO7nAAA0AAIYAPEZAO_bAAAAAPDTAPCdAADwAAGOAADCAABWAAAOAPOZAPJbAAAAAPNTAPMdAADwAAGOAADCAABWAACWAekBAXTVAQyLAPVRAAAKAPXTAAAsAQJhAPqDAPhjAPcXAABiAPePAABAAPgbAABYAADCAPjlAABwAPpPAPmXAAAOAPoZAAAkAABCAACWAP-NAPzXAPujAAD0APwPAAAOAPylAACSAACWAP1lAACSAP7jAP4PAAA8AP6dAAAmAAGOAP9bAABYAAFgAQIPAQBXAAAOAQFjAQEbAABYAAC-AQHbAABYAAC-AAAEAQdPAQMXAAAOAQWjAQPlAAGqAQVNAQSDAAACAQUdAAAmAAGmAABUAQaNAQZDAAACAAB0AQcbAABYAAFSAQpNAQgDAAACAQolAQjbAAAUAQnXAQmjAAEEAAB0AADCAADyAQxlAQwjAQtXAAEEAQvbAAAUAADCAAA8AABUAUCDASLhARcRAQ3NAAAMARJjAQ6XAABiAQ8lAABwAQ-TAACKARAfAAA4ARCrAABsAREZAAAkARGPAACuARIbAABYAADCARLlAABwARNdAAAmARPZAAAkARbXARSfAAA4ARUrAABsARWTAACKARYPAAAcARabAABYAAIUAABCARelAABwAR2XARhjAABiAR1PARkNAAGIARmTAAHwARodAAAmARqZAAAkARspAABeARubAABYARwfAAA4ARynAABmAR0rAABsAAByAACWAR4dAAAmASKjASJPAR8pAABeAR-nAABmASAbAABYASCNAAA8ASEZAAAkASGfAAA4ASIrAABsAAByAAGOAAEuATHNASOTAAC4ASQRAAAMASuPASTXAAGIASljASWlAAG0ASYdAAAmASapAAGwAScZAAAkASebAABYASgfAAA4ASinAAGyASkrAAGuAAByASnbAABYASpdAAAmAStlASsnAAA0AAFiAAEuASwbAABYATCjATBXAS0dAAAmAS2ZAAAkAS4pAAEAAS6lAAEEAS8fAAA4AS-nAAECATArAAD-AAByAADCATGlATFnAAA0AAIYAACWATfRATKTAACKATMbAABYATYjATRXATQlAAEEAAFIATTfAAA4ATXlATWPAACWAADCAAFIATeXATbfAAA4ATdPAAAcAAA8AAFSAThdAAAmAUBlATyjATlXAAEEATnbAAAUATxPATqnAAA0ATwpATtTAADoATvZAAAkAABIAABGAAGOAT0bAAAUAUAXAT_pAT4fAAA2AT-PAT7TAADoAT9rAAA6AAE-AAA8AABGAAEwAABUAVSRAUpXAUYjAUHPAAAcAUJdAAAmAULlAAEEAUNpAAEAAUPrAAD-AURfAAA4AUTZAAAkAUVnAAECAUXbAABYAAByAUaPAAAcAUcdAAAmAUefAAA4AUgTAACKAUibAABYAUoNAUnhAUmnAAEkAAIYAAB0AAAEAUrdAAAmAU7lAUubAAAUAUwfAAA4AUyTAACKAU6NAU1hAABUAU5jAU4PAACWAADCAAB0AAC-AVRjAVQhAU_fAAA4AVLNAVCZAAAkAVEpAABGAVGrAAEgAVInAAEkAVKbAABYAAByAVNTAACKAVPbAABYAAC-AAGmAAEuAVUdAAAmAWyXAWDjAVYlAAEEAVapAAEAAV2PAVdTAAHwAVpNAVgnAAECAViZAAAkAVkrAAD-AVmbAABYAVofAAA4AAByAV1hAVsZAAAkAVubAABYAVwfAAA4AVynAAECAV0rAAD-AAByAABGAWChAV5bAABYAV7ZAAAkAV9fAAA4AV_nAAECAWBrAAD-AAByAADyAWnPAWYNAWXhAWIlAAGaAWKTAAHwAWMpAAHyAWOZAAAkAWQbAABYAWSfAAA4AWUnAAH0AWWrAAH4AAByAAB0AWmlAWbbAAAUAWlpAWeTAADoAWgfAAA2AWiZAAAkAWknAAA0AAHuAAHsAAH2AWxlAWwpAWrbAAAUAWtnAAA0AWvZAAAkAACMAACQAACWAXIlAW1bAAAUAXHPAXEjAW5TAAGsAXDNAW8fAAA4AW-ZAAAkAXAhAAA8AXCnAAA0AABMAAC-AXGnAAA0AAFiAAGOAXSjAXRhAXQPAXNZAAAkAXPNAAA8AAA-AAGOAAGmAAEuAb1LAZCDAYVhAXYNAAACAXaTAAAsAXcRAAAKAX4PAXfjAABAAXxXAXibAAHcAXkfAAHiAXmnAABmAXorAABsAXqZAAHeAXsdAAHgAXulAABwAXwpAABeAAByAXzlAABwAX3ZAX2bAAAAAAFgAABCAYSjAYLXAX8bAABcAX-ZAADsAYAdAABuAYCpAABeAYElAABwAYGfAABgAYInAABmAYKrAABsAAByAYRbAYOlAAAUAYQdAABaAAGOAADCAYUlAABwAACWAYXTAAAsAYZRAAAKAYvPAYcNAAACAYulAYfjAAGqAYrXAYibAAAUAYkdAAHgAYqpAYnfAAA2AYprAAA6AAE-AABGAYtbAAAUAAFSAABUAYxNAAACAZBjAZAlAY9XAY2bAAAUAY4ZAABCAY6dAAEuAY8nAAA0AABIAY_bAAAUAADCAABUAAA8AZERAAAKAbEPAaFjAZITAAAsAZuXAZLlAAGqAZdNAZOhAAA8AZQpAAHmAZSbAAHcAZUdAAHgAZWZAAHeAZYfAAHiAZanAAHoAZcrAAHqAAByAZfpAAHmAZthAZibAAHcAZkdAAHgAZmZAAHeAZofAAHiAZqnAAHoAZsrAAHqAAByAABGAZ6NAZxhAAA8AZzlAAGqAZ5dAZ2rAABkAZ4bAABaAAGoAAGmAZ8lAAGqAaEhAZ_pAAHmAaDbAaCZAAAAAAA-AAC-AABUAatXAaITAAAsAacNAabhAaMlAACSAaOdAAHgAaQpAAEMAaSZAAHeAaUbAAHcAaWfAAHiAaYnAAEOAaarAAEGAAByAAB0AashAafbAAHcAahdAAHgAarpAakfAAA2AamZAAHeAaqlAapnAAA0AAHuAAH2AAHsAAB0Aa7NAaylAaxhAACSAAB0Aa6hAa5dAa2TAAAoAa4bAABaAAFgAAEuAAB0AbDhAa-TAAAsAbCZAbBbAAAAAAC-AAA-AAB0AbihAbhNAbITAAAsAbKlAACSAbgjAbbXAbOZAAD4AbQdAAEKAbSpAAEMAbUbAAEcAbWfAAEIAbYnAAEOAbarAAEGAAByAbfdAbebAABaAADCAAGOAACWAAAEAb0lAblTAAAsAbzjAbwXAbpbAAAUAbvpAbsZAABCAbunAAA0AAD8AAD6AbybAAAUAADCAAB0AADyAchRAcaDAcPhAb6NAAAMAb8TAACKAcObAcDjAcAXAABcAcCPAACuAAAOAcFlAAAUAcHZAAAAAcJrAABsAcNXAcMdAABaAAF4AABCAAAuAcRTAACKAcZbAcUNAAAMAcWlAAAUAcYZAAAAAAD2AAAuAccTAACKAcgbAcfdAABaAAF4AAAuAdvDAdChAc3TAcsjAcpXAcodAABuAAAWAcrPAAG2AAAOAcupAABeAc2XAc1PAcyNAAC4Ac0dAADwAAAWAACQAAEmAdBdAc-jAc7XAABuAc9bAABaAAAuAdAbAABaAAAuAAAWAdcNAdFTAAC4AdRPAdQdAdJXAAHIAdNjAdMbAABaAAAuAdPbAABaAAAuAAAWAdbdAdWjAdVbAABaAAAuAdaZAdZbAAAAAAAuAAASAAAWAdulAdljAdkdAdhbAAAUAdjTAADwAAAuAAAWAdtXAdsdAdpbAAAUAdrTAADwAAAuAAAWAAD0AABUAePXAd8jAd7dAd0lAAEuAd6ZAd3bAAAAAd5TAADwAAAuAAASAAAWAeEPAeDdAeATAADwAeCbAABaAAAuAAAWAeOlAeNpAeMdAeJTAADoAeLnAAA0AAIYAAAWAACQAACWAeZjAeYdAeXPAeUTAADwAeWbAABaAAAuAAAOAAAWAejlAeiZAehpAeebAAAAAegTAADoAAAuAAEmAAASAAEqAmSDAhlhAfgRAepNAAAMAfFjAesPAACuAe4XAevbAABcAexfAABgAezTAACKAe3VAe2LAAFeAAAGAADGAe6TAACKAfEbAe9rAABsAe_lAAAUAfDLAfCVAAFGAAAiAAAGAADCAfHlAABwAfJTAACKAfbVAfMrAABsAfWXAfTLAfQPAAAOAfSbAAFGAAIUAfVnAABmAAFqAfabAfZZAAAAAABCAAFgAffbAfeZAAAAAAFyAAHOAhEjAgdXAgGPAflNAAA8AfnTAAG2AfpbAABcAfrZAADsAftdAABuAf5LAfwfAABgAfylAABwAf0pAABeAf2nAABmAf4rAABsAAByAgFVAf8pAABeAf-lAABwAgAfAABgAgCnAABmAgErAABsAAByAAASAgIbAABcAgKdAABuAgcVAgNpAABeAgPZAADsAgbLAgSNAAD0AgUlAABwAgWfAABgAgYnAABmAgarAABsAAByAAAGAADuAg7PAggTAAG2Ag2LAg1VAgkNAAA8AgmZAAG8AgobAAG-AgqfAAG4AgsrAABsAgulAABwAgwdAAG6AgynAABmAg0pAABeAAByAAAiAg6bAg5dAABaAAFsAACIAg_TAg-dAADwAAGOAhDbAhCdAABaAAGOAADCAhGlAABwAheVAhdLAhUTAhLdAADwAhNpAABeAhPZAADqAhTXAhSPAAAOAACQAABCAhcPAhXXAAAOAhbZAhabAAAAAAFgAABCAACWAAGQAhkZAhjdAhibAAAAAAHOAAHMAAFyAkLNAhoTAAC4AjgPAivXAiSjAhtRAAAMAhvbAAHKAiBLAhyVAAAOAh0dAAHIAh2ZAAHEAh4pAAGwAh6lAAG0Ah8fAAHGAh-nAAGyAiArAAGuAAByAiDdAAHIAiRVAiGZAAHEAiIpAAGwAiKlAAG0AiMfAAHGAiOnAAGyAiQrAAGuAAByAAAWAiUdAAHIAiiVAiXLAAAOAiZRAAAMAibZAAHEAihlAiebAAAUAignAAA0AAHCAAGQAikZAAHEAiulAitLAioRAAAMAiqbAAAUAisnAAA0AAHSAAF4AAFyAjLjAiyRAAAMAjGLAjFVAi2ZAADmAi4dAAEUAi6lAAG0Ai8pAAGwAi-bAAEeAjAfAAESAjCnAAGyAjErAAGuAAByAAAiAjKdAjJbAABaAACIAAFsAjfVAjYLAjPbAAEeAjRZAADmAjTdAAEUAjXlAjWnAAA0AABKAABCAjebAjbRAAAMAjdlAAAUAAGQAACIAAAiAkEVAkDLAjkRAAAMAj6jAj3XAjobAAEeAjqZAADmAjsdAAEUAjupAAEWAjwlAAEaAjyfAAESAj0nAAEYAj2rAAEQAAByAj5bAAEeAADCAj8bAAEeAkCXAkBlAkAnAAA0AAIYAACWAADCAAAGAkKbAkHRAAAMAkJdAABaAADuAADGAlPRAkOTAACKAk2jAknXAkalAkTPAACWAkVbAAAUAkZVAkYLAAEqAAAGAADGAkePAkdnAAHYAAFmAkmbAklLAkiVAAFGAkknAAFiAAFmAAAGAAFIAkxbAkqlAAAUAkuLAktVAAFGAAAiAkwZAAAAAAFuAk1PAk0lAACWAAFIAADCAlAbAk_LAk6VAAFGAk8ZAAAAAk-lAAAUAAFyAACcAlOXAlHVAlGPAlFLAAAOAACcAAA8AlNlAlMPAlLZAABWAAF2AAA8AAFIAAFSAl5jAl4lAllXAlUbAAAUAlWZAABCAlYdAAEuAleVAldpAlcnAAA0AABIAABGAlkLAljPAlinAAA0AABIAADuAAASAlxPAloTAAGsAlqbAAAUAlwLAlvpAlurAAA6AAE-AABGAACIAl3dAl0bAAAUAl2TAADwAADCAAGOAABUAmRlAmGXAmFpAmEPAl_TAADoAmDLAmCrAAA6AAE-AACcAAA8AABGAmQZAmPLAmKbAAAAAmOTAmNdAADwAAEwAAFSAACcAAC2AABUAoyRAn1jAnGPAmzXAmYZAABWAmalAACWAmcTAACKAmoVAmfLAAAOAmnNAmihAAA8AmkdAAGOAmmnAAHYAAFoAAACAmyhAmrNAAA8AmtdAAGOAmxLAmwnAAHYAAFwAAACAADIAm1TAACKAm3lAACWAnBhAm6NAAA8AnALAm_VAm-bAAFGAAC-AAAiAAACAnFbAnEZAAAAAABOAAGoAnsXAnrLAneVAnLbAAFGAnNZAAASAnPdAAAWAnRpAAEmAndNAnUhAAD0AnWrAAEgAnYlAAEqAnafAAEiAncnAAEoAAByAAAEAnobAnhlAAAUAnjZAAAAAnlTAACKAnnnAAFiAAFEAnqTAACKAADGAAAGAnuTAACKAn0bAnzLAnyVAAFGAAAiAAAGAADCAodVAoMLAn5TAACKAn7bAAFGAoFXAn-PAAAOAoENAoDhAoClAABUAAIUAAB0AAAEAoLhAoKNAoJlAABUAAFgAAC-AAB0AochAobNAoQTAACKAoSlAABUAoWXAoVnAAEkAAFqAoabAoZdAABaAAEuAACIAAACAAB0AoxXAogTAACKAooPAojZAABWAonlAomnAAA0AAHSAAFyAowbAorZAAAAAovnAoulAAAUAAFyAAFEAADGAAAiAr8jAqzXApklAo3bAAAUAo5ZAABCApTPAo8TAAGsApIVAo_LAAAOApHNApCdAAEuApEhAAA8ApGnAAA0AADYAAACApSLApRNApMdAAEuApOhAAA8ApQnAAA0AADMAADUAAASApfVApWdAAEuApeNApbhApaLAAD0AAAGApdnAAA0AAD8AAAEApjTApidAADwAADuAADGAqghAqHPAp2TAppZAAHUAprbAADCAptNAAA8Ap1VApwdAADwApypAADoAp0LAAAOAAACAADUAp8VAp5LAAAOAp7NAAA8AAACAqEbAp_ZAAAAAqDLAqCNAAA8AADUAAASAqGNAAA8AAE8AqTdAqKbAABaAqMTAADwAqSVAqRLAqQNAAD0AAAEAAAGAADGAqfVAqeLAqbZAqYTAADqAqaNAAD0AAAEAqdNAAD0AAAEAAAGAADuAqyNAqxPAqsZAqlTAAHUAqrLAqobAAAAAqqVAAAOAAE6AADWAqwVAqvLAAAOAADWAADIAADyAABUArnPArGlAq3TAAGsArFVAq6bAAAUArENArDLAq-ZAAGCArAhAAA8ArCnAAA0AABMAACIAAC-AAAiArchArJNAAA8ArbVArSTArNdAADwArRZArQLAADqAAACAAA-ArabArVdAABaArZLArYZAAAAAAA-AAACAAC-AAAiArmNArlVArkdArhTAADwArjbAABaAAGoAAGmAAAiAABUAr7VArwhArvdArsTAADwArubAABaAADCAAGOAr6lAr5ZAr0bAAAAAr4TAr3LAADqAAAGAADCAABWAADyAAAiAtKlAs5ZAskLAsBbAAAAAsLTAsEVAADqAsGpAADoAsKPAsJXAAHUAAAiAACQAsdPAsWNAsRXAsQhAAHWAAB0AsVVAsUhAAD2AAB0AAAiAscXAsbpAsaVAAAOAAFQAAHsAAC-AsjNAsiVAshhAAD2AAB0AADGAAAEAs4PAsnbAAAAAsxXAswNAsrTAAHUAsvVAsuhAAHWAAB0AAAuAAACAs3VAs2TAs1pAADoAAHAAACIAAAiAAAGAtFNAs8nAAA0AtEPAtDVAtCXAtBLAAAOAAHCAABKAAHSAACMAtJXAtInAAA0AAHuAAA-AtghAtZVAtYLAtXPAtQXAAAOAtWZAtTTAADqAtVbAAAAAAFgAABCAACWAAGQAtfLAteZAtdbAAAAAAHOAAFyAAGQAAB0BKRFA5mjAxtXAvcBAtnVAAAiAujDAtqhAAB0AuAPAttNAAAEAtvLAAAGAt3RAtyTAABqAt0lAACWAt2ZAABWAAD2At_lAt6bAAB4At8nAAB8At-ZAABCAAASAABUAuCbAAB4AuUTAuNRAuGNAACeAuIlAAGSAuKZAAGUAuMLAAAsAAD2AuPLAAAsAuTZAuSdAABSAAAWAAASAuiLAuflAuYRAAGQAuanAAB8AucNAAACAueZAABCAABIAuhNAAACAAFIAAAuAu9LAumPAAAGAu0lAupbAAB4AurnAAB8AutRAAGQAuzNAuwhAACcAuyZAABCAACsAAAMAu8hAu3NAACcAu5TAAAsAu7bAAB4AAAgAABwAvLZAvAbAAAyAvKTAvDRAAGUAvJNAvGhAAF0AvIlAABCAABwAAAMAAAuAvXTAvWRAvPlAAGSAvRPAABqAvVhAvUNAAF0AADmAABwAAASAvbNAvanAACoAAFCAADmAwoDAvfhAAB0Av3NAviPAAAEAvkbAAB4AvuVAvnLAAC6AvpTAAC4AvtZAvslAABCAAAYAAFUAvwTAAC4Av2LAv1lAv0ZAABCAAAkAAGWAAAuAwRlAwIRAv7PAACWAv9bAAB4AwDLAwAVAAEqAwCZAABCAAAkAwFTAAGSAwHZAABCAAFUAwKbAAB4AwMnAAB8AwQLAwPZAABCAABIAAAKAwnRAwcTAwVPAABqAwZVAwYLAAH-AACSAwbZAAGUAAAkAwmLAwjVAwgPAAAOAwibAAB4AAFIAwlbAAB4AAFIAACSAABUAxElAw1RAwsZAABCAwuTAAGSAw0VAwxLAAEqAwzbAAB4AAFUAAAkAw3bAAB4AxDNAw6nAAB8Aw8ZAABCAxCLAxBhAxAVAAD0AAAkAACsAAAKAAAMAxshAxdNAxSRAxJZAAC2AxLTAAF0AxRVAxOLAAD0AxQbAAB4AAAYAAAkAxWVAxVLAAD0AAAKAxYTAAF0AxcLAxbbAAB4AAGWAAAKAxpTAxoRAxhPAABqAxlVAxkLAAH-AAACAxnZAAGUAAAkAAAMAxrbAAB4AAAgAABwA0zPAzUBAxxLAAAGAyhDAx0hAAB0AyIVAx3NAAAEAyBlAx6RAACWAx8bAABYAx-nAAB8AyAZAAFyAABIAyHRAyETAABqAyGnAACoAAFmAABUAyURAyLTAABqAyNNAAAEAyPlAACWAyTbAySZAAAwAAD2AAAuAyWNAAAEAyYTAACwAyglAybnAAB8AyfZAyebAAGcAAAuAAASAABUAy5VAykTAACwAyylAynnAAB8AypRAACWAyxNAysbAABYAyuhAAA8AywZAAFyAACsAAAMAy4hAy1NAAA8Ay3bAABYAAAgAABwAy7TAACwAzLNAy-hAAA8AzCRAzBlAACWAABwAzEnAACoAzKZAzJdAzIrAACqAAFAAAAWAAASAzTRAzOlAACWAzSbAzRZAAAwAADmAAAgAAAMA0CDAzXhAAB0AzZNAAAEAztRAzcTAABqAzqLAzlVAzglAACWAziZAAASAzkbAADaAAFIAznlAACWAzpnAACoAAFmAzslAACWAACSA0BLAz4VAzxTAACwAz3lAz0nAAB8Az2ZAAGCAABIAABUA0AlAz7nAAB8Az_ZAz-rAACqAAE-AAAkAABUAAAKA0aRA0FTAABqA0LNA0IhAAA8A0KlAACWAABwA0ZLA0SVA0PlAACWA0RbAADaAAAgA0UlAACWA0YbA0XZAAAwAAAkAAAgAAACA0yNA0dhAAA8A0xLA0oVA0hTAACwA0nlA0knAAB8A0mZAAGCAACsAABwA0wlA0rnAAB8A0vZA0urAACqAAFAAAAkAABwAAAKAAAMA3FBA16DA1fVA04hAAB0A1QRA0_lA08bAABYA0-TAAGSAADCA1HNA1CTAACeA1EZAADUA1GbAABYAADCA1PZA1KLAAASA1MTAAIIA1ObAABYAADCAAHWA1WNA1TTAAC4A1VbAABYAADCA1elA1ZbAABYA1bnAAB8A1dZAAFyAABIAABUA15LA1ihAAB0A1uRA1llAAGQA1nNAAACA1pTAAAsA1tbA1sZAAC8AAHWAADCA1wNAAACA14lA1znAAB8A13ZA12rAACqAAE-AABIAABUAAAOA2oVA2FlA1-bAABYA2CRA2BTAAGSAADCA2EdAAHMAAGOA2fNA2ehA2JLAACcA2XRA2QZA2NTAAF0A2PbAABYAADCA2SrAACqA2UTAAF0A2WbAABYAADCA2dZA2aTAAF0A2cbAABYAADCAABWAABwA2nRA2mZA2jTAAIIA2lbAABYAAAgAAHEAAAMA3ELA25NA2shAACcA2wRA2vlAAGQAABwA24lA2znAAB8A23ZA22rAACqAAFAAABWAABwA3DRA28lAAGQA2-TAAAsA3CbA3BZAAC8AAHEAAAgAAAMAAAOA4XDA4ARA3dNA3KhAAB0A3MTAACeA3YLA3RVA3QbAAEeAADCA3XbA3UlAAGcA3WZAACUAAAkAADCA3cbA3bdAAE2AAAoAADCA3fhAAB0A33LA3uVA3nTA3klAAGSA3mZAAASAAHWA3rlA3qbAAGcAADCA3tZAAASAAHWA32lA3xnAAB8A3zTAAGSA31bAAGcAADCAAGaA3_lA36TAAGSA3-VA39bAAGcAADCAAAOAACSA4WVA4DhAAB0A4VLA4KNA4HTAAC4A4JbAAEeAADCA4UlA4NnAAB8A4PbAAGcA4TZA4SrAACqAAE-AABIAABUAAAKAAAcA5ZNA5IRA4thA4cTAAF0A4oLA4hVA4gbAAH8AADCA4nbA4klAABUA4mZAAGeAAAkAADCA4sbA4rZAAGeAAHeAADCA5HlA5ALA43VA4yTAAGSA40nAAB8A42ZAAASAACsA45nAAB8A4_ZA48TAAGSA4-bAAGcAADCAAAkA5CTAAGSA5GVA5FbAAGcAADCAAAOAABwA5YVA5XLA5QhA5NbAAH8A5PTAAF0AADCA5SnAACoA5WZA5VrAACqAAFAAABWAAAKAAAcA5lVA5kLA5jRA5gTA5fdAAAWAAHIA5iZAAASAAHEAAAMAAACAAGIBA6XA8BPA6WBA5rVAAAiA5tLAAAGA5_DA5wTAACwA52hA5zNAAAEA51bAAB4AAAuA54NAAAEA58RA57bAAB4AAAuA5-bAAB4AAAuA6BTAACwA6PNA6MhA6JRA6GZAABWA6InAADQAAFCA6LbAAB4AAAuA6ObAAB4AAAuA6VdA6UZA6TRAABWAAAMAADmAAEUA7QDA6ZNAAAEA6xhA6mRA6dTAABqA6fZAABWA6lVA6iLAAAOA6kbAAB4AAFUAAAkA6obAAB4A6sVA6rLAAAOAAAKA6wLA6vfAAB6AAFWAAAKA7BRA60TAABqA66LA63VAAAOA65ZAABWAAAkA68bAAB4A7AlA6_dAAGOAAAoAAAYA7PLA7EVAAAOA7GbAAB4A7OlA7NdA7KTAABSA7MfAAB6AAFWAAAmAABUAAAKA7STAACwA7sLA7VVAAAOA7pNA7ehA7bRA7aZAABWAAAkA7dfAAB6AAFWA7oZA7hbAAAyA7nlA7kRAABWA7mfAAB6AAFWAABwAAAkA7rbAAB4AAFQA8ANA73hA72RA7xZAABWA71VA70bAAB4AAFUAAAkAAAKA7_RA76ZAABWA7-VA79bAAB4AAFUAAAkAAAKAAACA-TDA86BA8FVAAAiA8hTA8ehA8JLAAAsA8XRA8MNAACeA8OZAAGUA8WlA8RbAAB4A8TdAABSA8VpAACgAAISAAGCA8dlA8abAAB4A8cZAABOAAASAACWA8gNAAC4AAA8A8zhA8qlA8lbAAB4A8pLA8onAABmAAIYAAAuA8uLA8tnAABmAAIYA8yZA8xbAAAyAAAuAAGCA85NA82LAAACA84bAAB4AAAuAAA8A90hA9jlA8-bAAB4A9SRA9BNAABUA9HLA9EVAAICA9GZAABOAAAkA9PTA9KZAABOA9MdAABSA9OpAACgAAHmA9RZAABOAAFUA9iLA9VnAABmA9hTA9eVA9ZNAAC4A9bdAABSA9dpAACgAACQA9gZAABOAAAkAAIYAAAKA9zLA9uVA9tRA9oNAAC6A9qTAAH-A9sbAAB4AAIUAACWA9yRA9xbAAB4AAGWAACWAAGqA-SNA93TAAC4A-FLA96VAAC6A98bAAB4A-ElA-BRA-AZAAA-AAAkA-DfAAB6AAFWAAGWA-HbAAB4A-RlA-QVA-PpA-ORA-NZAAA-AAFUAAAKAAAqAAAuAAAYAAA8A_lBA-WVAAAiA-8LA-ZTAAAsA-vNA-khA-flA-enAACOAAIYA-jRA-ibAAB4AAIUAACWA-uRA-nbAAB4A-tlA-snA-rdAAB2AAIWAAIYAABwAACuA-7hA-ybAAB4A-6lA-5RA-4dA-3nAAB2AAIYAAFOAAAMAAAgAAA8A_ahA_RNA_IRA_FTA_CZAAGUA_ElAABUAAGCA_HbAAB4AAAuA_QZA_LbAAAyA_PTA_OdAABSAAAWAAAuAAASA_ZZA_WTA_VRAAGUAAAMA_YbAAAyAAAuAADmA_kNA_jZA_iRA_fTAAGUA_hbAAAyAAAuAACuAAG8AAA8BAtLBAORA_3VA_qTAAH-A_yNA_vhA_unAAIEAAIYA_xdAAAWAAIWA_2lA_1dAAAWAAFOAAG0BAFhA_-NA_7lAABUA_9bAAB4AAGWBACTBABZAAGUAAAkBAEbAAB4AAFQBANlBAMZBAJTAAGUBALbAAAyAAHaAAAkAABwBAshBArNBAeVBATnAAIEBAdTBAWbAAAuBAYdAABSBAcZBAblAAD2AACWAACMAAIYBAqlBApZBAibAAAyBAodBAlTAABSBAnfAAB6AAFWAAAmAAAkAACWAAAMAACuBA5hBA4NBA3RBA0TBAzlAABUAAGqBA2lAABUAAGqAAAKAAACAABABF8PBD_hBCaBBBjNBBADAAAEBBCLAAAGBBKVBBFTAACwBBHnAADQBBJbAABYAAFiBBURBBNTAABqBBPnAADQBBTZBBSbAAAwAAAuAABKBBilBBXnAAC0BBZTAACwBBhZBBgbBBfdBBerAADSAAFcAAAWAAAuAAASAAEqBB7VBBmTAACwBByDBBtlBBqbAABYBBsnAABmAAFiBBxZBBwbAABYAAFgAABCBB0bAABYBB6lBB5dBB4RAADuAAAMAAFOAAAgBB9LAAAGBCRDBCIRBCBTAABqBCHbBCEZAAAwBCGlAACiAABCAAAuBCQlBCLTAACwBCPZBCObAACiAAAuAAASAAEqBCZRBCUTAABqBCYZBCXbAAAwAAAuAADmAAAMBDYVBC5NBCeDAAAEBCuLBCnlBCinAAC0BCkRAABUBCmbAADaAAFiBCtZBCqRAAASBCsbAADaAAFgAABCBC4RBCxTAABqBCzlAABUBC3ZBC2bAAAwAAAYAABCAAAKBDJLBC8TAACwBDCDBC_bAADaBDBnAABmAAFiBDEbAADaBDIZBDHRAAASAAAMAAFMBDXDBDMTAACwBDQlBDPRAADyAAAKBDWbBDVZBDURAAAwAAAKAABCAAAYAAACBDqRBDdNBDclAABUAAEEBDhDBDglAADyAAEEBDjTAABqBDpLBDoZBDnbAAAwAAFQAAAkAAACBD-LBD9lBD0DBDvNAAAEBDzpBDyfAAIGAAFWAAEABD8NBD3nAAC0BD7ZBD6rAADSAAFaAAAkAAAMAAEEAAAKBE7BBEWDBEDNAAAEBENRBEGTAABqBEMbBEJVAABYBELLAAAGAAD0AAFSBETVBEQTAACwBESbAABYAAFSBEVLAAAGAAD0BEqRBEhVBEaTAABqBEcbAABYBEgZBEfdAADuAABuAADsBEpZBEkLAAAGBEmTAABqBEobAAAwAAAuAADsBE6NBE3VBEuTAACwBE2ZBExbAABYBE1lBE0fAAA4AAFkAABwAADsBE5LAAAGAAFeAAAMBFfDBE-NAAAEBFWRBFPLBFGVBFDTAABqBFFbAADaAAFSBFOlBFNZBFKTAABqBFMbAAAwAAFSAAAkAAEEBFRTAABqBFVbBFUZAAAwAAD4AAFSBFeVBFdLBFabAADaBFcTAACwAAFSAAAKAAFYBF7VBFwLBFvZBFkRAAASBFuNBFnbAADaBFtlBFqTAACwBFsfAADeAAFkAABwAAAMAADsBF6NBF5ZBF4RBF1TAABqBF3bAAAwAABoAAAKAADsAAACAABiBIOBBG9DBGgRBGJNBGCTAACeBGIbBGFVAABYBGHLAAACAAAOAADCBGfhBGWVBGNbAABYBGVTBGQZAAIIBGUlBGTnAABmAABKAABCAADCBGeLBGZlAADWBGdZBGcbAAC8AAFgAABCAAAOAAA8BGyhBGpVBGolBGlbAABYBGnnAABmAAFiAACWBGxLBGwlBGtnAABmBGvTAAAsAAIYAACWAAAOBG8NBG5VBG2TAAC4BG4bAABYAADCBG7LAAACAAAOAAA8BH7hBHmNBHPRBHClAABUBHOZBHJLBHGVAAASBHIbAAC8AAFgBHNVBHMbAABYAAFgAAAOAABCBHZLBHYlBHTnAACOBHXZBHWTAAAsAAIYAABKAACWBHlVBHklBHfnBHedAACyAAGOBHjZBHibAABYAAFiAABKAACWAAAOBHuVBHtdBHqTAADABHsbAABYAADCAAHIBH6LBH5ZBH4lBH3RBH0bAAC8BH2TAAAsAADCAAAMAAG0AAHEAAAOBINRBIMZBIDVBIATAAIIBICbAABYAADCBILNBIKLBIHbAAC8BIJTAAAsAADCAAAOAAA8AADsAACuBJuVBJPLBI8DBIpRBIYNBIVTAACeBIXbAAEeAADCBIohBIhTBIcZAAASBIebAAAuBIgnAABmAABKBInbBIkZAAASBImnAABmAABKAADCAAA8BI1hBI0lBIxTBIubAAAuBIwnAABmAAFiBIznAABmAAIYAACWBI7NBI4TAAC4BI6bAAEeAADCAAA8BJGRBI_ZAAASBJFhBJENBJDlAABUAABCAAHEAADsBJOhBJNZBJMlBJLNAAD2AAAMAACWAABWAACuBJhhBJgRBJVNBJUlAABUAAGqBJfDBJelBJdpBJaTAACgBJcbAACiAADCAAHmAAGqAAACAAAKBJtDBJsNBJrRBJmTAACeBJqbBJpZAACUAAHeAADCAAAKAAA8AABABKQLBKHDBKGRBKFlBJ8hBJ1NAABUBJ3nAABmBJ7ZBJ6bAACiAAFiAAAkBKENBJ_TAACeBKDZBKCbAACUAADCAAAkAAA8AAEEAAAcBKPhBKONBKNRBKMlAABUAAEEAAAcAAGIAABiAAAOBYTXBSWjBOPPBMgDBK3hBKYNAAA8BKiBBKbVAABiBKdLAABABKfTAAG2BKhbAABcAAAuBKkbAABcBKmTAAG2BKwLBKpVAAAOBKvZBKsRAABWBKufAABgAAFWAAAkBK2VBK1ZBK0RAABWAAAKAAFUAAAuBLZNBLGVBK7BAAGIBK9LAAAOBK_bAAHKBLBTAAC4BLFZBLERAABWAAAKAAFUBLIbAAHKBLOBBLLLAAACBLNTAAC4AAAuBLURBLRTAACeBLTZAABWAAAkBLYLBLXfAAHGAAFWAAAKBMNBBLuVBLdLAAAOBLlRBLgTAAHwBLilAACWBLknAAECAAFmBLnTAAHwBLtlBLqnAAECBLsZAABCAABIAABUBL-RBL5LBLybAAHcBL0ZAABWBL2lAACWBL4TAAAsAAFIBL7lAACWBL9ZAABWAAD2BMILBMHlBMCbAAFgBMEZAABCBMGnAAHoAABIAABUBMMlBMLZAABCAAASAABUBMXRBMQlAACWBMWLBMTVAAAOBMVZAABWAAAkAACSBMflBMeLBMbVAAAOBMdZAABCAAAkAAAKAABUBNsBBM9VBMkLAAAOBMmTAAHwBMyRBMplAACWBMxhBMsNAAA8BMuZAABWBMwbAABYAAAgAABwBM8NBM1hAAA8BM7lBM4nAAECBM6ZAABCAACsAABwAAAMBNZLBNKhBNBNAAA8BNDbAAHcBNJRBNGZAABWBNITAAAsAAFMAAAMBNORBNNlAACWAABwBNYlBNRbAAFgBNTZAABCBNXNBNWnAAHoAACsAAAMAABwBNjRBNcZAABWBNiNBNfhAAA8BNhlAACWAABwAADmBNrNBNmhAAA8BNqZBNplAABCAABwAAASAAAMBOCRBNvZAABWBOBVBNyLAAAOBN6TBN3hBN2NAAA8AAACBN5lAACWAABwBOANBN9hAAA8BN_lAACWAABwAAACAAAkBOONBOFhAAA8BONlBOIZAABCBOMVBOLLAAAOAAAKAAAkAABwAAAMBQ7BBPeVBO1DBOUhAABiBOiNBOXLAAACBOZTAAC4BObbAABYBOhZBOenAABKBOgRAADUAAAIAAEsBO0RBOnLBOmlAAEqAADKBOzlBOqZAABCBOsbAABYBOudAAEuBOyTBOxpAAEyAADOAAEsAADKAAAIBPdRBPALBO_NBO6hAAD0BO8ZAAASBO-lAAEqAABwAAAEBPcNBPVhBPEZAAC2BPGbAABYBPIdAAEwBPKrAAD-BPUTBPNpAABGBPPlAABUBPRfAAA4BPTnAAECAAByAAEsBPZZBPYlAABCAABwBPbnAAECAACsAAAEAAAIBQOhBP5DBPsLBPjNAAACBPlbAABcBPpZBPoRAADkAAAIBPrTAAAsAAEsBP4ZBPvbAABcBP3TBP2RBPzNAACeBP1dAADiAADgAAAIAAAuAAE4BQNNBQILBP9bAAEcBQHRBQAZAAC2BQClAABUBQErAAEGBQGTAAAsAAEsAAAIBQMRBQLZAAC2AAE4AAAIAAAEBQsNBQdDBQSLAAACBQcZBQbdBQYbBQXRAACUAAAIBQaTAAC4AAAuAADgAAE4BQhZBQglAABCAABwBQrRBQqLBQplBQmbAAE0BQoTAAAsAAEsAABwAAE4AAAIBQ6RBQ5lBQwZAABCBQ4LBQzbAAE0BQ3DBQ2TAAAsAAEsAAAEAAE4AADKAAAIBR_DBRghBQ_bAABcBRVVBRULBRTRBRENAAD0BRGZAAASBRIdAAAWBRKpAAEmBRMrAABsBROfAABgBRQlAAEqBRSnAABmAAByAAAIAAAGBRfTBReRBRZNAACeBRdZBRcdAADiAAAmAAAkAAAIAADGBR-LBRxVBRsNBRrRBRmbAAEeBRoZAAASBRqTAACeAAEsAAAIBRwRBRvlAAEqAADKAAAIBR1lBR0ZAABCAAAkBR9NBR8bBR7RBR6ZAACUAAAkAAAIAAGWAADKAAAGBSVLBSKVBSJRBSINBSFhAAD0BSHlAAEqAABwAAAEAAAIBSUZBSNlAABCBSThBSSNBSRRAAC2AAAIAAAEAABwAAAkAAAGBWMPBUrBBTsDBSpNBScVAAGIBSeLAAACBSkRBShTAACeBSjbAAHKAAAuBSmTAAC4BSobAAHKAAAuBTThBS2VBStLAAAOBS1lBSwbAABYBSyZAADIBS0nAABmAAIMAACEBTALBS7RBS6lAADWAACEBS9TAAAsBS_rAABsAAIQBTIRBTFTBTEpAACgAACmBTHdAAGOAAF4BTMTBTLpAACgAACmBTSdBTRZBTQrAABsAAIQAAASAAAWBTrRBTgVBTXLAAAOBTZTAAHwBTflBTcZAABWBTebAABYAAIOAACEBToLBTjbAAHcBTlTAAAsBTnZAABWAAIOBTqZAABWAAIKAAGiBUqhBUVNBT8LBTxVAAAOBT7lBT0RAABUBT2bAAGkBT4nAACOBT6ZAAHWAAIMAACEBUEVBUBRBUAlAABUAACEBUDrAAH4AAIQBUIRBUHlAABUAACEBUOTBUNlBUMZAAHWAAASAACEBUUZBUTdBUSlAAHWAACEAAAWAAASBUpRBUeVBUZLAAAOBUbTAAHwBUddAAGOAAFOBUmLBUhbAAHcBUjTAAAsBUlZAABWAAFMBUodAAGOAAEUAAAMAAB0BVxDBVINBU5RBUwZAABWBU4VBUzTAACeBU1LAAAOBU3bAAHKAAFUAAAkBVHLBU8VAAAOBVGlBVFZBVAhAAHWBVCbAAGABVEfAAHGAAFWAAAkAACEAAAKBVohBVbVBVMLAAAOBVaRBVRTBVQpAACgAACmBVZlBVYpBVVZAABWBVXbAACiAAFUAAAqAACEAAAKBVnlBVmZBVfRAABWBVlLBVkpBVjfAAIGAAFWAACmAAAKAAAkAACEBVwRBVvLBVsVAAAOBVuZAABWAAAkAACcAAGiBV_RBV8VBV1LAAAOBV7hBV6NBV5lAABUAACEAAACAAB0BV-ZAABWAAAkBWLNBWKLBWDVAAAOBWJlBWIZBWHhAAHWAAB0AAAkAACEAAAKAAAMBYSRBXVBBXEDBWlNBWcVBWTTAACeBWXhBWWlAABUAACEBWZbAABYBWbZAADUAAEsBWeLAAACBWgTAACeBWkZBWjbAACUAAAuAAE4BXDhBWyVBWxlBWqLAADWBWsbAABYBWuZAADIBWwnAABmAAIMAACEBW2LBW1lAADWAACEBXCZBW7TBW6pAACgAACmBXBbBXAdBW_lAACiAACEAADgAAAuAAE4AAA8BXUNBXThBXKLBXJlAABUAACEBXOVBXNlAABUAACEBXSZBXRlAABUAACEAAE4AAB0AAAEBYRLBX2VBXrNBXmDBXbTAACeBXhhBXeZAAASBXgbAAEeAAEsBXjbAAEeBXlZAAASAAEsBXqhBXplAABUAACEAAB0BX1DBX0hBXxTBXwpAACgAACmBXznAABmAAIYAAA8AAAEBYQlBYFhBX6NAABUBYEDBYDZBYCpBX_TAACgBYBbAACiAADGAACmAAAkAAAEBYPDBYOZBYNNBYKTAACeBYMbAACUAADGAAA8AAAkAAB0AACEAAAGAAAIBd7jBb8PBarDBZsBBYzhBYaLAABABYoVBYdNAAA8BYfbAABYBYhfAAA4BYjnAABmBYnlBYmRAACWAAGgAACABYyRBYrNAAA8BYtTAAG2BYxbBYwZAACkAABQAAAuAAAQBZLNBY2LAAACBZCVBY9RBY6TAACeBY8ZAADUAABQBY_TAAC4BZBfAAA4AAGgBZKRBZFTAACeBZJbBZIZAACUAABQAAAuAAAQBZfRBZYLBZRVBZQZAAASAABQBZTlAACWBZVnAAHoBZXTAAAsAAFmBZalAACWBZeVBZdbAABYAACAAAGMBZnLBZiTAAAsBZmlBZlrAAHqAAE-AABUBZrVBZqfAAA4AAGgAAAQBaqVBaNLBZ6hBZxNAAA8BZzbAAG-BZ5ZBZ2RAAASBZ4fAAG4AAGgAABQBaENBZ_RBZ-ZAAASAABQBaBTAAC4BaDfAAESAAGgBaIRBaHZAAASAABQBaMlBaLZAAGCAABQAABUBaXTBaQhAAG2BaSNAAC4BaWRBaVlAACWAACSAAAKBapbBaoRBahhBacNAAA8BagdBafpAACQAAAqAAAoBandBakNAAE2BampAACQAAAqAAAoAAAKAACIAAAiBblBBbELBa5hBawNAAA8Ba4RBazTAAAsBa3bBa2ZAAC8AABQAAC-AAAMBbDlBa8RAACWBbCZBa_VAAGCBbBrAAHqAAFAAABQAABwBbcVBbRhBbINAAA8BbQRBbNTBbMdAADAAAB-BbPbAABYAAC-AAAMBbblBbURAACWBbaNBbZdBbYfAAA4AAGgAAB-AAAMAABwBbkRBbjNBbghAAA8BbilAACWAABwAAC6AAAQBb7VBbyLBbxZBbqRAAASBbslAAGCBbwhBbvNAAA8AAAMAABwAABQBb2hBb1NAAA8AAACBb6lBb5RAACWAAAKAABwAAAiBdYBBctDBcsRBcVVBcGNBcDbAABYBcFTAACeAADCBcOhBcJbAABYBcNTBcMZAAIIAABQAADCBcQbAABYBcUTBcTdAADAAAB-AADCBcrLBcihBcZNAAACBcfbBcclAACiBceZAAC8AABQBchTAAAsAADCBckNAAACBcqlBcnbAAE0BcpTAAAsAADCAADKAAAOAAAIBdXNBdWRBdDhBc8LBczlAABUBc3VBc2ZAAASAABQBc7bBc6ZAAC8AABQAACABdCVBc_bAABYBdBlAABUAACAAAAOBdVZBdMVBdHbAABYBdLlBdKTAAIIAADCAABwBdULBdPbAAC8BdTlBdSTAAAsAADCAABwAAAOAABQAAAIAAAEBd6VBd5LBduDBdtRBdiNBdfTAACeBdhbAAEeAADCBdqhBdnbBdmdAAAWAAB-BdpZAAASAABQBdsZAAASAABQAAAIBd4RBd3NBd0hBdzZAAASAABQBd2ZAAASAABQAAAEAAAIAAAGAAAiBf9BBfQDBexRBewlBeRhBeCNAABUBeGVBeFZAADIAABQBeILAADWBeQZBePpBeMTAACgBeObAACiAAAuAACmAABQBedVBeUbAABYBeYTBeXZAAIIAABQBecZBebNAADUAAFSAABQBenLBegNAAACBemZBejbAAC8BelTAAAsAAFSAABQBevZBeuNBerTAACeBetbAACUAAAuAAD0AABQAACEBfPlBfChBe5VBe2bAABYBe4nAABmAAFiBfBLBe8nAABmBfAZBe_bAACiAAFiAABKAAAQBfONBfLVBfGTAAC4BfKPBfJfAAA4AAGgAAAIBfNLAAACAAAQAAGiAACEBf8hBfpNBfolBfVRAABUBfdLBfYnAACOBfcZBfbbAAGkAAFiAABKBfnVBfmZBfldBfibAABYBfknAACyAAFiAAB-AABQAAAQAACEBf7RBf6ZBfxVBfubAABYBfwTAAIIAAC-Bf5LBf0bAAC8Bf4lBf3TAAAsAAC-AACAAAC6AABQAAAMAAB0BhNVBgwLBgjDBgERBgDZAAASAABQBgilBgXhBgWZBgNTBgKbAAAuBgMpAACgAACmBgVPBgUfBgRNAAD2BgTpAAIGAACmAAGgAAAIAABQBghNBggZBgbTAAC4BgfPBgefAAESAAGgAAAIAABQAAGiAACEBgvhBgoRBgnZAAASAABQBguZBgtlBgsNAAD2AAAMAACEAABQAAB0BhAhBg_RBg-lBg1NAABUBg9DBg8pBg5TAACgBg7bAACiAACIAACmAAACAACEAAAKBhMNBhLDBhKRBhFTAACeBhJbBhIdAAE2AAAoAACIAAAKAAB0AACcAAAiCU8HB4NFBqMXBkljBikBBhVVAAAiBhzLBhkhBhZNAACcBhbDAAB0BhdRAAAKBhjTBhgbAACIBhidAAAoAAE2AACeBhmRAAAKBholAACEBhyNBhrDAAACBhtpAACmBhxTBhwbAACIAACiAACgAABUBiBDBh2hAAB0Bh-RBh5ZAABQBh7lAACEBh9NAAAMAAD2BiAZAABQAAASBihRBiElAACEBiQhBiHNAAGiBiJZAABQBiPTBiMPAAAIBiOfAAGgAAESAAC4BiSZAABQBicTBiVPAAAIBiXfAAGgBibNBiapAACmAAIGAAD2BigbBifpAACmAACgAAAuBijZAABQAAASBjSDBinhAAB0Bi7NBiqRAAAMBisZAABQBi2VBivLAAC6Bi1bBiylAACABi0TAAC-AAAsAAC8Bi6bBi5TAAC-AAIIAABYBi9lAACEBjRRBjKLBjBVAAAQBjDZAABQBjFdAAB-BjJbBjInAAFiAACyAABYBjQnBjNZAABKBjPbAAFiAAGkAACOAABUBjyRBjVlAACEBjjhBjYNAAGiBjcVBjbLAAAQAAACBjiTBjfPAAAIBjhfAAGgAAA4AAC4BjtVBjmLAAAQBjsnBjpZAABKBjrbAAFiAACiAABmBjxbBjwnAAFiAABmAABYBj0lAACEBkUhBkJVBkALBj5ZAABQBj7NAAD0Bj_TBj-bAAAuAACUAACeBkINBkDZAABQBkHbBkGTAAFSAAAsAAC8AAACBkTbBkQTBkNZAABQBkPNAAFSAADUBkSZAABQAAIIAABYBkkNBkhVBkgLBkZZAABQBkbpAACmBkfTBkebAAAuAACiAACgAADWBkjZAABQAADIAABUBmlPBlKBBkpVAAAiBkrLAAAGBk3DBkuRAAAIBkwNAAAEBk0hBkzZAABQAAASBk2ZAABQAAASBk5RAAAIBlFNBk-hBk9ZAABQAAASBlCbBlBZAABQAAASBlEdAAB-AAAWBlJTBlIbAADCAAEeAACeBl2DBlNNAAAEBlPRAAAIBljhBlSZAABQBlcVBlVLAAAOBlbbBlYlAABwBlaTAADCAAAsAAC8BlibBlflAABwBlhTAADCAAIIAABYBlrLBlmVAAAOBlqbBlplAACAAABUAABYBl1lBlyVBlvbAACABlxZAABQAAC8Bl0ZAABQAAASAABUBl4RAAAIBmQVBl7LAAAOBmFhBmENBl_lAADKBmDbBmCTAADCAAAsAAE0AAACBmPNBmKbBmJTAADCAAAsBmOlBmNZAABQAAC8AACiAAACBmgNBmZhBmYbBmVTAADCBmXdAAB-AADAAABYBmfbBmcTAADCBmeZAABQAAIIAABYBmkbBmjTAADCAACeAABYBn3DBm-BBmpVAAAiBmzLBmwhBmtlAABwBmvRAAAKAACWBmyNAAACAAA8Bm1ZAABQBm9RBm8lBm5hAABwBm7NAAAMAAA8AAGCAAASBngLBnJVBnCRAAAQBnENAAC6BnIhBnHlAABwAACWAAA8BnVhBnMlAABwBnURBnPNAAAMBnRdAAB-BnTfAAGgAAA4AACWBnfNBnYRAAAMBncTBnbbAAC-AABYBnedAAB-AADAAAA8BnshBnjlAABwBnrRBnmZAABQBnqVBnprAAFAAAHqAAGCAACWBn2NBnvRAAAMBn1TBnybAAC-Bn0ZAABQAAC8AAAsAAA8Bo3BBn6VAAAiBoYLBoPTBn-bAACIBoARAAAKBoIhBoDdAAAoBoHNBoGpAAAqAACQAAE2BoONBoLdAAAoBoNpAAAqAACQAAA8BoXhBoWNBoTRAAAKBoVlAACSAACWAAC4AAG2BoshBojNBogRBodlAABUBofZAABQAAGCBoiZAABQAAASBopRBooTBonfAAGgAAESAAC4BorZAABQAAASBo2NBo1bBowZAABQBo0RBozfAAGgAAG4AAASAAG-AAA8BpxhBpaNBpHRBpALBo9VAAAQBo_fAAGgAAA4BpGTBpDlAABUBpFrAAE-AAHqAAAsBpPLBpOlBpLVAAGMBpNbAACAAABYAACWBpXVBpWlBpVnBpUTAAFmAAAsAAHoAACWBpZZAABQAAASBpwLBplVBpeRAAAQBpkTBphbAAAuBpjZAABQAACUAACeBprRBpqTBppfAAGgAAA4AAC4BpvTBpuZAABQAADUAACeAAACBqLLBp-VBp1RAAAQBp9NBp8TBp5bAAAuBp7ZAABQAACkAAG2AAA8BqKNBqJbBqIfBqHnBqElAACABqGRAAGgAACWAABmAAA4AABYAAA8AABABwKjBsVPBqQRAAAIBrOBBqTLAAAGBqvVBqWlAACEBqihBqZDAAB0BqbZAAAkBqdNAAA8BqhTBqgbAADGAACUAACeBquNBqlDAAAEBqnZAAAkBqppAACmBqtTBqsbAADGAACiAACgAABUBq7NBqyDAAAEBq0hAAA8Bq4TBq3nAAIYAABmBq6pAACmAACgBrBDBq-hAAB0BrAlAACEAABUBrNTBrIhBrHbBrGZAAEsAAASAAEeBrMZBrLbAAEsAAEeAAASAACeBrgDBrRNAAAEBrThAAB0BrdLBraVBrXZAAE4BrZlAACEAABUBrclAACEAABUBrflAACEAABUBsANBrjhAAA8Br1VBryLBrnZAAE4BrvTBrqbAAAuBrsdAADgBrulAACEAACiBrxpAACmAACgBr0lAACEAADWBr3lAACEBr_LBr-bBr9ZBr8nAAIMAABmAADIAABYAADWBsKVBsJLBsITBsFZAAE4BsHbAAAuAACUAACeAAACBsUTBsRhBsQbBsPZAAEsAADUAABYBsTlAACEAABUAACeBt3BBsyDBslRBsaNAAAMBscLAAAKBskVBsflAACEBshZAAAkBsjhAAB0AAHWAAAOBspVBsoZAAAkAABWBsxLBsshAAB0BsuNAAACBswlAACEAABUAAAOBtcNBs9hBs2RAAGiBs4LAACcBs8VBs7ZAAAkAABWAAAOBtLVBtAlAACEBtCZAAAkBtKRBtFLAAAKBtHpAACmBtJfAAFWAAIGAABWBtbLBtORAAAKBtYTBtRlAACEBtTpAAAqBtXZBtWbAAFUAACiAABWBtapAACmAACgAAAOBtsRBtfLAAAKBtrVBtilAACEBtkZAAAkBtqhBtpbBtofAAFWAAHGAAGAAAHWAAAOBt2ZBtvVAAAkBt1TBt0LBtzbAAFUAAHKAAAOAACeAABWBu3DBt6hAAB0BuQNBt9RAAAMBuJVBuCLBuBdAAEUAAGOBuIbBuHTBuGZAAFMAABWAAAsAAHcBuPLBuOTBuNdAAFOAAGOAAHwAAAOBuqLBujVBugRBubTBuWZAAASBuYdAAAWBualAACEAAHWBudlAACEBufZAAASAAHWBuilAACEAABUBunRBumrAAIQAAH4BuplAACEAABUBu2VButlAACEBu1RBu0bBuznBuyZAAIMAAHWAACOAAGkAABUAAAOBv7NBvShBu7RAAGiBvHVBvALBu_ZAAIKAABWBvGbBvFTBvEZAAIOAABWAAAsAAHcBvRLBvQTBvLlAACEBvPZBvObAAIOAABYAABWAAHwAAAOBvwVBvnLBvgRBvdTBvYdAAAWBvaZAAASBvcrAAIQAABsBvfpAACmAACgBvkTBvjdAAF4AAGOBvmpAACmAACgBvtRBvsTBvrrAAIQAABsAAAsBvvlAACEAADWBv6LBvzlAACEBv5bBv4ZBv3nAAIMAABmAADIAABYAAAOBwJVBwILBwDRBwCTBwBbAAAuAAHKAAC4BwHTBwGbAAAuAAHKAACeAAACAAGIB0SPBxnBBwkDBwPLAAAGBwbVBwSZAAAkBwalBwVhAABwBwXNAAAEBwZRAAAIAAC2AABCBwdRAAAIBwfNAAAEBwjhBwilAABwAAEqAAD0BxEhBwnLAAAGBw1VBwylBwrNAADKBwtbAAGWBwvRAAAIBwxZAAAkAACUBw0ZAAAkAABCBw7NBw4RAAAIBw6lAADKAAEqBw9RAAAIBxDbBxCZBxBTAAEsAACeAAASAAEeBxmbBxRVBxITAADGBxKRAAAIBxQNBxNZAAAkBxPdAAAmAADiAACeBxTLAAAGBxVRAAAIBxlNBxkZBxjdBxipBxhrBxgfBxflBxenAAByAABmAAEqAABgAABsAAEmAAAWAAASAAD0AABcBzFVByWhBx5NBxsRAAAIBxulAADKBx4ZBxxLAAE4Bx3bBx0DAAAEBx2TAAEsAAAsAAE0AABCByJDByGZBx9RAAAIBx_LAAE4ByBlAABwByFbByETAAEsAAAsAAE0ByIlAABwAABCByVLByMZAAE4ByOdAADgBySbByRTAAAuAAC4ByURAAAIAACUAAACBysDByZNAAAEByfLBycRAAAIByeZAAE4AAC2ByrbByiRAAAIByqZByplByorBynTAAEsAAAsAAEGAABUAAC2AAEcBy6LByvZAAE4By5bByyTAAAuBy0RAAAIBy4NBy3dAADgAADiAACeAABcBzENBzDbBzAZBy_TAAEsAAAsBzCRAAAIAADkAABcAAACBzvDBzIRAAAIBzmLBzLNAAAEBzThBzQZBzPnAACsAAECBzSlAABwAABCBzlZBzkbBzjdBzirBzZTAAEsBzhpBzglBzffBzenAAByAAECAAA4AABUAABGAAD-AAEwAABYAAC2BzoNAAAEBzuhBztZBzslAABwAAEqAAASAAD0B0RhB0ENBzzRAAAIB0BLBz2lAADKB0AZBz_bBz-dBz7TAAEsBz9pAADOAAEyAAEuAABYAABCB0DlAADKAAEqB0QLB0PTB0ObB0JZAAEsB0NnB0MRAAAIAADUAABKAABYAAC4AAACAABiB2CDB03BB0iRB0XNAAAMB0hhB0alAABwB0gZB0dVAAAkB0fLAAAKAAAOAABCAAA8B02ZB0lVAAAkB01LB0uTB0pNAAACB0thB0slAABwAACWAAA8B0yhB0xlAABwAACWB00NAAACAAA8AAAOAABWB1nVB1MLB1DRB08NAAAMB1ChB0_ZAAASB1BlAABwAABCAAA8B1LZB1GNAADmB1KhB1JlAABwAACWAAA8AABWB1chB1ZRB1QlAABwB1YbB1XZB1UNAAAMB1WnAACsAAHoAABCAAFgB1blAABwAACWB1mNB1lbB1gRAAAMB1kZB1jTAAFMAAAsAABWAAHcAAA8B2BLB2ATB11RB1sNAAAMB10hB1vlAABwB1znB1yZAACsAABCAAECAAA8B1_lB14hAABwB1-NB19ZB18bAAAgAABYAABWAAA8AACWAAHwAAAOB3shB3LNB2YBB2PRB2IlAABUB2KLAAAKB2OVB2NZAAAkAABCAAAOB2XlB2SLAACSB2WVB2VZAAAkAABWAAAOAACWB24VB2pRB2gLB2dlAABUB2fZAAASAABCB2ilAABUB2obB2nZB2mnAABIAAHoAABCAAFgB2vLB2ulB2tZAAD2AABWAACWB23bB22ZB21lB20TAAFIAAAsAACWAABWAAHcB3KLB3DRB3CTB29lAABUB3BnB3AZAABIAABCAAECAAHwB3JTB3IlB3HnAAFmAAECAACWAAHwAAAOB3fVB3ebB3ZBB3URB3RLAAAKB3TfAAFWAAHGB3YTB3XZAAAkAABWAACeB3dLB3cTAAAuAAC4AAACAAHKB3rBB3qLB3pbB3oTB3lZAAFUB3nRAAAKAABWAAC4AAHKAAAOAAGIB4MNB4DBB4CbB4BTB34LB3zVAAAuB31ZAAFUB33RAAAKAABWB4AVB37ZAAAkB3_RB3-fAAFWAABgAABWAAAOAAG2AABcB4LVB4KLB4JTB4IbAAAuAABcAAG2AABAAABiAAA8CI5jCBmXB8lPB6UBB41VB4ULAAAOB4eDB4XhAABiB4ZNAAGIB4bRAAAcB4dlAAEEAABUB4gRAAAcB4ilAAEEB4shB4lNAAA8B4rTB4oZAAAkB4qbAADCAACUAACeB40NB4znB4wZAAAkB4ybAAFiAACiAABmAABUB5VLB5EhB45DAABAB47NAAA8B49RAAAKB5DTB5AbAADCB5CZAAHeAACUAACeB5GRAAAKB5SNB5JDAAACB5LlAAGqB5NpAAHmB5RTB5QbAADCAACiAACgB5UlAAGqAABUB5pDB5gRB5ZhAACuB5bZAABWB5dlAACWB5fNAAAMAAD2B5oZB5jhAADsB5lNAAHEB5nlAABCAABUAAASB59RB5yhB5tNAAA8B5xTB5wbAADCAAEeAAC4B50lAACWB54TB53nAAIYAABmB58bB57nAAFiAABmAAAuB6PNB6AhAAA8B6ITB6DbAADCB6HZB6GnAABKAABmAAASB6OZB6NbB6MnAABKAABmAAAuAAASB6TTB6SbAADCAAEeAACeB7mDB6phB6YRAACuB6aZAADsB6kVB6dNAAA8B6fLAAAOB6jbB6iTAADCAAAsAAC8B6oTB6nbAADCAABYAAIIB6_NB64VB6tLAAAOB6vZAAHEB6xlAAG0B6zRAAAMB63bB62TAADCAAAsAAC8B66dAAHIB6-TB69bAADCAABYAADAB7XRB7OLB7DVAAAOB7FlAACWB7LnB7IZAABKB7KbAAFiAABYB7NdAAGOAACyB7QlAACWB7WnB7TZAABKB7VTAAIYAAAsAACOB7llB7aZAABCB7gLB7dVAAAOB7fbAAFgAABYB7kVB7jbAAFgAAC8AAASAABUB8ERB7zhB7qNAAA8B7uVB7tLAAAOAAACB7yTB7xbAADCAABYAAC4B79VB72LAAAOB74lAACWB78nB77TAAIYAAAsAABmB7_lAACWB8DbB8CnAAFiAABmAABYB8cNB8HhAAA8B8RVB8KLAAAOB8QlB8NZAABCB8PbAAFgAAC8AADWB8bbB8UTAADCB8aZB8XlAABCB8ZnAABKAABmAAIIAABYB8kTB8fbAADCB8jVB8iLAAAOAAACAABYAACeB-jhB9oBB9FDB8qVAABiB82LB8tNAAACB8vZAADsB8xRAAAKB81TB80bAABoAAAwAABqB84ZAADsB9ERB87NAAAMB9DbB8-lAABwB9CTB9BfAAFkAADeAACwAADaAAASB9nNB9QRB9JVAAFYB9LLAAAKB9PbB9OTAAFSAACwAADaB9YLB9XTB9UbAAFSB9WZAAD4AAAwAABqB9iVB9blAAEEB9dZAAAkB9hTB9gbAAFSAAAwAABqB9mTB9lbAAFSAADaAABqAAAEB-ODB97RB9sNAAAMB9wVB9vLAAFeAAAGB96TB9zZAADsB95bB92lAABwB94fAAFkAAA4AABYAACwB-FVB9-ZAADsB-ELB-DTB-CbAAAuAAAwAABqAAAGB-NTB-MbB-JZAADsB-LdAABuAADuAABYAABqB-iNB-ZRB-UVB-TLAAD0AAAGB-YTB-XbAAFSAABYAACwB-hTB-cbAAFSB-gVB-fLAAD0AAAGAABYAABqAAAECAJBB_MVB-7RB-oLAAAKB-qlAAEEB-0DB-tNAAAMB-znB-wZAAAkB-yrAAFaAADSAAC0B-6NB-3pAAEAB-5fAAFWAAIGAAAEB_JNB_GDB_FTB_ALAAACB_CZAAAkB_EbAAFQAAAwAABqB_IlAAEEAADyB_LlAAEEAABUB_sNB_dLB_QDAAACB_cTB_ZlB_UbAAAYB_WZAABCB_YRAAAKAAAwB_bRAAAKAADyAACwB_rTB_mDB_lbB_iZAAFMB_kRAAAMAAASAADaB_qbB_pnAAFiAABmAADaAACwCAIDB_5LB_wRAAAKB_4TB_3lB_0ZAABCB_2bAAAYAAAwAABUAABqCABlB_8ZAABCCAARB__bAAFgAADaAAASCAHnCAGRCAFbAAFiAADaAABUAAC0AAAECBBNCAqVCApLCAWDCAPRAAAMCAVTCASZAADmCAUbAAAuAAAwAABqCAgRCAZlAAEqCAfTCAcZAAASCAebAAAuAACiAACwCAoTCAjbAAAuCAnZCAmlAABCAACiAAAwAABqAAAGCBATCA1DCA0bCAvlAAAgCAxdAAFOCAzRAAAMAADuAABYCA7lCA4ZAABCCA6bAAFgAABYCA_bCA-nAAFiAABmAABYAACwCBlDCBkLCBdVCBURCBHlAAEqCBTnCBSTCBLZAAASCBNbAAAuCBPdAAAWCBRrAAFcAADSAACwAAC0CBcTCBbnCBYZAABKCBabAAAuAAAwAADQAABqCBjTCBinCBhbAAFiAABYAADQAACwAAAGAAAECGgPCEPDCC-BCB3LCBshAABACBuNAAACCBwRAAAKCB0TCBzlAAGqAABUCB2lAAGqAABUCCXRCB6hAACuCB8NAAAMCCKVCB_lAACWCCBZAAAkCCJbCCEdAAAmCCITCCHfAAFWAAB6AABSAAAyCCWnCCNTAAIYCCVbCCUdCCRZAACMCCTlAACWAAD2AABSAAAuAAIECCvVCCihCCblAABwCCdZAAAkCChTCCgbAAHaAAAyAAGUCCqNCCnTCCmbAAFQAAB4CCpZAAAkAAGUCCulCCtbAAGWAAB4AABUCC9TCC2NCCzlAAG0CC1dAAFOAAAWCC6hCC5dAAIWAAAWCC8nAAIYAAIEAAH-CEOVCDpLCDMhCDDNAAA8CDFZAAG8CDHRAACuCDLTCDKbAAAuAAAyAAGUCDWNCDPZAADmCDTTCDSbAAAuAAAyCDVRAAAMAAGUCDgRCDZZAAASCDfbCDcTAAAuCDedAAAWAABSAAAyCDkTCDjbAAAuAAB4CDoZCDnlAAGCAABUAAGUCENTCD4NCDthAAA8CD3bCDwlAAAgCDyRAAAMCD0dAAFOCD2nAAIYAAB2AAB4CEEhCD7RAACuCEDbCD-lAABwCEAnAAIYCECdAAIWAAB2AAB4CEKlCEHRAACWCEJbAAIUAAB4CEMnAAIYAACOAAAsAAAiCFpBCEwhCETNAAA8CEvTCEiLCEhbCEYlAAAYCEaVAAAuCEcpAAAqCEeRAAAKCEgZAAFUAAA-AAB4CEuVCEtbCEmlAAGWCEqRCEpfAAFWAAB6CEsZAAAkAAA-AAB4AAC6AAC4CFClCEzLAAGqCE5VCE2RAACWCE4bAAGWAAB4CE7RAACWCFBNCFATCE_bAAIUAAB4AAH-AAC6CFobCFVRCFGLAAAKCFUnCFJTAAIYCFNVCFMZAAAkAABOCFTNCFSdCFRpAACQAACgAABSAAC4AABmCFnNCFiLCFbTCFaZAAFUAABOCFhZCFgdCFfpAAHmAACgAABSAABOCFmVCFlZAAAkAABOAAICAABUAAB4CGfVCGETCFzhCFuNAAA8CFyLCFxbAAAuAAB4AAACCF9lCF6LCF3ZAAGCCF5bAAAuAAAyCF8nAAIYAABmCGDbCGALAAAuCGCnAAIYAABmAAB4CGIhCGHNAAA8AAC4CGeLCGRRCGMlAACWCGQbCGPZAAASAABOAAB4CGdNCGcZCGVlAAGCCGbbCGadCGZpAAISAACgAABSAAB4AAGUAACeAAAsAAAiCIMBCHTDCHSTCG5LCGmNAAACCGwhCGpRAAAKCGvZCGsVAAAkCGubAAFUAAB4AABWCGyRAAAKCG4ZCG1VAAAkCG3bAAFUAAB4AABWCHRVCG-NCG9bAAFQAAB4CHKhCHBZAAAkCHJbCHElAABwCHIRCHHfAAFWAAB6AABWAAAyCHORCHNfAAFWAAB6CHQZAAAkAABWAAAOAACwCILNCH0hCHlRCHYLAAAKCHkVCHjbCHclAABUCHedAAAmCHiTCHhfAAFWAAB6AABSAAB4AAAOCHzTCHuLCHtbCHqlAAAYCHsdAAAoAAGOAAB4CHyVCHxZAAAkAABWAAAOAABqCIARCH_bCH8VCH5LAAAKCH7fAAFWAAB6CH-LAAAKAAAOAAB4CIKTCIJZCIEVAAAkCIILCIHbAAFUAAB4AAAOAABWAABqAAAECI4VCI3LCImDCIlTCIYNCITdAAEUCIVZAADmCIXRAAAMAABWCIchCIbbAAAuAAB4CIgRCIfbAAAuAAB4CIkZCIjnAAFCAADQAABWAACwCI2TCIxhCIwNCItRCIsbAAAuAAB4CIvbAAAuAAB4AAAECI1NCI0bAAAuAAB4AAAEAACwAAAGAAAiCQzXCNuPCLdBCKMDCJLNCJAVAAGICJCLAAACCJERAAAMCJITCJHZAAHEAAASCJKdAAHIAAAWCJdRCJOVAAAcCJQLAAAKCJYhCJXnCJUZAABWCJWrAAFAAACqAACoCJcbCJbTAADCAAF0AAH8CJ5hCJglAABwCJoLCJnTCJkVAAAOCJmbAADCAAGcAAGSCJyVCJxnCJsZAAAkCJwTCJvbAADCAAGcAAGSAAB8CJ4TCJ3nCJ2ZAACsAAASAAB8AAGSCKLTCKALCJ9bAADCCJ_ZAAHeAAGeCKIVCKDbAADCCKHlCKGZAAAkAAGeAABUCKKbAADCAAH8AAF0CKkRCKPVAAAcCKjhCKSLAAAKCKeNCKVlAABUCKdnCKcbCKZZAABICKbrAAE-AACqAAGcAAB8CKiTCKhbAADCAAEeAAC4AAB0CLINCLHhCKwLCKplAACSCKvTCKsVAAAOCKubAADCAAGcAAGSCK6VCKzlAAGaCK5nCK4TCK3bAADCAAGcAAGSAAB8CLCTCK_lCK-ZAAHWAAASCLBbAADCAAGcCLGlCLFZAAHWAAASAAGSAAB0CLchCLbTCLQLCLNbAADCCLPdAAAoAAE2CLYVCLTbAADCCLXlCLWZAAAkAACUAAGcCLabAADCAAEeAACeAAB0CMpDCL8VCLhLAAAOCLtNCLkRAAAMCLslCLrTCLobAAAgCLqZAAHEAAC8AAAsAAGQCL7hCL4RCLxlAABwCL3nCL0ZAABWCL2rAAFAAACqAAB8CL6lAABwAAGQAACcCMglCMHNCMARAAAMCMCZAAHECMGTCMFbAAAgAABYAAIICMJhAABwCMfLCMSRCMNZAABWCMRTCMQbAADCAABYAAF0CMaZCMZrCMYTCMXbAADCAABYAAF0AACqCMeTCMdbAADCAABYAAF0AACcCMobCMlRCMkdAAGOAAHMCMnTAADCAAGSAABYCNFVCMsLAAAOCNEhCM5RCM4NCMxlAABUCM3nCM0ZAABICM2rAAE-AACqAAB8AAACCNDlCNCNCNBTCM-bAADCCNAZAAHWAAC8AAAsAAACAAGQAAB0CNthCNWRCNRNCNKlAABUCNQbCNPnCNOZAABIAAFyAAB8AABYCNVTCNUbAADCAABYAAC4CNolCNhNCNaZAAHWCNgLCNfTCNebAADCAABYAAIIAAASCNnTCNmZCNlbAADCAABYAADUAACeCNsbCNrTAADCAAGSAABYAAB0CPOBCOhDCOKRCNzNAAAMCOJhCN2LAAAKCOAVCN5lAABwCN_nCN8ZAAAkCN-rAAFAAACqAAB8COITCODlAABwCOHnCOGZAACsAAGCAAB8AACwAAA8COgTCObNCOOLAAACCOWVCOVlCOSbAAAgCOUZAAAkAAAwAACWCOalCOZbAAAgAADaAACWCOfhCOelAABwAACWAAA8AABqCPNhCPMNCO5RCOmLAAAKCOwVCOplAABUCOvnCOsZAAAkCOurAAE-AACqAAB8CO4TCOzlAABUCO3nCO2ZAABIAAGCAAB8AACwCPLTCO-LCO9lAACSAACWCPEVCPDlCPCnAAFmAACoAACWCPKlCPJZCPIbAAFIAADaAAASAACWAABqAAAEAAB0CQyLCQDDCPsVCPrTCPcNCPVRAAAMCPblCPYbAAAgCPaZAADmAAAwAACWCPqhCPnRCPmnCPhZAAASCPjdAAAWCPlrAAFAAACqAACoCPplAABwAACWAAA8AACwCQCTCP1lCPwhAABwCP0NCPzbAAAgAABYAAA8CQBnCQARCP5NAAAMCP_bCP-hCP9ZAACsAAFyAAA8AABYAACWAAB8AACwCQxhCQeVCQTRCQSNCQRTCQKlAABUCQQnCQNZAAASCQPbAAAuAAGcAAB8AACwAAAECQdTCQcNCQblCQYbAAAuCQaZAAD2AAAwAACWAAAEAABqCQwNCQnlCQiRAABUCQmTCQlnAAFmAACoAABqCQvRCQubCQtnCQsZAABIAAFyAAB8AABYAACWAAAEAAB0AAAGCTFBCR6DCRflCQ4hAABwCRINCQ9TCQ8bAAAgAAB4CQ_RAAAMCRHPCREVCRDZAAAkAAGUCRGLAAACAAH-AABqCRURCRRVCRQTCRNLAAAKCRPbAAGWAAB4AAF0CRTLAAAKAAD0CReZCRdTCRYVAAAkCRcLCRbbAAAYAAB4AAD0AAF0AAC2CRvRCRubCRjNAAAMCRtnCRsZCRnLAAAKCRphAACsCRrVAAAkAAD0AABCAAB8AAB4CR5ZCR4TCRzVAAAkCR3LCR2bAAFUAAB4AAEqAAGSAABCCTEhCStNCSUlCR_RAABUCSLTCSCLAACSCSGVCSFbAAFIAAB4CSKPCSJbAAFIAAB4AAAOCSTPCSQVCSPZAAAkAAGUCSSLAACSAAH-AABqCSeRCSdbCScnCSZLAAAKCSbZAABIAABCAAB8AAB4CSsPCSrbCSmLCSlTCSkZAAFUAABCAAGSCSqVCSpZAAAkAABCAAEqAAB4AACWCTDPCTCbCS5VCS4TCSzLAAAuCS1lAAGWCS3ZAAAkAABCAAC4CTBLCTATCS9ZAAFUCS_lAAAYAABCAAC4AAC6AAB4AAAEAAB0CU7VCUADCTnLCTaZCTPTCTMNAADmCTOnAAFCAACoCTRRAAASCTZlCTYPCTVhAABwCTXNAADmAAF0AABqAAGSCTmbCTdTAAAuCTlRCTgNAAAMCTkhCTjlAABwAABCAAF0AAGUAAAyCT_PCTylCTrhAABwCTxNCTwTCTvbAAAgAAB4AAAsAACcCT-bCT9nCT8RCT3NAAAMCT7hCT6ZAACsAABCAACcAAGQAAB8AAB4AAAGCU6hCUlPCUkbCUTTCUGLAAAuCUKlCUJNAAFIAAACCUSRCURnCUQNCUPZAABIAABCAAACAAB8AAGQCUbRCUaLCUXZAAASCUZdAAAWAABSAAAsCUjNCUilCUhZCUgLAAD2AAAsAAGUAAGSAACeAAB4CU5NCU4LCUxRCUqlAABUCUwbCUvnCUuZAAASAABCAAB8AAB4CU3TCU2lCU1ZAAD2AABWAACWAABqAAAGAAAEAAB0AAAiCzOFCj7BCcODCZvRCWmjCVZlCVEhAAB0CVMVCVHLAAGQCVJZAAFyCVLbAAHOAAAACVOLAAGQCVQPAACWCVYXCVTZAABCCVXTCVWbAAFgAAAAAADqAAAOCVrZCVgNCVdXAAA-CVfnAAHuAAA0CVqnCVjPAACMCVlVAAHSCVnXAABKCVpLAAHCAAAOAAA0CWBLCVuPAAAGCWAbCV3XCVyVAAAiCV0TAACICV2pAAHAAADoCV5NAAACCV_TCV8VAAAuCV-hAAB0AAHWAAHUAAAACWlbCWcTCWLPCWGNAAAECWIVAADGCWKhAAB0AAD2CWTNCWOXAAC-CWQpAAHsCWSVAAFQAAAOCWZXCWWVAAAiCWYhAAB0AAD2CWbhAAB0AAHWCWkVCWjpCWgPAACQCWiXAAAiAAHUAADoAADqAAAACXwXCW9PCWqVAAAiCW2hCWtlAADyCWvZAABWCW1bCWyTAADCCW0LAAAGAADqAAAACW4dAAGOCW8TCW7bAADCAABaAADwCXflCXKhCXBNAABUCXDVAAAiCXFdAAGmCXJTCXIbAAGoAABaAADwCXeNCXNVAAAiCXXTCXQbAAC-CXWdCXTLAAACCXVZAAA-AAAAAABaCXddCXaZAAA-CXcLAAACAADqAADwAAA8CXvTCXiVAAAiCXubCXlNAAC-CXnLAACICXtZCXshCXrnAABMAAA0AAA8AAGCAAAUAAGsCZAlCYFhCX0NAABUCX2PAADyCX8ZCX5VAADICX7LAADWAAAOCYETCX_LAADWCYDbCYCVAAE6AAAOAAAAAAHUCYfPCYUdCYJVAADuCYLLAAAGCYPZCYONAAAEAAD0CYTTCYSNAAAEAAD0AADqCYebCYdTCYYVAADGCYaLAAAGCYcNAAAEAAD0AADwAABaCYxTCYsVCYlbCYkNAAE8AAA8CYrZCYoLAAASCYqNAADUAAA8AAAACYwLCYvNAAACAAA8AAAOCY_ZCY-bCY9NCY2VAADUCY8dCY7pCY6LAAACAAAOAADoAADwAAA8AADCAAHUCZubCZtZCZUPCZJVCZGTAADGCZIdAADuAADwCZTdCZMNAAAECZQhCZPnAAD8AAA0CZSLAAAGAAD0AAEuCZsTCZhVCZYLAAASCZaNAADUCZgdCZfhCZenAADMAAA0AAA8AAEuCZrLCZkNAAACCZqdCZphCZonAADYAAA0AAA8AAEuAAAOAAGsAABCAAAUCatjCaGVCZzXAAAiCaFTCZ-PCZ3bAADGCZ9ZCZ6nAAFECZ8lAAFyAAAUAAAACaEZCaBlAAFyCaDnAAHSAAA0AABWAACKCaYLCaJhAAB0CaLNAAACCaXTCaWlCaTXCaQbAACICaSdAAEuAABaCaVnAAFqAAEkAABUAACKCasTCarbCaiXCadhAAB0CafNAAC-CahlAAFgAABUCaqPCalNAAAECanhAAB0CaplAAIUAABUAAAOAAFGAACKCbdPCa4XCa3TCaybAADCCa0LAAAGCa2VAAAiAAFGAACKCa6LAAAGCbIVCa_bCa-TAADGAACKCbHlCbGZCbFTCbEnAAFEAAFiAACKAAAAAAAUCbcbCbbZCbadCbZpCbONAAAECbYhCbXrCbWlCbVfCbUnAAByAAEoAAEiAAEqAAEgAAD0AAEmAAAWAAASAAFGCbxXCbwTCbvlCbmhCbjbAAGoCblZAABOAAAACbuNCbpLAAACCbrVAAAiCbtbAAC-AAFGAAA8AACWAACKCcNZCcMlCcLTCcAVCb3hAADICb_NCb-dCb7LAAACCb9nAAFwAAHYAAGOAAA8CcKLCcDNAAACCcJhCcIdCcHnAAFoAAHYAAGOAAA8AAAOAACKAACWAABWCg8hCeXNCdURCcrjCcUlAABUCcgXCcXZAAC2CcZLAACcCcfbCccTAAFSCcedAAEwAADwAAAACcipAABGCckPAAA8CcqTCcnLAACcCcprAAE-AAA6AADoCctlAABUCdBXCc2PCcxdAAGOCc1bCc0TAADCAADwAAAUCdATCc_bCc6LAACICc8pAABGCc-rAAE-AAA6AAAUAAGsCdTbCdSZCdRdCdMVCdHLAAASCdJPAADuCdLnAABIAAA0CdOpAABGCdQnAABIAAA0AAEuAABCAAAUCeWTCdvjCdmbCdZXAAFSCdhVCdclAAFICdePAAA8CdgZAAF2AABWCdjPAAA8CdlLAACcAAAOCdoLAACcCduVCdtZCdslAAFyAAAUAAAAAAFGCd_XCd2bCdzPAADCCd1lAAFIAACWCd-lCd7LCd6ZAAFuAAAACd9VAAAiAAFGAAAUCeNlCeKPCeDbAAFICeFLAAAGCeJVCeInAAFmAAFiAAFGCeMnAAFmAAHYCeVPCeUbCeRVAADGCeTLAAAGAAEqAAAUAACWAACKCg7TCfEPCehVCecbAADGCegRCefdAADuAABaAAAMCejLAAAGCfDRCeujCetbCeoXAADCCeqlAACWCesnAAIYAAA0AAEeCeyXCexbAADCAAEeCfCbCfBZCfAdCe_pCe-lCe9fCe8nCe7rAAByAAEQAAEYAAESAAEaAAEWAAEUAADmAAEeAAAMCf2XCfbjCfIVAAAiCfQLCfLbAACICfPRCfOlAAGQAAAUAAAMCfabCfZZCfYdCfVlAABCCfXnAABKAAA0AAEUAADmAAEeCf1RCfiLCffdAAFsCfhbAACIAABaCfkVAAAiCf0ZCfzdCfylCfxpCfwbCfvfCfunCftrAAByAAGuAAGyAAESAAEeAAGwAAG0AAEUAADmAAAMCgUjCgTdCgGVCgFZCf8lAAFyCf-LAAF4CgERCgDbCgCnAAHSAAA0AAAUAAAMAAHECgSLCgRRCgQZCgLlAAGQCgPbCgOnAAHCAAA0AAAUAAHEAAAMAAAOAAHICg6RCg5bCgoLCgndCgaVAAAWCgmZCglpCgklCgjfCginCghrAAByAAGuAAGyAAHGAAG0AAGwAAHEAAHICg4VCg3dCg2ZCg1pCg0lCgzfCgynCgxrAAByAAGuAAGyAAHGAAG0AAGwAAHEAAHIAAAOAAHKAAAMAAC4CjCRChfjChelChHVChCZAAFyChEdAAHMChGbAAHOAAAAChJLAAGQChTTChMPAACWChSXChPZAABCChRbAAFgAAAAAAAOChddChcpChbZChYXAABCChaPAACQAAAOAADqAABeAADwAABwCiHXChqPChnTChkbAADCChmdAAGOAABaChpdAAGOAADwCiGTChxLChubAACIChwdAAFsAABaChzVAAAiCiFNCiEZCiDbCiCfCiBrCiAlCh_dCh-nCh9pAAByAABeAABmAAG6AABwAABsAAG4AAG-AAG8AAA8AAG2CifPCiebCiddCiMVAADuCicpCibZCiQLAAAGCiaNCiZlCiYfCiXnCiWrAAByAABsAABmAABgAABwAAD0AADsAABeAABuAABcCjBNCjATCi_bCi-ZCi9dCiyLCinVAAASCixpCiwlCivfCiunCitrAAByAABsAABmAABgAABwAABeCi8fCi7lCi6pCi5nCi4rAAByAABsAABmAABeAABwAABgAABuAADsAABcAAG2AAA8Cj6NCjfjCjelCjdTCjMVCjJbAAHOCjLZAAFyAAAACjcrCjTXCjQbAAFgCjSZAABCAAAACjXLCjWnAAFqAABmCjbPCjabAAIUAAFGAAAOAABsAACKAABwCj5PCjuXCjtTCjkbAADCCjsrCjrlCjoLAAAGCjqVAAAiAAFGAAAUAABsAACKCj4bCj3fCj2TCjzVAADGCj1LAAAGAAFeAACKAABgAABcAACuAAAMCrNVCmsLCmBRCk0DCkVXCkMjCkDlAAEqCkFZAAASCkHpAAEmCkLbCkKTAAAuAADoAAAACkOdAAAWCkQPAAAOCkUTCkTbAAAuAABaAADwCkpjCkiPCkZlAACWCkbpAACQCkddAAAWCkhTCkgnAAIYAAA0AADoCkkdAAAWCkoTCknbAAAuAABaAADwCkrdAAAWCkzlCkuZAAASCkybCkxTAAAuAADwAAAAAAEuClihClJNCk4lAABUClCjCk7XAAD0Ck9dAAAWClBbClATAAAuAADwAAAUClEdAAAWClIbClHTAAAuAADwAAAUClhTClWPClNdAAAWClTjClQZAAASClSbAAAuAAAAClVbAAAuAABaClYdAAAWClgXCldjClcbAAAuAABaClfbAAAuAABaAAHIAAC4CluTClldAAAWClpjClobAAAuAABaCltXClsbAAAuAABaAABuCl6jCl5pClyXAAEmCl0PAACQCl4NCl3dAAAWAADwAAC4AABeCl-XCl9PAAAOAAG2CmAdAAAWAABuCmJDCmITCmFbAAAuCmHdAAF4AABaAACKCmVhCmUTCmNbAAAuCmTNCmSlCmRZAAD2AAAAAAAUAAAMAACKCmrNCmqTCmZbAAAuCmljCmklCmjZCmirCmfXAABCCmhdAAF4AABaAABsAAAAAAAUCmpXCmoPAAAOAACuAABcAACKAAAMCpgDCpfRCngPCnDhCmylAADyCnCTCm1jAAB0Cm5XCm4bAADCAAAUCnBbCm8pAAD6CnAZCm_nAAD8AAA0AABCAAAUAAAsCnFNAAAECnfTCnelCnJjAACWCnPXCnMdAAGOCnObAADCAABaCndZCncdCnbpCnabCnZfCnYnCnXrAAByAAEGAAEOAAEIAAEcAAEMAAEKAAD4AACSAAAsCogjCn5XCnsNCnlhAAB0CnrTCnoZAAA-CnqbAAC-AAAAAAAsCn2lCnvhAAB0CnxdAAEuCn1TCn0bAAFgAABaAAAoCn4hAAB0AACSCofTCoMNCn9hAAB0CoLbCoKdCoBpAAHsCoJfCoIZCoFlAAH2CoHnAAHuAAA0AAHeAAA2AAHgAAHcCoOhAAB0CoelCoddCocpCobZCoabCoZfCoYnCoXrAAByAAEGAAEOAAHiAAHcAAHeAAEMAAHgAACSAAAsCpeTCo5XCouNCotlComhAABUCospCopbAAC-CorZAAA-AAAAAAHmAAGqCo4hCo3lCoydAAGmCo2rCo1bAAGoAABaAABkAAGqAAA8CpdlCpMNCpLpCo-hAABGCpKbCpJdCpIZCpHfCpGnCpFrAAByAAHqAAHoAAHiAAHeAAHgAAHcAAHmCpchCpbpCpabCpZdCpYZCpXfCpWnCpVrAAByAAHqAAHoAAHiAAHeAAHgAAHcAAHmAAA8AAGqAAAsAAAKCqOhCqNTCqMRCp3PCp2NCpnjAAA8CpplAABUCptXCpsbAADCAAAUCp1bCp0ZCpzdCpynAABIAAA0AAEuAABCAAAUAAACCqLNCp6lAABUCqKjCp_XCp-bAAFSAAAUCqJbCqIdCqDpAABGCqHfCqGrAAE-AAA6AAA2AAHgAAAUAAGqAAACAAAKAAAsCrMNCrLTCrKRCqvPCqWjCqVlAACWAABwCqeXCqZbAADCCqdlCqcdAAGOAABaAAAUCqubCqtZCqsdCqrpCqqlCqpfCqonCqnrAAByAABsAABmAABgAABwAABeAABuAADsAABcCrJjCq4XCq3lCq0ZAABCCq2bAAFgAAAAAABwCrIbCrHfCrGnCrFrCrEZCrDdCrClCrBpAAByAABeAABwAAHgAAHeAABsAABmAAHiAAHcAABAAAAKAAAsAAACCxvLCugDCtRRCtQdCrzXCrelCrVjAAEuCrXhAAGmCrZPAAGOCrdZCrcNAAA-AAA8AAAkCrybCrhPAAGOCrljCrknAAFiAAA0CrxTCroNAAC-CrwfCrvZCruhCrtnAABMAAA0AAA8AAAkAAA4AAGsAAAUCsjjCsAPCr3lAACWCr5pAACQCr_bCr-nCr9ZAACMAAAkAAA0AAAUCsQNCsDlAAH2CsPbCsGpAAHsCsOTCsNfCsMZCsLnAAHuAAA0AAAkAAA2AADoAAAUCsShAAB0CsilCshTCsgpCsfZCsebCsdfCscnCsbrAAByAAH4AAH0AAA4AABYAAAkAAHyAAHwAAGaCtPlCtOpCszPCsohAADyCsybCsxZCswfCsvnCsurAAByAAD-AAECAAA4AAAkAABYCtNTCtCNCs3hAABGCtBZCtAbCs_fCs-nCs9rAAByAAD-AAECAAA4AABYAAAkCtMnCtLZCtKrCtJbCtIfAAByAAA4AABYAAD-AAAkAAECAAHwAAEAAAEEAAAmCt7XCt6dCtrlCtWjAAEuCtYhAAGmCtqfCtfNCteTCtdbAAC-AABYAACKCtpZCtopCtnrCtmnCtlbAAByAABYAAEkAAEgAABGAAAkAAA4Ct5bCt4fCt3TCtwNAAC-Ct2hCtzjAAB0Ct1PAADCAACWAABUAACKAAA4AAAUAAAmCuNjCuMPCuLdCuKfCuJTCuIbCuDNAAAECuFhAAB0CuHnAAIYAAEkAABYAACKAAA4AAAmAAAcCufPCuedCudlCucpCubrCuafCuZZCuYnCuXbAAByAABYAAECAAAkAAA4AAD-AAEAAAEEAAAmAAAcCwYhCvdNCvGRCvFdCumlAABUCu2jCu1bCuqXAAEwCuspAABGCu0fCuvPAAA8CuzTCuyrAAE-AAA6AADoAAA2AAAUCvEXCvDbCu6PAAGOCvCnCu9pAABGCvBTCvAZAABIAAAkAADoAAA0AAAUAAEEAAAmCvcTCvbbCvQjCvLXAAFSCvPfCvOPAAA8AAAcAAA4CvYXCvXfCvUlAAFICvWPAADCAACWAAA4CvalAAFIAAEEAABYAACKCwXTCwWRCv5PCv4bCvnjCvklAACWCvmnAAIYAAA0CvpXAADCCv3dCv2ZCv1pCv0lCvzfCvynCvxrAAByAAD-AAECAAA4AAEEAAEAAAAkAAAmAABYCwVXCwEjCwDbCwCdCv_lAAEuCwBnAAFiAAA0AAAmAABYCwUlCwTdCwSpCwRZCwQbCwPfCwOnCwNrAAByAAGuAAGyAAA4AABYAAAkAAGwAAAmAAG0AAGIAAAMAAC4CxIRCxHlCwwXCwvdCwejAAEuCwgPAAGOCwupCwtnCwsbCwrNCwqZCwpfCworAAByAABsAAA4AAAkAAA8AABYAABmAABeAAAmCxGjCwzPAACWCxFNCxETCxDdCxCZCxBpCxAbCw_fCw-nCw9rAAByAABsAABmAAA4AABYAABeAAAkAAAmAAHwAAGIAABiAABwCxuNCxdjCxclCxbdCxaZCxPXAABCCxZfCxYrCxXTCxWPCxVbAAIUAABYAAAcAACKAABsAAA4AAAkAAAmAABwCxtXCxslCxrTCxqfCxprCxoZCxnPCxmbAADCAABYAACuAAAkAABsAAA4AACKAABwAABiAAAMCzNRCzMTCybhCyIPCx9NCx2lAABUCx4jAAA8Cx8XCx7bAADCAAAUAAEECyHDCyAlAADyCyGbCyDXAADCCyFjAAB0AAEEAAAUAAACCyaXCyRjCyONCyNbAAFSAABYCyQDAAB0AAACCyZlCyUNAABUCyYDCyXdAAGmAAAmAAACAAGqAAAOCy7DCyoNCyfPAAAECynXCykjCyjbAAC-AABYCymbAAC-AABYAAAOCy0XCyzlCyujCytbAAFgAABYCyyPCyxdAAGOAAAmAAA8AACSCy6jCy5PCy4lAACWAACSAAAOAAD0CzFjCzElCy_PAACWCzDXCzCZAABCAAAkAAAOAABwCzLXCzKPCzJbAADCAABYAABAAABiAAAsAAAKC64XC3BjC2IRC0BPCzUlAACWCzehCzXZAABWCzdbCzaTAADCCzcdAAGOAADwAAAAC0ADCzxVCziLAAAOCzsBCzlZAABWCzrbCzoTAADCCzqdAAGOAADwAAAACzwTCzvnAAIYAAA0AAAsCz7BCz0ZAABWCz6bCz3TAADCCz5dAAGOAADwAAAACz_bCz-dAAGOAAAmAAAUAABwC1HVC0ihC0NLC0GNAAD0C0MTC0JlAAEqC0LbAAAuAAAUAACwC0VNC0UTC0RbAAFSC0TZAAC2AAAAAACwC0hTC0clC0ZZAABCC0bbAAFgAAAAC0gbC0fnAAFiAAA0AAAUAACwC02lC0lLAAEqC01TC0sNC0pZAABCC0rbAAFgAAAAC00pC0vZAABCC0zDC0ybAAFgAAAAAAAEAADOAACwC1GNC1FDC0-LC09TC08bAAAuAAAUAACwC1ETC1DbC1CBAAFQAAAGAAAUAACwAABwAADKC2HTC1uhC1PNC1MbAAFSC1OZAAC2AAAAC1jLC1aBC1VlC1UDAADWAAAEC1ZbC1YDAABoAAAEAAAUC1ibC1hdC1elAAEuC1gnAAFiAAA0AAAmAABYC1tbC1sdC1rZC1olAABCC1qnAABKAAA0AAE4AADgAADaC12lC1xZAABCC11LC10bAAFgAAAAAAE4C2CBC2BDC2ANC1_bC18LAAACC1-nAAFiAAA0AAAUAADKAABwC2GbC2FnAAFiAAA0AAAUAACwC3ATC2RbC2OhC2NPAADCAAAIC2QPAADCAAAIC2pVC2YhC2XZC2WlAABCAAAUAAAAC2kDC2fNC2eZC2dlAABCAAAUAAAAC2jlC2iZAABCAAAAAAAUC2olC2nZAABCAAAAAAAUC2_BC2-PC2xhC2wZC2vlAABCAAAUAAAAC23DC22ZC21lAABCAAAUAAAAC29NC28lC27ZAABCAAAAAAAUAAAMAAAIAABYAACKC43PC3kRC3jlC3UhC3HNAABUC3JdAAGOC3TTC3OVC3NbAADCAABaC3SBC3RbAADCAABaAAAmAADwC3iDC3XdAAGOC3hTC3cVC3bbAADCAABaC3gBC3fbAADCAABaAAAmAADwAAB0AACEC42lC4LNC4KrC4JTC32VC3rLAAAOC31BC3uDAAGIC30hC3xbAADCC3zZAAHWAAAAAAB0AAAKC4CBC35bAADCC4BLC4AnC39hAAFmC3_DAAACAAB0AACoAAFGC4IZC4HfC4GbAADCAABYAAA4AAAkAACKAACqC41DC40hC4bVC4arC4ZTC4SLAAAOC4YBC4VbAADCC4XZAADIAAAAAAAKAACKAACqC4nBC4mrC4lTC4gbAADCC4kLC4jnAAFoAACoAAFGAACKAACqC4zLC4yrC4xfC4wZC4vTC4ubAADCAABYAACKAAAkAAA4AACqAAAKAAGiAAAMAACEC63RC62lC53hC52TC49NAABUC5dLC5IVC5BdAAAWC5HDC5EZAAASC5GbAAAuAAAAAAAEC5MBC5LDAADWAAAEC5cZC5bdC5apC5ZDC5YbC5XfC5WnC5VrAAByAACqAACoAAA4AABYAAAEAACmAAAmAAAkC51BC50DC5lVC5iZAADIC5kbAAE6AAAAC5zZC5ydC5xpC5wbC5vfC5unC5trAAByAACqAACoAADeAADaAACmAADgAAE4AAAEAAAGAACwC61DC6YLC6XTC6CVC59dAAAWC6BNC6AbAAAuAABaAAA8C6GBC6FNAAACAAA8C6WZC6VdC6UpC6TNC6SbC6RfC6QnC6PrAAByAACqAACoAAA4AABYAAA8AACmAAAmAAAkAACwC60BC6zNC6iVC6hTC6ebAAE8C6gZAADUAAAAAACwC6yTC6xZC6wdC6vpC6ubC6tfC6snC6rrAAByAACqAACoAADeAADaAACmAADgAAE4AACwAAA8AAAGAAB0AACEAAAIC-2jC8fPC7yRC7xbC7wdC7bhC7ANAAA8C7OVC7DLAAAWC7FpAACQC7NTC7MfC7JlAACWC7LnAAIYAAA0AAA2AADoC7aBC7RpAACQC7ZfC7YTC7VlAACWC7XnAAIYAAA0AADoAAA2AAAiC7dpAACQC7vDC7uTC7nVC7iLAAAWC7klAACWC7mnAAIYAAA0C7tfC7qlAACWC7snAAIYAAA0AAA2AADoAABeAAB-AAB4C8eTC8dbC8cfC8FhC78VC75lAAIUC77nAAIYAAA0C8ELC8DBC8ANAAA8C8CDAABAAAAMAAAiAAAQC8ZDC8QVC8JLAAAuC8NNC8MBAAFQAAAKC8PnAAIYAAEkC8YLC8XBC8UNAAACC8WnAAIYAAEkAAAiAAAQC8blAAIUAABwAAB6AAB4AACKC-1RC-0bC-zdC9sVC8lLAAAWC9NNC84hC83BC8qlAABUC8spAABGC82fC81TC80ZC8xDAADUC8znAABIAAA0AABQAACwAAA2AAAGC8-DC89BC88TAAFQAACwAAAGC9MpC9LZC9KBC9JlC9IfC9HnC9GrAAByAABsAABmAAB6AABwAAAGAABQAABeC9bhC9aBC9ZDC9YZC9TlAADIC9XfC9WnAADMAAA0AAB6AABQAAAEAAAGC9rDC9qBC9plC9opC9nZC9mfC9lnC9krAAByAADSAADQAAB6AABQAADOAADKAAAGAAAEC-ONC-NBC98hC97LC9ylAABUC90pAABGC96fC95TC94rAAE-AAA6AACwAAA2AAAOC-ADC9_LAAACAAAOC-MpC-LZC-KfC-JlC-InC-HrAAByAABsAABmAABwAAB6AABQAABeAAAiC-ghC-fLC-eBC-dDC-cfC-bTC-WlAADWC-aZC-ZnAADYAAA0AABQAACwAAB6AAAEAAAiAAAOC-yBC-xDC-wlC-vpC-uLC-tZC-sfC-rnC-qrAAByAADSAADQAAB6AABQAAAOAADOAADKAAAEAAAiAAB-AAB4AAAIDBURDBTlDAGhDAFZC_eVC-9NAABUC_ddC_ALAAASC_YPC_XpC_WbC_NBC_GDAADIC_MfC_LnC_KrAAByAACqAACoAAB6C_VDC_UfC_TnC_SrAAByAACqAACoAAB6AAACAAB4AACmC_cBC_bDAADIAAAEAAAGAAB-DAEBC_hNAABUC_zDC_ydC_xpC_mLAADWC_wPC_vbC_ufC_tnC_srAAByAACqAACoAAB6AAB4AAAOAACmAAB-DADPDACdDABpDAALC__bC_-fC_9nC_8rAAByAACqAACoAAB6AAB4AAC6AACmAAB-AAAEAAAiAABQDBSDDA3BDA2ZDA1dDAcNDANVAADUDAbpDAabDARLAAACDAZPDAYfDAXnDAWrAAByAACqAACoAAB6AAAOAAB4AACmDA0PDAzpDAqLDAhVAAASDApbDAofDAnnDAmrAAByAACqAACoAAB6AAB4DAybDAxnDAwfDAvrAAByAACqAAB6AACoAAB4AACmAAA8AAB-AABQDBRVDA8LDA7ZAAASAABQDBQPDBPTDBONDBNZDBMpDBLdDBKbDBJfDBInDBHrAAByAACqAACoAAB6AAB4AAB-AACmAABQAACcAAAsAAAGAAAiAAB0AACEDCaPDCZlDB-VDBrhDBqTDBpbDBofDBnrDBmZDBfLAAAuDBlBDBiDAADIDBkNAAFIAAAMAAAKAABQAACqAAB6AAB4AACKDB9DDB8NDB7TDB6bDB5fDB4rDBzLAAAuDB3ZDB2BAAFQAAAKAABQAACqAAB6AAB4AACKAAGiAAB0DCYBDCXLDCShDCRZDCQfDCPrDCOTDCNbDCINAAFIDCMDDCLnAAFoAACoAAAMAAB4AACKAACqAAB6AABQDCWDDCVNAAACAAGiAAB0AAAQAAAiAACEAAAI"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02964
