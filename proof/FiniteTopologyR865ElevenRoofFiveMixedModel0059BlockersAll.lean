module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [960, 960, 1216, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 296, 304, 513, 514, 552, 560, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [65], [66], [68], [129], [130], [72], [257], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12312, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73752, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨198, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨165, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨396, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨297, ⟨[(0,6), (3,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨74496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196632, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨197376, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197260, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨77385, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨138825, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137792, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨3075, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨5129, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨3238, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨6154, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨594, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨49248, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3634, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨10787, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052696, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54282, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨12626, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135506, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053010, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54592, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9760, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨6744, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨12874, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9233, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12940, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14912, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053258, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135754, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49155, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨156672, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨174080, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨163858, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1053324, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055296, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6348, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55305, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨75040, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨135192, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨49745, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨12841, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨62025, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107072, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82208, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨13056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨81929, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨101664, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨10258, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨135721, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98314, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99090, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨98409, ⟨[(0,6), (3,6), (0,7), (1,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨85778, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨98624, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨85312, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨532504, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49481, ⟨[(0,6), (3,6), (1,7), (3,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨5408, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104448, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨87040, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨6464, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨82026, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨102161, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨82705, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨196913, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨76067, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76096, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨10353, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90129, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨157699, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨5226, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨5292, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨103520, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨59409, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82243, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨10816, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61994, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3665, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨196946, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9330, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨173059, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75075, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨9795, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164184, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107616, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨173152, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨137234, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨137763, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9528, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74858, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨164416, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98904, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨75786, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨108544, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨10584, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74314, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74761, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163953, ⟨[(0,6), (4,6), (0,7), (1,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656128, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49450, ⟨[(1,6), (3,6), (0,7), (3,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨3370, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨106609, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573632, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49714, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨75881, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106514, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6249, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨137329, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197161, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨136209, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11018, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103427, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨104017, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200265, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101385, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨136771, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197194, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58944, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88657, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨98595, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨85592, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85002, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨90691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103986, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨136306, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655384, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3401, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨164618, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨90226, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨213106, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨88626, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨82488, ⟨[(3,6), (4,6), (0,7), (4,7), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨88160, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12692, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨61777, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101944, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨59936, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨157792, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Aa6HAItJACcbAAFhAAACAAHZAAAAABNRAAKTAABmAAgNAANXAADaAAffAAQDAAASAAYBAATLAAAMAAVVAABIAAXdAACMAACSAAeVAAbjAADEAAdLAADOAADMAAAkAACQAA6XAApVAAkDAAB6AAmBAABIAAoLAADOAAAEAAzfAAsDAAB6AAwBAAvdAACuAACSAAyjAABWAAEEAA1DAAB6AA5BAA4LAAAMAACsAAD8ABCVABBjAA-LAADOABAdAABUAAEmAAAeABMLABLfABGBAAAMABKDABJjAABYAAAeAAAkAACQAAAYACDNAByLABbTABSVAABAABUXAACyABafABXBAAAiABZDAAAsAAAkAACQABxjABofABfVAADIABhBAADgABjXAABWABlnAACKABnDAABYAAAkABwXABrVAAAYABtBAACiABvDAAB6AAD8AACQAAAUACCVAB9TAB2BAABIAB6fAB5dAAEIAABwAB8DAAAsAAEMACBjACAdAABUAABwAAAUAACOACbXACafACHDAAB6ACRdACKVAAB0ACMjAABWACQTACPLAAEuAACOAAAUACZLACYBACVTAAAiACXjAABWAAAUAACwAABwAACGAACUAFsTADTjACghAAAQACiZAABkACkRAABmAC6NACnfAADSACxLACwXACrDAAAsACtBAAAiACvVAAAYAAD8AACQAC5VAC4XAC1BAAC4AC3DAAAsAAEMAACQAABiADSXADJLADADAC_fAABYAACGADCBAAAiADIVADHdADGfAAB0AACGAACwAADAADRVADQfADNDAABYADPdAAB0AABwAACGAABiAACUAERNADWDAAAsAD6XADZZAABEADvVADcBAAC4ADmfADfhAADUADhLAAAYADjRAABmADldAAB0AABwADoRAABmADqLAAAYADudADthAAEOAAEMAABSADxRAABmAD5LAD4dAD1BAAAiAD3fAAAuAAC-AABUAACOAEQfAEHBAD-dAABoAEALAAAiAECRAABmAEGVAEFhAADUAABwAABUAEJRAABmAEPdAEMLAAAuAEOhAADUAACeAACmAABWAE7LAEURAABmAEwXAElVAEYDAAAwAEaBAAAiAEghAEddAAEkAEffAAEsAABSAEkdAEjfAAB0AACGAACwAEvdAEohAAEkAEqBAAAiAEuDAEtfAADsAACGAADAAABUAE6hAEzdAAEkAE5fAE2BAAAiAE4DAAB-AACmAABWAACgAE9RAABmAFjVAFcXAFNBAFIfAFDZAAAmAFFdAAB0AFHhAAECAABwAFMdAFLhAAB2AACGAAAuAFbDAFWdAFRZAAAqAFTfAAB0AFVhAAEQAACGAFafAFZhAAB-AABwAAAuAAAEAFihAFhdAFgZAACSAACUAAEyAACgAFrhAFqXAFpfAFoZAACQAACOAADIAAAYAABiAHiNAG7RAFwDAAASAGULAFzBAAAMAGFfAF8ZAF3VAACOAF5jAABkAF7XAACUAAAkAF-dAAAuAGAjAADEAGEVAGDXAAAYAACmAABUAGPXAGIZAACUAGKVAAAYAGOdAGNhAABwAAD8AABSAGTjAGShAAAQAADYAABWAGoXAGXZAACUAGnVAGghAGbfAACGAGdBAAEaAGfdAACIAABSAGiBAAEaAGmfAGldAAB0AAC0AAEwAABAAG0fAGzBAGsjAADEAGudAACMAGyVAGxhAACGAAC0AABAAAAyAG6BAG5hAG4jAAAQAABWAADYAAAyAHhhAHgZAG_jAAAQAHTVAHKXAHDDAAAqAHFfAACQAHHBAAAmAHJdAACSAABSAHSfAHNDAAB-AHPBAAAmAHRLAACsAAAyAABWAHZXAHYLAHXdAAEmAABUAABAAHfdAHeLAHdfAAAuAABWAABAAABUAAByAAAOAIsXAIBhAHmjAAAQAH0VAHzfAHqZAACQAHyRAHtDAAB-AHvBAAECAHxLAAB4AAAEAAByAADSAIAfAH3DAAB-AH_BAH6ZAACQAH-RAH9LAAAMAABAAAByAADCAADSAIrRAIcVAINDAIGZAAAqAIMfAIJLAADmAILdAAB0AAC0AABuAIXBAIQZAAAmAIWfAITLAAAMAIVdAAB0AAC0AABuAIbfAIadAAB0AAESAABuAIqfAIlDAIgZAAAqAIkdAIjLAADkAABAAACSAIpBAIoLAAAMAABAAADCAABuAAAOAACyARlDAMcBAKRNAJehAIzLAAAEAJJTAI2bAADcAI4RAAASAJAZAI7XAAAqAI9jAABQAI_fAAB-AABWAJIVAJDXAAAkAJFfAAB-AJHjAAEGAABWAACOAJLRAAASAJVVAJOXAAAkAJQfAAB-AJSbAADeAJUZAAAmAAByAJdbAJYXAADWAJadAAB2AJcfAAB-AAB0AABAAJ6ZAJrTAJiXAAAqAJkLAAAEAJmRAAASAJoVAAAmAJqbAABGAABiAJtRAAASAJvLAAAEAJxVAAAmAJ5bAJ0XAAAqAJ4dAJ3fAABSAAB4AABwAAAOAJ8RAAASAJ-LAAAEAKQVAKJTAKCbAADCAKEXAAAkAKIfAKHdAABSAABwAACQAKPbAKOjAKNdAABUAABwAAAUAAAOAACOALTXAKufAKVhAAB-AKXVAAAkAKZdAABSAKlRAKeTAKdZAAAqAACSAKgLAAAMAKkbAKjZAAAqAACSAABAAKtLAKqTAKpZAAAqAACSAKsZAAAqAACSAABwAKwVAAAkALGLAK9TAK0RAAAMAK2ZAAAqAK8hAK5bAAAyAK7dAAB2AAA-AACGAK_RAAAMALFhALCbAADWALEdAAB2AAEIAACGALObALJhAADWALNRALMZAAAqAACsAACGALShALRdAAB2AAAuAADGAL3fALWhAAB-ALqRALZLAAAMALhTALgVALdZAAAmALfdAABSAAEmAAAYALpbALoVALlZAAAmALndAABSAAEmAAAYAACyAL2ZAL1bALuVAAAmAL0LALxTAABqALzdAABSAACIAAAYAACgAACUAMRhAMKTAMFLAL8RAAAMAMEZAL_VAAAmAMBjAAB8AMDbAABqAABWAACUAMJVAMIdAAB2AAAuAAAYAMQbAMNVAADeAMPdAAB2AAB0AACyAMbbAMaZAMZRAMWLAAAMAMYVAAAmAAAYAACGAACQAADYAOONANjTAM4bAMhhAADcAMjZAABGAMlRAAASAMvLAMoVAABAAMqXAACyAMufAMtdAAAuAACSAACQAM3VAM2dAMzfAAEIAM1XAACyAACQAABwAACOANKZAM7XAAAqANHfAM-RAAASANAhAAB-ANELANDVAACoAABIANGjAABQAACcANJjAABQAABWANMRAAASANYhANXVANWLANRfAAB-ANTXAAAYANVjAAEGAABWAAAgAABIANiLANhVANcXAAAYANgfANfdAAAuAACkAACQAABIAAAgANlRAAASAN7hAN6LANxVANqXAAAYANsfAAB-ANubAADQANwZAACoAAByAN5bAN0XAADWAN2dAACWAN4fAAB-AAB0AABIAAAiAONLAOMbAODVAOCjAOBdAABUAACaAAAUAOLdAOKjAOHXAAEyAOJfAAAuAACYAAAUAACaAAAOAAAiAPuXAPBfAOShAAB-AOmRAObTAOWbAAD6AOaVAOZdAAB0AACkAABIAOlLAOeVAADmAOkbAOhZAAAqAOjdAADkAACSAABIAAAiAO8TAO3bAOwLAOrVAABAAOtZAAAqAOvdAAEuAACSAOyZAAAqAO2VAO1dAAB0AABwAACOAO7VAO6dAAB0AACkAABIAPAbAO_jAABWAAAUAAAOAPbTAPIbAPFRAAD6APHhAADWAACGAPULAPTVAPMRAADmAPOZAAAqAPShAPRdAAEQAAEqAACGAABIAPahAPZVAPYdAAEQAAAuAABIAADoAPtLAPmRAPfVAADmAPlbAPiZAAAqAPkhAADWAAD-AABIAPshAPpZAAAqAPrbAADWAAByAACGAAAiARGTAQpbAQIRAP9LAP0hAAAOAP2ZAAByAP4VAABAAP8fAP7jAAEcAAD4AACQAQFjAQAhAAAOAQCZAAByAQEfAAEcAACQAQHZAAByAAD0AQYLAQXZAQMVAABAAQShAQPdAAC0AQRfAAB-AAB0AQWdAQVfAAC2AACGAACIAACUAQoZAQhhAQcfAAB-AQgVAQfdAACSAAAuAAAYAQnfAQmVAQldAAA2AABwAAAYAACGAACUAQ3fAQyRAQxLAQuhAAB-AQwdAADkAACkAACiAQ2LAQ1hAAB-AACgAACiARFLAREhAQ9RAQ8jAAAUAABWARDZARCVARBdAACSAACuAABIAACUAADYAACiARkbARjLARURARTVARMZAACOAROhAABiARSdARRfAADkAACQAAEKAAC4ARiZARhVARcdARZfAAA2ARbjAABUAADSARgfARfhAAB-AACaAABoAAC4AACUAAAiAACyAXFBAVKNATXXASYhAR1fARsbAADYARuZAACQARwRAACGARyLAACCAR0VAAECAACOASDTAR4bAACyASCjAR7ZAAAeAR9RAAAUAR_LAAD2ASBVAAEAAACOAABYASLLASGRAAAMASIZAADyASKbAADuAAByASRRASOVAAEaASQbAACgAABAASVVASUdAAB2AADsASXdAAB2AADsASuZASjTAScbAABMASeLAADyASgRAACUASiVAAAmAABiASlRAACUASnLAADyAStfASsbASrdAABgAABwAAAOAACAAS-RAS1fASydAACMAS0VAAEaAACSAS3LAAAMAS7TAS6bAACyAADwAS9VAAEaAAEUATQTATBbAACyATJLATIfATFVAAAYATHdAAAuAACSAADwATPVATOfATNdAAB0AABwAADwAABiATWbATVfATUjAABWAAAUAACAAAAOAUffATwLATbhAACCATdRAAAMATnTATmbAThZAABqATjVAABAATldAAAuAACSAAB6ATvbATujATrVAADIATtdAAAuAACEAAAUAAAOAUITAT7RAT6bAT1hAAAOAT3ZAAByAT5jAADSAADKAAB6AUHbAT-hAABuAUCZAUBdAABsAABwAUGVAUFdAAEIAABwAACOAAB6AUSRAURVAUMdAACMAUOhAACGAUQZAAAmAAEiAAAwAUeVAUXhAUWbAADeAAB6AUdbAUcjAUbdAABUAABwAAAUAAAOAAAwAVJbAU4TAUtZAUkLAABqAUmRAAByAUoVAAAmAUshAUrdAAB2AAB0AAB4AU3hAU2jAUxRAAAOAUzVAADeAU1LAAD2AACOAABYAACQAVAVAU7hAADeAU_RAU-ZAAAmAACQAACAAVILAVDRAAAMAVHhAVGdAAB2AAB0AACAAAAwAAB6AXETAV7RAVOLAAAMAVqbAVRhAAAOAVTZAAByAVhjAVcVAVXdAABUAVbXAVafAABWAAAuAAEmAVgXAVffAABWAACsAAAYAVpVAVoXAVndAVmfAAB0AABYAAEgAADKAAEWAV6VAVzhAVujAAAUAVyXAVxfAAECAABYAAB6AV5fAV4dAV3XAAB0AAB6AAEeAADwAAC8AWnZAWQhAV_VAAAmAWJLAWCjAAB8AWEbAABqAWIXAWHdAAB2AABUAAB6AWPXAWMfAACQAWOdAAB2AAAuAAAYAWaLAWTbAABqAWZfAWYXAWXjAAB8AAC6AAB6AACGAWkbAWjdAWifAWfVAAAmAWhXAABgAAAYAACGAABwAWmVAAAmAABiAWxhAWwbAWvjAWsLAAD2AWuVAADeAACOAAA6AAA4AXDXAW6LAW5fAW4bAW3jAABWAAA6AAA4AACGAXCVAXBjAXAbAW_dAABUAABwAAA4AAA6AACOAACUAAAsAZbNAYcXAXvfAXYbAXLTAACyAXNhAADYAXXLAXQVAAAYAXSjAABWAXWRAXVZAACUAAD4AAAUAAAiAXuVAXbLAAAYAXlRAXkTAXfZAACUAXhhAACGAXjdAAB0AACkAAAiAXtTAXsZAXphAACQAXrdAAB0AABwAAAgAAAiAABIAYFTAXybAACyAYEVAX7ZAX6hAX3RAACUAX5dAACSAABSAADwAYDhAYARAX_jAAAUAABYAYCLAAAYAAAgAADwAABIAYbLAYQRAYJVAAAYAYPbAYMZAACUAYOhAACgAAD8AABIAYahAYTVAAAYAYZjAYYbAYXdAAEyAABSAABIAABYAACAAAAiAZabAZBTAYwfAYvVAYiLAABAAYqRAYlhAAAOAYnjAADSAYpZAAByAADKAYsjAADSAYuhAABuAACcAAAkAZAVAY3RAY0hAAAOAY2ZAAByAACQAY5LAABAAY_hAY-jAY9dAABUAABSAABYAAEMAAAkAZZLAZYVAZNfAZGhAADGAZIjAADIAZMRAZLZAACOAADKAAAUAZTRAZQZAACOAZShAABiAACQAZXjAZWdAABUAABSAABYAAAkAAAiAAB6Aa5TAaQbAZtRAZsLAZhhAAAOAZjVAABAAZlZAAByAZrfAZqXAZpjAABWAAD4AAAkAAD8AAAEAaPLAaCZAZ5hAZyVAABAAZ4XAZ1fAACQAZ3dAAC0AABSAAAkAaBfAZ8VAABAAaAXAZ_dAAEuAACwAAAkAACGAaOjAaFVAABAAaNXAaIfAABWAaMhAaLdAAC0AAA-AACGAAAkAAA6AAAEAa4LAajRAaiVAabhAaaXAaXfAAB4AaZjAAAUAABYAAB6AahfAagXAafdAAB0AACkAAB6AADwAABIAavhAauZAatVAasXAapfAACQAardAACSAABSAAB6AABIAAA4Aa3fAa2XAa1VAa0dAAB0AACkAABIAAB6AACGAAAEAAAsAtIJAkRDAeyBAcdNAbATAAAsAbqbAbDLAAAEAbZRAbOhAbHfAACGAbJXAAB6AbLVAABIAbNdAACkAAB0AbQZAAA4AbSVAABIAbUXAAB6AbYfAbXdAABSAACSAACQAbbVAABIAbjhAbefAADwAbgXAAB6AbidAACkAAB0AblXAAB6AbpfAbojAABYAAAUAAB4AcORAbtLAAAEAb7ZAbwjAAA6Ab6VAbzXAAAkAb5fAb2hAACGAb4dAAA-AAC0AABWAABAAcFhAb-fAACGAcEVAcBXAAAkAcDdAACwAAEuAABAAcNVAcIXAAAkAcMfAcLdAABSAAC0AACQAABAAcQLAAAEAcchAcbVAcaZAcVfAAD8AcXXAAAkAcZjAAD4AABWAAByAABAAAAOAddXAcgbAAB6Ac6TAcjLAAAiAclVAAAkAcxfAcsRAcpjAABYAcrdAABSAABUAcwZAcvhAACQAABiAACOAc5hAc4jAc1RAAAUAc3ZAADKAACOAADIAADGAdMfAc9VAAAkAdHRAdGLAdBhAAEMAdDjAABYAdFdAABSAABUAABAAdLhAdKZAACQAAByAAAOAdOVAAAkAdcLAdVRAdUjAdThAACcAABuAADSAdbhAdajAdZZAADKAAByAADSAAAOAABAAeLfAd2TAdhLAAAiAdtRAdkhAACAAdsVAdnjAABYAdpbAABIAdrdAABSAAEyAAAYAd1VAdwbAABIAd0ZAdzhAAD8AACgAACUAAAYAeKbAd5VAABIAeDZAd8hAADwAeARAd_LAAAgAAAYAeCjAABYAAAUAeFhAADwAeJRAeIdAABSAACSAACUAACyAejbAeOVAABIAeiLAeZRAeSTAAAiAeUZAAAgAeYhAeXdAABwAAB0AACQAebTAAAiAehZAeghAefdAACkAAB0AACGAACUAAAYAexTAewhAenLAAAiAevVAeujAerRAAAUAetZAAD4AACUAABWAAAYAADYAACyAguNAe1TAAAsAf_RAfUZAfLhAe6XAACUAfELAe9VAACOAe_jAAA6AfBbAAA4AfDdAABwAABUAfGfAACGAfIbAAA4AfKjAAA6AABWAfNbAAA4AfPjAAA6AfTLAfSVAACOAADeAAD2AfshAfjLAfabAfZVAABiAAAmAfcdAABwAfefAACGAfiVAfhXAAAYAABgAAAmAfrbAfmfAACGAfoXAAB6AfqjAAC6AAB8AABqAf-VAf1LAfwXAAAYAf0fAfzdAAAuAAB2AACQAf9jAf8bAf5XAAB6Af7dAABUAAB2AABqAAB8AAAmAgtLAgSbAgDVAAC8AgLhAgGfAADwAgIdAAEeAgKXAAB6AAB0AgRjAgOXAAB6AgQfAABYAAECAAAUAgshAgrZAgejAgXVAAEWAgZXAADKAgbdAAEgAgdfAABYAAB0AgkVAghXAAAYAgjfAACsAABWAgqdAgnXAAEmAgpfAAAuAABWAABUAAByAAAOAAAMAiiXAhbfAgybAAB6AhETAg9VAg2LAAAwAg8RAg5hAACAAg7dAAB0AAB2AAAMAhDhAhARAACAAhCZAACQAAAmAADeAhQZAhHhAACQAhJjAABYAhPRAhOVAhNLAACOAAD2AADeAAAOAhaLAhZRAhYVAhVhAAB4AhXdAAB0AAB2AAAmAAByAABqAiLLAh0TAhrRAhgVAAAwAhohAhjbAAAOAhljAAAUAhndAABwAABUAhqbAAB6AADeAhtVAAAwAhzdAhyhAhxZAAEiAAAmAACGAACMAiCRAh3bAAB6AiBhAh-ZAh7VAACOAh9dAABwAAEIAiAdAABwAABsAABuAiEbAAB6AiKhAiJZAiIjAADKAADSAAByAAAOAihhAigRAiXTAiQbAAAOAiSjAAAUAiWVAiVdAACEAAAuAADIAiZbAAB6AifZAieVAiddAACSAAAuAABAAABqAAAMAACCAjihAjNZAi-RAitTAiobAAAOAiqfAACAAisjAAAUAABWAi9bAi2LAixVAABiAizfAADwAi1dAABwAAB0Ai4fAADwAi8VAi7dAACSAAAuAAAYAACyAjIfAjHLAjETAjDVAAEUAAEaAjGbAADwAACyAAAMAjMdAjLVAACSAAEaAACMAjZTAjYRAjXLAjSfAACAAjUbAAAOAjWdAABwAABgAADyAACUAjhbAjgLAjfRAjeVAABiAAAmAACUAADyAABMAkGfAj5TAjyLAjtRAjqVAjpdAADsAAB2AjsdAADsAAB2AjxVAjwbAABAAACgAAEaAj4RAj3ZAj2bAAByAADuAADyAAAMAkFbAj8jAABYAkEZAkDRAkCLAkBVAACOAAEAAAD2AAAUAAAeAACyAkQbAkPZAkORAkNLAkMVAACOAAECAACCAACGAACQAADYApbBAnqNAmLXAk0TAkXbAACyAkZLAAAiAkpRAkcZAACUAkeVAAC4AkkdAkhfAABoAkjhAACaAAB-AkofAknjAADSAABUAAA2AkrVAAC4AkzZAkyhAkvdAAEKAkxfAACQAADkAABiAACOAlSbAlFfAk4LAACiAk6hAADYAlCRAk9ZAACUAk_VAABIAlBdAACuAACSAlEjAABWAAAUAlLRAlILAACiAlKhAACgAAB-AlNLAACiAlRhAlQdAACkAADkAAB-Al0RAllLAlWZAACUAlehAlZfAACGAlbVAAAYAlddAABwAAA2AlkfAlhVAAAYAljdAAAuAACSAAB-AlnZAACUAlzVAluhAlrdAACIAltfAACGAAC2AlydAlxfAAB0AAB-AAC0AABAAmALAl5jAl4ZAAD0AAByAl_hAl-ZAl9fAACQAAEcAAByAAAOAmKhAmJZAmIVAmFfAACQAmHjAAD4AAEcAABAAAByAAAOAm5fAmgTAmPLAAAiAmXRAmShAACGAmWZAmVbAAByAADWAAAqAmfVAmabAABIAmeZAmdhAAD-AADWAAAqAADmAm0bAmpLAmkhAADoAmmVAABIAmodAAAuAAEQAmrVAABIAmzRAmyZAmvhAACGAmxdAAEqAAEQAAAqAADmAm4RAm3hAACGAADWAAD6AnphAnWRAnBTAm-bAAAOAnAjAAAUAABWAnHbAnEVAABIAnGdAACkAAB0AnPLAnOZAnLVAACOAnNdAABwAAB0AAAqAnVVAnUZAnTdAACSAAEuAAAqAABAAniTAnZLAAAiAnhVAncbAABIAngZAnfdAACSAADkAAAqAADmAnobAnlVAABIAnndAACkAAB0AAD6AAB-AoWTAoVRAoAhAnvLAAAiAnxbAAAOAn7VAn0dAACaAn2jAAAUAn6XAn5fAACYAAAuAAEyAn9jAAAUAn_dAACaAABUAoCLAAAiAoMVAoFbAABIAoLXAoKdAoJfAAB0AAB-AACWAADWAoUXAoTfAoSbAoRZAAByAACoAADQAAB-AAAYAAASApCbAoxZAowRAolhAocLAAAgAoeVAABIAokXAohfAACQAojdAACkAAAuAAAYAonVAABIAopLAAAgAovfAouXAotjAABWAAEGAAAYAAB-AAASApBXAo2fAo1jAABWAABQApARAo_hAo8LAo7jAACcAABQAo-VAABIAACoAAB-AAASAAAqApahApZZApYRApPLApIVAACOApKdAABwApOfApNXAACQAACyAAEIApXVApWXApTfAACQApVdAACSAAAuAACyAABAAAASAABGAADcArnNAqmXAqDfApqhAphbAADYApjZAACQAplRAACGAppLApoVAAAYAAAmAAAMApyTAptbAACyApxVApwdAAB0AAB2AADeAp4LAp1VAAAYAp3dAAAuAAB2AqCRAp7ZAACUAqBVAqAjAp_bAABWAABqAAB8AAAmAAAMAqlhAqSRAqHZAACUAqJbAACgAqRVAqMLAAAYAqQTAqPdAACIAABSAABqAAAmAqkLAqdTAqWbAACyAqYVAAAYAqcZAqbdAAEmAABSAAAmAqfVAAAYAqjZAqidAAEmAABSAAAmAAAMAAB-ArMfArLVAq2LAqvbAqshAADGAqudAAAuAAB2Aq1hAqyRAACGAq0ZAACsAAAqAADWArATAq_RAq6hAACGAq-bAq9dAAEIAAB2AADWAAAMArKRArJZArEhAACGArIbArHdAAA-AAB2AAAyAAAqAAAMAAAkArmhArlVArkdArZRArSLAABwArWTArVZAACSAAAqArYZAACSAAAqArhTArgLArdbAABAArfZAACSAAAqAAAMArjZAACSAAAqAABSAAAkAAB-AsbhAsAZAr_RAr-LArtVAACOAr1TArwbAAAOAryjAAAUAr0dAABwAABUAr9bAr8XAr5fAACQAr7dAABwAABSAAAkAADCAAAEAAASAsQTAsPRAsOLAsNVAsGbAAAOAsMXAsJdAABwAsLfAAB4AABSAAAqAAAmAAAEAAASAsaXAsZLAsYRAsXVAsWbAABiAABGAAAmAAASAAAEAAAqAtHLAsyTAsxRAsoVAshbAABAAsnXAsmdAslfAAB0AAB-AAB2AADWAswXAsvfAsubAstZAAByAAAmAADeAAB-AAAkAAASAtGbAtFRAs-ZAs3VAACOAs9XAs8fAs7jAABWAAEGAAB-AAAkAtEXAtDjAtCfAABWAAB-AABQAAAqAAASAADcAAAEAzabAwLTAuWNAtNXAACyAt5hAtQRAAAOAtgVAtTfAABuAtZDAtWBAADCAtYLAABAAAAMAtfZAtcdAACSAteLAABAAADkAAAqAtwDAtnBAtkfAABuAtmdAAESAAB0AtvZAtqfAABuAtuLAttdAAC0AAB0AAAMAAAmAt4ZAtzfAABuAt3LAt2dAAC0AAB0AADmAAAqAuVjAuIVAt9fAADSAuHDAuABAADCAuGZAuDRAAByAuFLAABAAAAMAACQAAB-AuKfAADSAuUZAuNRAAByAuTDAuSBAuRLAAAEAAB4AAECAAB-AACQAAAQAu-RAuZhAAAOAubZAAByAu9jAuqVAulXAugdAABUAuiLAABAAukfAABWAAAuAunLAABAAupdAABUAAEmAu0XAutfAABWAuzDAuyBAuxLAAAyAACsAAAmAAB-Au8DAu7fAu6BAu5dAABSAACSAAAmAACQAAAqAAAQAwKDAvnLAvUXAvJfAvEBAAAyAvGhAADYAvIjAABWAAAQAvLBAAAyAvTjAvSdAvPVAABAAvRhAAC0AACGAACMAADEAvmZAvXVAABAAvfhAveBAvbfAAEwAvddAAC0AAB0AAEaAvlfAvkBAvjdAABSAACIAAEaAACGAACUAwJBAv4fAvvXAvsjAABWAvuhAADYAAAQAv3ZAv2VAvzdAABSAv1hAAD8AABwAAAYAACUAwCZAwBdAwAjAv9VAABUAv_XAACmAAAYAADEAAAuAwIVAwHjAwGXAAAkAACUAABkAACOAAAMAAASAyljAxoNAw_LAw-RAwZVAwShAABiAwUXAAAYAwWfAADIAwYZAACOAACQAwhXAwchAACgAwedAAEyAwgZAACUAACSAwxBAwkDAAAEAwqdAwnfAAAuAwphAABwAAB-AwwZAwvfAwuhAACGAAEQAAB0AAAqAw3fAw0dAAAuAw2hAACGAAB2Aw9ZAw8dAw7hAABwAAECAAB0AAAmAABmAxnRAxMXAxDhAACgAxLdAxGfAABWAxKBAxJDAACmAAB-AAAiAAEkAxYVAxPdAABUAxXhAxWBAxTDAADAAxVfAACGAADsAAAiAAEkAxmDAxlBAxghAxddAACwAxffAACGAAB0AxkdAxjfAABSAAEsAAEkAAAiAAAwAABmAykDAyBXAxsfAABWAx2BAx1RAxwdAACmAx0LAxzhAACeAADUAAAuAABmAyAdAx_LAx-RAx7VAABUAx9hAABwAADUAABmAAAiAABoAyjZAyOVAyNRAyGLAACOAyIdAABUAyMBAyLfAAC-AAAuAAAiAABmAyiBAyZfAyYRAyXLAyUdAABSAyWhAAEMAAEOAAAYAABmAyhhAygLAyfRAyedAABwAAB0AABmAAAYAADUAAC4AABEAAAsAzZhAzYZAzXRAzCNAyrXAACUAy1LAyuVAABiAywfAACGAy0DAyzdAABwAAB0AABYAy_DAy-BAy5VAADAAy7dAACwAy9fAACGAAB0AAAiAzBfAACGAABYAzWfAzNLAzGVAABiAzIXAACQAzMBAzLDAAEMAAAsAAC4AzPXAACQAzVDAzUBAzTVAAD8AAAYAAAiAAAsAADSAABmAABkAAAQA1yhA1xZA0sRAz3NAzgXAACUAzifAACGAz2DAztdAzmLAABwAzoBAACwAzsTAzrjAAAUAABWAAAiAz1VAz0jAzxTAAAUAzzLAACOAAEuAABWAAB0AAB6A0JLAz6VAACOA0ATAz9jAAAUAz_dAABwAABUA0IBA0FfA0EDAAEMAAAsA0HdAABwAAEIAABIA0hTA0MjAAAUA0WfA0PXAACQA0VVA0UBA0TDAAD8AAB6AACiAAAYA0gVA0fBA0eXA0dnA0cDAAAkAABYAACKAABWAADgAADIA0rVA0qXA0lfAACQA0pBA0oDAAAkAAAsAAAiAACyAABAA1wTA1bNA1CXA07VA0yLAAAYA00fAACQA06BA03DAAAkA05jAAAeAABYAAAMA09jAAAeA1BLA1AdAAEmAABUAADOA1UVA1LfA1KDA1HBAAD8A1JLAACsAAAMAAB6A1TDA1QBA1PjAAEEAABWA1SdAACSAACuAAB6A1aDA1ZBA1YLAAAEAADOAABIAAB6A1vXA1efAACQA1uDA1nBA1iVAAAkA1mjA1lLAADMAADOAADEA1tLA1sVA1rdAACSAACMAABIAAAMAAASAADaAABmAAAAAAAC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0059
