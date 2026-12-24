module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [384, 1728, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 296, 304, 514, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [68], [129], [130], [132], [514], [72], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3274, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18634, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49354, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨297, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2832, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34576, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12586, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨3641, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3674, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1680, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨15930, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3241, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12384, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨15530, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26634, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36970, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨38048, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨22537, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨22064, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨219146, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393408, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨395274, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327685, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨34176, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42176, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨327840, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨396, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12454, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨360736, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨165, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨37036, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2617, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221189, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨26944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39472, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨233482, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2650, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34085, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18725, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24677, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨352352, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨525696, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614496, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨786816, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22816, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264394, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786634, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208896, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨264204, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590853, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨606213, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨20485, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196906, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨196774, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨426304, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53536, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨671936, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨655680, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590112, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606368, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨264848, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨303110, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨414025, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨544777, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨276774, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526096, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨799014, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨264485, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786725, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37152, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328073, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨49445, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨364544, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨24582, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨20873, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨917514, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393610, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨393548, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨413699, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨393222, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352259, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨352585, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨24908, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨12617, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨340300, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨626688, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨24739, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨196937, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393379, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨299168, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨217420, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨217094, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨602432, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233792, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33961, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3398, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18601, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41280, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨20675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨215365, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230725, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18758, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34118, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590147, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49478, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330051, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360771, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525638, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22851, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545091, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53571, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299013, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨799045, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692421, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨12485, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨37253, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨276681, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798921, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329834, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34394, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360554, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨327782, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨327875, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨405804, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨405509, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨264576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405897, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨41251, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368643, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨339974, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨340362, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨430176, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨340160, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨342336, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37893, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨692320, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨196805, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨395555, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426275, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233676, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41164, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299110, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786758, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37187, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630787, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨41350, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303296, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨395369, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426089, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42085, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨303205, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨26729, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57449, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548969, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327980, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨221484, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [72]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237577, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630981, ⟨[(1,6), (3,6), (2,7), (3,7), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨590213, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237957, ⟨[(1,6), (3,6), (3,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33804, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfARAMPfAEsNACPDAAGHAAAQABCFAAdBAAKZAAFSAASlAANhAABEAAPbAACmAARjAACUAACGAAUdAAECAAWVAAD-AAchAAZPAABWAAbLAAACAAAyAAA-AAfPAABWAAhdAAECAA3ZAAkLAAC4AAwhAAnlAADAAApVAAD-AAvXAAsbAADyAAujAADqAABoAAAkAA2nAAzVAAD-AA1lAAFQAABKAACiABBnAA6lAAFQAA8VAAD-ABALAA_hAACgAAA-AAAyAACqABiBABFZAAFSABTlABIhAAEGABOPABLbAADyABNjAABAAACGABQbAADyABSjAACUAACGABVbAADyABhnABYhAAEAABePABbVAABGABddAAAOAAA-ABgLAAACAABKAACYAB8PABxlABuZABnLAAC4ABpbAADyABrnAAB8ABthAADAAACyABwdAAAOAACOABzdAAAOAB7nAB6ZAB3VAABGAB5hAADaAABEAACOAACYACOLAB_ZAAC4ACNdACCbAABUACIhACFlAABSACHnAACgAACYACMlACLjAACUAACGAABEAACOAABYACRbAADyADlZACULAAC4AC0PACjlACgFACZBAAEQACbHAABMACdjAABAACfhAADAAABuACidAAAOAADCACxFACmBAAEYACoHAABMACujACrnAACeACthAADqAACyACwdAAAOAABoACzdAAAOAADCADQBADDhAC4lAADAAC6HAABeADAFAC9jAADqAC_nAADaAADGADCjAADqAADOADJFADGHAABeADIlAAEQAABKADPjADMHAABeADOlAACUAABKAACSADYhADXdADUlAAA-ADWjAADqAADgAADcADkFADjlADeHADdjAACUAABuADidADhjAACUAABuAADcAABKAABYAEJjADolAACUAEAFAD_BAD4hADtPAAFEADvLAABsADxVAAD6AD3dAD0HAAAIAD2XAAD4AAAqAAAyAD-dAD7PAAAOAD9LAAC-AABKAAA-AAAoAEIdAEDPAAAOAEHLAEGhAABsAAE2AABQAADCAEjdAEaFAEZBAEOHAAAIAEQLAAC-AESPAAAOAEYhAEVlAABEAEXnAACMAADGAACGAAAoAEilAEdPAAAOAEhLAEghAABSAACGAABQAADOAErBAEqhAEplAEoFAABEAADCAABoAACGAAAoAIMPAFxLAEwZAAC4AFaBAEzFAABYAFFlAE2hAABKAE8DAE5jAADgAE7bAAEyAACGAE-VAABGAFAdAAAOAFCXAAEuAFEHAAASAAAAAFHHAAASAFZnAFKVAABGAFSDAFNbAAEyAFPhAACgAFRdAAAOAAA-AFYXAFVdAAAOAFXhAACgAAA-AAAAAACYAFmhAFdlAABKAFfdAAAOAFlFAFiHAABMAFknAACgAACqAACOAFodAAAOAFwFAFrHAABMAFvnAFulAAB8AAA-AACaAACOAGrlAGMHAF1FAABMAGDBAF4hAAC6AGCjAF7DAADIAF9dAAAOAF_nAAB8AGBZAABeAACaAABsAGLDAGGjAADIAGIdAAAOAGKbAAAuAAB0AAACAGgBAGbFAGQZAAEQAGShAABEAGabAGVDAACmAGXnAAB8AGZdAAAOAACaAAAmAGdVAABGAGfXAAEuAAAAAGidAAAOAGknAAB8AGqbAGphAGoZAADAAACqAACyAAFqAHRFAGuHAABMAHABAG7hAGynAAF0AG0ZAAEYAG6bAG3DAAFWAG5jAAF2AADGAAAmAG9ZAAEYAG_dAAAOAAA-AHCdAAAOAHGbAHFDAAFWAAACAHQhAHPXAHOnAHLVAABGAHNZAADaAAAmAAFqAAFmAAB2AIBBAHgHAHVZAABeAHdhAHcbAHZDAAAuAHbjAAFwAADOAAAmAHfdAAAOAAA-AHyDAHjVAABGAHrbAHqnAHnhAAFUAHpjAAD0AABsAACYAHtdAAAOAHxhAHwjAABuAABoAAB2AIAXAH_hAH-nAH3VAABGAH5dAAAOAH9bAH8jAAD0AADOAADCAACYAAEmAACIAILhAIEdAAAOAIKbAIJjAIIZAACGAACOAAFcAAB0AABEAKcLAIPZAAC4AJDBAIolAIfFAIUHAAASAIWhAABEAIYdAAC-AIcDAIbbAACmAAA4AIeXAAC0AAAKAInDAIihAABSAIkjAAFIAImbAAEyAACGAABWAIqHAAASAI4DAItbAAEyAI3dAIwFAAC-AI2hAI1XAI0nAACgAACYAACIAAE8AAA4AJCFAI7dAAC-AJBXAJAnAI_hAACgAAA-AACEAAAKAABWAKFFAJaHAJTlAJODAJJjAADOAJLbAAAuAJNhAABSAACGAJQhAABSAJSdAAAIAAD2AJVdAAAIAJZbAJYDAAAuAAD2AAA4AJ0DAJllAJebAACmAJkdAJhhAABSAJjjAADOAACGAAA4AJtbAJodAADCAJsnAJrhAACgAAA-AACqAJzdAJyhAJxnAACgAAEcAAE8AAA4AKEdAJ9lAJ4hAABSAJ8bAJ7jAABoAABuAAAoAKDnAKCXAKBhAACgAAEoAACCAACEAAD2AKbDAKQhAKLHAKKbAAAuAAEWAKNlAABSAKPnAACgAACYAKabAKZdAKYjAKVHAAAuAKXnAAB-AACyAAFEAACOAAEWAABWALcBALFhAKsZAKhlAADAAKjHAABeAKnDAKmjAABuAABAAKrFAKqnAADaAACEAABWALEbAKzDAKwlAAE0AKyjAABuAABAAK5HAK4FAK3dAAAIAAAyAABWAK9lAK8FAABEAABWALDXALCnALBjAAD0AABAAACEAACCAAAmALblALUZALJFAAEQALTDALMHAABeALObAAAoALSdALRjAADMAABsAAA4AABWALadALZbALYjAABoAABsAAAmAAAyAABKAMODAMNFALsHALnlALijAADOALkbAAAuALmdAAAIAAA4ALpdAAAIALrbAAAuAAA4AMAdAL3lALwbAACmAL2ZALzhAAA-AL1jAADOAABsAAAmAL_hAL8ZAL7jAADmAABAAL-bAADCAAAmAABKAMMbAMLZAMIhAMFlAACmAMHjAACGAABAAMKlAACmAABKAAAyAAA4AABYAAACAU1HARilAN9FAMUPAABMAM8NAMXDAAAQAMpBAMaLAAASAMkZAMddAACOAMfnAACYAMhbAADWAMjjAADKAAB-AMmhAABEAMonAACYAADaAM1bAMyhAMtZAADYAMvLAAFsAMxdAADUAAAyAM0jAADKAABuAM3nAACYAM7hAM6jAADKAAD0AAFUANcLAM_BAAASANTbANKDANDjAADOANFZAAAaANHnAACYANJdAADCAACcANMhAAFsANSjANPZAAEqANRnAACYAADaAABuANVnAACYANbjANYDAADOANahAAFsAAFUAAD0ANwdANpZANgBAACOANoDANjjAADOANlbAADCANnnAACYAAD0AAACANvbANsjAABoANunAACYAAFCAAAmANynAACYAN8ZAN7bAN6jAN3DAADOAN5BAAEsAAACAACcAAA4AAAyAPhPAOoBAOTNAOCDAAAQAOKdAOFZAADEAOHnAAB8AOJhAAC8AADaAOMhAAC8AOOnAAB8AOSZAORbAADWAADCAACaAOVLAAASAOXnAAB8AOlZAOadAADEAOgbAOdjAAEwAOfhAAC8AABsAOkjAOjDAADIAADCAAB-AOnhAAC8AADaAOqnAAB8APMhAO3NAOuDAAAQAO0bAOxZAAE8AOzdAAA4AACOAO2jAABAAAD0APBZAO6LAABKAO-bAO9DAAE4AAACAPAdAAA-AAB0APDLAABKAPLbAPGXAAEuAPKjAPJDAADIAAACAAFCAAAmAPgdAPZDAPQXAAEuAPSjAADIAPYZAPVLAAAyAPXNAAAQAABsAADaAPfbAPcNAAA4APejAABoAABuAAFUAACMAQVBAP6NAPlDAAAQAPnLAAASAPxZAPudAPrhAAA-APtjAACoAACSAPwbAADWAADCAP5dAP4bAP1hAADSAP3jAABoAACSAABQAAAyAP8LAAASAQKZAQFdAQEDAQBjAADMAQDhAAA-AABsAABWAQJbAQIDAAAoAABWAAA4AQUbAQTdAQOjAABoAQShAQRDAADQAABWAABsAAAyAAAmAQ7NAQuZAQjhAQiLAQbbAAAmAQdjAABsAQfdAAA-AQhnAACgAAB-AABYAQlDAAAQAQpbAQoLAAAmAABYAQtnAQsjAACeAABuAAFUAQwDAAAQAQ6dAQ5bAQ4LAQ1hAAB2AQ3jAABoAABuAABYAAAoAACOARTbARIZARHDAREjARBdAABoARDLAAAaAABYARGLAAAaAABYAABWARSdARLjAABoARRLARQhARPnAACgAAEUAAFEAABYAACOARhZARgdARXhAAA-ARfDARejARdVARcnAADGAAFyAABIAAFEAABWAAA4AAEWAUCZASnBAR2dARtNARoDAAAQARqbAADWARsFAACOAACmARvPAADEAR1bARyDAAAoAR0FAACOAABWAAFYASMbAR5NAADWAR7LAAASASFhAR-jAACGASEPASBFAABMASDDAAAoAADOAABAASLPASIFAABMASKDAAAoAAEmAABKASaNASPDAAAQASZFASYjASThAADeASVPAABMASXLAAASAABKAABoAACmASmPASdFAABMASlDASkjAShhAABuASjLAAASAAB2AABoAACmAAA4ATdNASqDAAAQATGbAS_hAS2dASvnAACaASxLAAAmASzFAADUAS1PAAA4AABYAS4jAACGAS6LAAAmAS-PAS9FAABMAADOAADgATFFATCPAABMATELAAAmAABKAABEATchATTjATSFATLnAACeATNPAABMATPLAABsATRdAADkAADcAACmATbFATanATXPAABMATZLAACgAADgAAD0AACmAAE0AT3PATgFAABMATwLATvhATkdAAAyATqbATnDAAAaATpjAACGAADOATuDATtjAACQAABoAACmAABEAT2bAT1hAT0jAACGAAFcAABEAAFkAUBbAT8hAT7jAACGAABAAUADAT_LAAAaAABKAAEoAAFYAU0hAUZBAUGLAAASAUQNAUPPAUKFAABMAUMDAAAQAUOjAADeAADOAADiAUYPAUTFAABMAUXjAUWDAABuAAFOAAE6AADiAUzFAUcPAABMAUoNAUnLAUgDAAAQAUmbAUjdAADUAUljAABsAADMAAAoAADiAUyLAUxbAUwjAUtdAAFuAUvDAACQAAD2AABAAAFYAADiAAEQAADAAZ_lAWePAU5nAAB8AWFBAVWFAVHDAU-NAABWAVALAABYAVCjAADOAVGZAVFbAAAoAAD0AAFCAVVbAVSZAVLNAAEWAVNLAABYAVPhAABEAVRjAAEsAABsAVUhAABEAADaAAAuAWEdAVrDAViZAVbNAAD2AVdjAADMAVfLAAAyAVhbAAAoAAD0AVqhAVlNAAEoAVnLAABKAVpbAADQAAAmAADaAWDbAVuNAAA4AV6ZAVxXAAEuAV5VAV0hAAA-AV2LAAAyAV4jAABoAABsAAAAAV8XAAEuAWCVAWBLAWAhAABKAADaAAAwAAAAAAAuAAAIAWdZAWchAWTbAWKNAAE8AWMdAAA-AWSFAWPDAAE2AWRLAABKAAACAAAIAWVdAAA-AWXLAABKAWbNAWajAABAAAB-AAFoAACyAABeAYqFAXrBAW-DAWjhAABEAWvNAWmLAAACAWsZAWpdAACOAWrnAAFQAACiAWunAAFQAADaAW1ZAWybAAAoAW0dAACOAAA4AW5LAW4nAAC2AADaAW9dAW8bAADCAAAmAAAyAXWdAXBhAABEAXDZAACOAXPLAXObAXHNAAB0AXJXAAByAXNVAXMnAAC2AADaAAAEAAAuAXVNAXUbAXTjAABoAABmAAAuAAAwAXqNAXhLAXanAAC2AXgbAXdZAAAmAXfhAABEAACaAAAuAXpZAXobAXlhAABEAXnnAAESAACiAAAuAAAyAAAMAYNDAYMZAX_bAXwhAAE2AX0LAXznAACwAACyAX2dAADCAX-nAX9VAX6NAAEIAX8jAADOAABsAADsAACiAYFNAYCnAAFQAYEjAADOAAD0AYLdAYIhAAA-AYKjAADOAAFwAAA4AABeAYpZAYobAYfNAYYhAYTLAAAmAYVXAAE-AYXdAAA-AADwAYaLAAAmAYenAYdjAACeAABuAACyAYndAYihAAA-AYmVAYljAABoAABuAAAGAAAMAAAuAABeAZ-dAZdZAZGbAYvhAAA-AY9BAYyDAAAoAY8NAY1XAABiAY7VAY4jAABoAY6LAAAmAACSAAAAAABWAZFVAZAjAABoAZELAZDNAAAmAAFEAABYAAF4AZcNAZJhAAA-AZVBAZUDAZNXAAEKAZTVAZQnAAEMAZSjAADMAAD0AAAAAAAuAZbVAZajAZZnAACeAACyAAFwAAF4AAFMAZ9LAZwNAZnhAZibAAB2AZmBAZlDAAACAAAuAABeAZvBAZsjAZrnAACeAADaAZuDAAACAABmAABeAZ8bAZ7VAZ0jAABoAZ6hAZ5BAZ4DAADQAABWAABeAAFKAAF4AAFMAABaAAAIAdnFAcQDAbDBAakNAaPdAaGZAACOAaOhAaJnAACMAaLLAAACAaNPAABWAADiAADAAadhAaSnAAEAAaUjAABuAacbAaXPAABWAaZLAAACAabZAAAoAAAyAABoAajZAagPAABWAaiLAAACAABKAAA-Aa6PAaxhAaonAAF0AaqjAABuAawbAatLAABYAavZAAAoAAE6AAD0Aa5ZAa0LAABYAa2bAAAoAa4dAACOAAB2AADAAbCbAa9ZAAAoAbBhAbAjAABuAABAAADAAAFYAcPZAbuNAbthAbQdAbJnAACaAbLbAADCAbNXAAD8AbPjAADmAAD0AbYnAbTLAACgAbVVAAEIAbXPAABWAADsAbibAbbLAAAmAbdPAABWAbhXAbgVAADuAADsAADwAbsjAblPAABWAbnLAABsAbrXAbqVAADuAADsAADwAABoAAC6AcCLAb5PAb4hAbzdAAAyAb1bAABQAb3jAACSAABoAAC6AcBbAcAhAb9dAADCAb_jAACGAABAAAC6AAFYAcIbAcHhAcGjAACGAAFgAAC6AcOdAcNhAcMjAADmAAFgAAC6AAFoAABeAdIBActNAcsjAchhAcWnAACeAcgbAcZdAABgAcbPAAFEAcdLAABsAcfZAACGAAAyAAAuAcrZAckdAACOAcqbAcnPAAEWAcpLAAAmAABKAAAuAADAAAFaAc7PAcwLAABYAc6hAcznAAF0Ac5jAc4bAc3ZAACGAAAwAAAuAADGAAEiAdHdAc-ZAACOAdGLAdFjAdEbAdDnAAB-AACEAAAuAABAAAAwAAAMAdmhAdRNAdQjAdPZAdObAACGAAAuAABeAAFaAddPAdcLAdbZAdWnAACgAdajAdZbAACGAAAuAADGAABeAAACAdlLAdkbAdjjAdiZAACGAABeAABAAAAuAAACAAC6AejBAeIDAd7ZAdwNAdvdAdunAAEMAACYAAAIAdybAAAoAd6PAd5dAd4nAd3VAAB4AAF4AACYAAAIAAFMAeHhAeALAd_nAACgAACYAeGPAeFnAeEVAAB4AAF4AACYAABaAADAAeQNAePjAeObAeNnAACeAACYAAAuAADOAeiPAehjAegbAeZhAeYVAeXnAAB4AACYAAF4AefLAeeVAednAAB4AACYAAF4AAEiAAAuAADOAABWAe_ZAe-hAerNAeqnAepdAACaAAAIAACYAe1PAewLAevdAAAyAAAIAe0bAezjAACGAAFcAAFkAe9DAe8LAe7bAe6nAACgAACYAAFMAABYAABWAABEAABeAxyfApNHAkElAgdFAfiBAfHZAABeAfJhAABEAfdNAfUPAfNDAABWAfPLAABYAfRbAAFMAfTnAACYAACgAfaLAfXbAAFkAfZjAAFcAACGAfcdAAAIAAAyAffnAACYAfhdAAAIAACaAf-DAf3NAfmPAABWAfojAADOAfqbAAAuAfyhAftLAAEiAfvVAAF4AfxnAACYAAB4Af0VAAF4Af2nAACYAAB4Af5jAADOAf7bAAAuAf9nAACYAACeAgMZAgBhAADAAgJLAgEPAABaAgGnAACYAgIVAAF4AAB4AgLnAACYAACgAgYNAgXbAgQPAAFMAgSdAAAIAgUnAACYAgWVAAF4AAB4AAAoAgadAAAIAgcnAACYAAEMAh1DAg-BAghhAAC6Ag3NAgsPAglLAAACAgnbAAAuAgpjAABAAgrZAABeAACGAguLAAACAgwZAABeAg2nAgzjAADGAg1bAAAuAACGAACgAg5jAAFaAg7ZAABeAg9bAAAuAACGAhaNAhNPAhCdAAAMAhMZAhFLAAAwAhHjAABAAhJbAAAuAhLnAACEAAB-AACOAhZLAhQhAAEiAhYnAhTjAADGAhVbAAAuAhXZAAAwAACGAAF0AABYAhcjAAFaAhohAhfZAADAAhndAhibAAAuAhmPAhlLAABKAAAmAAEWAACOAh0nAhrbAAAuAhzdAhyPAhxLAhwZAAAyAACGAABsAAFEAABgAACeAjDBAh4ZAABeAiaNAiHLAiCbAh9dAAFoAh_hAAC6AiBjAAFgAADmAiEhAAC6AiGjAAFgAACGAiRPAiKbAAFYAiMhAAC6AiQdAiPjAABAAACGAADCAiThAAC6AiZdAiYbAiXjAABoAACSAABQAAAyAichAAC6Ai6dAiznAiqbAihjAABoAipPAioLAilXAADwAinVAADsAADuAABsAABWAiyLAixPAiuXAADwAiwVAADsAADuAABWAAAmAi5LAi4VAi3PAADsAABWAAEIAACgAjCnAjBbAjAXAi_jAAD0AADmAAD8AADCAACaAjjNAjOPAjHbAAFYAjNZAjKhAADAAjMjAABAAABuAAAoAjYhAjRZAADAAjXLAjWbAjVdAAB2AACOAAAoAABYAjinAjhjAjcbAAD0AjgLAjfZAAE6AAAoAABYAABuAAF0Aj5dAjshAjnZAAA-AjrPAjqLAABKAAACAABWAj4nAj3jAjwbAABoAj2PAj1LAj0ZAAAyAAAoAAACAABWAABuAAEAAkDZAj8hAADAAkCnAkBLAkAPAADiAABWAAACAACMAACOAnmPAlbFAkIdAAAIAkqZAkLLAABaAkZNAkObAAFMAkQVAAF4AkYjAkThAAFKAkVBAABeAkXDAABWAADQAABoAkjhAkcBAABeAkgjAkfDAABmAAACAkinAADaAACeAkpbAkmBAABeAkoDAAAuAAACAAB2AlCbAktNAAFMAlBhAk2BAkxVAAF4AkzjAAFwAk1nAACyAACeAk4DAAAuAlAXAk7VAAAAAk_nAk-jAAD0AADMAAEMAAEKAAA-AlahAlNBAlGVAAF4AlMjAlJLAABYAlLNAAFEAAAmAABoAlZDAlQNAABWAlYXAlTVAAAAAlXjAlWLAACSAAAmAABoAABiAAAoAAA-AmbBAl6DAlfZAABeAlhbAAAuAlrNAlkdAAAMAlqhAlnVAAAGAlpjAABuAABoAAA-AlzhAlyLAlvnAACyAlxjAABuAACeAAAmAl5LAl4XAl3dAADwAAA-AAE-AAAmAl8ZAABeAmKbAmFNAmAdAAA4AmEhAmDjAAFwAADOAAA-AmJnAmIjAAD0AADOAAFQAmahAmXLAmWdAmPnAACiAmRVAADsAmVNAmUjAABsAADOAAEIAADCAmZnAACyAACwAAE2AnJDAmydAmfNAAAMAmpLAmiZAAAyAmkbAAAuAmohAmnnAACiAAESAABEAmxnAmsbAAAuAmwZAmvhAACaAABEAAAmAAC2AnIhAnHZAm8LAm3NAAAwAm5bAAAuAm7jAABmAABoAm-bAAAuAnGNAnFXAnCVAAAEAnEnAADaAAC2AAByAAB0AACOAABEAnlhAnaNAnVZAnSLAnPdAAAyAnRbAAAmAADCAnUnAADaAAC2AnZbAnYdAAA4AACOAAAoAnkLAnfZAnenAADaAAFQAnjdAninAACiAAFQAACOAAACAABEApMnAoBBAnqZAABeAnshAACyAn2bAn1dAn0LAnxNAAFoAnzjAAB-AABAAABKAAA-AoANAn_dAn6FAAAIAn-DAn9LAAACAABKAAE2AAA-AAE8AoxFAoEdAAAIAoeDAoHbAAAuAodNAoSZAoRXAoMVAAAAAoOLAAAwAoQhAADaAABKAAEuAocXAoVVAAAAAobhAoaLAoZjAABsAABoAAAyAAA-AAEuAAA4AooZAohhAADaAonNAomLAolbAAAmAADQAABKAAEoAowNAovjAouLAotbAAD0AAAoAAAyAADMAAD2ApBDAo0bAAAuAo4ZAo3hAADaAABEApANAo_LAo-hAo9jAABsAAEsAABEAABYAAEWApLNApKLApJjApGZAAFCApIbAAD0AAAoAADOAABYAABWAAB8AshlAqCZApRhAADAAptBApUFAAEQApsPAphNApYLAADiApabAAFYApcjAABAApgdApfDAAD2AACQAAFuApjLAADiAprDApmbAAAoApqdAppjAADMAABsAADUAAAQAABMAqBLAp4NApxPAADiAp3FAp0jAAE6Ap2DAAFOAABuAABMAp6PAADiAqAFAp_DAp-jAADOAADeAAAQAABMAAASAreBAqpNAqQPAqHbAAFYAqNhAqKDAAEoAqMLAABKAAAaAqPjAABAAACGAqoFAqZLAqUbAAFkAqWhAABEAqYjAAFcAACGAqbhAABEAqndAqibAqfDAACmAqhjAABoAACQAqmDAqljAADOAACGAAAaAAAyAABMArdDArCbAqthAAE0Aq3jAqwFAACmAqynAAD0Aq2PAq1LAADgAACgAABMAq5FAACmArBnArAPAq_LAq-dAADcAADkAABsAABMAACeArKhArFFAABEArJPArILAABKAAAmAABMArUdArTjArSLArPPAADgArRFAADOAABMAAAmAACGArcnArbLAraFArZPAABYAAA4AADUAAAmAACaAAAQAsQdAr7bAruNArjPAAA4ArtFArmDAACmArojAABoArshArrLAAB2AAASAABuAABMAr6DArxFAACmArzjAABoAr5hAr4PAr3LAABKAAASAABMAADeAAAQAsPNAsOLAsFhAsAPAABKAsEFAsDDAAEmAAAoAABMAsNjAsIPAABAAsMFAsLDAADOAAAoAABMAACGAAASAADWAsaNAsZPAsUbAAFYAsYDAsXFAABWAACOAAAoAADEAsgDAsfbAseFAACmAACOAADWAAAQAwHFAukPAtxBAtMNAs1bAsoZAAEWAsqdAAA4As0hAstDAABWAsvjAAFEAsxVAABIAsznAAFyAADGAAA-AtBZAs4dAACOAtAjAs7LAABYAs9hAAFEAs_nAAEUAACgAABoAtDDAABWAtHjAtGLAABYAAAaAtLdAtKLAABYAAAaAABoAtaZAtZDAtQdAACOAtSbAAAoAtULAABYAtYhAtXjAABuAABoAAB2AAAQAtmhAtlDAtibAtfnAAFUAthjAABuAACeAtkLAABYAAAmAAAQAtoLAABYAtwbAtvjAtudAttnAAB-AACgAAA-AABsAAAmAuNNAuMLAt_ZAt2bAAAmAt4dAAAyAt-jAt7hAABsAt9DAABWAADQAABoAuFdAuCbAAA4AuEDAABWAAAoAuHDAABWAuLjAuKhAABsAAA-AADMAAASAujDAuiLAuZZAuSdAAAyAuUbAABQAuYhAuXjAACSAABoAADSAuddAucbAADCAADWAuhhAugjAACSAACoAAA-AAASAAAQAveBAvdnAu8hAupdAACMAuxDAusbAAFUAuwNAuvjAABuAABoAAA4Au7XAu6jAu1ZAADaAu5LAu4NAABsAAAQAAAyAADIAAEuAvSNAvJZAvILAvBbAAAmAvHXAvEjAAFCAvGDAAACAADIAAEuAABKAvRLAvObAvNdAAB0AAA-AvQDAAACAAE4AABKAvcDAvXbAvWjAAD0AABAAvbZAvadAACOAAA4AAE8AAAQAAB8Av0NAvzLAvynAvlZAvkhAADaAAC8AvxdAvsbAvpjAAB-AvrDAADCAADIAvwjAvvhAABsAAC8AAEwAADEAAB8AAASAwGDAv_dAv-hAv9nAv6ZAACaAv8bAADCAADWAAB8AAC8AwFZAwEnAwDhAADaAAC8AAB8AADEAAAQAxxPAxKNAwrLAwYdAwXnAwOZAAAyAwQbAAA4AwSjAACcAwWDAwVBAAACAAEsAADOAACYAwgZAwbbAAAmAwfjAwenAAFCAACYAABoAwqBAwjDAAACAwpjAwobAwnnAAD0AACYAADCAADOAACOAxJBAw2bAw1nAwwjAAD0Aw0DAwzhAAFUAAFsAADOAACYAxADAw_hAw6jAABuAw-ZAw9nAADaAACYAAEqAAFsAxIjAxHZAxGnAxFdAACcAADCAACYAAAaAADOAAASAxwDAxfBAxUbAxTnAxQhAAFUAxSjAAD0AADKAACYAxYhAxXjAABuAADKAxeZAxdLAxcdAAAyAADUAAFsAADYAxvLAxmZAxlhAxknAADaAACYAABEAxudAxtnAxsbAxrjAAB-AADKAADWAACYAACOAAASAAAQAABMA5WNA13PAzoLAypBAx4DAAACAx6FAABYAycHAyJdAx-bAAA4AyAZAAAyAyEhAyDlAABKAACmAyIlAyHjAABAAACGAACmAyTlAyMhAABKAyQZAyPbAAAmAADCAySjAABAAADmAybbAyWZAAAmAyahAyZjAABsAADOAAA-AACmAyilAyhdAygbAAA4AAAuAAAIAyojAynbAymdAAA4AAAIAAAuAADOAzBhAyslAABKAy0ZAyvdAAAyAyxbAAAmAyzjAABsAABoAzAFAy3DAABWAy_HAy-bAy7dAAA4Ay9jAABsAADMAAAoAABeAAEQAzbZAzEbAAAmAzWDAzRHAzOlAzJXAACCAzLnAACEAzNjAABAAAD0AzQFAABWAABEAzTFAABWAzVdAAAyAAAIAzalAzZjAABAAABuAAE0AznlAzmHAzjDAzgFAABWAzinAACEAADaAzljAABAAABuAABeAADAA12ZA1DBA0CFAztDAABWAz5hAzwbAAEWAzydAACOAz0jAAFEAz4HAz3nAACyAAB-AAAuAz_HAz-lAz9nAACYAACgAABSA0BbAAEWAAAuA0uHA0VDA0GdAAD2A0OlA0JnAACEA0LXAACCA0NhAAEoAACgA0UhA0RbAAAoA0TjAABuAABoAABSA0llA0ebA0ZdAAA4A0bhAAE8A0dnAAEcAACgA0kdA0hnAACqA0jhAAA-AACgAADCA0tbA0odAAA4A0shA0rjAACGAADOAABSAACmA02lA01dA0ybAAA4A00DAAD2AAAuAAAIA08DA07hA06dAAD2AAAIAABSA1CjA1BbA1AhAACGAABSAAAuAADOA1flA1eHA1RDA1IFAABWA1QdA1LXAAAKA1NnAACEA1PhAAA-AACgAAC-A1dbA1UdAAA4A1cFA1XhAAE8A1ZXAACIA1bnAACYAACgAAC-AAEyAAASA1pFA1iDAABWA1ohA1njA1mbAACGAAEyAAFIAABSA11HA10hA1zdA1wDA1vXAAAKAAC0A1ybAAA4AACmAAC-AABEAAASAAC4A4TLA3alA21FA2GBA19hAABEA2FdA2AbAAB0A2CjAAFcA2EZAACOAACGAAAOA2oHA2XDA2KXAACIA2MhAAEmA2OnAACYA2WVA2VdA2SbAADCA2UjAADOAAD0AAAOAABGA2nVA2gbA2fdA2chAAB2A2ejAABoAABuAAAOA2inAACYA2mhA2ljAABsAAD0AAFUAABGA20ZA2thA2sdAAA-AAAOA2vbAAAmA2zDA2yjAADOAAFwAAAuAABeA3ZHA3IBA3HdA3EbA27hAAB2A29XAAFmA2_nAAFqA3DVA3CZAAAmAADaAABGA3GDAAACAAFWAAAOA3OhA3NZA3MdAAA-AAAOAAEYA3YnA3XZA3SbAAAmA3WDA3VjAADGAAF2AAFWAAEYAAF0AABMA36HA3nBA3mdA3lnA3gbAAFqA3ihAACyA3kZAACqAADAAAB8AAAOA3tFA3sVA3rXAAAAAAEuAABGA35ZA34hA3xbAAAmA33DA32nA31dAACaAAAOAAB8AACmAABEAAEQA4SFA4FBA3-DAAACA4EjA4DdA4CbAAB0AAAuAAAOAADIA4RhA4IjAABsA4QDA4PdA4OnA4NZAACaAABeAAB8AAAOAADIAAC6AABMA5VZA4sBA4hhA4gdA4ZFAACOA4fHA4cnAACaA4elAAA-AAB8AABMAAAOA4rlA4qdA4lFAACOA4pHA4onAACqAACgAABMAAAOAABKA5UFA5DlA5CHA4xnAACYA5BVA46DA41XAAAAA45dA44hAAA-AACgAAAOA5AbA4_hA4-dAAA-AAAOAACgAAEyAABGAAASA5ThA5ODA5NVA5MdA5LXA5KHAAAAAAASAAEuAAAOAABGA5SjA5RbAACGAAEyAADgAABKAABYAAC4A70DA7zbA6gZA59jA5kdA5dBAAAoA5fhAACGA5hlAABoA5jFAADCAABEA5uFA5nlAADOA5tPA5qLAABQA5shAACGAABSAAAOA5wBAAAoA58HA57LA56PA51hAACGA55lA54nAADGAACMAABEAAAOAAC-AAAIA6flA6IFA6BdAADCA6HPA6ELAABQA6GhAAE2AABsAAAOA6KBAAAoA6ShA6NdAAA-A6RPA6QLAABKAAC-AAAOA6ePA6dLA6cVA6XdAAAyA6bHA6aXAAAqAAD4AAAIAAD6AABsAAFEAACUA7yLA7TPA64BA6xhA6mFAABYA6olAABKA6uHA6rdAADcA6tjAABuAACUA6wjAABuAACUA6zdAADcA63lA62jAADgAADqAAA-A7GhA7BFA68jAACSA7AHA6_lAABKAACUAABeA7FHA7ElAABKAAEQAABeA7SlA7RHA7MFA7LjAADOAADqA7QjA7PnAADGAADaAADqAABeAADAA7llA7YFA7XdAADCAAAOA7kBA7jHA7ejA7ddAABoAAAOA7inA7hhAACyAADqAACeAABMAAEYA7pFA7odAADCAAAOA7xBA7wHA7vjA7uhAABuAADAAABAAABMAAEQAAC4AADyA9-HA9DFA8kBA8LPA76LAABYA8KZA79dAACOA8JbA8EhA8BlAABEA8DjAACGAACUA8IlA8HnAACYAACgAABSAABUAAC4A8XlA8WdA8PnAACYA8RZAACOA8VVA8UhAABEAADaAABGAAAOA8bZA8adAACOAAAOA8jLA8ibA8hnA8ghAACyAADAAAB8AADyAAC4A9CZA81lA80bA8pnAACYA8zhA8uPA8tLAABKAAACA8yVA8xdAAA-AAAOAABGAAEAAADyA9BhA88PA87bA86jAACGAACUAADyA9AbA8_jAACGAABAAADyAAEGAAFSA9pBA9oPA9ndA9SZA9JnAACqA9RlA9QVA9NLAAAyA9PhAAA-AACgAAD-AAFQA9mLA9bhA9WnAACiA9aVA9ZlAABKAAFQAAD-A9llA9kVA9fXAAAkA9jbA9ijAABoAADqAADyAAD-AADAAAC4AAECAABWA99ZA92lA91dA90VA9vhAAA-A9zPA9yLAAAyAAACAABWAAD-AAECA98hA97bA96jAACGAACUAACmAABEAAFSAAAQ"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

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

theorem checked_weights_020 :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_020 blocker listed)

theorem checked_weights_021 :
    witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_021 blocker listed)

theorem checked_weights_022 :
    witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_022 blocker listed)

theorem checked_weights_023 :
    witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_023 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020
#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0179
