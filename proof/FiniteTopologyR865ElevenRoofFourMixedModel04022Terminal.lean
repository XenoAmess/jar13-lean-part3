module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel04022MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1920, 1760, 1888, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 258, 260, 272, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[130], [40, 80, 528, 544, 1040, 1056], [129], [258], [132], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3180, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3545, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3817, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263913, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393324, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133865, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393961, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394090, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨137824, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397920, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4620, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨137552, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49536, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1290, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨50441, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨263504, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨691, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨774, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨397648, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49925, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1161, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨645, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨137427, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1340, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨397523, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12499, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3283, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052883, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2259, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49155, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨98947, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨196620, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨8403, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9324, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨168067, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨166019, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328716, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨8800, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426723, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458848, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86156, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨3680, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263776, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2656, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426848, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410336, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49840, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨82560, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨149632, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3408, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81925, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1548, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053280, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99072, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨147465, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨168192, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨166144, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨3162, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279561, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨98352, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201216, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨199168, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨83084, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨279680, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨163850, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨82310, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1573609, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197257, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279811, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨291075, ⟨[(3,6), (4,6), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨307456, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨280835, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨280704, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨297216, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨361824, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296192, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98693, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨557066, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1082083, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4233, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨1981440, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197936, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1081424, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163900, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨99850, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨102922, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨98310, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1114208, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100944, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148789, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨107088, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409701, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4362, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨590602, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2384, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49205, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨8528, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114960, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165045, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨82691, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨590473, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨86537, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨540681, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨426086, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263397, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263526, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨437, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨295946, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨197386, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨296067, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨147900, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨410064, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133386, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393306, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397670, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410086, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147850, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨83465, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1085450, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨6234, ⟨[(1,7), (3,7), (1,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6252, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85587, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81971, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨51408, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1068160, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨53436, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨148608, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨591360, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨329216, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330240, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨165990, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165968, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328528, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327776, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133257, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨149605, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3301, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197765, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨281093, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨196666, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197811, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨409683, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨458838, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572972, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295776, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557836, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨294992, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198752, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149587, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082208, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198789, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨198742, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53513, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557449, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨278611, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279395, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279381, ⟨[(0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278629, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065043, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065813, ⟨[(0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065827, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1065061, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572954, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065424, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541066, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨541324, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨1065696, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278992, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279264, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541824, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨83130, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨85216, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592992, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592982, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85206, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164233, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1118220, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164620, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨1118341, ⟨[(3,6), (4,6), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1069065, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨85097, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52313, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50314, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨561283, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨52454, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148739, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨101468, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57552, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589836, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨90336, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84192, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3430, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨459475, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393689, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8421, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426469, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1594, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨52581, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101728, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148154, ⟨[(1,7), (3,7), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨148108, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101603, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133644, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨101589, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394076, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179738, ⟨[(1,7), (3,7), (1,8), (4,8), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180522, ⟨[(1,7), (3,7), (2,8), (4,8), (1,9), (2,9), (3,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨100704, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106848, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2277, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165382, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨85347, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49798, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨84323, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2406, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148997, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165424, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨99596, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨53386, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1081446, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295014, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197894, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨200966, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨198918, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591110, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨328966, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨164537, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨329990, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨8550, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327766, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114198, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50745, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102668, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨149043, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3670, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263766, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410326, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨401545, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨100579, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4412, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168454, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨166406, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114581, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297091, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨90467, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83257, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨329861, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨328149, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82352, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨8790, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57941, ⟨[(0,7), (2,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51797, ⟨[(0,7), (2,7), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2646, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297478, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨100565, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101482, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106709, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106723, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197049, ⟨[(0,7), (3,7), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨295651, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BXANAl_LASGTAErhAAGXAABeAAIlAAESACgRAALfAAByABTDAA2HAAPFAAAoAAjdAASBAADOAAUJAAAUAAWPAABmAAYZAADAAAaVAAAgAAcjAADgAAebAABSAAgnAADCAAipAAC2AACoAA1PAAmJAAAUAAoBAAAGAAqZAADAAAsVAAAgAAujAADgAAwbAABSAAynAADCAA0pAAC2AACoAACYABEdAA5BAADOAA7PAABmAA9FAAAoABDjABAJAAAUABCZAACAAACmAAEUABSPABHBAAAGABJFAAAoABLpAAC2ABRVABOJAAAUABQnAAEGAADUAAB8AACYAB5PABqHABXdAABmABpBABaFAAAwABcJAAAUABeZAACmABgnAADQABiVAAAuABkbAABSABmjAACOABopAAC2AACoAABAABsdAABmAB4BABvpAAC2ABxFAAAwAB3VAB0JAAAUAB2nAAEGAACiAADeAABAACPHACOdACNBAB-FAABsACAJAAAUACCZAADSACEVAADyACGbAABSACIjAAB0ACKnAADUACMpAAC2AACoAAHwAACYACfBACedACTpAAC2ACdVACcjACXJAAAUACZFAABsACbZAACAAAD0AACIAADeAACYAAHwAEqfADlDADMHAClFAAC0AC5PACoBAABCACqJAAB-ACsdAABmACuZAACyACwVAACwACybAABSAC0jAACIAC2nAACiAC4pAAC2AACoADLdAC8JAAB-AC-ZAACyADABAABAADCVAACwADEbAABSADGjAACIADInAACiADKpAAC2AACoAACYADaPADPBAABCADRdAABmADTpAAC2ADVJAAB-ADZjADYZAACAAAFuAAB0ADkdADdBAABAADfJAAB-ADjjADiZAACAAACmAAEUAACYAEHdADoPAABmAD8HAD7BADsFAABsADuJAAB-ADwZAADSADyVAADyAD0bAABSAD2jAAB0AD4nAADUAD6pAAC2AACoAAAGAEGBAD_JAAB-AEFZAECpAABwAEEjAACAAADoAADAAAAGAEdHAEcPAEbBAEMFAAAwAEOJAAB-AEQZAACmAESnAADQAEUVAAAuAEWbAABSAEYjAACOAEapAAC2AACoAACWAACYAEpBAEoPAEhJAAB-AEnZAEkpAABwAEmjAACAAADoAADAAACYAACWAACaALLFAGaDAEvJAAAAAF7fAEyRAAAoAFIjAE1XAABeAE3lAADWAE5HAACIAFBPAE8BAAAwAE-dAAGyAFAVAAGuAAB8AFHdAFEBAABAAFGZAAHqAACmAACYAFePAFLBAAAwAFNdAAGyAFdHAFQVAABuAFSZAAAaAFUXAABeAFWnAACiAFYbAABSAFalAAHCAFcpAAHAAACoAAB0AFyHAFhVAABuAFxdAFkpAAHAAFmXAABeAFoBAABAAFqZAAAaAFsbAABSAFulAAHCAFwnAACiAACoAAEEAF4dAF1BAABAAF3XAABeAAEUAF6XAABeAABoAF9RAAAoAF_XAABeAGZlAGOPAGDdAAFYAGFBAAAwAGJHAGIjAAAMAAB4AGNZAGMjAAAYAAB0AAE4AGYjAGRHAAAMAGVBAGUdAAC-AAAeAGXZAAAYAACmAAB4AACaAI2HAHRBAGePAAAwAHIdAGhVAABuAGjjAAB0AG1RAGmJAAAUAGofAAAsAGqZAAAaAGsXAABeAGunAADUAGwbAABSAGylAAFCAG0pAAFKAACoAHFfAG4pAAFKAG6XAABeAG8JAADGAG-ZAAAaAHAbAABSAHClAAFCAHEnAADUAACoAHHZAAAaAAB2AHKVAABuAHMXAABeAHQlAHPjAAAMAABoAACGAIVRAH4fAHVJAAAUAHXjAAFqAHZVAABuAHpPAHcdAAAeAHeZAAAaAHgXAABeAHinAAEqAHkbAABSAHmlAAEoAHopAAEyAACoAHrXAABeAH3dAHupAAEyAHwZAAAaAHybAABSAH0lAAEoAH2nAAEqAACoAABoAH6XAABeAIOPAINdAH-JAAAUAIAVAABuAICjAAGYAIEpAAFUAIGZAAAaAIIbAABSAIKlAAFYAIMnAAFSAACoAABAAIQVAABuAIUlAITjAAAMAABOAADiAIXXAABeAIhlAIgPAIbdAAFYAIdjAAAMAIfVAABcAAF6AAAGAI1fAI0dAIzPAImJAABkAIoVAABuAIqpAAFUAIsZAAAaAIubAABSAIwjAAGYAIynAAFSAACoAAAGAACWAACaAJ2BAJbdAI6PAAAwAJIfAI9RAAAsAI_XAABeAJBlAAFCAJDJAADGAJHVAJGjAAG4AADoAAAgAJURAJLlAAFCAJNXAABeAJPpAAFKAJTVAJSjAAG4AACIAADeAJajAJXlAAC-AJZVAAG4AAAgAACIAJdPAAAwAJrRAJkfAJhlAAEoAJjXAABeAACYAJqVAJnXAABaAJplAABcAACYAAF0AJ1fAJ0VAJvXAABaAJzjAJylAABcAACYAABoAAAgAAAeAKmfAKRRAJ6lAAEoAJ8XAABeAKIPAJ_dAAAeAKBpAAEyAKHjAKEJAAAUAKGZAAB2AAFuAAB0AKQdAKPjAKMJAAAUAKOZAAB2AACmAAEUAACYAKlPAKedAKVXAABeAKXlAAFYAKdVAKaJAABkAKcjAAEEAADoAAAgAKkVAKhXAABaAKjlAABcAACWAAAgAAAGALARAK1PAK0dAKrlAAFYAKtXAABeAKvpAAFUAKzVAKyjAAEEAACIAADeAABAAK_VAK4XAABaAK-jAK9ZAK8lAAAYAAHwAACmAABOAAAuALKPALJdALElAAFYALIVALHXAABaAACaAAAgAABAAAAGAOfRALOJAAAUANMHAL_fALSlAAEoALqPALnBALWDAAAGALYdAAAeALaXAABeALcZAACmALenAAE6ALgVAAAuALibAABSALkjAAFmALmpAAEyAACoALpdAAAeAABsALsXAABeAL-dAL9BALwDAABAALyZAAE4AL0VAAAiAL2bAABSAL4jAAB0AL6nAADUAL8pAAEyAACoAAH2AACYAMrBAMIPAMFdAMEDAAAGAAC0AMHDAAAGAAC0AMcdAMbDAMMlAAE-AMOjAAB0AMQZAADAAMSVAAAgAMUXAABeAMWbAABSAMYnAADUAMapAAFIAACoAAC0AMiVAMfXAABaAMhDAAAgAAC0AMkXAABeAMqjAMplAMoDAAASAAC0AACGAABoANLDAM2jAMvXAABeAM1dAMyPAADwAM0lAAASAAH2AABsANIPANHdAM6VAAAgAM8XAABeAM-ZAADAANAbAABSANClAAFYANEnAAFQANGpAAFUAACoAABsANKVAAAgAAEaAAC0ANwfANPlAAEoANdPANSdAAAeANcBANbjANWXAABeANYZAAB2ANapAAEyAAFoAABEAABsANrdANoBANnjANiXAABeANkpAAEyANmZAAB2AAFoAABEANqXAABeAAH2ANvVANuXAABaAACYAABQAOeDAOPdAN8PAN1lAAFYAN7VAN4XAABaAN6jAAEEAABEAABQAOGBAN_lAAE-AOFVAOCXAABaAOEjAAF6AABEAABQAOIXAABeAOOjAONZAOMlAAAYAAH2AACmAABEAOdBAOSPAAAGAOcVAOVXAABaAObZAOajAOZlAAAYAACYAABEAABYAACEAABsAAC0ARXDAQEHAPdPAPCBAOlJAAAmAO5fAOolAAIQAOqdAABAAOsXAABeAOuZAACmAOwnAACiAOyVAAAuAO0bAABSAO2jAACIAO4pAACkAACoAO7XAABeAPBlAO-dAAFYAPAjAAAQAAB4AACaAPcdAPXfAPGJAABkAPIVAAF0APKZAAG-APMXAABeAPOjAACIAPQbAABSAPSlAAFYAPUnAACiAPWpAAFUAACoAPZlAAFYAPbXAABeAACaAABsAP5fAPoJAPhjAACIAPjVAAGQAPndAPmBAABAAAEaAAEEAPwdAPrBAABAAPtXAABeAPvjAACIAAE0AP2VAPzXAABaAP1lAABcAACYAP4jAACIAAEEAP7XAABeAQDdAQCBAQBlAQAjAAB0AAB4AACaAACgAAAeAQyPAQZdAQIlAAFYAQUfAQLJAABkAQTVAQOXAABaAQQpAAFUAQSjAAEEAABEAABQAQYVAQXXAABaAACaAABQAQxBAQofAQdJAAAmAQflAAIQAQhXAABeAQlZAQkjAABMAABEAQnpAACkAAFoAQwZAQrXAABeAQvlAQujAAAYAABEAACaAAHaAABsARKBAQ_dAQ2fAABAAQ-VAQ5XAABaAQ9jAQ8lAABcAACaAABEAAG8ARJVARCXAABaARIfARHjARGlAABcAACYAABEAAAeAACEARWfARVjARUVARTZARQXAAAWARSlAAAYAAH2AACmAAAuAABEAACgASFfARyVARrPARgdARdXAABaARflAABcAAHQARkHARjBAAAuAABsARqjARnXAABaARplAABcAAHQAABEARtXAABaARxjARwlAABcAAHQAAHIASEjASDlAR8PAR3dAABiAR7HAR6BAAAQAABsAAAgASCHASBdASABAAB0AAAGAACKAAAgAAHMAAHEAAC0Ae0hAYJFATmDATFRASMJAAAAASOfAAC0ASQXAAG2ASSlAAESASudASlHASWPAACKASYBAABsASaVAAAgAScZAADAASenAAGAASgbAAHSASijAABEASkpAAC2AACoASnBAABsASpPAACKAStjASsVAAHEAAAuAAEUATEPAS9HASyVAAAgAS0ZAADAAS2bAAHSAS4nAAGAAS6jAABEAS8pAAC2AACoAS_BAAAGATDVATCjAAHEAAB0AAB8AACYATHfAAC0ATJlAAESATlXATYPATNBAAGsATRHATQVAAACAACeATTdAAGEATXVATWjAAEuAAB0AAAiATcHATbVAAACAACeATgBATfdAABsAAAeATkVATjjAAEuAAFmAAAuAACaAV6HAUfBAUUPATrdAABsATtXAAGsAUBRATwJAADcATyfAACgAT0lAAESAT2pAAC2AT4VAAAuAT6ZAACmAT8bAAGMAT-jAABEAUAnAAGAAACoAUDlAAESAUTfAUGpAAC2AUIVAAAuAUKJAAB-AUMZAACmAUObAAGMAUQjAABEAUSnAAGAAACoAACaAUWdAABsAUcVAUZXAAACAUblAABQAACYAUejAABEAAEEAVdfAVCRAUjJAAB-AUlVAAG8AUnjAABEAUpXAAGoAU1PAUsZAAHaAUubAAGqAUwnAAGAAUylAAESAU0pAAC2AACoAVBdAU4pAAC2AU6ZAAHaAU8bAAGqAU-lAAESAVAnAAGAAACoAABoAVElAAESAVYdAVXPAVIXAAGEAVKJAAB-AVMVAACEAVOpAAC2AVQZAABYAVSbAAGCAVUjAABEAVWnAAGAAACoAAAGAVcVAVbXAAACAACWAACQAVflAAESAV1PAV0dAVjXAAGEAVzRAVmJAAH6AVoVAACEAVqpAAC2AVsZAABYAVubAAGCAVwjAABEAVynAAGAAACoAACaAABAAV5XAV4VAAACAADiAAHwAW4BAWZPAV-XAAGsAWMRAWBfAACgAWDlAAESAWFdAABsAWHpAAC2AWLVAWKjAAEaAACIAADeAWWfAWPdAABsAWRJAAB-AWVVAWUjAAEaAADoAAAgAWYlAAESAACaAWbdAABsAWrfAWiRAWfXAAGoAWhlAAESAACYAWqjAWllAABWAWpVAWoXAAEuAACYAAAgAADwAW3RAW2VAW1jAWwJAACqAWylAABWAW0XAAEuAACYAACIAAF0AAAeAXqfAXTRAW8XAAGoAW-lAAESAXKPAXBdAAAeAXDJAAB-AXJjAXGZAAB2AXIpAAC2AAFuAAB0AXSdAXRjAXOJAAB-AXQZAAB2AACmAAEUAACYAXpPAXgdAXXXAAGEAXZlAAESAXfVAXcJAAB-AXejAAEEAADoAAAgAXilAAESAXoVAXnXAXmjAAEuAAB0AACWAAAgAAAGAX-PAX9dAXuXAAGEAX4RAXxlAAESAX3VAX0JAAH6AX2jAAEEAACIAADeAX8jAX7lAABWAACaAAB4AABAAYIRAYHjAYClAABWAYGVAYFXAAEuAAHwAAAuAACIAAAGAbFfAZSRAYNXAAGoAYPlAAESAYxdAYSPAAAeAYmHAYlBAYWDAABAAYYJAAB-AYaZAAE4AYcVAAAiAYebAAGqAYgjAAB0AYinAADUAYkpAAC2AACoAAAwAYwBAYpJAAB-AYvjAYsDAABAAYuZAAB2AAAaAAGcAAAwAZRPAZGHAZFBAY2DAAAGAY4JAAB-AY6ZAACmAY8VAAAuAY-bAAGqAZAjAAFmAZCnAAE6AZEpAAC2AACoAAEcAZQBAZJJAAB-AZPZAZMDAAAGAZOjAAB2AAGcAAAaAAEcAACYAbEDAaTHAZWJAAB-AaGPAZrBAZadAABAAZcXAAHmAZelAAESAZgZAACmAZiVAAAuAZkbAAIMAZmjAACIAZonAACiAZqpAAC2AACoAZ9dAZuVAAF0AZwXAAGEAZyZAAG-AZ0jAACIAZ2bAAGCAZ4lAAESAZ6nAACiAZ8pAAC2AACoAZ_jAACIAaFVAaClAADeAaEXAAIIAAEcAAG4AaKdAaJBAABAAAAwAaQVAaNXAAIIAaPlAADeAACYAaSjAACIAAEEAavBAakPAaXXAAHmAaZJAAB-AajVAacdAABAAaelAADiAaiZAahjAABMAAGcAAAaAABuAamdAABAAaujAaplAABWAatVAasXAAEuAACYAABuAAGYAbDPAa8dAazXAAGEAa1lAAESAa7VAa4JAAB-Aa6jAAEEAAGcAABuAbCjAa_lAABWAbBXAAEuAAEcAAB0AAAwAAAoAeHDAdERAcXHAbcJAbTBAbMdAAD8AbOPAAAGAbQjAAEeAbSVAAAgAAEEAbVjAAEeAbXVAAAgAbbdAbaPAAH6AAAwAAG4AcEdAbxBAbgPAAAGAbiVAAAgAbkXAAG0AbmZAADAAbojAAB0AbqbAAHyAbslAAESAbunAADUAbwpAAC2AACoAcDPAb0XAAGEAb2VAAAgAb4jAADwAb6ZAADAAb8bAAGCAb-lAAESAcAnAAFQAcCpAAC2AACoAAAwAcQPAcHBAAAGAcNjAcKXAADoAcMlAABWAAEcAcPVAAAgAAG4AcSVAAAgAcWjAcVlAABWAACGAAEEAcxdAckPAcbJAAH6AcdXAAGEAcjVAcglAACGAcijAAEEAAGcAABuAcwBAcnJAAD8AcpXAAG0AcrlAAESAcvVAcujAAF6AAGcAABuAAAwAc7PAc0BAAAGAc6jAc3lAABWAc5XAAEuAAEcAAB0AdDjAdCVAc_XAAEuAdBlAABWAACYAABuAAGYAduHAdbdAdUBAdJjAAB0AdTXAdMPAAGEAdOJAAD8AdQVAAFwAdSlAAESAACeAAB4AdaPAdXXAAGEAdZlAAESAACaAAAwAdtPAdsBAdljAdgJAAEeAdilAABWAdkXAAEUAACaAdrXAdoJAAA-AdqZAACmAAB2AAB4AAAsAAAeAeGjAd9dAd2PAdzXAABoAd1lAABWAACaAd8BAd5lAABWAd7XAAEuAACaAAAwAeFBAeAlAABWAeEPAeDXAAEuAACaAAAeAAAsAAFqAezRAeajAeVPAeQdAeNXAABoAePlAABWAAIEAeSlAABWAeUXAAEuAAIEAeXlAABWAeZXAAEuAAIEAeyHAepPAegdAefXAAGEAAHsAeoVAenXAekJAABqAemBAAAuAABAAAHsAAGuAexdAewBAevVAeuXAAFwAAHsAAGuAAAwAAGyAACIAAAoAi8FAfxDAfSRAe5XAAG2AfRlAfQjAe9fAADWAfHdAfABAAC-AfCHAAAMAfEPAADuAfGVAADaAAAuAfJHAAAMAfNBAfMPAAAGAABmAfPVAADaAADyAACCAAEKAfwfAfVlAAHCAfvXAfcHAfZJAAAAAfbVAAACAAEIAfiBAffPAAGsAfhdAABAAABmAfqdAfnPAfmVAAF4AAEIAfpjAAEMAACOAfuVAftjAAEMAAB0AAB8AAEKAAByAhHHAgOBAgFdAf8PAf3VAAAuAf5jAAB0Af7XAAGsAACCAf-jAAB0AgCVAgBXAAACAACCAgElAAFCAAEIAgNPAgIXAAGsAgMlAgLjAAAMAACCAAEKAABmAg0RAghJAgWfAgTXAADEAgVlAAEsAAEKAgYVAAA0AggPAgbXAADEAgflAgejAAAMAACCAAEIAABCAgvXAgkVAAACAgofAgnlAACaAAEIAguPAgtdAgslAACYAAEIAABAAABCAgzlAgyjAAAMAACCAAEKAhGfAhFdAhAXAg_PAg6VAAACAg8JAAD-Ag-lAACYAAEIAAAGAhEjAhDlAAAMAAEKAACCAADOAAByAiJBAh0fAhjRAhWlAhNJAAEsAhPdAAFCAhVPAhSXAACaAhUjAAGOAACCAABmAhiXAhZJAADEAhbPAAGsAhhdAhejAAB4AhgVAAGSAAEIAABmAAEKAhzjAhqdAhnlAAC-AhpXAAEWAAEKAhyPAhxVAhuXAAEYAhwlAADYAAEKAAAgAABmAADgAiIRAiHVAh8PAh5XAAEYAh7lAADYAAEKAiGdAiFjAiAJAAC6AiClAAC-AiEXAAEWAAEKAACIAABmAACwAAByAixfAioRAibdAiOPAAAeAiajAiVJAiSlAABIAiUXAAB4AAEKAiZVAiYZAAB2AACmAAAuAACOAinjAiilAifJAABIAihZAAB2AADSAimVAilXAAB4AAEKAAB8AAB0AiwdAivPAiujAitVAAEEAAAgAADgAAAGAADOAi7RAi6PAi5dAi4VAi3jAAEEAACIAACwAABAAABCAAByAkuHAkBDAjiBAjNPAjKfAjDdAABAAjFjAACIAjHVAAAuAjJZAACmAACAAjMRAAAGAAByAjhdAjQfAABAAjgRAjZJAjUjAAB0AjWVAAAgAjYXAADEAACCAjbVAAAgAjdjAAB0AjfZAADAAACAAAByAABmAkAPAj_dAjyRAjnfAAAeAjpVAAAgAjrjAADwAjxXAjuJAADEAjwZAADAAACAAACCAj-fAj1VAAF0Aj3jAACIAj9XAj6JAAD-Aj8ZAAG-AACAAACCAAByAABsAAAwAktRAksfAkTPAkGdAAAeAkSBAkJjAAFmAkLVAAAuAkRlAkOJAAEsAkQZAACmAACAAAEIAABsAkhXAkWJAADEAkgdAkfBAkaVAAAiAkcjAAB0AkeZAAE4AACAAAAwAABmAkrdAkqBAkplAkmVAAAiAkojAAB0AACCAAEKAAAwAABmAAC0AAAoAleRAlHPAlGjAk3dAk0fAAAeAk2VAAEEAABuAlFBAlCfAk_JAk8XAAB4Ak-lAABIAAEKAlBZAAB2AAAaAlEDAAAGAAC0AABsAABEAldBAlcdAlbjAlWfAlRlAlOJAABIAlQVAACeAABuAlVVAlUXAAB4AAEKAABQAlaDAlZVAAF6AABuAAC0AABEAABmAAAwAl-DAl9fAl0BAlxPAlwjAlpJAlmXAAA-AlolAABIAAEKAlvVAlsdAABAAluZAABMAAAaAABuAABEAlzdAABAAABmAl8PAl7dAl6VAl5jAAEEAABEAABuAABsAAAwAAByAAAoBJPJA2cRAq1fAnkDAmvHAmGjAACIAmIVAAAgAmaPAmLBAAAGAmNdAAAeAmTTAmQhAAByAmSFAAAoAABsAmXhAmWFAAC0AAG4AmZXAADEAACCAmkTAmdhAAByAmjdAmgBAABAAmiFAAAoAAEaAAEEAmudAmnBAABAAmrhAmqFAAC0AAAwAmtXAADEAACCAAEEAmxlAAEsAnFPAm0BAAAGAm2dAAAeAm-hAm5TAAByAm7FAAC0Am9XAADEAAEcAnEFAnBTAAAoAnDXAADEAAEKAABsAnNFAnITAAAoAnKhAAC0AnMXAADEAAEKAnXhAnQTAAByAnUdAnTBAABAAAAwAnWXAADEAACYAnfdAnaBAABAAnejAndXAAB4AAH2AABEAnjVAniXAABqAACYAABQAnmlAAEsAnoXAADEApUPAnrdAAAeAofhAoEBAnvFAACgAnxTAAByAn_HAn0ZAACmAn2VAAAuAn4bAADIAn6jAAFmAn8nAAE6An-pAACsAACoAoDZAoCjAAB2AAGcAAAaAoGTAAByAoWHAoVFAoKZAAHaAoMVAAG8AoObAADIAoQjAABEAoSnAAGAAoUpAACsAACoAAEcAoeFAodjAoaZAAB2AocpAACsAAFuAAB0AAEcApTTApAHAoxBAokFAAAwAomZAACmAooVAAAuAoqbAADIAosjAAFmAounAAE6AowpAACsAACoAo_FAo0ZAAAaAo2VAABuAo4bAADIAo6jAAFqAo8nAAEqAo-pAACsAACoAABsApKBApDFAAAwApJjApGZAAB2ApIpAACsAAFoAABEApSFApRjApOZAAB2ApQpAACsAAFuAAB0AABsAAEKAq0dAqFTApYhAAByApwBApbFAAAsAppHApeZAAE4ApgVAAAiApibAADIApkjAAB0ApmnAADUApopAACsAACoApvjApsZAAB2ApupAACsAAFoAABEAqEFAp_HAp0ZAAAaAp2VAABuAp4bAADIAp6jAAFqAp8nAAEqAp-pAACsAACoAqDjAqCZAAB2AACmAAEUAAH2AqzhAqmHAqXBAqKFAABsAqMZAAE4AqOVAAAiAqQbAADIAqSjAAB0AqUnAADUAqWpAACsAACoAqlFAqaZAAHaAqcVAAG8AqebAADIAqgjAABEAqinAAGAAqkpAACsAACoAAAwAquBAqpFAABsAqtZAqsjAAB2AAGcAAAaAqyjAqxZAAB2AACmAAEUAAEKAACYAwpDAq4XAADEAtOPAq7BAAAGAr1dAq-lAAFWAriHArRhArCFAACKArETAABmArGVAAAgArIpAAFOArKZAADAArMbAADIArOjAADwArQnAAFQAACoArhTArUFAAAoArWVAAAgArYpAAFOAraZAADAArcbAADIArejAADwArgnAAFQAACoAAEKArshArlFAACKArnTAABmArrVArqjAAEEAAGcAABuAr0TArvFAAAoArzVAryjAAEEAABEAABQAAEKAspHAsQFAsJhAr6TAAAoAr8jAABEAr-VAAAgAsApAAHWAsCZAADAAsEbAADIAsGlAAHUAsInAAGAAACoAsLTAAAoAsPjAsOlAADqAAEKAACCAsohAshTAsUjAADgAsWVAAAgAsYnAADCAsaZAADAAscbAADIAselAAEQAsgpAADKAACoAsnlAskVAAAgAsmjAADqAAG4AAEcAABsAs9FAs0hAstlAAHUAsvTAAAoAszVAsyjAAHEAAB0AAB8As2TAAAoAs8VAs7jAs6lAAAkAAEKAAB0AADyAtNhAtGTAtBlAAEQAtFVAtEnAAEGAADUAAB8AtMjAtLlAtKZAAAqAAAaAAEcAAB0AABsAu6HAuPhAtkFAtTlAAHUAtVTAAAoAtjdAtYjAABEAtapAAHWAtcnAAGAAteVAAAgAtgZAADAAtibAADIAACoAACYAuIdAt3BAtolAAE8AtqTAADOAtspAAFEAtuVAAAgAtwZAADAAtybAADIAt0jAAB0At2nAADUAACoAuHTAt6jAADgAt8VAAAgAt-nAADCAuAZAADAAuCbAADIAuElAAEQAuGpAADKAACoAAAwAuKVAAAgAuOjAuNlAADqAACGAABoAuxdAukBAuTlAAE8AujTAuWFAAAoAuYpAAFEAuaVAAAgAucZAADAAuebAADIAugjAAB0AuinAADUAACoAAEKAusTAunFAAAoAurjAuqlAADqAAH2AAE0AuwjAuvlAADqAAEKAACCAu5TAu0VAAAgAu4jAu3lAADqAACGAABoAABmAv6dAvRBAu-lAAE8AvIhAvBFAABsAvDTAADOAvHVAvGjAAF6AAGcAABuAvQTAvLFAAAoAvPVAvOjAAF6AABEAABQAAEKAvlFAvchAvVlAAHUAvbjAvYTAAAoAvaVAAHEAAAuAAEUAveTAAAoAvkjAvjVAvilAAAkAAEKAAAuAACCAvxhAvwTAvvVAvqlAAAkAvujAvtZAACAAACmAAEUAAAuAAAwAv5jAv4TAv3ZAv2lAAAqAAH2AACmAAAwAABEAwMFAwDVAwAhAv_lAAAkAACYAwCTAAAoAABmAwLBAwKlAwHhAAHUAwJTAAAoAABmAACGAAAuAwehAwXTAwSVAwRlAAAkAACYAwWjAwVlAAEQAACGAABoAwdjAwcVAwblAAAkAACYAABuAABoAwoBAwnTAwmVAwljAwklAAAkAACYAABEAACEAABmAABsA0FHAygPAxndAw-BAwvVAAAuAwxjAAB0Aw3TAw0FAAAwAw2hAABmAAC0Aw9FAw6hAABsAw8XAADEAACCAAGuAxAlAAFWAxCXAADEAxWTAxTFAxGhAABmAxIVAABuAxKZAAAaAxMbAADIAxOjAAGYAxQnAAFSAxSpAAFOAACoAxVhAABmAAC0AxmhAxlFAxaVAACEAxcZAABYAxebAADIAxgjAABEAxinAAGAAxkpAAFOAACoAAIEAAEKAyfBAyGFAx9hAxsTAAAwAxuXAADEAxwlAAH4AxyZAACmAx0VAAAuAx2bAADIAx4jAABEAx6nAAGAAx8pAAHuAACoAx_TAAAwAyBXAADEAyFlAyEjAAGKAACCAAEKAyIXAADEAyaTAyZhAyMlAAEQAyOVAAAuAyQZAACmAySbAADIAyUjAACOAyWnAADQAyYpAADKAACoAAC0AyejAydlAAGKAAIEAAHsAABAAzyBAzXdAy-FAy3TAymhAABsAyolAAFAAyqXAADEAysVAABuAyuZAAAaAywbAADIAyyjAAB0Ay0nAADUAy2pAAFGAACoAy5hAABsAy7XAADEAy9jAAB0AACCAzSTAzRhAzCVAADyAzEZAADSAzGXAADEAzIbAADIAzKjAAB0AzMlAAEQAzOnAADUAzQpAADKAACoAAC0AzUjAAB0AzWXAADEAAHsAzZXAADEAznTAzeVAzdlAAAkAACYAzmjAzllAzihAAEQAzkFAAGgAAC0AACGAABoAzxhAzwFAztVAzslAAAkAACYAzvjAABEAABoAAGyAABmAz0XAADEAz-FAz9lAz8jAz5hAABEAz7TAAGgAABCAABOAAHwA0ETA0DhA0ClAAEQAAHwAAC0AAAwA1LPA0cdA0JlAAFWA0bVA0MXAABqA0UTA0PhAABmA0TFA0SjAAEEAACIAAC0A0aFA0ZhA0YjAAEEAACIAAEKAAIEAADeA1KBA01FA0qhA0hlAAH4A0pjA0kXAADEA0mpAAHuA0oVAAEaAADeAACIA0sTAAAwA00VA0vXAABqA0zjA0ylAAAkAAEKAACCAACwA1JhA1ATA05lAAEQA07XAADEA0_VA0-nAAEGAACiAADeA1IjA1HVA1EXAABqA1GlAAAkAAIEAABuAACIAAC0AABAA2PBA1-VA1nTA1ahA1RlAAAkA1TXAABqA1ZdA1WFAABsA1YnAAEGAACiAACYA1mFA1dXAABqA1hdA1gjAAG4AACIA1ljA1klAAAkAACYAABoAAC0A1pXAABqA13FA1yhA1tdAABsA1xjA1wlAAAkAACYAABoA12jA11lAAAkAAEKAACCA19jA18ZA17lAAAkAAIEAAAaAACIA2OdA2JTA2EhA2DlAAEQAADeA2IFA2HlAAFAAADeAAC0A2NhA2MFAABsAABuAACwAAF0A2bdA2ajA2ZZA2YVA2VXAAAcA2XlAAAkAAHwAAAuAACmAACIAABABDSfA8tDA5mHA2hjAACIA4jPA3KBA2ldAABAA25hA2oFAAC0A2qTAABCA2sZAACmA2uVAAAuA2wXAAA-A2ynAACiA20bAABGA22lAAEsA24pAACsAACoA27XAAA-A3JTA2-ZAACmA3AVAAAuA3CbAABGA3EnAACiA3GlAAEsA3IpAACsAACoAACCA30hA3NFAAC0A3ddA3QVAAF0A3SXAAD-A3UZAAG-A3WbAAF-A3YnAACiA3alAAEsA3cpAACsAACoA3tTA3gVAACwA3iXAAC4A3kpAACsA3mZAACyA3obAAC8A3qlAAEsA3snAACiAACoA3zVA3wlAADeA3yXAAB6AAEcAAG4A4KdA33VAAF0A4HTA36FAAGyA38XAAD-A3-pAACsA4AZAAG-A4CbAAF-A4ElAAEsA4GnAACiAACoA4JXAAD-AACCA4cTA4bFA4OVAABuA4QXAAICA4SpAACsA4UZAAAaA4WbAAH8A4YlAAEsA4anAACiAACoAABsA4iXA4fVAAB6A4hZAAD2AACAAACCA5BhA4mFAAC0A46dA4pBAABAA45TA4sVAACwA4uXAAC4A4wpAACsA4yZAACyA40bAAC8A42lAAEsA44nAACiAACoAAAwA5AVA49TAACwA4_XAAB6AABoAAEEA5hdA5EBAABAA5aTA5VFA5IVAABuA5KXAAICA5MpAACsA5OZAAAaA5QbAAH8A5SlAAEsA5UnAACiAACoA5ZXA5YVAAB6AAEaAAE0A5gXA5dVAAB6A5fZAAD2AACAAACCA5lVA5kXAAB6AABoAAEEA60BA6NPA5qXAAA-A5yFA5thAAC0A5vTAAAwA5xlAAEsAAEKA50lAAEsA6AhA53TAABCA5_ZA56bAAA4A58pAAA8A5-jAABMAAGcAAAaA6MTA6JZA6EbAAA4A6GpAAA8A6IjAABMAABEA6LpAACsAAFoAAEKA6PdAABAA6ZFA6ShAAC0A6YTA6VXAAICA6XlAAEsAACYAABmA6phA6gTA6dXAAC4A6flAAEsAACYA6ojA6jlAABIA6nVA6mXAAEOAACYAABuAAGYA6zTA6yVA6xjA6ulAABIA6wXAAEOAACYAABEAACEAABmA7qFA7NTA64XAAICA66lAAEsA7EPA69dAAGyA6_hAAC0A7DjA7CVAAGuAAB8AAB0A7MdA7LjA7IhAAC0A7KVAAGuAAAuAAEUAACYA7PhAAC0A7fdA7WPA7TXAAD-A7VlAAEsAAEKA7ejA7ZlAABIA7dVA7cXAAEOAAEKAAAuAACOA7pPA7ojA7jlAABIA7nVA7mXAAEOAAEKAAB8AAB0AABmA8UhA8BTA7uXAAC4A74PA7xdAABmA7zlAAEsA73VA72nAAEGAADUAAB8A8AjA77lAABIA7_dA7-ZAACAAACmAACYAAEUA8TPA8KdA8FXAAD-A8JVA8IjAAEEAAGcAABuA8SjA8NlAABIA8RVA8QXAAEOAAEcAABuAAB0AAAwA8gPA8fdA8ejA8ZXAABoA8blAABIA8dVAAEEAABQAABEAABsA8sdA8rjA8klAABIA8qTA8pVA8oXAAEOAAH2AAAuAAAwAABEAABsBAZHA-ohA9vTA9mBA87FA80PAAAwA82dAABsA84VAABuA86jAABEAAEEA9PdA8-PAABmA9AVAADyA9CjAAB0A9EXAAC4A9GZAADSA9IbAAC8A9KlAAEsA9MnAADUA9OpAACsAACoA9hPA9SjAACOA9UVAAAuA9WXAAC4A9YZAACmA9abAAC8A9clAAEsA9enAADQA9gpAACsAACoA9jXAAC4A9llAAEsAACYA9oXAAC4A9qlAAEsA9udA9tPAABmAAAGAACWA-nFA-OBA-FPA90dAABsA92XAAIGA94jAABEA96ZAACmA98VAAAuA9-bAAIKA-AlAAEsA-CnAAGAA-EpAACsAACoA-HdAABsA-JjAABEA-NVA-MXAAF8AABoAAEEA-QlAAEsA-idA-hPA-UVAACEA-WXAAD-A-YZAABYA-abAAF-A-cjAABEA-enAAGAA-gpAACsAACoAAAGA-mVA-lXAAF8AACWAACQAAAoA_6FA_hTA_IBA-_dA-uPAAAwA-wXAAIAA-yVAABuA-0ZAAAaA-2jAAB0A-4bAAH-A-6lAAEsA-8nAADUA--pAACsAACoA_BPAAAwA_DVAABuA_HjA_GlAABIAACGAAEEA_gPA_bdA_MjAAGYA_OVAABuA_QXAAD-A_SZAAAaA_UbAAF-A_WlAAEsA_YnAAFSA_apAACsAACoA_dlAAEsA_fVAABuAACQAAAGA_xdA_oPA_lXAAD-A_nlAAEsAAEKA_qlAAEsA_wBA_vXA_uVAAFyAAEIAAEKAAAGA_zlAAEsA_5PA_4BA_3VAAAuAAEIAADOAABmBAIjA_9lAABIBABdBAAXAAEOAAHQBAHBBAGPBAFXAAEOAAHQAACKAABsBAYVBARPBAOdBANXAAD-AAHIBAQBAAAuAABsBAXBBAWdBAVXAAFyAAHIAACKAAAGAAHEBBxhBBCTBAdXAAC4BAvPBAgdAABmBAsBBArVBAqjBAllAABIBAnFAAAwBApZAACAAADAAADoAAAgBAulAAEsAACWBA9dBA8BBA7VBA6jBA1lAABIBA3FAABsBA5ZAACAAADAAADoAAAgAAAGBBBjBBAlAABIAACYAABoBBgPBBNdBBGXAAD-BBMFBBLVBBKjAAEEAADoAAAgAAAoBBXBBBWFBBRXAAIGBBVjBBUVAAEaAAAgAADoAAAoBBfjBBalAABIBBeVBBdXAAEOAACWAAAgAAB0BBwBBBldBBkFAABsAAAoBBvjBBolAABIBBuVBBtFBBsXAAEOAACYAAAoAAAgAADwAAAGBC5FBCUdBCBPBB2XAAD-BB8TBB7VBB6jAAEEAADoAAAgBCAjBB_VAAEEAAAgAACCBCTBBCKTBCFXAAIABCJjBCIVAAG4AAAgAADoBCSjBCNlAABIBCRVBCQXAAEOAAEKAAAgAADgAAAGBCqBBCljBCYlAABIBCgPBCbTAAAwBCfVBCeXAAEOAAEKAAAgBCkVBCjXAAEOAACYAAAgBCpPBCoTAAAwAADgAADwBC4PBC3TBCulAAEsBC2VBC1XBC0ZBCzjAAEOAAB0AADAAACWAAAgAADOAAAGBDRjBDQVBDFdBC-PAAEEBDAlAABIBDETBDDXAAEOAAHQAAAoBDPBBDIlAABIBDOPBDNTBDMXAAEOAAHQAAAoAACKAABsAAAgAABEBHSDBENHBDwjBDfBBDcPBDZXAAA-BDblAADqAACaBDedAAB0AAAeBDpFBDihAABEBDoTBDlXAAGcBDnlAADqAACaAAByBDrlAADqBDvXBDuVAAB6AACeAACaBEMXBDzVAAB6BEHPBD2BAAA-BD8TBD5FAAICBD7ZAAD2AAB2BEGhBEBFBEAZAAD2AAB2BEFdBEEZAAD2AAB2AAAsAAByBELdBEKZAAD2AAB2AAAeAAB4BFnBBEkFBEZPBESXAAA-BEYlBEVhAAHUBEXTAAAwAAByAACaBEjdBEclAAE8BEiXBEfTAAICBEhhAABsAAByAACaAAAeBFOhBE5TBEuPBEpXAAA-BEtlBEsjAAGIAAB4AACaBE4dBExlAAE8BE3XBE0jAACCBE2VAAD6AACeAACaAAAeBFNjBFEPBE9XAAA-BFDlBFAdAAEiBFCZAAA2AAAaAACaBFMdBFHlAAEiBFLVBFKXAAEwAACaAABuAAAeAAFqBFmTBFZPBFYZBFTXAAA-BFXlBFWjAAA2AABEAACaAAHaBFldBFclAAE8BFkVBFjZBFiXBFhjAAEwAABEAACaAAHaAABQAAAeAAByBGrFBGQdBF_PBF0XBFtTAAICBFzhBFwVAAFkBFylAACYAACeAAByBF-lBF3hAAHUBF9TBF6VAACGBF8jAAHiAAB4AAByAACaBGPjBGGhBGDlAAEkBGFXAAE2AACaBGOTBGNVBGKXAAHeBGMlAAHgAACaAAAuAAByAAFmBGqPBGfhBGUlAAHUBGeVBGdXBGYTAAHeBGcZBGbjAAE2AAB0AAE4AACaAAAiBGpTBGoVBGjXAAHeBGnjBGmlAAHgAACaAAB0AAAiAAByAAAeBHJhBHATBG3dBGwPAABmBG2jBG1VBG0ZAACAAACmAAAuAAFmBG_PBG-VBG9jBG8ZAACAAAE4AAB0AAAiAAAeBHIdBHHPBHGjBHFVAAEEAABuAAFqAAAwAAAsBHRPBHQdBHPVBHOjAAEEAABEAAG8AABsAACgBIiHBIBFBHsBBHhhBHePBHZdAABsBHbjAABEBHdZAACmAAB2BHgdAABsAAAeBHrTBHkPAAAwBHqdBHnjAAB0BHpZAAAaAAB2AAAeAAByBIAPBH_dBH2hBHxVAACEBHzjAABEBH1ZAABYAAB2BH-TBH5jAAGYBH7VAABuBH9ZAAAaAAB2AAByAABAAAAGBIZBBIYhBIXTBIOdBIHPAABmBIJVAADyBILjAAB0BINZAADSAAB2BIWPBIRjAACOBITVAAAuBIVZAACmAAB2AAAeAAAoAAC0BIhhBIgTBIfPBIedAABmAABAAAAGAAAoAAC0BJOjBJNVBI4PBIndAAEEBIxhBIwBBItTBIsZAACAAADABIvFAAEaAAAoAABABI3FBI2BBI1TAAAwAAByAABAAAC0BJMBBJFhBJATBI_dBI-ZAACAAADAAAAeBJEFBJDdAABsAAAeAAAoBJLFBJKTBJJdAAG4AAAeAAByAAC0AAAGAAAgAACIBO7HBMihBKxFBKATBJVjAABEBJXVAABuBJrPBJaBAAAwBJiRBJdDAAAoBJffAAByBJhdAABmAABABJkdAABmBJqDBJnfAAC0BJpZAAAaAAB2AAF6BJ_dBJ0fBJvRAAByBJxBAABsBJzDAAC0AAAGBJ2BAABsBJ8DBJ5RAAAoBJ7ZAAAaAAB2BJ-ZAAAaAABMAAEEBKwRBKJDBKEfAAC0BKGVAAAgBKIjAABEAAG6BKdBBKUPBKNdAABsBKPfAACgBKRjAABEBKTVAAAuAAG6BKWdAABsBKcfBKZVAAG8BKbjAABEAAEEAABkBKnfBKgVAAG8BKijAABEBKmPBKldAAAeAAHcAAAmBKvPBKudBKrVAACEBKtjAABEAAG6AABAAAAmAAAUBL3TBL2DBLJfBK2RAAByBLABBK5PAABCBK7dAABABK9VAACwBK_jAACIAAEEBLCVAACwBLEjAACIBLIPBLHdAABmAAC6AADcBLdRBLUBBLNdAADOBLPPAAAGBLRVAAAgBLTjAADgAAEEBLWjAADgBLYVAAAgBLcPBLbdAABmAADGAADMBLxBBLodBLhPAABmBLjVAADyBLljAAB0BLnZAADSAAB2BLwPBLrjAACOBLtVAAAuBLvZAACmAAB2AAAeBL1PBL0dAABmAADGAADcAAAABMhDBMgRBMNfBMEBBL9PAAAGBL_dAABABMBVAAAgBMDjAACIAAEEBMGjAACIBMIVAAAgBMMdBMLPAAAeAAAwAAG4BMXBBMQPAAAGBMWdBMTVAAAgBMVjAAB0AAG6AABkBMfdBMePBMbVAAAgBMdjAADwAAG6AAAwAADGAAAUAAAABO6fBNtDBNGRBMnjAACIBM3dBMqBAABABMsPAAAeBMyTBMvFAAAoBMxVAAAgAAEaBM0VAAAgBM2ZAADAAACABM5VAAAgBNFPBNATBM9BAAAGBM_FAAAoAABsBNCBAAAGBNEZAADAAACAAAEEBNgPBNRBBNKdAABABNMjAACIBNQTBNPVAAAuAACqAAAUBNfTBNYdBNVVAAF0BNXjAACIAACqBNeFBNbjAACIBNdVAABuAACqAABsAAAUBNsdBNjBAABABNrTBNqFBNnjAACIBNpVAABuAACqAADcAAAUAAH6BOjRBOSBBN9dBNyPAAAeBN2TBN1FAAAsAAAABN4VAAAiBN6jAAB0BN8ZAAE4AACABOJPBOAjAAFmBOETBODFAAAwAAAABOGVAAAuBOIZAACmAACABORTBOQFBONjAAFqBOPVAABuAAEEAAAAAABmBOeTBOdFBOWjAAFqBOcdBOZPAAAeBObVAABuAAEgAAD8AAAABOiPBOhdAAAeAAD8AAAmBO5FBO4TBOvBBOoPAAAwBOudBOrVAABuBOtjAAB0AACqAAH6BO3dBO2PBOzVAABuBO1jAAGYAACqAAAGAAD8AAAUAAAAAAB-BUXDBRgFBPrBBPYhBPPRBPCfAAC0BPEdAABsBPGPAAAGBPKVBPJTAAAoAABkBPOjBPNTAAAoAABkAAEEBPRfAAC0BPXTBPUPAAAwBPWdAABsAAAeAAAUBPiTBPhfBPcPAAAwBPedAABABPgRAAAoAAH6AAB-BPqfBPpRBPmPAAAGBPodAABAAABmAAAUAAB-BQdhBQCRBP5jBPwTAAAoBPyVAAHEBP2dBP1PAACKAAAuBP4fAAC0AAHYBQBdBP8PAACKBP-TAAAoBQAfAAC0AAHOAAB0BQEfAAC0BQSdBQJPBQITAABmAAAUBQRjBQQTBQPVBQOZAACAAACmAAAuAAAUAAFmBQcPBQbVBQaTBQZjBQYZAACAAAE4AAB0AAAUAAAiAAAeBQ1TBQ0fBQrjBQiRAAAoBQodBQlPAAGyBQnVAAGuAAAuBQqVAAGuAAH0BQvPBQudAAGyAAB0BQzdBQyRAAAoAAIOAAB0AAB-BRTdBRIPBRDVBQ-XBQ9RBQ8fAAAeAAB-AAAUBRCRBRBfAAAeAAB-AAAUBRHRBRGfAAAeAAB-AAAUBRSjBRRRBRQfBRPVBROZAAB2AACmAAAuAAB-AAAUAACOBRfPBReVBRdZBRcRBRbfBRajAAB2AAB0AAB-AAAUAADSAADyAABmBTEBBSVRBR4fBRlPAAAGBRndAABABRxhBRqTAAByBRwjBRvVBRuZAAB2AAAaAABuAAGYBR3VBR2jBR1ZAAB2AABYAABEAACEBSUhBSLTBR8dAADOBR-PAAAGBSKjBSFVBSCXAACCBSEZAACAAAECBSHXAACCBSJZAACAAAECAACuBSNPAAAGBSTdBSSVBSRjAAF6AACuAABuAABkAAB-BSzfBSyTBSlhBSaPAABCBSkVBSddAABABSjjBSgXAACCBSiZAACAAAHoAADkAAA0BSvPBSuVBSpdAABABStZBSsjAABMAABEAAHoAAA0BSxdAABAAAH6AAAUBTDhBTCTBTBjBTAVBS9PBS6dAABmBS8ZAACAAAHoBS_ZAACAAAHoAAA0AACuAAAUAAB-BT0PBTddBTSVBTJjAAEEBTRhBTMTAABmBTQRBTPfAAAeAACuAAAUAABEBTWhBTVTAABmAABuBTcRBTbTBTafAAAeAAB-AABuAAA0BTzhBTqTBTpfBTiRAAByBToVBTnZBTmjAACAAAB0AAHoAAA0AADGBTyRBTxfBTwjBTvZAAB2AAAaAAB0AADGAAAUAABsBUMdBUBhBUATBT_RBT8jBT7ZAACAAACmBT-fAAByAACuAADcAAAwBULjBUKRBUJTBUIZBUHfAAB2AAB-AACmAAAwAADcAABEBUWhBUVTBUUjBUTVBUSZAACAAACmAAAuAAB0AAAwAABsBWLRBVYfBU1TBUchAAByBU0FBUndBUgPAAAeBUiBAAAsBUmjBUlZAAB2AACmAAEeBUzBBUqPAAAwBUyVBUxjBUulAACeBUwXAAB4AACYAAEeAAFcAAD8AAAABVJPBVIVBU5dAAAeBVDhBVCFBU9BAACgBVBZBVAjAAB2AAB0AAGmAAAABVHjBVGZAAB2AAGmAAEeAAGQBVXBBVWFBVVVBVQjBVPZAAB2AAGmBVUhBVTdAABsAAGWAAEeAAGQAAAAAAAmBV0TBVzhBVoBBVnFBVePAAAwBVgdAABsBVmVBVljBVkZAACAAAG-AACIAAF0AAAABVydBVrPAABmBVxjBVwVBVvZAACAAACmAAAuAACIAABAAAB-BWKhBWJFBWABBV_VBV8PBV7jAAEaAACIBV-dAABsAABkAAGQBWIPBWHdBWGVBWFjAAEEAACIAAGQAABAAAAmAAAAAAB-BW_FBWmBBWlTBWahBWRPAAAwBWTdAABsBWZVBWYjBWXZAACAAADAAADwAAAgBWkfBWdPAAAwBWjdBWijBWhVAAG4AAAgAAEeAAH6AAB-AAAUBW-PBWxdBWwVBWrjAAEEBWvTBWuhAABmAAEeAAAUAAAgBW9VBW8fBW7TBW6hBW5jBW4ZAACAAADAAAB0AAD8AAAUAABAAAAgAAAGAAAACICLBkzJBfIHBZtDBX6RBXHFAAAABXhBBXKPAAAGBXYdBXNVAAAgBXPfAABABXRTAAAUBXThAAD8BXVjAAB0BXXZAADAAACABXaVAAAgBXgjBXdTAAAUBXfhAAEeAABmAAEEBXjTAAAUBXvhBXmfAAB-BXuPBXpdAAH6BXrjAAEeBXtVAAAgAAG4AAAwBX5PBX4dBXzVAAAgBX1jAADwBX3ZAADAAACAAABsAAAwBYufBYTTBX-hAAB-BYAFAAAABYKBBYDPAAAmBYFdAABABYHVAAGQBYJjAACIAAEEBYMVAAGQBYQPBYPdAABkAABsBYSjAACIAAEaBYVhAAB-BYhBBYYdAABABYgPBYbjAACIBYdVAAAuBYfZAACmAACAAABmBYjFAAAABYtPBYsdBYnVAAF0BYpjAACIBYrZAAG-AACAAABsAAAwBZSTBY_PBYyBAAAmBY0FAAAABY2VAAGQBY8jBY5hAAEeBY7dAAGWAABsBY-ZAAGmAAB2BZBVAAGQBZRdBZIhBZFjAAEeBZHZAAGmAAB2BZKFAAAABZQBBZNZAAGmBZPjAAB0AAB2AACgAAAeBZshBZVFAAAABZjdBZYBAAD8BZiPBZbVAAFcBZdjAAEeBZhlBZgXAACYAAB4AACeAAAwBZrPBZqBBZnjAAEeBZpZAACmAAB2AAAsAAAeAAByBclFBbCBBaTPBZ8dBZzhAABsBZ1TAAAwBZ3jAAB0BZ5VAAAuBZ7ZAACmAACABaIhBZ_jAABEBaBRAADcBaDTAAAwBaFZAACmBaHfAAB-AAB2BaKTAAAwBaMRAADcBaQjBaPfAACuAAByBaSZAACmAACABardBaWhAABsBagTBaZRAAAUBabfAADGBadjAAB0BafZAAAaAAB2BaifAADGBaqRBalVAAA0BanZAAHoBapjAAB0AACAAAByBa3VBa0hBavRAAA0BaxTAABuBazfAAB-AAAeBa2TAABuAABmBbBjBa6hAABEBbATBa9RAAAUBa_fAACuAAAeAABmAAEEBbyRBbVfBbGhAAB-BbITAAAUBbKjAACuBbMVAAA0BbQPBbPZAAHoAACABbUdBbTZAAHoAACAAABmBbXTAAAUBblhBbcPBbbdAAH6AABABbeVAAA0BbkdBbhZAAHoBbjjAABEAABMAABABbxPBboVAAA0BbwdBbrjAADkBbvXBbuZAAHoAACAAACCAABAAABCBcQfBb1hAAB-Bb_TBb-PBb5dAABkBb7VAABuBb9jAACuAAF6AAAGBcPdBcOPBcDjAACuBcJVBcIXBcHZAAECAACAAACCBcNXBcMZAAECAACAAACCAAAGAADOBckPBcjdBcahBcVVAACEBcXjAABEBcZZAABYAAB2BciTBcdjAAGYBcfVAABuBchZAAAaAAB2AAByAABAAAAGBebBBdqhBdTTBc2dBcrPAABmBctVAADyBcvZAADSBcxRAAAUBczfAAB-Bc1jAAB0AAB2BdCPBc5jAACOBc7RAAAUBc9fAAB-Bc_VAAAuBdBZAACmAAB2BdIVBdFRAAAUBdHfAAB-AAAeBdOXBdLRAAAUBdNfAAB-AAAeBdQRAAAUBdSfAAB-AAAeBdVfAAB-BdfjBdcPBdZdAAB0BdbRAAIOAAAoBdedAAB0AAGyBdpRBdkdBdjVAAH0AAGuBdoPBdnVAAAuAAGuAAGyAAAoBeGRBeFfBd4dBdvPAAAeBdxVAAAiBdzTAAAUBd1jAAB0Bd3ZAAE4AACABeCPBd7jAAFmBd9TAAAUBd_VAAAuBeBZAACmAACABeETAAAUAABmAAC0BeQjBeJdAAB0BePPBeOTBeNfAAHOAAC0AAAoAACKBeaTBeZVBeWdBeVfAAHYAAC0BeYPAAAuAACKAAHEAAAoBevhBemTBeffAAB-BehRAAAUBelPBekdAABmAABAAAAGBeofAAB-BeuPBetdBesRAAH6AAAoAABAAAAwBe5RBe4fBezTAAAUBe3PBe2dAAAeAABsAAAwAAC0BfHfBfGdBfFPBfCVBe_jAAEEBfBTAABkAAAoBfETAABkAAAoAAAGAABsAAC0BhihBfLfAAB-BgZDBfkRBfPFAAAABfRTAAAUBfbBBfUdAAD8BfWPAAAGBfaVBfZjAACqAAGYAABuBfjPBfedAAH6BfiVBfhjAACqAAB0AABuAAAwBf2BBfrTBfoPAAAmBfqdAAD8AAAeBftFAAAABf1jBfwdAAD8Bf0PBfzVAAEgAABuAAAeAAFqBgMdBgBPBf6TAABmBf8FAAAABgAjBf_VAAEEAABuAAFqBgLjBgITBgHVBgGZAACAAACmAAAuBgKFAAAAAAAwAAFmBgYPBgVTBgUVBgTjBgSZAACAAAE4AAB0AAAiBgXFAAAAAAAsAAAeBhBRBgoPBgddAAH6BgnBBggTAAAUBgiFAADcBgmjBglVAACqAABuAACIAABABg4BBgrTAAAUBgzdBguFAABsBgyjBgxVAACqAABuAACIBg3VBg2jAACqAACIAAF0BhAdBg_jBg8TAAAUBg-VAACqAAAuAACIAABABhhjBhSdBhRVBhGPAAEEBhMTBhLBBhKZAACAAADAAAAGBhQBBhPFAABsAAAoAAAGAAAgBhgBBhfPBhaTBhZVBhYZAACAAADAAAAgBheFBhdVAAEaAAAgAAAoAAAeAABAAACIBjUFBiPTBhmDAAAABhoRAAAUBh8fBhzBBhsdAADGBhuPAAAwBhyVBhxjAAG6AADwAAAgBh7PBh2dAABkBh6VBh5jAAG6AAB0AAAgAAAGBiGBBiFjBiEVBiBdAAG4BiDPAAAwAAAeAAAgAACIBiOPBiNdBiMVBiLjAAEEAACIAAAgAABAAAAGBiRDAAAABi_fBisRBiZBBiWPAADcBiYdAADGAABmBijdBicPAAAeBiijBihVBigZAAB2AACmAAAuAACOBirPBiqVBipjBioZAAB2AADSAAB0AADyAABmBi2BBi1jBi0VBixPAADMBizdAADGAABmAAAgAADgBi-dBi9PBi8VBi7jAAEEAADgAAAgAAAGAADOBjTRBjKBBjJVBjIjBjFPAADcBjHdAAC6AABmAACIAACwBjSPBjRdBjQVBjPjAAEEAACIAACwAABAAABCAAByBkGTBjXRAAAUBj_DBjsBBjjfBjcPAAAmBjedAABABjiVBjhjAAG6AABEAACEBjrVBjqjBjnPAAAmBjpdAAHcAAAeAABEAAG8Bj2PBj1dBjwfAABkBj0VBjzjAAEEAABEAAG8AABsBj-dBj9fBj8jBj7VAAG6AAAuAABEAACgAABsBkFfBkEVBkDjAAG6AABEAAAgAAC0BkyjBkxVBkePBkLdAAEEBkXfBkWBBkRDBkQZAABMAAAaBkVRBkUZAAB2AAAaAAAoAABsBkdRBkcBBkbDAAAGAAC0AABsAAByBkwBBkpRBkodBkjDAAF6BknfBkmZAAB2AAAaAAC0AABmBkvDBkufBktdAABAAABmAAByAAAoAAAwAABuAABEB3nRBqyfBmzDBlkHBk5jAACIBk7VAAAgBlRPBk-BAAAGBlGhBlBFAAC0BlDTAAByBlFdAAAeAAG4BlMTBlJFAAAoBlLdAAAeAABsBlOdAAAeBlQZAADAAACABljdBlahBlVFAAC0BlXBAABABlZTAAByAAAwBlcBAABABlgTBlfFAAAoAAEaBliZAADAAACAAAEEBmGFBlvBBlohAAC0BlqTAAAoBlsPAAAGBludAABAAABmBlxhAAC0BlzTAAAoBl9dBl2PAAAeBl8jBl7VBl6ZAAB2AACmAAAuAACOBmFPBmEVBmDjBmCZAAB2AADSAAB0AADyAABmBmcBBmJPAAAGBmLdAABABmVhBmOTAAByBmUjBmTVBmSZAAB2AAAaAABuAAGYBmbVBmajBmZZAAB2AABYAABEAACEBmohBmfTAAByBmnPBmidAAAeBmmjBmlZAAB2AAAaAAB0AAAwBmsPBmrdAAAeAABsBmydBmxjBmwZAAB2AACmAABEAABsBp5HBogBBndFBnAhBm5PAACgBm7dAABsBm9VAAG8Bm_jAABEAAEEBnKTBnDdAAAsBnFPAAAwBnHjAAFqBnJVAABuAAEEBnUdBnNPAAAeBnPVAAAiBnRjAAB0BnTZAAE4AACABncPBnXjAAFmBnZVAAAuBnbZAACmAACAAABmBn5dBngPAAAeBnshBnjTAAByBnlVAAAiBnrXBnojAAB0BnqlAACaAAHgAAHeBn4lBnvVAAAiBnxXAACaBn3TBn0ZAAE4Bn2jAAB0AAE2AAHeAAHUBoLPBn8jAAFmBoGhBn_TAAByBoBVAAAuBoFXBoElAACaAAHgAAHeBoKlBoJXAACaAAE2AAEkBoXXBoOlAACaBoWhBoRTAAByBoVVBoUjAAB4AAHiAACGAAHUBofTBoahAAByBoeVBodlAACeAACYAAFkAAICBpkFBo7hBokTAAByBoyPBondAAAeBoxlBoqVAABQBosZAAHaBouXAACaBowjAABEAAEwAAE8Bo0ZAAHaBo6XBo3lAACaBo5jAABEAAA2AAA-BpRTBo-jAAFqBpIPBpBdAAAeBpHlBpEVAABuBpGXAACaAAEwAAEiBpQXBpLlAACaBpPdBpOZAAAaAAA2AAEiAAA-BpdPBpUdAAAeBpclBpXXAACaBpbjBpaVAACeAAD6AACCAAE8BpjXBpglAACaBpijAAB4AAGIAAA-BpwPBpndAAAeBpvlBpqXAACaBpuTBpthAAByAABsAAICAAE8Bp4XBpzlAACaBp3hBp2TAAByAAAwAAHUAAA-BqXjBp8XAAB4BqWVBqDPBqAdAAAeBqCZAAB2AAD2BqVBBqQTBqHhAAByBqNFBqKdAAAsBqMZAAB2AAD2BqPZAAB2AAD2BqUFBqTZAAB2AAD2AAICAAA-AAB6BqpBBqgFBqflBqcXAACaBqeVAACeAAB6AADqBqohBqjTAAByBqnXBqmlAACaAADqAAGcAABEBqtPBqsdAAAeAAB0BqxXBqwlAACaAADqAAA-BxYDBttHBsWhBrPFBq4jAABEBq6VAAAgBrGdBq9BAABsBrFlBrAPAACKBrCTAAAoBrEXAAHQAAEOAABIBrOPBrNlBrKTAAAoBrMXAAHQAAEOAABIAAEEBr1dBrgBBrTPAAAGBrVTAADOBrflBrYVAAAgBraXAACWBrcZAADABrejAAB0AAEOAAEsBrmjBrjPAADwBrlTAADgAAAwBr0lBrtPBrqVAAAgBrsXAACYAAEOBrzTBrwVAAAgBryXAAEKAAEOAAAwAABIBsJPBr4BAAAGBsCTBr7jAADgBsBlBr-VAAAgBsAXAAEKAAEOAABIBsIXBsFjAADoBsHVAAAgAAG4AAIABsVXBsQTBsNjAACCBsPVAAAgAAEEBsSVAAAgBsUjAADoAAEEAAD-BtGTBspPBsaBAAAGBsmdBsdjAADwBsllBsgVAAAgBsiFAAAoBskXAACYAAEOAABIBsoFAAAoAABsBs9dBs0BBstjAAB0BszlBswVAAAgBsyXAACWAAEOAABIBs2FAAAoBs8XBs5jAADoBs7VAAAgAAEaAAIGBtFXBtAFAAAoBtCVAAAgBtEjAADoAAEEAAD-BtsXBtbPBtOdBtLjAABoBtNlAACYAABIBtQBAAAGBtSVAAAgBtUjAADoBtalBtZFBtYZAADAAACAAABsAABIBtrdBtgBBtflAACWAAEsBtiVAAAgBtkjAADoBtqlBtpFBtoZAADAAACAAAAwAABIAABmAAC4BvfhBuOFBuBjBtyVAAHEBt6PBt1BAAAGBt3dAACKBt5XAAHIAAFyBt-dBt9BAABsAAAuBuAXAAHIAAD-BuNlBuKdBuFBAABsBuHPAACKBuJXAAHQAAEOBuMXAAHQAAEOAABIBuoTBuZdBuYlBuTPAABmBuVBAADOBuXVAAEIAAAuAAEsBujPBuilBudBAAAGBufXAAEKBuhVAAEIAAFyAAEsBunXBumlAAEKAAEsAAD-BvCBBurPAAAGBuxdBuwlBuvVAACQAABuAAEsBvBjBvAVBu_XBu-ZBu9bBu8lBu7nBu6pAACoAACsAAFSAAEsAAF-AAAaAAD-AABuAAGYBvMdBvLPBvKVBvHjAAEEBvJlAACGAABIAABuAAAwBvePBvdXBvcVBvbZBvajBvZbBvYlBvXnBvWpAACoAACsAADUAAEsAAH-AAB0AAAaAABuAAIAAAAwBwZTBviFAAAoBv8BBv7lBvqdBvnVAACQBvpXAACWAAF8BvsPAAAGBv6VBv5XBv4ZBv3bBv2jBv1nBv0pAACoAACsAAGAAABEAAF-AABYAAD-AACEAAEsBwGPBwFdBwEjBwBVAAEEBwDXAABoAAF8AABEAABsBwYdBwXXBwWjBwVZBwUVBwTbBwSlBwRnBwQpAACoAACsAAGAAAEsAAIKAAAuAACmAABEAAIGAABsBwjBBwiXBwhlBwedAACWBwgPAAAGAABmAAEsAAC4BxPFBw8dBwrPBwqXBwplAACYAAEsAAC4Bw7jBw6VBw5XBw4ZBw3bBw2lBw1nBw0pAACoAACsAADQAAEsAAC8AACmAAC4AAAuAACOBxOPBxNVBxMjBxLXBxKZBxJbBxIlBxHnBxGpAACoAACsAADUAAEsAAC8AADSAAC4AAB0AADyAABmBxXPBxWdBxVVBxUjAAEEAABEAABuAABsAAAwB0gHBzTBByeFBx1hBxqPBxfdAABsBxhjAABEBxplBxkTAAAwBxmVAAAuBxoXAAH2AAEOAABIBxsdAABsBxujAABEBx0XBxzlBxyVAABQAAEEAABIAABoByJTBx4PAAAwByCdBx7jAAB0ByBlBx-VAABuByAXAAEcAAEOAABIByIXByFVAABuByHjAAGcAAEEAAD-BydXByUPByNjAAEUByTlByQdAACYBySZAACmAACAAABIBycdByblByYVAAB8ByanAADUAAEGAAEsAABmAAC4By8TBy7hBysdByjPAABmByljAAB0ByrlByoVAAB8ByqXAAEKAAEOAABIBy2PByvjAACOBy1lByyVAAAuBy0XAAEKAAEOAABIBy6XBy5lAAEKAAEsAAD-AAC0BzSXBzRlBzIPBzBdAACYBzDjAAEUBzHhBzGVAAAuAAGuAAC0BzQdBzPhBzMjAAB0BzOVAAB8AAGuAAC0AAGyAAEsAAICBz7PBz6dBzxFBzihBzZTAABmBzbVAACEBzdjAABEBzhlBzgXAACYAAEOAABIBzsTBzljAAGYBzrlBzoVAABuBzqXAACYAAEOAABIBzwXBzvlAACYAAEsAAC4Bz5hBz0TAABmBz4XBz3lAACYAAEsAAICAAC0AABAB0fXB0YFB0XlB0MhB0BTAAEKB0FZB0EpAAFoAACsB0LbB0KpB0JjAABEAABMAAA8AAA4B0WTB0PZAAAaB0VbB0UpB0TjAAGcAABMAAA8AAA4AABCAAEsB0ehB0dTB0clAAEKAAEsAAAwAAC0AAA-B3mjB1lPB1IhB0pdB0mVAAEEB0oXAABoAAB6B1HBB0yTB0tXAACCB0xVB0wZAACAAAD2AAB6B04FB01XAAE0B03VAAEaAAB6B1GVB1FXB1EpB1DZB1CbB1BlB1AnAACoAACiAAEsAAH8AAAaAACsAAICAABuAABAB1kFB1RdB1MVAAEEB1QTB1PXAABoAAB6AACwB1jBB1UTAAAwB1iVB1hXB1gpB1fZB1ebB1dlB1cnAACoAACiAAEsAAC8AACyAACsAAC4AACwAABAAAC0B2_BB2WhB2BdB1wTB1rXAACCB1vVB1uZAACAAAD2AAB6B1yFAABsB2AVB1_XB1-pB19ZB18bB17lB16nAACoAACiAAEsAAH8AAAaAACsAAICAABuB2VVB2GTB2FXAACCAAD-B2UFB2TXB2SpB2RZB2QbB2PlB2OnAACoAACiAAEsAAF-AAG-AACsAAD-AAGyAAF0B2-FB2vdB2gTB2bVAAG4B2flB2eXAAEcAAB6AADeB2uVB2tXB2spB2rZB2qbB2plB2onAACoAACiAAEsAAC8AACyAACsAAC4AACwB29VB28XB27ZB26bB25nB24lB23pAACoAACsAAEsAACiAAF-AAG-AAD-AAF0AAC0B3ldB3ShB3RXB3ETAACCB3QZB3PVB3ObB3NnB3MlB3LpAACoAACsAAEsAACiAABGAAAuAACmAAA-B3kFB3jTB3iZB3hVB3gXB3fnB3ebB3dlB3cpAACoAACsAAEsAABGAACiAAA-AAAuAACmAABCAAC0AABAAACICDPfB9cDB6BHB48PB35BB3udAABAB3wjAACIB3yZAACmB30VAAAuB34XB33lAAHwAAAkAAAcB4LVB38dAAF0B4CTB3_hAACwB4BFAABuAABsB4IhB4FFAAC0B4HlAADeAAFAB4KlAADeAAEQB4jTB4iXB4VFB4QjAACIB4SZAAAaB4UlAAIEAAAkB4bhB4YjAACCB4alAAEKAAAkB4hdB4ejAABoB4glAACYAAAkAABsAABqB4xhB4mFAAC0B4wXB4tdB4qjAABoB4slAACYAAAkB4vjAACIAAG4AABqB47lB46XB41dAACYB45FB44nAACiAAEGAABsAABqAAAkB5sdB4_BAABAB5VFB5ChAAC0B5MTB5FjAACIB5HVAABuB5LXB5KlAAIEAAAkAABqB5UlB5TXB5QVAADeB5SnAACiAAEGAADEAAEQB5hhB5gTB5ZVAACwB5fXB5cjAACCB5elAAEKAAAkAABqAAAwB5rlB5kjAACIB5qXB5ppB5oVAADeAAEaAAHuAADEAAH4B6AlB5vVAADeB5_XB54TB5zFAAIEB51hAAEKB53jAACIAAEEB5-hB57FAAC0B59jAACIAAEEAABmAABqAAFWB7nPB6WBB6VXB6MFB6HTAAAwB6JhAAC0B6LlAAHwAAEQB6OlAAHwB6QjAABOB6UhB6TTAABCAAGgAABEAADEB6ydB6xXB6kTB6bhAABmB6dFAAGyB6hVB6gjAABoAABEB6jlAACYAAAkB6uVB6njAABoB6plAACGB6thB6sFAAC0AAGgAAEQB6wlAACYAAAkAADEB7MFB65TB64jB63XAAHsAADEAAB0B67hAAC0B7LVB7KZB7JXB7IbB7HjB7GlB7FnB7EpAACoAADKAADUAAEQAAB0AADIAADEAADSAADyB7UTB7ThB7SXB7RjAACCAAB0AADEAABsB7mhB7llB7kXB7jVB7iZB7hbB7gjB7fnB7epAACoAAFGAADUAAB0AADIAAAaAABuAADEAAFAAABsB8hdB7qBAABAB8EFB8DXB7yTB7vjAAHsB7xlAAIEAAGKB70hAAC0B8ClB8BVB8AZB7_bB7-jB79nB78pAACoAADKAADQAACOAADIAACmAAAuAAEQAADEB8OhB8NTB8MXB8JlAAEKB8LjAACCAAGKAADEAAAwB8gTB8fXB8elB8dZB8cVB8bbB8ajB8ZnB8YpAACoAAHuAAGAAABEAADIAAAuAACmAAH4AADEAAAwB9LBB9KlB9JXB82TB8nhAAEKB8pFAAIEB81VB80ZB8zbB8yjB8xnB8wpAACoAAFOAAGAAABEAADIAABYAACEB86FB85hAAC0AABmB9IhB9HVB9GZB9FbB9EjB9DnB9CpAACoAAFOAAFSAAGYAADIAAAaAABuAABmAADEAAFWB9bVB9ajB9VTB9QFAAGuB9UhB9TXAACCAADEAABsB9ZFB9YhAAC0AABmAAAwAAB0AAAuCDOXCA5PB_OHB-PdB9-FB9thB9kBAABsB9mTAABmB9oVAACEB9qjAABEB9slAACYAAAkB91TB9wjAABoB9yVAABuB90lAACYAAAkB97VB94jAABoB96lAACGAAEQB99lAACYAAAkB-IVB-BBAAAuB-DlAACGB-HhB-GTAABmAAAoAAHUB-MhB-LTAABmAAAoB-OlAACYAAAkB-5BB-mFB-bhB-UjAABEB-WTAAAwB-YZAACmB-alAAH2AAAqB-dTAAAwB-fVAAAuB-llB-ijAAEUB-kZAACmAACAAAAkB-whB-vTB-qjAACCB-sVAAAuB-ulAAEKAAAkAAAoB-4lB-zjAAEUB-3TB-2VAAAuAAHEAAAoAAHUB_NlB_EhB-9TAAEKB_DFB_AVAABQB_CjAABEAAF6AAAoB_MFB_LTB_IVAABuB_KjAAGcAAF6AADOAABsAAE8B_6hB_ZdB_STAABmB_YVB_VjAABoB_XlAACGAADqAAAgB_nBB_gTB_djAACCB_flAAEKAADqB_mFB_jjAAE0B_llAAH2AADqAAAoB_5lB_qTAAEKB_4FB_3pB_2VB_1ZB_0bB_zjB_ynAACoAADUAAB0AADIAADAAAAgAAFEAAAoAAE8CAmFCADdCACVB__jAABoCABlAACGAADqAAAgCAVBCAGTAAAwCAUjCATVCASnCARZCAQbCAPlCAOpAACoAADKAAEQAADIAADAAADCAAAgAADgCAllCAkTCAjpCAiVCAhZCAgbCAfjCAenAACoAADUAAB0AADIAADAAAAgAAFEAADOAAE8CA4lCA3TCAqdAACYCA2jCA1pCA0nCAzVCAyZCAxbAACoAADIAADAAAAgAAGAAAHWAABEAAAoAAHUCDNBCCUdCBhHCBOFCA_hAABsCBHTCBCjAAB0CBElAAEcCBGZAAAaAAAqCBNlCBKVAAB8CBMnAADUAAEGAAEQCBYhCBXTCBSVAADyCBUjAAB0CBWlAAEKAAAkAAAoCBglCBfTCBcVAAB8CBejAAB0AAHEAAAoAAHUCB7FCBkhAABsCBsTCBnlAAEcCBrVCBqjAAG4AADqAAAgCB6jCB5VCB4nCB3ZCB2bCB1lCB0pAACoAADKAAEQAADIAADAAADCAAAgAADgCCDhCCCTCB_jAACCCCBlAAEKAADqAAAoCCTTCCSjCCRVCCQpCCPZCCObCCNlCCMnAACoAAGAAAHUAADIAADAAAHWAAAgAABEAAAoCDMlCCpHCCghCCZTAAEKCCfFCCcVAABQCCejAABEAAEEAAAoCCoFCCnTCCkVAABuCCmjAAGcAAEEAABmAACKCC7hCCsTAAEKCC6FCC5VCC4pCC3ZCC2bCC1jCC0nAACoAAFQAADwAADIAADAAAFOAAAgAAAoCDLFCDKTCDJVCDIpCDHZCDGbCDFjCDEnAACoAAFQAADwAADIAADAAAFOAAAgAABmAACKAAFWAAAGAADECGhDCGglCGfXCE0PCDVdAACYCEFTCDYhAAEKCDmHCDfBCDcjAAEUCDeZAACmAAB2CDlFCDiZAAAaCDkjAAGcAAB2AABsCD2BCDpFAAAwCD1ZCD0VCDzbCDyjCDxnCDwpAACoAACsAAGAAABEAADIAAG8AAHaCEEFCEDZCECVCEBbCEAjCD_nCD-pAACoAACsAADUAAB0AADIAAAiAAE4AABsCEzhCEcBCEJFAAH2CEPHCEMjAAEUCEOZAACmAAB2CEbZCEaVCEZbCEYjCEXnCEWpAACoAACsAAEqAAFqAADIAABuAAAaCEyFCElHCEgjAABECEkZCEjpAAFoAACsAAB2CExZCEwVCEvbCEujCEtnCEspAACoAACsAADUAAB0AADIAAAiAAE4AAAsAAByCGedCFrhCE4TAAEKCFMHCFDBCE8FAABsCE-jAAB0CFCZCFBpAAFuAACsAAB2CFLFCFGjAABECFKZCFJpAAFoAACsAAB2AAAwCFcBCFPFAABsCFbZCFaVCFZbCFYjCFXnCFWpAACoAACsAAEqAAFqAADIAABuAAAaCFqFCFpZCFoVCFnbCFmjCFlnCFkpAACoAACsAAE6AAFmAADIAAAuAACmAAAwCGHBCGGTCF3HCFwFAAEcCFyjAAB0CF2ZCF1pAAFuAACsAAB2CF5FAAEcCGFZCGEVCGDbCGCjCGBnCGApAACoAACsAAGAAABEAADIAAG8AAHaAAByCGdFCGcTCGPHCGMZAAAaCGOjAAGcAAB2CGbZCGaVCGZbCGYjCGXnCGWpAACoAACsAAE6AAFmAADIAAAuAACmAAByAACgAAAeAADEAAEsCHXHCHWlCHDPCG8FCGzhCGsdCGpVAABQCGrXAACYAABqCGyBCGvjAABECGxXAAH2AAB4AABACG7TCG4dCG3XAACYAADECG6BAAAwAABAAAByCHCTCHBhCHAXAAEKAADEAAC0AAAoCHVBCHUdCHNhCHIFAABsCHMTCHLXAAEKAADEAAAoCHTTCHSFCHRXAAEcAADEAAC0AAByAAAeAAAGAAEsCIBjCIAVCHvPCHmTCHddAAEECHlBCHihCHhXAACCAADECHkFAAAwAAC0AABACHuhCHpdAAEECHtBCHsFAAEaAAAoAABAAAByCH_BCH-dCH5TCH2hCH1XAACCAADECH4FAAG4AAC0CH9hCH8FAABsAAAoAAByAAAeAAAGAAAgAACICb8TCPPhCLIFCJXHCIoRCIJDAAAoCILfAAByCIVBCIOPAAAwCIQdAABsCISVAABuCIUjAABEAAEECIZPCIYdAABmAABACIbjAABECIjJCIeVAABuCIidCIhZAAAaAABMAABACInXCImlAAEKAABIAAA-CJAPCIrBAAAwCItdAABmCIvjAABECI1fCIyDAAC0CI0VAABuAAF6CI7lCI4VAABQCI6XAAEKAAB4CI_JCI-VAABuAACeAABICJCjAABECJSdCJFBAABsCJJfCJIDAAC0AAAGCJNJCJMZAAAaAAB2CJRXCJQlAAEKAABIAAB4CJWfCJVVAABuAAEEAAAeCKFDCJaRAAAoCJcfAAC0CJ2PCJpXCJgdAABmCJiBAAAwCJklAAEKCJoVCJnjAACCAAB0AAAiCJ1JCJsdAABmCJuBAAAwCJ0VCJzjCJyZAACAAAE4AAB0AAAiAADECKEdCJ5BAABsCKDjCKCVCJ9lAAEICKBJCKAZAACAAACmAAEsAAAuAAFmAAAeCKlBCKIPAAAwCKKdAABsCKYRCKNfAAByCKXVCKWjCKRXAACCCKVJCKUZAACAAAG-AAD-AACIAAF0CKkfCKjVCKijCKdXAACCCKhJCKgZAACAAADAAADEAADwAAAgAAAeCK7PCKodAABmCK6fCKrRAAByCKzJCKyVCKxjCKwZAACAAADAAAB0AAAgCK5jCK4VCK3XAACCAADEAAAgAAB0AABACK_fCK-RAAByAAAGCLHdCLGjCLFVCLEZAACAAACmAAAuAACIAABACOUDCM_HCL-BCLXfCLORAAByCLQPAABCCLSdAABACLUVAACwCLWjAACIAAEECLhRCLadAADOCLcPAAAGCLejAADgCLgVAAAgAAEECLvdCLkjAAB0CLqlCLnVAAB8CLpXAAEKAAB4CLuJCLtZAADSAAB2AABICL9PCLyjAACOCL4JCL1VAAAuCL3ZAACmAAB2CL8lCL7XAAEKAAB4AABIAAAeCMUfCMBRAAByCMDVAACwCMPPCMGdAABmCMIjAACICMOJCMNlCMMXAAEKAAEWAAC-AAC6CMTXCMSlAAEKAADYAAEYCMmRCMXjAADgCMhdCMaPAABmCMcVAAAgCMgXCMflAAEKAADYAAEYCMllCMkXAAEKAAEWAAC-CM0lCMpXAAEKCMzJCMyPCMtdAABmCMxjCMwVAAEIAAGSAAB4AAGsAADECM-JCM9dCM4PAABmCM8XCM7jAACCAAGOAACaAAFCAAEsCN5BCNURCNDfAAByCNFdAADOCNLXCNIjAACCCNKlAAEKAAAMCNNPAAAGCNTVCNSJCNRlAAEIAACYAAD-AAACCNoJCNbXCNYlAAEKCNajAACCAAAMCNnVCNkfCNfPAABCCNhdAABACNjlAAEIAACYCNmlAAEIAACaAAACCN0fCNzVCNsPAABCCNyXCNvlAAEICNxjAACCAAAMAADEAAA0CN4XCN3lAAEKAAEsAADECODdCN8PAABmCOCXCN_lAAEKCOBjAACCAAAMAAGsCONPCOMjCOJVCOIlAAEIAAFCCOLXAACCAAACAAB0COTVCOSjCORXAACCAAGsAAB0AAAuCO0RCOXfAAByCOzlCOaXAAEKCOuHCOpBCOidCOfVAAB8COhjAAB0AAEMCOmPCOljAACOAAEMCOoVAAEIAAF4COtPCOsdAABmAABAAAGsCOyJCOxVAAEIAAACAAAAAAHCCPOXCO3lAAEKCO5jAACCCPNfCPEdCPDHCPABCO_VAADyAADaCPCPAABmAAAGAAAMCPMBCPLHCPKPCPJVAAAuAADaAADuAAAMAAC-AADWAAG2CV7FCTAfCP_DCPURAAAoCPujCPXHAACICPhPCPadAAGyCPcBAAAwCPeVAAGuCPgXAAHsAAFwCPrdCPkVAAGuCPmXAAHsCPqJCPpBAABAAAAuAABqCPtXAAHsAAGECP0PCPzlCPyXAAIEAAEuAABWCP6dCP5lCP4XAAIEAAEuAABWCP-XCP9lAAIEAABWAABoCRDRCQaHCQDjAAFqCQNdCQGBAAAsCQMlCQJPAAAeCQLXAACaAAEuAABWCQVPCQQBAAAwCQUlCQTXAACaAAEuAABWCQZXCQYlAACaAABWAABoCQudCQdPAAAeCQfBAAAsCQnjCQiXAAB4CQmJCQlZAAB2AACmAAA-CQtJCQslCQrXAACaAAEUAABWAAEeCQ2BCQxPAAAwCQ1XCQ0lAACaAAESAAGECRCjCQ5XAAB4CRBPCRAJCQ_VCQ-lAACeAAESAAFwAAD8AAGEAAB0CRxHCRYdCRPPCRIjAAGYCRKVAABuCROXCRNlAACYAABWAAEuCRXBCRSjAAB0CRWlCRVXAAEcAAEuAABWAAAGCRmPCRbBAAAwCRlJCRkXCRjlCRgVAABuCRijAAGcAAF6AAESAAG0AAD8CRwJCRvXCRqVAABuCRulCRtjAAGcAAEEAACGAAGEAAH6CStJCSGdCR7PCR6VCR3jAAEECR5lAACGAABWAAAgCSFBCSAjCR_VAAG4AAAgCSEXCSDlAAEcAABWAADoAAAGCSaBCSJPAAAwCSZXCSYVCSXjCSWZCSVbCSUlCSTnCSSpAACoAAC2AAFQAAESAAGCAADAAADwAAAgAAGECSsPCSrVCSqXCSpZCSojCSnbCSmlCSlnCSkpAACoAAC2AADUAAESAAHyAAB0AADAAAG0AAAgAAAGCS3BCS2jCS1VCSydAAG4CS0PAAAwAAH6AAAgAAEeCS_dCS-PCS9jCS8VAAEEAAAgAAEeAAAGAAD8CU0RCTDDAAAoCT1HCTaBCTHPAAAwCTPdCTKjAAB0CTOlCTNXAAEcAAEuAABWCTZXCTYlCTTVAABuCTXJCTWjAAGcAAEEAAB-AAESAAGECTmPCTldCTejAAGYCTklCThVAABuCTjXAACYAAEuAABWAABACT0XCTzJCTqVAABuCTydCTxlCTuZAAAaCTwjAAGcAABMAADiAABAAAB-AAHmCUzJCUEPCUBdCT8VCT7jAAEEAACICUAXCT_lAACYAADeAAIICUDBAAAwAABACUgBCUPdCUOjCUJVAAG4CUNlCUMXAAEcAAIIAADeAACICUfVCUeXCUdZCUcjCUbbCUalCUZnCUYpAACoAAC2AACiAAESAAGCAACIAAG-AAGEAAF0CUydCUxXCUwlCUvZCUuVCUtbCUsjCUrnCUqpAACoAAC2AACiAACIAAIMAAAuAACmAAESAAHmAABAAAB-CV6XCV5lCVYdCU5PAACYCVFHCU8BAAEcCVEJCU_ZAAAaCVDDCVCjAAGcAAB2AAAGAAB-CVHBAAEcCVXDCVWJCVVZCVUVCVTbCVSjCVRnCVQpAACoAAC2AAE6AAFmAAGqAAAuAACmAAB-AAAGCV4PCVlHCVcBAAAwCVkJCVfjAAGcCVjDCViZAAAaAAB2AABAAAB-CVnBAAAwCV3DCV2JCV1ZCV0VCVzbCVyjCVxnCVwpAACoAAC2AADUAAB0AAGqAAAiAAE4AAB-AABAAAAeAAESAAGoCafDCYMHCXPBCWefCWLPCWCRAAAGCWEjAACICWKlCWHVAAAuCWJXAAHwAAEuAABWCWNdAABACWdXCWURCWRjAAB4CWTlAACaAABWCWclCWXVAADeCWbJCWajAACIAAEEAAH6AAESAAGECW2RCWhPAAAGCWrdCWqlCWlVAAAgCWnXAACWCWpjAAB0AAEuAAESCW1XCW0lCWvVAAAgCWzJCWyjAADoAAEEAAB-AAESAAGECXOXCXNlCXCPCW7dAACYCW9jAAEUCXBJCXAZAACmAAB2AAB-CXMdCXLJCXGjAAB0CXKZCXJpAAFuAAC2AAB2AAB-AAAeAAESAAGoCXvPCXudCXffCXURAAAeCXWVAAF0CXYjAACICXeJCXdlCXcXAACYAAEuAABWAACqCXpRCXijAADwCXolCXlVAAAgCXnXAACYAAEuAABWCXtXCXslAACYAAESAAGoAABsCYLXCX-RCX1fCX0lAACaAAESCX9dCX8JCX5VAAAgCX7jAADoAAEaAAB-AABsCYKfCYJlCYIdCYHpCYEVAADeCYGjAACIAAEaAAC2AABsAAESAACgAAGsCZoBCYrfCYqlCYVPCYSXAAHwCYUVAADiAAACCYXdAABACYpXCYaRAACaCYoJCYnVCYmpCYlZCYkbCYjjCYinAACoAAGAAABEAAGCAABYAAC2AACEAAH6AAGEAAESCZHRCZGlCYzdCYwVAACQCYyXAACWAAACCY1PAAAGCZFXCZEJCZDVCZCpCZBZCZAbCY_jCY-nAACoAAGAAABEAAGCAABYAAC2AACEAAB-AAGEAAESCZnJCZmVCZljCZkXCZZPCZOdAABoCZYpCZXZCZWbCZVlCZUnAACoAAGAAAESAAGqAAHaAAC2CZjZCZibCZhnCZglCZfpAACoAAC2AAESAAGAAAGqAAHaAAGoAABEAAG8AAB-CZ0PCZzdCZuVCZtjAAEEAABECZyXCZxlAACYAABQAAACAABsCaedCadXCaKRCaJlCZ6fAACaCaIpCaHVCaGJCaFZCaEbCaDjCaCnAACoAAGAAABEAAGMAACmAAB-AAAuAAC2AAESCacJCabfCaalCaZpCaYVCaXZCaWbCaVjCaUnAACoAAGAAABEAAGMAACmAAAuAAC2AAESAACgAADcAAGsAABsCbBRCbAfCa_lCakXAACaCayPCavHCasBCapVAAAuCarjAAFmAAEuCaudAAAeAABsCaxVAACeAAACCa-BCa7HCa6dCa3VAAAiCa5jAAB0AAEuAAGECa9VAACeAAACAAGsAAESAAC0Cb7JCb6fCb5XCb4lCbddCbIPAACYCbQHCbPBCbMVAAB8CbOjAAB0AAHEAAAGCbcVCbbZCbabCbZnCbYjCbXpAACoAAC2AABEAAGAAAHSAADAAAAgCbnHCbmBCblPCbijAAEUCbkVAAAuAAHEAACKAABsCb3PCb2BCb1VCb0ZCbznCbybCbxjCbwpAACoAAC2AABEAAHSAAGAAADAAAAgAABsAACKAAESAAG2AAC0AAAACpYhCi5FCfmRCcvDCcCfAAC0CcWVCcFjAAHECcHlAAHMCcPPCcKHAAAgCcMdAACKCcOBAAAGAAB0CcVdCcSHAAAgCcUBAABsAAAQAABiCcePCcdXCcajAAHICcclAAHQAABcAABaCcqdCcnHCcijAABECcmXCcllAAHQAABcAABaCcpBAABsAAAuCcuXCctlAAHQAABcAABaCeDHCdWPCc_BCc0fAACgCc2jAABECc4VAAAuCc6ZAACmCc-XCc9lAAH2AAAYAAAWCdLdCdCVAACECdKXCdFfAAAeCdHjAABECdJlAACYAABcAABaCdVfCdOVAAG8CdUXCdRjAABECdTlAACaAABcAABaAABACdwdCdZBAABsCdjfCdcZAAHaCdiXCdflAACaCdhjAABEAAAYAABeCdvJCdulCdtXCdqZCdppAAFoAACkCdsjAABEAABMAABeAAIQAAAmCeClCd3fCd0VAABQCd2XAACaAABaCeBJCd6VAABQCeAXCd_pCd-jAABEAAEEAAFUAABaAABkAAFYCerPCeQfCePXCeIdAAAeCeKBAACgCeMlAACaCeOjAAB4AAB0AABeCeiJCebdCeWVCeVjAAEEAACICeaXCeZlAACYAABcAABaCehBCegXCefjAAE0AACIAABeAABACeqjCepVCemdAAEECeoBAAEaAABAAAGQAACICfHBCeudAABsCe0fCezlCeyXAACaAABeAAFYCfGJCfFVCfEZCfDXCfCjCfBbCfAlCe_nCe-pAACoAAFUAACiAAFYAABSAACIAABeAAG-AAF0AABkCflJCfSfCfRXCfMlAACaCfQdCfPjAAB4AAAQAAFYAABeCfklCfjdCfiXCfhZCfgnCffVCfebCfdjCfcpAACoAACkAACIAABSAAAuAACiAACmAABeAABAAAIQAAAmCi4JCg7HCgYfCfrDAAC0Cf7dCfuBAABsCf6PCfxVAACECf5XCf0ZAABYCf2jAABECf4lAACYAAAYAABaAAAGCgPPCgGBCgFXCgAjAABECgCZAACmCgElAAH2AAAYAABeCgOlCgJVAABQCgNXCgMjAABEAAF6AABaAAE-CgXlCgSVAABQCgWXCgVjAABEAAEEAABaAAFYCg6lCgtPCggdCgdVAABQCgfXAACYAABaCgkBCgjXAAH2AABeCgmjAABECgsXCgrpCgqZAAFoAAB2AAEyAABeCg5dCgwBAABsCgyjAABECg4XCg3ZCg2pAAFoAAEyAAB2AABeAAAeAAEoCiJfCheBCg_DAAC0ChVjChEPChDVAAEaAAAgChGdAABsChUVChTXChSZChRbChQlChPnChOpAACoAAFUAAFQAAFYAABSAADAAABeAAAgChdXChYdAABsChcPChblAAH2AAASAADwAABeCiCPChvdChqVChpXChkjAABoChmlAACGChoDAAC0AAASAABeChuXChtDAAC0AAAgAABaChxDAAC0CiBlCiAjCh_ZCh-VCh9XCh8bCh7nCh6pAACoAAFIAADUAABSAABeAAAgAADAAAB0AAE-CiGdCiFDAAC0AAAGCiIDAAC0AAAGCi3lCigPCifXCiOdAACYCiQBAAH2CieDCidZCicVCibbCiajCiZnCiYpAACoAAEyAADUAAB0AABSAAAiAAE4AABAAABeCikBCijdAABsAAAeCi2DCi1dCi0XCizZCiynCixVCiwbCivjCiupAACoAAEyAAFmAABSAAAuAAE6AACmAABeAAAeAAAGAAEoAAAUCnrDClQHCkRBCjifCjJRCjAPAAAGCjCdAABACjIlCjFVAAAgCjHXAACaAABaAAFYCjVPCjMVAAAuCjUXCjPjAABOCjRZAACmCjTlAAHwAAAYAABaCjXdAABACjhlCjgXCjfpCjcVAADeCjejAACIAAEEAAFUAABeAAFYCj4RCjlPAAAGCjtdCjoVAAAgCjsXCjrlAACWAABcAABaCj3XCj2lCjxVAAAgCj1JCj0jAADoAAEEAABkAAFYAABeCkQlCkPXCkEPCj9dAACYCj_jAAEUCkDJCkCZAACmAAB2AAAUCkOdCkNpCkIjAAB0CkMJCkLZAAFuAAB2AAAUAAEyAAAeAABeAAEoCktdCksPCkfRCkWfAAAeCkYVAAAgCkeXCkbjAABoCkdlAACYAABcAABaCknfCkiVAAF0CkmXCkllAACYAABcAABaCkrlCkqXAACYAABeAAEoAAAwClPPClCfCk3RCkyjAACICk2lCk1VAAAgAAG4AAC-ClBlClAXCk_pCk8VAADeCk-jAACIAAG4AAFKAABeAAFCClORClNXClMlClLJClIVAAAgClKjAADoAAG4AADGAAFCAABeAAAsAAAwCm2BClzRClyXClplClWfAACaClYdAACWClaPAAAGCloJClnVClmpCllZClkbCljjClinAACoAAFSAAGYAABSAAAaAAFUAABuAABkClrPAAAGClxdClwjClvVAAF6AABcAAAMAAFYAABeCmRfCmQXCl9PCl8VCl5lAADiCl7jAABOAAAMAABuCl_dAABACmPJCmOVCmNjCmMpCmLZCmKbCmJlCmInAACoAAFSAAFYAABSAAAaAAFUAAGYAABuAAAUAABeCm1JCm0jCmzVCmkPCmjXCmYdAABoCmipCmhZCmgbCmflCmenAACoAAEqAAEoAABSAAAaAAEyAABeCmydCmxZCmwXCmvnCmubCmtlCmspAACoAAEyAAEoAABSAAEqAABeAAAaAAAeAABuAAFqAAAUCnqPCnBdCnAVCm_XCm8lAACGCm-jAABoAAAMAABeAABuCnpVCnojCnXRCnIfCnHZAAB2AAAaCnWpCnVXCnUJCnTZCnSbCnRlCnQnAACoAADUAAFCAABSAAAaAADGAABeAAFKCnnJCnmfCnlZCnkXCnjnCnibCnhlCngpAACoAAFKAAFCAABSAADUAABeAAAaAAAsAAAUAAB0AABuAAAwCpXJCoMfCoLRCoKXCnxlAACaCn9PCn0jAAB4Cn8HCn5BCn4ZAACmAAAYCn7dAAAeAAC-AAAMCoJdCoIBCoFHCoCZAAE4CoEjAAB0AAAYCoHjAAB4AAAMAAAwAAFYAABeAAAoCpWRCpBjCosPCoZHCoUdCoTXAABoAABeCoYBCoXXAAEUAABeAABACorVCocdAAEECoqpCopXCooBConZCombCollCoknAACoAACiAAHCAABSAAAaAABAAABeAAHAAABuCpABCo_dCowHAAB0Co-VCo9ZCo8XCo7nCo6bCo5lCo4pAACoAAHAAAHCAABSAACiAABeAAAaAABuAAGyAAAwCpVXCpUlCpTHCpMPCpHdAACYCpLBCpKZAACmAAHqAABACpSBCpRdCpQVAAB8AAGuAAGyAAAwAACIAADWAABeAAAoAAAACt-XCt9lCrmRCpdfAACaCqjDCqCdCptHCpiBAACWCpkPAACYCpsJCpnZAADACprpCpqjAADoAACAAABwAAB-CpvPAACYCpxBAACWCqBFCqAJCp_ZCp-nCp9VCp8bCp7jCp6pAACoAAC2AACOAABSAAAuAADQAACmAAB-AAAwCqiPCqPHCqGBAAAGCqOJCqJZAADACqNpCqMjAADoAACAAABwAAB-CqRBAAAGCqhFCqgJCqfZCqeVCqdbCqcjCqbnCqapAACoAAC2AADUAAB0AABSAADyAADSAAB-AABsAABmCq9HCqwPCqndAACYCqvBCquJCqrjAAEUCqtZAACmAACAAAB-AABACq8BCq7dCq6pCq5JCq2jAAB0Cq4ZAAFuAACAAAB-AAC2AABmAABCCrlFCrSPCrBdAACYCrRJCrQZCrPBCrOVCrNbCrMjCrLnCrKpAACoAAC2AACiAACIAABSAACwAABAAACyAAB-CrkBCrjJCridCrhZCrgVCrfbCrejCrdnCrcpAACoAAC2AACiAACIAABSAACwAACyAABmAAB-AABCAAC0Ct8fCs1DCsQPCr7HCrsBAAHwCrudAACYCr6pCrxVAADeCrzjAACICr5JCr4FCr3ZAAD0AACAAABsAAAUAAC2Cr9dAACYCr_BAAHwCsPFCsOJCsNZCsMVCsLbCsKjCsJnCsIpAACoAAC2AADUAAB0AABSAADyAADSAAAUAABsCsgHCsfdCsUBAABACsepCsdFCsYVAADeCscJCsbnAACiAAEGAAAUAAAwAAC2AABmCs0dCsjBAABACszFCsyJCsxZCswnCsvVCsubCstjCsspAACoAAC2AACOAABSAAAuAADQAACmAAAUAAAwAABmCtTHCtGdCs5PAACYCtFBCtEFCtDpCs-VAAB8CtCJCtBnAADUAAEGAAAUAAC2AAAoAAAGCtSBCtRPCtQFCtLjAAEUCtPJCtOZAACmAACAAAAUAAAoAABmAADOCt7FCtodCtXPAACYCtnJCtmBCtlZCtkVCtjjCtibCthnCtgpAACoAAC2AADCAABSAADgAAAgAADAAAAGAAAUCt6BCt5JCt4PCt3ZCt2VCt1jCt0bCtznCtypAACoAAC2AADCAABSAADgAAAgAADAAABmAAAUAADOAAAoAAByAAESAABe"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04022
