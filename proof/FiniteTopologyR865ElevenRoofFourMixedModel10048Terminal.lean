module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel10048MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 2032, 2032, 1984, 1984, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 148, 152, 164, 168, 257, 258, 276, 280, 292, 296, 513, 514, 596, 600, 612, 616, 1025, 1026, 1108, 1112, 1124, 1128]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [257], [258], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨390, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12480, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨325, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12614, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨20800, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨20485, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨24582, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24960, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨811013, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨20497, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨811025, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨402, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨337, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨20678, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨329, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨69952, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨12626, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨37184, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨135496, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨798720, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1585472, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1310725, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨786435, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311040, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1572870, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4456768, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2359616, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8651080, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3900, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,8), (3,4,8), (2,5,8), (3,5,8)], [148]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572882, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1573504, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1607808, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1574016, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1605666, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1572874, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1343521, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311363, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1345667, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1310737, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311875, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨59520, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨24594, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨25728, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨25216, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨57378, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811328, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨21635, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨12291, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2119811, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2117665, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨21123, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨860165, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨71744, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21056, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨20690, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨21568, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨69858, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨69637, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨73762, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨75904, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1638434, ⟨[(2,5), (3,5), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1640576, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4456453, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4718626, ⟨[(2,5), (3,5), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4720768, ⟨[(2,5), (3,5), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨786624, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨24586, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨20489, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨865, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨860480, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨827712, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨926528, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨8651584, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨245820, ⟨[(2,4,6), (3,4,6), (2,5,6), (3,5,6), (2,4,7), (3,4,7), (2,5,7), (3,5,7)], [84, 552, 584, 592, 1064, 1096, 1104]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨646, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15728700, ⟨[(2,4,6), (3,4,6), (2,5,6), (3,5,6), (2,4,7), (3,4,7), (2,5,7), (3,5,7)], [84, 552, 584, 592, 1064, 1096, 1104]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786758, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨786770, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨786762, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨787298, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12933, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨73734, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨69665, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨141440, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨140416, ⟨[(2,5), (3,5), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1090688, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨74880, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨806918, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨856070, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨73953, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨24785, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24777, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨786821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨20682, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨140355, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1090627, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨74819, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨141379, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨43075, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75843, ⟨[(2,5), (3,5), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨139843, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨41539, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1122883, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨807296, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨4456481, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2145, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1105, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2121, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1310729, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨25667, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨856448, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1335299, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨139904, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨41600, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1122944, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4718598, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1331200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨4476928, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨4718817, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4194657, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1597440, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1311265, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1593536, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1158, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨2190, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1310918, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1585697, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1585157, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1646592, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1170, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨17042, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17546, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨650, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1311808, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1311296, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨18586, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨51346, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1345600, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨36869, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310930, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1310922, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1335488, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1573248, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1573410, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2621824, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8913792, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨581, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨249600, ⟨[(2,4,6), (3,4,6), (2,5,6), (3,5,6), (2,4,8), (3,4,8), (2,5,8), (3,5,8)], [84, 552, 584, 592, 1064, 1096, 1104]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨135181, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1712136, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1613824, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨925709, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨827397, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨812096, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨811584, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨845888, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12677, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨806930, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨806922, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨13445, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨14477, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨139469, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨41157, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨787589, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788621, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨787077, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨857216, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨24899, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨823302, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨921614, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨930, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1445896, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1347584, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1380352, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1446400, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1573187, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨139278, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨40966, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1324160, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1325192, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1323648, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1573955, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1573443, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1323392, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1607747, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1593347, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1450184, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1351872, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1384640, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1312840, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3280913, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨135201, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨73925, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨139473, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨4333765, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨135378, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37062, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨69830, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨2194, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2210, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨137347, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1573061, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1708232, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1609920, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1642688, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1575048, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨135394, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨137280, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1323014, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨12689, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12681, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨13217, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨139298, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨14434, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨3285010, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3160146, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨136256, ⟨[(2,5), (3,5), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨135744, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1311107, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨13382, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12870, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨926796, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨20867, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨787526, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨788558, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨787014, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2111558, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨2236422, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1587272, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1586240, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1585728, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1605857, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1573073, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1573065, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨843809, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨811017, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1343714, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨839714, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨841856, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨807552, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨70019, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨37251, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨786833, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨786825, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787361, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1323026, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1323018, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1323554, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨821381, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨12618, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1642499, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1609731, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1708547, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1712640, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨24773, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1384451, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1351683, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1450499, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1585169, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1585161, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A2GPAWRDAGqbACRNAAGBAAAAAAIZAAAEABSpAARnAAMlAACEAAOFAAAyAAQdAAD0AAAMAAXlAAUdAAEeAAWFAAD-AAAMAAzdAAaFAAAOAAcTAABYAAkLAAfXAAGSAAhVAABWAAjfAABaAAEYAAmVAABWAAsXAApJAABUAArfAABSAAEYAAuJAABUAAwHAACGAAyRAAAQAAA6ABRFABGLAA3jAAGsAA5hAAB2ABFJAA8XAAGQAA-RAAACABAVAAD6ABCTAACWABEfAAFmAAEqAAAUABQjABJTAACWABLVAACsABNXAACoABPrAAHKAABkAAGCAAAMACMlABpdABWFAAAOABYRAAAQABcXABbfAABSAAEYABeTAABYABgVAABWABkLABjfAABaAAEYABmHAACGABoJAABUAAA6ACLFABsnAACEAB6jABvTAACWABxXAACoABzVAACsAB1RAAACAB3LAAGsAB5HAAFkAACIAB8RAAACAB-hAACkACKLACBXAAGSACDTAACWACJJACGVAAD6ACIfAAFmAAEqAAAUAACmAAAMACQdACPFAAAOAAAsAADsAEXZACUBAABgADSpACdnACYlAAAoACaRAAEgACcFAAAyAAAGACjlACgTAAFsACiFAAGkAAEoAC9FACmRAAACACoTAACWACsXACrJAAGQAAAaACuVAAD6AC8LAC7HACydAAAOAC0jAAFkAC2hAAB2AC6JAC5fAAFmAAEqAAAaAAAeAACKADRRADAdAAAQADQTADDLAAFYADPXADGJAAAYADIfAACqADKhAAB4ADMjAACoADOHAAEMAACUAADWAAEoAAAGAESlADZdADWFAAAOADYRAAAQAAAGAD5FADkXADdnAAAoADfjAACoADhRAAACADjJAAGQAAAaADmRAAACADoVAAD6AD4HADrTAACWAD3LADunAAAoADwjAAFkADyhAAB2AD2JAD1fAAFmAAEqAAAaAACKAAAeAERRAEMXAELTAD-nAAAoAEAJAAAYAECLAAFYAEEjAACoAEGfAACqAEIhAAB4AEKHAAEMAACUAAEoAEQTAEPLAAFYAADWAAEoAAAGAEWRAEVFAAACAAAsAAAwAFfdAE6pAEbnAAD0AE1BAEelAADiAEgRAAAQAEiTAABYAEmXAElfAABSAAAkAE0jAEpVAABWAErFAAAOAEzhAEuLAAB2AEwHAACGAEyJAABUAAA6AAAgAAGiAE3FAAAOAE5RAAAQAAAGAFclAE9FAAAOAFZBAFKXAFBJAABUAFDLAAGSAFFjAACoAFHHAACGAFJRAAAQAAAmAFMRAAAQAFYjAFPTAABYAFRVAABWAFTLAAGsAFVHAACGAFXJAABUAAA6AAGiAFbRAAAQAAAGAFeRAAAQAAAwAGlBAGCpAFnnAFklAAAuAFmRAAEgAAAKAFrlAFqTAABKAABsAGBRAGATAFvFAAACAFxjAADkAF_VAF0hAACwAF-XAF3JAAAYAF5fAACqAF7LAAFYAF9HAAEMAACUAABqAABwAABsAAAKAGklAGNFAGGnAAAuAGKjAGJTAACWAABsAGMRAAACAAAKAGjRAGiTAGRnAAAuAGTjAADkAGhXAGWLAAFYAGgVAGZJAAAYAGbfAACqAGdhAAB4AGfHAAEMAACUAABwAAGiAABsAAAKAADsAGpFAGoRAAACAAAKAAAMANOnAJdpAIENAGvBAAAAAHdZAGylAACEAG0FAAAyAHGLAG3XAAGSAG5RAAEgAG7TAAA-AG9hAAByAG_VAABCAHBdAAD4AHDfAABEAHFjAAGgAAEqAHIdAAD4AHKRAAEgAHUXAHNHAABGAHPJAAA8AHRhAABqAHTtAACCAAB-AHWHAABGAHYJAAA8AHaTAAA-AHcVAABCAAA6AHflAACEAHhFAAAyAHvLAHkXAAGSAHmTAAA-AHudAHpHAABGAHrJAAA8AHtfAABEAAEYAAAMAIDdAHyJAAA8AH0HAABGAIChAIBtAH4XAAB8AH6RAAEgAIAjAH9TAAA-AH_VAABCAAA6AAEsAAB-AAB0AAAMAJQBAIxZAIIlAAAuAIKRAAEgAIMdAAF2AIOFAAAyAIcLAIRXAAGSAITTAAA-AIVhAAB6AIXfAABEAIZVAABCAIbjAAGCAAEqAIoXAIfHAABGAIhJAAA8AIjfAABAAIlhAAB8AInjAAGUAACUAIqTAAA-AIsJAAA8AIuHAABGAIwVAABCAAA6AIzlAAAuAI1RAAEgAI9XAI4HAABGAI6TAAA-AI8tAACCAAA0AI_TAAA-AJBVAABCAJPdAJOjAJNhAJGLAAB6AJIFAAAyAJKHAABGAJMJAAA8AAA6AAAgAAGiAAAKAJSRAAEgAJaZAJXlAJWFAAAyAAAGAJZFAAAyAAAGAJcFAAAyAAAGALNlAJgNAACEAKWZAJjBAAAuAJ_FAJmRAAACAJodAACyAJsXAJrHAAD8AAAeAJ-HAJvTAACWAJ9LAJyVAAD6AJ8JAJ1tAACAAJ3fAAFUAJ5hAAC0AJ7jAAFWAAEqAAAaAACKAAAeAKVRAKCdAADSAKEJAAAYAKUTAKHLAAFYAKTXAKKhAADgAKMHAAEMAKOrAAEkAKQtAACCAKSvAAEmAACYAADWAAEoAAAGAKYBAAAuAK0RAKbFAAACAKzdAKuXAKfJAAAYAKhLAAGSAKtjAKsTAKrhAKqVAKnHAAEKAKpfAAEqAAEYAADYAAB0AAEoAAGCAKyTAKxLAAFYAADWAAEoAAAMALMFAK5XAK4JAAGQAAAaALLdALKHALJLAK-VAAD6ALATAACWALIjALHJALGhALFfAACUAAAkAAAgAAAaAAGiAADWAAAeAAAKAAAGAMLNALqZALRBAAAAALpFALURAAACALWdAAAcALmLALZXAAGSALbjAAGgALdhAAByALftAACAALhTAACWALjVAAD6ALlfAAGMAAEqALoTAACWAAD2AAAsALsBAAAAAMKFAMFLAMEJAMDHALyXAAD8AL0TAACWAL2RAAACAL4VAAD6AL6tAACAAMCdAMBfAMAhAL_jAACUAAFgAAFeAAFcAADsAADcAABOAMJdAMITAACWAAD2AADsAAAsANNRAMsZAMpBAMQdAAHAAMSFAAACAMiXAMVLAAGSAMXJAAAYAMhTAMaHAAEMAMcfAAHmAMehAAHkAMgjAAGUAACUAAEQAMoTAMlLAAFYAMnHAAEMAAF-AAEQAMrFAAACAAAsANKBANJTANCXAMxFAAACAMzJAAAYAM1LAAFYANBdAM4HAAEMANAVAM_fAM-hAM9jAAEqAAFaAAFeAAFcAAEOAADsANIVANFFAAACANHHAAEMAAF-AAEOAAEQANMFAAACAAAsAAAwAP-NAPFZANSBAAAAAOWlAN_pANWRAAAwANYdAADsANojANbTAAEQANdXAAGiANfVAAEOANhFAAD-ANjHAAEcANlJAAEaANnLAAGgAAA6ANqFAAD-AN2XANtHAAEcANvJAAEaANxfAAEWANzhAABqAN1LAAGSAACUAN4TAAEQAN6VAAEOAN8fAAFcAN-hAAFeAAEqAOVdAOCRAAAKAOEJAABuAOGFAAAcAOSjAOJTAABsAOLVAABwAONLAAGgAOPXAAGiAORHAAC-AAA6AOUHAAC-AAEuAAD0AOwFAOZdAAAcAOvpAOuJAOdRAAACAOfXAAGQAOhVAAD6AOjTAACWAOrLAOmhAAByAOojAAGKAOqfAAGMAAEqAOtfAAGMAAHYAAAWAAD0APEdAOzJAABuAPDpAO2HAAC-APCjAO5LAAGgAO7RAAAKAO9TAABsAO_VAABwAPBXAAGiAAA6AAEyAAAsAAASAPHBAAAAAP9lAPkpAPLFAAD-APNHAAEcAPPJAAEaAPjdAPSRAAAwAPWLAPVfAAHcAAEYAPihAPhjAPgfAPbTAAEQAPdVAAEOAPfXAAEWAAA6AAEYAAEsAAB0AAAMAP8FAP7JAP6HAPpRAAACAPrTAACWAPtXAAD8APvVAAD6AP5LAP4dAP3fAP2hAP1jAACUAAH-AAEEAAEwAAD0AAEAAAIKAAIIAAECAAAoAUOZAR3BARGlAQrpAQEdAADsAQGFAAAsAQYLAQJTAABKAQLfAABIAQNJAABOAQPhAACmAQRjAAGCAQTRAAG4AQVVAABQAQXXAAGSAAEqAQaJAABOAQcHAADcAQefAAFcAQghAAFeAQqjAQjTAABKAQlRAAG4AQnVAABQAQpXAAGUAAA6AACUARFdAQuFAAAMAQwJAAAUAQ4LAQzRAAHAAQ1HAACIAQ3jAAGCAAEuAQ6HAACIAQ8RAAHAAREjAQ_XAAGUARBTAABmARDVAABeAAA6AAEuAAD0ARiRARJdAAHAARhpARMFAAACAROJAAAYARSLARRTAAFYAAE4ARUfAAHmARgTARXHAAEMARfVAReXARbhAAHkARdjAAGUAACUAAE6AAE2AAE4AAD0AR2dARlTAABmAR1pARoFAAAMARqJAAAUARsHAACIAR0jARvLAAGCARxXAAGUARzVAABeAAA6AACQAAAwAABcATXlASmpASPRAR8JAAAYAR-FAAACASOTASBHAAEMASDLAAFYASNXASGdAADsASIfAAFcASKhAAFeASMjAAFgAACUAADWAAEoASlHASSTAAEMASkFASjJASWXAAD8ASiLASZVAAD6ASbdAADsASdfAAFcASfhAAFeAShjAAFaAAEqAACKAAAaAAAGAAAeATARASpJAAAYASrFAAACAS_TASuHAAEMASwLAAFYAS-XAS9dAS0tAADuAS8VAS7fAS6hAS5jAAEqAAEuAAEEAAEwAADYAAD0AADWAAEoATWHATDTAAEMATVFATUJATHXAAD8ATTLATKVAAD6ATSdATRfATQhATPjAACUAAH-AAEEAAEwAAD0AACKAAAaAAAGAAAeAT1RATaFAAACAT0pATzdATeJAAAYATiHAThTAAEMAAEoATyXATlLAAGSATxtATwVATvTATufATthATsjAAEqAAEyAABoAAE0AAEoAADYAAB-AADaAAASAAAsAUNpAUMFAULdAUKHAT7TAACWAUJJAT-XAAD8AUILAUBVAAD6AUHfAUGhAUFjAACUAACQAACMAACOAACKAAAaAAAeAABcAAAGAAAwAVwpAUvBAUulAUTRAAG4AUVTAABKAUXVAABQAUtdAUeXAUbJAABOAUdfAABMAAAkAUsjAUrhAUiFAAAsAUqfAUlLAABIAUnHAADcAUpJAABOAAA6AAAkAAAgAAGiAAAKAAAoAVVRAUyFAAACAVUdAVHXAU2JAAAYAVGlAVFTAU6LAAFYAVEVAU9HAAEKAVDhAVCjAVBfAAEqAAEYAAEsAAB0AADYAAEoAAAoAVTjAVShAVLJAAAYAVRlAVQHAVPTAAEMAAEoAADaAAAoAABqAAGiAAAMAVvlAVuFAVtdAVcXAVbJAAGQAAAaAVsHAVfTAACWAVrLAViVAAD6AVqjAVpJAVohAVnfAACUAAAkAAAgAAAaAAGiAACKAAAeAAAKAAAGAAAoAWQlAWLBAWKRAWJTAWIVAV3FAAACAV5JAAAYAV7HAAEMAWHXAV-LAAFYAWGdAWFfAWEhAWDjAAEqAAEuAAEEAAEwAAD0AAHMAAHOAAHQAAAqAWPRAWOFAAACAAECAAAqAAAoAlxbAcwnAY_pAXcNAWXlAACEAWZZAAAEAXBBAWqXAWdfAABAAWfhAAB4AWhHAADaAWjdAAD0AWljAACoAWnRAAEgAWptAACCAADuAWsTAAA-AWudAAD0AWwRAAEgAWyVAABCAW0FAAGWAW2HAAHWAW4JAAHUAXALAW7fAAEwAW9hAAC2AW_tAADwAADuAAA6AXDdAAD0AXFhAAEEAXHfAAEwAXbFAXOjAXLTAAA-AXNHAAEuAACIAXaLAXRRAAEgAXZHAXUXAAGeAXWTAAA-AXYVAABCAAEqAACIAACmAAAMAYoZAYHBAXglAAAoAXiRAAEgAXkTAAA-AXyXAXnfAABAAXphAAB4AXrHAAGeAXtdAAD0AXvjAACoAXxtAACCAAA0AX0VAABCAX2FAAECAX4HAAIKAX6JAAIIAYGLAX9hAACmAYFvAYAdAAD0AYCfAAEwAYEjAAGCAAEqAAA4AAA6AYJlAAAoAYLRAAEgAYNTAAA-AYVXAYQfAABAAYShAAB4AYUtAACCAAA0AYXVAABCAYnHAYmLAYlFAYkJAYddAAD0AYffAAEwAYhhAAEEAYjjAAEuAAEqAAAaAAAGAACKAAAeAY6BAYvlAYsTAAA-AYudAAD0AABsAYxRAAEgAYzTAAA-AY3XAY2dAAD0AAAKAY5dAAD0AAAKAY8RAAEgAY-dAAD0AAAKAavlAZ2BAZDNAACEAZFZAAAoAZfdAZIFAAASAZKRAAAQAZOXAZNfAABSAAAkAZejAZRTAABYAZTVAABWAZdhAZcfAZXLAAHYAZZHAAHaAZbJAAAWAAA6AAAkAAAgAAGiAZ1RAZiFAAC8AZ0TAZljAADkAZzXAZyVAZpfAACqAZrhAAB4AZtLAAHsAZvHAAHqAZxJAAHoAACUAABwAAGiAABsAAAKAZ4NAACEAZ6ZAAAoAaURAZ9dAAAQAaPXAaAjAACoAaOTAaNVAaEhAAB4AaMFAaLLAaKJAaJHAAA6AACIAAAUAACmAAAMAABwAABsAaTjAaSTAADkAABsAAGiAaudAabXAaYjAACoAaafAABSAAAkAatjAaeTAABYAashAahVAABWAarFAaqLAapHAaoJAanfAACUAAAkAAAaAAAeAACKAAAGAAAgAAGiAAAKAblNAbMBAazZAAAEAbLdAa2RAAAQAa6XAa5fAABSAAFcAa8FAAIAAa-TAABYAbAVAABWAbKjAbDJAAC4AbFHAAC6AbJLAbIhAAC2AAFeAAA6AAFgAADsAbOZAAAEAbkdAbjfAbSTAABYAbijAbVXAABSAbhhAbYVAABWAbgFAbfLAbeHAbdJAACUAABOAADcAAD2AAAsAAFeAAFgAAFcAADsAclZAcABAb_RAbqFAAE8AbsdAAAQAb-TAb7XAbwjAACoAbyfAACqAb0hAAB4Ab2HAAGoAb4JAAGmAb6LAAGqAACUAb9HAAGoAAF-AAEQAAAwAckRAcZXAcYTAcXVAcGdAAAQAcIjAACoAcKfAACqAcMhAAB4AcOtAACCAcWFAcVLAcUHAcTJAAA6AABOAADcAABIAAAsAAEOAAEQAcjTAciHAchVAcedAAAQAcgfAADmAAEWAAEOAADaAAEQAAAwAcrBAcqRAcpdAAAQAADsAAAwAcvRAcudAAAQAADsAAAwAfkNAerBAc0ZAAAEAd6lAdbpAc4FAAAsAc6RAAAwAdKXAc9fAACqAc_HAADaAdBhAAB4AdDJAABOAdFLAADWAdHdAAEeAdJjAACoAACUAdMTAAEQAdOVAAEOAdQHAADcAdSJAABOAdaLAdVfAABIAdXhAAC2AdZtAADUAADqAAA6Ad5FAdeRAAAGAd2LAdhdAAIAAdjXAADWAdlhAAC2AdrjAdotAAB-AdqJAAGGAAA8AdttAAB-AdvTAAEoAd1JAdyVAADYAd0fAAFIAAEqAAA8Ad4TAAEoAAEiAAAyAeSdAd9FAAIAAeRpAeAVAABWAeEXAeDfAABSAAFUAeGTAABYAeIRAAAQAeKHAAC6AeMJAAC4AeQLAePhAAC2AAC0AAA6AAAyAeqFAeppAeWfAAFIAeoLAeZhAAC2AebRAAAGAefjAeeHAAFGAAFAAehXAADWAenJAekTAAEoAemVAADYAAEqAAE-AAHeAADsAACyAetZAAAEAfJpAfIlAexdAAEeAezfAAF6Ae1hAAF8AfHFAe4RAAAwAe8jAe7HAAF4AACIAfGLAfFHAfATAAEQAfCVAAEOAfEXAAF-AAEqAACIAACmAAAMAAAuAfjlAfidAfhfAfOTAABYAfghAfRXAABSAffjAfUVAABWAfWRAAAQAfeFAfdLAfcHAfbJAACUAAA8AABGAAEiAAAyAAH8AAH4AAH6AAF2AAAuAjqpAhRZAgmlAgJBAfqFAAAsAfsdAADsAfuTAAFsAfwHAADcAf6LAfzfAABIAf1hAACmAf3jAAGCAf5tAADUAADqAf8VAAFoAf-JAABOAgGXAgBfAACqAgDhAAB4AgFjAACoAACUAgIRAAFyAAA6AgLTAAFsAgNRAAFyAgPVAAFoAgVXAgUFAgTHAAFqAAAeAAAGAglLAgkFAgjHAgiJAgbdAADsAgdfAAFcAgfhAAFeAghjAAFaAAEqAAAaAAAeAAAGAACKAhQBAg9FAgqRAAE8AgsTAACiAg8HAgvdAAAMAgxjAAEsAgzhAAB0Ag1fAAEYAg7LAg4VAAFCAg6XAAFEAAEqAACgAACeAhPRAhAdAAAQAhOTAhDjAADkAhFhAADoAhHfAADmAhJHAAGoAhLLAAGqAhNJAAGmAACUAAHGAACaAAAuAizBAiElAhtTAhWdAABYAhYjAADkAhafAADmAhchAADoAhsRAhfFAAAsAhhLAAD2AhrVAhqXAhptAhmHAADcAhoJAABOAACUAACAAABqAABwAAAKAiDdAiCjAhxVAABWAhzXAACoAh1FAAAsAh3RAAAQAiBhAiAtAh7LAADUAh9HAADcAh_JAABOAAA6AADqAAAgAAG2AABsAicRAiHdAAAQAibFAiaTAiZVAiMfAACuAiOhAACwAiQjAACsAiYXAiXLAiWHAiVJAAA6AAE-AAFAAAHeAABqAABwAABsAACyAiydAifTAABYAixFAiwjAijVAABWAilXAACoAivhAiuHAitLAisJAirfAACUAAAkAACcAACgAACeAAAgAAG2AACaAAAKAjPdAi2RAAAQAjOlAjLjAjKhAi7TAABYAi9VAABWAi_XAAB4AjJFAjILAjHHAjGJAjFfAACUAAAkAAAaAAAeAACKAAAGAAAgAjNTAABYAAG2AAAuAjplAjoRAjVjAjUTAADkAABsAjnFAjmVAjlXAjkTAjbhAAB4AjjLAjefAACqAjiHAjhJAAA6AAAUAACIAACmAABsAAGiAABwAAAMAAAKAAAuAlGBAkJZAkIFAjvRAAE8AkHlAjydAAAMAkELAj1hAAB0Aj3jAAGCAj5fAAEYAj7tAAB-AkDHAj-TAACiAkAVAAFCAkCXAAFEAAEqAABGAkGTAACiAAEiAAAwAAAyAlBlAkmdAkjjAkOTAABYAkiLAkRXAACoAkTVAABWAkhFAkWRAAAQAkghAkZtAAB-AkfHAkeJAkdfAACUAAAkAAA8AABGAAAgAAAyAAEiAklTAABYAAG2AkqjAkpTAADkAABsAlATAktfAADmAk_RAk-LAk9VAk8FAk7XAk0hAAB4Ak2tAAB-Ak6HAk5JAAA6AAA8AABGAAGiAAAyAABwAABEAAAKAABsAlFRAlEdAAAQAADsAAAwAlwlAlrZAlqTAlpRAleXAlNdAAAQAldVAlQjAACoAlSfAACqAlUhAAB4AlcLAlbFAlaHAlZJAAA6AAA8AABGAAAyAABEAAFuAlgdAAAQAloLAlnVAlmHAllfAADmAAF0AABGAAFuAADWAAFiAAFwAlvdAluRAAAQAAFiAAF2AAAuAvDnAowNAm5pAmcBAl3lAACEAl9ZAl6dAAD4Al8FAAGWAAAOAl_FAAGWAmBHAAHWAmLLAmERAAEgAmKdAmHXAADWAmJfAAHSAAFmAAAOAmbdAmahAmZjAmQRAAEgAmSXAAB8AmUJAAHUAmWTAAA-AmYVAABCAAA6AAFkAAB2AAAOAm4ZAmflAACEAmhdAAD4AmjhAAGcAm3FAmojAmnHAAGYAACGAm2LAmrRAAEgAmvXAmuHAAGeAACGAmxTAAA-AmzVAABCAm1fAAGaAAEqAAB2AAAOAABgAm7lAACEAoNBAnwZAnXdAnARAAAKAnCFAAAMAnSjAnFLAAGCAnHVAABwAnJXAAGiAnLTAABsAnRhAnOHAACIAnQJAAAUAAA6AAB2AnWLAnVHAACIAAFkAAGsAnvFAnaRAAAGAnqLAndjAAGCAnfXAADWAnhhAAB0AnpJAnkTAAEoAnmVAADYAnofAAEYAAEqAABUAnujAntHAAEsAACGAAGsAAAOAoMFAoFLAn0RAAAGAoEdAoDHAn4XAADWAoCJAn7TAAEoAoBfAoAhAn_jAACUAAFgAAFeAAFcAAHuAAHwAADsAoLdAoIRAAAGAoKTAAEoAAHyAADsAAGkAovZAoudAoljAoSRAAAKAokFAoVTAABsAojLAoYVAABwAoaXAAGiAoiHAohJAogfAofhAACUAAICAAIEAABOAADcAAD2AAAsAotFAosLAopRAAAKAorTAABsAAIGAAGsAAAsAADiAABgAtKBArTZApwlApRFAo2pAAAsAo4dAAAMAo6RAAC8ApOLAo9hAAB0Ao_tAAB-ApNHApCjAAEsApEXAAFMApMJApHTAAFOApJVAAFKApLfAAEYAAEqAABUAACGApQfAAEYAABaApVpApUdAADsAAAOApvdApYRAADSApcLApbhAACmAACkApuhAptjApgtAADuApsfApjHAACIAplJAAAUApnTAAHiAppVAAFQAprXAAHgAAA6AAFmAAGsAAB2AAAOAqgpAqLFAp0dAAAMAp2RAAEgAqKHAqFLAp6XAAGeAp8jAAEsAp-hAAB0AqATAAA-AqCVAABCAqEfAAEYAAEqAqHXAAGeAqJjAAEsAAGsAACGAqfdAqORAAEgAqQHAACIAqejAqTLAAGCAqdhAqWXAAB8AqYJAAAUAqaTAAA-AqcVAABCAAA6AAB2AAFkAAAOAq6FAqjdAAAMAq5RAq2LAq1HAqojAAEsAqqhAAB0Aq0JAqzTAqyVAqvXAAA6AqxfAAEYAAEWAAEOAAEQAABUAACGAq4fAAEYAABaAAAwArSdArRRArCLAq_rAABkArBjAAGCAAHKArQjArPhArOTArLXArKVArJfAAEqAAFmAAEOArNHAACIAAF-AAEQAAB2AAGsAAAwAAAOAsJlAruFArXRAAC8ArZpAAAsArtdAreXArdHAAFMAAH2ArsjArrhArqJArpLArktAAB-AroHArnfAACUAAAkAAH2AAGuAAAiAAAgAAGiAAAKAsIRArxpAAEgAsHdAsEjAr_XAr-TAr3LAAHsAr9hAr8VAr7fAAEqAAFmAAG6AAB2AAG8AsDLAsCTAAHsAAG8AAGuAsGrAAEkAAHKAAAOAAAIAsjpAsMRAAEgAsiFAshdAsSXAsRHAAGeAAH2AsgjAsfhAseHAsXTAAA-AsdJAscLAsbfAACUAAAkAAGuAAAiAAH2AAAgAAGiAAAKAAAIAtJRAtIFAtHdAs6XAs5TAswjAsvhAsuVAstfAAEqAAFcAAEOAAFeAs4HAs3VAs2JAs1LAAA6AAGsAAHuAAEOAAFaAAEQAtGjAtFhAtEHAtDfAtCJAtBLAACUAAGuAAHuAAEWAAF-AABqAAGiAADsAAGkAAAwAvCZAtrpAtORAAEgAtSlAtRdAADsAAFSAtYXAtXFAtWHAAGeAAAeAAAGAtqFAtpLAtoHAtdVAABCAtnJAtmjAtldAtkhAtjfAACUAADIAADEAADeAADAAAAaAAAeAADWAAAGAuZlAuGdAtvRAADSAtxTAAHiAuFFAt4XAt3LAt2fAAHgAADOAACKAuELAuDhAuCjAuBfAuAHAt_JAACUAAAaAAAeAADIAADGAADKAACKAAAGAuYRAuJhAADgAuXFAuWVAuVXAuUTAuTLAuSJAuRHAAA6AACGAABUAAB2AADQAADKAADEAAAOAAFSAvBRAvATAuvXAuuVAutFAukLAujJAuiHAAA6AADcAABOAusdAurfAuqhAupjAAEqAAGsAAB2AABIAADiAAAsAAEOAu_fAu-HAu9hAu8dAu7jAu6FAu5JAu4LAACUAADWAABOAAAsAADGAADiAADKAADaAADIAAEQAAAwAABgAzFpAxQlAwTNAvuZAvNBAvKFAAAsAvMdAADsAAAOAvPdAADsAvZjAvSRAAAwAvUTAAEQAvYFAvXHAAFaAACGAAAOAvtFAvcRAAAwAvsLAvrHAvgXAAF-AvqJAvjTAAEQAvlVAAEOAvnfAAFcAvphAAFeAAEqAABUAACGAAGsAAAOAwSBAvxFAAAsAv7LAv0RAAAwAv2HAADcAv6dAv5fAABIAAFmAAAOAv9HAADcAwRdAwARAAAwAwQjAwPhAwOtAwFJAABOAwNfAwITAAEQAwKVAAEOAwMXAAEWAAA6AAFmAACAAAB2AAFkAAAOAABgAw1BAwaZAwXFAAAsAwZdAADsAAAOAwcFAAAsAwiLAwhRAwgTAAD2AAG8AAAIAw0dAwzjAwyRAwxhAwwtAwvXAwuTAwtVAwsfAAEqAAFmAAG6AAG8AAGuAACAAAB2AAAIAAGsAAAOAxPZAw4dAADsAxOFAxJLAxIHAw9jAAFaAxHVAxGXAxFJAxETAxDRAAA6AAFSAADMAABUAADGAADAAACGAxNjAxMHAAFaAACGAAGsAAAOAABgAyKNAyJZAyIBAxtFAxWdAAAMAxoLAxZRAAAGAxbjAAGCAxdhAAB0AxfXAADWAxnJAxiTAAEoAxkVAADYAxmfAAEYAAEqAABUAxsjAxrHAAEsAACGAAGsAyHdAx2LAxxRAAAKAxzjAAGCAx1HAACIAAFkAyGjAx5RAAAKAx7VAABwAyFhAx-XAABqAyATAABsAyCJAAAUAyEHAACIAAA6AAB2AAGsAAAOAAAuAAAoAzEBAzDZAymFAyPdAAAMAylRAyiLAyThAAB0AyVjAAGCAyXfAAEYAyhHAygJAyfTAyeVAydXAAA6AAE6AAE2AAE4AABUAACGAykfAAEYAABaAABcAzCRAzBdAyuLAyrjAAGCAytHAACIAAFkAzAjAy_hAy-tAyzHAACIAy1JAAAUAy9TAy8VAy7XAy6fAAEqAAFmAAHEAAHCAAHGAACAAAB2AAGsAAAOAACaAAAoAAAuA0xBAzcZAzNNAzMFAzLdAAAMAAD0AAAyAzXlAzWFAzTLAzSdAAAMAAD0AzVdAAAMAAD0AAAyAzbFAzadAAAMAAD0AAAyA0ANAz_lAz-FAz1LAziRAAAGAz0HAzzJAzmXAADWAzotAAB-AzqTAAEoAzydAzxfAzwhAzvjAACUAAH-AAEEAAEwAAD0AAA8AABGAz3RAAAGAz9hAz8HAz7TAAEoAAEiAABGAAB2AAAyAAAoA0wlA0vFA0eLA0dRA0cdA0RjA0ItAAB-A0QHA0PhA0OJA0NfAACUAAEwAAA8AAEEAABGA0bTA0aHA0ZVA0YJA0XXAAA6AAGiAAA8AAG0AABGAAG2AAD0AAAqA0udA0thA0sjA0rRA0qTA0pfA0oXA0nVAAEqAAHOAAGuAABEAAEiAAAqAAGsAAB2AAD0AAAyAAAoA2FlA1YNA1XZA1WdA1LjA04RAAAKA1KhA07TAABsA1JFA1ILA0_VAABwA1BXAABqA1HHA1GJA1FfAACUAAEwAAA8AABGAAEiAAAyAAEEA1VFA1ULA1PRAAAKA1THA1STAABsAAH-AABGAAGsAAAyAAD0AABgA2EZA2DFA1yLA1xVA1wHA1vTA1udA1lXA1kJA1jRAAA6AAFiAAA8A1tfA1shA1rJA1qjAACUAADGAAA8AADKAADIAAD0AAFwAABGAAFuA2CTA2BdA2AhA1_fA1-jA19RA18VA17XAAEqAADWAAFuAAFiAAGsAABEAAB2AAD0AAEiAAAyAABgAAAuBV8DBGdbA9MnA5LpA3gBA2NlAAAuA27NA2QZAABgA2SFAAAyA2kLA2VTAAEiA2XdAAD0A2ZhAAB2A2bfAABEA2djAAGsA2fRAAFiA2hVAAFuA2jXAADWAAEqA2mVAAFuA2oHAABGA2qTAAFwA2sdAAD0A22XA2vfAADIA2xhAADKA2zJAAA8A21jAADGAACUA24JAAA8A26RAAFiAAA6A29ZAABgA2_dAAD0A3LjA3CFAAAyA3ELAAGsA3KRA3HHAABGA3JTAAH-AABsAAAKA3fRA3OhAAEEA3eTA3RFAAAyA3TLAAEiA3dVA3cXA3XHAABGA3ZJAAA8A3bfAAEwAACUAABqAABwAABsAAAKA42ZA4TNA3klAAAoA3mFAAAyA34LA3pdAAD0A3rhAAB2A3tjAAGsA3vRAAAqA3xTAAEiA3zfAABEA31XAAGuA33VAAHOAAEqA36RAAAqA38dAAD0A4IjA3_TAAG2A4BHAABGA4DVAAG0A4FJAAA8A4HXAAGiAAA6A4StA4LHAABGA4NhAAEEA4PJAAA8A4RfAAEwAACUAAB-A4VlAAAoA4XFAAAyA4hLA4gRA4bhAAB2A4dHAABGA4fTAAEiAAEoAAAGA41RA4kHAABGA4mJAAA8A40XA4ztA4yTA4rdAAD0A4tfAAEwA4vhAAEEA4xjAAH-AACUAAEoAAB-AADWAAAGA5GNA49lA46FAAAyA48dAAD0AAAMA4_FAAAyA5DLA5CdAAD0AAAMA5FdAAD0AAAMA5IFAAAyA5KdAAD0AAAMA7BlA6INA5PBAAAuA5RZAAAoA5vFA5URAACaA5WdAAAOA5qLA5ZjAAGsA5bhAAB2A5dtAACAA5pHA5oJA5hTAAHGA5jVAAHCA5lXAAHEA5nfAAFmAAEqAAAUAACIA5ujA5tHAAFkAACIAAGCA6HdA5yRAABcA52LA51fAABaAAEYA6GhA6FjA6EfA57HAACGA59JAABUA5_TAAE4A6BVAAE2A6DXAAE6AAA6AAEYAAGCAAB0AAAMA6KZAAAoA6MBAAAuA6oFA6PdAAAOA6hLA6SjAAGsA6gRA6fVA6WhAAB2A6eXA6dTA6cJA6bHAAA6AACIAAAUAABsAABqAABwAAAKA6nRA6mjA6lHAAFkAACIAAGCAAAKA7AdA6vLA6sjAAGsA6uHAACGAAEsA6_RA6-jA69hA68XA61JAABUA67TA66VA65fAAEqAAEYAADYAAEoAADWAAB0AAGCAAAGAAAMA7_NA7eBA7FZAABgA7ddA7IFAAAOA7OLA7LjAAGsA7NHAACGAAFaA7QHAACGA7cjA7TVAADAA7VXAADGA7XJAABUA7ZTAADMA7bRAAFSAAA6AAFaAADsA76ZA75FA70LA7jdAAAOA7ljAAGsA7nRAAAIA7phAAB2A7rtAACAA7tXAAGuA7vTAAG8A7xVAAG6A7zfAAFmAAEqA72RAAAIA74TAAG8AAD2AAAsA7-FA79dAAAOAADsAAAsA8lZA8CBAABgA8kFA8bLA8aHA8HdAAAOA8ZRA8KjAAFkA8MhAAB2A8OtAACAA8YJA8RfAAFmA8XTA8WVA8VXAAA6AAEWAAEOAAEQAABOAAAwAADcA8jRA8iHA8fdAAAOA8hfAAFmAABIAADcAAAwAAAsA9HBA9GdA89jA8qFAAAOA88RA8tLAAGsA8vHAACGA87XA8yJAABUA86TA85VA84fA83hAAEqAAFeAAFcAAEOAAEQAAF-AAAwA9FRA9ETA9BFAAAOA9DHAACGAAFaAAEQAAAwAADsA9LFA9KdAAAOAADsAAAsBDgNA_HBA9QZAABgA-opA97lA9URAAAwA9WTAAEQA9oXA9ZfAADIA9bHAADaA9dhAADKA9fdAADiA9hjAADGA9jFAAAsA9lJAABOA9nLAADWAACUA9qVAAEOA9sFAAAsA92LA9vdAADiA9xfAABIA9zhAAB2A91jAAGsAAEqA94JAABOA96HAADcAAA6A-PdA9-RAAFSA-OhA-BFAAAOA-DVAADEA-FXAADKA-HTAADQA-JLAAB2A-LJAABUA-NHAACGAAA6AADgA-nRA-mTA-TFAAAGA-hXA-WLAACKA-YhAADKA-ajAADGA-cfAADIA-eHAAAeA-gJAAAaAACUA-jLAACKA-lfAADOAAHgAAHiAADSA_GRA_DlA--XA-tFAAAGA-vLAADWA-xHAAAeA-9VA-0JAAAaA-2jAADAA-4dAADeA-6hAADEA-8fAADIAACUAABCA_AFAAAGA_CHAAAeAAGeA_FdAAFSAADsAAEgBA_ZBAKlA_xpA_MRAAAwA_OFAAGkA_QdAADsA_eXA_TjAAGiA_VhAABqA_XHAAF-A_ZfAAEWA_bJAAHuA_dLAAGuAACUA_gTAAEQA_qjA_jHAAFaA_lVAAEOA_nJAAHuA_pLAAGsAAA6A_shAAFeA_uVAAEOA_wfAAFcAAEqBAJRA_0FAAAIA_2dAAAKBAGXA_5jAAGiA_7hAAAgA_9HAAH2BAFTBAAJAAAiBACLAAGuBAEfAAAkAACUAAA-BAIHAAH2AAGeAAEgBAmFBANRAAAIBAlpBAQdAAAOBAUjBATrAAHKAAEkBAaXBAXLAAGuBAZTAAG8AAHsBAcTAAG8BAkLBAfhAAB2BAhVAAG6BAjfAAFmAAEqAAHsAAEgBA-RBA9pBAqdAAAKBA6XBAtjAAGiBAvhAAAgBAxJAAAiBAzLAAGuBA5tBA2HAAH2BA4fAAAkAACUAAB-BA8HAAH2AAFMAAAsAAC8BCjlBB0pBBbFBBEdAAAOBBGRAAAwBBWLBBJjAAGsBBLhAAB2BBNTAAEQBBRXBBQHAAF-AACIBBTVAAEOBBVfAAFmAAEqBBarBBZjAAHKAAGCAABkBBzdBBeRAAAwBBiLBBhfAABaAAEYBBkHAACGBByjBBxhBBoJAABUBBqTAAEQBBsVAAEOBBwXBBvfAAEWAAEYAAA6AAB0AAEsAAAMBCKFBB3dAAAOBCJRBCIHBB7jAAFkBCHLBB-hAAB2BCGXBCFJBCETBCDVAAA6AABCAAA-AAAUAAB8AAGCAACIAAEgBCidBChRBCOHAACGBCULBCTXBCSjAAGsAAEsAAGeBCgXBCfjBCehBCdTBCcVBCbfAAEqAAEYAABCAAA-AAB0AAEsAAGeAAEgAAAMBDDFBDApBCndAAAOBC_RBC8LBCrhAAB2BCtjAAGsBC7tBCwfAAFmBC6HBC5JBC4TBC3VBC2XAAA6AAHgAAFQAAHiAAAUAACIAADuBC-hAACkAACmAADSBDCdAAAOAADsBDfpBDedBDdRBDKLBDJfAABaAAEYBDchBDbtBDOHAACGBDajBDZXBDSJAABUBDYTBDXVBDWfAAEqAAEYAAFKAAFOAAFMAAEsAAB-AAB0AAC8AAAMAAAsBFYpBFXlBEGBBDlZAABgBDndAADiBDxjBDqFAAAsBDsLAAGsBDwRBDvTAAIGAABsAAAKBEFRBD0FAAAsBEETBD3LAAD2BEDVBECXBD7HAADcBD9JAABOBD_fAAIEBEBhAAICAACUAAGiAABwAABsAAAKBEkZBEJFAAGkBERLBEMdAADsBEQRBEPTAAHyAAEoAAAGBEjRBEUdAADsBEWHAAHwBEiXBEZJAAHuBEhTBEcfAAFcBEehAAFeBEgjAAFgAACUAAEoAADWAAAGBE-dBEnFAAAOBE9RBEuLBErjAAGsBEtHAACGAAEsBE8jBE7XBE6hBEzJAABUBE5TBE4VBE3fAAEqAAEYAADYAAEoAAB0AADWAAGCAAAGBFWRBFVFBFGjBFDLAAGsBFFHAAFkAACIBFULBFTVBFSXBFRTBFMhAAB2BFQHBFPJAAA6AAAUAACIAABsAAGiAABwAAGCAAAMAAAKAACEBF2BBFbZAABgBF1lBF0dBFzhBFgFAAAOBFwjBFjLAAB2BFvRBFsXBFrTBFqVBFpfAAEqAAGaAABCAAA-BFuHAACGAAGeAAEgBFyHAACGAAGYAAGcAAD4AACEBGclBGXZBGWFBGVHBGMLBF9dAAAOBF_hAAB2BGBjAAFkBGLRBGKXBGJJBGITBGHVAAA6AABCAAA-AAHUAAB8AAEgBGURBGPdAAAOBGTXBGSfAAFmAAHSAADWAAEgAAHWAAGWBGbdBGaFAAAOAAGWAAD4AACEBPfnBMsNBInpBHMBBGjlAAAuBGpZBGmdAAF2BGoRAAFiAAAQBGrTAAFwBGtRAAFiBG5XBG4dBGxLAADWBGzVAAFuBG1HAABGBG3fAAF0AADmAAAQBHLdBG8VAAFuBHKjBHJfBHIhBHBLAABEBHDFAAAyBHFHAABGBHHJAAA8AAA6AAB4AACqAACoAAAQBIKZBHTlBHQRAAAwBHSdAADsAAAQBHvdBHsjBHXTAABsBHrfBHaRAAAKBHcLAABEBHeVAABwBHgFAAAyBHiXAAGiBHqhBHptBHmHAABGBHoJAAA8AAA6AAB-AAB4AADmBHuTAABsAADkBHzjBHyTAAG2AABYBIJTBH2LAAEiBIIXBIHVBH6FAAAyBIGRBH9hAAAgBIFtBIAHAABGBICJAAA8BIEfAAAkAACUAAB-AAAQAABWAACoAABYBIMFAAAyBImRBIPlAAAwBIldBIULBITTAAEiAACiBIkhBIjjBIifBIhtBIaHAABGBIgTBIfVBIeXAAEqAAFEAAFCAACiAAB-AAEYAAGCAAB0AAAMAAE8BLBZBJgBBJFdBIslAAAuBIuRAAAKBJCjBIxFAAAMBIzVAABwBI1XAAGiBI3TAABsBJBhBI6LAACmBJAfBI9HAACIBI_JAAAUAAA6AACqAAB4BJETAABsAADkBJfRBJIlAAAuBJMjBJLTAAG2AABYBJOhAAAgBJeTBJdVBJcXBJTFAAAGBJVLAACKBJXHAAAeBJZJAAAaBJbfAAAkAACUAAB4AABWAABYAAAQBKQlBJ5RBJkdAAAKBJ4TBJnFAACaBJpjAAG2BJ3VBJ2XBJthAAAgBJvHAACeBJxLAACgBJzJAACcBJ1fAAAkAACUAACoAABWAABYBKPdBJ8FAACyBJ-TAABsBKAVAABwBKOfBKNhBKMjBKFXAABqBKHLAAHeBKJHAAFABKLJAAE-AAA6AACsAACwAACuAAAQBKoTBKTdAABsBKVjAAG2BKnVBKmXBKlFBKkRBKbhAAAgBKdtAADqBKjLBKiHBKhJAAA6AABOAADcAADUAAAQAAAsAACoAABWBLAdBK_jBK-fBK9hBKuRAAAKBK8FBK7LBKyVAABwBK0XAABqBK2tAACABK6HBK5JAACUAABOAADcAAD2AAAsAADoAADmAADkAABYBLtlBLEBAAAuBLYFBLHRAACaBLXdBLKTAAHGBLWjBLVhBLUfBLTHBLSLBLRJAACUAAGmAAGqAAGoAADmAADoAADkAAAQBLsRBLrTBLcHAACeBLqdBLpjBLohBLnfBLiLAACgBLmVBLlXAAEqAAFEAAFCAAEYAAB0AAEsAAAMAACiAAE8BMLBBMKTBMJRBMIVBMDXBL0LAACKBL2FAAAGBL4HAAAeBL6JAAAaBMCdBMBfBMAhBL_jAAEqAAFaAAFeAAFcAADsBMFFAAAGBMHHAAAeAAFqAAFoAAFyAAFsBMrFBMqdBMpTBMoHBMfLBMeVBMdJBMWXBMVRAAA6AAFyBMcfBMbhBMajAACUAACoAAB4AACqAABOAAFoBMnfBMmhBMljBMktAADqAADUAAGCAACmAABIAADcAAFsAADsAAAsBNmBBNlZBNKpBMxlAAAuBMzdAAF2BM1fAAH6BNJTBM4hAAH4BNIXBM7jAAH8BNHVBNGRBM_FAAAyBNBLAAEiBNDHAABGBNFJAAA8AACUAAAQAABWAABSAABYBNMlAAAuBNkdBNjfBNihBNRFAAAMBNhRBNejBNVLAACmBNXHAACIBNdTBNcVBNbXAAEqAAF-AAEOAAEQBNgHAACIAAF4AAAwAAF8AAF6AAEeAAAEBPeZBOZlBOCdBNrFAACyBNtpAADsBOBfBNwLAAHeBOAhBN_RBN8jBN7XBN2JAAE-BN6TBN5VAAEqAADYAAEoAADWBN-HAAFAAAFGAAAGAAC2AAFIBOYFBOFpAAAyBOXVBOUXBOTTBOSRBORHBOQJBONLAAA6BOPhAAC0AAC2AAC4AAC6AAAQAABYBOWfAAFUAABSAABWAAIABO5pBOcFAAAyBO4RBOhLBOgTAAEiAAEoBO3dBO2XBO1hBOwjBOvtBOuTBOpJAAA8BOtVBOsfAAEqAAFIAADYAAEoAAB-BO0tBOzJAAA8AAGGAAB-AAC2AADWAAIAAAAGBPdFBPcRBPNXBPMTBPLVBPKHBPJJBPCLAAA6BPIfBPHhBPGtAADqAADUAAC2AABIAABOAADcAAEOAAEQBPbfBPaHBPZhBPYJBPXLBPWdBPVjAACUAACoAAEeAADWAABOAAB4AADaAACqAAAwAAAsAAAEBTRpBRilBQtNBPuZBPpBBPmRAAAwBPodAADsAAAQBPrRAAAwBPtdAADsAAAQBQUBBPxRAAAwBP9XBP0TAAEQBP2HAADaBP4VAAEOBP8dBP7fAAEWAADmAAAQBP_TAAEQBQBVAAEOBQTdBQSjBQRfBQQhBQPtBQIFAAAsBQKLAABIBQMHAADcBQOJAABOAAA6AACCAAB4AACqAACoAAAQBQWRAAAwBQsFBQrdBQaTAAEQBQeXBQdHAAF-AAGoBQqjBQpfBQohBQnHBQmJBQlLAACUAAGqAAGmAAGoAAB4AACqAACoAAAQAAE8BRHBBRGZBQxdAADsBQzfAAFcBRFTBQ2jAAFgBREXBQ5hAAFeBRDVBQ8FAAAsBQ-LAAD2BRAHAADcBRCJAABOAACUAABWAABSAABYAAAEBRhZBRKdAADsBRgRBRdXBRcFBRbTBRaVBRRjAAFgBRZJBRYHBRVLAAA6BRXhAAFeAAC2AAC6AAC4AABWAABYAAIABRffAAFcAABSAAAQAAAEBScBBSbNBSaZBSBRBRodAAAKBR8XBRrjAAGiBR7TBRuhAAAgBR6VBRxFAAAGBRzLAACKBR1HAAAeBR3JAAAaBR5fAAAkAACUAABWAABYBSAjBR_fAAAkAABSAACoBSZdBSIXBSFjAAGiBSHTAABsAADkBSYjBSLTAABsBSNVAABwBSXhBSQFAAAMBSSLAACmBSUJAAAUBSWHAACIAAA6AAB4AACoAAAQAAAoAACEBTQNBTPZBS2dBShRAAAKBS1FBSkTAABsBS0jBSnXAAGiBSpVAABwBSzfBSyhBSxLBSwHBSvJAACUAAHoAAHqAAHsAAB4AACqAADkAAC8BTOFBTNRBTKXBS7jAAGiBTJTBTIVBS_hAAAgBTBfAAAkBTHLBTGHBTFJAAA6AAAWAAHaAAHYAABWAABYBTMfAAAkAABSAAAQAAASAAAoAACEBU1NBTqZBTZBBTYRBTXdAAAKAAD0AAEgBTllBTkRBTjTBTgXBTfdAAAKAAD0BTidAAAKAAD0AAA-AAEgBTpTBTodAABsAAD0AAA-BUMBBULlBUKRBUJTBUCXBUBVBTyHAAAeBT0LAACKBT2FAAAGBT4JAAAaBUAdBT_fBT-hBT9jAAEqAAEuAAEEAAEwAAD0AABCBUIfBUHhBUGtAAA0AACCAAB4AABAAAA-AAEgAAAoBU0lBUzRBUyTBUlXBUkVBUjFBUiHBUhJBUWLAAA6BUghBUZvAAA4BUfdBUefBUdjAAEqAAGCAAEwAAD0AACmAAIIAAIKAAECAABCBUxfBUwhBUvHBUudBUtjBUstAAA0AACCAACoAAD0AAGeAAB4AABAAAA-AAEgAAAoBV7lBV6ZBVTBBVSdBVRhBVQfBU9FAAAMBVLjBVALAACmBVKRBVDHAACIBVJXBVITBVHVAAEqAABCAAA-AAGeAAEgBVPTBVOHAACIAAEuAAA-AAEwAAEEAAD0BVrXBVqTBVpdBVoRBVnVBVmFBVlHBVkJBVdLAAA6BVjfBVihBVhtAADuAADwAAC2AAEwAAHUAAHWAAGWAABCAAEgAAD0AAA-BV5fBV4hBV3HBV2dBV1jBV0RBVztAADuAACCAAEgAACoAAD0AADaAAB4AABAAAAEAACEBlkbBfBnBcSNBYDZBWipBWDlAAAoBWJBBWGRAAAqBWIFAAECAAACBWLRAAAqBWNTAAHQBWPVAAHOBWhFBWgJBWfHBWUXAAHMBWeLBWXdAAD0BWZfAAEwBWbhAAEEBWdjAAEuAAEqAAFYAAEMAAAYAAACBXkBBW_RBWmlAAAoBWoFAAAGBWqdAAAKBW8XBWtHAAAeBW7TBWwLAACKBW6VBWzjAAGiBW1JAAAaBW3hAAAgBW5fAAAkAACUAAD6AACWBW-JAAAaAAGQBXjFBXCdAAAMBXQXBXFjAAGiBXHhAABqBXPJBXKlAAAoBXMHAADaBXOTAAEoAAEMAAAYBXiJBXTlAAAoBXVTAAEoBXhLBXYVAADYBXgHBXbhAAB0BXdjAAEsBXffAAEYAAEqAAEKAAFYAAAYAAACBXmlAAAoBYCRBYBTBYAVBXrdAAAKBX7XBXujAAGiBXwhAAAgBX6FBXzfAAAkBX5LBX4HBX3JAAA6AABOAADcAABIAAAsBX_JBX-fAAAkAABMAABOAABQAABKAAG4BabBBY8lBYfRBYIpAAAwBYKFAAAGBYMdAABcBYOHAAAeBYeTBYRJAAAaBYdXBYULAACKBYcVBYXfAACOBYZhAACMBYbjAACQAACUAAD6AAD8AACWBY7FBYipAAAsBYkdAAASBY6JBY3HBYoXAADaBY2LBYrtAAB-BYtVAADYBYvTAAEoBYxfAAE0BYzhAABoBY1jAAEyAAEqAAGSBY5TAAEoAAEMAAAYAAACBZupBZVRBZAHAAAeBZUTBZDFAAAGBZFJAAAaBZTXBZILAACKBZSVBZLdAAD0BZNfAAEwBZPhAAEEBZRjAAH-AACUAAD6AAD8AAEMBZtJBZsFBZZTAAEoBZrHBZqLBZdXAADWBZfdAAD0BZptBZiVAADYBZkfAAEwBZmhAAEEBZojAAEuAAEqAADuAAFYAAEMAAACAAAYBaGRBZxHAAAeBaFTBZ0FAAAGBZ2JAAAaBaEXBZ5LAACKBaDVBaCdBaBfBaAhBZ_jAAEqAAFaAAFeAAFcAADsAAD6AAD8AAEMBaaJBaZFBaKTAAEoBaYHBaXLBaOXAADWBaWdBaVfBaUhBaTjAACUAAFgAAFeAAFcAADsAAFYAAEMAAACAAAYBbNlBayRBafdAABcBaxTBaipAAAwBawFBavJBauHBanjAACQBatLBasXBarVAAA6AABeAAGUAAGCAACIAAAUAAAMAABmBbMdBa1pAAD0BbLFBbKJBbHLBbGfBa7TAAE4BbFHBa-VAAE2BbAXAAE6BbEhBbDjAACUAAGUAAHkAAEMAAHmBbJTAAE4AAFYAAAYAAACAAHABbppBbQdAAD0BboFBbnJBbgLBbfHBbeRBbXjAAEuBbdXBbcTBbbVAAA6AABeAABmAAGUAAHAAACIBbmRBblHBbkjAAEuAAGCAACIAAHAAAAUAAAMBcRdBcQFBb_LBb-JBb9HBb8fBb7hBbyjAACUBb6TBb5RBb4VBb3XAAA6AAGUAABQAAG4AABKAAFeAAFcAADcAABOBcPTBcOfBcNJBcMhBcLjBcKRBcJVBcIXAAEqAAGSAABQAAG4AAGCAACmAABOAABIAABKAAAsAADsBdMZBdLBBcWlAAAoBcwpBcZFAAECBcbJAAIIBcdHAAIKBcvRBcuTBctXBcsVBcjLAAEABcldAAD0BcnfAAEwBcphAAEEBcrjAAH-AACUAAD6AAD8AACWAAACBdKFBdJHBdIJBc1dAAAMBdHRBdELBc5hAAB0Bc7jAAEsBc9fAAEYBdDTBdCVBdBXAAA6AAEWAAEOAAEQBdGfAAEYAAHcAAAwAAEaAAEcAAD-AAAABfABBd9lBdkFBdRdAAASBdjJBdUpAAAsBdiHBdXjAAEyBdhLBdgRBdfTBdeVBddXAAA6AAGiAABwAABsAAAKAAGgAAC-AABuBd8dBdnpAAD0BdpJAAAWBd7RBd6XBd5VBd4TBdxLBdwfAAHYAAGMBd3hBd2jBd1fAAEqAAGMAAGKAAByAACWAAD6AAGQAAACAAAcBeVpBeAdAAD0BeURBeTJBeSFBeHjBeGHAAEuAAC-BeRTBeQVBePLBeOXBeNHAAA6AAC-AAGiAAGgAABwAABsAAAcAABuAAAKBe_RBe-dBevjBeuFBejXBeiTBehVBegfBefhAAEqAAFeAAFcAAEOAAEQBetHBesJBerfBeqhBepLAACUAAGSAABqAAEWAAEaAAEcAAD-Be9TBe8XBe7VBe6FBe5HBe4JBe3LAAA6AAGgAAEaAAEcAAD-AAEOAAGiAAEQAADsAAAwAAAABizpBhElBgHNBfGRAAAwBfoZBfLBBfKFAAAsAAACBfNTAAEQBfVXBfQVAAEOBfUFBfTHAAF-AAEMAAACBfnFBfmJBflLBfadAADsBfkHBfdVAAEOBfffAAFcBfhhAAFeBfjjAAFaAAEqAAEMAAFYAAAYAAACBfsBBfrFAAAsAAACBgGdBgFFBf2XBfxTAAEQBf1LBf0HAAF-AAEMAAFYBgELBgDJBf6TAAEQBgCHBgBfBgAhBf_jAACUAAGUAAHkAAHmAAEMAAAYAAGSAAACAAHABgpZBgoBBgLFAAAsBgRLBgOdAADsBgQTAAD2AACWBgTJAABOBgVHAADcBgnXBgmTBglRBgkVBgjtBgcdAADsBgefAAFcBgghAAFeBgijAAFgAACUAACAAAD6AAACAACWAAD8AAAABhDBBgsFAAAsBhCRBhBdBgyLBgxTAAD2AACWBhAXBg_jBg-hBg9tBg8TBg7VBg6fAAEqAAGMAAD6AACWAACAAAByAAGgAAGSAAAcAAACAAAABiyNBh9ZBh8BBhhRBhKFAAAGBheXBhNdAAAKBhPHAAAeBhRLAADWBhdVBhcTBhVjAAGiBhXJAAAaBhZhAAAgBhbfAAAkAACUAACWAAD6BhgJAAAaAAGQBh7FBhkdAAAMBhqXBhnTAAEoBhpLAADWAAFYBh6JBh5LBhujAAGCBhwTAAEoBhyhAAB0Bh0VAADYBh4HBh3fAAEYAAEqAAEKAAGSAAAYAAACAAAuBixBBiWFBiBRAAAGBiVdBiUJBiFTAAEoBiTLBiIXAADWBiShBiRHBiQrBiPtBiOvAACYAAEmAACCAAEkAAEMAADgAAFYAAAYAADSBiwRBivdBisXBibHAAAeBirTBieLAACKBiqVBihJAAAaBiptBiofBinhBimjAAEqAAFWAAC0AAFUAACAAAD6AACWBiuHAAAeAAD8AACyAAACAAAuAACEBkNNBjCBBjBRBi6ZBi5FAAAGAAAyBi-lBi9FAAAGAAAyBjAFAAAGAAAyAAEgBjiZBjhlBjgRBjZXBjYTBjXVBjKdAAAKBjMjAAGiBjOhAAAgBjWLBjVFBjUHBjTJAAA6AAA8AABGAAAyAAB6AABCAAA-BjfHBjeTBjdtAAA0AACCAAA-AABGAAEgAAAuBkMlBkLRBkKdBkJFBj8LBjxXBjwTBjvJBjuHBjtVAAA6AABCAABGAAA8AAA-Bj7HBj6JBj5fBj4hBj3jAACUAAGUAAB8AABAAAA8AABGBkIXBkHTBkGhBkFfBkEVBkDjAAEqAAGCAABCAABEAAB6AAA-AAGSAAAyAAF2AAEgAAAuBljBBk2ZBk1lBk0FBknLBkUdAAAMBkmJBklHBkYhAAB0BkatAAB-BkkXBkjRBkejAAEsBkiTBkhVAAA6AABCAAA-AAEgAAB8AABGAAA8BkzXBkyTBkrdAAAMBkxHBkwJBkvfAAEYAABEAAA8AABGAAA-AAGSAAAyAACEBlilBlhFBlQLBlPdBlORBlFXBlEHBlDJBlCTBlBVAAA6AABCAAA-AAA8AABGBlNHBlMJBlLhBlKtAAB-AACCAABqAAA8AABGAAEgAAD4BlgXBlfRBleTBldhBlcVBlbdBlafBlZjAAEqAAGgAABEAAD4AABCAAByAAA-AAEgAAGSAAAyAACEAAAABp-NBn5ZBmydBltBBlqFAAAMBlsRAAAKAAACBmRpBlwlAADsBmIFBlzRAAAKBl1TAABsBmHnBmGjBl5XAAGiBmFLBl8VAABwBmEJBmDfBmChBmBHAACUAAEMAAB4AACqAAAYAAFYAADkAAAuBmQnBmNjBmMRAAAKAAACBmPTAABsAACWAAAuBmtnBmqlBmVRAAAKBmXTAABsBmpFBmojBmbVAABwBmnhBmeXAABqBmmJBmlfBmkLBmjHAACUAAEMAAFYAACqAAAYAACwAADkAAACBmsTAABsAABKBmxlBmwRAAAKAAEgAAAuBnYpBm3lBm2RAAAwAAAQBnXFBm8BBm7RAAAGAAAQBnMXBnLRBnAjAAGiBnKTBnJVBnILBnHHBnGJAAA6AABUAACGAAGsAABWAABYAAAQBnWJBnVLBnUjBnTHBnSRAAAmAAAQAACGAACoAAGSAABUAAAOBn4nBnfBBneFBndRAAAGAAAQAAAOBn3lBn2RBn1TBnyXBnljAAGiBnxVBnwFBnphAAAgBnvLBnuHBntJAAA6AABUAACGAAB2AAAOAABWBn0fAAAkAABSAABYAAAQAADiAAD0Bp9BBpApBoBlBn-RAAAwBoAFAAAsAAACBo7dBocFBoFRAAAGBoLXBoITAAEoBoKLAADWAAFYBoNTAAEoBobnBoaJBoZLBoYjBoXfBoWhBoVHAACUAAEMAAB4AACqAACoAAFYAAAYAAAoBoyXBoxRBowVBohHAAAeBovTBokLAACKBounBotjBoshBopJAAAaBorfAAEqAAFmAAB2AAFkAAAoAACWAAD6AAACBo6nBo5jBo4RBo3JAAAaAAGQAAACAACoAAAoBo_FBo-RAAAGAAAQAAAOBp2nBpxlBpYFBpFRAAAGBpXdBpITAAEoBpWLBpLXAADWBpVJBpUfBpThBpSjBpRHAACUAAEMAACoAAB4AACqAAAYAAFYAAAQBpwRBpvTBpsXBprVBpeLAACKBpgHAAAeBpqdBppjBpohBplJAAAaBpnfAAEqAAFmAAB2AAFkAAAOAAD6BpuJAAAaAAGQAACWAAACBp1TBp0FAAEoAAGkAAFsBp8lBp7RBp6FAAAGAAAyAAEgAAAoAABgBsKBBsJZBrApBqHlBqEdAADsBqGFAAAsAAAOBqrdBqKFAAAMBqqnBqdjBqcRBqbhBqQLAACmBqaXBqZTBqUJAAAUBqYVBqXfAAEqAAFmAAD6AACWAAGSAACkAAACBqpTBqoXBqnVBqmRBqlLBqkHAACIAAFkAAGsAAACAACsAACoAACWAACEBq_FBq-RBq7XBq6TBq5VBq2LBq1HBq0JAAA6AABUAACGBq4fAAEYAABaAABWAABYBq9fAAEYAABSAAAQAAAOBsCnBr9lBridBrFFAAAMBrRLBrIjAAGCBrQTBrPVBrOXBrNrAABkAAHKAACoAACsAACWBrhjBrghBrVJAAAUBrfXBreRBrdVBrcTBrbfAAEqAAFmAACWAAD6AAACAAGQAAB2AAGsBr8FBr7TBr0LBrzVBruXBrtJBrsHBrrRAAA6AAAQAACGAABUBryJBrxfAAEYAABSAABUAABWBr6XBr5VBr4fAAEYAABaAABWAAGSAABYAAAOBsBdBsAFAAAMAAD-AAEeBsIlBsHFBsGdAAAMAAD0AAAyAACEAAAEAAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 4, 6), (2, 4, 7), (2, 4, 8), (2, 4, 9), (2, 4, 10), (2, 5, 6), (2, 5, 7), (2, 5, 8), (2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 6), (3, 4, 7), (3, 4, 8), (3, 4, 9), (3, 4, 10), (3, 5, 6), (3, 5, 7), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 6, 9), (4, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model10048
