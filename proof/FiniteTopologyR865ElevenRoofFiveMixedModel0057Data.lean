module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0057

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [448, 1472, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 80, 129, 130, 132, 136, 144, 257, 258, 296, 304, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [65], [66], [68], [129], [132], [130], [258], [516], [72]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12312, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨198, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨165, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨396, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨297, ⟨[(0,6), (3,6), (0,7), (3,7)], [65]⟩⟩,
  .edge ⟨330, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨13056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨69656, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨70400, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨15945, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨73289, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨72256, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99072, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98890, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10816, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98328, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12626, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13329, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3075, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨5443, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨5905, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5129, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨41265, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10353, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98609, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052977, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081649, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49536, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨12940, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨86028, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨393408, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1573169, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1183754, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨49445, ⟨[(0,6), (2,6), (0,7), (3,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨590129, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1311360, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795264, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨1314828, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨561, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨81940, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10258, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055296, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310740, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨72227, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055267, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10584, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55459, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨6435, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨10452, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179666, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6464, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1311128, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92352, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨82130, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55302, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨82328, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13856, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57893, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82469, ⟨[(0,6), (2,6), (0,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664128, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786816, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨795173, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393610, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨6154, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨12841, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792582, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨661504, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨399744, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨6534, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨868352, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨40984, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨41612, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9760, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791557, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨70673, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396293, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1707025, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658441, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨786725, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨12874, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399653, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨399372, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨789798, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨594, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨9795, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5408, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1572888, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396588, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13957, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3370, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨57926, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795206, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658720, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨396448, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨396681, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨399529, ⟨[(0,6), (3,6), (0,7), (2,7), (1,8), (3,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨448512, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1185792, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨71698, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533132, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9993, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82700, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54432, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨9233, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41993, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨91141, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨69970, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655680, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨41513, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576242, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393379, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨533792, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨6744, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨9330, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1188960, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1212736, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1261574, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1188867, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨70284, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨475154, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41298, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1189888, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨403476, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43328, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨485376, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1184064, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405844, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12692, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663570, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98956, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081996, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590476, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573516, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663665, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406644, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660576, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨13492, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨407109, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨475712, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180224, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3269, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨533033, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398661, ⟨[(0,6), (2,6), (1,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1053713, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1704049, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5509, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨660677, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨704704, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1053010, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55488, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨70770, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791712, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1097905, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852145, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨721009, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792768, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨794834, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨835584, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3401, ⟨[(0,6), (3,6), (1,7), (3,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨49164, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨393548, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨406706, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393874, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨660483, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1055366, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14982, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3634, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨3665, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨436608, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨532884, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41364, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5688, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [72]⟩⟩,
  .edge ⟨42272, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨91296, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43299, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨534819, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨92323, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨3238, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1315200, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨405906, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533513, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨534538, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1315845, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨86400, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨393812, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨655651, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨786601, ⟨[(0,6), (3,6), (0,7), (2,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨398506, ⟨[(1,6), (3,6), (0,7), (2,7), (0,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨5292, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68]⟩⟩,
  .edge ⟨1321354, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (4,8), (2,10), (4,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨92166, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨43018, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨532504, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82097, ⟨[(0,6), (4,6), (0,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403633, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨71200, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403864, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9528, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨70836, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨70036, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655564, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨6348, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨5226, ⟨[(1,6), (3,6), (0,7), (1,7), (0,8), (3,8)], [66]⟩⟩,
  .edge ⟨1180426, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606220, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨655465, ⟨[(0,6), (3,6), (0,7), (1,7), (1,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨484448, ⟨[(0,7), (1,7), (0,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨435308, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨42156, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨795808, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨42090, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨655960, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨42307, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨49354, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49321, ⟨[(0,6), (3,6), (0,7), (2,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨1314985, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨1183849, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨43113, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨92261, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨1321152, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1316000, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨408192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨534848, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨92492, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨1183497, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1183264, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨404096, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533827, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨1315142, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨396852, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49478, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨49816, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨86342, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨396945, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1184035, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨664099, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786634, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659217, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨786758, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨794644, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576273, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BMCHAX9JAGUbAAFZAAAAAAHnAAGUAC7RAAKfAACaABgXAANNAABmAA3jAAWlAARPAAGcAATDAABcAAVFAAEIAAAEAAiVAAZDAABcAAbTAADgAAhdAAeBAADiAAgLAAGeAAACAAFOAAwPAAlFAAAIAAvBAAudAApLAAAKAArTAADgAAthAAB6AAGaAAFOAACiAA2LAAzTAADgAA1pAAEGAABOAAFCABJVAA6LAAGeAA8BAADiABEPAA_FAAAIABDlABCDAABcAAACAABMABIlABHDAABcAAACAABCABXPABMFAAAIABSlABPTAADgABRpAAByAAEqABWBABVLAAAKAAEiAACiABfLABelABbBAAAKABdDAABcAAFaAABCAAEiABiTAADgAC6jACVlABsDABnNAAAMABpPAACIABrpAABuAABeAB6PABvNAABCAB1LAByBAAAKAB0pAAByAABeAB5BAB4VAADiAAAUAAACACIFAB9NAAFUACDLACABAAAKACCVAAGeAAAqACHBACGVAADiAAAUAAACACQLACPNACMVAAGeACOBAAAKAAAqAAAEACUBACTVAADiAAF2AAAGAChPACeDACZNAAAMACdhACcdAAB6AAFOAAAaACgFAAAIAACQAC5NACkDAAAMACuLACnVAAGeACtFACsdACrBAAAKAAAqAAFOAACQAC4VAC3dACyBAADiAC2FAC1hAABaAABiAAAGAAFOAAFCAAFKAACSAElXAEANAC_TAAAgADlPADQLADDBAAA0ADFDAABcADPhADIVAAAUADKFAABsADOlADNjAABCAAFaAACiAAASADkhADTDAABcADVFAABsADfBADYfAAAiADclADbVAADiAAC6ADeVAADiAAC6ADjjADilAABCAACsAAGGAAASADnfAACaAD_lAD-hAD1LADsDAABcADuBAAA0ADwVAAAUAD0FADzjAAEIAAFaAAE2AD9dAD4FAABaAD8BAD7VAADiAAC6AAAGAAA8AAASAACEAEkjAEDDAABcAERFAEGlAAEIAEQPAEJfAACaAELTAACcAEPhAEOdAABaAAFOAAASAACEAEjlAEiPAEVTAAHYAEhhAEYfAAAiAEcLAEbdAAEMAAHiAEgBAEfVAADiAAC6AAACAAASAAAEAAHyAADqAGTNAFePAEzTAEqfAACaAEyjAEtDAAC2AEvlAABCAExFAACcAACQAACSAFLLAE2fAACaAFKjAE_DAE-hAE7dAAB2AE9lAABCAAFOAAASAFJhAFClAABCAFIdAFFBAAGWAFHVAAFuAAAqAAFOAAASAACSAFdjAFchAFVDAFQdAAB2AFSfAAAiAFUlAABCAAFOAFbBAFYfAAAiAFaVAADiAAC6AABqAAASAACSAGSlAF1DAF0jAFjTAAC2AFzhAFmFAACKAFsVAFpLAAD2AFrBAADiAAAGAFufAAAiAFyLAFxBAAACAAE2AAC6AAASAACSAGDBAF4fAACaAGCFAGBjAF8TAAGEAGAhAF_dAABaAAA8AAASAACSAACWAGRLAGQFAGPjAGITAAGEAGOhAGLfAAAiAGNdAABaAAA8AAASAACSAACWAABqAACEAABwAPETAGXRAADgAKNZAIINAGbXAAD0AHBPAGeFAACcAGgDAAC2AGmLAGjBAABYAGlVAAFqAAAqAGujAGpnAAG6AGtBAGsVAAAwAADyAAFyAG4BAGxVAAAwAG3nAG0hAAAQAG2pAAC8AAEGAADIAHAnAG7hAAAQAG_dAG-fAAHkAAFwAAGQAAFyAHpLAHSjAHFBAABYAHHDAAC2AHJhAAAQAHLnAAG6AHRlAHOFAAGEAHQVAAFqAAAqAACEAHUhAAAQAHglAHfpAHYFAABWAHaBAABYAHcDAAC2AHeVAAFqAAAqAAEGAHiDAAC2AHodAHlBAABYAHnVAAFqAAAqAAEMAHzjAHsDAAC2AHunAAG6AHyVAHxBAAAwAAFyAADyAH_VAH2BAAAwAH4DAAC2AH-FAH9lAH8nAABSAAFyAADwAAAGAIHnAIGlAIDFAABSAIFDAAC2AAF2AADKAADIAIuFAILPAACcAIjXAIcjAIPDAACMAIXVAISlAACyAIUhAAAQAIWnAACSAACEAIZnAACSAIblAACyAACEAIehAAAQAIilAIhnAABSAADqAABCAItnAImhAAAQAIolAABSAIsjAIrpAAC8AAHKAABCAAHQAJkLAIxVAAFqAJVDAI0XAACMAJAjAI9PAI4pAABGAI6hAAAQAI8nAABUAAHQAI_nAABUAAHQAJKPAJJnAJEBAABYAJGhAAAQAJIpAAC8AAEGAADqAJUlAJTnAJSfAJPhAAAQAJRBAABYAAEsAAEKAADqAABCAJXBAABYAJjXAJinAJbjAACSAJhfAJehAAAQAJgpAAC8AAD-AAG8AAHaAAAqAJ6DAJnXAACMAJrjAJqnAABUAAHQAJ5VAJuBAAAwAJ4PAJ3nAJ2fAJzhAAAQAJ1dAAHkAAHIAAEKAADqAAAGAAAUAKMBAJ9VAAAwAKLXAKKnAKBjAACSAKJfAKEhAAAQAKIPAKHpAAC8AAD4AAAEAAFsAADyAAAUAAACAMtNALWPAKRFAACcAKrjAKUDAAC2AKgLAKXBAABYAKZlAABCAKbnAAG6AKfVAKeXAAAUAACQAACiAKinAAG6AKklAABCAKqVAKpXAKoBAAFiAACsAACQAAC6AKtDAAC2ALBXAK4LAKxBAABYAKzVAAAUAK3lAK2pAABOAAD-AACKALAVAK7BAAFiAK_lAK-pAABOAAHqAACKAAC6ALPBALKdALFLAABYALJnALIpAAC8AADSAACSALOlALNpAABOAADSAACKALVLALUpALTlAABOAACKAADSAABqALwjALZnAAG6ALvlALcFAAGEALmLALfDAAC2ALlXALiVAAAUALkBAABYAAE2AACWALuVALpDAAC2ALtXALsBAAFiAAAGAACWAAC6AACEAMcXAMPLAL0BAABYAL2VAAAUAMOFAMDdAMAnAL7hAABaAL9lAABSAL_pAAC8AAF4AMCDAAC2AAFaAMJlAMGDAAC2AMInAABSAAFaAMNnAMMpAAC8AAF4AACEAAE2AMbVAMSBAAFiAMUDAAC2AMalAMZFAMYnAABSAAGGAAAGAADwAAC6AMslAMfDAAC2AMlLAMkFAMjpAABgAADSAACWAMrBAMqFAMpnAABSAACSAACWAABqAACUAN9PAMwFAACcAN8XANfjANGDAM9LAM2BAABYAM4lAAFYAM6VAAFgAM8nAABUAACiANFVANABAAAqANClAAFYANEnAABUAACsAAC6ANQBANJLAABYANPVANMlAAHoANOnAACqAAHyAAC6ANeVANdLANUlAADKANYdANXpAAHWAAHcANcnANbpAAC8AAHcAAHyAAACAAAsANvLANiBAABYANoDANnpANmnAAC8AADqAAEOANuVANtpANslAABOAACKAAEOAAAsAN7VAN2DAN1pAN0nAAC8AADqAAEOAN6pAN5lAABOAACKAAEOAAC6AABwAPDXAOmVAObjAOMDAODnAABUAOLlAOGFAACKAOILAAFgAOKBAAAqAAAGAACEAOaFAOVlAOQnAABSAOSLAAHeAOUBAACmAAACAOZnAOYpAAC8AAF4AACEAAAEAOllAOknAOfFAABSAOjDAOipAAC8AAEOAAAEAADqAABCAPCLAO_FAO2nAOvdAOslAABSAOupAAC8AAF4AOxpAAC8AO1jAO0lAABSAAF4AAEOAO-jAO9lAO6DAACKAO8BAABYAAAsAACEAADqAPBBAABYAAE2AAC6AABwATaZARvRAQaNAPJDAAAMAPpPAPMFAAAIAPSBAPPLAAAKAPRVAAAwAACgAPijAPVXAABwAPXhAAAQAPhdAPanAADqAPclAABCAPgLAPfVAAC6AAAqAACGAAGQAPolAPlpAAByAPnXAABwAAEGAACKAPvBAPsLAAAKAPuVAAAwAACgAP_jAPynAADqAP-lAP1FAAFUAP9LAP4XAABwAP6hAAAQAP8VAAC6AAAqAAAGAABQAQVlAQKFAQDhAAAQAQFpAABWAQJVAQIXAABwAAEGAAD-AQULAQNhAAAQAQPVAAC6AQTdAQSXAABwAAAqAADmAAAGAQZLAQYXAABwAAHYAADwAROPAQ1LAQeBAAAKAQgFAAAIAQojAQlDAQkXAACMAAAgAQnVAAC6AAC4AQqhAAAQAQulAQtpAAByAAEqAQ0dAQzDAQyXAACMAAAgAACKAAEoAQ3FAAAIARBjARAXAQ7DAACMAQ_BAQ-VAAAwAACgAAACAAAgARDhAAAQARHlARGpAAByAAEqARNdARMBARLVAAAwAACgAABMAAEoARuXARRDAACMARhBARgFARZlARWpAABWARYjAACyAAEqARbhAAAQARfjARenAACSAABQAABCAAAEARtFARojARllAACyARnnAACSAABQARslARrpAABWAAEqAABCAAAEAAAgATZnARyhAAAQASejAR1XAACSASdNAR4DAABUASELAR7BAAGuAR_PAR-VAAEiAAAqASDdASCVAAEiAAAqAAHgASSFASRVASIlAABSASKPAAGkASMBAAAwASQdASPfAAFSAAAcAAF0AACgAScdASbVASWBAAAwASafASZPAAE6AAAGAAAcAACgAAGQAAAgASslAShpAAC8ASrNASmPASlXAAFKAAEGASqdASpfAAFOAAAcAAHgAAEqATEXATBNAS0PASxFAAGmASzDAACMAACKAS6VAS3DAACMAS5pAAC8AABOATALAS9DAACMAS_pAAC8AABOAACgATDpAAC8AAEqATYNATXPATKVATJpAAC8AAEGATWLATRBATODAAACATQFAAAGAACKATVDATUFAAAEAACmAAAqAACgAAHYAAAgAADWAX8RAVjPAUkNAT9LATgBAAAKATiDAAAMATujATlFAAAIATnlAABCATpnAADqATtVATsXAAAUAACQAACiATwFAAAIAT4XATzVAAAUAT3lAT2nAACEAAFaAACKAT8lAT7pAAByAADSAACKAT_FAAAIAUTjAUCDAAAMAUSVAUFnAADqAUHlAABCAUNdAUMBAULXAAFQAACQAACGAURBAUQXAAFQAACQAACGAAB8AUjVAUWDAAAMAUeXAUZBAAFQAUdlAUcnAACEAAHsAACKAUipAUhlAAByAACKAADSAAB8AVELAUnBAAAKAVDXAUqFAAAIAU6jAUzDAUulAACIAUwnAABUAUyVAADCAACiAU5VAU2lAADKAU4nAADIAADGAAC4AU-lAU9nAACEAACCAVCVAVBDAADCAACKAAEmAAAgAViVAVhXAVIFAAAIAVYjAVRDAVMlAACIAVOnAABUAVQBAAAqAACGAVXBAVUnAACqAVWlAADMAADGAAACAVclAVbnAACEAACCAVgBAVfDAAAqAACKAABMAAAgAAB8AWzNAWMLAVnBAAAKAV1jAVqDAAAMAVwFAVtlAAFUAVvnAADqAABQAV0XAVzVAAAUAADAAAFeAWDXAV4VAAAUAWCFAV_nAV8lAABSAV-pAAC8AABOAWBDAAAMAAFaAADAAWLlAWIFAWHnAABSAACSAWKDAAAMAAFeAAHOAWyVAWbjAWQnAADqAWalAWTFAAFUAWVDAAAMAWZXAWYBAAFQAAAGAAFeAABQAWpXAWeBAAFQAWoFAWllAWinAABSAWkDAAAMAAHsAWnDAAAMAADwAAAGAWxlAWuFAWtnAABSAACSAWwDAAAMAAFeAAHOAAB8AX7XAXaLAXHnAW4BAAAKAXCFAW7lAABSAXBjAW-DAABUAXAVAADIAAC4AABCAXGDAXFVAADCAADAAAAEAXZlAXYjAXRFAXMDAACKAXOBAAAKAXQVAAC-AAC4AXXDAXUBAAAKAXWVAADCAADAAAAEAACCAABQAX6VAXvjAXqFAXllAXgnAABSAXiDAACKAXkBAACmAAACAXpnAXopAAC8AABOAABQAXuDAXtBAAAqAAAGAAAEAX5lAX4nAXzFAABSAX3BAX2DAAAqAAAEAAAGAACCAABCAAB8AAAgAAAOA0TFAi-ZAZ_PAZETAYDbAAA-AYFRAAAIAYhXAYINAAGmAYKDAACMAYQLAYNVAAGMAYPBAAAGAADiAYanAYZfAYUhAAEAAYWpAAEYAYYjAACSAABuAAEEAYgBAYfjAYeVAAAwAADyAADqAAACAY5nAYkhAAEAAYmlAABSAY4DAYpNAAAEAYxLAYsjAABUAYwfAYvdAAFSAAEMAAEKAY3fAY0jAABUAY2pAAEYAAEGAAEKAABcAY_LAY-NAY9DAAAEAABcAAHQAZDNAZCDAAAEAABcAAHQAZGRAAAIAZkNAZRLAZKVAAGMAZMDAAAEAZOXAAGmAZQBAAAGAAAqAZTXAAGmAZbnAZWDAAAEAZaBAZZVAAAwAAFgAABYAZjBAZeVAAAwAZibAZhDAAAEAAFgAACgAABYAZ0LAZnVAAGMAZzDAZqXAACMAZujAZtBAAAGAAFiAZynAZxBAAAGAAFiAADqAAC2AZ-BAZ3VAAAwAZ9bAZ8XAZ7DAACMAAC2AAAUAACgAABYAdRDAaCXAACMAbQNAaFRAAAMAavLAaUTAaJbAACuAaPjAaMBAAACAaOVAAGoAADiAaRVAAGoAaTBAAACAADiAaelAaXjAACKAaZVAAGoAabnAABSAadBAAACAAHwAaunAahjAABUAatbAakVAAGoAaqdAanhAABAAapBAAACAAHoAasBAAACAAHoAAHYAACEAbBnAaylAABSAa0jAABUAa8bAa3TAACuAa7BAa6VAAAwAADKAABYAbABAa_VAAAwAADKAAGYAbLBAbEVAAAwAbKbAbJlAbIjAACKAADIAACEAADyAbPlAbOpAABWAABEAACEAcWjAbpBAbUnAABUAbebAbXVAAAwAbdLAbaRAAAKAbclAACKAACEAAAUAboRAbnTAbihAAASAbkpAABGAbmlAACKAAHKAAAgAAHQAcFTAb2RAbthAAASAbvbAAAOAb1LAbypAABGAb0lAACKAAHKAAA0Ab4nAABUAcALAb_bAb8VAAB8Ab-lAACKAACEAAHQAcEbAcDpAABGAABEAAA0AcVbAcIlAACKAcULAcNdAcMpAABGAABOAcPnAABUAcTRAcSVAAC6AAFiAACEAABYAAAgAc8bAcnTAcaRAAAOAciLAcdBAACOAchnAcglAABSAABCAADqAcmnAcllAABSAABCAADqAc7lAcyBAcrVAAAwActnAABSAcxRAcwLAAAKAAAUAADqAc0nAABSAc6LAc5RAc4VAAC6AAFiAADqAABYAABCAdQlAc_nAABSAdPRAdOTAdJLAdEhAAASAdGBAAAKAdIVAAC6AADiAdNBAdMVAAAwAAAUAAA0AAAgAADqAABCAf9BAeolAdVVAAAwAd5LAdYRAAAKAdijAdbNAABMAddXAACyAdhbAdgTAACOAAC2AABcAd2bAdlTAACOAdvdAdonAABSAduNAdrfAAFSAdthAABAAAAcAAC2Ad1NAd0fAdzpAABWAABuAAA8AAC2Ad4nAABSAAEUAedXAd8jAACyAeONAd_RAABwAeLbAeCTAAAgAeIdAeFhAABAAeHfAAFSAAAcAeKpAABWAABuAeNnAABSAADyAecbAeVdAeSnAABSAeUpAABWAABuAebTAeYRAAAOAeanAABSAADqAAC2AAD2AenbAemTAehRAAAOAejnAABSAelpAABWAADuAAFgAABcAfoTAfFbAesRAAAOAeuLAACOAewVAAAwAfAjAe7XAe0NAAAgAe4dAe3nAACSAACEAe6nAACSAACEAe_nAe-NAACCAAAUAACEAfENAfDXAAAgAADKAABCAfVNAfUXAfJRAABwAfTnAfMjAACSAfOhAAAaAfSdAfRpAABeAABuAAECAACEAABcAfhRAfYhAAASAfgjAffXAfcVAAAwAfeLAAAKAAD2AABcAABCAfnnAfmXAfljAACSAABCAABcAACEAf8jAf7NAfyRAftXAABwAfvLAAAKAfxVAAAwAAFgAf6nAf1VAAAwAf3LAAGuAf5XAACSAAFgAACEAAC2AAFYAh_LAhITAgbbAgCRAAAOAgEVAAB8AgaXAgNjAgIpAADSAgKnAACSAgMlAACyAACEAgPNAAAgAgVdAgUlAgTnAABSAADqAABCAgZlAgYnAABSAADqAABCAAAqAhHXAgujAglNAggRAABwAgipAABeAgkVAAAUAADiAgpRAgoVAAC6AADiAgrlAACyAgtnAACSAACEAg0NAgxhAAAaAgzVAAAUAADiAg8RAg3hAAASAg7lAg6VAAC6AADiAABCAhGnAhBdAhAfAAFSAAEEAhFfAhElAABSAABCAAA8AADqAABcAh-NAhvjAhQRAhNXAABwAhPVAAC6AAAqAhWXAhTlAACyAhVnAACSAACEAhgnAhddAhalAABSAhcVAAEiAAAqAhfVAAEiAAAqAhubAhtlAhsVAhpdAhmfAAFSAhohAABAAAAcAhrfAAGyAAA8AAAqAACEAABcAh9lAhynAABSAh8bAh5RAh2XAABwAh4VAAC6AAAqAh7pAABWAABuAAEUAAFYAAC2Ai9NAiORAiNTAiEXAABwAiKjAiHhAAASAiJbAAAOAABcAiMbAAAOAABcAABYAiunAidXAiSjAACSAicTAiZdAiWhAAAaAiYfAAFSAAA2AibpAABeAABuAABYAitbAimdAihlAABSAilTAikjAACCAADwAABYAisTAipjAACCAirlAABSAADwAABYAABcAi0bAizpAiylAABWAACEAABEAi8jAi7XAi6TAi5pAABeAABEAABYAABcAAEUAAACArCRAjBPAAAIAl9NAjEDAAAMAkejAjpBAjILAAAKAjaVAjLXAAFQAjZbAjOnAADqAjQTAADaAjSfAADkAjYhAjVlAAFUAjXdAADmAAFOAADUAABcAjgTAjdnAADqAjflAAFUAAFCAjobAjnXAjklAAFUAjmnAADqAAFCAAFgAAB8AkRVAj-LAj7bAjuXAAAUAjwnAADqAjyfAAFsAj0TAACgAj2lAAFUAj6dAj5pAAD4AABOAAFOAj9XAAAUAABcAkQTAkBnAADqAkLhAkEdAADcAkGfAAAcAkKXAkJpAAEqAAFEAABoAkPXAkOlAAFUAAFGAADUAABYAkdbAkcXAkVTAAAgAkbhAkYnAADqAkapAAEGAAEyAACkAAAqAAAoAlgXAk9bAk0BAkjLAAAKAklTAAAgAknVAAFQAkzlAkwdAkrnAABSAktfAAEKAkvhAAHSAAGaAkyfAAEKAADeAAFYAk2TAAAgAk8LAk5VAAAUAk7nAAHQAAFaAABYAlRVAlABAAFQAlCLAAAUAlQTAlLdAlKnAlHhAADcAlJlAABSAADwAAEUAlPlAlOnAABSAAEUAADwAABYAlfBAlULAAAKAlelAldTAladAlZnAABSAAEUAlcnAABSAAEUAAB8AAFWAAAoAl8bAltBAlkLAAAKAloVAlnnAAF8AACSAlsTAlrnAADWAACSAAFgAl7VAlyLAlxnAADyAACSAl6TAl5hAl2dAADcAl4fAAAcAABoAADUAABYAAAqAABcAphTAnSLAmBBAAAKAm5VAmEbAACgAmaXAmNjAmIDAADCAmKnAADIAmMlAAC-AAFMAmPDAADCAmZnAmWdAmThAADcAmVlAABSAABCAmYlAABSAABCAAEUAmqjAmpDAmkdAmflAACKAmhhAADcAmjnAABUAAFKAmmlAACKAmonAABUAAFKAABcAmydAmxnAmuhAADcAmwlAABSAABCAACSAm4lAm3DAm2nAABSAACSAABcAABCAnRbAm8nAADWAnIjAnHhAnAdAADcAnEXAnDpAAEGAAEyAnGfAAAcAAE-AACkAnQXAnPhAnMdAADcAnOfAAAcAAE6AACkAACSAAAoAo6VAoLBAnWbAADaAnsXAnfjAnaDAAAqAncnAACqAnelAACmAAFMAnhDAAAqAnrnAnodAnlhAADcAnnlAABSAABCAnqlAABSAABCAAEUAn8jAn7DAn2dAnxlAACKAnzhAADcAn1nAABUAAFKAn4lAACKAn6nAABUAAFKAABcAoEdAoDnAoAhAADcAoClAABSAABCAACSAoKlAoJDAoInAABSAACSAABcAABCAo5DAoinAoXdAoQhAADcAoSjAABUAoUbAADWAoWlAABSAABCAoZjAABUAofXAocbAADWAoelAABSAABCAohbAADWAAA0AowjAopdAomhAADcAoolAACKAAFGAorlAACKAovhAoufAAAcAAFOAACYAo4XAo3hAo0dAADcAo2fAAAcAAE6AAFIAACSAAACApSDApNnAo-bAADWApEdApBjAABUApDlAABSAABCApMBApHjAABUApLXApKlAABSAABCAAAUAAAoApRjApQlAACKAAFCAAEiApgbApfhApWnAADWApejApdXApadAADcApcfAAAcAADeAAAUAAEiAAFAAAD2AqZXAqYDAp3VApqnApnLAADCAppBAAAqAABYApyjAptlAACKApvBAAAqApxLAADCAABYAp0BAAAqAp2LAADCAABYAqPLAp6BAAAKAqObAqDjAp-nAABUAqChAqBpAAEGAAEyAACkAqNhAqGdAAGQAqMpAqJnAAF-AqLfAAGSAAE6AAEqAACkAAAoAqXbAqSnAAF-AqWjAqVlAACKAAFCAAEiAAB8AAC2ArBbAqwLAqrjAqeBAAAKAqqVAqhnAADyAqphAqkfAAFsAqolAqnDAACKAAC2AAFKAAAaAAFiAqvlAqunAABSAACSAABCArAVAq_BAq6jAq5DAq2nAABUAq4lAACKAAFKAAC2Aq-pAq9nAAF8AACSAABeAABYAAAUAAAgAxgbAuxTAsUPArHnAADYArpNArYLArLfAACeArNXAAAgArXjArQlAABCArSBAAAGArUVAACgArWDAAAEAAAqAACSAraXAAAgArcDAAAEAroBArnjArgfAACeArilAABCArmdArlhAAHgAADUAAFOAACSAABqAr7LArsfAACeAr6jAr5XArwVAACgArylAAHYAr0BAAAGAr4hAr3dAAHgAAFOAACkAABwAADqAsTjAsMBAsLXAsAfAACeAsClAAHYAsKdAsFhAAHgAsJDAsIVAAAqAAC6AADoAAFOAABwAsSpAsRhAsQXAAEGAABwAABKAAA4AADqAteNAszLAsiBAsZnAAEuAsbfAADsAsdXAAAgAshjAsglAABMAACEAACSAskXAAAgAsujAsnVAACgAstDAsqnAABUAsslAACKAACEAAAqAsylAsxnAABSAACSAACUAtFnAs8DAs3jAABUAs5XAAAgAs7lAABSAACUAtABAs_VAAF8AAC6AtEpAtDXAAAgAABqAAA4AtVBAtUVAtJXAAAgAtTjAtMDAAC4AtQdAtPhAADmAADUAtSfAADkAAA8AACSAAC6AtdpAtchAtZjAAEqAtbXAAAgAACSAABKAAA4At2nAtjDAtiXAAF-AABwAtpBAtmLAAEuAtoVAAF8AAC6At1LAt0hAtzpAtudAAGsAtyXAtxVAACgAAAsAABwAAE8AADoAAACAuwjAuZLAuYXAuNdAuGBAt9fAAB-At_VAACgAuBhAACAAuFDAuElAACKAACEAADoAuKDAuJlAACKAACEAuMVAACgAAAsAuXlAuQDAACKAuSVAACgAuWhAuVpAAEGAAE8AAB2AACEAABwAupBAuoVAunXAueDAAAqAuidAuhlAACmAACEAumhAullAACmAACEAAB2AABwAAC6AuvpAuuhAutXAAEGAABwAABKAAA4AADqAw5NAwCBAvJPAu2LAAAGAvIVAu5XAAEsAu7nAAF8AvHjAu-DAAAEAvGhAvBdAADmAvDfAADkAvFlAABCAAFOAAASAACSAAC6AwBhAvslAvNnAABSAvZjAvQLAABMAvYVAvTXAACmAvVdAADmAvXfAADkAAA8AAC6AvrXAviLAvdDAAACAvfdAAHIAvhfAAHGAAA8AvqVAvlDAAAqAvndAADmAvpfAADkAAA8AAC6AACSAvwVAvvnAAF8AACEAwALAv7XAv0DAAACAv6pAv3dAAHIAv5fAAHGAAA8AABOAv_jAv-nAAGuAACEAACUAAC6AAASAw4LAw3VAwiPAwHDAAAEAwVjAwKlAABCAwUhAwNdAAFuAwPXAAAUAwRfAAG0AwTnAAGkAAFOAAASAwhhAwYdAAFuAwaXAAAUAwgnAwdlAABSAwffAAG0AADQAACSAAASAw2hAwvlAwqjAwndAAGwAwpfAAGyAAA8AwsnAABSAwuXAAAUAACSAw1pAwyjAAD4Aw0XAAAUAACUAABOAAASAAAuAABYAxfXAxeDAxbjAxMBAw_VAAAqAxLhAxCdAAGQAxEnAABUAxGlAACKAxKPAxJLAAAGAAC6AACEAAASAxahAxPnAABUAxRpAAEGAxZLAxUlAACKAxYPAxXVAAF2AAAuAABOAAA4AAASAxdnAAF-AADqAAC2AABwAzeNAyrLAx0PAxlBAAAGAxzVAxyTAxtjAxqDAAAEAxsXAAAUAABcAxvDAAAEAxxXAAAUAABcAAAOAAAoAyqTAyPjAx8BAx5lAABMAx7nAAGuAACEAyOVAyLlAyGdAyBnAABSAyDDAACKAyFXAAAUAABcAyIDAACKAyKXAAAUAABcAyNpAAEqAAF4AAAoAyfXAySVAAAUAyeBAyVDAAACAydlAyadAyZnAABSAAEUAycnAABSAAEUAAF6AAAoAypDAyolAyjBAAACAynVAymnAABSAACSAAAoAACUAABcAAAOAzdBAzcTAy_PAy2nAyxjAAGkAyzDAAAEAy1pAAEcAABuAy4DAAAEAy-jAy9VAy8XAAEsAABcAAC6AAEUAzbVAzOjAzHlAzEDAACKAzGXAACmAABcAzNnAzKDAABUAzMXAACqAABcAACEAzWXAzRDAAAqAzVlAzUnAABSAAEUAAF6AzalAzZnAABSAACSAACUAAC6AAAOAAAkA0SDA0RTAz8nAzvPAzoBAzljAABUAznpAAEcAAEOAzqpAAEcAzuLAztjAABUAAEOAAAkAzxjAABUAz7XAz2BAz1lAABSAABCAz6VAz5lAABSAABCAAAoAABwA0KLA0JXA0EPA0BBAAAGA0DVAAF2AAAoA0IjA0HlAACKAACEAADqAABwA0QBA0PXA0OVAAAqAAC6AABwAAAkAAAOAAAmBA7DA6CBA3tbA1QVA0jLA0aRAAAKA0cTAACgA0eNAAACA0gZAAAwA0iXAAAqAABwA0lXAAAqA0nZAAAwA07RA0qNAAAMA0sTAADaA00jA0zPA0wnAABUA0ypAAD-AABeAACcA06pA05PA04nAAF8AACSAACcAABeA1PNA1MPA0_nAAF8A1LjA1CTAAC4A1EfAADkA1KhA1HlAABCA1JpAAD-AABgAAASAACSA1OTAAC4AACcAABwA2mLA15TA1URAAAKA1WNAAACA1YZAACOA1anAAEuA1sPA1rjA1elAADwA1odA1nXA1ifAADsA1khAAF0A1mpAAEGAABgAABwA1qfAADsAAFOAADqA14jA13lA12XA1xfAADsA11dA10hAAEMAAGiAAA8AABwAACEAADqA17RAAAKA2lPA1-NAAACA2UjA2NXA2CZAACMA2MhA2FlAADwA2HnAABUA2JdAAF0A2LfAAGSAAFOAAASA2TZA2QlAADwA2SpAABGAABgAABwA2eXA2XfAAGSA2dpA2chA2bnAAF-AADqAAAcAAD6A2kZA2jlA2inAAGIAADqAAGEAABwAACcA3KXA2pZAACMA3JRA2sNAAAMA26PA2zlA2wnAACEA2yjAACIAAEiA21nAAF-A25jA24pAAEGAABgAAEiA3ITA29nAADWA3HlA3GjA3FhA3CfAAAcA3EdAAEMAADeAAGgAAEiAAFCAACcAAC6A3oZA3RTA3ORAAAOA3QNAACuAAAUA3djA3cPA3bNA3WRAAAMA3YlAABCA3apAABGAABgAAAUAACcA3nlA3mNA3lPA3iRAAAMA3knAAHuAADIAACcAAAUAAHeA3sRA3rNAAAMAAAUAAC6A4hRA3wNAAAMA4GXA3zZAACMA31LAAAKA33VAAAqA4FPA4ETA3_lA38jAACIA3-nAACEAAEiA4DjA4CnAABUAAH0AAEgAAB8AAEkA4SjA4RPA4KLAAAKA4QTA4NlAACIA4PnAABUAAH0AAAgAABsA4glA4fTA4ePA4bZA4YLAAAKA4apAABOAAEGA4dnAACEAACSAABsAAAgAAEIA5TZA4kXAACMA5ENA41PA4oLAAACA4ujA4rnAABUA4tlAABCAAH0A4wVAAAwA40lA4znAAHuAADIAAEIA5DnA44jAABUA5ClA5BfA48dAAFOA5ATA4_hAAAeAABaAACcAAFoAAEIAAFmA5SPA5JjA5InAABUAAHQA5RnA5QlA5NLAAGIA5PVAAAwAAAUAAEIAADqAABsA6BPA5sNA5XLAAACA5rTA5ilA5bjAABCA5hVA5eXAAAqA5gpAABOAADSAAC6A5qnA5ljAABUA5pXA5oVAAAqAAC6AAEIAAH0AAAOA6ATA55jA54XA5xVAAAqA53LA50lAADwA52nAABUAAH0AAC6AABwA5_XA5-lA59pAABOAAEOAAEQAABwAAAOAAESA8ORA6FNAAAMA7dTA60bA6JZAAAOA6LnAADWA6jVA6OLAACgA6cjA6bPA6SlAACIA6WdA6VpAAGqAABgA6ahA6ZfAAAcAAFOAABaAAAGA6iPA6hlA6gpAABOAAE0AABMAAAGA6zlA6qPA6njAACIA6ppAABOAAEyA6yjA6xXA6whA6vpAAEGAAEyAACkAAEsAAE4AACiA7cVA7JLA64ZAAC6A66XAADCA7CjA7BPA6-lAACIA7AnAABUAAH0AABsA7IlA7HPA7GpAABOAADSAABsAAEIA7bPA7WjA7NlAACIA7ThA7QZAAASA7SnAABUAAH0A7VnAABUAAH0A7alA7ZnAACEAAEeAABMAAAGAADiA8NLA7yXA7hVAADCA7jZAACMA7xbA7slA7rPA7ojAACIA7qpAAGOAAEqAACcA7wpA7vjAAEGAAGEAABgAAAoA8MPA8LVA72ZAAC6A8EjA8DbA76nAABUA8ChA79dAAFuA7_lAACIA8BfAAFsAAFOAAAaAAAgA8KbA8JpA8InAADyAACSAABeAAAgAAFiAACcAABYA-gZA9pLA8SXAACMA9MbA8rVA8WTAAB8A8qPA8ZNAAGoA8ljA8clAAGKA8gdA8fpAABGAABgA8khA8jpAABGAABgAABaA8plA8onAAFCAADqAAGEAACcA87NA8uTAACuA86PA81jA8ylAABCA80pAABGAABgA85lA84nAAHuAAHwAACmAACcA9DjA9CPA8_pAABGA9BnAABUAAH2AAEsA9LTA9KlA9JnA9IPAABQAAEsAADqAACmAAFiA9aNA9RPA9QVAAGoAADiA9ZnA9UjAABUA9YlA9XVAAGoAADiAAEIAAFmA9oPA9fjA9enAABUAAHQA9nTA9mlA9lVA9knAAFCAADqAADiAAEIAAAgAABsA-DnA9sXAACMA94bA93TA9wNAACuA92PA9zlAABQA91jAABUAABMAAAGAABYA-CfA-BNA98jAABUA-AlA9_PAAHuAAAGAAEIAAA0AAAyA-RbA-GXAACMA-MjA-LPA-KpAABGAABEAAAGA-QNA-PTAACuAABYAADqA-fPA-eTA-ZNA-YlA-XpAABOAABEAACsA-djA-cXAACMAAA0AADqAABYAAAGBAqLBADbA_gVA_DNA_APA-nXAAAUA-zjA-qTAACgA-slAABCA-yhA-vdAAFuA-xpAAD4AABgAAASA-1TAACgA-_hA--nA-5lAAG2A-7dAAFuA-9fAAG4AADQAACSAAASA_CTAACgAACcA_fXA_UjA_RPA_ITAACgA_QhA_LlAADKA_NnAABUA_PpAAEGAABgAAASA_TTAACgAACcA_WTAACgA_ePA_dpA_chA_bnAAF-AADqAAASAAEOAACcAABwBACPA_xXA_wTA_rlA_mNAAAgA_ojAAHYA_qnAABQAADqA_vpA_unAAF-AACiAABgAAAuBABNA_6lA_5TA_2nAABQA_4jAABCAACSAAAuBAApA__jA_-TAAEqAAAuAACmAABgAABwAAE2BApPBAoVBAXNBAWTBAPlBAKjAABCBAMXAAAUBAOpAABOAADSBATjBASnAABUAAH0BAVXAAAUAAEIAAAOBAnTBAgjBAfXBAclAADKBAenAABUAAH0AABwBAmXBAllBAkpAABOAAEOAAEQAABwAAAOAAAoAAESBA6bBA5PBA4pBA3TBAwlAABOBA2nBAzXAAF-BA1jAABUAACwAACsAABYAAA4AAAGAAAkBHNBBE2bBC3TBBoRBBBVAADaBBDZAAAOBBFnAADWBBbXBBINAAAgBBaPBBXjBBMlAAHYBBSdBBPLAAAKBBRhAAHgAAFABBWhBBVfAAAcAAFOAABaBBZLAAAKAAEiAAAEBBdLAAAKBBnPBBmjBBlhBBklBBjNAABCAAAUAACQAADUAACSAAF2BCSZBBrLAACOBB_NBBuXAAAgBBwVAAAwBB4jBB3PBB0lAABCBB2nAACCAAC0AAF2BB-lBB9PBB8nAABQAADIAAF2AACKBCLjBCIXBCHPBCElAAHOBCGnAACSAAHyAAAEBCKVAAAwAAAUBCRlBCQPBCPnAABQAADqAAAEAACKBCiNBCVXAAAgBChPBCcjBCZnAACCBCblAABCAACQBCglBCfnAABQAACSAACKAACWBC2PBCrlBCmnAABQBCqjBCpXAAHYAABwAADqBC1pBC0nBCzhBCwLAAEuBCyVAAF8AAC6AADoAAHyAABgAAAEBE1NBEIXBDhjBDGRBC9VAAFQBDFPBDAlAABCBDCnAADqBDEpAAEGAABgAACcBDgPBDPLBDKVAAAUBDMlAABCBDOpAAEGAABgBDVZBDSlAABCBDUpAADSAABgBDfhBDYlAABCBDeVBDbnAACqBDdpAAEGAABgAAC6AAASAACcBDtRBDkVAAFQBDsPBDrlBDonAACEBDqpAAHKAABuAACKAACcBEHPBEGlBD1LBDyVAAAUBD0pAAHKAABuBEBhBD8VBD5nAAF8BD7pAAHKAABuBD-dAAB0BEApAAHKAABuBEFZBEEpAAHKAABuAAASAACKAACcBE0PBEhjBEYLBENnAAGuBEVZBEQpAAHEBESVAAAwBEUlAABCAABgBEXlAABCAACQBEgVBEbZAAAwBEdnAAF8BEflAABCAACQAAFgBEnVBEkZAAAwBEmnAAF8AACSBEzLBEylBEvZBEsRAAAKBEupAAHCAABuBExnAAGIAACSAACKAAFgAACcAAC2BGMNBGLXBFejBFDZBE8RAABwBE-nAACSBFCPBFBlAABCAAH0AAFmBFRRBFGVAAFQBFILAAAKBFQPBFPTBFMlAABCBFOnAADqAAH0AAB8AAEkBFdPBFcTBFVlAABCBFbnBFYLAAGuBFaVAACqAAC6AAH0AAAOAAESBFuRBFtlBFiZAABwBFkLAAAKBFmVAAFQBFsPBFrTBFqnAACEAAEUAAB8AAEkAACKBF-PBF9lBF0ZBFznAAFKAAEUBF8TBF5LBF4nAAGIAAEUBF7pAABOAABuAAAOAACKBGKZBGJTBGInBGDhAAAaBGHdBGGpAABeAABuAABaAAEUAACcAAESAABcBG0RBGzPBGelBGRLAAAKBGdTBGcXBGZjBGWZAACUBGYVAADMAAD2BGbpAABOAABuAABcAAC2BGyjBGxXBGwTBGnVBGkZAAAwBGmnAACqAAH0BGthBGqZAAASBGsLAAAKAAD2BGvLAAAKAAD2AAC2AABcAACKAAAEBHMZBHLPBHCjBHBXBG6nAACSBHAlBG9LAADOBG_VAAAwAADyAAHyAABcBHKnBHJlBHGLAAGIBHIVAAAwAAD2AACKAADqAAAEAAAmBKNLBIyVBIHbBHSTAACgBIGNBIFPBHujBHXXAAAUBHfRBHanAADqBHcZAAC6BHelAABCAACQBHhlAABCBHnhBHkdAAFuBHmpAAD4AABgBHtZBHsdBHrfAADeAAAcAABaAAASBIElBH3RBHynAACEBH0ZAAC6BH2XAAAUAACSBH5XAAAUBH_ZBH8nAAFCBH-pAAHMAABuBIDhBICnAAG2AACSAAASAACKAACcAAC2BILNBIKXAAAUAABcBIhRBIgPBIZlBIQZAAC6BIYXBITjAADKBIXTBIWnAACEAAEUAAC2AABcBIfjBIeXBIdnAADIAAH0AABcAACKAAAEBIxZBIwPBIrjBIqXBInlAADKBIpnAACSAAHyAABcBIvlBIunAAFCAADqAACKAAAEAAAmBJqZBJpbBJoXBJTNBJCjBI5TAAAgBI7RAABwBJBPBI-lAABCBJApAADSAABgAACcBJETAAAgBJSPBJRlBJIRAABwBJOdBJLfAAE-BJNhAAB0AAAcBJQpAAHKAABuAACKAACcBJdjBJcPBJZlBJYTAAHOAAC2BJbpAADSAABgAAAEBJnTBJgRAAAOBJmlBJlPBJkpAABOAABuAAAEAACKAAC2AAAqAADiBKMbBKLXBJ6NBJ5pBJwTAAAgBJ4RBJzjAAEGBJ3lBJ2PAAHKAACcAACKAAAuAAEyBKKRBKFlBKEPBKDTBKAnAABQBKCjAAHYAAFaAAC2AAAEBKJjBKIpAAEGAABgAACKAAAsAAAqAAAoBLJbBKoRBKnTBKmNBKTXAAAgBKdjBKcPBKXnAACCBKZZAAAOBKblAABCAACQAAAGBKfZAAAOBKllBKkPBKjnAABQAACSAAAGAACKAAACAABYBK-ZBK9NBK8TBKtXAAAgBK1nBK0PBKxlAABQBKzjAACCAACKAAAGBK7lBK6pBK5PAABOAAAGAABEAACsAABYAAACBLINBLHPBLGXBLFpBLETAAAgAABYAAA4AABqAAAGAAACBLpRBLoVBLnNBLajBLZTBLYPBLRlAABCBLXXBLUZAABwBLWnAADqAAH0AABcAAAGAABYBLmlBLlXBLkTBLjPBLgZAABwBLinAACEAAEUAAAGAABYAABcAACKAAACAADiBMBZBMANBL3nBL2XBL1fBLwjAACSBL0PBLzlAAFKAACKAAAGAAAyAABcBL_lBL-TBL9XBL8pAABeAABEAABcAABYAACsAAACAAAkCAIJBjzFBXMDBQ7BBN8LBNBbBMiRBMLZAAAkBMNNAAACBMXnBMQlAACsBMSTAABYBMUXAABcBMWpAABEAABeBMZXAABcBMbfAAAyBMhjBMePAAAGBMglAACKAAFKAACSBMkVAADiBMmNAAACBM0jBMplAACKBMrXAABcBMtTAABYBMvPAAAGBMzZBMynAAEUAACEAABwBM2TAABYBM4PAAAGBNAlBM7XAABcBM_ZBM-nAAH0AADqAABwAABCBNjRBNOZBNFNAAACBNHPAAAGBNJXAABqBNLpAAA4BNNTAABYAAAgBNQNAAACBNSTAABYBNiXBNbnBNWlAACsBNYpAABEBNaPAAAGAABOBNdPAAAGBNhlBNgjAACKAACCAABQAAAgBNlTAABYBNnNAAACBN7XBNyjBNxZBNslAACKBNuPAAAGBNwnAACSAABQAAAOBN0PAAAGBN6nBN5ZBN4lAACQAABCAAAOAACCAAAgBPYVBOhZBOAbAAAoBOCXAAAqBOUNBOFRAAAsBOLlBOIjAACKBOKpAABgAAEGBONPAAAEBOPTAAC2BOTnBOSjAAFaAAHYAABQBOWpAAEyBOgTBOZRAAAuBOfjBOclAACKBOePAACcAAHKAAEGAAAgBOjbAADiBOlXAAAqBO7NBOyjBOpTAAC2BOxRBOslAACKBOuPAAAEBOwpAABuAABOAAAOBO0PAAAEBO4lBO3pAABgAADSBO6TAAC2AAHOBPNjBPMTBO_PAACcBPBlAACKBPLRBPGdBPFpAABuAAHKBPKfBPJhAAAcAAB0AAE-AABwAAAgBPXTBPWRBPRPAACcBPVlBPUpAABgAADSAABCAABwAAAgBQEbBQBNBPsRBPdZAAAmBPfPAAAEBPljBPilAACKBPknAADqAAFCBPnXAABcBPrlBPqnAAHyAACSAADKBPuPAAAEBP2lBPxjAACKBPzXAABcBP1nAAH0AADIBQAZBP5XAABcBP_jBP8TAAC2BP-nAAEUAACEAADKAAC6BQDXAABcAAAUBQ6TBQHNAAC2BQJPAACcBQhjBQMlAACKBQaRBQZXBQUZBQRhAAASBQTnAACSAAG2BQYnBQXpAABuAAHMAAFCAAAUBQgnBQfZBQeXAACSAAAUAAC6AACEBQ5XBQyRBQxlBQshBQnZAAASBQpdAABaBQrfAAAcAADeBQwdBQvpAABgAAD4AAFuAABCBQ4nBQ3ZBQ2lAACQAABCAAC6AADqAAAUAACgBTTbBR-NBRXRBRAZAAAmBRCPAAAEBRMjBRFnAADqBRHlAACKBRLLBRKVAAD2AAAwAAGIBROXAABcBRWnBRRlAAHyBRVLBRUVAADyAAAwAADOAACSBRZPAAAEBRvlBRcjAACKBReXAABcBRgTAAC2BRqVBRlhBRkLAAD2AAAKBRpZBRoLAAD2AAAKAAASBRuZBRtnAAH0AACqAAAwBR9LBRyTAAC2BR0XAABcBR4jBR3pAABuAABOBR8ZBR7VAAD2AADMAACUAAAKBSAXAABcBSujBSfRBSQPBSFZAAESBSHTAACcBSJnAAEUBSPhBSMdAABaBSOpAABuAABeAAAaBSSlAACKBScZBSVTAAAOBSZLBSYpAABuAABOBSbnAAEUAAGIBSenAAEUAAFKBShlAACKBStZBSsLBSrVBSmPAAEkBSoTAAB8BSqnAAEUAACEAAFQAAAKAABwBTKZBS9RBSyPAAESBS0TAAAOBS8lBS3nAAH0BS7LBS6VAAC6AACqAAGuAABCBTJVBTILBTBPAAEkBTDTAAB8BTHlBTGnAAH0AADqAABCAAAKAAFQBTSRBTRnBTOPAAFmBTQlAAH0AABCAACSAABwBVTTBTWNAAC2BUEXBTZPAACcBTtjBToVBTdLAAFgBTflAACKBTjZBTinAACSAAGIBTnRBTmpAABuAAHCAAAKBTsZBTrnAACSAAF8AAAwBT3LBTwVAAFgBT2ZBT1nBT0lAACQAABCAAF8AAAwBUDnBT8ZBT7lAACQAABCBUCpBUBVBUAlAABgAABCAAAwAAHEAAGuBUsjBUhRBUIPAACcBUKlAACKBUcLBURhBUOZAAASBUQpAABuAAHKBUXVBUWdBUVpAABuAAHKAAB0BUbnBUapAABuAAHKAAF8BUgVBUfpAABuAAHKAAAUBUrVBUkPAACcBUmlAACKBUqnBUppAABuAAHKAACEAAFQBVIRBUvPAACcBVBLBU8ZBUzhAAASBU7lBU2VAAC6BU6nBU5pAABgAAEGAACqAABCBVAlBU_pAABgAADSAABCBVHVBVGlBVFpAABgAAEGAABCAAAUBVSVBVLPAACcBVRlBVQnBVPpAABgAAEGAADqAABCAAFQBWjRBV6ZBVrNBVYPAAAEBVklBVbpAABgBVdnAAHyBVfhAADoBVjLBViVAAC6AAF8AAEuBVqnBVnjAADqBVpXAABwAAHYAABQBV5XBVuPAACWBV0jBVxlAACKBVznAACSAABQBV4nBV3lAACQAABCAACCAAAgBWiLBWPNBWEjBV_lAACKBWBPAAAEBWDnAADqAABQBWIXBWHVAAAUAAAwBWKPAAAEBWOlBWNnAAHyAACSAAHOBWhXBWgVBWZjBWUlAACKBWWPAAF2BWYnAADIAABQBWbPAAF2BWflBWenAAC0AACCAABCAAAwAAAgAACOBXLVBXKZBXJnBW0XBWzLBWqPAAF2BWsjAACSBWuhAADUBWwlAACQBWyNAAAUAABCAAAKBXINBW3PAAAEBW7jBW6LAAEiAAAKBXHlBXCdBW_hAABaBXBfAAFOAAAcBXGLBXFhAAFAAAHgAAAKAAHYAAAgAADWAAAOAADaBeGBBb7RBZqZBXhLBXSbAAAkBXUPAAAGBXWpAAA4BXYTAABYBXglBXbnAACsBXfXBXejAACwAABUAAF-AABOBYJbBXkPAAESBXmVAAAoBX4NBXpTAAAOBXxjBXsXAABwBXulAAEQBXwpAAEOAABOBXzXAABwBX3lBX2nAAH0AABUAADKBX6TAAAOBYClBX_jBX-XAAEIAAAUBYBnAAH0AABUBYIjBYHXBYGpAADSAABOAAAUAABCBYtVBYMPAAE2BYeXBYPNAABwBYXlBYSpAABgBYUjAACmBYWTAAAuAAEqBYZTAAAuBYdnBYcjAACSAABCAABQBYgTAAAuBYmlBYjpAABgBYlnAACiAAF-BYsNBYrjBYqnAADqAABQAAHYAAAgBZLNBYwXAABwBY8jBY7TBY0PAACcBY2pAAEOBY4hAAASBY6nAADqAAF-AACgBZAPBY_TAACcAACgBZKTBZDhAAASBZJlBZInBZHpAABgAAEGAABUAADKAACgBZPPBZOTAACcAACgBZpXBZejBZdTBZUhAAASBZWnAACSBZclBZbdBZafAADQAAG4AAFuAAG2AACgBZoTBZnlBZihAAASBZmdBZlpAABgAAD4AAFuAABCAACgAAAUBaiLBaJnBZ8bBZvPAAAGBZxTAABYBZ3NBZ0jAADqBZ2XAAA0AACMBZ5lAACsBZ7pAABEAABOBaIXBaDjBaANAADqBaCTAABYAACuBaFPAAAGBaHpAABEAABGAACMBahXBaWbBaNfAAAyBaPNAAA0BaVjBaSlAAEIBaUPAAAGAAHuAABUBaYTAABYBagNBabPAAAGBaflBaejAABMAABUAABQAACuAACMBb6XBbBbBa0NBanPAABsBaxjBaqTAAAgBaslAAEIBauVAADiBawnAADqAAFCBaznAAHQAABUBa-PBa3nAAFmBa9jBa6lAAEIBa8VAADiAAGoAABUBbAVAADiAAGoBbjVBbUNBbNjBbGTAAFiBbIlAACmBbKnAADqBbMPAAEsAABQBbPPAAEsBbTpBbSnAAH2AABUAABGBbiTBbXPAACcBbdjBbalAACmBbcnAAHwAAHuBbhlBbgpAABgAABGAABCAACuBb5TBbmPAACcBb4NBbtjBbqlAAGEBbsnAADqAAFCBb3lBb0dBbxhAABaBbzpAABgAABGBb2pAABgAABGAAGKAAGoAAB8AACMBeFNBcuTBb_LAABYBcbXBcCPAACcBcEVAAFiBcaZBcNjBcIbAAAgBcKpAABeBcMnAACSAADyBcPbAAAgBcZnBcShAAAaBcYdBcXlBcWfAAFOAAFsAACIAAFuAABUAAC6BctVBcsZBcfbAAAoBcllBcipAABgBckjAAGEAAEGBcnPAACcBcrjBcqpAAEqAAGOAACIAACMAADCBdYbBcxVAADiBdFLBc0PAAAGBc6jBc3lAABMBc5nAAEeAACEBdElBc_hBc-nAAH0AABUBdDZBdCnAAH0AABUAAASAACIBdXZBdWXBdPjBdKlAAEIBdMPAABsBdOpAADSAABOBdRPAABsBdVlBdUnAAH0AABUAACIAADCAAC6BeEZBeDnBdsVBddlAACiBdnPBdgjAAE4BdiXAAEsBdkhAACkBdmpAAEyAAEGBdrjBdqpAAEyAABOAACIBeCLBd1jBdwPAAAGBdylAABMBd0pAAE0AABOBd3PAAAGBeBlBd-dBd7hAABaBd9fAAFOAAAcBeApAABgAAGqAACIAACgAADWAAAOAAAMBgcbBfpRBe4ZBeLPAAESBehNBeOTAAAOBeWjBeRXAABwBeTlAAEQBeVpAAEOAABOBeYXAABwBegVBebLAAC6BeflBeenAAH0AABUAADwAAAqBe3LBekTAAAOBeulBennAAH0BetjBeqXAAEIBesVAAC6AAAqAABUBe2jBexVAAC6Be1XBe0pAADSAABOAAAqAABCAAACBfoXBfJNBe8PAABsBfGjBe_nAADqBfBlAAEIBfFLBfEVAAAUAAAwAAGIBfInAAHQAABUBfZPBfMnAAFmBfYjBfPlAAEIBfRfAAFoBfXdBfUTAACcBfWhAABaAAAeAAFOAABUBfnLBfijBfhVBfelAAEIBfgnAADIAAHuAAAwBfmnBfllAAH0AABCAABUAAACAACMBgbNBgGXBf7jBfulAAEIBfwTAAAgBfyPAABsBf2ZBf1nAACSAACEBf6LBf5pAAEGAABOAAAKBf9PAABsBgFLBgATAAAgBgElBgDnAAH0AABUAACIAAAKBgaZBgZLBgYVBgLPAAEkBgNTAAB8BgTlBgQjAAEgBgSnAAH0AABUBgXjBgWnAAEiAACEAACIAAAqAAAKAACMAAAMBi6VBhlLBhCXBglZBgiRAAC6BgkNAAAUAAAMBg9TBgyjBgplAAHeBgrNAAAUBgtPAACcBgxRBgwnAADIAAHuAAAMBg0PAACcBg2NAAAUBg8RBg7lBg6pAABgAABGAABCAAAMBhBRBhANAAAUAACuAAAOBhkZBhFRAAC6BhjNBhWPBhJTAACcBhVnBhMlAAFCBhOjAAEiBhQhAAGgBhUfBhTdAADeAAEMAAAcAADWBhelBhdnBhajAAEiBhcpAABgAAEGAAF-BhinBhhjAAEiAACIAACEAAAMAACMBiTTBiSRBhpPAACcBiRNBh8jBhzXBhuZAABwBhwlAAGEBhynAADqAAGIBh7fBh2pAAD6Bh4hAAAcBh6nAADqAAF-AAGSBiEXBh_ZAABwBiDlBiCpAABgAABGAADwBiQZBiHhAAASBiPlBiOnBiNdBiMfAAFOAAGSAAF0AABUAADwAACMAAACAAAKBi5RBi4NBi3ZBi2nBilPBiajAADqBiclAACEBieXAABwBikfBihdAAA8BijhAAGiAAEMAADsBinjAADqBi1lBisdBirfAAFOAADsBiuXAABwBi0fBizhBiypAABgAAEGAAF0AADsAADwAAEuAACOAAACAAAKBjoLBjnXBjmZBjTRBjANAABwBjEPBjDTAACcAAC4BjSnBjHjAACSBjRTBjQfBjLhAAASBjPlBjOpAABgAAD-AABCAADkAAC4AAF8BjlNBjkTBjdjBjYpAABeBjaPAACcBjcnAACSAAF8BjfPAACcBjjnBjipAABeAAD-AABUAADaAAAMAAAwAAAqBjyRBjxTBjwNBjvZBjuXAABwAAAqAAAwAAACAACgAAAKB1JZBtGRBmpbBksNBj5DAAAmBj7TAAAOBkRnBkELBj_BAAAkBkBXAABwBkDVAAC6AAAqBkGXAABwBkMPBkJjAADqBkLlAACEAACKBkQBBkPVAAAoAAF2AAAGBkfPBkejBkVXAABwBkbBBkYVAAAoBkalAABCAABSBkdlAABCAABSAABUBknBBkmpBkjLAAAkBkljAAEOAABUAAEcBkrjBkqpAAEOAAEcAABUBlgLBkvBAAAkBkxTAAAOBlPPBk0VAAC6BlCjBk7XBk4lAACUBk6nAACSAABSBlBDBk-lAAF6BlAnAAEUAABSAAAqBlKlBlFnAACEBlJDBlIXAABcAACqAABUBlODBlNXAABcAACmAACKBlZnBlYDBlTjAAEUBlVVAAC6BlXXAABcAAEsAAAEBlfjBleDBldpAABuAAEcAAAEAAGkBmYPBljTAAAOBl_jBlwXBlnDAABcBlplAACUBlvBBlsVAAAoBlunAACSAABSAAACBl-VBlzBAAAoBl9DBl2lAAF6Bl6dBl5nAAEUAABSBl8nAAEUAABSAAACAAAUBmTBBmCVAAAoBmGlBmFpAAF4AAEqBmMdBmLDBmKXAABcAAAUAACKBmSnBmRDBmQXAABcAAAUAACKAABSBmXlBmWnAACEAAGuAABMBmoBBmbVAAAoBmdTAAAOBmjjBmiDBmhXAABcAAAUAAAEBmnDBmmXAABcAAAUAAAEAAAGBpZTBnSNBmtXAABwBmvDAAC2BmzjBmynAADqAAF-BnDBBm2hAAASBnCnBnBpBm6LAAA4BnAlBm9PAABOBm_VAAAuAAF2AACKAAEGAABUBnRVBnGhAAASBnQdBnPnBnOlBnLPAACEBnNLAAC6AAAGAACKAABUAAGQAAAqBoKBBnVLAABYBnXVAAAuBntPBnahAAASBnilBndpAABOBnhjBngXAACUAAAUAAD4BnojBnnnBnmXAACSAAAUAABSBnsdBnrfAAA8AAGyAAGwBoJDBn8jBnxhAAASBn7dBn6XBn1nAACSBn5lBn4fAADQAAG0AABSAAAUAAFuBoIlBn_hAAASBoHdBoGXBoFfBoEnAAFOAAGkAAG0AAAUAAFuAABCAAAEBpEPBoNhAAASBojlBogVBoRLAAC6BoXXBoUjAACUBoWnAACEAAGuBofDBoapAABOBoedBodfAAA8AAHGAAHIAAACBoinAACEAAF8BpDnBo4jBonXAACSBoxLBoqVAAC6BowDBovdBoufAAA8AADkAADmAAAqBo3DBo2dBo1fAAA8AAHGAAHIAAACBpCLBo7VAAC6BpBXBpAdBo_fAAA8AADkAADmAACmAABMAABSBpYLBpHVAAC6BpXXBpWnBpLjAACSBpVDBpOhAAASBpUdBpTfBpSlAAFOAABCAADkAADmAAAEAAF8AAEsAAAGBr3PBquNBqXnBpejAADqBp2LBpnBBpipAAA4BpkhAABKBpmXAABwAAEGBppVAAC6BprXAABwBp1DBpydBpvhAAB2BpxlAACEAACmBp0lAACEAACmAAAqBp4XAABwBqEdBp7lAACEBqDDBqCVBp_hAAB2BqBpAAE8AAEGAACgAACKBqMBBqJDBqIVAAAsAACgBqLlAACEAACKBqWfBqVVBqUhBqRDAADoBqTlAACEAACKAACAAACgAAB-BqrDBqmBBqbLAAACBqdhAADoBqfpAAE8BqldBqiXAABwBqkVAAAsAACgAAGsBqqLBqpVAAC6AAF8AAEuBqtXAABwAAF-BraLBrJnBq6BBqzpAAA4Bq1hAABKBq5jBq4XAACSAAAgAAEqBq8VAAC6BrIXBq_jAACSBrHDBrEdBrDfAAA8AADkBrGhAADUAADmAAC4AAAgBrTDBrQBBrNpAAA4BrPXAABqAAAgBrSVAAC6AAF8BrZjBrYXBrXlAACUAABSAAAgAABUBrsBBrrXBrijBrflAACUBrhnAACSAABSBrqVBrlDAAAqBrpnBrolAACEAACKAABUAACgAAAgBr2nBr1fBr0XBrxjAACSBrzlAACEAABMAAAgAADsAAEuBtFnBskNBsTLBr8jAADqBsEBBr_pAAA4BsBhAABKBsDXAABwAAEGBsGXAABwBsSfBsRlBsKdAAFOBsQhBsNDAADoBsPVAAC6AAAqAAHgAAHYAACeBsjfBsWjAADqBsYXAABwBsiVBshlBsgBBsdhAACkBsfdAAFOAAHgAAAGAAHYAACgAACeBs2LBs1XBs0DBspBAABqBsrjAACSBszfBsylBsvdAAFOBsxhAADUAAHgAABCAACeAAAEAAAgBtEfBtDXBs6jAACSBtClBtBBBtAVBs_DAAAqAAAEAACgAAAGAABCAAAgAACeAADYB1IPByNNBuqTBtzXBtMbAAAgBteLBtPVAAAUBtRBAABYBtXjBtUpAABeBtWnAACSAAF8BtZDAAC2BtdnBtclAAFKAACKAABUBtkjBthlAABCBtjnAACSAABSBtyBBtnVAAFiBtxnBtqhAAAaBtwfBttlAAFKBtvDAAC2AACKAAFsAADyAAAKBt1DAAC2BuXVBuALBt5bAAB8Bt_nBt8jAAEiBt-lAAFCAACKAAF-BuWBBuDbAAAoBuPjBuGhAACkBuOdBuJpAAEqBuNnBuMfAAE6AAGSAAF-AAGQBuVnBuShAACkBuUpAAEyAAEGAABUAAAKBulnBuejBudBBucLAABYAADCAAAqBuklBujBBuiLAABYAADCAAAqAACKBupLBuoBAABYAAAqAADCBw6LBvTVBu8DBuvbAAD2BuxhAAFABu7nBu0jAAEiBu2XAAAUBu6dBu5fAADeAAAcAADcAADWBvCnBu_jAAEiBvBlAAFCAACKBvSbBvNdBvGBAAAoBvMjBvJXAAAUBvLlAABCAABSAABUBvRjBvQlAABCAABSAABUAADWBwDBBvWDAAACBvunBvhjBvaXAACSBvchAAFIBvgdBvffAAE6AAAcAADcBvpdBvolBvlhAACYBvnfAAFOAAAcAACKBvthBvslAAFGAACKAADcBv6dBv5jBv0XBvzbAAA0AADWBv4bBv3lAABCAABSAADWAABUBwChBwBjBwAbBv_lAABCAABSAADWAABUAADcBw5bBwkXBwVjBwOdBwJlAABCBwLDAABcBwNnAACSAABSBwQnAACSBwUhBwTlAABCAABSAADcBwXDAABcBwddBwclBwbnAAFKAABUAACKBwjlBwihBwhnAAFKAABUAADcAACKBwyjBwxDBwonAAEUBwsdBwrlAABCAABSBwwhBwvlAABCAABSAADcAAAqBw4DBw3nBw2lAAFMAACmAACqAAAqAADaByMBBxVVBw-bAAAoBxUnBxJjBxCXAACSBxEhAACkBxIdBxHfAAE6AAAcAADcBxLhAACkBxTdBxQXBxPfAAE-AAAcBxSpAAEyAAEGAADcAADWByLbBx2XBxnjBxgdBxblAABCBxdDAABcBxfnAACSAABSBxinAACSBxmhBxllAABCAABSAADcBxpDAABcBxvdBxulBxtnAAFKAABUAACKBx1lBx0hBxznAAFKAABUAADcAACKByEjByDDBx6nAAEUBx-dBx9lAABCAABSByChByBlAABCAABSAADcAADCByKDByJnByIlAAFMAAC-AADIAADCAACgAAAKB1HDBzujBytXBySbAABcByiBByVVAAAqByfLByYTAABYByahAADUByedBydfAABoAAAcAADcByhnAACSAADyBysLBypVBymTAAFgByonAACSAADWByrnAACSAAF8AAAKBzRbBy-VByxBAAAoBy9LBy0lAAFWBy2TAAB8By6dBy5nAAEUAABSBy8nAAEUAABSAAAKBzQBBzPLBzCTAABYBzIdBzFlAADwBzHnAAEUAABSBzKnAAEUBzOhBzNlAADwAABSAADcAAAUAAFQBzbBBzaTBzVLAABYBzZVBzYnAAFaAAHQAAAUAAAgBztLBzsTBzrVBzglAAFYBzkdBzjfAADeAAEKBzqnBzpfBzohAAGaAAHSAAEKAABSAAFQAAAgAAAKB0kBBz9VBzybAAAoBz0XAAAqBz8TBz3hAACkBz7nBz6pAAEyAAEGAADqAAAgB0RLB0ATAABYB0QnB0HhB0EXAADUB0GlAAFGAAFUB0PdB0OfB0LXAABoB0NpAAFEAAEqAAAcAADcAADqB0VbB0UXAABcAAAUB0jXB0inB0hfB0gTB0flB0cdAAFOB0epAABOAAD4AAFUAACgAAFsAADqAAAUB1GLB01VB0wTB0pbAAB8B0rXAAFgB0vlB0unAAFCAADqAAFUB00nB0zlAAFCAAFUAADqB1FXB04bAABcB1EnB1DTB1CfB09hAADUB1BlB1AdAAFOAADmAAFUAADkAADaAADqAAFQAAAKAAAMAAAIB-JPB64DB4NBB2MLB1PNAAACB1_RB1gnB1bbB1UjAAEUB1WXAABcB1YTAABYB1apAABEAABeB1dpAABEB1flAACEAABWB1yXB1jbAABcB1rdB1mTAABYB1qjB1plAADwAABSAACCB1xlB1uTAABYB1wjAADwAACCAABSB1-jB11TAABYB15dB14pAABuAABeB19hB18fAAA2AAFSAAAaAACSB2BTAABYB2LXB2GjB2FbAABcAAAOB2KhB2JbAABcAAAOAAASAABwB3ETB2PNAAC2B2fjB2SlAAFYB2enB2VbAAEUB2ZRB2YpAABuAABWB2dXB2cVAAAqAAC6AABwAABSB2_RB26XB2xnB2kbAABcB2mlAACEB2oVAAAqB2sdB2rfAAA8AAGyB2wfB2vhAAAcAABAAAFSB21dB20VAAAqAAEiB25lB24VAAAqAAEiAABSB2-lB29nAACEAACSAACyB3DXB3CVAAAqAAC6AABwB3ybB3HXAABcB3hjB3cNB3VRB3MnAADqB3SdB3PfAAA8B3RlAABCAABSB3UfAAEEAAFSB3bhB3YlAABCB3aVAADiAAC6AAASB3ghB3fVAADiAAAUAAAaB3rNB3oRB3nlB3mnAACEAACSAACyB3qVAADiAAC6B3xRB3wpB3vVAADiAAAUAABeAABwB4MRB4LVB32XAAAqB4EjB4DNB3-dB37lAABCB39nAADqAABSB4AlAABCB4CnAADqAABSAAAgB4KpB4JnB4IlAACEAACyAACSAADSAAB8AAAOB5jlB4kTB4RjAAFYB4TNAAC2B4dRB4WnAACEB4cVB4bLB4aXAAFgAACSAAGuAAAwB4jXB4iLB4hVAAFgAAAwAAAKAABwB5IbB45NB4uRB4pnAACEB4rXAABcB4tjAABCAACSB44hB4xjAABCB4zXAABcB43VB42LAAD2AAAKAAAwAAASB47XAABcB5HRB4-nAACEB5GjB5FhB5CdAAECB5EpAABuAABeAAAaAACSAABwB5iRB5hLB5gVB5RjB5ONAABCB5QXAADKAAAgB5XXB5UnAACEB5WNAAAUAACCB5fNB5cdB5bnAACEAACSB5enAACEAACSAAAgAAAwAACOAAAOB63VB6ULB5xXB5obAABcB5qTAAFgB5wRB5vnB5upAADuAABWAABSAAAOB6TjB6CNB51bAAD2B59dB54TAAC2B58RB57nAADqAABSAAAOB6BnB6ApAABuAABWAABSB6SRB6HbB6GnAADyAABSB6RTB6MdB6LpAABuAABWB6QhB6PfAAAcAAFSAABAAAAgAABwAACyB62RB6tjB6abB6ZnAAEUAABSB6sTB6jdB6eNAAC2B6gfAAA8B6ipAABuAABWB6rnB6mNAAC2B6qfB6phAAAcAABAAAFSAABSAACOB61NB60XB6xbAABcB6zTAAC2AACOAACyAABMAAAKAAAwB-IXB87NB72jB7RbB6-lAABCB7QnB7BRAADqB7DTAAAgB7JLB7GBAAA0B7IVAAAUAAAwB7PhB7OBB7NVAADiAAC6AAAKAAASAABSB7nTB7UlAABCB7eBB7dnB7YLAABYB7aRAADqB7cVAAFiAAC6AABSB7mVB7lnB7iRAADqB7kLAAAUAAAKAABSAAAwB71RB7uLB7rnAADqB7tlAABCAABSB70BB7xnAADqB7zlAABCAABSAACOAAAOB8kBB8JTB76bAAAgB8IlB79LAABYB8FdB8EnB8BRAACEB8DVAAFiAAC6AABUB8HpAABOAABGAACKB8ZRB8YnB8RLB8ObAAA0B8QpAABEAABGB8TbAAHQB8XVB8WlAACEAACKAAB8AABUB8jhB8ibB8dLAAA0B8hpB8glAAHKAACKAABGAAAOAAASB86nB8xbB8oRAAHQB8qTAAAgB8whB8vpB8ulAAHKAACKAABGAAASB85VB80LAAAUB84RB83lAACEAACKAAAKAAAwAABUB-HRB9eLB9NnB9EBB9BlAACEB9DpAABEAABWB9MVB9HbAADyB9JlAACEB9LjAADIAACKAAAwB9dlB9cjB9VbB9SBAAGYB9UVAADKAAAwB9bTB9YBAABYB9aVAADKAAAwAACuAABUAABSB96TB9xlB9inAACEB9wjB9lbAAHYB9vVB9qdB9pBAAHoAAACB9uhB9tBAAHoAAACAABAAAGoAABUB95jB94VB93nB92BAAHwAAACAABSAAGoAACKB-GbB-BjB-AVB9_BAADiAAACAAGoB-FBB-EVAADiAAGoAAACAACuAAAMAACMB_FTB_ERB-nNB-YLB-PBAABYB-XVB-SbAACgB-UXAAAUB-WDAAC2AACMAAAwB-mVB-bDAAC2B-lXB-ijB-fnAADqB-hBAAFiAAAGB-kBAAFiAAAGAACMAAGMB-7LB-6XB-znB-sBAABYB-yVB-vbAACgB-xDAAFgAAAEAAAwB-5DB-2BAABYB-4VAAFgAAAwAAAEAAGmB_DVB_CDB_BXB_ABAAAqAAAGAAGmAAAEAAGMAAAICAHbCAGRB_rXB_UnB_PLB_MNAAHQB_ODAABcAAAEB_RNAAHQB_TDAABcAAAEB_qhB_plB_YDAABcB_oNB_hLB_cfAAEKB_gjB_fpAAEGAAEYAABUB_njB_kfAAEKB_mdAAEMAAFSAABUAAAEAABSAAEACAFNCAEDB__LB_2nB_xBAAACB_zjAADqB_1VAADyAAAwB_4fAAEEB_-hB_9pB_8jAABuAACSAAEYAAEACADVCACBAADiAAAGAAGMAACMAAGmAAAIAAA-CRybCJDTCEuZCANRAAAOCCnPCBYNCARXAAAgCAzLCAUVAAB8CAgjCAXlAABCCAZnAACCCAfFCAcBAAAGCAeDAAAEAAAqAABSCAmFCAjDAAAECAlBAAAGAAAqCAslCApnAABQCArpAABOAAC8CAynCAxDCAwBAAACAACmAACKAABSCBHnCA2lAABQCA4jAACCCBAFCA7DAAAECA_BCA-VAADAAADCAAAKCBGDCBFBCBEVAAC4AAC-AAAKAACKCBXBCBOFCBLDAAAECBNVAADAAADCCBWlCBRjAABCCBVDCBUVAAC4AADIAABUAABSAAAKCCALCBbVAAB8CBzjCBmXCBflAAHOCBjFCBiDAAFeAAAMCBlnAACSAABSCByBCBpFAAAGCBtlCBsDAADwAAAMCBxnCBwDAAHsAAAMAABSAAFQCB_nCB2lAABQCB-FCB9DCB6XAAFeCB8BAAAGAAFQAAAMAAFUAADqCCmBCCZjCCMXCCFlAAHOCCJFCCIDAAFeAAAMCCLnAACSAABSCCYVCCPFAADACCTnCCSDAAFaAAAMCCXlCCWpAABOAAC8AABSAAAUCClDCCgFCCdXAAFeCCfVAADAAAAUCCklCCjnAABQAADqAAFUAAAMAAAKCDnNCDILCCrVAAB8CCtXAAAgCDHFCC4jCC1lCCyBAABMCC0DAACKAAAqCC3nAACCAACECDADCC7BAAACCC_nCC-lAADGAADMAACqCDGlCDFnCDEBAACGAAAqAABUAACIAAAICDmBCDLXAAAgCDlFCDWjCDTlCDQVAAEmCDSDAACKAADCCDVnAACCAACECDeDCDZVAAC4CDdlCDcnAADGAADIAADKCDklCDjnCDiVAACiAADCAABUAACIAAAIAAAKCEPLCEOFCD7jCDsVAAB8CD6DCDzXCDwpAADSCDylAACKAAByCD5BCD2lAACKCD4nAAHsAACEAAFQAAAMCENDCD-VAAB8CEMnCELlCEGdCEDBAACGCEFXAACQAAFQCEIBAACGCEKXAACQAAFQAABCAADqAAAMAAAICEtBCEsDCEhjCEgFCEZXCEWlAACKCEYpAADSAAByCEfVCEclAACKCEenAAFaAACEAAAUAAAICErFCEqlCEpnCEmVAACiCEoXAACQAAAUAADqAABCAAAIAAAMAAAKCGaRCExnAADWCGZhCFujCFhlCFKXCE3NAAAgCE5PAAHYCFHVCE8LAACgCFCBCE_DAAAqCFBFAACmAAAECFGDCFFFAACKAAAGAAACCFJpAAEGAAC8CFONCFNpAAEqAAC8CFcPCFXVCFSLAACgCFWDCFVpAABOAAC8AACMCFbDCFapAABOAAC8AACMCFgFCFfDAACKAACMAAGmCFtpCFkNAAEqCFqPCFndAAHgCFpfAAAcAAFOCFsXAAEGAAFKAAC8CGYXCFxNAAAgCGXDCGMLCF_FCF2dAAGQCF4VAACgCF-BCF7fAAAcCF9PAAAGAAE6AAAwCGBVAACgCGLlCGKPCGJBCGGdAAF0CGIfAAAcAAFSAAAwAAGkAABSCGWBCGTPCGQdAAHgCGSVAAAqAAEiCGVVAAAqAAEiAAGuAABUAACSAAAQCHwNCG9PCGeXAAAgCG8DCGtBCGiFAAAECGojCGllAABCCGnpAAEqAABWCGslCGrnAABQAACSAACyCGvFAAAECG3lCG2hCGzjAABCCG1nAABQAACSAAAQCG7pCG6jAAEqAACyAABWAACMCHXLCHWFCHNjCHMhCHJlCHEdAAEoCHGBAABMCHIVAACgAAAwCHLpAAEqAAByAAAQCHPXAAAgCHVDCHSBAAACCHUVAACgAAAwAACMAAAICHvBCHuFCHnjCHmhCHjlCHedAAEoCHgDAACKCHiXAAAgAACMCHlpAAEqAAByAAAQCHrDCHqVAAC4AAC6CHtXAAAgAACMAAAIAAAKCJCDCIjPCIeBCIPjCH6lCH3LAADwCH5XAAHYAABwCIGFCH9LAAAGCIFhCIEVCIBdAADmCIDXAAAqAABwAAC6AAAQCIOhCINpCIKVAAD-CIMXAAEGAABwAABWAAAQCIdnCISlAABQCIcFCIVLAAAGCIbXCIahCIZVAAAqAAC6AAAQAABwAAFUAADqCIiLCIhVAACgAAAwAAAKCJBFCI8BCItjCIolAACKCIspCIrXAAEGAABwAAByCI7XCI6hCIxdAAGQCI5nCI4lCI1LAACGCI3VAAAqAAC6AABCAADqAAAQAABwCJALCI_VAACgAAAwAAAKAAAIAAAMCRxRCN8ZCLdNCKOPCJJXAABwCJnVCJMLAAC6CJQFCJPBAAE2AABYCJanCJTjAADqCJVlAACECJZDCJYBAAAsAABYAACKCJidCJhpCJejAAEOCJglAAF4AABSAAC8CJmlCJlpAAF4AAC8AABSCJzjCJqlAABCCJsnAADqCJyFCJvDAAAECJxpAAEOAAC8AABSCKDDCJ2FAAAECJ8lCJ5nAACECJ7pAAF4AAC8CKCnCKBLCKABAAACAACmAAHeAABSCKNnCKGlAACECKMFCKLLCKKBAAAGAAAqAAFgAACKAABUCLcFCKRXAABwCKvjCKgLCKVVAAC6CKbDCKYpAAEOCKalAACKAABOCKdpAAEOCKfnAADqAAC8CKuBCKpDCKkVAAAsCKmpAAEOCKolAACKAABOCKrpAAEOCKtnAADqAAC8AABYCLJDCLABCKzVAAAsCK1LAAACCK_lCK8dCK5nAAHyCK7pAAHcAAC8CK-pAAHcAAHWAADKCLILCLDVAAC6CLHlCLGnAAHyAACqAAHoAABYCLTLCLMVAAC6CLSBCLRlCLQnAACsAABUAAFYAAAqCLbBCLalCLZVCLYnAACiAABUAAFgAAFYAABYAACcCM1PCMcjCLxXCLilAACUCLwDCLrLCLmBAABqCLoFAACWCLqnAACSAABSCLtFAACWCLvpAADSAABgAAC2CL_LCL0VAAC6CL-BCL9DCL4lAADwCL6FAAAGCL8nAAGGAABSAAC2AAFiCMbBCMaVCMDFAAE2CMPdCMKlCMHnAACECMJpAAF4AAC8CMODCMNnAAFaAABSAAC2CMTnCMSDAAFaAAC2CMZhCMYlCMXpAAF4AAC8AABSAABaAAAUAABYCM0nCMflAACECMzFCMqLCMjVAAC6CMpDCMmXAACWCMoBAAAGAAFiAAC2CMyDCMtXAACWCMxVCMwBAAE2AABYAAAUAAC2AAGEAAG6CN7FCNijCNhDCNOXCNBBCM8LAABqCM-pAADSCNAlAACKAABOCNHdCNElAACKCNGpAADSAABOCNNLCNKnAACSCNMpAADSAAC8AABYCNYLCNRVAAC6CNXBCNUlAACKCNWpAAHqAABOAAFiCNgBCNfVCNclAACKCNepAAD-AABOAAAUAABYAAC2CN6DCNvLCNunCNtlCNoVAAC6CNqXAACQCNsBAACsAAFiAABCAAG6CN5BCN4lCN3nCN0VAACiCN2XAACQAAAUAAG6AABCAABYAAC2AACcCQCNCPdFCOoLCOTDCOCBAAACCOSVCOFXAAAUCOHnAADyCORjCOKfAAFsCOQhCONPAAAECOPpAAD4AAC8AAAQAACSAAAwCOnXCOkjCOXVAAAUCOjBCOaPAAAGCOcnAADqCOefAAEKCOihCOhdAAHIAAHkAAAQAAAwCOmnAAHQAABUAACMCPcVCO5DCO4BCOtXAAAqCOvnAAHaCO3jCOyfAAG8CO2hCO1pAAD-AAC8AAAQAACSAABYCPbXCPQjCPHPCO-lAABCCPAnAADqCPCfAAEKCPGhCPFBAAEsAABYAAAQCPJnAADqCPPBCPOhCPNpAAEGAAC8AAAQAABYCPUPCPTnAAHQAABUCPapCPZhCPYnAAHQAABUAAAQAABGAACMAAFqCQBPCPqXCPhnAAHQCPphCPolCPljAABCCPnpAAHKAAC8AABSAAAQCPyjCPxhCPulAABCCPwnAADqAABSAAAQCQADCP5VCP4nCP3lAACEAACyAACSCP_lCP-hCP9nAACEAACSAAAQAACyAACMAACcCRwXCRLPCQkLCQbjCQQVCQJnAADICQLlAADKCQPFCQODAAF2AAC2AABSCQaBCQZDCQUFAAAGCQWlAADwCQYnAAFyAABSAAC2AAAwCQjDCQinCQfVAADyCQhBAAFyAAAwAAG6AAC2CQ8jCQ7hCQwlCQvDCQqdAAEMCQuBCQtVAAAqAAFqAABYAAC2CQypAAEGCQ6FCQ5BCQ4DCQ3VAAAqAAFqAAC2AABYAABWAAAQCRKBCRJDCRIhCRHnCRClAACECRGFCRFVAAAqAAFqAAGEAAG6AAAQAAC2AABYCRvFCRuDCRpLCRijCRZBCRSnAAFyCRYhCRVdAAGQCRXfAAFwAAHkAAAQCRhVCRcnAADICRghCRfpAAEGAAC8AAAQAAAwCRonCRlBAAFyCRnVAADyAAAwAAG6CRtBCRsVAAAqAAFqAABYAAC2AACcAAD0AADgCYCZCYBnCVORCTlXCR4NAABwCSuPCR7lAACECSZDCSMBCR_LAABqCSBFAACWCSDjAACSCSLTCSGhAAASCSKfCSJdAAA8AABaAAAiAAGECSYfCSPFAACWCSRjAACSCSXTCSUhAAASCSWdAAA8AABaAAGEAACaCSbjAACSCStTCSehAAASCSsFCSnVCSmfCSjLAAC6CSlBAAE2AAACAAAiCSrLCSqBAAAGAADiAAD2AACKAAC2CTaTCTDLCSyjAACSCS0hAAASCS8DCS3BAABqCS7fCS6VAAC6AADiAAAiCTCdCTBfCTAlAAFOAABCAAAiAAB2CTZfCTGjAACSCTSDCTJhAAASCTRlCTMdAAFOCTQBCTPVAAAqAAFuAAGWAABCCTUhAAASCTYdCTXlAAFOAABCAAB2AACaCTkfCTdjAACSCTjDCTilCThFAACQAACcAABCAAC2AACaCULNCTojAADqCUKDCT9FCTslAAHyCTuPAAAECT8TCTxhAAASCT7fCT4LCT1BAAACCT3VAAC6AADiCT6dAAHiAAEMAAAiAAHYCUJlCUAPAACECUIfCUHTCUEhAAASCUGdAAFOAABaAACcAACaAAEIAABcCVNTCUoPCUnfCUQlAACECUShAAASCUcLCUVdAAA8CUbFCUYBAAAGCUaVAAC6AADiAABaCUmDCUlBCUkVCUhFAAE2CUjjAAFaAAEIAAAUAAA0AABcAACaCU-LCUrhAAASCU9DCU8FCUzBCUwjAAGGCUylAACsAABCCU7fCU4lCU3VAAC6AADiCU6VAAC6AADiAAAiAABsAABcCVMBCVLDCVChAAASCVKVCVJFCVGlAACiCVIjAAFaAABCAABsAAAUAABcAAA0AAAgCYAfCWrXCWqTCVTjAACSCV5lCVuPCVXNAAFKCVtDCVkLCVbVAAFCCVddAAFOCVjBCVgFAAAGCVihAABiAABaAADiCVsVCVnFAACQCVpdAAFOCVrBAAAqAAAKAAGeAAAMCVyDCVxFAACQAAAICV4NCV1hAAAaCV3dAAFOAAB6AAAMCWjDCWWPCWJFCWCLCV_BAAAGCWBVAAF2AADiCWENAAAECWIVCWHBAAAqAAAKAAGeCWVNCWQLCWNBAAACCWPVAAAUAADiCWUBCWTVAAAqAAGeAAAKAAFUCWiNCWdLCWaBAAACCWcVAAAUAADiCWhBCWgpAABeAAByAAAKAABCCWpNCWoPCWnpAABeAABuAACIAAAMAADgCX_NCXWjCXFVCW4PCWxLAAEiCWzlAABCCW3BCW2DAAFaAABcAAAKCXEFCW_lCW8BAACiCW-LAAEiAAAKCXDTCXCpAAEqAAByAADgAAAICXVLCXUBCXNPCXKlAABCCXMDAAACAABcCXTFCXQlAABMCXSDAAACAABcAAAIAADiAAGeCX4lCXtVCXgPCXbLAAFCCXfTCXepAABOAAEGAADgCXsFCXjBAACiCXldAAFOCXrLCXqTCXphAAGaAAB6AADgAAAKAAAICX3DCX2TCXxdAAFOCX1BCX0LAAACAAGeAADiAADgAABcCX-PCX9DCX8FAAAEAAEIAABcAAGcAABmAACaAAGUAAAA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0057
