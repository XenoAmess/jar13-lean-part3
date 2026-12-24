module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1021

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1344, 1984, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [132], [130], [68], [258], [136], [257], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787289, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787817, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨297225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52374, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨5270, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨41737, ⟨[(0,6), (4,6), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27654, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300118, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3158, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨46086, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25545, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨54358, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50009, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨2662, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41126, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27033, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨53862, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4774, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨543756, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨223488, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨594435, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨659968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589989, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655526, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197936, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201104, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1692, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨52236, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248208, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426128, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327781, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨393318, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394848, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨329315, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨300128, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303206, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨4499, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨26883, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397932, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨51603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201225, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332905, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨360595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨332140, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨791142, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328550, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1331, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨853260, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨919052, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨856320, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395776, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨297363, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6252, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨2387, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨29292, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨356873, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨197894, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2405, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨24678, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨398016, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨545360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393296, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4668, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51621, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364800, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328528, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨332224, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353797, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨357029, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨199114, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨3276, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨352309, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨198149, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨201381, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨365573, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360613, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430592, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨365109, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594949, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594485, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365059, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44124, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41020, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553472, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨199765, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30730, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨50780, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296540, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨241920, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201126, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨30886, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329301, ⟨[(0,6), (2,6), (1,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200970, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨399370, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨42508, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237733, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨242693, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333989, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨330757, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨399526, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396294, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨45315, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333833, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨29894, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨29802, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨353542, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨660486, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671846, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨250214, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222560, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨199014, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨47206, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661606, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨607078, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨607584, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198044, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨606309, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨607843, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2762, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨250192, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356752, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨671824, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1706, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨250965, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53605, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25955, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨431110, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45365, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201877, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨917564, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922672, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201020, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨225728, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨655504, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨357525, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨225644, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨226409, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨44230, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29123, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨51772, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332997, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨327881, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330803, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨329046, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨52282, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361878, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396336, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨655420, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674864, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591116, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592320, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42656, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353961, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨853408, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361740, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26316, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353584, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨357433, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨362133, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361360, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨248074, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632325, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨608512, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨609285, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553990, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199369, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨545878, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791638, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674822, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨224261, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨53587, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427532, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427680, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431152, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426044, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356668, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨299600, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26933, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨50794, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630837, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨660528, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659765, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248230, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25445, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨590602, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656908, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673376, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨43628, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199269, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨297482, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221285, ⟨[(0,6), (2,6), (2,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330293, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393418, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5178, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨356618, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨332122, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330243, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨51878, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245849, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237577, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201785, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨297381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198313, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨365619, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550560, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202841, ⟨[(0,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨362147, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361382, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361226, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bn4ZAi5TANifAFblABwNAAHJAAH-AAJPAAAIAA7HAAMDAACIAAOjAAESAAQXAAD0AAkhAATRAAD4AAVBAAEiAAfLAAYVAACeAAeFAAbbAABaAAddAAACAACmAAAkAAjFAAiVAABqAADAAAAAAAyLAAnVAACeAAtFAAqdAAACAAsnAAASAAGeAAxBAAwRAAAeAADaAACWAA6FAA1VAABqAA5RAA4BAAAeAACWAAB4AAAAAA9jAAESABvnABUhABBRAADKABTDABEBAABuABGXAAD0ABMLABJVAACeABLFAAC6AAAkABObAABaABSFABRVAAA-AAAsAAAwAAAOABWXAAD0ABiLABZVAACeABhDABcFAAC6ABgBABfRAAAYAAF0AAEqAAAOABuBABtDABmbAABaABoRAAAYABsVABrFAAA-AAAwAAB4AAAOAAEqAAGeAByXAAD0AB0jAAESADShAB3RAAD4AClBAB6DAAEgACIFAB9VAAEOACHLACAJAAEWACCPAAEQACGnACFHAACoAAAOAAGeAABQACWJACLbAABaACNHAAEiACTLACQVAAA8ACSPAAAqAAEGACVPAAAqAAAwACgnACZHAACoACfLACeVACdPAAAmAAAOAABEAAAAACkdACjHAAEiAAIcAAGEAC9VACwJACpPAAAqACvHACsFAABqACuLAAA8AADgAAAuAC8DACzbAABaAC5PAC2FAAA-AC4LAAAmAADgAC7HAACIAAAuAADSADHJADAPAAAqADGHADFFADELAADsAABQAAAkAAAuADRDADKHAACIADQPADPLADOFAABmAAAkAABQAAAuAADSAEeJADVPAAAqADzHADYDAACIADmFADbbAABaADfRADeBAAAeAACWADldADiLAADsADkVAABqAABQAABsADuLADpVAAA8ADtRADsBAAAeAACWAADaADyRADxBAAAeAACWAAFkAEJRAEEFAD9DAD4VAAA-AD6BAAAYAD8LAAAAAABQAEDBAEALAABcAECVAAAkAABQAACWAEILAEHVAAA8AAEGAAAwAEdnAEUVAENbAABaAETDAEQFAAA-AESLAAA8AAAwAAEEAEcFAEXbAABaAEbLAEaDAAAAAAEEAABQAAEGAAHEAE6DAEhbAABaAE5RAEkBAAAYAEuFAEnHAACIAEtPAEqLAABmAEsVAAA-AABQAAEqAE4dAExHAACIAE3LAE2PAE1VAAAmAAEsAAEqAAEuAABKAADcAFaRAFNFAFAHAE_BAAAeAACWAFMnAFDbAABaAFLBAFGVAAAkAFKLAFJPAAEUAAAOAABQAACWAAIcAFZLAFYVAFRPAAAmAFXnAFWBAFVHAAAeAAAOAACWAAGeAABEAAAAAADcAFdbAABaAKTdAHgNAFhJAADuAFjXAAAiAGZLAFmVAADwAFuFAFpPAAAEAFrDAABkAFtHAAACAAAOAGEnAF5hAF2DAFzBAABuAF1RAAD2AAAkAF4jAABwAAFQAF7PAAAEAF9jAABwAGDDAGCBAGBRAAAYAACSAAFMAAFQAGYHAGPRAGIBAAAeAGKDAACIAGOjAGNhAAC2AAFMAAFQAGXhAGWBAGTjAACuAGVDAACIAAFQAAAkAACSAAFwAHBnAGcjAABwAGyhAGpDAGgHAACIAGiPAAAEAGkBAABuAGoVAGnFAAA-AAAwAAG6AGrPAAAEAGxFAGwVAGvHAABqAAAOAAG6AAAAAHAVAG1PAAAEAG7DAG4FAAA-AG6HAACIAAAwAG_FAG-HAABqAAAOAAAAAAG6AHTHAHEDAACIAHIVAHHFAABqAAAAAHSjAHNBAHMPAAAEAAFyAHRhAHQRAAC2AADAAAGwAAG6AHbFAHWPAAAEAHaVAHZDAAA-AAAOAAFyAHfjAHePAAAEAAAwAAGWAHiXAAAiAIwVAIFHAHmFAABqAHoDAACIAH4JAHrLAAA8AH3jAHyhAHvBAACuAHxRAAC2AADgAH0PAAAqAH2nAABwAAAMAACUAIEjAH_BAH8hAACuAH-RAAAeAACSAIDhAICRAAC2AADSAAF6AADqAIfPAIIJAAAqAIejAIbDAIMFAAA-AIUhAIPnAABwAIRBAACWAITLAAAmAAASAIWLAAAmAIaBAIZRAAAYAACSAACQAIdnAABwAAIiAADqAIvnAIijAABwAIuDAIpBAImRAAAYAIohAABuAACSAIthAIsRAAD2AAAuAAGuAAIgAAAMAJkRAJPjAI0hAAC2AJEBAI3HAAAeAJBPAI6JAAAqAI8DAAAYAJAFAI_LAAEUAABQAABEAJDnAABwAAAMAJGnAABwAJOHAJNLAJMFAJLPAAAwAAAMAAFMAABQAACoAJjJAJaDAJTPAAAqAJVHAACIAJZFAJYLAAAAAABQAAEGAJiFAJdPAAAqAJhHAJgLAADsAABQAAIgAAFQAADqAKShAJ5HAJoDAACIAJyJAJxLAJsFAADsAJwjAJvBAACuAAAkAAFQAABQAJ4LAJ3jAJ2BAACuAADSAADqAABQAKHnAKAPAJ9JAAAqAJ_jAABwAADqAKGBAKDDAABuAKFjAABwAAIgAAAuAKRPAKQFAKLJAAAqAKPDAKOLAABmAABQAAIiAAFwAAAMAACSALtJAKWPAAAqAKanAKZjAABwAADGALsNAKdXAABUALHVAK0RAKnDAKiFAAA-AKkHAACIAKmLAAA8AAAwAKzjAKqhAAC2AKyBAKtFAAAkAKvHAAAeAKxLAAA8AAAwAAEeAADGALGhAK9HAK4DAACIAK8jAK7BAACuAACmAADGALFjALEBALBFAAEKALDLAAA8AAAwAAAcAADGAACSALfFALURALTLALMBAABcALODAAAAALShALRjAAC2AADGAAEeAAFyALehALdLALYDAAAAALcBALbjAAEuAADGAACmAAFyAACSALlhALkHALjDAACIAAA4AABoALrRALqBALpHAAAeAABoAAFMAACSAAAKANhjAMmDALxnAABwAMlPAL0HAACIAMKhAL_FAL4LAABmAL6VAAA-AL-NAL9XAABSAAA6AABKAMDXAMCNAABSAABKAMJVAMGBAACWAMIRAAC2AAAcAABoAMUFAMNLAABmAMRRAMQBAAAYAACoAMTVAAA-AAHQAMeVAMdBAMcNAMZXAABSAMbRAAAYAACSAABKAACoAMkXAMjRAMiBAAAYAACoAADEAABoAACAANChAMpnAABwANBNANAPAMtXAABSAM3VAM0BAMxFAAEKAMzLAAAmAAAAAM2RAAC2AACmAM_FAM8BAM7LAAEMAAA6AM-RAAC2AACmAAA4AACAAABKANgNANJXANGPAABSANInAABwAACAANfBANeRANVVANOFAAAkANQHAAAeANUPANTLAAAmAAAAAAAOANdFANcLANZPAAEUANbHAAAeAAAOAAA6AAA4AACSAAEeAABKAADGAWEPARlHANmJAAAqAPsNAObnANqXAABSAN-LANtFAAAwANvVAAAmAN1hANyRAAD2AN0BAACoAAAkAN3jAABwAN5dAAAKAN7DAACIAN9lAAAMAAFQAOMhAOBRAAD2AODBAACoAOFDAACIAOHdAAAKAOLVAOKFAABqAAAAAADAAOOjAABwAOQdAAAKAOSDAACIAOYVAOXBAOWFAABqAAAAAACWAOalAAAMAAG6AOdDAACIAO9LAOgFAAAwAOiVAAAmAOkXAABSAO4jAOrhAOoRAAC2AOqBAACuAAAkAOzBAOuRAAAeAOydAOxlAADkAACSAAHgAO3dAO2lAADkAAFMAAHiAO8dAO7bAADeAAB8AAHuAO_XAABSAPVhAPKjAPDBAACuAPFRAAC2APJFAPIVAABqAADAAAAAAPOVAPNFAABqAAAAAPUdAPTlAPSbAADeAAB8AAG6AAG-APjBAPYRAAAeAPidAPdjAPclAADkAACSAPhVAPgFAABqAAAAAAB4AAHgAPrFAPmVAABqAPqjAPplAADkAAGwAACWAAAAAPuDAACIAQyFAPxVAABqAQTjAP-BAP1hAACuAP3LAAAwAP9XAP6lAADMAP8RAAAeAAC0AABQAQMXAQBlAADMAQLbAQEdAAA0AQKhAQHRAAC2AQJLAAAwAADAAAF6AAGGAQSRAQPhAAC2AQRLAAAwAABQAADSAQxlAQgnAQXXAAE8AQdRAQahAADKAQcLAAAwAABQAQfLAAAwAABQAQiLAAAwAQwdAQpBAQoXAQnbAAA0AAB8AABQAQvRAQubAQtXAAA0AABQAAB8AADAAAGEAADqARkLARNjARAhAQ3RAAC2AQ5BAACuAQ_XAQ8nAABwAQ-VAAAmAAAkAADSARGlARDXAADMARFVAAAmAABEARIVAAAmARMBARLRAAAeAAGyAAF6ARjlARanARRXAAE8ARXRARUhAADKARWVAAAmAABEARZVAAAmAABEARcVAAAmARiXARhbARgdAAA0AAGEAAB8AABEAADqAAAAATJnARoJAAAqASGNARrlAAAMARtdAAAKARvjAABwASFDARyXAABSASABAR5FAR2LAABmAR4VAAA-AAG6AR_LAR8RAAAYAR-hAABuAACSAAH6ASERASDhAAD2AAEiAAAaAAD6ATADASJjAABwAS_lASihASNXAAE8ASPRAADKASVFASSVAAA-ASULAABmAABQASddASYbAAEoAScLASbVAAAmAAEkAAEmAShLASgVAAAmAACKAAACASkXAAE8ASuLASnFAABmASpVAAAmAStBASsRAAAYAADcAAEsAS4dAS3VASyFAAA-AS2BAS1RAAAYAADcAAEuAABQAS-BAS9VAS8FAAA-AAACAABQAAIuAADqATIlATDXAAE8ATHdATGbAAEoAAAyAABWAAAGATLJAAAqAUbNAT8jATPlAADkATRXAABSAT3BATsFATfRATWDAAAYATYLAAEUATaVAAAkATebATddAADeAAG0AAAyATrhATiDAACWATkLAAEMATmVAAEKATqbATpdAADeAAG0AAAyAACSAT2VATvLAAAmAT1DATyRAAAYAT0hAACWAACSAAAAAAFwAT7RAT6hAAC2AACoAAAaAUaDAUJFAUALAABmAUIbAUDdAADeAUFXAABSAUHVAAA-AAG-AAB8AUZLAUMVAAAmAUOXAABSAUYdAUTRAUSbAADeAAB8AUXlAUWbAADeAAB8AAFwAABoAAG8AAIcAV7DAVMFAU_jAUsBAUhhAACWAUjLAABmAUlVAAA-AUnRAAAYAUrXAUqlAADMAAC0AABQAU0lAUvXAADMAUxVAAA-AUzLAABmAABQAU-hAU3RAAC2AU9XAU6LAABmAU8VAAA-AAAWAAAaAACoAVLbAVKdAVDXAAA0AVJlAVGVAAA-AVILAABmAABQAADqAAGEAAB8AVyLAVPVAAAmAVhXAVchAVXjAVURAAC2AVWBAACWAAAkAVbbAVadAAA0AAGEAAB8AVgBAVfRAAAYAAHAAACoAVxdAVwlAVvbAVqhAVnBAAEeAVpRAADCAAAkAVuBAVtRAAAYAAHAAACoAAEkAAFwAABoAV6jAV5lAV4dAV3bAADGAAEmAAACAAASAAG8AWDlAWCdAWBjAWAbAADGAAAyAAIcAABWAAAGAa4nAYlHAWIjAABwAYAlAW9hAWMRAADKAWOBAACoAWQXAAE8AWSDAACIAWwdAWhJAWWNAADmAWcFAWZLAADsAWbVAABqAABQAWgLAWfVAAA8AAAkAADgAWpFAWoNAWlLAAASAWnVAABqAADAAADSAWvLAWuNAWtVAAC8AAAkAADSAAAAAW8JAW3LAW0FAADsAW2VAAA8AAAkAW7FAW6VAABqAACYAADyAACsAW_XAAE8AXBDAACIAXbFAXOJAXFLAADsAXLdAXINAADmAXKVAABqAABQAXNVAABqAACYAXSRAXRBAAAeAACWAXadAXZNAXWLAAASAXYVAABqAAB4AADcAACMAXxLAXmVAXfNAAC8AXhJAAA8AXlRAXkBAAAeAACWAADcAXsdAXrBAXqRAAAeAADaAACWAXwRAXvBAAAeAACWAADaAX5dAX4JAX1NAADmAX3bAAEoAABgAAAAAX_RAX-bAX9BAAAeAACWAABgAAIKAYkJAYFdAYENAADmAAAIAYHDAACIAYRFAYKLAADsAYMVAABqAYQNAYPXAABUAACYAAAEAYjNAYUXAABUAYiVAYdhAYYBAACoAYaLAAA8AYcRAAD2AADyAYhBAYgRAAAeAACSAACWAAFQAAAEAACOAaHlAYoXAAE8AZMdAYvNAYsJAADmAYubAAEoAAEcAYxbAAEoAZLDAZEFAY1VAAA-AY9RAY4hAADKAY6BAAAYAY8jAABwAAIwAZDBAZCJAZBLAAAAAABQAAEcAAAuAZKLAZJJAZIVAAA8AAEGAAEcAAAwAAAyAaGNAZpLAZQVAAC8AZUDAZTFAAC6AACKAZoJAZfRAZYhAADKAZajAABwAZeBAZdFAABcAACKAACWAZhjAABwAZnBAZmFAZlhAACQAAHcAACKAABAAAAOAaFFAZ6RAZthAADKAZxDAZwVAAA-AACYAZ5JAZ0jAABwAZ4BAZ3VAAAkAACYAACWAAAOAaEVAZ9DAAA-AaDBAaAhAAEYAaCjAABwAAHcAABAAACYAAAwAAAEAa3NAa0JAaLdAADmAaNXAABUAahRAaYVAaRjAABwAaXDAaUBAAAYAaWhAAD2AAEiAAD6AagLAafFAacBAABcAaehAAD2AAEiAACKAACYAazBAaqVAaljAABwAapDAaohAABuAACSAAD6AayhAaxLAauDAABuAawFAAEaAACKAACYAACSAAAaAa2jAABwAACOAAAIAeqHAdbNAcGJAbdLAa-FAADsAbAVAAA8AbCXAABUAbEDAACIAbYjAbLhAbIRAAC2AbKBAACuAAAkAbTBAbORAAAeAbSdAbRlAADqAACSAAHgAbXdAbWlAADqAAFMAAHiAbcdAbbbAABKAAB8AAHuAbfXAABUAbtlAbiDAACIAbkjAADqAbsFAbrbAbodAABKAbqVAABqAACYAAB8AAB2AcFVAbwFAABqAb6BAbzDAACIAb5jAb2RAAAeAb4hAACuAACSAAB2AcEhAb9DAACIAcDbAcCRAcBjAAC2AAB2AAI0AABgAAB0AADoAdajAcJDAACIAcxLAcwbAcVlAcOdAADGAcQXAADMAcSFAACqAcUVAACaAAAgAchhAcYBAACuAcaRAAC2AcgXAcdFAADQAcfVAABQAAAkAADOAcrXAckFAADQAcmVAABQAcqBAcpRAAAeAAG2AACyAcvRAcuBAAAeAACyAACSAAEcAdZbAdChAc1BAACuAc3RAAC2Ac9XAc8FAc7VAABqAADAAAAAAdBVAdAFAABqAAAAAADAAdOlAdNFAdGXAADMAdIdAADGAdMRAdLVAABqAACYAAHgAAAAAdSVAdRFAABqAAAAAdYXAdXRAdWBAAAeAACyAAG4AADoAAEcAAGeAeplAeodAd9bAdgXAAA0Ad0hAdjBAADYAdlRAADCAdnDAACIAdzJAduFAdrLAADsAdtVAABqAABQAdyLAdxVAAA8AAAkAADgAADSAd8RAd3BAAAeAd5jAADGAd7DAACIAACWAAHEAenjAeADAACIAeUhAeDBAACuAeTJAeMLAeHVAAA8AeJFAADsAeLRAAC2AAAkAeOXAADMAeSFAeRVAABqAABQAABgAAEcAeeFAedJAeYLAADsAeaXAADMAecVAABqAABQAAEcAemLAehXAADMAelJAekVAAA8AAGmAAEcAABgAAB8AAAEAAAIAh2NAgTJAeuXAABUAfalAexjAADqAfZDAfGhAe9FAe2LAAAAAe4VAAA-Ae6BAAF6Ae8RAAD8AAAsAe_RAAD8AfBBAAF6AfFVAfELAAA8AAAwAAAkAfYBAfPFAfKRAAAYAfOdAfNbAABKAAB8AAHgAfTVAfSLAAA8AAAwAfXdAfWRAAAYAAHAAABoAACoAAIcAf8VAfvBAfkDAffRAAAYAfhFAAA-AfjLAAA8AAAwAfujAfnLAAA8AftFAfqRAAAkAfshAAEKAACSAAAwAAD6Af7hAf6RAfzjAAC2Af5DAf2LAAA8Af4FAAA-AAAwAAD6AAAaAACoAgSFAgRLAgIBAgBDAAAAAgHjAgERAABcAgGhAAEuAACSAAD6AgQhAgPRAgMDAAAAAgOjAAC2AAD6AAAaAACoAADoAAFwAh1jAh0DAhJFAgqhAgZBAACWAgbRAAC2AghXAgeLAABeAggVAAA-AAAsAgplAgodAglLAACUAgnVAAA-AAAsAABAAAAaAg2XAgtLAABeAgvVAAA-AgxlAADMAg1RAg0BAAAYAACoAAG4AhIBAg5VAAA-AhBLAhAbAg9RAAAYAg_dAADiAAHgAAEcAhHlAhGdAhFbAADGAAEcAACYAADoAACoAhjhAhWXAhVbAhORAAC2AhQBAACWAhULAhTVAABQAAAkAAAwAAEcAhiLAhZRAAC2AhbBAACWAhhdAhglAhfVAACaAAAkAAAaAABAAAAwAhzBAhwVAhvbAhuLAhpdAADWAhrXAABQAhtRAAAYAAHgAAAwAAEcAhyRAAAYAAHAAACoAAAOAAGeAi4lAi3dAiWbAh7XAAA0AiNhAh-jAADGAiMDAiFFAiCBAAEeAiERAADCAAAuAiLLAiIRAADCAiKBAAEeAAAuAAAwAAIcAiPjAADGAiVRAiUBAiTDAAAYAAIcAACoAAHEAi2jAi1DAiaXAADMAimFAihBAieRAAAYAighAACWAAHEAilRAikhAAC2AACoAAAuAi0LAitRAisJAirVAAA8AAEGAAEcAizVAiyBAixJAAA8AAEcAAAuAAEGAAAwAAAyAAB8AAAEAAAIBAdXArUlAi9fAAD0Ai_nAAE8AljHAkEPAjDNAABSAjNDAjGjAAFCAjIJAAAOAjMbAjLdAAEwAAGEAAB8AjpBAjQhAAFUAjSRAAAeAjYLAjVVAAAmAjXFAAAwAAA-AjiVAjbFAABqAjhdAjgbAjfJAAB-AAAAAAFqAAFsAjodAjnjAjmbAADGAAFqAAC2AAFuAjthAjsRAACSAAAYAj5FAj4bAjxLAAAwAjzVAABqAj3dAj2JAAB-AAA8AAF4AAB6Aj9LAj8VAAAmAAA-AkDdAkCbAkBJAAB-AAAAAAB6AAF2Ak0jAkHDAAFCAkjLAkUNAkPhAkMBAAFUAkORAACSAAAYAkRVAABQAkTFAADQAAA-AkidAkXbAADGAkdhAkaBAAFUAkcRAACSAAAYAkhBAkgRAAAeAAFqAAB6AAAEAkvbAkmdAADGAkuNAkpJAADqAktFAksVAABqAAA8AAAAAAAEAkzVAkyFAABqAABgAAHGAlibAlNNAk6DAk5JAAHaAAGeAlIFAlDBAk-LAADQAlARAAAeAlChAAFUAAC2AlHRAlGhAACSAACWAAAYAlMLAlLVAABQAAA-AAB2AlhdAlQDAAEwAlWBAlThAAFUAlVRAAAeAAC2AlcFAlbRAlahAACSAACWAAAYAlghAlfRAACSAAAYAACWAAAEAAB8ApJPAnWhAlnNAABSAm7DAmUFAl1VAlsjAAFQAluBAAFMAl0bAlxdAAA4AlzJAAAoAAGEAAB8Al_LAl4jAAFOAl-bAl7dAAE6Al9JAAAAAAGEAAB8AmLdAmEbAmDJAAB-AAA8AmGRAACSAmKBAmJjAACWAAB8AAA2AmTJAmORAACSAmSBAmRjAACWAAISAAHCAAA8AmubAmhdAmYRAACSAmaBAAEeAmgVAmdJAAB-AmfLAAAmAABcAAAkAmtLAmkVAAAmAmsJAmnRAACSAmrBAmqjAACWAAIQAAAkAAEyAAACAm6VAmxLAAAmAm5JAm0RAACSAm4BAm3jAACWAAB8AAA2AAEmAAFEAnVbAnAdAm_jAADGAAIcAnMLAnLJAnEVAAAmAnKFAnHBAAFKAnJRAACSAAAYAAA-AABWAnUFAnTVAnQBAAFMAnSRAACSAAAYAAICAAACAAAyAouDAoHFAnkLAnbjAAFOAnjbAnedAAE6AngJAAAAAniNAABSAAGEAAB8AnyVAnvbAnodAAA4AnqJAAAoAnsjAAFQAnuNAABSAAGEAnxjAAFQAAB8An0NAABSAoAdAn5bAn4JAAB-AAA8An_RAn-BAn9JAACkAAA8AACoAAFqAoGRAoFJAoEBAACkAACoAAA8AAFuAofVAoKLAAAmAoeBAoVJAoONAABSAoQRAACkAoUbAoTdAAB-AAACAAFqAodbAocjAoZdAADGAobNAABSAAACAAG8AAEmAACoAotbAosjAojdAADGAolNAABSAorBAoqJAopRAACkAAHAAAEyAACoAAIQAAFEApIjApHbAoyNAABSAo0dAADGAo-LAo3VAAAmAo9RAo8FAo7BAAEUAACoAAA-AAIOApGVApFFApEBApDRAAAkAAIOAACoAAACAAICAAAyAAIcAq_JAq2DApzNApghApTVApQFAABEApSLAABQAAAwApVjAADqApfbApYBAAF6ApeFApbLAAAAApdRAACSAAAsAAIQAAB8ApsFApjjAADqAprbApmLAAAAApqBAppRAADSAAC2AACoAAB8ApyBApvRAADSApxjAADqAAC2AACoAq1dAqWbAqFhAp4BAAEeAp-VAp7FAAA4Ap9LAAA6AAAwAqARAACSAqEFAqDLAAAAAAAsAAAkAqPFAqIVAAA4AqOBAqLRAACmAqNjAADGAAC2AACoAqVBAqSRAACmAqUjAADGAAC2AACoAqkhAqfVAqejAqbFAAFQAqdLAAG6AAAwAAB8AqjFAqiLAAAAAAHGAAFEAq0BAqtFAqsRAqpVAAAkAqrLAAAAAAHGAAFqAqzVAqyLAqxRAADAAAFqAAAwAAFEAACoAAAEAq-bAq9jAq6NAADqAq8dAADGAAAEAAIcAAAyArTbArSjArRDArEdAADGArQNArLFArILAACUArKVAAFQAAA8ArPLArOVAABQAACEAAAwAAAEAAAOAAGeAAEcA1SNAt1dArYPAABSArafAAAiAs4JArxVArkDArfFAABEArhLAABQArjHAAHaAAAwArmnAAByAruHArpLAABQArrFAABqArtbAABKAABgArwbAABKAAAyAsLHAr0DAAHaAsChAr3nAAByAr9jAr6RAADcAr8BAAI8AAAYAsBLAsAFAADQAAA-AAH2AsGLAsFFAADQAAA-AsKBAsJRAAAeAAG4AAI-AsrFAscLAsPDAAAAAsXhAsWjAsTRAADcAsVBAAEuAAAYAAD6AsbBAsaRAADgAAJCAAEiAskhAsjjAsgRAADcAsibAABKAAHGAAH2AsqBAspDAsoRAADSAAG4AAGIAAEiAs3jAsyhAsvRAADcAsxbAABKAAFEAs2RAs1bAABKAAFEAAHMAAH0AtcHAtHLAs8nAAByAtGbAs_DAAEwAtFjAtCFAADQAtEVAABQAAA-AACOAAEcAtbVAtKFAABqAtWhAtNnAAByAtVjAtUDAtRRAAFAAtTBAACWAABcAAAAAACOAtaBAtZRAAAeAAHWAAEQAAA8At0jAtzDAtuFAthnAAByAttbAtohAtlRAABsAtnBAACWAAAQAtsBAtrRAACmAAHWAACoAAEcAtyVAtxLAABQAAAwAACEAAAOAACOAwhVAt4PAABSAu6JAt7LAABQAuZFAt-DAABEAuAHAABqAuMhAuHjAuEBAAEsAuGRAADcAAAYAuLbAuKfAAHkAAD6AADGAuUBAuPRAAAkAuTbAuSfAAHkAAJCAADCAuYbAuXfAAHkAAEiAAEeAu5HAucDAAHaAushAujjAugBAAI8AuiRAADcAAAYAurbAuqnAunBAACoAupRAAD2AAAYAAB2AADGAu0BAuvRAAAeAuzbAuyfAAHkAAJAAADCAu4bAu3fAAHkAAEQAAEeAAAwAv0HAu9FAABqAvjbAvUjAvRDAvCfAAAyAvKhAvFBAACWAvHRAAFAAvJLAABQAABcAvMLAABQAvQBAvPRAAAeAAHWAAEQAvTLAABQAAAAAvWLAABQAvcBAvbDAvafAAAyAACOAAAAAvihAvhDAvgfAAAyAACOAAAAAAEuAvzjAvshAvpDAvonAAIcAACAAvrLAABQAAAAAvuLAABQAvyBAvxRAAAeAADCAAEIAADGAwOjAwNDAwKFAv_RAv6hAADaAv8BAAAkAv-nAAFcAACoAwHbAwCfAABGAwGBAwFhAACWAAHWAAAQAwJnAAFcAACAAwMLAABQAAAwAAAOAwgfAwfnAwaBAwXFAwURAAAkAwWhAAEYAAC2AwZLAABQAAAwAwehAwdRAAD2AAAQAAEqAAGeAACOAyzRAwkPAABSAxeHAw_JAwoDAAHaAwqBAAAeAw2hAwtjAADcAw1bAw0FAwxLAADQAwzfAAHkAAH2AAA-AADGAw-bAw9FAw6LAADQAw8fAAHkAAI-AAA-AAEeAxdLAxSjAxPDAxEhAAFAAxGFAADQAxMbAxJfAAAyAxLBAAAeAAHUAxOBAAAeAAEAAxRFAADQAAA-AxcbAxVBAAAeAxXFAADQAxbhAxanAAD2AAGeAAEKAADGAAA8AycFAyHJAxyLAxjDAAAAAxtjAxmBAADgAxohAADcAxsbAxrfAAHkAAEiAAEeAxxbAxwfAAHkAAD6AADGAx-bAx1fAAHkAx9DAx4BAADSAx8hAx7jAADcAAH2AAEiAAGIAyGjAyBhAADcAyFBAyEDAADSAAGIAAHIAADGAybLAySjAyRDAyMhAAFkAyOBAADgAyQnAAFoAACoAAAOAyafAyZnAyWBAADgAyYhAAD2AAEqAAGeAACOAAA8AyqjAypJAyghAADcAykBAyjDAADSAAA-AyobAynfAAHkAAEiAAEAAACEAyyfAyxnAywJAyvbAAHkAADGAACEAADIAAH0A0bhAzgHAzHDAy4JAAHaAzGLAy7FAADQAzFBAy-jAACWAzAPAABSAzEbAzDfAAAyAACOAADGAAAkAAA8AzfBAzKPAABSAzWJAzNjAAI8AzVbAzUFAzRLAADQAzTfAAHkAAH2AAA-AADGAzeLAzZnAACoAzdbAzcFAADQAAA-AACAAAA8AAAYAziPAABSA0MJA0BFAz2DAznLAAAAAzvbAzqfAAHkAzuBAztjAACWAAH2AAAsAz1fAz0BAzzjAACWAADGAAAsAAHGA0ALAz7jAz6BAAEuAAAYAz_bAz-fAAHkAAD6AADGAAGIA0LDA0GjA0FBAACWAAAkA0KfA0JbAAHkAADGAAH0AAA-A0aFA0ZDA0YLA0TjA0SBAACWAAAQA0XbA0WfAAFmAACOAADGAAA8AAAOAACEA07FA0yLA0fHAADQA0pDA0obA0jfAAFmA0lPAABSA0nJAAAAAAHWAADCA0xfA0wbA0vjA0unAAB8AAIOAAC2AADCAAJCA00PAABSA06JA05bA04fAAHkAAG4AADCAAA8A1JHA1IDA1HbA1AJAAHaA1GjA1DfAAAyA1FPAABSAAHWAAC2AADCAAA-A1RjA1QfA1PnA1ObAAB8AADCAADEAAHMAAC2A38dA1VfAAAiA2xJA2wPA1ZnAAByA19HA1cDAAAOA1iLA1fVAAAmA1hFAAAwAAA-A16FA1vRA1mBAAAeA1shA1pjAACCA1rVAABqAACaA1uVAABqAACcA13hA12BA1zjAAEqA11VAABqAACaAAAYA15VAABqAAC0A18bAAB-AACiA2jDA2SFA2BbAAB-A2JBA2ERAACkA2IhA2HjAACWAAB8AAFqA2RhA2MLAAAAA2QRA2PjAACCAAB8AAA2AACoA2WVA2VLAAAmAAASA2ijA2dhA2aRAACCA2cBAACWAAAkA2hRA2gBAACkAACoAADEAADIA2vjA2ohA2nbAAB-AAAyA2uRA2tBA2sbAAB-AAAyAACoAAIOAAD6AAAIA3dHA3cPA25FA22VAABqA24LAAAwAAA8A3RhA3GDA3FjA2-RAAFAA3ABAACWA3ELA3DVAAAmAAAkAABcAADqA3QLA3NRA3KnAAByA3MVAAAmAAA-A3PVAAAmAAA-AAAAA3VBA3URAAAeAAD8A3bDA3aLA3ZVAAAmAAE-AACQAAF6AAAIA37DA36PA3zFA3inAAByA3ybA3rRA3mBAACmA3qhA3pjAABsAADqAACoA3xhA3uVAAA4A3wLAAE6AAA8AAD8AAGGA35VA32LAAAmA34nAAByAAASAAE0AAAIAAAGA9oJA7LPA5KLA4bFA4CDAAAAA4EHAAAwA4WjA4LhA4IBAAEuA4KRAACCAAAYA4RBA4ORAAEUA4QnAAGeAAIOA4VbA4UfAAEcAAEiAAEeA4abA4ZfAAEcAAD6AADGA4dVAAAmA43jA4sRA4hhAACCA4rDA4kHAAAOA4mBAACkA4qbA4pfAAEcAAEiAAEAAAA-A42DA4vHAAAOA4zhA4yBAACWAAAkA41nAAGeAADEAAA-A47HA46DAAAOAAA-A5DhA5CnA5BfA5AbAAEcAADGAAH0AADIA5JRA5IBA5HDAACkAAA-AAEKAAC2A6wjA51hA5iDA5PHAAAOA5RRAACCA5bFA5UVAAAoA5WBAACWA5abA5ZfAAEcAAHCAADWA5dBAACWA5hbA5gfAAEcAAACAAIMA5kRAACCA50BA5nHAAEqA5vFA5qVAAGUA5ubA5tfAAEcAAICAADWA5zbA5yfAAEcAAACAADiAAAYA6JDA54HAAAOA6CFA57VAAAoA6BRA5-BAACkA6AnAAGeAACoAAC0A6IBA6FRAACkA6HnAAGeAAASAACQA6lFA6aVA6NHAABqA6VBA6QRAAAkA6UbA6TfAAEcAAJCAADCA6ZbA6YfAAEcAAEiAAEeA6kBA6jRA6ibA6ffAAEcA6hHAAAeAAICAADWAAC0AACcA6vRA6uBA6tbA6qHAAAeA6sfAAEcAAACAADiAACQAAC-A7KVA67DA60FAAAoA66bA63HAAAOA65fAAEcAAACAADGA7JFA6-HAABqA7EhA7DbA7CfAAEcAAD6AADGA7IBA7HRAAAkAAC2AACWAACUAACaA8ZLA8YfA8XnA7yjA7RVAAIGA7jFA7UHAAG8A7cBA7XhAAEuA7ZRAAIIA7bbAAB8AADCA7ebAAB8A7iRA7hhAAD2AAGuAABIA7lbAAB8A7rhA7qHA7pDAAIcAAA-AAHOA7xBA7wDA7vHAAIcAAHOAAA-AAEAA8WbA8DDA72FAAAAA78BA75RAAFSA77hAAB6AAC2A7-VAABOA8ChA8BRAAD2AAAkAAEKA8NhA8MHA8HFAAEmA8JBAACoA8LRAAD2AAAYAAIgA8VBA8URA8RFAAGSA8THAAAeAAIgAAC2AACWAADGAAAKAAAEA9fVA8-FA89nA88fA8phA8gBAAEYA8iRAAD2A8oDA8lbAABGA8nHAABqAABIAAAYA8zbA8sDAABGA8ujAAB8A8yBA8xHAABqAAIgAACWA87RA82BAAAkA86DA85HAABqAAGuAAEeAADCAAAEAAAKA9enA9dfA9MbA9LHA9EDAAAyA9IhA9HjAAB8AACUA9KjAAB8AACUAAAwA9UhA9TDA9SHA9RjAAIcAADGAAAwAADiA9cBA9bDA9aHA9ZRAAAeAADCAAAwAADiAACQAAAEAAAKA9nnA9mfA9lbA9kjAAB8AACaAADWAAAEAAAKBAOPA_HLA-MHA-LjA9uFAAAwA-AhA91BA9yDAACWA90VAAAmAAA-A99DA98bA95RAAFAA97VAAAmAAAkAABKA9_VAAAmAAA-A-KbA-DVAAAmA-JDA-IBA-HRAAAeAAD8AAE-AAA-AABKAADqA-0fA-zjA-ehA-dbA-aDA-TFAABgA-VBAACWA-XRAAE2A-ZVAAAmAAAkA-cnAAB8AAIiAABKA-yRA-pBA-iFAAEUA-obA-lDAAFSA-nVAAAmAAA-AABKA-xDA-wbA-tFAABgA-vVAAAmAAE-AABKAAF6AAD8AADqA_GDA_FjA_CFA-9RA-6hAAE4A-8BAAEUAAEiA_BBA_AhAACWAAD8AABYA_EVAAAmAAEyAADqAAAGBANVA_sFA_rjA_MHAABqA_eDA_dbA_WhA_RBAACWA_TRAADaA_VfAABGAABYA_YfAABGA_cBA_bRAAAkAAD8AAEiAABKA_qfA_lhA_knA_jbAAB8AABKAAIiA_pBA_oRAAAkAAD8AAF6AAAGAADqBAMDBALjBAKbA_7HA_2hA_zBAACWA_1RAAFAAABcA_6BA_5RAAAeAAD8AACQBADBBACfA__hAACWBABRAAFSAAD8AAACBAJhBAIRBAHfAAE2AAACAABcAACQAABKAADqAAAAAAA8BAcfBAbnBAWhBAVbBAUjAAB8AADqAABKBAajBAZbAAB8AABKAADqAAAKAAAEBVFVBLERBEDhBCMlBBZNBAkLAAC0BAmPAAD-BA-FBApnAADKBArfAAD4BA1JBAuDAAGyBAwHAABqBA0bBAzdAABKAAF-AAAyBA9dBA8bBA5DAAFaBA7HAABqAAAOAAEcAACGBBMJBBLHBBCDAAIoBBEfAAD4BBGnAADKBBKbBBJdAABKAAIsAABgAAAwBBOnAADKBBYHBBRfAAD4BBXdBBWDBBVbAAImAAEcAAAAAACGAAAwBBbfAAD4BBdnAADKBB1PBB0JBBrDBBiFAAAoBBkHAAAOBBmLAAAmBBqbBBpdAAGCAAACAAIUBBxHBBuLAAAmBBwFAABqAABeBBzjAACCAAIcAABUBCLdBCKbBCBDBCAJBB7LAAHQBB9FAAFaBB_HAAImAAAwAABUBCJHBCIJBCFLAAHQBCHFAABqAABeAABUAAF8AAHYAAAEBECjBC5JBCQLAAB4BCSPAACCBCiFBCVnAAD2BChNBCYDAADaBCaHAABqBCgfBCdbAAE2BCfdAAGAAAA0AAIYAAAMBC0NBCzHBCmDAAFABCudBCpfAAGABCrnAAD2BCtbAABKAABgBCybBCxfAAE2AAIsAAA0AAAwBC4fBC3nAAD2AAAMAAAIBDhDBC8FAADaBDQbBC_fAAE2BDPNBDIdBDDLAAFiBDFHAAFABDHPAAGcAAAwBDKHAAFABDOPBDNLAAAmAAGqAACGAABUBDgNBDTHAAFABDfdBDaLBDXPAAAmBDZfAADwAAEcBDePBDdfAAAEAAEmAAAwAAA0AABUBD3HBDkFAABqBD2NBD1LBDwdBDpBAAAeBDrPAAAmBDtbAAFiBDvfAADwAAEcBDyPAAAmBD0nAAD2AACgAAAAAABUBEBfBEANBD_PBD8dAAAEBD-bAAE2AAA0AAAOAABUAAIYAADMBGbBBFiJBEPDBEILAADABEKPAACkBEMFAAAkBEOHAAAeAAAwBERHAAAeBE3fBEeLBEVPAAAmBEdNBEYlAACeBEabAABOBEcdAADwAAA0AAF8BE0NBEnPBEilAAAIBEkdAAAEBEmbAAEcAAA0BExjBEubBErlAADqBEtFAAAkAAAwBEwFAAAkAAAwBEzFAAAkAAAwBE2FAAAkAABeBFTPBFGjBE7LAAAmBFFdBFCNBE_nAAAKBFBbAABKAAAyBFEFAAAkAABeAAF-BFSlBFRnBFQdBFLNAAAKBFNFAAAkBFPLAAAmAABeAAF-AAIcAADMBFhNBFajBFZdBFYlAADqAAIYAAF-BFglBFfbBFedAABKAAF-AAAyAADMAAF8BGaNBF9PBFmLAAAmBFoFAAAkBFqHAAAeBF2fBFtdAAAEBFvlAAAIBF1jBF0bBFzDAAFSAAAAAAA0AADMBF8DBF7dBF6bAAGoAAEmAAGqAAAABF_HAAAeBGPfBGCFAAAkBGOLBGFdAADwBGNnBGIlAACeBGMbBGLDAAFSAAAOAAA0AACgAAAwBGZDBGYdBGTFAAAkBGXLBGWbAAGOAAEcAAAwAACGAAAOAABUBJpDBIIJBG7HBGgFAABqBGiLAAIkBGyNBGlPAAAOBGrlBGofAAAGBGqnAAIiAAB0BGxfBGubAAAyBGwdAABWAAA0AAEQBG0PAAAOBG6lBG5jBG4nAAIcAAB0AAIWAACQBHXFBHMfBHFNBHAlAABCBHCdAABMBHEbAABGAAA0BHHPAAAoBHLjBHKnAAFcAACoAAHoBHWnBHPjAAFcBHRPAAAoBHVNBHUlAAHsAADMAAHoAACoBHxLBHmlBHfNBHcfAACeBHenAAC8AACoBHhPAAAmBHljBHknAAGYAACoAAHoBHoPAAAmBHwNBHvfBHsbAABOBHudAADwAAA0AAEiAAGuBIBNBIAPBH3lBH2nAAAMAACoBH7dBH6nAAAKAACoBH_bBH-fAAEcAAEiAAA0AAAwBIHPBIGjBIFnAAGeAACoAAIWAAAwBJoNBIjPBIMLAAAmBIYFBIPHAABqBIXnBISdAAAKBIUlAAAMBIWjAAFcAADMAACoBIilBIbfAAAIBIdnAAAMBIhHBIgjAAIgAAEuAACoAAIeBJDfBIuFBIrjBIonAAFcBIqHAABqAACoBItHAABqAAEqBI8LBI5nBIylAACeBI4jBI1bAAB8BI3dAADwAAA0AADMBI7dAADwAACgBJCjBJBnBJAHAAIcAAAwAAB0AAEuBJdjBJcdBJLFBJInAAFcBJKHAABqAACoBJVLBJQHBJPbAAFYAAEcBJUlBJTbAADGAAEcAAEiBJbHBJalBJZbAADGAAEcAAEQAAAwAACGBJnHBJmbBJhFAABqBJlLBJkdAAFYAACGAAEuAAEcAAEqAABUBLDlBKaNBJ7fBJuLAACeBJwPAAAIBJ0JBJzjAADqAACWBJ6jBJ5FBJ4HAABqAAAOAAAAAACWBKJnBJ-PAAAMBKCJBKBjAADqAACWBKIHBKFFAABqBKHLAAC8AAAAAAAOBKZbBKYjBKNdAADGBKXHBKQJAADqBKWPBKTFAABqBKVLAAAmAAAAAACGAACoAACWAAB6BLCJBLBjBKqLBKfnAAGYBKhfAAH4BKpHBKkPAAAmBKobBKndAADGAAAEAAB6AACoBK8PBK1bBKufAACOBKwdAADGBK0FBKzHAABqAAF-AABeBK7FBK4HAABqBK6fAACOAAAyAABeBLAFBK_HAABqAAF8AABeAACWAABUAAIqBREJBOVDBNMlBL5NBLSfBLLFAABCBLNHAAAGBLPPAAAIBLRLAACeAAAwBLenBLVjAADqBLXFAAHsBLZHAAIiBLbPAAAMBLdLAAC8AAAwBL0hBLhBAAF6BLvHBLkLAAIkBLmPAAAOBLsbBLpdAABKBLrFAABqAADyBLujAADqAAB8BLzbBLydAABKAABAAAA2BL4bBL3dAABKAAHgAAFqBMfPBL8FAAAoBMIjBL_fAACOBMBLAAAmBMDHAAAOBMHdBMGbAADGAAIUAAACBMKLAAAmBMWbBMVhBMUBBMPfAACyBMRHAAAOBMTdAAEeAAACAADgAAC2BMehBMdBBMaHAAAOBMcfAACyAAIUAADgAAC2BM5fBMojBMjLAAH4BMlFAAGQBMnHAAD6AAAwBM4hBMxBBMsFAAEOBMuHAAEiBMwLAAI4AAAwBM3HBM0FAABqBM2LAAIkAADgAAAuAAC2BNLdBNKbBM9jAADGBNJhBNABAAEeBNEFBNDHAABqAAAuBNIHBNHLAAIkAADgAAAuAAC2AAHYAAAEBNkHBNPFAABqBNjjBNSPAAAOBNUnAAIcBNiNBNhhBNYLAAIkBNaBAACWBNgfBNdbAAAyBNfdAABWAAA0AAI0AACSAAAMAADMBOUhBN1FBNoPAAAoBNsBBNrjAACWAADMBN0fBNzNBNwdAABMBNybAABGAAA0AAAuAAAaBN9PBN8jBN5nAAGeBN7BAACWAAAcAADMBOLNBOCBBOBjAACWAADMBOKfBOJLBOGbAABOBOIdAADwAAA0AAAwAAAaBOTBBOSfBORnBOQjAACWAADMAAAMAAAIAAAuAACSBQBlBPONBOnfBOajAADqBOcLAACeBOePAAAIBOmhBOlBBOiFAAEOBOkHAAEiAAAwAAAYAAC2BO3nBOqjAADqBO2BBO1hBOuHAACoBOwPAAAMBOyFAAEYBO0LAAC8AAAwAAC2AAAYBPJhBPIBBPFHBO8LAACwBO-PAAGuBPAFAABqBPEbBPDdAABKAAIsAABgBPHjAADqAAIcAAAYBPNbBPMjAADqAAC2AAFqBPmPBPRLAAAmBPlFBPkBBPdhBPWfAAEOBPYHAABqBPcbBPbdAAGgAAF-AAAyBPjjBPgnAAGeBPiHAABqAAIOAAC2AAAYAABeBQAHBPpFAABqBP_LBP0jBPtnAAGYBPzdBPwbAADGBPyfAAH4AAHYAAAKBP-hBP9BBP4fAAEiBP8bBP7dAAHSAAAEAAHYAAAYAAC2AABeAAF8BRDhBQcHBQbBBQajBQHLAAIyBQJPAAEqBQXNBQMFAABqBQSdBQPbAABKBQRfAAIuAABgBQWbBQVfAAIwAAIsAAA0BQZFAABqAABeAADMAAAYBRCfBQvPBQujBQhnAAGeBQtBBQkFAAGUBQmLAAAmBQsNBQpbAAEcBQrdAAAEAAA0AAASAAAYAADMBRBNBRAjBQ_BBQ4FBQ1bAAFIBQ3dAAGKAAA0BQ-LBQ7bAABOBQ9dAADwAAA0AAAwAAAYAADMAAF8AAIYAACSBVENBSnPBR6lBRJLAAAmBRLfAAAIBRNnAAAMBRdHBRUhBRRBAAGuBRTFAABqAABcBRcbBRXFAABqBRbjBRaDAAIgAAAAAAC2AAFqBRzbBRsDBRldBRiFAAFWBRkjAADGAAG8BRrBBRqhBRpFAAGsAAGqAAHgAABABRyhBRxFBRwBAAGsAAAYAAAAAAIOBR5BBR4hBR3FAAGsAAEmAAFqAAA2BSmhBSHHBR-FAABqBSALAAAmBSGBBSFjBSEDAACWAAAAAADMAABcBSffBSKdAAAEBSejBSVBBSUbBSPFAAFIBSRDAACWBSTLAAAmAAAAAAA0BSdbBScDBSZFAABGBSbLAAAmAABcAAAYAAA0AADMBSlDBSkBBSjjAACWAADMAAAaAAIYAACSBT3fBTOHBS3lBSsLAACeBSuFAABqBS2BBSxhAAEiBS1jBS0DAAD6AAAAAAC2AABcBTNhBTMjBS_bBS8DAAAyBS-BAAIwAAAYBTLdBTCFAABqBTIBBTFDAACWBTHLAADwAAAABTKLAADwAABcAAA0AADMAACSBT2BBTnnBTchBTTFAAEYBTbLBTWlAACeBTajBTZDAACWAAAOAADMAAAwBTmlBTfLAACeBTljBTkDBTjFAAFcAAAwAAAOAAC2AACSBT1jBT0dBTzDBTwlBTtFAAGQBTvLAACeAAAwBTyhAACWAACSAAAOAACgAAGeAAAQBUpHBUodBURlBT8FAABqBUQbBUHLBUAjAADGBUGhBUDBAACwBUFDAAFYAAAYAAC2BUJjAADGBUPBBUODBUNhAAEeAAC2AAAAAABcAAEcBUnhBUmjBUdBBUWFAABqBUYDAACWBUcLBUbbAAGkAAEcAAAABUlDBUgFAABqBUkLBUjbAAFYAAEcAABcAAAYAACOAACSAACGBVDBBVCDBU1jBU0dBUvhAACWBUzlBUybAADGAAEcAACSAACGBVBdBVAlBU_nBU8FBU7hAAEYAAC2BU-LAAC8AAAwAAGeAACOAACGAAAOAAAQAABUBgHRBdiNBZflBWUPBVLhAAD-BVrJBVOfAAAIBVQnAAAMBVcHBVTDAAAOBVVBAAAeBVbFBVabBVZjAADqAACWAAB6AAA-BVmFBVhDBVgBAACkAACoBVlbBVkjAADqAAIcAAAyBVqdBVpbAABKAAFEAABoBV3FBV2LBVvHAAAwBVxfAAAIBVznAAAMBV1BAAEUAACoAAA8BWJdBV6fAAAEBV8nAAAKBWEBBV_HAAAeBWDbBWCDAAGoAAA-AAFEBWIjBWHbAADGAAHeAAEKBWRHBWQDBWNjAAIgBWPBAAAeAAEKAAA-BWTfAAAIAACKBYMJBXFHBWqDBWZhAAIoBWbfAAAGBWdjAADqBWnbBWgdAABKBWiBAAAeBWmFBWlLAAAAAACYAAEKBWpnAAIiAAB8BXEFBWzLBWuhAAC4BWwjAADqBWyBAAAeAACWBW5bBW2fAAGGBW4dAABKAACYBXDfBW8hAAD4BXCdBW_jAADqBXBBAAAeAACWAAA0AAHGAAA-BXxFBXQbBXJfAAGGBXLdAABKBXPDBXOLAAAAAACYAAF-BXkLBXZhBXUjAADqBXWnAADKBXYDAAAAAAIcBXbDAAAABXdjAADqBXjfBXiBBXhdAAGMAAA0AACWAAAyBXwfBXnhAAD4BXpjAADqBXvBBXuDBXtdAAHyAAA0AAGIAAI2AAHGBYDdBX0jAADqBYCDBX7hBX4bAABKBX6fAAD4AAFEBYBBBX-bAABKBYAfAAHyAAFEAAEKAAA-BYLfBYKnBYHhAADKBYJbAAGGAAA0AABoAACKBZeLBY9FBYahBYRnAADKBYZdBYUfAAD4BYYbBYXjAADGAAGeAAEcAACgBYydBYnHBYefAAACBYkjBYhDAACUBYjbAADGAAEcBYmnAAASAAGeBYxDBYqjAACUBYsbAADiBYwBBYvfAAGMAAEcAAEqAAAOBY8nBY1HAAASBY7fBY6DBY5bAACiAAA0AAAOAACGAACgBZdHBZKhBZBnAADKBZDfAAD4BZJdBZIbBZHDAAImAAA-AAEcAACGBZWdBZTjBZSDBZPbAADGBZRfAAD6AAEcAAA-BZVBAAAeAAEKBZcDBZbbBZafAAAyAACGAAA0AAA-AACEAAA8BdhjBbwdBanPBZ2JBZlnAAAKBZnhAACCBZxBBZqDAACkBZwFBZtfAAAEBZvHAAAeAAIYAAA-BZ1HBZ0DAAAOAAIqAACoBaOhBaDDBZ6nAAAKBZ8bAAGcBZ-HAAFABaCFBaBLAAE4AAA8AAFwBaNFBaMLBaHBAAEUBaJfAAAEBaLHAAAwAAIYAAA8AAA-BacBBabLBaSFAAEUBaaDBaVHAAAeBaXbAAGoBaZfAAAEAAFEAAA-AAA8BamFBalDBakLBahnAAAKBajHAAAwAACoAAA8AAIqAAFMBbpLBbcFBa9JBa0hBatBAAEuBavHAAGaBaxDAAAABazfAAGAAAIYBa2DAAAABa8BBa5fAAGMBa7HAAAeAAIYAAIqBbRDBbGhBbBbAADiBbDnAAD2BbFfAAFgAAEcBbOfBbJHAAACBbLBAAGMBbNnAAFeAACoBbQbAADiAAEcBbbHBbUBAAAeBbahBbXbAAGiBbZfAAACAAEcAAIqAAAOBbkHBbjDBbghAAFABbiBAAAeAAFMAAA-BboJBbnnAAGEAAFwAACEBbvfBbuJBbtnAAGEAAFyAAA8AADoBckHBcLhBb0DAAFABcAJBb3PAACCBb7LBb6FAAGaAAA-Bb_fBb-bAAE2AAA0AACYBcKbBcDfAAE2BcJPBcIFBcHLAAAwAAA8AAA-AACGAAA0BcNBAAAeBcjFBciDBcZLBcSJAAAABcUPAAAwBcYbBcXfAAAyAACGAAA0BcdPBccJAAAOAAA8BchfBcgbAAAyAAA0AACYAAIqAAFMBdaFBdFPBc4DBcvLBcqhAAE4BcsBAAEUBcunAAB2AACoBc3JBcyhAACCBc0BAACkBc2nAAGeAACoAAA8BdEfBdDbBc8hAAE2BdCBBc_JAAEcBdBLAAEUAAA8AAIqAAA0AAF-BdTfBdSbBdJnAAB8BdRJBdQLBdNBAAGSBdPhAAE2AACoAAFyAACgAAA0BdZLBdYDBdXJAAAAAACGAAF-AACYBdgfBdfnBdebAAB8AAA0AABoAACKAADMBgGJBevPBeKjBdnhAACCBdzDBdqHAAAOBduFBdtLAAAAAABQBdwnAAGeBdyBAACkAACoBeJFBeILBd3HAAAwBd_fBd6BAAEUBd8bAAEcBd-lAACOAAIqBeBBAAEUBeHlBeGbBeFdAADGAAF-AAAyAAEiAABQAAA-BeiFBehLBeODAAAABeQHAAAwBeYfBeTBAAEUBeXhBeWlAAD4AADMAACWBeglBefnBechAADKBeeBAAEUAACWAAIcAADMAABQBeuDBelHAAAOBetlBesnBephAADKBerBAACkAAEKAAIQAADMAAA-BgFLBgAHBfXfBfIFBe9jBe2hAAGaBe4nAAG8Be6bAAEmBe8lAAH6AAAMBe_bAAEmBfHlBfChAAD4BfEBAAAeBfGDAAAAAACWAADMBfWDBfPhBfMjAAFABfOlAAD4AADMBfRBAAAeBfVjBfUlAAD6AAFMAAEKAAA-BfrnBfahAAD2BfkFBfdjAAG8BfjlBfgBAAAeBfiDAAAAAACWAAAIBfqDBfnBAAAeBfpjAAIcAAEKAAA-Bf_dBf-lBf9bBf0hBfxDAAImBfzFAAH8AAA-Bf2BAAAeBf4jAADGBf8DBf7FAAAAAAEKAACWAAHYAAAIAAAEBgEFBgDDAAAAAAF8AAEGAABQAABUBlVFBjALBiXhBhkBBgvJBgOjAAEuBgulBgRNAACQBgdPBgUfAAEQBgWHAAAwBgYDAAAABgcbBgbdAAEIAAF-AAAyBgnbBggDAAAABgmHBgjfAAEiBgldAAEIAAAEAAF8BgtfBgqHAAEiBgsDAAAAAAF8AAHYAADMBhjNBhKPBgzlAACQBg_dBg2nAAAKBg-jBg5fAAAEBg7DAACWBg9HAAAwAAIYAADMBhJjBhCDAACWBhEHAAAwBhIfBhHbAAFGAAA0AAF-AADMBhYdBhVjBhODAACWBhUHBhRbAAIaBhTfAAACAAEcAAAOBhXlAACQAADMBhinBhhfBhcHAACoBhgDBhfbAAB6AAA0AAAOAACGAACgAABUBh-HBh9DBhoJAAAABh8NBhrPAAAwBh3dBhyjBhvbAADiBhxfAAACAAEcBh0fAAACBh2bAADiAAEcBh7bBh6fAAAyAACGAAA0AABUAAAYBiWDBiBJAAAABiVNBiUPBiLfBiGlAAAIBiIdAAAEBiKbAABgAAA0BiTlBiSdBiPnAAAKBiRbAADiAAA2AABAAAAaAAAQAABUAAAYBi_lBi-jBitNBicDAACUBiknBifJAADqBihPAAAMBijHAAASAAAOBisdBirHBiofAAACBiqbAADGAAFqAAIOAAHgBi9JBi0HBixnAAGWBizPAAAwAAHEBi6PBi3nAAGeBi5DAAAAAAIOBi8DAAAAAAF8AABUAAC2AACSBlUNBkRlBkQJBjlPBjGfAAAIBjInAAAMBjabBjLjAADqBjZhBjUDBjPBAAF6BjRHAAAOBjTdAABKAABABjYHBjXBAAGuAAAYAAIcAAC2BjkhBjfDBjejAADqAAB8BjjHBjiBAAGuAAAYAAAyAAFqBj5bBjojAADqBjuDBjrfAAGGBjtdAABKAACYBj4HBj3hBj2BBjzfAAEiBj1dAABKAACYAAAYAAC2AAGIBkPfBkEDBj9HAAAGBj_jAADqBkDhBkCBAAF6AAAsAAC2BkOBBkNHBkIhAAEiBkMdBkLjAADqAAC2AAA0AAGIAAAYAAHGAAA8Bk_PBk-JBkrdBkWnAAAKBkYfAAAEBkiHBkhhBkgjBkdBAAEqBkfDAAAOAAAYAADMAACSBkqBBkpDBkohBknjAACWAADMAACSAAIYAAAaBk9hBk8jBkzHBkwBAAEqBkyDAAAOAAAYBk3fBk2bAAEcAAA0Bk7BBk6DAACWAAF-AAAaAADMAACSAAA8BlTfBlSJBlRhBlQnBlPjBlKHBlHBAACoBlJDAAIcAAAYBlOBBlNDAACWAAGIAAAsAADMAAFyAACSAAA8AADoAABQBm1LBmCHBmBDBl0hBlzBBlcjAACWBlylBlffAAEiBlpJBliNAAF6BlkPAAAOBlobBlndAAEeAAAEAAHYBltPBlsNAAGuAABUBlxdBlwbAAEeAAEcAACGAADMAAAkBmAjBl_lBl4nAAIcBl6fAAD6Bl-dBl9bAADGAAFqAAHgAACSAAC2AAA-BmkhBmjDBmiBBmHjAACWBmhlBmQNBmPnBmMPAAAMBmOJAAF6AACEAAIQBmadBmTbAAEeBmZfBmYJBmXPAACyAAEGAABUAAFEBmgJBmfPBmefAACyAACKAAEGAABUAADMAAAkAAA-Bm0lBmzjBmynBmtPBmqNAAAMBmsJAAGeAABUBmxNBmwJAADqAACEAAEGAAHAAAC2AACSBn3NBn2JBnTlBnGPBm7fAAAIBm9nAAAMBnBHBnADAAAOAAA-BnFdBnEbAABKAAFEAABoBnSDBnRHBnKfAAAGBnQdBnNjAADqBnPbAABKAAHGAACYAAAwAAA-Bn1hBniHBnZPBnYDAAAOAAA-BnhfBngDBndbAAAyBnfdAABWAAA0AAA-AADoBnsfBnrnBnqPBnndAAAEBnpbAAEcAAA0AAAwAAFwBn0PBnzjBnydBnxnAAAKAAFwAACKAADMAAAwAACSAAA8AABQCs4TCPVXB6uVBvtRBqgFBpBLBoANAABQBoCJAAA8BomlBoFhAACSBoZHBoQfBoJPAAAwBoLjAADMBoNdAACKBoPnAAFwAAAKBoSnAAFwBoUPAAAwBoYdBoXbAAA0AAEcAAAEBojPBocfAADoBoeDAAA-BoibBohdAAA0AABWAAAyBolDAAA-AAAOBo0PBopDAAA-BorHAAAwBozfBoudAACYBoyjBoxbAAHGAABKAADqAAAGBpAfBo_nBo8HBo5dAABoBo7bAAFEAABKBo-DAAA-AAAOAAAMAAAIBp1HBpUhBpFlAACSBpHjAAC2BpJnAAHABpPPBpMNAAEGBpOJAACEAADqBpTNBpSJAABUAAGeAAAMBpWDAAA-BpYBAAAkBp0jBpblAADMBptNBpkdBpfJAABUBphPAAEGBpjfAACKAACyBpsbBpnfAAFEBppJAABUBprPAAEGAACyAAEeBpvnAAIQBpzPBpyJAACEAAF6AAAMAACWBp3DAAA-BqFhBp6jAAC2Bp8lAACSBqEnBqDfBqAdAAHgBqCbAAFqAADGAAD6AAIcBqHBAAAkBqfjBqKlAADMBqefBqVJBqSPBqPdAACGBqRbAAEcAAEeBqUNAABUAAGuBqdNBqcPBqZbAAHYBqbdAAAEAAEeAAAOAAF6AAEiAACWBs2LBqjNAABQBrnlBq6PBqnfAADoBqpJAAA8BqrhAACSBqtnAAFyBqvjAADMBq1HBqyBAAAsBq0DAAGIAACWBq5BBq4DAAAYAAIcAACoBq8JAAA8BrQdBq_hAACSBrBjAADMBrLHBrIfBrFBAAAaBrHDAAF-AACWBrKbAAA0AAEcBrPBBrODAAAYAAAOAAEqBrmnBrlfBrcHBrVBAAAaBrXDAAIYBrZhAACSBrbjAADMAACWBrehAACSBrgjAADMBrkBBrjDAAAYAAAOAAEqAAAEAAAKBrpJAAA8BsVPBsCbBrtfAAHGBr5DBrwBAAAYBryHAAGIBr4hBr1dAAA0Br3jAAC2AADqAAEiBsBHBsAjBr9hAAC2Br_BAAAsAAF6AADqAAAGBsUjBsPDBsGHAAGIBsIhAAC2BsKBAAAYBsOfBsNdAACYAABKAAEiBsTfBsSdAACYAABKAAGGAADqBs1fBs0nBsjbBsahAAFqBsgDBsdHAAAyBsfBAAAYAAGuBsijAAB8AADqBszjBsmhAAC2BssDBspHAAIcBsrBAAAYAAGuBsyBBsxHBswdAABAAABKAAAOAAF6AADqAAAMAAAIBtghBs5lAACSBs7jAAC2BtNNBs-JAABUBtIHBtDPBtCDAAF8AAAABtHnBtGDAAIOAAAAAAGeBtMnBtLPAAHEAAAwAAGWBtfDBtYnBtRdAAHgBtTHAAIOBtXfBtWbAAFqAADGAAACBteJBtdPBtcHAAAOAAASAAAMAADqAACUBuUBBt7HBtkDAAAYBt6JBtnNAABUBtpPAAAQBtzfBtslAAAaBtudAABABtynBtxbAAA2AADiAAAKBt5lBt4dBt3bAAA0AABgAAAEAAAIAAAABt9DAAAYBuTJBuANAABUBuSPBuHdBuEbAAA0BuGfAACGAAAyBuNjBuMfBuLbAAEcAADiAAACBuRbBuQfAAEcAAACAADiAAAwAAAABvKJBuXNAABUBuxPBukdBubnAACgBudfAACGBujHBugDAAAOBuibAAA0AAB6AACoBuojBunlAADMAACQBuwDBurHAAAOBuvbBuufAAEcAAACAAIaAACWBvJlBu-dBu1jAADMBu9DBu8HBu5fAAF-Bu7bAAA0AAFGAAAwAACWBvInBvBjAADMBvHfBvGDBvFHAAIYAAAwAACWAAAEAAAKAACQBvsjBvNlAADMBvrNBvgPBvXbBvSfAAHYBvWHBvVDAAF8AAAAAAEiBvfDBvaHAAF8BvefBvddAAAEAAEIAAEiAAAABvqfBvpHBvoDBvlbAAAyBvndAAF-AAEIAAAAAAAwAAEQAACQAAEuByTNBvwJAABUBxIPBvzLAABQBv5HBv2FAAEGBv4DAAF8AAAABwjfBwQnBv9dAAAEBv_lAAAIBwBbAAHYBwLhBwKBBwJjBwGDAACWBwIFAAEKAAAAAADGAAAeBwPDBwOFAAA-AAH8AAImBwihBwZFBwUDAAA-BwYBBwXjAAEKAAIcAAAeBwhjBwclAAAIBwgBBwfDAACWAAAAAAAeAAG8AAD2BwzFBwmDAAA-BwuhBwtBBwqjAAEKBwslAAFMAAD6AAAeBwyjBwxlAADMAAD4AAFABw_jBw-bBw3lAADMBw9hBw8BBw7DAACWAAAAAAAeAAD4AAEmBxHhBxGnBxFbBxElAAAMAAH6AAEmAAG8AAGaBxujBxXFBxMDAAA-BxWHBxPlAADMBxRnAAIQBxVhBxUBAAEKAACkAADKAAAOBxZLAABQBxtDBxsHBxlfBxelAADMBxgnAAIcBxkhBxjBAACWAAEUAADKBxrBBxohAACWBxqlAADMAAD4AAEUAAAwAAAAByShByHDBxyFAAA-Bx0LAABQByGHBx_fBx-BBx5lAAEiBx7bAAAyBx9dAAF-AADGAAEUByFBByEbByDlAAIqAACOAAEcAAEUAAAwByRHByOFByNnByMBAACoAACkAAGeByQLAABQAAAAAAAOAACCB2XlByWjAADMB0IdBzVHBygFBybfAACKBydnAABoByfbAAA0AAB8By2PBypfBykLAACYBymDAAF-ByoJAACGAAAAByrbAAA0By1nByuJAACgBywLAAFyBy0BByzhAACoAAE2AAGSAAB8BzEDBy5fAAF-By7bAAA0BzDhBy-BAAIqBzCJBzBLAAA8AAEUAAEcAAE2BzOLBzHJAAA8BzNhBzMBBzLnAACoAAGeAACkAACCBzUhBzTBBzSnAACoAAB2AAEUAAE4BzvhBzuBBzZFAAFMBzbDAAIqBzlLBziPBzffAACYBzhbAAA0AAAyBzkJAAA8AAAOBztJBzsPBzpbAAA0BzrfAACGAAAyAAAwAAAAAAAeB0HDBz8JBzzbAAA0Bz7fBz2PAACGBz4FAAA-Bz6LAAA8AAAwAAE2B0GPB0DLB0AfAACYB0CbAAA0AAE2B0FFAAA-AAGaAACCAAFAB1SPB0RLB0MfAADoB0OJAAA8B0QnAAFyAAGEB0fFB0YHB0VJAACEB0XnAAFwAAGEB0aDAAA-B0ehB0dBAAFMAAAeAAFAB0_JB0sDB0jHAAAOB0rBB0mhAAIqB0qbB0pfAAEcAAACAAGiAAAeB04hB0xfB0wbAAEcAADiB03HB02BB01nAACoAAFeAAGMAAACB0-bB09nB08fAAEcAAFgAAD2AADiB1JhB1IDB1DBAAIqB1HfB1GHAAIYAAAeAAGMAAAAB1RBB1QHB1PDB1OfAAIYAAGAAAAAAAGaAAEuB2EJB1thB1gBB1XFAAFMB1ZDAAIqB1bLAAA8B1fnB1eHAACoAAAwAAAKB1iLAAA8B1sFB1lDAAA-B1rHB1qbB1pfAAFEAAAEAAGoAAAeAAEUB15DB1wFAAA-B1yLAAA8B14BB13fB12HAAIYAAAwAAAEAAEUB2DnB2CbB2BHB1-FAAFwB2ALAAA8AAE4AAFAAAGcAAAKB2WnB2VhB2MBB2JHAACoB2LDAAIqAAAOB2UDB2PFAAA-B2TfB2SHAAIYAAAeAAAEAACkAACCAAAKB5jPB3sJB2bLAAA8B29FB2eHAACEB2yhB2ndB2iDAAA-B2kbAAA0B2mfAACGAAAyB2rjB2qBAAEKAAAeB2tDAAA-B2xbB2wfAAEcAAD6AADGB28nB27fB22dAACGB24bAAEcB26DAAA-AAImAAD4AADKB3hhB3KdB3BnAACgB3JHB3EfAACGB3GDAAAOB3IbAAA0AACiAAASB3WHB3NDAAAOB3VjB3UbB3RBAAEqB3TfAAEcAAGMAADiAACUB3gfB3bjB3anAAGeAAASB3fDB3ebAAEcAADGAACUAAACB3rnB3kdAACgB3qfB3nbAAEcB3pjAAGeAADGAAD4AADKB40HB4JFB34dB3xfAACKB3znAABoB33hB32bAAA0AAGGAADKB4IjB37DAAA-B4DhB3-BAAEKB4CbB4BfAAFEAAHyAABKB4HbB4GfAAFEAAD4AABKAADqB4rbB4YLB4NfAAHGB4XhB4WjB4RBAAI2B4TDAAGIB4VdAAA0AAHyAADqAAD4B4khB4jDB4ijB4dfAAAyB4fBAACWB4hdAAA0AAGMAADqAAAAB4qjB4pnB4oDAAIcAAAAAADKAADqB4zfB4ydB4vDAAF-B4xLAACYAAAAAABKAAGGB5QDB43FAAA-B5JLB5EbB47fAAHGB5DhB4-dAAA0B5CjB5BBAACWAAAeAADqAAD4B5IfB5HdAACYAABKAAGGB5PhB5OjB5NBAACWAAAeAADqAAC4B5ihB5hfB5gjB5XbB5WnAAB8AAIiB5fdB5eBB5bFAAEKB5dLAACYAAAAAAAeAABKAADqAAAGAAIoB6thB6OJB6DFB5ydB5rHB5qfAACKAAAIB5tDAAA-B5xjB5wBAAEKAAAeAAIgB6CfB6BnB56BB53jAAEKB55bAAHeAADGB6AHB59bAAFEB5_DAAA-AAGoAAAeAAAKAAAEB6FLAAA8B6NHB6MfB6LnB6KBAACoAAEUAAAMAAAIAAAwB6sfB6rnB6gHB6XFB6UdAABoB6WbAAFEAABKB6dDB6abAAAyB6cjAAIcAADqB6fBAACoAACkB6qDB6pBB6kFAAA-B6mbAAB6B6ojAACWAADqAAAeAAAOAAAMAAAIAAD-CEwRB-xJB6yNAABUB9QPB8BfB7QHB63BAAAQB65DAAAOB7HjB68dAACGB6-lAACOB7AnAAGeB7EFB7DLAAAwAAC8B7GhAAC2AAEYB7JdAACGB7PhB7MlAACSB7ObAAEcAADGAACWB7SdAACGB7qlB7VhAACSB7XjAACOB7hBB7aDAAAYB7gFB7dLAABcB7fbAAEcAAFYAABqB7pFB7oDB7lLAAAAB7nbAAEcAAGkAACWAABqB8AFB7tbAAEcB73LB72jB7xBAABcB7zDAAAAB71hAAC2AAEeAADGB7_jB76hAAC2B7-BB79DAAAYAAFYAACwAADGAABqB8rHB8EBAAAQB8UnB8HjAAGeB8JdAACgB8LDAAAOB8PlB8OhAACSAACWB8TFB8SLAAAwAACeAAGQB8ghB8XlAACSB8fLB8ajAAC2B8cDAAAOB8eFAAAwAAFcAACeB8qFB8jLAAAwB8plB8mjAADMB8oDAAAOAACWAACeAAEYB9DlB8uhAACSB8wjAADMB8-bB8zdAAA0B89FB84BB83LAABcAADwB88DB87LAAAAAADwAACWAABqB9CDB9BBAAAYAAIwAAAyB9PLB9OFB9HBAABcB9NhB9KjAAC2B9MDAAAAAAD6AAEiAABqAACeB9-lB9ThAACSB9zHB9cfB9XDAAIYB9ZBAAAaB9bjAADMAACWB9ydB9fjAADMB9pBB9ibAAA0B9kDAAAYB9oFB9nLAABcAAAmAABGB9rbAAA0B9xFB9wDB9vLAAAAAAAmAACWAAFIAAAEB99FB98LB93BAABcB95jAADMB97DAAAAAACWAAAmAABqB-wLB-vfB-unB-fHB-KbB-FBAAA2B-HhAAFqB-JFAAEmAAGsB-SDB-NhAAIOB-PFAAAAB-RBAAAYAAGsB-adB-VBAABAB-XhAAHgB-ZFAAGqAAGsB-eFB-djAAG8AADGAAFWB-phB-ibAAFqB-oFB-ljAAC2B-nDAAAAAAIgAABqB-tBB-sFAABcAABqAAGuAAAMAAAIAAAmCBhDB_2lB-1hAACSB_dHB-4fAAIYB_MPB-7NAAF8B-9jAADMB-_BAAAYB_HFB_CLAAAwB_GbB_FdAAA0AADwAABOB_LbB_KdAAA0AAGKAAFIB_OjAADMB_cnB_RBAAAYB_bFB_aLB_VNAAASB_ZbB_YdAAA0AAAEAAEcAAAmAAGUAAGeB_fBAAAYB_hjAADMB_1LB_0PB_nNB_mFAABeAABqB_zFB_udB_rbAAA0B_tfAAIsAAIwB_ybB_xfAABgAAIuAABKAABqAAEqAAIyCAqNCATPB_6HAAF8CASFB_9LAABeCAJjCAAhAAC2CACBAAAYCAIfCAFbAAHYCAHdAAAEAAHSAAEiCARnCAMdAAAKCAQbCAPfAAHYAAH4AADGAAGYAABqCApLCAWFAABeCAYBAAAYCAghCAbjAAC2CAfnCAeHAAIOAABqAAGeCAofCAnHCAkbAAAyCAmdAAF-AAGgAABqAAEOAAAmCBSfCBDnCAyhCAvbAAFqCAxjAAC2AADqCA0BAAAYCA4HCA3jAAIcAADqCBCLCBBPCBAFCA9bAABgCA_dAAIsAABKAABqAAGuAACwCBRjCBGBAAAYCBIhAAC2CBQHCBPPCBOFCBNLAAAwAAC8AAEYAAAMAACoAADqCBgjCBfLCBePCBXhAAC2CBZBAAAYCBdFCBcHAAAwAAEiAAEOAAAIAACeAADqCCrlCCUHCBlhAACSCCFFCB-PCBxNCBqBAAAuCBsfAAAICBunAAAMCBwjAADMAACWCB7BCB0fAAAaCB2LAAAwCB6bCB5dAAA0AADwAABOCB9jAADMAACWCCAjAADMCCEnCCDBAAAcAACWAAGeCCTPCCQBCCJfAAAaCCLNAAAuCCPdCCObAAA0AABGAABMCCSjAADMAACWAAAoCCqFCCXjAADMCCpPCConCCbNAAAMCCdhAACSCCnLCCmBCChfAAI0CClbCCkdAAA0AABWAAAyAACWAAIkAAIcAAAOAABqCD_NCDaPCDBfCCwdAAAECCybAAHYCDAjCC1hAAC2CC_BCC8FCC5HAAAuCC7LAADgAAIkCC-HAAAuAABqAAEeAADGCDTjCDEhAAC2CDMBCDHHAAAuCDLFCDKLAADgAAIkAABqCDSFCDRHCDQLAAAwAAI4AAEiAAEOCDZLCDYFCDXHAAAwAAD6AAGQAAH4CD-FCDzjCDyLCDnbCDghAAC2CDiBAADgCDmHCDlfAAIUAACyAAAOCDphAAC2CDrBAADgCDxfCDwHCDvdAAACAAEeAAAOAACyAAAmCD9fCD8LCD7HCD4dAAACCD6bAAIUAADGAAAOAAAmAACOAAAoCEnfCEcnCEHhCEEbAAFqCEGdAAHgAABKCEbBCEOHCELbAAA2CENdAABAAABKCEaLCEZPCEUbCETjAAB8AADqCEYdCEXFAADyAABqAABKAAAOAAIkAAF6CEmjCElFCEkHCEjPCEiLAAAwAAC8AAAMAAIiAAHsAADqCEvFCEuHCEtPCEsLAAAwAACeAAAIAAAGAABCCLyhCJbBCGODCE1lAAIqCFfNCE4JAABUCE6jAACWCFSLCFBPCE-FAABeCFAHAAF8AABqCFJbCFEFAABeCFIHCFHfAAAyAACOAABqCFRfCFQdCFNFAABeCFPHAAF-AABqAADGAACOCFenCFdfCFWHAACoCFcPCFZbAAB6CFbdAAAEAADGAAAmAAH4AAGYCF_fCFynCFjbAAB6CFljAACWCFxdCFoHAACoCFwJCFrPAACGCFvFCFuLAAAAAAAmAABqAADqAADGCF-PCF7JCF2HAAAOCF6FCF5LAAAAAAC8AABqCF9jAACWAADqAAAMCGNLCGMPCGJJCGEjAACWCGGFAAAACGIHAAAOAABqCGLjAACWAADqAAAIAACeCHwJCGRNAABUCHXPCG4fCGfjCGWHAAEqCGYbAAEcCGeFCGbLAAEuCGddAACGAAFYAABqCGhdAACGCGzFCGqLCGlHAAAwCGnlAAEQCGpbAAEcAADGCGwHCGtlAAEiCGvbAAEcAADGCGybAAEcAAFYCG3nCG2HAACoAABqAAFcCHOFCHBLCG8jAAEuCG-nAAB0CHAHAAAwAAIcCHFnCHEdAACgAADwCHNlCHIjAADMCHMbCHLdAAA0AADwAAB8AACeCHSjCHRHAAEqAABqCHWnCHVHAACoAABqAAFcCHvLCHkFCHblAAIeCHjfCHinCHfHAACoCHhjAAEuAAIgAAAMAAAICHuHCHnnAACoCHtdCHslCHrjAADMAAFcAAAMAAAKAABqAAAmCI-HCIjFCIKLCH7NCH2PAAAwCH4jAAIWCH6nAACoAAGeCH9PAAAwCIHlCIEdCIBbAAA0CIDfAAEiAAEcCIGnAACoAAAKCIJnAACoAAAMCIWlCIVPCIONAAGuCIQfAAEiCIUbCITdAAA0AADwAABOAAAmCIeNCIdPCIajAAHoCIcnAACoAAGYAAAmCIifCIhnAACoAAC8AACeCIvfCImnAACoCIujCItPCIqNAAHoCIslAADMAAHsAAAoAAFcCI3NCI2PCIzjAAHoCI1nAACoAAFcAAAoCI9lCI8dCI7bAAA0AABGAABMAABCCJaFCJZLCJKNCJJPCJElAACQCJGjAAIWCJInAAB0AAIcAAAOCJYPCJTlCJOfAAEQCJSbCJRdAAA0AABWAAAyCJXfCJWnAAB0AAIiAAAGAAAOAAIkAABqCKVJCJeNAABUCJ8PCJ7HCJsfCJjDAAAOCJldAACGCJrFCJoLAAAwCJqbAAEcAAGOAAAkCJ6FCJvLAAAwCJ5dCJynAACgCJ4lCJ1bAAA0CJ3DAAAOAAFSAACeAADwAAAkAAAeCKULCKTFCKSHCKHfCKCDAAAACKEdAAGqCKGbAAEmAAGoCKRdCKQlCKLjAADMCKNbAAA0CKPDAAAAAAFSAAAIAAAEAAAeAAAkAAAmCLpDCLoHCLDfCKoPCKbNAAF8CKjjCKelAADMCKgbAAAyCKidAAF-AABKCKldAAF-CKnlAAIYAADqCK2jCKrlAADMCKtnAAIcCKvdAAF-CK1NCK0FCKzLAABeAAAmAAAkAAAKCLCLCK5dAAF-CK9NCK8FAABeAAAkCLBnCLAbAAAyAABKAAAKAAAmCLdLCLINCLHFAABeAAAkCLWPCLNjCLMFAAAwAAAkCLRbCLQFAAAwAAAkCLVlCLUFAAAwAAAkAADqCLclCLbdCLabAAA0AAEcAAAEAAAICLnPCLgNAAF8CLmlCLlbCLkdAAA0AADwAABOAACeAAAmAAAeCLxLCLwPCLvFCLuHAAAwAAAeAAAkAACkAADACNqlCL1jAADMCM_JCMYDCMDHCL6fAAIYCL8NAABUCL-PAAAOCMCdCMBbAAA0AAE2AAAECMXFCMGNAABUCMILAAAACMOdCMNPCMMnAACgAAD2AAAmCMWBCMVPCMUbCMTfAAEcAADwAAFiAAAmAAAeAABqCM-FCMrbCMcNAABUCMqHCMfdAAA0CMlLCMiPAAAwCMkfAAEmAAAECMpPCMofAAEcAADwAAAmAAFACM9fCMuNAABUCM2dCM1HCMyPAACGCM0LAAGqAAAmAAFACM8LCM7HCM6PAAAwAAGcAAFAAAFiAAE2AADaCNpLCNoPCNZFCNINCNFfAAAICNHnAAAMAAD2CNKHAAAwCNYDCNRdCNObAAA0CNQfAAIsAAE2CNXfCNWnCNVbAABgAABKAAD2AAGAAAFACNnnCNcNAAAMCNmDCNlHCNgfAAIYCNkbCNjdAAA0AAGAAAE2AABqAADaAAD2AACCAAB4COeNCOdfCOcnCOFPCNwdAAAECNybAAHYCN8DCN1HAAF8CN3JAABUCN7LCN6FAABeAABqAAHQCN-JAABUCOELCODFCOCHAAAwAAImAAFaAAHQCOHJAABUCORDCOMHCOLjAAIcAACCCOQLCOPFAABeAABqAAAmCObFCOaHCOZLCOWbAAIUCOYdAAACAAGCAAAmAAAOAAAoAADKAAD4CPULCPTPCO8FCOvJCOunCOlHAAAwCOtfCOodAACGCOqDAAAACOsbAAEcAAImAAD4AADKCOxHAAAwCO7DCO6fCO5nCO2bAABgCO4dAAIsAABKAADKAAD4AAIoCPSnCPRfCPIJCPBdAACGCPDbAAEcCPHDCPGHAAAOAABqAAFaCPQDCPPHCPMbAAAyCPOdAAF-AABKAABqAAGyAAD4AADKAAD-AAC0CkflCaiNCX5dCSOJCPpPCPcfAAAECPenAAAKCPkhCPhjAADqCPjbAABKAAB8CPmbAABKCPojAADqAAB8CQxLCPsVAAA8CQOFCPvDAAAACPxjAADqCPzbAABKCQDHCP8BCP3hAACQCP5RAABcCP7fAAACAAE2CP-fAAACCQChCQBRAAD8AAFSAACWCQJhCQGBAACQCQIRAAD8AAAeCQNBCQMRAABcAAFAAACWCQQjAADqCQwHCQfDCQUfAAAGCQahCQXBAAF6CQZRAAD8AAAkCQcnAAIiCQebAABKAAB8CQhbAABKCQphCQofCQlBAAEiCQnRAAD8AAAkAABGCQvBCQuRCQtfAABYAABGAADaAACWAABqCRtHCRGfCQ1DAAAGCQ3jAADqCQ7FCQ6VAAEyAAAmCRBRCQ-BAABYCRAhAAD8AACWCRFhCREBAAEiAAEUAAE4CRIjAADqCRehCRLRAAD8CRVBCRODAAF6CRQbAABKCRUFCRTVAAE-AAAmAABgCRdFCRYbAABKCRcDCRbVAAA-AAAmAAFSAAEUCRgbAABKCRkDCRjnAAIiAAB8CRsFCRrBCRqRCRpVAAAkAAAmAAE2AACWAABgCRvjAADqCSNFCR8hCRzbAABKCR7VCR2DAAA-CR4BAAE-CR6RAAD8AAAeAAAmCSIBCSBDCSAVAAA-AAAmCSDbAABKCSHRCSGVAAAkAAAmAAFACSMDCSLVAAA-AAAmAACWAAAwCUsPCTfLCSaVCSTnAAAKCSVfAAAECSXbAADWCSZjAACaAAB8CS8FCSdnAAAKCSffAAAECSxbCSqhCSjBAACQCSlDAADiCSnHAAAwCSpRAADCAAAeCSsDAADiCSuHAAAwCSwjAADGAAIcCSzHAAAwCS7DCS4hCS3jAACUAAB8CS6jAACUAAB8AAAyCS-nAAAKCTAfAAAECTUhCTLbCTERAADCCTKBCTHDAAEeCTJHAAGuAABqAAAkCTTDCTSjCTPBAACWCTRHAAIgAABqAAB8AABGCTeBCTdRCTYDAAAYCTcbCTbHAABIAABqAABGAAD2AAEYCThfAAAECTjnAAAKCUJjCTmbAADGCT6DCTxhCTqBAACWCTsRAAC2CTwFCTvHAAIgAAAeAAGSCTzHAAIgCT5FCT4BCT3RAAAYAAD2AACoAAEmCUIFCUDBCUCVCT_hAAEKCUBRAAAkAAD2AABOCUHRCUGhAAC2AAB6AAFSAAAACUrVCUaFCUZbCUUhCUPBAAEACURDAAA-CUTHAAHOAAIcCUWHAAHOCUYDAAA-AAIcAAB8CUqHCUjBCUibCUfRAABICUhhAAGuAAD2AAB8CUphCUoRCUnbAADCAAB8AAIIAAEuAAG8AAIGCWuLCVJjCUwVAACaCVADCUzFAACUCU_HCU6hCU3BAACWCU5RAAC2AAAkCU8bAADGCU-fAAD6AAEcAABqCVIFCVDbAADGCVHHCVGfAAACAAEcAAAOAAAoCWFhCVyDCVXFCVORAAC-CVQBAACQCVSbAADiCVWHCVVfAAACAAEcAAAeCVjVCVaBAACcCVcRAAC0CVebAADWCVifCVhHAAICAAAeAAEcCVxHCVqBCVnbAAEeCVpfAAEiAAEcCVwRCVtbAADCCVvfAAJCAAEcAAAkAABqCWEHCV7FCV2BAACQCV6RCV5nAAASAAGeAACkCWDVCV-RAAC0CWCBCWBnAACoAAGeAACkAAAoAAAOCWZDCWYRCWJBAAAYCWXHCWQFCWNbAADiCWPfAAACAAEcCWWVCWTbAADWCWVfAAICAAEcAAGUAAEqAACCCWtHCWsRCWjFCWiBCWfbAAIMCWhfAAACAAEcAACWCWrVCWqBCWnbAADWCWpfAAHCAAEcAACWAAAoAACCAAAOCXeFCXdVCXEjCXBHCW6hCW1RAAC2CW3BAAEKCW5DAAA-AACkCW8nAADICW-fAAH0CXAbAADGAAEcCXDDAAA-AAAOCXQRCXHDAAA-CXPHCXMhCXLnAADEAAGeCXOBAAAkAACWAAAOCXchCXTDAAA-CXbHCXaBCXXbAAEACXZfAAEiAAEcAACkAAAOAACCAAAmCX4DCX3HCXmjCXjbAADGCXlfAAD6AAEcCXyhCXtBCXqbAAEeCXsfAAEiAAEcCXxRCXwnAAIOAAGeAAEUCX2BCX1RAAAYAACCAAEuAAAwAAAACahfCZGJCYbHCX-DAAAGCYAPAAAICYIFCYDVAAE0CYHLCYGnAAASAAByAAAmCYanCYLbAAGGCYTRCYOhAAD8CYSVCYRLAAA8AAE6AAA4CYZBCYWhAACoCYYjAADqAABsAACmAAByCYdPAAAICZBFCYqhCYnBCYiDAAF6CYkLAACQCYmVAAE-AAAmCYpRAAD8AAAeCY2DCYtLAAAACYxRCYwVAAA-AAAmCY1nCY0VAAA-AAAmAAByCY4jAADqCZARCY_BCY8LAABcCY-VAAAkAAAmAACWAAFACZFVCZELAAA8AAAwAABqCZIPAAAICagnCZ9HCZYDCZNjAAD6CZVhCZQRAAIOCZSBAACoCZUbAAAyAAB-CZXbAAAyAAB-CZqFCZnVCZcjAADICZihCZfRAADECZhBAACoAACkCZmRCZlBAAAkAACWAACCCZpLAAASAAAmCZ8bCZ1BCZuhAACoCZ0LCZxRAAA2CZzjAAB8AACCAAAACZ7RCZ4hAAFqCZ6jAAB8AACWAACkAAB-CafDCaaLCaDFCaCbAACiAAB-CaPRCaIhCaHVAAC0AABqCaKBAAAYCaOjCaNVAACaAABqAAEqCaZBCaUhCaTVAACcAABqCaYjCaXVAACaAABqAACCAAAeCaeVCadFAAA-AAAwAAAmAAAOAAByAAAiCiAdCfVVCdERCbdhCa-FCaxHCaqjAAC2CasfAAHMCaunAADECawbAADCAAB8CazDAAA-Ca1bAADCCa9JCa4jAAC2Ca8fCa7PAAHWAABSAAAyAAHaCbILCbHPCbCJAAA8CbEbAADCCbGfAAG4AAHkAABSCbcHCbTDCbMfAAJCCbObAADCCbQjAAC2CbSnAAIOAAB8CbVbAADCCbbfCbaPCbZJAAHWAAAAAABSAAFmAADQCcZHCcYPCbvJCbiFAACECbkDAAAOCbmLAAA8CbsjCbpbAADGCbrfAACOAAFmCbuBAAAQAACWCb7FCbyDAAA-Cb4jCb1fAAH0Cb3bAADGAAHkCb6BAAAkAACWCcHDCb-LAAGICcEjCcBbAADGCcDfAAD6AAHkCcGBAAAYAAEuCcXLCcQbCcLfAAHGCcNBAAAsCcPjAADGAACWCcWfCcTBAAAsCcVjAAH2AACWAAHkAAAAAABSCczDCccBAAAYCcyPCcnJCcgLAAA8CcmnCcjbAACACclFAAA-AADQAACoCcxjCcqbAADGCcsFAAA-CcwLCcvfAAH2AAHkAADQAAI8AABSCdDJCc2LAAA8CdCFCc5BAAAkCdBjCdAPCc9bAADGCc_fAACOAAAyAABSAACWAADQAAHaCfUPCebHCdeFCdRjCdKfAAH0CdMnAADICdOJAACECdQbAADGAAHkCdTJAACECddhCdaBCdXbAAEACdZfAAEiAAHkCdcDAAA-AADSAADcCd0JCdhLAAA8CdrjCdkfAACOCdmnAAGeCdqBCdphAAEqAAD2AADgCdtDAAAOCdzhCdyBCdxnAACoAAFoAADgAAFkCeKLCd_bCd4jAADGCd-hCd7BAAHICd9DAAGIAADSAADcCeJfCeCDAAGICeIBCeFhAAEiCeHjAAH2AADcAADSAAHkCeaDCeRjCeObAADGCeQfAAD6AAHkCeZBCeYhCeVbAAEeCeXfAAEiAAHkAADcAADgAAAACe7JCeeLAAA8CeqjCehbAADGCepBCeoFCelhAAEKCennAAGeAAD2AADQAAAeCeuDCetFAAA-AADQCe6hCe5FCe0bCezBAAEAAAAeCe4fCe3BAAHUAAAeAAAyAADQAAFACfTDCfSBCfHhCfAbAAEeCfCFAAA-CfGLCfFfAAI-AAHkAADQCfRjCfKbAADGCfMFAAA-CfQLCfPfAAH2AAHkAADQAADcAAAeAAHaAABSCh_PCg-JCgFHCfsjCfbfAACOCfdnAAGeCfjBCfghAAEqCfiRAAAQAAD2CfnFCfmLAAAwAABQCfrRCfqhAAC2AAEYAAAkCfuDAAAOCfyFCfxLAAAwAABQCf-RCf3bCf2nAACAAAFcCf9fCf6BAAAQCf8hAAHWAACWAABGCgEhCgDBCgCnAACoAAFcAAAkAADaCg9FCgYbCgJjAADGCgRhCgQLCgNBAAEICgPRAADCAAAeAABQCgVDCgULAAAAAABQCgXnAACAAAIcCgojCgnLCgiBCgdhAAEuCgfDAAAACghfAACOAAAyCgkDAAAACgmfAACOAAAyAABQCgsDCgrLAAAAAABQCg8fCg1hCg0LCgxBAAEQCgzRAAHWAAAeAABQCg7BCg6RCg5LAABcAABQAAFAAACWAAAyAABqCh-LChhFChCHAAAwChgDChRhChKBChHbAAEeChJfAAEQAAHkChQRChNbAADCChPfAAJAAAHkAAAeChbjChUbAADGChWnAAB2ChaBChZRAAAYAAD2AACoChfBCheRAAAYAADcAAI8AAHaCh9DCh8HChxhChqBChnbAAEeChpfAAEiAAHkChwRChtbAADCChvfAAJCAAHkAAAkCh3jCh0bAADGCh2fAAD6AAHkCh7BCh6RAAAYAADcAAEsAABqAABEAABQAABSCkePCkdfCjAJCidHCiGjAACOCiIDAAAOCiOFCiLVAACECiNLAAAwAABQCicnCiRbAAEcCiXhCiUBAACoCiWRAAHWAACmCibRCiaBAAAQAACWAABsAAByCizLCigVAAA8CiyFCinhCikBAAEQCimRAAHWAAAeCixnCiqjAACOCisDAAAACiwRCivBAABcAACWAAFAAAByAABqCi_nCi2bAAEcCi-DCi5jAACOCi9FCi8VAAA-AABQAADQAAEwAAByCkIVCjvHCjQFCjFjAAH0CjLhCjIRAAHMCjKbAAFEAABKCjPRCjObAAFEAABKAADcCjgLCjZhCjUBAAEiCjWDAAGICjYRAAG4AADSCjbjAAH2CjfRCjebAAHGAABKAADcCjuDCjnhCjkBAAEiCjmRAAJCAADgCjpjAAD6CjtRCjsBAAAYAAEuAADcAAAACkHDCj6hCj3LCj0BAAI-Cj2RAAG4AAAeCj5FAAA-AADQCkGnCkBjCj-LAAH2CkAFAAA-AADQCkFRCkEBAAAYAAI8AADcAAByAAHaCkWDCkVnCkOHCkNbAAAyAABKCkULCkTFCkSbAABgAABKAABqAABQAAByCkcFCkbLCkaHAAAwAAHaAABQAABEAAAiAABSCs3fCs2nCqTHCmuPCk5JCkmbAAEcCkojAAGeCkqDAAAOCk4dCktNAAAECkzFCkwLAAAwCkyVAACEAABQCk3LCk2VAAA8AAFQAACUAADGClDDCk8bAAAyCk-jAAIcClCNClBdAAAEAADGAADqCmHNClGdAAAEClmbClZhClKBAACoClSFClNVAAFEClPLAAAwClRRAAFqAADAClURAAFqClYVClXLAAHGAAAAAAAkClfVClcFAAFECleLAAHGAAAAClhjAAB8CllFClkLAAAwAAG6AAFQCl4hClvFClqBAACoCluRCltjAAC2AADGAACmCl3VClyBAACoCl2RCl1jAAC2AADGAACmAAA4CmGBCmBVCmARCl9FAAAkCl_LAAAsAAAAAACSCmFFCmELAAAwAAA6AAA4AAEeCmbhCmQFCmLBAACoCmPRCmOjAAC2AADqAADSCmajCmTbAAB8CmZLCmWBAACoCmYRAAC2AADSAAAAAADqCmpVCmojCmfbAAB8CmnBCmiFAAIQCmmLCmlRAAAsAACSAAAAAAF6AADqCmtFCmsLAAAwAABQAABECoihCnLDCmyjAAIcCm0bAAAyCnKNCnJdCnALCm5VAAICCm7FAAACCm9BAACoCm_RAAIOAAAkCnIVCnDRAAIOCnFFAAA-CnHBAACoAAEUAAAmAADGAABSCnzFCncVCnPbAAFECnRjAAIQCnbdCnaNCnVBAACoCnXJAAEyCnZRAAHAAACkAABSAADGCnyLCnfBAACoCnpJCnibAAEmCnkjAAG8CnodCnnNAAACAABSAADGCnxNCnwRCntbAAFqCnvdAAACAAB-AACkAABSAAAmCoXLCoKVCoJNCn-dCn5RAAFuCn7JAAA8Cn9BAACoAACkCoGbCoBRAAFqCoDBAACoCoFJAAA8AACkCoIJAAA8AAB-AABSCoObCoNjAAB8AAFQCoWdCoVJCoUjCoTNAAGEAABSAAFQAAAoAAA4CohjCoabAAB8CogdCofJCoeNAAGEAABSAAAAAAE6AAFOCqSNCo_DCombAAAyCo8dCoxLCoqFAAACCosVAAICCowBCovRAAAYAACSAAFMCozJAABWCo7VCo2FAAA-Co6BCo5RAAAYAACSAAFKAAAmCo-jAAIcAADGCpnFCpObCpDVAAFECpNLCpGJAAEmCpMRCpJBAAA2CpLjAAB8AACWAACSAAAmCpcdCpRLAAACCpbVCpUJAAEyCpaRCpXBAAAkCpZjAAIQAACWAACSAAAmCpmRCplBCpgVAAAkCpkJCpjLAABcAAAmAAB-AAEeAACSCqHVCp-LCpzdCpsJAAA8CpyRCpvBAAHCCpxjAAISAACWAACSCp7bCp6RCp3BAAA2Cp5jAAB8AACWAACSCp9JAAA8AAB-CqGjCqBbAAB8CqFdCqEJAAGEAAAAAAE6AAFOCqRjCqQBCqLbAAB8CqPdCqOJAAGEAAAoAAA4AAFMAAFQAABSCrzPCrEjCqXbAAB8CqtNCqadAAAECqsDCqnBCqiFCqfhAACWCqhRAAAYAACSCqkRAAAYCqmhAACWAACSCqrhCqqRAAC2AAAeAAFUAAEwCrBDCq0FCqxLAAB2CqzVAAA-AABQCq6BCq3RAAAYCq5hAACWAACSCrALCq_RCq-hAAC2AAFUAAAeAADQCrDJAAGeAAHaCryDCrXLCrMbCrJVAAHGCrLFAABgAABqCrWdCrPNAAAECrVJCrSFAAAACrUVAAA8AABqAADqAADGCrnNCradAAAECrmbCrhhCreBAAB6CrgRAAFqAAAeCrlBCrkRAAAYAACSAAFUAADGCrthCrsVCrrFAAA-AADQAABQCrxBCrwRAAAYAACSAAFUAAFCCs1NCssDCsRBCsOhCsDFCsALCr7dAAF2Cr9bAAB6Cr_JAAAAAAB-CsCVAAA-AAAmCsFbAAB6CsNLCsMVCsJdAAF4CsLJAAA8AAB-AABqAAAwCsQRAAAYAACSCsrhCsqRCslLCscVCsXdAAFuCsZjAAC2CsbbAAFqAADGCskFCsfdAAFsCshbAAFqCsjJAAAAAAB-AABqCspVCsoFAAA-AAAwAAAmAAAeAAFUCs0jCszJCswbAAB8CsydAAGEAAEwAAAOAAFCAABSAAE8AAD0DCQfC5vPC08nCxLHCuANCs_lAAAICtBdAAAECtjbCtEjAAB8CtGDAAAyCtiXCtXFCtKLAAAwCtSRCtNVAAEGCtPBAAAuCtRJAAEcAAA8CtUJAAEcCtWVAAEGAAA8CtdBCtaRAAAuCtchAACoAAC2CthRCtghAAHEAACWAAAYAADMCt_XCtuhCttjCtoRAAHECtqBAACoCtsDAAIcAAAYAADGCt-jCtxDAAIcCt5FCt0LAAAwCt4RCt3BAAAuAAEeAADCCt9BCt8RAAAuAADCAAEeAADGAAA0CvkJCuDjAAGeCuFDAAAOCuxFCuYhCuJBAACoCuNVCuMRAAHAAAAYCuPbAAEcCuRLAAAwCuXdCuWXCuVRAAHgAAAYAABQAADWCumXCubLAAAwCulRCukBCufdAABACuhlAAAaCujVAAAkAACaAACWAAC2CuobAAEcCuwRCuvBCusLAAAwCuuVAAAkAABQAACWAAC2CvRhCvGXCu1BAACoCvFVCu-LCu5lAADoCu7dAACYCu9bAAEcAADGCvAbAAEcCvERCvDdAAHgAADiAAAYAAA-CvQLCvPVCvOlCvLRAAG4CvNBAACoAAAYAADMAAA-AABeCvjBCviRCvdXCvWlAAAaCvYdAABACvcLCvbVAAAsAAA-AACUCvhLCvgVAAAsAAA-AABeAAC2AACWCxKXCwflCv-VCvpFAAFwCvrLAADoCv1BCvuhAACoCvwRAAAaCv0DCvzjAAD6AAC2AAAACv9DCv4jAAD6Cv8RCv7hAACSAAEuAABcAAAACwMBCwBhAACoCwDRAAAaCwLjCwGDAAD6CwKLCwJFAAAwAAA-AAA8AAC2CwYDCwPjAAD6CwXLCwSFAAAwCwWRCwVhAACSAAEKAAAkAAA8CweRCwdFCwcLAAAwAAA8AAA-AAAYCxJjCwiDAAIcCw2hCwlBAACoCwvFCwsVCwpdAABoCwrRAAHAAAAYCwuLAAAwAAA8Cw1RCwydAAHgCw0bAAB8AABKAAAYCxAFCw_RCw-BCw7VAAAkCw9LAAAwAAA8AAF6AAD8CxILCxHVCxGBCxFRAAAsAAD8AAF6AAA-AAAAAADqAABUCybNCxOlAAAICxQdAAAECx8bCxTjAAB8Cx7DCxohCxfFCxYLAABgCxeXCxbJAAEcCxdVAAGmAAA8AADMCxhJAAEcCxnLCxmXCxlVAABQAABqAADMAADsCx6BCxrJAAEcCxzLCxyXCxvFAABgCxxVAABQAABqAADMCx5VCx4FCx3RAAAkAAC2AADsAAA8AACuAACICyaXCyHhCyARAAHECyGBCyFjCyEDAACWAACIAADGAAAeCyZBCyYRCyXDCyMJAADSCySFCyPLAADgCyRVAAAkAAA8CyWLCyVVAABQAABqAADsAACIAADCAADYAAA0CzxJCyejAAGeCzwDCzJLCyibAAEcCy6hCyvlCysVCynXAADoCypRAAG4CyrBAACyAAAeCyuFAAAAAABqCyxFAAAACy5XCy4dCy1RAAHgCy3VAACYAABqAADGAADMCzIBCzHRCzCXCy_VAADACzBFAAAAAABqCzEFAAAACzGVAADAAABqAAC2AACuCzLbAAEcCznlCzchCzTXCzQRAACSCzSBAACyAAAeCzbFCzaVCzXBAACyCzZRAAG2AAAeAABQAADQCzmBCzlRCzgXAADOCzkFCzjVAAAkAABQAADQAAC2AACuCzvdCzuXCztFCzsVAAAgAACaAACqAADMAADGAACIC0bLC0aXC0NlCz2VAADoC0MFC0DBCz6hAAB0C0CDCz9bAABgCz_RAAI0C0BjAAB2AAC2AACIC0LDC0GjAAB2C0KRC0JhAACSAACuAAAeAACIAABqC0ZDC0YjC0RFAAB2C0TbAAB8C0XdC0WVAACYAABqAABKAADqAACIAABUC07FC06VC05XC04DC0ljC0idAAHuC0kbAAB8AABKC0zhC0sBC0pdAAHiC0rlAAFMAADqC0yRC0vdAAHgC0xlAACSAADqAAAeC03RC02BAAAkAACuAAC2AACIAABUAAA8AADsC3QHC1vlC1ANAAAIC1EJC1DjAACOAABwC1udC1tXC1aRC1JBAAAaC1TVC1MhAACSC1OLAACYC1SDC1RFAACKAAEaAABuC1ZjC1WDAAD6C1YhAACSAABuAABwC1kVC1dLAACYC1fFAACKC1jBC1ihAAEiAAD2AABcC1sjC1nDAAD6C1rBC1qhAAEiAAD2AAAYAABwAABUAADmC3PXC2sdC1zNAAAEC2RLC12FAAAwC2CRC15VAACYC2BDC18BAABAC2AhC1_jAAHcAABwAAEYAAA-C2QhC2NDC2GJAAAOC2MjC2JBAACWC2LVAACYAAAkAABwC2PVAACYAAA-AADKC2rVC2oDC2VJAAAOC2fRC2ejC2ZBAABAC2bFAACKC2dhAAHcAACQAABwC2nhC2mjC2jBAACWC2lFAACKAABcAABwAADKC2qFAACKAAC6AAC8C3KNC3JbC2wDAAAyC24FC2zLAAAwC21JAAEcC23VAAEGAAA8C3IVC3BRC28BAAAuC2-JAAEcC3ALAABQAAAAC3HhC3GBC3FjAAIwAABwAAAYAADKAAA-AAEoC3OJC3NbAAEcAAEoAADmAAE8C5ujC33lC3UJAACOC30dC3zDC3qFC3ZNAAAEC3pXC3cVAAFQC3ihC3fBAACWC3hRAACSAAAeC3oBC3nLC3mRAADyAAD2AAA8AACoAABUC3yLC3xVC3uNAAAEC3wXAACYAABUAABqAADsAACIC32NAAAIAADmC47hC46XC45DC4gFC4LLC4EdC3_RAAIKC4BbAABgC4DBAACWAAAeC4GJAAAAC4KNC4JbAABgAAEoAADmC4XVC4SdC4PRAADaC4RBAACWAAAeC4UBAACWC4WRAADaAAAeC4fNC4eJC4bRAADcC4dBAACWAAAeAAA8AAC8C4uJC4rRC4kdAACMC4mNAADcC4qLC4pVAAB4AABqAAASC4tBAACWAAAeC44LC4zdC4yVAACYAABqC43NC42VAABQAABqAADmAADsAACIAAE8C5tRC5sBC5rXC5qDC5NdC5CJAACsC5ILC5FFAADyC5HVAACYAABqC5MFC5LVAAAkAAA8AADsC5dJC5WFC5RLAAAAC5TNAADSC5VVAAAkAAC8C5YNAADSC5cLC5bVAADAAABqAAASC5pNC5kFC5hLAADgC5jVAAAkAAA8C5oLC5nVAABQAABqAADsAADmAACIAAE8AACoAADKAABwC-PHC8snC8rJC7cNC59DC52lAAAGC54dAABWC56jAAIcC58bAAAyAADGC6tFC6ILC6BjAAG8C6DlAAASC6FdAAACC6HbAAEmAADGC6sVC6bXC6MdAABoC6OlAAFwC6QbAAEkC6WhC6TBAACoC6VRAAHAAAAYC6aBC6ZRAAAkAADCAAEeC6hhC6eBAACoC6gRAAHAAAAYC6njC6kbAAB8C6mdAAGEAAA0C6rRC6qBAAAkAACWAAC2AAAmC67jC6wbAAB8C6ydAAGEC66XC61lAADqC65VC64LAABQAABmAAA-AAA0C7PBC7IlC6_hAACoC7HRC7CXAAAaC7GLC7FVAAAWAAA-AABmAAC2C7OXC7NVC7MLAABQAABmAAA-AADMC7bhC7aLC7ZVC7YRC7VXAABQC7XlAAC0AADMAAAYAAA-AABmAACWC78jC7fDAAIcC7xFC7iLAAG8C7wVC7vXC7mdAABoC7sRC7plAAFwC7rbAAB8AADeC7ubAAB8AADeAABSAAAmC77LC70bAAB8C76dC75XC74VAAG-AAA-AABSAADeAABmC8qlC8pXC8EBC8BRAAAaC8DhAACoAAC2C8QFC8HVAAFwC8PLC8KDAAAAC8ORC8NhAACSAACWAAAYAAAmC8eRC8ThAACSC8dDC8cLC8bVC8YbAAAyC8adAAG0AADeAAEKAAEMAACWC8oDC8nLC8mVC8jbAAAyC8ldAAG0AADeAAAkAAEUAAAYAABSAADkAAAqC-OJC9xNC84DC8xlAAAGC83XC80dAABWC82bAAAyAAEoAAE8C9wjC87lAADqC9ZhC9YXC9PLC9GdC9BBAAIuC9DVAABQC9FFAAACAAA-C9IVAABQC9OFC9LBAAEuC9NRAADcAAAYAAA-C9XFC9WVC9TBAAEsC9VRAADcAAAYAAAmAABmAAE8C9vXC9uRC9pFC9idC9fLAAACC9hVAACKAAAmC9obC9lLAAEmC9nVAAEkAAAmAAEoC9tVC9sLAABQAABmAAA-AADKAAE8AABwC-NlC-MdC-LjC92DAAD6C-KXC99BC96RAAAaC98hAAEiAAD2C-FFC-ALAAH6C-ERC-DhAACSAABuAAAYC-JLC-IVAAG6AAA-AABmAABSAABwAAAKAAAMAAAqDCPJDAKNDAJDC_GFC-VLAAAAC-tjC-YlAADqC-inC-hVC-cXAABEC-ebAAB8C-gdAAGEAAA0AAAmC-sXC-nRC-mVAABEAAAmC-rhC-qVAABEAAAmAADKAAE8C-7hC-2lC-1VC-yBAAF6C-0RAAGyAAAeAAAmC-6XC-5VAABEAAAmAADMC_FRC_EBC-_XAADSC_DnC_CVAAAkAAAmAABwAACuAAC2DAIVC_njC_KlAADqC_cnC_bLC_OdAAGEC_WBC_RRAADAC_TbAAB8C_VXAABQAAA0C_YXAABQC_abAAB8AAA0AAAwC_mXC_hRC_gLAABQAAAwC_lhC_kLAABQAAAwAADKAAE8C_9BC_wXC_rRAADSC_vhC_uLAABQAAAwAAC2C_8lC_zbAAGGC_7dC_2hAAF6C_6RC_5LAADAAAAwAAC2AAA0AADMDAHhDAGLDABXAABQDAFlDAERAAC0AAAeAADMAAAwAACuAABqAACIDBcnDBbDDA8LDA7XDAmhDAZBDASFAAAADAYVDAVjAACWDAXlAAGwAADkAABqDAlRDAcdAAHgDAijDAfVAAB4DAhFAAAAAABqDAklAACSAADkAAAeDAyjDAvVDAqdAAG-DAslAAG6DAubAAB8AADeDAxFAAAAAABqDA6BDA5RDA2FAAAADA4VAADAAABqAAC2AACuAABSDBaFDBZVDBYXDBFjDBCdAAHuDBEbAAB8AADeDBThDBMBDBJdAAHiDBLlAAFMAADkDBSRDBPdAAHgDBRlAACSAADkAAAeDBXRDBWBAAAkAACuAAC2AABSAAAmAAAwAACIDCOXDB7LDBuhDBtjDBsdDBrDDBmVDBllAAG6AAAMDBoBAACWDBqFAAAAAABqAACIAAAKAABwDB6RDB5BDB4DDB3dDB0VAADADB2FAAAAAABqAAAKAACIAACoAAD2DCNFDCMVDCHhDCGjDCFdDCEDDCDlAAFQAAAMAACIAAAKAABwDCLRDCKBAAAkAACoAAD2AAAmAAAwAABSAAAqDKYlDKXbDFidDEJJDCWjAADGDDSDDC3hDCaNAABKDCyXDCdBAAEeDCfRAACSDCpVDCiFAAA4DCkLAAA6DCoPDCnHAAAOAAAeAAEUDCxFDCwHDCtPAAAODCvLAAAAAAAmAAAeAAAkDC2PDC1nAACAAABwAABSDDRnDC6NAABKDC8PAACADDQXDDHVDDAFAAA4DDEBDDDRAACmAAC2DDGLAAA6AAEMDDLBDDKRAACmAAC2DDPFDDOLAAAAAAAmAAEKAABSAABwDEInDDVPAACADEHHDDyhDDpFDDgVDDbXAABoDDdRAADEDDfBAACoAAAYDDiBAACoDDkNAABKDDoXDDnRAACSAAAYAABSDDxLDDuRDDtVAAHQAAA-DDwBAACoAAAYAABmDD-FDD7XDD2VAABoDD6BDD5RAAAcAAC2AACWDD9NAABKAABSDEGLDEFVDECNAABKDEEXAAA6AABSAAA-AABmAACIAABwDFhPDFenDENNAAAKDFdXDE0VDEdFDEYhDETRAACSDEVBAAFMDEXHAABoAAAeDEaHAABoDEcDAAA4AACIDEpRDEghAACSDEiLAAFyDEoDDElBAACmDEnjAADGAAEuAAAADErLAAFyDEzBDEyDDEvhAAEeDExjAADGAAC2AAAAAABcDFIRDE3hAACSDFBHDE6jAADGDE8BAAAcDFAFDE_LAAAwAAA8AAEKDFHDDFEjAADGDFGBAACmAACuAACIDFWDDFLjAADGDFVhDFOBAAEeDFUFDFTHDFSLAAAwAAA8AAAeAAAkAAC2DFcFDFbHDFaLAAAwAAA8AACIAAA-AABUDFgjAADGAABwAAAqDIWNDIVXDHIVDGVRDFohAACSDGCHDF1nDFsPAAAMDFuFAAFwDF0JDFxDAAIiDFzLAABQAABmAAAqDF9PDF4BAAAuDF8DDF7jAAIgAABwAABuDGBJDGAjAADqAABwAAAqDGUDDGLJDGGLAABQDGIjAADqDGKBAADSAACuDGNLAABQDGTFDGQjAAFQDGSBAAAkAACuAADsAACIDGrjDGYJAADqDGiDDGbFAAFQDGhPDGeHAAIgDGgLAABQAADsAAAqDGqPDGpHDGmFAAEGDGoLAABQAAAAAACIAAAqDHHhDG4BDG3nDGwHAACoDGyLAABQDG0FAAFMDG2PAAAMAAAwAABwDHGHDG9PDG8nAAAMAABwDHFJDHEDDHBFAABEDHDLAABQAAEUAAAYAAAqAAAeAAC2DH0HDHbPDHMnAAAMDHajDHPDAAIgDHVBDHShAAGuDHURAAAuAAD2DHZRDHYhAACSAABuAAAYAABwDHzJDHejAADqDHiDDHhnAAIiAABwDHyFDHrhDHqLDHnBAACQDHpRAACSAAAYAAAmDHxnDHwBDHvLAAASAAAmAACWAABwAAA-AAAqDIUFDITDDIEJDH5jAADqDH_BDH8hAAF6DH-RAADSAAC2DIDhDICRAACSAAAeAACuDISLDIHjAACUDINhDIMPDILnAAAMAABwAAAqDIRBDIQRAADgAAC2AACuAAA8AACIAABqAAAiDKWJDKVXDJgLDI5nDIoHDIhFDIejAAGWDIgPAAAwAAAEDInPDIkVAAFyDImDAAAOAAA-AAAEDI4DDI1VDIsjAAG6DIyBDIvhAAGwDIxRAADAAAC2DI0PAAFyAAAEDI3FAAAAAABqAACIDJfjDJKhDI9VAAG6DJJPDJEDDJBFAAAADJDHAAAOAABqDJIFDJHHAAAwAACIAAA-AAAEDJUDDJTPDJOFAAAADJQVAAG6DJSHAAAOAABqAAAEDJeHDJdPDJcBDJZVAAG6DJbFAAAwAAA-AABuAAAEAACIAABwDKUVDKNFDJ4nDJlHAAFwDJvRDJohAACSDJqBAAAkDJujDJtDAAFQAACIAACuDJ3BDJ2DDJzjAAFQDJ1hAAFMAAC2AACIAAAeDKEhDKDPDKCjDJ9DAAFQDJ_BAAFMDKBRAACSAAAYAABwAAAEDKIDDKHjAAFQAABwDKMBDKLRAAAkAAD2AABuDKTPDKSDDKRHAAAOAAACAABkAAAEAADwAAAiAADuAABaDOENDODXDOCjDMlhDLaJDK_DDKgRAADcDKuFDKjLAAAADKlVAABEDKtPDKonAAGeDKqBAACWDKsHAAAOAAAeAAAmDK8HDKxnAAIcDK7bDK0BAACWDK6VDK3LAABQDK5PAAAOAAEUAAAkAABaDK-BAACWAAAeDLZbDLCRAADcDLYBDLPFDLGdAABKDLOHDLJLAAEuDLLPAAEqDLNVAAEsAAAmAACIDLXHDLSPAAEqDLWLDLVVAABQAAA-AABmAACIAAAYAABaDMkPDMHHDLyRDLfnAAHEDLpVDLiFAAEGDLobDLlLAABQDLnDAAEEAAAAAABaDLxbDLsDAAEEDLwFDLvLAAAwAAA8AAA-AABaDL4FDL1LAAAwDL3VAAEGAAA8DMADDL7BAACWDL_LDL-VAABQAAAkAABcDMGVDMFBDMELAABQAAAAAAAYAAA-DMjDDMWFDMPLDMMRAAFkDMOBAACWAAAeDMVVDMSRAADaDMUBAACWAAAeAAA8DMibDMfRDMadAABsDMeLDMdVAABQAABqAADsDMhBAACWAAAeAABaAACIAAAqDOBRDNUBDM9VDM0JDMrDAADSDMzHDMuPAAAuDMwLAABQDMyFAAAkAABmAACIDM8PDM3HAAAuDM5FAAAkDM7LAABQAADsAAAqDNLJDNADAADSDNKbDNFPDNEHAAAuAACIDNJFDNILAADgAAAmAAA-AABaDNTPDNOHAAAuDNSFDNRLAADgAAA8AABqAAAqDOADDNzFDNmJDNdnDNadAAGEDNcHAAIcAAEiDNlHDNgLAAAADNiVAABEDNkPAAAOAAAmAACoDNybDNxHDNsLDNrPAAAwAAAqDNwVDNvPAAEGAAAqAAA8AAEiAABaDN_VDN2LAABQDN-JDN9PDN6nAAGeDN8HAAAOAACoAAEQAAEWAAEOAAEgAAD4AAESAAD0DPuJDPtPDO8HDO7jDOKnAAGeDOmhDOlXDOaLDOPBAAEqDORDAAAODOZbDOYRDOVVAAB4DOXFAAAwAAA-AAAYAABaDOkVDOdDAAAODOjFDOgBAAEqDOiRAAF0AAAYAAC6AACeAAD0DO6RDOpDAAAODO5BDO4XDOzLDOybDOvFAAAwDOxVAAAsAAA-AABaDO3VDO2FAAAkAAC6AACeAAD0AABuAADKAAESDPsDDPrjDPqXDPXhDPKLDPDFAAAADPJVDPGRAAB4DPIBAACWAAAeAABqDPWVDPRFDPOBAACWDPQRAADaAAAeDPVdDPUnAAGeAAASAAACAACeDPpRDPoBDPfLDPcFAAAADPeVAADAAABqDPnVDPiFAAAkDPmbDPldAACmAAACAABaAACeAAEiAAD4AAD0AAESAACIAAAIAAH-"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1021
