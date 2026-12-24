module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1018

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [832, 1472, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [65], [130], [68], [258], [136], [132], [257], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨921, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1449, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542985, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2662, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨5270, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨45312, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨298134, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1692, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨41872, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨198144, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42252, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27139, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨245852, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57353, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201738, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨431104, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330240, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨360458, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395824, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨40969, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418608, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417797, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨41125, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨696325, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨26880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨553216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589884, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2405, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨29120, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨6252, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨58122, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549642, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25546, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨589968, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨4517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨594229, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430341, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24777, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨659717, ⟨[(0,6), (2,6), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548873, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427530, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333968, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨399520, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨630837, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630787, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨434227, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨696371, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨52236, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596048, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661600, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361996, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47187, ⟨[(0,6), (1,6), (1,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327760, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨543242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47205, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24677, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨789002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550156, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨606288, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594179, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3276, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2762, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨360592, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26060, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨659763, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4499, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨201123, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨25424, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨549776, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596070, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589990, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27289, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨606310, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237731, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789136, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327782, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨46085, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197891, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨242691, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨541529, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨660480, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594950, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24659, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨300128, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25952, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨237717, ⟨[(0,6), (2,6), (1,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201109, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201872, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨594992, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426042, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655418, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26211, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨655510, ⟨[(1,6), (2,6), (1,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542057, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540780, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42390, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697600, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨305408, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2505, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨330758, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨4668, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨396288, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365056, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨856576, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395782, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨295002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨242181, ⟨[(0,6), (2,6), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395525, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨5178, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27653, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨543756, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299600, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27817, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41107, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30729, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨30885, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨42400, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398528, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨393420, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨29036, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨53862, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330908, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨789516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196764, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨329312, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨399372, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨29379, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨50794, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨356752, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨352309, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨296554, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553989, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨357525, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨199264, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨1706, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330037, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨196778, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨199760, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨422156, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362144, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550563, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550304, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨661590, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393302, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨29018, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨659974, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221269, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨399510, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨202844, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨201228, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397916, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨3158, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨25942, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨419072, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨918793, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27699, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨592492, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297532, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨590757, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608768, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨297638, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789158, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592576, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697094, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨658118, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697859, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨658624, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656277, ⟨[(0,6), (2,6), (1,7), (4,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697136, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨673360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨657040, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨1331, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨656787, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674352, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨29801, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨248976, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330800, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨201376, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353542, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨632325, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨42645, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550549, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202858, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨789654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430640, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43456, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44229, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593094, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238858, ⟨[(1,6), (4,6), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329987, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨199882, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨248842, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52282, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238992, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198041, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨299622, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656649, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4774, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨54358, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197545, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨223913, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨238496, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248480, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656185, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658522, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296540, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591372, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248332, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199372, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨592988, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42298, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298042, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632112, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨591161, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨609328, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BS-ZAfNXAI2nAAFdAAAkAAHlAAFeADXNAAKPAABkABcHAAjFAAYhAAPjAABwAARLAAB8AATVAABIAAVJAACoAAXTAAEuAAAOAAajAABwAAcLAAB8AAiJAAfVAABIAAhTAABqAAA-AABWAA_DAAmJAAA8AAohAAD4AAwjAArVAADwAAtTAAA6AAvLAACqAAAOAA-LAA5BAA0RAABKAA2VAAB0AA4TAAA6AAA-AA7VAAB0AA9TAAA6AAA-AABWABJhABCJAACoABILABFVAAB0ABHTAAEuAAAwAAAAABbjABMVAADwABUBABPLAACqABTJABSTAABqAAAwAAAAABWLAACqABaJABZTAABqAAAwAAAAAADsACaLABxJABghAACoABqDABjFAAAAABlVAAB0ABnjAACqABpTAABqAAA-ABsVAAB0ABujAACqABwTAABqAAA-ABzjAACqACHhACGDAB3FAADYAB_BAB6RAADAAB8VAAB0AB-TAAEuAAA2ACFbACCTAAEuACEVAAB0AAA2AABgAAAGACZFACYfACLVAAB0ACTRACOBAAB2ACSDACRTAAAqAAA-AAAGACXBACWbAAC0AAGYAAH0AADKAAFUADGJACdhAACoACvjACuFAChDAAGAACtfACoBAClVAADwACnTAABqAAFuACqVAADwACsTAABqAAFuAABYAAB6ADFfADEDAC7BAC0RAAC8AC6FAC3VAAGUAC5TAABqAAA-AAB6ADDFAC-VAAGUADCRADBTAABqAAA-AAAeAAB6AAFyAADGADWDADVFADOjADLVAADwADNTAAGGAAAOADUhADRTAAEuADTVAADyAAAOAABWAAB6AAAGAGthAEojADbVAADwAD5FADeDAADsADgHAABwADqPADjJAACEADpfADmTAAEuADoLAACGAAAOAADCAD4fADtTAAEuADzBADyJADxLAABWAAFuAAAGAD3RAD2bAAAuAACQAAAKAAAEAEPLAD8PAACGAEOfAELDAEAHAAD4AEGRAEDBAADAAEFbAAAuAACQAEKBAEJbAACgAADMAAAQAENTAAEuAAAwAAAEAEVHAESDAAD4AEUTAAEuAAAwAEnfAEYTAAEuAEmDAEhRAEcBAADAAEgPAEfJAACEAAAOAAB6AElBAEkbAACgAAD6AAAQAAAwAAACAFKHAErDAAD4AFJLAFCFAEvJAAByAExPAAB6AFBfAE6bAE1RAAAuAE3BAABcAE5TAAEuAAAKAE8TAAEuAFARAE_BAABKAAD0AADUAAAEAFIJAFFVAAECAFHTAAEuAAAwAAGCAABmAGifAF1PAFOJAACEAF0LAFhFAFSDAADaAFabAFVRAAAuAFXBAABiAFZTAAEuAAAKAFgBAFdRAACKAFfTAAEuAADUAAD0AFrbAFkRAAAuAFqDAFnBAACgAFpVAACIAAAQAAGCAFzDAFyBAFvRAADAAFxTAAEuAADUAABgAAGCAABmAGhFAGObAF5RAAAuAGFDAF8VAADyAGELAF_BAACgAGBJAAAAAGDTAAEuAAAIAABmAGHTAAEuAGNBAGMLAGLJAACeAAAGAABmAAAKAGWDAGRVAADyAGVRAGUBAADAAACQAAGYAGYTAAEuAGgRAGfBAGeLAGdJAACMAAAGAABmAACQAACCAAFKAGsPAGrLAGmJAACEAGqDAGpFAADaAAF4AADCAABmAAAEAIRjAHKPAHJJAGyLAACGAG4FAG1VAADwAG3TAABGAAFWAG6VAADwAHIDAG9HAAAGAHHfAHCRAHBTAABGAAFWAHGBAHFTAABGAAFWAAAQAAACAADkAACwAIQfAHzHAHOFAABwAHkDAHZRAHSBAABKAHUbAAAuAHYLAHXJAAEGAACwAAC2AHjJAHcVAADwAHeLAAEGAHiBAHhTAAA6AAFWAAAQAACwAHmVAADwAHubAHtLAHqRAAAuAHsBAABcAAAQAADkAHyBAHxRAABKAAHQAAHSAIPDAH-FAH3VAADwAH5TAAGGAH9JAH8LAAAAAAFWAACwAIAVAADwAIOLAINJAIIRAIFBAADOAIHbAAAuAACQAIMBAILbAACkAADMAAAQAACwAAB6AAHuAAAEAI1LAI0JAIfPAIWVAACIAIaFAIZTAABGAAA-AIeDAIdTAABGAAA-AADsAItHAImVAIjFAABIAIlDAAE0AADsAIsTAIpDAAA6AIrFAAEcAADsAAA-AIzfAIyFAIxDAAAAAAHuAAFKAAAEAACwAABmAUUPANHHAI6NAABkAKULAI9VAACIAJVTAJAJAABGAJMlAJDfAAAoAJFjAACcAJHDAAA6AJJFAAB6AJLhAABUAADsAJUhAJPjAAHOAJRFAAB6AJTDAAA6AAGCAACwAJXFAAB6AKTDAJwfAJblAAAoAJnBAJebAABcAJgJAAAGAJidAAAYAJmhAJlRAABKAADUAACwAJpJAAAGAJrdAAAYAJvhAJujAAFyAAG8AACwAKGhAJzjAAFyAJ9RAJ2BAABKAJ4JAAAGAJ8bAJ7dAABsAAG8AABoAKFbAKAJAAAGAKEBAKDdAAFCAAG8AAAQAAEUAKIJAAAGAKSjAKNRAKMlAACcAACwAKRbAKQlAACcAACwAAGiAAA-AAAwAL-JAK1fAKYlAAAoAKadAAAYAKcDAAAGAKsFAKrjAKgVAABIAKiTAABGAKmBAKlhAAFUAAFWAKqbAKpRAAAuAAAKAAEIAABmAK0hAKzjAKwVAAEAAKyTAABGAAAwAABmAADeAK3DAAAGALhFALOjAK7hAAFUAK9VAABIALHBALARAABKALCTAABGALGbALFlAAFYAAFWAAGiALJTAABGALNbALMlAAFYAAFWAACgALQVAABIALSTAABGALghALbRALadALXbAABsALZBAABKAAGyAAG6ALfbALelAACaAABmAAEUAAA-AL1hALkTAABGALojALnVAAEAAAAwALwbALvdALsRAABsALuBAAFCAAAKAAG6AL0BALzRAABKAAGuAABoAL9jAL4TAABGAL8VAL7lAAEeAADkAAAwAADsAMilAMBfAAAoAMLjAMEFAAFYAMGVAAEeAMKTAMJDAAA6AAAAAAAOAMhhAMOTAABUAMgVAMRFAABIAMZBAMURAABKAMYbAMXdAAFCAAG6AAG4AMfbAMeRAMddAABsAAG6AAAMAABoAAAOAABWAM2dAMlfAAAYAM1hAM0jAMtDAMqTAAA6AMsVAABQAAAOAMzFAMwVAABIAMyTAAGOAAAOAAAAAABmAACwANGhANFjAM-VAM7FAABIAM9DAABQAAAAANETANBDAAA6ANDFAAGOAAAAAAAOAABmAACwAPJfANKlAAAoANMNAABkAOYJAN5LANQVAACIANSTAABGANoFANfBANWDAAAAANYbAABiANehANbRAACKANddAAAYAACAAAD4ANhDAAAAANnRANkbAAAuANmdAAAYAACUAAAKAN4jAN3DANwBANtRAADQANvhAABWAAIOAN2RANzbAAAuAN1dAAAYAACUAAAQAAAwAABwAN7dAAAYAOXjAOWFAODVAOADAAAsAOChAAEAAAD4AONbAOGRAAAuAOMBAOJhAAD8AOLDAAFAAAD4AAEMAOVBAOURAORhAAD-AOTDAADQAAD4AAD6AACUAAEQAABmAO-LAObdAAAYAO9hAOujAOtDAOmBAOhRAADSAOjbAADgAOlTAAHOAADUAOoTAAHOAOsRAOrbAAAuAACUAADuAAEwAO8FAOxVAACIAO3RAO0BAACKAO2bAAAuAACUAO7BAO6bAABiAAGYAAGaAABwAACwAPAdAAAYAPIhAPHjAPGFAPFDAADsAAEwAAEQAABmAACwAPLNAABkARlLAP4JAPZjAPQhAABWAPYDAPTFAAAAAPVVAACIAPXTAABGAAIOAAD4AP3FAPcDAAAAAPqBAPfRAACKAPhTAABGAPpbAPohAPlVAACIAPnlAACaAACYAAD4AAFmAP2bAPtVAACIAP1hAP0RAPxlAACaAPzTAABGAACYAAH6AAD4AABcAABwARIDAQhFAQOBAP9RAACKAP_TAAH8AQJhAQCVAACIAQEjAADsAQIbAQHdAAFEAAG8AAEUAQNbAQMdAAFEAAC-AAGiAQQTAAH8AQgbAQTVAACIAQbjAQWhAADsAQadAQZlAACcAACwAAC-AQfRAQedAABsAAG8AAH6AABcARHjAQkVAACIAQ4hAQvBAQoRAADSAQqTAAHOAQubAQtlAACcAAIMAABAAQ3bAQyTAAHOAQ2RAQ1lAACcAAIMAAAQAABcARGTARBBAQ8RAAAKARAbAQ_dAABCAAC-AABAARFbARElAACcAACwAABcAAIOAABwARklARLjAACcARZbARYhARXdARWFARRBAAFEARTRAABsARVTAABUAAAKAABwAADCAAD4ARjBAReRARdFAACKAABwARiTARhhAABUAAD4AAFmAABcAAEoASzJASmFASPDAR8jARrVAAAsARtlAAGKAR1BARwRAADQARyTAABGAR0hAADsAAFWAR7bAR4TAABGAR6hAADsAAFWAABcAR-VAAAsASGRASBBAADQASFbASEdAABsAAG6AABcASOBASJTAABGASNhASMlAACaAABmAAA-AAH6ASlhASSTAABGASgVASVjAAEAASbbASadASZlAACaAABmAAG6ASfBASeRAAAQAAFmAABcASkdASjlAACaAAFkAAFcAAD4ASydASxlASqhAACaASwjAStVAAEeASvTAABGAAIOAABwAAEkAAACAT_DATmFATJjAS4hAADsAS8VAS7lAAEeAACwATITATBBATAlAAEmAACwATHbATGRATFdAABsAAC-AAIcAABcAAAOATPVATOhATNlAAEaAABmAABWATbRATahATZdATYTATVBAAAKATXbAABsAABcAAAOAAG6AABWATlbATkBATjhATiTAThdAABCAAG6AAAOAABWAAH6AAEUAT-dAT9hAT8lATzBATsRAAHoATuTAABUATyVATxjAAEeAABwAAAOAT7jAT2VAAEeAT6RAT5TAABUAAAOAAAQAABwAAEkAAByAAACAUTlAUSdAURjAUEVAAEeAUQFAULRAUIBAAEyAUKbAABsAABcAUPbAUOBAABgAAHCAAIWAAAAAAEGAADCAAEoAZKHAV1fAUYlAAAoAV0NAUbdAAAYAU9JAUeDAAA8AUyFAUhLAAB8AUjVAABIAUxjAUmTAABqAUsBAUpRAABKAUrbAABcAAF-AUwbAUvRAAAuAAAKAAF8AACGAU0TAABqAU8VAU3LAAB0AU7hAU6jAAF0AACGAADaAAAwAVjLAVAFAAB8AVSDAVDTAAA6AVFVAAB0AVRjAVMBAVJRAABKAVLbAABcAADWAVQRAVPbAAAuAAHYAAAQAAG-AVijAVVVAAB0AVdBAVYRAABKAVcTAVbhAAFsAACEAAAwAVhTAVghAAFsAACEAAAwAAEKAVzjAVyhAVrVAVoFAABIAVqDAABQAAAAAVxTAVuDAAA6AVwFAAGOAAAAAAAOAACEAACGAAH4AW_NAWYJAWBLAV6FAAB8AV8VAAB0AV-TAABqAWADAAA8AAAwAWXjAWOFAWFDAAA8AWHhAAGMAWJlAAFYAWLVAABIAWNTAABqAAF6AWQDAAA8AWWhAWTVAAF0AWVTAABqAAAwAADaAACGAWsLAWbFAAB8AWrhAWkjAWfVAAB0AWhTAAFsAWjDAAHaAAAwAWmVAAB0AWqTAWpDAAA6AAEKAAG-AACEAW-jAW9hAW0FAWxVAABIAWzTAAGOAAAOAW4VAW3DAABQAAAAAW8TAW7DAAA6AAAAAAAOAACEAACGAZJlAZIdAX1jAXEFAAFYAXGVAAEeAXcBAXRTAXKDAAA6AXMhAABUAXQJAXPLAABaAADaAACEAXTRAABKAXVbAAFCAXbJAXaLAXZhAABWAAGiAAFGAAA4AXqTAXjLAXgJAABaAXihAABUAACEAXpbAXmDAAA6AXoRAABsAAAQAABiAX0RAXtbAABsAXzJAXyhAXxLAABWAABiAAHUAAHWAAAQAYbbAX4BAAFCAYETAX7DAAA6AX9hAABUAYDFAYCJAYBLAAEcAACGAACEAADsAYQVAYHFAABIAYJRAABsAYPJAYOLAYNDAAE0AAAKAACGAAG2AYaJAYTRAABsAYZFAYYDAYXLAAAAAACGAAAKAAAQAAG-AY3hAYeTAABUAYqVAYhFAABIAYpBAYkRAABKAYoJAYnLAAHMAACGAAA4AABoAY2RAYtBAABKAY1JAY0FAYzDAYyLAAAAAACGAAGyAABoAAG-AAEUAZHJAZGLAY_TAY8DAAA6AY-FAAEcAADsAZFVAZCDAAE0AZEFAABIAADsAAA-AACGAACEAAAEAAA0AbOfAZNlAAAoAbNNAakJAZ7LAZSVAAB0AZUTAABqAZqFAZhBAZYbAAC0AZaDAAAAAZghAZdRAAB2AZfdAAAYAACAAAD4AZjDAAAAAZpRAZmbAAAuAZodAAAYAACUAAAKAZ6jAZ5DAZyBAZvbAACuAZxhAABWAAIOAZ4RAZ1bAAAuAZ3dAAAYAACUAAAQAAAwAABwAajFAaODAZ_VAAGUAaHBAaCbAACuAaERAAC8AaGdAAAYAAF-AaNRAaKdAAAYAaMbAAAuAACUAAAeAaQTAABqAaiVAaZBAaUbAADmAaYhAaXjAAF0AACGAAD4AahhAagRAadbAAAuAafdAAAYAACUAAAKAAD4AAFuAAB6AbELAanVAAB0Aa9FAa8DAarTAAAqAazRAaubAAAuAayhAaxjAADsAAG-AACEAa7jAa6BAa3bAAC0Aa5dAAAYAADWAAAIAAG-AAAGAbDjAbCTAbBhAAFsAACEAAA2AABwAbMFAbLjAbKDAbJhAADsAACEAAAGAACGAAB6AAH4AdUNAchJAb0LAbTVAAB0AbtFAbWDAAAAAbshAbZTAABqAbjBAbcRAAB2AbibAbfjAABWAbhlAACwAACYAAFmAbrbAbmjAABWAbqRAbplAACwAACYAAAKAABcAAD4AbzjAbwTAABqAbyhAABWAAIOAABwAcgjAcJhAb4VAAF0AcAbAb_FAb8DAADsAb-TAABqAAFuAAB6AcIRAcHBAcEDAAC8AcGTAABqAAFuAABcAAFGAcfDAceFAcNVAAGUAcXBAcQRAAC8AcWbAcTTAABqAcVlAAGCAAF6AAFGAcdbAcaTAABqAcclAAGCAAF6AABcAAB6AAD4AACGAdLLAdKhAc3jAcmTAAFsAcubAcpVAAB0ActFAcsDAADsAAAGAAA2Ac2RAc1BAcyFAAB2Ac0VAAB0AAA2AABcAAA4AdJFAc6VAAB0AdABAc_DAc-TAAAqAAG-AAAGAdIRAdHbAdGDAdFTAAAqAAG-AAAGAABcAAH6AABwAACEAdTjAdShAdRDAdQFAADsAAB6AAAGAACEAACGAfMlAfLdAeejAdxhAdaVAAEeAdqFAddDAADsAdpJAdgLAABWAdmRAdjBAAEyAdlTAABUAAFuAdoTAABUAAFuAAAGAdsTAABUAdwJAdvLAABWAAB6AAA2AeJbAeAFAd1BAABgAd_DAd4VAAEeAd-JAd7LAAAAAd9RAABsAAAeAACEAAD4AeIJAeDVAAEeAeHTAeGLAABaAAB6AAIOAACEAedDAeSFAeNTAAEmAeRRAeQBAAEyAABcAAGiAeUVAAEeAecLAebTAeaBAeZJAABaAACEAABcAAIOAAB6AAD4AfChAfBFAeuDAejVAAEaAepRAemBAAHoAeobAABsAABcAetBAesbAAHSAAEUAAH6AfAJAe_LAe4BAezRAAFwAe1VAAHMAe3bAAFiAAEUAe6TAABUAe-RAe9bAABsAABcAAAKAACGAAAGAABwAfKJAfJDAfIFAfHLAAAAAACGAABwAAD4AACEAAAEAAA0A0rVAiqTAghHAfSFAABIAfUDAAA6AgOLAfnjAfYPAACIAfanAADwAfiNAfdlAABmAffJAAAOAfhhAAA-AACEAfkJAAAOAfmhAAA-AACEAfpJAAAOAgNhAfylAftfAAEgAfvnAAEiAfxPAACIAAEKAgMNAf5dAf2nAAEOAf4PAACIAAEKAgDRAf8BAABKAgCbAf_PAACIAgBnAAEuAAEKAABgAgLbAgKBAgHPAACIAgJnAAEuAAEKAAEyAABsAAGCAADsAgYjAgRnAADwAgThAAA-AgXJAgWPAABGAADaAAAAAgghAgfJAgcnAAEuAgePAABGAACGAAAAAADsAg9PAgsnAgljAADwAgnhAAEuAgpLAACIAgrJAABGAABWAguLAACIAgwJAABGAg4jAgzhAAA-Ag3DAg2FAAAwAAByAAD4Ag8FAg7DAAAwAAEGAABwAhznAhAhAAEuAhafAhDjAADwAhRFAhGDAAAwAhQLAhNNAhKdAABMAhMJAAAOAAAGAhPJAAAOAAAGAAFyAhZLAhWNAhVJAAAOAAFUAhYJAAAOAAFUAAB6AhqlAhdjAADwAhlFAhgDAAAwAhkJAhjLAAAOAAFyAAAGAhpLAhoJAAAOAAFUAAB6AhyNAhtjAADwAhxLAhwJAAAOAADKAADGAAA0AiLNAiCLAh3JAAAOAiBhAh6lAAFWAiADAh9FAAAwAh_jAAA-AABwAAAGAACEAiKjAiFhAAA-AiJDAiIFAAAwAAB6AAD4AACGAiplAiodAifjAiQhAAA-AieJAiTLAAAOAidFAiaBAiXRAAAQAiZDAAAwAAD4AicDAAAwAAD4AAB6AACEAinFAiiDAAAwAimJAilLAAAOAACGAAAGAABwAAAaAAH4ArIRAl1nAiujAADwAkALAjPFAiyHAABIAi0PAACIAjKNAi3dAAEOAjDJAi6hAAECAi8BAAAQAjAfAi_lAAD2AABUAjCDAAAAAACWAjJfAjGBAAAQAjIbAAAuAADcAAASAjOJAjNDAAAAAADIAABqAjRPAACIAjzNAjUdAAEOAjohAjXJAAECAjnfAjgDAjbBAADAAjdHAAD4AjfbAAAuAADcAjibAAAuAjmBAjlHAABKAAAGAABCAAASAjsfAjrlAAD2AABUAjyHAjxDAjwJAAE0AAASAADsAAIQAj7HAj6JAj3DAAE0Aj5hAAECAADsAABqAj_hAj-JAAECAABqAAISAlEFAklhAkEDAADyAkGHAABIAkUJAkJPAACEAkTNAkMdAAC-AkSfAkPBAAAQAkRbAAAuAABCAACWAADIAkefAkdNAkcPAkZdAAAEAkblAAA0AABaAAAGAABqAkkNAkjPAkidAAAaAACWAAAGAABqAlDNAksPAkpdAAAaAkrlAAH4AABUAkuHAABIAk6fAkxbAAAuAk5JAk0BAAAQAk4DAk3dAAH-AAICAAFyAABWAlClAlBdAk-bAABuAlABAAAQAABcAAIGAABUAAFsAloNAlRPAlIlAAH4AlQJAlLdAAAaAlPDAlOhAACEAABUAAEmAABaAlnHAlgDAlVhAAD4AlfJAlcfAlZbAAAuAlblAAEoAABUAlelAAEwAABUAABWAlmlAllJAlkhAACwAADsAAAAAAEmAAB6Al0lAlzhAlyDAltHAAD4AlxPAlwJAACEAABqAAB6AAAqAAFsAABmAoDPAmmHAl5LAACIAmPJAl8FAABIAl-DAAAGAmGhAmBjAAEAAmFNAmElAACwAAEmAAAqAmONAmNlAmKfAAA0AmMjAAFIAADsAABUAAAqAmlNAmajAmTlAAFIAmVFAABIAmZhAmYDAABQAAAAAABUAmcFAABIAmkdAmffAAAEAmhBAABKAmjbAAB4AABoAAHGAABqAncDAmpLAACIAm1JAmsFAAAsAm0jAmvhAAEAAmzNAmylAAFIAABUAAGeAABwAnPjAnKhAm5BAADoAnJNAnCfAm9lAAA0Am_bAAAuAnBdAAAEAACUAnIbAnFlAAFIAnHFAADsAAGgAABcAABqAnONAnNlAAFIAABUAABqAnbNAnadAnTfAAAEAnZFAnWbAAB4AnYBAAAQAABcAABwAAHGAABqAoClAoBdAnqNAnhfAAAEAnjjAAFIAnlLAACIAnpJAnohAACwAAD4AAEGAnsLAACIAoAFAn1jAnwbAAGYAnyBAAAQAn0fAABSAABcAn_JAn-hAn5bAAFgAn7BAAAQAn9fAADKAABcAAD4AABqAAAqAACyAAC4AqZNApkHAojfAoIFAABIAoOlAoLLAAD2AoNjAABSAACGAoiJAoZDAoSbAAAuAoULAAE0AoYhAoXjAABQAACGAABUAohLAocbAAAuAoghAofjAABWAAEmAABUAAGqAADiApLJAo4LAonDAAE0AopBAABKAozhAosjAABWAouFAABIAoybAoxlAACwAAEmAABoAo3bAo2dAAD6AAGmAACgAo6FAABIApKjApFDAo-hAABQApEdApBbAAGEApDBAABKAABiAAGmApJlApIhAACwAADaAAGoAACGApjhApOFAABIApajApRDAABQApZLApYdApVbAAD6ApXBAABKAAFAAAASAAAAApiLAphdApeBAABKApgbAAD6AABoAAASAACGAACEAqSDAp5JApwFAppLAAAAApvjApshAADsApulAAGCAABUAACGAp4LAp3jAp0lAABmAp2hAABWAABUAABwAAB6AqRhAqGjAqFlAqEdAp_bAAGYAqBLAABmAqDFAADsAAB6AAAcAADiAqQLAqPdAqOFAqLbAAD6AqNlAADkAADiAABwAAAcAACGAACEAqYJAqXhAqWlAACwAAC4AAD4AAAGAqtHAqsJAqdFAABIAqlLAqgDAAE0AqkhAqjjAABWAAGwAAGsAqrjAqqhAqpDAABQAAAqAAGsAACGAABqArHDArGhArFdArElAq5jAq0BAADoAq2bAAGYAq4fAABSAABcArDFAq8bAAHQAq-BAAAQArCJArBLAAAAAACGAABqAABwAAH4AAAaAAGsAADIAtkPArLLAACIAsnJArwDArXhArQjAAEAArSHAAAGArUnAACEArWFAAAsAABwArnNArmlArbfAAA0ArdnAAH4ArfFAAAsArhHAAAGArldArkjAAFIAABwAAGmAABUArpFAAAsArvjArsHAAAGArunAADwAAGeAAFsAsOhAr9NAr0lAACwAr2nAACEAr8HAr5FAABIAr7jAAEAAAEmAAC4AsNFAsAHAABIAsCnAACEAsMdAsLlAsGfAADKAsKBAsJbAAFqAAFmAAAKAAC4AACyAAAqAsmlAsdNAsSnAAH4AscHAsVfAAA0AsbbAsYFAABIAsajAAFIAADsAAGiAAD4AslFAsgHAABIAsknAsjjAADwAAFsAAD4AAAqAABUAtjNAtGlAsrjAAFIAstnAAH4As5HAswfAAA0As4bAs3hAs0DAAHuAs2FAABIAAAAAABWAAG4AtFdAs8fAAAEAtEDAtDBAtChAtBbAAHSAAG4AABWAAIIAAEGAAHGAtijAtJnAADwAtRHAtQhAtNDAABQAtPFAABIAAAAAABUAthDAtghAtbfAtWdAAAEAtaBAtZbAADqAABsAAAiAtfBAteFAADsAAGgAAAmAABUAAC4AABaAABqAxenAuzHAtoFAABIAuCDAtrhAAD4At1JAtujAADwAtwLAAE0At0NAtzlAAEwAABUAAFsAuBlAt4jAADwAuALAt_NAt8dAAEOAt-fAAD2AAASAABqAABWAABUAuyBAubNAuSLAuHdAAEOAuJjAADwAuRlAuMfAAD2AuQJAuPhAACwAADsAAASAAEmAuUjAADwAualAuZJAuYhAACwAADsAAAAAAEmAunfAuejAADwAumLAuhbAABcAulJAukhAAECAADsAABqAAAqAuxlAuwJAuvLAuubAutdAACUAAAEAAHgAAAqAABqAAA0AAAKAwtNAvwfAvLLAu4dAABMAu6lAAD2AvEBAvDhAvCbAu_DAACgAvBJAAECAAAGAABsAABUAvKDAvJJAvIhAAECAABUAAAIAAAKAvNjAADwAvjhAvaJAvZFAvSDAADyAvYBAvVbAADmAvXdAAC-AABsAAAKAAB6AviFAvhBAvebAADmAvgDAADyAAAGAAAIAAB6AvvBAvuFAvtJAvobAADmAvsDAvrdAAH-AABsAAFyAABWAAB6AAIAAwcJAwBhAv0LAAECAv2lAACwAwAFAv_bAv6DAADyAv-BAv9dAAC-AACWAAAKAAEWAAB6AwDjAADwAwVDAwMLAwHFAAAAAwLlAwKdAAEOAAIQAABUAwUBAwTlAwSdAwRbAAD0AAIEAAIGAABUAAIAAwblAwadAwZLAAEOAAFyAACWAABUAwsDAwfjAADwAwjLAwidAAEOAAASAwrlAwqhAwpBAwoFAADyAAB6AAAIAABWAABaAAAGAxFfAxEBAwxjAADwAw7hAw6DAw1FAADyAw5LAw4JAAECAABqAAB6AADIAxDFAxCJAxBDAxALAAAAAAFsAADIAABqAAISAAEYAxdDAxclAxbbAxSFAxRJAxMhAADyAxOjAADwAxQLAAAAAAFsAABqAxaLAxZJAxWhAAECAxYjAADwAAISAABqAAB6AAHgAAA0AADIAz2JAzBNAycDAyHLAxwlAxlfAAD2AxnhAACwAxpFAAAAAxrHAAE0AxvdAxujAABmAABwAAGmAxyHAAE0Ax-dAx1fAABMAx3FAAAAAx9jAx8bAx7BAAD0AAAmAAEWAABwAyGhAyFBAyCFAAAAAyEjAABWAABwAAAiAABUAybjAyOhAyLHAABQAyNFAADsAAB6AyalAyRFAAGCAyTfAABSAyZbAyYBAyXdAAD0AAGmAAGkAAGiAABUAACGAy6HAyxlAymfAyhLAAD2AyjFAABIAylhAACwAADaAyohAACwAywbAyrFAABIAyvLAyujAABmAADsAADaAAGiAyzFAABIAy5hAy4LAy3jAABWAAEmAAGqAABUAzAhAy_dAy-lAACwAAC4AACyAAD4AzdHAzchAzVjAzGDAABQAzMfAzJFAABIAzLLAABWAAAqAzUlAzTdAzQFAABIAzSLAABWAAAqAAAEAAA0AzbLAzYDAAE0AzaFAABIAAGwAACGAAGsAz1DAz0dAzzlAzyhAzrjAzqBAzlbAAHSAznFAADsAzpLAABWAAB6AAEYAzxFAzwBAzvLAAAAAACGAAEYAABwAAGsAAH4AAAaAADIA0qdA0plA0WHA0DfAz8FAABIA0ALAz_NAABMAABqA0CjAABSAACGA0VbA0GFAABIA0OLA0NNA0KjAABmA0MBAAHIAAG2AABqA0UDA0ThA0SBAAHSAAAMAACEAAAAAAA4A0oDA0nhA0mBA0fjA0cbAAHSA0efAABSAAA4A0lLA0kNA0jFAADkAABwAABqAACGAAAIAACEAAAGAADiAAAcBKvTA_kRA5RnA0whAAEuA3cJA0zPAABGA1xHA02DAAA6A1OFA05LAAEcA1DfA08jAABwA1CNA0_bAAAuA1BlAAE8AAEeAAB0A1FjAABwA1NlA1MdA1JBAABKA1LbAABuAADgAAAWAADGA1wlA1bfA1SbAAAuA1UNAAE8A1WBAABKA1aLA1ZjAAHeAADsAAB0A1ndA1eBAABKA1gbAABuA1mLA1lNA1kjAABmAADsAAHiAABiA1pBAABKA1vLA1uNA1tjAABmAADsAAAEAAAWAAEaA2pfA2WNA2RjA2ILA13bAAAuA15lAABmA2BDA18FAAAAA1-BAAAKA2AdAAE2AAE4A2DdAAE2A2HBA2GFAAAMAAEaAAHSA2QFA2LbAAAuA2NBAACSA2PdAAE2AAE-AAB6A2TdAAE2A2VlAAE8AAEeA2oFA2jjA2aBAACSA2cbAAAuA2iLA2fDAAAAA2hlAAHeAAHuAAB0A2nLA2mDAAAAAAHqAAB0AADEA3LFA2-LA2tDAAAAA29lA20dA2xbAABuA2zBAAAMAABcA22BAAAMA28NA27bA26jAABmAAHsAABOAAAEAABYA3KlA3JdA3CbAABuA3IBA3FDAAAKA3HjAACSAAFyAABcAAAWAAGQA3bNA3adA3ZLA3QjAAG6A3YlA3TbAABuA3XBA3WDAAAKAADsAABcAAEeAAB6AACmAADEA4UDA35jA3gFAAGGA3iHAAA6A3yPA3vNA3mdAAAaA3olAAH4A3qBAAAKA3ubA3tLAACGAAHMAAE4A3xLAACGAAB0A34LA33NA32lAABmAAFQAADEAAB6A4TNA4APA39dAAAaA3_lAAH4AAEeA4CHAAA6A4KfA4JFA4ILA4HlAAH2AAEeAABWAAFUA4SlA4RdA4OBAAAKA4QbAABuAABcAAHKAADKAAF0A4-lA4pNA4YPAAH4A4oHA4fjA4cFAABwA4eLAABmAAAAA4nLA4mFA4jdAAEQA4lfAAEkAAHKAADsAABWAAAGA49jA48FA4tHAABwA4vBAACSA41bA4yfAAAuA40dAABuAADCA47dA46PA45LAACGAAB0AAAGAAD0AAGUAAF0A5QNA5PLA5OFA5HHA5EdAAEQA5GjAABwAAEeA5NPA5KdAAAaA5MjAACGAAEeAAAGAAEaAAHMAACwA7zPA6GHA5VJAABGA5tLA5YFAAB6A5aDAAA6A5ijA5dhAAHOA5hNA5glAABmAAEaAAGUA5sNA5rdA5mfAAAEA5oBAABKA5qbAAB4AABoAAHAAAGUA6FNA5wDAAA6A5-dA5zfAAAEA51BAABKA53bAAB4A59jA58FA57hAAGOAACgAAAAAACkA6EhA6DjA6CFAAGOAAAAAAHAAAIeAAB0A6IJAABGA7aFA6pLA6MDAAH8A6kNA6ZfA6WjA6RlAAA0A6TbAAAuA6VhAAHOAAD4A6YdAAAEAAHAA6bBAACKA6jbA6ihA6fjAAHOA6hdAAB4AAHAAAD4AABcA6ohA6njAAHOAAIKAAD4A7NjA7AhA61fA6uBAAEqA60NA6xbAAAuA6zdAAAEAACUAAB0A63DAADsA6_NA66BAAEqA6-bA69dAAB4AAHwAABcAAB0A7MNA7LdA7EfAAAEA7KDA7HBAAAKA7JbAAB4AABcAAD4AAIeAAB0A7ZNA7YDA7XdA7SfAAAEA7UBAAAKA7WbAAB4AABcAAHAAAEGAAB0A7sNA7rdA7qlA7ffAAAEA7pjA7iLAABmA7oDA7lBAAAKA7nbAAB4AABcAAAAAABwAAFSAAE6A7yhA7xjA7wLAAHOAAB0AABwAAIUA-dNA9UHA8ZfA74DAAA6A8IJA77lAAE8A79dAAE2A8HjA8ABAABKA8EFA8DLAAEcAAAgA8GbAAAuAAE4AAEeA8SFA8NjA8MhAAGOAACEA8RLA8QdAAACAAHAAACGA8YhA8XjA8WlAAEgAAHcAAEKAACEA8_LA8sJA8dFAAEcA8ljA8gDAAA6A8ihAABWA8klAABmAAEaA8nDAAA6A8rhA8qlAACwAAEeAADsA8uDAAA6A86FA85hA8yjAAGOA80BAABKA84bA83dAAFMAAHAAAFAAACEA8-lA89jAABmAAEKAAAyA9TjA9CDAAA6A9OJA9NdA9IFA9HlAAGSAAGQA9MhA9LlAACwAAGQAADaAAAWA9ShA9RFAAGOAAAAAACEAACGA-WFA9vLA9mJA9flA9afAAE8A9cDAAAAA9ehAACwAAD4A9hDAAAAA9lhA9kjAABWAAEeAAD4A9uDA9thA9qjAADsA9slAADkAAEeAACEAAAGA-VjA-AfA97hA90BAAEqA96dA93JAAE2A95DAADsAAAGAAAgA9_JA9-dAAE2AAAgAACEA-UdA-LhA-EBAAEqA-GDAADsA-KJA-JbAADUAABcAAAGA-TJA-SDA-PBAAAKA-RbAADUAABcAAD4AACEAAAWAACGA-cLA-blA-ajAABmAABwAAFSAAB6A_DHA_CjA-tfA-iDAAA6A-mFA-llAAF4AAH4A-shA-rJA-qLAABWAAB0AAGUAAHkA_BLA-6JA-xFAAEcA-5dA-4lA-1BAABKA-3bAABeAAHiAAA0AAAEA_AhA-9FAAGOA-_DAAA6AAGUAACEAAB0AAG0A_jFA_ijA_bhA_OfA_JBAAEqA_NdA_MlAAEgAAH4AAAaA_adA_ZlA_SBAAEqA_UDAADsA_YJA_XLAABWAAB0AAAGAAA0AAAEA_hJA_gLA_fDAAAAAAD4AAB0AACEAAG0AADEBEEHA_nDAAA6BB7FBAyjBATLA_shAAGOA_8lA_vNAABmA_xPAAB6A_zfAAF4A_7dA_2JAAEcA_6BA_5bAABgAAHgAAC8AAAEA_-PAAB6BAQNBAHdBACnAABwBAEfAAACBAGJAAEcAACEBAPbBAKJAAEcBAOBBANfAABcAADKAAHoAABsBASJAAEcAACwBAVhAAGOBAlJBAkNBAZlAAGSBAbPAABGBAjfBAedAAE2BAibBAhBAABcAAHoAABsAAGQAAB0BAxlBAonAABwBAwdBArfAAF4BAvbBAuBAABgAAHCAAIaAAIeAAHMBBYLBA1JAAEcBBHhBA4nAAEuBA6PAAB6BBGNBA_fBA-dAAACAAHABBFbBBEBBBDdAAC2AAHAAAHEAAEUAAG0BBXNBBKPAAB6BBQfBBNdAAACBBPlAAEkAAEeBBWbBBVBBBUdAAC2AAHKAADoAAHyAAF0BB6lBBrnBBchAAEiBBqNBBfPAAH4BBpJBBifAAE8BBobBBnBBBmdAACUAAAWAADoAAFGAABWAAB0BB5PBBuJAABGBB4NBBxfAAA0BB3bBB2BBB1dAACQAAHAAAHCAAEUAAB0AACGAAEeBDLJBCmhBCNlBCANAACwBCCPAABGBCEnAAEiBCMLBCHfAAEgBCLdBCKjAABWAAG0AAAEAAB0BCPPAABGBChNBCgjBCXdBCUfAAE2BCWLAABWAAGQBCZLAABWBCfbBCefBCdBAABcAAAQAAAWAABsAAEeBClLBCkjAABWAAEeAAB0BDKlBC5NBCqPAABGBCsfAAE8BCwLBCvjAABmAADsBC4bBC3nBC2BBC1dAACUAAAWAAAQAADaAAFGBC7PAABGBDJLBDIjBC_fAAHeBDHbBDGdBDFBBDEnAACUAAHkAAAQAAAEAAHgAADsAAB0AAEaBD1hBD0BBDPnAAEuBDlPBDkNBDbfBDUdAAAEBDWlAAA0BDajBDZLAAHOAAAAAAEeBDfjBDeLAAHOAAAABDjbBDidAACQAAHAAAEUAAGUBDzNBDsfBDrjBDqlAAEgAAHcAAEKBDyLBDxlBDwjAABmAAEKAAAyAAAAAAGUAAAQBEDlBECNBD9PBD8LBD7jAABmAADsAAAABEBLBEAjAABmAADsAAAAAAGUAAEaBHsnBE1PBESlBEJNAAH4BELhAAEiBERLBEOjAACGBEQJAABGAAF0AAB0BEUhAAEuBEkDBEjjBEYFAAGGBEaLAACGBEiNBEddAAAaBEhBBEgJAABGAAHMAAAQAAB0AAEeBE0fBEnJAABGBEzNBEyBBErdAAAEBExjBEwFBEvLAACGAAHMAAEaAAEeAAHoAACwAABYBF_fBE4hAAEuBFoNBFVJBE8lAAE8BFIFBFHjBFAdAAE2BFCDAAGGBFGBBFFbAABoAABsAAHoAAEeBFUBBFLdAAE2BFTDBFSbBFRLBFQjAACkAAEeAAB6AABsAAEaAAAQBFhFBFajBFZDAAGGAAAGBFgLBFfDBFelAAH2AAEeAAAGAABWBFnLBFmjBFllAABmAAFQAAFUAAB6BF-FBF3jBF2BBFtDAAGGBF1lBFwbAABoBF0LBFzJAAHeAAAGAAB0AAHuAAEYBF9DBF8LBF7JAAAAAAF0AAB0AAHqAADEBHTlBG8NBGDhAAEiBGlLBGGjAABmBGebBGXDBGQFBGLJAAAABGPBBGOdAAC2AAHKAAH0BGWJBGVBBGUdAAD0AACmAAAQAAFUBGdFBGcBBGbdAAC2AAHsAADoAADsBGkJBGjFBGiDAAAAAAHmAABAAAHyBG7bBG6FBGxDBGqjAAGGBGwJBGvBBGudAAD0AAAWAAAeAABWBG5JBG4jBG3BBG2dAABgAAAWAAAeAAFyAAAGAAB6AAFGBHSbBHRFBHAhAAEiBHIDBHHLBHEjAAGGBHGJAAAAAAF0AAB0BHQJBHPjBHOBBHNdAABgAAAEAAEYAAHqAAAGAADEAAHgBHrLBHqNBHXhAAEuBHdFBHcDBHbjAAGGAAEeAABYBHpjBHoDBHnbBHmBBHlJBHkdAAD0AACmAADKAAAQAABAAABYAAEeAAA0AAGQBKGFBI9PBIejBH1LBHyDAAH8BH0hAAHOAAD4BH3JAABGBIRhBH6DAADsBIGfBIFNBIEBBH_lAAA0BIBbAAEsBIDdAAAEAABsAAHCAAB0BIQBBIPNBIObBINdBIMlAABgAAIYAAHwAAIWAAB0AAHCBIddBIclBIbBBIaNBIXfAAAEBIZbAABgAAIaAAB0AAIcAAHMAAIeBI8dBI7lBIiJAABGBIuDBIlLAAH8BIthBIofAAEgBIsBBIrbAAHSAAEUAAH6AABWBI6hBIxfAAEgBI5BBI4LBI3NBI2bAAC2AAEUAAIKAAEGAAH6AAD4AAEeAAHABJxNBJeLBJNjBJClAABmBJIDBJFJAAAABJHhAADsAACEBJMhBJLJAABWAAAGAAD4BJdBBJcdBJVDBJSfAAFOBJUbAAC2AAEUBJbJBJYfAAE2BJabAAC2AAEUAAAGAAHAAAH6BJwjBJvdBJqJBJjfAAE2BJplBJoBBJnbAABgAAFGAAAeAAGQBJuhBJtDAADsAAAGAACEAAAgAACGBKFdBKEjBKDlBKCBBJ7hBJ4bAABgBJ6fAAEgAAHgBKBJBKALBJ_DAAAAAAD4AAB0AACEAAEYAAH4AAG0AAAaBKudBKtlBKePBKLJAABGBKdjBKSLBKPNAABmBKRhAAHOAAIUBKcNBKVfAAAEBKbBBKaDBKZbAAFaAABAAAAAAAAQAAB0AABwBKsNBKnJBKifAAE2BKmjBKlLAABmAAB6AABwBKrjBKqLAABmAAB6AABwAADEAAFSAAE6BQJJBOAhBMNDBLSPBK1nAACEBK3HAAAGBLBFBK6jAADsBLAlBK9NAACwBK_LAAAAAAB0AAEeBLRdBLQlBLFfAADKBLLBBLIbAAHSBLKRAADQAABABLPRBLObAAFgAABcAAAQAAFSAAE6BMCNBLjLBLWFAAAABLcHBLZlAACwBLbjAABWAAEeBLejAABWBLinBLhlAACwAAEeAABwBLllAACwBMBfBL4nBLpHAAD4BLxBBLsbAACgBLuRAADABLwdAAC-AABsBL3RBL0bAAAuBL2dAAC-AAE-AAAeBMAdBL7HAADCBL_jBL-FAADsAAB6AACGAAAgAAGQBMMLBMJnBMGHAAD4BMIFAAAAAADEBMLjAABWAAG0AAB0BN_FBNGHBMhjBMSLAABWBMUPAAFUBMcdBMbNBMYfAABEBMalAACwAAGQAAB0BMgfBMfnAABwAAAgAAAWBM3LBMknAAByBMmPAAB6BM2NBM1dBMqfAAACBMwbBMtBAAC2BMvRAAFMAAAKBM0RBMzBAABKAAGyAAEUAAHAAAG0BNFNBM8PBM7lAACwAAEeBNAdBM_lAACwAAEeBNEnBNDlAACwAAEeAAAgAAB0BNqdBNhPBNKnAACEBNglBNNfAADKBNXbBNUBBNRLAAFiBNTNAACwAAB0BNWRAAFgAAAKBNfBBNeRBNbLAACKBNdNAACwAAB0AAFmAABcAAC4BNpNBNoLBNljAABWBNnlAACwAAEeAAFuAADIBN-nBN9fBNuPAACEBN8LBN1BBNyRAACMBN0bAACeAABsBN7NBN6RBN5bAAAuAABCAAAKAADIAAFuAACWAACyAAAwBPYDBPXjBOaLBOPnBOGHAAEGBOIFAAAABOKPAACGBOONBONlAABmAABUAADEBORFAAAABOZHBOUPAAAGBOYNBOXlAABmAABUAAGsAAIOBPWNBOrPBOeHAAAGBOinBOhlAAH4AABUBOqdBOlfAAAEBOpFBOolAAGCAABUAAIOAAGmBPDfBOwHBOvlAAEoAABUBPCFBO1dBO0lAAGCAABUBPBnBO8BBO5RAACSBO7bAABoAABsBPARBO_bAAAuAAE-AAAeAAAgAAB6BPVlBPUdBPHFAAGCBPTHBPObBPLBAAD0BPNRAAGEAAAQBPSBBPRRAABKAAFGAABiAAB6AAAWAABUAAB0AAA-BQIFBP1HBP0jBPzlBPenAABwBPgfAAF4BPydBPtbBPoNBPlBAABgBPnRAAF2AAAKBPqBAABgBPsRAAF2AAAKBPxRBPwBAABKAACgAAGiAAGmAABUAAA-BQHnBQGlBP_PBP6NAAH4BP-jBP9LAACGAAB0AAA-BQFjBQENBQDLAABmAAFuAADIAAA-AABUAAD4AAAwBS9LBRoPBRnNBQ6lBQPjAABmBQ3dBQiFBQTHAAB6BQVnAAAaBQXfAAAEBQdbBQaBAAC2BQcRAAB4AAH6BQhRBQgBAACKAABcAAEUBQknAAAaBQmfAAAEBQwbBQvhBQuHBQrBAACQBQtDAAHuAAAwAABwAAA-BQ2RBQ1BBQ0HAABKAABwAABoAAEUBQ5nAAH4AAHABRcFBRRdBQ-nAAAaBRAHAAB6BRCfAAAEBRQDBRJRBRGBAACKBRIbAAB4AABcBRPjBRObBRNBAAC2AAAmAAEWAAEeAAC4BRbjBRUHAAB6BRYDBRXhAADsAABUBRanAACGAACyAAEeBRmjBRfnAACGBRlHBRkhBRjDAAFyAAAwAABUAAFSAAEeAABqBSsnBSLHBSKNBR1FBRudAAEQBRwjAABwBR0fBRzlAAEkAAEeAAASBSJDBR4hAAD4BSIjBR7dAAG6BSHfBSCBBR_RAABKBSBbAABcAABsBSGRBSFbAAAuAAE4AAAQAAASAAA-AAAwAABqBSrNBSqFBSpDBSkhBSRdAADeBSbBBSUjAADsBSWRAADABSabBSZfAACgAAASAABsBSjbBSelAADkBSiRBShfAAAuAAASAAAIAADcBSojBSnlAABmAABUAAA-AAAGAAA2AABqBS8NBSzHBSyjBSxlAABmAADiAAG-BS7FBS6dBS5lBS4jAABmAAG-AADiAAAcAAA2AABqAAAOCGwXBxTVBbQTBV3JBTELAAAOBUaPBTXnBTINAABqBTSHBTLFAAA2BTNdAAAcBTPlAADiBTRjAAG-AABmBTUjAAG-BTWlAADiAABmBT5HBTaNAABqBTcFAAA2BTeDAAAGBTkhBThjAAA-BTjlAABUAABmBT4dBTvBBTobAADcBTulBTrRAAAIBTtfAAASAAAuAADkBT3jBT2RBTzbAABsBT1fAAASAACgAADAAADsAADeBT7NAABqBURFBT-DAAAwBUQhBUBjAAA-BUPdBUEfAAASBUKBBUHRAAAQBUJbAAE4AAAuBUORBUNbAABsAABcAABKAAG6AAD4BUZdBUYjBUVfAAASBUXlAAEeAAEkAABwAAEQBUcNAABqBVKlBUpFBUgjAAEeBUonBUjHAAFSBUlhAABUBUnDAAAwAAFyAACGBU1dBUsjAAEeBU0HBUxDBUwnAACyAACGBUzhAABUAADsAAB6BVJnBVIHBVHfBU6DAAC4BVCRBU9jAAEeBU_bAAEWBVBBAAAmAAC2BVGBBVFbAABcAAB4AACKAAAEAAB6AAAaBV2jBVPdBVOnAAHAAAH4BVlFBVknBVjfBVabBVVRAAEUBVXBAABoBVZHAABwAABKBVchAAA-BVeHAABwBViBBVhDAAAwAAHuAACQAAAEAAAaBV1HBV0nBVzfBVubBVrRAAEUBVtBAABcAACKBVyBBVxRAAH6AAB4AAC2AAAEAAAaAAB6AABmBYBhBWqDBV7FAAAwBWPHBV-nAAD4BWAlAABUBWIPBWDjAAA-BWFNAADIBWHLAAFuAABmBWONBWLjAAA-BWNLAAB0AACGAAH4BWRjAAA-BWTlAABUBWpnBWofBWXdAAGmBWdbBWaRAAGiBWcBAACgAABKBWjNBWiBBWhRAAAKAAF2AABgBWnBBWmRAAAKAAF2AABgAAF4AABwBWsjAAA-BXqLBWvNAAB0BXbPBXEfBWzlAABUBW1dAAAWBXDFBW4HAAB6BW-bBW7BAABiBW9RAAFGAABKBXCBBXBRAAAQAAGEAAD0AAGCBXYHBXHFAAB6BXVdBXKnAAAgBXQBBXNRAAAeBXPbAAE-AAAuBXURBXTbAABsAABoAACSBXXlAABUAAGCBXalAABUAAEoBXpHBXmnBXfdAAGmBXlfBXiFAAIOBXklAABUAAGCAAAEBXolAABUAAH4AAAGBX2nBX1FBXuHAAIOBX0PBXxNAAGsBXzlAABUAABmAAAGAAAABYAHBX_FBX-PBX7NAADEBX9lAABUAABmAACGAAAAAAEGBZ1DBYEFAAAwBY-HBYbdBYInAACyBYKfAACWBYaPBYNLAAFuBYVBBYQNAADIBYSRAAAKBYUbAABCAAAuBYZRBYYbAABsAACeAACMAACEBYlPBYeNAADIBYgLAAFuBYkjBYjlAAEeAACwAABWBY9nBYolAAC4BY8fBYzbBYsBAABcBYuRAAFmBYyLBYxNAAB0AACwAACKBY3BBY2RAAAKAAFgBY7LBY6NAAB0AACwAAFiAADKAACEBZkjBZPLBZCNAAB0BZMPBZJdBZGnAAAgBZIlAAEeAACwBZLlAAEeAACwBZOlAAEeAACwBZjnBZiPBZTNAAG0BZVdAAHABZhfBZcbBZZRAAEUBZbBAAGyAABKBZgBBZfRAAAKAAFMAAC2AAACAAB6AAByBZ0LBZzPBZsdBZpfAAAWBZrnAAAgAABwBZuNAAB0BZyfBZxlAAGQAACwAABEAAFUAABWBaxPBaCNBZ5LAAB0BZ9nBZ8jAAG0AABWBaBHBaAFAADEAAAAAAD4BaiLBahlBaGfAAGQBaQnBaJdAAAgBaPHBaMjAACGBaOFAAB6AADsAADCBagHBaZBBaURAAAeBaYbBaXdAAE-AAC-AAAuBafbBaeRBaddAABsAAC-AADAAACgAAD4AACwBawFBarHBaqjBannAABwBaplAAEeAACwAABWBavlBaujAAEeAABWAACwAAAABbPnBbOHBbFFBa2dAAE6Ba4lAAFSBbEfBa_BBa8RAAAQBa-bAABcAAFgBbDbBbCRAABAAADQAAHSAADKBbNjBbIlAAEeBbMNBbLLAAB0AAAAAACwAADsAAAGAACEBmcRBh9HBeWnBb9FBbWdAAE6BbYlAAFSBboPBbbNAADEBbhJBbejAABwBbgLAAB6AABmBbnfBbkjAABwBbmLAAB6AABmAAE2Bb8JBbrjAABwBb3LBbuNAAB0Bb2fBbxBAAAQBbzDAAAABb1bAABAAAFaAAAEBb7NBb6hAAIUAAHOAABmAABGBdHPBcUNBcBdAAAaBcDjAAG0BcFlAAH4BcHBAAEYBcPhBcKJAACEBcMLAAB0BcODAAD4AAAABcTbBcSfAAHgAAEgAABgBcoLBcXjAACGBcZdAAAgBcfJBcchAACEBceDAAAGAADsBcnfBcilAAGQBckBAAAeBcmbAAFGAABgAAE2Bc6jBcrBAAH6BctdAAHABc1DBcwJAAAGBc0fBczbAAEUAAC2AAE2Bc5fBc4bAAEUAAC2AAFOBdGlBdBDBc-hAAD4BdAJAAAGAABWBdFJBdEhAACEAADsAAAAAABmBdnjBdKdAAHABdMlAAEeBdmJBdbDBdQhAAD4BdafBdTBAAH6BdVLAAEGBdXNAAIKBdZbAAEUAAC2AAEgBdlLBdehAABWBdkfBdhBAAH6BdjbAAEUAAHSAAEgAAH8AABGBeRLBeQJBd3hBdsdAAIeBdulAAHMBdwBAAIcBdyNAAB0Bd2fBd1bAAIaAABgAAAEBePDBeEfBd7BAAHCBd9NAAB0Bd_bAAIWBeBdAAHwBeDlAAIYAABgBeGNAAB0BeIBAAHCBeOlBeNbBeMdAABsAAAEAAEsAAA0AADsAABGBeVDBeUhAAD4AAHOAAH8BhOPBgFfBeylBebLAAGQBedNAAA0BexhBesFBehjAAEeBejDAABYBelbAABABenBAAAQBepJAADKBerdAACmAAD0BeuDAABYBewjAAEeAAGGAAEuBfKNBe1bAAHgBe3FAADEBfJhBfCDBe7JAAAGBe9jAAHqBe_BAAEYBfBdAAAEAABgBfELAAB0BfIjBfHJAAF0AAAAAAGGAAEiBgEhBfjLBfObAAFGBfQFAAB6BfaDBfTJAAAGBfVjAAFyBfXBAAAeBfZdAAAWAABgBfijBfdJAABWBffBAAAeBfhdAAAWAAD0AAGGBgDjBfsbBfnJAAHyBfpFAABABfrDAAHmAAAABf0DBfvFAADsBfxBAADoBfzdAAHsAAC2Bf8FBf3JAAFUBf5BAAAQBf7dAACmAAD0BgCJBf_BAAH0BgBdAAHKAAC2AAAAAABmAAEiBhNhBgeNBgJFAADEBgRjBgMDAAHqBgOLAAB0BgQJAAF0AAAABgTBAAEYBgdDBgWlAAHuBgcbBgZLAAB0BgbJAAAGAAHeAABoAAGGBgyJBgnFBgiLAAB6BgkjAAFUBgmlAAFQAABmBgvjBgqLAABWBgsDAAAGBgulAAEeAAH2BgxDAAAGAAGGBhMlBhBFBg2BAAAQBhAdBg5DAAEaBg7bAABsBg9LAAB6Bg_jAAEeAACkAAE2BhDjAAEeBhLdBhKDBhHBAAHoBhJbAABsAABoAAGGAAE2AAE8AAEuBhylBhxhBhiDBhTfAABYBhhJBhWNAACwBhYBAAHoBhgdBhbjAAEeBhdFAAEaBhfLAAHMAACGAAAEAABGBhkjAAEeBhwFBhvLBhoNAAB0BhudBhrBAAAQBhtJAAHMAABGAAAaAACGAAGGAAEuBh8NBh7hBh2LAAB0Bh6jBh5JAAF0AABGAACGAAEiAAH4BmbDBkIFBi5JBiQhBiDlAAEaBiFNAAGUBiLPBiILAAAABiKjAADsAABmBiNLAAAABiPjAADsAABmBiSBAAAQBi4nBijPBiWNAAGUBiefBiZLAAAABiblAAAyBidjAAEKAABmBigjAAEKBiilAAHcAAEgBilNAAGUBivfBisjBipbAAEUBirdAAHAAACQBiuLAAAAAAHOBi3dBi2lBizjAAEeBi1LAAAAAAHOAAA0AAAEAAEuBjfhBi8lAAEaBjONBjNPBjALAAB0BjCjAADsBjMfBjFbAAHgBjHdAAAEBjJBAAAQBjLnAAHkAACUAAHeAABGBjePBjdfBjaLBjTbAAFGBjVnAADaBjXBAAAQBjZdAAAWAACUBjcjAADsAABmAAE8AABGBj5lBj4PBjnNBjkLAAB0BjmjAAEeAABWBjpjAAEeBjzdBjyLBjtbAABsBjvfAAAWBjxBAAAQAABcAABWBj3fBj2LAAGQAABWAAE2AABGBkHNBkGPBkFnBj-LAAB0BkEfBkBdAAAEBkDjAAG0AABWAAEgAAEiAABGAACwBlSjBktLBkMlAAEeBkcnBkPPAACGBkbJBkSNAAB0BkafBkVbAAEUBkXBAAHCBkZdAAHAAACQAAA0AABGBkshBkfNAAB0BkrPBkiJAABWBkqfBklbAAFGBknBAADoBkpdAAAWAACUAAE8AAH4AAEiBlRJBlAhBkxNAAF0Bk_PBk6fBk1bAAHyBk3BAADoBk5dAAHKAAC2Bk-dBk9lAAEeAAEkAAACAAB6BlQnBlPPBlENAAG0BlMfBlHbAAEUBlJBAAHEBlLdAAHAAAC2BlOdAAHAAAACAAB6AAEuAAEcBlyLBlxhBliJBlXlAAHMBlhnBladAAIeBlgfBldbAAIaBlfBAAHCAABgAAF4AABwBlkNAAB0BlwlBlvPBlofAAGQBludBlrbAABsBltBAAHoAABcAAE2AABGAAGSAAGOBmahBmLlBmKPBl5NBl4JAACwAAEcBmDdBl8bAABsBmCJBl_BAAHoBmBfAADKAABcAAEcBmJnBmIfBmHJAACEAAEcAAACAABwAAB6BmZNBmYPBmXfBmQdAAAEBmWJBmTBAAC8BmVbAAHgAABgAAEcAAF4AAB6AABmAAGOAAA6BswnBqPPBnmNBnBHBmiFAADEBmkjAAG0BmshBmnJAACEBmpLAAB0BmrDAAD4AAAABm6fBmvdAAAEBmxlAAA0Bm5BBm4DBm1JAAAGBm3LAAB0AABWAADsAAEqBnABBm9dAAAaBm_lAAH4AAEgAAEqBnDjAAG0BnZfBnGLAAB0BnOJBnJhAACEBnNFBnMDAAGUAAA6AAGOBnYFBnRdAAAEBnTlAAA0BnXBBnWbAAHiAABeAABKAAEcBnlDBniFBndhAAHkBnfJAAGUBnhLAAB0AABWBnklAAH4AAF4AAA6BowHBnvFBnqLAAB6BnslAAFSBnujAABwAABmBoXLBnyjAACGBoIfBn1dAAAWBn_hBn4JAACEBn6DAAD4Bn-BBn9bAABcAADUAAAKBoHBBoGDBoDJAAAGBoFbAABcAADUAADsAAEqBoOhBoLJAACEBoNdAAAgAAE2BoWBBoRdAAAgBoVJBoUDAAAGAADsAAE2AAEqBohJBoaDAAAGBochAACEBogjBoflAAEeAADkAADsBoplBooDBolhAAD4BonjAAEeAABWAAAABovfBouDBothAAD4AACwAAAAAAE8BpsfBpHLBo0jAACGBpGDBo7JBo4hAACEBo6FAAAAAAGOBo9dAAAWBpDFBpAhAADaBpClAAGQAACwBpFlAAGQAAGSAAA6BpbJBpaDBpPFBpMlAAAyBpOjAAEKAABmBpRhAACEBpZjBpYBBpVbAAFABpXdAAHAAAFMAABKAAGOAAA6BprFBpkjBpjDBpghAADsBpilAAEeAACwAAA6BpqDBpphBpolAAEaAABmAABWAAA6AAEcBqODBp_JBp2FBpxhAACEBpzjAAEKBp1lAAHcAAEgBp8jBp5LAACGBp7dAAHAAAACBp-hAACEAAGOBqNlBqMdBqDjAAEeBqLBBqIFBqHbAAE4AAAuBqKLAAAgAAEcAABKAAE2AAE8AAA6Br9HBr8JBqrFBqaNBqVhAAIUBqXjAABwBqZLAAB0AAHOBqcdAAE6BqelAAFSBqqfBqhjAABwBqpLBqkDAAAABqoBBqnbAABcAAB4AAAKAABmAAAEBrdLBq6jBqvNAAB0BqxDAAEGBqzdAAHABq5fBq4BBq3bAABcAAB4AAAKAAAEBrIhBq9NAAB0Bq_dAAIeBrHfBrCDAAD4BrGBBrFbAABcAAB4AAAKAAAEBrUfBrTDBrMNAAB0BrSBBrPbAABcBrRdAAHwAAB4AAEqAADsBrcBBrXNAAB0BrbbBradAACUAAAEAAAuAAEqBr7DBrkNBrhhAAD4BrjjAAIKAAHOBrwfBrvBBrobAABcBrqhAAD4BrujBrtdAAHAAAB4AAHOAACKBr0jBrzdAAHAAAAEBr6lBr5bBr4hAAD4AAHOAAAuAAA0AAH8AABGBsvJBsYLBsBNAAB0BsXDBsKdBsFhAAIeBsHjAAHABsJFAAAAAAGOBsWfBsVBBsUbBsPjAACkBsRFAAAABsThAACgAAGOAAB4AABKAAAEAAA6BsuFBstDBsmjBsdNAAGUBsfdAAHABslfBskBBsjbAABoAAB4AABKAAAEBsshBspNAAGUBsrlAAEaAABmAAHOAAA6AAB6AABGBxShBunJBtwDBtHlBs2NAACwBs4LAAHMBs6FAAEaBtCHBs9PAAAGBtBdBtAjAAEeAACGAAAaBtGdBtFjAAEeAABwAAEQBtdNBtKjAAF0BtMFAAGUBtcHBtbBBtWbBtRdAAD0BtTPAAAGBtVLAAB0AACGBtafBtZdAADCAABuAAAuAACSAABwBtvPBtgHAAAGBtqjBtjLAABWBtlFAADsBtpdBtofAAHKAAEkAAEQBtuFBttLAAAAAABmAABwAAH4BuMjBtzNAAF0BuHPBuGHBt_fBt4lAADKBt6dAAHKBt-BBt9bAABcAABuAAAKBuBFAAFUBuDLAABWBuFlAAEeAAH2AAA6BuLdBuKlAAEeAAH4AAAaBumFBulHBuWPBuRLAAB6BuTNAADEBuVlAAFQAABmBuaNBuZLAAB0AACGBukdBujlBuiBBufbAAE4BuhLAAHMAACGAAAKAAH4AAAaAAA6AAGGBxRPBwUHBvdfBu8FButNAADEBuvdAACmBuxLAAB6Bu7jBu0lAAEeBu6bBu3BAABcBu5DAADsAAAKAABuAAG6BvKLBu_lAAGQBvBdAAAWBvJbBvEBAABcBvIDBvHjAAFyAACSAAAKAABuBvcDBvNlAABYBvXdBvWBBvRNAAAEBvTbAABOBvVjAAHsAABmAAAMBvbbBvaBAABcAAAMAABuAAAABvxNBvgFAADEBvmjBvjLAAB0BvlDAAHqAAAABvwBBvvbBvqLAAB0BvuDBvtlAAHuAAHeAAAAAAAuAACSBv3jBv2dBv1lAAEeAAE8AAE2BwBLBv6FAAB6BwAbBv_BBv-dAAE-AAE2AACSAAAuBwTbBwSlBwLDBwKdBwHBAAHSBwJFAAEaAAAMAAE2BwRFBwQBBwPdAAE4AAE2AAAKAAAAAABmAAAuBxQDBw5FBwYlAAEaBwufBwjdBwiBBwdLAAAWBwfNAAAEBwhjAADsAABmAABKBwtBBwsbBwnLAABiBwpNAAHiBwrjAADsAABmAABuAABKBw4bBw3NBw2BBwzLAAB0Bw1jAADsAAHeAABKAAE8AAAuBxPLBxGfBxFjBw-lAADGBxAdAAAWBxEBBxDbAADgAABuAABKAABwBxOjBxJNAAB0BxNbBxMlAAEeAAE8AAAuAABwAAEcAAA6AABGAAEuCDVTB64RB4dPB0knByNJBxadAAAcBxclAADiBxwHBxfDAAAGBxhhAACEBxjBAAAIBxrjBxmLAACGBxoNAABqBxqFAABwAADkBxvbBxufAAA4AABSAAHSByEfBxzbAAA4ByDFBx8LBx3DAAAABx5hAACEBx7BAAAMAAHSBx-NAABqByCjByBBAAG2AAHIAABmAABIByMFByJLByIjAACGAABSByLNAABqAABMAABIBzDNByoHByRDAADIByTdAAAaByVlAAH4ByXhAAGsByfjByaFAABwBycBAAEYByeLAACGAAAAByhBAAEYBynbBymFBylLAAB6AABWAADsAAHSByqhAAGsByyjBytLAACGByxDBywFAAGwAABIAAE0BzCDBy9fBy2lAAA0By4dAAAEBy8FBy7LAAAqAABWAABIBzBFBzALAAAqAABWAABIAABQBzpDBzMHBzHhAAD4BzJdAACyBzLlAAC4AACwBzWlBzVFBzQhAABUBzSLAAGqBzUjAAEmAABWAABIBzifBzhhBzabAAGiBzgFBzdLAADaBzfjAADsAABmAABIAACwBzoLBznFBzmhAADaAACwAABIAAD2Bz_LBzsjAACGBz6hBzvlAABUBz5FBz4fBzzbAAGiBz1BAAGkBz3dAAGmAAD0AABSAAGCBz-HBz9FAAB6AADsAABQB0XlB0WHB0LdB0EhAABUB0GBAAAiB0KFB0JjAABwAABWAAAAB0VfB0UFB0PjAABwB0RbAAEWB0TBAAAmAAD0AAAAAABMAAE0B0jfB0ihB0hFB0gHB0ddAAGmB0fjAABwAABmAAE0AAAAAACwAAD2B3QHB1XNB1AfB0pDAADIB0rlAAA0B0tbAAHgB03FB0wLAAB6B0yJAABqB02hB01jAAISAADwAAECB05JAABqB0_hB0-jB09LAAFsAAAAAADwAADyB1CBAAEYB1WjB1NhB1GFAAISB1IJAABqB1KDAADIB1MLAAFsAAAAB1PDAADIB1VFB1SLAAB6B1UJAABqAAECAADyAADwB2VfB1qJB1bDAAAGB1pjB1mLB1flAABaB1hhAABWB1jBAAAIB1lFAAB6AADyB1odAAASAAEOAADwB2GhB2FjB10DB1vlAABUB1xdAACWB1zLAAFyAAEOB1-LB13BAAIAB15lAABUB17dAAIGB19bAAIEAAD0B2EFB2BlAABUB2DdAAIQAAEOAAAAAADwB2ULB2TlB2KFAAB6B2MbAAEWB2SDB2PBAAAKB2RdAACWAAC-AADyAACwAAECB27LB26jB2lhB2aBAAIAB2cFAAB6B2eJAABWB2kbB2hDAAFyB2jdAABsAAH-AADmB2vJB2oFAAB6B2qBAAAIB2ubB2tDAAAGAADyAADmB2xFAAB6B25DB20BAAAKB24bB23dAABsAAC-AADmAADyAADwB3PdB3OlB3FBB3ADAAAKB3CJAAAIB3EhAABUAAECB3HhAABUB3JbAABsB3NDB3MJAAAGAAECAACgAAD2AABMB4cFB4DDB3UBAAAKB3sNB3hfB3YlAAA0B3aJAABqB3cLAAAqB3ebAAHgB3gdAAAEAACUB3rjB3kLAAAqB3qbB3nJAABqB3phAADsAAECAABcAADwB32LB31jB3wlAAEmB3yJAAAAB30hAADsAACwAADwB4CdB4BjB36lAAEmB4AfB39JAAASB3_hAADsAACwAAD2AADwAAEOB4bhB4SJB4HlAABUB4RjB4KLAABWB4MNAABqB4QdB4PfAAASAAD2AAEOAADwB4ajB4ZLB4WNAAFsB4YlAABUAAEwAAE0AADwAAD4AABIB63LB5cJB4hNAABqB4_lB4kjAABaB4-nB43HB4oDAAC4B4qhAABUB4wfB4tBAAAmB4vFAAGgAADsB42dB4zBAAAiB41bAABsAADqAAAEB45hAABUB49DB48FAAAAAABIAABQAADwB5bjB5anB5PHB5EdAAHGB5OfB5HDAAEGB5JBAAIIB5LhAABWB5NbAAG4AAHSAAAEB5ZfB5SbAAG4B5UhAABWB5YDB5XFAAAAAABIAAHuAAA0AAH4AAFIB6UDB53hB5glAABUB5qNB5jFAAAqB5pHB5mnAAD4B5ojAAFsAADwAABIB52nB5tHAAD4B51fB5wbAAGiB50FB5zjAADsAAFIAABIAAA0AAH4B6JNB56FAAAqB6IHB6HnB5-dAACyB6AlAAC4B6GfB6DBAAAKB6FbAAFmAAFqAADKAACEAABIB6TlB6SnB6NHAAC4B6RFB6QjAAEmAAEAAABIAACEAACwB6uhB6fNB6eFB6ZjAAFsB6dHB6cnAAGeAADwAAAGAAAsB6hlAABUB6tfB6snB6rFB6qHB6ndAAGmB6pjAABwAAFIAAAGAAAsAAH4AAA0B62jB61HB60nB6zFAABwAAAsAACEAAAGAAEAAACICAMnB9_PB7qNB7XHB6-DAADIB7AhAAGsB7CdAAAaB7ElAAH4B7QjB7HFAABwB7PbB7OBB7LJAABqB7NLAACGAAAAAAAQAAHQB7WBB7VbB7UfAABcAABSAAGYAADoB7ZJAABqB7pFB7iLB7djAACGB7fhAAGsB7hDAAAqAABQB7oDB7lhAAGsB7njAAGwAABWAAE0AABIB8gHB7zDB7uJAAAGB7whAAD4B7ylAAC4AACwB8NJB72hAACEB8CjB75LAACGB77dAAAcB79FAABwB8BbB8AlAADiAADkAAD6B8ElAADiB8GdAAAcB8MbB8LLB8KFAAB6AADsAABmAAGYB8XFB8QLAAB6B8SjAABwB8WlB8VhAABUAABWAABmB8fLB8ajAACGB8ehB8dlAABUAAGCAADsAAAAB9ifB87JB8khAACEB86FB8vjB8oLAACGB8qdAAASB8uBB8tbAABoAAD6AABKB85DB8yLAAAAB80dAAASB84bB83BAAFAAABKAAD6AABQAABIB9PLB9OFB8_jAACGB9FDB9ClAAGoB9EhAADaAACwB9NhB9IdAAGmB9MbB9LBAABiAABKAAGEAABQAABIB9hDB9gBB9XhB9UbAACgB9WdAAGmAAD6B9fjB9eFB9bbAABoB9dlAAEmAACwAABIAABWAABKAAE0B9-FB95lB9mJAADiB9wDB9pLAAGqB9vbB9shAABUB9ujAAEmAABWAAAuB94bB93LB90hAABUB92jAACGAABQAAE0AAAuB99LB98jAACGAABSAAD2AABIB_dHB-oDB-DlAAC4B-FdAACyB-dNB-cLB-JFAAAqB-VjB-MJAABqB-OhAAD4B-UbB-TBB-SfAABcAADKAAAQAAFgB-bbB-aBB-ZfAABcAABSAAAQAAGYAACIB-nfB-mjB-lLB-iJAAEGB-khAAD4AACwAACIAAFIAAAEB_cLB_RJB-4jB-tNAABqB-vdAAHGB-3fB-yFAABwB-2bB-1BAABcAAAQAAB4AAAEB--hB-7NAABqB-9lAABUAAFIB_QBB_BNAABqB_JfB_EbAABcB_IlB_HFAAGgAADsAAFIB_PlB_ObB_NdAACUAAAEAAAuAAA0AADoB_bFB_UjAABwB_ahB_XNAAGeB_ZlAABUAAFIAAEAAAAsAACICALLB_2JB_hNAABqB_tjB_sFB_ldAAHGB_rfB_qBB_pbAABoAAB4AABKAAAEAABIB_1lB_0FB_xhAABUB_zDAAAAAABQAABIAAFICAKFCAJDCAChB_7NAAAqB_9lAABUCABfCAAjAADsAAFIAAA0CAIjCAFNAAAqCAHlAAEmAACwAAEAAAAGAABIAACICDUjCCDLCBAFCAdNCASlAABmCAUhAAFsCAWDAAAqCAcHCAZPAAB6CAbJAABqAACEAAD4CA1PCAgHAAB6CAoDCAjlAAEmCAlJAAAACAnhAADsAACwCA0hCArJAABWCAvfCAulAABUAAEwCAzbCAylAABUAAEoAAAuAAD4CA_lCA4JAABaCA-dCA7DAAEmCA9hAABUAACEAAAaAAH4CBghCBDNAAFsCBbPCBaHCBPfCBIlAABUCBKdAAIGCBObCBNBAABcAAAQAABuCBZbCBSJAABWCBYBCBVDAAFyCBXdAAICAAH-AAAQAAAuAABICBfdCBelAABUAAH4AAAaCCCDCCBHCB0JCBrfCBmNAABqCBoPAAAGCBqdAACWAAAaCBtNAABqCBvPAAAGCBzdCBylAABaAAA0AAAECCAPCB3NAADICB_dCB6fAACWCB-BCB9bAABCAAAuAAAQAAC-AACEAABIAADyCC1FCC0PCCTNCCMHCCJhAAISCCLJAABqAAECCCOJAABqCCSDCCRhAADsAAECAAE0CCzdCCghCCdfCCYHAAIQCCaDAADsCCcJAAASAAE0CCflAABUAAD2CCyJCCjfAAASCCrDCCqbCCnBAABCCCpHAAAGAABKAAAuCCxBCCwHCCvbAADcAAAuAAD4AADAAAECAAEOAACICDTHCDSPCC9NCC6JAABqCC8DAADIAAAACDRdCDGJCDBfAAASCDFBCDEbAADcAAAuAAAQCDQhCDPBCDMfCDLDAACWAAAACDOlAABUAAD2AAAQAAECAAEOAACIAABIAADwCFfHCFEPCEPnCD4NCDblAAH4CDddAAAaCDnjCDgFAABwCDmDCDjJAAAGCDlLAACGAAAOAAAwCD3hCDqJAACECD2LCDtFAAB6CDxBCDwDAAD4AAAwCD1RCD0DAAD4AAAwAAAQAAAOAAA-CECLCD7jAACGCEBhCD-DAAD4CEAFAAB6AAAwAAA-CEOJCEFhAACECENlCEIDAAAGCEMFCELjAABwAAA-AAAwAAFWAAAOCFDhCEqfCEblCEUNAAA0CEajCEXLAADGCEZJAADKAAAOAADwCEpjCEiFCEfLAAB6CEhJAAFUAAAOCEoDCElJAAAGCEnLAAFyAAAOAAAwAADwCFCjCE1FCEuLAAB6CEyNCExJAAFUAAAOCE0JAAFUAAAOCFBDCE4LAAFyCE8NCE7JAAAGAAAOCFAdCE_JAAAGAAAOAABMAAAwAADwAAEuCFWnCFVLCFUJCFNjCFKFAABwCFMDAAEGAAAwCFThCFQDAAD4CFSFAAByAAAwAAA-AABGAACICFejCFdhCFcLCFbJAABWAABGAACIAAEuAADwCGvFCGuDCF1LCFsjCFlhAADsCFnJAAAACFrnCFqPAACGAABGAAEuCF0nCFzhCFwJAAAACFyPAADaAABGAAA-AADwCGdjCGcJCF5hAADsCGVlCF8NAAGCCGQdCGHRCGAbAABsCGCBAAEyCGGPCGFnAAEKAAEuAACICGPBCGKbAABgCGOPCGNnAAEKAAEuAACIAABKCGUnCGTPAAEKAACIAAEOCGbfCGanCGZPAAEKAACIAAEiAAEgAAAOCGtPCGsnCGlNCGkJCGjhAACEAAA-AAAOCGrlCGqJCGphAACEAAA-AAAOAABmAADwAACIAAA6AABICdInCRrPCM2HCKzfCIuNCG3lAAA0CG5dAAAECHnjCHEhCG9JAACECG_DAAD4CHBFAABwCHDLAACGAAAACHGFAABwCHaDCHJJAAAGCHLLAACGCHTBCHSTCHPRAAAKCHRbAABcAABsAABUCHZRCHYVCHXbAAEUAAFiAAHMAAFwCHmVCHhRCHeBAAH6CHgbAAEUAAHSCHlBCHkbAABcAABsAAHoAAEaCIVhCH-bCHrDAAD4CH3FCH2VCHvLAAB6CHxTAAIOCHzBAABcCH1JAACEAABaAAEeCH9TCH6RAAGiCH8BAABcAAEyAAEmCIIFCIBJAACECIHVCIETAAIOCIGLAAB6AABaAAEeCIUBCILDAAD4CITVCIOJAACECISLCIRRAAAeAABsAAAAAAEeAABgCItVCIeFCIdTCIaJAAA2CIcLAAB6AABWAABUCIsDCIhJAAAGCIrLCImRCIlTAAFuAABUCIqBCIpTAAFuAABUAAEyAABWAADsAAEeCJiJCI5LCIyjAACGCI0hAACECI2DAAAGCI4FAAB6AADsCI7hAACECJPjCI-FAABwCJOVCJJBCJCRAAH6CJEbAABcCJGDAAAGCJITAAG-AAAqCJLDAAAGCJNTAAG-AAAqAAB0CJhTCJabCJTRAAA4CJVBAABcCJZFCJYVAAA2AAB0AAB2CJgVCJdFAAA2CJfDAAAGAADsAAB0AAFsCKQLCJljAACGCJ9hCJoDAAD4CJqFAAB6CJ8VCJzBCJubAABcCJyTCJxlAAF6AAGCAABqCJ7RCJ2bAAFGCJ6TCJ5lAAF6AAGCAABqAAC8AAGUCKPVCKIbCKBRAAFGCKDBAABcCKHDCKGTAAFuAABqAAC8CKKFAAB6CKODCKNTAAFuAABqAADsAAF0CKyVCKZFCKUjAABwCKYTCKXhAAIOAABWAABqCKxDCKchAAD4CKwTCKnBCKgbAABcCKmjCKjRAAAKCKllAACYAACwAABWCKvRCKqbAAFmCKujCKtlAACYAACwAABWAAB2AABqAAAAAAB0CM1lCK2NAAH4CLgJCLBLCK6FAAB6CK8jAACGCK-DAAAGCLAhAACEAADsCLfVCLKFCLFjAABwCLHTAAA2CLJhAACEAAFsCLMDAAAGCLeTCLXRCLQjAAG-CLSBAAAICLWbCLVdAADWAAAYAAC0CLdbCLahAACECLcjAAG-AADsAAAuAAAqAAB0CMKLCLjFAAB6CL5DCL4TCLnVAAFuCLxBCLqhAAD4CLsRAAAKCLwbCLvdAACUAAAYAAAuCL3bCL0hAAD4CL2jAACGAAF0AADmAABqCMJVCMCBCL9RAAAeCMBdCMAbAACUAAAuAAAYCMIbCMHRCMGdAAF-AAAYAAC8AACuAAGUCM0VCMzTCMeFCMPjAABwCMRDAAAwCMZBCMURAAAQCMYbCMXdAACUAAAYAAAuCMdbCMchAAIOAABWAACuCMoBCMnDCMiRAAAKCMmbCMldAACUAAAYAAAuAAAACMybCMxDCMshAAD4CMwRCMvdAACAAAAYAAB2AAAAAAC0AABqAAB0AAAoCQMfCPDNCM6lAAA0CM8dAAAECOQjCNrbCNQhCNBJAACECNDLAACGCNLTCNGVAAA-CNKDCNJFAADsAABIAAE0CNPDCNOFAADsAAEcAAA6CNqTCNfVCNURAAEUCNeBCNXJAAG-CNZFAABoCNbDAAGyCNdLAACGAAAAAABKCNpFCNiBAABoCNoRCNlJAAA4CNnLAACGAAHMAABKAABIAABUCOPBCOETCN5VCNwJAAG-CN4RCNzFAAAQCN1DAAAKCN3LAACGAAAAAABsCODFCOCRCN9JAAG2CN_LAACGCOBDAAAKAAE0AABsAABICOODCONhCOIFAADsCOKJAACECOMLAACGAAEcAABUAAA6AAFCCPCFCPBVCOsBCOfTCOWRAAAQCOebCOZJAAHWCObhAAHUCOdLAABiAABWAABsCOnLCOibAABiCOmDCOlRAAAQAABsAAA6COrJCOqhAACEAABUAABaCO4TCO3RCO2bCOxJAAA4COzLAAFGCO1hAAGiAABWAAFCAABKCPADCO_hCO8JAACECO-LAADaAABaAABUAAA6AAEeAAFYCPrJCPYLCPHjAACGCPJhAACECPTFCPQVCPNTAAAOCPPDAAAAAAA6CPSDAAAAAABQCPXVCPWTAAAOAAGOAABICPqFCPbhAACECPjjCPiVCPfTAAG-CPhDAAEKAAA6AAB0CPpVCPoTCPnDAAAwAAHaAAFsAAB0AAB8CQDLCPujAACGCP4FCP3DCPyhAADaCP2VCP1TAAAwAABqAAF0AAA8CQCDCQBhCQAlCP_VCP-TAAF6AABqAABIAAFYAAGMAAA8CQLFCQKVCQJTCQIDAAAwAAA8AABqAAB0AAB8CRqlCQPNAAH4CRpdCRIJCQjLCQUjAACGCQWhAACECQeVCQZTAAAOCQdDCQcFAAAAAAGOAAA6CQiFCQhDAAAAAABQAABICRHFCQ2DCQnjAAEKCQ1VCQuBCQrTAAAwCQthAACEAAFsCQ0RCQxTAAAwCQzhAACEAAFsAABKAAB0CRGTCRFVCQ6jAAG-CRABCQ9RAAAQCQ_bAAHYAAAuCRERCRDbAADWAABcAABKAAB0AAA6AAB8CRoDCRVFCRUTCRNVAAAwCRTLCRQhAADaCRSjAACGAAF0AAB0AABqCRnLCRmVCRZjAACGCRlTCRgBCRdbAAF8CRfRAAAKAAAuCRkRCRjbAAF-AABcAABKAABqAABIAAB8AAA8AAAYAAAoCY5HCW4fCW3NCUeLCTRJCSGDCRzlAAEoCR1dAADCCR3jAAEGCSFVCR6FAAAACSARCR9bAAIWCR_BAAHCAABgCSEBCSDbAABcAABsAAEyAAEeCSgFCSJdAAACCSLhAAByCSNlAAEkCSXBCSQjAABwCSWVCSTRAAAQCSVTAAAOAABUAAEeCSfRCSeTCSbVAAAOCSdjAABwAAEeAABUAAHoCS-jCS5VCSuRCSlbAAEUCSnBAAH6CSphAABWCSrTAAAOCStdAAG6AABCCSwhAABWCSydAAG6CS0TAAAOCS4BCS3bAABcAABsAAAKCS7hAABWCS9lAABmAAEaCTQhCTNVCTCTAAAOCTKBCTFbAABcCTHRAAIcCTJdAAC-AABsCTMlAACwAAEmCTPlAACwAAEeAADsCTfFCTUdAAACCTWlAAEkCTehCTZjAABwCTdVCTcTAAIOAABGAAEeAACaCT3DCTihAAD4CT2TCTpVCTmdAAFcCTolAAFkAACaCT1jCTwbCTtBAABcCTvRAAFmAAAQCTydAAG6CT0lAABmAACaAAEAAABGCULjCUKVCUDRCT8BAAH6CUCTCT_hAAA-CUBlAABmAACaAABGCUJBCUGbAABcCUIdAAG6AABsAADQAAAsCUdVCUclCUVBCUQbAABcCUUTCUThAAFWAADsAABGCUbRCUaTCUZhAAFWAADsAABGAADQAAGKAAAsCWMJCU9DCUilAAEoCU8jCUvbCUmBAABcCUsRCUpTAAFmCUrhAAD4AABUCUuFAABwAACKCUxhAAD4CUzdAADCCU1FAABwCU7BCU6RCU5TAAAKAABUAABsAAFEAACcCVlFCVAjAABwCVkVCVRhCVETAAIOCVKBCVHbAABcCVJlAACwAACcCVQRCVNbAABACVPdAAC-AABCAAAKCVbBCVUbAABcCVaTCVXRAAAQCVZlAAIMAACcAAHOCVjRCViTCVfbAABACVhlAAIMAACcAAHOAADSAACICV5BCV4TCVpbAABcCV3VCVwjCVtRAAH6CVvdAAG8AABsCV2hCVzdAAC-CV1lAACwAACcAADsAACIAAH8CWLRCWKTCWBhCV-bAAGiCWAdAAC-AAFECWJVCWIjCWFbAAEUCWHdAAG8AAFEAADsAACIAAH8AACKCWsjCWPFAABwCWrDCWeBCWTbAABcCWdVCWWhAAD4CWYRAAH6CWclCWbTAACYAABGAACaAACICWqRCWpTCWibAAFmCWkhAAD4CWoVCWnlAACYAACaAACIAABGAACKAAAACW2hCWvDAAD4CW1FCW0VCWzTAAIOAABGAACIAAAAAABWAABkCY4lCY3NCXsJCXHLCXGdCW_hAACwCXBjAABmCXDFAAEQCXFDAAEwAADsAAAYCXrdCXKhAACwCXajCXNFAABwCXZVCXURCXRBAAGaCXTbAAGYAABiCXYBCXXbAACUAAAuAACKAACICXcDAAEwCXkBCXjTCXgRAADuCXibAACUAAAuAAHOCXqRCXpbCXoTAADUAAHOAADgAADSAAAYCYMLCYLdCXwjAABmCXyFAAEQCYGVCX9bCX2BAACUCX4RAAD6CX8hCX7DAAD4AADQAAD-CYFRCYABAAEMCYEhCYDDAAD4AAFAAAD8AAAuCYKDCYJhAAD4AAEAAAAsAAAYCY2VCY1TCYgFCYRjAABwCYTDAAAwCYbBCYWRAAAQCYabCYZdAACUAAAYAAAuCYfRCYehAAIOAABWAADQCYqBCYpDCYkRAAAKCYobCYndAACUAAAYAAAuAAAACY0DCYzbCYuhAAD4CYyRCYxdAACAAAAYAACKAABiAAAAAABGAACIAABkAAAoCdHNCbuLCaFJCZilCZPdCZAhAACwCZCjAABmCZKVCZFTAAAOCZJDCZIFAAAAAAGOAAA6CZOFCZNDAAAAAABQAABICZhfCZShAACwCZUjAABmCZcDCZXFAAAACZbVCZaTAAAOAAGOAABICZgTCZfVAAAOAABQAAA6AAAYCaEfCZ7jCZmhAABWCZ6TCZpVAAAOCZ5FCZyBCZtbAABoCZvRAAAMCZxdAAG6AABsCZ4RCZ1bAAG4CZ3dAAG6AAFCAABKAABIAABUCaDFCaCVCZ_TAAAOCaBDAAAAAAA6AAEeAAFYAAAoCbPfCbODCalFCaShCaLjAADsCaRTCaOVAAAwCaQlAADkAAEeAABGCakTCahjCaabCaXBAABoCaZRAAGuAABKCacdAAG6CagRCafBAAAKAAFCAABsCajVAAAwAAEAAABGCa5jCa4VCa3TCaqhAAA-CawRCatbAAEUCavlAABmAACaCaydAAG6Ca2bCa1BAAGyAABKAABsAABGAABICbNhCbMVCbDBCbCTCa_bAACgCbBlAAFWAAFYAABGCbLRCbKTCbHbAAGiCbJlAAFWAAFYAABGAABKAABIAAFUAAAGCbtlCbsdCbrDCbcFCbVhAADeCbXjAABmCbbVCbaTAAAwAABGAAEACbejAABmCbqVCbpTCbmBCbjbAAEICblRAAAKAAAuCbohAAFWAAFUAABGAABIAAAGAAAYAAAoCdGVCcvTCcuFCbzDAAAwCcXfCcChCcBJCb4jAAA-Cb-RCb7bAAGiCb9lAACwAACcCcAlAACwAACcAAAGCcWjCcNRCcGbAAEUCcMJCcJBAAAQCcLdAAG8AAFCAAAGCcVBCcUJCcRbAABoCcTdAAG8AABsAAAGAABKAAFyCctlCciBCchJCcgdCcdhAACwCcfjAAG8AAFyAAAYAAAGCcsbCcrJCcqdCcnhAACwCcpRAADUAABKAAAYAAAGAABcAAAoAAB6CdFJCc6lCczhAACwCc5jCc4FCc3DAAGCAAA6AAB6AAHOCdEfCdDjCdCDCdBFCdAhAADsAABUAAB6AAA6AACcAAAoAABGAACIAABkCl6dCl5lCiqNCfVhCdyjCdPLAABmCdRJAACwCdnPCdaHCdVfAAAECdXFAAFKCdZDAAHuAAAACdiVCddTAAA-CdhDCdgFAADsAAEcAAA6CdmFCdlDAADsAAE0AABICdxVCduFCdrDAADsCdtTAAA-AABGCdwTAAA-AABGAACICe6PCd1fAAAECeTHCd4DAAHuCeKFCeJVCd8LAAB6Cd-JAACwCeERCeBBAAAQCeDbAADMAACkCeIBCeHbAACQAAAuAADOAADwCeSVCeRTCeOJAACwCeQLAAFWAAAAAAGGAADwCe5FCekDCejVCecbCeZBAAHSCebRAAHQAABKCeeLAADkCeiRCehBAAAQAABcAAAuAADwCewRCenJAACwCevVCeuLCerBAAAQCetTAAFWAAA6AAEGAADwCe4BCe3bCe0LAAC2Ce2JAACwAAEGAAAuAABKAABwCe8JAACwCfULCfPFCfOVCfBDAADkCfNHCfEfAAACCfKRCfHBAAAQCfJTAAFWAABGCfMTAAFWAABGAAAGAADwCfTVCfSTAAFWAABGAADwAACGChbjCg6HCfjfCfaPAAAECfcLAABmCfiJCffDAADCCfhFAAF4AADaAACECgRPCfmFAAFKCf6bCfzDCfyTCfrRAACCCftBAACQCfvLAABmCfxJAAAGAACMAAEuCf5VCf2RAAGYCf4BAACQAADAAADyCgQRCgFDCgETCf_BAAAKCgBLAABmCgDJAAAGAACeAAEuCgPVCgILAABmCgOBCgNJCgMTAAAIAAEuAAAAAACgAADyAAAuCg5JCgULAABmCgoFCgfbCgYDAAGCCgaBAABgCgeRCgdTAADUAAEuAADACgnRCgiDAAGCCgmBCglVAAAQAACIAACgAAAuCg4DCgxbCgsBAAD0CgwRCgvTAADUAAEuAACKCg3RCg2BCg1TAAAKAAEuAABiAAAuAADaAACEChaDCg9LAABmChFFChAJAAGCChEVChDTAAAwAAEuAAECChZJChYPChJfAAAEChRbChQTChNRAADUChPBAAD0AABKAAEuChXRChWBChVTAAAKAAEuAABcAAAuAAB6AAByAAD4CipVCiMFCh3LChyHChhfAAACChxTChkDAAAwChqRChnBAAAQChpbAAD6AACgChwBChtPAAB6ChvJAAAOAACEAADAAAEuCh2DCh1TAAAwAAEuAAD4CiLPCh6fAAAECh-DCh9TAAAwAAEuCiKHCiFRCiCBAAAQCiEbAADMAACgCiJBCiIbAACQAAAuAADAAAD4AACGCioDCinHCiePCiRfAAAECidTCiYBCiVRAAAKCiXbAACQAAAuCiaJAAAGCicLAAFuAABWAAEuCimJCihfAADCCilTCikLAAAOAACGAAEuAACEAABwAADsAADwCl4PCknHCjqLCi_JCiwDAAAGCiyFAAB6Ci6jCi1hAABWCi5TCi4VAAAOAADyAAEuCi-VCi9TAAAOAAGGAADwCjphCjYjCjDfAADGCjFDAAFyCjPBCjIFAAB6CjOVCjLRAAAeCjNTAAA-AABqAAGUCjXRCjSFAAB6CjWVCjVTAAA-AABqAAGUAAC8CjaFAAB6CjoDCjdfAABYCjjBCjiVCjhTAAFuAABqAADwCjnVCjmTAAFuAABqAADwAAGAAACoCkUJCkTjCkAhCjvFAAFUCjxfAADKCj_VCj4RCj1BAAH0Cj3bAAGYAAC0Cj-BCj7DAAAGCj9TAAA-AAAqAAB2AAB0CkCDAAAGCkSFCkLBCkGbAABgCkKTCkJVAAA2AAB0AAEuCkRRCkQVCkPTAAA2AAEuAAB0AADAAADYAACqCkmhCkdDCkcVCkbjCkaTAAA-AABqAACqAAB0CklFCkkVCkjjCkiTAAA-AABqAACqAAB0AAAAAACoClhFClGDCk9hCksjAADsCk8VCk1BCk0LCkxJAAAACkzTAAAwAABqAACqCk7LCk4JAAAACk6TAAAwAABqAACqAADwClFJClALAAAAClEVClDTAAAwAAEuAAB0AACoClgJClfhClYjClLLAABWClRBClQVClPTAAA-AAA6AAB0ClXRClWVClVTAAA-AAA6AAB0AABKCleVCldTClcLAAAOAACqAAA6AADwAAD4AAA8ClthClsjClrLClmJAABWClqVClpTAAA-AABqAABIAAB8AABwCl3jCl2LCl1VCl0JClzTAAAOAAEuAACoAABIAAB8AABwAABkAAFeAAAk"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1018
