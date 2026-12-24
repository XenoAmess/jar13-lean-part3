module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1856, 384, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [72], [65], [66], [132], [136], [257], [258], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49164, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540684, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨822, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨858, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1386, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1286, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1157, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50313, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14601, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨26892, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨13145, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20485, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨221189, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692608, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨13573, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1628, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨42252, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294924, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40970, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25731, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨551043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43139, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217094, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197893, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨394371, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨672899, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨673024, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197766, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657664, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428163, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657539, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198921, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630787, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨304259, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426377, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655753, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360842, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590218, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨53642, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨239744, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57737, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨548874, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541833, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨590988, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13446, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨549257, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545162, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541962, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨220170, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨249866, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨800902, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416009, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨248069, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362755, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51462, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨354569, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨542982, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297222, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299013, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨14474, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨606213, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨544777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693509, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨198794, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨675843, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨607491, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨300291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨692227, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788742, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299398, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨393605, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨672133, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (1,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨671750, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨606598, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨592131, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328963, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨51333, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233482, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49877, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24965, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨246922, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22668, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨247942, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨415882, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328070, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨20870, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨547075, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AaEdAKLnADeVAAFXAAAmABvHAAqDAAJRAADIAALFAAACAATBAAOPAAC2AAQbAAC0AASZAADwAAAiAAVjAACcAAdPAAYhAAB6AAabAAC0AAcZAABCAAB0AAlfAAgbAABUAAkhAAjZAAA-AAAiAACyAAplAAobAAC0AABWAACEABKBAAtFAAACAAvPAAC2AA_fAAyZAABSAA4jAA1bAABiAA3RAAB-AAAiAA6hAACiAA-RAA9bAAAqAAB0AACyABFRABCjAAB-ABEZAADwAAA4ABJlABIZAADwAAA4AADoABMFAAACABklABZPABQhAABKABYjABTRAAB8ABVbAABwABXZAABCAAAoAACoABjRABcjAAB8ABebAAAqABiZABhhAAByAACoAAAoAAAMABoRABnjAAB-AADkABufABtPABshAAB6AADWAAAMAADoACvRACQPABzjAAB-ACHDAB2BAAAMAB4FAAAWAB6hAAB6AB8ZAABCACGlACDNACALAAAEACCbAAAqAAB0ACFbAAAqAAB0AADWACJhAAB6ACLZAABCACPfACObAAAqAAB0AAEUACSjAAB-ACcDACbBACWhAAD6ACYZAAD4ACabAAAqAAB0AACsACkfACjhACgZAAA-ACibAAAqAADsAAD0ACuBACthACoFAADuACslACrZAAByAAA4AABQAAD0AACsADFPADEDAC7BAC0jAAB4AC2bAABYAC4hAAB6AC6ZAABCAAB0AC9hAAB6ADDjADAbAAC6ADCZAABCAAAyAACOAAAaADdDADOjADJbAAC6ADNZADMBAAD2AACsAAAiADcBADbhADWfADTZAAA-ADVbAACQAAAiADalADZZAAByAAA4AACEAACyAACsAAAaAGiFADhHAAACAEfDADkjAAEKAEARADnXAADmADvPADqhAAEMADsZAAEkADubAAAuAAB0AD_BADyhAADuAD0ZAAA6AD-fAD7LAD4NAAAEAD6bAAAuAAB0AD9bAAAuAAB0AAA4AACsAEelAEJBAEEhAADWAEGZAAA6AEIbAAAuAAB0AEXXAEQZAENPAABsAEPhAAByAACyAESbAAAuAEWPAEVhAABkAAB0AAAiAEZbAAAuAEdZAEchAAByAACOAAAyAAB8AFZBAEihAADuAE6jAEvRAEmPAAEIAEobAAC6AEqXAACGAEufAEtZAAA6AADsAABUAExbAAC6AE5XAE2PAE1fAAESAABUAE4ZAAA6AAAiAAAaAFUfAFLPAE-XAAESAFKRAFBZAAA6AFHNAFELAAAEAFGbAAEYAAB0AFJbAAEYAAB0AAAaAFTRAFSXAFPbAABWAFRZAAA6AAB0AAD0AACyAFYlAFXZAAA6AAEUAACYAGDfAFyXAFnRAFebAABWAFmZAFhPAAA4AFjhAAA-AFljAACGAACoAAAoAFxPAFqhAABkAFwjAFtbAABiAFvZAAA4AAAoAACoAAAMAGCRAGBPAF6bAF3jAABiAF5hAACUAACoAGAZAF9hAAA-AF_jAABAAACoAAAoAACsAAAaAGXlAGWbAGHjAABwAGPXAGOhAGLPAABkAGNRAABoAAAMAACoAGVRAGUPAGTZAAAiAABSAACsAAAaAABUAGhXAGcPAGbZAABsAABSAGgRAGfjAACGAAB2AAAMAACAAIeDAHXHAHABAGnjAACcAG5RAGqXAAAaAGsPAAAMAG0fAGvhAACiAGxZAABSAGzbAABUAAB0AG4lAG3ZAADwAAA4AACAAG7bAAC0AG9ZAADwAG_hAACiAAB0AHCjAACcAHORAHNPAHGXAAAaAHIZAADEAHKhAACmAHMbAAC0AAB0AAAsAHWlAHRbAAC0AHVhAHUZAAByAABIAABuAAB8AIdXAICBAHnRAHcPAAAMAHeZAAEmAHgbAABoAHihAAEOAHmlAHljAACGAAB0AABKAHvjAHqbAAC6AHsPAACMAHuZAAD2AAAiAH5PAHybAABcAH4fAH1ZAAA4AH3hAABkAAB0AABOAIBlAIAhAH9bAABaAH_ZAAByAAAiAACyAAB8AIWlAIVPAIGZAABsAIObAIJjAABwAILRAABoAINhAABkAABuAIURAIRhAABkAITjAACGAAB0AABIAAAsAIcfAIbPAIahAABkAADWAAAsAABQAABGAKKRAJNPAIqXAIjjAACGAIlbAABoAInZAABsAIphAABkAAB0AJMHAI1BAIujAACgAIwZAADwAIybAADCAI0hAACiAAB0AJDlAI8bAI5jAABwAI7hAABmAACoAJCZAI_hAAByAJBjAABqAACoAAAoAJLjAJKfAJHbAABiAJJZAABAAAAoAACAAADkAABGAJzlAJabAJRjAABwAJTXAABoAJZHAJYBAJXhAACiAACCAAAsAABGAJyZAJxBAJeHAADwAJwXAJpNAJiLAAAEAJofAJlhAAA-AJnjAACEAACCAABUAJvfAJshAAA-AJujAACEAACCAABUAABGAAAsAADAAKBfAKAjAJ3bAABiAJ_BAJ8HAJ7ZAABSAADAAJ-XAACGAABGAAAsAADkAKJBAKIHAKHXAKGjAACGAADkAACAAABQAAAsAAAWAR5fANgHALVXAKQFAAAAAKSVAAAkAK2DAKlBAKWRAAAaAKYPAACsAKglAKbhAACeAKdbAABUAKfZAABSAAAiAKiZAABSAKkbAABUAAAiAK1PAKoRAAAaAKujAKrZAAA4AKtbAABUAABIAK0lAKxZAAA4AKzbAABUAABIAAB8AAAsALGBALFRAK6PAACsALAlAK9ZAABSAK_bAABWAADAALCZAABSALEbAABWAADAAAAWALUPALTRALOlALLbAABWALNZAAA4AAAoALQbAABWALSZAAA4AAAoAAAWAAAsAM1lALYFAAAAAMCVALvPALkRALdDAAC-ALfZAABCALhBAAAwALjbAAAqAAAoALmZAABCALoBAAAwALujALrDAACYALtbAABwAAAoAACGAL5RALyDAAC-AL4hAL1jAAB8AL3BAACeAACMAABkAMBhAMAjAL9DAACYAL_BAACeAAAMAACGAABkAMUDAMFjAACYAMTRAMOPAMJbAABUAMLZAACqAMNhAACkAAB0AMSBAMRhAACeAABkAAAsAACGAMkBAMjRAMgPAMZZAABSAMbbAACwAMdhAACeAMfjAACaAAB0AMihAACeAABkAAAWAM0RAMzPAMsZAMphAAByAMrjAABqAACoAMybAMvhAABmAMxjAABwAACoAAAoAAAsAAAWANfVAM4FAAAAANMDAM7RAAC-ANDPAM-BAAAwANChANBjAAEaAACGAADWANLhANKjANHZAADOANJbAABUAAAiAACGAABkANeRANVPANQBAAAwANSZAABCANUbAAAqAAAoANdhANcjANZZAADKANbbAAAqAADSAADkAABkAAEAAACWAPsXAPBlANkVAAAkAOOFAN5DANoRAADcANyBANrhAADWANtZAAA6ANvPAAESANxbAAAuAAAiAN4hAN1jAADkAN3PAACIAACgAACiAOFBAN8PAAESAN-ZAAA6AOEjAOBRAACEAODbAABwAAAiAACcAONhAOIPAACIAOMRAOLjAACEAACcAAAMAACiAOsPAOZRAOShAACIAOUjAACEAOYBAOXDAAAMAACcAACiAOrDAOchAACIAOqBAOfbAABeAOlNAOiZAAA4AOkjAACKAAB0AOnZAAA4AOpjAACKAAB0AACiAAAWAO2RAO1hAOwjAACEAO0DAOzBAADaAAAsAACcAAC8APADAO_hAO-BAO7bAABaAO9ZAAByAAAiAAAsAAC8AAAWAPDVAAAkAPrFAPYDAPPBAPIPAAESAPKRAADcAPOhAPNjAACoAAB8AABKAPXPAPSRAADcAPWhAPVjAAEeAAB8AACiAAC4APiBAPhRAPcPAAESAPghAPfjAADYAACcAABKAADGAPqRAPpPAPmbAABWAPoZAAA4AAAoAAC4AADGAABEARKVAQZRAQGPAP7lAPyZAABCAP0hAABKAP6BAP3DAAAMAP5jAAB8AACcAACiAQFFAP-BAAAsAQADAAAWAQCZAABCAQEbAAAqAAAoAABEAQYBAQPDAQKFAAAWAQOlAQNhAAEQAABkAABEAQXjAQSlAAB8AQWFAQVhAABuAABkAABEAACcAACsAQ3PAQ2DAQpBAQmlAQfFAAAsAQhbAABYAQjZAABCAQljAAB2AACGAQoFAAAsAABEAQvlAQsZAABCAQuhAABKAACiAQ1FAQyZAABCAQ0bAAAuAAAyAABEAAAaARJDARIBARHhARClAQ9FAADWAQ_bAABaARBZAAByAAAiARGFARFjAACoAACGAABEAABkAACsAAAaAR4lAR3FARkBARZDARQZAAA6ARShAADWARUjAADkARYPARXRAAAMAACGAABkARjRARcZAAA6ARijARfPAAEGARhbAABwAADsAACcAAAaARuDARthARojAADkARsRARrPAAEiAACsAACGAACiAR2RAR1PAR0hARzjAACyAACcAACiAACsAAAaAABGAACWAVBlATehASvjAR-ZAAByASAbAABwASYRASNDASEBAACoASGPAACyASMHASJVAAB8ASLFAADkAAAsAABSASXBASQPAACyASSVAAB8ASWXASVFAADWAADAAAA4AAAoASkDASbBAACoASjPASiHASfFAADkAShVAABKAABIAABSAAAiASuBAStPASsHASpFAADWASrVAABKAAAWAABUAAAiAAAoASxZAAByATdbATIRAS_DAS2BAABaAS4PAABmAS-HAS7FAAAuAS9VAAAqAAAsAABSATHBATCPAABmATGXATFHAADiAACcAAA4AAD-ATUBATLDAABaATTXATOFAADWATSHATRPAACsAABAAACcAACGATcDATbPATYVAABKATaFAAAuAADyAABAAAD-AABiAUMjAThbAABwAULZAT2PATlRAABqATvDAToFAADkATqVAABCATuHATtXAAEgAABWAABOAT1HAT0XATzBAACsAACQAABWAABUAUKRAUBBAT6VAAB8AT8FAAA6AUAHAT_XAADUAABkAAC8AUJDAUIHAUFVAAB8AUHFAADkAAAsAACiAACQAACUAAA-AVAZAUpPAUaBAUZbAUSRAAAiAUUDAAAoAUYHAUXXAACsAACGAACcAABiAUoDAUfRAUebAAAiAABiAUnXAUmHAUjFAAEcAUlVAABCAABuAACiAACGAACoAU_RAU2DAU1bAUuBAAAoAU0HAUxFAAAuAUzVAAAqAAAsAACiAABiAU-BAU9HAU8XAU7bAAAyAABiAABkAACcAACoAACyAAA-AYbXAXGHAV1VAVGFAABGAViZAVJBAADQAVTDAVMRAAAaAVOPAABCAVShAVRjAADMAAEGAADWAVhhAVgjAVXRAADKAVbLAVaPAABCAAAMAVfNAVePAABCAAAMAAAGAADkAADWAV0BAVrRAVmDAAAaAVqjAVphAACOAAA-AADkAVtPAACsAVzhAVyjAVxDAACoAAEEAABAAAA-AADqAWjPAV4BAACsAWSDAWJFAV8RAAAaAV-ZAAEcAWIjAWDNAWChAAD0AAA-AWHLAWGhAAD0AAA-AAAGAAB8AWLRAAAaAWRZAWQjAWPhAAD0AADWAAB8AADqAWcZAWVFAAEcAWbhAWajAWZRAACyAAAWAADkAADWAWijAWhRAWghAACyAAA-AAD8AAD-AW1RAWmDAAAaAWwBAWvZAWqFAAA6AWujAWthAACOAABKAADkAADgAW0FAWzbAAA0AACSAAAsAXFZAXEhAXDjAW-DAW7FAABgAW9BAACoAAAsAXCBAXBFAAA6AAAWAAAMAAB8AABKAADgAYaFAXtDAXcBAXLZAAA6AXTVAXObAAAuAXQRAAAWAXSPAAAsAAAiAXbPAXWbAAAuAXajAXZhAACoAAA-AABiAADgAXshAXrZAXgjAABgAXmRAXjVAAAWAXlPAAEkAAC4AXqPAXpVAABCAAB8AACaAABSAACeAYDBAYCjAX5VAX4bAXzRAAAqAX1hAAA8AX3PAAAsAACkAABUAYBRAX8ZAAA6AYAPAX_bAAEYAABUAADgAADGAACYAYZhAYYjAYXZAYSVAYJRAADKAYNNAYMPAABCAAAMAYRLAYQPAABCAAAMAAAGAYWPAYVRAACyAADGAAC4AABSAACYAACeAABEAaDVAZQRAY3PAYqFAYhDAAAWAYjBAAAsAYlZAABCAYpHAYobAAAqAAAoAABSAY2HAYtZAABCAY1BAYwDAAAMAY0jAYzhAACyAAA-AADkAADqAABEAZPhAZEDAY7FAAAWAZDHAZCZAY_bAAAqAZBjAADKAABiAAA4AABEAZIjAZHZAADKAAA4AZOHAZNBAZMbAAAqAABiAACKAACYAABkAZuDAZhPAZWFAZVbAAAuAABWAZgHAZfjAZaZAABCAZeBAZdbAABYAABWAADqAACEAABEAZthAZsjAZrZAZmFAABgAZqHAZpbAAB0AABWAABEAAA4AACEAABkAZ4PAZ3FAZyBAAAsAZ2HAZ1ZAABCAAECAAAaAADoAaChAaBjAaAFAZ_BAZ-bAAA8AABWAAAMAADoAACEAABkAACAAp-nAiRfAfKlAbxXAaKVAACAAa-RAahDAaYPAaPhAABkAaRjAACEAaTFAADoAaVBAAAMAaXbAABWAAA8AaaFAADoAagBAadHAAAaAafZAAECAABCAAAsAavPAakhAABkAamjAACEAaoZAAA4AauFAarHAABEAatbAABWAAB0AABgAa7FAayHAABEAa0jAACEAa6ZAa3BAADqAa5bAABWAABYAABCAa9bAABWAAAuAbYPAbBhAABkAbNDAbKjAbFHAACYAbHBAACKAbJbAABiAAAqAbMZAAA4AADKAbXFAbQHAABEAbSZAAA4AbWbAbVjAABiAADKAAAqAAAWAbmFAbbHAABEAblZAbeBAADqAbkDAbhjAADkAbjhAAA-AACyAAAMAABCAbwDAbvBAbuZAbrHAABSAbtbAAAoAAAqAABCAAAsAAAWAdHHAb0FAABEAciDAcNBAb4hAACeAb6jAACYAb8ZAABSAcCVAb_PAAC4AcBRAADGAACyAcMRAcJNAcGLAAAGAcIPAAAMAABCAcLPAAAMAABCAADKAcPjAACYAcZVAcSRAADGAcYZAcVPAADgAcXbAABUAAEYAAA6AcbbAABUAchRAcghAcfPAACkAAAsAAA8AAAqAc0BAclhAACeAcnZAABSAczjAcuRAcrPAACaActVAAB8AABCAcyVAcxPAAC4AAEkAAAWAABgAdGZAc_VAc4PAADgAc-bAc7jAABiAc9hAAA-AACoAAAuAdFbAdERAdDPAAAiAAAsAAAWAAAuAAA6AeZVAdsPAdbRAdMZAADgAdOhAABKAdQjAAB8AdWDAdTBAAAMAdVFAAAWAAA6AdaFAdZBAAAsAACoAABgAdrDAdiBAdfFAAAsAdhbAACSAAA0AdkZAADgAdqFAdnjAADkAdphAABKAACOAAA6AAAaAeYBAd_DAd2ZAdxjAAD-AdzRAAD8Ad1hAAA-AACyAd-FAd5hAADWAd7jAADkAd9RAAAWAACyAAEcAeJFAeIRAeDZAADqAeFjAAB8AeHhAADWAAD0AAAaAeXRAeWZAeNjAAB8AeTNAeQLAAAGAeShAAA-AAD0AeVhAAA-AAD0AAEcAAAaAACsAfJFAeuZAedBAADqAenRAemPAehhAAA-AejjAABAAelDAAEEAACoAACsAetDAeqjAADkAeshAAA-AACOAAAaAfIBAe_DAeyhAADWAe0jAADkAe-RAe7LAe4NAAAGAe6PAAAMAABCAe9PAAAMAABCAADKAfHRAfGPAfDhAADWAfFjAAEGAADMAABCAAAaAADQAABGAguhAgBjAfOZAAA-AfmPAfRRAACyAfbDAfUBAACoAfWHAACcAfYXAABkAfabAABiAAAyAfdbAABiAflBAfgHAACiAfkFAfjVAAAsAAAqAAAuAAAoAf2BAfpDAACoAfzRAfsXAACGAfuHAACiAfyFAfxVAABuAABCAAEcAf1bAABiAAAiAf4bAABiAgARAf_DAf8HAACcAf-XAACGAACsAAAoAAAiAgtbAgEZAAA-AgaPAgHRAACUAgRBAgKDAACQAgMHAACiAgQVAgPFAAAsAADkAAB8AgZVAgYFAgVHAAC8AgXXAABkAADUAAA6AAB8AgsRAgjDAgeHAABUAggXAABWAgiBAACQAACsAgrFAgqVAgnHAABOAgpXAABWAAEgAABCAADkAABqAABwAhejAhdZAgybAABiAhIRAg9BAg2DAAD-Ag4PAABAAg8VAg7FAADyAAAuAABKAhHDAhAXAACGAhGFAhDHAACcAhFPAABAAACsAADWAABaAhSDAhLBAAD-AhRPAhOXAAA4AhQHAACcAADiAABmAhcBAhbPAhWHAABSAhaFAhZVAAAsAAAqAAAuAABmAABaAAByAiQZAiPbAh4RAhtDAhkBAAAoAhmPAAAiAhoHAABUAhsFAhrVAAAWAABKAADWAh3BAhwPAAAiAhyHAABSAh2FAh1VAABIAABKAADkAACoAiEDAh7BAAAoAiDPAiCVAh_XAAA4AiBFAADAAADWAAB8AACyAiOBAiNPAiIHAABSAiMVAiLFAAAsAADkAAB8AACyAACoAABwAAByAmrHAkgXAjDVAiWlAACWAiYFAABGAisBAijDAicRAAAaAiePAACsAighAACiAiijAACcAACyAilhAACiAirjAioRAACGAiqPAACsAAEiAADkAi4DAivRAAAaAi3ZAiyjAACcAi2PAi1bAADsAABwAAEGAAA6AjCZAjBhAjAjAi9PAABkAi_RAACGAAAMAADkAADWAAA6Aj1RAjYPAjHDAAAaAjJBAACsAjLhAABkAjRlAjOFAABEAjQjAACGAACoAjXFAjWbAjVZAAAiAAByAABaAADWAjaDAAAaAjoBAjjlAjeFAABEAjiZAjhbAAAyAAAuAABCAjnZAjmhAACiAABKAABCAjslAjrFAABEAAAsAj0FAjzbAjyZAjxjAACGAAB2AABCAABYAAAsAkJPAj4BAACsAkCDAj7jAACcAkBlAj-FAABEAkAhAABkAABuAAB8AkIFAkFlAABEAkHhAABkAAEQAAAWAkVlAkMFAABEAkUBAkTDAkSZAkRbAAAoAAAqAABCAAAWAAAsAkfZAkehAkZBAACiAkdDAkcjAACcAAB8AAAMAABKAABCAlMlAlLVAkkFAABEAk4DAkvBAkoRAADGAkqPAAC4AkubAktZAAAoAAA4AABWAkxRAADGAk3PAk0hAABKAk2jAACcAADYAAESAlCBAk7PAAC4AlBRAk-hAACiAlAjAAB8AAEeAADcAlKPAlJRAlGhAABKAlIjAAB8AACoAADcAAESAAAkAmqVAmBFAlkPAlbRAlSDAAAWAlUhAAC8AlWBAAAsAlabAlZZAAAiAAByAABaAldhAAC8AljjAlgDAACcAliBAAAsAADaAACEAl4RAlnDAAAWAl3hAlqBAACiAl2bAlxNAlwZAlvjAAB0AACKAAA4Al1ZAl0jAAB0AACKAAA4AABeAACIAmAhAl_jAl8BAACiAl-DAACcAAAMAACEAACIAmXDAmMBAmFhAACiAmLPAmIRAAAMAmKjAACcAACEAACIAmWPAmVZAmQjAACcAmURAmTbAAAiAABwAACEAAA6AAESAmpRAmgBAmbhAACiAmfjAmePAACgAACIAADkAmohAmnZAmmPAmlbAAAiAAAuAAESAAA6AADWAADcAAAkAo3XAnYlAmvVAACWAnXFAnEDAmzRAAEAAm9PAm2hAABkAm4jAADkAm8ZAm7bAADSAAAqAADKAnDBAnCZAnBbAAAoAAAqAABCAAAwAnWRAnPPAnIhAABkAnKjAACGAnOZAnNbAAAiAABUAADOAnVBAnShAADWAnUjAACGAAEaAAAwAAC-AAAAAo2FAoNVAn8DAntBAneRAAAWAngPAAAsAnoZAnjbAAAoAnnhAnmjAACoAABwAABmAnshAnrjAACoAABqAAByAnvRAAAWAnzPAnyhAABkAACeAn7ZAn6bAn5hAn4jAAB0AACaAACeAACwAABSAoMjAn_RAACGAoFPAoCBAAAsAoEhAABkAACeAoLbAoKZAoJhAAB0AACkAACqAABUAACYAohPAoYRAoRhAABkAoTjAACGAoXDAoWBAAAMAACeAACYAogDAobhAABkAofjAoeBAACMAACeAAB8AAC-AotRAosZAorBAomjAACGAoqDAopbAAAoAABwAACYAAAwAABCAo1DAo0ZAozBAoybAAAoAAAqAAAwAABCAAC-AAAAAp9FAp8VApZDApKBAo9PAAAsAo_RAAAWApFlApEbApDZAAAoAAA4AABWApJbApIZAAAoAAA4AABWApMRAAAWApYPApTlApSZApRbAADAAABWAABSApXZApWbAADAAABWAABSAACsAprBApcPAAAsApqRApljApglAAB8ApkZApjbAABIAABUAAA4AppZApobAABIAABUAAA4AAAaAp7RAp6PApzlApyZApxbAAAiAABUAABSAp5hAp4bAp3ZAAAiAABSAABUAACeAACsAAAaAAAkAAAAAwsVAtpFAruDAqDRAAAWArBPAqclAqPfAqIBAAAsAqKHAABQAqMXAACAAqOjAADkAACGAqRjAADkAqbbAqUBAAAsAqYHAqXXAABGAACGAqaZAADAAABSAABiAq2bAqfZAADAAqhBAAAsAq1HAqkXAABGAqsNAqnfAABUAqrhAqqjAACCAACEAAA-Aq0LAqvfAABUAqzhAqyjAACCAACEAAA-AAAEAADwArAjAq_XAq6HAABGAq8BAAAsAq-hAACCAACiAABoAABwArlXArEHAABGArcBArPlArIjAADkArKfAACAArObArNZAAAoAABAAABiArXbArSZAAAoArWhArVjAACoAABqAAByArbjArahAACoAABmAABwArkjArjZAribArhhAAB0AACiAADCAADwAACgArtjArsbArrZArqhAAB0AABkAABsAABoAACGAs2HArxXAABGAsNBAr6lAr1fAABQAr3PAAAsAr5hAADWAABkAr8PAAAsAsMZAsFbAsARAABIAsEhAsDjAAB0AACGAABkAsLjAsKRAsJhAABuAABkAABoAABwAABsAspRAsijAsZPAsSlAAB8AsUhAACyAsYbAsXZAAAiAAByAABaAshbAscfAABOAsgZAsfhAAB0AABkAAA4AABcAsobAsnPAsmZAAAiAAD2AACMAAC6As1PAs0ZAszbAsyhAsvlAABKAsxjAAB0AACGAAEOAABoAAEmAAAMAtOBAtNjAtCRAs7lAAB8AtBbAs-hAABuAtAZAABIAAByAAC0AtEPAAAsAtMXAtLZAtKhAtJbAAB0AAC0AACmAADEAAAaAACcAtojAtXRAtWbAtVZAtUhAAB0AACiAADwAAC0AtnXAtmPAtffAtclAACAAteZAAA4AADwAtlhAtkZAtjbAAB0AABUAABSAACiAAAMAAAaAACcAwrHAvuDAu1BAuMfAt5lAtwXAACAAt2PAtzRAAAMAt1jAAB2AACGAt4ZAABSAABsAt7bAABUAuLjAuEXAt_RAAAaAuBPAACsAuDZAABSAAAiAuGhAACoAuKPAuJRAAAMAABoAABkAABwAueXAuPRAAAaAuRPAACsAuZbAuUZAAAoAuYhAuXjAACoAABAAAA-AudjAuchAACoAACUAABiAuqRAuhPAAAMAuphAukjAACoAuobAunZAAAoAAA4AABiAABkAu0bAutZAAAoAuzPAuyhAuxjAACoAACGAAA-AAA4AABWAvthAvWjAu9fAu6lAACYAu8ZAAEUAAA6AvHPAvARAACyAvCXAAD0AvGbAvFZAAB0AAA6AABWAvVXAvKRAAAaAvUZAvPNAvObAAB0AAEYAvTLAvSbAAB0AAEYAAAEAAA6AAESAviRAvhbAvaXAAAaAvePAvdZAAAiAAA6AvgfAABUAAESAAC6AvsPAvrbAvqXAvnfAABUAvpZAADsAAA6AACGAAC6AAEIAADuAwqjAwPRAvylAAB8AwIBAv7XAv6bAv3ZAAAyAv5hAACOAAByAAAuAwDZAwCbAv_PAAAiAwBhAAB0AABkAAAuAwHPAwGhAACyAAByAABsAwOhAwNZAwMbAAB0AAAuAAA6AADWAwpXAwiPAwTBAACsAwhhAwgZAwXfAAA4AwbLAwabAAB0AAAuAwfNAwebAAB0AAAuAAAEAAA6AADuAwohAwnZAwmbAAB0AAAuAAEkAAEMAADmAAEKAAACA0GXAydHAxeRAxJPAwyDAAAaAxCjAw1BAACsAw3hAACyAw9fAw6lAACEAw8ZAAA4AAByAxBZAxAbAAAiAACQAAA-AxIbAxFZAAAiAxHBAACsAAD2AAC6AxLDAAAaAxVBAxUhAxPjAACOAxTbAxSZAAAyAABCAAC6AAB6AxdjAxcbAxbhAxaZAAB0AABCAAB6AABYAAB4Ax-PAx9jAx0DAxtfAxkBAACsAxmhAAD0AxsFAxplAABQAxrZAAA4AAByAADuAxvhAAD0AxzZAxybAADsAAAqAAA-Ax2BAACsAx8hAx7ZAx6bAAB0AAAqAAD4AAD6AAB-AycjAyJDAyIhAyHZAyEfAAEUAyGbAAB0AAAqAABCAAB6AybBAyaFAyZhAyYZAyPlAADWAyTNAySbAAB0AAAqAyXLAyWbAAB0AAAqAAAEAABCAAB6AAAWAAAMAAB-AzjDAzEBAzDFAyslAypRAykfAADoAymPAAAMAyohAADWAAB6AyrjAADkAAB-Ay4PAyvRAAAMAy3jAy2bAyzZAAAoAy1hAACoAAByAAAqAAB8AzChAy7jAACoAzBRAzAbAy_ZAAAoAABCAABwAAB8AABKAAACAziFAzhPAzSfAzNRAzKlAADoAzMZAAA4AADwAzRjAzQZAAA4AADwAAB-AzgZAzbjAzahAzXRAACyAzZbAAB0AAAqAACiAzfbAzeRAAAiAAB-AABiAABSAAC2AAACA0FRA0EFAz9BAz8jAz1PAzufAzrlAACEAztbAABWAAC0Az0bAzxhAACyAzzZAAAiAAA-AABUAz7hAz6bAz5ZAAB0AABCAAC0AAB6AACcA0DPA0CbA0BZAAAiAADwAAC0AAC2AAACAADIAAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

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

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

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

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0643
