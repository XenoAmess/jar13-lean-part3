module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1116

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [832, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [65], [68], [66], [257], [132], [260], [258], [136], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨92, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨858, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50313, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12928, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨14857, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1205, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨294972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295738, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787258, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800944, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨299696, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨25733, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨53257, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1386, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨197996, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247052, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548876, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296202, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308364, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12293, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222464, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296278, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308432, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12678, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨209280, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨304261, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨20585, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196997, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨23097, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨55424, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨42342, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238944, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38243, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234853, ⟨[(0,6), (2,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36949, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37334, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233936, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨218373, ⟨[(0,6), (2,6), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20533, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨20918, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨217520, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨24684, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨210281, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨413701, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨237961, ⟨[(0,6), (4,6), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨547333, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348163, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨237578, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348933, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348544, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨353024, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨592003, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362627, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352899, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13548, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610307, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨55555, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348806, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨13488, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨210154, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨592390, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12377, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨208899, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37258, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14544, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨211082, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨211209, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨300549, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨692229, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨544853, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545488, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199738, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨610950, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610688, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨611077, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨364547, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨365317, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨365190, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨364928, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨299061, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨548944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38501, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360458, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1644, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨540732, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393324, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨917516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542220, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21228, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨236595, ⟨[(0,6), (1,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233555, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53900, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197811, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨198867, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨786492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394373, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327786, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328556, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨352262, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨787669, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨799952, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607488, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨541962, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43141, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428165, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2261, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨198250, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨544777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22105, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨13929, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨541833, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15417, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨217139, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219449, ⟨[(0,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨25862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨328835, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197251, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨296073, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614406, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630790, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨627072, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632112, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨607363, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨631173, ⟨[(0,6), (2,6), (0,8), (1,8), (2,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨360534, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360917, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360841, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197081, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246201, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨931968, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨929801, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405609, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨350346, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨350473, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨219322, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨413785, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨415952, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14476, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330044, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨354572, ⟨[(2,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨3132, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨27660, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨330762, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨21299, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨235107, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22716, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42213, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330298, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨354826, ⟨[(1,6), (4,6), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328117, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨42298, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23141, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨330342, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42169, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨59654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51510, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2390, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨43270, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25321, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨329306, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352346, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨348890, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨800265, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341507, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨787593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218627, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨541369, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328371, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198924, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨361171, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361296, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54099, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20970, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨606899, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨631427, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨631552, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607024, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨590547, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626691, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨606262, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨589910, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25450, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨434176, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295609, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41609, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨866438, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919685, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13619, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨14675, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨349017, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549642, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328169, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨58122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656009, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590217, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656138, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12762, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨341126, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨247306, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590604, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361228, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BmIfAonHAJ2FAAFbAABWAFLlACQTAArVAAKXAACeAAMnAAE-AAghAAPDAAC0AAZBAASPAAAOAAUZAAB-AAWjAACiAAYdAAAQAADgAAbRAAC6AAddAAAQAAfjAACiAAI0AAidAAAQAAoJAAlLAAAmAAnjAACiAAI0AAqjAACiAAI0AAtXAACeAAzJAAwLAAAmAAyNAAAGAAB8AA1jAAFCAB9dABWhABBZAA6BAAA6AA8PAAFEAA-DAAEkABARAAJOAAAEABNNABELAAACABGRAAJOABIDAAEkABMBABLPAAAOAADkAAIqABPRAAJOABRDAAEkABVBABUPAAAOAADyAAIsABsNABZLAAACABjZABcBAAA6ABiRABfDAADeABhPAAFEAAFGAAA-ABrRABmDAADeABqBABpPAAAOAADkAADuAAA-AB8RAB1ZABwBAAA6AByDAADeAB0PAAFEAAFIAB7PAB4BAAAOAB6DAADeAADuAADyAAFKACPnACIhACBRAAJMACDDAAEkACHLACGNAAAiAAEcAABEACORACNLACMNAAAiAAEcAABEAABaAAAaACSjAAFCADcVACVXAADcADbnAC8PACZBAAGMACnRACcDAABQACeZAABoACkLAChJAAAmACjNAAAiAAAkACmhAAC6AADuACxJACqLAAAmACwhACtDAAEkACvZAABoAADYAAA8AC7NAC0LAAAiAC2ZAABoAC6DAC5hAAEkAAA8AADYAAAkADCDAC_RAABQADBhAAEkAAA8ADOJADFLAAAmADNZADIBAAB-ADMRADLhAAC6AAGKAAAEAAAcADaZADRBAAB-ADZNADULAAAiADYRADXhAAC6AAGKAAAEAAAkAAAcAACmAFKdAELLADgJAAAAAD0ZADjBAAA6ADlNAAACADzXADoPAAB4ADuhADrDAAEkADtRAADAAAAEADyDADxRAAECAAA8AAGKAAAkAD2NAAACAEKXAEBhAD6DAAEkAD8RAADAAEABAD_PAABeAAAcAADYAEJRAEEDAAECAEIBAEHPAABeAAAcAADuAAA8AAAkAEtZAEOBAAA6AEehAEXXAESPAAB4AEUDAAEkAEWRAADAAAAEAEdNAEaDAAEkAEcJAAAGAAAsAAB8AEoXAEhPAAB4AEnJAEmRAElDAAECAAGKAAA8AAAsAEsJAErNAAAGAAB8AAAsAFJJAE8hAExDAAEkAEzNAAAGAE7XAE2RAADAAE6BAE5PAABeAAAcAADYAAB8AFIRAE_NAAAGAFHXAFCDAAECAFGBAFFPAABeAAAcAADuAAB8AAA8AAAsAAA0AI7dAHaZAFPBAAA6AGBVAFSTAAAQAFUXAAAUAF2nAFnRAFYDAAAKAFahAAFkAFgLAFdNAAACAFfJAAAAAAAkAFijAAFAAFmJAFlNAAAGAAHiAAEuAFtLAFqNAAACAFsJAAAAAAAkAFvjAAFAAF1hAF0JAFzNAAAGAAHiAAEuAAA8AF8LAF5NAAACAF7JAAAAAAAkAGAJAF_NAAAGAAAiAAAwAGvXAGEPAAB4AGGTAACeAGcJAGTDAGKNAAAGAGMLAAAAAGSjAGPhAADSAGRRAAECAAC6AACiAGbjAGWNAAAGAGaRAGZhAAIAAAGGAAAEAACiAGujAGnhAGgnAAFAAGiDAADSAGmLAGlNAAACAAEAAAAsAGtLAGqNAAACAGsnAAFAAAEAAAAsAACiAHZnAHGLAGzJAAAAAG1NAAACAHFTAG-hAG5RAAJMAG7DAAFiAG9PAAFEAAAEAHAPAAFEAHEDAHDRAADeAAC6AAGGAAAkAHWTAHPhAHKRAAJMAHMPAAFEAHODAAFiAAAEAHVRAHSPAAFEAHUDAADeAAGGAAC6AHYjAAFAAACiAAEKAIIVAHdTAAAQAHfXAAAUAH7nAHmLAHjJAAAAAHlNAAACAAAkAHojAAFAAH6PAHzRAHsDAAAKAHuBAAASAHyJAHxNAAAGAAHiAAEuAH5hAH2BAAASAH4DAAFiAADYAAA8AAAcAIDJAH-LAAAAAICjAIBNAAAGAAAiAACmAIHNAIGLAAACAAAwAAAkAIqTAILXAACeAIpnAISJAIPLAAAAAIRNAAAGAAB8AIUjAAFAAIoLAIXNAAACAInPAIgRAIbBAAAOAIdDAADeAIfhAAJMAADuAImhAIjBAAAOAIlDAAFiAAIsAAC6AADyAAEuAAEKAI6jAIzJAIunAAFAAIwNAAAGAIyLAAAAAAAiAI1nAAFAAI5LAI4NAAACAAEAAAAsAACiAJPTAJOjAI_nAAFAAJBXAACeAJNVAJINAJFLAAEmAJHJAAAGAABEAJMLAJLJAAAsAAEgAAAWAAAaAADWAJ1jAJSnAAFAAJ0XAJtJAJWNAAAGAJchAJbLAJaVAAHEAAA0AAAWAJsRAJfDAAECAJnBAJmLAJjPAABeAJlVAAHEAAA0AAAWAJrZAJqPAAB6AADMAAC4AADGAJzVAJyLAJxNAAB8AAEgAABEAAA0AAHWAADWAWsBAJ5ZAAB-AOrPALkVAJ9lAAGMAJ_dAAASAKlbAKCTAAIiAKKLAKFJAAHgAKHNAACoAKJXAABeAAAkAKYnAKRhAKODAAFiAKQRAAI6AADeAKTjAAJCAKXRAKWDAAAEAADSAAA8AKkNAKbJAABmAKfhAKeXAABeAAAwAKjDAKiRAAAEAAEsAAEqAAAWAK5nAKwhAKvjAKqDAAFiAKsRAAI6AKuTAAI4AADeAADWAK4jAKzTAAI4AK3DAK2RAAAEAADGAAFcAADWALRLALQjALFDAK-NAACoALAXAABeALETALDJAAAsAAEgAAHWALPhALINAACoALOJALLTAAAsALNRAAA-AADeAAEgAAFcAADWALjNALiJALhjALahALXTAAAMALZXAABeAAHWALgDALdRAAAEALfTAAAMAADGAAFcAADWAABEAAAWAM-TAMLhALwDALpRAAAEALrXAABeALtnAAFiALvlAAEkAAEKALyXAABeAL4RAL1nAAI6AL3lAAGgAAEKAL6bAAIiAMKdAMBNAL-LAAACAMAJAAAMAAFOAMJJAMILAMFlAAIgAMHnAAH8AAEKAAB8AAHoAAGCAMNXAABeAMtnAMQjAAI4AMkLAMZNAMUdAAACAMWbAAIiAMYlAAAiAADWAMdRAMcDAAAEAADSAMjJAMgbAAIiAMidAAH8AABaAAFKAMoRAMnDAAAEAADSAMsJAMrNAAAMAAB8AAA-AM9RAMwDAAAEAM8dAM3NAM2lAM1jAAIoAADSAAEKAM7lAM6jAAIoAADSAAEKAAAaAADCANghANBXAABeANNnANINANFDAAFiANHRAAI6AADeANKRAAI6ANMDAAFiAADeANfdANelANdjANYJANTNAAFUANVbAADWANXLAAEuAAB8ANaDAAEkANcRAAGgAADeAACmAAEKAAAaAOQRANjXAABeAOBnANyNANvjANobAAJCANqJAAGkANuLANtdAAACAAA0AAAsANxDAAAEAADSAOALAN9jAN2bAAJCAN8JAN5DAAAEAN7lAAEuAAC0AAAkAN_DAAAEAADSAAB8AOPdAOOlAONjAOKJAOHbAADWAOJDAAAEAADoAOMDAAAEAADoAACmAAEKAAAaAOmnAOljAOUbAAJCAOklAOdJAOYNAAFUAOaLAAEuAOcXAABeAAB8AOjLAOgNAAAiAOiXAABeAAAkAAAsAAC6AAA8AOqdAOpXAABeAADCAAFkAS3bARydAP9TAOwVAAA0AOyXAABOAPORAO1DAAI2AO7jAO4nAAI0AO6lAADWAAEKAPFNAO-JAABmAPALAAACAPEhAPDlAADGAAEuAADSAPNhAPMLAPJJAABEAPLnAAIOAAGkAAB8AADSAPoNAPbnAPSjAAI0APULAAACAPWJAABmAPahAPZDAAFiAAFOAAA-APnlAPejAADWAPmhAPhDAAEkAPjJAABmAPlLAAACAAFOAADCAAEKAPujAPrlAADWAPtnAAI0AAEKAP4hAP3LAPyJAABEAP2DAP1nAAFiAAGkAAHoAAB8AP8JAP7LAABEAAB8AAFKAQhjAQAnAAI0AQClAADWAQWVAQFXAAAUAQLhAQIRAABaAQKDAAC8AADeAQRJAQOLAABEAQQNAABmAAAiAQVNAQULAAACAAAwAAAkAQcJAQZNAABmAQbLAABEAAAiAQgLAQfNAAACAAEAAAAsARHVAQkXAAAUAQ0RAQnDAAAKAQznAQwNAQrLAAACAQtJAABmAQvhAAFkAADSAQyhAAFkAADSAACmARGhAQ_NAQ4LAAACAQ6JAABmAQ-DAQ9lAAEkAAEuAADeARFJAREDARDnAAFiAACmAADeAAAkAAA8ARdJARKNAABmARMLAABEARclARVhARUXARRDAAEkARTRAADAAADeAAB8ARbRARaXARZDAAECAADSAAB8AAA8AACiARxLARgNAAACARwnARphARkDAAFiARoRARnXAADCAAAkAADeARvRARuDARtXAAECAAAkAADSAAA8AAGkAAAsASITAR1XAABOASHnAR4jAAJCASGVAR7lAAJAASBJAR-LAAAsASANAABmAAByASFLASENAAG6AAG4AAEuAABGAADgASenASblASaVASNXAADcASPjAAIeASVDASSRAABQASUhAAEkAAA8ASZRASYhAAC6AADSAADeAABGASdjAAJCAACsAS2VASvhASuXASjlAADcASpLASmJAAE2ASoNAAB8AAEGAStNASsJAABmAAB0AAAWAADgAS1RAS0DASzXAAECAADgAAEOAAEQAABGAVhdAT2VAS7XAAAUATPRAS-DAAAKATOTATHhATCnAAFkATElAAC6ATGjAAA8AAGoATNjATKnAAD2ATMlAACiAAIkAADSAAAcAT1TATgjATZNATUnAAD2ATYDATXhAAJKAADCAABkATfDATchAAJKATenAAD2AADCAABkAT0hATrNATkLAAACATqDATnlAAEkATpnAAFiAAGoAABkATzJATyDATvlAAEkATxLAAAsAAGqAABkAADyAABqAAAcAU-lAUdLAT6NAAACAUcTAUNJAT-XAAAuAUGRAUBhAAEsAUDDAAAoAUFjAAEuAADSAUMDAUJhAAEkAULjAAEuAABqAABkAUbXAUQjAACkAUWhAUTDAAEkAUVRAADAAABkAUaDAUZRAAECAABqAADSAADyAAAcAU9JAU8TAUtNAUijAAFUAUoRAUlhAAIEAUnDAAAIAADSAUshAUrDAAEkAABkAABqAU7XAU0hAUxDAAEkAUzRAADAAABkAU2jAACkAU6RAU5DAAECAADSAABqAAB8AAAcAADkAVgTAVfjAVMnAVHRAVEhAAA8AVGDAAI-AAJIAVLDAVKhAAFiAAC6AABkAVeXAVTJAVQNAAAkAVSLAABYAAAiAVZDAVYLAVXNAAACAAFgAADkAVdLAVcNAAACAAFgAADkAAEKAAFSAAAcAWrTAWElAWDVAVmXAADcAWCnAV1RAVqDAABQAVwJAVtNAAEAAVvLAAAsAAByAV0LAVzNAAAiAADyAABEAV7JAV4NAAEAAV6LAAAsAAByAWBDAV-hAAEkAWAjAACiAABqAABkAADgAABGAWSnAWRjAWMRAWJhAAA8AWLDAAI-AAFcAWQDAWPhAAFiAADEAABkAADWAWqXAWlhAWkjAWdJAWYNAAAkAWcLAWbVAAAsAABGAAAWAWjLAWgDAAGEAWiRAAA8AABkAABEAADWAWpRAWoDAAECAAFcAADEAADgAAAcAgODAcVTAX0bAWxRAAJEAWzXAABOAXVVAW8jAW3lAACiAW5nAAJCAW7hAAC8AADCAXIJAW_NAABmAXBlAAJAAXDLAAAsAXHnAXGhAAFiAAG-AAAiAXKlAAJAAXONAXNLAAG6AAEuAXUPAXTnAXShAAFiAAFKAAGkAAFwAXvnAXYjAAJCAXahAAFiAXuPAXlNAXeJAABmAXkLAXhdAAACAXjZAAAcAACUAAA-AXtLAXoZAAAcAXsdAXrJAABEAAFKAACUAAB8AABwAXzhAXylAAEkAAEKAADCAZylAYDVAX4XAADcAX6RAABQAX8hAAEkAX-jAACiAYCPAYBZAABoAABUAABwAY1JAYGhAAEkAYUXAYJLAAAuAYLjAACkAYNRAAECAYTdAYSPAYRZAAB4AABUAABwAABaAYaRAYXLAAAoAYZNAAAIAAB8AYsdAYjNAYejAAFUAYiPAYhZAAEIAABUAABwAYrLAYqZAYnPAAA2AYpjAAEuAABwAABUAAB8AY0nAYzjAYwNAAFUAYyLAAEuAAB8AABaAAAaAZddAY4hAAEkAZGXAZFZAY8PAAB4AY-jAACkAZELAZBNAAACAZDRAAECAABwAAAgAABUAZSNAZJLAAACAZRPAZQZAZNRAADwAZPjAACsAAA-AABUAAAgAZcPAZXRAZWZAADwAABUAZbjAZaZAACsAABUAAFKAAFwAZrnAZghAAEkAZqPAZpZAZkXAAB6AZmRAADwAZojAAD-AABaAABUAAA4AZxXAZuhAAEkAZwRAAECAAFkAAAaAbMdAajVAaMnAZ3RAAAKAZ5XAAAUAaBNAZ8LAAACAZ-jAAD2AaAJAAAYAAEuAaDhAAFiAaFjAAD2AaLPAaKJAaJLAAAsAAG-AAFKAABwAaOXAAAUAaQRAAAKAaaLAaVPAaUZAABGAABUAaZjAaYhAAJKAADCAAImAaihAadjAAJKAahPAagZAABGAABUAAImAADCAa3PAa2ZAanXAAB4Aa1nAaqRAADwAayNAatJAAEGAavLAAACAaxhAAFiAAC6Aa0hAAFiAAC6AAEKAABUAbLjAa-nAa7RAAI-Aa9hAAFiAAC6AbKXAbFJAbCNAAAkAbELAABYAAAiAbJLAbINAAACAAFeAAAgAAEKAAFQAcUjAbnnAbQRAAI-AbShAAFiAbmZAbVPAAD-AblVAbeJAbZNAAGkAbbLAAAsAbdXAACmAAG-AbkLAbhNAAI8AbjXAACmAAFwAABEAAA4AABUAcFNAb0XAbrJAAAkAbzLAbuVAAB8AbwRAAECAbyhAAGEAAC6AABEAcEVAcDZAb8JAb5RAAAIAb7hAAFuAADCAcCLAb_RAABAAcBhAAFyAADCAABEAABUAAAaAcTLAcKVAcJJAAAsAAEgAcSXAcRPAcORAAECAcQhAAGEAAC6AAA4AAAaAAAWAADWAeLVAcoXAcZlAADcAcbdAAAUAcfZAcePAAB6AAAOAcnbAciRAAECAcmhAcljAAC8AACqAAC-AABUAdGRAcrdAAAKActlAABQAc3nAcyZAcxPAADwAAAOAc2bAc1jAAJCAACqAABUAdFZAc-NAc9bAc8PAADwAAAOAAHWAdELAdDbAdCJAAHaAAAkAAHWAAAWAAC2AdshAdJnAAFiAdXNAdWjAdNbAAC8AdVZAdQlAAEkAdUdAdTPAABGAAAOAAHWAABUAACmAdldAdalAAEkAdkjAdjJAdebAAC8AdiPAdhZAABGAABUAAAOAAAkAACmAdrZAdqbAdpjAAC8AACmAAHWAAC2AeKjAeJnAdwbAAJCAeANAd3LAd0dAAACAd2lAAAiAADGAd5JAAGkAd_ZAd-PAd9dAABGAABEAAAOAABUAeIPAeHZAeElAABoAeGdAABGAADGAABUAAAOAADCAAA8Af1dAf0PAepXAeQZAAB4AeobAehjAeUlAADWAeWnAAI0AecJAeZNAABmAebLAABEAAAiAegLAefNAAACAAEAAAAsAelhAeklAAEkAACiAenRAAECAAA8AABUAfLNAe-nAetLAAACAezjAewbAAI0AeyJAAGkAAAsAe1hAAFiAe9JAe4bAABmAe8RAe7ZAADwAABUAAA8AAAsAfKlAfBhAAEkAfJjAfEbAADWAfGLAAACAfIJAAFUAAAsAACmAAEKAfnnAfOhAAFiAfcjAfRbAAI0AfbLAfaJAfZZAfWRAADwAfYlAAEuAAC6AABUAAAkAAB8AfmLAflRAfkJAfhZAADwAfjbAABEAABUAAAkAAA8AAB8AfzlAfyjAfrbAADWAfthAAEkAfxJAfwLAAEuAAB8AAAkAACmAAEKAAAOAgFnAgEbAf5jAAJCAgDlAf8hAAEkAgCPAgBZAgARAADwAAA8AACyAAAOAACiAAA0AgNXAgMZAgLjAgKPAAB6AAAOAAD2AACyAAAaAlcTAiXbAgSXAABOAhcVAg7jAgWlAACiAgYnAAJCAgadAAA0AgwhAgnNAgeLAAG6AgkPAghZAAAcAgjJAABmAACWAgmRAAA8AAAEAgvLAgqJAAAsAguPAgtRAAA8AAHoAAFwAAAWAg6ZAg1LAg0PAAAcAADIAg5NAg4JAABmAAEqAAAWAAC4AhPJAg-dAAA0AhOhAhBlAAJAAhDLAAAsAhFNAABmAhNnAhMZAhJPAAAcAhLRAAIOAAAEAACqAAAWAADSAhbhAhSlAAJAAhWNAhVLAAG6AAEuAhanAhZRAAIOAAHoAAGkAADSAh6nAhfjAAJCAh5hAhiRAAIOAhuJAhlNAABmAhtPAhoZAAAcAhsdAhrLAABEAAB8AACSAAAEAh4LAh3NAhydAAACAh2PAh1ZAAAcAACSAAAEAAHoAAFOAADSAiOhAiNlAiMdAiFJAiAjAADWAiCLAABEAiENAABmAAB8AiHRAADGAiLNAiKLAAACAAFOAAHoAAAaAAEKAiWPAiVdAiUlAiTjAADWAADSAAEKAAAaAADIAkLdAjAXAibVAAAUAifPAieZAAB4AABUAixlAiqLAijJAAAuAiljAACkAiphAioRAADAAAAEAADSAiwRAithAADAAivjAACkAADSAAAEAi_hAi4JAi3RAi2jAAA8AAFQAAAEAi-LAi9jAi8RAAA8AAAEAAFQAAAgAAGGAjePAjdZAjEVAABGAjKJAjHNAAEIAjJLAAB0AAB8AjYRAjRhAjOnAAEQAjQlAADEAAEKAjXjAjUnAAD-AjWlAACsAAEKAADSAjcLAjbNAAACAAHoAAFOAABUAj4hAj3RAjoVAjjnAAFkAjllAAC6AjnjAAA8AAImAjyJAjvlAjsNAAIEAjuLAAEsAAB8AjxjAAA8AAFQAj2NAj1LAAACAAAgAAFwAAAEAkKjAkJnAj8VAAD2AkCNAj_LAAACAkBJAAGkAAAgAkIJAkHlAkGLAAEuAAB8AAGGAAFwAADIAADSAlbZAlKVAkrlAkQXAADcAkaJAkTjAACiAkZhAkWRAAC6AkYPAABoAAAEAADSAkinAkdPAABoAkhNAkgLAAAiAABEAAFwAkqhAkpNAkmPAABoAkoRAAC6AAAEAAEgAAGOAlJhAlIjAk9NAk0JAkxRAAA8AkzPAAEIAAAEAk8LAk3nAAI8Ak5PAACKAk7RAAA8AAAEAABEAlDnAlARAAA8AlCPAAD-AAAEAlHLAlGJAAAsAAEgAAAWAADWAAFcAlUhAlTPAlSRAlPnAAGSAlRXAAB6AAAaAAGCAAA4AlanAlZjAlYPAAD-AAA4AADSAAGOAABUAomPAmvZAlgXAAB6AmOVAl1hAl0RAlllAABoAlnnAAGSAlzjAluLAlrJAAA-AltNAACKAAAkAlyNAlxJAACQAAAwAAAiAACmAADeAmNnAmCNAmBjAl6bAAJCAl8LAACKAl-lAABoAmAJAAGkAAEqAADSAmMjAmFlAABoAmLLAmIbAAJCAmKdAABGAAFcAAHeAADSAADoAmmnAmlRAmShAAGSAmkjAmVbAAJCAmdNAmclAmZJAAFUAmbLAAAiAAAsAAC0AmjLAmiJAmhlAAEuAAC0AAAkAAB8AADSAADeAmuhAmtdAmslAmrRAADEAADeAAEKAAAaAADoAoDdAoCbAnRjAm0nAAI0Am2lAADWAnCJAm9VAm6LAABEAm8NAABmAAAiAm_NAABmAnBLAABEAAAiAnMhAnHVAnGRAABaAADeAnLLAnKNAAACAAEAAAAsAnQLAnPNAAACAAIaAAEqAnpJAnUNAABmAneXAnXVAAAUAndhAncRAnblAADAAACiAADeAADSAnohAnhLAABEAnnVAnmRAnllAAC6AAHiAADeAAB8AADSAoBhAn2VAntXAAAUAn1NAnwLAAACAn0RAnzlAAC6AAEuAADeAAAkAoALAn5NAAACAn_XAn-RAn9lAADAAACiAADeAAAkAAAsAADSAABUAolbAoSnAoHjAAJCAoRhAoQVAoPlAoMXAADcAoORAAC6AADeAACqAACyAADSAokhAojVAoiXAoXlAADcAodLAoaJAAE2AocNAAB8AAEEAohJAogNAABmAAAWAACWAAC2AACyAADQAABUAAAOBEhXA5WnAt_TAr4dAotbAABOAqHZAowPAAB4AoyVAAAUApYBAo1FAACwApHhAo4DAADQApANAo7LAAACAo9JAAAkAo_RAADCAAFOApCRAADCApGLApFJAABYAAAGAABAApNLApKNAAACApMJAABYAAAGApPjAACmApXDApSRAADUApWJApVNAAAkAABCAAA-AADSApuLApbJAABYApdNAAACApfjAACmApnhApmFApjDAADoAplRAADCAAAEAAAGAptDApsFAprRAADeAAGiAAAGAAFuApwjAACmAp8hApzRAADCAp7DAp2FAADoAp6JAp5NAAAkAACoAAAgAAAEAqAJAp_NAAAkAACoAqGFAqFDAqERAADeAAA-AAFGAAAgAqJVAAAUAqnLAqMJAABYAqONAAACAqQjAACmAqchAqbFAqUDAADoAqWRAADCAqaPAqZBAAAOAADsAAJGAAAGAqmBAqlDAqkFAqhPAAAOAqjRAADeAABqAAAGAAFuAADsAqpjAACmArNhAq4FAqtDAADoAqvRAADCAqzJAqyNAAAkAABAAq3PAq2BAAAOAAIqAADkArENAq7JAAAkArDPAq-RAADCArCBArBDAADIAAFOAABUAADkArMPArLBArIDAADIArKRAADCAABAAABUAADOArfNArQJAAAkArePArdRArYDArVBAAAEArXFAADeAABUArcFArbBAAAOAADuAADSAAA-AADkArvPAroFArjBAAAOArnDArmRAADeAACgAADuAruDArtBArsRAAAEAABCAABUAADSAr3BAr2DAr1FAr0RAADeAABqAADOAADmAACoAt6lAr7jAACkAr9VAADcAtLhAsARAADAAsmDAsDFAADoAsTPAsGBAADIAsOJAsJLAAAuAsLNAAAkAsNZAAB6AABuAsQZAAB6AsSbAABOAABUAsdJAsWLAAAuAsYNAAAkAscBAsbZAAEUAABGAACoAslZAsgBAAEUAskLAsjNAAAiAAAGAAAgAABGAs8LAspJAAAuAszPAssZAAB6AsyBAsvFAAAOAsxNAAAiAAAGAACSAs7ZAs6BAs3FAADaAs5NAAAiAAAGAAAEAABGAs-bAABOAtKFAtFZAtCBAADaAtEPAAB6AAAEAtJBAtIPAAAOAABGAACSAAGCAthJAtOLAAAuAtQNAAAkAtSbAABOAtgFAtZZAtWBAADaAtYPAAB6AACoAtfRAteBAtdPAAAOAABGAABuAABaAACcAtjbAABOAt5LAt2FAtvZAtoBAADaAtuRAtrDAADeAttNAAAiAAFuAABaAt1RAtyDAADeAt0NAAAiAAFuAABaAt4NAAAiAAAGAABEAt8bAABOAt-jAACmAADWAyTVAuCdAAAUAuElAADcAv-bAvBJAuINAABmAuKLAAE2AuwFAudhAuODAAGQAuWZAuRPAAB6AuTBAABUAuVRAADCAAAEAucBAuZPAAFoAubRAADCAAIIAABuAunZAugBAABUAumDAujRAAHqAulPAAB6AAIyAAFYAuvBAuqPAAFoAuuRAutDAAHqAAFYAADEAABuAu-hAu7ZAu0PAAB6Au6BAu3DAAIWAu5RAADCAADeAAAOAu9jAAJCAAEwAvAjAAJCAAEwAvrhAvaFAvFRAADCAvHDAAGQAvRBAvKZAABUAvMPAAFoAvQLAvPNAAB8AAAIAAB0AvZNAvULAAB8AvYPAvXZAAB6AAHKAAAEAAAIAvqNAvdLAAB8AvnZAvgPAAB6AvmBAvjDAAIWAvlRAADCAADeAAAOAvpjAAJCAAEuAAAGAvtjAAJCAv9LAvwNAAB8Av8DAv3BAv2RAv1FAAHqAAAGAAA8Av7PAv6ZAAB6AAG2AAAMAAFuAAEuAxIZAwnhAwCRAADCAwSNAwFPAAB6AwRjAwMBAwJDAAIWAwLFAAD8AADeAwQDAwPFAADSAAAOAAAEAADWAwcDAwVBAAIWAwXPAAB6AwbFAwajAADSAADWAAAOAwmFAwlJAwgPAAB6AwkBAwjjAAD8AADWAAAEAAAIAADeAwvNAwqLAAB8AwuJAwtjAAGkAADWAABEAw9DAw8RAwzBAAFWAw1PAAB6Aw7LAw6FAw5JAAFOAAAMAAAOAAHsAADGAxHFAxGJAxBPAAB6AxFBAxEjAAD8AADWAADMAAHwAAFcAxshAxRNAxQjAxNJAAGkAxPLAAB8AABEAADWAxfBAxePAxVDAADIAxXRAADCAxdLAxcFAxbJAAAgAAAIAADeAAIcAAAcAxrLAxqFAxpJAxkRAADCAxoDAxnjAADSAADWAADYAADsAABUAABuAySPAx_BAx-RAxxDAAAEAx9FAx4JAx1NAAFwAx3LAAAgAAFYAx8LAx7NAAB8AAHwAABEAAFcAADGAyRDAyINAyHjAyEJAAGkAyGLAAB8AABEAADWAyQFAyPJAyOLAyNRAAFOAADGAABuAADsAABUAAC4AAAcA17PAyWZAAB6AzsbAyZjAAJCAzJhAyyFAydDAAGQAyfRAADCAypNAyiJAABmAyoLAyldAAACAynBAAFoAACSAAAsAyxJAysBAAFoAywLAyvdAABEAACSAABAAAAIAy8NAy5LAy2dAAACAy4lAAAiAACiAy7JAABmAAAsAzILAy_RAADCAzHDAzCBAADIAzGdAzFJAABEAAAGAACyAADeAAEmAzTNAzMJAABmAzSLAzPdAAACAzRlAAAiAACiAAAsAzhDAzgRAzXFAAHqAzfLAzaBAAAEAzedAzdJAABEAAAGAACyAAEmAAA8AzrLAzqFAzpJAzmBAAFoAzodAABEAAH6AAFuAADSAAFyA1IBA0LhAzwDAADIAzyRAADCA0KFAz7NAz2JAAFwAz6LAz5dAAACAAA0AAAsA0JLA0EjAz_lAAFqA0DJA0CdAAFsAAA0AAAIA0IdA0HJAAFsAAAIAAA0AABAAADeA0xlA0ajA0PFAAFqA0VNA0SJAAFUA0ULAAAiAAAsA0ZLA0YJAAEuAAAGAAEmA0wRA0nLA0eNAAAiA0gDAAAEA0mFA0lJA0kdAAFsAAA0AAFuAADSA0pDAAAEA0vNA0uJA0tFAAFwAADSAAAsAAFyAAA8A1HRA00DAAAEA0-NA09dA04LAAACA08JA07FAAFwAAC0AAAsAAA0A1GFA1FJA1ELA1DdAAFsAAA0AAFYAAHuAAC0AAC6A16dA1fNA1MLAAACA1eJA1PjAAGkA1XhA1SRAADCA1WDA1VFAAIaAABUAADYA1dDA1cRA1bFAAHoAABUAAA8AADuAAAsA15LA14JA1phA1oFA1lDAAIYA1nRAADCAADYAABUA1zDA1yFA1tRAAHmA1xjA1wlAAEuAAC6AAA8AABUA13jA12lAAEuAAH2AADuAADsAAF4AAA0A3TbA1-jAAJCA2uhA2XFA2CDAAGQA2KNA2FJAABmA2JLA2IlAAAiAACiAAAsA2MRAADCA2WBA2VLA2QZAABUA2UdA2TJAABEAAAIAABGAABAAAAEA2fNA2elA2bLAAAiA2dJAABmAAAsAACiA2tBA2sLA2jRAADCA2rDA2mZAAIWA2qdA2pJAABEAAAGAABGAADeAAEmAAAOA22NA2xJAABmA21LA20lAAAiAACiAAAsA3GDA3FRA26FAAHqA3EBA3DLA2-ZAAFWA3CdA3BJAABEAAAGAABGAAEmAAAOAAA8A3SLA3RBA3QFA3PJA3MZAABUA3OdAABEAABGAAFuAADSAAGKAAFyA5VZA4aBA3rhA3YDAAIWA3aRAADCA3qFA3jNA3eJAACMA3iLA3hdAAACAAA0AAAsA3pLA3oJA3ndAACWAAA0AAAIAABAAADeA4ZdA36NA3vLAAACA35JA3yFAACMA30jAAGkA34DA33RAADUAAA8AADSAAAsA4IDA39RAADUA4HjA4AFAAD8A4GLA4FJA4ElAAEuAAC6AAAGAAEmAAA8A4QFA4LjAAD8A4PJA4OLAACWAAFyAAFuA4YLA4XJA4WjA4VlAAEuAAC0AADSAAAGAAEmAAA0A4yNA4xdA4eLAAACA4wJA4hjAAGkA4phA4oFA4lDAAIaA4nRAADCAAAEAAAOA4vDA4uFA4tRAAHoAAA8AAAOAAGKAAAsAAA0A5ULA5TFA4-hA43RAADCA49DA48JA47dAAIYAAA0AAAMAAAEA5KlA5JJA5CjAAEuA5IRA5HDA5GdAAHmAAA0AAGKAAA8AAAMA5SDA5RRA5QdA5PJAAHmAAAMAAA0AAC6AAGGAAAOAACoAAAcBAAdA9FlA6qTA5bVAAAUA59JA5eLAAAuA5gNAAAkA50hA5jRAADAA5tPA5mZAAB4A5ojAACkA5sFA5rDAADqAABAAAFAA5zDA5wFAADqA5yjAACkAAFAAABAA52jAACkA58FA57RA56DAADeAAFiAAGUAAFAA5_jAACkA6pFA6QZA6DBAACwA6FPAAB4A6LhA6IDAADqA6KRAADAAAAEA6PRA6ODAADeAAFiAAI6A6ghA6TbAABOA6fNA6WLAAACA6YDAADqA6ePA6bBAAAOA6dRAADAAAIqAADkAAGkA6oDA6jRAADeA6nNA6mLAAACAAA-AAGkAAFiAAFAA6sVAAAUA7wjA7PJA6wNAAFUA6ybAADWA7GZA61PAAB4A7DBA6-DA65hAAC4A67FAACqA69RAADUAAJMA7AFAACqA7CLAAEuAAEmA7FLAAEuAACoA7ILAAEuA7OFA7NBA7MPAAFqAAAcAAF4AAEmA7dPA7SZAAB4A7UbAADWA7YNA7XLAAACAAAsA7cFA7bBAAFqAADsAAAGA7fbAADWA7jNA7iLAAACAAAsA7vBA7uZA7rDA7ohAAC4A7qRAADUAAIUA7tFAACqAAAGAAAcAAAMA8iRA8HPA70ZAAB4A8GFA8DDA78JA75LAAHmA77NAAHoAAI8A7-bAAHkA8CNA8BLAAACAAAsAAGkA8FhAADAAAFiAAFAA8VNA8UFA8RDA8MJAAHoA8ObAAHkA8QLAAACAAAsA8ThAADAAAFiAAFAA8hBA8gFA8dDA8aZAADUA8cbAAHkAAAcA8fhAADAAAFiAAFAAAI4A9EhA9DDA9CFA8zBA8oZAAC4A8uJA8rLAAEqA8tNAAGcAAI8A8yLA8xNAAACAAGkAAAsA87NA82JAAGcA86PA85LAAACAAAsAAI4A9BPA9AJA8_LAAEqAAI8AAGkAAI4AAFAAAI-AAA8A9HVAAAUA-hTA94NA9LJAAAkA91FA9SZA9PBAACwA9RPAAB4AAH4A9UbAABOA9oPA9fDA9YRAADeA9ehA9bjAADSA9dBAAAOAAGsAAC6A9nRA9iBAAAOA9mjA9lhAAA8AAFiAAGsAAGIA90jA9vDA9sRAADeA9uhAADSAAC6A9zRA9yhAAA8AAFiAAGIAAFSA93LAAACAAFMA-cFA-RBA98ZAACwA-IDA9_RAADeA-HLA-CPAAAOA-EbAABOA-GJAABYAAFgAAAiA-QLA-LJAABYA-NPAAAOA-PbAABOAAFgAAAiA-bPA-UZAAB4A-aLA-XbAABOA-ZJAABYAADsAAAiAAH4A-gLA-fJAABYAAAGAAAiA__FA_aNA-9PA-mZAAB4A-yRA-vJA-qDAAHoA-sBAAFwA-ubAABmAAH0A-xLAAACAAAsA-8DA-5JA-2BAAFwA-4bAABmAAH0A-7LAAACAAAsAAGIA_ZBA_ORA_FDA_CZAADUA_EbAAHkAAAcA_LJA_IZAACMA_KbAABmAAAcA_NLAAACAAAsA_YjA_VJA_SZAACMA_UbAABmAAAcA_XLAAACAAAsAACiAAH4A_-JA_9LA_sPA_fZAAB4A_nDA_iRAAHmA_kBAAFsA_mbAABEAAH0A_pBAAFsA_rbAABEAAH0A_8BA_1DA_wRAAHmA_yZAACWA_0bAABEAAAcA_7RA_4ZAACWA_6bAABEAAAcAAGIAAH4AAAiAAEAAAE-BBwTBAXlBAEVAADcBAGbAABOBAWFBAThBAOJBALNAAAkBANLAAAuAAAWBAQDAADqBASRAADAAAFmBAVjAACkAAI0AABMBAZbAABOBBvFBBANBAvBBAeJAAAkBAujBAlRBAiDAADeBAkhAAA8AAFiBApVBAoLAAB8AABEBAthBAsDAADSAAFmAAC6AADWBA_ZBAyPAAB6BA-VBA9jBA2JAAAkBA6DBA5LAAB8AABEBA8LAAB8AABEAADWAAF6AAF0BBujBBtLBBWBBBNDBBGRAADeBBIPAAAOBBKhAADSBBMZAADaAADEBBVhBBQRAAA8BBUVBBTJAAAsAAEgAAFmAAFiBBihBBbVBBaJAAAsAAEgBBhPBBeDAADSBBgRAAA8AAFmAAF6BBsDBBlRAADeBBrPBBqVBBpJAAAsAAEgAAC6AAI6AAFiAAAWAADWAABMBDWVBBzlAADcBDDFBCkNBCPbBB4JAABmBB6LAAB8BCKPBCBRBB-BAAFoBCAZAAB6AAF0BCJhBCEBAAFoBCIDBCHZAAB6AAF0AAAqAAEsBCOBBCNZAABUAAB0AAH8BCjjBCahBCXJBCURAAFKBCWDAADSAAIwBCZLAAB8AABEBCiRBChDBCeJAAHoBCgLAAB8AABEAAFiAADGAADWBDCLBCzbBCoJAAE2BCuBBCrPAAFoBCtZAABUAAEGBCyPBCxZAAB6AAF0AAAMBDBjBDAJBC7hBC4DAADSBC6RAAA-AAIwBC_DBC-RAAFOAADGAAFiAAEgAADWAAAWBDNLBDMjBDLbBDIJAAE2BDKNAAB8AAAGAABMAAEyBDVJBDUjBDTNBDSbAABmAABMAAAWAAEyAAEoBEgFBEfjBECJBD9BBD0RBDlPBDeNAAFwBDglAAFqBDiDAAAEBDkbAAFoAAA0BDpNBDoZAACMAABGBDzbBDsDAAHqBDulAAIeBDyLBDxZAABUAABGAAAWAAA0BD4lBD3bAAIeAAA0BD8hBD7DAADSAAFmAAC6BEBPBEAZAAB6AAF0AAF6BEeNBERPBEMRBELbBEIBAAFoBEKZAAB6AAF0AAA0BEQDBEPhAADSAAFkAAFmBEdBBEcbBEXRBEWZAABUAABGBEbhBEaDAADSAAFmAAFkAAA0AAF6AAAYAAD2AAE0BbXnBPMNBHrbBEmJAABmBEojAAJCBGKLBFdTBEsVAAG6BEudAAACBFKZBE5hBEyPAAAcBE4BBE1DAAIWBE3RAAIOAAECAABeBFHDBFARBE9BAADYBE_PAAAcAABeBFGFBFDBAABUBFFPAAAcAABeAAIABFJlAAAiAAHIBFcBBFbPBFUDBFPRAAAEBFRhAAIMBFTFAAAOAAIABFaRBFXhAAIOBFZFAAAOAADSAAECAABGAACABF1hBFgdAAACBF0FBFnVBFkRAAGUBFmDAAGQAAECBFxZBFqBAABUBFwPBFtRAAGSBFvDAAGQAAECAABeBFzlAAAiAACiAACeBGJFBGIDBF5dAAACBGHRBF8VAACCBGCPBF_BAAAEBGBZAABkAACABGGZBGFBAABUAABeAABGAAA8AAGEAACeBG0hBGhTBGORAAIOBGgDBGRFAAGQBGbBBGUZAAIWBGaVBGXPAAIMBGZdAAA0AAHOAAHEBGfVBGelAAJAAAEuAAHEAAECBGzFBGkDAAGQBGyRBGxVBGuPBGpZAAGSBGrBAAGaBGtdAAFkAAB2BGwlAAC6AAEuAAAsAAECAACeBHUTBHNVBHKFBHBBBG6ZAABUBG8PAAAOBG-dAAA0BHAlAAJAAAEuBHJPBHEZAAAcBHGdAAA0BHIlAAJAAAEuAABeBHMlAAJAAAEuBHTFBHSDBHRRAADeAAA-AAEMAAHEBHqDBHpRBHoFBHnVBHgPBHbBAAAEBHdZAABkBHfdAAGCAAB2BHidAAGCBHmZBHlBAABUAABeAAB0AAAsAACeAAA8AAGEBLbZBJsdBHvLAAACBIZJBIETBHzPAAEGBIDBBH2FAACMBH8hBH5DAADQBH7RAAIUAAECBH-jAAGkBICDBIBRAAIGAAIAAADSAABeBIYFBIHBAACMBIXPBIOhBILRAAEQBINDAAIaAAECBIQjAAGkBISVAABGBIWDBIVRAACOAAA8AAGEAABeAACeBI7hBIqPBIdRAAEQBIpDBIgBAADQBImTBIjFAAEOBIlVAABGAAHEBIoVAABGAAAsAAECBI6BBItDAADQBI1FBI0RBIxTAAESBIzVAAFkAAAsAAECBI5VBI4RAAFkAAECAAHEAABeBJbVBJOTBI_jAAD2BJFFBJCBAACyBJEPAABGAABeBJNRBJMDBJJPAABGBJLBAACSAABeAADSAAIABJaFBJRPAABGBJZBBJUjAAD8BJYDBJXRAACSAAA8AAGEAABeAACeBJrFBJkjBJjTBJgBAAD8BJiPAAD-AABeAAAsBJqDBJpRBJoTAADeAAAsAAA-AAEMAAHEBKalBKNJBJ4TBJxPAAEIBJzVAAEABJ3FBJ2BAACMAABeAAHGBKMFBJ7jAAFUBKFhBJ-DAAGcBKERBKBPAAEaBKDBAACMAABeAAECBKLVBKIPAABoBKKBAACMAABeAAA0AACeBKVVBKQPAABoBKUBBKTLAAAiAABEAABeBKZFBKYLAAAiAABEAAHGBKyhBKxjBKeJAAGkBKqFBKhBAAD8BKpPBKkTAAD-BKoLBKnVAACKAAA0AABEAABeBKwVBKvTBKuLAAI8AABEAACeAAHGAADWBLETBK7FBK6jBK3PAAD-BK5BAAD8AABeAADWBLDVBLCjBK_LAAI8BLBJAAGkAABEAADWAAHGBLaDBLZRBLYVBLPBBLOFBLLJAACMBLNLAACGAABEAACeBLXPBLUJBLTFAACOAACeBLWLAACKAABEAABeAAA0AADGAAHUBNzdBLeLAAACBM4TBMFJBLijAAGkBLuhBLlRAAIUBLtDBLoFAAIaBLsPBLrBAAISAABUAAG8AAECBL-PBL3FBLyBAAAOBL2DBL1RAADeAAD4AADuBL9DBL8RBL7BAAAEAABUAAIAAADSBMEDBMDRBMCFAADeAAG8AABqAAD0BMxVBMIjAAD2BMahBMLRAAFkBMZDBMUBBMPPAAGYBMTFBMSlAAC0AAEuAAG8BMYFBMXlAAC0AAEuAABUAAECBMoFBMjBBMePAAAOBMiDBMhRAADeAABqAAD0BMnDBMmRAADeAAD4AADuBMwRBMvDBMuBBMtPAAAEAAG8AABUAADSAAIABM3FBM2BBM1PAAAOAADkAAF8AAHEBNyFBNTJBM8jAAGkBNKhBM_DAAIaBNJRBNCVAAFkBNIPBNHBBNGlAAGeAACiAAAeAAAcAAECBNSDBNRRBNQPBNPBAAAEAAAeAAAcAAA8AAGEBNxVBNehBNdBBNcPBNZDAAGYBNbRAAFkAAECAAAcAAAeBNwBBNpjBNoPBNjlAAFQBNnDBNmRAAAEAAEsAAHSAAAcBNvDBNuRBNtPAAAEAAAcAAA8AAGEAAAeAAAsAACeBO3VBOaTBN7lBN4JAAEABN6LAAAiAABEBOZjBOChBN_JAAGkBOBLAAI8AABEBOSFBONBBOGPAAAOBOMDBOJJAAGkBOLLAAI8AABEAAGwBORDBOQRAADeAAGyAAC4BOYPBOVJAAGkBOXLAAI8AABEAAG8AADWBO2BBO1PBOklBOjFBOgJAAFeBOiLAAAiAABEAACeBOwhBOvjBOuFBOpJAAGkBOrRAABwBOtDAADSAAECAACeAADWBO0DBOzRAAAEAADGAAHUAAAcAAAeBPLFBPKTBPFhBPAJBO9DAAIaBO_RAAIUAAECBPEBBPDPAAAOAABGAACABPJBBPIPAAAOAABGAACAAAA0AAHGBW0TBRlbBPQjAAJCBP8hBPTRAAIOBP7DBPWFAAGQBPoBBPZZAAIWBPbPAAIMBPjLBPiJBPfVAAAsBPhdAABEAABGAAAGBPnVBPmdAAA0AAByAAB8BP6PBPxVBPsZAAAcBPudAAA0BPwlAAJAAACqBP5LBP0ZAAAcBP4dBP3JAABEAAAGAACAAAB8AABeAAECBQgVBQZFBQMPBQBZAAAcBQDBAAAOBQFdAAA0BQHlAAJABQLJBQKLAAAsAABuAAG2BQYBBQPZAABUBQRdAAA0BQTlAAJABQXLBQWJAAAsAAG4AAByAABeBQfJBQcLAAAsBQelAAJAAAEwAAAGBRkLBRPRBQ6DBQvBBQmZAADYBQoPAAAEBQudBQrFAADeBQtJAABEAAAGAABGBQ5PBQyZAAAcBQ4dBQ1FAADeBQ3JAABEAAAGAACAAABeBROJBRFPBQ-ZAAAcBRAdAABEBREBBRDFAAAOAADSAACABRNBBRMFBRJZAABUBRLdAABEAABGAADSAABeAAFuBRjJBRaPBRTZAAAcBRVdAABEBRZBBRYFAAAOAAIAAACABRiBBRhFBReZAABUBRgdAABEAABGAAIAAABeAAFKAAB8BT_ZBScVBRvPBRqdAABGBRslAABoBRujAAD-AADWBSbBBR4FBRzdAACyBR1lAAD6BR3jAAD8AADWBSGhBR7DAAIWBSFRBR-jAAA8BSEJBSBLAAAsBSDdAAFkAACcAAAGAAECBSOjBSNJBSKLAAAsBSMdAAD2AACcAAAGBSaJBSRLAAAsBSZlBSYDBSXRBSWdAACSAACcAAIAAADSAAEwAAAGAABeBTSFBS5hBSsBBShDAAIWBSrRBSkPAAAOBSmdAAESBSojAAA8BSqlAAEWAADWAAECBS4PBSvRAAGSBS3DBSydAAEOBS0jAADSBS2lAAEYAADWAAECAABeBTRLBTGJBTBlBS-BAAEeBTAPAAA2AABeBTFDBTERAADeAAC6AAHIBTMjBTJBAAD8BTLPAAD-AABeBTQRBTPDAADeAAFuAAFKAAB8BT-LBT9dBTohBTfPBTYRAAEQBTeDBTbBAADQBTdJAAB0AAAGAAECBTnBBTiDAADQBTmRBTlJAAIQAAAGAAECAABeBT8JBTrPAAB0BT7BBT0DBTvRAAHKBTzjBTylAAEuAAC6AAIABT6RBT5jBT4lAAEuAAHIAADSAAECAABeAAAGAAHGAAB8BV9PBVIBBUDFAAAOBUnVBUYhBUNDBUIjAAGKBUKdAAGYBUMlAAGGAADWBUXRBUQjAAA8BUWJBUTLAAAsBUVdAAFkAACcAAAGAAECBUgjBUfJBUcLAAAsBUedAAD2AACcAAAGBUmJBUlDBUkRAAAEAAIAAADSAAAGBVHLBU2RBU1JBUuhBUtdAAIQAAHGBUwDAAAEBU0lBUzjAAEuAADSAAHIAAAGBVGDBU9hBU8JBU7dAAIKAAHGAAAGBVFdBVEJBVDjBVClAAEuAAC6AAIAAAAGAAHGAAECAAB8BV8JBVlLBVMVAAAsBVkdBVVhBVQRAAIQBVUDBVTFAAIYAABUAAECBVfDBVeFBVZRAADeBVdjBVclAAEuAAC6AAD4AABUBVjjBVilAAEuAAHIAADuAACABV7dBV6VBVpjAAD2BVzhBVsRAAFkBVyFBVxDBVwlAAC0AAGuAAECAABUBV5DBV4FBV3RAADeAAD4AABUAADuAAB8AABuAADsBWzJBWYVBWBLAAAsBWXdBWEjAAD2BWQhBWPFBWIRAAFkBWOBBWNDBWMlAAC0AAGqAAECAABeAAG8BWWRBWVDBWUFAADeAAG8AAD0AABqAAByBWyLBWxFBWkhBWfDBWedAAIYAABGBWjRBWidAAIQAABGAAECBWsDBWnRAADeBWrjBWqlAAEuAAC6AABqBWwlBWvjAAEuAAD0AAHIAAG8AAB8AADyBbWFBYTbBW4jAAJCBXohBW7DAAGQBXnRBXUPBXJVBXAZAAGSBXCBAAGaBXIJBXFLAAGWBXHdAAFkAABuAAAkBXLZAAGSBXTLBXOBAAGaBXSJBXRdAABEAACAAAAkAAB8BXcVBXbJBXYLAAGWBXalAAC6AAHiAAAkBXmLBXlBBXgZAABUBXkdBXjJAABEAAAkAABGAABeAAB8AAECBYSJBX9LBX8DBX7RBXuVAAFOBX0ZBXxBAABUBXzPAABkAABeBX2dAABEBX6PBX5BAAAEAACAAABGAAA8AAGEBYRDBYQVBYPRBYIPBYDBAAAEBYFZAABkBYHdAAGCAABuBYKdAAGCBYOZBYNBAABUAABeAAByAAA8AAB8AAGEAAAkBaPZBZKhBYxdBYkBBYZDAADQBYjRBYcPAAEQBYeVAAFkBYiLBYhJAACWAAAkAAB8AAECBYwPBYnRAAEQBYpVAABGBYvDBYuLBYtJAAIYAAAkAAB8AAECAABeBZJLBZIJBY9lBY2BAAEeBY8PBY5RAAEaBY7DAAEqAAECAABeBZHjBZABAAD8BZCDAADSBZGRBZFPAAGSAABeAAECAADWAAAkAABcBaOJBZzLBZclBZPBAAEeBZbPBZSVAABoBZUjAAEuBZaRBZZDBZYdAACYAAA0AAGEAAA8AABeBZsdBZfBAACWBZnDBZmPBZjRAACYBZlVAABGAAC6AABeBZrPBZqVAABGAAHIAABeBZyDBZxRBZwVAAFOAAA0AADGAAHUBaNVBaClBZ3PAABoBaBBBZ6jAAD8BaADBZ_RBZ-dAACSAABcAAA8AAGEAABeBaMdBaLRBaKDBaHBAACSBaJPAABGAABeAAFYAAG-AABcAAB8AAAkBbVBBbUPBa1VBakhBabDBaaJBaXLAAAgBaZdAAGYAABcAAAkBajRBaiJBafLAAAgBahdAAFkAABcAAAkAAECBa0JBanLAAAgBavlBaqjAAFQBauDBatRAAAEAAA8AAGEBazDBayRAAAEAAG-AAFYAAAkBbTLBbSJBbFhBa-DBa7jAADSBa9lAAEqAACiBbERBbBjAABwBbDlAAHYAACiAAECBbNlBbIjAAEuBbMRBbLDAAAEAAGEAAA8BbRRBbQDAAAEAAHIAAC6AAAkAAB8AAAcAAAeAACeBjZdBfslBepTBdchBbzVBbebAAA0BbqZBbhPAABGBbpBBbkFAACyBbmDAAC4BboRAAC6AAECAABeBbwFBbtDAAC0BbvRAAC6AAECBbyjAACiAAFABclJBcIRBb_ZBb4PAADEBb-BBb7FAAC-Bb9jAAA8AAFAAABeBcBjAAA8BcHFBcELAAEsBcGNAAIEAAB8AAFABckDBcVFBcQZBcNBAAC4BcPPAADiAABeBcSLAAEqBcUNAAGcAAB8BcjjBcYbAADWBceZBcbBAAC4BcdPAACsAABeBciPBchBAAGKAABUAAG8AAFAAAECBdJFBc0ZBctBBcqDAAC4BcsRAAC-AAECBczPBcwRAADEBcyDAADiAAECAABeBc8bBc3jAADWBc5DAAFcBc7RAADGAAECBdENBc_LAAACBdDBBdCPAAAOAADkAAF8BdIBBdHPAAAOAADyAADsBdbNBdajBdNbAADWBdXZBdQPAACsBdWBBdTDAAC4BdVLAAACAAHEAABeBdZLAAACAAHEAAFAAAAGBeUjBdfbAADWBd3PBdiZAACsBd2DBdnFBdmRAADeAADCBdvJBdqLAAEuBdsNAAFUBduVAACiAAB8Bd1NBd0BBdzRAAAEAADCAABUAAAGAAFiBeTBBeAFBd7ZAACqBd_RBd-DAADeAAFiAADCBeKJBeDLAAEuBeJRBeGNAAFUBeIVAACiAAB8AADCBeSNBeRDBeOVAACiBeQLAAACAAHEAAFiAAAGAABeBeoFBejVBeYbAAA0BeeZBebBAACyBedPAABGAABeBeiDBehRAADeAADCAAFiBenRBemDAADeAAFiAADCAAFABfrjBfqFBetbAADWBfRBBewZAACqBfCJBe5hBe0DAADSBe4RBe3PAABwAAAcAAECBe7LAAEuBfBRBfAPBe_DAAAEAAFiAAAcAADCBfQNBfPPBfKhBfHDAADSBfJRAABwAAECBfODBfNRAAAEAADCAAFiAAAcAAAkBfpPBfoZBfZhBfWRAADEBfYDAADSAAECBfbVAABGBfhNBfeJAAFUBfgLAAACAAAsBfnRBfmJBflLAAEuAAB8AAAkAADCAAAeAABeAACeAACmBjYVBhxTBgmFBgTBBfyZAACyBf0bAAA0Bf2PAAAOBgGLBf_RBf6DAADeBf-jBf9hAAA8AAFiAAGoBgFhBgCJAAAsBgENAAACAADyAADCBgSjBgNhBgKDAADSBgMRAAA8AAECBgRDBgQRAADeAADCAAFiAAGoBglPBgWbAAA0BgYZAABGBgkjBgfRBgcDAADeBgehAAA8AAFiBgjDBgihAADSAADCAAECAAGsAABeBhwjBhBLBgqbAAA0Bg6ZBgtPAABGBg5BBg0DBgxRAACSBgzhAAH6AADCBg4RBg3hAAA8AAFiAAECAABeBhAPBg9JAAAsBg_NAAACAAAGAAG8BhXhBhEbAAA0BhOZBhHPAABGBhNBBhKDAAH6BhMRAAA8AAECAABeBhWPBhVBBhSDAAGKBhURAAA8AAECAABUAAG8BhvJBhuNBhbbAAA0BhlPBheZAABGBhkDBhjBBhiRAAAEAADCAABUAAFiBhtDBhsBBhrRBhqZAACSAAG8AADCAABeAAFiAAAiAAFMAAEyBjXFBjWjBipLBiORBh7bBh4JAABEBh6NAAACAAAkBiFZBiCBBh_JAACWBiBNAAACAAAkBiEPAABGAABeBiNBBiMPBiJDAAAEBiLhAABwAAFiAAAcAAAeBicBBiZJBiSZAACWBiUbAABEBiYDBiXPAAAgAAAcAAECBibNAAACAAAkBioPBifNAAACBinJBimDBijZAABGBilbAABEAAAeAAECAAAkAABeBjFhBjEJBixbBiuRAABaBiwDAADSAAECBi7ZBi4BBi1RAACUBi3DAADSAAECBi6PAABGAABeBjDBBi-DAADSBjCPBjBRAABwAAECAAAcAAAeAAAwBjVRBjUDBjJbAAGCBjPZBjMBAACSBjOPAABGAABeBjTPBjSBAAAEAAAeAAAcAAFiAADCAACmAACeAAEKBmHVBlSTBj_lBjebAAJABj-FBjvhBjmJBjjDAAC0BjlRAAC6AAECBjsZBjpBAAD6BjrPAABoAABeBjujAACiAAI0Bj5ZBj2JBjzPAABoBj1BAAD6AABeBj4jAACiAAI0Bj9PBj8BAAAOAAF0AADgAABMBkrFBkmZBkbNBkIbBkFPAAAcBkHBAABUAABeBkajBkPBBkMLAAEiBkOJAACMAABEBkZPBkSJAAEIBkWDBkVLAACKAABEBkYLAACKAABEAABeAADWBklLBkeJAAAsBkkbBkhBAABUBkjPAAAcAABeAAEgAAAWBkqPBkpBAAAOAAF0AADgBlRjBlKLBlJbBk0hBkxJAAAsBkzNAAG6AAAGBk-ZBk3PAAAcBk9DBk8BBk7RAADYAADCAABeAAFiBlIBBlHRBlGDBlDJAAAsBlFNAAG6AAAGAAFiAADCAAF0AABMBlQJBlPNBlObAABmAABMAAAWAAEoAAEyBmGFBmFbBmAPBlZlBlYjAAIeAACmBl7LBlqRBlhDBleZAABkBlgBAAAEAAF0BlphBlojBllNAACEBlnJAAA-AAAkAACmAAFiBl6hBlxJBluBAAAgBlwZAADkAAF0Bl5NBl0BAAHQBl4DBl3ZAACKAAF0AAECAAAkAADCBl_NBl-JAABmAAAwAAAWBmEBBmDZAABUAADgAABeAAHWAACeAAAaCjqHCHxXBw8nBo7dBmOVAAAaBnETBmRFAACeBmTbAAHWBmZPBmWBAABeBmYZAADgAABUBnBlBmgLBmdNAAAWBmfJAAAwAABmBmyRBmjhAADCBmtJBmmNAAAkBmsBBmpDAAECBmrZAAF0AACKAAHQBmxBBmwZAAF0AADkAAAgBm8DBm1hAAFiBm3jAACmBm7NBm6JAAAkAAA-AACEBnAZBm_BAAF0AAAEAABkBnDjAACmAAIeBoYlBntFBnIjAAEyBnQLBnLJAAEoBnNNAAAWBnPbAABMAABmBnSbAABMBnohBnfZBnWBAAF0BnYRAADCBnaDAAFiBneJBndNAAAGAAG6AAAsBnnPBniDAAFiBnkBAABeBnmRAADCAADYAAAcBnsJBnrNAAAGAAG6AAAsBnzZBnwPAADgBnyBAAF0AAAOBn_NBn2LAAAWBn-JBn5bAAEgBn9BBn8PAABeAAAcAABUAAAsBoTbBoCjAADWBoOBBoFPAABeBoNJBoKDBoJLAABEAACKBoMLAABEAACKAAEIBoSLBoRJAABEAACMAAEiBoXPBoWBAABeAABUAAAcBo6bBobFAABMBorhBoiZBofPAADgBohBAAF0AAAOBomJBoljAAI0AACiBoqPBopBAABeAAD6AABoBo1JBowZBovjAAI0AACiBo0BBozPAABeAABoAAD6Bo5DBo4RAAECAAC6AAC0AAJABsplBo-VAAEKBqmTBpBFAACeBpDjAACmBpxLBpWhBpHRAADCBpJDAAFiBpVbBpQZBpNPAAAcBpPBAAAeAAAEBpUBBpTPAABeAABGAACSAAGCBpYJAAAwBpsbBpjZBpcBAAAeBpiDBpfPAAAcBphRAAECAABwAADSBpnBBpmPAABeAABGBprRBpqDAAECAADSAACUBpwRBpvDAAECAADSAABaBqNRBqABBp1PAABeBp_NBp4JAAAkBp6DAAECBp-ZBp9bAAAeAABEAABGAAACBqEJBqDNAAAkAAACBqMZBqLbBqIDAAECBqKPAAAcAAAgAABEAACWBqhbBqYZBqRBAAAeBqTPAAAcBqXDBqWhAAFiAABwAAAEBqcBBqbPAABeAABGBqgJBqfNAAAkAAACAACWBqlJBqkNAAAkAAACAABEBryFBqpjAAEyBrZLBrEhBqtJAAFMBqvNAAAiBrDbBq6PBqzDAAFiBq1BAABeBq3RAADCBq5ZAAG8AACSBrCZBq9DAAFiBq_BAABUBrBRAADCAAAEAABGAAA0BrYbBrPZBrIPAAG8BrKBAABUBrODBrNRAAECAAA8AAGKBrXPBrSBAABeBrWDBrVRAAECAAA8AAH6AABGAAA0BrxbBriZBrdPAAG8BrhJBrgNAAAGAAACAAAsBrwPBrlBAABeBrrDBroRAAECBrqhAAFiAAA8BrvRBruhAADCAAH6AACSAABGAAA0BsGBBr1PAABeBsFbBsEZBr5jAAGsBr_RBr8DAAECBr-hAADCAADSBsDDBsChAAFiAAA8AADeAABGAAA0BsoZBsnbBsmPBsXLBsMjAAGoBsShBsPDAAFiBsRRAADCAADeBsWDBsVRAAECAAA8AADSBsfRBsahAADCBseJBsdNAADyAAACAAAsBslDBsijAAGoBskhAAFiAAA8AADeAAAOAAA0AACyBttTBssjAACmBsuFAACeBtsbBtJBBsyPAABeBs0ZAAAeBtEhBtDVBs-NBs5RAADCBs7JAAAkBs9LAAB8AAEuBtCJBtBLAAAsAAACAAFUAABGBtIRBtHDAAECAADSAADEBtrZBtaJBtNNAAAkBtPPAAAcBtVhBtSDAAFiBtURAADCAAAEBtZDBtYRAAECAABwAADSBtkhBtjLBteRAADCBtgPAAAcBtiDAAFiAAAEAAEuBtqDBtnRAAECBtpPAAAcAABwAADSAACqAADWBu7hBuEjBtxFAAFABt3VBt0RAADCBt2DAAFiAADeBuDbBt-ZBt7DAAFiBt9RAADCAADeBuCBBuBPAABeAABGAACyAAA0Bu6bBujPBuIBAABeBucFBuTJBuMNAAAGBuODAAFiBuSVBuRLAAHEAAACAACiBubLBuWRAADCBuaNBuZVAAB8AACiAAFUAAEuBuiZBufRAADCBuhDAAFiAADeAACqBu5ZBumDAAFiBu2FBuvJBuqNAAAGBusBAABUBuuRAADCAAAEBu1LBu0NBuzVAAB8AACiAAFUAAEuBu4RAADCAADeAACsAADWBwlVBv0JBvRFBvANAAAGBvCjAAFABvQbBvHZBvGLAAHEAAACBvPPBvKBAABeBvODBvNLAAHEAAACAAC4AACsAADWBvnZBvgbBvZNBvWBAADsBvYPAADyAAAOBvfLBvcBAAF8BvePAADkAAAOAAACBvmjBvlDBvkRAAECAADGAAFcAADWBvvBBvqPAABeBvuRBvtDAAECAADiAADEBvzDBvyRAAECAAC-AAC4BwSRBv3DAAECBwHFBv6jAAFABwGbBwBZBv-PAAG8BwABAABUAAGKBwFBBwEPAABeAACsAAC4AADWBwNZBwMLBwLNAAB8AAGcAAEqBwRBBwQPAABeAADiAAC4BwcZBwbjBwWFAAFABwaLBwZNAAB8AAIEAAEsAAA8BwkPBwfBAABeBwjFBwijAAFAAAA8AAC-AADEBw7bBwwZBwrFBwqjAAFAAACiBwvDBwuRAAECAAC6AAC0Bw6PBwzBAABeBw5FBw4DBw3RAAECAAC6AAC4AACyAABGAAA0B9INB1hTBxAFAACeB0EbByJZBxEBAAAeBxGPAAAcBxmVBxJLAAB8BxLJAAAkBxZhBxSlBxPRAAC6BxRDAAHIAAAEBxYjBxVRAAA8BxXDAAGEAAAEAAEuBxhDBxcRAAECBxgjBxflAACiAAHYAABwBxljBxklAACiAAEqAADSBx4hBxpJAAAkBx3LBxwlBxtDAAFYBxvRAAG-AAAEBx2jBxzDAAGEBx1RAAA8AAAEAAFQAAAgByCDBx7RAAECBx9JAAAkByBLByAdAABcAAFkAAAgByEJAAAkByILByHdAABcAAGYAAAgBzPhByMJAAAkByoLByPVAAB8ByblBySdAABcByURAAG-ByWDAAFYByaBByZPAABeAABGAACSBynPByeBAABeBymjByhDAAGEByjRAAA8ByldAABcAACSAAD8AABoBzAlByxdBysDAAHUByuRAADGBywVAAA0AAFOBy_BBy4DBy1PAABeBy3VAAHIAABGBy6PAABeBy-RBy9VAAC6AABGAACYAACWBzOBBzDPAABeBzNVBzMjBzHRAAA8BzJDAAGEBzLdAAA0AACYAAEuAABoAAEeBzpdBzSLAABcBzUJAAAkBzglBzXjAADWBzfBBzeDBzbRAAECBzdPAABeAAGSAADSAAD8BzoBBzjPAABeBznRBzmDAAECAAEqAAEaAAEeBz3BBzsPAABeBz2RBz1VBzwDAAECBzyLAAB8Bz0JAAAkAAIYAABGAAEQB0DDBz6RAAECB0CPB0BVBz-LAAB8B0AJAAAkAACWAAFkAAEQAADQB1gjB0xhB0IJAAAkB0eLB0LDAAGEB0NVAAB8B0PRAAA8B0XPB0WdB0TZAAByB0VBAABeAABUAAGCB0dBB0cZB0bdAABuAAGCAABkAAAEB0gDAAGEB0iRAAA8B0wVB0rZB0qdB0nPAABGB0pBAACAAAAEAABEB0vBB0uPAABeAABkAABUAAFOB1fDB00RAAECB1IPB1BVB04LAAB8B06BAABeB1AZB09dAABGB0_JAAAkAABEAABUB1DJAAAkB1HLB1GlAAHiAAC6AAGWB1UVB1TZB1MLAAB8B1SBB1PJAAAkB1RdAACAAABEAAGaAAGSB1eZB1dBB1YJAAAkB1cLB1bdAABuAAFkAAGWAAGaAAGSAAGQAAJCB6xbB4YZB2bPB1mJAADyB2CVB1pLAAB8B1rFAAG8B15hB1yDB1vlAAHIB1xjAAD0AAEuB14RB11jAABqB13lAAC6AAEuAADeB1_DB18RAAECB1-dAABGAAIQB2BdAABGAAIYB2aLB2FdAAByB2ZjB2OhB2JRAABqB2LDAAD0B2NFAAG8AADeB2QFAAG8B2YRB2TBAABeB2VDAAECB2XlAAGqAAC0AAFkAAD2AAAsB3RBB2eJAADsB22LB2hdAABuB2jVAAB8B21jB2shB2nDAADuB2pFAABUB2rRAAD4AADeB20RB2vFAABUB2xDAAECB2zlAAGuAAC0AAFkAAD2B3QVB25dAACAB3JhB3ADB29jAADuB2_lAAHIAAEuB3CFAABUB3IRB3FjAAD4B3HlAAC6AAEuAADeB3PRB3MDAAECB3OFAABUAAIYAAIQAAAsB4XFB30VB3VLAAB8B3nRB3YDAAECB3ihB3bdAAHGB3dJAAAGB3fjAAIAB3hlAAC6AAEuB3kJAAAGB3mdAAHGAAIKB3pJAAAGB3xhB3wDB3tlAAHIB3vjAADSAAEuAAAEB3zdAAHGAAIQB4EhB39jB34JAAAGB36DAADSB38RAAIAAAAEB3_JAAAGB4DLB4CdAACcAAD2AAAsB4QDB4HRAAECB4PjB4KJAAAGB4OLB4NdAACcAAFkAAAsAAA8B4WjB4VdB4UlAADWAAGGAAGYAAGKAAAOB58VB5HFB4cLAAB8B4edAAHGB40hB4hJAAAGB4zPB4kBAABeB4sDB4nRAAECB4pjAADSB4rlAAHIAAEuB4yRB4vjAAIAB4xlAAC6AAEuAAHKAAB0B4-PB43BAABeB49DB46RAAECB48JAAAGAAIQAADQB5GRB5BDAAECB5FBB5EJAAAGAAB0AADQAAEQB5hhB5KLAAB8B5WJB5RjB5ORAAFKB5QDAAFuAADeB5VBB5UPAABeAAD-AAD8B5clB5ZDAAHIB5bRAAC6AADeB5gBB5fPAABeAAA2AAEeB5vBB5kPAABeB5uRB5nDAAECB5tdB5sjB5rlAADWAAEYAADSAAEOAAGSB57DB5yRAAECB56PB55dB54jB53lAADWAAEWAAA8AAESAAAOAAIWB6qPB5_BAABeB6jFB6WhB6PjB6EJAAAGB6OLB6HlAAEwB6JDAADSB6LRAAIAB6NdAACcAACSAAAsB6RJAAAGB6VLB6UdAACcAAD2AAAsB6iDB6ZRAAECB6hjB6cJAAAGB6gLB6fdAACcAAFkAAAsAAA8AAIWB6pdB6olB6njAADWAAD8AAD6AACyB6wdB6vlB6ujAADWAAD-AABoAABGB9HjB8chB75VB62LAAB8B7MRB65JAAFKB7DPB68BAABeB6-FAAIAB7CZB7BdAABGAABEAABUB7LZB7KdB7HBAACAB7JFAAIAAAAOAABEAAAcB7iDB7PJAAFuB7ZPB7SBAABeB7UFAADSB7YZB7XdAABGAABEAABUB7hZB7gdB7dBAACAB7fFAADSAAAOAABEAAAcB7uBB7lPAABeB7tZB7odAACAB7sFB7rJAAAGAABEAADeAAAcB74ZB73PB7ydAABGB72FB71JAAAGAABEAADeAAAEAADYB8BFB78JAAAGB8ALB7_lAAEwAAJAAAAsB8PPB8EBAABeB8OZB8NdB8MlB8JLAAByB8LJAAG4AAAsAAJAAAA0AABUB8bZB8aBB8ZdB8YlB8VJAAG2B8XLAABuAAAsAAJAAAA0AAAOAAAcB9GRB8fDAAECB9FFB80BB8jPAABeB8tVB8mLAAB8B8sZB8pdAACAB8rJAAAGAABEAAAcB8zZB8ydB8xlAACqAAJAAAA0AAAcB9EZB9DPB88LB85VAAB8B87dAAByAAA0B8-JAAAGB9CVB9BdAABGAABEAAAsAAIMAAIWAAGQAAIOAAJCCEqbCA7ZB-kdB9hVB9OFAAHGB9QTAAA0B9WhB9TBAACAB9VPAABGAAAOB9cJB9ZBAACAB9bPAABGAAAOB9gDB9fRAAECAAIUAAIaB9_TB9kBAAAeB9mPAAAcB94lB9thB9qDAAHUB9sRAADGAAAEB9vjAADWB9xFAACeB93JB92RB91DAAECAADSAABwAAGkB96FAACeB9-JB99LAABEAAAiAAFeB-flB-CjAADWB-ahB-LFB-GPAAG8B-KJB-JLAABEAAI8AAGkB-RBB-ODAAC4B-QRAAGyAADeB-ZPB-UDAAGwB-YJB-XLAABEAAI8AAGkAAAOB-eJB-dLAABEAAI8AAGkB-jJB-iLAABEAAAiAAEACA6LB_hTB-oFAACeB_IJB-rVAAAsB-_hB-uBAAAeB-2jB-xDAAGEB-zRAAA8B-1PAAAcAAAEB-4PAAAcB--lB-7DAAHSB-9RAAEsAAAEAAFQB_BBAAAeB_DPAAAcB_HDB_GRAAECAAFkAAGYB_gjB_ThB_MDAAGEB_ORAAA8B_QPAAAcB_SBAAAeAAAEB_fDB_WRAAECB_eVB_ZPAAAcB_bBAAAeB_dlAACiAAGeAAFkAAIaAAGkCAVJB_qVB_lFAAHEB_nBAAF8B_pPAADkAAAOCAUjCADhB_2FB_vRAAIAB_xDAADSB_zBAABUB_1PAAG8AAAEB_8BB_5DAADuB_7RAAD4AADeCACPB__DAAD0CABRAABqAADeAAAOCATRCAGDAAECCAMBCAJFAABUCALlAAEuAAC0CASPCAPFAAG8CARlAAEuAAC0AAGYAAFkAAD2CA5jCAuhCAfPCAaDAAD0CAcRAABqCAeFAAG8AADeCAnFCAiDAADSCAkRAAIACAmBAABUAAAECAtBCAqDAADuCAsRAAD4AADeAAAOCA4RCAxDAAECCA3FCA0PAAG8CA2BAABUAAISAAIaAAIUAAGkAAACCCrdCB-lCBnhCBWTCBBDAAHUCBDRAADGCBFVAAA0CBPBCBIPAABeCBMJCBLLAABEAACKCBOFAACeAACOCBRFAACeCBVJCBULAABEAACGAACMCBgFCBZVAAHGCBbjAADWCBfLCBeJAABEAAGkAAI8CBijAADWCBmPCBlBAABeAAD8AAD-CBpjAADWCB9JCByFCBtVAAHGCBvTAACeCBxLAABEAAI8CB8BCB1PAABeCB7TCB4LAABECB6VAAA0AACKAAD-AAD8AAGkCCMJCCFVCCCFAAHGCCELAABEAAAiCCLPCCIBAABeCCKLAABEAAAiAABoCCiTCCPFAACeCChjCCYhCCTVAAA0CCXPCCWBAABeAACMAABoCCgDCCbRAAECCCfPCCeBAABeAACMAAEaAAGcAAFUCCqPCCpVCCmFAAHGCCoBAABeAACMAAEAAAEICEpLCEAJCDfhCDAVCCxFAAHECC5jCC0DAAEMCC2RAAA-CC4TAAAsAADeCC7TAAAsCC_BCC-PAABeAAD-AAD8CDOTCDDFAACeCDNPCDGBAABeCDMjCDJDAAGECDLRAAA8AACSAAD8AABGCDejCDZFCDSRAAIACDUDAADSCDYPCDXBAABeAACSAABGCDdBCDcPAABeAABGAACyAAD2CDxPCDiBAABeCDwDCDpFCDmVAAHECDoRAAECAAFkCDrRAAECCDvTCDuVAAAsAAFkAAESAADQCD_RCD0DAAECCD-BCD5TCD4VAAAsAABGCD9FCD8VAAHEAABGAAEOAADQAAEQCEWTCEDFAACeCEVBCEGPAABeCEQhCEPjCEOVCELDAAGECENRAAA8AACOAABGAAGkCEURCETDAAECAAIaAAEQAACMCEoPCEZBAABeCEnFCEihCEhjCEeDAADSCEgRAAIAAAIGAAGkCEmDCElRAAECAAIUAADQAACMAAEGAAACCHwJCHvjCGOLCFlhCFGTCExDAAGECEzRAAA8CE1FAACeCE3VAAAsCE_PCE-dCE7ZAAB0CE9BAABeAABUAAGCCFFBCFEZCFDdAAB2AAGCAABkAAAECFOVCFJFAAHECFLDAAEMCFNRAAA-AADeCFSFCFRlAAEuAAJACFcBCFVPAABeCFbZCFadCFZlAAEuAAJAAAA0AAAcCFkZCFjPCFidCFhlAAEuAAJAAAA0AAAOAABUCF5TCFoFAACeCF4DCFrRAAECCFtVAAAsCFxPCFwlAAEuAAC6CF3ZCF2BCF1dAAB2AAFkAAGaAAGSAAGQCGNRCF8DAAECCGMFCGDBCGAVAAHECGClAAEuAAJACGLZCGGVAAHECGKPCGJdAAHOAAA0AAIMAAIWAAGQAAIOCG8TCGlhCGSFAACeCGUDAAGECGkdCGXRAAA8CGjVCGePCGbZAABGCGdBAABeAABUCGiBCGhZAACAAABkAAAEAACCAAACCG7dCGoFAACeCG2VCGtZCGslAACiAAAiCG1BCGwPAABeCG0RCGzDAAECAAGQAAGSAABUCG6RCG5DAAECAAGQAAGUAAACCHuVCHtdCHSZCHBBAACACHDPAABGCHLDCHGRAAECCHKhCHJFAADSAAAOAAIOCHRRCHQhCHPFAAIAAAAOAAIMAAAECHkhCHXDCHWlAAHIAAAiCHfRCHaFAAIACHeBCHdPAABeAAAcAABUCHjBCHiPAABeAAAcAADYCHsPCHnBAABeCHrDCHqRAAECAAIOAAIWAAAcAAACAAG6AAJCAABmCS9nCMUdCKlTCJAVCH3FAAE0CH5jAAD2CIXJCH8NAAAYCIKPCH_BAAF6CIBbAAA0CIHRCIEhAAFkCIGDAAFmAADSCIJZAABGAABUCIQRCINDAAFmCIPhAAFkAADSCISbAAA0CIWBCIVZAAF0AAB6AAFoCIdBCIaPAAF6CIcZAAF0AAB6CInRCIklCIhhAAC6CIjDAAFmAADSCImbAAA0AAIeCI3PCI0NCIrbAAA0CIzDCIylCIvLAAAWCIxZAABGAABUAAIeAAHqCI2ZAABGAACMCI_NCI-lCI9DCI8bAAA0AAFoAAAEAAFqAAFwCKklCJVFCJMLCJFJAAEoCJHjAAEyCJJNAAAWCJLbAABMAABmCJOjAAEyCJQbAABMCJUJCJTNAAAGAAB8AAE2CJ1NCJYLAAAWCJobCJbjAADWCJdJAAEgCJjhCJgDAAFiCJiRAADGAAFOCJnDCJmRAAIwAAA-AADSCJ0JCJvBCJsPAAAMCJuZAAF0AAB6CJzPCJyZAAEGAABUAAFoAAE2CKLbCJ4jAADWCKChCJ7RAADGCJ9DAAFiCKBJCKALAABEAAB8AAHoCKGJCKFLAABEAAB8CKKRCKJDAAIwAADSAAFKCKjJCKiLCKTPCKQBAAH8CKSZAAB0AABUCKdRCKWhAAEsCKcBCKZDAAAqCKbZAAF0AAB6AAFoCKhBCKgZAAF0AAB6AAFoAAB8AABmAADcCL_lCL-bCKpFAABMCLZNCKsjAADWCKuLAAAWCLGBCK7hCKyDAAFiCK6RCK1PAAI6CK3VAAC6CK5JAAEgAAAsAADeCLDVCK-PAAF6CLCDCLBRAAFmAAA8AADSCLFJAAEgAAAsCLQDCLJhAAFiCLPRCLMVAAFmCLOJAAEgAAAsAAA8CLYRCLXPCLWhCLVZAADEAADaAADSAAAOAADeCLrBCLcZAAF0CLqPCLfVAAF6CLhjAADWCLpJCLmDCLlLAABEAAB8CLoLAABEAAB8AAAkAAB6CL9JCLujAADWCL4RCL1VCLyhAAC6CL0DAAFmAADSCL3LAABEAAB8CL8DCL7hAAFiAAA8AADeAAAkAABOCMTVCMSbCMDFAABMCMHhCMGjAAI0AACkCMNJCMMDCMLRAAFmAADAAADqCMRNCMQLAAAWAAAuAAAkAABOAADcCPQlCPPVCN2TCMZFAAE-CM_NCMcJAAEACMeLAAAiCMwPCMhBAAH4CMpDCMkRAAGICMoZCMnbAAAcAABEAACWCMvRCMuZCMtbAAAcAABEAACWAAHmCM-ZCM3DCM2BCM1bAAH0AABEAAFsCM9RCM8BCM7bAAH0AABEAAFsAAHmAAB4CNdPCNCBAAH4CNORCNFjAACiCNJJCNILAAAsAAACCNNZCNMbAAAcAABmAACMCNYDCNTJCNSLAAAsAAACCNXZCNWbAAAcAABmAACMCNcZCNbbAAAcAAHkAADUCN1ZCNqRCNhDAAGICNlJCNkLAAAsAAACCNpBCNobAAH0AABmAAFwCNuJCNtLAAAsAAACCN0DCNzBCNybAAH0AABmAAFwAAHoAAB4COgNCN9FCN6LAAAiCN8JAAAGAABYCOJBCOAPAAH4COIZCODLAAAiCOHbCOGJAADsAABYAABOAAB4COfZCOUDCONLAAAiCOTJCOSPCORbAAFgAABOAAAOAABYCOeRCOXLAAAiCOdPCOcbCObJAAFgAABYAABOAAAOAADeAACwCPOJCOlFCOkLAAFMAAACCPJZCPIbCO1PCOqjAAFSCOwDCOtRAAGICOvhAAFiAAA8CO0RCOzhAAC6AADSAADeCO_DCO4RAAGICO-BCO7jAAGsCO9hAAFiAAA8AAAOCPHRCPChAAC6CPGjCPFBAAGsAAAOAADSAADeAABOCPNBCPMPAAH4AAB4AACwAAAkAAAUCRsTCRrVCQojCP3RCPWhAAA8CPYDAAI-CPaFAAFACPqBCPjNCPePAAI4CPgJAAGkCPiLAAI8AAEqCPpJCPmPAAI4CPoLAAAsAAACAAGcCP2ZCPxJCPuLAAAsCPwNAAGkAAACCP1LCP0NAAI8AAGcAAEqAAC4CQTPCQGNCP7BAAI4CP9FAAFACQBDCQAhAAFiAADACQFZCQEbAAAcAAHkAADUCQIFAAFACQMDCQLhAAFiAADACQSJCQRbCQQLAAAsAAACAAHkAAHoCQnZCQWFAAFACQaDCQZhAAFiAADACQiJCQhbCQeNAAGkCQgLAAAsAAACAAHkCQmLCQlNAAI8AAHoAAHmAAB4CRKJCQ9PCQ8bCQ5NCQuBAAAMCQwZAAAcCQ0DCQzFAAAGAACqCQ4hCQ3RAAIUAADUAAC4CQ7LAAAsAAACAADWCRJZCRIbCRFNCRCFAAAGCREBAADsAAFqCRHLAAAsAAACAADWAAB4CRqNCRpbCRWZCRVLCRQFAAEmCRSBAAF4CRUPAAAcAAFqAAEuCRoPCRbBCRaLAACoAAEuCRhDCRgFCRfLAAEmAAEuAACqCRnhCRmFCRlRAAJMAADUAACqAAC4AAB4AADWAAFUAAAUCS8VCSbJCSajCRxFAAFACSLZCR8hCR1DAAFiCR7RCR4NAAGkCR6LAAA-AAACAADeCSKbCR_NAAGkCSJLCSIDCSDPAADkCSHBCSGRAAIqAADAAAAOAADqAAACAABOCSZBCSYPCSThCSQRAAI6CSSDAAFiAADeCSXDCSWRAAAEAADAAADqAAB4AACwAACkCS7LCS6NCSnhCSmjCShFAAFACSjRAAGUCSlDAAFiAADeAACkCS5RCSwPCSrDAABACSvFCSujAAFAAACkAADqCS4ZCS3jCS0FAAFACS2DAABAAADqAACkAAB4AADAAAAkAAAuAAAUCeVTCaCVCWbPCVEbCTDZAAAcCT_BCToNCTHLAACoCTJFAAAOCTfhCTUlCTNDAAGGCTPRAAC6CTRdAAA0CTTJAAAMAAHmCTWJAAAMCTejCTZRAAA8CTbDAAGKCTddAAA0AAHmAAEuCTnRCTiDAAAECTkJAAAMCTmdAAA0AAIYAADCCTqdAAA0CT-LCTtJAAAsCT9jCT2hCTxDAAGKCTzFAAAOCT1RAAA8AAHoCT4FAAAOCT8DCT7RAAAEAADCAAIaAAGkAAACCUvhCUCdAAA0CUiNCUVDCUOFCUHLAAEmCUJJAAAGCULjAADSCUNlAAC0AAEuCUUjCURJAAFuCUTLAAFyAACWAAD8CUhRCUYjAAA8CUgFCUbLAAEmCUdJAAAGCUflAAC6AAEuAAD8AADUCUuLCUlJAAAsCUtFCUsjCUpDAADSCUrRAAA8AADUAAGkAACMAAACCVDDCVCRCUzFAADeCU7NCU2LAABACU4JAAAICU6dAAA0AACWCVBJCU-LAAAsCVAdAAA0AAACAACMAADCAAIWCWajCVrhCVkNCVVDCVKLAAFyCVMBAAGKCVOFAADSCVQJAAFuCVUZCVTdAABGAABEAABUCVXRAAA8CVjFCVaBAAAOCVcLAAEmCViZCVfdAABGCVhJAAAGAABEAAFWAAHqCVqJCVnLAAAsCVplAACiAAAiAABmCWDFCV8NCVvBAAAOCVxLAAEmCV7RCV0DAADeCV6ZCV3dAABGCV5JAAAGAABEAAIWAADCCV-lAACiCWCLCWBJAAAsAABmAAAiCWZDCWSNCWRRCWIBAAAECWKLAABACWQZCWNdAABGCWPJAAAIAABEAABUAADCCWYJCWVLAAAsCWXlAACiAAAiAABmAAGQAAJCCaBZCYsbCXRBCWgdAAA0CW8NCWjLAAF4CWlJAADsCW1hCWsDCWpjAADuCWrlAAH2AAEuCWuFAABUCW0RCWxjAAA8CWzlAAC6AAEuAAHmCW3FAABUCW7DCW6RAADYAADCAAIYCXQLCW_JAAAsCXPjCXIhCXDDAADuCXFRAAA8CXHFAABUAAHoCXORCXLDAADYCXNFAABUAAIaAADCAAGkAAACCYPhCXqlCXVRAAC6CXpDCXgNCXZFAAC0CXbJAAHuCXdLAAFYCXfdAAA0AAFsCXidAAA0CXoLCXlJAAAsCXnFAAC0AAFwAAACAAAECYCjCXtRAAA8CX3LCX2DCXxNAAFyCXzJAAAsCX1FAADSAAFwAAAECYBNCYADCX7FAADSCX9JAAFuCX_dAAA0AAFsAAAEAAAiCYOFCYJNCYGLAAEmCYIJAAAGAAEuCYNJCYMLAAAsAAAiAAFUAAFqCYrDCYqRCYTFAADeCYjNCYWLAABACYcjCYZdAAA0CYbJAAAIAAFsCYilCYfJAAAICYhdAAA0AAFsAAFqCYpJCYmLAAAsCYodAAA0AAACAAFwAADCAADICaAjCZRhCZINCY7DCYyLAAFyCY0FAADSCY2JAAFuCY6BCY5dAAH6AABEAAFoCY9RAAA8CZHFCZALAAEmCZGBCZDdAACyCZFJAAAGAABEAAAEAAHqCZQJCZLLAAAsCZPdCZOlAACiAAAiAAACAABmCZpFCZgNCZVLAAEmCZfRCZYDAADeCZeBCZbdAACyCZdJAAAGAABEAADIAADCCZkLCZjJAAAsAABmCZodCZnlAACiAAAiAAACCZ_DCZ-RCZ1NCZuJAAAICZ0BCZxLAABACZzdAACSAABEAAFoCZ9JCZ4LAAAsCZ8dCZ7BAACSAAFoAAACAABmAADCAAGQAAJCAAB6CeUdCeTlCcabCbRZCauhCaJPAAAcCadBCaMDAAC4CaWNCaPFAABUCaRJAADsCaTLAABuCaVRAADGAAFOCaYjAADWCacJCabLAABEAAB8AAGkCafRAADGCatDCaiFAAFcCaoJCalLAABECanNAAHwAAB8CasNCarLAAFYAAAgAAFwAAAECbKNCa9BCayLAABuCa0FAABUCa2JAADsCa8RCa5DAADYCa7jAADWAADSAADCCa_PAAAcCbJDCbIRCbDLAAIcCbFFAADeCbHJAAAIAAAgAADCAADICbMjAADWCbQJCbPLAABEAAB8AAGkCbzhCbsNCbfDCbWFAAFcCbYJAAHwCbePCbbBAADMCbdjAADWAAD8AAB6CbhRAADGCbrBCbqPCblLAAHsCbnFAAAOCbpJAAAMAAFOAAB6AAFWCbyLCbvJAABECbxjAADWAAGkAAB8CcZRCcKNCcBDCb4FAADeCb6JAAAICcAPCb9BAAAECb_jAADWAAD8AAB6CcJBCcIPCcFFAAAOCcHjAADWAADSAAB6AAIWCcYPCcNjAADWCcTBCcQDAAAECcSFAAAOAADSCcXDCcWFAADeAAD8AAIWAAB6AADCCdYJCcvhCcujCcfLAAEuCctNCciDAAFuCcoBCclPAAAMCcnZAAG2AAB6CcqRAAA8CcsFAAAGAAHqAAB8AAJCCdBFCcyNAAAGCdALCc3ZCc2jAAEuAAJCCc_PCc6BAAAOCc-DCc9RAADeAADCAAIWAAB6AAB8CdXRCdWDCdNBCdGNAAAICdMLCdJPAAAECdLZAAHKAAB6AAB8CdVZCdUPCdRLAAB0CdTNAAAIAAB8AAFoAABUAAGQAADCCeSNCeRLCdsFCdfhCdejAAEwAAJCCdjZCdijAAEwAAJCCdrPCdmBAAAOCdqDCdpRAADeAADCAAIWAAB6CeAhCd3ZCdwBAABuCd2PCdzRAADECd1DAAFYAAHqAAFoCd_BCd6DAAFYCd-RCd9PAAIyAAB6AAHqAABUCeQDCeJZCeEBAABuCeIPCeHRAAIIAADCAAFoCePPCeOBCeNRAAAEAADCAABUAAB6AAGQAAE2AABmAADcAAAUCgddCeclCebbCeajAADWAACmAABOCgcjCgbVCfOhCe5JCe4bCejLAABECenFCemNAAAGAAAiCevZCeqRAABaCeuDCetNAAFuAAAiAADeCe3BCeyRAABaCe2DCe1NAAFuAAAiAADeAADaAABOCfNLCfMNCfLbCe-FAACcCfGZCfBRAABaCfDBAABuCfFPAABGAAAOCfKBCfJPAACoAAB6AADaAABOAAAkAAAuCgaRCf1DCfgLCffbCfUFAAGCCfaZCfXBAACSCfZPAABGAAAOCfeBCfdPAAAEAAB6AADaAABOCf0JCfrPCfkZAABGCfmBAAAECfqFCfpNAAAGAAAiAADaCfzZCfuBAACSCfyFCfxNAAAGAAAiAAAOAAB6AAAuCgZFCgKPCgBJCf6ZAABGCgABCf9LAAAgCf_NAAAGAAAiAAEUCgJLCgINCgFBAACoCgHZAABGAAEUAAAkAAAuCgYBCgRJCgQZCgPbAABUAABOAAB6CgXLCgWNCgVZAABuAAB6AAAkAAAuAADIAADoAADAAADcAACkCjpbCiQZCiPVChyLChxjChOhCg9NCguPCgnBAACoCgpDAADmCgrFAADOCgtRAABqAADeCg2FCgxDAADSCgzBAABUCg1RAABCAAAECg8BCg5DAADuCg7RAACgAADeAAAOChNJChAPAADkChCRAAA-ChIDChFFAADSChHBAADuAAAOChMBChLFAABUAADeAAAEAAAkChkFChZNChSPAADOChUBAABUChYDChXRAABAAADCAADIChjJChcPAADkChiRChfBAABUChhDAAFOAADIAADCAAAkChwDChvRChsJChpPAADkChrBAAIqAAAOChuNAABAAAAkAADCAADoAACmCiOJCiNNCiMjCiBhCh4BAADsCh6DAAFuCh8FAAAGCiAPCh_RAABqAADeAAAOCiDFAAAGCiLDCiKRCiHPAAJGCiJBAADsAAAOAADCAADoAACmAAACAABYAAAUCjoPCjnVCjCBCitLCisjCihhCieJCiZFAAAgCibDAAFGCidRAAA-AADeCigNAACoAAAkCirRCikDAAAECiqFCinJAAAgCipNAACoAAAkAADoAADCAACmCjBJCjANCi_jCi4hCizDAAFuCi1FAAAGCi3RAAGiAADeCi6FAAAGCi-DCi9RAAAEAADCAADoAACmAAACAABYCjmFCjVhCjQLCjPjCjIDAADSCjORCjLJAAA-CjNNAABCAAAkAADUAACmCjUNCjTJAAAGAABYAAACCjlDCjeNCjdRCjaLAABACjcJAAAGAABYAADCCjkLCjjJCjiRAAFOAADCAAAkAAACAADQAACwAAAUAAB4AABODCcFC1nBCsGDCm5TCjwPAAAOCloZCkVdCj0bAABUCkInCj3hAADQCj5VAACyCj7XAAC2CkHlCkCLCj_JAACWCkBNAAAWAABmCkGJCkFNAAEEAAB8AAE2AADcCkUjCkLhAADSCkNVAACyCkPlAACqCkTXCkSRAADeAAC6AADcAAJCCkXbAABUClJjCkyJCkbhAADSCknVCkeLAAAsCkmNCkhXAAAkCkjRAADeCkllAACiAADAAAACCkxXCkqNAAAkCkwLCktRAADeCkvlAAEuAAC6AAACAAAUClINCk_XCk2hAADSCk-LCk5VAAB8Ck7RAADeCk9lAAHiAAC6AABEClHVClChAADSClERAADeClGlAACiAADAAAAUAABmClnnClmlClbJClShClPLAAEqClRNAAIaAAACClYVClVLAAAsClXNAAEAAAACClaRAADeAABaClhVClgNClfLAAAiAABEAABmCllLClkNAAAiAABmAABEAADWAAI0Cm4XCmLVCl0nClthAADoClvdAAAaClxlAAEKClzRAADeAADECl2RAADeCmKhCl5jAADSCmJbCmCNCl9LAAB8Cl_JAAAkCmBlAAC0AAEuCmElAAC0CmIJCmHLAAAsAAAiAAFUAAJCAAGSCmlhCmOnAADoCmaNCmRjAADSCmZlCmULAAHeCmYbCmXdAAFcAABGAAJCAABoCmcjAADSCmkbCmjLCmilCmhJAAEqAAGkAABoAACKAAJCCmnRAADeCm3lCm2nCmrjAACmCmxLCmuNAAAiCmwJAAAwAACQCm1JCm0NAAAkAACKAAA-AAGSAABoAAB6Cp_bCoMdCm9ZAABUCnPVCnGhCnBnAAGOCnDjAADSCnFPAAA4AAD-CnIPAAA4CnKRAAGCCnOnCnNXAAAaAAB6AAGSCnvlCnShAAFcCnUjAADWCngNCnbnCnYLAAAWCnaJAAEgAAAsCnfRCnePAAAEAAD-AAA8CnqJCnjLAABECnpnCnoPCnnRAAAEAAA8AACKAAI8CnuRCntPAAAEAAEIAAA8CoLXCoCJCn7nCn0hAAGOCn2NAAEgCn6PCn5RAAAEAAC6AABoCoBPCn-NAAFwCoALAABEAAAiAABoCoKjCoFhAADSCoJRCoIPAAAEAABoAAC6AACiAADcCpYXCo7PCoihCoRjAADSCoTnAADICohVCocNCoXJAAFwCoZlAAGGCobLAAB8AAEuCogLCofJAAAgAAGkAAACAAD2CokRAAAECo0VCorJCooNAAFwCoqLAAAgAAACCovlCoujAAFQAAA8CozNCoyLAAB8AAEsAAIECo6nCo5lCo4jAAImAAA8AAC6AAFkCo9ZAABUCpXVCpSJCpFRCpCLAAFOCpENAAHoAAACCpNhCpIjAADSCpMnCpLlAAEKAACsAAD-CpRnCpQlAAEKAADEAAEQCpWNCpVLAAB8AAB0AAEIAABGCp-VCp7PCpqlCpdhAAGGCplJCpgLAAAgCpijAAFQCpkRAAAEAAA8CpnRAAAECppjAAFQAAA8CpyLCptRAAAECpxhCpwjAADSAACkAADACp6JCp5jCp2hAADSCp4RAAAEAADAAACkAAAuCp9ZAABUAAB4AAAUCsFXCq8VCqfnCqMhCqFPAADICqHdAAAaCqJlAAEKCqLjAADSAADWCqOlAAEKCqQdAAAaCqYJCqXRCqUNAAHoCqWLAAFOAAACAADGCqejCqdLCqcNAAB8AABmAABEAADWCq7jCqihAADSCq6RCqvJCqmLAAFOCqoNAAHoCqudCqrPAAAECqtZAACSAAAcAAACCq5NCqyPAAAECq4ZCq1dAACSCq3LAAB8AABEAAAcAABmAAIOAAJCCrejCrLJCrAhAADSCrKlCrHNCrEnAAGkCrGRAAHoAAIOCrJLAAEuAAG6AAJACrddCrOhAADSCrclCrbLCraNCrTnAAAWCrVZAACqCrZPCrYRAAAEAAIOAAAcAABmAAAsAAJAAAA0CsElCsDnCsCdCrthCrkZAAC4CrqLCrnNAAAWCrpJAAEqAABmCrsPAADIAAAcCr3NCrwLAAAWCr2JCrzPAAFwCr1RAAHoAAA8AAAsCsBLCr8PCr7RAAAEAAA8CsAZCr_JAACWAABmAAAcAAG6AAA0AAJCAACiAABOCwATCuLVCsidCsTnCsMXAAAaCsOZAACyCsQjAAD2CsSPAAAOAAB6CsVbAAA0CshjCsYlAACiCsghCsbPAAAOCsdZAACyCsfRAAA8AADwAAEkAAJCCskPAAAOCtwXCtPNCs0nCsplAAEKCsrjAACmCszbCsyhCsvJAAAkCsxLAAB8AAEuAAEkAADWCtOhCtBjCs4LAAB8Cs6RAAA8Cs8JAAAkCtAZCs_bAABUAABEAADwCtNbCtELAAB8CtGJAAAkCtIZAABUCtMRCtLlAAC6AAEuAADwAAI0AAFiCtdnCtSlAAEKCtchCtVjAACmCtbbCtaLCtZJAAAsAAFUAAACAADWAAEkCtvLCtqjCtphCtiJAAAsCtobCtlRAAA8CtnZAABUAADwAABmAAFiCtubCttJAAAsAAGkAAI0AAACCuKZCtzbAABUCt7jCt4hCt3RAAA8AAECCt6lAACiAAEkCuJlCuInCuDJCuALAAAsCuCNAAEAAAACCuHNCuGLAAAiAABEAABmAAI0AADWAAB4CvvXCvSRCuthCuQjAAA8CuSnAADCCusbCudNCuWPAAAOCuYZAABUCuclCubdAADGAABGAABoCunLCumJCuhZAABUCujPAAAOCuldAABEAABGAAGkCurdCuqlAADGAAAiAAACAAJCCvRnCvENCu3dCuyZAAC2Cu0bAAHWCu2jAACmAAC8CvDlCu6jAACmCu8JAAAkCvCbCu_PAAAOCvBZAABUAABGAAC8AAEkCvGjAACmCvQbCvJZAABUCvPlCvMdAAHWCvOPAAAOAABGAAEkAAC8AAFiCvudCvtlCvknCvXZAAC2CvfNCvaLAAAWCvcbAAHWCveJAAAkAAHaCvhbAAHWCvjPAAAOAADwCvqZCvnbAABUCvpjAACqAAJCCvsPAAAOAADwAABQAAAKCv_lCv-dCv7ZCv0bAABUCv6RCv3hAAC-Cv5jAACqAAC8AAECCv9PAAAOAAB6AAAUAADcC0ibCyllCxMdCwFjAADWCwznCwWNCwJLAAAWCwTVCwMXAAAaCwOPAAA4CwSRCwRhAAC6AAGEAAECCwVJAAEgAAAsCwoXCwZVAAAaCwbZAABUCwjJCweLAABECwiRCwhhAADCAAFyAABACwnRCwmhAADCAAFuAAAICwyJCwrLAABECwxVCwwRCwvhAAC6AAGEAAECAAB8AAAkCxLRCxKhCw3ZAABUCxJPCw6VAAA4CxCJCw9LAABECxBNCxAXAAFwAACmAAI8CxINCxHLCxGXAAG-AACmAAAsAAGkAAD-AAFiAAI-Cx2VCxjPCxQjAAFQCxenCxTXAAEKCxZJCxWLAAAgCxYNAAFeAAACCxdNCxcLAAAiAABYAAAkCxiRCxhhAAC6AAFiAAI-CxlZAABUCx1XCxonAAEKCx0RCxtNCxshAAC6AAFiCxzJCxyLCxxhAAC6AAFiAAACAAEGAADwAAB4CyOnCyNXCyMRCyDLCx8hAADCCyCjCx_PAAImCyBZAABUAABGAAJKCyJPCyGjAAImCyIhAADCAAJKCyLZAABUAABGAAAKAAAUCykRCyjXCycNCybhCyajCyVPAABwCyXJAAFKCyZLAAG-AAAsAAD2AAFiCyiLCyhjCygJAAEuAAAYAAD2AAACAAAUAAAKC0VVCzkJCy9dCywnCyrXAAAaCyvhCyuRAAFkAAECAAEkCy8hCyzPAAA4Cy1ZAABUCy7XCy6RCy5jAABaAAD-AADwAAB6AAEkCzjhCzWXCzLNCzCPAAFwCzIRCzFjAAFKCzHZAABUAACsCzKZAABUAADwCzVLCzOPAAAgCzQZAABUCzURCzTjAAA-AACsAADwAAACCzYZAABUCziPCzhjCzcLAAAgCzgNCzfRAABwAAECAAACAACkAAB4AAEkC0UhC0HXC0CRCzxdCzqnAAAaCzsjAABaCzwNCzvLAAB8AAEuAAFUCz7NCz0LAAB8Cz2ZAABUCz6PCz5jAABwAAEuAAA2C0BjCz-PAABwC0AZAABUAAEIAAFUC0GLC0FNAAB8AAAIAAAoC0TLC0SjC0RRC0MdAABaC0OPAABwC0QZAABUAAB4AAECAACkAAAuAAEkC0hXC0gRC0fhC0ejC0bPAABwC0dZAABUAABoAACiAAEkAABQAADcC1mRC1lXC1EVC0rnC0ohAADCC0qlAAEKAAEkC1DjC1ChC0vPAABwC05NC0yLAAB8C04ZC01dAACUC03JAAFKAABEAAAcC1BJC08LAAA-C1AdC0_ZAACUAAAcAAACAABmAAFiAAJCC1ejC1TJC1SlC1PNC1KPAAFwC1MnAAGkC1OhAAFKAAFiC1RLAAEuAAG6AAJAC1dNC1clC1bLC1YnAAAiC1ahAAG-AAFiAAAsAAJAAABmC1klC1jnC1ihAADCAAC8AAJCAACiAABOAAJEDCbZC9qPC5fbC22dC1tTAAAcC2VlC2InC1xXAADgC13hC10RAADEC12DAAFcAAECC15jAADWC2BJC18LAABEC2ADC1_RAABkAAA8AAGEC2HNC2ELAAAWC2GVAABGAAAsAAAkC2KjAADWC2QRC2NDAABkC2PhAADEAAFiC2UhC2TDAAFcAAI-AAA8C2XVAABGC21XC2anAADgC2oRC2jJC2eDAABkC2ihC2hjAABqAACiAAEkC2nNC2mLAAByAAAsAAEAC20DC2vJC2sLAABEC2uNAADyAAAiC2zNC2yLAAByAAAsAAEAAABQAADcC4iVC3blC26TAAAcC28jAAFSC3QnC2_XAAEKC3LJC3GDC3DLAADkC3FNAAFgAAACC3ILAADkC3KNAAFgAAACC3PNC3OLAAAiAABYAAAkC3WRC3TDAABkC3VhAAC6AAFiC3ahC3ZDAAJIAAI-AAA8C39LC3eJAADkC3gTAAAcC3wNC3jXAAB8C3rhC3qjC3nRAABqC3pDAADSAAECAACkC3vDC3uRAABkAADAAAEkC38jC33RC30hAABqC32DAABkAAEkC37hC36DAADSAAAIAAIEAAFUC4hNC4ATAAAcC4QJC4DXAADyC4PjC4KhC4HDAADSC4JRAABqAAECC4ODC4NRAABkAADAAAEkAACkC4gXC4ZRC4UDAABkC4YhC4XjAABqAAEuAAEkC4fhC4eDC4djAADSAAEuAAAoAAEsAAAuAAACC5eXC5LRC4mTAAAcC48jC4phAABqC4zNC4sJAADyC4uDAABkC4ylC4xLAAGqAAAsAAEkC47LC42DAABkC46lC45nAAGoAAFiAAEkAAACC5ENC4_DAABkC5DhC5CnAADCAAD2AAJKC5KnC5HDAABkC5JhAADCAAJKAAD2C5dDC5OTAAAcC5WhC5RjAADSC5VnC5UlAAIkAACiAAD2C5cnC5blC5ajAAGoAAA8AAC6AAFkAAAKAAAUC6ldC6QTC57nC5kVAABGC5shC5nRAAEQC5pDAAEOC5rXAADgAAECC5uXAADgC56lC51LC5yNAAAWC50JAAB0AABmC55JC54NAAEGAAB8AAE2AADcC5_lC5-jAACsAAJCC6BVAABGC6PXC6OjC6JDC6GRAADeC6IhAADSAAC6C6NRC6MhAAA8AAEkAABQAAIeAADcC6kXC6TnAADgC6jjC6WVAABGC6ilC6dJC6aLAAEuC6cNAAG4AAG6C6hLC6gNAAByAABmAAAsAAJAAAJCAABOC8bTC74jC7TVC6-JC6rLAAAsC69NC6unAAGkC62hC6xRAAA8C6zDAADSC61XAAAkAAECC68DC65RAADeC67XAAAkAADCAAFiAAACC7SNC7RLC7ClAACiC7KhC7FRAAA8C7HXAAB8C7JDAADSAAECC7MXAAB8C7QDC7PRAADeAADAAAEkAABEAABmC73XC7oRC7XhAAA8C7fNC7aJAAAkC7cDAADeC7enAACmAAFiC7nLC7mJC7jDAADeC7llAAEuAAEkAABmAAACC72DC7rnAACmC7vNC7uhAADSAAFkC71LC70JC7zhAADSAAFkAABmAAACAAAKAAAUC8anC8ZlC8GVC8BJC7-LAAAsC8ANAAEAAAACC8FNC8ELAAAiAABEAABmC8YXC8ThC8OJC8LNAAAkC8NLAAAwAAACC8SLC8RNAAAiAABmAABEC8XRC8WDAADeAAC8AABaAAAUAADWAAI0C9pVC9oXC9NRC80NC8vjC8mhC8jJAAFKC8lLAAB8AABEC8oLAAB8C8uJC8rDAAHoC8tnAAGkAAFiAABEC8zlC8ynAAEKAAI0AADWC9CnC83lAAEKC9BjC86hAADCC9ADC8_JC8-LAAFOAAACAABmAAEkAADWC9MjC9LLC9KJC9HhAAA-C9JDAAFOAAFiAABmAAACAAI0C9nDC9ijC9ZNC9ShAADSC9ULAAB8C9YJC9XnAAGkAAIOAABEC9hJC9gLC9dhAADSC9flAAEuAADGAAACAABmC9mnC9llAAEKAADWAAI0AAI2AABOAAA0DAyVC_ZTC-4hC-JRC90nC9xdAAFkC9zXAADCAABeC92jAAA8C-IbC95lAAC6C-BJC98LAAAsC-ANC9_XAAAkAABeAAAiC-HNC-GLC-FXAAB8AABeAAEuAAFUAAJCC-3XC-anC-NdAAAaC-PlAAEKC-RjAACmC-VJC-UDAADoAAAEC-ZbC-YDAADoAAAEAADWC-qNC-dLAAB8C-hjC-gDAADSAAAEC-pbC-kJAAAkC-oDC-nlAAC0AAEuAAAEAAJCC-ujC-tDAADSAAAEC-2bC-1JC-yLAAAsC-0dAAA0AAACAAGkAAJCAABeC_YXC_NnC-8dAAAaC--lAAEKC_AjAACmC_GJC_FDC_ERAADeAAGgAAEkC_MNC_LbC_KLAAB8AAEuAADWAAFUC_TNC_SRC_RDAADeAAFiAAI6C_XDC_WRAADeAAI6AAFiAABeDANhDAMXC_tnC_eRAADCC_sDC_hdAAAaC_nNC_klAAEKC_mjAADSAAIoC_plAAEKC_rjAADSAAIoAAAEDALjC_4LC_1RC_yJAAA-C_0NAAB8AAAMC_3DAADSAAAEDAENDABRC_8JAAFKDAAbC__dAABaAAH8AAIiDADDAADSAAAEDAKdDAJbDAIlAADWAAAiAAIiAAACAAI4AABeDApDDAoXDAjRDAibDATdAAGCDAdNDAWJAAHoDAYLAAB8DAclDAbnAAEKAAH8AAIgDAhLDAgJAAFOAAAMAAACAAIiDAnnDAmlAAEKAAGgAAI6AABeDAxRDAwXDAvnDAulAAEKAAEkAAFiAABeAAAEDCalDCZdDB0bDBhnDBKLDA5NAAAWDA7JAABEDA9jAADWDBFhDBADAAFcDBERDBDTAADGAAAMAAAEDBJTDBIXAAHWAABeAAAMDBMjAADWDBYDDBPhAAFcDBXNDBSJAAEgDBWTDBVRAADeAAA-AAAsAACoDBgNDBfXDBcTAAHWDBeJAAEgAAAsAABeAACoDBrhDBkjAADWDBqTDBnDAAFcDBpRAADGAAAEAAI4DBtjAADWDBzDDByRDBxTAADeAAI4AAI6AAFiDCYTDCRLDCEnDB5NAAAWDCDJDCAhDB9DAAEqDB_RAAEsAAAEDCCXAAAwAABeAABmDCMhDCLjDCIRAAA8DCKDAADSAAAEAAJCDCQDDCPRAADeAAI6AAFiDCXJDCWNDCVXAAAkAABeAACoAAHgAAIiAAASAAGMAAB-DMObDHJlDDadDDHTDCijAADWDDGnDClXAAHWDCtJDCoVAAA0DCqLAABEDCsNAAEgAAB8DDFNDDAhDCxRAADGDC_DDC4BDC1ZAAC4DC3PAADMAAB6DC6LAAAWDC-PDC9VAAA0AAHEAABeAAECDDCLAAAWDDEVAAA0AAHEAAAGAAFADDJjAADWDDZnDDYXDDNVAAAaDDTNDDQLAAAWDDSJAAEgAAAsDDXLDDWJAABEAAAGAAEmAACeAAFADE8ZDEPVDDuTDDfjAACiDDnJDDmnDDjLAAAsDDlNAAEAAAACAAFADDtnDDsNDDrLAAAiAAAAAAAGAAFADEOXDDxnAAEKDEJJDEIjDD1LAAEuDEHNDD4PAADyDEARDD7hAAC6DD_BDD-DAAIsAAFiAAAODEGBDEFDDEEhAADuAAJMAADeAAAOAAACAAFADENLDEMNAAB8AAAGAAAAAACeDE7TDE6XDEfnDEYJDEVNAAAkDEXLAAAwAAACDEeLDEbjAACmDEdNAAAiAAAGAAAADE1LDE0jDEjPAAAcDErRDEmhAAA8DEqBDEpDAADYAAFiAAASDEzDDEyBDEvJAAEuDExNAAHiAAAGAAASAAAKAAFADE5JDE4NAAAkAAACAAAAAAAUAAAQDHIBDGXVDFqXDFBnAAEKDFVLDFGTDFFjAACiAAFADFOhDFJRAAC6DFNPDFMDAAGGAADeAAFEDFURDFTPDFSDAAAEAAFiAAFEAAJMDFpJDFoNDFZTAAAkDFhhDFgPDFdDAAGGDFfRAAC6AADeAAFEDFnRDFmDDFlPAAAEAAFEAAFiAAJMAAACAAAADGWPDGVTDGAJDFvjAACiDF3hDFyLAAAsDF2NDF1nAAEAAAFAAAACDF_nDF-DDF7LAAAsDF9NAAEAAAACAADSAAFADGKDDGDjAACiDGJNDGGRAAAEDGIhAAGGAAIAAAAGDGUNDGTLDGOjAACiDGShDGRRAAC6AAECAADSAAAAAAAGAACeAAB4DHHTDHGXDGlnDGgLDGdJAAAwDGfNAAAiAAAGDGkNDGjJAAAkAAAAAAACDG1RDGwLDGvjDGqhAAA8DGsJAAEuDGuNAAHiAAAGAAFADG0NDGzJAAAkAAAAAAACDHFDDHEhDG_LDG-jDG7JAAEuDG9NAAHiAAAGAAFADHDNDHCJAAAkAAAAAAACAAFkAAAKAAAUAAAQAAA6DKFTDKEjDI7VDHOdAAA0DIOLDHtZDHSJAAAsDHghDHVRAAA8DHfNDHYXAAB8DHeDDHbBAADuDHdPAAAcAABeAAECAAAGDHsDDHrNDHkXAAB8DHqRDHnBAADYDHpPAAAcAABeAADAAAAGAAEkDINBDH-hDH1XDHyJAAAsDH0NAAB8AAAGDH9PDH4JAAAsDH6RAAA8DH8DAAGKAAECAAB4DIGXDIBNAAB8DIFDDIEJAAAsAAAGAAEkDIMPDILDDIKRAAAEAADAAAEkAAB4AAA6DI6JDInZDImNDITXAAAkDIdhDIWRAAA8DIcDDIZBAADuDIbPAAAcAABeAAECDIlDDIkRDIhBAADYDIjPAAAcAABeAADAAAEkAAACDI5BDI4NDIrXAAAkDI3PDIyhDIvDAAGKDIxRAAA8AAECDI2DDI1RAAAEAADAAAEkAAB4AAACAAA6AAAADKDXDI-nAACmDJePDJZDDJOJDJDZAAAcDJNBDJGNAAAkDJMLDJJRAAAEDJLhAAGKAAC6AAAiAAB-DJYLDJRZAAAcDJXBDJURAAAEDJWhAAGKAAC6AAB-AAAmDJdRDJchAAA8AAEkAABQDKCBDJ1RDJsJDJjNAAAkDJrLDJqZDJnDAADYDJphAAA8AAEkAABoAAAiDJ0LDJvhAAA8DJzDDJyZAADYAABoAAEkAAAmDKBDDKAZDJ7LDJ6hAADuAAC6DJ_JDJ-NAAAkAAAiAAAmAABoAABQAAGMAADcAAFCDLrVDLqXDLlJDLkjDKddDKMnAAAaDKUhDKPRAABaDKRLAABEDKTNAAEcAAAiDKcRDKbDDKYLAABEDKaNAAEcAAAiAAEkAAJMDLFhDKwNDKhRAAFKDKpZDKkPAADyDKoBDKnDAADuAADeAAAODKvBDKuDDKtPAAFIAAFEAADeAAA6DLELDK7ZDK0RAAA-DK6DDK3BAADuDK5PAADkAAAOAADeDLDBDK-RAAA-DLCDDLBPAAFGAAFEAADeAAA6AAACDLbZDLQNDLPRDLODDLLBAAIsDLNPAADyAAAOAAEkAAJODLaLDLZRDLYDDLVBAAIqDLXPAADkAAAOAAEkAAJOAAACDLjBDLiPDLhDDLgRAAAEAAJOAAEkAAFEAAA6AAFCDLpLDLoNAAB8AAAGAAAmAACeDMNXDMMnDL5hDL4dDLzJDLyjAAI0AACiDL3LDL2jAAI0AACiAAAmAAAQDMLDDMCBDMBRDMAdDL_jAAI0AACiAAAQAAC6DMKPDMJZDMIjDMHdAADgAAAQAACiAAB-AAAOAAC0AAE-AACeAABW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1116
