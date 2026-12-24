module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 320, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [68], [132], [257], [260], [136], [516], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13488, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨540726, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786486, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨12675, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨12312, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨14544, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50694, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12928, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨53320, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12366, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20915, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36936, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨25941, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨39448, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25752, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨20520, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541101, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25256, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542888, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25003, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨37510, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23624, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨21787, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨36894, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨41672, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨50376, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22040, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨14470, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14920, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨199240, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨246992, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405544, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨197248, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨249936, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨218624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨239744, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297128, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237640, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43160, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303784, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨631424, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨236032, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413720, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨221224, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨352280, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨799952, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606248, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592408, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672424, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨51368, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656072, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657560, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197808, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198864, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨676480, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨352896, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨198184, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨13864, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354512, ⟨[(2,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨304280, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨551064, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨428184, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329240, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363032, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨299696, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300568, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨800944, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340016, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨605232, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236592, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨342624, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨800328, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨416328, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨408648, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨415952, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨238816, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240680, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39976, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨296136, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨693424, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Aa8fAI9NAD8HABxPAAGXAAByAAmlAAJVAAFEAALLAAAEAAZJAAOTAAAKAAQbAABcAASjAACiAAYdAAVZAAA4AAXhAAFAAACkAAA-AAlTAAcbAACCAAeZAABQAAghAAFAAAknAAjjAADgAACkAAEmAAAUABMdAApZAAA4AA1bAAsTAACCAAuJAABcAAwLAAAcAA0jAAzVAACGAAAUAACcAA3LAAAcABDJAA6TAAAKABAjAA9VAACGAA_nAADmAAAgABCVAACGAACsABFVAACGABLTABKhABJnAADWAAAgAAEkAAAUABcbABPTAACCABRZAABQABVjABUhAAC6AACwABbVABYJAABcABaLAABOAACcAACsABwjABnTABgJAAAKABinAADgABmLABlVAABOAAAgAABkABvnABqJAADmABuLABtVAABOAAA-AABkAADsAACUABzZAABQAC7bACkdAB3JAABcAB5LAAAcACTjACETAB9XAABIAB_VAAA-ACBnAAD0ACDlAACUAAAgACGlAACUACInAAD0ACSVACPDACMFAAA6ACOhAAC6AAEcACRhAAC6AAEcAAAUACdVACWTAAA-ACclACZXAAAWACbhAAFAAACqAACcACjTACihAChlAAFAAACcAADoAAAUACulACnJAABcACpLAAAEACtTACsVAAD4AAB8AAFCACyjACxhAAC6AACwAC6TAC1JAABcAC5LAC4VAAEUAAB8AACcAADyADjdAC-LAAAcADQJADPTADCVAABwADEXAAA2ADKhADHlAAFAADJnAADWAAAgADOlADNjAACiAACkAACYAAA0ADiVADblADUXAAAWADaTADXhAAFAADZjAACsAACkAAA0ADhhADeXAAAWADgnAADWAAEiAAEkAAAiADtlADsTADpJADoVAAAQAAB8ADrLAAAEAABkAAA0AD7TAD6hADzJADyjAACaAACUAD5LAD4VAD3jAAEEAACUAAB8AABkAACwAAA0AGGJAEdLAEAdAAAcAEClAAAEAEEbAABcAEUVAEHTAAAUAETjAEOPAELXAABiAENnAADmAADsAEQXAABiAESnAADmAADsAACUAEcTAEbjAEYXAAA2AEanAADmAAAgAACUAAA-AEfbAABcAFFTAEwjAEjlAACiAEvhAEmXAAA2AEoPAACqAEsdAErVAABwAABOAEunAADmAABqAACWAE8dAEzVAABwAE7PAE2ZAAE6AE6lAE5hAAE-AACkAACoAABOAFElAE_VAAAQAFDPAFChAAE-AADIAABOAACUAFxdAFYjAFRVAFKlAACiAFQhAFNPAACmAFPZAACuAAA0AACWAFXZAFUhAACuAFWlAACiAACWAAEGAFqVAFbXAAAWAFjZAFePAAB8AFihAFhlAACwAACyAACqAFpPAFolAFnhAACYAACkAACoAAA0AFwlAFvZAFuhAACwAAEEAAEGAACsAF9jAF8PAF1lAACiAF7ZAF4nAADmAF6XAAAwAADsAABaAABgAGFPAGEhAGDlAGCVAACYAAA-AACUAADIAABgAHKLAGJlAAAEAGLdAAAcAG1bAGgTAGPVAAEUAGXPAGSZAAA0AGWjAGVhAACqAACwAADGAGfjAGaXAABIAGeZAGdnAAFIAAAgAAB8AAEQAGujAGpVAGoPAGlZAAEYAGnhAAE2AACwAAAKAGtZAGshAACkAAEWAACIAG0VAGzPAGyZAAEYAADGAAAKAACsAHJZAHAPAG5VAAEYAG_TAG-jAG9hAACqAADKAACUAAA-AHIVAHHhAHEXAABiAHGnAADCAAEOAADKAABYAAAsAIcdAH7VAHmlAHPXAAAWAHbTAHSbAAA-AHaZAHVPAAB8AHXhAACwAHZjAACsAACaAAAsAHlPAHeZAAB8AHkbAHhjAACUAHjhAACYAACaAAAsAAAKAHwbAHpTAAA-AHvjAHuPAHthAACSAACWAAAKAACcAH6ZAHzPAAB8AH5TAH4hAH3jAAC0AACcAACWAAAKAAAsAIbTAIaPAILbAIGjAIBnAAD0AIDlAACUAIFXAABIAAAgAIKhAIJlAAECAACcAACaAIZZAIUjAIPnAAD2AIRlAADyAITXAAAwAAAgAIYhAIXlAACwAACcAACaAAAsAABOAAAUAI8bAIvPAIuZAIhTAAA0AIphAIkjAACkAIolAInVAACYAAAUAACcAItjAIsnAAFIAADQAACaAABaAI7TAI2jAIzXAABIAI1nAAFIAABqAI6lAI5VAAD4AABOAACcAAAKAABkARJXAL2TAJBbAABIAKhJAJ0lAJPHAJGPAAAKAJIVAAAYAJKZAABWAJMjAADqAJOhAAEaAACkAJRVAAAYAJrLAJUjAACcAJaPAJXZAAAwAJZhAADwAACkAJcdAADYAJqhAJlDAJgFAAACAJkZAJjnAADCAAD0AAB8AJpZAJonAADCAAD0AAB8AACSAJzPAJuZAAAwAJwhAADwAJyjAADqAACkAABOAKMdAJ3LAADYAKBHAJ6ZAABWAKAnAJ9jAADaAJ_hAADUAACkAADSAKDVAAAWAKLPAKGZAAAwAKKhAKJjAACqAACoAACWAABOAKgjAKVHAKQPAAAKAKShAACaAKUZAABWAACwAKXnAADaAKfLAKehAKbVAAAUAKdPAACqAAD6AADWAABKAACUAK5jAKklAADqAKmnAADaAK4dAKpVAAAWAKxPAKsZAAAwAKwLAKvHAADeAAAsAADSAK3HAK2ZAK1LAABaAADSAADOAAD6AAEIALhdALMZAK9VAAAWAK_PAAAwALHHALCLAABaALGlALFhAACwAADoAACcALLhALKlAACwAAEQAACaALgHALXLALQPAADeALSVAAAWALWhALVnAADQAADmAACkALZVAAAWALflALePALdhAADwAACkAAAiAACcAAAsAL1nAL0lALlVAAAYALtPALoZAAAwALsHALrLAAC4AABkAAAsALzHALyLALxZAABSAAB8AABkAABYAACUAADmAOePAMnVAL6lAAAYAL8dAAAWAMULAMJbAMAJAAEuAMCZAAAwAMGjAMFhAAC2AACwAMIHAABOAADGAMLZAAAwAMTjAMOHAABOAMSJAMRhAADoAACwAAAsAACUAMmnAMXZAAAwAMfbAMeHAMbJAAC8AMdjAAFIAACcAABaAMlHAMkJAMjjAADiAACUAABkAABaAABKAN_JAM-HAMrbAAC8AMvLAMudAADeAAA-AM1jAMylAAESAM0nAADiAADSAM9dAM8lAM5ZAAAwAM7hAADwAACkAACsAAA-ANqLANRbANIjANDdAABkANFhAAC2ANHnAAFIAADWANKZAAAwANMdAABkANQhANPlAADwAACsAAC0ANpdANilANVhAADwANdDANYFAAAAANajAACcANcZAAAwAACkANfZAAAwANhjAACcAACkANkZAAAwANonANnjAADkAACsAAEsAAA-AN0hANtZAAAwANzbANwjAAC2ANylAADwAACsAAEGAN2ZAAAwAN-dAN9bAN8jAN7nAAD0AADWAAEEAAEGAABaAOdLAOOHAODdAADeAOFlAAC4AONbAOMjAOJZAAAwAOLnAAFIAAAaAACsAAA-AOQZAAAwAOcbAOXjAOUhAAC2AOWnAAFIAADWAOblAOahAADwAACaAACsAAAsAAAUAPUVAOhdAAAWAO_LAOklAAAYAO0bAOnJAAEuAOvjAOuHAOrZAAE8AOthAAE4AACwAAAKAOzHAOyZAAE8AADyAAAKAO-ZAO3HAAE8AO9hAO8JAO7jAAEoAACUAAAKAAECAAA0APTnAPClAAAYAPMbAPFjAAFIAPLJAPKZAPJHAAAsAACyAADyAACcAPSHAPRZAPQhAADCAAECAAA0AABgAABKAQYHAQJdAPuLAPjlAPaZAABSAPibAPdjAACUAPfJAABkAPhhAACWAACqAAA0APtjAPqbAPnnAAD0APpJAABkAAAaAPsZAABaAAA0AACsAQIJAP7bAP2jAPzlAACUAP1nAAD0AADSAP6lAP5hAADKAACqAACsAQHZAQClAP_hAACwAQBjAADGAACqAQGhAQFnAADCAADSAACYAAA0AAAUAQXbAQWZAQNJAAAsAQVLAQQlAABSAQUjAQTnAAFIAAAaAACsAAAUAAB8AAA-ARIJARHLAQqjAQjbAQedAABkAQglAACcAQinAAFIAAD6AQllAACcAQpdAQonAADkAAD6AAA-AQ-dAQ9lAQ2FAQvDAAAAAQ1hAQyZAACwAQ0bAABkAAA0AACqAQ8hAQ5ZAACwAQ7bAABkAAA0AACqAACsARGbARFlAREZARDhAAEkAACqAAB8AACsAAA-AABOAAAKAWzTAUKPASpVARkbARPdAAA-ARRlAAD4ARdLARUZAAA0ARWJAAAUARchARZjAACqARbHAABOAADGAACwARjnARgZAAA0ARihAADAAACwAABKASAJARnLAAAUARpHAAAKARzZARsdAAB8ARynARvlAADMARxhAADCAACWAABKAR5hAR2lAACYAR4jAACqAACoAR_dAR-lAR9jAACsAACkAACWAABaASSjASHZASEdAAB8ASGnAAFMAAEIASRHASKLAABOASMlAACsASQdASPhAACqAAEkAABkAAAsASedASVZAAB8ASdHASYLAABOASclASbhAACYAACkAACcAAAsASonASnlASiZAADMASmHASlLAABOAABkAAAsAACUAADmAUJLATIJAStHAAAKAS5ZASwlAAEeAS4nASzbAAA0AS1dAAFCAS3jAAFMAACUAAAgATHdAS8bAABkATCjAS_lAACcATBnAADkAAAgATGlATFhAAEcAACkAAEyAAB2ATqbATZjATMZAAA0ATSdATPnAAD0ATRlAACUAAAgATYHATVlAACyATXnAAFIAAAgAAB2ATlHATclAAC-ATknATfdAABgAThZAAA0ATjhAADAAACwAAAgATpnATohAADAAACaAADmAUIdAT7ZAT0nATvjAAD2ATxHAABaATzhAADCAACaAT6lAT3HAABSAT5hAACwAADWAAAgAUHHAUCjAT_nAADcAUBlAACyAAAgAUGnAUFhAADQAACkAADmAAAsAAB6AABiAVuVAUtJAUOLAAAUAUsHAUblAUSZAAEgAUUbAAD4AUWjAACsAUadAUZhAAEWAACkAAEAAUldAUebAAA-AUgZAACIAUkhAUjjAACaAAFGAAD8AUrZAUqnAUphAADCAAD8AABKAAEAAAByAVNbAU-jAUxdAAA-AU9HAU0lAACsAU6LAU3ZAAEGAU5hAAEEAACwAU8nAAFIAABKAAByAVMHAVBdAAA-AVHLAVElAAD4AVGZAAEGAAE0AVLnAVKlAAD4AACcAABKAAByAVtHAVedAVdZAVSLAABaAVYlAVVhAACwAVXjAACsAADuAVchAVbnAADCAADSAAD8AAAuAVsLAVljAVilAACsAVkhAAEEAAEKAVrZAVqnAVplAABSAACUAADmAAAuAABkAAByAWyLAWxHAWWJAWFlAV0ZAABSAWEdAV3bAABkAV_DAV6FAAAAAV8hAACWAV-jAACcAACkAWBhAACWAWDjAACcAACkAAB8AWNdAWMnAWJbAABkAWLhAADQAACYAAAgAWVZAWQbAAAsAWUhAWTnAADCAAAgAACYAAB8AWsbAWhjAWelAWbZAABSAWddAACUAAB8AWgnAAFIAAAgAWrhAWklAACWAWqnAWndAADQAWpZAADCAAB8AAAgAADuAWwdAWvZAABaAAAuAAB6AAByAABiAa7JAZQLAYBHAXUdAW5bAABkAW7ZAABaAXFjAXEPAW_lAACcAXBnAADkAXDVAABOAAAgAAA0AXTPAXIVAABOAXSnAXPDAXMFAAAAAXOhAADQAACkAXRhAADQAACkAADaAAA0AXslAXXZAABSAXZjAACcAXnPAXcVAABOAXmbAXjDAXgFAAACAXihAACWAAC0AXlhAACWAAC0AAA-AXrbAXqhAACWAACqAAA0AX4bAXvZAAAsAXzjAXyhAACaAACwAX3VAX2PAABOAADyAACsAYAjAX_VAX8PAABOAX-hAACaAAECAAA-AACUAYnjAYUbAYFdAABkAYTPAYMZAYJhAACkAYLnAAFIAADWAYOlAACcAYSVAYRhAADoAACwAAB2AAByAYmPAYfVAYeZAYZnAAFKAYblAACcAYddAAB8AADsAACOAYldAYinAADkAYklAACcAAAgAAA-AAByAZPPAY6bAYrdAABkAYzZAYyhAYvlAAEkAYxVAAAiAACsAACeAY5lAY4hAY3VAACYAAB2AACeAAEwAZOZAZNnAZCVAY_lAADMAZBdAAB8AACUAZMdAZJDAZGFAAAAAZIhAADCAACeAZLhAADCAACeAAA-AADaAACOAAByAaaHAZ3bAZkjAZZdAZWlAACUAZYnAAD0AADSAZbZAAAsAZjVAZiPAZflAAEMAZhnAAFIAABKAAEAAABiAZ2lAZ1VAZoPAAEMAZqZAAAsAZ0dAZxFAZuDAAA6AZwhAADKAACqAZzhAADKAACqAAEAAABiAACgAaZdAaMlAaDZAaCVAZ9PAAB8AZ_hAACwAaBjAADGAACqAABiAaLPAaKVAaHjAAEQAaJhAACYAACkAABiAAA0AaYjAaXVAaUZAaRhAACaAaTPAAB8AAD8AaWhAACaAAEqAABiAACgAAD-Aa6PAa5VAawdAanlAagZAAB8AambAajjAACUAalhAACYAACeAACOAavjAasbAarnAAD0AADSAauZAAB8AACOAACgAa4nAa3ZAa0hAADCAa2lAADMAACWAABaAABKAABiAAByAAA2As8NAkxXAfITAbBJAAA2ActLAbkHAbFPAAByAbHVAABiAbRdAbKnAABKAbMZAABaAbQhAbPlAACWAADMAADCAbblAbUjAACgAbYbAbXZAACOAAB8AbanAADSAAD0AbjZAbebAACOAbijAbhhAACeAACYAACUAAB8AcIbAbndAAD-Ab1lAbqjAACgAbsVAABiAbwZAbvhAAEqAACaAb0hAbzPAAD8AAB8AACaAb_ZAb4PAAA0Ab6VAABiAb-jAb9hAACkAACYAAEQAcBVAABiAcHPAcGhAcFjAACqAADGAACwAAB8AccjAcLlAACgAcNVAABiAcbPAcaZAcRdAAEAAcVFAcUhAACqAADKAcZDAcYhAACqAADKAAA6AAAsAAEMAcodAcnZAcgVAABiAciPAAEAAcmlAclnAABKAAFIAAEMAAAsAcslAcrnAADSAAD0AACUAd9HAdYjAcxPAAByAdHbAc0ZAACOAc2nAADaAdCVAc5dAAA-Ac9DAc8hAACeAADCAdBFAdAhAACeAADCAAAAAdGlAdFdAACUAAB8AADMAdXdAdQZAdLlAAEwAdNhAACeAdPVAAB2AACYAdShAACeAdWlAdVVAACsAAAiAAEkAABkAdsbAdbPAAByAdjVAdedAAA-AdinAdhlAAAgAACcAADkAdlZAACOAdrnAdqlAdpdAADsAAB8AACcAAFKAd8dAdvPAAByAd3ZAd2lAdzVAAB2Ad1hAACwAADoAACcAd7hAd6nAADWAAFIAACkAABkAerdAeUlAeJbAeCjAACUAeEVAAA-AeIPAeHhAAECAACaAABOAeTZAeQjAeNVAACsAePPAADyAABOAeShAACwAACaAAAsAeqZAepjAecPAeZbAAA0AebhAACqAACWAeoVAefbAAA-AejDAeihAAC0AACWAenFAemhAAC0AACWAAACAABOAACcAABSAfHbAfGZAe9jAewPAAA0Ae8VAeznAADaAe3DAe2hAACkAADQAe7FAe6hAACkAADQAAAAAABOAe_PAAA0AfFlAfEnAfDVAAAgAABOAADkAACcAABaAABkAhyPAgPVAfMLAABiAfOHAAByAfqJAfVbAfSdAAB6AfUZAAAuAABaAfhjAfYhAADuAfglAfbnAAAgAffdAfeZAAB8AADCAADQAACWAfllAfknAAAgAAFIAfpZAfodAAB8AACUAABSAf8lAf1dAfuZAAB8Af0bAfxhAACYAfznAAAgAADCAAAsAf3nAAAgAf7bAf6hAACYAADQAABkAgOZAf_dAAB8AgNbAgGDAgFhAgEjAACkAACcAACWAgMFAgLhAgKjAACkAACcAACWAAAAAABkAABSAhRJAgybAgTHAAByAgjdAgWLAABkAgejAgZZAAAuAgbnAADmAgdlAACUAABSAgilAghhAAEKAAEEAACsAglZAAAuAgxLAgslAgphAAD8AgrnAADSAADCAgwhAgvjAADuAACsAACwAABaAhCjAg1HAAByAhBdAg8LAg5nAABKAg7lAACcAAD4AhAlAg_ZAAE0AAEGAAD4AAA-AhQdAhFHAAByAhPlAhKLAhJnAABKAAFIAhOZAhNhAACwAAEEAAEGAACsAAA-AhxLAhUHAAByAhmlAhddAhYZAAEAAhanAABKAhchAAD8AADCAhlbAhkZAhhhAAD8AhjjAAFGAACaAACIAAA-AhwZAhvbAhujAhrdAAEAAhthAACkAAEWAACsAAD4AAEgAAAUAjUVAh1LAABiAi3JAiWbAh5dAAB6AiHZAh8HAAAsAiCjAh_nAADmAiBhAACkAADQAiGnAiFlAAAgAACyAADcAiPnAiKlAAAgAiOHAiNhAADWAACwAABSAiVjAiUHAiThAACaAADCAABaAAD2AiojAidHAianAADmAichAACaAADAAinlAignAAAgAimdAilZAikhAACwAADAAAA0AABgAAC-Ai2ZAixdAisHAAB2AiwlAivnAAAgAAFIAACyAi1nAi0lAAAgAACUAAD0AAA0AjTHAjIZAi7dAAB2AjHbAjCjAi_lAAEyAjBhAACkAAEcAjGlAjFnAAAgAADkAACcAABkAjSlAjLnAAAgAjRbAjQdAjPjAACUAAFMAAFCAAA0AAEeAAAKAkabAj_JAjujAjjdAjanAADmAjclAACUAjiZAjfHAAAsAjhLAABkAABOAADMAjtZAjmHAAAsAjsLAjplAACcAjrhAACkAACYAABOAAB8Aj6ZAjxHAAAsAj5LAj4lAj1dAABkAj3hAAEkAACqAACsAABOAj-dAj9nAAEIAAFMAAB8AkZLAkYHAkPZAkKhAkFdAABaAkHlAACWAkJjAACkAACsAkOlAkNjAACoAACqAACYAkXdAkSnAABKAkWlAkVhAACWAADCAADMAAB8AAAKAAAUAkwdAkvlAkkLAkfnAABKAkjZAkihAACwAADAAAA0AkuZAktJAkohAACwAksjAkrHAADGAABOAACqAAAUAAA0AAD4AAA-AqFTAnePAmpVAlmHAk3JAAAKAk5LAABOAlXjAlEdAk9bAAA-Ak_lAACsAlBZAAB8AlDhAACqAAEkAlGlAACsAlOFAlJhAACqAlNZAlMbAAA0AABkAACwAlWDAlRhAACqAlVZAlUbAAA0AABkAACwAAAAAlfbAlelAlbdAAA-AldnAAD6AADkAACcAlldAlklAljnAAD6AAFIAACcAABkAl2dAlpbAAA-AlrZAAB8Al1JAluLAAAUAl0lAlxjAACsAlznAAAaAAFIAABSAAAsAmSLAl5JAAAUAmHbAl8ZAAA0AmClAl_hAACYAmBnAADSAADCAmGhAmFjAACqAADGAACwAmNjAmKlAACsAmMhAACqAADKAmRlAmQnAADSAAD0AACUAmelAmVjAACsAmZbAmYZAAA0AABaAmdnAmcJAAAaAABkAAD0AmoZAmhbAAA0AmnjAmmJAmlhAACqAACWAABkAACUAABSAnddAnALAmtnAABKAm_lAm2bAmxHAABgAmzZAAA0Am1hAAECAADCAm-jAm5JAACcAm7ZAADyAm9HAACyAAAsAAFIAAAYAnclAnNbAnEZAAA0AnMHAnHhAAECAnJJAAAKAnLjAACUAAEoAAE8AnbJAnUjAnRHAAAKAnTZAADyAAE8AnWHAAAKAnaZAnZhAACwAAE4AAE8AAEuAAAYAAAWApWVAn_JAniLAAAUAnyHAnxZAnmbAAAsAnsjAnplAACsAnrhAACaAADwAnwhAnvnAADWAAFIAAC2AAAwAn-dAn9lAn2bAAA-An4jAACsAn8ZAn7nAAAaAAFIAAAwAAC4AADeApBHAoWLAoNhAoMZAoFdAABaAoHbAAEGAoJjAAEEAoLnAADWAAD0AAAwAoVZAoQbAAEGAoUjAoTlAACsAADwAAC2AAAwAowbAoZdAAA-AohlAogZAodnAAEsAofjAACsAADkAAAwAovhAooDAonZAomjAACkAACcAAAwAouFAotjAosZAACkAAAwAACcAAAAAADwAo6jAo5ZAo4dAo1hAAC0Ao3lAACsAADwAABkAAAwApAdAo_hAo-nAADWAAFIAAC2AABkApVbApSLApNjApGdAAA-ApIlAACsApMZApLhAACkAADwAAAwApRlApQnAADSAADiAAESApUdAAA-AADeAAC8AqElAqDdApsLApbnAABKAprZApkbApfHAABaAphJAABkApjjAACUAADiApmHAABaApqJAppjAACcAAFIAAC8AAAwAp4bAp3ZApwjAACUAp2HApzJAAAsAp1hAACwAADoAABOAAAwAqCJAqBZAp-jAp9HAADGAABOAqAhAACwAAC2AAAwAAEuAAAWAAAYAs7bArcJArFjAqedAqLnAADmAqNlAACUAqdVAqWPAqRHAABYAqTLAABkAqVZAAB8AABSAqcZAqZHAAAsAqbLAABkAAC4AAAwAAAYAq0ZAqhHAAAsAqrLAqqVAqllAACcAqnPAAAiAqphAACkAADwAAAWAqzPAqyVAqvhAACkAqxnAADmAADQAAAWAADeArEVArDPAq8HAq5hAACaAq7lAAEQAACwArCLAq_lAACcArBhAADoAACwAABaAAAwAAAWArblAranArJdAAEIArZVArSPArNHAAD6ArPZAADOArRLAADSAABaArYZArVLAADSArXHAAAsAADeAAAwAAAWAADaAADqAsKlArzdArgjAACUArsHArrnArkLAABKArmhAADWArqVArpPAAD6AACqAAAUAADaAryPArxhArwZAACwAABWAACaAAAKAsJLAsAHAr_VAr4PAABOAr-ZAr7hAACWAr9jAACoAACqAAAwAAAWAsIZAsDnAADSAsHjAsGhAACkAADUAADaAABWAADYAswHAsvVAsWLAsPPAABOAsVZAsUhAsTjAACkAADqAADwAAAwAsujAspPAsodAsbhAACSAshDAseZAAB8AsgnAAD0AADCAsnFAskZAAB8AsmnAAD0AADCAAACAADYAstZAsshAACkAADwAAAwAACcAAAYAs6PAs5VAs4ZAs3jAs2hAACkAAEaAADqAABWAAAYAAAKAABIAx-HAv1JAuyLAthdAtCbAABkAtQPAtFTAAAKAtLjAtIlAACcAtKVAABOAAD4AtPXAtOnAABqAAFIAABIAtSZAABaAtgTAtZhAtWjAACaAtYnAADQAAFIAtfjAtclAACcAteVAAAUAACYAACkAAA0AuDVAtkTAAAUAtmPAABOAt2bAtpZAAAsAtvjAtshAACaAtulAACcAACwAt1nAt0lAtzXAAAgAAAwAADyAAD2At8jAt5hAACaAt7lAACcAAECAuCnAuBlAuAXAAAgAABIAACUAAD0AuZlAuQbAuHZAAAsAuPPAuKTAAAKAuMhAACWAuOjAACcAAC0AAB8AuYTAuTjAACcAuVPAAAKAuXhAACWAACSAAA-AuxXAumTAudPAAAKAulZAugbAAAsAukjAujhAACaAACYAACUAAB8AuwbAupZAAAsAuvPAuuhAutjAACaAACsAACwAAB8AAA-AAAWAv0lAvzdAvKbAu3ZAAAsAvBPAu6VAABYAu8hAADKAvAXAu_nAAEOAADCAABiAvJVAvETAAA-AvGjAACUAvIhAADKAACqAAEYAvgTAvTjAvOVAACsAvQPAAAKAvSZAADGAAEYAvZVAvWZAACIAvYhAAEWAACkAvbPAAAKAvfZAvehAACwAAE2AAEYAvyVAvrPAvkjAAEQAvqXAvnZAAB8AvpnAAAgAAFIAABIAvxZAvujAADGAvwhAACwAACqAAA0AAEUAAAcAAAEAxfLAxebAw5TAwOdAwDjAv8PAABgAv-hAADIAwAlAACUAwCVAAA-AACYAwFPAABgAwNlAwIZAABaAwMnAwLXAADsAAAwAADmAACiAwojAwXVAwSlAACsAwUZAAEGAwWhAAEEAACwAwnXAwgZAwbPAAA0AwdlAACoAwfhAACkAACYAwmPAwjhAACqAwllAACyAACwAAB8AAAWAwwVAwrZAAEGAwvhAwulAACWAACiAACuAw4lAwzhAACWAw3PAw2ZAAA0AACuAACmAACiAxPjAxEdAw9lAACUAxDVAxAPAABOAxChAADIAAE-AAAQAxOVAxHPAABOAxNZAxKlAACoAxMhAACkAAE-AAE6AABwAxdlAxShAACWAxcXAxbPAxYdAxXnAABqAADmAxaVAABOAABwAACqAAA2AACiAABcAx9dAx8lAx7bAxsVAxlTAAA-AxnjAACUAxrXAxqnAAAgAADmAAA2Ax6TAxvjAACUAx1PAx0XAxznAADsAADmAABiAx5XAx4nAADsAADmAABiAAAUAABcAAAEAAAcA0KPA0JZAzCbAybdAySlAyFTAAA0AyHhAACwAyPJAyKLAABkAyMVAAB8AyOjAACUAAEEAyRjAACUAACaAyUTAAA0AyYJAyXLAABkAAAEAyaVAAB8AAAQAzBLAywJAyfVAAAiAynlAyihAAEkAymXAylnAAEiAADWAAAWAyvXAyqTAAA0AyuhAytjAACkAACsAAFAAAAWAyyTAAA0AzAVAy_XAy6hAy3lAACYAy5jAACkAACiAy-lAy9nAAAgAADWAAFAAAA2AABwAAAcAzadAzRlAzOjAzHTAADyAzNJAzKLAACcAzMVAAB8AAEUAABcAzQhAACwAAC6AzZJAzYLAzVTAAFCAzXVAAB8AAD4AAAEAABcA0IJA0HLAzujAzlVAzgTAAAUAzihAADoAzklAACcAAFAAztTAzolAACcAzsXAzrhAACqAAFAAAAWAAA-Az-TAz9lAz8nAzzVAAAUAz3DAz2hAAEcAAC6Az7FAz6hAAEcAAC6AAA6AAD0AACUA0GXA0FVA0EnA0DlAAAgAACUAAD0AAA-AABIAAAcAABcAABQA12XA1XlA0ydA0jbA0QjAACUA0aTA0TnAADsA0ZJA0WLAABkA0YVAAA-AABOAADmA0iJA0hnA0eLAABkA0gVAAAgAABOAADgAAAKA0xTA0wZA0tjA0oVAACsA0sJA0rLAACcAABOAABcA0vhAACwAAC6AABQAACCA1WZA1LbA1KLA0_JA0-VA05TAAAUA07hAAEkA09nAAAgAADWAACGA1JTA1EjA1DVAACsAACGA1IVA1HnAAAgAADmAACGAAAKAAAcA1VTA1UJA1TLA1QjAACcA1SVAAAUAACGAAAcAABcAACCAAA4A11VA10LA1nJA1cTAAAUA1mbA1lZA1khA1hnAAEmA1jjAACkAADgAAFAAABQAACCA1zTA1ybA1xjA1sdAAA-A1wZA1vhAACkAAFAAAA4AACiAABcAAAKAAAEAAFEAABy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1470
