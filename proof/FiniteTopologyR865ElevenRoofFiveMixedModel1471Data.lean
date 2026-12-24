module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1471

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [896, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [136], [257], [129], [132], [258], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296136, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296454, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12928, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨14920, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨542214, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49581, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14470, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨541854, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50334, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12312, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨62598, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨554118, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨540726, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨211077, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨20520, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨224261, ⟨[(1,6), (4,6), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨656072, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590280, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27654, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨222464, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨590539, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨199173, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589907, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630787, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨41419, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (1,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543280, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50376, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨327781, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨25003, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨352259, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328909, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨24678, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨328104, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨352664, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25806, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨22040, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨627072, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨39448, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348544, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨547352, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209280, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨13542, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨210149, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨341123, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607488, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨360453, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196693, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨341205, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328859, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327731, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨352341, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨197016, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨51368, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36936, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25752, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨13488, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692248, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨36894, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364571, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨430104, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨296197, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300315, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨50437, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21787, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨610331, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨672920, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606632, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606259, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨607387, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨360531, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360904, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631192, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨632112, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨296094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42293, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨41373, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693424, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨544840, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37253, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12675, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨42339, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296275, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20915, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨13864, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨788648, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨801320, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23624, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨303152, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨304387, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨53715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50515, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541493, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237573, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239872, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43267, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨39976, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548870, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551171, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26798, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223405, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨221608, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15406, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨13611, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨353024, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨413774, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨545414, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨919704, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413720, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨415878, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨544798, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396294, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨198813, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨415952, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨350341, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨547099, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426696, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199733, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨428184, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58117, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295341, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541957, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198245, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394085, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨219317, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨342243, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨340011, ⟨[(1,6), (2,6), (0,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨208973, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨800944, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨342197, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329901, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨12366, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨211272, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨329219, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨405544, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨14544, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14667, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨340400, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨541101, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672424, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨676480, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨49838, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨615168, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨606891, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610947, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨295598, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨299048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨37510, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430720, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨656133, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41733, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨631552, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨365187, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨328363, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨300568, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨693800, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨607024, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49973, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361296, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212013, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨41672, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25256, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨25445, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨362651, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42592, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800328, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51507, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13133, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨21837, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨348237, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨363011, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25941, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197325, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨12757, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨44080, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20965, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210216, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BO6fAjxlAMOVAAFXAAAYAFrTAAIbAAICACMPAA5HAAMNAAAQAAOJAABWAAQjAAFWAAmFAATLAAA2AAldAAeRAAXBAADYAAZZAABGAAbDAAASAAdhAACUAAAuAAgDAAASAAkhAAjBAACyAAFSAAFqAABKAA4nAAvhAAqRAACUAAuDAAtBAAGWAABMAAAMAA3BAAyLAAA2AA2DAA1RAAAKAAFqAAAMAAC2AABUAA7ZAAEeACLJAA-LAABaABkNABVRABChAACUABMBABFFAADYABHDAAAKABJjAADsABLdAAAUAABYABOjAADsABUDABRFAAAMABTdAAAUAABYAAAuABXjAADsABhDABaFAAAMABgBABdhAAD0ABfdAAAUAABYAABMABjdAAAUAABYAB6FABxRABoBAADYABwdABrhAACUABtDAAASABvjAAFWAAAuAABYABzDAAASAB5BAB2hAACyAB4jAAFWAAGUAAGgACKDACBhAB-RAACUACABAAGWAABMACHBACERAAAKACGjAAFWAAGUACJjAAFWAAGIAAGSAABAAEAJADTNACQLAAAEACuRACThAACUACbFACWBAADYACYjAADsACaDAAAMAAAuACdjAADsACnDACgBAAAKACmZACjHAADKACldAAAUAAFAAABQACtZACqHAADKACsdAAAUAAE-AAA6ACwjAADsAC-DACzFAAAMAC3hAC2BAAD0AABMAC9ZAC6HAADKAC8dAAAUAAFCAACmADKZADBHAADKADDdAAAUADJBADIFADHhAACyAAFCAAE-AACEADMdAAAUADSBADRFADQhAACyAACmAAA6AAEOADVLAABaAD_HADYZAAHIADuFADlRADcBAADYADkdADfhAACUADhDAAASADjjAAFWAAAuAAD6ADnDAAASADtBADqhAACyADsjAAFWAACmAAEOAD-DAD3RADyhAACUAD0BAAAKAD2jAAFWAABQAD9BAD6hAAGWAD8jAAFWAACmAABMAAA6AAAyAFENAEDLAAAEAFDdAEgFAEPRAEIBAADYAEKhAACUAEMDAAASAEOjAAFWAAAuAERDAAASAEbBAEUhAACyAEWjAAFWAEaHAEZZAADKAACmAADCAEfHAEeZAADKAAEOAAAGAEyRAEjhAACUAEtDAEmBAAAKAEojAAFWAEsHAErZAADKAABQAAFoAExHAEwZAADKAAA6AAA0AFCBAE9DAE2hAAGWAE4jAAFWAE8HAE7ZAADKAACmAADCAFBHAFAZAADKAAA6AAA0AABMAABKAFcFAFTRAFIBAADYAFKjAAFWAFSnAFRZAFODAAASAFQhAACUAAAuAAGcAABUAFVDAAASAFbBAFYhAACyAFajAAFWAAFqAAFSAFqDAFjhAFgRAACUAFiBAAGWAABMAFljAAFWAFpRAFoBAAAKAAC2AAFqAAAMAJFNAFuLAAAEAG6JAF3HAFyPAAAQAF0ZAADKAF2bAAC0AAAgAF5bAAC0AGZdAGKRAGBBAF-FAADYAGADAAEUAAAmAGDhAACUAGFjAADsAGJFAGIDAAAMAAAuAABuAGMjAADsAGYhAGTBAGQDAAD0AGSFAACyAAAmAGXFAGWDAAAMAAAKAABMAAAsAG5PAG4nAGdjAABUAGrhAGkBAGhFAABoAGjDAABwAAAmAGmRAACUAGqDAGpFAAAMAABMAAAKAGzBAGyRAGvFAADYAGxDAAEUAAAmAAAsAG3DAG2FAAAMAABuAAAuAADeAAHaAIidAHnPAG-HAAAQAHAZAABGAHSRAHRbAHIBAHFFAADYAHHDAABqAAAmAHKhAACUAHMjAACAAHQFAHPDAACQAAAuAABuAABAAHmbAHdFAHWDAACQAHYjAACAAHchAHbBAACyAAAKAAAsAHfjAACAAHlBAHkDAHjhAACGAAAsAAAmAABMAABAAIJRAH4FAHrBAADYAHzbAHujAACAAHwDAACQAHyhAACUAAAuAH3HAH2ZAADKAAAgAABWAIIDAIBbAH8BAABqAH-hAACUAIAjAACAAABuAIDhAACUAIHHAIGZAADKAAAgAABWAAAmAIhHAIMZAADKAIgbAIXFAIQDAACQAISjAACAAIWhAIVBAACyAAAKAAAsAIZjAACAAIfBAIeDAIdhAACGAAAsAAAmAABMAAAgAABWAJEnAIpPAImHAAAQAIoZAAEeAABYAJDbAI-FAI1BAIuhAABoAI0HAIxDAACQAIzZAADKAAHWAABWAI3DAACQAI9RAI8HAI7ZAADKAAHWAABWAAAKAJCHAJBZAADKAAHWAABWAABKAAB6AMNJAK4bAJJLAAEiAKPPAJMZAAEeAJwRAJfHAJQhAACUAJYFAJTDAACQAJVBAADYAJXjAADqAAAuAJajAADqAJeBAJdDAAAGAAAmAABuAJvdAJmBAJjFAADYAJlDAABqAAAmAJohAACUAJqjAACAAJuFAJtDAACQAAAuAABuAABYAJ-FAJzDAACQAJ5jAJ2HAADqAJ4dAACAAABYAJ9hAJ8BAACyAAAKAAAsAKEjAKBHAADqAKDdAACAAABYAKOBAKNDAKMhAKJHAAC6AKLdAACGAABYAAAsAAAmAABMAK3HAKSZAABAAK2dAKjRAKaBAKXFAADYAKZDAABqAAAmAKchAACUAKejAACAAKiFAKhDAACQAAAuAABuAKtFAKmDAACQAKojAACAAKshAKrBAACyAAAKAAAsAKvjAACAAK1BAK0DAKzhAACGAAAsAAAmAABMAAD6AAAyAMIHALfZAK8LAAG2ALedAK_PAABGALBjAADWALPRALIBALFFAADYALHDAADaAAAmALKhAACUALOFALNDAADSAAAuAABuALXFALWhALTBAACyALVDAADSAAAKAAAsALdBALcDALbhAADUAAAsAAAmAABMAAEEAMHPAL0FALjDAAD-ALtRALmLAAA2ALoBAADYALqhAACUALsjAADqAAAuALvjAADqALzhALyBAACyAAAKAAAsAL-RAL3hAACUAL5jAADqAL9DAL8BAAAGAABuAAAmAMAjAADqAMGBAMFDAMEhAAC6AAAsAAAmAABMAAAgAMMPAMLZAAEeAAAiAAAyAAAoAYqLAQ1JAMSNAAAEAP4dANnTAMWXAAB0AMYbAABKANAHAMbZAABYAMdPAABWAMvFAMgDAAAAAMoRAMjhAAHMAMlBAAHQAMnjAADmAAAuAMqjAADmAMuhAMtBAACyAAEOAACmAMxjAADmAM5hAM4DAM1BAAC8AM3RAAHMAABMAAA6AM_BAM-DAM9RAAAKAACmAAA6AABQANmPANDZAAHWANVFANGDAAAAANORANJhAAHMANLBAAHQANNjAADmAAAuANQjAADmANUhANTBAACyAAGgAAGUANXjAADmANfhANeDANbBAAC8ANdRAAHMAABMAAGSANlBANkDANjRAAAKAAGUAAGSAAGIAAAyANpbAABKAOTHANsZAABYAOSPANvXAADEAOBFANyDAAAAAN6RAN1BAAAwAN3hAACMAN5jAADmAAAuAN8jAADmAOAhAN_BAACyAAAKAAAsAODjAADmAOLhAOKDAOHBAAC8AOJRAACMAABMAAAmAORBAOQDAOPRAAAGAAAsAAAmAABuAAAgAO_DAOWFAAAAAOmBAOZhAAC8AObjAADmAOlRAOiPAOfXAAHmAOhZAAEWAAAiAOkXAAHmAAAyAAAsAOojAADmAO4hAOxRAOsXAAHyAOwPAOvZAACcAAAiAAAyAO3PAO2XAO1ZAADIAAHoAABMAAAIAO-PAO9XAO8ZAADIAAGIAABuAAH0APlPAPSZAPDXAADIAPFjAADmAPRFAPMhAPJBAACyAPLRAACcAAAKAPQRAPPBAAEMAAAuAAAsAAAmAPkFAPVjAADmAPdhAPYBAACyAPcRAPbXAAHyAAAiAAAKAPjRAPiBAPhXAABMAAAiAAAuAAAsAAGSAP3FAPojAADmAPwhAPrBAACyAPvRAPuXAAHyAAAyAAAKAP2RAP1BAP0XAABMAAAyAAAuAAAsAAAOAP-XAP7TAAB8AP9bAAEiAABsAQAbAAEiAQuZAQDHAAG2AQtnAQaFAQHjAADmAQRhAQKBAABoAQMDAAACAQQRAQPPAACYAAAyAABqAQTDAAACAQZRAQYBAQXPAAEMAAAyAAAuAABkAQsDAQdjAADmAQlhAQgBAAC8AQkRAQjPAACYAAAyAABMAQrBAQqRAQpTAAAKAABsAABkAABcAABiAAE8AQ0PAQzHAQyTAABWAABsAAEgAABGAQ3NAAAEAV1HATqXASFPARUTAQ9ZAADIAQ_jAACeARRFARCDAAAmARIhARFRAACMARHnAAEaAABUARQBARLRAABMARNdAADEARPnAAEaAABUAAAuARTnAAEaAABUARqRARXhAACMARZdAADEARbnAAEaARjFAReBAABMARibARhDAACQAABwAABsARpDARobARnBAAEwAABoAABsAAAMARsdAADEARunAAEaASEhAR5FAR4bARzBAACyAR1ZAADIAR3DAACQAAAKAABsASDBASCDAR9ZAADIASBbASAjAAAuAABUAABsAAAMAAEyAABSAS_bASITAAAqASejASLZAAGaASZhASORAAEuASUFASRBAACyASTDAACQAAAKASYDASXBAAAuAAEyAAAMASbnAAB2ASddAACAAABGAS-nASthASmBASjDAAByASlFAABoAAAMASoRAAE2ASsDASrFAACQAAEyAAAKAS1DASwFAACQAS0BASzRAAEwAAAsAAC2AS9BAS4ZAAG2AS8FAS7RAABMAAAsAAAMAAAuAABUATBZAAG2ATpTATURATFhAAHyATNFATIBAABMATKDAAAmATMjAACeAAAuATTDATQBAAAKATSjAACeAAC2AAAMATeFATXjAACeATdhATaBAACyATcDAAAmAAEOAACmAToBAThjAACeATndATmDATlhAAHuAACmAAAMAABGAAH2AAAgAUydAUxTAUOPATvjAAG0AT9DATyFAAGqAT4hAT1BAAHEAT3RAACMAABMAT8BAT7RAAAKAAFqAAC2AUFRAUAhAACMAUEBAUDFAAAwAAAMAAAuAUNBAUIZAABYAUMFAULhAACyAAFqAAAMAAFSAUubAURjAACAAUfhAUURAAFMAUaDAUXBAACGAUZFAACQAABMAUeFAUdBAACyAAFSAAAMAUnFAUmRAUjBAAF4AUlDAACQAAAuAAFqAUtBAUsDAUrRAAAKAAFqAAAMAAC2AUwZAABYAAGcAAAoAV0nAVLFAVKTAVHPAU4jAAG0AVAhAU7BAABoAU9DAAGyAU_RAACMAAFSAVCDAAGyAVGRAVFBAAF6AAAuAAFqAVJZAAG2AABGAAAoAVzTAVOZAAG2AVgbAVRjAAB2AVZhAVURAAHAAVYBAVXDAAByAAAMAABMAVfBAVeDAVdRAAAKAAFqAAAMAAC2AVyPAVxDAVqBAVlhAAHEAVnRAAAKAVpjAAG0AABkAVwRAVthAACMAVvjAAG0AABcAABMAAAMAABGAAAoAAE8AX5TAWobAV5XAAAqAWjnAWiPAV9ZAAAgAWPFAWGBAWBhAABoAWDRAAG-AWFjAAB2AAFqAWIDAACQAWORAWLhAAHAAWNjAAB2AAAuAAFSAWZRAWShAAHAAWUjAAB2AWYBAWXDAAAKAAAMAAC2AWhBAWcjAAB2AWgDAWfhAAByAAFqAAAMAABMAAAyAWndAWmjAACAAABUAAE8AX4ZAXTPAWsjAAG6AXSnAW_hAWwRAACYAW4FAWzBAABoAW1DAAG4AW3XAADIAAFSAW-DAW7BAAHCAW9XAADIAABMAAAMAXJFAXCDAAG4AXEXAADIAXIRAXHBAAEMAAAuAAFqAXLXAADIAXRBAXQDAXPRAAAKAAFqAAAMAAC2AABUAX3XAXmRAXXhAAHyAXfDAXaFAAAmAXcjAACeAXeBAAAKAAC2AXlFAXiBAABMAXkjAACeAAAuAAAMAX2dAXpjAACeAX1hAXwFAXtBAACyAXvDAAAmAAAGAX0DAXzBAAHuAAAIAAAMAADCAADMAAAyAABAAYpPAYoXAX9ZAADIAYnbAYinAYPFAYCDAACQAYIhAYFBAABoAYHRAAE2AAAKAYKjAAB2AYOBAYNRAABMAAAsAAAuAYZRAYShAAE2AYUjAAB2AYYBAYXDAAEwAAAMAAC2AYhBAYcjAAB2AYgDAYfhAAByAAAsAAAMAAEyAYmdAYljAACAAABUAACWAABAAAAoAABWAfiJAbvNAaCHAYvZAADKAZXPAYyTAABWAY0jAADsAZGRAY3hAAD2AY_DAY6BAAAGAY8FAAAMAY-XAAAyAABuAZDFAZCBAAAIAAAuAZFXAAAyAAAmAZWhAZPDAZKBAAD0AZMFAAAMAZOXAAAyAABMAZTFAZSBAACyAAAKAZVXAAAyAAAmAAAsAZZbAAC0AaBTAZcXAAAoAZwRAZfhAAHSAZnFAZijAADsAZkBAAEyAZmDAAAMAAAuAZvdAZqjAADsAZuBAZtDAAAKAAA6AABQAABGAaAdAZzjAADsAZ_hAZ6BAZ3DAAD0AZ5FAACyAAA6AZ-DAZ9FAAAMAABMAAEOAACmAABGAAAgAaEbAAC0AbITAaHjAADsAalhAaKRAAHSAaSDAaNBAAD0AaPFAAAMAaRXAAAoAABMAaedAadPAaWZAAFEAacBAaZFAACyAabXAAAoAAFGAAFIAAA2AakBAahFAACyAajXAAAoAABiAABqAbBRAasFAapDAAAMAarBAAEyAAAuAauXAAAoAa8dAa3BAayDAAAKAa2PAa1ZAAFEAAFGAAA2Aa7ZAa6PAAFEAAA2AAHUAbADAa_BAAAKAABcAABiAbHdAbGZAbFPAAFEAAA2AAH-AABkAbudAbtZAbsPAbNXAADIAbbhAbUBAbRDAAD0AbTFAACyAAAmAbWRAACcAbaFAbZDAAAMAAAKAABMAbdjAADsAblFAbkRAbhBAAEMAbjDAAAMAAAuAAAsAbrBAbqDAbpRAAEmAAAsAAAmAABuAAA2AAEYAABsAfhXAdQTAb3ZAb0PAADIAb2HAACaAAA2Ab5bAAAqAcjRAb8hAAHyAcQFAcHHAcAPAABWAcCBAABMAcEDAAAmAcGjAACeAAAuAcJBAABMAcPdAcMDAAAmAcOjAACeAAAuAABYAceDAcZHAcUPAABWAcWBAAAKAcYjAACeAACqAcbBAAAKAcdjAACeAAGIAciHAchPAABWAACoAAGSAc7HAcmPAABWAcwFActhAcqBAACyAcsDAAAmAAEOAcvjAACeAACmAc6dAc5BAc4DAc1hAAHuAc3jAACeAACmAACoAAEQAABGAdPdAdGFAdDhAdABAACyAdCDAAAmAAFIAdFjAACeAAH-AdOBAdNDAdKhAAHuAdMjAACeAAH-AAGSAAEQAABYAeoHAdnjAdUZAADWAdWPAAF2AdmbAdjFAdghAdbBAACyAddRAAEuAdfDAACQAAAKAdidAACAAABGAdldAACAAABGAAAgAeLRAd6FAdrBAABMAdxZAduDAADSAdwhAAHyAAAuAdzhAAHyAd5DAd2PAAA0Ad4bAACQAAAgAAAuAeKDAd9hAAHyAeJBAeAbAAEwAeCPAAAGAeIZAeHdAeGnAAFwAAFQAABsAAAgAAF-AAFOAeZFAeYhAeVDAeQZAADSAeSPAAA0AeUbAACQAAAgAeXBAACyAAAKAAAsAenBAemnAelDAekhAefZAADUAehbAAByAejPAAHeAAAgAAAsAAFOAAFQAAEQAfgPAerZAADIAffbAfGRAevhAAHyAe5FAeyDAACQAe4dAe1jAACAAe3BAABMAAAuAABYAfBnAe8jAAB2AfABAe_DAAEwAAFOAAF-AfFdAfEjAACAAAFQAABYAfanAfRFAfKDAACQAfQBAfNhAABoAfPjAAB2AAAsAAAKAfZBAfUjAAB2AfYDAfXhAAByAAAsAAFOAAEQAfedAfdjAACAAAFQAABYAAEYAAA2AAAeAjwTAg7bAfmXAAAqAg2nAgLPAfqjAAB2Af6RAfthAAHAAfzFAfwDAACQAfyBAAG-AAAuAf5NAf4BAf3DAAAKAAFKAAF0AAAeAgCDAf9FAACQAgBBAgAhAAByAADAAABMAgKNAgJBAgIFAgHhAABoAADAAAFKAAECAAAeAgdFAgUBAgPhAABoAgRRAAG-AgTjAAB2AADAAgWDAACQAgcRAgZhAAHAAgbjAAB2AAAuAAECAg1NAg0HAgpRAgihAAHAAgkjAAB2AgoBAgnDAAAKAAFKAAF0AgzBAgsjAAB2AguZAADKAgyDAgxhAAByAADAAAFKAABMAAA2AAAeAg6dAg5jAACAAAH8AAE8AjvdAiYZAhpPAhAjAAFUAhCXAADIAhoNAhVhAhOFAhHBAACyAhJHAADKAhLDAAG4AhNRAACcAAECAhQRAACcAhUDAhTBAAHCAABMAAFKAhdFAhYDAAG4AhcRAhbBAAEMAAAuAADAAhnBAhmnAhhHAADKAhlDAhkRAAAKAADAAAFKAAH8AAF0AAAeAiTXAiARAhthAAHyAh1FAhwDAAAmAhyBAABMAh0jAACeAAAuAh3jAACeAh7NAh6HAADKAAA2Ah_BAh-DAAAKAAAMAAC2AiSHAiDNAADKAiFjAACeAiRhAiMFAiJBAACyAiLDAAAmAAECAiQDAiPBAAHuAAEQAAAMAADAAAA2AiXNAiWHAADKAAA2AAAeAjKXAixRAichAAHyAikFAifBAABMAihjAACeAijDAAAmAAAuAimjAACeAisNAirHAiqPAAAyAADOAABAAiwBAivDAAAKAAAMAAC2AjJPAi0jAACeAjIhAi_DAi4FAAAmAi6BAAHuAi-NAi9HAAAyAABAAAEQAjHBAjCFAACyAjGNAjFHAAAyAABAAAAMAAECAADAAADOAjuNAjtHAjsPAjPjAAFyAjdRAjShAAD2AjYFAjVBAAAIAjXDAAAOAAAuAjcBAjbDAAAKAAFKAAF0AjrhAjkFAjhBAACyAjjDAAAOAAECAjqDAjpBAjonAABmAAH8AABMAAFKAADAAADOAABAAAAeAABKAABaAxxbAo8TAj1XAAAqAoHnAkoNAj5JAAC0AkFPAj8HAAHYAj-ZAAAgAkAjAAB2AkEdAkDLAAA4AADmAAFgAkNVAkILAAHgAkKdAABsAkMjAAB2AADmAkPjAAB2AknHAkgFAkTDAACQAkZRAkWBAAG-AkYhAAHAAAAuAkfLAkcZAADKAkedAAA4AABGAADmAkmLAkjdAAA4AklZAADKAABGAADmAADqAmWFAlNdAksDAACQAk0RAkvBAAF4AkxhAAGsAkzjAAB2AAAuAlKLAk3JAABKAlBPAk6jAAB2Ak8VAABsAlAhAk_BAABoAAFSAACUAlJHAlEVAABsAlIhAlHBAABoAAFSAACUAAAyAlMVAABsAAAeAlPjAAB2AltPAlSZAAAgAlaJAlVHAABWAlZLAlYVAABaAAEgAABYAlsLAllRAleBAAG-AlkHAlhDAACQAljhAAHAAAAuAAFgAlrhAloBAABoAlqDAACQAAFSAAFqAADmAmVHAmCZAlxJAABAAl7RAl0BAAG-Al6LAl3DAACQAl5hAAHAAAAuAADmAmBhAl-BAABoAmADAACQAAFSAAFqAmMhAmFBAABoAmLLAmKJAmJVAABaAABGAAFsAAD6AmURAmTLAmQBAAG-AmSDAACQAAAuAAD6AACcAAAyAnWLAmnJAmadAABKAmgZAmdPAAAgAmfHAABAAAAyAmiVAABaAmmHAmlPAABWAABGAAEgAnBPAmqjAAB2AmyRAmthAAHAAmxDAmwBAAAKAAC2AAAMAnABAm7VAm2dAABsAm4HAAA2Am6ZAAAgAAFgAm_DAm-hAAByAACUAAAMAABMAnVHAnMRAnFhAAHAAnHjAAB2AnLDAnKBAAAKAAC2AAAMAnOjAAB2AnUhAnTDAnSBAAByAABMAAAMAAFqAAAyAnuhAnZRAAHAAntVAnmPAndjAAB2AnlJAngdAABsAniHAABWAnkZAAAgAABYAADmAnsBAnpDAAByAnrjAAB2AAFcAABMAAAeAnwjAAB2AoGJAoFVAn8PAn1HAABWAn7BAn4ZAAAgAn6dAABsAABYAACCAoEBAn_dAABsAoDZAoCHAABAAAAyAAD6AACCAAAeAADmAo7VAocLAoLNAAHgAoNJAABaAoVPAoQdAABsAoSZAAAgAoUHAAA2AAEKAobHAoYdAABsAoaZAAEYAABOAAAyAo6NAofJAAC0AohdAABsAo1HAooFAolPAAHYAonZAADKAABOAo0jAorPAAHYAovhAouZAADKAABOAozBAoyZAADKAABOAABoAADkAo5PAo4ZAAAgAABYAAEaAAAaAAAcAtAJAo_NAAC0AsDVAqILApDdAABKApLZApGXAAH4ApIHAABAApKPAADOAAAyApVjApOnAAB2ApQXAAH4ApUPApTHAAA2AAEKAABOAqHPApwDApZFAACQApjBApcRAAECApihApfHAAA2AphnAAByAAEKAAAsApthApqRApnnAAD8AppHAAA2AAEKApsXAAH4AABMApvXAAH4AABuAqEFAp7RAp0BAAEAAp6hAp3nAAD8Ap5HAAA2AAEKAAAuAqDhAqCBAp_HAAA2AqBnAABoAAEKAAAKAAAsAqGHAAA2AAFYAAFUAsCnArJdAqkFAqNDAACQAqdRAqQBAADcAqShAACwAqYPAqVXAAAWAqXjAAB2AAAuAqcHAqbjAAB2AAAuAAHEAqfXAAAWAqjhAqiBAABoAAAKAAGQAqmXAAAWAq4RAqphAACwAqxHAqsjAAB2AqwBAqvDAABqAAAmAABuAq3PAq2BAq1DAABqAAAmAACCAAAyArIBArBHAq8jAAB2ArADAq_hAAByAAAsAAAmArHPArGDArFhAAByAAGQAAAmAAAyAABMArLjAAB2ArnFAriPArPDAACQArdRArWBArTZAAEMArVHAAEGAABYArchArZZAACYArbHAAD4AABYAAAuArhhArgBAABoAAAKAAAsArmHArlZAABAAAFUAAG0Ar9PAr8DAr3RArwBArtZAAEOArvHAAAGAABYAr2hArzZAACYAr1HAAD4AABYAACCAr7BAr6hAAByAAAsAAGAAAFcAsBHAsAZAABAAAFUAAG0AAAaAsHnAsGjAAB2AAFWAs_LAsKdAABKAs-XAs5PAsiFAsXRAsQBAABMAsSDAACQAsWhAsVjAAEuAAFWAAGWAshhAsaDAACQAscZAADIAsgBAsfjAAEsAAFWAAAKAACUAsuRAstDAsmBAAEwAsoZAADIAsshAsrjAAEuAAFWAABoAAAkAs4hAs3BAs2DAszZAADIAs1jAAAuAAFWAAAkAAF8AACUAs9ZAs8HAABAAAHkAABGAAAcAAAaAw2LAuNNAtcVAtFdAAA4AtRPAtIZAACiAtKHAAA2AtMXAAAeAtQnAtPjAAB2AAFgAACgAtVZAtUHAADKAABWAtbjAtYnAAB2AtaXAAAeAABOAAFUAtedAAA4AuMjAthnAAB2AuLXAt2ZAtpRAtmPAADIAtoHAADKAABWAt1hAtwFAttBAAEsAtvDAACQAAAKAt0DAtzBAAAuAAF8AAAkAACUAuGDAt_RAt6BAAEwAt-HAt9PAAAyAABGAACWAuFhAuCBAAAuAuEFAACQAAF8AACUAuKHAuJPAAAyAABGAACWAAAcAAFWAw1XAvkPAu5dAuSVAAAWAuoRAufDAuWBAAEwAuejAuZnAAB2AubFAACQAudhAAEuAABoAAFWAunjAuihAAEuAumBAulFAABMAAAMAAGWAAFWAu4jAuxDAusFAACQAuwhAuvBAAAuAAEyAACUAu3BAu2hAu1FAAEsAAAMAACUAAAKAAFWAu7ZAADIAvdjAu-nAAB2AvQhAvJFAvCBAAEsAvIHAvFDAACQAvHRAAEuAAAKAAEKAvPDAvMBAAAuAvORAAEuAAEyAAAMAvcRAvXDAvUBAAEwAvWFAACQAABoAvbBAvaFAABMAAAMAABwAABSAvjnAviHAvhVAAA2AAFWAAFgAABUAw0HAwRVAvodAAAWAwOjAv7DAvsFAACQAv0RAvvhAAEuAvxBAAEwAvznAAB2AABoAv6BAv3hAAAuAv5ZAAE0AACcAAEyAwFRAv-hAAEuAwAnAAB2AwEBAwDFAABMAAAMAABwAwNBAwMFAwJhAAEsAwLZAAE0AACcAAAMAAAKAwQZAAE0AAFUAwzjAwkDAwdRAwWBAAEwAwYnAAB2AwaFAACQAwchAAEuAABoAwjhAwgFAACQAwiBAAAuAAEyAACUAwshAwrFAwoBAAEsAwqRAAEuAAAKAAAMAwyRAwxBAwwFAABMAAAMAAGWAACUAAFWAABWAAAoAxwjAw5nAAB2AxvXAxchAxRFAw-BAAEsAxQVAxBdAAAWAxJZAxEPAADIAxIHAxHNAADKAAAaAABWAxPHAxMDAACQAxORAAEuAAAKAABYAABaAxbVAxUdAAAWAxaDAxXRAAEuAxZBAAAuAAEqAABIAABaAxuRAxjDAxgBAAEwAxiFAACQAABoAxtBAxmFAABMAxsNAxrdAxqVAAAWAABaAABIAAAMAAC8AAHMAACuAADmBDBdA3yLAyTVAx2XAAAWAx4NAAA4AyIJAyBPAx8HAAA2Ax-ZAABGAyATAABaAAAiAyDTAABaAyHHAyGZAABYAAAgAAAyAyOPAyLZAABGAyNHAAA2AABAAySHAyRZAABYAAGcAAAyA05ZAyWHAABYAzwPAyZXAADIAy_TAy-nAydJAAHWAyfjAAGoAyvFAyiDAAFaAyoRAylBAAEMAynhAACYAAAuAyuhAyrBAABoAytNAAA4AAFSAACUAy9DAy4RAyzBAAAKAy1NAAA4Ay3hAACYAAC2Ay8hAy7BAAGwAABMAACUAAFmAAAcAzZRAzOFAzNnAzKJAzFDAAAAAzHBAAEMAzJjAADkAAFWAzMNAAA4AAAoAAAcAzYDAzXnAzUJAzTjAADkAAFWAzWNAAA4AAAoAAAcAAAmAzvhAzmDAzlnAziJAzfFAAAAAzhBAADwAABMAzkNAAA4AAAoAAAcAzuFAzpNAAA4AztBAzsnAABoAAAcAAAKAAAmAACUA0QJAzzNAAA4A0PnAz-FAz3DAAAAAz7TAz6XAAB0AAAyAz9jAADkAAFWA0OXA0BTAAB0A0JhA0IDA0FBAADwA0HRAAE2AAAIAAAOA0NBA0MjAADkAAFWAACIAAAyAAHkA0SNAAA4A04jA03TA0kDA0jnA0YFAADGA0eRA0bhAAAsA0dBAAAKAACIA0iBA0hhAAAuAACUAAAIAAHkA0uRA0tXA0ohAAAsA0sBA0rFAABMAAAMAAC6AAAyA02BA01XA00hA0zFAABuAAAMAACUAAAyAAAGAABWAADqA29PA2IHA09XAADEA2HnA1sTA1XRA1CJAABWA1MFA1FBAAAwA1HjAAGmA1JDAAGqA1LhAADuAAAuA1ONAAA4A1WDA1RhAADuA1TBAAAKA1VjAAGmAAC2AAAMA1ZjAAGmA1hDA1cFAAGqA1ghA1fBAAGuAABMAACUA1rFA1qhA1lBAABoA1nJAABWA1pNAAA4AAFSAACUAAFmA2ARA15FA1wBAAAwA12JA1zDAAAAA11hAADuAAGWA14NAAA4AAAoA1_jA18JAADkA1-NAAA4AAAoAAFWA2GjA2DJAADkA2FNAAA4AAAoAAFWAAAcA28JA2LNAAA4A2xTA2OXAAB0A2wnA2fFA2SDAAAAA2aRA2VBAAEqA2XhAAHOA2ZjAADkAAAuA2ehA2dBAABoAAGgAACUA2pRA2oDA2jhAAHOA2lBAAAKA2njAADkAAGIAAGSA2vDA2uhA2tBAADwAABMAACUAAGSAAAcA27nA24DA21FAAAAA23jAADkAAFWA26jAADkAAFWAAHiAABAA3HJA3GTA3BXAAB0A3FnA3EjAADkAAIAAAAcAAAgA3JNAAA4A3xHA3wjA3vXA3ehA3dTA3WFA3RBAABuA3TDAAAmA3VRAAAsAAEOA3YRAAAsA3cBA3bDAAAuAAAMAAH2AAAgA3oBA3nRA3iFAABMA3mDA3lTAAAKAAAgAAAMAACUA3uDA3tFA3sTAAAmAAAgAAC4AACsAAGcAAIAAABAA-IVA6bZA32PAABGA5OHA35NAADKA4jJA4inA39XAAAWA4PFA4ADAADSA4IRA4DBAADcA4FhAACwA4HjAADQAAAuA4OhA4LBAABoA4NTAACWAAAKAAGQA4ZRA4ShAACwA4YBA4VDAADgA4XTAACWAAAmAACCA4hBA4ghA4dDAADiA4fTAACWAAAmAAGQAABMAAAaA5NnA4mXAAAWA46FA4xRA4qBAADcA4shAACwA4wDA4vTAAAkAAAoAAC8A45hA40BAABoA44DA43TAAAkAAAoAAFSAAGQA5ERA5DDA4-hAACwA5CBA5BTAAAKAAAoAACCAAAMA5MBA5LhA5KDA5JjAAAuAADmAAAMAAGQAABMAAAaA5QXAAAWA6aNA51JA50nA5lFA5cRA5XBAADcA5ZTAAAUA5bjAABUAAG0A5eDAAAMA5gTAAAUA5khA5jBAABoAAAKAACMA5nTAAAUA5vhA5uDA5rBAABwA5tRAACwAABMAAAmA5zBA5yjAABUAAG0AAGOAAEaA6ZTA6IRA6HnA6AFA57BAADcA59DAAAkA5_hAACwAAC8A6ChAACwA6GBA6FDAAAKAAA0AAGOAAEaA6YhA6XnA6QFA6NDAAAkA6PBAABoAAAGA6WBA6VDA6UjAAAuAADmAAA0AABMAAEaAACMAABWAAAyA6dXAAAWA7bNA6qJA6hTAAAUA6pPA6kHAAB-A6onA6njAABUAAGaAAEcAAAgA6uPA6tHAAB-AABAA7aHA7FRA7EnA67FA60BAADcA62hAACwA66DA65TAAAkAAAgAAC8A69hAACwA7DBA7CDA7BTAAAKAAAgAAA6AAGMAAGKA7ZhA7YTA7RDA7QnA7LFAAAkA7PBA7OjAAAuAADmAABMAAGKA7XFA7WBA7VnAABoAAGKAAEOAAA6AAAgAAGiAABAA9ZPA8wJA8FHA8EnA7xFA7iDAAA8A7qRA7lBAADcA7nhAACwA7pjAADoAAAuA7whA7tBAABoA7vTAABWAAAKAAGQA77RA70hAACwA76BA73DAAAGA75TAABWAAAmAACCA8DBA8ChA7_DAADyA8BTAABWAAAmAAGQAABMAAAaA8bFA8anA8RRA8KBAADcA8MhAACwA8QDA8PTAAAkAAAiAAGGA8ZhA8UBAABoA8YDA8XTAAAkAAAiAAGgAAGQAAAaA8vDA8ohA8nTA8iRA8hjAAAsAAGaA8mBA8ljAAAuAAGaAABMAAAiA8uBA8tRA8sTAAAKAAAiAAGQAACCAAGSA9YTA9XjA9ERA9DnA88FA83BAADcA85DAAAkA87hAAAsAAC8A8-hAAAsA9CDA9BBAAAKAACCAAAMAAAaA9ODA9NnA9IFAAAkA9MBA9LhAAAuAAGQAABMAAAaA9WBA9VFA9UhA9TnAABoAAAaAAGQAAAMAAFSAADmAAAoA-HHA-GJA9zFA9oRA9nnA9gBAADcA9ihAACwA9mDA9lTAAAkAAAgAAGEAAAaA9yhA9xnA9sBAABoA9wDA9vTAAAkAAAgAAEOAAAaAAGQA-FDA9-hA99jA94BAAAuA98RA97TAAAsAAAgAABMAAGYA-EBA-DRA-CTAAAKAAAgAAGQAACCAAA6AAGcAAAyA_kZA-lNA-YJA-NHAADKA-XPA-QTAAFEA-SXAADIA-WjA-VnAABUAAAcAAFWAAA2A-aHAADKA-kPA-jTA-ijA-fnAAGoA-hXAADIAAAcAADmAABaAAA2A_jnA_iXA-pPAABOA_hHA-8JA-tTAACaA-5FA-wDAADSA-2hA-zBAABoA-1RAAE2AAAKA-4jAADQAAFWA-7jAADQAAFWA_OFA_NTA_GRA_BBAABMA_DDAAAmA_FhAAE2AAC8A_MhA_JBAABoA_LDAAAmAAECAACUAABaA_gTA_ZhA_SRAAE2A_YDA_XBA_WjAAAuAADmAAEQAAAMA_fBA_eDA_dRAAAKAACUAAAMAACCAABaAAA2AAAeAAAaBCEPBBNHBAANA_xJA_qTAABWA_wjA_tXAAAyA_vnAABUAAAcAAFWA__TA_-jA_5hA_2nAABeA_4XAAAyAAAcA_7XAAAyA_9nAABeAAAcAADmAABaBAmJBADTAABWBAljBAkXBAVhBAOFBAJBAAFoBALDAAA0BANRAADCAAAKBAQRAADCBAUBBATDAAAuAAFOAAEQBAdFBAYDAAA0BAcRBAbBAABMAAGWAACUBAjBBAiRBAhDAAAGAAFOAACUAACCAAAeAAFWBBMjBBLXBA6hBA5TBAyFBAtBAABuBAvDAAAmBAxRAAAsAAECBA0RAAAsBA4BBA3DAAAuAAAMAAEQAABaBBKRBBDBBA-FAABMBBCDBBBTAAAKAABaAAAMBBJDBBIFBBHTAAAmAABaAACCAAC8AACUAAAeAADmBCDTBCCjBBdNBBcJBBXRBBUXAAAoBBWnAABUAAAcBBZXAAAoBBbnAABUAAAcAABABBxDBBoRBBnXBBiBAAAKBBkFAAAmBBmhAAAsAACCAAAeBBwhBBvXBBsFAAAmBBuBAAAuAAEQAAAeAACUBCBFBB6RBB1hAAAsBB5BBB4XAABMAAAeAAGGBCABBB_hBB-XAABuAAAeAACUAAFIAAGSAAGaAAEYBDAHBC_JBCWNBCVjBCUTBCPRBCMXAAAoBCOnAABUAAAcBCRXAAAoBCTnAABUAAAcAAAgAAIABC-jBC9XBCqhBCpTBCiFBCdBAABuBCfDAAAmBChRAAAsAAEOBCkRAAAsBCoBBCnDAAAuAACoAAEQAAAgBC0FBCzRBCuBAABMBCyDBCxTAAAmAAAgAACsAACUBC8BBC7DBC6RBC5TAAAKAAAgAACUAACoAACCAAAeAAIAAADOAAA2BJTZBGGnBGFjBFYTBEBJBDINAABUBDKPAAHGBDMHAADQBDkFBDjXBDQDAAAmBDahBDTBAABoBDVRAAAsBDZLBDYVAABaAABqAACEBDiBBDdRAABMBDhLBDgVAABaAACUAACMAACGAAAyBD0LBDnVAABaBDzDBDuRBDrhAAAsBDtBAAAKAACIBDyBBDxhAAAuAACUAAAIAACSBEADBD7RBD4hAAAsBD6BAAAKAACCBD_BBD-hAAAuAACMAAAIAACKBEDPAAHGBEvDBEGFAADGBEYRBEJhAAAsBEXLBEQHBENNAADKBEPBAAAKAAC-BEUNBETVAAFQAADMBEWBAAAKAAC-AABKBEkHBEjLBEcVAAHKBEgBBEfhAAAuAACUBEiNAADKAAHwAABKBEuhBEnBAAAuBEtNBEsLBErVAAFQAADMAABKAAAIAACOBFXLBFCVBEzNAAFQBE1HAAHKBFBFBE8BBE5RAAG8BE7hAABoAACOBFARBE_hAAAsAACGAAAGAAAMBFWHBFNRBFGhAAAsBFMBBFJFAAG8BFLNAADKAAAMAACGBFVBBFSFBFRhAABoAACUBFUNAADKAAAMAABqAADMAABKBF0JBFbNAABUBFzVBFkLBFfXAAH8BFhPAAEIBFjHAADQAAAyBFsFBFnHAADQBFrPBFqXAADIAAEEAAHaBFyXBFvPAADIBFxHAADQAAHaAAEEAABsBGELBGDVBF8NBF5PAACiBF7HAADKAABWBGCXBF_PAADIBGBHAAE0AABWAAAoAABsAABKAACABIiVBHtLBG4NBGLXAAAeBG3TBGiFBGPDAAFOBGZBBGSRAAEQBGUHAADKBGYhBGXjAAF-AACAAAE2BGhhBGcHAADKBGgRBGfjAAAsAACAAAE6AACGBG2DBGtRBGmBAAAKBGoHAADKBGsjBGrhAAAsAABoAACABGvHAADKBG1hBG0jBGzBAAAuAABMAACAAAE2AAE4AADeBHsJBG7TAABaBHrXBHURBHJFBHABAABMBHCHAAE0BHIjBHFDAAFKBHHhAADAAACGAACABHTDBHMHAAE0BHSjBHPBAAECBHRhAADAAABoAACAAAE4BHqhBHhDBHYHAAE0BHgjBHbBAAAuBHdFAAFKBHfPAADIAAAIAACABHpFBHkHAAE0BHojBHnBAAF0AAAKAACAAAE4AAFMAADeAAGeBIhJBIgNBHxHAADKBIbPBH0XAADIBIIFBIHTBH4DAAAMBIABBH7RAAEMBH_hBH-jAAC2AACAAAE2BIGhBIFRBIEjAAAsAACAAAE6AACGAADeBIaDBIZTBISBBINRAAAKBIRhBIQjAAAuAACAAAE2BIYRBIXhBIWjAAAsAACAAABoAABMAADeAAE4BIfTBIeXAAAoAAEaAAHaAAAaAABKBJSXBJRTBJKJBI3FBIoHAACaBIuRBIrNAAAoBItPAADIAAHkBI2hBIxDAAAmBIzNAAAoBI1PAADIAAHkAACUBI5NAAAoBJBRBJADBI9HAACaBI_PAADIAAHkAAE4BJJhBJIDBJFHAACaBJHPAADIAAHkAAE4AACUBJQNBJNPAADIBJPHAADKAADMAAGeAABsAAAcBMvPBLcHBKPTBJYJAABWBKOLBJjNBJcVAAA2BJeXAAAyBJinBJhjAABeAACAAAAcBKNnBJ4FBJ3jBJuBBJpRAAG8BJrhAABoBJtVAAA2AACUBJwDAADGBJ0RBJzhAAAsAACGBJ2VAAA2AABqAACABKMDBKDBBJ8RAAAKBKCjBJ_VAAA2BKBhAAAuAACUAACABKLhBKIRBKHjAAAsAACABKKVAAA2AAHwAAC-AAAMAAGeAABKBLbVBKSLAAA2BLaJBKxNBKcRBKXXAAAyBKbnBKajAABUAACAAADeBKwhBKnDBKgFAAAMBKmjBKjBAAAuBKlXAAAyAABMAACABKpXAAAyBKvnBKuBBKtFAABoAAAmAAAKAADeAAFMBLHRBLGXBK9FBK2BAABMBK4DAAA0BK8hBK7jAADCAACAAACGBLFDBLABAAAGBLEhBLDjAADCAACAAACCAACKAAEEBLZhBLSFBLRXBLMDAAA0BLQBBLPjAAFoAACAAAAKAAEEBLYDBLXBBLWjAAAuAACAAAHcAACKAAFMAABKAABsBMuLBL5VBL4JBLpNBLiTAABaBLkXAAAeBLonBLnjAABUAACAAADeBLrTAABaBL3XBLyFBLxjBLwnAAH8AAEKAACABL2jBL1nAAH8AAEKAACAAAAiAABABMtTBMmnBMljBMORBL_hAAAsBMFFBMCBAAG8BMEDAADGAACGBMJNBMIJAABUAABABMNDBMMBAAAKAAHsAAGSBMaDBMRFAADGBMVNBMUJAABUAABABMZBBMYhAAAuAACUAAHqBMkBBMfFBMehAABoAACUBMjNBMiJAABUAABAAAGSAABqAACABMsXBMrJBMqNAAAoAAEKAABAAAAcAABsAABYBO5VBN2LBN1TBM0JAABaBNONBNNjBNIDBM5FAAFOBNBhBM8RAAAsBM-XAAAeBNABAAAuAABMBNHRBNEBAAAKBNGXAAAeAAFuAACcBNKnAAFQBNMXAAAeAABOAACABN0HBNzXBNgFBNfjBNYBBNVRAABMBNXhAABuAACcBNaDAAAmBNehBNdRAAAsAAEOAACGAACABNynBNrhBNkRAAE2BNqBBNpDBNojAAAuAACAAAAMAAH2BNxBBNwRBNvDAAAKAAAMAACcAAC-AAGeAAGcAABAAAAgBO4HBO3JBO2TBOPNBN8XAAAoBOCFBOBnBOAjAABUAACAAABOBOODBOJhBOIjBOHnAABUAABOAACABONBBOMRAAAKAACcAAFuAAA6BO1XBOkFBObRBOUBAABMBOWDAAAmBOahBOZjAAAsAACAAACGBOjhBOeDAAAmBOiBBOhjAABuAACAAAEOAACcBO0DBOtRBOoBAAAKBOshBOrjAAAsAACAAACCBOzhBOyBBOxjAAAuAACAAAH6AACcAACKAAD6AAAgAABKAABYAABGB6ElBsFbBa2dBUlZBRKPBPBVAABGBQFLBPEHAABYBPGJAABKBPITAAAgBPwNBPLXAAD6BPdFBPODAACKBPWRBPRhAACcBPTBAAH6BPVjAACAAAAuBPcBBPZhAACCBPbjAACAAAAsAAAKBPnRBPghAACcBPmDBPjBAAEOBPljAACAAABuAAAmBPvBBPuDBPrhAACGBPtjAACAAAAsAAAmAABMBQEXBP_FBP0DAAA6BP6hBP3BAAFuBP5RAACcAAAKBP8jAACABP-nAABOAABUBQBnAABOBQDjAACAAABUAAAoBQHTAAAgBRJJBQwNBQLHAABABQNXAAGcBQhFBQQnAAGeBQYhBQTBAAC-BQVRAACcBQXDAAAMAAAKBQgRBQbBAAH2BQdDAAAMBQfjAACAAAAuAAE2BQjjAACABQrBBQqDBQnhAACGBQpRAAEOAAAsAAAmBQvRBQuhAACcAABuAABMBQyjAACABQ4DBQ3nBQ2XAABOAAAeAAFQBRIFBRBhBQ8RAACcBRABBQ_XAAFuAAAeAAAKBRHRBRGXBRFBAABMAAAuAAAeAAAsAAFOAABaBSeHBRNLAABYBSDVBRQTAABsBRYnBRTXAAAcBRVJAABABRXNAAEKAAAoBRajAACABRyRBRnDBReBAABqBRkFBRhNAAGSBRjJAABAAABUBRmhAACUAABoBRxFBRuNBRrBAAHqBRthAACUAAAuBRwJAABAAABUAADGBSChBR9FBR6NBR3DAAGSBR5BAAHsAAAKBR8JAABAAABUBSBBBSADAACGAADGAAG8AAAsBSFJAABABSVNBSUTBSJXAAAiBSPFBSMjAACABSOnAAEKAAH8BSRjAACABSTnAAEKAAH8AABaBSdTBScXBSZnAADeBSbjAACAAABUAAAeAABaBTsTBShVAABsBTrLBSkJAABKBTONBS5RBSohAAFMBSwFBSrDAACKBStBAAHcBSvjAACAAAAuBSyXAAEEBS4DBS1BAAAKBS3jAACAAAFoAAA0BS7XAAEEBTFFBS-DAACKBTEBBTBhAACCBTDjAACAAADCAAAGBTNBBTMDBTJhAACGBTLjAACAAADCAAA0AABMBTkRBTRhAAFMBTbDBTaXBTVnAADeBTXBAAAKBTZFAAAmAABoAAAyBTjFBTejAACABTiBBThXAABMAAAyAAAuAAAMBTqXBTnnAADeBTpjAACAAABUAAAyAAA2BUkJBTvLAABKBUbNBTynAAGeBUIFBT1DAAAMBT_BBT4hAAC-BT8RBT7VAAHwAAA2BT-jAACAAAAsBUHRBUCjAACABUGVBUFhAACUAAAuAAA2AAAKBUKjAACABUUBBUTDBUQRBUPVAABqAAA2BUShAACGAAAsAADGBUaRBUZhBUYVAACUAAA2AABoAAG8BUjVBUiXBUfnAAAcBUhjAACAAABeAAAyAAA2AABWBXznBVYVBUpXAAAcBUrTAABsBUzJBUuNAAGeBUyPBUxHAADMAADKAADIBVHFBVGNBU_RBU4hAACUBU6DAAE4BU-HBU9PAAHkAADIAACaBVBDAAE4BVFHBVEPAAHkAADIAACaAAAoBVXHBVSRBVLhAACUBVRDBVQNBVPPAAHkAADIAAAoAAAmBVWNBVVPAAHkAADIAAAoAACaBWOLBVbJAABKBVdNAAAaBWNHBVkPBVhTAAHaBVjXAAEaAAAoBWMXBV5FBVoDAAE4BVqTAADeBVyBBVtRAABMBVvhAABoBVxjAACAAAAsBV4RBV1hAAE2BV3jAACAAAAuAAAKBV7TAADeBWLDBWEBBV_hAACGBWBRAAE6BWDjAACAAAAsBWKRBWHhAAE2BWJjAACAAAC2AAEMAAAMAADIAADKBXENBWRJAAGeBXDTBWUXAADeBWsRBWXhAAFMBWhDBWaFAAE4BWgHBWdjAACABWfBAAAKAAF0AAE0BWrHBWkjAACABWqBBWpFBWoPAAAIAADIAAFKAAAuAAE0BW4FBWvDAAE4BW3HBWyjAACABW2BBW1hAABoAADAAAECAAE0BXCBBXBHBW8jAACABXADBW_hAACGAADAAAFKAAE0AABMAABaBXyXBXHTAADeBXdFBXKDAAE4BXURBXTHBXOhAAE2BXQjAACABXSBAABMAAAuAADKBXcBBXbHBXYjAACABXahAABoAAAsAADKAAAKBXxDBXoBBXhhAACGBXnHBXkRAAE6BXmjAACAAAAsAADKBXwRBXvHBXshAAE2BXujAACAAAF-AADKAAEQAAFOAAAeBX1jAACABYjTBYIJBX5LAABKBX7VAABsBYDNBX-XAAAoBYCPBYBHAABWAAE0AADIBYHPBYGHAABWAADKAACiBYiNBYLVAABsBYbLBYUFBYPXAAEEBYTPBYSHAAHaAADQAADIBYaHBYXPAAHaBYZXAAEEAADIAADQBYhXBYgPBYfHAAAyAADQAAEIAAH8AABUBZ7JBZ6PBZPDBYoLAABKBY-VBYrHAADMBY1RBYuBAABqBYyFBYxNAAAMAADKBY0hAACUAABoBY9hBY4BAACGBY8FBY7NAAAMAADKAAG8AAAsBZONBZNHBZCFAAAMBZIBBZFRAAAGBZHhAACGAAAsBZMRBZLhAACOAABoAAG8AAHKAAFQBZ5FBZoRBZdHBZUhAACOBZcBBZXNAAAIBZZLAABKBZbVAADMAAFQAAAuBZfLAABKBZnVBZkBBZjNAAHwAADKBZmhAACUAAAuAAHKBZ4hBZrLAABKBZzHBZwNBZvBAAC-AAAKBZyVAADMAAFQBZ3NBZ2BAAC-AAAKAADKAAAsAADGAAHGBa1NBa0PBazHBacFBaNLBaCDAACKBaIRBaFBAAAIBaHhAACMAAAuBaMhBaLBAACCAAAKAAAsBabVBaQDAACSBaWRBaTBAAAIBaVhAACUAAAuBaahBaZBAACIAAAKAAAsAABaBaeXAAAyBayDBaphBaiBAACGBaoRBalLAACMBanVAACUAABaAABMBaxBBawRBatLAACEBavVAABqAABaAAAsAABoAAAmAADQAAHGAABUBmGLBfxVBeWZBb3PBa8HAAA2Ba-JAADOBboNBbBjAAIABbDXAAAeBbXhBbOFBbHBAACCBbJDAACoBbLRAACUBbNTAAAgAAAKBbQRAACUBbWBBbTDAACsBbVTAAAgAAAmAABMBbZTAAAgBbhFBbgRBbdBAAEQBbfDAACoAAAuAAAsBbnBBbmDBblRAAEOAAAsAAAmAABuBbqjAAIABbsTAAAgBbyRBbxXBbwnAAAcAABUAAAoBb2XBb1nAAAcAABUAAAoBcvHBb6TAAEYBb8jAAGaBciNBcPDBcAFAAGSBcIRBcDBAAFIBcFhAACUBcHXAAAeAABuBcOhBcLBAAGGBcNXAAAeAABMAAAsBcZRBcShAACUBcUXAAAeBcYFBcXBAAEQAAAuAAAmBcbXAAAeBchBBcgFBcfhAACCAAAsAAAmAAAKBckJAABABcqRBcpXBconAAAcAABUAAAoBcuXBctnAAAcAABUAAAoBd9NBdYJBczjAADmBc1XAAAeBdHhBc4RAACUBdABBc7DAAC8Bc9FAACCBc_TAABaAAAmBdGFBdDDAAAMBdFTAABaAAAKAABMBdJTAABaBdRFBdQRBdNBAAEQBdPDAAAMAAAuAAAsBdXBBdWDBdVRAAECAAAsAAAmAABuBd8TBdbjAAFWBddXAAAeBdthBdmFBdhBAACCBdjRAACUBdlDAAFOAAAGBdsDBdpRAACUBdrBAAGWAABMAAA0Bd1FBd0RBdxBAAEQBdzDAAFOAAAuAADCBd7BBd6DBd5RAAAKAADCAAA0AAFoAABWBeNJBeATAABaBeCjAADmBeIhBeHXBeGnAAAcAABeAAAyBeMnBeLXAAAcAAAyAABeBeVTBeQjAAFWBeUXBeTnAAAcAABUAAAyAABWBfWNBeZnAAAaBebXAAAeBfVPBeeHAAA2BfEJBezFBeiTAABaBeqhBelBAACCBenDAAAMBepRAACUAAAKBeyRBetDAAAMBevBAAEQBexjAADmAAAuAAE2Be1TAABaBe9RBe4hAACUBe8BBe7DAAECAAAmAABoBfDBBfCDBfBhAAC8AAE2AAAmAABMBfUTBfJFBfIjAAFWAADQBfTDBfOhBfNjAAFWAADQBfSBBfRRAAAKAAE2AABoAADSAACaAABOBfkJBfjHBfaPAAA2BfcTAABaBfejAADmBfinBfhXAAAcAADIAAGoAADKBfwHBfnPAAA2BfvTBfuXBfrjAAFWBftnAAAcAABUAADIAAFEAADKBjfZBjeXBihNBgkPBf3HAAAyBf5JAAGcBgNFBf8DAAA6BgEhBf_BAACCBgBRAAGQBgDTAAAgAAAKBgGjAAGYBgMBBgJRAABMBgLTAAAgAAAsAAAuBgZRBgQhAAGQBgSnAAAaBgYBBgVDAAEOBgXTAAAgAAAkAABoBgbnAAAaBgjBBgihBgfDAAGEBghTAAAgAAAkAACwAADcBhOJBgnTAAAoBgpjAADmBg9RBg0DBgtBAAFSBgvFAAAMBgxhAAGQBgznAAAaAABoBg2nAAAaBg8FBg5BAABMBg7hAAGQAAAuAAAkBg_nAAAaBhHFBhGhBhDDAAAMBhFBAACCAAAKAAAsBhNBBhMDBhLhAAC8AAAsAAAkAADcBh6HBhlFBhSDAAGSBhahBhVBAACCBhXRAAGQBhZTAAAiAAAKBhcTAAAiBhiRBhfBAABMBhhjAAGaAAAuBhkjAAGaAAAsBhnnAAAaBhxRBhqhAAGQBhwBBhtDAAGgBhvTAAAiAAAkAABoBh5BBh4hBh1DAAGGBh3TAAAiAAAkAACwAADcBh8nAAAaBiQFBiHRBiABAABMBiChAAGQBiGDBiFTAAAmAABWAADyBiPhBiKBAACCBiODBiNTAAAmAABWAAAGAACwBigDBiZRBiUhAAGQBiYBBiXTAAAKAABWAABoBifBBiehBidjAAAuAADoAACwAADcAAA8BjTJBjQPBilHAABABi7RBiohAAGiBiqTAAAgBiyDBitFAAA6BivBAAEOBixnAAGKAABoBi0nAAGKBi6FBi3BAABMBi5jAADmAAAuAAAkBi9nAAGKBjHFBjGhBjBBAAGMBjDDAAA6BjFTAAAgAAAKAACwBjPBBjOhBjLDAAC8BjNTAAAgAAAkAACwAADcBjSHAABAAAB-BjdTBjWPAAAgBjcHBjZnAAEcBjbjAAGaAABUAAB-AAAUAAAWBmFPBkuHBktXBjkNAAAyBkKJBjnTAABWBj5RBjqhAACMBjsnAAEaBj0FBjvBAABMBjxDAAA0BjzjAADmAAAuBj4DBj3BAAAGAABoAAAkBj7nAAEaBkDFBkChBj_BAAGOBkBDAAA0AAAKAACwBkJBBkIDBkHhAAC8AACwAAAkAADcBkMnAAEaBkcFBkbTBkUhBkRBAAGOBkTjAAG0AABUBkWDAAAmBkaBBkZRAABMAACwAABwAAAUBkmRBklDBkkTBkhhAACMBkjBAAAKAABoAAAUAAAMBksBBkrTBkqjAAG0AABUAAAUAADcAAAWBmENBlbJBkynAAAaBlaXBlHFBk-RBk3BAABMBk5hAAGQBk7DAAAMBk9jAADmAAAuBlADAAAMBlGhBlDBAACCBlFTAAAoAAAKAACwBlRRBlKhAAGQBlQBBlNDAAFSBlPTAAAoAAAkAABoBlZBBlYhBlVDAAC8BlXTAAAoAAAkAACwAADcAAAWBldnAAAaBmDXBlyFBlpRBliBAABMBlkhAAGQBloDBlnTAAAmAACWAADiBlxhBlsBAACCBlwDBlvTAAAmAACWAADgAACwBmCDBl7RBl2hAAGQBl6BBl5TAAAKAACWAABoBmBBBmAhBl_jAAAuAADQAACwAADcAADSAAAWAADKAABGBrmVBpBZBm-PBm1JBm0NBmNHAABABmPjAAIABmRXAAGcBmjhBmaBBmVDAACsBmXFAAC4BmZTAAAgAAAmBmcRAACUBmiFBmfDAAAMBmhTAAAgAAAKAABMBmlTAAAgBmtFBmsRBmpBAAH2BmrDAAAMAAAuAAAsBmzBBmyDBmxRAAEOAAAsAAAmAABuAAA4Bm3TAAAgBm9XBm6nAAAcBm8jAAIAAADkAAB0Bn0HBnBJAABABnzNBnOTBnFnAAHiBnJDBnIjAAFWAADkBnNFBnMjAAFWAADkAAAABnyXBnRnAAAcBnjFBnaRBnVDAAGSBnXhAACUBnZBAABMAADwBncDAAGSBnihBnhBBngjAAGIAADkAAAKAAHOBnxDBnqRBnnhAACUBnpBAAGgAABoBnwBBnvhBnujAAAuAADkAAHOAAEqAAAAAAB0AAA4BpAXBn3nAAAcBoTTBoARBn7jAAFWBn_JBn-NAAAoAAA4AADkBoIFBoDjAAFWBoHJBoGNAAAoAAA4AADkBoSBBoNJBoMNAAAoAAA4BoRDBoQhAAGWAADuAAAAAAAwBopRBoojBohDBoYFAAFmBoahAACUBogBBofJBoeNAAFSAAA4AABWAABoBonFBokhAACUBomBAABMAAGuAAGqAAGmBo_JBo2FBo1NBouDAAAMBo0hBozBBoyjAAC2AAGmAAAKAADuAAA4Bo-BBo9jBo8DBo7hAAAuAADuAAGqAAGmAAAwAABWAADEBrlHBqMPBptJBpsNBpHjAADqBpJTAABWBpdDBpURBpNBAAAGBpPXAAAyBpRhAACUBpTFAAAMAABuBpWXAAAyBpchBpZBAAC6BpbFAAAMAABMAAAsBpfnAAHkBprFBpmRBpjBAAAIBplhAACUAAAuBpqhBppBAACIAAAKAAAsAADGAAA4BqLNBpwnAAHkBqCFBpzXAAAyBqBTBp6hBp3BAACIBp5jAAFWAADkBp8DAAAOBqABBp_RAAAIAAE2AADwAAB0BqKDBqHTBqGjAAFWAADkBqJXAAAyAAB0AAAAAAA4BrkXBq_TBqmRBqRhAACUBqbDBqUFAAAmBqaNBqXBAAAKBqZnAAAcAABoAAA4BqdnAAAcBqhJBqgNAAAoAAA4BqlFBqkBAABMAADwAAAABqyFBqpDAAAmBqrnAAAcBqvJBquNAAAoAAA4BqxjAAFWAADkBq0nAAAcBq4JBq3NAAAoAAA4Bq-DBq9BBq8jAAFWAADkAAEMAAAABrBnAAAcBrjJBrijBrTFBrGDAAFmBrMRBrJhAACUBrLBAABMAAGwBrSBBrRNBrQhAAC2AACYAAA4AAAKBrhDBrcRBrXhAACUBrbBBraNAAFSAAA4AABoBrgBBrfhAAAuAACYAAEMAAFaAAGoAAHWAADIAABYBsEXBsDNBr0JBrvPBrsHAAAyBruZAAGcAABYBrzZBryHAABAAAA2AABGBr8PBr7TBr4HAAAyBr6ZAAAgAABYAABaBsCHBsBZBsATAAAiAABaAABGAAA2AAA4AAAWB07TBw4JBtDLBsKjAADmBtCnBsNXAACuBshhBsQRAAHMBscDBsTBAAC8BsbFBsWNAAAMBsYdAABIBsaVAABaAAAWAABMBsgBBsfFAABoAACQAAEwBstFBskVAABaBssdBsnDAABIBsrRBsqBAAEqAAAuAAEuAAAWBtBBBswVAABaBtAdBs5ZBs0HAABYBs4DBs3RAAAKAAEuAACQBs_PBs8HAABWBs-NAAAaAADKAADIAAAWAAEsAAB2BvtNBtGXAAAoBuYPBtJHAABWBttVBtMjAAFWBtcDBtVhBtQRAACUBtSBAAGWBtUFAAAMAABMBtXFAAAMBtbBBtaRAAAKAAEuAAEsBtkRBtfhAACUBtjFBtiBAAEyAAAuAACQBtsBBtrnBtqFBtphAABoAAEuAACQAAB2AAEwBuXdBtyjBtxZAAFUAAE0BuGDBt9RBt2BAAAKBt4FAAAMBt8hBt7ZAACcAAE0AAEsBuFhBuEnBuBBAABwBuDFAAAMAABMAAB2AAEuBuWFBuPRBuKBAAEyBuOhBuNZAACcAAE0AAAuBuVhBuUBBuTnAABoAAB2AAEwAAEuAACQAAAWBvEdBvDZBuijBudnAABUBufHAAFgBuhVAAFWAAA2BvCnBuxhBumRAABSBusDBupBAABwBurFAAAMAABMBuwBBuvFAABoAACQAAEwBu5FBu0DAAAMBu4BBu3RAAEyAAEuAAAuBvBBBu8HAAEKBvADBu_RAAAKAAEuAACQAAEsAAB2AADIBvsVBvXRBvIjAAFWBvQDBvLBAAAKBvNhAACUBvPFAAAMAAEsBvWFBvThAACUBvVBAAEyAAAuAACQBvhDBvajAAFWBvghBvdBAAGWBvfFAAAMAABMAAEuBvrBBvkjAAFWBvqnBvpFBvohAABoAAEuAACQAAB2AAEwAAAWBwfVBwedBvxjAAFWBwdnBv0XAAAcBwKZBv7DBv4HAACWBv6PAABGAAAyBwDRBv-hAACUBwCBBwBFAAF8AACQAAAuBwJBBwGHAACWBwIPAABGAAAyAAEwBwYRBwNhAACUBwTFBwQDAAAkBwSBAAF8AAAuBwXBBwWDAAAKAACQAAEsBwcPBwbHAABWAADKAADIAAB2AAA4Bw3dBwsPBwpZBwkjAAFUBwonBwnXAABOAAAeAAB2BwrHAABWAADKBw2ZBw1HBw0XBwxnAACgBwzjAAFgAAB2AAAeAAA2AACiAAA4B06NBx3VBx0nBw9LAAAaBxzdBxAXAAAcBxGPBxDZAABGBxFHAAHkAABABxeFBxTRBxKhAACUBxMBAAF8BxODAAAkBxSZBxRjAAFWAAAuAADIBxVDAAAkBxdBBxcZBxZhAABoBxbjAAFWAAEuAADIAAEwBxqRBxhhAACUBxpDBxoZBxlBAAAKBxnjAAFWAAEsAADIAACQBxyBBxxDBxuhAAGWBxwjAAFWAAEuAACQAABMAABKBx2jAAFWAAB2BzzLBx6nAAAaBy0dByzjByYFByDPByAHAAG0ByCZAAFUAABAByFDAAFcByLRByIBAAGAByKhAAAsAAByByTBByOhAACCBySZByRHAABYAAD4AACYByXZByWHAABYAAAGAAEOByePBybHAAG0BydZAAFUAABAByyDBylRByihAAAsBykBAAAKAABoBytBByohAAAuBysZByrHAABYAAD4AACYByxZBywHAABYAAEGAAEMAACQAAB2BzaFBzZXBzIRBy5BAABMBzBHBy8PAAAyBy-DAAAmBzAhAAGQAAByBzHjBzEDAAAmBzGhAAAsAAByAAB2BzYhBzRHBzMPAAAyBzOBAACCBzQDAAAmAABqBzXjBzUBAABuBzWDAAAmAABqAAB2AACwAAAWBzyDBzjRBziXBzfhAAGQBzhBAAAKAABoAAAWBzxBBzwhBzrPBzoHAAHEBzqjAAAuAAB2BzvXBzujAAAuAAB2AAAWAACwAADcAACQB05dB0yZB0pjBz4PAAFUB0QDBz9FBz8HAAFYAAA2B0HRB0AhAAAsB0CBAAAKB0GHB0FnAAEKAABoAAA2B0PBB0KhAAAuB0OnB0NHAAEKAAA2AAD8AAEAB0oFB0fBB0WhB0VXAABuAAH4B0aRB0ZXAABMAAH4B0enB0dHAAEKAAA2AAD8B0nRB0ihAAAsB0mHB0lnAAEKAAByAAA2AAECAACQB0xnB0wXB0tPAABOB0vHAAEKAAA2AAH4AAB2B04XB03HB02PAAAyAADOAABAAAH4AABKAAC0B6DXB1ynB0_VAAAcB1fLB1CNAAAaB1eJB1ddB1KHB1HPAAEaB1JZAABYAAAgB1YFB1NjAADkB1XPB1UhB1RBAABoB1TZAABOAADKB1WZAABOAADKAAHYB1cPB1bZAABOAADKAAHYAABsAAC0B1xNB1wJB1pPB1kHAAAyB1odB1nZAABOAAEYAABsB1vdB1uZB1tHAAEKAAA2AAAgAABsAABaAAHgB5SNB3lFB2mLB2PhB2OjB15JAADmB17VAAAeB2FPB1-BAACCB2EdB2BZAAD6B2DHAAAyAABAAABsB2NHB2IBAACCB2MZB2LdAABYAABsAAAgAABWAAB2B2lRB2SVAAAeB2aPB2VBAABMB2ZDB2YjAAFcAAB2AAByB2kjB2dJAADmB2jdB2iHB2hZAABYAAAgAABWAABsAAB2AAHAB3WJB29PB2qHAAAyB20RB2zjB2uhAAFqB2wDAAAMB2yBAABMAAByAAB2B28hB27jB24DAAAMB26BAAC2AAAKAAB2AAHAB3VjB3ORB3BBAABMB3HVB3EDAAAMB3GhAACUAAByB3NdB3MHB3LZAAFgAAAgAAA2AABsB3UhB3RDAAAMB3TBAAC2AAAKAAHAAAB2B3kdB3fZB3eVB3bHAAEgB3dPAABGAABWAABaB3jPB3iHAAAyAABAAAAgAABKB4vdB4ujB4RPB3qHAAAyB3-ZB31hB3uRAACcB3wLAAD6B30BB3zDAAAuAACQAAG-B39BB34LAAD6B36JAAFsB38VAABGAABaAABoB4QJB4HRB4ChAAFqB4GBB4FDAAFSAACQAABoB4PBB4KLAADmB4ODB4NhAAAuAAHAAACQAAG-AABAB4tZB4mJB4VLAADmB4dRB4YhAAFqB4cBB4bDAAFSAACQAABoB4lBB4gHAAFgB4kDB4jhAAAuAAHAAACQAAG-B4sHB4pLAABYB4rVAAEgAABaAABWAAAgAAB2B5RDB5KRB41LB40VAAAeAABsB5JJB5APB45HAAAyB4_VB48hAACUB4-BAAFSAABoAABsB5IjB5HVB5EhAACUB5GBAAFSAABoAABsAAB2AABKB5QBB5PhB5OjAAAuAAB2AAGsAAF4AACQB6CJB53PB5wVB5vjB5YHAADqB5gFB5bLAADmB5fdB5eZAABGAADKAAA4B5uDB5pRB5kLAADmB5oZB5ndAABGAAA4AADKB5tBB5shAAAuAAHAAAG-AACQAAB2B52LB51dB50jAADmAAB2AABsAAHgB6BHB6AZB5_jB58dAAFgB5-LAADmAAA4AAB2AAAgAAHYAAC0AAAqCRoVCFNLB-WJB6JTAABaB8_bB6MdAABKB7kZB6zXB6QNAAAeB6SHAABAB6UPAADOB6yjB6lRB6YhAADAB6gFB6bDAAFKB6dBAABMB6fnAAH8AABmB6kBB6jDAAECAAAOAACyB6xhB6sFB6pBAAF0B6rDAAFKAAAKB6wBB6vDAAAuAAAOAAAIAAD2AAFyB7NRB62PAADOB7MjB65hAADAB7DDB68BAAECB7CFB6_NAAAMB7BHAABAAAAyAACyB7LFB7KBB7HNAAEQB7JHAABAAAAyAAHuAAAmAACeB7jhB7cFB7bjB7WNB7TBAAC2B7VDAAAMAAAKB7YHAABAB7aPAADOAAAyAACeB7iBB7hjB7gDAAAuAAAmAACeAABMAAHyB8UPB7rXB7oNAAAeB7qHAAA2AADKB7_RB7uHAAA2B7-NB79jB7yhAADAB74FB71DAAAMB73BAAEQAAHuB78BB77DAAECAAAmAACyAACeAADKB8ThB8MFB8LjB8INB8FBAAC2B8HDAAAMAAAKB8KHAAA2AADKAACeB8SDB8RBB8QjAAAuAACeAABMAAAmAAHyB8-jB89XB8YNAAAeB8shB8lFB8cBAAF0B8enAAH8B8kHB8hDAAFKB8jRAADAAAAKAADKB8rDB8oRAADAB8qBAAAuAAEMAAG4B80FB8zRB8wDAAFKB8yBAABMAAHCAACcB88BB87HB86DB85RAAECAACcAAG4AADKAACyAADIAAFUB-VXB9GnB9DdAAE8B9FjAAH8AACAB9yPB9hFB9KNAAAeB9MHAAA2B9YRB9PBAABMB9XjB9WZB9TDAAFKB9VhAADAAAByAADKAAB2B9ghB9fjB9cBAAF0B9eDAAFKAAAKAAB2AAHAB9rBB9qDB9lRAAECB9phB9ojAAAuAAB2AAHAAACQB9xhB9wRB9vjAADAAAB2AAG-AABoB-UjB-FRB9-DB93NAAAeB95BAAECB97FAAFKB99hAADAAABoB-EFB-BBAABMB-DhAADAAAByAACQB-ThB-OFB-JNAAAeB-LBAAF0B-NDAAFKAAAKB-SDB-RBAAAuAAG-AACQAAHAAAB2AAAqCCKNB-ZXAAAeCArTB_UHB-dPAAA2B_TZB-gbAAEYB-6RB-nnB-kdAABYB-mjAAFQAACAB-xFB-qBAAEQB-wjB-tDAAFOB-vhAAAsAAByAAB2B-5DB-0BAAAKB-4hB-3jAAAsAAB2AABoAACQB_ShB_JFB_CnB-_dAABYB_BjAAFQAACAB_IjB_FBAAF-B_HDAAFOAAEwAAB2B_RDB_MdAABYB_QjB_PBAAAuAABMAACAAACQAAHyAADICAWjB_zRB_mFB_ZBAAEQB_bnAAFQB_dDAAFOB_fhAAAsB_lZB_kbB_jPAAAgAAHeAAByAADUB_ohAAAsB_sDB_rBAAAKAACyB_yZB_xPB_wbAAAgAACQAAA0AADSCAFFB_2DAAFOCAEhB_5BAAF-CADbCACPB_9ZAAAgB__dAABsCABnAAFQAAFwAAAGAAEwAAHyCAVBCAQZCAPhCAKDAAAuCAOPCANbAAAgAACQAAA0AAHyCAUDCAThAAAuAAHyAADSAABMCAqZCApPCAabAAAgCAeFCAddAABGAACACAihCAhdAABGAACACAoBCAnRCAmDAAAKAACQAAEuAACyAAF2AADWCCFZCCEbCBbRCBEHCAxdAABYCA7FCA0BAAEQCA2DAAGSCA6hCA5jAAH-AACeAAHuCA_hCA-jAAH-AACeCBDBCBCDAAFIAAAmAACyCBaPCBRFCBIdAABGCBKBAAEQCBMDAACoCBQhCBPjAACmAACeAAHuCBVhCBUjAACmAACeCBZBCBYDAAEOAAAmAACyAABWCCDhCBwFCBjDCBgHAAGSCBiPAACoAABWCBpHCBoBCBnjAAGIAACeAAAKCBvPCBuBCBtjAACqAACeAAAKAABWCB6HCB5BCB0dAABYCB4DCB3jAAAuAACeAAAmAABMCCCPCCBBCCADCB_jAAAuAACeAAAmAABMAABWAAHyAAAqCCJPCCIHAAA2AACaAADICD4HCD3bCC0TCCPdAABsCCRZAAEYCCTPAAA2CCzXCCmhCCljCCeFCCZBAABuCCbDAAAmCCdRAAAsAAEmCCgRAAAsCCkBCCjDAAAuAAAMAAEMAADsCCuBCCtRCCqFAABMCCsDAAAKAAAMAACcCCyDCCxFAAAmAACyAAD0AADICD2jCDZhCC-RCC5dAABkCC7ZAAH-CC9PAAA2AAFECDUFCDTXCDGdCDDDAABiCDFBAABcAAAKCDMBCDJZAAHUCDLPAAA2AAFECDSDCDPPAAA2CDRZAAFGAAFEAAAKAAAoCDYDCDXBAAAuAAEyAAAMCD1RCDuDCDjdCDeBAABqCDiFCDhXAABiAAAoAACyCDlPAAA2CDtZCDoBAAFICDsFCDrXAAFGAAAoAACyAAFECD0BCDzFCDyXAABMAAAoAAAMAAD0AAHSAADsAAC0CFMZCElPCEkbCD9TAAAgCEjXCEQRCEBdAABGCEPjCEEhAACmCEKBCEHDAAEOCEJFAABMAAAMCEODCENFAAA6AACyAAD0AADsCEihCEbFCEUdAABGCEajCEXBAABQCEZDAAA6AAAKAADsCEhjCEgBCEfDAAAuAAAMAAEyAADsAAHSAAAoAAC0CFLTCFKjCE5RCEqhAAAsCEyDCEvFCEuXAAAmAAAyCExBAAAKAACyCE4BCE3FCE2XAABMAAAyAAAMAAD0CFJhCFCDCE_FCE-XAAAmAAAyCFBBAAAuAAAICFIBCFHFCFGXAABuAAAyAAAMAAAGAAD2AADsAABWAADKCNDJCNCNCIFHCGCTCFTPAABWCFVXAAAoCGBZCFYbAABACFenCFbdAACWCFdjAABUAACACFyFCFpRCFiBAAEyCFojCFlDAAAMCFnhAAAsAAByAAB2CFxhCFwjCFtBAAC2CFvDAAAMAAEwAAB2AAE2CGADCF7hCF6jCF3BAAAuCF5RAAAsAABMAAB2CF_BCF-RAAAKAAE2AABoAACQAADICHUbCGFZAABACGrPCGIXAAAyCGaRCGLdAADMCGZjCGOhAADCCGUFCGRDAAAMCGTBAAAIAAHuCGYBCGXDAAAGAAAmAACyAACeCGqhCGjDCGeFAAAMCGiBCGhjAAAuAACeAABMCGpFCGojCGnBAAC2AAAKAACeAAAmAAHyCHTjCGunAABUCHChCG5FCG4XCGzBAAC2CG1DAAAMCG3RAAFqAAAKAADICHBDCHAXCG9RAAFqCG_BAAAuAAEMAADIAAG4CHSRCHLFCHGDAAAMCHKBCHJXAABMAADIAAHCCHRBCHQDCHPXAAFSAADIAAG4AABoAACYAAG6CIEXCHbnCHYdAAE8CHajAABUAACACHdPAAAyCIDZCHyFCHpRCHiBAABMCHojCHlDAAAMCHnhAAFqAAByAAB2CHxhCHwjCHtBAAC2CHvDAAAMAAAKAAB2AAHACH8BCH7DCH2RAAFSCH6hCH5jAAAuAAB2AAHAAACQCIChCIBRCIAjAAFqAAB2AAG-AABoAAAgAAAqCKRXCJKdCIJnAAE8CIzFCIMTAAAoCIyZCIhbCIQPAABGCISDAAAMCIaBCIVRAABMCIZhCIYjAABcAAG0AACMCIghCIfRCIejAABkAAG0AAAKAAHECIxjCIqhCIlBAAC2CInDAAAMCIpRAAFqAAAKCIwRCItBAABMCIvDAAAMAAByAAHAAAB2AAG2CI1TAAAoCI5PCI4ZAABGAAG2CJJjCJChCJBDCI-RAAFqCJABAAAuAAF6AAGyCJIBCJHDCJGRAAFSAACMAAGyAABoAAG0CJMTAAAoCJwPCJRbCJQZAAGcAABYCJvjCJihCJbFCJWBAAC2CJYDAAAMCJaRAAFqAAAKCJdRAAFqCJhBCJgDAAAuAACQAAF4CJuRCJpDCJmFAAAMCJoBAAFSAACyCJtBCJsFAABMAACQAACGAAFMAACACKQjCKDDCJ8RCJ1BAAFSCJ7ZCJ4FAAAMCJ6hAAFqAACyAABYCKChCJ_BAAAuCKBFAAAMAAAwAACMCKPFCKKhCKHBAAC2CKJRAAFqAAAKCKOBCKNRAABMAACMAAHEAAGqAAG0CL3PCK-bCK9ZCKWTAAAgCKsRCKjFCKaBAAH2CKijCKddAABGCKfDAAAMCKhhAACmAAHuAACeCKrjCKmhAACmCKqBCKpDAAEOAAAmAACyAACeCK8hCK1FCKwDAAAMCK0BCKzjAAC2AACeAAAKCK7BCK6DCK5jAAAuAACeAAAmAABMAAHyAAG2CL2TCLhjCLCnAABUCLUhCLNDCLGBAAAuCLMZCLJFAAAMCLLRAAAsAABMAAG2CLTFCLQBAAC2CLSRAAAsAAEwAACQCLcBCLbRCLYDAAAKCLaFAAEyAACQAAE2CLgDCLfFAAAMAABoAAByCL1ZCLohCLnnCLmdAABGAACAAAB2CL0RCLvFCLsDAAAMCLuBAAEyAAAuCLzBCLyDAAAKAACQAACyAAEuAAGaAAAqCMpTCMURCMTdCMSnCL9hAABSCMJFCMABAAEyCMCDAAAMCMIZCMFbAABsCMHjAABUAAAuAADICMLbAABsCMRBCMQZCMPDAAAKAACQAADIAACyAAEaAADECMohCMndCMmnCMfFCMaDAAAMCMcbAABsCMeBAABoAAEwCMlBCMibAABsCMkDAABwAACQAABMAAEaAADEAACMCNBZCNAjCMvFCMunAABUAAEaCM_DCM6hCMzBAAAuCM5RCM4dCM3nAABUAAEaAADEAABMCM-RCM9nAABUAAEaAACMAAAmAACeAADIAAAECRnNCOCdCN9XCN8bCNPZCNKPAABGCNMHAAEgCNOTAABsAABWCN7HCNSnAAE8CNmFCNVDAABiCNljCNehCNZBAABcCNbRAABkCNdTAABsAAAKCNkBCNhRAABMCNjPAAAyAACYAAC8AADmCN6jCNxhCNwDCNrRAABkCNtBAAAuCNvPAAAyAAEMAAACCN5BCN4DCN1RAABqCN3PAAAyAACYAAACAABoAADmAAG2AAEiCOBTCOAbAABsAAEiAAB8CQUTCQTbCPqHCO_DCOaPCOJFAAAOCOZjCOShCONRAAAsCOPBAAAuCORXAAAyAABMCOYBCOVRAAAKCOXXAAAyAAHyAACyAADmCOuZCOdFAAGSCOtjCOmhCOhRAAAsCOjBAAAuCOlXAAAiAABMCOsBCOpRAAAKCOrXAAAiAAHyAACyAADmCO-XCO9jCOyFAAAmCO4hCO1RAAAsCO3BAAAuAAEMCO8BCO7RAAAKAACcAACyAADmAADICPpFCPaBCPZjCPKhCPFPAAH0CPHXAABuCPJZAAGIAADICPSRCPNPAAAICPPXAABMCPRZAAHoAADICPYXCPVPAAAyCPXZAAAiAACcAAHyAADmCPohCPnjCPeRAAAsCPiPCPhXAAAyAAHmCPmXCPlZAAAiAAEWAAHmAADmAAC8AAAACQSZCPtPAAAgCQRXCQAFCP_jCP4hCPzBAABuCP1DAAAmCP3RAAAsAAAGCP6DAAAmCP-BCP9RAABMAACMAAC8AADmCQQDCQJRCQIjCQFhAAAsCQHBAAAKAACyAADmCQPBCQOhCQNjAAAuAADmAACMAAAwAAAAAADEAABYAABKCRmXCRlbCQ-HCQZPAAAyCQ9ZCQsFCQrjCQkhCQfBAAGICQhDAAGSCQjRAAGUAAAKCQmDAAGSCQqBCQpRAABMAAHMAAC8AADmCQ8DCQ1RCQ0jCQxhAAGUCQzBAAGgAACyAADmCQ7hCQ6BCQ5jAAAuAADmAAHQAAHMAAAAAAHWCRkZCRjPCRSFCRRjCRKhCRFBAABQCRHDAAA6CRJRAACmAAAKCRMDAAA6CRQBCRPRAABMAAHMAAC8AADmCRiDCRbRCRajCRXhAACmCRZBAAEOAACyAADmCRhhCRgBCRfjAAAuAADmAAHQAAHMAAAAAABWAABYAABKAAB0AAAECdyXCYNTCU0NCRtJAAAoCTDbCR0HCRxPAAAyCRzZAAAiAAEeCSeZCR3PAAAgCSLFCSCRCSBjCR8BAABMCR-DAAAmCSAhAAAsAAC6AADqCSKhCSJjCSGDAAAmCSIBAABuAAAGAADqAACUCSdDCSURCSTjCSQhAAAsCSSBAAAKAACyAADqCScLCSbBCSahCSZjAAAuAADqAACUAADYAAA2AAD-CTCLCShdAAEECTBPCTAjCSzRCSsFCSnBAABMCSpDAAAmCSrhAAAsAADUCSuhAAAsCSyBCSxDAAAKAADSAACyCS7BCS6hCS3FAABuCS5DAAAuAADSAACUCS_FCS-DAAAmAADaAADYAADWAABGAAG2CUzLCTuPCTHHAAAyCTtZCTKdAAD6CTeRCTVFCTUjCTPBAABMCTRDAAAmCTThAAAsAACGAACACTdDCTcjCTZhAAAsCTbBAAAKAACyAACAAACQCToBCTnhCTmjCTjFAABuCTlDAAAuAACQAACAAACUCTsFCTrDAAAmAABqAADYAABACUyZCUPRCUCFCT9jCT0BAABMCT2DAAAmCT4hAAAsCT8HCT7dAABYAACGAAC6CUBHCUAdAABYAACAAADqCUODCUJjCUGhAAAsCUIBAAAKAACyCUNHCUMdAABYAACAAADqAACQCUhHCUSdAABYCUcBCUbhCUajCUXFAABuCUZDAAAuAACQAACAAACUCUgFCUfDAAAmAABqAADYCUxhCUqFCUpjCUmBAABuCUoDAAAmAAAGAADqCUwDCUvBCUujAAAuAADqAADYAACQAACUAAEeAAEiCYMLCXBJCVadCU5nAAB6CVVPCU8bAABKCVCFCU_HAABWCVBZAAHWAADKCVMBCVLDCVGRAAAKCVIHAABWCVKZAAHWAADKAACQCVUhCVPHAABWCVTDCVSZAAHWAADKAACQAABoCVZHCVYZAABYAAEeAAAQCWWPCV1RCVeHAABWCV0ZCVhbAAAgCVrFCVqjCVlBAABMCVnDAAAmCVphAAAsAACGAACACVzDCVyjCVvhAAAsCVxBAAAKAACyAACAAACQAADKCWHFCV4DAAAmCWAbCV_hCV8HAABWCV-ZAAAgAADKAACUCWGBCWFhCWEjAABuAACAAACUAABqCWVBCWObCWLHAABWCWNZAAAgAADKCWUjCWTDCWShAAAuAACUAACQAACAAADYCXAHCW_ZCWuRCWbbAABACWlFCWkjCWfBAABMCWhDAAAmCWjhAAAsAACGAACACWtDCWsjCWphAAAsCWrBAAAKAACyAACAAACQCWwbAABACW6BCW5hCW4jCW1FAABuCW3DAAAuAACQAACAAACUCW-FCW9DAAAmAABqAADYAABGAAAQCYFHCYEbCXldCXGPAAHaCXInAADeCXkjCXXhCXQBCXNDAAAuCXPFAABuAAAMCXSRAAAsCXWFCXVDAAAmAAEUAADYCXfBCXeRCXbDAAAKCXdFAABMAAAMAACUCXjFCXiDAAAmAABwAABoAABUCX1RCX0jCXphAAAsCXvBCXsFAABMCXuDAAAKAAAMCXzDCXyFAAAmAACyAAD0AADsCX_BCX-hCX9jCX6FAABuCX8DAAAuAAAMAADsAACUCYDFCYCDAAAmAAEUAADYAAC0CYLPCYKZCYJbAAAgAAC0AADKAAAQAAAECdxbCbuPCZ7JCY4NCYhFCYUDAAAMCYchCYbjCYYRAAFqCYaBAAC2AAAKAAFWCYgRCYfBAABMAAGWAACUCYrRCYqDCYlBAAFSCYphCYojAAFqAAFWAACyAAASCY3BCY2jCYvnAABUCYxZAAGcCY1DCY0hAAAuAACUAAASAAFWAADYCZ6LCY7dAABKCZfFCZORCY_BAABMCZFDCZCHAAA0CZEZAAA6AADKCZNhCZMjCZJHAADCCZLZAACmAADKAAFWAAGWCZehCZVDCZSHAAA0CZUZAAA6AADKCZdBCZcjCZZHAAFoCZbZAABQAADKAAFWAAAKAACUCZxRCZwDCZnBCZkHAAAGCZmZAAEOAADKCZvhCZujCZrHAADCCZtZAACmAADKAAFWAACyAAASCZ5BCZ4hCZ3DCZ2jAAAuAAFWAAASAACUAADYAAAECapNCaoLCZ_HAAAyCanZCaSFCaDDAAA6CaLRCaGBAABMCaKhCaJjAACmAAFWAAGWCaRhCaQBCaPjAABQAAFWAAAKAACUCacRCabDCaWBAAEOCaahCaZjAACmAAFWAACyAAASCamBCafdAAD6CalhCakDCajjAAAuAAFWAAASAACUAADYAAHIAABaCbtLCbQRCbPjCbCDCa3ZCa2dCaxBAAEOCazFAAA6Ca1hAACmAACyAAAUCbBHCbAdCa7BAACECa9FAAE-Ca_hAAFCAACyAAAUAADKCbOFCbLhCbGZAACmCbKHCbJdAAFCAAAUAADKCbNBAABMAAD0AAAMAADsCbshCblFCbkjCbbDCbWZAAA6CbaHCbZdAAE-AAAUAADKCbjBCbeZAABQCbiHCbhdAAFAAAAUAADKAAAKAADsCbrBCbqjCbpDAAAuAAAMAADsAADYAACUAAAECdCHCdBZCbyJAABACdALCcbNCcGFCb3DAAGSCcBhCb8BCb7jAAGIAAFWCcARCb_jAAGUAAFWAAAKCcFRCcEBAABMAAGWAACUCcQRCcPDCcKBAAGgCcOhCcNjAAGUAAFWAACyAAASCcaBCcTdAABYCcZhCcYDCcXjAAAuAAFWAAASAACUAADYCcrRCcqjCchDCcgdAABYAAAUCcpFCckBAABMCcohCcndAABYAAAUAAD0AAAMAADsCc_hCc2BCc1jCcwDAAAuCc0FCczdAABYAAAUAAAMAADsCc-FCc9DCc8jCc7dAABYAAAUAADsAAAKAADYAACUAABaAAEeCdwNCdvJCdujCdZFCdInAABUCdShCdLBAAC2CdRLCdODAAAMCdQRAAFqAAAKAAA2CdYRCdVDAAAMCdXBAABMAAGWAACUCdtLCdcdAABKCdkRCdjDCdghAAFqCdiBAAFSAACyAAASCdsBCdrZCdqDCdphAAAuAACUAAASAABGAADYAAA2AAFWAABWAAAQAAICAAAY"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1471
