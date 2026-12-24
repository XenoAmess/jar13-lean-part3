module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1060

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [704, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 132, 136, 144, 258, 260, 264, 272, 513, 516, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [40, 528, 544, 1040, 1056], [66], [132], [129], [136], [68], [258], [516], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨938, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50026, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295786, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296202, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨3161, ⟨[(0,6), (4,6), (0,7), (3,7), (3,8), (4,8)], [65]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨53392, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37008, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12293, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20581, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨20560, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨41017, ⟨[(0,6), (4,6), (0,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23237, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨547333, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42346, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23696, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22064, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2709, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1482, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨591296, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547376, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208899, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425996, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨360458, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨607488, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨27328, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨1382, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549024, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591212, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655417, ⟨[(0,6), (4,6), (0,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544912, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658528, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14992, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1363, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591193, ⟨[(0,6), (4,6), (0,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327763, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨632160, ⟨[(2,7), (3,7), (1,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨13667, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨15465, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨340067, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨252419, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199315, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨413701, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨330762, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨426133, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44128, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55555, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2451, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨327782, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨55813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨51797, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679936, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨26026, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨222464, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨196778, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨295001, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨12457, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨361228, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396448, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨199072, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨196659, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨14755, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197984, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨2470, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14857, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨692272, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨692229, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨20681, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨211209, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨607750, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨211344, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨209050, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606310, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨328544, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨607072, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393301, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨353024, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨328533, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨348933, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨352262, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨348163, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨361365, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360595, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨369408, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨368646, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨630790, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨631552, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨13904, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1621, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨42688, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591558, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299088, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨365317, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨364547, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210377, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨39472, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12444, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨198092, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨39171, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210256, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨592390, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363059, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592435, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610307, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨236035, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨801360, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789077, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693840, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨51539, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671829, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨40016, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658517, ⟨[(0,6), (2,6), (0,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨252165, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248149, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543059, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24661, ⟨[(0,6), (2,6), (0,7), (3,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨59654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨256256, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13654, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨605270, ⟨[(1,6), (2,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592979, ⟨[(0,6), (1,6), (0,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197973, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨352307, ⟨[(0,6), (1,6), (0,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨551219, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547075, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361376, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405584, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303200, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨43315, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239872, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626691, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨630835, ⟨[(0,6), (1,6), (0,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨23612, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨41875, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589971, ⟨[(0,6), (1,6), (0,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237715, ⟨[(0,6), (1,6), (0,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨657088, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨198346, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨199786, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨58122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788128, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541546, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544933, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541962, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299109, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨2617, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨544777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542357, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21814, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨413744, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨416265, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨852896, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413865, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨42585, ⟨[(0,6), (4,6), (0,7), (3,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360614, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198227, ⟨[(0,6), (1,6), (0,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨53413, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250019, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354720, ⟨[(2,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨50745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199061, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨14742, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨223680, ⟨[(3,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [136]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27078, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨53308, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330899, ⟨[(0,6), (1,6), (0,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨788117, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800400, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨224403, ⟨[(0,6), (1,6), (0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨296460, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨343190, ⟨[(1,6), (2,6), (0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨27797, ⟨[(0,6), (2,6), (0,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨27808, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨198924, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨300291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨329267, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨607795, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨50579, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21347, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨590752, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54179, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606291, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨15452, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨299875, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨37795, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300592, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610358, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨198969, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨50598, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589990, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296358, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37029, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212058, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨300549, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨247200, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330346, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨657715, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233635, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296339, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304390, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨43270, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396437, ⟨[(0,6), (2,6), (0,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨23717, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨428294, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657670, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14025, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨235203, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38339, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692995, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨656275, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655509, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55606, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51558, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13210, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨217187, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨248160, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨548876, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549642, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bk8fAodXAMgTAAfVAAGlAAAWAAIdAAASAAUNAALbAAA4AATjAAOnAAEmAAQLAAAUAASPAAAmAACAAAC8AAWbAAA4AAeLAAZPAABCAAdnAAcjAAEmAAC8AAA6AAAyAAhbAAA4AFXLACwFABPBAAmZAAEuAAoJAAAAAA0jAArlAACSAAtnAAEmAAvPAABCAAzNAAydAAAYAACIAAB4AA6NAA3dAAAYAA5lAAAaAAC8AA8PAABCABOdABHhABGlABBDAAC2ABDRAAEoABFHAADKAABcAAFsABNRABKDAAAMABMHAADKAAD2AAE2AABEAB1lABSNAAAaABUjAACSABehABXDAAC2ABZRAAEoABbPAABCABdHAADKAABcABgPAABCABsRABjDAAAMABrZABmJAAEsABqnABpHAADKAAAGAAF-AABqAB0dABvHAADKABzJAByZAAEsAAEqAAAGAADEAB3PAABCACXnAB6jAAEmACWdAB9NAAAYACNJACAZAABkACIhACDDAAE4ACFHAADKACHRAACCAABcACMDACLRAAAMAAByAABqACRDACQHAADKAAAGACVhACUHAADKAAAGAACUAAC8ACbdACaNAAAYAAB4ACnhACeHAADKACmNACljACiDAABaACkRAAA2AACgAAC8AAA6ACvRACqDAAAMACuZACtJAAEsAAF-AAEKAAByADKjACzlAACSAC1nAAEmAC3PAABCAC7dAC6NAAAYAAB4ADJHADEhAC_DAAGMADDNADCRAAA2AAGGAAA6ADIRADHDAAAeAAEIAAByAAIyAEwdADNNAAAYAD_ZADQJAAEsADsBADhDADURAACuADchADXnAAE-ADZlAAEKADbHAABSAABsADeHAABSADgPAABCAAEyADjHAABSADrhADmPAABCADqRADpnAACCAABsAABcAABaADuPAABCAD4hAD3nADyRAACCAD2DAD1HAABiAAAGAACOAAIkAD-RAD9DAD8HAAAeAAAGAABaAAFiAEbhAECPAABCAESJAERBAEKDAEHHAAGaAEJnAAE8AABsAEMHAAGaAEQRAEPnAACCAABsAABcAAAwAEaHAEZlAEWDAAB0AEYRAAEoAAFcAAFsAAEwAEvDAEmRAEfHAAAeAElBAEiJAAAKAEkPAABCAAEwAAAwAEuJAEpPAABCAEtHAEsBAAGaAAAwAAEyAAE2AABaAFWnAFVlAE0NAAAaAFEhAE3RAACCAFDDAE-BAE7JAAE6AE9ZAAEkAABEAFAHAABiAFCPAABCAAIaAAGGAFURAFNZAFMDAFJBAAE0AFLJAAEsAAFWAABaAFTBAFSJAFRDAAAKAABaAABEAAAwAADEAAC8AADAAIpFAGmjAFpBAFcZAAEuAFoJAFflAACSAFhnAAEmAFjPAABYAFnNAFmdAAC-AACAAAB4AAAcAFrHAADKAGBDAFuRAAAMAFwhAABaAFynAAEmAGAdAF9PAF6JAF3ZAAAsAF5lAACSAAByAF8NAAAEAACQAF_lAACSAAByAAB2AGDnAAEmAGhdAGWPAGPJAGIZAAAsAGOhAGLRAAA2AGNNAAAEAACYAABiAGVhAGSRAAA2AGUNAAAEAACOAABiAGghAGZRAAA2AGfNAGeJAGdZAABEAADMAAAGAABcAABiAGlRAGkhAAA2AABiAAGWAH-dAHXZAGqBAAC0AHAPAGtJAAAsAGvNAAAEAG7hAG2DAGzHAADKAG1lAAC2AAC4AG6RAG5lAAEoAAC4AACOAG_DAG-RAAAMAADcAADWAHCHAADKAHOhAHNnAHGDAAE4AHIRAACCAHMNAHLJAABEAAAGAABcAAC6AHWDAHVJAHSNAABEAHURAAAMAADcAAAGAADGAHhNAHaPAAAEAHcHAADKAHgBAHfJAAC-AAAcAADMAHxhAHwlAHlDAAC2AHnRAAEoAHvBAHqHAADKAHuPAHtJAABYAAAcAABcAACYAAC4AH9RAH0DAAAMAH8BAH3HAADKAH7PAH6JAABYAAAcAADGAABqAADcAIonAIVhAIUlAIDDAAC2AIFRAACCAITNAIOZAIJBAAEuAILPAAB4AINHAADKAADCAISBAIRJAAFEAAAcAAHKAAAyAAC8AInNAImlAIdBAIaJAAFEAIcZAAEuAAAcAIhDAIgRAAAMAADEAIlZAIkJAAEgAADWAABqAAC8AAAyAADAALPdAJ4ZAJbBAJEDAI3hAIwnAAE-AIylAAEKAI0jAACiAI2HAABSAABsAI5RAACuAI7HAABSAJDPAI-NAAAEAJCjAJBnAAEmAACEAADcAAB6AJGHAABSAJaPAJJNAAAEAJTnAJMJAAAsAJOjAAEmAJShAJRRAACCAAB-AABaAJZhAJYlAJXRAAEoAAB-AAICAABiAAB6AJ3JAJePAAAsAJgNAABEAJmjAJjlAACSAJlnAAEmAAB4AJwhAJvnAJqRAACCAJuDAJtHAABiAAB6AAB-AAC6AJ2DAJ1RAJ0HAAAeAAB6AADcAABaAAAAAKgjAKfBAKeJAKNPAJ-NAAAEAKGDAKBhAACkAKDRAACwAKFlAACSAAByAKMRAKJhAAA2AKLlAACSAACyAAB-AKdHAKWhAKRDAAGMAKTRAAA2AKVNAADOAAB-AKYNAADOAKalAACSAKcnAAEmAAB4AAB6AAAcAAAwAKqNAKjPAAAEAKpHAKoBAKnJAADOAAAcAAAwAAB6ALChALBJAK2HAKxDAKwlAAB0AAC4AK1RAK0lAAEoAAC4AAB-ALAnAK5RAACCAK_BAK-DAK9PAAF-AAB6AAB-AAAwAABsAAAcALODALNJALMRALHHAAAeALLPALKBAACwAAAwAAB6AADcAAAcAABaAL5nALSjAAEmAL4NAL3lALkhALhDALYHAABiALeBALbZAAEkALdJAACUAAAcALgPAAB4AAB6ALjRAACCAAGGAL2DALtZALoJAAEgALsBALrRAAE0AADEAAAAAL1BAL0JALxHAADIALzPAAB4AAB6AAAcAAAwAABaAAC8AAAyAMfjAMeHAMJDAL-hAAGMAMIPAMDBAMCRAAAeAAB2AMHJAMGZAAAuAAAwAAAAAACAAMdNAMSZAMNlAACSAMRhAMQRAAA2AAGGAAEIAMcBAMbJAMWlAACSAMahAMZPAAAGAACAAAEIAAAcAAAwAAAyAAIyAADAAUCVAMjdAAASAMllAAAWAQPNAOMbAMpLAACsAMrPAAAmANlnANCFAMvjAABgAMxHAABWAM9DAM4ZAM1RAAIOAM3hAAEUAAA2AM6RAAIOAM8hAAEUAAA2ANBhANARAACCAAAIAADGANkHANTBANMDANHhAABiANJRAAAeANLjAABgAAA2ANSRANPhAACCANRjAABgAABaAAAMANVjAABgANdDANYRAAAeANcZANbJAAFMAAAAAACmANjhANiJANhRAACCAAAMAAAAAABaAAB6AN7HANoFAABWAN2BANvRANsZAABSANuJAAAoAACIAN1hANyZAABSAN0JAAAoAACIAAGmAN6JAN5ZAAFMAAGUAAAAAOLjAOEhAODFAOARAAF0AOCDAABaAAAIAAB6AOKDAOJRAOIFAAIOAAB6AAGmAABiAAC6AQOjAPRRAOQPAAAmAO4nAOlFAOUHAABsAOeBAOXJAAFOAOZDAAIWAObLAACKAOdZAADkAAAcAOgLAACKAOkJAOjZAAFMAADMAAAGAOnLAACKAOxBAOwHAOrDAAAeAOtJAAAoAOvZAABSAAAcAAB6AO3HAO0DAAAeAO2hAACCAAEIAAB6APIHAPHLAO8DAAAeAO-hAADcAPCBAPBFAAAqAAEIAPGZAPFFAAAqAAEIAAEKAACAAPQFAPPLAPMDAAB-APOhAADcAABiAACAAAIyAP3nAPULAACKAPmBAPdJAPYFAAFOAPcDAPbhAAFgAAECAAAMAPlZAPgFAADkAPkDAPjhAAF2AAECAAAMAAAcAPwZAPpJAAFMAPvDAPuFAPthAABaAAECAAAAAAAKAP2DAP1FAP0hAABaAAECAAAwAABmAP5PAAAmAQNLAQCHAP9FAAAqAQBDAQAhAAGKAAECAAAMAQMDAQLFAQIJAQHhAABaAAECAQKhAABaAAECAAIyAAI0AACAAAC8AS5LARQbAQTPAAA8ARPnAQ4BAQlJAQYjAABgAQeDAQbRAAFyAQdhAAF4AAA2AQgFAAAAAQkhAQjRAACCAAAMAABaAQ3ZAQoFAAAwAQwDAQrhAAF2AQtRAAE0AQvjAABgAAA2AQ2RAQzhAACCAQ1HAABSAACeAAAMAABEAQ6jAABgARKFAQ9HAABWARDhARCJARBZAAAcAADoAAAGARJDARIJARHRAAIOAAA2AAAGAACeAROJARNZAAAcAACmAAEAAAA6AS4jASNPARuFARVnAAC6ARdhARYDAABaARaHAAB6ARcRAADUAAI0ARlBARgHAAB6ARkDARjRAADeAAECAABiARpDARoRAADeAAECARtZARsJAAAuAACUAAEKASIBAR9DAR2JARzhAADWAR1RAACwAAECAR8ZAR5hAAIIAR7RAAE0AAECAABEAR_nAAC6ASHHASCJAAAGASGRASFZAABSAABEAAAMAAIyASMZASLJAAAuAAFWAAAwAS3nASiFASRHAABsASdBASYDASVJAAAAASXZAADkAABEASaJAAAAAScZAADkAABEAShZASgJAADiAAAGAADoASyBASxHASqDASnJAACGASpZAABSAABEASsJAACGASwRASvZAABSAABEAAAMAAIaAS2ZAS1JAADiAAFWAAAwAAA6AAC8AS_nAS-bAS9jAABgAAC4AAAyAUBPAUAjATlhATkbATRFATGRAAF0ATMZATJHAABWATLDAABaAAGSATODAABaATQHAABWAAGSATbZATURAAF0ATaDATXBAABqATZJAAAuAAAAAAAMATjBATiJATfDAAGAAThHAAAGAAICAABEAABAAAAyATzDATyRATpHAAAeATxFATuZATtbAAIOAAAyATwbAAIOAAAyAAICAAD8AT_FAT6BAT5HAT4bAABWAAAyAABiAT-ZAT9JAAAuAACUAAEKAACyAAC4AAA6AeYRAZ7jAV4bAUZFAUIDAAIOAUSLAULPAAA8AUNHAABWAUPnAABgAURhAAF0AABiAUUhAAF0AUWnAABgAUYHAABWAABiAVDLAUchAAF0AUenAABgAUgPAAA8AU0NAUjlAAC4AUzDAUsBAUnJAAFyAUpZAAE0AUrdAAAyAACIAUyJAUvZAAAcAUxdAAAyAAA0AAHGAADwAVCDAU7BAU4ZAAE0AU6HAAAeAAFuAVBJAVAdAU_lAAC8AAB4AAA6AAEaAAEeAVFhAAF0AVHnAABgAVxDAVaBAVTPAVMZAAE0AVOJAACwAVSdAVRNAAAEAAAUAABUAVZNAVWZAAE0AVYHAAAeAAB6AAAUAVkPAVjJAVeZAAAuAVidAVhNAAAEAAAUAAA0AAAAAVwNAVvJAVqZAVplAAEgAAGQAVudAVtHAAAeAAB6AAA0AAAAAAAUAV3NAV2dAV1PAAAEAAH2AADyAAAUAYSFAXXLAWWPAV9DAADeAWVdAWANAAAEAWMZAWDBAAGyAWFJAAAsAWHhAADUAWJHAAB6AWLlAAGuAACUAWOHAAB6AWQhAADUAWUJAWTnAAC6AABiAAEYAADsAXWdAWtNAWaDAAIoAWcHAAACAWkBAWfZAABAAWhhAAIuAWjnAAIwAABiAWmhAAIuAWsJAWpZAABEAWrnAAIwAABiAAAGAW9DAW2ZAWxBAACuAWzHAAAeAW1JAAImAAAGAW4HAAAeAW8JAW7BAAAAAAIYAAEYAXDHAXAnAABsAXClAABwAAB4AXNBAXKZAXHhAAFQAXJlAACmAACeAXMJAAAAAAEYAXVJAXUZAXRlAAGiAXTnAADiAAB4AAIYAAAGAADsAYRdAX2ZAXpBAXcDAACuAXeHAABSAXkJAXhPAAAsAXjNAABEAAAUAXmhAAFQAXonAADkAABiAX1NAXsPAAAEAXyHAXvlAABwAXxnAABsAAGQAX0JAABEAAAGAAAUAYQNAYPJAYEBAX7DAAFIAX9PAAAEAX_HAADOAYBhAAFSAYDnAAFKAABiAYMHAYHnAABsAYJlAABwAYLPAAAEAAGQAYOPAAAEAADMAAAcAAAUAADsAZ6dAY9NAYWPAAAEAYuBAYhDAYaZAACuAYcJAAFIAYgLAYfHAAAeAAEwAAAcAYnLAYkhAAIuAYmlAAC4AADwAYtHAYqJAADOAYsZAABSAAAcAAB6AY4LAYxlAAC4AYznAAIwAY3JAY2ZAABEAAAwAAHGAY8JAY7ZAABEAAAwAAAAAZbZAZQBAZBDAACuAZNPAZMLAZFJAAAsAZHhAADUAZJHAABSAZLlAAGuAADwAAAUAZPHAABSAAFuAZaJAZTPAAAsAZZLAZWlAAGiAZYnAADiAAB4AAAUAAEaAZ5LAZqPAZfhAADUAZpBAZoJAZjDAACwAZlHAAAGAZnlAAGuAADwAAEYAAAwAZ4HAZ3JAZwhAZvBAAHyAAAwAZyDAAAeAZ2nAZ1BAACGAAAwAAEeAAEYAAFuAAAUAADsAdXdAbiNAZ_PAAAEAapDAaSBAaDZAACuAaFJAAFIAaLFAaIbAAFYAaKLAAIoAAAcAaNHAAAeAaRLAaQbAAAyAAEwAAB6AaeFAaVbAAFYAaXLAAIoAaZHAAAeAadJAacZAABEAADMAAAGAagHAAAeAaoJAanLAakZAABEAambAAAyAAAwAAB6AAAGAbJLAbEFAatHAAACAa5JAawZAABEAaybAAAyAa2hAa1lAAEoAADmAa4BAAAAAABqAbDBAbClAa9ZAABAAa_bAAAyAbBhAAEoAAD2AADmAAAGAbIhAbHlAAEoAADmAABaAbhnAbMhAACCAbgHAbXBAbQZAABSAbWFAbTbAABWAbVJAADOAAAcAABaAbfFAbabAABWAbeJAbdZAABEAABqAADWAABaAADGAAC6AcWDAb7BAbmZAACuAb6LAbvbAbqFAAFYAbsPAAA8AbuHAAAeAAFuAb5JAbyPAACwAb4nAb1HAAAeAb3FAAAAAAFuAAGEAAEYAAAUAcJFAb-bAAFYAcILAcBPAADeAcDHAAAeAcHJAcGZAAImAAIYAAAGAAAUAcVJAcSPAcNZAAAsAcRLAcQbAAA8AAAwAAAUAcUHAAAeAAFuAAEaAc-PAc9LAcwFAclZAccBAAGyAceJAAAsAckhAchbAAA8AcjlAAEoAADmAAGwAcnbAAA8AcvJAcqBAAAAAcuhActlAAEoAADmAABqAAEYAc8hAczbAAA8Ac5JAc2ZAAAsAc4lAAEoAADmAc7lAAEoAADmAABaAAAUAdChAdBnAACCAAGEAdWHAdVFAdULAdNBAdIZAABSAdKbAABWAdMJAAAAAAEYAdTJAdQbAABWAdSZAAHCAABqAAGwAAAUAABaAAGIAeXnAeWlAdbhAACCAd5NAd4bAdfLAAFwAdnFAdiDAAIOAdkHAABWAdmPAAB4AADGAdxJAdqPAAB4AdwHAdtBAADIAdvDAAAeAABaAAB6Ad3BAd2DAd1ZAAE0AABUAABaAAAAAADsAeVbAeULAeHFAd-PAAA8AeAHAABWAeEBAeDDAAIOAAGIAeGDAAIOAAGIAePBAeODAeLJAAFyAeNZAAE0AABEAABaAeTJAeSZAAAcAAA0AAEaAAAUAADsAADmAADqAlmdAiDNAecPAAAEAgCLAfXlAegbAAAyAe6ZAejJAABEAetBAemFAABAAesDAephAAEKAerjAAC4AAA2AAAMAevjAAC4AezFAeyHAAACAAAGAe5DAe4HAe3hAAB0AAA2AAAGAAAMAfIFAe9HAAACAe_jAAC4AfDDAfChAACyAAA2AfHBAfGJAAAAAAIqAABmAfKjAAC4AfWDAfPHAfOhAAB0AAA2AfVBAfUJAfThAACUAAA2AAEwAAAwAAAMAgBjAfanAAIwAfsFAfdHAAACAfrDAfmBAfhZAABAAfjJAAAAAflbAAAyAAHIAfqJAfphAABaAAByAAAGAACgAgADAf3JAfwZAABEAf0BAfzhAADWAAByAf2bAAAyAAAwAf_BAf8ZAf7hAAIsAAByAf-bAAAyAAHIAAHGAAAMAADmAhgnAg1HAgaBAgHZAABSAgPjAgKFAABsAgMbAABgAgOJAADOAAAcAgZhAgSDAABiAgYFAgVbAABWAgXJAADOAAAcAAAMAAA2AgoFAgdbAABWAgfjAABsAgnhAgiDAABiAgmJAglZAABEAABmAAAKAAA2Ag0DAgrhAABiAgzjAgubAABgAgyJAgxZAABEAAAwAAAAAAA2AAAMAhfDAhKjAg5bAABgAhFBAhAZAg9hAAE-Ag_FAADkAAB6AhEJAhDFAAFKAAB6AAAcAhJJAhIZAABEAADMAAAGAhehAhVBAhOZAAE-AhUFAhRbAAEUAhTJAAHmAAAcAAB6AhdFAhYbAAEUAhcJAhbZAABEAADMAAAGAAB6AAA2AAAIAiClAh5HAhwJAhlBAADIAhvjAhoFAABwAhqZAABEAhuDAhtbAAC8AAAwAAAMAAC6Ah4jAhzFAABwAh3DAh2hAAB0AAHiAAAMAAC6AiBDAiAjAh_FAh-hAABaAAHiAAB6AAC6AAAIAAGQAllLAj0PAi5jAiIbAAA8AigZAiLJAAAsAiVBAiOFAAGyAiUDAiRhAAG0AiTlAAGuAAByAAAMAifFAieDAiZhAABaAibHAAB6AidlAAGuAAByAACOAAEaAiuFAijHAAB6AitJAimBAAAAAisDAiphAABaAirlAAGuAAByAABmAAEYAi4DAi3BAi2JAizhAADWAi1lAAGuAAByAAEYAAAwAAAMAjVFAjIZAi9BAAGyAi_JAAAsAjHhAjGDAjDbAAA8AjFlAAGsAADmAACOAAA2AjKbAAA8AjUJAjThAjQDAjPlAAGsAADmAjSBAAAAAABmAAA2AAEYAjlJAjYZAAAsAjkhAjbbAAA8AjjDAjiBAjfHAAAGAjhlAAEOAADmAAAwAAAMAAA2AjzBAjyhAjvZAjuDAjrnAAE-AjtlAAEKAADmAAAMAjxbAAA8AAEYAAA2AAEaAk6jAkfnAj4bAABgAkKHAj7FAABsAkDBAj-ZAABSAkCDAkBJAACGAAEYAAAMAkJDAkIJAkHZAADiAAAwAAEaAAAMAkWZAkVDAkSBAkPhAAE-AkRFAADkAAFuAkUJAADiAAAGAABcAkeDAkdFAkcBAkbJAAAAAAEYAAIYAAFuAABcAk5lAkoFAkjHAABwAknDAkmhAABaAABeAABcAk4DAkxBAkwhAktZAAEKAkvHAAB0AAFuAABeAk3JAk0ZAAGiAk2bAAC8AAAwAAEaAAAMAAB4AlkhAlPHAlOnAk_DAABiAlNFAlCbAABWAlIZAlFBAABSAlHJAAHCAACOAlMJAlLBAAAAAABmAAEYAAAMAAGEAljFAliDAlhlAlUbAAEIAlaBAlXZAAEKAlZJAAAAAAEYAlgJAlfZAlenAAHwAAGEAAIYAAAGAADmAABcAAFuAAA2AAAUAnYnAnXbAmcLAlrjAABgAmFFAmEhAlvDAAEUAl5ZAlyBAAAwAl0PAAA8Al2HAABWAl4JAAAcAAAGAl7HAABWAmDBAmANAl_lAAFwAADmAmCJAAAAAABEAAHKAAA2AmbhAmSBAmRDAmKJAAF4AmQlAmNZAAEkAmPNAAFwAABEAADmAAAMAmaZAmVJAAAcAmZNAmYlAAFwAADmAAEaAAA0AAA2Am4FAmfjAABgAm3hAmiDAAEUAmsZAmlHAABWAmrNAmqPAmplAAB4AADmAAAIAAAUAm2NAm1JAmwHAABWAm0PAmzlAAB4AADmAAAIAABUAAAUAAA2AnWNAnVDAnSlAnJJAnEhAm_BAACUAnBHAABiAnDZAAEgAAA0AnGZAAEgAnIjAABgAAA2AnRBAnOhAnNZAAEkAABUAnQjAABgAAA2AAAAAnUjAABgAADmAAAMAAAUAADsAochAobbAn8LAndPAAA8An7NAnglAAFwAnuBAntjAnoDAnlJAADWAnnZAABqAACIAnsHAnrFAABWAAAMAACgAADmAn2FAnxHAABWAn1DAn0jAABaAADmAACgAn6JAn5ZAAAcAAA0AAGeAAA6AoaNAoVDAoUjAoBFAABaAoLBAoEZAABqAoKJAoHPAAGAAoJlAACUAAGQAABUAoTJAoSZAoPlAAEgAoRPAAAuAAGQAAA0AAAAAADqAoZHAoYFAABWAAAMAAGWAAAUAADsAAB2BE7PA5onAuJLAr2dAojNAAAEAolbAAA8Ap_ZApCBAopFAAGUAorJAAAsAo3DAouhAAE-AowHAABSAo2TAozRAAHkAo1jAAC6AAHWAADKAo5HAABSApBTAo8jAAC6ApAhAo_RAAHiAAAeAABaAADKApEJAAAsApoVApHTAAAOApZHApQDApLRAAAQApNhAABiApPjAAC6AAA2ApSjAAC6ApUFAAB6ApYhApXRAAB2AAAMAABaApbjAAC6ApnFApiDApfRAAH0AphhAAH2AAA2ApmhAplRAAB2AAAeAAGMAADKAp-HAprjAAC6Ap1hApuDAABiApwFAAB6Ap0TApzRAAHiAACOAAEaAp3FAAB6Ap9TAp8DAp7RAAAIAAFiAABaAAEaAAAoAqBjAAC6Aq_TAqEVAAAOAqehAqHRAAHiAqRDAqKFAAH2AqQBAqNJAAF-AqPHAABiAAHoAAAwAqZJAqYHAqVBAAAGAqXFAAB6AAAwAAAeAqdFAqcHAAB6AAAeAAFcAqyJAqpBAqiFAAAAAqoDAqlRAAAKAqnHAAAGAAHWAABaAqxDAqwFAqtRAAAMAqvHAAB6AADuAAAwAABqAq-RAq5DAq2FAAAMAq4HAAAIAAHoAq9HAq8FAAB6AABaAAH8AAE2ArdHArQDArHVArERAAAQArGhAABiAAA2ArJhAABiArPJArMBAAAGArOFAAB6AAAwAAEYArSFAAB6ArcBArVJAAAGArbVAraRArZhAAB2AABaAAAMAAEYAAAwAr1FArqDArhhAAH2ArpRArkVAAH0AroJArnBAAAAAADgAAEYAAA2Ar0hArzBAruJAAAAAryVArxRAAB2AAAeAAEYAADgAAGMAADKAuElAr5jAAC6As5hAsUDAr9FAAGsAsRTAsARAAFqAsIBAsDJAAEOAsFNAAB4AsHZAAEkAABEAsKNAAB4AsMbAAA8AsQJAsPZAAAuAAAwAAFWAsTHAABiAADKAsgTAsXRAAFqAsZVAAGQAsfHAscbAAA8AseFAAB6AAGGAAAeAsibAAA8As0FAslHAAB6AsvZAsoNAAB4AsqBAAH6AsuVAstRAAByAAAeAADsAszRAsyVAAByAADsAAAeAs4RAs3VAAByAADsAAAMAs7bAAA8AtnFAs-HAAB6AtUTAtBVAAGQAtTRAtKZAtFBAAH6AtHJAAAuAtJNAAB4AAAoAtMDAAAMAtONAAB4AtSJAtRBAAAAAABqAABEAADEAtgZAtfRAtYBAAH6AtaNAAB4AteVAtdDAAH4AAGMAADsAAA2AtmRAtlDAtkVAAH4AADsAAGMAAA2At7TAtqVAAGQAt6RAt5DAtuNAAB4At0BAtxJAAAKAtzZAAHsAABEAt4JAt3ZAAAuAAAwAAFWAABaAADEAuDRAuCHAuBVAuADAAAkAABaAADsAADKAAA2AuGbAAA8AuIjAAC6AAC8Ax7NAuMdAAAEAuOlAAB4AvijAuRbAABgAu7TAuUVAAGEAuuDAubFAuYhAABaAuaRAAAMAAByAupBAuiJAufhAAF-AuhRAAIiAAByAuoZAulhAAF2AunRAAIgAAByAAAcAutJAusZAAAuAAAwAAAAAu2FAuxHAABsAu1hAu0RAAA2AAAeAACoAu6RAu5hAAA2AAEIAAGGAvJFAvCBAu_JAAIkAvBZAADkAAAcAvEHAABsAvIJAvHZAAAuAADgAAGaAvdBAvSDAvRHAvOJAAAGAvQZAABSAAAcAADKAvcVAvbHAvWJAAAGAvaRAvZZAABSAAAcAAAMAADKAADsAvhZAvgJAAAuAAAAAAAwAx6bAw1TAvmVAAEcAwOhAv7ZAvwDAvrBAAF2AvtFAAEUAvvJAAAuAAAAAv4HAvzBAABSAv1FAABWAv3JAAAuAAAAAv6RAAEWAAAeAwDFAv-DAAEUAwARAAEWAwCHAABWAAAeAwNJAwMBAwHDAAF-AwJHAAAGAwLRAAEWAAAeAACmAAGiAwiZAwXHAwSFAABWAwUBAABSAwWJAAAuAAAAAwhDAwgRAwbBAABmAwdFAAAMAwfJAAAuAAAAAAByAACoAwuDAwnFAwmRAAAMAAByAwtJAwsBAwrRAAF8AAByAACmAAGiAw0BAwzHAwyFAABWAABaAACoAAEKAxPHAw4FAABWAxGBAw_hAw8JAAAGAw-ZAABSAAGiAxFVAxEDAxDRAABcAAA2AABaAADmAxOZAxLDAxKJAAAuAAAAAxNJAAAuAAAAAACmAxlhAxaZAxZFAxUDAAEUAxWBAAAwAxYJAAAuAAGaAADKAxkBAxjJAxeDAAF-AxiRAxhVAABeAADmAAAeAAGiAAGkAx5DAxwZAxvRAxqJAAAuAxuBAxtFAAAwAADKAAGaAAA2Ax4BAx3VAx2RAx1JAACOAAGiAAA2AADmAAGkAAGMAAC8A1xJAzWHAx_ZAAAuAyrFAyCjAABsAyEbAABWAyqlAyXVAyODAyJRAAAkAyLhAABiAyNTAAHOAAA2AyQTAAHOAySBAAAGAyWRAyVhAAByAABqAABmAyhhAyaDAABiAygTAydBAAAGAyfRAADQAACYAAAUAypRAyoTAylBAAAGAynDAAAMAABqAAAUAADcAAC4AzBDAyuBAAAGAzAdAy_bAy2RAyzVAAAQAy1TAAGOAAAUAy4jAABgAy6hAABiAy-TAy9VAADsAADcAAA2AAAwAABAAzDBAAAGAzVbAzUdAzHjAABgAzThAzOTAzLRAAEWAzNVAADsAAB-AzSVAzRRAAB2AAAMAAAUAABaAABAAAAwAzYZAAAuA0MbAzbjAABgAz1hAzqTAzfRAAEWAzpDAziFAAEUAzkBAAF-AzoVAzndAADsAABAAAAqAAAeAz0FAztDAAEUAzzVAzyRAzxlAAByAAC4AAAeAAAUAADKA0BTAz6VAz5lAAGCAAC4A0ADAz_RAz-FAAAMAAAqAADcAAGKA0LDA0KVA0JRA0IFA0HlAAIMAAC4AADKAAA2AAAUAAGMA1aBA1FVA00lA0hDA0ShAAEOA0aFA0VTAAHGA0XjAACqA0ZRAAIKAAA2A0cRAAIKA0gTA0fjAADmAAHWAADKA0rFA0kjAACqA0mTAAHGA0qRA0phAAByAAGMAAAeA0zRA0uhAAByA0yTA0xjAADmAABaAADKAAAeA1EjA09DA06TA05dAADqAAAyA08FAAIkAADKA0_FAAIkA1DTA1CdAADqAAAyAADKAAC4A1ZFA1IjAAIkA1ShA1RlA1MDAAEOA1QTA1PRAAEMAAAeAAAUAAC4A1YTA1XRA1WDAAAMAAGKAADcAAAUAAAqA1wVA1vTA1udA1fjAADqA1nhA1iRAAB2A1mDA1lFAADyAAAwAAAeA1tDA1sFA1rRAAAMAADuAAAwAABqAAAyAADgAACaA3dbA2aFA11HAABWA13jAABgA2HhA16DAAEUA1-TA19RAAEWAAAeA2GBA2FVA2ERA2DlAAByAAC4AAAeAAAUAAGaA2RTA2MVA2LlAAGCAAC4A2QDA2PRAAAMAADcAAGKA2ZDA2YVA2XRA2WlAAIMAAC4AAA2AAAUAAGMA2cjAABgA3cBA25hA2qDA2hZAAF2A2jHAABiA2pVA2oTA2nlAAGCAAC4AADKAAAqA2yTA2tRAAEWA2xVA2wlAAGCAAC4AAB-A24VA23RA22lAAByAAC4AAAMAAAUA3PVA3ODA3JRA3CHA2_dAAAQA3BlAAAkAAC4A3ITA3FZAABmA3HdAADsAABEAADKA3NTA3MlAAGCAAC4AAA2AABaA3bHA3aRA3ZTA3YDA3VZAABSA3XdAAGOAABEAABaAAAUAADcAAAqAAAAA5nZA4qBA3hHAABSA4HDA3khAAF2A38TA3tjA3oFAADkA3sVA3rdAADqAAAyAAAqA31RA30dA3xVAAHKA3zFAAAMAAAqAAAyA37VA36FA35dAAA0AAAyAAHWAADcA4GVA4BRA4AdAAHKAAAyA4FjA4EFAADkAADKAAA2AAAUA4bFA4KjAADkA4alA4TVA4OTAAH-A4SRA4RhAAByAAGMAAAeA4ZhA4YTA4XRAAEiAAAeAAAUAAGKAAC4A4pVA4oTA4hjA4gdAADqAAAyA4nhA4mRA4ldAAB2AAAyAAAeAABaAADKAAAqA5mFA5PHA4ujAABsA5OlA4_VA44DA4zRAAAkA41hAABiA43TAAHOAAA2A46TAAHOA4-RA49hAAByAADWAAAKA5HhA5CDAABiA5GTA5FRAADQAACOAAAUA5NRA5MTA5LDAAAMAADWAAAUAADcAAC4A5lTA5kVA5VjA5UdAADqAAAyA5dDA5cdA5ZhAADyA5bRAAAMAAHyAAAyA5jhA5iRA5hdAAB2AAAyAAAeAADWAAAoAAGaAAAAAAAcBAAdA8XHA6eLA5tFAAB6A5vNAAAEA53JA5yZAAAsA50bAAA8A52BAAAGAAAwA6LTA56VAAAOA6KlA6DhA5-RAAFqA6ADAAB0A6CjAAGuAAIWA6FjAAGuA6JDA6IRAAAIAACCAABaAAD4A6djA6OlAAGuA6cBA6RZAABSA6bVA6WRA6VbAAA8AAFCA6aDA6ZbAAA8AAFCAAAMAAD4AAFEAAEmA6gNAAAEA72lA7XVA6-TA6lFAADaA6nbAADsA65BA6wDA6rRAAAQA6tZAABSA6vJAAAGAAAcA6yJAAAGA60jAADmA64RA63ZAABSAAAcAAIWA69JA68ZAAAsAAAwAAAAA7EDA7BRAAAQA7DhAAB0AACCA7WjA7HFAABwA7PJA7KZAAAsA7ORA7NhAAByAAE4AAAMA7VBA7URA7ThAAByAAE4AAAMAAAAAAEmA71jA7aFAABwA7uJA7dZAAAsA7lDA7ghAAB0A7ibAAC8A7kBAAAGAAAwA7tRA7sTA7pbAAC8A7rBAAAGAAAwAAAUAAB-A70BA7xZAABSA7zbAAC8AAAcAAAAAACKA8WVA8VTA76FAADaA8OJA79ZAAAsA8FDA8ARAAAQA8CBAAAGA8EbAADsAAAwA8NhA8MjA8JbAADsA8LBAAAGAAAwAAC4AACyA8UBA8RbAADsA8TZAABSAAAcAAAAAABuAAD4A9nLA84lA8bjAAGuA83TA8eVAAAOA8mhA8hRAAFqA8lFA8kDAAGsAAAeAABsA82FA8vZA8qBAAGyA8sJAAAsA8uNAAAEAAAoA8xNAAAEA81DA80RAAAMAACCAABiAABsAAEmA9mVA87TAAAOA9lFA9QZA8_BAAGyA9BJAAAsA9JDA9ERAAH0A9IhA9HjAABaAAEmAACCA9PhA9ORA9NjAAIAAAEmAAAeAABiA9aRA9TDAAH0A9VbAAA8A9ZjA9YhAAIAAABiAAEmA9cbAAA8A9khA9jBA9gJAAAAA9iNAAAEAAFCAADgAACCAADKAAD4A9pNAAAEA_fVA-yTA-XlA9ubAADsA-IRA99ZA94BA9zDAAHKA91FAAA0A93hAAByAABiA96JAAAsA98jAADmAACGA9_hAAByA-HDA-GJA-DBAAHeA-FFAAAMAAAwAAAcAABiA-KjAADmA-WhA-VDA-SZA-PBAAEKA-RJAAAsAACGA-UFAADwAABsAAAeAACCA-xFA-qDA-bRAAAMA-lZA-eJAAAsA-gBAAA0A-kjA-jhAABaAACCAACGA-pjA-ohAABaAACCAAC4A-whA-vjA-uRAAA2AAAeAAC4AABiAAICA_elA_XDA_KBA-_RA-4ZAAHKA--FA-7bAAGGA-9JAAHeAAAcAADKA_JhA_CZAAEKA_IFA_FbAAEIA_HJAAEOAAAcAADKAACCA_WFA_RbA_OhAAEIA_QRAAGGAACCA_VJA_UZAAAsAADgAAGaAADKA_djA_cRA_bhAAByAABiAAAeAAEmAABuA__lA_-jA_9FA_2BA_thA_mDAABaA_oZAACmA_sTA_rRAAA2AAAeAAAUA_vZAACmA_1DA_yJAACqA_0bAAC8AAAcAABiA_8JA_5ZAAAsA_7bAAC8AACaAAAoAAAqAACKAAD4BDSTBDRVBAglBAVLBAGbAAA8BASFBANDBAKRAAAMBAMhAADwAACCBAPHAAB6BARjAADmAADABAUjAADmAADABAXbAAGCBAdFBAaHAAHOBAcjAADmAADABAfjAADmAADABBkbBAjNAAEcBAlLAAA8BBjjBBEDBA1FBAwZBArBAAAwBAtRAAAMBAvhAABaAACCBAyRAAAMBA0hAABaAACCBA_BBA6JBA5HAAAGAAICBA-ZBA9HAABSAAICAABEBBDZBBCJAAAuAAAAAABABBYhBBVHBBOZBBJBAABSBBLJAAAuBBNFAABWAAAABBSBBBRJAAAGAABEBBUFAABWAABABBXRAAA2AAAeBBiFBBdBBBcHAABWAABiBBhZBBgJAAAuAACUAAEKAACyAAC4BDQjBCRDBB4NBBtRBBqHAABcBBsFAAAMAAIyBB3hBBwHAAGIBB0BBBzFAABaAAIyBB2FAABaAAIyAACCBCQLBB_FBB8RAAAMBB-hAABaAACCBCHBBCGHBCDJAAAGBCFZAABSAABEAAIyBCPHBCOJBCLRAAAIBCNZAAAuAAAwAAFWAAIyAAAyBC7hBC4HBClNBCWFAAFuBCeBBCZJAAAGBCbLAAAUBCdZAABSAAAcBCgLAAAUBCkJBCjZAAAuAAAwAAAABCrBBCoJAAAGBCqZAABSAABEBCzJBCuZAAAuBCyFBCxLAAB6AAAyAAAwBC3LBC2FAAB6AAFWAAAyBC6RAAA2AAAeBDHBBDGHBDFFBDALAAB6BDCJAAAGBDENAAFuAAAyAAEIAABiBDPZBDKJAAAuBDONBDNLAAAUAAFkAACUAAEKAAC8AABOBDWLBDVbAAA8AABoBE6NBE5VBEEHBDpJBDcBAAAGBDeZAAAuBDkDBDjFBDibAABWAABoAABKBDoFBDnbAABWAABoAABKBD3DBD2bBDtRAABcBD1hBDwFAABWBD0ZBDzBAABSAAAAAABkAACCAABoBD7BBD6ZAABSAABkBEDhBECRBEBFBEAjAAEyAAEmAAAAAAAKAAE8BE4jBEjDBEeBBEXJBEOlBELhAACUBENRAACOAACCBEWbBERZAAAuBEThAAGABEVRAACOAACCAABoBEdZBEcbBEbFAAAwAADKAABoAABkBEiZBEhJAAAuAAGaAAGcBE3RBEuZBEnJAAAuBEtFBEsBBErbAAAwAABoAAGaAADKBE2BBE1FBE0JBEzhAAFiAABiAABkAADKAAGcAAAeAAEmAABOAAA-BbxnBQoHBIhbBFAFAABWBFCjAABgBHkLBGXBBFoDBFHhAABiBFdVBFSRBFLdAAAQBFNNAABMBFPZAABSBFRJAABGAABEBFcTBFVJAABGBFXNAAAUBFZZAABSBFbdAADsAABEAAA2BFnNBFgdAAAyBFilAAFwBFkJAABGBFmZAABSAABQAAAmBGCNBFrJAABGBF3TBF2hBFvRAAEWBFxVAAAUBFzZAABSBF1dAAAyAABQAABaBGBhBGARBF7VAACWBF9ZAABSBF_dAAAyAABQAAAMAABaBGWVBGLTBGGdAADsBGIJAABGBGKZAABSAABEBGNZAABSBGVRBGUhBGRJAABGBGTdAAB2AABEAABaAAAMAAAmBG_TBG0VBGnRBGcdAADsBGelAAGCBGgNAAAUBGihAAEWBGmJBGlZAAAcAACmAAEABGvJBGqZAAAcBGslAAGCBGudAADsAACmBGxNAAAUBGzlAAGCAAEABG-NBG3lAAFwBG5dAAAyBG9JBG8ZAAAcAACmAAIQAAAmBHjJBHSDBHNVBHKRBHFlAAAkBHHdAAAQBHJZAAAcAACmBHMhAABiAAA2BHRlBHQNAAFwAAAmAADmBHUZAAAcBHedBHdhBHYNAAAyBHcVBHbRAAB2AAAMAAAmAABaBHilBHhNAAFwAABIAACmAABYBIgTBIbRBH-VBH7DBHqdAAAQBHslAAAkBH0BBHvZAABSBHzJBHyNAACOAAC4AAGiBH6JBH5NBH4ZAAEYAACmAAC4AAAABH9hAAEWAABaBIAhAAEWBIOBBINDBIEdAAGOBIGZAABSBIMJBILNBIKlAADIAADSAAAmAABQAABaBIalBIZDBISdAAGOBIYZBIXJBIWNAAEgAAAmAAAAAAISAABaAADSBIfhBIeDAABiAADeAADUAABCBNDdBKoZBIlBAABSBJ5LBI-NBIpFAAACBIrJAABEBI1DBIwRBIvTAAAgAABYBIyjAAIwBI0hAABiAAG6BI3jAAIwBI9TBI8hBI7RAAD-AACwAABaAABYBJ4VBJZDBJCRAAAQBJKFBJFTAADaBJHjAABsBJJhAABiAAA2BJSJBJNTAABUBJPhAABiBJRjAADiAAA2BJUhAABiBJYTBJXjAADqAAG6AABYBJlJBJcTAABUBJejAADiBJgFAAHCBJkRBJjhAAB2AABaAAAMBJvFBJoTAADaBJqjAABsBJuhBJtRAAB2AACwAACkBJ3RBJyhAAB2BJ2jBJ1TAADqAABYAABaAACwAAAmBKPVBKOTBJ9FAADaBKFRBKADAAAQBKCjAADqBKEhAAB2AABaBKHjAADqBKNJBKMDBKLhAABiAADUAADeAAAAAABCBKnNBKSJAABEBKmFBKVjAABsBKfhBKYDAABiBKeTBKdRBKclAADQAADSAACwAABCBKlDBKkRBKjTAAAMAABCAADUAADWAAAAAAAmBLiFBLDLBKsNAAACBLCVBKvTAADaBK3DBKyRAAAQBK0jAABsBK2hAABiAAA2BK5jAABsBLBJBK8BAAAABLARBK_hAAB2AABqAABmAACMAAAmBLhTBLGVAADaBLIjAABsBLWhBLVlBLMDAABiBLORAADQBLUBBLTJBLSNAADIAAAmAAAcAADYAADSBLgRBLfNBLeJBLbBAADOBLdDAAAMAABqAAAcAAAmAADUAABCBMSDBL9VBLmRAAAQBL2JBL1BBLqhAABiBLwLBLtjAACGBLvTAAG4AAA2BL0TBLzjAADqAADUAABCAAAwBL8TBL5jAADqBL7hAABiAAD0AACMBMRNBMMLBMLBBMCJAADOBMKTBMFRAAAgBMHhAABiBMJjAAIwAAD0AACMAAAwBMQJBMPBAADOAAAwAAAcAAAmBMuJBMtBBMWNAADOBMiLBMhVBMaTAAG4BMgRBMdhAAB2BMfjAACGAABaAAAMAAAmBMsVBMrRBMmhAAB2BMqjBMpTAADqAABCAABaAADeAAAmAAAwBNCRBNBTBM4hBMzVAAB2BM3LBM2NAAD-AAAmAAAcBNAjBM7VAADqBM_LBM-NAAIwAAAmAAAcAABaAACMAAG8BPdVBOglBNNFBNITAAHOBNMNBNLLAAICAABCAAB8BNxDBNQhAABiBNSRAAAkBNsNBNhJBNaLBNXZAAEgBNZBAADIAAAwBNgTBNdZAAEgBNfBAADIAAAwAABCBNnLBNkTAAAUBNmjAAC4AAA2BNrBBNqZAABSAAAcAAAABNwTBNvjAADmAAG-AAB8BOPNBOCLBN1TAAAUBN7JBN4BAADIBN6ZAAEgAAAwBOBRBOABBN_ZAABSAACMAABYAAAMBOKJBOJRBOGBAADIBOIZAAEgAAAwAADeBOOBBONZAABSAAAcAAAABOfRBOeTBOXZBOUjAADmBOWhAAByAABaBOdBBOajAADmBOchAAByAABaAAAwAAB8AAHABPcjBOjFAABsBO7LBOuBBOnJAACGBOpZAABSBOtTBOsNAAAUAABEAACMBO2TBOxNAAAUBO1JBO0ZAADiAAAwAAFWBO6ZBO5JAADiAABYAAAwBPTBBPKDBPJTBPAZAABSBPChAABiBPIJBPHNBPGRAACOAAG2AAAyAAAcAABCBPSRBPRNBPQTBPPhAAA2AAEIAABCAAAyAADeBPbNBPaJBPZTBPYZAAFGAAAwAABCAAAAAAAyAAC8BQnLBPmFBPhjAABsBPllBPkNAAICAAAmAAC8BQIBBP1DBPqhAABiBP0TBPtZAABSBPzJBPwRAAAKBPyjAACGAADEAABQAADsBQHNBP8lBP5JAADIBP7ZAABSAABQBQGhBQFTBQEjBQBJAACGBQDRAAA2AAGGAAC8AADsAAEIAAAmBQmJBQlTBQYDBQNhAABiBQRjBQQZAADiAAAwBQXlBQWNBQVRAAAiAADEAAAmAAC8BQkRBQdjBQcZAADiAAAwBQjlBQiNBQhZAAEgAAAwAAAmAAC8AAGGAADsAAHSAAHUBYwLBVPNBSGbBQtjAABgBRhTBQwVAAAUBRKhBQzRAAEWBRJDBQ-BBQ3ZAAF2BQ5FAAEUBQ7JAAF4BQ9dAAAyAABQBRAFAAEUBRIJBRDZAAAcBRFdAAAyBRHlAAFwAACmAAAGAAAeBRMlAAFwBRgDBRfRBRWBBRRZAABmBRTJAAAKBRVdAAAyAABQBReJBRZZAAAcBRbFAAAMBRddAAAyAACmAAAGAAByAACoBSFFBRsDBRlhAAEUBRrRBRoVAAB-BRqlAAFwAADmAAA2BR6BBRvZAAAwBR5hBR4RBRzVAACWBR1JAAAABR3dAAAyAABQAAAeAAGMBSEJBR9lAAFwBSDhBSAdAAAyBSCZAAAcAAGkAAGMAAAGAADKBTmJBSPZBSKjAADiBSMdAABEBSOlAAEgAAC8BThTBSojBSTVAAAUBSdhBSWRAAA2BScDBSZBAADWBSbFAABaAAAwAAAeBSflAAC4BSnDBSmRBSjBAAAKBSlFAAAMAAAwAAByAACoBTShBS9RBSsVAAAUBS0BBSvDAAAKBSxlAAD8BSzdAAD-AAC8BS8FBS3DAAAMBS5dAAD-BS7lAAD8AAC8AAAwBTRDBTIBBTBFAAAABTDVAAAUBTFdAAHmBTHlAACUAAC8BTQFBTLVAAAUBTNdAAD6BTPlAACyAAC8AAAwAAAeBTaBBTVFAAAABTZDBTYRAAAKAAHWAABaBTgDBTfRBTeFAAAMAAAwAADuAABqBTlBBTkFAAAAAADKAADgBU4TBT_jBTqVAAAUBT-BBT7ZBT0DBTvhAAF2BTxRAAIgBTzlAAC4AAByBT2lAAC4BT6RBT5hAAA2AACoAAAeBT9dAAIwAABQAAAGBUThBUGRBUDdAAD-BUFlAAD8AAC8BUSDBURBBUKZAAF2BUQFBUNVAAAUBUPdAAD6AABQAAEwAAAGAAAeBUtDBUiRBUXFAAAMBUhBBUgZBUbVAAAUBUddAAHgBUflAAHqAAC8AAEwAAAGBUsBBUlVAAAUBUrZBUqFBUpdAABAAADEAAHWAAD0AAAGBU3ZBU2BBU1FBUyVAAAUBU0lAAGYAACoAABaAAAGAAD2BVOZBVNBBVMFBU9jAADkBVHDBVAhAAF2BVGRBVDVAAB-BVFdAABAAADsAAA2BVJlAAGYBVLdAABAAAC8AADKAAAGAACMBYvVBWibBV3TBVUdAADsBVWlAAGCBVyBBVtDBViZBVbhAAF2BVdFAAAwBVfRAABmBVhjAABgAAHWBVsJBVlhAAF4BVnFAAAABVpRAAAKBVrjAABgAAHWAABEBVxhBVwRAAEWAAAeAACeBV2JBV1ZAAAcAADoAAAGBV5jAABgBWhFBWODBV9hAAEUBWNRBWGBBWBZAAAwBWDJAAAABWFdAAGGAABEBWIdAAGGBWMZBWLJAAAcAAAGAADoAAA2BWghBWfRBWYBBWTJAAAABWVZAAAwBWXdAAB2AABEBWadAAB2BWeZBWdJAAAcAAAGAADoAAAeAAGMAADKBXyZBXfdBXKBBW3DBWohAAE-BWwTBWrFAAA0BWtjAADqBWvRAAHKAAHWBW2FBWzjAADkBW1RAAHKAAA2AADKBXBTBW6jAADqBW8FAAA0BXAhBW_RAAB2AAAeAABaBXJFBXEjAADkBXIhBXHRAAB2AAAeAAGMAADKBXeJBXNTAABUBXPjAADiBXXhBXSRAAB2BXWDBXVFAAHwAADKAAAeBXdDBXcFBXbRAAGgAAA2AADKAAGMAAAGBXxFBXoBBXjjAADkBXnlBXmTAAH-AAB8AAC8BXwTBXvJBXsjAADiBXulAAHuAAC8AAAGAAB8AAIaBYoTBYhdBX2jAADqBYIhBYBJBX-DBX7BAAHcBX9FAADyAAAwBYARAAB2AAAeBYHFBYEDAADyBYGRAAB2AAAeAAEwBYaJBYVDBYQBBYNFAAAABYPRAAAKAAHWBYUFBYTRAAAMAADuAAAwBYZBBYYFAAAAAABaAABqBYgDBYfFBYeRAAAMAAD0AAEwAAD2BYnFBYmJBYlBAAAAAADoAABEAAIaBYuBBYtJBYsFAAAAAADKAACMAADgAAAmBbwTBaZVBZEbBY1jAABgBY9hBY4RAAEWBY8FBY7DAAEUAAAeAAB6BZDFBZCDBZBRAAAMAADUAADGAAB6BaYFBZpjBZQBBZJZAADkBZPJBZMNAAEaBZOdAADqAAAyAAAcBZcDBZThAABaBZbZBZaJBZXNAAFGBZZdAADqAAAyAAAGAADMBZoRBZfhAAA2BZnZBZmJBZjNAAFGBZldAADqAAAyAAAGAADMAAAeBaNhBZ-BBZzlBZuZAAH-BZwDAADwBZyRAAByAAAeBZ9dBZ2DAADyBZ8NBZ5JAAEaBZ7RAAB2AAAeAAC4AAC8BaMZBaFDBaCdAADyBaElAADwAAC8BaLRBaIdAAB2BaKlAAByAAC8AAAeAADMBaTBBaSRBaRDAAAMAADGAADUBaXDBaWRAAAMAADUAADGAAB6BbvFBaobBadjAABgBajhBagDAAEUBaiRAAEWAAAeBanDBamRAAAMAADUAADGBbuNBbLDBa4ZBazBBauhAAF2BawjAADkBayRAAAMAADUBa3JBa2dAABEAAHUAAAGBbKJBbBjBbABBa9hAABaBa_dAAFKAAHUAADMBbDRAAAMBbJhBbIBBbHdAAHmAAHUAADMAADUAAAcBbtRBbcjBbVBBbQZAADkBbUJBbTdAAFKAAHUAAAcBbbJBbaZBbZdAABEAAHUAADMAAAGBbslBblJBbgZAAEgBbkBBbjhAAEEAADGAADMBbrZBbqBBbphAAEiAADGAAAGAAAcAADSAAAeAAAmAAB6AABCBi_dBguLBebNBdIlBb3bAAAyBcjFBcQBBb7ZAABABb9HAAACBcHhBcADAACyBcETBcDRAAD8AAAeBcGJAAAAAACMBcJjAAC4BcPTBcODBcNRAAAMAACCAABiAAEmBcSHAAACBciJBcVZAABEBchTBcchBcZRAAD8BcbDAACyAAAeBcgDBcfRAAAMAACCAABiAADgAAAGBctJBcmZAABEBcqHBcpBAADIAAAwBcsjAAC4AABsBdFTBc6RBc3HBcyDAAAgBc0hAAD8Bc2jAAC4AABaBc5jAAC4AABsBc8jAAC4BdEhBdDDBdCBBdBHAAB0AABsAAIkAAIWAACCBdHjAAC4AAEmBeaVBdLTAAAUBdzFBdOHAAACBdgDBdRRAAB-BdZBBdUZAABABdWJAAAABdYbAAAyAACMBdbbAAAyBdfZBdeJAABEAAAGAADgBdqJBdjbAAAyBdphBdmBAAAABdoZAABEAADgAABiBdyBBdxhBdubAAAyBdwZAABAAACMAABiAAAGBeZHBeGRBd_BBd4DAAAQBd6JAADOBd-hBd9jAADcAAEmAAE4BeFJBeCbAAAyBeEZAABEAAAwAABYBeQJBeJBAADOBePDBeMZAABEBeObAAAyAAAwAAAMBeYBBeXDBeUZAABSBeWbAAAyAACMAAAMAABYAADKAAD4BgtVBfYTBfXlBegbAADsBfAFBejHAADaBexBBemZAAA0BeshBepDAADwBerRAAByAAAeBewDBevRAAAMAACCAABiBe3hBe0DAADwBe2RAAByAAAeBe_JBe6ZAABUBe-DBe9RAAAMAACCAABiAAAGBfCjAADmBfWHBfJDBfGRAAAQBfIhAAB0AACCBfPJBfMZAABUBfOBAAG4AAAwBfVBBfURBfThAAByAABaAAIWAAIkAABsAAB4BgMFBf1DBf0lBfhbBfehAAEIBfgRAAGGAACCBfvRBfkHAAAQBfqZBfnBAAHKBfpJAAGgAAAGBfuBBftJAAAAAACMAADgBfzhBfyjAABaAAEmAACCAAB4BgFHBgAJBf5ZAAHCBf7bAABWBf_jBf-lAABwAAB4AAEmBgEjBgDlAABwAAB4AAEmBgLhBgKRBgJlAAByAAB4AAAeAABiBgsHBgVDBgUlBgRRAAAQBgThAAB0AACCAAB4BgrjBgiJBghlBgabAAC8BggRBgdZAAGiBgfhAAByAAE4AAAMAAB4BgqBBgpRBgolBgnhAAByAAE4AAB4AAAMAABYAAEmAADKAAAmBi-TBh1VBhUFBhDlBg0bAADsBg2HAADaBhABBg5ZAAA0Bg9hBg8jAADmAAC6Bg_jAADmAAC6BhCjAADmAAC6BhFHAADaBhNDBhIRAAAMBhMjBhLhAABaAACCAAC6BhThBhSjBhRRAAA2AAAeAAC6AABiBh0jBhXlAADmBhzHBheRBhbDAAAQBhdhAAA2AAH2BhyDBhpBBhoNBhjJAADOBhlZAABSBhnbAADsAAAcAAB4BhrbAADsBhxJBhwNBhvZAABEAAAwAAB4AAAAAADeAAB6AAC6Bi9jBi8lBihFBiMhBh7bAAC8BiFBBh-ZAACmBiAHAABwBiCDAABaBiERAAA2AAAeBiHHAABwBiJDAABaBiLRAAA2AAAeBiOHAABwBigNBiZJBiSZAABEBiUBAAEABiYDBiXRAAAMAACCAABiBifBBieDBidRAAAMAACCAABiAAAGAAAmBi7HBiohBilRAAA2BinDAAB0AADeBi6NBixJBisZAABEBiuBAADIBiwbAAC8AAAwBi5DBi0bAAC8Bi4BBi3ZAABSAAAcAAAAAAH2AAAmAAB6AAD4AAC6AABCBk7VBj4TBj3NBjELAAAUBjYFBjJlBjIbAAGCAACABjXbBjQBBjNJAAEaBjPZAAAwAACIBjSHAABWBjWJBjVZAAEYAAGcAAAGAACABj2jBj1bBjclAADmBjwBBjpDBjkJBjhRAACOBjjHAAGqAAB6BjoZBjnHAABSAAB6AACIBjvHBjsJAAGqBjuZAABSAACIAAB6Bj0ZBjzJAAEYAAAAAAGUAACAAAC6AAA6Bk6LBk5bBkaFBkZNBj-lAAFwBkEBBkBJAAAABkDZAAAwAACIBkODBkHRAAB-BkJHAABWBkNZBkMJAAAcAAAGAAGcBkWhBkRHAABWBkVZBkUJAAAcAAAGAAGcBkYHAABWAABiAAA6Bk0BBkzHBkyNBknDBkglAAFwBkiRAABMBkkJAABGBkmZAABSAACIBkxjBkqlAAC4BksJAABGBkwRBkvZAABSAACIAAAMAAEmAAA6AADKBk4JBk3ZAAAcAABKAABYAABoAABCAABOChcXCE_PBuKnBm9dBlCVAABOBmGTBlFLAABCBlHbAABoBlnFBlOBBlLJAABYBlNZAABKAAAcBlQHAADKBlSNAAA6BleDBlVjAAEmBldlBlcJBlZRAAAMBlbZAACIAABSAABGAAC4BlmlBllRBlkJBljZAACIAABSAABGAABMAAFwBlpNAAA6BmFlBmABBl3DBlwhBlvHAABiAABWBl2HBlzZAAGcBl1JAAAGAAAcAABWBl_RBl-HBl7ZAAGcBl9JAAAGAAAcAABWAAB-BmEJBmDZAACIAAAwAAAAAAFwBmINAAA6Bm8LBmpFBmMjAAC6BmObAACABmolBmVBBmSZAAGUBmUJAAAAAAEYBmdDBmYHAAB6BmcJBmbZAACIAABSAAGqBmjJBmgZAACIBmiHAAB6AABSBmnRBmmHAAB6AAGqAACOAADmBm5lBmsbAACABm0BBmzHBmwJAAAGBmyZAAGcAAEYAABWBm4JBm3ZAACIAAAwAAEaBm7bAACAAAGCAAAUBpPLBnATAABCBoKVBnDjAAC6BnFlAAD4BnhFBnIHAAB6BnchBnLNAAAmBnVJBnODAAH2BnUbBnRBAAAABnTZAAAcAABSAAC8BnbZBnaBBnZbAAAwAAC8AADIAABEBngRBnfDAADeAAB0AAA2Bn3hBn2HBnlNAAAmBntJBnoBAAAGBnqDAABiBnsRAACCAAAMBn1ZBn0BBnxDAABiBnzRAACCAAAMAAEAAABEAABwBoJbBoABBn_HBn-DBn9RAAAeAAA2AABaAABwBoIZBoHHBoGDBoFRAAAeAAA2AABaAABwAACmAAC8BosFBoNjAAC6BorlBoQHAAB6BomRBoTDAADeBodBBocbBoXJAAAABoZNAAB4BobZAAAwAABEAADsBofNAAB4BolJBokZBojbAAAcAADsAABSAADOBoqDBophAAH2AAA2AAAQAADmBo-lBo9HBo2DBoxhAABiBozjAAC6Bo1RAAAeAAA2Bo8RBo5jAAC6Bo7hAACCAABaAAAMAADaBpObBpNHBpEBBpDjAAC6AADmBpMZBpJhBpIjAAC6AADmBpLjAAC6AADmAAA0AADaAADsBrjNBpSVAAAmBqoTBp1FBpWHAADKBpuDBpZjAAEmBpjJBpcBAABYBpeRAAAMBpglAAB4BpihAAE4AAByBpllAAB4BptbBpoRAAAMBpsZBprhAAE4AAByAAGiAAC8BpwlAAB4Bp0RBpzhAACCAAB0AAAQBqNDBp-HBp5hAABiBp7RAAAeBp9lAAB4AAByBqEJBqBjAAEmBqDlAAB4AABwBqMZBqLbBqIjAAEmBqKlAAB4AABwAABWAAHCBqPlAAB4BqjbBqWRBqThAACCBqVjAAEmAABaBqiHBqdZBqaBAADgBqcJAACMAAAABqhBBqgJAAAGAAGgAAHKAAAQBqnhBqmRAACCAAGGAAEIBqqlAAB4BribBrDFBrCjBqvHAABsBq9DBq4JBqzBAAIkBq1RAAIWBq3hAABaAAByBq8ZBq7BAAAwAAG4AABUBrBRBrAhAACCAAB0AAAQAADmBrhHBrUBBrPhBrIJAAAGBrOZBrLDAABiBrNRAACCAAAMAABUBrTDBrSRAAAeAAByAADwBrgZBrbhBrYDAABiBraRAACCAAAMBrfDBreRAAAeAAByAADwAAA0AADaAADsBs3lBrmVAAD4Bs2TBsPFBrqHAADKBr-RBr1JBruBAABYBrwDAAAMBr0ZBrzbAACMAAAyAABSBr9BBr4DAAAMBr8ZBr7bAAAwAAAyAABEAADOBsGBBsBJAABYBsFbBsEZAAAwAABEAAAyBsODBsNJBsKhAAE4BsMjAAEmAADcAADOAAAQBs1HBskDBsbJBsUBAAAGBsWhAABiBsabBsZZAACMAABAAAAyBsjbBsehAABiBsiBBshZAADgAABEAAAAAAAyBs0RBstBBssbBspZAADgBsrJAAAGAABEAAAyBszZBsyJBsxbAACMAAAyAAAAAABAAAB-AAACAAAUBuJbBteFBtVJBs-TBs9jAAEmAAC4BtKRBtJjBtChAACCBtEDAAIWBtGBAAIkBtIHAABsAAB0AAC4BtOHBtNjAABsAAC4BtUDBtThBtSjAABaAAC4AAD8AAAgBtdZBtaHBtZjAABsAAC4BtcBAAAwAADIAABEBtyBBtxHBtiJAAAGBtwZBtlTAADgBtrhBtoDAABiBtqRAACCAAAMBtvRBtuDAAAeAACyAAD8AABEAAACBuIZBuHHBt-hBt9jBt4TAAEmBt6DAABiBt8RAACCAAAMAAC4BuGDBuDTBuCJAACMAAAABuFRAAAeAAD8AACyAAACAABAAAAyB5UHBxNLBuOTAABCBvmVBuRFAAB6BvZbBuUNAAAmBu4DBuXRAAAeBupjBualAADSBuiJBudZAAAcBufBAAAGBuhhAADGAAEiBuoZBulBAADMBunhAADGAAEEAAEgBuxBBusJAAAGBuuZAADMBuwdAAHUAABEBu3ZBu0JAAAcBu2dAAHUAAFKAADkBvMZBu7JAAAcBvFjBvERBu_hAADUBvBBAADMBvDdAAHUAAHmAAAMBvHBAADMBvLhBvKdAAHUAAFKAABaBvSBBvPJAAAGBvRdAAHUAABEBvYhBvXjBvWRAADUAAAMAADkAAF2BvljBvghBvdDAADGBvfRAADUAAAMBvkDBvjRAAAeAAEWAAEUAABgBw8bBvpFAAB6BwZjBv2hBvxBBvuDAADGBvwRAADUAAAMBvzRAADUBv1DAADGAAAMBwGBBv5ZAADMBwBDBv8RAAAeBwAdBv_lAAC8AAByAAB2BwFdBwElAAC8AADwAADyBwSlBwJdAAC8BwRDBwMNAAC4BwQJBwPRAAAeAAB2AAEaAADyBwYZBwXDBwWRAAAeAAByAADwAAH-BwzBBwoDBwdRAAAeBwnhBwgZAADMBwiJAAAGBwmNBwldAAAyAADqAAFGAAA2BwyhBwrZAADMBwtJAAAGBwxNBwwdAAAyAADqAAFGAABaBw7ZBw2JAAAcBw6NBw5dAAAyAADqAAEaAADkBxMjBxFhBxAFAAB6BxCDAADGBxERAADUAAAMBxLRBxIFAAB6BxKDAAAeAAEUAAEWAABgB0vNBxQVAAAmBzebByPZBxaTBxVBAADgBxXJAACMBxZFAADKAAAABxidBxdFAAIaBxfJAABEBxhBAADoAAAAByOjBx9hBxsJBxnDAAD2BxpFAAEwBxrRAAD0AAAMBxyDBxvBAABqBxxFAABaAAAABx4BBx1FAAAwBx3RAADuAAAMBx8FBx7RAAHWAAAKAAAAByFJByAFAAEwByEDByDRAAAeAAB2AADyByJDByIRAAAeAAB2ByNBByMFAAAwAADyAAHcAADqByjdBySFAAIaBycBByVTAAB8ByXJAAAGBybjByalAAC8AAHuAADiByijByflAAC8ByhTAAB8AAH-AADkBy5BBymJAAAGBy4TBy3jBywhByrDAAGMBytFAADKByvRAAA2AAGgBy2RByzDAAAeBy1FAADKAAHwAAB2AADiAABUBzNDBzETBy9FAADKBzDjBzAhAAGMBzCRAAAeAAB2AADkBzMjBzLFBzIhAABaBzKRAAAeAAB2AAA0AADqBzdhBzWTBzRFAADKBzVjBzURAAA2AAHKAADkBzcFBzbjBzaRAAHWAAHKAADqAAA0AAE-B0KTB0JjBziFAADKBz2DBzlhAAGMBznRAAAeBzvBBzudBzrZAADoBztJAAAGAAAcAAB2Bz1JBz0ZBzzdAABEAAB2AAAwAAAAB0IhBz5RAAA2B0BBB0AdBz9ZAADoBz_JAAAGAAAcAAGGB0HZB0GJB0FdAABEAAGGAAAAAAAwAAEUAABgB0udB0tlB0SBB0PJAAAGB0RZAADoAAAcB0YDB0VhAACeB0XRAAAeAAEWB0kZB0bJAABEB0jhB0iFB0hRB0gjAAHWAABgAAAKAAAAAAF4B0shB0rFB0qRB0pjAAHWAABgAABmAAAwAAF2AAGCAADsB35bB2aJB1JTB00ZAACMB02BAAAGB04FAADKB1IjB0_DB0-lB09dAAC8AABAAAGYB1HhB1CRAAA2B1GVB1FdAADsAABAAAB-AAF2AADkB2DjB1whB1XDB1OZAAD2B1QBAAAGB1SFAABaB1WVB1VlAACoAAGYAAAUB1jRB1aBAAAGB1iVB1dZAAD0B1fFAAHWB1hdAADEAABAAAAUB1vFB1mBAAAGB1oZAAEwB1uVB1tdB1slAAC8AAHqAAHgAAAUAAAMB1-RB1zDAAAeB11BAAAGB19ZB14FAAEwB18VB17dAABQAAD6AAAUAAF2B2CdB2BlAAC8AAD8AAD-B2ZVB2GBAAAGB2KZB2JdAABQAAIwB2SDB2RlB2ORAAAeB2QhAACoAAA2AAC4B2YhB2XRB2WlAAByAAC4AAIgAAF2AAAUB3yZB2hTB2eBAADgB2gFAADKAAAAB3bjB2yhB2rBB2mDAABqB2oRAADuB2qFAAAwAAAMB2xFB2uDAABaB2wRAAHWAAAKAAAAB3IRB21DAAAeB2_BB24FAAAwB2-VB29dB28lAAC8AACyAAD6AAAUB3HFB3GVB3FdB3ElAAC8AACUAAHmAAAUAAAAB3aVB3TBB3MFAAAwB3SDB3RdB3QlAAC8AAD8AAD-AAAMB3ZDB3YlB3XdAAC8AAD-AAD8AAAKAAAUB3xVB3ohB3nlB3gDAACoB3iRAAByB3mBB3lFAAAwAAAMAAAKAAC4B3wRB3rDAAAeB3vBB3uFAAAwAABaAADWAAA2AAAUB34jB33dB32lAAC8AAEgAABEAADiB5TjB4gTB39FAADKB4XDB4KBB4BJAAAGB4JlB4EhAAGMB4IdB4HZAAGkAAAcAAAyAAFwB4WZB4NhAAGMB4PRAAAeB4VVB4UJB4TdAABQAAAyAAAAAACWAAAwB4fhB4aRAAA2B4eVB4dlAADmAAFwAAB-AAEUB5SVB45hB44lB4lDAACoB4nRAAByB4xBB4qJAAAGB4wZB4vFB4udAACmAAAyAAAMAAAcB43ZB42JB41dAABQAAAyAAAKAABmAAFwB5RRB48DAAAeB5IBB5HFB5AJAAAGB5GZB5FdB5ElAACmAAFwAAAyAAAcAAEUB5QZB5PFB5OJB5NdAABQAAAyAAF4AAEUAAF2AAEWAAAUAABgCBcbB87dB6iVB5ZLAAHUB6bFB56BB5dJAAHSB5fTAADsB5tDB5iRAAGGB5qjB5llAAC8B5nNAAAmB5pZAAAwAAEgB5sZAAAwAADiB55hB52jB5xlAAC8B5zNAAAmB51RAADEAAAiB54ZAAAwAADiAABiB6ODB59NAAAmB6JlB6AhAAEIB6CTAADsB6EjAAC8B6IJB6HRAAGGAAA2AACGB6NJB6MZAABQAABSAADIB6ahB6RTAADsB6ZZB6UJAABQB6YRB6XjAADEAACGAAAKAABSAABiB6hjB6elAAC8B6gNAAAmAAICAABsB7glB6ljAAC8B7fFB7ILB6xBB6qNAAAyB6sJAAAAB6uTAABCB6wZAAAwAAFGB67DB60RAADeB62NAAAyB64TAABCB66hAAEIAAA2B69TAABCB7HZB7GhB7BJAAAcB7DNAAAyB7FRAAG2AACOAABiAABSB7WBB7PTB7MZAAAwB7OJAABYAADiB7VNB7SJAAFWB7UZAAAwAADiAAAUB7eJB7dZB7aTAACMB7cNAABEAAAUAABSAACGAABsB80FB8RDB70NB7lRAAHAB7nTAAB8B7vZB7qBAAAwB7ujB7thAABaAAByAADmB7zjB7yhAABaAAByAADmB8CLB77JB74BAAAAB76ZAAAcAABSB79RAADeB8BBB8AZAAAwAAEgAADIB8QTB8LJB8GRAAAMB8IBAABYB8KZAACMAABSB8PBB8OZAAAwAAEgAADIAAAUB8zhB8yRB8ZNB8WTAAB8B8YjAAG-AADmB8lJB8gLB8dBAAAAB8fZAAAcAABSB8kTB8jjAAA2AAC4AAAUB8tLB8oTAABCB8sZB8rBAAAwAADIAAEgB8xZB8wBAAAwAADIAAEgAAAkAABiB86TB83NAAB8B85LAABCAAICAAHOB_XZB-eFB9vDB9UJB9BRAAG8B9DTAACMB9NhB9GjAABaB9MVB9JLAAAcB9LNAAAmAAIwAADqB9TVB9QLAAAcB9SNAAAmAAD-AAB2B9WBAAAwB9uNB9jLB9aVAAAmB9cRAADeB9ihB9fjAABaB9hTAABCAADqAAB2B9lVAAAmB9tTB9oRAAAMB9shB9rjAABaAACGAAB2AAG4AADOB-FVB9yNAAAmB94LB91JAAAcB93BAAAwAADOB96BAAAwB-EJB99TAACMB-DRB-ChB-BjAAD0AAIwAABiAAAgAADOB-dRB-OJB-JTAACMB-NjB-MhAAD0AABiAADqB-QBAAAwB-chB-XLB-UTAABCB-WjAADUAADqB-bjB-aTAAA2AAG4AACGAABiAAAQB--LB-hTAABCB-9VB-8jB-vhB-mRAADUB-oNAAAmB-qJAAAcB-uBB-tDAABqAAAMAADOB-xlAADSB-7DB-6RB-1BAADYB-3JAAAcB-5NAAAmAADIAADQAABiAABsAADaB_WNB_BVAAAmB_VTB_ODB_NjB_GJAACMB_MBB_JRAABmB_LhAABqAAB2AAAAAABsB_URB_TjB_ShAAA2AABiAABsAAAQAADaAAACCBbBCAILB_zVB_cNAAAmB_yJB_fFAAAAB_xjB_ohB_jDAADWB_lRAADUB_nTAABCAAAMB_wDB_rTAABCB_tRAACwB_vlAADSAADQAABiAABsAABEB_1TAABCCAHFCAARB__jB_6JAAAAB_8DAADeB_-hAADUAABiAADqCAGDCAFjCAEhAABaAAB2AADqAAAQAADaCBENCALVAAAmCArDCAgJCAXFCAQRAACwCAWhCATjAABaCAVTAABYAADqAAB2CAfTCAejCAbhAACkCAdRAACwAAB2AABsAADaCAqTCApjCAoFCAlRAAAMCAnhAABaAAB2AAHCAADiAABUCBDRCA8FCA1JCA0hCAxTAABYCAzjAAG6AADqAABiCA7TCA6hCA5jAAA2AADiAABiAABUCBCTCBBjCBAhAAA2AABiAABsAADaAAAQCBaFCBZJCBQDCBPjCBKTAABYCBMhAABaCBORAACwAAD-AAIwCBWRCBVjCBUhAAG6AABiAAIwCBYTAABYAAAgAABEAAACAABSCE-FCE9jCCcLCBhTAABCCBnRCBkhAADUCBmDAADeAABiCCFVCCEhCB3BCBslAADSCBuDAABaCB2dCBxZAAISCBzJAAAACB1NAAAmAAEgAAGOCB5DAABaCCDdCCCZCB9JAABQCB_NAAAmCCBlAADSAADIAABSAAGOAAEWCCJDCCIhAABaAAEWCCbdCCalCCTBCCOJAAAACCQNAAC4CCSZAACmAAEYCCZZCCWJAAGiCCYNAAC4AACOAABSAAAkAAAQCDqBCDDTCCgJAABYCCyDCCxZCCodCCllAACmCCnNAABIAAFwCCqhAABaCCwNCCtVAAAmCCvRAAAMAAB2AAAyAAAcCC4VCC1lAADmCC3NAAAmAAFwCC8RCC7hAAA2AABiCDClCDBdCDAZAACmAAAcAAAQAAAkCDPVCDGNAAAmCDOlCDNdCDKJAAIQCDMZAACmAAAcAAAyAAFwCDdRCDWJCDVNCDUlAAEAAAGCAAAUCDcZCDblCDadAACmAADsAAGCAAAcCDpdCDolCDnNCDmhCDjJAAEACDlZAACmAAAcAAEWAAAUAAGCAADsCEaDCEBNCDuVAAAmCD6TCD5ZCDyRAAAMCD0hAABaCD4JCD3dAABEAAB2AABGAABSCEAdCD_JCD-ZAABEAABSAABGAADsCEZJCEOTCEFhAABaCEHRAAAMCENVCEMZCELdAABQAAAyAABSAACWCEQhAABaCEYRCEXVCEWZCEVdAABQAAAyAABSAAAUAAEWAABGCE8hCEnVCEeNAAAmCEmdCEllCEkJCEjZAABQAABSAABGAAFwAAAyCEzRCEqTAAA2CEyJCExNCEwZCEvdAABEAADsAABSAAAUAABGCE7dCE6NCE5ZCE4JAABEAABGAABSAABMAAAQAABiAABgAABWCQTnCJ8dCGrTCGoLCFFNAAA-CFHVAABOCF9HCFKjAAEmCFgDCFNRAAAeCFXZCFQBAAGcCFSFAADKCFUJAABkCFWhAABiAAFiCFfJCFaFAADKCFcBAAGaCFebAABoAAAwAAAuCFmBCFjZAAGcCFlJAAGaAAAuCFuJCFpZAABkCFrbAABoCFtFAADKAAAwCF4lCFxbAABoCF3ZCF2hCF1RAACCAACOAAGAAAAuCF8hCF7RAACCAACOAACUCGZJCGMDCGJBCGChAAE8CGERAAAKCGGFAAAACGIjAAEmAAEyCGLZAABkAABSCGObAABoCGYRCGRhAACCCGXFCGUZAABkCGWBAAAAAABSAABWAABcCGnBCGmZCGhDCGeFAABKCGgbAABoAABWCGjFAABKCGlbAABoAABWAAAuAAAGCGqbAABoAAA8CGtVAABOCJflCIcbCGxjAAC8CHxDCHIhCG9BCG2ZAAEKCG8JCG5NAACUCG7LAAFkAAAUAAAuCG_HAABiCHBFAAEICHHLCHGJCHFNAAAyAAFuAAAGAAB6CHMHCHLRAAAeAAA2CHgNCHbBCHUJCHRLAAAyCHTFAAFWAAB6CHaZCHXFAAAwCHZLAAAyAAB6AAAuCHfJCHeZAABEAABSAAAGCHwFCHpBCHoLCHlJAAAACHnZAAAwAAAuAAAUCHvJCHuLCHtZAAAcAABSAAAUAAAGAAFuCILNCH0LAAAyCIGFCH_BCH4HAAIyCH6JAAFWCH-RCH9ZAAAwAAAuAAAICIBHAAIyCIFJCIEZAABEAABSAAAGCIKRCIJhAACCAABaAAAMCIXRCIOhAACCCIWHCITBCISFAAIyAABaCIVFAAIyAABaAAGICIbHCIaFAAIyAAAMAABcCJeNCJdLCIgjAAC4CJADCIthCIkFAACyCIqBCInZAAEKCIpJAACUAAAuCIsHAABiAABWCIxHCIwRAAAeAAA2CI5ZCI2BCI1FAABAAABWCI4JAABEAAAGCI_BCI-JCI9FAAAAAABWAAAuAABSCJQFCJHBCJEZAABACJGJAAAAAAAuCJNJCJKZAABECJMHAAICAABSCJPHAAICAAAGCJWZCJVRCJUhAACCAABaAAAMCJcBCJbRCJahAACCAABaAAAMAAAwAAA8AAEcCJrLCJqbCJlFCJkjAADAAADmCJpHCJojAADAAADmAAHOAAGCCJ7bCJwFCJvjAADAAADmCJ2DCJ1HCJ0jAADAAADmAAB6CJ6RCJ5hAACCAADwAAAMAAA8CNmHCMXLCMWNCKhVCKClAAD4CKEjAACKCKGFAAAqCKOBCKJJAAAoCKNZCKMbAACaAAC8AAAsCKYhCKXZCKSDAABiCKWJCKVbAAAcAAC8AACqAACmCKgDCKfZCKcTAAAUCKeRAAAeAAA2AACmAABaCLPTCKklAABuCKsDCKnjAAEmCKpRAAAeCKrhAABiAAByCK6BCKvFAADKCK1bCKyJAAGaCK0ZAADgAAAsCK5hCK4RAACCAAGGAAEICLGRCK9hAACCCLFZCLAFAADKCLEbCLDJAAAcAAEOAAEIAAEKCLOZCLJFAADKCLNbCLMJAAAcAAHeAAGGAAHKCLrlCLSFAAICCLaDCLVhAABiCLXjAAC4CLZRAAAeAAA2CLqRCLhZCLejAAC4CLghAACCAABaCLpJCLoBCLljAACGCLnhAACCAABaAAA0AAAsAAAMCMVbCL8RCL7jCLwhAACCCLyDAAAeCL2ZCL1FAABsAADwCL6BCL5JAACGAAAsAAEKAADmCMIZCMHhCMADAABiCMCJAAAcCMGBCMFFAAAwAAAMAAHeAAByCMOBCMNJCMMjAACGAADmAAAsCMUDCMTFCMShAABiAAByAAA0AAHKAADsAAAECNHlCMaVAAD4CNGTCMdFAADKCMzZCMqRCMpbCMihAACCCMkBAADgCMoJCMnNAAFCAAAEAAAAAAA8CMyDCMxbCMujAAEmCMwhAABiAAIAAAA8AAH0CNFBCNEJCM9DCM4hAABiCM6RAAAeCM8jAAEmAAIACNDRCNAhAACCCNCjAAEmAABaAAH0AAAsAAGyAAAOCNljCNKTAAEmCNkVCNdhCNOFAABsCNWZCNVNCNSDAABiCNURAACCAAAMAAAECNcBCNbJCNaNAAAoAAAEAAAsAAGyCNjRCNgFAABsCNiDAAAeAAGsAAFqAAAOAAGuCPgLCPfNCOKlCNrVAAD4CNtTAABuCOJFCN2JCNxBAAAACN1bCN0ZAAAcAABSAADsCOIZCOBDCN6hAACyCN8jAAC4COAbCN_BAAAwAAAGAADsCOHRCOGBCOFbAAAwAADsAAAGAAAQAAAsAADaCOqVCONjAACKCOpFCOWJCORBAAAACOVZCOUbAAAcAAC8AABSCOoZCOhDCOaRAAB-COcTAAAUCOgbCOfBAAAwAAAGAAC8COnhCOmbCOlBAAAwAAAGAAC8AAB0AAAsAABwCPETCO_DCOujAAEmCO-FCO3JCOyBAAAACO0RAAAMCO2hAAE4AAByCO9ZCO6RAAAMCO8hAAE4AAByAAAsAABwCPDRCPChAACCAAB0AAAQCPeFCPdbCPMBCPJJAAAACPLZAAAwAAAsCPWDCPVJCPUjCPRRAAIWCPTZAAAcAABSAADmAAAGCPcRCPbZCPaJAAAcAAAGAABSAAAQAADsAADaAAAECQSFCQRNCQKJCP3TCPmjAAEmCP2lCPpBAAFECP1ZCPsVAAD4CPyRCPvDAAAMCPxbAAFCAAA8CP0bAAFCAAA8AABSAAGuCQJVCP6lAAD4CQChCQBjCP-DAABaCQARAACCAAAIAAGuCQIRCQHDCQGjAAIWAAGuAAB0AAFqAAAOCQQZCQPbCQOBAAAwAAAGAAA8AAAsAAAEAAB6CbzLCYCNCUNJCSibCQZZAAAcCRXBCQcFAAAACQ0HCQfTAAGaCQhVAAAoCQxjCQqDCQlhAADWCQnRAAAeCQpdAAAyAAB2CQsdAAAyCQwhCQvRAAHyAAAMAADyCQzdAAAyAADqCRWjCQ3lAAC4CRHVCRAhCQ7RAADcCQ9TAAAUCQ_DAADWAAAMCRGDCRDTAAAUCRFRAACOAADQAABiCRPDCROTCRLRAAAKCRNhAADWAAByAAHOCRVRCRUhCRTTAAA2AAHOAABiAAAkAABsCShHCR8DCRpFCRcVAAAqCReTAADKCRmjCRhhAABaCRjRAAAeCRldAAAyAAB2CRodAAAyAADqCR7jCRslAAC4CR0VCRvhAAGKCRxTAAAUCRzRAAAeAAEiCR6TCR3RAAAeCR5hAAGMAAByAAH-AADkCSghCSJTCSAVAAAUCSGRCSDjAAA2CSFFAADKAADkCSIdAAAyAAHKCSZjCSSRCSNVAADcCSPFAAHWCSRdAAAyAAA0CSUdAAAyCSYVCSXFAAAqAAAMAAHKCSfFCScVAAAqCSedAAAyAADqAADkAAF2AABSCTmFCTljCSmBAAAACTKhCS1VCSqHAAAqCSsRAADcCSuTAAAUCSwDAABaCS0ZCSzdAABEAAGOAABSCS3DAABaCS9RCS6TAAA2CS8lAAC4AAGCCTFHCTATAADKCTEZCTDdAABEAADsAABmCTJdCTIlAAC4AAAkAAAQCTaDCTTTCTOVAAAUCTQRAAAMCTSlAAC4AAByCTZRCTWVAAB-CTYlAAC4AAGCAAEWCTkZCTjHCTeVAAAqCTgTAADKCTilAAC4AAGCAABiAAF2AABgCUMHCULjCT8hCTzTCTsDAAGMCTuVAAAUCTwRAAA2CTylAAC4AAIMCT5VCT2DAAGKCT4RAADcAAAMCT7lAAC4AAGCCUKDCUHTCUABAAGaCUCVAAAUCUERAAAeCUGlAAC4AAByCUJRAAAeAAEWAAEUAABgAABWCWpHCWoZCV1bCUoBCUTVAACaCUVTAADgCUXdAAAyCUnjCUghCUbDAABqCUdFAAAwCUfRAADuAAAMCUmRCUjDAAAeCUlFAAAwAADyAAB2AADqCU-VCUrFAAAqCU9jCU0hCUvTAAAUCUxRAADcCUzDAAGKAAAMCU2lAAC4CU8DCU5TAAAUCU7RAAAeAAEMAAEOAAIkCVQlCVBjAAC4CVJDCVIFCVFTAADKCVHdAAAyAADqAAIkCVNTCVMFAADKAAIkCVPdAAAyAADqCVkDCVbFCVURAAAeCVahCVXTAADKCVZjAABaAADmAAByCVjjCViTCVfRAAAeCVhhAAGMAAByAAHGAACqCV0hCVtFCVsRCVpTAADKCVrjAAHWAADmAAIKCVzTCVyjCVxRAAA2AAIKAACqAAHGAAEOCWnjCWOhCWDTCV6DAAGMCV8VAAAUCV-RAAA2CWAFAADKCWClAAC4AAIMCWLVCWGDAAGKCWIRAADcCWKFAAAqAAAMCWNlAAC4AAGCCWaTCWRFAADKCWZDCWUVAAAUCWWRAAAeCWYlAAC4AAByAAEUCWmRCWdDAAAeCWlFCWkBCWhVAAAqCWjdAABAAADsAAF-AAEUAAEWAABgAAAuCYBZCXWFCXBDCXABCWvbAAAwCWxdAABACW_jCW0hAABaCW6TCW3VAAAUCW5RAAAMAAB2CW-RCW9VAAB-AADsAAEWAABgAAAGCXVBCXEdAABACXGbAAAwCXQRCXPjCXOhCXLTAAA2CXNVAADcAADsAABiAABgCXUVCXTTAAAUAAGOAAAQAAAGCYAjCX_bCXalAAC4CXuVCXlhCXeRAADcCXgTAAAUCXkBCXjDAABqAAAMAAAGCXtDCXoTAAAUCXsBCXrRAACYAADQAAAGAABiCX4DCX3TCX2BCXzRAABmCX1hAABqAAByAAAGAAHOCX-RCX9hCX8TAAA2AAHOAABiAAAkAABWAABsAAAuCbydCbxlCaejCYHbAAC8CZNTCY0HCYfhCYMDAAGMCYWZCYPBAAGkCYRVAADmCYTRAAA2CYVJAAGiAACOCYYRAAA2CYeJCYbBAAGaCYdFAADKAAAwAAAuCYrZCYiBAAGkCYkJAAGiCYqDCYnRAAAeCYpVAADmAABeAAF-CYtFAADKCYzDCYyBCYxJAAGaAAAuAAAwAAEUCZMFCY_BCY4ZAACmCY8DCY7JAAAAAAAuCY-JAAAAAAAuCZHhCZCVAADmCZEDAABaCZGRAAA2AABcCZLJCZKZAAGiAABSAAAGAABWCadVCZ2hCZjZCZYDCZTBAAEKCZVHAACoCZXFAABaAABWCZgFCZbJAAGiCZdBAACmCZfRAAByAAF8CZiRAAByAAAMCZvHCZmDAACoCZoRAAByCZuBCZtFCZsJAAAAAAAuAAAMAABmCZ1FCZ0BCZzJAAAAAAAuAABSAABWCaKZCaDFCZ6JAAGiCZ8BAACmCaCDCaBHCaARAAAeAAEWAAAGAAF-CaJDCaIRCaHHAAAeAABWAAEWAAEUCaWDCaPHCaORAAAeAAEWCaVBCaUFCaTJAAAAAAAuAABWAABSCacBCabFCaaJAAAAAAAuAAEUAAF2AAEcCbwbCbHTCa6FCanBCakZAAAwCamJAAAAAAAuCazDCaqVAADsCasHAADKCayJCavRAAAMCaxZAAAcAABSAAAGCa1HAADKCa5JCa4ZAAAcAABSAAAGCbCBCbBHCa-JAAGaCbAZAADgAAAuAABsCbGJCbFZAAAcAADkAAIkCbvVCbWDCbPFCbMRAAGGCbOhAAEIAAA2CbVHCbShAACoCbURAAAeAAA2AABsCbqFCbdBCbaJAAAACbcZAAAwAAAuCblJCbgZAAAcCbkhCbjRAAByAAIgAAF2CbphCboRAAByAAIiAAF-CbuhCbtRAAByAAAMAABaAAGEAABgAAB4AAAECeHdCb6lCb5bCb4jAAC8AAC6AAA8CeGjCdHhCdGbCcbFCcITCcBRAAA2CcDHAADKCcFVAADsCcHDAABaAAAkCcaVCcLRAADECcNDAABaCcZNCcUBCcRJAAFWCcTZAAAwAAAuCcYJCcXZAABEAAHsAAAKAAB4AAGQCdFHCcwTCclZCcgRAAA2CciDAAGMCckVAADsAAH4CcnRAAA2CcvBCcuNCcrVAADsCctDAAGMAAH4AAB4AAH6CdEVCczRAADECc9ZCc8DCc7NCc4JAABECc6BAABqAAAAAAB4AAAMCdDBCdCJCdBNAAAoAAB4AAAuAAH6AAGQAAB6AAA8CdtDCdiTCdhbCdQFCdNRAAAMCdPVAADsAAByCdgHCdXZCdURAAAeCdWVAADsAAByCdfNCdeBCdbVAADsCddRAAAeAAByAAH6AAB4AAB6AAA8CdsRCdrVCdmHAAAeCdqbCdpFAAGGAAB6AAA8AAGQAAFqCeFFCdyTCdxHAADKAABiCeERCd9BCd8NCd7bCd4JAAFWCd6ZAAAwAAAuAAA8AAB4CeDJCeCNCeBZAABEAAEkAAB4AAEOAAFqAAGsAAC6ChbNChabCgBZCgAjCfDTCemHCePFAADKCebDCeShAAGMCeUBAADgCeaJCeXVAAEYCeZRAAAeAAB2AAAACelhCeeRAAA2CekVCehJAAEYCejBAADgAAAAAAH0AAH2Ce0DCezFCeqBAAAwCeyJCetVAAEYCevRAAAMCexhAABaAAB2AAAGAAB6Ce-VCe9hCe4JAAEYCe8BCe7FAAAwAAB6AAAGAABiCfCRCfBhAAA2AABiAAAQCf_VCfmhCfTJCfIRAAE2CfODCfLHAAH8CfNFAABaAAB6CfSFCfRHAAHoAAAIAAAMCfdBCfWDAABqCfYFAAAwCfcRCfbHAADuAAB6AAAMCflFCfgDAABaCfkRCfjHAAHWAAAGAAAKAAAACf-RCf1DCfuJCfrFAAFcCftHAAAeAAB6CfwHAAAeCf0BCfzFAAAwAAB6AAAGCf9FCf4BAAAwCf8JCf7HAAHoAABiAAF-AAH2AAHiAAAOAAC6Cg_BCg-JCgbVCgGHAAAoCgajCgRhCgQFCgLTAAEaCgNDAABaCgPRAAFiAAAIAAB6CgZDCgYFCgVTAAEaCgXRAACOAAHiAAB6AABiAAC6Cg9TCgsHCgrjCggFAADKCgmDCgjhAAGMCglRAAAeAAB2CgqRCgphAAA2AAH2AAH0AAC6Cg2DCg1jCg0FCgxhAABaCgzRAAAMAAB2AAB6AAC6Cg8RCg7hCg6jAAA2AAC6AABiAAAQAAAOAAAsChZFChYJChNDChMHChFTAADKChLjChIhAABaChKRAAAeAAHiAAC6AABSChXhChWHChRTAADKChVRChUjAAHWAAC6AAHkAABSAAE-AAAsAAGUAAA8AAAEC9aTC15VCrkRCkXdCimnChjhAAB2ChlbAADsCiFLChoNAAAUChuDChrHAAGWChtFAAAMAABWChwjAADqCiEFCh7BCh0JAAAACh2ZAAA0Ch6lCh5PAAGQAAAuAAEgCiDZCh-JAABUCiCPCiBlAAGQAACUAAGAAABqAABaCilPCiINAAA6CiklCiXBCiQFCiNJAAGeCiPZAAA0AAAcCiWHCiTDAACgCiVjAADmAABaAABWCiZjAADmCifDCicHAACgCieFAAAMAABWCijJCiiZAACIAABqAADWAAFwAAA8CiobAADsCjkLCjJFCisNAAAUCiuDAAAMCiylCixjAADmAABgCi8JCi1BAAAACi5hCi4jAAA2AABgCi7ZAABUAAEkCjChCjBZCjAjAAA2AABgAAEgCjIBCjHHCjGZAAA0AAEgAABiAACUCjjjCjMhAAA2CjiDCjZZCjQNAAAUCjSJAABUCjYHCjVPAAAICjXlAADmAAB4AABWCjhHCjcNAAAUCjePAAAICjglAADmAAB4AABWAAEUAABgCkWjCj9FCjohAAA2CjyBCjrZAAA0CjxJCjuNAAEaCjwlAADmAAFwAAAcCj0DAAAMCj8JCj3lAADmCj7ZCj6NAABEAAFwAAEkAAF4Cj_hAAA2CkVDCkMZCkLHCkEBAAHKCkINCkHJAABEAAAACkKlAADmAAFwAABWCkUBCkTPCkSHCkRJAAAGAAAcAABWAAA8AAAwAAEUAABgCn7NCkaLAAAUCmMPClHjCkehAAA2Ck0HCkhFAAFuCkjDAABcCkllAADmCkzbCkuBCkpJAAAGCkrZAAIYCktnAAGEAAHwCkyZCkxJAAEYAAAAAAEKAAEICk2nAAGEClGDCk5FAAAMClFbClAZCk9JAAEYCk_BAABmAAAAClEBClDJAACOAAHCAABSAABWAABiCljnClKlAAB4ClcFClNDAAAMClVBClQJAAEaClUZClTbAAAwAAC8AAGiClXhAABeClbZClaHAAFuAAB0AAEKCliHClfDAABcClhhAABeAABaAABwCmLbCl6HClvZCloDAABcClqFAAFuClsBAAIYCluJAAEYAAAAClxDAABcCl1BCl0JAAAGAADiCl5hCl4FAAFuAADkAAE-CmKFCmDBCl-DAAAMCmAJAAEaCmCZAAAwAADiCmJZCmGDAAAMCmIJAAEYAACGAABSAABsAABgCnIjCmtFCmeJCmRBAAEaCmThAAA2CmXZCmWbAAEYAAA8CmZDAAAMCmdnCmclAADmAAEKAAE-CmsZCmhhAAA2CmrbCmkDAAAMCmmBAAAwCmqHCmplAADmAAEOAAAGAAA8AAAsCm7ZCm6bCmxJAAEYCmzhAAA2Cm3DCm2BAABmAAAACm5lAADmAAGsAAA8CnHBCnGJCm_hAAA2CnBDAACOCnFbCnElAADmAAGsAAA8AAAsAAGyCn6bCnjZCnWFCnNDAAAMCnPBAAAwCnRJAAEYCnVhCnUlAAByAAGuAADWCniHCnZJAAEYCnhBCncDAABmCnghCnflAAByAAGuAABaAAAAAAB6Cn5JCnwBCnnFAAEaCnpDAACOCnvhCnuHCntlAAByAAGuAAB6AABaCn4FCnzDAAAMCn3hCn2lAAByAAGuAAG0AAGyAAAsAAA8CrjPCp-LCohnCoAlAAGQCoKHCoDDAAAICoFjAAC6CoHFAAB6CoJhAAHiAABaCoUJCoNjAAC6CoTFCoQDAAAMCoShAAHiAAB0AABwCogBCoXjAAC6CofFCoeZCobDAAAMCodbAAAwAAC8AABEAABwAADICpNHCokDAAAICo6jConhAAA2CoxBCoqFAAB6CowbCotJAAAGCovZAADMAABEAAEUCo5ZCo0FAAB6Co4bCo3JAAAcAAHmAAEUAAE-CpMbCpBBCo-JAAAGCpAZAADMAABECpHZCpEJAAAcCpGFAAB6AAFKCpLhCpKFAAB6AADkAAE-AABgCppBCpcFCpRDAAAMCpbhCpUjAAA2CpabCpXJAAAACpZZAAAwAABEAABgAABiCpobCpnjCpghAAA2CpmDCpjJAAAKCplZAABmAABEAABiAABsAABWCp9ZCp2jCpthAAA2Cp1DCpwFAAAMCp0bCpzJAAAcAADOAABWAABiCp8FCp7bCp6JAAAcAADOAABgAABsAABSCqqlCqBjAADmCqpnCqYFCqFDAAAMCqPJCqIBAAHGCqMZCqLbAAHIAAAyCqOhAAByAAIsCqXZCqUBCqTbAAAwAAAyCqWhAAByAADWAABECqoHCqbDAACgCqhBCqeJAAAGCqghAAByAABaCqnZCqmJCqlbAAHIAAAyAAAAAABAAAACAAIwCribCrJZCq8FCq7jCqwDAAAMCq4HCqzBAAAwCq1JAAEwCq3hAAA2AACUCq6hAAA2AAB0AAC4CrIHCrHjCrEDCrBBAABmCrDJAAIqAAAACrGhAAA2AACyAAC4AAACCrhJCrYBCrXjCrUFCrPDAAAMCrRHAAAGCrThAAA2AAB0CrWHAAAGAAACAAC4CrgFCrbDAAAMCrfhCrejAAA2AAC4AAEKAABAAABEAAAyAAAECwCjCsndCronAADqCrqlAADmCsmhCsJNCrubAADsCrwLAAAUCr-FCr3BCr0JAAEaCr2ZAAA0AAAcCr5DAABaCr9JCr8ZAABEAAE0AAFyCsIPCsHHCsEBCsDDAAGIAAIOCsGDAAGIAAIOAABWAAA8CsLbAADsCslLCseFCsVJCsQBAAAACsSDAABaCsUZAABUAAE0CsdPCsYHAAB6CscBCsbDAABaAAAeAADIAAB4CskDCsjHCsiPAADGAAB4AABWAAIOAAFwAACCCudNCtqDCtDPCtAhCstHAAGICsvFAABaCsxLAAAUCs5BCs0JAAGwCs4bCs3ZAABqAAHCAABWCs_ZCs-bCs9JAAEYAAAAAABWAABSCtCnAAGEAACCCtFLAAAUCtTFCtIhAABaCtSbCtNJCtMlAADmAAEoCtRZCtQlAADmAAEoAAAsAAA8CtfZCtebCtXJAAEYCtdBCtahAABqCtclAADmAAEoAAAAAAA8CtpBCtoJCtjhAAGwCtnbCtmlAADmAAEoAAA8AAAsAAGyCuGBCt5FCtuJAAEaCtyPCtxHAAFuAAAeCt4ZCt1LAAAUCt3bAAAwAAA8AAAsCuFbCt8LAAAUCuEPCuDHCuAJAAAGCuCZAAIYAAImAAAeAADeAAFYCucZCuJLAAAUCuVbCuMJAAEYCuUPCuPnAAGECuTHCuSFAAFuAAAAAAAeAACwCubFCuaPCuZHAAFuAAAeAAA8AAFYAACuCwBPCvYDCu5LCuinAAC6Cu4hCulHAADGCuvBCuoFAABaCuubCurJAADWCutZAABqAABEAABWCu3ZCuyFAABaCu2bCu1JAAAcAADOAABWAABSAACCCu_FCu8hAABaCu-lAADmAAEoCvXHCvMJCvDBAAAGCvFlAADmCvLZCvKbCvJhAAD2AAEoAAAyAABACvWZCvVbCvShCvRBAABqAAAACvUlAADmAAEoAAAyAABEAAACCvwBCvlFCvkHCvdJAAAGCvfLAAB6CvjZCvibAAAwAAAyAABEAAAeCvvbCvuLCvtHCvqJAAAGCvsZAADMAABEAAAeAAIoAAFYCwAZCv_JCv6FCv5HCv2LAAB6Cv4bAAEwAAAyAAAeCv-bCv9LAAAcAAIoAAFYAAFIAACuAAAEC0GbCxtFCwGdAADsCxENCwnZCwKLAAAUCwaPCwNHAAFuCwPJAAEYCwXhCwWDCwTnAAEeCwVBAAAwAACGAAAeCwZBAAAwAAHyCwmhCwdBAAAwCwfJAAEYCwlDCwkHCwjlAADwAAGuAAAGAACwAADUCwzBCwqJAAEaCwyPCwtLAAAUCwxlCwwnAAB4AADiAAGiAAAsCxDDCw4PCw3HAAFuAABSCw6LAAAUCxCJCxBhCxAHCw_lAADwAAGuAABSAADUAAAsAACuCxsPCxVBCxMLCxJJAAAACxLZAAAwAABECxUlCxTnCxQJAAHGCxSZAAAwAABEAAIwAAC4CxjDCxeLCxZHAAB6CxdJCxcZAAAcAABSAADOCxihCxhlAADwAAC4AAIuCxrZCxqJCxnLAAAcCxpHAAEwAAAeAAFIAACuAAAECypLCxwdAADsCyMZCxzNAAAUCx1JAAAcCyBBCx6HCx5PAADMAAAECyAnCx_lCx-PAAGQAAAEAABwAABsCyLDCyKPCyJHCyIhCyHnAABiAAFKAAFSAADOAAAEAAFICyaBCyPNAAAUCyZPCyUHCyTJAAAGAABECyYlCyXnAAGQAABsAABwAAAECyoDCynHCyiJCyhhCygnAABiAADkAAFQCymPCylNAAAUAABEAAAsAABSAACuCzrPCysdAADsCzWNCzHDCzCHCy5BCyyJAAAGCy0ZAAIYCy4lCy3nAAB4AADiAAGiCy9ZCy8JAAEYAAAACzBhCzAlAACeAACmAAFQCzGnCzFlAAB4AABwAABsCzPZCzOHCzLJAAEYCzNBAAIYAAAAAAAeCzVBCzUHCzTJAAAGAAImAAAeAACuCzqDCzpHCziBCzhhCzcJAAAGCzgZCzfnAABiAAIwAABEAAIuCzoZCznhCzmnAABiAAIwAAIuAABAAAACAAIoC0FDCzudAADsC0ENCz5ZCz4HCz3hCz0JAAEYCz2nAABiAAC6AADUAAB6C0DBC0CJC0BhC0AHCz_lAACUAAGuAAB6AADUAAAsAAGyAAAEAADeC1mFC09LC08hC07nC0SDC0NNAAAUC0PdAADyC0RPAAH2AAAEC0qBC0hPC0WNAAAUC0YJAAAAC0eZC0bdAAA0C0dHAAB6AAAeC0glAAGQAAEgC0jJAAAAC0pZC0mdAAA0C0oNAAAUAAAEAAAuC0yPC0tNAAAUC0xZC0wHAAB6AAAeAAE0C06ZC05JC02dAABUC04NAAAUAAAEAACwAAE0AABgAAF0C1lhC1knC1jPC1QNC1DDAAEeC1LBC1GJAAEaC1IdAAA6C1KlAAB4AAC8C1PZC1OHAAFuAAAeAAE0C1ilC1TDAADwC1bBC1WJAAHGC1aZC1ZdAAA0AAAyAAAcC1hJC1gZC1fdAACIAAAyAAE0AAFyAAC4AAA8AABgAAF0C14DC1vLC1uhC1tnC1sHAABiAABWAABgAAF0C13PC12HC11nC10hAABiAAF0AABgAABWAAA8AAIOC9ZdC9YlC5vNC3GLC3BnC2APAAA6C2CjAAC4C2ehC2RDC2GFAACyC2MBC2JZAAEKC2LJAACUAAAuC2OHAABiC2QbAAAyAABWC2TRAAD8C2dHC2WFAAICC2aZC2ZbAAAyAAIOC2cbAAAyAAIOAAAeC2gbAAAyC20FC2rZC2kBAABAC2mJAABEC2qDC2pHAAICAAAGAAGAC2zRC2uDAAAMC2yBC2xJAAAAAAAuAABqAAF0C3ARC27ZC26DC25HAAGSAABWAABaC2_HC2-DAAGSAABaAABWAAF0C3DbAAAyC3FjAAC4AABgC4wbC3JjAAC8C31PC3MnAAA6C3iFC3TBC3QZAAAwC3SJAAFWAADiC3VHAAIaC3dDC3cJC3ZRAAAMC3bZAABEAABSAACGC3hJC3gZAABEAABSAACGC30HC3pBC3mZAADoC3oJAAAGAADiC3vDC3uJC3tZAABEAADkAAAAC3zJC3yZAABEAADkAAAAAABsC4VFC38BC35ZAAAwC37JAAFWAAAuC4IDC4HnC4AHAAIyC4GJC4DRAAAMC4FZAABEAABSAAAGAAC6C4QJC4LZAABEC4PhC4ORAAECAAE0AAIIC4UhC4TRAAECAACwAADWC4vnC4ohC4hBC4eDC4bZAAEKC4dJAACUAAAuC4gRAAECAADeC4nHC4kDAABiC4mRAAECAADeAAB6C4uDC4tHC4sRAAI0AADUAAB6AABaAAC6C5uPC4znAAA6C5LBC5KjC47FC44JAAEAC46ZAACmAAAcC5JHC5EhC4_DAACeC5BJAAAGC5DRAAA2AAIOC5GJAAAGC5IZAADoAAAcAABWAABgC5fJC5OZAABEC5eFC5XDC5SRAAAMC5WhC5VHAACeAABSAACCC5dhC5cRC5bjAAA2AABgAAE0AAF2AAAwC5tjC5oDC5nFC5khAABaC5mRAAAMAACCAAAAC5sRC5rhAAA2AAF4AAFyAABgAAA8C7zbC5yjAAC8C6wRC6LnC6KPC53LAACAC6DHC56DAAI0C58FAAIyC6AJC5_hAAECAABaC6ChAAECAABaC6JFC6GDAAAMC6IhAAECAAGKAAAqAAAmC6vLC6eBC6VZC6QDAABmC6SFAAAwC6UhAAECAABaC6dJC6YDAAAKC6aFAAAAC6chAAECAABaAAFMC6oJC6hZAAAcC6nFC6kDAAAMC6mhAAECAAF2AADkC6uFC6rDAAAMC6thAAECAAFgAAFOAACKC7yPC7LnC68HC61FAAIyC63LAACAC67DC66hAABiAADcAAB-C6-LAACAC7KDC7JhC7GBC7DZAAEKC7FFAAEIAAAqC7IFAAEIAAAqAADcAAAeC7fFC7eLC7VBC7QHAAB6C7UDC7ThAAEIAACCAAAeC7XHAAB6C7dDC7cJC7bZAAAcAABSAAAoAAAeAACKC7xHC7oBC7nLC7kJAAAGC7mZAADMAAFMAACKC7wJC7vDC7uLC7tZAAAcAADkAACKAAIWAAFOAABsAAAmC9XLC9WPC8dnC8IHC75jAAC6C8BhC78DAABiC7-RAAGmC8AFAAB6AAIOC8DFAAB6C8HRC8GDAAAIAABaAAF0C8cFC8PBC8MJAAAAC8OZAAGUAAFMC8XRC8ShAAGmC8WZC8VJAACIAAAoAABSC8bZC8aJAACIAAAoAABSAABWC9BFC8gHAAB6C8yBC8xjC8qDC8lhAABaC8nJAAAAC8pRAAAMAACCC8wRC8tZAACmC8vJAAAAAAFMAAAeAABgC86DC81RAAAMC85hC84jAABaAABgAACCC9AhC8_RC8-jAAA2AABgAAAeAABiC9VjC9UHC9JDC9GhAADGC9IRAAAIAACCC9PZC9ORC9NhAAA2AAEUAAIOC9TRC9ShAAA2AAEUAAIOAABWAABgAAAmAACsAAAWAAASDJcVDJbbDEmLDBVFC-wdC-HnC9ijAADAC9kHAAIyC96DC9nNAAAyC9zZC9qBAAAwC9sJAAAcC9ylC9vhAAEIC9xPAACAAAAGAACSC95lC92hAAEIC94RAAGGAAA2AACSC-GhC99PAACAC-DBC-AJAAAAC-CZAAAwAAAuC-FRAAB2AAAeAAGMC-vjC-KNAAAyC-MlAAC8C-ghC-PDAABaC-ZZC-SBAAAwC-UJAAAcC-YHC-XPAAB6AAB4AADIC-fJC-cBAAAAC-eRAADEAAE0AAEgC-kDC-jRAAGGAACCC-uHC-pBC-oPAAB6AAB4C-tZC-sJAAAcAACUAAEkAABiAAEmDAIZC_hjC_YNC_BhC-2DAABaC-4JAAAcC-6RAADcC_AHC-9PAAB6C-_BAAAwAACwAAAeC_DJAAAcC_PHC_GnAABsC_ORC_JBAAAwC_LDAAB-C_NPAAB6AAF-AACCC_VDC_SRAAB-C_UlAAC4AAEoC_XlAAC4AAB0C_gPC_bHAAB6C_dBAAAwC_fJAAAcAADOAAAEC_jBAAAwC_lJAAAcC_3PC_oHAAB6C_whC_vNC_ulC_tnAAB4AAEmAACSAADOC_2DC_1RC_0NAAB-AADOAAA2AAGMDAHNDAADC_7RAAB-C__hC_-lAACyAACSAAA2DAGhDAFRDAElAAByAACSAACwAACkAAAEDAmBDALJAAAADAlPDAkNDAfjDAWhDARDAABaDATRAADcDAVHAAB6AAAeDAYnAAC6DAeRDAbDAAB-DAdHAAB6AABiAACCDAjlDAinAAB4AAEmAACSAABEAAAsDA-DDA9HDAqPAAB6DA8NDAznDAuhAABiDAwlAAICDAyRAAB-AAEoDA7JDA6jDA3hAABaDA5RAAB-AACCAAEmAAAsAAAEAABSDBMhDBLRDBKHDBDPAAB6DBJNDBGjAADcDBInAACEAAEmAAAEAABSAACuDBUnDBTlDBSjDBRHAABsAABSAACiAAEKAAE-DDZjDCCdDBZnAADADBthDBcNAAAyDBelAAC8DBoBDBlDDBiZAABqDBkJAADWAAEgDBnRAADEAAAMDBsJDBrZAAAcAAEuAAFEDBvlAAC8DCBDDCARDBzNAAAyDB5ZDB2BAAHKDB4JAAAcAAFEDB_BDB-PDB9HAADCAADKAAB4AAEuAACCAAC2DCqZDChNDCShDCHRAADcDCRDDCKBAABqDCQHDCNPAADGDCPJAAAcAABYAADKAAAMDCUlAAC4DCgDDCfRDCYBAACYDCeHDCbPAABcDCdJAAAcAABYAADKAAEoAAC2DCpPDCoHDClBAADMDCnJAAAcAAC-AADKAAAEDDYBDDDPDDCHDC3hDCwDAADGDCyJAAAGDC2NDC1RAADcAAAMAABEDC5nAAC6DDBDDDARDC9NAABcDC_JAAAGAABEAACCAAE4AADKDDXJDDWNDDLhDDIDAADWDDKRAADcAAAMDDRDDDORAACODDQlAAC4AAEoDDVHDDUlAAC4AAC2AADKAAAEAAAsAAC0DEXBDEWHDEBDDEAnDDjdDDgRAAGWDDihAABiAAA2DDvPDDmhAABiDDuRDDpNAABcDDrJAAAGDDtZAADMAABEAAA2DD3JDDyhAABiDD2RDD1NAACOAAAEAAA2DD_ZDD6hAABiDD-RDD9NAACYAAAEAAA2AAAsAAEmDEVRDEUhDETnDEGdAAB2DEKPDEJlAAByAACSDEOJDENNAACQAAAEDESZDERlAAByAACSAAAsAAEmAABaAAAMAADKDElZDEaJAAAcDEklDEjnDEiPDEfNAAB4DEhdAACAAAC-AABYAAEmAACSAAEuDHOFDG1jDFQdDErnAADADEtlAAC8DFPNDFAhDExRAADEDE5ZDE0BAAAwDE2JAABEDE4DAABaAAAKDE7DAABaDE_BDE-JAAFWAAEsAAE0DFORDFDDAAGGDFJBDFIHDFHPAAIaAABCAABiDFNJDFMZAABEAAEkAAE6AACCAAAaDG0NDGDZDFohDFVDAABaDFfRDFYJAAE2DFePDFbHAAEyDFdBAAAwAAGaAABCDFnHDFiBAAAwDFmJDFlPAAEwAABCAAAKAAAeDGCPDFzJDFsHAAEwDFulAAFsDFyDDFxRAAFcAAEoAAB0DF1BAAAwDF9DDF8HDF5RAABcDF7nAABsAACCAAGaDGBHDGAnAABsAAE8AAGaAABCDGzJDGYBDGXPDGOhDGJRAAFiDGLDAABaDGNHAAAGAAAeDGQnAAIkDGWRDGTDAACODGVHAAAGAABiAACCAABCDGkDDGjHDGchAABaDGiPDGfRAABcDGhnAABsAACCAABCAABSDGyRDGrhDGqHDGpPAAEyAABCAABSDGxnDGwlDGvHAABsAABSAAEKAAE-AACuAAEsAAAYDHNlDHMnDHLPDHIdDG7HAAIyDHBhDG-RAAByDHADAAEIAAAeDHHDDHENAAA6DHGRAAGGAAA2AAGMDHKNAAB4AAAYAABCAAEmAACSDIwBDILlDIKPDHrnDHodDHdhDHWRAAByDHcDDHZZAAEKDHbJAAF-AAEsAAAMDHnHDHgNAAA6DHijAAC8DHmDDHlRAACgAAA2AABaAADKDHqNAAB4AAAYDIJjDHudAAC8DIINDH5JDH2DDHzhAACUDH1HAAAGAADKDH4HAAAGAADKDIHZDIAhDH9DAABqDH_RAAByAAAMDIGDDIFHDIERAABcAACCAADKAAE4AABkAAAYAAEmAABCDIvNDIujDIlhDIkPDIZRDISdAADEDIYHDIVJAAAGDIXZAAEqAAEsAADKDIjDDIcZAABqDIiJDIfnAAF-DIhHAAAGAADKAAEsAAAMAABCDItDDIsRDIrPDIqHAABcAADKAABCAAEoAAC2AACSAAAaDJaZDJZJDJOjDJJNDJIPDI3dAABEDI_hDI6RAAE2DI-DDI9HAAD2AADKAAAMDJBlAAFsDJHDDJGRDJFHAABcAADKAAEoAAC2AABCDJNdDJMlAAC8AAAaAAAYDJYlDJXnDJWPDJTNAAB4DJVdAACIAAAYAABCAAEmAACSAAAAAAEuAAA4DJ2lDJ1dDJqNDJpbDJiLAAAyDJoPDJlnAAA6DJnjAAC8AAEmAABCAAA4DJ0bDJtjAAC8DJznDJyLDJxPAACAAAAmAAAUAAEmAAA4AAASAAAW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1060
