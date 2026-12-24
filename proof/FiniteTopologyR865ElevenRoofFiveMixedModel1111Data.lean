module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1111

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1344, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 132, 136, 144, 257, 258, 260, 264, 272, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [65], [66], [132], [260], [68], [257], [258], [136], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24636, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨387, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨787258, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨858, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨25402, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279354, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨25866, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨13824, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3132, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨12336, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100490, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨165040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨645, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨590217, ⟨[(0,6), (4,6), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1205, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨197811, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨590604, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199738, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨559621, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166969, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165171, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1386, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨21818, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307840, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221242, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨475194, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217098, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨983098, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨100617, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨284160, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨20492, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨92, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨198924, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨328835, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨163929, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591462, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591075, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166028, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166096, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨178400, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨611072, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176233, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨12396, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨184714, ⟨[(1,6), (4,6), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨188858, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨536656, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨209002, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨166409, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨13445, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨2261, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨22661, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198250, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨222730, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14565, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨26805, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨984586, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨309456, ⟨[(2,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨297184, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨733194, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295600, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨23600, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨313861, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99562, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197251, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨307205, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨539136, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557141, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298069, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨577541, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨296453, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨26192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨534028, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223411, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (0,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219267, ⟨[(0,6), (1,6), (0,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26124, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211171, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨557776, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578176, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨312016, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨557708, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨536588, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨394373, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14944, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨664709, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨25813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656613, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21733, ⟨[(0,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558304, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨185568, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656742, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨313603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393324, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨197996, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨591164, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1644, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨558268, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346243, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165100, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨164611, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨280144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296195, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨22112, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656009, ⟨[(0,6), (4,6), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656138, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2390, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨21258, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410378, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99637, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15440, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨100693, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨99510, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨100566, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393961, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨21129, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410249, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295017, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨15372, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨99077, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨533641, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346630, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25737, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21689, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656569, ⟨[(0,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197081, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨196997, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨664838, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨25942, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164230, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨189648, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164314, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨184329, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188473, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99689, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨589910, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557526, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610310, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨577926, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (4,9), (0,10), (4,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295350, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨558435, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294965, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨557450, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566531, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨307289, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨340736, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340058, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨307971, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨327786, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨342284, ⟨[(2,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨344457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340611, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨339974, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨13033, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨307590, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨340357, ⟨[(0,6), (2,6), (0,8), (1,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨309388, ⟨[(2,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨98950, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨13162, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411781, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411910, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99161, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨99034, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨278588, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨25273, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219392, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210176, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨13574, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨22790, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394502, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨166227, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨198867, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨296537, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329306, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨26934, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165481, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨189961, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344844, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565301, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨565936, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨311948, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598832, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨610947, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨598707, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨590547, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578307, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨566067, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨557907, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598070, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592390, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211296, ⟨[(3,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨223536, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14694, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨328117, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨344533, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311690, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bh4TAyTnAKUjAEbHAAGFAAA-AAIXAABAAB2VAALlAAEGAANbAAEMAA_PAAQBAAFEAASfAABsAAqDAAfJAAWNAAECAAYRAAFGAAcdAAbZAAEKAADWAAeLAAAWAAACAApZAAidAAEKAAoNAAlRAAFGAAnhAAEuAAGqAADcAADWAA0JAAzhAAuRAACwAAydAAxZAAEKAADWAAEmAABIAA-ZAA3dAAEKAA9RAA8LAA7hAACwAABIAAGWAAEmAADWABXRABCDAAFGABEhAACwABSBABHfAAA2ABNJABKNAAECABMLAAAWAADEABRZABQdAAEKAABaAAGyABWdABVZAAEKAAGyAAE0ABndABaZAAEKABifABdBAAA2ABhDABghAAEuAAG4AAAMABmDABlhAAEuAABOAAG2ABrBABqfAAA2AABaAB1DABwJABvhAAEuAAGqAB0LABzhAAEuAAGqAAC-AAAMAEIdACdJAB6NAAECACcLAB9lAABwAB_ZAAEKACBbAAFuACPBACIDACFPAAFEACHfAAA2AABuACKPAAFEACORACNfAAA2AABuAAHUACXDACWPACTRAAFGACVfAABsAADWAACyACbPACafAABsAADWAACyAACoACfZAAEKADLBACsDACjPAAFEAClfAAA2ACrlACohAADIACqRAAFGAABOAABuADCLAC5NACwlAAAGACybAAACAC0PAAFEAC4RAC3fAAA2AABuAAHUAC7PAAFEAC9fAAA2ADBRADAhAACwAAFWAAFIADKRADFPAAFEADHfAAA2ADJhAACwAAFUAAAyADrDADiLADZNADQlAAAGADSbAAACADYPADVRAAFGADXfAABsAADWAACyADbRAAFGADdhAAEuADhPADgfAABsAAFSAAC0ADqPADlRAAFGADnfAABsADphAAEuAAFOAAA4AD_LAD2NADvbAAACADxlAAAGAD1PAD0fAABsAADWAACyAD-PAD9RAD6fAABsAD8hAACwAABIAAFIAAC0AEHPAEGRAEDfAABsAEFhAACwAABIAAAyAAA4AEQJAELNAAECAEPLAEOlAABwAAAoAACoAEalAEZbAEUZAAEAAEYLAEXNAAAEAABmAADOAAAiAAAoAEdXAABAAHnVAEglAAEGAEibAAEMAFQFAE1PAEmfAABsAEoBAAAuAEuhAErRAACwAEtDAAAwAAAcAE0dAEzDAEyRAAAaAAB4AABIAAFgAFBRAE4hAACwAE6DAAAaAFAdAE_fAE-BAAB0AAAkAAAqAADIAFLdAFKDAFFhAAAwAFJfAFIBAAB0AAAkAABOAAAcAFPfAFOBAAB0AAAkAABaAGidAFTZAAEKAF5JAFmPAFXfAABsAFfhAFaRAACwAFeBAFdDAADUAAAcAADWAFlDAFkBAFjRAAAMAAGsAADWAAGyAFwRAFphAACwAFvfAFuBAFtDAAE4AAGyAAAkAAG6AF4fAF3DAF2BAF1hAABIAAGsAAAkAAAcAAG6AGhNAGOfAGFhAF-PAABsAGARAACwAGEBAGDDAABIAAAcAAAkAGNDAGIPAABsAGMBAGLRAAE4AAGsAAAkAAGyAGYhAGXBAGSRAACwAGWDAGVPAADUAAG6AAAcAADWAGgBAGfDAGePAGdRAAAMAAGsAAG6AAGyAADWAACAAHCJAGzPAGmfAABsAGshAGpLAAAWAGrNAAECAAACAGyDAGxBAGwRAAAMAAGqAAFgAADIAG5RAG2LAAAWAG4NAAECAAACAHBfAHAhAG_BAG-DAABIAAAcAAAkAAGqAABaAHmLAHXfAHORAHHPAABsAHNBAHKDAAE4AHMhAACwAADIAAAkAHWDAHRPAABsAHVBAHUhAABIAAGqAAAkAAAcAHlBAHkPAHfDAHchAADUAHeRAAAMAAGqAHjRAHihAACwAADIAAAcAABaAAFgAAAAAJ_dAJQNAHrJAAECAIlLAHulAAAGAIMPAH_RAHyfAABsAH0hAACwAH2bAAACAH8FAH5BAAAuAH7DAAAaAABIAH-ZAAEKAAFkAIBfAABsAILDAIKhAIFFAAAwAIHbAAACAIJZAAEKAAFkAAB2AAAcAIaRAIPhAACwAIZBAIYfAITFAAB0AIVbAAACAIXZAAEKAAFkAABuAAAkAIkBAIjfAIebAAACAIgFAAB0AIiZAAEKAAFkAABuAAAkAJPFAIoZAAEKAI8PAIzRAIsBAAAuAIuDAAAaAIwfAABsAIyhAACwAABIAI1BAAAuAI7DAI4hAAAwAI6fAABsAAB4AAAcAJGRAJFBAJAfAAB0AJCDAAAaAJEhAACwAAAqAAAkAJOBAJJfAAB0AJNhAJMDAAAwAAAcAABOAAAkAAAgAJ-LAJTZAAEKAJ5FAJmPAJXfAABsAJfRAJahAACwAJcBAAAuAJeDAAAaAABIAJlDAJihAAAwAJkBAAAuAAB4AAAcAJwRAJphAACwAJvBAJsfAAB0AJuDAAAaAAAqAAAkAJ4BAJzfAAB0AJ3hAJ2DAAAwAAAcAABOAAAkAJ9JAJ8bAAFuAAFkAACAAACoAKTlAKSbAKHJAKELAABwAKGNAAECAACoAKPFAKKZAAEAAKOLAKNNAAAEAABmAADOAKRZAAEAAAB-AAAiAAAoAcGFANbHAKyVAKZbAADqAKblAADsAKnJAKeNAACAAKgXAABeAKiLAAAWAKmdAKlZAAB-AAEAAAACAKpXAABeAKxLAKsNAAEwAKwdAKvZAAB-AAEAAAEEAABwAK0XAABeANKdAK3ZAAB-ALfJAK-lAK7LAAAIAK9NAACAAACoALANAACAALQPALLRALEfAAD-ALGDAAAaALIBAAAuALKhAAA8AABIALPbALOLAAAAAACoAAEAALefALZhALUDAAEuALWBAAA2ALYRAAA8AAAMALdbALcLAAAAAACoAAEAAABuAMhhAL6fALrlALkPAAD-ALmBAAA2ALoDAADIALqRAAA8AAAMALtPAAD-AL5LAL4bALxBAAA2ALzDAAEuAL1NAAACAL3RAAA8AAAMAAEAAABwAMSlAMHLAL-NAAAGAMARAAA8AMCDAADIAMGBAMFPAAAuAACQAAHaAMJRAAA8AMLDAADIAMRNAMQBAMPPAAAuAAAsAABQAACoAMgLAMfbAMWNAAACAMePAMZRAAA8AMbBAAAuAMdDAAEuAAFAAABuAAEAAABwAM5LAMoNAMllAAAGAMnbAAACAAEAAM4RAMxPAMsfAAD-AMuBAAAuAMwDAAAaAABIAM3fAM0BAAA2AM2DAAAaAAHcAACQAAHOANJRANCPAM9fAAD-AM_BAAAuANBDAAAaAABIANIfANFBAAA2ANHDAAAaAAA6AAAsAAEkANalANRJANOLAAAIANQNAACAAACoANZbANUZAAEIANYLANXNAAAEAABmAADOAAAiAAAoATTJAPENANfXAACiAOfdANoLANjlAAAGANlbAAACANnZAABmAAEAANqZAABmAN6RANthAACYANzfANwBAADaANyPAAD2AAAkAN1DAAAaAN5PAN4BAAAuAABIAAAqAOOPAN9fAAD2AOHVAOAlAAE6AOCBAAAuAOGDAOFbAADmAAEAAAAcAOLhAOKDAAGIAAAcAONBAAAuAAB4AOeBAORfAADaAOZVAOUlAAE6AOYDAOXbAADmAAEAAAAcAOdhAOcDAAGIAAAcAABOAAAkAOlhAOiDAAGIAOkRAACYAAAcAO_lAOsfAOpPAAD2AOrBAADaAAAkAO6DAOvRAAAaAO5BAOyVAAE8AO4bAO1LAAAEAO3PAAAuAABOAAAiAAB4AO-BAO9PAAAuAAAqAABIAPDRAPCDAAAaAADIAAGqAQuLAPhXAPIbAAEWAPKlAAEYAPgZAPNdAABiAPPVAAAWAPVBAPSfAABEAPUPAAAuAABuAPbDAPaPAPZfAABKAAFgAAFsAPfPAPefAABKAAFgAAFsAAEAAPjVAAAWAP9lAPqhAPnRAAGmAPpDAAGSAAAcAPwfAPtPAADMAPvBAAGWAAAkAP4RAPzDAAAaAP3BAP2PAAAuAAAqAABIAP8BAP7PAAAuAABOAAB4AQtdAQaRAQRPAQCDAAAaAQIfAQFZAAD4AQHbAAHsAAEAAQKBAAAuAQQhAQNZAACWAQPbAAHwAAEAAABIAQZBAQYfAQVZAADiAQXbAAHqAAEAAABuAAAkAQkPAQjhAQiDAQfZAAGMAQhbAAH-AAEAAAAcAAB2AQshAQrDAQoZAAGMAQqbAAH-AAEAAAAcAAB2AAAoASUXAR7dAQyZAABiARQlAQ1VAAAoAQ7hAQ4DAAFqAQ6RAABSAABWARBfAQ-BAABEARAPAABKAADeARLBARIDARFRAAAaARHPAAAuAABOARKPAAAuAADSARPDARORAAAaAAGGAABIARmfARbhARUBAABEARWPAABKARYRAABSARaDAAIAAAAMARlbAReVAAAiARgBAABEARkDARjPAABKAADeAAGoAAEAARyhARxBARqRAABSARsDAAIAARwVARvbAAAiAAEAAABWAAFiAR6BAR5DAR2RAAAaAR4PAAAuAABOAAGoAAFiASTlAR-VAAByASSbASBZAADYASHfASEBAABEASGPAABKAADeASNDASMBASLPAAAuAAEgAAGCASRPASQBAAAuAAGCAAEgAAACAAAGATSVAS9lAScfASZBAADkASbPAABuAAAkASihASfRAAB2AShDAAB6AAAcASwZASrBASmPAAAuASqDASpRAAAaAABOAAAqASvDASuRAAAaAAB4AABIAS4DASzRAAAaAS3BAS2PAAAuAABOAAB4AS8BAS7PAAAuAAAqAABIATRdATMfATFZATCBAADiATEPAAD4AAAkATLbATIBAADoATKPAAD8AAAkAAEAATQBATPPAAAuAADEAAFiAAAGAACoAXRXAVIdATXZAABiAUhlATaVAAAoAT4hATlfATeBAABEATgPAABKATiDAAFqATkRAABSAAAMATnDAAFqATxLATqNAAAGATsRAABSATwBATvPAAAuAAGAAACGATzRAABSAT3BAT2PAAAuAAAsAABQAUOLAT7NAAAGAUFfAT-BAABEAUAPAABKAUERAUDDAAAaAACmAAF0AUNBAUMDAUJRAAAaAULPAAAuAABOAACmAACGAUYfAURBAABEAUTPAABKAUXRAUWDAAAaAAA6AAEkAUgRAUbDAAAaAUfBAUePAAAuAAAsAABIAAEkAVHbAUkVAAAiAVGLAUnNAAACAU5fAUyhAUrBAABEAUtDAAIAAUvPAABKAUxRAABSAAAMAU0BAABEAU4DAU3RAAAaAAB2AACmAVBhAU8DAAIAAVABAU_PAAAuAABuAACGAVFBAVEPAAAuAABuAACGAABwAAEAAWolAVLVAAByAV5fAVahAVPPAABKAVRBAABEAVZbAVUZAADYAVYLAVXNAAAEAABmAAFwAAFsAVoLAVdNAAAKAVnZAVgBAABEAViPAABKAVmDAVlRAAAaAAF0AACmAABmAVyZAVrbAADYAVxDAVuBAABEAVwPAABKAAFsAABgAV4DAV1BAABEAV3PAABKAAFwAABoAWPLAV8NAAAKAWGDAWFBAWARAAAaAWCPAAAuAWEhAAIAAABOAACGAWOBAWJPAAAuAWNRAWMhAABSAACmAAGAAACGAWZDAWUBAWTPAAAuAAAsAWYZAWXbAADYAAGEAAGCAWjRAWchAABSAWiBAWhNAWgPAAAuAAAsAACmAABIAWnPAWmBAAAuAABQAAAsAXQLAXPNAWsbAAAEAXAhAW3fAWwDAAIAAWyRAABSAW0PAABKAW2BAABEAAAMAW5VAACoAW_BAW8DAAIAAW-PAAAuAABuAAFgAXODAXJBAXEPAAAuAXGRAAAaAXIVAACoAAB2AXLVAACoAXNRAAAaAAB2AADIAAEEAABwAafdAZwNAX7LAXWbAAACAXYlAAAGAX6ZAXpPAXcfAAD4AXeBAAAuAXkRAXhhAACWAXjDAAAaAABIAXoDAXnhAAGMAAB4AAAcAXzRAXshAACWAXyBAXvfAADiAXxDAAAaAAAqAAAkAX5DAX2hAAGMAX4VAAFCAAB2AAAcAAEAAYfZAYCfAX_BAADiAYBPAAD4AAAkAYUVAYHhAYGlAAB8AABwAYPBAYKPAAAuAYODAYNRAAAaAABOAAAqAYTDAYSRAAAaAAB4AABIAYahAYXDAAGMAYZRAACWAAAcAYePAYdBAAAuAABMAAAsAZHRAY0BAYjDAAAaAYzbAYsVAYnfAADoAYphAACUAYrPAAAuAAAqAYuPAAAuAYyfAYxhAAFmAABCAAAsAAAmAZGPAZFlAY-VAY5hAAB2AY7fAABuAY9DAAAaAABIAZADAAAaAZEfAZDhAABOAABCAABMAABwAAAkAZfVAZUPAZTlAZMfAABuAZOBAAAuAZSDAZRhAAB6AAB4AAAcAABwAZeBAZdlAZYfAADkAZcDAZbhAAB6AABOAAAcAABwAAAkAZvhAZoBAZjPAAAuAZnfAZmDAABIAAAcAAAsAZufAZtDAZsPAAG8AAAkAAAcAABMAAEkAaafAaVhAZ4ZAZ1BAADiAZ3PAAD4AAAkAaGVAZ_BAZ8RAAFmAZ-DAABIAAAcAaFPAaCRAABOAaEDAAG8AAAcAAAkAaULAaNBAaKDAABIAaMRAAFmAAAcAaTPAaQDAAG8AaSRAABOAAAcAAAkAACoAaZDAaYRAAAaAAHOAACmAaePAadBAAAuAACGAACQAb1lAbAVAanhAakRAAB2AamDAAB6AAAcAatfAaqBAADkAasPAABuAAAkAa5DAawRAAAaAa4NAa3BAa0LAAAKAa2PAAAuAABOAAB4AAHOAa_BAa-NAa9PAAAuAAAqAACmAABIAbgLAbDNAAAKAbXRAbOPAbNZAbMbAbJBAAAuAbLfAABcAACGAAAiAABmAbWBAbVfAbUZAbTbAADWAAAiAABmAACQAAAkAbfhAbeDAbdbAbcZAAGyAABmAAAiAAAcAAHOAb0ZAbzbAbuBAbpDAbmPAAAuAbofAADWAAAsAbthAbsRAAGeAAAcAABCAbyfAbxPAABcAAAkAABMAAAiAADOAcFLAcENAcDVAb-hAb7RAACIAb9DAACKAAAcAcCDAcBRAAAaAAGqAADIAAAoAAEEAABwApsJAfjNAdwlAcLLAAAKAcNVAAE8AczhAcQRAACYAccPAcTfAAD2AcbBAcWDAAH2AcYXAACiAcaHAAFeAAAcAAB0AcqDAcfHAAEuAchXAACiAcpBAcmZAclfAABIAACOAcofAABIAACOAAAkAcsXAACiAcyHAcxBAcwfAAA2AAF8AAAMAAAcAdbfAc2PAAD2AdIZAc5XAACiAdBBAc8HAAA2AdADAc_RAAH8AACCAAAwAdHRAdGHAdFDAAAQAAAwAAAkAAF2AdSBAdLHAAA2AdNXAACiAdRRAdQDAAH8AAAwAACCAdUXAACiAdaRAdZHAdYDAAAQAAAwAAAkAAF2AddXAACiAdnHAdmBAdlDAdiRAAAQAdkPAAFeAABOAAAwAAB0AdvRAduBAdtDAdsPAAAMAACOAAAwAAB0AACCAfIbAdzXAACiAeldAd2VAADmAeQPAeFRAd6LAAACAd8ZAABmAd-fAAD2AeEBAeBDAAAMAeDhAACYAAAwAAB0AeHLAAACAePDAeOhAeLBAAH2AeNfAAD2AAB0AAB2AAHYAecRAeTLAAACAebBAeafAeXDAAH8AeZhAACYAAAwAABuAAEOAekBAejfAeiDAehhAABIAAB2AAHYAABuAAEOAe1RAeuPAetHAeqfAAD2AesBAAFeAAB0AAE-Ae0BAezHAeyfAAA2AABaAAE-AAHAAe_PAe-HAe9VAe6fAAD2Ae8BAAFeAAB0AAAoAAE-AfHDAfGBAfFhAfEHAAEuAAE-AAGqAAHAAAHCAfiZAfLdAABmAfNXAACiAfhHAfgVAfVPAfSBAAFeAfUfAAD2AAB0AfbRAfYDAAAQAfahAACYAAAwAffBAfefAAA2AABaAAHAAAAiAAE-AAEAAjRLAgOXAfnbAAEWAfplAAEYAgNZAfsdAABiAgMHAf_fAf4hAfxPAABKAfzBAAA2Af1DAAEuAf3RAABSAAAMAf6PAABKAf8BAAA2Af-VAAAWAAEOAgLBAgCPAAAkAgIRAgFDAAAcAgHVAAAWAABuAgKVAAAWAABuAAB0AAE-AAEAAh0RAgzlAgShAAGmAgyDAgVHAAAOAglfAgYPAADMAgkBAgbVAAAWAghZAgebAAAmAggdAABGAAAiAgjbAAH6AAFkAAAkAgtZAgoVAAAWAgsBAgrPAAAMAACOAAB0AgxBAgwPAAAMAACOAAB0AAAwAhTbAhGPAg3fAAHsAhFBAhAHAg7VAAAWAg9hAAA0Ag_dAAHMAAAoAhChAAHwAhEDAAAMAAAwAAB0AhIVAAAWAhSdAhRBAhQfAhNDAAH6AhPhAAHwAAAwAABuAAEOAAAoAhvdAhuZAhfPAhcBAhZDAAAMAhbhAACWAAAwAhefAAD4AAB0AhlHAhiDAAFKAhkhAACWAAAwAhtfAhsBAhpDAAH4AhrhAACWAAAwAAAkAACOAAEAAhzHAhyVAAAWAAAiAAE-Ai2PAh3VAAAWAijlAiCZAh7fAADMAiBBAh-dAABGAiAbAAAmAAAiAAB0AiYHAiFfAADMAiPDAiIhAAEuAiObAiNBAiMdAAHMAAHQAAB0AAHSAiXhAiWbAiVBAiUdAAHMAAHWAAB0AAHUAAAwAiibAibfAADMAihhAigBAifDAAH0AAAcAAB0AACCAAFkAi1dAi0DAizhAisBAipZAAHyAirbAAH0AAEAAiyfAivZAAD4AixbAAHsAAEAAAB0AAB2AAHYAAAoAjKDAi_hAi6HAAEuAi-BAi9fAABIAACOAAAkAjJBAjCVAAAWAjIlAjHHAjGfAAA2AABOAACCAAB2AAF2AjQBAjPHAjOfAAA2AAF8AAAcAAAMAnNHAlOXAkldAjWZAABiAj8lAjZVAAAoAjphAjcRAABSAjeDAADIAjkfAjhBAAA2AjjPAABKAAAMAjoBAjnPAAAkAAF8AAB0AjzfAjsPAABKAjuBAAA2AjyRAjxDAAAcAAAwAAF2Aj7BAj6DAj3RAAAcAj5PAAAkAABOAAAwAAB0AkQBAj_PAAAkAkHhAkCRAABSAkEDAAEuAkGfAAA2AAF8AkPDAkKRAAAcAkOVAkNbAAAiAAEAAAB2AAAwAkcDAkTRAAAcAkVhAAEuAkbPAkabAkZVAAAiAAB2AAEAAAF2AkkhAkfRAABSAkjVAkibAAAiAAEAAAHYAAAwAlNbAksPAkpfAABKAkrBAAAkAAB0AkyRAkvhAABSAkxDAAAcAAAwAlEBAk1fAAA2Ak9VAk8DAk5ZAAAeAk7hAAEuAABOAAF8AlDlAlCDAlBZAADYAAEgAAF8AAAGAlMDAlJVAlIhAAEuAAF2AlLhAAEuAAF2AAAMAAACAmsdAmrVAmCfAllPAlUBAAA2AlWZAAD4AleDAlZRAAGYAlbbAAD8AldhAAEuAAICAlgbAAD8AlkhAljRAABOAAIGAAAwAlzDAluRAlplAABUAlrZAAFKAltbAAAYAAEAAlwBAAA2AlyhAAEuAAF2Al1BAAA2Al7ZAl6RAl5hAACWAAAwAAAMAmBbAmARAl_hAACUAAAwAAAMAAC8AmWhAmLRAmGlAAB2AmIbAACUAmKZAACWAAEAAmNDAAEuAmVPAmUBAmRbAAFoAmTZAAFaAAIGAAB0AAF8AmqBAmhPAmabAAFoAmcZAAFaAmgDAmfRAAAMAAICAAAwAmpRAmoDAmlZAAFKAmnbAAAYAACSAAAwAABOAAB0AACoAnMlAnLVAnKbAm1RAmyhAAB2Am0DAABUAAAwAm7PAm4fAABuAm6BAAFoAAB0AnFBAnCDAm_hAAEuAnBZAAAeAAHQAnEZAAAeAAHWAnJDAnIhAAEuAAF2AAAMAAACAACoAAAGAprlAocVAnRXAAByAn3ZAnkRAnVhAAB2AndfAnYPAABuAncBAnbDAAFAAAAwAAAkAnjBAniDAnhPAAAMAACOAAAwAAB0AnuPAnnfAABuAnthAnsBAnrDAACEAAAcAAB0AACCAn2fAn1BAn0DAnzhAABIAACCAAAcAAAkAACOAoLRAoKbAn7hAAB2AoDfAn-PAABuAoCBAoBDAAFAAAAwAAAkAoJBAoIDAoHPAAAMAACOAAAwAAB0AACcAobhAoUPAoTDAoQfAABuAoSBAACEAAB0AAAcAoaBAoZDAoYfAABIAACOAAAcAAAkAACCApqXApDZAowPAohfAABKAophAokRAABSAomdAABiAoobAADYAAACAovDAouBAotRAAAMAAEqAAB0AAAwAo6RAozhAABSAo5fAo2dAABiAo4bAADYAAACAAE2ApCBApBDApAfAo_hAABIAAEqAAE2AABWAADeAppdApWRApHhAABSApPfApKPAABKApOBApNDAAEmAAAwAADeApVBApUDApTPAAAMAAE2AAAwAAB0ApgPApZfAABKApfhApeBApdDAAE0AABWAAB0AAEqApohApnBApmDAplfAABIAAE2AABWAADeAAEqAAB-AACoAAEoAvIlAr7XApwVAAByAqkHAqFfAp0PAABKAp2BAAA2AqELAp5NAAAKAp_RAp8hAABSAp-DAAAcAAAwAqDDAqChAAEuAAF2AAAMAAA4AqThAqIRAABSAqKDAAEuAqSLAqNNAAAKAqRPAqQBAAAkAAB0AAF8AAAyAqfLAqWNAAAKAqeBAqZPAAAkAqdRAqcDAAAcAAAwAABOAAB0AqjPAqiBAAAkAAB0AAAsAr6NAqnLAAAKArTZAq-PAqrfAABKAq3hAquRAABSAq2BAq1DAqydAABiAq0bAADYAAAAAAAyAAB0Aq9DAq8BAq7RAAAMAAEkAAB0AAAwArKRArBhAABSArJBArIDArFdAABiArHbAADYAAAAAAAwAAA4ArSDArRBArQfArPhAABIAAEkAAAsAAA4AAAyAr5dArmRArXhAABSArfPArafAABKAreBArdDAAAMAAAwAAB0ArlBArkDArjfAAEmAAAsAAAwAAA4ArwPArpfAABKArvDAruhArtBAAE0AAB0AAEkAAAyAr4BAr3DAr2hAr1fAABIAAAsAAEkAAAyAAA4AAB-AACAAuFHAswVAsDRAsADAABUAsChAAB2AAAwAsjNAsGLAAAKAsWPAsJfAABuAsVBAsMbAAFoAsQdAsPZAAB8AAAmAsUDAsThAACEAAIEAAHiAAB0AseBAsZfAAA2AsdDAschAAEuAABOAAF8AsiDAshhAAEuAAF2AAAMAsrPAsmfAABuAsqDAsphAAEuAAHOAAFIAsvBAsufAAA2AACQAAC0AtcLAszNAAAKAtHBAs-DAs3hAAEuAs5fAAA2As9RAs8PAAAMAACQAAHOAtGRAtBfAAA2AtFPAtEhAAA0AAAwAACQAAFIAtbPAtQDAtLhAAEuAtPRAtOfAAGYAAB0AAHOAtaRAtZfAtWZAtVhAABOAAAwAtYhAABOAAAwAAB0AAFIAAC0AuARAt7PAtudAtlfAtiDAAGYAtkhAABOAAAwAtphAtoBAAA0AAB0AttBAtsDAAAMAAAwAAB0At6ZAt5bAtyfAABcAt0hAAGeAt4BAt3DAAAMAAAwAAB0AAAiAADOAt_BAt-fAAA2AAAsAAA4AuEDAuDhAAEuAAEkAAAyAvHNAuILAAAKAvGVAujRAuMhAAB2AucfAuVZAuQPAABuAuUBAuTDAAFAAAAwAAAkAubDAuYBAAFAAuaPAABuAAAkAAAwAuiBAuhDAugPAAAMAACOAAAwAAB0Au5PAuuZAunfAABuAuthAusBAurDAACEAAAcAAB0AACCAu4dAuxfAABuAu3hAu2BAu1DAACEAAAcAAB0AACCAAB-AvFDAvEBAvDhAvAZAu_fAABIAACOAvCfAABIAACOAACCAAAkAAAcAAAgAACAAxQdAxPLAv4NAvNbAAACAv3ZAvQVAAFCAvkPAvbRAvUfAAD4AvaBAvXhAACWAvZDAAAMAAAwAAB0AvdfAAD4AvjDAviBAvhhAAHyAAB2AAB0AAHYAvuRAvnhAACWAvtBAvsDAvrfAAH4AABuAAAwAAEOAv2BAv1fAv0DAvzhAABIAAB2AAHYAABuAAEOAAEAAwmXAv7ZAABiAwlHAwQBAv_PAAAkAwHhAwCRAABSAwEDAAEuAwGfAAA2AAF8AwPDAwKRAAAcAwOVAwNbAAAiAAEAAAB2AAAwAwcDAwTRAAAcAwVhAAEuAwbPAwabAwZVAAAiAAB2AAEAAAF2AwkhAwfRAABSAwjVAwibAAAiAAEAAAHYAAAwAACAAxOHAw7BAwyDAwvPAwsRAAAMAwuhAAEuAAHOAwxfAAA2AACQAw6RAw3PAw2hAAA0AAAwAw5fAAA2AACQAAFIAxNfAxMPAxHRAxAZAAD4AxGbAxDDAAGYAxFhAABOAAAwAAEAAxLDAxKhAAEuAAHOAAFIAAC0AAB0AACAAABwAySLAyRNAx0XAxzHAxWVAACoAxmRAxdPAxaBAAAkAxcfAABKAAB0AxfbAAAEAxlBAxihAABSAxkDAAAcAAAwAAEOAxuPAxpbAAAEAxtDAxshAAEuAAB2AAHYAxyBAxxfAAA2AABuAAEOAAE-AyQHAyPVAyCPAx9RAx6BAADeAx8fAAEeAAB0Ax_BAADeAyBfAAEeAAB0AyIRAyHBAyGfAAA2AABaAAHAAyOBAyNDAyMhAAEuAAGqAAHCAAHAAAAoAAE-AAEEAABwBR_HA_edA4flA0AFAyZXAABeAzJVAycjAAEGAzAJAyfLAAAWAyhNAACAAyjZAAB8Ay3hAyufAynBAADkAypDAAB6AyrPAABuAytRAAB2AAAMAywDAAB6Ay2PAyzRAAB2Ay1bAADyAAAEAABKAy9fAy6BAADkAy8bAADyAAAEAy_bAADyAAAEAzCZAAB8AzINAzFLAAAGAzHbAADyAAAmAAECAzRLAzMJAAHIAzOjAAE-AzQNAAAGAAECAz_NAzUjAAE-AzWJAACAAzuRAzhPAzaBAAAuAzcDAAAaAzefAAHuAzghAAHoAABIAztfAzkhAAHoAzmZAAB-AzsbAzpBAAFgAzrDAAAaAAA6AAAmAAAsAz-hAz3fAzyBAAFgAz0DAADIAz2PAAHuAAAMAz9PAz6BAAAuAz8DAADIAABQAAAsAABSAACoA1MjA0DVAAEGA0FXAAIOA0rNA0IJAAEEA0KLAAAGA0eRA0XPA0ODAAFMA0QBAAFcA0SfAABsA0WbA0VhAACwAABIAAHqA0ZDAAFMA0dfA0cBAAFgAAA4AABKA0mPA0hBAAFcA0lhA0kDAADIAAAyAABSA0qfA0pBAAFgAAA4AABKA1LLA0uJAABwA0-RA03PA0yDAAFMA00BAAFcA02fAABsAADaA05DAAFMA09fA08BAAFgAAC0AABKA1GPA1BBAAFcA1FhA1EDAADIAAFIAABSA1KfA1JBAAFgAAC0AABKAACoA2oNA1zVA1QJAAE6A1SLAAAGA1ybA1VXAAAiA1XZAAAeA1nfA1ihA1bBAAFgA1dRAAB2A1fDAADIA1hPAABuAAAMA1mRA1lDAAAYAAAwAABSA1thA1sPA1rBAAFsAAB0AABKA1xPA1wBAAFsAAB0AABKAAFuA11LAAAGA2PJA18RA15DAAAQA17hAAGgAAAwA2CPA1_fAAD6A2BBAAFeAAB0A2KhA2FDAADIA2JfA2IBAAFgAAAMAAF8A2OfA2NBAAFgAAF2AABOA2jRA2ePA2XBA2UDAAAMA2WhAAGuAAAwA2dfA2aDAAIMA2chAABOAAAwAAB0A2ifA2hBAAFgAAA4AAAsA2nhA2mDAADIAAAyAAEkA3gVA2rXAAAoA3fJA2uLAAAWA3IhA27fA2yPAABuA20DAADIA22ZAAB8A24BAAFgA26RAAB2AAAMA3HPA3GBA2_DAACEA3BZAAB8A3DRAAB2A3FbAAFsAAAEAAB0AABKA3WfA3LZAAB8A3VRA3UDA3PBAAFAA3RPAABuA3TbAAAYAAAEAAAwAABSA3ePA3dBA3aZAAB8A3cbAAFsAAAEAAB0AABKAAECA4eJA4LLA3oRA3lDAAAUA3nhAAGmAAAwA32PA3xbA3sZAAAmA3uBAAHMA3wfAADMAAB0A31hA30DAADIAAF4AACUA4GbA4BfA36ZAAAmA38BAAFgA4AhA3_DAADIAAAMAAF2A4FhA4EDAADIAAF8AABOA4KhA4JDAADIAAF4AACUA4ZRA4UPA4TXA4QBAAAkA4SfAABaAAB0AACoA4YBA4XfAAFgAAEeAAEaA4dhA4cDAADIAAEiAACIAAECA79XA4iFAABeA5oJA4lNAACiA5nLA4oVAAAWA4qbAADKA5ERA43PA4uDAAAcA4wZAABiA42hA4zfAABOA41BAAAkAADWAAGyA4_jA4-fA47BAACuA49ZAABiAACyAABuA5DBA5CZAABiAAEAAAEOA5WPA5VhA5ODA5JjAACsA5LBAAAkA5NZAABiAAEAA5UjA5RBAAAkA5TfAABsAAFAAAF4AAB2A5mfA5fjA5ehA5bBAACuA5dDAACsAAAMAAB2A5lhA5kBA5jDAABIAAF4AAEOAAB2AABuAAAKA7UjA5rZAABiA6nbA5uVAAAiA6KfA57hA5yBAACuA50PAABsA52DAACsA56LA55RAACwAAAMAAA4A59BAACuA6FLA6CDA6BRAAAcAAB2A6EPAABsAACEA6JDA6IRAAAcAAB2AAGSA6YhA6NDAACsA6VLA6UPA6RBAAAkA6TNAAACAADaAABuA6XRAACwAAAyA6iLA6hPA6cBAAAkA6gDA6fNAAACAADaAABIAABuA6mDA6lRAAAcAAB2AAGSA7TLA6-fA6zhA6sBAACuA6uDAACsA6wPAABsA6yRAACwAAAMA61BAACuA69DA64RAAAcA68VA67NAACoAACkAAB2AAGyA7IDA7HBA7CPAAAkA7GVA7FNAACoAACkAABuAADWA7SBA7LPAAAkA7RRA7QVA7PNAACoAACkAABuAAG2AADWAAAmA78LA7ZVA7YNAACoAAECA7rRA7kBA7dDAAAcA7fZAABiA7jbA7iNAAACAAECAAEAA7mZAABiA7qbA7pNAAACAAECAAEAA7vbA7uNAAACAAECA77DA70PA7zZAABiAAEAA76BA75hA74fAABIAABuAAB2AAEOAAF4AABwA_dVA-WNA8nLA8CbAAACA8EZAAFCA8GFAAEwA8mjA8ZfA8ShA8LBAAHkA8NDAAC4A8PPAABsA8RRAACwAAAMA8UBAAHkA8YRA8XDAABWAAGyAABSA8hhA8cDAAC4A8gPA8fBAADeAADWAABKA8lPA8kBAADeAADWAABKAAEAA9LJA8qbAADmA8sZAABmA8uFAACAA9KjA8_fA86hA8zBAACGA81DAACmA83PAABsA85RAACwAAAMA8-RA89DAAAQAAGyAABSA9FhA9EPA9DBAAFeAADWAABKA9JPA9IBAAFeAADWAABKAAEAA9tbA9OFAADyA9sjA9fhA9SDAAC6A9afA9VBAAHmA9XRAACwA9ZPAABsAAAMA9ePA9dBAAFsAAGWAABKA9nfA9iBAAHmA9mRA9lDAAAYAAGSAABSA9rPA9qBAAFsAAGWAABKAABwA-VjA9yFA9xZAAB-AAAmA-GfA9_hA9-ZA93DAABoA95PAABsA97BAAGCA99RAACwAAAMAAAmA-FDA-ERA-DZAAFKAAAmAABSAAGSA-UBA-NhA-MPA-LZAAFaAAAmAABKA-TDA-SPA-RRAAAMAABSAABKAAGSAAGWAABwA-6bA-ZFAADyA-dJA-cLAAAWAAAKA-5jA-sDA-lBA-iPAAFsA-kfAAHmAABKA-nRAAAYA-rfA-qhAAC6AABSAADaA-0fA-vBAAHmA-zRA-yhAACwAAGIAAFIA-4PA-3BAAFsAADaAABKAAECA_cLA-9JAAAWA_bZA_AFAAB-A_ajA_PDA_IBA_FPAAFaA_HfAAGCAABKA_KRAAFKA_OfA_NPAABsAAC0AADaA_VfA_SPAABsA_UBAAGCAAC0A_ZPA_YBAAFaAADaAABKAAECAACkAAAEAAByBLsNBDLXA_iFAABeBBsjA_lJAACiBAdLA_oVAACoBAAfA_rBAACuA_tPAABsA_3DA_whAACsA_yRAAAcA_2bA_1lAAHKAAB2AACUA__RA_6hAACwA_-ZA_9lAAHKAACEAAGMAAAMBAShBADDAACsBAFRAACwBANBBAIPAAAkBAMZBALbAAEQAAD8AAGOBARZBAQbAAEQAAGaAADiBAUlAAHKBAcRBAXDAAAcBAbBBAaPAAAkAABuAABIAAB2BA_fBAohBAhRAACwBAjPAABsBAlBAACuBAnDAACsAAAMBA0DBArBAACuBAtPAABsBAzVBAwlAAEGBAyRAAAcAAIIAAA4BA-lBA3VAAEGBA9bBA6PAABsBA8BAACuAAA4AAH-AAGSBBbBBBIDBBDPAAAkBBFRAAAcBBHhAACsAABOBBUhBBLRAACwBBNPAAAkBBTVBBSZBBRlAAEGAAGQAAGOAAAyBBalBBXVAAEGBBZPAAAkAAFUAAGSBBrlBBeVAAEGBBqbBBlhBBiRAACwBBkDAACsAAAyBBpDBBoRAAAcAAFOAABIAAHqAAGWBBuJAACiBCYLBCXZBByVAACoBB0bAAEQBCIPBB_DBB4BAAAkBB-fBB7hAAAqBB9RAAAcAACUAAB0BCHRBCCBAAAkBCGfBCFhAABOAAAwAAB0AAF4BCWBBCVfBCQDBCNhAABIBCPRAAAcAACUBCURBCThAAB4AAAwAAF4AAD8AAESAAEKBDKZBC3BBCoDBCdPAAAkBCfRAAAcBCjVBCibAAAeAAFuBCnfBCmhAABIAAEkAAAsBC2hBCvRBCubBCtlAAGeAABwAAFuBC1VBCyPAAAkBC0bAAAeAAFuAAAyAAAwBDJfBC8VBC7bAAAeAAFuBDIPBDDRBDAhAABOBDCDAAAcAAAwBDHDBDGhAAAqAAEkAAAyAAA4AAB0AAEKBItVBEwLBDPFAAEwBD_jBDmhBDTDAAC4BDbfBDWBAAHkBDYRAACwBDaPAABsAAAMBDdRAACwBDlPBDgBAADeBDkZBDjlAAEGAAEmAADiAABKBD0fBDpBAAHkBDrPAABsBDzRBDuDAABWBDyZBDxlAAEGAAE0AAC2AABSBD-PBD3BAADeBD9ZBD8RBD7DAABWAABIAABSAADiAABKBEvZBESPBEDBAADeBENhBEMfBEHlAABuBEJDAADSBELRAABOAAHCAAB0BERDBEQRAABWAABSAAAwBEeRBEVDAABWBEdfBEchBEZlAAB2BEbBAAGGAAHAAAAwAABKBEufBEthBEolBEjJAAAWBElBAAFiBEnDAAGoAAAMBEsBBErDAABIAAHCAAHAAABSAABKAAEKBGIlBEzjAAEGBFlhBFMfBE_BBE4DAABIBE6JAAHeBE-ZBE9bAAAeAAFuAAEKBFLZBFCbAAAeBFKJBFFDAAHgBFHPAABuBFJRAAB2AAAMAAFuAAEKBFYFBFPDAAB6BFXPBFWZBFTbAAAeBFVJAACAAAFuAAEKAABKBFkZBFbbAAAeBFjJBFeDAAHgBFiPBFhBAAFeAAB0AABKAAFuAAEKBGHZBF0fBFpbAAAeBFzJBFsBAAHeBFyRBFvDAAAQBFxFAACAAAAwAABSAAFuBF-FBF9RBF4DAAAaBF8BBF7PAAAuAABKAABIAABSBGGRBGFDBGEBBGDPAAAMAABKAAB0AAAwAABSAAEKBHYJBGzRBGePBGNBAAFeBGPDAAAQBGVjBGShAACwBGUfAABsAABIBGXFAACABGdZBGcfBGbhAABOAAAwAAB0AAEKBGyfBGnjBGiDAAAQBGkBAACGBGmhAACwAAE0BGpFAACABGxZBGwBBGtDAAAQBGvhAAHEAAAwAAHAAAEKAABKBHXhBHGPBG3BAAFeBG5FAACABG_fBG8jAABsBG-DAAHGAAHCBHFZBHEDBHDjAACmAAB0AAEmAADiBHWfBHNjBHKBAACGBHMDAACmAAAMBHPFAACABHVZBHUBBHTDAABIAAHCAAHAAAEKAABKAABSBIsjBIFhBHwfBHdRAACwBHvZBHgPAABsBHoBBHjDAABIBHlFAAB0BHnbAAAeAAHiBHuDBHrFAAAwBHtbAAAeAAC-AAAMAABGBIEPBH5FBH0RAACwBH2BAAAuBH4DAAAwAAEmBIDBBICZBH9RAACwBH_DAADUBIBbAAAeAAHiAABGAAGWAABKBIrRBIYFBIRPBIKBAAAuBIMDAAAaBIQZBIPfAABsAABIAABGBIXfBIUDAAAaBIWBAAB0AAE0AABKBIqZBIjfBIiDBIdBAAE4BIfPAABsBIhbAAAeAAC-AAGSBIpBBIoPBInDAAAMAAGSAABKAAGWAABGAABSAABwBLrlBLqbBKzZBJWLBIzJAAAmBI1jAAEABI3FAACcBJJfBJChBI7BAAFiBI9RAAGeBI_DAAGoBJBPAABcAAAMBJEBAAFiBJIRBJHDAAG-AAAwAABSBJRhBJMDAAGoBJQPBJPBAAG0AAB0AABKBJVPBJUBAAG0AAB0AABKBKIfBJrBBJiRBJbDAAGkBJdhAAGeBJfFAADWBJhjAAEAAAAwBJkJAAGcBJmFAADWBJqhBJpDAABIAAAyAABSBJtPAABcBJ_RBJwhAAGeBJ4FBJzDAAAaBJ1JAACABJ3jAAEAAAA6BJ-JBJ7DAAAQBJ9jAAEAAAAwAAA4BKHhBKGDBKDFAAGyBKFJAAGiAAA4AAAMAABSBKghBKLjAAEABKfPBKWBBKPDAAGwBKRFAAAuBKTJAAFeBKVRAAGeAAAyBKeFBKZDAAGyBKbJAACABKdRAAGeAABQAAB0AABKBKyPBKxRBKqBBKlDAAAMBKnFAAAuBKpjAAEAAAAwBKwDBKtFAAAaBKvjAAEAAAB0AABIAABSAABKBLpjBK6FBK3JAACABK5LAAEoAADOBLUPBLBJBK-BAAFeBLAfAABsAADiBLLRBLEfAABsBLKBBLHDAAAMBLJLAAFYAADOAADiBLTDBLSLBLPBAAFYBLRfAABsAADiAADOAAHWBLgRBLfBBLefBLZJAACGBLbDAAE4BLdLAAFiAADOAABKAAC2BLoDBLnfBLmBBLlhAABIAABSAAC2AABKAAHWAAEKAAAiAAAoBPiXBODjBLwFAABeBNaLBMnJBL0VAAAWBMKfBL_hBL4PAABsBL6RAACwBL8BAACuBL-DAACsAAAMBMBlAABwBMJRBMEDAAAcBMGBAACuBMIPAABsAACEAAB2BMchBMNRAACwBMPDAACsBMXBBMSPAAAkBMWZBMVbAAAmAAD8AAGOBMbZBMabAAAmAAGaAADiBMelAABwBMmRBMhDAAAcBMlBBMkPAAAkAABuAABIAAB2BNHfBMyhBMrRAACwBMtPAABsBMvBAACuBMxDAACsAAAMBNGZBM1PAABsBNFDBM4RAAAcBM-VBM7lAAEGBM9BAACuAAIKBNABAACuBNEbBNDlAAEAAAB2AACUAAGIAABmBNZBBNQDBNLPAAAkBNNRAAAcBNPhAACsAABOBNYZBNTPAAAkBNXRBNWhAACwAAGIAAGKAABmAADaBOCbBOBlBNeZAAEABNwfBNnhBNiPAABsBNkBAACuBNmVAAEGAAEcBNvDBNqBAACuBNsVAAEGBNuPAABsAAEcAAGMBOABBN5DBN0PAAAkBN2RAAAcBN4VAAEGAAEeBN_hBN8RAACwBN-PAAAkAAGOAAGMAADiAAAGAAACBPhJBO4LBOHFAABeBO3ZBOKVAAAWBOgRBOVPBOOBAAAkBOUfBORhAABOBOTDAAAcAAAwAAB0BOXbAAAmBOfBBOefBObhAAB4BOdDAAAcAAAwAAD8AAESBOsPBOjbAAAmBOrDBOqhBOnfAAAqBOpBAAAkAAB0AACUAAF4BOubAAAmBO2BBO1DBO0fBOzhAABIAACUAAD8AAF4AAESAAEKBO6FAABeBPgbBPflBPeZBO_VAAAeBPNPBPGRBPDBAAAkBPFfAABcAAB0BPMDBPJBAAAkBPLfAABcAAB0AAEiBPVRBPUBBPRDAAAcBPThAAGeAAAwAAEaBPdBBPcDBPbfBPahAABIAACIAAEeAAEiAAEaAAEKAAAGAAACAAECBQklBPvVBPmjAAEGBPuJBPpLAAAWBPtbBPsZAAAeAAEKAAACAAECBQjbBQcZBQNfBQGhBP1PAABcBP3RAAGeBP9FBP6BAADWBP8DAAGyAAAMBQBJBQALAAAmAACoBQFBBQEDAABIAAFIAAC0BQIjAAEABQMJBQLLAAAmAACoAAECBQVhBQQjAAEABQUJBQTLAAAmAACoAAECBQbLBQYJAAAmBQajAAEAAAECAACoBQiJBQhLBQgjAABwAAEKAACoAABmAAAiBR-LBR9VBQoJAAAWBR8jBRVFBRCPBQ3RBQuBAAAuBQwDAAAaBQ2ZBQzhAACwBQ1fAABsAABIAABmBRBhBQ6BAAAuBQ8DAAAwBRAZBQ_fAABsAAEmAABmAABSBRUfBRNRBRGDAAAaBRMZBRJhAACwBRLBAAB0AAE0AABmBRThBRQBAAB0BRSDAAAwAAAMAABSAABKBRtfBRihBRZRAACwBRhZBRgDBRdBAABIBRfPAABsAAC0AAFIAABmBRsRBRrZBRqDBRnBAAE4BRpPAABsAAC0AAGIAABmAABSBR7BBR6PBR1hBRyRAACwBR0DAADUAAFIBR5RBR4DAAAMAAGIAABSAABKAADaAAECAAAoAAAGBchFBX0lBUJVBSEjAAEGBTEdBSHXAAAoBSdJBSKLAAAWBSQfBSNBAADkBSPPAABuAAAkBSYhBSTNAAE6BSXPBSWBAAAuAAA2AABKBScDBSbRAAAaAABSAAEuBSxhBSkfBShBAADkBSjPAABuAAAkBSwNBSnZAAB8BSpDAAB6BSvPBSsLAAAGBSuBAAAuAAA2AABKAAECBTDNBS-fBS1ZAAB8BS9DBS4BAADkBS6LAAAGBS8PAABuAAAkAAEuBTCPBTBBAAAuAAA2AABKAAECBTshBTPfBTIBAADkBTKPAABuBTMDAAB6BTORAAB2AAAMBTrZBTSbAAAeBTgJBTVLAAAWBTfNBTYDAAB6BTaXAACiBTePBTdBAAAuAAA2AABKAAACBTqBBTjDAAB6BTpNBTmPAAAuBToRAAB2AAGYAAECAAA2AAEKBUIDBTvRAAAaBUDBBT2JBTzPAAAuBT1fAADkAABOBUCZBT5bAAAeBUBNBT8PAAAuBUAXBT_LAACoAAFuAABSAAECAAEKBUHfBUGPAABuAAA0AAA2AAEuBVTPBVQfBUNjAABsBUjhBUQRAABOBUcdBUTXAABaBUZNBUWJAAD6BUYDAAG8AAAcBUbDAAG8AAAcBUeDAAG8BUibBUhZAABcAAEKAAAYBU1JBUsdBUnXAABaBUpLAADMBUrNAAD6AACoBU0DBUvRAAAaBUzbBUyZAABcAAEKAACUAAEuBVFbBU4ZAABcBVEdBVDNBU8LAAACBU-XAABaBVCDBVBRAAAaAABSAABCAAECAAEKBVPLBVONBVJdAAAGBVNRBVMDAAAaAAEuAACUAAECAAFuBVSBAAAuAAA2BWpRBWgXBVrdBVYjAAIOBVmJBVbNAACiBVhLBVehAAGmBVgDAAAaAAEuBVjDAAAaBVlhAAGqAAEuBVoDAAAaBVqhAAGqAAEuBV3jBVuhAACwBVyBBVxDAAAaAAEuBV2bBV1DAAAaAAEuAAFoBWLJBWAbBV_ZBV8DAAAaBV-hAAGeAAEuAAEKBWKBBWDNAACiBWJLBWGhAAGmBWIDAAAaAAEuAAACAAFoBWTbBWSZBWPDAAAaBWRhAAGeAAEuAAEKBWfLBWeBBWdNBWYDAAAaBWchBWbfAAFmAAD8AAEuAAECAAFoAAFuBWofBWnBBWkhAAFmBWmDAAAaAAEuAAAkAABKBXbBBXEfBW5hBWuDAABIBWydBWxXAADQAAAcBW4bBW1ZAADWBW3jAAB0AAEKAAAYBXDXBW8jAAB0BXCbBW_dAADQBXBZAADWAAEKAACUAABSBXahBXZDBXYXBXJjAAAwBXRJBXMdAAFqBXOLAAGSBXQNAACiAAEeBXXbBXUdAAFqBXWZAAGyAAEKAAD8AABKAAGYAABOBXzhBXyDBXxbBXoLBXnXBXidAAFqBXkjAAAwBXmZAAGyAAEKAAAkBXqjAAAwBXwXBXvJBXuNAACiAADeAAFyAAAkAAFoAAAMAAA0BaYDBZBBBX4PAAAuBYQfBX7RAAAaBX9hAABIBYPVBYOXBYHLBYCJAAAWBYENAACoBYGjAAB0AAECBYNNBYKJAACiBYMjAAB0AABwAAAKAABSAAB2BZAXBY_VBYqLBYVJAAAWBYhZBYYNAACoBYaRAAAaBYcdAABiBYgjBYfhAAAwAABOAAECBYjNAACoBYpjBYmRAAAaBYohAAAwAABOAAECBY-NBYtJAACiBY3ZBYwRAAAaBYybAAAeBY2jBY1hAAAwAABOAABwBY9jBY6RAAAaBY8hAAAwAABOAABwAAAKAABuAABKBaXfBZERAAAaBZ6hBZHPAAG8BZbVBZSLBZRXBZMJAAAWBZONAACoBZQjAAAwAAECAAAkBZaNBZXJBZWXAACiAAAkBZZjAAAwAABwAAAKBZ5XBZyLBZxbBZmJBZhZAAAmBZjdAADKBZljAAAwAAEKBZuNBZpZAAEQBZrdAAACBZtjAAAwAAEKBZwjAAAwAAECAAFoBZ4NBZ1JAACiBZ3jAAAwAABwAAAKAAAkBaWVBaVXBaMNBZ_JAACiBaBLAACoBaHZBaGPBaFjAABsAABwAAA0BaLjBaKPAABsAAA0AABwBaULBaPJAAAWBaTjBaSPAABsAAA0AAECAAAKAABSAAB2AAA2BcghBb3fBbaRBadjAACwBa_JBagBAAFmBawVBajLAAAWBavNBaqZBanXAACiBapPAABOAAAkBasXAACiBauPAABOAAAkAAAKBa-XBazNAACiBa9LBa6bBa3ZAAAmBa5dAADKAAEKBa8PAABOAAFoAAAKAAByBbZLBbYNBbRXBbMZBbFbAAEQBbHBAAFmBbJVAACoBbLPAABOAAFoBbQbBbPdAAACAAEKAAEABbXVBbUBAAFmBbWPAABOAAAkAAByAAECAABwBb2VBbpLBbeJAAAWBbiNBbhXAACoAAAcBbojBblBAAB0BbnPAABsAAAMAAECBb1NBbuJBbtXAACiAAAcBb0jBbxBAAB0BbzPAABsAAAMAABwAAAKAABUBb7PBb6BAAAuAAA2BcfVBceXBcVNBcKdBcBJAACiBcDLAACoBcFbAAAiBcJjBcIRAACwAAGYAABwBcURBcNjAACwBcTZBcQJAACiBcSLAACoAABwAAEKAAGYBcdLBcYJAAAWBccjBcbRAACwAAGYAAECAAAKAABKAABuAAEuBh3jBemlBclVAAEGBc3XBcodAAIOBcsbBcrZAAEAAAB-BcyLBcvJAABwBcxNAAHKAACABc2NBc1JAACiAAAAAAACBdvbBdCLBc7JAABwBdBNBc-dAAACBdAZAAEAAAB-AACABdaPBdRRBdGZAAEABdQJBdJfAABsBdPBBdMhAACwBdODAAAMAAEuAAA2AAAgBdZJBdYNBdVZAAEABdXdAAEEAAB-AACoAAAgBduJBdjRBdiNBdfZAAEABdhdAAEEAAB-AACoBdtNBdsDBdrBBdoZAAEABdqdAAEEAAB-AAAkAAAcAACoAAAgBefLBeIPBdzJAABwBeHZBd-RBd3fAABsBd9BBd6DAAAMBd8hAACwAAEuAAA2BeGDBeFhBeCBAADUBeEfAABsAAA2AABSAAAcAAEIBeeBBeVRBeUZBeNJAABwBeTfBeQDAAE4BeShAACwAAEuAABKAAEIBedDBecZBebfBeahAABIAABSAABKAAEIAAAcAAAkBelNBekJBejdAAEEAAAiAAAgAAAEBgwLBf3XBfuZBevVBesJAAAWBeuNAACoAACABfPhBeyRAACwBfIfBe9NBe2bAAEQBe4PAABsBe8BBe7DAABIAABUAAFoBfHDBfABAABIBfGJBfDbAAAmBfFPAABsAAFoAACAAABUBfOBBfNPBfMDAADUAABUAABuAAA2BftDBfmfBflRBfcNBfVJAACiBfXPAABsBfZbAAEQBfbBAAE4AAFoBfeBAAE4BfkJBfhbAAAmBfjPAABsAAFoAACAAAB2BfsPBfrBBfqRAAAMAAB2AAA2AABuAAEuBf2bBf1dBfyJAADKBf0NAAACAACAAAB-AAEIBgvVBgafBgPhBf8JAAAWBf-RAACwBgONBgHZBgCPAABsBgGBBgFDAABIAAAcAAAkBgNDBgKBAABIBgMPAABsAAAkAAAcAACABgZDBgYRBgTJAAAWBgVPAABsBgXBAAE4AAAkAABSAAEuBgmhBglBBgkPBgfJAAAWBghRAACwBgjDAADUAAAcAABKAAA2BguBBgtDBgsPBgrRAAAMAABSAABKAAEuAAA2AAByBh2JBh1NBg0XAACiBh0VBhXfBhIhBg5PAABsBhBZBg8RAACwBhABBg_DAABIAAAcAAAkBhHBBhEDAABIBhGRAACwAAAcAAAkBhOdBhLbAADmBhNZAABmAAEIBhWDBhVRBhSBAAE4BhUPAABsAAAkAABSAADIBhldBhehBhbZAABmBhdbAADmAAEIBhkPBhhZAABmBhjbAADmAAEIAABKBhzBBhyPBhthBhqRAACwBhsDAADUAAAcBhxDBhwRAAAMAABSAADIAABKAAA2AAByAAAKAAAIAAA-CRenBxzHBnSFBh9jAAA-BlPlBjGLBiBJAAAIBiDNAAAKBjFXBiGVAAByBikfBiXdBiKBAAA2BiMPAABKBiShBiPDAADIBiRRAABSAAAMBiWRBiVDAAAcAADUAACwBifhBiaPAABKBieZBidbAAEIAADmAABmBijZBiibAAEIAADmAABmBi0hBivdBioDAADIBiqRAABSBiuBBitPAAAkAABsAAE4BizbBiyZAAEIAABmAADmBjEPBi9ZBi4BAAAkBi8DBi7RAAAcAACwAABIBjDRBjABAAAkBjCDAAAcAABIAACwAABsAACiBkAXBjJVAAByBjffBjUhBjNBAAA2BjPDAAEuBjRPAABKBjTRAABSAAAMBjWBAAA2BjYPAABKBjeJBjdRBjcDAAAcAADUAACwAAAWBjrhBjiDAAEuBjkRAABSBjqJBjpPBjoBAAAkAAE4AABsAAAWBj_JBj-RBjvNAACABj3ZBjyDAAAcBj2BBj1PAAAkAABsAABIBj9PBj6BAAAkBj8DAAAcAABIAABsAACwAAAWBkKZBkDbAAEIBkFdAAB-BkJJBkINAACAAAACAADKBlKVBkrhBkODAAEuBkWfBkRPAABuBkTBAAA2BkVRAAB2AAAMBkYRAAB2BkiNBkhBBkcJAACABkgbBkfPAAFoAABsAAAmAAE4BkqJBkpPBkobBknBAAFoAAE4AAEQAABsAACiBlJRBk0fBkvBAAA2BkxPAABuBkzDAABUAADUBlANBk3DAABUBk_BBk6JAACABk-bBk9PAAFoAABsAAAmAABIBlIbBlHPBlEBAAFoBlGDAABUAABIAABsAAEQAACwBlOJBlNNAACAAACoAAAWBnRVBnAXBmJbBlaLBlVNAAAEBlXJAAAgBlZdAAAiAAEEBlyPBldBAAAkBlnRBlgDAAAcBliZAAEIBlkfAABKBlmhAABSAABIBlpZAAEIBlxJBlsfAABKBlwDBlvhAAEuAACwAAE4AABwBmIJBl1ZAAEIBl_RBl4DAAAcBl6hAABSBl-BBl9fAAA2AABsAADUBmHfBmCBAAA2BmGDBmFhAAEuAACwAAAMAABsAABwBm3LBmgPBmNJAAAgBmZRBmQNAACoBmSDAAAcBmUBAAAkBmYZBmXdAAB-AAEEAAEABmbNAACoBmfZBmedAAB-AAEEAAEABmqRBmjJAAAgBmlNAACoBmpZBmodAAB-AAEEAAEABm2ZBmtJAAAgBm1fBmwBAAA2Bm0hBmzDAAEuAAAMAACwAABsAAEABm_JBm6NAACABm-dBm9ZAAB-AAEAAAACAABwBnQdBnNbBnILBnFNAAACBnHJAAAAAACiBnMJBnLNAACAAAHKAABwBnPZAAB-AAEAAAIOAAEGBsAlBpdDBnWhAAEuBoAfBn9PBnaVAABuBncXAABKBnmNBnfLAAAKBnlJBnijAAECBnkRAAGYAACwAAAWBnydBnpRAAGYBnxjBnsZAAEKBnwJBnvLAABwAACoAACiAACwBn8JBn7LBn6bBn3jAABwBn5RAAGYAACwAAAiAACoAACiBn_BAAA2AAAuBoeRBoDVAABUBoRLBoGNAAAKBoOJBoJjAABwBoNBBoMPAAAMAABsAAB0BoQXAAAcAACiBodJBoaNBoVjAAECBoZBBoYPAAAMAABsAAB0BocXAAAcAACoAAAWBpcjBo7JBoiLAABwBokNAAECBosXBonVAAByBorBBoqPAAAkAABOAAFmBoyZBovbAAEABoxdAAEKAAACBo6bBo5BBo4VBo3PAAFoAABOAACoAAFmAAEQBpbBBpMVBo_XAAByBpLNBpCLAAAKBpGbBpFPAAFoAABOBpKZBpJdAAEKAADKAAAmAACiBpaLBpPNAAAKBpVZBpUXBpTPAAAkAABOAACiBpZXBpYPAAAkAABOAACiAAAWAAFmAACwBq1BBpgfAAA2Bq0RBp_hBpkVAAB2BpmXAABSBpwNBppLAAAKBpvJBpsjAAECBpuPAAA0AABsAAAWBp-JBp9LBp4ZBp1jAABwBp3PAAA0AABsBp6PAAA0Bp8jAABwAABsAACoAACiBqzPBqgVBqDXAAAkBqLLBqGNAAAKBqKJBqJjAABwAAAwAACiBqNbAAFoBqZJBqSNBqRjAAECAAAwBqYZBqXdBqWjAAEKAAAwAAACAAEQBqfZBqedBqdjAAEKAAAwAADKAAAmBqqLBqjNAAAKBqnJBqmjAABwAAAwBqpXAAAkAACiBqsXAAAkBqyJBqxNBqwjAAECAAAwAACoAAAWAAG8AAAaBr_PBrofBq5XAABKBq7VAABuBrRLBq-NAAAKBrQJBrHZBrCjAABwBrGRBrFhAABOAAAwAAAaBrPRBrObBrLjAABwBrNhAABOAAAwAAAeAAAaAACiBrnJBrcZBrbNBrWjAAECBraRBrZhAABOAAAwAAAaAACoBrmNBrlRBrkdBrhjAAECBrjhAABOAAAwAABiAAAaAACoAAAWBr-RBr9hBrsVAAB2BruXAABSBr2LBrxNAAAKBr1JBr0jAABwAAB0AACiBr8JBr7NBr6jAAECAAB0AACoAAAWAABIAAAaAAAuBvsVBujPBtORBsdBBsGhAAA0BsIDAAAMBsKbAAFoBsULBsTjBsOXAAAkBsQJAAFyBsSNAADeAACiAAAwBsWXAAAkBscdBsbjBsaZAAEKAAGyAAAwAAFqBs1fBsghAABOBsiDAAGYBskXAABKBs0jBstJBsobAAD8BssdBsrZAAEKAAGyAAFqBszdBsyLBsxNAAEeAACiAAGSAAFqAAAwBtBhBs4XAABSBtAjBs7bAACUBs_dBs-ZAAEKAADWAADQAAB0BtNDBtKdBtFbAAAYBtJZBtIjAAEKAAB0AADWBtMXAAAcAADQAABIBtYXBtRfAABKBtTBAAAkBtXhBtWDAAEuAAAaAAFmBuOdBuDjBtwJBtpbBteLAAFuBtgBAAFoBtiNAAECBtoDBtlhAAEuBtnfAAD8AAFmAAAaBtrZAAEKBtvDBtuhAAEuAAGeAAAaBt8bBtzBAAFoBt7NBt2LAAACBt6hBt5DAAEuAAAaAAGmAACiBt-ZAAEKBuCDBuBhAAEuAAGeAAAaBuNhBuKBBuHbAAFoBuJDAAEuAAAaBuMDAAEuAAAaAACwBuijBuVJBuUDBuThAAEuAAGqAAAaBuhNBucLBubDBuahAAEuAAGqAAAaBughBufDAAEuAAAaAAGmAACiAAIOBunfBumBAAA2AAAuBvrjBvWhBvFJBu2bButLAAFuBuvNAAECBu1dBuyRAACUBu0DAAEuAAAaAAAGBvEZBu5dAAEKBu7NAAECBvDLBvCXBu_DAABCBvBRAABSAAAaAABaAAACAABcBvPdBvIDAAEuBvORBvLbAACUBvNZAAEKAABcAAAaBvVXBvULBvTNAACoAAD6AADMAABaBvqRBvfdBveDBvbbAAAYBvdZAAEKAABcAAG8BvpXBvkNBvjDAAAcAAG8BvoJBvnDAAAcAAG8AAD6AABaAABOAABsBxyjBwzdBwMhBvxDAAEuBwLRBv4BBv1fAAA2Bv3PAAA0AABuBwGJBv7ZAAEKBwFbBv-NAAECBwEPBwBXAABSBwDLAAFuAACoAAAuAAAeBwKPBwJfAABOAADkAAAuAAAaBwqfBwPZAAEKBwpbBwcJBwTBAAA2BwbDBwWNAAECBwaPBwZRAAGYAAB2AAAuAAB6BwoLBwfNAAACBwnDBwmXBwjPAABKBwlBAAA2AAAuAACiAAB6AAAWAAAeBwyBBwxPBwwDBwvRAAAMAAB2AAB6AABuAADkBxxXBxcJBxJhBw4NAAECBw-fBw7PAABKBw9BAAA2AAAuBxIZBxBDAAEuBxHBBxGLBxFPAAAkAABuAAAGAADkAAB8BxXfBxMNAAECBxWZBxVDBxQPAABKBxULBxTBAAA2AAAuAAAGAAB6AAB8BxbBBxaPAAAkAABuAADkBxwLBxrfBxkhBxhDAAEuBxjRAABSAAAaBxqNBxnPAABKBxpBAAA2AAAuAAE6BxvBBxuPAAAkAABuAADkAAAWAAAoAAEGCEVdB4INB0TXBzSlBx5LAAAGBx7VAAAoBzRJBx-jAAECBymFByPfByCBAADaByEPAABKByKhByHRAABSByJDAAGIAAAMByORByNDAAFIAADUAACwBybhBySRAABSByUZAABmByWDAAGIByaBByZPAAC0AABsAAE4BylRByeZAABmBygDAAFIBykBByjPAAC0AABsAABIAACwBy6PBypfAABKByxRByshAABSBywBByvDAAAMAAAwAAB0By5DBy0ZAABmBy4hBy3BAAE0AAB0AACwAAAaBzGRBy9hAABSBzFBBzEDBzBZAABmBzDfAAEmAABsAAAwAAAuBzQBBzPDBzKZAABmBzOhBzNfAABIAABsAACwAAAaAAAuAAAWB0IVBzVbAAAiBzdZBzYJAABmBzaLAACoBzcjAAEKAABwBztfBzmhBzhLAACoBzlJBzkjAAECAAEAAAAmBzsjBzpJAAECBzrLAACoAAAmAAEABz1hBz0jBzxJAAECBzzLAACoAAAmAAEAB0HPB0GRB0BFBz-JBz7BAAC0Bz9DAAFIAABIB0ALAACoAAAmB0FBB0EDAAAMAAGyAADWAAGeAABcB0SjB0LJAAECB0RLB0ObAAACB0QZAAEKAAAeAAAWAAEGB1zjB0WJAAECB1ALB0_FB0abAAACB0clAAAGB0eZAAEKB0-VB0xPB0qRB0jBAAEaB0lDAAEiB0nfAAEeB0phAACIAABIB0sBAAEaB0wDB0vhAAAwAAGeAAAcB05RB00DAAEiB04BB03fAAB0AABcAAAkB09BB08fAAB0AABcAAAkAAAeAABeB1yFB1DZAAEKB1xVB1cRB1RPB1QbB1JBAAESB1LDAAF4B1NfAAD8B1PhAACUAABIAAAmB1bbB1UDAAF4B1WhAACUB1afB1ZBAAB0AAAkAAAqAAAmB1oPB1nbB1gBAAESB1ifAAD8B1mhB1lDAAAwAAAcAAB4AAAmB1wBB1rfAAB0B1vhB1uDAAAwAAAcAABOAAAkAAAWAABeB4HFB2eLB13bAAACB15lAAAGB2dZB2MfB19BAADiB2FDB2AhAAGMB2ERB2DPAAGOAAAkAACwB2LPB2KRB2JVAAEeAAEGAAAcAAAkB2WhB2PDAAGMB2VBB2UVB2TPAAEcAABsAAEGAACuB2cPB2bBB2aVAAEcAAEGAACuAABsAAEAB3SJB2zfB2iBAADaB2sDB2lZAABmB2rPB2oRAAGKB2qhAAGIAACwAAAkB2yPB2xRB2whAABOAACsAAAcAAAkB3JhB22ZAABmB3IPB25DAAGIB3HRB3CVB3BBB2-bAACUB3AlAAB2AAEAAACuB3GlB3FBAAIKAACuAAEGAAAcAABsB3RRB3QPB3PBB3ODAAAMAACsAACuAABsAACwB4GVB3xfB3ghB3flB3YRAAB2B3eDB3bBAABIB3dPAABuAAAkAAAcAABwB3wRB3vDB3oBB3lZAADiB3nbAAGaAAAmB3uPB3rZAAGOB3tbAAD8AAAmAAAkAACsAACwB39hB38lB31RAAB2B37DB36BB35PAACEAABsAACuAAAcAABwB4FPB4ERB4DBB4CDAAAMAACsAACuAACwAABsAAAWAABeCAqXB7JVB4MlAAAoB4ObAAAiB5GZB4RjAAEKB5BFB4oPB4dRB4WDAAHWB4YfAABKB4aBAAC2B4chAABSAABIB4fBAAC2B4hfAABKB4nJB4mDB4lLAADOAAFiAAE4AACGB48JB4zRB4sDAAHWB4uLAADOB4yBB4xfAADiAABsAAFYB47fB42BAADiB46DB45LAADOAAFYAAAMAABsB5ABB4_fAADiAABsAAFeB5FJB5ELAADOAAEoAACAB6kLB5zfB5chB5LPAABKB5NRAABSB5VBB5QDAABIB5UFB5TjAAB0AAEAAAAaB5bDB5aFB5ZjAAAwAAEAAAAuAAAMB5yjB5fPAABKB5pBB5iFAAB0B5oDB5nJB5mRAABQAAGeAACAAAGyB5xDB5wFB5vJB5uRAAAyAAGeAAFeAAAuAAGwAAEAB6RBB6QPB5_RB54hAABSB56DAAAMB5-FB59JAAA4AAGiAAGyB6PhB6IFB6DJAAA4B6HDB6GjAAAwAAEAAAAQB6ODB6NJB6MjAAA6AAEAAACAAAAaAAGeAABcB6bRB6aJB6ZFB6WhAABSB6YDAAAyAABIAADWAAGcB6jDB6ihB6hFB6gjAAAwAAEAAADWAAGeAAGkB7IJB7HjB7GFB61fB6uhB6rPAABKB6tBAAB0AAG0B60DB6xPAABKB6zBAAB0AAG0AAGoB69hB68BB65RAABSB67DAAAwAAG-AAFiB7FBB7ERB7DDB7CPAAAMAABcAAGoAAGeAAFiAACcAAEAAAAmB_HLB9wlB8hJB7OjAABwB72hB7RRAABSB7lFB7UZAABGB7cfB7XBAAGWB7ZPAABKB7bDAAGSAAAMB7eDAAGSB7kBB7jPB7ibAAC-AAAeAABsAAE4B7tPB7ofAABKB7sDB7rBAAE0AAB0AAAaB71BB70DB7xZAABGB7zfAABIAABsAAAaAAAuB8MfB75PAABKB8FFB78BAAGWB7-ZAABGB8ERB8DDB8CbAAHiAAAeAADUAACwB8LRB8KBB8JDAAEmAAAwAAAuAACwB8gRB8PZAABGB8fPB8YBB8TDAAAMB8XFB8WbAAC-AAAeAAAwB8eDB8dFB8cbAAHiAAAeAAB0AABIAABsAACwB9HRB8khAABSB82PB8nfAABKB8xjB8wFB8rZAAEKB8tBAAHAB8vDAAHCAABIAACAB81BB80DAAAMAACmAACGB9GBB9FFB9AfB87ZAADiB89DAAEmB8_jAAB0AACmB9EjB9DDAAHCAAHGAABsAACAAAFeB9dPB9KfAABKB9WjB9VFB9OZAAEKB9QBAAHAB9UDB9ThAAAwAAHEAAAQAACAB9cDB9bBB9ahAAE0AACwAACGAAAQB9vBB9uDB9pjB9oFB9jZAAEKB9lfAAB0B9nhAAAwAABOAACAB9thB9sfAABIAABsAACwAAAQAAFeB_GjB-VhB90ZAAEKB-IfB9_FB94RAABSB96DAAAwB98BAAB0B9-PAABKAAAMB-BRAABSB-HDB-EBAABIB-GPAABKAAAuAAAaB-UbB-LJAAFuB-TBB-ORAABSB-SDB-RFAAAwAACAAAAQAAHeAAAeB-vfB-kFB-ZZAAEKB-jbB-cJAAFuB-iDB-fPAABKB-hBAAB0AAFeAAHgAAAeB-uDB-nPAABKB-pZAAEKB-tbB-sJAAFuAACAAAAeAAB6B-9BB-yZAAEKB-8bB-1JAAFuB-7DB-6PB-5RAAAMAAB2AABuAAHgAAAeB_FDB_EJB_BZAAEKB_DbAAFuAAAeAAHeAABIAAEGCApFB_6jB_LZAAEKB_pPB_eRB_PfAABKB_RhAABSB_XlB_UBAAHAB_WDAAHCAABIB_dJB_cBB_bDAAAMAAGoAAFiAAAWB_oDB_hfAABKB_jhAAAwB_nlB_mBAAHAAAGGAAB2AABWB_5BB_whB_tDAAAwB_vRAABSAABWB_yfAAB0B_4lB_3DB_2RAAHCAABOAADSAABuAADeCAUhCAHfB_-PAABKCAGBCABZAADiCADRAABSCAFDAABIAABWAADeCATBCASPCALRAABSCARDCAOZAAC2CAQlAAE0AAEGAABWAABsAAHkCAoDCAhfCAgRCAZPAABKCAfBCAcZAADiCAelAAEmAAEGAADeAACwCAnBCAmRCAlPAAAMAABsAACwAAHkAAC4AAEwCEUFCCLjCCKJCBhLCAwZAAEKCBEBCAzfAAB0CBBVCA2PAAA4CA8RCA5DAAAyCA7hAAEkAAAqCBAhCA_DAAAwAAAcAABOCBDbAAFuAAAeCBUDCBHhAAAwCBPRCBKVAAAyCBOPCBNbAAFuAAAeAAAkCBRbAAFuCBTlAABwAAGeCBgPCBfRCBcVCBZfAAAsCBbhAAEkAABICBebAAFuAAAeAAAcAAAkCBjZAAEKCCJVCCIbCB1PCBoBAAESCBqfAAD8CBwDCBtRAAF4CBvhAAAwAAB4CB0hCBzRAACUAAAcAABICB_DCB4RAAF4CB-BCB7fAAB0CB9hAAAwAABOAAAkCCHBCCCfAAB0CCGhCCFRAACUAAAcAAAqAAAkAAEQAACoAACiCETJCDcLCC7fCCgBCCRlAAGWCCfVCCUbAAHqCCahCCXDAABICCZRAAFOAAAcCCeRCCdDAAAyAACsAACwAAEGCC0DCCphCCklAAGSCCoVCCnPAAFUAAAkAAEGCCzRCCyPCCtVAAAyCCvZAAGOCCxlAAGQAAEGAAAkAACwCC6PCC5RCC4hAABOAACsAAAcAAAkCDThCDIDCC_lAAGSCDHVCDCbAAH-CDGPCDFBAAA4AACuAABsAAEGCDSBCDRPCDMVAAA4CDQlCDPRAAIIAAAcAAEGAABsAACuCDbRCDaPCDZBCDYDAAAMAACsAACuAABsAACwCESVCD7fCDqhCDplCDiRAAB2CDoDCDlBAABICDnPAABuAAAkAAAcAAHKCD6DCD5RCDyBCDvZAADiCDxbAAGaAAEQCD4PCD1ZAAGOCD3bAAD8AAEQAAAkAACwAACsCERBCEQPCEHDCEARAAAMCEGhCEDZAAGMCEFlAACEAAHKAACwCEPhCEORCELbAACUCENlAAB2AAHKAAAcAACsAABsAACuAACoAACiAABeCLVlCH4XCEZVAAByCFhNCE-bCEdLAAAECE9JCEgZAACkCE8FCEjjAAECCEvDCEqfCEnPAABKCEpBAADaAAFaCEuPCEtBAAC0AAGCAABsCE3BCE2RCEzfAADaCE1PAAC0AABsAAFKCE7PCE6fAABKAAGCAAFaAAB-AAAWCFgFCFdJCFCjAAECCFQDCFJfCFGPAABKCFIBAADaAAFsCFPBCFMRAAFICFOhAAGIAACwAAHmCFYBCFXRCFUfAADaCFWhAABSAAC6AAAYCFcPCFbfAABKAAHmAAFsCFfLAAAKAAAWAADyCHRLCGuJCGNbCFmjAABwCGKFCF3fCFqBAAGWCFyhCFtDAAGSCFvPAABKCFxRAABSAAAMCF0PAABKCF2ZAAAmAAFaCF_hCF6DAAGSCF8RAABSCF-ZAAAmAAFKCGBZAAAmCGJDCGIPCGHBCGGRAAAMAACwAAGCAABsAABoCGMZAAAmAAB-CGtFCGQjAABwCGehCGXfCGUPAABKCGWBAAGWAAFsCGdBCGaRAABSCGcDAAGSAAAYAAHmCGsDCGlfCGiPAABKCGkBAAGWAAFsCGrBCGqRCGpPAAAMAABsAACwAAHmAAC6AADyCHQbCHPZCHOFCGzjAAEACG_fCG6hCG3PAABKCG5BAADWAAFeCG8PAABKCG-BAADWAAFeCHFhCHCRAABSCHEDAAGyAAAQCHNBCHMDCHLPCHKRAAAMAACwAABsAACmAACGAACAAABmAADmCH3bCH2ZCH1FCHWjAAEACHkfCHdhCHaPAABKCHcBAADWAADeCHjDCHgPAABKCHiBAADWAADeAAC4CHshCHrBCHoRAABSCHqDAAGyAABWAAHkCH0BCHzDCHyPCHxRAAAMAACwAABsAAC4AAHkAAEwAAFCAAACCLUFCKPJCIkjCH9LAABwCIhVCIQRCINbCICDAAF4CIKPCIFBAAEOCIHhAAB2CIJfAABuAABICIMZAAEAAABiCIPNAAECAAACCIYBCIXZCIUbAAEACIWNAAECAAACAABiCIgDCIfZCIcbAAEACIeNAAECAAACAABiAAAcCIjNAAECAACoCKOZCJTbCIoLAAAmCI-fCI1DCIsBAADWCI0PCIvRAAG2CIxVAABuCIzNAACkAACoAAAkCI3BAADWCI9PCI6VAABuCI8NAACkAACoAAAkCJKhCJJBCJCDAAGyCJIRCJFVAAB2CJHNAACkAACoAAAcAACuCJSBCJRDCJQPCJPRAAAMAACwAABsAACsAACuCKNVCJyfCJlhCJcLCJZDAAGSCJbRAAB2AAAcCJePAABuCJkBCJhDAABICJjNAADaAAACAAAkCJxDCJqLCJpRAAAyAACwCJsPAABuCJwBCJvNAADaAAACAAAkAACsCKChCKBBCJ6LCJ3DAAGSCJ5RAAB2AAAcCJ-DCJ9PAACEAABsCKARAAB2AAAcAACuCKMBCKLPCKKDCKHLAAA4CKJRAAAMAACwAACsAABsAACuAAAiAABiCLTNCKSLAAAKCLSVCLRbCK4RCKnPCKYfAABuCKgjCKbhAAB2CKdBAAEOCKfDAAF4AABICKihAAB2CKmBCKlDAAAMAACsAACuCKphAAB2CKxDCKsjAAF4CKwBCKvfAAFAAABsAAAkCK3jCK2BCK1ZAAEAAABiAAAkAACsCLGPCK_jCK8BAAEOCK-ZAAEAAABiCLBfAABuCLFBCLEZAACyAABiAACuCLQDCLPZCLKhAAGyCLOfCLNBAADWAAAkAABOAABiAAAcAADKAAAWAACiAABeCP1FCOqjCNPNCMYVCLbJAAECCLvLCLiRCLfhAACICLhDAAEiAADICLoPCLlBAAEaCLnfAAEeAAFgCLqXAACoCLuBCLtfAAB0AABaAAAkCMTRCMGPCL3bCL0hAACUCL2DAAF4AADICL9fCL6hAABOCL8DAAF8AADICMFZCMEBCMBhAAF2CMDDAAAMAADIAAFgAAAmCMMbCMJhAACUCMLDAAF4AADICMSZCMRBCMQfAAB0AADMAAHMAAAmCMXDCMWhAAAwAAGmAAAUCNOXCMbJAAECCNNLCM0hCMnfCMgPAABKCMiBAAB0CMmZCMlbAAAEAAFsAAB8CMzZCMqRAABSCMsDAAAwCMyBCMxPCMwbAAAEAAAYAABuAAFAAAB8CNCfCM3PAABKCM5BAAB0CNBDCNAZCM_RCM-bAAAEAAFsAAB2AAB8AACECNMPCNLDCNKZCNJBCNIRAAAMAAB2AAFgAAB8AADIAABuAAAWAAAoCOFVCOELCNrJCNYRCNVhAAEkCNXDAAAyAADICNePCNbfAAAsCNdBAAA4AAFgCNmBCNhfAAB0CNlDCNkhAAAwAABOAAIMCNqDCNphAAAwAAGuAAAMCN_RCN6PCNzhCNwfAABOCNyBAAF2AAFgCN5DCN2fAAF8CN4BAAAMAAFgAADICN-fCN9BAAB0AAFeAAD6CODDCOChAAAwAAGgAAAQAAAGCOpJCOoLCOJbAAFuCOnXCOmZCOXfCOShCOPPAABKCORBAAB0AAFsCOUPAABKCOWBAAB0AAFsCOdhCOaRAABSCOcDAAAwAAAYCOlBCOkRCOjDCOiPAAAMAABuAADIAAB2AAFgAAAeAAAiAAAGAAE6CP0VCPzXCPONCOvLAACoCPNJCO-RCO3PCO0fAABKCO2BAAC0AAFgCO9BCO6hAABSCO8DAAFIAADIAAFcCPGPCPFDCPCfAABKCPEBAAC0AAFgAAFMCPMDCPLBCPKfAADaAABsAAFcAAFMAABwCPyJCPxLCPeRCPXPCPUfAABKCPWBAAA4AAFgCPdBCPahAABSCPcDAAAyAADIAAFcCPmPCPlDCPifAABKCPkBAAA4AAFgAAFMCPwDCPvBCPufCPrbAAHqCPthAABIAACwAABsAAFcAAFMAAAGAAEEAAIOAAEGCRdXCQuVCQnLCP6NAACoCQmjCQlJCQORCP_hAABSCQHfCQCPAAAsCQGBCQFDAABQAADIAAAuCQNBCQMDCQLPAAAMAAHuAADIAAFgCQcPCQRfAAAsCQbhCQaZCQVbAAAmCQZBCQYDAAA6AAAaAAFgAAB-AAHoCQkBCQjDCQifCQhhAABIAAHoAAHuAAAaAAAuAACAAAE-CQtJCQsjCQrNAAECAAAGAAE-AAHICRcjCQ5JCQ4ZCQzNAAECCQ3LCQ2bAAAmAADyAAAGAAB8CRbLCRaNCRZZCRGhCRBfCRAbAAAEAADyCRFBCREbAAAEAADyAADkCRQfCRPDCRKPAABKCRORCRNbAAAEAADyAAB2AAB6CRYBCRXDCRWPCRVRAAAMAAB2AABuAAB6AADkAAB8AACAAAAWAAEGAABeC5ejCntFCaIJCUtlCSmdCRlLAABwCRnNAAEECSFXCRqHAAE-CRsVAAAoCR6PCR1RCRwBAAHACRyDAAHCCR0hAAGqAAEuCR3BAAHACR5fAABaAAA2CSARCR_BCR-fAAB0AAEeAADeCSEBCSDfAAB0AAEeAADeCSHHAAE-CSlVCSWRCSPPCSMBAAEOCSOfAABuAAA2CSVbCSSDAAHYCSUhAAB2AAEuAAAECSgPCSfbCSaBAAEOCSehCSdDAAAwAAAcAABSAAAECSkBCSjfAAB0AABKAAAkAACoCSoLAABwCUANCTTXCSsHAACACTABCSvfAAB0CSxPAAC0CS3RCS0DAAFICS2hAAHOAAEuCS_ZCS6bAAEACS-DCS9hAAAwAABOAAGYAAD4CTKDCTDRAAFICTHPCTGfAACQAAA2CTJhAAAwAAA0CTOPCTNfAACQAAA2CTSRCTRhAAHOAAEuAAAMCT_ZCTWHAACACTsBCThDCTahAAAwCTgRCTdVAAHYCTfbAAEAAAAiAABSCTrRCTqhCTlPAAF2CTnbAAEACTpVAAB2AAAiAAEuAAAcCT-PCT3hCTwDAAAwCT2RCTzVAAB2CT1bAAEAAAAiAAAcCT9RCT8DCT7fAAF8AAA2AAEuAABSAAAkAABiCUsbCUDZAAEACUrVCUYPCUPRCUIBAAEOCUKfAABuCUMDAAHYCUOhAAB2AABICUXhCUSBAAEOCUUDAAAwCUWfAABuAAH4AACWCUiRCUhfCUcDAAHYCUeBAAB0CUghAAB2AAHyAAD4CUqfCUlBAAB0CUphCUoDAAAwAAAMAACWAAD4AAFCAAACCX7XCVyHCUxNAACACVxLCU0VAAAgCVYRCVDPCU4DAAAcCU6BAAAkCU8hAACCCVAZCU_fAACOAABICVCfAACOAABICVPZCVGdAAB-CVOfCVJhAACCCVLBAAB0CVNDAAAcAACEAABuCVXfCVShAACCCVUBAAB0CVWDAAAcAACEAABuCVwhCVhfCVcBAAB0CVeDAAAwCVgPAACOAAAMCVpZCVkDAAAwCVoBCVnPAAAkAABuAAFACVvPCVsBAAAkCVuDAAAwAAFAAABuAAB2AAAKCXIVCWdLCV6RCV3DAAAyCV5hAAEkAAEuCWAPCV9BAAA4CV_fAAAsAAA2CWOdCWDZAADOCWFbAAAiCWNfCWMhCWJBAAB0CWLDAAAwAAAMAAGeAABcCWYfCWVhCWSBAAB0CWUDAAAwAAAMCWXBAAB0AAA0CWcDCWbhAAAwAABOAAGYCXHNCW0BCWhPAAC0CWtDCWkRAAFICWmfAAB0CWqZCWphAAAwAABOCWshAAAwAABOCWzhCWwRAAHOCWyfAAB0AAGYAAEuCW-DCW3RAAFICW9fCW6PAACQCW8hAAAwAAA0AAA2CXGhCXFfCXCRAAHOCXEPAACQAAAMAAA2AAEuAAAKCX2RCXXNCXQPCXNBAAC0CXPfAACQAAA2CXWfCXTDAAFICXVhAAHOAAEuAABuCX1LCXmPCXfBCXcDAAAMCXehAAF2AAEuCXlfCXiDAAF8CXkhAABOAAEuAAA2CX0fCXpBAAB0CXzbCXwdCXtDAAHiCXvhAAIEAACECXyZAAAmAAB8AAFoAABuAAAKCX6DCX5hAAAwAAB2AABUCaHVCZUHCX_NAACACZTLCYoZCYDdAAB-CYXRCYOPCYHBAAA4CYJDAAAyCYLhAAEkCYNfAAAsAABICYWfCYRDAAAyCYThAAEkCYVBAAB0AAE0AABKCYnhCYgPCYbBAAA4CYdDAAAwCYffAAAsAAEmCYmfCYjBAAB0CYlDAAAwAAAMAABKAABSCY-PCYzRCYsDAAAyCYuBAAA4CYwfAAAsCYyhAAEkAABICY9hCY2BAAA4CY4DAAAwCY8dCY7bAAAAAADYAABiAABSCZSfCZHhCZCDAAAwCZEBAAB0CZGRAAEkAAAMCZRRCZKBAAB0CZMDAAAyCZQdCZPbAAAAAADYAABiAABSAABKAAAKCZ0fCZnhCZcLCZZPAAAsCZbBAAB0AAAkCZmNCZfBAAB0CZlPCZiRAABOCZkDAAAwAAAcAAAkAAAKCZzRCZyDCZrLAAAyCZxNCZuPAAF8CZwBAAB0AAAkAAAKAAEuAABSCaGPCaFBCZ4LAAA4CaENCZ_RCZ8DAAAMCZ-hAAF2AAEuCaDhCaCDAAAwAAAcAABSAAAKAAA2AABKAAByCkSNCglLCcqHCaNlAAEoCbdVCaQXAACoCa4ZCaTdAAB-CanRCaePCaXhAAEqCaZBAADeCabDAABWCadfAAE2AABICamfCahhAAEqCajBAAB0CalDAABWAAE0AABKCa3hCawfCarBAAB0CatDAAAwCavPAAE2AAAMCa2PCazBAADeCa1DAAAwAAEmAABKAABSCbMPCbDRCa8BAADeCa-DAABWCbAfAAE2CbChAAEqAABICbLhCbGfAAE2CbKdCbJbAAACAADYAABiAABSCbcfCbVhCbQDAAAwCbSBAAB0CbURAAEqAAAMCbbRCbadCbZbAAACAADYAABiAABSAABKCcpXCcEZCbxRCbihAACCCbqPCblBAAAkCbnDAAAcCbpfAACOAABICbsDAAAcCbwfCbvBAAB0AACEAABuCbzbAACcCcDhCb8fCb3BAAB0Cb5DAAAwCb7PAACOAAAMCcCPCb_BAAAkCcBDAAAwAAFAAABuAAB2CcYRCcPPCcIfAACOCcKBAAAkCcMDAAAcCcOhAACCAABICcXfCcShAACCCcUBAAB0CcWDAAAcAACEAABuCcohCchfCccBAAB0CceDAAAwCcgPAACOAAAMCcnPCckBAAAkCcmDAAAwAAFAAABuAAB2AAByCeqXCdNdCculAAAGCcwVAACoCcybAAACCdIRCdDPCc6BCc3DAAAMCc5hAAF2AAEuCc-DCc9ZAAHWAAAeCdChCdBZAAHQAAAeAAEuCdHfCdGBAAB0AAFoAABuCdMhCdLDAAAwAABUAAB2CdPVAACoCd5fCdmhCdTBAAB0CddPCdWRAABOCdYDAAAwCdcZCdbbAACSAAAYAAFKCdlbCdkZCdhDAAAwCdjRAAICAAAMAAFaAAFoCdyRCdxDCdqPAAF8CdsBAAB0CdwbCdvZAAIGAAFaAAFoAAEuCd4lCd3bCd2ZAAEAAACWAACUAAB2CeXPCeKDCeJBCeEZCd_bAAC8CeBRAAAMCeDhAAAwAACUCeGRAAAMCeIhAAAwAACWAAA2CeQRCePBCeOhAAF2AAEuAAA2CeWlCeVZCeUbAAEAAAAYAAFKAABUCepBCeoZCehDCegbCedhAAAwCefRAAIGAABOAAD8CenRCembCelhAAICAAEuAAD8AAGYAAD4AAA2CfUdCetbAAACCfPPCfKRCe5BCeyDAAAMCe2VCe1hAAF2AAEuCe4hAAF2AAEuCfJfCfCVCe9lAAAGCe_DAAF8CfBZAAEgAADYCfEDAAF8CfIZCfHhAABOAAEuAAAeAAA2CfOhCfNDAAAwAAAcAABSCfTfCfSBAAB0AAAkAABKCgkZCf_lCfsBCfhDCfahAAAwCfgRCfdVAAHYCffbAAEAAAAiAABSCfrRCfqhCflPAAF2CfnbAAEACfpVAAB2AAAiAAEuAAAcCf-PCf3hCfwDAAAwCf2RCfzVAAB2Cf1bAAEAAAAiAAAcCf9RCf8DCf7fAAF8AAA2AAEuAABSAAAkCgjVCgUhCgLfCgEBAAB0CgGDAAAwCgKRCgJPAABOAAAkAAAcCgTPCgSBCgPRAAF2CgRDAAAwAAAcAAA2AABKCgiRCghDCgcfCgZBAAB0CgbPAAF8AAAkCggBCgfPAAAMAABKAAA2AADIAABSAAAoAABiCjpXCiERChDPCgwDCgrBAAAMCgtHAAAcCgvfAAF8AAA2Cg8hCgzBAAF2Cg7VCg2lAAB2Cg4HAACCCg6fAABOAAA2AAAWChCHCg_BAAAkChBfAACOAABIAAEuCiDVChYlChHdAAAoChJDAAHYChLhAAB2ChTBChOfAAB0ChSZChRbAAEAAAHsAAD4ChXZChWbAAEAAAH0AAHyCh6ZChlHChcbAAFkChkfChfhAACCChhBAAB0ChjDAAAcAAH0AADMCh5fChwDChphAAAwChrbAAHUChtBAAB0ChvdAAHWAAHMCh4hChzbAAHSCh1BAAB0Ch3dAAHQAAHMAAEuAADMCiCfCh9BAAB0CiBdCiAbAAAiAAAmAABGAADMAAAWCjGlCinbCiMdCiJHAAE-CiLVAAAiAAAWCiOZAAEACiePCiZHCiSfAACOCiUBAAAkCiYDCiXhAAAwAACWAAH4CidDCichAAAwAACWAAFKCiiBCihfAAB0AAD4CimDCilhAAAwAACWAAAMCi1PCi0VCirdAAAoCitBAAEOCivfAABuCizDCiyhAAAwAAHwAAH6AAAWCjFfCi4BAAB0Ci-HCi9hCi8DAAAwAAAMAAHwCjEVCjDhCjCdAAAoAAHMAAA0AAAWAAHsCjohCjJDAAAwCjnHCjYfCjRZCjOBAAB0CjQPAACOAAAMCjXVCjUBAAB0CjWPAACOAAAMAAAWCjmPCjbBAAAkCjlVCjgZCjfbAAFkAAH6CjkbCjjdAAAiAABGAAAmAAAWAADMAAAOAAGmCkRbCkQlCjtZAAEACkPdCjwHAAE-Cj-fCjzBAAB0Cj9PCj4RCj3VAABuAAAWCj8DCj7VAABuAAAWAAAcAAAkCkGhCkFPCkEBCkDVAAEOAAAWAAA2AABKCkOPCkNBCkMDCkLRAAAMAABSAAEuAAA2AABKAABiAAEYAAEWCmGlCkvbCkWZAAEACkudCktXCkaHAAE-CkcVAAAiCkoPCkjRCkgBAAHACkifAABaAAA2CknDCkmhAAAwAACYAAAQCksBCkrfAAB0AAD2AAFeAACiAABmCmFXClUdClFRCk8PCk1DAAHCCk3BAAHACk5hAAGqCk7HAAE-AAEuCk-HAAE-ClAVAAAoClEfClDBAAB0AAFeAAD2ClNPClIBAAHAClKHAAE-ClMfAABaAAA2ClPHAAE-ClTfClSBAAB0AAFeAAD2CmEVClrPClgRClZBAAEOClbfAABuCldDAAHYClfhAAB2AABIClqLCljBAAEOCllfAABuClpDClohAAAwAACYAAH8AAACCl3RCl2LClvDAAHYClxhAAB2Cl1BCl0fAAB0AAD2AAH2AAACCmDLCmCZCmBfCl8BAAB0CmADCl_hAAAwAACYAAAMAAD2AABmAAACAADmAACiCnsLCnrVCnGhCmffCmeXCmVHCmORAACCCmQBAAB0CmSDAAAwCmUPAACOAAAMCmXBAAB0CmZDAAAwCmdRCmcPAABOAAFeAAAQAACiCnFPCm0ZCmrBCmqXCmlRAAF2CmnHAAAkCmpDAAAwAAAQAACiCmzHCmyXCmvRAACCCmxDAAAwAAH8AACiAAA2CnEXCm9BCm4RAAF2Cm6HAAAkCm8DAAAwAAAQCnDHCnADAAAwCnCRAACCAAH8AAA2AACiAAD2CnqRCnfPCnSDCnRXCnMHAAAcCnOBAAAMCnQfAAF8AAA2AACiCneHCndXCnWBAAAkCnaZCnZfAACOAABICncfAACOAABIAACiAAEuCnpfCniBAAB0CnoDCnnXCnmHAAAcAAFeAACiAAH2AAD2AACYAAE8AAAKC2ZHCwiJCslXCpYdCoDlCn0LAABwCn2NAAEECn4VAAAoCn-hCn7DAADICn9RAAGqAAAaCoCRCoBDAAAcAACKAACICo5VCoaLCoHZAADOCoJbAAAiCoPBCoMfAABMCoOPAAAkAABcCoVDCoShAABCCoURAAAcAAGeCoZPCoYfAAAsAADWAAAuCo4NColRCoehAAHOCogDAAAcCoibAAAiCokZAABmAAGyCovPCooBAAAkCoqfAACQCosZAABmCoubAAAiAADWCoxZAABmCozbAAAiCo3BCo2fAACGAABcAAAuAAAKCpThCpOfCpDDCo-BAABICpANAACmCpCPAAAqAAAuCpNRCpGNAAHOCpIBAAB4CpMLCpLPAABOAAAuAAAKAAAaCpSBCpRPAAAkAABuAADkCpXRCpWDAAAcAAB6AAB2CqINCpffCpcPAACQCpeBAACGAAAuCplhCpiDAACmCpkRAAHOAAAaCqDZCp2VCppLAACoCpxBCpsPAAAkCpwDCpvRAAAcAABOAAG8Cp1DCp0RAAAcAAFmAABICp-BCp5PAAAkCp9RCp8DAAAcAAG8AABOCqCRCqBDAAAcAABIAAFmCqHBCqGPAAAkAAD4AADiCr-LCrbZCq0RCqdVCqOhAAEkCqWBCqRfAABMCqTDAAAcCqVPAAAkAAG8CqcPCqZfAAAsCqbDAAAcAABIAAAuCqpPCqgBAAAkCqilAABwCqofCqlDAAAcCqnhAABOAAB6AADkCqrlAABwCqzfCqyBCqvDAAAcCqxhAAB4AAB6AAAuAABuCrIBCq3PAAAkCq5lAABwCrBVCrADCq9fAABMCq_hAABCAABOAAAaCrHhCrGfCrFDAABIAAAaAABuAAB2CraDCrLbAAAmCrTVCrSPCrPfAAAsCrRhAABCAAFmAAAuCrZfCrYhCrXPAAAqAAAuAACUAADoAAAaCr5fCroVCrjhCrgPAAAsCriBAABMAAAuCrnDCrmRAAAcAACWAAGMCr2hCrvBCrsDAABICruRAAB4AAAaCr1PCryDAAAqCr0RAABOAAAaAAAuCr4lAABwAAB8Cr9BCr8PAAAkAAD4AADiCskbCsjlCsCZAAEACsUPCsLRCsGDAAAcCsKhCsJVAAB2AAFCAAGMCsThCsOBAAAkCsSfCsRDAAAqAAAaAADiAACWCsifCshBCscRCsZDAAAcCsbhAAB4AAGMCsghCsfDAABIAAAaAACWAAAuAAD4AAAGAAACCuvdCtQlCspLAABwCsrNAAEECtPbCs8hCsvDAADICs1BCs0VCszRAAB2AAAaAACoCs7PCs6RCs5VAAB2AACoAAAaAAAuCtGfCtFVCtABAAFgCtEDCtDPAABuAAAuAAIAAACoCtODCtNRCtMPCtLBAAAMAABEAABKAABSAAIAAAAECuuVCuBfCtsLCtjDCtaRCtXPAAAsCtZBAABQAAAuCtihCtdBAABICtfNAACmCthPAAAsAAAuAABSCtpBCtmZAAGCCtobAAGEAADYCtrPAAAsAAAuCuANCt3DCtwBAACGCt2PCtzRAAGACt1hAACmAABSAAAuCt5BAACGCt_RCt-PCt9hAABOAAIAAAAuAAAaAAAKCuhhCuULCuLZCuGDAABoCuKBCuJPAAFwAABKAABECuTbCuODAABgCuSBCuRPAAFsAABKAABEAADYCugNCuXZAABmCufBCuePCubDAACmCudRAAF0AAAaAABKAABEAAAKCutPCusBCulbAAFsCurZCuoLAAFwCuqNAABmAAAEAADYAABEAABKAAByCwhZCvYlCuzbAAEACvXVCu2LAABwCvWNCvFfCu-hCu7BAACGCu9PAABuAAAuCvEDCvBBAACGCvDPAABuAAAuAAIACvNhCvMBCvJDAACmCvLRAAB2AAAaAABECvVBCvUDCvTPCvSRAAAMAABSAABKAAIAAABEAAACAAAiCwgVCwDhCvuLCvlfCveRAAEkCvkDCvhBAABICvjPAAAsAAAuAAAaCvtBCvsPCvpRAAEkCvrDAAA6AAAaAABKAABECwCNCv5fCvyBAACGCv0DAACmCv4RCv3PAABOAAAuAAAaCwBBCwAPCv9RAAF0Cv_DAACmAAAaAABKAABEAAAGCwXfCwWDCwNLCwMRCwJBAABQCwLPAAAsAAAuAABSCwVNCwURCwRBAACGCwTPAAGAAAAuAABSAAAGAAFqCwfBCwePCwdDCwcRAAAMAABSAAFqAABKAABEAAAoAABiC0yNCzJLCxkXCwnVAACoCw9lCwqdAAAGCwwfCwtBAAFiCwvPAADEAAAuCw4ZCwzbAAEACw3BCw2PAAAkAAD8AADoCw8BCw7PAAAkAAD4AADiCxffCxahCxNZCxGDCxDBAABICxFPAAAqAAAuCxMRCxJBAAB4CxLPAABOAAAuAAAaCxTBCxQDAABICxSRAAB4AAAaCxZPCxWDAAAqCxYRAABOAAAaAAAuCxeRCxdDAAAcAAB6AAB2CxjBCxiPAAAkAABuAADkCx-dCxnlAAAGCx9VCxqbAAACCx8ZCx3fCxyDCxvPAAEgCxxBAAGCAAAuCx0BAAGCCx2PAAEgAAAuCx7BCx6PAADeAABKAABEAADYAAByCzIZCyrlCyWfCyLhCyEBAAFiCyGDAAGoCyKRCyJPAABOAAAuAAAaCyNBAAFiCyVRCyUDCyRVAABWCyTbAAEAAAAiAAIAAABSCyihCyZbAAEACyhVCygBCydDAAGoCyfPAADeAABKAABEAAAiCyqBCypPCyoRCynDAAAMAAIAAABSAABKAABECzHVCzChCy9fCy0BCyxDAABICyzRAAGGAAAaCy4DCy3PAADSAAAuCy8RCy7PAABOAAAuAAAaCzBBCzAPAADeAABKAABECzGDCzFRAABWAABSAAFqAAAoAABiC0XXC0WVCz9lCzOdAAAoCziRCzZPCzShAAB2CzUDAAAcCzYZCzXbAAEAAAH-AAGMCzbhAAB2CzdDAAAcCzhZCzgbAAEAAAH-AAGMCzsPCzlBAAAkCznfAABuCzrZCzqbAAEAAAHqAADiCz8DCz3fCz2BCzxhAABICz1ZCz0bAAEAAAHwAACWAAAuCz7ZCz6bAAEAAAHsAAD4AAAaC0RhC0MfC0FRC0CBAAB4C0EPAABOAAAuC0LDC0IBAABIC0KPAAAqAAAuAAAaC0QPC0PBAAAkAAGWAADMC0VRC0UDAAAcAAGSAAGmAAAWC0xbC0wlC0bZAAEAC0vdC0uVC0pBC0kDC0hPAAFsC0jfAAFgAABKC0mPAAFsC0ofAAFgAABKC0tfC0sPAABuAAAuAABEAAAWAABiAAEYAAEWC2YXC1ZdC1UhC07lC04RAAGqC06DAADIAAAaC1PfC1CDC0_BAABIC1BPAAAqAAAuC1ORC1FBAAB4C1NVC1IbAAAiC1MLC1LPAABOAAAuAAAEAAE8AAAaC1TPC1SBAAAkAADaAAD2C1YDC1XRAAAcAACYAAGIC2RLC2QZC2BRC1uPC1fBAAAkC1tfC1mVC1jhAABOC1lDAAAcAAGIC1slC1pDAAAcC1rbAAEAAADmAAE6AADaC2AfC13VC10hC1zBAAB4AAAuC12DAAAcAAGIC1_lC1-BC17DAAAcC19bAAEAAADmAAAuAAE6AAD2C2PhC2KfC2JDC2GPAAAqC2IBAABIAAAuAAAaC2OBC2NPAAAkAAD2AADaAACYAABmC2XlC2WbC2VZAAEAAABmAAACAAAGAACiC5DVC5CXC2tdC2elAAAoC2oJC2hbAAAiC2nZC2kLAADOC2mNAABmAAAEAAEIC2sLC2rNAACoAACAAAAIC5BZC4aJC3ZhC3CLC2zRAAEkC27PC22fAAAsC26BC25DAAA6AAAaAAA2C3BfC3ABC2_DAABIAAAaAAAuAAD-C3UNC3FRAAHOC3NPC3IfAACQC3MBC3LDAAHcAAAaAAA2C3TfC3SBC3RDAABIAAAaAAAuAAD-C3YlC3XbAAEAAAACAAAGC4BfC3qlC3dLAABwC3fbAAEAC3pNC3iPAABuC3oRC3nBC3mDAAFAAAEuAAAuAAA8AAACC32LC31RC30DC3vNAACoC3xBAABQC3zPAAAsAAAuAADIAAA8C4ANC3_RC3-DC37BAAHaC39PAACQAAAuAADIAAA8AAAGC4RlC4QPC4FLAABwC4HbAAEAC4PBC4ODC4NNC4MRAAAMAAA8AAACAAEuAAA2AAD-C4ZPC4YBC4XDC4WRAAAMAAA8AADIAAA2AAD-C48lC47NC4sPC4ffAABuC4lhC4ibAAEAC4kLAACoAAAAC4rDC4qBC4pRAAAMAAA8AAA2AAEuC4yRC4vbAAEAC4xLAACoAAAAC46fC45DC44BC43hAABIAAA8AAAuAAAaAAD-AACAC5ALC4_NAACoAACAAAAIAAB-AABeC5dbC5clC5RJC5QXC5JLAABwC5PNC5MdAAEEC5OZAAEAAAB-AAEwAABeC5bNC5aXC5ZLC5WdAAACC5YZAAEAAAB-AAAWAABeAACAAADsAADqC_YHC_XXC8OVC53dC5klAAAoC5mbAAAiC5yJC5rFC5qZAAB-AAEAC5xZC5uLAADOC5wNAABmAAAEAAEAC52LC51NAACoAAECAABwC6nNC56LAACoC6mZC6BFC5-JAACAC6AbAAFkAAFuC6VPC6MRC6FBAAAkC6LfC6IhAABOC6KDAAAcAAAwAAB0C6UhC6PBAAAkC6TfC6SDAAAqAAAaAAB0AACwC6lfC6eRC6ZDAAAcC6dhC6cBAAB4AAAuAAAwC6khC6jBC6iDAABIAAAaAAAuAACwAABsAAEKC8NJC7ULC6rFAAAgC7TZC7APC63RC6wBAAAkC62fC6zhAABOC61DAAAcAAAwAAB0C65BAAAkC6_fC6-DC69hAAAqAACwAAAaAAB0C7KRC7JBC7EDAAAcC7IhC7HfAAB4AABsAAAwAAAuC7SBC7RDC7QfC7PhAABIAACwAABsAAAaAAAuAAEKC8MlC7vPC7iRC7ZBAAAkC7bfAABuC7hbC7gFC7fZAAFkAAEKAAB0AAACC7uhC7lBAAAkC7nfAABuC7tFC7sbC7rZAAFkAAEKAAACAAB0AACwC79RC78fC7zDAAAcC71hAAB2C77FC76bC75ZAAFkAAEKAAACAAAwAABsC8LfC8KhC8JbC8EFC8DZAAFkAAEKC8IBC8HDAABIAAAaAAAuAAACAACwAABsAAAGAAECC_WlC_VbC-oFC9XdC84JC8VLAAAAC8lfC8YBAAFgC8aPAABaC8gDC8dRAAAcC8fhAADIAACwC8khC8jRAAGqAAAMAADUC8vRC8oDAAAcC8uPC8rBAAAkC8thAAGqAABIAABsC83PC8yBAAAkC82DC81hAADIAACwAAE4AABsC9IPC9DRC88fAABaC8-hAAGqC9ABAAAkC9CDAAAcAABIC9HLC9GNAAACAAECAAAWC9WfC9RhC9MDAADIC9OBAAFgC9QRAAGqAAAMC9VLC9UNAAACAAECAAAWAABsC-nZC-CJC9bNAACAC9vfC9mhC9fBAADWC9hDAAGyC9jPAAG6C9lRAAGsAAAMC9oBAADWC9uRC9rDAAAcC9tPAAG6AADUAACwC95hC9yDAAGyC94PC91BAAAkC93RAAGsAAE4AABsC-BPC-ARC99BAAAkC9_DAAAcAABIAACwAABsC-WPC-NRC-GfAAG6C-IDAAAcC-KBAAAkC-MhAAGsAABIC-VhC-QfAAG6C-SBAAAkC-UDAAGyAAE4AACwC-mfC-fhC-aDAAGyC-cBAADWC-eRAAGsAAAMC-lRC-iBAADWC-kDAAAcAADUAACwAABsAAEKC_EPC-5RC-wdC-tfAABaC-vBAAAkAAB0C-yDAAAcC-4hC-1fAABOC-3BAAAkAAB0AAAwC_DhC_CDC-9dAADIC-_fAAAqC_BBAAAkAAB0AAAaAACwC_UfC_TBC_OhC_JdAAFgC_LDAABIC_NRAAB4AAAaC_SRC_RDAAAcAAAwAACwAAAuAABsAAEMAAEGAABADDuFDDtXDCAVC_vdC_oJC_flAAAoC_hbAAAiC_nZC_kLAADOC_mNAABmAAAEAAEAC_uNC_rLAACoC_tlAAAoAABwAAECDBbJDBaZDAvBDAQDC_9LC_2PAAA4C_4RAAAyC_8fC_7hAABIAACwAABsDAHNDAAPAAC0DACRAAFIDAGfDAFhAABIAACwAABsDAPbDAOlDALPAACyDANfAADWAABsAAAGAAACDAaLDATPAAA4DAZRDAYfDAXhAAFOAAEuAABsAAFGDAkNDAjRDAihDAfPAAC0DAhfAAFSAABsAAEuAAFGDAulDAtbDAoPAACyDAsRDArfAADWAABsAAFGAAACAAAGDBPDDA6LDAzRAAAyDA5PDA4fDA3hAAFUAACwAAA2AAFEDBENDBDPDBCfDA_RAAFIDBBhAAFWAACwAAA2AAFEDBOlDBNbDBMPDBJRAAHUDBLfAABuAAA2AAFEAAACAAAGDBZPDBYfDBTlAABuDBXhDBWRAABOAAFGAADIAAA2AAFEAAEKDB_NDBeLAACoDB-lDB9ZDB8bDBvBDBoDDBlPAACyDBnfAADWAABsDBqPAACyDBuRDBtfAADWAABsAAFGDB3DDB2PDBzRAAHUDB1fAABuAAA2AAFEDB7PDB6fAABuAAA2AAFEAAFuAAEKAABwAAECDDslDDrbDC6PDCjRDCUdDCRBDCIDAAAMDCOJDCLLAAC-DCNhAAGqAAEuDCQhAAGqAAEuDCTfAABaAAA2DCiZDCbfDCYDAAG2DCahAABOAAEuDChBDCeDAAAMDCghAAG4AAEuAAA2AAEKDC5DDC4hDCrBDCodAAE0DCqZAAGyAAEKDC3fDCyJDCvZAAGyDCxdAABaAAEKDC2NDC1LAADEAAAWAAECAAA2AACwAAFGDDqBDDpfDDSDDDJJDDAZAADWDDIdDDDRAAEmDDFLAAGWDDHhAABIAACwAAEKDDLhAABIDDRRDDOdAAEmDDQZAADWAAEKAACwDDeJDDVZAADWDDddDDYNAADcDDcRDDbhAAGqAAEuAAFGAAEKDDoNDDnRDDkdDDjLAAACAAAWDDmZAADWAAEKAAFGAAECAABsAAFEAAEMAAEGAABAAAA-"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1111
