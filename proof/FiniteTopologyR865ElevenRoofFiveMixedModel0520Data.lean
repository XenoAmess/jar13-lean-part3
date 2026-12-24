module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0520

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 896, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [130], [132], [72], [257], [513], [136], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49158, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1539, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨102, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51715, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297475, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12952, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨294918, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨14536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨307915, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3125, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295755, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25347, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨303875, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨58192, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨41808, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249936, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24616, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨198789, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨393219, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197248, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1307, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨297243, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨540678, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543003, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3078, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨24603, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨697088, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27720, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨696344, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3155, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨41006, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696363, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨655365, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41032, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656200, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2565, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨655459, ⟨[(2,6), (3,6), (3,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394024, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨13467, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨44059, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13480, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨44072, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425989, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671747, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨811, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨845, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨394062, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨393302, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24654, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨417816, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨417869, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨14493, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨40989, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2333, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨27677, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655414, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656174, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549637, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198864, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨610304, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨208920, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨590469, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53893, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606851, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,10), (4,10)], [68]⟩⟩,
  .edge ⟨21123, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨541485, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211280, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197763, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨236547, ⟨[(2,6), (3,6), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328104, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20904, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨197808, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨236592, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328142, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨20942, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨352973, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13005, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨328323, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨236032, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235800, ⟨[(1,7), (2,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25445, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨328421, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨197016, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨21221, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1637, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨542213, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197035, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1622, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235819, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2350, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1358, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨26136, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨548936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26189, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨43544, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303131, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨297256, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43563, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209664, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210224, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨210277, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197861, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨210179, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨210472, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨49205, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13518, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨210510, ⟨[(3,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨294965, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208939, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208973, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨197846, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786438, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787973, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨340008, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨394573, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20891, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨328091, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨340046, ⟨[(3,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨339995, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨394520, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210262, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352920, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨25430, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨25392, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨551168, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨235014, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38022, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548893, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354504, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854144, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540725, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26933, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨543016, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786485, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329909, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨342325, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨342278, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329862, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨14510, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨198838, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨211254, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨211205, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨395782, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨294995, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37320, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197069, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨233477, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234827, ⟨[(2,6), (3,6), (1,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237957, ⟨[(2,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42246, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37277, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296264, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨212043, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨396293, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨789040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303920, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨41782, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41733, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591072, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨233571, ⟨[(2,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨631963, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692632, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨590237, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590982, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543235, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697896, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨37509, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42541, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631467, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12971, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨590254, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37294, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211502, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨211528, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨50461, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨788995, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨219744, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨604416, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602184, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198883, ⟨[(2,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨211299, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨217189, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨217091, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657688, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨669848, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212013, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨220240, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨693424, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨591029, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38069, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42293, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697648, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨42323, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50693, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨22662, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨590544, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37584, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BXmXAY3VAJGfAAFlAAAYAAHdAAAWAErLACGDAALFAABiAANNAABKABPJAAkHAARbAACKAATRAAAoAAdhAAajAAXPAADSAAZZAADUAAAeAAcTAAAQAACWAAfTAAAQAAjZAAiPAADIAADcAABGABAhAA1jAAoZAADUAAqPAADSAAsTAAAQAAybAAvRAACAAAxBAAACAACaAA0BAAACAADgAA3BAAACAA_nAA-bAA7RAACAAA9TAAAQAACaAACkAAB2ABCBAAACABIbABFRAACAABHTAAAQAACaABOZABLTAAAQABNPAADIAADeAABGABZbABSHAACKABURAACAABYBABXTAAASAAAKAAAIABvHABuBABdRAAAoABnhABgTAAASABmjABjPAADKABlZAADMAAAeAACWABpTAAASABtPABsZAADIAABGAADcAAAIACFnAB6hAB5BAB0PAAG0AB2ZAAG4AB4TAAASAAAiAAAIACEjAB_PAB-ZAADIAABGACDTACCBAAASAAAIAAFUAACiAAEGADWbACJHAACKACLRAACAACznACcJACPjAAH4ACRNAABKACbBACUFAAAuACYPACXTAAAQAACcACaTAAAQAACcAABMACiPACfhAAG0AChZAADIAABGACuBACtTACmFAAB8ACoNAABKACshACrZAAG4AADYAADWAAAKACyhACxZAAG4AAFAAAFCADVFAC6BAC3JAAAuAC5TAAB8AAAKADUjADLhADEJAC_PAADSADBTAAAQADDZAADUAADCADKTADHPAABQADJZAADkAAFAAAAKADTZADOPAADIADSTADRJAAAQAAFCAADAAABGAABMAABaADYNAABKAD-nADnJADcjAAH4ADmBADfFAAAuADlHADiRAAAoADkTAAAQAACWAACgAABMAD3HADwhADrPAAG0ADtRAAAoADvZAAG4AAAeADyRAAAoAD2PAD1ZAADIAABGAADcAD9BAD8FAD7jAAB2AACiAACgAABkAEqFAEJBAECJAAAuAEETAAB8AEIHAEHRAAAoAAFQAAEGAEpjAEehAETJAEOTAAAQAEQPAADSAESZAADUAADCAEdHAEWRAAAoAEcTAEZPAABQAEbZAADkAAAeAAAyAABkAEoZAEhPAADIAEnTAEmHAElRAAAoAADcAAEGAADAAABGAABMAABaAHZnAFwbAEvRAACAAE1PAEyZAADIAE0hAAG0AABGAFrHAFGJAE5NAAB4AE_BAE8FAACoAE-DAACGAAAUAFBjAABuAFFDAFEFAABiAACMAABMAFahAFJZAAG4AFTBAFSTAFNFAAB8AFPDAAASAFRNAAB4AAAUAAFWAFZDAFWFAABiAFYNAAB4AAAIAAACAFqTAFjBAFeFAAB8AFgDAAASAFiNAAB4AAAUAFpDAFmFAABiAFoNAAB4AAAIAAACAAFYAFvhAFuZAAG4AADQAADOAGghAFzPAAG0AGfHAGIJAGFRAF4NAABoAF6jAAHwAGABAF9DAABSAF_FAACqAAAUAGEDAGDFAABiAACMAABMAGHZAAG4AAAeAGKZAAG4AGeTAGVBAGOFAAB8AGQDAAASAGUNAGTRAABoAAAeAAAUAGdDAGYFAABiAGcNAGbRAABoAAAeAAAIAAACAAFWAAA-AHYHAHLRAGyJAGlNAABoAGrBAGoFAACqAGqDAABSAAAUAGtjAAHwAGxDAGwFAABiAACMAABMAG0NAABoAHAFAG3DAABiAG_BAG6TAAB8AG-PAG9ZAADIAABGAAFYAAACAHKBAHJDAHETAAASAHIPAHHZAADIAABGAAFYAAAUAAAIAHRTAHQZAHPPAADIAADcAABGAHXPAHWjAHVZAADIAABGAACWAADcAAA-AJFNAIIJAHtDAHeBAABwAHgTAAA4AHmRAHjHAABoAHlbAACAAAA-AHoFAABiAHsbAHrHAAB4AADEAAC0AIHFAHwBAAAIAHyTAAA4AIGjAH5PAH2ZAADIAH4hAAC2AABGAIFhAIAHAH9RAABoAH_bAAB4AAAyAIERAIDbAACAAAA-AACUAADAAABMAABaAIwFAIvjAIWZAINDAABiAIVBAIQPAADIAISTAAB8AIUhAAGSAAFYAAACAIuhAIhRAIeBAIbHAABoAIdbAACAAAA-AIgDAABiAAACAInTAIkBAAB8AImDAABiAAACAItPAIqBAABIAIsDAABiAAACAAFWAABGAACYAJEBAJDjAJCDAI7ZAI2hAADMAI4PAADIAI6TAAASAAFYAJBhAI-PAADKAJATAAASAAFWAABGAABaAACYAAFwAADaARcNALTnAJKdAABgAJMLAABKAJOlAACOAJ-JAJlFAJSBAAAIAJeHAJVRAABoAJXDAABiAJZTAAA4AJdbAJcjAABqAABMAAAyAJgDAABiAJkbAJjjAABqAABMAAA-AJ9DAJuHAJpRAABoAJrBAABwAJtjAABqAACQAJ8bAJ3hAJyPAAG0AJ0BAABwAJ2jAABqAACQAJ5BAABwAJ7jAABqAACQAAA-AAAAAKoFAKJHAKCDAABiAKIBAKFTAAB8AKHjAAB2AACYAAACAKnbAKYhAKNPAAG0AKVBAKQTAAB8AKURAKTZAAHkAAFWAAAKAKXDAABiAAACAKeTAKbBAAB8AKdDAABiAAACAKmPAKljAKiBAAB2AKkDAABiAAACAACYAAFYAAA-ALSBAK9HAK8DAKtTAAASAKvRAABoAK7bAK2hAKzPAAG0AK1ZAAHmAAFWAK6PAK5ZAAAqAABGAAFYAAFcAAAAALRbALQDALBTAAASALJPALIRALFhAAG0ALHZAAAeAABGAAAKALPRALOhALNZAAHkAAFWAAFYAAAKAAAAAAA-AAEmAN7FALWLAABKALYDAABiAMcBALbJAAAIAMJjALeTAAB8AL0HALhRAABoALxbALkdAABsALsZALnPAAAqALphAAEwALrlAAGiAAFYALwhALvPAABIAAFWAAC4ALzlAAGiAAGqAL2lAAGiAMIbAMBhAMARAL7PAABIAL9ZAAGIAL_dAABYAAFWAAAKAMHZAMGPAMFRAAAeAAAKAAFYAAG4AAEAAMTHAMMTAAB8AMSdAMPbAABsAMRRAABoAABmAACuAMbbAMWTAAB8AMaRAMZdAABYAACuAAAKAABuANmjANlJAMgTAAA4ANChAMzHAMkRAABoAMsbAMndAABsAMpPAAC2AMrZAAC6AADCAMuPAAC2AMyZAMxdAAH6AAAyAAAeAM1PAAC2AM9bAM8RAM5ZAADGAM7dAABYAADCAACUANBZANAdAAH6AAA-AAHQANWdANNHANGbAABsANIRAABoANMPANLZAABOAAG4AAG8ANRbANQRAABYAACUANVPANUZAABOAAG4AAHOANkZANjPANeHANbRAABoANdbAAAqAAAyANibANhRAAAeAACUAAA-AADAAAC4AAACAN6dANxbANqHAABsANsRAABYANwJANvTAAA4AACUAAACAN5HAN0RAABoAN4TAN3JAAA4AAACAABmAAB0AACSAN9LAABKAQfDAPKBAOBJAABwAO1jAOETAAASAOchAOVbAOMZAOJRAAEiAOLHAAGgAAAKAOOPAADKAOUdAORHAABsAOTRAABYAAAKAAFWAOXlAABMAObHAOaRAABoAAGqAAEAAO0ZAOpRAOgHAABoAOmbAOjPAAAeAOllAABMAAFYAOolAABMAAEAAOxbAOwHAOtPAAAqAOvlAABMAAFYAAAKAOzlAABMAAGqAAG4AO3TAAASAPFbAPEdAO_PAO8RAABYAO-HAABsAAAKAPBRAABYAPDHAABsAAAKAACuAPJRAPIHAABoAABuAABmAP4JAPNTAAA4AP3jAPihAPRPAAC2APhZAPabAPVRAADGAPXdAAH6APZHAAC6AADEAPcdAAH6APgRAPfHAABoAAA-AAC0AAHKAP2ZAPtRAPmHAABoAPsPAPpbAAAeAPrdAABOAAA-AAC8AP1bAP0PAPxHAAAqAPzdAABOAADEAAC8AAGyAAG4AAB2AQedAQdlAQObAQFZAP-PAABOAQAhAABGAQCRAABYAQEHAABsAAHCAQNhAQIPAADwAQKRAABYAQMHAABsAAGaAAG4AQcjAQRTAAEOAQXPAQWHAQVRAABoAAGyAACoAQbRAQaHAABoAACoAAGyAAB2AAEsAAEmARbdARalAQ_bAQkHAABsAQmRAABYAQ0PAQtTAQqhAADwAQsZAABOAAG4AQvhAADwAQzBAQyZAABOAAG4AACUAQ6TAQ5hAQ4ZAABGAAHUAAHSAQ-hAQ9ZAABGAAHUAAHSARRjARCTAAEOARQHARFRAABoARLPARIhAADwARKZAABOAAG4ARPZAROhAABGAAG8AAAeAAByARZHARURAABoARYTARXJAAA4AACwAABmAAByAAAkAAAAASonARfdAABgARhlAACOASnLARyJARrFARmBAAAuARoDAABiARqjAAH4AABMARxDARuBAAACARwjAAH4AACQAAAAASgDAR1FAABiASfBAR4TAAASASMPASDRAR8hAAG0ASCZAR_HAAAoASBbAAAeAAB4AABGASLbASGhAAG0ASKZASJHAACIAAAKAABGAAA2ASeZASVRASUhASRbAAHkASTHAAAoAAB4AAH0ASdbASchASbHASajAAEuAABEAAAKAAH0AAA2AABCAAAIASmBASlFASkjAAB2AABEAAAAAABAAAAEAWyLAVbJAUIFAStTAAAQATlHASwBAAAuASyRAAAoATSbATDZAS2PAACIAS-hAS5lAAE8AS7DAABiAS9jAAC6AABMATADAABiATCdAAA-AADAATRhATMjATHPAADSATJdAAA-ATLDAABiAADCATODAABiATQdAAA-AACSAAG4ATkjATdPATWhAADSATcZATZDAABiATbdAABOAAAyAAG4ATfDAABiATjhATilAACYAAA0AAG8AABmAUHbAToBAAAuATqDAABiAUCjAT3hATuPAADSAT0RATxZAAEcATzdAABYAADCAT2lAACYAAAwAUBZAT-PAT7RAAAeAT9lAACYAAAwAUAlAACYAADiAAG4AUGdAUFRAABYAAB6AACSAAB4AUKTAAAQAUsBAUNDAAACAUrdAUqlAUXHAUSRAAAoAUUbAAA-AUWjAACYAABmAUhhAUaPAADwAUcZAABGAUgRAUfbAABYAAB4AAGOAUpZAUobAUlPAABOAUnjAACYAABQAAB4AAG4AAAkAAAAAVajAVBHAUwRAAAoAVAbAUzdAAA-AU7ZAU6DAU3hAAC6AU5PAACIAAC8AAAAAU_PAU-hAADSAAC4AAC-AAGyAVZbAVOPAVFlAACYAVNDAVMRAVJZAAAeAVLhAADSAAG4AACaAAAkAVYZAVRlAACYAVXDAVWRAVVhAAEcAAC8AACaAAAkAAHKAAB4AAB2AWxjAVqTAVjDAVgBAAASAViFAABiAAAIAVllAAEOAVpFAVoBAAB8AAGMAAAkAWsbAWNPAV6DAVzZAVwHAACIAVyRAAAeAAAKAV5hAV2BAADKAV4FAABiAAAIAAG4AWAdAV9RAABYAV_HAAA-AAAKAWMFAWLBAWEhAABIAWKZAWHHAACIAWJRAAAeAAAKAAC4AABAAAAAAWrZAWqhAWZDAWWBAWTRAAEiAWVHAAEuAAAKAWYFAABiAAAIAWlFAWgBAWdHAAH2AWfRAAGIAAAKAWklAWjdAABGAABAAAGMAWplAWodAABGAAAAAAAkAAIOAAIQAWwRAWvHAAAoAAB4AAA6AABqAY2dAY1lAYCjAW3TAAEOAXhFAXMhAW7PAADwAW9ZAABGAXLJAXGHAXBBAAGiAXDRAAFIAXFbAACiAAAeAXKRAXJbAABYAAB4AAGOAAIQAXgZAXPPAABOAXfJAXSBAAGiAXabAXVHAACiAXXDAABiAXZRAABYAACUAXeHAXdRAAFIAAG8AAB4AAIOAAG4AXtbAXkRAABYAXoBAXnDAABMAAAUAXsHAXrJAACiAAAIAACaAYBHAX8JAXxRAAFIAX3PAX0hAADwAX2ZAABOAAG4AX7BAX6DAABMAAAUAAGyAYABAX_DAABMAAAUAAAIAAB4AYUDAYJPAYGZAABOAYIhAADwAAG4AYPTAYMBAAASAYOFAABiAAB2AYTZAYShAABGAABQAAGkAY0BAYhbAYgJAYZRAABYAYfFAYcHAACsAYeTAAB8AAB6AAAUAABqAYzHAYyJAYnRAYmFAACqAAAUAYtPAYqZAABOAYshAADwAAG4AYxTAYwFAAB8AAAUAABmAABqAAB4AAB-AAAGAAAEA3pTAk4fAdnlAaULAY9JAAAmAY_NAAAGAZFDAZCBAAAcAZEFAAAkAAAIAZnRAZIbAACAAZKHAAESAZSPAZNhAAEWAZPZAADIAZRjAAEaAAC6AZeFAZVBAAB8AZdZAZYjAAEaAZcdAZbhAABGAADKAABkAACEAZmdAZlZAZihAABGAZkjAAEaAAEyAAEoAACgAZ_PAZqhAAEWAZ2BAZtFAAB8AZ1HAZwbAAEAAZyZAADIAZ0jAAEaAAFOAAECAZ-HAZ5jAAEaAZ7ZAADIAZ9bAAEAAAEiAABSAaPHAaCjAAEaAaEbAAEAAaOZAaNnAaIhAAG4AaMBAaLFAAB8AAEyAADKAABqAAAeAaTFAaSBAAB8AABSAAECAb4DAaXBAAAcAaZFAAAkAbJPAachAAEWAa0NAafJAAA4AarRAaibAACAAakHAABoAaqdAanZAADIAapjAAEaAAC6AAA-AazHAauZAADIAawbAAB4AayjAAEaAAEcAAAoAa2jAAEaAbInAa5ZAADIAbBbAa8RAACAAbAHAa_JAAEMAAAIAAAoAbHHAbGRAbFJAAAKAAAIAAEeAAEwAAB2AbLjAAEaAbjJAbONAAA4AbihAbddAbSZAABGAbYRAbVbAACAAbXHAAAKAACIAbcHAbbbAAEMAAAeAAAoAbhnAbgZAAG4AABOAAB2AAEgAb3nAb2hAbnZAAG4AbvbAbqRAACAAbuHAbtNAAB4AAAIAAAoAb1HAb0RAbzNAABoAAAIAAAeAACIAADSAAB2AcwPAb7hAAEWAcXNAb-JAAA4AcWBAcBFAAB8AcLRAcEbAACAAcGHAABoAcIjAAEaAcKZAADIAAC6AcNZAADIAcPjAAEaAcVbAcUnAcTHAAB4AAAoAACwAAEcAAACAcvFAcaBAAB8AccjAAEaAcunAcfZAADIAcnbAciRAACAAcmHAclJAAEMAAACAAAoActHAcsRAcrJAAAKAAACAAEiAAEuAAB-AAAUAcyjAAEaAdOJAc1NAAA4AdNFAc4BAAB8AdMnAdDRAc8bAACAAdAZAc_hAAG4AADKAdCHAAAKAACIAdHZAdGhAAG4AADKAdLHAdKbAAEMAAAeAAAoAAB-AAAUAdmBAdRFAAB8AdlnAdkhAdVZAAG4AddbAdYRAACAAdcHAdbNAAB4AAAUAAAoAdjHAdiRAdhNAABoAAAUAAAeAACIAADSAACwAAACAh1dAfGLAdrJAAAgAdtNAAAEAdzDAdwBAAAaAdyFAAAAAAAIAehFAd2BAAB8AeMRAd5bAACAAeDPAd8ZAADIAd-HAAFMAeChAeBjAABQAABMAAFGAeLhAeGHAAFMAeKZAeJjAADkAABMAACEAADwAegjAeXhAeQZAADkAeSPAABQAeWHAeVbAAA-AAAeAABSAefPAeaZAADIAeeHAedbAAA-AAFKAABSAADwAABMAfFjAfEnAezRAembAABmAesZAepPAADIAerhAAC4AADwAeuHAAFMAeyPAexhAABQAAFEAAEoAe5ZAe2PAADIAe4hAAC4AADwAfDHAfAPAe9hAABQAe_bAAA-AAFKAfCbAAA-AAAeAAECAAE2AACeAhmnAgjPAfKZAADIAfoBAfNDAAAaAfbRAfQbAACAAfSFAAB8AfaNAfVJAAA4AfXHAABoAfZhAAG0AAE8AAAUAfdFAAB8AfnNAfgJAAA4AfmHAfjbAAB4AflhAAG0AAFKAAAoAAAUAgGJAfrNAAA4AfzRAfubAACAAfwHAAAKAfyhAAG0AAE8Af9FAf2DAAAAAf4hAAG0Af8bAf7HAAEMAAAoAAFKAgFHAgEjAgBbAABuAgDhAABQAAFKAACMAAAoAgiDAgVRAgKbAACAAgMFAAAAAgUjAgPhAABQAgTHAgSNAABoAAAIAAE8AACYAgXFAAAAAghjAgahAABQAggHAgfNAgebAAB4AAFKAAAIAAAoAACYAAACAhFRAgmbAACAAg2DAgpBAAAaAg1hAgsZAAC4AguFAAAAAg0HAgxJAAAKAgzNAABoAAAIAACIAADwAhEhAg5ZAAC4AhDHAg8JAAAKAhCBAg_FAAB8AhBNAABoAAAUAAACAACIAADwAhlhAhIZAAC4AhWDAhLBAAAaAhVHAhUbAhPNAAB4AhRFAAAAAhTJAAEMAAAIAAAeAAAoAhkHAhbJAhabAAEMAAAeAhjBAheFAAB8AhiNAhhbAAB4AAAeAAAUAAACAAAoAADwAh0NAhpJAAA4AhvBAhsFAAB8AhuDAAAaAAE2AhzDAhyFAAAAAAF2AAACAAE0AjpbAh4RAACAAiuHAiPZAh8PAADIAiOhAh_jAADkAiBnAAG4AiDJAAEMAiNLAiIDAiHNAAB4AABqAiMFAiLBAAB8AABMAABaAACYAADwAiRJAAEMAithAiWnAiVPAAG0AABOAioLAifDAiaNAAB4AicBAAEUAieFAAByAAAIAinFAiiBAAB8AimjAilPAABQAABOAABMAABaAisjAirNAAB4AADaAACYAABGAjAPAi1nAiyhAAG0Ai0ZAADIAABGAi_NAi4JAAA4Ai-jAi7hAABQAi9ZAADIAABGAAFIAAEIAjohAjnLAjYDAjLNAjGJAAA4AjKZAjJjAADkAAFIAABOAjTJAjOFAAE6AjSZAjRnAAG4AAEIAABOAjXjAjWZAADkAABOAAFIAjiFAjbBAAB8AjhJAjgjAjfZAADkAABOAABMAABSAjmnAjlZAAG4AABOAABaAAAoAADwAkRZAjsPAADIAkQhAjvjAADkAjxnAAG4AkBJAj0NAAA4AkALAj7DAj6HAj5RAAAKAABYAAEGAj_FAj-BAAB8AABMAABaAADaAkPLAkOHAkJDAkINAkHRAABoAABYAABqAkNFAkMBAAB8AABMAABaAACiAACYAADwAk3hAk2PAkVnAAG0AkXjAABQAknJAkaNAAA4AkmLAkhDAkgHAkfRAAAKAABYAAEGAklFAkkBAAB8AABMAABaAADaAk1LAk0HAkvDAkuNAktRAABoAABYAABqAkzFAkyBAAB8AABMAABaAACiAACYAABOAABGAueNAo7FAnCLAk9BAAB8AlnlAlAnAAE0AlCDAAAUAlEjAAHgAlmdAlZhAlIPAAFuAlQRAlLbAABUAlNHAABoAlPJAAA4AABuAlSJAAA4AlYHAlVZAABGAlXbAAA-AAAeAABSAlbJAAA4AlhHAlgPAlfZAAFsAAG4AADKAllPAlkZAAFsAAG4AADKAACSAmPdAlqnAADaAlsDAAAUAl-PAlvZAAFsAl3RAlyJAAA4Al0HAABoAl2bAABUAAEQAl9bAl6JAAA4Al8HAAA-AABSAAGeAmGRAmBbAABUAmDHAABoAmFJAAA4AAEQAmOhAmNbAmKHAAA-AmMJAAA4AABSAAGeAADwAmRDAAAUAmthAmUJAAA4AmiHAmXRAABoAmhbAmcPAmbjAABQAABMAmgZAmfjAAHYAABMAABOAABYAmsbAmrjAmmPAABQAmqZAmpRAAEYAABSAABOAABMAABkAnBZAm4RAmxHAABoAmzJAAA4Am3bAm2PAAAeAADwAABkAnAbAm7JAAA4Am_HAm-PAAAqAADwAABSAABYAABGAnEJAAA4AoCHAnHBAAB8AoBDAnelAnLnAAE2AnNjAAGKAnVPAnUdAnRZAAIMAnThAAGAAAG4AACuAndZAnchAnZbAAFEAnbRAABoAAIEAADSAAH8An0PAnpdAniZAAIMAnknAABaAnmRAABoAnobAACgAAGeAnrRAABoAnzbAnuZAAAqAnyhAnxjAABQAACYAABGAABYAoAZAn3RAABoAn_bAn-hAn7dAACgAn9jAAHYAACYAADwAAGeAAGmAAACAoelAobDAoGnAAE2AoIjAAGKAoSPAoRbAoMhAAGAAoQZAoPdAAIMAACuAAG4AABuAoaZAoZRAoYbAoXhAAF8AADSAABuAAAoAAH8AodBAAB8AAACAo6bAovPAoiBAAB8AoujAotRAomZAAAeAoohAABQAosdAornAAFeAAG4AABGAAAoAACYAo5RAo4jAo3ZAo0BAAB8Ao2hAAEYAADwAAGmAACYAAAoAAEAArDnApqdAo_LAADaApBJAAA4ApllApMhApFPAAFqApHZAABGApLBApKDAAHGAAFiAAIAApaBApPDAAHGApVRApSbAAFeApUHAABoAAByApZHApYbAAEGAAGYAAAoApgRApdbAAFeApfHAABoAACoApkbApjHAAEGAAAoAAICAppBApoDAAHGAAAkAAEsAp0lAptLAAE0ApvJAAA4ApzBApyDAAHeAAAAAAEmAp2JAAA4ArCDAqdLAqKRAp7BAAHcAqFZAp-HAABoAqEbAqBhAAHkAqDPAAAeAADwAACoAqJPAqIhAAG0AABGAABOAqcbAqNBAAHcAqVPAqQhAAG0AqUHAqTZAAAqAABGAAHaAqbZAqaHAqZhAAHmAADwAAHaAABOAABYAqvHAqgRAABoAqubAqpPAqkhAAG0AqoBAqnZAAAqAABGAAEmAqtZAqshAAHmAADwAABOAABYArBbAq6PAq5BAq4RAq1hAAG0Aq3ZAAAeAABGAAAoAAEmArAZAq_RAq-hAAHkAADwAAAoAABOAAA-AAAAAtzDArGJAAA4Ar8LArJBAAHcAr7jArehArNlAAHgArZbArWZArRHAAHYArTRAAEYArVdAAHiAAHaArYPAABQAAGmArdRArcHAABoAACoAAGeAr6ZArpRAriHAABoArobArlPAAAeArnlAAHgAADwAACoAr1bArwHArtPAAAqArvlAAHgAADwAr0PArzdAAFsAAHaAAHCAr5PAr4dAAFsAABYAAG8AAG4AAB2AtYBAsxjAsahAsBPAABQAsRZAsKRAsFbAAEYAsHHAABoAsJdAAHuAAA-AsMdAAHuAsQbAsPHAAHYAAAoAABYAsVRAsUlAABMAAGmAsZbAsYlAABMAAGmAAAeAswZAsnRAsibAsfPAAAeAshlAABMAADwAskHAABoAsmlAABMAAEAAsplAABMAsvbAsuPAstHAAAqAAAoAADwAAGeAAG4AtDRAs6PAs5dAs2bAAAyAs4HAABoAABuAACuAtCZAs9HAABoAtBbAtAdAAAyAACuAABuAAH8AtXbAtOPAtNlAtMdAtJZAADCAtLhAADiAAG4AACuAACYAtWZAtVhAtUlAtTdAABGAACuAACYAADSAAH8AAIEAtyjAtxdAtwlAthRAtebAACWAtgHAABoAACoAtrPAtkhAABQAtqHAtpZAtobAAAqAAICAAG4AAAoAtvZAtuhAABGAAH-AAIAAAEsAAEmAAB2AudlAucdAuBLAt8hAt5PAAFuAt7ZAABGAAFiAuAPAt_ZAAFsAAG4AAHEAuDJAAA4AubjAuKRAuHbAACWAuJHAABoAAByAuUPAuTHAuSbAuPhAABQAuRZAAAqAAG4AAGYAAAoAuaHAuZZAuYhAABGAAHEAAFiAAAoAACwAAAAAAAkA1uLAx7lAxAJAujnAAGoAvpHAumRAAAKAvIDAu7hAuqPAAFYAuybAutjAACYAuvBAAACAuxFAAE6AAB2Au0BAAACAu2FAAE6Au6ZAu5dAABGAABYAAAeAvHZAu-BAAACAvAFAAE6AvEbAvDjAACYAAB2AvGjAACYAAB2AAG4AvWdAvLbAAA-AvRPAvOhAAFYAvQZAAFWAAG4AvVhAvUZAABGAAAeAAG8AvoFAvfhAvaPAAFYAveZAvdbAAE8AABYAABOAvnZAvmbAvjBAAB8AvljAACYAACSAABYAAC4AAAAAwTdAv8hAvtPAAFYAv7bAvwRAAFcAv4DAvzBAAACAv1FAAE6Av3ZAABGAAGOAv6ZAABGAAGOAAB4AwSbAv_RAAFcAwHDAwCBAAACAwEFAAE6AwGjAACYAAB2AwRFAwQZAwLBAAB8AwNPAAFWAwPjAACYAADKAAG4AAECAAB4AwrDAwghAwXPAAFYAwfbAwaFAAE6AwcjAACYAweBAAACAAB2AAB4AwqZAwpbAwkBAAACAwmFAAE6AwojAACYAAB2AAB4AAC4Aw_FAw-bAw3hAwwPAAFYAw2RAwzBAAB8Aw1jAACYAACSAAEIAw9ZAw6BAAB8Aw8jAACYAACSAAC4AAB4AAAAAxODAxHnAxEBAAHeAxGFAAE2AAAIAxNjAxKBAABMAxMFAAGKAAAIAABqAx2dAxpHAxWRAxTnAAF0AxVjAACCAABqAxihAxZZAABGAxfPAxcnAAFqAxejAABQAABqAxhbAAA-AAAeAxkbAAA-AxoFAxnBAAB8AAIGAAGYAx1bAxwRAxtnAAFeAxvjAACWAABqAx0FAxzBAAB8AABSAAECAAB4Ax6FAx5BAAB8AABAAAAAAz9FAzIRAypJAyAHAAAKAyKdAyHnAyEBAAB8AyGbAAFcAAB4AyJbAAFcAAB4AyehAyTPAyOjAABQAyQBAAB8AySDAAE6AABMAydZAycbAyXjAAEYAyZBAAB8AybDAAE6AABMAAB4AABOAyoZAyhBAAB8AyjDAAE6AynPAymbAAAeAAB4AADwAABGAyrBAAB8AzHDAyuHAAD-AzGbAy5ZAyyPAAAeAy4hAy1nAAHkAy3jAAEYAABEAADwAzFPAzAnAy9dAABaAy_hAAG0AABGAzEhAzDjAABQAABEAAG4AAGmAAB4AAGMAz8bAznJAzaPAzNBAAB8AzPDAAE6AzZHAzSZAAAiAzUdAAA-AzYhAzXjAABQAABMAABGAAGcAzcBAAB8AzmZAzfDAAE6AzljAzkHAzjhAAC6AADwAAGcAABMAAGmAz7jAzqBAAB8Az6HAztdAAA-Az5DAz0ZAzxPAAGCAzzhAAHWAADwAz4PAz3hAABQAABGAABOAABAAAGcAABEAAGeA1tDA1ARA0rBA0UdA0DnAAHGA0FJAAACA0TjA0OZA0JPAADCA0LbAAAyA0NHAACUAAB4A0QHAACUA0SbAAAyAAB4AABEA0WHAACUA0iZA0hbA0aPAAAeA0ghA0dJAAACA0fjAAEYAABEAADwAAB4A0qhA0pPA0mJAAACA0ojAABQAABEAABOAABGA0_jA0-JA0vHAAAKA09bA02ZA0zPAAAeA01hAAEYAADwA04dAAFcA08PA07hAABQAABGAABOAAB4AAAIAACQA1sHA1rbA1YBA1FdAAA-A1PZA1IJAAACA1OjA1LPAAHQA1NhAAEuAADwAABEA1XhA1WPA1TJAAACA1VjAABQAABEAABOAABGA1qjA1jPA1iJA1dZAAAiA1fhAABQA1hdAAA-AABGAAAIA1pZA1oJA1nhAAC6AADwAAAIAAGmAACQAAGeAAGcAAAkA3olA3ndA3CDA2hnA10BAAHGA12FAABaA2MPA15hAAFqA2FbA18RAAFeA1-ZAAFoA2EHA2DJA2CjAACiAAGSAAAIAAAoA2LHA2KRA2JJAAAKAAAIAAGuAAB4A2gZA2PhAABGA2XRA2WJA2THAAAKA2VbAAFeAAB4AAAIA2fbA2ejA2dHA2cJAACiAAAIAAAoAAEgAAGuAAGwA29PA2qhA2lBAADiA2njAABQA2pFAAGAAAB2A28ZA2tBAADCA2vFAAIMA27JA22bA2zHAAAiA21RAAAeAAAoA26HA25RAAAKAAGuAAB4AAAIAAG4A3BZA3AhAABGAAG2AAGwA3mFA3FBAAB8A3PhA3MPA3JnAAFqA3LjAABQAAB-A3OZAABGAAGwA3fjA3YRA3TbAACWA3XHA3WJAAAKAAACAAB4A3ebA3dHA3cJAACiAAACAAAoAAGuA3lZA3kPA3jnAAFoAAB-AADKAAG6AAAUAAAEAAAGBMtdBCWLA53NA3unAADaA3wfAAAEA4mlA4PhA30PAAFuA32ZAABGA3-FA39jA36BAACMA38DAAAUAAASAAGkA4OBA4HbA4CHAAA-A4GjA4FDAABMAAFiAAGkA4NRA4MjA4LDAABMAAFiAAGkAAAeAAHKA4bFA4SDAAAUA4WjA4VBAACMAAASA4aPA4ZZAAFsAAG4AABQA4fPA4eZAAFsAAG4A4ljA4kBA4jDAABMAAHEAAC8AABQA5QFA4pDAAAUA5PBA5ARA43PA4uHAABoA4wZAAFsA4yJAAAIA42jA41hAABIAAG4AAEOA4_ZA46bAABUA4-jA49hAAHsAADwAAEOAAGmA5ObA5HPA5EHAAA-A5GJAAAIAAAKA5NjA5MZA5LhAAHsAADwAAGmAAEOAAGeAAASA52BA51DA5kPA5dRA5WZAAFsA5YHAABoA5cjA5bhAAHoAAG4AAEOA5jbA5gHAAA-A5iJAAACAAAKAAGeA5sbA5rjA5qZA5phAAHuAADwAAGmAAEOA50RA5zZA5yjA5xhAAHuAADwAAEOAAGmAAGeAAAkAAE4A__lA8cHA6pfA58RAAESA6UFA5_DAAAAA6TBA6CJAAEmA6KhA6FZAABGA6HPAAEWA6JbAAA-AAAeA6MjAACQA6ObAAA-A6SPA6RZAADIAAEYAABQAAASA6WbAAA-A6chA6ZZAABGA6bPAAEWAAAeA6kjA6fJAACYA6jBA6iDAABMAAD4AAAIA6oPA6nZAADIAAEYAABQA7znA7MJA6tjAACYA69hA6wPAAFqA62FA6zBAAFwA61DAABaAAASA64ZAABGA68BA67DAAACAAFiAAHKA7DFA7ABAAFwA7CDAABaAAASA7FRAAF0A7HbAAA-A7LBA7KDAAACAAGYAAGyA7eDA7PFAABaA7VhA7SZAABGA7UPAAFqAAIQA7dBA7YjAABMA7aRAAF0A7cbAAA-AAA6AAAIA7mPA7hhAAFqA7jRAAF0A7lbAAA-AAA6A7yZA7phAABGA7xBA7wFA7tRAAF0A7vbAAA-AAA6AAD4AAASAAIQA8JJA72jAACYA8AhA75bAAA-A7_RA78PAADOA7-ZAABGAAGkAABmA8IPA8HZA8ERAADQA8GbAAA-AABmAAG4AABQA8ThA8MZAABGA8SPA8PRAADOA8RbAAA-AAA6AAIQA8bPA8WbAAA-A8aRA8ZZAADQAAG4AAA6AAIOA9-FA85nA8gDAABaA84BA8jJAAFwA8thA8mPAAFqA8oZAABGA8sRA8rbAAFeAAAiAAAKA83RA8wbAAFeA8yjAAB2A82PA81ZAAFoAAC6AABQAAAKAAASA9RfA88DAAAAA9AJA8_BAAEmAAASA9QRA9JPA9EhAAEWA9GZAADIA9IbAACAAAHmA9PhA9OBA9NjAACQAABqAAASAAIOAAAKA9nJA9UjAACYA9ehA9dRA9cbA9ZPAADcA9bZAABGAAGkAAB4AAB6A9mZA9lPA9kRA9jbAAAeAAB4AAB6AABQAAG4A99jA90ZA9rhAABGA9zRA9yPA9vDAAIMA9xbAAAeAAB4AAIOAAAKA98PA97hA94BAABIA96DAAGAAAASAAG4AAIQAABqA_MJA-BjAACYA-phA-UnA-FPAAFqA-HZAABGA-PRA-KbAAFeA-OBA-NDAAACAAEoAADgA-TBA-SDAAACAAECAACaA-oRA-nBA-gfA-ZPAAEWA-bDAAACA-dZAABGA-fbAACAAAEoA-iZAABGA-mPA-lbAADcAAB4AAGkAAB2AAB6A-9BA-sDAAACA-2ZA-1PA-0RA-xbAAAeA-zfAADIAAB4AAECAABQA-8bA-7fA-6RAACAAAECAAFgAAEqA_LPA_KRA_FZA_CbAAAeA_EfAADIAAB4A_JbA_IfAACAAAGSAAEwAACaAABQA_-RA_tPA_cnA_RhAAFqA_TbAAFeA_bBA_aDA_XjAABMA_ZZAAFoAAC6AAD4AAAIA_mbA_fZAAAeA_lBA_ifAACAA_khAADcAAG4AAAIA_sfA_pZAADIA_rhAAEWAAHmAAB4A_5ZA_whAABGA_4nA_3DA_2BA_1jAABMAABQAAAIAAD4AAIOA_9bA_8fAACAAAIQAAAiAAAKBBbfBBMnBA5RBAEHAAFMBAePBAHZAADIBARFBAKDAAAABAQBBANbAACABAPjAAB2AAEOAAASBATbAACABAdjBAaDBAXBAACSBAZJAACuAAAIBAcJAACuAAD4AAEOBAsDBAhFAAAABArhBAkZAAC4BAmbAACABAqBBApJAAACAAAiAADgAADwBA4hBAvZAAC4BAxbAACABA3BBA2FBA1JAAEmAAAiAAEoAAASAADwBBDDBA8FAAAABBCjBA_BAACSBBBJAACuAAAIAAEOBBLjBBGJAACuBBKBBBJFAAB2AAD4AAASAAEOBBUFBBTJBBQBAAEmBBSDAAAAAAASAAFSBBaBBBZJBBYDAAACAAE2AAFSAAE4BCVJBBgnBBfjAACuAAEOBCQFBCLRBB2PBBpHBBmBAACqBBoDAAD-AAASBB1bBBsBAAFyBB0DBBvZAAAeBBzhBByjAAGEAAEOAAG4AAASAAB4BB-BBB5HAACqBB9ZBB8bAAFyAAB4AAGmBCKhBCJDBCCHAAD-BCIZBCHbBCGjAAGGAAEOAAB4AAGmAAASAADwBCPbBCOHAAA-AAGcAAGeBCUDBCTBAAACAAE4AAAkAAAOBKAlBGnDBDUFBCbnAABaBCdfAAAABCxjBCohBChPAAGABCjZAABGBCnNBCmJAACeAAAQAAGwBCsNBCrJAACeAAAQBCwPBCvZAAIMAAG4AAG2BDFPBC-bBC9NBC2HAACgBC8RBC5ZAAAeBC7hAADcAAG4AAAoAABcBDERBDDHBDCNAABoAABcAAHIAABmBDTJBDSNBDNHBDKbAACgBDMRAABoAABmBDRZBDQhAABGAABQAAGkAABcAAAQBFGBBFFJBDYjAABMBEEHBDbbAABkBDpRBDkPBDffAABWBDhnAABeBDjNAABoAABcBDmNAABoBDonAABeAABcBD3fBDwhBDtPAAEWBDvZAABGAAAeBDyNAABABD2PBD1ZAADIAAEYAABQBEDnBD-hBD7PAAFqBD9ZAABGAAAeBECPBEBZAAFoAAEYAABQAABmBEefBERhBEIPAAEWBEKZAABGBEMNAABABEQRBEPbAACAAACIAAAoBETNAABABEdnBEcPBEXZAADIBEbRBEabAACAAAEkAAAoAABQAABcBEynBEphBEiPAAFqBEkZAABGBEoRBEnbAAFeAACIAAAoBEtbBEsRAAFeAAAoBExZBEwPAAFoAABQAAEkBFEbBFDNBE8ZBE7RBE4PAAAeBE6hAABGAABQAAAoBFCPBFBRBFAhAADcAAG4AAAoAAGkAABcAAHIAAAQBGmNBF_PBFYhBFLnAAFqBFNfAAEWBFTbBFQHAAFmBFSRAADcAAAoBFXHBFWRAABoAAGyAAHMBFsHBFhbBFcZAAAqBFenAAEGBFgfAAB4AAG4BFjRAABoBFrfBFmZAADIBFqjBFpJAABEAAAQAAEYAAGyBF-RBF1bBFwZAAAeBFyfAACABF0nAAFeAAG4BF9fBF4ZAADIBF8jBF7JAABEAAAQAAEkAAHMAAAoBGlJBGSjBGJHBGEbAACiBGGRAABoBGIfAABEAAGyBGLfAABEBGRZBGOhAABGBGQnAABqAAC8AAHKBGkhBGVZAABGBGdbBGcfBGZHAAB4BGbRAACAAAAoAAHKBGjfBGiHBGhRAABoAAAeAACIAAHKAABQAAAQAADyBJ_JBIuNBHtHBHCbBGtnAAEGBGvfAAB4BG5hBGyPAAFmBG0ZAABGBG4BBG3FAAAIAAFiAAASBHBBBG8FAAAIBHAPBG_ZAAAqAAG4AAHEAAASBHUhBHPPBHGnAAFqBHIfAAEWBHKRAABoBHOBBHNFAAAIAAGYAAASBHRZAABGBHTRAABoAAAeBHgjBHXnAABqBHZfAABEBHbRAABoBHfFBHeBAAAIAAASAAGYBHsBBHjRAABoBHrPBHqZBHnfAADIBHpFAAAIAAGYAAEYAABQAAASBIJhBH8PBHxnAAFqBHzfAAEWBH7RBH2bAADcBH6BBH5FAAAIAAByAAASAAAoBH-ZAABGBIIbBIHRBICfAACABIGBBIFFAAAIAAFiAAASAAAoAACIBItBBIajBINFAAAIBIPfAABEBIRnAABqBIZPBIYRBIXZBIWbAAAeAAByAAG4AAAoAAHEBIsPBIrRBIkZBIfbAAAeBIhfAADIBIjFAAAIAAByBIqbBInfAACABIpFAAAIAAFgAAEkAAAoAABQAAASBJ-FBJbnBJChBIzPAAFqBI1ZAABGBI9HBI8BBI5bAAFkBI7RAACqAAAeAAASBJBRBJAbAAFeAACIAAAoBJaBBJPHBJGbAAFkBJIjAAB2BJOPBJLRAACqBJNZAAFoAAEYAABQBJZRBJSbAAFeBJUjAAB2BJYPBJXZAAFoAAEkAABQAAAoAAASBJ9jBJ8BBJffAACQBJtHBJmhBJjbAACiBJlRAACqAAGuBJsPBJpbAACiBJrRAACqAAGuAAG2BJzhBJwPAABIBJyZAABGAAGwBJ7ZBJ6RBJ5PBJ4bAAAeAAB4AAG2AAAoAAG4AAASAABcAAAUAAAQBMsJBMBNBK2HBKJnBKGbAAEGBKIjAABqAAEOBKfFBKMBAAAIBKeDBKPfAAAABKXPBKSZAAIMBKURAABoBKWbAACgAAGeBKdZBKabAACgBKcRAABoAAGeAAGmAAASBKlfBKkBBKjDAABAAAE2AAE4BK1BBK0DBKtPBKqRAABoBKsbAABkAAGeBKzZBKyhBKxjAAHuAAEOAADwAAGmAAAkAAE4BMAjBK5nAABqBLXfBLKhBLDBBK-FAAAIBLAZAAA8BLCDAABAAAE2BLJDBLGZAAA8BLIFAAAAAAE4AAASBLWPBLRDBLOFAAAABLQBAABAAAE4BLVBBLUFAAAIAAE2AAASAADwBLtFBLiPBLbhAAC2BLhbBLgZBLfRAAAeAAAoAAG4AAEABLsbBLrhBLmBAAAIBLqRBLpZAADGAAGmAAAoAADwAAEABL_DBL-bBL3PBLyhAAC2BL2RBL1ZAAAeAAG4AAAoBL9hBL8ZBL7BAAHuAAE4AAGmAADwAAEAAAAkAAEOBMrfBMqnBMpjBMKFBMHBAAB2BMJDAAAAAAASBMcRBMNbAACABMTZBMQhAAC4BMSPAADIAADwBMVHAAHwBMbPBMaDBMZBAACSAADyAAAUAACIBMoHBMjZBMghAAC4BMiPAADIAADwBMnBBMmDAACSAAAUAADyAAAoAAEOAAE0AAAGAAAQBT1JBRWjBPBBBNsFBM5lBM0LAACYBM2NAAAIBM4fAACQAAAEBM7NAAAIBNnLBNQhBM_PAABIBNPZBNIRBNDHAACqBNFbAAGIBNHnAAB2AAEGBNObBNLHAAC6BNNnAAB2AAEIAABYAABOBNmZBNZHBNURAACqBNYbBNXPAACmAADwAABYBNhRBNgPBNdbAAAeBNfnAAB2AAEGAADwBNlbBNknAAB2AAEIAABYAABGBNrfBNqnAAB2AADaAAAEBOwDBNvlAABMBNxLAAACBOTNBOCHBN1RAABoBOBbBN8ZBN5PAAAqBN7hAAC6AADwBOAhBN_PAAC2AABOAABGAABYBOSbBOLPBOGhAAC2BOKZBOJRAAAeAAAoAABGBORZBOQRBOPhAADGAADwAAAoAABOAAA-BOvfBOunBOhRBOcZBOZHAAHwBObbAACAAAA-BOeHAAHwBOgbAACAAAA-BOpPBOkZAADIBOobBOnHAABuAAAoAABYBOtZBOshAAG4AADwAABOAADaAAAEBPAfBO_nBO0NAABqBO6HBO3RAAHwBO5bAABuAABYBO-RBO9bAACAAACgAAECAABaAAAABQ9FBQ8DBPLlBPGLAACYBPINAACeBPKnAAE2AADaBP9LBPiPBPPhAAGEBPhZBPWHBPTRAAD-BPVbAAGCAABYBPYNAAAUBPeRBPbbAAAeBPdfAADIAAB4BPgfAADIAAGcAABGBPwRBPvZBPmHAAD-BPoNAAAUBPsbBPrhAAGGAADwBPunAACwAAEGAABOBP8bBP7ZBP0NAAAUBP4HBP3hAAC6AADwBP6nAACwAAEIAABOAABYBQfNBQOHBQBRAABoBQNbBQIZBQFPAAAqBQHhAAC6AADwBQMhBQLPAAC2AABOAABGAABYBQebBQXPBQShAAC2BQWZBQVRAAAeAAAoAABGBQdZBQcRBQbhAADGAADwAAAoAABOAAA-BQ7fBQ6nBQtRBQoZBQlHAAHwBQnbAACAAAA-BQqHAAHwBQsbAACAAAA-BQ1PBQwZAADIBQ0bBQzHAABuAAAoAABYBQ5ZBQ4hAAG4AADwAABOAADaAAAEAAASBRVnBRUfBRBNAABqBRPHBRIPBRFRAAHwBRHbAABuAABYBROZBRLbAABuBRNRAAHwAABYAABOBRTbBRSRAACAAACaAAEKAAIIAAD0BTUBBTTlBTSnBRzLBRcFAAF2BRohBRfPAAFqBRlfBRiNAAAGBRkZAAG4AABOBRnDAAACAAAABRwfBRrNAAAGBRvZBRuPAADIAABQAAIKBRyDAAACAAAABSlPBR2hAAFqBSOfBSJHBSARBR7FAACqBR9NAABoBR_DAABWAAAUBSIbBSDFAACoBSFNAAB4BSHDAAEQAAAUAABYBSNbBSMRAACAAAAoAAA-BScbBSTFBSSNAAAIAAAEBSbZBSaNBSXHAAAqBSZRAAAeAAAoAAAEAAIKBSkHBSjRBSgFAACqBSiNAABoAAAEAABYAAA-BTRZBS-fBS5HBSwbBSrDAAEQBStNAAB4BSvFAACoAAAUBS4RBSzDAABWBS1FAACqBS3NAABoAAAUAABYBS9RBS8bAACAAAA-AAAoBTQNBTBFAAAIBTJHBTERAABoBTIbBTHhAAHmAABQAABYBTPbBTORBTNhAAHkAABQAAAoAAA-AAAEAABOAAISAAEOBT0nBTzlBTihBTZPAAFqBThZBTcfAAG4BTgFBTfDAAE2AAASAAIIAABOBTyDBTlFAAE2BTxZBTwfBTtNBTqLAAAGBTsPAADIAABQBTvPAADIAABQAAIIAAIKAAASAAEOAAISBV_NBV-LBULlBT6fAAAGBT8nAAE0BUEFBUDjBUADAAAUBUCBAACMAAASAAISBUKBBUJDBUIjAABMAAISAAAAAAD0BV9jBU-DBU5bBUuZBUbHBUSFAAAUBUYBBUVhAAEuBUXPAAAqAADwBUafAAB4AAIIBUlBBUghBUfRAAHqAAAKBUkPBUjRAAAeAAAKAADwBUnFAAAUBUtnBUsRBUrfAACAAAIIAAAKAAD0BU4PBU3hBUyBAAHoBU0FAAAUBU2nAAG0AAD0AABGAABOBU9RBU8HAABoAAEEAABYBV8BBVfFBVQhBVDPAABIBVPZBVKbBVHHAAEwBVJRAAGIAAAKBVORBVNHAABoAAEEAABYAABOBVeZBVZbBVYPBVVHAAAqBVXRAAAeAAAKAADwBVdRBVcHAABoAAEEAABYAABGBV7fBV6nBVvbBVoZBVlPAADIBVnhAAG4AADwBVuPBVrRAACABVtHAAB4AAAKAABOBV1PBV0RBVzHAABoAAEEAABYBV5RBV4HAABoAAEEAABYAABaAAAAAAASAAEOAAAQBXlfBXknBW9PBWEhAAG0BWkbBWXFBWUlBWJDAAAkBWTBBWMRAACABWOjAAB2BWSHBWRLAAEAAAAQAAAKAAASBWWZAADIAABGBWjLBWaRAACABWiHBWdlAAEABWhDBWgZAADIAABGAAD4AAAKAAAQBW8HBW7RBW0FBWxlBWqDAAAkBWwBBWtjAAB2BWvLAAESAAAQAAASBWzZAADIAABGBW6LBW3lAAESBW5ZAADIAABGAAAQAABYAAEEBXjLBXYbBXNDBXIlBXDFAAAkBXFHAAEABXHRAACAAAAKBXMhBXLZAAG4AABOAADwBXXBBXShBXRZAAG4AABOBXWjBXVFAAB2AAD4AABQAAASBXiHBXhRBXclAAESBXghBXfZAAG4AABOAADwAABYAAEEAAAQAAD6AAAMCWWVB3lTBiidBbbJBZSNBXtfAAAMBXvnAAD6BYXPBXyLAAAQBX-bBX1HAAEEBX3RAABYBX9lBX6hAADwBX8ZAABOAAG4AAESBYKDBYBBAAASBYHhBYEjAABQBYGFAAD4AAB2BYJZAABOAAG4BYQlBYNhAADwBYPZAABOAAG4BYWFBYVHBYURAAAKAACAAAEAAAAkBZRhBYybBYbHAAEEBYdRAABYBYlFBYgLAAAQBYklBYjZAABGAADIAAESBYplBYoZAABGAADIBYxDBYsBAAASBYwjBYvLAAAQAAESAAB2AAAkBZAFBY1LAAAQBY_RBY4HAAAKBY-lBY7DAAD4BY9ZAABGAADIAAEAAACABZElBZDZAABGAADIBZQDBZHBAAASBZPRBZOjBZLHAAAKBZNLAAAQAAEAAAB2AACAAAAkAAG0BZULAAAQBbIlBZXjAAEOBaXDBZaBAAASBZ4FBZdfAAAABZfnAABaBZrbBZmPBZjRAABYBZlHAAEEAABoBZoRAABYBZqHAAEEAABoBZzZBZuPAABOBZyRBZxHAAAKAAB4AACABZ3PBZ2hAADwAAG4AADIBaIhBZ7ZAABGBaBbBZ-RAABYBaAHAAEEAABoBaDPAADwBaHHBaGRAAAKAAAeAAAqBaWPBaLZAABOBaRbBaORAABYBaQHAAEEAABoBaVHBaURAAAKAAGIAAEwAABIBadbBaaRAABYBacHAAEEAABoBapZBagPAABOBaihAABGBaoBBanFBamnAAD0AAG0AAAUAAHoBa9HBa0BBazFBaunAAD0BawRAAAKBayfAAIIAACAAAAUBa6hBa3PAADwBa5RAAAKAAAeBa8RAAAKAAHqBbHFBbCBBbBfAAIIAAB4BbGhBbFPAADwAAAqAAEuAAAUBbafBbZnBbSFBbNBAAD0BbPDAAAABbRjAAISAABMBbUjAAISBbYDBbXBAAASAACMAAAUAAE0AAAGBd7jBb-BBbfnAAISBbhlAAEOBbzhBbkDAAASBbyFBbnZAAIKBbpfAAIIBbtNBbsPAABQAADIBbxLBbwPAABQAADIAAAGAAE2Bb9PBb2ZAABOBb8fBb5FAAIIBb7DAAASAAE2AAG4AAFqBcAlAAEOBcCnAAISBdiLBcxPBcGZAABOBcafBcJNAAAEBcZFBcSHBcNbAAA-BcPRAAAoBcRhAABQAAHkBcYRBcVbAABYBcXhAABQAAHmAABoAAAIBcgHBcdRAAAoBcfbAAA-AACABcqbBcjRAABYBcpDBcoFBcnNAAAUAABoAACqAABWBcwDBcvNBcuFAAAUAACoAAB4AAEQBdhhBdKfBc9bBc2HAAA-Bc4RAABYBc8FBc7NAAAEAABoAACqBdHFBdAZAAIKBdCNAAAEBdGHBdFRAAAoAAAeAAAqBdJNAAAEAAAIBdQHBdNbAAA-BdPRAAAoAACABdaRBdTbAABYBdZFBdYNBdXDAAAUAAEQAAB4AACoBdgFBdfNBdeDAAAUAABWAABoAACqAAFqBd6FBdvhBdofBdnDAAAAAAACBduNBdrZAAIKBdtPAABQAADIAAAGBd5PBd0fBdzDAAAAAAACBd4NBd3ZAABOAAG4AAAGAAFqAAF2BgRBBeWFBd_nAAD0BeBfAAIIBeVNBeIHBeFbAAEKBeHRAACaAACABeQPBeLZAABOBePbBeORAABYAAHwAABuBeURBeTbAABYAABuAAHwAABqBeYDAAASBgKlBfZLBe4NBedfAAAEBefnAADaBetRBemPBejZAABOBelhAADwAAG4BesZBepbAABYBerHAAAoAABuAADIBezZBeyHBexbAAA-AACAAAHwBe3HBe2bAAA-AACAAAHwBfKHBe7bAAA-BfDPBe-ZAABOBfARAAAoBfChAADwAADGBfJhBfGZAABGBfIRAAAoAAAeAAC2BfYRBfNbAABYBfTZBfQhAABGBfSPAABOAAC2BfXPBfWhAADwAAC6AAAqAABoBf1PBfoRBfdbAABYBffZAABOBfnNBfkHBfjnAAEIAACwBfmhAADwAAC6AAAUBfqZAABOBf0HBfzNBfwbBfvnAAEGAACwBfyhAADwAAGGAAAUAAD-BgJhBf4ZAABGBgEHBgDNBf-RBf9fAAGcAADIBgCbBgBfAAB4AADIAAAeAAAUBgIRBgHbAABYAAGCAAD-AAGEBgQLBgPNBgOnAADaAAE2AACeAACYBhnFBgkDBgVfAAAABgXnAABaBgjNBgeHBgbRAAECBgdbAACgAACABgiRBghbAABYAABuAAHwAABqBhmlBhlLBhENBgpfAAAEBgrnAADaBg5RBgyPBgvZAABOBgxhAADwAAG4Bg4ZBg1bAABYBg3HAAAoAABuAADIBg_ZBg-HBg9bAAA-AACAAAHwBhDHBhCbAAA-AACAAAHwBhWHBhHbAAA-BhPPBhKZAABOBhMRAAAoBhOhAADwAADGBhVhBhSZAABGBhURAAAoAAAeAAC2BhkRBhZbAABYBhfZBhchAABGBhePAABOAAC2BhjPBhihAADwAAC6AAAqAABoAAACAABMBiblBiaNBhvLBhsfAAAEBhunAADaAAB2BiHhBhyZAABGBiAHBh5RBh2bAABYBh4nAAEIAAB2Bh7PAADwBh_bBh-nAAEGAAB2AAAeBiGRBiDbAABYBiFPAADwAACmAACqBiZPBiKZAABOBiSRBiNbAABYBiRHBiQnAAEIAAB2AAC6BiYHBiXbBiWnAAEGAAB2AAGIAACqAABIAAAIBihLBigNBiffAAAEAACQAAAIAACYBs6LBlRlBimJAAAQBjSNBipfAAAGBirnAAE0BitjAAEOBjNFBi8RBixHAAAoBi3ZBi0BAADyBi2DAAAUAACSBi7hBi6PAADwAADIAAC4BjMbBjHZBjGHBjBPAACIBjDDAAAUBjFBAADyAACSAAHwBjLhBjKPAADwAADIAAC4AACABjRBBjQDAAASAAAAAAB2BkeHBjVjAAEOBkdnBkAfBjrFBjaDAAAkBjcbAAEABjkPBjfhAADwBjhZAAGmBjjBAAE4AAHuBjqhBjnRAAAoBjpZAAG4AAAeAAC2Bj3PBjubAAEABjwhAADwBj2BBjzRAAAoBj1ZAAGmAADGAAAIBj_hBj6bAAEABj8ZAAG4Bj-RAAAoAAAeAAC2BkOhBkDPAADwBkJDBkGBAAASBkIFAAE2AAAIBkNFBkMBAAE4AABAAAAABkWBBkRDAAASBkVZBkUFAAE4AAAAAAA8BkcFBkbZBkaDAAE2AABAAAA8AAAIAABqBlMnBk3FBkyfBkjBAAE4BklDAAAkBktPBkoZAAGmBkqhAADwBksjAAEOAAHuBkxRBkwbAAGeAABkAABoBk0BAAE4Bk2DAAE2AABABlLBBk6DAAASBlKfBlDPBk-ZAAGmBlCbBlBRAAGeAABoAACgBlJZBlIRBlHbAAGeAACgAABoAAIMAAAAAAAIBlQbBlPjAAEOAABqAAEGBorDBlUJAAAQBmmNBlXFAAAUBl7nBlajAABcBlcBAAASBl6fBltHBlohBlhZAAG4BljRAAAoBllPAAG2BlnbAAB4AAAeBlsPBlrZAAGwAABGAABIBl1hBlwPAAG2Bl0bBlzRAAGuAACqAACiBl5bBl4RAAGuAACqAACiAACQBmVhBl-BAAASBmKHBmBRAAAoBmJbBmIjBmFPAABQBmHZAAEkAAFoAAB2AAFeBmUbBmTjBmOPAABQBmSRBmRZAAEYAAFoAACqAAB2AAFkBmlPBmkZBmdHBmaRAAAoBmcbAACIAAFeBmfBAAASBmjbBmiRAAAeAACqAAFkAABGAAFqBnoHBnNhBmqBAAASBm-jBmtPAABQBmvRAAAoBm3ZBmybAAEkBm2fBm1FAAFgAAAIAACABm9bBm8fBm7FAAByAAAIAADIAAAeBnMFBnLfBnKnBnDPAAHEBnFRAAAoBnHZAAG4BnJbAAByAAAeAABqAABEAAAIBnbPBnaZBnRbAACIBnTRAAAoBnZfBnWBAAASBnYFAAFiAAAIAACAAABGBnnnBnmfBnfRAAAoBnlbBniBAAASBnkFAAByAAAIAADcAAEWAAFqBoUbBoDhBn4jBntBAAASBn3RBnwPAABQBnyZAAEYBn2fBn1FAAGYAAAIAADIAABoBoCnBoBfBoARBn9FAAGYBn_BAAASAAAIAABoAABEAABqBoJPBoIZBoHRAAAeAABoAABGBoTnBoSfBoRRBoOBAAASBoQFAAGYAAAIAABoAAEWAAFqBoqnBopfBoghBoZBAAASBofFBocPAAHEBoeZAAG4AAAqAAAIBooPBonZBokBAAASBomFAAFiAAAIAABGAAFmAAB4AAEGBr_FBqOBBovNAADyBpXPBoyJAAAQBpGjBo1hAABQBpFZBo-bBo5fAAHKBo7HAACIBo9RAAAeAABoBpAfAAHKBpEHBpDRAAAoAACAAAB4AABGBpQHBpPfBpKZAAHKBpOhBpNnAAC8AABqAABGAABEBpWbBpVRBpUfAAGyAABEAABoAACiBp_hBpsHBpbRAAAoBplbBpefAAHMBpkZBphjAAEkBpjJAAAQAABEAADIBprZBpqfBppnAAG4AAFeAACAAAAeBp4bBp3RBpwfAAGyBp2ZBpzjAAEYBp1JAAAQAABEAADIAABoBp-ZBp9nBp8fAAG4AAB4AAEGAAAqBqNnBqMfBqHbBqEHAAHMBqGRAAGyAABoBqLHBqKRAAAoAADcAAFmAAEWAAFqBqQJAAAQBr-jBrTHBq6fBqnnBqWbAAHIBqYNAABcBqgZBqbPAAGkBqdRAAAoBqfhAAG4AADcBqiRAAAoBqmPBqlhAABQAABGAAAeBqxhBqubBqrZAAEkBqtPAABQAAFoBqwRAAAoAAFeBq5PBq4ZBq1RAAAoBq3bAACIAAFeAABGAAFqBrIhBrHNBq-nAABcBrAPAABQBrGZBrDRAAAoBrFbAAEkAACAAADIAABABrSPBrRZBrQNBrNRAAAoBrPbAACIAACAAABAAABGAAEWBr9bBrwRBrjfBrYnAABmBrehBrbPAABQBrdZAAEYAAFoBriPBrhZAAAeAABGAAFqBrrhBrqNBrnPAABQBrpZAAEYAADIAABABrvPBruZAAAeAABGAAEWBr2PBr1NBr0nAABcAABeAABoBr8fBr7nBr6NAABcAABoAABeAABWAABkAABMBs5nBs4fBsljBsSPBsFJAAAQBsHNAABcBsNHBsKZAAGkBsMhAABQAABGBsRbBsQRAABmAABoAACgBsabBsVRAABmBsXHAAHIBsZNAABcAABoBscNAABcBskHBsfRAAAoBsjZBsihAAG4AADcAAAeAACgBsvhBssNBspPAAG2BsrZAAG4AAIMBsuJAAAQAACeBs3PBs2ZBszNAAGwBs1JAAAQAACeAABGAAGAAAAAAABaB1aNBvTlBt4fBs_JAAAOBt1nBtGFBtDDAAAkBtFBAAE4AAACBtMRBtJbAAGeBtLHAAGcAAA-BtiPBtbBBtQhAADwBtSDAAASBtaHBtVZAAGmBtXbAAB4BtZjAAEOAAGGAAD-BthHBteZAAGmBtgbAAB4AAFyAACqBtwHBtlbAAB4BtvBBtoDAAASBtuZBtrhAAG4BttjAAEOAAGEAAAeAAFyBt0BBtzDAAASAAD-AACqBt3jAAEOAACuBuInBuBFBt8BAAE4Bt-JAAFSBuADAAE2AAACBuDJAAFSBuHBBuGDAAASAAAAAAEmBucRBuTDBuMjAAEOBuSJBuPBAAASBuRFAAD4AAB2AACuBubFBuWjAAEOBuaBBuZJAAAIAACuAACSAAAABvSHBu5PBusDBuhhAADwBurZBuqbBulBAAASBunFAAEoBupJAAAiAAEmAACAAAC4Bu4FBuvhAADwBu3ZBu2bBuzBAADgBu1JAAAiAAACAACAAAC4AAAABvRZBvIFBvHbBu-jAAEOBvCDBvBJAAD4AACuBvGBBvFJAAAIAACuAACSAACABvQDBvLBAAASBvPbBvOjAAEOAAB2AACAAAAAAADIAAFMBy3HBxWFBwJJBvYRAAAKBvqPBvfZBvcbAAAiBvefAAIQAACABvphBvinAAIOBvkDAAD4BvmBAAAIBvojAABQAABMAABGBv8nBvzbBvufAAB4BvyZBvxhAAHmAAEWAADIBv7ZBv2BAAAIBv6fBv5hAAG4AADcAACAAAAeBwIhBwHbBwABAAAIBwCDAAD4BwGjBwFZAAC6AAFoAABMAAFeAAFqBxVjBwuhBwbBBwOPAABQBwQRAACaBwWZBwTbAAEwBwVfAAGSAACABwabBwZfAAB4AADIAAAeBwtDBwkZBwfbAAEqBwhfAAFgBwjRAAECAACABwmPAABQBwoRAAECBwsbBwrfAAB4AADIAAAeAAACBxEnBwxRAAB6BwzBAAB2Bw7fBw6ZBw3PAAGkBw5bAAB4AADcAABGBxDPBxCDBxBZBxAbAAEoAACAAABGAAACAAEWBxUPBxTZBxMRBxJBAACaBxLDAAECAAACBxSbBxPBAADgBxRDAAEoAAACAAFeAABGAAFqAACYBycnByFfBxwJBxbjAABqBxlZBxePAAIQBxghAAG4BxkBBxjDAAASAAGAAABIBxvhBxoRAAAKBxqPAAIOBxuDBxtbAAB4AAAeAAIMAABGByEjBx7hBx0ZAAG4Bx2PAABQBx4RAAB6Bx6bAAB4AAAeBx9RAAB6Bx_bAAB4ByDPByCZAAGkAABGAADcAACYBybDByYJByJRAAAKByRPByMhAAIOByOBAAASByQjAABqAACQByXhByWZByVbAAHmAACAAADIAAEWByaBAAASAAEmAAAABy2DByfBAAASBy1JByshByjRAAAKByrbByqjBynPAABQBypZAAC6AAFoAAB2AAFeBy0PByzZBywRAAAKByybAAAiAAFeAABGAAFqAAFwAABaB0rfBzinBzNJBzEhBy9PAAIOBzDbBzARAAA6BzCZAAG4AADQAAA-BzMZBzHPAAIQBzLRBzKbAAA6AAA-AADOAABGBzhjBzYhBzRPAABQBzTZAAG4BzXRBzWbAABmAAA-AADQBzgbBzbRAABmBzfPBzeZAAGkAABGAADOAAA-AACYB0KJBz5DBzyPBznZAAIQBzxhBzqBAAASBzsFAAD4BzwRBzvbAAA6AAA-AAF0AABGBz4hBz3RBz2bAAA6AAA-AAF0AAFqB0JFB0EhBz9BAAAIB0DjB0CRB0BbAAA6AAA-AAF0AABMB0IZB0HPAAIQAAFqAABGAABaB0qjB0bhB0WFB0VRB0UbB0RBAAGyB0TDAAGYAAACAAA-AAF0B0aBB0ZDAAASAABaAAFwB0pPB0kFB0jZB0gBAAHKB0iDAAFiAAACAABGB0oBB0nDAAASAABaAAFwAAFqAACYB1ZRB1CFB1BbB08hB01jB0yPAABQB00ZAAEYAADIB07JB04BAAAIB06DAAD4AABMAACYB1AZB0_PAAAeAAEWAABGAAA-B1YDB1FBAAASB1XJB1QhB1PjB1ObB1LPAABQB1NZAAEYAADIAAA-AACQB1WZB1VPB1UbAAAeAAA-AAEWAABGAAEmAAAAAAESB3knB3jfB2ulB2FFB1gBAAE4B1iDAAAkB10PB1tbB1mRAAGeB1oZAAGmB1qjAAEOB1shAADwAAHuB1vjAAEOB1xZAAGmB1zhAADwAAHuB18RB13bAAGeB17HB16JAAAKAAACAAA-B2EZB2DHB2AjAAEOB2ChAAG4AAHoAABoAAFsB2tDB2IBAAASB2YRB2LbAAGeB2TPB2OjAAEOB2QZAAGmB2ShAADwAAHsB2XHB2WJAAAKAAAIAAA-B2iPB2bZAAGmB2hbB2ejAAEOB2ghAADwAAHsAABUB2sHB2rZB2qJB2njAAEOB2phAAG4AABIAAAIAAFsAABoAAAUB3GhB27FB24PB2zjAABQB21BAAC8B23DAAHEAABMB26ZAAG4AAFsB3FDB3CjB2_PAABQB3BZAAG4AAFsB3EBAAASAACMAAAUB3iPB3hZB3aFB3LBAAHKB3TbB3ORAAAeB3QjAAGkB3SDAAFiAABMB3ZHB3WjAAGkB3YDAAFiAABMAAA-B3cjAAGkB3gBB3fDAAASAAAUAACMAABGAAFuAAAEAADaCKXfCAyNB5jLB3qlAAAGB3sdAAAEB4SDB3vFAAAUB4RBB4IhB35jB30ZAAG6B32PAADKB34nAAB-AAFoB4BRB38bAAGuB3-HAAAoB4AJAAACAACiB4HbB4EHAAB4B4GJAAACAAAKAACWB4MPB4LZAAGwAABGB4QnB4PjAAB-AABQAAFqAAB8B40nB4ZPB4WZAAGwB4YhAAG2AABGB4thB4cZAAG4B4sBB4rFB4gJAAAIB4mbB4jHAAB4B4lRAAGuAAAKB4qHB4pRAAAoAAAeAAAiAAIMAADCB4zBB4yjB4xFAAB2AAGAAABQAADiB5iBB5hFB5MPB45ZAAGwB5LhB5ERB49bAAGuB4_jAAEgB5BHAAAoB5DJAAAIAACiB5GJAAAIB5KHB5JbAAB4AAFeAAAKAABGB5ghB5VbB5QHAAB4B5SRAAGuB5UJAAAIAAAKB5fRB5eZB5ZHAAAoB5bJAAAIB5djAAGSAACiAAFoAAFeAAFqAABaAAHGB9XlB7WFB5nDAAAkB6VRB5qHAAGcB5sbAAGeB6ABB5vjAACQB53PB5yZAAGmB50JAAAIB52hAADwAAC6B55JAAAIB5_ZB5-hB59dAABGAAA-AABQAAAiB6UdB6LZB6EhAABGB6GPAABOB6KJB6JjAABEAABQAAACB6TJB6OjAABEB6SPB6RhAADwAAEuAAHQAAACAAA-B6rBB6YjAACQB6aJAAAIB6qHB6dbAAB4B6lZB6kdB6hPAABOB6jhAABGAABQAAFcB6pPB6ohAADwAAEYAAAeAAAKB7DdB7CHB63ZB6whAABGB6yPAABOB62JB61jAABEAABQAAACB65bAAB4B7BPB68hAADwB7AJB6_jAABEAAEYAAACAAAeAACUB7VnB7UJB7HjAABEB7NZB7MHB7LbAAB4AAAyAACUB7TPB7SbB7RHAAB4AACUAAAyAADCAAACAAHGB8MRB7ZbAAGeB7vJB7cjAABEB7uBB7fHAAGcB7tdB7iDAABAB7oZB7lPAABOB7nhAABGAABQB7sPB7rhAADwAAHWAAGCAAA-AAB8B79PB78BB7zZAAGmB77DB72jAABMB74HAAGcB76hAADwAAC6AAE6AAB8B8LBB8KDB8BHAAGcB8JZB8IdB8FhAABGB8HjAABMAABQAAA-AAAiAAE6AAB8B8sJB8rBB8QDAAGMB8qHB8TbAAB4B8hZB8WPAAGmB8cnB8ZhAAG4B8bjAABEAABQB8gdB8fhAABGAAG0AABaB8pPB8khAADwB8onB8njAABEAAEYAAHkAAAeAAD-AAB8B9WHB9NdB86hB8xZAABGB85BB84DB81PAADwB83bAAB4AAAeAAE6AAB8B9GPB89ZAABOB8_bAAB4B9FjB9EBB9DDAABMAAE6AAB8AAEYB9MjB9LBB9KDAABMAAE6AAB8AABQB9RnB9QbAAB4AAFcB9VBB9UbAAB4AAFcAAB8AAAKB-TJB-GDB9fdB9cFAAAAB9eBAABAAAB8B9tHB9ibAAB4B9oRB9lFAAECB9nBAABSAAB8B9snB9rjAABqAACWAAFeB-BRB92hB91bB9yFAAGYB90BAAIGAAB8AAA-B-AZB97PB96bAAAeAAA-B9_nB9-jAABqAABQAAFqAABGB-FnB-EjAABqAACCAAF0B-OnB-JjAABqB-NBB-MFAAAIAAGKAABMB-SBB-RFAAAIAAE2AAHeCAxnB_sHB_DdB-sDB-ZFAAAAB-bbAAB4B-jhB-eZAAC4B-iBB-hjAACSAACYAAB8B-rPB-mRAAEIB-qBB-pjAACSAACYAAB8AAFYB-4hB-vZAAC4B-xbAAB4B-3BB-2FB-1jAAB2AACYAAE6AAACB_CPB-7bAAB4B_BFB_AjB-_BAAB2AAACAACYAAE6AAFYB_bhB_GbAAB4B_aRB_TDB_KFAAECB_MZAAG4B_SBB_RPB_QjAADKAACYAAFWAAB8B_ZBB_YFB_XjAAB2AACYAAE6AAACAAFcB_rPB_ebAAB4B_qRB_jDB_iZAAGOAABGB_pBB_oFB_nZAAGOAABGAAE6AAACAAFcAAFYCAwRCAPDCACdB_xFAAAAB_7hB_0ZAAC4B_2bAABYB_6BB_5jAACSAACYAAB8CABPB_-ZAABOCAAbAABYAAE8AAFYCAObCAJPCAGhAAG8CAIZAAAeAABGCANhCAMZAAG4AAFWAAFYAAA-CAdhCASZAAG4CAcBCAbFCAYbCAXjAAB2AACYCAajAAB2AACYAAE6AAACCAvPCAobCAnBCAmFCAjZAAAeCAldAABYAABGAAE6AAACCAujCAtBCAsFAAB2AAE6AAACAACYAAFYAAAKAAGoCGWFCEPnCBgDCA3lAAAkCA5dAAAACBVLCBUJCA9jAACwCBPRCBGPCBBHAAAoCBDZAAFiCBFhAAHEAABGCBIHAAAoCBKbAAGYCBOhCBNZAAG4AAAqAABQCBTbCBSHAAByAABoAACWAAA4CBbhCBYPAAHECBaZAAG4AAFsCBfPCBeZAAFiAABGAAFuCEOJCDZLCB-BCBljAAB2CBndAAEmCBplAAEsCB5RCBwPCBtZAAIACBvhAAH-AABGCB4hCBzHAAAoCB1ZAAG4CB3bAAICAAAqAABQCB9bCB8HAACoAABoAACWCCmjCCVRCCCbAAIECCMPCCFZAAH8CCHhAADSCCJlAACYCCLdAACuAABGCCOlAACYCCQdAACuCCUZCCThAAG4AADiAADCCCfPCCYZAAH8CCeHCCbbAABuCCddAACuAAAyAABoCChdAACuCClbCCkHAABuAABoAAAyCC-hCCpZAAG4CCzRCCylCCtbAAGeCCvPAADwCCxHAAAoAAAqAABMCC5bCC4HCC3lAAEAAABMAABoCC9PCC8lAADwAABMAAAeCDYPCDJZCDGRCDDbAAAeCDFlAAGmAABMCDIlAAGmAABMCDRRCDQdCDNbAABYCDPHAAAoAAHYAAHuCDXbCDWHCDVdAAA-AAHuAABoAAEYAABQCENBCDcjAAB2CD6hCDfZAAG4CDxRCDmbCDjPAAG8CDldAABYAAFsCDsHCDpPAAHCCDrdAAHaAAFsCDwPCDvlAADwAAHgAAAqCD5HCD0bAACoCD4PCD3lAADwAAHgAAAeAABoCEMlCEBbCD-RAAGeCEAHAACoAABoCEFZCEEPAAGmAABQCELHCEKRCEJdAAHaAAHiAAEYAAHYAAHgAAHcAAA4CFpdCFglCFfJCEUDAAAACE6LCEpHCEYbAAA-CEgPCEbZAABOCEdRAAAoCEfhAADwAAHkCEiBAAEmCEkRAAAoCEohCEnZAABGAAAeAAG0CE5RCEsbAABYCEyPCEvZAABOCExhAADwAAHmCE4hCE1BAAEmCE3ZAABGAAAqAAG0AABoCFORCE9bAABYCFNBCFGPCFBZAABOCFDHAAHaCFFhAADwAAHmCFMhCFJHAAHaCFLZAABGAAAqAAG0AAHcCFeBCFVZCFSPAABOCFUhAABGAAG0CFdHCFYbAACoCFchCFbPAADwAAAeAAHkAABoAAHcAAA4CFoLCFnJCFkBAAEmCFmDAAAAAAHeAAA4AAE0CGVLCGUJCFxlCFuBAAEsCFwDAAAkAAHGCGLhCF-BCF5RCF2bAAICCF4HAAAoAAEGCF9bCF8HAACoAABoAAFeCGKDCGFRCGCHAAAoCGEbAAGYAAEGCGJbCGIHAAByAABoAAFeAAHGCGTPCGSZCGPBAAIACGRDAAFiAAHGAABGAAFqAAA4AADaCIQLCIPJCHSHCG3lCGcbAAEACGoPCGfRAAAoCGhjAACYCGjZAAGmCGnBCGmhAADwAAEYAAB8CG2BCGrjAACYCGtRAAAoCG1ZCG0hCGxdAABGCGznAAG4AAFeAABQAAAeAAB8CG7DCG6BAAACAAB8CHRnCHQjCHHPCHAZAAH8CHCRAAAoCHEbAABuCHGhAADSAAF8CHJbAABuCHPhCHMZAAG4CHOdAACuAAIMAAGAAAGKAAE2CIOBCHVDAAACCH5lCHkPCHZZAAGmCHjRCHcbAAGeCHehAADwCHidCHhjAACYAAHYAACgAABoCHwdCHvRCHobAABYCHuZCHrhAABGCHtjAACYAABQAAAqAABoCH4ZCH3nCH2RCH1bAAGeAACgAABoAABaAAIMCINnCIMjCIFPCH-ZAAH8CIAhAADSCIEbCIDRAAIEAABoAAFECIHdAACuCILZCIKhAAG4AAGAAAIMAAGKAAE2AAB8AAA4CKWBCJtlCJGdCJFDCIqhCIXZAABGCIhRCIabAABYCIgJCIdHAABSCIfPAADwAAAqAAA4CIpHCIoJCIlbAABkCInPAADwAAAeAAA4AABoCJEJCI3HCIubAABkCIwjAABMCI2PCIzZAABOCI1RAABSAAEYAABQCJDRCI6bAABYCJAPCI9ZAABOCI_jAABMAAHYCJCjAABMAABQAABoAAA4AAAUCJsnCJrDCJaPCJTRCJMhAADwCJObAAGeCJSHCJRJAABSAAA4AAA-CJZbCJYHCJXJAAEQAAA4AABoAABUCJqZCJjRCJebAAGeCJiJCJhHAABSAAA-AAA4CJpJCJoHCJnbAAEQAABUAABoAAA4AAFsAAAUAADaCKVnCKUDCKTjCJydAACSCKAhCJ_JCJ6HCJ3PAADKCJ5ZAAG4AAFsCJ8PAADKCJ-ZAAG4AAFsAAA4CKSPCKLRCKKJCKFHAABSCKJZCKIbAAAeAAA-AABGAAA4CKRbCKQHCKPJAABuAAA4AABoAABUAAFuAAHgAAAUAAE0AAB8CRplCNcdCLpbCLCZCKdhAABGCKfPAABOCLBnCLAjCKxJCKkLAACYCKmHAACiCKsDCKpFAABaCKrBAABMAAB8CKuNAABqCKwRAABYAABoCK_NCK0LAADaCK6DCK3FAABaCK5BAABMAAB8CK8HAAEGCK-RAABYAAAKAAA4AABQAAG0CLoPCLFhAADwCLnjCLmnCLXJCLKLAACYCLMHAACiCLSDCLPFAABaCLRBAABMAAB8CLUNAABqCLWRAABYAABoCLlNCLaLAADaCLgDCLdFAABaCLfBAABMAAB8CLiHAAEGCLkRAABYAAAKAAA4AAG4AADkAADICNbRCMmHCMVPCLuhAADwCLwLAAAoCMADCL3FCL0nAABaCL2ZAABOAAG4CL_BCL6JAABSCL8jAABMCL-ZAABOAADkAAB8CMONCMHJCMEjAAFICMGZAABOAADkCMNFCMKZAABOCMMnAAEIAAG4AAE6CMUJCMRZAABOCMTjAAFIAADkAAA4CMhnCMYNAAEICMgJCMbjAAFICMfhCMeZAABGAADIAABQAAA4CMlhCMkZAABGAADIAAG0CNGZCNFJCMqhAABGCNCnCMxLCMujAACYCMwNAADaAAB4CM7DCM0FAABaCM6BCM3jAABMCM5PAABOAABQAAB8CNBNCNABCM_FAAAIAAByAAEUAAB4CNEPAABOAAG0AAEMCNaPCNJhAADwCNZjCNYnCNXJCNOLAACYCNUDCNRFAABaCNTBAABMAAB8CNWNAABqAAB4AAEMAAG4AADkAADIAACACQMLCNtnCNgNAAE0CNsJCNnBCNkDAAACCNmFAAF2AAAACNrFCNqDAAE2AAAaAAB8AAA4COxPCOQRCNxhAADwCOPZCOCDCN1HAAAoCN_JCN4BAAACCN-FCN7NAAAUCN9bAAAeAAB4AAB8COBbAAAeAAEMCOOBCOFHAAAoCOHbAAAeCONNCOMFCOLJAAAIAAEMAAAAAAB4AAAaAAC4COwbCOhDCOUhAADwCOgZCOXHAACICOfJCOaBAAACCOeFCOdNAAAUAABoAAB8AAAKAAC4COvBCOkhAADwCOuZCOtFCOoHAACICOsJCOrNAAAIAABoAAAKAAAAAAC4AAAaAACACQLZCPuBCPRJCO2DAAACCPERCPDFCO6jAACYCPChCO9HAAAoCO_NAAAICPBbAAFKAAB4AABQAAAACPQbCPPFCPIjAACYCPOhCPLHAAE8CPNNAAAIAABoAABQAAAAAACACPtNCPmRCPdFCPWHAAAoCPYjAACMCPcbCPbhAAFKAABQAABuCPlDCPkhCPhbAAFKCPjHAAAoAAEMAAG0AAAACPsbCPrHCPqhAAE8AAG0AAAKAACAAAA4CQKDCP9RCP8FCPzNAAAUCP7JCP2HAAAoCP6bCP5hAAFKAAG0AAB4AAA4AAB8CQJbCQIFCQBNAAAUCQHJCQGHCQFhAAE8AAG0AABoAAA4AAB8AACAAAAaAADICRoJCRnNCRiDCQ1FCQSjAACeCQUnAAE2CQmRCQhZCQYHAAECCQcPCQbbAAAeAAA-CQghCQfbAAFKAAA-AABQCQlPCQkhAADwAAC4AADICQ0bCQvZCQuHCQrPAAEoCQthAAFEAABQAAFMCQzPCQyhAADwAAC4AADIAABmCRhBCRMRCQ5jAABMCRDhCQ8PAADwCRCZCQ_HAABSCRBbAAFKAAA-AADICRLZCRKPCRHHAABSCRJbAAAeAAA-AABQAADkCRgbCRXPCRQhAADwCRWHCRTZAACECRVjAABMAADkAAFMCRfZCReHCRbhAAFGCRdjAABMAABQAAFMAADIAACAAAB8CRmBCRlFAAAIAAAAAAAaAAAEAAAgCU9LCTaDCSjPCSijCSHJCRwBAAACCSGFCRznAACwCR1hAADSCSFZCR-bCR5HAACICR7RAAAeCR9NAAAUAABoCSERCSBHAAAoCSDNAAAUAAB4AACAAAG4AAB8CShNCSKFAAAUCSgBCSNnAAB-CSXRCSUZCSRHAAAoCSTbAAAeAAEMCSWhAADKAAG4CSfbCScZCSbHAACIAAAKCSehAADKAAG4AACAAAB8AAA4AAEaCTZhCS-NCSnFAAAUCS9BCS8jCSrnAAB-CS7ZCS0bCSvHAAEuCSxRAAEiCSzJAAACAAAKCS6RCS3HAAAoCS5JAAACAAEMAACAAADIAAEaAAB8CTYJCTBBAAACCTXFCTORCTNZCTMjCTHbAAEcCTJnAACwCTLHAAAoAAB4AAEaAADICTWbCTVHCTUjCTTZAAC6AADIAAEaAABoAACAAAB8AAA4AAEWCU8BCU7FCUMPCULjCT0JCThnAAB2CTjhAADSCTzZCTsbCTnHAACICTpRAAAeCTrNAAAIAABoCTyRCTvHAAAoCTxNAAAIAAB4AACAAAG4CUKNCT3hAAEgCT9dCT6nAAB2CT8ZAABOAAG4CUJZCUERCUBHAAAoCUDbAAAeAAEMCUIbCUHHAACIAAAKAACAAABGAAA4AAEaCU6hCUjNCUijCURnAAB2CUhZCUabCUVHAAEwCUXRAAEeCUZJAAAIAAAKCUgRCUdHAAAoCUfJAAAIAAEMAACAAADIAAEaCU5JCUuRCUnHAAAoCUtZCUsbCUrjAAEcAAEaAAB4AADICU4bCU3HCUydAAA-CU2ZCU1jAAC6AAEaAADIAABoAACAAAA4AAEWAAAkAAAcCWVJCWUNCWPDCVuRCVXPCVIHCVFFAAECCVHBAABSAAB8CVWjCVVbCVMZAAAeCVOnAABqCVUhCVRBAADKCVTFAAEyAAB8AAG4AAEAAAEaCVthCViBCVbHAABSCVhjCVgZCVfbAAEiAAEAAADIAAEaCVsFCVlHAAECCVrbCVqZCVpjAAFOAAEaAADIAAEAAAB8AAEWCWObCWNHCWGPCV7FCV0dAACgCV2ZAAEoCV6hCV5jAAEyAAEaAABGCWFBCV-ZAACECWEjCWBdAABkCWDhAADKAABGAAEaAAB8CWMhCWLZCWKjAAC6AAEaAADIAAEWAAESAACACWTBCWSFAAAIAAAkAAAcAAAGAAAmCmIfCdzNCconCYfLCWcdAAAECWelAAAGCXSjCXBDCWiBAAB-CW2bCWlHAAB4CWnJAABqCWzRCWuPCWrTAABmCWtFAAAUAAB8CWyZCWxhAAG4AADwAABOCW1FAAAUAACqCW4JAABqCXARCW7FAAAUCW_HCW-TAAB6AAB8AACsAABYCXNPCXITCXFZAAGkCXHhAABQAABGCXMBCXLFAAB2AABiAAASCXRZCXQhAAG4AADwAABOCYeTCX1FCXqbCXXHAAB4CXdJCXaBAAAICXcDAAAUAABMCXpRCXkPCXhBAAGyCXjDAAAUAABMCXohCXnZAAG4AABOAADwAAFICX0RCXxBCXuHAACaCXwJAAAIAACiCXzDAAAUAABMAABYCYLhCX4ZAAG4CYKPCX7JAAIOCYJBCYCbCX_HAAB4CYBRAAG8AAFICYIHCYHDCYGRAACUAABYAABiAACiAAGiAABOCYdPCYcZCYPJAAIQCYVHCYSRAAGOCYUbAAB4AABYCYbBCYaRCYZbAAAeAACiAAFIAAGiAABGAADwAAEOCZ3JCYijAABqCZqTCYpbCYmRAAA6CYoHAAB4AAAoCZJPCYsZAAIQCYuhAAIOCZADCY1FCYylAAAkCY0dAAAAAABGCY7BCY4lAAGMCY6dAABAAABGCY_HCY-RAAAKAAGIAAH2CZEBCZDFAAAIAABiCZIRCZHHAAAKAAEuAAEiCZdDCZYdCZNFAAAACZPBAABACZXhCZSZAAC4CZWHCZVRAAAKAAAeAACIAABICZcRCZbHAAAKAAA-AABYCZlZCZghAAG4CZkBCZjFAAAIAABiAADKCZpHCZoRAAAKAAAeAACICZyDCZxlCZuFAAAkCZwBAAGMAAB8AAEOCZ2BCZ1FAAAIAABiAAASCbLFCbKTCapBCZ8jAAB2CaWHCZ_bAAB4CaLPCaCZAAHKCaKlCaFDAAAkCaHRAACaCaJhAAC8AAEcAACYCaVlCaODAAAkCaQRAACaCaUZCaThAAG4AADSAAAeAACYCaoRCaZbAAGyCandCagZCadPAAC-CafhAAC4AADSCaiDAAAACamhCalPAAC8AACIAAC6AAA-AAAoCbJDCasdAAAACaulAAAkCbCHCa5hCayZAAG4Ca0bAAB4Ca4PCa3jAABQAACYAABOCbBPCbAZCa9RAAGOCa_bAAB4AABYAABGAADwCbIRCbHbCbGjAABmAACYAAA-AAAoAAACAAAQCcnTCbwHCbPbAAB4CbvBCbuDCbXjCbUdAACSCbWRAAB6AABYCbjhCbaZAAG4CbePCbdlAADiAACYCbiRCbhlAAAwAACYAAAeCbtPCboRCbnlAAAwAACYCbsZCbrdAADCAABYAAEcAADSAABiAAAuCcmBCclRCcGbCb1jAABmCb9PCb8DCb5hAAG8Cb7lAAA0AACYAABiCcFhCcAZAAG4CcEDCcDdAAAyAABOAABiAADSCcWZCcJhAAG4CcPjCcODCcNdAACSAAA-AABiCcVPCcUdCcTDAADCAABiAAA-AADSCckPCcdhCccDCcbdAADAAAA-AABiCcjlCciDCchjAABMAAC6AABiAAE8AACIAAAoAAAuAAAQCdydCdxlCcsLAAAECdiJCc1DCcwBAABACcyFAAAACc0jAABEAAB2CdhFCc4BAAAICdgTCdNPCc8ZAABCCdGRCc_bAAA2CdBhAAH0CdDHAAAKCdFjAABEAAEuCdIhAAH0CdMbCdLHAAB4AAAoAAHkCdXRCdQbAAA2CdWhCdTZAABGCdVHAAAKAACIAAG0CdfhCdaZAABGCdeHCddbAAB4AAAeAAAoAAG0AAASAABiCdqFCdlDAAAACdpBCdojAACQAAH4AAACCdwBCdvDCdujAABMAAH4AABiAAAuAACOAABgCj9nChWFChVLCe0DCd5dAAAACd7lAAAkCeXbCeGjCd_HAAByCeFRCeCTAABmCeEJAACwAAA4AABoCeWTCeJHAAByCeVRCeQPCeNZAAAeCePhAAG8AABGCeUhCeTZAAG4AABOAADwAABoAAEOCezHCeyRCelPCegTCedhAAHSCefZAAHUAABGCeihAAHSCekZAAHUAABGCetTCeshCepBAACUCerZAAG4AABOAADwCexhCewZAAG4AABOAADwAABYAABsCgKBCfdJCe4dAAEmCe6lAAEsCfKbCe9jAAB2CfJTCfEPCfBRAAGyCfDHAACoAABoCfGHAACoCfIRAAGyAABoAAEOCfUZCfNhAAG4CfTPCfSRCfRHAAGaAABsAABYAADwCfcPCfbhCfaRCfZHAAHCAABsAABYAABGAABOCgJTCfgjAAB2Cf2hCfjZAAG4CftRCfmbAAGyCfoPAAC8CfsHCfrdAADEAABOAAAqCf1HCfwPAAC8Cf0bCfzdAAA-AABOAAAeAABoCgIPCf5ZAAHKCgBbCgAdCf9RAAC0Cf_HAAA-AABoAAH6CgHRCgGdCgFHAADEAAC6AAH6AADGAAC2AAA4ChUJCghjCggTCgTbCgQRAABmCgSHAABuAABoCgVdAACuCgbPCgaRCgZHAAAKAABsAABYCgfRCgeHAAAKAABsAABYAAASChTTCg8hCglZAAG4CgxRCgqbCgplAAGqAABMCgsHAAAKCgwPCgvlAAFYAABMAAAqCg7HCg2bCg1lAAEAAABMCg6PCg5lAAFYAABMAAAeAABoChEbChDlChAHAAEAChCRAAGqAABoAABMChOZChNPChIdAAFWChMHChLRAAAKAABYAABsAADKChSRChRHAAAKAAGgAAEiAAASAABwAABKCj8LCj7DCi4BChvjChcdAACSChmbChfHAAB0ChlRChiTAABmChkJAAACAAA4AABoChuHChtRChqJAAACChsTAACUAAA4AABYAABsChxJAAACCi3TCiWhCiDdCh2ZAAC4Ch4PAADACh-HCh7bAAA-Ch9RAACUAAAeCiCRCiBbAAAyAAAqAABoCiNHCiKbCiHPAAHOCiJZAAG4AABOCiMRAACUAABYCiVbCiURCiRPAAG8CiTZAAG4AABOAABoAABsCimHCilPCiebCibZAAHQCiddAAA-AAH6CigRAACUCikZCijdAADCAABYAADGAAC2Ci2RCivbCiuPCirZAAAeCitdAAAyAAH6AAC2Ci1dCi0PCizZAADCAAC6AAC2AABsAABoAAA4Cj6JCjNjCjEHCi9bAABuCjDTCjARAAAKCjCdAACuAABYAAB8CjMTCjHdAACuCjLbCjKRAABmAABoAABsAAB8Cj5TCjkHCjjlCjSbAAEACjahCjVZAAG4CjXPAAFYCjZRAAAKAAAeCjcRAAAKCjiPCjhZCjgdAAFWAABYAAGIAABIAAGiCj4RCjpbCjolAAGqAAGiCj3dCjwZCjthAAC4CjvPAAFWAABICj2PCj1hCj0lAAFYAAGiAAEwAAAqAABsAABoAAB8AAAIAABiAABKCmHdCmGLCmFlClWJCktFCkEBAAEmCkaHCkHbAAA-CkJDAAAACkZTCkSPCkNRAAAKCkPhAAFYCkRZAAFWAAHkCkURAAAKCkYhCkXZAABGAAAeAAG0AAASCkcDAAAACksTCkrRCkgbAAFcCkmhCkjPAAFYCklZAABGAAAqCkqPCkpZAAFWAAHmAAG0AABoAAASClNHCkwbAAA-ClAhCk7TCk0PAAFYCk2jAACYCk6BCk5DAAACAABiAAB2Ck_BCk-DAAACAABiAAB8ClMPClFBClEDAAACAABiClLTClIRAAAKClKZAAFWAAHkAAB8AAG0ClVDClQBAAACClUTClTjAACYAAB2AAB8AABiClwFClZDAAAAClpHClcbAAA-ClihClhBClgjAACQAABqAABwCloPClnBClmjAACQAABqAABwAAG0ClvRCluBCltjAACQAABqAABwAABoCmEBCl5HCl4DCl1bAAA-Cl3jAABMAABqAABiCmDRCmCDCmBTCl-bAAAyCmAjAABMAABqAAA4AABiAABoAAAIAACOAABKAABgCvKlCvJdCqmLCn5nCmONAADaCnMJCmlFCmSBAAFwCmUjAACYCmWDAABaCmeZCmZhAABGCmdPCmcTAAFWAAASAADKCmkhCmjPCmiTAAFYAAASAADIAADMCmnjAACYCnBZCmqhAABGCm4RCmzTCmuPAAFWCmyBCmxDAAACAABiAABICm3BCm2DAAACAABiAAB8Cm8BCm7DAAACAABiCnAHCm_bAAA-AACAAABoCnLDCnEBAAACCnKPCnJTCnIhAAFYAAGSAAB8AADIAABiCnoDCnPFAABaCnnBCnmTCnTjAABMCnhPCnWhAADACncHCnZRAACUCnbbAAA-AACACngRCnfbAAAyAAB4AABoCnlZCnkhAABGAAC2AADIAAA4AAAICn4BCn3TCnyRCnxFCnubAAC0CnwHAADEAAB4AABiCn2HCn1bAAA-AACAAABoAAA4AABwCpjbCo0hCn9HAAA-CoLRCoGTCoBPAADcCoDjAACWCoFZAABGAADICoIZAABGCoKPAADcAADIColJCokNCoZFCoQBAAAICoSDAAAUCoYTCoVPAAFYCoXZAABGAADIAAASCojDCocBAAACCoiTCofPAAFYCohZAABGAADIAAB8AABiAABoCozNCouBCotjCoqDAABMCosFAACMAABiAAHwCoyFCoxDAAAUAABSAACqAABoCpiPCo3HAAA-CpPJCpOZCo7TAAFWCpFBCo-DAAACCpEFCpBNAAAICpDRAAAeAABoAABiCpNFCpMDCpJNAAAUCpLRAAAeAABoAAASAAB8AAG4CpTRCpSZAAAeAAG4CphNCpgjCpbBCpYDAABMCpaFAACMAABiCpfDCpeFAAAUAACqAABSAAHwAABoAAG0CqlRCqgPCprHCpohAADOCpqZAADQAAG4CqRJCp-hCpvTAAFYCp3BCpyDAAACCp2FCp1NAAAIAAB4AABiCp9FCp8DCp7NAAAUAAB4AAASAAB8CqQZCqHBCqCDAAACCqGFCqFNAAAIAAB4AABiCqJTAAFWCqPFCqODCqNNAAAUAAB4AAASAAB8AAG4CqfNCqaBCqZjCqWDAABMCqYFAACMAABiAABuCqeFCqdDAAAUAACGAACoAAB4CqkZCqjhAABGAAG0AADIAACACtMDCr9bCr8NCrXnCqsFAABaCrOBCqvjAABMCq7hCqyZAABGCq6PCq1TAADACq3HAAEGCq5RAADcAAAoAADICrHJCq-HAABkCrGRCrBTAAAyCrFPCrEZAAAeAADkAABQAAAoCrNTCrMPCrLZAADCAADUAADSAAAQCrWJCrVTCrSHAAEGCrURAAFQAAAoAAB8AAAuCrvJCrgHCrbBAABkCrdFAACgCrfjAACiAAB2CrohCrnRCrkPAADcCrmZAABGAADIAAAoCruPCrtRCrsZAAAeAAG4AAAoAAG0Cr7jCryBAABMCr6FCr1HAACgCr5RCr4TAACWAAAQAAAoAAAuAAH4AABKCtLHCtKRCsjnCsCFAABaCseBCsFjAABMCsPhCsIZAABGCsOPCsLTAADACsNJAAFCAAAQAADICsXJCsSTAAAKCsWPCsVZAAFAAADkAABQCsdPCscTCsbZAADCAADUAAAQAADSCsiJCshTAAAKAAB8AAAuCs7JCs2PCsrBCsohAAFCCsqZAAFAAAG4CstTAAAKCs1FCs0NCsxhAADWCszZAADYAAG4AABKAAB8Cs6hCs5ZAABGAADIAAG0CtJjCtINCs_BAABMCtHFCtEPCtDTAACcAAAQCtGTAACcAAAQAAAuAABKAAH4AACAAACKCvIFCvHNCuGJCt9bCtoHCtTnAAEGCtfhCtWjAACiCtcPCtZTAAFUCtbBAAAIAAASCteZAABGAADICthBAAAICtnPCtmZCtlTAAAiAAASAAG4AAG0CtqBAAAICt8RCtzhCtyTCtvPAADcCtxZAABGAADIAAASCt7TCt2jAACWCt6PCt5ZAAAeAADMAADKAAASAAAoCuFHCuERCuBBAAAICuDTAAAKAAASAACAAACKCuyHCuXhCuWBCuRbCuMZAABGCuQTCuPPAADeAADIAAAQCuVRCuUTAACaAAAQAACAAAACCujjCuiBCubnAAB2CudbAACkCuhRCugTAACaAAAQAACAAAACCuxZCuwPCuvTCuqbCupBAADgAAACCuuRCutBAACaAAACAACAAAAQAADSAADUCvGbCvFRCu8hCu7TCu4ZAABGCu6PAADcAADIAAAQCvAjCu_TAACWAAAQCvEPCvDZAAAeAADUAADSAAAoAACKAABKAABiAAAWAAAY"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0520
