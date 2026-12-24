module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1448

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1344, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [136], [132], [257], [68], [258], [260], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532534, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨25800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279752, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨280144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨30848, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22656, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨12328, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨112992, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨25758, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28744, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536648, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100680, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨98331, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163864, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨192592, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨189648, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨700496, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23592, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨951504, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21728, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨184400, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨340352, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328104, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨26792, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21200, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20552, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨26118, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13440, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨190024, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189574, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨312016, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166096, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨537296, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14560, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨611096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨675864, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨405528, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨340760, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨12976, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨27184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295600, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨344912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283776, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨119632, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307200, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨99096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨121088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨577536, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨125224, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨344147, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559640, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23064, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196693, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨186880, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨191016, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329219, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨166022, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164227, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨166219, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨296472, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨25861, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197016, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198813, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨176176, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨100485, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨279813, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100939, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨394499, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨98947, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨100893, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25939, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199173, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨165163, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨166958, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨99624, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨101421, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165416, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311685, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311763, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311942, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344779, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557086, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558381, ⟨[(1,6), (4,6), (0,7), (3,7), (1,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557445, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558262, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410312, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199733, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨29061, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410373, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99507, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨278582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨281136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282664, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨327731, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨346627, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨99557, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656739, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558304, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589907, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165094, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨538752, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539160, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788648, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533765, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533843, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124232, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189771, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨184326, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557523, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20869, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118789, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124037, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164309, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨99029, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨557776, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13848, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨15432, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295347, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨566555, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨411907, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411800, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120160, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120419, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327781, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557702, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558638, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99883, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨21126, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25262, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279214, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610688, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨598440, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610947, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨598699, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨25005, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328363, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨278957, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656133, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨222725, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218669, ⟨[(1,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21805, ⟨[(1,6), (4,6), (0,7), (3,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨677416, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨22062, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨676480, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨20510, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21686, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598832, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨610331, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨599555, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨21277, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598067, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨25397, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664232, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656072, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313627, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340611, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨406144, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨340045, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨676227, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨222544, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221237, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217117, ⟨[(1,6), (4,6), (0,7), (2,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565936, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560168, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197325, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨26931, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198245, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨664835, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨100563, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨566808, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨187440, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨611507, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨166472, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨664728, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279710, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328859, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨599195, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨185952, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164685, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨346267, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177664, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BIwVAXXlAKEdAEXPABeNAAHHAAAUAAJLAAAGAALfAACGAANXAAAaAA5JAAQTAAAYAASjAABUAAsRAAfFAAWBAAD2AAYZAACsAAebAAbhAABYAAdDAABEAABkAAAoAAhhAABYAArnAAqBAApDAAmbAAEAAAoZAACsAAAoAADOAAECAADGAA4hAAzBAAwDAADKAAyFAADMAADOAA3FAA2DAABEAAAOAAAcAABMABdjAA8TAACuABcnABLRABEBABBFAAD2ABDDAAD6AADOABGhAABYABKDABJFAADQAAD-AABGABTFABODAADQABSBABRhAADMAAC4AAAOABbBABWZAACsABaDABZhAABkAAC4AADOAAAcAADSAABKABgXAAAaAC6TABjjAACuABlfAACGACTHABoJAAAQAB6FABrLAAAuAB5nAByBABvRAAD2ABxhAADMAACiAB0DAACmAB4RAB3hAABYAABkAADoAAFIACGhAB9LAAAuACFnACARAABYACEBACDDAADcAABEAAAcAAFIACSnACJZAACsACRBACMLAAAuACQRACPDAAAOAABEAACiAADWAAFIAC5nACkFACdRACYBAAD2ACaDAACmACchAABYAABkACfDAACmACjhACiBAADMAADmAAA2ACshACnRAABYACrDACqBAADcAAAcAADkAC4JAC3BACwZAACsACyLAABCAC2RAC1DAAAOAADkAAA2AAA-AABKAACqADuRADVFAC-BAAD2ADAfAACGADMHADLJADELAAAuADGjAADEADIDAAHwADKhAABYAABkAAAkADUnADPhAABYADTDADSjAADQAAHsAAD4AACqADXfAACGADjHADiJADbjAADEADdhAABYADhBADgDAAAKAADOAAECAAAkADtnADmhAABYADsjADrBADqDAAD6AADOAAA-AAHsAACqAEWJAEDjADyHAADEAD0fAACGAD8DAD3FAADQAD7hAD6BAABkAAAcAAA2AEChAEBBAEAFAADMAADOAAAOAAA2AEFfAACGAEVHAEOFAEJDAAHwAENhAEMBAADMAAAOAABMAEUBAEThAESDAAHyAADOAABMAAAcAAHsAAAkAEZXAAAaAHDNAEcLAAAGAFGJAEfTAAAYAEhjAABUAFFnAFEfAElHAACqAE3BAEsFAEpRAAD2AErhAADMAABMAE2DAEvhAADKAE1RAEybAAEAAE0ZAADAAAAoAABMAADOAE_RAE6hAABYAE-DAE9FAABEAAECAABkAFDDAFCFAABEAAAcAAAOAAB8AADGAFyfAFJHAAC0AFxTAFMjAACuAFkFAFTBAFQRAAD2AFShAADMAADuAFbbAFWDAAB4AFaRAFZhAABYAABkAAAKAFjnAFeDAACmAFiRAFhZAADAAAAoAAAKAADIAFwDAFrhAFoBAADcAFqRAABYAAAcAFvRAFuBAAAOAADwAADuAADiAAAQAHCnAGVFAF6BAF3RAAD2AF5hAADMAAAmAGIjAF9TAACuAF_DAADQAGHHAGCZAAByAGGRAGFhAABYAAD8AAAOAAAQAGUHAGTTAGMDAACmAGOZAAByAGSRAGRhAABYAABkAADgAAB8AABKAG9HAGqTAGZjAACuAGbZAAByAGjhAGeRAABYAGiBAGhDAADcAADeAAAcAGpBAGoDAGnRAAAOAAAmAADeAAD0AGsZAAByAG8jAG1RAGwhAABYAG0BAGzDAAD6AADOAAD0AG7BAG6DAG5hAABkAAAmAADOAAAcAAB8AHBTAHAjAACuAABKAAAQAAHWAIhTAHGjAACuAH6JAH5HAHKfAADqAHmFAHNLAABCAHdRAHQBAAD2AHWbAHThAABYAHVDAAB4AABkAHcnAHZDAACmAHbhAABYAABkAAAEAHlhAHknAHhBAADMAHjDAACmAADgAAHWAAAmAHuhAHpRAABYAHtBAHsDAADcAADeAAAcAH4BAHxLAABCAH3nAH2RAH1DAAAOAADeAAAmAAHWAAD0AAA6AIgfAIfnAIKFAIDBAIARAAD2AIChAADMAACiAIFDAACmAIJRAIIhAABYAABkAADoAIeHAINLAAB2AIVhAIQRAABYAIUBAITDAADcAABEAAAcAIdBAIYZAADAAIcDAIbRAAAOAACiAABEAADWAAA6AAFIAACMAKDJAJWjAJVHAImLAACAAJAFAI9nAIqDAADQAI0BAItRAAD2AIvZAACWAIxhAADMAIzfAABKAAAmAI2ZAACWAI8RAI5hAABYAI7fAABKAAD8AAAOAI_fAABKAAHWAJCfAABKAJUnAJLRAJGhAABYAJKBAJJDAAD6AADOAAD0AJTBAJOZAACWAJShAJRDAABkAADOAAAmAAAcAAHWAAA6AKCfAKBnAJqFAJfBAJcRAAD2AJehAADMAABMAJpHAJiLAAB2AJkDAAEaAJoRAJnhAABYAABkAAAOAAA6AKAHAJtLAAB2AJ1hAJwRAABYAJ0BAJzDAABGAADOAAAcAJ_BAJ4ZAADAAJ-DAJ9RAJ8bAAFyAACQAABMAADOAAECAAA6AADGAAB8AAAkAPinAKzLAKINAAAIAKcHAKLfAAB2AKNPAAAuAKVjAKQTAACuAKSJAACAAKUXAACoAAAkAKXXAACoAKbJAKaTAABCAAB8AACMAKoJAKfjAACAAKhXAACoAKnPAKkfAACGAKmTAABCAAHsAAA6AKqXAACoAKyPAKtfAACGAKxjAKwTAACuAAAkAABKAAA6AONbAMYPAK3fAACGAK5XAAAyALlTAK8jAACuALYhAK_RAABYALFDALCBAADcALEFAACmAAAcALLNALIHAAC8ALKJAABuAABKALTHALOJAAAQALSFALRBAAEkAADoAABEALXFALWBAAEkAADmAADkALeNALbJAABuALdHAAC8AABKALgZAAB6ALkHALjJAAAQAABgAAByAMFRALohAABYAMCjALvHALsJAADEALuNAAC8AAAkAL1BALyDAAD6AL0FAAFSAADOAL9FAL4DAAE-AL8JAL7NAAFIAAD4AABGAMBJAMANAAFIAAA-AAD-AMEZAAB6AADYAMPHAMMjAMJJAADEAMLNAAC8AAAkAMOZAAB6AADYAMRZAAB6AMXJAMWjAMVNAAFIAAByAADYAADUAMaXAAAyANiTAMdjAACuAM_RAMghAABYAMwBAMjFAAFSAMlDAAAOAMvfAMsHAMpJAADqAMrNAACqAABEAMuZAACyAAAgAADeAM6fAM3HAM0JAADqAM2ZAACyAAAgAM5ZAACyAAAgAM-FAM9DAACmAABkAAD0ANVfANSHANDJAADqANFNAACqANNBANMhANJDAADcANLFAAEkAABEAACiANRFANQDAACmAADoAAAcANUZAACyAAAgANhhANcDANZBAADcANbFAACmAAAcANgFANfBAAEkAADgAADeAAAmAOMZAN9RANmhAABYANofAACyANwBANvjANsDAAD6ANuFAAFSAADOAAB8AN8jAN3HAN0JAACYAN2NAAA0AAAkAN7DAN6FAAE-AAD0AAD8AAB8AN_fAACyAOLjAOGHAODNAAA0AOFJAACYAAAkAOKJAOJNAAFIAAA6AAAQAAB8AAAgAOPXAACoAOlPAOkNAObTAOUJAABuAOWfAACGAOYjAACuAOaHAAC8AABKAOjJAOejAAFIAOgfAACGAOiHAAC8AADaAACeAAFMAPhZAPUTAPTNAOqJAABuAPAFAOtDAACmAO3RAOwBAAH4AOyhAABYAO2HAO1jAACuAABkAABsAO_HAO-BAO7fAACqAO9hAAEkAAAmAAHeAABsAPSHAPRDAPKBAPFRAAAOAPHhAADcAPJfAACqAAAmAPQRAPNhAABYAPPfAACqAAD0AAAcAAAAAABsAAFMAPgHAPfJAPafAPZNAACqAAFMAPejAPdNAAFIAAFMAAB8AACeAABsAAAeAQePAPlfAACGAQDHAPoLAAAuAP2JAPrjAADEAPtTAAAQAP1XAPwNAAA6AP0bAPzZAAB6AADAAAAEAADGAP6bAP5ZAAB6AADAAQCNAQBjAP-TAACuAQAXAAA6AACeAADIAAAEAQdZAQcNAQRJAQOLAQJTAABCAQLXAAAiAQNjAACAAADGAQQbAAB6AAC-AQTbAAB6AQbLAQajAQXTAACuAQZXAAAiAADSAABKAAC-AACqAADAAVKZATTfARSLAQjHAAB2AQpjAQmJAACAAQoTAACuAAAQARNTAQsJAABCARMNAQ9hAQwRAABYAQ4DAQzFAAF0AQ1BAADcAQ3XAAAiAAAcAQ8FAQ7BAAF-AAAKAAE-ARFFARERARBBAAE4ARDDAAF0AABkAADuARLBARKDARJRAAAOAADuAAE-AAEkAAFIARRNARQXAAAiAADGAAHAARUbAACyATSNASjJARcTARZHAADqARbXAAAkAABsASAjARfHAABKARxRARoDARjBAAD6ARlhAABYARnFAABEAAEkARqhAABYARwFARvBARuXAAAcAABsAAGSAAGIAR5FAR4hAR1BAADWAR3DAABEAAAOAAGOAR_BAR-DAR9hAABkAAGOAAGIAAGUASiHASPhASERAABYASKFASHBAAA-ASJDAABEAAAOASOBASNDAABGAAE-AAGaASZFASYRASTDAABEASXBASWXAAAcAADGAABkAABMAShBASgXASfDASeRAADoAABMAAE-AADGAAEkAAG-ASnTASmjAACuAADIATRHATAFAS1hAS0XAStRAAA2ASvBAAA-ASzDASyjAADkAADIAAAOAACeAS_jAS-RAS5DAADkAS9BAS8XAAAcAACeAAG6AAGyAADIATQDATJRATIjATFBAAD6ATHhAABYAAEkAADIATPBATOhATNjAABkAADIAAGyAAG8AAAAAAAQAAAEATzTATgJATXLAABCATfXATaNAAAkATebATdHAAFsAACqAAAEAAHWATijAACuATyNATxXATmLAAAiATsDATrHATqbAAFuAADIAABKATwbATvHAAFuAABKAADIAAHWAAFIAVJjAU-JAT3LAACAAUdHAUKhAT7bAACYAUJNAT-RAABYAUEFAUBBAADWAUDDAABEAAAOAUIBAUHDAABkAAGAAAEeAAAEAUcRAUNbAACYAUbNAUUDAURBAAD6AUTFAABEAAEkAUaFAUZBAUYXAAAcAAHWAAD8AAGAAAAEAAAmAU9NAUuhAUnDAUiBAABkAUkRAABYAUmFAABEAAEeAUtFAUqRAABYAUsBAADWAAAOAAGAAU8RAU1DAUyBAAD6AU0FAABEAAEkAU7FAU6BAU5XAAAcAAHWAAD8AAGAAAAmAACqAVINAVHXAVCLAAAiAVGbAVFHAAFuAAAQAAHUAAHWAAFqAAB8AWOTAWNXAWCNAVPLAAAiAVnRAVSjAACuAVUJAAAkAVeDAVXBAAAOAVdHAVahAABYAVcFAADOAAEkAACWAVmFAVlHAVihAABYAVkBAAAcAABkAACWAAE-AV3FAVqjAACuAVsJAAAkAV2HAV1fAVwDAADOAV0BAVzhAAA-AAGMAAHMAADAAACWAWBBAV6jAACuAV8JAAAkAWADAV_hAADcAAGMAAE-AAFgAWMHAWLfAWGLAAB2AWIJAADqAWKjAACuAAFIAADAAAByAAAgAXWXAXNNAWuRAWTLAAAiAWtjAWmDAWXBAAD6AWdJAWahAABYAWcFAABEAAEkAWlfAWkHAWhhAAA2AWjFAADkAAEkAAAQAADAAWsFAWphAABYAWrBAAAcAAGQAAGGAAGsAXMjAXDFAWyLAAAiAXChAW5JAW2BAADWAW4DAABEAAAOAXBHAXAfAW9BAAA-AW_DAADkAAAOAADAAAAQAAGMAXLBAXGLAAAiAXKDAXJhAABkAAGMAAGGAAFgAAGsAXVJAXUHAXTfAXSjAABKAAGsAADAAAByAABwAAAgAxpLAfEbAYLnAXcNAAAEAX0JAXpHAXgTAABCAXiPAAAuAXkfAAC-AXmXAAAyAXojAADIAAB8AXrXAAAyAXzPAXufAAFaAXwTAABCAXyjAADIAAHsAAA6AX2XAAAyAYAHAX_TAX6jAAGoAX8PAAAuAX-fAAC-AACMAAAkAYKPAYDfAAFaAYJdAYITAYHjAAGoAABKAAAkAAC0AAA6AY3dAYONAAFMAYQXAABcAYkJAYbHAYUTAABCAYWPAAAuAYafAYZjAABKAADGAAHWAYjPAYeTAABCAYijAYhfAABiAACqAADGAAA6AYuHAYtTAYoPAAAuAYsfAYrjAAEOAAFIAAHWAAAkAY2fAY1PAY0jAYzTAAB8AAAkAAFIAAA6AACqAbZPAY6HAAAuAawfAZrjAY-JAABiAZATAAB8AZaNAZDXAAAiAZNhAZKFAZHBAAE6AZJZAAB6AADUAZMZAAB6AADUAZZRAZUBAZRDAADgAZTFAAE4AADOAZYFAZXDAAFGAAE2AADMAABIAZehAZdZAAB6AAByAZkBAZjRAZiZAAB6AAByAACkAZqDAZpFAZoXAADeAAAkAADMAADKAaPJAZuTAABCAaOXAZ_FAZyNAAAiAZ4BAZ1RAAAcAZ3hAAD0AABMAZ6DAAA4AZ-RAZ9ZAAB6AAByAAAOAaJBAaIDAaDNAAAiAaFRAABAAaHZAAB6AAByAADQAaNRAaMhAAAmAADMAAEqAADGAavNAaSXAAAiAauTAahFAaahAaXBAAE6AaZZAAB6AACWAagRAadBAAE4AafDAAF0AABkAABIAatDAaohAalBAAD8AanRAAAmAAAcAasBAarRAAAOAABIAADMAADQAADGAABUAbYNAazXAAAiAa5TAa2JAABCAa4ZAAB6AADAAbXjAbWJAbJhAbCBAa_DAABkAbBFAADWAADOAbERAACIAbIDAbHFAABEAAAcAAAOAbVRAbQBAbNDAABAAbPFAAE4AADOAbUFAbTDAABEAAE2AADMAABIAADSAADGAACqAeNfAdQjAcDHAbeTAAEOAbwhAbhJAABKAbtNAbkXAAAiAbqFAbnBAAA-AbpZAAAoAAAgAbsZAAAoAAAgAbvZAAAoAABwAbyZAAAoAcCXAb7FAb2DAAEGAb6BAb5RAAAcAAGMAAGQAcBBAcADAb_RAAEEAAGMAAGGAADMAAAgAclJAciNAcHXAAAiAcThAcKTAABCAcQFAcNBAADWAcPZAADyAAAgAcSZAADyAAAgAchRAcWTAABCAccBAcZDAABAAcbFAAE4AADOAcgFAcfDAABEAAE2AADMAABIAckZAADyAAByAdPTAc2hAczNAcqXAAAiAcwFActBAAHgAcvZAAH-AAAgAcyZAAH-AAAgAc1ZAAH-AAByAdCXAc5NAAAiAc9BAc8ZAAH-AAByAdBDAdAFAADOAADMAADKAdORAdHBAdGZAAH-AAAgAdNDAdMFAdLNAAF0AAA6AADMAAH8AABIAAAQAd0TAdTJAABCAdzNAdWXAAAiAdyHAdlRAdeFAdbBAAE4AddZAAAoAAAgAdkDAdhBAAAOAdjhAAEIAADMAADQAdxhAdsDAdpBAAGEAdrFAAF0AAAcAdwFAdvBAAA-AAF2AADQAABIAAF4AABUAeMXAd3NAAAiAeLHAeKJAd9FAd8ZAAAoAAGsAeJDAeEBAeBRAABAAeDZAAAoAAGsAeIRAeHhAAEIAADMAAEqAADQAABUAAEiAADGAfDXAeQNAAAiAemJAelHAeYFAeVTAABCAeXZAAAoAADAAeaTAABCAekDAefBAeeZAAAoAADAAejRAeiZAAAoAADAAAESAAEWAACqAfCTAfBHAfAjAezBAewRAetDAAAOAevFAAAcAABEAeyZAAAoAADAAe7FAe2DAADOAe6RAe5hAABMAADKAAEUAe_RAe-hAABMAADMAAESAABUAACqAACKAAEMAnKNAfHXAAAiAizPAgmTAf3fAfMjAAB8AfkFAfPDAAF0AfdhAfSRAAAmAfUBAAE6AfWHAAAuAfYJAABCAfcZAfbdAABeAAF2AACYAffnAAFCAfjRAfiBAAE4AABkAABIAfmnAAFCAfuhAftDAfqBAAD8AfsRAAAmAAAcAAE-Af2BAfxJAABCAf1DAf0RAAAOAABIAAE-AAEkAf5JAABCAf7HAAAuAgljAf-nAAHaAgUhAgLFAgCBAAHgAgKZAgFDAAF0AgHRAABMAgJdAABeAAHCAACyAgTZAgSDAgPBAABkAgRRAABMAAAcAAEaAACyAgkZAgdFAgcRAgZBAAE4AgbDAAF0AABGAABIAgjBAgiRAghDAAAOAAEaAABIAAEkAACyAABKAhoRAhDfAgqnAAFCAhCjAgtJAABiAgvHAAAuAhBZAg6FAgzBAAE4Ag1dAABeAg3DAAFGAg5hAAAmAAE2Ag8hAAAmAhABAg_DAADgAADOAAEkAAFOAADGAhnZAhGdAABeAhmjAhTBAhKFAAE4AhSDAhNJAABAAhPnAAFAAhRHAAAuAADSAADOAhbhAhWJAACIAhYnAAE8AhaHAAAuAADSAhlFAhkDAhfJAABEAhhHAAAuAhjnAAE-AADSAAE2AADMAAGkAACyAiqjAiNfAhsJAABiAhuHAAAuAiCZAh5FAhyDAAFGAh0dAABeAh4hAh3BAAE6AAAOAABoAiBBAh8dAABeAiAhAh_DAABkAADOAABoAAAcAiMhAiHFAiGnAAFCAAFOAiLBAiKDAABkAADOAAAcAACaAipZAiQdAABeAiohAidDAiUBAABkAicFAiXJAABEAiZHAAAuAibnAAE-AADSAAAcAinBAimFAihJAADWAijHAAAuAilnAAEkAADSAADOAAAOAABoAACyAiydAixnAiufAAFCAiwZAABeAACyAADGAAGkAmbfAl4ZAknjAjYHAi5TAAEOAi7dAAByAjJhAi-RAAEIAjEFAjBDAADkAjDBAAA-AAAOAjIBAjHDAABkAADOAAAcAjRFAjMDAADkAjQRAjPBAAE4AAE2AABoAjXBAjWRAjVDAAEEAADOAABoAADMAkAJAjbTAABCAjtDAjeFAABEAjmRAjhhAACIAjjBAABAAjldAABgAADMAjonAAFIAjshAjrBAABkAAAcAABIAj3RAjwhAACIAjydAABgAj2BAj1FAAE4AADOAAE2Aj5dAABgAj_BAj-hAj9FAADWAADOAABoAAAOAkmTAkTFAkEDAAF0AkMRAkHhAABMAkJBAAE4AkLdAAH2AAH8AkOdAAH2AkShAkRBAAHgAAAKAABoAkdRAkWhAABMAkYdAAH2AkcBAkbDAAAOAADiAADMAklBAkgdAAH2AkkhAkjDAABkAADiAABoAAAcAAAQAlzTAlMFAkrDAAF0Ak3RAkuBAAE4Ak2hAkxHAAEIAkzdAAF6Ak1JAABCAAF4AABkAlDdAk6HAAByAlAhAk9BAAFiAk_JAABCAAAKAlCJAABCAADuAlLhAlKBAlHHAAA-AlJJAABCAAF4AAF2AABoAlidAlZhAlQRAAF6AlSHAAByAlYBAlVDAAF8AlXJAABCAADiAAAcAlbnAADAAlhBAlgDAlfRAAAOAABIAAE-AAEkAlyDAlthAlqHAlnRAAEIAlpBAAGEAAAcAlsJAABCAAF4AlxBAlwRAAAOAABoAADMAADQAl3dAl2nAADAAADGAAGkAmQTAmFRAl-jAl9nAAHaAAFKAmAJAABCAmEHAmDnAACqAAFKAACYAmPdAmOnAmJjAAHaAmLHAACqAmNJAABCAACYAAFKAAAeAmadAmZnAmYjAmVHAACqAmXJAAFIAAAQAAHGAAFKAAAeAnJdAnInAm_jAmgTAAHaAmiJAAFIAmyhAmrDAmmBAABkAmoFAAE-AmqRAAE8AAAcAmxFAmuBAAEkAmwRAAE8AAAOAADOAm-RAm5BAm2FAAE4Am4DAAFAAADOAm9DAm8FAAE-AAD0AAD8AAAmAnHTAnCJAABCAnGHAnFZAAByAACyAABKAAB8AAHWAAEMArKHAorJAn6fAnPPAAAuAnRTAABCAnTjAABKAnzXAnyZAnjFAncBAnZhAAEKAnbRAAAcAABMAneDAAA4AniRAnhhAAEIAABkAAAOAnldAABWAntBAnsDAnpRAABAAnrhAABGAABMAADQAnxRAnwhAAEIAADMAAEqAAHGAn5dAn4nAn3ZAADAAAHGAADGAAGkAn8PAAAuAoqZAn_TAABCAojXAoSFAoDDAAA4AoLBAoGRAAAcAoKhAoJjAAEmAAB8AAAmAoRRAoQhAoPjAACIAAB8AAD8AAAOAoijAoVdAABWAodBAocDAoZRAABAAobhAABkAAAmAAEWAohRAoghAACIAADMAAESAAB8AopjAoodAonnAACWAAHWAAEMAAB8AACyAqRfApkjAovTAAEOApjXAoyPAAAuApGFAo1nAAHYApFZAo-BAo5RAAAcAo7dAABWAo9hAAEKAACkApADAAEGApEhApDRAAEIAAAOAAFEAACOApYZApJdAABWApRhApMRAAEIApQBApPDAABkAABEAAAWApXBApWDApVRAAEEAACkAABEAADMApcRApbnAAHYAACOApiBAphdApgnAAHYAACOAABwAAAWAAAkAqQnApnXAAHYAqPdAp-RAp1FApsBAAEcApuPAAAuAp0TApxDAAGCApzhAAEIAABkAAAkAp3hAAEIAp9TAp8BAp7DAAAOAABEAADWAAAkAqOTAqHDAqCFAAGCAqGhAqFBAAGEAAAcAACiAqNBAqMhAqLFAAEkAABEAACiAADoAAAkAABUAAFIAqTPAAAuAqndAqgTAqZXAqYZAABWAACyAqfjAqenAqdZAAGmAACyAAHWAACMAqmnAqlXAqkZAABWAACyAAAkAAFqArJZArITArHjArGXAq5BAqyFAqvRAAAcAqxhAAECAAAmAq4DAq1RAAAOAq3hAABkAAAmAABEArBDAq8FAADOArARAq_hAABMAADMAAESArFRArEhAABMAADKAAEUAAEMAABUAACKAACyAvOJAt9fAssPArPjAABiAsHdAsAnArphArUZAADAAreBArXDAAEsArZFAAEkArbXAAHWArdTAABCAADOArgXAAHWAriRAAAmAroFArlDAAEgArnTAABCAAAOAAAcAr1DArsFAAEgAruTAABCArwXAAHWAr0BArzRAABAAABMAAECAr_BAr4XAAHWAr6TAABCAr-FAr9RAAEeAABMAADOAABkAsCTAABCAsGXAsFZAAAgAAA0AADGAsJTAABCAsrXAscFAsNnAAHWAsbZAsUBAsRRAAAcAsThAAD0AABMAsWDAAA4AsaRAsZhAAAmAABkAAAOAAAwAsmBAslDAskZAshRAABAAsjhAAEsAABMAAAwAADQAsqhAspRAAAmAAEqAADMAAGkAtYZAsvTAABCAtTjAtSXAtBFAs0DAAA4As2dAAHoAs8hAs5BAAEmAs7RAACIAAAOAtABAs_RAAAcAAEQAAEYAtDdAAHoAtLhAtGRAACIAtKBAtJDAABkAAA8AAAMAtRBAtQDAtPRAABAAAEQAAA8AADMAAA6AtXdAtWnAADAAAHAAAEiAt8dAtbTAABCAt7jAt6XAtrFAtgDAAA4AtmhAtjBAAEmAtlRAACIAAAOAtqBAtpRAAAcAABmAAHEAtzhAtuRAACIAtyBAtxDAABkAAA8AAAMAt5BAt4DAt3RAABAAABmAAA8AAHKAAA6AAHGAAAwAvNdAumPAulZAuCTAABCAuEXAAAgAukjAuVRAuODAuJBAABAAuLFAAGwAuNhAACIAAA-AuQhAACIAuUBAuTFAAFgAADOAAD4AujhAucDAuZBAABkAubFAAGwAAAcAuiBAuhFAugnAAEkAACqAADOAAAOAAA2AAHsAACyAuoTAABCAvMjAvLXAu8FAu1hAuuBAAEmAu0nAuxDAAA4AuzRAABIAAAOAACqAu3DAAA4Au7BAu6RAAAcAAAmAAD8AvEhAu_RAACIAvDBAvCDAABkAAA8AAAMAvKBAvJDAvIRAABAAAAmAAA8AAA-AAA6AAB8AAC0AwgdAvzfAvkPAvbZAvUXAAAgAvaTAvXnAADAAvZjAAB8AAFIAAAkAvjnAvijAvfTAAB8AvhXAAHWAAAkAACYAAA0AvyTAvxXAvsjAvpZAADYAvrnAADGAAA0AvwZAvvnAADAAAFIAACYAAA6AAAQAwfjAwenAv9TAv4XAADGAv8PAv7ZAAGsAACyAAA6AwNhAwMXAwHFAwCBAAEkAwGPAwFZAAAgAACyAAAQAwLPAwKZAAAgAACyAAAQAAAkAwdPAwcRAwVFAwUXAwTZAAAgAACyAAAkAwbBAwaDAwZZAAHMAACyAABEAAA-AAC4AAAQAACqAABKAxoZAxnjAxmfAxFPAwmTAAB8AxEXAw1FAwuBAwrRAAAcAwthAAD0AACkAwwDAADeAw0hAwzRAAAmAAAOAADKAw9hAw4RAAAmAw8BAw7DAABkAABEAAAWAxDBAxCDAxBRAADgAACkAABEAADMAAAkAxlTAxkXAxVFAxOBAxLRAAAcAxNhAAECAAEQAxQDAADOAxUhAxTRAABMAAAKAADKAxdhAxYRAABMAxcBAxbDAABkAABEAAAMAxjBAxiDAxhRAAAOAAEQAABEAADMAAA6AAAQAAC0AABUAAAwA-HdA3UbA1XnAxuXAAAyAyiNAyFHAxyZAAAwAx8JAx1fAACqAx3PAAASAx5jAAFIAx7TAAB0AAB8Ax-fAACqAyAPAAASAyETAyDjAAGoAACAAACgAyZJAyIjAAFIAyKTAAB0AyYPAyVRAySBAyPFAADsAyRDAAEAAADOAyUfAAFaAAB2AyXfAAFaAAB2AAGcAydPAycfAAFaAAB2AyhTAygjAAGoAACAAAAQA0OFAzPPAymfAAFaAy8RAypBAADsAyxjAysTAAGoAywHAyvJAAHuAAAkAAB2Ay7JAy6HAy1ZAAB6Ay3DAAAsAy5hAACUAABkAAB2AACAAzETAy_jAAGoAzDJAzCHAAAQAAB2AACAAzOJAzNHAzIDAAAsAzMhAzLBAAEkAAAOAAC2AAB2AAAkAztTAzeRAzTBAADsAzVjAAGoAzdJAzcHAzZDAAB4AzbhAACUAABkAAA6AACAAzshAzhjAAGoAzrJAzqHAzlDAAB4AznfAAHmAzpBAAEkAADgAAA6AACAAAC2A0NJA0MHA0BRAzyBAADsAz6fAz1DAAEaAz3jAABKAz5hAACUAABkA0AjAz9DAAE-Az_hAACUAAD8AAB8A0LhA0IDA0FfAAEaA0HjAAE-AAB8A0KBAAEkAAAOAAC2AAA6AAAkA0qjA0RTAAGoA0pJA0kHA0VPAAHuA0dhA0cDA0ZBAABkA0bRAACUAAAcAADOA0jBA0iRA0hDAAHiAADOAAC2AAF-A0oPA0nfAAFaAAB2AAA6AAAkA1WJA1RHA06hA05DA02BA0xPAAH0A0zTAAG2A01fAABGAAB8A04RAACUAAAcAAHIA1GTA09PAAAQA0_fAAHmA1FBA1EDA1DRAAAOAAAmAADeAAD0A1QBA1PDA1ORA1LPAAAKA1NfAAFyAAB8AABMAADOAAECA1VfA1UPAAFaAAA6AAB2AACAA3TNA2QHA1bZAAAwA1dPAAASA2NfA2GjA1hTAACCA1zRA1khAAFWA1sBA1nDAAFYA1pFAADsA1rXAABcAADOA1yFA1vDAADkA1xJAABKAAE0AAEkA11JAABKA2FhA1-BA15DAABkA17FAAA-A19XAABcAADOA2EDA2BFAADkA2DXAABcAAAcAAAOAAB-A2MJA2JTAAB0A2LXAABcAADGAACAA2PXAABcAAHWA2cJA2TXAABcA2bPA2WTAAB0A2ajA2ZfAABQAAB2AADGAAFQA3OPA3NfA3MjA2hZAAB6A23hA2sBA2lFAAFkA2nDAABkA2pTAAB8A2rXAABcAADOA2uTAAB8A2wRAAAmA22DA2zFAACEA21XAABcAAAcAAAOA3BDA26FAACEA3ABA29RAADgA2_TAAB8AAB-AAEkA3LBA3EXAABcA3KRA3HFAADsA3JTAAB8AADOAABIAAE0AACAAAB2A3SfA3RXAABcAAFQAAB2AAAIA6snA5fZA3YfAADAA5eHA4rJA4GPA3dTAAAQA3fNAAByA3xFA3iDAAGuA3qRA3lhAAGMA3nBAAFgA3pjAACWAABkA3wBA3thAAEkA3vXAAAgAAC2AAAOA39hA30RAAGMA36DA33BAAG0A35XAAAgAAAcA38XAAAgAADOA3_jAACWA4FBA4EDA4DRAAAKAABMAAHIAAF-A4IjAACWA4qTA4bDA4MFAAGuA4UhA4PBAAG0A4RXAADUA4TRAACSAAAcA4WXAADUA4aBA4ZRAAAOAAAmAAD0A4dXAADUA4pFA4kRA4hBAAG4A4jhAACSAABkA4ohA4nBAAEkAADgAAAmAADeAAB8A41PA4uNAAByA40jA4xTAAGsA4zXAAAgAAAkAACAA5djA5cTA5JhA46RAABMA5CBA49FAAEkA4_DAABkA5BNAAByAABEA5IDA5FFAAE-A5HXAADGAAAcAAFwA5TDA5MFAAE-A5SRA5PBAAAOA5RNAAByAAF-AAAmA5bBA5aRA5XFAAGaA5ZNAAByAABEAAAmAAE0AACgAACAAAB2A6rfA6WPA6VHA5kNAACqA6OJA5nTAAAQA55FA5qDAAEaA5yRA5thAAAmA5vBAAEeA5xjAABKAABkA54BA51hAAEkA53XAAHWAAC2AAAOA6FhA58RAAAmA6CDA5_BAABGA6BXAAHWAAAcA6EXAAHWAADOA6HjAABKA6NBA6MDA6LRAAAKAABMAAHIAAF-A6UjA6RTAAB8A6TXAAHWAAAkAACAAAAoA6qHA6hJA6aNAACqA6gXA6dTAADSA6fjAABKAAHGAACQA6jNAACqA6pTA6ojA6nXAADGAACQAACAAACcAAAoAACyA-GNA8bHA7IJA69XA6yPAAA6A60TAAAkA66fA63jAABKA65ZAAByAAHGA68ZAAByAACyA6_ZAAByA7HPA7CTAAAQA7GjA7FfAABKAACyAADGAAFKA8ajA8FPA7ihA7ffA7OXAAA6A7YFA7RBAAA-A7TDAADkA7VRAAAmA7XTAAB8AAAOA7eDA7bBAABkA7dRAAAmAAAcAAACA7hZAAByAACyA78DA7tTA7mFAAA8A7oXAAA6A7sBA7rRAAAOAABIAAEkA77RA70FA7xfAADkA7zZAAByAACyA72ZAAByA76BA75fAADgAACyAAEkAAB-A8EBA7_XAAA6A8DRA8CFAAAMAAACAABIAAE0A8VfA8OhA8JZAAByA8NTA8MXAAHsAAFKAACcA8QZAAByA8UTA8TXAAHsAAFKAACcA8ZTA8YZAAByAACyAACgAACAA89JA88fA8nPA8mZA8hjAABgA8jTAABwA8lXAAAgAADGAAAoA87XA8qTAAAkA86jA8vhA8uZAABgAAAoA85RA80BA8zZAABgAAAoA84DA83FAABEAAEkAAGSAABqAAGcAAFQAAB2A-FfA-EjA9rPA9YhA9XZA9OFA9FXAAAgA9HBAAFiA9JTAAB8A9LDAAFcA9NRAAAmAAAOA9QRAAAmA9WDA9TBAABkA9VXAAAgAAAcAAACAAAoA9aTAAB8A9qRA9jDA9iZA9fFAAFcA9hBAADgAAEkAAAoA9pBA9oFA9nZAAFgAAAoAAACAAE0AAB-A9zhA9yZA9xXA9wTAADYAAAQAAFQAAAoA-DRA98DA97ZA96TA95XAADYAAFQAAAQAAAoA-CBA-BXA-AFAAAcAAACAAFQAAE0AABqAACAAAB2AAAEBIvNBEIJBA3HA_oXA-XnA-OfAACqA-QbAAAyA-SPAAA6A-UjAAFIA-WTAAAkAAB8A-ZPAAA6A-bTAAAkA-9fA-ejAABKA-uFA-tZA-mBA-jRAAAcA-lhAAA-AABMA-oDAABEA-sRA-rhAAA2AABkAAAOAAGsA-8DA-3BA-yRAADoA-2ZA-1hAABGAABMAAGsA-7RA-6hAAA2AADMAAEqAADQA_TFA_SZA_JRA_CBAAAcA_EDAABEA_IhA_HjAACiAAB8AAD8A_LDAABEA_RBA_QhA_PjAADWAAB8AAAmAAAOAADAA_nDA_eBA_dZA_YRAADoA_chA_bjAABkAAB8AAAmAADAA_mRA_lZA_khA_jjAACiAAB8AADMAADAAAESAAEWBAOPA_rTAAAQBANjA_unAAFIA_-hA_xfAABKA_3BA_0DAABkA_2FAADWAADOA_5RAADuA_9DA_8FAABEAAAcAAAOBAMRBAHBBACfAABKBAEDAAAKBAGFAAAMAADOBALFBAKDAABEAAE2AADMAABIAAGkBA2fBARnAACqBATjAABKBA1TBAmRBAfFBAYBAAAWBAeZBAbDAABEBAdhAAC4AABkAAAgBAlDBAiBAAAOBAkhAAC4AADMAADQBA0hBAzZBAuDBArBAABGBAtFAABEAAAcBAyFBAxBAAA-AAF2AADQAAAgAABIAADGAAEMBCtPBCsfBBBnBA8XAAHWBA-TAAFqBBAjAAFIAAGkBBnjBBEXAACMBBUhBBHTAAB8BBNBBBKDAABkBBMFAADWAADOBBPRAAAmBBTDBBSFAABEAAAcAAAOBBmRBBdBBBYTAAB8BBaDAADgBBcFAAFmAADOBBlFBBkZBBhTAAB8BBjDAABEAAE2AAEyAADMAABIBCPFBB8XBBxBBBsTAAAkBBuRAAAcBBwhAAD0AABMBBzDAABEBB7ZBB2TAAAkBB6RBB5hAAAmAABkAAAOAAEyBCOTBCHRBCABAAAWBCGZBCDDAABEBCFhAAAmAABkAAEyBCNhBCKBAAFoBCMDAABEAAF2AABIAADGBCrDBCiBBCbXBCURAADoBCWTAAAkBCaZBCZhAAHkAABMAAEyBChTBCeRAAAOBCghAAD8AABIAADGBCqhBClRAAAmBCpTBCoXAAAkAAAcAAEqAADMAADQAAB2BDVXBCwTAAAkBDUjBDFFBC0nAAFIBC-hBC3BAADWBC9ZBC6DAABEBC8RAACiAAAOAAEyBDERBDBBAAAcBDDDAABEAAGWAABqBDTDBDORBDJnAAFIBDLBAADoBDNhAACiAADMBDSBBDRhAABkAABqAAGYAAGKAAGcBEHfBEGZBDbjBDanAAFIAAFQBEFTBD0RBDpDBDgBAAAOBDiFAABEBDohBDnbBDmnAACUAAFQAABsAADMBDzFBDsBAAAWBDybBDxhBDwnAACUAAFQAABkAABsAADQBEEhBD9FBD4DAABEBD8BBD7nAAEkAAFQAAF2BEDBBECDBEBnAAFEAAFQAADQAAAcAABoAAGcAAAgAAB2BHOHBF1XBEenBENbAAAyBEPfAACqBEXFBEWjBETTAADGBEVPAAA6AACgAACABEdjBEaPAAA6BEcTAADGAACgAACABFIFBEhPAAA6BE1fBE0jBElTAAHsBEthBEoBAAA-BEqDAADkBEsRAAA2AAAOBEzRBEwBAAAcBEyDAADkAAE0AAB-AACABFHTBFGZBFFjBE-BBE7RAAAcBE9hAAECAAAmBFADAADOBFEhBFDRAABMAAFwAAE0AACAAADAAACgBF0DBFzjBFgfBFZhBFOTAAHsBFQRAAA2BFSBAABkBFUPAAA6BFYZBFXbAAFuAAG8AAFgBFfBBFcRAADmBFeTAAHsAAB-AADMBFiPAAA6BFsBBFrTBFmRAAAOBFqZBFphAABkAAAmAADAAACgBFyRBFxhBFwTAABMAACgAADMAAESAACAAAEuBHNTBGiPBGhjBF6nAAHABGQhBF9fAAB8BGJFBGABAAHcBGIZBGDDAAA8BGFRAABMBGHbAAB6AAHeAADABGPDBGMBAABkBGORAABMAAAcAAEuBGaFBGZRBGUfAAB8BGWBAAAMBGYDAAA8AAE0AABIBGgBBGfRBGeDAAAOAAEuAABIAADMAACABHMfBHLjBGmnAACqBG8hBGzFBGyZBGrBAAA-BGtDAADkBGvRAABMBGxbAAH-AAHeAAAgBG7DBG6ZBG3BAABkBG5RAABMAAAcAAAgAAEuBHKRBHFFBHEZBHBBAAH6BHDDAADkAAE0AAAgBHJBBHIDAAAOAAEuAADMAABIAACAAAEMAAEwBH-PBH9fBH8jBHTTAAB8BH7XBHWnAAHWBHqhBHjDBHaBAABkBHiZBHdFAADeBHfRAAAmBHhbAAB6AAG8AAEyBHpFBHmBAAD0BHoRAAAmAAAOAAEuBH6ZBHzFBHyRBHvBAAAcBHxDAADeAAE0AAB-BH5BBH4DBH3RAADgAAB-AAEuAADMAAEyAAEwAACAAAB2BIuTBIlXBIkjBIDnAADGBIXFBIQhBIHBAAECBIPfBIOZBILDAADOBINRAABMAAAKAAEyAAB2BIWRBITBAAAcBIVDAADOAAE0AABqBIjDBIeRBIbBAAAOBIdhAABMAADMBIiBBIhhAABkAABqAAGYAAEuAACABItfBIsZBIrjBIqbAAH-AABsAACAAAAgAAB2AAAQAAAGB6KlBf5LBTcdBI1NAAAGBNdJBKYHBJpPBI6TAAAQBJEXBI9fAAB2BI_ZAAAgBJBjAACABJDbAABsAAH-BJGjAACABJonBJVFBJKDAAEuBJQRBJNBAAGYBJPhAABqAABkBJUBBJThAADMAABMAAAOBJdhBJYRAABqBJcBBJbDAAE0AADOAAAcBJnBBJgfAAB2BJiZAAEyBJmDBJlRAAAKAABMAADOAAECAADGBJrfAAB2BJtjAACABKXTBJwXAAEwBKWnBKDhBJ0ZAAEyBJ8FBJ3BAADMBJ5DAAEuBJ7RAAB-AADgBJ-RAAB-BKCBBKBDAAE0AADeAAAcBKLDBKGFAAEuBKKBBKJRAAAOAAAmAAD0BKVBBKOZAAEyBKUFBKTRBKSbAAG8AAB6AAAmAADeAABkAAHWAAB8BLyXBKbTAAEwBLHPBKefAAEMBKgjAACABLGnBKxhBKkRAABIBKqFBKnBAADMBKpDAAEuAAAOBKsZAAAgBKwBBKvDAAE0AADkAAH6BK7FBK0DAAEuBK2ZAAAgBK6BBK5RAAAcAABMAABkBK9ZAAAgBLFBBLEDBLDRBLCbAAHeAAH-AABMAADkAAA-AACqBLJjAACABLxnBLchBLTFBLOBAADMBLQRAABIBLSDAAEuAAAOBLVRAABIBLbfBLaBBLZDAAE0AAA8AAAMAAB8BLwfBLlFBLgDAAEuBLkBBLjRAAAcAABMAABkBLvBBLoZAADABLuDBLtRBLsbAAHeAAB6AABMAAA8AAHcAAB8AAHABNKnBMhFBL2DAAEuBL4jAACABMMfBMLPBMCBBL9RAAESBL_hAADMBMBTAACgAABMBMETAACgBMKRBMHZAADABMJhAAAmAABkAAAOAAA6BMUhBMPBAADMBMTRBMSTAAB-AAHsAADmBMgTBMfRBMeBBMdPBMaZAAFgBMcbAAG8AAFuAAA6AABkAAA2AAHsBNJPBM2fBMlTAACgBMnZAADABMpjAACABMxBBMwDBMthAAE0BMvRAAFwAABMAADOBM1RBM0hAAAmAAECAAAcBM4jAACABNITBNBhBM8RAAB-BNABBM_DAAE0AADkAAAcBNHBBNGDBNFRAAAOAAA2AADkAAA-AAHsAAA6BNcbBNbfBNUFBNPjAACABNTPBNSTAACgAADGAAA6BNWjAACABNaTBNZPAACgAAA6AADGAACqAAAyBQvHBO6PBOTXBNifAAB2BNkZAAAgBOQjBNnTAAGcBN5RBNqhAABoBNyFBNtBAAAcBNvDAADQBNxnAAFQAAFEBN4DBN1BAAF2BN3nAAFQAAEkAABEBOFDBN8FAADQBOEBBN_bAABsBOBhAABkBODnAAFQAACUAAAWBOPBBOOFBOJhAADMBOLbAABsBONnAAFQAACUAABEAAAOBOSnAAFQAAFIBO5TBOWjAAGcBOmFBOZDAAGKBOfRBOcBAAGYBOehAABqAABkBOlnBOkBBOjhAADMAACiAADoAAFIBO4nBOvhBOqRAABqBOuBBOtDAAGWAABEAAAcBO3BBOyZAAEyBO2DBO1RAAAOAACiAABEAADWAAFIAAAkBO8fAAB2BQonBQDjBPcFBPBDAADQBPLBBPEhAADMBPKRBPHTAAEqBPJXAAAcAAAkAAAmBPTXBPOTAADGBPSRBPRhAABIAAD8AAAOBPbRBPaTBPXZAAEyBPZhAABMAAHkAAAkAADoBPwXBPfTAADGBPnRBPihAABIBPmBBPlDAAF2AABEAAFoBPvBBPqZAAEyBPuDBPthAABkAAAmAABEAAAWBP8BBP7DBP0ZAAEyBP6TBP3RAAAOBP5hAABkAAAmAAAkAABEBQCTBQBRBQAhAABMAAD0AAAcAAAkBQnXBQYhBQHRAABIBQRBBQKFAADMBQMZAAEyBQQTBQPDAAE2AABEAAB8BQXTBQWDBQVFAADOAAFmAADgAAB8BQmTBQhBBQgRBQdDAAAOBQfFAAAcAABEAAAmBQlDBQkFAADOAADWAABkAAB8AACMBQuXBQtTBQsjAAGkAAFIAAFqAAHWBR_XBRaPBQzfAAEMBRZnBRYjBQ3TAADGBRHRBQ6hAABIBQ8ZAAAgBRCDBQ_FAADQBRBBAAF2AAA-BRGBBRFFAAAcAABEAABGBRPFBRKDAADQBROBBRNhAADMAAC4AAAOBRXBBRSZAAAgBRWDBRVhAABkAAC4AABEAAAWAABKAACqBR-TBRdjAAGkBR9nBRuhBRhRAABIBRnBBRkFAADMBRmDAAE2AABEBRtfBRsDBRrFAADOAAAMAAAKAABKBR8fBR3BBR2RBRzDAAAOBR1FAAAcAABEAADuBR7DBR6FAADOAADWAABkAABKAAFIAAAQBTRnBTQPBTPTBSufBSZFBSGDAAEWBSQBBSJRAAESBSLZAADABSNhAADMBSPjAAB8AACiBSSZAADABSYRBSVhAAAmBSXjAAB8AABkAADoBSbZAADABSlRBSkDBSfBAAAOBShhAAAmBSjjAAB8AADWAABEBStBBSsDBSphAAD8BSrjAAB8AACiAABEAAAcBTOjBS_FBSyDAADQBS4BBS1RAAEqBS3hAADMAAA2BS-RBS7ZAAGsBS9hAABMAABGAADoBTBZAAGsBTJBBTIDBTFRAAAOBTHhAABkAAA2AABEBTNRBTMhAABMAAA-AAAcAABKAAAkAAA6BTbfBTabBTZPBTYjBTXTAAB8AAAkAAFIAAA6AAAyAACqBaQbBW5nBTgNAAAEBVMHBUrJBTkfAAB2BTmjAACABUAPBT5hBTqRAABqBTyDBTtBAAE0BTvXAAFQBTxFAAACAAAcBT0ZAAAoBT2TAAAQBT4XAAFQAADYBT7ZAAAoBT9XAAFQBT_TAAAQAADYBUUhBUTTBUERAAB-BUMDBUHBAAE0BUJFAAACBULZAAAoAAFgBUOZAAAoBUSFBURBAAEkAADgAAFcAAB8BUWZAAAoBUgFBUfRBUaDAAACBUeBBUdXAAAcAAAgAABkAAAmBUqXBUpBBUoTBUnDBUmRAAAOAAAmAAFcAAB8AAFiAAAgBUtfAAB2BVDPBUwXAAFQBVCTBUzjAAGcBU_hBU2RAABqBU8BBU5DAAGSBU7FAAEkAABEBU-ZAAAoAABgBVBZAAAoAABgAAAkBVFZAAAoBVLjBVKTBVJXAADGAAAgAABwAABgBWgJBVPjAACABVlPBVWfBVTTAACgBVVZAACyAAByBVehBVdZBVaTAACcBVcXAAFKAAHsAAByBVkZBVhTAACcBVjXAAFKAAHsAAByBWJhBVwDBVpBAAE0BVvXBVsRAABIBVuFAAACAAAMAAA6BWATBVzRAAB-BV7FBV6ZBV3BAAEkBV5fAACyAADgAAByBV_fBV-ZAACyAAByAADkBWIFBWHXBWEBAAEkBWGRAABIAAAOAAA6AAA8BWNfBWMZAACyAAByBWfXBWWFBWRDAAACBWVBBWURAAAcAAAmAABkBWeBBWdDBWcRBWbTAAAOAAB8AAAmAADkAAA-AAA6BWsXBWrZBWkPAAFKBWqTBWnjAADGBWpfAACyAABKAAAQAAByBW4PBW3TBWyfBWxZAACyAAByBW2jBW1ZAAHGAAByAABKAAAkAAA6BYHZBW8fAACyBXSPBW_HAAAoBXJJBXINBXDTAACcBXFjAACABXHXAACQAADGAACqBXRNBXMXAACQBXQTBXPjAAHGAABKAADSAACqBXUHAAAoBYGNBXdJBXYjAACABXcTBXbXAAAkAAHWAAB8BYFTBX0FBXphBXojBXjBAAF-BXlDAAHIBXnRAABMAAAKAABKBXzRBXuDBXtXAADOAAHWBXyBBXxXAAAcAAHWAABGAAAmBYEDBX9RBX4BAAAOBX8hBX7XAAC2AAHWAAEkBYDhBYCBBYBjAABkAABKAAEeAAAmAAEaAAAQAACqBaPfBYKHAAB2BY-JBY1PBYOjAACABYQTAACgBYkhBYbDBYUBAAE0BYWRAAAmBYaFBYZNAABEAAByAAGaBYjFBYeRAAAmBYiBBYhNAAF-AAByAAAOAAE-BY0RBYtBBYoDAAFwBYsFBYrXAAAcAADGAAE-BYzFBYyDBYxNAABEAAByAABkAAEkAABMBY9NBY4jAACABY8TBY7XAAAkAAAgAAGsAAByBZkPBZjjBZCTAAB8BZSDBZRXBZGFAADeBZMRBZJhAAAmBZLBAADgAAEkBZQBBZPhAABkAACSAAG4AADUBZiFBZbhBZaXBZXBAAD0BZZRAAAmAAAOAADUBZhBBZgXBZfRAAAcAACSAADUAAG0AAGuAACWBaOTBaNNBZ8FBZxhBZwjBZrBAAF-BZtDAAHIBZvRAABMAAAKAACWBZ7RBZ2DBZ1XAADOAAAgBZ6BBZ5XAAAcAAAgAAG0AAGMBaMDBaFRBaABAAAOBaEhBaDXAAC2AAAgAAEkBaLhBaKBBaJjAABkAACWAAFgAAGMAAGuAAByAAAQAADABcOnBaTNAAAIBbXHBbMJBabPBaYfAAB2BaaXAAFQAABcBadfAAB2BafjAACABbLZBa2hBatDBakBAAE0BasXBanRAABIBarFBaqTAADOAAB8AADsAABcBa1FBawBAAEkBa0RBazTAAB-AAB8AADgAACEBbCBBbBTBbARBa7DAAAOBa_FBa-XAAAcAABcAACEAAAmAAB8BbKFBbJDBbITBbHXAADOAABcAAB8AABkAAFkAAB6BbWXBbPPAAFQBbVTBbSjAADGBbUfAAB2AABQAAB0AABcBcNZBcMPBbdfBbcXAAHWAABcBbljBbgJAACABbkTBbjXAADGAABcAAB0BcLTBb6RBb5JBbqhAAB-BbyBBbtDAAAOBbxFBbwXAAAcAABcAADkBb4DBb3FBb2XAADOAABcAAA-AABkAABKBcKhBcDBBb-FAAEkBcCDBcBJAAE0AABKAADkBcJDBcIFBcHXAADOAABcAADsAAFYAAFWAACCAAASAAAwBf4XBfFNBdaFBc_jBcUJAACABcaHBcXfAAB2BcZPAAA6AAFaBcyhBcnTBceBAAECBcgDAADOBciRAABMBcmPBclfAAB8AAFyAAAKBcxPBcwfBcrBAAD0BctDAADeBcvRAAAmAAAOAAHmAAAQBc0DAAHIBc4BBc3RAAAcAACUBc-PBc9TBc8fAAB8AABGAAG2AAH0BdZTBdCJAAAkBdIHBdFPAAA6BdHfAAB2AAFaBdYPBdRhBdMBAAF-BdORAAC2BdQDAADOAAHiBdTDAADOBdXBBdWRAAAcAACUAABkAAHuAAGoBeaPBd9TBdeJAAAkBdgHAAA6BdsRBdjhAAC2BdnDBdmBAAAOAAEkBdrfBdqjAAB8AAE-AAEaBd8BBd1fBdwjAAB8Bd0DBdzhAAD8AACUAAE-Bd7DBd6jBd5hAABkAACUAABKAAEaAADsBeNRBeAhAAC2BeMjBeDJAACABeFHAAA6BeLDBeKfBeJBAADgAAEkAAHmAAB4AAGoBeZBBeYjBeRJAACABeTHAAA6BeXDBeWhAABkAACUAAB4AAGoAADsBfEfBevRBeoTBefJAAAkBehHAAB2BenDBekhAAC2BemBAAAOAAEkAAAsBeujBerJAACABetHAAB2AAAQAAGoBfDBBe8jBezJAACABe1HAAB2Be7ZBe6DBe5hAABkAACUAAAsAAB6BfCTBe_HAAB2BfBJAAAkAAHuAAGoAADsAAFaBfjHBfQJBfNPBfKTAAAQBfMjAACAAAGoBfPfAAB2AAFaBfijBfhTBfUPAAGcBfYRBfXfAAB2AAFaBfcBBfbfAAB2AAFaBfgFBffDAADOAAEAAADsAAB0AAFIBf3ZBfuJBftfBfsPBfpTAACgBfrjAACAAAGoAAASAACqBf2fBf1PBf0jBfzTAAB8AAB0AAFIAAASAACqAAAwAAAyByfbBqaNBmbHBiYJBhHdBgAZAAAwBgCjAABUBgEfAAC0BgmPBgHTAAAQBgJXAAA6BgZFBgShBgNBAADMBgPDAABEBgRRAAEQAAAOBgYRBgVBAAAMBgXDAABEAABkAABMBghBBggDBgdhAADKBgfRAAAKAABMAADOBglRBgkhAAEQAAECAAAcBhGTBgpXAAAkBg5FBgyhBgtBAADMBgvDAABEBgxRAACkAADgBg4RBg1BAAAWBg3DAABEAABkAAAmBhBBBhADBg9hAADKBg_RAAAOAAAmAADeBhFRBhEhAACkAAD0AAAcAAB8Bh1fBhKjAABKBhMnAACqBhuTBhfhBhQPAAAQBhSRAAC4BhaFBhVBAAA-BhXDAABEBhZZAACyAAHMBhcXAAAkBheZAACyAAAgBhhXAAAkBhnFBhkPAAAQBhmZAACyAAAgBhtBBhqPAAAQBhsZAACyAAAgAAEkBh0XBhxPAAA6BhzZAACyAAGsAADGBiFPBh4TAAAQBh6XAAA6BiAjBh9ZAACYBh_nAAFIAADABiEZBiDnAAA0AADGAADYBiPZBiInAAA0BiKjAACYBiOTBiNXAAAkAAHWAAB8BiXXBiSTAAAkBiWnBiVjAAFIAAB8AADAAAAgBjqfBibdAAC0BjDPBjCTBifjAAB8BihXAAA6BixFBiqhBilBAAA-BinDAAA8BipRAAAmAABABiwRBitBAAAMBivDAAA8AABkAACIBi5hBi4DBi1BAAD8Bi3RAAAmAAAcAAA4BjBBBi8nAACqBjADBi_RAAAOAABIAAA4AAEmAABCBjFZAACyBjpTBjoXBjJjAAHsBjZRBjMhAAA2BjUDBjPBAAAOBjRFAADOBjTnAACqAAEkBjYBBjXFAAAcAAGwAABkBjhDBjghBjdBAAD4BjfFAADOAAFgAACIBjnBBjmFBjlhAAA-AACIAAGwAABAAAAgAABCBk8PBkRZBjudAAAwBkQTBjxjAAHGBjzXAAA6BkDFBj8hBj3BAAHKBj5DAAA8Bj7RAABmAABABkCRBj_BAAAMBkBDAAA8AABkAACIBkPDBkKhBkHBAAHEBkJRAABmAAAcBkOBBkNRAAAOAACIAAEmAAA4AABCBk7TBkYjBkVdAAEiBkXnAAHAAADABkaXAAA6BksFBkrdBkkhBkfBAADMBkhDAAA8BkjRAAEQAABABkqRBknBAAAMBkpDAAA8AABkAACIAAHoBk6DBk5dBk0hBkxBAAEYBkzRAAEQAAAcBk4BBk3RAAAOAACIAAEmAAHoAAA4AABCBmajBljdBliTBlBXAAGkBlRFBlIBBlFhAADMBlHRAAEqAAAmBlKDAADQBlMZAAAwBlQRBlPhAABMAAEsAABABlhnBlUZAAAwBlcBBlbDBlYRAAAOBlahAABkAAAmAAA4BlgRBlfhAABMAAD0AAAcAAHWAABCBlrnBlqTBlnXAADGBlpZAAA0AAAgAABCBmDhBl4DBlvBAABkBl3XBl2TBlzFAADOBl1RAABMAAEeAABCAAHWBmCFBmBTBmAXBl9BAAECBl_RAABMAABAAAHWAABCAAEgBmZZBmQBBmPXBmORBmJFAAAcBmNDBmMTAAAOAABCAAEgAAAmAAHWBmYDBmXFBmWXBmVTAADOAABCAAHWAAEkAAEsAADAAABiBo7JBnWfBnVPBnCdBmhZAACyBmjTAACKBmljAABUBmnXAAEMBm1BBmuDBmrRAAEUBmthAADKAABMBm0FBmxRAAESBmzhAADMAABMAADOBm9FBm4DAABEBm8RBm7hAAAmAABkAAAOBnBRBnAhAAAmAAECAAAcBnKTBnFnAAFqBnHXAAAkBnJZAACyAABWBnSXBnNjAACMBnPnAAHWBnRZAACyAAGmBnUZAACyAABWAAAuBoEjBnZnAAFIBoDXBncdAABUBnuRBnfTAAAkBnnDBniBAADoBnkhAACiBnmFAABEAAEkBntFBnqhAACiBnsBAAAcAAGEAAGCBn4FBn3hBnyTAAAkBn0BAADWBn2DAABEAAAOAAEIBoCBBoBPBn8TAAAkBoADBn_hAABkAAEIAAGCAAAuAAEcAAHYBo6TBoHXAAAkBo5PBomFBoVZBoSRBoNBAAAWBoPdAABwBoRnAACOAAHYBoUnAACOAAHYBoldBoehBoZBAADMBobDAABEBodRAACkAAEEBokRBohBAAAWBojDAABEAABkAAEIAABWBo4nBopZAACOBoxBBowDBothAAFEBovRAAAOAAEIAAEGBo3RBo2dBo1hAACkAAEKAABWAAAcAAHYAAAuAAEOBptfBpsPBo_ZAACyBprTBpIXBpDjAAB8BpFdAAEMBpHnAAHWAACWBpaFBpLjAAB8BpZdBpSBBpPRAAESBpRhAADMAACIBpUDAAEWBpYRBpXhAAAmAABkAABAAABWBpqDBpjBBpeRAAAOBpghAAD8BpijAAB8AACIBppRBpmhAAAmBpojAAB8AAEmAAAcAAA4AABCAAAuBqZPBqYTBqXjBp4XBpzdAAGkBp1nAADGBp3ZAAHGAADABp6ZAAHGBqKFBqJdBqCBBp_RAAEqBqBhAADMAAEIBqEDAADQBqIRBqHhAABMAABGAABAAABWBqSBBqRDBqORAAAOBqQhAABkAAEIAAA4BqWhBqVRAABMAAAcAAEKAABKAABCAAAuByeXBuzPBrMfBqfdAAEMBqhnAAHWBqrjBqkTAAB8BqqJBqnHAABKBqpZAACyAAByAABCBrLTBrKJBq7hBqwRAAAmBq2BBqzDAAD8Bq1FAAD0AAE-Bq6FBq5DAADOAAFAAAE4BrDDBq-FAADOBrCBBrBRAAAOAAE8AAEkBrJBBrIFBrHRAAAcAAE8AAE-AABkAAFIAAHaBrwZBrZTBrQdAAAeBrSnAAFKBrUjAAHGBrYHBrXJAAAQAAFIAACqBrlRBrcdAAAeBrenAAFKBrkjBrjHBriJAACYAABCAACqAAHaBrtjBrsJBrpHAACYBrrnAAFKAACqAABCBrvnAAFKAAHaBtCjBr3TBr0dAAGkBr2nAADGAADABsfFBsKdBr7DAADQBsBhBr-BAADMBsARAABoAAAOBsFHBsEJAAF4AABCBsJRBsIBAAAcAAGEAAEIBsUhBsTnBsOBAAEkBsQDAAE-BsSRAABIAAAOAADABseRBsdHBsYBAAAcBscDBsbJAADiAABCAAF8AAByAAF6BtBDBs2RBsrdBskhAABoBsmBAAF2BsqHBspJAAF4AABCAAA-Bs1HBswhBsvJAADuAABCBs0BBszJAAAKAABCAAFiAAByBtABBs5hAABkBs_HBs-dBs9JAAF4AABCAAF6AAEIAAE4AAF0BuSHBtrJBtGTAAAQBtaFBtRRBtKBAAAcBtQdBtNhAABoBtPDAADiAABkAAH2BtZhBtYdBtVBAADMBtXDAADiAAAOAAH2AABMBtqDBtjRBtidBtfhAABoBthBAAAKAAHgAAH2BtphBtoBBtndAAH8AAH2AAE4AABMAAF0BuRTBuADBt3RBt2dBtxBAAAOBtzhAABoBt1FAADOAADWAABgBt_hBt-dBt7BAAE2Bt9FAADOAAE4AABgAACIBuQFBuJRBuInBuFhAABIBuHBAAAcAABkAAFIBuPhBuOBBuNdAADMAABgAABAAACIAABEAABCBuyTBuxdBukhBudFBuYBAADMBuaRAABoBucDAADOAAEEBujDBugRAABoBuiBAAE2AAE4AADkBuwRBurFBuoBAAAcBuqDAADOAABkBuvDBuuBAAAOAAA-AADkAAEIAAByAAEOBxBTBwARBu_jBu4dAAGkBu6nAADGBu-fBu9ZAACyAABeAAFCBvdfBvCZAACyBvcdBvFhAABoBvRDBvIBAAAOBvKFAADOBvQJBvPHBvOnAADSAAEkAAAuAADWBvbBBvUFAAAcBvaJBvZHBvYnAADSAAE-AAAuAABEAABkAABeBv_JBv-HBvrZBvihAACaBvoFBvlBAAAcBvnDAADOAABkBvqnAAFOAAFCBv1FBvuBAAAcBv0dBvxhAABoBvzDAADOAABkAABeBv9DBv8dBv5hAABoBv7BAAAOAAE6AABeAAFGAAAuAABiBwmfBwDZAACyBwldBwGjAAGkBwaBBwThBwKFAADMBwMDAAE2BwSJBwRHBwQnAADSAAE-AAAuAABEBwZJBwYnBwXHAADSAAAuAAE8AACIBwkFBwdDAADOBwjJBwinBwhHAADSAAAuAAFAAABAAAE4AABeBxAnBwpjAADGBw_JBw-HBwtZAAFOBw1FBw0hBwxBAAEkBwzDAADOAADgAAAmBw9BBw8dBw7DBw6hAAE2AAAmAAFGAABeAAE4AAAuAABiAAFCBxxfBxwJBxvHBxGjAABKBxunBxZhBxKZAACyBxSFBxNBAAEkBxPRAABIBxRDAAEaAAAOBxURAABIBxYBBxXDAABGAAF0AAE4BxjFBxcZAACyBxeDAAEaBxiBBxhRAAAcAABMAABkBxtBBxmZAACyBxsDBxrRBxqdAAHCAABeAABMAAF0AAHgAAHaAAAuAABCBydjByGFByFnBx-hBx3BAAEkBx9JBx6DAAE-Bx8RAABIAAAOAABCByADAAE-ByEBByDRAAAcAAAmAAD8AAFCBycDByPhByOnByLRAABIByNBAABkAAE4AAFCBybRByaBByZHByYJByVZAACYByXdAAF2AABeAABCAAAuAAE6AAAmAAF0AAB8AAAiB5ZnB4udB2NPBzafBylXAAEMBzZNBzEJBypTAACKByrHAACqBytjAABUBy7BBy0FByxRAAESByzhAADMAABMBy6DBy3RAAEUBy5hAADKAABMAADOBy_RBy-ZAADAAAAoBzDDBzCFAABEAAAcAAAOBzGHAACqBzUFBzTTBzKDAAEWBzQBBzNRAAESBzPZAADAAAAoBzSZAADAAAAoAABCBzYTBzXZAADAAAAoAABCAAAiB0YjBz1TBzeXAADGBz0NBzhHAAEiBzjJAABUBzxFBzmDAADQBzsBBzpRAAEqBzrhAADMAAEIBzwRBzvZAAGsAAAoAABABzzZAAGsAAAoAAAiB0XJBz4NAABUB0WXBz7HAAF4B0JRBz-hAABIB0EDB0BFAADQB0DBAAF2AAA-B0IBB0HFAAAcAAF0AAGEB0RFB0MDAADQB0QBB0PhAADMAAEIAAAOB0VBB0UZAAAgAAAoAAE4AAAiAABCB1mHB1FJB0cTAAAQB02hB0rXB0gRAABIB0oBB0jDAAH8B0lFAADMB0nNAAA6AAF0B0qZAAAgAAH-B01NB0yBB0vDAADKB0xFAADMAADOB00ZAAByAAH-AAAiB06NB05ZAAByAAH-B1EXB0_FB0-ZAAAgAAH-B1DBB1CZAAAgAAH-AAHgAAAiB1JNB1IZAAByAADyB1lXB1ahB1NRAABIB1ZTB1UBB1RFAADMB1TDAAE2AABEB1YDB1XFAADOAAE4AABAAABCB1kTB1fFB1eZAAAgAADyB1jBB1iZAAAgAADyAADWAABCAAAiB2MTB17hB16ZB1rXAAAgB1zFB1uBAADMB1wDAAGGB1yRAAGMAAEEB15DB12BAAGQB14RAAGMAAAcAAEGAAAoB2LJB2ANB1_ZAABwAAAoB2KXB2FFB2EZAAAgAAAoB2JBB2IZAAAgAAAoAAA-AAAiAABKAAEOB4tHB24fB2RNAACqB23XB2yTB2VjAADGB2XJAADSB2lhB2aRAABIB2gBB2dFAADMB2fDAAE2AABEB2kDB2jFAADOAAE4AABAB2tBB2sRB2pDAAAOB2rFAAAcAABEAACIB2xDB2wFAADOAADWAABkB22JB21ZAADAAAB6AABCAAAiB3-jB3bJB28NAABUB3aXB2_TAADGB3NFB3CDAADQB3IhB3FBAADMB3HRAABIAAAOB3MBB3LRAAAcAAAmAAD8B3VhB3QRAABIB3UBB3TDAABkAAF0AAE4B3ZBB3YZAACWAAB6AAE6AAAiB39TB3eXAADGB3uFB3lBB3iRAAEqB3khAADMAAAmB3nDAADQB3tNB3sRB3rZAAByAAB6AABAAAAiB38NB33BB32DB3zRAAAOB31ZAAByAAB6AAA4B37RB36hAABMAAD0AAAcAAAiAABCB4sJB4rTB4SNB4PhB4KBB4FDAADKB4HFAADMB4JXAAAkAADeB4MRAACkB4OZAAByAAB6B4RZAAByAAB6B4qXB4hhB4WRAABIB4cBB4ZFAADMB4bDAAE2AAFGB4gDB4fFAADOAAE4AADgB4lFB4kZAADUAAB6B4pBB4oZAADUAAB6AAE6AAAiAAB8AABiAAAuB5YNB5XXB5EJB47HB40fAACqB42PAAA6B44jAAFIB46TAAAkAAB8B49TAAAkB5DPB5AfAAHWB5CjAAFIAAEOAAAuB5OHB5HPAAA6B5NTB5KjAADGB5MfAACqAABiAABCB5WTB5VPB5SfAAHWB5UjAADGAABKAAAuAABCAABcAAFMB6JNB5yJB5xXB5oHB5fPAAA6B5nfB5idAAC0B5kTAAAkB5mjAABKAAGoAAFaB5qTAAAkB5wjB5vPB5ufAACMAAC-AAAuAAGoAAAyB5-HB59XB52PAAA6B58fB57TB56jAAHsAADIAABCAAFaAAAyB6ITB6HPB6GfB6FXB6EjAAB8AADIAAAyAAC-AAAuAABCAAAECHedCCBnCBGPB8bZB7YTB6RXAAAgB6bNB6UJAABwB6WHAAByB6YfAADAB6ajAAGsAABKB67RB6ejAAGsB6oFB6hBAAFgB6nLB6kDAAGGB6mhAAGMAABkAAAiB66LB6rhAAGMB61JB6uHAAAQB6wfAADAB60BB6zDAAAOAADkAAA-B65BB64DAAAOAABEAADWAAAiB7XLB6-jAAGsB7GDB7BFAAGGB7FhB7EBAAGQAAAcAABYB7WBB7RJB7KfAADAB7MHAAAQB7QhB7PFAAEkAADkAAA2B7VhB7UFAAEkAABEAABYAAD6AAAiB7aXAAAgB7mNB7dHAAByB7ffAADAB7lLB7kJB7jjAAFIAACuAADqAAB2B8aLB8DRB70FB7rBAAFgB7zjB7yJB7vDAAE-B7xhAAGMAADcAAAkAACuB8CjB8BJB74HAACWB76fAADAB8ADB79BAAHMB7_hAAGMAAA-AADOAAAkAACuB8ZjB8YJB8PDB8IFAAE-B8KHAACWB8OhB8NBAABkAAAcAABYB8XBB8SHAACWB8WhB8VFAAEkAADOAABYAAAOAAAkAACuAAAiB-TfB90TB8fjAAB8B8rJB8iNAAFqB8kXAAHWB8qLB8nbAAHUB8pHAAAQAAFuAAAiB9zLB9OHB8vNAACqB8_hB8yRAAAmB86DB81FAAGAB83BAAD8B85XAAHWAAAcB8-BB89FAAEkAABEAAD6B9HDB9CFAAGAB9GRB9FBAAAOAADWAABYB9NBB9MRB9LFAAEeAABEAABYAABkB9ihB9RRAAAmB9hbB9UNAAAEB9cDB9XFAAGAB9ZBAAD8B9bXAAHWAAAcB9gBB9fFAAEkAABEAAD6AACYB9ybB9lNAAAEB9xRB9sFB9pBAAEeB9rDAAGAAABkB9wBB9vDAAAOAABEAADWAABYAACYAACAB-IJB-HjB94NAAFIB96XAAHWB-GLB-BDB9-bAADIB-AHAABKAAFuB-DHAABKB-FbAADIAAFuAAAiAACuB-SLB-LXAAHWB-RNB-ObAAAEB-QHAACqAAFsAAAkAABCCAVLCAUbB-XNAAAEB_HJB_ETB-bHAAAQB-tFB-eDAAAAB-mRB-hBAAG8B-jhAAGyB-ljAADIAABkB-ojAADIB-sBB-rhAAEkAABYAAD6B-5hB-wjAADIB-yRAAGyB-4DB-1BAAG6B-3XAACeAAAcAADkB-7XAACeB_DRB_CBB-_DAAAOB_BjAADIAADkAAA-AAA2B_GjAADIAACuCAPTB_sjB_LHAAG-B_fhB_WFB_PBAAEkB_RXAADGB_TDAAE-B_VRAABMAADoB_YRAABMB_eDB_bBAABkB_dXAADGAAAcAABEB_rRB_mFB_jBAAGaB_lDAAE-AABGB_qBB_pDAAAOAABEAAA-AABYCAOHB_9RB_2FB_xBAAGUB_zDAAGIB_1hAAGOAABkB_4hAAGOB_8BB_7DAAAOAABEAADWCAHDCAGhCABFAAGICADBAAGSCAFXAABsAAAcAABYCANBCAMhCALFAAEkAABEAABYAAD6AABKCATHCASXAABsAAAkAADqAACyCBFHCBAjCAdTCAaNAAHACAcXAADGAAAiCA_JCAgNAAFICAwhCApFCAkBAAEkCAmDAAE-CAoRAADuAAAOCArRAADuCAvBCAuDAABkAAF0AAE4CA-RCA3DCA0FAAE-CA2BAAAKAAF-CA9FCA8BCA7XAAAcAAAiAADcAAF0AABYAABCCBEJCBDTAAAQAACuAACAAAB2CCAfCBjHCBKZAADACBMNAACqCBYJCBXbCBQLAAC-CBSjAABKCBWTCBVXAADSAAAiAACuAAB6CBcLCBbbAAC-AAB6CBiTCBhXCBgjAADGAACAAAAiAABCCB_LCByJCBvbCBoNAAAECBqjAADICBuTCBtXAACeAAA6AACuCBxZAADAAAB6CB-jCB9TCB2XAADGCB8NCB5bAAAECB7ZAADAAAB6AAA6AAAQAADEAAAuAACGCGxLCDYbCDXXCDCPCCHZAAAeCCVTCCKHAABsCCMJAACeCCSfCCPjAAB8CCRNAAFMAAFICCUNAAFMAACqCCXNAAFMCDBJCCsFCCbHAABsCCdDAAAACClBCCgRAAAcCCkhCCjfAAD0AACqAABYCCrRCCqhCCpfAAAmAACqAADcAAAOCDADCC3RCCwHAABsCCyBAAHeCC2fCC1hAAAmAAEkAACqCC_BCC-hCC7HAABsCC9jAABkAACuAABYAAH4AACmAABuCDENAAFMCDOTCDHJAACeCDNjCDMfCDLHAADaAAC8AACGAAFICDWJCDVfCDUjCDTHAABKAAC8AACuAACGAABuAACoCFOPCFNXCEGTCDdZAAAgCDtRCDsfCDhjAAB8CDnHCDkJAAAQCDmNAAA6AAFICDrNCDqJAAAkAACYAAA0AACyCEFhCEEfCD9BCDyjAAB8CD4HCD1DAAD8CD3FAAD0AAE-CD8JCD7NAAAkAAA0AACYCD_jAAB8CEDDCECFAADOAAFSAAD6AACyAABYCFMjCErRCEWfCELhAAAmCERDCEOFAADeCEQBAADgAAEkCEVBCEUFAAAcAACmAADcCEaHCEZZAAAgAACyCEqJCEpNCEiBCEfFAAAcCEhDAADoAACmCEkhAACiCEoDCEnFAABEAAEkAADcAACqAADqCFLhCE8BCEzfCEwFAAD0CEyDAABkAACmCE3HCE2ZAAAgAACyCE7JCE6ZAAAgAACyAADqCFKFCFJDCFAfAADeCFEHCFDZAAAgAACyCFIJCFHNAABEAACqAADqAAAOAAFSAABYAACuAAAyCGwfCGvXCGETCFlRCFcHCFbZCFWJAADUCFYjAADYCFaNAAByAAFIAAB6CFgjCFfZAADYAAB6CFkJCFjNAAAkAAC8AADECGDhCFqjCFpZAADYAAB6CF-HCF5BCFyFCFvJAAD-CFxNAAA-AAFICF4DCF1JAABGCF3NAAD4AAFIAAE-CF9DCF8FAADOAAFSAAD6CGCJCGBNAAAkAAC8AADEAABYCGujCGThCGONCGNZCGKHAAByCGMJAABgAAAQAAB6CGSJCGRHAABKAAC8AABuCGtRCGoDCGjNCGcHCGZFAADkCGbBAADmAAEkCGiJCGfFAABECGhBAADoAAEkAAAQCGnHCGmJAABKAABuAAC8CGsBCGrFAAAcAACmAADcAABYAACuAAAyAACGCHdNCHKHCG_JCG-XCG3PAAA6CG9fCG6jAABKCG8TAAAkAACuAACGAACoCHJjCHIXCHDPAAA6CHHfCHGTAAHsAABCAACGAACoAACACHcfCHbPCHUjCHTXCHQJAACMCHSTAAB8AABCAACoCHaTCHZJCHYXAAAkAACoAACAAACuAAAuAAB2AAAICNMPCNLXCKiNCJFTCHkJAAAkCISjCHnfAAB8CHpnAADGCIBFCHsHAAA6CIALCH5hCHwBAAECCH4ZCHzDAADOCH1RAABMCH3bAACQAAFyAADACH_RCH8BAAAcCH-DAADOAABGAABYAAB2CINBCIEHAAA6CIMLCILDCIIRAAAOCIKhAABkAABYAAEaAAB2CIRRCIQhAABMAADMAAD2CIUHAAA6CJELCIrFCIqfCIZnAAHWCIjRCIcBAAAcCIiZCIfhAAAmCIhDAADOAABkAACWCIphCImBAAD0CIoDAADOAAD6AABYAABKCIvnCIufAAHWAABKCJDDCI6BCI5ZCI0RAAAOCI4hCI3fAAD8AABKAABYAACWCJCRCJBZCJAhCI_fAAAmAABKAADMAACWAAD2AADQAACACKhjCJuJCJJfAACMCJLnAAFICJhFCJOHAAA6CJgLCJZhCJSBAADWCJYZCJVDAABECJXRAACiAAAOAADACJfRCJcBAAAcCJeDAABEAADcAABYAAB2CJpBCJoDCJlRAADoCJnhAABkAABYAACmCJtRCJshAACiAADMAAD2CJwHAAA6CKgfCKFFCJ-hCJ1BAAD0CJ9LCJ4nAAHWCJ6RAAAmCJ8DAADeAAAOAABCCKERCKBBAAAcCKDDAADeAADcAABYCKfLCKQRCKJhAAAmCKLnAAHWCKPBCKODAADgAACmAADMCKeBCKZbCKUnAAAECKYDCKXhAABkAABYAACmCKdhCKcDAABkAAB4AABYAAD2AABCAADqAACuCNKLCMhJCL2fCKnnAAHWCLVFCKuHCKrTAAAQCKtjAABKAACuCLCTCLBZCKyjAAB8CK6RCK1BAAAcCK3DAADOCK5hAAAmAABkCLAhCK9BAAD0CK_DAADOAAD6AABYAAByCLUjCLTZCLMhCLHBAAD0CLJDAADeCLLRAAAmAAAOCLSRCLPBAAAcCLRDAADeAADcAABYAAByAACuCLxBCLkjCLZHAABKCLbTAAB8CLjDCLiZCLfRAADgCLhhAABkAABYAAByAACmCLwTCLvDCLoHAAAQCLuZCLrRAAAOCLthAAD8AABYAAByAADQAACuCL1RCL0hAAAmAADMAAD2CMgHCL5TAAAQCMfjCMIFCL9DAADiCMDhCMARAADuCMCBAADwAAAOCMHBCMGRAAAcAABYAADcCMaBCMTbCMMnAADICMSDCMPRAAAKCMRZAAAoAADAAACmCMZDCMWRAAAKCMYhAABkAABYAAB4CMeRCMdhAADuAADMAAD2AACuAAC0CNJTCNIjCMlnAADGCMnfAAB8CNHHCM2BCMvRCMsDAAAOCMuFAAAcAABECM1hCMyDAABkCM0FAAECAABEAABYCNCFCM5DAADOCNBhCM8RAABMCNAbCM_ZAAAoAADAAAEAAADKCNGRCNFhAABMAADMAAD2AACqAABUAAAYAAAGAAAaCQGNCQFXCOsTCN5RCNSJAAAkCNmjCNlfCNWHAAHsCNeFCNZBAAAcCNbhAABMCNdDAADOAAHyCNkDCNhhAABMCNjBAAAOAADMAAHwAACGCN4HCN3fCNwDCNrhAAA2CNtBAAAOCNvFAADOAADMCN2FCNzhAAA2CN1BAAAcAABkAADQAACGAADECOTFCOSfCOHHCN-nAACqCOGhCOBjAAHsCODBAAA-COFDAADOAAD6AABYCOJJAAAkCORjCOQhCONBAAECCOPDAADOAAAKAABYAADEAACGCOrBCOqfCOfHCOYnAACqCOehCObDAAD4COdjAAHsAADQAABYCOhJAAAkCOpLCOojCOnDCOmhAABkAABYAAHwAADEAAAuAACGAAD2CQEjCQDfCPWHCOxnAACqCPHFCPAhCO1JAABKCO3BAAA-CO_ZCO-LCO7RAAA2CO9DAADkAAAOAABCAACsCPGRCPDDAADkCPFBAAAcAADcAABYCPPRCPODCPLhAAA2CPNBAADmAADMAACmCPVBCPUDCPThAABkAABYAACmAAD2CQCJCPxFCPmhCPbnAAFICPlZCPeBAADWCPkLCPhRAACiCPjDAABEAAAOAAAuAACsCPwLCPpnAAFICPvRCPsBAAAcCPuDAABEAADcAABYAAAuCQBLCP0nAAFICP8BCP7DCP4RAADoCP6hAABkAABYAACmCQARCP_hAACiAADMAAD2AAAuAAAQAACGAACuAAAaCReHCRdLCRcfCRbXCQwJCQNjAABKCQvTCQQnAADSCQiRCQbFCQUBAAAcCQaZCQXDAADOCQZhAAC4AABkAACsCQhDCQeBAAAOCQghAAC4AADMAADQCQqBCQphCQmDAABGCQoFAAD-AADQAABYCQuFCQtDAADOAAD6AAD2AACuCRaTCRZjCRARCQ1hAABMCQ7BCQ4FAAAcCQ6DAAAOAABECQ_DCQ-FAADOAADMAADKCROFCRNhCREnAADGCRGBAAECCRIDAADOCRMbCRLZAAAoAACsAAEAAABYCRYBCRXZCRSbAAAoCRWhCRVDAABkAABEAABYAACsAAD2AABUAAAYAAAaAACGAAAGAAAU"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1448
