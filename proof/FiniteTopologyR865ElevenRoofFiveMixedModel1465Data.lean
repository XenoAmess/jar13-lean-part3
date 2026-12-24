module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1465

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [68], [132], [136], [257], [258], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786861, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22787, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨164227, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨165163, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20486, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨187432, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99624, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196693, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨186496, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23040, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨536582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨633128, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176168, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨15366, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨210176, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨111747, ⟨[(1,6), (2,6), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨100485, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨211973, ⟨[(1,6), (4,6), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨101421, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557776, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312016, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534696, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211117, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨733189, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13824, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨307840, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨26792, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198918, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98947, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨411907, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99029, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨280744, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163864, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨120963, ⟨[(1,6), (2,6), (0,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨100680, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨184392, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨296472, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295600, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨166096, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨12968, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨98331, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165416, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨166472, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13464, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨307224, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨664835, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨25861, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨394499, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨218464, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222544, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217093, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221237, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21813, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨21859, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25939, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22112, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨21253, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917584, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨396294, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨25397, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396368, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298056, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297184, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨99883, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨328104, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨538776, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340376, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨190024, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14510, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨198245, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨788648, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164685, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨329901, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327731, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨26931, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨821376, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534835, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295347, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨410312, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99507, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨23600, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327781, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25005, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨311685, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨121899, ⟨[(1,6), (2,6), (0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197325, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨22680, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨577560, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨610307, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨311326, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨346267, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313627, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610712, ⟨[(0,7), (2,7), (0,8), (1,8), (2,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨124232, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557086, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25758, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨599195, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨122925, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118813, ⟨[(1,6), (4,6), (0,7), (2,7), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118859, ⟨[(1,6), (2,6), (0,7), (4,7), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20893, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566555, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨21192, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198813, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨578176, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨611072, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨565936, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592387, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100893, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨99096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨100939, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨410373, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨578736, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨577923, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨557445, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119989, ⟨[(1,6), (4,6), (2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124037, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566808, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨558304, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120035, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99557, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨26118, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166022, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨329219, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197016, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100563, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨536656, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344147, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311763, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330757, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨309382, ⟨[(2,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨12715, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨13571, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨307587, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279752, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533704, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨411800, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340736, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨166958, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨342533, ⟨[(1,6), (4,6), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560168, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346627, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25262, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279214, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311942, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328363, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨539136, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13653, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨164309, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨664232, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨656133, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨191016, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199173, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨344520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨344779, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199733, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨296219, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨279710, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328859, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨313880, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨177280, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨165094, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨189574, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13518, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨184709, ⟨[(1,6), (4,6), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177485, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨189771, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12390, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13157, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨330339, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨166219, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨297142, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨281136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨278582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279349, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨309832, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨280070, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655773, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217544, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BG-lAYtVAGWXAAFdAAAaAAHnAAAkACjjABAJAALLAACKAANNAADuAA_bAAQZAACOAASTAACIAAoPAAZDAAWHAAFoAAYfAABwAAFQAAhhAAcRAADGAAgBAAfFAAGWAAA8AAAOAAnBAAkHAAFoAAmfAABwAAFQAAE0AA-fAA1DAAwBAAtRAADIAAvhAABYAAFcAAyFAADqAA0HAACGAAFWAA9FAA6BAA5HAACGAAFWAA8HAACGAAFWAAA8AAFaAAACABCTAACIACSNABJfABGPAABwABIHAADwAAAIABtFABehABNLAAAsABPBAAGWABZZABSbAACOABUDAADqABYHABXPAACaAAFeAAFUABdPABcHAACaAAEyAAFaABgDAADqABoPABjHAACaABnBABmRAAAuAAFkAACmABsRABrBAAAuAAB8AAA0ACNZAB8hABxRAADGABzLAAAsAB1bAACOAB7HAB6BAB5DAABYAAAAAADsAAFUACGHAB_PAACaACFBACCbAACOACELAAAsAAFeAADCACMBACJbAACOACLLAAAsAAFUAADCACRHACQPAACaAAFaAAEyACiZACVbAACOAChLACcfACZHAACeACbPAABwAAAIACgHACfPAAAoAABgAAFQAAACAABqAGVZAE4LADvfACoPAABwACqHAACeADMFAC9TACuDAAC6AC2hACxRAADGACzBAAGWAC1JAABQAAAEAC4JAABQAC8BAC7RAAAuAAGIAABYADLJADADAAFsADGBADDRAAAuADFhAAGWAABIADKRADJhAADGAABYAAAOAAAIADcJADPTAABQADXBADWDADTRAADWADVhAAEKAABIAAC4ADbRADahAADGAADCAAHGADmRADfhAADGADlBADkDADjTAAAOAAAIAAC4AADCADuBADtTADsDADrhAAGGAAGIAAC4AAAIAAIEAEPFAEITADzDAAC6AD1JAABQAD_hAD4BAAGWAD-HAD7PAAAoAD9RAADGAAA2AACGAEHHAECPAAAoAEGBAEFRAAAuAAA0AABYAACGAEOPAELHAAAoAENNAAAsAAFQAACCAEjJAESTAABQAEaRAEZDAEWBAADWAEYhAADGAADCAAC4AEiBAEhPAEeHAAAoAEgNAAAsAAFQAACCAAHGAE3HAEmPAAAoAE2TAEvhAEqRAADGAEuBAEtDAAGGAAC4AAF0AE1BAE0DAEzRAAAOAAA0AAC4AADCAACCAACGAGEbAE7TAABuAFZfAE-PAABwAFMBAFFDAFCRAAGcAFEhAAGkAABIAFLFAFIRAAAuAFKhAAGWAABIAAC4AFUFAFPDAABSAFTRAFShAADGAABYAAAOAFYRAFXhAADGAADCAAHGAF3FAF2PAFpHAFeDAABSAFkRAFhBAAAuAFjhAADGAABYAFoBAFnhAAGWAABIAAAOAFrDAABSAFxhAFuBAAGWAFwRAADGAAAOAF1BAF0RAAAuAABIAABYAACCAF_BAF-DAF7RAAGcAF9hAAGkAABIAAC4AGDRAGChAADGAADCAAHGAGUNAGTJAGITAAAmAGOPAGLHAACaAGNfAABwAAFUAGSfAGRHAADwAAHEAACCAAHQAAACAADEANiTAJJJAGaLAABQAG6NAGddAAAYAGfnAABsAGhjAACIAGxPAGwZAGlHAAAIAGrhAGobAABuAGqfAABwAAFUAGtbAABuAGvfAABwAAFUAADEAG5fAG0HAACcAG4bAG3ZAABuAADEAABkAAEwAHmHAG9fAACcAG_PAAAIAHRRAHCjAACIAHQnAHFhAADGAHLFAHIDAAIGAHKBAAAiAABYAHPDAHOBAAAOAABaAAGEAAEwAHlnAHcFAHVDAAIGAHXjAACIAHbBAHahAADCAAA0AAA2AHejAACIAHkDAHjBAHihAAGGAAA0AAAuAAGEAAEwAIabAIBRAHqhAADGAHsjAACIAHwfAHvPAABwAACaAH8FAH3DAH0dAAGCAH2ZAABuAACYAH7BAH6nAAAiAAFQAABYAIABAH_DAAAOAAEMAACUAIFfAIEPAABwAACaAIZhAIIjAACIAISDAIPFAIMdAAGCAIOZAABuAACYAIRBAAGGAAAuAIYFAIXBAIWnAADCAAFQAAH0AAEMAACWAJInAI1FAI0dAIfDAAICAIhjAACIAIrBAIkRAAAiAImhAAA6AIqfAIpPAABwAACaAACWAIzPAIufAABwAIyRAIxhAADGAABYAAH0AACaAAACAJHPAI4fAABwAI6jAACIAJGDAJBhAI-BAAGGAJARAADGAAAuAJFBAJERAAAOAACWAACUAAEMAACaAAAcAJLjAACIAKzPAJOfAABwAKyHAJjNAJSLAAAoAJUdAAGgAJWnAAHKAJcDAJbZAJabAABuAAHQAADEAJiFAJhZAJgbAABuAAHQAADEAAC4AKPDAJ-hAJnLAAAoAJzbAJqZAABuAJydAJtFAAGCAJvRAADGAJxBAAGGAAAuAABqAJ9nAJ2BAAGGAJ8dAJ5FAAICAJ7RAADGAAAuAAACAAAcAKKFAKBdAAICAKDnAAIGAKJZAKGbAABuAKILAAAoAAACAABqAKOBAKNRAAAOAADiAABCAKxFAKiRAKThAADGAKVLAAAoAKdbAKcBAKZZAABuAKbdAAC-AABqAABYAKhnAKgBAAAiAABYAAAcAKwBAKvhAKmLAAAoAKsbAKpZAABuAKrdAAA6AABqAKunAADCAAAcAADiAAEWAAAKAACGAM7FAL-NALRLAK4dAAAWAK6nAAAeALQZALFRAK-BAAAqALEfALBhAADGALDDAAE4AABYAAEwALPhALIDAAE4ALOfALLBAAEeALNHAACeAAAEAAEwAAEuAADEALnnALUDAAIGALeBALXhAADCALZRAAAiALdHALcfAAFQAAA0AAGIALiRALhhAADGAABYALmHALlfAAFQAAA2AAAEAL9bAL6dALrDAAGCALxRALuhAADGALwBAAC-AABYAL5fAL4hAL1BAAA6AL3HAACoAAAEAAEuAAEwAL8ZAABuAADEAAHQAM6fAMfRAMMbAMDZAABuAMLdAMGDAAGCAMIhAADGAMKBAAC-AABYAABqAManAMPBAAAiAMVdAMSDAAICAMUhAADGAABYAMZHAMYLAACeAAACAACaAMeLAMdHAACeAACaAAAcAM5hAMsDAMjdAAICAMrZAMmbAABuAMqLAMpHAACeAACaAAACAABqAM4BAMvdAAA6AM3ZAMybAABuAM2LAM1HAACeAACaAAACAABqAAEWAADiAACiANZDANChAM_RAADGANBBAAGGAAAuANQBANFRAAAOANPHANOfANNNANKLAACeANMnAAFQAAEuAADiAAA0AAGIANYHANXfANWNANVnAAFQAADCAABCAABaAAFYANhfANgHANfNANenAAFQAAC4AAAKAAEAAAGEAUcPAQlRANmfAABwAOSHAN3NANqdAAGgANsnAAHKAN2jANvJAAFoANxLAAAoAN1bAN0ZAACOAABGAADcAAGOAORJAN6jAAFoAN8hAADGAOEBAN_DAAAEAODFAOCnAAAiAAGOAAC6AOQFAOPDAOIdAAHaAOOZAOLbAACwAONLAAAoAAACAABGAABYAAHMAAAmAP-jAO_JAOWLAACKAOqnAOhDAOaBAADIAOcNAADmAOeFAAC4AOghAADGAACUAOjNAADmAOlhAADGAOpFAOoBAAAiAAFmAAC6AO-bAOthAADGAO3BAOwDAADIAOyZAACOAO2dAO1FAAC-AAC6AABGAO9NAO8DAO7FAAAKAADCAAFgAAFQAAFUAPPnAPIFAPDBAAAiAPFDAAC4APHhAADGAACmAPODAPLBAADIAPNhAADGAAFiAAC6AP9NAPobAPdDAPUZAACOAPcdAPXBAADIAPZFAAB4APbhAADGAADCAABGAPnFAPghAADGAPmBAPjdAAC-APlZAACOAABGAACmAAC6AP8LAP1FAPsdAAAWAP0ZAPvBAAAqAPxDAADeAPzhAADGAACmAABGAP7DAP4BAADIAP6hAADGAADCAAC6AAFUAAAmAQknAQjNAQCLAAAeAQEhAADGAQiJAQRFAQMZAQJbAAGQAQLdAABqAAHIAQOBAAAiAQQDAAAKAABYAQZZAQYBAQVbAAGQAQXdAABqAAHIAAHMAQhdAQgBAQfDAQebAADaAABOAAC6AAHMAABGAACGAACuAAGOAS7NAR2nAQpLAAAeAQrHAAHKARRjAQuJAADmARAFAQxDAAC4AQ_BAQ4ZAQ1bAACOAQ3dAADEAADcAQ-bAQ7fAABwAQ9hAADCAAFkAACSAAAOARQBARHZAREbAACOARGdAADEAADcARPDARObARLfAABwARNhAABYAAFkAACSAAC6AAAuARTfAABwAR1JARkFARdZARYDAAAKARcBARbhAADCAABIAAAOARfDAAAKARjBARihAADCAABIAAAOAR0BARtZARsDARpdAABqARrbAAGQAAHIAAC6ARzDARydARxhAAGSAABIAABGAAC6AAAuAACGASWdASVjAR6JAACqAR8HAAGgASIFAR_LAAAWASHbASCDAAB4ASGhASFBAAA6AAAOAAEuAAIKASSbASRBASMfAABwASQDASPhAABYAAEuAAC6AAAuASULAAAWAAIKAAGOAS6ZAS5jASiJASbLAACKASdHAAFoASfbAACOAShfAABwAAFUASkbAACOAS4LASvFASofAABwASuhASrBAAEeAStDAADeAAAOAAEuAS3BASyHAAAoAS2DAS1hAABYAAEuAAC6AAAuAADcAAGOAABGAUbJAT6jAS_LAACKATdbATCZAACOATQDATFHAAFoATHfAABwATPhATKBAABYATOFATNdAAB4AABGAAAuAACWATcBATTfAABwATbFATYhATXdAAA6AABGATaHAAFoAACWAAC6AAAOAT5nATsFATrdATiDAAB4ATqBATlhAAA6ATnHAAFoATpfAABwAACWAAAOAAACAT4BAT3DATwHAAFoAT2dATzhAABYAT1fAABwAACWAAACAAC6AAAuAAAcAUanAT9fAABwAUZHAUSDAUNFAUCdAAHaAUMhAUFBAADCAULZAUIbAABKAUKLAAAoAAACAABGAABIAURBAUQhAAHcAABIAAAuAUYFAUXBAUWhAADCAABIAAAOAAC6AACuAAGOAAAmAXAjAVxJAUgLAACKAVgnAUjNAADmAVHFAUmDAAC4AU2ZAUthAUqBAADCAUsRAADGAAAOAU1HAUwfAACGAU0BAUzRAAAiAAA0AAB8AACaAVGHAU_BAU6hAADCAU8RAAAiAU-fAACGAAA0AVFRAVChAADGAVEfAACGAAB8AAAOAACaAVfHAVOZAVLbAACOAVNdAADEAAACAVeDAVXBAVSRAADIAVUfAACGAVWhAABYAAA0AVdRAVahAADGAVcfAACGAABaAAAuAAC6AACaAVsbAVjZAACOAVrdAVmNAACqAVqfAVpHAACGAACaAAEwAABGAVwHAVvfAACGAAEwAABkAW_NAWgnAV1LAAAeAWfHAWadAWHFAV6DAAB4AV8fAACoAWChAV_BAAA6AWBRAADGAAAOAWGBAWFRAAAiAAA0AAB8AWJfAACoAWRRAWMhAADGAWQBAWPDAADIAAC6AABaAWZBAWUZAADEAWYDAWXhAABYAAA0AAC6AAAuAWebAWdZAACOAABGAADcAAAIAW4bAW1dAWwFAWlDAAB4AWrhAWoBAAA6AWqRAADGAAAOAWvfAWuHAACoAAAIAAEwAW0fAWzHAACoAAAIAAEwAW3ZAACOAABGAW-LAW9HAW8fAACeAAEwAAAIAAIKAAAmAYsfAXlHAXknAXFNAAFQAXjJAXUDAXJFAAFCAXPBAXMRAAHYAXOhAACmAABIAXTRAXShAADGAAHMAAAuAXiFAXbhAXYRAADGAXaBAADCAAAOAXhBAXeLAACeAXgRAAAiAABIAABYAAC6AAAmAAGOAYrJAYqnAYpNAXqLAAAeAYIFAX5ZAXuDAAAKAX0BAXxRAAAiAXzhAADCAABIAX4RAX3hAADGAABYAAAOAYBRAX8hAADGAX-BAAAiAYADAAAKAABYAYDDAAAKAYHBAYGhAADCAABIAAAOAYYZAYPhAYMbAAGQAYOdAABqAAB0AYXDAYWBAYTbAAGQAYVdAABqAAB0AAHMAAC6AYoDAYndAYghAYdRAADGAYfBAAGSAAAuAYmBAYlRAYkbAADaAACkAABIAAHMAABGAAC6AACaAAGOAAAIAACCAu3LAh0dAYxNAAAWAdBJAaQXAY1TAAH4AZfPAY4HAACEAY6fAACQAY8jAACKAZKFAY_DAAH8AZFRAZChAAB6AZEBAAAuAABYAZJBAZIhAAA6AABIAAAOAZWRAZNhAAB6AZVBAZUDAZRZAAAyAZTbAAEOAABuAAEMAACUAZeBAZZZAAEiAZdDAZchAAEKAABIAAEMAAEGAZhjAACKAaPfAZ4DAZlFAAH8AZnZAAEiAZvhAZqRAAB6AZsBAAEKAZuHAACeAAAGAZ3RAZ0BAZzbAAEOAABuAZ2HAACeAAEqAABIAZ6ZAAEiAaERAZ9hAAB6AaBFAaABAAAuAABYAaDHAACeAAEmAaObAaNBAaIHAACeAaMFAaLhAAA6AABIAAEmAAAOAABuAACCAaSjAACKAbmFAaVDAAH8Aa7TAacRAaZBAAH-AabhAAH6AABYAasfAajbAagHAACeAaiPAACgAACaAarnAamZAAEiAaqBAaphAAA6AABUAAGcAAAwAa0PAavHAAAIAazhAayBAAA6AAH0AACWAa6nAa5BAa4hAAA6AAA0AAA2AAEwAblnAbQfAa_HAACeAbHBAbChAAA6AbGRAbFPAAEkAACaAABIAbJZAAEiAbPRAbOPAbNhAAA0AABYAACaAAAOAbaBAbThAAA6AbZPAbYRAbXHAAAgAACuAABIAACCAbkRAbjPAbiHAbfZAAEiAbhhAAD2AABYAACuAACCAAAOAAGOAcSTAbtfAbqPAACgAbsHAACeAACaAb_PAbwHAAAIAb4hAb3DAb0BAAEKAb2RAAH6AAAuAAEMAb-RAb9BAb8DAAAOAAEMAACUAACWAcRnAcKhAcDZAAEiAcJDAcGBAAEKAcIRAAH6AAAuAAGEAcQBAcPDAcORAAAOAAA0AAGEAABaAAEwAdAnAcpfAcWZAAEiAcoDAcZHAACeAchBAcchAAEKAcgRAcfPAAEUAACaAABIAcnhAcmPAclRAAA0AAAuAACaAAHMAAC6Ac_DAc2hActZAAEiAc1PAcwBAAEKAc0HAczRAAD2AAAuAACuAACCAc-BAc9PAc8RAc7HAAAEAACuAABIAACCAAHMAAC6AAGOAfZXAdsPAdFfAACQAdHHAACEAdrjAdKTAAC0AdqnAdZFAdODAAB4AdUhAdRBAAA6AdTRAAB6AAAOAdYBAdXRAAAuAAFkAACmAdhRAdchAAB6AdgBAdfDAAB-AAAKAACUAdpBAdkZAADEAdoDAdnhAABYAAFkAAAKAAAMAAFQAACGAesTAdvjAAC0AeFhAdyRAAB6Ad8FAd1BAAA6Ad3DAAC6Ad7HAd6fAACeAAA2AAAEAeEDAd_BAAG0AeDHAeCfAACeAAHCAAAGAAAKAehFAeIZAABGAeabAeTHAeMfAACeAeODAAC6AeSBAeRRAAAuAAA0AABYAeZRAeWBAAAuAeYDAAC6AABYAAGIAegRAeffAeeHAACeAACwAAHgAABUAerBAeqDAelRAAAOAepHAeofAACeAAA0AAGIAAAKAABCAfYHAevfAACeAfDRAeyhAAB6Ae8BAe7jAe2DAAB-Ae6nAe5FAAAuAAAKAABgAACCAfCFAfBDAfAjAAB4AACCAAB8AACAAfXjAfWnAfNFAfIDAAB4AfMBAfLhAAA6AAA0AAAOAfVBAfQZAADEAfUDAfThAABYAAA0AAAKAAAMAABgAACCAAAIAhzTAhMPAghFAf8jAffDAAB4AfpRAfiBAAFqAfkHAAGmAfmfAACCAfohAABIAACmAf1nAfsZAADEAf0BAfvHAAGmAfxhAAA6AfzfAACCAACWAAEWAf7bAf4HAAGmAf6fAACCAAFQAAAwAgWRAgFfAgABAAEkAgCDAAG6AgEhAAA0AABYAgVHAgQBAgJDAAAOAgLhAAA6AgNbAAEgAgPnAAAgAAAwAgSDAAG4AgUhAAD2AABYAACGAgghAgdDAgaHAAG4AgcfAAG6AACGAgfBAAA6AAEWAADiAg3jAgkfAACCAgmHAAGmAg2nAgvRAgqhAABIAguDAgtBAAAOAACUAAAKAg1BAg0DAgzhAABYAACWAAAKAAAuAAFQAhLDAhGhAg_fAg8BAAB8Ag-RAAA0AAAuAhFHAhCBAAG8AhERAAD2AAAuAACGAhKRAhJBAAAOAABCAADiAAAKAhyHAhPfAACeAhxjAhwnAhfFAhUDAAB4AhaBAhXhAAA6AhZRAAFqAAA0AheRAhdhAABIAAGMAAEWAhphAhiZAADEAhoDAhlBAABYAhnRAABIAAAuAAAKAhvBAhuDAhtRAAAOAAA0AAAKAABaAAEwAACiAACaAAAmAoEbAl9ZAienAh5JAACSAh7NAAAcAiLHAiCPAh_XAABkAiBTAACkAAAmAiEfAACeAiGjAACOAiKXAiJTAAG-AACCAACiAiVXAiOTAAG-AiUPAiRfAAEQAiTjAACOAACGAAAIAiXjAACOAidfAicPAibTAAByAAAmAACaAACGAigjAACOAkWfAjjTAikPAAByAimJAACSAjChAi1DAiqBAAGkAisHAACeAiuRAAGqAi0FAixNAAHuAizXAAC6AACaAAIEAjBFAi4RAAGqAi6HAACeAjABAi9NAAEeAi_XAAGuAACaAAAEAAC4AjaFAjXRAjOBAjHDAAAOAjJHAACeAjLNAAHwAjNXAAAuAACaAjWDAjRHAACeAjTNAAHuAjVXAAC6AACaAABYAjZHAACeAAGIAjiBAjhDAjeRAAAOAjgHAACeAAGIAAC4AADCAkVXAjmHAACeAkAFAjtDAjqPAAGYAjsJAACSAAAIAj3RAjwBAAAuAj2hAjzPAAA0Aj1JAACSAAAIAABYAj_BAj-hAj7PAABaAj9JAACSAAAIAABIAAAOAkMBAkLDAkEJAACSAkKPAkHRAAGeAkJhAAGkAABIAAAIAAC4AkURAkThAkQPAAA0AkSJAACSAAAIAADCAAHGAAGOAlMhAkvTAkaJAACSAkuHAkdPAACkAktXAkmFAkhBAAGuAkjDAAC6AklRAAGqAAA2AksDAkpBAAGkAkrRAAGqAAF0AAC4AAEwAACGAlLPAlAHAk_XAk0RAAD2Ak6FAk3DAAD-Ak5BAAEIAAAOAk-BAk9DAAGkAAC4AAHGAAGOAlKNAlFDAlEJAACSAACGAlJFAlIJAACSAACGAAC4AAFQAACCAlkPAlhHAlQTAACkAlgXAlZFAlUDAAD-AlYBAlXRAAAuAABIAABYAlfBAleDAldRAAGaAABIAAC4AADCAAGOAljJAACSAACGAl8XAlnJAACSAl7HAlyFAlxTAlsDAAC6AlwBAlvRAAAuAAA0AABYAACCAl6BAl5TAl4DAl3RAAAOAAA0AAC4AACCAADCAACGAAEwAmhnAmANAAAcAmgJAmDjAACKAmRfAmKPAmHXAAEQAmJTAACgAABGAmMHAACeAmQTAmPXAAIKAACaAAFWAmZXAmYHAmVPAABkAmXTAAIKAACCAACYAmfPAmeHAmdTAAAIAABGAACYAABEAABqAoDjAmkJAACKAnaHAnRTAmoPAAGmAmqfAACeAm-hAm1DAmuBAABYAmwRAABIAm0FAmzNAADeAABqAAF0Am3RAABIAm9BAm8FAm7NAAEeAABqAAA8AAFyAnIDAnHRAnCBAAAOAnGFAnFNAADeAABqAADCAAA0AnQBAnPFAnORAnNXAAAuAAEwAAA0AAA8AAE0AnZXAnYNAnVfAACeAnXPAACaAAFaAABqAABGAoCfAnjPAneTAACCAniXAnhNAADyAABqAABGAoBXAoATAnzFAnoDAAC6AnuhAnrBAAHMAntRAABIAAAEAnyBAnxRAAAuAAE-AAE0An_DAn6BAn3hAABYAn5RAAAOAAE-An-RAn9hAABIAADCAAFOAAA8AAAIAAEsAAEyAADEAu2XAqrNAoInAAAeApqFAo7hAoMBAAEeAoORAADoAomDAoZPAoSJAAAKAoUHAACaAoWfAADyAoYTAAC6AAF6AobTAAC6AolfAoejAADeAokZAohHAACeAojJAAAKAAAIAABuAAFwAoyfAoxjAowTAorPAACCAotHAACeAovJAAAmAAAEAAAOAAC8Ao6PAo1HAACaAo5JAo4TAAAmAAAOAAFSAAFwApVPApGDAo_JAAAKApBHAACaApDfAADyApFTAAC6AAF6ApURApJHAACaApPJApMjAACKApOBAAAuAABYApRfAADyApTBAAAuAACmAADAAppRApofApfDApaJAAAKApcHAACeApeTAAC6AAAIAphBAAAuApjHAACeApnJApmjAACKAABYAAFGAAFwAADAAqWDAqBhApuRAADoAqABApxTAAHyAp5fAp0JAAEKAp2HAACeAp4PAADyAAAIAp_PAp8JAAEKAp-HAACaAAF6AAFwAAC-AqVRAqUBAqFJAAEWAqNfAqIHAACeAqKPAADyAqMTAAAOAAAIAqTPAqQHAACaAqSTAAAOAAF6AAFwAADCAADAAqqZAqhfAqgjAqbPAADyAqdJAACKAqfHAACeAAFEAAC4AqpPAqkHAACaAqoJAqnjAACKAAC4AAFCAAFwAAA8At7PAsAfAqvnAAEQArRJAqyTAACgArCDAq7hAq2BAAEKAq4FAAH2Aq6RAAA0AAC-ArBRAq-BAAEUArAFAAH2AADCAADAArQFArLRArGhAAA0ArIjAACKArKBAAAuAABYArPhArOBAABaAAAOAADAAAGCAr_ZAroFArdhArWBAABaArYRAAA0ArcDArbTAAC6AAAQAADaArnRArmTArhDAAC6ArjjAACCArlBAAAuAABYAAAQAADAAr0RArzTArshAAA0ArujAACCAryBArxDAAAOAAAKAABCAAAQAr-BAr9TAr4jAACCAr8DAr7hAAB8AADAAAAKAAAQAAC-AABqAtMHAspJAsETAAAIAsWRAsHhAAD2AsPFAsKBAAAuAsMDAAEAAsOjAACKAABYAsVDAsSBAAAEAsUnAAEEAADCAAGCAsgFAsdhAsaBAAEIAscDAAEAAAAOAsfjAACKAABIAsoBAsnDAskhAAEKAsmjAACKAABIAAGCAAC-AtLTAssnAAEEAtKZAs9RAswhAAD2As4FAszBAAAuAs1DAAC6As3jAAGmAABYAs8BAs7DAAAOAAAKAADCAtJhAtEBAtBDAAG8AtDFAAEIAAAKAtIDAtHFAAC6AAC-AADaAADAAABqAAAQAtyJAtPjAACKAtxZAtgRAtfTAtUhAAH6AtaFAtXBAAAuAtZDAAC6AABYAteBAtdDAAAOAAEMAACUAAD8AtwhAtpDAtkBAAEKAtoFAtnTAAC6AAD8AAC-AtvBAtuFAttnAADCAAFQAAEMAAHsAAFAAACYAt6ZAt5TAt4jAt3nAAGOAAFQAACGAAAQAABqAu1HAt-fAACeAuuTAuDjAuCnAAGOAAFwAubRAuQDAuHBAAAOAuPZAuKFAAC6AuOhAuNnAAEuAAFwAAF4AAHgAuaFAuZZAuUBAAAuAuYhAuXnAAEuAAFwAABYAAHgAAHkAutZAuoBAunhAuiDAuhnAAFgAAFwAumFAulnAADCAAFwAAHkAAA0AusFAurDAAC6AAA2AAC-AAHgAu0ZAuzJAuyjAACKAACCAAAQAABuAAASAAAUBBpbA6UXA1rTAwgjAu9dAAC0Au_nAAGOAvLfAvCPAACCAvKHAvFNAACuAvHZAACOAvJJAACGAABqAAAoAvzhAvORAABIAvcBAvRFAAHMAvTZAACOAvZJAvWNAAAmAvYDAABYAAA8AvbDAABYAAA8AvoNAvfJAAAmAvhZAACOAvnPAvmDAvlFAAC6AADUAADWAAFuAvqZAACOAvyJAvxPAvwDAvvFAAC6AAAqAADYAAF8AABqAwPPAwIHAv3JAAAIAwBFAv6DAAC6Av8ZAACOAwABAv_NAACaAABqAAE0AwDZAACOAwHBAwGNAACaAABqAADCAwKZAACOAwOJAwNNAAAmAAFQAAEyAwZBAwYRAwXNAwUJAAAmAwWZAACOAAFuAAF8AAA0AwfFAwcDAAC6AweZAACOAAE0AADCAzEPAwpfAwkZAAByAwmdAACQAwonAAEQAADEAx1HAwsJAAAIAxUZAxBDAwwFAAC6Aw6hAwzdAABGAw1BAAGkAw3RAAGqAw5NAACaAAAqAw8NAACaAxABAw_RAAAOAADKAABCAxLRAxEhAAGqAxKBAxHFAAAuAxJNAACaAAAKAABYAxTBAxQFAxPhAAGuAADKAxSNAACaAAAKAADWAxWNAACaAx0dAxlhAxeBAxbDAAG0AxdFAAA6AAAKAxgRAAB6AxkDAxjFAAC6AAAqAADWAxtFAxoDAAC6AxsBAxrRAAAuAADKAABYAxzBAxyDAxxRAAAOAADKAAAKAABCAABqAyphAyMZAyBDAx6BAAGkAx8nAAG-AyANAx_JAAAmAACGAAFQAyDRAAGqAyLJAyGNAAAmAyKFAyJBAAGuAAA4AAEMAACGAyidAyPRAAB6AyZDAySBAAG0AyUFAAC6AyYNAyXJAAAmAACGAAAqAyhBAycFAAA6AygJAyfNAAAmAAEMAACGAAA4AyonAynNAymJAAAmAACGAACYAADEAzDJAysNAAAmAy8FAy1ZAywDAAC6Ay0BAyzRAAAuAABAAABYAy7RAy4BAAAuAy6DAAC6AABYAABAAzCBAzBDAzARAAAOAABAAAEMAACUAACGA0GRAzNhAzIZAAGqAzKdAAB6AzMnAAEuAADEAzrBAzQDAAAOAzSFAAAuAzeNAzVJAAAmAzdfAzcHAzZZAAIAAzbdAACoAAA8AAAoAAC2AzqfAzjZAzinAAG-AAC4AzpdAzoHAznJAAHeAAAKAAAoAAA8AAHiA0FDAzuFAAC6A0AfAz3ZAz2HAzzNAAIAAz1JAACyAABCAAAoAz_dAz-HAz7NAACoAz9JAAHeAABCAAAoAADQA0ENA0DJAAAmAAC2AAGAAABYA1UfA1THA0eZA0LJAACyA0VDA0UhA0PBAAGkA0RFAAC6A0TNAAIAAAAqAADKA0XNAAIAA0dBA0cFA0bhAAGuAADKAAAKAADWA0ydA0hJAAHeA0jNAACoA0rDA0qhA0nBAAG0A0pFAAC6AAAqAADKA0xBA0wFA0vhAAA6AADKAAAKAADWA1ANA09DA02JAAAmA08hA05BAAFmA07FAAC6AADUAADKA0_nAAFQAADEA1KDA1DFAAC6A1JBA1IhA1HJAACmAABqAADMAAAqA1SBA1RFA1QhA1PJAAFiAABqAADMAAA8AADYAAAoA1qJA1XNAAAmA1hFA1ghA1fnA1cBAADCA1eDAAC6AAA2AAF8AAA0A1pBA1oDA1nhA1mnAAFgAAF8AAA0AAHiAAAqAAC2A4TPA2YfA2XJA12jA1xdAACQA1zNAACiA11ZAACOAADgA14nAAEQA16dAACQA2WZA2JDA2CBA1_RAAGeA2BhAAGkAABIA2EFAAGYA2IRA2HhAAA0AADCAAHGA2VFA2QRA2NhAAA0A2PBAAAuAABYA2UBA2ThAABaAABIAAAOAAC4AADEAABQA4SJA3JNA3GjA2ddAACqA2xRA2ghAADiA2inAADmA2qBA2lDAAEWA2nFAAAuA2pZAACOAAA8A2uDA2tFAAAKAADCA2wZAACOAAE0A2zZAACOA29DA22FAAAKA28BA25hAABYA27HAACaAABAAADkA3FBA3EFA3BhAABCA3DHAACaAABAAAA8AAAOA3IHAACaAACsA3tjA3MZAACOA3sdA3PHAAGoA3dFA3SDAAB4A3YhA3VBAAA6A3XRAAB6AAAOA3cBA3bRAAAuAABAAAD0A3lhA3gRAAB6A3kBA3jDAABYAAE4AAAqA3rBA3qDA3pRAAB-AABAAAE4AACUAADgA4RHA3yZA3xnAAD4AAGKA4QdA4DFA38hA33BAAA6A35RAAB6A37DAAEAAAAOA3-DAAEAA4CBA4BRAAAuAABIAABYA4LBA4KDA4HRAAAEA4JhAAE6AABIAAE4A4PRA4OhAAB6AAECAAAqAADgAACsAABQA6TJA5WjA4vNA4YdAACqA4anAADmA4cZAACOA4qRA4fhAADiA4lDA4iBAAEWA4kFAAAKAADCA4pBA4oFAAAuAAA8AAE0A4ufA4tHAACGAAAoAAFaA4xZAACOA5VdA5EFA41DAAB4A47hA44BAAA6A46RAAB6AAAOA4_fA4-HAACGAAAoA5DBA5CRAAAuAAA0AAB8A5UHA5HfAACGA5PBA5ODA5LRAAB-A5NhAABYAAA0AAE4A5TRA5ShAAB6AAGAAAAqAAAoAADgA6SfA5hNA5gHA5bdAACoA5dnAAFQA5fZAACyAADEAAAoA57FA5mZA5lHAACyAAAoA56dA5xhA5qBAAA6A5sRAAB6A5wDA5vHAAE2AAAoAAAOA55HA50DAAE2A54BA53RAAAuAABIAABYAAAoAADgA6LBA6KDA6BZA6AHAACyAAAoA6JdA6IHA6FRAAE8A6HhAACmAABIAAAoAADgAAE4A6RRA6QhA6PnAAEuAAGKAAECAAAqAACCAABQBBoNA-TJA64jA6ZdAACqA6bnAADmA6lfA6eHAACGA6gZAACOA6kTA6jPAACCAAAoAABGA6vhA6oZAACOA6uPA6tTA6sHAAAIAAGwAABGAAEwA63PA62HA6zTAAAIA61ZAACOAABGAAGwAAEwA74fA7LTA7CPA69dAABiA6_ZAAByA7BnAABgAADEA7KHA7FZAACyA7HdAACoA7JnAAFQAADEAAAoA73nA7OZAAGQA7iFA7RHAAFQA7ZBA7UhAADCA7YPA7XRAAF0AABIAAAoA7bDAAAKA7hRA7gPA7fhAAA0AABYAAAoAAAOA72dA7lHAACoA71DA7uBA7tPA7qRAAGUA7shAAGSAABIAAAoA70RA7zPA7yhAAA0AAHMAAAoAAAuAAC6AABGAAGOA9aTA8xPA78HAAAIA8aDA8JZA8AFAAAKA8GhA8DBAAGkA8FRAAGqAAAuA8InAAGQAAGwA8ZdA8ShA8NBAAGSA8PFAAAKA8RRAAGyAAAuA8YRA8VBAAAOA8XFAAAKAABeAABAAAA-A8wFA8pRA8iZA8fhAAGqA8hBAAAMAABYA8odA8lBAAAMA8nhAAGyAABYAAA-A8vhA8uBA8tnAADCAAGwAAA4AABAAAGsA9HFA82ZA81nAAGQAAEwA9GdA8_hA86BAAA6A88DAAAKA8-RAAGyAAA2A9FRA9CBAAAMA9EDAAAKAABYAAA0AABEA9ZDA9UhA9NZA9MnAAGQAAEwA9TdA9QBAAGSA9SRAAGyAAAuAABEA9YBA9XRAAAOAAA0AABaAAGEA-SnA93DA9eZAAGQA92dA9rhA9iBAAGSA9qHA9lFAAAKA9pPA9oRAAHOAAAuAACCAACsA91HA9uFAAAKA90BA9zPA9yRAAAEAABIAACCAAHMAACsAABGA-RFA-EBA97ZAAGQA-DHA-CPA9_hAADCA-BRAAAGAABIAACCAACsA-QRA-HZAAGQA-PHA-OPA-NdA-MhAAHOAABYAABGAACCAACsAAAOAAC6AAGOA_vjA-WZAACOA_udA_DFA-sHA-bfAACoA-rTA-ePAAEYA-kBA-hRAAFqA-jhAAA6AAA0A-mDAAB4A-qRA-phAABIAAEaAADWAABQA_CTA-vDAAB4A-5BA-yRAAFqA-0hAAA6A-4fA-3PAACCAAAoAABAA_BPA-8fAACCA_ARA-_hAABIAACmAADWAAAoAABQA_XHA_WTA_HfAACoA_JPAAEYA_RBA_QDA_NRAAAOA_PhAABYAAA0AAFsA_VRA_UhAABIAABaAAAuAABQA_tDA_sTA_jBA_iPA_dfAACCA_fRAAAOA_hhAABYAABAAAAoA_nfA_mPAACCAAAoA_rhA_qRAABIAAAuAABeAABQAAFsAAEcBAzfBAyTBAbhBAGZA_1PAAByA_9DA_4BAAGkA_8nA_7HAAFQAAAoAAHUBAFFBAEHBABBAACUBADRAAGqAADWAAAoAAFsBAadBAJHAACoBAZPBASFBANBAAA6BAPDAAG6BARRAAA0AADWBAYDBAVBAAB8BAXRAAA0AAAuAAFsAAAoAAEcBAxRBAsFBAnPBAgZAAByBAmdBAjBAAEkBAlDAAG6AABYAAEcBArHBAqnAAFQAAHUAAAoBAwBBAvDAAAOAAFsAAHWAADKAABQBBnHBBmPBBlTBBQFBA5DAAEmBBHRBBAdBA9hAAHOBA_BAAAGAABYBBGZBBDBAAAGBBFhAAGqAABYAAEcBBPhBBOBBBLdAAA6BBNnAADCAAHUAADWAADKBBkDBBfhBBYZBBVBAAGkBBXRAAGqAAAuBBedBBbBAAHSBBdRAAHOAAAuAAEcBBjBBBiRAAAOAADKAAHWAAFsAABQAAC2AACGAAAsBGFXBC2TBCBdBBujAAC0BB4fBBxPAACQBB1JBB0HAAHeAAAoBB3ZAABGAACSBB6ZAABGBCAJBB_PBB-HAAAIAABOAAHgAACSBC1NBCEJAAAmBCojBCTFBCInAAGOBCOfBCLHAACuBCNPAACCAAAoBCSHBCRPAACaAAFwAAFUBCVnAAGOBCnDBCifBCdRBCaBAAAOBCchAABIAADCBChBBCghAABYAADAAAC-BCmPBClHAACaAAFUAAFwAAAABC0nBCvPBCsfAAEQBCuHAACaAACGBCzfBCyHAAFQAAAoAAC2AAHQAAACBEuPBDnNBDmJBDdfBC8dAACQBC-nAAEQBDAjAACiBDQRBDJFBDEBAAAuBDGDAAAKBDIhAAA0AABYBDPDBDMBAAEWBDOhAAA0AADCAAC4BDchBDXDBDUBAAGMBDWFAAAKAAC-BDbFBDaBAABaAAAOAAC4AABIBDfHAACaBDljBDidAACqBDknAADmAAFUAACsAABQBEtdBEsnBDrfAACQBEVFBECjBDvDAAB4BD5BBDyhAAA6BD4JBD1HAAGoBD3RAAAuAABAAABQBEBRBD8hAAB6BEAJBD_HAAGoAAD0AABQAAAOBEMhBEFBAAA6BEHRAAB6BELDBEKZAAA8AABuAAAOBEURBETHBESJBERZAAEsAABuAABQAACsAABIBEhRBEgZBEZhAAB6BEbjAADEBEfBBEeDAAAyAAE4AAECAABuBErBBEqZBEljAADEBEpHBEoJAAEsAABQAACsAABuAAAqAAAcAAACBGEHBGDJBFiNBFbfBE0dAACoBE2jAACGBFKRBFDDBE6nAAFQBE8BAAEWBFCZBE_FAAAKBFBhAACWAADCAABuBFJFBFGhAACWBFIBAAAuAABYAAGCBFMnAAFQBFaZBFVBBFUhBFRDAACmBFTFAACUAAC4AABIBFZDBFYFAAAKAAC-AAAOAABuBFhjBFedAACqBFgnAADmAAFwAACCBGCnBGBdBF6FBFrDBFojAAB4BFqfAAE2AACCBFxhBFuBAAA6BFwRAAB6AAAOBF1fBF0ZAAEyAABuBF5BBF4RAAAuAAA0AAB8BGAZBF9fAAEyBF_jAADEAACCAABuAAACAAAcAABQAAAoBG9nBG8dBG7NBGoJBGLjAACqBGffBGOHAACoBGePBGRTAABgBGbFBGYBBGVRAAEkBGXhAAA6AABIBGaZAABqAABuBGdZAABqAABuAAAoBGhZAABqBGnPBGmHBGlTAAAIAABuAABOAAHgBG6ZBGrjAADEBGzfBGuHAACoBGyPBGxTAAFaAABQAAAoBG5HBG4PBG3TAAFWAABQAAC2AACGAACSAAAsAAAUAAAwB1QVBfHLBMWbBH7XBHEnAAAwBHGdAAAUBHINAAAsBHcJBHLZAACSBHbjBHUfBHPHAACGBHRPAAC2BHTTAABQAAFWBHaHBHXPAAAoBHZTAABQAAFaAACoAADEBH6jBHnfBHmZBHhPAAHgBHjHAABOBHlTAABuAAAIAABqBH5HBHqPAAAoBH4TBHvFBHuZAABuAABqBHzBBHyZAABuAABqBH3RBH2hAABIAAA6AAEkAABgAACoAACqBLLTBJUPBH_HAAAoBIBJAABQBIjNBIEnAAAcBIGdAAACBIOFBIJZAABuBINfBIMjAACCAADEAAEyBIeDBIZhBIWfBITBAAB8BIVRAAA0AAAuBIYZAABuAAEyBIdBBIcRAAAOAAB6AAA6BIijBIhfAACCAAE2AAB4BIrfBImjAACCBIqdBIpnAAFwAADmAACqBJTdBJSjBI_RBI-nBIxZAABuBI3BBI0DAAAOBI2FAAC-AAAKBI5hAABIBI9DBI8FAAC4AACUAACmAAFQBJHDBJCFAAGCBJGhBJFBAABYAAAuAACWBJRnBJQBBJLZAABuBJPFBJOhAADCAACWAAAKAAEWAAFQAACGAACoBKcNBJXdAAACBJZnAAAcBKbfBJyFBJnRBJeBAAAqBJgZAABuBJmjBJjHAACsBJlJAABQAAEsAADEBJpZAABuBJxhBJwjBJtBAAECBJvDAAE4AAAyAADEAAB6BKGjBJ9hBJ2RAABIBJ4HAACsBJ6JAABQBJ8ZAABuAAEsBKFBBKERBKBDAAAOBKDZAABuAAA8AAB6AAA6BKaDBKRBBKKRAAAOBKQhBKNJAABQBKPHAAD0AAGoAAB6BKZhBKUJAABQBKYHBKXRAABAAAAuAAGoAAA6AAB4AACQBKeJAABQBKofBKnHBKijAACsBKmdBKlnAAFUAADmAACqAACaBLKdBLJnBLIjBK5RBKuhAABIBK0DBKxFAAC4BKzBAAAOAABaBK4BBK3FAAC-AAAKAAGMBLBFBK8DAAC4BLABBK_hAADCAAA0AAEWBLHBBLGDBLFhAABYAAA0AAAKAAAuAACiAAEQAACQBMBdBLONAAACBMAJBLdjBLSnAAHQBLYPBLVfAAC2BLXHAAAoAAFQBLcfBLbHAACGAACaAAEQBLzFBLynBLhDAAAABLnfBLkPAAFwBLmHAAFUAACaBLtRBLqBAAC-BLshAADAAABYBLxBBLwhAADCAABIAAAOAAGOBL_nBL6fBL3HAAFUBL5PAAFwAACaBL-HBL9PAAAoAACCAACuAAGOAAAmBMVjBMMfBMLZBMGJAACSBMIPAAHgBMKHAABOAAAIAABGBMUPBMRJBMQZAACSAABGBMTHAAAoAAHeAACQAAC0BTsXBMZNAAAsBPvJBOUjBNRfBMeHAACGBMgPAAC2BMiTAABQBM4FBMlDAAFsBMrhBMoBAAHWBMqRAADKAAAOBMzZBMudAAEcBMyBBMxRAAAuAAHOAAHSBM3BBM2RAAAuAAGqAAGkBNQDBNDRBM8hAADKBM-BAADWBNCdBNBnAAHUAADCAAA6BNLdBNGZAAEcBNKBBNJhAABYAAGqAAAGBNPhBNOBAABYAAAGAAHOAAEmBNTTAABQBNrhBNWRAADKBNcFBNZBAAHWBNbDAAFsAAAOBNiPBNfHAAAoBNhnAAHUAAFQBNqZBNldAAEcBNpBBNoDAABYAAG6AAEkAAByBOBZBNudAAEcBOAHBNxPAAAoBN5FBN0DAAFsBN4BBN3RAAAuAAA0AAB8BN_BBN-DBN9RAADWAAA0AAG6AAA6AACoBOTPBOMDBOFFAAFsBOHHAAAoBOLBBOKRAADWAAGqAACUBOSBBOPnAAHUBORHAAAoAAFQAAGkAAByBPuZBOXdAAEcBPDFBOwHBObDAAFsBOdTAABQBOnBBOkfBOhhAABeBOjRAAAuAABIBOmPAAAoAACCBOpPAAAoBOvfBOuRBOthAABAAABYAAAOAACCBOyTAABQBPCfBPBPBO6BBO3RAAAuBO5hAABaAABIBO8DAAFsBPARBO_hAAA0AABYAAAOAAEYAACoBPbHBPGTAABQBPaDBPRBBPKPAAAoBPQfBPNRAADWBPPhAACmAABIAACCBPZRBPYhBPVfAABABPXPAAAoAACCAAA6AAFqAAB4BPtfBPeTAABQBPsPBPnBBPmDBPjRAADWBPlhAAEaAABIAAB4BPrRBPqhAAA0AAA6AAFqAAEYAACoAACOBTLjBSMfBQrTBP0nAAGOBQQDBP3FAAC6BQFBBP6RAAAOBQEZBP9HAACsBP_PAACCBQBdAABGBQDhAABYAAHOAAGQBQPZBQIHAACsBQKPAACCBQOhBQNRAABIAAAGAADCAAGQBQqZBQTdAABGBQfhBQWHAACsBQeFBQZBAAHMBQbPAACCBQdRAABIAAAEAAAKBQpBBQiHAACsBQoFBQlPAACCBQnRAAAuAAHOAAAKAAGSAAGQBRVPBRAFBQvDAAGEBQ1hBQyBAABaBQ0RAAA0AAAOBQ9ZBQ4dAABEBQ8BBQ7RAAAuAAGyAAGSBQ_nAAEwAAGQBRSZBRDdAABEBRLhBRGRAAA0BRKBBRJDAABYAAAKAAAMBRRBBRQDBRPRAAA2AAGyAAAKAAA6BRUnAAEwAAGQBSLHBRuDBRZFAAGsBRhRBRchAABABReBAAA4BRgnAAGwAADCBRpZBRkdAAA-BRoBBRnhAABYAAGyAAAMBRthBRsBAABYAAAMAAGqBSAZBRxdAAA-BR5hBR0RAABABR4BBR3FAABeAAAKAAAOBR_BBR-FBR9RAAAuAAGyAAAKAAGSBSKFBSFhBSEnAAGwAAGQBSJBBSIRAAAuAAGqAAGkAAAKAAAIBS6TBSPnAAGOBS5ZBSmFBSTdAABGBSlHBSWDAAC6BSeBBSZRAAAuBSbPAAAoBSdhAAHMAAA0BSgPAAAoBSkRBSjhAABIAAGSAAGUAACoBS4HBSxBBSwDBSrRAAAOBStPAAAoBSvhAABYAAA0AAAKBS3hBS0PAAAoBS2RAABIAAF0AADCAAFQAAGQBTEPBS9HAAAoBTDZBTCdBTBnAADEAAFQAACoAACyBTKdBTJZBTInAADEAABgAAByAABiBTrdBTqnBThfBTYhBTRPAAEwBTTHAAGwBTXTBTWZAABGAACOAAAIBTgZBTbPAAEwBTdTAABGBTfHAAGwAAAIAACOBTpHBToZBTlTAABGBTnPAAAoAACCAACOAACGAADmAACqBYWTBVvPBTwJAABQBUujBTzfAACCBUlNBUMFBT9BBT4RAAAqBT6hAAECBT8nAAGKAAEuBT_DAAE4BUJZBUCdAADgBUEHAAAoBUIRBUHhAABIAACmAAE8BULHAAAoAACyBUiZBUPdAADgBUZhBUSHAAAoBUYDBUVBAABYBUXRAABIAAAuAAE2BUhBBUgRBUdDAAAOBUfHAAAoAAE2AAB6AAA6BUkHAAAoAACyBUnHAAAoBUtdBUsnBUrZAADEAACyAAFQAACoBVWNBVVZBUydAADgBVEFBU1HAAAoBVDfBU8BBU5RAAAqBU7hAAGAAAB6BU-DAAE4BVCRBVBhAAA0AABYAAB-AACGBVUDBVPhBVMfBVJBAAB8BVLRAAA0AAAuBVOHAAAoAACGBVTBBVSRAAAOAAB6AAA6AAB4AACOBVudBVtnBVsZBVfRBVcfAAFaBVeHAAAoAACGBVrhBVmDBVjBAAE0BVlFAAA8AAAuBVqBBVpFAADCAAAKAAEWAADiAACOAADmAACqBXrfBVyJAABQBW8NBWZjBV2HAACsBWWZBV5dAADgBWHFBWABBV9RAAAqBV_hAAECAAB6BWCDAAE4BWGRBWFhAABIAAE6AAAEBWPhBWODBWLBAABYBWNRAABIAAAuAAEABWVBBWURBWTDAAAOAAEAAAB6AAA6BWYnAAGKAAD4BW7ZBWcdAADgBW6HBWtFBWmhBWhBAACUBWjDAAE4BWlRAABAAAB-BWsRBWpBAAAqBWrDAAE4AABYAAB6BW5DBW0hBWxBAAD0BWzRAABAAAAuBW4BBW3RAAAOAAB6AAA6AAB4AAGoAACOBXAjBW_HAACsAACaBXqdBXXRBXWZBXNDBXGBAAAOBXIFAAA8BXMhBXLHAABAAACaAABCBXVFBXQBAADkBXUhBXTHAABAAACaAABYAAAKAACOBXphBXonBXhBBXeDBXdZAAE0AACOBXgFAADCAAAKBXnDBXmFBXlZAAA8AACOAAAuAAEWAADmAADiAACqBXtJAABQBYPjBYOnBYNdBXyZAADEBYADBX1FAAC4BX7RBX4BAAAOBX6hAABIAABaBX_hBX-BAABYAAAuAAA0BYIBBYHFBYERAAHGBYGhAADCAAA0AAGYBYMRBYLhAABIAAGkAAGeAACQAAEQBYVdBYUNBYTZAADgAACOAACiAACQBdijBa_PBZ-RBYxfBYcJAAC2BYwNBYnFBYgBAAAqBYiDAAHiBYkhAAA0BYmnAAF8AAFgBYphAAA0BYrnAAF8BYvBBYuDAAA2AAC6AADCAAAmBYzHAAAoBZpZBZWdBZJNBZADBY5BAADYBY7FAAA8BY9hAADMBY_JAABqAAFiBZIFBZDBAAAqBZFhAADMBZHJAABqAACmAAC6BZNDBZMnAADEAAFQBZVJBZQhAADKBZUBBZTFAADUAAC6AAFmAAAmBZoJBZnNBZgDBZbBAADWBZdFAAAKBZfhAADKAAA6BZihAADKBZmBBZlFAAAqAAC6AAG0AACoAAHeBZ9JBZ0DBZzNBZuBAADWBZwFAAAKBZyhAADKAAGuAAIABZ2hAADKBZ8BBZ7FBZ6NAAAqAAIAAAC6AAGkAACyBa4hBabBBaCDAABYBaaFBaJfBaGNAAGABaIJAAC2AAAmBaTZBaMdAADQBaOHAAAoBaSNBaRJAABCAAHeAACoBaVHAAAoBaZNBaYJAABCAACyAAIAAAC6Ba3DBa2FBarNBagfAAHiBaoZBajdAAA8BalHAAAoBanJAAAKAAHeBaqnAAC4AAG-Ba1JBaufAAC2BawHAAAoBa0ZBazdAAA8AACoAAIAAAAmAAAuAAAOBa-ZBa9dBa8nAADEAAEuAAB6AAGqBdbfBcQHBbdhBbEJAACGBbcNBbNFBbIBAACUBbKDAAEMBbMRAABAAAAOBbVZBbQRAABABbUBBbTDAABYAAC6AAAuBbbDBbYBAABYBbaRAABAAAAuAAC6AAAmBb7ZBbmdBbhnAADEBbjNAACYBblJAACGAAAmBb6RBbxDBbqBAAA4BbwFBbtJAACGBbvNAAEMAAAmAAA6Bb5BBb4FBb1NAAAqBb3JAACGAAAmAAC6AAG0AAB6BcHDBcGRBb_JAACGBcFNBcCFAAEMBcEBAAA4AAGuAAAmAAGqBcPBBcOnBcLNAAFQBcNJAACGAAAmAAG-AAGkBdaJBczZBcyNBcVdAABqBclhBceFBcZBAABCBcbDAAAKBcdRAADKAAAOBckDBchBAABYBcjRAADKAAAuAAC6BctBBcsRBcpDAADWBcrFAAAqAAC6AAB6BcxDBcwFAAAKAAA6AAG0AACaBdHDBc-RBc3BAADWBc7FBc6NAAAKAACaBc9hAADKAAGuBdGhBdBBAABYBdFFBdENAAAKAACaAAAuAAGqBdZFBdQhBdPNBdMBAABCBdORAADKAAAOAACaBdYdBdXBBdWRBdVNAAAqAACaAAGqAAGkAABGAAC6AAAIBdhZBdgdBdfnAADEAAEQAACQAAByBfGdBfFnBe6fBeThBd4PBdvBBdqFAADCBduDBdtZAAE0AACOAAC6BdxRAAA0BdzNAAF8Bd3JBd2ZAAFuAACOAAAmBeAHBd_ZBd8JAAEyBd-NAAFQAAAmAACOBeSJBeJFBeIZBeFBAADCBeHNAABqAACaAACOBeRDBeQZBeNBAAE0BePNAABqAACaAACOAAC6AAAIBe5RBesBBehNBegZBeZJAABqBebPAAF8BedDAADYBefFAAAqAAC6AACOBerJBeqZBelPAAFuBenDAADWBepFAADUAAC6AACOAAAmBe4FBe3ZBeyJBexDAAA8AABYBe2NBe1DAAA8AABYAAAmAACOAAHMAABIBfEPBe9HAAAoBfDNBfCZBfBJAABqAACGAACOAACuAACCAAGOAAC0BsLdBl8bBfLXAAAUBjXNBgIPBfPHAAASBgHfBfYTBfTZAABuBfVJAAAQBfXjAACCAACKBgEjBftRBfcZAAHgBfiBBffFAAC-BfhDAAA2AAC6BfkhAAA0BfqDBfnFAAHkBfpnAAFwAADCBfsnAAFwAAFgBf5DBfwFAAHkBfyZAAHgBf4BBf1hAABYBf3nAAFwAAEuAAAuBgDBBf8ZAAHgBgCFBf_hAAF4BgBnAAFwAAEuAAC6AAAOBgGnAAFwAAGOAACeBiEfBg5HBgUJBgNZAABqBgPTAAAQBgRjAACGBgTnAAFQAAGOBg4jBgXZAACYBgpRBgahAAFABgiDBgdBAAHsBgfFAAEMBghnAAFQAADCBgoBBglFAAC-BgnTAAD8AAC6AAEKBgrTAAD8Bg3hBgyFBgvBAACUBgxDAAEMAAAOBg2BBg1DAABYAAC6AAAuAAH6AACKBhdJBg8TAAAQBhcnBg_ZAABqBhNRBhChAADABhIBBhFDAADaBhHFAAC-AAC6BhMDBhLFAAAKAAEIAAG8BhbhBhUFBhRBAADCBhTDAAAKAAAOBhaBBhZDBhYjAABYAAGmAAC6AAAuAAD2AAEEBiDTBhyRBhpFBhiBAAC-BhkDAAGCBhohBhnjAABIAACKAAEKBhthBhsjAABIAACKBhxBBhwDAAAOAAEAAAEIBiChBh7FBh2DAAGCBh6BBh5nAADCAAEEAAAEBiBBBiADBh_jAABYAACKAAEAAAAuAAD2AAAIBjWnBi1JBiIZAABqBigFBiVRBiMBAAC-BiOTAAAQBiUjBiRDAAAKBiThAADAAAB8AACCBiXTAAAQBifhBiejBibBAABCBidDAAAKAAAOAACCAAA0BishBijRAADABilTAAAQBirDBiqjBipBAABYAAAuAACCAAC6Bi0BBizRBiwDAADaBiyTAAAQAAC6AAA0AABaBjVTBjGDBi5FAAGCBi_RBi8hAADABi-BAAAOAABaBjFhBjEjBjDBAABYAAAuAACKAAA0BjOhBjJRAADABjNBBjMFAADCAAH2AAEUBjUBBjTFBjSRAAC-AAA0AAH2AAEKAACgAAEQBl7nBkaFBjvDBjcZAAA8BjmfBjfPAAFwBjlHBjiJAAFCBjkjAAC4AACKAACaBjojAAC4BjuPBjtJBjsHAAFEAACeAACKAADyBkFhBjyRAADABj0BAADCBkEJBj9fBj4PAAFwBj8HBj7TAAF6AAAOAACaBkDHBkCPBkBTAAAIAAAOAADyAACeAAEWBkZRBkIBAAC-BkYTBkRfBkMPAAFwBkQJBkPHAAF6AACaAAEKBkXJBkWHBkVPAAAIAADyAACeAAEKAAHyAADoBlKhBkxPBkeRAADABkgfAAFwBkqDBkpBBkoHBklJAAFGBknjAABYAACKAACeAAAuBkwJBkvHBkuTAAAIAAC6AACeAAAKBlBDBk0RAADABlAHBk7JBk6fBk5BAACmAAAuAADyBk_jBk-BAABYAAAuAACKAACaBlJJBlIHBlHfBlGTAAF6AAC6AADyAACaAAAKBl6BBl5RBliDBlXfBlQPAAFwBlWHBlTJAAFSBlVTAAAOAAAmAACaBlZjAAC8BlbTAAAOBlhPBlgHBlfJAAAEAAAmAACeAACCBlwPBlvTBlmfAAFwBlujBlpZAABuBltHBlsJAAAIAAAKAACeAADeAAC6Bl4JBl3HBl2fBl1TAAF6AAC6AADyAACaAAAKAADoAAEeAAAeBoEZBnhnBmAjAADEBngJBmrHBmEfAAEyBmkPBmHXAAEsBmJTAAAIBmXFBmMDAAA8BmSBBmPRAAFOBmRhAADCAABIBmWhBmVRAAE-AAAOAABYBmjDBmehBmbBAAE0BmdRAAE-AAAuBmiBBmhRAAAEAABIAAHMAAC6BmqTBmnXAABGBmpNAABqAADyAACCBm1TBmuXAABGBmwNAABqBm0fBmzPAAFaAACaAACeBnfPBnefBnLhBnCDBm7BAAE0Bm9FAAA8Bm_RAAA0BnBXAAEwAAAuBnERAAA0BnKBBnHFAADCBnJNAABqAADeAAAOBnVDBnURBnPBAAFyBnRFAAA8BnTNAABqAAEeAABIBndBBncRBnZFAAF0BnbNAABqAADeAABIAABYAACeAAGmAACKBoDNBnkJAABqBoCjBn1fBnuXBnpPAABEBnrHAACYBntTAABGAAAIBnwHAACYBn0PBnzTAACCAAIKAABkBn9PBn8HBn5TAAFWBn7XAACaAAIKAACeBoBXBoATAABGAACgAAEQAACKAAAcBrknBrjjBpufBo5hBoiPBoLXAAEwBohJBoOHAACGBoYFBoRBAADCBoTTAACCBoVDAAC4BoXRAAA0AAAOBoaTAACCBogDBodBAABYBofRAAA0AAAuAAC6AACSBomHBolJAACGAACSBo4TBopXAAGOBoxFBosBAADCBouDAAC4BowRAABIAAGaBo3DBo0BAABYBo2RAABIAAAuAAD-AACkBpXTBo8PAACCBpIHBo_NAAFQBpFDBpCFAAC4BpEJAACGAACSBpHJAACGAACSBpKXAAGOBpWRBpRFBpOBAAHGBpQDAAC4AAGkBpVDBpUBAAAOAAEIAAD-AAD2BptJBpaHAACGBpsPBpdXAAEwBplFBpgDAAC4BpkBBpjRAAF0AAGqAAGkBprBBpqDBppRAAA2AAGqAAC6AAGuAACkAACSBqiTBpxXAAGOBqhHBqIFBp9BBp2RAAHGBp4hAADCBp8PBp7JAAAIAACSAAA0Bp_DAAC4BqHJBqCPAAAIBqGRBqFhAABIAAGkAAGeAACSBqcDBqTRBqMBAAAOBqOhAABIBqSPBqRJAAAIAACSAABaBqbBBqWhAABYBqaPBqZJAAAIAACSAAA0AAAuBqgPBqfJAAAIAACSAAGYAACeBriPBrhJBrGhBqvFBqoBAADCBqqDAAC4BquRBqtHAAGIAACeAAAOBqzRBqyHAAGIAACeBq9BBq2DAABYBq8HBq7NBq6XAACaAAC6AAHuAACeBrFDBrEHBrDNBrCXAACaAAAuAAHwAACeAAAOBrUDBrJFAAC4BrTRBrSHBrNBAAAEBrRNBrQXAACaAAGuAAEeAACeAAGqBrgBBrfHBreRBrZFAAIEBrdNBrcXAACaAAC6AAHuAAGqAACeAAGkAACSAAByAACOBsKJBsJNBr6HBrxXBrwjBrrfAACGBrtPAACaBrvTAAAmAAByAACOBr5TBr0PAAAIBr4fBr3jAACGAACOAAEQAAG-BsEPBsDfBsCjBr_XAACiBsBTAACCAAG-AACOAACeBsIXBsHTAAAmAACkAABkAAAcAACSB1PNBxAJBupXBsQTAAAmBs4PBsTHAACaBs3fBsWjAACiBsYnAAEwBsqFBshhBscBAABaBseDAAAKBsgRAAA0AAAOBspZBskDAAAKBsoBBsnRAAAuAABIAABYAADEBs2DBsxBBsuRAAEWBswhAAGMAABIBs1hBs0RAAA0AAFqAAA6AAB4AACeBtkFBtPjBs8DAAAKBtChBs_RAADiBtBBAABCAAAOBtKfBtFHAACGBtJBBtIRAAAuAAD2AAG8BtOBBtNRAAAuAAA0AAB8BtjfBtiHBtTnAAFQBtbRBtWBAAAuBtYDAAAKBtahAACWAABYBthhBteDAAAKBtgBAACUAAAOAABIAAGmAACCBuKjBtxRBtohAADiBtsDBtrBAAEWAAA6BtwHBtvfAACGAAG6AAG4BuDfBt0HAACGBt6BBt5DBt4hAABYAAD2AAG4BuCDBuBhBuAbBt_nAAAwAAAgAAEgAAA6AAAOBuJBBuIDBuHhAABYAAA0AAG6AAEkBuoDBufRBuUnBuPbAAAwBuTHBuSfAAFQAACCAAGmBueZBuXBAAEWBudHBuchBubfAACWAACCAAA6AAGmAADEBunBBumHBulfBukhAACmAABIAACCAAGmAAFqAAB4BwXPBvYTButHAAAIBvXfBvERBuxjAACCBuznAABgBu9FBu2BAAAMBu8ZBu5DAAAKBu7hAAA0AABYAADEBvDDBvABAAAOBvChAAA0AAA6AAB4BvWhBvNBBvIFAACABvKDAAB8BvMjAACCAAB4BvPjAACCBvVDBvSnAABgBvUFAAAKAAAuAAB-AAB6AACeBwWjBwBhBvmFBvdBAABCBvfDAAAKBvlRBviHAAGIBvkfAAA0AACeAAAOBwAZBvvbBvqRAABUBvsfAAHgBvuHAACwAACeBv3HBvyRAAGIBv2BBv1DAABYAAC6AAAuBv_fBv-DBv7BAABYBv9RAAA0AAAuAAC6AACeAABGBwVRBwMFBwFDAAAKBwLBBwIHAAAGBwKfAAHCAACeAAG0BwUBBwTDBwQHAAAEBwSfAAA2AACeAAC6AAA6AAB6AAC0Bw_fBw-HBwbjAACGBw9TBwenAAFQBwwFBwpRBwiBAAAMBwoZBwlDAAAKBwnhAAFkAABYAADEBwvhBwsBAACUBwuDAAAKAAB-AAB6Bw8DBw3hBw0BAACmBw2RAAFkAAAuBw7BBw6RAAAOAAB6AAA6AAB4AAC0AACEAACQBzyXBzxjByeFBxzTBxGnAAGOBxefBxJDAAC6BxThBxMBAAHMBxOPAACCBxQRAABIBxSHAACuAAAEBxdZBxWPAACCBxcBBxZHAACuBxbRAAAuAAD2AAEKAAEiBxyZBxhDAAC6BxxHBxqBBxlhAAHMBxnPAACaBxpRAAAuAAA0BxwhBxtRAABIBxvPAACaAAEUAAEKAACeAAEiByZfByIPBx3nAAEwBx_hBx6BAABaBx8DAAGEBx-RAAA0AAAOByHZByCDAAGEByGBByFRAAAuAAH6AAEKAAEiByYHByRhByMRAACWByOBAACUByQDAAEMAAAOByTDAAEMByXBByWRAAAuAAH6AAEKAAAIBydPBycHAACaAACeAACgBzwDBzLTByinAAGOBy4fByvBBymRAAAOByoPAACCByqHAACuByuZBythAABYAAD2AAEiBy3hByyPAACCBy0RAABIBy2HAACuAAAgAAA6BzKHBzDBBzCZBy9RAAAOBy_PAACaBzBhAABYAAA0AAEiBzJhBzGRAABIBzIPAACaAAEkAAA6AACeBzrRBzcfBzVPBzQnAAEwBzSBAAA2BzUhAAA0AAA6BzbHBzYhAACWBzaBAAH0AAA6AAAIBzmbBzfnAAAwBzlZBziBAAGcBzkhAABUAAA6AAEiBzqHBzpPAACaAACgAACeBzvBBzuhAABYAAH6AAH-AAH8AACKB1OTB0lPB0kjBz3fAACCB0PDB0OZB0FRBz8bAABuBz-BAAAOB0EHB0BFAAEmB0DhAABIAAA6AACeB0NhB0KFB0JHAAEmAACeB0MBAABYAAAuAAB6AAEiB0jFB0iZB0bhB0URAABIB0YBB0XHAAEqAACeB0abAABuAAEOB0hRB0gBB0fHAAAGAACeAAEKAAB6AAEiAAH8AACKB1NHB1MfB1LjB0-FB0zRB0sBAAEGB0yZB0vDAAEMB0xhAABIAAEKAAEiB09hB02BAACUB04DAAEMB08ZB07bAABuAAEOAAAyAAB6B1KDB1FRB1CBAAAOB1EhAABIAAA6B1JhB1IBAABYAAAuAAB6AAH8AACKAACQAACEAAH4AAAWCHoXCAdTB5kPB3BjB1WfAACCB2eHB1ZJAAAIB1bnAAGOB1dNAACaB2dLB2AFB1xZB1iDAAC6B1kdAABGB1shB1nBAAHMB1pRAABIB1rbAACkAADaB1wRB1vBAAAuAAGSAADGB17hB10DAAC6B12BAAHMB16bB15dAAB0AABqAAGQB1_bB1-dAAB0AABqAAGQB2QZB2JRB2IDB2FBAAAOB2HhAABIAADCAAAKB2PhB2OBB2NDAABYAAAKAAAiAADGB2cDB2XBB2URAAAOB2WhAABYAADGB2bRB2ahAABIAADCAAAiAAAKAAAeB2gnAAGOB3ANB2jJAAAmB2zDB2mFAAC6B2uhB2pBAABYB2tLB2sRAABIAAAiAACeB2yRB2xBAAAOAADCAADGB2_FB26BB23RAAAuB25hAAHMAADGB2-RB29hAABIAACmAAHYAAFCAAFQB4RJB3ENAAAmB3knB3NbB3ILAAIKB3KHAAAIB3MfAAEwAACeB3RdB3QZAABGAACOB3XFB3UfAAEwB3WHAAAIAACoB3jDB3ehB3bfAAEwB3dHAAAIAACoB3iBB3hRAAAOAADGAAA6AAB4B4QLB3nHAAAIB3tdB3qbAADcB3sZAABGAACOB4BFB4AfB35RB3yBAAAuB34ZB31DAAC6B33hAAA0AABYAADEB3_hB38BAABaB3-DAAC6AADIAADGAACoB4PDB4OfB4JhB4GBAAB8B4IRAAA0AAAiB4NBB4MRAAAOAADGAAA6AACoAAB4AAAeB5jLB4knB4ZbB4WHAABkB4YfAAEwAACGB4jZB4cdAABGB4iNB4ffAAEwB4hHAACaAACGAACqAACOB5iNB4_FB4oHAACaB46ZB4rDAAC6B4zBB4uRAAAuB4yhB4xfAABaAACGAADGB45RB44fB43hAAA0AABYAACGAADIB4-bB49dAAACAADEAACOB5hDB5SZB5DHAACaB5LBB5GRAAAOB5KhB5JfAAB8AACGAADGB5RhB5QRB5PfAAA0AACGAAAiAADCB5chB5VHAACaB5bfB5YBAAB8B5aRAAA0AAAiAACGB5gBB5fRAAAOAADGAADCAAC4AADmAACKB9cRB7HNB5oJAAAmB6KjB5rnAAGOB6JfB5uHAACuB52DB5xFAAC6B5zBAAAOB51hAABIAADCB58FB55BAAAuB57hAABIAAHcB6IdB5_hAABIB6HBB6CZAABGB6GbB6FLAAACAAAoAABKAADCAAHaAABwB7GLB6pbB6OnAAAcB6cFB6RBAAAuB6TDAAC6B6bHB6WdAAACB6ahB6ZfAACWAABwAABYAAFoB6edAAACB6oDB6hBAAAOB6nhB6mHB6lfAACWAABwAAFoAAA6AAB4B7FZB64DB6tBAAAOB63fB6wFAAC6B60hB6zHAACWAAFoB62dAABGAAA6AABwB7EHB7DfB68hAACWB7CBB6_FAAAuB7BdAABGAAB4AABYAABwAAFoAACOAACKB8NnB7udB7LZAABGB7NjAAGOB7lJB7kbB7RLAADcB7bFB7UBAAAuB7aHB7XDAAC6B7ZhAAEuAABYAAAoB7jfB7ehAAEuB7iBB7hDAAAOAADeAAEeAABwAACOB7tLB7sHB7rbB7qfAAFUAABwAACOAAFoAACKB7wjAAGOB8MJB8LHB8AFB73bB72LAAIKAAAWB75BAAAuB7_fB78DAAC6B7-hAAEuAABYAABwB8KLB8DbAAIKB8JDB8GhAAEuB8IBAAAOAAA6AAB4AAAWAAGgAACqB9bLB9aHB81jB80fB8TJAACGB8lFB8WBAAAuB8eZB8ZDAAC6B8bdAABGB8dhAABIAAGSB8gDAAC6B8kdB8jbAAHIAAGQAABqB8tZB8sDB8pBAAAOB8rhAABIAADCAAAKB8zDB8wBAAAOB8yhAABIAADCAAAKAABwB9ZJB9IFB85BAAAuB9DZB88DAAC6B8-bAACSB9CfB9BhAAFkAABYAABwB9HbB9GdAADcAADEAACOB9YDB9LBAAAOB9TZB9ObAACSB9SfB9RhAAFkAADCAABwB9XbB9WdAADcAADEAACOAAC4AADmAAHKAAAeCAcfB_xHB-GjB9hnAAGOB9jNAACuB-FLB-EhB9nJAACGB95FB9yZB9rdAABGB9tBAAHMB9vDAAC6B9xbAABOAADaB90BAAHMB94bB93dAAHIAABqAAGQB9_ZB9-BB99DAABYAAAKAAAiB-DbB-CdAAHIAABqAAGQAADGAAAeB_GJB-3nB-KNAAAmB-gbB-NLAAFUB-VFB-QDAAC6B-UBB-ThAADCAADGAADIB-fdB-YZAABGB-eBB-dDB-chAACmAADGAADeAAAqAAAWB-sDB-jFAAC6B-rhB-mBAACmB-qdB-pZAABGAACOAAC-AADGB-2ZB-vdAABGB-1BB-0FB-zhAADCAADGAAB4AADIAACOB-_FB-6DAAC6B--BB-9hAAFiAADGAADIB_FBB_EDB_DhAACmAADGAAC4AAAiB_wLB_dnB_KbAAFUB_chB_TBB_ONAAFQB_QDAAFgB_SFAADCAAAKB_bDB_aZB_XdAABGB_ZFAAC6AAC-AACOAADIAADGB_nDB_mNB_lhB_iFAAC6B_kBAAFmAAAiAADGAADmB_vBB_uNB_tFB_shAACUAADGAAC4AADmAADIAACKCANNB_0JAAAmCAMjCALhCAEBB_5FAAHMB_7DAABYCADdB_-ZAABGCACbCABLAAACAAAoAACwAAHaCAKDCAHFAAC6CAJnAAGOAAAiAAAEAADGAAFoCAbdCAanCARjAAGOCAZJCAYLCAVbAADcCAXZAABGAACOAAAoAAFoAAHKAAGgAABwCE3JCE2jCDPPCBIFCArDCAkfAAGECAmHAAEACAoNAAAKCAqnAAC4AAFQCBDhCA2BCAvHAAFYCAxfAABaCAzNAABCCA1nAADCAAFQCBCRCA5HAAGICA7fAAA0CA9NAADiCBBLCBAnAAEuAAFQAACeAAAOCBHRCBGBAAAuAAGGAADGCCGNCBLfAACiCBnRCBOhAADiCBcDCBRBAAEWCBbdCBUZAABqCBabCBXLAAACCBZHAACaAACeAABuAAA6CBmdCBfZAABqCBlbCBiLAAACCBkHAACaAACeAABuAAICCB7bCBunCBrLAAAcCBtHAACaAACeCB6BCB1dCByHAACaCB0LAAACAACeCB5DCB4hAABYAADGAAICAAAiCCFZCB-dAABqCCEDCCDhCCCBAABYAAC-AADGAAGCAABuCC0LCCfnCCKbAAHQCCOdCCNZAADEAABuCCeDCCZRCCSfAAEwCCUhAAEuCCYBCCXHAAAEAACoAAA6CCdhCCcBAABYAAC-AADGAAGCCCzDCCqBCCnRCCkHAAAECCmfAAA2AAFQCCphAABYAADGCCyhCCxRCCuHAAGICCwfAAA0AAFQAAAiAADCAAIGCDOdCDNnCC4ZAADECDERCC7hAAEuCDDDCC-fAAEwCDCBCDBHAAAEAACeAAEeAAE4CDMBCDHfAAEwCDLhCDKDAABYAAE4AADGAAAqAAAeAAAWCE1fCDSHAACGCEiNCD3DCDWFAAAKCDmRCDZBAAEWCDbhAADiCDlLCDgbCDfnAAAcAADCCDkZCDjdAABqAAA6AABuAAAoCD2hCD1LCDubCDrnAAAcCDtBAABYAAAiCDwBAABYCD0ZCDzdAABqAAC-AABuAAAoAADGCEJhCD-FCD7BAABCCD9RAADiAAAOCEIdCEHnCECZAABqCEGbCEFLAAACAAAoAABuAAIGAAICCEhLCEWbCENnAAAcCEVBCEQdAAACCEUFCETRAAAuAADGAAICAAGGCEgZCEZdAABqCEfFCEeRCEdBAAAuAAGGAADGAAGCAABuAAAoCE0LCEzdCEynCEtDCEoFAAC4CEqZAADECEsbAAHQAABuCEvZAADECExbAAHQAABuAAHKAAGgAAAoAABwAACICHnLCHINCGdHCFqbCE9nAAAcCFRFCFAPAACaCFQfCFPjCFEDAAEMCFKhCFHBAACUCFJRAACWAAAOCFOBCFNRAAAuAADGAAGGAACIAABwCFTdAAACCFpDCFojCFfBCFYPAACaCFefCFbRAAH0CFdhAABYAADGAABwCFnRCFmhCFjfAACWCFlPAACaAABwAAA6AAAiAACIAAICCGERCGBfCFuhAACWCGAjCF3DCFyFAAEMCF0BAAH0CF2nAAFQAADCCF7FCF6BAAAuAAGGCF_dCF-ZAACYAABuAAGCAACICGDPAACaAABwCGchCGbjCGYfCGNFCGKBAACUCGMDAAEMAAAOCGTDCGQBAABYCGSnAAFQAAAiCGXdCGWZAACYAABuAAGCCGaPAACaAABwAACIAADGCHHfCHGPCG1RCGinAAEwCGsFCGrjCGmDAAGECGoBAAAuCGqhAAA0AAGGAACICG0DCGzjCGwBAAA2CGyhAAA0AADCAACIAAIGCHFjCG4nAAEwCHEhCG_FCG8DAAGECG-BAABaAAAOCHDDCHCBAABYAAAiAAIGAADGAACIAAAIAACcCHmdCHlnCHkjCHVPCHOfAAEwCHUHCHRbAABkCHTZAADEAABuAACcCHXZAADECHjHCHehCHdbCHcfAAFUAABwAABuCHibCHhfAAFUAABwAABuAAAIAACIAABsAAAYAABQCN6dCN5nCLejCHtZAADECJLLCIAbCHxNAAACCHzJAAHQCH_TCH6PCH3fAACCCH5HAAHEAADwCH-HCH9fAAFUAABwAACaAAAmCJKTCItfCIQFCIJBCIGRAAHGCIIhAADCAADGCILDAAC4CIPRCIOhAABIAAGkAAGcCISPAACCCIgHCIfDCIahCIXBAABYCIZRAABIAAAuCIeBCIdRAAAOAADGAAGWAABSCIsDCInRCIkBAAAOCImhAABIAAGWCIrBCIqhAABYAADGAAAuAABSCJJPCI8BCI1FCIyRAAHGCI0hAADCAADGCI7DCI4RAAAOCI6hAABYAADGAABSCJEDCI_FAAC4CJDRCJChAABIAAGWAAAuCJIRCJHhAABIAAGkAAGcAABwAABuCKVfCJ2FCJjJCJQHAACGCJiPCJTTAACCCJbhCJWBAADCCJYDAAC4CJaRAAA0AAAOCJhRCJeBAAF0CJgDAAC4AAGGAADGAAAoCJ1TCJuRCJnBAAHGCJpPAACCCJtHCJsNAAFQAAAsAAAoCJwDAAC4CJ0BCJzhAADCAADGAADWAABQCJ-TCJ5PAACCCJ9HCJ8NAAFQAAAsAAAoCKUDCKTJCKKhCKDHAACGCKJPCKGBAABYCKIRAAA0AAAuAAAoCKSBCKNHAACGCKRPCKQRAAA2AADGAAAoAAGWAABQAAC6CLdPCLcHCK7FCKsJCKjRCKcBAAIECKeTAAAICKgDAAC4CKihAAGIAAGGCKrhCKmBAADCCKoDAAC4CKqTAAAIAAAOAADGCK6TCKzBCKwRAAHGCKyhAADCAADGCK1DAAC4CK5RCK4hAABIAAEKAADWAABQCLLTCK-JAAAICLKDCLFBCLCRAAAOCLEhAABYAADGCLJRCLIhAABIAAGWAAAuAAFsCLbDCLUhCLTJCLQBAABYCLSRAAGIAAAuAABQCLaRCLZBCLYJAAAEAABQAAGWAADGAAC6AACeAABwCNCJCNBTCLyNCLjZAABqCLxbCLmLAAACCLsfCLpHAAFQCLrPAABgAAAoCLwHCLvPAAAIAABwAACeAACOCM8fCMZFCL6ZCL3HAAEyCL5PAAFaAACaCMMhCMDHCL-BAADCCMCbCMBLAAFUAAAsAACOCMLPCMGBAADCCMKbCMJLAAFeAAAsAACOAACaCMYRCMXLCMWbCMRHAAFUCMTBAADsCMVDAAAAAABYAACOAAAsAADGCMphCMoDCMhPCMeRAAA0CMgBAAB8AAAuCMnHCMkBAACmCMmRAAFkAAAuAACaAADqCM7LCM6BCMxZCMuPAAFaCMwHAAEyAACaCM5bCM4DCM1HAAFUCM3PAAFeAACaAADqAACOAAGWAAAsCNAPCM_HAAAIAADwAABwAACICN4LCN3NCNGbAAACCN2ZCN1TCNgPCNLfAAFaCNVDCNOFAAA8CNSBCNRHAAFWAACGCNUHAAFWAACGCNbBCNaFCNZHAAFWAACGAADqCNfRCNehAAFcAABYAADICNwDCNphCNkBAAE0CNoHCNnfAAFQAABwAAFoCNvRCNsBAAAOCNuFAAA8AAGWAADGCN0HCNzfAAFQAABwAAFoAACIAACOAADuAACKAAAkAAAa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1465
