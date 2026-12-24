module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1455

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1856, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [258], [68], [132], [257], [136], [514], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532534, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨278582, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨664, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨533765, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534022, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1192, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279813, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22784, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13568, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨533166, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12712, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨535088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨538880, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13104, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨110632, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨208944, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨557776, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589907, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163864, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨98947, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨14646, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨12339, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨557702, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨176171, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29446, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176936, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨13158, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98331, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨12389, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨14688, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨557086, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559640, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592387, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166096, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨537350, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨28677, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨536581, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨176560, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨590539, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656072, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592027, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657560, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2206, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨100563, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196693, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100485, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨29520, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99096, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨296472, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨327781, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393318, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨20485, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675843, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨405507, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨20936, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591200, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590280, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328104, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨100893, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨656739, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199173, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1331, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨20563, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23043, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨197016, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26792, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217168, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222544, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨344912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21328, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534696, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411907, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119504, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118856, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190763, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨280144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210432, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨165163, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨312016, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨99029, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨329301, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329219, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨123573, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295600, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13909, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨13827, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨853, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨125224, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99624, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨406272, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨307925, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨307843, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307277, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨307227, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344147, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394499, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨27184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14901, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330293, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327731, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨21856, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346627, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330757, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨219648, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164227, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨393896, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨25939, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209576, ⟨[(0,7), (3,7), (0,8), (2,8), (1,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨191016, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165416, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨311763, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536659, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311685, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨297184, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨298056, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨165040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25005, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188853, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410373, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100680, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨120960, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨189229, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394392, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1638, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨120032, ⟨[(3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591459, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99883, ⟨[(1,6), (2,6), (0,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨166022, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨99557, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨558304, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3126, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨166958, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188462, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217094, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307584, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨309534, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨311942, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨308046, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨311326, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨313627, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295654, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨2387, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨330339, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨344520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100638, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨298014, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨296526, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22115, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223536, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12971, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨26931, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279752, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26118, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189574, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25861, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨190024, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185571, ⟨[(1,6), (2,6), (3,7), (4,7), (0,8), (3,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189771, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184395, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164685, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨189648, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164309, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨21195, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨676608, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664232, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨677168, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨124232, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨124037, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165094, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨394446, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨13517, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨405589, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨218720, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217800, ⟨[(0,7), (4,7), (0,8), (2,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410312, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99150, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨344779, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197325, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨406221, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨198245, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨222725, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297142, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨121896, ⟨[(0,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190640, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨220208, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨598440, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨590598, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565936, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨598699, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,10), (4,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221237, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198918, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨577920, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨557445, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578328, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨21254, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25758, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166472, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328859, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨166219, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨25397, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨113736, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨295347, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨566808, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨599195, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨566555, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨395872, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨296219, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨279710, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283904, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨99507, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101421, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198813, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨122925, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199733, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨100939, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨278957, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279214, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279349, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558638, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BpINAg1LAJIlAAFdAAAGAAHnAAAIAEJXAB6FAALVAACYAA9hAAOBAACcAAQRAAFWAAqTAAdPAAUjAAIWAAWDAAAsAAYHAABgAAaJAAB2AAcfAAFEAABCAAfjAAIWAAhDAAAsAApfAAoZAAlHAADMAAnJAAB2AAAOAACkAAEwAA8DAAtjAACgAA1fAAwPAAFEAA0ZAAzbAACqAAICAAGwAA7PAA4HAABgAA6JAABSAABCAABKAAAQABVTABADAAAsABCjAAIWABUBABFRAAAuABPPABIJAAB2ABKHAABgABOZABNbAABmAAHmAACmABTZABSbAABmAAHmAACmAAB6ABzjABgfABZDAACgABbPAAFEABdHAADMABfJAADCAAASABsRABjJAADCABlBAAAuABnDAACgABrHABqPAABgAABEAABkABuJAADCAByHABxPAABgAAB-AACWAB5RAB4bAB3ZAABoAACmAAICAAA6AB8VAACYADEbAClZACARAABoACChAACqACQjACFTAAIWACLfACKBACJDAACoAAHqAABYACPDACOBAACoAABYAAHqACkDACbPACaTACVHAABgACXJAAB2ACZfAAFEAABCAAA6ACjfACeHAADMACiJAChBAABMAABYAADOAAB-AABQADDhACoRAAFWACwTACrjAAIWACvBACuDAAGGAABQAACiADCDAC7fAC6BAC1JAAEiAC3HAADMAC5PAAFEAAASAACiADBPADAjAC_BAAB6AACiAAGwAAH0AAH6AACmADoTADjBADUhADJRAAFWADPfADMjAAIWADODAAGGAABQADRjAAIWADTDAAGGAABQADWjAAIWADePADZJAAB2ADdDADcRAAAQAAHmAABQADiRADhDAAAQAABQAAHmADnRADmhAAFWAABYAAAUAEIDAEDBADwhADtRAAFWADvjAAB6AAICAECRAD7fAD6jAD1JAADCAD3HAADMAD5PAAEwAAASAAICAD9JAAGEAEBHAEAPAABgAAIOAAIQAAHmAEHRAEGhAAFWAABYAAAUAAAYAG3FAE4VAEbTAEOjAADoAEQJAAD0AEWPAETHAAAaAEVfAACeAABCAEafAEZHAADMAACIAABIAE3jAEeDAACgAEkhAEhRAADWAEjBAACcAAAQAE2BAE1ZAEuPAEpHAAAaAErJAADCAEtfAACeAABsAE0fAExHAADMAEzJAADCAAASAABIAACmAABuAABwAG2bAGJZAE8BAABmAFkjAFVTAFARAAEKAFMPAFDHAAEyAFFJAADCAFHDAACgAFJfAABKAFLhAACqAABkAFUfAFPHAADMAFRJAADCAFTDAACgAAAOAABIAFXJAADCAFfHAFafAADMAFcDAACgAFehAACqAABuAFhDAACgAFjhAACqAABuAGITAF9PAFuHAFpRAAAwAFrDAAAoAFthAACqAAB6AF2JAFxRAAA2AFzDAABSAF1hAACqAAB6AF8fAF5DAAGCAF7hAACqAAB6AABCAGHfAGAHAADMAGGJAGDDAABSAGFhAACqAAB6AACIAABIAABwAGjjAGihAGNJAADCAGZfAGQHAADMAGSDAACgAGYRAGVTAAA6AGXBAACcAADKAAAkAGhRAGcTAAA6AGeBAACcAGgDAACgAADKAAAkAACmAG1TAG0hAGzRAGoJAAFCAGuHAGrPAAC0AGtfAADMAABIAGyPAGxfAAB-AABCAACIAAAkAACmAABwAAAcAITTAHcVAG7jAADoAHDhAG-RAADWAHCBAHBDAAD6AABQAAAuAHbBAHaDAHHJAAD0AHRPAHQZAHLbAAECAHNHAAAaAHPfAACeAABCAACmAHTRAAAQAHZZAHYHAHXfAADMAABIAACIAAAkAABQAABYAISbAIHZAHyjAHhRAAEKAHxBAHkDAACoAHmJAADCAHsHAHpPAAEyAHrfAADMAABIAHwfAHvPAABKAACKAABqAAAuAH0hAACqAIGDAIFBAH-PAH5JAABMAH7HAAGUAH9fAAEOAABCAIAJAABMAIEHAIDfAADMAABIAACIAABYAABQAIRhAIQRAILjAAA6AIPDAIOBAAAQAACiAABQAAAkAACmAAAcAJHDAI8BAI7jAIYJAADCAIufAIjRAIcVAAEaAIibAIfZAACoAIhhAAB6AACmAAAcAItZAImbAACoAIsVAIpHAADMAIrPAACeAAASAAAcAAAkAIwhAAB6AI6ZAIzbAACoAI5VAI4HAI3PAAAaAABIAABsAAAcAACmAABwAJGZAJFhAJAbAACqAJEVAJDRAADWAAAuAAAcAABYAACiAAAsAVSVAMbbAJMnAAAEAJOdAAAWAJQXAACYAKwTAKHFAJqRAJVBAACuAJXZAAAmAJfPAJaDAAFcAJejAJdhAAA6AACmAACkAJpfAJohAJjHAAEIAJlJAAD0AJnjAAA6AACIAACmAABIAJ6PAJ5ZAJuBAABmAJwDAAFcAJ4jAJzHAAAaAJ1JAAD0AJ3fAABKAAGAAADgAAAkAKGfAKFZAJ-BAABmAKADAAFcAKEjAKDhAADsAADAAADgAAAkAABIAKTRAKKZAAAmAKShAKNjAAA6AKRDAKQBAAAQAACiAABQAACmAKvBAKiPAKZDAKYZAAECAAAkAKhjAKcHAAAaAKeJAAD0AKgfAABKAABqAABQAKufAKthAKoDAKnZAAECAAAkAKsjAKrZAADsAAAkAABQAADAAABIAAAuAMajALtRALOBALDPAK2HAAAaAK8JAK5DAAC8AK7FAACuAAAsAK-FAACuALCDALBfAAEwAABsAAAsALNfALKDALHHAADuALJJAAC8AAASALMFAACuAAAsAABIALehALXfALSHAAEIALUJAADEALWPAAB-AAASALdPALaJAADEALcHAAAaAABsAABIALsDALrFALkPALjZAAAmAACmALqfALnHAAG-ALpJAABSAAASAABIAABYAABuAMZhAMIfAL7BAL4FALzHAACSAL1JAACOAL3PAAFmAAASAL6DAAB6AAAsAMHZAL-HAAA4AMAJAAA8AMGDAMFFAMEPAAHCAAASAAAuAAAQAAAkAMYPAMXZAMQBAMNFAABmAMPDAAB6AAAsAMWDAMTJAAA8AMVHAAAaAABsAAAQAAAkAABIAADAAABwAR7TAMeJAAD0AOqjANthAMinAAG0ANEfAMlHAAE6AMvFAMoBAAHaAMqDAAFcAMsRAAA6AMuPAABKAAAOAM9ZAMydAAHKAM0PAABKAM2RAAA6AM4XAACYAM8BAM7DAAB6AACKAAAuANDBANARAAA6ANCXAACYAAA0AAB8ANWFANHXAACYANJRAAA6ANVZANMdAAHKANUPANPBAAHaANRDAAFcANTHAAAaAAGAAABIAAA0ANmZANZdAAHKANbXAACYANlPANeHAAAaANkDANhBAAB6ANjRAAA6AAAuAABqAABIANsBANpRAAA6ANrXAACYAAA0AAB8ANvnAAG0AONFANyXAACYAOMZAN1DAAFcAOBPAN4HAAAaAN-BAN7RAACuAN9dAACiAADAAOAfAABKAABkAOLfAOIBAOFRAACuAOHdAACiAADAAOKHAAE6AACGAABIAACqAOpBAOoZAORXAACYAOdfAOUHAAE6AOaDAOXRAAAQAOZdAAGQAADAAOcPAABKAACKAOnPAOgHAAAaAOmDAOjRAAAQAOldAAGQAADAAABqAABIAACqAABYAQEDAOtFAAFcAPLBAPChAO5fAOyHAAFiAO0nAAFgAO2PAABEAO4XAACYAACIAO7nAAFgAO9XAACYAPBPAPAHAAAaAABCAABIAPKZAPFdAAGQAPHXAACYAPJRAAAQAADAAACqAPvZAPOXAACYAPghAPfRAPYfAPTPAAB-APVHAAEIAPXnAACwAACIAPanAACwAPePAPdHAAAaAABCAABIAAAuAPmPAPlRAPkdAAEkAAEUAAAuAPufAPtHAPsRAPrdAAEkAAEUAAAuAAIiAACQAQDdAQCnAP7fAP0PAAFoAP6hAP3RAACwAP5XAACYAAAuAACqAQBhAP-RAACwAQAXAACYAAAuAACqAAB8AAB4ARCHAQrhAQIPAAAaAQcfAQLRAAEIAQVFAQOBAACSAQUZAQRdAADkAQTXAACYAADgAACoAQbdAQYZAADkAQanAABiAABQAAHOAQeXAACYAQqFAQjRAQinAACwAABIAQpZAQoBAQndAACiAAFKAAEwAAF2AAFkARBBAQuPAAAaAQwXAACYAQ4RAQzFAACuAQ3dAQ2ZAAEkAACqAAHOARAfAQ_ZAQ-FAQ9dAACiAADAAAHyAACqAAB-AAB6ARiBARZFARGRAACuARQhARPfARKPAAFmARMXAACYAROnAABYAACIAABCARYPARTXAACYARXZARWdAACiAADAAACqAADOARhfARcXAACYARgPARfnAAFoAABQAACKAABCAR6fAR5hAR4ZARxPARodAAFeARqnAAFoARwFARtRAAB-ARvXAACYAADgAABQAR3RAR0XAACYAR2nAACwAACIAAAOAACoAAB6AABCAR9XAACYAThRASShASBnAACwASRjASKfASFPAAB-ASHHAAEIASJJAADEAAASASMJAADEASQPASPHAAAaAABsAABIAABwASyBASpjASmDASdfASYPAAEwASaJAAC8AScHAADuAAASASfnAAC4ASlPASiHAAAaASkJAAC8AABsAABIASoFAACuAAAsASxdASsFAACuASwDASvZAAEkAACqAAAsAAEoATGdAS3nAS2ZAAEkAACqATFDATEFAS9PAS8ZAAEkAACqAS_JAABSATDHATCZAAEkAACqAAASAABYAABuATgFATfDATejATTfATMnAABQATOHAAG-ATQJAABSATSPAAHCAAASATdPATWnAABQATcZATZHAAAaATbJAABSAABsAACmAAFKAAEoAAEmAAEUAVJjAUiDAT7fATsFATnJAABSATpHAAG-ATrPAAHCAAASAT6BATvhAAB6AT5ZAT4dATzHAAGmAT1JAAC-AT3PAAGiAAASAADAAACqAAAuAUPhAUCnAT_BAAB6AUBFAABQAAAuAUOZAUFBAAB6AUNPAUMFAUJJAABSAULHAAAaAABsAAAuAABIAAA0AUhPAUgZAUXFAUUJAABSAUWHAAAaAACWAUfBAUedAUbJAAC-AUdHAAAaAACWAADAAAAuAACqAAB-AVIFAVHBAU8hAUxfAUonAABYAUwZAUrHAACSAUtJAACOAUvPAAFmAAASAAA0AUznAABYAU7ZAU2JAACOAU6PAU5HAAAaAABsAABIAAA0AVGZAVBfAVAdAACiAADAAVFPAVEdAACiAADAAAB-AACqAAAQAAAsAVRdAVQhAVPnAVOZAACmAAEKAABwAAA6AAEoAYcbAVVnAAAEAYbXAVYdAAAWAXIFAWFRAVcBAAAuAVmTAVfDAAAsAVhZAABoAVlhAVkjAAA6AACkAACmAWEjAV1hAVqJAAIMAVwHAVtfAAFSAVvPAABgAACeAV0PAVzfAAB-AACaAAASAWDDAV4JAABSAV-HAV7PAABgAV9ZAABoAACmAWCPAWBZAABoAACmAAASAAD6AADoAWrTAWcPAWJDAAAsAWbhAWSBAWNJAAB2AWPHAABgAWRZAABmAAIcAWajAWVHAABgAWXJAAB2AWZfAABKAAIYAAEaAADWAWqZAWfJAAB2AWpfAWkHAWjhAAA4AADWAWmBAABmAWoDAAAsAAAOAACeAAIcAXHjAXGhAWzJAWwBAACOAWyDAABSAAAQAXBfAW6BAW3HAACSAW5PAACQAAASAXADAW9HAAG-AW_PAAFkAAASAAAQAXFHAXEPAABgAACeAACaAADWAADoAXwRAXnDAXiBAXNJAAGEAXZHAXWfAXRjAAIEAXThAAFSAXVZAABoAACmAXYPAABgAACeAXbTAAAQAXhjAXgPAXffAAEwAACaAAASAADoAXmhAXlZAABoAACiAABYAXvjAXuTAXrhAAA6AXtZAABoAACmAAFwAABQAYaBAYHDAYGhAYFZAX2JAABMAX8HAX5fAAA4AX7PAABgAACeAX-jAAB6AYEPAYDTAYCfAABEAABCAADoAAFaAAIcAADWAYZTAYYjAYRfAYMHAAH-AYOJAAB2AYQPAABKAAIaAYXPAYUHAABgAYWJAAB2AABqAACeAABQAAFwAAAgAADGAfAXAcXTAaWRAYhJAAB2AZbPAYkHAABgAY8fAYnhAAB-AYpnAABIAYzBAYsDAAAQAYyZAYvFAAAuAYxjAABKAABQAACqAY7FAY2DAAAsAY6ZAY5jAABKAAB6AACqAABYAZQDAY_FAAAsAZBBAAAQAZJZAZIjAZFdAAAkAZHhAAA6AAEUAABCAZPdAZOhAZNjAAA6AABCAACqAAB4AZajAZThAAA6AZZBAZWFAAAuAZYnAABwAABqAABkAABCAaVfAZ0jAZfhAAA6AZrBAZiDAAAQAZkHAAH-AZmFAAAuAZqdAZpZAAAkAACqAAH8AZtnAABwAZzFAZwDAAAsAZyHAAH-AAIAAABYAaIDAZ3BAAAQAZ5FAAAsAaBZAaAHAZ9hAAFSAZ_dAAAkAAEUAAFaAaHdAaGHAaFhAAFSAACqAAFaAAB4AaUHAaLhAAFSAaTBAaOFAAAuAaSZAaRdAAAkAAHOAACqAAB6AAFaAACeAbYPAbXhAbABAalfAacHAABgAaeDAABEAagjAABKAaiFAACQAaknAABIAABQAa1jAaoFAAC6AaqnAABwAa0ZAatdAAEsAavHAABgAaxDAAB6AazJAAB2AABqAAAmAa7DAa4HAABgAa6JAAB2AABCAa9HAABgAa_JAAB2AABCAbMFAbDDAAAsAbLjAbGfAABKAbIHAABgAbKJAAB2AAIYAAEaAbWdAbVnAbQjAABwAbSfAABIAbUZAACmAAAmAAAUAAAgAADWAcWfAcVhAcABAbpjAbeDAAB6AbgHAAH-AbiFAAC6AbkJAAB2AbodAbnZAAEsAAAmAAH8AbvDAbsHAAIoAbuJAAB2AAFaAb3FAbyHAACSAb2ZAb1JAAB2AAFaAAAmAb_dAb-nAb7HAABiAb9JAAB2AAFaAABQAAHOAcMFAcJjAcEHAAH-AcGDAAAsAcIJAAB2AAAOAcLDAAAsAAEaAcUdAcTnAcQjAABwAcSZAACmAAAmAAAUAAAgAADWAACeAd9RAd8jAddfAcyhAcdPAAB-AcjDAcgJAAIMAciHAAFSAAASAcrFAcmBAAAuAcoHAAFSAcqJAAIMAAASAcxnAcuHAABiAcwJAABWAAASAAAYAdODAc7FAc2PAAFkAc4HAAG-Ac6JAABSAAASAdDBAc-HAAIEAdAJAAGEAdCPAAEwAAASAdNZAdMnAdHPAABIAdJHAABiAdLJAABWAAASAABYAACqAdYnAdRPAABIAdXBAdUHAABiAdWJAABWAAASAAD6AdcFAdbBAAAuAAD6AAAYAdtDAdoJAdhhAAIMAdjFAABSAdlBAAGEAdnnAABWAABYAdsPAdrHAABgAACaAACeAd7PAdwHAABgAd6JAd3FAd0hAAIMAd2BAAAuAAD6Ad5nAABWAAAYAACaAACeAADoAe_jAecDAebhAeSFAeDJAABSAeJfAeGHAAG-AeIPAAFkAAASAeRZAeMnAABQAeQHAePPAABgAACeAACaAAAmAeUBAAB6AeadAeZnAeYZAACmAAAmAAAUAAAgAADWAewFAevhAeuBAenfAeiHAACSAekJAACOAemPAACQAAASAetPAeqJAACOAesHAABgAACaAACeAAAQAADWAe-nAe9dAe4fAe3hAe2ZAACmAAAmAADWAe8hAe7ZAACmAAAmAADWAAGaAAAYAADoAg0nAgzdAf8hAfFZAACmAf7RAfcTAfJJAAFqAfVPAfMHAACyAfOfAAB-AfSDAfRjAAA6AABCAfUjAAA6AABCAfXjAAA6AfbHAfafAABiAACeAAFaAf6jAfrDAfgJAABWAfmfAfjHAABiAflPAAB-AAASAfqHAfpPAACyAACeAACaAfzfAfuHAABiAfyFAfxBAABYAAECAAAsAf1JAABWAf5HAf4PAACyAACeAACaAADoAAAmAgyRAgZTAgYZAgPPAgCHAACsAgEJAADaAgGfAAH0AgKDAgJjAAGwAABCAgOBAgNFAACiAAGMAABkAgRJAADaAgTjAAGwAgXHAgWfAABiAACeAAFaAACqAgxjAgiDAgdFAABQAghBAggZAACkAACqAAEqAgwBAgvFAgoPAgnZAACiAACqAgqJAABWAguHAgtZAACiAACqAAASAAAsAAD6AADoAADWAAAcAAAeBEfJAswHAldTAjIfAg7PAAASAg9jAABCAh9DAhAFAABSAhkBAhDhAABkAhFRAAAQAhXVAhIXAAB2AhQdAhLlAACaAhNbAADcAhPZAAC-AACqAhWZAhTbAAECAhVlAACaAADAAAAkAhZXAAB2AhjlAhgbAhdZAAESAhfdAADyAAAkAhinAABiAAAeAADWAh0dAhrRAhohAACWAhqnAABiAABYAhvVAhuXAAB2AAAuAhxnAABiAhzXAAB2AAAuAh2XAAB2Ah8RAh5hAACWAh7nAABiAABYAAAuAh_nAABiAihdAiClAADyAiMRAiFZAADaAiHhAACWAiLBAiKFAAEEAABQAAB6AicVAibFAiQbAADcAiWZAiTBAACiAiVhAADkAAB6AiaBAiZXAAB2AAA0AACoAABQAighAifXAAB2AADGAADWAjHFAikXAAB2Ai4VAivBAiohAACSAiuZAirRAAEEAitlAACaAADAAACmAi3ZAi2hAizRAACWAi1lAACaAADgAAB6AACkAjGlAjFbAjABAi9ZAAEQAi_RAAEEAAAkAjEZAjDhAACqAAB6AACkAAAcAAAiAABQAjKPAAASAjMXAAB2AkudAjtRAjaVAjRZAADaAjTlAADqAjVbAADcAjZhAjYnAAFqAABIAACqAjsnAjdZAADaAjfhAAFqAjhjAABWAjnBAjkDAAAQAjmFAAEEAAFkAjrFAjqDAABSAAB6AACQAABIAkZVAkGFAjxDAABSAj7jAj0lAADIAj2bAADcAj6ZAj5hAADSAAB-AAF2AkFBAj-ZAACiAkEhAkBlAADqAkDbAADcAAF2AAB-AAEwAkYBAkNjAkKlAADIAkMnAABWAABIAkXDAkWhAkRlAADqAkTZAAC-AkVbAADcAAF2AAB-AAFkAAAuAktnAkshAklBAkeZAACmAkgDAABAAkiFAABYAkkjAABWAAFkAknjAABWAkrDAkqFAABSAAAuAAEwAAB-AABIAlGRAlFnAkyhAAFqAk8FAk1DAABSAk7lAk4jAABWAk6BAAEEAAB6AAFKAlEBAlDlAlAjAABWAlCDAAAQAAFkAAFKAACQAABIAlclAlbnAlSFAlRhAlMBAABYAlOjAABWAlQDAABSAAEwAAB-AlaBAlZhAlWDAABAAlYjAABWAAFkAAB-AAAuAABIAAFKAoXjAmqDAlhfAABCAmVPAlkFAABSAmABAlnhAAB6AlpRAAAOAl1dAlslAADIAlunAABWAl0VAlxbAAEYAlzZAAC-AACqAADWAl3XAABgAl_lAl-ZAl7bAACoAl9VAAFaAAAcAAAkAADAAmMdAmDXAABgAmLRAmGhAADOAmIlAADIAmKnAABWAABYAAAuAmOXAABgAmURAmRhAADOAmTnAABWAABYAAAuAmXnAABWAmhhAmaBAAB6AmcFAABSAmgRAmfXAAIMAABIAAH2AmpRAmoXAmlBAAGEAmnFAABSAABYAABIAAB-AmsfAABCAn6PAmvXAABgAnVdAnGRAmzhAADOAm_VAm2lAADIAm-FAm5BAAAKAm7ZAACsAm9bAAEYAACqAAAsAnBnAABWAnFFAnEBAAAKAABuAAAsAnUFAnTBAnKZAACiAnMlAADIAnOnAABWAnSVAnRbAAEYAAA0AADGAAAQAAAsAn5FAnsBAnZRAAAKAnjVAniZAndbAAHGAnfhAACOAnhlAAFaAADAAAAkAnlnAABWAnrbAnqlAnpZAAHIAAAkAAAiAAAcAn4RAnvhAADOAnzVAnynAABWAABuAn3lAn2nAABWAABuAAAiAAAQAAAsAn8nAABWAoWFAoFhAoEXAoBRAAIMAoDBAACOAAAQAABIAoVBAoQdAoPRAoMVAoLXAAAuAABIAoOXAAAuAABIAAB-AoUXAoTRAAAuAAB-AABIAABEAABOAqVDApQXAobPAABgApPfAo2lAofVAAFGAothAoiBAABkAokdAADyAomFAABSAosZAopbAACqAorRAAFSAAGeAACiAovFAABSAoxnAABiAo1BAo0RAAGEAAA6AABYApGhAo5BAABkAo7RAAFSAo9FAABSApFdApEVApBZAADkApDbAAAcAAEKAADoAAFQApORApJnAABiApLBAAGEApNFAABSAABYAAA6AABKApydApxnApgBApVhAABAApfRApYFAABSApaZAAC-ApcfAABiApePAAAOAABKAAA6ApifAABiApwPAptRApmhAACyApqVAppFAABSAAC6ApsFAABSAAC6ApvFAABSAAAuAABKAABwAqUnAqFhAp2BAABAAqElAp5FAABSAqDRAp8VAADWAp-PAACyAqCZAqBbAACqAAAcAACiAAAuAAEoAqTlAqIfAABiAqSZAqLFAABSAqRBAqQRAqPPAAAOAABKAAA6AAC6AAEsAAEoAABwArvXArGRAq5VAqodAqblAAAiAqdbAAAcAqfPAABgAqhZAAAkAqnBAqmfAqlhAAFSAACqAABKAACoAqunAqrfAABiAqtPAABgAABKAq4FAqxBAAAuAq3hAq0fAAFSAq2PAABgAABKAAB6AABQAq7PAABgArFfAq-hAAFSArAnAABiArEFArDBAAAuAAB6AABQAABKArWVArTfArKlAAFGArMnAABiArSFArRhArQBAACSAAAQAAA6AABQArVPAABgAABKArulArthArinArbfAABiArhBAreFAABYArgPAABgAABKAAAQArsbArlZAACqArrdArofAADyArqPAABgAABKAAGwAAICAAA6AADoAsvFAsSBAsHdAsGnAr1hAABYAsFRAr4ZAACiAsAVAr7PAAAKAr9bAAAUAr_fAABiAABKAsCfAABiAsEPAAAKAABKAAA6AABwAsRnAsKhAABYAsQRAsNPAAAKAsPfAABiAABKAAA6AABwAsedAsdhAscnAsbRAsYPAACyAsafAABiAABKAAAQAABwAAB6AsulAstnAsshAsrRAskVAADWAsmPAACyAsqZAspbAACqAAAcAADKAAAQAAB6AABwAAEoAAAsA0-TAvZdAtuRAs1ZAADaAtVlAs4VAADqAs6hAADYAs8jAADIAtIBAs_FAAEEAtHPAtCfAADwAtEDAAAQAtGXAAB2AAFuAAAaAtMfAtLPAADwAAAaAtOXAAB2AtUFAtTbAtSDAABSAAB6AAA4AAIgAtXXAAB2AtjnAtahAAFqAtifAtdPAAA-AthVAtgbAADcAACqAAAaAADMAtnbAtmVAADcAADGAttfAtsPAtrhAAB-AACqAADeAADMAuYVAtxlAADqAtzbAADcAuXfAuMPAt3XAAB2At5nAAA-AuLZAt8hAADiAuEFAt_BAACiAuBDAABSAuDjAABKAAB6AuKBAuHDAAC-AuJjAABKAABQAAAuAAA0AuWZAuVhAuQjAADSAuSXAAB2AuUnAACmAADeAAC0AAAwAADMAvQhAubXAAB2Au5nAuqBAufZAACmAupPAuifAAA-AukDAABAAumFAABYAuojAABWAAFuAAAaAusjAABWAuwfAuvPAAA-AAAaAu4DAuzZAACmAu3PAu2FAABSAAAuAAAaAADuAvPbAvOlAvDBAu-FAAEUAvADAAEWAvCjAADIAABQAvNPAvGjAADIAvMFAvJfAADwAvLDAABSAADuAAAuAAAaAADGAAAeAvYfAvXPAvUXAAB2AvWlAADwAADWAAAaAAEIAvbXAAB2AyZRAw6nAvfhAAFqAwFFAv2bAvpVAvkDAAAYAvmBAAAUAvojAABWAAB6AvrDAABSAv1PAvufAAA-Av0lAvxBAAEEAvzjAABWAAB6AAAiAAAaAwEPAv5fAAA-Av7DAABSAwDZAwCVAv_jAABWAwBBAAEEAAB6AAAcAAA4AADQAwZfAwIPAAA-AwYVAwLjAABWAwTBAwODAAAQAwSZAwRbAAAmAADQAAF0AwXZAwWbAAAmAADQAACiAAAaAwtVAwmbAwdjAABWAwjBAwgDAAAQAwiZAAAmAAF0AwlZAAAmAACiAwsBAwpjAABWAwrDAAAQAAFyAAIkAw5BAw4lAw3bAw2ZAwzDAAAQAw1jAABWAAFuAAHgAAAcAAAiAAIgAxqVAxVhAw-lAADWAxUfAxBPAAB-AxTbAxEjAAA6AxMDAxHBAAAQAxJFAABSAxLZAAAmAACiAxSFAxPBAAEEAxRZAAAmAACkAABQAADQAADMAxpZAxYbAAAmAxoPAxnfAxcjAABKAxiFAxfBAAEEAxhDAABSAAB6AxmBAxlDAAAQAABQAABYAAGyAADQAACmAyYbAyXlAyChAxvjAAA6AyBPAxyfAAB-Ax6DAx1BAAAQAx3FAABSAx5ZAACqAACiAyAFAx9BAAEEAx_ZAACqAACkAABQAAAaAyWZAyNBAyMPAyHjAAEKAyJDAAAQAyLFAAEEAABQAAAaAyVFAyUPAyRjAAEKAyTDAABSAAB6AAAaAABYAACmAAAiAAAcA0bVAziPAy1fAyenAAA-Ay0ZAyhlAACeAyrFAyqhAylBAAD2AynjAABKAypDAABSAADgAADAAyzBAyujAABKAyyDAyxhAABEAADAAABQAAAuAAAkAzNbAzMlAzLZAzCBAy7DAAECAy9jAADoAy_FAAEAAzBhAACqAAHyAzEjAADoAzKFAzHDAABSAzJhAACqAAB6AAAuAAAkAADMAzhhAzYBAzXnAzSDAABAAzUFAABYAzWjAABWAAFyAAGyAzgFAzbDAABSAzfjAzenAABWAAGyAADmAAAuAAEGA0abAz5lAz4ZAzvBAzoDAAECAzqjAADoAzsFAAEAAzuhAACqAAHyAzxjAADoAz3FAz0DAABSAz2hAACqAAB6AAAuAAAkA0ZhA0OBA0DnAz-DAABAA0AjAABWA0CFAABYAAHOA0NfA0MZA0HDAAECA0JFAAEAA0LjAADsAABQAAAkAABIA0YFA0XfA0SDAABSA0WjA0VZAADsAAAkAADgAADMAAAuAAC0AADQA09bA08lA07ZA0sBA0hhAACqA0rfA0qPA0lDAAEOA0nFAAEMA0pjAABKAAHyAAAaAAEIA06FA05PA0wDAABSA02fA0zjAABKA01hAACqAAB6A04hAACqAAEIAAAaAAAuAAAkAAAiAAAcA7gjA4NDA2cBA1DhAAB6A1pRA1SdA1HlAADIA1JZAAC-A1RfA1MPAAEwA1QVA1PbAAE0AACqAAAaAADMA1UXAAGEA1WnAABWA1ibA1blA1aZAACoAACmA1hVA1gfA1fZAAAmAACmAADMAAAiA1oPA1nVA1mfAAEwAAGyAAAcAADQA2DZA1snAABWA14lA1vbAACoA1xdAAC-A13PA12fA11VAACeAAHmAAGyAAHoA2CPA2BVA18dAAC-A2AfA1_XAAByAADAAADMAADWAAC0A2RbA2OdA2HlAADIA2NVA2MPA2LfAAGqAADMAAC0AADWA2QnAABWAACmA2TnAABWA2bPA2aVA2ZfA2YXAAByAAA0AAA4AAAmAAAwA2eFAABSA3MdA2hnAABWA21XA20hA2lRAAIMA2vbA2olAADIA2ufA2rPAAByA2tVAAAcAAAaAADMA2zfA2yZAADSAAB8AAGyAABYA2_bA2-hA25lAADIA29VA28RAADUAAAuAADGAABYA3LVA3KfA3JRA3IhA3FlAADIA3HPAAB-AADeAABYAAAuAAGyAAAeA3oRA3lhA3QXAAIMA3abA3VVA3UZAAAmAACiA3ZlA3YZAACqAACiAAAiA3cnAABWA3kVA3jPA3iZA3hfAAB-AAGyAAB4AADQAAAcA3nnAABWAABYA3-bA3xlA3snAABWA3wZA3vhAACqAABYAACiA39VA38PA37XA32nAAAeA36hA35fAAByAADMAABYAAAuAAIqAAAgA4MPA4LVA4KZA4FfA4EXAAByAAAuA4JhA4InAABWAAGyAAIkAAB4AAGeAAFMA4PnAABWA6JFA4yhA4TBAACOA4xRA4WXAAIMA4mVA4hbA4alAADWA4cdAADUA4gfA4fZAAAmAADKAADMA4lPA4kfAAB-AAGyAADeA4wbA4vlA4uPA4rZAACqA4tdAADIAADKAAAaAADGAAAeAAAQA5ubA5bBA5EdA43lAADIA4_VA46RAAGeA4-PA49fAAGqAADMAAC0A5DRA5CXAAAuAADGAADWA5ORA5HXAAAuA5NZA5KlAAHIA5MVAAAmAAAiAACmA5SlA5RZAAHIAACmA5aVA5ZPA5YXA5XfAAByAADMAADAAAC0AADWA5lVA5kXA5fdAAAcA5jRA5iZAAAmAACmAAAQAABuA5tlA5sfA5rXA5qPAAByAAAaAABuAAFiAAD6A6APA5_fA5yXAAByA5-VA59BA52lAACeA58ZA55RAAGsA57dAACiAADAAACqAABuAAAeAAGyA6IfA6HRA6GXA6FBAAAuAAHuAADeAAHoAAGyA7JbA6qhA6ZlA6OdAADIA6WRA6RVAADWA6VPA6UfAAB-AAIwAAAaA6YZAACqAAH6A6pVA6edA6dXAAAcAAAsA6oPA6jRA6iXAAIMAAAsA6nXA6mfAAByAADMAAAsAAIsAAFwA7IBA67VA6wdA6vXAAAcAAAsA66RA61PA60ZAAAmAACmA65fA64ZAAAmAACmAABOAAHqA7HlA7GfA6_dAADIA7FRA7EPA7DXAAByAAAsAAAaAAHqAAIwAAFwAABYA7fVA7ePA7RZA7QXA7PfAAByAAGyAAAsA7dRA7WhA7VfAAB-AAGyA7cBA7bfA7alAACeAACqAAA4AABYAAB0AAAqAAAYBAiDA-7VA8-bA8XXA7-RA7nBAAGEA7xlA7qdAAAcA7snAAAeA7uZAAAmA7whAADWAACmA7znAAAeA71dAAAcA73FAABSA79hA78PA77ZAAAmAACiAAEyAABYA8IlA8BnAAAeA8DdAAAcA8HhA8GZAACqAAGwAAA6A8WPA8LnAAAeA8NdAAAcA8PFAABSA8VBA8UhA8TfAACMAADMAAA6AAFQAAEyA8vRA8klA8bhAADWA8dZAAAmA8jdA8gBAAE0A8iFAABSAAC6AAEsA8unA8pBA8odAAE0AAEoA8tPA8sfAAIOAADMAAEyAABwA89hA88nA8zBAABAA83lA82FAABSAAAuA87dA86FAABSAAAuAAEoAABwAAA6A-gPA97fA9eXA9DlAACeA9ThA9GBAACMA9OZA9JdAAFUA9LFAABSA9NRAAB-AAFQA9QFAABSA9SRAAB-AAEKA9dRA9WBAAGEA9YFAABSA9cZA9bdAAAkAAEUAACqAAA6A9sRA9hlAACeA9jhAAB-A9rdA9mFAABSA9qBA9pZAAC-AACqAAC6AAEoA92ZA9vFAABSA91BA9ydAAC-A90lAACeAAEoAAAuA96dA95lAACeAAEKAAAkA-flA-MXA-JRA-AdAAAiA-CBAAGEA-EFAABSA-IZA-HhAADWAAIkAAB4A-LnAADGAAGyA-edA-XhA-QBAAEWA-WnA-TRAADWA-VFAABSAAAuAABwA-dZA-aBAAC-A-cFAABSAAC6AAA4AAE4AADMA-6nA-5lA-whA-tdA-mBAABAA-oRAADWA-qXAAAiA-sZAACmAAAwA-vXAADGAADQA-yXAADGA-4ZA-3dA-2RAAIcAAA6AADQAAE2AAEyAAG2BAhlA_4bA_bhA_KBA_BdAAEWA_DnAABAA_JPA_IXA_HfAACMAAE6AABwAAAaA_aPA_ZfA_OZAACqA_UXA_RdAAFKA_TFAABSAACiA_WRAAB-A_YFAABSAAAuAAE6AAAaA_3fA_2RA_pXA_gBAAGEA_oPA_jZAAF2A_lFAABSA_ndAAFKAACiAAAaA_rFAABSA_1BA_wZA_vPAAF2AAAaA_0dA_zPAAE8AAAaAAEsAAC6AAA6AAE6BAgnBARhA_8BAABABAIdBAHPBAGfBABXAABIBADRAAB-BAFFAABSAAAuAAE6AAAaBAKFAABSBAQRBAPPBAOfAAB-AAE6AAAaAAGeBAffBAePBAdRBAWXAABIBAcdBAZBAAE8BAbFAABSAAC6AAAcAAA6AAAaAAE6AAICAADoBDGVBB9XBBMRBAxlBAodAAAiBAqnAADGBAshAADWBAwBBAvFAAAuAABQAAB6BA9bBA0nAAAeBA8FBA3dAAAcBA5BAAAuBA7ZAAAmAACkAABQBBLPBBKfBBBhAAB-BBJBBBEFAAAuBBIZBBHdAAAkAAHOAACqAAB6AADMAAEyBBqPBBXnBBQlAADGBBSbAAAeBBWZBBVfAABIAADMAAEKBBpFBBoBBBhdBBclAAAiBBebAAAcBBgZAACiAAEKBBnhBBkfAACQBBmlAAEqAADMAAA6AAAQAABQBB2bBB1lBBunAAAeBB0hBBxdAAAcBBzZAACqAAGwAAA6AAEyBB8ZBB7nBB6lAADGAAEyAAG2AAAwBCpRBCaPBCHhBCClAADWBCGnBCFfAAB-AADMAABwBCZBBCYFBCRdBCMbAAGeBCOlAAAgBCQZAACiAACqBCXnBCUbAAAUBCWfAAH2AAE4AABwAAAsAAB6BConBCnlBCehAADWBCmBBClFBCibAAAUBCkdAAAgAADQAAAsAAB6AAEyAABwBDFFBDEBBCxdBCwnBCvhAABYAAA6AABwBC9PBC8ZBC7lBC6nBC3bAAB8BC5fAACeAAE4AABwAAEoAAAkBDDbBDChBDBnAABYAABwAAA6AADQAAAQAAAsBEefBEdlBD6bBDhhBDMZAACqBDWXBDVPBDQRAAB-BDSdAAFKBDUnAABIAAGwAAAaBDgFBDbBBDanAABYAABwBDfRBDePAAB-AAAaAAAQAAAsBD5BBDuFBDtRBDsPBDnZAAF2BDpXAAAuBDrdAAFAAAEsAAAaAAA6BD4XBD3RBD2PBDzZAAF2BD1dAAFKAAF0AAAaAAA6AAAsAAB6BEcnBERZBEEdBD_hAACmBEDRBECPAAH0AAAaAAA6BEQFBEPPBEKBBEJXAABIAAAcBEORBENXAABIAAAcAAAQAAAaAAGaBEbBBEaRBEZPBEWFAAH2BEYXAABIAAAsAAAaAAAmAAECAAICAADoAAE6BZnHBT4TBMdjBHKDBEtFBEmfAAG-BEoPAAAoBEqnAABQBEsXAAAsAABIBF1BBEwhAAB6BFSfBEzXAAH-BFDdBE2PAABKBE-VBE5ZAAGmBE7lAADoBE9bAAGgAACqBFAnAABiBFClAADyAADGBFJVBFGRAAAQBFIlAADoAADABFLRAAAQBFRlBFQbBFPZAACoAAAkAAAcAAAiBFyPBFfdBFWlAAHQBFYZAAGuBFebBFbVAAEYBFdRAAAQAADWAACqBFhXAABgBFpVBFkRAAAQBFoZBFnlAADoAADAAAAkBFrRAAAQBFxlBFwbBFvZAACoAAAkAAAcAAAiBF0RAAAQAAB-BGldBGEXBF5lAAEoBF7nAABwBGDhBF-fAAH-BGAPAABgBGCRAAA6AAH2AABYBGOnBGHPAACEBGJfAABiBGNRBGMhAAA6AACQAAAuBGgVBGZPBGSlAADoBGUbAAEYBGYZBGXhAAHMAABYAAB8BGffBGeRBGdhAAA6AABYAAAuAABIBGkRBGjhAAA6AABYAAAuBG5XBGonAABwBG4hBGrRAAA6BG3ZBGyVBGvfAAH-BGxPAABgAAH2BG0PAABgBG2fAAH-AAH2AACiAABYBHJRBG8hAAA6BHInBHHlBHAPAACEBHGZBHDVAADoBHFbAAEKAAAcAACiAAEUAABYAAAuBIuXBH3dBHOlAAEoBHchBHRfAAH-BHTZAAEsBHVPAABgBHZbBHYVAAAcAACeBHbRAAA6AAF2BHenAABwBH2BBHrRBHiFAAAuBHqbBHlPAABgBHnVAAAcBHpfAAH-AACeAAACBHvbBHuVAAAcAADWBH1VBHyPAABgBH0fAAH-AAB-AADWAAEiBH5nAABwBIZFBIKhBH9BAAC6BH_RAAA6BIJVBICfAAH-BIEPAABgBIIZBIHlAADoAAIKAAH0AAC8BIMfAAH-BIOPAABgBIYRBIRBAAAuBIXVBIWZBIVlAADoAAEiAACmAAIeAAB-BItbBIslBIdfAAH-BIlhBIgRAAA6BIiZAACqBIkPAABgAAH0BIrZBIoRAAEKBIqPAABgAAB-AACmAAAMAAAABKoVBIxlAADoBJhbBJEdBI1PAAEYBI3fAAGgBI7RBI6nAAICAABIBJDBBJCFBI_ZAAB4BJBhAAHcAAB-AAHeAAIKBJGnAAICBJUhBJJRAAA6BJTFBJOPBJNZAADsAAAkBJSfBJRZAADsAAAkAABIAAAMBJgFBJfRBJaPBJZBAAAKAAEiBJefBJdBAAGoAAEiAABIAADAAAAMBKZFBKAhBJtPBJmRAAA6BJoBAAHWBJsZBJrdAAHMAAGWAABMBJ3fBJwBAACSBJ2ZBJzdAADkBJ1RAAA6AAGWAABMBJ5RAAA6BJ_ZBJ-BBJ9dAACiAAFKAAIKAAF2BKYZBKJPBKIBBKFRAAAKBKHdAACiAADAAAEiBKRfBKQBBKNRAAGoBKPdAACiAADAAAEiBKXRBKWdBKVBAACiAAEiAAFKAAB-AACqBKndBKmnBKhZBKePAACEBKgfAABiAAHeBKjPAACEBKlfAABiAAHeAAACAAAABLuRBK_PBKydBKthAAA6BKvnAACEBKxlAAHQAADGBK-FBK1nAACEBK3hAAA6BK9lBK8bBK7ZAAEKAACmAAAcAAAiAAFsBLVfBLUFBLDBAAGoBLRlBLObBLHZAAEKBLJdAADyBLLhAAA6BLNnAABiAACmBLQdAADyAAAcBLTnAABiAADGAAFsBLtlBLibBLZhAAA6BLhBBLcZAAEKBLgdBLfFAAFQAAFsAAFUAAIeBLsnBLrdBLmhAAA6BLqBBLpFAAFQAAFsAAIeAAAcAAAeAACeBMMdBL9nBL8BBL7FBL0hAABYBL2ZAACiBL4PAACEBL6fAABiAAB-AAFsAAC8BMLbBMKlBMJBBMIFBMDZAAB4BMFPAAHQBMHfAADyAABIAAFsAAC8AADGAAAeBMclBMbbBMaBBMZZBMYFBMTPAAHYBMVfAAEQBMXhAACqAAB-AAFsAAAkAAC8AAAcAAAiBQlDBNiFBMhPAAAoBNHfBM0hBMlBAACSBMnRAAHSBMzlBMqVAAGOBMsdAADyBMuXAAAsBMybBMxZAACqAAAkAAAcAADCBNGlBM3VAAGOBNFRBNAZBM7bAAF8BM9dAADyBM_XAAAsAAAcBNCXAAAsBNEdAADyAAHkAADEAADCBNhVBNQbBNLnAAAYBNNdAAGaBNPXAAAsAABIBNSXAAAsBNYRBNXlBNWnAAFwAABIAADCBNgZBNfdBNenBNdhAACmAAB-AABIAAHiAACAAAFIBOyBBOLhBN2PBNnfAABEBN1lBNqdAAHUBNsnAACCBNuVAAD6BN0bBNxRAAAQBNzZAACqAAG4AAG6AADCBOGfBN5XAAIoBOFlBN8VAAD6BN-dAADyBOEbBOBRAAAQBODZAACqAAAkAAAcAADCBOKVBOJlAAD6AADCAAFIBONRAAAQBOxVBOibBOXXBOSdAAAcBOUnAAAeBOWZAAECAACmBOfdBOaPAAEYBOefBOdlAADyAADCAAB-BOhZAAECAAAkBOwlBOpXBOmfAAFGBOoPAABgAAB-BOvdBOsPAAGYBOufAADyAAB-AAGSAADCAADEBPqdBO9XBO8lBO3VAAAiBO5fAADyBO7PAABgAAFIAADCBPTnBPKhBPJRBPCPAACyBPEfAABiBPIVBPHlAADWAADCAAFIAAAuBPSVBPNfAABiBPRPBPQlAAGYAADCAACQAAImBPdVBPcbBPXPAAEYBPbfBPalAADyAADCAABIAAG6BPphBPobBPnlBPifAADyBPmPBPlRAAGIAAAuAABIAADCAAAeAABYBQQhBQBRBP2bBPxVBPwlAADWAADCBP1lBP0ZAACqAACiAADCBQAnBP5fAABiBP7PAACyBP_VBP-lAADWAADCAAFIAAG6BQPZBQOlBQFbAACqBQNVBQMXBQJfAAFGBQLPAABgAAFOAAAuAAGeAADCAACiBQkbBQjlBQcXBQbnBQWVAAAeBQYPAABgBQafAABiAAFIAABYBQiZBQhRBQgVAAAmAAImAAAuAACiAADCAAHwBT3lBSWVBQ9dBQqXAAAiBQsPAAGYBQufAADyBQ8FBQ3BBQyRAAAgBQ0ZAACiBQ2hAAEUAAB-BQ7RBQ6hAADWAAB6AAEwAAFkBRzbBRanBRBXAAAeBRNRBREhAADWBRGfAABiBRMBBRJFAAAUBRLZAAAmAAF0AAB6BRPfAABiBRThBRSZAACqAAAkBRZFBRYBBRXZAAB8AAAkAAB6AAHyBRoZBRdhAACqBRnFBRmBBRhPAAHGBRjfAAEQBRlRAAAmAAB-AAB6AABQBRyhBRrRAADWBRxXBRwBBRvFAAEqAABQAACkAAAkAACmBSVFBR4XBR3nAADGAAG6BSERBR7hAADWBSDnBR-fAABiBSCBBSBPAAAKAAHiAAB6AAG6BSUZBSLfBSKBBSJhAACSAAGSAAGWBSTPBSSBBSRhBSQnAABYAAG6AAGSAAGWAAHiAAAkAAAABTShBSnfBSadAADyBScnAABiBSmbBSfZAACqBSlRBSkFBSjBAACSAACkAABQAAG4AAG6BTRPBS6RBSrdAAGIBS1FBSunAACyBS0bBSxBAAAKBSzZAACqAACkAAG6BS5bBS4nAACyAABQAAAABTIbBTHBBTEFBS_ZAACqBTBdAAEUBTDXAABgAAAkBTGXAABgAAFsAAC8BTQnBTPBBTMFAABYBTOXAABgAAFsAAC8AAG6AAFIBT2RBTnFBTmBBTXPAAAKBTlfBTgZBTbbAAEQBTddAACiBTfXAAAuAAAcBTidAADyBTkXAAAuAAHkAAFIAAB6BT1nBT0XBTvdBTsfAABiBTuPAABgAAFIBTzbBTyZAAA0AAF0AAAAAAFsAABQAADEAADCBWoXBWnVBU-lBT9dAAAiBT_nAADGBUVFBUCfAAFGBUEPAABgBUORBUHhAADWBUNbBUKBAAAuBUMZAAAmAACmAAHsBUUZBUThBUSbAACqAAHsAAB-AAH0BUrbBUghBUZfAAFGBUbZAACqBUdRAADWBUfPAABgAAH0BUqZBUjRAAAmBUpDBUmPAABgBUofAAFGAAB-AAHqAACmBU9DBU2BBU1jBUwRAAEaBUyPAABgBU0fAAFGAAHsAAG6BU8ZBU5fAAFGBU7PAABgAAHsAAB4AAAABVybBVZRBVCPAABgBVYfBVFhAAFSBVHnAAAeBVJdAAAcBVRFBVMBAAAuBVQDBVPZAAAmAACmAAEiBVXBBVWDBVVZAAAmAACmAAAMAABYAAD-BVbPAABgBVxfBVwhBVfdAAAcBVpFBVinAAAeBVojBVlBAACSBVnDAAG-AAAQAADCBVvDBVuBBVtjAAB6AADCAAIuAAAMAAFCAAD-BWORBV1PAABgBWNfBV4hAAFSBWMjBWDDBV8FAAG-BV-BAAIEBWCZBWBdAAAkAAEUAACqBWLBBWGFAAAuBWKdBWJZAAAkAACqAAAAAAEiAADCAAD-BWmZBWlhBWifBWTdAADkBWbFBWWBAACSBWajBWZDAAG-AAAQAADCBWhDBWgBBWfjAAB6AADCAAIGAAAABWkPAABgAAD-AAFCAAA2AAD0BYedBYdVBXmRBW3PBWulAAGYBWwbAAEYBW2nBWzhAACyBW1ZAACsAACqAAAyBXPfBW6lAADyBXMbBW9hAAG8BXFBBXAFAAGeBXEjBXDDAAGkAAAsAADCBXLDBXKFBXJjAAG-AADCAAEgAAEiBXOnAABiAAAyBXlnBXklBXbFBXUBAAAgBXWhAADWBXaDBXZjAABQAABKAABEBXdhAADWBXjBBXijBXhDAAEaAAAsAABKAACQAAD-AABIBX-fBXplAADyBX9hBXsnAABiBX8bBX1FBXwBAACSBX0jBXzDAAG-AAAQAABwBX7jBX6BBX5DAAB6AAAsAAAuAABwAAAyAAFCBYKPBYBbAAEYBYJZBYInBYFhAACmBYHlAAGYAAFCAAAyAAA2BYcnBYbhBYOZAACmBYajBYVDBYSFAABQBYUBAAB6AAAuBYZBBYYFAABYAAAsAAAQAABKAAB-AABIAAD0BZmlBZlbBZIZBZHVBYkRAAAmBY-FBYtBBYofAAEQBYqPAAHGBYshAACqAAB-BY9DBY2jBYxfAAG-BYzPAAHEBY1hAACqAAB-BY6fBY5nAABiAABwBY8hAACqAAA6AAAQBZAhAACqBZGDBZFBBZEjAACoAAA6AAAuAAAsAAD0BZkRBZNhBZMVAADWAAD0BZjjBZinBZZFBZSfAABiBZUDAABQBZYBBZXPAAAKAAFUAADKBZhDBZcfAABiBZgBBZfVAAEaAAD0AACiAAAsAACmAAEsAAAkAAEcAAEuBkzTBf8jBc5DBayRBZtBAAAQBaRFBZwnAABQBZyXAAAsBaEVBZ1lAADoBaDfBaAbBZ5ZAAAmBZ7PAABKBZ9dAAGaBZ_hAAA6AACmBaCPAABKAADeAADMBaQPBaPlBaObBaJZAAEKBaLdAAHOBaNhAAA6AACmAAAeAADGAAAaBaThAAA6BaxnBaWXAABwBamVBaZbAAICBahdBacZAAGwBagfBaflAADoAACqAAA4BalfBaklAADoAAEUAAIkBawfBardBaqPAABKAAAaBavlBauPAABKAAAaAAAiAAIgAABYBb6VBa1lAADoBbjbBa4nAAICBbOhBa7BAAB6BbFFBa-dAAGaBbEfBbBXAAAsBbDZAADsAAAkAADMBbNfBbMXBbJdAAAcBbLPAABKAAIqAAAuAADMBbYdBbRFAAGaBbXBBbWPBbVfAABKAADMAAC0AABYBbiPBbhXBbcFAAAsBbgBBbfZAAECAACmAABYAADAAAC0BbnPBbmfAABKAADMBb5hBbyXBbrBAAB6BbtFAAAsBbxdBbwZAAEsAAAwAAFMBb4nBb3dBb2ZAACmAAAwAADQAADeAAC0BcaXBcVhBb-BAAB6BcAFAAAsBcMdBcLPBcEfAABKBcGnAABwBcKbBcJlAAEoAADMAAAUAAAaBcUbBcTlBcSPBcRZAACqAACiAAAaAAAgAAGeBcZPBcYfAABKAAEIAAAaBc4PBcpdBciFBcfnAABQBchlAAHOAADGBcoBBclhAAB6BcnfAABKAAEIAAAuBc3lBc2bBc1ZBcuBAACoBc0FBcxfAABKBczhAACqAAEIAAAuAAAkAAAcAAAiAAAaBedVBc8lAADoBdwbBc_nAAICBdvfBdahBdDRAAA6BdPdBdGXAAAcBdMBBdJFAAHcBdLPAABKAACKBdOPAABKAAAOBdZFBdSPAABKBdYBBdVXAAC6BdXZAADsAAAkAAAOAAAMBduBBdndBdiFBdfRAAGeBdhPAABKAAC0BdkPAABKBdmXAAAcAACKBdrRBdqZAAAmAACmBdtPAABKAAC0AAEiAADMBecfBdzPAABKBeJRBeAFBd3hAAA6Bd_BBd6XAAAuBd-ZBd9dAACiAADQAACqAAEiBeIdBeHnBeEZAAGwBeGhAAA6AACqAAACAAAABebBBeUXBeThBeOFAAC6BeSdBeRZAAEsAAAwAAAAAAC0BeaFBeZZBeYdAACiAADQAAAwAACKAAAOAADMBe9XBewRBejfBeiPAABKAAAaBevlBemhAAA6BeonAABwBeubBetBBesFAAAuAABqAABkAAGyAADMBe8PBezfAABKBe7BBe6hBe3FAAC6Be5nAABwAABqAAEIAAC8AAAaBf7PBfaRBfBfAABKBfZlBfObBfFhAAA6BfNFBfIZAAEKBfMdBfLBAAFQAABkAAHgAAFsBfYFBfRhAAA6BfXZBfWdBfVBAACiAABkAAAcAAA4AAFsAADMBf6FBfxbBfulBftBBfmZBfhdAAB4BfjhAACqBflfAABKAAEIBfsdBfphAAEUBfrfAABKAAEIAAAkAAC8BfwfAABKAADMBfzfAABKBf5hBf4BBf3nAABYAAAeAAC8AAEIAAFsAAAaBigDBiffBg-PBg9lBgCVAACeBgYRBgPFBgGdAAF6BgInAABOBgObBgLhAAB-BgNZAAF2AACmAAG6BgRhAAB-BgTBAAAQBgXXBgWnAABIAABYAAImBgmXBglhBgcBAABEBgedAAFKBggFAAAsBgkbBgjZAACqAACiAAGeAADEBgybBgxhBgqBAABEBgwFBgtZAACqBgvdAAF6AAAkAAAuAADEBg8nBg7dBg2FAABOBg6hBg5BAABEAAAuAADEAAAcAAAeAADCBieVBh3bBhcRBhJFBhEnAAAYBhGdAAGaBhIXAAAsAACIBhVXBhUlBhNdAAAcBhPnAAAeBhRBAAAQBhTZAAAmAACiAADCBhXBAAAQBhbhBhalAADWAADCAAIiBhsXBhrlBhgnAAAeBhidAAAcBhqhBhlBAAD6BhnFAAAsBhpZAACqAACiAADOAADCBh2hBhxFBhwnAAAYAACIBh1BBh0lAAD6AADCAAAuAADOBiJXBiIlBh_hBh8BAAD6Bh-nAADGAAG6BiHRBiCdAAAiBiEFAAAsBiGBAAAQAAHwAADOAADCBidnBiWRBiPhBiOlAADWAADCBiVlBiSFAAFwBiUBAAAQAAIiAADCBichBibdBiaZAACmAAAwAADQAADOAACIAAAaAABCBkyfBjnPBjmlBilVAACeBjFRBiyXBipdAAFKBirnAABIBixFBiuhAAB-BiwBAAAuAAB6AABQBjEFBi9bBi2ZAAF2Bi4hAAB-Bi8BBi7dAAFAAAHkAAB6BjDnBjABAAH2BjChAAB-AAB6AAAeAAFsBjXbBjWhBjVBBjQFBjLZAACqBjNXAACQBjPdAAEUAAAkBjUXBjTnAABIAABQAAFsAAC8AADEBjbXBjanAABIAAG6BjlFBjkZBjjhBjiBBjhdAACiAAAcAAC8AADEAAAmAAFsAADCBkxVBkabBkZlBkAXBj1RBjudAAAcBjwnAAAeBjyhAADWBj0ZAAAmAACmBj3nAAAeBj5dAAAcBj_hBj-BBj9FAAEqAABQAAAOAADOBkMRBkDhAADWBkLFBkKBBkHdAAAgBkJnAAAUAACIAAB6AACKBkYFBkXBBkSZBkRhAACqAADOBkWhBkVdAAEUAAAkAADOAAAOAACKAADCBkwnBkvlBkeXAADGBkoRBkndBkihAADWBkmBBklFAAAgAACKAAB6AADQBkuFBktBBkshAABYAADOAAAOAACKAADCAAG6AAAaAABCBnXfBnWPBmRXBmQVBk5lAACeBllbBk8nAAAeBk-dAAAcBlSRBlJFBlChAAB-BlEBAAAuBlIDBlHZAAAmAACmAAEiBlLhAAB-BlRBBlQDBlPZAAAmAACmAAAMAABYBlcFBlbhBlajBlXBAACQBlZDAAFkAAAQAADCAAFCBlkDBljBBlihBlhjAAB6AADCAAFCAAIuAAAMBl7RBlohAAB-Bl6ZBlrnAABIBlzFBlyjBlvBAAAuBlxDAAFkAAEiAADCBl5DBl4jBl3BAAEwAABYAADCAAACAACqBmPZBmOhBl_dAAFUBmHFBmGjBmDBAACQBmFDAAFkAAAQAADCBmNDBmMBBmLjAAB6AADCAAIGAAAAAAFCAAA2AAD0BnVVBmyRBmVlAACeBmpbBmodBmZnAAIOBmnjBmgBBmdFAAGeBmfDAAEwAAAsBmihAAB-BmmDBmlFAAGcAABYAABuAABwAAEuBmxdBmwnBmtZAAH0BmvhAAB-AACqAAAyAAEcBnKbBm1lAACeBnJdBnIhBm_FBm6BAAHABm-jBm9DAAGcAAAQAADCBnBnAAIOBnHjBnGBBnFDAAB6AAAsAAAuAABwAAFCAAEuBnUdBnTZBnSnBnPhAACmBnRlAACeAAFCAAAyAAA2AAEcAAD0AAASBpHPBpGVBodbBoclBnvXBnmRBnfdAAAcBnhnAAAeBnjhAADWBnlZAAAmAACmBnonAAAeBnqdAAAcBnuhBntZAACqAAH4AACWBoHRBnyhAADWBn-BBn5FBn2dAAAgBn4nAAAUAABsBn9jBn8DAAEaAAAsAABCBoGDBoFFBoEjBoDnAABQAABsAABCAAC2AABkBobhBoKZAACqBoadBoTFBoSjBoPBAAEUBoRDAAHOAAAQAABCBoZDBoYjBoXBAAB6AAAuAABCAAAsAAAkAACWAADMBopXBoolBolRBoidAAAiBoknAADGAAGyBonnAADGAAGyAADMBpFdBpEnBo9hBouZAACmBo2BBo1lBoyFAABYBo0RAADWAAA2AADMBo8DBo7jBo6FAABQAAEeAABCAABMBpDZBpCRBpBlAAIcAADMAACWAAA4AAAyAAEcAAD0AAASCxcLCNzJB4sHBthTBq-fBpPPAAASBpRVAAD0Bp7bBpwXBpVdAAEcBpXnAAAyBpfhBpaZAAA4BpcRAACWBpelAADMAAIcBpvZBpoBBpjDAABMBpljAABCBpnFAAEeAABQBpqlAADMBpuFBptRAAA2AADWAABYAACmBpylAADMBp2RBp1nAAGyAADGBp6dBp5nAAGyAADGAAAiBp9lAADMBqrXBqURBqBhAACWBqTZBqEdAAAkBqMFBqHDAAAsBqJjAABCBqLBAAAuAAB6BqOjAABCBqSBBqRDAAAQAAHOAAEUAACqBqqhBqfBBqYDAABkBqaFAAC2BqcjAABCBqenAABsAABQBqlFBqijAABCBqkDAAAsAAEaBqpdBqonAABsAAAUAAAgAADWBq1RBq0nBqzdBqwhAACWBqyZAAH4AACqAAAcAAAeBq9dBq8nBq7hBq6ZAACmAAAmAADWAAAeAAAcBrAPAAASBsGXBrDVAAD0BrnRBrQbBrHdAAEcBrJZAAA2BrLnAAAyBrPhBrOlAAFCAACeAACmBrmlBrTdAAEuBrVhAAFCBrfFBrenBrZjAABwBrbBAAAuBrdDAAAsAAB6AAIOBrlBBrijAADCBrkDAAAQAAGcAAHAAACeBsFlBrybBrrdAAEcBrtnAAAyBrxZBrwhAACqAAB-AAH0Br0dAAEuBsEnBr3jAABwBr_BBr-hBr7DAABuBr9FAABYAAGcAAB-BsDFBsCDAAAsAAEwAAGeAAIOAACeBsIVAAD0BtglBs1bBsgRBsNZAAA2BsPhAAFCBsfdBsYFBsTDAAAABsVBAAIGBsXjAADCAAB6BsajAADCBseBBsdDAAAQAAFkAACQAAFUBs0hBsjZAACqBsznBssFBsnDAAACBspjAADCBsrBAABYAAEwBsujAADCBsyBBsxDAAEiAAFkAAAuAABIAAB-BtfnBtedBtLRBtCFBs7DAAAMBs9BAAIuBs_hAAFCBtBjAADCAAB6BtEhAAFCBtGjAADCBtKBBtJDAAAQAAFkAACQBtVFBtUhBtPBAABYBtRDAAAMBtTZAACmAAAmAAB-BtdhBtcBBtZDAAEiBtbZAACmAAAmAAAuAAB-AAAcAAAeAACeByZjBv2DBtlfAABCBuxPBtoVAAAaBuAbBtrnAAG6BttlAADCBt_XBt2RBtxFAACKBtzBAAAOBt1hAADOAABYBt4dAADQBt-hBt7BAAB6Bt9FAACKAAAgAADWAADGBuClAADCBucXBuRRBuGFAACKBuIBAAAOBuOZBuLhAADOBuNdAAAkAAEUBuQhAADOAACqBubhBuUFAACKBuWBAAB6BuadBuZnAACIAAAUAAAgAADWBuoRBunnBumdBuhhAADOBujBAAAOBulFAABQAAEqAAAcAAAeBuwdBuvnBuuhButZAACmAAAmAADWAAAeAAAcBuzlAADCBv1VBvWRBvFbBvCXBu5FAAFsBu7ZAAAmBu9hAADEBu_BAAC8BvBdAAAcAACiBvEnAAG6AABIBvHhAADEBvJBAAC8BvPFBvMXAAFsBvOnAABQAABIBvVZBvUXBvTdAAAkAAEUAACQAACqBvqXBvZFAAFsBvhbBvcnAAAeBvgBBvfhAAB6AAB-AAH2BvpZBvohBvlBAAB6BvndAAHkAAFAAAB-AAF2Bv0dBvznBvuFAABQBvyhBvxBAAB6AAAuAAB-AABIAAFKAACeBv4fAABCBxaPBv7VAAAaBwjbBwSXBv_nAACIBwHRBwChAADOBwEdAADQBwGZAAAwAACmBwPhBwKlAADCBwOFBwNBAAIiAAAQAAFwBwRlAADCAADWBwUlAADCBwehBwXRAADOBwddBwcFBwbBAAHwAAAQAAAsAAAiBwiBBwhnAAG6AADGAAD6Bw_RBwwXBwnhAADOBwtFBwqBAAAuBwslAADCAAD6BwvnAACIAAAYBwylAADCBw-nBw9dBw2hAADOBw8BBw7FBw6ZAACiAACqAAAsAAD6AAAcAAAeBxTFBxIXBxHBBxEhAAIiBxGlAADCAADWAAAQBxKlAADCBxSdBxRnBxQBBxPZAACiAAAmAAAQAAAeAAAcBxZnBxYdBxXXAACIAAAsAAGaAAAYBxclAADCByYVByDRBx2XBxrbBxinAAAeBxkdAAAcBxqFBxnhAADEBxpBAAAuAABEAABOBxthAADEBx1BBxwFAAAuBx0ZBxzdAAAkAAF6AACqAABEBx4hAADEByCBByBdByAFBx9bAAGeBx_ZAACiAACqAAAsAAFKAABEByNFByMhByLBByIXAAImByKnAABYAABIAAAQAAB-ByXdByWnByRbAAG6ByVhByUZAACmAAF2AAB-AABOAAF6AACeB1dDBz6VBzbXByePAAAaBzARByhFAAFsByrbByqfBylhAAEIBynBAAC8BypnAAAeAABYAABKByvlByufAADMAABKByxBAAC8By5ZBy0dAAAkBy4hBy3fAAEIAABKAAEUBy_dBy-hBy9fAAEIAABKAACqAAB4BzafBzDlAADMBzPbBzGFAAFsBzOhBzJZAAA4BzLdAAAcBzNBAABkAACiAAA6BzZhBzSFAAFsBzYZBzVdAAHgBzXBAABkAAFQAAEKAAA6AABKBzpRBzePAAAaBzofBzhBAAC8BzjhAAEIBznFBzmnAABqAABwAAC6AABKBz3fBzslAADMBz2hBz1nBzwbAAGyBzyBAABkBz0FAABqAAAuAABwAAA6Bz5PAAAaAABKB1clB0pbBz-fAADMB0oPB0TRB0CBAAAOB0KXB0FFAACKB0HZAAAwB0JdAADQAACiB0MhAAC0B0SFB0PdAAAAB0RZAAAwAAEsAAC6B0dFB0WdAAAAB0YnAAACB0cZB0bhAACqAAA6AAGwB0nhB0gBAAEiB0mXB0jZAACqB0ldAADQAACiAAAuAAA6AABKB1bnB0sfAADMB1ChB0vBAAEiB03dB00RB0zPAAC0AABKB02ZAACmAAAmB09FB08PB07XAACKAAAcAABKB1BRB1APAAC0AABKAAGeB1aRB1PdB1GFAAAMB1OPB1JBAAAOB1NXB1MZAAAkAADsAAC6AABKB1ZXB1UBB1TPAAAOAABKB1YFB1XPAACKAABKAAHcAAAcAAA6AAICAADoB3lRB2eVB1_XB1iPAAAaB1ydB1llAAAiB1nbAAAcB1pZAAAkB1xBB1sFAAAuB1wfB1vhAAEIAACqAABKAACoB16FB11BAAAuB15hB14fAAEIAABKAAB6B1-nB19lAADGAAHOAABQB2FhB2CPAAAaB2EfAAEIAABKB2dBB2cFB2RdB2KbAAGeB2MlAAAgB2OPAAAaB2QZAACiAACqB2TPAAAaB2bfB2anB2XbAAAUB2ZlAADMAAEoAABwAABKAAAsAAB6B3klB23bB20PB2jhAAC0B2rXB2mnAADeB2odAADQB2qZAAAwAACmB2zBB2yFB2vdAAFMB2xZAAAwAAEsAAAsAAB6B22fAADMAABKB3jnB3OhB3FdB28PAAC0B2-XAADAB3EFB3BBAABYB3DZAACmAAECAAAsB3NFB3IBAABYB3KPAAC0B3MfAADMAABKAAGaB3iBB3ZFB3SfAADMB3UXAAAuB3YdB3XPAAIqAABKAAAcB3hdB3cfAADMB3gXB3fZAAAkAADsAAAsAAGaAAB6AAICAADoB4rBB4IFB4HhB3qnAABYB4GXB33VB3ufAAIgB30dB3xlAAAiB3zPAAAaAABKB32PAAAaAABKB4FbB3-dB37fAAIkB39lAAEUAADoB4EZB4BfAAA4B4DlAACqAADoAAGwAAICAABwAAA6B4qnB4pXB4YVB4NPAAAaB4PlAADGB4RbAAAeB4XZB4WdB4VhAACmAAA6AAHOAAEKB4olB4bfAADMB4fbB4ePAADeAABKB4nZB4mPB4ldB4khAACmAAA6AAGaAABKAAAmAADoAAAsAABQAAAQB-cTB7tXB54dB4xlAAEuB4zbAAEcB5RZB42RAAAkB5OhB45jAAEsB47nAACmB5FFB4-DAAAsB5EfB5BBAACiB5DVAAD0AAEaAABiB5NfB5MDB5JBAADKB5LPAAFUAAAKAABQAABiB5QVAAD0AADWB5TVAAD0B53RB5eFB5dhB5YDAAAsB5aBAAAuB5cjAAA6AACoAACqB5wBB5hDAAAQB5pjB5mfB5lhAAA6AACqB5onAABwAABiB5vfB5uPB5thAAB-AACqAAHEAAG-B52fB51PB50hAAB-AACqAAHGAAEQAAAmB56VAAD0B6yRB6bfB6QPB5_nAABIB6BhAAB-B6PZB6EjAABKB6KDB6HBAAAQB6JFAAAsAABYB6OFB6NBAAAuAAB6AABQAACmB6abB6TZAAA2B6VnAAAyB6ZhB6YlAAFCAAGYAACmAAEYB6xlB6ehAAFCB6wnB6hbAAAyB6pFB6kjAABwB6mBAAAuB6oDAAAsAAB6B6vBB6sjAABwB6uDAAAQAAG-AACSAABiAADyB7iPB7LfB62nAABIB64lAAD-B7CFB7BhB68BAACQB6-jAABKB7ADAAAsAAEaAADWB7KBB7JhB7GDAABEB7IjAABKAABQAADWAAAgB7hlB7QbB7PnAAAyAABiB7ghB7ZBB7UDAAEiB7WFAAEgB7YjAADCAAG-B7fFB7cjAADCB7eDAAAsAAGkAAGeAAG8AADyB7slB7rbB7mnAAAyB7qhB7pZAACqAACsAACyAAEYAAGYB7vVAAD0B9ZlB8mbB8LRB70ZAAA2B72hAAFCB76fB75PAAD-AABgB8KdB8DFB7-DAAAAB8ABAAIGB8CjAADCAAB6B8JBB8GjAADCB8IDAAAQAAG-AACSAADkB8lPB8OfAAD-B8khB8RjAADCB8bDB8UBAAEiB8aFB8XdAAAAB8ZZAACqAAAkAAAuB8jFB8iBB8fZAACqB8hdAAEUAAAkAAIEAAG-AAFSAABgB9ARB8_PB8qfAAD-B8shAAFCB8-dB81FB8wDAAAMB8yBAAIuB80jAADCAAB6B89nB84jAADCB88BB87DAAAQAAG-AACSAAAeAAAcAABgB9YPB9DfAAD-B9XhB9WnB9VdB9OFB9JBAABYB9LDAAAMB9NZAACmAAAmB9UBB9RDAAEiB9TZAACmAAAmAAAuAAAcAAAeAAFSAABgB-bdB-anB-FFB9wbB9fDAAAAB9nBB9iZAAB4B9mfB9lPAAHsAABgAAFGB9pjAAG6B9vRB9uPB9tfAAHsAAFGAABgAAEaB98hB9zZAACmB97RB92DAAHqB96PB95fAAB-AAFGAABgAAAmB-EfB-DZB-CRB-BPAAH0AABgAADWAACqAAFGB-ZfB-YPB-PRB-KZAAH0B-MhAAB-B-ObAAHsAACqB-XhB-SbAAHsB-WBB-VZAACmAAAmAAAuAADWAABgAAFGAADGAAAiCF4jCBxDB-glAADCCACVB_HhB-kRAADEB-0FB-nnAABQB-pXAAFsB-vdB-sbAAAAB-uZAAF0AAA0B-zfB-yPAAFIAABgAABiB-2BAAB6B_GPB-5fAAFIB-_ZB--dB-9XAAHkAAAuAADyB_FbB_EdB_DXAAAcAAAuAACiAAEQAAAKB_zfB_KPAAFIB_iRB_VbB_OnAAG6B_QBAAC8B_UFB_TXAAFsAABgAABYB_XBAAC8B_bFB_aXAAFsAABgB_hZB_gdB_fXAAAkAABgAAEUAACqB_ydB_pFB_mbAAAAB_onAABQAACyB_xnB_sbAAG6B_wBB_vZAACkAACqAAAKAACyAAGICABdCAAnB_3bAAG6B__ZB_6RAAG4B_8FAABQB_-BAACkAACSAACqAABiAADyCBcdCAnbCAGFAAAACAkXCAZRCAKZAAAkCAUfCANPAAHiCAPBAAGWCARhAAGSCATnAAG6AABYCAWBAAGWCAYhAAGSAACSCAjhCAcnAAG6CAifCAfBAAB6CAhPAAHiAAAKAABiAADWCAmnAAG6AADGCBBnCA0ZCArhAACmCAzRCAuXAAAkCAwBAACkCAyFAABQAAEqAADWCBAhCA3FAABQCA5BAAB6CA_PCA-fCA9RAAB-AAAmAAEQAAHGAACqCBbXCBQRCBPfCBMhCBHFAAHyCBJBAAB6CBLZAAAkAAB8CBOZAAAkAACqAABiCBahCBZfCBUBAAB6CBYFCBXZAAF0AAAmAAAUAABiAADWAAAeCBwXCBvPCBufCBhFAAFkCBnBCBkRAAEwCBmhAAB6AADWCBtRCBsZCBrhAAB-AAEUAACiAAAgAADyAAGYAAAiCE1FCDmBCCvdCCKhCB3bAAHwCB5lAADCCCBXCB8ZAACiCB-RAAAuCCAVAAImAAAmCCDnAABYCCJVCCIPCCHfAAFIAABiAABgAAAeCCaRCCNZAACiCCPlAADCCCZbCCSVAAGeCCUXAAAuCCYfCCXPAAFOAABgAAFGAACqCCmbCCdnAAG6CClfCCkPCChVAAFICCjlAADCAADWAACyAABiCCsVCCplAADCCCrZAACiAACqCCulAADCAADWCDdXCDInCC_VCC0hAABYCC2bAAAeCC4lAADCCC-fCC7PAABICC9RAAAuAAGIAADyCDBbAAG6CDHPCDEfAABICDGlAADCAADyAAEYCDShCDLVAAImCDRfCDOPAACQCDQlAADCAAGYAABiCDURAAAuCDcPCDbfCDYVAAFICDalAADCAADWAABiAACyCDflAADCCDlVCDkfCDjPAAFIAABgAADyAAAiCEOhCENRCDqVAADECD6bCDtlAADCCD1XCDwdAAGSCD0PCDzfAAB-AADyAAGYCD5fCD4PAAB-AABgAAFGCEGXCD_dCD-ZAAAkAAECCEFPCECfAAB-CEElAADCAADyAAEYCEMdCELnCEKZAACmAAECAAAeAAAcAAAQCEkPCEVfCESVAAFICEUlAADCAAD6CEjXCEYlAADCCEiVCEhdCEcbAAAcCEgRCEfZAAAkAACqAAAQAADyAAD6AAIoCE0fCEnlAADCCEzdCEynCExVCEsbAAG6CEwRCEvZAAG4AACqAAAQAAD6AACCAAHUAABECF3PCFSfCE5VAAFICFLbCFKXCFFRCE-ZAACACFAdAAHiCFCnAABICFEhAAB-AACmCFHlAADCCFJnAABIAAFwAAAsCFRnCFQdCFPXAABIAAAsAAGaAAAYCFmhCFVlAADCCFlVCFYRAADECFeZCFdXCFcdAAHkAADyAAAsCFkbCFjdCFiXAAAcAAAsAADyAAF8AAGOCF2BCF1RCFqlAADCCF0VCFzdCFyXCFvbAAAcCFxZAAAkAACqAAAsAADyAAGOAAHSAACSAAAoCLMDCJpXCHwVCGrRCGOdCF_lAAAiCGBbAAAcCGDBAAC8CGFZAAAkCGHFAAFsCGNPCGMfCGLhAAB-AACqAAEQAAHYCGenCGRbAAAeCGTlAADGCGVBAAC8CGXFAAFsCGdZCGcPCGbfAABIAADyAAHQAAB4CGgBAAC8CGiFAAFsCGqhCGpZCGoPCGnfAAB-AABiAACEAACiAABYCHbPCHGfCGvlAACeCG7bCGynAAAeCG0dAAAcCG6hCG3BAAIeCG5FAAFsAAFQAAA6CHFhCG-BAAIeCHEZCHBdAAFUCHDFAAFsAAFQAAEKAAA6CHIFAAFsCHaBCHNlCHMnAADGAABiCHRbCHQdAAAcAADyCHZZCHYdCHXhCHWnAACmAABiAAA6AADyAAEKAAGoCHpdCHeFAAFsCHonCHnhCHilAAAiCHkbAAAcCHmZAACmAAEKAAA6AACECHvhCHunCHtlAADGAAHQAACEAAA6CJolCI5bCICFCH1dAAAACH3nAAACCH9ZCH8PCH7fAAHeAABiAACECIBPCIAfAAHeAABiAACECIchCIFZAACqCIVPCIOfCIJRAAB-CILdAAFKCINBAAEiAACiCIQBAAEiCIURCITdAADAAACiAAGoCIXBAAEiCIbRCIadAADAAACiAAAKCIwPCInfCImRCIhZAAF2CIjBAAIKCIldAAFKAACiAAA6CIvBCIqZAABMCIudCItRAAGWAAA6AADkAACSCI4RCI3BCI0ZAABMCI2dAAGWAAHMAAHWAAA6CJXdCJWnCJJhCI-FAAAMCJARAADACJGPCJDfAABICJFBAAEiAAGoCJIBAAEiAAAKCJVRCJMFAAAMCJSPCJPfAABICJRZAAAkAADsCJUZAAAkAADsAAA6AAICCJnPCJmfCJjRCJcBAAIKCJeFAAHeCJiZCJhhAAB-AAHcAAB4CJlnAABIAAICAAGgAAEYAADoCKhdCKgnCKBFCJubAAAACJwlAAAMCKAfCJ5hCJ0ZAACmCJ4RCJ3PAAB-AABgAAEKCJ_RCJ-ZCJ9PAAH0AABgAACqAAA6AAH-CKRhCKQfCKPPCKGRAAB-CKOBCKJVAAIeCKLZAACmCKNlAAEiAADoAAAuAABgAAH-CKfBCKeRCKVVAAC8CKdfCKcPCKZZAAH0CKblAAIKAADoAABgAAH-AAA6AAC6AABwCLLlCK-hCK9nCKmBAAEiCKyRCKvbCKqVAADWCKuPCKtfAAB-AAH-AABgCKxVAADWAAAcCK8FCK1bAAACCK7PCK6VCK5fAACeAAH-AAAcAABgAAAuAABwCLKfCLJZCLIPCLFbCLERAAF2AAA6CLHVAACeAAAcAABgAAEsAAH-AAEoCNqFCMjBCL0dCLhXCLSRAAAuCLghCLVnAABYCLXlAAEUCLfPCLaZAACiCLeVCLdbAAAcAAEKAADoAACEAAA6CLznCLkhAABYCLyRCLnZAACiCLtVCLsPCLrfAAH2AAH-AABgCLxfCLwPAAH2AABgAAH-AAA6AABwCMWXCMNnCL8VCL5RAAAuCL7hAABYAAA6CMEPCL_fAABICMBRAAAuCMDhAABYAAA6CMMlCMLbCMIZAAB8CMKhAABYAAHMAAEYAADoCMVPCMUfCMRRAAAuCMThAACQAAA6AABiAACECMilCMhnCMahAABYCMgfCMfPCMeRAAH2AAA6AABgAAH-AABwAAEoCNphCNIfCMpPCMoRAAB-AAAQCM9dCM8XCM1VCM0RCMvlAAAiCMxbAAAcCMzZAAAkAACoAAAQCM7RCM4ZAAAkCM6lAADAAADoAAAQAABgCNHlCNGZCNBbAACqCNFVCNERAADWAAAQAAEYAAGuAAHQCNoXCNZdCNUVCNTRCNOlAAAiCNQbAAAcCNSZAAAkAACoAAAQCNYRCNXlAADAAADoAAAQCNnPCNgVCNfnCNelAADGAADyAABiCNmZCNllCNkbAACqAAGgAADoAAGmAABKAAH-AAB6CNyfCNxPCNwnCNvXAABIAAAsAABQAAAoAAG-CljHCdWTCW1jCR0DCPRVCN6fAAE6CN8lAADoCOgbCN_nAAICCOLZCOCBAAECCOERAAAmCOGPAAAaCOKFCOJXAAAsAABIAAH2COZdCOOFAAGaCOQPAAAaCOWBCOTRAAAQCOVXAAAcAABICOYXAAAcAABICOfhCOcRAAA6COePAAAaAAH0AACmCO6hCOjBAAB6COvFCOmXAAAsCOoRAAA6COqPAAAaCOuZCOtdAAF0AAFKAAF2COxRAAA6COzPAAAaCO5ZCO4XCO3dAAEsAAFAAAAuAAF2CPQZCPHXCO-FAAAsCPEBCPBRAAAQCPDPAAAaAAB-CPGnAABwAABYCPJPAAAaCPPRCPOdCPNnAAGwAABIAAFKAAB-AACqCQbXCPwRCPVFAAAsCPXBAAAQCPrdCPgPCPbbAADQCPdhAAA6CPfnAABwAABYCPiZAAAkCPklAAEoCPmnAABwCPqbCPpfAAE4AACeAAB8CPtnAABwCPvhAAA6AABYCQAPCPznAABwCP1lAAEyCP_hCP4BAAB6CP6FAAAsCP-bCP9dAADQAAAgAAAUAADWCQUhCQDBAAB6CQFFAAAsCQNdCQInAABwCQMbCQLfAAE4AAH2AAAUCQTbCQSlCQRZAACqAACiAAAgAAGeCQalCQXnAABwCQZfAADMAAB-AADWCRNRCQwPCQlbCQgZAAAwCQinAAG2CQklAAEyAADGCQnlAAEyCQvnCQqhAAA6CQudCQtZAAGwAACqAAAcAAAeCREnCQzFAABQCQ1BAAAQCQ9dCQ4hAAA6CQ8fCQ7lAADMAAEqAACQCRDlCRCbCRBZAAEKAACiAAAcAAAiCRMlCRLbCRIZAAEKCRKfAADMAABIAAAeAADGCRplCRebCRRPAAEyCRTfAADMCRdhCRWBAAB6CRcFCRZZAACqCRbdAAHOAAAkAAAuAAB-CRonCRhFAABQCRndCRmBCRlZAACkAAAmAAAuAAAcAAAeCRzdCRynCRxhCRuBAAB6CRwFAABQAAAuAADWAADGAAAiCTcVCR3lAADoCShbCR6nAAICCSKhCR9fAAE6CR_PAAAaCSBRAAA6CSJXCSEdAAAcCSIBCSHFAAC6AABSAAE8AABICSgBCSVdCSUFCSPRAAGeCSRPAAAaCSTfAAE6AAB-AABSCSXPAAAaCSZfAAE6CSfXCSeRCSdFAAAuAABSAAB-AABIAABACS_hCSkfAAE6CSmRAAA6CS0XCSzFCSqBAAC6CSwZCStdAAEsCSvPAAAaAAE8CSyPAAAaAAF2AABSCS-BCS3PAAAaCS9ZCS8FCS7dAACiAAFKAABSAAF2AAGECTRBCTCPAAAaCTEfAAE6CTQZCTLXCTKRCTJFAAAuAABSAAB-CTPdCTOFAACiAABSAAFKAACqCTbdCTanCTVPAAAaCTXXAABwCTZfAAE6AACMAABAAAEWCVabCT5PCTgnAAG2CTilAAEyCTshCTrXCTmZAAE2CTodAADQCTqRAAA6AAIcAADGCTwdCTvXAADQAADGCT4BCT3RCT2XCT1ZAAAwAACmAAAiAADWAABACUffCT8lAADMCUQXCT_dAAE4CUHhCUCZAAA4CUGBCUFFAAC6AABSAAC-CUPBCUKnAABwCUORCUNFAAAuAABSAADWAAEWCUURCUTnAAGyAADGCUedCUdBCUcFCUZZAAB4CUbhAAIkAADWAABSAAGEAAAiCU9XCUwRCUnZCUkdAAAkCUmlAAEKAACeCUvFCUqBAAAuCUudCUtlAAEoAACeAAC-AABSCU8lCU7hCU0dAAEoCU6FCU3BAAC6CU5ZAACqAAC-AABSAAB-AACeCVZlCVKhCVBRAAA6CVJBCVIFCVFZAACqCVHdAAEUAAAkAABSAAGECVYBCVRZCVQFCVPRAAEKAAB-AABSCVXdCVWFCVVRAAFQAAB-AABSAAFUAACMAACeCWCXCVrRCVehAAA6CVgnAABwCVqBCVnlCVkdAAEoCVmFAAAuAABSCVpFAAAuAABSAABACV3lCVunAABwCV0BCVxPAAEyCVzfAADMAAIOCV2dAAEoAAE0CWBhCWAZCV7dAAEsCV_BCV-FAAC6AABSAAE0AAAmAADWCWcRCWTlCWGPAAEyCWSnCWRdCWQFCWLBAAFQCWNhAAA6CWPfAADMAACMAABSAAAcAAAeCWbnCWadCWXhAAA6CWZZAAGwAACqAAAcAAAeCW0BCWrlCWqnCWpdCWoFCWjhAABYCWlPAAEyCWnZAACiAAAmAABSAAAcAAAeCWzdCWynCWxZCWwhAACmAADWAAAmAAAeAAAcAAGECaJDCaInCYPFCXQbCW7VAAAYCW9PAAAqCXLZCXARAAB0CXIhCXDBAABYCXFfAAA4CXHlAACqAACeCXKfAAGyAAB-CXNXAAAsCXPfAAGyAAByCXwhCXTBAABYCXhVCXWlAAFwCXYfAAIwCXgdCXbRAAHqCXdPAAAaCXfXAAAsAAByAADICXtdCXkRAAHqCXqPCXnfAABOCXpZAACmAAAmCXsZAACmAAAmCXvXAAAsAAAcCYClCXzVAAFwCX_dCX2PAAIsCX8RCX5XAAAsCX7fAADMAAByCX-XAAAsAAIMCYBXAAAsAAAcCYOdCYHRCYGZAAH6AACqCYNVCYKPAAAaCYMfAAIwAAB-AADWAADICZnhCYsbCYbPCYUfAAGyCYWRAAHoCYYXAADeCYaBAAHuAAAuCYdfAAGyCYrXCYgVAAAeCYiBAABuCYqlCYlZAACqCYpRCYodAADAAACiAAGsAACeAAByCZABCY3VCYwlAAD6CYyfAAFiCY0XAABuCY2PAAAaAAByCY5XAABuCY_dCY8RAAAQCY-ZAACmAAAmAAAcCZYdCZPRCZMlCZFVAADWCZHPAAC0CZJXAADACZLfAADMAAByCZOZAACmAAHICZXXCZSZAACmCZWlCZVVAAAiAAAmAAHIAAAuCZmlCZfVCZcRAADWCZeXAADGAAAuCZlRCZiPAAC0CZkfAADMAAGqAAGeAADICaHBCZqRAAAQCaGXCZ3VCZubAAAeCZwlAADGCZyPAAAaCZ2ZCZ1dAADKAADIAACqCZ9bCZ6PAADeCZ8fAAGyAAB-CaFlCaEdCaBfAADMCaDZAADKAAAmAADUAADWAAIMAACOAABWCb7BCb6FCbNdCayRCadbCaQPAAFMCaSVAAGeCaUZAAB4CaafCaXhAAIkCaZnAAGyAABWCacXAAAuAAByCarlCagVAAAgCaiPAAIqCakXAAAuCaqnCanhAABYCapfAADMAAByAAAeCaxnCauZAACiCawhAABYAACqAABWCa2hCa1nAABYAABWCbMXCbDbCbCnCa7VAAAcCa9PAADQCa_ZAAB4CbBfAAGyAAB-AABWCbJVCbGlAAAiCbIZAACiAACqCbLZAACiAAAmAAIMCb5nCbmXCbdbCbSVAAAeCbUfAAGyCbWRAAAuCbYhAABYCbclCbbPAADeAAB-AADICbfhAABYCbllCbiVAADGCbkRAAAuAADUAADICbohAABYCb4RCbvbCbsfAAGyCbuZAAB8AADSCb3lCbyfAADMCb2PCb1VAAAaAAAcAAByAADIAAIMAABWAABSCdVhCcwRCcXZCcKbCcJnCcCPAAAwCcEVAAAmCcGfAAA4CcIXAAA0AAByAABWCcOdCcNnAACmAABWCcWlCcRVAADWCcTPAAC0CcVfAADMAAGqAADICcvnCcklCcbPAAC0CcdVAADWCcjdCcgfAADMCciXAADAAAByAAC-CcubCctdCcoPAAHoCcqfAAGyCcsVAAHmAACeAAC-AACoAABWCdIdCdHXCdGnCc7bCc2PAADQCc4VAAAcCc6fAAGyAAEwCdDlCc-VAAAiCdAfAADMCdCZAACmAAAmCdFZAACmAACoAABWAAGECdUlCdTZCdMfAADMCdSPCdPVAAAaCdRbAACqAAE0AAEwAAC-AADIAAB6Ci8dCi7XCf-RCd9VCdcbAAAcCdelAAAiCdgZAAAkCdwBCdjFAAAuCdlPAAAaCdvDCdqfCdphAAEIAACqCdujCdthAAB6AACqAABKAABSCd8hCdzfAAEICd1PAAAaCd7DCd6FCd5jAAHyAABKAAEMAAEOAACqCe3PCeAbAADQCeilCeDhAAC0CePBCeGFAAAuCeIfAADMCeODCeLjAADgCeNZAAAkAADsAABSCebnCeSfAABICeUZAAAkCeaDCeZFCeYjAABQAADsAAEAAAECCehDCegjCefFAAHOAABYAABWAABACekZAAAkCeuBCetjCeoFAAAuCesDCerhAAB6AACqAABSAADoCe2DCe1jCe0FCezhAAHyAACqAAEAAADoAAECCflfCfObCe7hAAEGCfFBCe-FAAAuCfEDCfBjAADmCfDnAAGyAABWAABSCfHnAAGyCfNDCfMFCfLjAAFyAABWAABYAABACfQlAADMCfSZAAAkCfcBCfbjCfWFAAAuCfaDCfZhAAB6AACqAABSAADoCfkDCfjjCfiFCfhhAAHyAACqAAEAAADoAAECCf9nCfoZAAAkCf8lCfzFCfsBAAAuCfyjCfvDAABQCfxhAADAAABEAABKCf1hAADACf7BCf6jCf5DAADgAABSAABKAAD2AACeAAA-ChenCgvVCgCbAAAcCgElAAAiCgahCgHZAACmCgRBCgKFAABYCgMPAAAaCgQjCgPDAAB6AABSAAEKCgTPAAAaCgZjCgYDCgXFAABQAAEEAAAQAAEKCgujCgdPAAAaCgtfCgmDCghFAABQCglBCgkZAACkAACqAAEECgsBCgrFCgqZAACiAACqAABSAAAQAAB-AAA6ChFhCgyZAACmChEbCg1PAADQCg3fAAGyChDjCg-FCg7BAABYCg9DAABQAAAQChCBChBDAAB6AABSAAEEAABKAAAmChdlChIfAADMChcPChLbAADQChbjChUDChPFAABQChTBChSZAACkAAAmAAEEChaBChZFChYZAACiAAAmAABSAAAQAAA6AAB-AADWCi6hCiVFCiCfChvVChkBAAIgChmlAAAiChobAAAcChqZAAHgChuDChtjAAFuAABWAAAQCh3bChyBAAIkCh2jCh1DAAFyAAAQAABWCiBjCh8BCh7ZAACiAAAmCiADCh_ZAAF0AAAmAAAQAABWCiUPCiFVAAAaCiTjCiMBCiJZAACiCiLbAADQAAAmCiSDCiPZAAF0CiRbAADQAAAmAAAQAABWAAA-CilbCiYPAADQCikfCijDCicZAAA4CieVAAAcCiijCihBAAB6AAEEAABWAABSAAA-CizVCiyDCipPAAAaCixfCislAAAiCiwBCivjAAB6AABWAAEEAAA-AABSCi5DCi4BCi3jAAB6AABWAAAUAAAYAAFqAAB2CkoRCj_VCjIhCjBfAAEICjDPAAAaCjHXCjGlAADWAADwAAB2Cj-XCjhnCjMbAAAeCjOlAADGCjaBCjRPAAAaCjZjCjUFAAAuCjYfCjXDAADuAABSAADwAADICjgFCjfDCjejAABQAADIAAEWAAEUCjxBCjwjCjtfCjmDAADuCjsZCjpPAAAaCjrFAAAuAABSAACmCjvPAAAaAAA-AABWCj9ZCj0PAAAaCj8fCj7DCj6FCj5jAAFuAABWAABYAABAAAA-AACmAAB2CknlCkmbCkDfAADMCkPPCkGZAAAwCkIhAAC0CkOjCkNXCkMnAADeAACmAAB2AADSCklXCkknCkTZAAA0CkjhCkcFCkXBAAAuCkbDCkajAABQAABKAAC-CkiBCkhDCkgjAAB6AABKAABSAACiAADiAAA-AAB2AADcAADqCliZClDlClCXCk3nCk0bCkvfAADMCkxPAADeCkzhAACqAAB-Ck2VAADGAADcClBhCk6fAADMClAPCk9VAAAaCk_bAACqAADcAAA-AAFqAAB2ClhVClghClfjClUBClRfClQXClLFAAIgClNbAAA4ClPDAAB6AABSAAB2ClTPAAAaAADwCleFClXPAAAaCldfClcDClbXAAFuAAB2AAAQAADwAAEEAADIAADYAADqAADaCs3TCp-jCoBDCmoXClpFAAAsCmHBCl8dCltlAAEoClvnAABwClxhAAB6ClzRAAAQCl7VCl6PCl3ZAADKCl5bAAAcAACqAACyAADWCl-hAAB6CmAnAABwCmCRAAAQCmGPCmFfAABKAABiAACyCmTdCmKnAABwCmShCmNRAAA6CmRPCmQfAABKAABiAAAKAABYCmVnAABwCmnhCmYRAAA6CmmZCmfVCmefCmdPAABKAAAKAABiCmlPCmkbCmjfAABKAABiAAAUAAAKAACiAABYCnSRCnDVCmslAADoCmuhAAA6Cm6nCmxbAAICCm5ZCm0dAAGwCm4fCm3PAABKAABgAADyAACqCnCfCm9BAAAQCnBFCnAPAABKAABgAABYAABiCnHfCnGPAABKAABgCnRlCnQnCnLFAABQCnNhAAA6CnPBAAAQAACSAABiAAFGCngVCnfPCnWfAABKCnehCndnCnaFAABQCncBAAB6AAAuAABiAAFSAABgCnydCntnCnkFAABQCnsBCnnhAAB6CnrfCnqPAABKAABgAAFSAAAuCnxfCnwPAABKAABgAABiCoAlCn_bCn-PCn9ZCn4BAACoCn6fAABKCn8hAACqAAFSAAAkAABgAAAcAAAiCpHXComdCoFnAABwCoVhCoIlAAEoCoUfCoLZAAEsCoTFCoOBAAC6CoQRAAA6CoSPAABKAAAOAABSAABiColBCoYlAAEoCokFCobRAAAuCojVCoiPCofZAACiCohbAAAcAACqAACyAADWAABSAABACoonAABwCo6BCo5fCosPAABKCowRCovFAAAuAABSCo4hCo1VCo0FAAC6AABSCo3FAAC6AABSAACyAABiCpGhCo9RAAA6CpFFCpEZCpDfCpCPAABKAAAOAABiAAC-AABSAABACp9PCpKfAABKCpklCpVhCpORAAA6CpUnCpTBCpSFAABYAABSAAGEAABiCpjBCpiRCphFCpadAAFQCpcVAADoCpgZCpfbAAEKAAAcAADkAABSAAFSAABkCp8VCpvhCpuFCptnCpqBAABYCpsRAAA6AAGEAABiAABSCp7BCp6dCp5FCp0ZAACiCp4bCp3RAAGeAAFSAACqAABSAADyAABkAAFGAABgCrsDCrrfCqePCqdnCqEFAABOCqWhCqHBAABECqNdCqKXAABICqMRAAB-AAAuCqPRAAB-CqTVCqSXAABIAAAuCqVXAABIAAAuCqYXAABICqcRCqbBAAAQAACOAAIMAABWCrqXCrFdCqiFAAAsCqwBCqlRAAAQCqvhCqsVCqplAAAiCqrnAABuAABWCqunAABuAABWAADOCrERCq7VCq6nCq1bAAAcCq3lAAAiCq5ZAAAkAAHIAABWCq9ZAAAkCrDbCrChCrBlAADAAAFaAACOAAHGAAAKCrVRCrIFAAAsCrKBAAAQCrUZCrTlCrSnCrPVAADGCrRbAAA0AAEYAABWAADIAACiCrphCreVCrdnCraFAAAsCrcBAABuAAAKAABWCrolCrhFAAAsCrnBCrmZCrlbAACqAAEYAACsAAAKAADIAADOAABgAABCCs2fCsDPCsCnCr5hCryRAAB-Cr0XAABICr4BCr3FAABYAABSAAGECsBBCsAFCr9RAAH2Cr_XAABIAAIMAABSAAB6AABWCs1FCsaBCsPdCsOXCsJRAAAuCsNhCsMnAABYAABWAADOAABgCsZXCsSRAAAuCsYhCsXlCsWnAABYAABWAADIAADOAABgCs0hCszRCsodCsnXCsglAADACsiZAAAkCsmbCslVAAAcAAFaAACoAABgCsylCsxnCssVAADWCswbCsvZAACqAAC-AAEYAABWAADIAAAOAAB6AABSAABCCvNfCvMPCvLXCtqdCtTRCs-lAAFKCtAnAABICtKFCtDBAAAuCtFhAAB-CtJDCtIjAAFkAABWAABACtMhAAB-CtSBCtRjCtQDAAEwAABSAABWAABYCtVnAABICtphCtgFCtZBAACQCtblAAFKCtfjCteDAAFkAAAQAABWCtoDCtjlAAFKCtnjCtmBAAB6AAEEAABWAABSAAFqCusRCuBVCtunAABICtwhAAB-Ct4BCt3jCt0DAAEwCt2FAAAuAABSAABWCuAZCt_DCt-FCt9jAAFkAABWAABYAABAAACmCuVFCuEBAAAuCuQjCuHDAAFkCuJhAAB-CuPlCuOZCuNbAAF2AADcAAC-AADqCuUlCuTnAABIAABWAADICurDCuijCuZBAAEwCuhZCuchAAB-CuglCufbAAF2AADcAADqAACiCuqlCupbCumZAAF2CuohAAB-AADSAADcAADIAABSCvAVCuvnAABICu_ZCu-hCu9jCu4BCu1FAACQCu3DAAB6AABSCu8DCu7FAAFkAAEEAAAQAABWAAFqAADaCvKZCvJlCvIbCvFhAACqCvHnAABIAAFqAADcAADqAADaAAB2AAASCxbPCxajCwbDCwanCv5dCvUFAABQCv4XCvlVCvYlAAAiCvabAAAcCvgBCvdZAACkCvfhAAB6AACqCvkZCvjRAAAkAAEEAAEQCvvBCvoZAACkCvqhAAB6CvuRCvtlAADgAACaAACWCv3hCvyZAACmCv2RCv1lAADAAACaAAEEAACSAAB2CwZlCwQRCwBVCv-hAADWCwAXAADGAAB2CwDFAABQCwPbCwKZCwHBAACoCwJXAAA0AAB2CwOBCwNhAAB6AADkAACiAADcCwYZCwXhCwUBAAB6CwWFAABQAAEEAACWAADaAADyAABiCxZFCw2BCwndCwmXCwhRAAAuCwlhCwknAABYAABiAACWAAB2CwxRCwuVCwtnCwsXAAAuAAB2AABiCwwXAAAuAAB2Cw1hCw0nAABYAABiAACWCxYhCxXRCxGVCxFXCw8lAADWCxAbCw_nAAAeAABiCxEZCxDdAAAkAADyAAESAAB2CxWXCxPdCxKZAAAkCxObCxNlAADAAACaAAECCxVlCxUbCxTZAACqAAC-AADcAACaAAB2AAAQAABkAABSAABCAAASDJKlC9BVC54bCzVXCxinAAAeCxkdAAAcCychCxnRAADWCyBTCxqjAADoCx6DCxtBAAD6CxvFAAAsCx3PCx2JCxzHAAASCx1ZAACqAACiAABWCx5ZAACqAACiCyAFCx9BAAEqCx_ZAACqAACkAABQCyDZAACqCyNPCyMJCyLjCyIHAAFaCyKfAACeAABiAAGwAADaCybHCyaJCyZfCyWDCyTBAABkCyVFAAGMAACiCyYjAABCAAGwAAH0AADaAACsCzUZCyfRAAAmCy_TCyijAADoCyyDCyrfCyqJCynHAACaCypPAACeAACyAABWCyxHCyuFAAAsCywBAAECAABYAABiCy-JCy5fCy2HAACaCy4PAACeAACyCy9HCy8PAAASAAB-AABiAABWCzTJCzIPCzHjCzEHAAFaCzGfAACeAABiAAA6CzSHCzRfCzODCzNjAABCAAA6CzQjAABCAAA6AAB-AACyAAFqAACmC1_TC0aRCzZjAADoCz9DCzqFCzdnAAAYCzfdAAGaCzlfCzihAADWCzkZAAAmAACmCznhAADWCzpZAAAmAACmCzshAADWCzuBAAAQCz2fCzxPAACeCz1JCz0HAACaAABgAACOCz8HCz7JCz6PAAASAACQAACOAACSCz_hAADWC0JFC0IBC0DdAAAgC0FnAAAUC0HZAAAmAACmAAB6C0ZJC0UfC0NZAAAmC0TnC0QHAACaC0SPAACeAABgAABQC0YHC0XPAAASAAFkAAG-AABSC0cjAADoC08fC0tDC0gPAACeC0sHC0jJAACaC0nFC0mnAAAYAABWC0rhC0qBAAD6AAAuAAIMAABgC0zJC0wPAACeC0yHAACaAABgC07hC06FC05BC04nAABYAABWAAGEAABSAAIMC1ohC1NDC1EnC1BFAAAYC1DBAAD6AAAuC1MPC1HBAAD6C1LHC1KJAAASAABWAABiAABIC1hFC1aBC1RZAACqC1TnAABYC1ZPC1YHC1XJAAASAABWAABiAABIC1gHC1fJC1ePAAASAAEwAAGEAAIEC1nPC1mHC1lJAAASAABSAAG-AAFkC1-PC15DC1yFC1tnAAAYC1xHC1wJAAASAABWAABiC14BC13HC12JAAASAAIMAAFSAAAuC19JC18HAAASAAFSAAIMAAB-C4BRC3APC2DfAACeC2FhAADWC2bBC2QFC2JdAAAgC2LnAAAUC2PjC2OZAAAmAACmAABwC2UjC2TDAAEaAAAsC2aHC2ZDC2YJAAAOAAB2AAAsAAH-C2zjC2uDC2nFC2gdAAHOC2inAABQC2mHC2lJAAFaAAB2AABiC2tHC2qZAAAmC2sJAAFaAAB2AACSC2yHC2xJAAFaAAB2AAIoC2_DC2-HC29FC28JC25dAAH8C27ZAAAmAAEsAAB2AAC6AAH-AAB6C3ChAADWC3aBC3PFC3GdAAAgC3InAAAUC3OjC3NfC3MZAAAmAACmAABIAABwC3ZDC3SjAAEaC3YfC3XHC3WJAAIYAAB2AABgAABKAAAsC32fC3njC3iDC3hHC3gJAABCAAB2AABgC3mHC3lJAABCAAB2AABgC31FC30nC3rZAAAmC3zdC3yHC3xDC3wJAABqAAB2AAB6AABgAAEsAABwAAC6C4AHC3_DC3-jC39FC38nAABQAABIAACQAABKAABEAABgC53JC4-PC4FfAACeC4njC4UDC4JHAAFaC4ThC4MBAAB6C4SFC4PZAACqC4RdAAHOAAAkAAAuAAFSC4mBC4lFC4eZC4ZdAAB4C4bHAAFaC4dhAACqAAFSC4gHAAFaC4khC4jdAAEUAAAkAAFSAAAsAAAQC49hC4yBC4xnC4sFAABYC4wDC4vHAAIAAAH-AAAsAABwC48DC47HC46FC43dAAH8C45ZAACqAAAkAAAuAAH-AAAQAAA6C52HC5ffC5MDC5DjAABCC5LhC5GBAABkC5KFC5JnAABqAABwAAAuAAA6C5eFC5dBC5WZC5RdAAB4C5ThAACqC5VjAABCAAA6C5YjAABCC5cdC5bhAAEUAAA6AAAkAAAQAAAsC51hC50nC5rBC5kFAABYC5qDC5nZAACqC5pjAAB6AABKAAAsC5zDC5uZAACqC5yFC5xjAABQAABKAAAuAAAQAABIAAB-AABgAAB2C9AnC57XAADGC8_dC7QFC6pRC6ABAAAgC6UDC6DTAAFwC6FjAABQC6NfC6IPAACeC6MHC6LJAABqAAB2AABgC6THC6SJC6RPAAIaAABKAAB2AAH-C6WhAADWC6YZAAIcC6oJC6jHC6ijC6dPAAFaC6fTAADoC6hfAABCAABEAAB6C6nfC6mPAACeAABgAAA4AABMC6zDC6sjAABQC6uTAAFwC6yhC6xZAACmAABoAAA6C65BC62hAABYC64ZAACiAABoC7PJC7EHC7DTC6-jAADoC7APAAASC7CfAACaAAEwAAAQC7IfC7HPAACeAABgC7OjC7NhC7MZAACmAABoAAFSAAIEAAGEC8URC7vTC7UjAADoC7WhAADWC7qJC7dfC7aHAACaC7cPAACeAABgC7lBC7gDAAAQC7kHC7jPAAASAAFkAAG-C7pHC7oPAAASAACQAACSC7uBC7tDAAAQAABSAACOC7_PC7yZAAIcC7-JC71fAACeC77HC76BC75DAAAOAAAsAABmC79hAADWAAA4AAB2C8TDC8ChAADWC8MBC8FjAAEaC8LHC8KJC8JfAAIYAABKAAB2AABgC8SJC8RHC8QZAAIcAABmAABgAAB2AAAsC8-BC81TC8YjAADoC8ohC8bDAAD6C8nJC8iHC8fPAAASC8hZAACmAABoC8mPC8lZAACmAABoAABgAABSC80JC8vHC8sPAAASC8ufAACaAAB-C8zfC8yPAACeAABgAAFSAAIMC89DC88ZC85hAACmC87jAACkAAA6AABoAAAsAAAuAAAWAAAEDF5bDAaTDAZXC-2RC9PjC9IdAAEoC9KhAAA6C9MnAABwC9OZAAEKAACmC93DC9SFAAAsC9UBAAAQC9ghC9XZAACqC9dfC9aPAAB-C9cdAADAAACiC9fdAADAAACiC9sfC9rnC9kZAAA0C9qJC9nPAABIC9pHAABsAAAaAACOAABYC92nC9vZAAA0C91HC90JC9zPAAASAAFmAACOAACSAABYC-ffC-MhC97PAAB-C99ZAACqC-HFC-ABAAAuC-CdAADAC-GJC-FHAACWAAAaAAC-C-LJC-KHAACWAAAaAABSC-anC-PZAAA0C-ZBC-SPAABIC-UFAAAuC-YJC-XHAABsAAAaAABSAAB6C-eBC-dFAAAuAABQAAB6C-vFC-iBAAAuC-uhC-lZAACqC-ndAADAC-tHC-sJC-rPAAASAAGiAAC-AAGmAAB6C-1JC-0HC-zPAAASAAHCAAG-AABSDAGhC_nBC_UdC-7FAAEUC-9DAAEmC-_jAAEoC_LfC_CPAAFKC_KnC_FZAACmC_JHC_IJAABsAABSAAAaAABQC_TnC_SHC_RJC_QPAAASAAHCAABSAAG-AABQC_knC_XDAABuC_ZFAABYC_hPC_gJC_dHAAASC_fZAACqAAEkAABSC_jZAACqAAEkC_mZAACqAAEkC_xjC_qdAAEoC_wFC_tDAAAsC_vZAACqAAEkAACuC_1DC_0FAAAsAACuC__fC_-nC_5PAABIC_9HC_8JAABsAAC8AAAaAAC4DAFPDAEJDADHAAASAADuAAC8AAEwDAYnDAJjAABwDARfDAQJDANPAABIDAPHAABsAAAaAADEDAXPDAWHDAVJAAASAADEAAEIAAB-AACwAACYDF4JDDtjDCUDDBXHDA4BDAhfAABCDAjhAAB6DAlZAACoDAtPDAoRAAAODAsXDArnAACIAACwAACYDA3dDA2nDAxFAABQDA1RDA0XAADgAACYAAB-AAFoAAFeDBCFDA7fAABCDBBXDA-PAACKDBAnAABQAAFoAACYDBWRDBNhDBGPAADODBMXDBJZAACqDBLdAADAAACiAACYDBPfAABCDBVPDBUXDBTnAACIAABYAACYAAFmAACuDBvhDBaBAAB6DBuPDBtXDBmRDBffAAB-DBhZAACqDBjFAAHyDBldAADAAACiDBsFDBpdAAHODBrZAACqAAEkAACuAACYAAAaDCTPDCAfDB_XDB0FAAFkDB8RDB3ZAAF2DB5BAAEwDB7dAAFKAACiDB-nAABIAACwAACYDCSRDCJFDCEdAAHODCIZDCHnAABQAABiAADkDCRBDCMZAACoDCQdDCPXAADgAACYAADkAACSAAEIAAAaDDsFDDPBDCsZDCZdAAB4DCbnAAB8DCjfDCehAACqDCiRDChXAAAuAACYAACwDCrPDCmhAACqDCqRDCpXAAAuAACYAACwAAFoDDOXDC9hDC4PDCxfAACQDCzHAAIiDC1RAAAuDC3dAAEUAAEkDC6RAAAuDC8dAAEUAAEkDC_RAAAuDDHfDDGnDDDPAABIDDFHAABCAAAaAACwDDNPDDMHDDLnAACIAACwAAEIAAB-AACYDDZhDDSZAACqDDYdDDXXDDWRAADAAAAQAACYAAGQDDjfDDinDDhXDDePAABIDDgHAABCAAAaAACYAAFgDDrHDDqnDDpPDDoXAACIAACYAABEAAFgAAFiAAFcDErhDEqnDENFDDyBAABYDD0ZAACqDEMXDEBfDD4PAABIDEAHDD7DAABqDD_RDD-dAADAAAGQAAAQAAAaDELHDEGDDEFPAACKAABKDEKRDEJdAADAAAGQAAAQAAE6AACYDEpXDEQZAACqDEoDDEdPDEUfAABIDEYBDEXHAACGAAE6DEcRDEbdAADAAACiAACuDEnHDEiBDEhfAABkAABKDEmRDEldAADAAACiAACuAAAaAAFcAACYAAG0DF3nDFWfDFFFDE2ZDExBAAB8DE1RDE0XAAA0AACYAAA6DFEdDFDXDE6PAABIDFCHDE9DAABqDFBBDFARAAAuAAA6AAB6AAAaAACYAAHKDFVXDFURDFJZAAA0DFTdDFMPAABIDFSBDFRDDFQHAAGAAAAaAAFcAAHaAAHKAAA6AACYDF2HDFtFDFgZDFbBAAB8DFfRDFeXAAA0AACYAAA6DFsdDFrPDFqRDFpXDFmBAAAuDFoDAACKAAB6AACYAAA6AABKAAHKDF1BDF0DDFzRDFyPAAAOAABKAAA6AAFcAAHaAAE6AAG0AAD0DJJnDJIdDJHXDHoTDF_jAABwDGtRDGChAADADGUfDGFPAABIDGHZAAAkDGPBDGKDAAAQDGOJDGNHAABsAAAaAAA8DGTFDGSDAAAsAAB6AABmDGiBDGXZAAAkDGhHDGgJDGbDAAAQDGdFAAAuDGfPAAASAAHCAAA8AAA4DGmFDGlDAAAsAAB6DGsHDGrJDGqPAAASAAFmAACOAACSDHNBDG-hDGxDAABuDGzFAABYDG7PDG2fAABIDG6HDG5JAAASAABSAAG-DG9ZAACmAAAmDHGfDHBPAABIDHFJDHEHAABsAAAaAADEDHMHDHLJDHKPAAASAAB-AADEAAEIDHZPDHQfAABIDHUDDHTFAAAsAACuDHYHDHXJAAASAAC8AADuDHnHDHiJDHhFDHeDAAAsDHgfAABsAAEwAACuDHmDDHlFAAAsAACuAAC8AAAaDISFDIHRDHsBAAAuDH6PDHvfAABIDHxhAADADH3DDH0jAABQDH2ZAAAkAADsDH5ZAAAkAAECDIEDDH9jAABQDIDHDICJDIBfAABqAABKAAD0AAAaDIGZAAAkAAECDIRZDIKhAACmDIQjDINDAABQDIPBAACiAAAQAAA6AAAmDIwRDIhPDIWfAABIDIYZAAAkDIgBDIfDDIcjAADgDIehAADAAADsAAFcAABmDIjZAAAkDIvBDIuDDInjAADgDItHDIsJDIrfAAGAAABKAAD0AAAaAAFcAABmDJGBDJFZDI-PDI1fAABIDI3hAACmDI9HDI8JDI7jAACIAAA6AAD0AAEIDJEDDJBjAACkDJDhAACmAAA6AAFcAAAmAACuAACYAAAWAAAEDSOdDSNnDOMXDLfFDKETDJRDAAAsDJdBDJUZAACiDJWhAABYDJcbDJZVAAAcDJbRAAAuAADWAACqDJfjAABwDKDJDJufDJthDJkZAACmDJsbDJnVAAAcDJpHAABsDJrPAABIAAAaAACoAAB6DJ6RDJxZAAAkDJ5bDJ0VAAAcDJ4HDJ3PAAASAACeAADMAACoDKCVDJ9bAAAcDKBZDKAhAACmAAB6AACoAAEaAADCDK8VDKHbAAAcDKTZDKKhAACmDKMRAAAkDKSjDKPDAABQDKRBAACiAAAQAAA6DKpjDKohDKXDAABQDKZBAABYDKhPDKgJDKdHAACIDKffAABIAADMAABMDKnJDKmHDKlfAABCAAEOAAGUAABMAACqDK7RDKsBAAAuDK6DDK5JDK0HDKxfAABqDKzPAACKAABKDK4PDK3fAABIAADMAAEyAADCAACoAAEKDLejDLXhDLABAABYDLCDAABQDLWJDLNPDLMRDLHZAAAkDLJHAACIDLLfAABIAADMAAAQDLPZAACmDLVbDLUHDLTfAABCAACeAAAaAAECAAD0DLdRDLaBAAAuDLcDAABQAAD6AADWAADoDNfVDLibAAAcDMQZDL3jDLmTAABwDLohAACmDLqRAAAkDL2JDLxHDLuPAACIDLwfAABCAAB-DL1PDL0fAABIAADMAAC0AAFCDL5hAACmDMPJDMEfDL9RAAAkDMDTDMCBDMBDAADKAACgAACcAAA6DMOHDMNDDMIRAAAkDMMTDMLBAADKAACcAAA6AACgAADMAADCDNeBDM3jDMUTAABwDMgPDMXfAABIDMfHDMaJAACIDMeDDMdhAAB6AACqAABSAADMDMwHDMpJDMkfAABCDMoDDMnhAAB6AACqAAGCDMvRDMuDDMthAAB6AACqAABSAAA2DM2RDM1DDM0hAAB6AACqAAAoAAAwDNHTDNGJDM_HDM-DDM9hAABuAACqAACgDNFfDNEDDNDhAABuAACqAACgAADMAADCDNdRDNSPDNLfAABIDNRHDNQJDNPDAAAOAACgAADCAADMDNcHDNbJDNaDDNZfDNYhAABkAACqAABKAACgAADCAAEyAAEKAABmDN9TDNijAABwDN8DDN3hDNmBAABuDNoZAACmDNwPDNrfAABIDNvHDNuJAAASAADCAADMDN2HDN1JDN0fAABsAACeAADCAAAaDN7RDN6BAAAQAACcAADWAACgDOLjDOKJDOFPDOCfAABIDOEHAACIAADMDOJHDOIfAABCAACeAAAaAAD0AADoDQcFDQbVDPUbDOxTDOSDAAAYDOYBDOVRAAAUDOXhAABYAAFWDOshDObRAAHmDOjfDOiJDOfHAAIQDOhPAAIOAABgAAGEDOljAAICDOrJDOqHDOpPAAASAAEwAADMAADCDOwRDOvjAAICAAB6AAFWDO3BDO0RAAAUDO2hAABYAAFWDPHhDPGjDO_PDO8RAAHmDO-DAABQAAAQDPFJDPCDAABQDPERAAHmAAAQAAB2AAIWDPTRDPOfDPNjDPMDAABQAAGGAAIWDPSjDPRDAABQAAGGAAIWAAFWDP0ZDPXhAACmDPzRDPsTDPbDAAH6DPjfDPePAAH0DPgjAAGwDPiBAACiAAB6DPlBAACiDPrJDPqHDPpPAAASAAFEAADMAAEiDPyjDPvBAACiDPxDAABQAAGGAAIWAAFWDQaRDQZhDQMjDP5DAABQDQDPDP8fAAB-DQCHDP_JAADODQBBAABYAABMAADMDQFTAAA6DQLHDQKJDQJfAABCAAFEAAB2AABgDQYTDQTfDQQDAAHqDQSBAABYAACoDQVBAABYDQXDAAHqAACoAAIWAACqAABoAACYDSMVDRbhDRETDQnjDQiRAAA6DQkbAAICDQmZAACmAABoDQ7fDQwRDQvJDQsHAACWDQuPAAB-AABgAADCDQ6JDQ5BDQ4DDQ1HAABkDQ3PAABEAABgAACgAAAuAADCDRDDDRCPDRBHDRAJAAASAADCAADMAAFEAACgDRaDDRZjDRIBAAB6DRYRDRPPDRMZAACmDRObAAHmAABmDRXJDRWHDRTZAACmDRVbAAHmAABmAABgAAB2AAAuAAIWAAAsDSLBDSKRDRxTDRgDAAAQDRwjDRpfDRkPAABKDRoHDRnJAABCAABSAABgDRvPDRsZAAGwDRubAAICAACqAAFEAACgDR_PDR-jDR9DDR2fAAEwDR4ZAACkDR8HDR7JAAAOAAB2AADMAAAsAAIWDSJjDSIDDSHHDSGJDSFfAABCAAFEAAB2AABgAAAsAAIWAAFWAACcAACYAAAIAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1455
