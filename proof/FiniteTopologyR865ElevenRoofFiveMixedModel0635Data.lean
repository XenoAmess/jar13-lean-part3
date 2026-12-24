module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0635

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1344, 1408, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [72], [65], [66], [132], [136], [257], [258], [513], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278540, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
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
  .edge ⟨26192, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨22656, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22787, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨121088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2185, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨118794, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26757, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1628, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨99589, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190640, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1157, ⟨[(0,6), (3,6), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨984400, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨197936, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166096, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨20581, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307200, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨20489, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297100, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨294917, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨99689, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨120160, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14476, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [72]⟩⟩,
  .edge ⟨12293, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨280709, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327686, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280838, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165381, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨163893, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨198992, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨165040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨21644, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217171, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185868, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340352, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184380, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592003, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346243, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406144, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨197251, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨407760, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨198867, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨14560, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨329955, ⟨[(0,6), (1,6), (3,7), (4,7), (0,8), (4,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨330080, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨328496, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨538752, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12976, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨328371, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨3084, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328835, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨13440, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨185098, ⟨[(1,6), (4,6), (1,8), (2,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨396368, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨164278, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨20874, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21180, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨328069, ⟨[(0,6), (3,6), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99462, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨536585, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99161, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨163929, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨111872, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨851978, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26886, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196662, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨296537, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨819209, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296195, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295017, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2620, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨13571, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨283907, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨166076, ⟨[(3,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨198972, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨283776, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨166409, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨12393, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100617, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨282629, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨100490, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨15369, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨348544, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨166969, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨12678, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨344912, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25430, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279382, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283014, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (1,8), (0,9), (4,9)], [66]⟩⟩,
  .edge ⟨393990, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨393861, ⟨[(0,6), (3,6), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨113674, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨199738, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25301, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21200, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨187440, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨729, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨565253, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨577536, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨99125, ⟨[(0,6), (3,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨123733, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557776, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557157, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164611, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨676480, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨664197, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (2,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨675893, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨221653, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221270, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188501, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197045, ⟨[(0,6), (3,6), (2,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20966, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨676278, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨610688, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨188886, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123606, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98998, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨565936, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨312016, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295600, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨295302, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393308, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨295644, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [72]⟩⟩,
  .edge ⟨13020, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [72]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610998, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨590672, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598022, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨598832, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨25273, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197081, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨221625, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25402, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨188858, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164314, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨221242, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123578, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99034, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨121862, ⟨[(1,6), (3,6), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110598, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198150, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405593, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨852361, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405978, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨533306, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340698, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨342281, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨25737, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197811, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨313603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197980, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨591116, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664326, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (2,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨589926, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2277, ⟨[(0,6), (3,6), (3,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨25866, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21728, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨220211, ⟨[(0,6), (1,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨599171, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨677040, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311690, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨611589, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨23557, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199766, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨611462, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨558677, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120076, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166997, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨410249, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658480, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560133, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532492, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165171, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨165084, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨99562, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨112992, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨395788, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨176176, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨178518, ⟨[(1,6), (3,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨410378, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111408, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨166227, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨100582, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2406, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨176902, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨100709, ⟨[(0,6), (3,6), (3,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨124042, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222730, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨119632, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184400, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222544, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185658, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189648, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558220, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788742, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118886, ⟨[(1,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨186880, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223750, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190981, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨121398, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223536, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨186678, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123705, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188473, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23093, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨124169, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395606, ⟨[(1,6), (3,6), (2,7), (4,7), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨329996, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [72]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BVIlAeLFAIQHAAFdAAACAAHnAAA2AEJXABgPAALfAABaAANBAAAwAArNAAQVAACsAAWRAATDAAAaAAVhAAIEAAAsAAqZAAZbAABiAAjjAAcJAAFKAAihAAfTAAHCAAhLAAAKAAASAAGAAApTAAmJAAAgAAoLAAAKAAEsAAGYAAEaABNhAAuRAAIEABAjAAxTAAHCAA7LAA0JAACgAA2VAACsAA6ZAA5bAABiAAAcAAEaAA_bAA-ZAABiAAEaAAAGABEbABDZAABiAAEaABMLABLJABITAADgABKDAABoAAEkAACCAAAGABfZABQbAABiABeLABXTABUJAADgABWjAAHCAACCABZVAACsABdRABcDAAAaAAAsAAGAAAAGAAEaABiVAACsAC8jACRRABmhAAIEAB6NABpJAAFKABrDAAAaABzBABufAABcABybABxZAABkAAEaAAHaAB5bAB4ZAB3fAABWAAAsAAGcAAGaAB8TAAHCACMbACHZACAfAABWACGJACDBAABkACFDAAAaAAAsAAEgACLJACKLAACgAAGUAAESACQLACPJAACgAAAcAAAGAChfACUBAABcACcbACXZAABWACbhACaDAABoAAAMAAE6ACghACfDAABoAAAMAAGAAC7hACwJAClNAAFKACnLAACgACvbACuZACrDAABoACtBAABkAAAMAAEaAAAGACyTAAHCAC6bAC5ZAC2BAABkAC4DAABoAAAMAAEaAAHaAAAuADubADXZADAfAABWADQRADDhAAIEADPTADKJADHDAAAaADJBAABkAAAsADOLADNNAAAKAACCAAB4AABMADWhADTBAABkADVDAABoAAAMAAAuADtfADghADbRAAIEADdBAABcADfDAABoAAAMADsTADnLADkNAAAKADmJAADgAACCADrJADqNAAAgAAGUAAGeAAEmAAEaAEALAD_TAD2RADzNAAAKAD1JAADgAACCAD-hAD9fAD6BAABcAD8DAABoAAAMAAHaAAGAAAGYAEIJAEHfAEGNAEFTAAAgAAGYAAAGAAHaAAEsAHVPAFuVAENfAAC2AE9TAEQBAABIAEqhAETjAAC4AEfJAEWRAACuAEeZAEZNAAA4AEbLAAASAEdbAACyAAAGAAEaAEpNAEiRAACuAEoZAElLAAAKAEnbAACyAAEsAAEaAACCAE8ZAEtbAACyAE1NAEwJAAA4AE0RAEzDAAAWAAAsAACMAE7LAE4JAAASAE6jAAC4AACCAAAGAAEaAFTRAFABAABIAFSZAFDbAACyAFJLAFGDAAAWAFIhAACuAAAsAFRJAFQNAFNhAACuAFPDAAAWAAAsAAAGAABAAAEaAFthAFsjAFhJAFYDAABoAFaNAAFKAFgZAFdbAACyAFfLAACgAAAGAAEaAFjBAABIAFnLAFmNAAAKAAAgAFrbAFqZAACyAAEaAABAAACEAACMAHUbAGtZAGMTAF3JAF0LAACoAF2NAAFOAAAYAF5jAACUAGDRAF8BAABkAF-DAAD8AGCLAGBNAAAKAACCAAG0AGLhAGGBAABkAGKLAGJNAAAKAACCAAG0AACMAGehAGPBAABkAGRDAABoAGdjAGYJAGVLAACgAGXNAAFKAAAYAGcLAGbNAAAKAAAgAAASAACEAGsjAGlJAGiNAAFKAGkLAACgAAAYAGrNAGoBAABkAGqLAAAKAAASAAAgAACEAHTfAGwBAABcAHCJAG3DAG0RAAFIAG2hAABoAACMAHBRAG-TAG7LAAFGAG9NAAFMAAAYAHAhAAAuAAGcAAAoAHIhAHFRAAAuAHHDAABoAAAoAHOjAHNRAHMDAAFIAAGcAACMAHSNAHRLAAAKAAG0AACCAAEaAAAkAIPZAHabAHZfAABWAABEAIOVAH_LAHyjAHfJAACgAHpRAHiDAAAWAHofAHlBAABcAHnhAACuAACQAABEAHxfAHsBAABcAHwhAHvDAABoAAAMAACMAABEAH-TAH5RAH2JAAASAH4NAAAKAACCAH7NAAAKAH9JAAASAACCAACEAIHTAICjAAC4AIGNAIFJAAA4AAEsAAAGAINJAIMNAILjAAFKAACEAAAGAABAAAAkAAAiARmBAMTDAKqPAIVhAABoAIXRAAAMAIZVAABIAJfXAIcdAABmAIefAABcAJCbAIhZAABkAIxLAIwnAIlNAAAGAIrTAIojAACEAIqJAADCAAHeAIvJAIujAACgAAA-AAHcAAEaAI5TAI0jAAEIAI4JAI3NAAAgAABgAABOAJBJAJANAI_jAI-nAACCAAEaAAA-AABgAAASAJQLAJFNAAGQAJLJAJITAADCAJKjAACgAAA-AJPTAJOjAAEIAAHgAAAcAJaJAJZNAJUTAAAgAJYnAJXjAACCAAA-AAGAAABQAJeTAJdjAAEIAABOAAASAKPbAJ2jAJjTAAEIAJrLAJoNAJnnAAAGAACMAJqJAACgAAAgAJtfAABcAJ1NAJwZAABkAJ0JAJzdAAB-AAAqAAASAAAYAKOnAJ5fAABcAKDLAJ8NAAAGAJ-ZAABkAKCJAKBTAADCAAA-AAB2AKFZAABkAKNJAKMdAKLNAKKTAAEQAAA-AAAYAAAqAABOAACMAKpnAKiLAKTNAAAIAKbJAKWfAABcAKaZAKZdAADyAAAkAADQAKhdAKgTAKfjAAEIAAB2AAAgAAAkAKodAKlfAABcAKnZAADyAADQAAAkAACMAKsfAABcALcdAK1XAKwRAABsAKyVAAAmAK0hAABoAAAuALbnAK4hAABoALKNAK7LAAAEALJRAK-VAAAWALEJALBjAAB-ALDTAAECAABMALITALHjAAEGAAB4AAASAAAuALaRALNVAAAWALZLALUjALRJAACgALTTAAEGAAAgALYJALXTAAAOAABMAABSAAAYAAAuAABEAL6nALfhAABoAL5RALiXAAHqALkVAAAWAL4bAL1jALuLALpJAACgALrNAAAGALtTAAEGAAAgALwTAAEGAL0NALzJAACCAAASAAAYAL3ZAABkAAAiAAAkAAAuAMSZAL9bAABkAMRVAMEjAMBRAAAWAMDhAABoAAAuAMKLAMHRAAAWAMJhAABoAAAuAMQJAMNRAAAWAMPhAABoAAAuAAEsAAHaAAEaAMVfAABcAOhPANKdAMZXAABmAMbZAADyAMdVAABIAMzLAMgNAAAEAMkhAMjRAADEAAAaAMsjAMrnAMoJAACgAMqTAAEIAAAgAAF-AMyRAMxTAMwJAADCAABwAAB0AAAaANJRAM2hAADEAM-jAM9NAM6JAAB-AM8TAAEIAAASAAAYANIJANHnANGNANFTANEbAAEQAAEMAAB0AAAYAAF-AAEOAAAaANMVAABIAN4bANPZAABkAN3hANSRAADEANkLANjnANcjANXJAACgANZNAAAGANbTAAEIAAAQANeNAAAGANiTANhJAADCAAHeAAC0AAEaANujANnTAAEIANtNANsJANrnAACCAAEaAAASAAAUAN2JAN1XAN0NANzTAAAgAAC0AAAUAAAaAAHiAAAyAOgRAN7hAADEAOfXAOMLAOLnAOANAAAIAOGjAODTAACEAOFJAACgAAAcAOKJAOJTAADCAAHYAABwAAF-AOWjAOVnAOQTAACEAOUJAOTNAACCAABQAAASAAF-AOeJAOdnAOcNAObTAAAgAAHYAABQAAF-AAFkAAAkAAGSAQRdAPgXAOlVAAAmAO_LAOoNAAAEAOyJAOrjAACgAOxTAOubAABAAOwZAADyAACyAABMAO6hAO1RAABqAO5TAO4jAACGAAFiAAAQAO-TAO9jAACGAABwAAFoAPThAPKTAPDjAACGAPJJAPGRAABqAPINAAAgAAAUAAB4APSJAPNRAABqAPRNAPQjAAB-AABMAAAUAAASAPbJAPaNAPXjAAB-APZTAAAgAABMAAG-APfTAPejAACGAAB4AAASAQQnAP7NAPkLAAAEAP6hAPtJAPsRAPpTAAD-APrjAAB-AABMAAAaAPxVAPwRAACuAAAaAPzZAADyAP5TAP4jAP3RAAA-AAAaAAB4AAASAAD0AQPhAQORAP_VAACuAQNLAQGJAQDjAACgAQFTAACkAABMAQMTAQJZAADyAQLjAAA-AABSAAAgAAAYAAAaAAD0AABEARdZAQUbAABkARUVAQpJAQkXAQdNAQajAAC6AQcTAAAgAABMAQjLAQgjAACgAQiTAAASAABMAABQAQohAQnRAACuAAAaAAD0AQ_TAQsjAAC4AQ6LAQ1NAQwXAAAYAQ0hAQzRAACuAAAaAAD0AQ5hAQ4RAACuAAFiAABwAQ-hAQ9RAACuAAFgAAFkARNLARINARDXAAAYARHhARGnAAAIAABEAAD0ARMhARLRAACuAAAQAAFoARTnARShARRRAACuAAFeAAFmAAFCARchARbXARaRARZnAACMAAHaAAGSAAAkAAHWARlhARkXARjRARinAACMAAEaAAC-AAAiAAAyAXeDATzRAS0XARrdAABsARtnAAHqARvVAAAWASzZASSbARzPAAD8ASDNAR2LAAHQAR4fAABWAR-jAR7JAAICAR9TAAEGAAASASCJASBTAAAgAABMAAB4ASNJASMLASHjAACgASJTAAAOASLfAABWAABMAAGoASRTASQjAAEGAACCAAEWASiLASZJASWjAACgASYTAAAOAAGYASbNAAHQAShPASgjASfTAAEGAAAcAACCAAGCASyNASrJASmjAAICASqPASpTAAAgAAGYAAGCASxPASwjASvTAAEGAAASAAEsAAGCAAAGAABYATyPAS3VAAAWATnbAS6ZAAD8ATOTAS9jAAEGATFJATALAAAOATENATDdAAEAAABYAAAYATHfAAFIATNLATMNATLdAAAEAABYAADOAAD6ATcLATVNATSnAAAGATUdAAAEAABYATXfAAFIATbjATaJAACgAAAgAADsATefAAFIATmjATlJATkNATjdAAB-AABYAAAYAAASAADsATtLATsdATrZAAEEAAD2AAAkATxdATwZAAEEAAD2AAAkAAAwAT1hAABoAWrXAVGdAT5VAAAmAUhPAT8fAAA8AUKNAT_LAAAEAUFjAUCTAACGAUEJAAB-AAASAUJJAUITAAAgAAA-AABOAUWTAUNjAACGAUVJAUSbAURLAABAAABeAUUZAAAiAADQAADOAUgJAUdbAUcLAUbjAACgAAA-AABeAUfZAAAiAADQAADMAUvNAUkLAAAEAUqjAUnJAAB-AUpTAACGAAASAUuJAUtTAAAgAAA-AABOAVFfAU4jAUzTAACGAU3JAU2LAACgAAGoAAEWAVEJAU_bAU-LAU9TAABAAAA-AAGoAVDnAVCZAAEaAACyAAGAAAFaAAAuAV4bAV3ZAV0PAVLnAACmAVfjAVOTAACUAVYJAVRNAACYAVTfAABWAVVLAACgAVXVAACyAABeAVeNAVbVAACyAVdLAACcAAASAAFSAVpNAViVAACyAVkLAACcAVoJAVnTAAAgAAA-AABOAVzJAVyTAVtLAACoAVvVAACyAVxfAABWAABeAAA-AACCAV2fAABWAAAuAABYAWkVAWPLAWAJAV9jAACgAV_TAAASAAA-AWCNAAAYAWKTAWFjAAC4AWJfAWIPAAC2AAFaAADOAWOfAWNPAAC2AAEWAADMAWjNAWWJAWTjAAC6AWVTAAAgAAA-AWeTAWZjAAC4AWdfAWcPAAC2AAFcAAH8AWifAWhPAAC2AAFYAAH6AABQAWqfAWpPAWonAABEAAGAAAGCAAIAAXdfAXcPAWvVAAC2AXbnAXGLAWzNAAAIAXBJAW6bAW3TAAFCAW5jAACgAAA-AW8TAAFGAXAZAW_dAAEaAAAkAAD2AXFTAXEjAABMAAB2AAAgAXaNAXVJAXOdAXLTAAEgAXNjAAB-AAA-AXQTAAEgAXUZAXTbAABWAAAkAABYAXZTAXYjAABMAABOAAASAAAYAACMAAAwAADwAcYXAZBdAXiVAAAmAYKPAXlfAAA8AYJhAXoRAABqAX2NAXrLAAAEAXxjAXuTAACGAXwJAAB-AAASAX1JAX0TAAAgAAEkAAG6AX-jAX5TAACGAX9LAX8JAACgAAAQAAAUAYIJAYBZAAAiAYHbAYGLAYFTAABAAAEkAAAUAADiAADOAAAsAYiNAYNLAAAEAYRhAYQRAABqAAAMAYZjAYYnAYVJAAB-AYXTAACEAAASAAF-AYhfAYgnAYfJAYeTAAAgAACWAAGEAAF-AAAsAZARAYlhAABqAYvjAYunAYpTAACEAYtLAYsJAACgAAEWAAGoAAF-AY_JAY4bAY3fAY2LAY1TAABAAACWAAGoAAAsAY-nAY9fAY8ZAAEaAACyAAAsAAF-AABwAAAMAcXZAacbAZxPAZGnAACmAZIfAABWAZwhAZLRAACKAZdjAZOTAACUAZWNAZRJAACYAZTLAACcAZVVAACyAAASAZcJAZZLAACgAZbVAACyAAAUAAAQAZnNAZgLAACcAZmTAZjJAAAgAZlVAACyAAG6AAEkAZvJAZuTAZrLAACoAZtVAACyAAAUAAEkAACCAAAsAaZhAaYRAZ1VAACuAaHLAZ4NAACiAaAJAZ7TAACkAZ9jAACgAZ_fAABWAABMAaGTAaDjAAA-AaFfAABWAADOAAEWAaXNAaQJAaLTAAAgAaNjAAB2AaPfAABWAABMAaWTAaTjAAA-AaVfAABWAAB4AAASAAGoAAAMAabfAABWAAAsAbwVAbHLAawJAahjAACgAajTAAASAarhAamRAACuAaqPAapfAAC2AAEkAAAMAavPAaufAAC2AAAsAACWAayNAAAYAa-hAa1RAACuAa9PAa4fAAC2Aa8jAa7TAAC4AAAQAADOAAAMAbGjAbBTAAC4AbFPAbEfAAC2AAAsAAEWAABwAbbJAbaNAbLjAAC6AbNTAAAgAbVhAbQRAACuAbUPAbTfAAC2AAEkAAAMAbZPAbYfAAC2AAAsAACWAABQAbnjAbeTAAC4AbmRAblPAbihAACuAbkfAAC2AAAsAAFYAAFeAbvhAbqRAACuAbufAbtPAAC2AAAMAAH8AAFkAcWPAcVRAcQhAb1nAACMAcDLAb8JAb5TAACkAb7jAACgAAGYAb-NAACiAcCjAcBTAAA-AAAcAACCAcPNAcKjAcHJAAB2AcJTAAA-AAASAcOJAcNTAAAgAAGYAAEsAAAGAcUnAcTfAABEAAAsAAF-AAGSAAGCAABYAeKPAeJRAdUhAcdVAACuAdNbAcgZAACKAc4LActTAckJAACkAcoNAcndAAAEAABYAcqjAAA-AcsfAAAuAADOAcxNAcwdAAAEAABYAc1jAc0JAACgAAAgAc3fAAAuAADsAc6fAAAuAdEjAdDNAdCdAc_JAAB-AdBTAAA-AAASAABYAAAYAdMJAdLTAdKNAdJdAAD-AABYAAAYAADsAAD6AdTdAdSnAdRZAAD4AAD2AAEKAAAkAeIfAdXVAAC2AeHnAdyLAdbNAAAIAdpJAdibAdfTAAFCAdhjAACgAAB0AdkTAAFGAdodAdnZAAEaAAD2AAAkAdxTAduZAdtjAABMAABwAdwjAABMAABwAAAgAeGNAeBJAd6dAd3TAAEgAd5jAAB-AAB0Ad8TAAEgAeAbAd_ZAABWAABYAAAkAeFjAeETAABMAAASAAEOAAAYAAF-AAAsAAAaAAAwA45VApMdAePXAAAmAhzPAeSfAAC2AeUZAADqAgANAeXLAAAEAe_JAeaTAAAeAecjAAB-AeuhAenBAegDAACwAeiRAACuAembAelHAAGCAAAaAAHSAetHAeqDAAF4AesRAACuAAEkAADsAe4DAe3RAeyBAAAMAe2bAe1HAAGSAADsAABkAAA-Ae-bAe9HAe8BAAGCAAAsAAB0AAFsAfrbAfWhAfLDAfEHAAF4AfGBAACwAfKTAfJjAAC4AAByAADgAfNRAACuAfVTAfQjAAC4AfUBAfTHAAGCAAAaAAByAAAOAfijAfZTAAC4AfhHAfcBAAGCAfgRAffDAAGSAAAsAAEcAADgAfqBAflHAAGCAfpDAfoRAAAMAADoAADWAAByAf_jAfuTAAC4Af2hAf1HAfyDAAF4Af0RAACuAAAOAADgAf-nAf9RAf8BAf7DAAAMAAFsAABkAAHKAAHmAAHEAgwhAgdHAgEDAAF4AgGRAACuAgOjAgJTAAC4AgNLAgMJAACgAAAgAAHQAgYJAgTTAgSLAAASAAHQAgXbAgWBAAGCAAEkAAHSAgcbAgbBAAGCAAHMAAHGAgvLAgkjAghJAACgAgjTAAC4AAAgAgqBAgnRAACuAgpDAACwAAAaAguTAgtJAAASAADOAADsAAAKAhcLAg3jAg0TAAC4Ag2JAACgAAAgAhJDAhERAg7BAAAMAhDbAg-HAAGSAhCJAhBTAAASAADsAADOAABkAhIJAhHTAAASAAA-AAB2AhTTAhMJAAASAhSBAhRHAhQbAAGCAAFsAABwAAAsAhbRAhaHAhZbAhYBAAGCAAAsAAFsAAB0AAA-AhsRAhlbAhkHAhhBAAGCAhjDAAGSAAAsAAAKAhrnAhqBAhpDAAAMAAFsAABkAAAGAhybAhxBAhwHAAGCAAAKAAHUAAHAAlXNAj0nAh3LAAAEAifJAh6TAAAeAh8jAAB-AiefAiPHAiABAADGAiGhAiDDAADSAiFRAACuAAAMAiIZAAEaAiODAiNRAiMbAAGSAABkAAA-AACWAiRZAAEaAidBAiYRAiVhAACuAiXDAADcAAB0AicDAibhAAAsAAA-AAAaAAAwAABMAjbHAjADAijhAADSAizBAimfAADGAiyRAipZAABYAivTAisjAAC4AiubAAGSAAHEAixbAAGSAACoAAAuAi_TAi2jAAC4Ai-fAi5ZAAEaAi9RAi8bAAGSAABkAAE0AAByAADCAjQBAjDfAADGAjLRAjGhAACuAjKTAjJjAAC4AADWAAFAAjPTAjOjAAC4AAC8AAAOAjaRAjThAACuAjZfAjYTAjXjAAC4AADWAADCAAAsAAAMAjzTAjejAAC4AjyfAjpRAjiZAAEaAjoBAjlhAACuAjnDAADcAADWAAAwAjxBAjwDAjtZAAEaAjvhAAAsAADoAAAaAAAwAADmAADgAk4bAj3LAAAEAkZTAj6JAAAcAkKhAj9RAACuAkJfAkEDAkBHAAF4AkDBAAAsAAAwAkIBAkHHAADGAAAaAAAMAABEAkYfAkTDAkSRAkPBAADcAkRHAAGSAAAwAACMAkXBAkWHAADGAAF-AACQAABEAk3fAkoBAkdHAADGAkjRAkgDAADcAkihAACuAAF-AknhAkmDAAAsAAAaAACMAkwhAkrRAACuAkvDAkuHAAF4AAAwAAAMAk2DAk1JAk0jAAB-AACEAADCAACQAABEAlWHAlVfAk8BAADGAlOTAlDhAlARAACuAlCDAAF4AAAMAlNDAlGJAAAeAlMRAlJjAAC4AlLLAAAEAAEsAACMAACQAlUjAlRJAAB-AlTLAAAEAADCAACEAABEAAG4AnzHAnEnAlzhAlcDAADSAleRAACuAlyBAlhfAADGAlpjAloLAllJAACgAlnTAAC4AAAgAAHQAlxJAlsZAABYAlwLAlvTAAASAABMAAHQAABSAAAMAmTfAl2BAADGAmSLAl9jAl6JAACgAl8TAAC4AAAgAmJJAmATAAASAmCZAAEaAmIDAmHRAmGbAAGSAABkAAA-AACWAmRDAmQRAmNZAAEaAmPbAAGSAABkAAB2AACaAAGQAmnjAmaLAmXTAAC4AmZJAACgAAAgAmmBAmdZAABYAmlbAmgTAAC4AmkDAmjRAAGSAAAuAAHOAACcAAGQAnDRAm6BAmrZAABYAm5JAm0DAmzTAmwLAAASAmybAAGSAACcAABMAm4LAm3TAAASAABMAAHOAABSAnCDAnBJAnALAm_TAAASAABMAAGQAABSAAAsAAAuAnyfAnHBAADGAnfhAnObAnLRAACuAnNDAAF4AAAMAneLAnVjAnSRAACuAnUDAAF4AAAMAndTAncZAnZDAAAyAnbJAAASAACCAABkAACEAAAGAnxDAnkbAnjRAAGSAACMAnwLAnrjAnoTAAC4AnqJAACgAAAgAnvTAnuJAAASAACCAACEAAAGAACQAABEApLLAosJAoXnAn4jAACgAoIRAn7hAACuAoHBAoEDAn_ZAADkAoBTAAASAoDfAADcAABMAoGTAAASAAB0AAAwAoWDAoTfAoMZAAEaAoSBAoPTAAASAoRhAAAsAAA-AAAwAoVTAAASAABMAAAaAorbAoghAobRAACuAodjAACgAofTAAASAACEAoqDAopfAokjAACgAooRAonBAADcAAAwAACMAABEAAF-AAG4ApKTAovjAAC4ApJfApAhAo3ZAo0RAACuAo2nAAEaAACCAo_bAo6RAACuAo-BAo9DAAAsAAAaAAAwAABiApInApHBApGDApFRAADcAAB2AABwAAAwAACCAABSAAAgAAAKAwubAszZApQPAACyAq6nAp1LApUNAAAGApcjApXJAACgApZTAAC4ApbXAAEKAAAgApshApfRAACuAplHApiDAADSApkBAADKAAAMApnXAAEKAprBApqDAAB8AAAaAAAwApufAABWApwXAAEKAp0JApzTAAASAABMAABSAqFhAp4RAACuAp-HAp7DAADSAp9BAADKAAAMAqAXAAEKAqEBAqDDAAB8AAAaAAAwAqhBAqIHAADKAqWjAqLTAAC4AqNXAAEKAqTDAqSJAqRNAACCAAAKAADgAqVfAABWAAD0AqYfAABWAqaXAAEKAqgDAqfJAqeRAADiAAAuAADmAAD0AqrjAqkTAAC4AqmXAAEKAqqJAqpNAACCAAGQAADCAqtfAABWAq5JAqwXAAEKAq4DAq3HAq2NAq1TAABGAABMAAGQAAAwAAAsAAByAq8fAABWAsyXAr7hArARAACuArajArLJArENAAC6ArGLAACgArKBArJHAAD2AAAKAAEiArNTAAC4ArVBArUNArRLAAAYArTDAAB8AAAOAAEgArZNArYLAAAYAADCAAEgAruBArlNAreLAAAYArgDAAB8ArkJArjTAAAgAABMAAC8ArtJAroHAAD2ArsLArrTAAASAABMAAAKAACCAr2JAr1TAryLAAASAr0NAAAgAAEiAABMAr6NAr5LAAAYAAByAACCAsfNAsQjAr_JAAC6AsLDAsKRAsDHAAAaAsFBAADiAsHLAAAYAsJTAAC4AADCAAAuAsPBAsOHAAD2AAF-AAAsAseTAsTLAAAYAsbDAsaRAsXBAADiAsZJAAAgAAByAAAuAsdJAAAgAADWAABMAstJAsmLAsjTAAASAsljAACgAABMAssDAsrRAsqBAADiAAEiAAAuAAGOAsxTAswjAAC4AACCAAEgAABEAuznAtiLAs3NAAAGAtJJAs6jAACgAs8TAAASAtCfAs_PAAC2AtBXAAEKAAAiAtGhAtFXAAEKAAHuAtIXAAEKAAHuAtLXAAEKAthPAtOfAAC2AtchAtRRAACuAtXDAtUBAACwAtWHAADSAABYAtbjAtaTAAC4AAAgAAHeAtgjAtfTAAC4AAAgAAHeAAAiAtkXAAEKAuyPAtnfAAC2AuDhAtqRAACuAtwDAttBAACwAtvHAADSAABYAt4TAtzjAAC4At3JAt2NAABGAAHQAAH4AuCJAuBBAuAHAt_NAt-jAACCAAHuAAHQAAAaAAAoAAAOAuXjAuGTAAC4AuQJAuJNAACCAuPBAuODAuNRAAAMAAAqAAHsAABUAuWRAuVBAuUDAAAMAAH0AAH-AAAqAurJAuqRAujBAucDAAAMAuiHAuhNAugTAABGAAHuAAHsAAAyAupHAuoNAunTAABGAAHuAABUAABYAAAqAuxDAuwBAuvRAAAMAAAqAAByAADWAAAiAwtfAu2PAAC2AwCBAvdRAu6hAACuAu8DAADcAvMTAu_jAAC4AvHNAvGHAvDJAADYAvFLAADeAADWAAF-AvLJAvKLAAASAAGOAACCAvcjAvVJAvQLAACgAvUNAvTHAADOAAF-AAGOAvbLAvaNAvZHAADeAAF-AAESAAFQAAEmAwBhAvgDAAAsAwAHAvxNAvqjAvlJAADOAvnLAADeAvpTAAC4AAAOAvwTAvtJAADYAvvLAADeAAE4AAEmAv5TAv4LAv1jAAC4Av3JAAASAACCAAE2Av_JAv-LAv9jAACgAAEmAAE2AAESAAC-AAE6AwsXAwfLAwMRAwHhAACuAwLDAwKHAAAaAABYAAGcAwWTAwPJAAASAwVDAwSjAAC4AwUNAAAYAACCAAAMAwehAwZNAAAYAwdJAwcjAACgAAEmAAESAAE6AwrNAwmJAwjjAAC6AwlTAAAgAAEmAwqTAwpjAAC4AAEqAADCAABUAAAiAAEaA06LA05HAzMBAxnfAw0PAAC2Aw2NAADeAxKDAw5hAAAsAw7RAADcAw9nAADaAxFTAxEXAxBjAAC4AxDJAAASAACCAACMAxJJAxIjAACgAAA-AAFSAxYJAxNjAACgAxTRAxQhAACuAxSnAADaAAFUAxVnAADaAxXTAAASAAGMAxeRAxbhAACuAxdnAADaAAFUAxmTAxlXAxijAAC4AxknAADaAACCAADUAAEAAyRhAxqRAACuAyADAxtPAACwAxvnAADSAx_XAx4jAxzJAACgAx1TAAB0Ax3NAAAYAAEgAx-TAx7JAAASAx9NAAAYAACCAABMAABEAyQXAyDNAAAYAyJjAyGJAACgAyITAAC4AAEAAyLPAAAwAyPTAyOJAAASAAE8AABMAADUAyrXAyUNAAAYAygjAyXJAACgAyZTAAC4AybPAAAwAyfRAyeDAAAaAAE-AAAuAyiPAAAwAyqTAylJAAASAypDAyoRAAAaAAAuAAEwAABMAzFnAyuNAAAIAy0jAyxJAACgAyzTAAC4AAAgAy-JAy3TAAASAy9RAy8DAy7PAAAMAABMAAHwAAA-AzERAzDPAzCDAAAMAAEwAABSAAB2AzLPAzKRAzJDAAAMAAFUAACMAABEA0UXAzPNAAAYAzljAzSJAACgAzUTAAC4AzkPAzXfAAC2AzfhAzenAzbDAADSAzdRAACMAAEAAAEYAzjDAziRAAAaAAEeAAAsAAEQA0BfAzoPAAC2AzyRAzrhAACuAztDAAAaAzxJAzwTAAASAACWAAEwA0ADAz7TAz2JAAASAz6hAz5nAADSAACCAAEuAz_nAz-hAADSAAA-AAEoAAAMA0TJA0MhA0LnA0GRAACMA0IDAADSA0KTAAASAAEkAAEYA0SDA0PTAAASA0RRAAAaAAA-AAAsAAEyA04PA0XfAAC2A03nA0oDA0bhAADSA0dNAAAIA0jjA0gJAACgA0iTAAC4AAAgA0nJA0mTAAASAAHyAAEyA0wjA0rJAACgA0vRA0uhAACuAAAsAADUA02TA0zJAAASA01NAAAIAAEyAAHyAAEYAAA0AAAAA44NA23JA18nA0_TAABGA1BjAACCA1VfA1EPAAC2A1UHA1HBAADaA1PDA1KhAADSA1OXA1NRAAAaAAA-AAA0A1TRA1ShAACuAACWAAAMAAAAA1jhA1iHA1ZDAADSA1bRAACuA1hBA1gPA1fXAAAwAADUAABMAAEkAAAAA1xDA1qXA1pRA1oHAAAaAAAAAAA-A1wBA1vPA1uRAAAMAAA-AABMAAHyA17XA16RA15BA14HA13PAAAwAABMAAAAAAAsAAA-AAHwA22HA2bXA2AjAAC6A2CTAAAgA2IPA2FfAAC2A2HBAAAwAAEYA2SRA2RBA2QfA2NDAAAaA2PhAACuAAFUAABMAAEoA2aDA2ZfA2YBA2XhAAAsAAA-AAEoAABMAAGMA2rPA2efAAC2A2qBA2lhA2iDAACwA2kRAACuAADUA2pDA2oRAAAMAACMAAFUAAEYA21ZA20BA2zfA2wTAADYA2yjAADOAACEAABEAAA0AAAiAAAAA33TA26jAAC4A3WfA3VHA3IhA2_PAAC2A3HnA3CDAADSA3ERAACuA3GBAADaAAAMAAEsA3UnA3LPAAC2A3NBAADaA3TRA3SXA3RDAAAaAADWAAA0AAE0AAEsAAAAA32ZA31HA3mhA3lnA3cDAADSA3eRAACuA3kPA3jBA3iXAAAwAADUAAByAAC8AAEsA30BA3zDA3uXA3rPAAAwA3tRAAAaAAAuA3yPA3xRAAAMAAH2AABCAADWAAByAAAAAAHEA4PPA4OXA37fAAC2A3_BA3-HAAAwAAAAA4NHA4IhA4HnA4EDAADSA4GRAACMAAAOAAEYA4MDA4LRAAAaAAEcAAAsAAAAAABAA43XA42HA4lRA4cnA4VhAACMA4bBA4YfAADaA4aDAAAaAAFAAADCA4kfA4jBA4gDAAAaA4ihAACuAAFUAADCAAFCA41DA4unA4phAADSA4tfA4sBAADaAADCAAAuA40fA4zBA4yhAAAsAAFWAADCAAFCAAAOAAAAAABAAABQBPPbBEgLA6RNA4-dAAAEA5AnAAAGA5QZA5DfAABWA5LPA5GXAACcA5KBA5JHAADuAACsAAG2A5PBA5OHAADuAAHoAABIA6IXA5xhA5URAACiA5qPA5pfA5aBA5ZDAAAsAAAWA5kJA5dTAAAgA5fjAABSA5jDA5iHAAD0AABYAAAWA5oDA5nHAAD0AABYAAAWAAEaA5wHA5vBA5ufAADeAAEaAABIAAB6A59HA54BA51PAAAwA53fAADeAAEaA58DA57RAAAaAAGiAAGcA6HPA6GfA6FDA6ERA6DBAAAMAABYAAGKAAF-AAEaAAB6A6QPA6PfA6OBA6NHAADeAACsAAGkAAEaAAAiA-9JA9IPA7PfA6WTAAFGA60XA6ZdAAA8A6bnAABEA6nhA6eRAAAuA6mDA6hBAAAsA6jZAABWA6lHAAD0AABYAAAWA6pjAACgA6zDA6yRA6tBAAAMA6vHAAAaA6xZAABWAABYAAA-AAFuA62jAACgA7AhA65RAAAuA6_DA6-HA69nAADSAACEAACsAAAWA7OHA7NRA7GBA7FDAAAMAAFuA7IZAABWA7MDA7LdAAGgAAGkAAFuAAA-AACsA8PhA7mRA7TTAACkA7bXA7WdAABqA7YnAACMA7aZAACKAAEaA7djAACgA7fZAACKA7lBA7kHA7jnAAFyAACEAACsAABuA8ODA79BA7yHA7rnAADSA7tdAAF4A7vTAACqA7xZAAB8AAEaA78XA71TAACqA73ZAAB8A75dAACSA77jAACgAACIAACsA7_jAACgA8JXA8ITA8DnAAHmA8FdAABAA8HZAACoAAEaAABuA8NHA8MnAADSAAG2AACsAAAWA8hXA8YTA8TnAAHmA8VdAABAA8XZAACoAAEaA8ajAACgA8gBA8fDA8eRAAAMAAA-AAFuAABuA87RA8kjAACgA82TA81HA8uBA8pZAACoA8rDAAAMA8tdAAFYAAFqA80DA8xZAACoA8zdAAFeAAGkAAAsAACsA86BA85DAAAMAAFuAABuA9HBA9GHA8_jAACgA9FTA9CZAACoA9EdAAFYAAAqAAA-AACsAAA6A98fA9LZAABWA9jdA9iBA9PHAADGA9hXA9STAABAA9aRA9VhAABqA9XDAAGGA9ZjAACgAAFuA9cjAACgA9ghA9fDAAAsAAAWAAA-AACsAABIA97BA96HA9nnAADaA9xhA9qjAACgA9wXA9tRAADwA9vDAAAsAAAWAAAiA95RA90jAACgA94DA93XAAAaAAAiAAGqAAE6AAB6AABIA-ghA-LnA-AjAACgA-KTA-DRAACkA-JDA-GHAADSA-IXAAHmAACsAAAWAABMA-fXA-UdA-PRAABqA-TDA-SHAAF4AAHoAAAWA-eZA-dBA-aRA-ZHAAF8AAHoA-cDAAB8AAAWAABIAAEaAABEA-8DA-vXA-uRA-rTA-mnAAHmA-odAABAA-qHAAAaAAHoA-tjAACgAABMAAAuA-7nA-yjAACgA-6BA-5HA-4RA-3TAAF2AABMAAAuAACsAABIAABEAADIBCzHBBQBA_vfA_WXA_DdAADGA_FnAADaA_LhA_IRAADwA_KDAAAsAAAWA_VjA_OPAAAwA_QZAABWA_URA_TDAAAaAAGqAAE6AACCA_YnAADaA_khA_bDAAAsA_jTA_ijA_fPAABMA_hRAAA-AAAWAACCAAAgA_ujA_tTA_odAADGA_qPAABMA_sZAABWAAAiAAAgAACCBAbPA_yXAAAwBAKhA_9DA_2nAADSA_4ZAAB8A_8jA_7TAACWAAAgAACCBABZBAARAACKAAAWBAJTBAIRBAFjAAA-BAHnAAFyAACCAAAWAAAgBAWjBAVTBAOZAACUBAQdAAGyBAURBATDAAAMAAFqAAAqAAAgBAaRBAZDAAAMAAGmAAB2BA7hBAsnBAfDAADSBAjXBAiRAACMAAAWBAlZAADKBArTBAqjBApRAAA-AAAWAABSAAAgBA6XBAzdBAwDAAF4BAyRAABqAAAWBA5ZBA2DAAB8BA4RAAF8AAAWAAEaAABEBBBXBBARBA_DAAAaAADIAAAuBBPjBBOnBBFZAADKBBNdBBMDBBLRBBKTAAHIAAAgAAAuAADIAAAiAABEAABSBB-fBB9PBBkXBBVdAAA8BBXnAABEBBdhBBaRAAAuBBcDAAD0AAAWBBfZAABWBBjDBBiRAAAaAAGiAAGcBBwhBBnZAABWBBtDBBqnAADSBBsdAAF4AAGkBBvRAAAuAAAWBB0jBBzTAABMAAAgBB8RBB7DBB4ZAABWBB6dAAGgAAGkAAGmAAB2AABIBCWXBCPhBCGnBCDDAADSBCFRAACMAAAWBCOTBCNjBCKRAAA-BCMDAAB0AAAWAACCAAGsBCVPBCURBCTDAAAaAAAsAAA6AABIBCyjBCxnBCkhBCbDAADSBCjPBCiRBCfZAACKBChTAAA-AAAgAAAWAABIBCwPBCvRBCuTBCpZAACUBCtDBCsdAAHIAAGkAAAsAAAgAAA6AABIAAG2AAGwBEfXBD0PBDdhBDCRBC5ZAACKBC7fAAAuBC9dAABqBDBjBDATAAA-AAA4AAHeBDcTBDNjBDGZAACUBDIdAACGBDKfAABMBDMnAACEAAEaBDRfBDQnAABEAACCBDVZBDUnAACmAACCBDbdBDaBBDZDAACSAAAWAADOAAHeAAA4BDpjBDoTBDhZAACUBDjfAABMBDldAACGBDnnAACEAAEaAAA4BDzRBDufBDtnAABEAACCBDyDBDxBAAAMAADOAABwAAGIBEMfBELTBD4ZAABWBEKdBD7jAACGBEDRBD-hAABqBECDBEBBAAGGAABIAABwBEJhBEIBBEHDAAAsAAAWAABIAAGIAAB6AAA4BEeTBEdjBEahBERRAAA-BETdAACGBEZZBEYBBEXDAAB8AAAWAABIAAB6BEcnAACEAAHoAAG8AAA4AACsBKsXBIZPBFsfBEldAAA8BFNHBEshBEpDAAD0BErRAAAuAAAWBEunAABEBE8jBExTAABMBE7JBE0NAABSBE6DBE3BAAAwBE5ZAABWAABUAAGOAAASBFGDBE_RAAAaBFFJBFCBAAAwBFEZAABWAAGiAABOBFMJBFJBAAAwBFLZAABWAAGcAADWBFPnAABEBFhhBFSRAAAuBFgNBFVZAABWBFbJBFaBBFZDAAAsAAAWAABYBFfBBFeDAAAsAAAWAABYAAAKBFrDBFqNBFpRBFmBAAAMBFoZAABWAABYAAGKAAAKAAF-BG8hBGBRBFwZAACKBF6HBFzDAAAaBF1BAAAwBF3dAABqBF5nAACMAAEaBF8dAABqBGABBF_nAACMAAEaAABYBG7DBGSBBGFHAAAwBGHZAAB8BGJdAACSBGNjBGMnAACQAAEaBGRJBGQnAACQAAEaAACOBGmHBGVnAADSBGdjBGYTAAB0BGcNBGbJAABwAAASAAEiBGlJBGgdAAF4BGkNBGjTAAAgAABuAAEiAAByBG6NBG1jBGuZBGrTAACUBGtJAACYAAASBG0dBGxJAAB-BGzTAACGAAASAABYBG5JBG4TAAAgAABuAAByAAAKAAAWBHwBBG_HAAAwBHhDBHCRAAAMBHQZBHLTBHGjAACUBHKJBHJNAAAgAAAKAABOBHPJBHOnAACmAAGKAAASBHgdBHZTBHUjAACGBHYJBHXNAAAgAAAKAABOBHfJBHeNBHdjAAB-AAA-AAAKAAASAAGuBHvNBHqjBHpnBHmTAACEBHoJAACCAAASAAF-BHuJBHtTAAAgAAFuAADWAAAKBIYRBIXDBIGZBH9TBH2jAACUBH4HAAAaBH8NBH7JAAAgAAByAAAKBIFJBIAHAAAaBIENBIDjAACYAABuAAAKAAASBIIHAAAaBIWNBIVdBIQjBINJAAB-BIPTAACGAAASBIUJBITTAAAgAABuAAByAABYAAAKAAAsAAA6BKrBBJSHBI7fBIedAADGBIyDBIhhAAAsBIjZAABWBIrTBImjAADsBIoRAAAaBIqnAADaAAE6BIxJBIuRAAAaBIwnAADaAAE6AAASBI0ZAABWBI2nAADaBI6hBI5RAADwAAAWAAGqBJNhBJEDBI_nAADSBJBdAAF4BJDZAAB8AAEaBJMRBJHZAAF8BJJdAABqBJLnAACMAAEaAAAWBJRDBJQRAAAaAAAuAADIBJ8fBJVZAABWBJ7dBJoRBJZhAABqBJbDAAGGBJnNBJijBJfJAAB-BJhTAACGAAASBJmJBJlTAAAgAAFuAADWAAAKBJ6DBJrhAAAsBJzTBJujAACGBJyJBJxNAAAgAAAKAABOBJ5JBJ4NBJ3jAAB-AAA-AAAKAAASAAAWAAB6BKWhBKLJBKKNBKHjBKCRAAB2BKEdAAB-BKGnAACCAAHoBKJTAAAgAABMAAAKBKVjBKUTBKPRAAA-BKTDBKSnAACEAAHoAAAWAAASAAB4BKqDBKhjBKgnBKfNBKcJAACCBKeTAACEAAASAAAKAAHoBKpJBKoRBKnTBKmNAAAgAAAKAABMAAAuAAB4AADIAABIBPOHBNpBBMADBK5hBKyZAAB8BK0nAADSBK2fAAAsBK4dAAF4AAEaBLFfBK8ZAABWBK-dAADGBLEPBLBRAAAMBLDnAADaAACMAAAiBLhPBLIRAAAMBLajBLRZBLMTAACUBLQJBLPNAAFwAAAYAAASBLZdBLYNBLVJAAB-BLXTAAGyAAASAAAYAAAqBLgJBLfTBLeNAAEWAAAYAAA-AABOBLxjBLmZBLlnAADKAABEBLwdBLvNBLqJAAB-BLuRBLtTAAHIAAASAAAuAAAYAAAiBL_JBL-nBL1ZAADKBL9dBL8RBL7NBL6TAAAQAABMAAAYAAAuAAAiAABEAAB4BNoNBM7JBMSfBMFjAADOBMHnAADaBMRTBMKdAADGBMQRBMNPAAEWBMPZAABWAAAiAAAWAACEBMuPBMdZBMWjAAFwBMYTAAEWBMcRBMbhAACKAAFuAAAWBMtRBMgTAAEWBMmjBMjdAAB-BMlhAAFaAAFqBMsdBMrhBMqnAAFyAACEAAFuAAHuAAAWBM6nBMxZAADKBM5hBM0jAACCBM4TBM3RAAFSAAAWAABMAADIAABEBNJfBM-nAADaBNIjBNHTBNCPAABMBNEZAABWBNGdAADGAAAiAAASAAG0BNdjBNWPBNVTBNOZAACUBNURBNRdAAGyBNThAAA-AAFqAAAWAAASBNchBNbRBNaTAAA-AAASAAAWAADIBNnPBNmhBNlRBNiZAACKBNknAAFyAAG0AAAWAADWAAB4AAAYBOXfBOWPBNtZAABWBOVdBOADBNxhAAF4BNzRAAGgBN7JBN6NBN3TAAFEBN5jAAB-AAA-AAAYBN_jBN-TAABMAAASAABOBOUNBOLJBOETAAFEBOGjAAB-BOKRBOJhAAAuAAFuAAAWBOTRBOSTBOPjAABMBORhAAAuAADWAAASAAAWAAAYAAGkAABIBPNPBOuhBOtnBOcDAADSBOsRBOfZAACKBOnJBOmNBOjTAAFSBOljAACCAABuAAAYBOrjBOqTAAA-AAASAAByAAAWAAG2BPMRBPDjBPCNBO5ZBO4DBO1JAAF0BO3TAACUAAASAAAsBPBdBO8JAAB-BPADBO_TAAHIAAASAAAsAAGkAAAYBPLJBPKDBPJNBPITAAAQAABuAAAYAAAsAAByAAA6AABIAACsBUZnBT8dBR9PBQCXBPVfAAA8BPxhBPYRAABqBPwDBPbBAACQBPdHAADSBPtNBPmjBPhJAAB-BPjTAACEBPlLAAAEAAASBPoLAAAEBPsJBPrTAAAgAABuAAByBPvZAAAiAABkAAAWBPzZAAAiBQBBBP8jBP3TAACEBP7RBP6DAAAMAAFsAADQBQARBP_DAAAMAAFsAADQAABkBR8HBQ_DBQGhAADSBQYfBQJBAADGBQVNBQSJBQNTAAEgBQPjAAB-BQRRAAGgAAA-BQUZAAEaAABkBQXZAAEaAABkBQqRBQbBAAAMBQnNBQeLAAAEBQkJBQhjAAB-BQjTAAAQAABuBQmZAAC-AABkBQpZAAC-AABkBQ6NBQtLAAAEBQ1JBQwjAAB-BQ0BBQzTAAEWAAA-AAA6BQ5BBQ4ZAABYAADQAAA6BQ-BBQ9ZAABYAADQAAA6BRVfBRCBAADGBRQNBRNJBRGTAAEgBRIjAAB-BRMRBRLZAAEaAABkAAAWBRPZAAEaAABkBRURBRTZAAEaAABkAAAWBR7RBRqhBRZZAAD4BRnNBRiJBRdTAAD-BRfjAAB-BRhBAAFyAABkBRkLAAAEBRmBAAFyAABkBRpBAAFyAABkBR6BBR3NBRuLAAAEBR0JBRxjAAB-BRzTAAEWAAFuBR2ZAABYAAFsBR5ZAABYAAFsAAAsAAAWAACsBT7BBSkHBSBfAADGBShhBSEDAADSBSgRBSHXAABqBSTNBSOJBSLTAAD-BSNjAAB-AABMBSQLAAAEBSSZAABYAACyBSfLBSaJBSXTAACkBSZZAABYAACyBSeTBSdZAABYAACyAAAgAAAYAAAWBSjZAABYAACyBT6XBTPRBSohAABqBS-NBSxjBSsJAAB-BSuTAACEBSwLAAAEAAASBSzLAAAEBS3fBS2ZAAEaAACyBS9JBS8DBS7TAAAgAABMAADIAAB4BTCfBTBZAAEaAACyBTODBTJTBTGjAACEBTIZAAAoAACyBTNJBTMZAAAoAACyAAA4AADIBTpNBTYjBTTJAAB-BTVTAACEBTXLAAAEAAASBTaLAAAEBTgfBTfDBTeZAAEaAACyAAAWBToJBTnhBTmDBTlTAAAgAABMAAAWAAAuAAB4BT5DBT4ZBTtfAAEaBT1jBTwTAACEBT0JBTzLAACgAAAKAAA4BT3hAAGcAAAuAACyAAAWAACsAABIBUYHBUXXBUEhBUBDAADSBUDRAACMAAAWBUKfBUHPAABEBUJBAADaAABIBUSRBUNDAAAaBURPBUQBAAAwAAAsAADIBUWBBUVPAAAwAAAuAAA6AAAkAAAABVHXBVGHBU1BBUePAAAwBU0fBUhdAADGBUvRBUoNBUlhAADwBUnDAAAaAAFUBUuLBUrhAADwBUtDAAAaAAFUAAAGBUzhBUyDAAAsAAAWAAGAAAHaBVFPBVEfBU5dAAA8BU_hBU8RAAAuBU-DAAD0AAAWBVDDBVCRAAAaAAGAAAFUAAEYAABIAAG4AAEKCMGFBxZVBbEbBV7nBVOXAAEKBVQHAAG4BViBBVTPAABIBVVfAAEYBVhdBVchBVZDAAFUBVbRAAGAAAAaBVgRBVfDAAAWAAD0AAAuAAA8BV6PBVlfAAHaBV5dBVsRBVphAAGABVrDAAAWAAAsBV0NBVvLAAAGBVzhBVyDAAFUAAAaAADwBV4hBV3DAAFUAAAaAADwAADGAAAwBWZdBV-HAAAABWAXAAAkBWUhBWPfBWIRBWFBAAA6BWHPAAAuAAAwBWODBWLPAADIBWNBAAAsAAAwAAAaBWTPBWSBAABIAADaAABEBWYDBWXRAAAWAACMAADSBYZPBWcBAABIBX0HBWfXAACsBXLRBWyNBWjDAAAWBWlZAACyBWxfBWqjBWphAAAuAAGcBWwTBWtJAAA4BWvLAAAKAACgAACEAAEaBXEjBXDLBW-fBW3JAAB4BW5hAAAuBW7DAAAWBW9TAABMAAAgBXADAAAWBXCZAACyAAEaAAAEBXKJBXJTBXILAAASAAAEAACEAAB-BXzhBXeNBXbfBXQDAADIBXWTBXTJAAA4BXVZAACyAAAoBXajBXZZAACyAAAoAACEBXdZAACyAAEaBXsjBXrLBXofBXjJAAB4BXlDAADIBXnTAABMAAAgBXqZAACyAAEaAAAEBXyJBXxTBXwLAAASAAAEAACEAAB-AABqBYYfBX5hBX4ZAACyAABYBYXDBX8RAAAWBYWXBYLNBYALAAAYBYGJBYDTAAAgBYFZAACyAABYBYKTBYJZAACyAABYAACkBYRJBYQLBYPZAACyAABYAAAEBYVTBYUjAABMAAB-AAD-AABqAADSAADGBaVXBYcHAACsBZaDBZFfBYgRAAAWBYyhBYjBAAAsBYnNBYmZAAFsAABYBYxLBYsJBYrZAAFsAABYBYwjBYvTAAFuAAEWAAB-AAAEBZEZBY3NBY2BAABkAAFyBY9JBY8LBY7BAABkAAFyAAAEBZDTBZCjBZBBAABkAAFyAAB-AAD-AAD4BZZBBZMNBZJRAAAWBZLZAABkAAEaBZQJBZPZAABkAAEaBZYTBZXjBZURAAAWBZWZAABkAAEaAAB-AAEgAADGBaUhBaDfBZyRBZjNBZgBAAA6BZiZAADQAABYBZxLBZqJBZnBAAA6BZpZAADQAABYBZwjBZtBAAA6BZvTAAA-AAEWAAB-AAAEBaCBBZ3NBZ2ZAABkAAC-BaBLBZ8JBZ7ZAABkAAC-BaAjBZ_TAABuAAAQAAB-AAAEAAAMBaTBBaINBaHZAABkAAEaBaMJBaLZAABkAAEaBaSTBaRjBaQRAAA-AAGgAAB-AAEgAADGAADSBbDfBaohBanZBaaBAABkBagjBadRAADQBafDAAFsAAAMBamTBajRAADQBalDAAFsAAAMAACEAAAiBbCRBarDAAAWBbBBBbAHBaxNBawZAABkAAAiBa5jBa4LBa1JAAByBa3TAABuAAAgAAAEBa_JBa-TBa9LAAASAAAEAACEAAB-AADSAACQAABqAAA8Bl0LBfpXBbIHAACsBcuBBcBfBbMPAABIBbshBbPRAAA6BbZjBbSJAAByBbUDAAAsBbWNAAAYBbYTAABuAAAQBbbNAAAYBblZBbedAAGkBbkJBbhDAAAsBbjTAAASAAHIAAB-BbnDAAAsBbrJBbqTAAASAACUAAF0BbunAAG2BcADBbxRAAAWBb_ZBb4JBb1jAAByBb3TAAASAAA-Bb6NAAAYBb-TBb9jAABuAACCAAFSAACKAADSBcDPAABIBctZBcGdAAGkBccDBcJNAAAYBcTJBcMRAAAWBcOTAAASBcSjBcRhAADWAAAuAABMBcbTBcajBcXRAAAWBcZhAAFuAAAuAAB-AAFEBcshBcrRBckJBchjAABOBcjTAAASAABMBcmNAAAYBcqTBcpjAAA-AAB-AAFEAAGgAAF4AABWBeYDBcxNAAAYBdfJBdSfBc_jBc2PAAB4Bc4hAADWBc6RAAAWBc-ZBc9nAAG0AAFyAACKBdHPBdChAADIBdERAAAWBdGTAAASAAA-BdJTAAASBdRZBdMRAAAWBdQdBdPhAAFqAAA-AAGyAACUBdenBdVjAAG0BdXTAAASBddPBdcZBdbdAAAiAADGAABWAABMAADaBeJfBduPBdjnAABEBdtZBdmhAADIBdsjBdpTAABMBdrRAAAWAAFSAACCAADKBeAZBdxRAAAWBd_TBd6jBd1dAAHuBd3hAAFuBd5nAACEAAFyBd-dBd9hAAFqAAFaAAB-AAEWBeIjBeHTBeERAAAWBeGhAAFuAACKAAEWAAFwBeXjBeWnBeNTAACEBeVdBeQRAAAWBeUPBeTZAAAiAABWAAEWAADGAADaAADOBfghBfVfBe6PBerjBeeJAAB4BegnAABEBeqZBejdAAAiBelRAAAuBenNAAAYBepTAABMAAAQAADKBe3ZBeudAAAiBewNAAAYBe2JBezRAAAuBe1TAAASAAHIAAB-Be5nAABEAADKBfURBfDjBe-JAABOBfATAAA-BfCNAAAYAAEWBfNZBfGdAAAqBfINAAAYBfMJBfLTAAASAAGyAAB-BfTTBfQJAAASBfSNAAAYAAFwAACUAAAMBffZBfedBfZPAAAiBfdRBfcnAACMAADaAAAMAADGAABWBfoZBfnnBfmfBfldAAEaAAF4AAAsAADSAAB8Bh9PBfsBAABIBhGHBgdfBgEhBfxDAADIBf7jBf0JAAB4Bf2RAAAuBf4TAABMBf6NAAAKAAAgBf9nAAHoBf_NAAAKBgDJBgCTAAASAACEAACCBgQJBgHjAAB4BgJTAAASBgPRBgMDAAAWBgOnAAHoAACEAAA-BgSNAAAKBgWjBgVTAABMAAAgBgcRBgbdBganAAHoAACCAAB-AAB2BhFZBggdAAB6Bg0RBgjDAAAWBgzhBgsTBgnJAAASBgpNAAAKBgrjAAA-AAB-BgyjBgvJAABOBgxNAAAKAAAgAACGAAAsBhEhBhDDBg4NAAAKBg-jBg7JAADWBg9TAAFuAAAgBhCJBhBTAAASAACGAAB-AAGGAABqAABWBhefBhNhBhKDAADIBhMRAAAuAAAaBhXDBhQRAAAWBhWZBhVdBhUnAAEaAACMAABqAAF8BhdnBhcdBhbZAAEaAAB8AAF4AADSBh8dBhpDBhoZBhnnBhkhAAGqBhmRAAAWAADwAADaAABWBh7hBh6ZBhzTBhuJAAASBhyRBhxnAAE6AADaAAAaBh5jBh4RBh3nAAE6AADaAAAaAADsAABWAAAsAADGBkrfBjchBipBBiCRAAA6BiEDAAAsBiWZBiVHBiINAAAKBiKdAABYBiQjBiNJAAByBiPTAABuAAAgBiUJBiTTAAASAACGAAB-AAAaBigTBiZJAAASBifHBicNAAAKBiejAABuAACYAAAaBiojBinHBikNAAAKBimJAAByAAAgAAAaAACUBjbHBi6DBitNAAAKBizjBiwJAADWBiyTAAFuAAAgBi1nAAF-Bi5TBi4JAAASAACCAACEBjaRBjNZBi-dAAGuBjGTBjBJAAASBjDNAAAKBjFjAAA-AAB-BjMjBjJJAABOBjLNAAAKAAAgAACGBjTTBjQJAAASBjSnAAGKAACmBjZjBjWJAABOBjYNAAAKAAAgAACUAAAMAAAwBkYRBjfDAAAWBkJBBj2HBjjNAAAKBjpjBjmJAAByBjoTAABuAAAgBjxZBjsdAABYBjwJBjvTAAASAACGAAB-Bj1TBj0JAAASAACYAACUBkInBkBjBj6JAAByBkAdBj9NAAEiBj_TAABuAAAgAAF4BkHTBkENAAEiBkGJAAASAABwAAB0AADSBkXHBkWZBkVdBkSjBkPJAACOBkRnAAEaAACQBkUnAAEaAACQAACSAAB8AAAwBkqZBkhHBkgdBkdBAABYBkfnAAEaAACMAABqBkpDBkoBBkndBkmnAAEaAACMAABqAAAwAAAaAACKBlzdBlMHBlLnBk6hBkxDAAF-BkzNAAAKBk1RAAGKBk5BBk4ZAABYAABWAAAMBlKRBk9NAAAKBlJZBlEJBlBBAABYBlDDAAAWAAAsBlGBAABYBlIDAAAWAAAsAABWAAAuAABEBluhBltnBlgjBlXDBlSJAADWBlWBBlVZAAGcAABWAAAwBlfRBlaJAABOBleBBldZAAGiAABWAAAwAAAaBlsTBljJAAASBlrNBlmDAAGOBlqBBlpZAABUAABWAAAwAABSAABMAABEBlyDBlxRAAAWAAAuAAD0AAA8BwENBrZJBnkHBl5XAACsBmlPBmOfBl9TAAA4Bl_jAAG8BmDhBmCnAAHoAACEBmNRBmMdBmHZAAB6BmJBAABIBmLDAAAWAAB8AACGAAA-BmQTAAA4BmkZBmTdAAB6BmjjBmcRBmXhAAGIBmZBAABIBmbDAAAWAAAsBmihBmfDAABwBmhBAABIAAGGAABqAACGAABWBm9hBmyjBmpRAAGIBmvfBmsDAABwBmuBAADOAAAMBmxnAACCAABEBm0TAAA4Bm8ZBm7fBm6dBm5nAAEaAACEAACGAABMAACUBnZRBnATAAA4BnQjBnNfBnKZBnFdAAHeBnHBAADOBnJDAAAWAACSBnMnAACCAACmBnPnAACCAABEBnYZBnXdBnWfBnVnAAEaAACEAABMAACGAACUBnjZBnifBnhdBnejAAHeBngTAAA4AAA-AABqAAAuAACKBpIBBobfBoEXBnpjAAGwBnrnAAG2Bn5hBnuPAABIBnwRAAA6BnyTAAAgBn4ZBn1DAAAsBn3dAAGkAAHIAACUBoDDBn8PAABIBn-RAAAWBoCZBoBTAAAgAAA-AACKAADSBoMhBoHPAABIBoJRAAA6BoLDAAAsAAAaBoWnBoPTAAGsBoRjAACCBoVRBoUDAAAWAAB0AAA-BoaDBoZRAAAWAACMAADSBodPAABIBo3XBoshBopjBoiRAAB2BokDAAGmBooZBondAAGkAAGgAABWBorTAAAgAABMBo2ZBoxDBowRAAAWAAAuBo1nBo0dAAGkAAF4AADSAABWBpHdBpGnBpBhBpAZBo9DAAGcBo_RAAGiAAAaAABWBpFRBpEDAAAWAAD0AAAuAABEAAA8BqqfBp_PBpghBpbXBpOjAABSBpQnAABEBpaZBpTdAAAiBpVDAADIBpXRAAAuBpZTAAAgAAHIAADKBpdRAAAuBpfDAADIAAAaBpwnBpjXAABEBprdBpmZAAEaBpqDBppRAAAWAAF8AAB8BpvDBpuRAAAWAABqAAF4Bp-DBp7XBp6ZBp1TAAAgBp3jAABSBp5RAAAWAAA-AADKBp9RAAAWAACMAADSBqpXBqShBqHjBqERAAB2BqGDAAGmAAAMBqJTAAAgBqRZBqQdBqNRAAAqBqPDAAFqAAAMAAGyAACUBqgDBqdZBqWTAAAgBqYRAAAWBqcjBqbnAACCAAFyAAA-BqfRAAAWAACKBqonBqnZBqkjAACCBqmTAAAgAACWAAB8AADSAAAwBrEXBrDnBq4hBqvjAACCBqxTAAAgBq3dBq2PBq1ZAAAiAABWAABMAADGBrCDBq7TAAAgBq9jAACCBrBPBrARAAAWAAA-AABMAAAsAADaBrYdBrXnBrShBrJjAACCBrRPBrQZBrNRAAE6BrPDAAGqAAAaAABWAAAwBrWRBrVDAAAWAAAsAADwAADaAADGBtPPBscfBr5hBreDAADIBrsXBrhnAABEBrrjBrkBAABIBrmHAACsBroRAAAuBrqTAABMAAF2AACgBruRAAAuBryTBrxjAABMAACgBr4nBr3dBr2HAAHoAAAaAABAAAHmBsPnBr8XAABEBsIdBr_ZAAEaBsBBAABIBsFRBsEDAAAWAAB8BsHHAAHoAAF8BsORBsLDAAAWBsNHAAHoAAF4AABqBsbjBsSTAABMBsaRBsVDAAAWBsZHBsYXAACsAAHmAADSAACkAACgBtOZBs3dBsgBAABIBsiHAAB6Bs2nBsthBsmRAAE6BssjBspDAAGqBsrXAAAiAAAaAACgBs1jBswXAAAiBs0RBszDAAAWAAAsAADwAACgAADaBs5BAABIBtNHBs8XAACsBtMTBtFRBtEjBtBhAAA-BtDDAAAWAAAsAACgBtLhBtKDBtJjAAFuAACgAAGGAABqAABAAADGAABWBvJfBuKhBt5XBtgRBtVBAAA6BtXHAACsBtfjBtaTAAA-BteZBtddAAAqAAFYAACoAACgBt4jBtnTBtkBAABuBtmDAAFuAAAMBtpHAACsBtxBBtsDAAAsBtwZBtvdAAGkAAFeAACoBt3ZBt2DBt1dAAFqAAFYAAAMAACoAACgBuDTBuCjBt9BAABuBt_DAAFuBuBRAAA-AAAMAACgBuJnBuIdBuHZAAEaAACoAABAAAHmBu0RBuNDAAAWBufBBuejBuVXBuSHAACsBuUnAAG2AADSBuXTAABuBudnBucdBubZAAEaAACoAABAAAHmAACgBurHBuiXAACsBuqTBupZBuodBunjAACIAACgAACSAAB8AACqBuznBuydBuxTBuwZAAEaAAB8AACqAAF4AADSBvITBvBXBvAjBu_ZBu6BAABuBu8HAACsBu-nAACEAAFyAACKAACgBvHdBvGnBvFZAAEaAACKAACMAABqAACkBwDTBvmXBvljBvchBvPHAACsBvRRAAA-BvZBBvYZBvVDAAFuBvXdAAGkAAGgAABWBvbDAAFuAAAMBvkRBvfDAAAWBvhHAACsBvjnAACEAADSAAAuAACgBwCdBwBnBv2hBv1jBvsDAAFuBvuRAAA-Bv0BBvzHBvyZAABYAABWAAAaAAAMAACgBwARBv5DAAAWBv_BBv-ZBv9HAABYAAD0AABWAAAsAAAuAABEAAA8AAFGBxYdBxXnBxIZBwRXBwKPAAAiBwMfAAEaBwOBAAGkBwQHAACsAADeBwphBweHBwVPAAB6BwXfAAEaBwZDAAF-BwbRAAGKBwdBAABYAAAMBwkBBwhDAAGcBwjRAAGiAAAaBwoPBwnfAAEaAADeAAAwBxHRBwyPBwtHAAB6BwvBAABIBwxfAAEaAADeBw0fAAEaBxEBBw7JBw4DAAAWBw6HAABYAAD0BxDTBxCjBw_DAAAWBxBHAABYAAD0AABSAAAgBxGDAAAWAAAsAACiBxWfBxPPBxMBAABIBxOHAAHoAADuBxVXBxSBAAG2BxUHAACsAADuAACcAABWAAAGAAAECBHdB5mbB1bLBxeNAABQBzgJByhTByKPBxjXAABABxlHAAAABx3RBxoDAAAOBxwnBxrfAAFCBxtBAADCBxvhAAFWAAAsBx2hBxzfAAAuBx1BAADCAADaAADSByBnBx6fAAFCBx8BAADCByADBx_hAAFUAACuAAAaByJhByEBAADCByIfByHDAAFAAAAaAADaAACMByMXAABABygfBydBByQHAAAAByWhByTDAAAsByVRAAEcAAAaByYnAAEYBycDBybRAAAOAACMAADSByfHAAAAAAAwAAC2BzfjBzEfBylZAAHEBynHAAAABy3hByqBAAByBysDAADWByyXByvPAABCByxRAAH2AAAMBy2PBy1RAAAuAAAaAAAwBy5nAAEsBzDDBzCRBy9PAAC8By_BAAByBzBXAADUAAAwAACuAADSBzGHAAAABzUhBzJnAAEsBzTPBzSBBzNRAAE0BzPXAAA0BzRDAADWAAAaAADaAAC2BzePBzXnAAEsBzdDBzcRBzbBAAAMAADaAACuAADSAAC2AAC4B0cnBzjHAAAABz_XBzwPBznZAAAiBzpBAAA0BzrfAABEBzvTBzujAACEAADOAADYBz-fBzzBAAEYBz5hBz2DAAFUBz4RAACMAAAMBz9DBz8RAADUAACuAACwAAC2B0bjB0aTB0VPB0MRB0FDAAGMB0HfAABMB0JBAAEoB0LhAAA-AAAsB0OBAAEoB0QfAABMB0UDB0ThAAFUAACuAAAaB0ZfB0YBAAEYAAAwAAC2AAAgAAC6B1aTB1ZjB1GfB05hB0sDB0jXAAHwB0lRAAA-B0nBAAAsB0pHAAAAB0rPAABMAAAwB00XB0vBAAHyB0xPAABMB0zRAAA-AAAMB02RAAA-B04HAAAAAAAaB07HAAAAB1FDB1ERB0_BAAEkB1BPAABMB1DXAADUAAAwAACuAADSB1YPB1JHAAAAB1XBB1QDB1NRAAAMB1PhAACWAACuB1WhB1TXAAA0B1VRAAA-AAAaAADSAADaAAC2AACCAABGB1dHAAAAB3LBB2EXB1hPAAA0B2DfB1knAAEYB10DB1tjB1oTAAHyB1sJB1rNAAEyAAAIAAASB1zJB1wRAADUB1yhAAAsAACuAACgB2ChB2BNB18jB15JAAEyB17TAAHyAAASB2AJB1_TAAAgAAC4AACgAAAIAADSAAC2B3KNB21jB2afB2JJAAEyB2RhB2MDAAAsB2QTB2PRAAA-AAAaAAASB2TnAAEYB2ZRB2YDB2XTAAEkAAASAADSAACMB20PB2rRB2eDAAAMB2kTB2hnAAEoB2jhAAA-AADSB2qJB2nhAAEuB2pnAACCAADSAAASB2zhB2yDB2vJAAEwB2xTAACWAAASAAAaAACuAAC2B3JJB3ITB25PAAEQB3HfB3AhB29DAAAsB2_RAAEeAAAaB3CnAAEYB3GDB3FRAAEAAACMAADSAAC2AAC4AACgAAAYB4xfB4IhB3vXB3WnB3RPAABEB3TRAACMB3VDAAFUAAAMB3uNB3pjB3gJB3bRAAB2B3dPAABSB3fDAAEwAAAMB3oTB3jRAAA-B3lDAAHwB3nPAABMAAAMAAASB3tJB3sTAAAgAAC4AACgAAAIB4HNB38jB37PB30TAABMB36JB33DAAEwB35RAAAuAAAaAAASAAAwB4GJB4FTB4EPB4BRAAAuB4DDAAE-AAAaAAAwAAC4AACgAAAYB4wRB4bDB4MXAADUB4aNB4VjB4UPB4RTAABMB4TJAAE8AAASAAAwB4ZJB4YTAAEAAAC4AACgAAAYB4vPB4unB4fXAABEB4njB4iTAABMB4mJB4lNAACCAAAYAAASB4tJB4sTB4rNAAEgAAAYAAB0AACgAADSAACwAACuB5lPB5kNB5RDB5EJB4_RB44TAAEAB46XAADUB4-jB49nAACCAADaAAC4B5DhB5CnAAFUAADaAACuB5QjB5LRB5KnB5JTAAGMAAASAADaB5PhB5OnAAFUAADaAACuAACgB5jhB5iRB5hnB5aTB5XJAAFSB5ZjAAA-AACgB5cXAACMB5gjB5fJAACCAAASAAC4AADaAADcAAAsAADeAAC2B9iZB7jnB5qfAAEaB7iPB6XBB5uXAAAiB58LB5xNAABUB53JB50TAADCB52jAAEqAAC4B57jB56TAAEmAAAgAAC6B6QRB6HTB6AhAAE6B6GNB6DJAAESB6FjAAEmAACgAAAYB6PJB6KDAAAMB6OjB6NNAACCAAAYAAC4AAASB6WhB6TDAAGcB6VHAABYAAAaAACuB69RB6ahAAE6B68DB6dHAAC-B6tNB6mTB6hJAAESB6jLAAE2B6ljAAEmAACgB6oLAAE2B6sjB6rJAACCAAASAAC4B61jB6wTAAEmB60JB6zLAAE4AADeAADYB67JB66LB65TAAAOAAC4AADeAADOAAAsB7hhB7gDB7RTB7CjAAEmB7KJB7FLAAFQB7HNAAESB7JHAAF-AADeB7QLB7NNAAGOB7PHAAF-AADOAACgB7fjB7YNB7VJAACCB7XLAAGOAAASB7aHAAF-B7eJB7dLAADWAADeAADYAAC4AADcAACuAAC2B81LB80XB7nPAAAiB8zfB8YhB8FjB7yJB7tDAADWB7vBAAByB7xRAAAqAAAMB70RAAAqB78BB73HAABYB75NAABUB77TAAHuAABGB8EDB7_HAAAyB8BNAAHsB8DTAAHuAABGAAAMB8XTB8OJB8JRAAAqB8LBAAH-B8NDAAH0AAAMB8WNB8RBAABUB8TDAAHsB8VRAAAqAAAMAACCAAC4B8yRB8tDB8mTB8dJAAAOB8fBAAAoB8hHAAAaB8jNAAHQB8ljAAHuAACCB8sjB8pJAAH4B8rNAAHQAABGAAC4B8xBB8wHAABYAADSAACwAACuAAC2AAEKB9hNB9QJB9PXB86PAAAiB9OfB9BhB8-jAAHeB9ATAAAgAAC4B9NRB9IDB9FjAAHeB9HTAAAgAAC4B9MBB9LHAABYAADSAACwAACuAAC2AAEKB9gjB9fTB9afB9XhB9WXAAHuAAEKB9ZXAAHuAAEKB9ePB9dXAAAiAAEKAAC2AAASAACgAAAGCBGPB_dnB_cfB9nXAABEB-fhB98NB9vJB9sTAAEgB9ujAACCAAC4B93LB9yDAAGOB90RAAAuB92BAAEiAADiB97TB96jAABMAACgAAASB-MjB9_TAABMB-LLB-EDB-DJAADWAAAgB-GRAAAuB-KBB-JJAAByAAAgAADiAAAYB-eJB-TDB-QBAAAsB-SHAAF-AAD2B-VRAAAuB-dHB-cBB-bLB-aTAADCAAC4AAAYAADiAAAaAAC6B_bRB_CjB-vBB-oJB-lNAACCB-nLAAByAAAYB-qTAABMB-uLB-tNAAEiAAAgAAASB-5NB-yJAACCB-4HB-1LAAAKB-3TAABMAAASAAD2B_BLB_ADB-9JAAC8B-_TAABMAAAgAAB8AAAYB_SJB_RTB_KBB_HNAAEgB_JLAADCAAAYB_MNAAEgB_QLB_PDAAAOAAB8AAAYAAC4B_aNB_ZLB_WBAAEiB_YHAAAKAAD2AACgAAC6AACuAABWCAjLCAUhB_5BB_wjB_vfB_kJAAByB_uXB_nDAAAsB_pHAAAwB_rNAAGQB_tTAABMAABGAAEKAABWB_4TB_3XB_0JAADCB_2NAAGQAACCAAEKAAC4CATHCAGjCAFfCAEXB__DAAD0CABJAADmCADRAAAuAADiAAEKAABWCASTCARXCAMDCALfAAD0AABWCAOJAADgCAQNAAAKAACCAAEKAAC4AADKCAiRCAdHCAcXCAZBAAAwCAbDAAAaAAB8AAEKCAhDCAgBAAAMAADKAADSAACuCBFNCA-jCAvhCAufCAtXCAqJAABSCAsTAABMAAASAAEKAABWCA9RCA4HCA3XCA0BAAAwCA2DAAAaAAB8AAEKCA8DCA7BAAAMAADKAADSAACuCBEJCBDTCBCXAAAgAAEKAAC4AACgAAAGAACyCMFXCIiPCE_NCCkHCBNLAAAKCBtJCBQTAAAgCBsjCBTfAABSCBdhCBWnAACCCBYBAAAwCBaDAABwCBcRAAB2AADcCBnZCBgbAABiCBmRCBjBAAAwCBlDAAAaAAAsAACuCBrRCBqnAACCAAEaAACuAAC4CCDnCBwbAAG4CB8hCBzDAAF-CB1fAABECB7jCB4RAACMCB6BAAAwAADcAACgCCCRCCBjCCATAACEAAASAACgAACuCCjjCCURCCHDAAAaCCLfCCKTAABMAAASCCTZCCOBAAAwCCSTCCRhAAA-AAAsAAASAAEaCCihCCXBAAAwCCbDCCaTAAB0AAASCChZCCgTCCffAABMAADcAAASAADkAACuAACgCDUnCCnfAABECDTBCC8hCCrDAACQCC5bCCuLAAAGCC0jCCxTAACECCzJAACCAAASCC4TCC3JAAAgAACgAAC4CC7RAACMAAGSCDObCC_LAAAGCDJjCDCTAACECDEZAABkCDIDCDHJAACCAAASAAAyCDNRCDMDAAAMAAF4AACuCDSRCDRDAAAMAAF4AACuAADGCEmhCEHfCD0jCDZRAAAuCDjBCDcDAAAsCDeJAABSCDgLAAGQCDiTAABMAAASCDzZCDmJAABSCDsDCDpLAAHOCDrTAABMAAASCDuTAABMCDyLCDxbAACcAAGSAAASAABYCECLCD3BAAGQCEBZCD6bAACcCEATCD9DAAHOCD_RAAAuAAGSAAC4AABYCEGTCEFJAAAgAACgAAC4CElBCEKLAAGQCEgjCEVJCEODAACaCEQRAAB2CEUZCETbAABkAAGSAAEaCEfTCEeZCEZDAACWCEbRAAA-CEdbAABkAAGSAAEaAAASCEkJCEjTAAAgAAC4AACgAADGCE-DCE9RCEqBAAAMCE8fCE1jCEuJAABSCE0ZCExLAAHQCEzTAABMAAASAABYCE3LAAHQCE7JCE6TAAAgAAC4AACgAADGAACuAADSCGjnCFgbCFDHAAG4CFFfAABECFfBCFOTCFJjAACECFNJCFMLAADCAAAEAAB-CFahCFRDAACQCFZJCFURAACMCFYjCFXLAAEsAAAEAAC4AAAeCFeRCFdDAAAMAAF4AACuAADGCGiLCGBTCFkfAABECF0BCFthCFoDAACQCFqJAADCCFsjAACEAAB-CFzRCFwDAAAMCFyHAAAwAAF4AACuCGAHCF7RCF4hAACMCF6DAAAaAAAsCF_DCF-hAAF-AACuAADcAADGCGhJCGShCGFfAABECGLDCGIBAACQCGKHAAF-AADGCGNRAACMCGRBCGQHAAAwAAGSAADcCGgRCGVfAABECGbDCGYBAAAMCGaHAAAaAADGCGfHCGeBAAAwAAAsAAF4AACuAAAcAAAECIhLCH6JCG_HCGoTAADgCG-jCGrfAADmCG1RCGuBAAAwCGwDAAAaCG0ZCGzhAADoAAAsAAEaCG9ZCG4BAAAwCG8hCG7DAADWAADcAACuAAEaAAC4CHbDCHMBCHDRAAAMCHLhCHGfAAAsCHITAADCCHKjAADWAAC4AACuCHafCHTRCHQTAAAOCHSjAAC8AAC4CHZhCHWTAAFACHYjAADWAAC4AACuAADGCH5hCHqBCHfTAADCCHpjCHifAAByCHoZCHlRAAE0CHnbAABkAAGSAAEaAAC4CH4fCHtRAAAuCH3ZCHyTCHxbAACoAAGSCH2jCH1bAAHEAAGSAAC4AABYAADGAADSCIgTCIfjCH-fAABMCIOHCINZCICBAAAwCIIRCIFDAAAaCIHhAAA-AAAsCIMhCILDAAB0AADcAACuAAEaCIeBCIZhCIYZCITDAACWCIVRAAA-CIXbAABkAAGSAAEaCIdDCIcRAAAMAACuAADSAADGAAB-AAAeAAAECMEfCMDZCKYNCJphCI-LCIvRCIqbAAHACIsBAAHUCIuHAAAKAAGCCI3bCIynAAAGCI0BAABkCI2DAAFsAAAMCI5HAAAKCI9BCI8DAAAsAAGSAAGCCJkjCJTDCJKTCJDRAAA-CJFHAAB0CJHbAAFsCJJBAAAsAAGCCJSJCJNBAAAsCJPHAABwCJRbAAFsAAGCAAASCJZRCJWJAAB2CJYTAAA-AAASCJjBCJcbAABkCJiHCJfJAADOCJhTAADsAAASAAGSAAAMCJoTCJnJAAAgAACgAAC4CJ9HCJsLAAAKCJ4jCJzBCJwTAADsCJyJAADOAAASCJ3RCJ2DAAAaAACwAACuCJ8JCJ7TAAAgAAC4AACgCKXDCKWRCKPjCKGJCKDbAAHGCKFBAAHMAAGCCKMTCKJbAAHSCKLBAAEkAAGCCKOLAAHQAAASCKVTCKSLAAHQCKUJAAAgAACgAAC4AACuAAF4CMCLCLbJCKwbCKdjAAHECKvTCKohCKhnAAHmCKjRAAHKCKlBAABkCKnDAAFsAAAMCKqHAADgCKuDCKtRAAAOAACuAAF4AAC4CLGhCK7jCK0BAAByCK6HCK3DAADWCK5RAADoAAAMAAGCCLFTCK-HAADgCLEBCLBRAAEcCLDDAAAsAAGSAAGCAAC4CLSDCLRRCLKTAAAOCLQjCLNBAAByCLPHAAAaAAGCAAC4AACuCLaHCLZBCLWTAADgCLYjAAByAAC4AACwAAF4CMBTCMAjCLvhCLmDCLhbAAFsCLjHAAB0CLlBAAAsAAGCCLoRAAA-CLuBCLrbAABkCLtHAADsAAGSAAAMCL3BCLyHAADsCL2DCL1RAAEkAACuAAF4CL_DCL-RCL7bAAHSCL9HAAAaAAGCAACuAACwAAB-AAAeAAAEAADqAAC2AAAmCiCHCYtBCS2DCN9XCMMPAAAwCMORAAAaCNEhCMRfAAAsCNDVCMUnAAF-CMqLCMXNAAAYCMdJCMajAAEOCMcTAAASAABMCMldCMkTCMhbAAAkCMjZAABYAABWAAEgCMpTCMojAAB0AAB-AAEgCNCNCM1JCMuTAAAgCMyZCMxjAABwAABMCM0jAABwAABMCM9bCM8TCM5dAAAkCM7ZAAD2AAEaAAFGCNBTCNAjAAB0AACgAAFCAAAIAAC2CN8VCNNbCNIdAAAkCNKnAAEKCNMZAAD2AAD4CN7ZCNkLCNjfCNajCNTJAAD6CNVTAADsCNXNAAAYCNZdAABYAAD-CNcNAAAYCNedAABYCNiJCNhTAAASAAA-AAB-AAAuCNwTCNtNCNqjCNpfAADsAAAuCNsJAAAgAACgCNvdAABYAAAECN6JCN3NCN2jCN1fAADOAAAuAAA-CN5dAABYAAAEAACkAACKAACuCRVdCOAZAABYCP8bCOpVCOEPAAGCCOGRAAGSCOMhCOJnAAF-COLfAAAsAABECOonCObLCOQNAAAGCOWjCOTJAAEsCOVTAAGYAAAgCOaJCOZTAAASAAA-AAB2COjJCOiNCOfjAACCCOhTAAAcAAA-AACiCOnTCOmjAAGYAACgAACkAACMCPTLCPAJCO1jCOuhAAFkCO0RCOxfAAH8COzPAAAMAAC2AACuCO_TCO4RAAFeCO6PAAFYCO-hCO9fAAAsAAC2AACuAAC4CPCNAABQCPSjCPRTCPKhCPHPAACWCPJfAAAsAAC2CPQRCPNPAAAMCPPfAAEkAAC2AACuAAAgAAC6CPrJCPqNCPfhCPYjAABwCPeTCPbPAAEWCPdfAAAsAAC2AAC4CPpRCPiPAAAMCPofCPljAADOCPnTAAAQAAC4AAC2AACuAAAYCP7jCP6TCPzhCPwPAACWCPyfAAAsAAC2CP5RCP2PAAAMCP4fAAEkAAC2AACuAAASAACgCQoPCQBhCQAfAAAsAABWCQDRAAAMCQnVCQWLCQHNAAGoCQPJCQKTAAASCQOjCQNfAAB4AABWAAA-CQVTCQUjCQTfAABMAABWAAB2AAAgCQmNCQfJCQaTAAEWCQejCQdfAADOAABWAAA-CQlTCQkjCQjfAABMAABWAACgAACkAACiAACuCRUnCRTfCQshAAAsCRSRCRBjCQ4NCQxJAACCCQzTAAEkCQ3LCQ2VAAAUAACyAACoCRALCQ7TAAEkCQ_JCQ-VAAG6AACyAAAgAACcCRRTCRKNCRFJAAAQCRJLCRIVAAAUAACyAACgCRQJCRPLCROVAAASAACyAACcAACYAACUAACKAABWAACmCS1VCSOPCR3NCRaRAAAMCR2hCRtjCReJAABwCRmbCRhnAAF-CRjfAAAsCRlZAACyAAEaCRofAAAsCRqLAAGoCRsTAACWAABACRvnAAF-CR1TCRyLAAGoCR0JAAEWAACgAACEAABqCSNLCSKhCSDjCR8fAAAsCR-nAAF-CSAJAAGECSCTAACWAAAgCSFnAAF-CSJJCSITAAASAACEAAB-CSMRAAAMAABqAAAECS0fCSRhAAAsCSzRCSmNCSfjCSWJAADOCSeZCSZbAADiCSbLAAAUCSdTAAEkAABAAAAiCSlTCSiLAAAUCSkJAAAQAACgAACGCSyLCStjCSqJAAG6CSsTAAEkAAAgCSxTCSwJAAASAAB-AACGAAAEAABqAAA8AAAmCWiRCWhhCTsXCS7fAADwCS9PAAAwCTrVCTAnAACMCTWLCTDNAAAYCTJJCTGTAAASCTIjAABOAABMCTRdCTQTCTNZAABYCTPbAAAkAABWAAEgCTVTCTUjAAA-AAB-AAEgCTqNCTdJCTaTAAAgCTcjAAB2AABMCTlbCTkTCThZAAD2CTjdAAAkAAEaAAFGCTpTCTojAAA-AACgAAFCAAAIAAC2CVSdCUhbCT2VCTxfAAIACTzPAAGCCT1nAAGAAABECUMLCT5NAABQCUHJCUATCT9fAAH6CT_PAAFYAAC2CUGjCUDfAAH8CUFPAAFcAAC2AAC4CULjCUKTAAA-AAAgAAC6CUcJCUbNCUUTCURfAADMCUTPAAEWAAC2CUajCUXfAADOCUZPAAFaAAC2AAC4AAAYCUgjCUfTAAA-AAASAACgCUjZAABYCUnPCUmfAAAuAABWCVRnCU-jCU1NCUsJAACCCUuTAAA-CU0LCUzVCUyfAABeAABWAACyAACoCU9VCU8LCU5JAABOCU7TAAA-AAAgAACcAACyCVQTCVHJCVCNAAFSCVGVCVFLAAASAACcAACyCVPNCVOfCVNLCVMVAABeAACyAACgAABWAACYAACUAACmCWgVCV5PCVsNCVXfAAAuCVljCVaJAAFaCVgbCVdnAAGACVfZAACyAAEaCViLAAGoCVkTAAA-AABACVrTCVoJAAEWCVqLAAGoAACgAACGCV4LCVzjCVwJAABOCVyTAAA-AAAgCV3JCV2TAAASAACGAAB-AAAECWffCWSNCWHTCV-JAADMCWCbCWBZAADQAAAiCWELAABeCWGjAAA-AACgCWRjCWKJAADOCWObCWNZAADQAAAiCWQLAABeAABAAACGCWeLCWZjCWWJAABOCWYTAAA-AAAgCWdTCWcJAAASAAB-AACGAAAEAAA8AAAmAABoCXiXCWlPAAAwCXhVCWybCWtLCWqdAAAkCWsZAAD2AAEECWvdAAAkCWxZAAD2AAEECXgZCXNTCXALCW_fCW4jAADsCW6JAAASCW8NAAAYCW-dAABYAAB-AAFICXINCXHfCXEjAADsCXGJAAAgAACgAAFICXMnCXLdAABYAAAEAAAGCXfjCXYJCXXfCXSLAAD6CXUNAADOCXWdAABYAAAEAAFICXeLCXbNAAAYCXddAABYAAEAAAAOAAEGAAD8AAAWCYsdCYrnCYqVCXnZAABYCYJbCX6LCXrNAAAGCXzJCXuPAAGCCXwjAAEsCXyTAAASAAEGCX5jCX2PAAGCCX4TAAGYAAAgAAICCYEJCYDNCX-PAAGCCYAjAACCCYCTAAAcAAEGAAHQCYIjCYHTAAGYAAAOAACgCYpPCYaNCYRJCYOTAAEWCYQjAACCAAEGCYTLAAGoCYZjCYYTCYXfAABMAABWAAAOAACgCYoLCYnfCYijCYfJAAB4CYhTAABMAAAgCYmJCYlTAAASAAEGAAICAABWAAHQAAD8AAAWAAHqAABsCeBDCeAfCb1PCaGdCY7ZCY0hAAAyCY2XAAAiCY4RAAC-CY6nAAEaAACMCaFbCZGVCY_hAAHWCZBXAAAkCZDRAAGSCZFnAAHaAACMCZyJCZdTCZQLCZLnAAFCCZNhAAFmCZPRAAFeAACuCZWNCZThAAFoCZVRAAAQAACuCZcXCZZhAAD0CZbnAABEAAAIAAAYCZxjCZkLCZhhAAFkCZjRAAFgAACuCZqNCZnhAABwCZpRAAFiAACuCZwXCZthAAD0CZvRAAAaAACuAAAYAAC4CZ4XCZ1hAAD0CZ3RAAAaAACuCaANCZ7LAABQCZ_jCZ-TAABMAAASAACgCaEjCaDTAABMAAAgAAC6AABkCa4XCaJnAABECafNCaMhAAD0CaORAAAaCaeVCaRLAAAYCaZJCaUTAAAgCaYZCaXjAABSAAA-AADyCadjCacTAABMAACkAACgAACuCa3LCaihAAD0CawJCatVCasZCanTAAASCapjAAB4CarRAAAaAAA-AADyCavRAAAaAACuCayRAAAaCa2TCa1jAABMAAB-AAD-AAAECb0VCbbLCbIhCbBJCa-TAAASCbAjAAB4AACGCbDNAAG-CbHjCbGTAABMAAAgAAB-CbSTCbLJAAASCbRRCbONAAAUCbQjAABMAAB-AABqCbajCbVJAAB4CbZRCbYNAAAUAAAgAABqAACGCbzNCbqJCbjhCbgTAAFoCbijAABwAACGCbpRCbmTAAAQCbojAAFiAACGAABqCbyjCbtTAABMCbxbCbwZAACyAADyAABAAACgAAAEAAAmCdNdCdMVCchbCb6RAAGSCcghCb9XAAAkCcRLCcIjCcBJAAFkCcDnAAF-CcFNAABQCcHTAAHYAAAgCcKnAAF-CcQTCcNJAAASCcPNAABQAACCAACECcTnAAF-CcfNCcajCcXJAABwCcZTAAHYAADCCceTCcdJAAAcAACgAACEAAAIAADECdLZCckhAAAyCdKRCc5LCcwjCcpJAAHiCcrXAAAaCctNAAAUCcvTAAC0AAAgCc4TCczNAAAUCc1JAAASCc3nAAEaAACCAAEICc7nAAEaCdDjCdCNCc_TAAC0CdBJAAHeAADCAAAGCdJJCdINCdHTAAAQAAEIAAAGAACgAADEAABkAABICd_XCd-ZCd9VCdoLCdTRAAAaCdnhCdgjCdXJAAEOCdZnAAF-CdbNAAAYCddTAAB0CdfbAAEMAAEQCdiNAAAYCdmJCdlTAAASAAEIAAB-AADECd8NCd5hCdyjCdtRAAAaCdvTAAB0CdxJAABwAADCCd0nAAF-Cd4JCd3TAAAgAAEIAACgCd7RAAAaAADEAAAEAABIAADyAABmAABcCfrPCfqfCe7dCeenCeHZAAEaCedbCeKVAAHaCeYjCeTLCeOJAAEsCeSRCeRhAAAuAABoAAAWCeXRCeWhAAAuAABoAAAWCecRCebhAAAuAABoAAAWAABkCe6hCehRAAAuCe5XCe4VCelbAAAkCepjCeoZAAAiAABkCexLCewTCetNAAAYCevJAAASAACCAAEGCe3JCe2NCe1TAAAgAAEGAAAGAACgAAAWAAHqAABoCfjXCe-nAABECfihCfRNCfCRAAAuCfQVCfFLAAAYCfLjCfIJAABSCfKTAABMAAAOCfPJCfOTAAAgAAEGAACgAAAWCfhLCfURAAAuCfgVCfbJCfYTAAASCfajAAB4AAEGCffjCfeTAABMAAECAAB-AAAWAAAEAABoCfpRCfoVCfnhAAAuAABoAAAmAABsAABcCiBhCiARCh_VCg6XCgLbCfynAACMCf6LCf1dAAAkCf5fCf4ZAADQAADyAABcCgKNCgDJCf-dAAAkCgATAAAgCgCjAAB2AAEICgJfCgGZAADQCgIdAAAkAADyAABcAAAICgljCgOnAACMCgkfCgbLCgaZCgTJAABOCgVdAAAqCgXNAAAYCgZTAAA-AAEQAABkCgjNCgiZCgfJAAB2CghTAAA-AADCAABkAAAGAABcCg5TCgyLCgxfCgqNAAAYCgwZCgtJAAASCgvdAAAqAAB-AABkAABcCg2NCg1JAAAgAACgCg4nAACMAAAGAAEICh-dCh9fChabChNLChEJChBTAAASChDjAABOAAEIChGNAABQChMTChJnAAGAChLjAAA-AACCAAAgChZNChUJChRTAAAcChTjAAHgAAEIChYTChXjAAA-AACgAADCAAGQCh8ZChtLChmTChfJAAASChhNAABgChjjAAA-ChlnAAEaAACCChsjChpJAABOChrNAABgAAAgAAEIChvnAAEaCh7NCh2TChzJAAHcCh1jAAA-AACgCh6jCh5JAAHeAADCAACEAAAGAABkAABcAABmAABIAAAMAABoCqOdCqNnCmMXCjBPCiIZAAAiCi-bCiLVAAAkCibLCiUTCiPJAABACiRNAAAGCiTjAACEAAFKCiajCiXNAAAGCiZJAAEsAAA4AAC4CipjCieTAACECikRCijNCiiJAACCAAASAAAKCioJCinNAACCAAAKAAASCi9JCi0RCitfAABECizBCiwhAACMCiyDAAAMAABoAABcCi8DCi3fAABECi7BCi6hAACQAACuAABcAAAWAACgCjAfAABEAABWCkpVCjEbAAAkCjsZCjHfAAEaCjrBCjaJCjVhCjQjCjNNAACCCjPLAAG0AAAKCjSRAACMCjUDAAGcAAFICjZRCjYDAAAoAABoAAAuCjmDCjdRAAAoCjhTCjghAAGcAAAuCjlLCjkNAAAYAAFMAAFGCjqRCjphAACMAABoAAFIAABcCkOTCj9hCjwjAACECj4JCjzNAAAgCj3BCj2LAAASAAAKAABkCj8NCj7LAAAYAACgAAFKCkNBCkMDCkBjAACECkHJCkELAAASCkGNAAAgAAAKCkLLCkKNAAAYAAFKAACgAABoAABkCkkJCkjjCkaRCkThAACMCkZBCkWLAAG0CkYNAACCAAAKAABkCkiBCkhDCkeLAAG0CkgNAACCAAAKAAD8AABkAACUCkoLCknNAAAYAAFOAACoCmLfClcTClHRCkuhAACMCkwjAACECk8JCk7BCk4LCk1bAABACk3ZAAEaAACyCk6NAAAgAAAKAABIClGDClFNClAZAAEaClEbClDLAAAGAACgAACyAAFKAABoClbBClKZAAEaClabClVLClOJAABAClQNAAAGClUhClTDAAAsAAAWAACuClZDClYhAAAsAACuAAAWAACyAABICmKBClxhClgZAAEaClwbClpNClkLAAAGCloJClnjAACCAAC4AAASClvJClsRAACMCluDAAAsAAAWAAA4AACyCmJjCl-JCl1NAACCCl9RCl4ZAAEaCl8LCl7bAAEsAACyAAAKAACuCmIRCmBZAAEaCmHNCmGLCmFbAAAGAACyAAASAAA4AACuAAC4AABIAAC2Co2PCo1VCncjCmrbCmaLCmTJAAEsCmVfAAHaCmXNAAAGCmZTAAGYAAAgCmcTAAGYCmmRCmfhAAGACmhfAAHaCmlBCmkDAAAMAABoAABcCmqNCmpJAACCAADgAAAKCnDZCmufAAEaCm8hCmxTAAEmCm3LCm0JAAGeCm2NAAGUAAAgCm7NCm6JAACCAADgAAAKCnCRCnBBCnADAAAMAABoAABcAAIECnbfCnMRCnHhAAAuCnLBCnKDAAAMAABoAABkCnahCnPTAABMCnVJCnSLAAB4CnUNAACCAAAKCnZDCnYBAAAsAABkAAAaAAIEAABWCoIRCn5fCnghAAAuCnsJCnrTCnkbAAHaCnmZAAEaCnqBCnpDAAAMAABoAABkAAHCCn4NCn3LCnwbAAAGCnyZAAEaCn2DCn1BAAAMAABkAABoAACgAAFKCoHBCoAbCn9hAAGACn_DAAAMAABoCoGZCoDhAAE6CoFDAAAMAABoAABWAABcCo0hCohNCogTCoRbCoOLAAAGCoQJAAAcAACgCoXZCoUJAAESCoWLAAGUAACgCoffCoaJAAEgCoeBCodDAAAsAAAaAABkAABWAAHCCozJCoyDCorBCombAAGaCooZAAGcCoqfAAAsAABWCoxfCoubAAHaCowZAAEaAABkAABcAAAaAAFKAAIEAACsCqMfCqLBCpuNCpNhCo8ZAAEaCpMbCo_LAAAGCpHTCpGVCpDRAAGACpFDAAAsAAAaAACsCpLJCpKjAACCAAHCAADgAABiCptRCpcjCpZbCpSLAAAGCpUJAACCCpYTCpXDAAEkAABoAADgCpbZAAEaAABiCpsTCpjLCpgbAAAGCpiZAAEaAABiCprJCpqVCpnZAAEaCppbAAAcAABiAACsAACgAAHCAAIECqKVCqFRCpyZAAEaCqEbCp7jCp2TAAGYCp6JCp5LAAEsAAAKAAAgCqDJCp-hAAGACqCTCqBLAAASAAAKAAHCAAFKAABiCqJDCqIhAAAsAAIEAAAaAACsAAAwAABaAAA2AAAC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0635
