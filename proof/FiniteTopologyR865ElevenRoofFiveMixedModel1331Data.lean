module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1331

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 960, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [129], [130], [68], [257], [258], [132], [136], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨792, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1686, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨51856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297616, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52230, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296534, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540757, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786517, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299336, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303184, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨787790, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5126, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨51875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548869, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41104, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨540864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨545096, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨553987, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1307, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨553472, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4613, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨197379, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨430595, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364800, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196648, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨327752, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨197888, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨53840, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨425990, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1701, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨431104, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨909, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨197541, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨27021, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨26923, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨811, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223491, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨223653, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨295104, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54355, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197424, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨27136, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨201120, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4488, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41864, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238496, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248224, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659752, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655413, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590597, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656173, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40965, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨696368, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨671840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨41014, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360584, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨199008, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨4381, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30864, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨697856, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨27651, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨30725, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨365595, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360477, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43622, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43712, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨419328, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨6229, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨47184, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45568, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417840, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨46083, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395824, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨417957, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨417795, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨395941, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395779, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨52384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29891, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨674352, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨24773, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨29376, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨674816, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨24656, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426037, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696323, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨674307, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨49237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨658021, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2757, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365080, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393299, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨352280, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨199243, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨353584, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨330792, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨196635, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27696, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨789664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250443, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨306224, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨201355, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨361888, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨46128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365608, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54368, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨791648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329158, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨1422, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨198168, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332134, ⟨[(2,6), (4,6), (2,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨332224, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨4398, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨6246, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨543376, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660480, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427664, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589960, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201246, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨591264, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594984, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196750, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨361360, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661600, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53576, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨250208, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297990, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305664, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨330264, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨47203, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3270, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨430640, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592320, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44227, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353539, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨25931, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨352397, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨297352, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543112, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330894, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨42502, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨550406, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361734, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427525, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201864, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨200966, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨399366, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨295014, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540774, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328528, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨24675, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨328547, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨49997, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50789, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201107, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨399507, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨423056, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨44118, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199752, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨357000, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨356752, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨361379, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422560, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨352299, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365099, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨356910, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨360494, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202830, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨417942, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨361875, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550560, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426131, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨554032, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656776, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5173, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨356613, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨356662, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨199110, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨51485, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50510, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42270, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606280, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨630808, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨591110, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29797, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨29005, ⟨[(1,6), (4,6), (0,7), (3,7), (0,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨45355, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589870, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630827, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨330779, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨543750, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨632112, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨608512, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨51502, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨609320, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨589853, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543022, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52277, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45336, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4662, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨329043, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨394832, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨594456, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659739, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25416, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨395547, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨333853, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨299600, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397646, ⟨[(2,6), (4,6), (0,7), (3,7), (0,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨332117, ⟨[(1,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨661587, ⟨[(1,6), (2,6), (1,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198995, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656901, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671827, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨607571, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨632067, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨242712, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250952, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422917, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨398421, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201757, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨201013, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨393414, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨398528, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨330283, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨673360, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨657040, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42379, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨248968, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237707, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198285, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨299619, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399520, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨790856, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52371, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222048, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨659971, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353832, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨26208, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BloPAjdNAK6lAAFfAABkAAHnAAByAE_ZACKFAALXAAC2AAzVAAODAAAmAAQjAAIGAAiBAATJAAAGAAVLAAEOAAXTAABAAAdhAAcbAAbdAADYAADWAACSAAhRAAgHAABwAABIAABqAAkLAAEOAAyJAAnTAAA8AAthAAsbAArdAADeAADmAADkAAxRAAwHAABwAABIAABCAAAAABbRAA2hAAEiAA4HAABwABKjAA7LAACyABDJAA-BAAAGABADAAIEABCTAAA8AAA0ABJbABITABHdAADaAAHMAAAKAAG0ABSJABNTAAA8ABRdABQbAADeAACiAADcABaLABZTABWBAABAABYDAAAuAAD8AAEeAABIABxjABeLAACyABmJABhBAAAGABjDAAIEABlTAAA8AAA0ABwHABphAABKABvbABuTABtdAADaAAHIAAAKAAHGAAAyAB_TAB-dAB1bAADaAB3JAAA8AB9LAB6BAABAAB8DAAAuAADkAACSAADcACJhACIbACHdACEHAABKACGJAADeAAAIAADcAACiAABMADMjACNVAAIGACPXAAC2ACzdACYbACTTAADaACVJAADeACXLAACyAAAKACghACbRAAEiACdHAABKACfLAACyAAAyACsDAClJACkBAADyAACMACrHACoLAACyACqRAABwAAHGAAG0ACyRACvHAABwACxLAACyAAG-AAG2ADLDADEBAC3LAACyAC5JAADyAC_hAC8HAABKAC-RAAEiAAAyADDRADCHAABwAAHMAAHIADKTADHJAAA8ADJLAACyAAHSAADiAAASAEAhADPXAAC2ADtdADabADTTAADaADVJAADeADXRAAEiADZHAABKAAAIADsBADrDADeRAAEiADkJADhVAAB2ADjTAAA8AACiADqLADnTAAEWADpHAABKAAAIAACSAAB4AACMAD_VAD4BADxLAAEOAD3DAD0JAAB2AD2TAAA0AADWAAB4AD-TAD7LAAEOAD9JAAA8AACGAADiAADcAEgVAEDLAAEOAETJAESDAEHBAAB2AEJTAAA8AERRAEMXAAC2AEQdAEPHAABwAABIAADiAACIAAB4AEfBAEeHAEXRAABwAEdbAEcTAEbDAAA0AAB4AABqAACSAABIAACGAEwTAEjXAAC2AEvdAEmbAADaAEoJAAA8AEuDAEtLAEsBAAEWAACMAACSAAB4AADcAE-BAE9RAE0XAAC2AE8dAE7bAE4HAABwAE6JAADeAAEeAACiAADcAABMAAHwAJbVAHUTAFdXAFELAACQAFGJAAAWAFIjAADIAFYFAFRHAFMRAACaAFODAAFKAFQBAADuAAAAAFXbAFUBAADuAFWDAAFKAAAAAACSAFcBAFbDAAA0AAB4AACGAGzRAFyJAFhhAAFwAFjLAAAKAFtDAFmBAAA0AFoFAAAMAFsbAFrdAADeAAC6AACMAFvHAAAIAFxjAAHaAABIAGKLAF1hAAEKAF9BAF4DAAA0AF6FAABSAF8jAACyAAB4AGFFAGADAAAuAGCHAAAyAGEjAACyAAD8AGJbAGIdAAIoAAC6AACMAGeDAGNBAAA0AGVFAGQhAAEaAGSHAAEcAGUjAAIEAABIAGdbAGcdAGZhAAGGAGbHAAHgAAHOAAC6AACMAGobAGndAGihAAGGAGkHAAHgAGmjAAC0AABIAAC6AGyBAGxFAGsHAABWAGwhAGvjAABMAACSAAG0AACWAAAAAHTdAG-jAG3JAAHaAG5bAAC0AG9HAG8hAABKAACCAAHUAHOLAHBbAAIoAHJDAHEJAAAKAHGBAAA0AHIFAAAuAACMAHNFAHMBAABSAADkAAB4AHSHAHRhAABKAACCAACEAAC6AIKhAHfXAHYjAADIAHaHAABKAHcRAAD-AHeLAACQAACEAIJdAIIbAHzBAHqDAHlJAADeAHnHAABKAHpRAAFSAAAIAHsFAADYAHwLAHvjAACyAAB4AHyJAADeAAHWAH9LAH2jAACyAH4RAAEKAH6HAABKAH8JAADeAAAIAH_JAADeAIHDAIGFAIDHAABKAIFRAAEaAAAIAABAAAAAAAC-AAC6AJabAI5FAIaDAIPXAAFKAIZdAISJAADeAIULAAAuAIYHAIXRAAEcAACCAAHcAAC6AIsjAIdLAACyAIjJAIgdAADeAIiXAADIAAC6AIrRAImXAADIAIqBAIpdAADYAAC6AAAAAACCAI4BAIvJAAAGAI3RAI2HAIzXAACaAI1dAADYAAC6AAHcAACCAAIiAJZBAJKDAJBJAI-dAADeAJAXAAB0AAC6AJJRAJIHAJFXAACaAJHdAAFUAAC6AAHcAACCAJOLAJNjAACyAAB4AJYHAJXRAJSXAACaAJWJAJVdAADeAAC6AAHWAACCAAG-AABAAAC-AK5jAJ6DAJfLAACyAJtJAJiBAADyAJkFAAIEAJsTAJnXAAAWAJrdAJqbAADeAACMAAC6AABAAJ5bAJwFAAIEAJ4BAJ3TAJ0XAADQAJ2dAADMAAC6AAAKAAGkAAEQAKubAKtFAJ-LAACyAKUHAKJJAKCdAADeAKIXAKFTAAAWAKHBAAAGAAA0AAC6AKTBAKMdAADYAKSXAKPRAACaAKRTAADuAAAKAAC6AAAAAKgJAKXdAADeAKfXAKeRAKbTAAAWAKdBAAAGAAA0AAAyAAC6AKsTAKrRAKmXAKlBAADuAAAAAKqdAKpBAADYAAAAAAC6AAAyAAAKAAAmAK4FAK3BAK2TAKzLAACyAK1JAAAGAAEQAAC-AADCAAAmAAEsAXAXANvdAK-nAAAwALAfAAAEALCZAAC2AMkVALrTALGLAACQALIJAAAWALOFALLBAADuALNDAAFKAAAAALeBALRDAAA0ALdjALYHALVRAACaALXhAAGCAABGALchALbRAABMAAEkAAGUAABQALqjALlHALiRAACaALkhAAGCAABGALphALoRAABMAACeAACqAACGAMJRAL0DALxBALwbAACkAAC-ALzFAAFKAABAAMCjAL3LAACQAL5HAACaAL7hAABMAMBJAMAFAL_BAAAGAAGQAAGUAADwAMIBAMHFAMGbAADYAAC-AABQAABEAMjhAMSDAMRbAMOBAACkAMQFAAFKAABAAAC-AMajAMVHAAGCAMZJAMYbAADeAAC-AAAIAMiBAMhFAMeJAAAGAMgLAACQAAFMAABQAABEAABGANujANVhAM-TAM1RAMuBAMrDAABCAMtFAADuAAAmAMwbAABsAMyLAACcAM0JAAAWAAEQAM3bAABsAM5JAAAWAM9HAM8LAABIAAEQAAHUANUbANJBANCFAADYANIDANFLAAFyANHJAADeAAAKAAAmANTDANSFANNLAAAuANPHAAE4ANRJAADeAAAKAABAAAA0AAC-ANtRANYHAACaANgJANfLANcTAAAWANebAADeAAC-AAESANsLANrTANmBANlbAABsAAG0ANqFANpDAAAuAACoAACqAADwAAESAABGAABUANxZAAC2ARpVAO6TAN1LAACQAN3JAAAWAN9FAN6DAAFKAN8BAADuAAAAAOZBAOADAAA0AOMhAOHjAOERAABMAOGHAAGCAAEkAOLbAOKfAACwAABQAADAAOUHAOPRAACaAOTbAOSfAACwAABGAAGoAOYbAOXfAACwAAGUAAD0AOtjAOkHAOdRAACaAOfhAAGCAOjbAOifAACwAABGAAGmAOohAOnRAABMAACeAOsbAOrfAACwAACqAAD0AO5bAOyHAOxfAACwAADgAO4hAO3RAO2fAACwAADgAACeAABIAADAAQQRAO9HAACaAPlhAPALAACQAPSDAPDFAAFKAPRBAPMbAPHfAAFQAPJJAAB0APLjAABMAAFMAPOJAAB0APQjAABMAADAAABAAPUjAABMAPiBAPbJAPYFAAAGAPanAAFOAAB4APhbAPgFAPffAACMAAFMAAHWAADAAPknAAFOAAIiAP7JAPsDAPpFAAFKAPrBAAB0AABAAPuLAACQAP2FAPxBAAAGAP1bAP0fAAAsAAGQAAGOAP6bAP5fAAAsAAGUAAGSAP9LAACQAQHDAQGbAQBFAAFKAQFBAQEfAAFQAADwAABAAAD0AQPFAQObAQNBAQMfAACMAADwAAAAAAD0AAHWAREhAQTLAACQAQtJAQgBAQXDAAB0AQZFAAAGAQfHAQcnAAEwAQejAAGCAAB4AAEkAQsFAQjDAAFKAQrHAQmjAAGCAQqbAQpfAAAsAABEAADMAABeAABAARDHAQwjAAGCAQ6DAQ5bAQ0FAAFKAQ4BAQ3fAAFQAAFMAABAAADAARCBARBbARAFAQ_fAACMAAFMAAHWAADAAAAAAAAIARobARXFARIDAAFKAROJARLBAAAGARNfAAAsAABGARQLAACQARWHARVBARUfAACMAABGAAAAAAAIARnBARcDARbfAAFQAABGAReLAACQARmHARljARkJARjfAAAsAABGAAHWAAFoAAEkAABAAAGGAUfTASyRARtHAACaASdjASILARxhAACcAR9FAR0BAADuAR2DAAAuAR4JAAAWAR8bAR7fAACwAACoAAD0AR_JAAAWASDBASCDAADqAAAmASHbASGfAACwAACqAAD0ASWhASPBASMFAADuASODAABCAAAmASRJAAAWASVDASUFAAGqAAGkAAAAASYJAAAWAScbASbfAACwAAESAAD0ASxfASgbAACwASqBASjJAAAWASpLASmFAADuASoDAADqAAAmAADAASwnAStJAAAWASvhAAFOAAD0AAEsAABUAT8hATbFAS2BAADuATGDAS5LAAAuAS9jAS8HAAE4AAAyAS_JAAAWATFbATEHATDfAACwAABUAAAyAADAATSbATJJAAAWATRHATQLATNjAABIATPfAACwAABUAAAAAAA6ATajATVJAAAWATZLATYHAABIAAA6AAAAAADMAT7DATeJAAAWATqLAThBAADqATljATkHAABIAACeATpbATofAACwAABUAAH8AT0bATzHATyBATvjAAD2ATxfAACwAABUAAGkAAAyAT6BAT5jAT4HAAD2AAAyAADAAAGkAAAmAUKFAUJfAUAbAACwAUGLAUDBAADuAUFDAAAuAAFSAUIJAAAWAAD4AABGAUeDAUNJAAAWAUVLAUQBAADqAUUbAUTfAACwAABGAAGmAUdbAUcjAUbHAUafAACwAABGAAAyAABMAAD4AAAmAWbjAVShAU9LAUuDAUlFAAAuAUtBAUoHAABIAUqRAACcAUsJAAAAAAAIAABAAUwnAABmAU8bAU7BAU6FAU1HAABIAU3JAAAGAU5RAACcAAAIAAAmAAA0AAA-AVRJAVMDAVFFAVCHAAE4AVERAAGqAAAyAVLBAVIHAAD8AVKRAAHuAAAyAABAAVQBAVPFAAAGAAAmAAA0AAAKAWSbAVzFAVkLAVXDAAAuAVjBAVaJAAAGAVgHAVdRAACaAVffAACMAABGAVifAACMAADwAAA0AVuHAVtJAVoBAAAGAVqRAACaAVsfAAAsAABGAAAKAVyJAVxfAAAsAAESAAAKAWRDAWAJAV3fAAAsAV_RAV6HAACaAV-LAV9BAAAAAABAAAESAABGAWKHAWJBAWILAWFRAACaAWHfAACOAABGAAAKAABAAWQBAWPLAWOfAACOAADwAAAKAABAAAAmAWaRAWVHAACaAWZLAWYnAABmAAA-AAImAAGGAW_bAWwFAWvfAWgJAAAsAWoHAWjBAACMAWnDAWmLAAAuAAAKAAA0AWuLAWrBAACMAWtDAAAuAAA0AAAKAABUAW-BAW9DAW8fAW1LAACOAW5HAW4JAAAsAAAKAW7JAAAsAAAKAABUAAAmAABAAAC0AZ2dAZzZAXEnAAAwAXGfAAAEAYMFAXpTAXKBAABAAXMJAAA8AXiLAXPVAAEOAXZRAXSHAABwAXYjAXVhAABuAXXDAAAuAAHCAADIAXbDAAAuAXhhAXgjAXfHAABIAAA6AADIAAD-AXkbAADaAXoVAXnDAAAmAAAAAAEGAYBVAXsDAAAmAXwBAXvbAADYAAFEAYAjAX5hAX0LAAEOAX2HAAFmAX4RAABMAABeAX9HAX8RAABwAAD-AX_LAAEOAAIIAADQAYLbAYEBAADYAYKDAYHLAAAuAYJJAADeAAAKAAA0AAFEAZSVAYrTAYQLAAEOAYSJAAA8AYgBAYVDAAA0AYfjAYahAYZbAADaAACWAYeHAYdRAABwAAD-AAGUAABQAYqjAYlhAYkbAADaAACMAYpHAYobAADaAACMAACqAACGAZRbAZADAYvBAADUAYxJAADeAY7hAY0LAAEOAY6jAY3HAAFmAY5RAABMAAAIAACGAY_HAY-RAABwAACIAACqAZQjAZJhAZEHAAFmAZGRAABMAZIJAADeAAAIAZNHAZMRAABwAAD-AZPLAAEOAAGUAABQAAFEAZyDAZdTAZWJAAA8AZYbAADaAZcLAZbBAAEWAACMAAEGAZxjAZwbAZhJAADeAZpHAZoLAZlRAABwAZnhAABIAAD-AAAKAZvhAZuLAZtRAABuAAAIAAAKAAFGAAFEAADIAAFCAZ1nAAAwAAAeAgEZAcpVAa-TAZ7JAAA8AZ9LAAEOAarjAaahAaPDAaCFAAAmAaEBAAA0AaGnAAEsAaObAaJHAAFmAaLRAABMAaNfAAC-AAGsAAAqAaRnAAEsAaTHAAFmAaZBAaWFAABAAaYRAABMAAHQAAAAAacnAAEsAaqRAafHAABwAalBAaiDAAA0AakFAABAAAG-AapFAaoDAAAmAAAAAAHOAAD-Aa1DAauFAAAmAawBAAA0Aa0bAazfAAC-AADgAADAAa9BAa4FAABAAa8fAa7bAAC-AADAAABQAAAAAbyRAbBHAABwAbDLAAEOAbdjAbGhAABMAbcbAbTBAbMDAbLJAAB2AAFGAbQFAbPJAAAGAAFGAbSnAAEsAAG-AbbDAbWFAAAmAbaJAbZfAAAsAADiAAFGAAIIAABsAbxJAboDAbhBAAB2AbjFAAAmAbnbAbmfAAAsAADiAABsAbwBAbrFAAAGAbvfAbubAAAsAABsAABQAADQAADGAcohAb1LAAEOAcTjAb4HAAFmAcIDAb7FAAAmAcBBAcAbAb_JAAB2AAAIAABsAcHbAcGJAcFfAAAsAADiAAAIAABsAcSBAcRbAcOFAcNJAAAGAAAIAcQnAAEsAAHQAABsAABeAcnJAceBAcXFAAAGAcZDAAB2AcdfAccbAAAsAABsAABQAcmDAchFAAAmAclbAckfAAAsAADiAABsAADQAADGAAD-AelTAdmRActHAABwAdljAdMhAcxLAABuAc_DAc0BAABCAc2FAAFoAc8bAc5fAAC-Ac7JAAA8AAHSAc-JAAA8AAEAAdFFAdCBAABAAdEJAAA8AAAAAdLfAdIbAAC-AdKJAAA8AAEAAAASAdkLAdZDAdQBAAEWAdSFAAAuAdUJAAA8AdYbAdXfAAC-AACqAAD0AdbJAAA8AdjBAdeFAABAAdifAdhbAAC-AAD0AAASAAHCAAD6AADIAekhAeHDAeGjAd5LAdsBAAEWAduFAAAuAdwnAABmAd4bAdzJAAA8Ad1HAABIAd3fAAC-AAGsAAAqAeFHAd8JAAA8Ad-BAAEIAeAFAAE4AeEbAeDfAAC-AAHSAAEAAAAyAADIAeVFAeKBAABAAeMJAAA8AeUbAeTHAeSjAeRLAABIAAAAAADIAAA6AACkAejfAeinAeZJAAA8AebHAAEwAehBAegLAefjAABmAADIAAAyAAA6AAHEAAASAAD-AgDjAgCbAfVLAe-DAerFAAAuAetnAABmAe9BAe2hAexHAABIAezJAAAAAe1RAABuAAAIAe8RAe5HAABwAe7JAAAAAAFGAAD-AAEqAfAnAABmAfUFAfLRAfKBAfFJAAAGAfHHAABwAfJhAABuAAFGAAA0AfThAfSBAfPJAAAGAfRHAABIAAAIAAA0AAD-AAHEAfpHAfoJAfZRAABwAfnhAfgFAfdBAAAGAffDAAE4AAA0AfifAAAsAfmDAflBAAD8AADiAAASAAD-AAAKAgBhAgARAf1DAfuFAAFoAf0JAfxBAAF6AfzfAAAsAADiAAAKAf_BAf6FAf5JAAAGAAAKAf-fAf9JAAAsAAAKAAASAAA0AAAyAAD6AABsAADIAjcfAjbnAh2bAgtjAgKLAABmAggVAgNTAACiAgTHAgQhAAEwAgSRAAGiAAD-AgVJAAAsAgbBAgYDAADkAgaFAACMAAHWAgfDAgeFAAB4AABAAAAAAgiJAAAsAgoBAglDAADkAgnFAACMAAAmAgsDAgrFAAB4AAGkAAAAAhXhAhEFAgxJAAAsAgzBAACMAg9DAg8VAg3RAAG2Ag5HAAEwAg7TAAFeAAAIAADIAhDTAhARAAIWAhCHAAEwAAHiAADQAhWDAhHJAAAsAhRTAhKRAAIWAhOBAhNVAAA0AADIAhQHAAEwAACeAhVLAhUBAACOAABAAADGAAFqAhZJAAAsAhnHAhmRAhdTAAB8AhlLAhiDAhhVAAAyAADIAhkVAAAyAADIAADGAAD-Ah1TAh0VAhvBAhsDAAA0AhuFAACMAAFqAhzDAhyFAAFeAAHkAAD8AADIAAFGAjEjAinhAiOFAh7LAABmAiHVAiGTAh_BAAHwAiBDAAB4AiDHAAEwAiFJAAIMAAAAAABsAiJDAAB4AiNBAiMJAAAGAAEAAACkAiQLAABmAicVAibTAiUHAAEwAiaBAiXDAAA0AiZRAABMAAEkAACmAABsAimBAifHAAEwAilTAikDAijRAABCAAAyAAAmAABsAACmAjDTAi6VAizFAisJAAIMAiuBAAHwAiwDAAB4AiyLAABmAAAAAi5RAi2HAAGiAi4JAAIMAAD0AAD-Ai8LAABmAjCJAjBRAjAHAAAIAAD6AAD-AAEAAABsAjaVAjZTAjQBAjNFAjKLAABSAjMJAAAGAADAAjPDAAA0AAFqAjYDAjXFAjULAAAuAjWJAAAMAADAAACmAADMAABsAADIAAAeAAAYBDBLAwMJAnLZAjiVAAEOAjkTAAA8AlojAknDAjoFAAAuAkAfAjrlAADEAjtbAAAsAj3hAjwRAABuAjyHAABIAj2dAj1XAAC6AACaAAHgAj7RAj6HAABwAABKAj_dAj-XAAC6AAD-AAGGAkCBAAAAAkEnAABmAkYdAkXbAkQhAkJlAADAAkLHAABIAkNRAABuAkPXAACgAACaAkSlAADAAkWRAkVHAABwAABKAACIAACMAkmXAkfRAkchAABuAkeHAABwAAGyAklbAkkHAkjhAABIAACIAAF2AAAqAADiAkpnAABmAlHRAkyfAktlAADEAkvHAABwAkxhAABuAABKAk2FAk1BAAAGAAA0AlAXAk_bAk6hAABuAk8HAABwAk-dAACgAAGyAAFeAlGdAlFbAlElAADAAAFCAAFeAAASAlLFAlKBAAAGAAA0AlddAlUfAlPlAADEAlThAlSHAABIAAAkAAG2AlchAlbbAlYlAADAAlaHAABIAAAkAAFeAAG2AlnXAlmbAlhfAAAsAllHAlkhAABIAAG2AAGuAAFgAAHEAmEXAlxfAlsbAAAsAlulAAAYAlwdAAC6AAC0Al3FAl0BAAAGAl2DAAAuAAA0Al_nAl6lAAAeAl-DAl9BAAAAAAFkAABQAmDDAmCBAAAAAAHwAAB4Am4DAmfHAmIFAAAuAmUbAmLfAAAsAmNBAAAAAmTnAmQhAAEwAmSRAABwAABMAAHwAmWBAAAAAmenAmdlAmahAAEwAmcRAABwAABMAADIAAHwAm3hAmqbAmjFAAAuAmlBAAAAAmpnAmoRAACCAACaAAHwAm2dAmtBAAAAAmvFAAAuAm1fAm0RAmzlAABGAADIAACaAACMAABsAAGCAnKBAm7FAAAGAnJnAnIlAnDHAnAhAAEwAnCRAABwAABMAnHRAnGhAACCAAGCAACaAADIAAB4AAA0AqzfAn2jAnPlAADEAnRnAABmAnxRAnYTAnVHAAAIAnXhAABqAABKAnmBAnbDAAAAAnlXAnidAnfVAADSAnhFAAAGAAAmAnkbAAAsAAA-AAAeAnwFAnpDAAAuAnvVAnsHAAAyAnuhAABMAABKAAA0AABAAn1HAn0hAABIAACCAAIcApEVAn_DAn6FAAAuAn8BAAAAAn-TAAAKAABAAohXAoCTAAAKAoYnAoNhAoGHAAEwAoIbAAAsAoKRAAE0AoMdAADSAAHgAoPdAADSAoRlAAECAoVRAoUHAAAyAABKAoXbAAAsAAGGAoadAADSAoeRAodbAAAsAAA-AogbAAAsAAA-Ao1RAokTAAAKAownAonhAAE0AotBAoqFAAAGAosHAAAyAAGWAovHAAAyAAD2Ao0BAozFAAAGAAB4AAIiAo9hAo8HAo5nAAEwAo7lAACYAAAeAACaApDFApABAAAGApCTAAAKAABCAAFoAqynApHbAAAsAp7XApYTApLdAAAOApNlAAAQApTBApQFAAAGApSDAAAAAAAmApXDApWFAAAuAAH8AADMApqFAplHApchAAEwApkRApfdAAB6AphBAAAGApjDAAAuAAA0AABMApnBAAAGAppDAAAuAAA0Ap2RApxHApudAAB6ApwlAAFYAAC0Ap1BAp0DAAAAAAAmAABAAp6DAp5BAAAAAABAAAAmAqbhAqMFAp_HAAEwAqBBAAAGAqDDAAAuAqLdAqKTAqJRAqIlAAE6AADIAACaAAA0AACkAqalAqPHAACYAqTBAqSDAAAAAAAmAqZdAqYTAqXRAAE6AACaAABAAACmAADIAqnDAqmRAqfBAAAAAqhFAAAuAqlTAqkHAAAIAAGCAABAAABMAqxRAqwFAqrBAAAGAqvTAquHAAAIAAGCAAA0AAAmAABMAAEsAtLnAsGFAq3jAABmArnVAq6TAAAKArSXArFHAq-hAAEwArADAAAuArCRAAAyArEBAAAGAABCArJdArIbAACsAAC-ArRRArMhAAE0ArOBAAAGArQDAAAuAAEEAAE-ArcHArVDAAAuArblArabArZdAACsAAC6AAC-AAAYArmRArfDAAAuArllArkdArjbAACsAAC-AAC6AAAYAACaAsFlArqBAAAGArsDAAAuAr0dArzTArwXAAEoArybAACsAADCAAA0Ar-HAr9TAr8XAr5hAAEwAr7RAAAIAABMAAC6AAA0AsERAsDXAsChAAD-AAH6AAC6AAE-AABUAsuVAsJTAAAKAsdXAsWRAsNhAAE0AsPjAABmAsVBAsSHAAAyAsUlAAECAABKAABAAsYlAAECAscHAsbhAAEwAABGAAAgAsnRAsmbAshjAABmAsllAskdAACsAAC6AAAYAAC-AstlAssdAsrbAACsAAC-AAC6AAAYAswjAABmAtKlAtJDAs4dAs1bAACsAs3BAAAAAACMAs6BAAAAAtIXAtDHAtCTAs_hAAEwAtBRAAAIAABMAABAAtHRAtGhAAD-AAH6AAE-AAC6AAAmAABUAuLTAtOVAAAKAuKjAtvRAtWBAtTDAAAAAtVFAAAGAAAmAtkXAtZhAABqAtfbAtcdAABsAteHAAAIAAGyAtjDAtiFAAAuAACMAADCAtudAttlAtobAADAAtsDAtrFAAAuAACMAADCAAAYAAC6AuFlAuAdAt5DAt0BAAAAAt2bAADAAt4FAAAuAACMAt7bAADAAt_BAt-FAAAGAAAmAADCAuEHAuDXAADGAAC6AAA2AuJHAuIhAABIAABGAAAgAAEsAwLbAvWlAuldAuQjAADAAukVAuXDAuUBAAAAAuWFAAAuAABAAufhAuaHAAD0AueBAudFAAAGAAB4AAIiAujBAuiFAAAGAAB4AAIiAAEsAvBFAu0HAupDAAAuAuzXAuwVAuthAAD6AuvRAAAyAACCAuyBAAAGAAA0AAC6AvARAu3BAAAGAu9jAu8XAu7hAAD-AAGyAAC6Au_DAAAuAAIiAAA2AvVBAvEDAAAAAvUVAvNRAvMXAvJhAAD-AvLHAAAyAAGyAAC6AvTHAvShAvRXAAD6AAC6AACCAAA2AAAmAABAAwKXAv3RAvqVAvfDAvcBAAAAAveFAAAuAABAAvljAviHAAAyAvkhAABMAABKAvpBAvoFAAAGAABQAABEAv2jAvxBAvuDAAAAAvwFAAAGAAAmAv1DAv0FAAAuAABAAAA0AABUAwJHAwIhAv7jAABIAwDDAwCVAv_BAAAAAwBFAAAuAABAAABUAwHBAwGFAAAGAABQAABEAABGAAAgAAAYAAC-A5uHAyVVAwQZAAEOAxgXAwTRAAAyAwZlAwWhAAD6AwYnAAECAACCAxBhAwcnAAEwAwwfAwfdAADSAwpBAwobAwjDAACOAwlFAACMAwnjAABIAAB4AADeAwvFAwsDAAAuAwujAABIAADyAAAaAxATAw5FAw0BAABSAw2DAAAuAw4jAABIAADyAw_BAw8DAAA0Aw-jAABIAABQAAAcAAHmAxfTAxWFAxNdAxMnAxHBAABSAxJDAAAuAxLjAABmAADyAACCAxPBAABSAxRDAAAuAxVjAxUnAABmAACCAADyAxeBAxZDAAA0AxdjAxcnAABmAACCAAFoAAHqAAFwAyUTAxjRAAAyAx_hAxuFAxnjAABIAxpDAAAuAxrBAABSAxtnAAEwAAHsAx-BAx3fAxyjAABIAx0DAAA0Ax2lAACYAAFqAx9lAx8bAx7dAAImAAC6AAC8AAAYAAC4AyTlAyKBAyDFAABSAyJnAyGjAABmAyIDAAA0AAFoAACCAySnAyNjAABmAyRFAyQDAAAuAAHuAAC4AACCAAD-AAAWA2FjAz0DAyZFAAAuAzXBAy4TAydZAAEWAynfAyghAABIAyibAACOAykRAABeAymnAABmAACCAyvXAyqhAABIAysRAABeAyulAADQAABGAyxhAABIAy3lAy2dAy1bAADMAAC8AAC6AAAYAzGfAy7hAABIAzFXAy-lAADEAzERAzBbAACOAzDdAAB6AADeAAFwAAAWAzQZAzJRAABwAzLhAABIAzPlAzOXAAIaAAAWAAFwAzWbAzVlAzUdAADMAABOAAHmAAC-AzZnAABmAzzdAzoZAznlAzefAADEAzghAABIAzkTAzjbAAGMAACMAzmRAABwAACIAAAcAzylAzrfAADEAzxTAzwXAzvbAABsAACMAAC4AABAAAAcAAAaA0ofAz3hAABIA0ZXAz6lAADEA0IRAz9dAAB6Az_ZAABwA0HFA0GbA0DBAACMA0FTAAB8AAA0AADeAAAmA0YBA0XTA0QFA0NdAADiA0PbAACMAADeA0WZA0TbAAC-A0VdAAC6AADeAAAmAAFwAAHYA0nBA0iRA0hTA0eFAABWA0gZAABwAAAmAAAWA0knAABmA0mlAADEAAD-AAB0A1YZA0rnAABmA1FFA08BA0vTAABAA07XA0yRAABwA04bA01lAAIaA03hAABIAAFwA06hAABIAAIWAAAWA0-hAABIA1ARAABwA1ElA1DXAAIaAAB0AAHYA1PXA1IlAAIaA1OBA1LRAABwA1NhAABIAAFiAAAcA1XdA1WlA1VTA1UbAAGMAAGAAAAWAAFCAAASA16XA1rTA1kBA1jFA1eRAABWA1gnAABmA1ihAABIAACCAAAmA1qdA1nhAABIA1pbAABsAADCAABoA15bA14FA1vhAABIA13BA12dA1zRAABaA11lAADKAABGAABOAAA0AAAmAAC-A2EFA2DbA2CBA2BlA2AdAADKAAC6AAAYAAB0AAC8AAAmA31DA3STA2hZA2KRAABwA2ghA2NBAAEWA2PFAAAuA2ddA2WbA2TlAAGEA2VnAAA-AAAcA2cfA2ZlAACYA2bXAAC6AADIAACMA2fnAAEwAAAaAABMA29XA24RA2tfA2mdAAB6A2oBAABeA2qlAAFYA2sFAAAuAAH-A2vBAABeA2xFAAAuA23dA22lA21nAAFaAAEsAABUAADoA28hA27nAAEwAAEsAABMA3RlA3KhA3BfAACYA3DFAAAuA3JdA3IBA3HbAAGOAAC8AAC4AAC6A3QRA3NBAABeA3PFAAAuAAC4AABMAADIA30lA3hnA3WhAAEwA3gXA3fRA3aZAAAeA3cdAAFaA3efAAFYAABOAABMAAAWA3zdA3yZA3lRAABwA3pfA3oXAAAYAAAWA3rFAAAuA3xBA3wbA3vhAAGOAABMAACiAAHwAAEsAAIKAAHaA5HBA4sFA4NTA36RAABWA38ZAABAA4MnA4BfA4AhAAEwAABMA4LlA4IdA4FbAAAqA4HXAAEqAAC8A4KhAAEwAABMAABUAAEsA4rlA4qXA4bZA4SRAABwA4UfAAAYA4WnAAAeA4abA4ZdAACmAAIKAACiA4pnA4idA4fRAAFaA4hhAAEwAABMA4ofA4lhAACYA4nRAAFYAABMAABOAAEsAAAWAAHaA44lA43nA42ZA4xXAAAeA4zhAAEwA41RAABwAABMAAAmAAB4A5GfA5FXA5EnA5BRA4-dAAB6A5AZAABwAAAmA5DhAAEwAABMAAB4AADIAABQA5tlA5cnA5bXA5MZAAAeA5SfA5PRAAFYA5RhAACYAABMA5adA5VRAAFaA5ZTA5YbAABsAADCAAA0AABoAAB0A5sdA5rZA5ifA5hXAAAYAAB0A5qTA5pbA5mRAABwA5ohAAGEAABMAADkAAA0AAEsAAHyAADyA8-ZA5xVAAEOA8hTA7IBA6dXA6AlA53jAAIaA55fAAAYA57nAAAeA59FAABAA5_DAAEWAAB4A6SbA6DdAABsA6FDAAEWA6HFAABAA6RhA6ORA6LjAABuA6NfAAC-AABQA6QfAAC-AAGuAABKA6chA6VFAABAA6XDAAEWA6bfA6adAAC6AADeAAAiAABKA6zjA6gDAAEWA6iFAABAA6qfA6pRA6mhAABuA6olAADEAABKAACaA6yRA6xbA6wdA6vlAAGMAAFCAAASAAGAAACaA7HhA62FAABAA64DAAEWA6-fA69nA68RAACCAACaAAB4A7GlA7FdA7ERA7DbAAGGAAGAAACaAAASAABQAAGCA8ClA7jXA7MfAAAYA7OnAAAeA7adA7RbAABsA7ZhA7UjAAIaA7YDA7XFAAAuAACMAADkAAG0A7iFA7dDAAAuA7hhA7gRAAD-AAA6AAGyAAAaA8BDA7ujA7nFAAAuA7pfAADEA7tdA7sbAAGMAACMAADoA8AhA7_RA74bA7zfAABGA71dAAGGA73FAAAuAADoA76FAAAuA7-dA79fAABGAACMAADeAACaAAGCAAB0A8ghA8bDA8GFAAAuA8anA8RbA8KRAACCA8QXA8NdAAA-A8PfAAC-AADoAACaA8ZfA8URAACCA8YXA8XdAAC6AADeAACaAAAiAAAcA8fjA8eRAABuAAA6AADyAABKA89XA82lA8ljAAIaA8nnAAAeA81hA80dA8rfAAAYA8vFA8uRAAD-AAAIA8zDA8yRAAD-AAAIAAB4AAIKAAEeA88hA87jA86RAABuAAAIAAHaAABKAAAWBAYfA-lnA9CjAABmA-AXA9ZVA9GdAADSA9IlAAECA9YhA9LRAAE0A9TBA9STA9PDAAA0A9RFAABSAAHoAAAIA9XFA9WDAAAuAADyAACeAABKA95TA9oBA9hFA9edAADiA9gbAACMAADeA9nDA9kbAACOA9mdAAAoAADeAAAmA90hA9vRA9sbAAIWA9udAAHIAADeA9zDA9yFAAAuAACeAAA6A94DA93FAAAuAAIAAAD8A9_hA9-RA99lAAD-AAHaAAAIAAEeA-WhA-VRA-EVAAE0A-QBA-PTA-IFAACIA-ODA-LbAACOA-NlAAGKAADIAAAmAAAWA-UDA-TFAAAuAAC4AAB0AACaA-gBA-fTA-eVA-bFAABSA-dDAAA0AAGWAAGCAAAWA-kDA-jFAAAuAAC4AAD8A_jBA_ETA-xlA-qjAADEA-wVA-tDAAA0A-vFAABSAAB4AAEsA_DRA_ChA-7jA-2DAABCA-4FAABYA-6VAABMAAAmA_BVA--DAAA0A_AFAABSAAB4AAEsAABKAAIcA_ihA_hRA_gXA_VVA_KlAAD-A_MdAADSA_UbA_PDAACOA_RFAACMA_TjAABMAAB4AAA-A_fjA_cbA_ZDAACOA_bFAACMAAAmA_edAACAAAA-AAEsAAAWAAAIAAHcBAHFA_mDAAAuA_6jA_3RA_0hA_rVAABMA_zXA_udAACAA_ybA_xTAAB-AAA0AAA4AAB0A_2lAADEAABKA_5lAADEAAIcBAGXBAFRBAEdBADTBAClBABhAAD-AAD8AADyAAIiAAHyAAHeAAHsBAXRBAQjBAPXBAOhBANlAADEAAAcAAHOAAC4BAWXBAVVBAUdAADSAAAaAAEsAAC4AACeBCSlBCBdBBYXBA9nBAeVAAECBAuFBAhjAABmBApRBAkhAAD-BAoTBAnbAABsAAH4AAEeBAtTBAsbAABsAAHUAAAIBA4RBAxhAAD-BAzjAABmBA3TBA2bAABsAAH4AAEeBA8bBA7TAABsAAAIAAHUBBTTBBAbAABsBBOBBBHjBBGRBBFhAAD-AAG0AAHUBBNVBBKDAAA0BBMFAABSAAB4AAEsBBSRBBRhAAD-AAG0AAHUBBXhBBWRAAD-AAAIAAHcBCAbBB_TBByBBBnVBBeFAABSBBgjAAC0BBiDAAA0BBmRBBlhAAGGAAGWAACaBBtjBBqFAADKBBsDAADMAAAmBBxhBBwRAAGGAACaAAGCBB-FBB1DAAAuBB9VBB4jAAC0BB8RBB7hAAGGAAD8AACaAAB0AAC4AAAWAAC8BCRRBCQXBCNnBCGVAAECBCMTBCJjAABmBCLhAAD-AAH6AABOBCPhAAD-AAGyAAC6AAE-BDARBC_TBC-XBC9hBCsjBCZnAABmBChBBCcDAABCBCeFAABYBCgVAABMAAAmBCrFBCqbBClDAAAuBCnVAABMBCpdAABsAABoAAAiAAAcBC8VBC1FBCwnAAE0BCyBAABSBC0DAAAuAADyBC5BBC4DAAA0AABQBC7nAAE0AAAcAABUAABKAAAYAAHmAAAgBXLJBN8HBGjZBDGTAAA8BDIRAABwBEyhBDlVBDMjAAFmBDklBDPfAACYBDRnAAEwBDbFBDUBAAAGBDWDAAAmBDadBDZbAAD0AADkAACUBDjdBDiDBDfBAAB2BDhbAAD0AACMAAB4AACUAACyBExXBEKlBDpfAAAYBD3FBDsBAAAGBDunAAAeBD2DBDxjAAE4BD1bBD0dAACgAACUAACiAAA0BD5nAAAeBEDdBD8bAACgBECBBEBDBEAjAAD8AACiAAFeAACMBEJDBEIBBEHjAAD8AACUAAF4AAACBEebBENfAAAsBEVFBEQBAAAGBEUjBETDAAE4AAA0AACyBEdDBEcjBEZdAACgBEbBAAD8AAF4AACyAAFsBEwdBEhfAAC6BEpFBEojBElBAAAGBEnDAAE4AAA0AACyBEvDBEujBEtBAAD8AACMAACyAAFeAAIoAACQBGAXBFjVBFGdBE3bAACgBE5fAAC6BFFnBE8jAADcBFCDBE_FAAAmBFBBAAB2AACMBFElAAAeAACyAAIWBFMlBFJjAADIBFLnAAAeAACUBFYDBFXbBFQBAAB2BFWjBFTFAAAmBFVnAAEsAACIAACyAAGGBFijBFhBBFcFAAAGBFgfBFfbAAAsAAGGAAACAAF0AACyBF_lBF6bBFnfAAAYBFpdAACgBFxFBFwjBFtDAAFqBFvBAAAGAAA0AABMBFznAAAeBF5DBF4BBF3jAAF8AABMAACIAAACBF8fAAAYBF-nAAAeAAIWAAEKBGiVBGhjBGSDBGLbBGGBAAB2BGInAAEsBGKFAAAmAACIBGNFAAAmBGPBAAB2BGRnAAEsAACIBGglBGddBGWbAAF-BGYfAABUBGcBBGbFAAAGAACuAADqBGfnAAEsAAHIAAD-AACcAACQBKVfBJMXBHRTBGolAAAQBGqdAAAOBG8nBGtbAAAsBG7jBGwVAAIMBG2FBGzBAAAGBG1DAAB4AAFyBG4hAAEwBG6RAAAIAAEKAACyBHQVBHFDBHARAAAIBHEjBHDhAAEeAACCAACUBHPjBHIRAAAIBHOFBHLBAAAGBHNbAAAsAAFyAAFuAACUAAEYBITnBHUhAAEwBHmRBHXdAAB6BHjVBHeDBHbFAAEcBHdBAAA6AABABHgjAAGiBHilAAFYAACyBHlbAAAsAAIoBHobAAAsBIEVBH3jBHyFBHtDAAB4BHvBAAAGBHxdAADcAAFyBH0lAADIBH2dAADcAAGGBH_DBH-dBH7FAAASBH9BAAIeAABAAAIgBIDBBICFAAAGAAFoAABCBISjBINDBIIFAAB4BIMBBILlAAGeAAEKAABABIRBBIQFAAAGAAAmAAA0AABMBIzlBIiFBIXBAAAGBIdDBIaVAAFCBIcjAABQAAEsBIhjBIgVAADIAAA0AAIiBIyBBIrDBImjAAGeBIoRAAFYBIqhAACYAACCBIxdBIuRAAB6BIwhAACYAACCAAFuAABABJLVBJIdBJBBBI4DAAIeBI6FAAAGBJAjBI9RAAB6BI_hAAIQAACCAAB4BJDRAAB6BJHhBJGjAAIQAACyAACCBJKbAAAsAAA-AAEYBJ4nBJPhAAEwBJ3VBJkjBJTTAAIMBJfDBJWFAAB4BJYbAAAsBJeBBJbRAAA6BJdlAAGeAAD-AABABJjBBJiFAAAGAAEmAADqBJ2RBJnbAAAsBJvDBJqTAAAIBJsBAAA6BJuFAAEcAABABJzBBJyFAAAGAAEmBJ1TAAAIAADqAACcAACQBKUjBKFFBKElBJ9BAAAGBJ_DAABQBKDTBKCVAAEuAACQAADqAAAeBKTDBKKBBKJlAAGeAAAeBKSTBKRlBKObAAAsBKQVAAEuAACQAAAeAABAAAEmAAE8BNBVBLUTBKfjBKanAAIMBKchAAEeBKeRAAAIAACCBK1FBKiRAAAIBKwXBKrdBKmnAAEoBKqhBKplAAFGAACyAACCBKvhBKulAAFGAACyAAFABK0hBKznAAEwAAE8AACcBLLDBLEXBK5RAAAIBK9hBK8lAAFGAACyBLDdBLAbAABsBLCBAAA0AACMAAFABLGRAAAIBLKhBLJnAAEwAAE8AACcBLTlBLSdBLRXBLQnAAEoAAB4AAEmAAACAABQBMWXBL3DBLmhBLfFBLanAAEwBLcjAAE4BLelAAFcAACyBLlBBLijAAD8BLklAAHCAACyAABABLsRBLpBAAA6BLrFAAEcAABABL2nBLxdBLwbAACsAAC-BL1jBL0lAADIAABGAAFAAACCBMJBBL6FAAAGBMEnBMDlBMCdBL_RAAFaBMBbAACsAAC-AAACAAFsBMIjBMHlAADIAAFsAAB4BMVlBMUdBMRnBMORAAFaBMQbAACsAAC-BMTjAADIAAIiAAIkAAIYBM8DBMpnBMkFBMbhAAEwBMdRAAEcBMjlBMidBMhbAACsAAC-AAC6AAAYBMobBMndAACsAAC6AAC-BM7dBM6lBMzBBMuRAAA6BMyhBMxbAAD0AAC-AACCBM5FBM4jBM3bAAGYAAC-AAE8AABAAAAYAAC6BNABBM_FAAAGAAEmAADqBN7XBN6dBNdnBNGTAAEoBNSFBNJBAAAGBNRDBNMhAAEwBNOjAAB4BNQRAAFaAABMAAA0BNcDBNVhAAEwBNXRAAFaBNblBNabAACsAAC-AABGAAAmBN5lBNkTBNhhAAFGBNjRAAAIAACCBN4bBNvBBNohAAD0BNqFAAAGBNuDBNtjAADMAAEsAAAmBN3FBNyhAAD0BN2jBN1DAAGYAAA0AAEsAABAAAC-AAEYAAEUAACQBR0ZBQxXBPcdBOBTAAA8BOnlBOEfAAAYBOGbAACgBOInAAAeBOYBBORjBOMDAAF8BOOVAADIBOQFAAAGAAFeBOXVBOUDAAB2BOWFAAAGAAB4AACiBOgDBOfFBOcjAAFqBOeVAAAmAACiAACMBOmhBOlVBOkjAADIAADkAAA0AAHABPbhBPEVBO3DBOsBAAB2BOwnBOvjAADcAACyBOyFAAAmBO0bAACgBO2fAAC6AACMBPDjBO6nAADcBO8fAAC6BPCFBO_BAAAGBPBRAABMAABeAAFsAACyBPGbAACgBPaRBPJnAACCBPZjBPSDBPNBAAF6BPPFAAFoBPRfAAC6AACMBPUfAAC6BPYFBPXBAAAGAAA0AAFeAACyAAAyAABKBP8lBPffAAAYBPhnAAAeBPtFBPsjBPlDAAFqBPnBAAAGBPpVAADIBPrTAAA8AAA0AACUBP7DBPyBBPxjAAF8AACUBP0TAAA8BP6RBP5VBP4hAAD-AAGyAAF4AAF2AAACBQwhBP_TAAA8BQZVBQYjBQNDBQERAABMBQGFAAAmBQIBAAB2BQMbBQLfAAAsAAF2AAHgBQPRAABMBQXBBQSFAAAGBQWfBQVbAAAsAAHgAAACAABeAACyBQvbBQkFBQdBAAAGBQjRBQijBQhDAAFoAAA0AACyAAAyBQmfAAAsBQuDBQtBBQsRBQrjAAF6AACyAAAyAAF4AAACAAIoAABKBRzVBQ0TAAA8BRWDBRLjBRKRBQ5hAABMBQ7BAAB2BQ9FAAAmBRHdBRCbBRBlAAF-AABKBRGfBRFlAABUAABKAACMBRJnAAEsAAEqAACaBRVhBROBAAB2BRQFAAAmBRUnBRTRAACCAACaAADsAABIBRyBBRZFAAAGBRrhBRifBRhRBRejAABMBRgnAACCAAB4AACaBRqdBRplBRoRBRnbAAGIAACuAACaAAFsAAACBRxnBRwlBRvjAAEsAABIAABKAAG-AADqAACQBWERBUpVBTMjBSdTBSYlBR7fAAEuBSLdBR-XAADIBSAbAAC0BSGDBSDFAAAMBSFBAAA0AACMBSKBBSJFAAAGAAEmAAFIBSTDBSOBAAA0BSQFAAAMBSSXAADIAAC6BSXFBSWXAADIAAC6AAACBSanAAIMBSchAABMAABKBSjXBSghAABMBSilAADIAABKBS7fBSwFBSnbAAAsBStDBSqlAABQBSsnAAB4AAAeBSvBAAAGAADqBS6BBS5DBS0bAAAsBS2lAAGeBS4hAABMAABKAAEmAABABTHDBTGbBTFdBTElBTBFAAGYBTDBAADMAABAAAAYAAC6AAC-BTLBBTKFAAAGAAEmAADqBT4DBT3hBTeXBTbTBTYdBTTfAAAOBTVnAAEoBTXlAAD-AACyBTalAAD-AACyBTdlAAD-AACyBT2nBThFAAG2BTtfBTkbAAAsBToBBTnlAAGaAACyBTsTBTrlAAE6AACyAABABTxbBTwdAACsAAC6BT1TBT0BAAA0AACMAAC-AAE8AABIBUolBUVXBUGdBUDTBT-fAAAOBUAnAAEoBUChAAD-AABIBUFhAAD-AABIBUUnBULfBUKhAAD-AABIBUPBBUOFAAAGAAACBUTTBUShAAD-AABIAAIkAACUBUnFBUYBAAAGBUmTBUhbBUghBUdfAAAsBUfdAAGGAAC6AABIBUlfBUkhAAE6AABIAAFIAADqAAEmAACyBWDXBVidBVFnBUuTAAEoBUwhAAHIBVElBUzbAACsBU7FBU2BAAAGBU6DBU5jAAB4AABIAAA0BVDBBVCDBVBfBVAjAAGeAABIAAC-AAAmAABAAABKBVhlBVMTBVJfAAAOBVLhAAD-AAE2BVgjBVbDBVUBBVRbAADMBVTfAAGeAAC-BVaFBVXbAAGYBVZfAABQAAC-AABABVfFBVeBAAAGAAA0AAAmAAEsAAEYBWCfBV9nBVmbAAAsBVqlBVpTAAAQAAIoBV2BBV1TBVuFAAAGBV0hBVzDBVyjAABCAACyAAAmAABKAAIoBV8DBV7jBV6FAAB4AAG4AACyAAFyBWBhBWAlAAD-AAEYAAE2AAEUAACQBWynBWlfBWkXBWRTBWKdAAAOBWMlAAAQBWQVBWPjAAIMAACyAAAyBWTbAAAsBWjVBWeDBWddBWYFAAASBWajAADcBWcBAAIeAABAAAHgBWiBBWhFAAAGAAEkAABeAAAyAACaBWxlBWwdBWvXBWqTAAEoBWuVBWtbAACsAAC-AAAyAACaAAE-AAAgBXKhBXJdBXIlBXHXBW-TBW5fAAAOBW9VBW8jAADIAACEAAAyBXGjBXDDBXCVAADIAAAyBXFVAADIAAAyAACEAACaAAIcAAA2AACCBh_VBdSjBZnDBX8ZBXRFAAAmBXTnAAEsBXlBBXWTAAA0BXkXBXZlAADIBXfHBXcRAABwBXehAAFmAAFwBXjhBXiRAABMAAAIAABKAAAWBX7dBX6lBXpfAABUBXxhBXsRAABMBXuHAAFmBXwXAADIAACaBX5HBX2TBX1bAAC0AACMBX4RAABwAACIAAHOAAAcAAAaBZGXBX_lAADIBYfnBYCdAADcBYQfBYPbBYGBAADkBYIFAAB4BYMRBYLTAACiAABABYOTAACiAABAAADeBYeTBYXRBYUFAAB4BYWBAAA0AADoBYdHBYaFAAB4BYcBAAA0AADoAAAgAABOBZBHBYqTBYjBAAA0BYpFBYmRAAEcBYohAAE4AACCAAAcBZAfBYxFBYuRAAEcBYwhAAE4AACCBY_BBY4RBY1bAAIOBY3dAAB6AAA-BY-hBY7bAAISBY9dAAIQAAA-AACCAAAcAAHmBZFRBZEhAABMAABKAAIcBZmTBZRfBZOFBZLnAAB4BZNlAABQAAAeBZQBAAA0AAC4BZfRBZUBAAA0BZeFBZXnAAB4BZdlBZcbBZbdAAC0AAC6AAC8AAAYAAC4BZllBZkdBZjbAAC0AAC8AAC6AAAYAAAWBbDZBaaHBZrnAAEsBZ9fBZulAABUBZ8BBZxRAABwBZzhAAFmBZ7TBZ6XBZ3dAAC6BZ5FAABAAAFuAAD-AAFwAAAABaPFBaOBBaBTAABABaNXBaERAABwBaKbBaHlAADIBaJhAAFmAAFwBaMhAAFmAAIWAAAWAAAABaZdBaYlBaXbBaUTAAC0BaWXAADIAAAWAACWAAFsAAACBawlBadXAADIBavTBagnAAEsBaqdBajbAAC0BalfAABUBapBBaoFAABAAACWAAAABauFBatBAABAAAAAAAFuAAAWBbChBazRAABMBbBTBa4FBa3BAABAAAAABbAfBa7nAAEsBa_dBa-XAAC6AACaAAFuAAFsAAAIAABKBcbfBcQXBbpRBbSdBbJHAAB6BbLhAABMBbPTBbOlAADIAABKBbRnAADcAAHcBbUhAABMBbeHBbdbBbYTAAB8BbcFBbbBAACMAAAAAAHWAADeBbonBbnbBbiTAACiBbmBBblFAACMAAHWAAAAAADeAAGyBcDHBb4hBbtdAAIQBb3BBb0FBbxTAAIUBbzbAACMAADeBb2nAAEwAAFuAAAABb6lAADIBcCFBcBBBcATBb_nAAHwAACCAAFwAAAAAAEgBcPTBcOFBcJdBcIBAADiAAAABcNnBcMbAACiAADeAAA2AAEkAAAIBcaFBcZTBcYBBcVnAAHwBcXlAAFkAAAeAAAAAAAWAAEmBdNFBdITBc3XBcsRBcrBBcinAAHwBckhAABMBcmHAABWBcqbBcpdAABsAAGyAAG0AAAABc0HBczBBcwnAAHwBcyhAAIUAACCAAAABc2lAADIAAAgBdHbBdCRBdBBBc8nAAHwBdAlBc_dAAC0AAC6AAAYAAAABdGlBdFdAAC0AAC6AAAYAAC8BdMlBdLXAADIAAAWAAHmBdRXBdQlAADIAAFsAAEmBf4DBf3lBfSXBejdBduFBdZfAAASBdbnAAHEBdtbBdeBAACkBdmHBdhRAAEcBdjhAAFcBdlTAABsAABqBdshBdpRAAD-BdrTAABsAAAIAABIAACSBeCRBd3fBdyHAAB6Bd0ZAAAYBd2hAAD-AABIBd9nBd6hAAD-Bd8HAAFaAABIBeBbBeABAACkAACGAACSBeMZBeFfAAAYBeHnAAAeBeLBBeKbAACkAACSAACGBeYBBePTAAA0BeXHBeWhBeTbAACkBeVfAACYAAC-AABqAAAIBeiHBehhBecfAACYBegbBefTAABsAABAAACMAAICAACeBe9fBemFAAFCBe8nBepZAAAYBezHBeshAACYBeuRAAFYBeyTBexBAAA0AAICAABqBe3RBe2hAAD-AABIBe7TBe6BAAA0AACeAAAIAACUBfRnBfAZAAAeBfMRBfDhAAD-BfLTBfGBAAA0BfKFBfJHAAEcAABIAADoAABOBfQHBfPhAAEwAAFAAAE-AACUBf2TBflZBfWFAAAmBfYBAAA0BfknBffhBfcRAACCBfeHAAEwAACaBfjHBfiRAABwAACcAABIAACGBf1nBfwRBftFBfqhAAG2BfsHAAEcAABIBfvBAAA0AAC4Bf0HBfzhAAEwAACcAACaAAE8AAAWAACyBh-BBhZFBguTBgTbBf-ZAABABgOnBgBdAAAqBgDfAACMBgJRBgGhAACIBgIHAABWAABIBgNhBgMHAAEwAAE-AAFABgSXBgRdAABsAACUAAE8BgtdBgaXBgXfAADiBgZnAAEqAACSBgcZAABABgslBglHBgknBghhAAEwBgjRAABWAACcAAE8BgrRBgqnBgphAACIAABIAAE8AACaAACyAADeBhYlBhXXBhKRBg9dBg6HBg1fAAB6Bg3bAABaBg5nAAFaAACSBg8hAAD-AABIBhDZBhAhAAD-BhCHAABwAABIBhJfBhGHAAFYBhIhAAD-AABIAABOBhWHBhVhBhOfAACYBhQnAAEwBhUbBhTdAAFWAACUAACSAABqAAAIAAAWAACyBh9lBh8nBhrZBheXAAAeBhkRBhhhAACCBhjHAABwAABIBhqTBhpHBhohAAEwAACcAACaAAAWBh7XBh2RBhvhAAD-Bh1HBhyfAAFYBh0dAAFaAAACAABIBh6HBh5hAAEwAAFoAAEkAAEmAAB4AACyAAAABlnXBjmZBillBikTBiFfAAAYBiHnAAAeBiTFBiKBAABABiSDBiNjAAFqBiRbBiQdAABsAACUAACSAAAABiddBiWbAABsBicDBibjBiaBAADQAACMAACSAACWBijDBiiBBihjAADQAACUAAAaAAACAAAKBjlTBi6dBipfAAC6Bi1FBisBAABABiwRBivbAABsAAAiBi0hBizbAABsAAAiAAEKBi5DBi4bAABsAAAiAAFsBjkbBjPBBi-FAABABjMDBjLjBjGhBjDHAAEIBjFRAABCAAAyBjKHBjJRAABwAAEKAABKAACyBjOfAAC-AAACBjjDBjijBjdFBjYhBjVRAAFoBjXHAAE4AAAyBjcHBjbRAABwAAEKAABKBjhnBjgfAAC-AADoAAAaAACyAAAAAADeAAAKBlmTBk7dBkcRBkBlBjsbAABsBkAfBjvHAAB6BjxhAAD-Bj5BBj0FAADiBj4DBj3jAADQAABIAAAmBj_FBj-jBj9DAABQAAAAAABIAAGkAAEQBkbnBkQBBkFFAAEqBkLfBkIHAAB6BkKhAAHIAABKBkPDBkOjAADmAABUAAAmBkWfBkTHAAB6BkVhAAHIAABKBkaFBkZbAABsAAAiAAGkAAEYBk0lBkzHBkgbAABsBkyfBkjhAACYBkrFBkqjBknBAADiBkpDAABQAAAAAABMBkxjBkwDBkvBAADQAAGkAAAmAABMAAEQAAAyBk6hBk5HBk4nAAEwAAEYAAAyAAEKBllfBlWnBlVbBlORBlBlAAFEBlHBBlEhAAIWBlGHAAB8AABKBlNjBlMDBlLFAAB4AAGkAAAAAACyBlQlAAFEBlUhBlTHAAEwAAAyAAEKAADeBlkjBljbBlcHBlblAAFEAAEYBliRBlhhBlglAAD-AAEYAAE2AAAyAADeAACUAAEUAAAKAACQCn0NCIRLB0IJBpVVBluXAACQBnwZBlxTAAAKBmddBl0fAAEUBmEnBl3jAACUBl5bAADeBmBHBl8RAAAyBl-hAAE2BmAlAAEYAAD-BmDlAAEYAAFEBmGbAADeBmORBmNlBmKhAAEKBmMHAAAyAAEwAAFEBmclBmXBBmSjAACyBmUDAAAABmWFAAGkAAB4BmbhBmaHAABKAAB8AAIWAAFEBm9RBmmlBmhhAAEKBmjHAAAyBmlnAAEYAAEwBmoHAAAyBm8bBmrfAAEQBm7hBm0FBmvjAABMBmxDAAAmBmzBAAGkAADQBm2jAABMBm6BBm5DAAAAAABQAADiAACYAABsBnZlBnAnAAEYBnMBBnHfBnEFAAGkBnGbAAAiAABsBnLHBnKhAABKAAHIAAB6BnYFBnTfBnQDAAAmBnSjAABUAADmBnXHBnWhAABKAAHIAAB6AAEqBnvbBncfAAEQBnuHBnthBnmBBnhFAAGkBnjjAABIBnlDAAAAAABQBnsFBnpDAAAmBnrjAABIAADQAADiAAD-AAB6AABsBoylBnzTAAAKBofdBn2bAADeBoMBBn5DAAAABn7jAACyBoBFBn-nAAAaBoAfAADoAAC-BoHhBoEHAABKBoGRAAEKAABwBoLRBoKHAAAyAAE4AAFoBoeFBoRDBoQfAAACAAC-BoTjAACyBoZhBoWHAABKBoYRAAEKAABwBodHBocRAAAyAABCAAEIAABABoxfBomFBojDAAFsBolbAAAiAABsBowBBotRBoqhAAEKBosbAAAiAABsBovbAAAiAABsAABAAAC6Bo0TAAAKBpUfBpTnBpIFBo_dBo6DAAACBo8BAAAaBo-jAACUAADQBpHbBpCDAACWBpEjAACSBpGBAACMAADQAABsBpSBBpLDAAAABpRjBpObAACSBpQdAACUAABsAAFqAABAAAAeAAAYBuDjBreDBpZBAAAABp_FBpclAACyBpenAAB4BpwZBphXAAEmBpnRBpkHAAEkBpmhAAFoAAEwBpvhBpqHAABIBpufBptdAAACAAFaAAFYAAD-Bp-XBp5RBp0TAAAWBp2HAACaBp4hAACcAAEwBp9hBp8HAABIAABwAACCAAAeBqrTBqClAACyBqEXAAAWBqSRBqHHAAAIBqJhAABqBqRfBqQnBqNbAACSBqPdAACUAAFWAAEwAACYBqgdBqbZBqWfAABOBqaHBqZhAABIAAD-AAFYBqfhBqeHAABIAABwAAD-BqkHBqjhAABIAAD-BqqfBqpbBqonAACSAAFaAABaAAB6BrHbBqudAADeBrCXBrBZBqylAACyBq6HBq1RAACaBq3nAAE8Bq5hAABIAACIBq8nAAE8BrAhBq_RAACcAABWAAEwAABABrGfBrFnAACSAAEqAADiBrdZBrOnBrLXAAE8BrNdAACUAABsBrcdBrbfBrWRBrThAAFABrVHAAE-AAEwBrahBrZHAABIAABWAACIAACMAAAqAABABrglAACyBsGXBrjTAAAWBr1ZBrmnAAE8BrsRBrpHAACaBrrhAACcAAEwBrwFBrvBAAC4AAA0Br0hBrzHAABIAAEcAAG2BsFFBsEBBr5nAACGBr_hBr8HAABIBr-RAACcAABwBsDRBsCHAACaAAEwAACCAAA0AAAmBs2dBsdfBsKnAACUBscZBsRRBsOHAAE-BsQhAAFAAAEwBsbhBsUTAABOBsaBBsXFAADoBsZHAABIAAEcAAA0AAD-AAAeBs1FBsgnAACUBs0ZBsrHBsoRBslTAAAIBsnBAACeAAA0BsqhAABIAAD-BszhBsyRBsvTAABqBsxBAAICAAA0AAFYAACYAAAYAAFCBtsFBtZRBtQZBtFBBs8HAACeBs-hAAICBtEfBtBbAACMBtDTAABAAABsAACYBtPTBtIHAAAIBtKhAABqBtObBtNfAAC-AACYAACkAAA0BtYfBtXnBtUBAACGBtWbAACSAACkAAAeAAAYBtlfBtgnBtdbAACSBtfBAACGAACkBtkhBtjHAABIAAFaAAD-BtrHBtqZBtphAABIAAD-AAAYAAB6BuCfBuBnBtwbAACSBuABBt5HBt0hAABIBt4RBt3TAAAIAABsAAD-Bt_RBt-hBt9TAABqAABsAAFcAAEcAACkAAHEAAASBxvDBwUZBu9fBuMFBuJXAAEmBuLlAAFsAADIBuSTBuPlAAHmBuRXAAAWAADIBukXBuVbAAC8BubRBuYlAAAYBuadAAC6AAC0BudBAAAABujnBuglAAAYBuidAAC6AAC0AAHwBuwRBupHBuolAAAgAADIBurBAAAABuvnBuuhAACCAAIUAAHwBuyBAAAABu8nBu7hBu6HBu3bAAG0Bu5dAAGyAABsAABWAABMAAHwBvJXBvAFAAEmBvCTAAAWBvEBAAAABvInBvHlAAAeAAFkAAHwBvxRBvYHBvNTAAAIBvPFAAEkBvVdBvSnAAA2BvUbAADeAACiBvXBAAAAAADiBvkhBvjlBvcFAAEgBveBAAAABvgTAAFwBvinAACCAAHwAADIBvwdBvnBAAAABvrFBvqnAAFuAAEwBvvTBvubAADeAACMAAIUAAIQBwJdBwIhBv_HBv2nAAGyBv4bAADeBv-TBv7BAAAABv9FAAHWAACMAACiBwBbAADeBwHTBwEFAAHWBwGBAAAAAACMAAB8AABMBwTHBwShBwPTBwOnAAHcAADcBwRlAABKAADIAABMAAB6Bw-HBwplBwYhAABKBwoRBwbTAAAIBwlFBwefAAFsBwknBwhdAAFuBwjXAACaAAC6AAEsBwnBAAAAAABAAABMBw9XBwsTAAAWBw8nBwzdBwwFAAFuBwyBAAAAAABABw7bBw6fBw3BAAAABw5FAACWAABAAABUAAC0AAEsAADIBxunBxdfBxMFBxDdAAACBxFlAAFsBxHbAACWBxLTBxKXAAAWAADIAAC0BxOBAAAABxcTBxRXAAAWBxbRBxWbBxVhAAIWAAFmBxalBxZhAAFwAAFmAADIAABwAABABxtlBxgBAAAABxsRBxrhBxkTAAFwBxmXAAD-BxqdBxpFAAFuAABAAAC6AAFmAABwAABUAAEsBzbZBySXBxzTAAAWByJfBx8RBx3lAAAYBx5dAAC6Bx7bAAC8AAC0ByIBBx_FAAC4ByHnByClAAAYByEbAAC8ByGdAAC6AAC0AAB4AAA0ByNFByMBAAC4AAA0ByRnByQlAAAeAABQAAB4BzalBy7nByaHByXRAAIcByZhAABKAABMByyTBydfAAHmBytFBygBAAAcByoRByjhAACCBynbBymdAAA-AAIQAAISBysbByrdAAA-AAB6AAIOByxRBywhAACCAAE4AAEcBy6BBy1FAAAcBy5RBy4hAACCAAE4AAEcAAA0BzZdBzMfBy_TAABOBzHRBzCHAAAgBzGFBzFBAADoAAA0AAB4BzLFBzKBAADoAAA0AAB4BzObAADeBzYBBzXFBzURBzTTAABAAACiBzWTAABAAACiAAB4AADkAADcAADIB0HFB0GnBz1BBzgdAAAaBzilAAAcBz0fBzthBzmHAAHOBzqTBzpRAACIAABwBzsbAACMAAC0BzzRBzyHBzxXAACaAADIAAFmAABMAABUB0FTBz4XAAAWB0ElBz_HBz8hAABKBz-RAAAIAABMB0DRB0ChAAFwAAFmAABwAADIAAA0AAEsAAAmB9YHB5hZB1SRB0lnB0OhAACCB0QdAAA2B0SlAAIcB0UXAACaB0eTB0XjAACEB0bDB0aVAAAyAADIB0dVAAAyAADIB0kfB0hVAAAyB0jjAACEAADIAAAOB0zfB0olAAAgB0qdAAE-B0sXAACaB0yTB0vVAAAyB0xbAAC-AACsAAEoB01XAACaB1JTB1IbB05VAAAyB0_DB08BAABeB0-FAAEkAAAGB1BdAAHgB1HFB1GjB1FBAABAAAIeAADcAAASAAAsB1RdB1QlB1NVAAAyB1PjAACyAAIMAAAQAAAOB2uVB1VXAACQB13dB1YfAAEUB1enB1bhAAE2B1dlAAEYAAD-B12bB1zlB1oBB1jDAAFyB1ljAACyB1nFAAG4AAB4B1qTAAIoB1yFB1thAABKB1vDAAAmB1xjAACyAABCAAAGB11TAAIoAAAQAAAsB2VnB16lAAEYB2QTB19jAAEsB2DDB2AFAAAmB2CBAAA0AAAGB2LBB2GFAABAB2KbB2JfAAC-AABQAAGYB2PbB2OfAAC-AAGeAADMB2UfB2ThAAE2AAD-AAAOB2tTB2shB2ZlAABKB2rbB2kFB2dBAABAB2fDAAAmB2hfAAC-B2jjAABIAAGeB2qBB2nDAAA0B2pjAABIAAB4AAAGAACsAAHIAAEoB4MjB3hDB2ylAACyB3GXB21FAAEmB3FBB24TAADqB2-bB27fAAFIB29hAABIAAE6B3AhAABIB3EfB3DdAAC6AAGGAAAsAAAGB3WdB3JnAACUB3TfB3QBB3NTAAIkB3PhAABIAAD-B3SFAAACAAAGB3VhAABIAAD-B3aTB3ZhAABIAAD-B3gfB3fnB3ehAABIAAD-AAEoAAAOB3jhAABIB39XB3mnAAE8B38FB3xfB3ubB3rTAAC-B3tBAACMAAA0B3wdAAC6AACsB37bB34BB31TAABAB33lAACyAAE6B36lAACyAAGaAAAsAAG2B4BTB4AlAACyAAD-B4FdB4ElAACyAAD-B4LfB4KnB4JlAACyAAD-AAEoAAAOB48TB43XB4gfB4VDB4SBAADqB4UFAAEmAAAGB4XbAAC-B4ZdAAC6B4blAAAYB4fFB4eBAABAAADMAAGYB4sFB4jBAABAB4lDAAEmB4rbB4qlB4phAABKAABMAAGeAAAsB42bB4xDB4wBAADqAAAGB41lB40nAAAeAAB4AABQAAAsB47hB46lAABKAADIAABMB5ClB5BnB5AhAABKAABMAAIMB5gfB5RdB5KDB5HFAAACB5JXAAC6AADIB5QBB5PFB5OXAAC6AADIAAAMAAA0B5fXB5ebB5ZDB5WBAAFIB5YFAAEmAAAGB5dFB5cBAACMAAA0AAAMAAC0AADIAAEuB6lXB5kVAACQB6kTB6DDB5oBAADqB6CFB5xhB5snAAG-B5ulAABKB5wjAABIAAEsB57fB50dAAACB52lAAFsB54RAACaB56bAACuAAGIB59RAACaB6BjB6AnAAB4AACCAABMAAAGB6PjB6GhAABIB6OBB6NFB6KnAADsB6MRAACaAACCAAAmAAB2B6RRAACaB6jhB6iBB6hFB6YdB6XnAAEqAAEsB6ebB6bfAACMB6dlAABKAABUB6glAABKAAF-AAAmAAB2AABMAAA8B77dB7clB6phAABKB7bTB7CVB6tbAAIoB65FB64fB6xDAAACB6zBAAF4B61RAAAyB63jAACyAAF6AAAsB7BBB68RAAAyB6-jAACyB7ADAAA0AAFoAAAGB7EjAACyB7QDB7PRB7IBAABeB7OFB7LfAAACB7NbAAHgAAAsAAAGAABMB7aRB7ZFB7YBB7VbAAHgB7XfAAF2AAAsAAB2AAAmAABMAAA8B76fB75nB7uFB7hDAAACB7rBB7qTB7lRAAF2B7nVAAF4B7phAAGyAAD-AAA8B7tjAACUAAF8B7wjAACUB74DB73BB72VB71TAAA0AAA8AADIAAAGAAFqAAAeAAAYB9XTB8ylB7_hAABKB8XVB8WbB8DRAAAyB8VnB8GjAACyB8ODB8NfB8KFAAFeB8MBAAA0AAAGAAC6B8UBB8TFB8SfAACMAAC6AAFoAAF6AACCAACgB8lDB8ajAACyB8knB8jfB8eFAAFsB8iBB8hRAABeAABMAAAGAAC6AADcB8xBB8unB8tFB8sbB8rfAACMAAC6AACgAAAmB8wjAACyAADcAAB2B9WfB9VbB9UnB9FBB8-DB85hAAHAB87VAAA0B89jAADkAADIB9AFAACMB9EjB9DVAACiAAAmAAFqB9NjB9IVAACiB9MDB9LFAAB4AAAGAAB2B9TDB9SVB9RFAAFeAAAGAADIAAF8AAAeAACgAAAYAAA8CEyZCBBfB-WVB9dXAACQB9fdAAEUB99nB9ilAAEYB94TB9lbAAC-B9vBB9oFAABAB9uhB9rjAAEsB9tDAAA0AAGYAAD0B93hB92FB9zDAAAmB91jAAEsAADMAAAGAAD0B98hB97RAACCAAAIAAFGB-VTB-KFB-BDAAAmB-JhB-IRB-FlAABGB-HbAAC-AACsAAFaAAEwB-UBB-NDAAA0B-ThB-SjB-RRAABMAAFaAAB4AAEwAAAGAAEoCAETB_DXB-eDB-bBAADqB-dFAAEmAAAGB-ynB-hdAAC6B-jlAAAYB-rBB-mFAABAB-ojAAE8B-qbAAC-AAGYB-xRB-uhAACCB-wbAAC-AAD0AAA6B-4FB-1bAAC-B-3dAAC6AACsB_ChB_BRB-8lAAAYB--dAAC6B_AbAAC-AACsAAEcAAEwB_jDB_SBB_HlAAIYB_JdAAIkB_NnB_MjAAIiAADIB_RRB_QbAAC-AACsAAFaB_iFB_ZnB_WjAAB4B_YlAAFsAADIB_blAAFsB_ddAAACB_hRB_gbAAC-AACsAAFaAAAGB_1hB_wRB_nnAACCB_tdB_qjAAFAB_slAABGAADIB_vbAAC-AACsB_0BB_zFAABAAAEcAAA6B_9FB_4BAABAB_8jB_7lAACyAAHCAAD8CADnCACjCABlAACyAAFcAAE4AAEwCA6jCAlFCAQDCAJlAABQCALdAAACCANXAAEmCAPnAAB4AAEoCAYXCAXRCAUhAACcCAWnAAE8AAEwAAAICAkRCAhhCAcdAAFACAgbCAfBAACMAAA0AABsCAjlAACyAAFGAAAICA5RCAsXCAphAACcCArnAAE8AAEwCAydCAvhAAFACAxlAACyAAFGCA4nCA1hAACCCA3lAACyAAFGAAEoAAAICBAnCA_hCA-RAACCAAAIAAEeAAIMCCLXCBgnCBFjAAE8CBVFCBIDAAEmCBSBCBLTAABACBNlAAAeCBRbCBQVAACQAAEuAAAsCBUlAAAeAAGeCBXlAAAeCBfBCBeDCBbTAADqCBdVAACQAAEuAABQAAAGCCKhCBjVAACQCB3jCBmRAACcCB2bCBvDCBsBCBrTAADqAAAICBuFAAEmAAAGCB1TCB0BCBzFAABAAAEcAAA6AAAIAAAsCCJTCB-DCB7BAADqCB9FAAEmAAAGCCIFCCHbCCCBAABACCGRCCFlAAD-AAGeAAA6AAAsAAB4AAIMAAEwCEHTCDGnCCnlCCQVAAEYCCUdCCTbAAA-AAAsCCcBCCbRCCYhAACCCCajAACyAAIQAAB6CCmDCClFCCgjAAB4CCkRCCjhAACCAAIQAAB6AAAGAAIeCC5FCCqBAABACCyDCCtdAAFuCCxRCCwhAACCAACYAAB6CC4jCC3RCC2hAACCAACYAAFYAAGeCDFBCDADCC9jAAIiCC_VAAA0AADICDEVCDDjAAEsAABQAAFCAAAGCEGhCD1RCD0bCDZVCDMjAABMCDSDCDPBAAA0CDRFAAAmAAAGCDYFCDVBAABACDXlAAEKAAGeAAB4CDnjCDgDCDdBAABCCDfFAAFoAAAGCDidAAIgCDmFCDlBAABAAAIeAAASCDtFCDslCDrdAAGGAADcAADICDzDCDyBCDxdAAFyAADcAAAGAAB4AAAsCEFdCD6VCD5bAAIoAAAsCEADCD_jCD-lAACyAAFYAAGiCEEFCEDBAABAAAA6AAEcAAB6AAEwCExlCEwdCEfnCEMVAAEYCEYDCEPjAACUCEXRCESFAAFuCEWBCEVbAAFyAAAsAAAGAAAICEeRCEbjAACUCEdhAACCAAEeAAAICEvbCEijAACyCEuVCEpFCEohCEnRAAEKAAAIAAEwCEtBCEsDAAFyAAB4AAAGAAIMAAAsAAAOAAAQCIQTCIPRCGmhCFZXCE4VAACQCE6jAACcCFKDCE9lAAD-CFBdCFAnAAHIAAEsCFJbCFIfCFFBAADqCFHFAACuAAAGAABUAAF-CFSbCFRFCFQBCFPnAACIAAEsAAB2AAAmCFYBCFXnCFWFAACIAAAmAAEsAAB2CF3VCFclAAEKCFibCFhfCFgnAAIWAAAeAAAYCF2fCF1dCFuFCFtnCFoDAAACCFqBAACICFsjAABMAAF8AAAeCFwjAABMCF0DCFzBAAA0AAAGAAFqAACgAAAYCGVdCGQlCGFDCF8jAACyCF-BAAF0CGEFCGBfAAACCGDbAAGGAAAsAAAGCGHbAAGGCGPBCGKjAACyCGOFCGNnAACIAAEsAAAmAAB2CGUjCGTnAACUAAAeAADICGlbCGkfCGZnAAIWCGjjCGeDCGdlAACyAAAeCGiFCGhBAACMAAB2AAAmAADcAAC6AACgCH0VCGpXAACQCHRlCG-bCGtdAAIoCG9fCG2FCGxDAAFeCGzjAACyCG1BAACMAAD8CG4jAACyCG8BCG7DAAA0AAE4AAAGAAC6CHQfCHJFCHCDAAFsCHEjAACyCHIdCHHBAAF4AAD8AACgCHPBCHMjAACyCHODAAA0AAE4AAAGAAAsCHzfCHmFCHlnCHcdCHXDAAACCHZBAAF4CHbjAACUAAD8CHkbCHfBAACMCHhDAAFeCHjjAACiAAD8AACgAAAeCHyBCHxnCHqDAAA0CHwjCHtbAACiCHvdAACUAACgAAE4AAAeAAAGAAAYCIOjCH3lAACyCINfCIMnCIDFCH8dAACUCH-DAAB4CICBCIBbAACMAAD0AAB2CILBCIKDCIHdAACUCIJbAADkAAD0AAAmAAAGAAEwAACYAAFmAABwAAA8CbHJCRmHCOXZCK-fCJFlCIYRAAAgCIaTAAHmCIcXAAAYCIehAABKCIwjCIhVAABUCIpFCImBCIlnAAAcAAE0CIoDAABQAAA0CIvnCIuBCItDAADyAAAuAABSAAE0CJEnCI9BCI0FAAAcCI2bAAAiCI8DCI7VCI6dAABoAABsAABMAAAuCJDDCJCFCJBVAAAmAABMAABYAABCAABmCJXdCJIRAAE-CJKXAAC6CJOnCJNhAAGyAAD-CJWVCJRTAABOCJVjCJUhAAH6AAD-AABmAAECCKBXCJabAAC8CJcTAAAWCJqBCJfFAAC4CJpDCJiVAAB0CJojCJlRAACaCJnhAAD8AAGGAAC0AAAuCJ2VCJxjCJuhAAGCCJwRAACaAAGGCJ1FCJ0DAAAmAADMAADKCKAFCJ_jCJ-DCJ7RAACaCJ9hAAGWAAGGAAA0AAC0AABSCKdnCKITCKFhAAHcCKHRAAAIAAD-CKcbCKPBCKMRAAHUCKOhAAG0AAD-CKXjCKSVAAEsCKWDCKVFAAB4AABSAAA0CKZRAAHUCKbhAAG0AAD-AABsCK9VCKuFCKlRCKibAAHUCKkTAAAIAABsCKthCKsjCKpTAAEeCKrbAAH4AABsAABmAAD-CK8jCK1RCKyTAAAICK0bAAHUAABsCK7hCK4TAAEeCK6bAAH4AABsAAD-AABmAAECCMynCL1BCLSFCLDRAACeCLLjCLGXAAC4CLIVAAEsCLKdAAAaAADSCLNXAAC4CLPhAAHOCLRlAAAcAADECL0DCLhjCLWXAAHsCLYRAAHeCLadAAHyCLcTAAIiCLelAADyCLghAAD8AAD-CLlRCLklAAIcAADECLphCLolAABKAADECLzVCLsXAAB0CLydCLvbAAA4CLxTAAA0AAB-AACAAABMAAAuCMVTCL4hAAHcCL6RAAAICL8XAAAWCMIVCL_jAAEsCMDbCMCdAAA-AACACMHDCMGFAAAmAACMAACOCMUlCMTdCMMbAAA-CMSDCMRFCMQjAAB4AABMAACMAACOAADSAAD-CMplCMYRAAIcCMahAABKCMijCMdVAAEsCMhDCMgFAAB4AABSAAA0CMoDCMnFCMmVAAAmAABMAABYAABCCMxjCMsVAAEsCMwDCMvFAAB4AABSAAA0AADECOWjCNZXCNEhCM7BCM4DAAD8CM6FAAC4AAAuCM9TAAAWCM_VAAGCCNDFCNCDAAGWAAA0AABSCNGRAACaCNYVCNNBCNKDAAB0CNMFAAC4AAAuCNPTAAAWCNXFCNSDAAAmCNWbCNVlAADIAAGKAACOAACIAAE0COBVCNiTCNdhAAEeCNfRAAAICNhlAAHaAAD-CN0BCNphCNmDAAD8CNoFAAIAAAAuCNvRCNsDAAA6CNuFAACeAAAuCNzbCNydAADeAAHIAAIWCN8FCN3DAAAmCN7bCN6dAADeAAAoAACOCOAdCN_bAADeAACMAADiCOVdCOUlCOFhAABKCOTRCOMBCOJFAACeCOLDAADyAAAuCOOTAAAICOSDCORFAAHoAABSAAA0AAE0AAECAADSAABmCRlVCO2TCObXAAAWCOjlCOehAABKCOgjAAHaCOiRAAAIAABuCO1jCO0nCOnhAAEeCOpdAAIKCOzfCOwFCOtDAAB4COvRAAAIAAD-COyRAAAIAAD-AAAYAAAeAAIaCQQBCPXlCO6hAABKCPADCO9jAADyCO_RAAA6AABuCPWFCPDnAAAcCPNbCPGfAAAiCPMRCPJXAACaCPLdAADeAAC6AACCCPVRCPQXAACaCPUdCPTfAADoAAC-AAA-AACCAAAuCP3XCPaDAAB0CPujCPdhAAGCCPfRAACaCPnbCPmFCPjdAADeCPlfAACMAABGAAAuCPtfCPsdCPrFAADoAAAuAAGGAABGCP2FCP1fCPydAADoCP0bAACMAAGMAADEAAAuCQPfCQOnCQDdCP8FAAAaCQCDCP_hAAGyCQBRAAA6AAD-AAAuCQNbCQGhAAG0CQMjCQJDAADkCQLFAACMAAAuAAIaAABsAAAeAAAYCQ8XCQnjCQUhAAGCCQmFCQlDCQgfCQZlAABQCQbdAAASCQdRAACaCQfbAAGAAAGGCQinAAB4CQkRAACaAACCAAEWAABACQ7DCQ6FCQzfCQsRAACaCQubAAGACQwdAAASCQylAAFCAAGMCQ1RAACaCQ5hCQ4lAABKAADEAABuAABAAAEWCRalCRJbCRAhAABKCRIFCRHDCREfAAAiCRGdAADeAAC6AAEWAABACRZdCRYDCRXFCROhAABKCRSRCRRfAAGuAAC-CRWjCRVfAABQAAC-AABuAABAAAEWAABsCRkjCRjfCRinCRhFCRgDAAB4AAEWAABAAAAeAAAYAAIaAAEOCZAVCVRjCTiDCSRBCRslAADyCR-nCRvdAAHyCRxZAAEsCR7fCR0TAAA0CR2bAADkCR6RCR5hAABMAAGEAABwCR9XAAB0AAAYCSAXAAB0CSQZCSLfCSEdAABoCSKRCSHTAAA0CSJbAADCAABsAAFaCSPRCSOhAABMAACYAAFYAAAeCStFCSilCSVfAABQCSXXAADICSZnAAB4CSdRCSchAABMAAEwCShdCSgZAAAmAABwAAB6CSknAAB4CSmZAAAmCSsXCSrhCSqRAABMAABwAAEwAAAeCTNTCSwlAAHaCSyXAAAWCTCZCS1nAAEsCS9dCS4fAABOCS8hCS7RAABMAAFYAACYCTBRCTAhAABMAAEwAAFaCTMRCTLfCTKnCTHbAACiCTJdAAIKAACmAAAeAAAYAABwCThRCTgZCTRnAAEsCTdfCTUlAABUCTYdCTXhAABMAAEwCTcbCTbXAAC8AAEqAAAqCTfhAABMAAEwAABAAABWCUGTCTllAAHaCT5nCTodAAIKCTqZAAEsCT4RCT1fCT0FCTvBAAHwCTxbAACiCTzhAABMAAGOAAAuCT3XAAAWAAAYAABwCUFhCT8XAAAWCT-RAABMCUEZCUDdCUCfAABOAAFYAAFaAAAeAAEwCU4ZCUdXCUKlAADICUShCUNRAABMCURBCUQFAAC4AAAuAABeCUcfCUbFCUWdAAC6CUYBAAC4CUabAAC8AAGOAAAuAACYCUjRCUghAABMCUinAAEsAAEwCUvfCUuBCUtFCUodAADoCUqlAABUCUsnAAEsAAFaAAAuAABeCU3dCU2BCU1lCU0FAAH-AAAuAAFYAABeAAB6CVQRCU7hAABMCVPBCVOFCVBdCVAnAAAaAAEwCVJbCVEfAACMCVIlCVHXAADIAAC6AACYCVNlCVMnAAAcAAA-AAGEAAAuAAEWAABwCXjDCWwfCWBZCVgXCVXFAAAmCVZbAAC8CVbBAAB0CVdlAAAYCVfdAAC6AADKCVwTCVjbAAC-CVlFAAAmCVvhCVoBAAA0CVqdAABOCVuRCVtlAABGAADKAABaAABICV4BCVzdAABoCV3hCV2bAADCAABsAABICV6FAAAmCWARCV_nCV-hAACCAABIAABmAABWCWvnCWWFCWNXCWGdAAASCWIlAAFCCWKTAAAWCWMbAAGAAAGMCWVlCWQBAAAcCWURCWThAAFiAABIAABwAAIaCWgBCWfhCWeRCWblAAHYCWdXAAB0AAIaAABwAABICWuTCWjXAAAWCWtRCWobCWnhAAIWAABICWslCWrhAAFwAABIAAIaAABwAABAAABmCXihCXBXCW0BAAB0CW6RCW5nCW4lAAD-AADEAABmCW8TAAAWCXAFCW_ZAAAmAABwAABWCXhlCXURCXFBAAHYCXHTAAFwCXPFCXKZAAAmCXObCXNdAADeAAC6AAC-CXTdCXSbAADeAACMAADiCXgdCXfZCXYFAAAmCXabAADeCXeBCXdTAAA0AAB8AACMAABwAAB6AADEAABICY_FCYCBCYBnCXodAAAaCX0ZCXrlAAAcCXzfCXuTAABACXwXAAC4CXybAACMAABsAADECX2lAAAcCYAfCX_hCX8TCX7RAACIAABwCX-bAACMAAGMAABIAADEAABmCYiTCYVfCYMZCYHbAAC-CYJlAAHmCYLdAABOAADMCYURCYThCYQlAAFwCYSXAAAWAAIaAABIAABwCYhhCYYXAAAWCYglCYbRAAFwCYfbCYedAADeAAB6AACOAADEAABICY-ZCY1fCYuXCYthCYolAAAYCYqdAAC6CYsbAAC8AADMAABICY0hCYzRCYylAABGAADQAABeAABICY9hCY8bCY7RCY6nAACCAABmAABeAACOAABIAAEWAAAuCbGZCZ3XCZETAAAWCZ2RCZbhCZIlAAD-CZSBCZLnAACCCZRjCZOFAAC4CZQDAAHuAAAuAABmCZaFCZVnAACCCZZjCZYDAAFoAAA0AABmAABSCZtFCZeBAAC4CZmfCZhlAAAYCZjbAAC8CZldAAC6AAImCZsjCZrDCZqlAAFqAACYAAA0AABICZ1jCZ0DCZzBCZynAAHsAAEwAABSAAAuAABIAAAyCbFRCbAlCaZhCZ8TAAFwCaGFCZ_BAAHqCaFDCaCjAAFoCaEnAACCAABmAAA0CaQdCaPBCaODCaLjAADyCaNnAACCAABmAAAuAABSCaSnAACCCaYBCaXDCaWjAADyAABmAAAuAABSCa_nCasfCadTAAHmCalFCagBAAAcCakDCajjAABQAABIAAA0CarBCaqDCapjAADyAABIAAAuAABSCa-dCa1BCawFAAAaCa0DCazjAADyAABIAAAuCa3bAADeCa9DCa8FCa7jAAB4AABIAACMAACOAADSAAEwCbEhCbDnAACCAAECAAD6AAAyAAEOCkJZCgifCeLnCdMTCbNbAAC-CcDlCbQXAAAYCbkRCbTHAAAgCbVhAABGCbjjCbcDCbZBAABECbbFAABQAAAGCbeVAABUCbiBCbhFAABAAAAuAAAAAABICbyVCbnjAABUCbtBCbqDAAA0CbsFAABAAAAuCbxDCbwFAAAmAAAGAAAACb-DCb5jCb2BAABECb4FAABQAAAGCb9HCb8hAABKAABMAAAyCcCBCcBFAABAAAAuAAAACc1dCcaFCcHBAABACcZDCcKVAAAmCcSRCcNHAAA2CcPhAACCCcRXAAC6AAD6CcUXAAC6CcYhCcXHAAGyAAAyAAD-AAAACcoHCcdRAAA2CcnBCcijCchDAAIiAAAuCckXAAC6CcmhAAGyAAD-AAAGCc0DCcrXAAC6CcvVCcuBAAA0AAAGCczhCcyRAACCAAAyAAD6AAAuCdLjCc4VAAEsCdGDCc_hCc8BAAIiCc-FAAB4AAAGCdFHCdCBAAIiCdEFAAB4AAAGAAD0CdKBCdJFAABAAAAuAAAAAADACeKVCdPjAAEsCdrRCdWlCdTHAAAgCdVhAABGAABICdcdCdZHAAA2CdbXAAC6AADGCdkDCdjbCdgBAADCCdiFAAAmAAAGAADACdqBCdpbCdoFAACMAAAuAADAAAAACeFBCd4XCdvdAAC6CdxlAAAYCd3bCd0DAADCCd2FAACMAAAuAADACeEhCd_bCd8DAADCCd-FAACMAAAuCeDdCeCHAAGyAAAIAABsAABqCeJDCeIFAAAmAAAGAAAAAAAKCfRFCeqVCepjCeQlAABUCeSDAAAmCekdCejBCeWXAAC6CecHCeZRAAE-CebhAAH6AAD-CeeTAABACeihCehRAABMAAAIAAEwAAAACeobCenBAACMAAAAAACsAABmCfQTCe9XCe0RCevlAAAYCexdAAC6CezbAAC-AACsCe2bAAC-Ce8jCe5lAAAYCe7dAAC6AACsAABmCfFRCfElCfBHAAAgCfDhAABGAAEwAAECCfPhCfOjCfJBAABACfNHCfMlAABKAAECAAAyAABmAAE0AAAKCghjCfyVCfVlAABUCfxBCfwDCfpdCfgHCfbRAAE-CfdXAAC6CffhAAH6AAD-CfiTAAA0CfkXAAC6CfohCfnRAABMAAAIAAEwCfrTAAA0CfvXCfubAADCAACsAAEoAAAuAAAGCggTCgJXCgAHCf3RAACaCf_DCf6lAAAYCf8dAAC6Cf-bAAC-AACsAAAuCgIDCgDlAAAYCgFbAAC-CgHdAAC6AACsAAAuCgXHCgUdCgNRAAE-CgThCgSBCgRDAAEEAAAuAAAGAAE0CgWbAAC-AACsCgfhCgeDCgdRCgcBAABCAAAGAAAyAAAuAAEwAAAKAABmCjgjCiTVCgmnAAEsCiSbChfXChAhCg1DCgsRAABMCguFAAAmCg0BCgxTAAA0CgzHAAGCAAAIAAAGCg3RAABMCg_BCg-FCg7TAABACg9HAAGCAAAIAAAuAAAAChQFChDlAADIChPHChMBChHdAACmChJTAABAChLRAACaAAE6ChODAAAmAAAAAACYCheHChdBChcDChVdAACkChXTAAA0ChZRAACaChblAADIAAE6AAAuAAAGAAEwCiDTChyFChnRChkDAAAmChmBAABAAAAAChtHChqBAABAChsDAAAmAAAAChxdChwlAAC0AAFYAAB6Ch4HCh3BCh2DAAA0AAAuAAAGCiChCh7RAABMCiBdCiABCh_DAAA0AAAuAAAGAAB6AAEwCiRdCiQlCiLBCiIDAADMCiKFAAH8AAAuCiPFCiODAAAmAAAAAAAGAAAQAAAOAAAsCjZDCi4XCilRCiehCiZFAAFoCidBCicTAABCAAAKAAAGCigHAACaCiknCijlAAAeAACYAAEwCi3TCisnCipBAAIiCirFAAB4AAAGCi2hCixBCiwHAAD2AAAyCi1FCi0HAAGWAAAyAAAGAAE0AAAKCjYTCjDnCjCdCi_RCi-bAAA-AAAsCjBbAAA-AAAsAADSCjPhCjOdCjNlCjKRCjJbAAGGAAAsCjMHAABKAAAyAAECAADSCjXHCjWbCjVRCjUdAAHgAADSAAE0AAAsAAEwAAAKCjfFCjeBCjdTAABAAAAKAAAAAAAuCkIlCkHnCjoRCjlHAAIcCjnhAACCAABICkCTCj1BCjsFAABACj0DCjvVAAA0CjzHCjyhAABKAABMAAAyAAAuCkBDCj4XAAAeCj8dCj7bAAA-AAAsCkAVCj_FAAAmAAAGAADSAAAACkGHCkFhAABKAABqAAAIAABmAADECnzVCnyTClvjClUXCkhDCkQBAAA0CkgFCkTnAAB4CkVlAADICkbHCkYRAACaCkahAAGCAACCCkfhCkeRAABMAABwAAEwAAAGCk7HCkkhAAGCCkybCkndAABsCkxBCkwFCkrfAACMCktRAACaCkvlAADIAABGAAAuAAAACk6FCk5BCk2nAAHwCk4RAACaAACCAAAAAAAuClTFClIbClHBClAnAAHwClClAADIClGhClFRAABMAABwAAEwAAAAClSfClRBClMnAAHwClQhClPRAABMAABwAAEwAAAAAAAsAAAuClofCljFClcnClZDAAB4ClbBAAHwAAAAClilClfDAABQClhBAAFkAAAAAAAeClnBClmDAAA0AAAuAAAGClubCltlClsdAAC0AAC6AAAYAAAsCmxDCmwnCmTRCmQFCl_dCl2XAAHECl4bAAFgCl-fCl7HAAGuCl9hAAG2AABIAAAsCmJfCmChAAG2CmEbAAFeCmIlCmHHAAAkAABIAADACmPlCmMhAAG2CmOHAAAkAABIAADECmSBAAA0AAAGCmpfCmmFCmdXCmYdAAASCmabAAFeCmclAAFCAADACmfbAAFeCmlhCmkHCmjdAAGyAACgAABwAABuCmoBAAA0AAAGCmvlCmuHCmthAABKAABuAABwAADEAABmCnxFCnafCnZBCnYnCnFdCm4XAADiCnARCm7bAAAqCm9HAAF2Cm_hAACIAABICnEhCnDHAAGyAABwAABuCnHbAACMCnPhCnOlCnLRAACICnNHAABKAABwAADACnXlCnWHCnVRCnUXAACaAACgAABuAABIAADAAABmAAAACnwlCnvbCnmhCnjRCngdAAGGCniXAAD-AAC6CnlHAABKAABwCnuRCntHCnqdAAHgCnsXAACaAAC6AABIAABuAAAsAADEAAAuAAA8AAEODAYlC0TXCxedCrRZCn6fAAAYCn8nAAAeCpibCoVjCoAVAADICoCTAABsCoMBCoFDAADMCoHFAACmCoLLCoKJAADAAAAMAAAuCoQFCoPDAAFqAAA0CoULCoTJAADAAAAGAABSCozhCoYTAABsCoiVCohLCocJAAEACoeRAAD-CogHAAD6AAAIAABmCoqFColRAAD-CopHCooJAAD0AAIMAAGiCoyJCoxBCowDCovLAAAAAABmAAB4AAHwAAIMCpNFCpMLCpBVCo4BAACmCpAHCo7TAABsCo9DAAAmCo_RAAAyAABCAAEwCpDTAABsCpLHCpGBAACmCpKDCpJRAAEkAABMAAA0AAEwAABmCphLCpWVCpVDCpSBAACkCpUJAAEAAAAGAAB4CpYTAABsCpgBCpfDCpeHCpdJAAAAAAIMAAEwAAB4AAHwAABmCqsjCqDhCqCJCp1HCpoTAAFGCpqVAADICpwBCptDAAD8CpvFAAHkAAFeCp0DCpzFAAFqAACMAAA0Cp3RAAD-CqBTCp6LAADGCp-DCp9VAADIAAAyCqAVAADIAAAyAAB8AAAsCqXFCqGDAAFqCqWJCqNTCqKLAADGCqMBAABAAACOCqVRCqSBCqRHAACeAAEwCqUVAADIAAA0AAIWAAAsCqrJCqqBCqhDCqcTAADQCqgRCqfHAAHiAAEwAAIWCqjVAADICqpRCqoHCqnTAAAIAAFeAAEwAAG2AACMAAAsCrQLCq7VCq6JCq1BCqyDAAAACq0FAAGkAAB4Cq5DCq4FAAAmAACMAADkAAAsCrPTCrKHCrJJCrEBCrBDAAAACrDFAABAAAB4CrIDCrHFAAHWAACMAADkAAAsCrOhCrNRAAD-AAGiAAEwAACiAABmCutVCsyTCrVjAADICrXbAABsCsFLCryHCrbhAAD6CrdRAAAyCrpDCrgBAAA0CrmFCrjfAAASCrlJAAAKAAAsCroJAAAKAAAGCrxFCrsJAAAKCrwBCrvfAADiAAAsAAF6AAFoCr0JAAAKCsERCr3hAAD-Cr_FCr-fCr7DAAASCr9BAADiAAD8AAAsCsDBCsCDAAA0AAE4AAAGAABwCsdDCscnCsJFAAHECsTRCsMhAAD-CsOBAAA0CsSJCsRHAAAIAABIAAAGCsVBAAA0CsbJCsaHCsZhAAFGAABuAABwAAAGAABmCsxFCswnCshBAAEqCsphCskRAAD-CsoHCsnJAAFGAAAAAABwCsvHCsuJCstRAAAIAABuAAAAAABIAABmAAAuCtyRCs1hAAD-CtTDCtGFCs5fAAASCs7nAAHECtFJCtEHCs_BAAA6CtBLAAAyCtDjAADIAABmAAEwAAA8CtSBCtRJCtKbAACkCtMHAAA6CtOjAADICtQLAAAAAABIAAA8AABACtVjAADICtjLCtYHAAAyCtiJCthBCtgFCtdbAAEACtffAAHSAAC-AAE4AAEIAAA8CtxBCtwFCtvnCtobAAAqCtuJCttHCtsfAAGsAAC-AABIAAA8AABmAAAuAAEWCusHCt1jAADICuPhCt4LAAD6CuEDCuDJCt8BAAHCCuCFCt_fAAASCuBbAAD0AAC-AABAAAA8CuOBCuNFCuMJCuJbAAD0CuLfAACqAAC-AAA8AAAuAAEWCurLCueDCuZFCuUfAAASCuYbCuXJAAEAAAA8AAC-CudBCucJAAAAAAA8AABACuqBCupFCukbCujJAAEAAAA8CuofCunJAAHSAAA8AAC-AAFoAABCAABuAABwCwZTCvmRCuxhAAD-CvlLCvIjCu1JAADGCu_BCu4DAADQCu-FCu7bAABsCu9fAADiAAAsAAAmCvHFCvGDCvDfAABQCvFbAABsAAAsAAB2AAAGCvkHCvVDCvMBAABeCvObAABsCvSFCvRnAAHQAAEsCvUJAAAIAAAGCvjFCveBCvZbAABsCvbJAAAICvdfAADiAAAsCvgbAABsCviJAAAIAAB2AAAmAAFmAAEOCwYHCwXLCv-jCvrJAADGCv1DCvuBAADQCv0FCvxfAABQCvzbAABsAAAsAAAGCv9BCv8FCv5bAABsCv7fAADiAAAsAAAmAAB2CwWhCwBbAABsCwLBCwEDAAIICwKFCwHJAAFGCwJfAADiAAAsAAAmCwTDCwQFCwPnAAG-AAEsCwSJAAFGAAAGCwVJAAFGAAB2AABMAAEOAABwCxdJCxcLCwvjCwmDCwfBAAAACwlFCwifAABQCwkbAADAAAC-AABACwuFCwtBCwqbAADACwsfAADgAAC-AAA0AAAmCxBhCxAnCwzRAAD-Cw_HCw6BCw3FAAHOCw5DAAAAAAAmCw-DCw9FAAG-AABAAAA0AABwAAEsCxNDCxMnCxLHCxGBAAAACxKFCxJRAAHQAABMAABAAAFmAAEsCxbFCxaBCxZnCxSbAAAqCxYHCxXRCxWfAAGsAAC-AABMAAFmAAEsAAA0AAAmAAEOAAA8CxiZCxhnAAAeAAAwC0SnC0RfCzMFCyHVCxoDAAFCCx-TCxrjAADICxtbAAFECx9JCx2HCxxhAAFGCxzLAAAKCx1RAAAIAABuCx4LAAAKCx8RCx7hAAD-AABIAABwAADeCyGJCyFbCyCLAAEGCyEBAACMAAEWAADaAAA8CyvTCyKbAAFECycDCyNjAABQCyVhCySHCyRLAAGUAAEOCyURAAD-AABwCybHCyaRCyZJAAAIAADeAABMAAFmCyuBCytJCykhCyhHAACqCyjRAACIAABwCysLCynjAACGCyrHCyqRAAAIAABMAAFmAAEOAADeAADUCzLLCzKJCy9BCy0jAACGCy6hCy3HAACqCy5bAACMAADaCy8bAACMAADaCzJDCzAjAABQCzGhCzDHAAGUCzFRAAD-AABwCzIbAACWAADaAAA0AAA8AAEOCzwTCzZVCzQbAAFECzYBCzTDAAA0CzXLCzWJAAAKAADeAAAuAADYCzvDCzsBCzdjAADQCzlhCziHCzhLAAIIAAEOCzkRAAD-AABwCzrLCzqHCzpRAABeAABMAAFmAAEOCzubAAFEAADYAAAmC0QBC0PJCz6LCz5bCz2VAAEGCz4DAAAAAAAmAADaC0OVC0FRC0EDCz_hAAD-C0BjAADIC0DHAAA6AABIAAAuC0NHC0IjAADIC0MhC0LDAAHCAAAuAABuAABwAAEOAAA8AABAAAAEAAAwC9ldC9kZC5tVC24TC09jC0abAAC0C0qFC0dBAABAC0fDAAAmC0hfAABUC0pLC0mHC0lJAAAKAAAsC0oJAAAKAAAsAACOC0sfAABUC08JC01HC0wLAAAKC00BC0zDAAA0AAAuAACMC07BC04DAAA0C06LAAAKAAAuAACMAAAsC2HhC1IbC1BRAAGGC1HHC1ELAAImC1GnAAA-AABmAACaC1oFC1LDAAAmC1dJC1UHC1PBAABAC1RLAAAKC1TfAADwAACOC1WBAABAC1YLAAAKC1cRC1bfAABGAACOAACaC1nfC1gRAABGC1mHC1jLAAESC1lBAABAAAAAAACaAAAsC14LC1vHC1sJAAAKC1ufAAESAAAsC1xJAAAKC13BC12RC11fAABGAAAsAACaAAAGC2GDC17BAAA0C2FJC2AHC1_fAADwAACMC2ERC2DfAABGAACMAACaAAAGAAAuC2dLC2KJAAAKC2QDC2NBAAA0C2PFAAAmAAAGC2YFC2TBAABAC2XHC2WRAAAyAAHuAAD8C2cHC2bRAAAyAAGqAAE4C2tDC2snC2hbAAA-C2jBAAA0C2lFAAAmC2rHC2qJC2pRAAAIAACcAAAGAABIAABmC23FC2wBAABAC22HC21RC20JAAAIAAAAAACcAABIAAAuC4mRC3dhC3QFC29DAAAmC3PJC3ILC3BbAAD4C3DjAABMC3FHAAAyC3HfAABGAACwC3OBC3LbAAGmC3NfAABGAACwAADqAAAWC3SfAABGC3cbC3XLC3WJAAD4AAAWC3bBC3aDAAFSAAAuAADuAACwC3_FC3gDAAAmC3-JC3zLC3qbC3lBAAGkC3njAADAC3pHAAAyAAD2C3sHAAAyC3uBAAGkC3yjC3xfAABUAACwAAD2C39BC36jC33bAAH8C35fAABUAACwC38HAACeAABIAADqAAAWC4lBC4WDC4LbC4EjAADMC4KJC4HLAAAAC4JHAAA6AABIAAAWC4VJC4OHAAA6C4QLAAAAC4UjC4TfAABUAACwAABIAAAWC4kLC4hjC4gJC4bbAADAC4dHAAAyC4ffAABUAACwAAAWC4jHAAAyAAE4AAAuAADuC5sHC49jC4qfAABUC48bC4zBC4unAAEsC4yJC4xhAAD0AAFOAAAWC47JC42LAADAC46FC45DAAAmAADqAADuAAAWAACwC5TLC5GhC5FJC5CbAAD0C5EfAAESAACwAAAWC5OBC5NJC5KDAAAAC5MFAAGkAAGqAAAWC5SFC5RDAAAmAABCAADuC5rhC5gFC5fJC5cBC5ZbAAD0C5bfAACqAACwC5eDAAAmAADqAAAWC5qBC5pDC5oJC5lbAAD0C5nfAACoAACwAAAWAAAuAADuAACcAACaC8dTC7IRC6VhC5ybAAGGC6EFC51BAABAC6BDC6ALC55HAAEkC57jAAFoC59JAAHWC5_fAABGAAAsAACQC6DfAABGAAFQC6UDC6PJC6OLC6JHAAAIC6LBAAAAC6NfAABGAACMAACQC6TBC6SfAABGAAAsAAAGAAFKC7HLC6uJC6ZHAAAIC6tjC6kDC6dBAAAAC6fbAADAC6hFAAHWC6jfAAFMAACMC6mbAADAC6sFC6pBAABAC6rfAAFMAAFQAAFKAAGCC68BC6xFAABAC67DC60HAABeC66jC63bAADMC65fAABEAAAsAAGCAAFKC7GDC7FFC7AHAAEkC7EnC7DjAAB4AAGCAAEwAAAGAAB0AACQC8cHC71hC7gJC7fLC7WDC7PFAAHWC7RbAAD0C7TBAAAAC7VfAADwAACMC7YbAAD0C7eFC7bBAABAC7dfAADwAAFQAAFKAACQC7wDC7vLC7oFC7lbAAGSC7nfAAGUAAAsC7uBC7rbAAGOC7tfAAGQAAAsAAAGAACQC70FC7zBAABAAAB0AAFKC8bLC8KDC8JjC78BC77nAAIiAAFOC8EJC7_bAADAC8BFAAHWC8DfAAFMAACMC8IFC8HnAAB4AAFOAAAGAABMC8aFC8NBAABAC8TbC8SJC8RjAADAAABMAAB0C8ZfC8YJC8XjAAFMAABMAAB0AAFQAAFKAACQAACaC9jLC9iJC9dFC9CBC8vjC8kbAADAC8sHC8nhAABIC8pRAACeC8rfAADgAACwC8ufAADgAACwC85HC82hC8zbAAD0C81fAACqAACwC84RAACeAABMC9BRC9AhC89bAAGmC8_fAABGAACwAAGCAACaC9cDC9RhC9KHC9HbAAD0C9JfAAGUAACwC9QRC9NbAAGoC9PfAABGAACwAACaC9XjC9UbAADAC9WfAABQAACwC9bRC9aHAAEkAAGCAABMAAA0C9hDC9gBAAAAAADuAAFKAAAWAACQAAC2DAXnDAWfDAVZC-0VC9rjAABUC-FhC9uRAABGC-EHC99JC9yLAAESC90TAADwC96BC93FAACqC95DAACoAAAuC98bAAG0AABsC9_LAAESC-DTC-CbAAC-AADeAAAWAACaC-dTC-IbAAC-C-UBC-LDAAA0C-NFAABAC-TLC-SHC-RJAAAKAADeAAE4AAAuC-cFC-XDAAAmC-bLC-aJAAAKAADeAAFyAADYC-nRC-mbC-lJC-iHAAHUC-kLAAEQAABIAAAWAABsC-vBC-ubC-tLC-sJAAEQAAAWAACcAABsC-zDC-yFAAAmAADuAABCC_uTC_RRC-4hAABGC_KDC_DjC-8BAABEC--FAABQC_CJC_BLAAFMAACQAAAGC_JHC_GJAAAIC_IbAAC-AADeAAGCC_MbAAC-C_QBC_PFAABAAAFKAACkC_nDC_ajC_VBAABEC_XFAABQC_ZbAAC-AADYC_mLC_lHC_khC_fJAADwC_hFAAGUC_jBAAGQAAAGAABMAACaAACQC_rBC_qFAABAAAFKC_tbAAC-AACkDAULDATJDAOFC__BC_0jAACGC_6HC_3hAACqC_5RAACeAABMC_-RC_9hAABGAAGCAACaDANDDACjAABQDAIHDAFhAAGUDAHRAAEkAABMDAMRDALhAABGAAGCAACaAAA0DASBDARDAAAAAAFKAADuAAAWAACQAAC2AAAEAAAwDLOfDLNnDGWZDB7VDAejAAEsDBeDDArbDAiFAAAmDAkBAADCDAmTAAC-DAqLDApJAAEQAAAGAACyDAtFAAAmDBdLDBIHDA9JDAyTAAAKDA0RAAAyDA6XDA3dAAC6DA5BAAAAAADYDA8BAAAAAADuDBHdDBAXAAC6DBCRAAAyDBGTDBFBAAA0AAAGAAAWAADeDBUJDBLBAAAADBTdDBOXAAC6DBSRDBRTAAAKAADuAACaAADYDBcdDBXXAAC6DBbTDBaBAAA0AAAGAAAWAADeAACyDB6LDBtJDBibAAEQDBsFDBlBAAGkDBnTAAAKDBrXDBqdAAC6AADMAADQAAIEDB5BDB4FDBxTAABADB3XDB0dAAC6DB2bAACMAADeAAAWAAIEAADyAACyDEDTDDOhDB_bAAC-DChFDCCBAABADCSDDCPLDCGHAAG-DCIRAACCDCOXDCLJAAHWDCNdAAC6AADeAACaDCRjAAB4AACyDCcJDCVRAACCDCXHAAHcDCbXDCadAAC6AAFUAACaDCgdDCfXAAC6AAB0AADeDDBDDCwjDClBAAIiDCvJDCoRAACCDCqHAAHcDCuXDCtdAAC6AADYAACaAAAGDDALDC7JDC0RAACCDC6XDC3BAAAADC5dAAC6AADYAADIDC_dDC-XAAC6AADIAADeAACyDDNXDDEdAAC6DDMJDDLLDDIHAAHcDDKRAACCAAEcAAAuAADeAAFKDD6XDDRdAAC6DDTbAAC-DDpBDDgLDDfJDDYDAAAADDaFAABADDeHDDdRAAAIAAEaAABKAADeDDojDDnRDDmHDDlJAAAIAADeAABKAAEKAACyDDzDDDyFDDvLDDuJAAHWAADeDDxjAAB4AACyAADYDD5JDD4HDD3RAAAIAAFSAABKAADeDECjDEBHDEARDD_LAACEAACQAAD-AABKAADIDF7XDEmRDEHdAAC6DEdjDEOLDELHAACEDENhAACCAABKDEcbDEVDDESFAAB4DEUBAADkAABSDEbJDEaBDEZFAACMAAAuAAA0AAAKAAIoDElJDEkbDEhHAAHUDEjhAACCAABKAAC0AAHaDFoJDFRLDE-DDE1bDEsBAAAADEuFAACWDE0HDExhAAG0DEzjAACSAABMAABWDE3dAAC6DE9hDE8HDE7jAABIAAC0AAHgAAGGDFQBDFJFDFCbAACMDFEdAAC6DFIhDFHHAAHOAAHgAAGGDFPhDFOHDFNjAABIAAIEAAEcAAEaAAA0DFnhDFgBDFZFDFWbAACMDFYdAAC6AAIoDFfDDFeHDFdjAAD8AACyAAAyAAAuDFmDDFlFDFkjAAB4AACyAABSAAA0AAEKDF6hDF5LDFwDDFvHDFujAABIAAHaAAAIDF4BDF3FDF0bAACMDF2dAAC6AADeAAAMAAA0AAAKAAFwDGVLDGUJDGTjDGEFDGBBAACGDGDDAAB4AAA0DGMHDGHbAACSDGLBDGKDAAAAAAFKAADuDGSRDGRDDGQBAAAAAADuAAFKAACaAADIAAAWAACQDJMFDILjDHYhDG5VDGqTDGdBAAHwDGfRAABMDGpXDGidAADcDGkbAACiDGoHDGnJAAEeAADeAABwAAC2DG4XDGtdAADcDG3bDG2JDGxDAAB4DGzLAACSDG1BAACMAAEWAAA8AADaAAC2DHXLDHIJDG9BAACGDG_HAABIDHHRDHCbAACSDHETAABqDHGDAAB4AAA0AABwDHKDAAB4DHWBDHVTDHORAACIDHUXDHRdAADiDHTHAABIAABwAAC2AAA8AAB2AAEODIKXDHtdDHcVAADcDHkBDHfTAADiDHjLDHiJAACGAAA8AAEODHsLDHnDAAB4DHrJDHqTAADWAAA0AAB2AAEODIBbDHwBAACMDHyDAAB4DIARDH7JDH2LAACSDH6TDH5HAAAIAABKAAEWDH_VDH-TAACiAAA8AAB2AAEiDIJTDIIJDIHRDIGHAAAIAABKAAEiAADeAADaAAC2DJLVDJKXDIndDIQDAAASDIYBDITTAADiDIXJDIWLAAHSAACyAAA8DImLDIlJDIghDIdRAAHIDIfHAAHMAABwDIkHDIjRAAAyAAEiAABKAADyAACyDJDbDI8hDIxDDIsRAAG2DIwHDIvLAAG-AACyAABwDI5JDI0HAAG0DI4LDI3RAAHGAABwAACyDI7BAACMAADyDJCRDJBHDJALAAAyAACyAABKAAEiDJJTDJIJDJHLAAAKAACyAADeAADaAAC2AAIGDLMXDKlVDJ-RDJpjDJcTDJThAABMDJVbAACiDJXdAADcDJbHDJaJAAAIAADeAABKDJedAADcDJobDJnJDJiLAACSDJmBDJlDAADkAAAuAABAAAA8AADaDJ9LDJ2JDJtHAAAyDJ1hDJwbAAHGDJyTAAAKDJ0dAAHIAADaAABKDJ8BDJ7DDJ6TAAA0AAA8AAIEAAAGAACyDKkhDKjHDKSjDKLJDKELAABIDKGTAAEeDKKBDKJDAAD8AAAuAABADKRTDKOdAADcDKQbAACiAADeAAA8DKiLDKbJDKWbAAG0DKYTAAAKDKadAAHMAADaDKhBDKgDDKfTAAA0AAA8AAIEAAAGAACyAABwAAEiDLLDDLKjDK5BDK4LDKrJAAAADK3TDKyhDKvRAABCDKxHAABIAABwDK0bAADkDK2dAADmAADeAAA8AAEODLJJDLILDLHTDLChDK_RAABqDLBHAABIAABwDLEbAACSDLGdAADWAADYAABAAAEOAAAGAAIGAAAmAAC2AAByAABk"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1331
