module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1235

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1984, 1472, 448, 1824, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 144, 257, 258, 260, 264, 272, 513, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [68], [129], [40, 528, 544, 1040, 1056], [130], [132], [513], [257], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨204, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨816, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨922, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨1360, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨51600, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1632, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1619, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨52416, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298176, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5312, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨4361, ⟨[(0,6), (4,6), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨41104, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198224, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨422154, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨418560, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨297619, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨51859, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543379, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591116, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨4755, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨594176, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789139, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364800, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549008, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45312, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426131, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201068, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨329984, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨301056, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨297482, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40969, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45571, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789002, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546816, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792576, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591296, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589916, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4806, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨51910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543430, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297670, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789190, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589968, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4496, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨789696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788880, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4444, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨5209, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨4768, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655468, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660576, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201360, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨656745, ⟨[(0,6), (4,6), (1,7), (2,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨426041, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548873, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52313, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1481, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨196656, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52236, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789516, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196694, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1708, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨427532, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51872, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789152, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨427712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197894, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1379, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨360592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430339, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198300, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨553216, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330908, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨330832, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨430592, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1738, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨196762, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨330288, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨869, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨430437, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330394, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330757, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52373, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917651, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655507, ⟨[(0,6), (1,6), (0,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5226, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨789653, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200970, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨427669, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197984, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196709, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198149, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨4410, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨42661, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591525, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430384, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196777, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1589, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41123, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589987, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360611, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52390, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549027, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789670, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550565, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨201120, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨789593, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789049, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426182, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330243, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨427609, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51769, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201158, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4665, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨45616, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594480, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198090, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨659968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360645, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395776, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨51653, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41157, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417840, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4716, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨553475, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1436, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨41018, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360506, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51514, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨422597, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨419333, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨46085, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549061, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550595, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42691, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419408, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨674304, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨697936, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨4515, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨5286, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨696368, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨4549, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨591450, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42586, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362074, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41052, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330326, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨360540, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42556, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362044, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591420, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51820, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431110, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52330, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590021, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330409, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨430422, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330953, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨198345, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨591555, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362179, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42432, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333882, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨427459, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550336, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365104, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655417, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333833, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨594435, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365059, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201225, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨660486, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨937, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨41888, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361376, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417795, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨425994, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨365573, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365648, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431187, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396294, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨396371, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨399370, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨365667, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330851, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨857093, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨857168, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41926, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431157, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431200, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396341, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨399417, ⟨[(0,6), (4,6), (0,7), (1,7), (3,8), (4,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396384, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨46160, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361226, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361414, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201833, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨46179, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594533, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594949, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427414, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608512, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨630784, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨591210, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5269, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨590700, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590602, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656908, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42252, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51548, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361740, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656220, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788899, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427324, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51619, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333916, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨201308, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨595024, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788933, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361894, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422409, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨550310, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42406, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201413, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨553989, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201893, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198060, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨550156, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨423002, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨417878, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45654, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365142, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594518, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426761, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330806, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨365622, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨46134, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333968, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨201878, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨426949, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201818, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BcYZAhhRALgHAAFBAAAaAEjDAAITAAAiAB6VAALFAABQAA5NAAuhAAPJAAAMAARnAAA6AATjAADaAAVPAAAYAAlXAAefAAZlAAA-AAbdAABCAAdbAABEAABAAAkbAAhlAABKAAjLAADWAACSAAAcAAtlAAofAAA-AAsbAArdAAAgAAE-AAAcAAEcAAwJAAAMAAyPAAAYAA4nAA1jAACaAA3LAADWAACWAABuAB5JAA8PAABwABghABLfABAlAAA-ABCnAAA6ABELAADkABKXABHbAABEABJdAABCAAE2AACoABNjAADaABXXABQnAAA6ABWbABTlAABKABVLAADkAACSAAEgABZLAADkABflABedABdbAAAgAAEgAACmAACSABufABtnABkjAACaABqXABndAABCABpLAADkAADgABsLAADkAADgAAFiAB4nAB3lAByXAABeAB0LAADkAB2jAACaAADgAAEaAAFiAAAsADqhACjJAB-jAADaACQlACBXAABKACDfAAA-ACFPAABwACHLAADkACPdACKbAAAgACOFACNNAAB6AAAQAADmAACmACSPAABwACiXACffACWdAABCACYbAABEACeFACbNAAB6ACdLAADkAAAQAAEyAChLAADkAACSAAEcACljAADaAC_lACoXAABKACqfAAA-AC0PACtLAACYACvnAAA6ACzNACyFAAAEAADuAAAQAC-bAC3dAAAgAC9FAC8LAC7NAAACAAAUAACmAADQAAAcADpXADQdADDnAAA6ADFfAABCADNPADILAACYADMNADLFAAAEAADuAAAQADPbAACIAAAcADibADTfAABEADbLADWPAACYADaFADZNAAACAACsAADcADhFADgNADfPAAAEAACSAAAQAADuADoLADnNADmFAAACAAEyAAE8AAEiAAEcAD4JADtLAADkADvPAABwADzFADyNAAB6AAAQAD3nAD2jAACaAADiAADoAEcjAEHlAD8fAAGOAD-nAACaAEGPAEBLAACYAEFFAEENAAAEAAAQAADuAABuAEZPAEKLAACYAEYXAETdAEOnAABcAESFAERNAAAEAAAQAADuAEXFAEWNAAAEAAAQAADuAADGAEbnAACaAABuAEiLAEhNAEgFAAACAADiAAAeAACWAIzJAGyhAEnPAABwAEpnAAA6AFffAEslAAA-AFCFAEvNAAB6AExVAABQAE7TAE0LAAAIAE6XAE3bAABEAE5dAABCAAD6AAB2AFBXAE-bAABEAFAdAABCAAE4AAB2AFQTAFFLAAAIAFPNAFIVAAAMAFOXAFLbAABEAFNdAABCAAD6AAD8AAACAFaXAFTbAABEAFVdAABCAFZVAFYNAAAMAAE2AAA2AFeNAFdVAAAMAAA2AABsAF5NAFoLAFjTAAAIAFlVAAAMAFnFAAB6AAA2AFqVAAAMAFsFAAB6AF4TAF1lAF0bAFxXAABKAFzdAAAgAAD4AADyAF3jAACKAACSAAA2AGdLAF8TAAAIAGOFAF_VAABQAGHXAGGbAGDlAABKAGFjAACWAACsAAE6AGNlAGMdAGLbAAAgAAE6AAAUAAAWAGWXAGVbAGSlAABKAGUjAACWAAEGAAEgAGclAGbdAGabAAAgAAEgAABmAABqAGxFAGgVAABQAGwTAGplAGobAGlXAABKAGndAAAgAAAUAADyAGvXAGubAGtjAACKAACSAADyAAAWAAAQAAACAG0PAABwAH2FAHVfAG4bAABEAHIlAHHjAG8TAADAAG-VAABQAHANAAB6AHGnAHDXAABMAHFLAADqAAAQAAFsAAAoAHUdAHLXAABCAHTTAHONAAB6AHQVAABQAHSLAAAIAAGeAAEIAAAgAHnLAHYNAAB6AHaVAABQAHcTAAAIAHmlAHlnAHgXAABeAHkbAHjdAAC6AAAUAAE6AAFsAAFuAH1nAH0lAHrVAABQAHtXAABeAHvNAAB6AHzTAHyjAAEYAAAoAAAQAAD2AAD0AIONAH5VAAAMAINTAH8LAAAIAIElAIDnAIAXAABeAICjAAEYAAAoAAD0AIMfAILXAIIdAABCAIKbAABEAAAgAADOAAD2AAA2AIifAIhLAISTAAAIAIcXAIbnAIWdAABCAIYlAABMAIabAABEAAAgAAFiAIglAIfjAADqAAAoAAEIAAACAIylAIxnAIwLAInTAAAIAIpXAABeAIvVAIubAItdAAC6AABmAAEgAAA2AAACAAFiAAEaAKJhAI2nAAA6AJQPAJPLAI6TAAB-AJAVAI9NAAAYAI_FAABQAAAsAJCjAAEAAJKlAJFXAABKAJJNAJIFAAAEAAA2AAASAJONAJNFAAAEAAA2AAASAAAAAJmlAJTfAAA-AJlbAJWXAABKAJYdAAAgAJkTAJdFAJcjAACKAADUAJjLAJiNAJhVAAAQAADQAAAsAAAAAAAuAAAcAKIjAJpTAACKAKHXAJ6bAJzFAJuVAABQAJyLAJxNAABIAAASAAAAAJ5LAJ4NAJ3VAADeAAA2AAAsAAAAAKGLAKBNAJ-FAABIAKAVAADeAAA2AKFFAKEVAABQAAASAAAsAAAAAAA8AADSAKbPAKaLAKNTAAB-AKTVAKQNAAAYAKSFAABQAAAsAKZjAKYFAKXNAAAEAAASAAA2AAAoAAAAALfnALejALHfAK2XAKhdAABCAKjlAABMAKtFAKmVAABQAKsLAKpNAACAAKrTAAEYAAASAAAAAK1LAK0NAKxTAAEYAKzVAACCAAA2AAAsAAAAAK4TAAEYALAVAK7FAABQAK_LAK-NAACCAAAsAAAAALGFALFLALENAACAAAASAAAAAAA2ALdlALKTAAEYALUVALNXAABeALTLALQFAABQALSNAACCAAAsAAAAALcLALbNALYXAABeALaFAACAAAA2AAASAAAAAAC0AAAoAABuAUiPALjJAABwAPnfAM2hALnlAAA-ALpnAAA6AMVBAL-DALtLAAFCALvTAAA0ALxjAAAoAL3VAL0NAAAYAL2FAACyAACAAL9XAL8NAL7FAAFIAAHQAAAQAAEcAMUjAMBTAACKAMLFAMENAAFIAMGVAACyAMKXAMJLAAEAAAAQAABaAMTVAMONAAAYAMSXAMRLAAEAAAACAABaAAA2AACaAMhLAMYTAAB-AMajAAEAAMgXAMdbAABEAMfdAABCAACOAAEcAM1jAMkTAACKAMsVAMrDAMoNAAAYAMqFAACuAAAsAAAAAM0XAMzDAMyFAMxNAAEOAAAQAADuAAAAAAEEAAF6AOmBANdNAM6VAAAYAM8FAAFIANMTAM_LAAB-ANLjANClAADAANEbAABEANIXANHdAABCAAAgANKDAAA0AAIKAACWANUXANPdAABCANRlAABMANTbAABEAAAgANcDANXLAAFCANbjANalAAC2AADGAACWAAA2AODLANgDAAFCANiTAAB-ANwXANrnANmdAABCANolAABMANqbAABEAAAgANvFANuVAACyAAFKAABiAN-nAN5FAN0VAACyAN4lAN3jAACSAAAeAAC-AN9lAN8jAACSAACgAAFSAOCjAOBlAACSAABaAACaAOljAOUTAOHlAADAAOJbAABEAOLnAAEYAOTFAOOVAACyAOSXAORdAABCAAAgAAC-AABiAOkVAOXFAACyAOfXAOadAABCAOclAABMAOebAABEAAAgAOjDAOilAAC2AADGAAACAAAQAACWAPmnAOvXAOqdAABCAOslAABMAOubAABEAAAgAPRjAOyTAAEYAO-VAO1NAAAYAO5DAO4FAAGEAAAsAO9lAO8LAACSAAAAAAEIAPIlAPBLAACSAPHDAPGFAPFNAAEGAAAQAADuAAAAAPQDAPPFAPOLAPNNAAACAAC-AADGAADOAAEIAPlLAPUTAAB-APeVAPdDAPYbAABEAPaFAAFEAPcNAAAYAAAsAAAoAPkDAPjFAPiNAAACAAAeAADiAAAoAACWAAByASLnAPqhAAA6AREBAQLDAPuLAAFCAPwTAAA0AP-VAPzFAACyAP1NAAAYAP9lAP4XAABeAP8bAP7dAAC6AAFcAAFQAAFUAQKNAQBFAAFIAQJlAQEXAABeAQIbAQHdAAC6AACcAAFWAAFYAAAQAQ1lAQOXAABeAQgFAQRNAAFIAQXTAQULAAB-AQWjAAEYAACWAQZVAACyAQfLAQebAQddAAC6AABOAAFMAAAQAQqNAQjVAAAYAQpTAQmLAAB-AQojAAEYAACWAAA2AQ0LAQtTAAB-AQzVAQybAQxdAAC6AABOAAFQAAA2AAACARDLAQ4TAAB-AQ-NAQ7VAAAYAQ9FAAFIAAA2ARCFARBVAACyAAFOAAFUAAEsASKlARHXAABeARvLARcNARLVAAAYARNTAAB-ARVDARQFAAACARUbARTdAAC6AACcAABUARbFARabARZdAAC6AABOAABUAAA2AReTAAB-ARuFARnDARiVAAFEARmbARldAAC6AACQAABUARtVARsbARrdAAC6AABOAABUAAASAAAsASJDASAFAR1TAR0jAAEYAACWAR5VAR4jAAGEAACWAR_NAR-bAR9dAAC6AAEMAABUAAAQASINASDVAAAYASHTASGjAAEYAACWAADuAAAsAAAAAADwATzBASyDASfFASQLAAFCASSTAAA0ASajASVhAAAoASXVAACyASZNAAFIAAAQAScVAACyASeNAAFIAAAQAShLAAFCASrhASkjAAAoASmTAAA0ASqVASpNAAAYAACAAAHQASxNASuTAAA0ASwVAAAYAAFaAABiATyjATXTAS2hAACKATGNAS5LAAB-ATFbATElAS9FAAFIAS_XAAEcATBVAAAYATDdAAAmAACcAAEsAAEqATWFATVbATSlATLdAAAmATNLAAB-ATPVAACyATRXAAEcAAFgATULAAB-AAEsAAHGAABiATlVATaFAACyATcNAAAYATkhAThXATgLAAEAAAACATjLAAEAAAACAABiATxFAToNAAFIATwhATtXATsLAAEAAAAQATvLAAEAAAAQAAFKAAA2AACaAUhhAUGjAT3LAAEAAT5TAACKAUFDAUAFAT9VAACuAT_NAAEOAAAQAUEVAUDNAAAYAAAsAADuAAAAAUgLAUJTAAB-AUfDAUQVAUNFAAFEAUPNAAAYAAAsAUeFAUTNAAACAUdbAUYXAUXlAABKAAEKAUclAUbdAAAgAACQAAECAABUAAHQAACaAAF6AAByAbCnAUlhAAA6AYZfAWijAUpTAAEYAVfVAVClAUtXAABMAU3LAUwNAACCAU2FAUzJAADqAU1BAACyAAAGAAAEAVBDAU6FAAFeAU8BAAC2AVAJAU_NAAAMAAAEAAAGAACYAVEbAABEAVSDAVHFAAGEAVRNAVKLAACCAVMJAAAMAVQXAVPdAABCAAAgAADGAAAEAVWXAVVdAABCAAAgAVeJAVZNAAAMAVdBAVcFAACyAAAEAAEIAADMAVnXAVidAABCAVklAABMAVmbAABEAAAgAV_lAV0LAVrJAADqAVzBAVuDAAC2AVyFAVxNAADKAADCAAA2AAAGAV-DAV9FAV4BAAC2AV8JAV7NAAFmAAAQAAAGAACiAACYAWZJAWSLAWDbAABEAWLBAWGDAAAAAWKFAWJNAAAsAADCAAA2AWRDAWQFAWPNAAACAAFoAADOAAEIAWYNAWXBAWWFAAAsAACiAAFkAAAQAWhDAWgFAWfLAWeNAAACAAC-AADGAAC8AADMAX4BAXbJAWmbAABEAW8DAWpTAAA0AWvXAWsdAABCAWulAABMAAAgAWxLAAAAAW3NAW0FAAAsAW2VAAAMAACiAW7VAW6FAACyAAAEAAAQAXMFAXDXAXAdAABCAXClAABMAAAgAXLLAXGTAAAIAXINAAAsAXKVAACyAADCAACYAXSXAXPdAABCAXRlAABMAAAgAXaLAXVTAAAIAXZVAXYNAAAMAAAEAAA2AACYAX3DAXebAABEAXkXAXhdAABCAXjlAABMAAAgAXmTAAA0AXuVAXtLAXqFAACyAXsNAACwAAAEAACWAX2lAX1FAX0LAXzNAAACAAAeAACWAAC4AAEcAADEAYYJAYXLAX8TAAAIAYEXAX_dAABCAYBlAABMAYDbAABEAAAgAYOVAYNDAYIbAABEAYKFAACqAYMNAAAMAAAEAAAoAYWlAYVDAYUFAYTNAAACAAFqAADiAAAoAAEcAADsAAAGAaFBAZGJAYhTAYeDAAA0AYgLAAAIAACYAYnVAYkFAACyAYmNAAAMAAAEAY5XAY0DAYrLAAAAAYtdAABcAYvlAABeAYzFAYyNAAAsAAAQAACiAY4FAY3NAAAsAADCAAA2AZBDAY8LAAAAAZANAY_FAAAsAACiAAAQAZFNAZEFAAAsAAA2AADCAaElAZrDAZKTAAA0AZcFAZNVAACyAZPXAABeAZXLAZSNAAACAZWbAZVdAAC6AAAUAAAcAZbdAZabAAC6AAAcAACmAZqbAZfdAAC6AZnVAZkLAZjNAACwAAAEAZmXAABeAACmAZpXAABeAACcAAAcAaDjAZuTAAEYAZ4VAZxXAABeAZ3LAZ0FAACyAZ2NAACCAAAEAACYAaCLAZ7XAABeAaBNAaAdAZ_bAAC6AAAcAABOAADCAACYAADEAAC0AbBlAbAJAarLAaKTAAAIAacNAaNVAAAMAaPXAABeAaXDAaSFAAACAaWbAaVdAAC6AACcAABUAabdAaabAAC6AABUAABOAaqbAafdAAC6AanVAakDAajFAACqAAAEAamXAABeAABOAapXAABeAAAUAABUAa_jAauTAAEYAa-DAaxXAABeAa3VAa0FAAGEAa2NAAAMAAAEAa9FAa8dAa7bAAC6AABUAACmAACiAACYAADsAAAGAADwAe2BAcrDAbGTAAA0AbqVAbJFAACyAbpNAbMJAAAMAbohAbZlAbQfAAA-AbSLAACwAbYbAbVdAAAgAbXXAABKAACmAAAcAbbLAACwAbdjAAAoAbnXAbibAbhfAABEAACSAbmfAbldAABCAABAAAAcAACoAABuAAAEAciFAcLfAb6lAbvjAAC2AbxXAABMAb3JAb0LAAAAAb2NAAAsAAAQAb5hAAA-AABuAcGXAcBJAb-LAAAAAcANAAAsAAAQAcDbAABEAcFdAABCAABAAcKNAcJLAAACAACoAAB2AcRJAcONAAAsAcQLAAAAAAAQAchhAcUjAAAoAcclAcbbAcYXAABKAcadAAAgAAE-AAAcAcgNAcfLAAACAACSAACsAABuAcqjAclhAAAoAcpJAcoLAAAAAACiAABuAAHQAd3fAdQFAcvVAACyAc7TAc6jAczlAADAAc5LAc2JAAAIAc4hAACKAABuAACYAACaAdHXAdGNAc_lAABMAdBJAAAsAdDbAABEAdFdAABCAABAAADCAdPlAdONAdNjAdMLAADKAACYAACaAADCAABaAdcTAdbjAdUlAADAAdaLAdXJAAAIAdZhAACKAABuAACYAACaAdsXAdrVAdqNAdhJAAAMAdphAdklAAA-AdmbAABEAdodAABCAABAAABuAAAEAAA2Ad2lAd1NAd0VAdxJAAAMAdzhAAA-AABuAAA2AAAEAABaAeXJAd8TAd7LAAAIAACYAeIXAeDVAeANAAAMAeCFAACyAAAEAeHFAeGNAAAsAADCAAA2AeWlAeVdAeQFAeNNAAAsAePVAACyAADCAeUVAeTNAAAMAAAEAAA2AABOAABSAe1hAe0jAebTAACKAetXAesbAelVAegFAACyAekLAejNAADeAAAEAACYAerFAeqLAepNAADgAADCAACYAAA2AAAcAezdAeylAexbAAAgAAAcAABSAABOAACaAABuAhgJAhfhAfsfAe7lAAA-AfXTAe-LAAAIAfWDAfLNAfCFAAB0AfEVAAAMAfKXAfHbAABEAfJdAABCAACOAACeAfVFAfOVAAA2AfUXAfRbAABEAfTdAABCAACOAAB2AAAEAACYAfdXAfabAABEAfcdAABCAACOAfrDAfkVAfjjAfiLAACWAACoAAEcAfqFAfpLAfojAACWAAEcAACoAACeAABaAgWLAfvTAAAIAgLDAgEFAfzVAACqAf1NAAACAf9XAf8bAf5lAABKAf7jAACWAACsAABUAgDlAgCdAgBbAAAgAABUAAAUAAAWAgKNAgHVAAAMAgJjAACWAAHQAAAEAgPXAgOjAACWAACaAgVlAgUdAgTbAAAgAABUAABOAABSAheDAg9NAgoTAgbjAACKAgnlAgeXAABKAgmbAghFAAB0AgjVAAAMAgldAAAgAACcAABUAACSAgqVAAAMAg8FAgzXAgybAgvlAABKAgxjAACgAACSAABUAg1jAACgAg7lAg6dAg5bAAAgAABUAACmAACSAACiAhdFAhMVAhBjAACuAhLlAhKbAhFXAABKAhHTAAA2AhJdAAAgAACmAABUAACSAhWXAhVbAhQlAABKAhUTAhTjAACKAACSAAAQAABUAhclAhbdAhabAAAgAABUAAAUAAAWAAAEAACYAAByAAAGA-RTAraVAk_DAhmHAAAiAjcBAhpFAAA2AhvJAhsPAAA4AhuNAAASAAAEAidPAhyNAAAYAiChAh1nAAF-Ah9fAh4lAAGAAh6LAAB-Ah8jAAAoAACAAh_jAAAoAiBLAAB-AACAAicnAiNXAiGlAABeAiIdAABcAiMbAiLfAABWAAFUAAAgAiTbAiQfAABWAiSdAAEmAAHWAiblAiafAiXjAADAAiZLAAB-AACWAAFQAABKAABiAjBnAi0fAihhAAF-AirXAikjAAEYAimdAABCAiolAABMAiqbAABWAAAgAitbAABWAivjAAEYAizLAiyNAAAQAAAEAACWAi2hAAF-AjAlAi5XAABeAi_NAi-bAi9dAAEmAAAOAAAcAAAEAAC0AjbhAjMfAjFlAAGAAjHbAABWAjLdAjKXAABCAAB4AABAAjabAjTlAjQXAAEIAjSdAAAgAAAOAjZNAjWLAAAQAjYjAAAoAACSAAAEAAAcAABuAkONAjfPAAAYAkNJAj8hAjtlAjkfAAGSAjmnAAGiAjoXAAC-AjsbAjrdAAAgAAHSAABUAjvnAAHmAjxLAAAQAj5fAj0bAAGyAj4XAj3dAABCAACOAAIAAj7jAAAeAACSAkGfAkDjAkAlAADAAkCnAAEYAAByAkFLAAAQAADsAkMnAkJjAAEYAkLLAAAQAADsAAByAAAGAkQFAAA2Ak-PAktnAksJAkVhAABuAkfXAkYlAABeAkadAABcAkebAkdfAAAcAADwAAAgAknfAkibAAAcAkkjAAEYAkmLAAB-AADgAkrbAkqdAABAAAHSAABUAAAsAk9hAk8JAk3fAkylAAC0Ak0LAAB-Ak2jAACEAACAAk5LAAB-Ak7jAACEAACAAAAsAAByAAAEAn_LAmEjAlDNAAAQAlrJAlGhAACWAlalAlJfAADAAlLnAAEYAlTBAlOFAADuAlQHAAEQAlSPAAB-AAAEAlZHAlWFAABQAlYPAAB-AAFiAAByAlcnAAEYAlkBAlfFAADuAlhHAAEQAljPAAB-AAAEAlqHAlnFAABQAlpPAAB-AAFiAAByAltPAAB-AlvnAAEYAmDhAl-BAl5lAl0fAADAAl2FAADiAl4HAAGCAAAEAl7FAADiAl9HAAGCAAAEAmCFAmBHAABQAAAGAAAsAABuAmGPAAB-AmwJAmlHAmKBAAEQAmkhAmNNAAAQAmPFAABQAmbfAmSlAAF4AmUbAAESAmadAmXXAABCAmZnAAEUAAHoAAGMAmjlAmeXAADGAmibAmhdAAAgAAEeAAEgAAEGAAAoAmphAmonAAEUAACaAmvBAmsFAADuAmuNAAAQAAAEAAAoAnenAnXBAnEhAm1FAAHAAm3HAAByAnBfAm-XAm7dAABCAm9NAAAQAAAEAnANAAAQAAAEAnDNAAAQAAAEAnWHAnHFAABQAnTXAnQfAnLdAABCAnNlAABMAnPNAAAQAACgAnSlAABeAAC0AnVNAAAQAACgAADEAndHAnaFAABQAncNAAAQAAAsAAAGAn-BAn9HAnufAnjFAABQAnthAnmlAADwAnobAABUAnsdAnrXAABCAAB4AABAAABuAn8hAnxFAABQAn7bAn4lAn1XAAF8An3dAAAgAAAOAn6NAAAQAAEGAAAcAABuAACaAADUApnjAoCnAAEYAo2PAoFNAAAYAo1FAokBAoJhAADiAoXfAoMlAADAAoWXAoPHAABQAoRJAAHKAoTbAAE0AoVdAABCAAAgAABKAoZHAABQAobJAAHKAojbAoilAofXAAEcAohdAAEyAAEuAAEsAAEqAomHAABQAowfAoplAADAAovXAouJAothAACEAAByAAAAAAIAAo0hAozJAACEAAAAAAByAAACApOBApNHAo6hAAGCApGfAo9lAADAApFXApAFAABQApEJApDNAAB8AAACAABuAABKApMJApJFAABQApLNAAB8AAACAABuAACYApmHApdfApSlAADAApcXApVFAABQApbJApaNApZhAAAeAAD0AAACAAAAAAHcAplhApkJAphNAAAeApjFAABQAAACAAAAAAD0AACYAqrBAqKHAprFAABQAqJNApuJAAB8AqIhAp9fApylAADwAp0bAABUAp8dAp3XAABCAp5PAAAYAp7nAAByAAB4AAEiAp_PAAAYAqHbAqGlAqDXAAF8AqFdAAAgAAAOAACSAAAcAACWAAACAqqPAqTJAqSnAqPFAAHKAqRNAAAYAAACAACaAqdfAqWNAAAYAqcFAqbhAqanAAHAAACaAACWAAACAqpnAqolAqhXAABeAqlFAqkhAAGgAACWAqnNAAAYAAACAAGOAACaAACYArZJArYhAq3PAqwNAAAYAqynAABuAq2HAq1FAABQAAACAACaArXHArIfArFNAq8lAAGSAq-bAAGyArEdArBXAABCArDnAAHmAAHcAAGMArHFAABQAAACArWlArTNArMnAAGiArOXAAC-ArSbArRdAAAgAAHgAADyArVFAABQAAACAACSAACYAAAoAAAAA18XAuXnArelAABeAs4DArhHAAAiAsFBAruPArlJAAA4ArndAABcArphAAF-ArrLAAB-ArtjAAEYAACWArwhAAF-Ar6fArzdAABCAr3JAr2bAABWAAAgAr5bAABWAAAgAsEJAsDFAr-dAABcAsALAAAAAsCjAAEYAACSAAHYAAC0AsdPAsUfAsJdAABCAsPJAsMhAABuAsObAAAcAAAgAsTNAsSFAABkAACyAAAMAscFAsXNAABkAsbJAsahAABuAADwAAAMAACyAsvfAsuJAshdAABCAsnhAsmFAslNAAIGAACUAACyAstFAssNAsrbAAICAAAgAACUAACyAAAGAs3FAs2JAs1hAs0NAAIGAACUAADwAAAGAACyAs6jAAEYAtyLAtXhAs-JAAEUAtAPAAB-AtSfAtJBAtEHAAByAtIFAtHNAAG-AAAMAAEoAtRFAtMdAABCAtQHAtPNAAEkAAAMAAAGAACyAtWBAtVHAAByAAGOAABGAtpfAtadAABCAtoBAtfJAtebAAESAAAgAtnFAtmNAtjHAAEkAtlPAAB-AADEAAAMAACuAAAoAtrPAAB-AtxHAtwBAtvJAAEQAAC0AAAoAAGOAuOhAuDJAt2PAABuAuCfAuBHAt6BAAByAt8dAABCAuAFAt_NAABiAACwAACyAACYAACSAuNBAuKfAuHdAABCAuJbAAHGAAEiAuMHAAByAAGOAAAAAuWJAuVBAuUFAuTNAAAsAADeAACuAAAoAACWAxdHAuaDAAAiAwEBAvPJAueLAAEQAu0hAuhlAAF8AujPAAAGAuxfAusFAunNAAAsAupbAABUAurdAABCAAF2AuubAABUAuwdAABCAAHuAuzjAAGCAACSAvCfAu_NAu4FAAAsAu6lAABMAu8bAABUAu-dAABCAAAgAvBPAAAGAABgAvEPAAAGAvONAvHFAAAsAvNbAvMjAvLlAAEcAAHqAACuAAHGAABgAvxhAvSlAAF8AviLAvVPAAB-AvhNAvYFAAEkAvefAvbbAABUAvddAABCAABAAvgjAAGCAAHCAAAMAvwFAvvNAvmPAAAEAvsfAvpbAABUAvrdAABCAABAAvujAAGCAACSAAAMAACqAwDPAv0LAAB-AwCjAv9fAv4lAABMAv8FAv7NAAAEAAAMAACqAwBFAwANAAAEAAAMAACqAACWAABuAwsLAwHPAAB-AwdJAwYhAwLlAADGAwXFAwONAAEkAwUfAwRbAAESAwTdAABCAAF2AwWjAACWAAF0AACyAwcNAwbFAAEkAACyAABgAwrNAwqjAwlfAwilAABMAwkFAAEkAACyAwpbAwoFAAEkAACyAAAcAADUAAAMAxcJAxFPAw2hAwxlAAIQAw1FAw0NAAAEAACwAACyAxEjAw_fAw6lAABMAw-FAw9NAAAEAACwAACyAxDFAxCNAAAEAACwAACyAAAoAxbNAxSfAxRFAxKlAABMAxQhAxNbAAFQAxPdAABCAAD6AAD0AACyAxahAxZFAxWlAAHiAxYjAAHkAACSAACyAAD0AACwAAAAAzlPAygfAxhlAABMAxjLAAB-AyNBAxyDAxnJAAA4AxxNAxqFAABkAxwhAxtbAABWAxvdAABCAAH6AAAyAAAMAyGFAx_NAx2JAAAsAx-jAx5bAAEgAx7dAABCAx9hAAHyAAAgAACaAyFhAyEJAyDjAACEAACaAAAMAAHIAyMhAyLJAyKjAACEAACaAACqAAAyAyfFAyYDAyRNAABkAyXJAyWhAyVjAACEAACGAAByAAAMAyejAydJAychAACEAAByAAAAAACaAACyAzOhAyvJAykjAACEAyuDAynBAAA4AytFAyqLAAB-AysNAABkAACGAACyAACaAyxLAAB-AzFBAy-DAy1jAAAoAy5FAy4NAABkAAAMAy9bAy8lAAEIAAHeAAFGAzEjAzDFAzCNAAHyAAAMAACqAACaAzNjAzMFAzLDAzKNAABkAAAMAAAAAACyAAF6AzkFAzjBAzWDAzTJAAA4AzVNAABkAAAMAzijAzZLAAB-AzhNAzcJAAAsAzgbAzflAAEcAAEsAAEqAAHIAACaAAByAAAyA1zhA1GBA0bDAzqlAAEIA0EJAztLAAAAAz5FAzwNAAAsAz2fAzzbAABWAz1dAABCAAF2Az4jAAAoAACSA0BfA0ANAz9bAABWAz_dAABCAAH6AAAEA0DjAAAoAACSA0QbA0PFA0ONA0JLAAACA0LfAABWA0NjAAAoAACSAAAMAAEoA0aFA0ZNA0ULAAACA0YfA0XdAABCAABAAAAcAAAMAAEoA0vfA0uLA0jJA0glAABMA0ijAACWAACaA0ldAABCA0tFA0sjA0plAABMA0rNAADgAAAMAACaAAEoAACYA09FA08jA01JA00LAACWAACYA07bA06LA05NAADgAAAMAACYAAAcAACaA1FbA1EjA1DJA1CLAACWAACYAAEoAACaAAHUA1yJA1bfA1KlAABMA1aNA1VDA1UFA1PLAAACA1RbAAICA1TdAABCAACOAACyA1ZLA1YjAACWAACaAACYAACUA1xbA1mjA1fLAACWA1lNA1kDA1jFAACgAACyAACYAACUA1wNA1vDA1uFA1rlAAFSA1tLAAACAACSAACyAACaAACUAABUAAAGA17BA16JA15FA14NAAAsAABgAAAyAABuAAByA7OhA5HBA3QJA2JPA2CDAAA4A2EHAAAGA2GjAACEA2InAABuAACaA2rHA2MLAAEQA2ODAAAiA2YfA2RnAAByA2TlAADwA2XFA2WNAAAsAAB2AAD8A2kNA2bFAAAsA2djAAGCA2jlA2ibA2hdAAAgAAD4AAHwAACSA2qlA2pbA2odAAAgAAAUAAFwAAAWA3JDA2unAAF-A2-NA2xFAAAsA21fA20lAAGAAACeA29bA24jAAAoA28lA27dAAAgAACcAACeAAHUA3CfA3BlAAGAAAB2A3IlA3HbA3GdAAAgAAAUAAFwAAAWA3PLA3MnAAEUA3OjAACWAACaAACYA3-HA3TDAAAiA39NA3oFA3XPAAAEA3ZnAAByA3hbA3glA3dfAABUA3fdAAAgAAAOAAB4A3ndA3mfA3llAADwAAB4AAAcAABAA3qjAAGCA38lA31bA3ufAABUA3wdAAAgA30LA3zPAAB-AAAOAACqA33fAADwA37PA36LAAB-AACqAAAcAAGWAAAMA4cPA4RDA4CnAAF-A4GFA4FNAABkAAAMA4KfA4JlAAGAAACeA4QbA4PdA4OlAAAgAACeAACcAAHUA4ZFA4YNA4VjAAHyA4XnAAFiAACaAAAMA4bLAAB-AACqA4wfA4nnA4gDAAF-A4mFA4lLA4kNAAG-AAAMAACYAAEoA4vlA4qDAAGAA4uFA4tjAADAAACaAAEoAAB4A5GFA5FNA4-DA41nAAF-A49bA44jAAAoA48lA47dAAAgAAAOAAB4AAAcA5ELA5BnAAG-A5DjAADgAACaAACYAAAMAAEoA6zJA5kPA5LLAAB-A5jFA5aNA5PHAAAEA5RnAABuA5VfA5UlAAC0AAIAA5XDAABkA5ZjAACEAACaA5cjAACEA5enAABuA5iHA5hDAAAiAACwAACGAACyA6UNA6TFA56HA5pDAAAiA5rLAAEkA5xfA5unAABiA5wlAAFUAAHcA5znAABiA55bA54lA53dAAAgAAHgAAHcAADyA6MDA6BfA5-nAAIGA6AlAAIEAAIAA6DnAAIGA6LbA6GjAACgA6KlA6JdAAAgAAHSAAIAAABUA6SLA6PnAAEUA6RjAACWAACaAACYAACyA6mfA6bLA6YnAAEUA6alAAF4AAB2A6hnA6gDA6fHAAAiAACUAACwA6lHA6kDAAAiAACwAACUA6yHA6pDAAAiA6xLA6wlA6vbA6udAAAgAAAUAAFwAAAWAACwAACUA7DPA66HA63DAAAiA65LAAB-AAAAA7CFA69LAAB-A7BNA7ADAABkAAAAAAAMAACyA7NHA7GDAAAiA7MNA7LLA7KFAAEkAACyAAAAAAAMAAAGA-QlA8xHA7SDAAAiA70LA7jjA7WPAAB-A7YnAAEYA7iJA7bfAADAA7hNA7eBAAEQA7gFAAEkAACyAABgAABuA7zBA7mJAAEQA7oPAAB-A7yNA7tbA7sFAAEkAACuA7xdA7wFAAEkAACuAACIAAAMAAAoA8mBA8bJA8IbA75PAAAGA8DNA78FAAAsA8CjA7_dAAHsA8BfAABUAAD4AACuA8HjA8GnAAEYAABgAADeA8UNA8LFAAAsA8NPAAAGA8TdA8SfA8RjAADAAACuAAHwAACIA8WPAAAGA8afA8ZjAADAAADeAAFwA8ljA8enAAEYA8kPA8jFA8iNAAAEAAAMAACqAABuAACWA8wNA8vjA8qnAAEYA8uPA8tFAAAEAACyAAD0AAAoAACwA9hPA9InA81jAAEYA83LAAB-A9HJA9ABA87DAAA4A8_FA8-NAAAsAADeAACuA9GFA9FDA9ENAABkAADeAAAoAACyAACWA9gFA9fBA9QDA9NJAAA4A9PNAABkAAAMA9SLAAB-A9eNA9VJAAAsA9djA9YfAADAA9cbA9bdAAEwAAEuAAEqAACWAAHIAAByAAAyA-HnA9kjAAEYA98BA9zJA9uDA9pLAAAAA9tFA9sNAAAsAADeAAH4A9yFA9xNAAAsAAEWAACuA97DA96FA95NA94LAAACAACWAAAMAAEoAADEA-GNA-FJA-EFA-DDA-CLAAACAADsAAAoAACyAAAGAACUA-PBA-OJA-NNA-MFAAAsAAAyAABgAABuAAByAABKBPfVBGoXBAllA-WfAABMA-YnAABeA_OHA-xhA-mJA-dBAAF8A-lDA-gFAABQA-iNAAC-A-kLAAFyAADIAAA0A-oBAAF8A-wDA-vLA-sFAABQA-uNAADWAAAsAAAIAAA0A_DJA--BA-9jA-2NAAB8A-4LAAGuA-6FAABQA-8DAAGaAAACAACKA_CDA_BjAAGaAACKAAA0A_NPA_MLA_HDAACYA_JNAAAYA_LFAABQAAB0AAAIAABuBAOhA_tJA_iBA_bDA_UFAADOA_WNAAC-A_YLAAAAA_aPAAIQAAAEA_dFAADOA_fNAAC-A_hPAAIQAAAEA_sDA_lPAAIQA_rLA_oFAAIKA_qNAAC-AAAEAAGGAAA0BADBA_6DA_xFAADOA_1NA_0LAAGeAAAIA_5bA_4jAAAoAAHaAAFQBACbA_9FAADOBABNBAAPAAAYAAAKAAB0AAGmBANPBAMDBALLBAIFAAFEBAKNAAAYAAAsAAAIAAA0AAAGBAkDBAjBBAaJBAZjBAUFAAGWBAWNAAGYBAYLAAAAAAHMAACKBAiLBAhPBAeFAAFEBAgNAAAYAABiAABuAAAIAAByAAHOBDHfBAodAABCBBqbBBHJBA0BBAtFAAE0BAvHAABUBAxNAAGyBAzPAAAcAAAEBA2NAAGyBBGDBA_LBA6HAAEqBA8FAAIOBA-PAAAcAAAEBBFFBBCHAABQBBEPAAAcAAGGAADIAAA0BBZBBBKFAAE0BBMHAABUBBUDBBTLBBQNAAG8BBSPAADyAAAEAAAIBBYNBBXPAAAYAAAKAAB0BBpDBBoLBBhHBBeFAABQBBgNAADWAAAsBBnPBBkFAAFEBBmNAAAYAAAsAAAGAAAIAAA0BDGjBDFhBCeBBCNJBB8HBBxNAAB8BBzPAAAGBB1nAAByBB3DAAAoBB5FAABQBB7LAACWAAACBCEFBB_DAAAoBCBPAAHKBCDLAACWAACYBCGDAAAoBCILAACWBCMNBCLPAAAYAACYAAACBCdLBCUFBCRPAAH2BCTnAAHAAABABCWDAAAoBCcNBCZHAAG6BCbPAAAYAAAKAAB0AAAIBCyJBCxDBCoHBCjNAAIWBClFAABQBCnLAACWAADIBCwnBCrNAAHmBCtFAAGEBCvLAACWAADIAACOAAA0BDEDBC7HBC2FAABQBC6NBC5LAADWAAAIAAAsBDDPBDCLBC_FAAFEBDBNAAAYAAAsAAAIAAAGAAA0AAAgAAAmBEzHBDiPBDLFAABQBDbJBDOBAAAGBDaDBDVhBDSNAAAYBDULAACYAADIBDXLAACYBDZNAAAYAADIAAA0BDhLBDeDAACYBDgNAAAYAAB0AAAIBEaJBEBBBD4hBDnnAAByBDpNAAB8BDxLBDsDAAAABDuFAABQBDwjAACWAAEGBDzFAABQBD3DBD2jAAAoAACSAAACBEALBD7NAAB8BD9DAAAABD_FAABQAAG2AAGKBERhBEQDBEJNBEGjAAIWBEILAADWAACSBELFAABQBEPjBEOLAACWAADIAAIUAAA0BEZLBEUFAABQBEYNBEXDAADWAAA0AAEaAAGKBEyjBExhBEoBBEfnAAByBEnLBEiNAAG6BEkDAAAoBEmFAABQAAB0AAAIBEwDBErFAABQBEvNBEuLAADWAAAIAAAsAAA0AAC0AAG4BGHDBFoBBFbPBFOJBE5FAAHKBFBnBE8hAABuBE-dAABcBFAjAADUAACKBFJhBFEjAAAoBFGLAAAABFINAAAYAACABFLLAAAABFNNAAAYAAHMBFaLBFRFAAFEBFTNAAAYBFZhBFWnAAD0BFYjAAAoAAHaAAFUAAAIBFjJBFeLAAAABFihBFhjAAAoAACSAAGKBFnhBFmjAAAoAAG4AAC0BF-PBF9hBF2JBF1jBFunAABuBFwFAAISBFyLAACWBF0NAAAYAADIAAIIBF8LBF5FAAFEBF7NAAAYAAAsAAAIAADwBGGhBGFJBGELBGDjAACWAAIIAAGGAAAGAADwBGnhBGmBBGfPBGWJBGNnAABuBGVjBGQFAAHKBGSLAACWBGUNAAAYAAACAACaBGYNAAAYBGeFBGdjBGcLAAH2AAAIAAGOAAB0BGlJBGkjBGjLAACWAACYAAGOAAAKAAA0AAG0BL8DBJZLBH-jBHLBBGuhAAAoBGwJAAAABHCPBGzFAAFEBG1HAACYBG3NAAAYBG7fBG6lAACSAABKBHBbBHAdBG_lAAGMAABKAAHWAAFQBHKnBHFFAAGEBHHHAACaBHJNAACCAAAEAABuBHZHBHONAADWBHQFAABQBHSPAACYBHYJBHVhAACWBHXnAACaAAFiAAAsBHznBHcNAACCBHeFAAGEBHyJBHpfBHibAAFGBHkhAACWBHolBHnPAACSAAAEAABKBHxPBHshAABuBHwbBHvdAABAAAHSAABUAAAEAAAsBH9hBH2JAACWBH8PBH5FAAFEBH7NAAAYAAAsAAAGAAByBJYhBIjBBIMPBIDFAAFEBIFJAAAABIHHAACYBIJNAAAYBILnAAD0AAHaBIOJAAAABIilBIXfBISFAAGQBIUHAADwBIWNAAGcAAAEBIhdBIeFBIbnAAGgBIdbAAAgAAAcBIgbAAAgAAAcAAAOAAEcBI7HBImNAADWBIoPAACYBIqFAABQBI6lBIzbBIyJBIvfAAEqBIxdAAAgAAEeAAAsBI5dBI4JBI3fAAEsAAEgAAAsAACIAAEcBJXlBJQJBJFfBJANAAGSBJCPAAC0BJEFAAIMAAAEBJPdBJMNBJJnAAGiBJLbAAAgAABUBJObAAAgAABUAAHSBJWPBJTFAAFEBJVNAAAYAAAsAAAGAAEcAACKBL7JBKqhBJ9PBJoBBJfFAAHKBJhjAAAoBJjnAABuBJlHAAAGBJnNAAAYAACABJqNAAAYBJujBJtFAAISAADIBJwnAABuBJ8lBJ7dBJ6FBJ1bAAAgBJ3HAABQBJ5fAAC0AABUAADIAAE-AAEcBKXBBKGnBKBFAAHABKDHAAByBKFNAAHmAAAEBKIjAAAoBKWlBKRfBKMFAAGQBKOHAADwBKQNAAGSAAAEBKVdBKUbAAAgAAGIAACmAACoBKpHBKmNBKbjAAIWBKllBKefAAGSBKgnAAGiBKkdBKjbAAAgAAGIAACmAAEcBKoFAABQAADIAAGGBLQPBK3BBK2jBKvFAAHKBKxnAADUBKzHAAAGBK1NAAAYAAHMAACKBK_HBK-jBK7FAABQBK9NAAAYAADIAACKBLPnBLOjBLJfBLEbAAAcBLGFAAGEBLINAAAYAADIBLNdBLMbAABAAABUAAHSAACKAAByBL6lBLhHBLgjBLVfAAGOBLfbBLedBLZBAAGMBLbFAABQBLdNAAH8AADIAACmAAGIAACKBL5BBLsFBLrjBLmfAAFeBLqbBLpdAAGMAACmAAGIAACKBL4NBLxfBLwjAAGUAACKBL3dBL2bBL1jAAGMAACKAAGIAACmAAAEAAGGAABKAAAIBNaHBNZBBMqhBMBFAABQBMTJBMENAAB8BMGPAAAGBMMfBMJnAAByBMLlAADwAABsBMSdBMRlBMQbAAAgAAGkAABqAABmBMpNBMoLBMXjAAG6BMnlBMgbBMbfAABUBMddAAAgBMfPAAAYAAAOBMiPAAAYBMmdBMlfAADwAAAcAACIAAEcAAAIAAB0BNKJBMtPAAAGBNJlBMwFAABQBMyNAAB8BNAdBM5bBM4LBM3jAAEiAACKAAACBM_fBM-LBM9jAACMAACKAAACAAGkBNIfBNHnBNGLBNFjAACMAACKAAACAABoAABmAABKBNYlBNNFAABQBNXNBNQPAAAYBNWnBNVLBNUjAACCAACKAAAIAABuAAB0AABKAAA0BPeBBOvfBOcnBNrhBNgFAAHABNmJBNjNAAHmBNlPAABuAAAEBNqNBNpPAAAYAAAKAAB0BONJBN0bBNvPAAAcBNxFAAE0BNzNAAGyAAAEBOMlBN9NBN8jBN5LAACCBN7PAAAYAACYAACKBOFFBOAPAAHKBOELBODjAAGoAACKAACYBOLLBOKPBOJjAACSAACKAAAEAAACAABKBObPBOajBORNAAAYBOZFBOUbAAE0BOYlBOXLAACSAAAIAABKAAB0AACKAAAKBOuhBOtlBOmJBOhFAAGQBOjNAAGSBOlPAAC0AAAEBOoFAAGQBOsNBOrPAAAYAAAKAAB0AABaAAHOBPdlBPcdBPNJBO-hBO7nBO2FAAGgBO4NAAGiBO6PAABuAAAEBO9bAAAgAAGmBPMnBPDPBPCbAABAAAGmBPLbBPGFAAH0BPKLBPJjAAEiAACKAACYAAGmAAHOBPbPBPShBPRbAAAgAAGmBPanBPVNAAAYBPZFBPYbAAH0AAGmAAB0AAHOAAAKAABOAABSAAA0BXxDBUELBRhjBQKHBP9JBPmBAAAABPohAACWBP0lBPrfAAGOBPtnAACaBPvPAACYBPzNBPyFAAACAACyAABgBP8FBP3nAACaBP5NAAACBP7PAACYAABgAACyBP_PAACYBQBnAACaBQJNBQIhBQFBAAAoBQHFAAACAACyAABuAAAMBRABBQNJAAAABQPhAAAoBQpPBQafBQTlAACSBQZXBQWdAABCBQYbAADyAAAgAABKBQeFBQdNAAACAAAMBQonBQnlBQmbBQjdAAD6BQlXAABeAACcAAHUAAHYAAAyBQ_nBQ6XBQ1fBQudAABCBQwlAABMBQ0FBQzNAAACAAAMAAEoBQ5FBQ4NAAACAAAMAAEoBQ-FBQ9NAAACAAAMAAEoAABuBRgFBRDNAAACBRfPBReJBRHhAACWBRTfBRKlAACSBRSnBRNbAAAcBRRXBRQdAABCAAAgAABKAAByBRdnBRclBRXXAABeBRbbBRadAABAAAHSAABUAADwAAByAAAMAACUAACyBUDhBS-lBSLHBR2BBRnfAADwBRpJAAAABRrnAAByBR1NBRuPAACYBRwXAAF8BR0dBRzbAAAgAAAcAAAOAAAMBSGJBR5fAAEsBR7XAAFyBR9PAACYBSBNBSAFAAACAACyBSFdBSEbAAAgAAFwAAAUBSKNBSJFAAACAACyAAAMBSxPBSYfBSPBAAD2BSRJAAC0BSXFBSUXAABMBSWNAAACAAAMAACyBSinBSbBAAD0BSdXAABeBShdBSgbAAAgAABUAAHSBSwFBStJBSmBAAAABSoXAAIQBSsdBSrbAAAgAABUAAE-BSvNAAACAAAMAAHQBS5FBS0NAAACBS4JBS3BAAAAAACUAAAMBS9JBS8BAAAAAACyAAEoBTaPBTBHAACYBTLBBTEnAAD0BTKFBTHJAAAABTJNAAACAAAMAAHQBTZFBTYXBTXfBTQdAABCBTWbBTTJAAAcBTVNAAACAAAMAAAmAAIIAAEcAACyBT4fBT3XBTedAABCBT2bBTpHBTiBAABUBToFBTlJAAEqBTnNAAACAAAMAACyBTxFBTsNAAACBTwBBTvJAAAAAAAMAACUBT1JBT0BAAAAAACyAAEoAAAmAAEcBUCNBT7FAAACBUBHBUAJBT_BAAAAAACyAAG4AACkAACsAACKBXwJBV3PBU-hBUTBBUKHAAAGBUMnAABuBUOjAAAoBUSFBURNAAAsAAAQAAHQBUVnAABuBUjHBUelBUZfAAC0BUdFBUcNAAAEAAAQAACyBUiNBUhFAAAEAACyAAAQBU9FBUwlBUnfAAC0BUvbBUuNBUrdAAAgBUtXAAIQAAHSAAAQAABUBU8XBU7NBU4fBU1bAAAcBU3dAABCAACOBU6jAACgAAIIAAAQAAIAAACyBV2jBVJBBVCnAADUBVEHAAAGBVIFBVHNAAAsAAAQAAAyBVXHBVSXBVNlAAGaBVRFBVQNAAAEAAAQAACyBVWFBVVNAAAEAAAQAACyBV1nBVqfBVhXBVcdAABCBVelAABMBVgbAAAcAAAgBVpFBVkbAAAcBVolBVnNAAEGAAAQAABKAACyBV0FBVzlBVuXAABeBVybBVxdAABAAAHSAABUAADwAACyAAByAACKBXvNBW-FBWVhBWSHBWFlBV-fAAFUBWAXAAHiBWEdBWDbAAAgAAGIAACmBWHjAACgBWRfBWKnAABiBWQXBWNbAAFQBWPdAABCAAAmAACoAACSBWUBAAAsAAGGBWxlBWkXBWZfAABMBWbnAABeBWdBAAAsBWjHBWibBWhjAAGaAACKAAGIAAByBWmBAAAsBWwHBWvjBWqfAAGOBWubBWtdAAH-AACmAAGIAACKAAGGBW9XBW8fBW1BAAAsBW7HBW4dAABCBW6bAAFQAAAgAAGGAAGKAABKBXuHBXtBBXYlBXJXBXEfAABMBXGhAAF8BXIjAAGaAACKBXPfBXMhAADwBXOjAAGOAACKBXXdBXWbBXThAAAgBXVjAAGMAACKAAGIAACmBXkhBXbjAAAoBXjXBXifBXfbAABUBXhdAABCAAAmAACSAAEcBXsXBXrfBXodAABCBXqbAABUAAAgAAGKAABKAACyAACiAAAQAAAIBcXBBaIHBY_JBYehBX3PAAAGBYLfBX6lAADwBX8nAAByBYGXBYFFBYANAAAsBYCbAABUBYEdAABCAAF2AAA2BYKFBYJNAAAsAAB2AAA2BYPNBYOFAAAsAAA2BYXXBYWLBYTlAAF8BYVjAACWAACsAAAQBYdlBYcdBYbbAAAgAAFwAAAUAAAWBY-FBYhNAAAsBYjPAAAGBY1XBYufBYtnBYodAABCBYqlAABMBYsbAABUAAAgAABgBY0LBYznBYyjAAF6AACKAABgAAAQBY9lBY8nBY7LBY6jAAF6AACKAAAQAABgAABKAAA2BaHNBZkhBZjFBZEPAAAEBZQfBZHlAADwBZJnAAByBZPXBZMbAABUBZOdAABCAABAAAB4BZiLBZTnAAByBZbXBZabBZXlAAF8BZZjAADgAAG4AAAcBZhdBZglBZfbAAAgAAAcAAB4AAAOAAAIAAA2BaGFBZnPAAAEBZ5fBZyXBZxnBZsdAABCBZulAABMBZwbAABUAAAgAABuBZ4nBZ3jBZ2LAACAAAAIAACKAABuBaFlBaEnBaDLBZ-XAABeBaCbBaBdAACOAAAOAAAcAAAIAABuAAC0AAA2AAAMBcWFBbdNBa2XBalfBaiPBaZhBaQlAABMBaSnAAFiBaUJAAAsBaYjBaXLAADgAAAIAACaBahnBacdAABCBaelAABMBagbAAEgAAAgAAHOBakJAAAsAAAKBanJAAAsBa1PBawhBarnAAFiBavjBauLAADgAAAIAACaBa0nBazlAABeAAG0AAHOAAAKBbSlBa5JAAAsBbRPBbChBa9fAAEaBbBdBbAbAAAgAAGmAABOBbQnBbPLBbKbBbHfAAEgBbJdAAE2AABOBbOfBbNjAACSAACKAAGmAAAIAAHOAAAKBbchBbbfBbanBbXPAAFiBbZJAAAsAAAKAABaAABSAABKBcVPBcUJBb3hBbqXBbjlAAIQBblnAABuBbpjBboLAACWAAAQAACaBbwfBbtnAABuBbvlAAC0AABaBb2dBb1lBb0bAAAgAAGmAABSAABOBcTnBcEXBcBfBb8dAABCBb-lAABMBcAbAAAcAAAgBcDlAABeAAG0BcSlBcRLBcMbBcJfAAAcBcLdAABAAABOBcQfBcPjAACSAACKAAGmAAAQAABKAAHOAAAMAADCAAA2AAA0CXQRB6hTBpUVBhDDBceBAAA0BeuHBchFAAA2BdbNBckPAADCBcmJAAAMBdEhBcpnAAHOBc5XBcslAABKBcuLAAAQBc0bBcxfAAGmBczjAACKAACSBc4fBc3dAABOAABAAAAcBc9fBc8lAAG0AABeBdDdBdClBdBbAAAgAAAcAABMAABCBdSXBdNfBdIdAABOBdKlAABSBdMbAAGmAAAgBdRnBdQlAABaAAC0AABuBdalBdZnBdWjAACaBdYLAAAQAACWAABuAAIQBeDXBdolBdfhAABKBdhfAABSBdjnAABaBdnPBdmJAAAKAAAsAAFiBeCJBdrPAAAKBd7hBdunAAHOBdwLAAAIBd2bBdzfAAGmBd1jAACKAACSBd6fBd5dAABOAAE2AAEgBeBfBd-dAABOBeAbAAGmAAAgAAEaAAAsBeVfBeUJBeHPAAAKBeNhBeKnAAHOBeMlAAG0AABeBeTnBeQjAACaBeSLAAAIAADgAAFiAAAsBeZPBeYJAAAKAAAsBejhBecnAAHOBeidBehlBegbAAAgAAEgAABMAABCBetlBesnBerJBeojAACaBeqLAAAIAADgAAAsAAFiAABMBf4JBexNAAAMBfVhBe0FAAA2BfUPBfDfBe4lAAC0Be6nAABuBe8LAAAIBfCXBe_bAAAcBfBdAAAOAACOAABeBfLXBfGnAABuBfIjAACKBfKLAAAIAACABfNnAABuBfTdBfSlBfRbAAAgAABUAABMAABCAAAEBfXFAAA2Bf3PBfsfBfbLAAAIBfrnBfkXBffdAAAOBfhlAAB4BfjbAAAcAAAgBfmbAAAcBfqlBfpjAAG4AADgAAF8AAByBf2lBf1nBfwXAAB4Bf0bBfzdAABAAABCAABUAAByAADwAAAEBgahBf7FAAA2BgZNBgYPBgHXBgAlAABKBgCnAABgBgELAAAQBgGjAACKAAF6BgPfBgKLAAAQBgMnAABgBgOjAACKAAF6BgRnAABgBgXdBgWlBgVbAAAgAABUAABMAABCAAAGAAAsBhCPBgvfBgsNBglXBgglAAAWBgidAAAUBgkbAAFwAAAgBgnLAAAQBgrlBgqjAACsAACWAAF8BguFAAA2AAAsBhBlBhAnBg3XBg0FAAA2Bg2NAAB2AAAsBg5FAAA2Bg_NBg-bBg9dAAF2AABCAABUAAAsAAByAADwAAAGBkxLBhGJAAAIBjAPBhJNAAAQBh7FBhMHAACiBhOBAACyBhklBhZhBhSXAABKBhUfAAGKBhYdBhXbAAAgAABUAABCBhjjBhcXAAEcBhefAACSBhibBhhdAAAmAABCAABUAAAoBh0XBhvfBhodAACmBhqbAAGIBhuhBhtjAACKAAGMAAAgBhzhBhyjAACKAAGOAADwBh6fBh5hBh4jAACKAAGaAAF8AABMBilhBiKlBh_XAABKBiBfAAGKBiJBBiEHAAGGBiIdBiHbAAAgAAFQAABCAAAsBiYXBiXBBiOHAAGGBiQjAACKBiWfBiTbAAGIBiVdAACmAAH-AAGOAAAsBikfBijnBiiBBidHAAByBifbAAGIBihjAACKAAGaAAAsAABeAABMBipHBioBAAGGAAAsBi3lBi2jBitfAACSBi1nBiwXAACoBi0bBizdAAAmAABCAAFQAABiAACgBi_fBi-XBi7dAACmBi9bAAGIAAAgAAHiAAFUBj6hBjDjAACKBjxBBjkHBjHnAAByBjTfBjKFAACyBjMlAADwBjSXBjPbAABUBjRdAAHSAABAAABeBjdXBjWFAACyBjcbBjZlAABKBjbNAAAQAAEGAAAcBjjdBjilBjhbAAAgAAAcAABMAABCBjqXBjnFAACyBjpNAAAQAAAEBjwlBjtFAACyBjvNAAAQAAAEAAGaBj5nBj4HBj1FAAAyBj3NAAAQAAAsAAAGAADUBkmBBklnBkYHBj_FAACyBkNlBkCXAAIABkENAAAQBkIfBkHjAAIIAACgBkMbBkLdAACOAABCAAAcBkXfBkQbAABUBkSNAAAQBkWdBkVXAAHSAAIQAAAgAAC0BkelBkbNAAAQBkdFAACyAAAEBkkfBkhFAACyBkjNAAAQAAAEAAC0AABuBkwHBkvnBkujBkrFAAHQBktNAAAQAAAsAAAoAABuAAAGBnVjBk0hAACKBl6lBlfPBlCfBk5NAACsBlBFBk8HAACkBk-JAAG4BlABAACyAAAAAAACBlEXAAEcBledBlHbAAAmBlVHBlOFBlLJAAEoBlNBAACyAAAABlUNBlRBAACUBlTJAAAMAAAAAAACBldBBlYFAACyBlcJBlbNAAAMAAACAAEqAABUAABCBl5HBlwBBljFAACyBllXAAEcBlnfAAIIBlvdBlqbAAAmBluJBltNAAAMAAACAAAcAABCBl4nBlzFAAHQBl3JBl2NAAAMAAACAAAAAAD0AACYBmuHBmJPBmCFBl_JAAEoBmBBAACyAAAABmINBmFJAAAMBmHBAACUAAAAAAACBmjfBmanBmNFAAHQBmRJBmQNAAAMAAACBmZBBmYXBmVdAAE-BmXbAABUAAAgAAIQAAAABmiBBmhXBmedAAHSBmgbAABUAAAgAABeAAD0BmtBBmsJBmnFAACyBmrXBmqNAAAMAAACAABMAAC0AAD2BnEBBm1JBmyNAAAMBm0FAACyAAACBnDfBnCXBnBPBm-NBm7dAAAUBm9bAAFwAAAgBnAFAACyAAACAACYAAFyAAEsBnUfBnTJBnSnBnJNAAAMBnRPBnQXBnNdAAAOBnPbAAAcAAAgAAF8AACYAAByAAAAAADwBotHBn4BBnZFAACyBn3NBncPAACUBneJAAAMBn2hBnrfBninAAByBnklAADwBnqXBnnbAABUBnpdAAHSAABAAABeBn1lBnunAAByBn0bBnxXAABKBnzdAAAgAABCAAAcAACSAACWAAACBosJBorhBoSPBn9nAABuBoDXBoAFAAEoBoCNAAAMAAACBoJfBoGFAAEoBoINAAAMAAACBoRdBoQlBoNFAAEoBoPNAAAMAAACAABMAABCBoifBofFBoWnAAAyBoYlAAHYBoabAAHUBoedBodXAACcAABeAAD6BohNAAAMAAACBoqlBolXAABKBopdBoobAAAgAADyAABCAACSAAAoAAAABo7JBo6PBo5nBoyNAAAMBo0hAABuBo4BBo3FAACyAAACAAAoAACaAACYBpTBBpShBpHlBpAFAACyBpGnBpFNBpEPAABgAACYAAACAACaBpRfBpQnBpPPBpMNAABgBpOFAACyAAACAACYAACaAAGOAACWAAAAByMXBs5DBrcHBpZBAAA0BqJfBpclAABSBpedAABOBpuJBphPAAAKBprhBpknAAHOBpqNBpnFAAB0BppbAAGmAAH0AAAYBptbAAGmAAAgBp-hBpxnAAHOBp7PBp0bAAGmBp6FBp3LAACYBp5jAACKAAEiAAH0Bp9bAAGmAABABqCnBqBbAAGmAAAgBqIFBqHNBqGPAAAEAABuAAGiAAGgBqdnBqMhAAHOBqOlAABaBqWJBqVFBqSNAAB0BqUPAAAKAAAYAAGQBqcFBqbNBqaPAAAEAAC0AAGSAAGQBrPhBquJBqhPAAAKBqjjAACKBqtNBqmFAAB0BqsbBqplAABKBqrLAAAIAACSAAE0AAAYBrIbBqxlAABKBrBNBq6FBq1LAAACBq3PAAAEBq5jAACKAACSBrAPBq9LAACYBq_jAACKAAGoAAHKBrDjAACKBrHLBrGPAACYAAAYAACCBrOPBrNFBrMNAAAEAAGyAAE0AAAcBrbFBrWJBrTNAAB0BrVPAAAKAAAYBraNBrZPAAAEAABuAAHmAAHABreBAAA0BsOhBrvJBrilAABKBruFBrlNAAB0BrtPBronAABuBrqLAAAIBrsjAACKAACCAAAYAABQBsNPBrylAABKBsMFBsLNBr-dBr3fAABmBr5nAABoBr7LAAACBr9jAACKAACMBsGbBsBfAAGkBsDLAAACBsFjAACKAACMBsILAAACBsKjAACKAAEiAAB8AABQAAAGBs4FBsnJBsSNAAB0BsULAAAIBsmjBsXlAAEcBsfbBsePBsbdAACIBsdfAAAcAADwAAAYBslfBskdBsjPAAAOAAAYAAAgAABUAAG6Bs3NBs2PBsxfBssdAABmBsulAABqBswbAAGkAAAgBs1nBs0lAABsAADwAAByAAAGAAB8AABQBvdLBs8JAAAIBuOhBtpPBtAlAABKBtaHBtDBAAGGBtRFBtGNAAAEBtOfBtJdAACmBtLbAAGIBtNjAACKAAGMBtQjAACKAAGUBtTjAACKBtZfBtWbAAGIBtYdAACmAAGMAAFeBtcjAACKBtofBtfbAAGIBthdAACmBtnBBtmFBtlNAADIAAH8AABQAAGMAAGOBuDBBt8HBttnAAByBtvjAACKBt1fBtydAAHSBt0bAABUAABABt7bBt6FBt5NAADIAAAYAAGEAAAcBt-jAACKBuCFBuBNAADIAAAYAABQBuFjAACKBuNFBuMnBuLHBuKNAAHMAAAYAAAGAADUAAHKBu8PBujBBuSHAAGGBuWNBuVFAADIAABQBuijBuZlAAEcBuhfBugnBuddAACmBufbAAGIAAAgAAGiAAGSAAIWBu1nBu0jBunlAACoButfBuqdAACmBusbAAGIAAAgBuzFBuyHBuxNAAAEAAGSAADwAAGQAAAoBu7FBu6HBu5NAAAEAAHmAAByAAHABvSBBvRNBvOjBvNnBvClAAEcBvEdAAE-BvGFAADIBvMbBvLHBvKfAABUAAC0AABQAAAgAABuBvQFAADIAAISAAAYBvcFBvbjBvanBvZHBvYNAACAAAAYAAAGAABuAAAoAAHKBw5jBvghAACKBwWBBv_HBvklAAEcBvsJBvnPAAAGBvrFBvqNAAAsAAAYAAFEBv4fBvvdAAHSBvzNBvybAABUAAAgBv3nBv2bAABUAAAgAAGiBv-NBv9PBv8FAAAEAAIMAAC0AAGSBwVNBwUPBwTFBwElAAEcBwMbBwHdAACIBwJJAAAsBwLfAAEgAAEsBwOJAAAsBwSfBwRdAAEeAAAgAAEqAABQAACYAADWBwuPBwtJBwalAAEcBwmfBwddAAAOBwhFBwgbAAAcAAAgBwlnBwkbAAAcAAAgAAGgBwsFBwrHBwqNAAAEAAGcAADwAAGQAAAABw4FBw3JBw2HBw1NBw0nAAHaAAD0AAAYAACYAAAAAAFEBxtBBxgHBxHnBw-hAAByBxGJBxBPAAAGBxFFBxENAAAsAAAYAAFEAACWBxfNBxeFBxLJAAAsBxVfBxOPAAAEBxUhBxRbAABUBxTdAAHSAABAAABuBxdbBxchBxZlAABKBxbPAAAEAACSAACWAAFGAAGEAACCBxsNBxrFBxqPBxlJAAAsBxphBxonAAFiAACaAACWAACYAABQAADWByLhByKJBx5PBxynAABuBx4FBx3HBx2NAAAEAACCAACaAAGEByJFByIHByHNByEfBx_bAAFQByBdAAHWByDlAABKAAGMByGlAABKAACSAAAYAACYAAFEAAAAAAAoB4QlB1vfB0EHByxDByShAAG0ByUBAAA0BycPByXJAAAKByZjAAGOBybLAACYAACWBymJBylNBygFAAB0ByijAAGOBykLAAAIAAH2AAAYBywnBypjAACaByvFByuLBytNAAACAAAYAACWAAHKAABuBzRBBy8PBy1hAADwBy3JAAAGBy5LAAGGBy7jAAIIAACWBy-hAADwBzGJBzBLAAAIBzFFBzENAAAsAAAYAAFEBzIjAAIIBzQnBzPFBzOLBzNNAADIAAAYAACWAAISAABuBzfPBzYJBzVhAAC0BzXjAAG4AAAoBzeLBzbhAAGKBzdjAACSAAAoAAAABztJBziLAAAIBzsFBzrNBzmhAAFUBzqnBzpjAAHaAAAoAAD0AAAYAAFEB0DFBz8nBz1hBz0LBzzNAAHMAAAYAAAABz7jBz6LBz5NAACAAAAYAAAAAAAoB0ChB0BdB0AjAACKAADUAABcAABuAAHKB1WPB0fJB0IjAAG4B0KhAAC0B0UBB0NDAAA0B0TFB0QNAAAsB0SLAAAIAADWAABQB0enB0XLAAAIB0dNB0cDB0bFAAB0AABQAAAoAAG6AAByB05BB0qhB0jLAAGKB0pFB0mNAAEaB0oDAAA0AADWAABQB0sDAAA0B00NB0zFB0wjAAIUB0yLAADIAACWAABQB04jB03LAACSAADWAAIWB1DhB08LAAGKB1CNB1BDB1AFAAG2AABQAAAAAAB8B1VnB1UNB1NLB1MFB1JDAAACB1LjAACSAAAoAABQB1TDB1SFB1RjAAEGAACWAABQAAAAAAB8AAByB1uFB1fJB1aLAAAIB1eDB1dNAAB0AAAYAACYB1tBB1iDAAA0B1ohB1nLB1mNAADIAAAYAACYB1sNB1rLAADIAACYAAAYAAAGAABQB4PdB3ObB1zjAAAmB11hAAAgB2dBB2KJB15DAAA0B2DHB18PAAAGB1-LAAAIB2CFB2BNAAAsAAAYAAFEB2JFB2GNAAAsB2ILAAAIAADWAABQB2MDAAA0B2WHB2PnAACOB2VNB2UFB2TLAADIAACWAAGEAAHmB2cNB2bFB2aLAADIAACWAABQAAIWB2vJB2gLAAAIB2qFB2pDB2kNAAB0B2oHB2nPAAAKAAAYAAG6AAAoB2uPB2tnAABAAAHAAAH2B3BHB26FB25DB24LB21NAAACB23PAACYAAAYAACWAAAoB3ADB2_PB2-LAACYAACWAAHKAAAoB3NNB3MPB3LnB3KDB3JFB3ILAAACAACWAABQAAAoAAByAAAGAAB8B3yJB3hBB3SDAAA0B3ULAAAIB3cHB3XPAAAGB3bFB3aNAAAsAAAYAAFEB3gFB3fNAAAsAADWAABQB3xFB3wHB3pDB3mNAAB0B3oPAAAKAAAYB3rLAAAIB3vNB3uPAAAEAADyAAG8AABUAAE0B4GBB4FNB32DAAA0B3-LB35FAADIB39HB38PAAGGAAAcAABQB4EHB4DFB4CPAAAEAAAcAAIOAAEqAAGyB4OFB4NHB4MNB4LPAAAEAAAcAAGyAABUAAE0AABCB6gfB6fnB5qHB4rhB4WDAAHOB4YBAAByB4iJB4bLAAAIB4dPAABuB4hFB4gNAABiAAAYAAFEB4kjAACKB4qFB4pNB4oLAAHMAAAAAAGYAAGWB5NJB44BB4vPAAAGB4xDAAA0B4zLAAAIB43FB42NAAAsAAAYAAFEB5CDB47bAAGmB5BFB4-NAAB0B5APAAAKAAAYAADOB5MFB5JNB5GbAAFQB5IjAAHaAAAoB5LLAAAIAAGeAADOB5ZBB5QDAAA0B5YPB5TLAAGGB5XFB5WNAAAEAAC-AAIKAAIQB5hDB5gFB5fNB5ePAAAEAAIQAAC-AADOB5pFB5oNB5nLB5mPAAAEAAIQAAAAAAC-AADOB6IhB53JB5uPAABuB5wLAAAIB52DB51NB50FAAB0AABQAAAYAACYB59BB56DAAA0B58jAACKAAGaB5_jAACKB6HNB6GLB6FFB6EDAAACAAGaAABQAAGuAAB8B6UJB6TBB6MDAAA0B6OLAAAIB6SFB6RNAAAsAADWAABQAAF8B6eBB6XDAAA0B6dFB6cNB6bLAADIAAFyAAC-AABQAAF8AABeAABMCNZVCC4XB9nhB6mlAABKB8GHB7XPB6ynB6rBAAByB6tJAABuB6vNAABgB6xFAAAyAAAsB7WjB6_BB62NAACUB64JAAAGB66FAACyB68DAAAoB6-LAADsAAACB7JJB7CDAADEB7EFAAEoB7GNAAAMB7ILAACWAAACB7PDB7MFAACuB7ONAAEWAAAsB7VLB7SFAAH4B7UNAADeAAAsAAAAAAEYB7xnB7aFAAAyB7cBAAByB7sDB7rLB7gNAAHIB7qJB7jjAACWB7pfB7mbAAEqB7odAAEuAAEwAADAAAAsAAB-B7wJB7vNAAAMAABkAAA4B8FjB8ELB71JAACWB79BB74FAACyB76DAAAoB78NAADeAABkB8DDB8AFAACuB8CNAADeAAAsAAA4AAB-AAEYB9mDB9FLB8UBB8LNAACwB8NjAAAoB8TnB8QPAAD0B8SFAACyAAAEAAEYB8gJB8XjAACWB8fnB8aPAABuB8cFAACqB8eNAAAMAAAEAAEYB80bB8pNB8oPB8lfAAFwB8njAADeAADAAAAGB8zFB8yPB8tdAACIB8vfAAHwB8xjAACuAADAAAAGAAAsB9EPB87NB84jAADeB86nAABgAAEYB9DFB8-jAACuB9CdB9BfAAD4AABUAAHsAAAsAAAGB9XjB9IBAAAoB9WJB9VPB9MNAAAMB9SbB9PdAACIB9RFAACuAAEkB9UFAACuAAEkAAB-AAEQB9lPB9knB9bJAABuB9jfB9eNAABgB9iBB9hFAACyAAEkAAEQAADAAAEYAAB-AAAiB_vBB-EJB91PB9sHAAAGB90DB9vNAAAMB9xLAAAAB9zFAACyAAEkAAAiB9_HB94FAACyB9-LB97NAAAMB99DAAAAAABkAAB-B-DDB-CLAAAAAAB-AAAiB_UPB-lNB-UfB-JHAACUB-TDB-MLAACwB-OlAAAWB-QbAAFwB-SdAAAUAAAgAAAiB-gLB-bnB-YHAACUB-aDAACwAAAiB-dDAACwB-fHAACUAAAiB-knB-jlAAB2AAF4AAEUB-nFAACyB_BHB-wDB-rLAACYB-vnB-ujAACaAACWAAEUB-8fB-7nB-0bAABUB-6jB-3lAAIAB-5dAAHSAAAgAACgAAIGB_AnB-_lAAIAAAIEAAIGB_TDB_SLB_NfB_MnB_HbAADyB_JlAAHcB_LdAAHgAAAgAABiB_RnB_QlAAHcAAFUAABiAAEkAAAiB_uLB_XFAACyB_hNB_gjB_fnB_cHAACGB_eDAACwAAAiAABuAACEB_tHB_snB_pfB_oDB_njAACaAACEAABkB_rlAAIAAAC0AABuAAAEAAB-CBnJCA6HCAdPCAKfB_1FAAEoB_3NAAAMB__DB_6LAACYB_-nB_9jAACaAADgAAG-CAJnCACbAAAcCAIjCAFlAAB4CAHdAAAOAAAgAAAoAAF-CAUnCANlAAB4CATDCAQFAAEoCASjAACaAADAAAGACAcDCAXFAAEoCAZLAACYCAbNAAAMAAG-AAF-CApDCAiFCAhLAACqAAB-CAkNAAAMCAojCAnnAACaAAFiAAHyCA5nCA2FCAzfCAubAAHUCAwdAACcCAylAACeAAAgCA1lAACeAAGACA4NAAAMAABkAAF-CBmDCA9NAAAMCBTFCBSjCBBlAAGWCBJbCBIfCBFPAAAcCBHLAACqAAB-AADwCBRfCBQdCBNLAACqCBPPAAAOAAB-AAAgAABUAAGCCBlPCBknCBdbCBYdAABACBafAAAcCBclAAB4AADwCBflAAB4CBjfCBidAAAOAAAgAABUAAByAAAEAAAiCCvPCCOHCBxDCBsLAACYCBwnCBvjAACaAACWAAEUCCNnCB-NCB7fCB2lAAAWCB4bAAFwCB6dAAAUAAAgCB9lAAB2AAGACCMFCCJfCCCbAAHUCCIjCCFlAACeCCHdAACcAAAgAAAoCCLlAACeAAGAAAAsAAF-CCuLCCtDCCkfCCZNCCUlAAAWCCWbAAFwCCYdAAAUAAAgCCjFCCijCCdlAACSCCfbAAHwCChdAAD4AAAgAAGCAAAsCCsnCCrlCCoFAAD8CCqNAAB2AAAsAADwAAByAAAiAAEQCC3DCC2HCC1jCC0nAACaAABuAACEAAAGAAA4CKenCHZHCFSPCDFhCC-BAAByCDAJAABuCDCFAAAyCDENAABgAAAsCDzBCDIJAAAGCDgfCDLbAABUCDXjCDONAACUCDQDAACaCDSFAACyCDWlCDVLAACSAAACAAFSCDfLCDaNAACUCDcDAACYCDeFAACyAACgAACWCDylCDjNAACUCDpDCDmLAACYCDojAACaAACWCDrFAACyCDxLCDwbCDvdAACOAABCAAICAAACAABMCEfDCEMfCD_FCD4bAAHUCD6jAACaCD8JAAEoCD-LAACYAACWCEBjAACaCEJJCEEbAAAcCEGLAACYCEINAAAMAADgCELLAACYAACWCEOLAACYCEaJCEZdCESFAAEoCEUjAACaCEYlCEXNAAAMAADgAABMAABCCEelCEdjAACaAACWAABMCFRlCE4JCEtbCEkFAAEoCEmNAAAMCEsLCEpfAAAcCErdAABAAABCAAACCEvFAAEoCExNAAAMCE3LCE2fCE1jAACSAAAoAABWAAACCFQLCFFFCE-fCE9jAACSAAAoCFANAAAECFEbCFDdAAH6AABCAABWCFPNCFKfCFJjAACSAAAoCFObCFNdAAF2AABCAABWAAAsAAAAAAEICGYfCFrhCFWFAAAyCFYBAAByCFmDCFbjAACaCFlLCFeNAAHICFkJCFhbAAEqCFjlAAEsAAEcAAAsAAB-CFqJCFpNAAAMAABkAAA4CGLJCGKLCF3BCFwjAAF6CFyFAACyCF0DAAAACF2NAAAMAABkCF_DCF6jAACaCF8FAACqCF-NAAAMAAHyCGJjCGGFCGDbAAFGCGFlAAHeAAEICGINAAAMAABkAAAoAAB-CGXjCGODAACaCGWBCGRFAACyCGVLCGUNAACGAABkAAB-AAA4AACECHYlCHXLCGuBCGdFAACyCGlDCGgjAACaCGiJAAAACGkhAAByAACECGtNCGoJAAAMCGqhAAByCGsjAACGAACEAABkCHKDCG3FCGyhAAAyCG0JAACqCG2jAACaAACECG_NCG6hAAHICG8JAAAMCG-jAACaAACECHJJCHCjAACaCHIbCHHdCHGhAAAgAAHyAABCAAEgAAAsCHWJCHNNAAAMCHVFCHQhAAAyCHUbCHTdAAH6AABCAABWAABkAAA4AAB-AABMCKdDCI0BCINLCHeJAAAACH2PCHhNAACwCHrfCHkhAAD0CHmFAACyCHqlCHpjAACSAAHkAAHiCHtFAACyCH1lCHwhAAD0CH0bCHzdAAD6AABCAAFQAABMCIGhCH5jAAAoCH_fCH8FAACyCH-NAACwAAAECIFlCICFAACyCIENAACwAAAEAABMCIMlCIJFAACyCILNAACwAAAEAAIQCIzPCIeJCIRNAAAMCITjAADUCIZfCIWbAAAcCIYFAACyAAEkCIdlCIcFAACyAAEkAABMCIkhCIhNAABgCIjFAACyAAEkCIylCInFAACyCIxNCIsfCIrjAAF0AACWCIwbCIvdAAF2AABCAAESAAEkAADGAAB-CJqJCJJhCI4PAABuCJILCI7jAACWCJBfCI-FAACqCJANAAAMAAAECJHlCJEFAACqCJGNAAAMAAAEAABMAAB-CJplCJaLCJNFAACqCJPNAAAMCJZPCJUfCJTjAACSAAGCCJYbCJXdAABAAABCAABUAAAECJoPCJdNAAAMCJnFCJifCJhjAAHCAAGCCJmbCJldAABAAABCAABUAAEkAAB-AAF8CKcLCKHhCJ6fCJ5PCJwNAABgCJ4FCJzbAAHGCJ1jAACuCJ3lAAHqAAEcAAAsAAAGCJ-NCJ9PAABgAAAGCKGFCKFlCKEbCKDdAAAgAABCAABUAABMAAAsCKblCKaPCKNfCKMjAACSAAGCCKTFCKSbCKRdAAHuAABCAABUCKZNCKYbCKXdAAF2AABCAABUAAAsAAAGAAF8AAEQAAAiCNYlCL_DCL-jCLHLCKshCKlJAACWCKnBAAAoCKpFAACuCKrNAADeAAAsCK4JCKvBAAAACKzfCKyHAAGOAAByCK3dCK2bAAEiAAHGAABCCLGPCK7fAACSCK9HAACYCLFBCLEdCLBFAACyCLDNAACwAABiAABCAAByAABuCLjhCLSfCLRPCLMHAAGOCLOBAAAoCLQJAAC0AAEQAAB-CLidCLVBAAAoCLfJCLYFAACuCLaNAAAMCLeHCLdPAADEAAB-AAEkCLhbAAAgAAESAABCCL9JCL8PCLrfCLoBAABGCLqHAAGOAAByCL1BCLuFAACyCL0dCLxHAAAGCLzNAAAMAAEkAABCCL7HCL4FAAEoCL6NAAAMAAG-AAByAAB-AAEUAAEYCNXHCM0BCMdPCMMfCMFFAACyCMHJAAAGCMJhAADwCMLNAACUAAIGCMOJAAAGCMcdCMXhCMSFAACyCMUNAACUCMWbAAAgAAICCMZFAACyCMbNAACUAAIGAABCCMnfCMgFAACyCMmNCMjJAAAMCMlhAADwAABuAABkCMzdCMuJCMrNAAAMCMtFAACyAABkCMyhCMxbAAAgAAAcAABuAABCCNMPCNLhCNCfCM5JAAC0CM7FAAHYCNBdCNALCM_jAACSAAEYAAAAAABcCNKdCNHJCNGbAAAgAABWCNJbAAAgAABWAABCAAF-CNWJCNVdCNUhCNTLCNSjAACWAAEYAAB-AAF-AABcAAA4AAAiAABeCT1DCQ2LCPPjCOMBCNfJAAAACNhhAAAoCODPCNkHAACYCN0fCNnlAACSCNrNCNqFAAACAABQCNznCNyXCNvbAADyCNxdAAHgAAAgAAC-AAGiCN4NCN3FAAACAABQCOClCOBbCN8dAAGMCOAXCN_nAAHcAAHmAABCAAGyAAGSCOLNCOKnCOHHAACaCOJFAAACAABQAABuAAAYCOuHCOPPAACYCOnJCOefCOTnAACaCOVlAAGOCOdXCOaFCOZNAAACAAAYCOchAACWAAGgAABeCOmNCOhFAAACCOjhAACWCOlnAACaAAHAAAAYCOpnAACaCOtFCOsNAAACAAAYAAHKCPOFCOxNAAACCPNJCO0hAACWCPAfCO_PCO4bAAAcCO6lAACSCO-XCO9dAAAOAAAgAAF8AAAYCPMlCPLbCPEdAAEiCPKXCPJPCPInAAB4AAByAAAYAABCAABUAADwAAB8AABQCQ1nCQCPCPrBCPUHAACYCPefCPXhAAD0CPZJAAAACPdNCPcFAAACAABQAAAeCPqlCPhXAAHcCPpFCPkJAAAACPmNAAACCPohAAD0AAAeAABQAADACPtHAACYCQBhCP2fCPxJAABuCP1FCP0NAAACAAB8AABQCQAlCP5XAABKCP_FCP8JAABuCP-NAAACAAB8AABQAADAAAGCCQ0NCQFFAAACCQXBCQWHCQNfCQKhAAByCQMJAAAAAACECQVlCQQXAAIACQSJAAAACQUhAAByAACEAADAAABQCQzhCQmfCQlHCQkJCQdbAAEqCQflAAEsCQjXCQidAAEuAAEyAAEcAAHKAABQCQylCQpXAABKCQxHCQwJCQvbCQudAAAgAABCAAE0AAHKAABQAADAAADiAAAYAAEYCSyjCSxPCSIJCRbnCQ8BAADUCQ-HAACaCROfCRBhAABuCRNFCREbAAAcCRIlCRHNAAEGAAAQCRMXCRLdAAAOAAAgAAF8AABQCRaFCRRhAABuCRZlCRYbCRVdAABACRXXAAB4AABCAABUAADwAABQCRjBCReHAAAGCRiFCRhNAAAsAAAQAABQCR3hCRmHAADECR2FCRrXCRqNAACgAAAQCRvfCRulAAC0AABeCR1dCR0lCRzNAACgAAAQAABMAABCAABQCSHFCSGHCR9fCR8NAAAEAAAQCSBXCSANAAAEAAAQCSFdCSENAAAEAAAQAABCAAByAAHACSUHCSRhCSMBAAAoCSQFCSPNAAAEAAAQAADuCSTnAACaAAEUCSwBCSXhAAAoCSvNCSuFCSjfCSclAAEGCSiXCSfbAAEgCShdAAEeAAAgAADGCStlCSsbCSndAAGMCSrXCSqnAAHoAAEUAABCAAESAAF4AABQAAAQAAEQAAB-CT0NCTNJCTMPCTLnCS4hAABuCS-BCS7FAAAsCS9HAAAGAABQCTElCTDFCTCHAAAEAAGCAADiCTKfCTJFCTIHAAAEAAGCAADiAADAAAEYAAB-CTzhCTglCTfnCTYBCTTHAAByCTXFCTWPAAFiAAB-AABQCTeFCTdHCTcPAAAEAAB-AAEQAADuAAEYCTyfCTxnCTqBCTlHAAByCTpFCToPAAFiAAB-AABQCTwFCTvHCTuPAAAEAAB-AAEQAADuAAEYAADAAACWAAAQCXPHCVaBCUpNCUoFCT7PAAAECUNnCT-hAAByCUAJAAAsCUGfCUFLCUEjAACAAACEAAB-CUMlCULLCUKjAACAAACEAAB-AAC0CUPJAAAsCUnhCUeXCUXfCUUbAABUCUWdAAHSAABACUdbCUcjCUbLAADgAAB-AAEYAAAcCUmlCUldCUibAAAgCUkfAADwAAAcAABcAABeAABuAAA2CVZPCUsJAAAGCU-hCU1fCUwnAAByCU0jCUzLAADsAAAQAAEYCU5jCU4LAADsAAAQCU9lCU8nAAByAAEYAADACVOlCVNnCVMLCVFfCVEjAACSAAAeCVLbCVIXAAIACVKdAACOAABCAAGyAAAQAAHmCVYfCVXnCVWXCVTbAABUCVVdAAHSAAAgAAC-AAGiAAGSAAAYCXOFCXJJCWcPCV5nCVghAABuCVwfCVjbAAAcCVrlCVmNAAAECVqLCVpjAACSAAAoAAAQCVvXCVudAAAOAAAgAAEICV4lCV3bCV0dAABACV2XAAB4AABCAABWAAGACWHfCWGhCV9lAAC0CWFXCWANAAAECWCbAAAcCWEdAAAOAAEmAABeAAF-CWbhCWSXCWRbCWQjCWNLAACWCWPNAAAEAAAQAAEYAABWCWajCWZdCWYlCWXbAAAgAABWAABMAABCAAEYAAF-CXINCW5hCWgnAABiCWwXCWrbCWklAABKCWmfAAFQCWqjCWpLAACWAAB-AADACWvfCWudAAHWAAEmAABWCW4lCW3dCW0bAAAgCW2fAAFUAABWAABcAABeCXHnCXAfCW_jCW-LAACAAAB-AAAoCXGlCXFLCXEjAACAAAAoAAB-AAGAAAF-AAAYCXNPCXMNAAAEAAASAAA4AAA2AAAiCtSHCkRPCdynCZ_BCXWJAAAGCXYhAAByCZMfCYjLCXcDAACYCX-NCXfFAAAECXxVCXoXCXjlAAAWCXldAAAUCXnbAABUAAAgCXqbAABUCXwlCXtTAAAQCXvjAACSAACKAABKCX9jCX0lAACSCX2bAABUCX8XCX7TCX6dAACmAAAgAAA2AABKAACuCYUTCYTVCYCFAACiCYMXCYLjCYGlAACSCYIdAACmCYKbAABUAAAgAACgCYObAABUCYSlCYRjAACSAACgAABKAAAMCYijCYXlAACSCYhXCYabAABUCYgFCYfVCYedAACcAAAgAAAMAAB0AABKAACKCZLTCYwDCYtXCYolAABSCYqdAABOCYsbAABUAAAgCYvjAACaAACWCY4FCYzNAAAECY3VCY2jAAHQAACWAAAMCZKVCZJNCZCXCY9lAAAWCY_dAAAUCZBbAABUAAAgCZEbAABUCZIlCZHjAACsAACWAABKAAACAACqAAAICZ-lCZjTCZeXCZRDAABaCZZVCZUFAACeCZWLAACoCZYjAAEcAACWCZbjAAEcCZdLAACoAACWCZibCZhdAACOAABCAABECZ9LCZmDAACYCZyNCZpFAAAECZxVCZsXAAB2CZwbCZvdAACOAABCAABEAAA2CZ8FCZ7VCZ2XAACeCZ6bCZ5dAACOAABCAABEAAAMAAB0AAAIAAA-CcLDCbAfCahJCaEhAABuCaGjAACaCagTCaPXCaKdAABOCaMlAABSCaObAAAcAAAgCaRbAAAcCaZVCaUFAAA2CaWLAACYCaYNAADCAADgCafFCacLAACYCaeNAAAEAADeAACyAACKCa9TCayXCallAABSCandAABOCatFCaqVAAA2CasNAAAEAAAMCaxNCawVAADCAACyAAAsCa4VCa1FAAA2Ca3NAADCAAAsCa8NCa7FAAAEAACyAAAMCa_LAACYAAAICboFCbdTCbOXCbFlAABaCbHNAAAECbJVAAA2CbNJCbMhAABuAAA-AAAMCbQVAAA2CbSNAAAECbcJCbVhAABuCbblCbabCbZdAABAAABCAABEAAA-AAAMCbfjAACaCbnlCbiLAACYCbmJCblhAABuAACKAAAIAADACcKVCb_TCb0XCbtlAABaCbvNAADCCbxjAACaCbzLAACYAADKCb2NAADCCb-lCb9JCb8bCb7dAABAAABCAABEAAAsAABMCcBjAACaCcJlCcELAACYCcIJCcHhAABuAACKAAAIAADAAACyCdxTCdOVCcXFCcQjAAHQCcWhCcTJAABuCcVLAACiAAAAAAAoCcvfCcqJCcbhAABuCcpjCcilCcfNAACsCchLAACSAAACCckbAAAcCcoXCcndAAE-AAAgAABKAAAoCcuNCctLAAAQAAAAAAAsCdBlCc2XCczNAAB2Cc1LAACoAAACCc8JCc7bCc6dAABAAABCAABECdALCc_NAAAQAAAsAAAACdNjCdMXCdHJCdGhAABuAAA-CdLLCdKNAAAQAAAsAAAAAABMAAC2CdwFCdRNAAAECdvJCdUhAABuCdklCdjLCdijCdZXAACoCdfbCdcfAAAcCdedAABAAABCCdhfAACSAABEAAAoAACwCdufCdtLCdobAAAcCdsdCdrXAACmAABKAAAgAACwAAA-AAAMAACyAAA0CkQhCgdfCeyBCd3lAADwCd5JAAAGCePLCd8jAADsCeOTCd_DAACYCeNXCeIVCeDFAACiCeFdAACmCeHbAABUAAC6CeMFCeLNAAAEAAAMAAGEAABeAAEYCexTCegNCeTbAABUCefdCeYVCeXXAAAUAABeCecDCebXAABOAABeCeeFAAAEAACqAAC6CewVCevXCeoDCeldAABOCenbAABUAAC6CeuFCerbAABUCetdAACcAAC6AAACAABeAAAMAAAICfyJCe1lAAC0CfPDCe4jAADECfOTCfFVCe8LAACYCfEXCe_NAADCCfBdAABOCfDbAAAcAAC6AABeCfNXCfILAACYCfMFCfLNAAAEAACCAACyAABeAAEYCfxTCfgFCfTbAAAcCffdCfYVCfXXAACcAABeCfcLCfbXAACmAABeCfeNAAAEAACwAAC6CfwVCfvXCfoLCfldAACmCfnbAAAcAAC6CfuNCfrbAAAcCftdAAAUAAC6AAACAABeAACyAAA0CgYTCgTVCgCXCf7DCf4NAADCCf6FAAA2AAAsCgBLCf-NAAAQCgAFAACiAAAsAAAACgIDCgFFAAA2CgHNAADCAAAsCgSLCgRdCgQlCgNFAACiCgPNAAAQAAAsAABeAABcAAAACgXFCgWNAAAEAAAMAACyCgcDCgbLAACYAAAIAAA0CiVjChABCghJAAAGCgjLAADsCg_TCg4XCgvVCgolAAEcCgqDAAAoCgsFAADiCguNAAFqAAACCgxDAAAoCg3bCg2FCg1NAAAEAAAMAACqAABECg-dCg9lCg8bAAAgAABEAABMAABCAAAICheJChDDAADEChdbChYXChXTChQVChJlAAEcChLFAAC4ChNLAACWChPNAAAeAAACChSLAACWChWFChVNAAAEAACwAACyAAA0ChcdChblAAAgAABMAABCAABECiUbCh_DChwFChrXChkLAACYChqTChnVAAA2ChpNAAAEAAAMAAAIChvdChulAAAgAABMAABCCh6XChzLAACYCh5TCh4NCh3VAADCAACyAAAsAAAICh-dCh9lAAAgAABMAABCCiTTCiOXCiNLCiINCiFVAAAQCiHFAAAEAACyCiMFCiLVAACiAAAMAAAsAAAACiSdCiRlAAAgAABMAABCAAA0AABECkPTCjaVCjTXCi8lCijJCicDAADMCieFAAC8CigLAADGCiiNAAC-AAACCirLCimNAAAQCioBAAFkCiqFAACiAAAsCi7bCi0BCivDAAEICixFAADOCizNAAFoAAACCi6DCi3FAAA2Ci5NAADCAAAsAAAAAABECjILCi_DAACYCjBFAACiCjHBCjEJAAAGCjGNAAAQAAFmAAC2CjSJCjLBAAAGCjRDCjOFAAA2CjQNAADCAADKAAC2AADqCjZdCjYlCjXbAAAgAABEAABMAABCCj4lCj3bCjqDCjnXCjgJAADMCjmNCjjBAAEICjlFAAAEAACyAAAMCjpdAAAgAABCCj2FCjtNAAAECj1LCj0JCjxXAADGCjzdAAAgAABCAAAMAACCAAGEAABECkOXCkFLCj8DAACYCkEFCkDBCkAJAAAGCkCNAAAEAAAMAAC2AAFeCkNNCkIFAAAECkMJCkLBAAAGAACyAADqAACCAABMAAEYAAA6CtRJCpOfCmrnClEBCkXhAAByCkzjCkaLAAF6CkyTCkdDAACaCktVCkgFAAHQCksNCkjbAABUCkpXCkmlAAECCkodAACQAAAgCkrlAAEKAABKAAACCkxFCkwNAAAsAAAYAAFEAAB-ClDLClCTCk3DAAAACk9FCk6VAADuCk8NAAAsAAAYClBVClANAAAQAAEOAACuAACKAAEACmGDClHjAACaCljTClWVClLFAAA2ClVNClOhAAFKClSXClRLAAAQAAEAClULAAAQAAEAAAFICliFClhNClahAABiCleXCldLAAACAAEAClgLAAACAAEAAAAYAACyCmFhCl2NClnFAABiClpbAAHGCltlClsLAAEsAAB-Cl1dCl0LClzVClyXAAFgAAEcAACyAAB-AAAmCmELCl5bAAEqCl7lAAEsCmDFCmCXCmBVCmAdAACcAAAmAAAYAAEcAAFIAAB-AACKCmaFCmZLCmQhCmLNAABiCmPTCmOVAAFaAAAYAAA0CmYjCmXTCmUVAAHQCmWNAACAAAAYAAA0AAAoAAFCCmqLCmpTCmijCmhVCmgNAAAQAAFIAACyCmohCmnVCmmNAAAQAAFIAACyAAAoAAA0AAFCCpNhCn0BCmvlAADwCnzXCnMLCmzDAAAACm9FCm2NAAAsCm8VCm5TAADuCm7jAACWAAEYAAAYCnJTCnGVCnBNAAAQCnDbAABUCnFdAAEMAAC6CnIjAACWAAGECnLjAACWAAEYCngNCnfTCnQFAAAsCnYDCnTVAAASCnVbAABUCnXdAABOAAC6CneVCnbbAABUCnddAACQAAC6AAFEAAB-CnyVCnxTCnqDCnlFAAA2CnnbAABUCnpdAABOAAC6CnwFCntbAABUCnvdAACcAAC6AAACAAB-AAAYAABeCouDCoFlCn4LAAEsCoETCn_NCn8FAAFUCn-VAAFOAACyCoDVCoCFAAA2AAFIAAAYAAB-CotXCocFCoTNCoKLAAACCoSTCoNVAAA2CoPbAAFQCoRdAABOAAC6AAB-CobVCoWTAAA2CoaLCoZjAACWAAEYAAB-AAAYCosNConTComVCohLAAAQCojbAAFMColdAABOAAC6AACyCorLCoqjAACWAAEYAAB-AAFIAABeCpMLCpLTCo-VCozNAAAQCo9FCo2lAAFYCo8XCo5bAAFWCo7dAACcAAC6AABeAAFICpKFCpJNCpClAAFUCpIXCpFbAAFQCpHdAAFcAAC6AABeAAAYAACyAAA0AAFCAAA6CsAhCqRBCpSnAAByCqKXCppjCpWLAACWCpoTCpfVCpaDAAAoCpcFAADiCpeNAAAeAAACCphDAAAoCpnbCpmFCplNAAAsAAAYAAFEAABEAAB-CqJTCp-VCp1lCpuDAAEICpwFAADOCpyLAADGCp0NAAC-AAACCp9LCp4DAAAACp6FAADuCp8NAAAQAAEGAACSCqINCqFDCqClAAEICqELAAAAAACSCqHFAAAsAAGEAAAYAAEYCqQdCqPlCqObAAAgAABEAABMAABCCrbNCq2LCqVjAACWCqnTCqYVAAAQCqmFCqfXCqcDAAACCqelAADGAAC2CqldCqklCqjbAAAgAABEAABMAABCAACyCq1lCq0bCqznCqsFAABiCqyVCqvXAAC-CqxdAAAgAABCAACyAAEYAABEAADACraDCrZTCrMXCq_nCq8jAACaCq-lAABaAACSCrFFCrClAAFSCrEjAACgAACSCrLVCrIlAAC-CrKjAAAeAACSAACyCrSnCrPFAABiCrRVAAFKAACyCrYdCrXlCrWbAAAgAABEAABMAABCAAB-AAFCCr_VCr-FCrvTCroXCrhDAAA2CrnLCrkjAACWCrmlAADGAAC2AAFCCrudCrtlCrsbAAAgAABEAABMAABCCr9LCryjAACWCr8lCr7bCr4XCr3DAAIKAAA0Cr6dAAAgAABCAABEAADAAAB-AAFIAAAYCtQlCtPnCskBCsZLCsGjAAF6CsYTCsRVCsKXAAEECsMDAAAACsOFAADuCsQNAAAQAAEOCsTDAAAACsXNCsWFAAAsAACuAAAYAACKCsjTCsijCsdXAAEcCshbCsgdAACOAABCAABEAAEAAAB-Cs8DCsnjAACaCs7TCsyFCsrVAAA2CsxNCsuXAABaCswLAAACAAEAAAAYCs6NCs5VCs2XAABaCs4LAAAQAAEAAACyAAFIAACKCtOLCtNTCtMjCtHVCtCXAAEcCtENAAAQCtGFAAHQAAFICtLNCtKFAACAAACyAAAYAAAoAAA0AAFCAAA6AAA-AABwC4uBC0RDCwCJCuthCucPCtZnAABuCtbjAAAoCtzfCtelAAC0CtyTCtpVCtiLAAAACtkNAAASCtoXCtnFAAA2AACAAABeCtxXCtsLAAAACtwFCtvNAAAsAACCAABQAABeAAEYCuFXCuETCt9VCt4FAAA2Ct6LAAAACt8NAAASAACACuDFCuALAAAACuCNAAAsAACCAABQAAEYCubdCualCuRFCuKLAAAACuMNAAAsCuQTCuPVAAA2AACCAAEYCuZVCuULAAAACuYNCuXTAAASAAEYAACAAABQAABMAABCCueLAAAACusTCunVCuijAAAoCukFAAA2CumNAAASAAAECurNCuqFAAAsAABQAAAYAAB-CwBnCvoPCvTlCuyjAADSCvSTCu1XAAA8CvDbCu4LAAAACu-NCu7FAAAsCu9VAAASAABQCvCFCvBVAAA2AADeAABICvLFCvGLAAAACvINAAAsCvKVAAA2AADeCvRVCvOLAAAACvQNAAASAABIAABQAACKCvnfCvWbAAAcCvmXCvldCvaTAAAuCviFCvdLAAAACvfNAAAsCvhVAADQAAAQCvkjAADUAACKAAAgAABKAAA-CvqLAAAACwATCv7VCv6jCvzlCvwNAAASCvyFAAA2AAAECv5XCv2NAAASCv4FAAA2AAAEAABKAAEACv_NCv-FAAAsAABQAAAYAAB-AAA6CyEhCyDPCxCFCwrNCwYfCwJlAAEaCwLnAAFiCwNLAAACCwXTCwWXCwRVAAA2CwTbAAEgCwVdAABmAAC6AABeAAAICwaLAAACCwqTCwhXCwelAAEICwgjAAAoAADqCwjnAAFiCwpdCwolCwnbAAAgAABEAABMAABCAAAICxBVCwuTAAA2CxALCw5lCwyfAAD2Cw0XAADOCw4dCw3bAAAgAABEAABCCw7nAAD0Cw_XCw-jAAAoAAEYAABeAAAIAAAMCxkfCxTLCxGnAAD0CxIlAAD2CxSVCxRXCxQNCxNTAAAQCxPjAAAoAAEYAAB6AABeAABQCxjNCxiVCxhTCxYlAAFuCxanAAFsCxgXCxdbAAE6CxfdAAAUAAC6AABeAAAIAABQAAB6CyCbCxzlCxodAAAgCxyXCxrTAAEICxxNCxwVCxvLAAGeAAAIAABQAAB6AABCCx1jAAAoCyBTCyAVCx_NCx6nAAFsCx-XCx9LAAAQAADqAABMAAB6AABQAADAAABEAABwC0QPC0PnCzafCzBNCyeLCyLFAAACCydVCyOTAAAQCyWlCyRXAAAWCyTbAADyCyVjAACSAACKCyYbAADyCycXCybdAAAUAAAgAABKAABQCzATCyvFCyoXCyjlAABqCyldAABmCynbAAEgAAAgCyqbAAEgCyulCytjAAEGAACWAABKCy_VCy4XCyzlAAAWCy1dAAAUCy3bAAE6AAAgCy6bAAE6Cy-lCy9jAACsAACWAABKAABQAAAICzTLCzSVCzRFCzGTAAA2CzKlCzJjAACSAACKCzMbAADyCzQXCzPdAAD4AAAgAABKAAB6AAAMCzZTCzYVCzXFAAA2AAB6AAAMAAAIC0OlCz5FCzsTCzjXCzgNAABsCziVAAA2AAAMCzrbCzqdCznVAAA2CzpNAAE2AAAMAABCAABECz4LCzvNAAACCz3VCzyXAAD8Cz2bCz1dAAD6AABCAABEAAAMAAAIC0NNC0MVC0DTCz-XAAB2C0CbC0BdAAE4AABCAABEC0LLC0GXAAB2C0KbC0JdAAD6AABCAABEAAAIAABQAAB6AAA-AAA6AABwC4tTC28VC1NhC1AJC0djC0YLAACWC0aNAAAeC0cFAADiAAACC0zlC0iPC0hnAABuAACaC0yLC0lXAADGC0rdC0oFAADuC0qNAAAQAAAEC0xnC0uFAADuC0wNAAAQAAAEAABcAACYC0_fC0-nC03PAABuC09LC06FAADuC08NAAAQAAAEAACYAACaAAGOC1MLC1LPC1IFC1FnAADoC1HjAADiAACaC1KNAAAQAAB6AABwAADkC2VJC2UjC17lC1SXAAEcC1sdC1bbC1WLAAEiC1YNAAE8C1aFAAEyAAACC1rfC1kLC1fFAADuC1hNAAAQC1jPAACSAAAEC1qPC1nFAADcC1pNAACsAAACAACYAABEC16nC15fC1yPC1xbAAAcAACIC14LC11NAAAQC13FAADuAAAEAACYAABCAAA6C2TXC2SfC2JPC2AbAAAcC2IdC2DFAADQC2FLAACmC2HNAAAUAAACAAAgC2RLC2QnC2NNAAAQC2PFAADuAAAEAAA6AACYAAA-AABKAADaC27jC2qlC2pPC2aXAAEcC2efC2dLAACSAADkC2odC2nbC2iFAAEyC2mNC2lLAAAQAADkAAB6AABEAABCAABwC26XC25fC24PC23LC2wdAACmC22bC2zFAADmC21NAAAQAAB6AAAgAADkAABwAAA-AABKAADaC4sFC3_NC3AJAAAsC3-PC3bhC3OfC3FnAAFiC3HlAAEaC3NXC3MLC3LjAADgAACaAADkAABeC3QnAAFiC3ajC3VXC3ULAADgAADkC3ZdC3YLAADgAADkAABCAACaC3xfC3wjC3nXC3mLC3hlAACSC3jdAACmC3lbAAEgAAAgAADkC3vnC3qbAAEgC3ulC3tLAACSAADkAABKAAA6AADaC39lC38nC37LC32XAACoC36bC35dAAE2AABCAABEAADkAAA6AAA-AABwC4LhC4KJC4JPC4EnAABuC4IjC4HLAACWAADWAACaAAAYAAAMC4rJC4qnC4pjC4oPC4ZXC4SlAAEcC4YfC4VbAAAcC4XdAAE-AAAgAAA-C4hfC4cbAAAcC4glC4fLAACSAADWAABKC4nlC4mdC4lbAABAAABEAABCAAA-AAAYAADaAAA6AAAMAABQAAAiAAAa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1235
