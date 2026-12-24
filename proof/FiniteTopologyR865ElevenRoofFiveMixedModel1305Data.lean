module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1305

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1728, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 136, 144, 257, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [68], [129], [130], [132], [513], [257], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1638, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨1928, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1416, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6168, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6285, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨39685, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43936, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨6992, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12038, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43782, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23888, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨61526, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55373, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18504, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨53253, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨10280, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨33472, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1621, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨840, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨525397, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525640, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525414, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36096, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1326, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1821, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36869, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37656, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨24659, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨38168, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨37675, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨24774, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38187, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨196651, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨215120, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨6187, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨37027, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333827, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨352328, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨233518, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233608, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨231478, ⟨[(2,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨231568, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20677, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12179, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206851, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨206998, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨413792, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨41107, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327707, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨417989, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨36918, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450565, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8080, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨245837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196749, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨247813, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215237, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨12438, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨346208, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨215139, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨221259, ⟨[(1,6), (2,6), (0,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1049480, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339992, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨410725, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426597, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442469, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393381, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362502, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34862, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430086, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41768, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨42280, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨208936, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨346195, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨7941, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7429, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055493, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12453, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨376910, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346310, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨327822, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨34952, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10382, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨209038, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨368776, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340109, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨368669, ⟨[(1,6), (4,6), (0,7), (1,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20579, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨393366, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨34845, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434181, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10267, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨231429, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12192, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206896, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨41013, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413894, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨362656, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362549, ⟨[(1,6), (4,6), (1,7), (2,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348235, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨217160, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨19200, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1572966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1572949, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨41568, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨565344, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨806915, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨525504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049280, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1331203, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨1114248, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590984, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622728, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨381067, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨673816, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨21648, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21272, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨399400, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨21509, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨232016, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21389, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨232035, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨37456, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨418701, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨418821, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363104, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨25486, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨25606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13925, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585253, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25371, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨25747, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7109, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨333989, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1906789, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1204227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679939, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨35400, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨221955, ⟨[(1,6), (2,6), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨7757, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230288, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1579085, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217856, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1204272, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨333974, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1179653, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688133, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310726, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114158, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622638, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179702, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656438, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨230198, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138728, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨614440, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1198104, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨673835, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨403480, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610347, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1134635, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨365131, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨888907, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨561251, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨329120, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21667, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434768, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨21291, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨348931, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1583182, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨349093, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1059590, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11526, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1779798, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430688, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨234056, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨13910, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585238, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414880, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41555, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨414504, ⟨[(0,7), (2,7), (0,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨446624, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218248, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨787509, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361269, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329013, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310773, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622621, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114141, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610328, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1134616, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨806960, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1331248, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨804904, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1198123, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1329192, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨428077, ⟨[(1,6), (4,6), (0,7), (2,7), (0,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559176, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨1345576, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨757832, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨804891, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨1329179, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨1115392, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399502, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨614427, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨19485, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403597, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨886867, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨369224, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨210510, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1781838, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨347283, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨379027, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073158, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247971, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341581, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1912909, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238155, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25384, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨207013, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨565331, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨428062, ⟨[(2,6), (4,6), (0,7), (1,7), (0,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442454, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BfwPAXJfAEQNAAFdAAASAAHnAAA8AAJTAAA6ACNbABIZAA3XAAOHAADcAAQJAACUAASLAACSAAkBAAbjAAWFAABUAAYhAAA2AAalAACsAABoAAdDAABIAAfFAABUAAjhAAilAABmAACgAAByAAulAAtDAAoFAABKAAqhAABmAAsjAACsAAByAAAAAA2DAAxFAABKAA1hAA0jAAA2AACgAABoAAAAAA5JAACUAA7LAACSABDHABChAA_jAAB8ABBlAADiAACgAAESABHlABGjAACsAAEyAAHaABqXABLHAADcABpjABiJABPLAACSABXDABSFAABKABUhAACCABWlAADwAABoABfBABaFAAAGABchAACCABepAAEqAAF8ABhhAACCAAGQABohABllAABmABnLAACSAAHWAAHSAAEMACMjACDJABulAADwAB2BABxLAACSAB1HAB0hAAByAAESAAHaACCDAB5FAABKACBRACAhAB9HAAByAB_LAACSAAHaAAESAAEGAAEYACLHACKhACHlAADiACJLAACSAAHWAAESAAAUAAEMADDXACyZACRHAADcACrLACqlACVJAACUACfDACYFAAAQACahAAD-ACcBAAB0ACepAAGcAAHQACnBACiFAABUACkhAAD-ACmpAAGcAAIEACphAAD-AAHyAAEwACxhACujAAA2ACwJAACUAAFwAAGIADCjADBlAC2HAADcAC8LAC5JAACgAC7hAAD-AAHSADAJAC_hAACCAAGIAAAWAAEwAAEMAD3ZADYHADXhADIjAAB8ADKpAAEiADSDADRlADOLAABoADQJAACUAAFuAAEwADWFADVBAABUAAFeAAIEAAESAD2LADbJAACUADtDADslADfFAAAQADhBAAB0ADjpAAGcADrhADqjADpRADoVAAGaAAH0AAEGAAEyAAEQAAEwAD1BAD0lADxFAABUADzpAAGcAAIEAAEwAADyAAA4AEPjAEOlAEJHAEIhAEBFAD-LAABoAEAJAAByAAAWAEHRAEELAABoAEGJAAByAAAWAAEGAAESAENLAEMJAACgAAAUAAA4AAEwAAEMAL4HAHVLAEUbAACSAF2lAEXhAABoAEZXAADcAFJZAEcJAACUAE-dAE1BAEgDAAB0AEiFAAA0AEsRAEljAAHAAEnTAAAOAEpnAAGoAErpAAGcAAGwAEujAAHAAEwpAAGcAE0VAEznAAGoAAGwAAGuAE3jAAHAAE7FAE6DAAAQAACIAE9pAAGcAAF0AFGDAFBFAAAQAFDBAAB0AFFpAAGcAAEQAFIpAAGcAAEQAF1jAFMJAACgAFSFAFPDAAAQAFRBAAC-AABIAFeRAFddAFWTAAAOAFYVAAAMAFcBAFbDAABkAAG2AABAAABwAF0dAFrBAFiDAABkAFqTAFlpAAGcAFpVAFonAAGoAAG4AAGuAAAiAFzVAFupAAGcAFyTAFxnAAGoAAEOAAAiAADQAABwAAA2AGoZAF5JAACUAGNBAF8FAABUAF-DAAB0AGGdAGBXAADcAGFhAGEpAAEiAAF4AABmAGMpAGJhAAEiAGLXAADcAABmAAE4AGddAGahAGRjAAB8AGTXAADcAGXFAGWDAAAQAABkAGZpAAEiAAF0AGcXAADcAABmAGnDAGkhAGhFAAAQAGjjAAB8AABqAGmXAADcAABmAABYAHUjAGvJAGshAAByAGuXAADcAABmAHTdAGyXAADcAHShAG5FAG2DAAAQAG4BAACkAABIAHDRAG8VAAAMAG-TAAAOAHCBAHBDAABiAAG2AABAAHNDAHGBAABiAHMVAHJnAAEkAHLpAAEiAAEOAADQAHRVAHQpAAEiAAF4AAGuAABmAABwAACsAI7JAHYZAACUAIMjAHbhAAByAHdXAADcAIHlAHmFAHhbAADwAHjBAAAGAHlDAADqAABIAHobAADwAH2VAHrnAAEsAH1dAHuRAAAMAHwpAAEqAH0BAHzDAABkAAEIAAFSAAAgAIADAH5BAABkAH_RAH-dAH9TAAAOAAFQAAAgAADQAIGdAIFRAIETAAAOAAACAAGuAAAgAILdAIKnAAEuAAHoAACuAIsdAIPXAADcAIrhAIgFAIZbAIUDAAAsAIWlAADiAIYBAAAGAABkAIbBAAAGAIflAIeDAADaAABIAACsAIipAAEiAIknAAEmAIqDAIpBAIolAACQAAHoAAF0AAEIAAA2AI6lAI3hAI0FAIxDAADaAIzBAAAGAADoAI2bAADiAAAgAI5XAADcAAA2AACMALhdAJiFAI_XAADcAJRZAJCBAAA0AJQDAJFbAAAsAJLhAJIjAAB8AJKlAADaAACgAJPlAJOjAADEAAD4AABmAAAAAJhbAJUDAAAsAJclAJbBAJYjAACcAJahAADiAAA2AAAAAJghAJfnAAEmAAHoAACWAAAWAKmVAJlXAAA-AJ3hAJopAAEiAJqnAAEkAJ2lAJzZAJujAAB8AJyDAJxBAAEoAAEOAAEIAJ1bAADiAAAWAAHoAKdlAKKbAJ7pAAE4AKDjAJ-nAAEwAKCBAKBDAABkAAEIAAEOAKJBAKIDAKHZAABIAAA2AAGAAAF0AKcjAKbZAKORAAAMAKWDAKRBAABkAKTnAAEMAKVpAAEKAAEOAKYpAAEKAKanAAEMAAEIAAAWAAD4AKljAKkZAKhpAAEKAKjnAAEMAAHoAACWAACgALAnAKphAAEmAK5lAKsbAAEwAK4ZAKvjAAEMAK1DAKyBAAEYAK0XAADcAAD4AK3XAADcAAD4AAAWAK7XAADcAK_ZAK-jAAEMAACgAACWALgBALfDALelALRZALGhAAEoALIpAAEgALQRALLXAADcALNbAABIALPjAABkAAD4AAHuALdbALUhAADiALWpAAE4ALcRALZXAADcALbjAABkAAA2AAHuAAAWAAHoAABMAABEAL3ZAL2bALvhALqFALnlAADiALpjAAB8AACgALslAADiALunAAEmAAHoALxXAADcAL1lAL0jAACsAABsAACuAAAgAABwARMLANnJAL8bAACSAM2lAL_jAACgAMBZAACUAMHFAMEBAAAGAMGDAAAQAABIAMzdAMeXAMLhAAD-AMVRAMOpAAGcAMUBAMRDAAAAAMTnAAGoAAH-AAF0AMXpAAGcAMdBAManAAGoAMcDAAAAAAH-AAF0AMwBAMhDAAAAAMpRAMohAMlpAAGcAMnnAAGoAAGmAAA2AMvVAMspAAGcAMunAAGoAAGmAAGuAMypAAGcAAF0AM1pAAGcAAEKAM4ZAACUANmjAM_FAM8BAAAGAM-DAAAQAABIANjdANYXANDhAACCANPRANGVAABOANMBANJDAAAAANLpAAEqAAF4ANOTAAEGAAIKANRnAAEuANTpAAEqANXBANWDAAAAAAF4AAIMANeBANbDAAAAANdpAAEqAAF4ANgpAAEqANinAAEuAAFqANlpAAEqAAE4AACsAQXdANqbAAAeAPUZAOjBANuFAAA0AOGlANxjAAHAANzDAAB0AOFhAN2XAAD-AN8RAN5pAAGcAN7nAAGoAAGmAOETAN_nAAGoAODVAOCpAAGcAAGmAABGAABCAAByAOcXAOPhAOKjAAA2AOMDAAB0AOOpAAEQAAF4AORDAAB0AOXRAOWjAOVpAAEKAAF4AAByAObjAOapAAEKAAF4AAByAOeDAAB0AOijAOhpAAEKAAF4AAGOAO9jAOmlAAHAAO0XAOphAAA2AOrpAAEKAOzFAOwRAOvDAAAQAACQAOyDAAAQAACQAAHQAO8DAO3FAAAQAO5nAAEMAO7pAAEKAAEOAADyAPJlAPIhAPBXAAD-APFFAPEDAAAQAADyAPHpAAGcAAF0AAByAPTXAPShAPNpAAEQAPRFAPQDAAAQAABkAAF0AAByAAGOAQWXAP3hAPYlAAD-AP2jAPhBAPcFAACmAPeDAAIGAPgpAAEQAAF4APrRAPkVAABOAPoFAPnDAAAQAABIAPqnAAESAABEAPtnAAESAPxFAPwDAAAQAABIAP1VAP0pAAEQAAEOAABEAACsAQVlAQAFAP7DAAAQAP_BAP-jAAC-AAByAABIAQCpAAGcAQUBAQLRAQKjAQHDAABkAQJnAAGoAAG4AAByAQNnAAGoAQTDAQSVAQRjAABkAAByAABGAAG4AAHQAAC2AAAUARLXAQabAACSAQwlAQvZAQmBAQfFAABUAQhDAAB0AQjhAAD-AQlpAAGcAAIEAQuDAQpFAAAQAQrhAAD-AQtpAAGcAAHQAABYAABwARKZARBBAQ0FAABUAQ2DAAB0ARApAQ_hAQ-VAQ7RAABOAQ9jAAA2AABqAAFOAAB4AAE4ARJDAREFAAAQARIjARHhAAA2AAB4AABqAABYAABwAAAyAT-JATbdARQZAACUASAjARnFARabARVDAAAsARXlAADwARZnAAEuAAHoARmXARdhAACCARfnAAEuARllARiBAAAGARkDAADqAABIAABoAAA4ARpnAAEuAR9DAR8lARtbAADwAR7XARwhAACCAR2RARzBAABkAR1pAAEqAAFSAR4pAAEqAR6BAABkAAFSAAA4AAHoAR_pAAEqAAEIAS2bASZDASEFAAAsASSXASLlASIBAACOASKpAAE4AAF0ASNBAACOASRhASQnAAESAAHoAABoASUBAACOASYlASXpAAE4AAF0AAE6ASvlASkXASdhAABmAShFASgBAAAGAABiASjpAAE4AAF8ASuBASnFAAAGASpnAAEwAStVASspAAE4AAEIAABMAABuAS1XAS0hASznAAESAAHoAABoAAE6ATaXATZhATYlATBDAS8FAADAAS-BAAICATApAAEQAAF0ATLRATEVAABOATIFATHBAAAGAABIATKnAAESAABMATPFATOBAAAGAABIATXVATSpAAEQATWBATVnAAESAAEIAABIAABQAACsAADKAAA4AT9bATqjATflAADwATpXATmDATjFAABKATlhAACCAABoATohAACCAABoAAAyATsZAACUAT8XAT1DATwFAABKAT0lATzhAABmAAEEAACMAT7BAT6lAT5hAABmAAEEAACMAADoAAAyAAAgAWOdAUtFAUYbAUDDAAAsAUXBAUOjAUHZAAA0AUJlAACcAUNXAUMhAACmAABoAAAUAUQZAAA0AUWlAUVXAUUhAABmAAByAAAUAACgAAAAAUsZAUbBAAA0AUrXAUkhAUfjAAA2AUjlAUiDAADAAAAAAACgAUqjAUplAUoDAADEAAAAAABoAAByAAA4AAAWAWBlAVeDAVDBAU6ZAUzjAABkAU1bAABIAU5XAU4hAAB2AAByAAA4AVCbAVBXAU-hAABmAVAjAABkAAByAAAUAAAWAVTXAVKhAVHnAAESAVJpAAEQAAEOAVSpAVNbAAE4AVRZAVQjAAEKAAByAAAWAAHQAVdZAVYjAVXbAACsAAA4AVcpAVbbAAE4AAA4AAF0AAAUAVkbAVhpAAE4AVjnAAEwAAEIAWAXAV1VAVupAVphAAEQAVtZAVsjAAEKAAByAAAWAV0BAVzhAVynAAESAAEIAAF8AAAAAV_nAV4hAAESAV-BAV9ZAV8jAAEMAAByAAAWAAAAAABMAAA4AWNhAWGXAWFnAAESAAHoAWMZAWLjAWKnAAEMAAHoAACgAAAUAABoAXIZAXHbAXGXAWXFAWUBAABUAWWDAABKAAAAAWvlAWgDAWbBAABIAWdhAABmAWfjAACsAAByAWmVAWjhAABmAWljAACsAAByAWojAACsAWuBAWtnAWshAABmAAByAABMAAAAAW3BAWyDAABIAW2jAW1hAAA2AABoAACgAXFDAW-VAW9hAW8jAAA2AACgAABoAXEnAXDjAXChAAA2AABoAACgAABEAAAAAAAyAAAgAABwA-hFApqNAeDdAXOVAAAKAZEpAX7bAXSDAABeAXUlAAE4AXoHAXXXAAAyAXfZAXaJAABwAXcjAAEKAXeLAAAgAACgAXhhAAEiAXnjAXkJAAEqAXmLAAAgAACWAAA2AXuJAXrjAAEqAXtBAAAGAABkAX0ZAXxBAACEAXzjAAEKAABkAX6XAX3hAAEQAX5LAAAgAABoAAAUAYhZAYQXAX_HAAAyAYBjAAEKAYJLAYElAAGcAYGBAACEAYIDAAAQAABkAYLBAACEAYNhAAEQAYPJAABwAAByAYSjAAEKAYaLAYVlAAGcAYXBAACEAYZDAAAQAABkAYgHAYdJAABwAYfhAAEiAAD4AAA4AYvHAYkXAAAyAYmhAAEiAYulAYpLAAGcAYtJAYsjAAEqAAA2AAAWAABmAY7LAYylAAGcAY2JAY1jAAEqAACsAY6XAY5hAAEQAAC2AAAUAZDJAZCXAY_hAAEQAZBjAAEqAADKAAA4AAAWAa0ZAZHBAACEAZJJAABwAZ7LAZilAZNjAACMAZXhAZQXAACuAZSbAAAgAZUHAABoAZWDAAAQAADyAZZbAAAgAZhHAZcXAAAyAZgRAZfDAAAQAACIAABOAAByAZkbAAAgAZwXAZrhAZojAAA2AZqDAAAQAABkAZtHAAAyAZvDAAAQAACQAZ6hAZ3jAZ0HAAEEAZ2DAAAQAADyAZ5DAAAQAABkAABmAaRHAaQDAZ_XAAAyAaJjAaChAAEEAaIRAaFbAABeAaHlAAD8AABmAABOAaLbAABeAaPhAaOlAADaAACgAAD4AAAAAajjAaeXAaVhAAA2AadlAaYbAACsAacRAabDAAD8AAAAAADIAABoAaibAahlAACsAAHkAAA4AazhAasXAarlAaobAABmAaqDAADYAAAAAACgAaybAaxlAawDAABeAAAAAACgAAA4AAByAcSbAblXAa4HAAAyAbMhAa7lAABmAa9DAABeAbDJAbAjAABsAbCBAAAGAABkAbFLAAAgAbLBAbKRAbJjAACoAACgAABaAAAAAbOLAAAgAbaJAbRBAAAGAbTDAABeAbZRAbYlAbXjAABqAABiAABoAABgAbkRAbjlAbeDAABeAbiBAbhjAACYAAByAAAAAABoAABaAbnLAAAgAcJHAb4hAbrDAABeAbtlAAB4AbzBAbwJAAAGAbyjAACkAACgAb3JAb2jAAByAABkAAAAAcIRAb7DAABeAcDlAcCjAb_BAACYAcBJAABqAAAAAAA2AcHBAcGJAAAGAACWAAB2AABOAcRJAcQlAcNBAAAGAcPDAABeAABuAAHkAAAUAdKXAcVHAAAyAcxLAcghAcZlAACuAcfjAccBAACoAceDAAAQAABIAACsAcmJAcjBAAAGAclDAAAQAABIAcwRAcvlAcqDAAAQAcuBActjAAC-AAByAABIAAC2AABaAdJJAc-hAc1BAAAGAc9DAc8RAc5jAABsAc7lAADYAACsAADIAABIAdIRAdHjAdCBAAAGAdGDAdFlAADqAABoAABIAADKAADIAAAWAd0HAdhhAdWlAdPLAABoAdVJAdSBAAAGAdUDAADaAABIAAAWAdgjAdZBAACkAdfDAdcJAAByAdeLAAAQAAAWAABIAACsAdzlAdyRAdxjAdqLAdnBAAC-AdpDAAAQAABIAdwJAdtBAAAGAdvDAADqAABIAAAWAAA2AABOAABmAeCLAeBJAd8lAd5BAAAGAd7DAAAQAABIAd-BAAAGAeADAAAQAABIAAAUAAA4Ag7pAeGnAAEeAe4HAeJhAAEiAe3XAeMTAAEcAemjAeXlAeQDAAF4AeSBAAF0AeUJAAEqAeWLAAGcAAAAAeZBAAF0AedDAecbAADeAAEwAelZAegJAAAUAekLAejbAAA4AAEwAAAAAAEYAe2ZAepBAAAYAevDAesbAADeAeulAAF4AAEwAe1bAeyLAAA4Ae0JAAAUAAAAAAFgAAEMAAESAfqLAfDJAe8lAAGcAe-BAAAGAfADAAAQAfCjAAEqAABkAfbZAfGlAAGcAfUXAfNBAfKTAAEcAfMbAADUAAEwAfPDAAAQAfThAfSjAAA2AABkAACQAfabAfXBAADUAfZDAAAQAAHqAAEwAfpjAfelAAGcAfgTAAEcAfoRAfnhAfkBAAF0AfmDAAAQAAEYAAHSAABWAAEMAgMJAftjAAEqAf9bAf8ZAfxDAACqAfzBAAAGAf7XAf2TAAEcAf6hAf5lAABmAABkAABiAAGMAAEMAgLXAgKZAgBTAAEcAgJRAgEBAAAGAgIDAgHlAAF4AAEwAAFgAADGAAEMAAA4AgyZAgpbAgkXAgbBAgSjAAF0AgUTAAEcAgalAgXDAABIAgZhAABmAAByAACgAgflAgeDAAF4AAAAAgjhAgijAAA2AACgAABoAgojAgnlAACsAAHaAAEyAgxXAgwjAgtBAAF0AgvhAAA2AAGIAAFwAAA4Ag6bAg5XAg4lAg3hAABmAAHSAAHWAAAUAAAWAllHAjWVAg_nAAEaAiXZAhcXAhDBAAAYAhLbAhGDAADeAhIJAAAUAhKLAAA4AAAAAhblAhUDAhPLAAAQAhRJAAAUAhTjAAHwAAFuAhajAhXJAAAUAhZLAAE6AAAAAAFeAAEwAiWhAiBbAhqDAhhLAAAQAhjJAACqAhlTAAAEAhnjAADgAhplAADaAACgAh0BAhtTAAAEAhvLAADUAhxJAAAGAhzRAAAMAAEGAh2RAAAMAh8JAh5jAAByAh7lAAC2AABkAiALAh_TAAAEAAEGAAAAAiVlAiELAABoAiMJAiHBAAAGAiJDAADaAiLjAAByAAFeAiUjAiPRAAAMAiRBAACkAiTDAADaAAAAAAFuAAEwAAEQAjVjAi-lAijhAicLAABoAieJAAByAigDAADaAiiBAACkAAAAAi9XAisDAinLAAAQAipbAADeAirJAADqAAAWAi2BAivJAAAGAixLAAC-AizRAAAMAi1bAAH2AAAWAi8bAi5LAAA4Ai7JAAGOAAAAAABIAAEQAjUbAjJDAjCXAADeAjELAAAQAjIJAjHhAAByAAEQAAHWAjTBAjMJAAAGAjSLAjPXAAA4AjRhAACkAAEQAAHWAAEYAAEwAAEKAkeXAj1ZAjibAjbBAAAYAjdJAAAUAjfLAAA4AjhDAADeAAAAAj0lAjlBAAAYAjtjAjoJAAAUAjqLAAE6AjsDAAHwAAAAAjzDAjwLAAAQAjyJAAAUAAFuAAFeAAE4AkdjAkQlAkBLAj6hAABoAj8BAAC-Aj-DAAAQAkAbAAA4AABIAkJJAkEDAADqAkGBAAAGAkIbAAGOAABIAkPbAkMBAAH2AkODAADeAAAAAAAWAkcbAkTDAADeAkbBAkWhAACkAkYJAAAGAkaLAAA4AAHYAAEgAAE4AAEKAlkhAk9lAkqjAkjLAABoAklJAAByAknBAACkAkpDAADaAAAAAksLAABoAk8ZAk1bAkwBAADkAkyDAADaAk0JAAC2AAAAAk7JAk4BAAAGAk6DAADaAAFeAAFuAAEKAlTjAlABAACkAlSbAlJZAlEDAADgAlGJAAByAlILAADKAAAAAlRDAlQRAlNJAAByAlPLAAAQAAHYAABOAAEgAAE4AljZAlibAlbBAlYJAAAGAlaLAADUAACgAlhDAleJAACqAlgLAAAQAACgAABkAAE4AAEKAAEQAn3LAl4JAlpBAAAGAlrDAAAQAlzlAlujAACgAlyZAlxbAAAWAAFeAAEKAl3ZAl2bAAAWAAE4AAEgAnQZAmzXAmabAl9BAADUAmLVAmADAAAQAmGlAmDhAABmAmFjAACsAAByAmKhAmJjAAA2AABkAACQAmThAmOlAABmAmQDAAAQAmSjAAA2AABkAmVDAAAQAmZlAmYjAACsAAByAACQAmylAmpBAmehAAFaAmmVAmhDAAAQAmjRAADQAmljAAC-AAByAmojAAC-AAByAmrDAAAQAmxjAmuhAAA2AmwnAAHoAAHyAAFeAAE4AnPjAnIlAm3BAAC-AnBVAm6nAAEaAnAhAm9DAAAQAm_bAACsAADyAAEQAnHRAnEDAAAQAnGbAACsAADyAABOAnObAnLDAAAQAnNBAADUAAHsAAE4AAGKAn2hAn1jAnmlAnbVAnWDAAAQAnYRAAGaAnaTAAAEAABWAnlRAneBAAC-AngDAAAQAnkXAnjbAABmAABIAAAUAABaAnoDAAAQAn0BAnvRAnubAntXAAISAAAUAAE4AnzTAnyVAAAEAABaAABWAAEgAAEKAAHUApRXAo2bAobZAoQJAn9DAACqAn_BAAAGAoFhAoCjAAA2AoElAABmAABkAoPjAoMVAoJTAAAEAoLlAACsAABoAoOlAACsAABoAABiAoWhAoTjAAA2AoVlAABmAACgAoajAoZlAACsAABoAAByAoxJAoeBAAAGAosDAorjAomVAojhAACKAollAADqAABoAoohAACKAoqlAADqAABoAAEKAowhAovlAABmAAEgAAGSAo1hAo0lAABmAAHYAAHUApGZApFhApCJAo7BAAAGAo9jAAA2ApBDApAlAAFyAAE4AAFeApEjAAA2AAFuAAGGApQJApPjApKBAAAGApODApNlAADqAAE4AABIAAEKAAAWApplApiJAphbApWBAAAGApcZApZDAACqApbjAACsAAHcApgDApfjAADqAAEKAABuAAA4ApojApnZApmbAACsAAA4AAAUAAGKAAHeA1YHAuHLAq6JApvBAAAGApxDAAAQAqVjAqEZAp9dAp2hAAByAp4lAACgAp6XAAAUAp8bAAAWAABmAp_hAAByAqBXAAAUAqDpAAEqAAEQAqGlAACgAqOdAqNbAqKXAAA4AqMhAAByAAB2AABIAqQhAAByAqUXAqTbAAA4AABIAAB2AqpZAqgdAqflAqahAABoAqcXAAAUAqebAAAWAACIAABkAqibAAAWAqolAqlhAABoAqnXAAAUAACIAABkAq5lAqydAqxbAquXAAA4AqwhAABoAAA2AABIAq0hAABoAq4XAq3bAAA4AABIAAA2AABkAtCZAq9DAAAQArpBArAXAAAYArQhArDjAACkArFbAADUArHlAABoArPdArKVAAE8ArORArNTAAFAAAGgAABOAABqArkdArdjArUlAAC-ArWVAAE8ArYpAAEKArcRArbbAADUAABmAABOArfVAAE8ArjRAriTAAFAAAE-AABOArojArnpAAF0AAEQAABsAsTbAr2hArxdArulAABoArwjAADKAABkArzlAABoAr1jAADKAABkAr4XAAA4AsOdAsFlAr8jAACsAr-VAAIIAsApAAE4AsERAsDTAAIQAAE-AABOAsHVAAIIAsNjAsMRAsLnAAEMAAH4AABOAABkAsSlAsRjAACsAABsAADMAtBdAsihAsfjAsYVAAHCAsaXAAA2AscpAAEKAsenAAEMAAIUAshlAABoAABkAs0XAsrlAsmpAAGcAsoVAAA-AsqnAAHaAAIUAszTAsuRAAEGAsyjAsxnAAEMAAIUAABkAAG8AtAjAs_lAs4VAAG6As6pAAEKAs-RAs9TAAG-AAG8AABOAABmAACIAABYAuGdAtbbAtGXAAA4AtOhAtJpAAEiAtLVAAIIAtNnAAGIAAHEAtQDAAAQAtaTAtTRAAIQAtXlAtWVAAIIAABOAtZVAAIIAABOAAFEAtlhAtelAABoAtgDAAAQAtkBAtjjAACkAACsAABIAt9XAtoDAAAQAt8BAtxlAtspAAGcAtuVAAA-AtwnAAHaAAHEAt7TAt0RAAEGAt2VAAA-At6jAt5pAAF0AAHuAACsAAFEAABIAt_DAAAQAuFBAuEjAuDlAAC-AABmAAA2AABIAABwAyHJAxUdAu9XAuMZAAAUAumbAuPDAADeAuXjAuSpAAEqAuUnAAEyAuWBAAAGAAGYAujlAuahAABmAucVAAA-AuepAAE4AugBAAAGAuinAAEwAAGYAulBAAAGAABkAusjAuppAAEqAurnAAEyAAEWAuuBAAAGAu8lAu7DAuyhAADaAu6TAu1RAAEGAu3VAAA-Au5pAAF4AAHuAAEUAABIAACsAvxhAvQZAvBjAAByAvDBAAAGAvFVAAE0AvHpAAEiAvNbAvKlAAC2AvMDAACqAABkAvPnAAHSAAEWAvSBAAAGAvmDAvVlAADaAvbVAvYbAAFOAvajAAByAACsAvdjAAByAvlbAvgpAAEiAvkRAvjTAAFMAAGyAABOAACsAvwnAvpVAAEkAvvbAvsjAAByAvulAAEwAABkAABIAAGYAwtbAwCDAv1VAAFOAv3pAAIEAwBRAv6ZAACqAv-lAv9jAADqAAA2AwATAAFMAAFKAABOAwgjAwNVAwGZAAE0AwIBAAAGAwMlAwLnAAEsAAGYAAB2AwPpAAEqAwfRAwYlAwTZAACsAwVBAAAGAwXnAAEwAAGYAwaBAAAGAweZAwdTAAE2AAFKAAB2AABOAwiBAAAGAwslAwrZAwmVAAE0AwqRAwpTAAE2AAFCAABOAAA2AABkAxTlAxCjAwxBAAAGAw3VAw0ZAAE0Aw2DAADqAABIAw5pAAEqAxBRAw8DAADqAxAZAw_TAAE2AAEUAABIAABOAxEBAAAGAxSDAxNRAxMTAxJVAAAIAxLZAAE2AAA2AAEUAxRVAxQZAAE0AAA2AABOAACIAABmAyGbAxjXAxYZAAAUAxejAxbDAADeAxdBAAAGAADoAxgDAADeAxiBAAAGAADoAx5hAxmjAAByAx0ZAxplAAC2AxrBAAAGAxxRAxuVAAAMAxwDAACqAABkAxzDAACqAABkAx4lAx3pAAEiAAEKAACMAyFlAx-jAx9pAAEqAAEQAyEZAyBDAACqAyDBAAAGAACwAAA2AACuAAAgA0hbAzqZAyzlAyiDAyNBAABIAyPXAADeAyddAySpAAE4AyUVAAFOAyWhAADaAycRAyZjAACsAybTAAFMAAE-AABOAyfhAADaAyhjAACsAABsAyyBAyljAACsAynXAAAYAyphAADkAyxdAysVAAE8AywRAyvTAAFAAAE-AABOAABsAAAAAy5XAy2BAAAYAy4DAADeAAAAAzRhAzQjAzFdAy-VAAHCAzApAAEKAzCBAACkAzEDAADgAAAAAzHBAACkAzNRAzKVAAAMAzMDAADgAAAAAzPDAADgAAAAAACgAzpdAzojAzdBAzWpAAEKAzYVAAE8AzcRAzbTAAFAAAFKAABOAznDAzgVAAFOAzipAAEKAzmRAzlTAAFMAAFKAABOAAAAAACgAACuA0gdAz7lAz4DAzvpAAE4AzxXAADeAzzVAAFOAz3RAz2TAAFMAAFEAABOAz6nAAEwAAHEA0PXAz-DAADeA0OnA0BhAAESA0NTA0ERAAEGA0MBA0HVAAA-A0LjA0KpAAF0AAHuAACgAAAAAAFEAAHEA0fhA0enA0TVAAEkA0djA0WBAACkA0cRA0bDA0aTAAFMAAFEAAAAAABOAACgAAHEAACWAABwA1XZA1WdA1BBA0mXAAAYA00jA0phAACkA0zlA0spAAEKA0uVAAE8A0yRA0xnAAEMAAEWAABOAABmA1AlA0_hA04VAAE8A06DAADaA0-RA09TAAFAAAEUAABOAAD4AACgA1FjA1EnAAEMAAEWA1VDA1UlA1JhAADaA1TXA1STA1NRAAEGA1PVAAA-A1RpAAF4AAHuAAEUAAD4AACgAAAAAAAgAAAWA6uLA39JA2ejA1dlAACgA19bA1gDAAAQA10dA1jZAAAWA1xXA1mhAAD4A1opAAEqA1qVAAIIA1wRA1tBAAAGA1vTAAEGAAGUAAHuA1znAAFwAAHiA18XA13BAAAGA15ZAAAWA17hAAD4AAECAAAyA2ZdA2QXA2LZA2CpAAEKA2EVAAE0A2GhAAA2A2KRA2JTAAEGAAH6AAHuA2NDAAAQA2PBAAAGAABIA2SBAAAGA2UDAAAQA2YZA2XnAAEMAAHiAABIA2dXA2cpAAEqAAE4AAAyA3MZA2hBAAAGA2jbAAAWA3BlA22XA2nDAAAQA2zdA2qhAACWA2yTA2tpAAGcA2vRAAEGA2xVAAE0AAHuAAIOA21hAACWAACyA3AdA25pAAGcA27VAAE0A2_RA2-nAAHWAAHiAABOAAAyA3JdA3GXA3FDAAAQAABkA3IDAAAQAABkA3LDAAAQAABkA3ydA3PDAAAQA3phA3ilA3ZXA3UpAAEQA3WbAABmA3YBAAAGAABIA3bBAAAGA3hbA3eVAAIIA3gnAAEwAAHiAABIA3mXA3lBAAAGAABkA3oBAAAGAABkA3rBAAAGA3xlA3wbA3vnAAEwAAHmAABIAABkA38hA33lA32pAAGcAAEKA35DAAAQA37BAAAGAABkAAEEA5_ZA5KXA4lBA4CbAADUA4IlA4FjAAC-A4HhAAFaAAByA4gdA4VjA4MhAAA2A4OVAAE8A4QpAAEKA4URA4TTAAEGAAH6AAHuA4fTA4YRAAEGA4aVAAE8A4ehA4dnAAESAABGAAByAAGgA4kjA4jhAAA2AAB4AABqA4nDAAAQA45bA40lA4vdA4sjAACsA4uhAABmAAByA4xhAABmA4zjAACsAAByA44hA43jAAA2AABkAACQA5JdA5ChA49jAAA2A5BTA5AnAAESAAIUAAG8A5IjA5HTA5GnAAEMAAIUAAG8AAByAABYA5-dA5fbA5ODAAAQA5WjA5RlAACsA5TBAADUA5VnAAEMAAHiA5clA5ZVAAIIA5bnAAEwAAHiA5eBAADUAABkA5vjA5sBA5jlAAC-A5lVAAE8A5rRA5qTA5phAAFsAABmAAFiAABOA5uDAAAQAADyA59lA5yDAAAQA58BA57TA52VAAE8A56RA55hAAGqAAByAABOAAFiAADyAAGOAAAyA6tdA6sXA6dbA6EDAAAQA6QhA6HlAABmA6LRA6KTAAEGAAFEA6PTA6OVAAIIAABaAABCA6cTA6XlA6UVAAIIA6WRAAEGAABaA6ZRAAEGA6bVAAIIAABaAAFEA6rTA6ihA6hnAAESAAHEA6qlA6lDAAAQA6pBA6ojAAC-AAByAABIAAC2AAFEAAAUAABwA90bA85XA7uZA7bDA7OlA61BAABIA7DdA64pAAE4A66hAABmA68VAAFOA7CRA6_jAACsA7BJAACqAAByAAHuA7FJAACqA7HhAABmA7LRA7KjAACsAAByA7NjAACsAAByA7QJAACqA7ajA7XdA7UBAABIA7WhAAA2AABoA7ZhAAA2AABoAACgA7hjA7elAACsA7ghAAA2AABoA7plA7khAABmA7oBA7nJAAAGAAByAABiA7tBA7sJAAAGAACgAABkA8odA8RlA8GDA7zpAAE4A7_JA72VAAFOA74hAABmA76jAADqA7-RA79TAAEGAAG0AAHuA8DRA8CnAAEwAAHEA8FnAAEwAAHEA8OJA8JhAABmA8LBAAAGA8NnAAEwAAGYA8QnAAEwAAHEA8jJA8cDA8bhA8WjAACKA8YVAAFOA8anAAESAAHoAABoA8eBAAAGA8ihA8hnAAESAAGYAABoA8nhA8mnAAESAAHEAABoA84JA8zjA8wDA8tlAADqA8vhAACKAABoA8yBAAAGAADoA83lA82hAABmAAEEAACMAABwA9zdA9cZA9RlA9EDA8_BAABIA9BpAAE4A9DnAAEwAAHiA9GjAACsA9MBA9JVAAE8A9LnAAEwAAHiA9QhA9PnAAEwAAHiAABiA9VjA9UpAAEKAAHkA9bJA9YDAACqA9aBAAAGAABkAACgA9yJA9plA9mDA9hjAADqA9jpAAE4A9lnAAEwAAHiA9oBAAAGAABuA9xjA9sBAAAGA9wDA9vpAAEqAAHkAABuAAE6AAAUAAAyA-gdA-fXA-OZA-NTA98jA97nAAEMAAEWA-CBA9_RAAEGA-BVAAE8AADIA-GhA-FnAAESAAEWA-MJA-JRAAEGA-LVAAE0AADIAAByAAEUA-eJA-dTA-cnA-ThAAESA-bjA-WBAAAGA-aDA-ZlAADqAABoAABIAADKAAEWAAEUAAAWAAA4AAAgBSddBEENBA7HA-mVAAAKA-oXAAAyA_4ZA_LbA-4lA-tjAACsA-vLAAAgA-xpAAE4A-3BA-0DAABIA-2JAABwAAGAAAF0A_GjA-7hAAEEA-9pAAEKA_FDA_ABAABIA_CJAABwA_ELAAAgAAEAAADAA_ILAAAgA_KJAABwAACgA_3DA_ahA_PjAAEEA_XBA_SLAADoA_UJAABwA_WlAAECAACgA_ZpAAEiAAF0A_2lA_jpA_eLAAGcA_gjAAEKA_iBAAEgAAD0A_tBA_mLAADoA_sRA_pJAABwA_rjAABkAAD4AABOA_1jA_wLAACMA_0RA_zJAABwAAD6AABOAAD0AABmAABKBAibBAhBBAOlA_9LAAAgA__pAAE4BAFDBAChAAB4BAEjAABkAAA2BANJBAIhAAB4BAMRBALjAABqAAA2AABOAACaBAcDBAXhBASjAACyBAULAAAgBAWJAABYAACgBAZJAABYBAbLAAAgAACWBAgpBAfhAAEiAADAAAF4AABUBA6BBA5DBA0hBAnpAAEiBAtLBAqlAABoBAsjAABiAACsBAzJBAwjAAByBAylAACQAACsAAAWBA4lBA3jAABkAAA2AABmAABKAABUBCNLBBMJBA_ZAABwBBBbAAAgBBHlBBGBBBFDAAAAAABKAABUBBLDBBKBAAAAAABUAABKBBslBBZZBBQjAACMBBWBBBTDAADoBBVbAAAgAABKBBYpAAGcAAF0BBrXBBcbAAAgBBehAACuBBqBBBhVAAAKBBpRBBkpAAGcBBoDBBnjAABkAAByAABKAABaAABUAAAUBCABBB9DBBwZAADoBBybAAAgBB8XBB7hBB2VAAAKBB6RBB5jAACwAACsAABaAAC2AAAUBB_bAAAgAABKBCMXBCJhBCGjBCFZAAA2AABUBCIbAAAgAADuBCLbAAAgAADmAADsBC5JBCQZAABwBCqDBCpBBCUbAABYBCoXBCfhBCYVAAAKBCajAABsBCeRBCdlAADMAACsAADIBChVAAAKBCnRBCmjBCllAABkAABoAADKAADIAAA4AABUBC4XBCzhBCupAAEQBCylBCxbAABmAABKAAF4BC3jBC2pAAEqAAF8AAB6AADCBDvDBDeBBDPZBDGlBC_bAABIBDBjAABkBDFXBDEhAAB2AAByAAA4BDOjBDJbAABIBDNXBDMhAAA2AABoAAA4AACgBDdbBDcXBDXhBDUjAACIBDWlAABmAACgBDbjBDalAABkAABoAAByAAAUAAAWBDuXBDnhBDipAAEQBDmjBDlZAAA2AABUAAF0BDtlBDsbBDrpAAE4AAHQAAD6AABoAADsBEDBBECXBD7hBD0pAAEQBD2VAAAKBD6ZBD5jAAA2AAGAAACaBEBjBEAZBD_pAAEKAAF8AACaAAByAADCAAAABLuHBH3LBGIZBElJBESjBELlAACgBENhAAByBEPXAAAUBERbAAAWAABmBEelBEVhAABoBEXXAAAUBEZbAAAWBEdBBEcDAAAAAABKAAD0BEgbAAAWBEkDBEjBAAAAAADuAABKBFTbBE0hBEppAAEiBErjAADKBEtnAAGIBEzBBEwDAABIBEylAABoAAF4AAEOBFElBE3jAACsBE5XAAA4BFDBBE8VAAIIBE-pAAE4BFCRBFBTAAIQAAE-AABOAAD0BFGVAAIIBFMBBFJDAABIBFLXAAA4AADABFOXAAA4BFSjBFRnAAEMAABEAAD0BGHDBF0BBFlhBFYlAABoBFajAABiBFcVAAGeBFeXAABuBFgpAAEiBFkRBFjTAAGiAAGgAABOBFnXAABuBFzlBFqjAABkBFsVAAGeBFupAAEgBFyRBFxTAAGiAAE-AABOAABmBGCjBF9VBF4hAAHCBF6lAAG6BF8XAAA-AABmBF_pAAEKBGBnAAEMAABEBGGlBGFpAAGcAAF0AADuAABKBGybBGLXAAA4BGZhBGOpAAEiBGYBBGVJBGSDAAAABGUlAABoAAF4BGXnAAGIAAHEAABUBGxBBGiJBGhjBGeDAAAABGglAACgAADAAAA2BGwTBGlRAAIQBGrlBGopAAE4BGqVAAIIAABOBGvDBGuVAAIIAABOAADAAAFEAABUBHWXBG_lBG2pAAGcBG-BBG7JBG6DAAAAAABKBG9nAAHaAAHEAABUBHVjBHIJBHDpAAEqBHHDBHGBAAAAAABUAABKBHUDBHTBBHMhAABiBHSTBHPRAAEGBHRnAAGMAAHEAAFEAABUAABKAACsBH2BBH1DBHaJAAAABHohBHdlAABoBHnTBHkRBHhVAAAIBHjjAABiAACsBHmjAABiAACsAAFEBH0TBHzlBHwRBHtVAAAIBHvjAABkAAA2BHyjAABkAAA2AABmAAFEAABKAABUBKJJBI2ZBIRjBH8hAAByBH-XAAAUBIMbBIBlAACsBILDBIEVAAE0BIGpAAEKBIKRBIJTAAE2AAFKAABOAADABIQDBIPnAAEMAAEWAABKBITXAAAUBIfhBIWnAAHSBIYpAAEiBIeDBIdBBIcbAABIAAEWAAF0AAEIBItDBIsBBIjbAABIBIrlBImVAAE0BIqRBIpTAAE2AAEUAABOAABmAAD0BI1lBI0bBIxVAAE0BIznAAEwAABMAABKAADABKIBBJtDBJSbBI7XAADyBJJjBI-hAAByBJAVAAFWBJCpAAEqBJIRBJFlAABkBJHTAAFUAAFKAABOBJRhBJMVAAFWBJOlAACQBJQnAAHyAAHoAAA2BJiXBJXjBJWnAAEyAAEWBJhlBJahAACQBJgTBJdRAAEGBJfnAAHqAAEWAAEUAACsBJohBJljAAByBJnlAACQAACsBJslBJrjAABkAAA2AABmBKBnBJ2XBJxjAAEyBJ1lBJ0bAAEwAABKAADEBKAbBJ5lAAEwBJ_hBJ8VAAEkBJ-jAAByAADEAADAAABKBKHlBKGbBKFpAAE4AAEIAABKAAF6AABUBLZBBKyDBKnZBKglBKPbAABIBKVhBKSXAAB2BKUnAAEYAAEWBKXjAABkBKfXBKeTBKbRAAEGBKdnAAEYAAEWAAEUAAD4BKmjBKjbAABIBKlnAAEMAAEWAACgBKxbBKslBKrnAAEwAAHEBKwjBKvnAAFgAAHEAACgAAAWBLQnBLPZBK2jAAEMBLGXBK5hAAESBLBTBK8RAAEGBLAlBK_bAAEwAABKAACgBLFbBLElAAEwAACgAABKBLOhBLJVAAEkBLNbBLMpAAEiAAGAAABKAACAAACaBLYZBLXlBLWbBLVpAAE4AAEIAABKAAF6AACaBLjnBLiZBLdjAAEMBLhlBLgbAAEwAAD6AACgAABUBLtDBLsZBLrjBLqVBLppAAEKAAEOAABEAAF2AABUAAAABPULBNJJBMiZBMFlBL0jAACgBL2bAAAWBL-XBL5pAAGcBL9BBL8DAAAAAABKAAF0BMEDBMBBAAAABMDnAAHWAAF2AABKBMHbAAAWBMhDBMejBMVXBMMhAAA2BMOVAAE0BMQpAAEKBMURBMTTAAEGAAH6AAHuBMXVAAE0BMdRBMcTBMbhAAFsAABmAAFiAABOBMgBAAAAAADuAABKBM2jBMxbBMmpAAEqBMuXBMplAACgBMtDBMsBAAAAAABUAAF4BMwnAAFwAAHiBM1DBM0BAAAAAABUAABKBNIBBM5DAAAABNHlBNGbBNDXBM-hAABmBNCTBNBnAAEwAAHmAAG0BNFnAAEwAAHiAABKAADEAABUBOpZBOcBBNjlBNYDBNPjAABkBNXhBNSXAAB2BNUVAAGeBNWnAAEYAAHiAAByBNibBNbjAACsBNfXBNehAABmAAByBNhnAAEwAAHiAABKBOLXBOADBNzjBNobAABIBNqhAAA2BNyTBNtRAAEGBNvVAAGeBNxnAAEMAABGAAH6BN1bAABIBN_hBN-TBN5RAAEGBN7VAAGeBN9nAAESAABGAAGgAAByBOEhBODnAAESAAF6BOKbBOJjBOInAAEMAAF6AAByAABKBOVDBOObAABIBOUjBOTTBOSnAAEMAAHiAAFiAAGOBObbBOajBOZnAAEMAAF6AAIWAABKBOoXBOjhBOgjAAA2BOinAAESAAF2BOnjBOmnAAEMAAHOAAByAADsBPTXBPSBBO_bBO0lBOvhAABmBOzTBOynAAEwAAHEAAFEBO-TBO9nBO4hAAESBO6RAAEGBO8VAAIIAABaAAHEAAFEBPRTBPMlBPLnBPEhAAESBPGRAAEGBPKDBPJjAABkAAByAABKAAHEBPQhBPPnAAESAAHEAAC2AAFEAABUAAAUBRuDBQpBBQCbBPtlBPaZAABIBPmXBPdhAABmBPfjAABkBPlJBPkTBPjnAAEwAAHmAAG0AAByBPsJBPpjAABkBPrnAAEwAAHiAAAUBP1jBPyXBPxhAACIAABoBP0nAAFgAAHiBP3ZAABIBQBXBQAJBP_hBP-TBP9nAAESAAHoAAGyAABoAACgAAE6BQoXBQbZBQUlBQHhAAB2BQJjAABkBQNRBQMTAAEGAAEUBQTTBQSVBQRJAAE0AAByAADIAABCBQaTBQZnBQYhAAESAABoAAEWAAEUBQnTBQmnBQfhAAESBQljBQkJBQjlAABkAABoAAAWAADKAAEWAAEUAAA4BRbJBRMXBQ1jBQ0ZBQvnAAEMBQzbBQylAACsAAHoAAEWAABUBRBbBQ6lBQ5nAAEwAAF2BRAnBQ_TBQ-hAAESAABoAAC6AAF2BRLTBRKnBRJZBRGRAAEGBRIVAAE0AADIAABUAAEWAAEUBRSjBRRZBRQnAAEMAAHiAABUBRalBRZZBRYbBRXnAAEwAAF2AAA4AABUAAHgBRtXBRknBRjbBRglAAEwBRihAAESAABoAAD6BRsbBRrlBRqZBRphAABmAAHOAABUAAHoAAD6AADsBScXBSJnBRyhAAESBSCJBR7jBR2ZAAEMBR6bBR5lAAEwAABoAABKBSBZBSAbBR_lAAEwAABoAABKAAB6BSIBBSHZBSGjAAEMAAByAACaAAAABSRJBSQlBSPbBSOhAABmAAF-AABKAAF6BSbBBSaZBSZlBSYbBSXhAABmAAF-AABKAAF6AACaAAAAAADCBbNBBYUDBVTHBTiJBSjLAAAABSzhBSmjAAByBSsbBSpZAABIBSrpAAEiAAEKBSyNBSvpAAEiBSxlAACQAAE4AAAgBTTXBS2bAADyBTSNBTBpBS6TAAEcBS8nAAEeBS-jAAEqBTAZAAAUAAEMBTLVBTERAAAMBTGZAAAUBTKjBTJlAABkAAE4AAEKBTNZAAAUBTRjBTQlAABkAAE4AAEKAAAgBTZNBTYpBTXnAAEeAAESAAEQBThlBTcjAABkBTgZBTfbAABIAAAgAAA2AACuBU-NBUDpBTmnAAEeBToTAAEcBTqhAAEiBUCXBT1LBTuZAABuBT0jBTxlAABkBTzbAAA4AAEwAAEMBT9ZBT4bAABIBT8jBT7lAABkAAEwAAFwBUBjBUAlAABkAAHWAAEMAAESBUnlBUGjAABkBUmZBUZVBUKRAAAMBUQXBUNLAABuBUPbAABIAAFuBUYhBUTnAAEaBUVLAABoBUXbAABIAAFuAAEQBUfXBUcLAABuBUebAABIAAFuBUlhBUiLAABoBUkbAABIAAFuAAEQAAEKBU9bBUqZAABIBU8LBU1VBUuRAAAMBUwXAAA4BU0hBUzjAABiAAEKAAEQBU3XAAA4BU7hBU6jAABiAAEKAAEQAAHYAAE4BVSZBVBbAABIBVRLBVKlBVFhAABoBVHXAABuBVJjAABkAABsBVMXAABuBVQhBVPjAABiAABqAABmAAAgAABwBXpNBWSLBVXJAAAABVvZBVilBVbjAABkBVdpAAGcBVhXBVghAAB2AAByAAGKBVkbAABIBVqXBVppBVonAAEeAAEwAAE4BVupBVtnAAEeAAEwAAE4BWNjBVylAABkBWIhBWDRBV-pBV3VAAHuBV9XBV6bAACIBV8nAAEeAAEwAAAUBWCbBWBXAACIAAAUAAE4BWHTBWGVAAAEAABaAABWBWMpBWLnAAEeAAHSAAHUBWRpBWQnAAEeAAEMAAEKBXAbBWVZAABIBWzXBWojBWjJBWahAACIBWcpAAEqBWgVBWflAABkAABoBWilAABkAABoBWlhAACIBWnlAABkAABoBWuJBWtpBWsnAAEeAAEMAAEKBWyhBWxlAABmAACgAAByBW_JBW6pBW3jAAEqBW5nAAEeAAEMBW-lBW9jAABkAAEKAAHeAAAUBXalBXDjAABkBXThBXSXBXHZAAB2BXRJBXQpBXLTAAEcBXPRBXOnAAEeAAEMAADGAAEKAAAWAAA4BXZJBXYpBXXnAAEeAAGIAAGGAAByBXoXBXhZBXgpBXfnAAEeAAEwAAE4BXnJBXmjBXlpAAEqAAE4AACsAAAWAAA4BYTXBX-ZBXtbAABIBX9LBX2lBXxJAAAABXzhAAB2BX1jAABkAAByBX4JAAAABX8hBX7jAAA2AABqAAB4AAAgBYSJBYJjBYCLAAAABYIbBYFlAABkBYHhAACIAABoAAAgBYLLAAAABYRbBYQhBYPlAABmAACMAAEEAAAgAABwAAAyBbMbBZ7HBYmLBYflBYahAABoBYcXAAA4BYepAAGcAAEQBYhXAAA4BYlhBYkpAAEiAAF4AADABZ6NBZDpBYqnAAEeBYsTAAEcBYuhAAEiBZCXBY1JBYyjAAEqBY0ZAAAUAAEMBZBZBY6jBY5lAACsAAF6BZAlBY_RBY-VAAAMAAGCAAGEAACgAACaAAESBZ5lBZgVBZHRAAAMBZVjBZOXBZLJAAGOBZNZAACsAACaBZUhBZRJAAByBZTTAAAEAAEGAAEQBZfZBZahBZZJAAC2AAGABZeXBZdJAAAUAAGAAAEQAAEKBZwjBZnXBZkJAAGOBZmZAACsAACaBZvhBZqJAAByBZuRBZtZAACsAACaAABOAAEQBZ4JBZ3ZBZ0XAAAUBZ2hAAC2AAEQAAEKAAGAAAF4AAAuBarNBacLBaXlBaApAAGcBaOZBaJXBaEJAAAWBaGhAABmBaIjAACsAAByBaLJAAAWBaNjAACsAAGKBaSJBaRjAACgAAEKBaWhBaVXAABmAAAUAAHUBabpBaanAAEeAAF6AAF4BaqXBalhBaglAABmBakpBajnAAEeAAF6AAF4BappBaonAAEeAAF-AAF8AADCBbLLBbKXBa9ZBa2lBaxJAAAWBazhAABmBa1jAACsAAByBa4JAAAWBa8hBa7jAAA2AAIYAADWBbJJBbEjBbBlAACgBbDhAAD4AADWBbIlBbHhAABmAAEEAADEAABwAAAyAAAuAAAsBfvZBdqbBctXBb2JBbljBbUHAAAUBbWLAAAWBbeNBbZhAAA2BbbpAAEqBbdlAACsAABoBbkDBbhlAACsBbjhAAA2AABoAAAuBbnLAAAWBbvNBbqHAAAUBbupBbtnAAEeAAF2AAF0Bb1lBbyHAAAUBb0hAABmAACiAAC8BcsNBcJlBcCHBb7LAAA4Bb9jAACsBcBpBcAnAAEeAAF2AAF0BcEhAABmBcIpBcHnAAEeAAHOAAHQBcdHBcMLAAA4BccpBcPnAAEeBcbjBcSTAAEcBcUhAAA2BcaDBcZRBcYVAAAMAAHGAAHIAAAAAACgAAHMBclhBcgjAAA2BckpBcjnAAEeAAF2AAF0BcrLBcqpBcpnAAEeAAHOAAHQAABoAAB-BdXHBdIhBdFjBcyJAAByBdENBc9VBc2RAAAMBc4nAAEaBc6lAACsBc8TAAAEAAEGBc_LAADKBdBpAAEiBdDlAACsAAHMAAB-BdHpAAEiAAF0BdWjBdLlAACsBdRNBdQpBdPnAAEeAAESAAEQBdVJBdULAAAWAACuAAB-AACmBdpJBdaLAAAWBdoNBdhjBdepAAEqBdglAACsAAHeBdnhBdmpBdlnAAEeAAF2AAF0AACmAAAyAADsBfuDBe5jBeWHBd1JBdwhAAByBdyXAAAUBd0pAAEqAAEQBeVNBeCpBd5nAAEeBd7TAAEcBd9hAAEiBeBlBeALAAGcAAD6AAEwBeUlBeNVBeGRAAAMBeMLBeJXAAE6BeLhAABoAAEQAAD6BeTLBeQXAAE6BeShAABoAAEQAAD6AAE4AAB-BeuLBejJBealAACgBeeNBedpAAEqAAE4BeiXBehhAAA2AAB4AAAyBetNBesXBenhAAA2BerpBeqnAAEeAAHOAAHQAADsAAB-Be4NBe3XBe2JBezpAAEqBe1hAAA2AAGGAAD6AAA4AAAgBftlBfKHBfBNBfApBe_nAAEeAAF2AAF0BfJLBfEhAABoBfIXBfHJAAAUAAB-AACmAAAgBfkXBfVLBfQNBfPpAAGcAAF0BfUJBfThAACWAACiAAB-BfjNBfiJBfbTBfapAAEcAAF0BfhRBfgnBffpAAEeAAF0AAF2AADGAAD6AAAgBfsNBfrhBfqLBfppAAGcAAF0AAA4AACmAAAyAACcAAAsAAA0CoYfCBBFBtGdBkXBBf2ZAAA0Bh8bBf5DAAAsBgvjBf8lAACcBggHBgHXBgANAAAyBgChAACmBgELAAA4BgGpAAF0AAGcBgXLBgKNAAAgBgMJAAD6BgUTBgPRAADGBgRnAAF2BgTpAAF0AAEeBgWpAAF0AAEcBgdNBgaJAAB-BgchAACiAACWBgfpAAF0AAGcBgqNBgjLAAAgBgphBgmXAACmBgoJAAB-AAAUAABoBgspAAF0BgunAAF2AAEeBhTHBg8LBgzNAAAgBg1XAAA4Bg3JAAD6Bg7pBg6hAAGGAAA2AAEqBhIJBg_NAAB-BhBXAADsBhHhBhEpAAHQBhGnAAHOAAEeAAA2BhSlBhPNBhMXAAAyBhOhAAB4AAA2BhRpAAE4AAEqAACgBh1JBhWNAAB-BhqpBhZlAAE4BhhVBhcLAAD6BhgXBhfhAAEQAABoAAE6BhpRBhkLAAD6BhoXBhnhAAEQAABoAAE6AAAMBh0nBhzTBhyhBhvlAAEwBhxLAAD6AAGcAAEiAAEcAAEeBh7hBh6XBh5pAAEQAAEqAAAUAAByBi6XBiRHBiAJAADsBiQLBiDNAAAyBiLjBiGhAACmBiIpAAF0BiKnAAF2AAEeBiPpBiOlAAHeAACsAAEqAAAWBihhBiUjAACmBiglBibNBiYJAAB-BiaLAACuAAAWBidpAAEQBifnAAESAAEeAACsBiljBikpAAF0AAEiBi5JBioNAAB-BiwVBivLBiupBitlAAHMAACsAAEiAADKBi4RBi3nBi2lBi1TAAEGAAAEAACsAAEaAAAMAAByBjyJBi9NAAB-BjhlBjOHBjHhBjCLAABoBjEpAAHQBjGnAAHOAAEeBjNjBjKpAAF0BjMnAAF2AAEeAAA2BjgLBjRpAAHMBjfnBjUjAACgBjeTBjdhBjYDAAAABjaRAAHIBjcVAAHGAAAMAAA2AAEcAAEeAAA4BjpHBjohBjlpAAHQBjnnAAHOAAEeAABmBjxLBjwjBjtpAAF0BjvnAAF2AAEeAACsAAA4BkEjBkDLBj8NBj3lAAC8Bj7HBj6hAACiAABmAAAUBkCHBj_pAAF0BkBnAAF2AAEeAAAUAAAWBkWHBkVLBkONBkJDAAAuBkNlBkMhAABoAAA2AACsBkUhBkTpBkSlAABoAACsAAEqAAA2AAAWAAAUBnRDBkabAAAsBlsHBk9NBkeLAAAuBkgXAAAyBkuZBkjJAABwBkpjBkmlAADEBkohAAEEAABmBktlBkshAADWAAD4AACgBk2lBk1JBkyhAADWBk0jAAIYAAA2AAAWBk8JBk7hBk6jAAByAACsAABmAAAWBlNLBlAXAADCBlGhBlDpAAF8BlFnAAF-AAEeBlMlBlJpAAF4BlLnAAF6AAEeAABmBlTlBlQpAAF4BlSnAAF6AAEeBlrpBleZBlbJBlYhAAHUBlaXAAAUAABmBldjAAEKAACgBlkXBljJBlijAAGKAACsAAAWBlqJBlphBlojAAByAACsAABmAAAWAAGcBnCLBlvNAAAuBmnpBlylAAF4BmMVBl9jBl2JAAGABl4ZAAEKBl8XBl7hAAEQAAC2AAAUBmHXBmAhAAEQBmGJBmDRAABOBmFZAACaAACsAAByBmLJBmKZAACaAACsAAGOBmmRBmZjBmQZAAEKBmWhBmTXAAEQBmVJAAGAAAAUBmYJAAGAAAC2BmhXBmchAAEQBmgJBmfTAAEGAAAEAAByBmlJBmkZAACaAACsAAGOAAAMBnBnBnATBm_hBmsXAAESBm6JBmvZAACaBm3jBmylAACgBm0RAAGEBm2VAAGCAAAMBm5lAAF6AACsBm-jBm9ZAAEMAAAUAAEqAAEiAAEcAAEeBnKlBnJXBnGhAADABnIpAAF4AAEiAAA4BnQhBnPXBnOpAAEQAAGcAAA4AABoBqTHBn-NBnVXAAAyBnrZBnYJAABwBnijBnhLBncbAAAgBnehAAEEBnglAACMAABmAAAABnqLBnlbAAAgBnplBnohAABoAACIAABkAAAABn9bBnuLAAAgBn2lBn1JBnyhAAB4Bn0jAABqAAA2AAAABn8JBn7hBn6jAAByAABkAAB2AAAAAABIBpWLBopbBoQlBoDXAAA4BoLZBoGJAAAWBoIjAACsBoKpAAE4AAEqBoNpAAE4BoPnAAEwAAEeBoojBoZhBoUJAAByBoWpAAGGBoYnAAGIAAEeBobXAAA4BonZBoeJAAAWBogpAAEKBomTBojRAADGBolnAAEMAAEeAAEcAAB2AABkBpVZBo4XBotJAAAUBozpBowlAAHeBoyjAAEKAABkBo3jBo2nAAEMAAEeAAEqBpEjBo_JBo8hAAByBo-lAACgAABmBpBpAAEKBpDnAAEMAAEeBpKJBpJhBpIlAABoAABkAACIBpUhBpTpBpQVBpPlAABoAABkBpSlAABoAABkAAEqAACIAABIBqSJBp7ZBpejBpbpAAEKBpdnAAEMAAEeBp6lBplhBpipAAHUBpknAAHSAAEeBprRBpoTAABWBpqVAABaAAAEBpxpBpubAAE4BpwXAAAUAACIBp5VBp0XAAAUBp4bBp3nAAEwAAEeAACIAAHuAABkBqJlBqIbBqDXBqApAAE4BqCnAAEwAAEeBqFpAAE4BqHnAAEwAAEeAABIBqRjBqQpBqNXAAGKBqPhAAByAAB2AAGcAABkAAAABsFJBqqNBqXZAABwBqpbBqaLAAAgBqilBqhXBqehAABmBqgjAABqAABiAABuBqohBqnXBqmjAABsAABkAABuAABoAABIBrmpBrDlBqubAAE4BrCZBqxLAAHYBq5VBq4XBq1hAAEQBq3jAAEKAABiAAA4BrBRBrAXBq9hAAEQBq_jAAEKAABiAAA4AAAMAABIBrljBrGZAAEKBrUVBrPXBrKhAAEQBrOLBrNbAAFuAABIAABoBrTLBrSbAAFuAABIAABuBrkRBrfXBrYhAAEQBrenBrdLBrcbAAFuAABIAABoAAEaBrjLBribAAFuAABIAABuAAAMAABkBsEnBsDTBsChBrrXAAESBr5LBryZBrvjAAEMBrxlAAHWAABkBr4bBr1jAAFwBr3lAAEwAABkAABIBsBZBr8jAAEMBsAlBr_bAAEwAAA4AABkAABuAAEiAAEcAAEeBtFLBs2hBsXXBsSNBsLlAACuBsRjBsOZAAA2BsQbAAAgAABIAABkBsUpAAEQBsWnAAESAAEeBs1bBsaNAAAgBsspBsjVBsiZBsfjAAEKBshlAAE4AABkAAAUBsrRBsqZBsnjAAEKBsplAAE4AABkAAAUAAAMBs0TBsznBsyjBsxZAAEMAAAUAAEqAAEeAAEcAADyBtEjBs_bBs6NAAAgBs-pBs9lAAE4AACQAAEiBtDZBtCpAAEKAAEiAABIAAByAAAAB7gNBz3HBwSLBt5DBtMXAADCBtgnBtZJBtQBAAAABtSZAACaBtUlAAF6BtWbAABKBtYhAAF-AABmBtblAAF6BtdbAABKBtfhAAF-AABmBt4hBtpJBtkBAAAABtmZAACaBtojAAByAAEMBtxjBtsZAAB6BtubAABKBtwlAABoAAEwBt3ZBt0bAABKBt2lAABoAAEwAAEMAAESBu_BBuOJBt9XAADsBuHnBuAbAAD6BuClAAHoBuEZAABUBuGhAAHOAABmBuJbAAD6BuNlBuMhAABoAAESAAEwBueXBuZjBuSlAAHgBuUZAABUBuWbAAA4BuYnAAF2AAEwBubZAABUBudnAAHiAAEMBu2jBurbBuiTAAEUBuknAAEWBumZAABUBuqRBupVAADIAAE0AAEGBuzlBuunAAF2BuwTAAC6BuyhAABoAAESBu1nAAF2AAEwBu4ZAABUBu-nBu7bAAEWBu9lAAHoAACsAAEMBvnbBvCXAAA4BvQZBvFTAAEUBvHnAAEWBvPhBvKjAADKBvMJAAAWBvOlAABoAABkAAESBvYlBvTTAAEUBvVnAAEWBvXhAABoAAESBvmhBvljBviRBvdTAABCBvfVAADIBvhJAAByAAE0BvkTAAEUAAEGAABkAAB2Bv9lBv2jBv1ZBvsXAAE6BvuJAACgBvwhAABoBvyTAAGyBv0nAAHoAAESAABIBv6XBv5nAAHiAAFgBv8hAABoAACIBwRZBwGXBwBJAAAUBwFjBwEnAAHiAAEwAABkBwQhBwPjBwKJAAByBwMTAAG0BwOnAAHmAAEwAABkAABmAABIByeJBw_ZBwWXAAAUBwYBAABUBwsbBwbTAAFEBwhlBwehAAC2BwgnAAHEAAESBwjnAAHEBwrhBwqRBwnDAABKBwpjAAByAABkAAEGAAESBw4lBwvTAAFEBwxnAAHEBw3hBw2RBw1VAABaAAIIAAEGAAESBw-hBw7TAAFEBw9nAAHEAAEwAABmBxNBBxCXAADsBxIhBxFjAAByBxHnAAHOAAEMBxMjBxLnAAF2AAESAAA2ByHlBxgXBxXDBxSbAABKBxUjAAIWBxWnAAF6AAEMBxfbBxajAAGOBxcTAAFiBxenAAHiAAEMAABIBxsDBxphBxkbAABKBxmjAAByBxonAAF6AAEMBxrnAAF6AAESBx6jBx5bBxwhAAByBxyTAAGgBx4RBx3VBx2nAABGAAESAAGeAAEGAABIByGbByFhBx-TAAH6ByERByDVByCnAABGAAEMAAGeAAEGAAA2AABIByTDByKbAABKBySjByPXByOnAAHiAAEwByRhAAByAABmAACsBydjByWhAAByBycXBybVByanAAHiAAEYAAGeAAB2AABkBzGZByzjByiBAABUByyDByllAADEBynbAABKByrXByqnAAHiAAEwByxhByuTAAG0BywnAAHmAAEwAABmAAAABy5bBy2DAABKBy4BAABUAAAABzFpBy-XBy9nAAHiAAFwBzElBzBDAAF4BzDBAABUAAAAAACgAAEqBzklBzjbBzKDAABKBzOjBzNBAADuAAAABzYXBzXVBzSRAABOBzUTAAFiBzWhAABmAAFsAAE0BzihBzhVBzgpBzdRAAHuBzfTAAH6AAEGAAEKAAE0AAA2AAAWBz2jBz1bBzuXBzpDAABKBztBBzsnAAF2AAHWAAAABz0pBzxBAAF0BzzDAABKAAAAAAGcAAAWAACgB3vLB1eJB0PBB0GnBz9DAAAABz_ZAABUB0BjAAF2B0DVAABEB0FpAAEOAAEKB0IZAABUB0OjB0LlAACgB0NbAAD6AAEwAAEMB03DB0anB0TZAACaB0VlAAF6B0XbAABKB0ZpAAEIAAE4B0cZAACaB02jB0nXB0ghAACAB0mVB0jbAABKB0lpAAGAAAEiAAEkB01hB0uTB0rbAABKB0tlAACgAAEwB00RB0xlAACgB0zbAABKAAEwAAEGAAESAAEMB1DZB06bAAAWB1AlB09jAACgB0_nAAHEAAFgB1CnAAHEAAEwB1LlB1GjAACgB1KbB1JnAAEWAAEMAABIB1dbB1YhB1XjB1QXAAD4B1STAAEUB1WRB1VnAAEWAAEYAAEGAABkB1cXB1bnAAEWAAEYAAB2AABIB2yZB1hBAABUB19DB1qnB1llAAF6B1nbAABKB1ppAAEIAAE4B12XB1tbAABKB11lB1whAADAB10VB1zjAADEAAByAAEkAAEwB18jB15lAADEB17bAABKAAEwAAEyB2ZbB2KXB2FhB2ClAABmB2EjAAA2AABkB2JjB2IlAACsAACQAAByB2WjB2NlAACsB2VhB2QTAAEUB2URB2TnAAEWAAHqAAEGAACQB2YnAAEWAAEyB2xXB2kjB2dhAAA2B2jVB2ilB2hnAAHoAAHyAACQAAFWB2whB2vVB2upB2pRAABOB2tlB2sTAAFKAAFUAABkAAEqAAFWAAByAADyB3YjB3XXB3MhB2_DB24lAADAB26bAABKB2-VB29nAABMAAEwAAE0B3BBAAD0B3LbB3ElAABmB3KVB3HRAABOB3JTAAEUAAE2AAE0AABIB3WnB3VpB3QDAAEIB3SBAAF0B3UbAAEWAABIAAEiAAHSAAAUB3uhB3tXB3gbB3dDAABKB3fnAAEWAAEMB3slB3jDAADAB3rVB3qpB3nRAABOB3pTAAFKAAE2AAEKAAE0AACsAAAUAAByB5fZB42bB4TXB30BAABUB32DAABKB4SJB4FhB36TAAFEB38lAABmB4ARB3_jAAA2AABkB4EVB4DjAAA2AABkAAAIB4RlB4ITAAFEB4MRB4LjAACsAABiB4QVB4PjAACsAABiAAAIAABoAAAAB4rlB4WjAACsB4kJB4ZDAABKB4bBAABUB4jhB4eTAAFEB4iRB4hnAAHEAAGMAAEGAABiB4qpB4nDAABKB4pBAABUAAAAAAEqB41pB4uBAABUB4yJB4xnAAHEAAHaB40DAABKAAAAAAGcB5eXB5RhB46BAABUB5KJB49TAAFEB5JRB5ElB5BDAADAB5DVAABOAAIIB5IpB5HVAABOAAIIAAE4AAIQB5MjAAA2B5QDB5PlAADAAACgAAAAB5dpB5UBAABUB5YJB5XnAAHEAAGIB5cDB5blAAF4AABoAAAAAAEiAAA4B7DJB6WbB5jDAABKB53BB5qjB5nlAADuB5ppAAF0AAGcB5wVB5vpB5unAABEAAEMAAEKB52hB51lB50XAABmAAA-AAG6AAHCB6HhB6GXB57lAABmB6FjB6EVB6DpB6ARAABOB6CTAAE-AAGiAAEgAAGeAABkAABuB6VlB6UjB6TVB6SXB6RpB6ORAABOB6QTAAGgAAGiAAEiAABuAAGeAABiAABoB62hB6nlB6mVB6hBB6gXB6djAAD0B6fnAABEAAEMAAA4B6lDB6kXAADAAAA4AABIAAIIB61jB60XB6rBAAD0B6zVB6ypB6vRAABOB6xTAAE-AAIQAAE4AAIIAAA4AACsB7CpB7BjB7AnB67BAAEOB6_DB6-lAAF4AABoAABIAAGIAADKAAEiB7XjB7MlB7LbB7IDAABKB7KBAADuAAAAAAAWB7WhB7VXB7UbB7RBAAD0B7TDAABKAAAAAAAWAAAUAABoB7flB7ehB7dXB7cbAABmAAAWAAAUAAByAACgB-qHB9ZLB8uJB75DB7mBAAAAB7oXAADCB7whB7rjAAByB7tZAACaB7vpAAF8AAEKB74pB73VB70ZAACaB72jAAGAAAA2AAAKAAEQB8LBB78XAADsB8EhB7_lAABoB8BbAAD6B8DpAAHQAAE4B8KpB8HjAAF0B8JZAABUAAA2AAEQB8bZB8ObAAAWB8QXAAAUB8WhB8TjAAByB8VlAABoAABkB8ajB8ZlAACgAABmAACIB8llB8ejAACgB8kbB8hXAAA4B8jhAABoAAA2AABIB8tbB8sjB8pXAAA4B8rhAAByAAB2AABkAABIB9YZB8_DB8yXAADCB84hB81jAAB6B83pAAF8AAEqB8-pB87lAAF4B89bAABKAABmAAEQB9BBAABUB9XbB9EXAAA4B9OhB9NVB9IRAADIB9KjAADKB9MlAABoAABkAAAKB9WVB9VjB9SRAADIB9UlAACsAADMAABsAAAKAABYAABwB-bJB98lB9pBB9eXAADsB9ihB9hbAADmAAAgB9mjB9lbAADuAAAgB9oZAABUAAA2B9tDB9sbAABKAAAgB97ZB96bB9xXAAAUB9zhAAC2B95VB92RAABaB94jAACsAACwAAAKAAAgAADoB-QZB9_XAAAUB-PbB-OhB-DBAABUB-NVB-GRAABaB-MpB-JDAABKB-LjAAByAABkAAGcAAAKAACuAAAgB-ajB-VBB-UpAAF0AAGcB-ZDB-YbAABKAAAgAADoAACMB-pZB-obB-jlB-gDAABKB-iBAABUAAAAB-lBAABUB-nDAABKAAAAAAAgAABwCBAVCA_XB_wZB_HbB-wBAABUB-yDAABKB-4hB-1lAABmB-3jAAA2AABkB_GpB_BLB-8JAAAWB_AjB-_lAACsAACQAAByB_FlB_EjAACsAABiAABoAAEiB_JBAABUB_dlB_QDB_NpAAF4B_PhAADAAAEiB_WhB_VJB_ULAACWAAAgAABYB_cjB_bLB_aJAACgAABYAAAgAACyB_vLB_upB_pDB_iJAACaB_ohB_lRAABOB_njAAA2AABqAAB4B_thB_sjAAA2AABkAAB4AAE4AAAgCAebB_zDAABKCARhB_2lAABmCAKpCABBB_6jAAD0CAALB_9RAABOB__JAAD6AABwAACMCAJLCAERAABOCAIJCAHjAAD4AABkAABwAADoCAQLCAPjCAOBAAD0AAEgAAEKAAGcCAdjCAWBCAVpAAF0AAEiCAcLCAbJCAalAACgAAECAABwAADoAAEECAylCAljCAkLCAjJAACgAABwAAAgCAxhCAwpCApDAADACAvBCAuJCAtLAAEAAAAgAABwAABIAAEKAAEECA-jCA9LCA8pCA3BAAF0CA7DCA6JAAGAAABwAABIAAE4AAAgAACsAAAyAAAKCV5NCKMHCE3LCBybCBHdAAAgCBJXAAA4CBbZCBMJAAAWCBOTAAEUCBQnAAEWCBahCBTjAADKCBZBCBWDAABICBYlAABoAADqAAAGAAESCBdTAAEUCBvjCBqBCBnhCBiJAAByCBmRCBlVAADIAAE0AAEGCBpnAAEWAAESCBuRCBtVAADIAAE8AAEGCBxnAAEWAAEMCCuXCB1dAAAyCCNZCB4JAAAUCCClCB7jAAE6CCBBCB-DAABuCCApAAHkAAEqAAAGCCGDCCFBAABuAAAGCCMjCCLpCCKnAAHiAAEwAAE4AADqCCZlCCWjCCRJAACgCCVDCCUBAABkAAAGAACqCCYpAAHkAAEKCCnDCCmjCChBCCehAABiCCgnAAHiAAEwCClVCCknAAHiAAEwAAE8AACsCCtBCCspCCrnAAHiAAEwAAE4AABICD6ZCDBdCCyJAABwCC4jCC1lAACMCC3hAAEEAABmCC8DCC7BAADoAAAGCDAlCC_hAABoAACKAADqCDZlCDIJCDFhAABoCDHnAAHEAAESCDQDCDPBCDMhAABoCDOnAAGYAAESAAAGCDShAABoCDYjCDXVCDWnAAHoAAESAAFOAACKCDlDCDeJCDdnAAHEAAEwCDkhCDjBCDinAAGYAAEwAAAGAABmCD5pCDuJCDrRCDqnAAHEAAEwCDtnAAHEAAEwCD4VCD3hCD2jCDzRAAHuCD1TAAG0AAEGAADqAABmAAFOAAE4CEODCEJjCEClCD_BAABkCEBJAACgAAAGCEIhCEFBAABiCEHJAAByAAAGAABmCENlCEMhAABoAAA2AACsCEclCEbJCESjAACgCEWdCEVhAABoAAA2CEaBCEZhAABoAAA2AABIAACqCE2BCEpdCEoJCEnhCEkRCEjjAAByAACsCEmjAAByAACsAABmAACqCE1pCE0hCEzVCEuRAAHuCEyjCExJAAByAACqAACsAAFOAABmAAE4AABICHpJCFoZCE7dAABwCE9XAAAUCFNbCFATAAFECFKhCFDlAAC2CFJDCFGBAABICFIjAAByAAC-AAAQCFMnAAHEAAESCFnDCFchCFRTAAFECFXlCFWRCFVVAABaAAIIAAEGCFbVCFaRAABaAAEGAAIICFmlCFjRCFgTAABCCFiVAABaAAIICFlTAAFEAAEGAABmAAAQCGeXCFrdAAAyCGLbCF8jCFvlAAGOCF7DCFyBAADyCF0TAAFiCF6VCF3RAABOCF5hAAByAAGqAAE8AAAQCGABCF_DAADyAAAQCGKlCGJVCGERAABOCGGTAAFiCGIhAABmAAFsAAE8AAC-CGdDCGWjCGRlCGQBAABkAADUCGVVCGUnAAHiAAEwAAIICGclCGbBCGanAAHiAAEMAADUAACsAAAQCHEBCHDDCGybCGjdAABYCGrhCGmjAAByCGoTAAG8CGqnAAIUAAEMCGxjCGuTAAG8CGwnAAIUAAESAAA2CG4lCG1hAACQCG3jAABkAAA2CG-dCG9hCG8jAAByAACsAABmCHCjCHBhAAByAABmAACsAAAQCHobCHjlCHMdCHJjAABqCHLhAAB4AAA2CHYjCHPTAAGgCHXRCHWVCHThAAByCHVnAABGAAESAAE8AAEGCHihCHhVCHgpCHdRAAHuCHfTAAH6AAEGAAEKAAE8AAA2CHnjCHmhAAByAAFaAAC-AADUCJJjCIcZCH3dCHuhAAEECH0lCHzDCHyBAABkAAAGAAAQCH2pAAEKAAGcCIbDCIChCIBBCH8lAABkCH-bAABICIAnAAHmAAEwAAAGCIKlCIHXCIGBAABkAAAGCIJBAABkAAAGCIUXCITBCIObAABICISVCIRnAAHiAAEwAAIIAAAGCIapCIZbCIYBAABIAAAGAABmAAEQAAAQCJIBCJHbCIqlCIjdCIiDAABkAAAQCInXCImDAABkAAAQCIpDAABkAAAQCI2XCItdAAAyCI1pCI0VCIxRAABOCIznAAHiAAHWAAE0AAGcCJGDCI7dCI6hAACyAACWCJFhCI-TAAIOCJEpCJDRCJCVAAHuAAE0AAEGAAGcAACWAAAQAAAWAAAGCKLlCJsbCJRdCJOXAAAyCJQpAAE4AAEqCJbXCJaBCJZDCJWZAABICJYnAAHiAAEMAAAQAAAGCJhZCJgDCJfBAABIAAAGAAAQCJrpCJqVCJphCJmRAAHuCJoTAAH6AAEGAAA2AAE0AAEKCKKDCJ3dCJwXAAAyCJ2BCJ1ZCJ0hAAECAAD4AAAWAAAGCKJZCJ8XCJ7nAAHiAAFwCKIhCKHpCKGVCKBRAAHuCKFBCKETAAGUAAEGAAAGAAIIAAEqAAD4AAAWAAAQAACgCReLCNfJCLGbCKRZAAAWCKTdAAAgCKpBCKmjCKXDAAAACKZlAACgCKlhCKcXAAD4CKeTAAEUCKkRCKjVCKipAAHuAAF4AAA-AAEGAADaCKonAAEWAAEMCLFXCK4jCKtlAACgCKvhAAD4CK3VCK2DCKzRAABOCK1TAAEUAAFAAADaAAE8CLEhCK7lAABmCLDpCLCVCK_RAABOCLBnAAEWAAEMAAE8AAEKAACkAAAYCL-ZCLJdAABwCLvlCLcXCLNhAACWCLPnAAHECLbVCLSjAACgCLaBCLVRAABOCLXDAAAACLZTAAFEAAFMAACkAAEkCLuDCLfnAAHECLthCLiTAAFECLsRCLlBAAAACLrVCLojAACgCLqpAAHuAAF0AAA-AAEGAAESAADeCLzDCLynAAHEAAEwCL9pCL8XCL7VCL4RAABOCL6TAAFEAAFMAAFOAADeAAE4CM2lCMxXCMahCMDdAACuCMFjAACgCMRBCMIDAAAACMQVCMPpCMMRAABOCMOTAAFKAAFMAAEKAAFOCMZpCMYVCMVRAABOCMXTAAFKAAFAAAE8AAEKCMcjAACgCModCMnBCMiRCMhDAAAAAADgCMmVCMlDAAAAAADgAAAMAACkCMwVCMvpCMuBCMtDAAAAAADgAACkAAEKAAHCCM1BCM0DAAAAAADeAAAYCNIDCM5BAAAACNHjCNGXCNFhCM-dAABsCNEVCNBRAABOCNDTAAE-AAFAAAE8AADkAAAYAACsCNeBCNdXCNQdCNPhCNOjAABsAACsAADaCNcpCNbVCNahCNVRAABOCNZjCNYTAAE-AAFMAACsAADaAAFOAAE4AADeAABICOTdCNibAAAgCOGXCNxhCNmlAACuCNujCNpZAAA2CNtDCNsBAACwAAAGAACqCNwpAAEQAAEqCOFjCN4ZCN1lAACMCN3pAAEKAAEiCOElCODBCN-RCN9DAABkAACqCOCVCOBDAABkAACqAAAMAAAGAAC2AAByCOSZCONjCOMDCOLBAADoAAAGAADeCORDCOQBAADoAAAGAADeAAAUCQrXCP4hCO9bCOYlAABmCOqjCOpBCOcDAACICOiRCOfVAABOCOhZAAA2AAE0COkTAAEUCOoVCOnZAAA2AAE2AAAIAAAGCO8BCO3VCO2pCOvRAABOCO1DCOyZAABICO0TAAEUAAE2AADqAAEqCO7ZCO6DAABIAADqAAE0AAAGCPpDCPMjCPLBCPClAABkCPEZAAA2CPKVCPHRAABOCPJTAAFCAAE2AAE0AAAGCPgVCPfpCPQRAABOCPYlCPXBCPUZAAB2CPWTAAFKAAE2AAAGCPeZCPdBCPcnAAGYAAEwAAAGAACsAAEqCPoZCPnBCPklAAB2CPmnAAGYAAEsAAAGAAE0CP3VCP2pCPtRAABOCP1ZCPylCPxTAAFKAAFMCP0jAAA2AADqAACqAAIEAAFOCQaZCQZBCQGDCP9nAAGYCQFVCQAbAABICQEjCQDlAABkAAEwAAByAAEkCQYlCQTVCQSjCQLbAACsCQRpCQORAABOCQQTAAGyAAFMAAEiAAByCQXbCQWjAACsAAByAAFOAADaAAAGCQqjCQpBCQoVCQnpCQibCQhnAAEWAAHSCQmlCQlDAABkAACqAAC2AAEiAAE0AAAGAAByCRdZCREbCQ_jCQ-BCQxlAACsCQzDAABICQ9hCQ2TAAEUCQ8RCQ7VCQ6pAAHuAAF4AAA-AAEGAADaAAAGCRDpCRCnAAEWAAEyAAEqCRcDCRVjCRKlCRJBAABkAAAGCRUhCRTVCRSpCRRBCRQnAAGYAAEwAAAGAAE4AAA-AABmCRbpCRanCRZBAAGYAAAGAAEyAAEqAADeAAAUCUsJCSlZCRidAABwCSObCSFhCRuXCRtDCRoBAABICRqjAAA2CRslAABmAAC-AAAQCSEDCRxBAABICR9lCR0TAAFECR8RCR7VCR4jAACsCR6pAAHuAAF0AAA-AAEGCSDpCSCVCSBnAAHEAAHaAAA-AAGcAAAQCSNlCSMDCSJBAABICSLjAACsAACkAAAQAABoCSkXCSdhCScDCSTTAAFECSbRCSYlCSXVAABOAAIICSaVAABOAAIIAAIQAAAQCSjpCSiVCShnAAHEAAGIAAIIAAEiAAA4CUrDCUABCTXbCSqdAABYCTKhCS5XCSujAACICSwlAABmCS4VCS3pCS0RAABOCS2TAAG8AAG-AAEKAAG6CTDlCS8TAAG8CTCRCS_jAABkCTBnAAIUAAEMAAEGCTJpCTIVCTHnAAIUAAHaAAA-AAGcCTOjCTNlAABkAABoCTWVCTVXCTUpCTTnAAIUAAEMAAEKAAA2AAHCCT1hCT0XCTfdCTclAADMCTejAABsAACsCTplCToVCTjjAABkCTlRAABOCTnnAAH4AAEMAAIICTzjCTyVCTxpCTuRAABOCTwTAAE-AAIQAAE4AAIIAACsAAA4CT7dCT6lCT5jAABkAADKAABoCT_lCT-jAABkAADKAABoCUqXCUbhCUIdCUFjAABsCUHpAAEQAAF0CUQjCUPVCUMRAABOCUOTAAE-AAFAAAE8CUalCUZVCUYpCUVRAABOCUXbAABmAADUAAEKAAE8AAC-CUpjCUobCUnlCUgdAABqCUmVCUjRAABOCUlTAAGgAAFAAAE8AABoAADUAACkAAAYAAAQCV4BCV3DCVUjCVBZCUylAABkCU6dCU5hCU2XAAA2CU4bAABIAAA4AABoCU8bAABICVAXCU_hAAA2AABoAAA4CVLdCVKbCVFlAABkCVJhCVIXAACIAAAUAABoAAAWCVNlAABkCVThCVSXCVRbAACIAAAWAAAUAABoCVmZCVllCVedCVdhCVaXAAB2CVcbAABIAAA4AAByCVgbAABICVkXCVjhAAB2AAByAAA4AACgCVudCVthCVsXCVrpAAEQAAEqAAAUAAByCV2hCV1lCV0XCVzbAABmAAAWAAAUAACgAAByAAAQAAAGChhdCeqpCaBHCXwLCWXXCWAlAAHeCWIJCWDjAAGKCWFZAAAUCWHbAAA4AACsCWKbAAA4CWWBCWRZCWODAABuCWQjAAEKAADqCWVDCWUjAAHcAACsAACqAAAGCWzbCWkZCWbJAAAWCWdjAAEKCWjBCWgDAABICWilAAE4AADqAAAGCWmhAAGGCWqJCWpjAAFuAAA2CWyBCWxjCWuDAAFeCWwlAAE4AAFyAAA2AAAGCXPZCW6JCW3hAAHUCW5lAAHYAABmCXOBCXBDCW-hAAGSCXAlAAEgAABmCXDjAAEKCXJVCXIhCXHlAABoAADqAACKCXNhCXMlAABoAADqAACKAAAGCXbJCXWhCXTjAAByCXVlAABoAACsCXajCXZlAACgAABmAAA2CXvDCXuBCXphCXgjAABiCXkVCXjlAABoAACsCXoTCXnlAABoAACsAAAECXtjCXslAABkAABmAAA2AAAGAACqCZwJCYZZCX0hAAHUCX2jAAEKCYGlCYFDCX6BAAEgCYARCX9TAABWCX_VAABaAAAECYCbAAE4CYEXAAAUAAISAAAQCYSVCYJRAABaCYRBCYQDCYNXAAAUCYPbAABIAABmAAAQAAC-CYYDCYXRCYWTAABWAAAEAAGaAAAQCY3XCYcjAAGKCYklCYfbAAE4CYjDCYiBAAHsAADUAAAQCY2BCYtVCYoRAABOCYsDCYrbAADyAACsAAAQCY1nCYwhAAEQCY0DCYzbAADyAACsAAAQAAEaAAC-CZRbCY6lAAE4CZEBCZDDCY-jAAFeCZChCZBnAAHyAAHoAAA2AAAQCZQhCZJVCZIjAAByAAC-CZPDCZORCZNjAAByAAC-AADQAAAQAAFaCZvBCZiVCZbhCZaDCZXlAACQCZZjAAByAACsAAAQCZhlCZgDCZfjAABkAAA2AAAQAABmCZuDCZplCZmhAACQCZojAABkAAA2CZthCZsjAAByAACsAABmAAAQAADUCaABCZ_DCZ4lCZ1ZAAEgCZ3bAAE4AAAWCZ-jCZ7ZAAEKCZ9bAAFeAAAWAACgAAAQAAAGCcRVCbKXCaFhAAEQCatlCaYjCaJZAAEKCaLbAAE4CaTBCaODAABkCaSJCaRLAACgAAAQAACqCaXJCaWLAACgAADUAAAGCasBCabbAAE4CalZCaeDAAEgCagRAABOCakJCajLAAHYAAAQAAByCarDCaqJCapLAAAAAADKAAByAADgAACkCbBjCbALCaxZAAEKCa5bCa0JAAFuCa4BCa3DAAFeAADaAAAGCa_BCa-DCa9JAAAAAAC2AADaAADkAABoCbJLCbIJCbHBCbGDAAAAAADaAACkAAByAABoCb0ZCbNjAAEKCbblCbQbAAE4CbaDCbTBAAEgCbZhCbYJCbXLAAHYAAA4AAAGAACkAADeCbrLCbkJCbfbAAAWCbjBCbiDAAAAAADeAAH2CbqDCbpBCbobAABIAAGOAAAGAADqCbzhCbyBCbxDCbwbAABIAAA4AAAQAAC-AABoCcIbCb3lAAE4CcHBCcAjCb7DAAFeCb_LCb-JAAFuAAAUAAAQCcGJCcFLCcEDAAAAAAHwAAE6AAAUAAAYCcQBCcPJCcOLCcNDAAAAAADeAAA4AAAUAAAYCepnCdSZCcVjAAEKCctlCcYbAAEwCckDCcbBAAEYCcjJCceLAAHWCciXCchhAAEQAACkAAA4AAAGCcsXCcrLCcoJAAHWCcqhAAEQAAByAAAQAADeCdJhCcwXAAEQCdCDCc5BCc0bAABICc4LCc3JAAAAAAGOAAA4CdBJCdALCc_RCc-bAAAWAAH2AAAMAAC-AAAGCdILCdHbCdGJAAAWAADqAADeAAAQCdRLCdQJCdPDCdOBAAAAAACkAADaAAByAABoCeOXCdVhAAEQCdrbCdYlAAEwCdqLCdjJCdcjAAFuCdiRCdhBCdgDAAAAAADaAACkAAAMCdpBCdoDCdnjAAFeAAByAADaAAAGAABoCeDDCd6BCd5RCd0JCdxLAAAACdzTAAEGAAAECd4jCd3lAABkAAC2AAByAAAMCeCTCeBLCeAJCd_RAAEGAAAMAAAGAADUAAAECeNLCeMJCeLTCeKjCeJlAACgAADaAADgAAAEAACqAAAQCeoBCehbCeSlAAEwCeaDCeVjAAFeCeZJCeYLAAAAAAE6AAAUCegLCefJCeejAAFuAAHwAAAUAAAQCenDCemJCelLAAAAAAA4AAAUAADeAAAYAAEaChgnCgvHCf-LCfdJCe4ZCexbAAAWCezXAAAUCe1lAAHWCe3hAAHSAABmCfCbCe7XAAA4Ce9jAAFwCfBBCfAhAAGIAAA2AAF0CfIXCfFjAAEyCfHlAAHaAACsCfSBCfPlCfMhAABoCfOjAACgAAA2CfRDAAAAAAF4CfcjCfbTCfWlAACgCfaDCfZhAAByAABmAABIAAEcAAF0Cf9jCfubCfhXAAA4CfjZAAEMCftTCfmRAADGCfsBCfpDAAFgCfrlAAEwAAF4AAAGAAEcCfwZAAEMCf8DCf7BCf0XAAGMCf6TCf3hAABiCf5lAABkAABmAAEcAAAGAACqAAEqCgmJCgPZCgCjAAEMCgOlCgNTCgGRAABWCgIhAAHSCgMBCgLDAAEYAAAQAAF0AAEcAAGcCgllCgYXCgTbAAEwCgXBCgWDAAHqAAAQAADUCggBCgfDCgchAACQCgejAABkAAA2AAAQCgkTCgjbAAEwAADUAAEcAAGcCgulCgtBCgsDCgrjAABkAAEqAAAQAAAGAAGcChfhCgyXAAESCheTChFjCg2ZAAEMChEBCg_DCg6bAAFgCg-LCg9JAAAAAAAUAAA4ChDbChClAAEwAAF4AADeAAAYChVlChUBChRDChKZAAEYChQJChNLAAAAChPbAAEwAAA4AAAUChTbAAEwAADeAAF0ChdDChcBChbJChaLAAAAAAGcAAEqAAF0AAF4AAEcAAEiAAEeCoXVCmipCkzZCjWbCifXCh2HChpLAAA4ChrJAAAUChxlChwBChvDAABIAAAQAAAGCh1BCh0DAABIAAAQAAAGCiKhCh5lAABmCh7RAABOCh9jAAA2CiFLCiAJAAAWCiEBCiDDAABIAADqAAAGCiJBCiIDAABIAAAQAAC-CiWlCiNjAACsCiVBCiQDAABICiUJCiTLAAAWAAAQAAByAACkCieLCiZJAAAWCidBCicDAABIAADaAAAGAABoCjVHCi6LCijJAAAWCivhCimRAADICiojAADKCiuBCirDAABICitlAABoAADqAAAGCi5BCiyDAABICi0RAADICi4jCi3lAACsAADYAABsAAAGCjMhCjHJCi-RAABaCjAlAAC2CjGDCjDBAABICjFjAAByAAC-AAAQCjLBCjKDAABIAAAQAAAGCjUlCjPjAACsCjTBCjSDAABIAAAQAACoAACuAAAyCkEXCkDLCjiHCjbJAAAUCjdlAAHkCjhBCjgDAABuAABeAAAGCj0hCjlRAABOCjzDCjslCjpBAAB2CjrJAACWAAAGCjujAAA2CjyBCjxJAAAAAABqAACYAABeCkCDCkBlCj8BCj5JAAAACj7jAABkAAByCkAJCj_jAACgAACkAAAGAAB4AABeAAAgCkyHCkfhCkeLCkTJCkKRAABaCkMlAABoCkSDCkPBAAAACkRjAAByAACYAABeCkdBCkcDCkXRAABgCkZlAABoCkbjAABiAABqAABeAAAGAAAgCkxlCkwDCkrJCkqLCklBAAAACknRAABaCkpjAACgAACoAAAgCkvjCkuBAABkAAAGAABsAABeAABmAAAyCmhBCmgJClvLClaHClJjCk6hAAByClCXCk9bAAA4Ck_lAACgClBDAAAAAABeClElAACgClIbClHDAAAAAADYAABmClPXClMbAAA4ClOlAAHkAACsClZhClSlAABoClYbClVRAADIClXDAAAAAAD8AACsAAA2ClcDAAAACluXClljClkbClhhAAD4CljlAACgAADaAABeClthCloRAABOClsbClrlAABmAAD8AABeAAEEAAAyCmJlCmIbCl9XCl0hAABmCl4jCl3DAABkAAAQCl8HCl7DAADyAAAQAAEECmDhCmCHCmBDAACQAAAQAAAyCmHjCmGDAABkAAAQAAA2AAAgCmfjCmWhCmVbCmOHAAByCmUXCmRRAABOCmTDAACIAAAQAAAyAAAgCmeXCmdbCmcHCmbDAADyAAAQAABoAAAgAACuAACMAABwAACECnsbCnHZCm6HCmvLCmoJAAAWCmqXAAA4CmuhCmtjAADKAAEqAAEQCm5lCm2JCmzXAAAUCm1hAAC2AAEQCm4jAACsAAEqAAGcCnGXCnFhCm-lAABmCnELCnBJAAAWCnDjAAA2AAEqAAGcAAEiAAAyCnZXCnYjCnRLCnMHAAA4CnQJCnPhAAD4AAEiAABwCnXlCnWBCnVDAABkAAAQAACEAAGcAAEKCnrHCnqjCnjLCniBCnhhCngJAAByAABwAAEQAACECnplCnoBCnnDAABkAAAQAACEAAGcAAEKAAAyCoWDCoVlCoCHCn9JCn4ZCnzXAAAUCn3hCn2LAABoAAAgAAEQCn8BCn7jAABkAAEKAACECoBjCoABAABkAAAGAAEqCoUXCoNZCoMhCoHjAAA2CoLJCoKLAACWAAAgAAEqAAEiCoTJCoSjCoRLAACgAAAgAAEKAABwAAAyAAE4AABeAAAKC7SNCzrHCuYLCrnJCpYdCofZAABwCohbAAAgCojXAAAyCpTFCo8lCo1BCooDAAAACowVCornAABECotjAACgCovhAABoAAA2CoyhAABoCo0jAACgAAA2Co7DCo4jAACgCo6hAABoAAA2AABICpMDCpHVCpGjCpBBAAAACpDnAABMCpFhAAByAABmAACsCpLhCpKjAAByAACsAABmCpSBCpRhCpQjAAByAACsAABmAABICpXBCpWDAAAAAABKAABUCq6FCpnlCpchAABoCpkXCpfZAAAUCphjAACgCpjnAAHoAAEMCpmnAAHoAAESCqLDCqGbCprXAAA4Cp3VCpunAABMCp2hCpxBAAAACpzZAAAWCp1jAAByAAEMAAESCp_pCp6BAAAACp8hAAF8Cp-nAAEIAAESCqFhCqCZAAAWCqEjAAByAAEKAAEQCqKpCqJnAAEIAAEwAAE4CqnBCqYXCqPZAAAUCqVjCqSpAAF0CqUbAAA4AAE4CqXbAAA4AACsCqihCqbpAAHQCqhbCqeZAAAWCqgjAAByAAEKAAE4CqmnCqlpAAEOAAEQAAESCqxZCqqbAAAWCqsXAAAUCqwhCqvjAAByAABkAABmCq5jCq4bCq1XAAA4Cq3hAAByAAB2AABIAABkCrQbCq9ZAAAWCrPBCrAXAAA4CrIhCrDjAAByCrFlAABoCrHDAAAAAADECrOjCrLlAACgCrNDAAAAAADAAAA2AAA0CrmDCrTBAAAACrdjCrcZCrXlAACgCrZXAAAUCrbhAAByAABmAAA0CrlZCrklCrhXAAAUCrjhAABoAACmAACcAAA0AAAsCsLdCrqbAAAgCr-jCr9ZCruXAAAyCr2DCrxBAADoCrzlAACMCr1hAAEEAABmCr8FCr5lAACMCr7hAAEEAABmAABKAACUCsKlCsBXAAAyCsFDCsEhAABoAACCCsJFCsIhAABoAACCAABKAADwCuXZCtojCszbCsQXAAA4CsShAADKCsUlAACsCssDCsjRCsgFCsZVAABQCsfpCscBAABICsenAAEIAAESAAEQCsiBAABIAAAGCsrVCsoFCsnnAABMAAESCsqBAABIAAAGAABOCsyFCsxBCswpAAF0AAEQAAICAADACtRDCs8lCs3XAAE6Cs5hAABoCs7nAAHoAAESCtIXCs_BAABuCtHFCtGnCtDVAABMCtFpAAEIAAE4AAEwAAAGCtQhCtNFCtMpAAF8AAE4CtPBAABiAAAGAABmCtnFCtaXCtZBCtWlAAE6CtYpAAF0AAE4AACOCtilCthBCtehAABoCtgnAAHoAAESAACOCtmBCtlpAAF0AAE4AACOAAAsCuCFCuBnCtuDCttpAAEIAAEqCtwlAAHoCuAbCtzXAAA4Ct_hCt6RCt5pCt4BAAFSAABkAAEqCt-BCt9pAAFSAAEqAABkAACCAADwAAEuCuQbCuFXAAA4CuPhCuOnCuJlAABoCuNBCuMDAABIAADqAAAGAAEuAACCCuWDCuVlCuUnAAHoAAEuAADwAAAsAACUCx-JCvPdCucXAAAyCvObCu5lCugZAABwCuqBCujDAABYCupFCumjAABqCuohAAB4AAA2AAAQCu4FCu3DCuupAAE4CuwhAAB4CuyVAAFOCu2RCu1jAABqAAA2AABOAAB0AABUCu7ZAABwCvFBCu-DAABYCvEFCvDhCvCpAAHQAAGcAAD-AAAQCvNFCvMDCvLhCvKpAAIEAAGcAAD-AAB0AABUAACSCx9bCwUZCvTXAAAUCvzhCvWlAAC2CvsFCvrpCvaBAAHQCvkRCvjnCveDAAG4CvgVAABGCvijAAByAABkAAGoCvmjAAByCvqDCvpnAAG4AAGoAABkAAGcCvyDCvvBAABICvxjAAByAAC-AAAQCwTlCv2jAACsCwMBCwDRCwCnCv_FCv8VAABECv-pAAEOAAEQCwBDAABIAAAQAAESCwLVCwIFCwHnAABEAAESCwKDAABIAAAQAABOCwSFCwRDCwQpAAF4AAEQAAIGAACmAAD-CxGBCwtjCwilCwZXAAGOCwbhAAByCwhpCweFAAF0CwgDAABkAAAQAAEQCwkhAAByCwsXCwpFCwopAAF0AAGcCwrDAADyAAAQAAD-CxFlCw4XCwxDAADyCw3FCw2nCw1pAAEOAAEKAAEMAAAQCxEhCxDpCw8FAAHQCxARCw_DAACQAAAQCxCDAACQAAAQAAEKAAA2AAHACx8FCxllCxQXCxPDCxMjAAGOCxOpAAF4AAEKAAB0CxehCxdDCxYRCxVjAAByCxXpAAF4AAEKCxajAAByCxcpAAF4AAEKAAB0CxkjCxjDCxipAAF4AAEQAAB0AAA2Cx7jCx6DCxphAAByCx5XCx0RCxtTAABCCxznCxwVAABGCxypAAGmAAGcAAGoCx4pCx3nAAGmAAGoAAGcAAD-AAB0AAHAAAA0AAAeCzqbCyxlCywZCyDjAACsCyrFCyIdCyHpAAE4AAEqCyUXCyPBCyOpCyNnAAFqAAEuAAEqCyTDCySpAAF4AAEqAAAACyqhCyfRCyenCydpCyaBAAIMCycDAAF4AAAAAAEqAAEuCypVCykBCyjTAAIKAAEGCyoDCynpAAF4AAEqAAAAAABOAACCCyvBCyuDAABIAAAQAAAGAACUCzpjCzoZCzjFCy4dCy3pAAEKAAGcCzOXCy9BCy8pAAF0AAGcCzNDCzGRCzBVAAGuCzFpCzEnAAGmAAGoAAGcCzIhAAA2CzMpCzLnAAGmAAGoAAGcAAAACzihCzZRCzYpCzTBAAF0CzXnCzWDAAH-AAAAAAGoAAGcCzhpCzcBAAF0CzgDCzfnAAH-AAGoAAAAAAGcAAD-CznBCzmDAABIAAAQAAAGAACUAACgAACSC4PLC2qJC0FdCzwZAABwCzybAAAgCz6hCz5XCz2lAACuCz4jAABsAACsAADcC0AFCz_lCz-nAAHoAAEmAADiC0ElC0DjAACgAAB8AADiC2FFC1CVC0pnC0KBAABEC0MDAABMC0OlAAHoC0cZC0RbAAAWC0bhC0apC0VRAAHuC0ZXC0YjAAA2AABkAADcAAE4AADiC0ohC0npC0gRAAHuC0mXC0lbC0kjAAD4AABkAABIAADcAAEgAAEoC1BhC0ylC0xXC0uZAACWC0wjAACgAAEMAADcC1AbC01ZAAAWC0_jC06DC05XAAD4AADcC0-BC09XAAD4AADcAAEYAAEMAAEwAAEmC2EXC1zhC1OlC1HjAACgC1JZAACWC1NpC1MnAAHoAAEMAAEKC1ibC1RjAAD4C1TZAAAWC1hRC1aDC1ZpC1YnAAEIAAEMAAEKC1gBC1fnC1epAAEOAAEKAAEMAABkAAAMC1ypC1rjC1mBAAF0C1oDAAGAC1qZAAA2AABIC1xnC1uBAAEOC1wDAAEIAABkAAEwAAE4C2DpC2CnC13lAAHoC17ZC16bAAAWAADiC2BjC1-DAAEIC2ABAAEOAAEoAAB8AAEkAAEiAAA-C2pXC2YZC2JbAAAWC2XDC2QlC2NhAACWC2PnAAHoAAEmC2SBAAAAC2WjC2VhAAA2AADiAACcAAAsC2oBC2bDAAAAC2nbC2ihC2flAABmC2hjAAD4AADEC2mjC2llAACgAADaAAB8AAAsAAA0AADcC4OZC3bjC28dC2vlAACMC2zhC2yXAAA2AADcC23FC22bAAAgAADiC27DC26BAADoAAAGAADaC3aXC2_hAAA2C3LFC3KpC3JnC3EDAAEIC3GBAAF0C3IlAAHoAACQAAEmAAEiC3TbC3SBC3PlAACsC3RDAABIAADaAAAGC3ZDC3YlC3XBAABkAAAGAADiAAAsAADcC4NhC4MXC3jlC3gdAACuC3inAAHoAAEuC4FFC4EbC33VC3uDC3pdAAAgC3rRAAGuC3tTAAACAAAOC32BC3xRAADQC3zdAAAgC31TAAFQAAAOAABkC4DnC36dAAAgC4CRC4BpC3-BAAFSC4ADAAEIAABkAAEqAAAMAAEsAADwC4LbC4KBC4JDAABIAADqAAAGAADwAADcAAByAACUC7RbC5wlC4_ZC4UjAACsC46JC4XdAABwC45XC4ahAABmC40FC4rRC4iDC4fVAAGuC4hpAAF4AAEiC4qBC4lVAADQC4pnC4opAAEOAAEiAAEkAABiC4zVC4yTC4vBAABAC4xDAAG2AABiAAAOAAAMC44DC43BAABIAACkAAAQAADcC4-hC49XAABmAADcAAByC5vJC5cBC5NdC5EDAABYC5IhC5HXAABmAADcC5MFC5LjAABqAAB8AAAQC5RhC5QXAABmAADcC5bjC5aXC5XFC5WpAAF0AAEiC5ZDAABkAAAQAADcAAB8C5uFC5tDC5mdC5hpAAE4C5lhC5kXAABmAADcAAEiC5sXC5phAABmC5rpAAF4AAEiAADcAAB0AABUAACUC7QhC7PXC6gZC51jAAA2C6fJC6aFC6PRC56dAABwC6EBC59VAADQC6DpC6ATAAAiC6CnAAEOAAGoAAGcC6ODC6HTAAAiC6NpC6KVAAGuC6MnAAG4AAGoAAGcAABkC6RdAABwC6ZTC6YVC6VBAABAC6XDAAG2AABkAAAMAAAOC6eDC6dBAABIAAC-AAAQAACgC7OJC6tdC6mDC6lpAAEQAAGcC6sFC6rBC6qpAAEQAAGcAAB0AAAQC63BC62jC6zFC6ypAAF0AAGcC61DAACIAAAQAAHAC7NDC7MFC7DRC7CjC7BpC6-VAAGuC7AnAAGwAAGoAAGcAAHAC7LjC7KTC7JnC7IpAAGwAAGcAAGoAAAOAAHAAAA0AAB0AACUAADcAABoAACSC_edC_dnC_cTC9ZbC8kXC7xZC7ajAAEMC7clAAEwC7iHC7fLAAA4C7hJAAAUAACgC7khAAESC7sFC7nRAAEGC7rLC7qJAAAWAAByAABoC7wLC7vJAAAWAAByAABoC8RHC70LAAA4C8QJC7_DC74BAADyC76lAAEwC7-FC79pAAIEAAGcAABUC8BlAAEwC8PFC8OBC8NpC8GhAAEQC8IjAAEyC8KRAAEGC8MVAAH0AAGaAAGcAAB0AAAQAACUC8ThAAESC8jjC8ipC8bDC8YFAAIEC8aBAAFeAABUC8dlAAEwC8hLC8gJAAFuAACUAABoAAEiAAB8C82ZC8njAAEMC8plAAEwC81HC8wLC8tJAAAWC8vhAAGIAACCC80JC8zhAAHSAAD-AACgAADcC9YHC8_LC86hAAGIC8-jC89JAAFwAACUAAA2C9BlAAEwC9XJC9ODC9HBC9GhAAHyAAD-C9NFC9MhC9LpAAIEAAGcAAD-AABUC9WFC9VhC9UBC9TpAAHQAAGcAAB0AAD-AAAQAACUAADcC-fZC9-XC9djAAEMC9nJC9gHAAAUC9ihAAESC9mlC9lLAAHWAACSAADiC99lC92BC9rDAAEYC91FC9uRAAEGC9whAAESC90HC9zLAAHaAACSAAByAABKC98LC95HAAHaC97hAAESAAByAACSAADwC-eHC-BjAAEMC-JJC-EhAAHSC-IlC-HLAAHWAACSAABmC-dLC-WDC-PBC-OhAAGQAACCC-VFC-UhC-TpAAF8AAEqAACCAAAGC-cFC-bhC-alAABoAADwAACCAABKAACSAADcC-xXC-wJC-vLC-oHC-llAAHaC-njAAEyAACsC-qhAAESC-ujC-tlAACgAADiAAB8AACSAACUC_bHC_aJC_ZLC_IBC-_lC-4DAAAAC--FC-7hAABoC-9jAACgAAA2AABKC_BDAAAAC_HFC_GhC_FjAAByAACsAABmAABKC_SjC_RDC_QFC_NhAAByC_PlAACgAABmAABUAABIC_YFC_XhC_WlAABoAACsAAA2AABUAACSAACUAADcAAA6AAA8AAAS"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1305
