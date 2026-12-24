module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1920, 448, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [129], [130], [257], [258], [513], [514], [132], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49203, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨396, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296451, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542211, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2244, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨328972, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨14536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨26136, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨196620, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352268, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨22036, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨198856, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨21772, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12300, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨413708, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25740, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨660, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨394380, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨198980, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨14660, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨50372, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57416, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426056, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197800, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨13480, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233544, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541483, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543016, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36932, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2563, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41032, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197924, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨13604, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨548936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24616, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨693540, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨692608, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨692236, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨360516, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1188, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨246984, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405540, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨327716, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299044, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨297256, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨299432, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨39180, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37320, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20904, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20516, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606244, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨589892, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787971, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799944, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592140, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393256, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨428172, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59532, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426436, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57796, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393636, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨24996, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨51364, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919692, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551052, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303144, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨328104, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨369024, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨330820, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨304384, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨368652, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854144, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨917956, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549316, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787652, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354628, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨297124, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41412, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303524, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (1,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨788644, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨852424, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362764, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360904, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨296264, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300300, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨408644, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨23620, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨395616, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨43148, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788776, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨545224, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800936, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340008, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨343112, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨396360, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨415944, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨304268, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [129]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨247976, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544836, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨44072, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416068, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨547084, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AaGlAKRfAD2NABrHAAGLAACaAAyFAAZRAAKPAAAEAAMVAAD4AAOXAAAyAAQZAABoAAYdAATbAABQAAVhAACCAAXjAABWAAAmAAAaAAbbAABuAApVAAmPAAfXAAASAAhZAABoAAjhAAAgAAljAABEAAAmAAoZAABoAAAYAArZAABoAAxPAAuhAACCAAwjAABWAAAmAAAYABSVAA1RAAD4AA3XAAASABJdAA6bAABQABCPAA9ZAAAaAA_jAABWABBhAAAgAAAmABEjAABWABIZABHhAAA2AAAeAAAYABRZABMPAAD2ABOjAABWABQbAABuAADCAACiABqPABdRABWhAAD0ABYZAACcABabAABuABcjAABWAAAmABfbAABuABpZABmhABjXAACOABldAAA2AAAcABojAABWAABwAAByAACGABtLAACaAC7VABwXAAASACUFACBPAB8RAB1bAADUAB3ZAABoAB5hAAAgAB7jAAAkAAAmAB-dAABMACAnAADkAABkACDZAABoACLRACGbAADUACIhAACCACKjAAAkAAAmACTdACOhAACCACSbACRjAABGAAAeAAAYAACeACoRACXbAADUACnZACaPAAD2ACmdAChTACehAAA2ACgjAAAkAAAuACjhAAA2ACljAAAkAAAuAAB4AAA8AC0dACzPACsZAAAaACuhAAAgACybACxjAABGAAAuAAA8AAAEAC6PAC5nAC4ZAAD2AACiAABkAAAEADXFADWRADJPADAbAADqADCXAAAiADEhAACCADGjAAC8ADIZAABoAAAmADLZAABoADVbADOXAABSADUdADRhAACCADTjAABGAABcAAAaAABeAAAMAD1RAD0PADrZADihADdXAACOADfbAAAYADhdAAA2AAB4ADqjADlXAABsADndAACmADpnAAB-AAAWAAAuADzbADuhAADQADydADxjAABGAAAuAACiAAA8AACGAAAMAGuXAD5VAAASAFLLAEYFAD9PAADoAEFHAEARAACSAECbAADKAEEZAACQAAAYAEHZAACQAEXdAEQRAELbAABSAENhAACMAEPjAABsAAAmAEShAACMAEWbAEVjAABGAAAeAAAYAAAaAEwHAEbRAACSAEdbAADKAEnPAEghAADYAEiZAACOAEmdAEljAAC2AAAmAAAcAEvdAEuZAErhAAA2AEtjAAC2AAAeAAAYAAAcAE-PAEzhAADYAE1ZAACOAE9bAE8jAE5RAABSAE7dAABGAAA6AAAuAAA8AFKRAFBbAABSAFJdAFIZAFFhAAA2AFHjAABsAAAuAAA8AABAAAAEAGBPAFkRAFPhAADYAFbFAFSHAAAEAFUbAABSAFadAFXZAACOAFZjAABsAAAmAAB4AFdZAACOAFjdAFgbAABSAFijAABsAAAmAACiAF4dAFnhAADYAFxFAFwHAFrbAAC6AFtZAACOAFvjAAC4AAAmAAAMAFzZAACOAF3bAF2jAABGAABwAAByAGAHAF9FAF8bAAEIAAAcAF_ZAACOAACiAAAMAGtFAGgHAGNRAGGZAACYAGIhAADyAGKbAABSAGMjAABsAAAmAGXbAGQhAADWAGWjAGTdAABGAGVnAAB8AABaAAAeAGfZAGedAGbhAAA2AGdjAAA-AAAeAAAcAAAYAGsRAGjbAABSAGrdAGqZAGnhAAA2AGpjAABsAABcAABeAAB4AAAMAACGAIsFAHlLAHKHAGzbAADKAG1ZAACQAG_PAG4VAACGAG6RAAAEAG8hAACMAG-jAAC2AAAmAHJRAHCVAAAMAHIdAHFhAACMAHHjAAC2AAAmAAAaAAAYAHMZAACQAHYPAHXRAHQbAADsAHSVAACGAHUhAACMAHWjAADAAAAmAAAyAHkRAHjbAHcVAADUAHidAHfhAACMAHhjAABGAAA4AAAaAAAqAAAyAIrVAIWHAHzPAHqRAAAEAHsbAAEcAHuZAAD2AHwhAAAgAHyjAABEAAAmAIFZAH2RAAD6AH-hAH5bAAA8AH7dAAA2AH9nAABYAABaAIEjAIBdAAA-AIDnAACAAABaAAAeAIVdAIObAIJRAAAcAILhAAAwAINjAABGAAAeAIURAIRhAAAoAITjAAAkAAAmAAAYAAD-AIqRAIZbAADUAIpdAIiPAIdZAAAaAIfhAAAgAIhjAAAkAAAmAIoZAIlhAAA2AInjAAAkAAA4AAAqAAB4AAAyAACUAKQPAJpRAI-VAIxZAAD2AIzbAADUAI1hAAAgAI9HAI4LAAAMAI8nAI7jAAAkAAAmAACsAAA8AJadAJJhAJCbAADQAJEZAAA2AJILAJHHAADOAAA8AACUAJZLAJSHAJNZAACWAJPbAAB4AJRjAAC2AAAmAJYjAJVZAACmAJXbAABGAAA8AAAuAACUAJoZAJnnAJebAAAYAJmLAJhHAACWAJjhAABYAJljAAB-AAAuAACUAAAWAAECAJ7VAJsZAAD2AJ6HAJxLAJwbAADKAABKAJ5dAJ4bAJ1hAAAgAJ3jAABGAABIAABKAACiAAAyAKJdAKIHAKHLAKAbAAB4AKGZAKDhAAA2AKFjAAC2AABIAABKAACUAAAyAKPHAKOLAKNbAADKAAAcAACUAAAyAAAiAT1NAOeXALhnAKWVAACkAKYLAACoAK8FAKpHAKcPAAAiAKeRAAAyAKkdAKhZAAEiAKjbAAB2AAAYAKoZAKnbAAA8AAAcAAAaAKrPAAAiAK7RAK2dAKvZAAEiAKxhAACsAK1bAK0jAABGAABcAABeAK6bAK5ZAABKAAAaAAB4AAAMALMHALLPALARAAAyALGdALDZAAEMALFbAAB2AAByALKZALJbAAAqAAAcAACiAACGALgPALZdALQZAAEMALYRALThAADaALXbALWjAABGAAAuAAA8AAAMALfRALeZALdbAAAYAAB4AACiAAAMAACGANHjAMEhALtFALmRAABIALoHAAAuALqLAACMALsVAADSAAAMAL3PALwLAADMALyHAAA4AL0RAAAeAL2VAAAgAAAMAL9VAL6RAAAkAL8HAAEYAAAEAMDLAMAHAAC2AMCRAAEEAAAEAACGAMcLAMHVAACUAMbZAMKRAAEEAMSdAMNHAAC2AMPFAACiAMRPAAD-AAAEAMabAMVHAAC2AMXFAACKAMZPAAD8AAAEAAAcAABYANGZAM1FAMoHAMhdAAA-AMjRAAAyAMlVAAEYAMnbAAA8AAAcAMudAMrRAAEoAMtVAAECAAAMAM0bAMxRAABKAMzVAAEAAAAMAAB4ANFdAM-PAM5RAACmAM7HAAEaAM9VAAAaAAAMANEVANBRAAAkANDHAAEYAAAEAACGAACqAABYAOLhANgFANLPAAAiANXZANWbANPVAADSANRLAACMANTHAAA8ANVRAABKAAAMAAB8ANfRANaVAADSANebANddAADmAAAaAAB8AAB-AN8ZANtPANsbANlLAADMANnVAAAgANpRAAAYANrHAAAqAAAMAAB8AN7bAN0VANxRAACEANzHAAEWAAAEAN6LAN3HAAEUAN5RAAEGAAAEAACGAAB8AOGPAN_LAADMAOFHAOCRAAAyAOEVAAAgAAB6AACAAOKRAOJHAAAyAACAAAB-AOdZAOUFAOPPAAAiAOTRAOSbAABKAAB8AAAeAOcHAOXRAAAyAObPAOabAAAqAAB8AAAeAAAuAABYARgdAP5nAOiLAABaAPKVAO3RAOuPAOnHAAEQAOpFAADkAOrZAAAaAOtbAAAcAAA8AOwHAAEQAO2ZAOzFAAEiAO1bAAAcAAEIAACOAPBPAO6FAADkAO8ZAAAaAPAHAO_bAAB2AABSAACYAPJZAPEFAAEiAPIHAPHbAAB2AABSAAAEAACOAPkHAPVFAPOZAAEiAPQbAAB2APURAPTPAAAEAACOAABSAPjPAPgRAPZZAAEOAPbbAAB2APdhAADwAPfjAADcAAAmAPibAAB2AABSAACGAPuFAPtRAPqPAPpbAADiAAEmAPsZAAEiAACOAAAMAP4RAP3PAP2bAPzhAADeAP1jAABGAAAuAAEmAACGAAAMAQ_ZAQqbAP9hAAA2AQRFAQAHAAA8AQCLAACiAQKRAQFVAAAcAQHPAAAYAQJjAABGAABcAQQVAQNPAAAaAQPjAABGAAAeAAAMAQdRAQUPAAAYAQWVAAAcAQcLAQZHAAB4AQbjAABGAAAuAACGAQpHAQgLAAB4AQmVAQjPAAAaAQljAABGAAAeAQojAABGAABwAAC0AQ-RAQ9jAQuPAACmAQ2FAQxHAAA-AQzLAACiAQ1VAAAkAAEmAQ8HAQ5LAAC2AQ7VAAAkAACGAAEIAAB8AABSARXbARWhARVPARERAADeAROHARHFAAAwARJLAAB4ARLVAAAgARNjAABGAAB6ARUFARRLAACMARTVAAAgAAAMAACYAACOAABYARfRARejARdPARchAAAeAABYAACOAAB8AABSAT0VASpLAR-PARlFAACGARxHARoRAAAMARqjAAC2ARwbARtZAABeARvhAAAgAABOAABSAR3RAR0hAAAgAR2jAAAkAAAuAR5nAACoAR9ZAR8hAAAgAAC0AACYASWRASBHAAAMASNFASMZASFhAACMASHbAAByASJnAACoASLjAAAkAAB8AACOASVbASUZASRhAACEASTjAAAkAAAuAACOAAC6ASoZASfFASebASbhAACMASdjAACKAAAeAABSASnHASijAAC2ASmbASlhAAEUAAAeAABSAAAEAACOATXRATCPAS3FASuHAAAEASwnAADkAS2bASzhAAAgAS1ZAAAYAABYAAB4AS5hAAAgATBnAS8HAAEQATAZAS_bAAAYAAB4AACiAACqATWFATNHATGnAAEQATMZATJbAAA8ATLjAAAkAAB8AACOATVZATUbATRhAACEATTjAAAkAAEgAAB4AACOAADEATzHATsPATjFATcnAADkATehAAAgATiZAThbAAA8AABSAABYATlhAAAgATrnATqZATpbAACyAABSAACiAACqATyZATxFATwbAAA8AABSAADEAACOAACgAAAOAXndAVyZAUzbAUUFAT7HAAA8AT9LAACiAULVAUARAAAcAUKXAUDnAAAWAUFhAAA2AUHPAAAaAUJjAABGAAAeAAAyAUTRAUOPAAAYAUQhAAA2AUSjAABGAABcAAAMAUmPAUXhAAA2AUZRAAAYAUhHAUcVAAAaAUeLAAB4AUgjAABGAABwAUlXAUknAAEMAACsAAAyAUohAAA2AUqjAABGAUyHAUxRAUuVAAAcAUwLAAB4AACGAAAeAAAuAVxHAVQFAU3LAACiAVDVAU6RAAA6AU8PAAAaAU-jAAA-AVCXAVBnAAAWAAB8AABSAVPXAVGjAAA-AVOnAVJPAAEMAVLRAAEqAVNhAAA2AAAeAAB8AACUAVkPAVdRAVUVAAAaAVWLAACeAVYhAAA2AVcnAVbXAAEMAACUAACsAVjXAVgnAAEMAVihAAA2AACsAABSAVwXAVtnAVoVAAAWAVsLAVrRAABkAADqAACGAVvhAAA2AACsAAAiAABuAXmFAW5HAWcPAWFhAV4LAACMAV6VAAAgAWEXAV9RAAAEAV_bAAAwAWBjAAAuAWDnAADaAAB8AACUAWLVAWIbAABAAWKjAABEAAAmAWTLAWORAAAEAWQbAAB4AWSjAAC2AAAmAWbXAWanAWXbAADIAWZjAADGAAAmAABYAACUAWmhAWfLAACMAWlVAWiRAAAoAWkbAAAwAAAYAABmAW0RAWtVAWsnAWrXAAAWAACOAABYAWzLAWyXAWxnAABkAABYAACOAABmAW4jAW3bAABGAAAYAAAeAXZPAXGhAW9LAACMAW_VAAAgAXFXAXERAXDbAADeAABuAAAMAACUAXYbAXPRAXKVAAAcAXMLAADCAXOjAABGAABgAXXXAXWnAXTVAAAWAXVLAADuAAAMAABYAAAyAABuAXlRAXkbAXdVAAAcAXjLAXghAACMAXijAABGAABgAABmAABuAACcAABoAaFLAZAHAYVFAX8VAXtPAACGAXvRAAAMAX3ZAXybAAA8AX0jAAC2AX2hAACMAAAeAX5jAAC2AX7hAACMAAAeAYUXAYJPAYARAAAEAYCnAADuAYIbAYFZAAA8AYHhAACMAABYAAAcAYTZAYMbAAA8AYSRAYPnAAEKAYRjAAC2AAB8AAAcAAAaAAAOAYtVAYYRAAAMAYkPAYbhAAAgAYjZAYgXAYfnAACkAACsAYibAABeAABSAABoAYsbAYrZAYohAAEUAYqjAAC2AAAeAABoAAC-AY_XAY-PAY9ZAY2RAYzhAADOAY1nAAEKAACsAY8bAY5hAAEUAY7nAAESAACsAAAcAABoAABMAAAOAZsFAZXVAZWbAZFPAACGAZNZAZIRAAByAZKhAACMAZMjAACKAAAeAZVRAZQhAACMAZUXAZTnAACkAABYAACOAACcAABQAZrbAZqXAZjPAZiRAZdhAACMAZfZAAAYAZhnAADuAABYAAAKAZpZAZmhAACMAZojAACKAACIAAAaAAAOAABQAaEbAaDZAZ-VAZ1RAZyhAACEAZ0jAAAkAAAuAZ9XAZ6hAZ5PAAAgAAAEAZ8nAACkAACsAAAyAaCPAaBRAAAYAAAKAABMAABoAABQAAAGAp8fAgZNAcodAaLLAAAGAbRHAamFAaPbAABQAaRZAABoAaXVAaUPAABMAaWRAAAKAAAYAahRAaaXAAAyAaehAadnAACsAACkAagPAAAEAAAgAalhAakjAAAuAAAkAACEAa8VAapbAABQAarXAAAOAazPAauZAAAaAayhAaxjAACIAACKAACMAa1RAAAKAa7hAa6ZAa5nAABYAADuAAAYAACMAa-bAABQAbQPAbJZAbCRAACcAbIhAbFXAACOAbHnAABYAACkAACMAbPRAbOhAbNjAAAeAACKAACMAAByAACGAb9FAbmVAbVXAAAOAbXPAABMAbZZAABoAbhRAbcbAAAcAbghAbfnAACsAAESAAEUAblhAbknAACsAAEKAADOAb8RAbxPAbqbAAC-AbsZAABoAbwhAbvjAAAeAAC2AAEUAb7hAb0ZAABoAb4XAb3bAABSAABeAb6nAACsAACkAAAgAAAMAcXVAcAXAAAOAcMPAcDZAAAaAcLbAcGRAAAcAcKnAcJjAAB8AAC2AAEKAAA8AcWRAcVnAcQbAAAcAcUZAcThAABYAACMAAA8AADuAAAEAcnPAcmRAcfZAcejAcdhAAAeAACMAAC2AclbAckjAcjhAAAeAACMAAC2AAA8AAAMAACGAeeZAcrFAABoAdZHAc6PAcvRAACcAcxbAABuAc5VAc0LAABmAc4hAc3jAABgAABGAACMAAAcAdOhAc9bAABuAdHRAdAXAAAyAdCnAABYAdGVAdFLAAAMAADuAAAWAdNVAdMLAdLjAABgAABGAADCAAAcAdYLAdXVAdSXAACUAdURAAAMAdWbAABuAADeAAAgAACMAd3PAduhAdhRAdejAAAeAdgbAAAYAABGAdpVAdkLAABmAdmXAACOAdonAABYAABkAdrnAABYAdtXAACOAAAWAd2LAdxVAABmAd1RAd0bAAAYAAAwAAAoAACMAePhAeKVAeDLAd8XAACUAd-nAABYAeCbAeBjAAAmAADGAADIAeJRAeIbAeHjAAAmAAC2AAB4AAAEAeObAeNjAAAmAABEAABAAedLAecVAeTXAACUAebRAeabAeZjAeYnAAB8AADaAAAuAAAwAAAEAAAgAACMAfebAehHAABuAfDFAewPAelXAAAiAepnAeohAACsAAA2AevVAesLAACGAeuRAADqAABkAAAWAe4RAezXAABSAe3nAe2hAACsAAA2AAEMAfCVAfBLAfAhAe9nAACsAe_XAACUAAEMAAA2AACeAAAaAfdLAfSVAfHXAACUAfRjAfKnAAB8AfQPAfPRAfOhAAAeAAA2AAEqAAEMAAA-AfcRAfbPAfajAfXXAABSAfZnAAB8AAAWAAA-AAAaAAA6AACiAf-FAftPAfshAfrjAfkHAAAuAfmRAAAeAfqVAfpLAACGAAB4AAAcAABGAAA2Af9hAf8RAf1HAfyXAAAyAf0nAACsAAEMAf7VAf6LAf5jAABwAABGAAB4AAAaAAAYAAA2AgYHAgXLAgKVAgDRAAAMAgJPAgIhAgHjAABcAABGAAA2AAAYAgWRAgNXAAAyAgVnAgUhAgTPAgSjAAAeAABGAAAaAAA2AAAWAAAcAACiAAA8AlxXAiwdAgdVAAAOAhpLAg8RAghHAACgAgpPAgkZAACOAgmFAADEAgobAABSAAA8AgzFAgyhAgtnAACqAgvZAACiAgxbAABSAACyAAAgAg7nAg6hAg3ZAABYAg5bAABSAAA8AAAgAADkAhSPAg_FAADEAhJHAhCZAACOAhEbAAB4AhIhAhHjAAEgAAAkAACEAhRnAhMZAACOAhQbAhPjAAB8AAAkAAA8AAEQAheFAhdhAhWnAACqAhcHAhZZAACiAhbbAAB4AAAYAAEQAAAgAhoHAhnnAhibAAB4AhmhAhlZAABYAAAYAAAgAADkAAAEAiVPAh-RAhtZAACOAh3FAhwHAAAEAh2jAhzbAABSAh1hAAAeAAEUAAC2Ah5bAABSAh9hAh8jAAAeAACKAACMAiUHAiJFAiCbAAC6AiEZAACOAiIhAiHjAAAuAAAkAACEAiLZAACOAiThAiSbAiRnAiQjAAB8AAAkAACoAAByAACMAAAMAivFAikHAifRAienAibZAACYAidhAAC0AAAgAACoAijhAiijAAAuAAAkAAAgAiuRAitjAiobAABSAisZAirhAABOAAAgAABeAAC2AAAMAACGAkYnAjTZAi8bAi1RAABSAi3jAAB8Ai5PAACOAi7hAABYAAAeAi-hAABYAjAPAACOAjSRAjJHAjEFAACYAjILAjHVAAAMAAAgAACMAjRFAjQLAjPVAjOjAAB6AABGAAAgAAB4AAAwAADeAjpbAjWRAABSAjYjAAB8AjoPAjhFAjcHAAEIAjgLAjfVAACGAAAkAAC2AjnHAjmLAjlVAAEmAAAkAACiAAA-AACmAkXhAkEFAj5RAjuHAAC0Aj4LAjzVAjyjAABwAABGAj3PAj2jAAAeAABGAAAaAAB4AkDPAkCVAj9LAACGAkBHAkAjAAAuAABGAAB4AAAcAAAYAkWHAkVLAkORAkJVAAAMAkNPAkMjAAAeAABGAAAaAkUVAkTPAkSjAABcAABGAAAYAAAcAACiAAA8AAA2AlwLAlJVAkwHAknFAkeRAAAMAkgPAACGAkibAAEmAkmhAkljAAAuAABGAADeAkpRAAAMAktPAksZAACOAAEiAkvbAAEmAADiAlAFAkzPAACGAk3RAk2bAABSAAB2Ak_ZAk-bAk9hAk8jAAAmAADcAADwAAB2AAEOAlIZAlHbAlERAABSAlGPAACOAAAEAAB2AAEiAldRAlUPAlNZAACOAlTFAlQHAAAEAlSbAABSAAB2AAEiAlcFAlbZAlYHAACYAlabAABSAAB2AAAaAADkAlnPAlmHAlhZAACOAllFAlkbAAEIAAAcAAEiAAEQAlvHAluFAltZAlsbAAA8AAAcAAAaAADkAAEQAABaAovnAnKjAmHhAl2ZAABYAmAFAl5HAAAuAl_RAl8PAAAeAl-bAAB8AAAqAAAyAmGPAmDRAAAeAmFbAAB8AABKAAAiAmzFAmYZAmPPAmMRAAB-AmOHAACAAAAyAmXLAmSHAACAAmWRAmVVAAB6AAAgAAAyAADMAmoPAmbbAAB8AmjVAmeLAACGAmiHAmhRAAAEAAEGAAEUAmnRAmmHAAAEAAEWAACEAmqbAAB8AmyLAmxVAmwRAmvHAAAMAAAqAAAYAAAgAADMAnJPAm-ZAm3RAAB-Am9VAm6bAAB8Am8dAAAaAADmAADSAnAbAAB8AnIVAnHLAnGHAnFRAAAMAABKAAA8AACMAADSAAAiAoOhAn3LAnOZAABYAngFAnRdAACqAnZPAnUVAACGAnYRAnXHAAAEAAEYAAAkAnfRAneHAndVAAAMAAAaAAEaAACmAnuHAnpdAnkbAAB4AnoRAnnVAAAMAAEAAABKAntRAnsVAAAMAAECAAEoAn2dAn1RAn0VAnzbAAAcAAA8AAEYAAAyAAA-AoNVAn6ZAABYAoMRAoFdAn-bAAAcAoEHAoDFAoCPAAAEAAD8AACKAAC2AoLHAoKFAoJPAAAEAAD-AACiAAC2AAEEAACUAomFAodPAoYVAoTLAACGAoXHAoWRAAAEAAEEAAC2AocRAobHAAAEAAEYAAAkAolLAokHAojRAoiVAAAMAAAgAAAeAAA4AADMAouRAotHAosLAorVAAAMAADSAACMAAAuAABIAp7VAp6LApXFApIHAo1PAACGAo9dAo4RAAAMAo6ZAACiAo8bAAB4AAAYApHZApARAAAMApGhApDbAAA8ApFjAAAuAABGAADaAAEMApKPAACGApWRApRdApOZAACiApQbAAAcAAAqApVZApUbAAByAAB2AAEMAAAyAprHApqPApbRAAAMAphdApebAAB4ApgZAAAaAABKAppZApohAplbAABeApnjAABcAABGAACsAAEiAAAiAp5PAp4RApzdApwZAAAaApybAAAcAAA8Ap3ZAp2bAAAYAAB2AAEiAAAyAAAiAACoAACkAwYNAthXArkFAqBPAAAiAqpRAqYVAqLdAqGHAAAyAqILAACUAqKbAAAcAADKAqNHAAAyAqPLAACUAqXbAqSZAABKAqWhAqVjAABIAAC2AAA2AAB4AqoZAqbHAAAyAqlLAqedAACiAqgbAABKAqkhAqjjAABIAABGAAAgAqnbAABKAADKAAD2ArVVAq6dAqtZAAECAqvnAAAWAq5bAqyLAACUAq4HAq3hAq2jAAAuAAB-AABYAACWAAAYArMhAq9LAACUArFHArAjAAAuArEZArDbAAA8AABGAACmArLZArKbArJjAAAmAAC2AAB4AACWArUbArTZArQLAACUArSHAAA8AADOAAA2AADQArjZAribArhhAraHAAA8ArgLArdnAACsArfjAAAmAAAkAAAMAAAgAADUAAD2AssLArnVAACUAr9HArqRAAAyAr8bArtdAAB4Ar1PArwZAAAqAr0hArzjAAA4AAAkAAA2Ar7ZAr6hAr5jAAAmAAAkAAAgAAAaAADUAshPAsQZAsBdAAD-AsJbAsERAAAYAsIhAsHjAAAmAAAkAAAoAsPRAsOhAsNjAAAeAABGAAAwAAAcAsgRAsZhAsUjAAAeAsYdAsXnAABaAACAAAA-AsfbAsedAsdnAABaAABYAAA2AAA8AAD6AsrRAsqbAspZAsohAsnjAAAmAABEAAAgAAD2AAEcAAAEAtIHAtHZAs8PAsxRAAAyAszbAAAqAs7VAs2dAAAaAs6hAs5jAAA4AABGAACMAADUAs-RAAAyAtGbAtFVAtEhAtDjAAAmAADAAACMAACGAADsAACQAtgbAtfZAtWPAtNRAAAYAtVVAtQdAAAaAtUhAtTjAAAmAAC2AACMAAAMAteVAtdRAtchAtbjAAAmAAC2AACMAAAEAACGAACQAADKAwXVAvGLAuRPAtmFAACGAt0HAtpRAAAMAtzbAtsdAAB4AtuZAABeAtyhAtxjAABcAABsAAA2AABSAuIRAt_bAt4ZAAAYAt6dAAAcAt-hAt9jAAAeAAA-AAA2AuHhAuCjAAAeAuGdAuFnAABaAAB8AABGAADWAuQZAuPhAuObAuNjAAAmAABsAABSAADyAACYAuvRAucdAuVHAAAMAuZFAuYZAACiAACOAubbAAAcAAEIAuuhAulFAukZAuhbAAByAujjAABwAABGAACOAunHAAAMAutbAusZAurjAAAmAAC4AACOAAC6AADYAvFhAu6FAu5ZAu0dAACiAu4bAu3jAAAmAABsAABSAACOAvEHAvDbAu-dAAB4AvCZAvBjAAAmAABsAACOAABSAAAEAADYAv6FAvjHAvWPAvLRAAAEAvVbAvOdAABAAvQZAAA8AvUhAvTjAAAuAABsAAA2AABSAvihAvhZAvabAAA8AvcjAAAuAvgRAvfdAAA6AABGAABSAACOAADYAv5RAv4bAvvPAvodAAAcAvqZAAAYAvuhAvtjAAAeAAC2AAA2Av3hAv2ZAvzdAAAcAv1jAAAmAAC2AACOAADYAADKAACSAwWPAwPHAwOZAv_dAAAaAwHRAwGhAwDbAAAYAwFjAAAeAABGAACMAwNbAwMhAwLjAAAmAABsAACMAABSAACQAwVRAwUbAwTZAAAYAACQAADKAACSAADoAAASAykHAyjLAxWVAw7FAweRAAAMAwgPAACGAwqZAwjbAAA8AwphAwmdAACiAwojAAAuAABGAADQAw0hAwtjAAAuAwzXAwydAwxnAAAWAAB-AACmAABsAw6XAw5bAw4dAAB4AAA2AAAYAACOAw9RAAAMAxLPAxKZAxBbAABeAxJXAxEdAAAaAxIhAxHjAABcAABGAACCAABSAABoAxVbAxUXAxThAxSjAxRZAAAmAABoAAC8AACCAAAiAADqAyiXAx_FAxsRAxhdAxcPAAAEAxenAABkAxgZAACiAAD2AxjPAAAEAxrZAxqhAxnbAAA8AxpjAAAuAABGAAAgAAAaAx-bAxvZAAA8Ax9PAxydAAB4Ax4TAx3hAx2jAAAuAAAkAAA2Ax8hAx7jAAAuAAAkAAA2AAD2AADUAyTPAySZAyLRAyEdAACeAyKhAyHbAAAYAyJjAAAeAABGAACCAyRbAyQhAyPjAAAmAAAkAACCAADUAABoAyZRAyYdAyXnAABkAADkAABMAyhbAygZAyfhAyejAAAmAAAkAAAgAABoAADUAAASAACaA0KLAzfFAzAVAypPAACGAy3RAy2bAytZAAByAyxhAywjAABwAABWAy1XAy0dAAAcAAA2AACOAABuAy_hAy-ZAy9bAy8jAAAmAABWAABuAACcAAD0AzeRAzdXAzMdAzFZAACiAzLPAzKjAzJbAADCAABuAABWAAD2AzcbAzVPAzUjAzRZAAAYAzThAAAeAAA2AABWAzbZAzajAzZhAAAmAAAgAABWAAAaAABQAAASAAD4Az5RAz4bAzrVAzqZAzlPAAAYAzphAzojAAAmAABWAACCAABoAzvPAzuZAAAYAABoAz3XAz2ZAz1hAz0jAAAmAABEAAAgAABoAAASAABuA0JPA0IVA0HXA0GZAz_dAAAaA0FbA0EhA0DjAAAmAABWAACCAABQAABoAAAyAAD4AAAEAACa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2115
