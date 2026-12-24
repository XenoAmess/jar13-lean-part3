module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1920, 384, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [72, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [129], [130], [132], [257], [72], [514], [136], [258], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49155, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786435, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨660, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296528, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨297520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12672, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨13076, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1188, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3075, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨43264, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2244, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨26136, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨24616, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨25740, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨196620, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨57416, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨352268, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨395616, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨22752, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨26976, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨36932, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299044, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨352640, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614784, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨25856, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨24996, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨198856, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨606244, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297256, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788776, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297124, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589892, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197800, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨50372, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2347, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨57796, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236584, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197924, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39972, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨99, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨198980, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨39180, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20516, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨327716, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨360516, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨14660, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨354628, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨614412, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨37320, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨299432, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,9), (4,9)], [130]⟩⟩,
  .edge ⟨23620, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330820, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨27720, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨233544, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234848, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59532, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨630796, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨393636, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨14536, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨428288, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨414080, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨41032, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542884, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨21772, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨591072, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨547084, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨631168, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨42336, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544836, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296132, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426056, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341248, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨931968, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360904, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13604, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405540, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨801060, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393256, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20904, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨415944, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨545224, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655812, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨426436, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41412, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787652, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22036, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨413708, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨394380, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨428172, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340008, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨864328, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨343112, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨342368, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨917576, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13480, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨631976, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨362764, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328972, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨328104, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨223456, ⟨[(3,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨217128, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨220232, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨219488, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨407776, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨693540, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨247108, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨248100, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51496, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨247976, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606632, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AaWNAIzLACslAAFfAAAGAAHnAAAKABPXAAohAALPAAA-AAXRAAOVAABYAAQjAABEAAWbAATdAABIAAVZAAEGAAB4AADCAAZFAACMAAjbAAiHAAddAAA0AAfVAABYAAhZAAEAAAB4AAAMAAnHAAmjAADkAADCAAAMABEbABDZAA0PAAtdAABGAAvFAAAqAAxHAAC2AAzjAAEgAAA4AA6RAA3VAABYAA5dAABIAABuABAdAA9FAACKAA_HAAA0AAAMABCVAABYAABuAACwABOjABHRAABEABNPABKFAAAqABMHAADkAACyAADKAADCACDdABuZABjbABUHAAA0ABgPABXRAAAgABZFAACKABbVAAB4ABdhAACCABfjAAA8AAA4ABihAACCAACsABlhAACCABtPABoFAACKABsHABrRAADoAAAoAACyAACsAB6bAB5hAByHAAA0AB4PAB1RAABOAB3FAACMAACIAABkAACwACChACBRACAPAB_jAABAAADCAABkAAAoAACwACrVACaPACHhAABwACRjACKFAAAkACMHAADkACQbACPZAAEeAACwAACYACZbACYZACVFAAAkACXHAAEKAAA4AACwAABWACqZAClbACkhACfFAACMAChHAAEAACjRAADWAAAMAACsACpRACojAAD-AABWAAAoAABkAAAWAEqdADlVACwXAABYACyfAAACADKPAC_RAC2FAAAkAC4HAABsAC6nAAAEAC8ZAAB4AC-bAABUAAAwADBnAAAEADDZAAB4ADJbADGHAAA0ADIFAAAkAACIAAAoADYRADNnAAAEADXZADQFAACKADWhADTjAAEaADVHAABsAAD8AACqAABkADkhADfFADcnAAAEADeZAACKAABkADjHADibAAA0AAAoAAAMAACqAEnXAEGPADpZAABGADxRADsbAABIADuFAAAqADwHAAAuAAAwADznAAAEAD9bAD2HAAA0AD4FAAAqAD8hAD7jAAEUAAD-AAEQAEFhAEEjAEBHAABcAEDFAAAqAAAwAAD-AADWAEURAEJfAAACAETZAEMFAACKAEOHAAAuAESjAERhAAEcAABwAAD6AACSAEmhAEdFAEYnAAAEAEaZAACKAEcfAAACAACSAElHAEgbAAA0AEkZAEjjAAEWAAD-AAAgAAAMAABwAEpfAAACAAAaAG4VAEtXAABYAFnPAEwFAAAkAFGHAEzRAABsAE9fAE2bAAC-AE4ZAACQAE8hAE7jAABqAAA8AACCAFFjAFAhAABqAFEZAFDbAAEKAAAoAACCAAC4AFehAFVZAFKfAACQAFQbAFNRAAAgAFPjAACuAAC4AFUjAFTRAABAAAAoAAA8AFZRAFYjAABAAAD4AFdbAFcnAADGAADIAAAwAFmbAFlZAFifAACQAFkRAAAgAAEOAACCAABCAGRRAF-fAFrbAADMAF1ZAF0jAFvhAACmAFxFAABKAFzHAABsAABCAAA8AF9jAF8hAF5FAAB-AF7HAABsAAAwAACCAAA8AGQhAGHFAGCjAAB-AGGbAGFZAADeAABkAAA8AGJHAABsAGPZAGObAGNjAACuAAD8AACoAABkAACqAGthAGiZAGdfAGWFAABKAGcHAGZbAAC-AGbjAACkAAA8AAAMAGhbAGgjAACuAAC4AAAoAGsbAGrfAGmHAAC-AGqFAGpnAABoAADmAAAMAABkAAAgAG3bAG2fAG1ZAGyFAABKAG0HAAC-AAAMAACCAACqAABOAH-XAHhPAHMRAG9FAAAqAG_HAAAuAHHbAHCZAAAgAHGhAHFjAABAAAD4AACCAHLhAHKjAABAAAA8AABCAHgbAHXZAHQHAAC2AHSFAAAqAHWhAHVjAACuAAD-AAEQAHfhAHaFAAAqAHeHAHdjAABcAAD-AADEAACCAABUAH1RAH0ZAHlHAAAuAHtFAHshAHpbAACUAHrjAACGAAA8AABwAHzbAHyhAHxjAACuAAD6AABwAAA2AAB4AH9hAH8ZAH7bAH6jAACuAAD-AABUAAB4AABwAIyfAIxnAIWZAILbAIEhAACwAIGFAABKAIIHAAC-AIKjAADCAAA4AINhAACwAIVRAIQFAABKAIUHAITPAACaAABwAABCAABUAIibAIhhAIaFAABoAIgPAIdRAADKAIfHAAC-AADEAAB4AACCAIwRAIvPAIoFAInhAABoAACCAIuHAIthAIsjAABAAAA8AACCAAAwAAB4AABUAAAsAAAWARtFAMkHAKFfAJgPAI5RAAAMAJJVAI8lAADSAI-dAAByAJAZAABKAJIhAJDnAABoAJFjAAA4AJHbAAC-AAA8AACCAJLbAAC-AJNXAAAqAJXlAJQhAACOAJWdAJTZAABKAJVjAADUAACuAABUAJfdAJaZAABKAJehAJdnAABoAABQAADWAABUAJiZAABKAJkbAAC-AJyhAJnlAACOAJvdAJsVAJrRAADaAAAgAJujAAA4AAEeAJxjAAA4AAA8AJ-dAJ5VAJ2XAAAWAJ4RAADaAAAgAJ9lAJ8jAADUAACuAABwAKElAKDVAKCjAADUAACuAAB4AACCALTXAKIPAAAqAKqVAKLRAAAuAKTdAKOnAAAsAKQbAACiAKSZAACeAAAgAKdhAKWlAACgAKYjAAA4AKcbAKbZAAAwAAC8AAA8AKlbAKgZAAAwAKklAKjnAABQAACwAACCAKpnAKolAABQAABOAABSAK-ZAKtRAAAuAK3hAKwbAAAwAK2dAKznAABoAK1jAAA4AADCAABUAK5bAAAwAK9dAK8nAADOAADKAABUALIhALBRAAAuALHdALGbALFlAABCAACSAAAgAAB4ALSlALLRAAAuALRdALQbALPjAAA8AABAAAAgAAB4AABwAMHVALuPALXRAAAMALjlALibALbdAAA2ALdhAABwALfZAAAwALhnAAD0AACwAAAoALtbALmdAAA2ALoZAAAwALshALrjAAA4AAC4AACCAAAoAMGZAL7hALybAAAwAL6RAL1dAADEAL3jAAA4AL5nAABoAABWAAAoAMDRAL-dAADEAMClAMBnAADQAACsAACqAMFbAAAwAAAoAABkAMjlAMidAMRZAMMbAAAwAMOnAADOAMQjAAD4AADCAMZhAMUbAABCAMYPAMXRAAAMAAAoAABkAMhPAMejAMdnAAEIAACwAMgRAAAMAAB2AABkAAAWAAAaAOQPAMnXAAAqANhVAM-lAMrfAADSAMzdAMuhAABwAMwZAAB4AMynAAD0AACwAM9RAM2jAAD-AM8bAM5hAABwAM7ZAAAgAAEWAAA0AAEoANWRANNdANCfAAByANEZAAB4ANKhANHnAABoANJjAABAAADkANMbAABUAAEAANVbANQZAAAgANUhANTjAABAAADkAACCAAA0ANgfANZdAAByANfnANcZAABKANehAABoAACCAABiAABgAOPRAN2fANlbAADyAN1dANulANpZAABKANrhAACOANtjAADwAACuAN0nANxZAABKANzhAABoAAEAAABQAAA0AOOdAONlAOAhAN7bAABOAN9nAABoAN_jAABAAADCAOIZAODjAAC8AOFbAAAgAOHnAADOAADCAOMjAOLnAADuAACwAAB8AAAaAAAWAABsAP6ZAPBhAOUfAABKAOsXAOhdAOYVAACeAOgRAObbAACUAOdnAABoAOfjAACGAADCAABsAOrbAOkRAACUAOqVAOnlAACgAOpjAACuAADkAABsAAA0AO2dAOvlAACCAO1RAO0VAOzjAAEaAADkAAAaAABgAPARAO_VAO-bAO7lAADWAO9jAACuAADkAAA0AAAWAAEoAPnRAPUVAPJXAPGdAACeAPIbAACUAAA0APNdAPMnAADOAACsAPPfAABKAPTjAPSlAAD-AACqAAEqAPeXAPXbAACUAPddAPafAABKAPcnAADOAAEMAAA0APmnAPhfAABKAPllAPkdAADOAAAWAAAaAACsAP5VAPwXAPrdAACeAPvlAPunAABQAAEsAAESAPyfAABKAP4lAP3dAP2nAADOAACsAAEoAABgAABsAQ4hAQhVAQMXAP_lAACgAQHdAQERAQDjAACGAADkAQGfAAAWAACcAQLRAQKjAACGAADkAADoAQYRAQVdAQUfAQRjAAEkAQTlAACOAADkAABkAQXnAABoAADmAQgfAQfdAQclAACOAQenAABoAABiAADoAABkAQ3RAQsXAQrbAQmfAAAoAQqdAQplAACWAACSAAB4AAEKAQ2dAQxlAQwfAACOAABkAQ1fAQ0nAABoAABQAAAaAAB4AABsARgdARZVARGXARBlAQ-fAAAWARAnAAAsAACwARFRAREbAABUAAEAAAESARQRARPfARKbAABUAROlARNjAAD-AACuAAEAAABkARYfARXlARWbARVjAAA8AABAAAAgAAESAABkARflARebARdjAAA8AABqAAEKAABwARsRARrVARqlARnXARmjAAD-AAEWARpjAAD-AAEWAACCAAB4AADoAXDHATyfATFdASaVARzXAAAWAR1bAAA6ASHlAR4RAADaASAPAR7ZAAB4AR9hAABwAR_jAADUAACuASGZASDhAACCASFjAADUAABAAAAgASRZASKPAAB4ASQhASNRAADaASPjAACkAAC0AACMASTRAADaASZPASYhASXnAABuAADiAACMAAAgAScbAAA6ASwlASvPASoZAShXAABkASjRAACaASlhAACCASnjAADUAAB-ASuRASrjAADUASthAADcAACuAADeAAAkATEPAS7ZAS0XAABkAS2RAACaAS6hAS5nAACwAABQAACMATDRAS-XAAAuATChATBjAABAAADgAACMAADeAAAkATxZATcPATJXAABkATVlATMVAACSATUnATPjAADUATRRAACaATTbAAC-AABUAAAsATbhATYbAAC-ATajAACkAAA8AACMATmhATfbAAC-AThjAACkATlRATknAACwAABWAABaATwnATvlATuVATrRAADQATtjAADUAABAAAAkAACMAABeAACKAVkXAU1VAUWdAULlAT4nAAAsAT6bAACiAUEZAUDjAT-PAAB4AUARAAAuAUChAACCAADKAADCAUGRAAAuAUKhAUJPAABwAAAgAACwAUVZAUOPAAB4AUQRAAAuAUUjAUThAAEYAACMAAC0AABMAUklAUZnAABQAUjhAUcPAABwAUeRAAAuAUibAUhZAAEEAACKAABaAABeAU0ZAUzhAUsPAUpbAAC2AUrjAABcAAA8AUuRAAAuAUybAUxjAACuAAC0AABaAACMAABMAVjPAVMZAU5RAAAuAVDhAU8jAABcAU-bAAC2AVCdAVBnAACsAADCAABUAVLjAVIdAVHlAADqAACMAVKbAAC2AABUAAB-AVYhAVPRAAAuAVRjAABcAVXbAVWlAVVnAACsAAEiAABMAADeAVilAVbRAAAuAVhjAVgdAVfbAAA8AADeAACKAAB-AABMAAAkAWslAWXVAWGdAV3RAVwPAVrZAAB4AVthAABwAVvnAADQAACwAVynAADQAV2ZAV1hAACCAACsAABkAWFbAV6jAAA8AWAhAV9PAABwAV_ZAACCAABkAWEPAWDZAAB4AAB2AABAAAAoAWSnAWJRAADQAWRZAWQbAWNhAAECAWPjAAEIAAEmAAAoAACKAWWPAWVhAABwAABeAADAAWrdAWqZAWpPAWiRAWdbAAAgAWfjAAC8AWhnAADsAADCAWobAWljAAA8AWnhAACCAAB-AAAoAAAkAACAAAAWAXCVAXBPAXAZAWxdAAB4AW5RAW0bAAAgAW4jAW3hAABAAACMAAA8AW_jAW-hAW9bAACuAAAoAACMAAC4AABMAABmAAAaAZVdAYmVAXzlAXaXAXJfAAAWAXLnAAAsAXVbAXORAABUAXUPAXRZAAB4AXThAABwAACwAAAMAXZhAXYZAACCAAAwAACyAXoPAXdZAAB4AXnbAXgRAABUAXmfAXjjAAA8AXlhAABwAAA4AACIAAAwAXyRAXrbAABUAXxZAXuhAACCAXwjAAD-AAA4AAAwAAAMAYHXAYGhAX9PAX4nAAAsAX6ZAAB4AX8fAAAWAABMAYFRAYAfAAAWAYEZAYDjAAEaAADkAABMAAAMAACMAYZRAYYhAYPPAYMZAAB4AYObAABUAAAwAYXfAYSbAABUAYWZAYVjAAEaAADkAAAwAABmAACMAYlfAYkPAYdZAAB4AYjbAYinAYhjAABWAADkAABiAAAwAAAMAABgAY4lAY3RAY2PAYvhAYsbAABOAYuZAACCAAAwAY1jAYybAAA8AY0ZAAC8AAAwAAA4AAAkAABsAZURAZTPAZShAZJXAZCZAY_nAACsAZBjAABAAADkAZIbAZFnAABSAZHfAAAoAABMAAAwAZRfAZQnAZNbAABSAZPZAACwAAAwAABQAAAaAACMAAAkAABsAaVZAZ8PAZthAZsbAZbRAAAgAZjXAZiVAZflAABwAZhjAACuAADkAABsAZrVAZmlAABwAZqfAZpnAACwAABiAABgAABsAAA0AZ7bAZwRAAAgAZ6lAZ5VAZ0fAACSAZ4XAZ3nAABQAABeAAEoAABsAACMAAA0AaIhAaHVAaGRAaFbAaClAADWAaEjAACuAADkAAA0AAAMAAAkAaURAaTVAaSlAaRnAaOXAABQAaQjAAD-AAA4AABeAACMAAAkAAAMAACKAr6LAjBFAdsHAbbdAacZAACKAa2PAarhAagRAAAMAaiVAAAkAaklAACMAamnAABeAaqXAapjAAA4AAD-AABQAatVAAAkAavRAAAMAaxbAAA0Aa1lAa0jAADkAACuAADWAbGhAa5bAAA0AbFRAa8lAACMAa-VAABsAbEfAbBXAAEoAbDnAABeAABQAACSAAAgAbIbAAA0AbaRAbTXAbMVAABsAbSlAbPfAABgAbRnAABiAACwAABwAbVVAABsAbZlAbYjAADkAACuAABwAAAgAcLVAb6lAbfRAABsAbhPAAAkAbjhAACMAbtXAbmfAAAaAbonAABQAbsbAbrZAAAwAACwAABSAb1ZAbwbAAAwAb0nAbzfAABMAAAoAABSAb5nAb4jAADkAABAAACsAb8RAABsAb-PAAAkAcGhAcBjAAA4AcFbAcEZAAAwAAC8AAA8AcKbAcJZAAAwAACCAABOAc_lAcsXAcbRAcQfAABgAcSPAAAMAcaZAcVbAAAwAcXnAABiAcZjAADkAABWAAB4AcdhAACMAcnPAcgfAABmAcmbAcjZAAAwAcljAADkAAEaAABUAcrZAcqbAAAwAABUAAB4AcuhAACMAc4PAcxRAAAMAc3fAc0ZAABMAc2jAADkAAEaAAAWAc-nAc9ZAc8fAABMAAAWAAB4AAAsAdZXAdMPAdDRAAAMAdLbAdGZAAAwAdKhAdJjAAA4AAD-AACCAABUAdYZAdPbAAAwAdXRAdSfAACIAdWjAdVhAAA4AABwAAA8AABUAAB4AdrfAdqnAdhbAdehAACyAdgZAAAwAACCAdpRAdkPAAAMAdoZAdnhAACwAABwAAB4AABUAAAsAAAWAg-fAfNXAeGlAdxVAAAaAdzPAABmAd1ZAABMAeFdAd-RAd5jAAC4Ad7hAACMAd9bAAAoAACuAeEbAeBjAAA8AeDhAACMAABAAAAgAAB4AecVAeJdAAAWAeLZAACAAeNPAAAkAeVRAeQbAAAoAeUjAeThAAB-AACCAAA8AebbAeajAeZnAADCAADsAAC8AAAgAeudAejnAegPAADAAeihAABeAABwAetRAemZAACKAeobAAAoAeshAerjAAEmAAEIAAECAADQAe-RAexbAAAoAe9jAe4hAe1PAABAAe3ZAAB2AAB4Ae8PAe7ZAABkAACCAABwAAA8AfGPAfFnAfCZAABkAfEhAACsAACCAADQAfMZAfLhAfKnAACwAADQAABwAAB4Af9VAfQPAAAkAfoZAfdhAfUlAABMAfcRAfXjAAB-AfZdAACKAfbbAADeAAA8AAAuAfnRAfmjAfhbAADeAfjlAABMAflnAAEiAACsAABcAAAuAf8RAfzhAfsjAAB-AfwdAfvbAABUAAC2AfylAACMAADqAf7jAf6bAf3dAABUAf5nAADCAACsAAC2AABcAAAuAgddAgQlAgBZAABMAgDhAACMAgLPAgKRAgHbAABaAgJjAAC0AACuAAAuAgPbAgOjAAA8AABcAAC2AgcnAgThAABeAgbPAgaRAgXbAABaAgZZAACKAAEEAAAuAABwAABQAgplAggZAABMAgoPAgnRAgkjAAC0AgmhAACMAAEYAAAuAAB4Ag9nAg8bAgzZAgyRAgvhAACwAgxPAAAgAABwAAAuAg1jAADCAg7PAg6RAg5hAADKAACCAAAuAAB4AACiAAAsAhsdAhBZAACKAhXPAhOhAhFnAABeAhHlAACMAhJVAAAkAhNRAhMjAABAAADUAADQAhWbAhVjAhSRAABaAhUnAABWAACwAACkAAC-AhrXAhglAhbhAACMAhfbAhejAAA8AACkAAC-AhqVAhjnAAAsAhpjAhoRAhnbAABUAAC-AACaAADUAACSAABkAiYVAiXbAiElAhxPAAAkAh7ZAh0RAADeAh6XAh3hAACMAh5jAADgAABAAAAuAiDXAiCRAh_hAACMAiBnAABQAACwAACaAABkAiGPAAAkAiOZAiJRAADeAiNjAiMhAACuAADcAADUAiWXAiVRAiUhAiTjAAB-AADUAACCAACaAABkAAA6AjAXAi_bAiulAilZAikRAifPAAAgAihhAACMAijnAADiAABuAADaAitPAiohAACMAisRAirjAAC0AACkAADaAAB4Ai-RAi3PAiyZAAAgAi2hAi1jAABAAADUAACCAi9ZAi8hAi7jAACuAADUAABwAAB4AADaAAA6AAAWAoLHAmgPAk3ZAj6hAjTdAjIRAADoAjKVAAB4AjMlAACCAjQXAjPjAAEWAAD-AjSjAAEWAAD-AjbVAjWlAABwAjYbAAEKAjajAABqAAA8AjvXAjmRAjffAABkAjhlAAESAjjbAAAgAjljAABAAAA8AjofAABkAjubAjrlAAEAAjtjAACuAAD-AABUAj1lAjyRAAESAj0bAAEAAABUAj5fAj4nAACwAAAsAAAWAkSVAj9RAABsAkJXAkAdAAB4AkGlAkDfAAAaAkFnAABQAABoAkIfAABkAACOAkLbAAEKAkRfAkOdAAB4AkQlAACSAACWAAAoAkoXAkdRAkWfAABkAkYdAADoAkclAkbnAABiAABoAACOAkhdAkgnAADmAABoAkjfAABkAknjAkmlAADkAACOAAEkAk2lAkvdAksRAADoAkujAADkAACGAkzRAkyfAACcAAAWAk1jAADkAACGAACgAlxhAlMRAk7VAABsAlFXAlEfAk_lAABgAlBdAAEoAlDnAACsAADOAABKAlLdAlIlAAESAlKnAAEsAABQAACeAlgVAlXXAlQnAACsAlWfAlTlAAAaAlVdAAAWAADOAABKAlfbAladAAA0AlefAldnAAEMAADOAABKAACUAlsXAlpdAlofAlljAAEqAlnlAACqAAD-AABKAlrnAACsAADOAlwdAlvbAAA0AACUAACeAmffAmIXAl_dAl2RAAEoAl4VAAAWAl6bAAA0Al-lAl9jAADkAACuAADWAmHlAmCRAABgAmEVAAAaAmGjAADkAAEaAACCAmUdAmLbAAA0AmTRAmOVAABsAmSlAmRjAADkAACuAACgAACUAmeVAmXRAABsAmdbAmcnAmbjAADCAACGAABoAACUAACeAABKAoKXAnRVAmkRAABsAm-fAmndAAAWAmplAAAaAm3hAmwZAmtjAAB8AmvnAACwAADuAm2jAm1bAm0nAADCAADOAAAgAAC8Am9bAm8nAm7jAADCAABAAABoAABOAnQbAnBdAAA0AnJlAnEnAABQAnIZAnHhAAEAAABoAABKAnPZAnOhAnNjAACuAADwAACOAABKAADyAn1lAneRAnVfAABgAnddAnYnAABiAncZAnbhAACCAABoAABKAAByAnodAnhbAAA0AnnZAnkhAACCAnmjAADkAABAAAAgAn0fAnzZAnuhAntbAAEAAABUAnynAnxjAADkAABAAABoAAB4AAByAoJfAoCdAn5RAAEoAoBjAn8bAAA0AoAhAn_ZAAEWAAAgAABwAAD-AoIhAoHZAoGnAACwAAD0AAB4AABwAADSAAAqAqrfApeXAorVAoQlAAAaAoSdAAAWAokZAodhAoWPAABkAoajAoZRAAB2AAAMAocnAACwAAEIAojbAogPAABkAoiRAAAoAAAMAABCAoqbAopnAoojAADCAAD4AADOAAAwApFPAouZAABkAo6hAozRAoybAAAoAAAwAo5dAo2lAACqAo4nAACsAADQAADEApEbAo9RAAAoApDdApCjApBnAABWAABoAAA4AADEAAAwApdRApSlApJbAAAoApRdApQZApNhAACCApPjAAC4AAA4AAAwAAA2ApUbAAAoApcdApbhApaZApZnAACwAAD0AAAwAABwAAA2AAAMAqqPAqJVAp2ZApthApklAABwApsRApndAAB4AppbAAAgAprjAABAAAA8AAAuAp1RApwdAAB4ApybAAAgAp0lAACSAABCAAAuAqIRAp_hAp-bAp7dAABUAp9nAADKAADOAAAwAqHbAqCdAABUAqGnAqFjAADCAAA4AABoAAAwAAAuAqpRAqidAqZhAqSbAqPnAABSAqRlAABOAABQAqYZAqVlAACCAqXnAACwAABQAAAwAqhlAqgjAqdbAAA8AqfZAAC8AAAwAAA4AACgAqonAqnbAqmZAAAgAACeAACiAAAsAAAuAAAqArRPArQZArPbArChAq3dAqylAACCAq0VAAB4Aq2jAACuAADUAq9VAq6lAABwAq8jAACuAADUArBXArARAAAgAADaAAAWArOlArHdArGjAAA8AAA4ArLVArKjAAEeAAA4ArNRAAAgAADaAACOAAC-AABKAr5RArqVArpbAroXArflArYdAABUAreZArbhAADWArdnAABQAABoAABKArnhAridAABUArmZArljAACuAADUAABKAACOAAAqAAC-Ar4lAr3dAr2ZArvhAACCAr1nAr0jArzbAAA8AAC-AAA4AABoAABKAAByAADSAAAMAyClAwFdAt4VAszXAsAfAAAWAsCnAAAsAseZAsTbAsGRAABUAsIPAAB4AsQFAsLHAAAwAsNhAACCAsPjAAA8AABAAsShAACCAABoAsVhAACCAsdFAsYPAAB4AscRAsbHAADEAAC-AADKAABoAsqbAsphAsiRAABUAsoFAslHAABCAsnPAABwAACaAABKAACwAsyhAsxFAswHAsvjAAA4AADCAAC-AABKAACwAtRPAs-RAs3hAABwAs5ZAAB4As7bAABUAs9jAAD-AACuAtAZAAB4AtQHAtJFAtEbAAA2AtGhAABwAtIjAAD6AACuAtLhAABwAtPbAtOjAAA8AACGAACUAAAuAtnRAtUbAABUAteZAtXhAACCAtdFAtaHAADEAtcjAAD-AABcAAAqAtmHAtlFAtihAAEQAtkjAAD-AACuAAAqAAC2At3FAt2HAtvbAtshAABCAtujAAA8AABAAt1ZAtyhAACCAt0jAAD4AABAAAAgAAAuAAAqAwEXAvLPAuiRAuHhAt-bAABOAuAfAACqAuCZAACCAuGFAuFHAAAMAAC-AABKAuTZAuKbAAAgAuMfAABkAuSHAuPFAAAMAuRnAADmAABoAAC-AuZfAuWbAAAoAuYjAAC4AACuAuhFAucHAAAMAugbAufjAAA8AACkAAC-AABKAu2fAulhAACqAuvFAuuHAupZAABkAurbAACoAutjAAD8AACuAABsAu1jAuybAAA8Au0ZAABkAADeAAB-AvKbAvBZAu6jAAA8Au8hAACCAvAFAu_HAAAwAABsAAB-AvDjAAA8AvJhAvIFAvHHAABCAABsAABKAACmAADMAwDFAvuHAvXhAvQbAABCAvSZAACCAvWfAvVRAAEOAAAgAACQAvhZAveRAvbbAAAwAvdnAADIAADGAvgjAAD4AABAAvtfAvobAvljAAA8AvnRAAAoAABAAvsRAvrjAAC4AACuAAAgAACQAwCRAv5fAvyjAAC4Av4hAv1ZAACCAv3bAAAoAAEKAABqAwBbAwAZAv9hAACCAv_jAAA8AABqAACQAAC-AABsAAAkAABYAxLVAwKXAwJfAAAaAAACAwsPAwfRAwOhAABwAwYFAwRHAAAMAwXbAwUZAAAgAwWjAAD-AAEWAAA0AwenAwdZAwcfAACSAAACAACKAAAEAwrfAwiZAACSAwqFAwpHAwmjAAD6AwohAABwAAEcAAAuAACKAAACAxKZAxDRAxCnAw5bAwyhAADWAw0jAAD-Aw4HAw3FAAAwAAAqAABcAxBHAxAFAw9hAAEQAw_jAAD-AAEUAAAqAAA0AAAEAxJbAxIFAxHHAAAwAAAuAAAqAABIAABGAyBXAyAfAxpPAxcRAxRhAACqAxXFAxUHAAAMAxWbAAAoAAA0AxbnAxaZAABkAACKAAAEAxonAxfZAABkAxnFAxihAACqAxmjAxlHAAD8AABsAAEaAACKAAAEAx1RAx0nAxzZAxubAAAoAxyHAxxFAACIAAAkAAA0AAB4AAAEAx_FAx-HAx9nAx8ZAx7bAAAwAABUAAB4AAAEAABsAAAkAAACAABYA0qfA0pnAziXAyvdAyIVAAAWAyaPAyLZAABkAyRbAyORAAAoAyQjAABWAAD-AyThAACsAyZFAyYHAyXRAAAMAADWAAEAAACMAyuhAyljAyebAABWAygZAACwAykFAyjHAAA4AAEKAAAkAytFAysHAypbAACYAyrZAACwAAEeAADkAAAkAABwAzFZAy6bAyzhAACwAy1RAAAoAy3PAABkAy5jAADCAABAAy8hAACwAzEHAy_PAABkAzDRAzCFAACIAACMAABOAAA0AzRbAzQhAzJPAACsAzPFAzMHAACyAzORAAAoAADoAACKAACCAzhHAzWPAzVhAACsAACCAzgRAzfFAzeVAzdhAzcjAAA4AAA8AACCAAB4AACKAAAgAAA0A0KhAzvbAzmjAADCAzuRAzpPAADKAztFAzsHAACyAADkAAAqAABEAzxZAACwA0BPAz8RAz3dAz2VAABuAABYAz7FAz6HAAAMAAA0AACKA0AVAz_dAABuAABIAABYA0JdA0IFA0HHA0GjAAA4AAEgAAC2AAAqAABGA0oPA0dRA0cFA0TbA0QHAAAMA0SjAADCAADkA0VHAAAMA0bdA0aVA0ZZAAB4AAEAAABYAAA0AACMA0nVA0mjA0hbAADCA0ldA0kZAAB4AAEGAABIAABEAABYAAA-AAAKAAAG"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0818
