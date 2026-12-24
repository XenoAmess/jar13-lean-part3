module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 384, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [68, 80, 129, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [129], [130], [68], [132], [257], [516], [136], [513], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49203, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540723, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨792, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨660, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨83, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨50768, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨542288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542211, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543744, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788048, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2376, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14544, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨542024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296264, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12696, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨12308, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1188, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨711, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1584, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2244, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨2563, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨12928, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨55424, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨546944, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨197248, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630804, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨696320, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨843, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨53704, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53891, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414336, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨327716, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330820, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1320, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨21632, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨196628, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨53968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240676, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨592932, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨548944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426064, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198180, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨632356, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨589892, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2640, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36932, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13860, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨20516, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨198864, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨27728, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨57424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨693796, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨673280, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨692864, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨39040, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328832, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨50372, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341504, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39972, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405540, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨299044, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨246992, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨669824, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787652, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨197808, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417792, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨352896, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨25252, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨615040, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606244, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨607360, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨362624, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51364, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨542884, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329952, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨27232, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨223456, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨13488, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨592000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799952, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38112, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294963, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300160, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨354884, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨224324, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨199236, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨295008, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297984, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41668, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296132, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨304640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨918212, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨549572, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨541892, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656068, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426692, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919700, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551060, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨672420, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨393892, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨428180, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59540, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788644, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303780, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨303152, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨304276, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨25748, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨671792, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨672916, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨14916, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨394388, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨413716, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨656992, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨929860, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544836, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22036, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨21168, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨631424, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨631984, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨607764, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨329236, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨606896, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55828, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238816, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237636, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360516, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363028, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222336, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨247364, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221220, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨247984, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406656, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AZadAJRVADoPABdFAAGLAAAsAAgNAAJnAADiAALfAACMAAVTAAOJAAAKAAQbAACkAAUjAATlAACAAAD6AABCAAXXAAAyAAfjAAebAAbZAABSAAdhAAEsAABqAABgAACcABAlAArTAAkbAACkAAmjAACAAAoZAABSAAqhAACIAACKAA1XAAufAAAqAAwnAAAUAAyZAABSAA0hAACIAABqAA_JAA4jAAEGAA6bAAD-AA8ZAABSAA-hAACIAACKAABsABSJABRnABETAAAKABGXAAAUABIbAAD-ABQfABLhAACyABNZAABSABPjAAECAACKAABgAAAWABcfABVXAAAqABbTABanABZjAACCAADwAAAWAABsAADUABfZAABSACdhABinAACyABklAACIACMLAB5JABwNABpfAAAaABrXAABaABtTAAAwABvjAACiAABuAByTAAAwAB0jAACiAB4XAB3fAAAqAABwAACcACDNACCbAB9XAABaAB_TAACkACBjAAEsAACcAAAoACLbACGTAACkACKXACJfAAAqAABwAABsAAAoACcfACVbACUNACRJAAB6ACTjAAEsAADwAAAWACbjACaNACZJAACYAAAoAAAWAACUAACWADPNAC6JAClLACinAAAEACkfAAAaAABqACxfACobAAB6ACwlACrXAAAqACtTAAAOACvjAABiAACKAABMAC5nAC0TAAAQAC2XAAAUAC4bAABeAABgAABqADALAC9nAAAEAC_fAAAaAABqADOlADNbADETAACkADKXADHfAAAqADJnAAAUAABqADMjAACoAABUAAAoAABMADnfADSXAAAqADaTADVbAACkADZjADYnAACCAABoAACKADmjADlJADgLADfbAAA8AAEEADkbADjlAACoAABMAAEEAABsAADSAABwAF0TAEVXADsnAAAUADufAAAqAEANADxbAACkADzJAABsAD_jAD6hAD3FAADSAD5ZAACgAAAoAD8LAABaAD-lAACAAAD6AABCAECbAACkAEUJAELFAEGLAAAwAEKlAEJjAACAAABCAAAWAEThAEOLAAAwAESlAERZAAB-AABwAAAWAABoAACmAFNNAEsnAEZJAAAQAEbLAAAEAEdjAACCAErlAEkZAEhhAAB-AEjFAAEOAABUAEmbAACkAEqFAEphAABoAACKAAAoAADwAFEfAEvJAAAOAE5lAEybAACkAE4hAE1FAAEoAE3ZAAB-AAAoAADEAFBFAE8LAAAaAFAjAE_hAAEuAADEAADwAFDLAAAaAAD2AFMZAFLhAFIjAACgAFKbAACkAABCAADEAACGAFzFAFgJAFRLAAAwAFblAFUZAAEQAFWhAAEaAFYbAACkAFajAACAAACKAFfhAFenAAEYAAAWAAC8AFibAACkAFyZAFlLAAB0AFrlAFohAAB-AFqjAACAAAB2AFxfAFwhAFvnAABqAAAWAAC8AACmAAAgAAAyAHaXAGpNAF4LAABaAGMlAF7fAAAqAF9nAAAUAGHbAGAjAACoAGGhAGDJAAB4AGFFAABOAAAKAAA-AGLhAGKZAAB-AAA2AAEUAGcJAGPbAAB4AGZFAGSnAAAUAGUfAAAqAGYhAGXjAABUAABCAAEUAGbfAAAqAAD4AGoFAGffAAAqAGhnAAAUAGnbAGmhAGljAADQAADwAAEeAAD6AAAKAGrfAAAqAHHFAGunAAAUAHAbAG3LAGyZAAB0AG2jAG1hAAEwAABqAACEAG_lAG6jAACoAG-ZAG9hAAB-AAA-AACEAAAWAHGhAHFJAHEjAABUAABCAACmAAEUAHPlAHKnAAAUAHObAHNjAACoAADkAADYAHZjAHYLAHXJAHUnAAAUAHWbAAA8AADYAAAKAADUAADmAIkNAIFfAHeLAAAaAHwJAHhbAAB6AHvZAHkFAABwAHqlAHnhAAB-AHpjAABiAAA-AHunAHthAABqAABMAAD2AAA2AIEFAH7hAH0ZAABwAH6bAH3jAAEmAH5lAAEoAADwAAA2AIDjAICnAH_ZAABwAIBbAABCAAA2AADEAAA-AAAKAIbnAIILAAAEAISlAIRZAIMFAAEOAIQJAIPbAABeAABgAAAKAACGAIWFAIVhAABoAAC0AIaJAIZbAABeAABgAAAKAIjjAIihAIhbAIgZAACKAACGAABgAADEAACcAJQFAJPJAIyLAItjAIqbAAA8AIsZAAB0AAA2AIvZAAB0AIxbAAA8AAA2AJGhAI9ZAI2jAABUAI6fAI5nAABqAACcAI8lAAB-AABuAJFfAJEbAJBjAABUAJDnAABAAACcAAA2AACGAJOlAJNjAJKbAACoAJMZAAEIAAA2AAA-AAC8AABsAAAyAQpLANKlAKtFAJeNAJXfAAAaAJZnAAAEAJbhAABMAJdZAAB0AABqAJ8JAJhjAADwAJ1PAJkTAAAKAJuXAJnfAAC2AJpnAAC4AJrZAAB0AJtbAAA8AABCAJwbAAA8AJyZAAB0AJ0hAABMAACKAJ3ZAAB0AJ5bAAA8AJ7hAABMAACKAJ-ZAAB0AKSPAKHTAKCbAACsAKEhAABMAKGjAADuAACKAKRXAKKnAAC4AKMfAAC2AKQbAKPhAABMAABqAACmAABsAKibAKVhAABMAKfXAKcTAKZfAABgAKbnAAC6AABqAKejAACoAAA-AKhjAACoAAB2AKsXAKlhAABMAKrTAKqfAKpjAABuAACKAACmAAA2AAAgALVNAK4JAKxfAAAaAKznAAAEAK1bAAA8AK3jAADwAABCAK6fAAAaAK8nAAAEALQbALNhALGPALBTAACqALDXAAC8ALFjAACoAACcALMTALJXAAC-ALLZAAB-AACGAAAKALPjAACoAABUALUhALTZAAB-AAAoAABAAMVJALYbAAA8ALuTALbjAADwALlhALePAAEeALkXALhfAAEkALjZAAB-AABwAAAyALtfALoXAAEkALsPALrZAAESAACKAAAyAAEmAMKPAMBXAL4fALzZAAA4AL1hAAC0AL3jAADwAACKAL8nAL7ZAAA6AABwAMAhAL_ZAAB-AABwAABoAMDjAADwAMJfAMIhAMHZAAB-AAEEAADSAABgAMMjAADwAMUfAMTXAMShAMRZAAB-AAA2AAA-AAAyAADYAMzPAMmZAMZhAAB-AMhXAMcfAAA4AMgbAMfjAACoAABUAACmAMlTAMkjAABKAABUAABsAMybAMvhAMqTAACqAMuXAMtfAAC0AABwAABsAMxjAACoAABUAAAoANJTANIXAM_bAM4jAACoAM-hAM7ZAAB-AM9fAABgAABwAABUANHfANGZANDhAAB-ANFjAABuAABUAAAoAACmAAAyAAAKAPCfANNNAAAaAOJPANqXANZTANSZAAA4ANUFAAC2ANWJAAEkANYbAABgAAAoANbZAAA4ANdFAAC2ANlJANkjANhnAAEAANjhAAEyAABoAACAANphANonAADEAAAYAAEaAOCTAOBnAN2hANvbAACuANxJAAEcANzFAACwAN1ZAABqAAAoAOAFAN5JAAAKAN7ZAAB0AN9bAACsAN_jAADsAACKAABOAAAcAOIJAOHnAOGjAAEAAACAAAAcAABsAOtFAOYJAOXhAOObAAA8AOQnAACwAOWXAOTTAAEkAOVZAAB0AAA2AAAcAACIAOoTAOjXAOcbAABgAOeZAAB0AOihAOhnAACwAADGAACIAOnhAOmnAACwAAAcAACIAOshAOrnAACwAAAYAACIAO3JAO2nAO1XAOyTAAEkAO0jAAEAAACAAAAyAACeAPBTAPAXAO_nAO8bAABgAO-jAACcAAEGAACeAAAyAAAKAQWPAP3TAPUnAPJFAPIXAAC4AADWAPTXAPMNAAAEAPQJAPPhAADEAAEoAPSbAAC6AACmAADWAPeFAPXbAACsAPdXAPaNAAAyAPcJAAAKAACmAAAcAPqNAPpXAPiJAABsAPkbAAC-APohAPnjAAA-AABCAABAAAAcAP2hAPvJAPuZAAESAABwAP1bAP0XAPzZAAA2AABwAAAcAACmAABoAQVXAQEnAP7FAAC4AP9NAAAEAQBJAQAbAAA8AADcAQDhAADEAAEaAQQNAQPbAQIJAAA8AQKFAAAyAQOhAQNjAADAAACAAAEaAADcAQUJAQTbAAA8AADcAAAYAADWAQaFAQZZAAB0AADMAQoNAQnXAQiTAQfJAABsAQhbAAC-AAD8AQmJAQlbAAA8AADcAAAKAADWAADaAWVlAUKPASpTARgXAQ3fAQwZAAA4AQybAABgAQ0jAABuAQ2hAAC0AACKAQ_bAQ6nAAC6AQ8ZAAA2AQ-hAACqAABqARNjARGFARDNAAAyARFJAAAKAACmARIZAABKARMNARLJAABsAAAoAABwARXNARQFAAAyARSJAABsARWhARVZAAB-AAAoAABUARbhARanAADEAABCARfFAReJAAAKAACmAAEmASoNASFFARsbARlfAADYARnnAADgARpZAAA2ARrhAACqAABqAR2jARvZAABKARxhAAA-ARznAADeAR1fAADmAABqAR8ZAR5fAABwAR7nAAEOAABCASEhAR_JAAAKASBfAAEoASDnAABoAABCAACKASRbASIhAACqASOJASLfAAB6ASNZAAA2AACQASQjAACoAABUASbZASUhAAB-ASWjAABKASafASZJAABWAABUAABYAShhASgJASffAACSAACQAAAoASnfASmJASljAABiAACKAAAoAACQAABaATdXAS-ZAStfAAA4ASvnAAA6AS9JAS4jASzFAAEIAS1hAAB-AS3bAACoAABmAS8NAS7bAAAgAABCAAEKAAAwATSFATRJATCNAAAyATKjATFfAADyATHnAADoATJhAABUAABqATQnATNbAADqATPhAADEAACKAAEKAAAwATcbATVjAACoATbhATYfAAC0ATanAADEAAB8AABkAAByAUJNAT0FATzJATqbATjfAAB6ATlZAAAoATnnAABeATpjAACoAACcATyfATtZAABwATvhAAEoATxjAABiAACKAABgAAAwAUIJAT_bAT4fAAB6AT-ZAT7hAAB-AT9jAACoAABkAACQAUHfAUGZAUDhAAB-AUFjAABiAABkAAByAABgAAAwAABaAWUFAVVNAU0JAUbbAUQfAAB6AUSZAAAoAUaXAUVTAABsAUXjAACoAUZnAABeAACEAACGAUnZAUehAAB-AUgfAABwAUinAAEOAUmTAUlXAABsAADEAAEUAUzTAUqXAABsAUuhAUtfAAEoAACGAUyfAUxjAABiAACKAACGAAA2AVAhAU3ZAAB-AU_bAU-TAU7XAADOAU9fAAEoAACGAAAwAADCAVUTAVLZAVEnAAEOAVKXAVHbAAEEAVJfAABwAAEWAADEAVTbAVQXAVPjAACoAACiAVSjAACoAACiAADCAAAwAV9JAVkZAVZjAAEIAVbhAAB-AVjTAViXAVfbAAAoAVhfAAEgAAEiAABaAAA-AV8XAVvTAVufAVpjAABuAVrbAABgAVthAAEqAACKAADIAVzjAVybAACoAAA2AV7fAV6bAV5hAV4nAABAAAEKAAA-AAA2AADIAABaAWTXAWSTAWJbAWCjAACoAWEfAABgAWIZAWHhAAB-AACiAADIAWRfAWQZAWNhAAB-AWPjAABuAACiAADCAACmAAAwAABaAAAsAYrfAX2PAXJTAWsXAWbZAAA4AWdbAABgAWnFAWgNAAAyAWiJAAAKAWmjAWlnAACcAAAWAADwAWrjAWqhAAA-AABMAACUAXINAW5FAWwbAADYAWyZAABwAW0JAAAKAW4jAW3nAADkAAAcAADwAXDJAW8bAAB6AW-ZAABWAXChAXBjAAA-AACUAABMAXHhAXGjAAA-AADwAABMAABaAXhXAXMZAAA4AXgJAXXbAXQNAAB6AXWnAXTFAADqAXVhAADEAABMAAAWAXfFAXehAXbNAAAyAXdjAABUAACAAACOAAByAAAwAX1NAX0JAXlbAAB6AXtFAXoZAABwAXshAXrjAABUAACAAACOAXzhAXyZAXxnAABqAAAcAAByAABMAAAwAABaAYqFAYLNAYCJAX7bAAB6AX9ZAABwAYBhAYAjAABUAAE0AACIAYKhAYFZAABwAYJbAYIjAAEmAADwAADCAACIAYdJAYcXAYXTAYQbAABgAYSZAAEgAYWjAYVhAABUAACIAAE0AYbjAYahAABUAACIAACAAABaAYpTAYoXAYhbAABgAYnZAYmhAYlnAABqAAAWAACIAADCAABaAAAwAAAsAZZNAZAFAY_XAYwPAAAyAY4TAYzJAABsAY3bAY2ZAAEEAADMAAD6AY-JAY9ZAY8bAAAoAADcAADMAAAwAADWAZYPAZPTAZOXAZFJAABsAZNbAZMhAZJnAACuAZLZAAA2AACWAABMAAD6AADWAZXXAZWJAZVZAZUbAAAgAADcAACWAAAwAADWAAAsAADUApkVAiNLAcilAaNfAZgNAADUAZ6FAZjPAAAsAZtTAZmXAADWAZoJAAAwAZqZAACWAZsbAADcAAAgAZvXAADWAZ5JAZybAAD6AZ0hAABMAZ4nAZ3ZAACWAAA2AACuAABsAZ8XAADWAaMPAaFTAaAJAAAwAaCZAADMAaEbAADcAAAoAaLJAaIbAAD6AaKZAADMAAEEAABsAAAyAbDPAaQFAAAsAawNAafJAaUTAAAwAaWXAABaAaebAaZZAADCAabhAACIAadnAAAWAABqAABgAahXAABaAanTAakjAACAAamhAACIAABUAavbAauZAarjAAE0AathAACIAABUAAEgAABgAa6JAazhAACIAa5ZAa2bAADCAa4jAADwAAEmAABwAbCbAbBZAa-hAACIAbAjAAE0AABUAABwAAB6AbxTAbaXAbHNAABaAbJJAAAwAbZbAbSFAbNhAABMAbPZAAByAbRnAAAcAABqAbYZAbVhAACOAbXjAACAAABUAABwAAB6AbwZAbdJAAAwAbnbAbgFAAByAbihAACOAbmNAbljAACAAABUAAAyAbvNAbqnAAAWAbuFAbthAABMAADEAADqAAB6AAA4AcPXAb0NAABaAcEFAb7JAb4hAABMAb6jAADwAAA-AcDbAcCZAb_hAABMAcBjAACUAAA-AABWAAB6AcObAcNZAcMJAcJjAADwAcLnAAAcAADkAAAKAABwAADYAchZAcgbAcXFAcUjAACUAcWhAABMAAA-AcfNAceJAcbjAADwAcdnAAAWAACcAAAKAAAyAABgAAA4AeuPAclFAAAsAdlNAc-JAcpXAABaAcrTAAAwAc1bAcufAACmAcwZAADCAc0hAczjAACiAABuAAB-Ac9jAc8fAc5ZAADIAc7hAACiAAB-AABgAACoAdYZAdBXAABaAdPTAdMjAdFfAADIAdHbAAA2AdJhAAA-AdLnAAEKAABAAdObAAA2AACoAdRfAADIAdXjAdWbAdVhAACKAAEqAABgAABuAdkjAdjhAdcTAAA-AdeXAABaAdibAdhfAAEiAAEgAAAoAAB-AAEIAeHJAd8hAdpTAAAwAdzZAdsbAADCAdwXAdvjAACiAACoAdyjAACiAACoAd7nAd2XAADEAd6bAd5fAAEWAABwAAEEAAEOAeGZAd_bAADCAeBTAAAwAeFXAeEfAACGAAEoAADOAAB-AehbAeWZAeLTAAA2AeVXAeShAePfAACGAeRjAACKAABiAeUfAACGAAEoAABsAeghAeffAeenAebTAAEUAedXAADEAABsAAEOAABwAAB-AetfAesZAelXAACGAerTAeqjAepnAACEAABeAACoAABsAAAoAAB6AgQTAfdXAeyNAABaAfIFAe1JAAAwAe_bAe4fAABgAe6ZAAByAe-hAe9jAABkAABiAAB-AfHfAfCZAACQAfGhAfFjAABkAACoAAB-AAB6AfKJAAAwAfUbAfNfAABgAfTZAfShAfRjAACKAABiAAEoAABwAfcfAfbZAfanAfZjAACcAACoAABeAAAoAAB6Af9ZAfqFAfhbAAByAfpjAfkhAABkAfofAfnnAAB8AADEAAC0AACoAfsJAAAwAf8NAf1jAfwnAAEKAf0bAfzhAACKAADEAADqAf7fAf6nAf5hAABqAABUAADoAADyAAAyAgPfAgOnAgBJAAAwAgHjAgENAAEKAgGbAABCAAAgAgNFAgMhAgLbAABmAACoAAB-AAEIAAA6AAA4AhaXAgTNAABaAg3FAgsbAgjZAgehAgZfAACQAgbJAAAoAgdjAACKAABiAggJAAAoAgifAACQAACSAgrhAgqjAgnfAABYAgpJAABUAABWAABKAAB-Ag2hAgxJAgwjAABUAACoAg1fAg0ZAACQAAA2AAB6AACqAhRbAhIjAhDZAg8hAACKAhCJAhBfAhAnAABCAABoAAEoAAAKAhHfAhGnAABCAAEOAABwAhQZAhPhAhOnAhNfAABqAADmAADeAAA-AABKAhZfAhYnAhXZAhWhAABqAACqAAA2AADgAADYAiEfAh9bAhwjAhnNAhkhAhhFAAEmAhjJAACmAAAKAhmnAABCAADEAhvFAhuJAhrhAABUAhtZAAAoAAB-AABsAAAyAh4FAh3ZAh0NAABwAh2JAAAoAABsAABKAh8NAh7JAACmAAAKAAAyAiDnAiCZAiBhAABqAACqAAA2AAC6AiMZAiLbAiKjAiJhAACKAAC0AABuAABgAAA4AltlAj2fAijPAigFAiTNAADaAiVXAADWAibTAiYJAAAKAiabAADcAAA8AifJAiebAAD8AAC-AABsAiiZAADMAAB0AjDTAimXAADWAi4nAitNAiqJAAAYAisbAADcAAA8AivbAADcAi3JAi2FAizhAAEaAi1jAACAAADAAAAyAAA8AjCFAjBNAi-JAi9hAAEaAADEAjAbAADcAAA8AAAEAAC4AjnnAjeFAjTNAjIhAABoAjQJAjLbAACmAjNXAAAcAjPZAABwAAA2AjSZAABwAAESAjVXAAAcAjdJAjcbAjZhAABAAjbjAABCAAA-AAC-AABsAjmbAjhXAAAcAjlNAjkJAACmAAAKAAAyAACsAjzFAjqXAADWAjyNAjvJAjubAACmAAC6AjxhAAEoAADEAAAEAj1XAADWAAC4AlsNAkxPAkOFAkFJAj8TAAAKAj-XAAAyAkAnAACeAkEbAkDjAAEGAACcAABgAkHnAACeAkJXAAAyAkNTAkMjAACAAAEAAAEkAkkJAkVTAkShAACIAkUnAAAYAACwAkbXAkYhAACIAkanAAAcAACwAkjbAkiZAkfhAACIAkhnAADGAACwAAB0AABgAkmhAACIAkwbAkvnAkqXAAAcAkuTAktZAAA2AAB0AAEkAACwAAA8AlRXAk6TAk1JAABsAk3nAAAcAk5jAACAAAEAAk8nAAAcAlIhAk_FAABOAlHJAlGZAlFbAlEjAACKAADsAACsAAB0AAAKAlQbAlPJAlOFAlNZAAAoAABqAACwAAEcAACuAljTAliZAlhFAlaJAlXhAAEaAlZnAAAYAADEAlcjAACAAlgnAlfhAABoAAEyAAEAAAC2AAA4AlrZAlqFAlpJAlobAAAoAABgAAEkAAC2AAA4AAAaAoLFAnkNAmlJAmIPAlzTAAAKAl1XAAAyAl_bAl4fAACmAl6ZAAAoAl-hAl9jAABUAABuAAB-AmHjAmChAABUAmGZAmFfAABwAABgAAB-AACoAmWZAmLbAAAoAmPhAmOjAABUAACoAmVTAmSXAABsAmUfAABwAAC0AACqAmkhAmdXAmaTAABsAmcjAABUAABKAmjfAmgbAACmAmijAABUAACoAAA4AAB-AnjbAnOTAmzPAmyjAmrfAADYAmtXAAAyAmvhAAA-AmxZAAA2AAB-AADwAm9XAm8jAm3fAABgAm5hAADSAm7ZAAEEAAB-AADwAnHfAnEnAnBhAABoAnDZAABwAAB-AnGZAABwAAA6AnNZAnMhAnLjAACKAADwAAC0AAA4AnijAnZhAnSfAAEmAnYXAnVPAAAyAnXZAACKAAESAAEkAnhPAncXAAAyAngfAnfZAABwAAB-AAEkAAEeAADwAAA8AoCJAoBfAoAnAntbAnqhAABAAnsZAAAoAAB-AnxhAnwjAABUAACoAn5PAn0TAAAKAn4XAn3ZAACGAAB-AAC-An_TAn-XAn9jAACcAACoAAC8AACqAAAEAAAaAoKfAoJnAoIbAoHjAABCAADwAAA8AAAEAAAaApbNAo-JAo9ZAoqPAobbAoSXAAAgAoahAoVTAAA2AoXfAACmAoZjAACKAABuAABMAophAogXAofjAAB2AACoAokTAojjAAA-AACoAoofAonnAABqAAC6AABgAABMAo2TAotXAABsAo1nAo0fAoxbAACmAozhAABqAABMAAC2AAC4Ao8bAo7hAo6jAACKAADuAABMAACsAAB0ApajApHPApGZApFbApEhAACKAABMAAA8AAB0ApZTApQXApPbApOZApNhAACKAABMAAB0AAA8ApYfApXnApWZApVbAABCAAA8AAB0AAC4AAC2AAAKAADwApjfApinAphhApgZAABqAAB0AABMAAAEAAAaAvOPAtDTAreXAqVNApqFAAAyApsJAABsAqKLAp3hApwlAAC8ApyjAAA-Ap2bAp1ZAAA2AAEIAACoAqBZAp6fAACGAp8bAAA2AqAjAp_nAACcAABAAABUAqJjAqGfAqFlAABuAAB-AqInAACcAABqAABUAqQjAqPZAqObAAA2AAA8AAB0AqUbAqTZAAA2AAB0AAA8Aq1fAqgnAqZjAACcAqbhAADEAqdbAABgAqfZAACGAACKAq0LAqrlAqoFAqlJAAAKAqnbAABgAABeAqqhAAC0AABoAqtZAACGAqzFAqwJAAAKAqybAABgAABeAAEOAAAEArdLArMJAq5FAAAKArDhAq8jAAA-Aq-nAADEArCZArBbAAA2AABCAABwArLZArGbAAA2ArKjArJlAADwAAEoAAEmAABwArcbArPZAAA2ArbFArWlArTnAAD2ArVhAABMAABqArahArZjAAA-AABiAAB-AABwAAB6AAAaAsQNAsPfAr0FArtlArkjAADmArmLAADUAroJAAAKArsnArrbAADYAAA8AAAUArznArwbAADYAryjAADkAACoAAAUAsOnAr9bAr4hAAEUAr6JAACmAr8jAABCAABUAsHLAsAlAAAWAsGjAsDZAACEAsFhAAA-AAB-AACoAsNZAsKjAACEAsMhAABqAAEwAAB0AAAUAAAqAtCLAsvlAsgJAsVFAAAKAsffAsenAsZbAAD6AsbhAAEeAsdjAADwAADQAAAUAAAqAsubAslFAskfAAD4AAAqAstnAssfAsphAAEUAsrjAABCAABUAAAqAAAUAAB4AtBfAtAnAs3bAs0hAAEUAs2ZAAA2AAB-As_jAs6hAAA-As-JAs9FAAAKAABOAAB4AACoAAAUAAAqAABaAujXAtsNAtHFAAAyAtbJAtabAtLZAAAgAtZLAtUlAtPfAACmAtRhAAC8AtTnAAAWAABqAtYhAtXjAAB2AACAAAB-AAB0AACkAtrLAtilAtfhAAC8AthnAAAWAAEYAtqZAtphAtobAtnjAACKAACAAACkAAEaAAEQAAAwAuOnAt3fAtwZAACGAtyhAADEAt2jAt1bAABCAACkAACgAuNJAuElAt9FAt8LAAD2AAAaAuDLAuAjAADwAuChAADEAAEuAAAaAuMbAuHhAADEAuLFAuKZAAAoAAB-AAEoAACkAAAOAuiJAuhLAugjAuTlAADwAubZAuabAuXFAAAoAuZhAACKAABoAACkAufhAueFAABUAAEOAAB-AACCAAAEAAAQAvNnAvMfAu7NAu6bAupJAACmAuzFAushAABoAuyLAuvlAAAWAuxZAABwAAB-AAAwAu5LAu2lAAAWAu4jAABCAACAAAAwAACkAvLbAvKJAu_jAABCAvFhAvELAvDlAAD6AACAAABaAvJFAvIZAAAoAACgAADSAABsAACkAAAqAAAUAxaFAxZZAwchAvrNAvUfAABwAvqXAvjTAvYjAADSAvaJAABsAvgLAvdbAAEEAvflAABMAACoAvibAAEEAAA8AvpbAvmjAACKAvonAABoAACCAACkAAAqAwBJAv8LAvvlAABMAvxbAAAoAv7TAv2XAv1jAABUAACoAv6fAv5nAABqAAAUAAAqAACkAwAnAv_fAABqAAAaAAAEAwXLAwMfAwFnAABqAwLTAwKXAwJbAABgAABeAAAUAAAQAwWbAwPlAABMAwVXAwUTAwTjAACKAABiAAAOAAAqAAB6AwbnAwafAABqAAAaAAAEAxYnAxXlAwwLAwhfAACWAwpbAwkjAACUAwmNAAAWAwoJAAAoAACYAwrNAAAWAwvJAwujAADwAAEsAAB6AxEJAw7NAw0bAAAoAw6TAw3XAABsAw5fAABwAAAqAACkAw9bAAAoAxDXAxCTAxBjAACcAAEsAACkAABaAxONAxNTAxMjAxJXAACcAxLfAABwAAAqAACiAAAwAxWfAxVXAxUTAxTjAABuAACiAAAwAABaAAAaAACIAACyAABSAyyLAyZNAx6lAxpJAxgfAADUAxoXAxjTAABsAxlnAAAWAxnjAADwAACCAAAqAxrnAAAWAx5TAx4XAx3bAxwfAABgAx2hAx1ZAx0jAACKAAECAABSAACyAAD-AAAUAAAKAyQTAyHXAx-JAABsAyGjAyFbAyEZAyDhAACKAACIAABSAAD-AAEGAyPfAyOnAyNZAyMhAABqAACIAABSAAAUAAAqAyYbAyXjAyWZAyVhAACKAACIAABSAACAAACkAyxnAywfAynTAymXAyfjAACcAyhbAABgAylZAykhAABqAAEsAABSAAAyAyvJAyubAyrjAABCAytlAAD6AACAAACkAAAKAACMAADiAAAs"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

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

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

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

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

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

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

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

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2120
