module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1920, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [130], [132], [258], [136], [257], [514], [260], [516], [72]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24579, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786435, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786480, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨279336, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533288, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787240, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1320, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨6528, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨279832, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨660, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨285848, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19584, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6808, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨279204, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨28712, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨535680, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98496, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨29836, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨226432, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196992, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨6932, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨164160, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨29952, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨345216, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399380, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨164044, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨25748, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410764, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨189528, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393240, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨279700, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11020, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨193600, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨10260, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1188, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1175, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨21644, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218240, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨12312, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨328460, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327700, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨222360, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334592, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨196620, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨333848, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨25880, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18468, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20520, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨281216, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨608256, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨282648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨19120, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98636, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨345356, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344100, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393868, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨328320, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨21296, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12940, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨208176, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11440, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨111180, ⟨[(1,7), (2,7), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨339980, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨10880, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨665984, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨224512, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215856, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨216320, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412032, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨280596, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨197800, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨340352, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨348544, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1539, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨19724, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328880, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨13616, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨341284, ⟨[(1,7), (4,7), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨852004, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329252, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨852392, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19988, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341160, ⟨[(2,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13864, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨394792, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨335400, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨7336, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨787736, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25252, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335152, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨394544, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨924800, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨400560, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨400000, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨221988, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨853120, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197924, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨7460, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨328088, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393620, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨403840, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨10648, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨280984, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨12692, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨283028, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨787108, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536996, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197272, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨191564, ⟨[(3,5), (4,5), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403468, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨197396, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨534952, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨917924, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22040, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535820, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404772, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨537856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787604, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221864, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598424, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨18856, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610688, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨611092, ⟨[(1,7), (3,7), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206872, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨656920, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222484, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210096, ⟨[(3,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨597528, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663060, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AYulAJxdADCVABPPAAsJAAHFAABWAAXHAAKRAAAcAAMTAAAWAAOLAAAGAAQZAACIAAShAABCAAUjAABSAAWXAAAiAABAAAZhAABCAAbTAAAWAAfRAAejAAA-AAB2AApbAAiLAAACAAojAAlZAABcAAnXAAAiAAAoAAB2AArXAAAiAABYAAuTAAAWAA4RAAxZAACaAAzXAAAiAA1hAABCAA3jAAA-AABAAA6hAABCABOHABHZAA-FAABmABGjABBLAAB-ABDbAABcABFnAACGAAAEAAEGABJXAAAiABNFABMjAABMAABAAAA4AABOACBRABSTAAAWABqJABVHAAAcABXLAAAGABZZAACaABjXABcFAAC0ABejAAA-ABihABhbAABqAACcAAB2ABpFABmhAABwABojAAA-AABAAAAoABsZAACaACAFAB1HABwhAACOAByXAAC-AB0jAAA-AABAAB_XAB8hAB5LAAB8AB7bAABqAABsAB-jAAA-AAEAAAAkAAAeACDTAAAWAClJACcbACHLAAACACRHACKZAABsACQXACNhAABqACPjAABSAAA2AAAaACbFACUXAABeACaZACXjAABcACZhAABwAAA2AAAaAAAMACkXACfFAAC0ACjHACiZAACIAABUAAAMAACmADBHADAFACzZACqLAAB-ACwbACtjAABcACvhAACkAAA2ACyXAAAoAACmAC_XAC6hAC3LAAB8AC5bAABqAABUAC-jAC9bAAEEAABUAAA2AAAaAAAeAABOAGGLADFJAAAGAEbTADgPADJFAAAmADLXAACAADXHADORAAAOADQZAAB-ADWbADThAACWADVjAACQAABAAABeADfZADahAACWADejADdbAABcAABeAAB2AAAoADwHADjRAAAOADlZAAB-ADvXADoFAAB8ADubADrhAABqADtjAACQAAA2AAD4AAAaAEKFADzhAACSAEDbAD8jAD3ZAABcAD5RAABGAD7XAAB8AAAaAECRAD_XAAB8AEBZAABUAABAAAA2AEFXAAB8AEJRAEIjAABGAAEgAAD0AEaRAENjAABGAEVXAEUhAERbAABqAETZAAB0AABsAAB2AEZbAEYZAABUAAAoAABeAAAMAFBHAEmFAEfZAAB-AEhhAACSAEjXAAB8AEljAACQAABAAEoZAAB-AE0XAEzPAEsRAAEaAEybAEvhAABqAExjAACQAAEGAABUAAAeAFAbAE3jAACQAE_RAE-PAE9hAE8nAADKAAEqAABAAAAeAAA4AABeAFnFAFEhAACSAFcbAFRjAFQRAFJXAAB8AFLZAABcAFPPAFOnAAEKAAEoAAAkAABOAFbPAFUXAAB8AFanAFZRAFYZAAD-AABAAABOAAEiAAEAAFeXAAB8AFmPAFlZAFknAFjjAACGAAEgAACEAABsAACmAF5bAF4PAF3RAFwjAFtXAACyAFvZAABcAAAoAF2hAFzZAAC4AF1XAABqAAAoAAB2AABOAAAeAGFPAGERAGDZAF-hAAC6AGCjAGBXAAAaAABeAAB2AABsAABOAAAeAH2JAG7HAGiFAGLXAAC0AGVPAGORAAAMAGQjAABSAGSZAACIAGUhAABwAABAAGXZAACIAGhRAGaTAABOAGchAABwAGgbAGfjAABSAABAAACmAAAaAG6PAGtRAGmXAAD2AGohAADuAGqZAACIAGsjAABSAABAAGvZAACIAG5XAGyTAACAAG4bAG1hAABqAG3jAABSAADqAABUAADsAABiAHbFAG-XAAC0AHKPAHJRAHCZAAD6AHETAAAeAHGhAABwAHIjAADwAABAAAAYAHaRAHRTAHOjAABGAHQhAABwAAC2AHZbAHYZAHVjAABcAHXhAABwAAC2AADWAACmAAAYAH1PAH0RAHnhAHgZAAC6AHmXAHjTAACAAHlbAABqAADQAAAoAHzjAHqXAACyAHyZAHtTAABGAHvbAABcAHxnAACGAACEAAAoAAB2AAAYAABiAI8bAI7TAIUPAH7XAACAAIDRAH-ZAABUAIAhAACWAICjAABGAABAAITHAIMFAIHjAACUAIJhAACWAILZAACcAABAAISZAIPjAABcAIRhAACWAADqAADsAAAYAIqRAIXjAABGAIhhAIgFAIbXAABqAIdHAABuAIfZAABUAADWAABiAIpFAIoHAIlXAABYAInZAABUAABAAAC2AABiAI6FAI5HAIyhAIvXAABqAIxZAACkAAAaAI4jAI1ZAABcAI3XAAEEAAAaAAA2AAAYAABiAAAsAJwTAJVPAJKRAJBhAACWAJDXAACAAJFjAABGAJJHAJIFAAAMAABeAAEgAJMXAACAAJUZAJPhAACWAJTjAJSnAACGAAAEAACeAADCAJnRAJmXAJdhAJaZAAB0AJcnAACCAAAEAJfjAABGAJlHAJkFAJjZAAAoAAEmAABiAAC2AACgAJvXAJuZAJtFAJsHAAAoAAAYAABiAADCAACgAAAsATXVAOYLAK9JAJ2nAAAKAKUhAJ5PAADAAKFRAJ8jAADeAKEZAJ_TAAAsAKBbAADCAKDXAADcAACmAACGAKHFAABwAKTHAKQZAKLbAABsAKNXAAB4AKPTAAAsAACmAKSjAABSAACGAAAMAKqjAKXRAADeAKhPAKgXAKbTAAAsAKdZAADiAKfbAACgAABUAACCAKpZAKkHAABSAKoFAKnXAABEAACCAAAMAAEcAK8ZAKzRAKuHAAAYAKyFAKxXAADsAACCAAB2AK7PAK2FAABiAK6HAK5XAADWAACCAAB2AAA2AACGAMHTALAnAACoALihALDPAACWALPRALGFAADIALMZALJbAABUALLXAAB0AABeALOjAABGAACGALbZALYHALTbAADQALVXAADUALXjAADSAACqALaFAADIAAAMALdFAADIALhbALgXAABqAAAaAAD4AL2jALlRAABGALvPALoHAADSALuXALrbAACmALtZAADkAABsAACCALxHAADSAL1bAL0ZAABcAAEcAAEYAMGZAMFXAL-PAL7HAADWAL9FAABiAAB2AMERAMBHAAAYAMDFAADsAAB2AAA2AACCAACGANTPAMuRAMLFAABiAMbhAMUbAMPZAAC4AMRnAADoAMTjAAA2AACGAMWHAAAYAMaZAMZXAAAaAABeAABsAMlXAMeZAAAaAMgHAAAYAMkbAMjjAADyAAB2AABsAMnHAAAYAMtZAMsbAMrjAABcAAB2AABeAAAoAMwFAABiANAhAM5bAM0XAABqAM4ZAM3HAADOAABOAAA4AM_ZAM-XAM9HAADWAABOAABeAABUANKZANJHANEXAADWANIbANHjAABcAAEGAABeAABOANSXANRHANQnANPbAAAuAABUAAEeAABOAAA4AN5RAN4FANlhANebANZZAADEANbjAADqANdnAADGAACGANgHAAAYANkZANjXAADsAACmAABsANvXANoHAAAYANqZAADsANujANtbAAEQAABsAAEAANxHAAAYAN3ZAN2bAN1jAABcAAEAAACmAAAkAAAeAOXFAOWHAOHhAOCbAN_ZAACkAOBXAABqAAAaAOGXAOFZAAAoAABUAACmAOPZAOKXAAAoAOObAONjAABcAAA2AACmAOVXAOUjAOTbAAEEAABUAAA2AAAaAABOAAAeARKbAPxXAPCZAOvPAOeRAAAaAOgTAACmAOihAABqAOkjAABcAOqJAOnFAABeAOpHAABsAAB2AOuFAOtHAAAoAABOAAEGAOxhAABqAOzjAABcAPBRAO2TAABUAO8HAO5JAABsAO7FAAAoAAAeAPAFAO_JAABeAAEAAAB2AAA2APcnAPFTAACEAPTJAPIPAAAuAPSHAPLFAABeAPNhAABqAPPRAADYAPRjAABSAAA2AAB-APVPAAAuAPbHAPaFAPZRAAEOAACYAAAeAAB-APwjAPvHAPgJAABSAPoRAPjFAAEEAPlPAADyAPnTAABGAAAeAPuTAPrPAACmAPthAABqAAEcAACYAAB-AACGAQjZAQATAP1nAACEAP3RAABUAP_FAP-hAP7HAACkAP9PAACWAAEaAACCAAB8AQSJAQRFAQEHAABsAQKPAQHhAABwAQJnAAEUAACCAQMhAABwAQQRAQPnAAESAACCAAEaAAB8AQiPAQbhAQWRAAC4AQaFAQZHAACkAABOAAB8AQfRAQenAAESAACCAQhjAABcAACuAACKAQxTAQmnAACEAQwhAQvFAQqPAACWAQuRAQtHAABuAAB-AAAaAAB8AACCAQ7JAQ6HAQ3hAQ2FAABwAAB8AQ5jAABSAABAAAB-ARJRARIPARDhARCFARBHAAAMAAB-AAB8ARHFARGHAAAMAAB-AAB8AACKAACYATWJASVHARkTARPjAABSARRRAABOARbPARUhAACWARWnAACoARaXARZZAAAkAACGAACCARdnAACoARjXARiZARhhAAB4AAA2AACGAACqAR-FARxPARoRAAAMARqhAABwARwZARtXAAAoARvnAAEUAACCAABUARzhAABwAR9XAR2ZAAAoAR8RAR5jAABSAR7nAADYAACGAABUAACmASUPASLRASChAADuASKXASFjAABSASHnAADYASJZAAAaAACGAAB8ASNjAABSASThASSZASRXAAB4AAB8AABUAADmAADaATVZAS2PASjFASaTAAAeAScnAAEUASiRASfhAABwAShXAAAaAACCAAAQAS1XASshASnTAACWASpnAADoASrRAAAaAAAQAS0jASvTAADkASxRAAAaASznAADgAAAQAAB2AAB8ATKFATBXAS6jAABEAS8hAABwATATAS_RAAA4AAA2AAEWATJRATITATFhAABwATHnAACoAACCAACmAAEaATUTATTRATOjAABGATShATRXAAB0AAB8AAB2AAAMAADaAAAqAAACAWXbAVCXAUHZATsJATdHAABsATfFAABeATnPATiRAAAaATkhAABqATmjAABcAAB2ATphAABqATrjAABcAAB2AT2TATvPAACmATxRAABUATzhAABqAT1jAABcAAA2AT4jAABcAT6hAABqAUCHAT9FAAAoAUBPAUARAAAaAAEGAAAeAUGPAUFRAAAaAABOAAEAAVBRAUePAULjAADyAUVHAUOJAAD0AUQTAACmAUULAUTnAAEIAACGAAAsAUXTAACmAUdJAUcLAUbnAAAEAACGAAB-AAEMAU2HAUlFAUihAABqAUkjAAEEAABoAUtJAUojAABSAUsLAUrnAAAEAACGAABiAU1TAU0LAUxnAAAQAUzjAABGAACGAABiAAAeAVAFAU5JAABeAU_TAU8jAABGAU-hAABqAABoAAEMAABmAACaAVyZAVxPAVaRAVHTAABUAVRJAVKhAAC4AVMFAAD4AVQLAVPnAAAEAACCAAB8AVZFAVUhAAC4AVYnAVXLAAD-AAAsAACCAADMAVmFAVjhAVeHAACkAVgJAABwAViTAACWAABOAVljAABcAACwAVwHAVpJAABsAVvTAVshAACWAVujAABcAACwAADMAAC-AAAiAWWRAWVPAWGHAV9hAV4FAAAMAV6JAADuAV8TAACWAADMAWFjAWAFAAAMAWCTAABGAWEJAABSAADMAABAAWUFAWNJAWKhAABwAWMjAADwAABAAWTTAWQhAACWAWSjAABGAABAAAEMAAAoAAAiAACaAXjJAXiTAW9RAWqPAWdHAABOAWfFAAAeAWhjAABGAWlZAWkhAACWAAB2AWpLAWohAACWAAB2AAAqAWsHAABOAW2ZAW1XAWwFAAA4AWyjAABGAW0hAAB0AAB2AAAiAW8FAW5jAABGAW7hAABwAAA0AAAyAXhZAXWXAXJPAXCHAAAkAXEFAAAeAXGhAACWAXIjAADkAAB2AXPFAXMhAABwAXOjAABEAAA2AXVHAXShAAB4AXUjAABSAAA2AAAMAXgPAXZhAACWAXfjAXcFAAAeAXeHAABSAAC-AACsAAAiAAA8AAAUAYtTAYORAX5PAX4LAXpjAABGAXrhAACWAXzHAXunAAASAXyXAXxZAAAaAACGAACCAX3XAX2ZAAAaAABsAAEgAAACAYNLAYMFAYDhAX-HAABuAYCXAYBZAAB0AABsAAAiAYFjAABGAYLZAYKXAYJHAAAoAAByAAAiAAA0AABKAAACAYsZAYhXAYcPAYbLAYUjAADkAYWhAACWAYaFAYZHAAAoAAB6AAEkAAACAYgFAYfHAAAoAAB6AABKAYrPAYkhAACWAYqjAYpFAYoHAACUAAB6AABeAACsAAAiAAA8AAAUAnsdAeHVAbIbAZ9JAY0TAAAUAZURAY3ZAAA8AZDXAY6PAAAiAZChAY9jAACsAY_FAABeAZBHAAB6AACUAACWAZJPAZGFAABKAZIHAAB6AAAoAZLLAAACAZTjAZShAZPFAAEkAZRHAAB6AAAoAACWAADkAZqPAZXLAAACAZZFAABKAZjhAZijAZdZAAA0AZfXAAAiAZhHAAByAAAoAABGAZpHAZmXAAAiAZoZAABsAAB0AABuAZsLAAACAZ8jAZ7hAZ0HAZxXAAEgAZzZAABsAAAaAZ6nAZ3XAACCAZ5ZAACGAAAaAAASAACWAABGAZ_TAAAUAalRAaCZAAA8AaOXAaFPAAAiAaNhAaIjAACsAaMFAaLHAAC-AABSAAAeAACWAacPAaXFAaSHAAAMAaWhAaVjAAA2AABSAAB4AabhAaajAAA2AABEAABwAakHAajFAaihAahjAAB2AADkAACWAAAeAAAkAa5PAa4HAavZAaqFAAAyAaujAathAAA0AABwAABGAaxXAAAiAa3FAa2jAa1hAAB2AAB0AABGAAA4AABOAbHHAbGFAbFjAbCZAa_LAAAqAbBhAAB2AACWAbEhAAB2AACWAABGAAAeAABOAceXAbvZAbMRAACaAbOPAAAiAbeHAbRFAAAoAbZJAbUTAAEMAbYhAbXjAABAAABGAACWAbdhAbcjAABAAADwAABwAbohAbhjAABAAbnFAbmTAblJAADMAABSAABGAAAMAbuFAbtJAbsTAADMAACWAADuAAAMAbxPAAAiAcJRAb-FAb1HAAC-Ab9JAb4TAADMAb8hAb7jAACwAABcAACWAABsAcChAcBjAACwAABcAcIHAcHJAcGTAABOAACWAABwAACkAcdTAcUJAcNFAADMAcThAcQnAACCAcSLAAAsAAD-AAC4AcchAcbFAcYLAAB8AcanAACCAAAEAAD4AAC4AABUAdaZAchRAACaAdFPAcuHAclFAABmActJAcoTAAEMAcsjAcrhAABoAABqAABGAABeAdAFAc5JAcyTAAAeAc0LAABiAc4nAc3jAACGAABGAAAQAc_jAc8LAABiAc-nAACGAAAEAABSAdEhAdDjAABoAAEEAABqAdZjAdQHAdPTAdKJAAEMAdMLAAB-AdOnAACGAAAEAACmAdYJAdXTAdULAAAsAdWnAACGAAEIAACmAAD0AADyAd2JAdtTAdsjAdrhAdkHAdhPAAEAAdjRAABOAAAaAdqFAdnPAAAeAdpRAAEGAAAaAAAoAABqAABcAd1PAd0RAdzhAdyjAAA2AABcAABqAABUAACmAeGHAeFFAd-PAd9hAd8jAAB2AABcAABqAeERAeDhAeCjAAB2AABcAABqAAAaAABeAABsAjHLAgWbAeLJAAACAfNHAeOZAAAqAeuPAebFAeSTAADaAeURAAAMAeajAeXhAAB2AeZXAAB8AAB0AABGAelXAeeRAAEaAegTAACmAekhAejnAACCAACoAABwAetjAeshAepTAAEWAerRAAA2AAA4AABwAABEAfCFAexXAAB8Ae7hAe0jAAB2Ae6TAe5RAe4nAAAQAADgAAAaAADkAfBTAfAnAe_RAAAQAAAaAADoAACWAfMTAfLnAfGRAAAQAfKhAfJXAACCAAAaAABwAAEUAAAeAf_TAfmFAfRPAADaAfbRAfajAfVhAADmAfXZAABUAfZXAAB8AAB4AABSAflhAfeXAAB8AfkjAfjnAfiZAACGAAAaAADYAABSAADuAf0PAfzhAfqXAACmAfyZAftRAABUAfxjAfwnAACGAADYAABSAAAoAABwAf-RAf9hAf4ZAABUAf8XAf7nAACCAAEUAAAoAABwAAAMAgVjAgURAgLPAgKnAgFXAACqAgHZAACGAgJhAAA2AAB4AACoAgThAgSnAgPXAACCAgRZAACGAAAkAACoAACWAABOAABSAhwXAg_ZAgyTAgpJAgcRAACYAgePAACKAgkhAghFAAB8AgjHAAB-AAAMAgmFAAB8AgoHAAB-AAAMAgrHAAB-AgvhAgujAABAAABSAgxFAAB8AABwAg-nAg1hAACCAg3FAAB8Ag9PAg6RAAAaAg8HAAB-AABuAACWAACEAhjTAhSJAhDPAACKAhLhAhIRAhHjAACuAABcAhKnAACCAAESAhRRAhOFAAB8AhQHAABOAACkAAC4AhUFAAB8AhiHAhdPAhchAhZRAAEaAhbnAACCAAESAABwAhhhAhgnAACCAAEUAABwAABsAhvnAhuRAhnFAAB8AhphAACCAhtHAhsPAAEaAACWAACkAABUAACEAigZAiHnAh0jAACGAh2HAAB-AiGJAh_RAh6TAACYAh-PAh9hAAEcAABqAACmAiFFAiEPAiDTAAAeAABGAADyAAEEAABSAifTAiSJAiRPAiMHAAB-AiOFAAAeAiQRAACYAAEOAAAuAiePAiVHAAB-AidFAichAibRAiajAAA2AABSAADYAABqAABeAAAuAACEAi0PAizhAiyjAilRAAA2AixTAisHAipFAAB2AirJAAEAAABeAiwJAivFAAAeAAAoAABsAABUAABcAABqAjGRAjFTAjEhAjDjAi-JAi7FAAEGAi9HAABOAAAoAjCFAjBHAAB2AABsAABeAABcAABqAACmAAAaAmjJAlaTAkPPAjqRAjNFAAAeAjPHAABOAjfhAjYZAjTXAAAaAjVjAAA2AjXbAABUAAEEAjeXAjbbAACmAjdjAAA2AABcAAAoAjlbAjiXAACmAjkZAABUAAAoAjpZAjoXAAAaAABqAACkAjsFAAAeAkAhAj3XAj2HAjxZAAAkAjzbAACmAj1jAAEAAABcAAAYAj_HAj-ZAj7jAAEAAj9bAABsAAEQAADsAAAYAkIbAkHHAkEZAABsAkGXAACmAADsAAAYAkOZAkNjAkMnAACGAADGAADqAADEAk1RAk0FAklhAkcZAkVXAAA4AkXHAABOAkZnAAEeAkbbAABUAAAuAkeHAABOAkkXAkhbAABeAkjjAAEGAABcAADWAktbAkoZAABUAkqXAABeAksHAABOAADWAkzXAkwZAAA4AkyHAABOAADOAABqAABiAlZFAlKhAlBXAlAHAk7ZAAAoAk9bAABeAk_jAAB2AABcAAAYAlJZAlIHAlFbAABsAlHjAAB2AADyAAAYAAAaAlSbAlRHAlOZAABsAlQXAABeAAAaAAAYAlYZAlXnAlWjAACGAAA2AADoAAC4AABiAminAmBhAlujAlfZAACGAlhXAACCAlpPAlkRAAA2AloHAlnFAAB2AADsAAAYAltHAlsFAAB2AABiAADWAmARAl3PAl2HAlzbAAEYAl1ZAAEcAABcAADSAl_HAl6XAACCAl-bAl9ZAABsAADkAACmAADSAABGAmhPAmWRAmLZAmKFAmHbAAD4AmJXAAAaAABqAADIAmPHAmOFAAAMAADIAmVbAmUXAmTjAACqAADSAADUAADQAmgFAmbZAmajAACGAABGAmfbAmeXAABeAAB0AABUAADIAACWAACoAnrnAnOhAm5jAmoZAACGAmyRAmrPAAA2AmxFAmuHAAB2AmwXAACCAADWAABiAm4HAm1FAAB2Am3XAACCAADsAAAYAnNRAnEPAm9ZAAEcAnDHAnAFAAAMAnCXAACCAABEAABSAnGXAACCAnMTAnLZAnKbAABUAACgAADiAAAsAADeAnqPAnfRAneFAnTHAAAMAnXZAnWjAACGAABSAndbAncXAnbTAACmAAAsAAB4AABsAABwAnpjAniZAACGAnoTAnnbAnmXAACmAADcAADCAAAsAADeAADAAAAKAucVArZLApqJAolbAnyTAAAsAoOPAn9RAn2XAACgAn4ZAADCAn6FAABiAn8HAAAYAAAoAn_XAACgAoJhAoIjAoDHAAC2AoFFAABiAoHZAAEmAAAoAABGAoNZAoMnAAAEAACCAAB0AoaRAoZXAoSZAADCAoYhAoVjAACeAoXnAAAEAACGAACWAACAAokhAojXAoijAofHAAEgAohFAABeAAAMAABGAACAAACWAonTAAAsApPPAo6RAorFAABiAotHAAAYAo1hAowjAAA2Ao0ZAozXAAAaAAEEAABcAo5XAo4ZAAAaAACkAABqApOjApFhAo-FAABiApAHAAC2ApEXApDZAABAAABUAABYApHFAABiApNXApMHApLZAADWAABUAABuAABqAABGAppXApiRApTHAAAYApbFApWZAADsApajApZhAADqAACWAABcAphjApghApfZAABAAACcAACWAACUApoZApnhApmjAABAAABGAACWAABUAACAAqmHAqHFApuPAABiApwRAAAYAp-hApzjAAB2Ap9XAp2ZAAAoAp8TAp7bAp6nAACEAACGAABcAABGAACyAqGZAqBXAAAoAqFTAqEbAADQAABqAACAAAC6AqlXAqaPAqLRAAAYAqVTAqObAACmAqQZAADWAqUjAqThAAC2AABwAABcAqZjAqYhAAC2AABwAABGAqcRAAAYAqkZAqjTAqihAqhjAABAAADwAABwAAAeAAD6AAC0ArAFAqpPAABiAq3RAq2ZAqtXAADsAq1TAqwbAABUAq0hAqzjAADqAABSAABqAACAAACIAq_XAq-hAq9ZAq8jAABAAABSAACIAADuAAD2ArYXArPPArOZArFRAAAaArNTArMhArJbAACmArLjAABAAABSAABwAABOAACIArXRArWjArVZArUhAABAAABwAACIAABSAAAMAAC0AubJAtGTAshHAr8FArrbArgPAAAeAriRAABOArkZAABsArqhArnjAAB2ArpXAABeAAAaAAC6ArtPAAAeArvRAABOAr3jAryhAAB2Ar2ZAr1XAAAoAABqAAC4Ar7XAr6ZAAAoAABcAACyAsghAsJbAsIXAsBPAACmAsDZAABsAsFnAACEAsHjAAEgAACGAAB8AsVjAsMPAAEAAsUXAsPnAAEiAsRRAABOAsTZAABAAAD-AAB8AsXRAABOAsfXAseZAsbPAAAkAsdnAAEoAAEKAABcAAB8AACSAs9FAs8ZAsxXAsmbAABeAswjAspRAAA4AsrPAAAeAsthAABAAsvnAAEqAADKAACQAszPAAAeAs7RAs2bAABUAs6hAs5jAAEGAACQAABqAAEaAAB-AtFZAtEhAtDXAtCjAABAAACQAAB8AACSAAB-AuCPAtzHAtaFAtLRAAAMAtZjAtSXAtPbAABeAtRZAAAoAABUAtUhAAB2AtYbAtXZAABsAAB0AABqAABGAtyhAtjbAtiXAtfRAAD0AthjAAEgAABGAAB8AtrjAtmRAAA2AtqXAtpZAABAAABUAAB8AtxZAtwRAtvXAAAaAAB8AABGAABcAACSAuBRAuAZAt3XAAAaAt_FAt6bAAD4At-hAt9jAAA2AACQAABqAAB8AAB-AAAOAuaFAuZXAuOHAuHZAAAoAuNhAuKjAAB2AuMbAABeAABcAACWAuYRAuXZAuSbAABeAuWhAuVjAABAAACQAACWAAB-AAAOAACAAAAmAAAGAwQPAvfRAveTAu9JAuiHAABOAukFAAAeAuyZAunXAAAaAuthAuqjAAA2AusbAABUAAEEAuxLAuwbAABUAABqAAB8Au8LAu3bAu2XAACmAAAoAu7jAu6hAAA2AACkAABcAAB-AvHbAvAXAACmAvGFAvDHAAAMAvFZAABUAACIAAC0AvdLAvUHAvLFAAAMAvTXAvOZAAAaAvSjAvRhAAA2AABwAABcAABeAvcZAvXXAAAaAvbhAvajAAA2AABSAABqAABsAAACAAAWAwPTAv4JAv3ZAvkFAAAeAvwHAvnXAAAkAvrhAvqjAAEAAAA-AvvLAvubAABsAABqAAB8Av2hAv1XAv0jAABAAAA-AAC-AACOAACaAwOHAwNLAwMZAwDXAv-FAAAoAwChAwBjAABAAAA-AABwAwLFAwKjAwHhAAB2AwJbAACcAABqAAA-AAC0AACaAAAGAAAcAAAWAw0JAwzTAwqRAwphAwWHAABOAweZAwdXAwaFAAA4AwcjAABAAABMAAAiAwoFAwhjAAEGAwnLAwmbAwlnAAAEAACGAABcAAB-AABmAABCAwyZAwxXAwwhAwvjAABAAAA-AABCAAAiAACaAAAWAxaFAxLHAxKhAxJTAxGRAw9bAw8XAABYAAAiAxFLAxAjAAB2AxEZAxDXAAAoAAAiAABcAAACAxIjAAB2AAA-AAAWAABCAxZRAxYTAxXLAxWZAxVhAxUjAxTXAABAAAAiAABSAABCAACIAAAGAAAWAAAcAABW"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0855
