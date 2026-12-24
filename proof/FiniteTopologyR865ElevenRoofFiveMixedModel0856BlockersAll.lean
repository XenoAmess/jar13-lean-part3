module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1536, 1920, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [72, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [130], [132], [258], [513], [260], [72], [136], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24579, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786435, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786480, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨408, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25344, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533248, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨787200, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787096, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨31380, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨285332, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793236, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24932, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532483, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539284, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨25172, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533076, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29312, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280896, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨107540, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨51, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨20867, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨283008, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨103828, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨6548, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨18468, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨19220, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨816, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨409640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655400, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21120, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10260, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨280596, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨612, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6488, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨590476, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590400, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨602124, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨667648, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨655948, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21068, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28712, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10456, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨280792, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [132]⟩⟩,
  .edge ⟨167104, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨403648, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨13096, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨196620, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197284, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨589860, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨173080, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨393240, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨282648, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨655588, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12976, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨610316, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663884, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨598336, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨12620, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨173440, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨12312, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨207232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨327700, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨215472, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20912, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410188, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393548, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨344640, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339980, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27200, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663576, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨536616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25000, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217664, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279124, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19008, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278952, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208916, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨20520, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221784, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨10636, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨197224, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨280972, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨206872, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨535104, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793176, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6760, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨333848, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨328304, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨399984, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨404072, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨403468, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12500, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨207656, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨656152, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28900, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215832, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196952, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨103616, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨340160, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11044, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨598036, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨221844, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25240, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215680, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207536, ⟨[(3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [136]⟩⟩,
  .edge ⟨533144, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673984, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18664, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534760, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197012, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨344296, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6820, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨327896, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨394024, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨590056, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598232, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨107916, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨328076, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨662080, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663764, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (2,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨21272, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409828, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393428, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410240, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393904, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨404132, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨537216, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340644, ⟨[(1,7), (4,7), (2,8), (4,8), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨18800, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344716, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787028, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨674196, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨535180, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19084, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Aa2bAKRJADeHAAFZAACaABRPAAeTAAJnAAD8AALdAAD2AAdjAAORAAAOAAQlAACGAAWhAATXAADOAAVNAABmAAA0AAcNAAZFAAAMAAbLAABIAACCAACuAADGAA0NAAhRAAAOAArnAAkjAACyAAmLAAAEAAohAAEQAAqXAAByAABQAAzlAAujAACGAAwXAAByAAyhAAEKAABQAAAYAA8jAA3lAACGAA5RAAAOAA7nAACyAAAYABIdAA_LAAACABHFABCXAABaABGhABFnAADyAAEWAABQAABeABQhABPnABMFAADyABOLAAAEAABeAADGAAC4ACNjABUnAACyABWlAACGAB6RABrNABiTABbdAAAQABdFAAAWABfLAABOABhXAAA2AABGABkFAAAWABmXAAA2ABqLABpdAAACAABYAAEIAB1TAB0XABvhAADOABxLAABOABzFAABaAACCAAAcAB5hAB4XAADOAAAcAABkACMdACLTACGNAB_XAACwACBhAADEACDLAAACACFFAAAuAACCACKhACJXAADOAAAcAACuAAAYAABAADFdAC0NACdTACSRAAAQACUFAAAuACWXAACwACYLAAACACchACblAACqAACYAABQACfLAAACACpFACiRAAAWAColAClXAABaACnhAACeAABQAACYACzhACuRACtXAAA2AAEIACylACxXAAB-AAEIAACYAACAAC2LAAACADEhAC7FAC6XAABaAAAcADDTAC-RAAAQADCXADBlAAB-AACYAAAcAABeAABmADdTADcnADJRAAAUADblADShADNFAACeADPLAAAEADRXAAB-AABGADaNADVFAAAwADXLAAAEADZXAADQAABGAABmAABAAADGAABYAGwFAErLAEITADjdAAACADlnAAAEADnRAABOAD7lADqhAACeAD0jADtPAAEiADvZAACgADxNAABeADzXAABaAAAcAD6ZAD3PAACMAD5NAABeAABmAADGAEDPAD-ZAACMAEANAABeAECXAABaAAA0AEFNAABeAEHXAABaAAA0AEKdAAACAEMnAAAEAEclAEPhAACeAEbNAEWPAETZAADgAEVjAAEeAADGAEajAEZZAACgAABYAABWAABkAEqRAEfNAAAWAEphAEkPAEjXAABaAAC8AEojAEnXAABaAAC8AABWAABkAAASAF_TAFWdAEvNAAAuAFBPAEyZAAAyAE0RAAAQAE6hAE3jAAD0AE5nAADyAABUAE8XAABaAFAjAE_lAAEgAACuAABQAFDRAAAQAFNhAFGXAABaAFKjAFJZAADAAAAcAFMnAADyAABUAFVjAFUnAFRZAABqAFTXAABaAAAcAAEOAABmAFmnAFZNAAAwAFdPAFcZAAEmAADCAFjlAFghAACeAFiXAABaAAEAAFlRAAAUAAC-AF-jAFzPAFyZAFrhAADAAFtRAAA4AFvNAADgAFxlAACgAACuAADCAF9ZAF2hAADAAF8NAF5RAAAWAF7lAACgAAC-AAEOAADCAABUAGvPAGUNAGDRAAAWAGLjAGGZAADgAGIlAAEeAGKnAAEYAAAYAGTlAGOhAACeAGQXAABaAGSZAADgAABQAAEMAGghAGXXAABaAGfZAGajAADAAGcRAAA4AGelAACeAAEMAADUAGujAGnRAGkZAAA4AGmXAABaAADUAGtlAGqXAABaAGsZAACgAADUAACuAADKAABIAIOLAGzdAAACAHZTAG2nAAAEAHMZAG5PAACMAG7RAABOAHDlAG-jAACgAHCNAHBhAADYAAB8AAAMAHLNAHKhAHJXAHIjAABQAACYAADMAAEUAAAMAHYhAHXXAHQRAABOAHSlAAB-AHWPAHVjAAD6AADGAABAAAAqAACOAHbnAAAEAH_PAHyNAHnZAHgRAAA4AHmlAHjhAADuAHljAACgAAB8AAASAHxjAHsRAHrXAAA2AAAqAHwlAHvXAAB4AAAqAAASAADGAH-jAH3lAH2ZAACgAABuAH9RAH8hAH7XAACcAAC8AABkAAASAABsAINNAIGlAIFhAIEXAAB-AAE0AABiAIMRAILhAIKXAAA2AAE0AABiAAASAAAMAJiTAJFdAIsnAITRAAAQAIfNAIWXAACwAIeZAIZPAAAyAIbjAABqAIdhAABkAAB8AAAqAIrPAIiZAAAyAIkjAABWAIqhAIpXAIolAAB-AACoAAAqAAB8AAAMAI4PAIvZAAAyAI3XAIyNAACwAI2jAI1hAAD4AACCAABUAAAqAJENAI7XAACwAJDhAI-lAACqAJCjAJBZAAC4AAAqAABUAACCAAAMAJTnAJIRAAAUAJMPAJLZAAEmAADCAJSlAJRXAJQNAADQAAAMAABGAAC-AJhjAJgZAJbPAJaXAJZhAABQAACCAABGAJfXAJehAABQAACCAABGAADCAABUAKQPAKPNAJ6jAJvZAJoRAAA4AJqXAAAcAJsnAABqAJulAACgAAAYAJ5XAJyRAAA2AJ0lAAB4AJ4dAJ3nAAD-AAAYAAASAAAqAKCZAJ9RAAA4AKBlAKAhAADuAAB8AAEMAKOdAKNhAKIRAKHXAAA2AAAqAKMlAKLXAAB-AAAqAAEMAAB8AADCAABeAABIARxRAN0lALjTAKWdAAAQAKYnAAAUALAjAKbPAACYAKrHAKeLAAEMAKmFAKhXAADeAKjNAACoAKlZAACgAAAcAKqXAKphAAB-AACCAABGAK3XAKuhAAB-AK0LAKxFAADwAKzNAAA2AAAMAK2NAAA2AAEOAK5ZAACgAK_NAK-FAK9LAABeAADCAAAqAAAcALiZALDPAAA4ALVNALOLALHXAAA2ALJFAABeALLhAACuALNHAAB6AAB8ALQhAACuALUFALTHAACUAABUAACCALbLALaXALZhAAB-AABmAAD-ALhFALgHALfXAAAqAAD-AABUAACKAADGAMXPALuNALnjAACYALpZAAA4ALrXAAA2ALthAACuAABQALwZAAA4ALyjAACYAMCHAL9dAL2LAAC2AL8FAL5XAADIAL7hAAEUAABQAABeAMBXAMAhAAB-AAC4AAC8AMMhAMFXAAB-AMLLAMKnAMJFAACCAAAqAAEWAADUAMWnAMVLAMUXAMTdAMSFAABGAAB8AAC4AABQAADKAABkANHNAMahAACuAMyjAMnHAMeZAACgAMgFAACoAMkLAMjdAABSAABYAMmXAAA2AAEIAMpZAACgAMxdAMsXAAA0AMwFAMvLAAAkAABIAAAqAABYAM0XAAA2AM-FAM9dAM4LAAAkAM8HAM7ZAACUAABQAABIAAD4ANGLANFHANEZANDdAABwAAD4AABQAAB8AACAANhjANKZAACgANWHANVXANOhAAB-ANSLANRdAABSAABYANUFAADeAABeAAAcANgXANfLANeFANbhAAB-ANddAABGAABYAAAMAABIAAAcANzhANkXAAB-ANynANxZANsHANpFAABoANrLAAC0AABeANwLANvFAACCAAAMAABIAAAcAABWAABmAOkTAN3dAAAQAN5nAAAUAOjLAOQHAOHFAN-XAADwAOAPAABIAOCNAABeAOGjAOFZAAB6AAAcAAD-AOPXAOKZAAB6AOOjAONhAADiAACeAADGAABcAOaFAOTXAADwAOZZAOWPAAA4AOYNAABeAAB0AACIAOiZAOdPAAA4AOhNAOgXAAA2AABcAAAMAACIAAAGAQKNAPDPAO4HAOpFAAAMAOvLAOsXAAA2AOudAAC2AABcAOxXAAA2AO3dAO2hAO1nAACSAAAKAACeAAAGAO6ZAAA4APCdAO9XAAA2APBhAPAjAABmAACGAADWAACIAPznAPedAPTLAPOHAPJZAABwAPLFAAAkAPNhAACSAACeAPQFAAAkAPShAACSAACeAPdjAPWZAABqAPcHAPZFAACQAPbXAAA2AAEIAABIAAEiAPoHAPjFAPijAACQAAEgAPnLAPmZAAC0AABYAAAGAPyLAPrhAACSAPxFAPwZAPvjAABqAACGAABYAACeAAAGAQJLAP-dAP9HAP4FAAAkAP6ZAABwAP8XAAA2AAAiAAAaAQIHAQHjAQEFAQDZAACUAABYAQGXAAA2AABcAABWAAAaAAAKARWdAQ5LAQeHAQPZAABwAQRPAAC2AQZnAQUjAABUAQYhAQXFAACCAAEeAABmAQdFAQcXAABGAAAcAAEuAQwnAQvjAQiZAABqAQoFAQlhAACCAQnXAABGAADWAQuPAQtXAQshAACcAACeAAAqAAAMAACGAQ4PAQ3FAQ0XAABGAQ2ZAAA4AADSAAEuAAAaARVnARIjAQ9ZAABqARHhARGFARBHAAB8ARFPAREXAACcAADUAABIAABeAADYARUPARThARMZAAA4ARSXARRFARQHAADIAACGAABeAADaAADYAAEiAAAKARiPARhFARaZAAA4ARgHARfhAReXAADIAAC8AACqAACIAAC6ARwFARpHARojARnhAAB8AACqAAEgARvLARuhARtnAACCAAAaAACqAAAGAAC6AX5lAU6TATrPASuNAR_dAR4ZAAAyAR6XAACwAR8hAACqAR-jAAEgAABQASJnASCjAABWASEhAABkASGXAADQASIZAAEmAABQASdZASMXAAAcASOhAADuASWLASRFAABeASTHAABIASVjAACgAAB8AScFASZHAAAMASbjAACgAABUAABGAStjASmLAShFAABeASjHAABIASlXAAB4AAAqASoXAAB4ASsFASrHAAAMAADCAABGAADGATGZASxdAAAyASznAAEmATFFAS-LAS3hAAEoAS5XAAEIAS7HAABIAS9jAACgAADqATEXATBHAAAqATDjAACgAABUAAEqAAAWATeHATdFATQjATLLAABIATNXAADeATPdAAEgAAEqATWXATTdAAE0ATVnAAEyAADGATchATZnAABiATbdAAEsAADGAABQAAAWATqXATnjATidAAEgATmFATlLAAEkAADCAAAWATphAAB-AADqAABgAUnNAUCXATvdAACwAT5ZATyjAACgAT4HAT1hAAB-AT3FAAAqAAEEAAAOAT7nAADQAUBLAUAHAT_jAADcAADGAAAOAACkAUaZAUFjAACgAUZHAUOdAUJLAABwAULhAACqAUNFAABuAAEEAUUFAURhAACsAUTLAABeAACiAUYnAUXLAAC0AABGAAEwAAAOAUmFAUdLAABeAUldAUghAACqAUkHAUjjAACmAABQAAAOAACkAABEAU5HAUwZAUrjAACgAUvFAUuhAACsAABmAAAWAU4XAUzhAAB-AU3FAU2jAADeAABmAAAWAAAcAAAOAWwHAWvLAVWZAU_dAABwAVBnAAC0AVLXAVEhAAB-AVKNAVHPAAAcAVJjAACgAABWAABkAVVNAVUFAVPhAACsAVRPAAAMAVTjAACgAABWAABKAAC8AVujAVjFAVaXAADeAVgNAVdPAAAMAVfdAABSAABYAVidAABSAAC8AVtNAVqPAVnXAAB4AVpdAABSAABKAVsdAABSAABYAAAWAWWPAV9NAV2XAVzdAAEAAV1nAAECAADGAV8hAV5nAAEOAV7dAAEGAADGAABQAWFXAWAhAAB-AWEdAWDFAABGAAAWAAC4AWVdAWUnAWPBAWKDAAAAAWOhAWNFAACCAAAWAABQAWThAWSFAACCAAAWAABQAAEWAAC8AWeXAWZhAAB-AWddAWcFAABGAAEEAABYAWudAWtNAWshAWrnAWoBAWlDAAAAAWnFAACCAABEAWqFAACCAABEAABWAABQAAAcAABYAABOAX4PAXhNAW-jAW1ZAACgAW3XAAB4AW9dAW8LAW7FAAEcAAAqAABOAAEaAXKZAXBhAADuAXJLAXEXAAAcAXIdAXHFAADmAAB8AADoAABOAXgdAXfLAXSXAXPhAAB-AXRFAABGAAB8AXehAXdnAXaBAXXDAAAAAXZFAACCAAAqAXcFAACCAAAqAADkAABQAABOAAEaAXtjAXkZAACgAXsXAXrLAXqFAXpdAABGAAEaAAAWAABOAABgAX3hAXwXAAB-AX2LAX1FAX0nAACCAADkAAAWAABOAADqAAAOAZ1dAZITAYhPAX-ZAAAyAYQNAYBXAACwAYLhAYEnAABkAYKLAYHHAABIAYJFAABeAAAqAAAKAYPHAYOFAAAMAACeAADWAYaHAYZFAYYhAYVnAABiAYXLAABIAAAKAACuAAAWAYghAYfjAYeXAAD4AABgAACGAACuAY3NAYkXAACwAY2HAYtZAYoLAABwAYsnAYrjAABqAACYAAAKAY1FAY0jAYxnAABsAYzLAABeAAAKAACYAABEAAAOAZHHAZGFAZBZAY8LAABwAZAnAY_hAABoAACuAAAKAZFhAZEjAAB8AACYAACuAAAWAAAOAZ0nAZzLAZiHAZNZAABwAZXFAZQhAACCAZWNAZTPAAAMAZVjAABUAACYAACuAZhNAZePAZbXAAEAAZdhAAEOAACeAZgjAABUAACYAAAWAZyjAZlZAABqAZrFAZoXAABGAZqhAACCAADWAZxPAZwNAZvXAAD-AAAqAAAWAAAOAACGAABOAAAYAa1TAaYPAaXLAaKNAZ_nAZ8HAABIAZ-jAABWAACGAaBHAABIAaDFAABeAaJZAaIhAaHXAAAcAABcAACeAACIAaMHAABIAaWFAaVZAaUjAaRnAABWAaTXAAEIAAA0AACGAACIAAAWAAAGAa0HAazLAaoNAafnAaeZAAC0AABAAahFAABeAanjAamZAalXAADUAABcAABAAACYAayjAaxZAasnAABUAawFAavXAAAqAAA0AAAWAABAAACYAAAGAAAOAAASArcJAj9RAd2lAb7dAa8TAAASAbaPAa_HAAAOAbBLAAAGAbNNAbEjAACYAbGZAABAAbMnAbJFAAAWAbLXAAA0AAAqAABUAbXnAbWFAbRjAACYAbTZAABAAbVXAABcAADUAABeAbZZAABAAAC0AbcLAAAGAbqNAbpHAbgFAAAWAbiZAACIAbkjAACGAbonAbnXAAA0AAEIAABWAABIAb2nAb1HAb0FAbvZAACIAbxhAACeAbzXAABcAAAcAABeAABIAb6HAb5jAACGAABWAABIAcpTAb-nAAAYAcALAABOAcSHAcDjAACGAcRZAcMFAcHPAAAOAcJNAAAWAcLXAAAqAAD-AcQXAcPhAADWAACCAABGAABqAcoZAcfFAcWNAAAWAcaPAcZjAACYAABUAceXAcdhAACeAAEOAAEAAcnhAciNAACuAcmPAcljAACYAABUAAAMAACCAABwAdRPAc8NActHAAAOAcvFAAAWAc1ZAcyhAACuAc0jAACYAAB8Ac7LAc4nAAAKAc6hAACuAABoAABwAdQXAc_HAAAOAdJZAdCFAABEAdEjAACYAdInAdHLAAAKAABeAABsAdPLAdMnAAAKAdOjAACYAABqAABwAACwAd1ZAdkNAdbHAdWhAACuAdYjAACGAdaXAABgAAD4AddFAAAWAdfhAACuAdjnAdiLAAAKAABIAABiAd0XAdrhAdoHAADWAdqFAACeAAAMAdznAduLAAAKAdyHAdxFAAAqAABeAABIAABkAACwAAAyAg2TAfBHAd6PAAAOAeSNAeHjAd-hAADqAeGXAeBLAABOAeDFAAAWAeFnAADkAACCAAB-AeRZAeKXAABgAeMLAABOAeOFAAAWAeQdAAEaAABGAACgAe2jAerZAeWdAAEaAeYLAABOAemXAebhAABQAednAADkAehBAegFAAAqAACCAelDAekFAAAqAACCAAAAAeqhAepFAAB8AABGAAB-Ae1hAeuLAABOAe0XAexdAADoAezFAAB8AADmAAAcAADuAfAZAe_XAe6dAAEaAe8LAABOAe-FAAAqAAEcAAB4AACgAfDLAABOAgdZAgGjAffPAfYXAfJdAABYAfLNAAAcAfNhAABQAfPnAABWAfTBAfSFAABEAACCAfXDAfWFAABEAACCAAAAAfehAfbdAABYAfdFAAEEAABGAAB-Af5NAfyXAfjdAAC8AflnAAEWAfrBAfohAABQAfqFAAAWAACCAfxDAfuhAABQAfwFAAAWAACCAAAAAf4hAf1dAAC4Af3FAAAWAABGAAB-AgBXAf8hAABQAgAnAf_dAADGAAEGAAEOAgFdAgEnAADGAAECAAEAAgSFAgJNAAAWAgNPAgMdAABYAABSAgRXAgQdAABKAABSAAB4AgcXAgXNAgWdAAC8AABSAgbPAgadAABYAABSAAAMAADeAg1dAg0nAgrXAgiNAAC8AgkFAABKAgqhAgpPAgojAABWAACgAAAMAACsAgzhAguNAABkAgyPAgxjAABWAACgAAAcAAB-AAC0AABwAiGPAhLNAg6HAAAOAhEZAg9XAAAcAhDhAhAFAAAWAhCjAABmAADeAAB-AhKjAhHFAAAWAhJhAABmAACsAACgAhxXAhaZAhPFAABEAhZLAhSdAACkAhYhAhVHAAAOAhXjAABQAACmAACqAABeAhwjAhdHAAAOAhpdAhkFAhhnAAEwAhjLAABGAAC0AhohAhnLAACiAABeAACsAhvLAhuhAhtFAAEEAABuAACqAABwAACgAiFdAh8ZAh7nAh2LAACkAh4HAAAOAh6jAADGAADcAADQAiEjAh_HAAAOAiDhAiCFAAEEAAAqAAB-AACgAACwAjENAitZAiWHAiLXAABgAiPjAiOhAADqAAB-AiVdAiSFAAAWAiULAADCAAEkAAEgAiYFAAAWAimjAihXAichAABQAignAifdAADGAAEsAABiAildAiknAADGAAEyAAE0AisLAirXAiqdAAEqAAEgAADeAABIAjDdAjCnAixFAAAWAi5LAi0XAAEqAi4HAi3jAABUAACgAAAqAjBhAjAXAi_HAi-jAADqAACgAABIAAEIAAEoAAEmAAAyAj0dAjrnAjYZAjJjAADGAjRLAjQXAjNFAABGAjPHAADCAAAMAAB4AjXFAjWHAjVXAAAqAAB4AABIAABeAjqXAjphAjiLAjdFAABGAjhHAjgjAABUAACgAAAMAjoFAjnHAjmjAAB8AACgAABIAABeAADuAAAcAjzjAjyhAjxXAjwZAABQAAEmAADQAABkAABWAj8ZAj7XAj6hAj5jAABQAAEgAACqAACwAAAyAn7lAnMTAlnNAkcdAkRPAkEFAAC6AkMHAkHLAAAGAkJhAACqAkLnAAAaAACCAkOjAAEgAkQhAACqAAB8AkTFAAC6AkbZAkWHAACIAkYhAACqAkaXAAC8AADIAAA4Ak6LAkfnAAAKAktjAkiPAAEiAkkhAADYAksZAknXAADaAkpFAABeAkrHAACGAADIAAA4Ak5ZAkwhAADYAkyFAABeAk4HAk1PAABIAk3XAADUAACcAAB8AABqAlWHAlFnAk-PAAAaAlAFAAEuAlEXAlDZAADSAAA4AABGAlHjAACGAlVZAlQFAlLPAAAMAlNXAAAqAlPhAACeAACcAlUhAlTXAADWAABGAACCAABqAlmZAllPAlenAlbFAAEuAldXAAAcAABGAlkjAlhhAABmAljFAAEeAACCAABUAAC2AABwAmvPAmAnAlrLAAAKAl3dAluHAAAaAlwjAABWAl0FAlzXAABcAAA2Al2ZAABYAACUAl5HAAAaAl_FAl-ZAl9XAAAiAAA2AABwAAAkAmWdAmNHAmELAAAGAmMhAmHFAACeAmJZAABYAmLjAACGAABqAACSAmTFAmQLAAAGAmSZAABYAAC0AmVjAAEgAACQAmiLAmZjAAEiAmhZAmcHAABIAmgFAmfXAAEIAAA2AACQAABqAmoHAmnFAmmhAACeAACSAAAkAmuZAmtFAmshAACeAACSAAAkAABwAm7HAm6ZAmzdAACIAm5XAm2hAADWAm4jAACGAABmAAA2AAA4AnLFAnGLAnFXAnAdAAAGAnChAACeAnEnAAAKAACSAAA2AnKXAnJdAABcAAC2AAA2AAAMAn6dAn5nAnQLAAAGAnkHAnbFAnUZAACIAnaPAnXNAAAMAnZXAABcAAA2AAA4AnjXAneZAACIAniPAnhNAAB0AABeAAA4AADwAnuFAnnXAABcAntZAnqjAADGAnshAACeAADiAAB6An4XAn3PAn2NAnzjAAD-An1ZAAAcAAB6AABeAABIAADwAAAUAAAQAqNTApaPAorNAoSjAoBhAABmAoRXAoEnAABWAoGZAAAcAoMHAoJLAABIAoLFAAAMAACCAoQFAoPLAABeAAC0AABoAAB-AoqZAofHAoWXAAAcAoYLAABIAoaFAAAMAoehAoddAABYAABGAAB-AohXAAAcAophAomLAolFAABeAADeAoodAABYAABSAAB-AACgApZhApCjApBXAo4FAoxLAACAAozHAAB8Ao1ZAABQAo3dAAD4AABwAo6dAAD4ApALAo9HAABIAo_ZAABQAACUAAAkAAA2ApOHApNZApGdAABYApMXApJFAAAqApLLAABIAAAkAAA0AACgApYZApXFApULApTXAAEIAAA2ApWdAABYAABSAACoAACgAACuAqENAqDZAqCjApzHApqhAphnAABkApjLAADKAplXAABQApndAAC4AppFAAB8AABGApyXAptLAADUApvnAAEWApxFAAAqAACCAAB-Ap5dAp2XAAC8Ap4hAAC4AAB-AqBLAp8FAABeAqAXAp_hAABQAAEUAADIAAC2AACYAAA4AqMjAqLZAqKXAqJhAABQAACuAAA2AAA4AACYArbdAranAqzjAqSZAADGAqyPAqhNAqcLAqXFAACKAqZHAABUAqbXAAD-AAAqAqeXAAD-AqghAABmAAB-AqpLAqohAqlFAACCAqnHAABUAACUAACuAqxXAqwFAqvhAquHAAB8AAB6AACuAABeAAA2AAA4ArZPArKHAq_XAq-ZAq5NAAAcAq7FAAAqAq9LAADCAABeAACgArJhArELArDNAAEOAAA2ArIFArHNAAAMAAA2AADwAAB-ArYLArRFArOXAABGArQhAACCAAB-ArXXArWNArVZAAAcAACgAACoAADeAAEMAACYAAAUAAAQAyQHAu_FAtiLAsPTAriPAABIArkNAABeAr6jArzZArodAADCArqhAAB8ArwRArtlAAEMArvXAAAqAAB-AryXAAAqAAA2Ar5RAr2lAAEMAr4hAAB8AADuAAA4AsGZAr9XAAAqAsFRAsElAsBdAAASAsDnAAAYAAD-AAB4AAA2AsORAsNXAsMnAsLlAAAYAACgAABqAAAcAAA4AstdAsgnAsTjAABUAsVZAADCAsbPAsYXAABGAsahAACCAABQAsdXAABGAsfhAACCAABQAssRAspPAsklAAC-AsmXAABGAsoNAAAMAADQAsrZAADCAAEmAAAUAtHnAs8PAsxNAAAMAs7XAs0hAACCAs6lAs3jAABUAs5ZAAAqAAC4AACqAACwAtGZAs_XAAAqAtFNAtCjAABUAtEhAACCAAD4AACwAAAyAthRAtWNAtLPAAAMAtVZAtUjAtPhAAB8AtRXAAAqAtTlAACoAAB-AABWAAAyAtgXAtZZAAAqAtfPAtejAtdhAAB8AABkAABqAAAyAACwAAAQAu-dAuZTAuYnAt1PAtoNAAAMAtwlAtrRAAASAtthAABiAtvXAAE0AAA2AtyhAABiAt0XAAE0AAB-AuDNAt4jAABsAuAlAt7RAAASAt9hAABkAt_XAAC8AACcAuCZAABuAACgAuPZAuGjAADGAuMRAuJlAAASAuLXAAAqAAB4AuOXAAAqAAA2AuXRAuSlAAASAuWhAuVjAAB8AACgAADuAAA4AAAEAu9nAuoZAudhAACOAufXAAAqAunRAumlAujPAABAAuljAADGAAD6AAB-AABOAu8PAu7RAu0lAutNAAAMAuvhAAEUAuxXAADMAuzjAACYAABQAu6jAu3NAAAMAu5hAAB8AADYAACgAABOAACMAAAEAAACAxFLAvyTAvDPAABIAvfNAvUhAvHjAADKAvPRAvKlAACuAvOXAvNZAADUAACgAABaAvTZAvSXAADUAABaAAA4AveXAvXZAADUAvdjAvcRAvblAAEMAACeAAA4AADAAABaAvxRAvqjAvjlAAEMAvphAvoXAvnZAABQAADgAABaAACeAvwZAvvlAvunAAAYAAEYAAEeAADgAAAWAwcdAwNnAv2jAABUAwCPAv5ZAADCAwBhAv8NAAEOAwARAv_lAAC-AACgAAAWAADAAwEZAADCAwMhAwLRAwKNAwJlAACuAACgAADgAAA4AADAAwbNAwYPAwTlAwSRAAC-AAAUAwXhAwWXAAEAAABaAACeAwaZAADCAAEmAAAwAxENAwzPAwyRAwphAwijAABmAwknAAEOAwoZAwnXAAAcAABaAABqAwxXAwujAwtnAABUAADyAwwZAAAcAADAAABaAAAQAxDZAxCRAw9hAw8XAw5jAABQAw7lAACuAAEgAABaAxBjAxAnAABUAADyAAD0AAAQAAAyAAAuAxpTAxodAxnnAxYlAxLRAAASAxXNAxOhAABkAxUPAxRjAABWAxTXAAC8AABaAxWXAAC8AABaAAAWAxmhAxbNAABkAxhPAxejAABWAxgZAABYAACgAxlZAxkjAADGAAEeAADgAACeAAAEAAACAyPdAyOnAyNRAx6lAxzPAxyNAxxXAAA0AABaAABeAx5ZAx4NAx3XAAA0AABaAABeAACMAyMhAyDjAx-ZAADGAyCPAyBNAABmAABeAACMAyLPAyKZAyJNAyIXAAAcAABaAABeAACgAAEiAACeAABOAAAEAAACA1qZA0fPAzkjAytdAyWTAABYAyYnAADGAysRAyblAABAAylhAyeNAABmAykFAyjLAyiXAABGAADQAAAEAAAwAyrFAyqLAypXAABGAAB-AAAEAACeAAAUAy_NAy-LAyxhAABmAy7FAy0TAABeAy6RAy3XAAAcAy5lAACYAAB-AAAQAy9XAAAcAABaAAACAzXTAzWLAzNFAzEhAACAAzKRAzHlAACYAzJXAAEIAAB-AzMXAAEIAAA2AzVRAzQlAACYAzUXAzThAABQAACeAABaAAAWAAACAzjRAziFAzhXAzgLAzdhAABQAzflAACYAACqAAACAACwAAAuAAAQA0enA0dlAz6RAzpdAABAAzrTAAAYAzxNAzuhAACuAzwXAAAcAADOAz5XAz4hAz3LAz2FAACCAAAuAAACAADEAACwA0KNA0BTAz-hAABkA0AXAAAcAADOA0DXAAAcA0JhA0ILA0HFAACCAABaAABOAADOA0UTA0TFA0SXA0PLAAEIA0RdAABYAAACAAA2AAAWA0cdA0bFA0aLA0ZXAABGAAA2AABOAAAWAAAQAACGAACyA1TTA0-NA03jA0sdA0lhAAC4A0nnAADGA0rFA0qLAABeAAAEAADyA02LA0vFAABeA01XA0yhAABQA00nAAEWAADyAABaAAACA09lA08RA07nAAAYAACyAAAOAACGA1SRA1JnA1ClAAAYA1IjA1HXA1GhAABQAAEKAAByAACGA1RjA1QLA1PhA1OXAABQAAByAAEQAAAEAACyAAAOA1pnA1odA1XjAADGA1nRA1mlA1hhA1cNAACuA1gFA1fLAACCAABIAAAMA1lXA1kNAAA0AABmAADOAACGAAAOAAD2AAD8AACa"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0856
