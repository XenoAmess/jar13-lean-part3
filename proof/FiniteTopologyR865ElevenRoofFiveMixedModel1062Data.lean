module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1062

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1856, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 132, 136, 144, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [132], [65], [258], [260], [513], [68], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1596, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨390, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨474, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1872, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33616, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33722, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨12672, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨33376, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1674, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12976, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨21120, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨10245, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33418, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1292, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25222, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨25344, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨215680, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨13452, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24684, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17712, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10627, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨18867, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨215472, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨1162, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19587, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨216192, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨21632, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨328067, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨876, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17590, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨345267, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨590467, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨667756, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨346758, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨25680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨346880, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346160, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨347216, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨525408, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42240, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨656512, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨21514, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53258, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329481, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395018, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨394506, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602883, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨394892, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨600832, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨34825, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨37504, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨362508, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393600, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨430092, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207232, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨33548, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53644, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557116, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328371, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨329427, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207536, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨208592, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14032, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787200, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786480, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨196997, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨11987, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394960, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10931, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨393904, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨230025, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426636, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353289, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨525616, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨6533, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨216074, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333830, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨334208, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨418432, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨20534, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21766, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20912, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434186, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537776, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨13520, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600112, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨414464, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨206854, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨665651, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨655466, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨10329, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨18537, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨206938, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨655414, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨596074, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨217861, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨798826, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨796777, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨786540, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨12378, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨393306, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨590597, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403459, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨35589, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨614489, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨589929, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨20586, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨680026, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨602163, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨412419, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667696, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨589877, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨208985, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨661609, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨600172, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38016, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨19205, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673795, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨656134, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨197769, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨404617, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418944, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨37638, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨231434, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨352361, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨417898, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨327769, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨333914, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨221829, ⟨[(0,6), (2,6), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨656000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1572960, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1138693, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨399365, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨25734, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨6617, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨197081, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1204230, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨413744, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨694, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨197301, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨18485, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨25612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197353, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨221913, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨230101, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨622677, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51285, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53334, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨232064, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨348931, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨208524, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41606, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨41520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19717, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨7817, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨341641, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799360, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨340713, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨435328, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨6889, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13036, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328969, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207596, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨746, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨363056, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨335418, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1769913, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573306, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365107, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1579449, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572924, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1750, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329273, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362576, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364627, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363776, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨381321, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36950, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348649, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1835088, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20972, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12041, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨804869, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨19541, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1329157, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨819280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217141, ⟨[(0,6), (2,6), (2,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨218197, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨590933, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨661557, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨662613, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨363142, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨35459, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨787078, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨42118, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨418826, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19075, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨25306, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25066, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨248272, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680320, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨614787, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨610693, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨807296, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨347148, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1134595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨807002, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨442426, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328915, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414800, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨376889, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446544, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨210697, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨668752, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨624640, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1049226, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11833, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049302, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33494, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51667, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674181, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787590, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨1238, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565296, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨13578, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585210, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨655792, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨237961, ⟨[(0,6), (4,6), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨666089, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨221673, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BmedAgdbALYVAFtPAAGZAABEACCDAAJFAAFYAAbjAAMlAAE4AAOnAABqAAUNAARJAABaAATLAADaAACyAAWHAAA6AAaJAAZLAABOAAEIAACKABPNAAeJAABaAAgLAADaAA0XAAjBAAA8AApnAAmhAABkAAolAACEAAB4AArHAAA6AAzfAAuRAABAAAyhAAxlAABcAACyAAEiAACiABEnAA3lAACEAA5HAAA6ABDfAA8RAABAABCBABBTABAhAABUAAAqAAAOAAFWAACWABGHAAA6ABOfABJRAABAABNlABMpAAFAAAGiAACyAACiABRHAAA6AB9fABURAABAABonABXlAACEABdXABahAABkABcBAAA8AAB4ABnJABgLAABOABmBABlTABkhAABUAAAqAABMAAFWAACKABsLABrJAABOAACKAB8JAB1BABwXAAA8AB0lABzpAAFAAAFOAAEIAB7lAB6hAB5XAABcAAEmAAEWAAEIAACKACBnACAlAACEAACWAAHIADajACFlAAE4ACHRAABAACPNACKLAADaACMJAABaACOnAABqAACyACRnAABqAC3JACULAABOACkHACXFAAFoACdXACahAABCACcBAAB0AAB4ACjfACiBAChhAAE0AADOAAAQAACgAC2fACvhACoXAABCACuFACtBACsTAAFKAACuAAAQAAEIAC1FAC0BACzXAAAeAAEAAAEWAAEIAACSADZfADGHAC7FAAC-ADBhAC-XAABCADABAAE0AAAQADFBADEXAAB0AADOAAB4ADQhADPTADKXAAAoADOFADNBAAFKAAAQAACKAACuADYLADXBADWFADVXAAAeAAFIAACKAAFGAACyAAHCAFkfAEFNADeJAABaADgLAAAyAEAFADjHAAC-ADlRAABAADxlADsXADphAABcADrBAAAeAABGADwBADvhAAB4AAAqAAAQAD5XAD4nAD1hAABkAD3BAAAeAABGAACyAD_BAD-hAD9nAADwAACyAAAqAAAQAEElAEDnAACEAAD-AADIAE9FAEIHAAC-AEiXAELRAABAAEXnAEOhAABkAEQlAACEAEWJAETLAABOAEVBAAAeAABGAAEMAEhLAEaJAABOAEglAEdBAAAeAEfhAABcAABGAAEMAAD2AEwnAEllAACEAEvJAEoLAABOAEqRAABAAEuBAEthAADwAAAqAAAQAAEMAE8LAEzRAABAAE1JAABOAE7lAE6BAE5hAAB4AAAqAAAQAAEMAAD2AFjlAFAnAACEAFCRAABAAFWLAFNhAFGJAABOAFMHAFJBAADEAFLXAABcAAAQAACKAFVBAFQJAABOAFUHAFTXAAB0AAAqAACKAABGAFiHAFdBAFaXAAB0AFchAADEAAAqAFhhAFgXAABcAAAQAABGAAD2AADIAFsHAFnFAAFoAFrlAFqnAACEAAHIAADIAACSAFvRAABAAIZFAFyHAAFoAHMJAF1NAABaAGNnAF4lAACEAGMjAF7DAADyAF9ZAADUAGLfAGALAABOAGGXAGDhAABkAGFBAAAeAABIAGKBAGJhAADwAADQAAAQAACSAACQAGPLAABOAG1DAGejAGTlAADIAGXhAGWpAAFeAAFOAGZZAAAaAGdfAGcpAAFeAAFOAACgAGqBAGplAGihAAB4AGkXAAAeAGofAGnZAAAaAAAqAACgAACQAG0fAGzhAGylAGvXAABcAGxZAAAaAAEmAACQAAEWAACgAHLTAHKjAHBhAHApAG7BAAFQAG9XAAFUAG_ZAAFSAAAQAAFOAHJBAHEXAAAeAHIZAHHpAAFSAAFOAAEAAAEWAAD2AAGUAH0lAHPnAACEAHpDAHSjAADIAHoLAHdhAHWBAAB4AHYNAADaAHaXAABcAHcZAAAaAAFaAHfNAADaAHnBAHiXAAAeAHmTAHlZAAAaAAAqAAFMAAFcAAIcAHtLAHsNAADaAAAGAHzTAHyjAHxpAAFAAAGcAAIcAAAOAIONAH3LAADaAINjAH8DAH7nAADyAACyAIMTAILnAIAZAADUAIGXAIDhAABkAIFBAAAeAABIAIKBAIJhAADwAADQAAAQAACyAAAOAACQAIYDAITnAISjAADyAACQAIXjAIWpAAFeAAG2AACQAAAGAJrlAI6JAIdNAABaAIfnAACEAIhLAABOAI5DAI0HAIzfAImZAABsAIojAADkAIuBAIrXAAB0AIthAADEAAAqAIyhAIxXAABcAADKAAC0AACgAI4TAI3pAAFAAAFOAABMAAAEAJqDAJVHAI-jAAHaAJAnAACEAJCZAABsAJULAJTfAJMBAJHNAAAyAJJXAAB0AJLhAADEAAAqAJONAAAyAJShAJRXAABcAADKAAC0AAHIAAIcAJXnAACEAJbLAJaNAADaAACKAJpTAJgBAJfpAAFAAAGiAJohAJjXAABcAJnZAJmpAAFAAAGiAADKAAEiAAAOAAAEAKZJAJuNAABaAKYDAKXjAJ4ZAJznAADUAJ1HAABsAJ3LAABOAAEIAKIXAJ_nAJ8hAABkAJ-BAAEwAAB4AKBLAABOAKHHAKEhAADMAKGBAAB0AAB4AAEIAKQfAKLLAABOAKPBAKOhAABGAADQAADKAKWTAKVhAKUBAABGAADKAADQAACMAACQAAAEALXDAK-nAK9jAKeZAADUAKsNAKhLAABmAKnXAKkhAABkAKmBAAEwAAB4AKrBAKqhAABGAADQAADKAKyXAKvhAABkAKxBAAEwAAB4AK8BAK3TAK2hAABGAADQAK7fAK6HAAH8AACKAAAKAADKAACQALWLALBNAADaALVfALUHALFZAABsALNXALIBAAB0ALMhALLjAADMAACQAAB4ALTjALSBALRhAABGAADQAADKAACQAACKAAHCAACyAAAEAWGnALblAACEAQBFANMDALfjAADyAMTfALsJALjLAABOALlNAACIALrTALoPAAAkALqRAAAmAACQAAACALyTALvPAAAkALxRAAAmAACQAL0HAAC-AMGhAL3BAADwAMBNAL6LAAAyAL8XAABkAMAPAL_RAAAEAAAOAAC8AMFRAMEPAAAEAAC4AAAIAMORAMJPAAAEAMNLAMMNAAAyAAC4AAC8AMSNAMRLAAAyAAAOAAAIANDPAMWTAAAkAMYRAAAEAMuJAMbLAABOAMlhAMeBAADwAMkNAMhHAACKAMjXAABkAACGAAACAMtNAMoHAACKAMsBAMrXAAAeAAGsAABwAAACANCNAM5hAMyBAADwAM4LAM1HAAAuAM3XAABkAACGAAAOANBLAM8HAAAuANABAM_XAAAeAAGsAABwAAAOAAAIANJhANGBAADwANIZAAAaAAEsANLZAAAaAAEsAO-HANPfAAC-ANzhANSBAADwANUXAABkANyZANhLANYJAABOANaNAAAuANgRANdPAAASANfTAAAmAAHSAAA-ANpTANkPAAAcANmjAADUANoRAAAmAACQANxNANwPANtRAAASANvJAACKAAAOAAHSAAACAAAQAOXNAN2LAAAuAOMPAOBRAN6ZAAASAN8jAAHkAOABAN_XAAAeAAAqAABGAOLXAOEBAAAeAOKjAOHTAAFMAOJJAACKAAAOAABGAAGsAOWZAOPjAADUAOVRAOSTAAAmAOUJAACKAAC8AACQAAEsAOrJAOaLAABOAOqTAOdRAAAmAOlPAOgjAAFMAOkXAOjBAAAeAABGAAGsAOpZAOojAADUAACQAAEsAAACAOvTAOuRAAAmAAA-AO9RAO4PAOzZAAASAO3BAO2XAAAeAAGoAAGqAO8BAO7XAAAeAAGoAACmAAAIAQAPAPfjAPCZAADUAPIhAPFXAABkAPHBAADwAAAQAPKRAAHkAPWJAPVfAPOLAABOAPUBAPRNAACIAPTTAAFMAAACAAGQAACSAPeNAPdfAPaLAAAyAPcTAAFMAAAOAACSAAA-AP_RAPohAPjBAADwAPlXAABkAPnZAAASAAAQAPqZAAASAP-fAP1JAPuLAABOAPwNAACIAP0BAPzTAAAmAAACAABGAP9NAP4LAAAyAP8BAP7XAAAeAAAqAABGAAEMAACSAAB6AAA6AShPAQuRAQFjAAHkAQHZAAASAQtDAQYXAQLTAAAmAQTLAQOJAABOAQQhAABkAQSBAAA0AAB4AQVhAABkAQXBAAA0AAB4AQaTAAAmAQmLAQhNAQefAAAyAQgHAAHgAACWAQlhAQkBAAHmAAFWAAAqAQshAQrNAQqBAAHmAAFWAAACAAAqAADIARqTARXfAQyZAAAcARGNAQ1LAAAUAQ_XAQ4hAABkAQ-HAQ7DAAAgAQ9BAACGAAB4AAAiARDDARCHAAAgAAAiARFjAAFMAADIARQXARJhAABkARPHARMDAAAgAROBAACGAAB4AAAiARWHARTDAAAgARVjAAFMAADIAAAiARpHARajAAFMARoDARjhAReBAABUARgZAAAcARiXAABkAAFWARnXARmBAAHcAAB4AAGsAADIAAAiASgHASbNARyfARvLAAAyARxJAACIAAAOASAXAR1hAABkAR_BAR4LAAD6AR8DAR7JAAD4AAAOAR-JAAD4AAAOAAB4ASQZASHLASEDAAEYASGjAADUAADIASPhASOBASLDAADeASNjAADUAADIAAESAAGsASahASZBASULAAEWASYDASXJAAEUAAAOAAE6AAESAAGsASfJASeLAABOAAACAAAIAAAiAVDDAUWfATVNASmLAAAyAS8jASpZAADUASrJAACIAS1hASuXAABkASwHAAH8AS0RASzTAAAmAAAAAAAiAS3HAAH8AS7RAS6TAAAmAAAAAAAiAS-JAACIATGhATBXAABkATFTATERAAAmAACQAAC8ATUBATPHATKZAABuATORATNTAAAmAAC8AACQATTTATSRAAAmAAAiAAAAAAB4ATvjATYZAADUATeXATbhAABkATdBAAEwAAB4AToRAThTAAAmATjHAAH8ATnLATmJAABOAACKAAACATuJATrLAABOATtHAAH8AAAiAAA-AURJATyLAABOAUChAT1XAABkAT9ZAT4HAABuAT8RAT7TAAAmAAACAAAiAUBRAUATAAAmAAACAACQAUKHAUFZAABuAUJBAUIXAACGAAAqAAB4AUQBAUPRAUOTAAAmAAACAAAiAAB4AUVRAUUTAAAmAAC4AAA-AVCZAUrhAUajAADUAUeTAUdRAAAmAACQAUqHAUlNAUiLAAEYAUkJAAEKAAC8AUpJAUoLAABOAAACAAC4AAB-AUtjAADUAU9HAU8RAUxTAAAmAU3LAU0NAAEYAU2JAABOAAC4AU7JAU6NAAEKAAACAAC8AACQAVBTAVARAAAmAAAiAAB-AAEsAWFHAVgJAVbfAVILAABOAVajAVLZAADUAVTXAVOhAABkAVQNAACIAVSBAACGAAB4AVVNAACIAVZRAVYTAAAmAAACAAAEAADIAVfZAVejAADUAADIAAEsAWENAV1hAVkXAABkAVsLAVnfAAAyAVrZAVqjAADUAADIAAEsAV0jAVvZAADUAVzTAVyRAAAmAAAEAAFiAADIAWDjAV4ZAADUAWCfAV7LAAAyAWBBAWARAV_TAAAmAAFiAAAEAAB4AAEsAADIAAISAAA6AZcJAWNfAWKNAACIAWMLAABOAABmAYfPAWQLAABOAYeNAW_RAWUZAAASAWqDAWpjAWYFAAAEAWalAACQAWihAWdXAACYAWfHAAAGAWhBAABGAACGAWkHAAAGAWoXAWnBAAA0AAB4AACOAAHIAW-jAW3XAWuhAACYAWwlAACQAW2HAWzBAAD4AW1FAACKAAB4AACSAW9BAW8hAW7HAAFcAACSAAICAAAQAAHIAX1HAXKDAXDTAAHeAXJlAXGjAAEMAXIZAAEKAAHIAACuAXkhAXXlAXOBAAFGAXQXAABcAXWZAXTTAAAcAXVFAACKAAESAAAQAXZFAACKAXjjAXiTAXdXAAAoAXfZAAAcAXhBAAFsAAAQAACuAADIAX0XAXnFAACKAXxTAXujAXrlAADSAXtBAAD4AAB4AXwBAAD4AABGAXzBAAD4AAEOAAICAYdFAYMDAYDXAX6BAAAeAYAlAX9jAADIAX_ZAAAaAAHIAYCTAAAkAACuAYLhAYKBAYHjAABGAYJZAAAaAAHIAACGAAICAYcjAYbZAYQlAABKAYWhAYTBAAB2AYVXAAAqAACGAYaXAYZBAAAeAAGQAAGsAACSAAH8AAAiAABmAZbjAZaZAY9DAYklAABKAYmFAAAaAYoLAABOAY8NAYzhAYsHAAEKAYyRAYvBAABGAYxXAAAqAACGAAAiAY5RAY4XAY3BAAAQAAB4AAICAY7HAAEKAAAiAABmAY_lAABKAZRTAZQFAZDLAABOAZPNAZKhAZHBAAB2AZJHAACKAAA6AZMRAAAmAZOHAACKAAA6AABmAAIQAZZHAZYFAZVLAABOAZXNAACKAAACAAHUAAAWAAEsAABqAfANAdxPAa-TAaLFAZiDAAAkAZ0fAZlHAAC-AZnZAAAcAZtXAZqRAAAmAZsLAAAUAADGAZvLAAAUAZzlAZyRAAAmAADGAACyAZ2ZAAAcAaKjAaDXAZ6hAAAoAZ8RAAAmAZ-lAADSAaCLAaBHAAAuAACSAACyAaFlAADSAaJBAaIhAAFKAAICAAAQAAHIAaNZAAAcAatLAaQfAAAUAasjAaTlAADSAajhAacHAaXBAAFqAaZDAAGUAabXAAAoAAAQAaeXAAAoAaiBAahDAABGAACSAACGAarXAaoHAanBAAD6AAB4AaqRAAAmAAAiAAICAAHIAa9lAawjAADSAa8DAa1XAa0RAAAmAADGAa5HAa4fAAAgAAHIAa7RAAAmAAAiAAD-AACyAcsRAbtFAbCZAAASAbEDAAAEAbafAbHHAAC-AbXlAbQBAbLhAAB4AbNXAAAeAbPjAACQAAAqAbWXAbThAABcAbVjAACQAABGAAAQAbZLAAAyAACyAbmXAbljAbehAACYAbglAACQAbkLAbjHAAAuAACSAACyAAHIAbshAbrBAbqjAAC0AAHIAAAQAAICAcNlAbwjAACQAb2LAbzZAAASAb1fAAAyAAHIAcChAb5ZAAASAcBHAb8XAABcAcABAb_DAABIAAD-AAHMAAAAAcMHAcFZAAASAcLBAcKXAcJDAAA0AAD-AAAqAAEiAAAAAcrLAcQZAAASAcSfAAAyAcqjAcdXAcWhAACYAccBAcZDAAA0AcbHAAD6AACSAAB4AcphAckBAchDAABGAcjHAAIiAACSAcoDAcnHAAHgAACGAAAQAAICAAHIAACyAdwLAdRFAcwHAAAuAdQlAc_jAc0DAADIAc2ZAABKAc8XAc5BAAAeAc7fAAAyAACSAc-fAAAyAACSAdBfAAAyAdHhAdEBAAB4AdGXAABcAACGAdPXAdKBAAAeAdODAdNZAAAaAACUAABGAAICAACuAdvlAduHAdVfAAAyAdjZAdchAdZBAAFCAdbXAABcAAESAdejAABKAdiBAdhDAAEYAAEyAAEOAdpXAdmhAABcAdoBAAD6AAEOAdtBAdshAAFCAAICAAESAAAiAACuAAAOAe_jAemDAd_FAd2ZAAAaAd-fAd5HAAC-Ad7lAADIAd9LAAAyAACyAAEsAeNlAeCZAABKAeMfAeFLAAAyAeHHAADkAeLRAeKTAAAmAAAAAAAiAAEsAelLAeQfAAAyAekZAebhAeUBAABGAeWHAAEYAeaRAeZXAAAqAACGAAAiAedHAAEYAejRAeiXAehBAAAQAAB4AACOAAAiAAEsAACyAe-HAexFAeqfAAC-AewZAetlAABKAevLAAAuAACyAAEsAe9lAe0ZAABKAe8fAe3LAAAyAe7RAe6TAAAmAAFiAAAEAAEsAAIQAAA6AABqAgclAfvFAfuRAfjPAfGTAAAmAfIjAACQAfefAfLHAAC-AfdLAfUBAfPXAAAeAfRhAAB4AfTZAAASAAAqAfWDAAAEAfchAfZXAABcAfbZAAASAAAQAABGAAACAfiLAfhZAAASAAHIAAACAftjAfmZAABKAfsfAfpHAAC-AfrDAADIAAA6AAEsAABqAAA-AgbRAgMPAfzjAACQAgLLAf2ZAAASAgAhAf5XAABcAf_fAf-BAf9HAADYAACKAAHOAAHIAgKfAgJBAgIXAgFDAAA0AgHHAACGAACKAAAqAAHKAAHIAABmAgOTAAAmAgaDAgZLAgYjAgTZAABKAgXfAgWHAADkAACKAACMAABqAAACAAGkAAA-AACwBCJZA3YfAl_PAh4DAgjHAABuAglTAAAcAgnVAABEAhTRAhEnAgrjAADUAgtFAAAEAgzNAgwLAAAyAgyJAAGwAAAAAg7XAg2hAABkAg6JAg5LAADgAAACAACKAhDBAg-hAADeAhCJAhBLAADgAAACAACKAAAeAhKJAhHNAAGwAhJLAADgAAACAhQLAhNFAAAEAhPNAAAyAACKAhSFAAAEAAAAAhvJAhonAhnFAhYNAAF0AhajAADUAhghAhdXAABkAhfBAADeAAG6AhilAAIaAhmBAhlLAADWAAACAABwAAAiAhuFAhrNAAF0AhtLAADWAAACAAAiAh3NAh0nAhzLAAAyAAAOAh2LAAAyAAAOAAAIAicjAh7nAADUAh9TAAAcAh_VAABEAiPRAiILAiDJAADgAiFlAACQAiHNAAAyAACwAiONAiLJAAGwAiNlAACQAACyAAACAiXJAiWlAiTLAAFgAiVNAAH6AAACAACuAibNAiaLAAAyAAAOAAAIAkMXAifVAABEAjRRAiiTAAAcAi4NAilJAAGwAinLAAAyAixFAiuhAirlAADQAitnAABkAACyAiwBAADKAABGAi3nAi0hAABkAi2lAAHqAADIAAD-AjCnAi7hAABkAjBBAi-FAADKAjAlAAHqAADIAABGAjQLAjFJAADgAjPlAjIhAADQAjOBAjLFAADKAjNHAACGAACKAABGAACwAAACAjTTAAAcAjvNAjinAjXLAAAyAjZhAABkAjdlAjcJAAHCAAAOAjhHAjgBAACGAABGAAByAjuFAjtlAjqJAjnBAAFyAjphAAGoAABGAjsLAAAyAAAOAACuAAEyAkLJAkAnAjzhAABkAj7HAj6LAj3FAACcAj5BAACGAABGAAACAj_lAj-LAACyAAACAAByAkKLAkJlAkIFAkFBAAFmAkHhAABgAABGAAEyAACuAAACAAAIAkOTAAAcAkQVAABEAlIRAkrLAkUNAAAyAkWJAADgAkmlAkfFAkaHAACeAkeBAkdhAAB4AAD8AAD4AklBAkkHAkjhAAGuAADuAACKAAAeAkqFAkpHAACeAAEMAADIAlHNAkuJAAGwAlAFAk7BAk2hAkzlAAB4Ak1nAAHoAACyAk6lAk5nAAHqAADqAABcAk_lAk-nAAHqAAD0AAEQAlGBAlFlAlEnAAHqAAD-AADIAAAeAAACAlmNAlblAlMLAAAyAlaJAlXFAlQnAAHCAlWhAlTBAAB4AlVHAACKAAG6AACCAlZnAAHCAAEyAAAOAllHAlknAlfLAAAyAljFAliJAACKAAAOAADIAACuAAByAl-JAl3lAl2LAlzFAlsHAACcAlyBAlvhAAB4AlxnAACyAACCAAG6Al1nAACyAAEyAAACAl9HAl8FAl7LAACcAAACAADIAAByAAAIAsjDAmCHAABuAoKjAmFnAADUAnBNAmmJAmJFAAF0AmLlAAH6AmbRAmOLAAAyAmUhAmRBAABGAmTXAAAqAAAeAmaBAmXTAAAKAmZXAAAQAABcAAB4AmhhAmeBAABGAmgXAAAqAAAeAmlBAmkXAAAQAABcAAB4AmoLAAAyAm4hAmrBAABGAmtXAAAqAm3FAmyRAmxlAADIAACyAm2TAm1lAADIAACyAAAOAAAeAm8FAm7lAADIAACyAnABAm_XAAAQAADqAAEiAnlFAnElAADIAnSJAnHLAADWAnNBAnKXAAAQAnMhAABGAABcAnRhAnQXAAAqAAEGAAEWAngRAnZBAnWXAAAQAnYhAABGAABcAnfLAneXAndhAAAqAAFGAAD4AACyAnkVAnjpAAFSAAG2AAA-An9LAn8JAnthAnqXAAAqAnsBAABGAAAeAn1RAnwlAAFgAn0BAnzXAAAQAABcAAB4An3lAAFgAn7BAn6XAAAQAABcAAB4AACKAoJJAoEhAoBXAAAqAoDBAABGAAAeAoIBAoHXAAAQAAEoAAEWAACKAp8NAoNLAAAyAo5JAoQFAAF0AomhAobXAoUnAABkAoWlAAGoAoaRAoZTAAAKAAFMAACQAolBAoelAAGqAokRAohTAAAKAojVAAA-AAB-AACQAAAeAowRAopVAAA-AorTAAAKAovlAounAAHCAABqAAB-Ao4lAoznAAHCAo3BAo2XAAAQAACYAAC0AACQApnnApIhAo9XAABkAo_BAADeApHFApClAAIaApGRApFTAAE6AAC8AACQAAAeApeTApVRApMFAAE6ApSBApPXAAAQApRlAACuAABcApUlAACuAAB4ApdlApYFAAIaApcBApbXAAAQAACYAAC0AACQApmlAphFAAIaAplBApkXAAAQAACoAAFkAAC8Ap7RAp6TAprFAAE6Ap1hApwXApvlAABeAACyAp0BApzlAAF4AACyAAAeAp5BAp4XAAAQAADqAAEiAAFMAAIcArEnAqRhAqAXAABkAqCBAADeAqQFAqPJAqMRAqHLAADWAqJTAAE6AqLVAADcAAACAqOlAAIaAACQAAD4AAAeAq5RAqgFAqVTAAE6AqXVAADcAqfBAqaXAAAQAqeJAqdLAADWAAACAACqAAE0Aq4JAqrLAqkVAAAwAqmlAACyAqqBAqpTAAAOAAB-AAB4AqzBAquXAAAQAqyTAqxlAACuAABcAAGSAq3TAq2lAACuAAB4AAFqAACKAq9BAq8XAAAQAACYArDJArCFArBlAAIaAACQAAC0AAFcAr6LArPRArKJArJTAAAOAAFMArOVArNFAADcAACKAABqArnJAraXArZlArUhAABgArWBAAAQArYFAADWAAC0AACQArmhArdFAADWArlVArkBArjTArilAAGeAACQAAFMAAAeAAAiAACYAr5VAr0hArzlAruBArtFAAB4AACKAryXArxFAADOAACKAAD4AACQAr4BAr3XAAAQAACYAAFcAAA-AsiVAsNRAr-FAADcAsIhAsHlAsCXAAGsAsGBAsFpAAHuAAFOAAAeAAEIAsMBAsLXAAAQAAEoAAEWAshJAsYXAsRBAAAQAsXhAsWlAsVpAAFUAAFOAACQAAEWAsghAsfBAselAsdpAAHuAAFOAACQAAIgAACYAAIcAABmAxbjAsmnAADUAt-NAspLAAAyAtJJAsslAAH6As2RAsvTAAAKAs1FAsyHAACKAs0VAAA-AAAWAAHUAtIFAs9XAs6BAAFyAs8hAAAqAABIAtHhAtAHAACKAtGTAtFBAtEVAAHGAAA6AAA0AACuAABcAAAEAthTAtORAtNlAADsAACyAtgFAtXXAtWlAtTHAACWAtVpAAFSAAGcAACyAtflAtaHAACWAteVAtdpAAFSAAGcAAA6AACyAAAEAt9FAtsXAtnHAtmlAACWAACyAtrlAtqpAAFSAAIEAACyAt8RAtzHAtyhAtxBAACUAAC6AADqAt7BAt6VAt5hAt4lAAB4AACyAADqAAAWAAC6AAAOAAFiAwAJAudLAuClAAFgAuYFAuFHAACcAuLRAuITAAAOAuKVAAAwAAAWAuRhAuOXAAAqAuQBAAHEAAA0AuXBAuWTAuVXAAFmAABcAACuAABIAucRAubVAAAwAAIQAAAEAvXHAu2FAurXAuiBAACGAukhAAAqAuqTAunRAACaAuplAACWAABIAABUAuvRAuuVAAAiAABmAuxlAACWAu1hAu0BAACUAAA0AABcAvEBAvDVAu6XAAB0AvCRAu9hAACUAvBlAvApAAFSAAFOAABcAAAEAABmAvWRAvPlAvITAADsAvOVAvNXAvMhAAAqAABUAAAeAAACAvVhAvUVAvTXAAAqAAAeAABmAAB4AAAEAv_TAvuFAvlBAvgXAvdRAAESAvfpAAFSAAFOAvkVAvjpAAFSAAFOAAA6AvthAvoXAAAqAvsVAvrpAAFSAAFOAAA6AAEWAv-VAv3XAvyhAAAqAv2lAv1RAADsAAAEAAEIAv9BAv8lAv7RAADsAAAEAAEIAAAeAAA6AAGUAxSVAw3HAwUXAwFBAAB0AwHhAAAqAwNFAwKlAACWAwMRAAAiAABIAwTTAwSlAwRRAADsAAAEAAB4AABUAwoRAwXFAAAiAwjlAwiBAwbhAACUAwhLAweTAADsAwgpAAFSAAIIAADqAAAeAwnLAwmpAAFSAAG2AACyAwyTAwxBAwshAACUAwwlAwvFAACWAAAEAABcAAA0Aw2FAw1lAACWAACuAAAEAxRFAxQRAxFXAw8BAAGAAw-hAAAqAxELAxDTAxClAADsAAFGAABUAAEWAxPBAxMlAxJTAADsAxLpAAFSAAIEAxOpAAFSAAG2AAD4AAAGAACKAxaFAxZRAxYlAxXHAACWAAA6AACwAAA-AAISAz3XAyanAxfhAABkAx9NAxiLAAAyAx8BAxxFAxmJAAFyAxuRAxpTAAESAxrHAACGAxtVAAGAAAAWAxwlAAG8AACQAx7lAx0JAAHCAx2HAACGAx6TAx5RAACuAAAEAAFiAADIAABGAyZBAyAHAACGAyKFAyHRAyETAAESAyGVAAGAAAAWAyJlAAG8AACQAyYJAyXRAySTAyPLAAAOAyRlAACuAADIAyWVAyVLAAAwAAGUAAAWAAAEAACKAABGAz2VAzHLAyeNAAAyAy2RAyrFAyiBAAGAAyqhAylHAAAiAynJAAAwAyplAAGsAAEMAABGAy1lAyuhAAGsAy0BAyxHAAB0AyzJAAAwAACKAABGAADIAzGFAzFlAy-HAy7hAACOAy9BAAB0AABGAzEJAzBhAABgAzDBAAFmAABGAAAGAACQAAAEAzjRAzWFAzLBAAGAAzVhAzOlAAGsAzUJAzRNAAA-AzTHAAAiAAD2AACyAABGAziJAzZNAAA-AzhHAzcBAAB0AzghAzflAAGsAADIAABGAAD2AAD-Az1JAz0FAzrBAzoNAAFyAzqHAAB0AAD2AzzhAzylAzvNAABiAzxHAACOAAD2AACQAABGAAAEAAIcAABqA2lRA1OTA0XNAz8LAAAUAz-JAAAKA0KnA0BlAACuA0JFA0IBA0FHAACaA0HhAAEOAABcAAEQAADIA0WFA0VBA0OHAACaA0UVA0ThA0SlAAB4AACyAADqAAA6AAD0AAD-A0zFA0aHAACaA0mnA0dlAACuA0lBA0kJA0hLAAAOA0jhAAEOAABcAAEMAAEQA0yLA0pJAAAOA0xlA0wBA0vVA0uhAAB4AAD8AAA6AAD4AAEMAAD2A1NlA02nAACuA1CLA05JAAAOA1BVA1ABA0_HA0-hAABwAADuAACKAAAeAABqA1MJA1LVA1KhA1JBA1IHAABwAAD2AAAeAADuAABmAAD-AADIA1-VA1nLA1SNAAAyA1UJAAAwA1eFA1XHAAAiA1dBA1clA1bhAAB4AAD8AAEMAAD4A1mlA1lHA1kBA1jhAAGQAADuAAAeAACKAADIA11JA1qNAAA-A10HA1tFAAAiA1zlA1yBA1xhAAGQAADuAAAeAADIAAGUA19FA18BA17lA16hAAB4AACoAAC8AAC6AAFiA2kHA2jnA2OJA2HLA2EFAACcA2GlAACyAADIA2NNA2KlAAHCA2MFAACKAADIAAACA2aNA2RLAAAyA2ZBA2YFA2XhA2WlAAB4AAC8AACoAAFiAAC6A2iFA2hBA2ghA2flAAB4AAC4AACqAAC2AAGkAABqAAAWA3XFA3WlA25LA2qNAAAyA2yJA2tHAACcA2xBA2whAAB4AACYAAA0A24HA23hA22BAAB4AAA0AACYAAAGA3NJA3CnA29NAAHCA3BBA3AhAAB4AACYAAA0A3MhA3HNA3GBAAB4AAA0A3LVA3KBAAB4AAA0AABmAACYA3VnA3UTA3TBA3ShAAB4AACYAAA0AAAOAAIcAACQAAAEA8eXA5bnA3cjAADUA4iDA35PA3gVAABEA34RA3jBAAAQA3llAAHqA3vLA3oJAADgA3uNA3rHAAEYA3thAABkAADYAAEqA3xTAAAcA33NA30hAABkA32FAAAEAAB4AAACAABoA37hAABkA39BAAAQA4VHA4AVAABsA4UlA4LNA4EJAAHwA4GLAAEYA4KRA4JTAACuAAF-AABoA4TJA4OLAACyA4STA4RRAACuAABoAAACAAEqAAGKA4hlA4gRA4dJA4aLAACyA4cTAACuAADAA4fTAACuAADAAAIeAADYA42PA4zRA4mlAAHqA4yFA4pBAADKA4vJA4sLAADgA4uhAABkAABGA4xhAABkAABGAADIA41VAABEAABoA5EFA49lA46BAAG8A48hAABkAABGA5DHA5CVA5BRAAAiAACQAAGKAADkA5aHA5ZVA5SNA5JLAABmA5RlA5MJAACwA5QTA5PRAACuAAAEAAFiAADIA5YTA5XRA5WlAACuAADIAAAEAAF8AAHWAADiA7XLA6YVA5fPAABEA6XlA6KFA5vJA5kBAAFmA5mDAADWA5ohAABgA5uTA5rRAAAOA5tjAAFgAABGAABUA57BA5yDAAAQA50HAAB0A56TA53RAAEuA55NAAACAAAGAAAgA6BDA5-jAADIA6ANAADaAAEqA6FTA6ENAAACAAEqA6JHA6IhAAHsAABUAAAgA6WHA6NDAABsA6VTA6QNAAACA6URA6TJAAAOAAEqAAAEAAF8AADiAAHYA7WlA61PA60RA6dhAADQA6fJAADgA6nFA6iBAADKA6kjAACQA6mDAAAEAABGA6zNA6yHA6rTAAAcA6tBAAD6A6vjAACQA6xDAAEYAABGAADiAAEqAABoA7FDA7EjA65FAADIA7DRA68hAAAqA6-JAAFgA7CNA7BHAAEYAADiAAEqAABoAABqA7VFA7UjA7JJAAFgA7TRA7MTAADsA7SHA7PBAAFWA7RhAAAqAABUAAAWAABoAABqAAHWAAHYA8dJA8cNA7zVA7cPAABEA7ylA7rFA7gBAAG-A7ijAAH2A7khAABiA7mHAACKA7qTA7pRAAAIAAIeAADAA7xHA7uDAABsA7wRAAA-AAAEAADiAAHYA8JPA8IRA8HlA74hAADQA76jAACQA8ADA79FAAAEA7_HAAAGAADiA8GBA8DFAADKA8FHAAFaAADiAABGAAHYAABoA8bjA8WDA8VlA8OhAAAqA8QFAADIA8URA8THAAEMAADiAABoAAHYA8aFA8ZHAACKAAA6AAHWAABqAACgAAIUA-4nA9DPA8iVAABEA9CRA8llAAHqA8njAADUA87DA8qFAAAEA86HA8tTAAAcA8zLA8wNAAEYA8yJAADgAAEqA85NA84hA83BAADeAAAeAABcAAACAADiA9BhA9AFA8_BAAHoAAEQAADIAABcAABoA91DA9GjAADUA9klA9JFAAIaA9jHA9YNA9NLAAEYA9PJAAHwA9XTA9SRAACuA9WBA9VhAADeAACYAAAeAAF-A9eTA9bRAACuA9dVAABsAABoA9iJA9hLAACyAAAUAAEqAADiA90hA9zVA9uLA9pNAABmA9tJA9sRAAAwAACQAAEqA9wBAADeA9yHAABsAACGAAGKAABcA-XTA94jAADUA-OlA97RAACuA-NFA-GNA-FVA-ALAAACA-EBA-DhAAB4AACYAAA0AABoA-MJA-LBA-KhAAB4AACYAAA0AAEqAAAEA-WHA-VRA-UFA-TVAAAiAAGKAADIAACQAADkA-3HA-2FA-rJA-cNAACKA-qLA-fjAADUA-lRA-iVAAAiA-klAACyAAGKA-phA-oBAAEiAAA0AACYAAAUA-1NA-0LA-vVAABmA-xjAADUA-zlAAEIAAGKAAF-AAEqAAF8AAAgBBKJBAPVA_YHA-9PAABEA_DRA_ANAAA-A_CLAAAwAACgA_FDAABsA_PTA_OlA_NFA_KLAAAAA_MNAACKAACgAAAEAAHYA_XFA_WhA_VlA_UBAAB4AAA0AACuAACCAAAEA_8TA_pLA_cRAAAOA_ePAAAcA_ijA_hlAAFgAAHYA_ohA_nDA_mFAADWAADiAAH8AACYA_7NA_6lA_tjAAH2A_5DA_wPAAAcA_yRAAAIA_4hA_3BA_2FAAB4AADiAACGAACYAAH8AAHYAACgBAOFBALDBAALAADWBAKNBAJhBAEPAABEBAIjBAHBAABGAACGAAFMAAICAAAUBANPAABEAAAgAADiBApPBAoRBATLAADgBAnNBAmlBAXjAACQBAhHBAaDAAAGBAghBAdBAAFGBAfFAACKAAAeAAICBAlDBAkFAAAEAADiAAH8AAHYAABmAABoBBJjBA2DBA1lBAuLAAFgBA0NBAxFAADIBAzHAAEMAADiAABmAAHYBBIFBA9TBA8RBA7lAADsAAHYAABoBBHHBBGhBBBNAACKBBFLBBEBAAHEAAHSAAACAAICAAAWAAHWAABqBCILBCHNBBOVAADaBBwHBBfPBBeRBBTDAAEYBBdlBBWjAACQBBYFAAG4BBchBBbBAAG0AAAeAADuAAHYAABoBBvjBBiDAAEYBBuFBBtRBBmTAABMBBshBBrBBBqlAAB4AAHYAAHSAAICAABoAAHWAABqBB-PBB9RBB8lBB1jAACQBB7DBB6BBB5hAABIAAICAACGAAH8AAHYAABoBCGjBCFDBCEhBCDBAABGAACGAAICAAA6AABqAAEqAAIUBgxfBQ2XBGDhBCOnAABkBEkPBDHTBCuDBCTBAAHSBCVjAAAoBCjLBCYNAAAUBCcJBCblAABgAABKBCilBCfFAABYBChHAAAgAACKAABKBCtlBCmFAABYBCoHAAAgBCsNBCrJAAGoAAEgAABWAABKBCwjAAAoBC8LBCzNAAAUBC7lBC2JAABgBC6FBC5HAACOAAEKAAAaAABKBDGlBDFFBDAHAACOBDENBDDJAAGoAAEgAAD2AAAaAABKBD1VBDylBDRHBDMBAAB0BDOFAACOBDQDAAA6AAAaBDhJBDUNAABiBDWLAABgBDeFBDZBAAB4BDbjAABCBDdpAAFUAAFOBDgjAABCAABWBDrFBDkRAAGsBDqLBDnNAAAyBDppAAFUAAE-AAAOBDvLBDuNAAAyAACKBDxjAABCAAEgBD0jAABCAABKBENNBD-JBD5lAAGoBD9RBD8jAAHiAABKAACuBEALAAAyBEMRBELjBEGFBEFlAACQAACyBEKHBEJDAAE8AAAaAAAAAAEgAAAOBEjLBEWJBERlAABgBEVRBEUjAAA4AABKAACuBEiRBEhlBEcFBEbjAACQAAIABEgDBEfjAACQAAIAAAAaAACwAAAIAAACBE-lBE1JBEoNAAGoBEqLAABgBEwHBEvVBEuRAAGsAAASAABmBE0VBEzRAAGsAAASAABmBE5VBE4RAAGsAAASBE9NBE8LAAAyAADmAADoBFqLBFBNAAAyBFZVBFYRBFPFBFGHAAAiBFIJAAAwBFOTBFLBAAESBFNpAAFUAAG2AAGGBFXDBFWjBFTHAADMBFVJAAAwAACKAABKAAAaAAASBFpJBFojBFjDBFeHAAE8BFiRBFhTAAAOAAGGAAASBFnFBFmHAACcAAA6AAAaAABKAACwBGCJBGBTBGARBFvNAAAKBF5FBFyHAACaBF0BAAESBF4DBF3pAAFUAAFOAAEEBF_HBF-DBF9jAAE8AABKAAAaAAEIAAASAAGGAACyBJJBBHuFBGpJBGINAAFyBGKLAAFmBGQRBGNTAAESBGPVAAGAAAACBGoPBGXDBGUTAAHSBGWVAAA8AAACBGZHAACGBGhnBGgVBGdjAABqBGflAAG8AABKAAIWBGnVBGmlBGlpAAHAAAFOAAEEAABmAAASBHJRBGsTAAESBGuVAAGABHEPBG1nBGyjAAIOBG0lAAG8AABKBG9NBG4LAAAyBG8lBG7jAACQAAEgAACyBHDlBHCLBHBjAACQAAIAAAACAACwBHINBHHLAAAyAAAYAACsBHlNBHMLAAAyBHkPBHRDBHQTAAHSAAAOBHbnBHUHAACGBHWlAAG8BHajBHZTAAFMAAAOAABKBHdHAACGBHjlBHiVBHhpAAHAAAIYAADGAACyAAASBHtVBHsPBHpDAAA8BHrHAAB0AAEKAAASAAA-BJIDBIJPBHyHAACGBH0TAAHSBIANBH3LAAAyBH9JBH6RAAIMBH8VAAA8AAAiBH_VAAA8AAAABICVAAA8BIIJBIHLBIGRAAA2AAAiAAACAACKBILHAACGBIrNBIOLAAAyBIWJBIVRBISTAAAKBIUVAAA-AAAsAAASBIgnBIfTBIeRBIbjAAEwBIdlAACuAABKAAASAAAYBIqVBIpTBIojBInRBImlAAEeAACyAAASAAEgAAAYAAAsBJHVBIyLBIxRBIwJAAAwAACKAAASBI8nBI7TBI6RBI3jAAEwBI5lAACuAABKAAASAAGOBJGJBJFTBJEjBJDRBJClAAEeAAEIAAASAABWAAGOAACKAAAsAAAaBL9NBJMLAAAyBKwJBKVlBJqRBJRTAAAKBJjDBJUVAAA-BJcjBJXHAAEMBJZFAADIBJbPAACQAAAsBJgPBJfFAAAEAAB2BJinAAHCAABqBJlnAAHCBJpPBJojAACQAABGAABUBKEFBJ3DBJ2PBJvTAAIKBJxVAAISBJzHAACKBJ1jAADIAAH-AAASBJ5nAAHCBKDPBJ8HAACKBKCTBKBVBKAjAAC4AABGAAIWAAB8AAASBKUDBKTPBKInAAHCBKMHBKLTAAAgAAEOBKSTBKRVBKQjAAC4AAB2AAAiAAEOAAASAAAaBKjRBKiFBKZTAAAKBKhDBKcPAAAEBKeHAACKBKgVAAA-AAGEAACAAAB4BKvDBKuPBKtFBKoTAAIKBKqHAACKBKsVAAISAABwAAB4AAASAACABLmnBLTPBLGjBK_DBK2TAAFMBK4VAABqBK6HAAH8BK-RBK9FAAAEAAAAAAAOBLFlBLCTAAFMBLERAACQAAAOAACABLSDBLRFBLOTBLLHAAAgBLNlAAHUAABKBLQRAAAEAAAOAAB2AABGBLlTBLkRBLhFBLeDBLZjAAEyBLbHAACaBLdlAACuAABKBLglAACuAACABLjlAACuAAB4AAASAAAYBL8DBL1PBL0FBLrRAAAEBLzlBLyTBLvHAAAgBLxjAADIAAEgAAAOAACyAAEiBL7jBL6lBL5FAADIAAEiAACyAAEgAAEcBPnJBOkFBM1LBMCHAACcBMgDBMTPBMGRAAAEBMQlBMJnAACyBMLTAAFiBMNVAABQBMPjAADIAAH-BMSVAABQAAGQBMfRBMcjBMXnAAD-BMZTAAAOBMblAADIAAGGBMeVAAAwAAE0AAASBMqRBMplBMmPBMljAACQAABGBMoVAAAwAAA6AACABM0lBMzPBMyjBMvnAACyBMxTAAC8AAB8AABGAAASAACABN3DBNMPBM9HBM6TAAAgBM8VAAA6AAACBNLnBNElBNBTAAHUBNDVAAIQAAACBNKjBNHRAAAEBNJVAABqAAGQAABKAAEWBNgjBNXnBNWRBNRTAAEyBNTHAAH8BNVlAADIAAGIAAASBNZlAADIBNfTBNeHBNdRAACaAAASAAEWAAGGBNunBNtRBNoHBNlTAACaBNnVAAAiAAACBNsTBNrlAACuAABKAAFqAAASBN2VBN1TBN0RBNzHAAAiAAEWAAASAAFMAABmBORHBOQlBN_RBN8TAACaBN-VAAAiAAACBOJnBOIPBOHjBOETAADCBOGVAABqAAACAABGAAASBOPTBOOPBONjAADCAABGAAASAAB8AACABOjnBOcPBObjBOWVAABqBOaRBOZTAAFMAAACAAIWAABGBOiTBOhRBOglAACuAACAAAASAAGUAAEWBPmDBO_HBO-jBOzPBOqTAAAgBOsnAAH8BOylBOvLAAHyBOxVAAA6AAACAAB4BO9lBO2LAAHyBO4nAAH8BO8RBO7VAAB6AABmAAASAAB4AAB2BPVLBPKRBPJlBPIjBPFPAACQBPHVAAAwAAAsAAB2AAB4BPUlBPTPBPSjBPPnAACyBPRTAAC8AAEOAAB2AAASAAB4BPlnBPePBPdjBPaTAAFMBPcVAABqAAACAAB2BPkTBPjRBPilAACuAAB4AAASAAGOAAEWAAAaBQlHBQYPBP9DBPsVAAA6BP2nBPvTAAAgBP1RBPyjAAH8BP0FAAAEAAB2AAAIBP8LBP7FBP6RAAAEAAA-AAHKAABmBQJnBQIjBQBTAAFMBQFRBQElAACQAACABQHVAABqAAAIAABGBQXFBQWlBQPRBQOjAACQAABGBQVLBQUTBQTjAADCAABGAAB8AAEcAACAAAAaBQkVBQjRBQcFAAAiBQiDBQhjBQglAAB6AAB4AAB2AAAaAAASAADoBQ1DBQuVBQtFBQslBQrjAADIAAEkAAFGAACKBQ0PBQzFBQyRAAAEAAA-AACKAADoAAEKBWkNBQ5LAAAyBT3JBSklBRpRBRUFBQ_TAAAKBRHDBRCPAAAEBREjAADIBRGnAAHCAAFMBRJVAAA-BRTBBRMHAACKBRSPBRPhAAB4BRRjAACQAAAqAAAWAAAQBRoDBRXVAAA-BRhPBRaTAAAKBRcjAACQBRgBBRfhAABIAAAqAAAeBRjnAAHCBRnjBRmHAAEMAAAsAABqAAAaBSJFBSIPBR5DBRuTAAIKBRwnAAHCBR4hBRzBAAB4BR1HAACKBR3VAAISAAG6AACCBR7nAAHCBSHBBR-hAAB4BSAHAACKBSGTBSFVBSEjAAC4AAAqAAIWAACCAAAQAAASBSjDBSiPBSTHBSOjAAEMBSShBSRBAAFGAAAeAAAqBSVnAAHCBShBBSahBSZVAAH0AAAiBSgTBSfVBSejAAC4AAAqAAAiAACCAAAeAAASAAAaBTKRBS_FBSoTAAAKBSyPBSrDAAAEBSxBBSwhBSvjAAC0AABKAABcAAAQBS0HAACKBS2VAAA-BS-BBS9DBS8jBS7hAABGAABcAABKAAAWAAGCBTJDBTIjBTDTAAAKBTHBBTGhAABGAABcAAAeAABKAAAaBT2PBTnDBTaFBTPTAAIKBTZhBTSVAAISBTUHAACKBTYBBTXjAABGAABKAAG6AABcBTmjBThHBTeTAAAgBTgnAAH8AACuBTlBBTkhAABGAABcAAAeAABKBT1jBT0hBTzFBTyBBTtnAAFwBTvHAACKBTxTAAFuAACuAAAQAAAaAABcAABKAAASBVhPBU0DBUZjBUInBT9TAAFMBT_VAABqBUHRBUCFAAAEBUGBBUFHAAH8AAAAAAAeAAAOBUYlBULRAACQBUXTBUOHAAAgBUQFAADIBUWBBUVVBUUhAABGAADqAAAiAAAeAAAOAACyBUznBUmTBUllBUeFAAHUBUgHAAAgBUkBBUjhAABUAAAqAAAeAABKBUylBUrFBUqRAAAEAAAOBUxBBUwRBUvhAABIAAAqAAAOAAAeAABKAAEgBVYjBVDnBU4TAAFMBVCBBVBRBVAFBU9hAAC0BU_lAACQAABcAAAaAAAOAAAQBVXhBVWFBVJRBVIBAAC0AAAQBVVTBVOHBVNBAADAAAAQBVUVBVTBBVSlAAB4AACyAAAQAADGAAAOAAAaAADqBVgFBVfBBVelBVdhAAB4AAAqAABKAAAQAAAaBWZjBV-DBV9RBVwnBVvTBVoFAAEyBVqlAACuBVuBBVthAABGAABcAAAeAAAYBV8lBVzFAADIBV7VBV6BBV3HAAB6BV5hAABGAADqAAAeAADmAACyAAASBWYTBWXRBWWFBWLnBWKBBWFHAACaBWHhAAEOBWJlAACuAABcAAAQBWNHAACaBWVhBWUVBWTBBWSlAAB4AACyAAAQAAA6AADqAAAaAAASAAAYBWjnBWihBWhTBWgRBWflAACuAABKAAASAAAYAAAqAAEgBdYJBaxFBYKLBXTRBWqHAACcBW-lBW1PBWuDAAAEBWwjAACQBW0BBWzhAAB4AAAqAAAQBW3nAACyBW5VAAAwBW9DBW8jAADIAABqAAA6BXSjBXJPBXCDAAAEBXEnAAIcBXIBBXHhAAC0AABcAAAQBXPDBXMnAAD-BXOTAAAOAAGGBXRVAAAwAAA6AABKBXvlBXWHAACcBXuPBXjDBXanAACyBXcTAAFiBXihBXfBAAB4BXhVAABQAAG6AACCBXtBBXmhAAB4BXsjBXpnAACyBXrTAAC8AACCAAAqAAAQAAASBYJPBX8DBXzHAACcBX7hBX6jBX3nAAD-BX5TAAFiAACuAABKAABcBYIjBX_HAACcBYHBBYGhBYDnAAEiBYFTAAFkAACuAABcAAAQAABKAAASBZuDBY5PBYgjBYTnBYQTAAFMBYSVAABqAAACBYVlAADIBYbHBYYTAAAgBYaVAAA6AAACBYfhBYeBAABGAAEGAABcBY4lBYrTBYkHAAAgBYmnAAHUBYqBBYphAAB4AAAqAAEmBY3VBY2hBYvRAAAEBYxnAAIQBYzBAAB4BY1HAAA6AAEmAAAqAAACAABKBZTjBY8lAADIBZInBZHRBZATAAEyBZCHAAH8BZGBBZFhAABGAABcAAGMAAASBZSTBZRRBZMHAACaBZQBBZPhAABGAABcAAEGAAASAAGGBZtRBZinBZhlBZYTAACuBZgVBZbHAAAiBZfBBZehAAB4AAAqAAGMAAACAABKBZsVBZlHAAAiBZrBBZqlBZphAAB4AAAqAABKAAEmAABmAAASBawBBaLHBZ2RBZzTAACaBZ1VAAAiAAACBaKPBaFjBZ-TBZ7hAADABZ9lAADCAABcBaEVBaBhAAE0BaDnAABqAACCAAACBaJhBaIlAAB4AABKAAAqAAASBalnBacPBaXjBaURBaRTAAFMBaTVAABqAAACBaWVAABqAAIWBablBaahAAB4AAAqAABKBakTBajRBaghAAEOBailAACuAABcAAASAAGUBavlBaqPBaphAAB4AAEABauVBathAAB4AAEAAAA6AAEEAAAQBdXDBcMPBbpjBbEHBa3TAAAgBa5nAAH8Ba7VAAA6BbDLBa-lAAHyBbChBbBBAABGAAAeAABcAAACBbSnBbPRBbILAAIcBbKlAACQBbOBBbNhAABGAABcAAAeBbRVAABqAAAiBbkLBbbRBbWlAACQBbaBBbZhAABGAABcAAAeBbjBBbehAABGBbiTBbhlAAC8AABcAACCAAAeBbohBbnBAABGAAAeAAEoBcLlBb4LBb3hBb2BBbvTAACkBbxVAABSBbzHAAH4Bb1RAABIAAAiAAAeAAAqBb-HBb7TAAAgBb9VAAA6AAACBcKnBcJBBcERBcDhAABIAAAqBcITBcHhAABUAAAqAABMAAAeAABWAABKBdWRBchLBcYlBcRVAAAwBcVjBcUHAAHyAAAsBcXnAACyAABqBcgjBcfBBccVAAAwBcehAABGAABcAAAeAABKBdBHBcujBclnAAH8BctVBcolAAB6BcsBBcrhAABGAABcAAAeAABmBdAlBc5nBc4BBczTAACuBc3VBc2hAAGQAAAqAAACAAAeBc_VBc-BBc9hAAGQAAAqAAAeAABmAABKBdNnBdMTBdFlAACuBdLBBdKhBdJjAABGAABKAABcAAAeAAGOBdVjBdUBBdTVBdShAABGAAEoAAAsAAAeAABWAAASAAAaBfsPBevDBd2HBddVAAA6BdtnBdgTAAAgBdsRBdjjAAH8BdlFAAAEBdrBBdqhBdplAABIAABKAAAqAAAeAAAIBd1LBd0lBdzRBdyjAACQAAIAAAA-AACwAABmBeKnBeJFBeAlBd7RAAAEBd9TAAHUBd_VAAIQAAAIBeIjBeDRAAAEBeFTAAFMBeHVAABqAAAIAABKAACKBeoLBeZlBeYFBePRAAAEBeRjAADIBeXVBeWhBeVBAAB4AAD4AAAqAAA-AACKBenBBegRBefjBeeFAAAEAACKAABKBemVBelhBekjAABGAABKAABcAAA-AAD4BeuFBetlBesjAADIAAEgAACyAACKBfZjBfYHBfBnBe0TAAFMBe2VAABqBfARBe_BBe-FBe7hAAC0Be9lAACQAABcAAAaAAAQAAAIBfRlBfERAACQBfITBfHFAADCAAAaBfQLBfPBBfOVBfNhAAE0AACCAAAIAAAQAAAOBfXhBfWVBfVBAAE0AAAQAACwAABcAAEKBfrHBfqFBfplBfiRBfhBBfghAAB4AAAqAAAQBfoVBfnhBfmBAAB4AAAQAAAqAAA-AABKAAAaAAEKBgwVBgpDBgQjBgPRBf-HBfzlAAB6Bf1nAAH8Bf9LBf4FAAAiBf8BBf7hAABGAABcAAAeAACyBgOFBgBlAADIBgHnBgGBBgFhAABGAABcAAD4BgNLBgMBBgLhAABGAABcAAD4AACyAACKAAASBgoRBgnlBgaHBgZhBgWBAAGQBgYFAAAiAAAeAAAqBgiLBghBBggFBgfhAAB4AAAqAACKAAD4BgmnBglTAACuAAAYAAEgAABKAAASBgvHBguFBgtRAAAiAAASAAAaAAEKAADoBkvPBicDBh1nBhMVBhJFBg-JBg5LAABQBg7lAAIQBg9jAABqAABKBhETBhBjAABqBhDlAAHUAABKBhINBhHLAABmAAF-AAEqBhLHAAA6AADiBh0RBhVTBhQFAAAEBhSjAAFMBhUlAACuAABKBhXFAAAEBhzHBhuLBhfJBhcjAAIcBhelAACyAABKBhtNBhijAAD2BhohBhlBAAEWBhnXAABkAAAeBhsBBhrXAAD6AAAqAAB2AAEqBhyNBhxJAAAGAAF-AAACAADiAABoBiHJBiAVBh5HAAA6Bh_FBh8NAAISBh-LAABQAACgAADiBiGRBiFlBiEjAACQAAHIAAHYAABoBibLBiaNBiTHBiMVAAA6BiSlBiRRBiQjAACQAAHIAABoAAHYBiZlBiYFBiXjAADIAAHIAADiAAHYAAEqAAIUBkCjBiznBiyFBihVAABqBixRBiqBBilhAAC0BinlAACQBipXAAIOAABcBislAACQBiwhBivXAABkAAAQAACAAABoAAAaBjrJBjYXBjHRBjALBi5hAAA4Bi_FBi8VAAAwBi-lAACQAAHYAAAaBjGNBjDVAAA-BjFlAACQAAHYAACgBjXHBjWVBjLhAABCBjVFBjONAACKBjULBjRBAAB0BjTTAAAAAAB8AACgAAAaAABoAACSBjqHBjdRBjclAACQAAHYBjphBjoFBjhNAACKBjnLBjmlBjlBAAB4AAAQAAHYAACgAAAaAAICAACSBkBNBkALBj1XBjwVAADaBj0RBjzlAACQAAHYAABoBj_FBj-hBj9BBj6VAADaBj8RAAC0AABoAAAQAAICAAAaAAIUAAEqBkuHBktFBksnBkrlBkcNBkJLAAEIBkLJAACKBkRXBkOBAAG8BkQhAABkAABGBkbBBkWRBkVhAAB4AAAqBkaTBkZhAAB4AAAqAAAOAAAQBkqJBkfLAACyBklXBkiBAAG8BkkhAABkAABGBkpBBkohAAB4AAAqAAAQAAEqAABKAAHIAAAaAACSBmdTBmcVBmbRBliJBk1NAAAIBk3LAAAOBlhnBlMXBlDFBk8BAAEuBk-hAABkBlAlAACuBlCHAAAiAADYBlFlAACuBlLHBlIhAABkBlKBAAB0AAB4AADiBlOlAACuBlYFBlXhBlSBAAEOBlWDBlVHAAAiAACGAAAQAABcBlghBlfDBleBBldjAABGAABKAAAeAAAaAABcAACgBmWnBl_HBlmFAAAiBlolAACuBlyXBlxNBlsLAAACBluhAABkBlwBAAB0AAB4AAEqBl-DBl9NBl2LAAACBl8BBl7hBl6jAABGAABKAABcAAAeAAEqAAAaBmVNBmUFBmLXBmEBAAEuBmGLAAACBmIhAABkBmKlAACuAADYBmNLAAACBmPlAACuBmTBBmShAAEOAABcAACGAADiAAEqBmaLBmZNAAACAAEqAAIUAAASAAEsAACMCsgbCK1ZBsOfBoRPBmkTAACMBmmVAAEsBmoRAAASBniJBmvnBmsLAAIUBmuNAAEqAAACBnHHBmyNAAEqBm0FAADiBm-XBm9LBm8lBm5BAACGBm7hAABcAAEOAACuAAACBnGBBnFLBnEhBnDlAADYAACuAABkAAACAAEuBnhFBnglBnXXBnMDAAAaBnONAAEqBnWLBnRBAAAeBnThAABcBnVjAABKAABGAAACBnZNAAEqBnfLBnehBndBAAB4AAB0AABkAAACAACuAAAiBoQNBoPLBnmnAACgBn8XBn7lBnyFBnrhAABcBntDAAAaBnvBAAAeBnxjAABKAABGBn0hAABcBn6BBn3DAAAQBn5HAACGAAAiAAEOAACuBoGFBoFlBoAHAADiBoEhBoDBAAB4AAB0AABkAACuBoOBBoNhBoMlBoLHAADYAAAiAACuAABkAAEuAAAOAAAIBqlDBpAjBoVHAACSBoXFAAAaBoZnAAHIBoblAABKBorNBoeJAAEqBoqLBolXBoiBAAAQBokhAAAqAAB4BopBBoohAABGAABkAAG8AACyBo_LBo-JBo5XBowBAAAQBo2RBozTAAAOBo1hAAAqAAB4Bo4hAAAqAAB4Bo9BBo8hAABGAABkAAG8AACKAAEIBqQnBpZJBpENAAEqBpGLAAIUBpSXBpJFAAAaBpLhAAICBpNBAAAQBpRVBpQRAABoAAC0AADaBpYVBpVRAABoBpXlAAHYAACQAADaBptXBpcHAACSBpqRBpfhAAICBphFAAAaBppNBpkLAACgBpmlAAHYBpoBAAAQAAB4AACKBpslAAHYAACQBp_RBpwHAACSBpyVAABoBp-hBp1FAAAaBp9NBp4LAACgBp8BBp7TAAB8AAAAAAB0AACKAABCBqHLBqCNAACgBqGVBqFlAAHYAACQAAA-BqPhBqKFAAAaBqOVBqNlAAHYAACQAAAwAAA4BqSFAAAaBqkVBqVRAABoBqdBBqclBqZhAACABqbXAAAQAABkAACQBqjhBqilBqhXAABcAAIOAACQAAC0AABqBrNnBq8JBqpLAAIUBqrNAAEqBqzHBqulAAHYBqwFAADiBqyjAAHIAADIBq7VBq2lAAHYBq4RAABoBq6jAAHIAACQAAA6BrEVBq_RAABoBrBlAAHYBrDjAAHIAACQBrMHBrHFAADiBrLNBrKLAACgAABQAAISAAA6Br3VBrQRAABoBrwTBrvFBrUHAADiBraLBrXNAAACBrZJAAF-AAAGBrqJBrdNAAEqBrpjBrkhBrhBAAB2BrjXAAAqAAD6BroBBrnXAAAeAABkAAEWAAD2BrujBrtlAABKAACyAAIcAAAEBr2FBr1jBr0lAABKAACuAAFMAAAEBr7FBr6HAADiAAA6BsHJBsCTBr_NAAEqBsBLAAF-AABmBsGjBsFlAABKAAHUAABqBsNLBsMlBsLjAABKAABqAAIQAABQB8KXB2dNBvqJBtXPBsUVAADoBscDBsXHAAEKBsZFAAAaBsbRAAASAAAiBs2jBsfRAAASBshlAABKBsvHBsoLBslnAAEgBsnTAAAYAACuBsqBAAD4BssFAACKBsuhAAAqAAB4BsxhAAAqBs1BBs0FAAAeAAAiAAGQBs4RAAASBtKHBs7FAACKBtJlBtEnBs_LAACyBtBBAAD4BtDhAABcAABGBtGBAAD4BtIhAABcAABGAADIBtWlBtVnBtOLAACyBtUFBtRBAAAeBtThAABcAABGAAAiAAH8AAB6BuVDBtsjBtbHAAEKBtdFAAAaBtflAABKBtnRBtiVAAA-BtkhAAAqBtmBAAAQAAB4BtpBAAAQBtrhAAAqAAB4BtuHAAEKBuGnBt3lBtyhAABcBt0VAACwBt2BAAAQAAE0BuFRBuCTBt7LAAAOBt9BAAAQBt_VAAAIBuBhAACCAAE0BuEFAAAaAADCAACQBuUTBuTVBuKRAAAIBuMBAAAQBuOFAAAaBuShBuRlAABcAACQAAC0AABqAAFMBvPHBu8nBufLBuaFAACKBuclAACyBuejAAEgAADIBuvlBuiBAAD4BuqRBulVAAA-BunhAABcBupjAABKAABGBusjAABKBuuFAACKAAAEBuxFAACKBu7RBu6jBu1VAAA-Bu3hAAAqBu5BAAD4AAB4AADIAAAEBu-FAACKBvIlBvBjAABKBvHRBvGTBvFVAAAIAABqAAFMAAAEBvORBvNTBvMVAAAIAAIQAAHUAAAEBvpVBvanBvTLAABmBvVlAACwBvXRAAA-BvZjAAIAAACQBvoTBvdRAAAIBvnjBvmFBvhBAAAeBvjhAAAqBvllAABKAABIAAAEAAH8AAAgAAA6BySFBvtDAAAaBw5PBvwRAAASBwmLBwHHBv8nBv1jAABWBv3BAAAeBv5VAAAsBv7hAAEoAABGBv-TAAGOBwGlBwBBAAAeBwDhAABcBwFjAABKAABGAACuBwbjBwKlAABKBwSnBwNVAABmBwPBAAAeBwRhAAAqAAGQBwUBAAAeBwaTBwXVAAACBwZhAAAqAAGQAACuBwlnBweVAABmBwklBwhBAAAeBwjhAABcAABGAAB6AAH8BwwlBwpjAABKBwrBAAAeBwvVBwuhAABcAABGAAAwBw4VBw1jBw0nAABqAACyBw3HAAAsAAHyAAAwBxdjBw8lAABKBxQLBxLHBxAnAABWBxCBAAAeBxIRBxFTAABMBxHhAAAqAABUBxKhAAAqAABIBxPTBxOVAAACAAA6AAAgBxShAAAqBxUBAAAeBxcTBxbVBxaHBxZRAAAiAABIAAH4AABSAACkByDHBx2nBxlLBxihAAEoBxkBAAAeAABGBxvRBxoBAAAeBxuhBxrTAACCBxtlAABcAAC8AABGBx1lBxyBAAAeBx0hAABcAABGAACQBx6RBx5VAAAiAABqByCLByBlBx-BAAAeByAhAABcAABGAACQAAIcByRTByQnByPVByILAAACByOlByLhAABcByNBAAAeAABGAAHyAAA6AAH8AAAgB06LBzXDByWBAAAQBy8HByjnByalAAEEBygPBydVAAA6ByfhAAEAAAB4ByihAAEAAAB4BytPBymTAAGUByoRAAASByshByrlAABcAACuAAEOByzjBywlAABKByyhAAAqAAB4By3RBy2VAAIWAABqBy7TBy6VAAACAABqAAFMBzSRBy_PAAASBzFjBzChAAAqBzElAABKAAB4BzNTBzIVAAACBzMhBzLnAACCAABqAAE0BzRhBzQlAABcAADCAADABzWTBzVVAAACAAAiAACaB0NPBz0jBzbRAAASBznnBzeVAABmBzmHBzhBAAEmBzjlAABKBzlhAAAqAAB4AAAiBzplAABKBzzTBzsVAAACBzyHBzvBAAGMBzxhAAAqAAB4AAAiAACuB0MlB0BnBz4TAAGGBz6RAAASB0AHBz9BAAEGBz_hAABcAABGAACaB0DRAAASB0LTB0KHB0HBAAGMB0JhAABcAABGAAH8AAEyAADIB0njB0QlAABKB0eTB0TVAAACB0VhAAAqB0dRB0cnB0bBB0aHAAEmAAA6AAB4AAIQAAAEB0mHB0lnB0iBAAEmB0khAAAqAAB4AAHUAAAgB01nB00lB0vHB0shAABcB0uBAAEGAABGB0zTB0yVAAACAAA6AAAgAADIB05TB04VAAACAABqAAFMB1yRB1XlB0-PAAASB1MDB1BjAABKB1LHB1EBAAAQB1GhAABcB1KnB1JTAACuAAFkAAEiAACcB1WHB1PhAABcB1RjAABKB1VnB1UTAACuAAFiAAD-AACcB1xHB1aPAAASB1mDB1dBAAAQB1lhB1gjAAAqB1knB1jTAACCAAC8AACyAAB4B1wnB1vTB1qhAACCB1uBB1tVAAG6AABQAAB4AAFiAACyAACcB2cHB2JlB12jAABKB2APB17DB16VAAA6AAAwB1_nB1-TAAGGAAAOAAD-B2IDB2HnB2EBAAAQB2GhAABcAAC0AAIcAAAEB2TPB2SnB2RVB2ODAAA6B2QjAABqAADIAAAwAACyB2bDB2ajB2XBAAAQB2ZhAAAqAAB4AACQAAAEAACcB8JLB5MJB3jPB2sjB2jnAAEgB2lhAAAqB2nTAAAYB2pRAAASB2rlAABKAACuB3IDB2vTAAAYB2xRAAASB2zFAAAaB2_nB2-HB23hAADqB25VAAA6B27BAAAQB29lAACyAAB4AACaB3BBAAAQB3HHB3GhB3FlAABcAACuAAEOAACaB3KRAAASB3YnB3NlAACyB3XFB3QVAADmB3SBAAAeB3WHB3VhAADqAABGAAB6AADIB3aTAAAYB3iFB3hlB3eBAAAeB3ghAABcAABGAACuAAEyB4RDB3ujB3nFAAAaB3pBAAAQB3rlAABKB3thAAAqAAB4B4EnB3xhAADqB3zFAAAaB4BRB32TAAAOB3-HB35VAADGB37BAAAQB39lAACyAAB4B4ABAAAQAADAB4DBAAAQAAC0B4QTB4HBAAAQB4JRAAAOB4LFAAAaB4PhB4OlAABcAACQAAC0AAFMB4tjB4UnAAEgB4iTB4XlAABKB4fFB4aBAAAeB4cRAAAOB4ehAAAqAABIB4hRAAAOAAAEB4klAABKB4sFB4rHB4oBAAAeB4qhAAAqAABUAAAgAAHUB4_nB4wlAACyB4-RB4zTAAAOB49HB48FB43BAAAeB45VAAAiB47hAADqAABGAADIAAAgAACQB5LTB5KVB5DRAAAOB5JFB5GBAAAeB5IHAAAAAAH8AAAEAABqAAFMB6glB57RB5QPAAASB5gDB5TjAABKB5VhAABcB5XFAAAaB5ZBAAAQB5fnB5eHB5dTAACuAAFuAACKAAFwB5uFB5jjAABKB5pHB5mBAAAeB5ohAABcAABGB5tTB5snAACuAAH8AAAgB56TB5xhAABcB55VB54HB51BAAG6B53jAABKAABGAACKAAISAAIKB6HFB5-DAAAaB6AjAABKB6GTB6DBAAAeB6FhAABcAABGAAAKB6fTB6WPB6VHB6UVB6NBAAGCB6PDAAAWB6RjAABKB6ThAABcAABGAAA-AACKB6eDB6ZBAAAQB6bhAABcB6djAABKAAC0AAAEAAAKB7cRB69FB6kDAAAaB6mPAAASB62HB61nB6qBAAAeB6yhB6tTAACCB6vVAAAiB6xjAAAqAAC4B60VAAAiAAH0AAHCB68jB65hAAAqB67BAAAeAAFGAAEMB6_PAAASB7PDB7OnB7DBAAAQB7NhB7MHB7HTAACCB7JVAAIWB7LjAAAqAAC4AACKAAB4AAHCB7bTB7anB7ThAACCB7ZBB7YHB7XVAAG6AAISAACKAAB4AAHCAAIKB7yFB7fDAAAaB7xVB7oPB7nnB7kjAABqB7mHAAAsAAEMAAHCB7wTB7vjB7sBAAAeB7uhAAAqAABIAACQAAAKAAA-B8ITB8BDB8AVB73BAAAQB7_HB76PAAAWB7-hB79jAAAqAACQAAB4AACKAAA-B8HPB8GjB8FnAAFMAAHCAADIAAAEAAAKAAAyCG-hCD5BCBGNB9dJB8gHB8RDAAEKB8ZVB8UPAADoB8WFAACKB8YRAAA-AAAEB8bFAACKB8dlAAFGB8fjAAEkAADIB8uPB8jVAADoB8lRAAASB8tFB8oDAAAaB8qjAAB2B8slAAB4AAB6AAAiB9KDB8_nB8yFAAAaB80lAACAB88RB83LAAEcB85TAAB8B87jAABGAADCB8-jAABGAACQB9BjAABGB9JTB9GRB9FVAAAIAABqB9IlAACAAACQAAFMB9cVB9TnB9OLAABmB9QFAAHKB9SRAAA-AAAEB9bTB9WRAAAIB9ajB9ZFAAB2AAAEAAH8AAAgAAA6B-hFB9gDAAAaB-IHB9zLB9knAAEWB9sPB9nTAAGOB9pRAAASB9rlAAB4AACuB9ujAAB2B9yTB9xVAAACAABqAAFMB9_RB92lAAB4B94PAAASB96jAAB2B9-nB99TAAEOAAC8AACyB-BlAAB4B-DjAAB2B-HPB-GVAAAsAAAwAACQB-KjAAB2B-WPB-NlAAB4B-VLB-UnB-RRAAASB-TVAABmAAB6AAH8AAHyB-gTB-fnB-alAAB4B-eLB-dVAAACAAA6AAHyAAH8AAAgCARLB_QDB-3HB-mnAAEWB-uPB-pTAAGUB-rRAAASB-tlAACAAACuB-wjAABGB-2VB-zRAAIWB-1TAAACAAFMAABqB-5lAACAB_LRB_CnB-9TAAB8B-_PAAASB_BjAABGAADCB_EPAAASB_GjAABGB_KTB_JVAAACAABqAADCB_PTB_OVAAACAAAiAACaB_8PB_pjB_cnB_VVAABmB_XTAAFMB_ZRAAASB_bHAAEWAAAiB_eRAAASB_kHB_hTAAFqB_jlAABKAACuB_oTB_nVAAACAAAiAACaB_znB_ylB_tTAAGGB_vHAAEWB_xRAAASAACaAADIB_1RAAASB_7TB_6HB_5lAAGIAADIAAH8AAEyCAMHB__nAAEWCAHlCACjAABKCAGRCAFVAAGQAABqAAAECALTCAKVAAACAAIQAAHUCAQTCAPVAAACAAA6AAAgCBFHCAoDCAfRCAWlAACACAYPAAASCAajAABGCAenCAdTAAB8AAC8AACyCAhlAACACAlPCAkVAAA6AAAwCAnjAABGAACQCA2PCArRAAASCAvjCAuVAAE0AAAwCA1nCA0TCAzlAAGGAADIAAAOAAD-CBERCA7lCA6VAAGQAABQCBDnCBCTCBBVCBAjAAH-AADIAABQAAFiAACyAAAEAACcCD4LCCVJCBgnCBLDAAEcCBTPCBOjAAEgCBQlAACyCBSFAAEiAADICBVFAAEiCBfRCBYlAACyCBaTAAAOCBeHCBdjAAEgAADIAAAgAAAECB0PCBjTAAAYCBlRAAASCBpFCBolAAB4AACuCBtDCBslAACAAACuCBzjCByHCBxlAABKAACuAACaAAEyCCCjCB3DAABGCB5FAAB2CB9TCB8RAAAOAAAECCBHCCAlAABKAAHUAAAgCCKDCCFlAACACCJTCCIRAAAOAACQAAFMCCUTCCTVCCSHCCPRAAAOCCRFAAAAAAAEAAH8AABqAAFMCCxlCCkRCCZDAACACCbPAAASCCdFAAB4CCjTCCiHCChVAABwAAISAACKAAIKCCmFAAB4CCwTCCpDAACACCvPCCuHCCtVAAGEAAA-AACKAAAEAAAKCDdRCDEFCC1DAAAaCC3PAAASCDDnCDAHCC7TAAEOCC9VAAAiCC_jAAB2AAC4CDCTAAEOAAAgAAHCCDSDCDRnCDIPAAASCDQHCDLTAAB8CDNVAAIWCDPjAABGAAC4AACKAAHCCDUPAAASCDcTCDbVCDaHCDZjAAH-AADIAACKAAISAAIKCD3TCDmDCDlnCDiPAABUCDkjAABGAACQAAHCCD2VCDvjCDsPCDrnAABqAAHCCDuFAAB2AAAECD1HCD0FCDzPAAAsAACQAADIAAEMAAA-AAAKAAAyCFVFCD8DAAAaCE8PCE7HCEcNCEBVAAAsCEXLCEOnCEFJAACKCEHTAAGOCEJjAABWCELRAAASCENlAAEIAAEeCEQTAAGOCESRAAASCEWjCEVlAABKAACuAAEwCEZRAAASCEbJAACKAAAwCE6LCEzJCEqnCEhVAAAsCEjTAAAYCEljAAEgCEnRAAASCEplAACyAAEeCEsTAAAYCEuRAAASCEyjCExlAABKAACuAAEwCE1RAAASCE5TCE4VAAAsAAA-AAAKAAAyAACGCFUHCFTTCFINCFHVCFCJAACKCFELAAACCFGRAAAiAAA2AAA8CFSLCFNJCFMVAAAAAAA8CFRRCFQVAAAiAAA8AAIMAAAyAAHSAACGCGbJCF8RCFhNCFaVAAA-CFcPAAASCFgDCFfHAAEKAAB0AAA8CF7LCFkPAAASCF4DCFvnCFuHCFplAACyCFrVAADGCFtpAAIYAAHAAACGCF3HCF2lCFzjAABKCF1TAAAOAAFMAAG8AACGCF6TAAAOAAHSAAAyCGaTCGZVCGEPCGBNAACsCGDLAAAYAAAyCGUnCGNNCGIlAACwCGKLAAACCGMjAAIAAACQCGTLCGQlAACyCGSjAAEgAACQAAAyCGYjCGXlAABKAAG8AAIOAAGAAAESCG9NCG8LCG3RCGgPAAASCGyDCGxHCGqnCGlVAABmCGnlAAEECGppAAFOAAHACGsVAAIWCGwjCGvlAABKAAG8AABqAACGCG2TCG1VAAACAAA8AAHSCG7TCG6VAAACAAGAAAESAAFmAAFyCK0nCIfPCIGlCHbLCHEJAACyCHGTAAGGCHIRAAASCHaNCHRFCHMHAAEICHODAAAaCHQjAABKAAE8CHZHCHYBCHVDAAEECHXpAAFOAAFUAAESAACaAAAKCIFNCHuVCHfJAACwCHhjAABKCHnDCHkFAAAaCHmHAAA6AACcCHtHCHqRAAASCHsTAAGGAAAOAAE8CHwRAAASCH6FCHzDAAAaCH1jAABKCH5HCH4JAACKAAAwAADMCIEHCIDJCH-TAAGGCICBCIBpAAG2AAFUAAESAAAwAAAiAAAyCIQJCINVCIKNAADoCIMLAADmAAAyCIPRAAASAAGsCIeNCIdLCIYHCIVVAABmCIXRAAASAAGsCIaVAABmCIcRAAASAAGsAABgAAGoCJ9TCJQVCI5NCIkLAAACCIyJCInRAAAICIplAACwCIvFCIsDAAAaCIujAAIAAACQCIxjAAIAAACQCI4lCI1RAACuCI3jAABKAAA4AABgCJJJCJILCI9RAAAOCI_jAAEgCJFFCJCHAAAACJEDAAAaAAE8CJHlAACyAACQAAAyCJPlCJMRAACuCJOjAABKAAHiAAGoCJUlCJTjAABKAABCCJ2HCJnJCJeFCJbLCJajAAEgAABCCJdNAACKAAAyCJmRCJhLAAAOCJlNCJkpAAE-AAFUAAAyAAGsCJ1NCJ0LCJtFCJsjAABWAABCCJzBCJyjCJxpAAFOAAFUAABCAAB4AABgAABiCJ8BCJ7FCJ6DAAAaAAA6AACOAAB0CKXDCKWjCKLLCKClAABKCKEFAAAaCKKHCKHNAAD2CKJJAAEgAAGoAACOCKVNCKOlAABKCKUJCKRFAAAaCKTHAAEKAACOAABgAAAUAAAoCKzBCKyjCKlLCKclAABKCKkFCKjHCKgNAABWCKiJAAEgAAGoAAAgAABYCKxNCKuJCKplAABKCKtFCKsHAACKAAAgAABYCKwlAABKAABgAAAUAAAoAAHSAABkCVnfCQiXCOJnCL4JCK7LAAIUCK9NAAEqCL3VCLWHCLJPCLCjAABqCLEDAAA6CLGhAAICCLIBAACGAABGCLLRAABoCLNlAAHYCLVjCLQDAAH8CLSBAACGCLUhAAICAABIAACQCLoPCLZjAABqCLnDCLcFAAHWCLeRAABoCLmTCLhhAAICCLjBAAHSCLllAAHYAAB4AABMAAEYCLqRAABoCL2DCLtlAAHYCL1jCL0FCLxhAADuCLzBAAAeAAG0AAG4AACQAAEYAADaCM0VCMbPCL8jAABqCMQDCL_FAAHWCMLTCMCHAAAWCMEhAAICCMKNCMHLAAACCMJBAAHSAAHEAACKCMNRAABoCMPlAAHYAADsCMSlAAHYCMaLCMVNAABmCMZFCMYHAADiAAEMAADIAAFgCMdRAABoCMzLCMgNAABmCMilAAHYCMyjCMpHCMmDAAH8CMoFAADiAAAECMxDCMshAAICCMwBCMvFAAAeAACKAAFGAAAGAACQAADgCNsHCNJTCM4FAADiCM8DCM7PAAAgAABECNILCM_NAAAUCNBhAAICCNHPCNEjAAFMCNGBAACGAABGAABEAADWCNdLCNMNAACgCNOlAAHYCNcjCNRDAAH8CNbPCNaRCNVhAACYCNXBAACGCNZFAADiAAB4AAAIAAAcAAH2CNrRCNqPCNnjCNihAACYCNkDAAH8CNmFAADiAADWCNplAAHYAAFgAAAcAAAOCOIPCODRCOCDCN5TCNyFAAAECN0hAACCCN2lAACuCN4BAAA0AAB4CN7lAAHYCN9FAAAECOBLCOANAACgAACKAAAAAABsCOHNCOGLAACgAAAwAAA-AABECP_PCPODCOtTCOOHAAAgCOQFAAF8COcJCOTNAAEqCOVLAAF-CObVCOajCOZlAAGKAAEIAADUAABmCOsNCOfLAAAUCOrjCOmRCOjhAACYCOlBAAA0AAEiCOqVCOplAAGKAACyAAAiAADUAACKCPNjCO4lCOxHAADkCOzRAACQCO1FAADICO3VAAGKAAAiCPMRCO7FAAAECPDNCO-JAAEqCPABAAA0CPChAACYAAB4CPFVAABoCPLLCPIBAAA0CPKhAACYAAB4AAACAACuAADUCP-jCPhlCPShAABcCPUVAAGKCPaLCPZBCPYHAACGAABsAADeCPgNCPdJAAEqCPfRAACQAAAwAABmCP9FCPkHAADiCPwNCPrTCPoJAAEqCPqLAAAUAACyCPvRCPuVAABoAABsAACuCP8LCP7JCP0TAAF-CP6RCP3BAAAeCP5hAACYAADeAACuAAHwAAEYAAIaAADUCQhVCQCRAABoCQglCQfjCQMDCQHhAABcCQJFAADICQLBAAEQAAHoCQeFCQPHAADiCQdTCQYLCQTNAAACCQVhAABcCQXBAAAeAADeCQcNCQbJAAEqAADgAAEYAAAcAAAEAADUAAHqAABECTmnCRrLCQmJAAIUCQoNAACgCRSVCQ9PCQsjAABqCQyDCQvFAAHWCQxHAAA6AACKCQ0lAAHYCQ8hCQ7FCQ4RAABoCQ6HAADiAAEMAADIAAAqCQ_RAABoCRBlAAHYCRRhCRQjCRLDCRGBAABGCRKFCRJHAADiAAFaAADKCRPFCROHAADiAAAGAAAEAACQAADQCRqPCRVlAAHYCRdFCRYHAADiCRcDCRbRAAAEAAA-AABsCRpBCRojCRnhCRmHCRjTAADACRlRAAIeAAAIAACKAABiAAH2AAG-AABECSrVCRulAAHYCSQPCSBDCRyFAAHWCR0jAABqCSAJCR3RAABoCR_TCR6HAAAWCR-BCR9hAABUAAAqAAFWAADsAAFgCSDjAABqCSPFCSGRAABoCSOhCSNJCSKNAAEqCSMHAADiAAEYAAFgAAAqAADICSSRAABoCSqhCSpJCSiFCSXNAAEqCSZHAADiCShTCSgBCSfjCSeDAABGAAEYAACQAAD6AAAcCSoBCSnjCSmDAABGAAAEAACQAADKAADgAADQCTlPCSulAAHYCS8FCSxHAADiCS7DCS0TAAF8CS6NCS3RAAAECS5JAAEqAAAOAAACAABsCTYJCTNBCTIDCTFTCTCHAAAgCTEhAABUAAHsCTHNAAEqAAACCTMjCTLNAAEqAADaAADICTXDCTWHCTRTAAAgCTVRCTUNAAAGAAACAAEuAAB0AAAQCTkBCTjDCTihCTdTAABUCThRCTgjAABGAAFgAAAOAABgAADWAAFmAABECVmjCUhDCUOPCUBFCTsHAADiCTuVAAHWCT2NCTxTAAF8CTzRAAAECT1lAADIAACuCUALCT5lAADICT_JCT8TAAFiCT-RAAAEAACuAACwAABmCUJlCUEHAADkCUGVAAGKCUIRAACQAAAiCUNBCUMhAABGAABkAAG8CUSRCURVAABoAABECUglCUVFAADICUfBCUaJCUZhAABGAABkCUeLCUdhAABGAABkAADgAADKAAHqCVLPCVKhCVJBCUyHCUnlAADYCUpRAAIeCUtJCUsTAADAAACuCUxLCUwTAADAAACuAACyCVIVCU1lAAGKCU_NCU4JAAEqCU-LCU7TAAACCU9RAABoAACuAACyCVHJCVGLCVDRAABoCVFTAAF-AACuAAEYAAHwAABsAAAQAABkCVlVCVORAABoCVkBCVjlCVaLCVZTCVUNAAACCVYhCVXFAAB4AAAEAABkAAAcCViJCVdNAAEqCVhHCVghAADYAABkAAEYAADgAAHqAAAQAABEAADUCnBPCgeDCbnjCZMXCWfRCVuFAAAECVwlAACQCWOLCV7JCV0nAAIcCV2TAAAOCV4BAAA0CV6hAACYAAB4CWHnCV-hAACYCWENCWBVAABmCWDBAAA0AAB4CWGBAAA0AAB4CWNNCWKBAAA0CWMhAACYAAB4AAHCCWeNCWXJCWSHAAAGCWUhAACYCWWBAAA0AAB4CWdHCWaBAAA0CWchAACYAAB4AACcAAAyCX3TCXIVCWjHAAAWCWlnAABqCW7JCWwNCWpFAAGkCWrBAAC2CWthAACqCWvlAAC4AAB4CW6LCWzBAAC6CW1FAAFiCW3hAACoCW5lAAC8AAB4AAAyCXDLCW-NAAACCXClCXBFAADIAACKAAHCCXHFCXGlAADIAACyAACcCXgLCXTJCXMFAAFiCXOBAAC6CXQlAAC8CXShAACoAAB4CXfNCXWHAAGUCXeFCXZlAADICXbBAAAeCXdhAADuAAGQAAAiAAA-CX2NCX1JCXsFCXllAADICXnHAACKCXpBAAAeCXrhAADuAAGQCX0HCXvBAAD4CXxlAAEMCXzhAAD8AAB4AAAiAAAwAAAyCYvNCYUFCX7lAADICYTnCYILCX_JAAD-CYBVAABmCYDhAADuCYFBAAAeCYHHAAD2AABwCYSJCYLVAABqCYNBAAAeCYPHAACKCYRhAADuAABwAAAOAACuCYuHCYjnCYYLAAD2CYiJCYblAAEMCYdBAAD4CYfVAAA6CYhhAAD8AAB4AAAOCYtlCYmBAAEQCYoJAAEMCYsLCYrhAABcAAEOAAAOAACuAACaCZLLCZKJCY_nCY0FAAD-CY2BAAD0CY-HCY5VAAA6CY7hAADqCY9lAACyAAB4AACaCZJlCZCFAADICZEBAAEQCZIHCZHhAABcAAEOAACaAACuAAAKAAAUCaqnCZPVAABqCZ_LCZkRCZTJAAIcCZVFAAAECZfBCZYhAABGCZalAACQCZeNCZdHAAD2AACOAABiCZjNCZiHAAD2AAB0AAFyCZyFCZnJAAD-CZxNCZqHAAD2CZwBCZthAABGCZvlAADIAAGsAAB0AAA-CZ-BCZ1hAABGCZ9lCZ4JAACyCZ8NCZ7HAAD2AAAiAAA-AAGsAAGACapNCaSRCaDFAAAECaFlAACQCaNHCaIJAAAGCaMhCaLBAABGAAFmAABgCaRhCaQBAABGAAB0AACOCaeFCaVlAADICadhCaYBAABGCacHCabJAACKAAAwAAB0AAGsCaoBCahhAABGCanHCamJCallAAEMAAGsAAAwAAAiAAGAAAAyCbmhCbJNCauBAABGCbIHCa_FCayJAACKCa0RAAAECa6TCa3VAAAWCa5LAAGUAAAwCa-LCa9lAADIAACuAAAOCbDRCbClAACQAAG8CbHTCbGVAAAWAAGAAAESAACGCblLCbMBAABGCbYFCbPlAADICbXJCbWHCbTTAAFiCbVRAAAEAACuAACGAAHCCbkJCbdRCbclAACQAAG8CbjTCbiHCbhVAAAWAAGAAACGAAESAAFyAAAyAABkCgdnCfGNCdFJCb0VCbtFAAISCbvRAAA-CbxlAACwCbzHAAA6AACWCcQHCb3FAACKCb5RAAAGCcFXCb8BAAD4CcAlCb_pAAG2AAFSCcETCcDpAAIEAAFSAADsCcPBCcOhCcJLAAEWCcLTAABUCcNlAAFGAADsAAAqAAGACc0XCchRCcYTCcVFAAAECcXlAACuAACWCcaBAAA0CcghCcdlAABcCcfFAAAEAACWAACUCczFCcolCclLAACyCcnpAAG2AAFSCcqBAAAeCcyhCctLAADqCcxTCcwpAAIIAAFSAADsAACUAAAiCdEBCdDhCc-FCc5TAABUCc7lAAB4Cc9RAAAEAADsCdClCdBRAABIAAAiAACWAAAqAAB0CepLCdwHCdJTAAGUCdbFCdMVAAA6CdUXCdPBAAAeCdRlAAEICdTRAAAEAADsCdahCdXlAAEICdZRAAAEAADsAAAqCdlBCdehAAEWCdkXCdhVAAA6CdjpAAFOAAFSAAAqCdrXCdoVAAA6CdqpAAFOAAFSCdvRCdupAAFOAAFSAAESCeSFCeFBCd0RAAAECd8lCd3hAAB4Cd5VAABmCd7XAAAeAAAqCeETCd_VAAACCeBXAAAeCeDhAABUAAAqAADsCeHVAABmCeRXCeKRAAAECeQhCeNlAABcCePpAAFOAAFSAACUAAB0CeeXCebRCealCeXhAABcCeZBAAA0AACUAACWCedVAABmAAAiCeoBCenhCeiTAABUCemRCellAABIAACWAACaAAAqAACGCfFlCewFCetRAAAECevVAAIQAAAwCfEHCe_RCe6hCe1BAABICe3TAACuCe5XAABcAAFmCe-XCe9BAAA0AAHEAAAqCfDTCfCVAAAWAAAwAAAOAACcAAFgCgcLCf9JCfmTCfLFAAFiCfdXCfORAAAOCfYHCfRBAAC6CfTVAAAWCfVhAADqCfXlAACyAAB4CfahAADqCfcBAAC6AACUCfjHCfglAACyCfipAAIEAAFSCfllAACyAACWCf6RCfpFAAAECfzXCfslAACyCfyHCfvVAAA6CfxpAAGcAAFSAACWCf1lAACyCf5HCf4pAAGcAAFSAACWCf8lAACyAADsCgblCgSRCgBFAAAECgNXCgEhAABcCgMHCgHTAACuCgJBAAA0CgLVAAA6AAHGAACKCgRBCgQhAABIAAAqAAFyCgaTCgVFAAHUCgZHCgYVAAAWAAA-AACKAAAKAAH6AAAyAADUCnAHCk5jCjINCiBnChMLCglVAABmCg7RCgoJAAIcCgyXCgrhAACYCgtBAAIgCgvlAACQCgxpAAFOAAHuCg6BCg1hAAEWCg3lAACQCg5pAAFOAAFUAAAQChLFChChCg_BAAEWChBXAAEoAAAQChElAAEIChKXChHBAAAeChJpAAFOAAHuAAGsAADcCh4RChhJChQVAAA-ChWhChTBAAFcChVXAACYAAAQChYlAACQCheBChbXAAD4ChdFAACKAADOChgFAACKAAB4ChvXChkhAACYChuFChnVAAAiChpBAAAeChrTAAFMChtlAACQAAGeAADWChxlAACQCh3hCh2BCh1FAAC0AADWAAAQAABgCh-JCh7VAABqCh9FAACKAADcCiATAAFMAAAOCi1hCiORCiLBCiGJAAFcCiIFAAC0CiKlAACQAAIaCiNXAACYAAAQCioFCiRJAACKCifLCiYBCiVTAAFqCiXlAAB4AACuCieXCibTAAGSCidlAABcAACuAAAQCinVCimlCijBAAB4CilTAAB-AAAOAACyAAAwCi0TCizVCisBAAE0CiyXCivJAACqCixLAAACAADWAAAQAADcAAE6CjHXCjGBCi5FAAAeCi7JAAD4Ci_RCi-lAACQAAIaCjFLCjETCjDVAAACAADcAAE6AADWAADeAABkCk4LCkNJCjgnCjNRAAIcCjPTAAFMCjfFCjWhCjTBAAEiCjVXAADqAAAQCjcXCjZBAAAeCjblAACyAAF4CjelAACyAABeAAE6CkAhCjrTCjklAAC8CjqFCjnBAAFkCjpXAACoAAAQAAIaCj1RCjulAACQCj0FCjxBAAC0CjzXAACYAAAQAAIaCj_FCj6BCj5lAAB4AACuCj-XCj9lAABcAACuAAAQAAE6CkMXCkLBCkEFAAAeCkKlCkHRAACQCkJTAAC8AAE6AAIaAADeAABkCk3FCkihCkZRCkSlAACQCkYnCkVBAAC0CkXXAACYAAAQAAHCCkhVCkgTCkdlAAB-CkfnAABqAAHCAAAKAAA-CkuXCklBAAAeCktlCkoRAACQCksTCkrVAAB-AAA-AAAKAAGqCk2nCk1lCkyRAACQCk0TAAFMAAAKAAGoAABkAAF0AAAyCm_nCmENClhFClKLCk_JAACKClFhClCBAAEWClEXAAEoAAAQClJXClIBAAAeAABGAAAqClMJAACKClchClVRClUlClRBAAB4ClTXAABcAAAQAAFgClblClYBAAB4ClaXAABcAAAQAAFgClgXClfBAAAeAABGAAAqCmDlCl2JClpRClmVAAA-ClopAAG2AAFSClxBClsLAACyCluXAAD4ClwhAAFGAAAqCl1XCl0hAABcAABGAAAQCmCLCl9BCl6hAAEWCl8XAAEGAAAqCmBXCmAhAABcAABGAAAQAADWAADICmgJCmfLCmQhCmNFCmKBAAEiCmMXAADqAAAQCmPlAACyAADICmeBCmdXCmUFAAAeCmaRCmXTAAAOCmZlAACyAADICmclAACyAADIAAAqAABGAAAyCm-FCm9lCmuRCmphCmmBAAB4CmoXAABcAAAQCmtBCmsXAAAeAAAqAABGCm8LCm3hCmyBAAB4Cm2TCm1XAABcAAAQAAAKCm7BCm6XAAAeAAAqAABGAAAyAAH6AAF0AADUAABuCrJDCqmjCo3XCo2TCo1VCn-RCnhNCnKJAAAICnSlCnNHAAByCnPFAADICnRLAAACAACcCnULAAACCnYFCnXnAAEyAACyCngHCnbBAAG6CnfhCnenAACCAACyAAB4AACcCntlCnkHAAByCnmnAACuCnsLCnpFAADICnrJAAAOAACKAAAyCn9LCnwJAAAOCn0FCnznAAEyAAHCCn8nCn3hAACCCn7BCn6HAAG6AACKAAB4AAHCAAAyCocLCoBNAAACCobJCoKFCoFBAAAeCoHlAADICoJnAAD-AAHqCoQBCoNlAAEQCoPnAAD0AAHqCoWhCoTlAABcCoVnAADqAAHqCoalCoZnAACyAAHoAAB4AAGwCo0NCozJCoklCohFAADICojHAAEMAACeCosFConBAAAeCopHAACKCorhAADuAAGuCoyHCovBAAD4CoxhAAD8AAB4AACeAADgAAAyAABEAAAcCqlVCp0RCpzTCpYNCo9JAAAICpJnCpALAAACCpClAACuCpEFAAEyCpIBCpHhAABGAABgAAFmCpXhCpQHCpNlAAByCpPLAAACAACyCpSLAAACCpWFCpVBAABGAACGAACcAABkCpmnCpbFAAEyCpdlAACuCphJCpgLAAAOAAAyCplBCpkhAABGAAGoAAFyCpyLCpxhCpulCprHAAByCptBAABGAACGCpwJAAAOAAHCAABkAAAyAAAcCqkTCqPNCqGnCp5LAAACCqFJCp8lAACwCqEhCp_BAABGCqDFCqCHAACKAACGAADKAADQAADgCqOhCqJBAABGCqNFCqMlAADIAAHqAADKAABkCqjJCqiLCqZFCqUnAAD-CqYhCqXlAADIAAHqAABkCqdhCqcBAABGAADKCqhlCqgnAACyAABkAADQAAAyAAGwAAAcAABECrInCrHTCrGVCq3RCqwJCqtNAAAICqvLAAAOAAAyCqylAACuCq2LCq1NAAACAAH6AAFgCq_LCq6NAAACCq-JCq9lAACyAACQAAGwCrFJCrElCrDNAACwAAAyAACQAADgAABEAAAcAADUCsfHCseTCsdVCryRCrXJCrQNAAAICrUnCrTLAAAOAAAyCrWLAAAOAAAyCrfnCraFAAAiCreNCrdLAAACAADWAAF0CrhFAAAiCrxNCrwjCrrhCrqlCrnBAABwCrpLAAACAADWAAIaCrvXCruBAAG6AADeAABkAADUAAF0CsCnCr9JCr4LCr3FAAAAAAAECr8FCr7NAACKAAAyAAAECsBNCsALAAACAADgAAGwCscjCsbFCsWNCsPXCsIBAAAeCsOhCsLJAACKCsNLAAACAADgAADeCsVhCsSJAACKCsULAAACAADgAABkCsaLCsZJAAAAAAGwAAAyAAAEAADUAABEAAAcAABuDBmVC25nCzkJCuBNCsmlAACwCtUFCspRAAA-Cs5PCs4TCstDAAGkCsvLAAACCsxjAABqCs3ZCs0fAACMCs2HAACKAADkAABKAAAmCtTjCs8LAABmCtSZCtJhCtAfAAHICtCBAAHKCtEXAAAqCtIDCtHHAACKAACGAAA0CtRXCtMfAAHICtOBAAHOCtQHAACKAADYAABcAAASAACQCtWRAAA-CtiPCtZjAABqCthZCtcfAAEsCtgHCtfDAAA6AADIAAC-AABKCuATCt_jCtqfCtnLAAACCtpZAAHIAAASCt-HCttLAAACCt3BCt2DCtxhAABGCt1XCt0ZAAAQAAASAABcAAAECt9XCt8hCt7ZAAAqAAASAAB4AAAeAAC-AACQAAAmCvRPCuEjAABqCueDCuHHAAA6CuVFCuKlAAIQCuUZCuNfAAEsCuTLCuQRAAAECuSTAAFiAAAmAAAyAABKCudfCuYZAAEsCuclCubLAACyAAAuAABKAAC-CvGFCu5lCuiLAACyCu4fCulZAAEsCuvhCuuHCupRAAAiCurXAACOCutBAAB4AAAQAAEYCu3BCu2HCuzRAAAiCu1XAACGAAAqAAEYAABGAAAyCvFZCu8fAAEsCvELCvDHCvARAAAiCvCTAAAAAAAmAADkAAAyAABKCvQZCvJfAAEsCvPHCvOlCvNLAACyAAAyAADIAAC-AAAaCyFTCwYRCvVLAAAOCv1FCvYlAACuCvaHAAAiCv0fCvnZCviXCvfBAAESCvhhAAICAAFCCvmhCvlBAAEOAAD6AABcCvvhCvujCvrBAAEOCvtDAAEyAAEYAABKCvzBCvyXAAESAABcAAFCAAAyCwXHCv4lAACuCwKjCwJfCwEhCv9XAAICCwDBCwADAABGCwCZAACUAAAaAAAeCwIBCwHXAACGAABcAAB4AAAyCwWDCwVZCwQXCwPfAACSAAAyCwUBCwTfAACSAAAyAAAeAABKAADIAAAuCxYFCw5lCwcLAACyCw4ZCw3fCwgjAAHICwuXCwjhAAICCwpBCwmDAAAQCwoHAACGAAHgCwtDCwsHAACSAAIiAABGCw2hCwxBAAB4Cw1DCw0HAACSAAD6AAA0AACYAAAyAAASCxXjCxSLCxHhCw-HAAAACxGZCxBBAAEiCxDXAAAqCxFDAAD-AAA0AAASCxRZCxKHAAAACxQXCxNBAAHMCxPDAAD-AABIAABcAAASCxWZCxVfAAHIAAAyAAASAACQCyEZCyDDCxufCxjXCxehAAICCxgBAAAQCxijAAHIAAC0CxljAAHICxthCxslCxpLAACyCxrHAACSAAAuAACQAACYCyCHCxzlCxyLAACyAAAyCx7BCx2XAAAQCx6hCx5jAABGAACQAABcCyBhCyAXCx_jAAAqAACQAAAeAAB4AAC-AAAEAAASCy5FCy4ZCyZLCyKlAACyCyYjCyNDAAD-CyVXCySHCyRRAAAiAAAmCyUfAAHIAAAgCyXRAADGAAAmAADSCy3fCycjAAHICy2lCynhCygXAAICCykHCyjRAAAiAAAmCymBAAB4AAD6CyvHCyuXCyrBAACGCytDAACSAABGAAAoCy1BCy0DCyzXAAAQAAAoAAGUAAFqAADSAAAUAAAcCzjDCzSfCzRZCy-jAAHICzGXCzFlCzCBAAAQCzEhAAICAAFKAADSCzQhCzPRCzOlCzLLAACyCzNHAACSAAAuAADSAAAmAAAoAAAcCziHCzhZCzcXCzbLCzYlAACyCzaRAADGAAAmAAAUCzgRCzfLAADGAAAUAAAmAAAcAAC-AAAkC20fC0jPCzojAABqCzqZAAEsC0IDC0HlCz2TCzvHAAAWCzxFAAHUCz1LCz0NAAACAACKAABOCz4FAAIQC0GLCz7NAABmC0BhC0ARCz_HAAA6AACKAAAmC0FBC0EHAAA6AACKAAB2AABOAABKC0ilC0hFC0gLC0NNAABmC0XhC0SRC0RHAAAiAAEKC0UXAAICC0WBAAB4AAAQC0fHC0aRAAAiC0eBC0dXAACGAAAqAABGAAEKAABOAAAaAABKC2zLC0mNAABmC2GRC1RHC0qFAAAiC08DC0tjAAH8C0vZAACSC07lC02hC0zXAAGsC01BAAGQAAAeC06BC05XAACGAAAqAAB2AABKC1GXC0_hAAICC1BBAACGC1FjC1EZAAHIAAAaAABGC1QBC1LlC1KTAACuAAAkC1PjC1OZAAHIAAAaAADIAAAeC19DC1khC1VXAAICC1jFC1aTC1ZBAAEOAAD4C1ejC1dBAABGAAD4C1ilC1hBAAB4AAD4AADSAACKC1ylC1xFC1ojAADIC1qTAACuC1wXC1vZC1uBAAAQAAFsAAAcAAAoAACKC18BC17XC12ZAAAQC16TC15FAAESAACKAAAcAABcAAFGC2FTC2AlAACuC2EjC2DZAAHIAAEKAAEMAAHeC2yZC2dDC2KjAAHIC2SXC2NBAAAQC2PhAAICC2RHAACSAAFcC2chC2blC2WHAACSC2aBC2ZFAAB4AACKAAD4AACQAACYC2fjAAHIC2xFC2wlC2phC2oHC2lXAACOC2nBAAB4AAA0AAAGC2vXC2uHC2tBAACGAABGAAAGAACYAACQAAAEAAASAABOC24NC23LAABmAABOAACIDBllC9AFC6hPC4ADC2_HAAA6C3lJC3CNAAISC3ShC3FjAADIC3RZC3IfAAEsC3QLC3LBAAB4C3NRAAAEC3PTAAFiAAAmAAAyAADUC3kXC3dLC3WjAADIC3cZC3ZTAAFiC3bRAAAEAAAmAADUC3jfC3gZAAEsC3ijAADIAADUAAAyAABkC3rfC3oZAAEsC3qjAADIAADUC3_LC3ujAADIC3-ZC33XC32NC3zRAAAEC31TAAACAAAmAACIC39hC38NC37BAAB4AACGAACIAABkAADUAABOC4ufC4DZAAEsC4bhC4ajC4LHC4ITAAB-C4KRAAAiAAAmC4NRAACQC4ZTC4ULC4RJAAC8C4TNAAACAAEKC4YNC4XJAAC4AABOAAEYAAAmAADUC4tjC4qTC4fHAAB-C4lNC4iJAAC4C4kLAAACAABOC4pLC4oJAAC8AAEKAAEYC4sRAACQAAAmAADUC5wNC5XjC42JC4zRAAA-C41TAAC4AAAmC5WLC5HhC5AHC47BAAB4C49RAAAiC4_TAAACAAAmC5GZC5DBAAB4C5FXAAAqAACGAABuC5VXC5OZC5LRAACQC5NTAAACAAAmC5UHC5RRAAAiC5TTAAACAAAmAABuAABkAABOC5vZC5qXC5hRC5cJAAA-C5gLC5fHAAAiAAH8AABOC5pTC5oHC5lLAAACC5nJAACKAABOAAH8AAAmC5uhC5tBAAB4AAEwAABkAADUC6gLC6LjC6KJC6DhC52BAAB4C58HC55TAAAAC57RAAAiAAAmC6CZC5_RAACQC6BTAAC8AAAmAABuC6JXC6GTAAC8C6IRAACQAAAmAABkAACIC6fZC6eJC6VhC6UHC6RRAAAiC6TTAAAAAAAmAAH8C6dXC6cHC6ZRAAAiC6bTAAAAAAAmAAH8AABkAACIAADUAAAyC8VRC7aTC6lHAAAiC6rNC6oJAAAIC6qLAAACAABOC7VfC7IXC65ZC6whAAGsC6yBAAESC64LC61DAAE6C63JAAAOAAEUAAEWC7DLC68hAAGsC6-BAAESC7CDC7BjAADIAADUAADeC7HDC7GjAADIAADUAAEYC7UhC7LBAAB4C7TLC7QDC7PJAAAOAAD4C7SJAAAOAAD4AAD6AABkC7ZLC7YJAAAOAACIAAAyC7ufC7dHAAAiC7tjC7gDAADIC7mhC7jXAAGsC7lBAAB4AAHcC7sBC7rZC7qXAAFWAABkAAAcAABUAAFMC8UZC8BNC74XC7zHAAAiC73DC72jAADIAAFMAAAgC8AhC77HAAAiC7_DC7-BAAB4AACGAAAgAABkC8TLC8KXC8HDC8GjAADIAAFMC8JHAAAiAAAgC8ShC8NHAAAiC8RDC8QBAAB4AACGAAAgAABkAAAUAAAcC8_jC8-ZC8ZDAADIC8vXC8uTC8jLC8ehAAAqC8gNAAACC8iBAAFWAAHmC8pNC8mhAAAqC8oBAAFWAAHmC8tfC8sHAACWAAHgAAAyAAAmC89TC82LC81hC80BAAB4AAA0AABkC88JC87hC86BAAB4AAA0AABkAABOAAAmAAASAAHkC_2DC-FHC9EPAAA6C9mjC9HRAAB6C9fhC9eZC9LfAACSC9VJC9ONAAEMC9ULC9RBAABGC9TXAAAqAAAeAAAyC9dLC9cNC9ZBAABGC9bTAAACAAAmAACIAABOAAASC9lBC9kXC9jZAAAQAAASAABkAADwC-EZC9_hC9-RC9zJC9sNAAA-C9ufAACSC9yLC9xTAAAOAAFMAAAyC91fAACSC99LC94BAAGQC98NC97TAAACAAFMAACIAABOAAHkC-DXC-CBAAAQAADwAABkAADUC_1fC_ShC-vNC-cJC-ZTC-MRAAAIC-SPC-PBAACmC-RXAAGoAAAeC-YZC-VBAAGqC-XXAAGoAAAeAAASC-bRAAA-AAAmC-uLC-fTAAACC-tRC-mPC-jZAAEsC-ljAACQAADUC-sjC-pXAAGsC-rBAABGAAAeAAFMAAAmAABOC_RLC-8PC-zZAAEsC-7jC-2RAACQC-6TC-5JAAC8AACKAAAmAADUC_IRC-_XAAGsC_HBC_CjAABGC_GTC_FJAAAOAACKAAFMAAAeC_QZC_PjC_MBAABGC_OXAAAqAAAeAAHkAAASAAAuC_0BC_zXC_WZAAAQC_oLC_hTC_aNAAACC_cPAAHSC_gRC_fJAAAOAACKAAASC_nPC_mjC_lRAACQAAAmAADUAAAcC_yJC_xNC_sRAAA-C_wPC_vTAAHSAAAmAAASAAAuAABOAABkAADwAAC-DBkjDAxfDACPC_9hC_8ZAAEsAAAaDABBDAAZAAEsAAAaAADwDAwTDAvRDAaJDAHNAAAIDARhDAKLAAAODAQHDANBAABwDAPXAAGsAAAeAAAuDAZBDAULAAAODAYHDAXXAACGAABkAAAuAADwDAuLDAlhDAeNAAACDAkHDAhBAABwDAjXAAGsAAAeAACKDAtBDAoNAAACDAsHDArXAACGAABkAACKAADwAABOAAAEAAAkDBZJDBUTDBTHDBChDA7RDA4NAAAIDA6LAAAOAAAyDBBPDA-LAAC8DBANAAC4AAAyAAAEDBSBDBJNDBGRAAAIDBIPAAC4AAAEDBRLDBQXDBNPAAC8DBPRAAAOAAAEAABkAAAyAADwAAC-DBYPDBXRAACQAAAmAAAkDBjLDBiNDBdTAAACDBhPDBgRAACQAAAmAAAkAACIAABOAADyAACEDHSPDHRRDEoFDDXlDCqJDBtDAAAEDCHnDBwLAACyDCGNDBzfAAHCDB1HAACKDCFZDB-XDB5jAACQDB7BAADKDB9hAADQAABGDCEBDCBhAAB4DCDjAACQAADMAAB0AABsAADaDCJjAACQDCpZDCcNDCXXDCOBAADKDCUTDCRfAAAKDCTHAACKAAH8DCWhAADQAABGDCbhDCaBAAB4AAEwAABkDCoLDCjXDCgBAADKDCihAADQAABGDCnhDCmBAAB4AAEwAABkAABmAADUDDWNDCtDAAAEDCvjAACQDDPZDDAXDC5fDC0TAACMDC2hAADQDC4BAADKAABGDC_LDC8BAADKDC-hAADQAABGAABODDKnDDJLDDEHAAEIDDIhDDHBAAB4AAB0AADMAABODDOhDDNBAAB4AAEwAABkDDVnDDUHDDTLAAEIAABOAABsAADUAABaDEJJDDaDAAAEDDwHDDvnDDsLDDfTAAAODDpBDDihAAEiDDoXDDlZAADKDDnpAAGiAAFAAABcDDrpAAGiAAFADDuNAACKAADaAACEDEIjDEHnDEGZDD1LAAIcDD3fAAHIDD_BDD-NDD7hAAC0DD9XAADKAABcAAAyDEFNDEEXDEDhAAAqAADEAAB0AAAyAABsAACEAAHaDEnNDEmnDElLDEODAAAEDEUHDERTAABMDETpAAFOAAFADEWfAACgDEkZDEjjDEeBDEbhAAC0DEdXAADKAABcDEiXDEhhAAAqAADEAAB0AADkAABsAABOAACEAABaDHQHDF3JDFQlDE3NDEuDAAAGDE0nDExjAACQDEzpAAG2AAFeDE2jAACQAADyDFPLDE6jAACQDFMDDE9TAAAODE_nAACyDFLZDFGXDFDBAAAQDFFhAADQAADwDFKhDFJBAABIAAAeAABkAADUDFOnAACyAADyAADaDF2nDFdDDFaLDFVTAAAODFXjAAIcDFZpAAGcAAFADFcNAAAGAADaDF1jDFgLAAIcDFshDFrNDFkBAAFcDFqXDFnTAAFMDFpZAAAqAAAaAAAeAADaDF0BDFzNDFyXDFxZAAFaAAAaAABcAADaAAB4AADIAACEDHPNDG4nDG3LDGSDDF9TAAGUDF_jAAD2DGJhDGCBAAEWDGIXDGFZAAEADGHpAAFOAAFSAAAeDGLpAAFODGRBDGQXDGPZAAAQAAFSAAFUAAFQDGqjDGfBDGWfAACgDGYhAAEWDGalAACQDGeXDGdZAAEmAAAaAABcDGhlAACQDGphDGoXDGlfAACgDGnZAAAqAAAaAAAeAAB4DG2lDGzhDGyZDGvfAACgDGxpAAFOAAFeAAAaDG1pAAFOAAFeAADIAABODHOlDG7jAACQDHNDDHMZDG_fAACSDHLLDHGXDHDBAAAQDHFhAADQAADwDHKhDHJBAABIAAAeAABkAABOAADUAADyAACEAABaAAFoAABADM6ZDK_DDJojDHffDHYHAACSDHeFDHblAADIDHdnAAHIAACEAAFoDI_NDIIFDHjlAADIDIHnDIGRDHzLDHoHAAD2DHuBDHrhAABGDHtXAAAQAABcDHyXDHxhAAAqAADEAAB0DH9hDH2BAABGDH8JDH5HAACKDH7XAAAqAAB0AABODIFJDIAHAACKDIEBDIDXAAAQAABcAADEAABOAABAAACEDI-HDIlXDIYnDINLAAD2DIXRDIWJDIRlAAEMDITBAAAQDIVhAAAqAAB4AABOAABADIklDIbJAAEMDIjLDIiRDIfBAAAQDIhhAAAqAADwAABAAABOAACEDI9RDIynDIpLAAD2DIxJDIslAAEMDIwBDIvhAABGAABcAAAeAABODI8hDI7lDI2JAAEMDI6LDI5BAABGAAAeAABOAACEAABkAABAAAC-DJnJDJmLDJHFDJElAADIDJGnAAD-AACEDJlHDJkRDJZlDJSXDJNBAAAQDJPhAAAqDJRnAACyAADwDJUnAACyDJYhDJXBAABGAAAeAABkDJfXDJcBAAAQDJehAAAqAAB4DJjhDJiBAABGAAAeAABcAABAAAC-AAAyAABaDK-lDK9RDK2NDK1nDKQJDJvfAAHCDKDHDJ6hDJzLAACyDJ1BAAFGDJ3FAACKDJ5XAAFIAAAeDJ8TAACuDKCXDJ_FAACKDKBBAAAQAAFKAAAoDKPFDKKhDKHBAAB4DKJXAADOAAB0DKOXDKNBAAAQAAE0AABCAAC-DK0LDKlHDKUfAACSDKchDKXFAAEIDKZBAAEWDKbXAAEAAAAeDKkXDKfFAAEIDKhBAAAQDKjTAACuAAFKAABCDKzFDKuXDKpfAACgDKrBAAAQDKthAADOAAE0DKyhDKxBAAB4AAB0AABCAAFoAABOAABqDK8LDK7JDK6nAACyAABqAABaAADaAABAAAE4DM5FDMojDL1NDL0HDLJfDLGnAAHIDLIlAACWAACEDLzRDLgnDLdLDLOJAACKDLWBDLRlAAEIDLThAAEWDLVXAAEmAABcDLcXDLZlAAEIDLbpAAFOAAFAAAA8DLfJAACKAABODLylDLtXDLkJAACKDLsLDLnBAAFWDLpTAABMDLrhAAAqAABUAABODLxhDLwBAAB4AAA8AABkAACEAABAAAA6DMnJDMmLDMTXDMEnDMDHDL8fAACiDMCRDL_lAACyDMBpAAGiAAFAAABAAAA6DMSlDMRHDMIfAACWDMQRDMLBAAFWDMNTAAAODMPhAAAqAABUAABAAAA6AACEDMlBDMgnDMfHDMYfAACiDMeRDMbhAAEiDMdlAACyAABcAABAAAA6DMkhDMjlAAB4AACEAABkAAA8AADaAABaDM4lDM3nDMyNDMxHDMuJAACKDMwLAAEIAABOAAA6DM2JDM1LAACyAADaAABaAABqAAE4AAFYAABE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1062
