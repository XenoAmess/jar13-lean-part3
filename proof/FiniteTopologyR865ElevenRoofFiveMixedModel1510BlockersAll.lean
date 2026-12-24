module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1088, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [129], [257], [132], [136], [66], [513], [260], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532534, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨462, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨408, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533192, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787144, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279376, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6528, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨1224, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨7376, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨7302, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨27776, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨535680, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6168, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨680, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨29952, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨18504, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10880, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28752, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536656, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27088, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534992, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨125011, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1286, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨190544, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294952, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨164648, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨283392, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨558632, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578344, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨10672, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18896, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558208, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534600, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨182352, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295552, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨20486, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21344, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨169984, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨393880, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨18822, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨870, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨12952, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25768, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163864, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨164224, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨19168, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨295704, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨312600, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312448, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307224, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨315416, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨413696, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨6952, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410776, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7496, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨21656, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10280, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨165192, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨283288, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨279720, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393640, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨283048, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨25288, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6832, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨1590, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨164528, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨410056, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20936, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307584, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨667648, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨192584, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨577560, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨22064, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558360, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25904, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565288, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨566040, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨189256, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793296, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663976, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨12712, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨577920, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨665984, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨674176, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨565680, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565888, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨673816, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨11032, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨674600, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨183136, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨20008, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183856, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨185056, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184392, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19584, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557792, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨578224, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨27928, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674480, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨98691, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311760, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176168, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨189616, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656536, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664216, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨661576, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177736, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨11848, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13664, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨176768, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨655816, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165072, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨13904, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨177376, ⟨[(3,7), (4,7), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [136]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557520, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189136, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AasdAJtNAD4JAAFZAABuABzRAA0PAAZjAAKHAAAOAAMfAACMAAULAAPbAAASAARlAAAGAATXAABoAABWAAWXAABoAAYlAABSAABUAArbAAcXAABEAAeTAAAYAAgLAAASAAqfAAjVAABcAAlHAAAOAAnlAAEQAApnAAEwAAAiAAB6AAzlAAufAAEQAAwLAAAGAAyHAAAOAAESAAB0ABITAA3lAAAaAA5bAAAYABHjABCfAA9HAACKAA_LAAAmABBXAABwAACoABEVAABcABGnAAEmAABqAAB0ABUjABLnAAEmABRfABOlAABSABQVAABcAAAiABTlAABSAAByABobABXLAAASABjfABiHABbXAAA8ABdVAABcABflAAC2ABhnAADIAAAiAAA2ABnHABmXAAA8AAB6AAA2AByfABtHABslAAC2AAB0ABxXABwnAAD6AADEAAA-AAEiAC1jACILAB3bAAASAB5lAAAGACBfACATAB9PAAC8AB_XAABwAAAkAADWACHPACGXACFTAACOAADWAABWAADCACaHACLXAAA8ACZPACOfAACKACQlAABSACYbACTTAAC0ACVVAAAoACXnAAEmAAAiAABWAAAkACqXACdfAABwACnPACgVAAEEACinAAEmACmTAClbAAA-AADSAABgACplAABSAABUAC0bACzTACyPACvfAAEyACxlAABSAABUAAAkAACeAACoADdbAC4LAAASADKXAC7HAAA8ADFPAC-VAAAuADCfADBnAADqAACEADETAAA-AABaADJfADIlAABWAACwAACMADcPADTTADOVAABmADSfADRnAADwAACEAAB6ADbHADWVAAAoADalADZfAAC2AAB6AABYAACeAAAkAD3TADsPADrlADiVAAAeADqnADlLAAAGADnHAAAWADpfAAByAAESAACEAAB0AD2fAD1nAD0lADxLAAAGADzHAAC2AADiAAB0AADEAACMAADWAGmHAEnLAD8bAAASAD-lAAAGAEUTAEBXAAA8AETfAEEPAAA2AEMZAEHRAAB4AEJnAADIAELVAAA0AAAwAEOnAADIAESjAERRAABaAAAkAAB0AABWAEWXAAA8AEmfAEfRAEePAEbjAACMAEdZAADAAAB0AAA-AEhnAADIAEljAEkZAAECAADWAABYAABWAFdPAFERAErZAADAAE3jAEuVAAAoAEwnAAEkAEylAAC-AE2bAE1TAAC0AAAiAAA6AFDbAE6XAAA8AE8TAAC0AFCfAE_VAAAoAFBlAAC2AACQAAB6AAA6AFcTAFHbAAC0AFTlAFKnAAAWAFMVAAAeAFSjAFPfAAByAFRZAACcAAA6AACEAFbjAFWXAAA8AFafAFZZAAECAAA6AABWAACQAAAmAF3fAFgXAAA8AFsZAFjjAAECAFnRAFmlAAC2AACQAFrbAFqlAAC2AACQAABkAF2bAF1TAF0RAFxjAADcAFzlAAC2AACQAAAkAAC4AAA6AGZbAGOTAF7VAABmAGHjAGAZAF_nAADEAABqAGCXAAA8AGGRAGFnAADUAABqAAAkAGNRAGKZAADWAGMXAAA8AAB6AACMAGYjAGVZAGSnAADEAGUlAAB0AAByAGXXAAA8AAC4AAC8AGbXAAA8AGlRAGkZAGjnAGilAGhTAABeAAA-AABWAADqAAA6AABkAH4LAGpbAAASAHHTAGslAAAGAG8ZAGvRAAB4AG7PAG4fAGznAAEGAG1VAAA0AG3jAAEAAACEAG6XAACOAABWAAAOAHGfAHFXAHAPAACOAHEjAHDRAAD4AAAOAAB0AAAyAACYAHnRAHcPAHVZAHMVAABKAHOlAAAGAHSfAHRnAADkAAAiAHUXAAAkAABWAHXlAAAGAHbfAHajAACMAAB0AACYAHelAAAGAHmZAHlfAHkjAHjXAAB6AAA-AAB8AAByAACCAH3PAHqlAAAGAH2fAHvnAHuXAAD6AAD0AH1jAH0XAHzVAAEEAAAiAAD0AABYAACSAAAOAJGbAIlTAIORAH9ZAADWAINXAIAPAAA-AIGjAIDlAABYAIFfAAEsAABUAIMfAIJnAADqAILVAABmAAEWAACKAAAyAIkPAIRVAABmAIbfAIUXAAA-AIaZAIXjAAEiAIZlAAByAACQAAAyAIjjAIgZAIflAAB0AABUAIiXAAA-AAAyAACKAAAOAJFRAJEPAItVAIqXAAAuAIsZAAA4AAAyAI7fAI0XAIxnAADqAIzlAABWAAAiAI6ZAI3jAACMAI5lAADCAACQAAAyAJDjAJCnAI_ZAADEAJBXAADmAAAyAABgAACKAAA2AAAmAJsZAJbRAJQjAJLlAACcAJPfAJOXAAB6AACoAABUAJafAJVPAJUnAADkAADsAJZTAJYlAABeAACQAAA2AACKAJjjAJiXAJffAAB6AJhnAADaAADSAACoAJrTAJqPAJpfAJolAAByAACQAACKAAAOAAAmAAA6ARNVANGnALDPAKebAJzXAAAuAKJZAJ2RAAA4AJ4TAABmAJ6jAADEAKCJAJ9LAAA6AJ_fAABqAKBHAACmAABaAKILAKFHAACIAKHfAABqAACKAAAmAKLTAABmAKNfAABqAKdjAKWJAKRLAADsAKTHAAEWAKVRAACEAACeAKYRAACEAKcHAKbLAACIAAAmAAAyAAB6AKwZAKhRAABKAKrlAKkTAAAeAKmfAABqAKojAACcAKqXAAEEAAEsAKtXAAEEAKvfAABqAABWAKyfAABqAK8jAK1RAACEAK7TAK4lAAAeAK6XAAEEAABWAADWALClAK_TAAAeALBXAAEEAAB6AAB0AL7RALOTALHZAABKALJlAAAeALLbAABmALNjAACEAAB0ALQZAABKALSjAACEALqfALhbALWXAADqALcJALZHAADOALbLAADQAAA2ALgHALfLAADSAAC4AAAyALnJALkHAADOALmXAAD6AAA-ALpXAAD6AAA-AL6bALzJALuLAADQALyHALxXAAEKAAB6AAA2AL5HAL4LAL3XAACoAAB6AAC8AACKAAEiAMZTAL-lAAAeAMAbAABmAMUZAMRfAMKHAMFJAADKAMHLAABgAMJjAADaAACQAMQJAMNLAADMAMPjAADaAACwAAAOAMTjAADaAACMAMYfAMXXAAD6AAAkAADCAMxZAMcjAADaAMwfAMnJAMgHAADKAMmLAMjbAAA6AMlXAAD6AAA-AAA2AMvHAMuLAMrXAAD6AMtbAADSAAA-AAAmAAAOAACMANFbANEXAM1fAADqAM9HAM8jAM5JAADyAM7LAACoAAAmAACMANDJANCLANBjAADsAACMAAA2AAAOAAAkAADWAPobAN_RANKZAAA4ANePANNXAAAuANXHANQLAACIANWlANTjAACGANVfAACWAAB6AAAIANdjANalAACGANcfAACMAADIAAEaANgTAABmAN2HANpJANkLAADQANofANnlAACUAAAIAAEGANxLANulANtjAACGAAEmANwXAACoAADeAN1lAN0jAACGAAEmAAAIAN-lAN5jAACGAN9JAN8LAADQAAA2AAEmAAAWAO3PAOCTAABmAOqlAOVLAOGHAACIAOOJAOJZAAA6AOLXAAAuAONjAACQAAEaAOQXAAAuAOUjAOTZAAB0AAAyAAEmAOXXAAAuAOhZAOajAAB0AOgJAOdHAACmAOffAACWAABaAAAmAOpHAOoJAOljAACgAOnfAACWAAB6AAAmAACeAO2LAO1JAOuHAACIAOwXAAAuAO0jAOzfAAEUAADIAABYAAAcAAAIAO5TAABmAPblAPUJAPDZAO-LAAA6APCfAPBHAACYAAA2AAEGAPPHAPKfAPHLAABUAPJXAABWAAAkAPOLAPNjAACQAACMAAEGAPTLAPSjAACQAAEkAAA2APaHAPZfAPYLAABUAAAmAAEwAAAOAPnHAPmJAPlLAPgZAAA6APkfAPjjAACKAABYAAByAAAIAAAcAAAWARMLAQRTAPslAAAeAQCZAP3XAPwJAADMAPyRAABKAP0PAAEEAP2HAAD8AAAOAP5JAADMAQBfAP8RAABKAQAPAP_HAAA2AABsAABGAABWAQQjAQPJAQKfAQHHAACKAQJXAAD-AABsAQOXAQNHAAD8AADIAABWAABCAAB0AQvPAQeRAQVZAABKAQdjAQYlAACGAQafAACMAQcXAAEEAABWAADEAQujAQllAQiHAACuAQkZAACcAADWAQtJAQoXAAEEAQsfAQrHAACKAABsAABWAAAcAADUAQ7RAQyZAABKAQ6HAQ5fAQ4jAQ3JAACKAABCAADEAADwAAAUARLjARCJARBfARAHAACKAAAUAADwARKHARJfARIZARHlAABUAAAcAABCAADwAAAOAADUAAAEAXJnATYZARRjAADaASrRASAJARrHARWfAADKARiTARZLAAAmARbPAAAOARdbAADWARflAABeARhXAAAyAABWARqLARlPAAAOARnbAAA6ARpXAAAyAAA-AAA0AR1LAR0PARvbAAA6ARxTAAAmARzXAAAkAAEeAAAoAR_TAR-PAR5fAADkAR7XAAAkAR9bAADWAACoAAAoAAA0ASWPASDfAADkASLTASKHASHLAAA2ASJlAABeAACQAACKASVLASUHASPXAAAkASRbAADiASTlAACyAABWAACKAAA0ASgTASffASeHASbLAABiASdlAABeAACQAAAoAAEoASqfASpHASoLASlXAAD6ASnbAADSAAA-AAA0AAAoAAEoATXJATCfASvHAADKAS5LASybAAA6AS4PAS1TAAEIAS3XAAD6AAEeAAAoATBTATAPAS9XAAD6AS_bAADwAACoAAAoAAA0ATWHATPTATOPATHLAAA2ATJXAAAyATLbAACCATNlAACsAABWAACMATVLATSbAAA6ATUXAAAyAAEsAAA0AACqAABcAV4RAUhbAT6XATdfAADqATtPATgjAADmATmJATjLAABkATlTAAA-AAA0AToTAAA-ATsLATrHAACoAACKAAA0AT1TATwjAADUAT0JATzHAAD0AAAoAAEoAT5LAT4HAACoAAAoAAA0AUQJAUFLAT-jAADsAUEfAUBHAADSAUDPAADuAAAoAAB6AUPTAUIjAADUAUOfAULPAADwAUNHAADYAAAoAAB6AAA0AUgPAUXTAUUjAADUAUWfAADwAAB6AUfLAUeHAUbfAADSAUdjAADgAAB6AAAyAAA0AAAqAVXJAU6jAUxHAUmPAAAOAUuTAUpfAACKAUrXAADyAUtlAABYAABWAUwXAADyAAA-AU5PAU0XAADoAU4TAU3LAAAmAACoAAEeAAAoAVKfAVDTAVClAU_HAACSAVBPAAByAAAoAAB0AVFXAAD6AVJHAVIPAAAOAAA-AAEeAVSTAVNLAAAmAVRHAVQPAAAOAAEuAAESAVWPAVVHAAAOAAEcAAEiAV3TAVojAVhXAVcPAADoAVgHAVfLAAD2AAA6AAAoAVnHAVmPAVlLAAA2AAA6AAAqAAAyAVwfAVrXAAD6AVvPAVulAAByAAB0AAAqAV2HAV1PAV0LAAA2AAA6AAEoAACKAAEqAXIJAWhbAWQXAV9fAADqAWHjAWALAADsAWCHAADyAWGPAWFTAAA-AAA0AAAoAWPHAWKLAACoAWOTAWNPAAA-AACMAAA0AACqAWgHAWXLAWUjAADsAWWfAADSAAB6AWfPAWeTAWbjAAEYAWdfAADwAAB6AAA0AAAkAACiAW7HAWujAWtLAWmfAACKAWqPAWpTAAA2AADWAWsXAADyAAAkAAEgAW6TAW1fAW0LAWzlAABUAAB0AAEgAW5PAW4LAAA2AAEgAACMAADWAXHLAXGXAXDjAXCPAXBTAAEMAADWAAAoAXFfAAD6AACqAACiAAEgAABcAZfbAYmRAYBPAXgTAXPZAADWAXZHAXSJAAAOAXYjAXVLAAA2AXXlAABYAAAIAAEmAXffAXcXAAA-AXejAACMAAEaAADIAYALAXrZAXqlAXlHAACyAXnJAAA6AXpjAAB0AAEmAAAiAXzHAXuJAAAOAXyjAXxlAACwAAAiAAEmAX7JAX2XAABkAX6jAX5fAACMAADIAAEaAX_jAX-fAACMAADIAAEmAAA0AYVTAYEZAADWAYUHAYNJAYMfAYJLAAAmAYLlAACSAAAIAABqAYTjAYSXAYRfAAEsAABqAAAqAAEmAAAoAYlLAYklAYfJAYaZAAA6AYeHAYdfAABUAABqAAAoAYjHAYifAABUAABqAAAoAAAiAAA0AZeJAZJHAY2LAYrZAAA6AY1jAYulAACQAY0TAYxPAAA2AYzXAACoAAAkAAAiAACEAZIlAY9ZAY6fAACYAY8jAAB0AACEAZBfAZAjAACKAACEAZHPAZGTAZFjAAB8AACEAAA0AABqAAAIAZdPAZWLAZVjAZOZAAA6AZQlAACQAZUTAZTXAAA-AACiAAAiAACEAZcTAZbfAZalAAByAAAIAADIAAA0AAAoAABcAaPHAZ2JAZ1LAZolAZlZAACkAZnjAACQAADEAZ0TAZrPAAA2AZzXAZuZAAAyAZyjAZxfAACKAABqAAB0AAAwAAAiAAAEAaOLAaNRAaMZAaDPAZ8lAACyAZ-XAAAkAaCfAaBjAACMAAEmAABWAaLfAaKjAaHTAABaAaJXAAB6AAAwAAEmAABqAABCAABcAAAEAarPAaqLAadRAaWZAaVXAAAkAABsAacjAabJAaafAACMAADIAABCAADEAapJAaojAanXAailAACQAamTAalfAAC8AADIAAAiAABsAACEAABcAAAEAAAoArsNAkNVAeSnAb9bAbOHAazPAAAoAa1LAAAEAbDRAa4JAABcAa6jAACEAa8XAABsAbClAa_TAAAiAbBfAADIAAC8AACQAbLZAbGjAADEAbIJAABCAbKfAADIAACMAbNXAABsAAAkAboJAbRLAAAEAbTRAABcAbVZAABCAbfPAbYfAABqAbajAAEmAbeTAbdXAAAwAAB6AABaAbnlAbmXAbjfAABWAbljAAEmAACMAAAkAACyAbqLAAAEAb4lAbtTAAAiAb3PAbwXAAAwAb2ZAbzjAAB0Ab1fAABqAACKAAAyAAA2Ab8ZAb7jAADEAACQAACkAc3RAcAJAABcAcWHAcDPAAAoAcLLAcGTAAA0AcIfAADIAcKlAAAIAAByAcNjAACEAcVZAcUlAcRTAAAiAcTXAACiAAA-AACQAAA6AcqLAcZlAAAIAclZAcifAcdPAABqAcfTAAA0AchjAACEAAB8AckjAACEAACKAcpfAcojAACEAAB0AACYAc2ZActjAACEAc1lAcwTAAAiAc0PAczXAAAkAACoAAA2AACQAAA6AddPAdKTAc7LAAA0Ac9lAAAiAdDJAdAHAAAoAdCfAABqAABUAdJZAdGHAAAoAdIfAABqAABUAAA6AdcZAdNHAAAoAdVJAdQjAAEmAdSXAAAqAdUfAABqAAEsAdXfAABqAdbLAdalAAAIAACSAAAmAADWAd_TAdgLAAA0Ad2ZAdvHAdoJAdljAAEmAdnfAADIAACMAduXAdrjAAEaAdtfAADIAACMAABkAd1JAdyjAAEmAd0lAAAiAACwAAAOAd4lAAAiAd-HAd9JAd8jAAEmAAB0AAA6AACyAeRZAeIHAeDfAADIAeHXAeGjAAEaAACMAAA-AeQJAeLjAAEmAePLAeOlAAAIAABYAAA2AAAOAADWAiEZAflRAeWJAABcAe-bAelHAeaLAAEgAecXAACiAegjAeffAACqAAD6AeiPAAAoAekTAADWAAEMAezjAeoTAADWAeufAerPAACMAetLAAEgAAA2AewLAAEgAeylAAB0AABUAe1LAAEgAe9fAe6PAe5XAAAkAADyAe8TAADWAAA2AACKAfQXAfBHAACiAfLLAfEPAAAkAfGTAAA0AfKjAfJfAAB6AADwAAEYAfPjAfOfAAB6AADSAADsAfkfAfbjAfUHAACqAfaLAfXTAAA0AfZPAACMAAA-AACoAfjLAfiHAffPAAAoAfhTAAA0AAA-AADyAADsAADqAg9bAgIJAfpTAAEqAf5jAfyfAftHAACKAfvPAAEoAfxLAAA6AAA2Af4XAf1PAAAqAf3lAAB0AAByAAD6AgBXAf8HAAAyAf-PAAAqAgALAAA6AAA2AgHPAgEHAAAoAgGLAAA6AAD2AADoAgmjAgXfAgQTAgNPAAEiAgPHAAEcAAAOAgWLAgTHAAESAgVPAAEuAAAOAAAmAgfTAgeXAgbHAAEeAgdPAAA-AAAOAAD6AghlAAB0AglHAgkPAAAoAAByAACSAgwHAgpPAAAoAgvXAgsTAAEeAguLAACoAAAmAADoAg8PAg1TAg0XAAA-AADyAg7fAg6XAg5lAABWAABYAADyAACKAAAOAhlXAhQJAhBPAAAqAhLTAhELAAA0AhGHAAAyAhKfAhJjAAB6AADgAADSAhPjAhOfAAB6AADwAADUAhcLAhTTAAA0AhbjAhWfAAB6AhaPAhZHAAAoAADYAADwAADUAhkjAhffAAB6AhjHAhiPAAAoAADuAADSAADsAiDfAh0PAhtTAhqLAAA0AhsHAAAoAACoAhzjAhwJAAEoAhyHAAAoAAD0AADUAiCjAh9JAh8TAh5LAAA0Ah7HAACKAACoAAA-AiBLAiATAAA0AAA-AABkAADmAADqAkMjAizRAiIJAABcAiefAiLHAACqAiTTAiOLAAA0AiSbAiRXAAEsAAAyAAA6AiVPAACMAidLAicXAibbAialAABWAACsAACCAAAyAAA2AiyHAipLAiiTAAA0AikPAAAoAioXAinbAACoAADwAAD6AixbAisPAAAoAiwTAivXAAEeAAD6AAEIAAA6AADKAjfJAjKPAjBTAi4fAAEoAi6HAAAoAi8LAAA0AjAXAi_bAAA-AADSAAD6AjDfAAEoAjFHAAAoAjJLAjIlAACQAABeAABiAjefAjXTAjOLAAA0AjQHAACKAjWXAjVbAjUlAABWAACyAADiAAAkAjZHAACKAjdLAjclAACQAABeAAA2AADkAj1HAjsLAjjTAAA0AjlPAAAoAjrfAjqXAjpbAACoAADWAAAkAADkAjuPAAAoAj0bAjzTAjyXAAEeAAAkAAAmAAA6AkLfAkATAj5LAAA0Aj_PAj-bAj9XAAA-AAAyAAA6AAAOAkKLAkJPAkIbAkHlAkGXAABWAAAyAABeAADWAAAOAAAmAADKAADaAoVnAl0bAkRLAAAEAlNTAkwPAklRAkWjAADUAkgJAkZHAAAOAkbfAADwAkdZAABCAkflAAAcAABUAkifAADwAkkHAAAUAACKAkvZAkoHAAAUAkqfAADwAksjAADEAkuJAABCAACKAABKAlCRAkzjAADUAk9lAk2JAAAcAk8XAk5fAABWAk7HAABsAACKAAEEAlBHAlAZAADWAACcAACuAlMZAlFjAADEAlLlAlKfAlJXAABWAAEEAACMAACGAABKAlzlAleZAlRjAAB0AlTJAABCAlZfAlWXAABWAlYHAADIAAD8AldHAlcXAABsAAD-AACKAlqXAlpJAlifAABWAloRAllPAABGAlnHAABsAAA2AABKAADMAlyJAlxRAlwPAlvHAAAOAAD8AAEEAABKAADMAAAeAneRAmnPAmmTAmFlAl6HAAAWAl8JAAAcAl-LAAAIAmEZAmBfAAByAmDjAABYAACKAAA6AmNJAmIHAAAOAmKfAAEwAmMLAAAmAABUAmfZAmUHAmRLAAA2AmTjAAEkAACQAmafAmXLAAEGAmZjAACMAACQAmeLAmdXAAAkAABWAABUAmlLAmifAAEGAmkHAAA2AACYAAA6AABmAndTAm2lAmrLAAAIAmtJAAAcAm1HAm0XAmxjAABYAmzfAADIAAEUAAAuAACIAnMLAnLXAnCZAm7HAACeAm9JAAAmAnBjAnAfAAB6AACWAACgAnKjAnFJAAAmAnJHAnIfAABaAACWAACmAAB0AAAuAncHAnVJAnUXAnRjAAEmAnTZAAAyAAB0AAAuAnbZAnaXAnZjAAEaAACQAAAuAAA6AACIAABmAoUZAoBPAoATAnrHAnklAAAWAnqjAnnJAAEmAnpLAAA2AADQAACGAn5JAnyLAnvlAAAIAnxjAAEmAACGAn2lAn1XAADeAACoAn4jAAEmAACGAn_LAn8fAAEGAn-lAAAIAACUAADQAABmAoTXAoKHAoFjAAEaAoJlAoIfAADIAACMAACGAoSLAoNlAAAIAoRjAoQfAAB6AACWAACGAACIAAAuAAA4AqZPApiRApFTAouZAobbAADWAodXAAAkAotfAomHAohJAAAOAojLAAA2AoljAACMAADsAoojAACMAosJAorLAAAmAACoAADyAADqApEjAoxfAACMAo7JAo0HAAAOAo2LAAAmAo6XAo5bAAA-AADSAAD6ApDHAo-LAAA2ApCbApBXAAA-AAD6AAA6AADKAADaAphlApgbApNZApKfAADCApMXAAAkAAD6ApRfApQjAACMAADaApZHApUJAAAOApYLApXjAACwAADaAADMApfJApeLApdjAACQAADaAABgAADKAABmAAAeAqQTAqPZAqOjAp3fApobAAEiApwJAprHAACKAptLAAC8ApvXAAB6AACoAp2LApzHAAA2Ap1XAAB6AAEKAADQAqBbAp8JAp7XAAA-AAD6AqAHAp_XAAA-AAD6AADOAqNXAqIJAqFHAAAyAqHLAAC4AADSAqMHAqLLAAA2AADQAADOAADqAACEAABKAqYZAqXlAqWbAqVjAAB0AACEAABmAAAeAABKAq_bAquZAqtfAqkjAqflAAB0AqjTAqiXAAB6AAEEAAAeAqsRAqnTAADWAqrlAqqXAABWAAEEAAAeAACEAABqAq-RAq1lAq0XAqzfAABWAABqAAEEAq9TAq8fAq7jAq6XAAEsAAEEAACcAABqAAAeAABKArrXArWZArVTArUfArFjAAB6ArNJArMRArJHAAAyArLLAAAmAACIAACEArTLArSHArRRAACeAACEAAEWAADsAABqAABmArqRArpTArojArhJArcLAAAmArgHArffAACKAABqAACIArnLArmfArlHAABaAACmAABqAAA6AADEAABmAAA4AAAuAxiJAu1HAtkLAsXbAryZAAA6AsERAr9jAr2TAAAmAr4PAAAOAr6fAACKAr8lAACQAAByAr_XAACoAsDfAsCnAADSAADaAAB6AsQjAsHfAACKAsNPAsKTAAA2AsMlAACQAABeAsPnAADsAADkAsWlAsTfAABUAsVXAACoAAB6AACcAs5TAsaRAAAmAscPAAA2As0VAsnfAsgjAACKAsinAABgAsmZAslXAAAyAADmAADEAsvXAsqZAAAyAsujAstlAACQAADCAACMAsznAsylAAAiAABWAADqAs4XAs3ZAAAyAAA4AAAuAtRRAs8PAAAOAtQVAtHfAtAjAACKAtEZAtDXAAAyAAA-AtGlAABUAAB0AtPXAtKZAAAyAtOjAtNlAACQAAByAAEiAAA-AABmAtjZAtUXAAAyAtiPAtdjAtYfAACKAtcnAtbVAAEWAABmAADqAthlAtgfAABUAAEsAABYAAA-AADWAu0bAuXTAt4RAtpPAAAOAt3lAtsfAACSAt0nAtvjAABYAtxXAAD0AtzVAAAiAAEEAt2XAAD0AAD6AAAGAuEPAuDlAt8ZAACCAt-fAAByAuAjAAB8AuCXAAA-AAB6AAAGAuMZAuLlAuIfAACYAuKjAAB0AACMAAAGAuWVAuVlAuSfAuRXAABWAAAkAuUnAAAiAADkAAAGAABKAuzlAukZAubfAACYAudXAAAyAujPAugjAAB0AuiRAAAOAAD4AACOAuyRAunPAAAOAurfAuqXAABWAACOAuxnAuwVAuvjAACEAAEAAAA0AAEGAAB4AAAGAAASAw1LAwAPAvnfAvGbAvFXAu8RAABkAu-ZAAA6AvAnAADqAvClAABWAvETAAA-AABeAAA8AvSTAvJjAAC8AvNZAvMXAAC4AAA8AvRnAvQlAAByAAB0AADEAvmVAvbjAvWRAACMAvaZAvZXAAB6AAA8AADWAvjZAviXAvfRAAAkAvhnAABqAADUAAA8AvlnAABqAADEAABmAv_XAv0ZAvrbAAA6AvtTAAC4AvvRAAAkAvzjAvylAACQAAC2AADcAv-jAv7RAv4bAABkAv6lAACQAAC2Av9lAACQAAC2AAECAAA8AwaRAwDTAAAmAwZbAwOlAwHjAACQAwNXAwKfAABWAwMZAAA6AAECAAA8AwYnAwXVAwSjAACEAwWfAwVZAAA6AACcAAByAAAeAAAWAAC0Aw0ZAwpjAwebAAA6AwoXAwnTAwifAAB6AwmVAwllAACQAAC2AAAoAAC0AAA8AwzVAwynAwxlAwubAAA6AwwTAAAiAAC0AAC-AAEkAAAoAADAAxhbAxglAxLTAxKXAw7fAABWAxDRAxCnAw_jAABYAxBZAADWAAECAADIAxFPAAA-AxJjAxIZAAB0AADAAACMAAA8AxfXAxOfAABWAxePAxXZAxWnAxTjAAB0AxVRAAAkAABaAADIAxdRAxcnAxbVAAAwAAA0AADIAAB4AAA2AAA8AAAGAAASA1WZAzpRAyojAyBbAxoTAADWAx0PAxrfAACMAxtnAADEAxvlAAB0AxzLAxyHAADiAAC2AAAGAx2lAAB0AyAVAx5nAACEAx_LAx-HAx9fAAESAAByAAAWAAAGAAAeAynLAyWXAyFPAAAkAyPTAyIHAACeAyOVAyLlAABYAyNfAAB6AAC2AAAoAyVVAySfAAB6AyUnAACEAADwAABmAymHAydPAyafAACMAyclAACwAABWAylVAyifAyhTAABaAAA-AyknAACEAADqAAAuAAA8AAASAzWLAzFHAy2XAytbAACoAyvTAACeAyxPAAAkAy1fAy0lAABUAABSAAEyAzEfAy7PAy6lAABUAABSAzDVAzCnAy_TAABgAzBbAADSAAA-AAEmAAEEAABwAzVXAzIPAAAkAzUfAzTlAzMbAABWAzSTAzRVAzQnAAAiAAEmAAAoAAC0AABSAACKAAA8AzobAznlAzgfAzbPAADCAzdXAABWAzfTAADWAACOAziTAADWAzmPAzlXAAAkAABwAAC8AAAGAAASA0pPA0WTA0LjAz4bAzvfAAEiAz1HAzyXAAA-Az0nAADEAAD6Az3lAAB0AAC2A0KLAz_fAz8HAAA2Az-XAAB6AAA8A0BHAAA2A0JXA0IVA0HlA0GnAAAiAADIAAC2AABcAAA8AAASA0VnA0QfA0PlAAByAABSA0UlA0TVAAAiAABcAABSAAEmA0olA0nbA0ajAAB0A0gfA0fVA0enAABqAAEmAABcA0mHA0lLA0kXAACoAABwAAAmAACKAAAYAAAaA1FjA00bA0tlAAB0A0zfA0yLA0xHAAESAAAOAAAGAAEQA1EXA1DTA1CLA05fAAB6A1BVA1AHA0_lA0-nAAAiAAEwAAEQAAAOAABcAAASAAAYAABEA1VHA1UfA1NLA1MXA1LlAABUAABSAABoA1TbA1SlA1RXAABWAABoAAAGAAASAACMAAAOAABu"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1510
