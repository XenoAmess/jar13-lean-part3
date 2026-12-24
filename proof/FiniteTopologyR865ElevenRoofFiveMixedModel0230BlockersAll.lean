module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1280, 1728, 1728, 2016, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 296, 304, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [68], [130], [72], [132], [257], [516], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1548, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨1642, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨9408, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1702, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9382, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6192, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨6147, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨6313, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨13472, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6298, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨11408, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13459, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100240, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99728, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6230, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨10320, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨13322, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨107856, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524889, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18949, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨532569, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨532672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10441, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12384, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12490, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨18998, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨20998, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨21045, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1685, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28682, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11273, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99593, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨209929, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328713, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393222, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨177408, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨327734, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨327760, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196694, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨205929, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9322, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨173408, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨333830, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨26633, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115465, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7830, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344073, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18576, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨282630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨269462, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20678, ⟨[(2,6), (3,6), (3,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨109312, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196777, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨610390, ⟨[(2,6), (3,6), (1,7), (3,7), (2,9), (4,9), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨596128, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786598, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165689, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394297, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181049, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409657, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨174896, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨403504, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨327685, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨532646, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24742, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524992, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598021, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨9228, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16908, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263257, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852112, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344208, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨531049, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792681, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663558, ⟨[(3,5), (4,5), (2,6), (3,6), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨21088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨282720, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨18595, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18441, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524906, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786538, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19043, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨280675, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327836, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [72]⟩⟩,
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10339, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨589968, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11427, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534691, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589916, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165792, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394400, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181152, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20490, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208032, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217097, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11322, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26682, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217285, ⟨[(1,6), (3,6), (3,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263317, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10245, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨217232, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨524812, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10294, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨399561, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨20537, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333920, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨17002, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263274, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17045, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215050, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280656, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨215200, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18490, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340016, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨206944, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨589882, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18629, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409610, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344122, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598096, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24682, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608256, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨164661, ⟨[(1,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨393269, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨12341, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨196762, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨531109, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792741, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655370, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208976, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨207050, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨18524, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536736, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673878, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [68]⟩⟩,
  .edge ⟨673795, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨215238, ⟨[(2,6), (3,6), (3,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610307, ⟨[(1,6), (2,6), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨673840, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610352, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨610405, ⟨[(1,6), (3,6), (2,7), (3,7), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨196709, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨6245, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨536586, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673893, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨327779, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20588, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786521, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598115, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨12371, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨663635, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨282707, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393299, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨209097, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨536723, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28819, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20627, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409747, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589833, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663605, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨13369, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100259, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328867, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115619, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399440, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨858122, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792666, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfGHAM_DAFCLAC5NAA-bAAHPAAASAAhJAAKBAAACAAMdAAEgAAOFAAAIAAYhAARZAAA-AATnAAEUAAVXAAAoAAXjAABaAAB6AAaXAAAoAAgnAAdZAAA-AAflAADKAACeAAEiAAjdAAEgAAxnAAmFAAAIAAsBAAphAAFYAArXAAB2AAB4AAulAADKAAwVAABkAADyAA9hAA0VAABkAA8XAA3BAADUAA5FAAAIAA7lAACcAADyAAB4AADWAB-lABjdABOBABDJAAACABFPAAASABHhAAB0ABJZAADCABLXAADGABNjAABoAABsABQFAAAIABSPAAASABWJABVXAAEKAAD0ABYnAADKABaZAADCABcVAAEEABihABfjAABoABhTAAECAABIAACsABlnAADKABnFAAAIABvBABqJAAACABsPAAASABuhAAFSAADWABxPAAASAB9XAB8hAB1JAABeAB3VAAEEAB5ZAAEAAB7jAABoAAB6AACsAAD0ACAFAAAIACYBACDPAAASACFJAAACACThACMdACJZAADmACLjAACaAABYACOjAACaACSZACRXAAAUAAB4AABYACXdACWXAADGAACcAAC2AC4hACbPAAASAClJACkXACfdAAEOAChjAABaACjZAAAQAABYAAD0ACxdACoTAAECACwXACrjAAEIACvVACuZAADmAABYAABIAAD0AC3XAC2TAC1VAAAEAADyAAEGAAB4AACeAC7PAAASAEDJADybADRdADAXAADuADCZAABKADEFAADAADKhADHlAAEcADJnAAEUAACqADQjADNlAAEaADPnAAEwAACqAABsADhFADanADVBAAACADXlAAEWADZVAACuAACmADglADdZAACgADfjAABUAAB6AACqADjBAAACADxXADmZAAAQADshADpnAAEUADrlAACcAACqADwjADvlAACYAACeAADwAAEYAECdAEBnAD2hAAEUAD4XAAEOAEAlAD7FAAEWAD9jAAEaAD_ZAADmAABsAACcAAA6AAAwAEzbAEWFAEHdAADAAERlAEKnAAEWAEMVAACuAEQhAEPXAACcAAB4AADWAEVnAEUVAACuAACmAACqAEyBAEphAEgXAEbdAABuAEdnAAB2AEflAACcAACqAEodAEjZAABKAEllAAB0AEnnAAFuAACqAAB4AExnAEsXAAB2AEuZAAFOAEwjAAEwAABsAADWAAAWAFBnAFAdAE_XAE4hAAEiAE8FAE7lAAEWAABeAE-BAADGAAAWAAAoAAAwAAA6AISZAF9bAFGdAABKAFInAAFOAFkPAFLNAABAAFNFAACgAFXBAFQXAAAUAFWhAFTjAACaAFVJAAA4AAFCAAEiAFfjAFeJAFbXAAAcAFdhAAEqAAEiAAAWAFjJAFiXAAAcAAFQAAAWAF8jAFnlAABYAFzhAFyNAFrJAAEyAFtBAACaAFvFAACgAFxVAAAqAADyAACqAF7JAF6NAF3FAACgAF5BAAFaAACeAACqAAC0AAFEAF_dAADmAHTPAGiJAGVhAGKlAGFFAADQAGHBAAA4AGJXAAAcAAD0AGMBAAA4AGOjAAEqAGUNAGRFAAAsAGTXAAAcAAD0AABoAGXXAAAcAGfFAGelAGbNAAAsAGdnAAEWAAEiAACcAGhBAAA4AAD0AHCNAGlFAAAsAG1BAGuhAGpnAAFuAGrXAAAUAGtjAACaAAFCAGwXAAAUAG0nAGzlAACqAACcAAEiAG7nAG4lAACqAG6jAAEwAAEmAHBXAHAjAG_hAABsAACsAAFwAAD0AHSXAHNhAHGBAAAUAHMFAHJlAABqAHLjAABsAABoAAAWAHRjAHQnAAEwAAEeAABaAAAoAIRNAH8JAHrlAHeFAHZhAABeAHbnAAEWAHdjAABUAAFEAHkBAHhnAAFWAHjjAAFgAAFEAHqXAHnnAAGAAHpjAAF8AAFEAAD0AH7jAH0hAHvFAABgAHxBAACaAHzXAABsAAD0AH6XAH3FAAAmAH5BAAAUAACeAACcAADkAIEjAIBhAIAXAABsAAB4AIDnAAEwAADWAIQXAIPlAIOhAIJFAABqAILBAAAUAINnAAF-AAFEAABaAADkAAB4AAAwAKYjAInFAIWnAAEwAIiPAIZNAAAsAIfdAIclAABUAIebAADAAAA-AIhlAABUAADCAImdAIlbAADAAAE4AACCAJPBAIqhAACaAJAJAI1NAIunAAEwAIwPAAA4AI0XAIzbAAAoAAE4AACKAI3PAAA4AI_bAI-dAI7XAABuAI9lAAEaAAEAAACCAAA-AJOXAJDdAADGAJNPAJINAJHnAAEwAAFGAJMbAJLnAAB2AAFGAAA-AACCAAAQAKDNAJqPAJhbAJUnAAA6AJWdAAAwAJchAJZJAAEqAJbXAAE0AAAQAJgJAJfXAAAoAAEiAAFGAJpJAJkhAAEqAJolAJnnAACqAACsAACeAAEoAJ4JAJtnAAEwAJxXAJwbAAAoAAE4AJ3bAJ2hAJ1lAABeAAEuAACKAAD0AKCdAJ7nAAEwAKBbAKAhAJ_XAAEIAAAQAADWAAEoAACCAKPPAKOJAKHhAAEqAKNXAKKdAAB4AKMnAAEwAAFIAAFMAAAWAKXbAKWdAKTlAAEaAKVnAAEwAACqAACCAAA-AL8PALJNAKuJAKhnAKebAAA6AKglAACqAABYAKtdAKkFAAAsAKmXAAB4AKshAKplAABeAKrbAAAwAABYAABsAAB6AK8bAKxFAAAsAK7XAK0BAAA8AK6lAK3nAAA6AK5dAAAwAAB6AAEmAAAQALIlAK_FAAAsALHBALGhALDnAACqALFdAAB0AAB6AABaAAEoAABYALnJALmlALXhALOBAAA4ALQFAADQALWXALTdAAB4ALVnAAC0AAB6AAFMALhFALgbALbdAADAALdVAACuALfnAAEWAAB6AAA-ALlXALkBAAA4AAFKAABsAABoAL7bAL6XALxBALsdAABuALwhALvlAACcAABoAABaAL5FAL0dAADAAL4lAL3nAAEWAAB6AABoAAAWAAAQAAA-AM-dAMjbAMQXAMBBAABuAMDFAADAAMLlAMGhAACcAMKJAMJNAAAoAAFKAABaAMPNAMOJAAAoAAEmAABoAMSFAADAAMihAMbBAMWlAAB0AMaNAMZnAAFuAAFEAABoAMhNAMgJAMfnAAEeAAFEAAAQAAFMAABsAM9NAMwJAMvlAMunAMpBAAFWAMrFAAEWAMtXAAEKAAD0AAE4AABYAM8hAM1BAM0lAAB0AABYAM7FAM6nAM5lAAEWAABYAAE4AAEoAABaAAA-AACCAVPFAPuBAN9bANEXAAD0ANgJANHNAAAWANRlANKhAACeANMVAACuANOdAADAANQnAAEWAAEiANTPAAA4ANZLANYnANXVAACuAACmAACqANbdAADAANfnANeVAACuAACmAACqANuhANjdAADAANlnAACsANnVAACuANtPANqNAAAsANslAACeAAEKAAB4AN6PANxNAAAsAN5lAN0VAACuAN2dAADAAN4nAAEWAAEiAABeAN8dAADAAAB4AO9NAOUlAOBJAAAWAODPAAAsAOFhAACeAORLAOOdAOJZAADCAOLXAADGAONVAADSAAAeAOQnAAEWAADWAOTnAAEWAADWAOWPAAAsAOYJAAAWAO4hAOpdAOcXAADGAOkLAOfZAAFUAOhTAACwAOjjAAFKAABYAOojAOnZAADqAAAQAACYAOxLAOwXAOtZAAFMAOvjAAFKAABYAAB4AO3jAO2ZAO1XAABsAAB4AACCAADkAO8XAO7dAADGAAC2AACcAPfPAPAJAAA4APShAPDlAACeAPRXAPGdAADGAPMLAPJZAAAYAPLjAACGAABYAPQZAPPjAABsAABoAAA-AAAoAPeXAPZLAPYnAPXlAAEWAABeAAEeAPdlAPcnAAEWAAEeAABeAAAoAPjlAPinAAEWAAA6APtnAPsdAPrVAPohAAFuAPqXAADGAACcAAAKAAAwAAA6ARsNAPxPAAAsAQddAQOLAP1ZAAFUAP3bAADAAP_lAP8JAP7XAAEKAAAUAP-VAADSAAAgAQNhAQEJAQDXAAE2AAAUAQMVAQHTAAAAAQLXAQKnAAEiAAFkAAAUAAAgAAFoAQcJAQRbAADAAQTXAAE2AQbnAQWhAADcAQaVAQZlAADSAACcAADYAADaAAACARZJARGLAQzhAQilAABeAQqbAQlXAAAoAQnnAADcAQpjAABaAAE8AQsjAABaAQyZAQvnAADcAQxXAAAQAAE8AABYAQ9XAQ2ZAAAQAQ4bAAAoAQ8lAQ7nAAEWAAFAAAFoARFnARAlAAEWAREbARDZAAA-AAAUAACcAAEiARQhARJnAADcARPXAROjARNZAABsAACCAAFEAADEARYXARXlARWZARVjAAF8AACaAACCAAF6AADEARrLARqZARjlARiXARfhAAEAARhjAABoAACaAAB4ARphARoXARnjAABsAAFsAAB4AAC2AAFqAAACATObASBlARwVAACuARydAADAAR0nAAEWAR8XAR3hAACcAR7ZAR6jAABYAACaAAFAASAZAR_jAABYAAE8AAAUASDdAADAAS3LASiJASRnASOPASJVAACuASLhAADWASNjAAFEAACaASQVAACuAACmASTVAACuAShPAScXASXZAAAQASbhASajAABaAAB6AAFAASghASfjAABaAAE8AAEiAACmASwPASvZASmVAAAaASonAAE4ASuXASthASsjAABsAAFgAABeAAEKAAFeAS2hAS1XAS0VAACuAACmAAB4AABeATFPATEJATDXATChAS9VAAAeATBZATAjAABsAABoAADCAAFSAADOAAACATNJATMjATLZATKVAACuAACmAACCAABoAAACAUYPAT9JATmhATTlAADQATfLATWjAABaATeZATZdAACCATbnAADWATdXAAAQAAE8AABYATlZATkXATjjAABsAABoAADUAAA-AT2LAT1jATudATrlAADkATtXAAB4AACcATwnAAFEAT0XATzZAAAQAAFAAAEiAACaAT8XAT7lAT6nAAEWAAFYAAFSAADUAUXLAUOlAUBnAAEWAUNjAUEdAADkAUGVAADSAUMhAULXAUKZAABsAAFaAAAoAAEeAAFcAUWZAUVhAUUjAUTXAABsAAAoAAFgAABeAAFaAAACAVCLAUxJAUwnAUvVAUelAADSAUohAUndAUiZAAFGAUkTAAAAAUmXAAEiAAAUAAAwAUuZAUrTAAAAAUtXAAAQAACcAAFoAAAKAAA6AVBnAU0lAAEWAVAdAU_VAU-ZAU5TAAAAAU9hAU8XAAEiAAAoAABeAAFaAAAKAAAwAAA6AVOZAVNnAVGlAAEWAVMXAVLhAVKjAABsAABoAAFSAADUAAA6AAA-AbFBAY-bAXXNAV4PAVVXAAA8AVXnAAA6AVrZAVaLAAA-AVmhAVdjAAFiAVllAVgVAAAKAVidAAAwAVkJAAA4AAFCAABUAVoJAAA4AVqdAAAwAAEiAVtdAAAwAV3lAVwVAAAKAVyJAAA4AV2LAV1jAABoAAB6AAAQAAB8AWYJAWLlAV8XAAAoAV-hAABeAWELAWBZAAA-AWDjAABoAABsAWGnAAA2AWKZAWJjAABYAAFEAACKAWNnAAA2AWXLAWQZAAA-AWSXAAAoAWWhAWVjAABaAABUAABqAACMAWyhAWjXAWcdAABuAWelAACcAWijAWhZAABsAAB8AABUAWxdAWmlAAB0AWqZAWpjAADqAABUAWwLAWvVAWujAABiAABUAAB-AAAQAAB4AXELAW9XAW2dAABuAW4ZAAA-AW8lAW7jAABoAAD2AAB8AW_ZAAA-AXDlAXCjAABoAABsAABqAXOXAXHdAABuAXNlAXMZAXLjAABYAABaAACCAABcAXWdAXVlAXUZAXTjAABYAABaAAAQAABcAAB4AX5XAXadAABuAXuZAXtLAXePAAAYAXmlAXhhAACcAXjJAAAQAXlnAAB2AADWAXoJAAAQAXshAXrnAAB2AACqAABeAAAIAX4lAX3PAXyhAACcAX0JAAA4AX2nAAB2AACIAACAAAB8AYpZAYoLAYNPAYEjAX_hAACGAYBdAACCAYDnAAE4AAEiAYGJAAA4AYMhAYJdAACCAYLnAAE4AAE6AABgAYZJAYWlAYRhAAEQAYTjAABYAYVdAAD-AAE-AYYVAAFyAACmAYjhAYelAYddAAB0AAB4AYidAYhjAADqAABUAAB4AYnlAYmjAABYAABgAABeAAAIAY9JAYsPAAA4AY8LAY1lAY0dAYxhAAB0AYzjAACUAABsAACAAY7dAY6hAY5nAAFuAACqAABqAAB8AAAIAAAmAZwPAZBJAAA4AZbLAZaZAZPjAZGhAACGAZMNAZJlAABoAZLXAAAYAACcAZOXAAAYAAAoAZVNAZUlAZTnAACqAAC8AABUAZZhAZYXAAAYAAAoAABgAACgAZvNAZmlAZlXAZgnAACqAZkZAZjjAAD8AAC8AACgAAD6AZuZAZtjAZshAZrXAABsAAD6AABcAABUAACgAAAIAayLAalNAaKlAZ_JAZ-ZAZ3dAADCAZ5hAABeAZ7nAAFWAZ9jAABoAAC8AACgAaJZAaCdAADCAaIXAaFhAAEAAaHnAAC6AADWAAB4AACgAakZAaVJAaOdAAD-AaQXAAAQAaUhAaTjAABaAABUAACcAadhAacjAaZdAADqAabXAABsAAB4AABUAajnAaiXAahdAADGAAC2AACcAAC0AACgAaxdAawnAaphAAFuAatJAasZAAD-AACgAavXAADGAAAoAAA6AAAwAbENAbDnAbCdAa3hAAFuAa_JAa6lAAFWAa-ZAa9jAAB6AABUAACgAbBXAADGAAD6AACkAACiAAAIAdvLAcmZAcBjAbiPAbTbAbMNAAA-AbSJAbPhAABaAbRlAABYAACeAAAWAbXhAbWXAABsAAD0AbhlAbaNAABoAbcdAACCAbgXAbfJAAAQAAAWAAD0AACeAb0NAbpJAbmXAAAQAbobAAA-AAD0AbrlAABoAbzhAbuXAABsAbydAbxbAAA-AAD0AAB4AACeAcAJAb3XAAAQAb_bAb6lAABYAb-dAb9nAAB6AACqAAEYAAD0AAAWAcNNAcEbAAA-AcMlAcHdAADCAcLXAcKhAAEAAACaAAD0AABUAclJAcaPAcZhAcSnAADWAcUXAAAQAcYbAcXdAACCAAE8AAC8AACaAcgbAcflAcehAAEQAACaAABUAcknAcjXAAAQAAD0AAA6AAAWAdubAdJNAc2PAcxlAcsjAABoAcunAAA6AcwdAAAwAAB6Ac1hAc0dAAAwAAB8AACeAc6JAc5XAAAoAAAUAdIdAdDhAdCXAc_lAACcAdBjAAESAABUAAAUAdHlAdGjAABoAACaAACeAAFqAdtJAdePAdVhAdUXAdPjAABaAdRdAAB4AdTlAACcAABUAAAUAddXAdcjAdZdAAB4AdblAACYAAB8AACaAAAUAdsdAdnlAdmXAdjhAACcAdljAACYAACaAAAUAdrhAdqjAABaAABUAACeAACAAAAWAACgAfFNAeaPAeZJAeIbAd_hAd2nAAA6Ad4XAAAoAd6dAAAwAd-ZAd9jAAEyAAE8AAAUAeBXAAAoAeHlAeEnAAA6AeGdAAAwAAEiAACeAeQlAeLhAABeAePXAeOnAACqAACsAAD0AeYhAeXZAeWjAeVXAABsAAD0AABUAACgAACeAAACAfEJAexbAeolAefXAAAoAehhAABeAendAemZAeljAABYAACaAAAUAADEAewhAevjAesZAAEyAeuXAAAoAAAUAABUAACeAfDXAe8lAe7ZAe2jAAF8Ae6nAe5dAAEKAACkAACiAACgAfCZAfBjAfAhAABsAACeAABUAACgAAD0AAACAAAIAxODAo_FAjKBAghLAfMNAAAIAf4PAfPJAAACAfjbAfSXAAD0AfalAfVZAACgAfXjAABUAfZhAACeAABsAfcZAACgAfijAffnAACiAfhdAACkAAEKAAF8AftlAfmhAACeAfojAABUAfsZAfrXAAAUAAAoAAEyAf3XAf2hAfxdAADEAfzZAAAUAf1jAACaAABYAABeAAAoAf6JAAACAgMbAgFlAf-hAACeAgAZAACgAgCjAABUAgEXAAD0AABsAgLhAgIXAAD0AgKnAACsAACqAABeAgWhAgVXAgQlAACeAgUnAgTdAAEiAAAwAAA6AAAoAggnAgfXAgedAgbZAAAUAgdjAAE8AAEyAAAwAAAoAAA6AhrZAgkbAACgAhKNAgnJAAAWAg3PAgqdAACAAgwlAgthAACeAgvjAABUAABaAgyXAAAUAg2hAg1jAACaAACYAACcAhBhAg6XAAAUAg8jAACaAhAdAg_lAAB8AACYAAB4AhDXAAAUAhJjAhIdAhHlAABUAACcAAB4AABaAhePAhbJAhOdAAFqAhUhAhRlAACeAhTjAACaAABoAhWXAAAUAhalAhZjAABUAAESAACcAhdXAAAUAAAoAhklAhhhAACeAhjdAAB8AAAwAhqjAhpnAhodAAB6AAAwAAA6AABoAiRjAiGNAhvJAAAWAh7PAh2bAhznAAA6Ah1XAAD0AAAQAh4lAABUAh6hAACaAAEQAh9hAACaAiFnAiEXAiBbAAC8AiDdAAE8AACCAAAQAADWAiQbAiJlAABUAiPdAiMXAAD0AiOhAACaAAEAAADCAAA-AixPAigNAiVJAAAWAifXAiYbAAD0AielAibdAAEYAidnAACqAAB6AABYAAAQAisJAirlAikhAACeAiqXAindAAB4AipbAAD0AAA-AABsAABoAiwXAivbAAD0AAA-AAAQAjBbAi-hAi1lAACeAi9NAi8dAi5XAAD0Ai7JAAAWAAAQAACCAABoAjAXAAD0AABsAjJNAjEJAAAWAjIhAjHlAACeAABYAABaAAA-AlSbAkhPAjgLAjPNAAAIAjRnAACiAjTdAACkAjfhAjYJAjXXAAD6AADGAjelAjbZAACgAjdjAABUAAB6AAFWAAFuAjuNAjjdAAAwAjlnAAA6AjthAjqJAjpXAAAoAADGAjsZAACgAAD-AAFuAkKlAjxZAACgAkBJAj6hAj1nAAC0Aj3XAACcAj5dAAC2AADGAj8jAABUAkAdAj_XAAB4AABsAADqAkJdAkIXAkFhAACcAkHjAABUAABaAAAQAAD-AkWJAkNZAACgAkVdAkQXAAB4AkUhAkTnAADWAAC6AAEAAADCAkYZAACgAkgdAkfhAkenAkdjAAC8AABoAAFWAABeAADCAlRJAk4LAklNAAAIAkvlAkoZAACgAkqjAABUAkshAABcAkuXAAD6AABsAkxXAAD6Ak3nAk0ZAACgAk2jAAC8AAD8AACqAk6ZAACgAlGjAlBNAk-hAABgAlAXAAAoAAAYAlDlAABUAlFnAAC8AACqAlQhAlLNAlKXAAAoAAAYAlPlAlOXAACcAAAYAABoAACGAAA4Am6NAmZXAlqZAlXJAAAmAlpPAlaLAAAIAlilAlddAAB8AlfhAABqAlhnAACqAAFuAlkdAACAAlohAlnjAABsAACUAAB0AAA4AlsLAAAIAmIPAl9JAl0hAlxlAABeAlzjAABgAABYAl6lAl3dAAB4Al5jAABUAADqAl8dAAB4AAB0AmBlAmAVAACmAAFyAmHhAmGjAmFdAAE-AAD-AABYAAEQAmSjAmRJAmMhAABgAmQdAmPnAAE6AAE4AACCAAA4AmYhAmXdAmWnAAEiAAE4AACCAACGAm5dAmmZAmdlAAB8AmfPAACAAmlhAmkJAmjnAACIAAB2AAA4AACcAmoLAAAIAm4PAmxlAmwJAmthAABeAmvnAACqAAB2AAAQAm3hAm2JAm1nAADWAAB2AAAQAACcAAAYAABuAoaPAn7JAnihAnRLAnIXAnBdAAB4AnDlAABcAnFZAAAQAnHjAABaAABYAnQdAnLlAABcAnNZAACCAnPjAABaAABYAABuAnZXAnYZAnVlAABqAnXjAABsAABoAAA-AnhdAngZAndlAAB8AnfjAAD2AABoAAA-AABuAnyXAnldAAB4AnxlAnuZAnpLAAAQAnrVAAB-AntjAABUAABiAnwjAABUAADqAAB0An6dAn5lAn2jAABUAn4ZAAB8AABsAACcAABuAoJlAoInAn_LAACMAoHZAoGXAoDhAABqAoFjAABUAABaAAAoAAA-AAA2AoZXAoYhAoTLAoSnAoPZAACKAoRjAAFEAABYAAA2AoXZAoWjAABsAABoAAA-AABeAAAoAo-XAo9nAoqZAopdAoglAAB8AooVAonJAokLAAAQAomjAAB6AABoAAA4AAAKAAAwAo8LAoxhAowJAovdAAEiAAAwAAA4Ao7jAo0lAABUAo6VAo5dAo4JAAFCAAA4AAAwAAAKAAFiAAA-AAA6AAA8AuhBAskNArDbAp6PApRLApGZAAA-ApInAAA6ApQlApLXAADUApNhAAFSApPjAABoAABsAAEWApjJApUnAAA6ApilApXdAAAwApZVAAAKApbZAAFaAphTApehAABeApgXAAAoAAEiAAAAAAEWAplnAAA6ApnVAAAKAp5lApwhAprZAAFoApvTApuXAACcAAAQAAAAApydAAAwAp4ZAp3TAp2XAAAUAAEiAAAAAAFGAADSAqWJAp9LAAACAqHlAqAZAAFaAqChAABeAqEjAAFgAqGXAAAoAABsAqVnAqKjAAFcAqUdAqTVAqOhAAEeAqQXAAAoAqSZAAFaAABsAADSAADkAAEWAquhAqfLAqaXAADUAqclAAFSAqenAAFYAAEWAqhjAACaAqpdAqonAqlXAAEiAqnZAAFAAAAQAAFEAqtlAqsXAACcAAB4AADkArClAq3LAqyZAAA-Aq0XAADUAq2jAABoAABsArBjAq6ZAABYArAdAq_nAq-XAAE8AAAQAADWAACCAABaAADQAsRlAsQdArdLArQPArJJAAACArLjAABoArNZAACCArPVAACmAACuArSJAAACArUXAADOArWhAAFSArcVArZZAADCArbjAABoAABsAAAeArzJArmPArhhAABeArjXAAB4ArlVAACmAACuAroZAAFeAryVArxnArsXAAEKAruhAABeArwjAAFgAABsAAE4AAAaAsFnAsEVAr3PAACmAr9XAr6hAAEiAr8jAAE8AABaAsDZAsAhAAFAAsCjAAB6AABaAAAQAACuAsJPAsIVAACmAACuAsPVAsOhAsNjAACaAAFEAADWAACuAADAAsjVAsidAshnAsaXAsXZAAAUAsZjAAE8AABYAsghAsdZAAFAAsfjAACaAABYAACcAAEWAADAAACuAugPAt1dAs6JAspLAAACAsrZAAFqAszlAsuhAAC2AswXAAB4AsyjAAFsAABsAs1XAAB4As5hAs4jAACaAABoAAEAAtOLAtFhAs-XAADEAtAlAAF6AtCZAACCAtEjAACaAAF8AtNnAtIXAADEAtKjAAFEAtMZAACCAABsAADcAtihAtZXAtSnAAEiAtYlAtVbAACcAtXZAAAUAAA-AAEWAthZAtgbAtdlAAFoAtfnAAFAAAEWAAAoAAAQAt0lAttbAtsjAtnZAABYAtrnAtqXAAE8AAAQAADcAABaAtzXAtynAtxjAAE8AABaAADcAAAoAABeAuFLAt4JAAACAuEbAuDXAt8nAADaAuChAt_VAADYAuBlAACcAADSAADcAAE2AADAAufZAuebAuXlAuKhAAFoAuUJAuNVAAAgAuTTAuQXAAAUAuSnAAFkAAEiAAAAAuWXAAAUAAE2AubJAuaVAAAgAADSAudXAAAUAAEKAADAAAFUAAAsAwTbAvUNAuzPAuwlAunnAAA6AupdAAAwAurVAAAKAuvhAuuXAACcAADGAAFuAuynAAA6AAEWAvTJAvChAu3XAAAoAu9LAu6lAABeAu8nAAEeAAEWAu_nAAEeAvBlAABeAAEWAvSlAvFXAAAoAvRdAvMLAvJZAAA-AvLjAABoAABsAvQZAvPjAABYAACGAAAYAADGAACeAAA4Av-lAv9PAv8JAvdhAvaXAACcAvcdAAC2AADGAvtdAvmLAvhjAADkAvjZAACCAvlXAAB4AABsAvoXAAB4AvsZAvrjAABYAAFKAAFMAv7XAv0LAvxjAACYAvzZAAAQAADqAv6ZAv5TAv4jAABYAAFKAACwAAFUAADGAAAWAAAsAwSJAwRPAwQhAwFLAwEnAADWAAEWAwJdAwInAADWAAEWAwPZAwOXAwNVAAAeAADSAADGAADCAACeAAAsAAAWAxNXAwyJAwlhAwaPAwZdAAB4AADAAwkNAwdlAABeAwjVAwidAwhnAAEiAAEWAADAAACuAAAsAwxdAwwnAwvVAwqPAAB4AwuNAwtlAAEKAACeAAAsAACuAACsAADAAxMNAxDlAxCPAw9LAw8dAw5nAACqAw7VAACmAACuAADAAw_nAACqAxBVAACmAACuAAA4AxLhAxKVAxJdAxInAAEiAAEWAADAAACuAACeAAAWAAD0A5MLA19ZAz4jAyVPAxUdAACCAxwbAxXNAAA-AxlJAxahAABaAxiBAxdFAAEoAxfnAAE4AxhlAABYAAEWAxklAABYAAB0AxnlAABYAxpnAAE4AxvBAxuFAxtXAAD0AAEKAAEWAAFWAyEXAyDFAx0hAABsAx8BAx3NAAFMAx5JAAAQAx7nAAFEAAEeAyClAx_NAABoAyBnAAFEAAFuAAB0AADAAyUBAyTFAyMlAyJNAABoAyLJAAEmAAAoAyShAyPJAABaAyRNAAFKAAAoAACcAADAAABuAzJNAysJAyZbAAA-AybXAAAQAylBAyeFAAAWAykdAyhlAABoAyjnAAB6AAEWAADAAyrdAyohAABaAyqlAABoAACcAABuAyulAABoAy-hAy1FAyyXAABsAy0BAAFKAAA4Ay3bAAA-Ay9dAy8VAy7nAAB6AAEWAACuAADAAzIBAzHFAzCXAAFMAzGdAzFnAAB6AAC0AAB4AADQAAA4AzlJAzYbAzNlAABYAzXFAzQBAAEoAzShAABaAzWnAzVdAAB6AAB0AACqAAAsAzkFAzbXAAAQAzjBAzelAAEmAzinAzhdAAB6AAAwAAA6AAA8AAAsAzznAzodAAB6AzyFAzxXAzshAABsAzwlAzvbAABYAAAwAABeAAB4AAAsAz3bAz2lAABYAACqAAA6A1qFA1DBA0QNA0FPAz-bAAA-A0AdAACCA0ElA0DnAACqAAEwAAEaA0HJAAAWA0PhA0KXAAFMA0OdA0NnAAFIAAEwAAB4AAEqA0qPA0dJA0UdAACCA0cnA0XbAAEoA0ZhAADWA0bXAAAQAAEIAAEwA0pnA0mXA0hbAAD0A0jhAACKA0llAAEuAABeA0obAAE4AAAoAAEwA00bA0tJAAEoA0zhA0wlAACeA0ynAACsAACqAAEqA1CnA1BdA08hA05JAAFGA07XAAEiAAAoA1AJA0_XAAAQAAE0AAEqAAAwAAA6A1phA1UJA1HXAAAQA1TdA1KPAACCA1QNA1NbAAA-A1PnAAFGAAB2A1SnAAFGAAEwAADGA1gNA1fPA1YbAAA-A1adAACCA1eXA1dlAAEAAAEaAABuAAA4A1onA1nPA1kXAACKA1mbAAE4AAAoAAA4AAEwAACaA18nA1xPA1udAACCA1wbAAE4AADAA17NA12dA11lAADCAABUA16lA15bAAA-AADAAABUAAAsAAEwA4TbA4SdA2_PA2CNAAAwA2YJA2RjA2GXAAB4A2IlAADkA2KhAABaA2QFA2PBA2OnAAFEAAF-AAAUAABqA2VhA2UnAADWAAEwA2XXAAB4AABsA2qlA2bjAADkA2jhA2eXAACcA2iFA2hBAACeAAAUAAAmA2pFA2oBA2nXAAD0AABsAACaAABgA24FA2zBA2uXAAD0A2ynA2xjAAFEAAF8AAGAA23nA22jAAFEAAFgAAFWA2-hA29nA28jAAFEAABUAAEWAABeA3xJA3SNA3DXAAAoA3JhA3GjAABaA3InAAEeAAEwA3RBA3MFAAAWA3QlA3PjAABoAABsAABqAAAUA3wFA3hBA3cnA3XXAAD0A3ZjAAFwA3bhAACsAABsA3glA3fjAAEmAAEwAACqA3phA3oXA3lnAAEiA3nlAACcAACqAAAUA3vnA3uXA3tjAAFCAACaAAAUAAFuAAAsA3_hA3-XA33FA32BAAD0AAA4A35lAACcA39NA38nAAEiAAEWAAAsAAAcA4LlA4KBA4JjA4ENAABoA4IFA4HXAAD0AAAcAAAsAAEqAAA4A4RFA4QBA4PXAAD0AAAcAAA4AADQAADmA5LdA5KnA4vPA4YjAAFEA4ulA4jhA4cJAAC0A4eNAACqA4iFA4hBAACeAAFaAACgA4lNAACqA4tJA4sBA4rFA4qVAADyAAAqAACgAACaAAEyAABYA5JNA5IFA4_BA44jA41JAAAWA43XAAFQAAAcA46JAAAWA4-XA49hAAEiAAEqAAAcA5HXA5ChAAEiA5GjA5FJAAFCAAA4AACaAAAUAACgAABAAAFOAABKA7WNA7VPA6OJA5fbA5SnAAA6A5UdAAAwA5WXAAAoA5ehA5bFA5aBAAAWAADGA5dlAABeAAEWAAEiA59FA5iBAAAWA5shA5lnAADWA5rXA5qZA5pjAABsAAEwAAFOAAB2A52XA5vdAAB4A51ZA50lA5znAACqAAFuAAB0AABKA58dA57nA56lAACqAACcAAB2AABuA6NdA6ElA6BnAACqA6DVAACmAACuA6MnA6LVA6IhAADWA6KXAAB4AACcAACuAAEWAADAA6gbA6RdAAAwA6TnAAA6A6fhA6eXA6XlAACcA6dFA6cjA6bZAABsAADmAAEaAAEWAAEOAAEUA7CdA6zFA6yBA6lXAAEYA6xZA6shA6pjAADwA6rlAACeAACYA6wnA6vlAACqAACcAAEUAAAQAAACA67nA62lAACqA66ZA65jAAB6AABUAACgA7BBA7AlA6_VAACmAACuAAEWAAACA7UXA7TZA7SFA7NhA7IjAABsA7MlA7LnAACqAAEwAAEaA7RlA7QnAACqAAEUAAEcAADAAABKAADuAAASA9SbA8TlA8SFA77BA7chAACeA76PA7xJA7mdA7hXAAB4A7jTAAEGA7lVAADyAAAEA7wTA7pXAAD0A7vjA7sVAABIA7uZAABYAADmAAEIAAECA7zXAAD0A75dA74jA73ZAABYAAAQAABaAAEOAAASA8RPA8QJA8DhA8AdAAC2A8CXAACcAADGA8LdA8KjA8HZAABYA8JXAAB4AAAUAACaA8PZA8OjAABYAACaAADmAAACAAASAAAIA8vdA8unA8tFA8mBA8lPA8aXAAD0A8chAACsA8kJA8jVA8iZA8hjAAB6AABoAAEAAAEEAABeAAASA8sJA8rPA8qhAADWAAFSAAASAAACAAAIAADKA9FBA9EFA9DPA9AJA8_nA8-ZA89VA84hAACsA88jA87TAABIAAECAABoAAEEAADCAADKA9CXAAD0AAEKAAASAAAIA9RJA9QPA9PhA9OZA9NXA9MjAABsAABoAADGAADCAAB0AAASAAACA-KPA9xJA9wdA9jnA9YhAADWA9iVA9bXAAB4A9hBA9gFA9flAADyAACcAAAIAADUAABkA9vFA9qBA9plA9oVAADyAABkAADKA9uhA9tXAAB4AAB2AAFYAAAIAAEgA-JBA-IdA-HFA9-hA99XA94nAAEiA98ZA97lAACeAADKAAA-AAAoA-GZA-FnA-EXA-DjAAB6AABaAAAoAAEUAAA-AAAIAAEgAAACAAAS"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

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

theorem checked_weights_020 :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_020 blocker listed)

theorem checked_weights_021 :
    witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_021 blocker listed)

theorem checked_weights_022 :
    witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_022 blocker listed)

theorem checked_weights_023 :
    witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_023 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020
#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_024 :
    witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_024 blocker listed)

#print axioms checked_024

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0230
