module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1856, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 132, 144, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [65], [68], [258], [260], [513], [516], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨828, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1018, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨330, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3075, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨396, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨3269, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨5125, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨5513, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨5315, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨12928, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨103616, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨6150, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨16816, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108553, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨207232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨9605, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨168960, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨9225, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨336899, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨268876, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨206211, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨393228, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨17673, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨327690, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨403648, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨304128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨6538, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20864, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨103818, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨6970, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18698, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨402437, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨30778, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10250, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨688, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨268938, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨284730, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280586, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨792634, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294921, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨107840, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨173440, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196940, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨173068, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨206149, ⟨[(0,6), (2,6), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨301443, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨7024, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18752, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨295235, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨886, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12614, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨199685, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨167104, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨328070, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨295301, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨206860, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨305155, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12300, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨10630, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨398345, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨297994, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨300416, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨18822, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨298374, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨176137, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨6003, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9539, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨10444, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨12848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339974, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨20528, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103430, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨174281, ⟨[(0,6), (3,6), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨300358, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨330761, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨12490, ⟨[(1,6), (3,6), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨3401, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨208906, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨164035, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨20748, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333836, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨104453, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨173258, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨173696, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨301381, ⟨[(0,6), (2,6), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨107530, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨206467, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨201731, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399680, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨393542, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨399370, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨169987, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨107724, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨10806, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403462, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨262730, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786682, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393418, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨103756, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨110917, ⟨[(0,6), (2,6), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨98501, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨98633, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨19078, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨18486, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166918, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨110793, ⟨[(0,6), (3,6), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨107910, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨265801, ⟨[(3,5), (4,5), (0,6), (3,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨281849, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279561, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨789753, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396489, ⟨[(0,6), (3,6), (1,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108933, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨104841, ⟨[(0,6), (3,6), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨6476, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨9795, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨25843, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨402627, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨8844, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨17731, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398659, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨340160, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨167244, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨333187, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨170313, ⟨[(0,6), (3,6), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨164233, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨25653, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337093, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨278588, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280780, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨786492, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327884, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨176451, ⟨[(0,6), (1,6), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨17797, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨331141, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨209216, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10816, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨26864, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305349, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨197002, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨334208, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨3957, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396613, ⟨[(0,6), (2,6), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨300234, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨300044, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨174467, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨333001, ⟨[(0,6), (3,6), (1,8), (2,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨307205, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨167306, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨173382, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨307395, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨200073, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5945, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202057, ⟨[(0,6), (3,6), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨298188, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ag4HANrRAEiPAAFFAAAMAB7ZAA0DAAJXAABKAALbAAAYAAflAAONAAAIAAWBAARVAAAUAATfAABqAAVhAAA-AABYAAYjAABGAAefAAbVAACYAAdhAAA-AACCAAAgAArVAAiBAAAUAAqhAAlNAAAIAAnfAABSAApjAAE2AAAgAABOAAzhAAujAAE2AAyBAAxfAAAoAABIAABaAABOAA2bAAAYABgXABJBAA6VAAAUAA8NAAAQABCfAA_hAAECABBjAAEaAAAsABIlABFhAAE4ABHjAABGAAAsAABIABVhABMNAAAQABOjAACMABSVABRfAABYAAAgABUlAAE4AABaABfjABYNAAAQABcVABbfAAAwAAAoABelAABGAAA0AAAsABuBABjVAAAUABpfABmjAAEaABolAABqAADcABtjABslAABGAABIAADwAB6VAB1fAByjAAAwAB0lAACYAADcAB5jAB4lAABGAACOAAAgAAAKADXDACoBAB_NAAAIACRXACCVAAAKACKfACFlAABqACHbAABeACJjAAEaAABAACQjACNlAABGACPbAABeAABIAAAwACdhACUjAAE2ACWlAAA-ACcbACZVAAAyACbfAAAoAAAwAABAACnjACgfAAEaACmVACjbAAAyACllAABGAABOAABYAACMADAjACrNAAAIAC1XACulAABGACwbAABeAC0VACzfAAFIAAFGAAASAC3hAAE2AC_fAC8bAC7VAABuAAASAC-lAABGAABOAADCADMXADDbAABeADLlADGdAABWADKVADJfAACWAAAgAAASAABAADWhADPlAAA-ADVbADUVADTfAADKAAAgAAASAABAAACMAEhXAD-BADrVADcNAAC4ADebAAAyADmlADhdAAA8ADjhAAC0ADljAABGAAAsADqhADpjAAFOAABAAACqAD1jADufAAEaAD0hADxbAAAqADzlAABGAABIAACuAD9fAD8hAD5bAAAmAD7lAABqAABAAAAsAAAwAESjAEJbAECNAABCAEIVAEFfAABuAEHhAAAqAAAoAAASAELlAABGAERVAEQfAEPhAABYAACqAAFGAAASAEghAEbbAEWNAABCAEaVAEZfAABYAAAgAAASAEfVAEefAABYAAAgAAASAAAsAAAiAIqNAGJXAEmDAAAIAEobAABCAFSZAErFAAEEAE_BAEuVAAC4AE0fAExhAADqAEzjAAEYAAAsAE4jAE3lAADQAABIAE-TAE9hAE8lAABMAABIAAAsAADGAFJjAFChAACMAFIfAFFVAAAwAFHlAADQAAA0AAAoAFRhAFQfAFNVAABYAFPlAABMAABaAAAgAAAsAFoVAFVBAAC4AFblAFYfAACgAFahAABMAAAoAFjFAFijAFffAAEUAFhhAABwAAAoAABAAFnfAFmhAABYAACqAAFGAF4lAFrhAABMAFzjAFuFAAA6AFyBAFxfAABqAACuAAASAF3BAF2fAABqAAAwAADOAGIjAGBFAGAfAF9BAAAgAF_hAABwAAA0AABIAGHBAGGfAGFhAADqAACqAABIAAASAABAAGLDAAAIAHhFAG2BAGfZAGQVAAASAGYfAGTbAACQAGVlAABqAGXhAADqAABOAGabAACQAGelAGdhAABMAABYAABIAGrjAGilAAA6AGkhAABwAGqbAGnVAAAyAGpfAAAgAABYAABOAG1hAGulAABMAG0bAGxVAAAyAGzfAADqAAAwAABAAACMAHMhAHBZAG6bAACQAG8lAABMAHAVAG_fAADkAACOAAAKAHDjAABwAHLfAHGlAABMAHKbAHJVAABsAAAKAABAAADWAHWZAHPbAACQAHVlAHUVAHTfAAFAAAAoAAAKAABOAHgjAHZlAAA6AHfbAHeVAHdfAAByAAAoAAAKAABOAACMAINBAH4hAHtVAHsZAHnbAAAyAHplAABMAHrjAAFSAADcAAAiAHvfAADqAH3jAH2ZAHzbAAEuAH1lAABMAABIAAAiAADwAIMZAIDVAH8bAAAyAIClAH_dAAA8AIBjAACUAAAsAABOAILfAIKjAIHbAACeAIJlAABqAABOAAAsAABYAAAiAIpZAIihAIZjAISbAAEuAIYVAIVfAAAwAIXlAABMAACOAAAKAIhVAIgfAIdbAABsAIflAABMAADcAAAgAAAKAIojAInVAImfAAAwAAAoAAAKAAAsAAAiALwXAKFDAJOlAIvhAAA-AI1ZAIyFAAAiAI0jAADUAAAeAJBVAI4BAAAKAI6fAACWAJAFAI9dAABWAI_jAAA6AAAeAADoAJNfAJEdAABWAJGbAABeAJIBAABqAJMFAJLjAAA6AAAeAAASAAAcAJQbAABeAJuZAJTFAAAiAJhVAJWBAAAKAJcfAJZhAABYAJbjAAAwAAAeAJghAJfjAACMAAAgAADoAJtfAJoBAJlhAAAoAJnjAADWAAAeAJshAJrjAACMAABaAAEeAABIAJ6VAJ5hAJyBAAAKAJ0fAABYAJ4FAJ3jAAAsAABAAAFGAAESAKEfAKDhAJ-BAAAoAKCFAKBjAAAsAABAAAASAAESAABIALvFAKwZAKZBAKKVAAASAKMbAACQAKSfAKPhAADCAKRjAAAgAAAeAKYlAKVjAAA6AKXhAADAAAAeAABIAKljAKcbAACQAKehAACMAKglAAA6AKkVAKjfAAAwAAAoAAA0AKvhAKobAACQAKsVAKrfAABYAAC8AKulAADAAAEKAAAeALUBALBVAK0bAAAyAK8lAK3dAAA8AK5hAAC0AK7jAAA6AAAeALAhAK_jAACCAABAAAESALLfALEjAAAgALGlAABqALKbALJhAAAmAAAeAABAALTjALOlAAA6ALSbALRhAACKAAAcAABIAAAwALuVALhbALcfALZhAABYALbjAAByAAAeALghALfjAACKAAC8AAAoALplALkjAAA6ALofALnhAABYAAAeAAC8ALtfALshAABYAAESAAFMAAAWAAAGANqZAMjFAL0bAACQAMMlAMBVAL4BAAASAL6jAAA6AL8fAAFAAMADAL_hAAA-AAAeAAC8AMDjAAA6AMLfAMGBAABqAMKDAMJhAAA-AAAeAAAKAACEAMYVAMXjAMQBAAASAMSfAAAwAMWDAMVhAAAsAABOAACOAABEAMijAMhfAMcBAAAgAMgDAMfhAAAsAABOAAAKAABIAABEANPBAM4VAMnbAAAyAMxlAMqdAAA8AMwDAMthAAA-AMvjAACUAAAeAAAGAM3jAM2DAM1hAADOAABOAAAGAABEANODANDfAM8hAAAoANAbAM_jAACeAAAeANClAABqAABOANJbANIhANHjAAC6AACEAABYANNhANMlAAA-AABIAABYAAAGANpDANihANZbANUjAAC6ANYVANXfAADKAAAgAAAOANblAAA-ANhVANgfANfjAAAwAABEAAE0AAAOANojANnVANmfAAAwAADoAAAOAAAeAAAGAAAQAWNlAQ-bAO9XANwDAABeAOaFANzZAACQAOHPAN2NAACmAN-VAN5BAAAyAN7fAABIAN9hAABOAAAoAOAjAAA6AOEBAODfAABqAAAwAOGhAABOAADOAOPBAOKVAAAyAOMfAABqAOOjAAA6AAAwAORhAABOAOTjAAA6AOZNAOYVAOXfAABIAAAoAADOAAAeAOmBAOdVAAAyAOfhAABOAOjZAOijAABAAAAsAOlfAABqAACuAOohAABOAOyPAOxjAOsZAABAAOwVAOvfAABIAAAoAAASAAAsAO8NAO3ZAO2jAABAAAAsAO7VAO6fAABIAAAoAAASAAAGAP7ZAPAFAACQAPgDAPJVAPEBAAAyAPGfAABIAPIjAABAAAAgAPVPAPMNAAC2APOhAAA-APUfAPRBAABqAPTjAABAAACCAABYAPXhAAA-APbBAPafAABqAABYAPfNAPejAABAAACCAAAOAPuBAPjVAAAyAPpPAPmfAABqAPojAABAAADwAPrjAABAAPtfAABqAADwAP6VAP1PAPyfAABIAP0jAABAAAAgAP3fAABIAP5jAABAAAAgAAAKAQdVAP-BAAAyAQWFAQLPAQCjAAA6AQKhAQFNAAEmAQHDAAA-AQJfAABIAADWAACMAQNjAAA6AQVNAQSDAQRhAAA-AACMAQUfAABIAADWAAAQAQcDAQZfAABIAQbhAAA-AADCAAAiAQ1FAQgjAAA6AQqPAQphAQkDAAA-AQoBAQnfAABqAAAwAAAKAACMAQ0NAQzfAQuBAABqAQyDAQxhAAA-AACMAAAKAAAwAAAQAQ9DAQ8BAQ5fAABqAQ7hAAA-AABYAAASAAAiAUSXASjZAReDARDFAAAiARLVARGBAAAKARIfAACWARKjAADUAAAgARXPAROjAADUARQNAAAQARShAAA-ARWBARVfAABqAABsAAB0ARdBARafAABqARcjAADUAABuAAAuAR6FARnVARiBAAASARkfAAFAARmhAADAAAAoARzNARqPAAAQARsjAAA6ARyfARvBAABqARxhAADAAAA4AABuAR5BAR2fAABqAR4hAADAAABsAACkASMVASBBAR-hAAC0ASAjAACUAAAsASHfASEhAABYASGjAAAwAAAsASLhASKjAACMAAAgAAAoASeBASXPASQNAAAQASSfAABqASWhASVjAACMAAFKAABsASZfAABqASdjASchAACMAAD0AABuASiNAShPAAAQAAAuAACkAURPATMDAS3NASoFAAAGASwBASrVAAAKAStfAABqASvjAADiAAAwASyjAADiAS2VAS1fAACWAAAgAAASAS5hAAA-ATDVAS8BAAAKATAFAS_jAAA6AAEuATCfAACWAADmATLfATIFATHjAAA6AAEuATKBAABqAAASAABsAT6NATfFATWBATRVAAAOATTfAABqATVjAAA6AAAwATYhAAEmATefATbVAAFUATdjAAA6AADOAAAoATtBATmVATjhAAC0ATljAAD-AAAsATofAABqATshATrjAAAeAAAwAACuAT5VAT0fATxhAABYATzjAACEAAAsAT4hAT3jAAAeAAAgAAAoAAASAUGBAUFFAT-jAAA6AUCVAUBhAAC0AAEuAUEfAABqAAAwAACAAUQVAUPFAUKjAAA6AUOfAUNhAABYAAEuAAEoAACAAACkAAAYAWMNAVfPAUqDAUXhAAA-AUZjAADiAUpZAUiVAUdBAAAWAUfFAAAGAUhfAAE-AAAgAUkFAAAGAUoBAUnfAABqAABYAACCAACMAVAFAUthAAEmAU3BAUwfAABqAU2VAUzZAAASAU1jAAA6AACMAABYAU_VAU-fAU7ZAAFAAU9jAAA6AACMAAAoAAAKAVQBAVPZAVIVAVFhAAFEAVHjAACUAAAsAVKfAABqAVOhAVNjAAAeAADwAABYAAAiAVeZAVdVAVYfAVVhAAAcAVXjAAAwAAAsAVchAVbjAAAeAAAgAAAoAAAKAAAiAWLZAV2FAVjjAAA6AVtVAVmBAAASAVqDAVphAAA-AAAqAVsfAAFAAAFCAV1fAVwBAABqAV0DAVzhAAA-AAAqAAAKAABuAWKDAWBBAV6hAAA-AV-VAV9jAACUAAAqAWAfAABqAABYAWJVAWEhAAA-AWIfAWHjAAAwAAAqAAEAAAAuAACSAAAYAABCAc5bAagPAYbNAW4XAWTFAACmAWVZAAAQAWnVAWYBAAAyAWgfAWbjAACEAWdDAABeAWfhAABYAAAsAWiDAABeAWmhAWljAAAeAAAgAAAoAW3BAWwfAWrDAABeAWthAAAmAWvjAACwAAAsAWyDAABeAW2hAW1jAAAeAAAwAACuAAASAXYZAW7DAAC2AW9FAACQAXLVAXEfAXBjAAAwAXDhAAAcAAAsAXGBAAAyAXKhAXJjAAAeAAAgAAAoAXXBAXSfAXPhAADyAXRjAACeAAAsAXWhAXVjAAAeAADwAABYAAAKAX-FAXrjAXifAXdVAAByAXfBAAAgAXhDAAAGAAAKAXkhAAAeAXqVAXnBAAAyAXpDAAAGAAAoAABYAX1VAX0hAXvfAADYAXxBAAAyAXzDAAAGAADWAACMAX3DAAAGAX9BAX8fAX7hAADoAACMAAAwAAAKAYaDAYNVAYCBAAAyAYIfAYFjAADEAYHhAADKAACMAYMhAYLjAAAeAAAgAADCAYZBAYUfAYRhAAAoAYTjAAC8AACMAYYhAYXjAAAeAAAwAABYAAASAAAiAZLXAYeDAABeAY2FAYrBAYiZAACQAYqhAYlVAAAyAYnfAAAmAYpjAACKAAAwAABMAY1hAYuZAACQAYyVAYxfAABYAAB8AY0jAACKAAEQAABMAZKhAZBBAY6fAAAmAY-ZAY9jAACMAADSAZAVAAAyAACyAZJfAZEVAABYAZIZAZHjAACMAADSAAASAAB8AABMAZ3ZAZkVAZPFAACQAZZjAZSfAAAwAZUBAAAyAZYDAZXhAAC6AABMAAB8AZjDAZcBAAAyAZeTAAAaAZifAZhhAADKAABMAAAgAADSAZmFAACQAZwDAZvhAZufAZrBAAAoAZtjAAC6AAE8AACgAABMAZ2BAZ1fAZ0jAACeAADSAACgAAAKAaNVAaMjAaDFAZ8fAAByAZ-BAAAyAaCDAaBhAAAsAABMAAB8AaFBAAAyAaLfAaKDAaJhAADKAABMAAAiAADIAADQAaffAaejAaXFAaSBAAAgAaWDAaVhAAAsAABMAAAKAadDAacBAabhAAAoAABMAAASAAAiAADQAACgAbSZAajFAACQAa7DAawBAavjAaoXAABeAaqVAAAyAasfAACeAauhAAC6AABYAABGAa6jAazXAABeAa3VAa2fAAAwAACIAa5hAAC6AAEsAABGAbRNAbCXAbBhAbAjAACMAABGAACGAbKBAbJjAbGVAAAyAbIfAACeAACcAABGAbQVAbPfAbOjAAAwAABGAACIAAAKAAAGAcOXAbVDAABeAb1VAbghAbZBAAAyAbbfAABYAbfFAbejAACKAABGAACIAb0NAbzFAbkBAAAyAbmTAAEwAbsJAbrfAbqjAAByAABGAAAoAbyLAbxfAbwjAAByAABGAAAoAAAEAACGAABMAcHNAcGfAb_BAb6hAAAmAb-FAb9jAAAgAABGAACGAcFFAcEhAcDjAACKAABGAAEWAAASAACYAcNBAcMhAcLfAAAmAACYAABMAAAWAc4NAclVAckhAcbDAcUBAAAyAcWfAADKAcaFAcZjAAAsAABGAACIAcjFAceBAAAyAcifAchjAAByAABGAAB2AAAiAAE4Ac3fAc2hAcvDAcqBAAAoAcuFActjAAAsAABGAAASAc1FAc0BAczjAAAgAABGAAAKAAAiAAE4AACYAAAQAffPAeONAdnZAc-XAAAQAdmhAdTDAdKVAdDBAAAWAdFFAAAGAdHfAAAcAdJjAAAeAAAgAdMFAAAGAdSfAdPBAAAoAdRjAAAeAABaAABIAddVAdWfAAAcAdcBAdZFAAASAdbjAAAeAADcAACOAdlBAdkfAdhFAADoAdjjAAAeAADcAABIAAAKAABOAeNjAdqhAAAeAd8FAdtDAAAGAd1BAd0XAdxVAAAOAdzfAAAgAABIAABOAd7VAd6XAd5fAACEAAAoAABOAAA0AeMDAeFfAeABAAC8AeEVAeDXAACEAABOAAASAeLBAeKVAeJXAAAKAABOAABIAAFGAACqAABAAfeXAe3DAe2hAejZAeUFAAAiAecVAeXBAAAKAeZfAABYAebjAACMAAAgAeifAefBAAAoAehjAACMAABaAABIAetVAemBAAAKAeofAABYAesFAerjAAAsAABAAAFGAe1fAewBAAAoAe0FAezjAAAsAABAAAASAABIAABMAfdhAfMVAfDZAe8fAABYAfCBAe_FAAASAfBjAACMAADSAAB8AfLFAfGfAABYAfKBAfJjAACCAABAAAB8AACAAfcBAfVZAfUfAfRFAADCAfTjAACMAADSAABIAfbFAfafAfZjAAAgAABAAABIAACAAACkAABMAABCAg3ZAgMXAf1VAf0jAflhAACMAftDAfoFAAAiAfqBAAAKAfsfAAAwAACIAfzFAfwBAAASAfyfAAAwAAAoAACGAABGAgLjAgCFAf5DAAAiAf9BAf8fAAAgAABIAgBNAgAhAACMAAA0AACkAgKBAgFhAACMAgJDAgIfAADWAABIAACGAAAuAABGAg2NAgjFAgijAgZVAgSBAAASAgUfAAAwAgYDAgXhAAAsAABOAACOAghfAgcBAAAgAggDAgfhAAAsAABOAAAKAABIAABGAg1DAguVAgtjAgofAAAwAgsBAgrhAADOAABOAACIAABGAg0BAgzfAgyhAAAoAABOAABIAAAuAACSAABCAAAYA0GRArllAk6bAiVPAg-ZAAAYAhqXAhBNAABCAhVFAhEDAACSAhMVAhHBAAAuAhJfAABIAhLhAABOAAAoAhOjAABGAhUfAhRBAACIAhThAABOAADOAAAwAhXjAABGAhhVAhafAABIAhgBAhdDAAAKAhfhAABOAAAsAAAgAhpBAhofAhlDAACOAhnhAABOAAAsAAAwAAASAiCVAhtjAABGAh3FAhwBAAAuAh2hAhzDAACGAh1fAABIAADWAACMAiBDAh-BAh7NAACkAh9hAAA0AACMAiAfAABIAAAgAAAiAiEjAABGAiUhAiNDAiIFAACGAiMBAiLfAAAoAAAwAAASAiTFAiSBAiRfAACIAAAwAAAKAAAiAACMAjnNAiYXAABCAjADAibhAABMAitVAieBAACkAimZAihFAACAAijfAABIAiljAABAAAAgAiofAABIAisFAirjAADSAACMAADCAi3ZAiwFAACAAi2fAizBAAB8Ai1jAABAAACCAABYAi_fAi6BAAB8Ai-FAi9jAADSAACMAAASAABYAjChAABMAjWZAjNVAjGfAABIAjMBAjJFAAASAjLjAABAAAAsAAAoAjVBAjUfAjRFAAFGAjTjAABAAAAsAABYAAAKAjmFAjfVAjafAABIAjeBAjdjAABaAACMAAAoAjlBAjkfAjjjAAAgAACMAABYAAAKAAAiAkPZAjqjAABAAkOhAj9FAjuDAACqAj2fAjxBAAFGAjzVAABIAj1XAABOAAAKAj8BAj5VAAASAj7XAABOAACEAAC8AkNDAkGBAkBVAAA0AkDXAABOAkFfAAAoAACEAkIXAABOAkMVAkLfAABIAAAgAAAOAAAGAAAeAk5XAkShAABOAkmDAkdVAkWBAAAKAkYfAABIAkcFAkbjAADcAAAeAADoAklfAkgBAACOAkkFAkjjAADcAAAeAAASAAAcAkwVAkvFAkqfAABIAkuBAktjAABaAAAeAAAoAAAGAk4BAk3FAk2fAk1jAAAgAAAeAAAcAAAGAAAWAAAQAnUPAmjZAloXAk_NAAAQAlTVAlCfAACYAlEhAAE4AlMDAlHFAAAiAlJBAAAKAlLjAABGAAAgAlSBAlPFAAASAlRjAABGAAAsAAAoAlVhAAE4AlfDAlYFAAAiAleBAlbfAAB2AldjAABGAAByAAAyAlnBAlmfAljFAACIAlljAABGAAAsAADKAAAyAmiDAmDVAlyNAltBAAAWAlvhAABMAlxfAACYAAAmAl0fAACYAl8BAl3FAAASAl5hAAEWAl7jAABGAACKAmChAl_FAACGAmBjAABGAAAgAAAmAmZhAmGNAABMAmIFAACGAmYBAmXTAmSJAmNLAAAEAmPfAAAoAmRjAABGAAByAmUfAAAoAmWjAABGAAByAAEwAAAyAmhBAmgfAmdFAACIAmfjAABGAACKAABYAAAyAABeAnTFAm8DAmnNAAAGAm3XAmwBAmrVAAAKAmtfAACIAmvjAABGAAAwAmyjAABGAm2VAm1fAACcAACeAAAyAm5hAACGAm7jAABGAACMAnIBAm_jAABGAnHXAnEVAnDhAAEsAAC6AnGfAACIAAAwAABeAnKjAABGAnSXAnRVAnQfAnPhAABYAAC6AACeAAAyAABeAACQApaNAorXAoAZAnrVAnafAACgAncjAADQAnkFAnfDAAAiAnhBAAASAnjhAABMAAAoAnqBAnnDAAAKAnphAABMAAAsAAAgAntjAADQAn3FAn2BAnxfAADIAnzDAAAiAn1hAABMAADKAAAyAn_fAn-BAn7DAAB8An9hAABMAAAsAAAyAAByAoUVAoTFAoKDAoFBAAAKAoHfAACgAoJjAADSAACeAoMhAABMAoOfAACgAoSBAoRjAAE8AAC6AAAoAACQAoqFAohjAoYDAADSAogBAofTAocfAAAgAoehAABMAADKAAAaAAAyAopfAooBAolDAAB8AonhAABMAAC6AAAyAAAwAACQApZDApCFAovhAABMAo5BAoyfAAB8Ao4VAo1ZAAASAo3jAADSAACMAABYApBfAo-ZAo9VAACyAAAyApAjAADSAACMAAAmApOBApFhAABMApNZApKVApJjAAEQAACKApMfAAB8AABYAACQApYZApRhAABMApXVApWfApVjAAAwAACKAAAmAAAyAACQAABeAq-XAqfZAp6FApfDAAAiAptVApiBAAASApofAplhAABYApnjAAAwAAAeApshAprjAACMAAC8AAAoAp5BAp0fApxhAADCApzjAAAgAAAeAp4jAp3hAACMAADKAADEAAAyAqOjAqFVAqEDAp_BAAAKAqBfAAAwAqDhAACMAADoAAAGAqHhAACMAqNfAqMBAqLDAADWAAAGAAAyAADYAqYfAqXhAqSVAABYAqWBAqVDAAAoAAAGAAAyAAAeAqeVAqdBAqcDAAAKAAAGAAAgAAByAq9DAq8FAqvVAqkBAAAKAqqfAqnhAABYAqpjAADwAAAeAquhAqtjAAAsAACeAADyAq3fAq2BAqzhAAAoAq1jAAAgAAAeAAAyAq7jAq6hAAAsAAAcAAAwAACQAAC2ArkFArjZArSVArDBAAASArLfArKDArHhAACuArJjAAAwAAAeAABeArRDArQhArPjAAAsAACwAAAmAABeAriBArbfAraDArXhAAAoArZjAAAgAAAeAABeArhjArgDArfhAAAsAABYAABeAACEAAAyAAAQAACmAw1bAtiXArpNAABCAsXPArsZAAAYAsCFArvDAACSAr5BAryVAAAuAr4hAr1fAAEAAr3jAAAqAAAwAAA-AsBhAr-VAr9fAABYAABqAsAjAAAqAACUAAA-AsWjAsNVAsGfAABuAsMBAsJDAAAKAsLhAAAqAAA-AABqAsVBAsSDAsRfAAFCAAFAAsUhAAAqAAA-AAASAAA6AtNDAs4FAspBAscZAAAiAseVAAAKAskfAshhAAAoAsjjAAAgAAAeAsohAsnjAAAsAAAwAAAcAsrZAAAiAszVAsyfAsvhAABYAsxjAADwAAAeAABqAs3hAs2jAAAsAACUAAFEAtMhAtDBAs8VAAAKAs-fAAAoAtCZAtBjAACMAAA6AAFAAtLfAtGVAABYAtKZAtJjAACMAAA6AAASAABqAAEmAthhAtgjAtRZAACMAtZVAtYFAtVBAACCAtXfAABYAABqAAAGAtfBAteFAtdfAAAgAAE-AAAGAAAWAADiAAA-AvSZAtlPAAAYAurDAt-NAtzBAtqVAACkAtsFAACAAtyjAtvfAAEoAtxhAAEuAABYAAA6At1FAACAAt9jAt6VAt5fAAAwAABqAt8hAAEuAAC0AAA6AuaFAuNBAuCVAAASAuIfAuFhAAAoAuHjAAAgAAAeAuMhAuLjAAAsAACEAABYAuVVAuUfAuRhAACuAuTjAAAwAAAeAABqAuZhAuYjAAAsAAD-AAC0AukBAujhAuefAAAoAuiVAuhjAADOAAA6AAFUAAEmAuqVAupfAuojAAAwAAA6AABqAAAOAvBNAvAhAu3VAuwfAABsAu0FAuzBAAASAABqAu2jAAEuAAA6Au_BAu8FAu7fAADmAACWAu-jAAEuAAA6AAAKAAA-AvRFAvKBAvJjAvGVAAASAvIfAAAgAACWAADiAvQVAvPfAvOjAAAwAADiAABqAAAKAAAGAwYDAv9FAvsVAvbBAvYNAACkAvaPAAAuAAAQAvjPAvifAvfjAABuAvhhAAD0AACMAABqAvrNAvqfAvnhAABsAvpjAAFKAACMAABqAAAQAv4BAvzfAvwhAAAoAvyjAAAgAACMAv3hAv2jAAAsAAAwAABYAv8hAv7jAAAsAACUAAC0AwRVAwGNAwBBAACkAwFfAwEhAABsAADAAABqAwQPAwPjAwKfAABuAwOBAwNhAAA4AADAAABqAAA6AAAQAwXBAwWfAwVhAAAoAADAAAFAAAASAw0FAwtVAwiPAwdBAAAuAwhfAwgjAABuAADUAABqAwsjAwrNAwqhAwnBAAB0AwpfAABsAABqAAA-AAAQAADUAwzBAwyfAwxjAAAgAADUAACWAAAKAAAiAy3XAx6ZAxZVAxCFAw7DAAAiAw9BAAASAxBfAxAhAABYAAA-AABqAxYjAxPPAxGNAAAQAxIfAAAwAxOBAxLDAAAKAxNhAACMAAA-AABqAxRhAACMAxXDAxUBAAAKAxWfAAAwAABqAAA-AAA6Ax5BAxiFAxdDAAAiAxhfAxghAADCAAA-AABIAxuPAxtjAxmNAAAQAxqDAxpfAADWAABIAxshAACMAAA-AAA6Ax4jAxxhAACMAx3NAx2DAx1fAADWAABIAAA-AAEmAAA6AAAyAy2FAyXDAyKBAx_VAAAKAyFPAyEfAyDjAAAgAABAAABIAyJfAyIjAAAgAABAAABIAyWVAyRPAyQjAyPfAADwAABqAABAAyVfAyUjAADwAABAAABqAAAyAyvVAykPAyjhAygBAydNAAAOAyfjAACCAABAAyifAABYAABqAAA-AyuNAythAyofAABYAysBAyrjAACCAABAAABqAAA-AAC2Ay1BAy0fAyzjAAAgAABAAABIAAAyAACQA0FDAzcFAzRBAzQhAzHPAy-NAAAGAzEZAzBVAAASAzDfAAAoAABIAzGjAAAsAABAAzJjAAAsAzPZAzMVAAASAzOfAAAoAABIAABAAABOAzbVAzahAzXZAzWfAACuAABqAzZjAAAsAABAAABOAAAyA0EZAzxPAzqBAzphAzojAzjNAAAeAzlVAADOAznfAAAoAABIAAA6AABOAzwVAzvfAzujAAAwAAA6AABqAAAyA0DNAz8VAz7jAz4BAz3hAADOAABOAz6fAAAwAABqAAA6A0CBA0BfA0AhAAAoAABOAABIAAAyAACmAACQAABeA9QPA5JNA2EXA0LZAAAQA1TFA0oBA0PDAAAGA0XhA0SjAAAeA0UVAAAOA0WfAADoAAAwA0hbA0glA0bVAAAOA0dfAAE0A0fjAABEAAAwAAA-A0njA0kVAAAOA0mfAAAgAADKAAC6A1AVA0rDAAAGA03fA0ybA0vhAABYA0xlAABIAAA-A00hAABYA02jAACEAAC6A0_hA08bA07lAABOAABqA0-jAAAeAACeAAAoA1SbA1JlA1EjAABEA1GDAAAGA1IhAABOAADOA1RdA1MDAAAGA1QhA1PjAAAeAACUAAA-AAA8AAAyA2DbA1slA1hVA1YjAABEA1afAABIA1gBA1dDAAAKA1fhAABOAAAsAAAgA1jjAABEA1rBA1qfA1nDAACOA1phAABOAAAsAAAwAAASA14VA13jA1wfAACEA12BA1zDAAAKA11hAAAeAAA-AABqAAA6A2CBA2BjA2AfA19DAAC8A1_hAAAeAAA-AAFAAAA6AAASAACQA3wDA2HFAAAGA3HZA2kBA2LVAAAWA2ZbA2SlA2PfAAFMA2RhAAESAABYA2YjA2VfAAC8A2XhAAAeAABYAAA6A2ffA2chAAAoA2ejAAC8AACKA2jhA2ijAAAeAAByAABYA24VA2vfA2ojAAAwA2ulA2rbAABIA2thAAAcAACKAAA6A23jA22lA2zbAABAA21hAAAeAAAmAABqAAAgA3GbA2_lA28hAAESA2-jAABAAACCA3FdA3EhA3DjAAAeAAA6AAC0AAA8AAAyA3fBA3UjA3LhAAAeA3TbA3QVA3PlAAEKAADAA3SfAAC8AABYAACQA3ebA3dhA3clA3ZVAAA0A3bfAAAoAAAwAAA6AACMAACQA3vVA3ubA3pfA3klAABIA3ojA3nhAAAeAADAAAA6A3thA3sjAAAeAAAgAADCAACQAAASA4olA4nbA4KZA3_VA32fAABIA34hAAESA3-BA37FAAASA39jAABAAAAsAAAoA4BhAAESA4JBA4IfA4FFAAFGA4HjAABAAAAsAABYAAAKA4mFA4ZVA4OfAABIA4UBA4RhAAEeA4TjAABaAACMA4YhA4XjAAAeAADWAAAoA4lBA4gfA4dhAADoA4fjAAAgAACMA4khA4jjAAAeAAAwAABYAAAKAAAiAABeA5IhA5DZA44VA4tfAAAcA43dA42bA41BA4yFAAASA40jAAAeAAA6AABqAABeAABWA5CBA5BfA48FAADoA5AdA4_jAAAeAAA6AABWAACWAAAKA5HFA5GjAAAeAADUAAAiAAA-A7rXA7qDA6VFA5qBA5PZAAAiA5XhA5SjAAAsA5UVAAAKA5WfAAAoAAAwA5hjA5aVAAAKA5cfAAAgA5gbA5flAADcAABMAABsA5pbA5kVAAAKA5ofA5nlAACOAABMAAAwAAEuA6AhA5tZAAAiA53VA5wfAABYA5yjAAAsA52bA51lAABOAABqAACeA5_bA56lAABOA5-dA59jAAAsAACUAAA8AAAyA6MVA6LfA6EjAADwA6GZAAAiA6KbA6JlAABIAABMAAEuAADqA6OZAAAiA6UbA6TlA6SjAADcAAFSAABMAAAyA7BBA6shA6jZA6ajAACMA6ilA6dbAABOA6fVAAAKA6hfAAAoAAByAAA6A6rbA6mlAABOA6oVAAAKA6qfAAAoAAFAAACQA64ZA63jA6wfAADWA62lA6zbAABAA61VAAAKAABsAABMAABwA7AbA6_lA68VAAAKA6-fAACOAADkAABMAACQA7ZZA7OjA7FhAACMA7NlA7IbAABAA7MVA7LfAAAwAADqAAAyAABMA7YlA7XhA7SbAABOA7WVA7VfAABYAAAgAAAyAABwAAA6A7pVA7ifA7hbA7elAABIA7ghAABYAABMAACQA7obA7nlA7mhAABOAADqAABqAACQAAASAAAIA9PDA9ObA8lZA8QVA8BlA7yjAABAA76FA71BAAASA73fAABIA75hAACqAADqA78fAABIA8ABA7_hAAA0AABwAAAgA8PhA8IjA8FBAADOA8HfAAAwAABqA8OFA8LBAAASA8NfAACuAABqAAA6AABMA8kBA8flA8YFA8VfAAFGA8XhAACqAABYA8ajAABAA8efA8dhAAAoAABwAAEUA8jfA8ihAAAoAABMAACgAAC4A9NFA86BA8xjA8qhAAAsA8sfAAAgA8wVA8vlAABaAABMAABYA85hA80fAAAoA84VA83lAAA0AADQAAAwAACMA9MVA9HfA9EjA8_TAADGA9BhAAAsA9DlAABIAABMA9GlAABIAADQA9LhA9KjAAAsAAEYAADqAAC4AAEEAABCAAAIBBuFA_5ZA-eDA9VXAAAiA95BA9mjA9ZhAAAsA9fbA9cVAAASA9efAAAgAABYA9lNA9iVAAASA9kfAAAgAABYAABCA9wbA9vlA9qVAAASA9sfAAFGA9uhAACqAABYAABGA94NA9zVAAASA93fA92hAAAoAAAqAABuAABCA-NVA-EjA99fAAAwA9_hAAAsA-DbA-ClAABAAABqAAAmA-MfA-HhAACuA-LbA-KlAABIAABGAAAqAAEaA-dNA-cbA-VlA-ShAACqA-UjAABAAAFOA-bdA-ahA-ZjAAAsAABGAAC0AAA8AAAyAAC4A_OBA-3jA-sXA-jhAACMA-rlA-mbAABAA-oVAAASA-qfAAAgAADKAAA-A-2bA-vlAABAA-1dA-yVAAASA-0fAAAgAACWAABWAABeA_NNA_EXA_DhA-8fAADCA_AbA-_lAABOAABGA_CVAAASAABuAAE2A_MlA_LbA_IVAAASA_KfAAFGAAFIAABeAABGAAAIA_4NA_nXA_chA_TjAACMA_bfA_WVAABYA_abA_ZlAABOAABGAAAyAAEaA_mjA_llA_gbAABAA_kVA_jfAAAwAAAoAAAyAAA-AAE2A_3VA_wfA_rjAAAwA_vlA_ubAABIAABeAABGA_2lA_1bA_0jAABAAAEaAABeAABqAAAKAAAIBBBDBBAbBAXXBAKBA__VAAAKBAFfBACjAAAgBAElAACOAABGBAJjBAIlAADcAACYAAAwBAWVBARfBAOjAADwBAQlAABIAABGBAVjBAUlAADcAABqAAEaAAAUBAvBBAkhBAbjAAAsBAjNBAgVBAflAAA0AABGBAifAAAoAAAwAAAQBAuNBAtjBAqVBAplAABaAAE4BAsfAAAgAABYAACMAAAQBA_VBA-NBA5fBA0lAABIBA4hBA3jAAAsAABGAAE4BA9hBA8jAAAsAAEaAAECAAAQAAAUAAAYBBtXBBsbBBZlBBOVBBHhAABOBBNjBBKBAABaBBMfAABIAAAoAAE2BBYBBBRhAABOBBXNBBWfBBVjAAAgAAE2AABSAAAIAAAUBBrNBBkBBBjjBBefAAAgBBiVBBhhAACCAAA-AACYAABGBBqVBBpfBBohAABYAAA-AABqAAAUAAAIAAAYAABKAAAM"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020
#print axioms checked_021

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2969
