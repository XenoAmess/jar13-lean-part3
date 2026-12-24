module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1856, 1856, 1952, 1952, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 136, 144, 257, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [65], [66], [257], [258], [260], [513], [516], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨198, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨165, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨3269, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨6150, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨12614, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨9539, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨209216, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨164000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨176451, ⟨[(0,6), (1,6), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199840, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨5125, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨168960, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨176416, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3238, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨98470, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217408, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨305318, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨8728, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209472, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨24600, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨295200, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10630, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨304128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨305155, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨403462, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨20864, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨10816, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨305248, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨163942, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨170080, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨307360, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨104608, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5315, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨328070, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨333187, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨201731, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨98400, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨334208, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨3075, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨9504, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108832, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨5280, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨298304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨209187, ⟨[(0,6), (1,6), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨12581, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨201824, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨17696, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨398624, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨305349, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨217379, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨327971, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨20773, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨393509, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨10531, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨300416, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨196709, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨207141, ⟨[(0,6), (2,6), (0,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨164035, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨173440, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨334117, ⟨[(0,6), (2,6), (0,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨207232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨10787, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨300358, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨196771, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295235, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨6307, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨393542, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨173382, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨166918, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12928, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨340160, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨340131, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339974, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨104453, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨402534, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨5222, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨108933, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨117125, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨295301, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨398659, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨402437, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨103430, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨403648, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨103616, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨403557, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨107840, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨403619, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨402592, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110886, ⟨[(1,6), (2,6), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨402627, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨98501, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨396582, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨110917, ⟨[(0,6), (2,6), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨396613, ⟨[(0,6), (2,6), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨9605, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨167104, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12837, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨307205, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨9760, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨336899, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨333094, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨174374, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨9861, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨337093, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨169987, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨337062, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨399680, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨301381, ⟨[(0,6), (2,6), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨6245, ⟨[(0,6), (2,6), (0,8), (1,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨206211, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨107910, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨399651, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨331040, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨17797, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨199685, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨307302, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨331141, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨206149, ⟨[(0,6), (2,6), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨307395, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨336992, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301443, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨298374, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨174467, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨340069, ⟨[(0,6), (2,6), (0,8), (1,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgEbAKBRADoZAAFPAAAUABnLAAwNAAJVAABuAALXAAAQAAdhAAOjAAAaAAWBAARFAAB4AATDAAACAAVfAABoAACoAAYfAABoAAcDAAbFAAASAAAoAABsAAnBAAgFAAB4AAmfAAjDAAACAAljAAAqAABeAAAiAAvfAAqjAAAqAAuDAAtFAAASAAEEAABsAAAiAAyVAABuABEBAA1FAAB4ABDDAA4XAACKAA-hAA7jAAB2AA9fAAAYAADeABCfABBjAAAqAABGAAAiAAAEABQfABHjAAAqABPhABKXAABwABODABNFAADQAAAKAABsAABGABgjABZXABUhAABaABYDABXFAAAOAADUAAAYABfDABeFABdhAABeAAAiAAAKAABsABmFABlDABkXAAAOAADeAACSAAAoACpNACGjABrhAAAaABtXAAAQAB3DABwFAAASAB2BABzVAAAWAB1fAAAeAAAiAAAGAB_VAB6fAAAmAB-BAB9FAAAkAAAuAAAYACFBACEFACDfAAAoAAAiAAAsAABsACIXAAAQACYFACXfACMDAAASACSBACPVAAAkACRhAADYAAAgACWVACVhAADKAACeAABsAAAcACofAChVACchAADKACgBACfDAAAWAABeAAAGACnhACmBAClDAAAYAAAsAAAGAAAgAAAcADRjADAFAC1BACuVAAAkAC0XACxfAAAoACzhAABaAABoAAAIAC_DAC4XAAAOAC6hAABeAC-VAC9fAAAmAABoAAAIAAACADQBADPDADIVADFfAAAmADHhAABmAABoADOXADLfAADwADNhAABaAABoAAAIAAAEAAAGADnfADmhADdBADWDAAAYADcFADZVAAAkADbXAACyAAAIAAAEADlDADkFADhVAADCADjXAAAOAAAIAAAGAAACAABGAAAcAGoVAE5XADsLAABuADuNAAAQAEUPAEBBADyFAADcAD6fAD1DAABsAD3hAAAiAD5jAACUAABeAEAhAD9DAABsAD_jAACYAABSAABoAELfAEEhAAAiAEGjAACUAEKDAEJFAABAAACOAAACAEThAEOjAACYAESDAERFAABAAAAoAAACAABoAEofAEfBAEYDAABsAEahAAAiAEeFAEdjAAAoAABGAAAEAEhhAAAiAEnDAEmFAEljAACoAABGAAAGAAACAE4hAExBAEsDAABsAEwFAEvjAAEEAAAcAAAEAE3DAE2FAE1jAABeAAAcAAAGAAACAABoAE7LAABuAGBPAFcFAE_BAADcAFPjAFIDAFDNAAAEAFFfAACUAFHhAABeAABoAFKfAACUAFONAFNhAABGAAAYAAACAFXfAFWhAFTDAAD8AFVNAADKAAACAABaAFbDAFaNAAAEAABUAADwAFwjAFnNAFgfAACUAFihAABGAFmBAFlDAAAWAAAOAACyAFpfAACUAFvBAFuDAFthAAD6AABoAAAOAAD4AGAhAF5NAF0fAADKAF4BAF3DAAAWAAAOAAAoAF_fAF-BAF9DAAAYAAAOAAD4AABUAABaAGnNAGWfAGNBAGGDAAAWAGIhAADKAGMFAGLjAAAoAABaAAAOAGPhAADKAGVDAGUFAGTjAACmAABaAAAGAACiAGmhAGfBAGaDAAAWAGeFAGdjAAEKAAAcAAAOAGlDAGkFAGjjAABeAAAcAAAGAACiAABcAAAMAIYXAGrNAAAQAHxLAHMBAGvDAACKAG_fAG4FAGzPAAAGAG1hAABwAG3jAAAoAABGAG6hAABwAG-PAG9jAAAcAABeAAAEAHHhAHGjAHDFAACQAHFPAACYAAAEAAAmAHLFAHKPAAAGAADGAADCAHgfAHXPAHQhAABwAHSjAAAcAHWDAHVFAABAAAAkAABmAHZhAABwAHfDAHeFAHdjAADqAABGAAAkAABgAHwjAHpPAHkhAACYAHoDAHnFAABAAAAkAAAYAHvhAHuDAHtFAABeAAAkAABgAADGAAAmAIXPAIGhAH9FAH2DAABAAH8BAH5fAAC4AH7jAACYAAAmAAACAH_jAACYAIFBAIEDAIDfAAAYAAAmAAC2AAAkAIWjAIPDAIKFAABAAIOBAINfAAEUAABoAAAkAIVBAIUFAITfAAAoAABoAAC2AAACAAB6AAByAJYLAJBfAIwBAIlDAIeNAAACAIkPAIhhAAAYAIjjAAAcAABaAAAMAIvFAIoPAAAGAIqjAAAoAIuNAIthAABoAABaAAAMAAAOAJADAI_FAI4NAI1hAABoAI3jAABSAABaAI-PAI7hAAAuAI9jAAAcAABaAAAMAAAkAABsAJXhAJWjAJRBAJKDAJHNAAACAJJPAACeAAAMAJQFAJNNAACOAJPPAAAGAAAMAAAOAJVDAJUFAABeAAAkAABsAAAmAAAiAKANAJ_PAJuhAJlDAJeFAAAEAJgjAABGAJkBAJjfAAAYAAAmAAAkAJnjAABGAJtBAJsFAJrfAADUAAAmAAAOAABsAJ-jAJ3DAJyFAAAEAJ2BAJ1fAACSAAAiAAAkAJ9BAJ8FAJ7fAAAoAAAiAAAOAABsAABaAAByAAAIAU3lAOQZALPVAKGjAAA8AKsPAKJLAAByAKbNAKMhAACsAKSBAKPFAAAkAKRDAABgAABeAKUTAACqAKWfAABCAKaDAKZFAAAEAAAoAAAYAKdfAABCAKlBAKgFAAAkAKkDAKjhAADmAABoAABSAKrhAKqDAKpFAACwAAAoAAACAABoAKufAABCALOLAK_NAK4BAKzFAAAkAK1DAAACAK3hAAEOAABeAK6hAAEOAK-FAK9DAAC2AAAYAAAoALHBALCFAAAkALGDALFhAADmAABGAAAEALNhALMDALLFAACwAAAoAACSAABGAAAcAMfXALShAABYAL4NALVPAAAMALnLALeBALZFAAD4ALbDAAACALdjAAA8AABeALgfAABQALmDALjFAAAOALljAAA8AAAoAAAYALpjAAA8ALxFALsDAAAOALwBALvfAADiAAAcAACeAL3BAL2DAL1fAABEAAAcAABeAAAGAMMDAL7jAAA8AMLPAMELAL_BAACiAMBFAAAOAMDfAABWAAAoAMGFAAAOAMKBAMJfAABEAABoAACOAABGAMOjAAA8AMePAMXLAMWFAMTBAAAGAMVfAABWAAAYAABeAMdBAMcFAMbfAADiAABoAABeAAACAABGANlLAM0PAMjfAABWAMzhAMsBAMnFAAAGAMpjAAA8AMrDAACuAACoAMujAAA8AMyDAMxFAACwAAAoAABsAAAiANQBAM_FAM4fAADiAM-hAM7NAAEWAM9jAAA8AADeAAAiANBjAAA8ANJDANENAAACANIfANHhAAAYAABGAADeANPNANOfANNhAABoAABeAACoAAAEANcFANbDANUhAACwANafANXNAAEGANZjAAA8AABGAAAiAABsANejAAA8ANkfANjNANihAABoAAEEAAAKAAAoAN7PAN6NANphAACsAN5fANyBANtDAAEMANvFAADiANxjAAA8AABeAN4DAN1FAAAEAN3jAAA8AAEEAABsAAAiAAAIAN9jAAA8AOHFAOGhAOFfAOCBAADiAOEDAACwAABsAAAcAAAgAOPBAOOfAONDAOMhAAAYAAAgAAAsAAAcAAAGARWVAPnXAO8LAOVNAAAIAOpPAOYjAADOAOahAABYAOiDAOdBAABsAOfFAAAsAOhfAABCAAAoAOoFAOlBAAAGAOnfAABCAAAYAABeAOrhAABYAO7jAO0DAOvBAABsAOxFAABIAOzfAABCAADUAO6FAO3BAADAAO5fAABCAAAYAAAEAABGAPSBAO_fAABCAPBhAABYAPRNAPKPAPFFAAAKAPHDAABsAPJjAADEAABeAPMDAABsAPQFAPPjAADAAAAcAAAuAABoAPUfAABCAPWhAABYAPmNAPfPAPeDAPbFAAAEAPdjAADEAAAoAAAYAPlFAPkDAPjjAABIAAAcAAAYAAAGAABoAQtPAP8LAPrjAADOAP7hAP0FAPvBAAAGAPxDAADyAPzfAABCAADwAP2fAABCAP6BAP5DAADmAAAOAAAoAABaAQSBAQHFAQAjAADAAQGhAQDNAADuAQFfAABCAABUAABaAQRDAQKhAADmAQQjAQNNAADSAQPfAABCAABoAABaAAAOAQkFAQVfAABCAQdDAQYNAAAEAQchAQbjAABeAABUAABoAQjhAQiNAQhjAABGAADwAAACAAAYAQmfAABCAQsjAQrNAQqhAABGAACyAAD4AAAoARDLARCNAQxhAAEOARBjAQ6FAQ1BAADAAQ3DAAC0AQ5fAABCAAAYAQ8fAABCARABAQ_DAAACAAAOAACyAABaAAAMARFfAABCARVhAROBARNjARKDAADmARMFAADAAAAOAAAcARUFARTDARSjAABeAAAcAACiAAAGAABcATKXASfLARsNARbfAABQARrjARkBARfDAAACARhFAADIARjhAABYAADCARqFARnDAABIARphAABYAAAYAAAkAAAmASMPAR9BAR0DARxjAADMARzfAABEAAAmAR2FAAAGAR4hAABYAR8jAR7fAAAcAADCAABeASLFASAhAABYASGjASDDAABIASFfAAAcAAAYASKDASJfAAA0AAAmAABmAAAkASOhAABYASejASZBASUDASTfAABEAADGASYFASXfAAAoAADGAAAEASdFAScDAABIAABgAAAkAABGATJPAS2NASjjAADEAStFASsfASnBAACAASpDAAAEASrhAABYAABmAAAmAS1BAS0fASxDAABEASzhAABYAABeAAAmAAAkAS4hAABYATIjATBDAS8FAABIATABAS_fAABEAABoAAAkATHBATGFATFfAAAoAABoAAC2AAACAAB6AAByAUQLATzBATifATXPATQjAAAcATWhATTDAAAYATVFAAAGAAAOAABaAThNATaDAAACATgFATdhAABoATfjAAAoAABaAAAOAAAMATyhATxjATqPATnDAACeATpFAAAGAAAOATwNATtDAAACATvFAACOAAAOAAAMAAAmAAAiAUPFAUODAUBPAT8hAT5fAAAuAT7jAABeAAAmAUAjAT_fAAAcAAAiAABaAUNNAUIfAUFhAABoAUHjAABSAABaAUMhAULjAABeAAAmAAAiAAAMAABsAAAkAU2PAU1NAUmFAUdjAUWDAAAEAUcBAUZfAAAoAUbhAABGAAAiAABsAUfDAAAEAUlBAUkfAUjhAADUAABaAAAmAABsAU0BAUzDAUufAUrhAAAYAUtjAACSAABaAUyhAUxjAABGAAAmAAAiAAAOAAAkAAAIAAByAb7LAYsPAWxNAVkZAU9VAAByAU_XAAAMAVRBAVCFAAAGAVKhAVFjAABGAVHDAAACAVJfAABoAACoAVMDAAACAVQfAVPjAAAcAABeAAAiAVbhAVUjAABGAVaDAVXFAAAEAVZfAABoAAAoAABsAVjDAVeFAAAEAVifAVhjAAAcAAEEAAAiAABsAWEFAVnBAAAGAVpDAAAEAV3VAVsXAAAIAVyfAVvhAABoAVxjAAAcAABaAV2hAV1jAABGAADwAAAYAV9fAV6hAABoAV8jAAAcAABmAWDXAWChAWBjAABGAAAmAAAYAABsAWajAWRXAWIVAAAIAWQBAWLDAAACAWNfAAAcAWPhAABGAADCAAAkAWZDAWUBAAACAWWfAAAcAWYhAABGAACyAAAOAWmXAWdVAAAIAWlBAWgDAAACAWkfAWjhAABoAABeAAAmAAAkAWwDAWpBAAACAWvVAWufAWthAABoAABaAAAoAAAkAAAOAXfZAW0VAAByAXKXAXJhAXADAW5BAACiAW7FAAAOAW9fAABcAW_jAABaAAAoAXCfAABcAXIBAXFFAAAGAXHjAABaAACkAACgAAAyAXefAXVBAXOFAAAGAXUhAXRDAAAYAXTjAAAcAACkAAAyAXXjAAAcAXdFAXcDAXbhAAAuAAAyAABsAADaAAB0AYDjAXifAAAcAX0BAXtVAXmFAAAGAXshAXpDAACeAXrXAAAgAAAOAAAyAXzhAXwDAACeAXyFAAAGAACcAAAyAYCDAX9VAX8hAX5FAABeAX7XAAAgAAD2AAAyAYBFAYAhAABeAAAyAAAkAACgAYrXAYYVAYPDAYIBAABsAYOhAYLFAAAsAYNfAAAiAAAoAAAyAYXhAYWFAYTBAAAGAYVfAAAiAACgAACkAAAyAYiBAYbFAAAGAYhDAYghAYffAAAYAAAmAAAyAACkAYqDAYpFAYohAYnfAAAuAAAmAAAyAAAkAAC-AAD0AaiNAZ1ZAZ0jAZDhAYyVAAB6AY0XAABaAY8BAY3FAACOAY5DAAACAY7fAABoAAESAZCDAY_FAABeAZBfAABoAAC8AABsAZdFAZMXAZHBAAD4AZJDAAAOAZLfAABUAAAYAZUVAZPBAAAkAZRDAAC2AZTfAAAmAAAYAZYBAZXfAAAoAAAiAZcDAZbfAABSAAAiAABsAZnXAZmDAZhBAAACAZjVAAAIAZlfAABUAAC8AABiAZvVAZqfAAAmAZuBAZtDAAACAABiAAC8AZzBAZyDAAACAABiAAEIAABMAaNXAZ4VAAAIAaMfAaDBAZ8DAAACAZ-hAABoAaCFAaBjAAAoAABMAABiAaLFAaGhAABoAaKDAaJjAABSAABMAABkAAAkAACMAahhAaQfAABoAagVAaZBAaUDAAACAaYFAaXjAACOAABMAAAOAafDAaeFAadjAABeAABMAAC8AAEQAACMAABqAbOZAa5FAa4jAa3hAauBAapVAAAkAarXAABaAatfAAAoAAB0AawDAABeAa0VAazfAAAmAACgAa2XAABaAABsAAAyAABMAbNjAbMhAbDVAa-fAAAmAbCBAbBDAABmAAAEAAC8AbFXAABaAbLBAbKDAbJfAAAYAAB0AAAEAAAKAAAyAABMAb6XAblVAbkhAbbDAbUBAABsAbWfAAAiAbaFAbZjAABeAABMAAC8AbjFAbefAAAiAbiBAbhjAAEEAABMAACgAAAEAAAyAbxDAbwhAbvfAbqBAAAYAbuFAbtjAABeAABMAAAkAACMAAAyAb5BAb4FAb3jAb2fAAAoAACMAABMAAAEAABgAAAMAe9PAduNAcnZAcAXAAAMAcUVAcTfAcEhAADGAcMBAcHFAAAkAcJDAABgAcLjAAAmAABeAcSDAcPFAAAEAcRjAAAmAACIAACEAAA-AcmhAcXjAABGAcfFAcaDAAAEAceBAcdfAADUAAA-AABsAclBAckDAcjfAAAYAAA-AADWAACIAAEAAdbVAdGBAc1XAc0fActFAAAKAcvDAABsAcxhAAAiAczjAADeAABeAAA-Ac9FAc8fAc5hAADUAc7jAAAoAABaAAA-AdFDAdEfAdBhAAAYAdDjAACSAABaAAA-AAAOAdSFAdJDAAAEAdRhAdOXAdNfAAAiAAA-AdQjAABGAAD-AACEAdajAdVhAABGAdZXAdYfAADeAAA-AACWAACIAdtjAdehAABGAdmFAdlfAdiBAAAoAdkDAAAEAACEAAA-AdsBAdrDAdqfAACSAAA-AADoAAAkAAB-Ae8hAeVVAeUfAeDBAd6FAd1ZAAAkAd3XAAAiAd5jAAAoAAD0Ad8DAAAYAd-XAAAiAeCZAeBjAAAmAACkAAAOAeLZAeGjAAAmAeKDAeJFAADCAACIAAACAeNXAAAiAeTFAeSDAeRjAABeAAD0AAACAAD4AAA-AerZAeqXAehDAeaFAAAOAegfAedBAAAYAefjAABaAACIAAA-AepBAeofAelFAACyAenjAABaAACkAAA-AAACAAAIAe7jAe0FAezfAewBAAAoAeyDAABeAAACAAA-Ae6BAe5DAe4fAAAYAAA-AAC2AAAkAAB-AAAyAgDjAfgZAfffAfCVAAAmAfQXAfFhAABaAfLBAfIDAADwAfKFAAAoAABiAfPDAfOFAAAOAAAGAACEAfYBAfXhAfUDAAAYAfWFAAAoAAAsAAEAAfeFAfdhAfcDAABeAABsAAEAAAAGAAA-AgCVAfzXAfyfAfrBAfmhAAAiAfoDAABsAfqFAAAoAABiAfxFAfuDAACoAfwhAAAiAACEAAAGAAA-AgBhAf8BAf7fAf4DAAAYAf6FAAAoAAAOAAA-AgAFAf_DAABeAACiAAAGAABqAAByAABMA2IRArTlAkQLAhPPAgKjAABMAguZAgNVAAByAgdXAgQhAABqAgWBAgTFAAAGAgVDAACiAABeAgYfAAA-AgcDAgbFAAAOAAAoAAAYAgffAAA-AgnBAgiFAAAGAgmDAglhAACEAAAiAACoAgthAgsDAgrFAABiAAAoAABsAAAiAgwfAAA-AhOVAhBXAg6BAg1FAAAGAg3hAAEAAg5DAABsAABeAg8hAAEAAhADAg_FAAAsAAAoAAAYAhNhAhIBAhFDAACEAhHFAAAGAAAOAhMDAhLFAABiAAAoAADwAABaAAAmAifNAhShAAAyAh6VAhlZAhWjAAB-AheFAhZBAAAkAhbDAAC2AhdfAAA-AAAYAhgfAAA-AhkBAhjDAAACAABeAAAoAhnXAAAIAhxDAhqBAAACAhsfAAA-AhwFAhvjAACkAABaAACyAh5FAh0fAAA-Ah4BAh3jAACIAABaAAAYAAAOAh8fAAA-AiOBAiHZAiGXAiBFAAD4AiDDAAACAiFjAAD0AABeAAAiAiNjAiKDAAACAiMFAACIAADCAAAmAiYFAiXDAiWXAiTZAAAOAiVjAACkAAAmAAAiAAAYAieZAidXAicjAAD0AAAoAAAiAAAkAjnZAi0VAijjAAB-AizhAisFAinBAAAkAipDAADoAirfAAA-AACSAiufAAA-AiyBAixDAACEAAAEAAAoAABGAjKBAi_FAi4jAACIAi-hAi7XAACWAi9fAAA-AADeAABGAjJDAjChAACEAjGXAjFjAAD-AABGAjIfAAA-AAAiAAAEAjcXAjVFAjODAAAOAjQfAAA-AjUhAjTjAABaAACSAAAYAjXfAAA-AjbhAjajAABaAAAoAADUAjefAAA-AjmFAjlDAjkhAjjjAABeAADeAAAiAABsAAAKAkPXAj8VAjrhAAEAAj7jAj0FAjvBAACIAjxDAADWAjzfAAA-AAAYAj6DAj3BAABsAj5fAAA-AADUAAAEAABGAj-fAAA-AkOhAkHBAkCDAACEAkGFAkFjAACIAAAmAAAEAkNFAkMDAkLjAABeAAAmAABgAAAkAADGAAAMAngPAlrNAlAZAkVXAAAMAkrVAkgDAkZBAABgAkbFAAAEAkdjAABMAkffAACMAAAoAkihAAAyAkkfAACMAkqBAknFAAAkAkpjAABMAABeAAAYAkthAAAyAk3DAkwFAAAEAk2fAkzBAACgAk1jAABMAAEEAAAiAk_BAk-fAk7FAAC8Ak9jAABMAABeAAAiAABsAlWFAlDjAABMAlFhAAAyAlPVAlOXAlJBAAAKAlLDAAAEAlNfAAB0AAAYAABaAlVfAlSBAAC8AlUDAAAEAABmAAAmAlYjAABMAlahAAAyAlkBAljDAlgVAlfXAABsAABaAlifAACgAAAmAABeAlqVAlpXAlofAAB0AAAoAABaAAAkAmZZAmCXAlvhAABqAmBfAlyVAACMAl6BAl1DAAEQAl3FAAC8Al5jAABMAABeAmADAl9FAAAOAl_jAABMAACOAAACAABoAmYVAmFfAACMAmPBAmIFAAAkAmOhAmLDAABkAmNjAABMAABSAABoAmXDAmWhAmTFAABiAmVjAABMAAAoAABoAAACAAAIAmbjAABMAnNhAm0FAmrXAmkVAmhBAAEIAmjDAABiAAACAmqfAmnBAAC8AmpDAABiAAACAAAmAmtDAABiAmzBAmyVAmxfAAC8AABUAAAIAAACAnGXAm_VAm8BAm5DAABsAm7fAAAiAABSAm-fAAAiAAAoAnFBAnEDAnDfAAAYAAAmAAC2AAAkAnMBAnLDAnKfAAAYAABUAAAOAAD4AnfVAneXAnXBAnSDAABsAnWFAnVfAAC8AABoAABeAndFAncDAnbfAAESAABoAAACAACOAABaAAB6ApcNAovZAoMjAnlXAAD0An5VAnwBAnpDAAC-AnrFAAAkAnthAAAyAnvfAAAmAAAuAn4FAnzDAACkAn1hAAAyAn3fAAAmAAAYAAAGAoDDAn8hAAAyAn-FAACkAoCBAoBfAACgAAAiAAAGAoLBAoGhAAAyAoKFAoJfAAAoAAAiAAAsAABsAoufAodBAoQDAACgAoWVAoTFAAAkAoVhAAAyAABeAoYhAAAyAocFAobXAAD2AAAgAABeAolVAoghAAAyAokDAojFAACcAAAGAACeAotFAoohAAAyAosDAorXAAAOAAAgAACeAAAGAAAcApbVApGXAozfAAB0Ao9BAo8jAo3FAADaAo5DAABsAo7hAAAyAAAuAAAcApFFApAhAAAyApEDApDjAACkAAAcAAAYAAAGApIhAAAyApSDApRfApMBAACgApQFApPjAACkAABaAAAGAABcApaBApZFApYfApXjAAAoAABaAABcAAAOAACiAAByAqqZAqLFAp2jAprXApiDAAAOApqBAplVAAAkApnfAAAoApphAABaAABoAAACAp1VApuBAAAkAp0DApxfAAAmApzhAABeAABoAAACAAAIAqAXAp5DAAAOAp_BAp-fAp9hAACyAABGAAAcAAACAqKVAqDBAAAkAqJDAqIfAqHhAADCAABGAAAcAAACAAAIAqpBAqoDAqbVAqWfAqRXAABsAqThAAAYAqVjAAAmAABGAqahAqZjAABmAAAcAABoAqnXAqifAqfhAAAYAqhjAADwAABGAqmhAqljAABaAAAcAABoAAAIAAAEAAAGArSVArRXArABAq3hAqwDAABsAq2FAqzfAAAiAq1jAAEEAAAcAAAEAq_jAq6DAABsAq-FAq9fAAAoAABoAAAEAABGArQFArJhArIDArFfAAAiArHjAABeAAAcAAACArPjArODArNfAACoAABoAAACAABGAAAGAAAMAAByAx7ZAu2VAtDXAr-LArZPAAByArbNAAAIArrFAreBAAAkArgDAAAOArmfArjhAAAiArljAAAmAABGArqhArpjAABaAACSAAAYAr1jAr0DArvBAABsArxfAAAmArzhAABaAADUAAAEAr9DAr4BAABsAr8fAr7hAAAiAABGAAAoAAAEAscBAsBFAAAkAsDDAABsAsRPAsGNAAAMAsMfAsJhAAAiAsLjAAAmAABeAsQhAsPjAABaAABSAABoAsXhAsUjAABaAsWfAAAiAAAcAsbfAsajAAAmAABeAAAuAsufAsfhAAAiAshjAAAmAspPAskNAAAMAsoDAsnFAAAOAACOAAACAstDAssFAAAOAAAGAACeAs6PAsxNAAAMAs5DAs0FAAAOAs4hAs3jAABaAAAoAABoAAACAtCjAs9hAABaAtBDAtAFAAAOAAAGAAAYAAAcAtvLAtGPAAByAtaNAtZhAtKjAAB6AtSDAtNBAAACAtPFAAC2AtRfAABoAAAoAtYFAtVBAAAkAtXfAABoAABEAABIAABYAtujAtlFAteBAAAkAtgfAAAmAtkDAtjhAABeAABYAABEAtnfAAAmAttBAtsDAtrhAABmAABYAAAEAACAAADEAujNAuEPAuDhAt0jAABGAt6BAt3FAAAkAt5DAABgAABIAuADAt9FAAAEAt_fAADGAAAoAuCfAADGAABEAABYAuUBAuHFAAAkAuThAuOjAuLDAABmAuNfAAAmAAA0AuSDAuRfAAAYAAAcAABIAABYAueDAudFAuchAuZjAABeAubfAADCAAAcAABYAAAGAuijAuhfAAAmAABEAADMAu1fAumjAAAmAuuBAupFAAAkAutDAushAAAYAABYAABIAu0DAuzFAuyhAADCAABYAADIAAACAABQAwmXAvhPAvMLAvLfAu8hAABcAvEBAu_FAAAGAvBDAACiAvDjAAAcAABeAvGjAAAcAvKDAvJFAAAOAADAAADmAABCAvONAAAMAvghAvRjAABaAvZFAvYfAvVBAACyAvXDAAAOAAACAABCAvfBAveDAvdfAAAYAABCAAC0AADAAAEOAwTLAv-BAvtFAvsfAvnjAAAoAvpNAAD4AvrhAACyAABGAABCAv9fAv2DAvxhAAAYAvzNAAACAv1jAADwAABGAv8NAv5hAABoAv7jAABUAABeAAAEAABCAwKFAwBDAAAOAwJhAwEjAABaAwINAwHfAABoAABCAADSAADmAwSjAwNhAABaAwRNAwQfAABUAABCAADuAADAAwljAwWhAABaAweFAwdfAwaBAAAoAwcDAAAOAADmAABCAwkBAwjDAwifAADwAABCAADyAAAGAADOAxSLAw9BAw8fAw7hAwsNAABoAw0PAwvFAAAGAwxDAAAYAwzjAAAcAABIAw2DAAAYAw6FAw5jAAAoAADEAAAEAABYAABCAxRfAxQhAxBNAABoAxJPAxIDAxFFAAAuAxHjAAAcAADAAABsAxPFAxODAxNjAABeAADEAABsAAAKAABYAABCAx6NAxnPAxmhAxXjAABGAxfDAxaFAAAEAxeBAxdfAAAYAABCAADAAxlBAxkFAxjfAADUAABCAABIAABsAABYAx5jAx4hAxxDAxsFAABeAxwBAxvfAAAYAABCAAAGAx3BAx2FAx1fAAAoAABCAAAsAABsAABYAADOAAAIA09VAzuXAypLAyUPAyTjAyKFAyDBAAAGAyFfAAAcAyHDAAAsAyJhAAAgAAAYAyMhAAAgAyOfAAAcAySBAyRDAABsAACwAADiAAA8AyWNAAAIAyohAyZfAAAiAyhBAycDAABsAygFAyfjAAEEAAA8AAAEAynDAymFAyljAABeAAA8AADiAAEMAACsAzbPAzABAy1FAy0jAyvfAAAoAyxNAAAKAyzhAAEEAABoAAA8Ay3DAABsAy_hAy6fAAAiAy-NAy9jAABGAAA8AAEGAACwAzSFAzRjAzKDAzFNAAAEAzHfAACoAzJhAABeAABoAzQNAzNfAADeAzPhAABGAAAYAAACAAA8AzafAzVhAAAiAzZNAzYjAADeAAA8AAEWAADiAztfAzehAAAiAzmBAzljAziDAABsAzkFAAAoAACwAAA8AzsFAzrjAzqDAACoAACuAAA8AAAGAABWA08hA0XNA0EDA0DjAz0PAABGAz8LAz3BAAACAz5FAABeAz7fAABoAADiAz-FAABeA0CBA0BfAAAYAABWAAAGAAA8A0WjA0HPAABGA0PLA0OFA0LBAACOA0NfAABoAABEAAAOA0VBA0UFA0TfAAAoAABWAAAOAACiAAA8A07PA0qLA0pjA0iFA0dBAAAGA0fDAABeA0hfAAAcAABEA0oDA0lBAACeA0nfAAAcAADiAAAOAAA8A00BA0zfA0uDAAAYA0yFA0xjAAAoAAA8AAAOAABQA06FA05DA04jAABeAAA8AAACAAD4AAAMAABYA2HjA1iPA1hfA1CLAAAcA1SNA1LBA1GhAABGA1IDAACSA1KFAAAoAACwA1RFA1ODAAAEA1QhAABGAADmAAAkA1aBA1ZhA1WFAAAoA1YDAAAYAAC2AAEOA1gFA1fDA1ehAABeAAEOAAACAAAkAABCA2GLA11NA10fA1tBA1ohAABoA1qDAAACA1sFAAAoAACwA1zFA1wDAABSA1yhAABoAADmAAAkAABCA2FhA2ABA1_TA1-fA17DAAAYA19FAAAoAAAEAABCAACqA2EFA2DDAABeAABgAAAkAACsAAByAAA8A8iZA5jVA30XA21LA2ONAAAIA2QPAAByA2ihA2TjAABaA2bDA2WBAABsA2YFAAAOA2afAAAiAAAoA2hFA2eBAAAkA2gfAAAiAACSAAAEA2sDA2rjA2mBAABsA2oFAAAOA2qfAAAmAADUAABGA20FA2zjA2wBAAAkA2yfAAAmAAAYAABGAAAEA3NfA24hAAAiA26jAAAmA3ABA29DAABsA2_FAAAkAABeA3IDA3DFAAAOA3HNA3GPAAAMAAAGAACOA3MNA3LPAAAMAACeAAACA3fBA3QDAABsA3SFAAAkA3aNA3VPAAAMA3ZhA3YjAABaAAAcAAAuA3ehA3djAABaAABSAABoA3rDA3iFAAAOA3qPA3pjA3mNAAAMA3ohAABaAABoAAAoAAAGA3zNA3uPAAAMA3yhA3xjAABaAAAcAAAYAAACA5iNA4dLA34PAAByA4KhA37jAAB6A4DDA3-BAAACA4AFAAC2A4CfAABoAAAoA4JFA4GBAAAkA4IfAABoAAEUAABAA4UFA4TjA4OBAAAkA4QDAAC2A4SfAAAmAAAYAACYA4cDA4XBAAACA4bfA4ajAAAmAACYAAC4AABAA5DBA4wfA4hjAAAmA4pPA4khAADGA4mDAABgA4oFAAAkAABeA4vhA4sDAAAYA4uFAAAkAABAAACYA46PA45hA40DAABgA42FAAAkA44jAABGAADqAABwA5ChA5BjA4-DAABmA5AFAAAkAABAAAAcAABwA5hDA5SfA5LhA5IFAADCA5KPAADGAAAGA5NjAAAmA5RFA5QPAAAEAACYAACQA5aFA5ZhA5WPAAAEA5YjAABeAAAcAABwA5gPA5fhA5ejAABGAAAoAABwAAAGAACKAAAQA7TXA7SLA6NPA5oNAAAMA56fA5rhAABcA5zBA5uDAACiA5wFAAAGA5yjAAAcAABeA55DA52FAAAOA54jAAAcAAEKAAAWA6EBA6DhA5-DAACiA6AFAAAGA6CjAABaAACmAADKA6MDA6LhA6IFAAAOA6KjAABaAAAoAADKAAAWA6zFA6gjA6RhAABaA6ZNA6UfAABUA6WBAAD4A6YDAAAOAAAYA6ffA6cBAAAoA6eDAAAOAAAWAADKA6qNA6pfA6kBAAD4A6mDAAAOA6ohAABoAAD6AACUA6yfA6xhA6uBAACyA6wDAAAOAAAWAABGAACUA7RBA7CjA67fA64DAADwA66NAABUAAAEA69hAABaA7BDA7ANAAACAADKAAD8A7KDA7JfA7GNAAACA7IhAAAYAABGAACUA7QNA7PfA7OhAABoAABeAACUAAAEAADcAABuA8hLA8gNA77PA7ofA7ZhAABoA7hBA7cDAAACA7eFAAAGA7gjAAAcAABeA7nDA7kFAAAEA7mjAAAcAAEEAABsA7yBA7xhA7sDAAACA7uFAAAGA7wjAABGAACoAAAiA76DA75hA72FAAAEA74jAABGAAAoAAAiAABsA8PBA8GfA7_hAABoA8FjA8CDAAACA8EFAAAoAABAAACYA8OhA8NjA8KDAAACA8MFAACOAABAAACUAAAiA8fFA8YfA8ThAABoA8XDA8WjAABSAACYAABsA8eDA8dhA8cjAABeAACUAAAiAABsAADcAAAQAABuBAGPA-lLA9kNA89jA8ofAAAcA8qhAABGA80BA8tDAAACA8vFAAAGA8zVA8yXAAAIAAAOAADCA88DA83FAAAEA87VA86XAAAIAACyAAAkAAAYA9PFA9ABAAAGA9CDAAAEA9KVA9FXAAAIA9JfA9IhAABoAABaAADwA9OfA9NhAABoAABmAAAmA9bBA9SDAAACA9aXA9ZhA9WVAAAIA9YfAABoAAAmAABeAAAOA9jVA9eXAAAIA9ifA9hhAABoAABaAAAoAAAkA-IjA-HXA94FA9pfAAAcA9xVA9shAAAgA9uBAAAGA9wDAAAsAAAYA93hA90BAAAGA92DAABeAAAWAADKA96fAAAcA-GDA-BBA9-VAABsA-AhAACeAADKA-FVA-EhAAAgAADYAAAkAAASAAAQA-khA-jXA-aDA-TVA-OBAABsA-QFAAAsA-SfAAAiAAAoA-ZfA-WBAAAYA-YFAAAuAAAkAAAmA-iFA-dBAAAGA-hVA-gfAAAiAAAeAAAWAAASAAAQAAAaA_dNA_cVA_LBA_AfA-xjA-sFAAAoA-uDAACSA-wXAADeAAAOA-5XA-0DAABsA-2FAAAKA-4hAAAiAABeA-_hA-8DAAAYA--FAADUAAAOAABaA_KjA_DhAABGA_JXA_GDAABsA_IFAAAKAADQAABwAAAqA_bFA_ODAAAEA_aXA_VhA_SfAAAiA_UjAABGAAAqA_ZjA_YfAADeAAAYAAB2AACKAAB4AABuBAFVBAEXA_zhA_qBA_jfAAAiA_pjA_mDAABsA_oFAAEEAAASAAAqA_yFA_tfAAAiA_xDA_wjAABeAAAqAAACAAB4BADjA_8BA_7fA_4DAABsA_6FAAAoAAASAABoBACFBABDBAAfAACoAABoAAACAAB4AAAaAAAQAABuAAAU"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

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

#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3981
