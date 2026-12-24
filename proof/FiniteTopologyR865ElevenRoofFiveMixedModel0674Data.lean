module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0674

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1600, 1920, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 72, 80, 132, 136, 144, 260, 264, 272, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [72], [132], [65], [66], [260], [513], [514], [136], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24588, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532492, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨432, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨476, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨533248, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3075, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨25344, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6534, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨31366, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6794, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10246, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨5509, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨9221, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨107526, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨18442, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨700, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12940, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨12336, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨780, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨168960, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨208902, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨575491, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589926, ⟨[(1,6), (3,6), (3,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5173, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨598022, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨279296, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5945, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨5769, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨663936, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨656000, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨283705, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201731, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨600064, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨278540, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5209, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨534538, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5973, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (2,9)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5861, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨864, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨5609, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨533168, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21120, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197258, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20876, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196998, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨565253, ⟨[(3,5), (4,5), (0,6), (3,6), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨599043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25609, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20540, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196662, ⟨[(1,6), (3,6), (2,7), (3,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨6198, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨6234, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨163893, ⟨[(0,6), (3,6), (2,7), (3,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨566272, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨20560, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163929, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨104537, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨105273, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨105097, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨6970, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨21296, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104250, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨103514, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨169987, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨104074, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164229, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨164489, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨536656, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨574464, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨176133, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨192521, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19206, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608256, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590598, ⟨[(1,6), (3,6), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨225290, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560902, ⟨[(1,6), (3,6), (3,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9321, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨19126, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18534, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590518, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9993, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18902, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590294, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655840, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656176, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560230, ⟨[(1,6), (3,6), (3,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560598, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297990, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨560822, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327686, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨787200, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786444, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330757, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨294917, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨557525, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557829, ⟨[(0,6), (3,6), (3,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557749, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593589, ⟨[(0,6), (3,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593669, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨593365, ⟨[(0,6), (3,6), (2,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592997, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557157, ⟨[(0,6), (3,6), (3,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨822282, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨855049, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (1,9), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨560138, ⟨[(1,6), (4,6), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592905, ⟨[(0,6), (4,6), (0,9), (1,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨295689, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295385, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295017, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295609, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨330857, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327786, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨331449, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨328378, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨331529, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨328458, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨331225, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨328154, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨298762, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298458, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨298090, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨278992, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279216, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298682, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨280582, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨279557, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨345091, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨672821, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨17509, ⟨[(0,6), (3,6), (3,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673157, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨18181, ⟨[(0,6), (3,6), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13024, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨674182, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨20960, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104937, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨104837, ⟨[(0,6), (3,6), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨105189, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨6886, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨103814, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨104166, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨533513, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17417, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13136, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨12380, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [72]⟩⟩,
  .edge ⟨673846, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨655756, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨173792, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨675840, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨115814, ⟨[(1,6), (3,6), (3,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787120, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223312, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨223872, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393868, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨167562, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨304128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105301, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨200069, ⟨[(0,6), (3,6), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨200533, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨103478, ⟨[(1,6), (3,6), (2,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨305155, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨104501, ⟨[(0,6), (3,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨164693, ⟨[(0,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166966, ⟨[(1,6), (3,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨167302, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨199733, ⟨[(0,6), (3,6), (2,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨336899, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨6998, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨164581, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨200421, ⟨[(0,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨104278, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6634, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨108549, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨207500, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨173440, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨173708, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨197350, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197462, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨167766, ⟨[(1,6), (3,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨173148, ⟨[(3,6), (4,6), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [72]⟩⟩,
  .edge ⟨173104, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨393308, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [72]⟩⟩,
  .edge ⟨206896, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨206940, ⟨[(3,6), (4,6), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [72]⟩⟩,
  .edge ⟨596364, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562572, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596608, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨562816, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596028, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596048, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562236, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562256, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215100, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181308, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215120, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨181328, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116837, ⟨[(0,6), (3,6), (3,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182355, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214099, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197434, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨200505, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨200329, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨199769, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164665, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨167002, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨167738, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786896, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791637, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333872, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨300080, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791609, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792662, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563283, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595027, ⟨[(0,6), (1,6), (2,7), (4,7), (0,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595587, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197098, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨164329, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨167654, ⟨[(1,6), (3,6), (3,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨167402, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨103914, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨200169, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨116745, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115722, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300416, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨791945, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨922633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨334208, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨792970, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792634, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨923658, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (2,9), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563843, ⟨[(0,6), (1,6), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11018, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨607235, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨577925, ⟨[(0,6), (3,6), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610694, ⟨[(1,6), (3,6), (2,8), (3,8), (2,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨283008, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨793222, ⟨[(3,5), (4,5), (1,6), (3,6), (2,8), (4,8), (1,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792197, ⟨[(3,5), (4,5), (0,6), (3,6), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398341, ⟨[(0,6), (3,6), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨399366, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨282672, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨403081, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨404106, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BdynApFbALiFAAFHAAACAEFhAAIDAABEAAKXAABUACYBAANfAAB0ABVNAAQLAAAEAAoRAATTAAAUAAdPAAWZAAAkAAYJAAAQAAajAABMAAcVAAAmAAA2AAnZAAgJAACkAAiVAAAmAAmjAAldAAFKAAAsAAFcAAAeAA4JAArZAACkAAzPAAuTAAASAAwVAAAmAAyjAABiAAA2AA1VAAAmAA3jAABiAAA2ABMlAA7VAAAmABFZAA-jAAD0ABEPABDTABCdAABsAAAsAAHEAAAMABLTABKPABJjAABOAAA2AAAMAACUABUPABRTABQjAABOAAEgABTVAAAmAAEOAAAMABXVAAAmACJJABmLABbjAABkABjTABeRAAAUABgPAABqABiZAAAyAAA2ABlZAAAyAAA2AB2RABpTAAAUABvPABsjAABMABuZAAAkAAA2AB1ZAB0dABzjAAFKAAFcAAAsAAAeACIlACBZAB6jAAD0ACAPAB_TAB-dAABsAAAsAABmAAHgACHPACGTACFjAABOAAA2AABmAAGAAAESACXZACWjACRRACOPAAAkACQTAAAUAAASACTlAAD0ACVdAAFKAAAsAAHCAACEAEEVACbfAACIADRNACeLAAAEACuJAChZAACkACnPACkRAAAQACmjAABiAACcACtTACqRAAAUACsjAABiAACcAAAeAC8TACxRAAAUAC7dAC2jAC1PAABOAAAMAC6PAC5ZAABsAACcAAAMAAAsADKPADDRADAjAABMADCZAAAkAACcADJdADIjADHZAAFKAACUAAHAAAAsADQlADPZADOjAAD0AACiAAAeAAD8AEDdADsTADVRAAAUADfjADYZAAFKADeJADbLAABkADdPAABOAAGAAACEADrJADmLADjPAABqADlZAAAyAACcADqPADpZAABsAACcAAHcAACMAD4ZADvjAAFKAD3JADyLAAAyAD2RAD1PAAAkAACiAABmAACMAECJAEBjAD8LAABkAEARAD_PAABMAAAeAABmAACcAACEAAAsAAAWAGzfAEIVAACIAEKBAAB0AGydAFTZAEoNAEPLAAAEAERJAACKAEdRAEUTAAAUAEWPAAAkAEYjAAFKAEcDAEbXAAAgAAG8AABuAEfjAAFKAEnPAEiTAABsAEmDAElXAAAgAAG6AAG4AAAMAE8TAErRAAAUAEtjAAFKAEvPAABsAE3JAEyLAAAyAE2DAE1XAAAgAAHkAAHaAE7DAE6XAAAgAAG-AACAAE-jAAFKAFKDAFBXAAAgAFJJAFELAAAyAFIRAFHPAAAkAAG8AABmAAG-AFSJAFNLAAAyAFRRAFQPAAAkAABuAABmAACAAF9NAFWLAAAEAFkTAFZRAAAUAFfjAFcJAABiAFePAABOAAAMAFjXAFiDAAAgAABSAAA6AF8PAFvRAFojAABMAFqJAAAQAFuXAFtDAAAgAABSAAA6AF3XAFyDAAAgAF2JAF1jAABiAABSAABIAF7JAF6jAABiAAA6AABIAABKAGZTAGARAAAUAGYJAGLLAGEjAABkAGGPAABqAGKXAGJDAAAgAABSAAA6AGTXAGODAAAgAGSPAGRjAABOAABSAABoAGXPAGWjAABOAAA6AABoAABYAGnXAGcDAAAgAGmJAGljAGgLAABkAGkRAGjPAABMAABKAABmAABSAABYAGxJAGwPAGvjAGsLAABkAGuRAABMAABmAAA6AABKAABYAAE-AJxNAG2LAAAEAIaZAG5JAACkAHjRAHKdAG9TAAAUAG_PAAAkAHBjAAFKAHJBAHIDAHFVAAAmAHHXAAAgAAAoAABuAACiAHalAHNPAAAkAHVBAHQVAAAmAHUDAHTXAAAgAAAoAAHoAHZDAHYXAAAgAAHmAAA-AHiBAHhDAHePAAAkAHgTAAAUAAEWAAFQAAFgAH_lAHmjAAD0AH0DAHpXAAAgAHtBAHsVAAAmAAAoAHzTAHydAHxPAABsAAAMAAHmAAHAAH-BAH3VAAAmAH9TAH8dAH7PAABsAAAMAAHoAAG4AAA-AIPTAIEdAIDPAABsAAAMAIOBAINDAIMPAIJVAAAmAILXAAAgAAAoAAAMAAFQAAFgAIZBAIYDAIXPAIUVAAAmAIWXAAAgAAAoAAAMAAEIAAD2AI-TAIdRAAAUAItVAIgBAAAmAIkXAIjDAAAgAAA-AIsjAInJAABiAIrdAIqPAABOAAAMAAHmAAA6AI9XAI4lAIxDAAAgAI3jAI0JAABiAI2PAABOAAAMAAA2AI8JAI7PAAASAAHqAAHOAAAoAJWBAJBVAAAmAJFDAJEXAAAgAAAoAJVPAJQJAJJRAAAQAJPXAJOdAJNjAABiAAA2AAHoAAAoAJURAJTjAABMAAA2AACYAACeAJsPAJfRAJajAABMAJeXAJdDAAAgAAA-AAA6AJrDAJiXAAAgAJqJAJpVAJodAJnjAABiAAA6AAHmAAAoAACQAAA-AJwXAJvDAAAgAAA-AACSAKrDAJ0XAAAgAJ4BAJ3VAAAmAAAoAKiJAJ_LAJ8jAABkAJ-ZAAAyAAA6AKhlAKORAKDTAAAUAKJPAKGjAABMAKIZAAAkAAA6AKNZAKMjAAD0AACiAACSAKYZAKRjAAD0AKXPAKWdAKVTAABsAABmAAHmAAHcAKgPAKfVAKeTAKdjAABOAAA6AABmAAAoAAEwAAD6AKqZAKpjAKmlAAD0AKodAAFKAAFgAACMAACOALhBAKuVAAAmALYJAK1LAKyjAABkAK0ZAAAyAAA2ALXlALERAK5TAAAUAK_PAK8jAABMAK-ZAAAkAAA2ALDZALCjAAD0AABuAACeALOZALHjAAD0ALNPALMdALLTAABsAABmAAHoAAHaALWPALVXALUTALTjAABOAAA2AABmAAAoAAHiAAEAALgZALfjALclAAD0ALedAAFKAAFQAACAAACaAAA-AfIlAT5LALmNAAAEAOQJALpjAABkAMdTALsRAAAUALuPAABqAMGVALxfAACIAMFBAL8hAL1HAAE8AL3DAAB2AL5XAABUAL7ZAAAyAAAaAL-HAAE8AMAZAAAyAMEDAMDXAAAWAAA6AAByAACgAMIZAAAyAMSXAMLhAABUAMRDAMQBAMPfAAFqAAA2AAAiAAByAMcBAMbfAMaDAMXHAAB4AMZhAAA-AAA6AAAaAAA2AAAiAMfZAAAyANVVAMifAACIAM4hAMlXAABUAMvDAMoBAAB2AMqHAABcAMuPAMtRAAAMAAA0AACiAMzHAMyBAAE8AACcAM3PAM2RAAAMAAA0AAAeANEBAM7HAAE8AM_PAM-RAAAMAAA0ANDDANCXAAAWAAA6AABuANOPANNXANMDANJHAABaANLRAAAMAAA0AAA-AAA6ANUXANTHANSDAABaAAA-AACiAAA6ANrXANYhAABUANgHANbDAABaANfBANefAAB4AAA2AABSANkPANjRAAAMAAA0ANqBANpDANofAAFqAAA2AABuAABKAN9PAN8fANzBANwHAAB4ANyRAAAMAAA0AN7DAN2RAAAMAN6HAN5hAABcAAA6AAA0AAAWAAA2AOHHAOGfAOBBAAB4AOFDAOEhAABcAAA6AAAWAAA2AOPBAOODAONfAOMhAAA-AAA6AAA2AAAeAABKAPeRAOTTAAAUAPdPAOWjAABMAO6VAOZfAACIAOrhAOcXAABUAOkBAOfDAAB2AOhHAAE8AOjZAAAkAACEAOmZAAAkAOqDAOpHAABcAACMAACcAOtZAAAkAO5XAO0HAOxBAAE8AOzDAABaAAA-AO4BAO3DAAAWAACAAACMAAA6AO8ZAAAkAPMXAO_hAABUAPLfAPGBAPDDAAFqAPFHAAB4AACAAPKDAPJHAABaAABYAABSAAA2APcfAPVHAPUhAPRBAAB4APTDAABcAAAWAAA6APbBAPaDAPZhAAA-AAA6AACEAABYAAA2AAASARqHAQPVAPiBAAE8APkfAACIAPqXAPnhAABUAPpDAABaAAA-AP6jAPtZAAD0AP1DAPwhAABcAP0PAPzTAABOAAFiAAEyAP5PAP4TAABOAAF4AAAaAQGDAP9hAABcAQFZAQEPAQDTAQCdAABsAAGuAAFuAACgAAA6AQOZAQNPAQMTAQLdAABsAAG0AAFuAACgAACcAQ5XAQShAABUAQUDAABaAQkjAQXZAAD0AQfBAQafAAB4AQePAQdTAABOAAF-AAE4AQjTAQiPAABOAAAiAABeAQwBAQnfAAB4AQvZAQuPAQtTAQsdAABsAAGwAAGMAAByAAA2AQ4ZAQ3TAQ2PAQ1dAABsAAG2AAByAAGMAABSARNjAQ8ZAAD0ARIDAQ_hAABcARDBARCfAAB4AAAoARHTARGPAABOAAAiAABeARMTARLPAABOAAAaAAF4ARdDARQhAABcARcfARTBAAB4ARbTARaZARZPARYdAABsAAGuAAFkAAA6AAFmAAAoARpBARgfAAB4ARoZARnPARmTARldAABsAAGwAAGOAAFyAAA2AAAWAScVARtfAACIASFhARwXAABUAR6DARzBAAB2AR5jAR4PAR3TAABOAAA0AAAOAACMASEZAR9jAAD0ASDPASCTASBdAABsAAAsAAA0AAAOAACEASNjASIZAAD0ASMPASLTAABOAAA0AAAOASbDASaBASRXAAAWASZPASYZASXTASWdAABsAAGuAAA0AAA6AAAOAACMAACAATUZASfjAAD0AS1XASihAABUAS0DAStBASmfAAFqASsPASrTASqdAABsAAGwAAA0AAAOASzTASyPASxdAABsAAE-AAAOAAA0AACAATJDATCBATBPATATAS7dAABsAS_fAS-hAAA-AAGuAAGwAAA0AAAOATITATHdATGPAABsAAAOAAE-AAA0ATTfATShATRdATQPATPTAABsAAA0AAAOAAAsAACAAAHCAT4BATrXATYhAABUATiDAThPATcfAAFqATgjATfTAABOAAA0AAA2AAAOATqPATpfAToTATnjAABOAACAAAA0AACaAAAOAT3DAT2PATxjATwTAABOAAA0AT1fAT0hAAA-AAA6AAA2AAAOAACEAABYAYhRAT8TAAAUAVoPAT_jAABMAU1VAUCfAACIAUchAUFXAABUAURBAUIDAAB2AUKHAAE8AUQNAUNJAAAQAUPZAAAkAACCAAAKAUbJAUUNAAAQAUYDAUXHAABcAAAKAUaZAAAkAACcAACGAUqJAUfNAAAQAUpHAUiBAAE8AUoDAUlXAABaAUnZAAAkAAA6AAA-AAAKAU0BAUtHAAE8AUvZAAAkAUzXAUyDAAAWAAB-AAA6AACGAU3ZAAAkAVRJAU6NAAAQAVGXAU9hAABUAVFHAVADAABaAVEBAVDfAAB4AAA2AABSAAAKAVQfAVPHAVKBAAB4AVODAVNhAABcAAA6AAAWAAAKAAA2AVdXAVUhAABUAVcDAVXHAABaAVbBAVafAAFqAAA2AABCAAB-AVnBAVmDAVlfAViHAAB4AVkhAAA-AAA6AAA2AACCAABCAXsHAWVVAVsBAAE8AVufAACIAWChAVxXAABUAVzDAABcAV7ZAV2jAAD0AV6JAV5NAACkAAF6AACGAWBJAWANAV_jAABiAACcAAE2AACCAWUDAWFXAABaAWNZAWIjAAD0AWMNAWLJAACkAACGAAF6AWTNAWSJAWRjAABiAAA6AAFsAAE0AAA-AWzXAWYhAABUAWaDAABaAWiZAWdjAAD0AWhNAWgJAACkAAB-AAGKAWsBAWlfAAB4AWrNAWqJAWpjAABiAAA2AAFoAAE6AWyNAWxJAWwjAABiAABSAABCAABgAXTZAW2jAAD0AXGNAW5JAACkAXBDAW8hAABcAXABAW_fAAB4AAAoAAF0AXFBAXEfAAB4AAFwAAAWAXODAXJhAABcAXNBAXMfAAB4AAAoAAF8AXSfAXRBAAB4AAAWAAHeAXhDAXWhAABcAXaBAXZfAAB4AAAoAXgNAXfJAXejAABiAAA6AABCAABgAXrNAXqJAXpBAXmfAAB4AXojAABiAAA2AAAWAACCAAE2AYgJAYfNAXwZAACkAYGVAXzfAACIAX9hAX2XAABUAX8DAX5BAAB2AX7jAABiAACiAAAeAX_jAABiAYFXAYEBAYDDAAAWAABuAACiAAA6AYUXAYJhAABUAYTBAYQDAYNfAAFqAYPjAABiAAA2AYSjAABiAABuAABKAYeBAYdDAYYjAABiAYcfAYbhAAA-AAA6AAA2AAAeAABKAAAKAAAuAbdHAZiVAYlBAAE8AYnfAACIAYtXAYqhAABUAYsDAABaAAA-AZFjAYwZAAD0AY8DAYzhAABcAY7JAY2NAABiAY6PAY5TAABOAABmAAEyAAFsAZEJAY_NAABiAZDPAZCTAABOAABmAAAaAACCAZVDAZIhAABcAZUJAZTZAZMNAACkAZSPAZRTAZQdAABsAAGyAABmAACgAAA6AACGAZhJAZgZAZZNAACkAZfPAZedAZdTAABsAABmAAC6AACgAACcAACGAacXAZlhAABUAZnDAABaAZ_jAZqZAAD0AZ2BAZtfAAB4AZ1JAZwNAABiAZ0PAZzTAABOAABmAAE4AAFoAZ-JAZ5NAABiAZ9PAZ8TAABOAABmAAAiAABCAaPBAaCfAAB4AaOJAaNZAaGNAACkAaMPAaLTAaKdAABsAAFMAABmAAByAAA2AAB-AabJAaaZAaTNAACkAaZPAaYdAaXTAABsAABmAAEkAAByAABSAAB-Aa8DAafhAABcAajBAaifAAB4AAAoAaxZAamjAAD0AawJAapNAACkAavPAaudAatTAABsAABmAAEkAAFkAAF0Aa7JAa6PAa5jAa2NAABiAa4TAABOAABmAAA6AAAiAABCAbOZAa_jAAD0AbNBAbCfAAB4AbMJAbFNAACkAbLPAbKdAbJTAABsAABmAAC6AAFyAAFwAAAWAbcBAbRfAAB4AbbJAbaPAbZjAbWNAABiAbYTAABOAABmAAA2AAAaAACCAAAWAfHNAcmJAbhZAACkAcDVAbkfAACIAb2hAbnXAABUAbxDAbqBAAB2AbuPAbtTAAASAAA0AbwjAABiAACgAb1PAb0TAAASAAA0AAAaAb6PAb5TAAASAAA0Ab8jAABiAcCDAcBBAcAXAAAWAAA6AACgAAByAcXXAcGhAABUAcKPAcJTAAASAAA0AcWBAcTDAcSdAcPfAAA8AcRjAABiAAA2AABwAcVjAABiAAByAAAiAcbPAcaTAAASAAA0AclBAckDAcfjAABiAcjfAcihAAA-AAA6AAA2AAAaAAAiAd4ZAcpjAAD0AdThAcsXAABUAc6VAcvfAACIAc5BAcyDAAB2Ac4TAc3PAc2dAABsAAAsAAAMAAA0AACGAdSTAdJfAdEBAc_DAAA-AdDPAdCdAABsAAAsAAAMAdIdAdHPAABsAAAMAAE-AdRBAdQDAdPPAdOdAABsAAGsAAAMAAFwAACGAAA0AdpfAdWVAACIAdoDAdhBAdaXAAFqAdgPAdfTAdedAABsAAGqAAA0AAAMAdnTAdmPAdldAABsAAE-AAAMAAA0AAB-Ad3DAd2BAd1PAd0TAdvdAABsAdzVAdyXAAAWAAGqAAGsAAA0AAAMAACGAAB-AegVAeJXAd8hAABUAd-fAACIAeIPAeHTAeCjAABOAeGBAeFDAAAWAAB-AACGAAA0AAAMAefDAeMfAACIAeYBAePhAAB2AeXdAeWPAeVTAeUjAABOAAA6AAA0AAAMAAB8AeePAedTAecjAABOAACGAAA0AAAMAACCAfGBAe3XAekhAABUAewDAevdAeofAAA8AeuPAetTAesjAABOAAA2AAA0AAAMAAB8Ae2PAe1TAe0jAABOAAB-AAA0AAAMAfFDAfEdAfDPAfCTAe9jAABOAfBfAfAhAAA-AAA6AAA2AAA0AAAMAAB8AACCAABCAAAKAmsdAjfjAfMZAAFKAgYVAfPfAACIAgXBAfSHAAB6AfohAfVXAABUAfXDAAB2AfdLAfaNAAAEAfcJAABkAACEAfjRAfgTAAAUAfiPAABMAAAeAfnJAfmNAABiAAAKAACCAgALAf1RAfsNAAAEAfuTAAAUAfwJAABkAf0DAfzPAABMAAASAADQAf3NAAAEAf_DAf6JAABkAf-PAf9TAABOAAA0AAAOAADQAgMRAgDTAAAUAgLDAgIJAgHNAABiAAAKAgKPAABMAAAuAADQAgWDAgVNAgQJAABiAgUPAgTTAABOAAA0AAAMAAAKAADQAADaAheXAgbhAABUAg9RAgeTAAAUAgsLAghNAAAEAgrDAgkHAAAsAgmJAABkAgqBAgpPAABMAAASAABYAADQAg8DAgvHAAAsAg3BAg0JAgzNAABiAAAKAg2PAABMAAAuAg7JAg6NAABiAAAKAABCAADQAhdDAhAHAAAsAhOLAhDNAAAEAhLBAhGJAABkAhKPAhJTAABOAAA0AAAOAhNJAABkAABYAhYBAhXNAhSJAABiAhWPAhVTAABOAAA0AAAMAAAKAhcJAhbNAABiAAAKAABCAADQAiaLAhzRAhiNAAAEAhkTAAAUAhmJAABkAhuBAhrDAhqPAABMAAASAhtPAABMAAASAhyDAhxPAABMAAASAAAWAiNPAh2NAAAEAh4TAABOAiGBAiBDAiAHAh9fAAB4Ah_hAABcAAAoAAA0AiFHAiEfAAB4AADMAAA0AiMDAiLHAiKhAABcAADYAAA0AAAWAiZBAiYDAiRNAAAEAiXfAiUHAAB4AiWJAABkAAAOAAHqAAAaAAAiAjIJAi1RAieTAAAUAigNAABiAiuBAipDAioHAilfAAB4AinhAABcAAAoAAAKAitHAisfAAB4AADMAAAKAi0DAizHAiyhAABcAADYAAAKAAAWAi9PAi4NAABiAi8HAi7TAABOAABmAAAKAjHBAjGDAjFfAjCHAAB4AjENAABiAAAKAAHqAAAaAAAiAjeBAjdDAjURAjNTAAAUAjTfAjQHAAB4AjSPAABMAAAuAAHOAjcPAjbfAjYHAAB4AjaTAABOAAA0AAHOAAAMAACCAABCAk7HAjmVAjjBAAB6AjlfAACIAADaAjsXAjpDAAAsAjrhAABUAADQAk2ZAkRJAjwNAACKAkARAjzTAAAUAj7BAj2fAAB4Aj6DAj5hAABcAAAoAADMAj_hAj-DAABcAAAWAADYAkQPAkLBAkEfAAB4AkKDAkHLAAAyAkJTAABsAABmAADMAkPDAkOhAABcAADYAAAWAADSAk1LAkUNAAAEAkkRAkXTAAAUAkfBAkafAAB4AkeDAkdPAAAkAAASAADMAkjDAkihAABcAADYAAAWAkwBAktDAksPAkpfAAB4AkrhAABcAAAoAADSAkvfAAB4AADMAk0hAkzDAABcAAAWAADYAAEgAk6BAk5fAAB4AAA2AAIIAl7NAlCZAk_JAACKAlBLAAAEAAEgAlELAAAEAlihAlZfAlIVAACIAlKXAABUAlYJAlTPAlORAAAQAlSBAlRDAAA-AAIKAAIIAlXRAlWTAAAUAAFaAADSAAEgAlhBAlcXAABUAlgDAlfVAAB2AAA2AAIKAADaAl6JAlpRAlmTAAAUAloPAAAQAAFaAl5PAlyVAltfAACIAlxDAlwTAAASAAA0AADQAl4BAl3DAl2TAAASAAA0AADQAAIIAADSAAEgAmrJAmkTAl_RAAAUAmjPAmCZAABsAmUhAmFXAABUAmNVAmIfAACIAmMBAmLDAAB2AAIKAADaAmTfAmSBAmRDAAA-AAIKAAIIAAA2AmcVAmXfAACIAmbDAmaLAABqAAAKAADQAmiBAmhDAmgLAABqAAAKAADQAAIIAADSAmqPAmpLAmoRAAAMAAA0AAAKAAFaAAGUApEHAnFVAm0DAmxBAAE8AmzfAACIAADaAnALAm7RAm4BAAE8Am6fAACIAADaAm_XAm-hAABUAADQAAEaAnEXAnDhAABUAADQAAEaApDBAoMDAnvJAnYNAnLZAACkAnNjAABiAnTRAnQTAAAUAnSfAAB4AAA2AnXPAnWfAAB4AAA2AADSAnkRAnjLAncTAAAUAnehAABcAngZAAAyAniPAAAMAABsAAAGAnuLAnnhAABcAnpZAAAyAntPAnsTAABqAABGAAICAAAGAn_PAnyXAABaAn4jAn1TAABOAn3RAABMAABGAn-LAn7NAAAEAn9fAAB4AAGwAAEgAoHRAoCTAAAUAoGLAoFNAAAEAAASAAEWAoLLAoKNAAAEAAEUAAAMApCXAovJAoeNAoRZAACkAoTjAABiAoZPAoWRAAAQAoYTAAASAABGAodRAocTAAAUAABsAADSAouLAohjAABkAopRAokZAAAyAomPAAAMAooTAAAUAABsAotPAosTAABqAABGAADSAAAGAo9LAo2RAozNAAAEAo1hAABUAADQAo6PAo5hAABUAADQAo8NAAAEAAEUApBZApAhAABUAADQAAIMAAEaAAEcAABWBE3lA3sFApJHAADWAwtdAsWRApNTAABGAqJPApQZAAICApWNApTLAAAGApVJAAEUAAAyApYjAADSApwVApbBAAEcAplXApefAACmApgDAAEaApkJApjhAACuAAA-AACMAptJApofAACmApsDAprhAADQAAA6AACcApvfAACmAACMAqEJAp7XAp0DAAEaAp4BAp3fAADaAAA2Ap6hAACuAABSAqDfAp-BAADaAqCDAqBLAAAMAAC2AAAWAAA2AqIBAqHfAADaAAA2AABYArTNAqMLAAAGAqoZAqPjAAFKAqVVAqSBAAEcAqUfAACmAACiAqbXAqYDAAEaAqahAACuAABuAqjfAqeBAADaAqihAqhDAADQAAAWAAG8AqnhAqmDAADQAAFcAAAoAq8VAqzXAqsBAAEcAqufAACmAqwhAACuAqyDAAEaAAA-Aq1BAAEcAq3fAACmAq7hAq6DAADQAAAeAACSArGXAq_DAAEaArBhAACuArFfArEBAADaAABKAACeArOjArNBArMDArLJAABiAAAyAAAeAABKArSfArRBAADaAABKAAA2ArlVArWBAAEcArYfAACmArkjArbZAAFKArjJArgDArfLAAEgAAEqAriLAAEgAAEqAAASAACiAsBZArojAAFKAsAJArzXArsLAAIMAryBArvDAAEaArxfAADaAAFIAAC2Ar7BAr2fAADaAr6DAr5LAAIMAAFIAAFcAr_DAr-LAAIMAAC2AAAWAAASAsVBAsMDAsFfAADaAsLLAsIXAAEaAsKhAADQAAAoAAEqAsOfAADaAsUjAsTJAsSLAAEgAAEqAAASAAA2AABKAuSLAsZNAAAGAs7JAscZAAIMAs6PAsfTAAEWAsnBAsiVAAEcAskfAADaAsmjAAEgAAA2AsxDAsqXAAEaAsshAADQAswVAsvjAAEgAAA6AAC-As5VAs4XAs1fAACmAs3hAACuAAA-AAH6AAC-AAAkAtrZAs-jAAFKAtWBAtLDAtCVAAEcAtEXAAEaAtGfAADaAtKPAtJhAADQAAAoAAGGAtNVAAEcAtPfAADaAtVXAtUPAtThAACuAACAAAGGAAHCAtgDAtZXAAEaAtffAtcVAACmAtehAADQAAG-AACMAtqfAtjVAACmAtpTAtoXAtnhAACuAACAAAAWAAC-AACMAt_VAt2XAtvBAAEcAtxfAACmAtzDAAEaAt1hAACuAAA-At-DAt5BAAEcAt7hAADQAt9fAACmAACOAACEAuRBAuKDAuDfAADaAuJPAuGXAAEaAuIhAADQAAAoAAAkAuQXAuNfAADaAuPhAACuAACaAACEAABYAvUZAuVjAAFKAunVAuYBAAEcAuafAACmAuiJAudNAACKAuhPAugTAABsAABmAAHcAumTAulPAABsAAAMAAHAAu_XAuqDAAEaAu2NAutJAACKAu1PAuwTAABsAu0BAuzfAADaAAGSAAC-AAAMAu-TAu5PAABsAu9fAu8hAACuAAHaAAGGAABmAvLPAvCTAABsAvKBAvFfAADaAvJJAvINAACKAABmAAGSAAC-AvTfAvShAvPBAADaAvRDAADQAAAWAAFWAAGGAv8VAvjXAvYBAAEcAvafAACmAviJAvhPAvehAACuAvgDAAEaAAA-AAAkAAAyAv7JAv6PAvnBAAEcAvxTAvqjAABOAvsfAACmAvwDAvvhAADQAAA6AACcAv5DAv4NAv1jAABiAv3hAADQAAA6AABmAAH6AAAkAAAyAwsJAwrPAwWXAwLNAwCjAABiAwEDAAEaAwIBAwHfAADaAAA2AwKhAACuAABSAwVBAwODAAEaAwUTAwRfAADaAwTjAABOAAA2AABmAAC2AwiTAwZjAABOAwhfAwcBAADaAwgDAwfNAAASAAC2AAAWAAA2AwqBAwlfAADaAwphAwoDAADQAAH6AAAoAAC-AAAkAAAyAznBAywZAyLVAxeXAwzhAADYAw1fAADaAxJNAw4JAAHKAw-PAw7TAAIGAw9RAAAiAAAYAxADAAAWAxCLAAAIAxIRAxFTAADUAxHjAAIIAABuAAAMAxVTAxMPAAIGAxULAxPJAABCAxRDAAAWAxTjAAIIAACAAAHGAxdLAxYJAABCAxaDAAAWAxcjAAIIAACAAAHGAxgjAAIIAx0NAxrTAxkJAAHKAxmPAAIGAxoLAAAIAxqRAADUAAAMAxtJAAHKAxzDAxwhAADQAxyLAAAIAAGWAAAsAyATAx3PAAIGAx7hAx6DAADQAAAsAx_JAx-LAABCAAHGAAFUAyEhAyDDAADQAAAsAyKJAyJRAyIPAAAiAAFYAAAYAAFUAyNfAADaAyfDAyQhAADQAyeXAyTjAAIKAyZNAyWJAAHSAyYLAAAIAAGSAydLAycJAACCAAGwAAHGAAAoAyvXAyuhAyjjAAA6AypJAymLAAHMAyoNAAGkAAHGAytLAysNAAAIAAGwAAGSAAHoAAAsAzSRAyzTAADUAzRPAy2jAADSAzENAy5fAADaAy_hAy8JAAHIAy-LAAAIAAAyAzBJAAHIAzDLAAAIAAAyAzQJAzLDAzIfAADaAzKLAAAMAAHGAzPhAzOLAAAMAAHGAACyAACKAABsAzeLAzVNAAAIAzdJAzYjAAEgAzcPAzbTAAFSAAAYAAAkAACKAzmTAzlPAzkJAzjNAAASAAHGAAAyAAAkAAAYA3rVA2YZA1RXA0ODAztfAADMAzvjAAIKA0BNAz6TAzzJAAHSAz1PAAIEAz3LAAAIAz5RAADUAAAMAz8JAAHSA0ARAz_PAAAaAACiAAAYA0JTA0EPAAIEA0ILA0HJAACCAACMAAHGA0NLA0MJAACCAACMAAHGA0wfA0RjAAA2A0ThAAAoA0lNA0eTA0XJAAGoA0ZRAADUA0bLAAAIA0dPAAGgAAAMA0gJAAGoA0kRA0jPAAHqAABuAAAYA0rTA0qLA0pJAAHOAACAAAHGA0vLA0uJAAHOAACAAAHGA1QhA0zjAAA6A1FNA0-TA03JAAGkA05RAADUA07LAAAIA09PAAGeAAAMA1AJAAGkA1ERA1DPAAHwAACiAAAYA1LTA1KLA1JJAAHMAACMAAHGA1PLA1OJAAHMAACMAAHGAAA-A11jA1oRA1VPAADSA1fLA1YJAAEgA1eDA1bNAAAIA1dTAADUAAASAAAsA1nDA1mNA1jhAADQA1lfAAA2AAHmAAHGAAAsA10TA1rfAAA2A1zDA1wLA1vhAADQAAHmA1yhAADQAAHmAAAsAAAYA15hA14DAADQAAAsA2JNA2CTA2BfA1-JAAGoA2ALAAAIAAGWAAHmA2IPA2HRA2GfAAHqAAHmAAAYAAFYA2XJA2QTA2PfA2OLAAHOAAHGAAHmA2WPA2VRA2UfAAHqAAHmAAAYAAFYAAFUA3ETA2vNA2cLAAAIA2eRAADUA2uJA2hjAABiA2nhA2kDAADQA2mPAAASAAAkA2tXA2sDA2rPAAASAAAkAACyAAA6AAAyA3DJA3CLA2zjAAEgA27DA22hAADQA26XA25fAADMAACqAAA6A3BXA2-PAAFSA3ARAADUAAAkAAAsAAHGAACKA3aNA3ZPA3YRA3JjAADSA3RDA3MhAADQA3QXA3PfAADMAACqAAA6A3XXA3UJAAHIA3WLAAAIAAAyAAAsAAAYAABsA3qJA3pPA3oRA3fjAADSA3jDA3iLAAAMAAHGA3nXA3mLAAAMAAHGAAAsAAAYAABsAACKAAB6A9OdA6RZA5sHA4XBA3yVAAE-A30fAAB4A36DA33hAABcA35XAAAsAAAoA38jAAFKA4SLA4HRA4ANAAAGA4CTAABGA4GXA4FhAACuAAAqAAAgA4RPA4KJAAIMA4MNAAAGA4QXA4PhAACuAAAqAAAgAAGGA4WXA4VhAACuAAAqAAAgA45DA4aXAAAsA4chAABcA4ejAAFKA40LA4pRA4iNAAAGA4kTAABGA4oVA4nfAACmAAGCAAAmA4zPA4sJAAIMA4uNAAAGA4yVA4xfAACmAAGCAAAmAAFWA44VA43fAACmAAGCAAAmA47jAAFKA5XLA5IRA4_JAAIMA5BTAABGA5DNAAAGA5HVA5GPAAICAAASAAAmA5WVA5LfAACmA5VhA5OJAAIMA5QNAAAGA5UPA5TTAABsAAFuAACgAAA-AAAmA5rVA5afAACmA5qhA5lRA5ePAAICA5gTAABGA5kJA5jNAACKAAF6AACGA5pJA5oXAACuAAAgAACGAAA-AAAmA5ujAAFKA5-RA5xPAAICA5zTAABGA55NA52LAAAGA54JAACKAAAuA59JA58LAAIMAAAKAAASA6ILA6BJAAIMA6DNAAAGA6HPA6GTAABsAAA0AAAOA6QTA6LPAABsA6PJA6ONAACKAAAKAAAMAAA0A8rHA7OBA6VfAAB4A6bhA6YDAABcA6aXAACuAAAgA7LjA60LA6rRA6gNAAAGA6iTAABGA6kVAAE-A6qDA6nJAAEgA6pPAADSAAASAAAqA6tNAAAGA6zPA6wJAAEgA6yTAABOAAFAAAAkA6-RA63TAABGA69JA66NAABiA68PAADSAAEqAAAyA7IDA7HJA7CNAABiA7GPA7FTAABOAABmAAAkAAAyA7KVAAE-AAAqA7NVAAE-AAA2A74DA7RhAABcA73VA7UfAACmA72jA7pLA7gRA7ZNAAAGA7bTAABGA7dJAAEgA7fPAADSAAASA7iNAAAGA7oPA7lJAAEgA7nTAABOAAFAAAAkA7zRA7sTAABGA7yJA7vNAABiA7xPAADSAAEqAAAyA71XAAAsAAGCAACoAAAmA8mjA8PLA8GRA79NAAAGA7_TAABGA8FVA8CJAAEgA8EPAADSAAASAAAmA8INAAAGA8OPA8LJAAEgA8NTAABOAAFAAAAkA8lJA8aPA8TNAABiA8VRAADSA8ZVA8YTAABOAABmAAAmA8kVA8jXA8eNAABiA8iRA8hTAABGAAEqAAAkAAAgAAAmAAAyA8qfA8pVAACmAAAmAACoA89NA8uLAAAGA88JA83PA8yRAAEUA80jAABiA82TAAASAAA0A87RA86TAABGAAAwAAAkAAAyA9NJA9GTA9BRAABGA9FPA9ELAAEWAAAKAAAkA9MPA9LRA9KLAAAMAAAKAAA0AAAwAAFCBE2HBBPLA-uRA9TNAAAIA9VTAADUA-DJA-AZA9rXA9iVA9bBAAHQA9dDAAH0A9ffAAHOA9hhAAHMAAA-A9kDAAH0A9mhAAHMA9qBA9pfAAB4AAAqAAAmA91VA9uBAAHQA9wfAAHOA90hA9zDAABcAAAgAAGCA9_BA9-DA95hAABcA97PAAAMA99fAAB4AAAoAAAgAAAmA-CPAAAMAABsA-tZA-cXA-RVA-QPA-JBAAHsA-LDAAHyA-NfAAHqA-PhAAHwAAA-AAASA-bPA-UjAADSA-WDAAHyA-aBA-ZfAAB4AAGwAAAmAAASA-ojA-hVA-gPAADSAAASA-nBA-mDA-lPAADSAAASAAAgAAAmA-shA-rDAABcAAAgAAFUAACKBAGDA_XBA-yhAABcA-0fAAB4A_MZA_BXA-4JAAH0A_ATA-7VAAAWA-9jAAH2A-_NAAAIAAGwAAAYA_FjA_EVAAHuAAAoA_LVA_IJAAHQA_KNAAAIAAFUAAAoA_SjA_PJAAEgA_RNAAAIAACKA_WXA_VVAAAWAAA2AAA6BAFVA_uXA_bfAADsA_lZA_eJAAH0A_kTA_hPAAAeA_jjAAH2AACgAAAYA_nNAAAIA_tTA_sPA_rJAAFSAACKAAAkAAAYA_whAABcA_8jA_zJAAEgA_7TA_2PAABOA_6ZA_5fAAA2AAGCAAAkAAAYBAEPA__NAAAIBADJBACTAAFSAAAYAAFUAAFWAAAmBBOXBApBBAgZBAVVBAMhAADuBAOJAAHQBAUTBARPAABKBATjAAHuAAByAAAYBAXfAAB4BAfhBAaJAAHMBAcjAAA6BAeNAAAIAAGwAAAqBAiNAAAIBAoTBAnPBAmJAAFSAACKAAAkAAAYBBDZBBCVBA3fBAuJAAHOBA2TBAxPAAGgBAzhAAAoBA1jAAA2AAByAAAYBBBhBA6JAAHMBBATBA9PAAGeBA_jAAA6AACgAAAYAAA-AAAmBBNVBBMPBBLTBBIJAAFSBBKNAAAIAACKAAAYAAAkAAAmAAAgBEDZBDQXBCnVBBsBBBVhAADuBBXfAAB4BBjRBBaPAAHsBBiNBBdDAAAWBBfJAABYBBhjAAHuAAB-AAHGBBrNBBmJAABYBBoDAAAWBBqjAAHuAAB-AAHGBB-DBBvfAADsBBxjAAH2BB5RBB0PAAHyBB4NBB3JAACEAACGAAHGBB9NBB8JAACEAACGAAHGBCUfBCLRBCCPAAHqBCKNBCFJAAGoBCHhAAAoBCJjAAA2AAB-AAHGBCTNBCOJAAGoBCQhAAAoBCSjAAA2AAB-AAHGBCmhBCfRBCYPAAHwBCeNBCbJAAGkBCdjAAA6AACGAAHGBChjAAA6BClNBCkJAAGkAACGAAHGAAA-BDPNBCyJBCrDAACEBCthAAGkBCxBBCwfAAB4AAAqAAAmBDERBC_jBC2PAADSBC4DAAH2BC-BBC7fAAB4BC9hAAA6AAAqAAAmBDDfBDCBAAB4AAAmAAGSBDKjBDJTBDIPAABOAAAMAAAYBDOfBDNBAAB4AAAmAAGSAAHGBECDBDThAABcBDhjBDaBBDXfAAB4BDZVAAHuAAAoBDgNBDfVBDefAAA2AAGCAAAmAAHGBEBJBD0BBDtRBDmfAAB4BDsNBDpPAAHIBDrTAADUAAFYAAHGBDzTBDyPBDxNAAASAAHGAAFWAAAYBEANBD7RBD4PAAHIBD6TAADUAAFYBD_PBD-TAAASAAAYAAFWAAHGAAGWAAAgBE1JBE0NBEvPBEIjAABiBEKRAAHIBEeBBEVDBEOfAAB4BEUVBERXAAAWBETTAAASAAAYAAA2BEdXBEchBEZVAADuBEbTAAASAAAYAAA4AAAgBEoDBEnVBEmfBEjXAADsBElTAAASAAAYAACoAAAmBEuVBEtXBEsTAAASAAAYAAAgAAAmBEzRBEyTAADUAABsAAAkAAHGAAAyAAAABPxdBKIZBH5VBE8fAACmBGeBBFjhBFAXAACuBFCDAAH8BFiFBFZRBFGPAAAiBFSJBFJLAABCBFLNAACKBFNHAAE-BFPTAAEoBFRjAAFKAAIQBFUTAAEoBFWjAAFKBFYHAAE-AAIQBFbHAAE-BFdjAAFKBFhPBFgTAABsAAH6AADSAAAgBGVFBFmHAAE-BFojAAFKBF-RBFzLBFsTAAEoBFuPAAAiBFyDBFxXAAAWAAFOAABuBF9JBF2TAAEoBF6DBF5XAAAWAAFOBF8PAAAiAABuAAEgBGKLBGJPBGCNAAEkBGGDBGFXAAAWAAFOBGITAABsAAEIAADSBGUPBGTJBGOTAABsBGSDBGRNAACKAABmAAEIAAEgAADSBGXHAAE-BGZjAAFKBGdDBGcXAAAWAAFOAADQBHQXBGhjAAFKBHPFBGoHBGlDAAAsBGnhAACuAAA-BG4PBGrTAABsBG3RBGuDAAAaBG0NBGxJAACKBGzLAAEuAAEgBG2hAACuAAA-AAD2BHEJBG7NAACKBHDRBHCTBG_DAACsBHBLAACWAAD6AACiAADSBHOLBHNNBHIDAAC6BHMTBHLRAABmAADSAACiAACMAAEgAADaBH4FBHTjAAFKBHZHBHYhBHXDAABcAAFqAAFOBHvPBHuDBHlJBHeNAACKBHgTAABsBHkRBHjLAAAMAAD6AAD2BHtLBHsNBHpRAAEuBHrTAABsAAD2AACMAAEgAAFqBH3RBH2TBH1hBH0DAACwAAFqAAFOAACiAADSAADaBJXXBH8hAACuBIoDBInfBIABAAA8BImFBIDHAAAsBIVLBIGJAACCBIMPBIJRAAAaBILTAABsAAC-BISTBIPRAACsBIRjAAFKAADSBIUjAAFKAAIOBIfRBIYPAAAaBIeNBIbJAACKBIdjAAFKAAEgAAC2BIhjAAFKBIlPBIkTAABsAAC-AADSAAAmAAFeBJWFBIrjAAFKBIxHBIwfBIvBAAB4AAF2AAFeBJVBBJGPBI9JBI2NAACKBI4TAABsBI8RBI7LAAAMAAEAAAEIBJFLBJENBJBRAAEuBJDTAABsAAEIAACAAAEgBJURBJTTBJOLBJLNAABmBJNJAACWAACABJSJBJRNAACKAAEAAAEgAABuAADSAAF2AADQBKHfBJwBBJbjAAFKBJvhBJeDAAA-BJuFBJnRBJiPAAH-BJkTAADeBJmHAAB4AAIQBJpHAAB4BJtPBJsTAABsAAH6AADSAAAgAAFOBKGhBKFDBJ0jAAFKBKEFBJ9RBJ4PAAIABJ6HAABcBJ8TAACwAAIOBJ_HAABcBKDPBKCTAABsAAC-AADSAAAmAAAWAAFOAAFeBPwjBNJVBLiXBKNfAACmBKPhAACuBK5DBKSBAAAWBK4FBKnRBKeLBKXPAAEsBKZNAAC6BKbTAACsBKdJAAFEAAASBKgPAAEsBKiTAACsBKmJBKlNAABiAAEqAAAyBKxLBKqNAAC6BKsJAAFEBKwPBKvTAABOAAFAAAAkBK3JBK0NAABiBK2HAAAsAAD6AAAyAADaBLhBBLgFBLPRBLGLBK_PAAEmBLBNAAEkBLDTAAEoBLFJAAEiAAASBLIHAAE-BLKPAAEmBLOJBLNNAABiAAEAAAAyBLZLBLSNAAEkBLUJAAEiBLYPBLXTAABOAAFAAAAkBLfJBLcNAABiBLeHAAE-AAEAAAAyAADQAAA-BNIhBMpDBLmHAABcBMKFBLpBAAH8BL7LBLsNAABABL0RBLvJAAB-BLxPAAByBLzTAACwAAASBL2JAAB-BL6PBL5TAABOAAFAAAAkBMJJBL-NAABiBMERBMBPAAByBMDTAACwAAEqBMITBMHPAABOAAAkAABmAAAyBMcNBMNJAABiBMTPBMQBAAH8BMSfAACmAADaBMbTBMWBAAH8BMaLBMZRAABmAAAkAAAyAAAwBMiTBMfBAAH8BMhfAACmAADaBMoJBMlBAAH8BMnfAACmAADaAAFCBNHFBNEBBMzRBMuPAAEmBMwTAAEoBMyHAAE-AAAeBM1HAAE-BM_JBM4NAABiBM6LAAEiBM-PBM9TAABOAABmAAAkBNDTBNCPAABOAAAkAAH6BNGfAACmAAFqAAAgAAFOBPvfBO6BBNNHAAB4BN9FBNkLBNRNAADqBNTJAACGBNfRBNaDBNXPAACgBNZTAADeAAASBNcPAACgBNeTAADeAAASBNjPBNiTAABOAAFAAAAkBN0RBNzJBNoNAABiBNuDBNrPAACgBNtTAADeAAEqBNwPAACgBNyTAADeAAEqAAAyBN8JBN3NAABiBN7PBN6TAABOAABmAAAkAAAyBOdXBOQNBOBJAABiBOHPBOEDAAA8BOGhAACuAADQBOPTBOKDAAA8BOOLBONRAABmAAAkAAAyAAAwBOWTBOTDAAA8BOVhAACuAADQBOcJBOZDAAA8BObhAACuAADQAAFCBO5DBOsJBOpPBOiNAABiBOoLBOlRAAAMBOnTAABOAAA0AAAKBOrhAAA-AAFOBOwPBOvhAAA-AAFOBO4LBO3RBO2NBO1TAABmAAAwAAFCAAAkAAAyAAAgBPuFBPThBPQDBO_HAABcBPFLBPCJAAB-BPENAABAAABYBPLRBPKNBPJJAABiAAAyAAC2BPPNBPOJAABiAAAyAAC2BPSXAACuAAAWBPtXBPsDBPdRBPYPAAEsBPaTAACsBPcHAAAsAABKBPlLBPgHAAAsBPiJAAFEBPkNAAC6AABYBPnHAAAsBPrNBPqJAABiAAAyAAC2AAF2AAFOAAAmAAFeAAD0BWxHBVCZBUfFBSSRBQxPBP-NBP5JAAAOBP7LAAAKBP9jAAFGAAEgBQYhBQBTAAA0BQNfBQEVAAGcBQMLBQHXAAGaBQJBAAB4BQLDAABcAAAWAAAGBQXLBQQXAAGaBQSDAABcBQWBBQVVAAAiAAFeAAFqAAAGBQkfBQbVAAGcBQdBAAB4BQjDBQiLBQhXAAAaAAFOAAAGAAEeBQwLBQvVBQoJAAAMBQuXBQrBAAAiBQtDAAAaAAA-AAFOAAFeAAAGBRbNBRWJBRDhBQ2DAABcBQ8BBQ5fAAB4BQ7VAABYAAFeBQ-XAAGkBRCVBRBfAAGoAAFqAAAWBRNfBRGBAAB4BRIVAAGoBRMDBRLXAACEAAFOAAEeBRVVBRQBAABYBRUXBRTDAACEAAA-AAFOAAFeBRYLAAAKBRaTAAA0AAEWBSRLBRwhBRtJBRgDAABcBRmBBRjfAAB4BRlVAABCAAFeBRoXAAGiBRsVBRrfAAGmAAFqAAAWBRvTAAA0AAASBSEfBRzBAAB4BR7VBR6XBR3JAAGmBR5TAAA0AAASAAFOBSDDBSCXBR_JAACCBSBTAAA0AAASAAFOAAEeBSQXBSPVBSMJBSJBAABCBSLDAACCAAA-BSOTAAA0AAASAAFeAAFOAAAGBUeTBTNPBSuhBSXDAABcBSZXAAGeBSffBScBAAB4BSeVAAGgAAAWBSnNBSiJAAASBSmVBSlBAABKAAFqAAFeBStLBSsBBSrVAABKAAFeAAFqAAAGBS4fBSxBAAB4BSzVAAGgBS3DBS2XAAAeAAFOAAEeBTMVBTDNBS8JAAASBS-BAABKBTCXBTBDAAAeAAA-AAFOBTLLBTKXBTHBAABKBTJDAAAeAAA-AAFOAAAGAAFeBTxNBTuJBThhBTSDAABcBTafBTVBAAB4BTXVAAGoBTZXAAGkAAAWBTcXAAGkBTgVBTfBAABYAAFqAAFeBTlfBTkjAABiAADSBTtVBTsXBTpBAABYBTrDAACEAAA-AAFOAAFeBTwLAAAKAAAMBUdLBUIhBUHJBT-fBT3VAAGmBT5BAAB4BT7DAABcBT9XAAGiAAAWBUAXAAGiBUCDAABcBUGVBUFBAABCAAFqAAFeAAEUBUcXBUTVBUSJBUNfAAGmBUPBAABCBURDAACCAAA-AAEUBUbfBUWBAAB4BUaDBUZJAACCAAEUAAEeAAFeAAFOAAAGAAAYBUzDBUqBBUjhAABcBUpXBUmfAAB4BUoVAAAWAAFeAAFOBUyVBUxfBUuXAADwBUwhAABcAAFOAADaAAAmBVBXBU8VBU7hBU4fAAAoBU6BAADyAADaAADQBVABBU_fAAB4AAFeAAAmAAAgBWqRBWFLBVMFBVLjBVIPAAFGBVKTAAA0AABsAAD0BWEjBVpDBVgBBVRfAAB4BVThAABcBVZJBVWPAAAMBVYTAADGAABsBVfNBVcPAADEBVeTAABmAABsAACKBVoVBVjhAABcBVnXBVmfAADwAADaAAFOAAAmBVzBBVyXBVtfAAB4BVxVBVwhAADyAADQAAFeAAAgBWDVBWCXBV7JBV4PAAAMBV6TAADGAABsBWBNBV-PAADEBWATAABmAABsAACKAAAgAAAmAAD0BWpJBWMFBWLNBWKjAABiAAD0AAAGBWaDBWTBBWSNBWRjAABiAAD0AAAGBWZVBWYNBWXjAABiAAD0AAAGAAAmBWoXBWhBBWgNBWfjAABiAAD0AAAGBWnVBWmNBWljAABiAAD0AAAGAAAmAAAgAAAyBWwPBWvTBWujAABOAAD0AAAYAAAkBdxFBbmBBZvRBYoLBX3hBXODBW5fAAA-BXNVBXCJBW9PAAAMBW_ZAABCBXBTAACwAABsBXETAACwBXKZBXHPAAAiBXJNAABAAAASBXMNAABAAACKAAFeBX2XBXjVBXYJBXTPAAAMBXVZAABCBXXTAADkAABsBXaTAADkBXgZBXdPAAAiBXfNAADoAAASBXiNAADoAACKBX1fBXsJBXnPAAAMBXpZAAFsBXrTAADeAABsBXuNAADqBX0ZBXxPAAEyBXzTAADeAAASAACKAAFeAAAsBYVjBYCfBX7JAACGBX9PAACgBX_NAADqBYBTAADeAAASBYUVBYLJBYGPAAAMBYKDBYJXAAAWAAFOAAFQBYTDBYQPBYPXAAAWAAFOBYSXAAAWAAFOAAFQAAFeBYnXBYmDBYlZBYaVAAAWBYkfBYdJAACCBYfTAADeBYhNAADqBYjPAAAaAAASAAFeAAD0AAFQAAFOBZuNBZNJBY8hBY1DBYufAAA-BY0VBYxZAAHWBYzjAABiAAD0AAFeBY7XBY4ZAAGkBY6jAABiAAD0AAAsBZGfBY_jAABiBZFZBZEDBZDXAAHUAAFOAAFQAAD0BZMDBZLXBZKVAAAWAAFeAAFOAAFQBZtZBZghBZfjBZWPBZTDAAByBZVXAAA6AAAsBZcDBZZfAAA-BZbVAABSAAFeBZeXAAA6AAAsAAEgBZsXBZrDBZkPAAAaBZmVAAAWBZqfBZpTAADeAAEWAAFeAAFQAAFOAAAyAAAGBbZZBbYTBanhBaULBZ9PBZ2XAAGeBZ8DBZ5VAAHYBZ7fAAA-AAFeAAAsBaHfBaADAAA-BaGXBaDJAAFsBaFNAADqAAEUAAAsBaTVBaKJAABCBaODBaNNAABAAAEUBaSXBaRNAADoAAEUAAAsAAFeBamNBahjBaYXAAA6BagDBabVAABSBadJAABiBafPAABOAAAMAAAsBalJBakPAAASAADSAAEgAAAGBbJNBa6fBaxPBasLAADqBauJAAASBawjAABOAAEgBa5jBa0JAABiBa4DBa3XAACcAAFOAAFQAADSBbIVBbDPBa-JAAASBbCXBbBDAAAWAAFQAAFOBbHXBbGDAAAWAAFQAAFOAAFeBbXLBbWXBbVDBbOVAAAWBbUfBbRPAAH4BbTJAACCAAEUAAFeAAFQAAFOAAAGAAAYBblPBbkTBbfLBbejAABOAAD0BbjJBbiNAAASAAAGAAAyAAAYAAAkBdwVBdvfBc-ZBcXhBbsXAAAoBcETBb5NBb4DBbxJAAGoBbzPAAGgBb1LAABABb3RAACwAAAMAAAsBcDLBcCDBb9PAAGgBb_JAAFoBcBRAACwAAEUAAAsAAAGBcWRBcVDBcOLBcJJAAFoBcLPAAE4BcNNAABAAAASBcUNBcRJAAGoBcTPAAE4AAEWAAAGAAAsAAAYBc9DBc8XBctLBckRBcdJAACCBcfPAAAaBchNAADIBcjTAAC0AAASBcsTBcnPAAGgBcpJAACCBcrNAADIAAEUAAAYBc7NBcwJAAGoBc2RBczPAAAaBc1TAAC0AAEWBc6TBc5PAAGgAAAMAAAYAAAGAAFOAAFQBdoRBdhLBdQDBdPjBdIJBdFPAAAMBdHTAADGAABsBdONBdLPAADEBdNTAABmAABsAACKAAD0BdgjBdfXBdYJBdVPAAAMBdXTAADGAABsBdeNBdbPAADEBddTAABmAABsAACKAAAsAAD0BdnJBdmNBdljAABiAAD0AAAGAAAyBduPBdtTBdsjAABOAAD0AAAYAAAkAAFgAAB6AAAACSgbB2vlBr2dBk3HBd4FAAAABgEBBd7VAAB6Bd9fAAFgBevZBeGRBeBPAAAkBeDTAAAYBeFjAAD0AABOBeOLBeJJAAAyBeLNAAAGBeNjAAD0AABiBegDBeRjAAD0BeTXAAAsBebJBeWNAACKBeaPBeZTAABsAABmAADEBefPBeeTAABsAADGAAAMBeijAAD0BeqJBelNAACKBepPBeoTAABsAABmAADEBeuPBetTAABsAADGAAAMBfXhBeyDAAFQBe0XAAFOBfELBe3NAAAGBfDJBe-RBe7TAAAYBe9PAAAMAAGgBfCPBfBTAAEWAAC0AAAaAAGoBfORBfHTAAAYBfNPBfMJBfLNAAEUAADIAACCAAGgBfWJBfVPBfUNBfTTAAASAAC0AADIAAAaAACCBgDXBfsTBfbRAAAYBfdDAAAsBflLBfgNAAAGBfkJBfjPAAEWAAE4AAGoBfrJBfqPBfpNAAASAABAAAE4AAFoBf4NBfvLAAAGBfxDAAAsBf3PBf2JBf1RAAEUAACwAAFoAAGgBf6DAAAsBgCJBgBPBgALBf_RAAAMAACwAABAAAGgAAGoAAAoBh8RBgTZBgIPAAAkBgKTAAAYBgQLBgNJAAAyBgPNAAAGAAASBgSjAAD0AABOBgVTAAAYBhHhBgmNBgZLAAAGBgbXAAFOBgdDAAFQBglVBggfAAFeBgkPBgjJAAEUAACCAAH4AAAWBg2fBgpVAAFeBgvPBgsXAAFOBguDAAFQAAAWBg1JBgyXAAFOBg0DAAFQAAAWAAASBhAPBg5jAADSBg_JBg8DAAFQBg-XAAFOAACcAABiBhGLBhFJBhEjAAEgAABOAAASAADqBhbLBhKNAAAGBhQjBhNJAAEgBhPPAADSAAASBhaXBhTDAAAsBhZVBhYJBhXPAAAMAABOAABiAABSAAA6BhzPBhqfBhfVAAFeBhpJBhmDBhjXAAAsBhlNAAEUAADoBhoNAAEUAABAAABCBhyDBhtXAAAsBhxJBhwNAAEUAADqAAFsAAA-Bh7XBh2DAAAsBh6VBh5fAAFeAAA-AAHYAAGeBjELBh_NAAAGBihJBiCZAAAyBiQhBiFXAAFOBiHDAAFQBiPPBiOVBiLfAAFeBiNTAAEWAADeAAAWAAAaBiSjAAEgBicPBiXDBiWXAAAsAAA6BibfBiaVAAFeAABSAAA-BigDBifXAAAsAAA6AAByBizhBiqfBilDAAFQBinXAAFOBipVAAFeAAAWBiyjBitZAAD0BivDAAFQBixXAAFOAAHUAABiBi7DBi2XAAAsBi6ZBi5jAAD0AABiAAGkBjDfBi-VAAFeBjCZBjBjAAD0AABiAAHWAAA-Bj2hBjZjBjIXAAFOBjKDAAFQBjMZAAD0BjYVBjPfAAFeBjXJBjWTBjVNBjUPAAASAAAaAADqAADeAACCAAAWBjtfBjcVAAFeBjmJBjfDAAFQBjjPBjiXAAFOAAAWBjlXAAFOAAAWBjsPBjpDAAFQBjrXAAFOAAAWAAAMBj1JBj0PBjzNBjyTAAASAADeAADqAACgAACGBkgDBj5XAAAsBkNVBj8fAAFeBkGJBkFNBkAZAACKBkEPBkDTAAASAADeAAEyAADqBkMPBkLZBkKTAABsAADeAAFsAAAMBkZJBkYTBkTZBkSNAACKAADoBkXPBkWNAAASAADoAAAiAADkBkfPBkeZBkdTAABsAADkAABCAAAMBk2fBkjVAAFeBkvJBkuTBkpZBkoNAACKAABABktPBksNAAASAABAAAAiAACwBk1PBk0ZBkzTAABsAACwAABCAAAMAAA-BmnZBlARBk7PAAAkBk9TAAAYBk_jAAD0AABOBlmLBlDJAAAyBlhFBlUDBlHXAAAgBlPBBlKVAAAmBlMNAAAGBlOjAAD0AABiBlRNAAAGBlTjAAD0AABiBlcBBlXVAAAmBlZNAAAGBlbjAAD0AABiBleNAAAGBlgjAAD0AABiBljNAAAGBlljAAD0AABiBmgFBlpjAAD0BmFDBl8BBltVAAAmBlvXAAAgBl3JBlyNAACKBl2PBl1TAABsAABmAADEBl7PBl6TAABsAADGAAAMBl-XAAAgBmEfBmBVAAFeBmDhAADQAADyAAB4BmPBBmIVAAAmBmOhBmLXAAFOBmNfAADaAADwAABcBmffBmehBmZJBmUNAACKBmYPBmXTAABsAABmAADEBmdPBmcTAABsAADGAAAMAABcAAB4BmijAAD0BmmPBmlTAABsAAA0AAFGBnLFBm4DBmrXAAAgBmxVBmuBAAAmBmwfAAFeAAB4BmzhAADQBm3fBm2BAADaAADyAAAoBnCBBm7VAAAmBm9fAADaBnBXBnAhAAFOAABcAADwBnKhBnFXAAFOBnJfBnIVAAFeAAAWAAB4AABcBpZRBnOTAAAYBogPBn9NBnSLAAAGBnohBnVXAAFOBnfVBnYfAAFeBneBBnbDAAEeBndJAAEUAACCAAB4BnhJAAEUBnnfBnmBBnlDAAA-AACCAABCAAGmBnqJAAEUBn0fBnzXBnyDBnvVAAFeBnxBAAFqAABCAABcAAGiBn8VBn7BBn6DBn5XAAAWAAGiAABcAAB4AAGmBoBJBoALAAAMAAAKBoPhBoMfBoFVAAFeBoHXAAFOBoLBBoKDAAA-AACEAABYBoOjAADSAABiBofDBoYfBoXXBoUVAAFeBoWBAAFqAABYAAGkBoeBBodVBocXAAAWAAGkAAGoAAB4AABcBpAhBo3fBokVAAFeBouNBonLAAAGBopXAAFOBotBBosDAAA-AAAeAABKBo2JBo1BBoyXAAFOBo0DAAA-AAAeAABKAAASBo_BBo-VBo7DAAEeBo9XAAFOAAAeAAGgAAB4BpYDBpXXBpSfBpLNBpGLAAAGBpIBAAFqBpKVAAFeAABKBpRJBpOVAAFeBpQBAAFqAABKAAASBpWBBpVVAAAWAAGgAAB4AAGeAABcBq7PBqSNBpdLAAAGBp_hBpsfBphXAAFOBpjVAAFeBpnJBpmTAAASAAA0BprBBpqDAAA-AACCAABCBp-BBp3VBpwDAAEeBpyXAAFOBp2JBp1TAAASAAA0AACCBp5XAAFOBp9JBp8TAAASAAA0AAGmAAB4BqDJBqCTAAASAAA0BqRDBqMBBqLXBqIVAAAWBqKfAAFqAAGmAAGiBqQfBqPVAAFeAABCAAB4AABcBqYJBqXLBqWTAAEWAAA0AAAKBqshBqjfBqcVAAFeBqiBBqfXAAFOBqhDAAA-AACEAABYBqrBBqqVBqnDAAEeBqpXAAFOAACEAAGoAAB4Bq6DBq1BBq0XBqxVAAAWBqzfAAFqAAGoAAGkBq5fBq4VAAFeAABYAAB4AABcBrvNBrWhBrLfBrALAAAGBrCVAAFeBrKJBrFXAAFOBrJBBrIDAAA-AAAaAAAiAAAMBrVVBrUBBrPDAAEeBrRLAAAGBrTXAAFOAAAaAAB4AAGcBruTBrjfBraLAAAGBriXBrhDBreBAAFqBrgVAAFeAAAiAABcAAGaBrtVBrmLAAAGBrsXBrrBBrqDAAAWAABcAAB4AAGaAAGcAAA0Br1JBr0LBrzjAAEgAAFGAAAKAAAOBxgZBr5jAAD0BuhVBr8fAAFeBsyBBr_FAAAmBsbhBsCXAAFOBsEDAAF2BsURBsNLBsMHBsJNAAC2BsLJAAAyAABiAAAsBsTHBsSJBsRNAABYAAC6AAFEAAAsBsaPBsZTBsYHAABKAAAsAACsAAEsBsfDBseXAAAWAACuBsxHBssLBsnRBskNAAC2BsmJAAAyAABiBspNAAC2BsrJAAAyAABiBswJBsvNAABYAABAAAB-AABcBugHBtxFBtSXBs3DAAAgBtFJBtCPBs7LAAAyBs9RAAAkBs_NAAFCBtBTAAAwAABmBtEhAAFOAAA-BtJPBtIhAAFOAAA-BtRNBtMLAAAKBtQRBtPTAAA0AABOAAAMAABiBtgNBtbTBtWJAAFCBtaDBtZhAADQAACuAAA8BtfDBtehAADQAACuAAA8BtwJBtrPBtkTAAAwBtqDBtnLAAAyBtpRAAAkAABmAAA8BtvDBtuhAADQAACuAAA8AABiBuLLBt8RBt1JAAAyBt7NBt4PAAAkBt6TAABmAABOAABiBt-JAAAyBuKNBuFDBuEPBuDTAAEqAADeAACgBuJPBuITAAEqAADeAACgAABiBufNBueJBuTRBuQPAAAkBuSTAAFAAABOBuZDBuYPBuXTAAASAADeAACgBudPBucTAAASAADeAACgAACGAADqAAB4BwJXBukhAAFOBvEDBunFAAAgBurBBuqfAAFqAACmBu9RBu8HBuzJBuwTAAH6BuyPAAAkAABOBu7NBu6LBu3PAAAkBu5TAABmAABOAAEiAABiAAE-BvDPBvCTBvBHAAAeAAE-AAEoAAEmBwIHBvlFBvUNBvPTBvKJAAFCBvOBBvNfAADaAACmAAH8BvTBBvSfAADaAACmAAH8BvkJBvfPBvYTAAAwBveBBvbLAAAyBvdRAAAkAABmAAH8BvjBBvifAADaAACmAAH8AABiBwHBBv2LBvpJAAAyBv1NBvwRBvtTAABmBvvPAAAkAABOBv0PBvzTAAEqAACwAAByAABiBwGNBv_RBv-JBv7PAAAkBv9TAAFAAABOAAB-BwFJBwEPBwDTAAASAACwAAByAAB-AABAAAH8AABcBxffBxehBw1DBwOBAAA-BwQFAADQBwiRBwZLBwUJAAAyBwYNBwXHAAEAAAE-AABiBwhNBwgJBwdPAAAkBwfTAAFAAABOAAEiAAEkBwsLBwrHBwqPBwnJAAAyBwpNAAEAAABiAAEmAAE-Bw0PBwzNBwyTBwxJAAASAAEiAAEoAAEkAAEmBxdBBw4FAADaBxKRBxBLBw8JAAAyBxANBw_HAAD6AAAsAABiBxJNBxIJBxFPAAAkBxHTAAFAAABOAAFEAAC6BxULBxTPBxSTBxPJAAAyBxRNAAEqAABiAACsAAEsBxcPBxbNBxaTBxZJAAASAAFEAACsAAC6AAEsAAAWAACuAACmBzwVByTXBxkfAAFeBx8BBxnhAAFOBxpDAAAWBx7jBxsFAAAmBx0RBxzHBxwPAADSBxyTAAC-AABsAABcBx6PBx5HBx4TAAIOAACwAABcAAIAAAFKBySjBx_hAAFOByRDByCFAAAgByKRByJHByGPAADSByITAAH6AABsAAB4ByQPByPTByOHAAIQAAB4AADeAAH-AAA-AAFKBzvhBzEDByXFAADQBzDjBy-HBybBAAF2ByrPByeRAADSBygTAABuBymLByjJAAEgBylNAAEAAACKByqNBypJAACAAACWAABmBy1JByuLAAEgBywNAACABy0RByzTAAEIAABsAAEuBy9NBy8TBy5RAAEIBy7LAAEAAAAMAABsAACKBzAfAAFeBzCBAAF2AAB4AAFKBzGfAAFeBzuBBzJFAAAmBztHBzcLBzTRBzSjBzPPAADSBzRTAAC-AABsAAFKBzbPBzWNAAC2BzaJBzZjAAEgAAFKAACKAAAaBzsJBznPBziTBzhjAAIOAAFKBzmRBzljAADSAAFKAACsBzrRBzqTAAC-AABsAAAaAACCAAAsAAA8AACuB2ufB1NBB0cXBz1FAADaB0bjB0WHB0BPBz6RAADSBz8TAACiBz-hAAFOB0ADAAFqAACwB0DDAAFqB0NJB0GLAAEgB0INAACMB0MRB0LTAAD2AABsAAEuB0VNB0UTB0RRAAD2B0TLAAD6AAAMAABsAACKB0YhAAFOB0aDAAFqAABcAAFKB1MjB0fFAADaB1HHB04PB0tJB0kLAAEgB0mNAACMB0sDB0pTAACiB0rRAADSAABmAAC6B03NB0wRAADSB0yTAACiB02DB01LAAD6AACWAACsAACKB1GTB07RAAD2B1FDB1ANB0_hAAA-AACuB1EJB1DLAAEgAAEuAACKAAAaAABsB1LDB1KhAAA-AACuAAAsAAFKB2JhB1YFB1XHB1WjB1TDAADQB1VXAAFOAAAWAAFKAAE-B2IHB2HjB1yRB1nLB1ePAADSB1gJAAEgB1mTB1jDAAEIB1lNAABmAACKAABsB1pPAADSB1xNB1uDB1tTAAEIAABsB1wXAAFOAAAWAAEkB1-LB11JAAEgB19TB16DB15PAABuAAAiB18XAAFOAAAWAAEoB2GTB2FPB2CDAABuB2EXAAFOAAAWAAAiAAEoAAFKAAE-B2tXB2sDB2NFAAAgB2XRB2WHB2VjB2SPAADSB2UTAAH6AABsAAFKAAE-B2rPB2gJB2fTB2ejB2dHAAIQAAE-AAFKAAEoB2qLB2pNB2oHB2nTB2mjAAIQAAFKAAEoAAE-AACKAABCAAAiAAH8AACuAACmCD7FB-adB2zHAAAAB6bLB3oZB23JAAAyB25NAAHGB2_PB28RAAAkB2-TAABsAADUB3njB3mRB3TBB3KDB3FVAAAmB3HXAAAgB3JTAAAYAAASB3MVAAAmB3OfAACoB3SXB3RTAAAYAAASAADsB3dDB3WXAAAgB3YhAAA4B3cVB3bTAAAYAAASAADuB3lfB3gVAAA2B3kXB3jTAAAYAAASAAAWAAB4AAHIAABiB4cXB3rDAAAgB4bhB4OjB3vJAAGWB39BB3yNAAHGB34RB31PAAFWB33TAAAYAAASB38PB37TAAFYAADUAAHIB4FRB4ATAAAYB4CPAAFWB4ENAAHGAAASB4NfB4INAAHGB4MPB4LTAAFYAADUAAHIAAB4B4WBB4RNAAHGB4TVAAAmB4VfAAGCAAA2B4afB4ZVAAAoAAHuAAB4AABcB5GVB4fNAAHGB49JB4sRB4njB4kfAAGSB4mBAAAmAAB4B4pTAAAYB4rPAAAMAABOB4yjB4vfAAGSB4xBAAAmAAB4B48PB47DB42BAAAmB46fB45hAAAqAAA6AAB4AAH2AADSB5FDB5EhB5BBAAAmB5DfAAAqAAB4AAGkAACEB6CBB5xDB5cfB5LhAAA-B5TRB5SjB5PNAAHGB5RJAACGAAGkAAA6B5bPB5WNAAHGB5aJB5ZjAACGAAA6AAGkAAHwB5mRB5fNAAHGB5lJB5khB5jjAAB-AAA2AAAoAAGoB5wPB5pNAAHGB5vJB5uhB5tjAAB-AAA2AAAoAAGoAAHqB6BfB6AjB55RB52NAAHGB54JAACGAACEB5_PB58NAAHGB5-JAACGAACEAAHyAAH2AADsB6ahB6ZfB6ORB6HNAAHGB6NJB6MDB6LjAAB-AAHuAAAWAABYB6YPB6RNAAHGB6XDB6WJB6VjAAB-AAHuAABYAAAWAAHsAAB4AADuB89RB7mDB6fXAAAgB7FBB6sZB6jVAAAmB6lPAAAkB6nTAAAYB6rJB6qNAACKAAAIAAFSB6uVAAAmB66fB6xhAAA-B65JB60TAAAYB64PB63jAACgAAA6AAGeAAHMB7EJB69TAAAYB7DPB7ChB7BjAAByAAA2AAAoAAGgAAHOB7PZB7ONB7JTAAAYB7LPAAAkB7NJAACKAAFSAAAIB7bVB7afB7ThAAAqB7ZJB7YjB7XNAAGwAAAIAAA6AAHMAAB4B7lhB7kJB7fTAAAYB7jPB7ijAAByAAHuAABKAAHQAADuB8WBB7pVAAAmB8BXB8AhB71jB7uPAAFWB70NB7xJAAFUB7zTAAAYAAFSAAAIB7_JB74TAAAYB7-PB77ZAAAkB79fAAGCAAA2AABOAAEgAABcB8VfB8MZB8LNB8GTAAAYB8IPAAAkB8KJAACKAAFSAAAIB8UJB8PTAAAYB8TPB8SjAACgAAH2AAAeAAH0AADsB88hB87fB8kZB8fjB8cXAAA6B8eVAAA2AAAWB8jJB8iNAACKAAAIAAEgB8wXB8tjB8oVAAAoB8sJB8rNAAFUAAAIAAHQB8vVAAAoAAHuB86JB8zTAAAYB85VB84jB83NAAGwAAAIAAH2AAAWAAH0AAB4AABcB-ZNB-YTB9rJB9CZAACKB9UXB9JjB9GhAAFUB9IDAAAgAABcB9RVB9MBAAAmB9ODAAAgB9QPAAASAADSB9TPAAASAADSB9gVB9XPAAASB9fjB9eDB9bBAAAmB9dfAAGwAAB4AAHyAADSB9iPAAASB9qBB9pDB9ofB9nhAAA-AAHwAAHqAAHyAAHsB9vZB9uPAABsAAAMB-FXB98VB9zBAAAmB91DAAAgB97hB96PB95fAAAoAAB4AAAMAABcB-EBB-DfB-AhAAGCB-CDAAAgAABcAAHOAAHQB-PVB-ODB-NhB-KBAAAmB-MfAAAqAAB4AAHMAAH0B-XBB-WDB-VfB-UhAAA-AAHMAAHOAAH0AAHQAADUAAAICBYZB-_HB-uNB-fJAAFCB-nTB-iPAAAwB-kRAAA0B-mLAAAKAAAMB-tRB-qPAAAkB-sLAAAKAAEWAABGB--LB-xJAAAyB-3PB-0RAAAkB-2TAAAwAABGB-9RB-8jB-7TAAA0AAASAABiAAEUAAAGCAdBB_0DB_HjB_EfAACoB_GVAAAmAACmB_fLB_KJAAAyB_WPB_NVAAAmB_PXAAAgB_VNB_SRAAAkB_UTAAEqAABGAABiB_eNB_dRB_aVAAAmB_cTAABmAABOAADSAABiB_pRB_oNB_jPAAAkB_nJB_mTAAFAAABOAAEgAAAGB_zNB_yTB_tVAAAmB_xJB_wPAAASAADSAAEgAABGAAAGCAchB_3VAAAmCAbfB_6jAACoCAILB__RB_-XAAGCAAAsCAHTCACJAAAyCAGNCAFPAAEqAADSAABiAABGCASRCARNCAMPAAAkCAQJCAPTAAFAAABOAAEgAAAGCAaNCAZTCAYJCAXPAAASAADSAAEgAABGAAAGAACmAABcCBXfCBShCAjjCAiVAAA2AAE-CA7LCAyRCApDCAoVAAAqAAE-CArJAAAyCAxNCAuPAAAkCAwTAABmAABOAABiCA6TCA1JAAAyCA5NCA4PAAEqAADSAABiAABGCBFRCBENCA_PAAAkCBDJCBCTAAFAAABOAAEgAAAGCBRNCBQTCBPVCBKDAAAqCBOJCBNPAAASAADSAAEgAAE-AABGAAAGCBWDCBVXAAAgAACuAABcAAB4CB-HCB9jCBuRCBlLCBeTAAA0CBkPCBhJAAAMCBjNAAAKAACKAABsCBtJCBsNCBpPAAAOCBrTAAA0AABsAAAGAAIMCB8PCB7TCB2NCBzJAAASCB1LAAAKAAIMCB6LCB5JAAAuAACKAAAGAABGAAICAAFKCDUBCCzDCCyjCCXLCCEVAAAmCCWfCCHhAAA-CCNRCCKJAACGCCMXAAAgAACuCCVPCCUTCCRJAACGCCTNAAF6AACKAABGAAICAACmCCnRCCaVAAAmCCmfCCdhAAA-CClJCCkNCChPAACgCCjTAAFuAABsAAAGAAIMAACmCCxJCCwTCCvNCCsVAAAmCCuPAAASAAICAAAGAABGAAIMAAFKCDTXCDShCDRjCC8LCC5VAAAmCC7fAAGCAACmCDIRCC_PAAFWCDHJCDGNCDDVAAAmCDFfAAGCAACmAAAGAAIMCDQNCDPTCDMVAAAmCDOfAAGCAACmAABGAAAGAAFKAABcAAAsCD6VCD5fCD0DCDzjCDeLCDbXAAAgCDdhAAAqAACuCDqRCDhPAAGGCDpJCDoNCDlXAAAgCDnhAAAqAACuAAAGAAIMCDyNCDxTCDuXAAAgCDwhAAAqAACuAABGAAAGAAFKCD4hCD3XAAAoAAAsAABcAAB4AAE-CSfHCK8dCIDBCEAVAAB6CFUZCEpTCEUNCEFJAACKCEHPAABsCEJRAAAYCETjCEQDCENXAAAsCEPLAAHGAAAMCESLAAHGAAAMAADSCEWPAABsCEYRAAAYCEojCEhDCEcXAAAsCEgJCEfLAAAyAAAIAAHICEnhCEkXAAA6CEmfAACqAADMAADQAADSCE_NCEsJAACKCEuLAAHGCE-jCE3DCEyXAAAsCE2PCE1RAAAkAADUAAFSCE9hCE6XAAA6CE8fAACqAADMAADQAAEgCFTLCFSRCFDJAAAyCFRjCFMhCFHXAAA6CFJDAACyCFLPAAAkAAASCFQDCFPPAAAkAAASAADQAABiAADUAAAICGcXCF5jCF2hCFnNCFaJAAFUCFiTCFdPAAFYCFfRAAAYCFhfAAHmAAHqCFkfAAHmCFmLAAHGAAHOCFvTCFqPAAFYCFsRAAAYCFufAAHmAAHqCFxfAAHmCF1JCF0LAAGWAAAIAAGoCF4DAAAsAADQCGHRCF8TAAAYCGGfCF_DAAAsCGDLCGChAAHmAADQCGFhAAHmAADQAAA2CGbPCGSLCGLDAAAsCGNNAAHGCGRhCGQfAAHmAAA2AADQCGaJCGVDAAAsCGZNCGYTAAASAADUAAAIAAEgAADSCHgDCG_fCGghAAA-CG-jCGtNCGoTCGlLAAHGCGnJAACMAAHMCGqLAAHGCGsJAACMAAHMCG1TCG0JCGxRAAAYCGzPAACiAAHwAAGkCG9JCG8RCG7LCG6PAAAMAAGeAAAIAADUAAGkAAA6CHfjCHehCHNNCHITCHFLAAHGCHHJAACAAAHOCHKLAAHGCHMJAACAAAHOCHVTCHUJCHRRAAAYCHTPAABuAAHqAAGoCHdJCHcRCHbLCHaPAAAMAAGgAAAIAADUAAGoAAAoAAA2CICfCIBjCHwNCHpTCHmLAAHGCHoJAACMAACCCHvPCHsLAAHGCHuJAACMAACCAAIECH4TCH3JCH0RAAAYCH2PAACiAAAaAAHSCIAJCH_PCH-LCH9RAAAMAADUAAAIAAIEAAHSAAIKAADMCI7ZCIaRCIPLCIITAAAYCIKPAAAkCIMJAAAyCIONAAHGAAASCIZNCISJAACKCIYjCIVPAAAkCIXTAAAYAAFSAAEgAAAICI6TCIdPAABsCI5jCIsNCIhJAACKCInDCIkhAACyCImLAAHGAAAMCIrfCIqLAAHGAAAMAADaCI4fCIzhCIyJCIxLAAAyAAAIAAHICI3JCI2LAAAyAAAIAAHIAADaAADSAADUCJhVCJgfCJPDCJAXAAAsCJChAAHoCJOjCJJJCJGLAAGSCJINAAGwAAAICJNLCJMNAAHGAAGkAAHMAAA6CJfhCJSXAAAoCJejCJZNCJWLAAHGCJYJAAGwAACCCJdJCJcLAAGSAAAIAAHSAAIKAADQAADaCKPXCKOjCJ7NCJwTCJthCJoJAAFUCJqRAAAYCJsPAAFYAAAiCJvDAAAsAADQCJ6PCJ3hCJ0JAAFUCJ2LAAHGAABCCJ5DAAAsAADQAAIGCKFTCKEJCJ_DAAAsCKDhCKCLAAGWAAAIAADQAAHKCKNJCKMPCKLLCKKRAAAMAADUAAAIAAIGAAHKAAIICK7hCK6fCKnNCKcTCKVLAAHGCKbJCKaDCKZjAACAAAIIAAAWAABCCKmPCKfLAAHGCKlJCKkDCKjjAACAAAIIAAAWAABCAAIGCK5JCK0PCKzDCKyLCKtRAAAMCKxTCKwjAABuAAIIAADUAAAIAAAWCK4TCK3RAAAYAAAiAAIGAAHKAADaAADYCPURCNZLCMYZCLxVCLCJAAAyCLEPAAAkCLaXCLPTCLIBAAC-CLOfCLLhAAAoCLNDAAH6AADQAADaCLZjCLSfAAA2CLYBCLVDAAAWCLXNAAC2AAASAADaAABOCLmNCLdBAAC2CLlDCLgTAABmCLkfCLjjAAA2AABOAADaAAEaCLwjCLvDCLsBCLrhAABSAACuCLufAAA2AADaAAEaAABiCMLXCL0JAAAyCL2PAAAkCMKBCMBTCL6DAAH6CL8NAABmCMAjCL_hAAA6AADQAABiCMJjCMIfCMFDAACcCMHhAAA6AADQAACmAABOAAEcCMXBCMWfCMPJAAAyCMRPAAAkCMVhCMUDAAA-AAEaAACuAACmAAEcCNYjCNHVCMwXCMlPCMefAAGGCMghAAFWCMkBCMjDAAAWAADQAADaCMvTCMoBAAC-CMufCMrJAAGSCMtNAABmAACKAADaAABsCNGDCM7NCM0TAABmCM6PCM3fAAGGCM5hAAHaAACuAABsCNFJCM-PAAAMCNETCNBBAAC-CNDfAAGSAADaAABsAACKAAEaCNXBCNWfCNPJCNMTAAHACNOPAAAMAABsCNVNCNSPAAHcCNUTAABmAABsAACKAACmAAEcAAFKCPTNCOyJCODZCNwVCNfBAABYCNnDCNiXAACECNmfCNlhAACaAACuAADaCNvfCNqPAAAkCNuXCNthAAAoAADQAAEaAADaCN6XCNzDAACECN5BCN4hCN3fAACOAACmAADQAAEcCOCBCOBfCOADCN_hAAA-AACuAAEaAACmAAEcCOxjCOaBCORDCOIfAACMCOQVCOLTAAC-CONXAAAWCOPhAACAAACuAACmCOZXCOUfAACMCOYVCOXhAAG-AADQAACmAAEaCOmDCOlVCOkfCOfXAAHCCOhPAAGGCOjhAACAAACuAADaAAEcCOwVCOvXCOufCOrPAAGGCOthAAAoAADQAADaAAEaAAEcAAFKCPSZCO1PAAAkCPRTCPKBCPBDCO6VAAC-CO8XAAH6CPAfCO_hAAA-AACuAACmCPJXCPIhCPFVAAC-CPHjAAA6AAEgAADQAAEaCPQVCPPfCPOjAAA2AAEgAADaAAEcAAEWAAIMAAAGCSeTCRjPCQaNCQJVCPuZCPbBAABKCPlDCPkfCPfjAAA2CPhJAAASCPjLAAEqAAEgAADaCPtfCPoLAAEqCPsXCPrhAAAoAADQAAEaAADaCQIjCPxJAAASCP_XCP4BCP1DAAAWCP3LAAC2AAIMCP-fCP7DAAFcCP9LAAFIAAIMAADaCQHLCQCBAAC2CQGDCQFfAAFIAADaAAEaAAIMAAFKCQZBCQYfCQNjAACiCQXZCQQJAAASCQUDCQTLAAEqAAEgCQWLAAEqAAEgAAFKAACmAAEcCRiLCRHZCQ0VCQrXCQkjCQhfAAA2CQjBAABKAADaCQmBAABKCQoDAAAeCQqJAAAyAABiCQzDCQyhCQvfAACeCQxBAABKAADaAACuAAEaCQ-XCQ9BCQ8fCQ5hAACSCQ7DAAAeAADQAACmAAEcCRGBCRFfCREhCRDDAAA-AAEaAACuAACmAAEcCRhjCRcVCRXXCRQfCRNhAAAoCRPDAAFcAADQCRWBCRThAAG8CRVDAAAWAADQAADaCRbDCRahAABuAACuAAEaCRgBCRffAACiAACmAAEcAAFKAAAGCSdZCSYNCSXjCSAVCRtJCRqBAABYCRsfAAA2AADaCR3XCRwfAAA2CR2BCRzDAAAWCR1LAAC2AAAMAADaCR_DCR8BCR7hAABSAACuCR-fAAA2AADaAAEaCSWBCSNXCSGJCSFfAACMAACmCSMfCSJDAACcCSLhAAA6AADQAACmCSVfCSUDCSRJAACMCSThAAA-AACuAAEaAACmAAEcAADSCScLCSbJAAAyAAEUAAAGAAICAABGAADWCwEFCcflCU8dCSlHAABWCUlVCSoBAAEcCTgDCSrXAAEaCS_JCSyLCSvZAAIMCSxhAADQAABUCS6RCS3PCS2NAAEUAAAECS5hAADQAABUCS-NCS9hAADQAABUAAAECTRNCTCLAAAGCTQjCTJRCTGPAADSCTITAABGAABqCTPZCTOPCTNTAABsAAAUAAAMAAAyAABkCTfZCTejCTZPCTWRAADSCTYTAABsAAAUCTdRCTcTAABGAAASAAAQAABiAACkCT-JCTvPCToRCTlLAAAMCTnNAAEUAAAECTuTCTrLAAEWCTtNAAASAAAEAAAUCT9XCT4jCTzLAAEgCT3NCT2fAAGwAAB4AAAECT8TCT7RAABGAABMAABOAABaCUWNCULRCUCLAAAGCUKhCUJZCUGPAAICCUITAABGAABqAAAyAABcCUNLAAAGCUVTCUUhCUTZCUSPAABsAAAMAAAyAABcAAAUCUkZCUjjCUeRCUbPAADSCUdfAAA2AAB4CUiTCUhfAAA2AAB4AAAUAABiAACkCU3DCUsLCUpXAAEaCUrhAADQAABUCUyRCUvXAAEaCUxhAADQAABUCU2BCU1fAADaAACIAAE8CU7BCU6fAADaAACIAAE8CYKjCWvHCVwNCVBJAAGUCVJTCVEPAAFaCVGLAAAKCVIRAAA0AAAMCVvRCVMPAADSCVuZCVdhCVWVCVRBAAIICVTDAADQCVVLAAAKAABqCVcfCVZDAADQCVbLAAAKAABqAACICVtXCVmVCVhfAAA2CVjBAAIICVlDAAIKAAA-CVsfCVpBAADaCVrDAAIKAAB2AACIAABUAABsAAAUCWqZCWpLCWMhCV1JAAEgCWHRCV4PAADSCWAVCV7BAAIICV9DAADQCV_TAAA0AAASCWGfCWDDAADQCWFTAAA0AAASAACICWLTCWKPAAFaAAAQAAAUCWWfCWPBAADaCWVXCWSDAAIKCWUVAAA2AAB2AABUCWoVCWnXCWaJAAEgCWgPCWdRAADSCWfTAAFaAAAUCWmRCWjBAAIICWlDAAIKAAA-AAAQAABUAACIAAAECWuJCWtLAAEgAAAEAACKCYFVCYAXCW3ZCW0BAAIICW2fAAA2AAB4CXdJCW6LAAEgCXcNCXNRCXCBCW_hAADYCXBDAAAWAABcCXGDCXFfAADMAAB4CXIPAADSCXMfCXLhAAAoAABcAAB4CXbTCXUBCXRDAAAWCXThAADYAABcCXafCXXDAADMCXZPAAASAAAkAAB4AAAUAAAECX_NCXwRCXhPAADSCXnBCXkDAAAWCXmhAADYAABcCXvfCXqDAADMCXuLCXtTAABmAABsAAAyAAB4CX-TCX3BCX0hAADYCX2DAAAWAABcCX9fCX6DAADMCX8hAAAoAABcAAB4AAAUAACKCYEDCYDhAADQAABUAAAsCYJBCYIfAADaAACIAAB6CceZCbTVCaOXCZTLCYmJCYRBAABCCYTDAACCCYdRCYWPAAAMCYYfAAHOCYcHCYbTAAA0AABOAAB4CYlTCYgfAAHOCYkHCYjPAAAuAABMAAB4AAAUCY6RCYzPCYqBAAAiCYsDAAAaCYufAAHqCYyHCYxNAAAKAABiAAB4CY5NCY2HAAAKCY4TAABmAABOAABiCZSTCZRNCZEBCY_DAAAWCZBHAAAKCZDhAADYAABcCZKDCZHHAAAKCZJfAADMAAB4CZMHAAAKCZQfCZPhAAAoAABcAAB4AABiAAAUCZ7RCZiPCZXBAAAiCZZDAAAaCZhNCZcfAAHqCZgHCZfJAAAOAABkAAB4AAAECZ6NCZ5TCZsBCZnDAAAWCZpHAAA0CZrhAADYAABcCZyDCZvHAAA0CZxfAADMAAB4CZ0HAAA0CZ4fCZ3hAAAoAABcAAB4AABOAAAECaNNCaMTCaLJCaEBCaBDAAAWCaDPAAASAABMCaIDCaHPAAASAABMCaKPAAASAABMAABkAAAUAAAECbShCaxRCaSDAADQCawHCajLCaaBCaXJAABCCaZNAAAKAABiCacNAAAKCaiJCafPAAAMCahTAAA0AABOAABiCavNCaoBCanJAABYAABkCauJCarPAAAOCatTAAA0AABOAABkAAAEAAAsCbRTCbELCa1DAADQCbDHCa8BCa5JAABCCa7NAAAKAABiCbAJCa_PAAAuAABMCbCNAAAKAABiAAAsCbQNCbHDAADQCbPHCbOJCbLBAABYCbNPAAASAABMAABkAAAsAAAEAAAUAABUCcdfCbWBAADaCccHCcHhCbwLCblRCbcDAADQCbeNAAAKCbkJCbhPAAAMCbjTAAA0AABOAABiCbvTCboDAADQCbsJCbrPAAAuAABMCbuNAAAKAABiAAAUCb8RCb7NCb0DAADQCb6JCb3PAAAOCb5TAAA0AABOAABkAAAECcGNCcFTCcEJCcBDAADQCcDPAAASAABMAABkAAAUAAAECcbXCcaDCcVLCcQRCcNJAACCCcPNAAAKAABiCcUTCcTPAAAeAABMAAAUCcZNCcYJAACEAABkAAAEAAB2AABUAAB6AACIAAFKCnvLCjIRCgNHCckNAAAKCfGJCd1ZCdOVCcpBAABCCc5XCcsDAACCCcudAAB8CcwPAAAMCcyTAAA0Cc4jCc1fAAA2Cc3hAAA6AAA-AABOCdNhCdCDCc9PAAAMCc_TAAA0CdBjAAB-AABOCdEdAAB8CdMfCdHPAAAMCdJTAAA0CdLjAAA2AABOAAA8AABUCdmXCdRDAACCCdlfCdaBCdVPAAAMCdXTAAA0CdZjAACGAABOCdkhCdddAAB8CdfPAAAMCdhTAAA0CdjjAAA6AABOAAB2AACICd0hCdzfCdqPAAAMCdsTAAA0CdyjCdvBAACGCdxDAAB-AAAWAABOAACIAABUCfFjCechCeHfCd6DAAB-Cd8BAACGCd-PAAAMCeATAAA0CeGdCeDVAAGsCeFXAAGqAAAWAABsCebVCeKDAAB-CeSBCeNTAAA0CePPAAAMCeRdAAE-AABsCeaXCeVPAAAMCeXTAAA0CeZdAAGqAABsAAFqAACICfEXCe3VCegTAAA0CeqfCejBAACGCelDAAFwCenPAAAMCepdAAGsAABsCewBCetdAAE-CevPAAAMAABsCe2DCezPAAAMCe1dAAAsAABsAAA-CfDfCe6BAACGCfCDCe9TAAA0Ce_PAAAMCfBdAAAsAABsAAB2AACIAABUAAD0CgMZCfrVCfYXCfVPCfMBAAAiCfODAAAaCfUjCfRfAAA2CfThAAA6AAA-AABiCfXTAAA0AAASCfqhCfnPCfcBAAAiCfgDCffjAAByAABiCfidAABwCfmfCfljAAA2AABiAAA8CfpTAAA0AAASAABUCgLfCf6hCf3PCf2jCfxDAAByCfzBAACgCf1XAAA6AAAWAABiCf5TAAA0AAASCgKXCgBDCf-PAAAaCgATAAA0AAASCgJBCgGPCgFjAACgAABiCgITAAA0AAASAAB2AABUAACIAACkCiJVChQXCgxDCggZCgTBAAAWCgffCgWJAACCCgYPAAAaCgajAAA2CgeNCgdTAABmAABOAABiAAB4CgwjCgjBAAAWCgvfCgmJAAFwCguNCgpPAAFyCgrdAAC6CgtTAABmAABsAACkAAB4AAD0ChPhChMBCg_ZCg2JAABCCg4PAAAiCg6jAAA6Cg-NCg9TAABmAABOAABiChLjChCJAAF0ChKNChFPAAFkChHdAAEkChJTAABmAABsAACkAAD0ChOfAAAoAAB4AABcCiIhCiHDChwjChhBChWJAAB-ChYZAABSChgNChbPAAByChddAAEkChfTAABmAABsAACkChvfChkJAAB-ChmZAAA2ChuNChpPAAByChrTAABmChtdAAFMAABsAACkAAB4CiGZCh7BCh0JAABCCh6NCh3PAAAiCh5TAABmAABOAABiCiFfCh-JAAFoCiENCiBPAAE4CiDTAABmAABOAABiAAB4AAD0AABaAABUCjHBCjGfCjBXCiqjCibDCiQJAACGCiSZAACcCiaNCiVPAACgCiXdAAC6CiZTAABmAABsAACkCiphCieJAACGCigZAAA6CioNCijPAACgCilTAABmCindAAGyAABsAACkAABcCjAZCi1DCiuJAACCCi0NCixPAAAaCizTAABmAABOAABiCi_hCi4JAAFsCi-NCi7PAAEyCi9TAABmAABOAABiAABcAAD0CjFhCjEDAAA-AABaAABUAACIAAE8CnuTCmDPCkAHCjNJAAAuCjPNAAAKCj_ZCjqVCjdXCjUBAABKCjWDAAAeCjcjCjZfAAA2CjbhAAA6AAA-AABiCjphCjgBAABKCjkDCjjjAABuAABiCjofCjnjAAA2AABiAAFqAABUCj-fCj1hCj0jCjvXAAA6CjxBAACiCjzDAABuAAAWAABiCj9XCj4DAAAeCj8BCj7jAACiAABiAAB2AABUAACIAACkClYVCk7XCkcZCkPDCkGNAAE2CkIJAACCCkKBAAAWCkOfCkNjAAA2AABiAAB4CkbhCkYBCkTNAABgCkVJAABCCkXjAAA6AABiCkafAAAoAAB4AABcCk6jCkrNCkkDCkhfAAHeCkjBAAAWAAB4CkqhCknBAAF8CkpfAAAoAAB4AABcCk5JCkyDCkvBAAAWCkxfAAFwAAB4Ck4hCk1BAAF0Ck3fAAAoAAB4AABcAACkAAD0ClXhClWDClPZClGBClBNAABgClDJAABCClFjAABSAABiClOfClJNAAE6ClLJAAFoClNjAAA2AABiAAB4ClVjClSNAAGKClUJAAB-AACkAAD0AABaAABUCmCBCmBfCluhCldDAAA-CltXClmZClhNAAE0CljJAAFsClljAAA6AABiClsjClpNAAF6ClrJAACGAACkAAD0AABaCmAXCl_DCl4ZClzJAACCCl1NAAE2Cl3jAACcAABiCl-jCl7JAACGCl9NAAF6AACkAAD0AABcAABUAACIAAE8CntjCm4VCm3ZCmeJCmTXCmKBAABCCmMDAACCCmOfAAA2CmSHCmRhAAA6AAA-AAB4CmdhCmWDAAB-CmcHCmZBAABCCmbfAAA2AAFqAABaAABUCm2NCmrXCmifAAA2CmkHAAAKCmqBCmnDAAAWCmphAAA6AABcAAB4Cm1hCmuHAAAKCm0DCmxBAABSCmzfAAA2AAB4AABaAABUAAAQAAAkCnsfCnThCnGJCm9BAACGCnFHCnEZCnBXAAA6CnDDAAB-AAAWAAAkAAE8CnSNCnJHAAAKCnRBCnMDAAA-CnQXCnPZAAA6AAAkAABaAAE8AAAQCnrXCngBCnXJAACGCnfNCncDCnbZAACcAAAkCneHAAAKAABcAAAQCnqDCnpHCnkNAAAKCnoJCnnZAACCAAAkAAAQAAE8AAB2AABUAACIAABMAAAUCwDNCtaJCsNRCqCHCpRVCoaZCn3BAABYCoFXCn6DAACECn8PAAAOCoCjCn_fAAA2CoBhAAA6AAA-CoETAAA0AABOCoZhCoQDCoJPAAAOCoLfAACaCoNTAAA0CoPjAACAAABOCoSPAAAOCoYfCoVjAAA2CoXTAAA0AABOAAFqAABUCpQjCo7XCooDCoffAAHCCohhAACACojdAAAsColPAAAOConTAAA0AABsCowBCorTAAA0CotdAAE-CovPAAAOAABsCoyPAAAOCo0TAAA0Co6dCo3fAAGwCo5hAAGuAAA-AABsCpPhCo-DAACACpGBCpBTAAA0CpDPAAAOCpFdAAE-AABsCpOfCpJPAAAOCpLTAAA0CpNdAAGwAABsAAFqAABUAAD0CqBfCpqhCpjjCpWDAACACpYBAACMCpiXCpbPAAAOCpdZAAA6CpfTAAA0CphdAAGuAABsAAAWCppZCpmPAAAOCpoTAAA0AABOAAD0CqAXCp3DCpuZAACECp2jCpxPAAAOCpzTAAA0Cp1dAAAsAABsAAD0Cp_BCp6jAACMCp8PAAAOCp-TAAA0AABOAAB2AABUAACICreVCq1XCqijCqTDCqIBAAAWCqSfCqLZAAA2CqNPAAFyCqPTAAGOCqRdAAGwAABsAAB4CqhhCqWfAAAoCqgBCqZTAAFmCqbZAAA6CqdPAAFkCqfdAAGuAABsAAB4AABcCq0ZCqpDCqmTAAF4CqoPAAAaAABOCqzhCqwBCqtTAABeCqvPAAAiAABOCqyfAAAoAAB4AABcAAD0CrdhCrcDCrNjCrCBCq7ZAABSCq9TAAGMCq_PAAByCrBdAAG2AABsCrMfCrFZAAA2CrHPAAByCrJTAAGMCrLdAAGwAABsAAB4CrbZCrUBCrRTAABeCrTPAAAiAABOCrafCrXPAAE4CrZTAAF-AABOAAB4AAD0AABaAABUCsMBCsLfCsGXCr3jCrsDCrlZAACcCrnPAACgCrpTAAFuCrrdAAG0AABsCr2hCrvZAAA6CrxPAACgCrzTAAFuCr1dAAGuAABsAABcCsFZCr-DCr7PAAAaCr9TAAF4AABOCsEhCsBPAAEyCsDTAAFiAABOAABcAAD0CsKhCsJDAAA-AABaAABUAACIAAE8CtZTCsQPAAASCtYjCs1VCs0ZCslXCsWfAAA2CseHCsZBAABYCsbDAACECsdhAAA6AAA-CsghAAA6CskBCsjDAAAWAABcAAB4CszhCsofAAA2CsuBCsrDAABSCstHAABYAABaCsyDCsxHAACAAAB4AAFqAABUAAAkCtXfCtGhCtFZCs6XAAA6CtAHCs9BAACMCs_DAACAAAAWCtEBCtDDAAA-AABaAAE8AAAkCtWXCtPBCtOZCtLDAACcCtNHAACMAABcAAAkCtVDCtUHCtTZAACEAAAkAAE8AAB2AABUAACIAABMAAAUCwCjCvPTCvOZCuZVCuEXCtzPCtqHCtjBAABKCtlDAAAeCtnfAAA2CtphAAA6AAA-CtsfAAA2CtyBCtvDAAAWCtxhAAA6AABcAAB4Ct1fAAA2Ct_BCt4DAAAWCt-RCt7HAAA0Ct9hAAA6AABcAAAMCuDHCuCRAAA0AAAMAAB4CuYhCuRHCuOPCuJBAABKCuLDAABuCuNfAAA2AAFqCuQRAAA0AAAMCuXDCuUBAABSCuWfAAA2AAB4AABaAABUCvNfCu4hCutBCukPCufXAAA6CuhHAACiCujDAAA-AABaCumXAAA6CuoDAAA-CusHCurRAAA0AAAMAABaCu3HCu0PCuxDAABuCuzXAAA6AAAWCu2RAAA0AAAMAAE8CvMXCvDDCvAHCu9PAAAeCu_RAAA0AAAMCvCBAACcAAE8CvLBCvKHCvHPAACiCvJRAAA0AAAMAABcAAB2AABUAACIAAAyCwBRCwAPCvpVCvoZCvfXCvWBAAAiCvYfAAA2CvaDAAAaCveHCvdhAAA6AAA-AAB4CvnhCviDAAByCvkBAAAiCvmfAAA2AAFqAABUAAAyCv_fCvsBAACgCv2hCv1HCv0ZCvxDAAByCvzXAAA6AAAWAAAyAAE8Cv-HCv9DCv8XCv7ZAAAaAAAyAABUAAB2AAE8AACIAABqAAAUAABkAAAEC7iHC3jhC02fCx5NCxADCwLBAAA-Cw_VCwWJCwPZAACaCwRjAACACwVlCwUdAAFQAAFKAAD0Cw6LCwZlAAEACwtRCwkZCwdPAAHiCwfXAAAoCwhTAABmCwjjAAA2AABOCwsjCwnPAAHaCwpdAAHoCwrTAABmAABsAAD0Cw5TCw0PCwxZAACeCwzjAABuAAD0Cw4jCw3ZAAA2AAAkAABMAAAUCw-jCw9ZAAA2AAAyAABkAAAmCx4XCx1BCxMJCxFZAACOCxHjAACMCxLlCxKdAAFgAAFKAAD0CxwLCxPlAAD6CxjRCxaZCxTPAAEwCxVVAAAoCxXTAABmCxZjAAA6AABOCxijCxdPAAHcCxfdAAHmCxhTAABmAABsAAD0CxvTCxqPCxnZAACSCxpjAACiAAD0CxujCxtZAAA6AAAkAABMAAAUCx0jCxzZAAA6AAAyAABkCx3VAAAoAAAmAAAgC01LCzSZCyvTCyYBCyDPCyAXAACSCyCDAAA-AAAgCyRRCyGDAAA-CyQXCyJJAACQCyLVAAAoCyNdAAHmCyPjAAA6AABiAAAgCyXjCyUXAAA6CyWDAAA-AAAgAABMCyuVCyrDCycPAACeCyiJCyfRAACYCyhjAAA2AABMCyqRCylXAAAoCyndAAHoCypjAAA2AABiAAAQCytXAAAoAAAgAAAmCzRRCzCVCyzXAAAoCy5lCy2JAAHOCy4PAAHqAAASCzBDCy8jAAA2CzAJCy_PAAAMAABOAABiAAAgCzQBCzNXCzGjAAA6CzMJCzJdAAHmCzLPAAAMAABOAABiCzPDAAA-AAAgAAAmAAAUC00JC0LRCzwlCzhTCzYBAAD2CzaDAAEICzcPAAAMCzgVCzfXAAAoAAAgAAAmCztdCzkBAAFgCzmDAAFQCzoPAAAMCzsVCzrXAAAoAAAgAAAmCzvPAAAMAABsC0KjCz9DCz0BAAA-Cz8VCz3TAAG4Cz5dAAHoCz7PAAAMAABsAAAmC0JXC0GBC0BTAAHAC0DdAAHmC0FPAAAMAABsC0IVAAAoAAAmAAAgAAD0C0ldC0WlC0PBAAFgC0RDAAFQC0VPC0UTAAEWAAAUAAAkC0kPC0dBC0aDAAA-C0cXAAHmAAAgC0jVC0gDAAHoC0iXAAAoAAAgAAAmAAAkC0zTC0yPC0xjC0qBAACiC0sDAABuC0wVC0vXAAAoAAAgAAAmAAFKAAAkAAAUAACkAAAEC3iVC3hBC06dAAE-C2aZC1xNC1WTC1JXC1AJAABYC1CPAABKC1EjAAA6C1ILC1HRAABmAABMAABkC1VDC1MJAABYC1OjAABSC1ULC1RRAABmC1TPAABKAABMAABkAAAgC1wRC1ZJAABYC1nLC1gXC1dPAABoC1fjAAA6AABOC1mDC1jPAABoC1ljAABSAABOAAAgC1vjC1uPC1rXAAA6C1tDAABSAAAgAABqAABkAAAUC2ZLC2MTC11PAABKC2DRC18XC15JAABIC17jAAA6AABiC2CDC1_JAABIC2BjAABSAABiAAAgC2LjC2KJC2HXAAA6C2JDAABSAAAgAAAQAABMC2YRC2TjC2QXAAA6C2SDAABSAAAgC2XJC2WPAAAMAABOAABiAAAUAAAEC3GNC2zTC2yjC2nDC2gJAACAC2mLC2jRAABmC2lPAABuAAAkAAAyC2xXC2qJAAG-C2wLC2tRAABmC2vPAAG8AAAkAAAyAAAgAAFKC3FRC3EjC3DPC28JC25DAACAC27XAAG-AAAgC3CLC2_DAAHaC3BXAAHkAAAgAAAyAABsAAFKAAAUC3gLC3fJC3URC3TjC3MPAAAMC3STC3PDAAG4C3RXAAG6AAAgAABsAAFKC3eTC3dPC3cjC3ZDAABuC3bXAAG8AAAgAAFKAAAkAAAUAACKAAAEAAB0AACIC7hDC7gXC5TBC3oVAAAWC5SfC4dNC3sdAAAsC4ETC35ZC3wJAACEC3yjAACcC34LC31RAABmC33PAAAeAABMAABkC4DjC38JAACMC4CLC3_RAABmC4BPAACiAAAkAAAyAAFKC4cRC4TjC4IJAACMC4OLC4LPAAHcC4NZAACcAABsC4SPC4RZAACcAAAyAABqC4bZC4WJAACEC4aLC4ZPAAGAAABOAABkAAFKAAAUC5RLC5CJC41TC4oPC4jlAAD8C4lZAAAeC4njAACiAAD0C4wRC4rdAAAsC4tjAAHAC4vZAACUAAFKC40jC4zZAACcAAAkAABMC5BRC44dAAAsC4-jC47PAAAMC49ZAACcAABsC5APAAAMAABOAAAUC5QZC5LPC5GTAAAeC5KRC5JjAACcAABiAAAUC5PRC5OjAACcAABiAAAQAACkAAAEAACIC7ffC6YNC6XVC5mJC5ZZAACEC5bjAAHCC5hRC5glC5fdAAAsAAFKAAD0C5lPC5kTAAASAAAUAAAkC6KLC57RC5qlAAESC5yZC5tPAAGAC5vTAABmC5xjAAA2AABOC56jC51PAAHgC53TAABmC55dAAAsAABsAAD0C6JTC6EPC5_ZAAAeC6BdAAAsC6DjAAFcAAFKC6IjC6HZAAA2AAAkAABMAAAUC6WjC6PTC6OZAAA2AAAyC6VRC6UPC6TZAAA2AAAyAABqAAAUAABkAAAmC7eLC7HRC64JC6llC6ePAAAMC6iTC6hVAAEOAAAmC6kjAAEgAABOC63VC6uZC6pTAACUC6rPAAAMC6tjAAA2AABOC62jC6xPAAAMC6zTAAHEC61dAAAsAABsAAD0AAAmC7GZC6_PC6-VC69jAAA2AABiAAAmC7FTC7EVC7DjAAA2AABiAAAmAAASAACkC7dTC7UPC7LZAAAeC7TJC7SVC7PjAAFcC7RdAAAsAAFKAAAmAACkC7cZC7bJC7ajC7ZVAAA2AAAmAABMAAAQAAAkAAAUAAAEAAB0AABUAABEAAAC"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0674
