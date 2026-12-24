module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 320, 1984, 1952, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 129, 132, 136, 144, 257, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [129], [132], [136], [257], [260], [513], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨270384, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨332, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨387, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨792, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨596, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨271872, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨6464, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨6932, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨13056, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨148992, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26660, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨272420, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨147504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨274472, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98624, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1320, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨98316, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25188, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨109872, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨12876, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨307212, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨315404, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨11376, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [136]⟩⟩,
  .edge ⟨296204, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨176140, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10816, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12312, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨22040, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207168, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨6156, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨197376, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨99432, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨348160, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨154404, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123992, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335896, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨108568, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨27712, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124968, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295272, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7335, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11812, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨313344, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨303448, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨296000, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19520, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25880, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10260, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨149524, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨400660, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28712, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214272, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20520, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7460, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨98904, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨25384, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6339, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨273472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨148068, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13864, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1124, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨18468, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164620, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨336640, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303884, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨208896, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨181516, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163860, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨460032, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303124, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨29952, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21760, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25684, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨270948, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨180260, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨213348, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170008, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨174080, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29028, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨274788, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329240, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨151576, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨315992, ⟨[(2,7), (3,7), (0,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨315712, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨196948, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨151892, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148564, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119872, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25259, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨213032, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394324, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21580, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26984, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99092, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨10584, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨99620, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨165412, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨120340, ⟨[(0,7), (3,7), (3,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨11020, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨10895, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨206860, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164976, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨27916, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393828, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164416, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨197196, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨7272, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨333860, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328496, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327720, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6744, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨346124, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨346712, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨150080, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨149848, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨18792, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨150284, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨148264, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346900, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨21296, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨117552, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214092, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111168, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨335380, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116776, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨127012, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123684, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118820, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨303680, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨336460, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨328780, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294948, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110612, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨124180, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨336212, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (2,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨12628, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨316180, ⟨[(0,7), (3,7), (2,8), (3,8), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨19988, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨273676, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AakbANrFAFULAB7dAAGXAAAgAAwZAAJHAAByAALJAAAAAAdTAAOVAADIAAQNAAAwAAWhAATfAAEQAAVlAABOAABmAAYRAAAaAAcfAAbjAACmAACoAAAqAAvRAAgVAACeAAohAAjfAAEQAAlNAACwAAnjAACSAADmAAulAArNAACwAAtfAAEcAAB8AAC0AAAKAAyJAAAAABITAA1NAAAwABHRAA4VAADIABAfAA7HAAB-AA9hAAESAA_jAACmAACoABCHAAB-ABGhABFjAABKAACsAAAeAAAWABoHABZhABUNABNVAACIABPfAAAuABRjAADGABTlAADwAAASABWfAAAuABYjAADGAADmABjRABifABdVAAAsABflAAEcABhjAACmAAASAAAeABnfABmjAACmAABKAAAeAB6NABzfAByRABthAAAqABvVAACIABxjAACmAACoAAAKAB5hAB4RAB3jAACqAACsAAAKAAAeAADyAC5lAB-JAAACACUHACJVACCNAACIACERAAAsACGZAAAoACIXAAAiAAAWACLZAAAoACRNACOTAACkACQRAAAGAACgACTXAAAiAABoACiTACXVAAAOACZNAACkACfRACchAACOACeXAAAiAABoAChXAAAiAABoACuVACtRACmNAACIACohAACaACqXAAAiACsZAAB2AADyAAAKAC4jAC3ZACyXAAAiAC2NAC1RAACyAAAKAABoAABEAAAcAEBVADiXAC9NAACIADPZADAHAABIADCTAABgADKfADFhAAAeADHJAABsADJRAAB6AAAKADMRAAB6ADOJAABsAAAKADZfADSJAABsADUjAACuADYHADXhAAAuAABOAAC2ADbTAABgADhRADeHAAAsADgJAABsAAC4AAC6ADkNAACIAEAfAD7ZADsHADpTAACGADrjAAA-AAD4AD0TADvJAAAUADxjAADWADzRAAAaAAD6AD6jAD3JAACWAD5hAACSAAD2AAD4AD_RAD-hAADUAABOAAAWAABiAEvjAEafAEPhAEGHAAAuAEIZAACSAEORAELNAAAqAENXAACuAABoAACgAEZZAESHAAA-AEUJAACWAEYTAEXRAAAaAACaAAC0AABOAEuNAEtXAEkRAEfHAAAGAEhZAAAWAEjhAABGAABOAEsZAEnHAABIAEpJAABsAErTAABAAAAKAACgAABiAABmAFTTAFCRAE5NAE0ZAAAaAE2HAAAGAE4JAAAMAAC2AFBXAE8ZAAAaAE-HAADaAFAJAABsAAC2AABoAFShAFLNAFKZAFHHAAA0AFJJAAAMAAAmAACgAFRXAFQZAFPfAAAeAABmAACgAABoAAB0AAASAJ8HAGjJAF8RAFZNAAAGAFbTAAAKAFnfAFejAACWAFglAACcAFiXAABsAFmdAFlVAABqAAASAAD4AFzVAFqdAABqAFsXAABsAFyjAFvhAACoAFxZAABCAAAeAADmAF7jAF2XAABsAF4ZAABCAF6hAACoAAAeAADmAGQhAF_ZAABCAGBXAABsAGPNAGElAABUAGGjAACoAGITAAAMAGOVAGLdAACiAGNfAAAuAABiAAASAAAWAGSZAABCAGUXAABsAGiNAGdVAGYTAAAMAGcfAGbjAACWAABKAAAeAGhlAGgfAACcAAAeAACaAAAWAITTAHKNAGnRAAAGAG7jAGqhAADoAG0VAGtXAABAAGvlAAAOAGxdAAAcAGzZAAA0AABOAG2ZAAA0AG4XAABAAG6fAADmAAAeAHJlAG-VAAAOAHAZAAA0AHIdAHDXAABAAHFfAAEWAHHhAAEYAAAeAAAkAAAQAHmRAHXVAHOlAAAOAHQdAADIAHWjAHTXAADaAHVfAACMAABiAAAQAHdfAHajAACMAHclAACQAAAQAHfXAADaAHljAHihAABKAHkZAAAaAAAeAADgAH6VAH3jAHqlAAAOAHsdAAAcAHyZAHvfAAA-AHxXAABIAABiAH2fAH1XAACuAAAWAAC6AH5lAAAOAAAQAIKfAIBZAH-jAAA-AIAlAAA2AAAQAIJXAIEhAAAuAIIdAIHlAABiAACaAACgAAAWAIShAIRjAIOXAADeAIQZAACSAAAWAADgAAAqAJbjAJaVAI3RAIghAIZlAACYAIbdAAB0AIdXAADeAIffAAAuAABiAIqZAIjdAACeAIllAAB2AInXAABIAIpfAAA-AABiAIwXAItdAADiAIvlAAEqAABOAI2fAIzlAAA8AI1dAACUAABOAAAeAJBhAI6ZAACSAI8XAADeAJANAI_dAAEIAAEEAAAWAJLZAJEfAAA-AJGXAABIAJKdAJJNAADMAAAqAAEGAJTXAJSdAJPNAABYAJRfAACuAAAqAAEEAJZfAJYlAJXNAABmAAAWAADuAAAeAAAUAJ7VAJ6lAJpRAJgNAAAGAJodAJjZAAB2AJlXAADiAJnfAAA8AADmAAAkAJxNAJwdAJtXAABYAJvhAAEaAABKAAAkAJ5fAJ0ZAAA2AJ4dAJ3XAABiAAAWAAAkAADmAAAQAAAUAMKJAKzNAKYVAKBdAACiAKNlAKETAAAMAKKRAKHhAACaAKJZAAB2AAB4AKMjAADKAAEAAKXhAKWZAKRRAAEkAKTfAAEeAKVXAABsAABiAAB4AADwAKyRAKbTAAAMAKljAKehAAC8AKgXAABsAKiZAAEkAKkfAACWAAAeAKxlAKoZAAEkAKwdAKrfAACcAKtXAABsAKvhAAEiAAAeAAAcAAASAAAsALVfAK2XAABsALIRAK9ZAK6hAAEeAK8lAACcAADwALHVALEhALBTAADQALDdAAEgAAB4ALGlAACcAADwAADqALUdALTVALMTAADIALSZALPhAAEeALRjAACWAABKAAAWAAAsAAD8AL5RALuVALjdALaTAADIALcZAACeALghALfjAAB0AADmALiXAABsAAAeALrlALmTAAAOALohAACaALqXAABsAAEOALtXAABsAABiALwXAABsAL4hAL3ZAL0TAAAaAL2jAACSAADmAADqAABMAMJVAMGdAL9TAADIAMFhAMAXAABsAMEZAMDjAACSAADmAAAWAAAqAMIXAABsAAD8AAAsAM0TAMpjAMWVAMPlAAAOAMRdAAAcAMVhAMUZAACSAAB4AADwAMoRAMZhAABKAMhNAMcXAABAAMefAADmAMgZAAAaAAAeAMnfAMkXAACuAMmZAAAaAADqAABMAAAsAMzdAMsVAADIAMylAMxhAMwRAACOAAAsAACoAAAQAAAkANWjANVRANUVAM9hAM6ZAACSAM8dAAB0AAB4ANDZANAdAACeANClAAB2AADwANLXANKdANHNAABYANJfAACuAAB8AAB4ANTdANSNANRfANQlAABmAADwAAAeAADyAAB4AAAUAAAKANqdANpVANoRANbZAACeANjNANeXAABYANihANhfAAAqAACsAACoANnhANmlAACaAAAQAACoAAAKAAAUAAAkAThdAPkVANvTAADIAObRANyZAACeAOINAN1XAABYAOHHAN4JAABqAOAhAN7LAAAsAN9lAACaAN_fAAAqAAEcAOGfAODLAAAsAOFlAABmAADsAAAeAABIAOaJAOLHAABqAONLAAAAAOThAOQjAAB0AOSlAACaAADkAOZfAOYXAOXjAACuAADoAABIAAAuAAAMAPPNAOeXAABYAO-JAOhLAAAAAOxhAOqHAOlZAABCAOnfAABSAOplAABUAAEcAOwZAOtfAADCAOvjAACSAACMAABIAO5HAO0ZAABCAO4fAO3lAABmAADsAAAeAO9fAO8lAABmAADwAAAuAPOHAPNZAPCLAAByAPIhAPFfAADCAPHjAACSAACWAPMfAPLlAABmAADuAADQAAAYAAAKAPjHAPiJAPTLAAAAAPdjAPWZAABCAPYhAACoAPcXAPbfAACuAAAqAAAWAPhhAPglAABUAADkAABKAAAMAAAGARsLAQfHAPoJAAAAAPqZAAByAP8RAPtTAAB-AP7NAPwXAADOAP2hAPzfAAAqAP1jAADGAACWAP6fAP5lAABcAAEMAAAeAAAMAQIhAQDXAQAfAABaAQCjAADGAACWAQFjAADGAQHlAADwAABwAQYTAQRNAQMXAABAAQQfAQPlAAEWAACaAAAeAQXfAQWjAQVXAACuAAAWAAC8AAAqAQejAQdXAQcfAACuAADQAAAYAABKAQhJAAAAARNhAQ8TAQzNAQqfAQnXAABAAQpZAAEKAABIAQyjAQtRAABKAQvXAABAAQxZAACSAABIAACWAQ7RAQ2ZAAAaAQ4jAABKAQ6lAACOAADKAAAGARMNARLRAREZARBfAAAqARDjAACSAACWARKXARHfAAAqARJjAABGAACWAABIAAAKAAAMARfTARefARVNARSXAABAARUjAADmAACoARdRARcjARZXAACuARbZAAAaAABIAACoAAAGAAAuARrRARqNARpfARolARlXAABiARnZAAC6AABIAAC0AAAuAAAMAAAKATgNAStfASATARxXAABAAR5RAR0hAAAqAR2ZAAAaAR4lAAEWAADsAR_ZAR8hAAEKAR-lAAEWAACaAAB6AScRASLXASKJASFHAADSASHhAAAqASJlAABiAADwAAAUASTlASOZAAC6ASSHASRJAABkAAAUAABIASVhAAAqASbJASaZASZHAABCAADwAADsAAAUASsJASrHASkhAShZAABCASjXAABWAAB6ASqjASnZAABCASpXAACuAAB6AABKAAAsAAAUATNRAS4TASxXAABAASzZAAAaAS3hAS2lAACOAAEcAAAeATMjATDhAS8ZAACSATCJAS_HAACoATBXAABGAABIAAAUATLHATKJATHXAADSATJZAABCAAAeAAAUAAAuAADWATfhATeHATVJATSZAABCATUlAABUAAEcATdjATYZAACSATcXATbTAABAAAAUAAB6AACWAAAsAADUAACIAXHjAVklAUXVATmTAAAOAT-JATpLAAACATzhATsHAABUATuRAACYATyXATxNAACCAAAGAACKAT9XAT2fAACuAT8ZAT5NAACCAT7HAABCAAAuAAEUAACKAUMRAUBhAACYAULNAUEXAACCAUKLAUHHAAAsAUJZAAB2AABIAACKAAAMAUWNAUPXAACCAUVZAUShAACSAUUfAABmAADQAAAYAAAMAVPLAUaJAAACAU8TAUrNAUefAADmAUkhAUhRAABKAUjZAACSAACgAUoZAUnHAAAoAAAuAUqXAABAAAAeAUzZAUuhAACSAUwHAAAoAUyRAAAaAAAGAU7RAU2hAABKAU6XAU5fAACuAADCAABoAACgAVGZAU_HAAAoAVFNAVEXAVDRAAAWAAAKAAEoAAAMAVOHAVNXAVKfAACuAVMhAADwAADYAAEoAABEAVjNAViXAVbRAVUTAABAAVWhAABGAVYZAAAWAVafAACuAAEUAVdfAACuAVhZAVghAACSAADUAACgAACKAACIAWWZAVnhAACSAWRHAWAXAV1NAVsJAABCAVuRAAAWAVwTAABAAV0LAVzVAADqAACaAADuAV3fAACuAV_RAV-LAV7TAAAaAV9JAABCAAAMAAEcAAAqAWQLAWJVAWETAACGAWGJAABCAWIRAAAsAAECAWPRAWMTAAAaAWOJAABCAAEoAACaAACKAWVfAWUXAACuAAD0AAAuAWuXAWZfAACuAWthAWsHAWlRAWeNAABGAWgJAACoAWkLAWjTAABKAAAMAAEcAWrNAWoJAACoAWqTAABAAAEmAAC6AAA4AABOAXGHAXFhAW8RAW7fAW0NAAAqAW6VAW3JAACoAW5LAAAsAACKAABoAABiAXENAXDfAXAJAACoAXCTAADmAAAYAABiAAAWAABOAABIAZdJAYkLAXrHAXMlAAACAXiVAXPTAAAUAXZNAXSXAAA6AXYfAXVhAABMAXXRAAAsAABKAABiAXbRAAAsAXhfAXgXAXfhAABWAABKAAD4AADmAXqTAXlRAAAKAXphAXoZAABCAACgAAB0AAASAYFVAXuTAAAUAX6NAXxXAAA6AXzlAAACAX5fAX4hAX3RAAAqAAD-AAD0AABiAYERAX9lAAACAYDXAYCfAYBhAAAyAADoAADmAAD4AAAGAYXRAYQNAYPTAYKlAAACAYMZAAAaAYOXAABAAABIAAAcAYWTAYTlAAACAYVZAAAaAADMAAAcAYjNAYalAAACAYihAYhfAYgTAYfZAAEKAACgAAASAAA8AAB0AAAGAZIHAY5TAYoRAAAKAYuhAYtfAYsXAABWAACKAACmAY4VAY3fAY2NAYzlAAAOAY1XAABAAACKAACqAACmAAB0AZHNAZGfAY_RAY-XAADSAACKAZFVAZEXAZDhAABWAABKAACKAAAcAACmAACEAZchAZTRAZONAZNfAAAqAACmAZSTAZRZAAAaAAB4AACEAZbNAZaTAZZfAZYZAAEKAAB4AACmAAEAAAAGAADGAaLTAaKLAZ_HAZsVAZjlAAAOAZlZAACGAZrXAZoNAABAAZqRAAAsAAC-AABuAZ-NAZ1RAZ0fAZxlAABcAZzXAABAAABuAACWAZ5lAZ4ZAAAoAACgAZ9hAZ8XAABAAABuAAB0AADAAaDNAaCXAABAAABuAaJVAaIRAaHZAAAaAAC2AAAGAADAAAAkAajVAaiLAaZHAaYNAaRRAAAsAaXXAaWfAaVhAABMAABKAACWAABuAAAMAahNAagRAafXAaeZAAAWAAC2AABuAAAKAAAMAAAkAAAcAneFAhpdAeEjAbvJAbCTAarVAAAcAatLAAAkAa3HAawNAAAMAayRAAAKAa0XAABuAa2ZAAC2AAAWAa5NAAAMAbBRAa8XAABuAa-fAACWAbAhAABKAABMAAAsAbELAAAkAbQHAbNNAbIVAADAAbKRAAAGAbMZAAC2AAAaAbPXAABuAABAAbkVAbTNAADAAbdRAbalAbXhAAB0AbZXAABuAABAAbcZAACgAAAoAbffAACWAbjlAbiXAABuAABAAABcAbulAbtZAboXAABuAbsNAbrRAAC-AAAsAABAAACGAAAOAcpLAcGHAbzhAADGAb9RAb2NAAAGAb4TAAEAAb6fAACmAb8ZAAB4AAEKAcDNAcATAACEAcCZAAB4AAAaAcFfAACmAAAqAcWTAcJNAACEAcLfAACmAcTRAcOVAAAcAcQXAACKAcShAABKAABWAcVXAACKAADSAcoRAcjhAcaVAAB0AccfAACmAceNAACqAcilAchXAACKAABAAAAOAclfAACmAcnXAACKAABWAAAKAdjHAdKVAc5RAcuNAAAGAc4lAcxhAAB0AczfAAA8Ac1TAAASAc3ZAACgAAEKAAACAdBNAc8TAAAcAdAlAc_ZAADMAAAaAAACAdDTAAAcAdJlAdIZAdHXAABIAABAAAAaAAACAdiTAdXNAdORAAAGAdWlAdRXAAD4AdTfAADmAdVhAADoAAAyAAACAdhXAdglAdbfAABiAddhAAD0AdfRAAD-AAAqAAACAAA6AAAUAeDlAduVAdnTAAASAdtRAdqhAAB0AdsZAACgAABCAAAKAeCTAd5NAd4RAdzfAADmAd1XAAD4Ad3hAABKAABWAAAsAeBXAd8fAABiAeAhAd_RAABKAAAsAABMAAA6AAAUAAACAfolAe3ZAegXAeJHAABIAeLhAABOAeVRAeONAAAWAeQfAABiAeUJAeTTAAAYAADmAACoAeXfAABiAefNAeaVAABoAeeJAedLAACKAAAsAACoAAAqAe2fAejhAABOAelHAAA4AetRAeoNAAC6AesJAerTAAEmAABAAACoAe1NAe0JAexLAAEcAezTAAAMAABKAACoAABGAACuAfnhAe-HAe7fAAAuAe9XAAD0AACuAfQXAfBLAACKAfJVAfERAACaAfITAfHJAAEoAABCAAAaAfPTAfOJAfNRAAECAAAsAABCAACGAfcNAfbfAfURAAAqAfWLAAEcAfaTAfZJAAAMAABCAAAaAACuAfmJAflRAfkTAfhLAADuAfjVAACaAADqAABAAAAWAABCAACSAg2VAf_LAfsNAACIAfuXAACKAf2RAf1fAfyZAACgAf0hAADUAACSAACuAf-TAf9hAf8ZAf7fAAEUAACuAAAWAABGAABAAg1JAgUTAgLZAgEHAABEAgGXAAEoAgKfAgJhAADYAADwAACuAgTHAgONAAAMAgQXAAEoAgSRAAAKAAAWAAAoAgmNAgfZAgYRAACgAgehAgbXAABoAgdfAADCAACuAABKAglhAgkHAgjRAAAGAAAaAAAoAACSAg0fAgvhAgsZAgrXAAAeAABAAguHAAAuAAAoAgzRAgyZAACgAACSAABKAADmAAACAhoTAhRJAhERAg7NAAAMAhDXAg-ZAAAYAhChAhBfAADQAABmAACSAACCAhQhAhHNAAAMAhPXAhKLAACKAhOHAhNZAABIAAB2AAAsAACCAACYAhnLAhehAhVXAACKAhdfAhYZAAEUAhcNAhbHAAAuAABCAACCAACuAhmHAhlRAhiXAACKAhkNAAAGAACCAACYAABUAAACAAAOAlnVAjgLAhtNAACIAihfAiCRAhxhAADUAhzHAAAsAh9JAh2jAACWAh8ZAh5XAAB6Ah7TAAAUAABAAACSAiBZAiAlAAEcAABUAABCAiYTAiFjAADWAiPhAiIHAAAuAiKJAAAUAiOXAiNZAAAeAABCAADSAiXZAiSJAAAUAiWHAiVXAABIAABGAACoAACSAigXAifZAichAAAeAielAAEcAACOAAAaAABAAjPTAi0RAilJAAAUAinHAAAsAivhAiqjAABKAiuZAitXAAB6AACuAABCAizZAiyXAAB6AABWAABCAjGXAi_lAi-hAi5JAAAUAi7ZAADsAi9HAADwAABCAAAqAjFZAjCHAABIAjEJAAAUAABkAAC6AjIJAAAUAjOHAjNhAjMlAADwAABiAAAqAADSAjfXAjYRAjTZAAB6AjXhAjWlAACaAAEWAAEKAjehAjdZAjclAADsAAEWAAAaAAAqAABAAkuHAktJAkChAjxTAjmRAAAKAjoNAAAMAjqfAAAuAjslAAC0AjwXAjvZAABIAAC6AABiAjzfAAAuAj9NAj2RAAAGAj4jAACoAj8XAj7ZAABIAAAaAACuAkBXAkAjAACoAADmAABAAkUTAkFNAAAMAkHRAAAKAkPZAkKXAABIAkOfAkNjAACWAABGAAAqAkTfAkSjAACWAACSAAAqAkeNAkXRAAAGAkdZAkcjAkblAADKAACOAABKAAAaAkofAkhjAACWAknRAkmXAklZAABIAACSAABAAABKAksXAkrZAABIAAEKAABAAAAAAlmJAllZAlURAlJhAk6TAk1jAABKAk3XAAAYAk5fAADQAACuAlCNAk9fAAAqAk_jAAC8AlBXAAAWAACuAlIXAlFfAAAeAlHlAACaAAEWAABAAlPXAlOjAlNlAABwAADwAADGAlTfAlSjAACWAADGAABaAlkTAlXNAAAMAljXAlehAlbfAAAeAldlAAEMAABcAlifAlhjAACWAADGAAAqAADOAAB-AAByAAAAAndTAmyRAl_NAlsHAAAGAluJAAAMAl-LAl1jAlyhAABKAl0lAADkAABUAl9ZAl8hAl5XAAAWAl7fAAAqAACuAACoAABCAAAAAmxXAmSJAmDHAAAKAmFZAAAYAmRLAmMhAmJfAADQAmLlAADuAABmAmQfAmPjAACWAACSAADCAAByAmwLAmhhAmaHAmXfAAAuAmZlAADwAABmAmgZAmdfAAAeAmflAADsAABmAABCAmpHAmkZAABIAmofAmnjAACMAACSAADCAmvZAmufAmtlAAEcAABUAABSAABCAAAAAABYAncZAnHNAm2JAAAMAnGHAnFLAnAhAm7fAAAuAm9XAABIAm_jAADoAACuAnEjAnDlAADkAACaAAB0AAAAAABqAnbXAnKHAABIAnaJAnThAnOfAAAeAnSLAnRlAADsAABmAAAsAnZLAnYlAnXfAAEcAAAqAACaAAAsAABqAABYAACeAADIAv2LArPHApCJAoZTAn4jAnldAAAkAnnVAAAUAnpRAAAKAn3ZAnwNAnthAACoAnvlAAAQAACaAn2XAnzhAACoAn1fAACsAAAqAABYAACeAn6RAAAKAn8VAAAUAoUhAoPZAoIXAoBdAAB4AoDNAADyAoFfAAAeAoHlAADwAABmAoKdAAB4AoONAoNfAAB8AACuAABYAoTdAoSlAADwAAB2AACeAoYZAoXdAAB4AAB0AACSAoljAocdAAAkAokVAoflAAAQAohhAACoAojRAAAsAACOAADIAo5VAooRAAAsAo4hAoxNAosfAABMAowXAovZAADqAAAaAACuAo3XAo2fAo1ZAAAeAAAaAADmAABAAABKApBlApAdAo9hAADwAo_ZAAB4AACSAAAcAAAOAqaNAp5fApWRApHVAAAsApLdApKXAAD8AABsApVTApOhAAAqApUXApRZAAAWApTjAADmAACSAABsAADIApiVAphXApahAABMApcZAADqApgTApfjAADmAACSAAAaAABsApudApnlApmXAABiAABsAptTApshAprXAAEOAABsAACaAAAOAp4TAp3ZAp0hApzXAAAeAABsAp2jAADmAAB0AACeAADIAqZXAqIRAp9dAAD8Ap_VAAAsAqHTAqCZAAAWAqGhAqFjAABKAACWAAEeAADIAqUZAqLVAADqAqPhAqOlAADwAACcAqTTAqSdAAB4AAEgAADQAqYhAqXlAADwAACcAAEeAABsAq2VAqdRAAAsAq1TAqsjAqhlAAASAqrZAqkdAAAcAqqfAqpXAqohAAAeAAEiAABsAACcAAEkAq0hAqzXAqyZAqxfAAAeAACWAAEkAABsAAC8AAAMArOdArDlAq6hAADwAq8ZAAB4ArCRArBfArAXAABiAABsAAEeAAEkArNTArIRArHjAAEAAADKArMhArLZAAB4AAB2AACaAAAMAACiAupJAs6TArzjArUVAAAUArWlAAAQAroRArhNArafAADmArgZArddAAAkArfXAAAWAABiAAA2ArjdAAAkArnXArmhAABKAAEaAABYAryNArrdAAAkArxZArwXArvfAADmAAA8AADiAAB2AAAGAr1VAAAUAsZRAsQhAsHZAsAXAr7fAAAeAr9lAADuAr_NAAAWAABmAsCdAAEEAsGNAsFfAAAqAACuAABYAsPfAsOXAsLdAAEGAsNNAAAqAADMAABIAAA-AsYZAsXXAsUNAAAWAsWdAAEEAAEIAADeAACSAsxhAsoZAsjXAsefAAAeAsilAshdAABOAACUAAA8AsndAsmlAABOAAEqAADiAswdAsvlAsuXAstfAABiAAA-AABIAAB2AACeAs5lAs4dAs3XAs2fAABiAAAuAADeAAB0AACYAuENAtpRAtWVAtHfAtAhAAAqAtCjAADgAtGXAtFZAAAWAACSAADeAtRZAtKXAAAWAtQhAtNdAACgAtPlAACaAABiAAAuAtVjAtUlAAAQAAA2AAA-AtajAtZlAAAQAAAOAtolAtndAtiZAtffAAC6AthXAAAWAACuAtmfAtlXAABiAABIAAA-AAAcAAAOAt5VAt0fAtzXAtujAADgAtyhAtxZAAAeAAAaAABKAADaAt4jAt3lAAAQAACQAACMAuDlAuCdAt9jAAAQAuBXAuAfAABiAACMAADaAADIAAAOAuoRAuVjAuIlAAAQAuUVAuTZAuMdAAAkAuSXAuRfAuQhAAAeAAEYAAEWAABAAAA0AAAOAunhAueVAudZAucXAubfAAAeAADmAABAAAA0AumXAullAukdAujZAABOAAA0AAAcAAAOAABAAADoAAAGAvRRAu-hAu9ZAu8XAuvNAAAWAu1VAuylAACaAu0fAAAeAACcAu7TAu4fAAAeAu6jAABKAACWAAAMAABsAABCAvQZAvPXAvCNAAAWAvOlAvNjAvMTAvHVAAASAvLdAvKfAABiAAAuAACiAAAMAACoAABUAABsAABCAv1NAv0TAvpfAveVAvXjAADmAvdXAvcZAvbhAAAeAACoAABCAABsAvodAvnXAvijAADmAvmhAvlZAAAeAABCAACoAABsAABqAvzjAvylAvxXAvudAAD4AvwVAAASAABqAABsAACcAACWAAAKAAAGAzQdAyTlAxMVAwfjAv8TAAASAwORAv_hAAB0AwHNAwCXAABoAwEZAACgAwGfAABmAAAeAwJZAACgAwNHAwMJAAAmAAAMAAA0AwYNAwRXAABoAwXZAwWHAwVJAAC2AABsAADaAAAaAweZAwdHAwcJAAC2AAAMAAAGAAAaAw1fAwiNAABmAwkXAABiAwuRAwnZAACgAwtHAwsJAwrTAAAKAABAAABsAABIAw0HAwzZAwyhAABOAABGAAAWAAAGAxBhAw4ZAABOAxAHAw_JAw8TAAC0Aw-RAACaAAAaAACWAAA-AxLHAxKZAxFRAACgAxJNAxIXAABoAACuAAAqAACSAAAuAxsXAxrNAxQfAABiAxWZAxTRAAAWAxVhAABOAADUAxmHAxfTAxajAAD4AxeJAxdhAAD2AACSAACWAxlJAxkjAxjRAAD6AAAaAADWAAAUAxqTAxpjAAD4AAA-AACGAACIAySNAyBZAx4fAx3TAxyRAAC6Ax2HAx1JAAC4AABsAAAsAABgAyAJAx_jAx8HAAC2Ax-hAABOAAAuAACuAABsAyRHAyQTAyJfAyIRAyHJAAAKAABsAAB6AyPhAyOJAyNRAAAKAAB6AABsAAAeAABgAABIAACIAzPJAy6HAytTAyiVAyZjAAAcAybZAABEAyhXAyeNAABoAygRAAAKAACyAAAiAykRAAAKAysNAyrhAyqXAypZAADyAAB2AAAiAACaAACIAy5VAy4NAyzRAyyXAABoAAAiAy3hAy2XAABoAAAiAACOAACkAAAOAzGVAzFZAzANAy_XAABoAAAiAzETAzDRAACgAAAGAACkAAAoAzONAzNRAzMZAzLXAAAWAAAiAAAoAAAsAACIAAACA1GXA0dZA0cJA0HTAzoHAzXNAADyAzffAzahAAAeAzcRAAAKAzejAACsAACqAzhRAAAKAznhAzmVAzljAACoAACmAACIAAAqAz4hAzvRAzsfAAAeAzujAABKAACmAzxfAAAeAz3VAz2lAz1jAAASAACmAAEcAAAsAz-NAz9fAz8jAADmAADGAAAuA0GVA0FfA0EjA0DlAAASAADwAADGAAAuAACIA0bNA0KRAAAWA0aVA0TfA0SHA0PhAAAeA0RjAACsAABKAAB-A0ZHA0YhA0XjAACoAACmAAESAAB-AADIAAAwAAAAA1FHA1EJA0zTA0iRAAAKA0yVA0rhA0mlAAC0A0qNA0pfAAB8AAEcAACwA0xfA0wNA0vjAADmAACSAACwAAEQAACeA1DVA1CNA09hA08RA05fAAAqA07jAACoAACmAAAaA1BfA1AlAABmAABOAAEQAAAwAADIAAAAAAByAAAg"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model4328
