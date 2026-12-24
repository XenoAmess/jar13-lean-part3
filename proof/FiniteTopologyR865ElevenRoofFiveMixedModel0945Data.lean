module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0945

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 136, 144, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 272, 288, 528, 544, 1040, 1056], [129], [68], [130], [132], [513], [516], [260], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨281, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨3904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨67392, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨12336, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨332, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨2880, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12570, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨20560, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20809, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115008, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2098560, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2099008, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨70800, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨24672, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨72246, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (4,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1728, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3146112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨418121, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨2396208, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1347632, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1216512, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2265088, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2297856, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨51520, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2428976, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨35494, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨37008, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨43018, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20534, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106506, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43334, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393219, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨698691, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106822, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393264, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨806960, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20485, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨655365, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨436549, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨829760, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23098, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨69690, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050794, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1654784, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2228282, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84480, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨2302000, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨74912, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨102725, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102409, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27820, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23708, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106771, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24629, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1122464, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨81932, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2310149, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1384448, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨73785, ⟨[(0,6), (4,6), (0,7), (1,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39237, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41158, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2228233, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1130662, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37257, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨83110, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨2310198, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨38921, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨825667, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3170476, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145898, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655414, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12374, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨39184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145881, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786438, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1573013, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨24906, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨76341, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,9), (4,9)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41354, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1130645, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨83093, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨69641, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179792, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨786528, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨679939, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨43296, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310867, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨417797, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨23049, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98508, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨67084, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43116, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23312, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130073, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41107, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨41120, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨98457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655440, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨24876, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨49301, ⟨[(0,6), (2,6), (0,7), (3,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨50688, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1313043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622016, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2359584, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43283, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24659, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1312778, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2359353, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43065, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74016, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2408544, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨51289, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2146393, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417872, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2138169, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨697904, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2138122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2098777, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨435792, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨38480, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1575001, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨436233, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798800, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨405504, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1181283, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181705, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179811, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨824835, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨37027, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨38499, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨38405, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨823461, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1609733, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨73738, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37061, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1932, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨39523, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨418076, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1347587, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨102691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27146, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26506, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨39429, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨393498, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1347685, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨495904, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3170506, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨798725, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393513, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨835744, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨430240, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1359968, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨20579, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨2134025, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574400, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨42592, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12585, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨667654, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1351680, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2134288, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655644, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨20764, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨2146316, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2408454, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨770320, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨508182, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49548, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨680218, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨436496, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2670592, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨51477, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82240, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨2249024, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨860480, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1325381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786762, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨799049, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨2854, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786732, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15141, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585317, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (1,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨69957, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393317, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1220656, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2138400, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786485, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨69904, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨43526, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2662406, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨801552, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨799004, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1325328, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (1,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575232, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621760, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2837, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2621717, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575189, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638677, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨807194, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨3145932, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨72272, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨888922, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2400256, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2621452, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2662453, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨98474, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨762134, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨499984, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨670496, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667948, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨786515, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2396246, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨655459, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨2633818, ⟨[(1,6), (4,6), (0,7), (2,7), (0,9), (1,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102492, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393302, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨806915, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789002, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789706, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2371593, ⟨[(0,6), (4,6), (0,9), (1,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2666, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1613920, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨807209, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨667744, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨670922, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨670218, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1122451, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,9), (4,9)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42579, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨2662483, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨2621529, ⟨[(0,6), (4,6), (0,7), (2,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2408501, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨2662496, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BSMfArNRASsZAEDJABcBAAHHAAAMAAtFAAKNAAAKAAcLAANbAAAWAAPdAABgAARhAACIAAVlAAUDAAAAAAEwAAbpAAYPAABKAAanAAEuAAGAAACSAAedAABgAAsbAAhDAAB2AAjXAAC0AAlPAABKAArpAAolAAFkAAqnAAEuAADKAABuAAAsAAvhAACIAA9bAAyLAAAWAA0DAAB2AA2XAAC0AA4PAABKAA8NAA7dAAAeAACOAAACABbdABANAAAeABCPAABKABOLABJlABGrAAA6ABIDAAAAAAEwABLXAAC0ABNDAAAAAAEwABaDABZpABSnAADwABUXAAC0ABYVABXlAAE6AADKAAAEAACMAAACAACOABehAACIACibABhLAAAWAB3dABkNAAAeABmrAAFmABsHABpDAAAcABrFAAFqAAACAB2jABvXAAC0ABxnAABmAB1FAB0lAAEcAADKAAHAAACcAB5rAAFmACTjAB8XAAC0ACIHAB_DAAAcACBpAAA-ACHnACEFAAFoACGNAADmAAACAABwACSFACLpAAA-ACPDACOnAAFiAABwACRPAABKAABuAACOAChFACWXAAC0ACgHACZDAAAcACbNAAAYACfnACelAAGmAABUAAHSAACcAACQADWdAClrAAFmACnNAAAeADJHAC-LACzlACsnAABeACuXAAC0ACwjAABcACyFAAFqAABiAC1FAAFqAC3XAAC0AC9pAC6jAAA-AC8nAADwAABiAACSADAPAABKADIpADDnAADwADFFAAFqADHjAAA-AABiAACMADVjADMpAAA-ADOPAABKADULADTFADSDAABOAAEwAAG4AACMAACcADYrAAFmADwjADbpAAA-ADlHADklADfLAABcADjNADiPAABKAACMAAAsAACSADnPAABKADvLADuFADtDADsnAACwAABwAAEwAACOAACMAECFAEBHAD0XAAC0AD-LAD7lAD4nAAGOAD6DAAAUAADMAD9DAAAUAABUAEANAAAYAAAsAACcAACQALXBAGEHAEvNAEIFAAAYAEKdAAAgAEcbAENLAAFgAEPDAAB2AERrAAFaAEThAACAAEbjAEWXAACmAEYpAAA-AEaPAACgAACeAACkAEehAACAAEuDAEhLAAAUAEjrAAFaAEplAEmXAACmAEojAABUAAB4AEtjAEspAAA-AACSAABcAAB8AFJbAEyDAAB2AE0LAAFgAFIFAE3rAAFaAE5dAABgAE7hAACAAE9XAACmAFDnAFAjAABiAFClAAFOAABcAFHjAFGpAAA-AABwAADmAAACAFhjAFMrAABAAFOhAACAAFadAFRFAABgAFTpAAA-AFZlAFWLAAFQAFYPAACgAACMAACSAFgLAFdlAAFQAFfpAAA-AACSAAAsAF1dAFkFAABgAFmPAACgAFohAACAAFwLAFvnAFslAAHmAFupAADwAACSAADmAF0nAFzpAADwAACMAADmAGDLAF4PAACgAF6hAACAAGClAGBnAF-FAAGOAGADAAAUAAB8AADmAAEIAAAsAImNAGvFAGQLAGJbAAFMAGLdAABgAGNDAAACAGPhAAB-AAEwAGSdAABgAGUhAAB-AGmbAGXXAACWAGZDAAB2AGjpAGcjAAA-AGirAGfPAAAwAGhlAAFkAABcAAByAGlPAAEyAABuAGoPAAEyAGupAGrnAAEuAGtjAAA-AACqAACMAHjdAG4LAGzbAAAsAG1hAAAkAG3DAAFYAAEwAHGnAG7rAAF6AG9hAAAkAG_XAABEAHBjAABmAHFDAHElAAHaAABcAAByAHIhAAAkAHirAHLPAAAwAHNjAABAAHXTAHQXAAAaAHWDAHTbAAB2AHVVAAAoAAB6AACwAHhDAHabAAB2AHgpAHfVAHeXAABEAABaAAB6AACMAACwAAHAAIHbAHoLAHnhAAEAAACOAHwrAHrlAAG-AHtPAAAwAHvjAABAAABcAHyDAAB2AIGhAH5lAH2pAACSAH4PAAASAACuAIFjAICXAIBnAH-pAAA-AIAPAAASAACuAAC4AIEpAAA-AAD4AABcAACOAIlDAIkhAILLAAE8AITrAIOjAABAAIQPAAASAISnAAGsAACqAIjnAIaXAIXpAAGqAIZPAAASAACsAIcPAAASAIipAIhTAIgVAAAQAACCAABaAACsAAHAAACOAAB8AJ4jAJRbAIqlAAEcAJAFAItnAABiAI_LAIwPAADiAI6TAIzXAADOAI1DAAB2AI3rAABAAI5VAAEqAAHeAI8DAAB2AI-XAADOAAHcAADKAJOLAJDPAADiAJFrAABAAJNnAJIdAABmAJKXAADOAJMhAAEAAACOAAHAAJQDAAB2AAACAJZdAJUnAABmAJWrAABAAJYFAABgAAHAAJnDAJmLAJdPAAEmAJflAABUAJjFAJinAABiAAGAAJlhAAE8AACOAAAsAJ3FAJuPAJrrAAAwAJthAAASAAEwAJwpAAA-AJ2LAJ1hAJ0rAABAAAFKAAEwAAAsAAB8ALCLAKNbAJ8PAADiAKEFAJ_DAAB2AKDnAKCpAAEuAADIAADmAKKlAKHrAADyAKJpAAFkAADIAKMDAAB2AAHYAKjPAKQDAAEmAKadAKZnAKUrAAAwAKWFAABgAKYhAAASAAEwAADmAKiFAKhlAKerAAAwAKgnAAEsAADmAAEIAAB8AK3FAKmdAABgAK2lAKrDAKqnAAC4AADmAKxTAKwpAKvnAAEuAADmAADIAK1pAK0nAAEuAADmAADIAAEIAK9dAK8nAK7pAADwAADIAADmALBDALAhAAE8AACOAAB8ALMDALLnALIdALHlAAHaAABcALKbAAB2AAAsAADmALWFALRPALQrAAAwAAByALVpALUnAAEuAADmAADIAAACAPhNAM4dAMLLALcbAAAsALePAAAyALwrALhnAAF6ALjjAABAALllAADyALvFALoHAAAYALqXAABEALupALtDAAACAABUAACYAABiAMEpALznAADwAL1XAABEAL9HAL4hAAAkAL6FAAAYAL8jAAA-AABiAL_hAAAkAMDFAMCDAAACAAEwAAHAAMKHAMHhAAAkAMJDAAAUAAHuAAC2AMhrAMOPAAAwAMQjAABAAMSnAAF6AMgDAMfFAMWHAAAYAMYXAABEAMahAAAkAMepAMdbAAB8AACUAACYAABiAAAAAMjhAAAkAMvHAMobAMnDAAC8AAAAAMqPAAAyAMupAMtjAAA-AAB4AACMAM3jAMyXAABEAM0PAAAyAM2pAAA-AACYAACcAOKbANTLAM8rAAGaAM-hAAEAANAXAADOANKHANDFAAAYANJjANGPAADiANIpAAA-AADCAACQANSFANPpANOjAAA-AACcANRPAADiAACYAACOAOJDANkHANXFAAAYANZhAABQANbrAAEOANdXAABMANjjANgpAAA-ANiPAADAAADCAACQAN4rANnPAAAwANxFANqXAABSANsjAABAANwpANvlAAFkAABcAACYANzjAABAAN3pAN2lAAFkAABcAADIAOAFAN7XAABSAN_jAN-lAAEcAAD8AACcAOIhAOHlAOEpAACSAOGPAAASAAC2AAD8AACOAAAAAPGLAOdPAOOrAAAwAOUHAORFAAAYAOTDAAAUAAB8AOcjAOXhAAASAObFAOaDAAACAAEwAACOAACcAOzFAOgHAAAYAOspAOjjAAA-AOlDAAACAOrnAOoXAAGqAOqrAAGsAACcAADMAOuDAAACAOylAOxrAADyAAC2AADQAPBjAO-hAO3rAABAAO5pAAA-AO9HAO8DAAAUAAB8AAC2APApAAA-AADCAPFnAPElAADKAADSAABiAPgFAPJHAAAYAPTjAPShAPNrAABAAPPPAAASAPRpAAA-AAC2AACUAPXPAPWrAAAwAACcAPfpAPeDAPdnAPcrAAGsAACcAACqAAAAAADIAACKARbLAQGPAPlbAADiAPnrAAAwAPvHAPqDAAAUAPudAPtFAAF0AAAKAAD2AQFjAQEnAPzdAABmAP1hAAASAQDFAQCDAP5lAAC4AP_TAP8XAABIAP-pAAA-AACSAQBpAAA-AACSAAD2AAAKAAH0AACcAQwjAQXbAQKrAABAAQUHAQNDAAAUAQPlAAEcAQTFAQSnAAHMAAHOAAAKAQWpAAA-AAC2AQZpAAA-AQtHAQsFAQpdAQerAABAAQkTAQhhAACOAQjDAAAUAAHuAQmDAAAUAQohAACOAAHuAQrDAAAUAAD2AAAKAQvrAABAAAC2ARKHARJFAQ-bAQ1DAAAUAQ9lAQ4rAADyAQ6dAADoAQ8pAAFkAADIAABUARGdARFnARCrAAFsAREpAADwAADIAADmARIDAAAUAAD2AAAKARapARZnAROdAADwARSbARRrAAGaAACcARYFARXDARWlAAC4AAEIAAD2AAAKAADmAADIASFjARerAABAAR6HAR5DARubARtFARkdAAB8ARmhAABQARoXAABMARqnAAFiARspAAA-AABwAAAKAR4dAR3FARyhAACOAR0pAAA-AR2PAAF0AACMAAAKAAAsAAAAASEFASDDASCnAR_bAAFiASBdAABmAAAsAAH0AAAAAAAKASrDASqFASdHASSbASLdAAB8ASNPAADAASRlASQnAAC4AADmAABcAScdASVPAAF0ASbnASYrAAFsASahAACOAAB4AADmAAAsASprASgPAAAwASkbASjlAAG-AABcASodASnnAAF6AADmAAAsAACcAAAKAAAAAfcbAZZdAUWNASxLAAAsASzhAAAkATfHAS2DAAC8ATKrAS5PAAAwAS7nAAF6ATDBAS-JAAAMATAFAAAYATCjAACcAACwATFFAAAYATJJATIlAAG-AAC4AAAAATMXAABEATWJATVjATQFAAAYATSlAAEIATUnAADmAAC4AABCATelATZFAAAYATdjATcBAAA4AAAAAABCAABGAThXAABEAT9rATkPAAAwATmnAAF6AT0DATzBATqlAAG-ATsJAAD2ATyVATvTAAAoATxFAAB8AABaAAAqAADGAT8JAT3lAAG-AT7TAT6VAAAoAAAiAAHcAABsAULJAUKBAUBDAAD2AUDFAAAKAUJnAUGpAADwAUIPAAAyAABuAAHAAADGAUVDAUUBAUPFAAB8AUTlAUSnAAGAAAHAAABGAADGAABsAV4LAVNHAUaDAAAUAUcFAADoAUoJAUfrAAGaAUhhAAEAAUnjAUklAABcAUmnAACqAAC4AABCAUqPAADiAU0lAUtrAADyAUvhAAEAAUzjAUyBAAFQAAAKAABCAVMnAU3pAADwAVLjAVKBAU7rAACcAVDTAU-XAADOAVAVAADsAVChAAEAAAAqAVFhAAEAAVJVAVIXAADOAAG6AAAqAAAKAADIAAC4AVPrAAGaAVRhAAEAAV3BAVaJAVVFAACKAVZjAVYnAACqAAHAAABCAVcXAADOAVonAVfPAADiAVjFAVijAABiAABCAVnTAVmpAADwAAG4AABaAV2FAV1jAVslAADSAVuDAAB8AV0TAVxPAADiAVzVAADsAAAqAAG6AABCAAHAAADGAXoDAWTHAV8FAAB8AV-hAABQAWArAAEOAWKJAWDXAABMAWJjAWGlAAFEAWInAAF2AADKAABCAWSlAWNXAABMAWRjAWQBAABUAAAKAABCAABGAXLnAWWFAAB8AXABAWZlAAGAAWhPAWcJAADgAWerAAAwAWghAAASAABGAWtTAWkpAADwAWqJAWnXAAD0AWprAAF6AAG4AWsjAADMAABcAW1JAWwhAACGAW0VAWzXAAD0AABaAAA0AW7hAW4pAABwAW6jAADMAABcAW_VAW-jAADMAABcAAAqAXCrAAF6AXKhAXFpAABwAXJJAXIjAAFwAACcAAAKAADGAXfBAXYJAXPPAADgAXRFAAB8AXXlAXUXAAD0AXWrAAG-AAHAAADKAXelAXbFAAB8AXdrAAG-AAHAAADKAXhFAAB8AXnJAXmrAXllAAG-AADKAAHAAAAKAYglAYLJAYKFAX1HAXuBAAAMAXwrAAFsAXyjAAE4AX0hAACOAABCAX9BAX4PAADqAX6XAAF8AX8pAAFkAABuAX_pAAFkAYHjAYCXAAF4AYGPAYFhAAASAADGAABuAYJrAAG-AACcAAACAYNrAAG-AYXHAYWFAYRhAACOAYVjAYUBAADSAAAAAABCAAACAYfBAYehAYbpAACSAYdPAAASAACuAABsAAAAAZIJAZHFAYsHAYlBAAAMAYrnAYorAAFsAYqjAAFoAABUAADKAY2BAYvPAADqAYxXAAF8AY1nAY0pAADwAABuAADKAZGnAY5pAADwAZFXAY-PAY9hAAASAADGAZEjAZBTAAD6AZDhAAFwAADGAABUAAD4AADKAAACAZYnAZLrAAF6AZXhAZWBAZPpAABwAZTHAZSFAACOAAACAZVPAAASAACuAAAAAABGAADKAavLAZchAAEAAZerAAGaAaGHAZhXAADOAaFjAZyJAZlDAAAUAZtnAZoFAAFoAZqpAAGYAZsBAAAMAABgAZvlAABcAZxBAAAMAAHaAaENAZ1FAAAYAZ3PAADiAaDBAZ6lAAFQAZ8DAAAUAaCnAaBTAaAVAAFeAAAqAAB0AAC4AABgAAAeAABCAauBAatFAagNAaLDAAACAaNXAADOAaRnAaQjAABiAABCAafjAaUlAAGWAaeTAadpAaYJAAAKAaaPAADiAacVAAFeAAAqAABwAAB0AABCAasJAarjAakDAAAAAamXAADOAaopAAGYAaqnAABiAABwAABCAAAeAACOAADGAc9DAbQHAazhAABQAa1rAAEOAa3XAABMAbFJAbEjAa7BAAAMAbDFAa-NAAAYAbAnAAFoAbClAAFEAADKAABgAABCAbPlAbONAbJFAAAYAbNjAbMBAABUAABgAABCAAAeAABGAceBAbxJAbuFAbVNAAAKAbjnAbYPAADgAbalAAC4AbcXAAD0AbehAACGAbgrAAGiAbijAABiAABCAblPAADgAbtlAboXAAD0AbqhAACGAbsjAABUAABmAADKAbwhAACGAACOAcdNAcGFAb9nAb2lAAC4Ab4rAAGiAb6XAABSAb8hAABYAABGAcFlAcAPAACaAcChAABYAcEjAABUAABmAABeAcchAcNlAcKnAAGEAcMrAAG-AAHAAcbnAcQPAAASAcWXAcTTAAAaAcVjAABWAABcAcaTAcZVAAAQAACEAABaAABeAACOAAAeAc8FAcjNAcihAABYAADGAc7JAc6hAcrlAcojAAHIAcqrAAG-AACcActPAAASAc5nAc0TAcxjAAHGAczrAAGiAACcAc2jAAHGAc4rAAGiAACcAADKAADGAAAeAABgAe_JAeoBAdBHAAAMAeDFAdonAdRpAdGNAAAKAdIPAAC6AdKXAAGyAdQTAdNlAAFkAdPVAAFcAAAiAAHiAdTNAAAKAdjPAdWrAAAwAdcXAdZjAABiAdbhAAASAABCAdehAAASAdiTAdhjAABiAABCAAB0AdnXAdmrAAGwAACuAABuAdwXAdrNAAAKAdvlAdujAAF4AABmAADKAd8PAd5lAd0hAAASAd2rAAAwAd4pAAFkAABwAd7NAAAKAADKAeCpAd_lAAFkAeBNAAAKAADKAABuAenhAeSlAeRNAeInAAGEAeKPAAASAeMpAACSAeQXAePjAAF4AABmAABuAAACAeUPAAASAemNAelnAeeXAeZTAAAaAebpAAGqAedrAAGsAACuAekpAejTAeiVAAAQAAAiAABaAABuAAC4AAACAACOAe-NAeznAesrAAGsAeujAADmAeyhAexlAAGEAABUAABCAe9lAe4hAe3jAAHIAABmAe8FAe7HAAAYAADGAABgAAHaAAFYAfbNAfaFAfDHAAAYAfPlAfOhAfHPAAASAfJpAACSAfNXAfMrAAG-AACuAABuAABsAfZBAfYnAfTrAAGsAfXhAfWjAABiAABcAABGAABeAAAAAABOAAAeAnwdAiHNAfghAAAkAgyHAgHrAfkPAAAwAfmnAAF6AfoFAAAYAfyBAfrJAAAMAfxLAfulAADyAfwjAACcAAEcAAAWAf2LAf1lAADyAAFOAgGJAgFlAgEpAf7XAABEAgDDAgCVAf_TAAAoAgBjAAFEAABiAAB6AAB2AACMAAFOAAAWAgJXAABEAgfLAgUlAgNnAADKAgTjAgQBAAFQAgSDAAAUAAB2AABCAgWFAAAYAgejAgZDAAAUAgdnAgcpAADwAACSAAC4AABCAgxJAgiPAAAyAgwjAglnAADmAgnBAAAMAgpFAAAYAgvpAguDAgtlAAFEAAFOAAB2AACMAABCAAAWAhgrAg1PAAAwAhPLAg4lAADyAg6nAAF6AhODAhFTAg-XAAAaAhEBAhBVAAAoAhDJAAAAAAAqAADGAhHFAAACAhNBAhMVAhLXAABEAABaAADYAADGAAEwAhfJAhSnAAF6AhUXAABEAheDAhdBAhYFAAAKAhcTAhbVAAAoAAB6AABaAADGAAEwAAAWAiGBAhtJAhkFAAAKAhmXAABEAhsDAhrjAhqnAADmAAHAAABCAAEwAiFLAhwXAABEAh4lAhznAADKAh3FAh2jAAGWAABCAAHAAiEDAiDjAh8FAAACAiCTAh_VAADsAiBPAAAyAAAqAABaAABCAAEwAAAWAADGAlnJAkSBAipPAiMFAADqAiOHAAAMAiinAiRpAADwAiThAAASAiVrAAAwAihlAigDAiZLAAAAAidTAicjAABUAABCAifjAABUAABCAAEwAACSAimDAilrAAAwAAHAAiorAAAwAAHAAirHAAAMAjfFAjAnAivpAADwAi1LAiylAAGcAi0jAABiAAEcAi_hAi4XAAF8Ai-DAi7jAABiAi9lAAC4AAEcAABuAACMAjCXAAF8AjKDAjFLAAAAAjJlAjIjAABUAAHoAADKAjaLAjVlAjOjAABcAjQrAADyAjUTAjTVAADsAAHqAAHsAjZTAjYVAADsAAHeAAHcAjeVAjdTAADsAAHiAAAiAj1nAjipAADwAjmLAjlrAAF6AAG4Aj0hAjtXAjqTAAB0AjsrAAF6AAG4AjzDAjyTAjxVAADsAAAEAABaAAACAACMAkHDAj4LAAAAAkATAj_lAj8XAAD6Aj-VAADsAAAEAADKAkGVAkFlAkEjAABUAAHoAADKAAA0AkRLAkQlAkNTAkMrAADyAAHAAkPjAABcAAFiAAC4AAACAkunAkhHAkcFAkXrAAFsAkZhAACOAkbjAAFoAABCAkgLAkfDAAAUAAB2AAFMAkthAkkPAAASAkmjAAFwAkopAABwAksDAkrrAAF6AACcAAB2AADGAlgFAk9HAkyPAAF0Ak8DAk1LAAAUAk3hAACOAk7lAk6jAAFEAAHoAADKAAB2AlfDAlehAlBPAAASAlNlAlEjAAFyAlKTAlHXAAB0AlJrAAFuAACcAlMrAAFuAACcAlXTAlQXAAB0AlWjAlVLAlUrAACkAAHgAADKAAEcAldjAlcLAlbrAACkAAHgAADKAAEcAADGAAB2AlmjAllLAlklAABcAAFOAAFMAABiAnvLAmQPAlrrAAAwAlxHAluFAAF0AlwDAAAUAACyAl_nAl0hAAASAl-BAl9DAl8jAl5lAABUAl7pAADwAACSAABCAAEwAADGAmPBAmODAmNjAmITAmFXAAD6AmHlAABUAAEaAmKhAAASAmMlAABUAAEaAADmAAHUAAH0Am8nAmlHAmiFAmVrAAFsAmXhAACOAmZlAAGOAmhjAmeTAmdpAADwAACSAmgpAADwAACSAABCAmkDAAAUAACyAmnpAADwAm5BAmsFAmrjAABiAADIAmwTAmvrAAF6AAG4Am0hAmzrAAF6AAG4Am4VAm3rAAF6AAG4AAAqAm7rAAF6AAC2AnYHAnVFAnUlAnLTAnCXAABaAnErAADyAnKjAnHBAAFQAnJDAAAUAAB2AADmAnNrAADyAnTjAnQBAAFQAnSDAAAUAAB2AADmAAEaAnXDAAAUAACyAnmBAnllAniDAnfTAnejAABUAADmAnhjAABUAADmAnkrAADyAAHUAAEaAnuDAntrAnsFAnrlAADyAAEaAAAKAAH0AAB2AAAWAqYBApFJAn0HAAAMAocFAoRnAn4NAAAKAoQLAn7DAAAAAoDPAn-pAAC6AoAlAAGcAoChAAASAACSAoFlAAGcAoJpAoIhAAG0AAEwAoPhAoOXAoNjAABiAAEcAAD4AACSAAAsAoblAoYLAoVDAAAAAoXjAABcAABmAoaNAAAKAAAsAAGAApEDAohPAoghAAASAACOAojLAAAAApDNAo0nAozhAouXAopTAAAaAorlAAHOAotjAADmAAEcAoyTAoxVAAAQAACCAABaAACOApChAo7TAo4VAAAQAo6XAAAaAACCApBlApAXAo_jAABUAABmAABaAAGAAACOAAAsAAB8AqXLAqWNAp1nApOHApLFAAAYApNDAAAUAAB8ApeDApRFAAACApXPApUrAAAwApWhAAASAACOApZjAAHSApdhApclAADKAAEcAACOAp0hAphPAAASAptTApkVAAAQApmlAADKApoXAAAaApsFAprjAABiAAEcAAB8ApzFApwlAADKApyjAABiAAEcAAB8AAEwAp9HAp8jAp5DAAAUAp7FAAAYAAB8AABmAqDFAqClAqBjAAGWAABmAAGAAqVhAqGPAAASAqUlAqPTAqKVAAAQAqOjAqNDAABUAAB8AABmAqTDAqSjAABUAABmAAB8AAGAAACOAAAeAAAWArMFArLDAqgHAqdLAAAUAqfNAAAYAAAsAq0NAqjLAAACAqzhAqqnAqnrAAGsAqplAAC4AAHgAqyjAqtPAAASAqxJAqwlAAHYAAGAAAAWAABmAADGArKJArBjArALAq5lAABcAq9PAq8hAAASAADGAq_nAACwAAGAAAAsArJlArIrArFPAAAwArHLAADyAAAsAACcAAEcAAAeAAB2AABgBEXHA2OBAtzZArSrAAFaAtONArxJArgLArXbAAAWArZPAABKArbDAAAAArdFAAAKArfdAAAeAAB8AriPAABKArkhAACAArwbArndAAAeArpDAAB2ArrFAAAKArvpArulAAFkAADyAAA2AAEAAsxLAsGDAr1bAAB2Ar3PAAEmAsFpAr6XAACmAr8dAAFYAr-lAAE6AsEVAsBTAAEoAsDhAACAAAB0AAAIAAA2AsaFAsJPAAEyAsZpAsMbAAFMAsOdAABgAsQXAACmAsYVAsThAACAAsVnAAEuAsXlAAFGAAGAAAAIAAA2AsmdAsdPAAAyAslpAsgnAADwAsiXAACmAsklAAFWAAC4AAA2AswbAspPAADiAsvpAsslAAFkAsunAAHkAAC4AAA2AAB8AszhAACAAtNbAtMlAs3DAAB2AtBFAs6dAABgAs8XAACmAs-pAAFkAtAPAAEyAAA2AtJdAtEXAACmAtGPAAAyAtIpAAFkAAA2AtLjAAEcAACkAADyAAEAAtQhAACAAtSXAACmAtynAtxdAtglAtXbAAGAAtfLAtaPAAFSAteVAtdpAADwAAA2AAAIAAEAAtwLAtrPAtkJAABKAtqTAtnpAADwAtpbAADiAACSAAAaAtvVAtupAADwAAA2AAAIAADyAAF-AAGsAzDJAu8rAuXbAt4LAAEKAt6DAAEOAuGNAt9dAAEGAt_PAADeAuBnAAH0AuDFAAAKAuFlAAG-AAC4AuWFAuJdAAFsAuLPAADeAuNnAAHAAuRXAuQlAAG-AADKAuVTAuUlAAG-AADKAAAaAAACAurdAuaFAAFsAucNAAEGAuePAADeAumLAuhjAACcAujnAAF6AullAAD8AAEcAuonAAF6AuqjAACcAAHoAuzNAuunAAH0AuwPAADeAuyjAACcAABmAu7LAu2PAADeAu4jAACcAu6lAAD8AAEcAAAsAxMNAvpPAvabAvBLAADiAvDDAADgAvFdAAAyAvHFAAAKAvXjAvKpAADIAvWlAvNXAAEYAvVTAvQVAAA0AvShAADkAvUnAADmAABwAAGMAADyAvZhAADkAABCAvcFAAAKAvedAAAyAvoDAvhLAAAAAvnlAvkjAABUAvmhAADkAABCAADyAAB8AwHbAv4LAvtDAAAAAvvdAAAsAvzjAvypAAGYAAA2Av3nAv2pAAHkAAA2AABmAwCDAv7dAAD2AwBlAv-jAABUAwAhAABQAABCAADyAwGlAwFpAAFkAAA2AADyAwhLAwSjAwLnAADmAwNlAABcAwPFAAAKAwRDAAAAAAC4AwglAwVnAADKAwfdAwYXAAEEAweVAwbFAAAKAwdDAAAAAAFiAAAIAABmAAEcAxLhAwkFAAAKAwynAwxpAwodAABwAwqXAAEWAwwVAwvDAwulAAHOAADyAAB8AAAIAAA2AxKlAw7XAw2dAAEEAw6DAw5pAAD4AAA2AAB8AxJVAxEDAw_jAABUAxDTAxCdAADsAABmAAHKAxITAxHdAADsAAB8AAGMAAAIAADyAAEAAxwPAxbLAxQbAADiAxShAADkAxajAxVpAADIAxZnAxYlAABcAACSAAGsAABCAxdhAADkAxvdAxubAxlXAxiDAABMAxkFAADqAAACAxtnAxoFAADqAxsTAxrDAADgAAACAAAaAAGsAAEAAAF-AyebAyFXAx0DAABMAx2LAAD-AyAdAx5TAAD6Ax_VAx-lAx9pAAFkAAA2AADyAAAmAyEjAyDlAAEYAADyAAGCAydVAycnAyRdAyOLAyLjAACqAyNhAACUAABCAyQpAADwAAA2AybhAyUDAABQAyWLAACUAyaFAyZTAADYAAAaAAACAAF-AAGsAAAIAy0LAyzVAyynAyrjAykFAABiAyqpAyndAADwAypDAAAAAAB8AAA2AyxdAyuTAADsAywpAADwAAA2AAGCAAGsAAAmAzChAzBnAzAdAy7TAy6pAABwAAA2Ay_VAy-pAABwAAA2AAAmAAAsAAGsAAEAA0hbAzwdAzPrAzIDAAEOAzKFAAFsAzMlAAG-AzOnAAF6AAC4AzvhAzSDAABQAzcNAzVLAAAsAzblAzYpAACSAzaPAAAyAAA2AADyAzunAzfpAABwAznTAziFAACOAzmPAzlLAADiAAACAAA2AztPAzqLAADiAzsFAACOAAACAAA2AAGsAAGeA0ghAzzDAABQA0fNA0QLAz3PAADiAz9nAz6pAAHkAz8rAAH4AAA2A0PjA0GlA0BXAAEYA0DrAACcA0FpAACSAAA2A0KXA0JFAADaAAC4A0OVA0NTAAFeAADcAAAIAABmA0eFA0ZlA0UpAACSA0WPAADWA0YrAAG-AAA2A0djA0crAACcAADyAABcAABOAAAeAAGeA1fdA1ehA0lFAACOA0znA0opAABwA0yLA0vPA0sNAAAyA0uDAAHEAACyA0xrAAF6AAA2AAAWA1PNA1OLA03PAAAyA09lA06pAAFWA08rAAECAAA2A1HXA1ATAAB0A1GjA1DpAAEgA1FrAACcAAA2AAEcA1NjA1MVA1LTAADsAAGkAAAIAAEcAAAWA1djA1YXA1XDA1UTAAB0A1WrAACcAAGsAACyA1clA1bDAABUAACyAAEaAADmAAGeA2NNA2MLA2HjA14DA1zXA1uPA1npAABuA1pFAAACA1rnAAHSA1thAAHEAABwA1wlAABUA1ynAAHSAAGAA11lAABUA13nAAHSAAGAA2GFA17nAABiA2FhA1-PAADWA2CXA2BlAAGWAAGAA2ElAAGWAAGAAAGeAAB8A2LnA2KlAADKAAEcAABmAAAWAAAeA8EbA4FDA2yFA2TrAAEOA2rNA2WLAAACA2YhAABQA2qlA2bXAABMA2ddAAB8A2jZA2gPAACaA2ipAAFkAAA2A2lPAACaA2pJA2ojAAHYAABCAAGeAADyA2thAABQA2vXAABMA2xdAAB8AAF-A20hAABQA3qNA3HdA24LAAAsA26rAAEOA3CJA3BlA2-jAAEIA3AnAAGAAABiAADyA3GnA3FlAAGAAADyAAGwA3pZA3SJA3LLAAAWA3NrAAEOA3RjA3QlAAEcAADyAACQA3YpA3VrAAEOA3XjAAA-AACQA3onA3nPA3cLAADiA3eXAABMA3grAAEOA3mTA3ljA3klAAEcAADyAACQAAB0AADCAABwAABgA4EJA3trAAEOA4DdA4CnA35TA3yXAABMA34ZA31LAAAWA33lAAGAAADyAAGUA4BZA38LAAAWA4AVA3_lAAGAAADyAAAQAAGUAAGsAAF-AAAKA6JLA4yNA4JdAAAsA4fZA4MJAAAWA4OPAADiA4UpA4RlAAFkA4TjAAA-AABUA4YnA4XrAAH4AAA2A4eFA4dlA4crAAG-AAA2AADQAAC6A4nnA4iPAADiA4kpAAHkA4mrAAH4AAA2A4xFA4qPAADiA4wlA4tpAAFkA4vrAAG-AAA2AAHaAABgA5iJA41ZAAAWA5PdA4-nA45pAADwA47rAAF6A49PAADiAAA2A5ITA5DFA5CrAAFsAAGsA5HjA5GlAABcAAC4AABiA5OrA5LFAAFsA5NlAAG-AAC4AAGsA5hhA5YjA5TpAAGYA5VrAAB4A5XPAADiAAA2A5gnA5bPAADiA5frA5elAAG-AABUAAGCAABmAAF-A6IFA53dA5snA5nrAAFsA5pPAADiA5rpAADwAAA2A50TA5vXAABaA5zlA5yrAAFsAAGsAAHOA52rAAFsAAGsA6HZA6AlA57jAAEcA59pAAFkA5_PAADiAADIA6CPAADiA6GpA6FjAAA-AABUAADQAAAeAAAKA7hFA6-lA6XdA6OrAAFsA6UNA6RPAAAyA6TpAAFkAAA2A6WnAAGAAAGsA6rNA6apAAFkA6oPA6nJA6eZAABKA6ghAADWA6mnA6jrAAG-A6ljAADmAABCAABwAAAAA6qrAAG-AAA2A69ZA6ujAAEcA6wpAAFkA68nA67PA62TA61JAABKAAAAA66VA65JAABKAAAAAAEeAAEiAAHSAAFYA7WNA7VJA7KPA7DdAAAyA7FZAABKA7JnA7IjAADmAABUAAHaA7UrA7NdAAFsA7TjA7QZAABAA7SnAADmAAHaAABUAADyAAAAA7gnA7bdA7arAAFsAADyA7fJA7erAAHAAADyAAAAAADKA8DJA8CNA7zlA7qdA7njAAEIA7pnAAGAAABiA7yZA7tjAAEcA7vPAABKA7xpAAFkAAEiAABgA75dA74nA73jAADmAABUAAC4A8BjA8AZA79PAABKA7_rAABAAADyAABgAABUAAACAAAAA_2dA9DFA8IhAACOA8KrAAFsA9CLA8bNA8OPAAAyA8apA8XZA8SlAAFWA8UDAAACA8WjAAA-AABUA8ZDAAACAAB2AAA2A8vTA8unA8lZA8gpAADwA8kPA8jlAAFSAACSAAA2A8nXAABaA8ppAADwA8tlA8sPAAFSAAA2AACSAAGsA9BVA9AnA85ZA80pAADwA84lA83PAAFSAAA2AACSA89lA88DAAC4AAB2A8_pAADwAACSAAGsAAAQAAEAA-1nA94ZA9lLA9cJA9JlAABeA9LjAABmA9NPAABKA9TTA9QVAADsA9SXAAD6AAAIA9VNAAAeA9bVA9YpAADwA9arAAF6AAA2AAA0A9epAADwA9iPA9hNAAAyAAAKA9krAAF6AAA2A9vJA9oNAAAeA9qpAADwA9sPAABKA9urAAF6AAA2A9xjAABmA9zpAADwA93PA92NAAAyAAAKAADIA-oLA-PNA98lAADKA9-pAADwA-APAAAyA-EJA-DjAADmAAEcA-ODA-NXA-MhA-JTAAB0A-LrAAF6AAA2AACSAAGoAAB2A-nhA-SpAABwA-cXA-VTAAB0A-bDA-YPAAHEA-arAAF6AAA2AAB2A-mJA-llA-gPAAFSA-kVA-jrAAF6AAA2AAAIAAGGAAAKAAGUA-0NA-zJA-spAADwA-uPAAAyA-yhA-xrAAF6AAA2AACMAAAWAAFMA_hNA_MJA-5ZAAAeA_LlA--LA-9jAABcAABiA_APAAAyA_KpA_FXA_EDAAD4AAB2A_JTA_IVAADsAAAIAAGQAAGSAAFOA_YLA_VpA_QlAAFWA_UZA_TjAAA-AABiAAFOA_XPAAAyAAC6A_gZA_fjA_cpAAA-A_ePAAAyAAC6AABiAAAWA_1JA_uLA_pZA_ojA_nrAABAAAGsAABiA_tlA_sjAABcAABiAAFOA_0ZA_zjA_yrAABAAAGsAABiAAFMAAAKBDqZBBNJBAuhBATNA_8FAAHWBAIjA__PAABKBABrAABABAFlBAEpAAA-AAA2BAHnAADmAAGABASDBARlBAMLAABsBAOPAABKBAQnAAG8AABiAADSAAB8BAtLBAWPAABKBAerBAZjAABABAblAAA6BAdDAABsAABUBAsVBArnBAiDAABsBAqpBAlTAAFcBAnjAAA-BAplAAA8AABUAAA2AAGsAAAmAAAsBBMLBA9lBAyjAABcBA8NBA5FBA2DAAACBA4nAADKAADMBA7nAADKAABiAAF-BBLnBBCjBBBNAADmAAF-BBKFBBJNBBGPAABKBBIDAAACAABUAAF-AADSAAGAAAEABCzFBCKNBB3LBBgPBBTDAAACBBbjBBWhAADWBBYpAAA-BBalAAFUAACSBBfnBBelAADKAABUAADMBBqpBBjDAAACBBljAAA-BBpnBBolAADKAABUAADMBBsDAAACBB2lBBvnAADKBB1hBB0jBBzrAABAAAA2AADIAABwAADQBCJhBCAjBB7rAABABB9PAADWBB_pAAA-AAA2BCCPAADWBCIDBCHlBCGnAAC4AACqAABcAAAAAAEABCsnBCrLBCqDBCbTBCUPBCRXAABIBCThAAHEAAF-BCWrAAHABCapBCZVAAFcAAAmAAA2BCfPBCehAAHEAAF-BCpVBCmjBCjrAABABClpAAA-AAA2BColAAC4AAEIAAA0AAD2AAAsBCyjBCxhBCwrAABAAAGsAAF-AADmBDpLBDoNBDdnBDQPBDPDBDAXBC7lAADKBC9pAABuBC_hAAHEAACSBDKjBDJTBDElAADKBDGpAAA-BDIhAAHEAACSAAGuBDOTBDNlAADKAADSAAGuAAB8BDWpBDTjAAA-BDVlAADKAADSBDchBDbjBDarAABAAAA2AADIAADCBDhpBDgjAAA-AABiBDnPBDmhBDlDAAHEAAB8AABwAAC6AAAKAACKBEWFBEBNBEADBDvLAAACBD_hBD6lBDznAAC4BD1PAADWBD5JBD4jAAHYAABmAAAWBD-nBD9rAAHAAADyAAGAAAEAAAB2BENnBEMJBELLBEKDBEHjAACwBEJrAAHAAAGCAAB2AAAsAAAeBEVJBEULBETjBESlAABcAAGAAABmAAAsAAAeAABgBMrNBJILBG1JBFIbBEdZAAAWBEfdAAAsBExnBEsBBEjFAAAKBElDAAAABEnpAAHkBEpPAADiBErrAAH4AAA2BEujAADmBEwrAAH4AACcBE9FBE0BAAAKBE8jBE3lAABcBE5PAADiBE7DAAACAAHaAABmBFHBBFAPAADiBFGrBFDlAAG-BFFDAAAAAAC4AAHAAABgBGAZBFLdAAAeBFflBFWFBFPBAAAKBFRjAABcBFTDAAACBFVrAAA6AACcBFYjAABcBFeDBFbBAAAABFdrAAA6AACcAAB8BFxFBFiBAAAKBFujBFlDAAACBFnpAAA-BFthBFqPAABKBFsrAABAAAA2AACSBFwDAAACAABUBF_DBF0BAAAABF-jBF9hBF4PAABKBF6rAABABF8nAADmAAGAAACOAADSAAB8BGYBBGDFAAAKBGVdBGKnBGHlAADKBGJjAADmAAEcBGMDAAAABGUlBGRTBGQrAAECAAHABGTjAABcAAFiAAC4BGXDAAAAAAB8BGqdBGhlBGcnAADKBGejAABcBGgrAAECAACcBGpjBGknAADmBGoDBGnFAAACAAFOAAB2AAEcBGwjBGvFBGuDAAACAAB2AABgBG0FBGzDAAACAAB2AABgBHndBG4bAAAsBHmBBHNZBG8FAABgBHGnBG_DAAFYBHBlAADKBHDpAADwBHFjAABmAAFEBHIDAAFYBHMlBHLrAAECAAHAAAC4BHZlBHQnAADKBHYDBHTFAAACBHVPAAAyBHXrAAECAAHAAAAcBHlDBHinBHdpAADwBHfPAAAyBHhjAAHSAADIBHkFAAACAAGmAAAcAAAMBIRFBIQBBH5ZBHsbAAFMBHuDAAACBH0jBHxlAAGWBHznAABiAAGABH4lBH3nAADKAAF2AAFEBINbBIEnBH9DAAACBH_lAADKBIBPAADiBIDjAABiAAFEBIGPAADiBIKlBIJjAAGWAABmBIMDAAACAAG2BIPDAAACAAAcAAAMBJHBBJGZBIjbBIcjBIXlAAEcBIZnAAHoBIbDAAB2AAC4BIePAADiBIinBIhpAAHkAADIAAFoBJFDBI6jBInlAABUBIxTBIqpAAA-BIwhBItrAABABIvPAAEmAAA2AACOBI5hBI0rAABABI2PAAEmBI4nAAHSAAGAAACOBJEnBI_TBI-lAADKAAE4BJBPAAEmBJDlAADKAAE4AAFoAAB8AAFqAAAMBLWJBJ5ZBJMdAAAeBJkFBJjDBJQbAACyBJSBAAAKBJcjBJVPAABKBJbhBJYrAABABJalAAHYAADyAAEABJilBJfPAABKBJhrAAHQAACcAAFQAAAUBJ4bBJvlBJojAAEcBJuDBJrBAAB2BJtrAAG-AACcAAAUBJ3DBJyBAAB2BJ2jBJ1rAABAAADyAAFQAAAUAADoBKxbBKOdBKNDBJ-BAAD2BKGlBKBFAAB8BKDnAAGABKFjAAEIAABiBKIFAAB8BKMnBKLjAADmAAFQAAGOAAAUBKiBBKhDBKSFAAAKBKalBKVnAAHOBKXpAAFkBKZrAAG-AAHABKgnBKdPAADgBKfrAAHyAADyAAGOAAAUBKslBKrFBKqDBKnjAAHYBKprAAG-AACcAAAUAABgBKwnBKvjAADmAAFQAAHmBLVBBK0FAAAKBLUdBLBnBK4PAAAyBLAhBK7pAABwBK_DBK-rAAF6AAA2AAAUAAEABLTDBLEPAAAyBLMTBLLhBLIXAAB0BLKVAADsAAAIAAEABLSVBLRjBLQlAABUAAGOAAHMAAE0AAAUAADoAAFgBMqBBMBZBLsFBLrDBLcbAAB2BLedAABgBLmjBLhlAABUBLlhBLkrAABAAADyAAEABLqlBLpnAAC4AACqAABcAAAUBMADBL3jBLwlAABUBL0dBLznAABmAAGOBL2bAAB2AADoBL5bAAB2BL_dBL-nBL9lAAHaAABcAAFoAADoAAAUBMpbBMoDBMVdBMOlBMHFAAB8BMJnAAGABMLPAAAyBMNrAAG-AAHABMQFAAB8BMUnBMTrAAF6AADyAAGOBMnFBMilBMZnAAC4BMhhBMcpAACSBMePAACaBMgjAABUAABmAAGeBMmnBMlrAAGiAADyAABeAAFqAAAUAAAWAAAMBSLFBPwdBOJnBNmBBMxZAABgBNDbBM0DAAB8BNCLBM3JAACKBM5lAAGABNBhBM8pAABwBM-PAADiBNAjAABiAADIAAGeAAAUBNbJBNGPAADqBNULBNJlAAGcBNPTBNMpAADwBNOjAABiAAEcBNTVBNSjAABiAAEcAAA0BNahBNXrAAF6BNZpAABwAAA2AAEABNlhBNkDBNflAAC4BNhpAABwBNjjAABiAAEcAAAcAAGeBN4DBNprAAF6BN3JBNuLBNtjAACwAACcBNwbAAB8BN2ZBNzpAADwBN1PAABKAAA2AAFgAAAMBOILBOHJBOAZBN9jAABmBN_lAABeAABUBOGbBODjAACqBOFlAAGAAABUAAB2AAAMAAAUBO7BBOgDBONZAABgBOPbAAB8BOZJBOSLAAAABOYlBOVPAADqBOXrAAFuAAGsAADKBOflBOehBOdjAABUAADmAAGeAAEaBO6lBOjZAABgBOvbBOuLBOnJAACKBOthBOqpAACSBOsrAAG-AAGsAAGeAAAUBO5JBO4LBO1TBO0rAAH2AAGsBO3rAAH2AAGsAAAUAAAcAAGIBPvJBPaLBPFZBPErBPBlAAA6BPDDAABOAAGIAAGsBPNbBPMrBPJlAAG-BPLDAAB8AAGIAAGsBPZlBPUTBPTrBPSDAAFuAAB2AAGsBPYrBPXDAAFuAAB2AAGsAAGKBPuDBPdbAAB8BPtZBPsrBPrhBPijAABABPoXBPlTAAB0BPnlAAFuAADKBPqlAAFuAADKAAEAAAGsAAFgAAAUAAAMBRUZBQjbBQElBP7BBP2nAAFOBP4pAAFkBP6rAAG-AAGsBQDJBP-LAAAWBQAjAAEcBQCrAAG-AACcAAAMBQaLBQHJAAAWBQZBBQWnBQLPAADiBQNjAABiBQRTBQQDAAB2AAFEBQVVBQUDAAB2AAFEAAA0BQYDAAB2AAGIAAAMBQiDBQdBAAB2BQhrBQgjAABAAAFQAADyAAAUBRTDBRSLBQ_BBQulBQpJAAAABQrnAAC4BQtjAABUAADmBQ-nBQxjAABiBQzPAAEmBQ5TBQ2pAAEuBQ4JAAAAAADIBQ9VBQ8JAAAAAAEIAAA0AAGABRRJBRMjBRDlAABcBRLhBRGPAABKBRIrAABABRKnAACwAAGAAAF-BRQlBRPrAAA6AACcAAA4AAAMAAAsAAC8BR-bBR9JBR8BBRlnBReLBRbjAABiBRdrAAHCAAGCBRkDBRhlAAC4BRjrAAGiAADyAAAUBR1LBRoPAADiBR0rBRrlAAG-BRxXBRwhBRvDAAAAAAGIAAF-BRzDAAAAAAGIAAGsBR7lBR4pAAFkBR6rAAG-AAGsAADKAAAgAAAeBSKJBSJBBSIDBSFnBSELAAAAAAAsBSHLAAAAAAAsAAC8AAAgAAAeAAAYB5MRBgDHBXwNBSRFAAAYBUtdBTKZBShbBSWJAAAeBSYBAAAgBSaDAAC8BSenBSdLAAAsAAAABSgLAAAsAAAABSjJAAAeBSlBAAAgBS9nBSuLBSplAADKBStpBSsrAAGsAAG-AAFkBS8PBSxrAAGsBS7lBS2XBS1DAAGIAAAABS4hAAF-BS6DAAGIAAAAAAG-AADiBTFLBTADAAAUBTElBTDrAADyAAGiAAC4BTJjBTIrAAGCAAHCAABiBT8bBTNDAAC8BTPLAAAsBTjBBTSJAAAMBTYjBTVlAAA4BTXrAACcAAA6BTilBTbhAAF-BThPBTgrBTfnAAGAAACwAABAAABKAABcBT1lBTmnAAGABT0jBTzPBTuTBTrVAAA0BTtJAAEIAAAABTypBTxJAADIAAAAAAEuAAEmAABiBT7JBT6nBT5jAADmAABUAAC4AAAABUclBUHLBUADAAAUBUGBBUDrAADyBUFjAAFQAABAAAB2BUbJBUKBAAAMBUOnBUNDAAGIAAB2BUaPBUZjBUWTBUTVAAA0BUVDAAFEAAB2BUYDAAFEAAB2AABiAADiAAAWBUmBBUfJAAAMBUlLBUkjBUjrAACcAAG-AAEcAAAWBUsnBUrpBUqrAAGsAAG-AAFkAAFOBWVnBVkBBUxJAAAMBVHLBU0DAAAUBVGbBU3ZAAFgBU5rAAGsBU7hAAEABVFjBVAXBU_lAADKAAFuBVETBVDlAADKAAFuAAB0AABAAAB8BVdZBVWbBVLlAAGKBVRTBVOrAAGsBVQDAAB2AAFuBVTrAAGsBVVDAAB2AAFuBVYrAAGsBVclBVbDAAGIAAB8AAG-BVfrAAGsBVjlBViDAAGIAABOAAA6BWADBVnlAAGIBV_ZBV0bBVrJAAAcBVtLAAAUBVxTBVwrAAGsAAH2BVzrAAGsAAH2BV2LAAAUBV-JBV5hAAGeBV9pBV8rAAGsAAG-AACSAACKAABgBWUZBWTbBWKJBWFlAAEaBWHhAAGeBWJjAADmAABUBWSLBWNlAADKBWRPBWQrAAGsAAFuAADqAAAAAAB8AABgBW5BBWoDBWZLAAAUBWbJAAAMBWjZBWebAAB2BWijBWhlAABUAAGAAACqBWnjBWmlAABUAABeAABmBW4rBWrJAAAMBW1LBW0bBWvZAAFgBWzpBWyPAAA2AABKAADwAAB8BW3jAACcAACwAAF6BXvZBXebBXHJBW-hAAGeBXADAAAcBXGlBXFpBXEjAAEcAABiAABwAAC4BXdPBXQLBXLhAAEABXPrBXOpAAA2AABwAAF6BXclBXXTBXUVAAA0BXWjAAEcAABiBXbpBXajAAEcAABiAADwAAGcAADqBXuDBXhLAAAUBXtJBXslBXlhAAGeBXrpBXqPBXpjAADIAABiAADiAABwAAGAAACKAAB8AABgBbULBZHJBX0BAAAMBYeZBX3bAAAWBX5DAAAUBYNdBX8FAAFqBYClBX_nAABeBYBrAADyAAGiBYMnBYFhAAGeBYLpBYKPBYJjAABmAABUAACaAACSAAC4BYVlBYUFBYRnAAGOBYTrAADyAAF6AAB8BYdFBYcnBYbPBYarAAHAAAG-AAAyAAGAAAB8BY0FBYhDAAAUBYrjBYqbBYldAADoBYnnAAFoBYplAABcAAHaAAB2BYzlBYwdBYvbAADoAAB2BYynAAGOAABmAABUBY2DAAAUBZGbBZFdBY-jBY7lAABcBY9nAACqAAC4BZElBZBhAAEABZDrAADyAABAAABUAABgAAB2BalZBZubBZLBAAFgBZtFBZOdAADoBZinBZRDAAAUBZhPBZaTBZVVAAE0BZXjAAHMBZZlAAGOAABUBZchAAEABZgXBZfVAAAIAADsAAB0AAAyBZsPBZlhAAEABZrpBZoDAAAUBZqrAAA2AAF6AABwAAAyAAAKBaSdBZ_BBZ2lBZznAAHmBZ1jAAFQAADmBZ4FAABgBZ6DAAAUBZ-jBZ9rAACcAAG-AAHYBaBDAAAUBaRFBaKlBaFnAAGOBaJPBaIrAADyAAHyAADgBaQnBaPpBaOrAAHAAAG-AAFkAAHOAAAKBaUDAAAUBakBBadlBacFBaZnAAGOBabjAAFQAADmAAB8BajFBainBahjAABiAAEIAAGAAAB8AAD2BbTdBa8FBapbAADoBazlBasDAAAUBayBBavjAAFQBaxrAADyAABAAAB2Ba7jBa2DAAAUBa6BBa5rAACcAAG-AAB2AAEcBa-DAAAUBbSbBbRBBbIjBbDlAAFQBbHPBbGrAACcAAHQAABKBbQPBbLhAAEABbPrBbOlAADyAAHYAABAAABKAAAKAACyAAAeBdoJBc3dBcOFBbZBAAAMBbbZAAFqBb_bBbeDAAB8BbqjBbhnAAFoBbnTBbmPBbllAAE4AADKAAEmBbplAAE4AADKBb-lBb1TBbuhAACOBb0rBbzPBbynAAGAAAHSAAEmAABABb9pBb4hAACOBb8rBb7PAAA2AAEmAABAAAA-AABUBcHjBcGPBcDnAAFoBcFpAADIAAHkAADiBcNlBcMnBcLDAAC4AAB2AAHoAAEcBcQBAAAMBcoZBcVbBcUDAAAcAAACBcfnBcePBcblBcaDAAG2AAACBcdjAABmAAGWAADiBcnDBcmlBclPBckjAAFEAABiAADiAADKAAACBc2bBc1DBcwjBctlAAFEBcvnAAF2AADKBc0lBcznAAGAAABiAAGWAAACAAFMBdnbBc6BAAAMBdUZBdJlBc-DAAAcBdCnBdBFAAGmAAACBdIpBdHPBdGjAADIAAHSAAAyAADwBdTnBdMDAAAcBdSFBdRPBdQrAAHAAAECAAAyAAACAADKBdmFBddnBdcDBdZlAAC4BdbrAAHAAAECAAFYBdlDBdklBdjpBdijAAFEAABmAADwAADKAAFYAABgAAAsBfWbBefZBeIBBd3dBdyjBdvFAABgBdxDAAB2AAACBd0FAABgBd2DAAB2AAACBeBlBd6jAAEcBeAnBd9DAAB2Bd_FAAFOAAACAADmBeHnBeGjBeFrAACcAAECAABcAADKBeeFBeNdBeMDAAB8AAAABeZnBeYDBeRlAAC4BeVTBeUjAAFiAABcBeXrAAHAAAECAAAABedlBecjAAEcAADmAADKAAAKBfVdBfClBexFBekDAAB8BewBBenjAADSBephAACOBevPBeurBetnAAGAAADmAABAAABKAAAABfBBBe2jBe1DAABUAAACBfADBe_pBe6hAACSBe-PBe9rAAA2AABAAABKAAA-AAACAAAKBfMFBfLjBfGDAAB8BfKBBfJrAACcAAA6AAAAAABcBfUBBfTjBfSDBfRrAACcAAA6AAACAABcAAAKAAAeBgCZBgBdBfwnBflFBfcBAABgBfkPBffrAAHABfjlBfiDAAC4AAAAAAG-AADiBfvBBfojAABmBfulBftPBfsDAAHaAAACAADiAABcAAAKBf2BBf1jBf0rAACcAAH4AADmBgAFBf_DBf-pBf9PBf8rAAA2AAH4AADiAAHkAAAAAAAKAAAsAAAWBuNBBoYbBkndBg0ZBgJFAABgBgfNBgUnBgNJAAAeBgPLAAAsBgRjAABmBgTlAAGAAABcBgWJAAAeBgYLAAAsBgaDAAB2BgejBgdrAAGCAAHAAACwBghDAAB2BgzLBgkhAAEABgqlBgnnAAGABgprAADyAAHABgynBgxPBguJAAAWBgwjAABmAAHYAADWAAC4AAACBjSJBhtFBg4LAACKBg6NAAAKBhGnBhDpBg-PAAC6BhAhAABwBhCDAAB8AAHEBhFjAABiAAA-BhUPBhPpBhKhAADCBhMjAADIBhOrAAA2AABABhTjBhSlAADSAADKAAA-BhWDAAB8BhmXBhdjBhaTAAGuBhclAADSAADKBhfTAAGuBhllBhkpBhjhAACSAAHEAAA-AADKBhslBhrpBhqhAACSAAHEAABuAADKBiXNBh2nBhxjAADmBhzhAAF-Bh1rAAGsAABABh4LAAAsBh6DAAD2BiKTBiHPBh-VAAA0BiCjBiBlAAEIAAC4BiGrBiFpAAA2AAA-AABABiJhAAF-AAHEBiSPBiRrBiOpAAA2BiQVAAAmAAFcAAHABiWXBiVhAAF-AAHEAABIBirLBiahAAEABikjBijPBieDAAAABiglAABcBiinAACqAAC4AADWBiqrBipPBiopAAA2AAA-AADWAABABjDPBi6pBi5DBiwlAADQBi4nBizhAABwBi1jAADIBi3rAAA2AABAAADKAAACBjCDBjBjBi-nAADMBjAlAABUAADKAAA-AAACBjRDBjKjBjHnAADMBjJlAABUAADKBjQhBjPpBjOlAACSAAFUAAA-AADWAAACBjyhBjVLAAEABjllBjYnAAGABjijBjbFAADSBjdNAAF-BjhPBjgDAABUAAACAABKBjkNAAF-AADmBjxjBjoNAAF-BjsFBjrnAABiAADKBjwDBjvnAADMAADKAAACAABcBkONBj1LAAAsBkNPBkGrBj5VAAAmBj7nAAGsBkFDBj-pAAA2BkETBkDjBkClAABUAAA8AAA-AAFcAABsBkMjBkLlBkKDAABUAABsAAA6AABAAABKBkmFBkbjBkSDAAB8BkUlAADSBkaLBkZPBkYnAABiAAG8AABKAABsBklPBkkrBkhlBkgnAAGAAADmBkjpAAA2AAA-AABAAABKAAHWBnbFBlqnBk_NBksJAAAKBk0LBkvZAAFMBkxjAABiBkzrAAGsAABABk6ZBk3lAAFOBk5jAABiAABcBk8jAABiBk-rAAGsAABABlVJBlKLBlDZAAAWBlFjAABiBlJpBlIPAAC6AAAyAAA-BlOpBlNPAAC6AAAyBlUlBlRZAAFOBlTjAABiAAA-AAFWBlpZBlYlAAFOBlmLBllPBlcpAAGSBliXBlfTAAGQBlhVAAAIAADsBlkDAAB2AAD4AAAyBlojAABiAABcAAAeBmoZBl5LBluNAAFMBlwJAAAWBl4pBl3PBl0hAACMBl2rAAA2AAF6AAAyAADwBmTNBl8hAAGUBmSpBmJXBmAJAAAKBmClAAGGBmIPBmFVAAAIBmHrAAA2AAF6AAFSBmRTBmMDAAB2BmQPBmPrAAA2AAF6AAHEAAB0AABwBmnlBmmpBmlPBmiJBmZDAAB2BmbXAAGoBmdhAACSBmhTBmgrAAA2AAF6AAB0BmkjAAEcAADmAAAyAADwAADKBm8LBmzJBmyjBmxpBmuPAADIBmwNAAAKAAAyAADwAABmBm7NBm6pBm5PBm4rAAA2AAF6AABKAADwAAAeBnGJBnFpBnCPBnBrAAA2AAF6BnENAAAKAAAyAADwBnalBnZjBnYPBnTTBnSNBnNVAAA0BnRpBnQrAAA2AAF6AADwAAAeBnXVBnWXAAAIAAD6AADsAABKAABmAABeBoXhBoWrBnfLAAEABoHNBn0TBnjVAAAQBnlnAAGsBntZBnqlBnppAACSAADwBnsDAAB2AAC4BnzpBnwlAACSBnyPAAA2AAFSAADwBn2nAAGsBoAZBn_XBn-pBn7lAACSBn9PAAA2AAFSAADwAABaBoGpBoDPAAA2BoFlAACSAAFSAADwBoVPBoKpAAA2BoOZBoNDAAB2AAACBoUlBoTDBoSjAABUAAA-AAACAAFWAAAyAAFsAACOBsYDBqVLBo-FBodJAAAABofNAAACBovlBoqdBojjAABUBolZAABgBopPBoorAADyAABAAABKBosnAAC4BoujAABUAADmBo5dBoyZAABgBo4jBo3PBo2pAAEiAAFkAABKAAEcBo9jBo8nAABiAAGAAAEIBpilBpLNBpCnAADKBpIdBpFJAAAABpHrAADyAAHABpKrAADyAAFsBpNJAAAABpZPBpQrAADyBpYdBpTjAABUBpXZBpWnAAHaAADmAABAAAFsBphdBpgZBpdnAAHaBpfjAABUAADmAABKAAAyBqKdBp3NBpmZAAFYBp2jBp1pBpqnAAHSBpsPAAEiBpyTBpvVAAEeBpxJAAAAAABKBp0JAAAAAABKAAFkAAEcBqJpBp8PBp7rAAA2AAG-Bp-JAAAABqIZBqHhBqCnAABwBqGrBqFjAABCAADmAAG-AADWAABKAAFkBqUrBqPNBqOnAAGsAAGABqTPBqSpAAA2AAFkAAAyAAFsBrtNBq-JBqZFAAAKBqrdBqcZAAAeBqklBqjPBqgpAADQBqijAABUAAA-AADiBqqjBqppBqoPAADIAADiAAFkAAEcBq3nBqwTBqvrAAGsAAFsBq2XBqzlAAHOBq1rAAGsAAFsAABaBq9rBq8PBq7pAAA2AADwAADiAAFsBrsZBrTdBrChAAF-BrMjBrFnAABmBrLPBrIrAAGCBrKlAABUAAG-AADiBrSpBrRrBrQPAAA2AADiAAB4AAGYBrlnBrcTBrXrAAGsBrbFBralAAC4AAG-AAFsBriFBrfjAABiBrhlAAC4AABcBrkrAAGsAAFsBrrpBrqrBrpPAAA2AADiAAF6AADwAAAWBsXdBsCZBr7nBryFAABgBr6PBr1lAAHaBr5pBr4rAAA2AAG-AAFkAADiBsBPBsApBr_rAAA2AAH4AAHkAADiBsWJBsVPBsQpBsNnBsIFAAC6BsKlAADQBsMrAAA2AAG-BsPrAAA2AAH4BsUlBsTjAABUAAA-AAFkAADiAAAWAAAsBtsFBtrhBs2NBsdJAAAKBs1rBsgdAAF-BsinAAGsBssTBslZAAGUBsrLBsoVAAAQBsqlAADyAAGAAAAWBs0XBsvZAAGUBszLBsylAADyAAGAAAAWAABMAAEOBtadBs5ZAABgBtRJBtMpBs9nAABwBs_PAADCBtLLBtKXBtJrBtETAAB0BtGjAACQBtIlAADyAAEcAAEOAABMAADiBtQrBtPjAACQAAA-AAEOBtZLBtYrBtVjAACQBtXlAADyAAEcAAEOAAAWBtqLBtprBtiJBtfnAAGwBthlAADyAAGABtklAADyBtojBtnnAABiAAGAAAEIAAEOAAAsAABQBuMrBt1NBt0hBtzXBtydAAF-AAB8AABMAABQBuLLBuKhBt5lAADyBuJXBuIdBuDZBuCPBt_JAAGeBuBjAABCAAHYAACaBuHPBuGpAAA2AAFkAACaAAB8AABMAABQAAACAAEOB2pZBxaJBv9bBvAdBuTNAAAeBuVLAAAWBubjBuYnAABmBualAAEcAADKBurDBueFAAB8BuqnBuhhAAGeBupPBumXBullAAGAAAGWBuolAAGAAAGWAADWAABiBuxXBuwlBuvnAAGAAAHSAABUBu3PBu2lBu1nAAGAAAHSAABUBu_pBu-FBu9nBu8hAABwAAHEAAHSAAACAABuBvChAAGeBv8FBvvnBvUNBvHjAADmBvNXBvKlAAEaBvMDAACyAABUBvPDAACyBvTTBvSrAAGsAACcAAB0BvWLAAAWBvuPBvplBvgXBvbjAAEcBvdVAAAIBvfTAAGkAADsBvoTBvjjAAEcBvnpBvmrAAA2AACcAAEgAAB0BvtpBvsrAAA2AAECAAFWAAAyBv7pBvyLAAAWBv2PBv1rAAA2AAF6Bv6NBv5DAACyAAHEAAAyAABwAACOBwvdBwAhAAGeBwuDBwDNAAAeBwTLBwGFAABOBwMlBwJjAABcBwLrAADyAACcBwSpBwRPBwQrAAA2AAG-AADWAACSBwtPBwonBwXjAABmBwhlBweXBwbVAAAIBwdTAADcAAFeBwgFAAC4AADaBwnXBwmrBwlpAAA2AACSAACcAAEYBwspBwrrAAA2AAH4AAHkAADiAABQBxRrBwyhAAGeBxQDBxHNBw2nAAGsBxGpBw_TBw6PAAA2Bw-LBw9FAAACAACOAADiBxFFBxCPAAA2BxELAAACAADiAACOAABwBxPLBxKlAADyBxOpBxNPAAA2AAAyAACSAAAsAABQBxZDBxYFBxXlBxWnAAC4AAF6AAG-AAFsAAEOB1irBzTNBywPByDbBxuLBxhhAAEABxjnAAGsBxldAAAsBxrTBxoVAAAmBxqpAAA2AABwBxtpAAA2AABwBxwVAAAmBxynAAGsBx6jBx1dAAGCBx5TBx4pAAA2AADwAADsByCFBx9pAAA2ByBdByADAAB8AAAAAADwAABiBydXByGVAAAIByInAAGsByUdByLhAAF-ByTDBySLByPFAAACByRTAAAaAADYAACUAABQByYLByXpAAA2AADwBycjBybhAABCAACUAACqByvDByuLByldByijAAGCByklAADyAAEYBytTByoVAAAmByqlAADyByspAAA2AAFkAAD6AAD-AABMBzGLBzFhBy0dAAF-By2bAAEABzAXBy5nAAGsBy_FBy8TAAAaBy-DAAACAADgAADqBzEDBzDFAAACAADqAABMAADkBzSbBzRhBzKjAABCBzQpBzNnAAGsBzPlAACSAABcAADIAADkAADiB03PB0abB0BLBzYhAAEAB0AFBzznBzclAADyBzsXBzfVAAAIBzlDBziTAAGMBzkdAAB8AADsBzrjBzoTAAHKBzqdAABmAADsAABUBzydBzvDAAB8BzxpAAA2AAD4AAEEBz1pAAA2Bz_dBz-XBz5VAAAIBz7DAAB8Bz9lAADyAAHOAAEWAABwAAAKB0RjB0ElAAEcB0QnB0HdAABmB0PXB0KVAAAIB0OFB0NDAAFiAAAAAAAKAAEEAADKB0ZnB0YlB0XFB0WDAAC4AAAAAAAKAABcAADmB0qLB0hDB0elAADyB0gpAAA2AAFkB0pdB0klAADyB0ojB0nhAABCAABQAABUAAD2B02DB01dB0yjB0vnAABmB0xpAAA2AAHkB00pAAA2AAGYAAAsAAAAB1HbB1GFB1FdB08DAAB8B1ELB0_lAADyB1DjB1ChAABCAADkAABUAAAAAAAyAAAKB1hLB1gDB1fdB1eFB1PjB1OhAABCAADkB1dpB1SlAADyB1cXB1VTAAGMB1bVB1ahB1ZnAABwAADmAADkAAA0AAEYAADIAAAKAAAyAADgAADiB2IbB11dB1uNB1nLAAAsB1tPB1sjB1rlAAEcAAD8AACcAADeB10nB1zPB1yjAABmAACcAADeAAH0B2HFB2GNB2FPB1-LB19nB18jAAHoAACcAAF6B2EjB2DnB2ClAAEcAAD8AAF6AACcAADeAAEGAAFsB2oLB2nDB2cNB2NFAAACB2bdB2aPB2ZnB2WXB2TTAAAaB2VlAADKAAG-B2YlAADKAAG-AAHAAADeAAFsB2mdB2lPB2knB2jFB2ilAAC4AAG-AAAKAAH0AADeAAEGAAEOAAEKB5LrB3QNB3PhB3OXB2vnAAGsB2xdAAF-B3DlB20LAADyB26PB23VAAAIB25pAAA2AADwB3CJB29TAAAaB3BpB3AbAACSAADiAADwAABKB3NbB3GLAAEAB3MPB3JVAAAIB3LpAAA2AADwAAFSAAGAAACmAACAB4uJB3vLB3uhB3VbAAEAB3XlAADyB3tDB3kFB3ddB3cjAACkAAEcB3jXB3iPB3hpAAA2AAFkAAAyAACmB3sdB3rXB3qpB3pPAAA2AAEyAAFkAACmAABgAAB2AACAB4bDB4IFB39dB30bAAB8B38PB33pAAA2B37lB36nAAC4AAHkAAFkAADiB4HPB4ApAAA2B4GnB4FXB4ElAAC4AAFWAACmAADwAAAyB4aPB4LpAAA2B4ZbB4YdB4XXB4QVAAAIB4WhB4VnB4UlAAGAAAFGAAEuAACAAACmAABgAAFMAAEyB4tbB4sPB4fpAAA2B4rXB4qdB4plB4kVAAAIB4oTB4nhAAB0AACAAAEoAAE6AAFYAACmAAEmAAB2B5ALB4_PB4-hB4zbAAEAB49dB48DB47FB44pAAA2B46lAADyAAFkAAAKAAB2AAAeAACAAABKB5KbB5JPB5IDB5HFB5GdAAB8AAAeAAAKAAAAAABKAAAWAAFaCRuZCE_bB8sdB6FBB5SFAABgB5UDAAB2B6AHB5tNB5YJAAAeB5ijB5blAAEcB5drAACcB5hPB5gLAAAsAADyAAAwB5kLAAAsB5slB5pPB5onAAGAAACwB5rhAADGAAASAABcB5_LB5whAADGB56nB5zjAABmB55PB52JAAAWB54lAAGAAAHYAAASB5-rB59lAAHgAAC4AAGsAAACB6ELB6DNAAAsAAAYAAAUB7ZJB6ILAAAWB6KNAAAeB6snB6lHB6gFB6PhAACOB6fPB6SlAAGAB6YTB6VDAAB8B6XjAABmAABUB6eVB6bjAABmB6dDAAB8AABUAAAQAAASB6ilAAGAB6kjAABmAAGWB6njAABmB6rDB6qFAAB8AAAYAAAUB7UHB7FDB6whAAEwB7EPB65TB60FAAB8B64lB63jAAEcAABiAADKB7DVB7ClB7BXB6-FAAB8B7AjAAEcAABiAAAaAADKAAAQAAASB7TFB7OPB7NjB7KhAACOB7MlAAEcAADKAAHSB7SrB7RhAACOAAASAAAwAAACB7YFB7XDAAB8AAAUAAAYB8rHB8EFB7dDAAB8B8BPB8ALB7hNAAAsB7xnB7khAACOB7sTB7nlAAGAB7pXAABaB7rjAABmAABUB7wVB7vXAACCAAAaAAAQB7zhAACOB75XB72TAABaB74VAACCAAAQB7_TB7-lB79jAAEcAADmAAHOAAAaAAAAB8DhAACOAAASB8QnB8HlAAGAB8LLB8KNAAAsAAAKB8PDB8OjAABmAABcAAAAB8qNB8TLAAAsB8pDB8iPB8hlB8epB8ZhAACSB8bXAAD4B8djAAEcAABiB8ghAAEwAAG0AAGcB8opB8nlB8mhAACSAAASAAGcAAC6AAAAAAAKAAAMCCWNB-3JB8wLAAAWB-QPB9lnB9KHB89BB82DAAB2B84rAAH0B86FAAAKB88lAAEaAADyB8_lAAEaB9DDB9CrAAHUAADyB9HTB9GjAADmAABUB9JjAADmAABUB9OFB9NDAACyAAAUB9QlAAEaB9aTB9ZrB9UjAADmB9YBB9XDAAB2AAAUAAFQAADyB9kXB9jrB9ejAADmB9iBB9hDAAB2AAAUAAFQAADyAABaB99HB98pB9rBB9qrAAC2AAF6B95FB92TB9zhB9wVAAAqB9yrAAG4AAF6B91rAAG4AAF6B94rAAG4AAF6B97jAADIAABiAADwB-BFB-ADAACyAAAUB-PrB-OhB-NlB-GjAABCB-KTB-JpAACSAADwB-MpAACSAADwAAGOAACOAAFsB-2rB-xHB-knB-VBAAH0B-XDAAHUB-ZjAADmB-fTB-ehB-dlAAEaAABUAAASB-jXB-ilAAEaAABUAAD6B-whB-nBAADGB-pDAAEwB-rjAABCB-vlB-upAACSAADwAABUAAASB-1FB-0DAACyAAAUAAF0AAAwCANBB_ynB_BFB-8jAABiB--LAAFMB_AlAAFOAABcB_lHB_EDAAB2B_GhAADGB_kPB_ZlB_QTB_LjAAEcB_NLAADKB_PrAAHgAACkB_YXB_TjAAEcB_VLAADKB_XrAAHgAACkAAB0B_jjB_eTB_drAACcAAFuB_iXB_hrAACcAAFuAAB0AAFyAAASB_xPB_oDAAB2B_wLB_vhB_slAADKB_ujAAHoAAFEAACOAAAUAAF0CAAHB_1hAADGB__PB_-jB_9pB_6DAAB2B_8rAACcAAF6AABwAAFwAAASCAGFCADLAAFMCAFDAAB2AAAUCAMrCALhCAKjAABCAAFoAACOAAFsCB3PCB2HCBDFCAunCAdDCAULAAACCAWlAAC4CAaTCAZjAAFiAABcCAcrAAHAAADyCAtLCAmTCAhVAAA0CAjlAADKCAljAAHoAABUCAolAADKCAsXCArVAAAEAADsAAD6AAAACBCpCA_LCAyhAACMCA6XCA1DAAACCA3TAABaCA5VAAAEAADsCA-TCA9rAAG4AAF6AAB0CBBrAAG4AAF6AADwCBjnCBiXCBbDCBMLCBJVAAAiCBLTAAHiAADsCBSlCBPTAAHcCBRVAAHeAADsCBajCBZrCBWTAAHsCBYVAAHqAADsAADyAABcCBhLCBelAADKCBgjAAHoAABUAAAAAAF8CB1pCBwLCBnhAACMCBvXCBqDAABuCBujCBtlAAEcAAC4AABiAAF8CB0lCBzjAAEcAABiAAGcAADwAAAMCCVFCCUHCCBnCB-DCB9rAAHAAAAwCCArAAHAAAAwCCTpCCShCCRrCCGlAACSCCIDAAEwCCQLCCNTCCMjAABCAABUCCPjAABCAABUAAAAAAAwAAASAADwAAAMAADqCE-hCDtHCDArCCbBAADGCC1JCCeLAAAWCC0XCCtlCCiDAAEwCCkjAABCCCsFCCnTAABaCCrVCCqPAAAqAAAyAADsAAACCCznCCwFAAHACCyjAABCAAGWAADKAABECC_FCC-XCC5DAAEwCC7jAABCCC9nAAHAAADmAABEAAAKCDsPCDTLCDEJAAAWCDSnCDRXCDIDAAEwCDKBAADGCDQFCDNTAABaCDPVAAB6AAAoAAAKAABEAAF6CDrlCDqnCDXDAAEwCDhTCDgFCDbBAADGCDdVAADYCDfXAABaAABEAAACCDpXCDkBAADGCDoVCDnJAAAqAAAAAAAoAAAaAAF6AADyAAAwCEZrCEYXCEDLCDyJAAAWCECPCD1jAABCCEBnCEABCD_FCD6pAACMCD8DAAB2CD-lAAFOAAFEAAAYAAAMAADmAAAyCEPlCEOFCEHjAABCCENDCEKnAAC4CEMpAACSAADwAAAUAAAYCEXnCESjAABCCEWBCEVDAAB2AAAUAAFQAADKAABECE9PCE8nCE7FCEyBCEvLCEgJAAAWCEilAAFOCEkpAACMCEuXCEnDAAB2CEpVAAB6CEtTCEsjAABiAAFEAAAoAABECExlAAFOAADyCE6JCE1LAAAWCE5lCE4jAAEcAACcAADyAAAMAAAYAAF6AAAwAAAkCLDdCJuLCHhDCFgJCFFNAAAeCFHFAABOCFfHCFUlCFLBAAAACFNnAABeCFTrCFQhAABGCFSjAABcAABiAAGsCFWhAABsCFePCFdpCFaXAABuCFcrAACuAAG-AACSAAASAAAYCF4BCFjNAAFYCFvnCFmlAAHaCFshCFpFAABgCFrHAADGAAAYCFujAABmAAHICF3rCF2jCFzhAABCCF1lAABUAAGEAADmAAGsCHgHCGfFCF8hAACOCGSlCGRPCGANAAACCGCnAAC4CGKXCGFpAABuCGHTAABaCGJVAAAiAAAQCGQTCGPpCGOrAACuAAGsAAGqAAAaAAASCGUNAAACCGenCGdPCGcpCGZXAABuCGbjAABmAAF4AACSAAASAAGECG7nCG0XCGpPCGkpAABuCGolCGnNAADKAAAKAAFkCGtlCGsNAADKAAAKCGzhCGyrCGxpAABwAAFkAAAwAAASCG6NCG3lAADKCG5jAABmAAF4AAAKCHTpCHSNCHDPCHAXAABuCHCrAACuAAGwCHRrCHMXCHLhCHITAAB0CHKjAABCAABiAAASCHQjCHPhAABCAAASAABiAAAwAAAKCHfNCHePCHdXCHYTAAHiCHclCHbVAAAiAAFcAAFkAAGyAAC6AAAKAAAMCJPHCICBCHlFAABgCH_NCHoJAAAeCHqhAADGCH6lCH5PCHunAADKCH0TCHzjCHyrAACcAAGiAAHGCH4jCH3rAACcAAGiAAHGAAASCH-jCH9rAACcAAG-AAHICIBhAADGAABYCIwJCIFNAAAeCIdFCIIhAACOCIYlCILnAABeCIXPCISXCIPTAABaCIRVAACEAAAQCIWTCIVjAABcAABWAAAaAAASCIcnCIbrAAHAAAG-AAGECInnCIglAABeCImPCIlhCIkjAABmAABUAABYAACaCIvlCIurCItXCIshAABGAABYAABSAAGiAAC4CI0FCIzhAACOAACGCJONCJBnCJAPCI5lAADKCI_XCI-hCI9jAABmAABUAACGAAD0AADgCJNPCJMlCJLXCJKhCJJrCJIjAABCAABiAAGiAACGAAD0AAC4AADgAAAKCJthCJsrCJrXCJeJCJVlAABGCJXNAAAeCJdFCJajAABCCJcBAABgAABUAAAYCJgjAABCCJqBCJjFAABgCJpNCJonCJnlAADKAAFEAAFoAAAYAAAMAABMAAEOAABQCLChCLBrCKaHCJzBAADGCJ1FAACOCKDNCJ4JAAAeCJ6jAABCCKCDCKBXCKApCJ_nAABwAABiAAGYAADOAAAACKZDCKYXCKVnCKIjAABCCKUlCKLTAAB0CKNpAABwCKTJCKSPCKRVAAAqAAFeAADiAAAKAAGWCKXjAABCAABiAADOAAACCLAXCKdjAABCCKxJCKgNAAAeCKwFCKvPCKkBAABgCKulCKtDCKonAAC4CKqTAAB0CKsVAAAqAAFeAAAUAAFQAADiAAAYCK_DCK4nCK3lCK2BAAHaAAAMAABcCK-FCK9pCK8BAABgAAAMAAGYAAFoAAAUAADOAAGaAAEACQHNCOmLCM3DCMAlCLZJCLKnAADKCLYrCLNhAABGCLPBAAAACLXpCLUHCLTPAACuAAASCLWFAAACAACOAABwAAF6CLbFAAACCL3HCLuBCLfnAADKCLtpCLiXAAD4CLqPCLljAABUCLpTCLohAADGAAFwAAD6CLshAADGAAASAADwCL2PCL1XCLynAADKCL0pAABuAADwAAF8AADqCL_BCL6nAADKCL-rCL9jAABUAAFoAAFsAAAMCMWJCMVrCMMHCMFBAAAACMHhAABsCMLpCMKPAACuAAASAACSCMOFAAACCMUhCMRjAABCCMTBAAAAAADSAACOAAG-CMYFAAACCMuHCMnBCMmpCMfjCMerAACcAAG-CMlXCMiPAABuCMkhAADGAAASAAF4AAFkCMtPCMsXCMrpAABuAAFkAAF8AADqCM2BCM1rCM0jCMzhAABCAACOAAE4AAFsAAAMCONHCNWnCNDBCNCFCM9JAAAKCM_rAAHACNBlAADKAAG-AAB8CNLJCNGlAADKCNKFCNJrAAHAAAG-AAB8CNVPCNUFCNPlAADKCNTXCNSrAAHAAAG-AAD0AAB8AADgCOMFCNjBCNirCNbhAADGCNhpCNeJAAAKCNgjAACcAAFwAABwAAF6COLlCOEPCN5TCNyJCNthCNqVAAAqCNsjAABcAADMCNxpCNwjAABcAADMAABwCN4hCN1VAAA0CN3XAABaAAD0AACGCODpCN-JCN9jAABcAADMCOCXCOBrAAG4AAF6AAD0AADwCOKJCOJrCOIhAABGAAASAAAwAADgAAGAAAB8COlFCOkhCOjrCOaJCOTlAABGCOZXCOWjAABCCOYBAAAKAABUAABMCOiXCOdjAABCCOhlCOgnAADKAAF2AAFEAABMAAEOAABQAAB8CPSHCPRrCPQhCOrBAADGCPJJCPIXCO9nCOwFAAHACOyjAABCCO8lCO7DCO2TAAG6CO6PCO5VAAAqAADsAADiAAB8AADSCPHPCPEFCPBTAABaCPDpAAG4AADwCPGjAABCAABiAADiAADOCPPFCPMjAABCCPOnAAHAAACqAACKAAEAAAGaCQGDCQFFCP6JCP5PCPwlCPZnAAC4CPvpCPcjAADICPeBAAAKCPurCPnTCPmhCPjVAAAqCPlXAAG6AADOAAEACPtXCPsVCPrhAAAqAAEAAADsAADOAACcAADwCP4rCP3hCP0jAABCCP2BAAAKAAFQAAEAAADyAADiCQErCQDhCP-jAABCCQClCQBnAAC4AACqAABcAAEAAAGaAADoAAAUCRtLCRshCRBHCRAXCQlrCQYJCQPDAABsCQRBAADGCQXFCQUlAABGCQWnAAHAAAGAAAB8CQaBAADGCQkDCQjFCQenAAHACQipCQhPAABuAAAyAADwAAAKAAD2CQ_PCQ-nCQxDCQqJAABsCQwlCQtTAAHcCQvVAAAiAAAoAAG-CQzBAADGCQ9lCQ8JCQ3VAAAqCQ7TCQ6FAABaAAB8AAAoAAD2AAG-AAF6AAAwAABECRrDCRYrCRXXCROJCRHlAABGCRNFCRKjAABCCRMBAAAAAAA4AAAYCRQjAABCCRWFCRVlCRUnAAC4AADmAAEIAAAYAABECRqPCRpnCRiBCRhFCReJAAAACRglAAC4AAG-AAAYCRoJCRnFCRmjAACwAACcAAAYAAAMAAF6AAAwAAC8AAAkAAAsCgYJCZFBCU8NCTDLCSajCR1DAAAACR3FAAAKCSFHCR6rAACcCSEPCSBbCR-dAAAsCSAnAADmAAF6CSDlAABcAAG-AAAwCSRbCSIdAAAsCSQPCSLnAADmCSPrCSOhAAB4AACOAAFsAAF0CSZdCSYPCSVlAABcCSXnAADmAAC4AADAAAB8CTCrCSnHCSeFAAAKCSgDAAAACSinAAH0CSmbCSldAAAsAABmAAFiCSpDAAAACS1bCSsdAAAsCSuFAAAKCS0hCSzpCSyPAACMAAF0AAA-AACOCS3FAAAKCTBdCTAhCS_XCS-nCS9pAABwAAA-AAFiAABMAABQAAB8AABACUZPCTwjCTXHCTIpAADICTKnAADmCTWdCTTbCTOFAAAKCTQDAAD2CTSlAAEIAAC4CTVrAACcAAGaAADwCTZFAAAKCTlbCTedCTdDAAD2AAAUCTgnAADmCTkrCTjpAADIAADwAAFsCTvDCTolAABUCTurCTtdCTspAADIAAFkAADoAADyAAAUCUKbCUJpCT2HCT1rAAC2AABACT4FAAAKCT8dCT7DAAD2AAAUCUIrCUDTCUCDCUBhAAHuAACOAAAUCUHhCUGDAAHuAAAUAACOAABAAAA-CUYrCUPHCUOpAAC2AAA-CUXDCUWlCUTFAAAKCUVnAAHOAAHMAAEcAAAUAABACU7bCU6rCUzHCUejAACcCUgnAAH0CUydCUxhCUkFAAAKCUmDAAD2CUwlCUrTCUqpAACSAAA-CUvXCUupAACSAAA-AABIAAC4AAASAABmCU5DCU2dAAD2CU4FAAAKAAF0AAAUAAAwAADiCXmdCWVbCVaLCVBFAACKCVZHCVQjCVNPCVGpAADICVIDAAAACVKnAACqCVMrAACcAAGsCVPrAACcAAAwCVShAACUCVYrCVXPCVWpAAC2AAA-AAASAABAAAAYCWEPCVvFCVijCVfnAABiCVhlAADSAADKCVmhCVlpAADCAAA-CVurCVtpCVqHAAC2CVsDAAB8AAAUAAA-AABACWDHCV4pCV3DCV0lAADQCV2rAAC2AADyAAACCWCjCWBDCV8nAADMCWAXCV_rAACcAAGsAAGqAAACAAA-AAAYCWUrCWPHCWIjAACcCWOhCWLFAACOCWNDAAEwAAACAAASCWTFCWSDAAB8AAAUAAAYAAAwCXNLCWYDAAAACW-HCWrrCWkFCWdhAACOCWflAAD8CWjpCWiPAAC2AAASAACSCWqXCWnjAACcCWplAAD8AAEcAABSCW9PCW0FCWzjCWwpAADICWylAABcAAFkAABACW8XCW7jCW4pAACYCW6lAABcAAFkAABAAABSAAAwCXMFCXLhCXKrCXJXCXEjAACQCXIpCXHPAADCAADAAAA-AABMAAEOAABQAAAYCXlrCXkhCXjXCXaHCXTFAACOCXXpCXWPAACYAADiCXZjAACcAAA-CXiFCXdjAACQCXhPCXgpAADCAAA-AADiAAAYAADOAAEAAAGaCYULCX_rCX-hCXzHCXsjAACcCXyXCXxPCXwpAACYAAA-AAAyAABECX7bCX6PCX3pAACMCX5jAAB4AAA-AAAyCX9DAAAAAAC8AAAkCYTPCYSjCYRnCYEDAAAACYGFAABiCYQHCYPXCYOhCYLpAACYCYNbAACUAAB8AAAkAABEAAAYAAF6AABAAAAwCZEbCZDPCYyrCYfpCYaHAAC2CYehCYdDAAHuAAAUAAAkCYxnCYwXCYpHCYohCYlFAAHACYnDAAEwAAACAAAkCYvhCYuFCYtjAABiAAA-AAAYAAAkAABEAADwCZCnCZBjCZAlCY3FAABiCY_HCY-XCY7pAACYCY9DAABUAAACAABEAAAYAADyAABAAAF6AAAyAAAsCeZHCb4NCanjCZeLCZVDCZMFAAACCZSPCZPpAADICZRnAADmAAEuCZUrAAByAAAwCZXnAADmCZbdCZabAAAsAAB2CZdlAABcAAHaCaUbCZ_PCZsFCZndCZkDAAB8CZmhAACOAAE8CZpnAADmCZrpAADIAADwCZ-dCZvlAAEICZ7DCZ2TCZzpAADICZ1nAADmAAEuCZ4pAADICZ6nAADmAAEuCZ9nAADmAAC4AABgCaTDCaKdCaDFAAB8CaFlAAEICaJrCaInAADmAAEsAAAwCaMnAADmCaSrCaRFCaQhAAEwAAASAABgAAAwAAEmCamPCafFCaalCaZDAAHYAAB2CaerCadpAADIAAFkAADyCalDCainAADmCakpAADIAAEuAAB2AADiCbPbCbIdCa7DCasFAAB8Ca2PCa1pCawLAAAsCayhAAEwCa0rAAFKAABAAAA-Ca6rCa5hAAEwAAASAAAwCa9LAAAsCbHPCbGlCbDFCbChAACOAAE8CbFnAAGAAABiAABUAAEmCbOnCbNrCbMFAAHAAABgAABAAABmCb3lCbiFCbVLCbUDAAACAAB2CbhPCbgrCbZnAAHACbfdCbeXCbdhAACOAAEAAADOAABmAABAAADiCb2nCblLAADKCb1PCbsTCbrDCbqXAAHcAADOAAB2Cb0XCbzDCbyrCbxVAAHeAAEqAABAAAB2AADOAADiAABiAAEcCdwFCc9dCcabCb9DAAB8Cb_hAACOCcZLCcSrCcDnAAHACcNXCcMPCcHpAACsCcJTAABaCcLVAACCAAAQAAASCcRpCcQPAACsAAASAAGqCcYjCcXPCcWnAACqAAGsAAASAABAAAE8Cc6LCczrCcyDCcfhAACOCctlCcijAABcCcmXCclpAAD4AAA-CconAAC4CcspCcrPAACuAAASAAA-CcxpCcwPAACuAAASAACSAAB2Cc5lCc4PCc3jAABcAABAAAAwAAG-Cc8hAACOAAEACdpLCdcnCdbhCdCrAAHACdaPCdZjCdQTCdHDAACwCdPbCdKpAACMCdMVAAB6CdOXAABaAABEAAB2CdYXCdTDAACwCdXbCdWVAAB6AAAoAAB2AAAaAABAAAAwAAAkCdorCdnhCdmXCdljCdiDAAByCdklAABcAAHaAABmAABEAAAkAAF6CdvbCduhCdtDAAEwAAFYAAAkAAAsCeQLCePdCeOhCd9bCd8PCd3pAACMCd7nCd6jAACqAAA-AAEuAAEyCeNXCeMDCeDpCeCPAABuAAEyCeLjCeGrAAByCeKPCeJlAABcAAFkAAAwAAA-AAB2AACWAAB-AABgCeYbCeXdCeWDCeVhAAEwAAB-AAACAABgAAFMCfvNCfWbCe_jCesdCefLAAAsCerPCeqhCejlAAEICelnAADmCepFCeoDAAB8AAAUAAGOAACAAACgCe-FCe9PCe8hCe1LCeynAADmCe0pAACMAADwCe3nAADmCe7lCe6pAACSAADwAAHmAACAAACgAABgCfVrCfUhCfJdCfELAAAsCfIlCfHpAACSAAA-AAFQCfTFCfSpCfNlAACSCfRLCfQPAACMAACgAAFQAAA-AABgAACAAABACfuDCftLCfaFAAACCfsrCfrdCfqhCfpXCfknCfhjAADmCfjpAABwAAA-CfojCfnlAABcAAFOAABiAACmAACAAABgAAFaAAFgAAB2CgXFCgWdCgFbCgEhCf1DAAB8CgDLCgCrCf9lCf6jAABcCf8pAACSAAA-CgBXCgAjAAB4AABUAACmAAFaAAAUAACACgVLCgUDCgTrCgShCgLjAACkCgRXCgQpCgPPAACeAACgAAA-AACmAACAAAFaAAB2AAFgAAAgAAAYCjABCi_hCh8bChJdChIrCgxjCggFAACQCgiHAACcCgwXCgnLCgmNAAAsAAAYCgrlCgqDAABUAAAUCgvnCguDAADMAAAUAAGOAAC0ChHpCg-HCg9PCg2LAACMCg4FAACOCg6DAAEwCg8nAABwAACwAABKChAlAACSChGLChDNAAAsChFPAACMAABKAABcAAA-AAFmCh7rCh6NChZHChOjAACcChYpChXPChSLAACMChUFAAG4ChWDAAEwAABOAABKAAA-ChlLChkPChdpAACMChjnChiFChhjAABiAAA-AAFqAADwAABKChxlChwFChvXChqpAACSChujChtnAABiAADwAAA-AAC0AAFqCh5nCh4XCh3jCh2FAABiAAFqAABcAAC0AABeAAAeAAFmCi-LCipdCiorCiPjCiCFAACQCiOXCiFHAACcCiNDCiMNCiJnAAHSCiLlAABUAAGmAAAYAAAcAAC0CinXCicHCiTFAACOCibpCiYDCiXPAABuAABKCianAABwAAFiAAA-CimDCilpCignAABwCikFCijNAAACAADmAAFoAAA-AAAcAAC0AAFmCi9NCi8rCi3HCiujAACcCi2XCi1nCiyFAAHACi0lAADKAAEcAABmAAC0Ci7DCi6FAAACAAFqAAAcAAFmAAAeAAAWAACICkWHCjxFCjwhCjjbCjGdAACOCjiNCjhPCjWLCjLDAAACCjNpAACMCjVnCjUXCjRVAAAECjTlAADKAAE6AAC0AADwCjclCjbXCjaDAAEwAAAAAAC0CjgrCjfDAAEwAAAAAAA6AABKAAAeCjvLCjuDCjtXCjsPCjpNAAACCjrdAACOAAAeAABKAAC0AAB2AAAWAACICkVNCkELCkDdCj2bAAAsCkCDCkBXCkAPCj7pAABuCj_lCj-nAADKAAEuAAFkAABKAAC0AAB2AABgCkUbCkTdCkShCkPlCkKpAACSCkOPCkNnAAGAAAEuAABKCkRDAAEwAAAAAACIAABgAAAWAAAKAAAM"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0945
