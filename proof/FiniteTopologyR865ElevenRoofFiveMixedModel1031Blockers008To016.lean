module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1472, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 258, 260, 264, 272, 513, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 528, 544, 1040, 1056], [130], [68], [132], [65], [260], [136], [513], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨24684, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532570, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨924, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨533904, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279952, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787856, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨938, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨788128, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨786540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536585, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26262, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨100617, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110672, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨28681, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111456, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨12489, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨2710, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨98457, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨23045, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨344208, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨920064, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨395968, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278720, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2364, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨121088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405509, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨393420, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨307200, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨20489, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨22837, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13621, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨538933, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657088, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨15369, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13875, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨13571, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨393302, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨198924, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨395612, ⟨[(2,6), (4,6), (1,7), (3,7), (1,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨655418, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657712, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26272, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278618, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280912, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13829, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨163891, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨393312, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨166201, ⟨[(0,6), (4,6), (1,7), (2,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184332, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨475228, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196764, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329264, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨536723, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27232, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31283, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539187, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346672, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1482, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198092, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1382, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨197984, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨12371, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨327760, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨534864, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨396300, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨1360, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨198224, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨29603, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344992, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537507, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3162, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199772, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨13155, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨328544, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨101013, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨577536, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539141, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185706, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165219, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨656746, ⟨[(1,6), (4,6), (2,7), (3,7), (1,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279818, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨113808, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨112134, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨15045, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨113350, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨409760, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346630, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184480, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164009, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨27222, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394666, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨394544, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196778, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨535126, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394502, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨185798, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21955, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2618, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2470, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨26170, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219397, ⟨[(0,6), (2,6), (1,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199072, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨395718, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨25866, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330176, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨295013, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨327782, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨330438, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨342437, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨100773, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98357, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨340021, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨298149, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨15525, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨410378, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨118928, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20645, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330896, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨25450, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217237, ⟨[(0,6), (2,6), (1,7), (4,7), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199312, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨344124, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨186048, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164611, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨534028, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨187488, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22787, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨186630, ⟨[(1,6), (2,6), (1,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411910, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨186880, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657670, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559363, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658528, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20627, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557203, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589968, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656272, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23091, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨598880, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨409750, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598096, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨591296, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394064, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591558, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589990, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592390, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592998, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨121936, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23653, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166307, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨589884, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨611077, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨99077, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨557973, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21397, ⟨[(0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557221, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590752, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590604, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212131, ⟨[(0,6), (1,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25436, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592432, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591452, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592976, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279388, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533340, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨113674, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨328652, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329372, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327882, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨330762, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨788118, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789078, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨537493, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177414, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨166547, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨26000, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25916, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219651, ⟨[(0,6), (1,6), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨178880, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [136]⟩⟩,
  .edge ⟨211651, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨408211, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨26022, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166409, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨211545, ⟨[(0,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨223824, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨113088, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨395866, ⟨[(1,6), (4,6), (1,7), (3,7), (2,8), (4,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297577, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨14953, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨330346, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨100921, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨342585, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨342281, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨297993, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨330812, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,10), (3,10)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330918, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨329386, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨23635, ⟨[(0,6), (1,6), (1,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99241, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨340905, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨610357, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨281184, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789088, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212117, ⟨[(0,6), (2,6), (1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨199786, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨222730, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198346, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨26124, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26982, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨177664, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨210585, ⟨[(0,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨222864, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A1QXAVlTAJ2jAAFnAAByAFPPABSHAAJFAABwAALLAAAeAApJAAOhAAE6AAQDAAA-AAYNAATlAABOAAVVAADAAAXRAAAcAACQAAolAAbdAAGiAAhBAAeVAABIAAgRAAAcAACyAAnZAAkVAABIAAmRAAAcAACyAAFkAAEcAA5NAAslAABOAA4DAAvhAAHCAAxVAADAAA1BAA0RAAAiAACQAA3RAAAiAACQAAAAAA9hAA8DAAHCAAAAABRlABGBABBVAABIABFDABERAAAiAADEAAAAABQDABJdAAGiABPZABMVAABIABORAAAiAADEAAHqAAAAAAC6ACqdABVlAAGiACFhABYJAAE6ABaLAAAeAByDABnBABeZAAG6ABgFAADwABmNABjbAAAEABlfAAAuAABcAAAkABxfABqZAAFMABsFAADwABwNABvbAAAEAAAmAAAkAADaACENAB1bAAAEAB9ZAB4fAAFMAB8BAB7FAAA8AAAAAADaACDBACCFACBfAABgAABcAAAAAAAmAAGuACpDACILAAAeACWJACLFAAA4ACVNACOVAADAACSBACRRAAAcAACQACURAAAcAACQAAAkACoNACfZACafAAFMACeBACdFAAA8AAF-AADaAChbAAAEACnBACmFAClfAABgAABcAAF-AAAmAAC6AACUADwhACtJAAE6ADPNACwRAAC2ACyVAADAADMDAC_BAC2FAADwAC4LAAAeAC-bAC7ZAAG-AC9fAAAuAADYAAG4ADLZADClAABOADKfADFFAADwADHLAAAeADJbAAG8AAG4AADaAABeADOlAABOAADkADnDADSRAAC2ADcBADVFAADwADXLAAAeADbVADalAABIAAAkAADEADmZADlVADgFAADwADiLAAAeADklAABIAAAkAADEAABeADvlADqRAAC2ADubADtVAABIAADEAAAGAACEAFODAEbJAD0RAAAcAEIBAD3FAAA4AD5LAAAeAD_NAD8lAABOAD-VAADAAACQAEHlAEGbAEDZAAHAAEFfAAG0AADYAAACAAAkAEaZAEPNAEMVAADAAEOlAABOAACQAERFAAA4AETLAAAeAEZlAEYbAEXfAABcAADaAAACAAAkAABeAE1NAEeLAAAeAE0FAErBAEilAABOAEkfAABgAEqZAEnVAADAAEpRAABMAACQAADYAEzZAEulAABOAEwVAADAAEyRAABMAACQAABeAAF-AE3LAAAeAFNFAFEBAE7RAABMAFDVAFCbAE_ZAACIAFBfAABgAADYAAFqAADEAFMZAFLlAFIVAABIAFKRAABMAADEAAC6AABeAAF-AACUAH1HAGklAFTdAAGiAF_hAFWVAABIAFYRAAC2AFuJAFbNAAC6AFdDAAHCAFtbAFmBAFhfAAHGAFjFAABwAFlLAABCAACyAFsZAFpFAABwAFrLAABCAACyAAEIAAAEAF-bAFxDAAHCAF5BAF0FAABwAF4LAF3NAACMAADEAAAAAF9ZAF8fAABcAAFYAAFWAAAOAGjJAGINAGDDAAHOAGFLAACMAGHFAABwAAFyAGKFAABwAGQLAGNRAAAKAGPVAABIAAFsAGibAGZfAGUVAABIAGYDAGXRAAAiAAFsAAFyAGhBAGcVAABIAGgDAGfRAAAiAAFsAAFyAAGIAAAEAAFeAHghAGnRAAC2AHfNAGyVAGrDAAHCAGtFAABwAGvJAADGAGxLAABKAAAAAHeJAG1DAAHCAHHBAG4fAAHGAHCZAG7bAAHIAG9FAABwAG_LAABCAHBdAABeAAHEAHGbAHFdAAHKAADYAABcAHTbAHKdAAHKAHMFAABwAHOLAABCAHSZAHRfAAAwAAGIAAEyAHdZAHWFAABwAHYLAABCAHcdAHbfAAFMAAGIAAHEAAB2AAAUAAASAH0JAHzNAHqLAHlDAAEKAHnVAABKAHpRAAAKAACQAHsFAABwAHyDAHvVAADOAHxRAAAiAACQAAFyAAASAAFeAJBNAImJAIJLAH6lAACMAH8hAABCAIIDAIDBAIARAAAKAICVAABKAACQAIFVAABKAIHRAAAKAACQAACUAIVhAIMlAAC6AIUFAIPDAADwAIRVAADGAITRAAC2AADoAABAAIlDAIkFAIZlAAB4AIfBAIcRAABMAIeVAAAgAACQAIhVAAAgAIjRAABMAACQAABAAACUAJAhAIpRAAC2AIxVAIsLAABKAIwFAIvDAADwAAA-AABAAI1dAI0lAAGiAAAUAI_DAI-bAI9lAI6FAADwAI8LAACMAABAAAAQAAAOAAA-AAFeAJ1lAJchAJFdAAGiAJbbAJIVAABIAJKRAAC2AJaDAJNFAADwAJTfAJQBAAAuAJSZAABcAABeAJZBAJYJAJXLAABCAABAAADEAADaAACuAAAEAJ0JAJfdAAGiAJzbAJyDAJrFAJkRAABMAJoBAJnVAABIAAFsAJqVAABIAAFsAJxLAJuVAABIAJwRAAAKAAFsAABAAACUAAAEAAFeAAASAQMLAMRFAJ6PAAAeAK6NAKVJAJ-HAABwAKADAAAAAKMnAKDhAAGSAKFbAACmAKHlAAHwAKJRAAAKAKLVAABKAACQAKUhAKPlAAC6AKRRAAAKAKTVAABKAADoAACUAKXHAABwAKnnAKmDAKbhAAF0AKdbAACmAKflAAHwAKldAKiRAABMAKkVAABKAACQAABEAAA-AK5DAKwdAKrRAABMAKtVAABKAKvlAAHsAAAUAK4hAKzRAABMAK1VAABKAK3lAAEcAAAQAAFeAAA-ALgJAK9HAABwALLnALAhAAGSALCDAAAAALIVALFbAAFcALHlAAAaAAGkALKRAAAKAACuALNDAAAAALfhALelALRdAACsALdbALYBALVRAAAKALXVAACgAACuALaRAAAKALcVAACgAACuAAAEAAASAACUAMAnALjHAABwAL_DALmhAAF0AL2dALzVALqbAABQALwZALtBAAA8ALvfAADYAAA6ALylAAAaAAC6AL1RAABMAADEAL-lAL9bAL6VAAAaAL8RAABMAADEAAAEAABEAAA-AMQhAMDHAABwAMPDAMOlAMHdAAD0AMNbAMKVAACSAMMRAABMAADEAAAEAAASAAA-AAFeAOdNAM4lAMVnAAHwAMXdAAHsAM3HAMwhAMbRAADUAMdVAABKAMfJAAC6AMhPAAAeAMvbAMqfAMlBAAHQAMnDAAHUAMpZAABcAAFWAMuBAMtZAAHSAADYAABgAAAOAM2DAMzJAAEKAM1PAAAeAAFeAADwAABqANSbAM7nAACmANRHAM-PAAAeANGJANBDAAEKANDVAABKANFRAAAKAAEEANIdAACkANQhANPDANMRAAAiANOVAABKAAAQAAFoAABEAABqANUVAABKAN4RANvHANYDAAAiANuhANbJAAAKANlBANefAAAsANgPAAAeANkZANjdAABeAAFoAABcANnPAAAeANtZANsfANrdAABWAAFoAABgAABYAADwAN3nANyhAACWAN0JAAAKAN2PAAAeAACeAABqAOcDAOLHAN8JAAEKAN-PAAAeAOKnAOJdAOEBAODhAACUAACQAOIZAOHfAADYAABgAABYAAAQAAAOAObdAOanAOZhAOUBAORZAAFkAOTfAAAuAABcAOYZAOXfAADYAABgAABYAACQAABqAACcAAEEAOfPAAAeAPLJAPAHAOjDAAEKAO_hAO8lAOnRAAAKAOpVAACgAOzBAOsdAACsAOybAOvZAAHYAOxfAAHWAAEGAAAEAO1dAACsAO7ZAO6bAO5fAABcAABgAAAEAAEIAO-nAAGSAAASAADwAPKnAPJlAPEhAAGSAPGVAAAaAPIRAAAKAACwAABaAABqAQDlAPYnAPPVAAAaAPXRAPShAACWAPWHAPVDAAAiAADwAACeAADEAQChAQBHAPsRAPddAAEkAPrbAPkBAPhfAAAsAPjZAAHaAADYAPmDAAAiAPqfAPpZAABcAAFWAABgAAAEAQAbAP_VAP2BAPxZAABuAPzfAAHcAP1dAABQAADYAP-fAP5DAAGmAP7ZAABcAP9dAABQAAFWAABgAADEAAAIAABqAAFeAQLHAQKhAQJnAQIDAACUAAB4AAASAAC6AABaAS0FARrPARAJAQpNAQSDAAA4AQURAAAcAQWVAADAAQihAQZnAAFeAQbHAABwAQfdAQelAABEAADoAQhlAAC6AADkAQkHAABwAQonAQnlAAASAACQAACUAQrRAAAcAQ3VAQ2lAQvhAAE0AQxnAAAaAQzHAABwAQ1DAAA4AACUAACMAQ5DAAA4AQ_hAQ8HAABwAQ-nAAFeAADiAAC0ARWNARDVAADAARVhARMRARHDAABMARJnAACWARLHAABwAAB-ARUlARPDAAEeARRnAAASARTHAABwAAB-AAD-AABCARqhARfDARaRAABMAReVARdlAACSAACMAADEARhHAABwARpnARkRAACWARoVARnlAAAaAACMAADEAAB-AABCASznARuHAABwASSDARxhAAF0ASRJAR-NAR1bAAECAR3lAAGsAR9dAR6RAABMAR8VAAAgAACQAADyASIdASFVASCbAABQASElAAAaAACMASHRAABMAAC0ASQlASPbASMVAAAaASORAABMAAC0AAAEAABSAABCASyhASndASWRAACWASgVASZbAABQASfJAScNAAGWASelAAAaAACMAAA-ASmNASlJASklAAC6AAD8AAA-AACuASxlASqVAAAaASsRAACWASwNASvJAAC6AAA-AACuAADyAAEAAAFSAUcPATzJATcNATPnAS6hAAFeAS8VAADAATODAS_HAAA-ATLdATCbAAAEATElAAASATIBATHRAAAcAACQATKRAAAcAACQATNlAAASAACcAADwATbHATSDAAA-ATahATVlAAC6ATXVAADAATZRAAAcAAEEAADwAABqATylATfRAAAcATpVATihAAE0ATknAAAaAToHATnDAAA-AADwAABqATxDATwhATtHAAA-ATvnAAFeAABqAAC0AACyAACMAUJNAUIhAT9nAT4lAAASAT6VAADAAT8RAACWAAD-AUHHAUGDAUBRAAAiAUDlAAGkAUFVAADAAAD-AAAAAABqAABCAUblAUahAUZDAUSHAUPRAAAiAURVAAGmAADEAUYnAUVRAACWAUXVAAAaAADEAABqAAAAAABCAACMAVkHAVjnAVKDAUhhAACUAUvlAUkVAAAaAUuJAUnNAAGuAUrBAUqRAAAiAAC0AUtRAAAiAAC0AABCAVJdAU-BAUzZAABeAU1RAAAiAU9VAU4bAABQAU8JAU7NAADOAACMAABCAACQAVIJAVHNAVCbAAAGAVERAAAiAVGVAADOAACQAACMAABCAADyAVWlAVVhAVOVAAAaAVQRAACWAVUNAVTJAAC6AAAAAACyAADwAViJAVhNAVghAVbbAAFqAVdRAACWAVfVAAGWAAEEAADwAACMAAAAAAFSAABAAkbRAcSVAYJPAVqJAAAcAVsNAADAAWqhAWZDAVwHAAAiAVynAACWAV6FAV1LAAEMAV3jAADwAV5lAACQAACMAWIdAV9lAACQAWDBAWCLAWBjAAESAABqAAAkAWHLAWGjAAESAABqAAAkAWQBAWPjAWMLAAESAWOlAACQAAAkAABqAWYZAWXjAWULAAESAWWlAACQAAAkAABqAABeAWblAACQAWdnAACWAWpHAWkFAWhLAABAAWjjAAB6AACMAWoLAWnjAAESAAB4AAAAAAGuAXWDAXVlAWuHAAAiAWwnAAAaAXCFAXBbAW0dAABQAW6ZAW3BAAB2AW5fAABcAADaAXABAW9LAAEMAW_jAAEEAABCAABeAAFqAXUbAXTLAXGdAABQAXMZAXJBAAB2AXLfAABcAADaAXSfAXRBAXQjAAF8AABqAABeAADYAAF-AAFqAAC6AXanAXZlAAAaAAC6AYIHAXvFAXkBAXjlAXgjAADCAXiLAABAAABCAAC6AXubAXtlAXodAABQAXsfAXrZAABcAAFkAAAuAAC6AAFqAYHLAYGbAX7BAX0ZAABuAX6jAX3dAABQAX5fAAD4AADYAADwAYFjAX-dAABQAYEZAYDfAYClAABcAAC6AAAuAAFkAADwAAFqAAAAAACUAahnAZMHAYNDAAAiAYPhAACWAYRlAAAaAYxJAYUbAAFcAYWNAADEAYwdAYjFAYefAYbjAABqAYdLAABUAACMAYgLAABUAYijAABqAACMAYrBAYqLAYnfAADaAYpZAABeAABcAAEcAYvLAYujAACAAADwAAEcAAAEAZLdAY0bAABQAZEFAY9fAY4jAABqAY8NAY7LAAC-AABCAAC6AZDNAZALAAC-AZCjAABqAABCAAC6AZKLAZJNAZIjAAFUAADwAAC6AAAAAABEAZOhAACWAZsJAZRNAADEAZTlAAAaAZrdAZqDAZXbAABQAZdFAZajAAFOAZcLAAAAAACMAZlBAZkLAZhfAAFQAZjZAAFGAABcAABAAZpLAZojAACAAABaAABAAAGkAABSAagDAaddAaEFAZxjAAFOAZzbAABQAZ9fAZ2BAAFQAZ8LAZ5NAACyAZ7ZAADYAAA2AABCAaDBAaAZAAFGAaClAAAaAABcAAA6AaQBAaHbAABQAaPjAaKfAAFQAaMlAAAaAaOZAAFGAABcAACeAacfAaTbAABQAabLAaajAaXNAAFUAaZZAADYAAA2AACeAABAAAA6AaflAAAaAABEAAA-AbrHAa0lAalhAACQAanDAAAiAazJAauFAarjAADCAatLAABUAAFSAayLAaxjAAD-AADwAAFyAAFeAbqNAa3JAADEAbphAa6DAAAiAbWLAbJBAa-FAAC-AbGdAbBZAABeAbDbAABQAbFfAAAsAABcAbIjAAC0AAFoAbLFAAC-AbVfAbSdAbPZAABWAbRbAABQAACiAbUjAAC0AAFoAAFYAbkBAbfdAbaZAABeAbeFAbdjAAB6AAFSAAAAAbjjAbiFAAB6AAAAAADyAbojAbnFAAB6AAAAAAFSAAFeAAASAb9NAbuJAADEAb8hAb7DAb2FAbzjAADwAb1LAACyAAFSAb6jAb5LAAC0AABAAABqAAA-AAFeAcRlAcAhAACQAcQJAcPbAcODAcJFAcGjAAEEAcILAAAAAAFSAcNLAcMjAAD-AABqAABAAACUAAAIAAFeAAASAfihAcVnAACWAd7PAcuHAchjAcaFAAB6AccLAAESAceJAAAcAcgDAAAiAAAAActlAckNAAEYAcmJAAAcAcoDAAAiAcsFAcrLAABAAABKAAAgAABIAdUlAcxdAAEkAdLFAdILAc1jAAESAc9BAc4fAAEiAc8bAc7ZAAEgAADYAAFaAdHZAdANAAEYAdCDAAEMAdGbAdFfAABcAADaAAFaAABeAdKNAAEYAABKAdTbAdONAAEYAdSjAdRLAAESAABKAABqAAFCAd6FAd5jAdYLAAESAdoBAdbDAADwAddJAAAcAdnNAdmdAdhZAAEQAdjbAAAEAdlfAABgAABcAAHuAABKAdyZAdxfAdsdAABWAduJAAAcAdwDAADwAAHuAADaAd4bAd3dAd2NAAAEAABKAABeAAAmAABIAAGqAe5jAeMFAd_HAAB6AeBDAADwAeLJAeINAeFlAAC6AeHLAABCAAAYAeKLAABCAABKAAA-AeuHAenNAeglAeRdAAEkAeTLAACMAeZBAeWDAAAiAeYJAAC6AAAAAefZAecJAAC6AeeDAAAiAAAAAAEyAeiDAAAiAemJAelLAABCAAAYAAGoAetLAeqDAAAiAesJAABCAAAgAABKAe4NAe3lAeydAAEkAe2bAe1LAACMAABAAAFCAAGqAABsAfhlAfgNAfXHAe-dAAEkAfWLAfLfAfCBAAAsAfEJAAC6AfGDAAAiAfKbAfJZAABcAAFWAAFaAfNJAAC6AfPDAAAiAfVBAfUbAfTZAAHaAADYAAFaAAFYAAFSAffFAfeLAfbJAAC6AfdDAAEcAAA-AAFSAABqAABoAABIAh2JAgrDAfmPAAAcAgcNAfpHAAAiAf9FAfyjAftLAAAAAfvlAAB4AfxnAAFOAAAYAf0LAAAAAf8nAf5dAf4lAACGAABIAf7bAAC8AACCAAFSAgVnAgSdAgJBAgCZAAFGAgILAgFjAACAAgHlAACGAABIAABAAgNjAgMLAACAAABAAgRfAgQlAACGAABIAABgAgUbAAC8AAH6AgbjAgaLAgZlAACMAAGqAABAAABqAgqLAglnAggjAACAAgiFAAAAAgkHAAAiAABsAgnHAAAiAgpFAAAAAABsAABKAgtPAAAcAhfnAhEjAgxLAACAAhDNAg8FAg1HAABqAg3bAAC8Ag7dAg6lAACGAAHiAACCAg-bAAC8AhCdAhBlAACGAACSAACCAABKAhSHAhRFAhILAABUAhQNAhNdAhMlAACGAABIAhPbAAC8AACCAABKAADwAheNAhdFAhcLAhXbAAC8AhbdAhalAACGAABIAAH2AAEAAADwAAH4Ah1HAhwNAhpFAhkLAABUAhojAhnlAAB8AAAYAAFSAhvjAhuLAhtlAACMAACSAAFyAADwAh0LAhzFAABUAAFwAABKAACUAjYDAiljAiEFAiBPAh8LAAEMAiAlAh_NAAEUAABKAACgAiDnAAFOAAFeAiGHAAAiAiWnAiPPAiKLAAFSAiONAiNlAAASAACgAABKAiVlAiULAiTNAACMAABsAABAAAGgAikLAijPAiiNAiddAiclAABSAAGqAihbAiglAACMAAGqAAFCAAGUAAFeAAF-AjXNAiyPAixlAiqnAAASAisHAAAiAiwFAivLAAEMAABCAABqAABIAjWLAi1HAAAiAjVFAjGbAi5dAAH8AjFlAjAfAi9BAAEaAi_ZAABcAABeAjEBAjDZAAAqAAEwAAA6AABEAjUnAjTdAjOfAjLBAAFQAjNZAADYAAIAAjSZAjRBAAFGAAA6AAH-AAICAAFaAACeAABCAADGAkIFAj7PAjyNAjpLAjijAjfHAABAAjhnAAFSAACUAjmnAjllAAASAABIAjoHAABAAACUAjxjAjwlAjtHAABaAjvnAAASAACUAACgAABCAj6jAj5LAj2HAABAAj4nAAFSAACUAABKAADGAkHHAkGnAj_jAABqAkFLAkENAkDlAAAkAABIAADGAABCAAFeAAA-AkaNAkRPAkQjAkPLAkOlAACMAACSAAAAAADwAkZLAkYHAkXlAkWjAACMAADwAACSAAA-AAAAAAAgAvfVAnmnAlrNAkgPAADAAk8HAkrJAkkhAAGWAkmDAADOAkqFAkpjAABqAAC2AABMAk7LAkuFAAC-AkwjAAFUAk2BAk1hAk0DAACUAABMAAC2Ak6hAk5DAACUAABMAAC2AAAKAlMLAlDJAlAhAAGWAlCjAAFUAAC2AlLFAlGjAAFUAlKDAlJhAAF2AAC2AAA-AAAMAlqJAlPhAAGWAlpDAlmdAlTbAABQAlfBAlWZAAHkAlYlAAAaAleFAldfAlcjAABgAAC2AABcAABAAllfAlilAAAaAlkZAADYAAHoAAHmAlolAAAaAADKAAAWAAAKAltlAAAaAm_hAmeJAlxPAAFeAmddAl-HAl1bAABQAl3DAACUAl9FAl6LAAF-Al8jAABqAACMAABMAmULAmBbAABQAmRFAmIBAmFfAAEmAmHZAAHqAABcAmQZAmLDAAAAAmNfAADYAmPjAABCAAFAAAA2AmTjAABCAABaAmcFAmXbAABQAmbDAmajAADwAACMAAAWAABAAABSAmwDAmhHAACUAmrdAmqjAmlFAADwAmpLAmoPAAFSAAAMAAAKAAFuAmvFAmujAADwAAFuAAGYAm-FAm9jAm0HAABqAm8dAm3bAABQAm7LAm6PAAFSAAA-AAAKAACEAAFuAABMAnlLAnkjAnDPAAFSAnZHAnYdAnHbAABQAnRfAnKFAABqAnMBAADaAnQDAnPJAAB-AAC6AABMAnXJAnUDAAB-AnWFAABqAABMAAC6AABSAnjJAncbAAFcAnidAnhDAngFAAAAAAGeAAGkAAAEAAC6AAC2AADUAsePAo5HAnqNAADAAoChAn3JAnulAAE0AnwDAAA-An2FAnzjAACeAn1LAABAAACMAABMAoBLAn6FAABAAoADAn9jAAEAAn_lAAGmAAFuAABMAAAKAouLAoFFAABAAotjAocBAoJfAAD4AoTZAoMdAABeAoSDAoPJAAA-AoRbAABuAAFqAABMAoXJAoWDAAA-AABMAobbAoadAABQAADYAAAwAosDAofJAAA-AojdAoibAABQAAFqAorZAoqbAopfAoolAABcAAC6AAGCAAFqAAGAAABMAAC2Ao4JAoxDAAA-Ao3FAo2jAo1lAADCAADUAAC2AABMAAAKArphAqiJApldAo-lAABEApQZApBfAAEwApPBApKFApFLAAEyApHNAADAApJjAAE4AACMApMNAADAApODAAFWAABMAADaApSbAABQApkBApdFApcfApXLAAEmApZjAABgApbNAADAAACMAABcApjjApiDAphfAAAuAABcAABMAABqAAAmAqXFAqCBApzLApqlAAE0ApsfAAEmApyZApvjAABCApxDAAAAAAEuAADYAp1NAADAAp_jAp4fAABgAp-ZAp7bAAHyAp9DAADwAAE2AADYAqBlAAE0AACMAqWZAqFlAAE0AqVfAqINAADAAqQjAqLDAADwAqNLAABCAqPbAADmAAE2AqUDAqTLAAAAAACMAAEuAADaAABeAqhjAqaNAADAAqcLAABCAqgbAqflAAE0AAAkAAACAABqAqkNAADAArSFAq9DAquBAqtLAqqjAADwAqslAAHgAAFuAAAKAq8LAq1dAqyjAADwAq0lAAHgAAFuAq7ZAq4lAAHgAq6jAADwAAFuAABeAAAKArRlArQbArPLArIBArDZAAEsArFdAABQArHfAAEqAADYArKdAABQArOfArNZAABcAABeAADaAAAKAAAGAAGuAroDArnbArmjArXdAABQArfBAreLArbZAAGOArdfAAAuAADYAAAKArlfArklArjZAABcAABeAAGYAADaAABqAAGaAABMAsdFArsNAADAAsIJArxLArwDAAAAAACUAsHbAsGjAr9BAr8lAr3ZAABYAr5dAABQAr7fAABgAADYAADUAr_dAABQAsFZAsEfAsDlAABcAADUAADaAABeAAC2AAFmAscLAsbbAsalAsTBAsOZAAEsAsQdAABQAsSfAAEqAADYAsVdAABQAsZfAsYZAABcAABeAADaAAC6AAFqAAAKAAGMAuuhAtVHAs0NAsrJAskDAADOAsqFAsnLAAC-AspjAADQAAFSAABMAszLAsuFAAC-AsyDAsxjAAH0AAFgAABMAAAKAtUlAtTbAtIBAs5ZAABuAs_jAs8FAADCAs-DAAGmAABMAtHLAtCDAAGmAtGFAtFJAAHeAAFgAABMAAFSAtQFAtLjAADCAtPJAtOLAAHeAAFSAAFgAtSDAAGmAABMAAAIAAASAunJAuYLAt_NAtajAABCAt-FAtvBAtefAAEmAtoZAthDAAAAAtjbAAAqAtldAAF6AtnlAAC6AAEuAtqlAAC6AtudAttbAABQAABcAADYAt9fAt4ZAtzlAAC6At1dAAF4At3DAAAAAAEuAt8dAt7bAABQAAAmAABeAADaAABqAuXbAuUFAuLBAuEfAAEmAuKlAuHZAAEoAuJdAABQAADYAAASAuNdAABQAuTlAuSfAuRZAABcAABeAADaAAASAuWjAABCAABqAAAIAumFAufNAuejAudDAADwAAAWAAFSAulbAukjAujDAADwAAAWAAFSAAAIAABAAutFAusDAurjAADwAAFgAAA-AAAMAveLAvdJAvCFAu3NAu0HAAC-Au2DAAAAAACUAvBbAvAlAu_jAu8HAADCAu-DAAAAAACUAAC2AAASAAAIAvcHAvbDAvGNAADOAvabAvRBAvKdAABQAvQlAvNfAAHcAvPZAABuAADYAAASAvTdAABQAvZfAvYlAvXZAABcAAGAAAASAAGCAAAIAABMAAGMAAFeAAGKAzVJAyAhAw3DAv-PAvlnAAFeAvnHAAA-AvxFAvqjAADwAvwlAvtNAAC6AvvLAAAAAABKAABIAv9jAv8lAv1dAABEAv7bAv4NAAC6Av6LAABCAABKAAFCAAGqAABqAwsNAwRLAwCFAAAAAwEjAABCAwMnAwHHAACUAwJbAAFqAwLlAAC6AABIAwQHAwPlAAC6AABIAABqAwjnAwUHAACUAwWbAAFqAwidAwhFAwajAADwAwefAwdlAAC6AABIAwglAAC6AABIAABAAACCAwrjAwmFAADwAwqHAwplAAC6AAAYAABAAAFSAw2LAwvjAABCAw1nAwyFAAAAAw0HAACUAABsAABoAABKAx_FAxYHAxFjAw8LAABCAw-PAACeAxENAxBlAAC6AxDnAABqAAAYAABKAxPLAxInAAF-AxKPAABAAxONAxNlAAC6AABIAABoAxXNAxUPAxTlAAC6AABIAxWlAAC6AABIAABKAx2PAxzlAxcNAAC6AxyLAxfdAABEAxpBAxifAAEmAxobAxlZAAEoAxnnAAFeAADYAAEWAxxZAxsjAABCAxwbAxvfAABcAAFAAAEWAABeAABKAx1nAAFeAADoAx-NAx5lAAC6Ax9jAx8LAABCAAAWAABIAACuAABMAyuDAytjAyYLAyFFAAAAAyPHAyInAAB-AyKPAAA-AyONAyNlAACMAACQAAFsAyXnAySPAAFSAyWNAyVlAACMAACQAABsAAGMAysNAyjPAyilAydHAAA-AyfFAAB4AyhnAAASAAGMAACQAyrlAymFAAB4AyqHAypnAAGuAAGKAABAAACQAABKAAC2AzUFAzTjAzEHAy7LAy0PAABAAy6lAy3NAACMAy5nAABqAAFsAACQAzDlAzCNAy_PAABaAzBnAABqAAGKAABKAACQAzSlAzNPAzMnAzJNAAASAzLLAAFSAABKAACUAzRNAzQLAACMAAAWAACuAACQAAC2AABMA0fPA0eNAz9lAz8LAzbjAACMAzvFAzenAAASAzubAzhdAAAEAznBAzkZAAAqAzmfAAEaAADYAzpHAABAAztfAzsZAABcAABeAADaAAFaAzxnAAASAz7bAz6hAz1dAAAEAz5HAz4DAAGkAABMAABqAAC2AAFaAAAKA0djA0cLA0TFA0CHAABAA0EnAAFSA0SDA0JBA0IhAADwAACQA0NZA0MhAADwAACQA0RbA0QdAAAEAABeAAAmAADoA0VnAAFSA0bHA0ahA0ZDAAEAAABMAACQAAGqAAAKAABIAADEA1PNA1OLA05lA0uFA0ljAACMA0tnA0oHAAAkA0sDA0rhAAEcAAC2AAA-AAFgA0wjAACMA04nA03DA02hA01HAACUAAAMAAC2AABMAAFgA1NnA1MdA1FFA1EjA0_HAABqA1DhA1CDAADwAAA-AACQAABIA1LhA1KDA1JHAACUAAAMAABMAACQAAAQAAAUAAAKAADEBU8TBGHRA7EVA3PJA2GPA1XNAADEA1ZLAAAKA1vlA1cnAAAUA1edAAAQA1mFA1hhAACQA1jDAABMA1lHAAAMAACUA1ojAABIA1uHA1rhAACQA1tDAAA-AADwAABqA17FA16jA1znAAFgA11DAABMA13hAAC2A15HAAAMAACUAACMA2FjA1-nAAFgA2EHA2BDAAA-A2DhAAC2AAEcAAAkAACMA2INAADEA2qlA2LjAABIA2NLAAAKA2XFA2WnA2RHAAGqA2ThAACQA2VDAABMAAEAAAFSA2pHA2onA2bDAADoA2lBA2iZA2fbAAAmA2hdAABeAAAEA2khAACQAADwA2nhAACQAADwAAFSAABAA2sLAAAKA3OjA27FA26nA2xbAAFaA2zhAAC2A25dA22HAABqA24DAABMAAGkAAAEAAASA3NnA2-bAAFaA3MdA3HBA3GHA3DfAADaA3FZAABeAABcAABAA3LZA3KfAADYAAEaAAAqAAAEAAASAACMA4lhA34DA3TFAABMA3VjAAC2A3lHA3YlAACQA3ePA3bNAACuA3dLAAAWAACMA3gnAACUA3kNA3jLAABKAAFSAAASA3vLA3olAACQA3qNAABKA3uPA3tnAAGKAABqAABaA33PA3ylAACQA32NA31nAAFsAABqAACMAABAA36jAAC2A4QLA39NAABKA4HPA4AlAACQA4GFA4DHAABAA4FnAAGKAAGuAAB4A4JlAACQA4PHA4OFA4NnAAGMAAASAAB4AAA-A4kFA4bHA4UnAAGMA4aPA4XNAABsA4ZlAACQAACMAAFSA4jnA4iPA4fNAAFsA4hlAACQAACMAAA-AAB-AAAAA5vDA4oFAABMA5QHA4zPA4sNAACuA4ylA4vjAABIA4xLAAAWAABCAAC6A43lA42nAADoAAFeA5PNA46LAABKA5OdA5FBA4-ZAABeA5EjA5BbAAEWA5DfAAFAAABcAABCA5NfA5IbAAEWA5MZA5LnAADYAAFeAAEoAAEmAABEAAC6A5kjA5bLA5UNAABKA5YPA5XlAABIAAC6A5alAABIAAC6A5jnA5iPA5fNAABoA5hlAABIAAC6AABAAAF-A5uLA5tPA5oNAABKA5slA5rnAAAYAABqAAC6AACeAABCA6pPA58NA5zLAABKA57jA52nAABoA56FA55HAABsAACUAAAAAABCA6YLA6HnA6AjAAFSA6GFA6DHAABAA6FlAAAYAAC6AADwA6XHA6WbA6LdAACCA6NFAABAA6VjA6SfA6RlAABIAAC6A6UlAABIAAC6AADwAAFqAACUA6oFA6njA6gnA6dHAABqA6flAABIAAC6A6mHA6lbA6klAABIAAC6AAFqAACUAABCAAAAA7DnA7CHA65FA6ujAABqA6wlAAGqA64dA6zbAAFCA63NA62LAABKAABCAAC6AABEA7BjA68lAABIA7ANA6_LAABKAAAAAAC6AADwAAA-AAFeBC-nA-HPA74hA7JLAAGKA7LJAAFeA7nFA7OHAAGMA7QDAABMA7mNA7TbAAAIA7dBA7cdA7XfAAGCA7ZlAAASA7bZAAGAAABcAABQA7ldA7glAAASA7kfA7jZAADYAABuAAHcAABQAADOA7zNA7qbAAAIA7slAAASA7ujAAC2A7yHA7xDAACUAAAAAADCA73HA72DAACUAAAAAAC-A9SHA8BJA78FAAAMA7-DAAA-A8AjAAFgAADwA8RLA8EFAABAA8MNA8HbAAAIA8JjAAFSA8LDAAAWAADwA8OjAAFSA8QDAAAWAADwA8rNA8UbAAAIA8YFA8XjAABqAABCA8iBA8hdA8clAAASA8efAADaA8gZAABeAABcAABQA8qfA8llAAASA8pZA8odAADYAABQAAEoAAEmA9RjA8uFAABqA8-BA8xfAADaA83ZA80dAABeA82bAAAmAABQA89lA88dA87DAAEuAAAAAAF4AAC6A9QfA9HZA9GlA9DdAADYA9FbAABcAABQAAC6A9PDA9ObA9NdA9MlAAEuAAC6AAF6AAAqAAAAAAEmAABCA90NA9VlAAASA9XbAAAIA9jBA9cFA9bDAABMAAGmA9ijA9fJAAFgA9hLAAFSAAHeAADCA9zZA9ujA9nLAAFSA9tDA9qFAABMA9sJAAFgAAHeAAGmA9yFA9xDAABMAAGmAADCAABuA9-JA93LAAAKA99FA96DAABMA98jAAFgAAH0AAC-A-GDA-BFAABMA-FLA-EjAAFSAADQAAC-AADOBBtHA--hA-LFAAGMA-9NA-iJA-PLAAAKA-RbAAFqA-TlAAC6A-bBA-adA-XfAADaA-ZZAABeAABcAABQA-hZA-gdA-ffAADYAAEqAABQAAEsA-6LA-lbAAFmA-njAAC2A-xBA-wdA-rZAABeA-tfAADaA-vlAADUAABcAABQA-zlAADUA-5ZA-4dA-3fAADYAABgAABQAABYA-8DAACUAAAAAADABAGJBAFNA_YFA_DDAABMA_FbAAGaA_HjAABqA_XdA_QBA_LfAADaA_NlAAGYA_PZAABeAABcA_SLAAAKA_WZA_VfAADYAAAuAAGOAABQA_uDA_blAAGuA_dbAAAGA_fLAAAKA_nBA_mdA_jfAADaA_lZAABeAABcAABQA_tZA_sdA_rfAADYAAEqAABQAAEsA_-BA_xLAAAKA_5dA_0ZAABeA_4lA_3jAAFuAADwAAHgA_9jA_8lAAFuAAHgAADwBAALAAAKBAEjBADlAAFuAAHgAADwAADABBEdBATFBAKjAABqBASNBARLBAObAAACBAQlAAAkAAE0AABCAADABApBBAWZAABeBAolBAZfAADaBAnNBAgjBAdDAAEuBAfLAACMAAAABAmDBAlLBAkbAAE2AADmAABCAADwAADAAAE0BA5LBA4NBAvjBAulAACMAAE0BA3fBAyZAADYBA2bBA1DAAE2AADwAAHyAABgAADABBDlBBCfBA9ZAADYBBBjBBADAAEuAAAAAABCAAEmAAE0BBslBBbZBBabBBJBAAAmBBRFBBMjAABqBBODAABMBBQfAABcAAAuBBTfAABcBBZLBBYjBBXNAACMAADAAABgAAEmAABQBBrfBBeBAADaBBkFBBjNBBiDAABMAAFWAADABBqLBBpNBBojAACMAAE4AADAAAEyAAEwAABEBC9NBCmhBB7LBByJAAAKBB6DBB1FAABMBB3jAAC2BB5lAADUAADCAAA-BClFBB-jAAC2BCQBBCBDAABMBCPJBCMdBCFZAAGABCHbAAFqBCJfAAGCBCLlAAC6AABcBCObAAFqAABQAAA-BCkfBCbZBCYJBCVbAAAwBCXdAADYAABQBCaDAABMAAA-BCjdBCeDAABMBCiJBChbAAFqAABuAAA-AABeAAD4AABABCyJBCpLAAAKBCxFBCsDAABMBCwjBCvlAAFuAAGmAAEAAABABC8lBC7DBC2FAABMBC6jBC5LAACMAABAAACeAAA-AAE0AADABE6NBE5lBDohBDDLAADUBDFjAAC2BDnPBDSHBDJJAAC6BDRbBDMdAAAEBDODAAGkBDQFAAGeAAAAAAFcBDUdAABSBDmbBDdfBDYJAAC6BDcDBDbFAABMAABqAAB-BDlFBDkBBDhDAABMBDjJAAC6AAB-AADaAABqAABQAAFSBEKJBD5DBDsFAABMBDujAAFuBD4HBDxdAACEBD3bBD0LAAAKBD2PAAA-AAFSAABQAABqBEJHBEAdBD9FAAGYBD_jAAFuAADwBECjAAFuBEIFBEFLAAAKBEHPAAAMAAFSAADwAACUBE4PBENdAABSBEtHBEYLBERFAABABEXbBEUDAAAWBEWjAACMAADwAABQBEsbBEdFBEcjAABaAABCBEnBBEgZAAA2BEmDBElfBEkjAAFAAABCAADYAAAABErfBEqZAABcAAHqAAEmAABQBE3bBE2DBExFAABMBE1LBE0jAACMAABqAAF-AACUAABQAAFeAAAaBGGPBFrHBFcLBE_JAAAKBFbhBFCDAAAWBFGdBFFlAADKAAAaBFabBFPBBFKfAAHmBFOlBFNZAAHoAADYAAAaBFZZBFYlBFTFAABABFVfAABcBFXjAAC2AABgAAAaAAHkAABQAAGWBFmJBFfFAAAMBFljBFiDAAA-BFkhAAC2AAF2AAFUBFqhBFpjAAC2AAFUAAGWBF9JBFuLAAAKBF8FBF7jBF2BBFzhAAC2BF1DAABMAACUBF4hAAC2BF6DAABMAACUAAFUAAC-BGFhBGEDBGBFAABMBGDjAAC2AABqAADOAAGWAADABORVBLChBIvJBHODBGfFBGONAAAgBGYPBGRLAAAABGTHAAA-BGVlAACSBGXjAADwAACMBGajAADwBGcLAAAABGelAACSAACMBGtPBGiHAAA-BGknAAFeBGsjBGnLAABCBGpNAADGBGrlAABIAAAkAABqBG3NBGwjAADGBGyLAABKBG2HBG1nAACUAAFSAABABHBLBG6jAABCBG8lAACgBHAHBG_nAACUAAASAABaBHJjBHGnBHFHAACUAABABHIlAABIAAASBHNHBHMnAACUAAFSAABABICjBHRNAADGBH3PBHULAABCBH2HBHXFAACeBHnbBHanAAFaBHcdAAICBHifBHfZAAH-BHhBAAA6AAFGBHmBBHlZAAIAAADYAAFQBH1dBHqlAABEBHwfBHtBAAA6BHvZAAEwAAAqBH0BBHzZAABeAABcAAEaAAH8AAAiBH5lAABIBIBnBIAHBH9FAABqBH_LAABCAAEMAAAiAAASBIkFBIjHBIUnBIHLAAF-BIJPAAFeBILNAAGUBIRdBIObAAFCBIQlAAGqAACMBITlAAGqAABSBIcPBIXlAAGgBIZLAABABIbNAABsAACMBIiLBIfNAABKBIhlAACgAAASAAFSAAAiBIoPBInnAAFeAAFOBIuLBIrlAACgBItNAABKAAEUAAEMBJ7DBJ6PBJJnBI0HAACUBI6NBI3LAABKBI5FAAFwAABUBJCFBI9jAADwBI_LAAFyBJBlAACSAACMBJILBJFjAAFSBJHlAAAYAAB8AABUBJljBJYHBJNNAAH4BJPFAADwBJRLAAEABJXbBJUdAAH2BJWlAABIAACGAAC8BJaFAADwBJkLBJdNAABKBJhdBJgbAACCAAC8BJjlAABIAACGAABUBJ5LBJoNAABKBJwFBJvbBJsdAACCBJulAACSAACGAAC8BJ4HBJ3bBJ0dAACCBJ2lAAHiAACGAAC8AABqAACAAAAcBLBPBKMNBJ_LAABKBKFnBKEHBKDFAABsAAAAAAAiBKLjBKKFBKJHAABsAAAiAAAAAACABLAHBKtFBKWnBKRjAABqBKTLAABABKVlAAGqAACMBKadBKZbAAH6AAC8BKkBBKhjBKefAABgBKglAABIAACGBKjLAABAAACABKsZBKnLAABABKrjBKqlAABIAACGAACAAAFGBK5jBK4LBKxnAAFSBK1dBK0bAACCAAC8BK3lAABIAACGAAAABK_LBK-lBK9nAAAYAAFOAAB4AAAAAAAiAAAcBOQnBMrPBLujBLHlAABIBLJNAABoBLTHBLMFAABqBLOLAAFSBLSJBLRDAAA-AAEcAAC6BLtdBLWLAAFSBLifBLhJBLgDBLbBAAFYBLdbAAFaBLfZAADYAAHaAAAiAAC6BLsBBLrJBLqDBLnbAAFaBLpZAAFWAABcAAAiAAC6AAAsAAEkBMcFBL7HBLyNAABsBL0lAAGqBL6dBL3bAAFCBL5LAABAAACMAAEkBMDNBL-LAABKBMCDBMBJAAAgAABCAAAiBMLlBMKDBMHJAAGoBMJLAAAYAABCAAAiBMbdBMaLBMVBBMQZAAEyBMUJBMTDAAAAAAAiAAC6BMZDBMYJAAAAAAC6AAAiAACMAAEkBMqHBMpDBMgJAAA-BMkNBMjLAABKAABCBMolBMnLAAAYAABCAAC6AADwAAB6BN5HBNUlBMvFAAGqBMxjAABIBNTLBNEBBM7ZBM2bAAAmBM4dAABeBM6NAABKAAAEBM9fAADaBNDdBNCJBNBDAAHuAADwAAAcAABWBNSDBNRJBNINAABKBNKdAAHuBNQZBNPbBNOfAABcAABgAAAEAAEQAAAcAADwAAESBN4dBNfFBNYbAAFCBNeNBNbjAABqBNdLAABKAAESAAEYBNjLBNiNAABKAAEYBN3jBNwBBNnZAABeBNvNBNuDBNrbAAFaBNtfAADaAABcAAEMAAEYBN2fBNzbAAFaBN1ZAADYAAEgAAEiAAESAAEkBOHjBN8lAABIBOGNBOFJBOEDBOBFAAAgBODLAABKAABAAAAiAAAcAAEYBOPFBOOLBONJBOMDAAAAAAAiAAAcAAESAAB6AACWBSbPBQEnBO7HBOqNBOXlAAASBOphBOaJAAFeBOcbAAAIBOeDAACUBOkFBOhLAABABOjjAABqAAD-BOojBOnLAAFSAAAAAAEEAACQBO6JBOthAAFeBOvDAAA-BO1FBOyjAABqBO0LAABAAAC0BO5jBO4LAAFSAACyAADwAADEBPzlBO-NAAASBPyJBPBhAAFeBPxDBPWLBPJBBPGjAAFSBPIFAAAAAAB6BPPdBPMjAADyBPOFAAAAAAB6BPVZBPSFAAAABPUjAAFSAAB6AABeBPkBBPjFBPafAAFYBPedBPdjAAFoAAC0BPiZBPhbAACiAABQAABWAAC-BPwFBPpdBPojAAFoAAC0BPvZBPubBPtfAABcAAAsAABQAABeAAC-AAAiAADEBQDhBQCDBP3JAAFeBP9FBP6LAAFyBP8jAADwAAD-BQBjBQALAAFSAABUAADCAAAiAACQBRaHBRZhBQ8JBQJDAAA-BQNdBQMlAABEAAAaBQnFBQcBBQRfAAA6BQbbBQULAABABQWjAACeBQaNBQZZAAA2AADYAAFUAABQBQmbBQfjAACeBQlfBQklBQjZAABcAAFGAAAaAAFQAABQBQ7jBQ6bBQxfBQsBAAA6BQwZBQvlAABcAAAaAAFGBQ5BBQ0LAABCBQ4NBQ3ZAAA2AADYAACyAAFQAABQAAFOBRYNBRXlBRAdAABSBRCDAAGkBRWbBRRFBRKBBRHLAABABRJjAABaAACABRMLAABABRQfBRPZAABcAAFGAAFQBRVjBRULAACMAAAAAAFOAABQAAAaAADEAACWBSaDBSZhBSYlBR5JBRgdAABEBR4bBRpFBRkLAAAABRmNAAC6BRojAADwAAFUBRxfBRsNAAC6BRwLBRvjAABCAABqAAC-BR3jBR0NAAC6BR2LAABCAAC-AABqAABQBSXbBSWNBR9dAAAEBSLFBSEBBSBLAAEcBSDjAADwAACABSGLAAEcBSKfBSJZAABcAABeAADaBSRfBSQLBSPjAACMAABqAABUBSVjBSULAACMAABUAABqAADEAAFcAAAaAACWAAAiBU7JBU6NBT9hBTSDBTPnBSiHAACUBS8FBSlLAAAABSnbAAFqBSzBBSqjAADwBSydBStZAAFkBSvfAAAuBSxlAAC6AABcAABQBS7ZBS2jAADwBS6dBS5fAADYAAD4AABQAABuBTIBBS_bAAFqBTBlAAC6BTHdBTEfAAAuBTGZAAFkAABcAABQBTKlAAC6BTOjBTNLAABCAABAAADCBTRlAAC6AAAaBTUlAAC6BT8HBT7nBTqFBTZbAAFqBTbLAAF-BTpdBTkZBTffAADYBThBAABeBTjjAABqAAF8BToBBTnfAADaAABcAAB2AABQBTsbAAFqBT6dBT1ZBTwBAABeBT0LBTzjAABCAAEEAAEMBT5BBT4fAADaAABcAAB2AABQAAAaAAAiBUPDBUOlBUNnBUCHAAGuBUIFBUFLAAAABUHjAAB4AAESBUMLBULjAACMAAB6AABAAACWAACQBU5HBU4nBUxFBUkdBUdBBUWZAABeBUYjAABqBUcLBUblAAAkAACQAAESBUfjAABqBUjLBUilAAAkAACQAAESBUwlBUrBBUoLAAAkBUqjAABqAAESBUtLAAAkBUvjAABqAAESAACQBU3LBU2jBU1lAACMAACQAADwAAEMAACWAAAiAADAAAAcBgsjBaXLBXwFBWJPBVCHAABABVEnAAFSBVeDBVTlBVIJAAAABVKNAACMBVMhAADwBVSbBVRRBVQVAAEEAAGWAACWAAFqBVVhAADwBVdVBVcRBVZNAACyBVbJAAAAAAC6AACWAAAaBWIhBV7lBVidAADyBVuBBVlJAABCBVnNAACMBVtbBVsRBVrVAACQAADOAAAiAAAGBV6ZBV5RBVyVAACQBV4bBV1JAABCBV3NAACMAADOAABQAAAiAABeBWHVBV-JAABCBWGNBWDBBWCRAAC0AAAiBWFRAAC0AAAiAAGuAAAaAACUBWzJBWeNBWNlAACMBWPhAABCBWRDAAAABWZHBWUnAABqBWYRBWXVAADEAAAaAACWBWdRBWcVAADEAAGmAAAiBWghAABCBWsnBWjHAABqBWlDAAAABWrRBWqlBWpVAAD-AADAAAGkAAAiBWylBWxVBWwRAAD-AACWAADAAAASBXLNBW2lAACMBXKRBXBVBW6DAACyBW8hAAC0BXAHBW_nAABqAAFeAAA-BXJhBXInBXFHAABqBXHDAADwAAA-AAAaAAE0AAAcBXZnBXOHAABqBXYDBXRhAADwBXXlBXWVBXVRAAEEAAAcAADAAAC6AAA-BXvhBXuVBXdDAADwBXtHBXidBXhlAACcAAASBXsbBXrlBXoBBXnRAACQAAAcBXqRAACQAAAcAAASAAAEAAA-AADAAAFeBY6PBXznAAFSBY5HBYWDBX3hAAEABYDdBX6lAADyBYCVBYBRBX-NAACuBYAJAAA-AAC6AACWAAAaBYVRBYMVBYHNAACuBYJJAAA-BYLlAAD8AAC6BYUbBYPJAAA-BYTNBYSlAACMAAAaAAGWAABQAACWBY4hBYZJAABCBYtNBYkdBYdlAABSBYfbAAAEBYjVBYiRAAC0AABMAAAaBYoVBYnRAAC0AABMBYsbBYrlAACMAAAaAABQBY3bBY2lBYxdAADyBY1RBY0VAACQAAAgAABMAAGsAAECAAF0AABwBZmJBZRNBY-hAABCBZKDBZJHBZCnAAB-BZIRBZFVAADEBZHlAACMAAAaAACWAABwBZQRBZNVAADEBZPlAACMAACSAABMBZlVBZUhAABCBZeRBZXlAAD-BZdDBZcnBZbHAAB-AABwAAASAAEeBZkDBZjnBZiHAAB-AABwAACWAABMAADABZ-NBZ9RBZyVBZxDBZshAAC0BZwHBZvnAADiAAFeAABwAAA4BZ0lAACMBZ8hBZ7nBZ6HBZ5DAACUAAA4AABwAAAaAAE0AAAcBaWDBaVRBaUVBaJhBaIHBaFnAACUBaHlAACQAAASAABwBaTnBaSHBaPdBaOlAADkAAC6BaRlAADoAABEAABwAAFeAADAAAAcAAA4BeTFBcINBcHPBbcJBallBaeHAABaBaghAAC6BainAAASBakDAAB4AACUBbRnBaohAAFeBaqHAABqBbARBatbAAAIBavVAADEBa5BBayfAABgBa4DBa3ZBa2dAAFWAABQAABcAAGmBa_ZBa-fBa9dAADYAABQAAHcAABuBbQdBbDbAAAEBbLBBbKDBbHfAABgBbJZAAFWAABcAAAiBbPfBbOZAADYAAHaAAAsAAEkBbbVBbURAADEBbahBbXHAACeBbZDAADwAAAiAACWAAAaBboHBbfnAABqBbhlAABaBbnhBbmVBblRAACwAAAKAAAaAAGSBcGDBbrhAADwBbvlBbunAAASAAGSBcFRBcEVBb7BBb6dBb1ZAAEIBb3bAAAEBb5fAABgAABcAACsBcDdBb-bAAAEBcCZBcBfAAEGAAHWAAHYAACsAACgAAAKAAEKAAAeBdulBdVbBdUVBcxRBcODAAEEBcgHBcRdAACcBcTnAABqBcVhAACQBcbBBcYZAABYBcafAABgAADYBcfZBcefAABcAAAuAAFkBcwJBcvPBcknAAAOBcmdAAAQBcsBBcpZAABYBcrfAABgAADYBcuhAACQAACUAAAeAAEKBc7HBc0nAABqBc6hBc5JBc4PAACeAAAeAAAKAACWBdTDBc-hAADwBdSJBdJBBdIPBdDZAABYBdFfAABgBdHdAAFoAABWAAAeBdRfBdQPBdNZAABcBdPdAAFoAABeAAAeAAAsAAAKAAAiAABKBdtnBdYHAABqBdsPBdlJBdkdBddhAABEBdfDAAFoBdjRBdiVAAAQAABKAAAiAACkBdrDBdqVBdpRAAEEAAAKAABKAAEKAAAeAACmBeSnBeRdBdyHAABqBd6hBd1DAADwBd5JBd4PAAFeAAAeAAEKBeQRBePVBeOJBeNPBeAbAAAOBeGfBeDBAABgBeFZAADYAAHSBeMBBeLDBeKZAAFWAABcAAHUAAHQAAAeAAC6AABKAADUAAHsAAHwBgrPBfsNBfHJBeonBeZhAAFeBenHBecDAAA-BeelAAASBemdBehbAAAEBelVBekRAADEAABMAACSAAD0AABwBfGHBerDAAA-BfFhBe2dBevlAABEBexbAAAEBe1VBe0RAADEAABMAAAaBe6VBe5RAADEAABMBfEbBe_ZBe-lAAC6AAAaBfDBBfCfAAA6AADYAAA8AABQAAF0AABwBfrHBfenBfdDBfMhAACUBfOlAAASBfcdBfRbAAAEBfXBBfWRBfVVAACuAACgAAAKBfbRBfaVAACuAACgAAAKAACsAAAABfqhBfpDBfkVBfjRAACuAAAKBfobBfnlAAGkAAAaAAFcAAAAAAGSAABwBgSJBgRHBgCnBfxDAAA-Bf7dBf0hAAFeBf6RBf5VBf4lAAAQAAEcAABKAABMBgBRBgAVBf_lAAAUAAHsAABKAABMBgEDAAA-BgQhBgPbBgOlBgJdAABEBgNRBgMVAACQAABKAABMAAHwAACmAAF0AABwBgqHBgpDBgenBgXhAACUBgdlBgcRBgbVAADoAABKAAAKAAC6BgohBgnbBgmlBglRBgkVAACQAABKAAAKAAHwAACmAAGSAAAAAABwAAAeBqenBlVPBiwHBhlNBgylAAASBhMhBg1JAAFeBhLdBg4bAAAEBg6DAACUBhCFBg9LAABABhBVBhARAAFsAAAKAABIBhKRBhHBBhGVAAFsAABIBhJVAAFsAABIAABMAAGiBhkdBhPbAAAEBhjVBhiRBhTDAACuBhhFBhcfBhXBAADaBhZJAADEBhbLAABAAABCBhgBBhfZAABeAABcAAAuAADwAAC2AABIAAGiBiBJBhohAAFeBiARBh5VBh2dBhtDAAA-BhvbAAAOBhxlAAAQBh1FBh0LAABAAACMAADwBh4lAAAUAAGiBh_LBh8FAABABh-DAAA-AADwAABKAAC2BifLBiUhBiFDAACUBiHFAABABiTlBiOBBiNVBiMRAACQAABMAAAgBiSRBiRVAACQAAAgAABMAAB4BielBiXFAABABidDBicVBibRAADoAAC2AADGAADwAAC6BivlBiuhBijDAACUBipBBioVBinRAACQAAAKAABKBitRBisVAACQAABKAAAKAABCAACMBkClBjHhBi0JAAFeBi2NAAASBjALBi_FBi6DAAFyBi-VBi9RAACQAAAiAADOAABwBjGDBjFVBjERAACQAAAKAABKAAEKBkBRBjKNAAASBj4VBjNJAAAUBj3DBjmBBjbbBjSZAAB2BjaFBjZLBjWdAAHEBjYfAAGIAAFMAABCAABwBjldBjkFBjjLBjgZAAEyBjifAAGIAAAwAABCAABwAAHKBj2fBjtZBjqbAABcBjsdAADYAAHKBj1bBj0FBjzLBjydAAHEAABeAABCAABwAAHIAAHGAAHCBkADBj_FBj-JBj9LAAAAAABKAADGAABwAAHCAAC2BlUdBkphBkGJAAFeBkiNBkhFBkcLBkLbAAAEBkVfBkOBAAGIBkUVBkRDAAFyBkTRAAFsAAAiAABIBkbVBkYDAAFyBkaRAAFsAAAiAABIBkgRBkfVAAFsAABIAAAKAABwBkoDBknLBkmFAAFyAABwAACMAAHOBlTVBlSRBk9JBkubAAAOBk8DBk1BBkyZAAFWBk0fAAFYAABcBk7FBk4LAAAABk6NAADEAACMAABwAAHCBlRNBlQDBlBbAAAEBlJBBlEZAAEIBlIFBlHLAACyAABCAABwBlPfBlOFBlNLAACyAABCAABwAAHGAAHCAAC6AAC2AABIAAGiBpTHBn8dBm3hBlaDAACUBmOJBl1NBl0LBlfFAAF-BlpBBliZAABeBlklAAC6BloVBlnRAADEAABMAABIBlzRBlsVAADEBlubAAFqBlyZBlxfAADYAABgAACIAABMAAAeBmNLBl4FAAF-BmCBBl7ZAABeBmBlBmAVBl_RAACQAABMAADAAABOBmMlBmLfBmGZAADYBmKVBmJRAACQAABMAADAAABgAABOAAAeBm2RBmjBBmSZAABeBmeNBmdFBmcLBmXlAAAkBmZbAAACBmbfAADaAABcAAAeAAA4BmiVBmhlAACQAABOAADABm1FBm0LBmvNBmolAAAkBmqbAAACBmuZBmtfAADYAAG0AAHABmzlBmyVAACQAADAAABOAAAeAAA4AAAcBn7JBnaNBnDDBm8lAACEBnCRBm_bAAAGBnBVAADEAABIAAC2BnZRBnQBBnHZAABeBnJVAADEBnPFBnOLBnNlAAAkAABIAAAeAADwBnYFBnXLBnUVAADEBnWlAAAkAABIAAAeAADwAAC2Bn6RBn5VBngDBnflAADkAABOBnuBBnjZAABeBntlBnmfAADaBnsFBnrLBnqbAAG4AAG8AAAeAADwAABOBn4FBn3LBnybAAG4Bn2ZBn1fAADYAAAuAAG-AAAeAADwAADAAAC2AAE6BpSlBojhBoADAACUBoiLBoVJBoENAAC6BoOZBoNbBoIBAAAmBoKFAAF-BoMfAABcAABgAAAEBoUfBoRBAADaBoTFAAF-AAA8AAFMBohFBoYNAAAkBogVBodBBocRAACQAAAcBofRAACQAAAcAADAAAA4AAAeBpRJBpQLBo5DBooNAAGuBo4bBoxZBosBAAAmBouFAAAABowfAABcAABgBo3fBo0BAADaBo2FAAAAAAA8AAFMAAAEBpFBBo8fAADaBpEZBpDFBpANAAAkBpCbAAAmAAAEAADwAAFMBpPZBpOFBpJNAAAkBpNbBpMfAABcAAAuAAAEAADwAAG6AAAeAAE6AAGiBqdFBqcLBp_JBpwNBpthBpalAAC6BpmBBpdDAAAABpldBpgZAAHqBpkVBpjRAADEAAAiAABIAAGiBpsVBppDAAAABprRAADEAAAiAABIBpvDAAAAAAHCBp-lBpzDAAAABp9hBp8VBp5BBp4RAACQAAAiBp7RAACQAAAiAADAAAHCAABOBqbhBqaDBqTNBqElAAEcBqSdBqNBBqIZAAFkBqMVBqLRAACyAAAcAABIBqRVBqQRAACyAAAcAABIAAGiBqZlBqYVBqXRAACQAAAcAADAAABOAAA-AAE6AAAeAABwAABy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1031
