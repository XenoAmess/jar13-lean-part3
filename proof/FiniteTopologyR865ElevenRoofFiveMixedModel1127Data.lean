module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1127

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1600, 1856, 1472, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 132, 136, 144, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [68], [66], [132], [65], [513], [258], [260], [514], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24636, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨92, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨390, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨24672, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25226, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532576, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533130, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533328, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534016, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨7305, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨539273, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6617, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨26633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨534537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29136, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1292, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨29068, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1162, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨29824, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104448, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨109184, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196992, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨174848, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨170368, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨22070, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨278624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279856, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18441, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183552, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28758, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨117888, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182284, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25424, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13910, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨816, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨445184, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨379520, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1238, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨405510, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨169990, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨377481, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6147, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨379312, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨117200, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨12342, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨125324, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨305152, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨117132, ⟨[(2,6), (4,6), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13834, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨12928, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨208944, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨344460, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨338309, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨165433, ⟨[(0,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨163929, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨403461, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨196698, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨198202, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165075, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨164531, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨210512, ⟨[(2,7), (4,7), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98693, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨171216, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨175696, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨174128, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨170672, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨694, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨405888, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110166, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨11861, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨10293, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1596, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨21632, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410880, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13062, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨602112, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165129, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨600067, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨608259, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨18517, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10883, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨278588, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨279178, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨280629, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨281219, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨337923, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨567296, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨108598, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨575488, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378934, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨125014, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20566, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116822, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25302, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨283264, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨787158, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨301696, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨328320, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨393984, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨787638, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨301110, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨329302, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨301830, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197772, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨301914, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨787280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨279376, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221836, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨302394, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393264, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨787760, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328112, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨301488, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨345216, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨182352, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183136, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344150, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537728, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197840, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨876, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨21350, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409680, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118022, ⟨[(1,6), (2,6), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116746, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590976, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12720, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨197898, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨311381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨171274, ⟨[(1,6), (4,6), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨164227, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨294965, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨11491, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨226560, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19587, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218368, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656640, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨224515, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨225360, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222384, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨663600, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨655440, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221242, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨188473, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨746, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨202757, ⟨[(0,6), (2,6), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨558211, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656518, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591110, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨664320, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨664198, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨99465, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨665605, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨667654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668032, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨11013, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨10345, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨174188, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨393324, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨393862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨174726, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6889, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨6837, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨6533, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨197356, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨197296, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨170732, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨218672, ⟨[(2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307589, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295017, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨295685, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨536972, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536662, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204041, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨295555, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨565891, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨598656, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197482, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨474, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨202841, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨203625, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨118793, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164713, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨852054, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348160, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨282678, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨25356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨826496, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21216, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590560, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589910, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨577539, ⟨[(0,6), (1,6), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12394, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨557141, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98997, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨608949, ⟨[(0,6), (2,6), (2,7), (3,7), (1,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨177507, ⟨[(0,6), (1,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨590524, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409994, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27909, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13536, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨118869, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨120373, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25782, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13670, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨206899, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨307203, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨208467, ⟨[(0,6), (1,6), (2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296533, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨333877, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨335445, ⟨[(0,6), (2,6), (2,7), (4,7), (3,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨7381, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨99541, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨394832, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨171578, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨170074, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨312581, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393946, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨29958, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98777, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨338393, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨11097, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨344528, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221904, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410758, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328454, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨171148, ⟨[(2,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨308361, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨302304, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [136]⟩⟩,
  .edge ⟨296457, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨405594, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨207577, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208057, ⟨[(0,6), (4,6), (2,7), (3,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨662201, ⟨[(0,6), (4,6), (2,7), (3,7), (1,8), (3,8), (0,9), (1,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656224, ⟨[(3,7), (4,7), (2,8), (3,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295347, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨311763, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨175628, ⟨[(2,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨11785, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨110090, ⟨[(1,6), (4,6), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10675, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨210444, ⟨[(2,6), (4,6), (3,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨27091, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20021, ⟨[(0,6), (2,6), (2,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558341, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19717, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨673797, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨217100, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨184403, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185907, ⟨[(0,6), (1,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨183856, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21766, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨109792, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [136]⟩⟩,
  .edge ⟨108976, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨11577, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨590288, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨598448, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨676224, ⟨[(1,8), (2,8), (1,9), (4,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨557523, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565683, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,8), (2,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨328928, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨327786, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨296249, ⟨[(0,6), (4,6), (2,7), (3,7), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨339081, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329226, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨345350, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99049, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨535813, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537862, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217952, ⟨[(3,7), (4,7), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217168, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221962, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BsWdAyvlAPchAAFZAAGeAD_PAAIVAAEEAAKTAADiAByHAANDAADIAAfFAAUJAARLAAC-AATNAAACAABoAAWjAACIAAYRAAB4AAenAAdLAAcNAAA4AAAUAABOAAE0ABhbABANAAjLAAAGAAxXAAmBAAAcAAofAABuAAsRAArjAAAuAABcAAwjAAvJAAEUAABOAABcAA_BAA4JAA1jAAEUAA3fAACQAABeAA6fAACQAA-RAA9jAAAuAABeAABOAABiABQXABDBAAAcABFfAABuABJRABIjAAAuAABcABPJABOjABNLAAD8AABoAABcAAAUABgBABfLABYJABVjAAD8ABXfAACQAABeABafAACQABejABdRAAAuAAAUAABeAABoAABiABxnABqNABnJABmRAAHsAACsABpLAAA4AABqABwRABvJABuLAAEAAABoAABMAACsAAASACyRAB5JAB2NAAHsAB4LAAEAAABoACnbACiFACNBAB-XAAB6ACAjAAAuACINACDLAAAGACFDAAAEACHfAACSAAHcACKDAAAEACMfAACSAAHeACZNACQLAAAGACSDAAAEACYXACVfAABuACXjAAAuAAB8AABiACbjAAAuAChfACeXAABuACgDAAAEAABiAAB-ACmNAClLAAAGAACmAAACACxnACwDACrFAAAEACvLACuNAAA4AAACAACmAAByAAASADqbADJNAC2LAAAGADIFADHJAC6DAAEKAC8jAAEUADCfAC_XAABuADBBAAEkAABiADGBADFXAAC6AAEmAACwAABOAAAiADpFADYjADTXADOBAACCADSJADRLAAD8AABoAAAUADXJADWLAAD8AABoAAAUADoJADnLADgXADdBAACkADffAABuAACwADiDAADmADmBADlfAAEqAAEmAABiAABoAAAUAAAiAD-nAD1NAD0FADxJADwDAAEKAAByADzLAAA4AABOAAAiAD9FAD8LAD7JAD6DAADmAAByAAAUAABoAAAiAAASAJfDAECHAADIAGiFAE3JAEGNAAEKAEILAADmAEeVAELRAAJCAENTAAA-AEdbAEWBAERXAADGAETjAABSAEVfAACAAAAyAEcXAEZfAABuAEbjAABSAAGaAAFwAAB0AE2bAErBAEiXAADGAEkjAABSAEoRAEnTAAHyAABoAEqfAACAAAAyAE1TAEuRAAHyAE0XAExfAABuAEzjAABSAACwAAAWAABoAAHAAFfRAE6VAAJCAE8TAAHyAFebAFNBAFAXAADGAFINAFDLAAAGAFFfAACAAFHjAABSAACaAFKjAABSAFMfAACAAACUAFXNAFQLAAAGAFWXAFTfAABuAFVjAABSAAB8AAAWAFdXAFafAABuAFcjAABSAAB-AAAWAAB0AGLbAFyXAFjBAADGAFlfAABuAFvNAFoLAAAGAFuTAFrVAAA2AFtjAABSAACwAABOAFxjAABSAAB-AGANAF1LAAAGAF_TAF4VAAA2AF6jAABSAF-BAF9fAACAAAAyAAAWAABOAGKVAGDTAAA2AGFjAABSAGJBAGIfAACAAAAyAAAaAAAUAGfnAGeLAGPNAAA4AGXBAGSXAAC4AGUfAACAAGWjAABSAAAyAGdXAGcVAGbTAAA-AAB0AAAUAAAaAAEgAGhjAABSAAFiAIqbAHlVAGmTAAA2AG8LAGpNAAAGAG7JAGsRAAA8AG0XAGvBAADGAGxfAABuAGzjAAD8AABcAG2jAAD8AG6BAG5fAACAAAAyAAF0AAACAHKXAG_fAABuAHBBAADGAHJjAHERAACqAHIJAHHNAAEUAAEQAABOAABcAHaRAHNjAACqAHVBAHQfAACAAHUJAHTNAAAUAAF6AACaAHZJAHYNAAAUAAFwAAFyAHkBAHjNAHiJAHfjAAEUAHhfAACAAAAyAABOAAEQAAF0AILNAHoLAAAGAH2XAHrfAABuAHtBAADGAH1RAH0jAHxJAAEUAHzTAADkAACmAABcAAAiAIKRAIBJAH6TAABKAH8jAAEUAIABAH_fAACAAAH0AAAWAIJBAIITAIFjAADkAIHfAACAAAH0AACmAAAWAAAiAIbXAIOfAABuAIQBAADGAIajAIZJAIYRAIVLAAD8AIXTAADkAABoAAAiAAACAABcAIpBAImjAIlJAIgLAAD8AIkRAIjTAADkAABoAAAiAAACAIofAACAAAH0AAAWAJYnAJXTAIuVAAA-AJENAJDRAIyJAAD0AI0LAAA4AI8XAI3fAADOAI5BAAC4AI7jAADkAABcAJCBAI_fAACAAJBjAADkAACYAAAWAAAiAJOXAJNRAJIfAADOAJMJAJLLAABOAAHAAAACAAAiAJWBAJVRAJSjAADkAJUfAACAAAH0AAAiAAAWAAB0AJeRAJdjAJcVAACqAAEMAAFgAAGEAOZbAMUVAJjTAAA2AK1LAJ8JAJnRAAA8AJ7FAJqHAAAAAJsNAAAGAJ0XAJvBAACkAJxfAABuAJzjAAD8AAEoAJ2jAAD8AJ6BAJ5fAAEqAAAyAABiAAAEAJ-NAAAGAKYXAKHBAKCHAAAcAKGFAKFRAAG-AAGSAAACAKJfAABuAKRjAKMRAACqAKQFAKPHAACIAAGSAAAEAKXFAKWHAKVRAAAiAAEoAAB-AABcAKqRAKbjAACqAKjFAKiBAKffAAHgAKhHAAAiAAHeAABiAKpfAKoHAKnBAACQAABiAAACAABeAK0BAKzHAKufAACQAKyjAKxFAACIAAAEAAAyAAGSAABiALnXALQRALDBAK6FAAG-AK8HAAAcAK-jAACqALCJALBNAAAUAAFKAACcALFfAABuALHjAACqALPJALOFALLHAAAiALNNAAAUAAFKAABcAACMALSfAABuALcBALVHAAAcALbFALaNALZJAAC6AABOAAFKAAAEALmjALlJALgNAAEUALkHALjFAACIAAAEAAFKAABOAAEoAL_RALqjAACqAL-BAL1FALufAAHgAL0JALxHAAAiALzNAAAUAAFKAACaAL9JAL6HAL5fAACQAABeAL8NAAAUAAFKAACcAABiAMTFAMIjAMDHAACIAMHNAMGJAAEUAABOAAFKAMSJAMRBAMQfAMNNAAEkAMPHAACQAAFKAAAyAABiAABOAAAEAOYHANTFAM0BAMZXAAAcAMlLAMcJAAAAAMeNAAAGAMgjAACIAMkRAMjfAACQAACUAAAUAMnjAACIAMxRAMqTAAGiAMsfAACQAMwJAMvNAAACAABoAACaAMzfAACQAAAyANALAM3JAAAAAM5NAAAGAM7jAACIAM_fAM-XAABuAABiAACKANCjAACIANORANFTAAGiANJfANIXAABuAABiANNJANMNAAACAABoAACMANSfANRXAABuAABiAAEoANxBANWXAAAcANkNANZLAAAGANhjANcJAAEUANgRANfTAADkAACcAAAEANjfAACQAABeANujANtJANoLAAD8ANsRANrTAADkAABoAAAEAABWANwfAACQAABeAOJNAN0LAAAGAOIRAN_TAN4jAADkAN6JAABKAN-fAN9XAABuAABiAABcAOHXAOCfAABuAOGjAOFJAAEUAACcAABcAABiAAAEAOXJAOSjAORRAOOTAADkAOQLAAD8AABoAAAEAOWfAOVXAABuAABiAABcAABWAAAmAPXnAPWTAOdVAAA-AOxNAOoJAOhjAAEUAOjRAAD0AOnFAOmHAAACAAAmAAAEAOqLAAA4AOwRAOvHAOuFAAE-AABqAAAmAAEgAPVHAPGFAO1jAACIAO_BAO4fAACQAO8JAO7LAAC-AAHAAO-RAAE-AAAUAPFLAPCJAAC-APERAAE-AAAUAAHAAPURAPPBAPKfAACQAPOJAPNLAABOAAHAAABWAPTJAPSLAABOAAHAAABWAAAEAAAmAAB0APbTAPaVAAA-AAEMAAB0AcMVAPfTAAA-AUPRAPijAACqAR0FAQXJAPmLAAA8AP4BAPpXAAIaAPrfAAHgAP3ZAPuDAAImAPwPAACoAPyHAAAiAP2nAP1NAAAUAAFKAAC0AAAqAQIDAP7ZAAImAP9PAAAEAQHbAQANAAAUAQCHAAAiAQGfAQFXAABuAAFwAAJEAAB0AQKHAAAiAQWnAQTPAQOZAACoAQSXAQRfAADOAACAAABiAQVNAAAUAAFKAAC0ARLbAQuZAQbPAAAoAQdDAAHkAQnBAQgXAAG-AQiHAAAiAQmNAQlLAAAGAAF4AACEAQtLAQqNAAAGAQsHAAAiAACEAAF4AQ0BAQxXAAG-AQzfAAHgAAAqARENAQ3LAAAGAQ_fAQ6XAABuAQ-DAQ9PAAAEAAF4AABiARDDARCPAAAEAAF4AACAARGHAAAiARKfARJXAABuAAGUAAB-ARvnARWBARPfAAHgARRXAAIaARVZARUPAACoAAAsAAAqARkPARZDAAAEARbZAACoARjXARiLARfNAAA4ARhHAAAiAACEAAB2AABiARuLARnNAAA4ARpHAAAiARtXARsfAADOAAB-AAH-AAF4ARzPARyZAACoAACuAAGOATAbASPLAR4NAAAGAR6JAAA8ASOHASFBAR-XAAAcASEDASBZAAC2ASDfAACQAAAqAABSASNDASIZAAC2ASMfASLXAABuAAFMAABcAABSAAACASnPASSZAAAoAScXASVfAABuASbBASYHAAAcASaDAAEwAABSAABcASmDASlBASgHAAAmASkfASjnAAFOAAFgAAAqAAFMAABSAS7HASyBASrXAAAcASxDASuZAAC2ASwfAACQAAAqAABSAS6fAS1XAABuAS5DAS4ZAAC2AAFMAABSAABcAS_JAS-NAAAUAAF2AAF4AUInATfLATSfATFJAAA8ATHNAAA4ATRHATKBAACQATQDATNZAAC2ATPPAAAmAAB0AABSAAACATUJAAA8ATeDATXNAAA4ATdHATaZAAC2ATcPAAAmAAB0AAACAABSAUHDATyPATpBATkfAAFOATmXAAEwAToZAACoAAAqATrZAACoATxXATwJATvfAADOAABcAAB2AAFMAT-fAT9ZAT2BAAGuAT8JAT5HAAC2AT7NAAAUAAF2AAF4AAB0AUGJAUFXAUEBAUDZAABiAAB0AABcAAAsAAF4AABSAUODAUNHAUMPAAAmAAGOAAFgAABSAZDPAUSZAACoAWADAVPLAUWNAAA4AUyFAUZjAAHwAUhJAUcHAAAmAUebAAHGAUgnAADoAACuAUxnAUqXAUlBAAEwAUnfAADOAUpHAAAmAAB-AUwfAUtBAAFOAUvHAAAmAAGUAAAqAAFCAU0HAAAmAVInAU_XAU4fAADOAU-JAU7jAAD8AU9BAAEwAABcAAACAVDBAVCfAAFOAAAqAVHjAVGJAAD8AAACAAFMAVObAVNjAVMJAAD8AAACAAFgAAAOAVZjAVSFAAHwAVUHAAAmAVYJAVXNAAEUAAEQAABOAV1nAVoXAVdBAAEwAVffAADOAVhHAAAmAVnJAVmFAVlNAABWAAGaAABcAABOAV0fAVrBAAFOAVtHAAAmAVzNAVyFAVxJAABWAABOAAFMAAGWAAAqAV_bAV4HAAAmAV-NAV9FAV8JAABWAABOAAFgAAIEAACuAX2bAW9LAWENAAAGAWeXAWLHAWIBAAAcAWKfAABuAACAAWdnAWOfAABuAWWjAWVBAWSFAACCAWUJAAD8AAACAACAAWcBAWbFAWaJAACkAACEAABSAACAAAC0AWsjAWhJAAD8AWrBAWmHAWlfAACQAAAqAWqFAWpfAABcAAAqAAACAABiAW8FAW1HAWwJAAAAAW0BAWzfAACQAAAqAABiAW7JAW6BAW5fAAEqAAAqAABiAACEAABSAXZXAXEHAXBBAAAcAXDfAABuAACAAXGfAABuAXQjAXPBAXKFAACCAXOJAXNNAAEUAAEQAABOAACAAXYNAXXBAXWFAXVJAAC6AABOAABSAACAAAGQAXnjAXmBAXlfAXeHAACQAXkJAXhNAAEUAXjFAABcAAEQAABOAAAqAABiAX1BAXsHAXrfAACQAAAqAX0NAXzFAXyJAXxfAAEkAAAqAABOAABSAAGQAABiAZCnAZBFAYcHAX7jAACIAYNLAYGfAX_BAACQAYBJAAC-AYDNAAA4AYFXAADOAABiAYMXAYJJAAC-AYLBAABAAACAAAAqAYVfAYQBAACQAYUJAYTXAADOAABiAABOAYbXAYaJAYZBAABAAACAAABOAAAqAYsNAYfLAAA4AYrJAYmfAYjBAAEkAYlXAADOAABiAYqXAYpBAAC6AACAAAAqAABOAZALAY3XAY0BAYxJAADCAYzjAAIcAACEAY2fAADOAACAAY_BAY-fAY7JAAEqAY9jAABcAACEAAAqAABiAAGwAACsAACuAbBbAaOLAZHNAAAGAZRJAZOFAZLHAAAAAZNjAAD8AAAuAZQjAAD8AAAuAZtHAZgBAZVXAAAcAZfjAZYFAACIAZeDAZbZAAC2AZdfAACQAAAqAAAEAAAuAZsjAZjFAACIAZrfAZmXAABuAZqDAZpZAAC2AAF0AAAEAACSAAAuAaNDAaCfAaBnAZyXAABuAZ6ZAZ1BAAGuAZ5FAZ4jAABYAAAuAAACAaABAZ_FAZ-jAABcAAAuAAACAAAaAAIuAaMBAaLjAaKFAaHXAACCAaJZAABYAAAqAAACAAAuAAHmAAGSAbAjAanFAaSHAACIAaWNAaVJAAEUAABOAamnAadXAaaBAACCAacfAABuAAJEAalDAagZAABYAakBAajfAABcAAAqAAFwAAFKAAGoAa_JAaqNAAEUAa-HAa1BAauXAAAcAawfAACQAa0DAazZAAC2AAAqAAAEAa9fAa4XAABuAa8DAa7ZAAC2AAF0AAAEAACSAAEQAABOAAAuAcLnAcKjAblFAbGHAACIAbWJAbJNAAEUAbLLAAD8AbRBAbOXAAIcAbQfAABcAAAsAbVXAbUfAADOAAJEAAFmAbkLAbZNAAA4AbfBAbcXAAIcAbefAABcAAAsAbjXAbifAADOAAHmAAHqAABOAb3JAboNAAEUAbyBAbxDAbwZAbtHAAC2AbvLAAD8AAEQAAB0AAAEAb2XAb1fAADOAACSAAFkAcJLAcCBAb7NAAA4AcBHAb-fAACQAcAXAABAAAAsAAACAcIXAcFNAAA4AcHfAADOAACSAAFkAABOAAAuAAGOAncHAj5nAfwFAcRjAACIAdHJAcULAAC-AcWNAAACAdGTAcrbAcaRAAAOAcqPAcdDAAAIAcjXAcgBAAAcAcifAABuAACAAclZAAB0AcpBAcofAACQAAAqAABiAAAuAc9PAcuDAADAAc2fAcxBAACQAczXAADOAc1ZAADcAABiAc8BAc5XAABAAc7ZAADcAAAqAACAAdDfAdABAACQAdCRAAE-AAAuAdFRAAE-AAAuAABoAebbAdgTAdLRAAAOAdfPAdODAAAIAdUXAdRBAAAcAdTfAABuAACAAdeNAdXLAAAGAdZZAAB0AddBAdcfAACQAAAqAABiAAAUAAAuAeALAdjNAAAGAdxfAdmXAABuAdoBAACQAdwPAdvRAdsZAAAkAduDAAAEAABiAAAUAAEOAd_PAd2ZAd1RAAAkAAAUAd-XAd5BAAAcAd9DAd8RAAAEAAAUAACAAAAqAAEOAeOfAeDXAABuAeFBAACQAeNPAeMRAeJZAAAkAeLDAAAEAABiAABOAAF4AeaPAeZRAeSZAAAkAeYXAeVBAAAcAeXDAAAEAACAAAAqAABOAAF4AfBfAeeBAACQAeuLAehNAAA4AetPAemTAelRAAE-AAAUAeqDAepRAAAEAAAUAesXAADOAAHOAAEOAe8PAezTAeyZAADcAAB2Ae7NAe4DAe3RAAAEAABOAe6XAADOAAHKAABoAfATAe_RAAE-AAAuAAF4AfjPAfOTAfFDAADAAfLLAfINAAA4AfKRAAE-AAAUAfNZAADcAAB2AfaLAfRNAAA4AfZXAfUBAABAAfYDAfXRAAAEAAAUAACAAACWAfiXAfhZAfeBAABAAfgDAAC2AACAAAB2AACYAfnLAfmNAAA4AAEOAfvXAfuZAfrBAABAAftDAAC2AACAAAB2AACYAhoNAfzLAAA4AglfAf2BAACQAf4XAADOAgAJAf7jAAEUAf_DAf-ZAAC2AAFMAABSAgSDAgDZAAC2AgLPAgGTAADAAgKRAgJjAAG8AAFMAABOAgRRAgQTAgPjAADkAAFMAAFyAAF0AgkZAgdPAgcbAgXTAAB0AgbRAgajAACeAABSAABOAACkAgjRAgiTAghjAADkAABSAACcAAAEAABiAhVjAgoJAAEUAhADAg1PAgsTAADAAguZAAC2Ag0XAgxBAABAAgzRAAG8AABOAAAqAg3ZAAC2Ag_XAg6BAABAAg-RAg9TAADkAAG0AACSAAAqAhUBAhDXAABAAhTbAhMRAhHTAADkAhLPAhKZAACeAAAqAACcAhSPAhRTAhQZAAB0AAAqAABOAAAEAADMAACAAhnDAhgPAhZTAADAAhbZAAC2AhfXAheBAABAAABcAAAqAhiZAAC2AhmXAhlBAABAAABcAAAqAABSAikfAhrBAACQAhtXAADOAiLDAhwZAAC2AiAPAhzTAADAAh5JAh4jAh3LAAD8AABoAAFMAh_bAh-RAh9jAAG8AAFMAAAUAACiAiKJAiJjAiELAAD8AiITAiHRAADkAAF0AABoAAFMAAHWAiZPAiYZAiPTAADcAiXjAiSRAAIyAiWJAiVLAAD8AABoAAAUAABSAABiAijJAiiRAihjAieLAAD8AigTAADkAABoAABSAAAEAABWAjIPAi3DAioTAADAAiqZAAC2Ai2XAitBAABAAi1jAi0LAixJAAD8AizRAAG8AAAUAABoAABcAAAqAjHjAjCZAi7RAAIyAi9TAADcAjBJAjALAAD8AABoAAAUAjGXAjFBAABAAACAAAAqAABSAjuBAjLXAABAAjnjAjebAjZJAjQLAAD8AjYTAjTRAADkAjXDAjWZAAC2AAAqAAAEAABoAjdDAjcZAAC2AAAqAABWAjmLAjlTAjiJAAD8AjkRAADkAAAUAAAsAAIoAjtJAjsZAjrDAAC2AABSAAAqAAEOAj4JAj3jAj2RAjzLAAD8Aj1TAADkAABoAACSAABcAAHYAnBbAlqNAkpFAj-JAAACAkAjAACIAkoPAkTTAkEDAAAIAkGZAAB0AkOBAkJXAAAcAkLLAAAGAkNRAAGiAAE0AkQLAAAGAkSRAAGiAAE0AkVLAAAGAknRAkeBAkZXAAAcAkbZAAAkAkdfAACQAAAqAkgDAAAEAkiZAAAkAkmXAklfAABuAACAAABiAABOAAEeAlpPAlQDAktTAAAIAk9BAkwLAAAGAkyXAAAcAk4RAk1ZAAC2Ak3fAACQAAAqAk6ZAAC2Ak8fAACQAAAqAlFjAlAJAAEUAlCLAAAGAlERAAG8AABOAlHLAAAGAlPRAlKZAAC2AlOXAlNfAABuAABcAAFMAAE0AlojAlTLAAAGAlnRAlWTAADkAlgBAlZXAAAcAlbJAAEUAldZAACeAlffAACQAAAqAliZAACeAlmXAllfAABuAACAAABiAAFUAABSAAEeAnAPAmTDAluTAAAIAmAjAlxFAACIAlzRAAG8Al7BAl2XAAAcAl6JAl5LAAD8AABoAAAUAl_JAl-LAAD8AABoAAAUAmSRAmDFAAAEAmLBAmGXAAAcAmIZAAC2AmKfAACQAAAqAmRfAmOZAAC2AmQXAABuAAFMAABcAAE0AmrFAmWjAACIAmqRAmhBAmaXAAAcAmcTAAGiAmgJAmfLAAAAAABoAAFCAmjZAAAkAmpJAmmLAAAAAmoTAAGiAABoAAFCAAE0Am_jAm-RAmvTAADkAm3BAmyXAAAcAm2JAm1LAAD8AABoAAGqAm9fAm6XAABuAm8ZAACeAABiAACAAAFUAABSAAEeAnbPAnaTAnFDAADAAnXFAnIjAACIAnSJAnPBAnMLAAC-AnONAAACAAAKAnRZAADcAACuAnWLAnVNAAA4AAFCAAFAAnZZAADcAACuAAASAAEeAxunAsbNAo-jAnhJAAEUAnjLAAA4AoRTAnmRAADkAn4PAn3FAnqDAAFsAnwXAntfAADOAnvBAAIcAACAAnyZAADcAn2BAn1fAABcAAAqAABiAAAiAoQFAn_XAn8BAAIcAn-fAADOAAFaAoJBAoCfAABcAoIZAoHDAoGbAABYAAIqAAAmAAAqAoPDAoOZAoNbAABYAAIsAAAWAAAmAAAiAo9FAoeXAoVBAAIcAoXfAADOAodPAocRAobDAAAEAACAAABOAAFaAoybAonZAoiDAABYAomPAolRAACeAABOAAAmAorBAoqfAABcAAAqAoxDAowPAovRAAAEAABOAAAWAABiAo8BAo1fAABcAo7PAo6DAo5RAAAEAABOAAIOAAAsAAIMAACmApALAAA4AqmfApxJApeFApFBAAEkApXRApITAAD0ApKXAADOApQDApNZAADWApPPAAAEAAAWApWPApVZApUbAAAgAAIMAABiAAAmApZXAADOApdDApcZAADWAAGIAAEiApwRAphTAAD0ApvDApkXAADOApoBApnPAAIIAADwApuZAptPApsbAAAgAAIMAADwAAFMAABSAAAiAqPPAqGTAp1XAADOAp3ZAADcAp_BAp6DAAGKAp-FAp9RAAGCAAEiAABSAqFDAqEFAqDRAAAEAAGIAAFMAABiAqODAqJXAADOAqNFAqMRAAAEAABOAACmAACGAqlDAqSXAADOAqaBAqZTAqYRAqXFAAGCAADwAAAuAAF4AqkFAqjbAqiRAqhTAqgZAACsAAAWAAF4AAAuAAIAAADwAAAmAr2PArFTAq8RAqrJAAD0AqtZAADcAq7XAq0DAqxBAADEAqzFAAAEAABcAq6FAq5BAq4bAAFkAAB2AACAAABSAAAqArEDAq_ZAADcArDBArCXAADEAAAqAACwAAEiArnDArUFArRJArKZAADWArQXArNBAAC6ArPRAAAEAACwAAAqArTRAAAEAABOArmBArlJAreXArdRAraZAABiArcbAAIUAAISAAAiArkbArjRAriZAAAgAAAqAAAiAAIKAACmAABcAr1FAr0JArzBArsXAAC6AryRArxZArwbAAAgAAIOAAAqAAEiAACAAACGAABSAsaRAsNTAr6JAAD0AsMBAsLFAsEXAsDDAsAZAABiAsCbAAFkAAB2AAAmAsKZAsJDAsIbAACsAACYAAAmAAAqAADwAAFaAsZJAsYFAsXDAsSZAADWAsWXAsVBAAC6AAFaAAAqAAAmAADwAAF4AAAuAuVjAtkPAtFRAsgTAADkAsiZAAIyAswXAslfAADOAsrFAsoBAAIcAsqDAAAEAACAAsvJAsuLAAD8AABoAAACAs4DAs3LAs0JAAD8As2FAAAEAAACAABoAtEbAtDLAs8JAAD8AtCBAtBFAtAfAABcAAAqAAACAABiAABoAAByAtjFAtUXAtJBAAIcAtLfAADOAtTDAtOTAAFsAtSJAtRLAAD8AABoAAAUAACAAteTAtXDAAFsAtZZAADcAtdBAtcfAABcAAAqAABiAtiLAthJAAD8AAAUAABoAAAiAuMFAtrXAtofAADOAtqBAAIcAAFaAt9BAtufAABcAt0bAtzDAtyZAABYAAAqAAAmAt8LAt7TAt4JAAD8At6RAADkAAAUAAAsAAIoAuDbAuCDAuBZAABYAAAWAAAmAuLLAuKTAuHJAAD8AuJRAADkAAAUAAIMAAFmAuUJAuPLAAD8AuTTAuSRAADkAAAiAABoAAACAwzPAv0DAvHfAuaXAADOAusBAudTAAGKAulFAukLAuhJAAEqAujRAAAEAAAUAABoAurJAuqLAupRAAIGAAAiAABoAAACAu4FAuvRAAAEAu3JAu2ZAuzLAAGgAu1TAADcAABoAAGIAAAUAu8TAu7ZAADcAAFMAvGJAvFRAvEbAvDLAvCZAAEgAAFMAABoAAIMAAAiAAACAvvBAvOTAvLXAADEAvNZAADcAAAqAvaFAvXJAvWLAvTXAADCAvVZAAGgAAAqAABoAvZRAAAEAAAUAvuJAvlXAvkLAvjRAvgZAABiAvibAAIQAAISAAAiAABoAvtbAvsLAvrRAvqZAAEgAAAqAAAiAABoAAIKAAACAvzFAvyRAAAEAACwAABcAwyJAwxRAwUfAv5XAADOAwBTAv8ZAADcAwABAv_FAAGCAABSAABiAwLZAwKLAwJFAwGBAAEqAwIbAAEgAAIMAABSAABoAwTbAwSBAwRFAwQLAAEqAABoAABSAABiAAByAwiZAwXTAADcAwhBAwgFAwfLAwcXAADCAwebAAEgAAIOAABoAABSAACAAwwXAwvFAwoLAwnBAADCAACAAwuTAwtBAwsbAAFkAAGwAACAAABoAABSAAAqAAEiAACEAxtJAxsFAxPfAw4XAADOAxODAxFZAw8LAAGgAw-BAAGuAxETAxDRAxCbAACsAAFmAAAuAABoAxNBAxILAAEqAxMTAxLRAAGCAAAuAABoAAAWAAAmAxrBAxqDAxXLAxUXAADCAxWZAAGgAAAqAxhXAxaZAABiAxgTAxfRAxebAAFkAAHAAAAuAABoAxpbAxoRAxnTAxmZAACsAAAqAABoAAAuAAIoAAAmAAFaAADwAAEOAygbAyfPAyYjAyDRAx0TAADkAx6JAx3LAAD8Ax5NAAEUAABoAx-FAx9DAAAEAAC0AyCNAyBLAAAGAACmAAACAyXFAyWDAyHZAABYAyPJAyKLAAD8AyMTAAFsAyONAAEUAABoAyRTAAFsAyVLAyUNAAAGAAAUAABOAAC0AAAiAyeFAydDAycRAAAEAAE0AAC0AAFgAAEeAyuPAytDAysTAynFAymZAADcAACuAyrjAyqRAADkAAAiAAFgAAASAAC0AAEeBP1bBFgnA1RZA0MPAy1VAAAoAzlHAy4DAAC2Ay6hAACuAzARAy9FAAAkAy_jAAFiAABSAzWBAzDXAAAcAzPJAzMFAzHLAAAAAzJNAAACAzLTAAB0AABoAzOTAAB0AAHyAzRTAAB0AzVLAzUNAAAGAAAUAABOAziFAzdLAzaJAAAAAzcNAAAGAAAUAzfjAAFgAzhTAAB0AADkAzkTAAB0AAHyAznhAACuAz9RAzqjAAFiAzwNAztJAAAgAzvLAAAGAAD8Az4DAzzTAAB0Az3JAz2LAAEgAABoAAHaAz8JAz7LAAEgAAI6AACEAz_TAAB0A0LDA0KFA0HJA0ENAABEA0GjAAFeAADkA0JjAAFeAADkAAAiAAJAA0OhAACuA02DA0RHAAC2A0nFA0eRA0VVAAHkA0bNA0YJAABEA0aTAACsAADiA0dTAACsAADiA0kJA0hNAABEA0jjAAFeAAAuA0mjAAFeAAAuA01TA0qVAAASA0wNA0vRA0ujAAFWAADwAAAiA00jA0zRAAFWAAAiAADwAADiA1QTA1HRA06VAAASA1GHA09FAAAOA1DNA1AJAAAQA1CLAAAGAADmA1FjAAFWAABSAAAmA1JVAAASA1PHA1OFA1NjAAFgAAAuAAAEAAAmAADiA7hXA36BA1VHAAAcA2NFA1YjAAFcA1eVA1bRAAG-A1dTAAASAADkA10hA1hDAACyA1rJA1kNAAC6A1oTA1nPAAGOAAAmA1qLAACkAABoA1vTA1uPAAGOAAAmA1zNA1yLAAAGAAD8AAHaA16NA13JAAC6A15LAAAGAAD8A2ITA2DPA1-DAAC8A2CJA2BLAACkAAI6AACEA2HJA2GLAACkAAI4AAEOA2MJA2LLAACkAABoAAHaA23TA2QVAAASA2iNA2hRA2UJAAAQA2WLAAAGA2eDA2ZfAADKA2bhAACyA2djAAFWAAD8A2gjAAFWAAD8AAAiA2sDA2lhAACyA2nPAAC8A2rjA2qRAAFWAAAiAADwA22JA21RA2wjAAFWA20hA2zPAAGOAAAmAABSAAAiAAACA3TDA26hAACyA3ILA29NAAAGA3HJA3AfAADKA3GPA3DRAAIQA3FVAAEwAAAiAADiAAACA3SPA3LVAAEwA3RJA3QNA3PRAAIUAAAiAABoAACmAADiA3hLA3WNAAAGA3gJA3ZjAAFAA3fhA3ePA3dRAAIwAADkAAFsAABSAAACA3zhA3sPA3lVAAEeA3rJA3qNA3pRAAIuAAAiAABoAACmA3yJA3xNA3wjAAFCAAFsAAFKAACcA35jA34JA33NAAFCAAI6AADmAABSA38fAADKA5eTA4nLA4ANAAAGA4CVAAASA4cHA4JFA4GJAAAAA4IRAAAOAAAUA4TDA4MPAAAIA4OhAAC0A4SJA4RRAABOAACSAAHYA4bjA4WJAAFAA4aPA4ZRAAFWAAAUAABWAABcA4iJA4fjAAFAA4hRAABOAACwA4mjA4lRAAFWAAAUAAB-A4pVAAASA5RHA48FA4tRAAAOA4zPA4wDAAAIA4yhAAGOAACAA41jAAFgA47JA46hA45DAAC0AAEoAAAuAAD8A5QJA5HDA5APAAAIA5ChAAC0A5GRA5FNAAAQAAI4AACSA5PjA5KRAAFWA5OPA5NhAAGOAACAAAAEAABcAAEqA5ZJA5YNA5VRAAAQA5XjAAFCAACwAAGAA5dRA5cjAAFWAAD8AAI8A6YLA59jA5iJAAFAA5kNAAAGA54VA5vhA5sFA5pDAABSA5rPAAEeAAGKA5uRAAE0AAGCA53PA50FA5zDAAFSAACAA52RAAE0AAGCAADiA58FA57HAAFgAAH6AAHQA6XFA6ANAAAGA6IHA6DJAAAAA6HVA6GRAAAiAADkAAHaA6WVA6PPA6OJA6NRAAE2AADkAAB-A6VDA6URA6TJAAE2AAB-AADkAAGKAAH6AABcA7CjA6thA6kFA6dHAAFgA6jVA6gPAAEeA6iDAABSAAGKAAH6A6sRA6nVAAE0A6rJA6qNAAFCAABoAAEqAAGCA7BPA62FA6xHAAFgA61VA60DAAFSAACAAAH6A7AJA65NAAFCA6_HA6-DA69VAAAmAABoAACAAAGAAAEqAADiA7gJA7fRA7SNA7RFA7MDA7JPAAAEA7LhAAGqAADiA7OVAAAUA7QHAAACAAH6AABcA7eHA7ZDA7YVA7XFAAAiAABcAABoA7dFA7cVAAAiAABoAABcAAGAAADkAAD8A_5TA7kVAAASA9kHA8XFA7oRAAAOA7-PA7rDAAAIA73JA7uLAAAAA7wjAAFgA72BA7zfAAFGA71hAAGOAAAqAABiA75hAAGOA79BA78fAAFGAAAqAABiA8MJA8BLAAAAA8DjAAFgA8LfA8KhA8HBAAFGA8JDAAC0AABiAAAuAAAyA8OjAAFgA8WfA8VhA8SBAAFGA8UDAAC0AABiAAAuAAAyA89DA8aPAAAIA8chAAC0A8uNA8nRA8gJAAAQA8iLAAAGA8mBA8lfAAFGAAAqAAHSA8pLAAAGA8tBA8sfAAFGAAAqAAF0A84JA83fA8yBAAFGA82RA81LAABOAAI4AAF0AAAqA88BA87fAAFGAAAqAAHWA9bjA9MJA9BNAAFCA9DRAAFWA9LPA9GhAAGOA9KBA9JfAAFGAAAqAABiAAAEA9ULA9PNAAAGA9TPA9SRAAFWAAAUAABWA9ahA9XPAAGOA9ZRAAFWAAAEAADmA9jhA9ePAAGOA9ifA9hBAAFGAABiAABeAABSA-YNA9tRA9oJAAAQA9qLAAAGA9sjAAFWAAD8A-DPA9wLAAAGA9yhAAGOA98jA97FA92DAAFYA96fA95BAABcAABiAAAqAAAiA-CDA-BBA-AfAAGMAAAqAAGIAAEiA-PjA-GLAAAGA-OBA-NFA-KJAAFCA-MfAABcAAECAAAiAAAWA-XfA-WhA-VBA-UDAACAAAAmAAAWAAAuAAAyA_GPA-njA-cRAAFWA-mJA-fhAAGOA-jDA-iFAAFYAAAiA-lLAAFAAAI6AAAUA-phAAGOA-7DA-0BA-vFA-ufAAGMAAAqA-zJA-yfAAGMAAAqAAACA-6FA-5JA-4RAAAEAAGIAAGUAAFMA_FJA_EBA_DFA_CRA_BLAABOAAI6AAEiAABSAABiAACEA_sJA_TjA_KLAAFAA_SBA_RhA_QDA_PfAACAAAH4AAAmAAI4AAAWA_jfA_ahA_ZBA_YDAACAAAAmAAAWA_iFA_hDA_gRA_fLAABOAAI4AAAuAAAmAADwA_rBA_qFA_pRA_oLAABOAAH4AAAyAAH0AAAWA_4RA_vjAAFWA_3fA_2hA_1BA_0DAACAAAAmAAAWAAEOAACUAAAUBCvLBBUjA_9JAAFAA__NAAAGBAnFBAaPBALVBAEDAAFSBAGhAAEeBAKfBAJBAABcAABiAAAqBAPDBAORAAAEAAAUBAZBBASfAABcBAUHAAFgBAYRBAXhAAAuAAAqAAAUAABiBAcHAAFgBAmfBAfBAABcBAlDBAkRBAjVAAE0AAAWAAAaAABiAADgBA9VBAqRAAE0BA0PBAvDBAuHAAAmAAACBAzfBAyhAAEeAAHyAADuBA8DBA7BBA6fBA5HAAFGAAACAADgAAF0AAAEBBNBBBGDBBFHBBCfAAFGBBEhAAC0AAAqAAACBBMRBBLPBBKhAAAuAADsAABWAAAUBBTPBBShBBRRAAAuAAAUAAHUAAHWBCMPBBXNAAAGBBxDBBkVBBbhAAEeBBfFBBeRAAAEAADkBBjBBBifAAFOAAAqAAFMBBwJBBvRBBoFAAAEBBqhAAIwBBuBBBtfAAI2AAAqAAFMAADkAAHaBB5hBB4RBB1JAAIwBB3VAAEeAAHaAADkBCLFBCEHBB9JAAAABCDBBCCRBCBVAAAiAAHaAADkAABiBCKJBCJVBCIRAAE2AADkAAJAAACEAABSBCufBCthBCQNAAAGBCeDBCTHAAC0BCdRBCaVBCXFAAFUBCZJAAE2AAACBCcBAACAAAAWAADkBCsFBClHBCiJAAAABCkBAAFGAABiBCrJBCqVBCpRAAE2AADkAAAmAAHiAAFsAADiAADgBElPBD8jBDHhBC0VAAEeBC2RAAAuBC8FBC7JBC6NAAFCAABoAABOBDGHBDFJBDADAAC0BDEBBDDNAAFCAABoAABiAABOAAAiBDbFBDUDBDLVAAFSBDTfBDSNBDPJAAFCBDRRAAAEAABOAABoAAAqBDWHAAFgBDafBDZBAABcAABiAAAqBDtJBDsfBDfNAAFCBDrVBDoDBDjBAAFOBDlHAAAmBDnRAAE0AAEQBDqRAAE0AAHyAABoAAAqBD7DBD0VBDzBBDyfAAFOAAAqAAHSBD6BBD5HBD4fAAFGAAAqAACmAAHSAADmBEkJBEjRBEQDBEJNBEChAAIuBEEFAAAEBEIBBEHfAAI0AAAqAAFMBEPVBEMFAAAEBEOHAAAmAAFqAABoBEWhBETNAAIuBEVVAAEeAABoBEiFBEhBBEcHBEbfAAFGAAAqBEgNBEfVAAAUAAJAAAI6AABiAABSAADkAAD8BFffBFehBE_DBEqHAAC0BE0FBEtBAACABEzNBEwJAAGqBEyjAABSAAD8AAFwBE2BAACABE-JBE9NBE8RBE7VAAAUAAAWAAF0AAFwAAFyBFRFBFIHBFDjAAFgBFHJBFGBAAFGAABiAAD8BFQNBFPBBFMJAAGyBFOjAABcAAD8AABiAAFKBFdJBFcRBFXNBFWjAAFCAAFsBFbHBFaBAAFGAABiAAFKAAAEAACcAADiAADgBLwVBFjTAAA2BJVRBHOPBFnZAAAoBGjHBGCXBFrBAAAcBFtFAAAiBFzJBFwNAAAUBFyLAAE2AAA6BF9fBF2hAABGBF4DAAAmBF8NBF7LAAAGAADmAAGcBGBNBGALAAAGAAEqAAGyBGEDAAAmBGGFAAAiBGWhBGJjAAAuBGRJBGQBBGNNAAAUBGPLAAE2AAA6AABiBGVfBGUBAAFaAABiAABeBGeJBGdBBGcfBGbjAACwAABSAAAqAABiBGiLBGhNAAAGAAGcAADmBGpJBGmNAAAUBGoLAAE2AAA6BHDFBG4BBGtXAAG-BG1hBGwjAAAuBG0NBGzLAAAGAAD8AAFCBG3DAAAEAAC0BG6DAAAEBHChBG9jAAAuBHBNBHALAAAGAAD8AAFCAAC0BHNjBHGhAAAuBHMDBHLLBHKNAAAGAAACAAFQAAC0AAFgBIsFBHRHAAAiBHxDBHUZAAHkBHcXBHXBAAG-BHbfBHahAAEYAADiAAFGBHwfBHnLBHmhBHhJAAE2BHjjAABSBHlNAAAGAAFCAADiBHvNBHuhBHrjAABSBHtJAAAUAAD8AADiAAA6AADgBIrhBIOBBH1XAAG-BIBNBH4JAAAUBH-jBH7ZAAEuBH9fAABcAADgBIALAAAGAAD8BIJjBIILBIFZAAEuBIHfAABcAADgAAA6BINJBIMLAAE2AAA6AAFCBIqfBIfNBISJAAAUBIYZBIVjAAEuBIXLAAAGAAD8BIaLAAAGBIeXBIdjAABCAAD8AABiBIpLBImjBIjZAAEuBIlXAABCAABiBIoJAAE2AAFCAAA6AAFGAAC0BJAJBI3jBI2hBIxZAAEuBIzLAAE2BI1NAAAUAAA6AADiBI_HBI-DBI7LAAE2BI9NAAAUAAA6AAFsAAFgBJMLBJDNAAAGBJLDBJKHBJJjBJIhAAEiAADiAAFCAAACAADeBJUhBJTjBJSHBJRDAAEiAACcAAFQAAD8AADiBKjPBKEHBJZZAAAoBJ_JBJuXBJdBAAAcBJtjBJmFBJhhAADwBJjLAAAABJlNAAACAAA6BJsfBJphAABGBJrDAAAmAAHyAAGCAADkBJwDAAAmBJ2FBJzNAAACBJ1LAAAAAAA6BJ-fBJ9jBJ8BBJ7hAAFaAAHyAABiAADkAADuBKDLBKCNAAAGAAD0AABOBKUNBKTFBKIZAAAoBKQJBKLDAABWBKPhBKOjAAEOAADkAAC0BKSLAAAGAABOAAE-BKiLBKhJBKgFBKZZAAAoBKbDAAHGBKfhBKejAAE8AADkAAC0AAE-AAD0AAA6BLrJBLWFBK9NBK8jBK7hBKqZAAE6BKyXBKtfAAEGBKvBAAC6BKxHAAACAAFGBK0HAAACBK6fBK3BAABcBK5DAABSAABiAADgAADiAADkBLVLBLUjBLThBLCHAAAABLMfBLFXAACYBLHDAABSBLJBAABcBLLZAAB2AABiBLSBBLPXAACkBLRZAAB2AADgAAFGAADiAADkAAA6BLqjBLphBLoHBLnDBLcZAAC2BLiBBLfXAAAcBLhfAACAAADgBLmXBLlfAAEaAAGCAAF0AAAEAAE-AADiAADkBLvLBLuNAAAGAAD0AABOBP0TBN_HBM8NBMTJBL2FAAACBMAPBL5RAABKBL_jBL8hAAHuBL-DAAAIAAFUAAE0BMQjBMPhBMEZAAE6BMGRAABKBMMBBMJXAAAcBMLDAACEAAAEBMODAACEAAAEAAEeBMSRAABKAAE0BMVLAAAGBM7RBMYFAAGiBMsDBMlBBMcXAAAcBMePAAAIBMkhBMhZAAC2BMjfAACAAAGkAAEeBMrjBMoPAAAIBMqhAAJOAAEeAAD8BM6PBM5hBM0XBMxfAAAsBMzBAAAcAAEqBM2ZAAB0BM4jAAAuAAD8AADmAADoAAD-BNePBNLRBNAFAAGiBNCDAAAIBNGJBNFLAABOAAA6BNKhBNJjAAAuAAFCAAGcBNdJBNODAAAIBNcjBNbLBNShAAF4BNYBBNVXAAAcBNXFAAAAAAFUBNaFAAAAAAFUAAA6AAE0AAAUBNsJBNrLBNiFAAAABNkRAABOBNqjBNphBNoDAAFEAAAEAAEeAAE0AAA6BN-RBNvFAAGiBN9DBN8hBN3BBN0XAAAcBN2jAAJOAAFCBN7fBN6jAAJOAAFCAAGyAAEeAABWAAAUBO_JBOYPBOHRBOENAABKBOGLAABOAAA6BOXjBOOhBOLNAAHuBONLAAF4AAA6BOWDBOVFBOSNAADaBOULAACcAAA6AAAiAAC0AAE0BO-hBO1FBO0DBOhZBOeNAABEBOgLAABqAAA6BOrfBOoXBOlNAADUBOnLAADMAAA6BOqBAACAAAAWBOzBBOyXBOvLAACkBOxNAAC6AAA6AAGkAAFGAAAmBO9jBO8RBO5NAABKBO7LAABOAAA6AAAiAAFgAAEeBPhNBPCLAAAGBPgFBPfRBPMPBPHDAAAEBPLhBPKjAAAuAAD8AAC0BPeDBPVBBPUjBPRXAAFkBPThAABSAAEeAAD8BPdfBPcjBPZXAAAwBPbZAACsAAAWAAD8AAFGAAAmAAD-AAFQBPzFBPyRBPrPBPqjBPnDAAAEBPphAAAuAAC0AAFCBPxhBPwjBPvDAABSAAAmAAFCAAEeAAAUAAACAADQBZ3nBUyhBP5ZAAGsBR1DBRGPBP9VAAEeBP_HAAC0BQvFBQCjAABSBQcfBQRJBQGNAAGqBQIBAACABQOTBQLLAACcBQNXAADOAAFmBQQXAADOAAIMBQTRAAAEBQbTBQWBAACABQaLBQZNAAGoAAAUAAD8AADkBQmJBQfRAAAEBQlTBQkBBQjXAAC4AABuAACwAADkBQoRAAAEBQuTBQtBBQsXAAC4AABuAACwAADkBQ5BBQ4RBQzfAACABQ1jAAAuBQ3XAAC4AABuAAAiBRBfBQ8XAADOBRARBQ_jAAAuAACCAAAiBRFjBRERAAAuAAAiAABcBReXBRJfAADOBRLBAAC4BRVjBROHAAC0BRUVBRRFAABSBRTRAAE0AAF-AAH2BRdRBRYHAAC0BRcVBRbFAAFUAABcAAH2AACeBR0fBRhBAACABRrFBRkHAAC0BRqVBRnRAAFUBRpjAABSAACeAAAWBRzRBRuHAAC0BRyVBRxjAAE0AACCAAAWAAF0AABuBTnPBSujBSXfBR6VAAEeBSAFBR9BAABcBR_XAADOAABiBSKNBSDJAAFCBSJLBSGTAAGoBSIRAAAuAACsAABqBSMRAAAuBSWHBSVTBSQBAAFGBSUJBSTLAAF4AAHIAAAUAACsAAAiBSZVAAEeBStBBSeFBSdXAAIcAABuBSgRAAAuBSsTBSnJBSkLAAF4BSmNAAFCAAHIBSrLBSqNAAGoAAAUAABqAACsAAHMBTIfBTHFBTEBBSzHAAFGBS1VAAEeBS9JBS4NAAGyBS8TBS7LAAG0AAGwAAByBTDNBTCTBTBLAAGoAAD8AAByAAH8BTGXAADOAABiAABYBTmFBTlXBTkBBTZJBTONAAC6BTQVAAEeBTWTBTTLAAG2BTVHAABAAAGwBTYHAABAAAByBTbVAAEeBTdHAABABTjNBTiTBThLAAGoAAD8AAByAAH8AAHMAABuAABYBURXBT2jBTrfAADOBT1BBTuFAAIcBT0RBTxVAAE0BTzHAABAAAAmAAAEAAHMBUQFBT9HBT6BAABABT8fAADOAAHMBUPTBUAfAADOBUOBBUHJBUGVBUFRAAIaAACeAAAmBUNNBUMLBULVAABoAAAmAAD8AAH8AAHMAAB0AABYBUxfBUwBBUnFBUWHAAFGBUYjAABcBUeNBUdRBUcVAAIYAAAmAACeBUmTBUlJBUkLBUjRAABOAACeAAGwAAH8AAB0BUvRBUujBUrHAAFGBUtVAAE0AAAmAABYAAAEAABiAABuBXajBV_fBU2XAADOBVKBBVJZBU6DAAGuBU8HAAFGBU-FAABcBVEPBVBRAAIyBVDVAACoAAAiBVIRBVHVAAE0AAAmAAAEAABaBV-ZBVlPBVkDBVPVAACoBVRHAAC2BVTRAAIyBVdJBVWNAAFCBVcTBVbFBVaLAACcAAFmAAAiAAIMBVjTBViLBVhNAAGmAAAUAAIsAAIMAADGBV9DBVoHAAC2BV8VBVrRAAE0BV1JBV0FBVvNAADWBVzLBVyTAAA0AADiAAFmAAB6BV7LBV6NBV5TAABoAADiAAHoAAEAAAI-AADGAABaBXZXBWWBBWVZBWEFAAIcBWGDAABiBWOPBWJHAABABWLRAAIyBWNVAACoAAAiBWURBWRVAAE0BWTHAABAAAAmAAAEAABaBXYDBW9PBWeVBWbFAAFSBWdZAACoAABaBWiHBWhZAAC2AABaBWoRBWnTBWmZAAIyAABaAAH6BWyJBWrNAAFCBWxTBWwFBWvLAACcAAGAAAAiAAH6BW8LBW7FBW6NBW5TBW4ZAAGmAABaAAH6AAAUAAAiAAI8BXXZBXAHAAC2BXWVBXDRAAE0BXNJBXGNAAFCBXMTBXLFBXKLAAA0AAGAAACSAADiBXVLBXUFBXTNBXSTAABoAADiAAHmAACSAAEAAAFaAABaAACAAABuBZ2ZBYjDBYGPBXjBBXgXAABiBXifAAGuAABuBX_FBXmVAACoBXoHAAC2BX6TBXxLBXsRAAAEBXuJAACcBXwNAAGmAAAUBX5JBX0NAADWBX4fBX3XAADOAAFmAAGAAAD8BX-fBX9RAAAEAADkAAH6BYBHAAC2BYFfBYEXAADOAACCAABcBYMBBYJXAABiBYLfAAGuAABuBYafBYZRBYUVBYRFAAImBYTXAADOAACCBYWHAAC2BYYXAADOAAI-AAAuBYiFBYdHAAC2BYhVBYgRAAImAAAuAAFaAABcBZLPBZGBBYrHBYoXAABABYqfAAFGAABuBZFFBYuVAACoBZETBY_JBY2XBYzLAAFyBY1NAAC6AAI6BY6LBY5RAABOAAEiBY-NBY9fAAGyAABuAAI6BZDNBZCLAAGmAAD8AACEAAJAAABSBZKXBZJfAADOAACAAADGBZ1TBZwBBZvFBZgHBZXJBZSNAAACBZUXAABABZWfAAFGAABuBZfRBZaVAAAiBZeLBZdNAAEQAAEOAAD8AAAuBZuVBZtRBZoJBZlNAAAUBZnLAABOAAI6BZsLBZrNAABoAACEAAD8AAAuAAAmAABSBZ0fBZzXAADOAADGAACAAADiAABaBqbTBjmZBgbLBdYXBbdVBauHBZ_PAACoBaRFBaCJAACmBaERAAAiBaOhBaHjAAIeBaJBAABABaLDAAC2BaNNAABoAAFCBaQNAABoAAIuBaljBaafBaVJAAIkBaXRAABCBaZDAAC2AAAEBaghBadRAAEyBafDAAC2AAAEBaiDAAC2BakBAABAAACABanDAAC2BathBaqBAABABasfAAAqAABcAABSBbGJBa7FBayBAAIWBa0DAAA0Ba6fBa3jAAIkBa5hAAAqAAC0AAFGBbFjBa-fAAIkBbAhAAF8BbEBBbDDAABiAAC0AAFGAAFgBbINAABoBbcFBbRDBbMBAABiBbQfBbPjAABeAAFCAAFGBbbhBbUfAAAqBbaBBbXRAAIaBbZPAACoAAGSAAFGAAC0AAACBcjHBb0NBbhPAAGmBbzhBbqjBblfAAAqBbnDAAC2BbpBAABAAAFOBbsDAAC2BbyFBbvBAABABbxRAAEQAAE0AAFSAAEeBb2DAAC2BcMhBcDjBb6fAAAqBb8BAABABcCPBb_JAAF4BcBFAAIeAAGyAAFOBcFBAABABcHfAAAqBcLJBcKRAABOAAE0AAFCBcaJBcPRAABOBcZFBcSBAABABcYPBcXfBcWjAABIAAE0AACAAAEeAAFUBciFBchjBceBAABABcgfAABIAACAAAFCAAGcBdHjBcyhBcnfAAAqBcrFBcqBAAFMAAFGBcxRBcuJAABOBcwNAAJKAAACAAAiBdGDBdFPBc-FBc3JAACcBc5RAAAEBc7BAABiBc9NAAGmAAAUBdERBdBfAAAyBdDBAABiAAFGAAAiAAEeAAC0BdXFBdWRBdPPBdMJAABOBdONAAGmAAFCBdVDBdSJAABOBdUNAAESAAFCAAAmAAE0AAFgBgafBfBhBecjBd_HBdoNBdfJAAJMBdhRAAJKBdjPAAGmBdlFAAIeBdnDAAC2AAAEBdyVBdrDAAC2BdtFAAIeBdvPAACoBdxRAAEyAAAEBd0FAAIeBd8RBd3DAAC2Bd5JAABOBd7PAAAuAABWBd-BAAGYAAJGBeJJBeCVAAF8BeEPAAF4BeIDBeHBAACAAAAeAAAmBeTRBeMPAAAuBeONAAJKBeSFBeRBAABcAAAeAAACBeXFBeWBAABcAAAeBebVBeaNAABoAAACAAAiBe8FBepJBemVBehNAABoBejBAAHEBelHAACmAAAeBeoRAABOAAE0Be7NBeyHBetPAAGmBevRAAEQBexVAABoAAE0Be0VAABoBe2PAAGmBe6DBe5BAACAAAAeAAAmAAFCBfABBe_HAAGYAAFgAACCBfzDBfYPBfNFBfGNAAGmBfIVAACoBfKJAACcBfMRAAAEAAAUBfPHAAC2BfXjBfWBBfTJAACMBfVNAAGmAAACAAAeAAFgBfyVBfhFBfcJAAA0BfeRAAImBfgNAABoAAIuBftjBfqBBflJAAIiBfnHAAC2BfpNAABoAAACBfsHAAC2AAAeBfxBBfwHAAC2AAFgAACCAAEeBgZBBgEVBf3NAABoBf_JBf-HBf7FAACmBf9jAAB8AABSAAC0BgDFBgCjAABcAAFCAAGcBgQFBgHjAABcBgPRBgOHBgLNAAEQBgNJAABOAAFCAAC0AAE0BgYPBgTNAAGmBgXJBgWRAABOAAFUAAGcAAEeAACyAABuBiJJBiINBhhXBg2HBghBAABABgjDAAC2BgpjBgmfAAEGBgohAAJMAACABgrFAAACBgxVBgwfBgvhAAAqAABSAABcBg1fBg0hAAAqAABSAABcBhMVBhBFBg6BAAC6Bg8DAADWBhAfBg_hAAAqAAC0AAFGBhLjBhEfAAEGBhGhAAJMBhKBBhJDAABiAAC0AAFGAAFgBhWFBhPDAADWBhVhBhSfAAAqBhUBAAC6AAFGAAC0BhgjBhZhAAJMBhfDBhcfAAEGBheBAABiAAFGAAC0AAFgBh3HBhkDAAC2BhuhBhtfBhojAAJMBhqFAAACBhsBAAGYAACCAABuBh2BBh1fBhyFAAACBh0jAAB-AABSAABuAACyBiHBBiGfBh_DBh8FAADWBh-jAAIgAAFgBiFhBiCFAAHCBiEjAAJMAAFgAAC0AABuAAAeAAAKBjljBjMFBibhBiUXBiPfAAAqBiRBAAFMBiTHAAIeAAFGBiWHAAIeBiafBiZBAABcAAAeAABuBi7PBiuXBijDBigVAACoBiiRAAAEAAD-BitHBimVAACoBioBAABABisNBirfAABIAACAAAAKAAC0Bi2DBixVAACoBi1fBi0RAAAEAAD-AABuBi6BBi5fAABcAABuAACyBjLRBjKVBjDXBjAHAAAiBjCDAAImAAC0BjFHAAAiBjJBBjIfAABcAABuAAAeAAEeAAEABjkHBjPDAAC2BjjhBjefBjXVBjUXAAAqBjWBAAGYAACkBjdNBjcRBjbPAAAuAADoAAD-AAAKBjiBBjhXAABAAABuAAEqAADmAAEcAAD8BqahBn3jBmUfBlrHBksVBj9PBjuDAAAmBjwFAADwBj4NBjzJAAEOBj1BAAFaBj3XAABGAABiBj8LBj7JAAF4AAGGAAAKBkPRBkAFAAAiBkILBkDJAABOBkFDAAEiBkHNAABoAAGGBkONBkLDAAEiBkNJAAAUAABqAAAKBkjLBkaFBkTJAACmBkVBAABcBkXDAABSBkZXAABIAABiBkiDBkdJAACGBkfBAACABkhXAAEaAAF0AAAEBkrNBkqJBknFAAACBkpDAACEAAAEAAEgAAAKBlUNBk3JBkwFAAACBkyDAACEBk2RBk1PAAAuAAEMAAJIBk_FBk-PBk7RAAAuBk9LAAF2AAD-AAEMBlLDBlCBAACABlIRBlFLAAGQBlHPAAAuAAEMBlKXAAEaAAJGBlTRBlSLBlPBAAGaBlRPAAAuAAEMAABqAAJIBlqLBlpPBlgFBlZBAABcBlbDAABSBldRAAAuBlfJAAF4AAAUBliRAAAuBloDBllBAACABlnJAAF4AAAUAAJIAAEMAAAKBmTDBluFAABSBmELBl7PBlyJAAF4Bl0RAAAuBl6VBl3BAACABl5NAABoAAACAAAiBmDRBmCVBl_JAABOBmBNAABoAAACAAEMAAGEBmSJBmRNBmMPBmJVAAEOBmLRAAAuAAAiBmQRBmPVAAAUAAEMAAGEAAAKAAEcAAEWBnQLBnPXBm4HBmrVBmgFBmbJAACmBmdDAABSBmfBAABAAAHMBmoDBmjPAAAmBmlRAAEiBmnBAABAAAF-BmqBAABAAAHMBm3PBmuRAAAuBm0FBmxJAAF4BmzNAAF2AAAUBm2BAABAAAIYAAEMBnODBm7FAABSBnFPBm-JAAF4BnEBBnBVAAEwBnDRAAAuAAAiAAFGBnNRBnMVBnJJAABOBnLNAABoAAACAAEMAAGEAAEWAABuBn2XBn1NBnkHBnhDBnWJAACEBncVBnZPAAAmBnbRAAEiAAEgBngRBnfPAAAuAAEMAAD-BnjBAABAAAHMBnoFBnnDAABSAAEWBn0JBnvPBnsVAAEOBnuRAAAuAAAiBnzVBnyRAAAUAAGEAAEMAAEcAAAKAABuBpzFBpILBolRBoMHBn9VAAAiBoLPBoEfBoBJAABOBoDNAAEQAAFCBoGDAAAEBoKXBoJBAABAAAHMAABuAAEMBokDBoZfBoQPAAAEBoYVBoTJAABOBoVBAACABoXNAABoAAFCAAEMBojXBocJAABOBoiBBofVAAIaBohPAAAEAAEMAAFGAABuAAEWBpHPBpGVBo3HBoqDAAAmBoyfBotBAAFaBovJAACmBoxNAABoAAFCBo2XBo1BAABAAAHMAABuBpFDBpAfBo7JAACcBo9BAACABo_NAABoAAFCBpEXBpDBAAEwAAFGAABuAAEWAAE0AACeBpyJBpxNBpgXBpVRBpOHAAACBpUDBpRVAAAUBpTPAAAEAAEMAAEWBpfPBpYBAAC6BpaHAAACBpefBpdDAADYAAEWAAFGAACeBpwfBppPBpkHAAACBpoBBpnDAACAAAEWAAAeBpvRBpsHAAACBpuVAAAUAAEMAACeAABuAAAKAAD8BqZDBqYHBqTXBqCPBp5fAAEaBp9LBp8BAABAAABcBqBJBqABAABAAABcAAD8BqSRBqJLBqGBAABABqIfAAEaAABcBqRNBqQJBqNBAABABqPVAAAUAAEMAAD8AAAKAACeBqXfBqWBAACAAACCAABuAAFgAABYAABaBsVVBrUPBqvRBqgZAACoBquhBqjjAAAuBqpFBqmHAAAiBqoDAAAEAAEWBqtDBqsHAAAmAAFgAABYAABaBrTjBrAHBqzZAACoBq_hBq6fBq3DAAAmBq5FAADwAACsBq8FAADwBq-DAAAmAACsAABaBrSFBrJNBrEZAACoBrIhBrHDAABSAAEWAABaBrRLBrMZAACoBrQhBrPDAABSAAEWAABaAAAKAAAOAADkBr6RBr5hBrwDBrhXBrgZBrbjAAEyBrdFAAImBrfHAAC2AAFgAAB0BrvfBrojBrlHAAEiBrnBAACAAAAeBrqBAACABruFBrtHAAAiAAAeAACCAABuBr0jBrzZAAEyAAB0Br4FBr3HAAAiAAAMAAFYAADiBsUjBsThBsMFBr_DAABSBsFBBsEZBsDHAAIeAAAMAAB0BsLfBsKHBsJXAABIAAC8AAAMAAGKBsSHBsRDBsQZAAC2AAB0AAAEAAAOAADiAADkAAASCl-lCI5bB-4nBuVTBscVAAASBtePBs5RBsgjAADkBsihAADiBsqFBslHAAAOBsnDAAAEBspZAAB0AAC2Bs4DBszBBsufAAGKBswHAAAMBsyXAAC8AABIBs1ZAAB0Bs3HAAAMAAIeAABSBs7hAADiBtFDBtCjBs_FAAFYBtBHAAAMAAAiBtEZAAB0AAEyBtVXBtIfAABuBtQjBtPBBtMFAACCBtOHAAAeAAAiAACABtUHBtTBAAAeAACAAAEiBtXZAAB0BtdjBtcFBtbHAAFgAAC2AAImAAEyBuERBthjAADkBt1HBtkFAAAOBtuNBtnLAAAKBttZBtqhAABaBtsDAAEWAABSAACoBt0ZBtxhAABaBtzDAAEWAABSAACoBuDZBt4hAABaBt-fBt9FBt8DAACsAAAmAADwBuCDBuBFAACsAADwAAAmAACoBuUZBuHhAABaBuTjBuOFBuLDAABYBuNHAAFgAAAmBuSHBuRDAAEWAAAEAAAiAAAuAACoB1LZBuYhAABaBw8jBvBFBucDAABYBueHAAFgBukXBuhfAABuBujBAACCAACABu2PBunRAACeBuxLBuqNAAAKBusJAAD8BuwBBuvVAAEMAAAUAABABu1BBu0fAABcAAEaAABABvAfBu9LBu6JAAD8Bu8BAABcAABABu_BAABcAABAAAEaBvtLBvEJAAD8BvGNAAAKBvYXBvJfAABuBvRPBvMRAACeBvQHBvPVAAEMAAAUAAACBvXHBvUBAAAeBvWDAAEWAACAAAACBvkRBvbPAACeBvjBBviHBvffAAFGBvhDAAEWAADYAAACAAC6BvsHBvnDAAEWBvrVBvqPAAEMAAAEAAAUAAACBwRRBvwPAACeBvyVAAE0BwCHBv1DAAEWBv7fBv4XAABuBv6BAAFGAAEwBwBJBwABBv_NAAFCAABoAACAAACcBwQDBwJfBwGXAABuBwIBAAHMAABABwPBBwOJBwNNAAFCAABoAACmAAFaAAAmBwrHBwUDAAEWBwgfBwXXAABuBwfJBwaBAAFGBweVBwdPAAEMAAAEAAIaAABOBwqPBwjVAAEMBwpJBwoBBwnNAAFCAABoAACAAABOAAAEBw7VBwuPAAEMBw2fBw1DBwyXAABuBw0BAAHMAABAAAAEBw6JBw5NAAFCAAEQAABOAAAiBygfBxlLBxAXAABuBxCNAAAKBxUHBxRFBxGJAAEcBxMPBxJVAAEMBxLRAAGEAAAUBxQVBxPRAAAiAAAuAAEOBxTDAAEWAABSBxYDBxXBAAHMAABABxkJBxfVBxcRAAD-BxePAAEMAAAuBxjPBxiRAAEgAAEiAAAmAACEBxnXAABuBx_HBxqDAAEWBx-FBx1PBxuRAAGEBxwVAAEMBx0JBxzNAAACAABoAABOBx9JBx4BAAFGBx8VBx7RAAAiAAAuAAEwAAF4AABSByNVByCPAAEMByMRByHFByGBAAIYAABAByLJByKNAAAUAAF2AAF4AAAuByZFBySDByRBAAHMAABAByYPByXRByWBAAF-AABAAAEiAAAmByfJByeDBydBAAHMAABAAABSAACmBzKHByjDAAEWBzJFBy0LBynJAAEcBypNAAAKByvPBysRAAGEByuVAAEMAAAUByzVByyRAAAiAAAuAAEOBy-PBy3RAAGEBy5VAAEMBy9JBy8NAAACAABoAABOBzIJBzHRBzCVAAAiBzGBBzFNAAACAABoAACAAAAuAAF4AABSB0KVBzjNBzOLAAAKBzQPAAEMBzaFBzZRBzUDAAJIBzYBBzXJAAAUAAF4AACAAAAuBziBBzhDBzgRBzfJAAAUAAF4AAAuAABSAABcB0BJBz6FBzvDBzoRAAJIBzqLAABqBzuBBztPAAEMAAAuAAGaBz5BBz0RBzzXAAJGAAEaBz4LBz3PAAEMAAAuAAGQAACABz8PAAEMB0ARBz_LAAD-AAF2AAAuB0JFB0IDB0FRAAJIB0HPAAEMAAAuAACEAAACB06PB0pRB0WLB0PNAAAKB0RJAAEgB0VFB0UDAAAEAACEAAACB0gFB0ZDAAAEB0fJB0eBB0dXAAF0AAEaAACAAACGB0oJB0nBB0mDB0lXAABiAABIAABSAABcAACmB05FB0yLB0tNAAAKB0xDB0wJAABqAAAUAAEiB04JB03DB02NAAGGAABoAAEiAABOAAAiB1KDB1JFB1CNB0_LAAAKB1BJAAGGAAF4B1IJB1HBB1GXAABiAABGAAFaAAEOAADwAAAmB4XLB2qJB1PjAAD8B1pFB1SHAAEcB1oDB1VhAADmB1bfB1YBAAEqB1aXAABuAABAB1jVB1eNAAAKB1gRAAD-B1iPAADoAAAuB1nXB1mBAACkAAGYAAAqAAC2B2bhB18PB1tRAAEAB1vVAAEeB13XB12HB1zBAAAeB11fAABuAABcAAAiB17HB16DAAC0AAImAAAiB2KXB2DDB2ABAACyB2CfAABuAABcB2JVB2GfAABuB2IRAAD-AAAEAACoB2WDB2NHAAC0B2VVB2UBB2RNAAAKB2TfAACAAABIAABAAACoB2aVB2ZRAAD-AAAEAACoB2jXB2iHB2ffAABuB2hBAAAeAABcAAIeB2pfB2oBB2nHAAFGAAIeAAFMAAAqB2sNAAAKB3UXB2_HB2wBAAAeB2yfAABuB26DB21hAAC0B25FB24jAAFgAAJMAAHCB2-FB29jAAFgAAIgAADWB3TDB3KhB3DBAACyB3FfAABuB3JFB3IjAABSAAB-AAACB3MfAABuB3SjB3RFB3QBAACCAAGYAAACAAJMAAC2B4AHB3rVB3iFB3ZjAAFgB3hhB3cDAAC0B3gfB3fBAAFGAABiAAEGAAJMB3qDB3lhAAC0B3pfB3oBAAFGAAC6AAAqAADWB33FB3ujAAFgB32fB31hB3yBAAFGB30DAAC0AABiAAJMAAEGB3_BB3-DB37fAAFGB39hAAC0AAAqAADWAAC6B4WBB4VDB4QjB4PFB4KVB4HfAABcB4JhAABSAAAqB4MfAABcB4OhAABSAAAqAAACB4UfB4ThAACAAAJMAAEGAAC2AABAB7bXB4afAABuB50hB5DDB4eBAACyB40VB4pFB4iPAAEeB4oNB4lJAAGcB4nRAAFUAABOAAGmB4zjB4sRAAE0B4uHAAC0B4yNB4xJAAFCAABOAAEQAABcB5CNB47JB44FAAGcB46jAAFCAABcB49HAAC0B5BFB5AjAABSAAB8AACmAABoB5fPB5GVAAEeB5YFB5NjB5KBAACCB5MHAAFgAAC2B5RBB5QHAAAeAAC2B5XJB5WHB5VNAAACAABoAAC2AAIiB5eJB5dRB5cNAAIuAABoAAImAAA0B5rFB5qHB5jjAAFgB5lBAAAeB5pJB5oNAAACAAGmAACMAAC2B5zNB5yVB5xJB5wRAAAUAAAEAACcAACoAAGmB6ajB57FB54BAACCB56HAAFgAAGYB6PJB5-NAAFCB6IHB6HVB6GPB6DDAAAmB6FBAAAeAACAAAGmAABoB6OPB6NRB6MVAAE0AABoAAEQAAGmB6TVB6SRAAE0AABOB6ZNB6YBB6XHAAAeAACmAAHEAABoB64HB6vJB6mRB6jFB6gVAAAiB6iNAAACAABoB6lBAAAeAABcB6uPB6tNB6qFAAACB6sBAAAeAABcAAJKAAAuB63VB62PB6zDAAAmB61BAAAeAACAAAF4AAF8B7QNB7HVB7GFB6_RB6-BAAJGAAGYB7FDB7EJB7DPAABWAAAuAABOAAC2AAIeB7PDB7OFB7NPB7MRAAAEAAEyAACoAAIeAAC2B7aJB7ZRB7YPB7XFB7WDAAAEAAC2AAIeAAGmAAJKAAJMB9XVB8SHB7vjB7gFAAFgB7iRAAE0B7qPB7lDAAAmB7pJB7oNAAFCAAESAABOB7uJB7tNAAFCAAGmAABOB8FhB7yDAAC0B70PAAEeB78FB73RAAAiB77fB76BAAFGAABiAAAyB8EJB8DRB8CBB8BNAAAUAAGmAABiAAAEAACcB8RfB8OFB8JRAAAiB8NJB8MNAAACAAJKAABOB8QBAAFGAAFMAAAqB9CNB9BDB8shB8fJB8YFAAGcB8ajAAFCB8eBB8dfAACAAABIAABAB8rRB8iFAAFUB8qBB8lPAAEeB8nfAACAB8pjAAE0AABIAABAAABOB82jB81BB80fB8xJAAFCB8zRAAE0AABOAAAqAABAB9AfB8_BB86PAAFOB8-JB89FAAGyAAIeAAF4AABAAAAqAAC2B9WPB9FhAAEeB9PjB9ODB9JFAAFSB9NBB9MRAAE0AAEQAABAAAC2B9VfB9UDB9TBAAFOAABAAAC2AAAqAAGmB-HHB9wJB9vNB9cFAAACB9oDB9fhAAC0B9nfB9iBAAFGB9mRB9lPAAGSAACoAAIaAAAqB9uBB9rfAAFGB9tjAAFCAABeAABiAABoB98FB9zjAAFgB97fB96hB93BAAFGB95DAAC0AABiAAF8AAIkB-GBB-FDB-AfAAFGB-EjB-DhAAC0AAAqAAIkAAA0AAIWB-3PB-mFB-TjB-SDB-NhAABSB-RBB-QfAABcAAAqAABAAAC2B-ffB-ahB-ZDB-YBAACAAABAAAC2B-eRB-dDAAAEAAC2AAEyB-lJB-kRB-jDAAAEAAC2AABCAAIkB-2JB-1RB-shB-rNAAIuAABoB-0jB-zBB-yDB-xNAAFCAABoAAC2AABAAAIeAAAiAACmAACoCD-hCBXjB-8ZAABaCAQDB_pPB_ATAADiB_GBB_DfAACAB_FXAADGAADOB_IFAABSB_YHB_LVAAAmB_NRAAAuB_TJB_QLAAD8B_SNAACEAABoB_XNB_WLAAI6AABOAAAUB_iJB_bRAAAuB_hVB_eLAAD8B_gNAAEOAAEQAAAiB_oNB_nXB_mfAABuAAFGAABAAAACB_vBB_sXAADGB_ufAACAAADOCALHB_yFAABSCAKVB_1TAAJAB_7JB_4NAACEB_6LAAD8AAGmCAFXCACLB__NAAI6CABfAABuAAGyCAERAAEiAABOCAJLCAINAAI6AAC6AAFyAACoCAPXCAOfAABuAAFGAABACAuPCApBCAcfCAVFAABcCAbHCAYVAAFaCAaRAAAuAAImAAC2CAeRAAAuCAkVCAjHCAiXAAI-AADOAAC2CAoFCAnXAACCAADOAAImCAtXCAsfAABuAAGuAABiCBSBCA3FCA2HCAzfAABcCA1XAACCAADOAAC2CBRVCBQHCA_TCA8fAAH6CA-RAADkAAAECBJLCBCJAAD8CBINCBFfAAGACBHXAAFmAADOAADWCBPRCBOJCBNNAAAUAAGmAACcAAAEAAC2AACoCBWXCBVfAABuAAGuAABiCCzfCBaXAABuCCeBCBdDAACACB5PCBgZAABaCB4HCBjVAAFaCB3RCBuJCBnLAAEACBpFAACSCBrNAAHmCBtTAADiAABoCB2NCBxTAADiCBzFAACSCB1LAAGAAAA0AAFCAAE0AAC2CCZVCCWHCCRRCCIJCB_LAAI8CCBFAAAiCCDNAAAUCCFTAAH6CCHZAABaAAGmCCQNCCLTAAH6CCNFAAAiCCPLAAGAAACcAAFCCCTTAAH6CCVZAABaAAIyCCYZAABaAAC2CCdFCCcZAABaAACoAAFSCCgZAABaCCyFCCxDCCqPCClRAAAECCpVCCoHAAAmAABAAAE0CCwHCCvRCCuVAAAiAACoAAIyAABAAABiAAIcCD9XCDqBCC3ZAABaCDRPCC6DAADGCDQHCC9VAAI-CDPRCDGJCDBLAAEACDDNAAHoCDFTAADiAABoCDIFAAB6CDONCDLLAAFmCDNTAADiAAA0AADWAAE0AAC2CDTDAADGCDpVCDoHCDnRCDeJCDZTAAIMCDbLAAIsCDdNAAAUAAGmCDmNCDhTAAIMCDjFAAAiCDlLAAFmAACcAAFCAAIyAAC2AACoCDsZAABaCD8DCD7HCD6FCD1PCDyRAAAECD0VAAAmAAE0CD5RCD4VAAAiAACoAAIyAABcAAFGAAGuAADOCI4ZCG9DCFMPCEjXCEEfAABuCEGBAABiCEQFCEJRAAAECELjAABYCEPHCEOVAAAmAAE0AAFGCEiHCEhjCEcNCEVTAAB0CEXJAAH8CEZLAAGwCEbRAACeAABOCEeRAACeCEgVAAAmAAIYAABcAAFGCE_jCEmFAABYCE6HCEpTAAB0CE5fCEsBAAHMCE0JCEvNAAH8CExLAAD8CEzVAAAmAABoCE2VAAAmCE4RAACeAAIaAADOCE-BCE9fAAHMAADOAABACFLfCFCBAAHMCFKFCFFRAAAECFJVCFIHAAAmAABAAAE0AAIcAADOCGGjCFtfCFQFAABYCFSXAABuCFUBAAHMCFgJCFfVCFeHCFZNAAH8CFbTAAByCFdLAAD8AAGoAABAAAEeCFsNCFrVCFmTCFlHAAByAABACFqLCFpHAAGwAABAAAG2AAEeAAC6CFvFAABYCFzBCFyXAABiAADOCGFHCGEVCF9JCF4NAAH8CF6TAAByCF8LAAD8AAGoCGDNCGATAAByCGCLAAGwAAG0AAGyAAEeAAFGCGefCGdVCGKBAAHMCGaFCGZRCGOTAACsCGUJCGRLAABqCGTNAAAUAAGoCGYLCGXNAAHIAAFCAAF4AAAuCGcXAABuAAIcAAEeCG8VCG3FCGuNCGtRCGkHAAAiCGmTAACsCGsBCGpJAAAUCGrLAAHIAAF4AAFGAAAuCG2JCGxLAABqCG1TCG0RAACsAAAuAAGoAAFCCG7BCG6XAABiAADOAABcAAEeCHtPCHWXCHBfAABuCHVBCHMFCHFRAAF0CHLHCHIVAAAWCHKjAACCAAE0AAC0CHUHCHPVAAAWCHTRCHSjAACeAABSAAFUAAC0AACACHsfCHrBCHijCHbRAACeCHhHCHeVAAH2CHgFAABcAAFUAAC0CHqHCHlVAAH2CHpFCHoRAAF-AAE0AABSAAC0AAC4AADOCI3VCI2HCIHFCH-BCH3fCH0jAABcCH2RAAAiAAAuCH9XCH6RAAAiCH8jAACCAAAuAADOCIARAAAiCIGfCIFjCIEXAABuAAC4AAAuAACACI1jCIcfCITJCISRCINTAADkCIPBAACwCIRXAABuAAC4AAAECIbRCIWTAADkCIYBAACwCIaXAABuAAC4AAAECIoJCInRCIgTAADkCImBCIjLAAD8CIlNAAAUAAGoAACAAAAECI0NCIzBCIuTCItXAAIMAADOCIyLCIxXAAFmAADOAACcAACAAAGqAABSAAC0AAEeAAGsCTPnCNAVCI9TAADQCKzHCJ0JCJTNCJCFAAACCJERAAAUCJMPCJHhAAEeCJJjAAFCCJLDAAAmAABSCJOjAAFCCJSDCJRhAAC0AAAuAAAECJzLCJWFAAFQCJYRAAD-CJsPCJbDAAAmCJlBCJefAAFGCJgjAAD8CJkXCJjZAAAWAACsAAAwCJnjAAD8CJrXCJqhAAEeAABSAAFkCJyDCJvhAAC0CJxjAAD8AAAuAAAEAAAGCKcPCJ3hAAEeCKBFCJ6jAAFgCJ8RAAAiCKANCJ_LAAA6AABOAABKCKDDAAAmCKXZCKOfCKHBAAFGCKJXAAGkCKNLCKMNAAA6AAC6AACkCKSXCKRBAAAWAACACKWNCKVLAAA6AADMAADUCKbNCKaLAAA6AABqAABECKuRCKfjAAE0CKphCKiDAAC0CKkFAAAiCKoNCKnLAAA6AACcAADaCKtNCKsLAAA6AAF4AAHuCKyNCKxLAAA6AABOAABKCL3NCLWPCLJJCK4RAAAUCLIFCK7DAABWCK9hAAEeCLDBCLAfAAGyCLCjAAFCAAJOCLHXCLGjAAFCAAJOAAAcAAGiCLLLAAA6CLVFCLURCLPjAAE0CLRhAAEeCLTDAAAEAAFEAABOAAAACLqRCLZJAAAUCLpDCLcjAAE0CLeLAAA6CLohCLjBCLiFAAFUAAAACLnXCLmFAAFUAAAAAAAcAAF4AAAICL2FCL1DCLyJCLvhAAGcCLxjAAFCAAAuCL0LAAA6AABOAAAIAAGiCMhJCMgLCL7RAAD-CMfFCMMDCL_PAADoCMBhAADmCMHXCMGZCMFjAAD8AAAuAAB0CMLfCMKBAAEqAAAcAAAsCMUBCMPjAAD8CMTPCMShAAEeAAJOAAAICMeXCMdPCMYhAAEeCMcZCMbfAAGkAACAAAC2AAAIAAAcAAGiAAAGCM_FCM2PCMnjCMmRAAE0AABKCMphAAEeCM1ZCM0RCMvBCMuDAAAEAACECMzXCMyDAAAEAACEAAAcAABKAAE6CM-RCM5jAAE0CM9hCM8DAAFUAAAIAAHuAABKAAACCTOTCPdRCOQPCNJJCNGLAABOCNINAAD0AAAGCNfFCNMjAADkCNOhAADiCNQHAAE-CNSDAAAECNeZCNZBCNWXAAF0CNYfAAGCAAEaCNdXCNcfAADgAACAAAAcAAC2CN5NCNiLAAA6CNkjAADkCNmhAADiCN4HCNvfCNqBAAFGCNuXCNtZAADgAAB2AACkCN3XCN2DCN1BCN0ZAABiAAB2AABcAABSAACYAAAACN7jAADkCN9hAADiCOPZCOIXCOHHCOCfAADgCOGBCOFDAABiAABSAABcAAACCOOfCONBCOMHAAFGAAACAAC6AAEGAAE6COwHCOhNCOULAAA6COWJAAD0COYFAAE-COgZCOfDCOchAAC0COejAADkAAE8AAHGAAAoCOjFAAE-COvZCOoJCOnLAABOAAAGCOuDCOrhAAC0COtjAADkAAEOAABWAAAoCPcZCO3JCO0LAABOCO2NAAD0AAAGCPJXCPIDCPDFCO8fAADuCO-jAADkCPABAABiCPChAAHyAAFaCPHNCPGLAAA6AAAAAAACAAAmCPbBCPMjAADkCPUFCPPfAAGCCPThCPSDAAHyAAAmAABGCPahCPZLCPYNAAA6AAACAAAAAADwAAAcAAAoCRlPCQIFCP1JCPqLCPjhAADiCPljAAD8CPnHAAFQCPpDAACcAAEiCP0NCPtDAADeCPvHAAACCPxjAAFCCPzhAADiAAEiAAAGCP_jCP4HAAFgCP6DAAFsCP-LCP9NAAA6AAAUAAE2CQBhAADiCQHZCQGLCQFNAAA6AAAUAAE2AAEuCRkHCRFDCQMhAAC0CQqBCQPfAAFGCQbNCQSLAAA6CQWjCQVJAAFCAAE2CQaZCQZXAABiAABCAAEuCQpJCQkZCQjLCQgXAABiCQijAAD8AABCAAAGCQojCQnLAAD8AAAGAAEuAAAUCREXCQ5NCQyjCQvJAAFCCQxLAAA6AAE2CQ0LAAA6CQ4ZCQ3fAADgAABcAAEuCRDJCQ-jCQ9LAAD8AAAGCRCZCRBfAADgAABcAAEuAAAUAAG-CRjZCRcXCRJfAADgCRTLCRMNAAA6CROhAADiCRSjCRRJAAD8AAAUAABSCRVhAADiCRbJCRajCRZNAAFCAAAGAABSAAE2CRiBCRffAAFGCRhhAADiAAEYAAG-AAHkAAAiCTNZCSSHCSNJCR0FCRrjAAFgCRzhCRuDAAC0CRwLAAFQCRyNAAACAAAGAAAuCSABCR_DCR4hAAC0CR-jCR7NAAFCCR9LAAD8AAAGAAAuAAAECSMXCSFhCSEDAAC0AAAECSLjCSINAAFCCSKLAAD8AAAGAAAuAAG-CSRNCSQLAAA6AAE2AAAUCS0XCSzDCSyFCSjhCScJCSZLAADmCSbNAAGcAAAGCSeBAABiCSgfAAAqCSijAABSAACwCSxjCSqJCSnfAABeCSpBAABiAAFaCSsBAABiCSwNCSvLAAA6AAE2AAAUAAAuAAAiAAAmCTMBCTLFCTGJCS9fCS6NAAGyCS8LAAEqAAAGCTFhCTEDCTBNAAGcCTDLAADmAAAGAAAmAABGCTKNCTJLAAA6AAE2AAAUAAAiAAAcAAAoAAA2CjfZCdQXCY5TCWELCUPPCTWfAADgCTYhAADiCT4DCTnFCTcJAACcCTeRAAAECTkNCThHAAFKCTjBAABiAAFGCTmjAAFsAAFCCTxHCTqNAAFKCTsBAABiCTwJCTvjAAD8AABcAAGyCT3jCT0JAAD8CT2BAABiAAFGAAFgCUOHCUFFCUEBCT9JAAFyCT_NAAFwCUBRAAF0CUDVAAAWAAAUAACACUNBCUINAAFwCUMJCULjAAD8AABSAAGqAACAAAC0CU5jCUSJAAD8CUURAADkCUoDCUjhCUYFAABSCUaBAABiCUgHCUdNAAI6CUfVAAJAAAAUCUifAAAqAAFGCUnNCUmVAABoAAEeAAIuCUwNCUrVAABoCUvFCUuHAAFqAAAmAAAECU4hCU3FCU0BAAFMCU2fAAAqAAI0AAAEAAIuCVvhCVcFCVLJCU-DAADmCVGVCVBBAAHSCVDHAACmCVFfAAAqAAFGCVIBAAHSCVKfAAAqAAFOCVNfAAAqCVbNCVQVAABoCVUDCVTRAAHyAAE0CVaBCVZHCVYRAAEQAAE0AAAmAAFOAAFCCVkDCVjHCVgfAAAqCViBAABiAABcAAFgCVuVCVnfAAAqCVpNAABoCVtJCVsRAABOAAAEAAFCAAFSCWDVCWCRCV9FCV0HAAAiCV2JAABOCV8DCV5BAABiCV7NAABoAAFCAAC0CV_JAABOCWBNAABoAAFCAAAuAAEeCXgjCWpPCWIfAADgCWKhAADiCWoNCWbDCWOFAAFsCWWHCWRJAAHiCWTVAAAmCWVRAADkAAE2CWaJCWZBAABiAAFGAAAACWnHCWeRAADkCWiVCWhBAAAWAACACWmFCWlJAAACAAE2AAFUAAC0AAAGCXfNCXGDCW_hCWuFAABSCW2HCWxJAACECWzVAAJACW1RAADkAAE2CW-JCW5BAABiCW7RAADkCW9VAAHaAAAiAAAACXBRAADkCXFJCXEVAAHaAAEeAAIwCXUVCXJJAAHaCXLRAADkCXTFCXShCXPBAAFMCXRfAAAqAAI2AAIwAAAECXehCXbFCXYBAAFMCXafAAAqAAFOCXdRAADkAAAEAAEeAAAGCY4JCY3NCYQFCX7VCXsBCXnPAAHWCXphAAHUCXrRAAAUAAAuCX0DCXvRAAAUCXxPAABWCXzhAADsAAAuCX2HAAACCX6fCX5hAAAqAAC0AAFGCYPRCYGPCX_DAAAECYBBAAF0CYDfAADgCYFHAAACAAFGCYMDCYJfAADuCYLhAAHyAAEeCYOHAAACAAAmAAE0CYePCYdHCYUfAADgCYcBCYXDAABiCYZRAAAaCYbVAAAWAAE0AABcAAFgCYuVCYrDCYiBAABiCYqfCYpHCYmRAAAUCYohAAAqAAAuAAFgAABcCYtRAAAUAAAECY2DCY1hCYyfAAAqCY0BAABiAABcAAEeAAFSAAAGAAFACdPVCbQHCadNCZwPCZLJCZARAAAUCZKjCZDfAACUCZFhAAEOCZHBAAAWCZJDAAAmAACAAAFWCZljCZWfCZPBAAAWCZRFAAH0CZTRAAAyCZVLAAH4AABOCZghCZZFAADwCZbDAAAmCZdRAAAuCZfLAAI4AABOCZiBAAAWCZkDAAAmAACACZvLCZoBAAAWCZqhAAI4CZsDAAAmCZufAAH4AACAAAFACaQjCaPhCZ-DCZ1JAACECZ3BAABiCZ5FAABSCZ7RAAEiCZ9LAAI6AABOCaGBCaBFAAFMCaDJAAGUCaFRAAGIAAAECaMFCaJJAAACCaLfAAAqAAGMCaOfAAAqAAGMAAGOCacRCaTJAAAUCabhCaYDCaXLAAI6AAFACaaFAAAiAAFYAAGOAAFWCbJRCa0PCapjCaifAAAyCakhAAAuCamBAAAWCaoDAAAmAACACazLCasBAAAWCauFAAAiCayJCaxfAAECAABcAAFCAAAGCbILCbHhCa-jCa5DAAEiCa7BAAGICa9fAAAqAAGMCbAFAAAiCbGDCbDfAAAqCbFBAABiAABcAAFYAAGOAAAGCbPJCbOLCbNjAAD8AAFWAAAGAAAQCceFCb5DCbcjCbVhAABSCbbPCbYfAABeCbaBAABiAAFGAAGOCbsJCblLCbghAADmCbkPCbjRAAAEAAFWAAGOCbrNCboPAABWCbqRAAAUAAFWAAAGCb4NCb3RCbwPAAAECb2hCbzBAABiCb1fAAAqAAFGAAGOAAFWAAFCCcdPCcchCcLNCcCJCb_BAAHWCcBfAAAqAAFGCcEfAAAqCcKBCcHRAAF0CcJLAAI4AABOAAFGCcTRCcSLCcPBAAF0CcRfAAAqAAFGAAAGCcbJCcaLCcXBAAHSCcZfAAAqAAFGAAAGAAAQAAC0AAAICdORCc5PCcsJCcrjCckfAAAyCcmhAAAuCcqBCcpDAABiAAC0AAFGAAFgCc4LCc3jCcwfAAAyCcyhAAAuCc2BCc1DAABiAAC0AAFGAAFgAAAACdNDCdCJCdBhCc-BAABiCdAfAAAqAAFGAAGOCdMLCdLjCdGBAABiCdKfCdJhAAAqAAGOAAFGAAFgAAAAAAAIAAAOAAASCg4BCg3fCfWTCedLCd0jCdXJAAD8CdZRAADkCdnNCdcHAAGACdiDCdfFAABcCdhVAABoAAAiCdkVAABoCdmFAABcAAAiCdpFAABcCdvDCduVCdtHAAH6AAACAAAUCdzPCdyhAADiAAGqAAAECeKhCd3PAADiCeDFCd6JAAEqCeCNCd9HAAGACd_DAACACeBVAABoAAAmAAFCCeJHCeGVAAH6CeIDAACAAAFSAAFgCeUFCeNRAAGCCeTVCeQJAAEqCeSNAABoAAFCAAE0CecHCeXVAAH6CebPCeaDAAGKAABSAAEeAAFgCe5jCegFAABcCe4NCexHCekVAAH6CesPCenDAAGKCepRAADkCerJAAB-AAE2CeuJAAB-CewRAADkAAE2Ce3JCe0VAAHaCe2RAADkAAAiAAAAAAAGCfVJCfUNCfBVCe-FAAHQCfAHAAH6AAFgCfLhCfEPAADiCfIFCfHRAAGCAAE0CfKDAACAAAFSCfPFCfORAAGCAAE0CfTDCfSPAAGKAAEeAABSAAAGAAFACgOLCgNVCfmHCffJCfcRAAI8CfejAAD8AAFWCfhNAAGACflRCfkjAACwAAFCAAAQCf8FCfpJAAEqCfzDCfsjAABcCfyRCfvPAAAECfxhAACAAAGOAAFWCf7PCf6hCf3RAACSCf5NAAI4AAAQAAC0AAAICgMRCgHPCgGjCgBJAAD8CgDhAAAuCgFDAAEoAAC0AAFgCgLDCgKhAACAAAGOAAAIAAAOAAASCg2NCg1VCgcHCgXJCgUjAAB-CgWRAAAUAAFWCgbjCgaRAACwAABOAAFACgwFCgnDCggjAABcCgmJCgjPAABWCglRAAAUAAFWAAFACgvPCguhCgrJAAHYCgtRAACSAABOAAC0AAAICg0JCgzRAAAUAAAOAAAAAAASAAAGAADKCjeHCinFCh-TChjDChWLChFhChAjAABSChCJAADmChENAAI6AAFCChNPChIJAACcChKNAAFKChMjAAFsAAFCChVVChQJAACmChSNAABoChURAAAiAAIuAAEeChiNChZJAAACChhjChchAABSChePAAFsChgRAADkAAIwAAFAAAAGCh9hChwLChnPAADiChvVChqJAACmChsNAABoChuRAAAiAAIUAAEwCh8NChzJAAACCh7fCh2PAADiCh6RCh5VAAAiAAEwAAIQAADKAAAGAACyCimVCiVNCiMDCiDJAAACCiFRAAAiCiLjCiIhAABSCiKPAAAmAAGOAAFWCiUhCiTPCiQjAADwCiSRAAAiAAFWAAC8AACyCiXRAAAiCilJCikLCidDCicjAAD8AAFWCijfCiihCihjAAD8AAFWAACyAADKAAAGAAAQAAASCjdjCjYVCjDhCi-NCixTCiuJAAHaCiwLAABoAACkCi3PCi0JAAEOCi2LAAI4AACkCi9DCi6JAACECi8LAAI6AACkAAC8CjCJCjBLAAD8AAAGAAC6CjXDCjOJCjLTCjINAAHaCjKLAAD8AAAGCjNPAAAmAAGOCjWNCjTTCjSLAABoAACkCjVPAAAmAAGOAAC6AACyCjcRCjbTAADkAAASAAG-AAFcAAAcCklPCkkhCj9DCjkTAADiCjuRCjtVCjoHAAAmCjqFAAAECjsjAAAuAAFgAAASCj8VCjxHAAAmCj7FCj2NCj1jAABSAAFWCj6JCj5LAADmAAAGAAAQAAAOAAASCkjHCkOFCkBTAADiCkNVCkINCkFjAADwCkHRAAAiAAFWCkKRAAAiCkMjAADwAAFWAAASCkYRCkTJCkSjAAAuAAFeCkXNCkWjAAAuAAFeAABECkiVCkdNCkcTAADiAACsCkhJCkgTAADiAACsAABEAAHkAAC2AACuCl9VClOHClNhCk4RCk3TCksDAAJACkuFAAAiCkyJCkxjAADkAAFeCk2NCk1jAADkAAFeAABEAAB0ClMjClHNClADCk9JAACECk_LAAI6AAEgClGTClDJAAHaClFLAABoAAEgAAB0ClLJClKLAAD8AAAGAAAgAAFiAACuCl8DCl7hCl2RClhBClWFClVTAAHyAAB0ClcLClbjClaTAADkAAB0AAFgClgJClfNAAAUAAAGAAAACl1XClqJClpTClmLAABOCloNAAAUAAAGAAB0CluFCltTAAHyAAB0Cl0LClzNClyTAABoAAB0AAACAAAAAAAcCl6FCl5jAABSAAFiAAAkAACuAAC2AAAoDJShC8jVCxUHCnDnCmSbCmFPAAEeCmHDAAC0CmJTAAASCmPFCmMjAAFgCmORAAAiAADkCmRZAACuAADcCmUPAAEeCmcjCmXFAAFgCmZDAAC0CmbRAAE0AAAECmyRCmfFAAAiCmhDAAC0CmxZCmqJCmpTCmmLAABOCmoNAAAUAAAGAAFsCmwLCmvTCmuNAABoAAEUAAFsAAD8AABYCnCTCm9JCm6FCm3NAAACCm5LAACmAAAGCm8DAAC0AAAECnBLCnANAABoAAEUAAD8AADkCsXNCqejCoBPCnIJAAEOCnKFAADwCnofCnNBAAFaCnPDAAAmCnjLCnaXCnTbAAIoCnVRAAAuCnXTAABoCnZZAAAqAACsCniZCndTAABoCnfRAAAuCnhbAAHAAAFkAABiCnnXCnmZAAAqAAGgAADCCoAXCnrDAAAmCn1ZCnuBAAAWCn0LCnxTAABoCnzRAAAuAAGCAAEqCn_LCn-BCn5TAABoCn7RAAAuCn9bAAFmAACsAAGuAAGgAADOCpBDCoEJAACECoGRAAEiCokfCoXZCoKXAAAqCoMFAABSCoULCoPTAABoCoRBAACACoTbAAGwAAFkCoWBAACAAADCCojTCoaBAACACocFAABSCoeLAABoCoiXCohbAAIOAAEgAADCAADcCpAXCo5TCowZCopbAAByCorBAABiCotFAABSCovLAABoAAEqCoyLAABoCo0FAABSCo4BCo3bAAIMAAEgAAEqCo_ZCo8BAABiCo-FAABSAAGCAADcAADOCpvfCpIBCpFFAABcCpHRAACwAAAECpqTCpfFCpMJAAACCpWXCpPbAAIKCpRLAABoCpTRAAAiCpVZAAAqAAEgCpYLAABoCpaRAAAiCpeZCpdbAAISAAIQAABiCpjJCpiRAAAUAAAECplLAABoCppXCpoZAAAqAAGgAADCCpuXCptZAAAqAADcAADECqdXCqMBCqBFCp-TCp1JAAACCp3RAAAiCp5bAAIMCp7LAABoCp9ZAAFMAAEgCqAZAAFMAADcCqLRCqEJAAAUCqGZAAGICqKLCqJTAABoAADcAAGgAAAECqcTCqVFCqQJAAACCqSLAABoCqURAAAiAAIGCqXLAABoCqbJCqaRAAAUAAAEAAEqAAGKAADOCrQPCqpFCqiJAAACCqoLCqlTAABoCqnRAAAiAADkAAD8CrLXCq6BCq1bCquLAAFmCqwTAAIMCq0JCqzRAAAUAADkAAD8Cq3DAAAmCq5ZAAAWAABYCrKfCrFbCq-LAAIoCrATAAAsCrEJCrDRAAAUAADkAAD8CrHDAAAmCrJZAAAqAABYAABcCrPfCrOBAAFaAAIcAADOCrwRCrTFAAAiCrjXCraTCrXLAABoCrZJAAAUAAD8CriDCrhZCreBAABiCrgfAAAqAABcAADcAAFsCrvBCrufCrnDAACACrtTCrqJAAAUCrsLAABoAAD8AAFsAADOAAIcCsWTCsVZCsIXCsBDCr2bAAByCr4LAABoCsAJCr7BAABiCr9FAAACCr_fAAAqAABcAAD8CsDLAABoCsHJCsGFAAACAAAEAAD8CsUfCsPFCsMJAAACCsOLAABoAAD8CsTBCsSDAACAAAAEAAIcAADOAAIyAADkCv1jCv0LCuPfCtAPCsdRAAAuCsrTCsgJAAF4CsiFAADwCskDAAAmCsqZCsnXAAAqCspBAAFaAAC6AADWCs_JCsuBAAFaCswFAADwCs4XCszZAAAqCs1DAAAmCs3bAACYAACsCs6DAAAmCs-ZCs9bAAB2AAFkAABiAAD0CtyTCtRDCtEFAABSCtGJAACGCtIBAACACtQXCtLRAAEiCtNZAAAqCtPbAAIOAAAgAAC6CtlFCtUBAABcCtWJAACmCteXCtZbAAIKCtbRAAAiCtdZAAAqAAAgCtgRAAAiCtkZCtjbAAISAAIUAABiCtpJCtoRAABOAAAECtxZCtsXAAAqCtwBCtvRAACwAAAEAAC6AADWCt8RCt1DAAEiCt7ZCt4BAACwCt6XAAAqAADEAADcCuOJCuNZCuAXAAAqCuIDCuDFAABSCuFBAACACuHbAAB2AAFkCuMBCuLFAABcAAAEAADEAADcAAD0CvFJCuoPCuTDAAAmCunXCugBCuXFAADwCuZbAAIACubRAAAuCudTAAF4CufZAAAWAACsCuiTAAF4CukRAAAuCumFAADwAAGCAADOCuyTCurDAACGCuxXCuuFAACmCuwRAABOAAAEAADOCvEXCvDZCu8BCu3DAABiCu5FAAFMCu7RAAGIAAAECvCDCu_FAABSCvBRAAEiAAGCAAGKAADcAADOCvZFCvIRAAAiCvYTCvLDAABSCvXXCvUBCvPZAAFMCvRPAADwCvTbAAIMAAAgCvWPAADwAAIIAADOAAD0CvzBCviRCvhXCveDAAEiCvgZAAGIAADWAADOCvyTCvxXCvsDCvnPAAAmCvpZAABiCvrbAAIMAAAgCvwZCvvPAAAWAAAEAADWAADOAAD0AAEkAAA4CxTJCxSLCwlTCv6FAACmCwaXCwHbCv-BAAIMCwGfCwBPAAAsCwDDAAIOCwFRAABOAAAEAABcCwTZCwQBCwLDAABiCwNPAAAWCwPRAABOAAAECwSfAAAqAABcCwZDCwWPAAAmCwYRAABOAACeAABYCwkBCwjfCwePAAFaCwgRAABOCwiDAACAAAAEAADOAAIcCxRRCxAPCwpFAAAiCw7XCwyBCwtDAAAmCwvZAAAWCwxbAAIsAABYCw6fCw1ZAAAqCw3DAAAmCw5bAAIqAABYAABcCw_BCw-fAAFaAADOAAIcCxCFAAAiCxQDCxLXCxKZCxHBAABiCxJfAAAqAABcAADcCxPfCxOBAACAAAIcAADOAAFsAADkAAA4AAEUC04nCxxbCxYPAAEeCxaTAAASCxwDCxfFCxeZAACuAADcCxvjCxmJCxjLAAFACxlNAAFCAAA4CxqBCxpZAACuAADcCxuLCxtNAAAKAAACAAC-AACIAADACzJNCx0PAAEeCyiDCyLFCx4jAABSCx6RAAFUCyKTCyDBCx-fAACACyCXCyBZAABiAACeAABuCyJXCyGJAAGqCyILAABoAAD8AAAcAADkCyhjCyORAAE0CyYBCyXZCySJAAFCCyWLCyVTAABoAAGiAAAAAAAkCygXCyfTCycJAAFCCyeLAABoAAAAAAGiAAAcAACICzITCy3jCymRAAE0Cy2FCyvBCyqfAABcCyuZCytXAAFMAABuAAC2Cy1XCy0ZCyzfAAAqAACQAAC2AAAcAAAECzHFCzGRCy_BCy8JAAAUCy-LAABoAAD8CzFXCzCJAAAUCzELAABoAAD8AAAcAAG8AACIAAAIC0LFCzMPAAEeCzmDCzPjAABSCzlLCzSRAAFUCzkTCzbBCzaZCzXXAABiCzZfAACAAABuAACeCzjXCziJCzhZCzgfAAAqAACQAACeAAEUAAAcAADkAAAGC0KTCz7BCz0jCzzLCzsRAAE0CzyZCzvXAAFMCzxfAABcAABuAAC2AAAGCz6JCz5LCz4RAABOAAG8AAAGAAEUC0JLC0IXC0DRC0CZC0BfAAAqAACQAAC2C0HZC0GfAAAqAACQAAC2AAAcAAAGAAAIC03JC02jC0PPAAEeC0lTC0kLC0TRAABOC0dBC0cDC0bZC0YXAABiC0afAACAAABuAAAkAAAEC0jXC0iZC0hfAAAqAACQAAAkAAAcAAAGC01DC00ZC0tBC0sLC0rRAAE0AAGiAAAGC0zXC0yLC0xRAAE0AAGiAAAGAAAcAAB0AAAIAACIAAACC5CFC3LNC2QfC1tPC1IBC0_JAAHYC1BjAABcC1DRAACSC1HLC1GTAABoAADkAAD8C1sXC1RjC1MJAAEOC1OZAAAqC1QDAABSAAC2C1bbC1ULAAIoC1WTAAAsC1aJC1ZRAAAUAADkAAD8C1hJC1eDAABWC1gZAAAqAAC2C1rLC1kTAABoC1qRC1nDAAAEC1pZAAAqAAC2AADkAAD8AABAC1_DC1wjAABSC12ZC1zXAAAqC11BAACAAABAC1-RC19TC16JAAAUC18LAABoAAD8AADcAAIyC2PTC2OZC2DXAAAqC2NBC2GjAABcC2ILAABoC2MJC2LRAAAUAAG8AAD8AABAAAC2AADAC3KBC3JXC2sDC2fPC2WJAABWC2YRAAAEC2ajAABSC2eLC2dTAABoAADkAAD8C2hZAABiC2rTC2kjAABSC2qRC2nJAAAUC2pLAABoAAD8AAIyAADcC3IZC25PC2wJAAHWC2yjAAFMC24LC21TAABoC23RAAF0AADkAAD8C3HTC3CJC29bAACiC2_RAAAUC3BjAAFMAAG8C3EjAAFMC3GLAABoAAD8AADAAAC2AADOAACQC5BLC4QfC3hjC3QDAABSC3YPC3XZC3UXAAAqC3WBAABcAABAAAC2C3gTC3fZC3cXAAAqC3eBAABcAABAAAC2AADAC4PJC34DC3lBAACAC33XC3obAADMC3wRC3rPAAAEC3tTAABOC3vZAAAqAAB0C32TC3zPAACcC31ZAAAqAACeAADkAABAC4EPC4DZC38XAAAqC4CBC3_RAACSC4BTAAG0AADkAABAAAC2C4OTC4NZC4IXAAAqC4MBC4LRAABOAAG8AABAAAC2AADAAAEUC5ABC4_XC44JC4nDC4WZAABiC4ePC4ZRAAAEC4bTAACcC4djAABSAADkC4gbAACkC4mTC4jRAABOC4ljAABSAACeAAB0C43ZC4wPC4rRAAF0C4tTAAFyC4vjAAFMAADkC42TC4zRAABOC41jAAFMAAG8AADAAAC2C4-jC47DAABSC49ZAAFMAAC2AAEUAADOAACQAAA4C8ijC7tJC6abC51fC5UPC5RLC5KXAACYC5MZAAB2C5QBC5PDAACAAAC2AABAC5TNAAEOAAA4C5qTC5fLC5YXAACYC5aZAAB2C5eBC5dDAACAAAC2AABAC5pNC5iXAACWC5oBC5lDAACAC5nRAAAUAAAEAABAAAA4C50DC5vLC5uZAAB2AADcC5zNC5yRAAAUAAE-AAA4AADAC6ZBC6KLC59PC56TAAF4C58RAAAuAAE-C6HTC6ANAABoC6EDC6DXAAHKAADOC6GRAABOAAAEC6JZAAB2AADcC6YNC6NPAAEOC6VTC6SDC6RXAAHOAADOC6URAAAUAAAEC6XRAAAUAAE-AAA4AACQC7WTC63LC6qfC6fPAAF4C6hRAABOC6pZC6kXAAAqC6oBC6nDAACAAAAEAAAcAAAkC62XC61BC6uPAAF4C6wRAABOC60ZC6zDAABiAAAEAAAkAACQAABuC7VNC7IfC67PAAEOC7FZC6-XAAAqC7EBC7BDAACAC7DRAAAUAAAEAAAcC7HRAAAUAAAkC7UXC7TBC7MPAAEOC7ORAAAUC7SZC7RDAABiAAAEAAAkAACQAABuAAAGC7sRC7ZPAAAuC7rDC7mXC7dNAAAUC7lLC7kZC7hBAABiC7jfAAAqAACQAAB0AAAGC7qBC7pfAACAAABuAAAcAAAIAAAOC8hLC8gNC7xTAABoC8NbC78PC73fC72RAAAuAAE-C77BC76RAAAuAAE-AACQC8MDC8FfC8ABAACAC8EXC8DZAAAqAADcAABAC8LBC8KXC8JZAABiAADcAADOAACQAADAC8fRC8QPAAAuC8eDC8ZXC8YZC8VBAABiC8XfAAAqAACQAAB0C8dBC8cfAACAAABuAAAcAAAIAAAOAAACAAC-AACIDJRTDEiRC_vPC9ybC8pnAAGOC8rjAAAuC9RFC9AJC8vLAABOC83BC8yXAAFkC82NC81fAACSAADOAAA4C8_NC86HAAACC8-fC89XAAAsAABAAACQAAA4C9QNC9HBC9EXAAFkC9GfAACSAADOC9JDAAAEC9LZAAB0C9PHC9OLAAEQAAD8AAC2AAEUC9xHC9iJC9VLAABOC9hNC9cBC9ZXAAHqC9bfAAHmAADOC9gXC9ffAAAsAABcAAIcAAA4C9wNC9vLC9qBC9nXAAFmC9pfAAJEAADOC9uXC9tfAAAsAABcAAIcAAD8AAEUAACIC-mLC91jAAAuC-PFC94JAABOC-ONC97HAAEQC-FBC9-fAACSC-EXC-BDAAAEC-DZAAF0AAC2AABuC-NXC-MfC-JDAAAEC-LZAAAqAAC2AACQAAAcAAEUC-lHC-iNC-TnAAGoC-dXC-WDAAFKC-cZC-ZBAAFwC-bfAAAqAABcAABYC-hBC-gfAAJEAABuAACCC-kJAABOAAEUAACIC_uNC_lJC_KHC-rDAAGSC-3fC-uBAAHmC-wjAAAuC-yFAAACC-2XC-1ZAAAqAABYAACCC-5nAAIuC_JXC_CZC-9BAAAaC-_FAAACC_BjAAAuAABcC_IBC_FFAAACC_HjAAAuAABYAAGuAABuC_YBC_NjAAAuC_XFC_QfAACSC_WXC_TDAAAEC_VZAAF0AAC2AABuAACIC_kXC_bjAAAuC_jFC_eDAAAEC_iZC_hfAAAqAACQAAC2AACIAAAcC_pFC_ojAAAuAAD8C_tHC_sjAAAuAAD8AAAAAAAGDEhZDC0DDA_bC_0nAACuC_2FAACsDAcHDANNC_6LAAGwDAEXC_9BAABiC__fAAAqDADJDACjAACEAABcAAEqDAIBDAHfAACAAADODAMJDALjAACEAAIcAADCDAbLDAQJAABODAWfDATXAAAqDAVBAACAAAC6DAaBDAZXAABiAADOAAEkAAA4DA-jDAtLDAmfDAhXAAAqDAjJAABODAlBAACAAABADAsBDApJAABODArXAABiAADOAACQDA1fDAwXAAAqDA0JDAzBAACAAABAAAC-DA9BDA8JDA7NDA6XAABiAADOAAA4AAC-AACQAACIDB5LDBeXDBRjDBEBAABiDBOHDBHNAAGQDBJFAABSDBLJAABODBNfAAAqAAEkDBQfAAAqAACQDBTBAABiDBVfAAAqDBdHDBYJAABODBcNDBbFAAEQAABcAAEUAACQDB0HDBzfDBqjDBjNAAGQDBlBAACADBnFAABSDBpJAABOAAC6DBsBAACADByFDBvJAABODBxNAAEQAAEUAACCAABuDB4BDB3fAACAAABuAAAcDCzNDCaXDCNjDB-FAABSDCGHDCBJAACEDCDBAABiDCFfAAAqAAEqDCMJDCJBAABiDCLfAAAqAACQAAAADCZJDCQBAABiDCWHDCTFAAACDCVfAAAqAABcDCYfAAAqAACQAAD8DCuHDCdnAAC0DCtfDCmjDChBAACADCjFAABSDClJAACEAACkDCoBAACADCsFDCrJAAACAAD8AACCAABuDCyBDCxfAACAAABuAAAcAAAGDDmLDDdjDDCnDC5bAACuDDBHDC8NAAIEDC-FAAFgDDAJAABOAABWAAAmDDQXDDFfAAAqDDPBDDOHDDJNAAGWDDLFAAFMDDNJAABOAABWAAAmAAFODDcBDDbfDDaHDDVJAABODDXFAABcDDZNAAGaAABWAAAmAADOAAEwDDlFDDkHDDhJAABODDjNAAEQAAEUAAAmAAHwDEgNDEFFDEEHDDxnDDsbAAAODDujAAFgDDwJAAACAAD8DD7XDD4BDD1jAAFMDD3JAAACAAD8DD6fAAAqAAFODEDfDD-JAAACDECjDEBBAABcAAEwAAD8AADOAAAmDEfjDEYJDEJnAAFCDERXDEMfAAAqDEQBDEPHAAGUAAAmAAFODEXBDEWfDEVHAAB-AAAmAADOAAEwDEeHDEdbDEcnAACuAADoAAHGAAAmAAHwAAA4AACoDJQjDG_FDF0bDEtnDEoDAABSDEqHAAFgDEsPAAGOAAAmDFXLDEwDAABSDFGPDE7fDE0JAAF4DE2XAAAsDE4BAABcDE6ZAAB0AABiDE9ZAAB0DFFBDFAJAAF4DFEHDFDNAAF2AAAUAAC2AAGuDFQBDFPZDFKXAAFMDFMJAAB2DFOfAABcAADOAACoDFWfDFVXDFUZAAAqAACoAAEwAAFODFlfDFkJDFbDAABSDFjNDFeHAAACDFiZDFhPAAB0AAAmAAC2AAA4AAA8DFzJDFyNDFpHAAACDFxBDFsDAABSDFwZDFvPAAB0AAAmAAC2AACQAAA4AAA8DGmLDGPPDF8HDF5JAAF4DF7NAAF2AAAUDGGBDF_fAABcDGFXDGCDAABSDGEZAAFMAAC2AABuDGOXDGJDAABSDGNZDGMfAAAqAACQAAC2AAAcDGlZDGcXDGTDAABSDGVBAAFMDGbHDGYfAAAqDGanAAFgAAFOAAAmDGkfDGfBAABcDGjHDGiDAABSAAEwAAAcAABuAAAoDG-NDG9JDGqHAAACDG0BDGtDAABSDGzZDGwfAABcDGyXAAFMAABuAAC2DG8XDG3DAABSDG7ZDG6fAAAqAACQAAC2AAAcAAA8AAAGDIdJDHqbDHHnDHEPAAGODHGZAACuAACoDHhBDHUPDHLLAAF4DHTNDHSHDHPXAAH-DHRfAAB-AADOAAAiAAA4DHgDDHfZDHYXAABiDHaLAAB2DHeNDHdHAACEAAAiAAA4AACoAAAEDHpfDHoXDHlZAAAqDHnPAAAsAACoAAIaAAHgDIIZDIDBDH0NDHzHDHwfAAB-DHyXAAGUAABuAAAiDICLDH7fDH4DAACADH6PAAF4AAAEDIBXDH-DAABiDIAPAAF4AAAEAABuAAAGDIHXDIGfAAAqAAHgAAG-DIcPDIbDDISBDINLAAF4DIRNDIQHAACEAAAiAAAGDIaXDIZHDIWNAACEDIYLAAF4AAAGAAAiAAG-AAHkAAAoDJPLDI-BDIvDDIuHDIjnAAC0DInPDImNAAFKAAAUDItZDIqXAABiDIsfAACAAADOAACoAAAiDI9ZDI8PDIzbAAB0DI7NDI6HDI3fAAJEDI5XAAFwAABuAAAiAAAUAAAEAAImDJOXDJNfDJCZAAAqDJMDDJLPDJKHDJHnAAC0DJJNAAFKAAAUAAAiAACoAAImAAHgAAIaAAA8AACqAAA-DYqZDUxPDPSDDKZbDJcnDJZTAAB0DJbVAAEMAAA-DJeTAAB0DKYVDKFNDJiHAAAmDJyFDJlRAAAEDJrBDJoJAABWDJqLAAHAAABODJxfDJuJAABWDJwLAAHAAABOAACQDKEjDJ7BDJ2LAAHADJ6JDJ5RAAAUAAE-AAC-DKDfDKAJDJ_RAAAUAAE-DKCLAAHAAAC-AACQAACIDKPJDKOLDKJRAAEgDKLHAAAmDKNFAABqAAE-AAA4DKXjDKWRDKTFAAAEDKVHAAAmAAACAAD0AAEUAAA-DMfVDKcHAAAmDLiFDLFBDKuNDKhJAABWDKnjDKkfAABcDKmXAABiAABuDKpRAAAEDKtTDKsLAABoAAD8AADkDLELDKxRAAAEDK7TDK0XAABiDK6fDK3jAABcDK5JAACcAAEUAABuDLDjDLCJDK_fAABcDLBXAABiAABuAABKAADkAAAGDLhXDLUNDLLjDLKfAABeAACQDLNJAABWDLTLDLQRAAAEDLSTAABoAADkAAD8DLgLDLZjDLYfAABeAACQDLfJDLcRAAAEDLeTAACcAADkAAEUAAAGAAAcDMCBDL3LDL2jDLrRDLofAAEoDLqXAABiAABuDL1TDLyfDLvJAACMDLxNAABoAAACDL0XAABiAABuAAGiAACIDMBJDMANDL_jDL8fAACKDL-XAABiAABuAACIAAAGAAAADMeXDMTLDMSjDMJRDMIfAAAyAACQDMRTDMQfDMNJAACaDMPNAABoAAACAACQAAGiAACIDMdJDMcNDMbjDMYRAAAUDMafAACUAACQAACIAAAGAAAAAAAcDPRTDOALDNPXDM4RDMlFAAAEDMxjDMoJAABODMqBAABiDMsfAAAyDMwNDMvHAAFKAACQAAEkDM3HDM0NAAFKDM2JAABOAAEUAACIDNOjDM7BAABiDNFFDM-JAACcDNCHDNBNAAFKAAAUDNEfAABeAACQDNNfDNIJAACaDNMHDNLNAAFKAAAUAAAiAAHgAACqDNnRDNmfDNdBDNUjAAEoDNWJAABODNcNDNZHAAFKDNbFAAAEAACIAAEUDNlHDNgFAAAEDNiNAAFKDNkJAABOAAC6AAAcAABuDN1BDN0fDNzjDNsJAACMDNuFAABcDNyHDNxNAAFKAAAUAAAiAACqAABuDN_FDN-HDN9jDN6JAACcDN8NAAFKAAAUAACqAAAcAAG-DO6JDO5NDOgXDOPRDOGBAABiDOIHAAGSDOOfDOLjAAAyDONFAAAEAACIAACQDOfjDOYFDOTfAABeDOVHAAACDOXBAABiAACQDOaBAABiDOefDOdHAAHeAAAiAAHgAACqDOyBDOxfDOqjDOlFAABcDOnHAAB-DOpRAAEoAAAiDOwRDOtFAAAEDOvHAAGSAACIAACqAABuDO4HDO1FAAACDO3RAAGSAAG-AAAcAAAGDPQRDO9FAAAEDPPHDPONDPHXDPGjDPDBAABiDPFfAAAyAAEqAAD8DPNBDPMfDPLjAAEoAAD8AABuAACkAAAGAAAAAAA8AAA2DUwHDSRFDQKbDPdnDPYRAAGEDPajAAFgDPcVAAEMAACqDPfTAAB0DQJVDP0NDPrXDPkBAAAWDPmRAAAiDPqjDPpfAAH0AACAAADkDPtRAAAiDPzfDPwJAAACDPyLAAHAAABOAADODP2RAAAiDQIJDQHLDQAXDP7BAAAWDP_fDP-jAACYAADkAACADQGfDQFBDQEjAABcAADkAAC4AADOAAA4AAD0AAA-DRQVDQrNDQcXDQPBAAAWDQTjDQSfAAH0AACADQVJAAACDQbLDQYRAAAiDQaTAABoAADkAAD8DQqfDQpBDQgjAABcDQiJAAACDQkRAAAiDQoLDQnTAABoAADkAAD8AADGAABuDRPLDRCXDQvRAAAiDQ5JDQyBAAAWDQ0TAACmDQ4jDQ3fAAH0AACAAADkDRBTDRAjDQ9BAAAWDQ_fAAH0AACAAAEUAABKDROfDRNBDRGRAAAiDRIjAABcDRMJDRLTAACmAADkAAEUAADGAABuAAAGDSQTDR7LDRuXDRfRDRWBAAF0DRYNAAEQDRaJAABODRejDRdfAAAyAACAAAEUDRtjDRmBDRjJAAFyDRlNAAFwAAAUDRsfDRpJAACaDRrNAAF6AAAUAACAAACqDR6fDR5BDRyjAABcDR4RDR1JAABODR3NAAEQAAEUAACqAADGAABuDSPNDR-JAAACDSORDSHXDSGjDSDBAAF0DSFfAAAyAACAAAD8DSNBDSMfDSLjAABcAAD8AABuAADGAAA8AAAGAAA2DT9JDTWRDSrbDSYnDSXjAAFiAABSDSaLAAEgDSqNDSjBDSeXAAAaDSgVAAAUDSiTAAB0AAA-DSpXDSofDSnjAAAyAABSAACAAAC4AAA4DTFXDS4NDSvVAAAUDS3TDS2jDSzBAAAaDS1fAAAyAACAAABSAAA2DTELDS7TAABODTDVDTCjDS_BAAAWDTBfAAAyAACAAABSAAA2AAAGDTVBDTUfDTLNDTKjAAB-AABSDTTLDTOTAABODTSVDTRjAACwAABSAAA2AAAGAABuAADGDT8VDT7TDTabAAB0DTsBDTjNDTeXAAAWDTifDThjAAB-AABSAABuDTrLDTmXAAAWDTqfDTpjAAB8AABSAABuAAAGDT6XDTzNDTyjDTxfAACUAACAAABSDT5LDT4fDT3jAACaAABSAACAAAAGAADGAAHyAAJCDUvNDUuLDUZVDUCbAAHADUOBDUFTAABoDUNRDUIXAAAWDUMfDULjAACwAABSAABuAAHyDUYXDUXjDUURDUTfAAAyAACADUWTAABoAAHyAABSAADGDUtRDUsTDUdbAAB0DUlBDUgXAAFwDUkfDUjjAAGaAABSAABuDUrXDUqjDUpfAAAyAACAAABSAADGAAA-AAJCAADmAAEKAADIDYpVDYoTDXBHDWCRDVLbDU4nAAASDVCNDU7FAAAiDU9LAABoDU_JAAAUDVBDAAByAADmDVEFAAAiDVIJDVHLAABOAAA4DVKDAAByAAEKDVtNDVOFAAAiDVgjDVRJAAAUDVTLAABoDVbXDVaDDVXBAABiDVZfAAEmAAEqAADmDVfBDVefAACwAABuAACkDVmXDVjJAAAUDVlLAABoAAD8DVsBDVpJAAAUDVrLAABoAAD8AACCDWBLDVwFAAAiDVyJAABODWADDV_jDV6fDV3BAACwDV5XAAEmAAC6DV-XDV9BAABiAAEkAABuAAEUAAEKAAAGDW8JDWPbDWGnAAASDWIDAAByDWOFDWLLAACmDWNNAAACAAA4AAAEDWVFDWSNAAACDWULAACmAAAGDWrBDWgNDWfjDWafAAB-DWeXDWdDAABiAAAEAABuAAAuDWqLDWpDDWkXAABiDWofDWnjAAB8AAAuAABuAAAEAAAGDW7XDW6jDWzNDWyDDWxfAAHeAACSAAAEDW5LDW4DDW3fAAHcAACSAAAEAAAGAAAuAAB6DXANDW_LAABoAAEAAAHsDYnDDYWFDXVbDXGnAAASDXONDXJRAACsDXLJAABMDXNLAABoAAEADXSJDXRLAABqAAA4DXURAACsAAHsDX3NDXoXDXZBAABiDXbLAABoDXjJDXifDXfjAABeDXhRAAAUAAAuAACQDXnjDXmfAABeAACQAAD8DX2BDX1fDXyRDXtJAAAUDXvjAABcDXxLAABoAAD8DX0jAABcAAAuAABuAAAcDYVLDYIXDX7BAABiDYDJDYCfDX_RAABODYBjAABeAAAuAACQDYHjDYGfAABeAACQAAEUDYUBDYTfDYQRDYNjAABcDYPJAABOAAEUDYSjAABcAAAuAABuAAAcAAAGDYiJDYhjDYgRDYbnAAE0DYdLAABODYfNAAAUAAA4AAB4AACIDYmLDYlNAABoAAACAAC-AADIAADiAAEEAAGe"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1127
