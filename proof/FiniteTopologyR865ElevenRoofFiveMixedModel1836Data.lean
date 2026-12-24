module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1836

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1408, 1984, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 144, 257, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [68], [129], [130], [40, 528, 544, 1040, 1056], [257], [514], [132], [258], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨408, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨680, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨816, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨25936, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2384, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨28752, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98688, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196656, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨164272, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨409696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23043, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533840, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨536656, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787792, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592387, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346627, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨311760, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98347, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨311368, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410448, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98947, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨164480, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨164632, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨120960, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559232, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592043, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329219, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨30976, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22784, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163880, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411952, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨538880, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21195, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25800, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124491, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118856, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344779, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313624, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26208, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20579, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344163, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589923, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590539, ⟨[(1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557128, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2248, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨100939, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨667, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨98328, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨589904, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2643, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨2656, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨411816, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26195, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344144, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20936, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533704, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787656, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨537032, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13568, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨166112, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨184800, ⟨[(2,7), (4,7), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189664, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨951520, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨700896, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨771, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2309, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨655366, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590494, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26118, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21150, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344734, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197272, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨328856, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨296064, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨311942, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164325, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨25861, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨20485, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311685, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536581, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219648, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787717, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313472, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22680, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592024, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787811, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164227, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨346264, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536675, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨427, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨311779, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590598, ⟨[(2,6), (4,6), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21254, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344838, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589829, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344069, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198918, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨312032, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296216, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨217184, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307224, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨307584, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨396294, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨394499, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨119520, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨407814, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨405507, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨98381, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨657667, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨409606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13925, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨99045, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨166022, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨166174, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨559384, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411907, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163867, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨111744, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196709, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨312094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557854, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557085, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311325, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557445, ⟨[(1,6), (4,6), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557702, ⟨[(2,6), (4,6), (0,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406272, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨100485, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨100579, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨410373, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656133, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655789, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15440, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199248, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨113736, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨166472, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨655413, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657712, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657576, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2222, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [68]⟩⟩,
  .edge ⟨15365, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199173, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨2358, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨311734, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25910, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20534, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13910, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨196694, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨112206, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163918, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨2403, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨222560, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307843, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨309381, ⟨[(1,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨566400, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨199008, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨311989, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26165, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100680, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨311342, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787974, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2613, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨313896, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨539139, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821800, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197070, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨99150, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨718, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨23088, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344520, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405552, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨409653, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396341, ⟨[(1,6), (4,6), (1,7), (2,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨166069, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨2205, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [66]⟩⟩,
  .edge ⟨577560, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨869, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨197032, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨20910, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344494, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25774, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨408144, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨313883, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296475, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨408069, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨21344, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344928, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99112, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨186499, ⟨[(1,6), (2,6), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411803, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨407710, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨394395, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨184350, ⟨[(2,6), (4,6), (0,7), (1,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298013, ⟨[(1,6), (4,6), (0,7), (1,7), (3,8), (4,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨410269, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409683, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312019, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100654, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨410312, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329264, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨166429, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨166099, ⟨[(1,6), (2,6), (1,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨118830, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨124206, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330806, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,10), (3,10)], [68]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344118, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330757, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨298030, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨854, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨100534, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨852022, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨164685, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22699, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328875, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨346283, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198829, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨217094, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198814, ⟨[(2,6), (4,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨100560, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨312109, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330832, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨537350, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164310, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨559656, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296488, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨121384, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100909, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197325, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664835, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨675843, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨98992, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨346672, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405966, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨394446, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨410059, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (1,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189574, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨184710, ⟨[(2,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307277, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨296269, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨189771, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184395, ⟨[(1,6), (2,6), (0,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨599600, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨166219, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨124037, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25757, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821547, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819246, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨119430, ⟨[(2,6), (4,6), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589878, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99030, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BmkXAhvRAMQhAD3JAAGNAAAQAAInAADYABilAALdAADaAANVAADWAArjAAQLAAAWAASTAADUAAqbAAbDAAWFAADmAAYBAAAwAAaZAAAuAAC2AAlHAAefAAB2AAkFAAhBAACaAAjZAAAuAABmAAACAApPAAofAAAUAABuAAAIAABkABLfAAuPAAAUAAwHAAB2ABKbABDDAA6LAA1BAAAAAA3FAAFCAA5ZAAAuAAC2ABCTAA9BAACYAA_FAACuABBZAAAuAAC2AAAIABJFABGBAACaABIZAAAuAAHyAACcAABaABhHABOPAAAEABgbABZDABYTABTBAACYABVFAACuABXZAAAuAAC2AAA8ABfFABcBAACaABeZAAAuAAHyAACcAAFaAABuAC2fABlPAAAUABnHAAB2ACPTAB-FABrDAACuABtBAACaABvLAAAMAB3ZABydAABMAB2VAB1jAADUAAAaAACIAB9bAB8dAB7VAAAkAACIAABmAADOACAjAADUACODACLdACEZAABMACGBAACYACKVACJbAAAkAAC6AACIACNLAAAMAAAaAACcAC1VACkFACfdACUZAABMACeLACXDAAFCACZBAACaACbbAAAkACdjAAAWAAD6AAAIACjLACijAAAWAAGyAAAIAC0DACzLACoBAAAAACuZACrdAABMACtjAAAWAAGyACydACxbAAAkAAC6AAC2AAAIAAF0AACIAD2HAC5PAAAEADVTAC8jAADUAC-LAAAMADUVADTdADKFADDZAABMADFBAACaADHDAACuADJbAAAkAADOADSDADNZAABMADPBAACYADRbAAAkAAC6AAACAAAaAACUAD1jADmDADZFAADmADbLAAAWADldADkVADfZAABMADhBAAAwADjbAAAkAAC6AACqAADoAD0FADzVADwdADrZAABMADtBAACaADvbAAAkAAFWADyLAAAWAADoAACqAAEeAAA8AABuAGzBAD6FAACaAFKDAD9jAAAwAD_TAACYAEfdAEClAADaAEEZAABMAEUfAEHnAADYAEPLAEKNAAFSAEOVAENbAAAkAAAgAAC0AETbAESVAAAkAAC0AAF6AEeVAEXbAAAkAEdLAEaNAAFSAEcnAADYAAAgAAF6AAC0AExNAEinAADYAEqfAElPAAAUAEnHAAFiAEpLAAFSAAAIAEwPAEtHAABwAEvLAAFSAABOAAA8AE7lAE0nAADYAE6ZAE3VAADWAE5bAAAuAAEiAAAsAFDfAE-PAAAUAFCHAFBLAAA0AAAaAAGyAFJHAFIPAFHLAADQAAAaAAA8AAA2AF6dAFNlAADaAFPZAABMAFRnAADYAFnNAFmjAFdfAFWLAAFcAFYTAADUAFaHAAFiAFcPAAAUAAAIAFfLAAFcAFlHAFiPAABwAFkTAADUAAEeAAIUAACcAF5jAFqTAADUAF4VAFzHAFyLAFvPAAGIAFxbAAAkAAAgAAACAF3fAF2PAAAUAAF0AABuAAFmAACcAF8nAADYAGYNAGXjAGATAADUAGIfAGDPAAAUAGFHAAFiAGHLAAFcAAAIAGWPAGLHAABwAGNLAAFcAGVlAGUZAGRVAADWAGTbAAAuAACgAAFIAAFkAAEeAACcAGyZAGxjAGcTAADUAGkPAGffAAAUAGjHAGiLAAGIAAACAABuAGwHAGrVAGqfAGpLAABOAAACAAEeAGvfAGuLAABOAAACAAEeAAF0AACcAAAsAI3dAG2ZAABMAG4lAADaAG6nAADYAHsjAHTNAG-LAAFcAHGfAHBHAAFiAHDTAADUAHFPAAAUAAAIAHSDAHJFAADmAHRHAHMPAABwAHQVAHPbAAAkAAC6AACqAAEYAAAAAHrFAHWDAADmAHqbAHhfAHaPAAAUAHeHAHdLAABOAAAAAHgTAADUAAB0AHpHAHoLAHlPAAGIAHnVAAAkAACqAAAAAABuAAAgAAAKAIkbAIJfAIAFAH1DAHyTAACuAH0VAAAkAAC0AH3PAAAUAH5VAAAkAH_HAH-LAH9TAAGcAAC0AAAAAAGkAIINAIHLAIETAAB8AIGVAAAkAAC0AAE2AAAKAIbHAIMVAAAkAIaPAIVFAIUTAIRDAACuAITLAAAIAAAAAAC0AIZLAIYTAAAIAAC0AAE2AACqAIjDAIiFAIfTAACuAIhVAAAkAAC0AAEYAAEOAI2DAI1FAIsfAIrNAIqLAAACAAF6AAAgAI0HAIvTAACuAIzPAIyLAAE8AAF6AAA8AADuAAC6AAD6AKvNAI6nAADYAJ0FAJVDAI-jAADmAJATAACuAJOfAJDHAAFiAJJVAJGPAAAUAJILAAACAAAIAJLLAAACAJNPAAAUAAAIAJUPAJRHAABwAJTLAAACAABOAAA8AJZjAJYLAAFcAAAAAJjfAJcPAAAUAJeHAAFiAJiTAJhLAAB8AAAAAAB0AJzHAJmPAABwAJuVAJtZAJsLAJrTAAB8AAA8AAAAAAHyAJyTAJxLAAB8AAAAAAA8AAEOAKQjAJ_fAJ4LAAFcAJ6TAADUAJ8PAAAUAJ-HAAFiAAAIAKPHAKCLAAFcAKOZAKFTAADUAKHPAABwAKNlAKKVAADWAKMbAAAuAAFaAAFeAAC2AAEYAKuDAKlfAKkLAKVHAAFiAKjZAKYPAAAUAKaTAAB8AKeVAKdlAADWAAGqAKibAKhlAAAuAAC0AAEiAAC2AAE2AKtHAKsLAKpPAABwAKrTAAB8AAA8AAE2AAEYAACcAMPZAKynAADYAMOFALZlAK2VAADWAK4bAAAuALMTALDPAK8fAAAUAK-DAACuALCHALBLAAAIAAAAAABuALLHALGDAACuALKLALJfAAGcAAFaAAAAAABaALSPALRDALQjAADmAAEiAACAALYHALXjALWDAADmAACAAAEiAABaALxjALmfALdPAAAUALfDAADmALjHALiLAABOAAAAALlTAADUAAB0ALwHALpDAADmALrTAADUALvPALuLAAGIAAAAAAGuAAA2AL_fAL-DAL1TAACuAL9VAL4PAAAUAL8HAL7LAAGwAAAaAAGyAAC0AAGsAMNHAMMLAMFTAMEDAACuAAGsAMLVAMKDAMJPAAE8AAA8AAGsAAC0AAAaAAA2AAAKAAAsAW0JAMTNAAAQAQnBAMWFAACaAOWDANZjAManAAD-AMydAMdlAAEMAMfZAABMAMpHAMiPAAAEAMkfAAEOAMoVAMnbAAAkAAAuAACqAMxfAMsPAADKAMuLAAAAAMwTAACYAAAIAABuANIHAM1fAAEOAM3PAAAEAM5TAACYANHZANAVAM9lAAD0AM_LAAAAAADoANCLAAAAANGbANFlAAD6AACqAABkAAHMANYfANLPAADKANRVANOTAACYANQLAAAAAAAIANXbANULAAAAANWTAACYAAAIAABaAABuANbTAACYAN5dANkVANfbAAAkANhlAABIANjZAABMAAAuANuPANnHAAAEANrfANqlAADCAAC0ANtLAAAAAABOAN4fAN1HANyZAABMAN0lAABiAAC0AN3LAAAAAAAIAAA8AN7LAAAAAORfAOQlAOHVAOAnAABYAOGZAODHAADqAOFPAACqAAAIAADsAOPbAOOZAOLHAADuAONPAADwAAAIAADsAABkAAAaAOVPAOUHAAAEAABOAAA8AP2dAPHnAOaZAABMAOwlAOdVAABIAOvLAOgjAABQAOofAOjHAABiAOlPAABCAOnTAAAMAAF0AOuHAOrPAAAEAOtTAAAMAAA8AAFQAAACAPGLAOzjAAE4AO9HAO2PAAAEAO4fAAEKAO8VAO7bAAAkAAAuAACqAPBVAPAbAAAkAAAuAPFPAPETAAAMAAC0AAH6AAACAPhHAPSlAPLfAABiAPNPAAAEAPRTAPQjAAC-AACcAAEeAPUZAABMAPWPAAAEAPaVAPZbAAAkAAAuAPgfAPfTAPeLAAAMAAACAAFmAACqAP1fAPqlAPlPAADCAPpTAPojAAC-AACcAAF0APuTAPtLAAAMAAACAP0VAPxZAABMAPzbAAAkAAAuAAFmAABuAQOjAP7nAP6LAAE4AAACAQFfAQELAP_TAAAMAQBHAABOAQDPAAAYAAF0AAACAQNHAQIPAAAEAQMTAQLLAAAMAAACAAEeAABuAQefAQdnAQclAQTVAABYAQVHAAEKAQbLAQYPAABCAQaTAAAMAAF0AAACAAEAAACcAQmHAQhPAAAEAQlTAQkLAAAMAAACAAA8AAFQAThdAQqZAABMASAlARJfAQuHAABiAQwPAADCAQ2jAQzTAAC-AQ1LAABQAAAIARAFAQ_DAQ6VAABIAQ8TAACuAQ-LAAFCAAAIAAAwARInARDVAABIARHLARGTAAAMAAHuAAESAADiARljARenARNVAABIARPLAABQARRTAAAoARZFARUDAACcARYPARXHAAAEAAA0AAA6ARdPARcHAAAEAAD8AAEEARkFARhDAAEAARjLAABQAABqAADiARzFARyDARpVAABIARrLAAFCARxHARuPAAAEARwTAACuAAA8AABOAAAwAR_nAR2VAABIAR-HAR9LAR6PAAAEAR8TAAAMAAA8AAESAAD8AADiAS-nASfjASMfASFTAAAoASHLAAE4ASJPAABCASLHAAEKAAAIASOTAAAoASQLAAE4ASYPASTHAAAEASXFASWDAACcAAA0AAD8ASeDASdVAScbAAAkAAAuAACqAAA6AS9DASsfASnTASkFAACuASmLAAAMAAESASrVASqbAAAkAAAuAAC0AS0FASvTAACuASzVASybAAAkAAAuAAC0AS8HAS3PAAAEAS7VAS6bAAAkAAAuAACqAAD8AAAwATgFATXDATWbATDVAAAkATNHATGPAAAEATITAACuATMfATLjAAEIAAC0AACqATPTAACuATVfATUPATTjAAEGAAC0AACIAABuAAAuATfbATaVAAAkATeTATdLAAAMAABqAABGAAAuAADiAV1FAVCDAT7nATmjAACcAToLAAFCAT0fATrTAACuATzlATuVAABYATwHAAEKATyPAABCAAAIAAAaAT2TAACuAT6PAT5HAAAEAABOAAA8AUhHAT-LAAFCAUQjAUBfAAEIAUPZAUKlAUFbAAD4AUHVAADyAUJPAAAEAAFaAUMPAAAEAUOTAACuAADoAAHMAUgZAUflAUUPAAAEAUWTAACuAUaVAUZfAADqAAA8AUebAUdfAADuAAA8AABkAAAaAADsAVBfAUkLAAFCAUwjAUnPAAEGAUrVAUqTAACuAAAIAUvbAUuTAACuAAAIAABaAVAZAUzTAACuAU5VAU4PAU3lAACqAAAaAAAIAU_PAU-bAU9lAADwAAAaAABkAAAIAADsAABuAVcLAVHnAVGjAAE4AAAwAVRHAVQjAVLfAABOAVNPAAAEAVPTAAAMAAA6AAAwAVbZAVUTAAAMAVaPAVZfAVYjAAAYAAAwAABuAABsAAHMAV0ZAVzlAVynAVhVAABYAVpfAVkbAABUAVmHAAEKAVoPAABCAABaAVxHAVwjAVtTAAAoAVvPAAAEAAA6AAAwAAA0AABqAABoAABmAWznAWYLAWDfAV6jAAE4AWClAV9HAAEKAV_PAABCAWBTAAAMAAHuAADkAWXHAWGjAAE4AWIPAAAEAWWDAWRVAWQZAWNbAABSAWPTAAAMAAA8AAC2AWVlAWUTAAAMAAA8AACqAAAwAAD8AWofAWnjAWcTAAAoAWgVAWflAABYAADkAWmDAWlbAWkZAABUAAC2AABkAAACAAESAWyDAWxjAWsTAAAoAWwPAWvHAAAEAAD8AAEEAAESAAACAADiAbgBAZbdAW4ZAABMAYilAXljAW8DAAEMAW-TAAC-AXMPAXBfAADCAXDVAABIAXLHAXGNAABwAXILAAB-AXKFAACaAAACAAB2AXOVAABIAXefAXVNAXSHAAA2AXULAAAaAAAIAXXFAACaAXdnAXcHAXbLAABOAAACAAF0AAB4AXgFAACaAXkNAXjLAAAaAAH0AAIaAYJfAXoFAACaAX-nAXrVAABIAX9LAX0HAXvTAAFqAXxNAAA2AXzDAAISAAFMAX2PAABCAX8TAX5DAACYAX7NAAB8AAFMAACmAAAWAYINAYHLAYCPAADCAYETAAB8AYGDAAFSAACcAAAWAAB4AYLVAABIAYhLAYUNAYPTAAB8AYTPAYSHAABwAAB2AAA8AYgnAYXFAACaAYfDAYeHAYbPAADQAYdTAACYAAA8AAB2AAFMAAB4AAAWAZabAYlVAAAkAY7TAYoFAACaAYqDAACYAY2nAYtjAAAoAY1NAYyHAYxLAAB8AAAWAY0LAAB8AAAWAAFMAY6LAY5NAAB8AAB4AAHKAZRPAZQLAZPjAZGHAZBDAADQAZDnAAE6AZFNAABwAAB4AZOfAZJDAADKAZLFAACaAZNnAABCAAFmAAB2AAC0AAG0AZZHAZYfAZXjAZWLAABOAAG0AAC0AACqAACoAAAuAazNAZeFAACaAZ4DAZlnAZijAAD-AZkLAAFSAAAWAZnLAAFSAZ3jAZwfAZrTAACYAZtPAADKAZvHAAIMAAAIAZyTAACYAZ2HAZ1PAABwAAH0AAB2AAAWAagnAaNHAZ8PAABwAZ-fAABuAaETAaBjAAAoAaDLAAB8AAAWAaMlAaLZAaIVAABYAaKbAABUAACgAAIWAACsAaffAaQPAABCAaWTAaTjAAAoAaVLAAB8AAAWAaelAadZAaaVAABYAacbAABUAACgAACiAACkAAB2AayLAajTAAB8AarPAaqjAanfAACOAapHAABwAAB2AACcAaxfAawjAavHAABOAACeAACcAAEeAAIYAbfnAbEjAa3DAAD-Aa5FAACaAbDZAa8TAAAoAbClAa_VAABYAbBbAABUAACgAACCAAAsAbeZAbHFAACaAbdlAbcDAbLbAABUAbbLAbUHAbPfAAISAbRPAADQAbTTAACYAAA8AbYPAbXfAABCAAB2AbaTAACYAACmAAAWAAFMAACCAAAsAAB4AfYdAeXnAc0jAblTAAAoAb9PAbofAABCAb8HAbxVAbsbAAAkAbulAABIAbwZAABMAAAuAbzZAABMAb1LAAE6Ab7DAb4FAACcAb6NAABwAAAKAAAAAAB2AcRVAcAbAAAkAcClAABIAcMfAcHHAcGZAABMAAAuAcLDAcKZAABMAAAuAAB0AcQDAcPZAABMAAAuAAA6AcpfAccHAcVNAABuAcXLAABOAcbDAcaFAACcAAAKAAAAAcoDAcnlAcgFAACcAciZAABMAcmLAclNAAAaAAAKAAAIAACoAAB0AczDAcylActFAACcAcxLAcwNAAAaAAAKAAH0AACqAAA6Ad4fAdTlAc4PAABCAdSLAdFHAc8TAAFqAc-VAABIAdANAAA2AdEDAdDFAAFkAAAKAAAwAdHVAABIAdRTAdKZAABMAdQDAdNFAACuAdPNAAB8AAAKAAAwAACmAAAWAdlbAdWVAAAkAdkTAdZZAABKAdjLAdcHAAHmAdiDAdfFAACuAdhNAAB8AAAKAAAwAAAWAAC0Ad3DAd2LAdtTAdqFAACuAdsNAAB8AAAKAdvPAABCAd1HAdyNAABuAd0ZAABMAAAuAACmAAAWAAAwAeWHAeBVAd8bAAAkAd-lAABIAeAZAABMAAAuAeDZAABMAeVLAeMPAeLDAeIFAAE8AeKNAABwAAAKAAAwAeUTAeTDAeQFAACuAeSNAAB8AAAKAAAwAAA8AAAWAAB2AfXFAfADAebTAACuAetlAeejAAEAAemPAejHAeiLAAE8AAAWAelfAADCAAB2AesfAerLAeqHAAFkAACmAAAWAAA8AezVAewZAABMAeybAAAkAAAuAe_LAe4PAe3NAAACAAB4Ae-HAe9fAe8jAABOAAC0AACqAACoAAG0AfWLAfVNAfETAAB8AfMPAfLjAfIfAACOAfKHAABwAAB2AAAwAfUjAfPlAAAaAfTfAfSHAABOAAB0AAA6AAAwAAB4AAAAAADiAhCNAgTFAf6DAfpnAfeTAACuAfkPAfhHAABwAfjfAABCAAB2AfmjAACcAfoLAAACAAAWAfrLAAACAf5jAfuTAACuAf0fAfxPAAEGAfzHAAFQAAAIAf4HAf3PAABwAAH0AAB2AAAWAgSjAgBTAf-nAAAoAgALAAB8AAAAAgLPAgEHAABwAgKfAgHnAABCAgJLAACOAAAAAAB2AgRfAgQHAgPLAABOAAAAAAB0AAA6AAAwAhBnAhAlAgrfAgYPAABCAgeTAgbjAAAoAgdLAAB8AAAWAggHAABuAgqDAgjVAABYAgpLAgoZAgnbAABUAAIQAAC2AAAIAAB0Ag_HAguPAABwAg2TAgxVAABYAg1ZAg0bAABUAAIOAAC2Ag-DAg5VAABYAg9bAg8ZAABUAAC2AAIOAAA6AAB2AADkAADiAhuFAhfDAhenAhHjAACcAhdlAhcZAhLTAACuAhTPAhOfAABCAhSLAhRHAAE8AAB2AAAWAhbLAhaHAhXVAABYAhZfAAIUAAA8AACmAAAWAAAsAACCAAB4AhtZAhslAhrnAhkVAABYAhqjAhnTAAAoAhpbAABUAACAAAAwAAB4AACCAAAsAAAKBBtTAtePAldfAimHAh1LAAAIAh3NAABwAiHJAh6hAAB2AiABAh9FAAGCAh_DAAB0AAACAiCnAABCAiGDAiFFAACuAADiAABqAiJnAABCAilhAiadAiNlAADCAiVBAiQZAABAAiSFAAEkAiUDAAA6AAACAiZDAiYFAACuAAAKAAAAAigBAidFAAEkAifDAAA6AAACAikFAijDAACuAAAAAAAKAAB4AiojAAA8AkKhAjfDAisBAAA6AiuFAACuAjAdAixlAADCAiznAABCAi7JAi2ZAABAAi6VAi5bAAAkAAC6AADAAi_NAi-LAAB8AAE2AAAKAjYJAjNVAjEnAABCAjGNAAHcAjMZAjJlAACqAjLLAAH0AAAaAAC2AjPNAAHcAjXZAjSLAAH0AjWlAjVbAAAuAACyAAAaAAC2AjeNAjbnAABCAjdLAAB8AAE2AAAKAjvdAjilAADCAjkZAABAAjmnAABCAjqBAjpFAAEkAACcAjubAjtVAAAkAAD0AAD6AjxnAABCAkJFAj0BAAEkAj6NAj3JAAHcAj5LAAB8AAAAAkIZAkDVAj-lAACqAkCJAkBLAAH0AAAaAAGsAkHlAkGbAAAuAAHwAAD0AAHyAACcAkMnAABCAkmdAkPlAADCAkhBAkcJAkXZAkUFAAC2AkWDAAAcAACcAkbVAkabAAAkAAAuAADWAkgNAkfLAAB8AAAWAAB4AklDAkkFAACuAADiAAAwAlGFAkzNAkqDAACuAkyBAkxZAkuJAAAKAkwLAAB8AAAWAAHMAAAwAlFJAk2DAACuAlEBAlDZAlAlAk7VAACqAk9LAAFoAk_bAAFYAAFUAlCLAAFoAAAaAAHMAAAwAAB4AlcBAlbDAlONAlLJAAB6AlNLAAB8AAAWAlaJAlRLAAAAAlZZAlYlAlVVAACqAlXbAAFWAAFUAAAaAADsAAB4AACcAADiApfHAlgNAABwAnCJAljLAAAIAmjhAmEDAlnFAACuAlpBAAB0Al1dAlslAADMAlunAADGAlwZAADEAl0VAlzbAAAkAAC6AADAAl3nAADGAl9VAl6lAACoAl8jAACmAAAaAmDZAmClAmBbAAAuAACyAADAAAC2AmGjAACmAmWlAmJdAADMAmLnAADGAmVFAmOBAAGCAmUZAmRVAACoAmTbAAAuAAHwAABmAAACAmiFAmZBAAGCAmhdAmgVAmdZAADEAmfbAAAkAAD6AAD0AAAaAAACAmpBAmmFAAGCAmoDAAB0AAACAm9DAmsFAACuAm4dAmzVAmynAmxjAAAoAAESAADiAm3lAm2jAAC-AAESAADWAm8jAm7nAAAoAADiAAESAnBjAnAnAAAoAABqAAAwAn-nAnFjAAAoAnvdAnYDAnVBAnKhAAAmAnQVAnNbAAAkAnPLAAAIAAAWAnSZAAAcAnULAAAIAAAWAnXFAACuAAAKAnshAnlBAncFAADiAniVAnfbAAAkAnhLAAAIAAACAnkLAAAIAAACAnpVAnoLAAAIAAAAAnrLAAAIAAAAAnuLAAAIAAAWAnxLAAAIAn9hAn4BAn1FAADiAn3DAAAmAAACAn8DAn7FAACuAAAKAAAAAAAWAoydAobFAoCDAACuAoQVAoFlAABIAoPhAoMBAoJZAAC2AoLbAAAkAAAgAoOLAAAIAAAAAAB4AoalAoZhAoUBAADkAoYbAoXLAAAIAAAAAAAeAAB4AAAiAoxBAowhAojlAogDAAAqAoijAAC-AACcAorDAomZAAAcAoqbAopVAAAkAAAiAAAgAovVAouLAAAIAAACAAAiAAB4AAAKApehApJFApIZApDVAo-BAo5lAAHCAo7LAAAIAo9jAAFAAAAaApADAACuApCLAAAIAAAAApHbApGlAAAuAAAiAAAOAAAsApdBApcZApZDApUVApPlAABGApRLAAAIApTjAAAwAAAaApYbApXlAAAuAAAiAAAOApbLAAAIAAACAAAsAAAKAAB4ArhJAqSNApjLAAB8AqRjApmhAAEwAp-lAppVAAC0AprdAAC-ApxFApuDAACuApwBAAAKAAA0Ap5ZAp0bAAGQAp4BAp3DAAB6AAG8AACyAp9BAp8DAAB6AAG6AAC2AqAnAAAoAqMFAqHZAqEBAAAKAqGDAACuAAA0AqJDAACuAqLBAAAKAAA0AqQBAqPDAAB6AAIUAADiAABOAqWjAqVnAAAoAABuAq4DAq3LAqaFAACuAqcBAAAAAqsdAqnVAqmnAqhlAABIAqjbAAAkAqlZAAF2AAICAABuAqrhAqqlAAH2AAIEAAD8Aq2hAq1lAqwVAAG0Aq0ZAqzbAAAuAACyAAC2AAA2AAD8AABOArgFAq9BAq8LAAFoAABOArRdArIVArHLArClAABIArEbAAAkArGZAAF2AAD6AABOArQLArPhArMZAAF2ArOlAAH2AAD0AAAwAABOArfLAreZArdlArYVArXhAAG0AAAwArcbArbhAAAuAAAwAAIGAAA2AAIIAABOAAFQAs1lAsCjArldAAC-ArnnAAAoAsBNAryFArxhArsBAAFAAruDAACuArwLAAB8AAAAAAB2AsABAr_hAr-ZAr3DAAAwAr5LAAB8Ar7VAAC0Ar9bAAAuAAFGAAGEAAB2AAEYAABuAs0hAshBAsSdAsHDAAAqAsJFAADkAsRnAsMVAABIAsQLAsPNAAB8AAFQAABOAACcAscnAsVDAAAmAsXFAADiAsbNAsaLAAB8AABOAAFQAsgNAsfLAAB8AABOAABuAszDAskFAACuAsynAsnVAABYAstZAssNAsrLAAB8AABOAAAKAsxNAswLAAB8AABOAAAKAAEYAAEOAAB2AtJNAs4LAAB8AtIhAtHjAs8nAAAoAtCFAs_BAAFAAtBDAACuAAAAAtGBAtFDAAAwAAIUAAEYAABOAAB2AtddAtcnAtbhAtOjAAAoAtWBAtRZAAHMAtVbAtUVAAAkAADqAADuAtaDAtZFAACuAAAKAAEOAAB2AABuAAA2A3iVAvnlAtijAAC0AuihAuBJAtmLAAG0AtoNAAHgAtuBAtrFAAHCAttDAABGAAACAt6FAtxDAACuAtzdAABIAt5ZAt4HAt3fAAB2AADKAADQAABmAt8nAABYAuAHAt_fAAB2AACwAAAGAuLBAuEdAABIAuGnAABYAuIFAAHCAuKDAABGAACcAuNnAABYAubFAuQDAACuAuaLAuTdAABIAuZZAuYHAuXfAAHoAADKAAAEAAHyAAAAAuhfAugLAufNAAB8AAAKAAE2AAEcAvALAu_fAumHAAHoAuoNAAB8Au2FAurdAABIAutnAABYAu1ZAu0JAuxBAAFoAuzDAACuAAAwAAAEAACEAu4nAABYAu-JAu9BAu8DAAAAAACcAAAGAAAEAAAUAvQDAvPJAvEdAABIAvGnAABYAvIFAACuAvOBAvNHAvMfAAGUAAAUAAGIAADiAAAWAvmBAvlJAvUdAABIAvgFAvdZAvYbAAE-AvcHAvbfAAGoAAAUAAGIAvfNAAAKAADsAvkZAvjnAABYAACcAAHYAAAWAAAwAyzNAxqJAwbhAv0BAvtFAAAKAvvDAAB6AvxjAAEwAvznAAB4AACcAv2nAAB4Av4jAAEwAwKFAv7DAACuAwFZAv-dAAAsAwEfAwBHAAB2AwDLAAB8AADQAADKAwJbAwIdAAAkAAHyAAD6AwQdAwNZAAAsAwPbAAAkAAC6AwaDAwZfAwYZAwVHAAB2AwXLAAB8AAEsAAC2AAC4AACcAw9bAwedAAAkAwuFAwhBAAAKAwjnAABSAwlDAACuAwtjAwoLAAB8AwsHAwrZAAEuAAHMAADQAAAwAwwnAABSAw8BAwzDAAB6Aw7jAw2LAAB8Aw6HAw5ZAAEuAAHMAAGMAACcAADiAxTBAxAFAAAKAxSZAxDDAAB6AxFLAAB8AxNjAxMfAxJHAAE0AxLdAAAsAAGMAAAUAxRHAxQdAAAsAAEAAAGIAAAuAxpZAxWLAAB8AxofAxhHAxajAAE0AxcdAAAsAxgFAxfDAACuAAAwAADkAxnDAxkFAACuAxmdAAAsAADkAADQAAAUAAAuAxsLAAB8AyYjAxvnAAAoAx_FAxyDAACuAx-HAx9BAx2hAAFAAx6ZAx5fAAE0AAAUAx8fAAE0AAAUAAAAAAAEAyPhAyOHAyDfAAE0AyNBAyGDAAAwAyMdAyJZAAC8AyLbAAAkAADwAAFEAAEcAAAEAyXDAyWfAyVBAyUHAAE0AAAEAADiAAAUAAHKAyyfAyxhAymBAylHAyeDAAByAygFAAD8AykdAyjnAABuAACcAAEAAAAEAywDAypFAACuAyvnAyudAytHAABuAAAEAAF8AAE2AAAAAAAWAAAYA1XdAz6FAy3bAAAkAznZAzMhAy7BAAC2Ay9DAACuAy_jAAC8AzLfAzGHAzDJAAB2AzFLAAHqAAAAAzKJAzJLAAF2AADQAAAEAADKAzaJAzPBAAC2AzRDAACuAzTLAAF2AzZHAzYfAzXnAAGEAABqAAAUAADQAzcDAACuAzeBAAC2AzmLAzlfAzkHAzjjAABOAAAwAAAEAAAUAAAAAzxnAzwhAzrBAADiAztDAACuAzvjAAAoAAD6AAAuAz5JAz4fAz3HAz2hAAB2AAAuAACKAADwAAAgA0mnAz9jAAAoA0PhA0AbAAAkA0CZAAHMA0OfA0JHA0GLAAHmA0IJAAB2AAF6A0NBA0MDAAAmAAH4AAAGAADwA0bHA0SbAAAkA0afA0VLAAHmA0ZJA0YZAAGEAAAuAAAWAAAUA0lDA0kBA0fbAAAkA0jJA0iLAAAAAAGIAAAEAAAGAAFwA1OBA01DA0qZAAAcA0sbAAAkA00JA0zfA0yHA0xhAAB2AAAuAACKAADwAAAgA1DJA1CjA1BLA06hAAAWA1AfA09ZAAF2A0_bAAAkAAAuAAAUAAACAACcA1NhA1MjA1LHA1IZAAC8A1KbAAAkAAAgAAAEAACcAAB4A1WhA1VHA1UJA1TfAAB2AAEcAAAKAAAGAADiA2tJA2GFA1xhA1iBA1dnAADiA1fLAAFoA1hjAAFAAAAaA1kDAACuA1sjA1nLAAAWA1rHA1qfAAB2AADSAADQA1wHA1vfAAB2AADKAAH8A2FHA1-jA11nAAAoA19fA14BAAG2A16DAACuA18LAABOAABoAAAUA2ELA2BBAAFoA2DDAACuAAAwAAAaAAF4A2mBA2hjA2WhA2LnAAAoA2RHA2ODAAAwA2QLAAAWAAACA2TDAAAwA2VLAAAWAAACA2gHA2ZnAAAoA2ffA2cDAAEOA2eLAABOAAACAAAUAAF4A2lDA2kLAAAAAAAaAAEAA2shA2rfA2qHAAB2AAAGAAC4AADkA3hhA3UBA3TZA28FA2znAADiA27fA22jAAFAA26HA25LAAHsAAAaAAAEAAAyA3IDA2_nAAAmA3HfA3GHA3DLAAA0A3FjAAAwAAAaAAAEAAAyA3SfA3RjA3MnAAAoA3QHA3PLAABOAAACAAAEAAEAAAAyAAAsA3gFA3XDAACuA3fjA3eHA3dLA3cfAABOAAAyAAAAAAAEAAGsAAAKAACCA7sNA6JhA4mJA4BBA3oDAAB6A3qFAAAKA3sjAAEwA32dA3vZAAAsA3xlAACCA31fA30nAAB4AACcAACqA36fA35nAAB4AACcA4AbA3_lA3-ZAAAuAAIAAACqAAH-A4DjAAEwA4FnAAB4A4XDA4IFAACuA4WfA4PdA4MZAAAsA4OlAACCAADAA4VZA4SHAAB2A4ULAAB8AAEsAAC2AAEcA4lfA4cdA4blAACCAAD0A4kFA4jZA4gHAAB2A4iLAAB8AADQAAHyAACcAADKA5gBA4xDA4qjAAAwA4sLAAB8A4wfA4vHAAByAAAEAAAYA49FA40jAAFAA44fA43HAAD8AAAEA48lA47LAAB8AAAYAACqA5RfA5QHA5BLAAB8A5JdA5EjAAE0A5GZAABeA5InAABuAACcA5LjAAE0A5PZA5OnAABuAACcAAFIAAAEA5djA5clA5VdAAC-A5XLAAB8A5bbA5aZAAAuAAFIAAFGAACqA5fLAAB8AAAYA5ufA5tHA5kLAAB8A5mjAAE0A5sDA5pFAACuA5rnAABuAAE2AAAAAAAEA5-jA59lA5ydAAC-A54FA51DAACuA53LAAB8AAAAA58bA57nAAAoAAEcAACyAACqA6IDA6BFAACuA6HnA6GlA6FLAAB8AAAYAACqAAEcAADKA7rfA66HA6NjAAE0A6PLAAB8A65JA6mBA6dZA6UdAAAsA6WFAAAKA6YDAAB6A6clA6bnAABuAACcAADWA6fFAAAKA6hDAAB6A6ldA6klAAA2AADWAAHYA6yZA6pnAABuA6xlA6sdAAAsA6wDA6vFAACuAADiAAAwAADWA64DA61FAACuA63nAABuAADiAAAwAAAWA7qJA7XBA6-LAAB8A7MZA7BdAAAsA7DDAAB6A7FFAAAKA7LjA7KlA7JbAAGQAAGOAADWAAGIA7ODAAB6A7QFAAAKA7WdA7VjA7UlAAC-AADWAAGIAAGKA7ZLAAB8A7pDA7cFAACuA7onA7jZA7gdAAAsA7ibAAAgAACyA7ndA7mjAAAoAAGIAAC2AADiAADQAAAEAAAUA_6HA-PfA9IJA8JLA7yhAAB2A8IlA71nAAFuA73dAAFqA7_BA76jAABOA78DAAAAA7-FAAFoAACcA8HZA8CjAABOA8GDA8FFAACuAADiAAAwAAHMAADWA8xBA8cFA8NjAAG2A8PhAAB2A8VdA8SZAAC2A8UlAAEaAADWA8bZA8alA8ZbAADuAAFUAAAaAADsA8wDA8fhAAB2A8pZA8idAAAcA8kjAAEOA8olA8nbAADuAAFUAAAaA8rjAAEOA8vdA8ulAAGSAADWAADsAAACA8zhAAB2A9DDA82FAACuA88dA87nA86jAAAoAAESAADiA9ClA9BZA9AbAADuAACyAAC2AADWA9HjA9GnAAAoAABqAAAwA9wnA9LLAAHmA9ddA9OjAAAoA9chA9XBA9SZAAHMA9UDAAAmA9WFAADiAAACA9bDA9aFAACuAAAKAAAAAAAWA9nFA9gjAAAoA9mhA9jBAADiA9lDAACuAAAAAAAWA9vDA9uBA9rhAAAmA9tjAAAoAAAWAAAKAAACA-OhA-NbA-ABA9_lA98dA93DAAAqA95FAADkA97LAAFqAAACA9-ZAAAuAAAsAAAiA-MlA-LFA-IdA-FLAAFqA-HDAACuAAAAA-KZAAAuAAAsAAAKAAAiAAAeAAB4A_5lA-0jA-zhA-UdAAC-A-ubA-hBA-YFAAFAA-aDAAAwA-gLA-dJAAAWA-fZAAAuAAAsAAACA-rFA-kDAACuA-mZAAAuA-qJA-pLAAAWAABmAAAsA-tZAAAuAAC2A-yJA-xnAAAoAAFaAAAOAAAUA_4hA_JFA_GBA-5dAADkA_BbA-8ZAAAuA_AJA-_LAAFoAACQAAAsA_FJA_ELAAFoAACSAAAOA_IDAACuAADKA_tBA_aDA_NdAAAqA_VbA_QZAAAuA_UJA_TLAAAAAACQAAAsA_ZJA_YLAAAAAACSAAAOA_kbA_dZAAAuA_jJA_iLA_hdAAH2AAIAAAACAAHkA_sdA_rnA_qJA_pLAAH2AAACAAHkAACcAAH-A_3JA_ydA_xLAAH2AACwA_2bA_1ZAAAuAAC2AACyAAAKAAAUAACqBBWlBArdA_-jAAC-BAUhBALBBACDAAAqBAEFAADkBAKnBAJJBAILAAH2AAACAAAEAACcBATFBASJBAPLAAH2BARDAACuAADQAAAEAAAGBAqfBAhFBAgJBAfLBAaZAAF2BAcBAAFoBAeDAACuAAAwAAGIAAAEBApBBAoDBAnJBAmLAAAAAAGIAAAEAAFwAAAGAAAUBBVbBBUZBBHBBAwhAAAuBA8jBAznAAAoBA7JBA2DAAD6BA4FAAGWBA6LAAF6AAACAAAEBBGJBBBDBBALAAAAAAGIBBFFBBELAAFoAAGIAAFwAAAEBBTFBBKDAACuBBMhAAAuBBSLBBRJBBQjAAF6AAAwAAAEAADQAAAGAACEAABaBBsfBBrJBBqhBBpnBBiBBBdFAADiBBfDAAAmBBhjAAAoAAH6BBkjAAAoBBoDBBnFAACuAAAGAAD0AACIAADWAAAEAACqBXLPBMgVBDrlBByfAACqBCoHBB1dAABIBB3nAABYBCPFBCCJBB7hAACoBB9BAAGCBCBDBCAjAADyAADUAACYBCENAABwBCOZBCNhBCIBAAHCBCMDBCLLAAE8AAAMAACYAAB4AAAsBCdhBCSJAACoBCUNAABwBCcZBCbBBCaDBCZLAAHSAAAMAAHGAAAKAAAsBCnDBCmBBCjJBCijAAGkAADUBClNAABwAAB4AADiAADcBDMhBC3JBCsNAAHgBC0FBCvBAAHCBCzDBCynAABYAABuAACYBC2nAABYAABuBC_FBC6BAAHCBC-DBC9jAADyAAA-AACYBDBnAABYBDLBBDKDBDFdAABIBDJZBDIjAAAwAAA-AAGEAAEWAAEYBDqjBDPnAABYBDbFBDSdAABIBDaJBDZLBDWBAAF-BDYDAADyAACYAAGcAAB2BDpJBDoNBDfdAABIBDnZBDmBBDlDBDkLAAAAAAGcAADcAADiAAHMAABuAAB2AADUBJnhBFmfBDvnAABCBENFBDyBAAEkBEMDBD1jAAEGBEBJBD4NAAHcBD6LAAHIBEAdBD9ZAABABD_bAAAkAAEgAAAaBELLBEENAAACBEKdBEHZAABABEJbAAAkAAAgAAA4AAAMAACYBEvNBEgZBERdAABABEXjBEUJAAHcBEWLAACOAAAMBEfBBEeDBEbJAAHcBEdLAAEmAAAMAACcAAEoBEmjBEjLAACOBElJAAHcAAAMBEuBBEtDBEqJAAHcBEsLAAEmAAAMAACcAAEqBFXBBFIDBE9JBE0jAAAwBE2LAAAABE8dBE5ZAABABE7bAAAkAAEgAAAaBFDZBFAdAABABFCjAAAwAAA4BFHdBFGbAAAkAAAgAAAsBFWJBFRZBFMdAABABFQjBFPLAAAWAAACAACcBFVjBFULAAAWAAACAACcAAHGBFlJBFeZBFdjBFcLAAAWAAGGAAEqBFkDBFjjBFiLAAAWAAGGAAEqAACYAAAKBHgHBGxJBFqnAADGBF-FBFtBAAGCBF9DBFwNAABwBFyLAAE8BF6dBF1ZAADEBF3bAAAkBF5jAAHaAAEgBF8jAAHaAAAaAACYBGYdBGBNAABwBGRBBGMDBGFLAAAABGHZAADEBGJbAAAkBGLjAAAwAAEgBGOZAADEBGQbAAAkAAHiBGXDBGUZAADEBGWbAAAkAAC6AACYBGojBGhBBGcDAAAwBGeNAABwBGgLAAAWAAACBGnZBGkNAABwBGmLAAAWAAGGAAC2BGwBBGvDBGsNAABwBGuLAAAAAAAaAACcAAEoBGzNAABwBHfLBHGFBHDBBG4nAADiBG-ZBG7dAAC2BG9jAAHWAAA4BHCbBHBdAAAkAAAsAAAgBHFDAAE8AACYBHWdBHNnBHMBBHLDAABEAAHGAAAKBHVBBHUDBHRZAAHQBHTbAAAkAAAgAAHGAAAKBHejBHdZBHcBBHbDAAAwAAHGAAAKAAAsAAA4AAAMBIoJBIHNBHknAAB4BHuFBHnBAAAKBHtDBHqjAAFMBHsLAAACAABOAACYBIAjBH9DBHyBAAAwBH4ZBH1dAAAsBH3LAAAWAAHeBH8dBH7bAAAkAAC6AAC2BH_LAAAWAAIUBIGDBIFBBIELAAAAAABOAAEqAACcBIndBImnBITFBIMBAADiBISDBIPjAACcBIRLAAIYAABOAACYBIdjBIaBBIXDAAAwBIZLAAAWAAACBIcLAAAWAAGGBIfbAAAkBIlBBIkDBIjLAAAAAABOAAFQAAHOAABuAAA2BJOdBJNjBI6nBIxBBIuZAAHMBIwbAAAkAADuBI5DBI0FAACcBI2bAAAkBI4ZAAHMAADuAACYBJIFBJBBBI-ZAAC2BJAbAAAkAADuBJHDBJGNBJFLAAACAAAMAABuAACYBJMDBJLBAAAwAAEYAAEWAAA-BJeFBJdNBJcjBJXBBJUnAADiBJWLAAESAAAMBJbDBJaLAAACAAAMAACYAAA-AAA2BJmDBJlBBJkNBJjjAAAwAAA-AAA2AAEaAAEUBK9dBJqbAAAkBK8jBKTDBJ2fBJvFAAEGBJzBBJyZAAGeAAAuBJ1nAABCAADiBKEHBKDZBJ6JAADEBKCLBJ9BAAHQBJ_FAAE8BKBNAABwAAAKAAAMAAAuBKSJBKRZBKKBBKJLAAAAAAGcBKOFBKNLAAFIAAGcBKQNAAAsAAD8AAAuAAB2BKrnBKcHBKXLAAE6BKbJBKaZAADEAAAuAAAMBKefAABCBKqJBKpBBKkFBKjZAAC2AAAuBKoNBKnZAAAsAAAuAAFyAACYAAB2BK7FBKyJBKxBBKwZAAC2AAAuAACYBK6NBK5LBK2HAABwBK4fAACOAAB2AAAMAAB4AADcAADUBLzFBLaNBLZjBLCHAABwBLOfBLFnAABCBLHDAAEGBLNBBLKJAAAKBLMLAACOAAAMAACYBLYJBLRBAAAKBLXDBLUnAACcBLWLAAACAAGcAACYAAB2AADUBLyJBLxLBLwjBLjnBLgfAABCBLiHAAE6AAA2BLpHBLmBAAGCBLoDAAE8AACYBLvfBLsBAAGABLuDAAEGAACYAAA2AADUAAGaAACCBMfDBMYNBMXBBMCnBL5bAABSBL7fAABCBL9HAABwBMBJBMALAAAAAAGcAAB2BMOJBMNjBMGfAAG4BMMZBMJHAABwBMLLAAAAAAGcAAHMAADUBMQHAABwBMWfBMVjBMULAACOAAAMAADUAAB2AADkBMeBBMdJBMcLAAAAAAGaAACCAADkAADgBTyhBQjJBOeBBM3FBMmfAAEkBMoHAAGCBMqNAAAKBMuLBMtnAADiAABuBMydBMxnAADiAABuBM2lBM1nAADiAABuAAA2BNlDBNCNBM7fAAHcBM9LAAAABM_HAABwBNBjAAAwAABOBNEjAAAwBNUHBNHLAAAABNNdBNKZAADEBNMlAADMAAC0BNTbBNSlBNRZAAAuAAGYAAAaAABkBNWLAAAABNkfBNddBNaZAABABNclAADCAAC0BNjbBNilBNhZAAAuAAGYAAAaAABkAABOBN_dBNuNBNpZAAAsBNrnAAB4BNtlAACCAAFmBN4nBNxHAADGBNzfAABCBN3jBN2LAAAWAAACAAFQBN-lBN7HAADMBN9fAADCAABuAAFmBOPnBOCNAAB4BOOLBOFjAAAWBONlBOIHAADGBOMZBOLbAAAuAACgAADeAAC0AAACBOdjBOSLAAAWBOcNBOVHAABwBOblBOaZBOZbAAAuAACgAADeAAFmAAACAACcBPKNBOhnAAB4BO5jBOsdBOlZAAAsBOnlAACCBOrFBOqDAAFMAACYAADABOwFBOvDAAFMAACYBO4ZBOzfAAHcBO3lBO2bAAAuAACyAADAAAC2BPJlBO8dAACCBPIFBPHDBPAHAABwBPCLAAACBPGbBPFfAAHcAABOAAEiAACYAAEqAAC0BQAFBP_DBPWLBPPjAAAWBPRnAAIYBPTHAAE8BPVfAAHIAABuBPqjBPfdBPaHAAHaBPcfAAEGBPenAACcAABuBPhHAAHaBPjfAAEGBPplBPoZBPnbAAAuAABkAAGYAAA2BP4dBPxHBPuZAADEBPwlAADMAAC0BP3fBP0ZAABABP2lAADCAAC0AABOBP-lBP9bBP8ZAAAuAAGYAABkAAAaAACYBQSdBQLnBQEHAADGBQGfAABCBQKjBQJLAAAWAAGGAAHOBQRlBQQjBQPLAAAWAAGGAAEqAADABQiDBQhLBQWjAAAWBQglBQfnBQaHAADGBQeZBQdbAAAuAACyAAC2AAEqAAC0AAGGAACYBSJBBRQNBQxfBQoFAAEkBQwLBQrDAAEmBQtjAACOBQvnAABCAACcAAAMBRPLBQ4DBQ1jAAAwBQ3HAABwAAA-BQ-FBQ7jAAESBQ9HAABwAAA-BRAHAABwBROlBRJZBRIjBRFdAAAaBRHbAAAuAACgAAA-BRNdBRMjAAAaAAA-AADeAADqAAAMBRwdBRXFBRUnAADiBRWlAADkAAAiBRvDBRknBRbZAAHMBRjLBReHAABEBRgfAABCBRijAAAwAAA-AAAMBRulBRtbBRofAADCBRsHBRrLAAHUAAAMAABuAAAeAAAiAAHGBSIbBR_FBR0fAAEkBR4lBR3ZAAAuAAAsBR-HBR9jBR8LAAHWAAAMAAA4AAA2BSHDBSElBSDZAAAuAAAsBSGjAAAwAAA4AAHGAAAOBTBFBTADBSfjBSeLBSPNAAACBSRnAACcBSXdBSUfAAEGBSWlAAEAAAAiBSdbBSaHAAE8BScfAAEGAABuAAAOAAAMBSnNBSiHAABwBSmfBSlLAAACAAAMAAA-BS_lBS0bBSvfBSsdAADCBSuZAAAuAAAsBSzHBSyLAAE8AAAMAAA-BS-dBS9nBS4fAABCBS8HBS7LAAE8AAAMAAA-AAAeAAAOAAC0AACYBTxNBTWdBTPnBTGfAABCBTIHAABwBTOlBTNLBTMjAAAaAAA-AAAMAADqBTVjBTUlBTTLAAAaAAAMAADAAAEqBTwDBTljBTaHAABwBTefBTdLAACOAAAMBTklBTjZBTibAAAuAACyAAC2AADqBTvlBTunBTtbBTqHAABwBTsfAABCAAA-AACyAAEqAAC0AACYAAAKBXKlBXJjBV0LBULdBT4HAAB-BT6fAADCBT8NAAAaBUEFBUDJBUABAAF8BUCDAAEAAACYAAB2BUKJBUJDBUIBAAAAAAD8AAFyAAB2BU1FBUYfBUPDAAEGBURNAACOBUVJBUUBAAGAAACYBUXnAABCAAB4BUsJBUhBBUcnAAE2BUeHAAGCBUgNAAAKAABuBUrDBUkHAAE8BUmNAAACBUqZBUpnAACcAABuAABeAACYBUwNBUvHAABwAAB2BU0nBUzHAAE6AAB2AAB4BVlnBVONBU5fAABCBU7HAABwBVHZBVAbBU_JAAAgAAB2BVGBBVFDBVEJAAAAAAB2AACgAACyBVNBBVMDBVLJAAAAAAB2AADeAAC2BVeJBVZDBVSBAAAABVUHAAE6BVYZBVXbAAF6AACyAAC2BVdZBVcbAAF6AACgAADeBVkbBVhHAAE6BVjfAABCAAB2AAAOBVzZBVyBBVxDBVqJAAAABVwNBVtHAABwBVvfAACOAAB2AAB4AADcAADiAAHMBWmDBWlJBWCdBV5fAADCBWBHBV8BAAGgBV-FAAEABWANAABwAAGGAAGcBWOFBWFfAAEGBWNHBWINAABwBWMZBWLbAAGiAABkAAGYAAGcBWaBBWVNBWSfAAG4BWUHAABwAAGcBWZZBWYbAAD6AABkAAGYBWkNBWjnBWeHAABwBWiZBWhbAAAgAACyAAC2AADiAAGGAAAMBXIJBW1NBWqHAABwBW0fBWtdAADCBWxFBWwBAAAKAACYBWznAABCAADcAAGcBXHFBXGBBW9dBW6fAADCBW8HAAGCAAGcBXFZBXAHAAGCBXEfBXDbAAFYAABkAAGcAAGYAACYAAACAAAMAADUAADWBhBhBb2JBZRNBYAlBXRdAACCBXlFBXUBAAAKBXkDBXXnAAB4BXZjAAFMBXbVAAHgBXjbBXifBXfHAAB2BXhLAAACAAAIAAA8AAEiAACYBXnnAAB4BX5DBXyBBXrjAAAwBXxfBXuHAAB2BXwLAAAAAAAIAAA8BX4ZBX1bAAAuBX3VAAHgAACyAAC2BX_ZBX8bAAAuBX-VAAHgAACgAADeBYiBBYDFAAAKBYPDBYGjAAAwBYOfBYJnAAB4BYLHAAB2BYNLAAAAAAAIAAA8BYRnAAB4BYhfBYgjBYbZBYWdAAAsBYYHAAB2BYaLAAAWAAAIBYdHAAB2BYfLAAAWAAAIAACcAAEeBY4jBY3DBYmFAAFMBYonAAB4BY2fBYxZBYsdAAAsBYuHAAB2BYwLAAAWAAAIBYzHAAB2BY1LAAAWAAAIAAEcAACYBZQfBY7nAAB4BZPFBZODBZHZBZAdAAAsBZGVBZDHAAB2BZFLAAACAAAIAAC0BZNVBZKHAAB2BZMLAAACAAAIAAC0AACYAAEqAAA8BbFFBaelBZvBBZWdAADkBZYVAAHCBZqLBZbnAADiBZlbBZejAAAWBZkfBZhHAAB2BZjZAAAuAACEAAA8BZpHBZofAAB2AAFaAABaBZubBZtZAAAuAAGYAABkBadDBaGLBZznAAHKBZ1dAAHABZ3VAAG-BaBbBZ6ZAAAuBaAHBZ9fAAB2BZ_jAAAWAAA8AACEBaFHBaEfAAB2AAFaAABaBaQdBaJjAAEABaLVAABIBaPHBaOfAAB2AAA8AAAIBacHBaXVBaUjAADyBaWfAAB2AAA8BabbBaaZAAAuAAGYAABkAAAIAACYBayjBahLAAAWBaxHBakfAAB2BawdBarZBaoBAAC2BaqDAAHYAACYBavbBauVAAAkAACqAADwAADoAAAIBbEfBa1HAAB2BbDdBbCVBa5bAAAkBbBZBa8BAAC2BbADBa_LAAFIAAAIAACYAAEgAAC0AAGyAAA8BbtBBbkDBbJjAAAwBbjfBbMHAAB2BbWVBbTdBbQbAAAkBbSLAAAAAAAIBbVLAAAAAAAIBbcbBbblBbaLAAAAAAAIAAC0BbidBbhnBbgZAAHMAACMAACGAABaAAA8BbsHBbnfAAB2BbrjBbqLAAAWAAACAAA8AAF0Bb1HBbwfAAB2Bb0jBbzLAAAWAAGGAAA8AAAGBe6BBdldBcklBb7FAADkBcPDBcOLBb_NAABoBcBVAABIBcJbBcEjAAAwBcIHBcHfAAA0AAA8AAAEBcNnBcMZAAHMAACMAAAeAAAMBcjNBcenBcTVAABIBcdHBcWfAAA2BccLBcZZAAHMBcbjAAAaAAA8AAAMAAAEBcifBchHAAA2AAAEAAEeAAHGBdQVBc7ZBcoFAAC2BcyDBcxLBcsjAAAwBcwHBcvfAAA0AAA8AAAEAAAMBc6HBc5NBc2fAABeBc4nAAHMAAEeAAHGAAAEBc9bAAAkBdPjBdOHBdBDAAAwBdHFBdGfBdFLAABOAAAMAADwBdNNBdMfBdLLAABOAAAMAADwAAHGAAAEAAEgBdkfBdbnBdUZAAHMBdaHBdZjBdYLAABOAAAMAAC0AAAEBdjNBdijBdhHBdgLAABOAAAMAAAEAAC0AAAiAACqBedNBdwFBdvLBdqjAAESBdufBdtHAAD8AAAEAAA8AAAMBd6DBd5LBd4HBd1fAAA0Bd3jAAAwAAA8AAAEAAAMBeQfBePZBeOHBeFVBeAnAABuBeEjBeDLAABOAAAMAACcBeNbBeIlAAAuBeMjBeLLAABOAAAMAAC0AACgAAAEAADeBecHBeblBeaZBeVbAAAuBeZVBeYnAABYAAEeAACgAADeAACsAAAEBe5ZBewlBehbAAAuBevVBekFAAHCBeuDBetHBesLBepfAAA0BerjAAAwAAA8AAAMAAAEAAHGAAAOBe4fBe3jBe2HBe1LAABOAAAMAAAEAAA4AAAyAAAsBhADBgRFBfwjBfTdBfAlAAEABfSHBfDZAAHYBfNfBfGNAAFQBfInAACcBfMVBfLLAABOAAAMAAAiBfRVBfQbAAAkAADwAACqAAAEBfbNBfaHBfXfAAFQBfZLAAACAAAMAAAEBfvHBfkVBfflAADyBfjLBfifAABOAAAyAAAMBfubBftLBfofAABOBfslBfrZAAAuAAAsAAAyAAAMAAAOAAAEBgQfBgPHBgAlBf_LBf2dAAFkBf4NAAACBf6VAAHEBf-bBf9ZAAAuAAAsAAAOAAAMBgENBgDLAAACAAAMBgOdBgNVBgIbAAAkBgMZBgLLAAG6AAAMAAEgAAC0AAA4AAAEAAA8Bg_NBgkfBgjHBgcdBgXnAABuBgbjBgaLAABOAAAMAAEqBgenAABuBgijBghLAABOAAAMAAEqAAAEBg-jBgzlBgynBgpVAABYBgtdBgsLAAAaAAAMBgxbBgwZAAAuAAC2AACyAAEcBg9dBg8VBg7nBg4bAAAkBg6ZAAHMAADwAAEcAACqAAC4AAA8AAAKAACYBmjfBj-HBj9jBiglBiFFBhcDBhJdAAEABhLnAACcBhZJBhOLAABOBhYZBhRBAAEOBhTNAAFQBhVVAADyBhXbAADuAABkAAHMBhbNAAFQAAB4BiEBBhtJBhgdAAEaBhinAAEYBhsZBhlbAADuBhnLAABOBhpNAAAKBhrVAAGoAABkAAHMBh1NBhwdAAA2BhynAABuBh0LAABOAAAMBh7dBh4VAABIBh6LAABOAAAMBiDZBiCnBh_VAABYBiBLAABOAAAMAAB4AAAsAACYBiTnBiINAABuBiKLAABOBiSJBiNVAABYBiRBBiQDAAEOAAACAAGGAAAMBifDBieBBiXJAAEOBidNBiadAAA2BicLAABOAAAMAAB4AADiAADcBjMDBi9JBikBAAEOBiyFBinNAAFQBivdBiqZAAGmBiuVBitbAAAkAAAuAADWBixLAABOAAGaBi8dBi7nBi2ZAAGEBi6VBi5bAAAkAAAuAADWAADiAADkBjBNBjALAABOAAAMBjLdBjKVBjJnBjGbAAAkBjILAABOAAAMAAB4AADWAACCBj0FBjzBBjiJBjRnAAEYBjbZBjUNAAAKBjaVBjXdAAC2BjZLAABOAAGaAADWBjhVBjgdBjfbAAAkAAAuAAHMAADWBjyVBjpZBjmbAAE-BjoLAABOAAAMBjtNBjsLAABOAAAMBjxdBjwbAAAkAAAuAAAsAADWAACYBj8nBj7dBj4NAABuBj6LAABOAAACAADgAADcAADUBmiJBlPNBkoBBkTZBkEdAAAsBkGFAAAKBkKDBkJLAAAAAAAIBkSlBkRnBkObAAAgBkQVAABYAACgAADcAADgBknjBkWFAAAKBkaDBkZLAAAAAAAIBkmdBkhVBkebAAAkBkglAABIAAAuBkllBkkLAAAaAAAIAADWAADeAADUBlODBlNjBkuFBktLAAACAAAIBk8dBkxZAAAsBk3VBk0bAAAkBk2lAABIAAAuBk7lBk6LAAAaAAAIAADWBlMZBlFVBlEnBlBbAAAgBlDlAABYAADkAADiBlLlBlKbBlJLAAF6AAAIAACyAADWAAC2AADUAACYBl5DBl4jBlpdBleFBlVlAAEABldVBlYbAAAkBlcZBlbLAAFIAAAIAAAuAADWBloBBllVBlibAAAkBlkLAAAAAAAIBlnLAAAAAAAIAAAGBl3lBl2ZBl1LBluBAAAABl0FBlxVAADyBlzbAAF6AABaAAAGAAAIAACEAAF4AADUBmhBBmgFBmPdBmEVBl_bAAAkBmBlAABIBmDZAAC2AAAuBmOjBmHZAAC2BmNbBmMLBmLlAAF8AADWAAAIAACMAADUBmflBmeZBmXVBmWLBmVjAAF-AADUAAAIBmdbBmcLBmbjAAF6AADUAAAIAABaAACEAAF4AAF0AACYAAAEAAAUCraRCLdTB2APBsLhBmqfAAAUBpQHBmtJAAAEBoBNBnYDBmxBAACYBmzFAAF0BnFdBm2lAAF4Bm4ZAACEBnAVBm7bAABaBm9LAAAIBm_jAADUAAF6BnCLAAAIBnEjAADUAAF-BnRVBnIjAADUBnQZBnLbAACMBnNLAAAIBnPlAADWAAF8AAC2BnXbBnWlBnVZAAAuAAC2AABIAAAkBnajAADUBnqdBndlAAF4BnfZAACEBnhLAAAIBnpBBnkFAAAGBnoVBnnbAABaAAF6AADyAAAABn2FBntBAAAGBnxVBnwLAAAIAAAABn1bBn0LAAAIAAAAAAAkBoAlBn5VAADWBn_bBn8ZAAAuBn-LAAAIAAFIAAAkAAEABopBBoEDAACYBoGjAADUBomFBoZdBoKZAAC2BoSVBoNlAADWBoPbAACyBoRLAAAIAAF6BoUnAADiBoYbBoXlAADkAABYAAAgBolZBogVBodlAADWBofLAAAIAAAaBokbBojlAAAuAABIAAAkAAAsBooLAAAIAAACBo_ZBosjAADUBo-FBo7DBowdAADeBo2VBozlAADWBo1LAAAIAAAaBo6bBo5lAAAuAABIAAAkBo9LAAAIAAAAAAAKBpPdBpOFBpLDBpElAADgBpGnAADcBpKbBpJVAACgAABYAAAgBpNLAAAIAAAAAAAKAAAsBpSjAADUBqwlBqFDBpeFBpXnAADcBpZdAADgBpdNBpcLAAACAABOAABuBpgBAACYBpyJBpjVAADWBptZBpqNBpndAAAsBppbAAAuAAAkBpsLAAAMAABOBpxbBpwLAAAMAABOAAE-BqEnBp7ZBp2VAADWBp4dAAHMBp6bAAAuAAAkBqDNBp-VAADWBqCdBqBLAAGaAABOAAC2AAAKAAEYBqVJBqSNBqJdAACCBqLVAADWBqNnAAB4BqRbBqQLAAAMAABOAAAkBqULAAAMAABOBqvBBqiFBqZdAADkBqbnAADiBqhZBqeVAADWBqgbAAAuAAAkAAGEBquNBqndBqmLAAGaAABOBqtZBqqVAADWBqsbAAAuAAAkAAGmAAFQAAEOBrMFBq_nBq0DAADcBq2BAADiBq-JBq5NAAB4Bq9dBq8LAAAMAABOAAA2AAEOBrLNBrKLBrDJAAAMBrJVBrGBAAGGBrIDAAACAAEOAABYAABOAABuBr2DBrPBAACYBrnJBrgNBrbdBrUZAAAsBrWnAAB4BraVBrZLAAAMAABOAABYBrfVBreLAAAMAABOAABIBrmdBrlnBrkLAAAMAABOAABuAAA2Br1dBr0nBrrZAAHMBrzbBryLBrxNBrwVAABkAAGoAAAKAABOAADuAAEYAAEaBsKdBsJnBr8JBr7NAAB4AAFQBsILBr_ZAAHMBsHBBsGNBsFVBsEbAABkAADuAADyAAFQAAEOAABOAACcAAEABxXJBuUBBsPDAACYBs_FBsSNAAAKBsufBsVjAAA8BshlBsYdAAC4BsaVAACqBscnAAEcBsgbBsfZAADwAAHMAAAkBsjnAAEcBstVBsqdBsnbAACyBspZAAC2AAAuBssLAAAMAAAaAABYBswHAAAEBs4dBs3nBs0jAAEqBs2LAAAMAABOAABuBs-nBs7jAAEqBs9LAAAMAABOAABuBthjBtCfAAA8BtEHAAAEBtUlBtRNBtIdAAA4BtKVAAC0BtQbBtNZAAEgBtPLAAAMAAG6AAAkBtTLAAAMAAACBtWLAAAMBtgdBtfNBteVBtbbAAAOBtdZAAAsAAAuAAHEAAACAAFkBt_dBt4NBtlHAAAEBtxVBtobAAAOBtqLAAAMBtwfBttlAAAyBtvZAAAsAAAuAABOBt3lBt0LAAAMBt2fAAAyAABOAADyBt6HAAAEBt-fBt9LAAAMAAACAAFQBuTlBuCHAAAEBuSZBuJfBuGVAACqBuIbAADwAAAkBuRNBuQnBuNVAAAiBuPLAAAMAABOAACcAAFQAAHYAAEABvqdBuzNBuYZAAAsBuilBubfAAAyBudjAAA4BufHAAAEBuhLAAAMAABOBuybBulVAAAOBuxFBuoDAAHGBuqHAAAEBusLAAAMBuwfBuvjAAA8AAAwAAA0AAHCAAAuBvhFBvYDBvDfBu4HAAAEBu6lAACsBu8ZAADeBvCbBu_VAACgBvBnAAEeAABYAAAuBvFZAADeBvHHAAAEBvRVBvKbAACgBvQlBvNjAAC0BvPLAAAMAABOAAAuBvXnBvUjAACcBvWLAAAMAABOAABuBvaLAAAMBvcHAAAEBvgfBvfjAAA8AAAwAAA0BvjLAAAMBvpjBvmfAAA8BvoHAAAEAAD8AAESBwslBwBVBvufAACqBv4nBvxNAAAiBvzjAAC0Bv1HAAAEBv3LAAAMAABOBwAZBv7HAAAEBv9jAAC0Bv_LAAAMAABOAAHMBwXZBwWbBwFjAAEgBwHHAAAEBwVDBwQFBwLNAAHGBwNfAADwBwPLAAAMAABOBwSfAADwBwULAAAMAABOAAAwAAAkBwrFBwiDBwbHAAAEBwdNAAHGBwhfBwgnAAEeAAHMAABeBwkLAAAMBwqjBwnHAAAEBwpfAAA8AAA0AAAwAAC2BxWFBxDDBwwNAAHGBw2nBwzfAAEeBw1HAAAEAAA2BxCVBw5HAAAEBxBfBw8LAAAMBxAZBw_jAAA8AAAaAAHMAAA2AABIBxFLAAAMBxVNBxUVBxNbBxKnAAAeBxMZAACMAAHMBxTjBxQHAAAEBxSfAAA8AAA0AAAwAABIAABoAADkBz9NByKFBxjBBxcHAAAGBxifBxfjAAA8BxhLAAGGAAAWAAB2BxtDBxmHAAF0BxsfBxpjAAA8BxrLAAACAAAWAAB2ByJjBxwfAAA8ByIHBx_VBx6bBx1dAABaBx3nAACGBx5ZAACMAAHMBx8lAAC0Bx-LAAAIAAAAByDdByCLAAAIAAAAByHbByGLAAAIAAAAAAAkAAB2AAAwByylByfjByOfAAA8ByeHByRdAAGyByTVAAC0BydbByWZAAEgBycBByZDAACYBybLAAAIAAFIAAC2AAAkAAB2ByxLByiHAAAIBywfByldAADoByrZByobAADwByqVAACqAAAkByvBByuDAACYAAHYAAC2AAB2AAAWBziBBy1DAACYBzNLBzEdBy5HAAAIBy_VBy8bAABkBy-ZAAGYAAAuBzDjBzCfAAA8AAB2AADyBzMjBzLVBzIHAAAIBzKfAAA8AAB2AABIAAEABzhnBzgdBzfVBzWbBzTHAABaBzVfAAFaAAB2BzeZBzZHAACEBzdfBzcjAAA8AAAWAAB2AAAuAAG-AAHAAAHKBz8dBz7VBzqLBznbAABkBzpZAAGYAAAuBz6nBzxbBzuHAABaBzwfAAFaAAB2Bz5jBz0fAAA8Bz4HBz3ZAACEAAAuAAB2AAAWAADiAAHCAADkB1PlB0uBB0ZjB0CfAAA8B0YnB0FFAAEqB0HDAACYB0PZB0KVAAC0B0OHB0NLAAAIAAACAAB2B0XdB0SVAAC0B0WHB0VLAAAIAAACAAB2AAAsAAB4B0bDAACYB0tFB0snB0ffAAEcB0lZB0kHB0jLAAAIAAAWAAB2B0rdB0qHB0pLAAAIAAAWAAB2AAAsAAB4AAFMB1OFB1DDB1CnB0zfAAEeB01jAACcB07ZB06HB05LAAAIAAAWAAB2B1BdB1AHB0_LAAAIAAAWAAB2AAAsAAB4B1NjB1GfAAA8B1MnB1LHB1KLAAAIAAAAAAB2AAB4AAAwAAAKB1_dB1sFB1rnB1aDB1VZAADeB1ZbB1YVAACgAAHgAAAuB1iBB1dZAAC2B1hbB1gVAACyAAHgAAAuB1qjB1lfAAA8B1pHB1oLAAAIAAAAAAB2AAAwAAB4B1-BB1vDAACYB19nB18jB17VB10bAAEiB12fAAA8B16HB15LAAAIAAACAAB2AAHgAAFMAAB4AAAKAACCCAsVB5bhB2ElAADWB2GjAADUB3cLB2rDB2KJAAAMB2eNB2NFAAACB2PBAACYB2ZdB2SZAAGYB2YHB2VfAAGcB2XbAABkAAFYAAGCB2dfB2cHAAGcAAGCAADCB2qHB2hfAAGcB2pdB2mFB2lnAADcAABCB2oBAACYAAAKAADCAABwB2tJAAAMB3RdB3GFB27BB2yNAAGGB20nAADiB26HB23ZAAC2B25bAACyAAAgAABwB3BNB2-ZAAGYB3AbAABkAAD6B3FfB3EHAAGcAABwAAG4B3QfB3JHAAGcB3PNB3MZAAGYB3ObAABkAAGiAABwAAEGB3bfB3UHAAGcB3aBB3ZFB3YNAAGGAABwAAEAAAGgAADCB5GdB4dFB3unB3hZAAHMB3jBAADiB3lDAADcB3tJB3oNAAB4B3sHB3rfAAB2AACOAABwAAAAB4GNB33JB3ybAAAOB32HB31fAAB2AABCAAE6B39DB36ZAADeB38bAACgAAF6B4FBB4EHB4BZAAC2B4DbAACyAAF6AAE6AAAAB4cfB4bHB4QZB4LBAAC2B4NDAADeB4PJAAB2AAAAB4YbB4TBAACyB4VDAACgB4XJAAB2AAAAB4aJAAB2AAAgAABwAABCB47fB4oJB4lNB4inAAB4B4kHAAB2AAE6B4nHAAB2AABwB40BB4rDAACYB4zHB4yNB4vZAABeB4xnAABuAACcAAACAAE8B46nB45HB44NAABuAAAKAAGCAAE2B5FDB5ENB5BJB5AnAAB4AABCB5DBAACYAAGAAACOAAEGB5aHB5ZfB5YNB5RFB5MJAAB2B5ODAAFyB5QBAAD8AAAAB5TJAAB2B5XBB5WDAACYAAEAAAF8AAAaAADCAAB-B8rJB7GBB6PFB5gNAAAKB58dB5jDAACYB5vjB5mlAAC0B5onAAEqB5qbAACyB5uHB5tfAAA-AABCAABwB57HB54fB5zlAADqB51ZAAC2B53bAACyAAAuB56LAAAMAACOAABwB6EnB5_jAAEqB6BlAADAB6DLAAAMAAAaB6OfB6NHB6IlAADqB6KLAAAMB6MjAAA-AAAaAABwAABCB6RDAACYB6zjB6sNB6VlAAC0B6hbB6YdAAAOB6anAAAeB6gfB6dHAAA-B6fLAAAMAAE8AABCB6nfB6kHAAA-B6mLAAAMAAE8B6rdB6qZAAAsAAAuAADCB6yHB6vfAAA-B6xLAAAMAAACAABwB61LAAAMB7FNB7EnB6_dB66bAAAOB6-HB69fAABuAAEGAAE8B7DfB7ClAAAiAAEAAAEGAACcAAACB8ANB7hdB7KbAAAOB7UFB7NDAAHGB7RlB7QjAAA4AAAwB7TZAAAsAAAuB7gfB7dlB7YHAAA2B7ajAAA4B7cLAAAMAAHWB7fZAAAsAAAuAAEkB77FB7kDAAHGB7wnB7nlAAAiB7pbAAAeB7vfB7sHAABuB7uLAAAMAAHUAADCB76ZB7zLAAAMB75HB74fB73jAAA-AAAwAABCAABEAAHMB7_nB7-lAAAiAADkAADiB8gfB8DLAAAMB8bDB8WFB8VHB8IlAADqB8OZB8LdAADeB8NjAAA-AAAaB8QjAAA-B8UdB8TbAACgAAAuAAAaAABwB8ajB8ZHAAA-AABwAAESB8fjB8eHAAA-AABwAAAwB8qFB8jLAAAMB8pDB8ojB8nnAACcAABCAACOAAEmAAEkB-xBB-GNB9RFB9AdB8xDAACYB8zLAAGGB8_jB82lAAC0B84nAAEqB8-HB87ZAAC2B89bAACyAAAuAADGAAAWB9InB9DlAADAB9FjAAEqB9HLAAGGAAAWB9QHB9PfB9MjAAHOB9OLAAGGAAAWAABCAADGB9TDAACYB99LB9qjB9ddB9YlAAAaB9abAABkB9cZAAGYAAAuB9lHB9gfAABOB9kZB9jlAAC0AADCAABAB9pZB9olAAC0AADMAADEB92dB91HB90fB9vlAAA2B9xZAAGYB9zbAABkAAAuAAEGAAHaB98HB97fB96nAABuAACcAAEGAAHaB-FjB-EnB-DHB-CfAABuAAHIAAE8AAIYAAAWB-wnB-ZjB-KlAAC0B-YdB-NFAAEqB-PDAACYB-XHB-WLB-TbAAEiB-VfAABOAAHcAAACAABwAACCB-ndB-kFB-dZAAC2B-jfB-glAADAB-ibAACyAAAuAAHcB-mDAACYAAFMB-vZB-ulB-rFAADAB-tDAACYAAFMAACCAAAsAAB4CAZFB_sDB_TdB_EnB-3jAACcB_DLB-6NAAACB_CHB-9lAAFmB-_ZAADeB_BbAACgAAAuAABwAAAWB_SNB_HLAAACB_RjB_KlAAC0B_QHB_NZAADeB_PbAACgAAAuAADGAAAWAAB4B_lNB_cnB_XlAAFmB_bHB_afAABuAADCAADMB_kHB_jfB_gjAAFQB_iLAAACAAAWAABCAADGB_rZB_qnB_plAAFmAACCAAB4AAAsCAQNCAPjCAAHB__LB_yfAABOB_6dB_1bAABkB_3lAAAaB_5ZAAGYAAAuB_-ZB_9lAAC0AADCAABAAAAACAOLCAJdCAEbAABkCAGlAAAaCAIZAAGYAAAuCANZCAMlAAC0AADMAADEAAAAAAAwCAYfCAXLCAWHCAVjAABOAAAwAABwAAAAAAHcCArfCAqHCApNCAmLCAjdCAglAAA2CAinAABuAADiCAlnAABuAADiCAonAABuAADiAAAKAAGCAAEkCJilCDnhCCSdCBdFCAyDAADgCA6NCA1BAADkCA3JAACCCA5LAAGaAAAACA8BAADkCBSnCBHJCBGHCBBfAAB2CBDjAADUCBFLAAAMAACOAABwCBJjAADUCBRfCBMZAAHMCBQHCBPLAAGcAAAAAABwAAG4CBcbCBbfCBaHCBXJAAB2CBZLAAGcAAAAAABwAABCAABSCB3NCBgJAACCCBiLAAGaCBkjAADUCBynCBtHCBofAAA2CBsBCBrDAACYAAEGAAGACBxBCBwDAACYAAE8AAGCCB2fCB1HAAA2AAE6AABCCB5jAADUCCRHCCGfCB9JAAB2CCFBCCADAACYCCEnCCDLAAGcAAACAACcAAAKCCQnCCPDCCKBAACYCCOJCCNLAAAMAACOAAAKAAEGAABCAABwCDmbCCVjAADUCC_DCConCCZFAADcCCjJCCcNAAB4CCeLAAAMCCiHCChfAAB2AACOAABwCClBAACYCCnZAAAuAAC2CC4HCC3fCCsJAAB2CCuBAACYCC0FCCxNAAFyCCzZAAAuAAAsCC2ZAAAuAAC2AABCCC-LCC7JAAAMCC9ZAAAuAADEAAE6CDdfCDQHCDDJAAB2CDFZAAAuCDNBCDKFCDJNAAD8AAAsCDMLAAGcAAFICDPLAAGcAAAACDSZAAAuCDcJCDVLAAAMCDbBCDaFCDZNAAAKAABwAAE8AAHQAADECDlFCDiBCDhnAADiAABCCDkZAAAuAAGeAAEGAAAkCHpfCFwHCEpJCEEdCD1FCDuDAAEUCDwBAAEaCDyNAAA2CD0jAAA-AAAwCD3NAAA2CD5jAAA-CD_BCD8DAACYCD-LAAAMAAACCEDnCECLAAAMAAESAADiCEGjAAA-CEanCENFCEKDAAEWCEMBAAEYAAAwCEVBCEQDAACYCESNAABuCEULAAAMAAACCEZZCEYbAADuAAAkAAC2CEkBCEdDAACYCEjFCEibCEhZAADuAAHMAAAkAACcCEoZCEnbAADuAAAkAAHMCFLNCEsdAAA2CEunAABuCFCFCE5jCE4bCEzBAAHOCE1DAAFQCE3LAABOAAAAAAAkCE9BCE8LAAGGAAAWCFBDCFALAAACAAAWAAAwCFKBCFFDAACYCFJjCFILAABOAAIYAACcAADiCFvnCFmFCFVjCFQDAACcCFSBAAEqCFULAABOAAAACFZDCFYLAAIUAAAWCFlBCFgZCFddAAC2CFfbAAC6AAAkCFkdCFjLAAHeAAAWAAAsAAAwCFuBCFpDAACYCFtjCFsLAABOAAACAAFMAAAKAAB4CGgJCGfNCF0LAAAMCGOFCF_dCF4jAAA4CF6ZAAAsCF8BAAAKCF-DAAHGAAAwCGJnCGCBAAAKCGEDAAHGCGIZCGHbAAAgAAAkAAHQCGLBAAAKCGNDAAHGAABECGSBCGRDAACYAAE8CGenCGZZCGWbAAAgCGYdAAAsAAAkCGddCGcjAAA4AAHWAAC2AADiAABwCHonCHVFCG8dCGtjCGmBAAEoCGoDAACcCGsNCGrLAAAaAAAAAABwCG1BCGwZAAC2CG0NCGzLAAGGAAAWAABwCG7DCG6NCG5LAAACAAAWAABwAAAwCHUNCHFBCHADAACYCHEZCHDbAAC6AAAkAADECHLDCHKZCHJbAAHiAAAkAADECHTLCHSZCHRbCHQjAAEgAAAwAAAkAADEAAAAAABwCHnBCHYDAACYCHmNCHlLCHedCHdjAAAaAAHaCHkZCHjbCHijAAEgAAHaAAAkAADEAAE8AABwAAGCAADGCJhnCJEFCIjNCH8BCHvJAAAKCH3ZCHyDAACYCH0jAAEqCH2LAAGGAAAWCH5jAAEqCH7LAAGGAAAWCIMDCH_JAAHGCIFZCICjAACcCIELAAACAAAWCILdCIIjAACcCIKLAAACAAAWAABACIYJCITZCIQdAAAsCISbAAAgAAAkCIXdCIWjAAA4AAAwAABACIijCIhLCIcdAAAaCIgZCIfbAAEgAAAkAABAAAAAAAAwCIzZCIujCInBAAEqCIpDAACcCItJCIsLAAAMAAEmAAHcCIyLCIxJAAAMAAHcAACOCJDdCI-jCI3BAAEoCI5DAACcCI9JCI8LAAAMAAEmAAHcCJCJCJBLAAAMAACOAAHcAABACJgBCJHDAACYCJfjCJUJCJLLAAAMCJTNCJOdAAA4CJSZCJRbAAAgAAAkAABAAAACCJeNCJdLCJYdAAAaCJcZCJbbAAEgAAAkAABAAAHIAAHcAAEGAAEkAABCCLcfCKnHCKEhCJnjAADUCKDnCJ4FCJrJAAB2CJtNAABuCJ3dCJwZAAHMCJyBAADiCJ0DAADcCJ2LAAGcAAAAAABICKCdCJ7JAAB2CJ9LAAGcCKBBCKADAACYAADyAAF-AABIAABYCKaJCKTFCKSnCKJBAAEYCKLDAAEWCKRdCKOZAAGECKQjAAA-AAAwAABIAABYCKZBCKWDAACYCKYjAAA-AADyAAHCCKmNCKfFCKenAABuAABYCKlBCKiDAACYCKknAABuAABYAAHCAAHgCLbdCLanCLDFCK2hCKtDAADcCKvBAADiCKzJCKyNAAB4AABwCK1jAADUAAGkCLCJCLBNCK6ZAAAsCK8BAAAKCK-DAAHGCLALAAAMAAHSAABwAACoCLRJCLQNCLHZAAAsCLJhAAB4CLPBCLMDAACYCLOLAAAMAAE8AAHCAABwCLZhCLYBCLVDAACYCLXjAADUAADyAAGCAACoAABYAABIAACqCftPCVqVCRhNCNUHCL5lCLkfAACqCLmJAAAECLohAADWCLqnAACICLyBCLxjCLuDAAD0CLwFAAAGAACuAAAoCL4FCL3DCL2jAAH6AAAoAAAmAADiCMldCL8bAABaCL-ZAACECMMBCMBFAAAGCMLDCMKhCMFLAADQCMHJAAAECMJjAAAwAAF6AAAuAACuCMkhCMZjCMQJAAAECMWDCMTFAAFwCMVLAAGIAAFoCMYLAAGIAAAACMjnCMcJAAAECMiDCMhFCMgLAAACAAF6AAGWAAD6AAAoAAAuCNTjCM-hCMpfAAAUCMzFCMsBAAAGCMuDAAFwCMwJAAAECMyLAAGIAAAACM1JAAAECM3LAAGICM9ZCM8BCM7DAAAwAACuAAFoAAF2CNIBCNBFAAAGCNDJAAAECNHLCNGDAADQAACuAAH2CNSDCNRFCNMnAACcCNOJAAAECNQLAAACAAH2AADkAAAqAAC-CPAfCNXlAACqCOdjCNahAAAUCOKFCNnBCNeJAAAKCNkdCNhbAACyCNjZAAC2AAAuCNmLAACwAAH2CN7DCNybCNrdAAH-CNtnAACcCNvJAAHkCNxLAAACAAH2CN6ZCN1JAAHkCN3LAAACCN5dAAIAAAH2AAAuCOJdCOCbCN_JAAAOCOBLAACSAAAACOIZCOFJAAAsCOHLAACQAAAAAAAuAAAqCOOBCONDAADKAACuCOcdCOVbCOSJAAAOCOULAACSAAFoCObZCOYJAAAsCOaLAACQAAFoAAAuAADkCOfhAAAUCO_dCOmbCOjJAAAOCOlnAAFaAAAoCO0BCOrFCOqZAAC2AAAuCOzDCOyZCOvJAAAsCOxLAABmAAAWAAAuAACuCO-FCO9DCO4LAAACCO8JCO7ZAAAsAAAuAAAWAAAwAAFAAAC-CQIJCPhnCPEhAAB4CPGbAAAeCPUBCPJlAAAiCPLFAAAKCPPdCPOZAAAsAAAuCPTLCPSDAAAAAACuAAFqCPWlAAAiCPadCPZZAAAsAAAuCPgDCPfFCPeLAAACAAFqAADkAAAqCQHLCP2dCPtFCPmDAAACCPoBAAAKCPshCPrjAAAWAAAoAAAmCP1jCPwhAAAWCP0BCPzDAAAAAACuAADiAAAoCQGjCP5hAAAWCP_BCP8DAAAACP-FAAAKAACuCQFZCQEDCQDFAAACAADiAAAmAAHMAAAoAAHmCRILCQhBCQghCQRDCQOjAAAwCQQnAABqAAAoCQfFCQadCQVlAADWCQXZAAC2CQZbAACyAADuCQcnAADiCQejAAESAAAoAACuAAB2CQ3FCQkDAAACCQ2hCQtZCQsjCQpdAADsCQrlAADWAAGSAAEOCQ1dCQ0jCQxlAAAaCQzbAAFUAADuAAEOAAAcAAB2CRHjCRGhCRBdCQ8ZAADsCQ-lAAAaCRAbAAFUAADuCRFZCRElAADWAAEaAAC2AAB2AAG2CRghCRLlAADWCRfnCRedCRXBCRQZAAHMCRWjCRTDAAAwCRVFAADiAACuAABOCRdjCRcDCRbFAACcAAFoAAAAAABOAAFqAAFuAAB2CTFhCRkfAAAUCSWHCRnJAAAECR7BCR6LCRrDAADQCR5FCRunAADiCR0ZCRxdAAC2CRzjAAGIAAAoCR4dCR3bAACyAAAgAAAsAACuAAB8CSVLCSIZCSHDCSGFCSBdAAGKCSDjAAGICSFlAADWAAC-AAAKAAB6CSUdCSTDCSSFCSNjAAGICSPlAADWCSRbAAGOAAGQAAAKAAB6AAAsAAB8CTEjCTDLCSaJAAAWCSuBCSjZCSeDAAAwCSiFCShnAADiAABuAACuCStnCSmlAADWCSsdCSpDAAAwCSrFAADiAACuAAAsAABuCS4ZCS3FCS2DCSzdAAHYCS1lAADWAAA2AAB6AAAKCTCdCTBFCTADCS9lAADWCS_nAACcAABuAAB6AAAKAAAsAAB8AAE0CUpJCTwBCTjfCTUjCTLDAADKCTTFCTOnAAEcCTQlAACqCTSLAAAYAAB8AACuCTWlAACqCTidCTdFCTabAACyCTcnAAEcAAAoCThDCTgLAAAAAAB8AACuAAC-CTlHAAAECTvLCTujCTpDAAAACTtFCTsnAAE2AABuAACuAAE0AAB8CUgDCUVFCUCfCT3jCT2LAAAYAAB8CT5lAACqCUBdCUALCT9bAAFGCT_ZAAFIAAAuAAB8AAC-CUEHAAAECUULCUNdCUMjCUJZAAFICULnAACcAABuAAE0CUTjCUSZCURnAACcAABuAABeAAE0AAB8CUfjCUcfCUZlAACqCUbLAAAYAAB8CUeHAAAEAAD8AAFACUojCUnLCUkfAAAYCUmHAAAEAAByAAB8AAAwCVPBCVOjCVNnCU8DCUvfAADKCU5dCUyFAACcCU0ZAAHyCU4HCU3LAADQAAB8AAB2CU7lAAD0AACCCVMFCU_fAAEcCVHdCVCZAAC2CVGHCVFLAAEsAAB8AAB2CVLZCVKlAADAAACCAAAsAACuAAB4AAEwCVpDCVoFCVnjCVedCVbfCVWbAAH-CVYlAACqCVaZAAIAAAAuCVdnAACcAAB4CVmZCVllCVifAACqCVknAACcAAB4AACCAAAsAAEwAAAKAAB6CdmlCabNCX4dCWjJCVwhAACCCV-BCVzFAAAKCV9DCV2jAAGsCV4HAAAECV6LAAAACV8fAAAyAABOAACuCWAZAAAsCWYFCWNDCWEfAAAyCWGjAAEACWMnCWJHAAAECWLLAAACAABOAAAoCWXnCWQfAAAyCWSHAAAECWWLCWVjAAAaAAAwAAA0AAAmCWinCWbfAAAyCWhjCWeHAAAECWgLAAAaAAHsAAFAAADiCXLFCWsBCWnhAADkCWpfAAC4CWrHAAAGAAB2CWyjCWvDAAEACWxLAAAaAAAACW-hCW1HAAF4CW9nCW4fAAAUCW8DCW7LAAACAABOAAEOAAAoCXKnCXFHCXEDCXDLAAACAAAWAAAwCXJDCXILAAACAAAWAAAwAAAoCXhhCXOHAAF4CXWjCXRLAAAaCXVBCXUDAAAwAACuAAFoCXgnCXZfAAAUCXfBCXeDCXdLAABoAABOAACuAAG2AAAoCXxBCXwDCXpjCXmHAAH8CXofAADKAAB2CXvLCXsHAADQCXufAADSAAB2AAAWAACuCX3nCX2LCX1jAAAaAAFAAAFoAADiCZWFCYrnCYEBCX9hAADiCX_HAAAGCYBJAAAKCYDfAAEcAAB2CYeDCYRJCYIhAAB4CYKjAACcCYMHAAAECYQZCYPbAAAgAAAkAAC8CYTjAACcCYVLAAACCYdhCYYfAAAUCYcZCYbbAAAuAAAkAAF2AAAWCYqZCYpbCYiJAAAgCYkfAADwCYmHAACKCYohAAAuAAB2AAAkAAAcCZVjCZEhCY5HCYwDAAFwCYyBAAAGCY4bCY1JAAAECY3LAAGIAAAAAAAkCZDbCY8fAAAUCZCLCY_JAAAWCZBZAAAuAAGEAAHmAAAkCZUbCZTZCZIfAADwCZOHCZLBAAAGCZNDAAH4AAAmCZSLCZRJAAF6AAB2AAHmAAHMAAAkAAAoCaabCZrZCZinCZbJAAAgCZdfAADwCZfHAACKCZhhAAAuAAB2CZkhAAAuCZqBCZpDCZojAAD6AAAoAACuAADiCaHhCZ6JCZ5DCZ4BCZxLAAAACZzfAAAUCZ1HAAAECZ3jAAAwAABOAAC2AACuCaGBCaFDCaELCZ_HAADQCaBfAAAUCaDnAABqAAGEAAF2AACuAAC2CaZBCaYDCaXjCaMfAADKCaSHCaPJAAAECaRLAADQAAF2CaWJCaVLAAAAAAHqAAB2AAC8AACuAAC2AAAkCblJCbkLCa5jCagfAAAYCaihAAAWCauBCalDAAAACatFCaonAAE2CaqdAAF8CasHAAAEAABuAACuCawHAAAECa4DCa3FCa0dAAEACa2nAACcAABuAAD8AAByCbjnCbUFCbFhCa-DAAHKCbAfAAAUCbCBAADiCbEHAAAEAAE0CbHHAAAECbTfCbKBAAEcCbSDCbNdAAFECbRZCbQbAADwAAAkAAC8AAAwAAE0CbiDCbXHAAAECbZBAAAACbhhCbeZCbdfAAAUAAE0CbgfAAAUAAE0AAFAAACuAAAoAAB8Cc1hCcUbCb_BCbqZAAAuCb-LCbtfAAAUCb1HCbwDAADQCb0FCbzdAADkAAAsAACuCb9jCb8dCb5FAADkCb7DAAAwAACuAAAsAAE0AAB8CcTFCcCZAAAuCcSDCcRLCcKjCcHHAAGICcJdAAEAAAAsCcMfAAAUCcQHCcPdAAGMAAAsAAE0AAB8AAB6AAAKCc0dCclFCcknCcZBAADiCcjDCccjAACcCciLCcfHAAGMCchZAAHMAAEuAAB8AAB6AABSCczBCcynCcxDCcqjAAAwCcwLCctHAADQCcvZAAHMAAEuAAB8AACuAABSAAAKAAAkCddBCdcnCdbjCdKFCdFdCc8DAACcCc-fAAC4CdAZAAC2CdEHCdDLAAEsAAB8AAB2CdJZCdIbAAC6AAAkAAAsCdaDCdRZCdObAAD6CdQdAAHyAAAkCdZdCdUfAADKCdYHCdXLAADQAAB8AAB2AAAsAACuAAEwAAB4CdlFCdkDCdjjCdinAACcAAB4AAEwAAB6AAAKCfsjCethCeQLCeBDCdsBAAAwCduJAAAWCeAdCd1FCdyZAAHYCd0nAACcAABYCd5ZCd4NAADsAAAKCd_bCd8HAAGICd-fAAAUAAGoAAE-AABICeDJAAAWCePdCeOnCeNFCeIBAADiCeKHAAGICeMfAAAUAAGUAACuAABYAABICeSfAAAUCesHCerNCeeFCednCeYJAAAECeaBAAAGCecDAACcAAAAAABYCeqdCepnCeiZAACECekJAAAECeoBCenDAAAwAACuAAFoAABYAABIAAB8AAHoCfPJCfGBCfFnCe4FCezfAAEcCe1LAAE2Ce3NAAAKAAB8CfEDCe7LAAAACfDdCe-ZAAHyCfAHAAAECfCfAADKAAHoAABIAACuAABYCfOdCfNnCfMFCfLDAACcAABGAAHCAABYAABICfrLCfqNCflBCfaFCfZnCfWHAAAGCfYfAACwAAB2AABYCfkDCfjdCfeZAABmCfgHAADQCfifAADKAAB2AABIAACuCfpFCfoDAAACAABGAAHCAAHgAAG0AAC0CnvfCjuHChtJCgalCgHNCf0dAAA2Cf2nAABuCf4hAAB2CgGjCf_BCf8DAAEOCf-FAAAKAACuCgFZCgCbAADuCgEVAADqAAAkAAHMAAAoCgZLCgKhAAB2CgMjAABOCgYnCgTFCgQBAAEYCgSDAAIUAAAwCgXBCgWDAAAAAACuAAFAAAAoAAB8ChOjCgdhAAB2CgxBCggDAAEOCgwFCgjnAAEYCgvVCgqZCgnNAAAKCgpLAABOAAB8CgsNAAAKCguLAABOAAB8AABYAACuChBdCg4nCg1NAABuCg3LAABOAAB8ChADCg_FCg8NAAFQCg-LAABOAAB8AADiAAAmChNDChMFChFnAACcChLVChILAABOChKNAAFQAAB8AABIAADkAAAqChsdChrnChSNAABuChiFChVBAAEYChXhAAB2ChZZAAGEChhDChgLChfVChebAAFGAAAuAAC0AAB8AAAwChkhAAB2ChqBChpDChoLAAAAAAB8AACuAAFAAAAoAAC-Ci9NCi6jCiZDChyFAAFQCiWBCiDdCh2LAABOCh4ZAAIICh6lAAA2CiAVCh9bAAIGCh_hAAAwAAAuCiChAAAwAAG0CiNVCiGLAABOCiIhAAAwCiMZCiLlAAD0AAH2AAF2CiPLAABOCiVlCiUbCiTZAAD6AAF2AAAkAABICiYLAABOAAFoCibLAABOCi5FCi4BCipdCighAAD8CiilAAA2CioVCilZAAC2CinbAACyAAAuAAG0CivVCishAAD8CiulAAIEAAH2CixnAABuCi3lCi2bCi1ZAAICAAF2AAAkAABIAAAAAACuCi8nAABuAAAoCjtLCjAjAABOCjshCjVlCjUnCjJFCjGBAADiCjIDAAIUAAB6CjPZCjODCjNBAAA0AAAKAACuCjTBCjSDAAA0AACuAAAKAAAoCjrVCjqdCjlFCjeZCjbBAAC2CjdDAAG6AAB6CjkbCjhBAACyCjjDAAG8AAB6AAGQCjpDCjoBAAA0AAAKAACuAAC-AAC0AAEwAAB8CnuNCmNJClSnCkfdCj0hAAB4CkKFCj3BAAAKCj5ZAAAsCj9DCj8LAAACAAAICkDVCkAbAAAOCkClAAAiAAAuCkJlCkILCkHjAAAaAAAwAAAIAABGCkMZAAAsCkSVCkPbAAAOCkRlAAAiAAAuCkYBCkXDCkWLAAAAAAAIAACuCkelCkdLCkcjAAAaAAFAAAAIAAHCCk3FCkiBAAAKCkkhAAB4CkylCkrDCkoVAAAiCkqLAAACAAAICkxZCkubAAAgCkwVAAAiAAAkAAAcCk2DCk1jAACcAAC-AAAqClRDClEVCk7lAAAiCk9hAAB4ClDBClAbAAAeClCLAAAAAAAIAADkClQlClHhAAB4ClLBClKLAAAAAAAIClPZClObAAAgAAAkAAC2AABIAACuCmMjCljdCliLClXhAAAWCldBClaDAAAAClcFAAAKAACuClhFClgDAAACAAAmAADiAAAICl7DClohClnLAAAWAAAIClwBCltVClsLAAAAAAAIClvLAAAAAAAICl6FCl1VCl0LAAACAAAICl5bCl4LAAACAAAIAAAkAADiCl_BCl-FAAAKAACuCmLhCmGVCmFZCmELAAAWAAAIAAAcCmKbCmJLAAAWAAAIAAAkAAAmAAAoCntLCmuhCmpBCmWDCmTjAAAwCmVnAABqAAAoCmoFCmddCmajAAESCmcnAADiAAAoCmjVCmglAADWCmijAAESAAC-CmlnAADiCmnjAAESAAAoAACuCmtFCmsDAAACAAB0AAGCCnODCnNjCm-lCmzFAAACCm9BCm2dAAAaCm4VAAD0Cm8ZCm7bAAD6AAAkAADEAAGCCnMdCnLnCnCFAAACCnKBCnFZAABmCnJVCnIbAAHwAAAuAACoAAGCAADGAADMAACmCnsFCnrBCngdCnfnCnaVCnVZAAC2CnXlAADACnZbAACyAAAuCnelCndjAAAaAACmAACoAADGCnqlCnpnCnoZCnlVAADACnnbAAC6AAAkAADEAADGAADMAAB0AACuAAAIAABwCqnHCqmjCpFhCpEnCordCoMFCn3BAADiCn5DAACcCoHNCn8JAAB4CoGLCn_ZAADsCoBlAAAaCoFVCoEbAAFUAAFWAACqAAAACoLJCoKLAAAWAAB8AAB6CogNCoPJAAB4CofDCoSBAAAwCoUZAAHMCoYlCoXLAAAaAAFoCoeVCodLCocbAAFUAAFYAAFoAACqAACuCoqDCojBAAAwColZAAHMCopJCooLAAAWAAB8AAAKAACuCpDlCoyBCovDAAAwCoxFAADiAACuCo4JCo1NAAB4Co3LAAAWAAB8Co-ZCo7VAADWCo9bAAAuAAAkCpCFCpBDAACcAAAcAAC2AADCAABCCpxDCpidCphnCpKFAACcCpgBCpbNCpOZAAHyCpUVCpRlAAD0CpTbAAHwAAAuCpalCpXJAAGsCpZLAAAaAAH0AACqCpfJCpeLAAAAAAB8AAHcAAEkAABCCpwlCpvZCpunCprBCpobAAD6CpqVAAD0AAAkCptFAACcAAEkAABCAABAAADCCqlBCqkFCqTdCp8JCp3NAAAKCp7nCp6LAAE2AAB8AABCCqIVCqHNCqAZAAC2CqGLCqDlAAAaCqFbAACyAAAuAAH0AAHcCqSnCqRNCqMZAAC2CqQlCqPLAAAaAAH0AACqAAHcAABCCqjlCqinCqbJCqYNAAAKCqaLAAE2AAB8CqhZCqeVAADACqgbAAC6AAAkAABAAABCAADCAACuAAA6AAA8CrZLCrYNCrJJCrInCqthAAB4Cq5dCq0BCqxFAAAKCqzDAAAAAACuCq4FCq3DAAACAAA6AAEkCrHlCrABCq9DAAAACq_FAAAKAACuCrGZCrFFCrEDAAACAAA6AAEkAABAAADCAABCCrXhCrSBCrRnCrODAABqCrQFAADiAACuAABCCrWFCrVDAAACAAB0AAGCAAB2AABwAAAIDA6hC2XJCxsBCt1dCsMNCrhFAAAKCrxDCrkZAAAsCrmlAACCCronAAB4CrwVCrrjAAAwCrvTCrubAACAAABUAAAoAABYCrznAAB4CsLjCr2lAACCCr4ZAAAsCsKTCsDPCr8LAAAWCr-HAACmCsCVCsBfAAA8AAIUAABYCsJfCsGLAAAWCsIHAAB2AAE8AABCAACuAACcCs8FCsPnAADiCsRlAADkCsnfCsUHAAB2CsmPCsfTCsYDAAA6CseVCsbbAAIOCsdZAAC2AABUAABYCslVCsiZAAC2CskbAAIOAABUAABYAABwCs7PCs2TCs1HCssDAAB0Cs0VCsvLAAAICsxZAAC2CszbAAIQAABUAABYAABuCs6jCs5LAAAWAAB8AAAoAABCCtWDCs_jAAAwCtRTCtIPCtDfAAA6CtFHAAB0CtHLAAAAAABOCtQHCtLfAAB2CtPnCtOLAAAAAACOAABCAABwCtVnCtULAAAAAAB8AAAoCtonCtnLCtajAAAWCtmTCthfCteHAAB2CtgPAAH0AABwCtlPCtkHAAAIAAFQAAEGAACuAAACCt0TCtvPCtujCttLAAAWAAACAACcCtzHCtyfAAB2AABCAABwAACuCu3nCt4FAADiCuQDCt7LAAAACt9NAAB4CuPTCuIPCuBjAAAwCuHlCuEfAAA6CuGHAAB0AABOAAAaCuKjAAAwCuOfCuNHAAB2AABwAACOAAB8Cu2TCullCugVCuVLAAG0CudPCuYHAACoCuafAACqCucjAAC0AABOCufNAAB4AAACCukZCujbAAAuAAAkAABMCu1jCuuPCupfAAA8CurLAAAWCutHAACmAAFkCuyHCuxfAAB2AADCCu0LAAAWAAE8AAEAAACuCwbjCvYfCu7HAAB2CvRVCvQZCu_LAAAWCvJPCvCTAAA8CvEDAAAwCvIFCvHNAAAKAAB8AACuCvLDAAAwCvPFCvONAAAKAABwAAE8AABMCvXbCvWlCvVZAAAuAABMAABIAAAkCv-lCvtbCvcDAAAwCveLAAAWCvoTCvnPCviHAACmCvmNCvlZAAAuAABMAABuAABCCvsFCvrNAAAKAAB8AACuCv9VCvwTAAC0Cv8ZCvzLAAAWCv7HCv2DAAAwCv6FCv5NAAAKAAB8AACuAAHmAABKAAAkCwaPCwBLAAAWCwPHCwOVCwFTAACmCwNZCwIDAAAwCwMFCwLNAAAKAAB8AACuAABMAABICwZTCwYVCwXNCwUDAAAwCwWFAAAKAAFkAAA2AABIAAFqAABCCxrTCxUPCxBVCwqfCwhDAAA6CwjlAACqCwpFCwmLAAH0CwoNAAAKAAAaAACcCw4HCwtDAAB0CwvlAACoCw3FCw2ZCwzLAAAICw1NAAAKAAAaAABMAACcCxANCw_LCw8DAAAACw-FAAAKAACcAABOAABuCxTbCxSlCxJfCxGDAAA6CxIZAAAuAABMCxPHCxMDAAB0CxOZAAAuAABMCxRZAAAuAABMAABIAAAkCxqfCxXHAAB2CxjVCxiZCxhLCxcDAAAACxgFCxfNAAAKAABwAACcAAE6AABMCxpbCxolCxnZAAAuAABMAABIAAAkAABCAAAoCzydCybNCxwnAAB4CyMjCxzZAAAsCyLFCx2lAACCCx4DAAFMCyKbCx7LAAAWCyDHCyAPCx_TAACmAACYCyCfAAB2AABCCyJfCyIPCyHTAAA8AACYAADQAAISAABUAACaCyaDCyZFCyQZAAAsCyYTCyTlAACCCyXVCyWbAACgAABUAABYAAAoAACaAAD-CzxFCzYDCyxnCygLAAIYCywTCypPCykfAAEeCymjAACcCyoHAACeAABOCyrjAACcCyvfCyuHAAB2AABwAACOAAB8CzFHCy0fAAB2CzEPCy_TCy4lAACkCy6ZAACiCy-VCy9bAACgAABUAABYCzDjCzCLAAAWAAB8AAAoAABCCzXPCzWfCzRTCzKlAACsCzMZAAIWCzQVCzPbAACgAABUAABYCzVjCzULAAAWAAB8AAAoAABuAABwCzsnCzrLCzcjAAAWCzkfCzjTCzgHAAB2CziPAAH0AABwAACYCzqTCzpPCzoHAAAIAAIMAADKAACYAAFSCzwjCzvLAAAWAAFSAAD-AACaC2WZC0tlCz2bAAAuC0sVC0XTC0CPCz7HAACoCz9fAACqCz_jAAC0C0BLAAG0AABOC0ELAAG0C0GjAAC0C0QHC0JfAAB2C0PDC0OFC0NnAAFmAABCAACaAADKC0WDC0VnC0UNAAB4AABwAAE6AADQC0rFC0qDC0fnC0cLAAHKC0eNAAB4AAB8C0pjC0iNAAFMC0mHC0lLAAAWAAB8C0oLAAAWAAB8AAAoAACYAACaAAAkC1rjC1IfC1HVC0yLAAAWC1ANC01nAAB4C0_FC04DAAFMC06HAAB2C0-PC09TAAA8AACYAADQAACaC1GTC1DPAAA8C1FHAAB2AABwAAB8AABIC1qFC1VnC1MNAAB4C1OLAAAWC1UPC1TTC1SDAACcAAFSAAB8AADCC1pVC1YLAAAWC1iHC1hPC1cTAACmC1gDC1fNAAFMAAB8AACYAABCC1oTC1nNC1mDAAFMAAISAAA2AAFqAABIAACaC2VDC2UTC2HPC2GVC13fC12FC1zNAAIaC11LAAH0AAAaAACaC2BNC2AFC17nAAB4C19HAAF0C1_LAAACAABOAACaC2FHC2ELAAAIAAAaAAA2AABIC2TfC2SVC2LHAAB2C2RNC2QLC2PFAAACAACaAAB-AABwAABIAADCAAC-AAEMAABMDA5NC8mBC5tdC3aFC2dnAADiC25LC2qfC2hDAAACC2jjAAESC2pTC2mPAAEEC2oHAAD8AAAEAAAoC2sjAAESC24TC21VC2wDAAACC2ybAABkC20ZAAC2AABUC23lAADkAABYAAAoC3PfC28HAAD8C3OjC3NPC3ADAAAwC3GVC3DlAACqC3FTAAA8AAAMC3IZAAC2C3MbC3LTAAA8AAAMAABSAAAEAAE4C3ZjC3SlAADkC3YHC3XPC3WTAAHuAAAMAABCAAEKAAE4C4ODC31LC3eZAABmC3glAABoC3inAABqC30VC3tfC3mHAAA0C3ojAAAwC3sTC3rPAAA6AAAEAAAoC3zbC3yHC3xPAABaAABCAAEKAABUAABYC4LnC4CHC35ZAAHMC4BTC38PAABsC3-fAABuC4AjAAAwAAAYAAAMC4EjAAAwC4KfC4JPC4ITAAA6AAAMAAAEAABOC4NjAAAwAAE4C5WnC4xHC4SfAABuC4wLC4ljC4WZAADsC4kTC4fVC4aPAAAIC4cbAABkC4elAAAaAADwC4hPAAAIC4jlAAAaAACqAACuC4vPC4sVC4pbAABaC4rTAAAIAACuC4uTAAAIAACuAAEGAAFCC5VLC5EjC41ZAADsC43lAAAaC5DPC5CTC4_VC48bAABkC4-fAAA8AADuC5BfAAA8AADqAACuAAAEC5UfC5HZAAHMC5NlC5MPC5LTAADoAACuAAAEC5TbC5SVC5RPAAFaAAAEAADyAAD4AAEIAAFCC5sjC5rLC5gfC5fTC5cPAAA8C5eHAABOAAAEAACuC5qTC5jlAAAaC5pVC5oHC5nPAAAIAABCAAEKAABYAACuAAFCAACcC8lZC7QlC6TnC5yFAADiC58DC51bAAAuC57VC54TAABGC56LAABqAAAMAAAkC5-bAAAuC6SVC6JHC6ITC6DfAABuC6FPAACIC6HjAAC0AAEGAACuC6RPC6QTC6NfAACqC6PjAAC0AAEIAACuAAAEAAAkC6zjC6WDAAAwC6ofC6hFC6aHAAD8C6gPC6dVAACqC6fbAAAuAAAkAAAEC6nTC6kVAAC0C6mbAAAuAAAkAACuC6uTC6rVAAC0C6tbAAAuAAAkC6yFC6xLAAESAAAMAACuC7HfC7GTC7FLC6-PC65DAAA6C67VAACqC69bAAAuAAAkC7EHC7BFAAD8C7DDAAA0AACcAAAEAAE4AAAoC7PTC7OLC7NPC7MHAAAIAAEKAABCAAE4AAAoC8IfC7tjC7gFC7VnAADiC7fVC7YHAAD8C7aLAAESC7ePC7dTAAA8AAAMAAAEAABIC7iDAAAwC7sVC7rLC7mHAABOC7qPC7pTAAA8AACuAAAEAAFCAABIC71nC7wFAADiC70DC7zLAABqAABQAAEAC8HVC8GLC8FTC7-FC77PAAEEC79HAAD8AAAEC8EDC8BPAAA6C8DHAAA0AAAEAACcAAAoAABQAABIC8kHC8jPC8ejC8VFC8OnAADiC8UVC8RLAAESC8TTAAHuAAAMAABIC8XDAAAwC8dVC8cTC8bLAAAIAAFCAACuAABIC8iTC8hLAAAIAABQAAC-AADCAABiAABMDA4FC-5DC9adC9DjC80fC8tHAAFQC8zPC8wTAAA8C8yLAAACAAAMAAAEC82nAACcC84lAAEAC9CVC9BHC88LAAACC9APC8_TAAF0AAAMAABCAAEKAABYC9XnC9OfC9HHAABuC9NPC9KTAAEeC9MLAAACAAAMAAAEC9QLAAACC9WTC9VHC9UPAAF0AAAYAABOAAAMC9ZLAAACAAE4C-KnC9xHC9efAABuC9qlC9nTC9iVAAFmC9mZC9lbAAAuAAAkAABMC9pLAAACAAAMC9wPC9tTAAF0C9vjAACcAAC-AADCC-BlC-AZC9_PC98VC93fAACqC95TAAFmC97LAAACAAAMC9-bAAAuAAAkAAAEAABMC-JfC-IPC-FTAAEeC-HjAACcAAC-AAAEAABiC-4ZC-jlC-OLAAACC-ijC-ZHC-WVC-TPAAH6C-VTAAC0AAAMC-YbAAAuAAAkC-hPC-gfC-dVAACqC-fbAAAuAAAkAAEKAAAEAAE4C-3VC-mLAAACC-2jC-vfC-qHAAFQC-uPC-tTAAA8AAAMAAAEC-1HC-0PC-zTAAF0AAAMAABCAABiAABQAABIAABMC_3jC_2TC_ZdC_YLC_DfC_APAAA8C_CHAABOAAAEC_FlAAAaC_PVC_IbAABkC_KZAADsC_OHC_NPAAAIAADwAADuC_XnC_SZAADsC_WHC_VPAAAIAACqAADqAABYAAAAC_vVC_mPC_dfAAA8C_hHC_gLAAAIAAAAC_lZC_klAAC0AABiAABMC_uHC_rfC_qLAABOAAAAC_tlAAC0AADCAAAEC_1bC_0lC_zZAAAuAABMAABIAAAkAACYDA3nDAgdDALHC_8fAABuDAKPDAFVDAAbAABaDAELDADTAAAIAACYAAAADAJTDAILAAAIAAAAAACYAADKDAffDAePDAdTDAQZAAHMDAYVDAXLDAUbAABkDAWlAACqAAD6AAAADAclDAbLAADoAAAAAAD0AACYAAAEAAEODA2lDA1ZDAsHDAlfAABuDArPDAqLDApTAAAIAACYAAAAAADKDA0PDAzfDAwVAACqDAybAAAuAAAkAAEOAAAEAABMAAEMAAD-AACaAAAQDJUJDGZBDEWdDCfNDBAZAAAsDCenDBDFAAAKDB5lDBijDBVfDBIHAAA2DBKLAAAaDBSTDBNVAAC0DBPDAAGsDBRPAAA8AAE8DBUDAAGsAACuDBXDAAGsDBhTDBaVAAC0DBgPDBdHAAGyDBfLAAAaAAGwAAAUAACuDBufDBlHAAA2DBtDDBsTDBpPAAGuDBrLAAAAAAGIAADUAADmDB4PDB3DDB0HDBzTAAB0AADUDB2LAAAAAABOAADmAAAUDCdVDCcbDCJTDCEPDB_HAABaDCBjAAEiDCDDAACAAADmDCGDAACADCIjAAEiAADmDCTPDCMHAABaDCSDDCPLAAAADCRfAAFaAAGcAACuDCbfDCaDDCXHAABuDCZLAAAAAAAIAACuAAAUAAAuAADWAADYDEVnDDcFDDBjDCkDAACcDCufDCnHAAEYDCpLAAE2DCtPDCsTAAA8AAB8AABwDCwLAAE2DDAHDCzZAAC2DC_PDC-TDC7VDC4bAAEiDC6lAAC0AAAuDC9lAAGqAADWAAB8AAAUAAFiDDTfDDEHAAEYDDSLDDHZAAC2DDRTDDQPDDLlAAFeDDPVDDObAAFaAAAuAADWAABwAADUAAFcDDbLDDaTDDZPDDYHAAAIAAFiAAAUAADUAAFcDD8DDD5jDDwfDDhHAAEODDvPDDoVDDlTAAA8DDnLAAAAAAB8DDqZAAHyDDsLAAAADDuTAAA8AAB8AABwDD4PDD3HDD0TAAB0DD2LAAAAAAB8AAFiAAAUDD7LAAAAAAFcDEUjDETTDEGfDEBPAAA8DEFHDEELAABOAAACAABwDESHDENVDEMLDELPAAAIAAAUAAACDERPDEQLAAAIAAACAAAUAAFiAACuAADmAADYDGYZDGXlDGWnDFljDEubDEdDAAD6DEfFAAC6DEpfDEiHAADuDEoTDElPAAA8DEnLAAF6AAE8AACuDErNAAAgDEtLAAF6AAACDFKfDE5HDEyDAAEODE0FAAEYDE4TDE3VAAC0AAAkAACuDFJVDE8PAACqDFCFDE_LAAE2DFBTAAC0AAAIDFETAAC0DFIDDFHLAAAAAAAIAACuAAAkDFUFDFNNAAAKDFPLAAE2DFTTDFSVAAC0AAAkAAB8DFgDDFfPDFeVDFZHAAGkDFbLAAAADFdTAAC0AAGcAAAkAAAUDFkTDFjVAAC0AAAkAACuDF_NDFoFAAAKDF-DDFrbAAAgDF1fDFuHAABuDFwLAAAADF0PDFzVAACqAAAkAAGIDF9PDF6HDF5TAAB0AADUDF8LAAAAAABOAAAUAADmDGVLDGOfDGDDAAAADGNFDGGHAAEYDGMPDGJVAACqDGLbAAC6AAAkAABwAADmDGUHDGTTDGSPAAAIAAAUAADUAAFiAAFcAADYAADaAABMDJTFDIEDDHVdDHUnDG5NDGgZAAAsDGijAACcDG4TDGxPDGmHAAF0DGsVDGpfAAEeDGrLAAACAABODGufAAEeDGwLAAACAABODG3fDG0HAABuDG2LAAACAAGIAAAUAADUDG7jAACcDHTTDHMfDG_PAAEeDHLHDHKLDHDlAAFkDHFZAAFIDHJVDHIbAACgAAAuAADWAAFcAABwDHSPDHRHDHQLAAAIAAFcAAFiAAAUAADUAADYDIDlDICZDIBnDHsNDHbjAACcDHrTDHeVAAFmDHkHDHhfAABuDHjPAAF0AAAUDHmLAAACDHqPDHpbAAAgAAAkAAGIAADUDHujAACcDH4fDH3LDHyHAAIUDH2PDH1TAAEeAADUAABwAAFcDIALDH_TDH-HDH9PAAAIAAAUAAFiAADUAAFcAADYAABMAADaDJSjDJRTDIydDIhNDIYlDIRfDIMHAAA2DIOPAAA8DIQLAAAaAADQDIXPDIUHAAGyDIWLAAAaAAA0AAAUDIgnDIbZAAAsDIfVDIebAAEiAAAuAADWAADYDIxnDIqfDIlPAAA8DIpHDIoLAABOAAFSAABwDIwPDIvHDIuLAAAIAAFSAAFiAAAUAADYDJQlDJPZDJAfDI3VAAC0DI_bDI6LAAF6DI-NDI9nAAAgAADYAAFSAAAkDJOnDJHLDJEbAAF6DJGVAAC0AAAkDJNNDJKVAAC0DJMbAAAgAAAkAAFSAADYAABMAADaAACYAAAwAACaDNGNDNFnDLslDKZfDJaHAABuDKYPDJ9TDJejAAA8DJuDDJhFAAEeDJjVAACqDJndDJmLAADoAAAWDJtZDJsBDJrbAAFWAAAkAACaAABMDJ8FDJ7LDJydAADoDJ0VAACqDJ6ZDJ5BDJ4bAAC6AAAkAAAwAABMAAAWAADmDKXjDKWLDKBVAACUDKDdAAAaDKNFDKGDAAACDKMZDKLBDKKbAAC6AAAkAACYAABMDKVZDKUBDKTDDKSbAADOAAAkAACuAACaAABMAAAMAADUAAAEDLrPDLqHDLDTDKeVAACIDKwFDKhDAAF0DKjLAAAIDKvBDKqZDKndAAC2DKpbAAC6AAAkDKudDKtjAAGyAAAWAABMAAAADK2dDKzLAAAIDK1jAAGyAAAWDLCZDK5LAAAIDLBDDLABDK_bDK-jAAD6AAAWAAAkAACaAAFCAABMDLVFDLUjDLHDAACcDLLdDLKLAAAaAAAMDLTZDLSBDLPVAACIDLRbAAC6AAAkAACYAABMAADUDLpDDLoBDLnLDLgZDLbbAADODLddAABmDLfVAACIAAAkDLmdDLjVAACIDLljAAAaAADUAABMAAAMAACaAACuAAB2AAAUDNEdDNDVDMmjDMHfDLyHAABuDMGPDL1bAAFaDL9DDL4FAACcDL8BDL7ZAAHyAAAuAACaDL_TAAA8DMFBDMEFDMDZAAC2AAAuAACuAACYAAAEDMlPDMkHDMLbAABaDMTDDMOFAACcDMSBDMRZAAHyAAAuAACaDMdLDMWTAAAIDMcBDMbFDMaZAAC2AAAuAACuAACYDMjBDMiFDMhZAAC2AAAuAAFCAAAAAAB2AAAUDNCLDNBTDMqbAABkDM6DDMxHDMuPAAAIDMwfAABuAAAUDM5fDM0FAAACDM4BDM3ZAABmAAAuAACaAAB2DNAFDM_BDM-ZAAC2AAAuAAAwAADmAADUAAAWAADWAADaAADYAAAQ"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1836
