module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1244

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1216, 1984, 1472, 1824, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 144, 258, 260, 264, 272, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [68], [130], [40, 528, 544, 1040, 1056], [258], [129], [132], [514], [260]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨204, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨864, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨940, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨26016, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25866, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27648, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2464, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨2361, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨30976, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28729, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨28682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29452, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28832, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13568, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨98352, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨126985, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20640, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118793, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2752, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨279865, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15558, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨279818, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164611, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨113808, ⟨[(0,7), (4,7), (3,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨98307, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨2709, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨163920, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15520, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨281600, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98390, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22784, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13996, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨99152, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196780, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨851, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨98473, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨163845, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨196691, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411987, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329388, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨538880, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589984, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26124, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344224, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339968, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557065, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196704, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨163996, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨196614, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨164041, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨405600, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨409792, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655552, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346368, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394752, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨26304, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346630, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394592, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨23046, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396480, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨787722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410378, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412160, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163894, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨409612, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311354, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99077, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100805, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨100752, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨199104, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨170, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨311440, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98405, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨23136, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98458, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559621, ⟨[(0,6), (2,6), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559696, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592480, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164762, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨199178, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨166544, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨166409, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592128, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328960, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨190096, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329312, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨346720, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536736, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164656, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨164777, ⟨[(0,6), (4,6), (1,7), (4,7), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787872, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592390, ⟨[(1,6), (2,6), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨121424, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23123, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592467, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313936, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346707, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329222, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296528, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨329299, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨970, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨592437, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨787980, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219648, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330762, ⟨[(1,6), (4,6), (3,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨589834, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2649, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨118876, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311388, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557148, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217100, ⟨[(2,6), (4,6), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655372, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297993, ⟨[(0,6), (4,6), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨298076, ⟨[(2,6), (4,6), (0,7), (2,7), (3,8), (4,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨409766, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409749, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100954, ⟨[(1,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨311459, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313603, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨411910, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118928, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557200, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217280, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163939, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨121349, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨409706, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412000, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99273, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨99228, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨296453, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨296604, ⟨[(2,6), (4,6), (0,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨313648, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨296649, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨329418, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨411957, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196810, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨313701, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222730, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨313686, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222880, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199328, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨280006, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28870, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20678, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨311493, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26054, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199225, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨787910, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536774, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2502, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2451, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2726, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨199001, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨26278, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100617, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨919904, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26261, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20627, ⟨[(0,6), (1,6), (0,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166249, ⟨[(0,6), (4,6), (1,7), (2,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26003, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100969, ⟨[(0,6), (4,6), (1,7), (2,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨309513, ⟨[(0,6), (4,6), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨408121, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨307248, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨296240, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨344262, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨344211, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406272, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨536723, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307203, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2412, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨20588, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656138, ⟨[(1,6), (4,6), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨185232, ⟨[(0,7), (4,7), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656275, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344172, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410515, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25964, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408211, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨186883, ⟨[(0,6), (1,6), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨309648, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨298128, ⟨[(0,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨296195, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589971, ⟨[(0,6), (1,6), (0,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589881, ⟨[(0,6), (4,6), (0,7), (1,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨118981, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25913, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20537, ⟨[(0,6), (4,6), (0,7), (1,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨410425, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (2,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656185, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (2,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189961, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨185097, ⟨[(0,6), (4,6), (1,8), (2,8), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨190010, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557219, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨665088, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨100700, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨788160, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198924, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨917653, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655509, ⟨[(0,6), (2,6), (0,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312229, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21260, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨312124, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821814, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821859, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2666, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨788074, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26218, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨536684, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787820, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15507, ⟨[(0,6), (1,6), (0,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨558019, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199315, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨537536, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21440, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557914, ⟨[(1,6), (4,6), (0,7), (2,7), (1,8), (2,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199061, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨655466, ⟨[(1,6), (4,6), (1,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655449, ⟨[(0,6), (4,6), (0,7), (2,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101029, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨664928, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨675936, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨101014, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨344844, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨184515, ⟨[(0,6), (1,6), (2,7), (4,7), (1,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166339, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨298147, ⟨[(0,6), (1,6), (1,7), (4,7), (3,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨405587, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨917670, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919814, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166563, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657670, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166294, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨344921, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21337, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26201, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405510, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨396454, ⟨[(1,6), (2,6), (1,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨599296, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610304, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨15370, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨166458, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨852166, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557253, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590784, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166204, ⟨[(2,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨345024, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590741, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819258, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BV4PAeZLALahABDNAAGjAAB0AAsTAAJRAAAIAALXAAA2AAbdAAUDAAPHAACmAARFAAACAATnAABmAAD-AAaHAAXFAAAEAAZnAABmAAHwAAAaAAjDAAenAABmAAgHAACmAAiFAAACAAD-AArHAAmFAAAEAAqlAApnAABmAAHwAAEQAAAaAA4HAAvDAACmAAxFAAAEAA3RAA0XAAASAA2nAABmAADuAAAgAA6nAABmABCFAA9DAAACABBRABAXAAASAADuAAF6AAD-AElJABGfAAAqACiBABJDAAAAABLHAAAGAB9RABOXAAASABkdABRnAABmABTlAABsABbTABWZAAAwABabABZVAAAMAABqAAC0ABjVABeZAAAwABiFABhbAAAMAAC0AAAWAABqABmnAABmAB8ZABzVABujABrTAAA0ABtFAADoAAAWAByFABxTAAAUAADuAAD-AB7lAB4TAB3bAABuAAAQAB6bAABuAAAQAABMAABIACRdACAnAABmACQXACJjACETAAE6ACGlAABsACIFAADoAAAgACLZAAAwACPTACOFAABEAAD-AAF6AAAaAChXACUnAABmACgZACbTACYjAAE6ACaFAABEAAD-ACfjACeFAADoAAAgAAF6AABIAAAaAEiHAClDAACmADdRACoXAAASAC8dACrZAAAwACtlAABsAC1jACwFAABWACyTAAA0AC0nAABmAACwAC7FAC4TAAAKAC6nAABmAADuAABcADKVAC_nAABmADFTADCFAAAKADEjAAA0AABcADJjADIFAABWAACwAADuADUjADNFAABWADPTAAA0ADTlADSnAABmAACwAABMADYTADXFAAAKAABcADclADbnAABmAADuAABMAEDFADgjAABWAECTADxZADkdAAAwADqVADnlAABiADpXAAAWAAEOADsXAAAWADwlADvbAABuAAAQAABMAD5lAD0VAABiAD2XAAAWAD4dAABsAABQAD7XAAAWAEBdAEAVAD_bAABoAAF0AAGOAABQAAA-AETZAEGdAAAwAESjAERTAEKXAAE6AEQlAENbAABuAEPVAACEAAAQAAEOAAAgAABcAEhTAEgjAEXXAAE6AEfdAEalAABsAEeVAEdbAAE4AAF0AAGOAABQAABcAAAgAEknAABmAABwAHvHAEoDAACmAF2RAErXAAASAFHdAEuZAAAwAEwlAABsAE8jAEzFAABWAE7BAE2fAABaAE4TAAA0AE6nAABmAACyAAAuAFGfAE_nAABmAFFTAFCFAAAKAFEBAABaAAAuAADuAABGAFdTAFUVAFLFAAAKAFNjAAA0AFPnAABmAFTBAFSfAABaAABGAAAuAFWjAAA0AFcfAFZBAABaAFbFAAAKAAAuAABGAFfnAABmAFrlAFqfAFjBAABaAFpZAFmVAADCAFobAABuAAAQAADWAACyAF1fAF0jAFzVAFwBAABaAFyFAABWAAAuAABMAACWAACyAGqdAF5ZAAAwAGLjAF8FAABWAGKTAF_XAAE6AGJBAGCnAABmAGElAABsAGIVAGHbAAE4AABkAABqAAAuAAAgAGNlAABsAGfTAGSBAGRfAABaAABGAGeFAGdbAGWVAABoAGcfAGZXAAAWAGbnAABmAABqAABGAAHoAAAuAGpBAGinAABmAGoXAGnVAGmbAAAQAAFwAACEAADuAABYAG-XAG1TAGujAAE6AGwFAAAWAG0BAGzfAABaAABGAAAuAG9BAG4fAABaAG8jAG7FAABWAAAgAABGAABYAHYlAHXZAHCnAABmAHSTAHJFAHGVAABiAHIbAABuAAAQAHRjAHQBAHNVAACEAHPbAABuAAAQAAAuAAHwAHWjAHVFAABWAAAgAADuAABQAHgjAHbFAABWAHffAHeBAABaAAAuAAE2AHuTAHtBAHknAABmAHsFAHrVAHqZAHpfAABaAABGAABQAABMAAEQAABgAACWAHxnAABmAJjXAIsdAH1lAABsAIRjAH4TAAE6AH6RAAASAIGDAH9FAAB4AIFVAIEBAIBZAAAwAIDfAABCAAD6AAAuAADqAIQVAIJZAAAwAIPBAIOFAINbAAAQAAC0AAAgAABYAACSAIrFAIUZAAAwAIgTAIXDAAFQAIfBAIaRAAASAIeVAIdbAAAQAAC0AACSAAHWAIiRAAASAIqDAIpVAIoBAInbAAAQAAFwAAHWAACEAAF6AAD-AJKjAIvTAAE6AJBFAIyDAAB4AI0RAAASAJAZAI_BAI6VAI5fAABcAAHQAI-lAI9bAABuAAAOAAA8AABYAABIAJDRAAASAJJDAJIBAJHfAABCAAD6AAAuAAAgAJiFAJRDAJQBAJPfAABCAABGAAHWAJTRAAASAJhTAJgZAJfBAJaVAJZfAAHYAABGAJelAJdbAABuAAAOAAA8AAHWAABIAAF6AAD-AKzTAKCdAJnlAABsAJxjAJqRAAA0AJwVAJtbAAE4AJvZAAAwAABkAABqAKBFAKABAJ3DAJ2fAABCAABGAJ_RAJ6ZAAAwAJ-VAJ9bAAAMAAC0AABqAAAaAAHWAAD-AKcRAKFjAAA0AKbFAKQVAKPBAKKDAAAgAKOZAKNfAACeAABGAABIAAHWAKaBAKTDAAAgAKZZAKYlAKXbAABuAAAQAABMAABIAAHWAAD-AKyDAKtFAKmVAKhjAAB4AKlBAKkfAABCAABGAAHWAKsZAKrlAKqbAABuAAAQAABMAABQAKxfAKwBAABCAAAuAAD6AAAaALZfALCdALBjALAFAK5DAAB4AK7ZAAAwAK_RAK-BAABcAAD0AAAaAAAWAADuALIDALHjALGFAAB4AAAWAADuALYRALXZALSVALRjALQBALPFAABcAAAWAAD0AADuALWlALVbAABuAAAQAABMAABIAAAaAACyAVYDAPVRALeHAACmALgXAAASANYdALnNALkFAAACALmTAAAIAAAWAMdJALqBAAAAAMAfALtlAACoALvZAAAwAL3TAL2bALzVAAAMAL1nAAEUAABqAABuAL5nAAEUAL_VAL-FAL9bAAAMAABuAAAWAABqAMOTAMHlAMEjAAEAAMGFAAAgAABcAMNVAMKbAAAMAMMZAAAwAABuAAECAMcnAMRZAAAwAMXlAMWFAMVjAAEGAAC-AAAWAMbVAMabAAAMAABuAAECAABwAM3TAMgFAAAgAM2BAMrfAMklAAEMAMmZAAAwAMonAAGkAMqjAAA-AAD-AM1jAMulAAEAAM0VAMxbAAAMAMzZAAAwAABuAAEEAABGAAAuANJnANIBAM7fAAGkAM9ZAAAwANDlANCFANBjAAEGAABGAAAWANHVANGbAAAMAABuAADgAAD0ANXfANWBANNlAAEMANVVANQZAAAwANUFANTbAAAMAABuAAAWAABqAAD0AACyAOUTAN3nANcNAAAIANkfANfBAAGkANhJAAEUANjFAAAgAAAuANmFAAAgANylANtZANqbAADKANsVAADQAAAQANxBANwJAAAAAAD2AAAyAN2BAN1JAAAAAAD4AAByAN5FAAAgAOTjAOMfAODlAN-JAADMAOABAAA-AOCNAAAIAAAuAOLVAOGBAAA-AOIJAADMAOKNAAAIAAAuAABMAOSBAOPNAAAIAORJAAAAAAD6AABwAAD-AO-jAOnfAOmFAOfnAOaBAABcAOcNAAACAOeJAACYAAD0AOhBAABcAOjJAACYAOlNAAACAAD0AAAWAO3BAO2FAOxnAOsNAAACAOuJAAAAAOwlAAHqAADaAOzNAAACAO1JAAAAAACyAAAWAO9lAO8nAO7FAAHqAAAWAABwAAByAPUnAPTlAPMfAPDVAADQAPLFAPGBAAGkAPKbAPJZAADKAADsAAAQAAAWAPSZAPPbAADKAPRVAADQAAAQAADsAACWAADuAR7ZAPYdAAAwAROXAPbHAACmAP7FAPeTAAFQAP6jAPhNAAACAPvlAPknAAHqAPqfAPnVAAH8APpbAAH6AAH-APsVAAH8APubAAH6AAH-AP1BAPyJAAAAAP0fAABcAABUAP5fAP4JAACYAAH0AAByAAA0AQ5lAQanAQJfAQAJAAEUAQCBAAGkAQINAQFjAACAAQHTAAA2AAA0AAAuAQRjAQMTAADuAQObAADKAQQVAABqAABoAQZTAQUNAAA2AQYBAQXJAAAAAABGAABcAAA0AQ4jAQtfAQkVAQfJAAGMAQhBAAHmAQjNAACQAAAuAQsbAQnBAAF0AQpJAAFoAQrNAAB8AAAuAAH-AQ3BAQwJAAAAAQ2NAQzVAACQAQ1bAAB8AAH-AAD6AABwAAD-ARNTARMjAQ9nAADuARFfARABAAHuARCJAAC8ARENAAA2AAAuARLBARIJAAAAARKNAAA2AAD4AABwAACaAAHgAR6nARRHAACmAR5lARmjARVFAAHqARXbAADKARlTARaNAACAARgBARdJAAAAARfVAACEAAAQARkJARjVAACEAAAQAAAuAAAWARwfARpBAAGkARrJAAEUARvNARuFAAACAAGsAAFSAR4BAR3FAR0NAAACAR2JAAAAAABGAAGsAAFWAACCAADAAUNXAS8TAR_HAACmASflASIjASDVAACEASFnAADuASHdAACWAAIAASKFAAFQASenASVfASOVAABqASQJAAEUASSBAAGkASUNAAA2AAAuASXVAABqASdBASaJAAAAAScNAAA2AABGAABcAAD-AShFAAFQAS1jASknAADuASufAStVASoJAAC8ASqNAAA2ASsBAAHuAAAuAADCAS0dASzVASybAAAQAABuAADCAAIAAS7dAS6VAS5bAAAQAABuAADCAACaATclATbjATGFATBNAAACATDdAAEGATFnAAHqAAIAATYdATPfATKBAAEMATMJAACoATONAAB-AAAuATRNAAB-ATTVAABMATXBATWJAAAAAABUAACeATaHAACmAAG0AAA0ATeHAACmAT-FAT9jATufATjBAABcATlJAACYATnNAAACATtdATsVATrbAAAQAABuAADCAAH0AT0BATxJAAAAATzNAAACAABUAT8dAT7VAT4NAAACAT6bAAAQAABuAADCAAAyAAA0AUMdAULVAUKjAUFfAUEbAAAQAABuAUJBAUIbAAAQAABuAACeAAA0AADCAAG0AVXdAVWnAURHAACmAVBjAUmlAUVFAAEGAUdfAUYNAAB-AUaJAACoAUcBAAEMAAAuAUfNAAB-AUlTAUkBAUjJAAAAAAGoAAFWAAAWAU0fAUpBAAGkAUrJAAEUAUtNAACAAUzTAUyVAUxbAAGmAABuAADCAAD0AVABAU3NAACAAU5JAAAAAU_VAU-TAU9bAAGmAABuAABUAADCAAFWAVNfAVEBAAGkAVMTAVHJAAEUAVLNAVKFAAACAAGsAAFSAAA0AVVBAVUFAVRNAAACAVTJAAAAAABGAAGsAAFWAADAAABQAZ8RAYDdAVcZAAAwAW0lAWFjAVgNAAB-AViTAAEAAVkXAAASAVyHAVnFAACaAVtJAVqfAACoAVsBAAAGAABCAVxBAVwfAAByAABOAAAuAWEnAV7JAV2fAACoAV6BAV5FAAEIAAAWAABCAWDBAWCFAV_VAADQAWBfAABcAAEKAAAWAAD0AADyAWHXAAASAWbHAWaFAWLTAAAKAWTfAWOJAACoAWQBAAByAWSNAAAEAABeAWVNAAAEAWZJAWYBAAAGAABCAABGAAB4AWznAWyTAWfVAADQAWpfAWiJAACoAWoFAWlBAAGyAWnNAAAIAABeAAB4AWxBAWwFAWtJAAAUAWvNAAAIAABGAAB4AABCAAC6AADyAX6HAXbFAW4TAAAKAW6NAAAEAXKBAW9JAAAGAXFjAXAfAABcAXEVAXDbAAAMAABuAADgAXJVAXIbAAAMAABuAACEAXUJAXTfAXOjAAB2AXSVAXRbAAAMAABuAACEAABCAXajAXZVAXYbAAAMAABuAADiAABeAX5jAXsBAXlTAXgfAADOAXiNAAAIAXkJAAAGAABOAXnJAAAGAXrVAXqbAAAMAABuAADeAX4fAXzTAXwNAAAIAXyJAADMAAAuAX3VAX2bAAAMAABuAADeAABCAAB4AX8XAAASAYCnAYBVAYAbAAAMAABuAADwAADyAZbHAYGXAAASAYeTAYJFAAAKAYdjAYMNAAAIAYSfAYPJAADMAYRBAADOAAAuAYYVAYXBAYWJAAAGAABOAABCAYcBAYbJAAAGAABOAABCAAB4AZEFAY1nAYijAAD-AY0lAYlNAAAEAYrJAYofAAEUAYqBAAAGAABCAYzZAYyBAYvVAADQAYxbAADKAAAQAABeAADsAACWAZDjAY4NAAAEAY-JAY7fAAB2AY9BAAAGAABCAZCBAZBfAABcAACyAADYAADuAZalAZZnAZYjAZJNAACAAZPJAZMfAAEUAZOBAAAGAABCAZXZAZWBAZTVAADQAZVbAADKAAAQAAAuAACMAAB4AADSAACIAZ7ZAZeXAAASAZ6lAZ5nAZmjAZjVAADQAZlbAADKAAAQAZ4TAZpNAAAIAZxJAZsfAAEUAZwBAZvFAAAUAAB4AABCAZ3BAZ0VAADQAZ2bAADKAAAQAABeAAC6AADyAACOAABIAcQHAbBFAaANAAAEAagBAaDJAAAGAabTAaGXAAAWAaanAaPdAaKjAAD-AaMZAAAwAaOfAABwAABGAaTVAaSlAADqAACCAaZlAaYZAaXbAADKAAAQAABQAABMAADAAafjAaefAABcAABUAAA0Aa6TAajXAAAWAavdAaunAanjAAD-AapZAAAwAatfAasJAAEUAABeAABCAADAAa5lAa4nAazVAADqAa3ZAa2bAADKAAAQAABQAADAAACCAbAjAa_JAa-fAAB2AABCAABYAAA0AcPTAbkXAbjjAbGNAAA2AbMfAbJJAAC8AbLBAAC-AAAuAbeVAbPlAACEAbZbAbSZAABKAbUnAADuAbYBAbXJAAAGAABOAABCAbdBAbcJAAAGAABOAABCAbiBAbhJAAAGAABOAABCAAB4AcOnAb3dAb2jAbpNAACAAbrZAAAwAbxfAbuBAABwAbwJAAEUAAAuAb1BAb0JAAAGAABOAABCAAB4AcNlAcMjAb7NAACAAcLZAcEJAb_bAADKAcBBAAAGAcDVAACEAAAQAcKBAcHVAACEAcJbAADKAAAQAAAuAABQAAB4AACCAADAAAAgAeYXAdjdAdinAczTAcWjAADuAcYZAAAwAculAcbVAABMAclfAceJAACoAckFAchBAACwAcjNAAA2AABeAAB4ActBAcsFAcpJAABEAcrNAAA2AABGAAB4AABCAcybAcxVAAAQAADCAABuAdhjAdKlAc3NAAB-Ac_JAc6fAACoAc-BAc9FAAEIAAAgAABCAdBVAABMAdJBAdEZAAAwAdIFAdHfAABcAABUAAAgAABYAdMZAAAwAdgVAdXfAdWFAdRBAABcAdTJAAEUAdVNAACAAABYAAAgAdfBAdeFAdbJAAGwAddNAACAAABUAAAgAABCAADCAAA0AADyAeXlAeWnAd_TAdojAADuAd-ZAdrVAABqAd1fAduJAAEUAd0FAdxBAACwAdzNAAA2AABeAAB4Ad9BAd8FAd5JAABEAd7NAAA2AABGAAB4AABCAABIAeVZAeUjAeDNAACAAeLJAeGfAAEUAeKFAeJBAAGuAABCAAAgAeTBAeSFAePVAABqAeRbAADKAAAOAAAgAABYAAA0AABIAADyAACOAAAaA2tNAmkJAglfAeejAABGAfYTAe_FAeiXAAA2AekHAAAEAewDAenhAABOAepRAAAgAetdAesnAAEUAADAAevnAAEUAADAAe4dAeznAAEUAe3RAe2hAABUAADyAAAaAe-RAe7hAABUAe9nAAEUAADyAAAaAfBXAAA2AfLRAfEhAABUAfKDAfHHAADkAfJnAAEUAAD-AAB4AfNnAAEUAfXDAfWhAfTdAfSHAACuAAD-AfVHAACuAAD-AADAAAHwAf0FAfbHAAAEAfrDAfehAABOAfqRAfhXAAFMAfndAfklAACoAfmnAAEUAADuAfpnAAEUAADuAAA0AftnAAEUAfzXAfyRAfxhAACiAADyAAF6AADuAgOHAgFDAf4hAACuAgERAf7XAAAaAgBdAf-lAACoAgAnAAEUAADuAgDnAAEUAADuAAA0AgNhAgKXAgJRAACiAAAgAgMnAAEUAADuAAB4AgkXAgVdAgSlAACoAgUnAAEUAAD-AgdRAgYhAACiAgcDAgbnAAEUAAD-AAB4AgjDAgilAghnAAEUAAD-AACaAAAgAAAWAjHBAiADAgpFAAAuAgrHAAAGAhDTAg2jAgvXAAA2AgxRAABYAgzhAABeAg1nAACAAADAAg4RAABYAg6XAAA2AhChAg_dAg-nAAGQAAD-AhBnAAGQAAD-AAGsAhjjAhUdAhTXAhIlAAB-AhKhAABeAhMZAAFcAhORAAFOAhSVAhRbAAAQAABuAADCAAAWAhiXAhXRAAFOAhhZAhahAABeAhglAhdVAACQAhfbAAHoAABoAAHgAAG0AAAWAh_XAhydAhnRAAFOAhtVAhsnAhrhAAGQAAA0AAD-AhxnAhwhAAGQAAA0AAD-Ah0RAAFOAh-ZAh9lAh8nAh5bAAFyAh7VAABqAABoAAD-AACaAAG0AAAWAiCHAAAGAiEFAAAuAiiTAiPjAiIXAAA2AiORAiLhAAA0AiNnAACAAADyAAAaAiZdAiSXAAA2AiYRAiXhAiWnAAIKAAD-AAB4AAAaAibXAAA2AihRAighAifnAAIKAAD-AAB4AAAaAi4jAivdAiuXAinlAAB-AitRAiqhAACkAisnAACAAADyAAAgAAAWAi3XAi2RAizhAACkAi1nAACAAADyAAAgAAAWAjGXAjFRAjAdAi_nAi-hAADAAAB4AAD-AjEhAjDnAADAAAD-AAB4AAAgAAAWAkZHAjsDAjLFAAAEAjrjAjcTAjPRAADkAjRXAAA2AjXdAjUhAAEwAjWnAACAAADAAjZnAACAAjbhAAEwAADAAjehAAEwAjqRAjhXAAAaAjndAjklAAB-AjmnAACAAACwAjpnAACAAACwAACeAABcAjuFAAAEAkYjAkPTAjyXAAA2AkAlAj_hAj2RAAA0Aj4dAAB-Aj6VAACEAj-ZAj9bAABuAAAQAABQAABCAkERAkDhAAA0AABCAkOVAkNdAkIbAACGAkMZAkLhAAEWAABCAAF0AAEOAAGOAkXhAkWRAkTXAACkAkVnAACAAACwAAAgAABCAABcAlZdAk8XAk7nAkejAACAAkoRAkhhAADAAkjZAABQAknDAkmFAAFMAABcAABCAkqTAAA2Ak6DAk5FAkuZAAFAAk0lAkxVAABMAkzhAAFsAAA0Ak4VAk3bAAAQAAFwAACEAABcAAA-AABwAlYnAk_jAACAAlXTAlIRAlDhAAIKAlHDAlGFAAAgAABcAABCAlWhAlVDAlUFAlNlAAFsAlPZAAFAAlTVAlSbAACGAAFkAAECAABcAAAaAAFWAAC-AABwAl1XAl0nAldjAACAAlfTAAA2AlnRAlihAADAAlmDAllFAAFMAABcAABCAlzlAlyZAlxDAlwFAltbAAFKAlvVAABqAAGeAABcAAA-AAGgAAByAABwAmjlAmUhAmFTAl8RAl7nAAIKAABwAmEZAmDnAmAVAAGqAmCbAABuAAAQAABwAABQAmTjAmSFAmJDAAB4AmRZAmQRAmNVAADCAmPbAABuAAAQAAAaAABIAAAWAAC-AmiZAmhnAmYjAACAAmgTAmfRAmeDAmdFAAAgAABcAABCAAFWAAC-AABwAAAyAAByArSHApDDAmoFAAAEAnqhAmzRAmsTAADkAmuXAAAaAmwnAADyAmyjAAEwAADuAm1jAAEwAnNlAm4dAACOAnCXAm7VAADwAm9TAAA2AnBBAnAfAABCAADMAAAUAnMZAnFnAADyAnLTAnIVAAEsAnKbAABuAAAQAADuAABQAnlTAnQXAAA2AngdAnTZAABIAnbfAnWnAADyAnaVAnZbAACGAABkAABqAnfVAnebAACGAAFoAAFqAnkfAnjBAABCAAEuAAEoAnpfAnoBAABCAAAUAADMAoWRAntTAADkAnvXAAAaAn9jAnynAACAAn4dAn3fAn2BAAB6AADmAAAqAn8fAn7BAAB6AADmAAAqAoNdAoMBAoHVAoClAAA8AoEZAABIAoGbAAAOAABuAoLnAoKfAABwAAAqAADuAADoAoVnAoUlAoTBAoSfAABwAAAqAADoAACWAADuApCfAoxjAoanAACAAowXAorVAoelAACQAomZAohdAABIAojBAAB6AolTAAA2AAAUAooTAAA2AoqBAAB6AAAUAotBAAB6AovTAAA2AAAUAADAApBTAo0XAAA2Ao6dAo5nAo4BAABwAADoAADAApAlAo_nAo-BAABwAADoAADAAACCAAA0AAAqApFFAAAEAqZjAqCTApJXAAA2AphlApMdAAB-ApOnAACAApahApRRAAA0ApZZApYBApVVAACEApXbAABuAAAQAAAAAABQApgRApfBApefAAB6AAAqAAAAAADAAppRApkhAAA0ApofApnBAAB6AAAAAAAqAp3dApsnAACAAp2hAp1VAp0BApxZAAEWApzbAACGAABkAAAAAABqAADAAqBfAp6nAACAAqAVAp_ZAp-BAAB6AAAAAABQAABMAAEoAqYBAqFfAAB6AqXhAqWRAqJXAACkAqTlAqMdAAB-AqOVAADCAqSZAqRbAABuAAAQAACMAqVnAACAAAG4AAAgAAAqAAAAAqtTAqsfAqrBAqqhAqfRAAEgAqhXAAA2AqldAqknAABwAAHwAqplAqonAABwAAHwAAEQAAB4AAAAAACYArRRArQhAq9XAq4lAqzVAADCAq3BAq2fAAFWAACYAAAAAq8fAq7BAAFWAAAAAACYArHlArGBArFfArCdAAByArEnAABwAADuAACYAAAAArPfArOVArNnArMBAABwAAAAAADuAACEAACYAAB4AAAgAwydAt_XAsaRArrhArYlAACCAraZAABQArcnAADAAriDArfFAAFMArhjAACkAAD-ArqfArljAACkArpFAroBAACgAAAAAAD-AAISAsNDAruFAAFMAr8jArxlAAB-ArzZAABQAr7fAr2TAAA2Ar4nAACAAr6BAAHkAAGSAAAqAr-ZAABQAsMBAsFlAsCVAABMAsEfAAEOAAAqAsHTAAA2AsLVAsKbAAAQAABuAACEAADoAsZnAsQjAACAAsSZAABQAsYFAsXfAsWBAAIIAAAAAAAqAAB4AADyAscTAAA2AtMjAsflAAB-As7hAswDAsjFAAB4AsvBAsmZAAEWAssVAspbAAAQAsrfAABCAAFoAsufAABCAAFqAAAUAsynAACAAs6VAs5BAs2ZAAEWAs4bAAAQAAC0AAAAAACSAtLVAtIDAs_bAAAQAtHfAtEBAtDZAAHiAABuAtGnAACAAAGSAAAqAtKnAACAAADyAADCAtwFAtjnAtYlAtXhAtSDAAFsAtWBAtVfAAFCAADMAAAAAAA0AtifAtdZAtchAAIAAAA0AthVAtgbAAAQAAFwAACEAADMAtvDAtuhAtnlAAFsAttVAtqZAAFAAtsbAAAQAAFwAACEAAA0AAF6At-BAt9DAt4VAt3hAt2fAABCAADMAAA0At8hAt7fAABCAADMAAA0AAAgAAAUAvbnAuCjAACAAu4RAuVTAuGhAAIKAuODAuJFAAAgAuNfAuMBAAHIAADoAAAqAuUfAuTFAuSBAAIIAAAAAAB4AAAqAu3FAuwDAuhlAuahAAFsAucVAAE8AugBAuffAAFCAAAqAAFGAujZAAFAAurBAumfAAIIAuqbAupVAAFEAACEAAFoAuvbAuuVAAFEAACEAAFmAu2hAu1BAu0fAAIIAAIEAAAAAAC6AAAWAvQFAvPDAvKhAu9ZAAFAAu_lAAFsAvDfAvCBAABCAAAYAvJTAvIVAvHbAACGAAFoAAFqAADMAvOfAvNBAAIIAAAYAAAqAAAaAvaTAvZhAvYfAvXDAvWBAABCAAAYAAAaAAIMAAGsAAAWAwXDAv8FAvthAvglAAFsAvijAAB4AvsTAvlRAAAgAvnZAAFAAvrVAvqbAACGAABkAABqAADuAv7RAvwTAAAgAv6jAvzlAAB-Av1ZAAFAAv5fAv4BAABcAAGSAAAqAADuAADAAwWjAwVTAwIRAwBhAAA0AwDlAAB-AwHfAwGBAAA-AAGSAAAqAwUhAwLlAAB-AwTBAwOZAAEWAwSVAwRbAACGAABkAABqAAAYAADAAAAWAAD-AwxhAwwRAwlTAwclAAIOAweZAAHOAwkfAwjbAwiVAACGAABqAAC0AAISAwvjAwolAAB-AwufAwtFAwsBAABcAAAAAAAWAAISAADuAAAaAADyA0iDAyfRAxihAw9XAw4nAADAAw6jAACkAw8FAAFMAAD-AxTTAxAnAAIKAxGlAxDjAAA0AxFFAAAgAAD-AxMBAxJFAAAgAxLjAAA0AACaAxSVAxPFAAAgAxRjAAA0AACaAABMAxblAxaFAxXnAAIGAxZjAAB4AADuAAAWAxhjAxgVAxfFAAB4AAAWAABMAACWAyOBAxvFAxmXAAFMAxufAxpnAAIIAxrTAAAgAxtjAABcAADuAAAqAx5jAx0TAxzfAAA-AAAqAx4XAx3fAAHkAAAqAAAWAyBTAyAnAx_lAx-fAAHIAAAqAACaAAD-AyNlAyMXAyLnAyGVAABqAyKZAyJbAABkAABoAAD8AAD-AAAWAACaAyeZAydnAyWXAyTFAAFMAyVjAACAAADoAyYjAACAAycTAybFAAAgAADoAAFGAAGSAAGYAztXAyiTAAA2AzKBAyvFAyqjAynfAABcAyphAAB4AAAqAyufAythAABCAAA0AADMAzBjAy8lAy7ZAy0VAACQAy6bAy3fAAF0Ay5hAABuAAAqAABoAAG0AzAhAy_fAABCAAG2AAHgAzJlAzIhAzHZAzGfAABCAADMAAG0AAA0AACaAzejAzdFAzcZAzTlAzQnAACAAzShAAB4AAGSAzbVAzWnAACAAzafAzZhAAB4AAGSAABwAAA4AAGYAAAUAzsFAzrfAzqlAzpnAzoZAzlbAAFKAznVAABqAAGWAAGYAAGcAAGaAADMAAAUA0hBA0ShA0BFAz-lAz9ZAz0jAAB4Az2nAAIGAz8TAz5VAADeAz7bAABuAAAQAADuAABQA0AfAABCAAEoA0RTA0OlA0NZA0GbAABuA0MVA0JjAACEA0LfAABCAAIMAAAQAABQA0QfAABCAAEoAAAWA0glA0fZA0YjA0XnAACAAADAA0eFA0dnA0cfAAIIAAAqAADAAAGsAABQAACCAAAYA2ERA1rhA1qZA0znA0oXAADAA0qTAAIKA0wlA0tVAADCA0vbAABuAAAQA0yjAACAAACWA1PlA0-jA03TAAA0A05VAADCA07XAACkA09bAABuAAAQA1OFA1NBA1ITA1DVAADCA1FXAAA2A1HbAABuAAAQA1KVAADCA1MbAABuAAGmAAAAAAD-A1pfA1YXA1TjAACkA1XFA1WBAACgAAAAAACaA1oVA1hjA1gBA1dFAABcA1fTAAA0AAAWAAAAA1nFA1mTA1lBAACeAAAAAACWAACaAABMAACcAABIA2DZA2CnA1vjAACAA2BlA14TA13BA12FA11fAAIIAAAqAAB4AAAAA2AXA1_fA1-FA19BAAIIAAAAAAB4AAAqAAC6AACOAADyAABIA2sXA2hlA2ITAAA2A2YjA2XZA2WBA2NVAACQA2VFA2QnAACAA2UhA2TbAABuAAAOAADyAAAgAAAAAABIA2gBA2fFA2enA2dfAAIIAADMAAF6AAAgAAAAA2jTAAA2A2rjA2qBA2pFA2ofAABcAACcAAAgAAAAAACUAAAaBHNJBA8jA8xTA5MFA3XXA20fAAC8A3KDA23RAAAgA25hAAB4A27nAADuA3FdA2-lAACWA3AZAACMA3EVA3DbAAAQAABuAADCA3HBAABEA3JHAAAWAABwA3MHAAAWA3OnAADuA3SdA3RBAABEAABwA3WhA3VBAABEAABwAADyA4lHA36dA3bfAAB2A3lDA3elAACaA3gnAAD-A3iRAAAgA3khAAB4AADAA3nlAACaA3pnAAD-A3xRA3sZAAG0A3uBAAAGA3whAAA0AABCA35VA30bAABoA34ZA33hAAD8AADAAABkAABqA38nAAD-A4QRA3_fAAB2A4BhAAA0A4JVA4IZA4FDAAAgA4HBAAAGAABCAAIAA4PlA4MDAAAgA4OBAAAGAABCAABMA4khA4dVA4UfAAB2A4cZA4XlAACEA4ZBAAAGA4bDAAB4AAEOAABQA4jZA4ilA4hbAABuAAAQAABMAABQAADAA43DA4uBA4pRAAAgA4rnAAGwA4thAAB4AADAA4wRAAAgA4yhAAB4A42fA41nAAEUAADAAAFWA5LRA46hAAA0A5ClA5BnA4-BAAGuA5AfAAEUAABCAADyA5KdA5JnA5GfAAEUA5IBAAGwAABCAADyAACOAAAaA6OXA5PfAAC8A6NDA5kHA5ThAAC6A5VRAAAaA5hVA5YlAACEA5eZA5bbAAICA5dBAAAGAACqA5gBAAAGAACqA5jBAAAGAACqA6EBA5nRAAFOA5zdA5qlAACWA5shAAHKA5yVA5vbAAAQA5xZAAFcAABuAADCA51nAADuA6DZA58VA55lAACEA57hAAHKAAGAA5-hAAHKA6ClA6BbAAGGAAGEAADCAAF4A6IdA6HnAADuAABwA6MhA6LnAADuAABwAACqAAACA7uRA7tDA6yHA6fdA6UfAAC4A6WlAACUA6YnAAF6A6aZAABIA6chAAA0A6eBAAAGAACqA6hnAAF6A6jhAAA0A6rVA6mBAAAGA6qZA6pfAAC4AACqAAIAA6xlA6uBAAAGA6wfAAC4AACqAABMA7OBA7BdA62fAAA-A64lAAGCA66nAAF-A68ZAAFcA7AbA6_VAAFgAABqAAHCA7DnAAF-A7LlA7KZA7HVAACEA7JbAAFwAAAQAAF4A7NhAAA0AAGAA7qfA7bdA7SZAAF8A7UlAACoA7WnAAEUA7abA7ZVAADEAABqAAHCA7jVA7ehAAA0A7iZA7hlAACEAAGAAAF4A7plA7oZA7nbAAFwAAAQAAF4AABMA7shAAA0AACqAAACA8wHA8JdA8IDA7_hA70ZAABIA72fAACuA74nAADyA76lAACOA7-VA79bAAE0AABkAABqA8BZAABIA8HnA8EfAAEUA8GBAAAGAACqAADAAAACA8ZnA8MBAAAGA8OfAAEUA8YlA8XDA8WZA8TbAAC0A8VVAACEAAAQAABQAAACAAEyA8vhA8uZA8llA8kDA8fBAAAGA8hVAACEA8jbAABuAAAQAAACA8tVA8oBAAAGA8sDA8rfAACuAAEyAAACAABMAABQAADAAAF2A_NFA9sHA81nAAD-A9VhA84fAAB2A9URA87XAAGsA9DdA8-lAACaA9ADAAB4A9CBAAAGAAG6A9NVA9MZA9HlAADCA9JBAAAGA9LDAAB4AAG6AACsA9TlA9SZA9RbAABuAAAQAACsAABMAAAIA9rXA9qRA9jdA9alAACaA9cDAAAaA9eZAABQA9gBAAAGA9ifAAB2AABCA9lfAAB2A9nDAAAaA9pBAAAGAABCAAAIAAC2A-SDA93BA9whAAB4A9ynAAGwA92XA91RAAFOAAAIAAC2A95hAAB4A-NXA-MRA-DlA9-nAAHsA-AdAAEQA-CfAAHyAABwA-FfAAHyA-LdA-IZAABQA-KnAAHwAABwAAByAAAIA-RfA-QnAAEUAAC2AAFiA_MXA-1dA-glA-fRA-YhAACCA-enA-bBAAEIA-dfAACoAABCAADyAAAIA-0RA-rhA-knAADAA-mZAABQA-oBAAHSA-qfAACiAABwA-znA-uZAABQA-wBAAGwA-yfAAEUAABCAADyAAAIA_BnA_ARA-5hAADAA-_lA-8BAAGuA--fAAEUAABCAACOAAAIA_LhA_KRA_JZA_GfAACiA_IBAAHSAABwAABIAAAIAADyAAG8BABHBAADA_phA_SBAAAGA_oRA_VXAAAaA_ddA_YlAACOA_anAADyA_cfAACuAACwA_fnAADyA_jVA_ifAACuAACwA_nlA_mfAACuAACwAABMAAAIA__RA_sXAAAaA_2dA_vBAAAGA_1fA_ylAACoA_0nAAEUAAC2AACqA_-nA_9lA_6BAAAGA_8fAAEUAACqAADIAAC2AAAIAAACBA7XBA6RBAhdBAShBAHlAACCBAJnAADABALZAABQBARDBAOBAAFOBAQfAACiAABwAAACBAgDBAVZAABQBAblBAYfAACoBAaBAAFOAACqBAfVBAebAAAQAABuAADGAAACBArhBAknAADABAqDBAnfAACiBApBAAFOAABwAAACBA5DBA4ZBA3lBAwBAAFOBA2fBAzVAAGMBA1bAAGKAABoAACqAAGAAAF4AAACAAAIAAAWBHMhBE7DBCoHBBhdBBClAACOBBEZAABIBBSRBBHXAAAaBBJnAADyBBRTBBMfAACuBBQVBBPbAAAOAAB8AABqAADuBBUnAADyBBgVBBfXBBeTBBZFAAAWBBbBAAAGBBdbAAAQAAB8AAAIAAFYAACKBB9XBBkRAAAaBBmnAADyBByVBBpfAACuBBxZBBsBAAAGBBwFBBvTAAAWAAAIAABcAAHcBB8TBB1BAAAGBB3FAAAWBB7ZBB6fAACuAABcAAHcAAAIBB_nAADyBCZlBCYTBCLRBCEfAACuBCGVAADCBCIBAAAGBCKFAAAgAABcBCXZBCOfAACuBCQbAABuBCWVBCTBAAAGBCVFAADeAABcAAAQAABQAADuBCnRBCmTBClVBCefAACuBCkZBChBAAAGBCjFAAAgAABcAAHcAABMAACWAAEeBDWRBC_XBCsnAADABC4dBCvlAACCBCxZAABQBC3FBC0BAAFOBC2fAACiAABwAAD-BC-FBC7fAACiBC9BAAFOAABwAAD-BDRnBDCBAAGQBDEfAAEUBDKlBDJTBDIFAAAgAABcAAC-BDQdBDPTBDOFAAAgAABcAAC-AAByBDVTBDUFAAAgAAD-AADuBEAnBDrdBDaBAAGQBDcfAAEUBDqXBDllBDgVAABMBDkFBDjTAACIAAAIAABcBDpTBDoFAADSAABcAAAIAAFeBD3XBD2TBDvFAADSBD1lBDyfAAEUBD0BAAGQAABcAACaAAAIBD_lBD-ZBD7BAAGQBD9fAAEUAAFeAABQAAEeBEWXBEVFBEUTBEPdBEGlAACIBEIZAACMBEOVBELBAABEBENbAAAQAAB8AACKBERfAAHeBETBAABEAABwAAAIAAD-BE6lBEvZBEuTBEjBBEcdAAFcBEiFBEfVAADeBEhbAABuAAAQAAD-BEtfBEsFBEndAACoBEpVAADeBErbAABuAAAQAAD-AABwAAAIBE5dBE4FBE3TBE0BAAFuBE2fAACoAABwAAAIAAD-AABQAAFYBF5RBFGXBE_fAACiBFBnAADABFFHBFEBAAAGAAEYAAHUBFeHBFbfBFUdBFLlAACoBFNZAAESBFPnAAEUBFTTBFSFAAEiAAACAADuBFWnAAEUBFaTBFZFAAEiAAACAADuBFdBAAAGAAEYBF4nBFpdBFifAAEUBFoBBFnTBFmFAAIQAAACAAG8AAEYBF3lBF2ZBFtVAADCBF1TBF0FBFxBAAIQBFzbAABuAAAQAAACAAG8AABIAAEcAAHUBGnHBGYlBGVfBF-dAACoBGIXBGBVAAGMBGDnAAEUBGHTBGGFAAAWAAACAAAIBGUZBGLnAAEUBGTTBGSFBGPVAAEmBGRbAABuAAAQAAACAAAIAABQBGXBAAAGAAEYBGeXBGdTBGcFAAAWAAACAAAIBGmdBGlnBGifAAEUBGkBAAAGAAEYAAFYAAEeBHLXBHKnBG9dBGsfAAEUBG2lBGvVAABMBG1BBG0FBGzTAABEAAAIAAACAAEYBG8BBG7TBG6FAABEAAACAAAIAAEYBHJlBHIFBHBfAAEUBHHTBHGZBHFBAABEAAEYAABIAAAIAAACAAEcAAHUAAAaAAB0BQtjBMkTBJlFBIcHBHhDBHUhAAB4BHWRAAAgBHYXAAAWBHclBHbnAAD-AADABHgdBHfnAAD-AADAAACCBHjXAAAWBH7lBHmdAACaBHoVAACEBHwRBHrhAAA0BHvBBHufAABcAAAqAAAABH6ZBH5BBH0nAAD-BH4hBH3bAABuAAAQAADAAAAAAABQBIDRBH-hAAA0BICfBIBBAABcAAAAAAAqBIRdBIGnAAD-BIQhBIPVBIOBBILZAAD8BINbAABoAABkAAAAAABqAADABIbfBIUnAAD-BIaVBIZZBIYBAABcAAAAAABQAABMAAEoBJGDBIfhAAB4BIhRAAAgBI7XBIylBIlVAACEBInnAADuBIxBBIsZBIrfAABcAAAqBIwbBIvdAACWAAIAAAAoAAGSBI6fBI1BAABcBI5VBI4nAADuAAGSAADCAAAqBJFBBJAlBI_fAABcAAAqBJEVBJDfAABcAAAqAADCAAAYBJkBBJJfAABcBJZlBJYhBJNRAAA0BJXXBJQdAACWBJSVAACEBJWZBJVbAABuAAAOAABIAAAaAAAqBJjdBJinBJhhBJeRAAA0BJgXAADuAAAaAAAqAAISAACcAAAABLFHBLEDBKHhBJqRAAA0BJsXAAC6BJ4dBJvZAABIBJxlAACOBJznAADyBJ3VBJ2bAAE0AABkAABqBKGZBJ_lBJ8bAABuBJ-VAACEAAAQBKFVBKEBBKDfAABCAAEoAAAuAABMAABQBKNRBKMfBKLBAAA-AAAuAAAqBKlXBKgVBKRlAACEBKbbBKUnAADuBKWdAAAQBKaBBKZZAAICAAIAAAAuBKffBKeBAAC-AAAuAAAqBKkfBKjBAAC-AAAuAAAqBK3dBKoZAABIBKwVBKvfBKuBBKtnAABwAADAAAAuAAAqBK2lBK1BBK0fAAByAAAqAAAuAADCBLDlBLCZBLBnBLABBK9bAAC0BK_VAACEAAAQAAAuAADAAABQAACCAAACBLvdBLkXBLJnAADuBLThBLMlAACWBLSDBLRfBLQBAABCAAAuAAD6AAACBLjfBLiDBLhBBLYlAACWBLaRAAA-BLgVBLdZAAGIBLfbAAAQAABuAADCAAAuAAACAAAqBLuRBLnhAAA0BLtfBLsDBLrBAAA-AAAuAAACAAAqAAF2BMjZBMKlBL7RBL0hAAA0BL6BBL5DBL4fAAA-AAAqAAACAAAuBMJXBL-nAADuBMIBBMHDBMGfBMDbAAF0BMFVAACEAAGEAAD6AAACAAAuAAF2BMifBMPRBMOhAAA0AAGABMZVBMYXBMXDBMWBBMVhAABCAAGAAAAuAAACAAF2BMhXBMgDBMfBBMehAABCAADCAAAuAAACAABMAAD4AAF4BOsFBNnhBMoDAAB4BNEHBNDRBMsXAAGsBM2dBMvnAAD-BMxlAACaBM1fBM0BAABcAAAAAACyBM-lBM9BBM6nAAD-BM8fAABcAACyAAAABNCfBNBBAABcAAAAAADaAAAIBNmRBNlXBNSdBNJlAACCBNLnAADABNRfBNOZAABQBNQBAABcAAAAAAISBNkZBNbVBNWlAADCBNafBNZBAABcAAAAAACcBNjBBNefAABcBNilBNhbAABuAAHAAACcAAAAAABIAAG8AAAIBOjXBOiRBOLDBN2lBNtdAAEQBNvnAAHsBNxHAAAaBN1BBN0fAABcAAAqAAGSBOAZBN5HAAAaBN_fBN8nAAHwBN-BAABcAAGSAAAqBOKfBODHAAAaBOFBAABcBOJdBOInAAHwAAGSAAGYAAAqBORHBOQfBOPBAABcAAAAAAAqBOZdBOYBBOVZAABQBOXfAABcAAAqAAAABOhBBOglBOfZBOefAABcAAAqAABIAACOAAAAAAAIBOrfBOoHBOnnAAD-AAC2BOqBAABcAAD0AAAqBPgHBPfDBPeRBOxXAAAaBPNhBO8dBO1lAACOBO3nAADyBO7fBO6BAABCAAAuAACyBPEVBO_nAADyBPDfBPCBAABCAAAuAACyBPMlBPHnAADyBPLBBPKfAABCAACyAAAuAABMBPdfBPWdBPVBBPSlAAByBPUnAABwAAC2AAAuBPcnBPblBPaBAABwAAAuAADIAAC2AAAqAAAIAAACBQsXBQrRBQAdBPxhBPmnAADABPolAACCBPwfBPvDBPsZAABQBPuBAABCAAAuAAACAAD6BP_fBP-DBP1ZAABQBP5lBP4BAAEOAAAuBP9VBP8bAAAQAABuAADGAAACAAAqBQYhBQXZBQMVBQFnAADABQLfBQKBBQJDAABCAAACAAAuAAD6BQQlBQPbAABuAABoBQWfBQVDBQUBAABCAAAuAAACAADgAAF4BQqfBQpDBQoZBQhVBQgBBQflAAGOAAGAAAAuBQnlBQmBBQlbAAF0AABoAAAuAADGAAF4AAACAAAqAAAIAAAWBV3hBTIRBSJDBRYHBQzXAAAaBRDdBQ2lAACOBQ4ZAABIBRCfBQ7nAADyBRBTBQ-FAAAgBRABAABCAAAuAADuAABGBRFnAADyBRXTBROVBRJFAAAgBRNfBRMBAABCAAAuAABGBRWlBRVfBRSBAABCBRUFAAAgAAAuAABGAABMAADuBR0nBRbXAADABRllBRgBBRffAABCAABGBRkTBRjFAAAgAAAuAAD0BRvdBRufBRpBAABCBRtTBRsFAAAgAAAuAAD0AABGBRzTBRyFAAAgAACaAACWBSIFBR3TAAAgBSHXBSCdBR7lAACCBSBVBR-ZAABQBSAbAAAQAAB8AACEBSGBBSFfAABCAABGAAHWAADuAAD-BSpHBSofBSnBBSOXAAFWBSadBSRZAAAyBSTlAAByBSVnAABwBSZTBSYFAACeAAACAADuBSiTBSfVBSeFAACeAAACBShFAACeAAACBSmlBSlnAABwAADuAACWAAAAAABGBTHnBS2dBStXAADABS1fBS0TBSzBBSyFAACeAAACAAAAAAG8AABGBTGlBTFZBS6XAADABTETBTDBBS-VAADCBTCFBTBbAABuAAAQAAACAAAAAAG8AABIAAEcAAHUBUiHBT_DBTelBTNdAACOBTPnAADyBTdTBTcZBTZVBTUFAADeBTYBBTXfAABCAABGAAAuBTbbAABuAAHaAAHcAAAIBT-TBT5XBTuZBTjdAABIBTtfBTmnAADyBTsVBTpBAABCBTrFAAAWAAAuAACKAABGBT4fBTxnAADyBT3VBT0FAAAWBT2BAABCAAAuAACKAABGBT9dBT8nAADyAAFYAAEeAAAIBUhTBUgFBURlBUQBBUPfBUGdAAByBUIXAAAWBUOZBULVAAEkBUNbAABuAAAQAABQAABGAAAABUTXAAAWBUfdBUeVBUdBBUcfBUZZAAAyBUbbAABoAAB8AABGAAAAAACKAAEeAAACAAAIBV2TBVTDBVOFBU_XBUwlBUpdAACIBUrnAADSBUvBBUufAABCAABGAAHWBU-fBUzBAABCBU3dBU2nAADSAAHWBU9VBU8ZBU7nAADSAAHWAAGYAAA4AABGBVFlBVEBBVDfAABCAABGAAAYBVNdBVMfBVLnBVKBAABCAAAYAAFYAABGAAEeBVSfBVRBAABCAAAuAABGBV1FBVqlBVpBBVeZBVdnBVcXBVbfAACwAABGAAAaAAHUBVodBVnXBViVAABMBVmnBVlfAACwAABGAAHUAAAaAABIAAAABV0dBVznBVyBBVxfBVwXAACwAAAaAABGAAAAAAHUAAEcAAACAAAIAAB0CNYLB1FNBkmJBbHjBV-hAAB0BYuRBXVHBWCTAAAIBWmDBWFFAAACBWRlBWIdAAEcBWKnAAHUBWMBAAAABWOfAABGBWQXAAAaAACwBWTBAAAABWfZBWWdAABIBWYXAAAaBWeVBWbnAAHUBWdfAABGAACwAABMBWhnAAHUBWjXAAAaBWlfAABGAACwBWsFBWpfAABGBWrBAAAuAABCBW8XBW3lBWwdAAEeBWyfAABGBW0nAAFYBW2BAAAYAABCBW5BAAAYBW7fAABGAABCBXMlBW_fAABGBXLBBXIdBXDVAAA4BXFZAAGYBXHnAAHWAADSBXKnAAHWAADSAABCBXUdBXTnBXQBAAHWBXSfAABGAABCAADSAACIBX5DBXYTAAAIBXaFAAACBXqlBXpXBXedAAEeBXgVAACKBXiBAAAABXkfAABGBXoZBXnbAAB8AABoAAAyAAAWBXsBAAAABXufAABGBX4dBX3XBXyZAABQBX2VBX1bAAAQAABuAAEkAAAWAAByBYblBX8TAAAIBYCXBX_dAAEeBYBnAAFYAADyBYOZBYFfAABGBYNnBYIVAACKBYMFBYLBAAAuAABCAAAWAADyBYadBYRfAABGBYZnBYUVAACKBYYBBYXFAAAuAAAWAABCAADyAABIBYtdBYsnBYfTAAAIBYhZAAHcBYlVBYkbAAHaAABuBYrFBYoBAAAuBYqfAABGAABCAADeAADyAACOBZuDBZPHBYynAAHUBZEdBY1lAAEcBY3ZAABIBZDXBY6TAAG8BY8BAAAABZCVBY_FAAACBZBbAAAQAABuAADCAADABZOXBZHfAABGBZJTAAG8BZLBAAAABZNFAAACAACeAADABZRfAABGBZTBAAAABZtXBZidBZbTBZYlAACWBZanAADuAABwBZfVBZeFAAACAACeBZhFAAACAACeBZsZBZrlBZqnBZnTAADuBZpFAAACAACeAABwAAByAAAyAAFWBagHBaFnBZyFAAD-BaETBZ1XAADuBZ7dBZ4BAAHWBZ6fAABGAABCBaDlBZ-VAACEBaCZBaBbAAB8AAAQAABQAACCAAAgBafXBaWlBaNdBaKTAACWBaMFAACaAAAgBaPfAABGBaVBBaSTAAD0BaUFAAAuAAAgAABCBacBBaZTAAD0BabFAAAuAAAgBaefAABGAABCAADABbGXBa3dBa2nBalTAADuBavVBaolAABMBaqfAABGBauBBatFAAAuAAAgAABCBa1FBayfAABGBa0BAAAuAABCAAAgAADyBbFlBbEZBa7fAABGBbDnBa-TAADuBbCFBbBBAAAuAABCAAAgAADyAABIAACOAAAaBfRTBdKFBcXHBbMXAAAWBbORAAAIBb6dBbjhBbSfAAAqBbUDAAACBbWZAAF4BbeVBbZlAADGBbbBAAAuBbdbAABoAAF0BbgBAAAuBbilAAGAAAGOBblZAAF4BbxVBbulBbpfAADgBbrDAAACBbtBAAAuAABCBbwbAABoAABuBb5nBb0fAAD6Bb2BAAAuBb4DAAACAABCAADABcKhBb9fAAAqBb_DAAACBcJZBcGlBcDVAADGBcFbAABuAAAQBcIBAAAuAAEOAABQBcWnBcVlBcOfAAD6BcQDAAACBcUZBcTBAAAuAABCAABQAACCAADABcZDAAACBcbRAAAIBdJXBcuhBcffAAAqBcndBcinAAC2BcklAADIBcmBAAAuAABwBcpBAAAuBctlBcsnAAC2AABwAAByBdAdBc5VBcylAABMBc4nBc1BAAAuBc3fAACyAABCAADyBc_nBc8fAACyBc-BAAAuAABCAADyBdIlBdHnBdEfAACyBdGBAAAuAABCAADyAACOAAAaBeQhBdVXBdOfAAAqBdSHBdRBAAD0AABcBdUnAAC2AAD-BdXRAAAIBdvDBdqHBdjdBdcBAAAABdelAACOBdgZAABIBdifAAAqAABcBdlBAAAABdpZBdofAAAqAABcAABQBdsfAAAqBduBAAAAAABcBeFlBd8ZBdzfAAAqBd7HBd6BBd3dAAGYBd5nAAGSAAHwAABcAAAaBeEHBd_fAAAqBeDnBeCBAAGSAABcAAHwAAAaBePdBeOnBeNHBeKBAAGSBeMfAAAqAABcAAAaAAHsAAEQBfQDBe1HBeURAAAIBeWXAAG8BeqdBeZZAABIBejVBecBAAAABeifBeflAACcBehbAAHAAABuAABcBeplBemfAACcBeoBAAAAAABcAADCBe0lBeznBeufAAISBeyZBexBAAAAAABcAABQAADAAACCBe3RAAAIBfPXBfGdBe_lBe8fAADaBe-BAAAAAABcBfBBAAAABfFnBfEfAACyAABcAAD-BfOnBfNlBfKfAACyBfMBAAAAAABcAACaAAD-AAGsAAB4BiRFBgyHBgJdBfWZAAF4BfwlBfZfAAD4BftRBfkVBfdXAABMBffDAAACBfhBAAAuBfjhAADCAABCBfmXAAF2BfoDAAACBfqBAAAuBfshAAGAAABCBfvhAAGAAAA0BgARBfzXAAF2Bf_nBf2BAAAuBf4DAAACBf6fAAD6Bf-bBf9VAAGEAACEAAF0AADuBgIhBgDBAAAuBgFDAAACBgHfAAAqAAA-AAA0BgVXBgMRAAF2BgUhBgPfAAAqBgRDAAACBgTBAAAuAAA-AAA0BgxnBgohBgZfAAAqBgbDAAACBgdBAAAuBgnlBgmRBghVAADCBglZBgkbAABuAAAQAAGIAAA-AACWBgwlBgrDAAACBgtfAAD6BgvBAAAuAABCAACWAADuBg0DAAACBhyhBhtRBhWXBhFdBg6lAACCBg8ZAABQBg-nAADABhABAAAuBhEbBhDVAAAQAACEAAC0BhVZBhOVBhJlAADCBhLBAAAuBhNfAAAqAAByBhQfAAAqBhSBAAAuBhUnAADAAABwAABIBhcVBhZfAAAqBhbBAAAuAAC-BhslBhjbBhgfAAAqBhiBAAAuAAC-BhrnBhqdBhnBAAAuBhpZAAIAAAICAAAQAADuAACEBhvfAAAqBhxBAAAuAAA-BiQRBiPXBiEdBh3ZAABQBh_lBh6VAABMBh8BAAAuBh-fAAEoAABCBiDbBiCVAAAQAACEAABuBiOZBiNlBiMnBiJVAABqBiLbAABkAAE0AADyAACOAABIAAC6AAA0BjbHBiyDBiVBAAAABixfBiilBiZdAACcBibnAAISBidhAAAqBihRBigXAAAaAADuAAA0BikhAAAqBiwRBinXAAAaBivdBiuVBirZAABIBitbAAAOAABuAACEAACWAAA0AABcBjahBjZRBjAXBi3BAAAYBi9lBi6VAADCBi8fAAAqAABcBi_fAAAqAABcBjKlBjDfAAAqBjJBBjGVAADCBjInAAGSAADuAABcBjYVBjXnBjOBAAGSBjUZBjRbAAAoBjTdAAIAAACWBjWfAAAqAABcAADuAACEAAAgAAB4BkXDBkWXBj_lBj4RBjrdBjifAAEoBjqnBjlVAABMBjnZAABQBjpBAAAAAABcAAD-Bj3nBjuhAADABjwVAABqBjyBAAAABj2ZBj1bAABkAABoAAD8AAD-Bj-hBj7fAAAqBj9BAAAAAABcAAA0BkVdBkUVBkNRBkEZAABQBkGBAAAABkMnBkJhAADABkLbAAAQAABuAAD-BkThBkQBAAAABkSfAAAqAABcAAA0AACEAACaAAAWBklhBkkRBkjXBkglBkddAACCBkfnAADAAAD-BkinAADAAAD-AAAWAAAgAAB4Bq4jBkphAAB0Bm7DBl-RBlRHBkuXAAAaBkwnAAHUBk-dBkzlAAEcBk1FAAACBk9fBk4TAAAIBk6ZAABIBk8BAAEYAABEAAEUBlQfBlHlBlCBAAEYBlETAAAIBlGFAAACAABEBlPVBlKBAAEYBlMFAAACBlOTAAAIAABEAABMAAEUBlhlBlcXBlVdAAEeBlXnAAFYBlbfBlaBAAEYAAAGAAEUBleTAAAIBlgFAAACAAAWBllfBlkBAAEYAAAGBl9dBl0XBlpZAABQBlznBlsTAAAIBluFAAACBlyVBlxbAAAQAABuAAEmAAEUBl8VBl7nBl4TAAAIBl6FAAACAAAWAAEUAAGMAACoBmyXBmbHBmCnAAHUBmSdBmFlAAEcBmHZAABIBmRVBmKTAAG8BmMFAAACBmQBBmPbAAAQAABuAAIQAADCBmafBmVBAAEYBmXTAAG8BmZFAAACAAIQAAEUBmffBmeBAAEYAAAGBmndBmmnBmjTAADuBmlFAAACAAEiAAEUBmxlBmwZBmvnBmsTAADuBmuFAAACAAEiAAEUAAESAACoBm6fBm5nBm2HAAHUBm4BAAEYAAAGAADAAACiBpPHBoiRBn5nBnkXBnBlAAFYBnNZBnEdAABQBnGFAAD-BnITAAAIBnMBBnLfAABwAACoAAFuBnPTAAAIBnbBBnSfAABwBnUFAAD-BnadBnZVBnYbAAAQAABuAADeAACoBnjdBneFAAD-BniVBnhbAAAQAABuAADeAAFcBnmFAAD-BnoTAAAIBnudBntfBnsBAABwAABEAAHeBn4lBn3ZBnyVAACKBn2BBn1bAAB8AAAQAABEAACMAACIBoPdBoEXBn9lAAEeBn_ZAABQBoDBBoCfAAFeAAEUAAGQBoGTAAAIBoOFBoJlAACaBoNfBoMBAABcAAGQAAEUAADSBohBBogfBoTXAAFeBoZlBoWTAAAIBoYFAABcAADSBofVBocFAABcBoeTAAAIAACIAABMAAEUAAGQBo6XBopnBomTAADuBooFAAD-AAAgBo5BBo4fBozlBoudAAByBowTAAC-BoyFAABcAAAgBo1TAAC-Bo3FAABcAAAgAAEUAAGQBpOnBpDdBo-FAAD-BpCfBpBBAABwAAFOAACiBpNlBpMZBpHFAAD-BpLBBpKfAABwAACiAAFOAABQAACCAADABqXdBp8XBp7nBpilBpVRAAEeBpXTAACWBpZVAABMBphfBpcZAAHcBpgBBpfFAABcAAAgAAAGAACuBpkTAADuBpyRBpnZAABQBpxfBpwbBprVAAAQBpvBBpuFAABcAADeAAAGAABuAACuBp6fBp5VBp4BBp3FAABcAAAgAAAGAADCAACuAADyBqWRBqVnBqKVBqBTAAAIBqJBBqIFBqFZAAHcBqHfAABcAACuAAAWAAAGBqUfBqNZAAHcBqTBBqQFAABcBqSTAAAIAAAWAAAGAACuAADyAAAaBq3lBq2ZBqpRBqonBqdVAACKBqfXAAFYBqhTAAAIBqnFBqmBBqlbAAB8AAAQAAAGAAAWAADyBq1XBq0nBqtTAADuBqzfBqwVAABqBqybAAB8AAAOAACuAADyAAAaAABIAACOBvETBspFBr2HBq9XAAAWBq_RAAAIBrZdBrQhBrDDAAACBrFZAAF4BrHlAAGABrPBBrKfAACqBrOVBrNbAABoAAGKAAGMAAFOBrYnBrTDAAACBrXfBrWBAABwAAFOAACiAADABrphBrcDAAACBroZBrjlBrgVAADGBribAABuAAAQBrnfBrmBAACqAAFOAACoAABQBr1lBr0nBrzZBruDAAACBryBBrxfAABwAACiAAFOAABQAADAAACCBr4DAAACBsQhBr7RAAAIBsPXBsGdBr_nAAC2BsBlAADIBsFBBsEfAACqAAEUAAAGBsOBBsJfAACqBsNlBsMnAAC2AAEUAACoAAAGAAAaBsoBBsTRAAAIBsnXBsgdBsfnBscVBsZlAABMBsbfAACwAACuBsefAACwAACuAADyBsmlBslnBskfAACwAACuAADyAACOAAAaAAAGBuLHBtmDBstXAAG8BtFdBs6nBsxhAADyBszRAAAIBs1ZAABIBs5fBs4BAABwAAHSAACiBs8RAAAIBtEhBs_lAACOBtDBBtCfAABCAAEUAAGuAADABtblBtIRAAAIBtShBtLnAADyBtRZBtQBBtPfAABCAAEUAAGwAABQBtanBtZZBtYBBtXfAABwAACiAAHSAABQAADABtdRAAAIBtlhBtgnAADyBtkBBtjfAABCAACoAAEIAACCBuCBBuBhBtuXBtrfAAFiBttnAAC2AAEUBtwRAAAIBt6lBt5fBt0dAAByBt4ZBt3nAABwAAHwAABQAAHyBuAnBt_dBt-fAABwAAHyAAEQAAHsAAB4BuKhBuJnBuGXAAC2BuIRAAAIAAFOAAGwAAB4BvDnBukhBuPXAAC2BuRRAAAIBuZdBuYfBuXDBuWBAABCAAAGAAAaAAB2BujlBuiDBuhZBugBBuffAABCAAB2AAAGAABQAAAaAACaBvCfBunRAAAIBvBXBu6dBuxVBuslAABMBuuZAACsBuwbAAAQAABuBuzZAACsBu5lBu4BBu3DAAG6AAB4AAAGAADCBvAlBu_DBu-BAAG6AAAGAAB4AACaAAGsAAB2AAD-ByqFBxpXBwKRBvJHAAF2BvxdBvinBvNhAADABvPZAABQBvZlBvSVAABMBvYBBvVDAAACBvXfAAEyAACuAAAGBvbDAAACBvhBBvgVBvfbAAAQAABuAACEAAAGBvwBBvvfBvmlAAEyBvoDAAACBvqZAABQBvubBvtVAAAQAACEAAC0AAEUAAAGBvzDAAACBv9hBv8ZBv3nAADABv7fBv6BAACqAAAGAAEUAABIBwJZBwIfBwHnBwGlBwDVAABqBwFbAABkAAE0AACOAADyAACuAABIBwMDAAACBxIHBwtBBwSfBwRhAACqAAA0BwidBwbVBwWlAABMBwYZAAF4BwabAAAQAAFwBwhhBweZAAF4BwglAAGAAACEAAA0BwsZBwrlBwqnBwnbAAHCBwpVAABqAADEAAEUAACoAAF8Bw7dBw6nBwzlBwyhAAGAAAA0Bw1ZAAF4Bw5VBw4bAAAQAAFwAACEAAF-BxHfBxGlBxFnBxEZBxBbAAHCBxDVAABqAAFgAAFcAAF-AAGCAAA-BxcdBxbnBxahBxTVBxOlAABMBxSBBxRfAACqAAC4AAAGBxZBBxWZAAIABxYfAACqAAC4AAAGAAA0AAF6BxofBxnlBxmnBxlZBxkhBxjBAACqAAAGAAA0AABIAAF6AACUAAC4BypfBxsDAAACByWHBx3BBx0dBxxhAACqBxznAABwAADuBx2nAABwAADuByVRByKdByJnBx8ZAAF4ByEVByDhByAlAADCByCbAAGEAAGGAAHKByIlByHhAAGAAAHKAACEAADuByUlByThByOVAADCBySbByRZAABuAAFcAAAQAAHKAACWAAFOByohBynRBycVBybBAACqAAAGBymlByhZBygBAACqAAAGBylbBykBAACqAAAGAAICAACEAAAaAAC6AAC8B0gXBzTHBzCDByvRAAAaBzBhBy6lByzdAACOBy1nAADyBy5fBy4BAABCAAGwAAEUBy8nAADyBzABBy_fAABCAAEUAAGuAAA0BzMBBzLRBzKhBzHfAAFWBzJnAADAAAEUAAB4AAAgBzSRBzRnBzQhAADAAAB4AAGwAAAgBz_dBz-nBzrRBzYhAADABzgVBzbZAABQBzdlAABMBzfbAAAQAABuBzqfBzjZAABQBzplBzoBBznDAAEOAAB4AAAGAACEAAB2Bz9fBz8hBz1VBzwlAABMBz0DBzzBAABCAAAGAAAgBz3ZAAIABz7DBz6BAABCAAAGAAAgAAA0AAB2AAD-B0ffB0WDB0VlB0UnB0NRB0GVAABqB0MbB0JZAABkB0LhAADAAAD8AABoB0TZB0SBB0RhAABCAAA0AAAGAAG0AAD-AACaB0elB0dnB0cRB0bhAADAAAB4AAAgAAD-AACaAAB2B1EfB0vDB0uHB0tnB0qdB0nhAADyB0pBAABwAABEB0sBAABwAABEAADuAAAWB1DRB1ChB1BnB04dB03BB02HAABwAAAWAABEB1AlB0_ZB08VAADCB0-bAABuAAAQAACMAACWAADuAAB4AAAgAAC8CFPJCAiHB7DdB3UDB1zRB1MXAAAaB1YlB1XTB1QjAACUB1SBAAAAB1UFAAAgB1WfAACcAABcAAA2B1yTB1jjB1cBAAAAB1eFAAAgB1gnAAF6B1ifAADMAAIIB1lZAABIB1nBAAAAB1xVB1qFAAAgB1wnB1thAADyB1vbAAAOAABuAACAAACQAAA2B2NhB12ZAABIB14nAADyB2MjB17lAACOB2FTB1-XAAC6B2AfAAAqB2CFAAB4B2EBAAAAAAIIB2HBAAAAB2JFAAB4B2LfAAAqAAIIAACAB2PZAABIB3HnB2slB2TfAACcB2lXB2WVAABMB2ejB2ZFAACaB2bTAACWB2dBAAAAAACeB2gBAAAAB2kFB2jTAAAWAAA0AABcB2rjB2oFAACaB2qBAAAAAACgAACkB2-jB2vFAAD-B2xBAAAAB23TB22VB21bAAGmAABuAADCB29VB28XB27bAAAQAABuAAA2AADCB3GTB3FVB3EXB3DbAAAQAABuAACkAADCAAA0B3TXB3STB3NlB3MjAACWAACAB3RVB3QbAAAQAABuAADCAAIKAADAB5YRB4LXB3YBAAAYB3ohB3blAACCB3dZAABQB3ljB3gFAAGsB3inAADAB3kfAAAqAAIIB3nnAADAAACAB36FB3rTAAAWB3vlB3ufAAEoAABCB3xZAABQB35bB30VAAAQB34jB33fAAIMAABCAACEAABuB3-lB39fAAEoAABCB4AZAABQB4KjB4JnB4ETAADuB4IVB4HbAAAQAABuAADeAAIGAAB4B5XTB4wBB4djB4QFAAAUB4SfAADMB4UlAAGaB4WnAAGcB4YZAAGYB4cbB4bVAAGWAABqAAFKB4fFAAAUB4hZAAGYB4rlB4kVAAA4B4qnB4nfAABwB4phAAGSAAB4AACAB4vnB4uhAAGSAAB4AACAB5MFB47jB40lAACaB42hAAA0B44ZAAG0B46fAADMAABCB5BlB4-hAAHgB5AfAAG2AABCB5DZAAG0B5LVB5GbAABoB5KfB5JhAAAqAABuAAF0AACQB5SjB5PfAADMB5RhAAA0AABCB5WfB5VhAAAqAAB4AABcAAA2B6WhB5rBB5cZAAGYB5enAAGSB5mXB5ljB5iTAAFGB5kFAADoAAAgAACAB5qFB5pjAADoAACAAAFMB6LFB6CjB57TB5wlAACaB5yXAAAWB50nAAD-B56VB53ZAAD8B55bAABoAABkAABqB59nAAD-B5_lAACaB6BfAAAqAAHIB6ITB6FXAAAWB6HfAAAqAAHkB6KfAAAqAAA-B6VXB6OfAAAqB6UnB6TTB6SjAADuAABcAAAgAAIIAAFMB68XB6nTB6glB6bjAACWB6dVAABMB6fFAAAWAAB4B6iFAAAWB6mnB6ljAADuAAB4AAIGB67nB62lB6xBB6sVAABMB6wFB6vjAACaAAA0AAAgB61FB60jAACaAAA0AAAgB66jB65FAAD-AAAgAAA0AAIKB7CnB7BjB7AFAAD-AAFMAACkAADAB93XB8cnB7hDB7IhAADyB7KRAAAaB7WTB7NjAADuB7VlB7QfAAISB7SFAAAWB7UBAAAAAABcAAB-B7glB7fZB7afAAISB7cbAAC0B7eVAABqAACGAAHOAAIOB79FB7kjAAD-B7mTAAAWB70RB7phAADAB7zlB7sBAAAYB7yZB7vVAABqB7xbAABkAACGAAEWAAB-B78hB77lB74fAAAqB76BAAGSAAA-AAB-AAA0B8NhB8ARAADAB8MTB8DjAADuB8LlB8KZB8HfAAAqB8JBAAGSAABcAAFAAAB-AAAgB8blB8ajB8RTAADuB8ZRB8YZB8VVAABqB8XbAABkAACGAAFAAAAgAAB4AAFsB92jB9BRB8qFB8hTAAAWB8jhAAGsB8lfAAIMB8nDAAAaB8pBAAAYAABCB8sDAAAaB8yhB8vfAAAqB8xBAAAYAAIIB9AZB8_lB88fB83TAADMB85VAAFqB87bAAFoAACGB8-BAAAYAABCAAFsAAFAB9lTB9EFAAAWB9MDB9HhAAC6B9JBAAAAB9LfAAIEAAIIB9clB9bZB9UBB9RbAAFmB9TVAACEAAFEB9afB9XbAAFoB9ZVAACEAAFEAAIIAAFAB9khB9jVB9gBAAFGB9ifAAAqAAFCAAE8AAFsB91hB9uDB9pfAAAqB9rFAAB4B9tBAAAAAAIIB90FB9xfAAAqB9zBAADoAAHIAAAgAAIKAACAB_dRB_cTB-tjB-KFB99BAAAUB9_DAAAgB-FVB-ChAAA0B-EfAADMAABCB-HhAAA0B-JfAADMAABCB-YnB-NDAAF6B-PhAAA0B-XlB-SVAACEB-WZB-VbAAFwAAAQAAFAAAFsB-klB-bfAADMB-hZB-eVAACEB-gbAAFwAAAQB-jhAAA0AAIAB-mhAAA0B-sDB-pBAAAAB-rfAADMAAFCAAFsB_blB_AhB-xVAADCB-1DB-0nAADyAACAB-_bB-4fAAAqB-8BB-7nAAGSAACAB--ZAABuAAHiAAAQB_MDB_LnB_EVAACSB_GBAAAAB_KZB_JbAAC0AAAQAAEWAACAB_aFB_PBAAAUB_ZZB_UVB_TfAAFqAABCB_YbB_XfAAFoAABCAAAQAAEWAAB4AAB-AAA2CANhB_sDB_hnAADyB_rjB_qZB_lFAAB4B_nfAAAqB_pBAAAAAAIIAABQAACACAMFB__jB_-ZB_xBAADoB_5lB_4TB_1VAACEB_3bAABuAAAQAAA2B_9VB_8fAAAqAAEOAABMAABQCALlCAKZCADfAAAqCAJTCAInCAHBAAGSAAHkAACAAAA2AABQAAB-AAFMCAhlCAgZCAfnCAaDCATfAAISCAZjCAWFAAD-CAYBAAAAAACgAACkCAeFCAdjAAD-AACkAAFMAADAAABQAACCCCyDCCxFCBejCBLTCAoRAAAgCAqhAAB4CA-XCA1lCAufAACYCAwVAACECAynAADuCA0BAAAAAABwCA3BAAAACA5fAACYCA9dCA8nAADuAABwAAByCBElCBBfAACYCBDBAAAAAAFWCBKVCBHBAAAACBJfAACYAAFWAADCCBNfAACYCBPBAAAACBRhAAB4CBdRCBcXCBZdCBWlAAEQCBYnAAHwAABwCBbnAAHwAABwAAA2AAEgCB2TCBhBAAAACB1fCBkhAAAqCBmRAAAgCB0XCBrlCBqnAAG4AACACBzdCByVCBvZAACMCBxbAAAQAABuAADCAAB-AACkAAB6CCwXCCZlCCSRCCFdCB8fAAEoCCEnCB_VAABMCCBZAABQCCDBAAAAAAB6AACACCRnCCIhAADACCKVAABqCCMBAAAACCQZCCPbAABkAACGAAEWAACACCYhCCVfAAAqCCXBAAAAAAB6AAA0CCvdCCunCCjhCCeRAADACCgBAAAACCifAAAqAAB6CCtRCCmZAABQCCoBAAAACCsVCCrbAAAQAABuAACEAAA0AACAAAB-AAA2AAAECFOFCENhCDiRCC3fAAAqCDJjCC6TAAA0CDIXCDDdCC-lAACCCDAnAADACDCBAADoAABwCDFnAADACDHBAADoAABwAAA2CDhnCDMXAADACDSVCDRBCDQTAAAUAAA2AAB6CDglCDZZCDYTCDXBAAAUAAB6AAA2CDfdCDeBCDdTAAAUAAA2AAB6AABIAACQAACACEMTCELXCD-jCDvdCDonAADuCDqlAACWCDsBAADoCDufAAAqAABwCDxBAADoCD3VCD0nAADuCD2fAAAqAABwCD9lCD8ZCD7bAABuAAAOAABIAAA8CEKnCEFdCECfAAAqCEEBAADmAAB6CEHfAAAqCEJBAADmAAB6AACAAAAaAADkCFFRCFEjCEtlCEWTCETfAADMCEVBAAAUAABCCEsXCEddCEafAAEoCEcBAAEuAABCCErZCEkfCEhVAAFqCEjbAAFoAACGCEqnCEnVAABqCEpbAABkAACGAADyAABIAAA2CFDdCE6XCExZAABQCE5nCE0TAADuCE4VCE3bAAAQAABuAAEsAADyCFCVCFBTCE-BAAAUCFAfAADMAABCAAA2AADwAACOAAEwCFNTCFMXCFLnCFKjAADuAAEwAADyAAAaAADkAAAECLPfCIuBCHdHCGedCGDXCFWlAAByCFmhCFZZAAAyCFbnAABwCFljCFeTAAC-CFgRAAFWCFiDAABCCFkFAABcAAAgAACACF2TCFpjAAC-CFrFAAAWCF1DCFuZAABICFwRAAAaCF0VCFzbAAAQAABuAADCAAB4CGARCF5ZAABQCF7nAABwCF_VCF-bAAAQAABuAAGqCGCnAABwAAIKCGFnAABwCGdjCGcTCGVRCGKlAAByCGMZAAGgCGODAAA-CGQFAABcCGUbCGTVAAGeAABqAAFKCGbhCGYDAABCCGaFAABcAAFMAADAAAA2AACACG8XCGhnAABwCG7jCGkTAAC-CG0RCGnhAAFWCGpDAAAaCGrFAABcCGzlCGyZCGvVAAECCGxbAAFkAACGAAFAAAFsCG6hCG3DAABCCG5FAABcAAAgAAIKAACACG-nAABwCHcjCHTRCHSTCHDDAAA-CHFFAABcCHRZCHMlCHJVAACECHLbAAFwAAAQCHQVCHPhAAA0AAFsAABMAAFAAAA2CHbhCHaZCHXDAABCCHZFAABcAAFMAABQAADAAACACILDCIKFCHhjAABcCHrTCHkhAABCCHmRAAAgCHqXCHpnAACwAACAAACkCIJXCH8lCH5RCHwVAAGOCHydAAEOCH4bCH1ZAAF0CH3hAABCAAEWAACGCH7hAABCAAA0CH-hAABCCIIRCIHdCIGVCIDZAABQCIFbAAAQAABuAACEAAB-AAA0AAA2AAAECItFCIOjAABcCIeTCIdhCISRAACeCIcXCIXdCIWnAACwAACACIblCIanAACwAACAAAB-AAAaAAEwCIsRCIrXCImdCIlnCIkhAADAAAEwAACACIqhCIpnAADAAACAAAEwAAA2AADkAAAECJ2DCJ1HCJ0FCJXTCJCjCI1XAAAWCI3RAAAgCI9dCI6hAAB4CI8nAAD-AADACI_nAAD-CJBhAAB4AADACJMdCJFXAAAWCJHRAAAgCJLhCJKnAADyAACAAACkCJOXAAAWCJWlCJRRAAAgCJVhCJUnAADyAACAAACkAAB-CJrjCJidCJhXCJcRAAAaCJehAAB4CJgnAAD-AAIKAAA2CJqXCJlRAAAaCJnhAAB4CJpnAAD-AAIKAAA2CJzXCJuRAAAaCJyhCJxnAADyAACAAAA0AAA2AAAuAAAGCLOFCLNHCK2TCKXjCJ8XAAAWCKKdCKJRCKAZAAG0CKClAACaCKEnAAD-CKIbCKHVAABoAABqAAFyAAFOCKWRCKRVCKOnAAD-CKQhAAA0AAGQCKTnAAD-CKVhAAA0AAGQAAFOCKndCKaXAAAWCKmRCKdZAAG0CKlhCKglAAHgCKkVCKjbAABoAAHoAACQAABeAAFOCKpXAAAWCK1lCK0hCKzZCKyRCKvVAADCCKxbAABuAAAQAAFOAAFcAABeAAB-CLEjCLDRCLCXCK7hAAGsCK_dCK-nAAD-AAGQCLBnAAD-AAGQAAA2AABYCLMXCLLRCLKhCLJnAADAAACAAABeAABYAAA2AAAGAAAuCNXjCMeTCMDFCLqHCLVXAAAWCLldCLeRCLZDAAAgCLblAACaCLdnAAD-AAEUCLkhCLhDAAB4CLjnAAD-AAEUAACiCLplCLonAAD-AAEUAACoCL0DCLthAAB4CLxXCLwnAADuAAEUCLzRAAAgAACiCMChCL3RAAA0CMBXCL8dCL7nAADuAAEUCMAlCL_nAADuAAEUAACoAAAaAACuCMdHCMODCMNnCMIXAADuCMKRAAF6CMMhAADyAACiAAEUCMchCMRRAAA0CMbXCMWdCMVnAADuAAEUCMalCMZnAADuAAEUAACoAAFMAABOAAAECM4FCM3XCMuRCMtnCMkDAAHwCMmhAADACMqdCMpHAAD-AACuCMsHAAD-AACuAAEUCM2hCMxDAAB4CM1HCM0nAAD-AAEUAADkAABUAAA2CNWXCNVHCNKDCNDdCM-RAAAaCNChCNBnAADyAAEUAABUCNJnCNGRAAAaCNIhAADyAABUAAEUCNUhCNTRCNQdCNPnAADAAAEUCNSnAADAAAEUAAAgAABOAAAEAAA2AABGCgYhCWbDCR4RCPlHCNeXAAAaCOUdCNhlAACOCNjnAADyCN7TCNmZAABICNojAAA0CN6NCNzJCNsBAABYCNuFAAAgCNyVCNxbAAAOAADKAABqCN5fCN2FAAAgCN4BAABCAAGuAAEUAACACOTjCN-ZAABICOSVCOJfCOCBAABCCOEFAAB4COIJCOHNAABGAAA2AABECORJCOMFAAB4COQBCOPNAABeAAA2AACwAAEUAABqAADuCOWnAADyCPGTCOZjAAA0COxlCOwZCOdVAADCCOnfCOgBAABCCOiFAAAgCOmJCOlNAABUAACAAAGwCOpFAAAgCOvBCOuJCOtNAABYAACAAAEUAABcAAAwCPFNCO-JCO9VCO2BAABYCO8ZCO5FAAAgCO7fAABUAABcAAAwAABMCPEfCPBBAABCCPDFAAAgAAEIAACoAAB-CPkjCPjZCPOlCPLbAABuCPNVAADCAAAQCPiVCPZfCPSBAABCCPUFAAB4CPYJCPXNAABGAAA2AABECPhJCPcFAAB4CPgBCPfNAABeAAA2AACwAACoAABMAAAwAADuCQ1FCPoTAAAgCQUXCPrnAADACQDdCPulAACCCPwjAAB4CQCNCPzZAABQCP7JCP2BAAAuCP6VCP5bAAAQAADKAACECQBbCQABCP_VAAAQAACEAAAGAADKAACACQFjAAB4CQTNCQSZCQNfCQKBAABCCQMJAABOAAAGCQRBCQQJAAAuAAEUAABwAAAwAACACQWjAAB4CQ0NCQvfCQeVCQbBAABCCQdJAABOAAAGCQulCQlbCQiBAABCCQkJAABOAAAGCQtZCQsnCQpBAABCCQrJAABOAAAGAADuAABKAACECQzJCQyBAAAuAAC-AAC8AAA2CR3NCRYBCQ_TCQ6jAAA0CQ8JAABYCQ-fAABCAAB2CRXXCRMdCRDlAACCCRFnAADACRLVCRIZAABQCRKbAAAQAADKAADqCROnAADACRWjCRVZCRSfAABCCRUJAABeAAEUAAAwAAD-AAAWCR2JCRfTCRcjAAA0CRefAABUAABcCR1XCRinAADACRudCRrVCRmlAABMCRoZAABQCRqbAAAQAADKCRtlAACCAADqCR0jCRzZCRyfAABGAABwAAAwAAD-AAAWAAAGAAAECTydCSbHCR8ZAABICSaXCR_lAACOCSBnAADyCSVjCSETAAC6CSUNCSNJCSIBAABeCSMVCSLbAAAQAADKAADQCSTfCSQBAABCCSSFAAB4AAAUAAEUAAAICSZVCSYbAAAQAADKAADQAAASCTxXCTaTCS1FCSglAACICSinAADSCSkjAAB4CS0NCSvJCSoZAACMCSqBAAAuCSuVCStbAAAQAADKAADQCSzfCSyBAABCAAAGAAEUAACACTFnCS4jAADuCTENCS_JCS8BAADYCS-fAACyAABcCTDfCTCBAABCAAAGAAB2AAAECTZjCTIlAACWCTYNCTTJCTMZAADsCTOBAABeCTSVCTRbAAAQAADKAADQCTXfCTWBAABCAAAGAAEUAAAEAAD-CTwFCTdjAAB4CTvNCTqfCTlVCTiBAABCCTkJAABOAAAGCTnBAABCCTpJAABOAAAGCTuJCTtBAAAuAADOAADMAAAIAAAKAAASCWaZCVDlCT-HCT9XCT4nAADyCT6VAADwCT8bAABuAAAMAAASCUeFCUBjAAB4CUPBCUEfAABCCUKTCUHVAADeCUJbAABuAAAMCUONCUNJAAAuAADMAAAICUXTCUWJCUTVAADeCUVbAABuAAAMAAAGCUdfCUcNCUbJAABOAAAGAAAIAADOCVCTCVBNCUyBCUpJCUkjAABeCUmVAADiCUobAABuAAAMCUrfAABCCUxjCUuVAACECUwbAABuAAAMAAB2CVAJCU5jCU2VAACECU4bAABuAAAMCU_fCU8VAADgCU-bAABuAAAMAABcAAAGAAAEAAAKCVzjCVyXCVfHCVInAADyCVKTAAC6CVeVCVVfCVOBAABCCVQFAAB4CVUJCVTNAABGAAAIAAAUCVdJCVYFAAB4CVcBCVbNAABeAAAIAAGyAACoAADQCVhFAAB4CVxTCVqfCVpNCVmJAABGCVoBAABCAAAGAAAECVwJCVvBCVuNAABeAAAEAAByAACoAAAKAAASCWZNCWYTCWXXCWKHCV5nAADyCWDJCV8BAAD0CV-FAAAWCWCVCWBfAAEKAABcAADQCWJfCWGBAABCCWIFAAAWAAEIAACoCWWFCWRJCWOBAAAuCWQfAABOAAByCWVfCWUBAABCAAAGAACoAACaAAASAAEAAAB-AAAwCcfRCZ6ZCXpXCWgdAABQCWinAADACXoHCW5jCWufCWnBAAFWCWpFAAGsCWtNCWsJAABGAAAAAAACCW4BCWxTAAA0CW3JCW0NAAFSCW2FAAGsAAACAAEUAAGkCXVlCXIfCW9BAAFWCXHNCXGJCXBVAADCCXDTAABUCXFbAABuAAGmAAAAAACACXUBCXTJCXSNCXNTAAD0CXPVAADCCXRbAABuAAGmAACAAAEUAAGkCXnFCXgfCXfNCXaTAAAWCXcBAAFWCXeJAAGoAAAAAAB-CXmNCXlJCXkBAAAuAAEMAACoAAB-AAEGAACmCY7TCYclCYbHCX8FCXvdAAG0CXxVAADCCXzjAAA0CX5fCX2BAACeCX4bAABuAAAQCX7bAABuAAAQCX-jAAA0CYOfCYJBCYCdAAAyCYEVAADCCYINCYHbAABuAAAQAAACCYNJCYMNAABUAAACAAAACYaBCYZJCYYNCYTdAAH0CYVVAADCCYXbAABuAAAQAAACAACYAABcAACmCYejAAA0CY0FCYjdCYiHAAG0AACmCYtfCYsNCYrVCYoBAACeCYqJAABUAAAAAABMAAB-CYzBCYyJCYxNAAAuAAB-AACoAAEMCY6NCY5dCY4nAAIAAAHqAAEGAAACCZ5HCZalCZZFCZGjCZBdAACaCZDVAADCCZFbAABuAAAQCZYnCZPfCZKdAAIACZMVAADCCZObAABuAAAQCZRVAADCCZXJCZWNCZVBAAAuAAHuAAA2AAC8AADuAAFQCZyjCZxFCZenAAD-CZofCZnVCZiBAABcCZmJCZlNAABGAAA2AAAAAABqCZwVCZvJCZuBCZtNAAAuAAA2AAGkAAEUAABqAAFQCZ4VCZ3nCZ2dAAIAAACWAADuAACEAACmCcedCapXCZ-nAADACaoHCaBlAACCCaVjCaMfCaFBAAFWCaHFAAGsCaLNCaKJAABGAAAAAAACCaUBCaTJCaQNAAFSCaSFAAGsAAACAAEUAAGkCanFCambCaZTAAAWCalNCagBCadJAAAuCafVAAAQAACECakJCajVAAAQAACEAAAAAACAAADKAAHqAACmCcdHCb-FCbBlCauTAAHgCawjAACaCbAnCa5fCa0BAABwCa4JCa3NAAD4AAA2AAAACa_BCa-JCa9NAAAuAAA2AAC8AAHuAADuCbhnCbEjAAD-CbQfCbHBAABwCbPJCbKNAAD6CbOVCbNbAAH-AAB8AACQAAAACbaVCbTbAAH-CbZBCbYJCbXNAAAuAAB8AAFoAAF0CbgJCbfBCbeNAAAuAACQAAHmAAGMCbzfCbsjCblTAAA0CbrNCboBAABcCbqJAABGAAAAAAA2CbyTCbxbCbwVAABoAABqAADKAADuCb9JCb8BCb3NAAAuCb7jCb6TAAA0AAA2AACAAAGkAAEUCccTCcBjAAA0CcbNCcOlCcJBCcGfAAByCcIJAAH0AACYCcNJCcMfAABUAABcAAAACcanCcVfCcUVCcTbAAH-AAH6AAH8CcZVCcYbAAH-AAH6AAH8AAHqAAACAAFQAACmAAAwCgXHCgWXCefdCdkTCc7jCcmnAADuCcolAACWCcwfCcrZAADsCcvbCcuVAAAQAADQAADKCc6VCczFAAAWCc5BCc2bAAAQCc4ZAADsAADKAAGkAADQCdTfCdEBCc_lAAByCdBnAABwCdDFAAAWAAHqCdGFAAAWCdMnCdLNCdKJAACyAAAAAAACCdSNCdRJCdQlAADaAAHqAAAAAAACCdVFAAAWCddnCdcBCdbJCdaNAAD0AAACAACYAABcCdjBCdiNCdhJAAD0AACYAAACAABcCeCnCeBFCdojAAD-CdwfCdrBAABwCdvNCduJAAD6AAAAAAAICd6lCdzVAABMCd5BCd4JCd3NAAAuAAAIAADMAAA-CeAJCd_BCd-NAAAuAAAIAAA-AADMAAAgCeeNCeXfCeWFCeLlCeIBAAByCeKJAAD4AAAACeRZCeOBAAAyCeQJAAD2AAAACeVbCeUVAAAQAADQAADKAAAgCedBCecJCebFAAAuAAAgAAEUAAGkAAAICgRNCfcJCfDTCeynCelfAACyCenBAAD0CexlCeqVAABqCewZCetFAAAWCevbAABuAAAMAAAwAAEMCe0BAAD0CfCfCfBZCe8lCe5VAADgCe7bAABuAAAMCe-FAAAWCfAjAABGAAEGAAAwAAGkCfbFCfGBAAAuCfSfCfJjAABGCfRlCfMVAAEECfQbCfPZAABuAAAwAAAMAAEACfalCfZZCfYnCfXjAAD-AAA-AAGkAAAwAAEMAAAgCgQBCf7fCfuTCfhnAABwCftZCfolCflVAAECCfnbAABuAAAMCfqFAAAWCfsjAAC-AAEGAAAwCf2lCfxVAAECCf1bCf0ZAABuAAAwAAAMCf6jCf5FAABcAAAgAAEACgPlCgOZCgHTCgGnCgBVAABqCgDFAAAWCgFbAABuAAAMAAEUCgJbAABuCgNVCgMnAABqAAEUAAAMAAAwAACoAAAACgVFCgUTAAAWAAAIAAACAAASAACmCqwNCnPJCkGHCkFnCiUXChFTCggfAACyCg4dCgzDCgkRAAAaCgmZAABICgsVCgplAABMCgrbAAAQAABuCgujAADuCgwBAAD0CgyFAAAWAABcCg1jAADuCg3FAAAWAAB4Cg6jAADuCg8FAAAWChEDChDZChARAAAaChCBAAD0AABcAAAwAAB4Ch3dCheRChJDAAAaChPFChMfAAD6ChOBAAAuAABCChXVChSZAABQChUlAABMChWbAAAQAABuChdjChaBAAHWChcfAABGAABCAAB4Ch2jChhFAAD-ChtVChkBAAHWChsDChnZAABIChplAABMChrbAAAQAABuAAAgChvBAAHWCh1DChyZAABICh0fAABGAACeAAAgAAA0CiTlCiKjCh7FAAD-Ch9BAAHWCiHDCiARAAAaCiGZCiDVAABqCiFbAAC0AAAMAAAwCiJfAABGAABCCiSRCiNVAABqCiRbCiQZAABkAAAwAAE4AAA0AABsCjMdCivjCiYFAAD-CiqDCipRCicTAAF6CieZAABICigBAAHWCimVCijlAAA8CilbAAAOAABuCiofAABGAAHYAAASCisBAAHWCiufAABGAABCCjLTCi6FCi5RCi0DAAAgCi2BAAAuCi4fAAD6AABCAAASCjKDCjJRCi-ZAABICjABAABYCjGVCjDlAAA8CjFbAAAOAABuCjIfAAHQAABcAAASAAB4AAE6CkElCjpjCjQFAAD-CjoZCjdTCjcRCjVDAAF6CjXVAACECjZBAAHWCjbbAAFwAAAQAAASCjnDCjgBAAHWCjmRCjjVAACSCjlbAAC0AAAQAAASAAFQAAAwCkDTCkCRCj3DCjuVAACSCj2ZCjxBAABYCjzFAAAgCj1bAAC0AAAQAAAwCkBFCj6VAADqCj8BAAAuCkAZCj_fAAD6AABCAAAwAAB4AAASAAE6AABsAABmCnODCmBRClOdCk7XCkilCkbjCkOTAACWCkQBAABgCkanCkTFAAEQCkVVAABMCkXZAABQCkZfAABGAABaAABmCkhFCkefAAE2CkgBAAAuAABaAABWCkkZAABQCk6nCkrTCkojAADuCkqFAAAgAABWCk1FCkujAAHwCkwBAAAuCk0VCkzbAAAQAABuAACECk5VCk4bAAAQAABuAABiAABmClFTCk-BAABYClEfClBjAABGClDFAAAgAABWAABaClNjClMFClJBAAAuClLfAABGAABaAAAWAAE6CmAZClvjClulCldTClUBAABYClcnClXXAADuClZVAACEClbbAAFwAAAQAABmClrBClgFAAAuClibAAHoClqVCllfAABGClpXClonAABqAABmAAAWAABoCltfAABGAABaAABsCl_FClyTAAAgCl-XCl1BAAAuCl9nCl8lCl5VAABqCl7bAABkAAE4AABsAABmAAE6AABWAAAwCnNXCmydCmdTCmcnCmRlCmIfAACyCmKjAACWCmMVAABMCmQBCmPFAAAuAABWAABaCmTfAACyCmbBCmWZAADWCmaVCmZbAAAQAABuAADCAABaAABmCmnVCmmjCmhfAABGCmlBCmkFAAAuAAAKAABaAAA0CmxFCmwjCmvnCmsBAAAuCmufAABGAABaAABmAAA0AAAKCnMZCnLlCnAjCm3fAABGCm_nCm6TAADuCm-FCm9BAAAuAABaAAAKAABmCnKFCnDBAAAuCnJfCnITCnHnAACyAABmAAA0AABaAABWAABsAAAwAAASAACmCqvfCpUBCnVHCnUnAABwAABmCpTDCocRCn3FCnoZCnbTAAAgCndjAABcCnnXCngdAABQCnmlCnjVAAGOCnlbAAF0AAE4AABsAAE6Cn2dCnrjAABcCntTAAAgCn1XCnwlAAEOCn0bCnzVAAAQAACEAABuAAE6AAAwCobjCn6TAAA-CoMZCoFlCoEXCn_dAABQCoBVAAGOCoDbAAF0AABoAAAWCoLVCoKXCoJdAABQAABsAAAWAABiCoadCoVVCoUXCoRlAABMCoTbAAAQAABuAAAWCoZlCoYXAAEOAAAWAABiAAAwAABWCpSXCo_dCoyVCopjComTCojlAABMColnAADuAABmCooFAABcAAAKCoxFCowTCotlAABMCovnAACwAABmAAA0AABWCo-nCo5TCo2jAADuCo4FAACwAABWCo9FCo8jAABcAAA0AAAKAABmCpRZCpQlCpJjCpEFAABcCpITCpHnAADuAABmAAAKCpPFCpOTCpNnAACwAABmAAA0AABWAABsAAAwAAASAACmCquDCqtHCp8RCppdCpaXAAAaCponCpdZAABICpjTCpgjAAF6CpiFAAAgAADoCpnjCpmFAAD-AABEAAE6AABmCp7nCpsXAAAaCp0jCpzZCpwTAAF6CpyFAAD-AABEAAAwCp6TCp5lCp4FAAAgAADoAABsAAE6AABmCqsXCqXdCqWnCqBZAABICqLVCqElAABMCqITCqHbAAAQAABuCqKbAAAQAABuCqRjCqOFAAD-CqQTAADuAAAUCqVTCqUFAAAWAADoAAA0AABmCqrnCqqlCqjTCqcVAABqCqiZCqfFAAAWCqhbAAC0AAAMAAAwCqpZCqmbAAC0CqoVAABqAAAMAAAwAABsAABmAAASAAAGAAAAAAAqCrujCrJTCq-HCq9nCq2FAAD-Cq8DCq5RAAF6Cq7XAADuAAASAAACAABmCrIDCrHFCrCRAAAgCrGXCrFnAADuAABmAAASAAAEAACmCrtRCrsXCrddCrWDCrPHAAAaCrVFCrSlAAEQCrUnAAHwAABmAAAECrcnCrbHCraFAAD-AAACAACmAABmCrlDCrgHAAAaCrkFCrjnAAHwAABmAAAECrrHCrqFCrpnAAD-AABmAAACAACmAAA2AAAIAAB0"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1244
