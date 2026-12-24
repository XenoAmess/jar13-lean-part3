module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1920, 1984, 1888, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 528, 544, 1040, 1056], [130], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [132], [257], [513], [514], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15366, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052768, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1575989, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3157, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1576096, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1706144, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20533, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540725, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621493, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20486, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2621600, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨811, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨532995, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨2723, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24661, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20997, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25093, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055904, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1185952, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3464, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2440, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98328, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨12616, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨565320, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12880, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102024, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101000, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2101408, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4773, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨540678, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532563, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3589, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2565, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨8520, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨598528, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨133205, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨532776, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557096, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327824, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275973, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275462, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24861, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532763, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨275741, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594200, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨828445, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606213, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨557083, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨589827, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨861189, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145920, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100613, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561688, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨100771, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98445, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨98347, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295048, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨533040, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨786438, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4379, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨790813, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294941, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4611, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨803936, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨836864, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨786485, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨327685, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨804136, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨15507, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591456, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1639936, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨869888, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨102659, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨113803, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574448, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨804400, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1574184, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1606912, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨558432, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨791045, ⟨[(1,7), (4,7), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787245, ⟨[(1,7), (4,7), (0,8), (2,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557827, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨295685, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24968, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790920, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25232, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101254, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3174, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133222, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6150, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065062, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145830, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100910, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1316496, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791184, ⟨[(1,8), (4,8), (1,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3374, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2350, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24678, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100662, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1085696, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨20872, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21136, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835200, ⟨[(2,6), (3,6), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795141, ⟨[(2,6), (3,6), (1,7), (4,7), (1,9), (3,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨909, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨24878, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105646, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197912, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨16686, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162742, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16669, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162693, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2333, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨123190, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨114998, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨114949, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2106000, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198144, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨706632, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17040, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162832, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨576584, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1706499, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨541187, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨297515, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨165934, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294958, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153696, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨673888, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16776, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327734, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601093, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595973, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25142, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14528, ⟨[(2,6), (3,6), (3,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105910, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165400, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨163912, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081416, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16950, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129966, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16901, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129949, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621446, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118211, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130056, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393318, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295734, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨568456, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨110667, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085480, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨573576, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557198, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4494, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨153928, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130832, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540968, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2130742, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130693, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052870, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4758, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨275616, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295824, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297496, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨589989, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1053264, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115533, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196805, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114309, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115435, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨196707, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162851, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114211, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1082624, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨106949, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99781, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨106851, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115107, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99683, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327843, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535558, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535699, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795795, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨601232, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589974, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨123528, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163592, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197448, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114952, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328584, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107080, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115336, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99912, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573062, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨533142, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨532878, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨1573707, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2622347, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656203, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655558, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨787339, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572947, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330027, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨558534, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨559366, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558667, ⟨[(1,7), (2,7), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨559755, ⟨[(1,7), (2,7), (0,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1733, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565901, ⟨[(2,6), (3,6), (1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1606597, ⟨[(2,6), (3,6), (1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨164805, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨573696, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨133712, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1115416, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330008, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨12371, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085467, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨328784, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153683, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨23635, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1635, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17059, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8901, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8803, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨568349, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1608733, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082211, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295843, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164707, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130851, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨165419, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1082309, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165517, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨275603, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12486, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085582, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨263270, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163502, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328494, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115246, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105446, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263685, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105861, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065552, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "B1UPA2pNAfETAI7JAC8hAAznAAILAACkAAUHAALfAAA-AANRAAAqAAPbAABSAARpAAEgAATVAABQAAGwAAiFAAXBAABsAAZbAABSAAbpAAEgAAdZAABGAAhRAAgfAABiAAF-AAC2AAkbAABSAAmpAAEgAAwRAApfAABiAArlAAB2AAvDAAuZAABGAAF-AAFOAAyZAABGAAC2ABxRAA2HAAAqAA4fAABiABUFAA7BAABsAA_ZAA-LAADGAABwABTLABCDAAAiABEVAABQABGdAAFAABIXAAAsABKrAAFCABMjAAEcABObAABSABQlAAB2ABSpAAEgAAEiAABwABYZABXLAADGAABwABuDABtLABcBAAACABeVAABQABgdAAFAABiXAAAsABkrAAFCABmjAAEcABobAABSABqlAAB2ABspAAEgAAEiAABwABwdAAFAAAAeACHZAB0LAADGACAFAB3BAABsAB5pAAEGAB7bAABKAB_fAB-HAAA-AABuAABmACCdAAEMACGHACFfAAA-AAH-AAGOAC7fACKHAAA-ACiFACNBAABsAChLACQDAAAiACSVAABQACUdAAFAACWXAAAsACYrAAFCACajAAEcACcbAABSACelAAB2ACgpAAEgAAEiAAC2AC4DAC3LACmBAAACACoVAABQACqdAAFAACsXAAAsACurAAFCACwjAAEcACybAABSAC0lAAB2AC2pAAEgAAEiAAC2AC6dAAFAAAAeAABAAFaFAC_BAABsAERDADCLAAAiADEZAAGWADmnADdfADaRADJHAAAqADLdAABYADNVAABQADPXAAAsADRbAABSADTlAACmADVpAAGMADXjAAGIADZrAAFwAAEiADcHAAGCAAC2ADfbAABSADhpAAHaADlRADkHAAAqAAF-AAEIAD8RADpHAAAqAD7fADsVAABQADudAAFAADwXAAAsADyrAAGKAD0jAAGIAD2bAABSAD4lAAGaAD6pAAGMAAEiAABwAEQfAEPHAEAXAAAsAECdAAFAAEEVAABQAEGrAAF0AEIjAAFkAEKbAABSAEMlAACgAEOpAAFmAAEiAAC2AABAAE3ZAEULAADGAEqHAEXRAAAqAEffAEadAAEMAEcXAAAsAEenAACYAACOAEhdAAEMAEjVAABQAEpnAEmXAAAsAEolAAD8AACKAACOAEsdAAEMAE2nAE1fAEwRAABAAEyXAAAsAE0lAAD8AAHsAACeAACOAFJRAE6HAAAqAFAfAE_nAE-pAAGMAAFyAACOAFIpAFDdAAB0AFHnAFGLAAAMAACeAACOAAFyAFZfAFSHAFRnAFOdAAFAAFQpAAFmAAFyAACOAFYLAFXnAFWpAAAMAAFyAACOAAC2AADEAGcZAFdLAADGAF5HAFgRAAAqAFsfAFjnAACYAFldAAEMAFnlAACgAFrBAFqDAACuAABYAACIAFudAAEMAF4nAF3BAFybAABKAF0pAAGgAF2VAABQAAGwAAE4AAH-AF7dAAEMAGPnAF-bAABKAGIRAGBfAABAAGDlAAD8AGHDAGGBAACuAAC4AAFOAGODAGLlAAD8AGNBAACuAAC4AAEUAGbRAGafAGTpAAEIAGVXAAAsAGZBAGYDAACuAABYAACIAABwAAGOAH-nAHLRAGsfAGhHAAAqAGjLAADWAGldAAFAAGrDAGoBAADcAGqlAAGaAAC4AAAeAGudAAFAAHKDAG5BAGybAAAmAG0HAAAqAG2LAAACAG4pAAHqAAF-AG7XAAAsAG9bAABSAHJlAHAVAABQAHCpAAEOAHEHAAAqAHILAHHrAAAgAAEmAAF-AAC4AAAeAHjLAHOdAAAaAHiDAHRBAAACAHhfAHUbAAAGAHWpAAAMAHYHAABwAHaXAAAsAHglAHdVAABQAHfrAAAgAAEmAAC4AAE4AAAeAH1DAHufAHtHAHoBAACMAHqdAAFAAHslAACgAAC4AAC2AH0pAHxdAAB0AHzBAAHqAAE4AAEIAH9HAH6fAH5dAAFAAAAeAH8XAAAsAADwAAC2AIeRAIbDAICHAAAqAIYBAIFLAAACAIXfAIIVAABQAIKdAAFAAIMXAAAsAIOrAAGKAIQjAAGIAISbAABSAIUlAAGaAIWpAAGMAAEiAABwAIaXAAAsAAFaAIddAAFAAAAeAI6fAI3DAIidAAFAAI2BAIzHAImXAAAsAIoVAABQAIqbAABSAIsjAAFkAIupAAFmAIwlAACgAIyrAAF0AAEiAI1LAAACAAC2AACIAI5dAAFAAAAeAABAAUNLAOKHAK_RAJWfAJBnAABwAJJFAJEBAAESAJGDAAAiAJIhAABiAACOAJLhAABiAJNZAAC2AJTDAJQBAAAkAJSXAAA8AAFaAJVXAAA8AADwAJYZAAC2AKODAJbFAAAiAJ3nAJeBAAAkAJgdAAAaAJwhAJjVAAC-AJlbAAAGAJnpAAAMAJpXAAA8AJrrAAAgAJtjAAHOAJvlAAHSAAEiAJyVAADQAJ0bAAAGAJ2rAAAgAAEmAJ5BAAAkAKLhAJ8VAADQAJ-dAAFUAKAXAAA8AKCjAAHOAKEpAAHQAKGbAABkAKIlAAHSAKKrAAHMAAEiAKNXAAA8AAFaAKmnAKRdAAAaAKTVAADQAKlFAKWBAAESAKYbAAAGAKapAAAMAKkhAKdXAAA8AKfrAAAgAKhjAAHOAKjlAAHSAAEiAAFyAAAeAK8FAKpBAAESAK7hAKsVAADQAKudAAFUAKwXAAA8AKyjAAHOAK0pAAHQAK2bAABkAK4lAAHSAK6rAAHMAAEiAACOAK-dAAFUAAAeANXfALCnAABwAMCFALFDAAAiALbBALIhAACcALKZAABWALMVAAH2ALObAAIUALQjAAFkALSpAAFmALUXAABgALWdAAFsALYlAACgALarAAF0AAEiALvZALepAAAIALuhALhXAABOALjVAAEsALlbAAAEALndAAA4ALprAABUALrjAAFkALtlAACgAAEiAACOAMBhALyVAAHYAL0dAAHWAL2XAABOAL4jAAFkAL6pAAFmAL8bAAHUAL-lAACgAMArAAF0AAEiAACOAMmZAMbhAMGpAAAIAMIXAABOAMYDAMLBAACeAMNVAAEsAMPbAAAEAMRdAAA4AMTrAABUAMVjAAFkAMXlAACgAAEiAMadAAA4AABYAMdpAAAIAMjBAMgDAACuAMilAACgAACmAMllAACgAAC4ANQDAM7hAMqBAACeAMsVAAHYAMudAAHWAMwXAABOAMyjAAFkAM0pAAFmAM2bAAHUAM4lAACgAM6rAAF0AAEiANNBAM-VAAIQANAXAAAoANCdAAISANEjAAFkANGpAAFmANIbAAIWANKlAACgANMrAAF0AAEiANPlAACgAAC4ANUhANTXAABOAADwANWrAAF0AADoAN1nANsFANbDAAAiANjBANeZAABWANgVAAH2ANipAAAMAAEIANpZANmpAAAIANoVAAEsAAGwANrpAAAMAAEIANyZANvpAAAIANxVAAEsAAGwAN0pAAAMAAEIAOJZAOAFAN5DAAAiAN7BAABWAN9VAAEsAN_pAAAIAADSAOCXAACSAOIDAOFBAACuAOHdAAA4AAH-AAHwAABAARqBAPlFAOODAAAiAOQZAABWAO6hAOTnAAGeAOnRAOWfAABiAOYVAAH2AOabAAIUAOcXAABgAOepAAGmAOgjAAGkAOidAAFsAOklAAC4AOmrAAEmAAEiAOpVAAH2AO5fAOsbAAIUAOuXAABgAOwpAAGmAOyjAAGkAO0dAAFsAO2lAAC4AO4rAAEmAAEiAABAAPQnAO9VAAH2AO_bAAAGAPBpAAAMAPPRAPOfAPFdAAAaAPHXAABgAPJrAAAgAPLjAAH8APNlAADeAAEiAAA-AAICAPkRAPjfAPUVAAH2APWbAAIUAPYXAABgAPapAAImAPcjAAH8APedAAFsAPglAADeAPirAAGSAAEiAAA-AACEAQ1DAQShAPpnAACOAPrZAACuAP_RAPufAABiAPwVAAIQAPyXAAAoAP0dAAISAP2jAAGqAP4pAAGuAP6bAAIWAP8lAAG8AP-rAAGsAAEiAQRfAQCVAAIQAQEXAAAoAQGdAAISAQIjAAGqAQKpAAGuAQMbAAIWAQOlAAG8AQQrAAGsAAEiAABAAQUZAACuAQgnAQXdAAAaAQZpAAAMAQdRAQcfAADcAAA-AQfVAAIQAAICAQ0RAQzfAQkVAAIQAQmXAAAoAQodAAISAQqjAAIgAQspAAIcAQubAAIWAQwlAAIeAQyrAAIiAAEiAAA-AACEARLZARGnAQ5pAAAIAQ7VAAEsAQ9bAAAEAQ_hAABGARFRARCdAAAaAREfAABAAAA-AAICARIXAACSARKdAAA4AABYARVnARSVARPpAAAMARRdAAAaAAAeARUdAAAaAAAeARpdARoXARnlARaVAAAQARiRARhrARefAACKARghAACAAAA-AADoARmfARlhAACAAACEAABAAACmAADwAAAeAS2nASHZARupAAAIAR-FARxDAAAiARzVAAEsAR1bAAAEAR3hAABGAR9RAR6dAAAaAR8fAABAAAA-AAICASAhAABGASCdAAAaASGRASFfAABAAAA-AAEkASVFASKDAAAiASMpAAAMASUhASPVAAC-ASTRASSfAABiAAIIAACoAAFyASphASYVAAC-ASmRASbbAAAGASdpAAAMASffAABiASlDASklASjrAAAgAAFuAACsAAIIASodAAAaAAEkASzRASyfAStVAADUASvdAAAaASxrAAAgAAEmAAA-AS1dAAAaAAEkATcZATJFAS6DAAAiAS8XAACSATIfAS_pAAAIATBVAAEsATHhATEbAAAEATGRAABiAAB-AACOAACMATLXAACSATTfATQhATPRAABiAAEqATSdAAA4AACIATbRATahATXVAAEsATZpAAAIAAIaAAA-AAEqATmFATfDAAAiATlRATkfATjhAABiAACOAACMAACoAUCRAT9DAT2hATrfAABiAT1lATuVAADmATwXAACAAT0pATzrAACUAAFuAAIaAACsAT8lAT7XAT6fAACKAAA-AAFaAAC4AUBhAUAfAABiAACMAACOAUMfAULDAUKhAUJlAUIXAACAAAEqAACqAACEAACoAABAAaxHAWeRAUlfAUShAABiAUknAUZFAUWBAAESAUYDAAGCAAACAUbdAAFUAUhDAUeBAADcAUglAACgAAC4AUjZAABAAAAeAACkAVRFAUoBAAESAVQDAUrZAAGEAU9nAUubAABkAUwlAACmAUypAAHaAU0XAAA8AU2dAABYAU4jAAHmAU6rAAFwAU8VAADQAAEiAVPhAVAVAADQAVCdAAFUAVEXAAA8AVGjAAHOAVIpAAHQAVKbAABkAVMlAAHSAVOrAAHMAAEiAACkAAACAV5hAVknAVVZAABGAVdDAVYBAACOAVaVAADQAVcdAAFUAAAWAVfVAADQAVhbAABkAVjXAAA8AAAAAVmdAAFUAV4DAVpXAAA8AV3BAVspAAHQAVuVAADQAVwbAABkAVyjAAHOAV0lAAHSAV2rAAHMAAEiAAAYAABYAWdnAWWDAWNBAV-dAAFIAWAXAAA8AWClAAHoAWEbAAAmAWGpAAHgAWIVAADQAWKjAAHkAWMrAAHiAAEiAWPdAAFUAWVlAWSVAADQAWUZAADiAAAWAAC4AWaZAWZlAADiAAFWAWcdAAFUAAAeAACkAYgfAXphAXEBAWjFAACcAWvnAWmbAABIAWoVAAHYAWqDAACOAWsZAABGAWuXAABOAAAAAWxXAABOAXBDAW0pAAFmAW2bAAHUAW4VAAHYAW6jAAFkAW8dAAHWAW-lAACgAXArAAF0AAEiAXDdAAHWAABYAXUnAXHdAAGAAXJVAAHYAXLbAABIAXTDAXOFAAGCAXQlAACgAXSZAABGAAAWAAACAXWdAAHWAXoFAXZXAABOAXbpAAFmAXdVAAHYAXfjAAFkAXnDAXibAAHUAXkrAAF0AXmlAACgAAEiAAACAAAYAYFFAYABAX_nAXuDAAGCAXwbAABIAXyVAAH2AX0dAAFsAX2lAACgAX4XAABgAX6pAAFmAX8jAAFkAX-rAAF0AAEiAACkAYEDAYDnAAGCAACkAAACAYfnAYcDAYZBAYKdAAFIAYMXAAH0AYOlAACgAYQbAAAmAYSpAAFmAYUVAAHyAYWjAAFkAYYrAAF0AAEiAYblAACgAAC4AYelAACgAAFWAACkAZcFAZDBAY-nAYrDAYmZAACuAYoVAAH2AYqpAAHaAAEIAYxhAYuVAAH2AYwpAAGmAAGwAYzVAAH2AY1bAAIUAY9pAY4dAAB0AY6lAAEOAY8XAABgAACKAAGwAZAVAAH2AZCdAAFsAAH-AZPnAZODAZHpAAHaAZNZAZKXAADwAZMlAACmAACKAAEIAAACAZbZAZaDAZXVAZUXAAAQAZWbAAIsAABmAZZpAAGUAADSAAACAABAAaWnAZvhAZgZAABGAZupAZjVAADAAZpDAZmBAACOAZodAAB0AAAWAZtXAZsdAAB0AAAeAADwAAEIAaLDAaEBAZ9pAZ0dAAB0AZ2lAAEOAZ8XAZ5jAAByAZ7VAAAQAAEwAACKAaDVAaAXAAAQAaClAADmAACKAAGwAaKlAaHpAAEOAaJVAADmAAGwAAC4AaVBAaUXAaTdAaQpAAB0AaSVAAAQAAGwAAE2AAEEAAACAamDAabBAaaZAACuAABAAaldAakhAafpAAB0AajVAailAADmAAC0AADSAACkAAAYAawhAavdAauXAarVAAAQAatpAAB0AADSAAHwAABYAACkAcxFAb0BAbpnAbEhAa3DAACOAa5VAAH2Aa7bAABoAa9pAAGmAa_ZAABGAbDRAbCfAABiAAF-AAC2AbMDAbHZAACuAbLRAbKfAADcAAA-AAC2AbOVAAH2AbgRAbffAbSbAABmAbUpAAH6AbWdAAFsAbYlAADeAbaXAABgAbcjAAH8AberAAGSAAEiAAA-AbopAbjdAAB0AbllAAEOAbnXAABgAAIEAAICAbzhAbuRAbtfAABiAABwAbyZAbxdAAAwAAGOAAC2AACkAcwDAcZnAcEZAb5pAAGUAb7XAADwAb9hAABGAcBRAcAfAABAAAA-AcDlAACmAAIEAcGpAAHaAcYRAcXfAcKVAAHuAcMdAABYAcOXAAHwAcQbAABmAcSjAAHmAcUlAACmAcWrAAFwAAEiAAF-AAC2AcpZAccpAAGUAckRAcfXAADwAcjfAcihAABiAACkAABwAcoVAcnbAAIsAABuAADOAcvRAcufActhAABiAACkAABwAAC2AAACAeRnAduDAdJBAc2hAACOAc6RAc5fAADcAAA-AdEpAc9lAAEOAdDXAdAjAAByAdCVAAAQAAEYAAIEAdIVAdHZAACuAAC2AAICAdXhAdURAdNfAABiAdTlAdQpAAEOAdSZAABGAAF-AACsAdWZAABGAAC2AdjRAdifAdhlAdcVAADmAdedAAH-AdgZAABAAAAWAAC4AAA-AdtfAdslAdrdAdopAAB0AdqVAADmAAICAAEkAAC4AAA-AeCRAd5fAdyhAABiAd0ZAABAAd4lAd3dAAH-AAAeAAFWAeBhAd8ZAABGAeAlAd_pAAEOAAF-AAFOAAA-AeGhAeFZAABGAAC2AeQBAePXAeOdAeLpAAB0AeNVAAAQAAICAAEaAAEAAAACAevDAeeBAeZRAeYfAeXhAABiAACkAABwAedfAecZAACuAAC2AABwAekRAejhAeifAABiAABwAACkAeudAetfAeshAerlAeqXAACAAAEqAAC0AACkAABwAAAYAe3RAe2BAe1fAe0hAABiAACkAABwAAACAfDBAfCfAfBdAfAXAe_hAe-bAADsAABuAACkAAEAAABYAABwAAACAmgLAhtnAgQFAfJDAAAiAgJZAfYHAfNRAAC2AfPfAABwAfRpAAAIAfXhAfUBAAGeAfWVAAEsAAGwAABiAfyhAfbJAACkAfdpAAAIAffBAAGeAfhdAAAaAfjVAAEsAflbAAAEAfxRAfoXAACSAfqrAAAgAfsfAABAAfwjAfvlAAEoAAGcAAFiAAAqAf0XAACSAf2dAAAaAgIlAf5pAAAIAf7VAADmAgDJAf-BAABsAgAbAAAEAgCjAAEoAAE8AgHRAgGfAABAAAA-AAAqAACAAgNhAgMBAAGeAACuAgPpAAAMAAEGAheZAg5RAgUHAAC2AgWpAAAIAgYbAAAEAgadAAAaAg4BAgthAgeDAACOAggJAACkAgiVAAEsAgkXAACSAgmrAAAgAgofAABAAgsjAgrlAAEoAAGcAAFiAgvVAAEsAgxXAACSAgzrAAAgAg3jAg2lAAEoAACAAAE8AAAyAg7XAACSAhdBAhIhAg_JAACkAhBpAAAIAhFfAhEHAABwAAAqAhHVAAEsAAGwAhcfAhLHAABwAhNpAAAIAhPVAAEsAhbJAhSbAAAEAhUdAAAaAhWrAAAgAhajAhZlAAEoAACAAAE8AAAqAABiAABgAhqBAhnhAhiDAACOAhkJAACkAhmdAAAaAAAeAhppAAAMAAEGAhsdAAAaAAAwAj7ZAi8FAhxDAAAiAibRAh0HAAC2AiWhAiJBAh4JAABsAh6XAACSAh8pAAAIAh-VAAEsAiAbAAAEAiCjAAGkAiErAABUAiGdAAA4AiIlAAC4AAEiAiLXAACSAiRJAiOpAAAIAiQbAAAEAAAmAiTpAAAIAiVbAAAEAAAmAiYVAAEsAiapAAAIAADAAixfAiqhAilBAigJAABsAiipAAAIAikHAACcAAAqAinpAAAIAipbAAAEAAAmAisXAACSAiupAAAIAiwVAAEsAADAAi7hAi6BAi1JAABsAi3VAAEsAi5pAAAIAADSAADcAABiAj4BAjZRAjAHAAC2AjUhAjNDAjEpAAAIAjGJAAACAjIfAADEAjKXAACSAjMlAAG8AAGcAjPXAACSAjRVAAEsAjTdAAA4AABYAjWVAAEsAjYpAAAIAADAAjxhAjmDAjdpAAAIAjfJAAACAjjfAjiHAACeAAAqAjlVAAEsAADSAjoXAACSAjwfAjvlAjsHAACgAjuJAAB2AAAqAACmAAHwAjzVAAEsAj3fAj2pAAAIAADAAABiAj6dAAA4AAFsAkvFAkuhAj_DAAAiAktBAkCJAABsAkYfAkFHAACcAkXRAkIVAAG0AkKXAACWAkMdAAE4AkOjAAGkAkQpAAGmAkSbAAGyAkUlAAC4AkWrAAEmAAEiAAAqAksRAkrHAkcVAADQAkedAAFUAkgjAAGkAkipAAGmAkkXAAA8AkmbAABkAkolAAC4AkqrAAEmAAEiAACYAABAAACuAABGAmFBAmEhAllDAlOfAlJRAk2HAACeAk4JAAACAk6VAAG6Ak8XAACaAk-dAAG4AlAjAAGqAlCpAAGuAlEbAAG2AlGlAAG8AlIrAAGsAAEiAlLJAAACAlNHAACeAAAqAlkRAlRJAAACAljHAlUVAADQAlWdAAFUAlYXAAA8AlajAAGqAlcpAAGuAlebAABkAlglAAG8AlirAAGsAAEiAACYAABAAl7RAlsHAlpVAADQAlrdAAFUAAAeAlwJAlvlAAB2AACmAl6XAl5dAl4lAl1VAAAQAl3fAACKAACYAACmAAAeAADwAmDfAmClAl_JAAB2AmBHAACgAAAqAACmAABAAABGAmfhAmeDAmdlAmKJAAB2AmSHAmPRAmOdAAFUAAAwAmRfAACgAABAAmcdAmbfAmaXAmXVAAAQAmZRAACKAAAqAABgAACYAAAwAADYAACuAABGAukHAqbRAnwfAnJnAm2FAmnDAAGCAmthAmqJAAA-AmsBAACcAAACAmvdAAFUAmxVAADQAmzZAABAAm1pAAFmAAEGAm4dAAFUAnGJAm7hAAA-AnFBAm-bAABIAnAVAADQAnCZAABAAnEDAACMAAAeAAFsAnIZAABAAADGAnfhAnMJAAA-AnUFAnPBAACcAnTZAnSDAAGEAAACAADGAnWdAAFUAneBAndDAnaVAADQAncZAADEAADGAABYAAAYAnlFAnkZAnjbAABCAABoAABGAntBAnoVAADQAnsZAnrbAABCAABoAABGAnvdAAFUAACIApOFAozJAoYhAn1BAABsAoLDAn4ZAAGEAn6nAAHIAn8VAADQAn-dAAFUAoAXAAA8AoCjAAEcAoEpAAEgAoGbAABkAoIlAAB2AoKrAAFCAAEiAoNVAADQAoPbAABkAoRdAAFUAoXnAoUlAAB2AoWZAACEAACuAAAmAomZAobDAAGEAoddAAEKAofXAAA8AollAoinAADiAokBAABsAACOAACAAooBAABsAoynAoxDAosdAABYAouVAADQAowjAAHmAAE8AACuAABGApNZAo2DAAGEAo4bAABCApMnAo7XAAA8Ao9lAADiAo_dAAEKApLhApKBApDpAAGmApFVAADQApHjAAGkApJrAAEmAAEiAAACAACAAACiAADGApQdAAFUAqaBAqFJApuhApnDApWVAADQApYnAACOApaZAACoApcXAAA8ApejAAEcApgpAAEgApibAABkApklAAB2ApmrAAFCAAEiAppVAADQAptZApsnAACEAABYAAAeAp6ZApxbAABCApzVAADQAp5nAp2lAADiAp4XAAA8AACAAABoAqEDAqDnAp-VAADQAqAbAABaAqCpAAHqAAEGAABGAAAeAqZDAqIVAADQAqUnAqTZAqMbAABCAqOlAADiAqQhAACOAqSXAAA8AACAAADGAqYhAqXbAABkAACiAACkAAFoAAFsAsffArKFAqvnAqgDAAGCAqmhAqjBAACcAqlJAAA-AAACAqolAACgAquXAqrjAAByAqtVAAAQAAE8AACAAq9hAqyJAAA-Aq0BAACcAq8DAq7ZAq4pAAFmAq6bAAIsAACiAADGAAACArJZArEDArBpAAFmArDbAAIsAABoArIBArHJAABsAACkAACOAABGArwnArtBArcJArPhAAA-ArRDAACMArZXArUdAAGAArWjAAByArYVAAAQAAE8ArblAACgAACAArqDArfpAAFmArhjAAFkArjhAACOArpVArmXAAAQArolAACgAACAAAE8ArsdAAGAAAFoArvdAAGAAAFsAsSBAsBJAr0hAAA-Ar2lAACgAsADAr5pAAFmAr_ZAr-XAr9VAAAQAADAAACAAABGAACmAsNDAsMhAsFpAAFmAsLVAsKbAsJZAAF8AADGAACiAADKAACkAsRdAsQrAAF0AAFwAABYAsahAsVJAAA-AsZdAsYlAACgAAC0AAAYAseDAsdlAACgAAC4AACOAt5nAtIFAsvDAsuhAslJAAHIAstZAsopAAGUAsqXAADwAsslAACmAACKAADGAABiAtHhAs8BAszJAABsAs1pAAGmAs7VAs4lAAC4As6XAAAQAACKAAGwAtGJAs_lAAB2AtBpAAEgAtFXAtEVAAAQAAGwAACKAAACAABiAtoBAtVJAtUhAtNpAAEgAtTVAtQlAAB2AtSXAAAQAACKAAGwAABiAtdDAtapAtZhAACOAABiAtchAACOAABiAtnXAtmdAthpAAB0AtlZAtkVAAAQAAGwAADGAAFoAAD4At4hAttJAtslAAB2AADeAt3DAt2lAt1dAtypAAB0At0VAADmAAGwAAFsAADeAAACAABiAuNFAuMhAuLJAt-BAABsAuKDAuJZAuCpAAEgAuIVAuFlAAB2AuHXAAAQAACKAADSAABAAADcAADWAABiAudBAucJAubhAuSlAAB2AuaDAuVpAAEgAuZVAuYXAAAQAACKAADSAACmAABiAADWAujhAuiJAuhlAAB2AADeAADWAABiA0MJAxhhAv4FAupBAABsAvVDAusnAAHIAvQRAvPfAuwVAAEyAvAZAuzpAAEIAu1XAABEAu3bAAE0Au5dAAAeAu7rAADoAu9jAAEcAu_lAAB2AAEiAvCXAABEAvEdAAHGAvGjAAEcAvIpAAEgAvKbAAE0AvMlAAB2AvOrAAFCAAEiAABwAvUZAvTbAAIsAABuAAC2Av3RAvofAvZVAAEyAvlnAvcbAABcAvepAAEgAvgXAABEAvidAAHGAvkZAABAAACuAvndAAHGAAFIAvqlAAB2Av2nAv1XAvubAABcAvwjAAByAvypAAEgAv0VAAAQAAIkAAFKAABwAAAkAw8DAwdBAv8nAACOAwQRAwPfAwAVAAEyAwCpAAEgAwEXAABEAwGbAAE0AwIjAAEcAwKdAAHGAwMlAAB2AwOrAAFCAAEiAABwAwcfAwTpAAEgAwbVAwWlAAB2AwabAwZZAAIGAAC2AABuAADOAABwAwflAAB2AwzRAwkfAwjVAAEyAAI6AwqbAwpXAwodAADsAAFsAABgAwydAwtpAAB0AwxVAwwXAAAQAABgAAI6AAAyAw7nAw6XAw3bAABcAw5VAAAQAAI6AABgAADaAxORAxLfAxInAxBVAAEyAxDbAABcAxFZAABAAxHXAABEAAAAAxKdAAHGAABYAxNlAAB2AAFOAxanAxZXAxSbAABcAxUlAAB2AxYBAxXrAAFCAAEWAAAkAAEAAxgdAxffAxelAAB2AACmAABwAABYAyHFAx-nAxvDAxsZAxnXAADwAxppAAGUAxrlAACmAACAAxupAAHaAAEGAxxBAABsAx9RAx8fAx5pAx2VAADSAx4ZAABAAACuAx7ZAABAAACuAACeAAAkAyGZAyDDAyCbAAIsAABoAyFBAABsAACOAABGAzfBAyiDAydnAyMpAAHqAycZAyPbAABaAyVVAySXAAAQAyUlAADmAACAAybjAyYXAAByAyalAAEoAACAAAE8AAEGAyhZAygbAAIGAABoAABGAzKRAy7fAywnAynZAABAAyrVAyqpAADSAAEGAyvXAyudAAH-AAAeAADwAy6ZAy1VAy0lAADmAACmAy5lAy4pAAEIAADAAACmAABGAzJnAzIXAzHlAzApAAEOAzGZAzDVAAAQAzFjAAByAAE8AAEGAAFOAAD2AABwAzYnAzXXAzWZAzVdAzUlAzRVAAAQAzTjAAByAAE8AAI0AAEaAAC2AAEAAzefAzddAzcbAADsAABoAABYAABiA0DDAz6nAz5lAz4dAzlpAAB0AzvRAzofAAH-AzuXAzrVAAAQAztjAAByAAE8AABgAz3fAz2XAzzVAAAQAz1jAAByAAE8AABgAABiAAFsAAC4A0ClA0BdA0AXAz_bAADsAABoAABgAACIAAC4A0LnA0KRA0JfA0IZAABAAACuAACeAAAkAACOA1QFA09nA0cDA0bZA0SpAAGUA0UXAADwA0WlAACmA0aRA0ZfAABAAAGcAAAqAADGA08BA0vhA0uRA0nfA0iVAAG0A0kdAACIA0mZAABAAADGA0plAAC4A0tXA0sZAAFaAADGAAGcAAAqA07RA06fA03pA00VAADSA02ZAABAAADGA05ZAABAAADGAAA-AAAqAAACA1PRA1OhA1HBA1GfA1DpAAGmA1FVAAG0AADKAABwA1NDA1MZA1LbAAIsAACiAADGAAACAACkAAAqA2IBA1lDA1cnA1bRA1YfA1XZAABAAADGA1ahAACOAAA-AAAqA1kRA1jhA1ifA1hZAADEAADGAABwAACkAAAqA2HRA12fA1rnA1qZAABAAADGA11dA10hA1zXA1wVAAAQA1ybAADsAACiAAD4AACkAABYA2GnA2FXA2EdA2DlA18pAAB0A2CZA1_VAAAQA2BjAAByAAFiAADGAAFOAAFoAAD4AABwAAAqA2oDA2bnA2aRA2PfA2OdAAH-AAFsA2ZlA2YdA2TpAAB0A2VVAADmA2XjAAEoAAFiAAFsAACsAAAqA2nRA2mlA2ldA2kfA2hVAADmA2jXAACKAABeAABwAAAYAAC0AAAqAAACBT5LBAQJA5vTA3snA3JFA2wBAABsA2yDAAAiA28HA21RAAAqA23fAABwA25ZAADGA27hAACkAADEA2-ZAADGA3AhAACkA3GRA3DfAADWA3FbAACiAAF8A3IbAACiAABCA3LZAADGA3dRA3OfAADWA3QHAAAqA3ShAACkA3aDA3VBAAACA3XdAAAaA3ZrAAAgAAEmA3cdAAAaAAAeA3fhAACkA3hdAAAaA3nfA3kHAABwA3mbAACiAABCA3rBA3qDAAACAAAeAAE4A4eFA3vBAABsA3xDAAAiA4FRA30HAAAqA34fA33hAABiAACOA36ZAADGA4EhA39XAAAsA3_dAAFAA4DjA4CVAAE8AAFEAAE-AACOA4bfA4IZAADGA4MHA4LhAAA-AACOA4abA4ZhA4QdAADkA4SXAAAsA4UrAAE6A4YVA4XjAAE8AAGGAADQAACOAABCA4dZAADGAABAA4gZAADGA5ERA4jHAAAqA47DA4sfA4nhAABiA4pBAAACA4rXAAAsAAFaA4uBAAACA44hA4xXAAAsA4zdAAFAA43jA42VAAE8AAFEAAE-A46dAAFAAACIA5BfA4-hAABiA5AdAAFAAAAeA5DdAAFAAAAeA5ufA5jDA5OHA5JhAAA-A5LBAAACA5NXAAAsAAFaA5QBAAACA5ehA5dbA5UdAADkA5WXAAAsA5YrAAE6A5cVA5bjAAE8AAGGAADQAABCA5ibA5hdAADkAACIAABCA5rhA5mHAAA-A5qbA5pdAADkAAAeAABCA5tdAAFAAAAeAABAA7pHA6cnA6JRA5-FA51DAAAiA53dAAAaA55hAACkA57ZAAC2A59BAABsAACuA6AZAAC2A6CdAAAaA6IBA6FhAACkA6HDAAACAAAeAAAwA6TFA6MDAAAiA6OBAABsA6QfAABwA6ShAACkAABiA6VfAABwA6ZBA6YhAACkAABiA6bhAACkAABiA66FA6pRA6gDAAAiA6mhA6jBAABsA6lZAAC2AACuA6oZAAC2AABGA6zfA6shAAA-A6yZA6vDAAAiA6xBAABsAACOAABGA65hA62DAAAiA64BAABsAADcAABiA7WBA7LhA6-DAAACA7ERA7BZAAC2A7DXAAA8AADwA7GfAAA-A7KZA7JXAACSAAHwAABAA7VZA7ORAAC2A7UfA7RDAAACA7TlAACgAACmAABiAABGA7khA7dRA7aZAAC2A7cdAAFUAAAwA7ffAAA-A7jZA7idAAA4AAFsAABAA7oZA7ndAAA4AACIAABGA9NhA8SBA7tFAABsA7vDAAACA7xnAACkA8FZA78fA75RA72XAABEA74dAAA4AABYA77rAABUAAFwA8ARA7_rAABUAAFwA8EVA8DXAACSAAHwAADQA8NfA8KRA8JXAABEAADwA8MrAAFCAADoA8RRA8QrAAFCAADoAABAA8UnAACkA8uFA8XDAAAiA8lRA8gfA8fZA8cXAABEA8edAAA4AAFIAACuA8kZA8jdAAA4AAFIAACuA8tfA8sZA8rbA8qdAAA4AAFIAAAmAACuAADcA9IDA83fA80ZA8zXAACSAABgA82lAAB2AADYA8_RA8-dA87ZAAA4A89lAAB2AADYAAFsA9HbA9GZA9FVA9EXAACSAABgAADQAABAAABIA9MZA9LdAAA4AABYAACuA_NnA-AFA9RDAAAiA9pRA9YfA9VZAABAA9XBAABsAACuA9aBAABsA9oZA9dXAACSA9fdAAAaA9hrAAAgA9nVA9mbA9llAAGYAACAAAHUAAHYAACuA97ZA96fA9tBAABsA9vXAACSA9xdAAAaA9zrAAAgA95VA94bA93lAAGYAACAAABkAADQAABiA9_fA9-BAABsAACuAABiA-4BA-hRA-OfA-FZAABAA-JVA-IpAADSAAEGA-LDAAACA-NdAAAaAAAeA-YZA-XVA-SXAACSA-WbA-VlAAGYAACAAAHUAAHYA-aDAAACA-gpA-fXA-eVAAASAAHYAADwAAEGA-tZA-sVA-lXAACSA-rfA-qbA-plAAGYAACAAABkAABiAADQA-3fA-wDAAACA-2XA-1pA-0VAAASAADQAAEGAADwAABiA_EZA-_RA-8fAABAA--XAACSAABgA_DfA_CXAACSAABgAABiA_IRA_HdAAAaAAAwA_MfA_LdAAAaAAAwAABiA_9BA_8ZA_tfA_SFAABsA_kRA_dVA_WXAACSA_YDAAACA_clA_bbAAGYAABoAACAA_fDAAACA_hXAACSA_jdAAA4AABYA_sVA_rbA_oDAAACA_qlAAGYAACmAABkAADQA_7RA_6bA_5VA_yDAAACA_0FAABsA_2XAACSA_4lAAGYAACAAAHYAABIAABiAABGBABFBAADAAAiAACOBAPZBAGfBAFdAAA4AACIBAORBANbBAMVBALdAAA4AACIAAHYAABIAABiAABGBJsHBC7RBBWnBAVfAABwBAXdAAAaBBFTBAsFBAbDAAAiBAdBAAESBAfZAAC2BAlhBAiXAAA8BAkbAABoAAIGBAnXAAA8BArpBAqVAADOAAIOAAEgBA4hBAvZAABGBA3DBAyBAAAkBA0XAAA8BA2bAABoAAAuAAAeBA6ZAAC2BBEDBA9BAAAkBA_XAAA8BBDVBBCbAABuAAAuAAAOAAAeBBHZAAC2BBPFBBKDAAAiBBOpBBNVAADOAABQAAGgBBVBBBUpBBTVAADOAABQAAGgAAAwBCSTBBtFBBaDAAAiBBcBAAESBBshBBfZAAC2BBhfAABiBBjXAAA8BBrbBBmdAADgBBqVBBpjAAE8AAIMAAIOAABaAACOBCDhBB-DBBxBAAAkBBzXAAA8BB1dAAFUBB3fAABiBB5ZAAC2BB9VBB8jAAE8AABqAAAOBCAZAAC2BCCXAAA8AADwBCLBBCGDAAAkBCIZAAC2BCKdAAFUAAAeBCNZAAC2BCRDBCQXAAA8AAFaAACOBCUZAAC2BC6hBCpDBCYFAAAiBCmBBCbfAACeBCdXAAA8BClbBCgdAADgBCkpBCjVAAGoAABQAAGgAABKBCodAAFUAAAwBC5BBC2FBCtfAACcBC1bBCwdAADgBC0pBCzVAAGiAABQAAGgAABKBC4dAAFUAAAeAACuAABGBFhfBEmTBD1hBDOBBDBFAACcBDDDAACeBDFnAABwBDLZBDIXAABOBDKdAAA4AABYBDNXAABOAADwBDQnAABwBDcDBDTFAAAiBDVXAABOBDXdAAHWBDbVBDajAAE8AABqAAAOBDmZBDfXAABOBDhdAAA4BDlFBDkpAAEGAAHqAABYBDyFBDpXAABOBDxbBDsdAAHKBDwVBDvjAAE8AAIMAAIOAABaBD0XAABOAADwBD3nAABwBEPFBD6DAAAiBEOBBD9ZAABWBEHVBEAXAABeBEGbBEDdAAAyBEFjAAIoAAEcAABcBENbBEKdAAAyBEMlAACgAAIKAABcAACOBEhBBEaDBETZAACuBEVlAACgBEZVBEYjAAIkAAEcAAIKBEeZBEdrAABUAAFwBEgrAAF0AADoBElDBEklAACgAAC4AACOBEonAABwBFIZBE5FBEsDAAAiBE0hBEvBAACcBEzbBEypAAF-AAHqAAAmBE4bBE3pAAF-AAEgAABSBFDBBFAhBE9DAACeBE_rAABUAAFwBFCpAAF-AAEgBFHbBFGXAACSAABgAABSBFghBFRBBFMDAACeBFOFAACcBFQrAAF0AADoBFVFBFUDAAAiAACuBFfDBFebBFdXBFcdBFblAACgAADYAAAwAABgAABKAACuAABGBINTBHmnBGVhBF4BBFnFAAGeBFpDAACOBFrZAABGBFxVBFwXBFvpAAASAAEIAADwBF3XBF2pBF1dAAAaAAAeAAEIAADwBF6ZAABGBF-VBF9pAADAAAEIBGKFBGBDAAAiBGJpBGGXBGFbAABoAAIGBGIdAAAaAAIOAAEIBGUXBGTpBGObAABoBGSDBGRdAAAaAAAuAAIGAAEIAAAOBHHBBGmFBGZDAAAiBGbZAABWBGlVBGeXAABeBGkbBGhdAAAaBGjlAAEQAACKAAE0AAEyBG0ZBGzVBGqXAACSBGsdAAAaBGybBGvDAAAmBGxlAAGYAACKAAE0AAEyBHADBG_pBG4XAAAoBG6dAAAaBG-VBG9bAAAmAAE0AAEyAAEIBHGVBHFpBHEXAAASAADwAAEIAAEyBHZFBHKDAAAiBHYZBHXVBHOXAACSBHQdAAAaBHSrAAAgBHWbBHVlAAGYAACKAAE0AAEyAADEBHdZBHcXAACSAACWBHlDBHkVBHjXBHipAAASAAEIAACWAAEyAADEBIMZBHxFBHqBAABWBHsDAAAiBHwhBHvpAAEGAAHqAACOBH_hBH8DBH1BAACuBH3XAACSBH7VBH6dAAA4AAH-AAAOBH-XAACSAAHwBIJBBICDAACuBIIVBIHbBIGXAACSAAHwAABcAAEyBILdAAA4AACIAABABJrhBJQnBIrFBISDAAAiBImZBIVXAACSBIXdAAAaBIljBIkpBIbrAAAgBIjlBIeBAAC4BIiVBIhbAAGYAABSAABQAACKAAGMAAGIBIqpBIpBAAGeAACuAAEIBJJBBJAZBI_pBIwXAACSBIyDAACOBI-jBI1dAAAaBI3rAAAgBI9VBI8bBI7lAAGYAACKAABSAABQAAGIAAGMBJIpBJDDAACOBJHXBJGVAAASAABQAADwAAEIBJNZBJMXAACSAABgBJPdAAAaAAAwBJqZBJfFBJUDAAAiBJeBBJdVBJYXAACSBJcbBJblAAC4AACKAABSAABQAADcBJnBBJkDBJjpAAFyAAGMBJmXAACSAAHwBJpXAACSAABgAABAAABiBQoTBNvBBLwhBKPFBJynAAGeBJ0ZAABWBKEfBJ3RAABiBKDbBJ6DAAAiBKCVBJ9XAABeBJ_dAAAyBKBjAAE8AAGGAADQAABCBKORBKHXAABgBKJdAAFsBKNjBKMVAAE8AAFEAAE-AABABKvDBKSnAACOBKifBKVRAABiBKXZAACuBKhbBKaXAAAoBKgVBKddAAISBKfjAAE8AAGGAADQAABCBKkZAACuBKuRBKnXAAAoBKpdAAISBKtjBKsVAAE8AAFEAAE-AABABLDnBKyZAABGBK-RBK1fAABiBK9XBK8pBK5VAAASBK7dAAAaAAAeAAFmAADwBLCVBLBbAABoAABCAADQBLZZBLOfBLHRAABiBLNVBLKXAACSBLMdAAA4AABYAADQBLURBLRXAACSBLTdAAA4AABYBLYVBLXXAACSAAHwAADQBLpfBLcRAABiBLobBLndBLmrBLlVBLkXBLjlAACAAACmAADwAADQAADoAAAeAABCBLvRBLuXBLtlAACAAACmAADwAABABMgFBLzZAABWBMRRBMQfBMBnBL4DAAAiBL6dAAAaBL-VBL9pAADSAAEgBMAlAADeAAIKBMDlAADeBMPVBMGDAAAiBMIXAABeBMObBMLdAAAyBMNjAAEwAAEcAABcAAIKAAA-BMfnBMeVBMVDAAAiBMdbBMYXAABeBMadAAAaBMclAAEQAAIEAABCAADQAACEBNGnBMrRBMqfBMlDAADcBMnZAABABMpdAAAaAAAeAAA-BNFVBM6ZBMvXAACSBMxdAAAaBM5fBM4bBM1DAAAmBM3lAAGYAAIEAABkAAA-BM-DBM9bAAAmAABCBNEfBNDXBNCpAAASAAEgAADwAAA-AADQBNufBNVDBNSRBNLZAACuBNNlAAIeBNRVBNQjAAEwAAEcAAIKBNUZAACuAACEBNhZBNaRBNZpAAEIAAEgBNgVBNfbBNelAAGYAACmAABcAADQBNtRBNoVBNndBNmjAAEwAAEcAAAeBNslBNrXAACKAADwAACmAACEAAA-BPNhBOanBNzZAABGBOTRBN2fAABiBOAFBN5DAAAiBN_pBN8VAADABN-bAABoAAIGAAFmBOKDBOJjBOEVAAE8BOIXBOHlAACAAACsAAAOAAFkBOSXBORpBOOVAAASBOQbAABoAAIGAAFmAADwBOXFBOWDAAAiAACoBOZbAABoAABCBO0fBOdRAABiBOpZBOmFBOhDAAAiBOlbBOkpAAEGAAHqAABaBOoXAACSAAEqBOzDBOsFAAAiBOybBOxXBOwlAACAAACqAAEqAABCAACoBPERBPDDBO4FAAAiBO-XBO7ZAACSBO9lAACAAACsBPCVBPBjAAE8AABqAAAOAACMBPMZBPJFBPIDAAAiAACMBPLXAACSAAEqAABABQnfBP-RBPtnBPSZAABABPgFBPVDAAAiBPfpBPYVAADSBPadAAAaBPeXBPdbAABmAAIGAAIOAAEgBPidAAAaBPsDBPnVBPmpAADSAAEgBPrlBPqXAACKAAAOAAC4AAAeBPxFBPwDAAAiAACOBP9DBP4XBP1ZAACSBP3lAACKAAC4BP8VBP7jAAEwAABqAAAOAACOBQSFBQBDAAAiBQRZBQQnBQPVBQGXAACSBQIdAAAaBQKrAAAgBQObBQNlAAGYAAIEAABkAADQAACOAACoBQcZBQXnBQWXAACSAAEqBQbbBQaXAACSAAEqAABcBQmnBQlXBQkbBQjVBQipAAASAAEgAADQAABCAAEqAACEAAA-BTkhBShBBRwZBRvRBRAfBQvDAADEBQxnAABABQ5FBQ0XAACSBQ2dAAA4BQ4pAAEIAAI-BQ_VBQ8pAAEIBQ-dAAA4AABYAABQBRWnBRDFAAGeBRFXAACSBRHdAAAaBRVjBRKDAACOBRUpBRNrAAAgBRTVBRSbBRRlAAGYAAGcAABSAABQAAFmAAFkBRgDBRZFAAAiBRbXAACSBRfjBRepAAFyAAFmAAFkBRiXAACSBRkdAAA4BRujBRtFBRsVBRrbBRqlAAC4AAGcAABIAABQAABYAAE-AAAqBSgRBSTfBR8FBR1nAAGeBR3DAAAiBR7VBR6pAAGwAAGgAABQBSEDBR_nAACOBSDVBSCpAAGwAAGgAABQBSInBSHdAAAaAAAeBSSVBSRdBSQXBSPbBSOlAACKAACmAABKAADwAAAeAABQBSfnBSWFAAGeBSYDAACOBSepBSdXBScVAAASAABQAADwAAFmAACYAAAqBTFFBSkDAAAiBS8nBS7ZBS6RBSpfAABABSrXAACSBStdAAAaBS5jBS4pBSxrAAAgBS3VBS2bBS1lAAGYAAGcAABSAABQAAFmAAFkAAAqAACuBTEfBTDZBTCRBTBpAAEIAAHqAAAqAACuAACMBTJZBTIXAACSAABgBTjRBTiDBTZfBTYdBTPnAAAaBTXVBTWbBTVXBTUlAACKAADYAABgAABKAABQAAAwBThbBTgXBTfdBTenAAAaAACYAAAwAABgAABKAACuAAAqBT4RBT3fBTunBTpZAABABTtpBTsVAADSAABQAAEGBT2ZBT1VBT0bBTzpAAEIAAEgAABSAABQAABGAAA-AAAqBlnJBboHBWVTBT-RAAAqBVKfBUBhAAA-BUjFBUEBAABsBUUDBUHZAAGWBUJnAAGCBUTbBUMdAADkBUOXAAAsBUSjBURVAAFiAAEsAAFQAAAEBUinBUXZAACYBUhpBUadAAFABUcXAAAsBUgjBUfVAAFiAAEsAAFQAAAIAACOBVBDBUunBUnBAACMBUpZAACYBUrdAAFABUtlAACgAAC4BU0ZBUxdAAEMBUzBAACuAACIBVAbBU3dAADkBU5XAAAsBU_BBU-jBU9VAAFiAAEsAAFQAACIAAAEBVHnBVEZAACYBVGdAAFAAAAeBVJdAAFAAABYBWMnBVlFBVOBAABsBVcZBVRDAAGWBVThAABGBVVdAAEMBVbVBVYlAAD8BVaXAAAsAACKAAG6BVghBVfbAABoAAAEBVkDBVjbAAHcAAAEAADEBV1ZBVohAABGBVyBBVrDAACuBVtdAAEMBVvlAAD8BVxXAAAsAACKBV0dAAEMAAE4BWBDBV6hBV5bAABoAAAEBV-BBV9bAAAmAAAEBWAXAAAsAACWBWHhBWGVBWFbAABoAAAEAAEsBWLBBWKXAAAsAADwAADEBWUZBWRFBWQdAAEMAAH-BWTdAAEMAAH-AABABYPFBXOhBWZBAABsBW1DBWcnAAHIBWoRBWfZAAGEBWhfAAA-BWnVBWkXAAA6BWmpAAICAAAIAAEsBWqfAAA-BW0ZBWzVBWybBWvXAAAABWxlAAB2AACKAAAGAADUAABABW_RBW4fAAA-BW-ZBW7nAACEBW9dAAEKAAFIAACuBXBfAAA-BXNnBXMZBXLVBXKbBXHXAAHEBXJlAAB2AACKAAIWAAIQAACuAADcBX4nBXbDBXYRBXTZAAGEBXVfAAGCBXXbAAHeAAAEBXafAAGCAABiBXdBAABsBXrRBXqZBXhfAABABXjdAAEKBXpVBXmXAAA6BXolAADiAACAAAIQAACuBX3fBX2ZBX1VBX0bBXxXAAF6BXzlAACgAACAAAIWAAIQAACuAABiBYOZBX_RBX8DAAGEBX-BAABsAACOBYNfBYKDBYJVBYIbBYFlAAB6BYHXAAAAAACAAAAGAAC-BYMBAABsAACOAABiAABGBZzDBY-hBYjRBYUfAAA-BYgBBYXZAACoBYZnAACOBYfVBYcXAAA6BYepAAICAAAIAAEsBYidAAFUAAFsBYlfAAA-BYrnBYoBAACOBYqlAAB2AADeBY9VBY2BBY1ZBY0bBYxlAAB2BYzXAAC8AACKAAAGAABABY8bBY7ZBY6lAAB2AADeAABAAAAGAADUBZaBBZLnBZIRBZDfAACMBZFZAACoBZHbAAB-AAAEBZKfAACMAABiBZZZBZORAACoBZYfBZXVBZWbBZTlAACgBZVXAAC8AACAAAAGAAC-AABiAABGBZknBZfRBZedAAFUAAFsBZjfBZidAAGAAAFsAABiBZyVBZpRBZodAAFUAACIBZxfBZwZBZvbBZulAACgAAC4AAAGAABGAABiAAC-BbNBBaunBadZBaCRBZ5fAABABZ7dAAEKBZ9hAACEBZ_XAAA8BaBlAADiAACABaQfBaFlAACgBaHrAAF0BaPVBaObBaLXAAF6BaNhAAA-AACAAAI4AAIwBachBaTlAAB2BabVBaaXBaXbAAHEBaZrAAFCAAI4AACKAAIwAABiBatXBagRAAA8BakfBajrAAF0AADoBaspBarVBaqbBaphAAHEAABiAAAEAAEsAAAIAADwBa-hBazRBaydAAFUAABYBa1fAAA-Ba9VBa8ZBa7dBa6lAAB2AACmAABYAABAAADUBbMZBbLVBbERBbDdAAEKAABYBbKfBbJbBbIlAACgAACmAAAGAABiAAC-AABGBbbhBbadBbRRAAFUBbTfAAA-BbZnBbYVBbXrAAFCAAGSAAIQAADcAAFsBbnnBbmZBbhRBbgdAAEKAAFsBblfBbklAACgAAC4AABiAACuAACOBiQRBejfBcuTBcFnBbuhAABiBb8FBbxBAABsBbzZAABABb3DBb2bAABmAAAEBb7pBb6VAADSAAEsAAAIBb-ZAABABcCDBcBbAABmAAAEBcEdAAFAAAAeBcVFBcIBAABsBcKhAABiBcOZBcNDAAGWAACOBcUpBcTbBcSVAAGwAAEsAAAEAAAIBcrDBcYhAABiBceZBcbdAAEMBcdBAACuAACIBcqbBchdAADkBcjXAAAsBcpBBcoVBcnjAAEwAAFQAAEsAACIAAAEBctdAAFAAABYBdanBdDFBc4hBczBAABsBc1DAAHIBc3ZAABAAACuBc6ZAABABdADBc_VBc-pAADSAAAIAAEsBdCBAABsAACuBdFZAABABdTDBdOhBdNVBdKdAAHGBdMBAACOAAAwAAEsBdSVBdRpAADSAAAIAAEsBdZBBdYVBdXpAADSAAAIAAEsAACuBeChBdzFBdeBAABsBdsDBdnZBdiXAABEBdkdAAAeBdmpAAEIAAAMBdrpBdqVAAGwAAEsAAAIBdybBdxVBdwpAAGwAAAMAAIQAAAGBd_DBd8BBd3ZAADEBd7pBd6VAAGwAAEsAAAIBd-dAAHGAAFsBeBdAAHGAABYBeMBBeLVBeKZBeHFAABsBeJpAAEIAAAMAABGAAC-BeiDBeZFBeYZBeXVBeWbBeTXAAAABeVpAAEIAAAMAAAGAAC-AABGBehVBegZBefbBeepAAEIAAAMAAAGAABGAAC-AACOBfdTBfcnBe3FBeoBAABsBeuZBerDAAGWBethAABGAACeBeyhBexbAABoAAAEBe2DBe1bAAHcAAAEAACeBfRDBfCZBe7hAABGBe9BAACuBe_dAAEMBfBlAAD8AAC4BfGhBfFbAABoAAAEBfQpBfPbBfKBAAAmBfMdAADkBfOrAAE6AAEmAAAEAAAIBfXZBfUhAABGBfWlAAD8AAFOBfbpBfaXAAAsAADwAAAIAABwBiPnBgIFBfvhBfiDAAHIBfkBAABsBfuZBftVBfsbBfpXAAHEBfrlAAB2AAFKAAIWAAIQAACuBgFDBf6ZBf5VBf4bBf1XAAAABf3lAAB6AACAAAHUAAHYBgEpBgDVBgCbBf_XAAG-BgBlAACmAACAAAAEAAEsAAAIBgHBAABsAACeBheDBglhBgMBAACOBgaZBgZXBgUbBgRVAAHEBgTlAAB2AAI6BgYdBgXrAAFCAAI8AAAyAABgBgkpBgjdBgiVBghbBggXAAHEAABgAAAEAAEsAAAwAAAIBg7BBgwZBgvVBgubBgrXAAC8BgtlAAHCAACAAAHUAAHYBg6pBg5VBg4bBg1XAAHABg3lAAHCAACAAAAEAAEsAAAIBhNZBhMVBhLbBhKXBhJdBhIjBhHlBhGpBhFrAAEiAAEmAAFmAAC4AAFkAAFsAABgAAHUAAHYBhdpBhcVBhbbBhadBhZXBhYjBhXlBhWrAAEiAAEmAAC4AAFkAABgAAAwAAAEAAEsAAAIBiIBBh1ZBhkhBhjlAAB2AAFOBh0XBhzVBhybBhxpBhwjBhvdBhulBhtrAAEiAAFqAAFOAAI2AAFkAAFmAAHUAAHYAAD2BiHpBiGXBiFbBiEVBiDrBh8hAAFCBiCdBiBjBiAlAAEiAAFOAAFkAAAeAADoAAEsAAAEAADwAAAIBiOhBiNZBiMlAAB2AAFOAACuAACeAABwBkSnBi3TBi2ZBilFBiWBAABsBiYDAAGWBiahAABGBikfBiddAAEMBijVBiglAAD8BiiXAAAsAAHsAADQAACeBixDBiohAABGBiqBAACuBisdAAEMBiwfBivlAAD8AAC4AAE4BizhAABGBi1dAAEMAAEaAAC2BjvDBjGhBi7FAAHIBi9BAACOBjFZBjEVBjDbBjCXAAHEAABgAABkAADQAAC2BjuZBjRFBjQVBjPbBjMXAAAABjOlAAB6AACAAABkAADQBjtfBjcBBjbVBjabBjXXAAC8BjZlAAHCAACAAABkAADQBjsVBjrbBjqXBjpdBjojBjnlBjmpBjlrAAEiAAEmAAHQAAC4AAHOAAFsAABgAABkAADQAABiAAC2BjzFBjyBAABsAAAkBkRBBkQZBj9hBj8VBj7bBj6XAAHEAAEAAABkAADQBkPfBkOVBkNbBkMXBkLpBkKjBkJdBkIlBkHrAAEiAAIyAAI0AAEaAAHOAAHQAAEAAABkAADQAABiAAC2AAAkBlmfBllbBkYTBkXdAADkAAGOBlKDBlJZBlIVBknFBkeXAAAABkkhBkhBAABsBkjdAAAeAAGOBkmdAAAeAAGOBk1BBkuhBkrlAAB2BktpAAFyAAAMBk0pBkxXAAC8BkzlAAIqAACAAAAMBk7hBk6dBk5lAAB2AADaAAFsBlHdBlGlBlFpBlEXBlDjBlCrAAEiAAEmAAHOAABgAAAMAAC4AACIAADQAAC2BlOFBlNBAABsAAAkBlkBBljVBlidBlVhBlUrAAFCAAFwBlhZBlglBlfpBlerBldXBlcjAAEiAAHOAAEAAAFwAAAMAACmAABGAABYAADQAAAkAAAGAABwBvdTBrqHBozhBmunBmNFBl4BBlvfAACcBlxZAABGBlzRAAESBl3VBl2bAABoAAAEAAEsBl-fBl7RAABiBl9DAAGCAAACBmAZAABGBmGRBmFDBmEbAABoAAAEAAACBmMVBmLDBmKpAADAAAAIAAACAAEsBmPZAABGBmjDBmYfBmTRAABiBmVdAAGABmXBAACOAAAWBmeRBmbBAACOBmddAAFUAAAWBmiVBmhpAADAAAAIAAEsBmtdBmmfAAGABmsVBmpRAAFUBmrpAADAAAAIAAEsAAAeBnwFBm7BBmyRAAESBm0fAACcBm6ZBm5VBm4dAAAwAAH-AADUAABABnNRBnAZBm_DAAGEAAACBnCfAABiBnMbBnFdAADgBnHXAAA8BnLjBnKVAAE8AAEsAAFQAAAEBnjfBnYZBnXDBnSXAABOBnUdAAAeBnWpAAEGAAAMAAACBnibBnbdAAHKBndXAABOBnhjBngVAAE8AAEsAAFQAAAEBnvZBnuVBntDBnsbBnpXAAAABnrdAAAeAAH-AAAGAAACAADUAABABogDBoBRBn0fAABiBn2dAAFUBoABBn5ZAACuBn7XAAA8Bn_jBn-VAAE8AAEsAAFQAAAYBoRfBoOBBoFZAACuBoHXAABOBoJdAAHWBoNjBoMVAAE8AAEsAAFQBoQdAAHWAAAYBofZBoeVBoVBAACuBoddBocbBoblBoapAAEGAAAMAAC0AAAGAAAYAADUAABABoydBojRAAFUBolfAAHWBoxVBowZBovBBouXBotbBoslAACAAACmAAAGAAHwAAACAABAAADUAABYBqBFBqAnBphBBo4RAAESBpKfBo7DAAGCBo9bAAH4BpJZBpAdAAAwBpClAACgBpIVBpFXAABeBpHjAAIoAAEcAAIKAAAEBpUZBpNDAACuBpTVBpQlAADYBpSXAABeAACKAAEyBpgVBpfbBpYDAAAmBpepBpbXAABeBpdlAAEQAACKAAAIAAAEAAEsBp_DBpqRBplZAAGEBpnfAAGCBppbAAHeAAAEBpsfAAGCBp0ZBpzVBpwXAADwBpylAACmAACKAAEyBp-VBp9pBp8bBp5XAAG-Bp7lAACmAACKAAAEAAAIAAEsAAACAACkBrFDBrEnBqfRBqQBBqHfAADcBqJZAACuBqLdAAFIBqNXAAA8BqPbAAAmAAAEBqWfBqTdAAFUBqVZAABAAAAWBqYdAAFUBqeZBqbXAAA8BqdlAADiAAC4AAAWBqvBBqmfBqjZAACuBqlbAAAmAAAEBqoZAACuBqupBqtVBqsbAAAmAAAEAAEsAAAIBqzfBqylAACgAAC4BrDVBrCXBrBbBrApBq_dBq-jBq9lBq8rAAEiAAEmAAC4AAEcAAE4AAEgAAE0AACWAAEyAACkBrpnBroBBrTRBrQZBrLfAABABrNdAAEKBrPlAADiAAFWBrSdAAFUAAAeBrXfBrWlAACgAAFWBrnVBrmdBrlXBrkpBrjbBrijBrhrBrglAAEiAAFWAAEeAAEcAAE0AAEgAAEEAAE2AAEyAAACAACkBuUnBsxFBsMBBrzhBrwZAABGBrybAABoAAAEBsBZBr2DAACuBsAfBr5RAABABr_VBr8lAADYBr-XAABeAAIEAADQAAA-BsLRBsKfBsJVBsGDAADcBsIpAADSAAAIAAEsAAA-AAC2BsahBsPZAABGBsZRBsSfAABiBsYpBsXDBsWVAADAAAEsAAACAAAIAAC2BswDBsnZBsmfBsfRAABABslVBsiXAADwBsklAACmAAIEAADQAAA-BsvRBsufBstVBsspAADSAAAIAAEsAAA-AAC2AAACBtlDBtAhBs1ZAABGBs_RBs4fAABiBs6BAACOBs-pBs9VAADAAAEsAAAIAAC2BtMRBtLfBtEBAADcBtGZAABABtKVBtJpAADSAAAIAAEsAAA-BtQBBtPZAACuAAC2BtkfBtjZBtiVBthXBtgbBtfdBtejBtdlBtcpBtbrAAEiAAEmAAEgAAC4AAEcAAEkAABkAAEqAADQAAC2AAA-BtxhBtoZAABGBtwRBtrfAABiBtvpBtuVAADAAAEsAAAIAAC2Bt9RBt8fBt1ZAABABt7BBt6VBt5pAADSAAAIAAEsAAACAAA-BuTBBuSfBuRZBuQVBuPbBuOXBuNpBuMjBuLdBuKlBuJrAAEiAAEeAAFWAAEaAAEcAAEgAAEAAABkAADQAAC2AAA-AAACBumRBulfBueFBubBBuahAABiAACkBudhAABiAACkBuiDBuhhAABiAACkBukhAABiAACkAABwBvcfBu7FBu6ZBu5hBuuBButdAAAwAAGOBu4bBu3DBu2VBuzXAAAABu1dAAAeAAGOAADQAAACAAAGAACkAAC2BvNDBvMhBvLZBvABAACuBvKdBvJbBvIVBvHXBvGlAACAAAC0AAEqAADQAAAGAAAYAAC2AACkBvbBBvabBvZhBvYdBvXVBvWZBvVpAAEGAAAMAAC2AADQAABYAACkAAAGAAACAABwBzhnBxIFBxHZBwWRBvjfAABABv_HBvmDAAGEBv-BBvzhBvqdAACIBvsXAAA8BvulAAC4BvyVBvxpAAGiAAI-AABQBv1dAAEKBv9VBv4XAAA6Bv8jBv7lAADiAACAAAEcAABQAAACBwVhBwMDBwDBAACOBwFXAADwBwHdAAAeBwLjBwKlAACmAAGcAAFkBwUBBwPXAAFaBwTjBwSlAAC4AAGcAAFkAAACAAA-Bw0hBwnDBwmHBwbfAAGCBwdBAACOBwlVBwgXAADwBwidAAAeBwklAACmAACKAABQAAAqBwzBBwyHBwrfAACcBwxVBwuXAAFaBwwlAAC4AACKAABQAAAqAAACBxGfBxFHBw4DAAGCBxEBBxDVBw-XBw9bAAF6AABSBxCjBxBlAACgAACAAAEcAABQAAACAAAqAABiAADGBymDBx1RBx0ZBxNfAABABxdHBxQdAAEKBxcBBxThAACOBxbVBxWXAAA6BxajBxZlAADiAACAAAEcAABQAAFsBxhBBxghAACOAAA-BxzhBxyXBxxbBxwVBxvdBxujBxtlBxspBxrrAAEiAAFuAAFmAACsAAFkAAFsAABQAABSAABgAAA-AADGBylHByMfByLZByGBBx7hAACOByFVByAXBx_bAAF6AABSByEjByDlAACgAACAAAEcAABQByKXByJdAAGAAAFsAABgAADGByQBByPhAACOAABiBykhByjZByiVByhXBygbByfdByejBydlBycpBybrAAEiAAGSAAGMAADeAAGIAAFsAABSAABgAABQAADGAABiAAAqBzgBBzDRBzCZByrfAABAByvHByudAAEKAAFoBzBhBzAXBy_bBy-pBy9VBy8jBy7dBy6lBy5rAAEiAAFqAAFOAAFoAAFkAABQAAFmAABSAAD4AAA-AADGBzfHBzKfBzJZBzIdAAGAAAFoAADGBzehBzdZBzcVBzbbBzaXBzZpBzYjBzXdBzWlBzVrAAEiAAGQAAF4AAFoAAGIAAGMAAD4AABSAABQAADGAABiAAAqAAACB1TbB0iRB0hhBz8FBz7ZBz2HBzpdAADgBzrDAAGEBz1BBz0VBzvfAACcBzxXAAA6BzzpAAGiAAAMAABQAAACBz6fBz5pAAEIAAAMAABwAADGB0UDB0JBB0IZB0FHB0CdAADgB0EpAAFyAAAMB0HfAADEAABwAADGB0TdB0MHAADgB0SfB0RVB0QpAAGwAAAMAABQAABwAAAYB0gBB0fdB0YHAADgB0efB0dVB0cpAAGwAAAMAABQAABwAABYAAACAACkB1SfB1RhB0wFB0vHB0uZB0rDB0qpAAIuAAAMB0tBAACcAAACAADGAAAqB1CDB05BB04HB03pB02ZAAFyAADGAAAMAAAqB1BHB1AdB0_VB0-lAACgAAC0AABQAAAYAAAqB1QBB1PdB1OVB1NZB1MXB1LlB1KHAACgAAAqAACmAAD4AADGAABQAABYAAACAACkAADWAAAGC0ANCWxLCFEJB7PTB3MnB1bbAAAGB2NRB1efAADWB1ghAACkB2CFB1xDB1kBAAACB1mdAABYB1oVAABQB1qZAADGB1sXAAD4B1ulAACmB1wHAAAqAACgB17BB10HAAAqB12dAAAYB14VAABQB16lAAC0AACgB19HAAAqB1_pAAAMB2BZAADGAAFyB2EHAAAqB2GZAADGB2KDB2JBAAACAACcB2MpAAAMAAIuB2PhAACkB21FB2eDB2TBAAACB2VdAABYB2dHB2YfAABwB2aVAABQB2cpAAAMAAGwAADgB2qBB2hdAAAYB2pHB2kfAABwB2mVAABQB2opAAAMAAGwAADgB2sZAADGB2wHB2vfAABwAADEB20dB2zpAAAMAAFyAADgB23ZAADGB29HB26fAABwB28pAAAMAAEIB3LdB3KDB3BBAAACB3DVAABQB3JfB3IXB3HpAAAMAAGiAAA6AACcAAGEAADgB5mFB4JDB3QBAAACB3uRB3THAAAqB3pfB3WhAABiB3YZAADGB3aVAABQB3cbAABSB3eXAAD4B3gpAAGMB3ijAAGIB3kdAAFoB3mlAAF4B3orAAGQAAEiB3rZAADGB3tdAAFoAAGAB3wZAADGB4IfB4FHB30hAAA-B32XAAD4B34bAABSB36pAAFmB38VAABQB3-jAAFkB4AdAAFoB4ClAAFOB4ErAAFqAAEiB4HdAAFoAAEKAABAB47RB4MHAAAqB4mfB4jBB4QhAABiB4SZAADGB4UVAABQB4WXAABgB4YbAABSB4adAAFsB4cjAAGIB4elAADeB4gpAAGMB4irAAGSAAEiB4lhAABiAACOB4oZAADGB4uBB4rXAABgB4tdAAFsAAGAB46hB4xVAABQB43XB40jAAEcB42lAACAAACgB45bAABSAAF6AACOB49ZAADGB5lfB5WHB5TBB5ChAAA-B5EXAABgB5GbAABSB5IVAABQB5KdAAFsB5MjAAFkB5OlAACsB5QpAAFmB5SrAAFuAAEiB5VhAAA-AACOB5kdB5ZBAAFsB5jhB5cVAABQB5iXB5fjAAEcB5hlAACAAADiAAA6AACOAAEKAABAB5oZAADGB6aRB59hB5sfAABiB5uHAAAqB58DB5xBAAACB5zVAABQB55XB52jAAEcB54lAACAAACgB57bAABSAAF6AAGCB6LDB6ABAAACB6CHAAAqB6KfB6FVAABQB6JXB6IlAACKAAC4AAFaAACcB6NHAAAqB6ZfB6YBB6RVAABQB6XXB6WdB6VlAACKAACmAAAeAADwAACOAAGCB7OfB6zHB6ehAAA-B6oDB6hBAAACB6nXB6kjAAFkB6mlAAGcAAC4AAFaB6yBB6xXB6wdB6tjAAFkB6vlAAGcAACmAAAeAADwAACOB7NDB62BAAACB7ChB7BdB66VAABQB7AXB69jAAEcB6_lAACAAADiAAA6AAEKB7MdB7LXB7KlB7HVAABQB7JpAAI-AAGiAAC4AAA8AACIAAGEAABAB_DHB8anB8JRB7UfAABwB72FB7lDB7YBAAACB7abAAAGB7chAACkB7edAABYB7gVAADQB7iZAAC2B7kpAAAMAAEGB7nhAACkB7pZAAC2B71BB7sdAAAYB7ubAAAGB7wVAADQB7yXAAEqB70lAAC0AACAAACuB74ZAAC2B76hAACkB8GBB79bAAAGB7_DAAACB8BVAADQB8FXB8EdAAGOAAAeAAAAB8IdAAGOAAAwB8LfAABwB8TFB8QDB8PhAACkAABiB8ShAACkAABiB8XBB8WhAACkAABiB8ZhAACkAABiB9-FB9LDB9AhB81RB8gBAAACB8ifAAA-B8kZAAC2B8mVAADQB8obAABkB8qXAAEAB8spAAEgB8ujAAEcB8wdAAEaB8ylAAFWB80rAAEeAAEiB83fAAA-B8_ZB86BAAACB88VAAEsB8-pAAAIAADSAABAB9KZB9DRAAC2B9JfB9GpAAAIB9IVAAEsAADAAABiAABGB9xhB9mRB9jBB9QfAAA-B9SZAAC2B9UVAADQB9WXAAEqB9YbAABkB9adAAEkB9cjAAEcB9elAAC4B9gpAAEgB9irAAEmAAEiB9lZAAC2AACuB9ofAAA-B9wBB9vZB9sVAAEsB9upAAAIAADSAABAAADcB99ZB90RAAC2B98fB97BB94pAAAIB96VAAEsAADAAACOAABiAABGB-kBB-XhB-CDAAACB-MZB-FRAAC2B-HfAAA-B-JVAAEsB-LpAAAIAADSB-OfAAA-B-WRB-RVAADQB-VXB-UlAAIEAACmAADwAABAB-jZB-aRAAC2B-ifB-dpAAAIB-fDAAACB-hVAAEsAADAAABiAABGB--hB-xZB-oRAAC2B-qfAAA-B-sVAAEsB-wDB-vpAAAIAADSAADcB-9DB-0fAAA-B-8RB-3VAADQB-7lB-6XAAIEAABeAADYAABAAACuB_CZB_BbAAAEAABoAABGCB7hCAuFB_rDB_InAACkB_KBAAACB_gRB_dfB_OVAAEyB_QdAAE2B_SXAAEEB_UpAAEgB_WbAAE0B_YjAAEcB_arAAEeB_clAAFWAAEiB_flAAFWAACgB_kZB_jdAAAeAAFUB_qfB_pdB_olAAFWAADiAAEKAABAB_tnAACkCATRCAEBCABfB_yVAAEyB_0XAACWB_2bAAE0B_4pAAEgB_6dAAE4B_8jAAEcB_-lAAC4CAArAAEmAAEiCADlAAC4AACgCAOfCANZCAIpAAAICAKVAAEsCAMbAAAEAAAmAACuCASZCARbAAAEAAAmAACuCAjBCAefCAddCAYZAAAWCAcXCAblAAC4AADiAAA8AAFUCAidCAhZAAAWAABAAAFUCAtfCAsZCArdCAqXCApbAAAEAAAmAAA8AAFIAACuAADcCAwnAACkCBQBCAzDAAACCBJRCBIfCBBZCA4VAAEsCA6pAAAICA8bAAAECBAXCA_lAACKAACmAAG-CBDVAAEyCBHXCBGlAACKAACmAADwAAGCCBPZCBOfCBNbAAAEAAHeAAGCAAGECB6RCBpfCBgZCBVVAAEsCBXbAAAECBfDCBapAAAICBeXCBdlAACKAAEQAABeAAAmCBoDCBjVAAEyCBnlCBmXAACKAABeAADYAACuCB5DCB4bCBtZAAAECB3dCB2lCBxVAAIKCB1XCB0jAAEcAAIoAABeAACgAAAwAAH4AAGCAAESCEBnCDAFCCRDCCAdAABYCCQRCCPfCCEVAADUCCGZAABACCIBAAACCCKXAAHwCCMbAAAGCCOlAACmAACAAAHWAAFUCCxRCCifCCVZAABACCXVAADUCChBCCadAAAYCCcbAAAGCCelAAC0CCgpAAAMAAEGAACuCCmBCCldAAAYAAHWCCwZCCvXCCudCCrjAAFQCCtVAAEsAAE8AAHWAABOAACuCC_fCC-dCC1BAAAYCC9ZCC8XCC5jAAFQCC7VAAEsAAE8AAA8AACuAAFUAABiCD2BCDlRCDQfCDFZAABACDHVAADUCDJDAAACCDLbAAAGCDPXCDOdAAH-AAAeAAAACDcZCDTbAAAECDbdCDaXCDXjAAFQCDZVAAEsAAE8AABOAAHKCDeDAAACCDkXCDjdCDipAAAMAAEGAAAeAABOCDzZCDyfCDpbAAAECDxdCDwXCDtjAAFQCDvVAAEsAAE8AAA8AADgAABiCD1DAAACAAGECEARCD_fCD6ZAABACD8VAADUCD-dAAH-AAAwAACcAAESCEjFCEiZCEPDCEGdAAAeCEOfCEJVAAEsCENRCEMpAAAIAADAAAFUAAGACEbfCEWRCETVAAEsCEVpAAAIAADACEaBCEZdAAAWAAFUAACOCEhRCEgdCEfBAAAWAACOAAGAAABiAABGCE5BCE0fCEzZCEuRCEpVAAEsCErDAAACCEtpAAAIAADACEwDAAACCEybAAAEAABoAABGCE4RCE3DAAACAAGCAABiCFDfCFCZCFBRCE-VAAEsCFAbAAAEAABoAAESAABGAACcCPEHCIdRCGcnCFJfAABwCFLbAAAGCGZTCFoDCFlFCFQBAAAkCFSVAADQCFUdAABYCFihCFXZAABGCFZlAACmCFbpAAAMCFdrAAFwCFfXAAEACFhjAAHOAAEiCFkrAAFwAAFCCFnBAAAkAABsCFqZAAC2CFsVAADQCGOFCGBBCF8hCFxdAACICFzlAAC4CF1pAAAMCF3XAABgCF5jAAHOCF7rAAEmAAEiCF-dAAFsCGAlAADaAAB2CGJhCGEpAAAMCGIXCGHlAACAAAIqAAC8CGNlCGMpAAAMAAFyAAB2CGYXCGThCGSdAAGOAAAeCGXBCGWdAAGOAAAeAABsAAAACGbdAAGOAADkCH4TCHBDCG-FCGhBAAAkCGjZAAC2CG3hCGmfAABiCGoVAADQCGqbAABkCGsXAAEACGupAAHQCGwjAAHOCGydAAEaCG0lAAI0CG2rAAIyAAEiCG5VAADQCG7bAABkCG9XAAEAAAHECHABAAAkAABsCHrhCHEZAAC2CHiFCHHfAABiCHZBCHKVAADQCHMbAABkCHOXAABgCHQdAAFsCHSjAAHOCHUlAAC4CHWpAAHQCHYrAAEmAAEiCHbVAADQCHdbAABkCHhXCHglAACAAAHCAAC8CHkVAADQCHmbAABkCHqXCHplAACAAAB6AAAACH3FCH2BCHvZAAC2CHxVAADQCHzbAABkCH1XAABgAAHEAACOAAHICH6ZAAC2CIMFCIBDCIAhCH_dAAEaAAEMAABGCILhCIKBCIJdCIGfAAE4CIIlAAC4AAD8AAEMAACuAABGCIcBCIbDCIahCIRfAACeCIZdCIUVAADQCIYlCIXXAAHsAAAsAAD8AAEMAABGAAGWAABsCMLfCLSTCIhnAABwCKpFCJUDCIrBCImhAACeCIoZAACuCIqlAAFOAAB2CI_ZCIupAAAICIwXAADwCIybAAAECI0VAAEsCI2rAADoCI-hCI5dAAAeCI7jAAFkCI9lAAFOAAEiAAFCCJRhCJCXAAD2CJEVAAHYCJGbAAHUCJIpAAFmCJKjAAFkCJMdAAI2CJOlAAFOCJQrAAFqAAEiCJTlAAFOAAB2CKOhCJ5BCJoZCJZpAAAICJbVAAEsCJdbAAAECJfdAAAwCJhXAABgCJjjAAFkCJllAAC4CJnrAAEmAAEiCJqVAAHYCJsbAAHUCJuXAABgCJwdAAFsCJyjAAFkCJ0lAAC4CJ2pAAFmCJ4rAAEmAAEiCKFZCJ8pAAAICJ-VAAEsCKAbAAAECKEXCKDlAACAAAHCAAHACKHVAAHYCKJbAAHUCKNXCKMlAACAAAHCAAC8CKoBCKbZCKSpAAAICKUdAAAwCKWVAAEsCKYbAAAECKaXAABgAAHECKdXAABgCKjbCKgdAAAyCKirAAI8AAFCCKnVCKmlAAI6AAB2AAHEAACOCLDhCKuDCKtBAACeAABsCK6ZCKxpAAAICKzVAAEsCK1bAAAECK5XCK4lAACAAACmAAG-CK8VAAHYCK-bAAHUCLCXCLBlAACAAAB6AAAACLRDCLQBCLHZAACuCLJVAAIQCLLbAAIWCLPXCLOlAAFKAAB2AAHEAABsAAHICLUnAABwCL6FCLhDCLcZCLZpAAAICLbXAADwAAAsCLghCLflAAFOAAD8AABGCLxZCLuhCLlpAAAICLnbAAAECLtBCLsdCLrrAAEmAAE6AADkAAAmCLwbAAAEAABoCL5hCL4BCL3dCL2lAAC4AAD8AAEMAACuAABGCMKBCMFZCMChCL_DAACeCMBbAAAEAAHcCMEbAAAEAABoCMJDCMIhAACeAABGAAGWAABsCOBTCNWnCMvhCMmBCMRDAACOCMbFCMUVAAC-CMWZAABGCMYbAAAGCMapAAAMAAEICMdZAABGCMfVAAC-CMhbAAAGCMlXCMkpAAAMAAEIAAAACMoVAAC-CMqZAABGCMuFCMtpAAAMAAEIAABsCM_FCM0DCMzdAABYAAHGCM4BCM3dAAFsAAHGCM-ZCM7pAAAICM9VAAEsAAGwAADECNVBCNIDCNDbAAAGCNFVAAIQCNHpAAAMAAGwCNOZCNLpAAAICNNVAAEsAAGwCNUXCNTdCNSpAAAMAAEIAAAeAABEAABsCNuFCNtZCNgDCNbBAACuCNdVAAEsCNfpAAAIAADSCNmhCNjVAAEsCNlpAAAIAADSCNoVAAEsCNsdCNrBAAAwAACOAAHGAABACN6hCN5ZCN0DCNzBAACuAABsCN2VAAEsCN4pAAAIAADSAABACOABCN_DCN-ZAACuAABAAAHIAABsCOrnCOcFCOHDCOGdAABYAAFACObhCOWZCOLbAAAECOVdCOUXCOPBAACICORVAAEsCOTjAAFQAAEwAAAsAADkCOadCOZBAACIAACuAAEMAABiCOqBCOphCOmZCOhpAAAICOjbAAAECOlVAAEsAAGwCOoDAACOAAGWAABiAABsCPDhCO2FCO1ZCOyDCOxdAAAeAAFACO0bAAAEAABmAABACPCBCPBZCO-DCO7pAAAICO9VAAEsAADSCPAbAAAEAABmAABAAABsAABiCUYTCSfFCQ8DCPjBCPWhCPLnAACOCPNZAACuCPTRCPQfAABiCPSlAAC4AACgCPVdAAFsAAEKCPYdAAFsCPiRCPhfCPcnAADcCPeVAAIQCPgrAAGSAAFCAAA-AAFUCQDnCP0hCPnZAABGCPpVAAC-CPxRCPsfAABiCPubAAAGCPwlAACmAACgCPzdAABYAAEKCQARCP_fCP4VAADUCP6ZAABACP8dAABYCP-lAACmAAB2AAA-CQCdAABYAAFUCQVZCQGXAADwCQURCQRfCQKpAAAICQMVAAEsCQObAAAECQQhAABiAAHECQTrAADoAAF0AAA8CQxRCQkfCQZhAABiCQjlCQcVAAIwCQeXAACKCQibCQhrAAI4AAFCAAHEAAB2CQwlCQvrCQoVAAIwCQqbAAI4CQuXCQthAACAAAA-AAF6AAF0AACgCQ7fCQ6dCQ5hCQ4XCQ3lAACAAADiAAA8AACEAAEKAABACRyhCRXBCROnCRBVAAC-CRLRCREfAABiCRGZAABGCRIbAAAGCRKlAAC4AACgCRNdAACIAAFUCRURCRRfAABiCRTdAAFsAAGACRWdAAFsAAFUCRnnCRaZAABGCRmRCRdfAABiCRfVAAC-CRhbAAAGCRllCRkXAACAAAC8AACgAACoCRrRCRqfAABiAACMCRxfCRwZCRvbAAAEAAB-AACoAACMCSORCSNfCSInCR3VAADUCR_BCR6bAAAGCR8ZAABACR-lAADeAAB2CSBZAABACSDbAAAGCSHlCSGXAACKAAC8AAB2CSMBCSLlAADeAAB2AACOAAA-CSefCSTBCSSdAAFsAAFUCSdZCScnCSXVAAEsCSbXCSapAAAIAAICAAA6AACOAACoAAA-CThhCS4nCSjZAABGCSzRCSmfAABiCSqDCSpBAACOAABsCSsVAAC-CSubAAAGCSylCSxXAACAAAAAAAB6CS3DCS2BAACOAABsAAGECTWDCTVBCTIRCS9fAABiCS_ZAACuCTBVAAIQCTDbAAIWCTHXCTGlAACAAACgAAF6CTKZAACuCTUfCTTdCTOVAAIQCTSXCTRlAACAAADiAAA6AAEKAABAAABsCTaRCTZfAABiAAGCCTgZCTffCTebAAAEAAHeAAGCAAGECUXBCT8DCTzRCTyfCTnnAADcCTpZAACuCTrVAAIQCTtbAAIWCTxXCTwlAACKAAB2AAHEAAA-CT7fCT2ZAACuCT6nCT5dAAFIAAEKAACEAAA-CUWnCULRCUKfCUBZAABACUDVAADUCUFbAAAGCUJXCUIlAACKAAB2AAAAAAA-CUVZCUUfCUPVAAEsCUTXCUSpAAAIAAICAAA6AAA-AAGEAAHIAABsCWwRCVlfCUknCUdZAABACUhFCUgdAAH-AAEMCUjdAAH-AAEMCVMFCU9ZCUyDCUthCUqBAADECUsXAADwAAAsCUvVAAEsCUxbAAAEAABoCU6hCU3BCU2XAACWAAAsCU5bAAAEAAAmCU8bAAAEAABoCVLhCVCBCVBdAAE4AAEMCVKDCVJdCVIlCVHXAACKAAAsAAD8AAEMAACuAABGCVkBCVXZCVUhCVRDAADECVTbAAAEAAHcCVWbAAAEAABoCVjDCVihCVhdCVcVAAG6CVglCVfXAACKAAAsAAD8AAEMAABGAAGWAABsCWvhCWOFCVxDCVsnCVrdAABYAAFACVwZCVvdAAAeAAFAAACYCWFnCWAZCV1bAAAECV_dCV-XCV5BAACICV7jAAFQCV9VAAEsAAFiAAAsAADkCWEdCWDBAACIAACuAAEMCWNBCWMZCWLdCWKlAAC4AACgAAFAAACYAACMCWuBCWfDCWSnAACOCWeZCWVpAAAICWddCWcXCWZjAAFQCWbVAAEsAAFiAAAsAAFAAACYCWtZCWsnCWjbAAAECWrdCWqXCWnjAAFQCWpVAAEsAAFiAAAsAADkAAGCAAGWAABsAAA-AAAqCqbJChAHCaFTCXKhCW3RAAAqCW5fAAA-CXDnCW8ZAABGCW-VAABQCXAbAABSCXCpAAEgAAEICXJZCXGpAAEGCXIVAABQAADSAABACYOBCXrFCXoZCXPRAAAqCXRDAACuCXbfCXUbAABKCXWXAABgCXYdAAAwCXanAACYAAAaCXddAAAwCXnnCXgVAABQCXibAABKCXkXAABgCXmlAADYAACKAAAaCXqXAABgAACSCYNDCX2nCXvfAACMCXxZAACuCXzRAAAqCX1pAAHqAAEICX4ZAACuCX6RAAAqCYMfCYLXCYKdCX_jAAFkCYBpAAFmCYJrCYEVAABQCYGbAABSCYIlAAGcAAGYAAAgAAAaAACSAABAAAAiCZAZCYRRAAAqCYffCYUnAACYCYeFCYdDCYYpAAFmCYaXAADwCYcVAABQAAASAACOAAGeCY3FCYwDCYtnCYkVAABQCYmdAAAeCYoXAADwCYqbAABKCYslAACmAACKCYvdAAAeAAAaCY2nCYzVAABQCY1pAAGgAAGwAACOCY_nCY-DCY7VAABQCY9pAAGgAAGwAAAiAAGeCZCRAAAqCZyfCZdnCZUDCZTXCZSdCZJjAAE-CZLFAABYCZNVAABQCZPbAABICZRlAAGcAAC4AAA4AACSCZcFCZbXCZYjAAFkCZapAAFmAAFyAACSAAAiCZxFCZwXCZvdCZijAAFkCZuDCZlpAAFmCZtrCZoVAABQCZqbAABSCZslAAGcAAGYAAAgAACOAAAaAACSAAGeCaEDCaDnCZ8FCZ3VAABQCZ7pCZ6dAABYAAA4AAEICaCXCaBdCaApAAI-AAEIAAA4AACSAABAAADECc_BCbihCaJfAAA-CazRCagFCaXZCaOnAACECaQXAAEqCaSbAABCCaUVAADQCaWpAAEgAAASCadnCaabAABcCacXAAEqAACSCafXAAEqAACSCayDCajZAACoCalnAACOCanVAADQCaxXCawdCavrCasbAABkCaulAAIEAAGYAAAgAAAaAACSAAAiCbFnCbCFCa3DAACOCa9XCa6VAAAOCa8jAABqAAEwCbBZCbAlAAC4AACKAACSCbEDAACOAAAiCbhZCbUFCbTdCbKDAAAeCbQVCbNlAAC4CbPXAAAOAACKCbSpAAEgAADSAAAaCbgDCbXpAAEgCbfVCbedCbbXAAIOCbdbAAIGAABmAAAaAADSAAAiAABACcWnCb9fCbuRCbnZAABACbrFCbqXAAEqAACSCbtDAACMAAAiCbwDAACMCb8FCb3XCb0VAAAOCb2jAABqAAE8Cb7ZCb6lAACsAACAAACSAAAiCcVRCcKZCcBDAACoCcJFCcEbAABCCcGXAAEqCcIlAACqAACAAAAiCcOFCcNXAAEqAACSCcUDCcRbAABaCcTpAAHqAAEGAAAiAABiCc-ZCcfRCccFCcbbAABCAABoCceDAACoAAAiCc9fCc0FCcrDCckXAADwCcmpAAFmCcqVCcpbAAIGAABoAAASCctjAAFkCczVCcwXAAAOCcylAACsAACAAAE8Cc8DCc3pAAFmCc7VCc6bAAIGAABoAADAAAAiAABiAABGCe_hCeQFCdrnCdEfAAA-CdeDCdTZCdIRAACECdOVCdLlAACmCdNXAADwAACKCdQdAAAeCdSjAAEcAAEwCdbRCdWVAADQCdYbAABcCdalAACmAAGYCddpAAEgAAEICdiRCdhZAACEAACuCdqZCdplCdmVAAIKCdojAAEcAAEwAAIeAACuCeHRCduVAADQCd6ZCd3DCdyfAAA-Cd0XAADwCd2pAAEgAAASCd5bAABCAAAmCeGXCeFdCd-fAAA-CeAbAABkCeEDCeDlAAIEAAGYAAAmAAAaAACSCeJfAAA-CePDCeOZCeNdAAAeAAAaAABAAADcCe-ZCehRCeUnAACECeWVAADQCegDCeZbAABCCefXCeedCedlAAIEAAEQAAAaAABeAAAiCejfAAA-CeznCeylCenVAAIKCexDCewXCerbAABcCevdCeujAAEcAAEwAAAyAABeAAAiAADeCe9DCe8dCe5VCe4lAAIKAADeCe7pAAEgAADSAAAaAAAiAABWCghFCgCDCfvnCfaZCfLfCfGRAABACfIXAADwCfKlAACmAACACfZRCfObAABCCfQdAAAeCfSrAADoCfUVAADQCfWXAADwCfYlAACmAACAAABiCfmfCfhRCfeVAADQCfgXAAHwAACSCflXCfkdAABYAAA4AACSCfuRCfpVAADQCftXCfsdAABYAAA4AACSAABiCgBZCf2RCfzVAADQCf1bAABCAABoCgAfCf5XAADwCf7pAAFmCf_VCf-dAAAeAAAaAAASAABiAABGCggnCgRfCgQZCgHRAABACgPXCgOdCgLjAAE-CgNVAAFEAAE8AAISAAAoAACuCgfRCgeZCgVbAABCCgdXCgYVAADQCgcdCgbjAAGGAAE8AAISAAAoAACuAABiAACOCg_nCg-ZCgvfCgmRAABACguXCgtdCgqjAAE-CgsVAAFEAAE8AAFsAABgCg9RCgybAABCCg8DCg1VAADQCg7XCg6dCg5jAAGGAAE8AAAyAABeAAAiAABiAABWAAGeCnyRClNfCiiTChFhAABiChhnChIZAABAChUFChNBChMXAABgAACSChRDChQXAAHwAACSChTpAAGMAAFyChgDChXBAADcChZVAABQChfXChcbAABSChelAACKAAC4AACSAAAiCiHFChqBChnZChmdAAAwAAAaChpXAABgAACSCh0ZChtpAAEIChzDChwXAADwChyVAABQAAASAACOCh2pAAGMCiGXCiFDCh6jAAGICiEdCiDrCh-VAABQCiAbAABSCiClAACKAAGYAAAgAAAaAACOAACSCihDCiOZCiLpAAEICiNBAACuAAGeCigXCifdCiSjAAGICiUpAAGMCierCiXlAACKCidBCiaVAABQCicbAABSAAGYAAC4AAAgAAAaAACSAAAiCjKnCilZAABACjBFCi0hCirBCiqdAACIAAA4CizDCiuVAAEyCiwbAABcCiyXAAHwAACSAACuCi4DCi3XAAHwAACSCjABCi_XCi8VAAAOCi-dAAH-AAA4AACSAACuCjJBCjIDCjFhAACOCjHpAAHqAAEGAAAiAABWCkchCjrBCjaFCjXZCjQDAADECjSVAAEyCjUXAACWCjWpAAEIAAASCjZXAACWAACSCjqDCjdZAADECjfVAAEyCjpXCjodCjnrCjkbAAE0CjmlAACKAAGYAAAgAAAaAACSAAAiCkNFCkAZCj1DCjwVAAEyCjypAAEICj0XAADwAAASCj3pAAEICj_XCj-dCj7VAAEyCj9bAAE0AAAmAAAaAAAoCkCVAAEyCkMXCkLdCkGbAAE0CkKDCkJlAACKAAGYAAAmAAAaAACSCkbDCkaZCkRVAAEyCkZXCkUbAAE0CkYdCkXlAACKAAEQAAAaAABeAABWAAAiCk6BCk5ZCk2VCkrFCkiXAAAOCkkpAAEICkqbCknDAAIGCkpdAAAuAAAaAABoCk1DCkupAAEICkyXCkxdAAIOAAAaCk0bAAIGAABoAAAiCk4pAAEIAADAAABGClMFClLDClKZClFVClAXAADwClCpAAEIClEdAAAeAAAaClHXAADwClJpAAEIAAASAABGAACOAAGeCmJTCmInClpZClShAABGCliBClfFClWDAACuClYbAABKClaXAABgClcdAAAwClelAADYAACgClhDAACuAAAiCloDClnFClmrAADoAAF0AACcAACeCl5FClwBCltbAABSClvXAABgAACSCl0hClzpAAEgAAF-Cl4DCl3rAAFwAABUAACeCmHDCmAhCl9bAABSCl_pAAEgAAF-CmGBCmDbAAAmCmFpAAHqAAF-AACcAAAiAABwCm7hCm6nCmjFCmSBCmPDAACOCmRlAAC4AACgCmaDCmXZCmWrAADoAAF0CmZrAAFwAABUCmiZCmhlCmeVAAIKCmgjAAEcAAIkAACgAACuCm5DCmmBAACOCm4ZCmvVCmqbAABcCmudCmtlAAIKAACgAAAyCm3XCmybAABcCm2dCm1jAAEcAAIoAAAyAABeAABWAAAiAABwCnjBCninCnXDCnOZCnDFCnCXAADwAABOCnNXCnGbAABaCnMdCnJVAAIOCnLjAAIMAAE8AAHKAABOCnWXCnVdCnSFAABYCnUpAAHqAAEGAAA4AABOCnhFCngXCnfdCncVAAAOCnejAABqAAE8AAHWAABOAAAiAABwCnxFCnwDCnvnCnqZCnpXAADwAABOCnuXCntdAABYAAA4AABOAABwAACeAACcCpYnCodTCocZCn3hAABGCoJDCn6BAACuCn-FCn9dAAAeAAFUCoIfCoBbAABKCoHdCoEpAAGgCoGVAABQAAGiAADgAACcCobFCoOBCoNdAAAwAAFUCoafCoZXCoSbAABKCoYdCoVpAAGgCoXVAABQAAGoAADgAAA8AACeAAAiAAC2CpDFCouhConBComZCojDAACOColXAAFaAAA8AAC2CotDCosZCordAAAeAAFUAAC2AAAkCo0DCozZCoyXAADwAAA8AAC2CpCBCpBXCpAdCo_fCo-ZCo7VAAAOCo9jAABqAAE8AAC2AABiAAFUAAA8AAAkCpXDCpWBCpHhAACOCpVZCpUfCpTXCpMbAABaCpSdCpPVAAIOCpRjAAIMAAE8AADgAAA8AABiAAC2AAESAAAiCqafCqZdCpsTCprZCpkFCpfBAAAwCphpAAGgCpjVAABQAADOCpqDCpnpAAGgCppVAABQAADOAAAiAAC2CqGFCp7hCp6ZCpxDAAAeCp5BCp4XCp1VAAAOCp3bAAAuAABuAAA8AAAkAAC2CqFZCp-DAAAeCqEBCqDXCqCbAAAuAABoAAA8AAAkAABGCqYDCqXBCqWZCqRhCqQXCqNpAAEgCqPVAAIOAADOAAA8CqVXCqUbAAIGAABoAAA8AAC2AAESAAAiAAAaAABwCw9TCvEHCthhCrinCqzBCqwFCqjZAABGCqtfCqmRAABiCqobAABICqqVAAHYCqsdAACIAAA4CqvdAACIAAA4CqyDAACOAAAiCq1ZAABGCrFfCq4RAABiCq6bAABICq8VAAHYCrEDCrDFCrCXCrBlAACAAAGYAACSAABsAAACCrhFCrQRCrJVAADQCrLbAABkCrPDCrOlAACmAAGYAAACCrYVCrXDCrWXCrVdAABYAAA4AACSAAACCrgXCrfDCrclAACACrebAABoAAGYAAACAACSAABsCswFCr5BCruZCrrRCrofAABiCrqdAAAwAAAaCrtdAAAwAAAaCr0RCrxfAABiCrzXAABgAACSCr4fCr3XAABgAACSAABACsRRCsGZCr9fAABiCsFDCsAXAADwCsCpAAEGCsEVAADQAAASAAACCsIVAADQCsQXCsLfAABiCsNbAABkCsPlAACAAAGYAACSCslfCscZCsbDCsWpAAEGCsYXAADwCsaVAAHYAAASAAACCseVAAHYCskXCshbAAHUCsjlAACAAAGYAACSCsvZCssVCsrDCsqdAAAeAAAaAAACCsupAAEGAADSAABACtgDCtJRCs4ZCs1fAABiCs3BAACuAABsCs6fAABiCtIBCtHXCtGdCtFrCtAVAADQCtCbAABkCtElAACAAAGYAAAgAAAaAACSAABsCtbfCtaBCtNZAACuCtZXCtYdCtXrCtSVAAHYCtUbAAHUCtWlAACAAAGYAAAgAAAaAACSAABsCtfZCteBAACuAABsAABAAAAiCudBCucnCuDFCtqDCtnZAACuCtpdAABYAAA4Ct8fCt1RCtubAABICtwZAABACtyVAADQCt0XAABgAACSCt3dAAFsCt7ZCt6lAADYAAB2AAA4CuAZCt_lAADYAAB2CuCXAABgAACSCubDCuORCuHfAADcCuJZAACuCuLbAAAmCuNdAAFIAAA4CuUfCuRZAACuCuTdAAFIAAA4CuWZAACuCuaXCuZdAAFIAAA4AABEAAAiAACkCvDFCvCDCvBnCuuZCunfCukRAABACumrAADoAAFCCurRCuqrAADoAAFCCutXAADwAABECu4fCu1RCuyVAADQCu0XAAHwAACSCu3rAAFwAABUCu8RCu7rAAFwAABUCvAXCu_dAABYAAA4AABEAACkAAACAABsCwSnCv1FCvaBCvNhCvKZAABGCvMdAACIAAA4CvVRCvUfCvRZAABACvTdAAFsAAA4AAA-CvZZCvYdAAAwAAFUAAC2CvmhCvdZAABGCvlRCvgfAABiCvkDCvjlAACmAACgAAACAAC2Cv0DCvvRCvufCvrZAABACvtXAAHwAACSAAA-CvzZCvyXAADwAAA8AAC2AAACCwHRCv-fCv5hAABiCv9DCv8BAADcAABsAAAiCwGhCwBZAABGCwFDCwEBAACOAABsAAAiAAA-CwRDCwMhCwLZAABGAAC2CwQBCwPZAACuAAC2AABsAAAiCwmRCwdFCwcfCwZBCwYhAABiAACkCwbhAABiAACkAABwCwlDCwkBCwjfCwihAABiAACkAABwAABsAAAiCwyFCwxZCwwdCwrBAAAwCwvhCwuDAAAeAAACAACkAAAaAAC2Cw8DCw7dCw6hCw5ZCw4BAACuAABsAAC2AACkAAAaAAAiCzBnCyQFCyPZCxsRCxDfAABACxPDCxIhCxHdAAAeAAFACxOHCxLbAABCCxNdAAAeAADkAAA-CxlHCxkBCxXhCxUbAABCCxWdAACIAADkCxZbAABCCxjdCxiXCxhrCxeVAADQCxgjAAGGAAE8AAE6AAAsAADkAAACCxrhCxqBCxpXAAFaAAAsAAACAAA-CyOHCx3DCxyfCxxdAAAeAAFACx2hCx1dAAAeAAFAAABiCyHfCyGBCx9hCx8dAACIAAFACyFXCyEdCyBjAAE-CyDVAAFEAAE8AAFAAAAsAAACCyNhCyMBCyLXAAFaAAAsAAACAABiAAAqAADGCzABCy_DCysRCyXfCyWZAABAAADGCyrZCyoHCybbAABCCydhAACOCyndCymXCylrCyiVAADQCykjAAGGAAE8AAE6AAAsAADkCyqhAACOAAA-AADGCy-HCy7fCy6ZCyxhAACOCy5XCy4dCy1jAAE-Cy3VAAFEAAE8AAFAAAAsAADGCy9hAACOAABiAAAqAAAiAABsCzlFCzkZCzTRCzShCzRdCzMfCzJBAAE4CzLDAAAeAAACCzQHCzPbAABCAACiAABwAAAaAACkCzjfCziHCzhhCzaDCzZdAAAeAAAaCzgBCzfdCzerAAEmAAAgAAAaAAACAACkAAAqAADWAADGCz_BCz-DCz1HCz0ZCzzhCzuRCztbAABCAACiCzyfCzxbAAF8AACiAADWAACkAADGCz9RCz8fCz7ZCz6hAADEAACkAADGAABwAAAqAAAiAABsDLmTDELLC8IHC2hJC1eFC0nBC0IDAAACC0WnC0LRAAAqC0NlAAC0C0PdAAAYC0RfAABwC0VVC0UXAABeAACKAADmC0YRAAAqC0kfC0blAACsC0ddAAFsC0jpC0iVC0hjAAFiAAEoAADmAAB0C0mdAAFsAAH-C1LDC0qRAAAqC08fC0tnAABwC0vXAAD4C0xdAAFoC0zlAAFOC07pC02ZAADGC06VC05jAAFiAAByAAAQAAB0C1InC0_dAABYC1BhAACkC1DXAAD4C1HVC1GbAACiAADsAAAQC1KZAADGAABAC1VnC1ORAAAqC1QhAACkC1SfAABwC1UZAADGAADEC1XRAAAqC1bfC1ahAAA-AACOC1dZAADGAABAC1ynC1hRAAAqC1jhAACkC1rBC1mDAAACC1oZAADGC1qbAACiAAIsC1tfAABwC1xpC1wVAADKAAG0AAGmC2UDC11BAAACC2DhC14RAAAqC16fAAA-C1-pC19ZAADGAABAC2CVC2BZAADGAABAAADSC2FRAAAqC2NfC2MlC2JXAAGcC2LZAADGAAFaAAC4C2TVC2SdC2RZAADGAABAAACIAAG0C2WZAADGC2gpC2fXC2elC2bRAAAqC2dfAAGcAABAAACmAADwAAGUC5NhC4oFC3RBC2uDC2nnAACOC2pRAAAkC2rfAACeC2tZAACuAABAC24nC2xlAAC4C2zdAACIC21XAABgC23bAABoAADsC26lAAC4C28dAAFsC3QpC3HRC3AfAABiC3CXAABgC3GVC3FjAAE8AAByAAAQC3PfC3KXAABgC3OVC3NjAAE8AAByAAAQAAH-AAB0C4PDC3oRC3bnC3WfAABiC3YdAABYC3abAABoAADsC3dXAAEAC3fZAAC2C3hdAAEaC3jlAAI0C3nVC3mjAAE8AAByAAAQC34fC3rnAABwC3tXAAD2C3vlAAFOC33pC3yZAAEGC32VC31jAAE8AAByAAAQAAEOC4EnC37ZAABGC4BVC3-lAACmC4ApAADAAAEIC4DlAACmAADmC4OZC4LVC4IXAADwC4KdAAAeAAH-C4NpAAEGAADSAABAC4VnC4SZAABGC4UbAABoAAIGC4npC4YZAAEGC4mbC4hVC4cjAAE8C4gXC4flAACAAAEoAAByC4lXC4klAACAAADmAAAQAABaAAHqC4ynC4rZAABGC4vDC4uBAACOAABsC4xbAABoAAIsC5CDC5BBC42RAAAkC44fAACeC48pC47ZAACuAABAC5AVC4_ZAACuAABAAADSAABsC5GZC5FpAAEGAAHaC5MXC5LpC5KlAACAAACmAAGUAADwC63FC50DC5jRC5YnC5TdAABYC5VfAABwC5XlAACmAAB2C5aXAAEAC5ibC5hlC5eBAAAkC5grAAEWAAFCAAB2AABcC5nfC5mlAAFOAAB2C5rnC5qdAABYAAHGC5zVC5ybC5xZC5wXAAAAAABEAABAAABcAAEyC6UBC6TlC6ARC55nAADaC57XAABgC5_bC5-VAAI6AAAQAABcC6QfC6LbC6EdAAAyC6KpC6HVAAI6C6JXAABgAAAQAAB0C6NXAABgC6PdAAFsAADsC6SVAAI6AAEyAAB2C62nC6jRC6YfAABwC6ipC6bVAADOC6hlC6ebAABuC6gZAAC2AAIGAAB2AAEgC6lfAABwC61VC60pC6zXC6ybC6xjC6wdC6vlC6urAAEiAAFCAAB2AAHGAAEcAAE0AABEAAEgAAEyAACOC8HBC7cDC67RAAAkC7LfC7KlC6_nAABwC7BXAAFKC7JbC7IjC7HpC7GVAAIkAAAQAAEgAAByAABcAAB2C7bVC7QnC7PdAAFIAAHGC7abC7ZpC7YXC7XdC7WZAACuAABAAAHGAABEAAEgAABcAAEyC8GnC7jRC7gZAAC2C7ibAABuAAIsC7lfAABwC8FVC72ZC71XC70dC7zjC7ypC7xbC7wlC7vrAAEiAAFCAAB2AAE0AAEgAAEcAAHGAABEC8EpC8DXC8CbC8BdC8ArC7_jC7-lAAEiAAB2AAEcAADoAAAeAAE0AABEAAEIAAEyAAHIAABsDASRC-PfC82nC8jFC8UBC8PhAABiC8RJAADWC8TlAADeAAB2C8WJAADWC8YhAABiC8ilC8bDAACmC8hpC8eVAADSC8gXAACKAAAQAAEgAAB2C8lhAABiC8nJAADWC81BC8qDAADcC8sZAABAC80pC8vVAADSC8zlC8yXAACKAAAQAAB2AAEgAABsC9oFC9JBC86hAABiC9GJC89DAAACC8_lAADeC9BdAAFsC9FpC9EVAAGwAADmAAB0C9IlAADeAAB2C9dJC9WDC9NXAAD4C9PdAAFoC9VpC9SZAADGC9UVAAGwAAAQAAB0C9apC9ZhAABiAACOC9chAABiAACOC9fhAABiC9npC9iVAAGwC9mlC9lXAACKAAAQAAB2AAEgC-CDC9rhAABiC93BC9uJAAACC92lC91pC9yXAACKC90VAAGwAAAQAAEgAAB2C-BJC-ApC97VAAGwC9_lC9-XAACKAAAQAAC4AAGmAABsC-EhAABiC-OJC-HZAADGC-NpC-MXC-LlAACKAACmAADwAAGUAAHIC_lFC_AnC-fBC-YhC-VDAACOC-XlAAC4AACgC-eJC-bdAAAYC-dlAAC0AACgAAA-C-xJC-mDC-jdAABYC-lrAAFwAAF0C-ohAACkC-wpC-rVAADKC-tbAACiC-vZAADGAAF8AAFmC-_hC--lC-1DAACmC-9pC-4ZAABGC-6XAACAC-8VAADAAAAQAAFmAACgAAA-C_EBC_DdAAFsAAGAC_WJC_JDC_IdAAFoAAGAC_VpC_UjC_ThC_OVAAE8C_SXC_RlAACAAACgAAAQAACOAAFkAAFmC_khC_jDC_cXC_blAACAAACgC_idC_hjC_gVAAE8AAAQAAByAAGAAACMAAA-DABnC_0hC_pZAABGC_vDC_sBAACOC_uJAACkAABsC_zpC_ybAABoAAIsAAFmDAAJC__BC_4DAAACC_6ZAADGC_-pC_9bAACiAAIsAAFmAACcAAA-DARDDAMhDALlDAGXAACADAKjDAJVAAE8AAAQAAByAACgDAQBDAPJAAACAAA-AACcAAGCDC-fDBhFDBgdDAXBAAFsDAtJDAaDAAFoDAsVDAhnDAehAACkDAgbAACiAABkDAjZAADGDArbDAqlDAphDAoXAACAAAA8AACOAADiAABCAADQDBFhDA6ZDAxDAAAeDAznAABGDA5VDA4bDA3pAAEGAAHqAABaAADQDBEbDBDVDA-nAABoDBClDBBXAACAAAA8AADiAADQAABCDBNDDBMVDBJZAAAeDBLnAABYAACEAADQDBfVDBenDBdZDBcXDBbjDBapDBZbDBYlDBXrAAEiAAFCAAB2AABkAAEgAAEcAAA8AACoAACOAADQAAFUDB9JDBkZAADGDB8DDB7bDBonAACiDB6XDB5lDB4dDBthAACADBvBAAACDB3pDB2VDB1jDB0rAAEiAAEmAAGkAADQAAGmAAEKAADiAAA8AABCAAGEDCZhDCMZDCLBDCCnAABGDCEDAACuDCKdDCJVDCIjAAE8AAHmAADQAABYAABsDCYDDCXdDCWXDCRlAACADCVnDCUBAACOAABsAADiAAA8AAEKAAGEDC9BDCoDDCnVDCmbDCldDCgnAAAmDCklDCjZAACuAACEAAB2AAFUAABkAADQDC8ZDC7nDC6VDC5dDC4XDC3jDC2pDC1bDC0lDCzrAAEiAAFCAAB2AABkAAEgAAEcAAA8AAFUAADQAAHIAAGEAABsDDmnDDRhDDMFDDFBDDEdAACIAAFUDDLVDDIZAABGDDKbAABoAABCAADQDDOZAABGDDQbAABoAABCDDlJDDeFDDddDDWBAAAYDDYDAABYDDcVDDbZAADGAADEAADQAAFUDDkBDDhZAADGDDjDAAACAAGEAACcAAA-DD6FDD5dDDsJDDrZAADGAABADD4hDDvBAAFsDD3bDD2VDD1ZDD0DAAAeAACMAABAAADQAABIAAA-AAFUDEKDDEFhDEEdDEDVDECZDEBpAAEGAAFmAABAAADQAAFUDEJJDEIBAAACAACcAAA-AAGCDI_nDGyZDF_FDEqBDERhAABGDETDAACuDEVlAADYDEpJDEiHDEZdAAAwDEbfAACYDEdXAABgDEhVDEgRAAAqAACKAAAQDEmRDElfAABAAACgDEodAAAwAAFUAAB2DEshAABGDFMDDE3RDEwfAABADEylAACmDE2JDE1HAAAqAACgAAB2DFHHDFEJDE7XAADwDE9dAAAeDE_lAACmDFDVDFCfAACYAACKAAAQDFGlAACmAAB2DFLVDFKdAAAeAAFUAADQDFkfDFPRAABADFjJDFSHAACYDFiVDFhdDFgXDFfjDFepDFdbDFclDFbrAAEiAAGsAAG8AABkAAGuAAGqAAA8AAFUAADQAAACDFqRDFpJDFoHAAAqAACeAAACDF-HDF9JDF8VDF7XDF6dDF5jDF4pDF3bDF2lDF1rAAEiAAGsAAG8AAG2AAGuAAGqAAG4AACaAAG6AAACAACeDGBhAABGDGxDDGEBAACuDGwJDGbfDGIRAABADGKHAACYDGaVDGZdDGYjDGXpDGWXDGVbDGUlDGTrAAEiAAEmAAC4AABkAAA8AAGmAAGkAAFUAADQDGvHDGeRAAAqDGuVDGtXDGsdDGrjDGqpDGpbDGolDGnrAAEiAAEmAAC4AAGyAAGmAAGkAAE4AACWAAG0AACcAABsAAAiDHyFDG3BDG2dAAFsAAA4DHXRDHAhDG_VDG8fAABiDG-pAADAAAAIAAEsDHMDDHLXDHEfAAHwDHGlAACmDHKHDHJJAAAqAAB2AACgAACSDHWpDHVJDHSfDHRVAADSAAEsDHUHAAAqAACeAAACAAAIDHxHDHehDHdVDHcpAADAAAAIAAEsDHmDDHlXDHkVDHjdAABYAAA4AAEsAACSDHwpDHvJDHufDHtXDHslAAGcAAG8AACSAADEAAACAAAIAAC2DI-DDIVRDIAfDH3hAABiDH5BAADcDH_JDH-VDH9pAADSAAAIAAEsAABsDIIhDIHXDIGpDIFVAADAAAEsAAAIAACSDIOBDINpDIMbAAAmAAAEAAAIDIUJDITpDISHAAAqAACcAAAIAABsDI9HDIchDIbVDIapAADAAAAIAAEsDIqBDIpXDIkJDIjpDIibAAAmAAAEAAAIDIopDInbAAAmAAAEAAAIAACSDI8JDI7XDI6pDI5VDI4bDI3jDI2rDI1dDI0lAAEiAAC4AAA4AABUAAGkAAAEAAEsAAAIAACSAABsAAC2AAAiDKdFDJQZDJFBDJEdAAAwAAAaDJJhDJIpAAEGAAAMDJPDDJOJDJNdAAAeAAAaAACkAACODJ2RDJ1XDJUBAABgDJqhDJXfAABiDJpHDJopDJnVDJcJAAAqDJmbDJldDJkrDJhjAAE8DJjlAACAAAEoAAAgAAAaAAAEAAEsAAAIAABwDJ0JDJzpDJwfDJvVAAGwAAEsDJyHAAAqAABwAAAIAACkAACSDKcHDKbpDKabDKZdDJ8BAAAyDKIhDKHVDKGXDKFrDKCjAAE8DKElAACAAAEoAAAgAACSAAEsDKYDDKXJDKWVDKVXDKUrDKTfDKQjAAFiDKSlAAGcAAEoAABAAAAgAACSAAEsAACkAACOAAAaAAAEAAAIAAC2DLlDDKmZDKjhDKipAAEGAAAMDKlBAACuAAGeDLYHDK_hDK-XDK9dDKslAACADK8pDK7VDK0JDKxRAAAqDKzfAAA-AABADK6BDK5bDK4jAAE8AAEoAAAEAABsAADmAAAIAAAaAACSDLXJDLWpDLVBDLUdDLTVDLSbDLHRAAAqDLRXDLQrDLPfDLMjAAFiDLOlAAGcAAEoAABAAAAgAACSAAAEAAEsAAAaAAGeAAAIAACkDLkRDLjfDLipDLdhAABiDLhBDLgVAAGwAAEsAAGeAAAIAABwAAC2AAAiDhwJDWfLDP8HDN9FDMenDMBDDL6RDLvBAAACDLxfAABwDLzdAABYDL1XAAEADL3hAACkDL5bAABuAADsDL8BAAACDL-fAABwDMAhAACkAABiDMTBDMORDMFdAAAYDMHfAABwDMJhAACkDMLlAAC0DMNXAAEqAACADMQhAACkDMSfAABwAABiDMZRDMWfAABwDMYZAAC2AACuDMbfAABwDMdhAACkAABiDNCDDMvRDMshDMjBAAACDMlXAAEADMndAAEaDMrpDMqVAAICAAAQAAB0DMuZAAC2AABGDM5fDMyhAAA-DM4ZDM1lAAFODM3pAAF-AAEOAABGDNBhDNAZDM9lAAFWDM_dAAAeAAH-AABAAABiDNoBDNbhDNQRDNHfAAA-DNJlAAC4DNLdAAEkDNPpDNOVAAICAADmAAB0DNSfAAA-DNUlAAC4DNaVDNZdDNYZAAAWAABAAAH-AADmDNfRDNeZAAC2AABGDNnfDNilAACsDNmpDNlZAAF-AABGAAEOAABiDN8hDN5RDNwpDNtVAAICDNvZAAC2AACuDN4lDNzXAAIEDN3jDN2VAAEYAAAQAAByAAEODN7fAAA-AADcAACODO7BDOADAAACDOYnDOJZDOERAAC2DOGfAABwDOIhAACkAABiDOXpDOQRDONVAADODOPbAABuAAIsDOWXDOTfAABwDOVhAACkAABiAADwAAGUDOuZDOtpDOcRAAC2DOefAAF-DOsVDOrdDOqXDOpbDOojDOnlDOmrAAEiAAFwAACmAAHmAABmAAHwAABYAAHuAAHaDO6pDO5XDO4hDO1RDO0lAAIEAACmDO3fAAA-AABAAABGAADwAAGUDPHnDO-hAACkDPERDPBZAAC2DPDdAAGOAAAwDPGfAABwAABiDPthDPmDDPlVDPURDPNpAAICDPTdDPSlDPRXAAIEAABgAAEOAAB0DPWfAAA-DPkbDPjpDPidDPhlDPgXDPfjDPerAAEiAAGSAAH8AABgAADeAAFsAAH6AABmAAH2DPsZDPpRAAC2DPrfAAA-AADcAACuDP7DDP6VDP5bDP4pDP3ZDP0RAAC2DP2fAAF-AABiAABGAAGmAABoAAH2AACODUQRDSPfDRUFDQbnDQMDDQDhAACkDQFdAABYDQHXAAHwDQLVDQKpAADSAAB0AAAQDQYBDQPdAAAYDQRhAACkDQXpDQUVAADSDQWlAAC0AADmAAB0DQaZAABAAACuDRDhDQoDDQfBAAACDQhXAAEEDQjdAAE2DQnpDQmVAAGwAAAQAAB0DQwBDQrlAAC4DQvpDQuVAAGwAADmAAEODQ4pDQzVAAGwDQ3XDQ2lAACKAADmAAAQDRCdDRBlDQ8XAACKDRAjDQ_VAAEwAAAQAAByAAEOAAB0DRTZDRGpAAEIDRSVDRNDDRKXAADwDRMdAAAeAAB0DRRBDRQdAAAWAAB0AACOAADAAABGDRuBDRjnDRYZAABADRaDAAACDReVDRdpAADSAAGUDRiXDRhbAABmAAIsAAAQDRlDAAACDRtpDRoZAAEIDRsXDRrlAACKAACmAADwAAHaDR0nDRzVDRydAAH-AAFsAAH2DSIDDSDhDSCVDSBbDR6pAAGwDSAdDR_lDR-XAACKAABgAAEOAAB0AAIUAAH2DSHVDSGpAAGwAAGmAAH2DSOZDSNVDSMpAAEIAAHaAAH2AACuDTHhDSsFDSTnAACkDSXDDSWlAAFWAACgDSbBDSalAAC4AACgDSrdDSqXDSplDSobDSnpDSmVDSljDSkrAAEiAAF0AAFkAAHyAAFmAAAmAACgAAH0AAFIDSyBDSvDAAACDSxnAACkAAGCDS0nAACkDTGDDTFbDTEVDTDdDTClDTBXDTApDS_jDS-rAAEiAAF0AAFkAAFmAABgAACgAAFsAAH2AABIAAGCDTtBDTenDTddDTMFAAAYDTcXDTbpDTaVDTZjDTSDAAACDTYbDTXrDTWlAAEiAACgAAF0AAHUAAFkAAHYAAFmAABOAAHWDTsdDTrVDTqbDTjDAAACDTpFDTolDTnZAAAWAABGAACgAAGCAABIAAHYAAGADUPFDUEnDUDXDT0DDTzdAABYAAHWDUCpDUBbDUAVDT_jDT-dDT9lDT8rAAEiAAF0AACgAAHWAAFkAAHYAAHUAAFmAABODUObDUNVDUMDDULZDUKXAAAAAABOAABGAACOAAHYAABIAACcDWKfDVfFDU4hDUVnAACkDUdDDUaZDUZdAAAeAAFUDUclAAFWAADiDUnBDUmdDUhlAAC4DUlVDUkZAAAWAADiAADQAAFUDU3dDU2XDU1lDU0bDUzpDUyVDUxjDUwrAAEiAAHiAAHkAADQAAHgAAAmAAHoAAA8AAFIDVOnDVNdDU8DAABYDVMXDU_BAAAYDVLpDVKVDVJbDVIjDVHlDVGrAAEiAAHMAAHSAAHOAABkAADQAAHQAAA8AAFUDVeZDVXDDVWVDVVbDVUXAAAAAAA8AABkAADQDVdBDVcVDVbdAAAWAAFUAADQAACOAABGDWJBDViDAAACDWIZDV3nDVmhAACkDV2VDV1dDV0XDVzjDVypDVxbDVwlDVvrAAEiAAHMAAHSAABkAAHQAAHOAAA8AAFUAADQDWHbDWGlDWFpDWEXDWDdDWCjDWBrDWAVAAEiAADQAAFwAAHmAABYAAA8AAHaAACmAABkAAGEAAESDWehDWNnAACkDWZFDWYdDWTDDWSZAAAeAABADWXBDWWlAAC4AACgAADcAAFUDWdBDWcDAAACAAGCAAESAABiDcjHDZEBDX5nDXUZDXLFDWwRDWnfAABADWpDAACoDWrhAACEDWtlAACqDWvXAAEqAACADW2DDWzhAACODW1fAACMAABiDW-hDW5lAAC4DW7XAAFaDW9fAAA-AACKDXKfDXBlAACsDXJVDXIXDXFpAAIaDXHrAAFuAACUAACAAADmAABiDXTDDXORAACoDXQfAACMDXShAACOAABiAAAiDXoFDXnXDXgfDXZRAAEqDXbhAAA-DXfVDXepAAIaAAAIAAEsDXkhDXjdAACIAAA4DXmRAAEqAABiAACSDX4DDX3XDXsfAACMDX2pDX1VDXwhAACODX0bDXzRAAB-AABiAAAEAAEsAAAIAACSAAAiDYpZDYcFDYJhDYARDX_dAAEkAAAaDYCfAAA-DYIVDYHdDYGrAAEmAAAgAAAaAADUDYbVDYORDYNdAAEkAAAaDYabDYZpDYYfDYTDAAIIDYVlAACsDYXrAAFuAAAgAABiAAAMAAAGAAC-DYoDDYnpDYghAAFyDYmVDYjRAACoDYlfAAIIAABiAAC-AAAMAAAiDZDpDY0FDYzhDYydDYvRAAEkDYxfAAA-AABAAAAaAABGDZCDDZBVDZAbDY_hDY6RAAICDY-dDY9fAAA-AABAAAAaAABGAAAEAAEsAAAiAAAIDbKFDZ7DDZmZDZdnDZKdAAAeDZMXAADwDZOlAACmDZcVDZVRDZSfAABADZUhAACEAACADZXrAADoDZbfDZahAAA-AACAAACKAAAQDZhVDZgdAAAeAAAaDZlpDZkdAAAeAAAaAAAMDZsnDZrXDZqdAABYAAA4AACSDZ6pDZ5VDZ4bDZ3hDZyRAAICDZ2dDZ1fAAA-AABAAAAaAABGAAAEAAEsAAAIDafhDaeZDaTnDaARAACEDaCfAAA-DaSVDaRXDaQdDaPjDaOpDaNbDaMlDaLrAAEiAAIiAAIeAAIWAAIcAAIgAAISAAAoAAIQDaddDacpDaZRDaYVAAICAAIQDabfAAA-AADcAAAMAAAaAACuDbJnDbIZDa1RDakfAABADa0VDazXDaydDaxjDawpDavbDaulDatrAAEiAAGsAAG8AAIWAAGuAAGqAAISAAAoAAIQDbHfDbGVDbFXDbEdDbDjDbCpDbBbDbAlDa_rAAEiAAGsAAG8AAIWAAGuAAGqAAISAAAoAAIQAABiAACuAACODciDDchZDb4hDbjnDbQRAACEDbSfAAA-DbiVDbhbDbgXDbfpDbejDbddDbclDbbrAAEiAAGSAADeAAFsAAH8AAImAABgAAIUAAH2Db3VDb2bDb1pDboRAAICDbqfAAA-Db0dDbzXDbyrDbxjDbwlAAEiAADeAAH8AAAgAABgAAAaAAAMAAAGAAH2DcgnDcNRDcMVDb9fAABADcLbDcKXDcJpDcIjDcHdDcGlDcFrAAEiAAEmAAC4AAFsAAGkAAGmAABgAAIUAAH2DcffDceVDcdbDccXDcbpDcajDcZdDcYlDcXrAAEiAAEmAAC4AAFsAAGkAAGmAABgAAIUAAH2AABiAAGeAABWAAAiDfvRDdYfDc7nDcoZAABADcyFDcxXDcsDAAHwDcwBDcvdAAH-AAA4AACuAACSDc6DDc5BDc4VDc3pAADSAAAIAAEsAABWAAAiDdFFDdAZDc_pAAEIAAAMDdEpDdDVAAGwAAEsAAAIDdXDDdQBDdLZDdKpAAEIAAAMDdPpDdOVAAGwAAEsAAAIDdWZDdVVDdUpAAEIAAAMAAH2AABWAAAiDfunDevFDeMZDdjDDdghDdfrAADoAAF0DdiXAADwAABODd5hDdoBDdnlAAC4AACgDd4VDd3XDd2dDd1jDd0pDdzbDdylDdxrAAEiAAF0AACgAAIWAAFmAAFkAAISAAAoAAIQDeLBDeKVDeJdDeIXDeHjDeGpDeFbDeElDeDrAAEiAAF0AACgAAHUAAFmAAFkAABOAAHWAAHYAACeDeYhDeXpDeSBDeRlAAC4AACgDeWDDeVlAACmAACgAACuAAAIDeupDetXDeeDDeddAABYAAA4DesBDerVDeqbDepdDeorDenjDemlAAEiAACgAAFkAABUAAA4AAAEAAEsAACeAABOAAAIDftDDfYBDfFZDe0hAACODfEVDfDdDfCXDfBjDfApDe_bDe-lDe9rAAEiAAF0AACgAAHUAAFmAAFkAABOAAHWAAHYDfXpDfIhAACODfWXDfVVDfUbDfTdDfSrDfRjDfQlAAEiAACgAAFkAABUAAA4AAAEAAEsAABOAAAIDfshDfrZDfqVDfpbDfojDfnpDfmXDfldDfklDfjrAAEiAAF0AACgAAFsAABgAAFmAAFkAAIUAAH2AABWAACcAAAiAABwDhZfDhYZDgjDDgMnDf3FDf2dAAAeAAFUDgLBDf6hAACODgKVDgJdDgIXDgHjDgGpDgFbDgElDgDrAAEiAAHMAAHSAABkAAHQAAHOAAA8AAFUAADQAAESDgidDghVDgQFAAAeDggBDgfbDgepDgVhAAFyDgdXDgcrDgbjDgalAAEiAAHSAAHOAAAgAAA8AAAMAAAGAAESAADQAAAaDhXFDg8nDg7BDgqhDgpXAAFaAAA8Dg6VDg5dDg4XDg3jDg2pDg1bDg0lDgzrAAEiAAHMAAHSAABkAAHQAAHOAAA8AAFUAADQAAAkDhWBDhVdDhGhDhFVDhEbDhDrAAEmAAAgAAAGAADQDhUVDhTbDhSpDhRXDhQrDhPjDhOlAAEiAAHSAAHOAAAgAAA8AAAMAAAGAAC-AAAaAAAkAAAiAAC2DhvnDhoFDhnhDhmZDhhDDhgXAADwAAA8DhlBDhkXAAFaAAA8AAAkAAC2AABiDhuBDhtDDhshAACOAABiAAAiAAESAABwDnwhDlTFDkSZDixnDiSRDh3fAABADh7DDh6dAAAeAAFADiRdDh-BAACIDiCHDiBLAAC2AAACDiQXDiPVDiObDiNjDiMpDiLlDiKrAAEiAAF0AACgAAFmAAFkAABSAABQAAAsAAFADiWDDiVdAAAeAAFADiwHDibBDiaXAAFaAAAsDivLDiefAABwDiuVDitdDisXDirrDiqjDipbDiolDinpAAEiAAGMAAGaAABSAAGIAAGKAAAsAAFAAABQAAACAAAqDjlRDjOLDi9DDi2HAAC2Di6fDi5XAADwAAAsDi8dAAAeAAFADjFfDjApAAEIDjEdDjDBAAE4AAHqAAB0DjHHAAC2DjNBDjMdDjLlAAC4AACgAAFAAACMDjkdDjRDAAAeDjjBDjUfAAE4DjibDjhpDjgHDjfXDjalAAC4DjeVDjdrAAEmAAAgAABQAAAsAABwAAAMAAAGAAACAAAaDkFfDkEdDjpDAAAeDj7BDj6XDj5bDjulAAC4Dj4VDj3pDj2HDjzLAAF-Dj1rAAEmAAAgAAAqAAEOAABQAABSAAAsDkDbDkCHDkBLDkApAAF-AAHqAAACAAAqAAAmAAFADkRHDkQLDkPdDkKDAAAeDkOBDkNlAAC4AAGaAADcAAFAAADWAAAqDlSLDk3HDk2dDkjnDkYRAAGODkafAABwDkipDkhXDkeBAACIDkgDAABYAACuAAAsAAEIDk1bDksRDknDAAEUDkrlDkqBAAC4AACuAAD8Dk0fDkzlDkwDAAFODkyBAAC4AACuAAD8AABAAABKAAEMDlRRDlGfDlFdDk8nAAH-Dk-BAAE4DlEbDlDpDlCVAAGwAABQAAGgAABKAAEMDlQnDlPdDlOlDlLBAACIDlNDAABYAACuAACgAAEMAACYAAAqAADGDnvBDmeDDl5ZDloRDlZfAADEDlhHDlcLAAC2DlenAACODlgpAAFyAAAMDljnAACODlndDlmpAAFyAAFmAAFADl4HDlzfDlspAAFyDlydDlvnAACODlxLAACeAAAMAAB0Dl1nAACODl3pAAFyAAGMAAAqDmdLDmIHDmHdDl-nAACODmAfAACeDmGRDmFXDmElAAHsAAD8AAAsAABAAAEMDmcRDmVfDmUdDmTVDmOnAACODmSXDmRlAACKAAD8AAAsAABQAAEMDmbdDmaXDmZnAACOAACYAAAsAAEMAAAqAADGDnuLDntZDnMnDm3RDmkfAABADmmHAAC2Dm2XDm1dDm0VDmzrDmyjDmxbDmwlDmvpAAEiAAFmAACgAABSAAFkAAF0AABQAAFAAAAsDnLHDm6fAABwDnKVDnJdDnIXDnHrDnGjDnFbDnElDnDpAAEiAAGMAAGaAABSAAGIAAGKAAAsAAFAAABQAAAqDnWfDnVbDnUpDnRRAAEIDnTHAAF-AAAqAAHaAABSDnaRDnZHAAC2AAGCDnsHDnrdDnqVDnpXDnobDnnlDnmpDnljDnkrAAEiAAFwAAGIAAGMAACmAABSAAAsAABQAABYAAAqAAGWAAAiAABsDp6nDo9RDooZDn1fAABADonHDoQFDn7DDn6dAAAeAAFADn9LAAC2DoPBDoOVDoNdDoMXDoLrDoKjDoJbDoIlDoHpAAEiAAEgAAB2AABSAAEcAAFCAAAsAAFAAABQAAACDomBDoTLAAC2DolDDokVDojdDoiXDohrDogjDofbDoelDodpAAEiAAEgAAB2AABSAAEcAAFCAAAsAAFAAABQAAAiAABsAAA-Do8LDoxFDowdDotHAAGODovfAAH-AAA-AAEMDo7BDo6pDo5bDo2fAABmDo4HAABuAAA-AABKAAEGAABsAADGDp5HDp4fDpdFDpaZDpFDDpEdAAAeAAFADpHLAABwDpZBDpYVDpXdDpWXDpVrDpUjDpTbDpSlDpRpAAEiAAEgAAB2AABSAAEcAAFCAAAsAAFAAABQAAACDpcLAABwAADGDp3BDp0ZDphLAABwDpzDDpyVDpxdDpwXDpvrDpujDptbDpslDprpAAEiAAEgAAB2AABSAAEcAAFCAAAsAAFAAABQAAAiDp2LAABwAADGAABsAABiAAAqDqmLDqbHDqOFDqNbDqMpDqDRDqCZAAC2AABGDqLfDqKlDqHDAAFODqJZAAF-AABGAAB2AABiAAEgAABSDqaBDqZbDqYpDqXZDqURAAC2DqWfAAF-AABiAABGAAEgAABSAABsDqlfDqkRDqjbDqipDqhVAAGwAABQAAEgAABSAAAqAAA-AACk"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 6, 9), (2, 6, 10), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07238
