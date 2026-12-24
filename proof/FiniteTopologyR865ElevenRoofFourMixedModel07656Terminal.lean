module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel07656MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 1984, 1888, 1888, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 257, 258, 260, 264, 272, 513, 514, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [257], [513], [514], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨27, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨54, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12384, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12365, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨15501, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15520, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15510, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨792, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨16270, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15752, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99072, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨4637, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨98328, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4614, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102917, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨102952, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨594432, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨4392, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨771, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12616, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102662, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨561408, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594200, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2704, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263360, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4357, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨861328, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2699, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4656, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨557096, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨275616, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2440, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557086, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨589830, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1638480, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598296, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2162832, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1352, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327824, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196688, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16776, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589872, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1381, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1638, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589853, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨557061, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨533021, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532576, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572960, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085445, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1090072, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨163912, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295048, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130056, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17040, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297496, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1616, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081416, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨565784, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8784, ⟨[(1,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2621590, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621581, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786573, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655437, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786582, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655446, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨788998, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨330240, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨789021, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨3493, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263589, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24997, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105765, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨165120, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨154192, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨660048, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨99686, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8549, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133312, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106854, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98350, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨8520, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297216, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨276112, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598528, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨205312, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨533040, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1118720, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨565320, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨568456, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1706544, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨110670, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532998, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1065152, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145920, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100774, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393408, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196710, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114214, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115110, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327846, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162854, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2469, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163941, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1081445, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16805, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295077, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130085, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨532741, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨673888, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨113806, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (0,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2624048, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2621600, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786592, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655456, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2623749, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2622357, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573717, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨787349, ⟨[(0,7), (2,7), (1,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656213, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572950, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2560512, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2167296, ⟨[(2,6), (4,6), (1,9), (2,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨201312, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5216, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨463520, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6304, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨267424, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24768, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99664, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10432, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨106832, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100752, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20640, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115088, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535693, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨543821, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153696, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133707, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,9), (4,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98357, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1611, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨263819, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153928, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨275848, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532776, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1706280, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2623784, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨814, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12374, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨110677, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572941, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573710, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2622350, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656206, ⟨[(1,7), (2,7), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨787342, ⟨[(1,7), (2,7), (0,8), (4,8), (0,9), (1,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2884704, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565504, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨540832, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558432, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨559520, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101000, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1446291, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12627, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2234707, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99912, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107080, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115336, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15763, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨532766, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [130]⟩⟩,
  .edge ⟨101029, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17600, ⟨[(3,8), (4,8), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115365, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99941, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107109, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2726, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17062, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8806, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨4382, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨328584, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197448, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2163592, ⟨[(0,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114952, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨706643, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2138195, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134021, ⟨[(2,6), (4,6), (0,7), (2,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨565331, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨426131, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166035, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275606, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405654, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨145558, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨307648, ⟨[(2,6), (3,6), (3,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4403, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2101904, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406160, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨598091, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1638475, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1089792, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨598096, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557830, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨557872, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨2134272, ⟨[(2,6), (4,6), (0,9), (2,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1082192, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130832, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295824, ⟨[(1,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164688, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨601232, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1082214, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2130854, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295846, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164710, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨601227, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨861323, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (0,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590597, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2163621, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114981, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197477, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328613, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592544, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591456, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1363, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8531, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨561667, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨561688, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨165400, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨594179, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨330037, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2451, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16787, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329987, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨565763, ⟨[(2,6), (3,6), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2101640, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297525, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1081427, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨295059, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163923, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2130067, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297475, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨165429, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨165379, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330030, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2162827, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114187, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327819, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196683, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197934, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197891, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨205059, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1118256, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨197941, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨205109, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨330008, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1118488, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨197912, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨606352, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17035, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297518, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨591189, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1085480, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨165422, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨172590, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨172547, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8779, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BdUNAvDPAYaLAIRnACcJAAHhAABYABbTAAqRAALfAAGcAARFAAOBAADCAAQDAAACAAB-AATZAAA-AAVbAABkAAXXAAA0AAZdAAByAAbVAAB2AAnBAAejAADwAAgpAABmAAiDAAAoAAklAADuAAmrAADsAAAyAAppAABmAABoAAsbAABkABKfAAvHAABAAAxZAAA-AA5FAA0DAAACAA2BAABgAA4jAADwAAH6AA7jAADwAA9VAAB2ABJBABAdAAByABCrAADsABElAADuABGpAABmABIXAAA0AAAyAAA4ABMZAAA-ABUFABPDAAACABRjAADwABTVAAB2AACaABWXAAA0ABaBABZlAADuAACsAAA4ACFRABebAABkABmfABhHAABAABjZAAAuABljAADwAACyAB0ZABxBABqFAAA4ABsXAAEIABudAAEWABwlAADuAACOABzjAADwAACyACCBAB_FAB4HAAAKAB6DAAACAB8VAABaAB-jAADwAACyACBjAADwAACyACEjAADwAACyACbfACOBACJFAABgACLbAABkACNjAADwAACyACUZACRbAAAEACTjAADwAACyACWjAADwACaDACZrAADsAAEAAAAoAAAYAFIHAEFRACgfAABAACibAABkADEFAClBAAAKAC7TACoDAAEyAC6hACrZAAAkACtXAABEACvVAABQACxpAABmACzjAADwAC1dAABWAC3lAADuAC5rAADsAAAyAAB-AC9jAADwAC_VAABQADDDADChAABIAACyAAHqADGZAAAmADsTADZhADKXAABEADMpAABmADOVAABQADYBADRjAADwADTdAABWADVlAADuADXrAADsAAAyAABoADbdAABWADdXAABEADflAADuADpBADiVAABQADkpAABmADmjAADwADorAADsAAAyADrpAABmAABoADujAADwAEEhADxVAABQAD_BAD-DAD1pAABmAD3lAADuAD5rAADsAD7dAABWAD9XAABEAAAyAAAeAEDDAECpAABmAABoAAAeAACyAEHfAABAAEXZAEKbAAAEAEShAENTAAAkAEPjAADwAERVAAEEAACaAEUjAADwAEWVAAEEAACaAExBAEaFAAAKAEohAEhDAEebAABkAEgpAABmAAGWAEjbAABkAEllAADuAEnpAABmAAGWAEwTAEvDAEsVAAEkAEujAADwAACaAAAsAAAYAFHFAE-DAE1hAABIAE9TAE4bAABkAE6VAABcAE8jAADwAACaAAAYAFAjAADwAFGTAFFhAFEVAAHCAACaAAB-AAAoAAA4AFgZAFVTAFMhAAAkAFUfAFPRAAAuAFRVAAEEAFTjAADwAAIGAAAcAFfRAFYfAAAuAFabAAAEAFcVAAEEAFejAADwAAHMAAASAGgFAGBRAFwBAFlfAABgAFnbAABkAFvhAFqTAAG2AFsVAABaAFujAADwAAHMAAAcAGADAF3TAF0fAAGaAF2hAABIAAAcAF5hAABIAF_fAF8bAABkAF-jAADwAACyAAAcAAAAAGRhAGQTAGFDAABIAGHbAABkAGLfAGKBAABgAAAAAGNVAAHCAGPjAADwAACaAAASAGfTAGefAGVBAABgAGdDAGYbAABkAGaVAABcAGcjAADwAAIGAAAAAAAcAAASAHuTAHTRAG-fAGlbAABkAGnVAAFIAGpXAAFKAGrpAABmAGtjAADwAG3BAGwDAAAoAGydAAFGAG0lAADuAG2rAADsAAAyAG5dAAFGAG7lAADuAG9rAADsAAAyAHShAHBbAABkAHDVAAHCAHFpAABmAHRBAHIXAAHAAHKjAADwAHMdAAFGAHOlAADuAHQrAADsAAAyAABoAAAcAHhhAHWbAABkAHYVAAHCAHajAADwAHgfAHfBAHeDAAB-AAFuAAA4AACaAHtfAHkjAADwAHsVAHnlAAA2AHpdAAFGAHrXAAAIAAICAAIGAAAcAIQRAIBfAHybAABkAH0jAADwAH2lAADuAIAhAH5VAAFIAH7pAABmAH_BAH-DAAB-AAAeAAAaAACyAIPBAIEjAADwAIOhAINVAIIlAAA2AIKdAAFGAIMXAAAIAAB0AAHMAAAcAAAaAAASASrRALiHAKBTAJIhAIXfAAAYAIZZAAAmAIxBAIcDAAAoAIeFAAAKAIgJAAASAIiXAABEAIkdAABWAImjAAFyAIoVAABQAIqpAAF2AIsbAACqAIulAAFwAIwrAAF0AAAyAIzJAAASAJHFAI2DAAEyAI4XAABEAI6dAABWAI8jAAFyAI-VAABQAJApAAF2AJCbAACqAJElAAFwAJGrAAF0AAAyAABgAJKZAAAmAJ2fAJNJAAASAJjFAJQBAAAKAJSDAAEyAJUVAABQAJWXAABEAJYpAAB4AJabAACqAJcjAABsAJedAABWAJglAABuAJirAABwAAAyAJlVAABQAJnXAABEAJppAAB4AJ1DAJsbAACqAJudAABWAJwjAABsAJylAABuAJ0rAABwAAAyAABIAJ8BAJ5DAAAoAJ7FAAAKAABIAKAFAJ_DAAEyAAB-AABgAKDZAAAmALhhAKyfAKHJAAAcAKdFAKKBAAAKAKMDAACoAKOVAABQAKQXAABEAKSpAAB4AKUbAACqAKWjAABsAKYdAABWAKalAABuAKcrAABwAAAyAKxDAKgBAAB-AKiVAABQAKkXAABEAKmpAAB4AKobAACqAKqjAABsAKsdAABWAKulAABuAKwrAABwAAAyAAAeALKBAK1FAAAKALJDAK4JAAAAAK6VAABQAK8XAABEAK-bAACqALApAAHwALCjAAH0ALEdAABWALGlAAHyALIrAAHuAAAyAAAeALgDALfFALOJAAACALQVAABQALSXAABEALUdAABWALWjAADOALYpAADQALabAACqALclAADUALerAADWAAAyAABgAAHIAAAkAPQJANFTAMUFALnBAADCALpZAAA-AL_fALshAAAYALuDAAACALwVAAB2ALyXAAA0AL0pAAGgAL2bAAB8AL4jAAGmAL6dAAByAL8lAAGkAL-rAAGiAAAyAMBDAAACAMThAMEXAAA0AMGdAAByAMIjAABUAMKVAAB2AMMpAAC6AMObAAB8AMQlAABSAMSrAABOAAAyAAB-AMWZAAA-AMufAMZhAAAYAMtDAMcBAAAoAMeVAAB2AMgXAAA0AMipAAGgAMkbAAB8AMmjAAGmAModAAByAMqlAAGkAMsrAAGiAAAyAABIANEBAMxDAAAoANDhAM0XAAA0AM2dAAByAM4jAABUAM6VAAB2AM8pAAC6AM-bAAB8ANAlAABSANCrAABOAAAyAABIAABgAPLhAN4BANdFANKDAAACANMfAAEiANOVAABaANQbAACiANSXAADYANUpAAC6ANWdAADeANYjAABUANalAABSANcrAABOAAAyANzDANgfAAB-ANiZAAGMANkVAAHEANmXAAHSANobAAHGANqpAAC6ANsjAABUANudAAHUANwlAABSANyrAABOAAAyAN3ZAN2bAAAEAADEAAAeAO-fAOZZAN8bAAAEAN-VAAEEAOAXAAEIAOCpAAC6AOODAOFFAAACAOHdAAEWAOJrAABOAOLjAABUAONlAABSAAAyAOQdAAEWAOSlAABSAOUrAABOAOYFAOXjAABUAAAyAACMAObXAAEUAOtDAOeFAAACAOgVAAEOAOipAAC6AOkbAAESAOmjAABUAOodAAEYAOqlAABSAOsrAABOAAAyAOvVAAEOAOxbAAESAO9FAO0pAAC6AO2jAABUAO4dAAEYAO6lAABSAO8rAABOAAAyAAAeAPGZAPBbAAAEAPFDAPEFAAACAABgAAHYAPKDAPJFAAACAABgAAHIAPPZAPObAAAEAACwAAAkARsFAQdBAQCfAPrTAPWhAAAYAPYDAAAoAPaZAAA4APcVAABaAPebAACiAPgXAADYAPipAADcAPkjAADaAPmdAADeAPolAADgAPqrAADiAAAyAPtZAAA4AQBhAPwDAAB-APyVAABaAP0bAACiAP2XAADYAP4pAADcAP6jAADaAP8dAADeAP-lAADgAQArAADiAAAyAAAkAQaTAQZhAQGDAAAoAQIZAAA4AQKVAABaAQMbAACiAQOXAADYAQQpAAG6AQSjAAG8AQUdAADeAQWlAAG-AQYrAAG4AAAyAAAcAQcbAACiAAB6ARrDARKTAQ1hAQifAAAYAQkZAAAeAQmXAAFoAQodAAFqAQqjAADOAQsVAABcAQupAADQAQwbAAFsAQylAADUAQ0rAADWAAAyARJfAQ4ZAAAeAQ6VAABcAQ8XAAFoAQ-pAAGqARAbAAFsARCjAAGwAREdAAFqARGlAAGuARIrAAGsAAAyAAAcARmhARffAROZAAAsARQVAACgARSXAADKARUpAADQARWbAACmARYjAADOARadAADSARclAADUARerAADWAAAyARlZARiVAAEEARkbAAAEAAB6AAHKARqZARpbAAAEAACwAAAkAAAAASUZARvbAAAEASHTAR8hARzVAAEEAR1fAAAYAR3jAAECAR7BAR6DAAAoAABGAABgASGfAR_VAAEEASBXAAEIASFBASEDAAAoAABIAABeAAAcASTfASKVAAEEASMXAAEIASShASRBASQDAAB-AADEAABiAACwAAB6ASiTASdfASYhAAAYAScBASbDAAAoAABIAABeAShBASgDAAAoAABGAABgASqfASphASoBASnDAAB-AAAeAAAaAAAkAAHKAUdZATqTASvJAAA-ATHhATEfASzHAAAiAS5FAS2BAAAgAS4DAAAeAAAAAS7bAAAEAS9VAAEEAS_jAAECATDBATCDAAB-AAFcAADkATGbAAAEAAFEATJbAAAEATpfAToHATVFATOBAAAKATQVAAEEATSDAAAeATUjAABsAAH4ATXVAAEEATZpAAB4ATbjAABsATnBATmDATfXAAA8AThdAAEWATjlAABuATlrAABwAAAyAABIAADkAABMAAFEAUafAUXhAUEJAT5BATwFAAEiATyDAAB-AT0pAAC6AT2lAABSAT4XAAEIAACMAT7pAAC6AT9bAAAEAT_lAABSAUDFAUCDAAACAAAoAADkAUWHAULFAUIBAAAKAUKDAACoAAAoAUNVAAEEAUPpAAB4AURbAAAEAUVBAUUDAAB-AADEAADkAAASAUZbAAAEAACwAUcbAAAEAAFEAYZfAW4hAV9FAU6DAUjBAAB-AUlHAACoAUnJAAACAU5TAUqXAAFoAUsdAAFqAUujAADOAUwVAABcAUypAADQAU0bAAFsAU2lAADUAU4rAADWAAAyAAASAVSBAU9JAAEiAU_HAAAKAVRTAVCXAAFeAVEdAAFiAVGjAADaAVIVAAFkAVKpAADcAVMbAAFmAVOlAADgAVQrAADiAAAyAAASAVoHAVnTAVWJAAAcAVYXAAFMAVadAAFYAVcjAABsAVeVAAFUAVgpAAB4AVibAAFWAVklAABuAVmrAABwAAAyAAAoAV8JAV7TAVsXAAA0AVudAAByAVwjAABUAVyVAAB2AV0pAAC6AV2bAAB8AV4lAABSAV6rAABOAAAyAAAoAAAAAWbHAWWTAWBJAAAcAWVBAWEDAAB-AWGXAAFMAWIdAAFYAWKjAABsAWMVAAFUAWOpAAB4AWQbAAFWAWSlAABuAWUrAABwAAAyAAA4AWaBAWZDAAB-AAAeAAA4AWzJAWyBAWfDAAB-AWxTAWiXAAA0AWkdAAByAWmjAABUAWoVAAB2AWqpAAC6AWsbAAB8AWulAABSAWwrAABOAAAyAAAeAAA4AW3BAW2DAAB-AAFuAAA4AYYTAXpHAXUBAXRDAW-JAAAAAXAFAAAKAXCVAAEkAXEXAAA8AXGbAAIYAXIpAAB4AXKjAABsAXMdAAIKAXOlAABuAXQrAABwAAAyAXTFAAAKAABIAXoDAXnFAXYVAABcAXaXAAFoAXcbAAFsAXedAAFqAXgjAABsAXipAAB4AXklAABuAXmrAABwAAAyAAA4AAHOAYXJAYSBAX_DAXuFAAACAXwjAAHiAXyVAAB2AX0bAAB8AX2pAAHeAX4XAAA0AX6dAAByAX8lAAHgAX-rAAHkAAAyAYRFAYCVAAB2AYEXAAA0AYGdAAByAYIjAADaAYKpAADcAYMbAAB8AYOlAADgAYQrAADiAAAyAABIAYWDAYVFAAACAAA4AAHOAAAwAAAkAAAuAksJAdnHAacRAYfTAAASAZlhAYifAAAcAZEBAYlDAAAAAYxnAYobAABMAYqFAABeAYspAABKAYuVAABQAYwZAAAwAAAeAYzXAABEAY1bAACqAY3VAABQAY5pAAC6AZDFAY8jAABUAY-rAABOAZAdAABWAZClAABSAAAyAADEAZGbAACqAZSnAZJpAABKAZLjAABUAZRDAZOFAABIAZQZAAAwAABoAAIWAZkDAZVVAABQAZXpAAC6AZjFAZaXAABEAZcjAABUAZerAABOAZgdAABWAZilAABSAAAyAABgAAHYAZnbAACqAZrfAZqjAABsAACyAaDBAZuDAAAAAaCnAZ1FAZyXAABEAZ0lAACEAACOAaBZAZ4XAABEAZ6VAABQAZ8dAABWAaAjAZ_lAADMAACOAACyAAAeAACwAabDAaUZAaHXAABEAaJFAAFuAaLVAABQAaTnAaOdAABWAaSjAaRlAADMAACOAACyAABgAaaFAaZnAaYjAACKAACyAAAkAAAgAAB-AcQfAbpTAaghAAAcAbIBAajDAAAAAalbAAB8Aa5FAaonAABgAaqVAAB2AasZAAAaAauXAAA0AawpAAB4AayjAABsAa0dAAByAa2lAABuAa4rAABwAAAyAa7VAAB2Aa9jAABsAa_pAAB4AbBXAAA0AbDrAABwAbFdAAByAbHlAABuAAAyAbKbAAB8AbMjAABsAboDAbdFAbQnAABGAbSVAAB2AbUpAAB4AbWXAAA0AbYrAABwAbadAAByAbclAABuAAAyAbfVAAB2AbhrAABwAbjXAAA0AbnnAbmZAAHKAAA4AADkAAH6AbrhAAAcAb9BAbuDAAAAAb2nAbxFAABgAbzbAAC4Ab1jAABsAACyAb8ZAb7bAb6FAAAGAABIAACwAAAkAcHnAcGDAcBFAABGAcDbAAC4AcFjAABsAACyAAAoAcPbAcOZAcLXAAEQAcNlAABuAACOAAAkAACwAc-hAcnnAcYTAcVbAAB8AcXpAABKAAGWAciBAcbDAAAAAcdFAABeAcfpAABKAchbAAGYAAGWAckpAABKAcmbAAGYAAGWAcrTAcqbAAB8AAFEAc1BAcuDAAAAAc0bAcxXAAEQAczlAABSAACsAAFEAc9bAc8ZAc5XAAEQAc7lAABSAACsAAAuAAFEAdmTAdTBAdCDAAAAAdEbAAB8AdSnAdLFAdIXAAA0AdKlAACEAACsAdNVAAB2AdRjAdQZAACeAAAsAACaAAFEAdVbAAB8AdlnAdkDAddFAdaXAAA0AdclAACIAACsAdjZAdgVAAB2AdijAACeAACaAAA4AAB-AAFEAAAYAgVhAd-TAd1RAdsfAAAYAd0nAdvbAAB8AdxZAAAkAdzpAABKAAIQAABAAd7nAd4bAAB8Ad6ZAAAkAAAmAd9bAAB8AAEsAfiRAe9fAeeBAeDDAAB-AeFbAAESAeHVAAEOAeJpAAC6AeXFAeMZAAA4AeOXAAEUAeQdAAEYAeSjAABUAeUlAABSAeWrAABOAAAyAeZXAAEUAednAecZAAAuAAAeAADEAegbAAESAeiVAAEOAekpAAC6Ae8FAenjAABUAeznAeqDAABIAesdAAEYAeuXAAEUAewrAABOAeylAABSAAAyAe1XAAEUAe3rAABOAe5dAAEYAe7lAABSAAAyAAAKAfhnAfSDAfPBAfCbAAGYAfEFAABIAfGpAABKAfIVAAHEAfKXAAHSAfMdAAHUAfOZAAHOAAIQAfRFAABIAAAKAfUpAABKAfWbAAGYAfYjAABUAfgFAffBAfcVAAIOAfeZAAA4AAIQAAIWAAIUAABAAf6nAfvDAfmFAABIAfuBAfpfAAB-AfrpAABKAftbAAGYAAGWAAAKAfxpAABKAfzbAAGYAf5fAf4FAf3BAABgAAAoAAEyAAGWAgUfAgJBAf-DAAB-AgIFAgBpAAC6AgFXAgEbAAEQAAEsAgHjAABUAAEuAAEyAgTFAgSbAgNXAAEQAgPpAAC6AgRjAABUAAEuAAEsAAAKAABAAivTAhoRAhJfAg2BAgbDAAAoAgdbAAB8AgfjAAGmAghrAAGiAgjVAAB2AgtFAgmpAAGgAgolAAGkAgqXAAA0AgsdAAByAAAyAgvXAAA0AgxdAAByAgzlAAGkAg1pAAGgAAAyAg4bAAB8Ag6VAAB2Ag8rAAGiAg-jAAGmAhIFAhBlAAGkAhDpAAGgAhFXAAA0AhHdAAByAAAyAAAKAhZBAhMDAAAoAhYFAhXnAhQbAAB8AhSXAAA0AhUpAAD2AhWZAAA4AAIQAABAAACoAhnFAhmDAhlnAhebAAB8AhgXAAA0AhipAAD8AhkZAAAeAAIQAABAAAB-AAAKAikfAiBDAh4BAhtbAAB8AhvjAAHiAh3nAhyFAABgAh0VAAB2Ah2ZAAHIAAAmAAEsAiAFAh7bAAB8Ah_nAh-ZAAAeAAAmAAEsAAAKAiDXAAA0AiXBAiGdAAByAiWZAiNFAiKrAAF8AiMnAABgAAEwAiVnAiUlAiRVAAA2AiTjAACeAAH2AAHsAABIAAAmAijFAiabAAB8AicVAAB2AiijAihZAignAACeAAEsAAAmAAH4AAAKAiuZAinbAAB8AitnAiqjAACeAisVAAB2AACaAABAAAAmAkHfAjYDAjHBAi4RAi1bAAHGAi3jAAHiAACyAi6jAAHiAjGbAjFZAi-FAAE0AjArAAF6AjCXAAEQAjElAAHgAACOAAAmAACyAjRbAjMZAjLFAAE0AAAKAjQRAjPpAAGWAAC2AAAmAjXnAjWFAjVjAACKAACyAAAKAACwAjyRAjjZAjgbAjdXAAEQAjflAAGKAACOAjinAAAuAACwAjpbAjmXAAEQAjonAAFEAAAkAjxnAjwjAjtXAACkAjvlAADMAACOAACyAAAkAkGFAkFZAkEBAkBbAj4XAAEQAj6pAABoAkAlAj9nAABgAj_jAADMAAEuAACOAkDnAABgAACwAAAoAAAmAAEyAkrZAkkDAkRbAkMFAAE0AkQRAkPBAAFQAAAKAAAYAkjnAkiRAkXFAkWjAACKAACyAkhBAkaXAAHSAkglAkdVAAA2AkfjAADMAACyAACOAAAKAAAYAABAAkqFAkpRAkoBAAA4AAB-AAAYAACoAAAiAsuHAnbRAlYfAkxbAACqAlTTAk0hAAAYAlCDAk3BAAAoAlBnAk6FAAGaAk8VAABQAk-ZAAAuAlApAAB4AAH8AABYAlEVAABQAlGrAABwAlSnAlRFAlKBAABgAlMXAABEAlOpAAB4AlQZAAAuAAH8AAACAABYAlXZAlWnAAAuAAC0AAA-AmuTAmPhAl0BAldDAAAoAlfbAACqAlzFAlinAAG2AlkZAAA4AlmVAABQAloXAABEAlqpAAF2AlsjAAFyAludAABWAlwlAAFwAlyrAAF0AAAyAAACAl2bAACqAl4rAAF0Al6XAABEAmGFAl9lAAFwAl_pAAF2AmBVAABQAmDjAAFyAmFdAABWAAAyAmIpAAF2AmOZAmLVAABQAmNnAAAkAABgAABoAmfBAmSDAAAoAmeFAmVbAACqAmdnAmYXAABEAmapAAE4AmcZAAA4AAH8AABYAAACAmtFAmibAACqAmsDAmrnAmmXAABEAmopAAE6AmqZAAAeAAH8AABYAAB-AAEiAnaZAmxbAAAqAnZnAnEBAm1FAAA4AnDDAm4hAAHOAm6XAABEAm8VAABQAm-dAABWAnCjAnBlAADMAACOAACyAAACAnGVAABQAnSjAnJXAABEAnLlAADMAnRDAnQFAnPhAABIAACOAAHcAAHmAnYDAnXFAnWhAABIAACyAAHoAAHqAAC0AAA-AqdfAosBAoNTAnwDAnhhAAB-AnvnAnkbAAC4AnmFAABgAnoVAAEkAnqXAAA8AnspAAB4AnuZAAHIAAH8AABYAoIhAnzbAAFWAoHFAn2ZAAAgAn4nAABgAn6VAAFUAn8XAAFMAn-pAAB4AoAjAABsAoCdAAFYAoElAABuAoGrAABwAAAyAAACAoMFAoLnAABgAABYAAACAodnAoQFAABgAocDAoThAAB-AoVpAAB4AobZAoYbAAC4AoajAABsAACyAAA-AAACAorhAogDAAB-AoqFAojpAAB4AonXAombAAEQAAC0AopjAABsAAC-AAACAABYAp6TApZhAowbAAFWApGZAozpAAB4Ao1lAABuAo3XAAFMAo5rAABwApDFAo8VAAFUAo-DAAAeApAdAAFYApCjAABsAAAyApFnAAAkAADkApIXAAFMApYFApLVAAFUApNpAAB4ApPjAABsApXDApSdAAFYApUlAABuApWrAABwAAAyAAGMAAA4ApbjAABsApxFApoDApfpAAB4ApnnApibAAC4ApklAABuApmZAAAeAAH8AABYApwVApvbApsXAAAIApulAAA2AAHWAAH6AAH4Ap5bAp4VAp1XAAAIAp3lAAA2AAHQAAH-AAIAAqcFAqRhAqIbAp_XAAEQAqHDAqCnAABIAqEpAAB4AqGjAABsAAC-AAAoAqKjAABsAqMpAAB4AqQnAqPDAABIAAAoAAC0AqbZAqYbAqVXAAEQAqXlAABuAACOAqajAABsAACyAAA-AADCArjBArOnArDDAqshAqnTAqkbAACwAqmpAAGUAAGWAqppAAGUAqrbAAGSAAGWArCTAqvXAAA8Aq1FAqybAADEAq0lAACEAACsAq3VAAEkAq5bAAIYArBpAq8dAADGArAjAq_lAADMAACsAACaAAGWAAAYArNFArGpAAE4ArMbArJXAAEQArLlAACEAACsAAGWAAACAriTArVDArUhArTbAAIYAAFEAABYArhbArghArfZAraXAAEQArcjAACyAreFAAAGAAACAAAuAABYAAFEAAGcAslTAsMhAr5ZAr2bArpXAAEQArrnAAAkAr1FArujAACyAr0VArxdAAEMArzlAAA2AACsAACaAABgAr4nAAAkAAFEAsLFAsAbAr9XAAEQAr_nAACwAAAuAsKnAsFXAsEDAABIAAGMAsJlAsIDAABIAAGMAACsAAAuAAA4AskFAsjDAsinAsXXAsSbAADEAsUVAAAIAsWjAACkAACaAsZbAADEAshpAsglAsdVAAA2AsfjAADMAACaAACsAAGWAABYAAB-AAEiAstFAssnAsrhAsqDAABIAAAoAAAYAAGcAADCAuGTAthhAtKZAsznAAAkAtJfAs2RAAAYAtCBAs5FAAAgAtBbAs8XAAEQAs-jAACyAtApAAC2AAEuAAEsAtIbAtFXAAEQAtHrAAEAAAEwAAEsAABAAtgRAtNfAAAYAtXBAtWnAtRbAACwAtTDAAAoAtVFAAG2AAACAABAAtfFAtenAtbbAACwAtdDAABIAAAAAABAAAAKAAAmAtzRAtyfAtxnAtqBAtnDAAAoAtpFAABgAAACAtsbAAFEAtwDAtvFAAGaAAAKAAAAAABYAAAcAuFnAuEfAt9BAt8ZAt5DAAHIAt7FAABgAAACAAAmAuDDAuCFAuBZAAAeAAAmAAAKAAAAAAAcAABYAvCRAulfAukZAuLnAAAuAujbAuOXAAEQAuaFAuRpAAGWAuTlAAGKAuZhAuWBAAA4AuYDAAAsAAAAAABYAuclAAGKAuiBAuhDAughAAB-AABYAAACAAAKAAC0AAA-AvBnAvAhAuvFAusBAurZAAA4AAA-AuuDAABIAAAAAu_BAu-DAu3VAu0XAAAIAu2ZAAHOAAA-Au9jAu6XAACkAu8ZAAHOAAA-AAHMAAACAAAKAAAcAABAAAASBGrLA3uJAwxHAvunAvJhAABYAvdTAvMfAABAAvORAAASAvQbAABkAvSZAAA-AvYBAvVFAAAKAvXDAAAAAAAsAvcDAvbFAAACAAA4AAB-AvffAABAAvtRAvibAABkAvkZAAAmAvqBAvnFAAAKAvpjAADwAACyAvsjAADwAACyAAAYAwGRAvxTAAASAwDhAv0fAAAcAv8BAv3DAAAAAv5ZAAAmAv7FAAAKAAAeAv-ZAAAmAwCDAwBFAAACAABgAAHIAwFZAAAmAAAkAwifAwJhAAAcAwXTAwQBAwNDAAAAAwPFAAAKAABIAwSZAAA-AwWDAwVFAAACAAA4AAHOAwhZAweBAwbFAAAKAwdDAAAAAABIAwgbAAAEAACwAAAkAwwZAwlTAAA-AwvhAwsDAwpFAAACAwrBAAAAAABgAwubAAAEAAFEAAAYAAAuAzxTAxynAw1hAABYAxVRAw4fAAGcAw6bAABkAxKBAw9FAADCAw_ZAAA-AxBVAAB2AxHXAxEjAADwAxGrAADqAABwAxJDAAAoAADoAxUDAxNFAAACAxPZAAA-AxTrAxSpAABmAABoAABwAAB-AxXbAABkAxZZAAA-AxtfAxkBAxdFAABgAxjXAxgjAADwAxirAADqAAHaAABEAxoDAxnFAAACAAA4AxsXAxrjAADwAAH6AABEAxxrAxwXAADqAABEAABwAy4RAyVfAx2hAAAYAx8BAx5DAAAoAx7FAADCAABIAyKDAx_FAAACAyBZAAA-AyDVAAB2AyFbAAB8AyJXAyIlAACsAACEAAAMAyMZAAA-AyOVAAB2AyQbAAB8AyUlAyTXAACsAAGyAAG0AynBAyYFAADCAyaZAAA-AycDAAAoAymhAyfbAAB8AyhVAAB2AylXAyklAACOAABuAAC8AABIAy3FAyqDAAACAy2hAytZAAA-AyvbAAB8AyxVAAB2Ay1XAy0lAACOAABuAAC8AAB-AABgAy6ZAAA-AzwfAzhBAzKDAy_FAAACAzBbAAB8AzDVAAB2AzJXAzGhAAB-AzIlAAHmAAEqAAAWAzWFAzNhAAEiAzPVAAB2AzVXAzSbAAB8AzUlAAHcAAEqAABEAzghAzZbAAB8AzbVAAB2AzfXAzelAACOAAEqAAAWAABIAzvFAzkDAAACAzuhAznbAAB8AzpVAAB2AztXAzslAACOAAEqAAAWAAHOAAA4AAAuA1phAz0nAABYA1GRA0jBA0AfAz5FAAEiAz7DAAB-Az_ZAz-bAAAEAADEAAAeA0QDA0DFAAACA0FZAAGMA0HjAABUA0PlA0KVAAHEA0MXAAHWA0ObAAHGAAC8AABuA0eFA0TZAAA4A0VjAABUA0dlA0YVAABaA0aXAAHQA0cbAACiAAC8AABuA0iZA0hbAAAEAADEAAAeA07fA0wDA0nFAAACA0pVAAEOA0rbAAESA0vXA0ulAACsAACEAAEaA0yVAAEOA00bAAESA06FA05XA04lAACsAAEmAAA8AADEA0_DA0-FAAACAABgA1FFA1EZA1DbAAAEAAHYAAHIAABgA1cfA1NFA1KBAAEiA1MDAAACAAAoA1VBA1QDAAB-A1UZA1TbAAAEAADEAAAeA1bDA1aZA1ZbAAAEAADkAAA4AAAoA1oZA1jDA1gFAAACA1ibAAAEAAFEA1nBA1mbAAAEAAFEAAAoAAAuA25RA2QfA2BnA10BA1vbAABkA1xZAAAuA1zjAADwAACyA12ZAAAuA18DA15bAABkA17jAADwAACyA1-bAABkA2AjAADwAACyA2PZA2IBA2FFAAA4A2HDAAGMAABIA2MDA2LbAAAEAACwA2ObAAAEAACwAAAkA2oBA2ZZA2UbAAAEA2YnA2XjAADwAACyAACwA2nnA2gFA2dbAABkA2fjAADwAACyA2mrA2jbAABkA2ljAADwAACyAABwAAAkA24DA2znA2wZA2tbAAAEA2vjAADwAACyA2yFAAACAAAgA23ZA22FAAACAABgAAAkAAB-A3tfA3anA3NBA2-FAABgA3EZA3BbAAAEA3DjAADwAACyA3MrA3LDA3IbAABkA3KjAADwAACyAAAeAAEAA3ZDA3UZA3RbAAAEA3TjAADwAACyA3YrA3XFAAACAAA4AAEAAAAoA3mBA3lZA3gFA3fbAAAEAACwA3kDA3jbAAAEAACwAABIAAAkA3sDA3rZA3qFAAACAAG2AAAkAAAoAAAYA_YHA7PRA5WnA3zfAABAA31bAABkA41TA4YhA4HFA36DAABIA38BAAAKA3-jAADwA4AZAAAkA4GlA4DVAABQA4FXAACOAAGCAAGAA4JZAAAkA4LjAADwA4RDA4OBAAAoA4QpAABmAABoA4TVAABQA4XXA4WlAACOAAGEAAAQA4qBA4bFAAAKA4dVAABQA4fjAADwA4hDAAAoA4jZAAAmA4plA4oXA4nrAAEwAABOAAAQAABSA40DA4tFAAEyA4vZAAAmA4zrA4ypAABmAABoAABOAAB-A43ZAAAmA5RhA5KDA47FAABIA5FBA4-jAADwA5ApAABmA5ElA5DXAAHWAAA0AAGQA5JrA5IXAAEwAAA0AAF8A5OBA5NFAAAKAAAeA5QjAADwAAIWA5VrA5UjAADwAACyAABOA6shA53TA5afAAAYA5qBA5dDAAAoA5fZAAAmA5hFAAAKA5jbAACqA5plA5mXAACOA5oVAABQAAAQAACIA5sZAAAmA52FA5vDAAEyA5xjAAFyA51lA50XAACOAAGCAAGAAABgA55ZAAAmA6dDA6IFA59BAAAKA5_fAACoA6BVAABQA6DbAACqA6HlA6GXAAHsAAA0AACuA6SBA6LjAAH0A6NbAACqA6RlA6QXAAHWAAA0AAGQA6cfA6VbAACqA6XVAABQA6blA6aXAACsAAA0AACuAABgA6rFA6gBAAAKA6qfA6jbAACqA6lVAABQA6plA6oXAACsAAA0AACuAAHIAAAeA6uZAAAmA7OTA6_DA6yFAAEyA60BAAAoA6-fA63VAABQA65bAACqA69lA68XAACsAAGoAAA6AABgA7NFA7CBAAAKA7MfA7FVAABQA7HbAACqA7LlA7KXAACsAAGoAAA6AAB-AABIAAAkA9FfA7SnAABAA8IhA7zTA7WZAAAiA7cDA7ZBAAB-A7bFAACoAAA4A7oFA7fBAAAKA7nXA7ijAABsA7klAACOA7mpAAB4AAFOAAHSA7qbAAFWA7yBA7xlA7uXAACOA7wVAAFUAAAQAACIAAA4A75FA72BAAAKA74DAACoAAAoA8BDA78BAAB-A8AZA7_bAAAEAADkAAA4A8HZA8GBA8FbAAAEAADEAAAoAAAeA84TA8pDA8YFA8NBAAAKA8PZAAAeA8RVAABcA8TbAAFsA8XlA8WXAAIMAAGoAAA6A8kBA8bjAABsA8dVAAEkA8fbAAIYA8jlA8iXAAHmAAGoAAA6A8oZA8nbAAAEAADkAAA4A8tBA8sFAAAKAABIA83ZA82FA81dA8yjAABsA80VAAEEAAH4AAHUAABIAAHOA9EZA8_BA88FAAAKA8-bAAAEAACwA9DDA9CbAAAEAACwAAAoAAAkA-nTA90hA9lnA9KZAAAkA9UDA9NFAABIA9TBA9QbAABkA9SpAABmAAGWAAA4A9eBA9XbAABkA9ZFAAAKA9bVAAHCA9djAADwAACaA9gbAABkA9kXA9jlAACOAAHgAAHSA9zZA9sDA9pFAAAeA9rbAAAEAAFEA9wBA9vbAAAEAAFEA9ybAAAEAAFEAAAuA-cnA-FBA94FAAAKA96bAABkA-EXA99jAADwA-DVA-AZAAEEA-CDAAEkAAAsAACaAAEUA-bDA-QFA-JbAABkA-PXA-MVAABcA-OjAADwAACaAAEUA-aZA-TbAAAEA-ZXA-WjAADwA-YVAAEEAACaAAEUAAA4AAB-A-iDA-hbA-gZAAAEAAAuAAFEA-mBA-lFAAAKAABIAAB-A_XhA_CBA-5nA-sFAAAKA-yZA-vbAAAEA-xpAABmAAGWA-4DA-1pAABmA-3bAABkAAGWAAAeA_BZA-8FAAAKA_ADA-_bAAAEAAFEAAGaAAAuA_WDA_PnA_MZA_HbAAAEA_JjAADwA_LpAABmAAGWA_OFAABIAAA4A_VFA_UZA_TbAAAEAAFEAAAuAABgAAAoAAAYBEMTBCHhBAinA_dZAAAkA_7RA_gfAAAYA_uBA_jFAAG2A_lbAABkA_tlA_oDAAAoA_qXAACOA_sVAAHCAAAQAABuA_6DA_xFAABIA_zbAABkA_5rA_2VAAHCA_4pAABmAABoAABwAAAABATDA_-FAABIBAIfBABbAABkBADVAAHCBAHXBAGBAAB-AAA4AAAWBASrBALbAABkBANVAAHCBARXBAQlAACOAABuAAAWAABwBAhBBAWbAABkBAafBAZFAABgAAFuBAcVAAHCBAgXBAflAACOAABuAAAWAAAABBoFBBDfBAmRAAAYBAsZBApBAAAgBArDAAAeAAAABA4BBAvDAAB-BAxbAAFmBAzVAAFkBA3XBA2lAACOAAEqAAAWBBCDBA7bAAFsBA9VAABcBBBXBBAlAACOAAEqAAAWAAAABBfRBBSBBBHDAAAoBBJZAAA4BBLbAACiBBNVAABaBBRXBBQlAACOAABuAAC8BBeDBBVZAAAeBBXbAAFsBBZVAABcBBdXBBclAACOAABuAAC8AAAABBnZBBiDAAAeBBmBBBlbAAAEAAFEAAAAAAAuBBwRBBrfAAAYBBvBBBuDAAAoAABGAABgBCAZBB7BBB4fBB1DAAB-BB3bAAAEAAFcBB6bAAAEAAFEBB_DBB-bAAAEAADkAAAABCGfBCFBBCEDAAB-AAFuAAA4AAAuBDLRBDKfBCpnBCaBBCNFAABgBCPbAABkBCRZAAAuBCTVAAFIBCVDAAAoBCZlBCYXAACsAAAQAABSBCoDBCdFAAGaBCfbAABkBChVAAFIBCjZAAAuBCnXBCmlAACsAABSAAAMAAAABDFFBC4BBCtDAAAoBCvZAAA4BCxVAABaBCzbAACiBC3lBC2XAACsAAGoAAA6BDEDBC7ZAAAeBC9VAABcBC_bAAFsBDDlBDCXAACsAAGoAAA6AAAABDJDBDIBAAAoAABeAABIAAAcBELfBD6nBDlBBDQFAABgBDaZBDTbAAAEBDZXBDWjAADwBDYVAAEEAAIGAABEBDcbAABkBDkXBDjlBDirBDhDAAHmAAFuAABOAABSAABEBD5DBDuZBDpbAAAEBDrVAAEEBDtjAADwAAIGBD4FBDxbAABkBDzVAABcBD3XBD2lAACMAABSAAAWAAA4AAAABEEBBEDZBEAFBD_bAAAEAABMBECbAAAEAABMAAAwBEKDBEJFBEIZAAAeAAAwAABeAAAAAAAcBGqRBFnfBEunBERZAAAuBETbAABkBEhhBEaFBEXBAABgBEZDAABIAAAABEgDBEdVAAFIBEfBAAB-AAAaAAAeBEtlBEsrBEpBBEmFAABgBEojAADwAACyBErXAACsAAA0AABOAABSBFahBFLFBE-BBEzZAAA4BE1DAAB-BE3bAACiBE5VAABaBE9lBE8XAACsAAA0AACuBFKDBFBZAAAsBFDbAACmBFFVAACgBFJlBFIXAACsAAA0AACuAAAABFTDBFOBAAB-BFSZBFRbAAAEAABiAAAaBFZBBFYZBFXbAAAEAADEAAAeAAAABFmZBFhBBFeFAAA4BFgbAAAEAACwBFlDBFkbAAAEAACwAAAAAAAkBGphBGSBBGHnBFsbAABkBF2ZBFvFAAA4BF1XBFyjAADwBF0VAAEEAAHMAAA0BGGlBGFrBGAFBF7DAABIBF9VAABaBF_XAADyAAA0BGEDBGDXAAHWAAA0AAAeAABwAABuBGLFBGKZAAA4AAHKBGRDBGQbBGPZAAAEAAHKAAB6AABGBGoDBGhnBGWFAABIBGgZBGZbAAAEBGfXBGcjAADwBGeVAAEEAAHMAAA0AAAaBGnFBGmZBGlbAAAEAAB6AAHKAABgAAAAAAAcAAASBULJBNGHBI3RBH4hBGxTAAASBHTnBG0fAAAcBG8BBG3DAAAABG5FAABeBG7ZAAAwAAAeBG-ZAAAwBHKFBHBbAABMBHDVAABQBHFDAABIBHJXBHIjAABUAAHqAAAOBHMbAABMBHOVAABQBHSlBHRXAAICAAAOAABCBHVfAAAcBHnBBHYDAAAABHeZBHbFAAA4BHdbAAAqAADEBHmFBHhVAABQBHllBHkXAAICAAEIAADuAAAeBHvZBHuFBHrbAAAqBHtDAAFuAAHYAABgBH3FBHyVAABQBH2lBH1XAAICAAEIAADuAABgBH6TAAASBIaZBH9bAAAqBIZnBIAfAAAuBIGFBIDBAAA4BIFDAAFuAAB-BIQBBIJDAAAABIPXBIOdBINjAAEoAACyAAFqAAFoBIYDBIXXBIWdBIVjAAEoAACyAAFiAAFeAAB-AACwBI2nBIhfBIebAACqBIgjAABsAACyBIxFBIqBBIlbAACqBInVAABQBIpjAACGAACyBIwDBItbAACqBIvjAACKAACyAAB-BI1BBI0DAAAAAAAeAAAgAAAkBKzfBJwBBI7DAAAABJZnBJMTBI_hAAAcBJBFAABgBJDbAAB6BJFZAAHKBJHVAAB2BJLlBJKXAAB0AAAOAABCBJOFAABgBJQhAAAcBJYZBJXXBJUbAAC4BJWjAABsAACyAAFoAAAeBJnTBJchAAAcBJmFBJfZAAAaBJhVAAB2BJllBJkXAAB0AAEIAADuAABIBJphAAAcBJvZBJuFBJtbAAAGAACwAABIAAAkBJyhAAAcBKYTBKFnBJ2bAAB6BKCFBJ5ZAAHKBJ7VAAB2BJ9DAABGBKBXBKAjAABsAAH4AAAOBKEZAAHKAAA4BKVFBKOZBKJbAAB8BKLjAABsBKNDAAAeAAH6BKQVAAB2BKUlBKTXAAB0AAEIAADuBKXbAAB8AADkBKkFBKdnBKcDAABGAAAoBKjZBKibBKhDAAE0AAAoAACwAAAkBKynBKxZBKwDBKpbAAC4BKvXBKudBKtjAABsAACyAACWAADYAAAoAAA4AAG2BMbnBLghBLJBBK4DAAAABLATBK7ZAAAkBK9bAAB8BK_pAABKAAGWBLCFAABeBLIZBLFpAABKBLHbAAGYAAGWAAAeBLVFBLSTBLNZAAAkBLPbAAB8BLRpAABKAAGWBLUDAABIAAAoBLfZBLYTAAAkBLeDBLbbAAGYBLdpAABKAAGWAAAoAAA4BL8FBL7TBLuBBLlZAAAaBLnbAABiBLpVAAB2BLtXBLslAACQAABCAAAOBL6DBLxZAAAeBLzbAAB8BL1VAAB2BL5XBL4lAACMAABCAAAOAAB-AAAYBMKBBL_DAAAABMJTBMIZBMHXBMEjAACeBMGVAAB2AACaAADKAAAsAAAYBMaTBMZZBMYDBMPVAAB2BMXXBMSbAAB8BMWdBMVjAACcAACaAACWAACSAAB-AAA4AAAYBMzBBMoTBMnZBMgDAAAABMkhBMjbAAB8AAFEBMmFAAAaAABIAAAuBMyhBMrDAAAABMxFBMwZBMvbAAAGAAFEAAAuAAGaAAAYBNFFBNEZBM9TBM6hBM5bAAB8AAFEBM8bAAB8AAFEBNDhBNCbBNBDAAE0AAAoAAFEAAAYAAAuAABgBRoRBPpfBOEhBNLTAAAYBNfnBNUBBNPDAAB-BNRFAABgBNTZAAAuAAAeBNWbAAESBNYZAAAuBNaVAAEOBNeXBNdlAACsAABCAAAOBNxBBNiDAAB-BNoZBNlFAAA4BNnbAAESAADEBNwFBNrVAAEOBNvlBNuXAACsAAEIAADuAAAeBODFBN8ZBN1DAAAsBN3VAAEOBN7lBN6XAACsAAA8AADuBN-VAAEOBOClBOBXAACsAAEIAADuAAAKBO4TBOfBBOIDAAAoBOWnBOLFAABgBONZAAAuBOPbAAB8BORVAAB2BOVlBOUXAACsAAAOAABCBOaZBOZFAAA4AABIBOelBOdXAACsAAEIAADuBOrnBOiZAAAuBOkbAAB8BOmVAAB2BOqlBOpXAACsAAAOAABCBO3FBOyZBOvDAAAeBOxrAAGeAADsBO2lBO1XAACsAAEIAADuAAAKBPUnBO7ZAAAuBPLDBPCBBO_bAAFEBPBjAAHiAACyBPEbAAFEBPKXBPJjBPIFAACKAAAKAACyAAEIBPTFBPOBAABgBPSlBPRXAACsAAA8AAHyAAAeBPoZBPfDBPaBBPZbAAFQAACwBPebBPdFAAE0AAAKAACwBPnFBPiBAAA4BPmlBPlXAACsAAA8AADuAABIAAAkBRnnBQmhBP9TBPuZAAAkBPwbAAB8BP0FBPzpAABKAAIQBP8BBP3VAAB2BP7lBP6XAACOAAAOAABCAAAKBQNDBQKBBQBZAAHOBQDbAAGYBQFVAAHEBQJlBQIpAABKAAIQAABCBQMFAABIAAAKBQdFBQUBBQRZAAA4BQTpAABKAAIQBQWpAABKBQcZBQZjAABUBQbbAAGYAAIWAAIQBQlBBQkZBQhjAABUBQjbAAGYAAIUAAAeAAAKBRKTBRFFBQ2DBQrZAAAeBQtBAAAoBQvbAAB8BQxVAAB2BQ1lBQ0XAACMAAAOAABCBREBBQ5ZAAA4BQ7bAAB8BQ9VAAB2BRDlBRCXBRBpAAD2AAIQAAAOAABCAAB-BRJBBRIDAAAoAACoAAAKBRmZBRhDBRYBBRPbAAFQBRRFAAA4BRXXBRWjBRVrAAFSAABwAACyAAFMBRgFBRfXBRcbAAE0BRejAACKAACyAAFMAAAKBRlBBRkFAAA4AACoAAB-AAAiAABABTMnBSFhBSEZBRtTAAAkBR5FBRwDAABIBR4BBRzfAABgBR1pAABKBR3bAAGYAAGWAAAoBSDBBSCDBR9fAAB-BR_pAABKBSBbAAGYAAGWAAEyAAAKAAAmBSxTBSwZBSbFBSKDAAAeBSUBBSNfAABgBSTXBSQjAACeBSSVAAB2AACaAABEBSafBSXjAACeBSZVAAB2AAH4AAB-BSvBBSmfBSfDAAHIBSlXBSijAACeBSkVAAB2AAH2AABEBSuDBStXBSqjAACeBSsVAAB2AACaAABEAACoAAAKAAAmBTLfBS-BBS9ZBS2FAABgBS8DBS5bAAF-BS7jAAHiAACyAAEyAAAmBTKFBTJDBTIZBTHXBTEbAAE0BTGjAACKAACyAABEAAAmAAAoAAAKAAAYBUKfBTxBBTwZBTdTBTUhBTTbAAB8AAEsBTYDBTXbAAB8AAEsBTcFBTbrAAF8AADsAABIBTlhBTgDAAB-BTkFBTjrAAF8AADsAAEyBTrDBTqbBTprAAF6AADsAACwBTvFBTurAAF8AADsAABIAAAmBUJFBUIZBT9TBT4hBT3bAAB8AAEsBT6DAAAeBT8bAAB8AAEsBUDhBUCDBUBbAAE0AAEsAAAoBUHDBUGbAAE0AACwAAAoAAAmAAAKAABABbjHBZETBWnhBVARBURfAAAYBUjBBUUDAAAoBUaZBUXnAAAkBUZFAAA4AAACBUenBUdFAAG2AAACBUilBUhXAACOAAEIAADuBUpZBUmnAAAkBUorAAEAAADsBU5FBU0nBUtDAABIBUvbAACqBUzlBUyXAACOAAEIAAHgBU4lBU3XAACOAAEIAADuBU_lBU-rBU9XAACOAAEIAADiAADgBVufBVTBBVEDAAB-BVIZBVHFAAAgAAACBVOnBVLbAACwBVNFAABgAAACBVSlBVRXAACOAAEIAADuBVfZBVWnAAAkBVcFBVZDAAAeBVbrAAEAAADsBVerAAEAAADsBVtFBVibAAFWBVsDBVlnAABIBVnVAAFUBVrlBVqXAACOAAAOAABCAAGMAAA4BWSBBWHnBV4DBVzbAACwBV1ZAAAkBV3pAAGUAAGWBV6ZAAAkBV8bAACwBWGXBWFFBWCVBWBdAAEcAAEWBWElAACOAABCAAACAAEIBWRZBWMDBWLbAAIYAAFEBWQlBWPrAAEAAADsAADuAAAuBWiFBWdZBWWnAAAkBWYDAAAeBWclBWbXAACOAAFKAADuBWhnBWgDAABIAAGMAAAuBWmZBWlnAAAkAABgAAA4BZDnBXqfBW_RBWsbAACqBWuZAAAuBW2FBWxVAABQBW1lBW0XAACsAAAOAABCBW-DBW5VAABQBW9lBW8XAACsAAAOAABCAAACBXPBBXMDBXDbAAC4BXFZAAHIBXHVAAEkBXLlBXKXAAHmAAAOAABCBXOFAABgAAACBXhFBXaDBXTZAAAeBXVbAAC4BXZlBXYXAACMAAEIAABSBXgZBXdjAABsBXfbAAC4AAH6AAGMBXpDBXoZBXlbAAC4BXnjAABsAAIAAAA4AAACBYORBX_BBX8FBXvZAAA4BXxDAAAoBXzbAACqBX1VAABQBX7lBX6XBX5pAAE4AAH8AAAOAABCBX-DAAAoAAACBYNDBYMFBYDZAAAeBYFbAACqBYHVAABQBYLlBYKXAACMAAAOAABCAAEiAAB-BY4BBYnFBYaZBYTDAAAeBYZXBYWbAAAGBYYpAAE4AAGWAAEUBYmXBYldBYeVAAEcBYklBYhDAACMBYjpAAE4AAH8AABSAAEWAAEIBY3DBY2XBYrVAAEkBYvZBYujAAEgAACaBY1lBY0dBYzjAAEgAACaAAEWAABSAAEUAAACBZCFBZBDBY8ZAAAeBZAXBY_lAACMAABSAAEIAAB-AAEiAABYBa0nBazZBZ-RBZJfAAAuBZZBBZMFAAA4BZYDBZPhAAHOBZRbAAAqBZXXBZWdBZVjAAEoAACyAAByAAA0AAACBZzDBZmFBZdhAABIBZfbAAAqBZlXBZkdBZjjAAEoAACyAAByAAA0BZyhBZpbAAAqBZxXBZsVAABQBZwdBZvjAAEoAAHoAAByAAA0AAEiBZ9FBZ2bAAAqBZ8jBZ7XBZ6dAAEoAAByAAA0AAIWAAACBaafBaNBBaCFAABgBaMDBaFhAAB-BaLXBaIbAAC4BaKjAABsAACyAAA0AAACBaZFBaYDBaRhAABIBaXXBaUbAAC4BaWjAABsAACyAAA0AAAoAADCBasBBarhBaiDBafpAAGUBahbAAGSAAGWBaqFBapXBambAAAGBaopAAE4AAGWAAA0AAACAAAYBayFBaxDBawhAABIAAAYAAAoAADCAAA-BbihBbJRBbIZBa7fBa6bAAAqAAC0Ba_BBa-bAAAqAAC0BbDDBbCbAAAqAAC0BbHFBbGbAAAqAAC0AAACAAA-BbhfBbcFBbbZBbSBBbPpAABoBbRbAAAGAAC0BbadBbZXBbYbBbXDAADAAAAoAAC0AAA0AAByAAA-BbgBBbfDAAB-AAACAADCAAGcAABYBctRBcIfBb3nBboZAAAuBb2TBbrhAAAYBbxDBbuBAAAoBbwFAAGaAAAKBb1FBb0BAABgAAAAAAACAAA-BcHhBb6TAAAYBcGZBcBFBb-BAAA4BcADAAAsAAAABcFDBcEBAAB-AAAKAAACAAA-AABYBcaTBcZhBcYnBcNZAAAkBcTBBcQDAAAoBcSFAAG2AAACBcXFBcWDAABIAAAAAAAKAABAAAAcBcshBcrnBckBBcjZBcgDAAHOBciFAAA4AAACAAA-BcqDBcpZBcoFAABIAAAKAAA-AAAAAABAAAAcBdTTBdAhBc_ZBcynAAAkBc-fBc5BBc2FAAAgBc4DAAB-AAACBc9FBc8DAAAeAAAAAAAKAABAAAAmBdSnBdRfBdKBBdJZBdGDAAHIBdIFAABgAAACAAAmBdQDBdPFBdOZAAAeAAAmAAAKAAAAAAAcAABYAAASCLmPBz_LBmgJBfJHBeARBdbTAAASBdvhBdenAABYBdgfAAAcBdoBBdjDAAAABdlFAAAKBdnZAAAmAAAeBdqZAAAmBduDBdtFAAACAABgAAHIBdxZAAAmBd_nBd0fAABABd6BBd3FAAAKBd5DAAAAAAAeBd-FBd9DAAACAAB-AAAgAAAkBemfBeVTBeEhAAAcBeGnAABABeOBBeJDAAAABeLZAAA-BeNFAAAKAABIBeQZAAA-BeUDBeTFAAACAAA4AAHOBeXhAAAcBeZnAABABelZBegBBedFAAAKBefDAAAAAABIBekDBejFAAACAAG2AAAoAAAkBe4nBephAABYBe3TBesZAAA-BeyFBevDAAACBexBAAAKAAB-Be2BBe1DAAAAAAAsAAA4AAAYBfIZBe7TAAA-BfHhBfCDBe_FAAACBfBBAAAAAABgBfGBBfFFAAAKAAGaAAAoAAAYAAAuBhpTBf6nBfNhAABYBfnRBfQfAAGcBfWFBfTBAADCBfVDAAACAAB-BfYZAAA-BfiBBfbdAAByBfdXAAA0BffbAAC0BfhDAAAoAADABfmpBflbAAC0AAAGAABoBfpZAAA-Bf3fBf0BBfxDBfuFAAACBfwbAAC0AAAqBfzbAAC0AAAqBf2bAAC0AAAqBf5bAAC0AAAqBf8ZAAA-BgyRBgXfBgGBBgBFAADCBgDDAAAoBgFhAAAYAABIBgIhAAAYBgSDBgLFAAACBgNXAAA0BgRbBgQpAAGWAAE4AAAGBgWpBgVbAAGWAAGSAAGUBglBBgaFAADCBgcDAAAoBgkhBgfXAAA0BgjbBgijAACyAABsAAC4AABIBgxFBgoDAAACBgwhBgrXAAA0BgvbBgujAACyAABsAAC4AAB-AABgBhofBhZBBhADBg3FAAACBg_bBg6jAAIWBg8XAAA0Bg-dAAByAAEoAAAqBhOFBhDhAAEiBhNbBhGXAAA0BhMVBhJdAAByBhLjAAHoAAEoAABQAAAqBhYhBhXbBhSXAAA0BhUdAAByBhWjAACyAAEoAAAqAABIBhnFBhcDAAACBhmhBhlbBhgXAAA0BhidAAByBhkjAACyAAEoAAAqAAHOAAA4AAAuBkHhBhsnAABYBjGfBijRBh6BBhxFAAEiBhzDAAB-Bh5ZBh2XAAEIBh4lAABSAACMAAAeBiMFBh9DAAACBh_XAAEUBiLVBiIZBiDlAABSBiFdAAEWBiHjAACaAAEgBiKjAACaAAEgAAEkBiaZBiPXAAEIBiRdAAEWBiZVBiUlAABSBiYDBiXpAAH8AAE4AACMAAEcBiiDBidXAAEUBihbBigpAAGWAAE4AAAGAAAeBizBBimDAAB-BioFAAEiBiyZBixbBiwVBitlAABCBivXAAAOAACMAABQAACqAAAeBi3FBi2DAAACAAAoBjFZBjEDBjDbBjCVBi9lAABCBi_XAAAOBjBpAAH8AAE4AABQAACqAAAoAAA4BjyRBjjBBjSFBjLDAAACBjNZAAA4BjRbBjQjAAIAAABsAAC4BjaDBjVZAAGMBjZjBjYbAAH6AAC4AABsBjiZBjhbBjelAABSBjgXAAEIAACMAAC4AAAeBjnDBjmFAAACAABgBjxbBjwZBjvVBjslAABCBjuXAAAOAAHmAAEkAAHIAAC4BkGbBkFZBj-FBj3DAAACBj9VBj6lAABCBj8XAAAOAACsAABQBkEVBkBlAABCBkDXAAAOAACsAABQAAAuAACqBlvRBlCfBkfBBkQFBkNZAAA4BkPnAABgAAAkBkWZBkTnAAAuBkVDAAGMAABIBkenBkdDBkalAADuBkcXAAFKAACOAAAeAAAkBkrnBkiZAAAuBkoDBkllAADuBknrAADsAAEABkqbAAFEAAIYBk7DBk6ZBk5bBkwXAAEIBkyFAAACBk2VBk1lAABCAACOBk4dAAEWAAEcAACwAAAkBlBbBlAZBk_pAAGWAAGUAAAkAACwBleBBlTZBlGFAAA4BlSbBlJDAAGMBlRnBlQVBlNlAABCBlPXAAAOAACOAAFUAABIAAFWBldnBlYFBlXrAADsAAEABlcDBlbrAADsAAEAAAAeAAAkBluDBlrZBlmnBljlAADuBllXAAEIAACOBlqbBlpFAAACAABgAACwBltFAAACAAAgAAB-BmffBmOBBmJZBl6FBl1lAADgBl3rAADiBl5XAAEIAACOBmAnBl9lAADuBl_XAAEIAACOBmIDBmHbBmElAAHgBmGXAAEIAACOAACqAABIBmNnBmMrAADsAAEAAAAkBmeDBmZZBmWnBmTlAADuBmVXAAEIAACOBmYFAAACAAG2BmdnBmcFAAACAAA4AAAkAAAoAAAYBtmHBpFRBninBmlfAABABm_BBmoFAAAKBmqZAAAmBm2TBmxhBmuDAAAoBmwbAACwAAE0BmzDAAAoBm1bAAEsAAE0Bm8hBm7DBm6bAAEsAAB8AAAeBm-bAAEsAAB8BnBZAAAmBnVTBnOhBnJDBnGFAABIBnIrAADsAAF8BnLbAACwBnNrAADsAAF6BnUDBnRFAAEyBnTrAADsAAF8AAB-BnfhBncDBnZFAABIBnbrAADsAAF8BnebAAEsAAB8BnhbAAEsAAB8BoqhBn_TBnmfAAAYBn0BBnpFAAAKBnrDAAAoBntZAAAmBnvXAABEBnzbBnyjAACyAACKAAE0Bn2ZAAAmBn-FBn5DAAEyBn9bBn8jAACyAAHiAAF-AABgBoBZAAAmBoXFBoEBAAAKBoOfBoHDAACoBoJXAABEBoNjBoMVAACaAAB2AACeBoWDBoRXAABEBoVjBoUVAAH2AAB2AACeAAHIBopDBogBBobfAAB-BofjBoeVAAH4AAB2AACeBoofBojXAABEBonjBomVAACaAAB2AACeAABgAAAeBosZAAAmBpETBo5FBowBAAAKBoyDAAEyBo4fBo3pBo2bAAGWAAGYAABKAAB-BpDDBo8BAAAoBpCfBpBpBpAbAAGWAAGYAABKAABgAABIAAAkBrFfBpInAABABqKhBpnTBpMZAAAiBpSDBpPBAAB-BpRFAACoAAA4BpcBBpVFAAAKBpXXAAFMBpbbBpajAACyAACKAAE0BpmbBplFBpgXAAFMBpijAACyBpkrAABwAAFSAAA4AAFQBptFBpqBAAAKBpsDAACoAAAoBp9DBpwBAAB-Bp8ZBp7bBp6VBp1lAABCBp3XAAAOBp5pAAIQAAD2AAB2AAB8AAA4BqJZBqIBBqHbBqGVBqDlAABCBqFXAAAOAACMAAB2AAB8AAAoAAAeBq0TBqlDBqWFBqPBAAAKBqRZAAAeBqVjBqUbAAIUAAGYAABUBqgBBqfpBqaZAAIQBqejBqdbAAIWAAGYAABUAABKBqkZBqjpAAIQAABKAAA4BqpBBqoFAAAKAABIBqzZBqybBqxVBqulAABCBqwpAAIQAABKAAHEAAGYAAHOBrEZBrDbBrAFBq5BAAAKBq_VBq8lAABCBq-XAAAOAACOAAB2BrCpAAIQAABKAAB8AAAkBsrhBr4TBrdnBrKZAAAkBrUDBrNFAABIBrTBBrQlAADuBrSXAAA8AACsAAA4BraBBrXbAACwBrZFAAAKAAE0BrcbAACwAAFQBr3ZBroDBrhFAAAeBrnBBrklAAHyBrmXAAA8AACsAABgBryBBrxbBrsXAAEIBrujAACyBrwFAAAKAACKAAFEBr2bBr1jAACyAAHiAAFEAAAuBsSBBsHnBr8FAAAKBsCZBr_lAADuBsBXAAEIAACsBsGDBsFrAADsAAGeAAAeBsRZBsQbBsPVBsMlAABCBsOXAAAOAACsAAB2AAB8AAAuBsqDBsdnBsaZBsXlAADuBsZXAAEIAACsBscFAABIAAA4BspFBsoZBsnbBsmVBsjlAABCBslXAAAOAACsAAB2AAB8AAAuAABgAAAoBtlTBtSnBtBBBswFAAAKBs4ZBs3VBs0lAADuBs2XAAEIAACsAAEOBtADBs_VBs8lAADuBs-XAAA8AACsAAEOAAAsBtRDBtMZBtFFAAAeBtLVBtIlAADuBtKXAAEIAACsAAEOBtQFBtPbAADEAAESAAA4AAB-BteBBtdbBtcZBtbVBtYXAAAOBtalAABCAACsAAEOAAAuAAESBtkDBtjFBtiZAAAeAAAuAABgAAB-AAAYBx2RBv7fBuUnBt9BBtsFAABgBtuZAAAuBt2TBtxhAAAYBtzbAAFEBt1DAAAoAAE0Bt6hBt5bAAFEAAB8Bt8bAAFEAAB8BuJTBuAhAAAYBuIDBuDFAAGaBuFZAAAuBuHbAAFEAAAGAAAABuLZAAAuBuTDBuQhBuPFAABIAAAaBuSbAAFEAAB8AAAABvQhBu1FBuoBBuZTAAAYBubZAAA4BudDAAB-BunVBugXAACSBumbBujdAACWBuljAACaAACcAAB8AAB2Bu0DBurTAAAYButZAAAsBuvXAADKBuzjBuyVAACaAAB2AACeAAAABu3TAAAYBvFBBu6DAAB-BvEZBvDbBvCVBu_XAAAOBvBlAABCAACMAAB2AAB8AAAeBvPZBvObBvNVBvKXAAAOBvMlAABCAACQAAB2AABiAAAaBvoBBvdFBvUZAAA4BvcTBvXDAAAoBvbbBvapAAGWAABKAAGYAAAkBvhTBvgDAAAoAABIBvnZBvmbBvlpAAGWAABKAAB8AAAkBv6DBvzTBvyFBvtZAAAeBvxpBvwbAAGWAAGYAABKAABeBv5ZBv4bBv3pAAGWAABKAAB8AAAkAAAABw_BBw-hBwZTBwOFBwBnAAG2BwDZAAA4BwFDAAAoBwNbBwIXAADYBwKdAACWBwMjAACyAABsAAC4BwWnBwRZAAAkBwTbAACwBwVDAAAoAAE0BwYDAAAoAABGBwtnBweFBwdbAADkAAB8BwmZBwlVBwilAADuBwkXAAEIAAB0AAB2BwsbBwrjBwqDAAH6AAAeAABsAAB8Bw9bBwyFBwxZAAA4AAHKBw8ZBw7VBw6DBw3XAAAOBw5jAAH4AABsAABGAAB2AAHKAAB6AAAcBx1DBxYnBxLTBxKhBxFZAAAkBxHFAABIBxJbAACwAAAGAAAcBxXhBxOFAABIBxWZBxVVBxSlAADuBxUXAAEIAAB0AAB2AAAaAAAcBxmTBxlFBxkhBxdZAAAeBxfXAAFoBxjbBxijAACyAABsAAC4AAAcAABgBx0hBxzFBxybBxxZBxwVBxtlAABCBxvXAAAOAAB0AAB2AAHKAAB6AABgAAAcAAAABy2hBy1TByWZBx7nAAAkByRfByCFBx_BAAAgByBDAAAeAAAAByKBByFDAAB-ByJbByIjAACyAACKAACqByQbByPVByOjAACyAACGAABQAACqByVbByUjAACyAABsAACqBy0bByZnAACwByzfByuFBylBByeDAAB-BygXAAFeByidAAFiBykjAACyAAEoBytDByoXAAFoByqdAAFqBysjAACyAAEoAAAAByyBByxDAAB-AAFuAAA4AAAuAAAqAAASBz-TBzdnBzcfBzLBBzEZBy9FAABgBzDVBzAlAADuBzCXAAEIAAICAABQBzGFAABgBzKbBzJDAAHYAAFuAAAqBzbDBzWZBzPFAAAeBzVVBzSlAADuBzUXAAEIAAICAABQBzaFBzZbAADEAAAqAAA4AAAAAAAcBz9fBz2BBz1ZBzqFBzpbBzoVBzllAABCBznXAAAOAAICAABQAABMBz0bBzzVBzyDBzvXAAAOBzxjAAHqAABUAABIAABQAABMAAAwBz8DBz7FBz6ZAAAeAAAwAABeAAAAAAAcAAASCC9JB7UHB2hTB0ERAAASB1IfB0HhAAAcB0fBB0KDAAAAB0SnB0NFAABgB0PZAAHKB0RbAAB6AAAEB0eFB0VZAAAaB0dbB0YXAAA0B0cjB0bVAAHMAAEEAADwAAAEAABIB0rnB0oFB0jDAABGB0lbAAB6B0nZAAHKAAAEB0qZAAHKAAA4B1HbB0-ZB0vlAABuB0xrAABwB03FB00DAAAeB02XAAA0AAHWB09DB08VB07XAAA0AADyAABaAABIB1GFB1BXAAA0B1FjB1EVAAHMAAEEAADwAAA4AABkB2CnB1XhB1MZAAAkB1SBB1PDAAAAB1RbAACwAAAEB1WFB1VbAACwAAAEAAA4B1nFB1gDB1bBAAAAB1dZAAAeB1fbAADEAAAEB1mBB1jZAAAaB1lbAABiAAAEAAB-B11BB1qDAAAAB10ZB1zbB1yVB1vlAACuB1xXAAA0AACsAACgAACmAAAsB2BZB2ADB1_bB1-VB17lAACuB19XAAA0AACsAABaAACiAAB-AAA4B2gZB2fbB2ShB2HlAABSB2JrAABOB2NBB2MXAAA0AACsB2RFB2QjAACyAADwAABgB2aFB2VDAAAeB2ZVB2YBAAAaAAB-AAFIB2eBB2dDAAAAAABIAABgAABkAAAuB4nhB3kRB2lfAAAcB23nB2uBB2pDAAAAB2rFAABeB2tZAAAwAAAeB2wZAAAwB20FB2zbAABMAAAEB22bAABMAAAEB3NBB26DAAAAB3GZB29FAAA4B3FbB3EVB3BXAAAWB3DlAABSAACMAABcAABkB3MbB3LVB3KjAAIGAADwAAEEAAAEB3jFB3aZB3ZbB3SXAABEB3UlAABSB3WrAABOB3YDAAFuAAHmAABkB3ibB3dXAABEB3hjB3gVAAIGAAEEAADwAAAEAABgB3mfAAAcB4InB3tFB3qDAABIB3sBAABeAAAoB37BB3wDAAAAB36ZB35VB34bB31lAAA6B33XAAGoAACsAAFsAABcAAAeB4HDB4GZB4FVB4EbB4BlAAA6B4DXAAGoAACsAACiAABaAAA4AAAoB4YBB4LDAAAAB4XFB4WbB4VVB4UZB4RXAAAMB4TlAABSAACsAAAuAAFIAABkAAGaB4mFB4lbB4kZB4jVB4iDB4flAABSB4hXAAAQAACsAAAoAAFIAAAuAABkAABgB6NnB5IFB5BRB4yZB4tfAAAuB4vBAAA4B4xDAAFuAAB-B44BB41DAAAAB43bAADkAAAEB48fB47bAAFEAAAEB5ADB4_bAAFcAAAEAAB-B5HfB5EBAABgB5GDAABGAAAoAAAYB5ufB5TRB5MZAAAuB5SDB5PBAAAAB5RbAAFEAAAEAAAeB5hBB5WDAAAAB5gZB5fbB5eVB5bXAAC8B5dlAABuAACOAABcAAFsAAAeB5tDB5sZB5rbB5qVB5nXAAC8B5plAABuAACOAABaAACiAAA4AAAoB6MRB6HZB58BB5zDAAAAB57bB56VB53XAAAWB55lAAEqAACOAABcAAFsB6GDB6FbB6EVB6BXAAAWB6DlAAEqAACOAAFkAAFmAAB-B6LBB6KDAAAAAAAeAAAgAAAYB7TZB62RB6fDB6SBAAAAB6ebB6bfB6aVB6XXAAAWB6ZlAABuAACOAAHCB6dFAAFuAABgAABkB61FB6sfB6jrAABwB6rbB6qVB6nXAAAWB6plAABuAACOAAHCAABkB60bB6zVB6wXAAAWB6yBAAA4AAB-AAHCAABkAABIB7SfB7FBB66DAAAAB7EFB7DbB6-rAABwB7CVB7BpAABoAABmAAHCAABkAABIB7RFB7QbB7JlAABuB7PDB7OXB7NVAAAQAAHCAACOAAAoAABkAAG2AAAYAAAkB_eRB9pfB8ITB7ZhAAAYB7vBB7cDAAAoB7knB7fFAABgB7hZAAAuB7jbAAFEAAAEB7oZB7nFAAA4AABIB7ubB7tjB7spAAGWAABmAADwAAAEB75nB7yZAAAuB74FB71DAAGaB73bAAFEAAAEAAAKB8HFB8CZB79DAAAeB8BpB8AbAAGWAABkAABmB8GbB8FpAAGWAABmAAAEAAAKB88hB8VnB8QDB8NBAAB-B8PFAABIAAAKB8SbAAFEB8UZAAAuAAAEB8tBB8YDAAB-B8kFB8bZAAA4B8jbB8eXAAEUB8ijB8hVAACaAAEEAADwAAAEB8sbB8nXAAEUB8rVB8qjAACaAADwAABcAABkB87FB86bB8xXAAEUB85jB80VAACaB84ZB83DAAAsAAEkAAEEAADwAABkAAAKB9MnB8_ZAAAuB9HDB9EBB9DbAAFEAAAEB9GbAAFEAAAEB9LFB9KbAAFEAAAEAAAeB9oZB9fDB9WBB9VbB9SXAAHSB9UlAAHgAACOAABkB9ebB9dFB9cVB9bjAACaAADwAAHCAAAKAABkB9nFB9iBAAA4B9mbB9lpAAGWAABmAABkAABIAAAkB_dnB-ohB95TB9uZAAAkB90BB9xDAAAoB9zbAACwAAAEB94FB93bAACwAAAEAAAKB-JDB-GBB99ZAAHOB9_FAABIB-BdAAHUB-FjB-EVAAH4AAEEAABsB-IFAABIAAAKB-bFB-QBB-NZAAA4B-PbAADkAAAEB-ajB-ZVB-YbB-VlAAA6B-XXAAGoAAHmAAIYAAEkAABsB-nBB-mZB-lVB-kbB-hlAAA6B-jXAAGoAAIMAAFsAABcAAAeAAAKB--TB-5FB-yDB-tZAAAeB-vBAAAoB-xbAADEAAAEB-4BB-1ZAAA4B-3bAADkAAAEAAB-B-9BB-8DAAAoAACoAAAKB_cZB_XDB_MFB_LbB_EBAAA4B_GlAACIB_KXB_JVAAAQAAFUAACOAAFWB_WBB_PXAAHSB_VjB_UlB_TpAAFOAAB4AACOAABsAAAKB_bBB_aFAAA4AACoAAB-AAAiAABACBYnCADhCACZB_jTAAAkB_zDB_mFAABIB_yBB_pfAAB-B_xVB_wbB_tlAAA6B_vXAAGoAACsAACqAABQAAAKCABFCAABB_3fAABgB__VB_-bB_7lAAA6B_9XAAGoAACsAACqAABQAAAoAAEyAAAmCA5TCA4ZCAVDCAIFAAAeCAUBCALfAAHICATbCASVCAPlAACuCARXAAA0AACsAABQAACqAAAKCArFCAiBCAZfAABgCAhbCAgVCAdlAACuCAfXAAA0AACsAABQAACqCAqjCApbCAmlAAGQCAoXAAA0AAHWAACqAAH0CA3BCA2fCA1VCA0bCAxlAACuCAzXAAA0AAHsAACqAABQAACoAAAKAAAmCBXfCBIBCBHZCA-FAABgCBGDCBFjCBClAAGACBEXAAGCAACOAAFyAAEyAAAmCBWDCBVZCBUFCBTbCBOlAACICBSXCBRVAAAQAABQAACOAACqAAAKAAAmAAAoAAAYCC8fCC7bCB8TCB7ZCBihCBfrAABOCBhjAACyAADwCBqDCBnBCBmjAAIWAADwCBpFAAAeAAAKCB6FCBxBCBurAAF8CBwXAAA0AAEwCB5jCB4pCB1lAAGQCB3XAAA0AAHWAABmAADwAABIAAAmCCahCCJBCCADAAB-CCIFCCHZCCErAABOCCGpAABoAABmAAAmAAEyCCZFCCYVCCXjCCWDCCVZCCQlAABSCCSXAAAQCCUrAABOAAEwAAAmAAAoAADwAABQAAAKCCsFCCrZCCqjCClDCCkVCChXAAAQCCjlAAGEAACOAABQCCpBCCopAABoAABmAAAoAADwAAAkCC6DCC5BCC4jCC3ZCCylAAGACC2VCC1XAAGCAACOAABQAAAkAADwAAAKAABIAABkAABACJ7HCG8TCFFhCD2RCDDfAAAYCDXnCDMBCDHDAAAoCDJZAAAkCDLFAAG2AAACCDOZAAAkCDUFCDRDAABICDTbAACwAAAECDWbAACwAAAECDlBCDaDAAAoCDgZCDdrAAEACDfFAAA4AAACCDkbCDjjAACyAADwAAAECD1FCDwZCDprAAEACDrDAAAeCDvbCDujAACyAADwAABkCD0bCDzjAACyAADwAAAEAABgCEgfCEJBCD6DAAB-CEAnCD9ZAAAkCD_FAABgAAACCEEZCEDFAAAgAAACCEIbCEHjAACyAADwAAAECEZZCEMnAAAkCEUFCEPrAABwCETbCESjAACyAADwAABkCEYbCEXjAACyAADwAABkCEfbCEcnAACwCEejAACyAADwAAAECEwnCEjZAAAkCErBCEoDCEnbAACwAAAECEqbAACwAAAECEvFCEuDAABIAAGMAAA4CE-BCE9ZCE4DCE3bCE2jAACyAADwAABkCE8bCE7jAACyAADwAABkAAAuCFEbCFDZCFCjAACyAADwAAAuAABkCG7nCFqRCFVfCFKZAAAuCFQDCFNBAAAoCFPbAAFEAAAECFUFCFTbAAFEAAAEAAACCFlFCFeBCFZDAAAoCFbZAAA4CFdbAADkAAAECFkDCFhZAAAeCFjbAADEAAAEAAB-CFpBCFoDAAAoAAACAAEiCGOBCF3fCF0DCFvFAABgCFxZAAHICFzbAAHYAAAECF2FAABgAAACCGDDCGCVCGBbCF8FAADECF-XAAA8CGAlAAEmAACsAAESAAEOCGNFCGMVCGLbCGIXAAEaCGKlAACEAACsAAESAAEOAAACCGyfCGjDCGWFCGTZAAAeCGVbAADEAAAECGiZCGhjCGalAABuCGgVCGfXCGebAAC8AACiAAHQAABaAABUAAA4CGxFCGwZCGvjCGolAABuCGuVCGtXCGsbAAC8AAHGAAHWAAHEAABUAAGMAAACCG6FCG5DCG2ZAAAeCG4bAADEAAAEAAB-AAEiAABYCI8nCH3RCH2ZCHBfAAAuCHRBCHEFAAA4CHQDCHHhAAHOCHPbCHOVCHLXAAAWCHNlAAEqAACOAAB2AAB8AAACCHpDCHeFCHVhAABICHdbCHcVCHZXAAAWCHblAAEqAACOAAB2AAB8CHohCHnVCHiXAABECHmbCHllAAEqAAHcAAB8AAB2AAEiCH1FCH0bCHzVCHuXAAAWCHyhCHxlAAEqAAHmAAB-AAB2AAB8AAACAAA-CIbfCIKBCH7FAABgCIJDCH-hAAB-CIIZCIHbCIGVCIDXAAC8CIFlAABuAACOAAB2AAB8AAA-AAACCIaFCIZZCIYDCIPhAABICIXbCIWVCITXAAC8CIVlAABuAACOAAB2AAB8AAAoAAA-AADCCI7hCI2BCIpDCIoZCInVCImbCIjlAAG0CIlXAAGyAACsAAB8AAB2AAA-CI1FCI0ZCIzVCIybCIvXAAAMCIxlAACEAACsAAB8AAB2AAA-AAACCI6DCI5FAABIAADCAAAoAAAYCJ6hCJbRCJabCJZZCJGfCJDrAABwCJFXAABEAADqCJQBCJNDCJKXAABECJMjAAH6AADwCJPFAAA4AAACCJYFCJTXAABECJXjCJWrAAHaAADqAADwAABgAAA-AABkCJ5fCJ4bCJpBCJgDAAB-CJoFCJnZCJkrAABwCJmpAABoAABmAAA-AAACCJ3FCJ2ZCJ1VCJwXCJvDAADoAAAoCJ0jCJzrAABwAADqAADwAAB2AAA-AADCAABkAAGcAABYCK_nCKoRCKNfCKAZAAAuCKMTCKDhAAAYCKHDCKGbAAFEAAAECKLFCKKBAABgAAAAAAACAAA-CKnhCKaTCKRZAAAkCKVBCKUbAACwAAAECKZFCKYDAABIAAAAAAAKCKiBCKhZCKeDAAHOCKgFAAA4AAACAAA-CKmDCKlFAABIAAAKAAAAAAAcCK-TCKthCKsZAAAkAAAmCK9fCK2BCK1ZCKyDAAHICK0FAABgAAACAAAmCK8DCK7ZCK6FAAAeAAAKAAAmAAAAAAAcAAASCLlhCLSTCLRfCLERAAAYCLQbCLPZCLKBCLJjAACyAADwCLOFCLNjAACyAADwAAAKAAAmAABkAABACLkfCLjRCLibCLhZCLcBCLZDAAB-CLbFAAA4AAACCLgFCLfDAAAsAAAAAAAKAAA-AABkAAASAABAAABYCiQLCV_JCN-HCMnTCLsRAAASCMKfCLvnAABACLxhAAAcCMDFCL0BAAAKCL2DAAACCL-VCL5jAAHMCL9XCL8ZAAA-AAHOAACkCMCXCMBZAAA-AAHOAAAICMHBCMGDAAAAAABICMJZAAA-AAA4CMMZAAA-CMmnCMPbAAC0CMlXCMaFCMZlCMUBAAAKCMWDAAACCMYhAABYAAB-AAGKCMkpCMjlCMehAABYCMiBCMhDAAAAAAAsAAA4AAGKAAGWAAEQAAAuCNNhCM8RCMrnAABYCMtfAAAcCM1BCMwDAAAACMyFAAAKCM0ZAAAmAAAeCM3ZAAAmCM7DCM6FAAACAABgAAHICM-fAAAcCNAnAABYCNIBCNHbCNEDAAAACNGFAAAKAAGaAAFECNMDCNLFAAACAABgAAAoCNlZCNQRAAAmCNkfCNbBCNUFAAAKCNWnAABACNabCNZDAAAAAABIAACwCNdnAABACNjbCNiDCNhFAAACAAG2AAAoAACwAAAYCN9nCNofAABACN8RCNxBCNsbAAEsCNwXCNvrAAEwAAEAAAEQCN7FCN0bAAEsCN6XCN5jCN4pAAEuAAC2AACyAAEQAAAgAAAYAAAkCTSRCQRfCPMBCOLTCOEFAADCCOGnAAGcCOIhAAAYCOKDAAAoAABICOlhCOOFAAEiCOQDAAB-COSnAABYCOeXCOdbCOWpAAGWCOYlAACsCOcVCObjAACaAADMAAA2AADECOkbCOjVCOijAACaAACkAAAIAADECO5ZCOoFAAA4CO0bCOrnAAAuCOxXCOulAACsCOwDAAGMAABICOzDAAGMAABICO4XCO3nAAAuAACwAAEQCO9bCO8nAAFEAAAkCPLXCPKnCPBFAABgCPJjCPEVAACaCPIdCPHlAACsAAA2AAEMAACyAAAkAAEQCPinCPPTAAGcCPdDCPSbAAFECPUhAABYCPWZAAAuCPcXCPbjCPaFAAACAAAGAACyAAEQCPfhAABYCPhbAAFEAAIYCPuDCPlFAAACCPtpCPobAAGWCPsXCPrlAACsAACEAAEQAAE4CQGhCPxTAAAYCQFXCQAFCP_VCP-bCP3pAAGWCP9dCP6jAACaCP8lAACsAADMAADGAAIYAAEkCQEbCQDlAACsAACEAADEAAA8CQMTCQLpCQKbAAGWAAGSAAGUCQQbCQPpAAGWAAGUAACwCSDBCQ2TCQVFAADCCQhhCQYZAAA-CQcbCQbjAACyAABsCQgXCQflAACOAABuAAEQCQrbCQqjCQppCQmnAAC0CQoDAAAoAABIAAB4AABsCQ1XCQuDAAAoCQ0nCQzpCQyjAAC-AABsAAB4AABIAAEQCRYhCRXjCRCFCQ7bAAIACQ9VAAH-CRBXCRAlAAHQAAA2AAAICRMDCRFVAAH4CRHbAAH6CRLXCRKlAAHWAAA2AAAICRWpCRPnAABYCRVbCRUlCRTZAAH8AAAeAABuAAC4AAB4AABsCSCbCRtZCRsXCRdFAAA4CRrVCRqpCRpjCRiDAAGMCRodCRnlCRmrAAAyAABwAABuAAFYAABsAAB4AAFUAAFMCSBpCSAlCR_XCR-rCR1FCR0nAADkAAAkCR9VCR8DCR7dCR6jAAAyAABsAAFYAAAeAAFUAABwAAFMAABuAAB4AAFWCSjTCSUnCSHhAABYCSTDCSKFAAACCSSpCSPXCSOjAAC-AABsCSRbAAC0AAEQAAB4AAB-CSiFCSXDAAACCShhCSgpCSbZAAA-CSfbCSejAACyAABsAAC4AAB4AAB-AABgCTBDCSqhCSnFAAACCSpnAABYAABgCTAbCStFAAACCS_ZCS-nCS9VCS8XCS7pCS6jCS5dCS4lCS3rAAAyAABwAABuAAFYAABsAAB4AAFMAAFUAABgAAAgAAFWCTRhCTEnAABYCTQbCTPFCTOVCTNXCTMpCTLZAAH8AAHIAAB4AAA8AAEkAABgAAC4AAB-CVWfCUBTCTWZAAA-CUAbCTZnAAC0CTvBCTuVCTjjCTeDAAHqCTgFAAHoCTihAACyAABICTtXCTslCTnDAAHmCTpFAAHcCTrhAACOAABIAADMAABEAABQCT_FCTyDAAACCT-hCT9XCT8VCT7dCT4jAACyCT6lAACOAADMAABWAABQAABEAAHOAAA4AAAqCUhhCUSBCUFFAAEiCURbCUIDAAB-CUKnAABYCUQXCUPpCUOZAAH8AAAeAAE6AABEAACqCUgDCUVFAAACCUfbCUYnAABYCUeXCUdpCUcZAAH8AAA4AAE4AABEAACqAAAoCU9BCU8bCU7rCU6XCUvFCUupCUpZAABoCUtVCUsnAABgAAAkAABQAAF2CU5lCU4pCU3VCU2jCU1dAAAyAABWAAFyAABQAAF2AAFwAABEAAF0AACqCVVDCVUbCVBFAAACCVTnCVSZCVRVCVQXCVPpCVOjCVNdCVMlCVLrAAAyAAF0AAFwAABWAAFyAAF2AABEAABQAAA4AAG2AACqAAAoCV-bCVdTCVaZAAA-CVcnAAC0AAAuCV9hCVwDCVvVCVurCVjnAABYCVlFAAACCVtBCVsXCVrpCVqZAAH8AAAuAAB4AABEAABgAABwAABQCV8BCVznAABYCV7FCV6VCV5ZCV4pAAH8AAB4AAAuAABQAAGaAAAoAAAYAACqCdFHCaYhCX_TCWofCWFZAAAiCWNDCWIFAACoCWKRAAAYCWMBAAB-AAA4CWhbCWQnAABACWSRAAAYCWeFCWVBAAAKCWdXCWYlAACOCWcVCWbjAACyAADMAAA2AAHSCWgjAACyAACKCWnFCWkRAAAYCWmBAAAKAAFQAAE0CXYDCW_RCWsFAAEyCWuZAAAmCWwBAAAoCW0bCWznAACwAABgCW-XCW9pCW4lAACOCW8nCW7jAAEuAADMAABgAABoAAEQCXPZCXKbCXDnAAAkCXFjAACyCXJXCXIlAACOAADMAACkCXOXCXNnAAAkAAFEAAEQCXTbCXSnAACwAAAuCXXXCXWlAACOAAGKAAEQCXqBCXhbCXcnAACwCXeFAAAKCXgjAACyAACKCXnZCXkRAAAmCXmpAAC2AAGWCXpFAAAKAAE0CX6RCX5jCXubAACyCXwZAAAmCX4FCX3rCX2XCX1lAACOAAHgAAEQAAF6AAE0AAHiCX-bCX9jAACyAAHiAAHGCZHRCYMfCYDZAAAmCYLbCYGnAABACYKjCYJVAACaAAB2AACeAAB8CYwDCYvXCYcBCYRFAAAKCYbbCYaVCYVjAAH4CYXZAAAmCYZnAAEsAACeAAB2AAB8CYudCYfZAAAmCYpFCYinAABICYklAAHsCYoVCYnjAAH2AACeAAA2CYtrCYsnAAEwAABgAAF8AAByAAA0CY6BCYzFAAAKCY5bCY2nAAEsCY4ZAAAmAAAeAAB8CZGbCZFjCY-nAAEsCZEFCZDVCZCZAAAmAAHIAAB2AABgAAHiAAB8CZnfCZYBCZLFAAAKCZNDAAB-CZPnAABACZXbCZWXCZVpCZUZAAIQAAAeAAD8AAA0AAB8CZmDCZbFAACoCZdnAABACZlbCZkXCZjpCZiZAAIQAAA4AAD2AAA0AAB8AAAoCZ7BCZ6bCZ5VCZ4rCZ3jCZuFAAAKCZ2lCZ1pCZ0XCZzdAAAyAAByAAA0AAGgAAGkAAGmAAGiAAB2AAB8CaXDCaWbCaVjCaUrCaTVCaKFCaJXCaIdCaHlCaGpAAAyAAGgAAGkAAByAAA0CaSpCaRlCaQXCaPdAAAyAAByAAA0AAGkAAGgAAB2AAGiAAGmAAB8AAAoCcwTCbNRCa2nCadfAABACapBCagFAAAKCaibAAEsCaoXCanpCamjAAEuAABUAAC6AAEQCa1DCasFAAEyCa0pCaxXCawjAAEuAABUCazbAAEsAAEQAAC6AAB-CbCDCbBpCbAbCa7fAAGWCa9FAAEyCa_BAAAoAABgAAGYAABKCbMFCbFBAAAKCbLfCbKpCbJbAAGWAAGYAABKAAB-AABICbzfCbQnAABACbgDCbfpCbebCbdjCbWFAAIUCbYBAAIWCbcVCbbZAAIQAAA4AAIOAABUAAGYAABKCbkBCbjFAAAKAABICbybCbxFCbwpCbvVCbuXCbtdCbsZAAIQAAHOAAHUAAHSAAHEAABKAABIAAGYCcTBCcSbCcRVCcQpCb5FAAAKCcPjCcEnCcDXCcCrCcBdCcAlAAAyAABSAAEYAABOAAEUCcODCcNdCcMXCcLrCcKlAAAyAABSAABOAAEUAAEYAABIAABUAAC6AAEOAAESCcvDCcubCctVCcspCcfFCceXCcbnAADECcdZAAAeAAAuAAEUCcrZCcqXCcpdCcojCcnlCcmrAAAyAABOAABSAABUAAEYAAEUAAA4AAC6AAEOAAESAAB-Cc6RCc1nCc0bAAEsAAB8Cc5bCc4ZAAAmAAAkAAB8CdEfCc9nAABACdDbCdCZCdBpAAIQAABKAAAkAAB8AAAYCgRRCeefCdxhCdKTAAAYCdeBCddbCdOnAAFECdQDAAB-CdYFCdTZAAA4CdXVCdWjAACaAACeAAB2CdcXCdblAACsAACIAAA0AAB8CdwDCdvbCdinAAFECdqFCdpVCdmjAACaCdoZAAAsAACeAAB2CduXCdtlAACsAACEAAA0AAB8AAAACeJnCeGTCd9BCd2bAAFECd4ZAAAuCd8XCd7lAACsAABSAAEQCeFDCeAbAAFECeEXCeDlAACsAABSAAEQAAAACeIbAAFEAAB8CeZTCeQBCePpCeObAAGWAAGYAABKCeYDCeXFCeWpCeVbAAGWAAGYAABKAABeAAAACedbCecpAAGWAABKAAB8CfGTCfFhCe0BCernCekbAACwCemZAAAkCeqXCeplAACOAABuAAEQCetDAAAoCezFCeybCexjAACyAABsAAC4AABGCfEDCe9nCe4ZAAAkCe6bAACwCe8FAABIAAAGCfDFCfCbCfBjAACyAABsAAC4AABgAAAAAAAcCgQhCfpBCfobCfnjCfMDAAH6CfYFCfXVCfWrCfVXCfSnAADkCfUZAAA4AAHKAAA0AABwAAB2CfmnCflVCfkpCfjXCfirCfhdCfglAAAyAABuAAByAABwAAA0AAB4AAB2AABGAABsAAB8CgPDCgObCf7FCf6VCf5jCf4pCf3XCf2rCf1dCf0lAAAyAABuAAByAABwAAA0AAB4AABsAAB2CgNnCgMVCgLZCgKXCgJpCgIjCgHdCgGlCgFrAAAyAABwAABuAAByAABsAAB4AAA0AAAaAAB2AABgAAB8AAAAAAAcCiPTChKhChJbChGfCgvBCgYDAAB-CggZCgbFAAAgCgdnAAAkCgfjAACyAACKCguXCgtFCgsVCglnAABgCgrdCgojAACyCgqlAACOAADMAABWAABQAAFuAABEChFDCgynAACwChAFCg1ZAAAeCg_XCg-VCg9dCg6jAACyCg8lAACOAADMAABWAABQAABEChEXChDlAACOAACEAABEAAAAChIjAACyAABsAACqCiOfChtBChsbChhnChQDAAHYChgVChfpChUFAABgCheXChdjChcrChbdChalAAAyAABSAABWAABOAABUAABEAAC6AABQChrpChqjChlDAAIWChpFChoZAABoAAAwAABIAABUAABKAACqCiNDCiCnCiBXCiAbCh_VCh-pCh1FAADECh9jCh8rCh7dCh6lAAAyAABSAABWAABOAABUAAC6AABQAACqAABECiMbCiLFCiKpCiJVCiIZAAAeAAAwAABQAABKAABeAABMAAAAAAAcAAASCyanCoBRCmQZCiVfAAAuCj3hCiYTAAAkCjIHCibJAAAwCihBCieDAAHOCigFAAA4AAACCi1DCikFAABICi0VCizXCiydCixjCiwpCivbCiulCitrAAAyAADiAADgAAB8AADcAADaAAByAAA0AAB2CjHFCjGjCjFVCjEbCjDpCjCXCjBdCjAlCi_rAAAyAAHkAAHgAAByAAA0AAHeAAB8AAB2AAHiAAACCjeBCjLDAAHOCjNFAAA4CjdVCjcXCjbbCjadCjZjCjYpCjXlCjWrAAAyAABwAABuAAB4AABsAAFqAAFsAAFoAABcCjiDCjhFAABIAAAKCj2JCj1FCj0VCjzXCjybCjxpCjwjCjvdCjulCjtrAAAyAABwAABuAAIKAABsAAB4AAIYAAA8AAEkAAAKAAAACkzFCkWHCj_JCj8BAAA4Cj-DAAFuAAB-CkBBAAA4CkVDCkETAAAeCkUXCkTdCkSjCkRVCkQpCkPbCkOlCkNrAAAyAABOAABSAAB8AAC6AAB2AABUAAByAAA0AAB-CkcTCkZBAAA4CkbDAAAeAAB-CkyJCkfBAAA4CkxDCkwXCkvdCkujCktVCkspCkrbCkqlCkprAAAyAABwAABuAAFWAAB4AAFUAABsAAFYAAFMAAB-AAAcCl3DClgBClLHCk4JAAAACk6TAAAoClKXClJdClIjClHVClGpClFbClElClDrAAAyAABOAABSAAB8AAC6AAB2AABUAAByAAA0ClNTAAAoClfJCleXClddClcjClbVClapClZbClYlClXrAAAyAABwAABuAAFWAAB4AAFUAABsAAFYAAFMAAAcCl2JCl1HClkTAAASCl0XClzdClyjClxVClwpClvbClulCltrAAAyAADiAADgAAFmAADcAAFkAADaAAFiAAFeAAAKAAEiCmPBCmOHCmNJCl8TAAASCmMXCmLdCmKjCmJVCmIpCmHbCmGlCmFrAAAyAADWAADUAAFsAADQAABcAADOAAFqAAFoAAACAACoAAB-CnETCmVfCmUbAAFEAAAECmZhCmYbAACwAAAECmtJCmcHAAASCmoFCmnVCmmpCmlbCmiBAADkCmkDAADEAAB-AAAEAAB4AAEECmsBCmrDAAAoAACoAAAKCm5BCm4pCm3bCm2lCmzFAADkCm1DAAAoAAACAABSAAAEAAC6CnDFCnCDCnBpCnAlCm_XAACMAAEIAABSAAC6AAB-AAEiCoAJCnphCnobCnJfAAFECnLHAABMCnfFCneVCndpCncjCnRBAADkCnTDAABICnbXCnadCnZlCnYrAAAyAABwAABuAAEWAAA8AABsAAB4AAEECnnBCnmVCnlDCnkjAAH4AABsAAAeAAEEAAAKAAAECntfCnsbAAFEAAAECn_HCn6FCn5bCn4VCn3jCn0BAADkCn2DAAFcAAB-AAECAAEEAAAECn-BCn9DAAAAAAAeAAAgAAAiAAA-CvLHCreJCpDFCocZCoPTCoIfAAHKCoKhAAAkCoMBAAAaCoODAAAeAAB-CoVfCoSBAABgCoUDAABGAAAoCobhCoYBAABeCoaDAABIAAAoAAAYCpCbCorTCogfAAB6CoqVCopXCokhAACwComBAABiCooDAADEAAB-AAEIAAEECo3hCoufAAAcCo2VCo1XCoyBAABeCo0DAABIAAAoAAEIAAEECpBVCpAfCo_jCo8BAABgCo-DAABGAAAoAAECAAAYAAEEAAAECqTBCpGDAAAACpoTCpNhCpKZAAAkCpMbAACwAAAECpVfCpQZAAHKCpUVCpTbAAB6AAAEAAEECpnZCpmVCplXCpkpCpjbCpijCphdCpglCpfrAAAyAADWAADUAADSAADOAACmAADQAADKAACgAAAsCp-hCprfAAAcCp9ZCp8VCp7XCp6pCp5bCp4jCp3dCp2lCp1rAAAyAAGsAAGuAAFqAAGwAAFsAAGqAAFoAABcAAAeCqSfCqRZCqQXCqPdCqOjCqNVCqMpCqLbCqKlCqJrAAAyAADWAADUAAFsAADQAABcAADOAAFqAAFoAAAeAAAYCqvfCqYTCqXbAAB6AACiCqahAAAcCquDCqtZCqsVCqrbCqqXCqppCqojCqndCqmlCqlrAAAyAAG4AAG-AADeAAG8AAG6AADYAACiAABaAAA4AAAoCrHTCrGZCqzhAAAkCrFDCrEVCrDbCrCXCrBpCrAjCq_dCq-lCq9rAAAyAADiAADgAADeAADaAADcAADYAACiAABaAAB-AAA4CrdhCrcDCrbZCraVCrZbCrYXCrXpCrWjCrVdCrUlCrTrAAAyAADiAADgAADeAADaAADcAADYAACiAABaAAA4AAAoAAAYCtqTCrlhCriZAAAkCrkbAACwAAAECs5BCr0fCrtZCrqDAAHICrsFAABgAAACCrzbCrwDAAHYCryFAABgAAACAAAECsaZCsZXCsIDCsHVCsGbCr7FAAAeCsFpCsEjCsDdCsClCsBrAAAyAABOAABSAAEYAABUAAC6AAESAAEOCsYFCsXVCsWpCsVbCsUjCsTdCsSlCsRrAAAyAABOAABSAAEYAABUAAESAAC6AAEOAAACAAEUCs4bCs3VCs2XCs1pCsqDCspdCsolCsnrCskFAACMCsmjAAAyAABUAABOAABSAAEWCs0FCszdCsyrCsxjCswlAAAyAABSAABUAABOAAEWAAACAAC6AAEIAAEEAAAECtVFCtADCs9ZAAAeCs_bAADEAAAECtUfCtTZCtSVCtRXCtQbCtPpCtOjCtNdCtMlCtLrAAAyAABOAABSAAHUAABUAAC6AAHGAAHSAAHEAAGMAAB-CtpDCtofCtnVCtmbCtlXCtkpCtjdCtijCthlCtgrAAAyAABOAABSAABUAADeAAC6AADYAACiAABaAAEiAAACCucFCubZCuEfCtvBAABgCuDDCtyhAABICuCXCuBdCuAjCt_VCt-pCt9bCt8lCt7rAAAyAABOAABSAAB8AAC6AAB2AABUAAByAAA0AAAoCuahCuHDAABICuZBCuYVCuXXCuWpCuVbCuUjCuTdCuSlCuRrAAAyAAGiAAGkAAByAAGmAAB8AAGgAAA0AAB2AAAoAAAYAAA-CvKBCvJZCu0fCuzDCuihAAB-CuyXCuxdCuwjCuvVCuupCutbCuslCurrAAAyAABOAABSAAB8AAC6AAB2AABUAAByAAA0AAACCvIhCvHDCvGVCvFXCvEpCvDbCvCjCvBdCvAlCu_rAAAyAAGiAAGkAAByAAGmAAB8AAGgAAA0AAB2AAACAAAYAAA-AADCCwtTCwsZCvPhAAAkCv_fCvoBCvTDAAHICvVFAABgCvnJCvmVCvlXCvkdCvjjCvipCvhbCvglCvfrAAAyAADWAADUAACqAADQAADOAABWAABEAABQAAACCv-FCvrDAAAeCv9JCv8VCv7XCv6bCv5pCv4jCv3dCv2lCv1rAAAyAAHuAAHyAABWAAH0AAHwAACqAABEAABQAAAAAAAKCwrJCwWFCwDDAAAeCwVBCwUVCwTXCwSpCwRbCwQjCwPdCwOlCwNrAAAyAABwAABuAABWAABsAACqAAB4AABEAABQAAB-CwqBCwpDCwoVCwnXCwmpCwlbCwkjCwjdCwilCwhrAAAyAABwAABuAABWAABsAACqAAB4AABEAABQAACoAAAKAAAcAAAmCxnhCxmZCw7fCw2BCwzFAABgCw1DAAB-AAEyCw6DCw5FAABIAAAKAAAoCxlJCxQFCxPVCxOXCxNpCxCDAABICxMbCxLdCxKjCxJlCxIrAAAyAABwAABuAABsAABWAACqAAB4AABEAABQCxkBCxjDCxiVCxhXCxgpCxfbCxejCxddCxclCxbrAAAyAABwAABuAABWAABsAACqAAB4AABEAABQAAEyAAAKAAASAAAmCyZfCyYZCyBBCyAJCxtFAABgCx_DCx-XCx9dCx8jCx7VCx6pCx5bCx4lCx3rAAAyAAF0AAFwAACqAAF2AABQAAFyAABWAABEAAEyAAASCyXDCyWFCyVJCyUXCyTdCySjCyRVCyQpCyPbCyOlCyNrAAAyAAF0AAFwAACqAAF2AABQAAFyAABWAABEAAASAAAKAAAoAAAmAAAYC4QJC1lHC1OZC0PFCzCTCyhRAAASCyxfCykBAAAaCywjCynhAAAcCypVAAHMCyvlCyudCytXAAB0AAAIAAFGAAA2AADwCzBbCzAjCy_lCy2hAACyCy-VCy9pCy6BAAAaCy8DAAAeAAB-AABmAAFIAADuAADwAABkCzeRCzRhCzGfAAAcCzQjCzJVAAIGCzPlCzOdCzNXAAICAAAIAAFGAAA2AADwCzdbCzcVCzbjCzWfAACaCzYBAAA4CzaDAAFuAAB-AADwAAHCAABkCz0fCzhhAAAcCzzbCzyVCzxpCzmBAABoCzwXCzvjCzudCztlCzsrAAAyAADsAADuAAFGAADwAAHAAABmAAHCAABkC0ObC0NVC0MXC0LpC0KjC0BBC0AdCz_lCz-rAAAyAADsAADuAAFGC0JDC0IdC0HlC0GrAAAyAADsAADuAAFGAAAoAADwAABmAAFKAAFIAABkC0vRC0ghC0TTAAASC0VfAAAcC0fBC0YDAAAAC0ebC0dVC0cjAAIGAADwAABcAABkAABgC0iTAAASC0uDC0tbC0qfC0pVC0ojAACaAADwAAHCC0sBAAAAAABgAABkAABIC1BBC0yDAAAAC08TC07hC02fAAAcC06bC05jAACyAADwAABkAABIC1AfC0_hAAAcAABIAAGaC1NfC1MbC1FhAAAcC1LTC1KVC1JjAAHMAADwAABaAAG2AABkAABgC1aTC1RRAAASC1ZfC1YbC1XVC1WjAAHMAADwAAEEAAAEAAAuC1khC1dfAAAcC1jRC1iVC1hjAAIGAADwAAEEAAAuAAAkC2pRC2ofC2ZZC2ABC1rFAAA4C11DC10jC1vTAAAoC1xhAAB-C1zVAACaAAHCAADwC1_hC14TAAAYC1-bC19VC18jAACaAADwAABcAABkAABIC2YFC2LhC2ETAAAYC2GDAAAsC2KVC2JjAACaAADwAAEkC2TDC2SbC2RlC2QpAAGWAABmAADuAABkC2XbC2WpAAGWAABmAABkAAAKC2nbC2ghC2fjC2eVAACaAAEEAADwC2mTC2ljC2kVAACaAAEEAADwAAAkAAAEAABAC4PfC4ObC3tFC3sZC3HTC3GjC2xhAACyC3FVC24BC21DAAAeC23pAABoAABmC26DAAAeC3EpC3DlC3CrC3BdC3AXAAAyAABEAABWAADsAADuAABmAABQAADwC3bhC3adC3ZXC3YlC3PBC3OpAABoAABmC3XVC3WpC3VjC3UrAAAyAADsAADwAABmAABQAADuAABEAABWC3rXC3qpC3pVC3gBAABoC3ojC3ndC3mlC3lrAAAyAADsAADuAABWAADwAABQAABmAABEAAAmC4NBC34TC33jC32VC3zDAAHqC31hAACyAABIAABQAADwC4MDC37hAAB-C4LZC4KXC4JVC4IpC4HjC4GdC4FlC4ErAAAyAADsAADuAABWAADwAABmAABQAABEAAAkAAEyAAAKAABkAABAC6mhC5TTC4qRC4VfAAAYC4jBC4eZC4djC4aDAAAoC4crAAEAAADsAADwC4ibC4hjAACyAADwAAAEC4pFC4obC4njAACyAADwAABkAABgC5SbC5LfC4-ZC4xBC4wjAACyAADwC41FC40jAACyAADwC49HC48DC47VC46jAACyAADwAABaAAACAAAKC5CBC5BjAACyAADwC5KFC5JXC5IdC5HlAACOAADuAAEWAAEIAAA4C5RHC5QZC5PjAACyAADwAAAuAABAAABkC6FRC6EbC5nfC5mZC5fFC5eXC5bBAAA4C5dlAACsAADuAAA0C5lDC5kjC5jVAACaAAB2AADwAAACAAA-C6DHC6CZC57FC56jC55VC5uBAAA4C54dC53rC52lC51pC50XAAAyAAA0AABmAADuAADsAAByAAB2AADwC6BDC6ABC5_jAAH6AADwAABgAAACAAA-AABAAABkC6lfC6gFC6fZC6ebC6dXC6cdC6bVC6QBC6PpAABoAABmC6ajC6ZpC6YDC6XlC6WrAAAyAADsAADuAAAoAABmAADwAAB2AAByAAA0AABkAAA-C6kBC6jDAAB-AAACAADCAAGcAABY"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_033 : witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_034 : witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_035 : witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034
#print axioms checked_035

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model07656
