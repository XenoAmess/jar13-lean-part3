module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel15351MaskWindow007

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1984, 2032, 2032, 1792, 1856, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 257, 258, 276, 280, 292, 296, 513, 532, 536, 578, 612, 616, 1025, 1044, 1048, 1090, 1124, 1128]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088], [20, 40, 72, 264, 272, 520, 528, 1032, 1040], [130], [129], [513], [257]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨24778, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1056970, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨204, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨24825, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1057017, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1060985, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨4172, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6156, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨540678, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540725, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540768, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540960, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨3077, ⟨[(0,7), (2,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2474, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3209, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨6442, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨24864, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨7177, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨10246, ⟨[(1,7), (2,7), (1,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3344, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨85, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨200713, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨199680, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨9219, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨5264, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196707, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨56256, ⟨[(2,4,8), (3,4,8), (2,5,8), (3,5,8), (2,4,9), (3,4,9), (2,5,9), (3,5,9)], [276]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9370, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨17413, ⟨[(0,7), (2,7), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨214016, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1131520, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨345152, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1320970, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1056851, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3152, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196613, ⟨[(0,7), (2,7), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨664656, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9264, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨542880, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5200, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606213, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655456, ⟨[(1,8), (2,8), (1,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨26784, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655498, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨51, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨606480, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨608400, ⟨[(2,4), (3,4), (1,6), (2,6), (0,8), (3,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨155808, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16908, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨25120, ⟨[(2,5), (3,5), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨49164, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3849, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2113548, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨24748, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨25756, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨3171, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1579018, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨4202, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨589827, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨234, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨14346, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨10378, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1060938, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨547360, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541744, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨554, ⟨[(1,7), (3,7), (1,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨557066, ⟨[(1,6), (3,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨294, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3539904, ⟨[(2,4,8), (3,4,8), (2,5,8), (3,5,8), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [276]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2196480, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨361472, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨230412, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1081356, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨786442, ⟨[(1,7), (3,7), (1,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2621450, ⟨[(1,6), (3,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨135180, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1572870, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196688, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655648, ⟨[(1,8), (2,8), (1,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5129, ⟨[(0,7), (3,7), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨33801, ⟨[(0,7), (3,7), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3594240, ⟨[(2,4,9), (3,4,9), (2,5,9), (3,5,9), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [532]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114403, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2097450, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨327689, ⟨[(0,7), (3,7), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨196899, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨332800, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2167808, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1119244, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨655366, ⟨[(1,7), (2,7), (1,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12298, ⟨[(1,7), (3,7), (1,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨599040, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨277, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨2197, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2162697, ⟨[(0,7), (3,7), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1114211, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572960, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9754, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨664848, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196880, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33850, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨327738, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1114384, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5178, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2162746, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1114166, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170, ⟨[(1,7), (3,7), (1,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨196662, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114192, ⟨[(0,8), (2,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3126, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1117184, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨658480, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨6694, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2168886, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329782, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2214, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨45139, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162896, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨10323, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨217, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨559238, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2188, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨418825, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨327760, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1058963, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1573139, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327749, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1187987, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34000, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1056774, ⟨[(1,6), (2,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨612361, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,10), (1,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨196745, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨136246, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621702, ⟨[(2,5), (3,5), (1,6), (3,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557318, ⟨[(2,5), (3,5), (1,6), (3,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨590102, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2163216, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34320, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328208, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5648, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2162832, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨33936, ⟨[(0,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327824, ⟨[(0,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1049100, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2097420, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33036, ⟨[(2,5), (3,5), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨327964, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨5404, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2162780, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨33884, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨197148, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1114268, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨131212, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3612, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2165772, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨264204, ⟨[(2,4), (3,4), (2,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨41017, ⟨[(1,6), (3,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1057337, ⟨[(2,5), (3,5), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨537, ⟨[(0,7), (3,7), (0,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨4185, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨12345, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨622684, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨41504, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589872, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2170928, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨368688, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨12832, ⟨[(1,8), (3,8), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨340016, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1060876, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41068, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨10796, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1122352, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨10336, ⟨[(1,8), (2,8), (1,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨352316, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨24672, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨237628, ⟨[(1,6), (3,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨221232, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206896, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1057797, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16934, ⟨[(2,5), (3,5), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨17462, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17488, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17680, ⟨[(0,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨42181, ⟨[(2,4), (3,4), (1,6), (3,6), (0,7), (2,7), (0,9), (1,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1146938, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12588, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨10528, ⟨[(1,8), (2,8), (1,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153, ⟨[(0,7), (3,7), (0,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨41120, ⟨[(1,6), (3,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12448, ⟨[(1,8), (3,8), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17564, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨345100, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨600604, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨600144, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2107404, ⟨[(1,6), (3,6), (2,7), (3,7), (1,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨600336, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨671904, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17507, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨606288, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1575072, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1704096, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5219, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨622800, ⟨[(2,4), (3,4), (1,6), (3,6), (0,8), (2,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105568, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9449, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨622736, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196752, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨41158, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1321504, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1321993, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,9), (1,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1450528, ⟨[(2,4), (3,4), (1,6), (2,6), (1,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25098, ⟨[(2,5), (3,5), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨5189, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨9317, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1122307, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨417802, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨410682, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3363, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17699, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163235, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5667, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨34339, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328227, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨262233, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2162851, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33955, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327843, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5283, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨337196, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1057056, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨206112, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1056940, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨24851, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26771, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1056864, ⟨[(1,6), (2,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨288825, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨417849, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨2105542, ⟨[(2,4), (3,4), (1,6), (3,6), (1,7), (2,7)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12358, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1321017, ⟨[(2,4), (3,4), (1,6), (2,6), (0,7), (3,7), (0,8), (1,8)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨33989, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162885, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨205830, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨336966, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨131221, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨594954, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨593034, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1573066, ⟨[(2,4), (3,4), (1,6), (2,6), (1,7), (3,7)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨1114313, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1056821, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨17609, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [20, 40, 72, 264, 272, 520, 528, 1032, 1040]⟩⟩,
  .edge ⟨45152, ⟨[(2,4), (3,4), (1,6), (3,6), (1,8), (2,8)], [66, 516, 520, 528, 544, 576, 1028, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨221187, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A9SHAehFALkDAGNLABkbAAxJAAmhAAJBAABcAALVAABOAANPAADYAAPpAADWAARdAAAAAATXAAAoAAVNAAAaAAXRAACKAAZTAACGAAbnAAFMAAdZAAC4AAfrAADUAAlfAAijAADaAAklAADOAACMAAA4AAoVAABOAAqPAADYAAsZAAC4AAudAAAAAAwpAAEIAABAAAzPAADYABXhABUVAA3BAAAyAA5ZAAC4AA7dAAAAAA9XAAAoAA_RAACKABBnAAC6ABPfABEpAACUABGNAAAaABITAACGABKjAACSABMlAACQABOrAACOAACMABRNAAAaABTTAACGAAA4ABWZAAC4AAA0ABZNAAAaABhVABcRAACKABeTAACGABgpAAEIAADQABjdAAAAAAFwADEJACPhABoBAABcAB8VABrnAAFMABtNAAAaABvXAADeABxdAAFuABzZAADSAB1fAADMAB3PAADYAB5RAACKAB7TAACGAAA4AB-nAAFMACAPAADYACCRAACKACETAACGACGNAAAaACIlAADOACKpAADWACMrAADUACOjAADaAACMAC3VACSBAABcACmnACVdAAASACXXAADeACZNAAAaACbfAACIACdjAAC2ACfRAACKAChZAADSACjTAACGAClPAADYAAA4ACoZAADSACqPAADYACsdAAFuACuXAADeACwfAADMACyRAACKAC0TAACGAC2NAAAaAAA4ADDnAC6PAADYAC8dAAASAC-RAACKADANAAAaADCpAACcAABAAAC6AFshAFVVADYBADJPAADYADLZAACiADNdAAA8ADPRAACKADRfAACkADTXAAAcADVNAAAaADXTAACGAAA4ADwnADbdAAASADdPAADYADfZAAHwADhfAACIADjRAACKADlpAACcADnjAAC2ADplAACWADrrAACYADtNAAAaADvTAACGAACMAEUXADzZAAAQAD1PAADYAEFdAD4TAABkAD6rAABsAD8lAAE8AD-jAAAwAEApAABAAECRAACKAEENAAAaAACMAEHRAACKAEJpAADgAELjAAAwAENlAAE8AEPrAAE6AERNAAAaAETTAACGAACMAEodAEXNAAAaAEZTAABkAEbfAABoAEdrAABsAEfjAAA-AEhlAAGEAEjpAABAAElPAADYAEnRAACKAACMAE6ZAErNAAAOAEtRAACKAEvjAACaAExpAAC0AEzlAACwAE1rAACyAE3PAADYAE5TAACGAACMAFMfAE9RAACKAE_PAADYAFBTAACGAFDNAAAaAFFjAACSAFHlAACQAFJpAACUAFLrAACOAACMAFOPAADYAFQRAACKAFSTAACGAFUNAAAaAAA4AFfnAFYPAADYAFaNAAAaAFcRAACKAFedAAASAAFwAFhNAAAaAFjPAADYAFlRAACKAFnTAACGAFrZAFqjAACaAABMAAA0AF-nAFvPAADYAF3VAFyNAAAaAF0RAACKAF2jAAC2AACeAF5NAAAaAF7RAACKAF9dAAASAAFwAGMVAGBPAADYAGDNAAAaAGFRAACKAGLdAGITAABkAGKrAABsAADuAABeAAC6AI3bAIMnAHZhAHOJAGTVAAC6AGVBAAB4AGpPAGYNAAAGAGaXAAAoAGcjAABaAGepAACcAGgdAAAAAGirAACYAGkfAACIAGmlAACWAGoZAAC4AACmAGrRAAEUAG9NAGuZAAAOAGwdAAAAAGypAACcAG0XAAAoAG2jAACeAG4lAACWAG6rAACYAG8fAACIAACmAG_dAAAAAHBXAAAoAHDpAACcAHFjAAC2AHHlAACWAHJrAACYAHLZAAC4AHNfAACIAACmAHQVAAC6AHSZAAC4AHUdAAAAAHYPAHXNAAAGAABSAAA0AH1JAHwVAHdBAAAyAHfPAAA6AHhZAAC4AHjdAAAAAHlXAAAoAHnfAACIAHppAACcAHrjAAC2AHtrAACYAHvlAACWAACmAHyXAAAoAH0pAACcAADgAIDVAH-PAH5XAAAoAH7NAAAGAH9pAACcAADcAIApAACcAICrAACYAAEeAIJPAIGNAAAGAIIXAAAoAABIAILZAAC4AAA0AIkJAIdNAIQBAAAsAISPAAAGAIUZAAAOAIWdAAAAAIahAIZXAAAoAABQAIcXAAAoAABQAIhVAIgdAAAAAAAWAIjdAAAAAAAWAI2hAIzVAIoBAAAyAIqdAAAAAIsXAAAoAIuZAAC4AIyPAIxNAAAGAAAWAABQAI1dAAAAAACEAAFMAKNnAJmhAJRJAJEPAI9NAAAGAI_BAAB4AJBRAAEUAJDXAAD2AAFeAJMNAJHBAAAsAJJdAAASAJLRAAEUAAAkAJORAAEUAJQdAAASAAAkAJlVAJUBAAB4AJWdAAASAJcXAJZZAAAQAJbPAAD2AAGAAJefAACIAJgZAAHwAJkPAJjNAAAGAAFeAABYAABOAKAJAJ1VAJuPAJrNAAAGAJtXAAD2AAFeAJwdAAASAJ0ZAJzNAAAOAAFiAAGAAJ3dAAASAJ7PAJ6NAAAGAAFiAJ_RAJ-fAACIAAF-AAAkAKMVAKHPAKENAAAGAKGpAACcAADcAKJdAAASAKLjAAC2AABiAABOALDJAKkNAKRPAAAGAKVVAKUZAAAOAAGAAKjhAKYBAAAsAKedAKbpAADcAKdjAACeAAGWAKiRAKhjAACeAABiAAAYAAC6ALCdAK1VAKshAKpPAAGCAKrpAABAAADEAKuPAAGCAKwRAAFyAK0pAKzfAABoAAF-AADEALBhAK6PAK5jAAE2AABWALApAK9TAABkAK_fAABoAAFKAADEAAC6AAAWALjhALiVALTdALIBAAA8ALKpAABAALSNALNjAAA-ALPlAABCALRPAAAGAAGWAADEALdXALWBAAAcALcNALZZAAAOALbPAAAGAAGAAAAWALhNALgPAAAGAABQAAAWAABOAAFMAScBAPdJANchAMFVALqNAAAsALsPAAF8AL8LALvbAABOALxdAAA8ALzXAAAcAL1ZAACiAL3fAACkAL5RAAC8AL7TAAFCAAA4AL-dAAA8AMEbAMBXAAAcAMDnAAC6AAAWAAFiAMHPAAF8AMzLAMYbAMLNAAAsAMNTAAFCAMPRAAC8AMRpAAEAAMTjAABKAMVlAACsAMXrAADAAACMAMaNAAAsAMcRAAC8AMeTAAFCAMqdAMhnAAAUAMjjAABKAMlrAABsAMnlAACsAMppAAEAAACMAMsjAABKAMulAACsAMwpAAEAAMyrAADAAACMAM1NAAAsANXbAM4RAAC8ANUnAM7TAAFCANJZAM-jAAAuANApAAEAANCXAAAQANEdAABUANGlAACsANIrAADAAACMANLdAABUANNlAACsANPpAAEAANRrAADAANTjAABKAACMANWjAABKAABWANbdANapAAEAAAHaAAFiAOCVANfNAAAsANhXAAAcANxLANkbAABOANmdAAA8ANoPAAF8ANqRAAC8ANsTAAFCANuZAACiANwfAACkAAA4AOBbAN0dAAA8AOAnAN3ZAACiAN5fAACkAN7PAAF8AN9RAAC8AN_TAAFCAAA4AAAWAAFeAOEPAAF8AOyLAObbAOIZAAFGAOYdAOLTAABkAONNAAAsAOPRAAAkAORfAABoAOXlAOUXAAE8AOWrAABsAACOAACQAOapAAH4AABAAOfdAOenAAAUAAC6AOhNAAAsAOxlAOkXAAE8AOwpAOvjAOoRAAC8AOqTAAEkAOsZAACaAOufAACUAAA4AAAwAABAAABCAPUbAO_dAO8ZAO3NAAAOAO5pAAFWAO7XAAAQAADgAO-rAABsAACyAPBNAAAsAPTnAPSpAPFZAAFWAPRlAPQrAPJRAAC8APLXAAE8APNTAAEkAPPfAACUAAA4AACyAABCAABAAAAWAPadAPXNAAAsAPZfAABoAAF-APcNAAAsAAFiAQhhAP-VAPhXAAAcAPjdAAA8APlZAACiAPxLAPofAACkAPqpAAEAAPsjAABKAPurAADAAPwlAACsAACmAP5bAP0nAAC6AP4PAP3NAAAGAAAWAABQAP9PAP8NAAAGAAFeAABYAQINAQBPAAAGAQFLAQEZAAAOAAA0AQHZAAAOAAA0AQgdAQXLAQSPAQNbAABuAQPjAABKAQRXAAD2AABIAQWZAQVfAABoAAEGAAA0AQfbAQeZAQbjAAAuAQdXAAAQAABIAABSAABOAAFwAR3VAQ4PAQlNAAAGAQnXAAAcAQzLAQubAQrdAAA8AQtpAAFqAADcAQwdAAA8AQyjAAE2AACeAQ3bAQ2pAAFqAADcAAFeARiLARNNAQ8bAAGwAQ-ZAAAOARAdAAA8ARIRARDfAACkARHnARGjAABWAAGiAAGgARMnARLjAABWAADKAABeARPdAAA8ARRXAAAcARhnARgjARfpARWZAACaARYfAACUARerARbRAACgARdTAAEkAAA4AADuAADcAACeAABgARwbARvnARmZAACiARurARpdAAA8ARrpAAFqARtRAAEmAADQAAEeAAFMARydAAA8AR2NAR1ZAAAOAAGAAAFiASLNASELAR_bAR8PAAAGAR-ZAAAOAAA0ASBPAAAGASDZAAAOAAA0ASKbASHPAAAGASJZAAAOAAA0AABOASbdASYPASTLASQbAABuASSXAAD2AABIASXbASWXAAD2AABIAABOASafAABoAAEGAAFwAb-LAXnbAU-JAUVhASiVAABOAS2PASlNAAAGASndAABuASppAAE0ASrjAAE2AStXAAD2ASvfAAF-ASxrAAEeASzZAAGAAS1lAAEiAACmATINAS5pAADcAS7dAAFiAS9XAAFeAS_fAAFYATBjAACeATDrAAEuATFZAAAOATHlAAD6AACmATaRATLdAAAkATNpAADQATPXAAF6ATRjAADKATTlAAEqATVrAAEmATXZAAF4ATZfAAEoAACmATsTATddAABkATfXAAFaAThpAAEkATjZAAFSATlfAAFKATnrAAEWATpjAAEyATrlAAEaAACmAT2XATvjAAFoATxlAAE8ATzrAAFOAT1pAAFcAACMAUCdAT5fAABoAT7rAABsAT9jAAFmAT_lAAFgAUBpAAFcAACMAUEpAAFcAUMZAUHjAACaAUJlAAFUAULrAAFOAACMAUUfAUPjAAFkAURlAAFQAUTrAAFOAACMAAA4AUXVAABOAUndAUaPAABuAUcTAABkAUeNAAFiAUgRAAAkAUirAABsAUmZAUlfAABoAACOAACyAU9pAUqZAAFWAUsNAAHaAUwXAUvlAAE8AABCAUyfAACUAU8jAU7lAU2PAAE2AU4RAAHQAU6TAAEkAAA4AABCAAAwAABAAVcPAVBdAABuAVDNAAAGAVZhAVYVAVHXAAD2AVJZAAGAAVLfAAF-AVNpAAHUAVVRAVQjAAE2AVSlAAHOAVUrAAEmAACmAVXnAAC6AAD-AAFwAVbpAAHUAADcAW0hAWpVAVudAVhRAAAkAVjpAABAAVlNAAFiAVnTAABkAVprAABsAVrjAAA-AVtlAAGEAACMAWEZAVxpAAC0AVzXAAAQAV1RAAF4AWBfAV4NAAAOAV6TAAFKAV8jAACSAV-lAACQAWArAACOAACMAWDnAAC6AAD-AWOXAWHRAAF6AWJpAADgAWLrAAE6AWNnAAC6AAD-AWWfAWRRAAEoAWTpAACUAWVnAAC6AAD-AWgRAWZpAAHQAWbjAAHSAWdlAAHOAWfrAAEmAACmAWmpAWjNAAHaAWlTAAEkAAA4AWonAAC6AAD-AWtNAWsZAAAOAAA0AWzZAWwRAAF4AWyXAAAQAAAqAAA0AXGNAW3dAAFiAW5ZAAAOAXFVAW8pAAHaAXERAW_XAAFeAXDnAXCjAABWAAGiAABgAADQAAA0AXiVAXLRAXKrAAEmAADuAXPTAXOpAAEkAADQAXhrAXgnAXfjAXelAXdpAXWXAAE8AXYZAACaAXadAABsAXcfAACUAAA4AADQAAD6AACeAAB4AADuAXmdAXlfAABoAAEGAAFwAazJAaChAaBVAX-NAXtdAAFwAXvPAAAGAXxZAAAOAXzfAAEwAX1XAABIAX3jAACeAX5pAADcAX7lAAD6AX9rAAEuAACmAYmdAYBPAAGCAYDRAAFyAYFTAABkAYHfAABoAYRXAYKjAAAwAYMlAAE8AYOpAABAAYQrAABsAACMAYbZAYUjAAA-AYWlAACwAYYpAABAAYarAABsAACMAYdnAACEAYfjAAA-AYhlAAGEAYjpAABAAYlrAABsAACMAY2PAYpjAAE2AYrXAAD2AYtfAAEgAYvZAAA0AYxlAAEiAYzpAAE0AY1rAAEeAACmAZGRAY5XAAAqAY7ZAAEsAY9fAAEoAY_jAADKAZBlAAEqAZDpAADQAZFrAAEmAACmAZWTAZJXAAE4AZLZAAEcAZNfAAEYAZPjAAEyAZRlAAEaAZTpAAEkAZVrAAEWAACmAZiXAZZZAAAQAZbjAAAwAZdlAAE8AZfpAADgAZhrAAE6AACMAZ2ZAZtfAZmjAACSAZolAACQAZqpAACUAZsrAACOAACMAZvjAACaAZxlAACwAZzpAAC0AZ1rAACyAACMAaAfAZ5jAACSAZ7lAACQAZ9pAACUAZ_rAACOAACMAAA4AAAyAayVAaHdAaGnAACEAAB4AaPZAaKNAAAOAaMXAAAQAaOjAACaAAH-AafXAaSPAAD2AaURAAAqAaepAaXTAAEkAaZNAABIAadjAacnAADiAAB4AAH-AAGyAajfAaipAACUAAGyAaxjAawnAavpAaoNAABWAaqPAAE2AasRAACgAauTAAEkAAA4AAGyAAB4AAH-AAAyAbbhAbaVAbBdAa4pAABAAa6jAAA-AbANAa9lAABCAa_PAAAGAAEEAABGAbLXAbEpAADgAbGjAAAwAbIZAAAQAbKPAAD2AAEEAbVpAbOZAAC0AbQfAACUAbUNAbTPAAAGAAHYAADsAbZNAbYPAAAGAAD8AABGAAAyAbnNAbePAAAGAbmVAblnAbidAAAWAbkjAABWAAGiAAB4AAAyAb9VAb8pAbtPAbsXAAD2AADwAb1dAbwfAABoAb0nAbzrAABsAADuAAB4Ab7nAb6jAb5RAACgAAHWAACeAAB4AABGAAAyAdGhAdFJAcmVAcPNAcEPAAAGAcGdAAFwAcIXAABIAcKZAAAOAcObAcNnAAC6AABQAABYAchdAcSPAAGCAcURAAFyAcebAcXTAABkAcZpAABAAcbjAAA-AcdnAAC6AABWAcgpAABAAAHQAclbAcknAAC6AAAWAAFiAcyNAcpPAAAGActRAcsfAAEoAAHIAcxbAcwZAAAOAAHMAAAyAdEbAc3PAc2XAAD2AAByAdDdAc6TAABkAdCZAc_RAc-fAABoAAHAAdBXAAAQAAByAAGYAAGQAAAyAABcAegJAePVAdeNAdLPAAAGAdNZAAAOAddbAdQdAAFwAdcnAdTXAABIAdVfAAEwAdXjAABMAdbrAdaRAAEmAACuAAHGAAB4AAGAAeEbAdpPAdidAABwAdonAdlXAAD2AdnjAAE2AAA2AAAWAdvRAdunAdtrAAEmAAHGAAB4AeDpAdyTAAEkAeCjAeBrAd2dAABsAeAnAd5ZAACaAd_lAd8XAAE8Ad-fAACUAAA4AAHCAAAWAAG8AAA2AACoAeOdAeNpAeIPAAGCAeKTAABkAeMfAABoAAFKAADCAAFiAefbAeWZAeTXAAAQAeVpAAFWAADgAeadAeZrAABsAACyAeeNAedPAAAGAAHMAAGQAAAyAABcAuPDAk6BAhRLAemJAABcAgChAfpVAeqbAAAyAesPAADYAeuZAACiAewnAAB4AfARAezXAAG4Ae1rAACqAe3dAAG6Ae5fAACkAe7jAACuAe9lAACsAe_pAACoAACmAfCTAACGAfSNAfFdAAGQAfHXAAByAfJfAACkAfLjAAA2AfNlAACsAfPpAADCAfRrAADAAACmAfUfAACkAfeXAfXjAAAwAfZpAADgAfblAACsAfdrAADAAACMAfodAfhjAAA-AfjlAACsAflpAABAAfnrAADAAACMAAA4AfrPAADYAf1NAfwbAfvZAAB2AAA0AfynAAB4Af0ZAAB2AAA0AgBZAf4bAAC4Af6nAAB4Af-RAf9jAAAuAABMAgAjAAAuAABMAAA0Ag0VAgFPAADYAgfNAgIbAAAyAgUnAgLZAAB2AgRRAgOdAAAWAgQrAACYAAEeAgTjAABWAADKAgWZAAB2AgcRAgZXAAByAgbdAAGQAABgAgeXAAByAAGMAgpRAgibAAAyAgmnAglrAACYAADuAgoXAAG4AAGIAgvnAgsTAACGAgulAACWAAD6AgxbAAAyAgzfAACkAAGaAhANAg3PAAB6Ag7bAg6ZAAB2AAA0Ag_nAg-ZAAB2AAA0AAC6AhCPAADYAhGnAhFlAACWAAD6AhQdAhPbAhKTAABmAhOfAhNZAAC4AAA0AAEGAAC6AAFwAi5bAiYJAhVVAAAyAhlhAhYPAAF8AhanAAB4AhgNAhdpAABGAhfjAACeAAGWAhkdAhjjAAH-AABWAAAWAhtNAhoPAADyAhqZAAC4AhslAAHEAACwAh_nAh2XAhxPAAB-AhzZAAB8Ah1lAACWAACwAh8dAh5lAACWAh7ZAAC4AACwAh-lAACWAABCAiXdAiKXAiDPAAB-AiFZAAB8AiJjAiIlAAG0AACwAABWAiWjAiVpAiOPAAEEAiQTAAFCAiSZAAC4AiUlAAG0AACwAADEAAAwAAAWAiohAibVAAAyAidnAAB4AindAigjAAH-AimNAijPAAACAilZAAC4AAA0AABWAACEAiqVAAAyAi4nAi1NAiyPAivpAAAEAixdAAACAABAAi0ZAAC4AAA0Ai3lAACWAAD6AAFMAj_JAjehAi9PAAF8AjNNAjCVAjBZAABSAAGAAjEnAAB4AjGjAACeAjMdAjJlAACsAjLpAADcAAGWAABiAjPnAAB4AjddAjUVAjTpAABAAADEAjcpAjXTAAFCAjbZAjajAAAuAABWAAFSAADEAAAWAjwVAjlNAjiPAADyAjkZAABSAAGAAjnPAAF8AjrnAjqfAACIAAF-AjvdAjuZAACiAAGAAAAWAj-nAj3NAj0PAADyAj2ZAAFEAAGAAj9dAj6fAACIAj8PAAF8AAF-AAFiAAC6AkphAkoVAkDnAAB4AkNdAkGZAACiAkKNAkJPAAH6AAGAAkMpAABAAADEAkjPAkiNAkhRAkSZAACiAkgTAkVXAAAgAkXfAACkAkZjAAEMAkblAACsAkdpAAH2AkfrAADAAACmAABmAAAYAAAWAknXAkmZAAAmAAGAAABQAABOAk5VAk4nAk1PAkwNAkvpAAH0AAFcAk0pAkzXAAAgAAFeAADcAk3rAACYAAEeAAFMAABOAosLAnxJAmqhAmFVAlAbAABOAlCnAAFMAlWNAlFPAAB6AlHZAABSAlJlAADOAlLpAADcAlNjAACeAlPrAADUAlRXAABIAlTdAAFwAlVfAADMAACmAlYPAADYAlaTAACGAlsRAldrAACqAlfXAAAqAlhdAAFyAljfAADMAllZAADSAlnjAADKAlplAADOAlrpAADQAACmAlufAADMAlwZAADSAl6dAlzjAAA-Al1pAABAAl3lAADOAl5rAADUAACMAmEXAl9jAAAwAl_lAADOAmBpAADgAmDrAADUAACMAAA4AmdbAmIPAADYAmSNAmLnAAFMAmNpAADcAmPZAAB2AmRdAAFiAAA8AmUTAACGAmaRAmXnAAFMAmZXAAF6AAAcAmcZAAC4AAGuAmfnAAFMAmhPAADYAmlNAmkpAADcAAFqAmpfAmopAAF2AAFqAAF0AncVAmtbAABOAnFnAm4NAmxPAAB6AmzdAAAWAm1ZAABSAm3jAABWAABKAm6PAADYAnARAm9dAAAYAm_rAACYAAHoAnCfAACIAnElAACWAAECAnNNAnIZAABSAnKPAAB6AnMdAAFwAABUAnPPAADYAnRTAACGAnVRAnUdAAFyAABUAnbdAnajAnZlAAG2AAECAABKAABUAnmbAnldAngNAAFiAniPAADYAnkZAAC4AAGuAAA8AnwnAnrNAnqpAADEAAEAAntPAADYAnvfAACIAAF0AAC6AorNAn0PAAB6AoahAoLVAn-bAn5ZAAB2An7dAAFiAn9XAAFeAAC-AoEnAoBZAAB2AoDjAABWAAHuAoKXAoHZAAB2AoJjAAAwAAHuAAC-AoPbAoOZAAB2AAA0AoVnAoURAoTZAAB2AAA0AAC8AoZRAoYZAAB2AAA0AAC8AoenAodjAABWAABKAoibAohdAAFiAABUAoqVAopRAoojAonrAACqAAEeAABKAAC8AAC6AAAsArIbAqZJApiVApBhAoynAAC6Ao6NAo1PAAA6Ao3dAAFwAo5XAABIAABQAo8PAAA6ApAdAo_jAAA-AABWAAAWApPnApEPAAA6ApKNApHZAABSApJjAABMAABKApMTAADGApOlAACWAAECApVNApSPAAA6ApUdAAFwAABUAphdApYPAAA6ApgjApbTAADGApfpApelAAG0AAECAADEAABKAAAWAqIhApznApsNAppPApoXAAB-AAAcAprXAAGIAAAcApwPApvXAAB-AAAcApyZAAC4AAGuAp_NAp4PAp3dAAACAAA8Ap-dAp7pAADcAp9jAACeAAGWAAA8AqHdAqGjAqDPAAGiAqFZAAC4AAGuAABWAAAWAqYdAqXXAqMZAAB8AqWlAqPnAACWAqVNAqSPAAACAqUjAAG0AABKAAGuAACwAAAcAAA8Aq3hAqmVAqdnAAC6AqldAqgjAAA-AqkNAqjPAAACAAHuAAAsAAAUAq2NAqrPAqqdAAACAAA8AqvnAquZAAC4AAA0Aq1dAq0XAqzZAAB8AAA0AAAcAAAUAAAsArHnArGNAq9PAq8pAAAEAAEAArDVArCjArBlAACWAAEiAABKArFZAAC4AAA0AAAsAAFMAtqJAtHVAsMhAr7NAr2PArhnArQfAACIArSdAAFwArUZAAA0ArgTArXjAABaArZlAACWArbrAACYArdXAABIArfpAADcAACmAABmArjdAAFwAr1RAr0TArnlAAD6ArprAADuArrjAACeArtZAAA0ArvfAAEGArxXAAAqArzpAADQAACmAABmAAAYAr4dAAFwAr6XAABIAABYAsHPAsCnAr_fAACIAsBZAAA0AAH8AsGdAsFpAABAAADEAAAWAsLdAsKpAABAAAHaAAFiAsgNAsPdAAFwAsbPAsanAsTfAACIAsZTAsWZAAA0AsYpAAH0AAEAAABmAABUAsfnAseXAABIAABYAABUAssnAsnPAskfAACIAsmZAAA0AAH8AsrdAsqfAACIAAF-AAFiAtGdAtFpAs0PAsxZAAA0AszfAAEgAAH8AtEZAtDjAtCXAtBfAtArAs7RAAAqAs9TAAEYAs_lAACmAAECAAGcAAF-AAFeAABKAAGAAADEAAAWAtdhAtcNAtXPAtOnAtNpAADcAAFqAtSRAtRpAADQAAFqAtWdAtVpAADcAAFqAAAYAtbdAtapAADcAAFqAAA8AAGwAtpNAtonAtnpAtmjAtjPAABaAtlfAACIAAF-AABKAAEAAAC6AAGwAt-hAt9VAt4nAt1PAt0pAtxXAADgAtzNAAH0AAAsAAH4At3ZAAHwAAGAAt8dAt7pAABAAAH4AAAUAABOAuOVAuNnAuMNAuFPAuEpAAH0AAEAAuLjAuKpAuJlAACWAAEiAAEAAABKAAAsAAFMAABOA5XBAx2JAvnhAvINAunVAuWPAADyAugLAuZbAABOAubnAAFMAudZAABSAufdAAFwAAAAAuidAAFwAumbAulnAAC6AAASAAAAAu5LAuwbAurPAADyAutnAAFMAuvpAADcAACcAuynAAFMAu0PAADyAu2lAACsAu4pAADcAACcAu7PAADyAvFnAvCbAu_lAACsAvBXAAGIAADqAvEdAAGSAAAAAvHjAACeAAC2AvmLAvZbAvMVAABOAvOPAAF8AvQnAAFMAvSTAAFCAvWRAvVpAADQAACcAvYfAAE-AAESAvbPAAF8AvhVAvenAAFMAvgZAACiAAHiAvjnAAFMAvlrAADAAAHgAAAaAwHVAwALAvrbAABOAv3NAvwnAvvdAAAWAAAAAvyPAADyAv0ZAABSAv2dAAFwAAAAAv5PAAF8Av9nAv8ZAACiAAHiAv_fAACkAAGkAwGNAwDPAADyAwFXAABIAADqAAAaAxNbAwyLAwddAwMNAAFiAwOPAAF8AwQTAABmAwSRAAAkAwUfAAE-AwcnAwblAwYXAAHcAwajAAHeAAAwAACQAAESAwxpAwgNAAHaAwiTAAFAAwkfAAE-AwwnAwvlAwoPAAF8AwqRAAHQAwsXAAHkAwuZAAFGAAA4AABCAAASAABAAw-nAw9NAw2PAADyAw8XAw5ZAAFEAw7lAAHEAACwAADqAAAaAxMdAxLNAxCPAADyAxKXAxJRAxGZAAFEAxIlAAHEAACwAACKAADqAAAaAAASAxrLAxqnAxTNAxSdAAAWAAAAAxpdAxWPAAF8AxoXAxnZAxmfAxbTAACCAxljAxeRAAAYAxklAxjpAxirAACmAAHgAAEIAAHsAAHqAAGkAAHiAAAoAAAAAAC6Ax1NAx0dAxvPAADyAxzXAxyZAAFEAAGAAAAoAAAAAAAaA06hAypVAyKbAyDLAyAdAx9jAAA-Ax_nAAC6AAC2AyCnAAC6AAASAyFnAAC6AyJdAyIjAAA-AAC2AAASAyeLAyXnAyWdAyVXAyQZAAAmAySPAAAgAyUNAAAWAAHiAAAoAAAAAydXAyaZAAAmAycpAADgAACcAAAoAyodAynXAyiZAAAmAymNAylpAABAAAEIAAAaAAAoAAAAA0ZLAzobAzTNAzMnAyvdAAAWAzDPAyypAADEAy0ZAAGAAy2jAABWAy4XAAFeAy6fAAF-Ay8rAADAAzCRAzBTAzAlAACsAACmAAEYAAAqAzLZAzKRAzHpAADEAzJfAAH8AAEgAAFyAAA0AzQPAzPdAAFiAAASAzSdAAFiAAASAzndAzYPAzXXAABYAABIAzmZAzbRAAAkAzlfAzeTAABmAzkXAzhnAAEKAzjjAAAuAAC2AAAqAAEGAAA0AAFwAz6nAztNAzsdAAAWAAAAAzzPAzydAzxXAABQAAAoAAAAAz5ZAz4dAz3XAAEKAAAoAAAAAAA0A0UNA0JRA0IpAz_PAAH2A0HZA0GdA0FfA0EjAAAuAAC2AAEgAAAAAAA0AACcA0TdA0SjA0NPAAEMA0RfA0QZAAAuAAA0AAESAAC2AAAAA0YZA0XjAAAuAABMAABSA05bA0unA0tNA0mPA0ldA0kXA0hZAAEKA0jjAAEMAAEOAADeAAFuA0sXA0rZA0qdAAEKAAFuAAA0AADeAAAaA04dA03jA0yPAAEMA02XA01ZAAAuAAA0AADeAAC2AAASAABOA3UVA2jLA16bA1PPA1ANAAGeA1KnA1DXAAAgA1JjA1GdAABiA1IpAAGWAADcAACeA1ORA1NdAAAkAAASAAEUA1vnA1YNA1TdAAAWA1VpAADEA1XjAABWAAGiA1cRA1bjAACgAACeA1ujA1tlA1spA1hTAAGqA1rrA1kXAAGoA1mZAACiA1odAAD4A1qfAACkAAA4AADuAADQAAD6AACeA15RA12NA1zXAAFeA11dAAAkAAASA14dAAAkAAASAAEUA2KnA1_NA1-dAAAWAAAAA2DPA2CXAAAgAAAoA2JrA2IjA2HZAACiAAHiAACeAADuA2cNA2bRA2QPA2PXAAAgAAAoA2aXA2TZAAAmA2VTAABqA2ZdA2YfAACkAAGgAAAAAAAoAAEUA2gPA2fXAAAgAAAoA2ifAACkAAGaA3HbA3GnA3FNA28PA2pXAAAgA27RA24TA2tZAACiA23jA22lA2xdAAD4A21pA20rAACMAADmAADWAADoAADaA26ZAACiAADkAACKA3EXA3DjA3ClA3BpAAGoAADWAAEiAADaAADqAAAaAAFMA3TNA3SXA3RRA3MPAAAgA3QjA3PZAAAmAAGAAADaAACKAAAoAAAaA4WLA35bA3eNA3ZdAAFiA3dnA3cpAADEAABAAAASA34dA3lPA3iRAAAkA3kXAABYAAAqA33fA3oRAAAkA3qTAABmA32jA31ZA30rA3zlA3ypA3xXAACmAAAqAADQAAD6AADuAAA0AACeAAEGAAFwA4VnA3-NA39jAABWAAHqA4EPA4DdA4CXAABQAAAoAAAAA4UjA4TlA4SrA4RZA4QdA4PXA4OfA4NpAACmAADcAAEGAAAoAAAAAAA0AADuAAD6AACeAAC6A5WbA5VnA5UNA5TXA5SdA5DZA40fA4zRA4qPA4hTAAA4A4pjA4olA4npA4mrAACmAAEWAADWAAEaAADaA4yjA4xlA4wrA4vpAACmAADWAAEeAAEiAADaAACKA5CPA5BRA5ATA4_jA4-lA49pA48rAACMAACOAADWAACQAADaAAEYAACKAAEgA5RPA5QTA5PjA5ORA5NlA5MrA5LpAACMAADWAACyAACwAACKAADaAAEcAAA0AAFuAADeAAAaAAFMAABOA7ZLA6sbA6RJA5yhA5dVAABOA5fnAAFMA5jNA5ipAADcAACcA5xdA5oPA5njAABiAAC2A5qRAAAkA5wfA5tTAABmA5vjAAFmAAC2AAESAAASA50VAABOA6QdA6PnA54NAAAWA58PA57XAABQAAAcA5-RAAAYA6OZA6BTAABmA6NXA6MfA6LjA6KlA6JpA6IrAACmAAHoAAEAAAECAABKAAHmAAAcAAGuAAB4AAA8A6fhA6aVA6VnAAC6A6ZRA6YdAAAkAAASAAC8A6eNA6ddAAFiAAA8AAAsA6rNA6qnA6nPA6kdAAAWA6mpAADEAAEAA6pjAABWAABKAAB4AAAsA7KhA6_JA6-VA6xnAAFMA61NA60dAAFwAAAAA65PA64ZAAA0AAHiA69dA68pAABAAACcAAAAAAAyA7JVA7IdA7HNA7EnAAAWA7GpAABAAACcAAAsAAAAAAAyA7SJA7RVA7QnA7PdAACEAAAAAAB4AAAyA7YNA7XnA7WpAADEAAEAAAB4AAAsA9RJA8ChA7rVA7qNA7fdAAFwA7lPA7knA7jbAAC6AAAAAAASA7pbA7onAAC6AAASAAAAAAAaA8BNA8AbA73nA70PA7zRA7ydAABeAAA8AACKA72XAAGIAAAcA7_RA78PA77jAACeAAC2A7-jAACeAAC2AACKAAAyAAAaA8QVA8PNA8GdAAFwA8OnA8NbA8MTA8LjAABMAABKAAFsAAAAAAASAAAaA9QbA9PNA9OnA9NXA9MdA89ZA8ufA8tRA8kPA8bTAAA4A8jjA8ilA8hpA8grAACmAAG8AAEAAAHCAABKA8slA8rrA8qjA8ppAACmAAEAAABKAAHGAAHKAACKA88PA87RA86TA85jA84lA83pA82rAACMAACOAAEAAACQAABKAAHAAACKAAHIA9LPA9KTA9JRA9IlA9HrA9GjA9FpAACMAAEAAABKAACyAACwAACKAAG-AAHMAAA8AAAcAAB4AAAaAAAyAABcBcEFBMXDBBQBA_PLA9YJAABcA-ohA-bVA9cbAAAyA9eNAAAaA9gnAAB4A9iXAAAcA9kdAAA8A90ZA9nPAAHMA9pTAAG-A9rRAACKA9tlAACwA9vrAACyA9xjAABKA9zpAAEAAACMA-EfA93PAAHIA95RAACKA97TAAHAA99jAABKA9_lAACQA-BpAAEAA-DrAACOAACMA-GRAACKA-QPA-JlAAHKA-LrAAHGA-NjAABKA-PpAAEAAACmA-aTA-TjAABKA-VlAAHCA-XpAAEAA-ZrAAG8AACmAAA4A-dNAAAaA-ndA-gnAAASA-ibAAAAA-kTAAFsA-mjAABKAABMAAFwA_AVA-rNAAAaA-tbAAAyA-3nA-wRAACKA-0PA-zjAAC2AACeA-2jAAC2AACeA-7PA-6XAAAcAAGIA-9RAACKA-_dAAA8AABeA_CNAAAaA_OdA_JPA_GbAAAAA_InAAASAAC6A_LnAAASA_NbAAAAAAC6AAFwA_9bA_ghA_ZJA_UNAAAsA_WnAAB4A_YpAAEAAADEA_bVAAAyA_dnAAB4A_fdAAAAAACEA_sJA_jVAAAyA_ldAAAAA_nNAAAsA_rnA_qpAACcAABAAAAWA_uVAAAyA_8nA_5NA_2PA_zdAAAAA_1pAACcAABAA_4ZAAHiAAA0A_7dAAAAAAFwAAFMBAZJBAMhBABNAAAsBADnAAB4BAHPBAGjAABKAABWBALdBAKpAAEAAADEAAAWBASVBAPNAAAsBARdAAA8AAFiBAYnBAVRAAC8BAXdAAASAAAkAAC6BA5hBA4VBAddAAA8BAfnAAB4BA3NBA0PBAzRBAkZAAGuBAyTBAnXAAAcBApfAAHmBArjAABKBAtlAAECBAvpAAEABAxrAAHoAACmAABmAAAYBA2XAAAcAABQAAAWAABOBBPVBBOnBBLNBA-dAAASBBIPBBHRBBCfAAESBBGTBBFjAAC2AAFmAABmAAAkBBKjAAC2AABiBBNpAACcAADcAAFMAABOBIyJBFvhBDWVBCVLBBWbAABOBBYnAAFMBBaNAAAaBBcXAADeBBedAAFuBBuZBBhPAAA0BBjTAAEcBBljAADaBBnRAACKBBplAACwBBrrAACyBBtpAADWAACMBB-fBBxPAAEgBBzRAACKBB1TAAEYBB3jAADaBB5lAACQBB7pAADWBB9rAACOAACMBCARAACKBCKPBCDjAADaBCFlAAEiBCHrAAEeBCJpAADWAACmBCUTBCNjAADaBCPlAAEaBCRpAADWBCTrAAEWAACmAAA4BCzbBCYnAAC6BCwNBCrPBCcjAACeBCelAAD6BCgrAADuBCiZAAA0BCkdAAAABCmXAAAoBCofAAEGBCqpAADcAACmBCtdAAAABCvXAAAoAABQBCyjAAHqAABWBDPNBC2dAAFwBDKPBC5fAAEGBDJRBDITBC9jAACeBC_ZAAA0BDBrAADuBDDlAAD6BDFpAADQBDHXAAAqAACmAABmAAAkBDORBDNXAAAqAABYAAAkBDVdBDSnAAASBDUpAABAAADEAAFiBEILBDlbBDaNAAAaBDcXAAAoBDeRAACKBDkPBDhjAADaBDjZAAGAAAAmAAAgBDnnAAFMBDpNAAAaBDzPBDsXAADqBDujAADaBDwlAAEiBDypAADWAAGoBEHXBD2RAACKBD6TBD5ZAADkAACiBEGZBD9jAADaBD_lAADoBEFdBECpAADWBEErAADmAACMAAD4AACiAAAgBEybBEjnBESNBEPPBEOfAAGaAACkBERXAAAoAAAgBEURAAEUBEgPBEXXAAAoBEfZBEeTBEbdAAAABEdfAAGgAACkAABqAAAmBEiXAAAoAAAgBEvNBEsPBEnrAADuBEpjAACeBErZAAHiAACiBEuXAAAoAAAgBExdAAAAAAAWBFePBE_nBE2RAAEUBE6NBE5dAAASAAAkBE-XBE9dAAASAAAkAAFeBFXNBFURBFDjAACeBFFlAAD6BFHpAADQBFTTBFKrAADuBFSXBFRZBFQdBFPfAAA4AACkAAD4AACiAAGoAAGqBFWjAACeAACgBFddBFcpBFbjAAGiAABWAADEAAAWBFuNBFlnBFiRAAEUBFkdAAASAAAkBFtXBFojAACeBFsdBFrpAADcAAGWAABiAAAgAAGeBIBVBGSLBFzbAABOBF_nBF2dAAASBF4jAAC2BF-PBF7XAADeBF9ZAAA0AAAuAAEMBGBNAAAaBGJPBGEXAADeBGGZAAA0BGIdAAFuAAEKBGLdAAFuBGNXAADeBGRZBGQjAAEOAAEMAAEKBHEbBGznBGaNBGXZAABSBGZjAABMAAAuBGmRBGddAAAABGfjAAC2BGlPBGifAAESBGkZAAA0AAAuAAEMBGopAACcBGyPBGrZAAA0BGtdAAAABGvfAAEgBGxjAAC2AAAuAAH2BHBNBG8PBG3ZAAA0BG5dAAAABG7XAAAoAAEKBG-dAAAABHAXAAAoAABQBHDdAAAAAAAWBHaNBHHdAAFwBHXPBHKZAAA0BHWRBHNfAAEGBHVTBHQXAAAqBHUnBHTjAAC2AAAuAAEKAABmAAAkBHZXAABIAABYBHinBHfPBHedAAASAAFiBHhdAAASAAFiBIAdBHtPBHmZAAA0BHoRAAFyBHspBHrfAAEgAAH8AADEBH_pBH-ZBH9jBH8XBH7fBH6rBH1RAAAqBH3TAAEYBH5lAACmAACsAADAAAF-AAFeAABWAAGAAADEAAAWBIhbBIOLBIFdAAAABIHXAAAoBINZBIKNAAAaBIMpAAEIAABAAAAmBIWnBIRXAAAoBIVZBIUpAACcAADgAAAmBIYdAAAABIaXAAAoBIgZBIfPBIeNAAHiAAAWAAAgAAAmBIpLBIonBIldAAASBInjAAC2AAA-AAC6BItdBIsnAAASAAC6BIxjBIwnAAC2AAC6AAA-BLChBKjVBJebBJBLBI4NAAAaBI6dAAAABJAPBI9XAAAoBI_ZAAGAAAFEAADyBJDnAAC6BJbNBJGdAAAABJaPBJJXAAAoBJLZAAHiBJNfAAGkBJZTBJQjAAHqBJYRBJTlAAHsBJVpAAEIBJXrAAHgAACmAAAYAACCAAF8BJddAAAAAAAWBJ6LBJvnBJidAAASBJkNAAAaBJuPBJnXAADqBJpRAACKBJtZBJslAACwAAHEAAFEAADyBJxNAAAaBJ5PBJ0XAADqBJ4ZBJ3lAACwAAHEAAFEAADyBKQdBJ9pAABABKPNBKOTBKNfBKCnAAASBKElAABCBKMPBKLRBKKXBKJZAAA4AAFGAAHkAAHQAAF8AAE-AAFAAAHaBKiNBKhPBKgTBKfRBKefBKXnAAESBKZlAACQBKdXBKcjAAAwAAHeAAHcAAE-AAAkAABmAAF8AAFiBKrLBKmNAAAaBKqPBKpXAADqAABIAADyBLBbBK2NBK1PBKynBKxfAAGkAACkBK0ZAAHiAACiAAF8BK-nBK9PBK8ZBK7dAAAAAAFwAABSAADyBLAdAAAAAAAWAABOBLiNBLFLAAAaBLTbBLSPBLNVBLMnBLLrAAHgAADAAAFMBLRnBLQZAAHiAACiAAFMAAF8BLhVBLgPBLfnBLeTBLbRBLafAAESAAE-BLdpAACcAADQAAFCAAFMAAF8AABOBMEVBLzLBLyPBLpnBLojAAC2AACeBLtbBLsdAAAAAAGSBLxlBLwXAADqAAGIAACsAADyBL9bBL8nBL7PBL6lBL5pAACcAADcAACsAADyAAFMBMDPBMCnBMBpAACcAADcAAFMAADyBMWPBMNLBMMdBMJbAAAABMLnAAASAAC6AAFwBMVbBMUnBMTZBMSdAAAAAAFwAABSAAFMAABOAADyBVtBBR8LBPhbBNAJBMthBMeVAABOBMgnAAFMBMiNAAAsBMqPBMljAABKBMnpAAEABMplAAEiAACWBMspAAEAAAH0BMvVAABOBM1nBMydAAAUBM0pAAH4AABABM5PBM4ZAAGAAAHwBM7pAAH4BM_XBM-NAAAsAAH0AADgBNkVBNPhBNENAAGwBNGnAAC6BNIpAAEABNKjAABKBNOPBNNfAAF-AACIAABaBNRNAAGwBNXPBNUdAAA8BNWpAAFqAADcBNhnBNeRBNbdAAAYBNdpAAFqAADcBNgpAAFqAADQBNjpAAFqAADcBOghBONNBOCnBNpdAAAWBNrpAADEBN9PBNuZAAGABNwjAABKBNyXAAFeBN0fAAF-BN2rAAGcBN8RBN7TBN6lAAECAACmAAEYAAAqBOBZBOAfAAH8AAEgAAA0BOIPBOFdAAFiBOHfAAF-AACIBOMfBOLZAAH8AAA0AACIBOfdBOUPBORnAABUBOTXAABYAABIBOWnAABUBOefBOZTAABmBOdZBOcpAAEAAAH0AAA0AACIAAFwBOyNBOnPBOkdAAFiBOmpAAHaAABABOtnBOqdAAAWBOspAADEAABABOxfBOwZAAH8AAA0AACIBO4PBO3dBO2XAABYAABIAAFwBPOnBPNdBO8RAAAYBO-TAABmBPMlBPLrBPKjBPJZBPIfBPHXBPGpAACmAADQAAAqAAEGAAA0AACeAADuAAD6AAFwBPgfBPfdBPeZBPTTAABmBPdjBPclBPbrBPaXBPZpAACmAADcAABIAACYAACWAABaAAA0AAFwAACIBQRJBP0hBPlnAAFMBPnNAAAsBPxPBPsVBPrZAAA0AAC4BPujAABKBPwlAAEiAACWBPzpAAEAAAAEBQGVBP3NAAAsBQDPBQAnBP7dAAAUBP9XAAAcBP_ZAAA0AAB8BQCZAAA0AAC4BQFdAAA8AAACBQQnBQJdAAAUBQPjBQMNAAAsBQOPAAHuAAACAAA-AAC6BRJVBQkhBQVdAAA8BQXXAAAcBQjZBQalAACwBQinBQdNAAGuBQhPBQgjAABKAAG0AAACAACWAAB8BQ6nBQvNBQodAAAWBQqjAABWBQuPBQtZAAGuAAC4AAGiBQ3PBQydAAA8BQ2pBQ1jAAGWAACeAADcBQ5dAAA8AAACBRCNBQ_PBQ-ZAAGuAAC4BRBXAAAcAAB-BRGPBRFXAAAcAAGIBRIXAAAcAAB-BRrhBRenBRZNBROdAAAWBRYPBRRjAABKBRXTBRUpAADEBRWlAAECAAG0AADGAAA6BRdPBRcdAABUAAFwAAA6BRqPBRlNBRkTBRjlAAECAACWAADGBRpZBRojAABKAABMAABSAAA6BR7nBR0NBRzPBRwdAAAWBRyjAABWAAA-AAA6BR6PBR5dBR4XAABQAABIAAFwAAA6AAC6BS4JBR_NAAAsBS3PBSShBSPnBSMbBSFVAAC6BSHRAAC8BSJjAABKBSLrAAEeAACqBSOdAABUAAFiBSRjAABKAABWBSiVBSfbBSanBSXRAAC8BSZZAAA0AAB2BScRAAC8BSeZAAA0AAB2BShZAAA0AAB2BSwbBSrnBSmXAAC-BSqZBSpjAAHuAAAwAAB2BSvZBSujAAHuAABWAAB2BS2ZBS1dBS0XAAC-AAFeAAFiAAB2AAB6BUAhBTPVBTGbBS9nAAC6BTDNBTCPBTBfAAF0AACIAADYBTFpAAEAAADEBTIdAAA8BTONBTNPBTMZAAGuAAC4AADYAAFiBT_bBTonBThNBTgPBTfTBTcRBTXdAABUBTZjAABKBTblAAECAAG2BTedAABUAAFyAACGAADYBTnZBTmPBTldAABUAAFwAAB6AABSBT2NBT1PBTwRBTvfBTulAAECAACWAACIBT0dBTzrAAHoAACYAAAYAADYBT-PBT9dBT8ZBT7jAABKAABWAABSAAAWAAB6AABOBUmVBUPbBUOnBUNPBUKNBUHfAAF0BUJpAAFqAAF2BUMpAAFqAADcAADYAAFMBUlPBUcNBUbTBUWRBUVZAAGuAAC4BUanBUZXAAAcAAF6AAFMAACGBUknBUjpBUiZBUhdAAA8AAFiAAB2AADcAAFMAADYBVsbBVrnBVYNBVXPBVWTBVFRBVEfBVDZBU6dBUxXAAA4BU5jBU4lBU3pBU2rAACMAADUAADgAADOAAAwBVCjBVBpBVAlBU_rAACMAADUAADOAABAAAA-AADSAADMBVVrBVUXBVTdBVSfBVRZBVQjBVPlBVOpAACmAADQAADOAADKAADSAADMAAFyAAAqAACqAACGAADYBVqPBVpZBVolBVnpBVmjBVlrBVkXBVjdBVifAACmAADMAAFwAABIAADUAACeAADcAADOAABSAAB6AAFMAABOBZXLBXwbBWrJBWChBVzVAABOBV1nAAFMBV5PBV4rAAEeAACYBV_NBV8pAADcBV-XAAFeAAAgBWBpAAFcAAH0BWEVAABOBWqnBWhdBWMPBWJXAABQBWLZAAGAAAAmBWONAAAWBWQRAAAYBWgZBWTTAABmBWfXBWefBWdjBWclBWbpBWarAACmAADAAAH2AACsAAEMAACkAAAgAACiBWpZBWmNBWlpAADEAABABWoPAAGAAAH6AACiAAB4BXNhBW8VBWvnAAC6BW3NBWydAAFiBW2fBW1PAAF-AAF8AACIBW7PBW6ZAAGAAAFEAADyBXINBXHPBXEnBXBdAAAWBXDZAAGAAACiBXGfAAF-AACIAAF8BXMPBXLZAAGAAABSAADyBXvPBXgNBXfnBXSdAAAWBXcVBXVpAADEBXbTBXYZAAFSBXajAABWAAAuAAFCBXepAADEAABAAAB4BXsVBXrnBXqjBXldAABiBXplBXopAAGWAADcAACsAACeAAB4BXuZAAGAAABSAAF8BYSJBYDhBYCVBX1nAAFMBX5NBX4lAAD6AACWBX9PBX8ZAAA0AAC4BYBpBYAdAABAAAACAAAEAAAyBYRVBYQnBYHdAACEBYPjBYKNAABWBYOPBYNZAAA0AAC4AAACAAH-AAB4AAAyBZWVBZHhBZANBYvnBYYdAAAWBYmXBYbjAAAwBYdpAADEBYlPBYkTBYjZBYilAACwAAG0AAC4AAFCAAEEBYuPBYtZBYqjAABWBYslAACwAAG0AAB8AAB-BY5XBY0dBYzlAABCAACWBY4lBY3ZAACwAAC4AACWBY_PBY-ZBY9lAACwAACWAAB8AAB-BZGPBZFZBZElAACwAAHEAAC4AADyBZVPBZUnBZPNBZMdAAAWBZOjAABWAAH-BZTpBZSjAAGWAACeAABGAAB4AAF8AAAyBcDJBaohBZ3VBZsNBZrPBZonBZfdAAFwBZhbAAC6BZnTBZkfAAEGBZmZAAA0AAC4AABmBZqlAAD6AACWAADYBZ2PBZzbBZwnAAC6BZyZAAA0AAB2BZ1ZAAA0AAB2AAB6BanPBaONBaFRBaAnBZ_bBZ-fAAGaAACkAAAyBaETBaDlAAD6AACWAACGBaNbBaKnBaJXAAGIAAG4BaMrAADuAACYAAAyBambBabnBaaZBaVRBaUXAAGMAAByBaZXBaYdAABgAAGQAAByAAB2BalZBagRBafjAADKAABWBakdBajrAAEeAACYAAAWAAB2AAAyAADYBbCVBbBPBa4NBatZAAA0Ba3bBa2nBazRBayjAABMAAAuBa1jAABMAAAuAAB4AAC4Ba-bBa9nBa8ZAAA0AAB2AAB4BbAZAAA0AAB2AADYBcCbBcBPBcAZBb_nBbwRBbvTBbgNBbffBbWXBbNdAAA4BbVjBbUlBbTpBbSrAACMAADAAABAAACsAAA-BbejBbdpBbclBbbrAACMAADAAACsAADgAAAwAACkBbudBbtXBbsfBbrjBbqlBbppBborAACmAADAAADCAACsAAA2AACkAAByAAGQAACGBb-XBb9rBb8dBb7fBb6jBb5lBb4pAACmAACoAACsAACuAACkAAG6AACqAAG4AAB4AACiAADYAAAyAABcBvCDBoLBBeqLBdjhBcKJAABcBccVBcNbAAAyBcXZBcUdBcRNAAGQBcTPAAHMAAAGBcWrAACyAABsBcbXBcapAADgAAFWAAAQBdONBcpbBcgdAAFiBcipAADCBcoPBcnTBcmfAAFKAABoAABkAAGCBdFPBdARBctpAACoBc_TBcwjAAA2BcyrAAG8Bc-dBc1nAAAWBc9ZBc4lAAHCBc8XBc7fAAA4AACUAAE8AACaAABsAAEkBdCnAAB4BdErAAHGAAEmBdNdBdInAAAWBdMXBdLjAAA2AAE2AAD2AABwBdiPBdhZBdSbAAGABdgdBdVnAAB4BdfXBdefBddjBdarAAHGBdcRAACuAAEmAABMAAEwAABIAAFwAAAOAAAGBdlJAABcBeFVBd6NBdpbAAAyBd3PBdsdAAGQBd2TBdvZAAGYBdzRBdyXAAByAAAQBd1fAAHAAABoAABkBd5XAAByAAD2BeEPBeBRBd-bAAAyBeAZAAHMAAAOBeDfAAHIAAEoAAAGBedNBeMdBeJbAAFiBeLnAAAWAAC6BecPBebRBeSbBeRpAAHQAABABeaTBeZpBeYjBeXnAABWAAC6AAA-AABAAABkAAFyAAGCBepPBeodBenXBemZBejbAABYBelnAABQAAC6AAAOAABIAAFwAAAGBjCbBf3JBfQhBfFNBewVAAAyBeypAABGBfCPBe7dBe2nAAB4Be4jAACeBe6RAAHWAACgBfBfBe-nAAB4BfArAADuAABsAABoBfEXAADwAAD2BfPPBfIVAAAyBfKnAAB4BfOdBfNjAAGiAABWAAAWAAAGBfSVAAAyBfsdBfjXBfapBfXNAABGBfZPAAD8AAAGBfiZBfhfBfeNAADsBfgPAAHYAAAGAACUAAC0BfrpBfqjBfpZBfoPAAEEAAD2AAAQAAAwAADgBf2pBf1jBfwNAABGBf0lBfzPAAEEAAAGAABCAAA-AABABgphBf6VAAAyBgmdBgfZBgQXBgNfBgAjAAH-BgCnAAB4BgEpAAGyBgMNBgLPBgKRBgJTAAA4AAEkAACgAAE2AABWBgPpAAGyAACUBgePBgdRBgUpAAGyBgcTBgbNBgYjAAH-BganAAB4AADiAABIAAEkAAAqAAD2BglNBgkXBgjjAAH-AACaAAAQAAAOBgonAAB4AACEBgrVAAAyBivNBiIdBh5PBhqRBhbTBhQXBg9ZBg0fAAA4Bg8jBg7lBg6pBg5rAACMAACOAACUAACQAACSBhHfBhGjBhFlBhEpBhDrAACMAACyAAC0AACwAACaBhPjBhOlBhNpBhMrAACMAACOAACUAACQAACSBhaZBhZjBhYlBhXpBhWrAACMAAE6AADgAAE8AAAwAAAQBhpXBhoZBhnfBhmjBhllBhkpBhjrAACmAAEWAAEkAAEaAAEyAAEYAAEcAAE4Bh4XBh3ZBh2fBh1jBh0lBhzpBhyrAACmAAEmAADQAAEqAADKAAEoAAEsAAAqBiHjBiGXBiFfBiEZBiDlBiCpBiBrAACmAAEeAAE0AAEiAAA0AAEgAAD2AAE2BiuPBitRBisTBirfBiiXBiZZBiYnBiXjBiWlBiVpBiUrAACMAABsAABAAAGEAAA-AACEBihjBiglBifpBierAACMAABsAABAAACwAAA-BiqjBiplBiopBinrAACMAABsAABAAAE8AAAwAABoAABkAAFyAAGCBjBdBjAPBi_ZBi-fBi9XBi8jBi7pBi6lBi5rAACmAAEuAAD6AADcAACeAABIAAEwAAAOAAAGAAFwBlsJBlPPBj4hBjnNBjMVBjJdAAFwBjLfAAEGAABoBjkRBjhTBjQrAADuBjSnAAB4BjUjAACeBjWlAAD6BjYpAADQBjgXBjfZBjedBjdfAAA4AACUAABsAACaAAE8BjjpAADQAAEkBjmrAADuAAEmBj3dBj2ZBjrVAAA0Bj1pBjuRAADQBj0XBjxnAABgBjzjAAGiAABWAAFeAAHaAAAOAAFiBkEVBkBNBj8ZAAA0BkARBj_XAAAqAAAQAAF4BkDZAAA0AAAOBlAdBkrZBkiXBkbfBkSRBkNpBkMnAAD-AAC6BkRNBkQTAAA4AAEkAAHaBkapBkZjBkYlBkXrAACmAAEmAAHOAAHSAAHQBkhRBkgpBkfnAAD-AAC6AACUAAEoBkqRBkppBkorBknnAAD-AAC6AAE6AADgAAF6Bk_pBk-XBk9RBkyfBkxnAAD-AAC6Bk8NBk7TBk6jBk5lBk4rAACMAACOAACQAACSAAFKAAAOAAF4AAAQAAC0BlORBlNpBlMNBlLTBlKrBlJjBlIlAACMAAGEAAA-AABsAABkAAFiAABAAAAkBlrdBlqNBlVhBlUpAADcAAHUBlXVAAFwBlpXBloZBlnfBlmpBlfRBlenAAD-AAC6BlljBlklBljrAACmAAEmAAHOAAE2AAHUAAF-AAGAAAD2AAAGAABuBmWhBmVVBmGdBlxpAABABmFZBmENBmBXBmAfBl3jAAAwBl5lAABCBl_PBl-RBl9TAAA4AAEkAAHQAAE2AACUBmDlAABCAAE8AAHaAAFWBmUPBmTTBmSNBmRRBmQrBmNZAACyBmPfAACOAABoAABsAAAkAAFiAABkAABuAABOBoKVBn3PBnmNBnVRBnETBm7XBmwdBmvpBmoZBmhfAAA4BmnjBmmlBmlrAACMAAFOAAFQAAFkBmujBmtlBmsrAACMAAFOAAFUAACaAAFcBm6fBm5rBm4jBm3lBm2pAACMAAFcAAFgAAFmAABsAABoBnDjBnClBnBrBnApAACMAAFcAAFOAAE8AAFoBnUdBnTXBnSpBnRZBnQfBnPrBnOjBnNlAACmAAEaAAEyAAEWAAFKAAFSAAEkAAFaAABkBnldBnkpBnjXBnijBnhlBngrBnfZBnefAACmAAEoAAF4AAEmAAEqAADKAAF6AADQAAAkBn2pBn1dBn0XBnzfBnyjBnxrBnwZBnvlAACmAAD6AAAOAAEuAACeAAFYAAFeAAFiAADcBoJNBoIdBoHpBoGjBoFXBoEfBoDrBoCZBoBlAACmAAEiAAGAAAEeAAF-AAD2AAE2AAE0AABuAAAGAABOBrLJBqIhBozVBogNBoRdAAFwBoVPBoUfAAEGAABoBobLBoYbAABOBoaXAABIAAD2BofbBoeXAABIAAD2AABuBooLBojbAABOBonPBomZAAA0AAAOAAAGBoubBotPBosZAAA0AAAOAAAGBoyPBoxZAAA0AAAOAAAGBpzPBpKLBo9bBo8dBo5NAAFiBo7ZAAGAAAAOAAA8Bo_nAAFMBpJZBpCrAAEeBpIdBpHpBpGRAADQAAEmAAFqAAA8AACiBpgNBpfdBpeXBpPnAABgBpRjAACeBpTpAADcBpdZBpcfBpXrAADuBpbRBpaTAAA4AAEkAACgAACUAACaAAAcAAA8BpybBpxZBpwdBppRBpmnAABeBpojAADKAABWBpvfBpsnAAGgBpujAAGiAABWAACkAAA8AAAOAAGwBqHNBqGXBp7LBp4bAAFeBp6pAADcAAFqBqBbBqAdBp_jAACeAAE2AAA8BqFdBqEpAADcAAFqAAA8AAAcAAAGBqsVBqjNBqMdAAFwBqWLBqPbAABOBqRZAABSBqVjBqUXAABIAAAQAAAuBqcPBqZZAAA0BqbfAAEGAABoBqibBqhjBqgXAABIAAD2AABKAABuBqrPBqoLBqnZAAA0AAAOBqqZAAA0AAAOAAAGBrKXBrJdBrIZBq9LBq2bBqzPAABYBq1NAAFeAAAGBq8nBq5PAABQBq7NAAAWAAAGAAC6BrHfBrGpBrFjBrErBrDlAACmAACsAADAAABKAAEAAACkAACiAAA8AAAcBtNhBsoVBsnPBr6LBrZbBrUdBrTNAAFiAAAsBrYNBrXfAAF-AABoAAAsBrvdBruNBrdnAAAWBrfpAABABrtZBrilAABCBrkrAACyBrsRBrrXBrqTBrpfAAA4AACUAAEkAAE8AAC8AAFWAAAsBrzZBryrAACyAABsBr5NBr4pBr3XAADgAAAQAAFWAAAOBsSbBsPdBsONBr_lAABCBsNXBsCpAABABsEjAAAwBsMRBsLTBsKZBsJfAAA4AACUAACaAAEkAAC8AAE8AAAsBsRnAAC6AAAUBsmZBsXdBsWpAABAAAH4BslTBskNBsjRBsifBsdlAACQBshXBsgrAACOAABsAAE8AABoAAAkAAAsAABkAAFGAAF8BtMNBtLXBs8LBstbAAFeBs7dBswnAAAWBs6ZBs5fBs4PBs3RBs2TAAA4AAFCAAC8AAF8AACkAACiAAA8BtKbBtJdBtIPBtHRBtGTBtFZBtEfAAA4AACkAACiAAFCAAC8AAF8AAA8AABOAAAcAAAsBulVBukPBt5LBt4NBtXbBtUdAAFiBtWpAAHaAAEABt3RBtcnBtbjAABWAABKBt2TBtpZBtodBtnlBtmpBtlrBtkjAACMAABKAADAAAEAAACsAABUBt1jBt0pBtzXBtydBtxlBtwrAACMAADAAACsAABUAAAQAAEAAAAuAAFCAAC8AAAsBuVbBuUNBuTRBuSTBuHdBuGjBuFlBuEpBuDrAACMAADAAAEAAACsAABKBuRnBuQjBuPrBuOlBuNpAACMAAEAAACsAABsAABKAAAUAAFCAAC8AAAsBujNBuiTBuhRBugpBufjBuelBudrAACMAADAAACsAABKAAEAAAC8AAFCAAAsAAF8BvBNBvAPBuxLBuwdBurbAAFiBuvXBuunAAAWAAC6AAAcAAA8Bu_bBu-dBu9XBu8ZBu7fBu6RBu5TAAA4AAFCAAC8AACkAACiAAAcAAA8AABOAAF8AAAsB0aLBxxbBwcnBvnJBvIhAAFMBvKVAABOBvadBvRXBvONAAAWBvQPAABQAAAGBvZBBvUNAAAWBvYZBvXPAAGAAAAGAAAOAAAcBvmBBvlpBveNAADEBvkjBvjlBviPAAGWAAAGAABCAAA-AABAAAA8BwHNBvqdAAAWBv4VBvthAAC6Bv1PBvwpAADEBv0TBvzfAAFKAABoAABkBv3jAABWAAE2BwChBwBPBwARBv9pAADEBv_fAAF-AABoAAFyAAGCBwGPBwFpAADEAABAAAGCBwbPBwYVBwLhAAC6BwXBBwSdBwPRAAAYBwRjAABiAACeBwWpBwVjAAGWAACeAADcAAAsBwaZAAGAAAAOAAAGBxEhBwrJBwgVAABOBwmPBwldBwkjAABiAAC2AAASBwqNBwppAADcAACcAAAGBw3VBw2dBwzPBwwRAAAkBwyfAAF-AACIBw1NAAFiAAAGAAASBw_PBw-dBw7ZAAGABw9NAAFiAAAOAAASBxDNBxCXAAFeAAD2AAAGBxaJBxHVAABOBxZBBxYdBxTXBxSfBxRZBxOPAABYBxQNAAFeAAAGAAHwAACIBxXZBxWPAAGAAAD2AAAQAAASAAB4BxoPBxhNBxgRBxfdAAAkAAASAAEUBxnBBxmdBxlRAAAkAAEUAAASAAAsBxwNBxvBBxuRBxtXAAFeAAD2AAEUAAB4AAAGBydnByGJBx1hAAFMBx5VBx4dAACEAAAAByFBByEdByDXByCZBx_PAABQByBNAAAWAAAGAAC4AAAoAAAAAAAyByONByLVByKdAAAWAAAAByNdAAAWAAAABycBBybPByaZByZdByWhByVXAABQAAAoByYXAABQAAAoAAAAAAAOAAAGAAAsBzRhBy2JBypVBykPByjZAAA0AAC4ByoNBynXAABIAAAoAAAGByvPByupBytrAAEeAACYAACcBy1XBy0NByzpAADcAACcAAAGAAAoBy8VBy7XBy6pAADgAACcAAAoBzQBBzPPBzOZBzNdBzMXBzLfBzKpBzJjBzIrBzHlAACmAACWAACYAAC2AACcAACIAAAoAAAAAAC4AAA6AAAyBzdJBzcVBzbZBzadBzXPAAA0BzZNAABSAAAGAAAAAAC4AAC6B0ZVB0YBB0FPB0ERBzzNBzydBzxXBzwpBzvjBzulBztrBzsZBzrfAACmAACIAAC4AACYAACWAAC2AACcAAAoAAAAB0DZB0CdB0BpB0AXBz_jBz-lBz9rBz8fAACmAACIAACYAACWAACeAAAoAACcAAAAAAAOAAEUB0XNB0WXB0VjB0UpB0TdB0SrB0RfB0QlB0PZAACmAAC4AACWAACIAACYAAAAAACcAABaAAAoAAAGAAB4AAC6B5EbB3lJB0-hB0tnB0gVAAC6B0sPB0rNB0qRB0ldAABeB0pTB0orAADuAABsAABkAACKAAAaAADYB09PB02VB01NB00RB0zdAAFwAAASAACKAAAaB08NB07RB06jAACeAAC2AACKAAAaAADYB1WVB1NnB1MNB1LPB1KRB1JTB1GZAAA0B1IjAABMAACaAACGAACKAADYAAAaB1VPB1UNB1TRB1SdAAFwAAASAACKAAAaAADYB3UBB29nB2aXB2HdB12ZB1lfB1kPB1jRB1iTB1hNAAA4AAAaAACGAACKAADYB11RB10PB1zTB1yNB1xjB1wlB1vpB1urAACMAACOAACUAACQAACSAAAaAACGAADYAACKB2GNB2FRB2EjB2DpB2ClB2BrB2APB1_TAACMAACGAADYAACyAACwAAC0AACaAACKAAAOB2ZNB2YTB2XfB2WrB2VjB2UlB2TpB2SPB2RRAACMAACKAADYAABAAAGEAAA-AABsAABoAABkAAAaB28ZB27PB2sdB2rRB2qpB2pjB2olB2nrB2mNB2lTAACMAACGAAAaAAE6AAE8AAAwAADgAACKB26TB25rB24lB23jB22pB21RB20NAACMAAAaAACKAABAAAAwAAE8AABsAABkAADYAAAQB3TdB3SPB3RZB3QfB3PRB3OpB3NjB3MlB3LrB3KNB3JTAACMAACGAAAaAACYAACWAAC2AACcAACKAACIAAHwAADYAAASB3kPB3jZB3idB3hRB3gfB3fXB3eNB3dTAAA4AACGAAAaAAAcAACkAACKAAA8AACiAADYB4bhB30VB3pnAAC6B3zPB3ydB3xRB3wNB3vpAABAAACcAAAaAACKAAASAADYB4aBB4HnB4GZB4FPB4EdB4DXB4CfB4BRB4ATB3_NAAA4AAAaAACGAACKAADMAADeAAFuAADYAADSB4ZdB4YXB4XNB4WfB4VjB4URB4TZB4STB4RPAAA4AADYAACGAADSAACKAAC2AACIAAAaAADeAAASAABcB5DBB4wVB4vnB4uPB4tRB4sTB4rNB4qlB4ppB4orB4njAACMAADaAADUAADWAADOAAAaAACGAACKAADYAAFMB5CnB5BNB5AXB4_dB4-ZB49fB48PB47RB46TAAA4AACGAACKAADYAADMAADSAAFuAADeAAAaAAFMAABcB54JB53PB5UhB5TNB5MVB5LdAAFwAAAAB5SRB5RTB5QpAADQAAEIAACGAACKAAAaB5YVB5XZAAA0AAC4B52BB51ZB50dB5zXB5yRB5xnB5kfB5jNB5iTAAA4AACGAAAaB5wpB5vNB5uTB5tjB5slB5rrAACMAACOAACQAACSAACGAAAaAACUAAC6AACKAAAoAAAAAAC4AAAyAADYB6EhB6DVB6CPB6BZB6AdB5_pAABAAAEIAAAAAAC4AADYAABOB6iBB6hVB6gPB6fpB6edB6dXB6cNB6bRB6aTB6ZnB6YZB6XrB6SfAAA4B6WjB6VlAACMAADOAADaAADUAAC4AAFMAACGAACKAAAaAAAoAAAAAADWAADYAABOAABc"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(1, 6, 9), (1, 6, 10), (2, 4, 8), (2, 4, 9), (2, 4, 10), (2, 5, 6), (2, 5, 8), (2, 5, 9), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 8), (3, 4, 9), (3, 4, 10), (3, 5, 6), (3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 9), (3, 6, 10), (5, 6, 9), (5, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_036 : witnesses036.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses036.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model15351
