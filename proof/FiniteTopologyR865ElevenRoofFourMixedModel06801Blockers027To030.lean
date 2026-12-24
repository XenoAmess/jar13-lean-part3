module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1408, 1984, 2016, 2016, 1536, 1536, 0, 0, 0, 0]

def facets : List Nat := [130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 552, 560, 580, 584, 592, 1025, 1026, 1064, 1072, 1092, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[68, 520, 528, 544, 576, 1032, 1040, 1056, 1088], [40, 80, 528, 544, 1040, 1056], [130], [132], [257], [513], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052678, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3084, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15465, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055849, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263180, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1315945, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12480, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1052864, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨165, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10252, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263552, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24960, ⟨[(3,6), (4,6), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133504, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3365, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133413, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15651, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨15680, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨145728, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535872, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5126, ⟨[(2,7), (3,7), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨145699, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨535562, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5312, ⟨[(2,8), (3,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨535843, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨3856, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102176, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557136, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨165376, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨98352, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4688, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨166160, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561664, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨532486, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨601376, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨102915, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨98387, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨598021, ⟨[(2,6), (3,6), (1,7), (3,7), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589827, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨103008, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨196768, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨655552, ⟨[(2,8), (3,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨98453, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103109, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3566592, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114117, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨327689, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162697, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17052, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114307, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨16986, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115209, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114272, ⟨[(1,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162860, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327852, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115372, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327786, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162794, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115306, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨111264, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107168, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1056035, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081488, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1056064, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1090048, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨565392, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532672, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572870, ⟨[(2,6), (3,6), (2,7), (3,7)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2105356, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1576256, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1055754, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1641760, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107013, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107203, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8848, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨102211, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196613, ⟨[(1,7), (3,7), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196803, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨3398, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12451, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540992, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20490, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101653, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20771, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24588, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20800, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨540682, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99845, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨21516, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98585, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨133322, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨145418, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263494, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1820, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2138256, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2138624, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨598176, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1315850, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352416, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1052773, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨6154, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2101258, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594480, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨330288, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨275776, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4758, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨12620, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164124, ⟨[(3,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨297472, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1118211, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2166787, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨396, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨24869, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595104, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨115865, ⟨[(1,7), (4,7), (0,8), (3,8), (3,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1680, ⟨[(0,8), (3,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨133446, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24902, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606217, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594949, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨330389, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨795968, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595977, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨348163, ⟨[(2,6), (4,6), (1,7), (2,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨295184, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2832, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17168, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114505, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨197001, ⟨[(1,7), (4,7), (3,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100873, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2163077, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328069, ⟨[(1,7), (3,7), (3,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115589, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101253, ⟨[(1,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163926, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨795658, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨563472, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606597, ⟨[(2,6), (4,6), (1,7), (3,7), (3,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨596357, ⟨[(1,7), (3,7), (3,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20870, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6534, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21888, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨595337, ⟨[(1,7), (4,7), (3,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨5514, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100233, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1771808, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨606496, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2031904, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2654480, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨573712, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655366, ⟨[(2,7), (3,7), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2687264, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2102032, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791312, ⟨[(0,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115488, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327968, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101152, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162976, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100000, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1084288, ⟨[(3,8), (4,8), (0,9), (4,9), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨145513, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163984, ⟨[(0,8), (3,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨589920, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨557338, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨557206, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨655754, ⟨[(2,7), (4,7), (3,8), (4,8), (2,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2621450, ⟨[(2,6), (4,6), (2,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573258, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨786442, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559626, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558986, ⟨[(2,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541062, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2621830, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786822, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560006, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558598, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨540963, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590122, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨532643, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133132, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20585, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20684, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295068, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨275747, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4659, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨101036, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198944, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208899, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨209456, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨163893, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1064972, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨294969, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨295002, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328003, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198192, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨263952, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198227, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1573056, ⟨[(2,6), (3,6), (2,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨598316, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨541264, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨330323, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1053328, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨196908, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨154256, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨153763, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨25145, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2617, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2650, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052835, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨23715, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2134067, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (1,8), (0,10), (4,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨319632, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨393228, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328864, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨532581, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨12853, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1589, ⟨[(1,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1130784, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1130819, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1098000, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1085491, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨99942, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1572965, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨8988, ⟨[(3,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114412, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨100140, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107308, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨328899, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨543845, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107401, ⟨[(1,7), (4,7), (3,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨1114214, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨557107, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1118304, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨533072, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198425, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1130505, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1097785, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101994, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1118537, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨589990, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨590153, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨533274, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [132]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1085722, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨590021, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4890, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨3241, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨133289, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263337, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196710, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨107110, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8790, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨2163011, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101187, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115523, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24745, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨123033, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100970, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2101638, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨263461, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100035, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [68, 520, 528, 544, 576, 1032, 1040, 1056, 1088]⟩⟩,
  .edge ⟨535657, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 80, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BzcRAwNPAQaFAAFHAADsAHDDACYnAA_hAAKLAAHuAAMBAABWAAONAAAoAAmZAAbJAASfAAFWAAUTAADgAAWbAAAAAAYVAAAwAAapAAACAACKAAddAAEkAAfXAAEmAAlTAAifAABKAAkpAAACAAHoAAGqAA8JAApfAAFWAAvTAAsVAAD0AAudAAEKAAF2AAxbAABMAA3XAA0jAAAeAA2VAAAWAABCAA7VAA6lAAAaAADmAAAGAA-dAAFkAAF2ABBNAAAoABvZABUJABFfAAFWABHTAADgABRBABKLAAAUABMbAAAAABOVAAAwABQpAAACAACKABTdAAEkAABwABqBABXLAAAUABZVAAAwABbbAAAAABpfABeXAAEmABgdAAEkABipAAACABkrAAFmABmTAABKABojAAE6AAGSAABEABsdAAEkABupAAACAAHmACLJAByfAAFWACETAB1VAAD0AB3dAAEKACBBAB6bAABMAB8XAAEIAB-pAACQACALAAAUAAHgACDpAACQAAHmACIBACHLAAAUAABYACKdAAFkAABwACRLACOBAAAUACQlAAFoAABmACXTACWfACVpAACQAAHgAABEAABGADuZACbNAAAoACxBACeLAAAUACwhACpJACiTAADgACkfAABeACmpAAACACobAAAAAACKACrdAAEkACvTACufAABQAABAAAGcAAFSADNJAC0TAADgADKhAC_fAC4LAABEAC6VAAAwAC8bAAAAAC-XAAEmAAIaADBVAAAwADDbAAAAADHLADGpAAACAACKADJXAAEmAAIaADMdAAEkAAD6ADrhADiLADRVAAAwADTbAAAAADhTADWXAAEmADYpAAACADarAAFIADcdAAEkADejAABaADglAAFEAABiAAHiADkXAAEmADmbAAAAADqTADpVAAAwAAIaAAGqADtdAAEkAAD6AGOhAEfBADyNAAAoAD0LAAAUAEKJAD3fAABeAEJTAD6VAAD0AD8XAAEIAD-bAACeAEAdAAEKAECjAACiAEElAAEUAEGpAABkAEIrAAESAABiAABKAEeTAEdfAEOXAAEYAEQbAACaAESVAAC4AEUdAAEWAEWjAACiAEYlAAEUAEapAABkAEcrAAESAABiAABAAABGAFTLAFMTAE1fAEkJAABEAEmVAAFKAEobAACCAEqXAAFGAEspAAByAEujAABaAEwdAAFCAEylAAFEAE0rAAFIAABiAFJJAE4VAAD0AE6NAAAoAE8XAAEIAE-dAAEKAFAbAACeAFCjAABaAFElAAFEAFGpAAByAFIrAAFIAABiAFLNAAAoAABAAFONAAAoAFSJAFRfAABEAABKAABGAF3JAFeTAFXVAAD0AFZNAAAoAFbXAAEIAFdbAACeAAAGAF2fAFhNAAAoAFtXAFkjAAAeAFsdAFnlAAEGAFppAACGAFrVAAAWAAAMAAF2AFxbAFwdAAAcAAF2AF1VAF0jAAFQAAFOAAAGAABKAF5NAAAoAGNTAGMfAGDXAF-VAAAWAGApAAFMAGClAADmAAAMAGHbAGGdAAAcAAF2AGLVAGKjAABCAAFOAAAGAABAAABGAG0JAGlTAGSVAAD0AGiBAGdfAGWbAACeAGYXAAEIAGaLAAAUAGcNAAAoAAFSAGfNAAAoAGhLAAAUAAFSAGkXAAEIAAECAGzfAGsBAGpLAAAUAGrNAAAoAAFSAGuNAAAoAGydAGxlAAEGAABmAAD6AABKAG2NAAAoAHCLAG5BAAAUAHBTAHAXAG_fAG-lAADmAABmAABAAAECAABGAAFSAL3hAIQLAH7nAHIBAAAUAHKNAAFSAHeJAHNfAABEAHVTAHQVAAD0AHSZAADaAHUXAAEIAADWAHbVAHYXAAAWAHalAAAaAADmAHdjAABaAABCAHyXAHhVAAAWAHjjAAAeAHvTAHmfAAFGAHodAAEyAHqrAAE8AHuZAHtlAAFEAAGOAACsAHxdAAEyAABuAH6ZAH5TAH2fAABKAH4lAAFEAAGOAAGsAADWAINTAIKfAH_JAABEAIBBAAAUAIDXAAFGAIJZAIGbAACAAIIVAAFKAAA0AADWAIMlAAFEAAFeAIPlAAFEAAFeAKQBAJRnAIUNAAH2AI8JAIXfAABeAItTAIqZAIbVAAD0AIdXAAEIAIfbAABUAIhdAAEKAIjlAAEUAIlpAABkAInrAAESAIpjAACiAABiAIsXAAEIAADWAI1ZAIwVAAD8AIybAABUAI0jAACiAABCAI7XAI4bAABUAI6rAAESAADMAADWAJIZAJFTAJAfAABKAJCVAAD8AJElAAEUAAGOAJHXAAEiAAGsAJQTAJNfAJMXAAEYAADWAJPlAAEUAAGOAABGAJrTAJeJAJVfAABeAJbZAJYVAAD0AJadAAEKAAC2AJdXAAEIAADWAJofAJhXAAEYAJnZAJkVAAC4AJmbAACaAAA0AADWAJqlAAEUAAFeAKDfAJuJAABeAJ8ZAJ3NAJyVAAA2AJ0bAAAQAJ2lAAEUAAEcAJ7dAJ6lAAEUAAFeAABuAKCdAKBXAKAlAAEUAAFeAADWAACsAKPZAKMNAKHVAAA2AKJbAAAQAKLlAAEUAAEcAKOlAAEUAAFeAABKALMJAKxZAKwNAKfnAKWTAABGAKYfAABAAKabAAAQAKcVAAA2AKepAAASAACKAKhTAABGAKjVAAA2AKpfAKmbAAAQAKolAAEGAAEcAKrbAAAQAKvXAKudAAC0AAC2AAA0AAAOALBnALANAK1fAABAAK5TAK4XAAEIAADWAK_XAK8VAAAWAK-jAAAeAABCAADWAAAOALLXALETAAEIALKfALJdALIlAAEGAAFeAACsAABKAADWAL2NALlZALanALRbAAAQALTdAACqALVpAAASALZTALYfAABKAAHoAAGoALcVAAA2ALebAAAQALkfALjXALidAAC0AAC2AAA0AAHeALtnALsXALpVAAAWALrdAACqAACsAADWAL1fAL0XALzTALylAADmAAFeAAF-AADWAAHeAAAOAOlZAM6NAMbnAMEJAL9TAABGAL_fAABAAMBbAAAQAMDpAAASAACKAMGbAAAQAMIpAAASAMKdAACqAMaBAMNVAAA2AMPjAABcAMVTAMSfAABKAMULAAAUAABEAMZfAMYLAAAUAAGSAABCAAHmAM5BAMeVAAA2AMgbAAAQAMsJAMjTAABGAMnfAMmlAAEGAAEcAMrXAMqjAAAeAABCAAA0AMuLAAAUAM4lAM3fAM2XAMzTAADmAM1dAAC0AAC2AAA0AABEAAEcAABWAOCJANTTANCfAM_nAABKANBlAAEGAAFeANEVAAD0ANOnANLBANILAAAUANKlAAFAAAB6ANNlAAFAAABmANSBANRLAAAUAAFSAABWANnfANinANXdAAE4ANfBANaLAAAUANcXAAEeANelAAEGAAB6ANhlAAEGAABmANmBANlLAAAUAAFSAABWANzBANqLAAAUANyXANtVAAAWANxnANwjAAAeAABCAAFSAAISAOBnAOAXAN_dAN4VAAAWAN-LAN7bAAAcAN9jAAAeAABCAAAOAABwAAEQAABWAOUBAOFLAAAUAOTnAOKTAOJfAABKAABEAOSfAORXAOOVAAAWAOQjAAAeAAGSAAGsAABEAAFSAOknAOjfAOYTAABKAOiXAObVAAAWAOhLAOgdAOfjAAAeAAGWAABuAAAOAAGsAABSAABWAP5BAPinAPFNAO4JAOrfAABAAOxTAOuVAAD0AOwdAACqAACsAO3XAO0VAAAWAO2jAAAeAABCAADWAPEXAO7LAAAUAO9VAAAWAO_jAAAeAPDTAPCdAACqAACsAAGSAADWAPXJAPQfAPPXAPKTAAEIAPMLAAAUAPOrAAE2AAB8AADWAPSLAAAUAPWTAPVXAAEIAADWAABYAPZLAAAUAPhTAPgXAPffAPelAADmAAB6AABEAADWAABGAP4XAPtJAPmTAAEIAPsfAPpLAAAUAPrlAAEGAAFeAABKAPvLAAAUAP3NAP2TAP1fAP0lAADmAAFeAABEAADaAAFSAADWAQZnAQIJAP_fAP-dAAE4AACsAQHTAQENAQDdAACqAACsAQGXAAEIAADWAABQAQMNAQLdAACqAACsAQYLAQXTAQWrAQVXAQUfAQTlAADmAABmAABSAADWAABoAABGAAAOAABWAeUHAXPDAUihARjBAQgLAAA6AQiNAADCAQknAABWAQ4ZAQxJAQoTAAH4AQqfAAC8AQsVAAEsAQurAABoAQwjAAEOAABCAQzdAACsAQ3TAQ2fAABQAABAAAGcAROJAQ7fAAC8ARNTAQ-VAAD0ARAdAAEKARCXAAEIAREbAACeARGjAAEOARIlAABmARKpAAEMARMrAABoAABiAABKARiTARhfARSXAAEQARUbAAHaARWVAAEuARYdAABwARajAAEOARclAABmARepAAEMARgrAABoAABiAABAAABGASbnARmLAAFwARoNAADCASCJARrfAAFUARxTARuZAAH4ARwbAACeAAAiAR3ZAR0VAAEsAR2jAAFYAABCASBbAR-VAR7lAAAaAR9XAAAWAADmASAjAAFYAABCAAAiASOZASFVAAEsASHdAACsASJjAAFYASNTASMfAABKAAGIAAG-ASaTASXfASSXAAFgASWbASVpAACKAADUAAAiASZjAAFYAAGIAABGATxLAS-ZASfNAADCASpJASiTAAH4ASkfAABEASmVAAEsASojAABaAABCASrVAAEsAStdAACsAS9TAS8fASxXAADWASzbAACAAS1rAADYAS3jAABaAS5lAAFEAS7pAAByAABiAABAAAGcATqTATVfATCJAABEATEXAAFGATGbAACCATIVAAFKATKNAADCATMdAAFCATOjAABaATQlAAFEATSpAAByATUrAAFIAABiATnJATYXAAEIATalAAFEATcdAAEKATeVAAD0ATgrAAFIATibAACeATkjAABaATmpAAByAABiATpNAADCAABAATwfATtJAABEATvNAADCAABGAABKAUNZAT0NAADCAUEJAT3TAAH4AT7fAT6pAACGAAHMAT9VAAEsAT_XAADWAUDbAUCdAAAcAAHYAAG6AUGVAAEsAUMTAUJXAADWAULdAACsAAHYAAG-AUPNAADCAUZJAUYbAUTTAACeAUXfAUWpAACGAADUAABKAAAiAUhTAUgbAUffAUepAACKAADUAABAAAAiAABGAVynAVRJAUmfAAFUAU6TAUpNAADCAUrZAAH4AUtVAAD0AUvbAACeAU3BAUyLAAA6AU0dAAC2AU2pAAFcAAHgAU5pAAFcAABkAU8NAADCAVGBAU_LAAA6AVFZAVCVAAEsAVEjAAFYAABCAABYAVQVAVJZAAEsAVPbAVMlAAAaAVOXAAAWAADmAACaAAC4AVTNAADCAVnZAVWVAAEsAVkBAVZLAAA6AVbXAADWAVddAACsAVhTAVgfAABKAABEAVjjAAFYAAGSAVmjAAFYAACiAVtLAVqBAAA6AVsjAAFYAACiAVxTAVwpAAFcAAHgAABGAWYZAV1NAADCAWDJAV4TAAH4AV8BAV7LAAA6AAFSAWAfAV_pAACGAABkAWCVAAEsAAC4AWHBAWGLAAA6AAFSAWJVAAEsAWXLAWWbAWNdAAAcAWVTAWQXAADWAWUfAWTpAACKAABkAABAAAGcAABUAAFSAW8JAWvTAWcXAAEIAWsBAWnfAWgbAACeAWilAAEGAWkNAADCAWmLAAA6AAFSAWpLAAA6AWrNAADCAAFSAWubAACeAABUAW7fAW2BAWzLAAA6AW1NAADCAAFSAW4NAADCAW6pAACGAABkAABKAW-NAADCAXOLAXBBAAA6AXNTAXMVAXLfAXGXAAAWAXKbAXJjAABCAACiAABUAABAAAD8AABGAAFSAavhAYaLAYDnAXUBAAA6AXWNAAFSAXoJAXZfAABEAXfTAXcVAAD0AXeZAADaAAAwAXlVAXilAAAaAXkXAAAWAADmAXnjAABaAABCAX4VAXrXAAAWAXtlAAAaAX1TAXwfAAFKAXyZAADwAX0bAADOAAAAAX3ZAADwAABGAYCTAX_fAX8bAACCAX-ZAABKAAAAAYBjAABaAAEaAADGAYFBAAA6AYXTAYMfAYJJAABEAYLbAACCAABMAYUJAYPVAAD0AYTZAYSpAAByAACQAAAwAYWjAABaAAE6AYZpAAByAACQAZmBAZRnAYeNAAHwAY-JAYhfAAC8AY1TAYkVAAD0AY0ZAYndAAD6AYpXAAECAYrlAABmAYtpAAEMAYvrAABoAYxbAACeAYzjAAEOAABiAAAwAY7VAY4ZAAEqAY6pAAEMAAACAY9jAAEOAABCAZIZAZBVAAEqAZHTAZEfAABKAZGjAAEOAAEaAADGAZQTAZNfAZMVAAEuAAAwAZPjAAEOAAEaAABGAZjJAZUfAAC8AZeTAZbZAZYVAAD0AZapAAEMAACQAZdVAAD0AAAwAZiZAZhpAAEMAACQAABKAZlpAAEMAACQAaKJAaJNAZ6nAZ1ZAZsTAABGAZufAABAAZwbAAAQAZyVAAA2AZ0pAAASAACKAZ3fAABAAZ5bAACOAAAAAaAZAZ9TAABGAZ_bAAAQAABMAaETAaDbAACeAAAAAaIfAaHpAACGAAACAABKAAAOAauNAahZAacnAaPVAAA2AaRbAAAQAabTAaUpAAASAaWdAACqAaYjAABcAaafAABKAAGIAAG-AaeVAAA2AagbAAAQAABMAalnAakbAACOAAAAAatfAasbAarTAaqpAACKAAACAAF-AAAAAAHeAAAOAc3BAb2JAbJTAbGZAa1NAABGAa9fAa4XAAEIAa6nAABKAa8bAACeAABMAa_LAAA6AbBVAAD0AbFnAbEpAAGgAAHcAAFSAbIbAACeAAAAAbXfAbSnAbNNAABAAbPLAAA6AbRpAACGAAHcAbULAAA6AbWpAACGAACQAbnNAbiZAbbVAAA2AbhnAbebAAAQAbgpAAASAACKAAFsAbmnAblbAACOAAAAAABKAbpLAAA6Ab1VAb0bAbzZAbuXAAAWAbwdAAAcAbylAAAaAADmAABYAAICAAHKAccNAcNZAb6VAAA2AcKnAb9bAAAQAb_LAAA6AcJfAcCpAAASAcEdAACqAcGjAABcAcITAABKAAGSAABEAcMbAAAQAABMAcRnAcQbAACOAAAAAcTLAAA6AcbTAcabAcZpAcYfAACKAABEAAACAAAAAADaAceLAAA6AcqTAcpfAcopAcjbAACKAcnnAcmZAABKAAAAAABMAAHcAABEAc2fAc1ZAc0nAczVAcwXAAAWAcylAAAaAADcAADGAAFSAABGAABEAdzZAdINAdHnAdCJAc9TAABGAc_fAABAAdBbAAAQAACaAdEVAAA2AdGjAABcAACiAABWAdkJAdjnAdQfAdNTAABKAdPjAAFQAACiAdWTAdTVAAD0AdVpAAGgAABkAdiVAdhbAdaXAAAWAdgLAdddAAAcAdflAAAaAADmAAAOAACaAAC4AABWAdynAdxfAdoTAABKAdwVAdrXAAAWAdvLAdulAAAaAAGeAAAOAADGAABSAABWAeTnAeEJAd5fAd4pAACGAAACAeDTAd-NAd9bAACOAAAAAeCpAeBVAAD0AAAwAAACAABQAeINAeHpAAGYAAACAeSLAeRTAeQpAePfAeObAACKAAAAAABSAAACAABGAAAOAABWAnqhAgRLAegnAeZbAADOAefXAecVAAAWAeedAAEyAACyAAAYAf-DAflZAeyBAelNAAAOAenbAACoAexXAeuTAerJAAEIAetfAABQAABAAewdAACwAACyAAAYAfCVAe7TAe2JAAD0Ae4fAAFKAe6NAAA2AABAAe9NAAA2Ae_lAAAaAfBjAABaAAG2AfQbAfLTAfGfAACAAfIJAACeAfKNAAAQAABAAfNjAABaAfPlAAFEAAAKAfkXAfbTAfUJAAEIAfWfAAFGAfYjAAAeAfalAAFEAAAKAfdjAAAeAffpAAByAfjfAfilAAFEAAAKAABCAAAEAf5TAfsfAfpXAAFGAfrVAAFKAAAEAfyVAfvlAAAaAfxjAABaAAG2Af4dAf3XAf2lAAFEAAAKAAAEAAC6Af7lAAFEAf9jAABaAAG2AgMZAgLbAgITAgDfAACAAgFJAACeAgHNAAAQAABAAgKlAAFEAAFeAABMAgQVAgPXAAAWAADWAAAwAldDAi0NAhRBAgeZAgXVAAA2AgZbAAAQAgbpAAASAgddAAC0AACyAg2VAgtTAgiJAAD0AgkXAAAWAgsbAgnfAACcAgplAAAaAgrjAACkAAF0AAAYAgvnAABWAgxlAAAaAg1fAg0jAACkAAG2AABKAhQdAg5nAABWAhFfAg8JAABSAhEXAg_TAAIIAhBjAAAeAhDlAAGQAAAKAAAEAhPTAhOXAhJJAAEIAhLjAAAeAhNlAAGQAAAKAAAEAABKAAC6AiFJAhubAhVTAACeAhjfAhYnAABAAhaZAAAQAhcdAAAcAhiVAhfjAAFQAhhlAAAaAAG2AAC6AhpVAhmZAAAQAhonAACOAABKAhrZAAAQAhtnAACOAABKAiEXAhxTAAEIAh9fAh0nAABAAh2jAAAeAh4VAAAWAh8dAh7lAAEGAAAKAACyAh_VAAAWAiDdAiCjAAAeAABCAACyAAAYAiZVAiWbAiJZAAAQAiLnAACOAiNXAAAWAiTfAiSTAiRjAABCAAF0AAGqAiVlAAAaAAGMAiYXAAAWAAAYAinbAicdAAAcAimXAifjAAAeAilfAikTAijpAACKAAGKAAG-AAGIAAAEAizXAiydAixTAisjAAAeAiwlAivfAADmAAGIAAAKAAG-AACyAAAEAjqJAjXXAi4TAAEIAjGfAjBdAi8bAAAcAi-jAAAeAjAlAAEGAAG2AjDjAAAeAjFlAAEGAAG2AjMbAjJVAAAWAjLjAAAeAABCAjOVAAAWAjSBAjRjAAAeAABCAjWZAjVjAAAeAABCAAAiAjpbAjifAjbTAACeAjddAAAcAjhVAjgjAAFQAAF0AAAEAjkTAACeAjoVAjnlAAAaAADmAAAEAAAYAkaBAj9ZAj0bAjvdAAAcAjxjAAGEAjzpAADoAAGKAj8XAj7dAj4VAAAWAj6lAAEEAAAKAACyAAAYAkNXAkAVAAAWAkMTAkLdAkEbAAAcAkKlAkHfAADmAkJnAABWAABAAAAKAAC6AABGAkZbAkYVAkXTAkUfAkTjAABCAAF0AkWnAABWAABAAABGAAAEAAAYAlCbAktVAkedAAAcAkmfAkjTAkipAACKAAGKAklXAAAWAAGqAkspAkpXAAAWAkrlAAAaAAGMAAGKAlBTAk4fAk3XAkypAACKAk2ZAk1lAADmAAAKAADUAAAEAk6dAAAcAlApAk_XAk-jAAAeAAGIAAAEAAGKAAG-AlcXAlXTAlMfAlHVAAAWAlLZAlKlAADmAAAKAAAiAlWdAlPVAAAWAlVlAlUnAlTjAAAeAAGIAABAAAAKAACyAlbZAlaVAAAWAAG-AAAiAAAYAnHZAmsnAlzNAlibAAAQAluJAllTAABGAlnfAABAAlpVAAA2AltXAlsdAACqAACyAAAEAlwVAAA2AlydAACqAACyAmVJAl8fAl3TAABKAl5XAAEeAl7bAACMAAAYAmCTAl_VAAD0AmBXAAEIAAAEAmMVAmFXAAAWAmLbAmIdAAAcAmKlAAAaAADmAAAYAmUXAmRbAmQjAAAeAABCAmTjAAAeAABCAAAEAmnTAmYfAABKAmmjAmjVAmcdAAEoAmeXAAAWAmibAmhlAAAaAAGOAAAYAmlXAAAeAAAEAAEaAmrVAmqXAAAWAAGsAADGAnGbAm7JAmwTAACeAm2VAmzNAAAQAm1dAAAcAAC2Am6fAm5jAAFQAAE6AAFsAm9NAAAQAnFfAnCTAnBpAACKAACQAnEdAAAcAABuAABAAABMAnpbAncJAnTnAnMfAACMAnSVAnPNAACOAnRXAAAWAADWAAAwAnbVAnWTAACeAnafAnZdAAAcAACsAABKAAAwAnknAnfNAACOAnjVAniXAAAWAADWAAAwAnoVAnndAAAcAACsAAAwAAAAAs2DAq5BApqbAohJAoCfAnxnAACMAnzTAACeAn5ZAn2LAACoAn4NAAAQAAFSAn7dAAAcAoBVAn-jAAFQAoAlAAAaAAG2AAC6AoETAACeAoWZAoHNAAAQAoJLAACoAoRVAoMXAAAWAoOdAAAcAoQlAAAaAADmAoVXAoUjAAAeAABCAAAEAognAoZNAACOAodVAocLAAFyAABYAofLAAFyAABYAABKAo1NAokZAAAQAomnAACOAoyVAopXAAAWAorLAAAOAoxTAowfAovjAABCAAF0AABEAADaAo0dAAAcAAC6ApHLAo4ZAACoApEVAo7nAAFyApDTApCfAo_XAAAWApBjAABCAAF0AABAAABGApGdAAAcAAC6ApZVApYfApPTApMXAAAWApOjAABCAAF0ApRXAAAWApXZApUdAAAcApWlAAAaAADcAABGAABEApjTApifAphXApepAACKApgdAAAcAAGKAAAEAABEAppZApojApnXAAAeAAAEAAGSAABGAq4XAqHJApuTAAEIAqAfAp_dApynAAE4Ap0jAAAeAp8ZAp3VAAAWAp5LAACwAp7lAAEGAAAKAp-lAAEGAAG2AACyAqCVAAAWAqGdAqFjAAAeAABCAACyAqXNAqKVAAAWAqWdAqNLAAAOAqPjAAAeAqVTAqUlAqTfAADmAABEAAAKAAGSAACyAqrTAqaVAAAWAqqdAqlLAqeZAACwAqklAqhfAADmAqjnAAFuAABAAAAKAqpfAqolAADmAAAKAABEAACyAq3ZAq2dAqvLAACwAqxVAAAWAq1fAq0jAAAeAAGSAABEAACyAABGAAAYAsLbArOJAq9TAACeArDfArAnAACMArCdAAAcAAD6ArNVArKNArHZAAAQArJnAACOAABKArMdAAAcAABwAAC4AreNArXVArSZAAAQArUnAACOArWXAAAWAAECArZdAAAcArdpArcnAACOAAD6AABkArgdAAAcAsKpAr3TArkfAACKAr2LArvVArujArpXAAAWArtnArslAAAaAABmAABAAACiAr1nAr0jArzXAAAeAAAEAACiAABAAABEAsJfAsAVAr7XAAAWAr_nAr-lAAAaAABmAAD6AsILAsHZAsGjAsFXAAAeAAAEAACiAABGAAG-AABwAABkAs1XAsaTAsPJAAEIAsZpAsYnAsTNAAGYAsVfAAFMAsXjAAAeAACiAABUAABkAs0fAshJAsgnAsfjAAAeAACiAABUAszdAsoNAslVAAAWAsnjAAAeAACiAsuLAsrVAAAWAstjAAAeAACiAsyZAsxVAAAWAAG-AAAiAACyAACaAAAYAvGZAuhnAtMNAs7bAAAQAtJJAs-TAABGAtAfAABAAtCVAAA2AtIBAtHXAtGdAACqAACyAAAEAACaAtLdAACqAACyAt8JAtVfAtQTAABKAtSXAAEeAtUbAACMAAAYAtbTAtYVAAD0AtaXAAEIAAAEAt1BAtwLAtnVAtgXAAAWAtmbAtjdAAAcAtllAAAaAADmAAAYAtvXAtsbAtrjAAAeAABCAtujAAAeAABCAAAEAt0VAtzXAAAWAAISAAHKAt7LAt6VAt5XAAAWAAEQAAC4AAAOAuUTAt_fAABKAuTBAuSjAuNVAuEXAAAWAuMLAuLbAuIdAAAcAuKlAAAaAAGOAAAYAABEAuRLAuQXAAAeAAAEAABEAAEaAABSAuaBAuZVAuYXAAAWAAGsAADGAugfAufVAueXAAAWAAGsAADGAABSAulNAukbAAAQAABMAvFBAu0JAurTAuqbAACeAABMAuvfAuujAAFQAAE6AuzVAuyXAAAWAAFgAAFsAvATAu_bAu-fAu9jAu6VAABCAu8pAACKAACQAAE6AABAAABMAvEbAvDdAAAcAABuAABMAABWAvyBAvbnAvMNAvLbAACOAAAAAvWJAvVXAvSfAvRVAAAWAAAwAvUVAAAWAAAwAADWAvaXAvZVAAAWAAAwAADWAvxbAvwVAvlJAvgTAACeAvkfAvjdAAAcAACsAABKAvpNAvoXAAAWAADWAvvTAvufAvtpAACKAAACAABAAABGAAAwAAAAAwMnAv3NAv2bAACOAAAAAwLLAwCJAv9fAv8bAACMAAAAAwBTAwAVAAD0AAAwAABQAwKTAwJpAwIXAwHfAAFMAABSAADWAAACAABGAAAOAABWBSThA9ILA2FNAy8DAwTHAADCAxbFAwWBAAAOAwYnAAFSAw4JAwvTAwcfAABEAweZAABGAwgVAADGAwiXAAEIAwkdAAEKAwmbAAIEAwojAAIAAwqlAAFEAwspAAHcAwurAAFIAABiAwxfAABEAw3ZAw0pAAACAw2bAAAAAACKAABKAxUfAxNTAw8ZAABYAw-XAAFGAxAbAAICAxCVAAHKAxEdAAFCAxGjAAIAAxIlAAFEAxKpAAHcAxMrAAFIAABiAxRZAxQVAAAwAAD0AxTpAAHcAAGgAxabAxXZAAAAAxZjAAIAAAFQAACMAx_JAxenAAFSAxqTAxhXAAEIAxjZAABGAxldAAEKAxpVAxojAAGSAAF0AAAEAxsBAAAOAxufAABEAx6XAx5ZAx2bAxzVAAAqAx1jAAAsAABCAx4pAAHgAACKAABKAx-bAx9lAAFEAADmAAAYAyXdAyCnAACqAyEBAAAOAySfAyHTAAFCAyRXAyKZAAC0AyMlAAFEAyQVAyPjAAGCAAG2AAAKAAHGAyWbAyVlAAFEAAF6AACMAy7bAysXAylVAycnAAAuAyeZAAAqAykTAyhfAAA-AyjlAAFEAAF6AABqAyrTAyofAAFGAyqlAAFEAAAKAABqAy6TAy3fAywZAABYAy2VAyzrAADMAy1jAABCAAF0AAAEAy5lAAFEAAF6AABqAACyAy-nAAFSA0wHA0DFAzCBAAA6AziJAzZTAzGfAABEAzIXAAEIAzKZAABGAzMVAADIAzOdAAEKAzQbAAHOAzSjAAGiAzUlAAFEAzWpAAHQAzYrAAFIAABiAzbfAABEAzfbAzeZAADiAABKAzhpAAHQAACKAzwbAzlZAADiAzrTAzofAAHUAzqjAAGiAAFQAztjAAGiAzvpAAHQAAGgA0CfA0BTAz0XAAFGAz2dAAFCAz4VAAHSAz6jAAGiAz8pAAHQAz-lAAFEA0ArAAFIAABiAACeAACMA0fJA0YTA0HfAABEA0JZAABGA0LBAAA6A0XVA0OXAAA8A0WpA0VbA0SdAAEKA0UjAAGSAAE6AAAAAAACAAAwA0afAABEA0eZA0dpAAHgAACQAABKA0nZA0mfA0jTAABYA0lpAAHgAACQAAFWA0vfA0uTA0tpA0sbAACKAAAAAAACAADgAAFWA1iFA1RZA1CJA01TAABGA03fAABEA1BXA06pAAHgA1AbA09jAAAsA0_VAAAqAABCAACKAAFgA1MfA1FTAABYA1LbA1IBAAAiA1KdAAC0AAC2AACeA1QbA1PpAAHgAACGAACMA1hXA1aTA1VfAAFGA1XJAAEIA1ZrAAFIAADYA1gfA1dJAABEA1frAAFIAADYAABKAADWA10ZA1rJA1mTAABGA1qbA1plAAFEAAFeAABMA1zfA1uTAABYA1ybA1xdAAC0AABqAABMAAFWA18JA17XA14TAAEIA16fAABEAABKAADWA2EbA2DTA2CfA2BXAAFGAADWAAFWAADgAAAAA6DJA3ynA2fHA2KDAAFwA2eFA2NBAAA6A2XTA2QfAABEA2SVAADIA2UbAAGaA2WZAADaAAAQA2ZfAABEA2bbAAGaA2dpAAHQAACKAAAoA3TFA3CZA2jTAADaA2tDA2mBAABWA2ofAABEA2qpAAACA2sbAAAAAACKA2vfAABEA2_XA22BA2zjAAAkA21VAAAgAABCA24rAAE8A26jAAGCA2-VA29bAABOAADMAABCA3BlAAFEAADmA3EfAABEA3KDA3HBAABWA3JpAACQAAASA3SXA3RVA3OTAAA8A3QpAACYAAASAAA2AADWA3vZA3WTAADaA3YfAABEA3mXA3lDA3cBAABWA3erAAE8A3kbA3hjAAGCA3jVAABOAABCAACSAAAoA3uDA3pdAAEyA3tbA3slAAFEAADmAAAYAAAoA3xdAAEyAAF4A4qHA4FFA32BAAA6A4CTA35fAABEA3_ZA38VAADIA3-bAAHOAACOA4BVAADIAAA2A4EjAAGiAABcA4pDA4WZA4JBAAA6A4LTAAH4A4NfAABEA4PXAADWA4RrAADYA4VbA4UlAAFEAADmAACOA4YfAABEA4oTA4bBAAA6A4nVA4eXAAA8A4mpA4lbA4idAAEKA4kjAAGSAABcAAAQAAASAAA2AABKAAAoA5wDA5VZA46BA4zFA4wTAAF-A4ypAAACAAGYA41TAAF-A45bA44jAAGEAABcAACOA5GTA49XAAEIA5BFA5AbAAAAAACOA5FbA5EjAAGGAABcAAAYA5KFA5JpAAACAAGYA5UbA5TjA5OfAABEA5QXAAGCA5SlAAFEAADmAABcAACOA5pFA5YfAABEA5oTA5nVA5cXAAA8A5mpA5fBAABkA5lbA5idAAEKA5kjAAGSAABcAAAQAAASAAA2AABKA5vdA5sTAAEKA5ufAABEAABKAAF4A6CFA53XA50TAAEIA52jAAGCAABcA6BZA5-TA59VA58jAAGSAABcAAIMA6AfAABEAAFgAADWAAAoA7lnA6aHA6XFA6IBAAA6A6KDAAFwA6MbAAGaA6OpAAHQA6WTA6VfA6SVAAHSA6UZAABKAAAQAACGAACeA6ZDAAFwAAAoA7KFA6pDA6eBAABWA6gpAACQA6oZA6nfA6kTAABKA6mbAAAAAACeAACGAAASA6_ZA60TA6tfAABKA6zjA6wBAACiA6ylAAFEAAGOAAFQA6-XA69VA64BAAAgA66pAACYA68bAABOAACeAAD0AAGsA7JXA7ITA7DfAAFGA7HpA7GjAAEwAAFQAAASAABGAADWA7kDA7NdAAEyA7jZA7aXA7ZbA7SBAABWA7YTA7VfAABKA7XjAAGCAAFQAABqAACyA7iTA7dfAABKA7hbA7glAAFEAAF6AAAYAABqAAF4AAAoA8RFA7uHA7tbA7qBAAA6A7spAAHQAAGYAACOA78DA7zZA7ybAAAAAACOA77TA76fA75bA74pAACKAAASAAAQAABAAABGA8GTA8FfA8AXAAFGA8EbA8DpAACKAAGYAACOAABAA8QbA8PZA8OdA8NXA8MjAAGCAABcAAGsAABuAABGAACOA9HDA8yHA8pZA8WBAAA6A8ofA8jTA8aXAADWA8cdAACsA8erAADYA8ipA8hbAACKAACOAAGYA8nbA8mdAACsAAGcAACOAABAA8xTA8wfA8vpA8ubAACKAAAQAAASAABAAABGA9GbA87TA86fA83XAAFGA85pAACKAAGYAABAA9FZA9EjA8_BAAGEA9DdA9CXAAGCAAHGAABqAABcAABGAACOAAAoBJsBBApHA-IDA9NnAABWA9PNAADCA9hZA9aJA9VFA9UpAAACAAGYA9XTAAH4A9ZpAADoAAGYA9gbA9dFAAAAA9fpAADoAAGYAACOA99JA9sFA9pTA9mfAAC8A9oVAADIAAA2A9rfAAC8AABKA9ufAAC8A98TA97VA96pA9zXAAA8A95bA92dAAEKA94jAAHkAABcAAAQAAASAAA2AABKA-HTA-GfA-FbA-CFAACaA-EpAACKAAASAAAQAABAAABGA_4FA_DJA-0TA-NfAAC8A-PVAADIA-hNA-SdAAEKA-UbAAHOA-WZAABGA-YjAACiA-aXAAEIA-clAABmA-epAABkA-grAABoAABiA-jbAAHOA-zZA-ynA-ndAAD6A-pXAAECA-rlAABmA-trAABoA-vjAACiA-xpAABkAABiAACOAAAQA-2fAAC8A_AbA-5nAABUA-_ZA-8NAADiA--jAACiAABcAABKA_CpAABkAACKA_XbA_SNA_HnAABUA_JZAADiA_PTA_MfAACaA_OjAACiAAFQA_RpAABkAAGgA_UpAABkA_WnAABUAAGYA_tNA_qfA_pTA_cdAABwA_eVAAC4A_gXAAEQA_ijAACiA_kpAABkA_mlAABmA_orAABoAABiAACeA_spAABkAACGA_3nA_2ZA_zfA_yTAABKAACeA_1pAABkAACGAAAQAACOA_8nA_7NAAHwAAAoBAYJBAXNBAQTBABZAABGBADfAAC8BAPVBAOpBAHXAAA8BANbBAKdAAEKBAMjAAHkAAE6AAAAAAACAAAwBASfAAC8BAWZBAVpAAHsAACQAABKAAAoBAoNBAnfBAgTBAfpBAebAACKAABMAACQBAmZBAlbBAkpAAHsAACQAABMAADgAAFWAAAoBEZDBCKFBB5NBBSJBBFTBAwfAABSBAyZAABGBA0nAABWBA2VAADGBA4XAAEIBA6dAAEKBA8bAAIEBA-jAACiBBAlAAGQBBCpAABkBBErAAIGAABiBBHnAABWBBPZBBKpAAACBBMfAABSBBObAAAAAACKBBRfAABSAABKBBcZBBVbAAAABBXpAAACBBbfBBaTAABQAACeAACGBBenAABWBB0fBBxTBBiVAAC4BBkbAACaBBmXAAIIBBodAAIKBBqjAACiBBslAAGQBBupAABkBBwrAAIGAABiBBzpAABkAAGgBB4TBB3jAACiAAFQAABKBB7nAABWBB_ZBB-pAAACAAGYBCDJBCCpAABkAAASBCJTBCIfBCHbAACaAAAQAABAAABGBDcNBCxJBCeTBCPfAABSBCRdAAEKBCTXAAEIBCVZAABGBCdVBCcbBCZlAAGQBCbjAAGWAAF0AAAYAAAEBCgfAABSBCsbBCpZBCklAAGQBCoXBCnVAAAqAAAKAADmBCrnAABWAABKBCwdBCvrAAIGAACSAACyBDLdBC0ZAAC0BC6TBC3fAAIKBC5lAAGQAAF6BDGfBDFXBC-nAABWBDAlAAGQBDEVBDDpAAHCAAGgAAAKAAHGBDKbBDJlAAGQAAF6AACeBDbbBDaTBDXfBDQZAABQBDWVBDTXAACgBDVjAABCAAF0AAC6BDZlAAGQAAF6AABqAACyBD4ZBDlJBDgnAABWBDkbBDjjAAGEAABcAACOBD1bBDyfBDpTAABQBDxdBDsjAAGEBDwXBDvlAAEEAAG2AAF0AABqBD0jAAGEAAFQBD3nAABWAACOBEGJBEFdBD8nAABWBEEbBD_TAAEKBEDfBECpAAHEAAASAABKAAAQAAF4BEYTBEXbBEOfBENVBEMpAACKAAASAAA2BEWpBEVVBEUjBETnAABWAABAAAFQAAA2AAASAAAQAABGBHrFBF6nBFNJBE0ZBEnTBEgfAABKBEiNAABGBEkVAAD8BEmXAAEIAAIMBEvfBEqNAABABEsXAAEeBEuVAAD8AAIMBExbAABUBEzpAABkAACKBFANBE3fAABABE7TBE6dAACqAACsBE9bAABUBE_pAABkAACKBFMXBFHfBFETAAEIBFGpAABkAAASBFJTAAEIBFLbAABUAAAQAADWBFhZBFYNBFRbAABUBFVfBFUTAABKAACeBFXpAABkAACGBFeTBFbfAABKBFdjAACiAAFQBFgbAABUAACeBFxNBFkbAABUBFwTBFtfBFsXBFpVAAC4BFrdAACqAACsAADWBFvpAABkAACGAACeBF5TBF2fBF1bAABUAAAQBF4pAABkAAASAABGBHINBGpZBGOJBF_TAABGBGDfBGCdAAC0AAC2BGNXBGKbBGHVAAAqBGJjAAAsAABCBGMpAABkAACKAAFgBGcbBGZfBGSTAACaBGYVBGVXAAAqBGXdAAC0AAC2AAD0BGbjAACiAAFQBGofBGhVBGgTAAC4AACeBGnlBGmTBGlXAADmAAA0AACeAAEcAACMBG7TBGyfBGxXBGuJAAEIBGwlAADmAAFeAADWBG2JBG1XAAEIAADWBG6bBG5pAABkAACGAACMBHHfBHEJBHDXBHCdBHBlAAEGAAFeAACsAADWBHGpAABkAAGgAABKBHaJBHTZBHQTBHNXAAEIBHPjAACiAABcBHSjAACiAABcBHZXBHWTAAEIBHYpAABkAAASAADWBHgTBHffBHebAACaAACOAABABHqbBHpZBHofBHndBHmjAACiAABcAABuAABAAABGAACOBJHZBIgnBIFJBIENBHxTAABGBHzfAABABIBbBH6VBH3XAAAqBH5lAADeAADmBIAXBH9dAACqBH_jAAAsAABCAAAEBIDdAACqAACyAAAoBIfNBIcbBIRVBIKXAAAqBIMlAADeBIQfBIPTAABKAAHGAAF6BIbTBIUfAABKBIWdAACqBIajBIZXAAAsAAAEAAFQAAD0BIedAACqAACyAAAoBIyJBIxNBIwbBIlTAABGBIrXBIoVAAAqBIqjAAAsAAE6BIvlBIufAAEGAAFgAAFeAABMAAAoBJGNBJFbBJEfBI9VBI4XAAAqBI8TBI7jAABCAAE6AAHGBJDTBJClBJBXAADmAAAEAAAKAAD0AAFWAABMAAAoBJrNBJUnBJNJBJMdAACqAACsBJTVBJSbBJRXAAAuAADWAAAAAAAwBJqbBJjJBJiVBJbTBJaXAAA8AADWBJhdBJgfBJfpAAHEAAACAABKAACsAAAwBJpTBJopBJnfAACKAAFWAAACAADgAAAAAAAoBN8JBMZNBKeHBJxDAADCBKdFBKEbBJ1TAAHOBJ3XAAAYBJ5dAACyBJ7ZAADiBJ_fBJ-jAADkAAGmBKDVBKClAAAKAADmAAGwBKITBKHZAABGAACoBKMfBKLnAABAAAFyBKcZBKPdAAC0BKVVBKSXAAAEBKUlAAAKAADmBKbjBKYXAAF0BKalAAG2AADmAABCAACoAAAUBMYFBLfDBKsTBKjVAADGBKpnBKmdAACqBKobAABMAAIOBKrXAAEIAAH6BLEfBKvnAABABK3VBKyZAAAwBK0XAACmBK2jAAEaAAH8BLDXBK6jAABIBLAdBK9ZAAC0BK_lAAEGAAH-BLClAAEGAAH-AAH6BLUVBLLbBLIZAAAABLKnAABMAABKBLNXAACmBLPZAAAwBLTnBLSdAACqAAIOAABKBLabBLXnAABMBLZZAAAAAABKBLeXBLdjAAD2AABCAAH6BMJZBL4nBLjTAABGBLlfAABABLvVBLsbBLpXAAAqBLrlAADeAADmBLudAACqAAIOBLxdAACqBL3XBL2bBL1jAAAsAABCAAIOAAH6BL6TAABGBMIbBMDXBL-VAAAqBMClBMBdAAC0AAC2AAFeBMHlBMGfAAEGAAFgAAFeAAFyBMNnBMMdAACqAACsBMXXBMQTAAEIBMWbBMVfBMUlAAEGAAFeAABKAACoAADWAAAUBNFZBNEDBMrHBMqFBMnnBMgTAAH4BMifAAFUBMkbAAAABMmpAAACAACKBMpbAAAAAACOAAAUBNDFBNAnBM1TBMwfAABKBMyVAAAwBM0XAAEIAAH6BM7fBM4XAAEeBM6VAAAwAAH6BM9bAAAABM_pAAACAACKBNCbAAAAAACOAAAUAAAOBN7DBN6FBNVHBNMnBNLbAABMAAAQBNUbBNPTAAHOBNTjBNSfAADkAABKAABcAAAQBNjnBNiVBNfTBNafAAFsBNcXAAA8BNebAABMAAAQBNhbAABMAAAQAAA2BN5VBNwTBNnXAAA8BNvbBNupBNrfAACKBNtdAAEKAAF2AAASAAAQBN4bBN3pBN2fBN1dAAHEAAF2AABKAAASAAAQAAA2AAAUAAAOBRWNBO9HBOADAADCBO8FBOdbBOEZAADiBOQfBOPTBOIXAAAYBOKdAACyBOOVBONjAABCAAGmAAGwAAF-BOcpBOTXAAAYBOVdAACyBObTBOajBOZrAACSAAGyAAFQAAF-AACGBOvfBOuZBOpVBOidAAC0BOkXAAAEBOoTBOnnAABKAAFyAACeBOtTBOsnAABKAAFyAACeAACoBO7ZBO6nBOzdAACqBO5TBO4jBO3lAAG2AAG0AAFQAACeAACMAACoAAAUBRVFBQCDBPlbBPWVBPDZAAAABPFnAABMBPNfBPIXAACmBPMTBPLjAABCAAH8AAGqBPPXAACmBPVTBPUjBPTlAADEAAGMAAFQAABKBPkXBPZZAAAABPhfBPgTBPdnAABMBPflAADmAAH-AAD0BPjjAAD2AAFQAAH6BP7fBP6TBPxVBPqnAAFsBPsXAACmBPuZAAAwBPwjAABCAAH8BP5XBP4dBP1nAACqBP3lAADmAAH-AAIOAAH6AACeBQBTBQAdBP_nAACqAACMAAIOAACeBQ2ZBQjnBQSVBQPbBQIXAAAqBQMfBQLTAABKAAGqBQOlAADeAAGMBQRdAACqAAIOBQiTBQVfAABKBQXdAACqBQhlBQgpBQfXBQebBQdjAAAsAAFQAAIOAAH6AACGAAGMAAD0BQ1bBQ0fBQtVBQoXAAAqBQsTBQrdAAC0AAC2AAGqBQzTBQyXBQxlAADmAAFeAAH6AAD0AAHeAAFyBRGfBRFTBREXBRDbBRAnBQ9VAAAuBQ_lAADmAAH-BRCrAADMAADYAACoAADWAAF-BRUnBRTpBRSXBRRbBRMVAAAuBRQTBRPdAACqAACsAAD0AACoAADWAACGAAHeAAAUBSSFBR3HBR2DBRpnBRmZBRdbAAAABRfVAAAwBRlTBRifAABKBRkpAAACAACGAACeBRobAABMAAAQBRtZBRsbAAAAAACOBR1bBR0TBRzpBRyfAACKAABAAAASAABGAAAQAAAOBSRDBSGZBSDnBR8bAAAABSCTBR_fAABKBSBpAAACAACGAACeBSFbAAAAAACOBSQbBSJnAABMBSPTBSOfBSNpAACKAAASAABAAABGAAAQAAAOAAAUBmxLBakBBV_JBT-NBSZDAAAOBTHFBScHAAA6BSqnBSnZBSgTAABGBSifAABABSkbAAAiBSmpAADUAACKBSpdAACqAACsBS6ZBStTAABGBSvbAAAiBSzfBSylAAEGAAFeBS5XBS2VAAAgBS4dAAC0AAC2AAFgBTGXBS9TAAEIBTFfBTEdBTBjAAAkBTDlAAEGAAFeAACsAABKAADWBTJHAAA6BTjnBTgZBTNTAABGBTPfAABABTdbBTWVBTTXAAAqBTVlAADeAADmBTcXBTZdAACqBTbjAAAsAABCAAAEBTfdAACqAACyBTidAACqAACsBTzZBTybBTnTAABGBTtXBTqVAAAqBTsjAAAsAAE6BTxlBTwfAAEGAAFgAAFeAABMBT9XBT8dBT3TAAEIBT7fBT6lAAEGAAFeAABKAACsAADWBUAHAAA6BVWFBUlDBUSZBUNnBUGfAAHeBUITAAF-BUKbAAAABUMpAAACAACKBUPTAAF-BURbAAAAAACOBUcnBUVfAAHeBUbVBUYTAAG-BUabAABMAAAQAAA2BUkVBUfTAAG-BUjfBUijAAGIAABcAABKAAA2BU5XBUoTAAEIBU2nBUvfBUsZAAEeBUudAAE4AACsBUxVAAAgBU1ZBU0jAAAkAABCAAA2BU4jAAAkAABcBVVZBVMnBVBTBU-fAABKBVAVAAG-AAIMBVHfBVEdAAE4BVGjAAGIAAC-BVLVBVKlAAIWAADmAAIMBVQTBVPVAAG-AAIMBVUfBVTjAAGIAABcAAFgAADWBV-DBVxZBVaTAAF-BVifBVdnAAHeBVhbBVgpAAHIAAGYAACOBVubBVpVBVmXAAAmBVolAAF8AADmBVtjBVsXAAAyAAAEAABCBVwdAACwAACyBV9dBV0nAAFuBV8bBV3TAAEKBV7fBV6pAAHEAAASAABKAAAQAAF4AAAoBX7NBW4FBWDDAAAOBWFHAAA6BWfZBWIbAAAiBWQnBWLpAADUBWPfBWOTAABKAACeAACGBWefBWXVBWUXAAAgBWWdAAC0AAC2BWdlBWcTBWbXAADmAAA0AACeAAEcAACMBWpnBWoXBWjVAAAgBWnTBWmdAACqAACsAAD0AADWBW3XBWyfBWtVAAAgBWxTBWwlAADmAAFeAAD0BW2bBW1dAADuAACsAACMAADWBW6HAAA6BW8DAAAOBXqZBXXnBXUbBXJVBXCXAAAqBXElAADeBXIfBXHTAABKAAHGAAF6BXTTBXMfAABKBXOdAACqBXSjBXRXAAAsAAAEAAFQAAD0BXWdAACqAACyBXpbBXofBXhVBXcXAAAqBXgTBXfjAABCAAE6AAHGBXnTBXmlBXlXAADmAAAEAAAKAAD0AAFWAABMBXynBXxVBXwbBXvXAAAuAADWAAAAAAAwBX6bBX5TBX4pBX3fAACKAAFWAAACAADgAAAABZdFBY8bBX_HAAA6BYLDBYCZAAAABYEnAABMBYKTBYJfBYIpAACKAAASAABAAABGBYvZBYgnBYbTBYQfAABKBYUXBYTjAAAkAAFQBYajBYZVBYYlAAIWAAGOAAIMAAC-BYfXBYeVAAAgAAD0AAGsBYufBYrTBYmXBYljAAAkAABcBYqjBYpVAABCAAIMAABcBYtdAADuAABuAABABY7TBY6XBY1fBY0VAAAgAAA2BY5nBY4VAAAgAAA2AABAAADWAABGBZcnBZbZBZKDBZBHAAA6BZHfBZEVAAAwBZGTAABKAACeBZJpAAACAACGBZMHAAA6BZaTBZPfAABKBZTXBZSjAAAkAAFQBZZjBZYlBZXVAAIWAAIMAAGOAAC-AACeAAAQAACOBajDBZgHAAA6BaWbBaDZBZ2VBZlXAAAmBZrfBZqTBZpjAABCAAF0AAHGBZ1jBZudAACwBZ0TBZzpBZylAAF8AAF6AACGAABqAAFQBaCTBZ9fBZ8XBZ7lAADmAAAKAAAEBaBjBaAXAAAyAAAEAAFQAAD0BaVTBaKfBaJVBaIpAACKAAASAAA2BaUpBaTVBaSjBaRnBaQdAAFuAAF4AABAAAFQAAA2AAASAABGBaiTBadfBacZBabnAABKAACOAAAQBahnBagdAAFuAACyAABAAACeAAAoBg8DBchHBbqFBbNZBa8JBarTAAH4Ba3nBaufAAFUBawbAAAABayVAAAwBa0dAACsBa2jAAE6AABCBa5NAADCBa7bAAAAAACOBa-bAAAABbKnBbBVAAAwBbDdAACsBbJTBbGfAABKBbIjAAE6AAFQAACeBbMNAADCAACOBbPNAADCBbXnBbUJBbTbAABMAAAQBbWbAABMAAAQBbhJBbgbBbbTAAHOBbfjBbefAADkAABKAABcAAAQBbpbBboTBbnpBbmfAACKAABAAAASAABGAAAQBcenBcHJBb4TBbvZAAH4BbxNAADCBbzfAAFUBb3VBb2bAAHyAAAQAAA2Bb6fAAFUBb8NAADCBcGZBcFbBcEVBcBXAAA0BcDlAAEcAADmAAC4AACaAABgBcTZBcSfBcLTAABKBcNdAACsBcPXAADWBcRlAAFeAAD-AABeBcVNAADCBcdTBccfBcbbBcapAACKAAASAAAQAABeAABGBcgNAADCAAH2BfBFBdsnBdXJBc4NBcxTBcofAABABcqbAABMBcsdAACqBcuVAADGBcwpAACQAAHmBczfAABABc1bAABMBc3pAACQAACKBdMZBc_TBc8fAABKBc-lAAFAAABmBdHfBdCpAAACBdEbAAAABdGdAAE4AAHmBdJbAAAABdLpAAACAACKBdQfBdPpAACQAAASBdUTBdTpAACQAAASBdWbAABMAAAQBdZbAABMBdnfBdmTBddZAABKBdlNBdgVAAFsBdidAACqBdkpAACQAAHmAAAQAACeBdrTBdqpAACQAACGAACeBeeNBeFJBd0TBdxZAABGBdzXAAEIAAECBeAfBd_dBd4ZAAC0Bd-XBd7jAABIBd9lAAEGAABmAAECAAD6BeEZBeDdAAC0AABwAABKBeXfBeMZBeJVAAAwBeLdAAC0AAD6BeSTBeRXBeQlAADmAABmAAECBeWXBeVVAACmAAD0AAECBedbBeaZAAAABecdAAD4AAD6AACMBe0JBenZBekTBejpAAACAAGYBempAAACAAGYBerTBeqXAAEIAAECBezfBeypBexbBewdAAHEAAD6AAAQAAASAABKBfAfBe5ZBe4bAAAAAACOBe_TBe-bBe9pAACKAAASAAAQAABGAABABgFJBf2nBfZTBfGdAAEKBfMZBfJXAAEIBfLlAAFAAABmBfYVBfPXAAA8BfXbBfWpBfTfAACKBfVlAAGUAABmAABkAAAYAAC6BfhfBfcdAAE4BfgpBfflAAEGAABmAABkBf1bBf0VBfnNBfmXAAAuAAEQBfzdBfyXBfxjBfwpBfvlBfurAABiAABoAABmAABkAACiAAEQAABwAAC4AACaBgENBgDdBf6TAAEKBf-fBf9lAAEGAABmBgCbBgBZAAC0AABKAABUAAD6AAH2Bg7fBgUTBgLbBgKpAACKAABkBgTnBgSdBgPNAACqBgRZAABKAAAQAACyAABUBg6dBgpNBgoXBgnVBgmbBgbZAAAqBgdnAAAuBglpBgkjBgjlBgirAABiAABoAABmAACiAABkAACeAAD0AAHGBg5bBg4ZBg3XBg2jBg1VBg0pBgzlBgyrAABiAABoAABmAABkAAD0AACiAAHGAABGAACeAABqAABeBleFBjpHBiwNBhpJBhSTBhDZAABGBhFbAAHOBhHdAAEKBhJVAADIBhRjBhMfAADkBhOXAAEIBhQlAAG2AAEEAAGEBhWfBhVnAABAAABWBhoZBhZbAADiBhbdAAC0BhhVBheXAAAEBhglAAAKAADmBhnjBhkXAAF0BhmlAAG2AADmAABCAABQBh9bBhsZAADiBh8pBhvdAACyBhxXAAAYBh1TBh0rAACSAADqBh7fBh6lBh5VAAAKAAD0AAEEAABQAADoBiZfBiOZBiJVBiCdAAC0BiEXAAAEBiITBiHnAABKAABWAACeBiNTBiMnAABKAABWAACeBiYTBiXjBiSlAAG2BiWdBiVnAACqAABWAAEEAAGEAACeBivTBikZBiddAAC0BijnBiijBihlAAG2AAG0AAFQAABWBiujBitnBispBipdAACqBirlAAG2AAEEAACGAABWAAFQAACeBjQJBi_TBi0VAADIBi-ZBi9nBi4fAABKBi6bAAHOBi8lAAFAAAHWAABWAAA2BjDfBjCjAADkAACkBjPbBjOZBjNVBjIXAAAEBjKdAACyBjMlAAAKAADmAAIYAABQAACcBjgbBjfpBjefBjVTAACKBjdVBjYdAACyBjaXAAAEBjclAAAKAAGeAAD0AABSAABsBjofBjnZBjmnBjlTAABKAACeAABWAAAQAABSBk_ZBk-nBkRJBj0NBjvTAABGBjxfAABABjzdAACqAABwBj6TBj3fAABKBj5lAAFAAABmBkAfBj9XAAEeBj_lAAEGAABmBkQVBkPXBkObBkNdBkMjBkLlBkKpBkJrAABiAABoAABsAABmAACkAABwAACcAAEQAAIYBkpNBkUdAACqBkgfBkXTAABKBkfVBkebBkbXAAAqBkdlAADeAABmAACeAAD0BkobBknVBkkXAAAqBkmlAADeAABmAADyAAIQBk9fBksTAABKBk8VBk7XBk6dBk5bBk4jBk3lBk2pBk1rAABiAABoAABsAABmAACkAACeAABuAAGsAAD0AABSAABWBlFNBlEnBlDdAACqAACsAABWBldnBlSJBlRpBlMfBlLrAAE2AABoBlQTBlPXAAEIAADWAABQAAASBlcTBlbpBlafBlZrBlYbAACKAAAQAABoAABSAAASAABGAABWBmwnBmNZBl4JBl3NBlkTAABGBlmfAABABlwHBlvbBluVBlrXAAAqBltlAADeAADmAAC4AACaBl2bBl1VBl0XAAAqAAEQAAC4AACaAAAoBmMNBmLfBmGHBl9TAABKBmFVBmEbBmBXAAAqBmDlAADeAAD-AACeAAD0BmITAABKBmKdAACqAABqAABeAAAoBmvNBmoHBmfJBmSfAABABmeTBmVdAACqBmdpBmcVBmZXAAA8BmbbAAHiAAAAAAAwAAACAABQBmnpBmmTBmlbBmkfAACKAABeAAAAAADgAAACBmsJBmrdAACqAACsBmudAACqAACsAAAoAABWBunNBqiJBoHHBm2DAADCBniFBnLbBm6TAAHOBm8ZAADiBnCfBm_nAABABnBjAADkAABaBnKVBnFXAAAEBnJBBnIlAAAKAADmAABQAAFKBndTBnOZAABGBncnBnRdAACqBnTVAADIBnbBBnalBnXfAABABnZjAAG2AABaAADSAACoAADOBnhfBngnAABAAADOAACCBoGnBnxZBnmTAABGBnofAABABnwVBnvbBnsXAAAqBnulAADeAADmAACCAAFKBoFBBn0fAABABn6TBn5VBn4bAAHiAAAAAAAwBoEbBoDVBoCpBn_XAAAuBoBlAAEAAADmAAACAAAwAAAAAAAUAAHuBpzFBo6DBohTBocnBoNVAADGBoPdAACqBoRbAABMBoblBoUfAABABoWZAABGBoaBBoZjAAE6AABaAAIOAADSBoeVAADGBogZAABGAADwBoxfBoknAABABoqVBonZAAAwBopjAAEaAABaBouBBotjAAEaAABaBowlAAEGAABmBo5bBo4VBo1ZAAAABo3nAABMAABKAAFKAACCBpanBpJZBo-TAABGBpAfAABABpIVBpHbBpEXAAAqBpGlAADeAADmAACCAAFKBpXBBpMfAABABpQTBpPdAACqAACsBpWbBpVVBpUXAAAuAADWAAFKAACABpZdAACqAACsBpyBBpnZBpeTAABGBpmbBpllBpifAAEGBpkVAADeAAFKAAFeAADOBptTBpsVBprXAAA8AADWAADwBpxfBpwlAAEGAAFeAABKAABWBqHnBp2dAACqBqGBBqFbBqAVBp7TAAHiBp9XAAAuBp_fAABAAAB4BqCTAAHiBqEfAABAAAB4AACyAAAUBqhBBqgDBqTTBqSlBqNXAAEIBqRbBqQVAAGUAAAEAAAYAAB2BqXfBqWlAAEGAAB2BqfbBqeVBqdXBqcZAAAqAABKAAGAAAFKAACCAAHuAAAUBtUFBrTHBqmDAADCBq4bBqpZAADiBq3fBquTBqtpAACKAAByBq2VBqxXAAAEBq1BBq0lAAAKAADcAAF-AAD0AABEBrSfBrFZBrAVBq9dAAC0Bq_lAAAKAADSBrETBrDnAABKAADOAACeBrRBBrQTBrLVBrKjAABCAABaBrPlBrOjAAG2AABaAAG4AACeAACoAABEBr7DBrubBrlVBrYZAAAABranAABMBrkfBrjTBreXAACmBriBBrhjAABCAABaAAECAADaAABEBrtfBrsTBrpnAABMBrrZAAAAAADwAAD0AABEBr6fBr5TBr4nBrzVAAFsBr3lBr2jAAE6AABaAAG4AADOAACeAABEBs7BBsenBsdfBsKZBsBTAABKBsJVBsIbBsFXAAAqBsHlAADeAADcAACeAAD0BsWTBsVXBsSVBsPbAAAuBsRdAACqAACsBsUlAADmAAG4AADWBscVBsbXBsabAAAuAACeAADWAAD0AABEBswZBsvbBsufBsnVBskXAAAqBsmlAADeAAFeBstTBsslBsrdAAC0AAC2AAFeAAD0AABEAADOBs6TBs5fBs4VBs3bBs2rAADMAADYAADOAADwAABEAADaBtJZBtIfBtHnBtATAABKBtGVBtFbBtEXAAAqAAGqAACeAAD0AABWAABEBtTfBtSnBtRTBtQpBtPbAACKAACoAAByAAF-AABWAABEBt0HBtXDAADCBtzBBtynBtlTBtkfBtdZAABKBtjVBtibBthpAACKAAACAAAAAAAwAABEBtxZBtwfBtvVBtubBtrXAAAqBttlAADeAADcAACeAAD0AABEAADgAAHuAAAUBumBBufbBuQVBuPfBuETBt_nBt8ZAABKBt-pAACKAAByBuDDBuCjAABCAABaAAHuBuIZBuHXAAAqAAHGBuODBuNXBuMnAAAuAADaAAHGAADgAABEBueTBudlBucfBuXZBuWXAADmAAAEBubDBuaXAADmAAAEAAAwAABEAAAKAAD0BulTBuknBujdAACqAACyAADOAACeAAAUBxLDBxKnBvxHBvWZBu9FBu0JBuvTAAH4BuxfAAFUBuzbAAAAAACCBu2bAAAABu8fBu5VAAAwBu7TAABKAACeAABEBvLJBvATAAH4BvCfAAFUBvKVBvJbBvGXAAA0BvIlAAEcAADmAACCAAFKBvVfBvOTAABKBvUVBvRXAADWBvTlAAFeAADcAAD0AABEBveFBvbJBvabAABMAAAQBvdbAABMAAAQBvoJBvhfAAFUBvnTBvmpBvlbAAHyAAAQAAASAABYBvwTBvvpBvufBvtbAACKAAAQAABEAAASAABGBwLFBwIZBwBJBv6TBv3fAABKBv5pAAACAAByBv-fBv9pAAACAAByBwAbAAAAAACCBwHfBwETAABKBwGbAAAAAACeAABEBwKpAACQAAASBxJBBwqJBwRfBwQlAAEGAAB2BwZTBwYlBwVZAAFABwXVAAGUAAA2AAB2BwpbBwoVBwnpBwmXBwldBwkjBwjlBwirAABiAAB0AAB2AABaAAB4AAGAAAByAAFKAACCBw0TBwzfBwuZAABKBwypBwxbAACKAAAQAAASAABEBxIfBxHZBxGlBxFXBxEbBxDVBxCdBxBjBxApBw_rAABiAAB0AAByAABaAABqAAD0AACeAAHGAAB2AABGAABEAAAUAAFSBzbBBzaFByPHBx0JBxhbBxSTAAHOBxWfBxVjAADkAABaBxgVBxZXAAAEBxfZBxcdAACyBxelAAAKAADmAABYAAFKBxznBxqfBxpZBxmTAABKBxojAADkAABaAAAQBxyTBxtVAADIBxxZBxwlAAFAAAG4AAAQAACCAACOByGbByFpBx6TBx5fAACKAABEByEVBx9XAAAEBx_dAACyByDnByClAAAKAADcAAFSAAD0AAByByOnByNTByMfByLZAABKAAAQAABEAACeAACOBzZnBzCZBytJByYTByVfAABKByXlAAFAAAB6BycfByblAAEGAAB6BysVByrbByqXBypdByojBynlBympBylrAABiAAB8AAByAAB6AABaAAB-AAISAACCAAFKBzBfBywTAABKBzAVBy_XBy-bBy9dBy8jBy7lBy6pBy5rAABiAAB8AAByAAB6AABaAABuAACeAAGsAAD0AABEBzQJBzLfBzKpBzJXBzIdAAE4AACsAADWAAASBzPTBzOXAAEIAADWAABYBzYTBzXpBzWfBzVbAACKAAAQAABEAAASAABGAAFSAAAoAAAOC2sPCUnhCAKLB4VNB1yDBzjBAAAOBzlFAAAoB0xHBzonAAFSB0AZBzzJBzsTAABGBzupAAASBzwfAABEBzybAAAQAACKBz5fBz2TAABYBz4XAADWAAEIBz7pAAASBz9XAADWBz_dAACsAAE4B0WJB0DfAABEB0VTB0GVAAD0B0IXAAGsB0KbAACeB0MdAABuB0OjAABaB0QlAAB6B0SpAAByB0UrAAB8AABiAABKB0sTB0pfB0aVAAFKB0cbAACCB0eXAAISB0gdAAB-B0ijAABaB0klAAB6B0mpAAByB0orAAB8AABiB0rlAAB6AAEGB0wfB0vlAAB6AAFAAABKB1NJB08bB01nAACOB03TAACeB05fAABEB07ZAAAQAABKB0-pAAByB1KTB1BVAAD0B1JXB1IdB1FnAAFSB1HlAADcAAAKAACyAAAEB1MfAABEAACKB1hbB1QnAACOB1afB1TTAACCB1ZVB1WZAAAQB1YlAAG4AAFAAADIB1cZAAAQB1gTB1fjAABaAADkAABKB1xTB1ufB1lVAAFKB1tXB1oZAABYB1sdB1rlAADmAAAKAACyAAAEB1wjAABaAADkAAHOB10nAAFSB3OHB21FB14BAAAUB2YJB2PTB18fAABEB1-ZAABGB2AlAAB2B2CXAAHGB2EbAACeB2GVAAD0B2IdAABqB2KjAABaB2MpAAByB2OrAAB0AABiB2RfAABEB2XZB2UpAAASB2WbAAAQAACKAABKB2yfB2rTB2cbAACCB2eVAAFKB2gpAAByB2iXAAGAB2kdAAB4B2mjAABaB2olAAB2B2qrAAB0AABiB2tlAAB2B2xZB2wVAAA2AAGUAAFAB20lAAB2AAEGB25ZB24pAAASAACQB3BJB28fAABEB3ATB2_bAACeAAAAAABKB3JTB3GfB3FbAACCAAAAB3IpAAByAAACB3NfB3MpAAByAAACAABKB3qZB3jFB3aJB3TTAABGB3VpAAASB3XfAABEB3ZbAAAQAACKB3ifB3dTAABYB3fpAAASB3hbAAAQAAHyAAFUB3nJB3mbAAAQAABMB3pbAAAQAABMB4EFB33JB3ufAABEB32TB3xVAAD0B31XB30lAADcAAFeAADWAABKB4DTB4CfB37VAAFKB39bAACCB4BXB4AlAADmAAEcAAA0AAFUAAH4B4OJB4NbB4IfAABEB4MVB4LTAACeAABKAAAwAAAAB4UTB4TfB4SbAACCAAAAAAFUAAH4B8bJB5qFB5LHB4aBAAAUB4ibB4dTAACeB4fnAADOB4hdAACyAACqB4yVB4lTAAD0B4nlAAAKB4pfAABEB4vZB4sDAAAwB4uXAAAEAADmB4xXAAAEAADmB40fAABEB5ATB49ZB44DAADgB46XAAHGB48nAADaAAAuB4_XAAHGAAAqB5GnB5DDAAHuB5FjAABaAABCB5KZB5JpAAByAACKAABKB5pDB5OBAAAUB5QnAAHuB5eTB5TZAADgB5VfAABEB5XVAAD0B5ZbAACeB5dXB5clAADcAADeAAAqB5gfAABEB5oZB5jVAAAwB5lbAAAAB5npAAACAACKAABKAADCB7sHB7FDB6GBB55ZB5wfAABEB5ynAABWB50TAAF-B52pAAByB54bAACoAACKB57fAABEB59nAABWB6FTB6AVAAD0B6CbAACeB6EXAAGqAAAqAABKB6knB6TZB6KTAADaB6MfAABEB6OVAADwB6QbAADOB6SrAADYAADMB6VbAADOB6XfAABEB6fVB6aTAAD0B6clAAFeB6edAAC2AAC0B6jXB6ilAAFeAADeAAAqB6mfAABEB66ZB6vTB6qVAAD0B6sXAADWB6ubAACeAAAuB6xXAADWB61VB60lAAG4AADmB65bB64dAACsAACqAAAuB7ETB69VAAD0B6_bAACeB7DXB7ClAADcAADeAAAqAABKB7TbB7IfAABEB7KTAACeB7MnAADOB7SVB7PlAAG4B7RjAABaAAE6AAFsB7dVB7WfAABEB7YTAAD0B7cnB7bZAADwAAAAAABMB7rZB7qnB7hfAABEB7jTAADaB7pXB7mBAAECB7ojAABaAABCAACmAABMAAAAB8aDB8JbB7wfAABEB7-ZB7zBAACoB71TAACeB77VB74lAAG4B76jAABaAAG2B79jAABaAABCB8EVB8BTAACeB8DnAADOAABKB8IdB8HlAADSAAAKAAC0B8ZZB8MfAABEB8WTB8PVAAD0B8VXB8SBAAF-B8UlAADcAAAKAAAEB8YpAAByAACKAADiAADCB-3HB9MFB85nB8gBAAAUB8iDAAHuB8wTB8tfB8mbAACCB8oVAAFKB8qXAAGAB8sZAABKAAAqB8vlAAB2AAEGB8ylAAB2B84XB81bAAAYB83VAAAEAAGUAAEIB9LdB88BAAAUB8-bAACyB9EVB9DTB9CfAAB4AABAAAHiB9KTB9JXB9IfAAB4AABAAAAuAAHiAACqB-GDB9nnB9QBAABWB9cZB9XTB9UfAABKB9WlAAFeAAEGB9ZVAADwB9bXAADWAAA8B9mTB9fbAADOB9hlAAFeB9lfB9kVAAFKAADeAAEGAABGB95ZB9sBB9rdAACsAACqB94fB91TB9wbAACAB9yVAAFKB90XAADWAAAuB93dAACsAACqAABAB-FTB-EfB99VAAFKB9_bAACCB-DXB-ClAADmAADeAAAqAABAAABGB-gTB-RfB-KbAACCB-MVAAFKB-QZB-PnAABKAABMAAAAB-fnB-aVB-XBB-WlAABmAAEGB-ZjAABaAAEaB-eZB-djAABaAAEaAAAwAABAB-mnB-lVB-kZAADwAABGAADGB-2VB-1dB-0bB-rlAADSB-zfB-yZB-vBAAIOB-xjAABaAAE6AABGAABAAABMAACqAADGCAJDB_eFB-7nAAHuB_RZB--BAAAUB_QfB_LTB_CbAAAAB_EVAAAwB_GpAAACB_KXB_JlAADmAAEAAAAuB_NVAAAwB_PbAAAAAAHiAABAB_dTB_cfB_VVAAFKB_XbAACCB_bXB_alAADmAADeAAAqAABAAABGB_2bB_lTB_ifAACCB_knAADOAABAB_1ZB_onAADOB_0dB_zVB_sBAACoB_ulAADSB_yfB_xjAABaAAG2AABAAADIAACqAABGCAITCAHZCACfB_7VAAFKCABXB_-BAABQCAAlAADmAAAKAAAECAGnCAFjAABaAADkAABAAADiAAHOAADCCMYBCGBDCBgFCAPnAABWCAzZCASNAAAoCAaHCAXJCAWdAACsAACqCAZdAACsAACqCAkJCAdpAAACCAfTAADgCAhbAAAACAjfAABeAACKCAyfCAnTAABQCAxdCAqpAAACCAsVAAAwCAwXCAvbAAAAAAHiAAA8AACqAABACBJJCA2NAAAoCA4fAABeCA-HCA9TCA8dAABqAACqAABKCBITCBBVAAD0CBDbAACeCBHXCBGlAAD-AADeAAAqAABKCBLNAAAoCBfTCBefCBVHCBQbAACaCBSVAAC4CBUXAAEQAAAqCBXbAACaCBZVAAC4CBdXCBclAADmAADeAAAqAABAAABGCDWHCCBZCB8NCBlnAABWCBxJCBoTAABGCBqpAAASCBsfAABSCBurAABoCBwbAAAQAACKCBzpAAASCB5fCB2TAABQCB4XAADWAAEICB7rAABoAAE2CB-nAABWCCAdAACsAACqCCDnAABWCCxJCCaNCCHfAABSCCZTCCKVAAD0CCMXAAGsCCOdAABuCCQbAACeCCSjAACkCCUlAABmCCWpAABsCCYrAABoAABiAABKCCwdCClfCCebAAIQCCgVAADyCCkXCCjlAABmAADeAAAqCCvTCCoVAAD0CCqbAACeCCuXCCtlAABmAADeAAAqAABKAACqCDPNCDKTCDFfCC2VAAIYCC4XAAEQCC6bAACcCC8dAABwCC-jAACkCDAlAABmCDCpAABsCDErAABoAABiCDJXCDIlAABmAAEGAAEeCDOfCDNlAABmAAFAAABKCDVTCDUfCDTdAABwAACqAABAAABGCEQNCDxJCDibCDbfAABSCDdZAAAQCDfnAABWCDhTAACeAABKCDkpAABsCDmfAABSCDwTCDpVAAD0CDvdCDuXCDtlAAGeAAAKAAAEAACyAACKCEDTCEAfCD1bAACcCD3ZAABQCD5VAAIYCD_XCD-dCD9lAADmAAAKAACyAAAECECjAACkAADkCEPVCEGZAAA2CEInAABWCEOfCENbCEMlAAHWAAFAAAHOAABKAADICFYJCFFbCEqfCEVTAACeCEhZCEYjAAFQCEanAABWCEcpAACGCEgdCEflAAEEAAG2AACqCEpdCEknAABWCEmjAAFQCEolAAG0AAG2AAC0CE2ZCEtTAACeCEvjAAGECE1lCEydAAEECE0nAABWAACqAAG2CE8VCE5TAACeCE7nAABWAABKCFEdCFDXCFATAACeCFCnAABWAABKAAAEAAC0CFXZCFIpAADoCFWdCFVXCFSTCFNfAABQCFPlAAEECFRVAAD0AAAKCFUrAADqAACSAAAYAACyAADiCFwTCFtfCFcZAABQCFsbCFrdCFmVCFhjAABCCFlXCFklAADmAAG2AAF0CFqXCFplAADmAAAKAAAEAAC0AADiCFvnAABWAABACGAZCF_bCF-dCF9VCF2jAAGECF8fCF7XCF6lAAEEAAG2AAEIAADkAADIAAEKAAHOAABGCKdHCH-FCG7JCGGfAABeCGuTCGJdAABqCGbNCGMbAACeCGOZAABGCGQXAAHGCGSjAACiCGUVAAD0CGWpAABkCGYlAABmCGarAABoAABiCGdXAAHGCGfVAAD0CGhbAACeCGtZCGsnCGlpAABkCGnjAACiCGplAABmCGrrAABoAABiAAAuAAAqCG4bCGxnAABUCGzdAACyCG3NCG2ZAAAQAABKAACqCG6pAABkAACKCHLnCG-NAAH2CHAdAAD6CHKTCHHfCHEbAABUCHGZAABKAAC0CHJlAABmAAEGAAEKCHpTCHifCHPbAACaCHRVAAC4CHfNCHUdAABwCHWXAAEQCHYjAACiCHapAABkCHclAABmCHerAABoAABiCHhXAAEQAAAuCHodCHlpAABkCHnlAABmAAEGAAE4CH9dCH4ZCHtVAAC6CH3XCHwbAAAYCHypAABkCH2fCH1lAABmAAGUAACKAAA8CH8XCH7lAABmAAFAAAEIAAEKCJUnCIjNCIOJCIDfAABACILZCIGTAABGCIIbAAAQCIKpAAASAACKCINbAACOAAAACIcZCIZTCISfAABKCIUpAAASCIWbAAAQCIYdAAD6AAHECIbXAAECAAEICIgTCIfpAAGYAAACCIipAAGYAAACCI9JCIsfCInbAACMCIrZCIqdAAD6AAD4AAAACI4ZCIzTCIwXAAECCIyVAAD0AACmCI1XAAECCI3lAABmAADmCI8VCI7dAAD6AAC0AAAwCJPTCJEfCJBZAABKCJDdAABwAAC0CJGdAAD6CJOZCJJXAAECCJNjCJMlAABmAAEGAABIAAC0CJTZCJSXAAECAAEIAABGCJqJCJpbCJcfCJZTAACeCJbpAACGAACQCJeTAACeCJoZCJhNAAAQCJnVCJmdCJlpAAHmAACQAACqAAFsAABKAABMCKKNCJ3ZCJ0fCJxTCJwbAAAQAABMCJzpAAASAACQCJ2pAAASAACQCKFTCJ-fCJ9bCJ8pAACKAAACAAAACKEpCKDbCKCdAAHmAAE4AAAAAAACCKJfCKIlAABmAAFAAABKCKSTCKRfCKQbCKPpAACKAACQAABMAABACKcfCKbbCKadCKZVCKYpAAHmAACQAADGAACqAABMAABACLVFCKinCKhNAAH2AADCCK6JCKvZCKuNCKnTAABGCKpfAABeCKrbAAAQCKtpAAASAACKAADCCKxfAABeCK5TCK4dCK3XCK2lAAD-AAFeAADWAACsAABKCLKTCLJfCLINCK_ZAABgCLBbAACaCLDVAAC4CLHXCLGlAADmAAEcAAA0AADCAAFUCLUZCLTNCLSfCLPVAAA2CLRbAAAQAAHyAAFUAADCAAH4CLzZCLyNCLrnCLiJCLbbAAAQCLdTAABGCLfpAAASCLhfAABAAACKCLkbAAAQCLqTCLnjAABcCLpfAABKAADkAAHOCLvJCLubAAAQAABMCLxbAAAQAABMAADCCMFJCMEbCL5nCL4NAACOAADCCMDVCMCdCL9TAACeCMBfCMAjAAFQAAE6AABKAACsAAAwAAAACMXTCMMnCMLNCMKbAACOAAAAAADCCMWfCMVbCMUVCMTdCMSjAABCAAE6AACsAAAwAAAAAAFUAAH4CQ-JCPDNCNiFCMdDAAAoCNhHCMsbCMhTAACeCMnfCMknAABACMmdAACyAAFuCMpZAAAQCMrnAACOAABKCNAZCMvTAABGCM7fCMypAAASCM0VAAA2CM2jAAFQCM4nAABACM6dAAF4AAFuCM9VAAA2CM_pAAASAACKCNOVCNDTAAD0CNJfCNGjAAFQCNIXAAAEAAAyCNLXAAAECNNlAAAKAADmCNgXCNbfCNSjAAFQCNadCNVTAABqCNXpAACGCNZlAAF6AAF8AACwCNdTAAHGCNfjAAF0AABCAAAmAAA6COEbCNlnAACOCNnZAAAQCN5DCN4HCNrTAACeCN3fCN0XCNvjAAC-CNxlAAGOCNzVAAIMAAIWCN2jAAFQAAAkAABKAAA6CODHCN-fCN9pAACGAAACCOCVCOBTAACeAABKAAAwAAA6CPCHCO3DCOUZCOJTAABGCOLXAADWCORfCOOnAABACOQVAAA2AAAgCOTVAAA2AAAgCOknCOXfAABACObTCOadAABuAADuCOhXCOejAABcCOgVAAIMAABCCOjjAABcAAAkCOqTCOnXAAGsCOpVAAD0AAAgCO2fCOzXCOujAAC-COwVAAIMCOylAAGOAAIWCO1jAAFQAAAkAABKCPBZCPAnCO7TAABGCO9fAABACO_pAAASAACKAABMAAAAAAA6CQHFCQGHCQFDCPYZCPRnCPKbAAAACPMTAADgCPOpAAACCPQfAAFWAACKCPTVAAAwCPVbAAAACPXXAADWAAAuCPsnCPbbAABMCPdfAAFWCPlVCPgTAAD0CPilAAAKCPkXAAAEAADmCPrXCPoTAAHGCPqjAAE6AABCAAAqCPwbCPvdAACyAACqCP8VCPzTAAD0CP7fCP6dCP3jAAFQCP5XAAAEAAAsAACqAABKCQEXCQDlCQAfAAF6CQCTAAHGAABKAADeAAAqAAAOAAA6CQ9DCQ8HCQjZCQanCQNXAADWCQTfCQQbAACMCQSdAACsAADuCQZVCQWTAAD0CQYlAAFeAADmAAAgCQcXAADWCQiVCQfTAAD0CQhdAACsAACqAAAgCQ7bCQ0nCQnfAACMCQvVCQqlAAEcCQsTAACeCQuXAAA0AADmCQzXCQydAAC2AAC0AAAgCQ6pCQ3fAACGCQ5TAACeAABKAADUAAAiAAA6AAAOCTANCS_HCRqFCRDDAAAoCRRZCRGdAAF4CRQnCRJbAAAQCRPTCRMfAABKCROpAAASAAHEAAEKAAFuCRpTCRifCRXbCRWdAACyAACwCRdVCRajAABCCRcXAAAEAAAyCRhXCRglAADmAAF8AAAmCRonCRlbAACOCRnpAAGYAAHIAAHeAAF-CScDCSJXCRuZAADWCR4nCR1TCRyfAAFgCR0jAABcAAGICR3VAAIMAAG-CSETCR_fCR8VAAIMCR-lAADmAAIWCSDdCSCjAAC-AAGIAAE4CSIfCSHVAAIMAAG-AABKCSbTCSOnCSNjAABcAAAkCSWfCSVVCSSZAAA2CSUjAABCAAAkAAAgCSaZCSZdAACsAAE4AAEeAAEICSwZCSnnCSgVAAA2CSmTCSjfAABKCSljAABcAAGIAAG-CSvfCSqVAAA2CSuTCStbAAAQAABMAAG-AAHeCS2nCS1TCS0bAACOAAAAAAF-CS-fCS9TCS8bCS7pAACKAAACAAAAAAF-AAHeAAA6CUmDCT5FCT4HCTfnCTQZCTHXAADWCTJdAACsCTPTCTMfAABKCTOlAAFeAAEGAAEICTSbAABMCTeTCTZXCTWlAAFeCTYfAAFgAAEGCTdVCTcjAAE6AAAsAAAqAABGCTjZCTidAACsAACqCT3TCT2fCTpbCTodAACyAACqCTxVCTsXAAAECTwdCTvjAABCAAAsAACqCT1XCT0lAADmAADeAAAqAABAAABGAAA6CUlHCUYnCUJZCT-XAADWCUITCUBfAABKCUDdAACsCUHjCUGlAAFeAAEGAAAkAAEICUXTCUWbCUTfCUOXAAFgCUSVCURdAAC2AAC0AAAgCUVlAAFeAAEGAAAiAABGCUcZCUbdAACsAACqCUkTCUjfCUibCUhpAACKAADUAAAiAABAAABGAAA6AAAOCpzLCdQBCZBJCVoNCUtFAAAUCVJHCUwDAAAOCU8ZCUzbAAAQCU7nCU2TAABGCU4fAABACU6pAAASAACKAABMCVAnCU_bAACOAAAACVIbCVDTAACeCVHfCVGpAACGAAACAABKAAAACVLDAAAOCVZnCVWZCVPbAAAQCVRTAABGCVTpAAASCVVfAABAAACKCVYbAACOAAAACVdZCVcbAAAQAABMCVnbCVmVCVhTAACeCVlfCVkpAACGAAACAABKAAAwAAAACYCHCVrFAAAUCW_DCWMZCV9fCVwnAAHeCVypAACGCV0XAADWCV2bAACoCV8VCV5TAAD0CV7dAACsAACqAAAuCV_TAAF-CWBXAADWCWDbAACoCWHnCWGrAADYAADMCWLVCWKlAAH-AADmAAAuCWgnCWPbAAFyCWRfAAHeCWZVCWUTAAD0CWWXAAH6CWYlAAFeAADmCWfXCWcTAAGqCWedAAC2AAC0AAAqCWyVCWjTAAD0CWxfCWwdCWnlAAGMCWppAACGCWrXAAH6CWtbAAIOCWvjAAFQAAAsAACqAABKCW2bCW1dAAIOAACqCW-XCW7fCW6lAAGMAADeCW9TAAGqAABKAAAqCXdbCXIfCXDTAACeCXFdAAIOCXHnAACMAACqCXKTAACeCXUVCXNXAAH6CXPdAAIOCXTnCXSlAAH-AADmAACqCXcnCXbXCXaZCXZjAAH8AABCAAAwAACmAAFsCXtVCXgXAAH6CXsZCXlfCXkjAAFQAAD2CXnTAAD0CXrnCXqlAAH-AADmAABMAAAACYBZCYAnCX5fCX4XCXzTAABKCX1jAAFQCX3lAAGMAADEAACmCX_XCX8TAAGqCX-jAAH8AABCAACmAABMAAAACZADCYFFAAAUCYlbCYUfCYJZAACoCYLnAACMCYTdCYOTAACeCYQjAAFQCYSlAAG0AAG2AACqCYWZAACoCYcVCYZTAACeCYbnAAFyAABKCYkdCYjXCYgTAACeCYinAAFyAABKAAAEAAC0CY_ZCY0fCYppAACGCYzXCYydCYtTAAF-CYvjAAFQCYxrAAGyAACSAACyAAAYCY2TAAF-CY-XCY9dCY6VAAGwCY8jAAGmAABCAACyAAAYAADiAADCCalNCZ6ZCZFDAAAOCZHFAAAUCZtHCZgnCZLVAAA2CZVTCZObAAAQCZQpAAASCZSfAABKCZUdAAF2AAHECZfXCZYbAAAQCZapAAASCZefCZddAAF2AAEKAACKAAA8CZiVAAA2CZmTCZlbAAAQAABMCZsfCZrXCZqbAAAQAABMAAA8AAFsCZ3nCZwbAAAQCZ2TCZzjAABcCZ1fAABKAADkAAHOCZ5bAAAQAABMCZ8DAAAOCaWHCZ_FAAAUCaDnCaCbAACOAAAACaPTCaKfCaJbCaIpAACKAAACAAAACaOXCaNVAAH6AAAwAAEeCaVfCaUVCaTXAAH6AAEIAAAwAABKCaYFAAAUCacnCabbAACOAAAACakTCajfCaibCahpAACKAAACAAAAAAFUAAH4CchHCaoFAAAUCbiDCa5ZCa2nCatXAADWCa1TCawbAACoCayfAABKCa0lAAFeAAEGAAEICa4dAACsAACqCbLnCbKTCa9bAAFyCbDXCbAlAAFeCbCfAAFgAAEGCbJVCbGlAAFeCbIdAAC2AAC0AAAqAABGCbhTCbgfCbXVCbWdCbRXAAH6CbTbAAIOCbVjAABCAAAsAACqCbbbCbadAAIOAACqCbfXCbelAADmAADeAAAqAABAAABGCcWTCb_fCbwVCbrbCboXAAH6CbqjAABCAAD2CbvnCbuZAABKAAAAAABMCb6bCb5XCb4ZCb1nAABKCb3dAAIOAACqAAAwAACmCb-ZCb9nAABKAABMAAAACcVnCcOVCcDXAAH6CcNjCcIdCcHlAAH-AAEGCcMZCcLlAAH-AAEGAAC0AABICcUZCcTXCcSjAAH8AAEaAACmAAAwAABACcgVCcbnCcaXAAH6AAEICcfdCcebAAIOAABMAACqAADGCdPDCckFAAAUCc-bCc7TCc4fCcpZAACoCc3dCcyVCctjAABCCcxXCcwlAADmAAG2AAF0Cc2XCc1lAADmAAAKAAAEAAC0Cc6nAAFyAABACc9ZAACoAABGCdOTCdNXCdMdCdLZCdIfCdFVAAGwCdHlAADmAAAKCdKjAAGmAADkAADiAACyAAAYAAHOAADCCmUHCilDCfUFCd5ZCdWNAAAoCdunCdZbAAAACdhJCdcTAADgCdepAAACCdgfAAFWAACKCdjVAAAwCdrTCdmdAACsCdofAABKCdqpAAACAAHECdtXAADWAAA8Cd2JCdxVAAAwCdzbAAAACd1XAADWAAAuCd4dAACsAACqCehnCeQJCd9NAAAoCd_bAABMCeBfAAFWCeJVCeETAAD0CeGlAAAKCeIXAAAEAADmCePXCeMTAAHGCeOjAAE6AABCAAAqCeSNAAAoCeUbAABMCegTCebXCeYlAAFeCeafAAFgAAEGCefVCeejAAE6AAAsAAAqAABGCe9JCekNAAAoCeobCendAACyAACqCe0VCerTAAD0CezfCeydCevjAAFQCexXAAAEAAAsAACqAABKCe8XCe7lCe4fAAF6Ce6TAAHGAABKAADeAAAqCe_NAAAoCfTTCfSfCfFbCfEdAACyAACqCfNVCfIXAAAECfMdCfLjAABCAAAsAACqCfRXCfQlAADmAADeAAAqAABAAABGChGnCf5NCfoJCfjTCfabAACOCfcZAABGCfefAABACfgdAABuCfijAABcAACiCflfAABACfnbAACOAACaCfwZCfrXAADWCfvTCfupAAASAABkAAEICf0TCfzjAABcAACiCf4XCf3jAABcAACiAAEICgZZCgITCf9fAABKCgBJCgApAAGgAABkCgDXAADWCgFdAACsCgHlAAFeAAEGCgSfCgPJCgMbAACMCgOpAACGAABkCgRXAADWAAEICgUXAADWCgYJCgXlAAFeAADmAAEICg1JCgobCgdfAACMCglVCgglAAEcCgiTAACeCgkXAAA0AADmCgnTAACeAAC4CgsfCgrjAAFQAACiCg0TCgvVAAD0CgzXCgydAAC2AAC0AAAqAACaChFTChCfCg5XAAFgCg9bCg8pAACKAABkChBVChAjAABCAAAsAAAqChEdAAC2AAC0AABGCh0JChhZChSNChLTAABGChPfChOpAAASAABkChRbAAAQAABUChgbChVTAACeChZfChYpAACGAABkChbXAADWChfVChedAACsAACqAAC4AABUChrNChmTChlbAACeAABUChqfChpjAAFQAACiAABKChzbChwfChvpAACGAABkChyTAACeAABKAABUCiOZCiDNCh4XAADWCh-fCh9TCh8bAAAQAABUAAEICiCTCiBpAAASAABkAAEICiNfCiKTCiJbCiIpAACKAABkAABUCiMdAACsAACqAABACicTCiVfCiUbCiTpAACKAABkAABUCibNCiaXCiZVAAIMAAD8AAEeAABACikfCijNCiiVCihXAAIMAAEIAAD8AABGAABKCk1FCjkNCjJZCi8JCirTAABGCitbAAAQCi3fCiwpAAASCiyVAAA2Ci0jAAFQCi2nAABAAABWCi5VAAA2Ci7pAAASAACKCi-dAAF4CjInCjBbAAAQCjHTCjEfAABKCjGpAAASAAHEAAEKAABWCjdJCjObCjNnAACOAABWCjSfCjRjAAFQAAGECjcTCjVdAABqCjbjCjYXAAF0CjalAAG2AAEEAAGEAABQCjjnCjgbAACOCjijAABcAAGEAABWCkQJCj3dCjobAACyCjqTAABqCjufCjtlAAF6AAGQCj2ZCjxVAAC6Cj1XCj0jAAF0AABCAACgAABQCkPZCkKTCj_fCj8bAACeCj-lAAF6AAGQCkBXAAHGCkJnCkIlCkFVAAAKCkHpAAGgAAHCAAGQAABWCkOfCkNlAAF6AAGQAAIKAAC0CkkTCkjfCkYbCkVdAACyCkXrAACSAAIGCkcZCkbnAABKAABWCkilCkfXAADmCkhVAAAKAAAqAAGQAABSCk0fCkzdCkyXCkxZCkqVAAAECksbAAAYCkwlCkvjAAF0AAGWAAGQAABGAAEIAAEKAABSClHNClGnClDZClAJCk7TAABGCk9fAABACk_bAAAQAACaClCpAAASAABkClFpAAGYAAACAABWClvJClmZCllnClQfClNTAABKClPjAAFQAACiClUTClTpAAGgAABkClkVCljbCliXClhdClgjClflClepCldrAABiAAIGAABkAAGQAACiAAIKAAIIAACaAAC4AABWClubCltpClqfAACGClsTAACeAABQAAACAAAACl9TCl8nCl1ZCl0fAABKAABSCl7pCl6fCl5bAACKAAAAAABSAAACAABWCmTfCmSZCmRnCmQVCmPXCmOdCmNbCmMjCmLlCmKpCmJrAABiAAIGAABkAAGQAACiAAIEAAEKAAEIAADGAABWAABGAABSCo2DCnHFCnEnCmpJCmaNAAAoCmcfAAFWCmkTCmfZAADgCmhbAABMCmjpAACQAAHsCmmpAACQCmobAABMAACKCmrNAAAoCmzTCmyfCmvZAABKCmxpAACQAAHsAAC8CnDZCnCfCm3VAAAwCm5pAAACCnBXCm8bAAAACnAdCm_jAAE6AAHkAAEKAAA8AAC8AABGCnGNAAAoAAHwCn9JCnqbCnVNCnMnAACOCnOZAAAQCnSfCnRpAACGAABkCnUTAACeAABKCnZfCnYpAACGAABkCnbTAACeCnpdCnoVCnnXCnmjCnlpCnklCnjrAABiAABoAABmAABkAACiAAEQAAC4AABwCnwNCnvpCnunAAGYAABUAABkCn8nCn7ZCn2TCn1pAAGgAABkCn6fCn5jAAFQAACiAACaAADiAABUCoNTCoMfCoDbCoCpAACKAABkCoLnCoGZAABKCoKNCoJjAABcAACiAADiAABUAAC8Co1fCo0VCojNCoibCoTZAAAQCoVnAACOCohdCogXCoflCoerCodjCocpAABiAABkAACiAABoAABmAAECAAD6AAHOCozdCoybCoxZCowjCovXCoulCotpCosrAABiAABoAABkAABmAAEIAACiAABGAAHOAAEKAADIAAC8CpynCpxNCpgZCpFJCo8TAABGCo-fAABACpAbAAAQCpEFCpDpAAASAACKAACaCpXFCpWfCpJTAABKCpLVAAA2CpNpAAASCpVXCpQbAAAQCpUdCpTjAABcAAHkAAEKAAA8AAC8CpbTCpafAABKAAC8CpffCpeVAAA2AADIAAC8CpoJCpjbAACOCpnFCpmpAAGYAADoAAAACpuFCptTCpspAAGYAADoAAH4CpwpAAGYAAACAADCAABWCw3NCs6JCrZnCquFCp5DAAAoCqPHCp8bAACOCqITCp_ZAABGCqBjAABcCqHBCqEdAABqCqGXAAHGAAGCAAGECqKfAABACqOXCqNpAAGYAACKAAFGCqZZCqSTAABGCqUfAABACqWpAAASCqYbAAAQAACKCqtBCqcfAABACqiTCqfbAACOCqhdAAGcAACsCqsXCqrdCqqrCqnpAAGYCqpbAACOAACKAADYAACsAADWAAA6CrSHCrFDCq8TCqzbAACOCq1ZAABGCq3dAABuCq5XAAGsCq7jAABcAAGCCq-fAABACrEXCrBbAACOCrDpAAGYAACKAAFGCrPZCrITAABGCrKfAABACrMbAAAQCrOpAAASAACKCrRbAACOAAAACrUbAACOCrYBCrXpAAGYAAHQAAA6CslHCr2FCrdDAAAoCr1dCrgZAAF4CrqXCrjTAABqCrpfCrmbAAAYCrolAAF6AAFEAABKCrsbAACyCr0BCrvTAABqCrzfCryjAAFQAAGCAABKAABWAAEyCsYDCsDZCr6XAADWCr8TAABGCsCfCr_pAAASCsBjAAFQAAEwAAFGCsPTCsGXAAGsCsIVAAD0CsOBCsNpCsMbAACeAABOAACYAAAgCsXfCsSjAAFQCsWBCsVlAAGOAAFEAACiAABKCskBCsjpCscZAAASCsefAACGCsiTCshbAACeAAAAAABKAACQAABWCspFCsoDAAAoAAFwCs5BCs4DCs3bCs2pCsvTAACeCsxfAACGCs1VCs0ZAAAQAABKAAHSAAHQAAGaAAFwAAA6CvMnCuVHCtQDCs_FAAAoCtLXCtCZAADWCtGTCtFfAAFgAABECtIVAAIMCtKjAABcAAGSCtPTCtOjAABcAAGCAAEICtsZCtZFCtUdAAF4CtYTCtXfAABKAABEAAEKCtrfCtcTAABKCteVAAA2CtqXCthpAAASCtpBCtkbAAAQCtodCtnjAABcAAGSAAEKAABkAAA8AABECuIBCt9TCt6FCtxbAACOCtzjAABcCt5fCt4XCt3lAADmAAFEAAGCAABECt8pAAGYAAACCuHXCuEFCuBbAAAYCuDjAABcAAGGCuGbAACOAAAAAAEICuQFCuPTCuMbAACOCuOjAABcAAGEAAF-CuUTCuTpAAGYAAACAAF-Cu7FCuYDAAAoCusZCurfCucTAABKCuqBCufVAAA2CupXCuipAAASCukbAAAQCuodCunjAABcAAGSAAEKAAA8AAA6AABECu6BCu5TCu4fCu3XCu2rCuzbAACOCu1lAADmAAFEAADYAADWAABEAAH4AAA6CvLBCvATCu_jAABcAAGiCvKfCvFZCvEVAAA2AADICvJVCvIbAACOAAHOAADIAABEAAA6CwgHCvtFCvSZCvRdAAF4AAEyCvsTCvrfCveXCvXDAAAoCvddCvabAAAYCvclAADmAAFEAAEyCvgDAAAoCvqBCvprCvkbAACSCvojCvnVAABCAABOAAGCAAE8AABWAABEAADaCv_ZCv-fCv5DCvyXAADWCv0VAAA2Cv4TCv3pAAASAACYAAA8Cv9BCv8pAAASAACQAABWAABECwfTCwWDCwVfCwGXCwFlAADmAAFECwQBCwPrCwOjCwLVAABCCwNbAADMAABOAAGCAAE8CwUjCwTVAABCAAAgAAAkAABECweBCwdfCwcpCwbbAACKAAAAAAACAABEAABWAADaCw2DCwjFAAAoCw1BCwsTCwrfCwqbCwppAACKAAHQAAGaAABECw0fCwzVCwybCwxZAAAQAADaAAGaAADIAABEAAA6AAFwC0BDC0AnCyPHCxeFCxNZCxGJCw_bAAAACxBTAADgCxDfAAFWCxFXAADWAAFGCxIXAADWCxMTCxLfAABKAABEAAEICxXJCxQfAAFWCxWTCxTbAABMCxVdAABqAAC0AABYCxdTCxabAABMCxclAAFeAAFEAABGCxwZCxhXAADWCxpTCxkfAABKCxoJCxnrAADYAAFIAABECxvfCxuJCxtrAADYAAFIAAEIAAFGCyAJCx3fCx0bAACMCx2pAACGAAHgCx_TCx6bAACeCx-BCx9dAAC2AAC0AAAiAABYCyOTCyNfCyEXAAFgCyMpCyHbAACKCyLjCyKVAABCAAAqAAAsAAHgAABEAABGCy9FCyiJCybZCyUfAAFWCyWTAADgCyYpAAACCyabAAAAAACKCydfAAFWCyhTCygpAACQAAHgAABYCyqTCypfCymZAABKCyopAACQAAHgAABECy8fCy7ZCy6BCyvVAAAwCy5XCyypAAACCy0bAAAACy4dCy3jAAE6AAGSAAEKAAA8AAA6AABGAABECz_BCzgJCzTbCzCfAACMCzETAACeCzSXCzRdCzQVCzPjCzOpCzNlCzMrAABiAAFIAAFEAAHQAAGiAAHSAAFCAAFGCzfZCzaTCzZjCzYpAAGgAAHQAAGiCzefCzdjAAFQAAGiAAHUAADiCzqTCzpfCzmbCzlpAACKAAHQCzoZAABKAADiAABECz-fCz9XCz8ZCz7VCz6dCz5bCz4jCz3lCz2pCz1rAABiAAFIAAHQAAFEAAGiAAHOAAEKAADIAABGAAEIAABEAAA6AAFSC2rHC1kFC1BJC0qdC0HbAACyC0XXC0KTAABqC0OfC0NlAAF6AAFEC0WZC0RVAAAEC0VrC0UjAAF0AABCAADMAABYC0fVC0aTAABqC0efC0dlAAAKAAFEAAFGC0pnC0oZC0jTAABqC0nfC0mlAAF6AAFEAAA-AAAqAAAuC1AnC0_BC0yfC0vbAACMC0xlAAF6AAFEC0-TC01XAAHGC09ZC08lC05VAAAKC07jAAG2AAGCAAFEAAC0AAFCAAAOAACqC1jnC1YTC1XBC1WfC1LXC1IbAAAYC1KlAADmAAFEC1NZAABKC1RbC1QpAACKAAHgC1VVC1UjAABCAAAsAAAqAABEAAAOC1iXC1hZC1gdC1dVAAAEC1fjAAF0AAGSAAEKAABGAAEIAAFSC2qBC2pnC2KJC1vfC1qbAACMC1uZC1tjAAFQAAIAAAAAC13TC10ZC1zpAAGgAAHcC12VAAD0AAAwC2JZC2IXC2HbC2GVC2FdC2EjC2DlC2CpC2BrAABiAAFIAAHcAAFEAAIAAAFCAAHKAAICAAFGAABYC2UTC2TfC2OZAABKC2SpC2RbAACKAAAAAAACAABEC2ofC2nZC2mVC2lXC2kdC2jbC2ijC2hlC2gpC2frAABiAAFIAAHcAAFEAAIAAAIEAAEKAAEIAADGAABGAABEAAFSAAAOAADCDWgFDInHC_ShC6HDC34ZC3NBC20nAABWC3KNC23LAAAOC3BJC26TAABGC28pAAACC2-XAADWC3AfAABSAAFMC3HfC3ETAABQC3GVAAAwAAD0C3JbAAAAAACMC3MbAAAAAACOC3lnC3QbAAAAC3SVAAAwC3eJC3bNC3WTAABGC3YfAABAC3apAAACAACKC3dXAADWAAAWC3kTC3hfAABKC3jdAACsAAAcAACeC31NC3sJC3pXAADWC3rVAAAwAAAWC3uXAADWC3yfC3xVAAAwAAAWC30VAAAwAAAWC33bAAAAAACOC4enC4bNC38BAABWC4OJC4DTC4AbAABMC4CdAABuAAAcC4FbAABMC4HfAABAC4JjAAE6C4NVC4MpAACQAACKAABCC4YTC4VfC4SVAAFsC4UXAAFgAAAWC4XjAAE6AAFQC4abAABMAACeC4dbAABMAAAQC50NC5FJC4uTC4pBC4kfAABSC4mVAADGC4oXAAGsAAAWC4rVAADGC4tXAAGsAAAWC5EfC4xBAABSC4zjAAEaC45VC42LAABEC44XAAAEAAAeC5DXC48LAABEC4-bAAAYC5CdC5BlAAGOAAAaAAAcAAAWAABKC5tfC5oTC5PBC5KLAAAOC5MVAAC4C5OXAAEQAAAWC5VLC5SVAAHKC5UXAAISAAAWC5fVC5YXAAAEC5cbC5bjAABCAAAeC5ejAABCAAAeC5nXC5ibAAAYC5mdC5llAADmAAAaAAAcAAAWC5sVC5rXAAAEAAEIAAD0C5zTC5yXC5xbAAAYAACMAAEeAABKC6GbC55JC54dAACyAACqC6FTC6EfC6DVC5-BAACaC6AXAAAEC6CdAACyAACqAAA2AABAAABGAAAQC8FBC60bC6LXAAAYC6nTC6OfAACaC6iJC6RdAACyC6dNC6YLC6VZAAAiC6XVAAG-AAAWC6cVC6bjAACiAAAeAAAWC6hVC6gjAACiAAAeAAAWC6knAABUC6mjAACiAAAeC6zJC6qpAABkC6snAABUC6yNC6xfC6wjAACiAAAeAAFMAAGYAAEIC7yJC7jNC7idC65pAABkC7NTC68fAABwC7GVC6_LAAG-C7BZAABGC7DjAACiC7FXAAAEAAAeC7MXC7JnAAD6C7LlAABmAAAaAAAWC7hfC7QLAABEC7YVC7TnAABAC7VjAACiC7XXAAAEAAAeC7ajAACiC7gXC7dnAABAC7flAABmAAAaAAAWAACKAAAcC7rVC7qdC7npAABkC7pnAAD6AACOAAAcC7xZC7wnC7vXAAECAAAWAACOAAAQC8ETC7_fC72VAAC4C76NC75dAABwAAAcC7-ZC79nAABKAACOAAAQC8DnC8CdAAD6AAAcAACMAACeC9VbC8IXAAAYC86JC8rNC8YTC8NZAABGC8PdAACyC8XLC8WVC8TfAABEC8VjAAGSAAAeAAAWAACwC8qVC8bdAACyC8hLC8efAABEC8glAAAKAADmC8pZC8klAAAKC8ofC8nnAABAAAFuAADmAACwAAAWC85VC8udAACyC84LC83jC8yTAAGSC80lAAAKC82fAABEAADmAAAeAAAOAAAWC9UTC9DfC9CVC8_dAACyC9BjAABCAAAeAAAWC9FdAACyC9TnC9SjC9LZC9KlAAG2AAEGC9RVC9QLC9PlAAAKAAEGAACwAAAWAAAeAAE4AAEIC-fJC-MNC97LC9qVC9hTC9cZAABGC9ejAAGSC9gXAAAEAAAeC9jfAABEC9lXAAAEC9ppC9odAAGKAAAcAACKC9sfAABEC92TC91XC9wZAABGC90dC9zlAADcAAAaAAAcAAAWC96XC95jAAF0AABCAAAWC-LZC-AVC9_dAAC6AAAcC-KnC-DTAABGC-FfAABAC-JXC-IjAAF0AABCAAAWAAFyAACoC-eZC-dnC-SVC-RdAAC6AAAcC-cXC-bLC-WTAADaC-YfAABEC-ajAAF0AABCAAAOAAAWAACOAAAQC-_fC--TC-tZC-knAABKC-sNC-pVC-oLAABYAAFyC-rLAABYAAFyAACOC-9NC-8LC-1VC-yXAAAEC-0jAABCAAAeC-7XC-6dC-5lAADmAAAaAAAcAAAWAACoAAAQAACeC_RnC_QTC_LZC_KdC_FVAAC6C_JjC_IlAAG2AAAaAAFQAAAcC_PLC_ONAAFSAAAQAACoAACeAACMDGsLDBhDC_4ZC_XbAAAAC_lJC_enC_bVAAAwC_ddAACsAAAcC_kNC_hVAAAwC_jXAADWAAAWAACOC_vnC_oVAAAwC_uTC_rfAABKC_tdAACsAAAcAACeC_3fC_yVAAAwC_2NC_1XAADWAAAWAACOAACMDAUnC_7bAABMDAHJDAGNC__fAABADADTDACdAABuAAAcDAFpAACQAACKAAAQDATTDAOVDALfAAFsDANjAAE6AAFQDASNDARdAAC2AAAcAAAQAACeDBONDAtJDAcTDAZVAADGDAbXAAGsAAAWDAsfDAfjAAEaDAjVDAiXAAAEAAAeDArdDAqXDAnbAAAYDAplAAGOAAAaAAAWAAEoAABKDBHfDBCTDA5VDAyXAAAEDA2bDA1jAABCAAAeDA4jAABCAAAeDBBXDA8bAAAYDBAdDA_lAADmAAAaAAAcAAAWDBGVDBFXAAAEAAEIAAD0DBNTDBMXDBLbAAAYAACMAAEeAABKDBgbDBVJDBUVDBTdAACyAACqAAA2DBfTDBefDBdVDBaXAAAEDBcdAACyAACqAAA2AABAAABGAAAQDELNDDWJDCnBDCAbDBnXAAAYDBtTDBqZAAAiDBsVAAG-AAAWDB5fDBwdAACyDB4VDBzlAAAKDB1nAABADB3jAAGIAAAeAAAWDB_VDB8ZAAAiDB-lAAAKAADmAAAWDCWVDCDTAAG-DCNfDCMdDCHpAAGKDCJXAAAEDCLjAAGIAAAeAAAcDCPXAAAEDCVpDCSZAADUDCUlAAAKAADmAACKDCmdDCffDCapAAGKDCeXDCdlAAGMAAAaAAAWDCjTDCiXAAGqAAAWDClpAAGKAACKAAAcDDFZDC2XDCrbAAAYDCtVAAAEDCvTAABGDCzfDCynAABAAABWDC1jAAF0AABCDDEVDC5TAABGDC7dAAC6DDDbDC-lAAAKDDCfDDBnAABAAABWAADmAAAcAAAWDDPbDDIXAAAYDDKdAACyDDOVDDNlAAAKAAEEAAAWDDVdDDUjDDTpAAGKAADoAAGEAAAcDDqXDDZbAAAYDDhfDDgTDDdVAAAEDDflAADmAAAaAACeDDpTDDodDDlVAAAEDDnjAAF0AAFQAAAcAACeDEKTDD9fDD4bDD3VDD0BDDxZAAAiDDzjAABCAAAeDD2jAABCAAAeAAAWDD8VDD7jAABCAAAeAAAWDEDdDECjDEBlAAG2AAEGAAAeDEJbDEIjDEHlAAG2AAEGAAAeAAAcAAEIDFvBDE8JDEpVDEcbDERXAAAEDETdAACyDEVTAAG-DEbjDEYlAAAKDEafAAGIAADmAAAeDEodDEfXAAAEDEnjDEifAAGIDEkTAAG-DEmpAAGKAACKAAAeAAAcDEtbDEsXAAAYAAAWDE7ZDE6nDE5XDE0fDEzlAAGMAAAaDE2TAAGqDE4jAAF0AABCAAAWAACOAAAQDFUbDE_XAAAYDFTTDFIfDFHVDFEdAACyDFGjAABCAAAeAAAWDFSnDFRjDFQVDFNdAACyDFPlAAAKAAEGAAAWAAAeAABAAAEIDFuTDFhfDFcVDFbZDFanAABKAACOAAAQDFgZDFfnAABKAACOAAAQDFtnDFsZDFrdDFmVAAC6DFqjDFplAAG2AAAaAAFQAAAcAAAQAABAAACeDGjZDGMVDFzdAAC6DGLnDGAfDF3TAABKDF5XAAAEDF_JDF-jDF9lAAAKAAGQAAAeAAEIDGKJDGDXAAAEDGJTDGIjDGHlAAAKAAGQAAAeAAIIAABSAABWDGWTDGVnDGUlDGRfAABKDGTjAAG2AACkAAAaAABWDGiJDGhXDGabAAAYDGgfDGflDGejAAF0AACkAAAaAACcAAAWAAD0DGrVDGqbDGppDGodAACyAAC0AAASAAAQAAA2DIenDHBDDG0ZDGxVAAAwDGzXAADWAAAWDG2bAABMDG6TDG5lAAFeAAFEDHAfDG_JDG-NAABAAAAQAACeAACADHbZDHITDHHlDHGjAAG2AABaAAFEDHWfDHRVDHMdAAC6DHOXAAAEDHQlAAAKAAFEDHVlDHUjAAG2AABaAAAaDHaXDHZVAAAEAAFKAAFGDIPBDIAVDHzbDHgXAAAEDHqTDHpjDHopDHlfAABCDHnlAAAKAAFEAAByAAAeDHyJDHxfDHwjDHvlAAAKAAFEAAAeAAFGAAEIDH5TDH4jDH3lAAAKAAFEAABaDH_fDH-JDH9NAABAAAAQAACeAACADIITDIHNDIGlDIFjAAG2AABaAAAaAAA2DIOJDINfDIMNAABAAAA2AAFKAAD0DIdNDIcbDITXAAAYDIXTDIWdAACyAACwDIbJDIafAABAAABQAAEIAACoAAAODImbDIhXAAAYDIlVDIkdAACyAAEyAAAWAADODPtDDMOhDKHBDJMZDItnAABWDI9JDI6NDIxLAAAODIzTAABGDI1pAAACDI3fAABSDI5bAAAAAACKDI8pAAACAAGYDJJfDJATAABQDJGNDJDpAAACDJFVAAAwAAD0DJIbAAAAAACODJLpAAACAACGDJ4NDJdJDJQnAABWDJSfAABSDJcTDJVVAADGDJbXDJYLAAAODJalAAGeAAAaAAAWAABKDJfnAABWDJzfDJuTDJjVAAC4DJlbAACaDJtXDJoLAAAODJsdDJrlAADmAAAaAAAcAAAWDJyVDJxpAABkAAGgAAD0DJ3TDJ2jAACiAAFQAABKDJ6nAABWDKAJDJ_VDJ-jAACiAABcAAA2DKGTDKFfDKEbAACaAAAQAABAAABGDLJJDKkNDKjLDKYTDKNfAABEDKPZAABGDKRnAAFSDKTVAADGDKXXDKWlAADcAAAaAAAWDKafAABEDKcpAAHcDKibDKfnAABMDKhZAAAAAABKAACKAAA6DK0ZDKxnDKwLDKpTAADaDKrbAAAADKtpAAACDKvfAABEAACKAAA6DKzbAAAAAACODLIVDK5nDK4bAABMAAAQDLHbDLGLDK9fAABEDLFpDLEdDLDjDLCTAAGSAABKAABcAACqAAASAAA6AAAQAAA2DL3TDLqfDLbNDLaLDLPVAAHKDLRbAAICDLTZAABYDLZXDLYdDLXlAADmAAAaAAAcAAAWAAA6DLhZDLenAABKDLgbAAAAAACODLpVDLknAAFsDLobDLnpAACKAAASAAAQAAA2DLwnDLvLDLupAACQAACGAAA6DL2NDL1LDL0pAAHcAACGAAA6AABADL7ZDL6bAAAAAACeDMNNDMGfDMFLDMEVDMBnAAFSDMDpAAHcAAGgAAD0AAA6DMMXDMLnDMKbAABMAACeAABKAAEIAABGDOkLDNZBDM2JDMTNAAAODMhZDMenDMXfAAHeDMZbAAAADMbTAAF-DMdpAAACAACKDMgbAAAAAACODMnnDMmVDMlbAABMAAAQAAA2DM1VDM0bDMrTAAG-DMzpDMydDMxjDMwfAAGIAABKAABcAACqAAASAAAQAAA2DM4NAAAODNInDNDZDNATDM9fAABKDM_pAAACAACGDNCbAAAAAACeDNHTDNGbAABMAAAQAABGDNOZDNNfDNMbAAAAAACOAABADNYTDNXfDNWbDNVVDNUpAACKAAASAAA2AAAQAABAAABGDNvnDNeJDNdpAACQAAEMDNufDNlTDNiZAABKDNkpAACQAAEMDNpZDNoVAAAwAAD0DNtVDNspAACQAAEMAAD0AAC8DOjNDOEJDN7ZDN0TAABGDN4fDN3jAAEaAAEODN6VAAAwAAEuDODVDN-TAADGDOCfDOBjAAEaAAEOAABKAAEqDOifDOPTDOKVDOJjAABCAAEODOOZDONpAAACAAEMAAEqDOhVDOSZAAAwDOgdDOfXDOelDOdpDOcrDObbDOajAABiAAEOAACeAABoAAEMAABmAAECAAD6AAD0AAC8AAHwDO8nDO7BDOqTDOppAACQAAByDO2fDOvJDOujAAE6AABaDO1VDOyZAAAwDO0pAACQAAByAAD0DO6JDO5bAABMAACCAABEAAA6DPsBDPrNDPaJDPLVDPCTAADGDPGfDPFjAAEaAABaDPKbDPJZAAAAAABKAACCDPZXDPYlDPRTDPQZAABGAADwDPXfDPWZDPVbAAAAAADOAADwAAFKAAAaAAAWDPqfDPlTDPgVDPfjAABCAABaDPklDPjXAADmAAAWAAAaDPpVDPoZAAAwAADaAAD0AABEAAFSAAA6DSbhDRMnDQnZDQEJDQDNDP0LAAFSDQCBDP3TAABGDP5VAAD8DP7fAABADQBXDP-bAABUDQAjAACiAABCAAAWAAA6AADCDQSTDQHfAABKDQNBDQMNDQLpAABkAACGAADCDQRLDQQNAAFSAADCAAA6DQmXDQXBDQWbAABUAACeDQdfDQcLDQbNAAFSAADCAAA6DQlbDQklDQjNDQiLAAFSAAA6AADCAAEGAACeAAEIDRLNDQ-JDQ7BDQ6VDQtLAAFSDQvbAABUDQ5dDQyTAAGcDQ4XDQ1fAABADQ3pAABkAACKAADWAAAcAAEsDQ9LAAFSAAA6DRKTDRHBDREfDRDVAAC4AAEsDRGpAABkAACGDRJLAAFSAAA6AAH4AADCDRuJDRtNDRaZDRVLDRSTAABGDRUpAAHgAAFcDRZBDRYjAACiAAFYAAA6DRsVDRfBDRejAACiAAFYDRrLDRqXDRpdDRmTDRljAAGSAAFYDRofAABEAABKAACsAADWAAA6AAEsAADCDSafDSHTDSGNDR9BDR0VAAC4DR8ZDR3bAACaDR7lDR6XAADmAAAWAAAaAAEsDSFLDSAZAABYDSEVDSDjAABCAAFYAAEsAAA6AADCDSZNDSYZDSXVDSWbDSPBDSOpAABkAAFcDSVLDSUdDSTpAAHgAAFcAAC2AAA6AACeAAD0AAH4AADCAAFUDVbBDUknDTPLDS0ZDSzNDSqJDSjTAABGDSlbAAAiDSnfAABADSppAADUAACKDSsbAAAiDSyTDSvfAABKDSxpAADUAACGAACeAADCDTONDS_JDS-VDS5TAAG-DS9XDS8dAAHYAACsAADWAAEsDTNTDTKfDTJVDTIXDTFbAAG6DTHdAAHYAAAcAADWAAEsDTMpAAHMAACGAAH4AADCDUDZDTYTDTTfAABKDTXJDTWNAABGAADCAABEDTufDTdJDTcNAABAAADCDTtXDTslDTrdDTqVDTprDTobDTnjDTmpAABiAAByAABaAACeAAFIAAD0AAEKAAFEAAEIDUCJDUBXDUAbDT_VDT-NDT9dDT8jDT7lDT6pDT5rAABiAAFIAAByAAFEAABaAAFCAADCAAFKAACCAAFGAABEDUjNDUaJDUZVDUYdDUJTAAGcDULfAABADUXXDUWbDUVrDUUjDUTlDUSpAABiAAByAAFEAABaAADYAACAAADWAACsAAEsDUiTDUhfDUgVDUfjAABCAABaAAEsAABEAAH4AADCDVaLDVZNDVAJDU1ZDUqTAABGDUufDUtjAAGIAAFYDU0XDUxbAAAiDUzpAADUAACKAAFgDU_VDU-dDU9jDU6TAAG-DU8fAAGIAABKAAFYAACsAAEsDVYfDVTTDVOZDVFbAAAiDVJVDVIjAABCAAFYDVNlDVMXAADmAAAWAAAaDVSVDVRjAABCAAFYAAEsDVXZDVWbAAAiAACeAAH4AAFUAADCAAFwDWfLDWeNDWdnDWKZDV1JDViTAABGDVkfAABADV0XDVzbDVyVDVxdDVwjDVvlDVupDVtrAABiAABoAAEMAABmAAEOAABwAAEuAAHaAAEQDWJfDV4TAABKDWIVDWHdDWGXDWFbDWEjDWDlDWCpDWBrAABiAABoAAEMAABmAAEOAACeAAEIAAEKAAD0AAC8DWSJDWRdDWOTAAGcDWQfAABAAABQAACsDWcTDWbfDWaVDWZrDWYjAABCAAEOAABoAAEsAAC8AAH4AABWAADCAAA6Dm2HDf5DDbGhDYZZDXGBDWnnAABWDW5JDW2NDWrLAAAODWtTAABGDWvrAABoDWxXAADWDWzfAABSDW1lAABmAADmDW4dAACsAACqDXDfDW8TAABQDXANDW_XAADWAAEIDXCdAACsAACqDXFdAACsAAE4DXenDXJXAADWDXVJDXULDXNNAAFSDXPTAADaDXRfAABEDXTlAAFeAADmAAAUDXdTDXYfAABKDXcLDXblAAFeAAEGAAAUAAEIDX8NDXrJDXqLDXjTAABGDXlXAADWDXnfAABEDXplAAB6AADmAAAUDXzfDXyLDXvTAABYDXxXAADWAAEIAAAUDX1XAADWDX7TDX6LDX5rAAB8AAE2AAAUAAEIDYKJDX_XAADWDYJLDYIVDYHjDYETAAGSDYGdAACsAACqAAAeAAAWAAAUDYYfDYTTDYOXAADWDYSVDYRjAABCAAAeAAAWDYXVDYWdAACsAACqAAD0AABADaFNDY-JDYtBDYenAABWDYgfAABSDYsTDYjXAAGsDYrVDYmLAAAODYodAABuDYqjAAGWAAAeAAAWAABKDY9LDYwnAAFSDY6TDYzfAABEDY1XAAGsDY5VDY4jAAGSAAAeAAAWDY8fAABEAABKAAAUDZuTDZbfDZQBDZDnAABWDZFXAAEQDZHdAABwDZPVDZKLAAAODZObDZNjAABCAAAeAAAcAAAWDZaLDZTXAAISDZZVDZWnAAFSDZYjAABCAAAeAAAWAAAUDZhnDZeBAABWDZgLAAFSAAAUDZtdDZmBDZllAABmAAEGDZsLDZrXDZqlAAB6AAEGAAEeAAAUAAE4DaAfDZ_VDZ2nDZzBAABWDZ1LAAFSAAAUDZ6BDZ5lAABmAAFADZ-LDZ9lAAB6AAFAAAAUAAD0DaEnDaDlAAFeAAEGAABKDalnDaIBAABWDakVDajbDaYJDaXLDaOlAAEcDaQfAABEDaSXAAA0DaWTDaVdAAC2AAC0AADmAAAUDaiTDaffDacXAAA0DaejAABCAAAeDahlAAEcAAEGAABGAAAQAAA2Da9JDa8bDa7pDa6dDarBAAHmDa5VDa4jDazTDawfAABCDayLAAGSAAAUDa3fDa2LAABEAAAUAABKAABcAAA2AACqAAASAAAQDbFTDbEfDbDbDbCpAACKAAASAAAQAABAAABGDeuLDcvBDb0JDbLNAAAODbdZDbWnDbPfAAHeDbRXAADWDbTTAAF-DbVlAAFeAADmDbYXAADWDbcVDbbdAACsAACqAAAWDbpnDboVDbnbDbifAAHeDbkXAAA0DbmdAAC2AAC0AAAQAAA2DbzbDbydDbxpDbuTAAGoDbwfAAHoAABKAAASAACqAAAQDcQZDcBnDb4XAADWDcATDb7fAABKDb9dAACsDb_lAAFeAAEGAAEIDcDNAAAODcPfDcMTDcHXAADWDcLVDcKjAABCAAAeAAAWDcOXAADWAAEIAABADcSNAAAODcknDcjTDciVDcdfDccbDcZXAAA0DcbdAAC2AAC0AAAQDchbDcglAAEcAAEGAAAQAAA2AABGDcuTDctfDcsbDcrVDcqpAACKAAASAAA2AAAQAABAAABGDdvnDdWTDc_fDc0ZAABKDc4NDc3lAAFeAAEUDc-VDc9bDc8lAAEcAAEUAAAQAAA2DdVJDdIZDdDdAACsDdFXAADWDdHlAAFeAAEUDdONDdLdAABuDdNlAAFeAAEUDdUVDdTbDdSlAAEcAAEUAAAQAAA2AABeDdkJDdbfDdalAAFeAAEUDdjXDdeZAADWDdiVDdhbAAA0AACaAAC4AAEYDdufDdpZDdoXAADWAAEIDdtVDdsdAAC2AAEKAAD0AABeDetNDeGJDd7ZDd0TAABGDd4fDd3lAAGOAAEUDd6XAADWAAEYDd_TDd-XAAGsAAEiDeFfDeEVDeDlAAGOAAEUAAD8AABKDesfDeXTDeQZDeLXAADWDePbDeOrAADMAAESAABUDeWVDeVbDeUjAABCAACiAABUAAD8DebZDeaXAADWAAEIDerVDeqXDepbDeodDenlDempDelrDekjAABiAACiAAESAABkAAEUAAEKAABUAAEIAAD0AABeAAH2DfEnDezTDeylAAFeAAFEDe3fDe2lAAFeAAFEDfDJDfCBDfBXDe8ZAADWDfAbDe_VAAA0AAFKAACAAAFGAAAUAABEDf4BDf3NDfkJDfRXDfKZAADWDfMTAAGsDfQfDfPlAAGOAAFEAABKDfjVDfijDfXTDfWdAABuAAEyDfhfDfgdDffrDfcZAACsDfelAAGOAAFEAAE8AAEyAAFGAAAeAAAWDf2fDfvTDfqVDfpjAABCAABaDfuXDftlAADmAAAaAAAWDf1VDf0ZDfzXAADWAAEIAADaAAD0AABEAAFSAAAUDklnDjQZDgxhDgMJDgLNDgALAAFSDgKBDgDTAABGDgFXAAECDgHfAABADgJlAABmAADmAAAUAAAoDgcTDgPfAABKDgXBDgWNDgTdAAD6DgVlAABmAAEGAAAoDgbLDgaNAAFSAAAoAAAUDgwVDghBDggXAAECAAEIDgnfDgmNDglLAAFSAAAUAAAoDgvbDguXDgtLDgsNAAFSAAAoAAAUAAEIAACeAAD0DihBDhuLDhLJDhKNDg3TAABGDg5fAABADhDXDhAbDg9VAAAGDg_jAAFOAABCDhCdAAF2AAAcDhJVDhIpDhHlAAAMAADmAAFMAAAWAAAoDhlTDhOfAABKDhkNDhZXDhWbDhTVAAAGDhVjAAFOAAFQDhYdAAF2AAAcDhjjDhcdAAF2DhilDhhpDhgVAAAMAAAWAACGAAEGAAAeAAAoDhtVDhsNDhrXDhqbAAAGAACeAAEIAAAoAAD0Dh2TDh1NDhyJAABGDh0fAABKAABEAAAoDiOfDh7JDh6NAABAAAAoDiNVDiMNDiLXDiKdDiJbDiIjDiHlDiGpDiFrAABiAAFIAAByAAFEAABaAACeAAEKAAEIAAAoAAD0DigJDifVDiebDidXDicpDibjDiadDiZlDiYrAABiAAFIAAFEAAFCAABaAAByAAFGAACCAAFKAABEDjPNDjOLDi5JDimTAABGDiofAABADi4XDi3bDi2VDi1dDi0jDizlDiypDixrAABiAAESAABkAAEUAACiAAEWAAC4AACaAAEYDjNfDi8TAABKDjMVDjLXDjKbDjJdDjIjDjHlDjGpDjFrAABiAAESAABkAAEUAACiAAEKAACeAAEIAAD0AABeAAAUAAAoDkkNDkPBDj0JDjXhDjWdAAD6AAEkDjhLDjgXDjfbDjcTAAGqDjeVAAIaAAAwAAAAAAEmDjzVDjybDjlTAAHiDjxXDjwpDjvrDjudDjtjDjslAABiAAFEAABaAAEkAAFIAAACAAEmAAAAAAAwDkOTDj5hDj4dAAD6AAEkDkFfDkEVDkDbDkALDj_XAAIaAAEmDkCpAACKAAACAAAAAAAwDkNLDkMVDkLbDkKXAAIaAAEmAAAAAAAwAABEAADgDkjLDkShAAFSDkaJDkZdDkWTAAGcDkYfAABAAABQAAEkDkiTDkhfDkgpDkfbAACKAAAAAAACAABeAADgAAAUAAAoDl_hDl-NDlRZDk2JDkxLDksTAABGDkufAABEDkwpAAHgAACQDk1BDk0lAABmAAFoAAAUDlQfDk_TDk8BDk7dAABwAAFkDk-LAABYAAAUDlPVDlOdDlFBDlEpAAHmAACQDlNbDlMXDlLpDlKLAAHgAAAUAACQAAEIAABMAAEKAAD0AAFWDltJDlYBDlXdDlWpAAHmAAACAAEkDlsLDlrVDlqbDldfAABEDlpXDlodDlnpDlmrDllTDlkjAAGSAAE6AABKAAFmAAACAAEkAAEmAAAAAAAwAAAUDl9fDl8TDlzBDlydAABwAAEkDl7LDl6bDl5VDl4pAACKAAACAAAwAAAAAAAUAADgAAFWAAAoDm1LDm0BDmzNDmcZDmHJDmGdAAF2AAFkDmbfDmWTDmVbDmQXDmNVAAAGDmPlAADmAAAaDmUjDmTVAABCAAAWAAAeAABMDmaVDmZdAAF2AAEKAAD0AAFWDmoJDmndDmmXDmhTAAGqDmlfDmkpAAHoAAACAABKAAEmAAEkDmyfDmxTDmwbDmvVDmupAACKAAACAAAwAAAAAADgAAFWAAAoAABWAAHuAADs"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model06801
