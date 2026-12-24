module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel09065MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 2032, 2032, 1408, 1664, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 148, 152, 164, 168, 257, 258, 276, 280, 324, 328, 513, 514, 548, 552, 580, 584, 1025, 1026, 1044, 1048, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [257], [258], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨390, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12480, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨325, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12614, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨20800, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨20485, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨24582, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24960, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨811013, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨20497, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨811025, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨402, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨337, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨20678, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨329, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨69952, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨12626, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨37192, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨135496, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨798720, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1585472, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1310725, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311040, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572870, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨12618, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨13154, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1573504, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨37696, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨136000, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4456768, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨17039680, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359616, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8651584, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨33817408, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15728700, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [148]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1597440, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨786435, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨646, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨865, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨53481216, ⟨[(2,4,8), (3,4,8), (2,6,8), (3,6,8), (2,4,10), (3,4,10), (2,6,10), (3,6,10)], [276]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1158, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨34078734, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨17301510, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2190, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨2621446, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨12291, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨787589, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨788621, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17039365, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨33816589, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2359301, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨787077, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨26764, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨25728, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨34103308, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨17326080, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2646020, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨25220, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨24899, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨808064, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨809100, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨33837068, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨17059840, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2379780, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨807556, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨24594, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨24842, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1585157, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1331200, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨806918, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨25378, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨74051, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41795, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨140099, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1573187, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨24610, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨811328, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2097505, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨74112, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2138496, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2236800, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1573248, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨17051654, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨33828878, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2371590, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨3169, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨132193, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨33555553, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2145, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨41185, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨139489, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨786624, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4743168, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨2646272, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8938240, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4731200, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17314112, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2634048, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨8926016, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1323014, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨786770, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨786762, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨787298, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12933, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1324160, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨139904, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4718915, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1323648, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨17301827, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2621763, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8913731, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1572882, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572874, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨14477, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨13445, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1335299, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨73746, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨73994, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨22604, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨21568, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34099404, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨17322176, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2642116, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨930, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1311107, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨34148544, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨71744, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨21060, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33837088, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨67653, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1093, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨17301701, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨34144453, ⟨[(2,6), (3,6), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2621637, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2125, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨34078925, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33816625, ⟨[(2,5), (3,5), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨581, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨394, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨20867, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨813132, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨812096, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨69897, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨75904, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34152448, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨811588, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨17313797, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨34091021, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2633733, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨24773, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨787526, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨788558, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14434, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨1310729, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨14414, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨13382, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨787014, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12870, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨21281, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1593347, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17064128, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨33841356, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2384068, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨17039558, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨33816782, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨2359494, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨67718, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨33882310, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨837702, ⟨[(2,5), (3,5), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨34127878, ⟨[(2,5), (3,5), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨12689, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2109857, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1323392, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨1091139, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1189443, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1573955, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41539, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨139843, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨1573443, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨43075, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨141379, ⟨[(0,7), (1,7), (0,8), (3,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨3672131, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨40994, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨139298, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3809280, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨3670050, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨3710976, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨249660, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,8), (3,4,8), (2,6,8), (3,6,8), (2,5,9), (3,5,9), (2,6,9), (3,6,9)], [148]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨74819, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1105, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1311808, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1049169, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1122883, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨1311296, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨856448, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨3221571, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3147857, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨3409984, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2621824, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨3547139, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3407905, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3186706, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨3448835, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1310737, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1384451, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1073162, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨585, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨609, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨1069632, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨63160320, ⟨[(2,5,9), (3,5,9), (2,6,9), (3,6,9), (2,5,10), (3,5,10), (2,6,10), (3,6,10)], [548]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8663432, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4469120, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨41352, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨17052032, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨33829256, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4718976, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨8913288, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨17301888, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34079112, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8913792, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨41856, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨34079616, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8651088, ⟨[(2,5), (3,5), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1049738, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨926784, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨827728, ⟨[(2,5), (3,5), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨860480, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨33817664, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨926024, ⟨[(2,4), (3,4), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨33816904, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8925512, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨34091336, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨70787, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1118851, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1087107, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨37507, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1185411, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨135811, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1311875, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311363, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3217539, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨39043, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3444736, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨137347, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3543040, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨3410051, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1380352, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨1310918, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨34091525, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4730885, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8925701, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨135685, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨37381, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨69637, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8651269, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨926213, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4456453, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨827909, ⟨[(2,4), (3,4), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨860165, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨33817093, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1310930, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1310922, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3408098, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨811809, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨811273, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨845888, ⟨[(2,5), (3,5), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2678784, ⟨[(2,5), (3,5), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨9200192, ⟨[(2,5), (3,5), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2359872, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨787018, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1347592, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2621641, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2621450, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨787081, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17063939, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨8675331, ⟨[(2,5), (3,5), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4481027, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2416643, ⟨[(2,5), (3,5), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨57354, ⟨[(2,5), (3,5), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨8675520, ⟨[(2,5), (3,5), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4481216, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2416832, ⟨[(2,5), (3,5), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573061, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2371968, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨8663936, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1069065, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3166241, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨20513, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1593536, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨139278, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8663054, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨4468742, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨40974, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨650, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1642499, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3183747, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3706883, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3282051, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [129]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3805187, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1574016, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨3672192, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨8912910, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4718598, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1646592, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1613832, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨2412544, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses044 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20690, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨8671232, ⟨[(2,5), (3,5), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4476928, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2359498, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨53450, ⟨[(2,5), (3,5), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨674, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨806930, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨839690, ⟨[(2,5), (3,5), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses045 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787538, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨21088, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1585169, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1585161, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3682337, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3422336, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨786758, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨823688, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses046 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨921992, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1335488, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1323026, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1323018, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3420194, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨1586240, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1585728, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨3684416, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses047 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787361, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨786833, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨135181, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨786821, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2674880, ⟨[(2,5), (3,5), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨53824, ⟨[(2,5), (3,5), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨53257, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1384640, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses048 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3449024, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨3547328, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8934147, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4739075, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2642179, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8933379, ⟨[(2,5), (3,5), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2674691, ⟨[(2,5), (3,5), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2359305, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses049 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573073, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨3670241, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨8651651, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨4456835, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2359683, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨807714, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨823814, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨922118, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses050 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34079238, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨856070, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨8913414, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨921614, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2384131, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3707072, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨3805376, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043 ++ witnesses044 ++ witnesses045 ++ witnesses046 ++ witnesses047 ++ witnesses048 ++ witnesses049 ++ witnesses050

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A3ANAWXBAGKlACNDAAGnAABKABMbAAJPAAAAAArRAAMZAABcAAOpAAAuAAqTAARFAAAGAATLAABOAAVdAAB2AAXHAAAeAAZJAAAaAAbrAABAAAdfAACSAAfjAACUAApVAAihAACQAAkzAABEAAmtAAA8AAovAABCAABGAAJYAAA2ABLpAAuZAABcAAwTAAGEABKrAAzFAAAsAA1dAADoAA3XAAGMAA5HAAE0AA7VAAF-AA9JAAGYAA_LAAGSABJvABIzABDfAAGWABFhAAGaABHjAAGQAAF4AAG2AAGyAAGOAACkABOPAAAAABqRABRpAAAuABpTABUFAAAGABodABXZAAAKABZrAABAABbLAABOABdHAAAeABfJAAAaABnfABmhABjtAAA8ABlvAABCAABGAAJgAAF2AABIAAA2ACMpACLdABuZAACKABwTAAGEACKrABzFAAAsAB1HAAE0ACJzAB4VAAF-AB6XAAGMACIfACHhACGvAB_JAAGYACFjACEtACDxAAGkAAG0AAGwAADUAAGyAACeAAGqAAG2AAGOAAAQAACkAD_FACQRAAAGADGPACpbACUnAAC4ACWdAAEsACYpAAAsACaTAAEUACoHACdXAAEOACfVAAEGAChrAABmACnLACkzAABkACmxAABiAABQAAF0AADiACrnAAC4ADDdACuZAAAMACwpAAAsADCHACzrAABmADBLAC2TAAEUAC4VAAEGAC6XAACyAC8zAABkADAhAC_xAABiAABQAAEiAAF0AADiADFpAAAsAABIADITAAEUADibADfnADMZAAAoADOpAAAsADQdAAASADeHADdLADUVAAEGADWXAACyADYzAABkADarAABmADcxAABiAABQAAD4AAEWADhpAAAsAAA2AD-dADlZAAAMAD9HADopAAAsAD8nAD7LADsVAAEGADurAABmADwXAACyAD6fAD5hAD4jAD1zAABkAD3xAABiAABQAACiAACeAACgAAD4AAA2AAEWAAAQAFFRAFCnAEhbAEEPAAC4AEGZAAAoAEgTAEJpAAAuAELdAACaAENHAAAeAEfVAEQLAABOAESJAAAaAEUzAABEAEWrAABAAEYhAAHGAEeXAEbtAAA8AEdvAABCAABGAABYAABSAABMAEjPAAC4AFBTAEmHAAAeAFAdAEpZAAAKAErLAABOAEtpAAAuAE_VAEwJAAAaAEyrAABAAE-fAE9hAE8jAE3zAABEAE5tAAA8AE7vAABCAABGAAFwAADqAAFuAABSAAAOAABMAFEpAAAuAAAwAGJPAFInAAC4AFobAFnpAFMZAAAEAFmrAFPTAAGEAFRdAAKIAFTLAAGSAFVHAAE0AFlzAFYVAAF-AFaXAAGMAFkvAFdJAAGYAFffAAKmAFhhAAKkAFjjAAKoAAF4AAJcAABUAABaAAAwAGIdAGHpAFsZAACKAFuHAAE0AGGrAFxLAAGSAFzTAAGEAGFzAF2JAAGYAGEfAGDhAGCjAGBvAF8VAAF-AGAtAF_xAAGkAABWAAJeAAJcAAFwAADqAAFuAABUAABaAAAwAAAOAAACAL6ZAILDAGObAABcAHKnAGRPAAAAAGrRAGUdAAAKAGWFAAAGAGqTAGZpAACWAGbHAAAeAGdLAABOAGfhAAAgAGpXAGiJAAAaAGktAADWAGmvAADeAGorAADcAABGAABqAAB0AHJdAGuFAAAMAGwpAAFAAGyLAAJAAHEfAG1rAAKyAG3TAAKgAHDhAHCjAG7JAAAUAG9tAAKsAG_HAAKiAHBvAAKwAABGAACiAACeAHIrAHHHAAIiAAGqAACgAAAQAHMPAAAAAHqRAHPdAAAKAHnTAHSFAAAGAHUHAAAeAHmpAHXLAABOAHZJAAAaAHbhAAAgAHlzAHkXAHjrAHiVAHhxAABQAABwAABsAAByAABqAABuAABIAHpFAAAGAAB0AIKdAHxTAHuFAAAMAHwpAAGiAACkAIJpAH0HAAI8AIIhAH3FAAAMAH5LAAJAAIHfAIGvAIFzAH-JAAAUAIEjAIDtAICxAAGkAAG0AAGwAADUAAG2AAGyAAGqAACeAAA2AAAQAJ1FAJCbAInnAIQPAAAEAISRAAAGAIUTAAEUAIWdAAAMAIYpAACIAImHAIlLAIcXAACyAIeVAAEGAIgzAAEoAIixAAEmAIkrAAEqAABQAAD4AAEWAIpPAAAEAIrRAAAGAItTAAEUAJBHAJApAIxdAAAMAI_LAI0XAACyAI2VAAEGAI-tAI9JAI8rAI7vAABGAAG4AAGOAAAYAAGwAAD4AAA2AAEWAJEdAAAMAJGRAAAGAJ0PAJdnAJcHAJLTAAEUAJbLAJOXAACyAJQpAAI2AJSzAAEQAJUrAAEMAJaJAJXVAAEGAJZxAAEIAABQAACEAACOAACGAJzHAJgTAAEUAJyLAJjXAACyAJxpAJmVAAEGAJohAAH8AJwJAJvrAJutAJtvAABGAAC-AAC6AAC8AACEAABIAACOAACGAAAQAK7nAKWbAKTRAJ6PAAAEAKSTAJ9dAAAKAJ_pAAAqAKBHAAAeAKDLAABOAKFhAAAgAKRVAKIJAAAaAKQXAKLtAADAAKNvAADGAKPrAADEAABGAABYAABSAABMAKVPAAAEAAACAK2PAK1dAKaRAAAKAKcpAAJCAKeLAAJAAK0fAKhHAAKiAKzhAKyjAKlJAAAUAKnrAAKeAKpxAAD0AKrTAAKgAKtVAADwAKvXAAD-AKxzAAD8AABQAAFwAADsAAFuAAAOAK6RAK5dAAAKAAAOAAACALZRAK-dAAAKALYbALBPAAAEALDHAAAeALXTALWpALHLAABOALJJAAAaALVXALUrALNhAAAgALTzALSVALRxAABQAABWAABSAABUAABaAABYAAAwAABMAAAOAL5PALcbAAAEAL4dAL3pALgHAAI8ALiLAAJAALkTAAGiAL2hAL1rAL0fALzjALyvALxzALsJAAAUALwtALvxAAGkAABWAAJeAABUAAJcAAFwAAFuAABaAADsAAAwAAAOAAACAPeDAOhbANMnAMFRAMAPAAAAAMCdAAB2AMEpAACWAACKAMhpAMIFAAAwAMKdAABIAMMTAAFmAMgrAMPLAAF0AMRHAADiAMTXAAFsAMVJAADgAMfzAMYhAAEiAMaVAAFgAMcfAAF2AMejAAFyAAF4AAB8AACAAMlFAMkdAAAOAACKANLdAMoLAACYANAfAM_hAMsPAAAAAMuJAACEAMwrAAIWAMyTAAFiAM0XAAFoAM2tAAC6AM4HAAIuAM6VAAF6AM8xAABwAM-zAAEiAABQAAHuANKhANDPAAAAANFJAACEANJrANIHAAIiAAIeAAHmAAHuAACKANOPAAAAANwRANRdAAB2ANtTANULAABOANspANXFAAAGANZfAACSANbhAACQANdjAACUANfHAAAeANhJAAAaANrzANqrANpVANoXANnxAABQAAB-AAB6AAB4AACAAAB8AACKANvFAAAGAACCAOUdAOTpAN6TAN1HAAGcAN3LAACYAN5hAAGCAAGGAN8HAAGcAN-LAACYAOShAOBJAACEAORvAOQzAOFFAAAOAOPfAOIXAAFoAOOjAONtAOMxAAGkAAG0AAGwAAKGAAKEAAG2AAGyAAGGAACkAOgpAObTAOYHAAGeAOafAAFiAAKEAOfFAOeVAAEGAAB4AACCAACKAPdnAOkPAAAAAO-RAOnpAACWAOpFAAAGAO9dAOsrAADcAO8TAOvLAABOAOxHAAAeAO7fAO0JAAAaAO6hAO3tAADWAO5vAADeAABGAAHuAAHmAADYAACKAPcpAPBFAAAwAPbdAPETAAFmAParAPHHAADiAPJXAAFsAPZfAPYhAPXvAPOVAAFgAPWjAPVtAPUxAPTzAAGkAAGuAAGsAAGoAADUAAGmAACeAAGqAAI4AAAQAAFaAAAoASMFARTbAQIPAPnnAPkdAAEsAPmpAAI2AACKAPpdAAEsAQBLAPsRAAAGAQApAPvTAAEUAPxXAACyAPzVAAEGAP1fAAC0AP_HAP-tAP9JAP8rAP7vAABGAAJoAAJkAAJyAAJqAAJ0AACKAQHpAQERAAAGAQGTAAEUAALAAACKAQ6nAQfdAQMRAAAGAQOpAABIAQeHAQRTAAEUAQdLAQUVAAEGAQWXAACyAQYrAAByAQazAABuAQcxAABwAABQAAD4AAEWAQ5pAQiTAAEUAQkRAAAGAQ4LAQ3HAQoXAACyAQqVAAEGAQsfAAJiAQ2rAQvhAAJgAQ1tAQ0JAQzvAABGAAJoAAAYAAJqAAJkAAEWAAD4AACKAQ8RAAAGARSHAQ_TAAEUARRpARQLARDVAAEGARPdARGXAACyAROtARNvARMJARLrAABGAAGOAAAYAAG4AAGwAAB4AAD4AAA2AAEWARvPARunARXpAAI2ARtHARaRAAAGARsdARdrAAEMARrLARgTAAEUARiVAAEGARkXAACyARqhARnzAAEKARpxAAEIAABQAAHuAAKOAACKAAKMAAAoARxRAAAGASLnASKHAR1TAAEUASJLASIpASHdAR6XAACyASGhAR9VAAEGASFrASEtASDvASCJAABGAAAYAAI6AAGoAAI4AACeAAAQAADYAAD4AAEWAAAoAVObAUJnATWPASVRASSdAAAQASUpAACkAACKASvpASYdAABIASurASbLAAK4ASdHAAIgASfJAAK2AStzASihAAEiASkTAAA2ASmVAAJYASoXAAJaASqfAAF2ASsjAAFyAAF4AAB8AACAATVdAS8LASzVAABsAS1fAAC0AS3TAAGgAS7rAS6HAAIgAAIeAAHmATErATDhATAHAAIgATCfAAIWAAIeAAHuATUhATHVAABsATTfATSjATLTAADUATNxAABwATPXAAEgATRzAAEiAABQAAHqAAHmAAHuAACKATwdATvRATuTATbpAABIATdLAABOATfHAAAeAThrAAC8ATtVATkJAAAaATsfATrhATotAAC6ATqvAAC-AABGAAHuAAHmAABSAABMAAACAUIpAUHTAUGRAT1LAABOAT3HAAAeAUFrAT6JAAAaAUEzAT9hAAEiAUDXAUCVAUBxAABQAAB-AABSAABYAAB8AACAAAACAABMAACKAU1PAU0dAUZTAUOHAAGeAUYpAURLAAGgAUTRAAAQAUXrAUWjAADUAALMAABaAAAwAUzpAUcRAAAQAUyjAUfLAAC2AUxrAUwhAUvvAUuzAUlVAABsAUnXAAEgAUtfAUstAUrxAAGkAABWAAJeAALCAALGAALKAALIAABaAALEAAAwAACMAVNRAVMTAU5HAAAeAVLdAVKpAU9LAABOAU_JAAAaAVJrAVIXAVHxAVGzAVFVAABQAABSAABUAABWAABYAABaAAAwAACMAABMAAACAWWnAV5PAV4pAVTRAACkAV3dAVeHAVZLAVYrAAIgAACqAVbJAAK2AVdrAAIgAACqAVkLAVhVAAJYAVjrAAK4AACqAVmJAAK2AV2fAV1hAV0jAVzrAVytAVxvAVwxAVvzAAGkAACoAACmAAJGAAJIAACqAAFwAADqAAFuAAAOAADIAWVRAWUdAWTpAWSTAV_LAABOAWBHAAAeAWDJAAAaAWRXAWQfAWPjAWOxAWNzAWMVAWLrAABQAACqAABSAACoAACmAAFwAAFuAABYAABMAADIAAAOAAACAAAoAm7lAc0ZAYhRAXSbAWdnAAAoAWfPAAAEAW3DAWidAAAKAWkpAAAuAWmFAAAIAW2TAWpHAAAyAWrLAAA0AWtrAABAAWvJAAAiAWxhAAAgAWztAAA8AW1vAABCAABGAAA2AW5pAAAuAXRTAW8dAAAKAXQFAXPHAXArAABAAXCzAABEAXEfAAAkAXGjAAAmAXIhAAAgAXKvAABCAXMtAAA8AXOxAAA-AAGkAADiAAAwAAA2AXUdAAAKAYenAXxDAXYPAAC4AXaFAAKCAXwTAXdpAAAuAXfHAADMAXhJAADKAXjrAABAAXlhAAAgAXvXAXozAABEAXqtAAA8AXsvAABCAXuLAADOAABGAABqAAB0AXzPAAC4AYPTAX2pAAAuAYOHAX5fAAAkAX7hAAAgAYNJAX-jAAAmAYMLAYBzAABEAYDvAABCAYLFAYGrAABAAYItAAA8AYKxAAA-AAGkAAAOAACYAACEAAGcAYdHAYcFAYTpAAAuAYbLAYWhAAAgAYaJAYZjAAAmAADUAACEAACYAAAOAAJMAYgpAAAuAABIAahPAZodAYlbAAAEAZNDAYonAAC4AYqpAACKAYsFAAAcAY0rAYvTAAIaAYxfAAJkAYzHAAJsAAJiAZMfAY3TAAKgAZLhAY6VAADwAY8xAAB-AY-XAAD-AZKzAZBHAAJuAZDJAAJmAZFLAAECAZHtAAJqAZJvAAJoAABGAABQAAJgAAF2AZPnAAC4AZRpAACKAZnFAZUrAACAAZmHAZlLAZYzAAB8AZkhAZbTAAEAAZdXAADuAZjJAZgVAADwAZixAAB-AABQAADgAAEiAAF0AADiAAAwAZqbAAAEAaIDAZtnAAC4AaHpAaGrAZxFAAFMAZzHAAIMAZ1TAAGEAZ3hAAHuAaFzAZ6VAAF-AZ8JAAIKAZ-LAAIOAaAXAAGMAaCfAAHmAaEjAAHqAAF4AABuAAC8AABIAaKnAAC4AagpAafFAaerAaPhAAHuAadHAaSTAAGEAacLAabJAaWfAAHmAaatAaZvAABGAAC-AAC6AACEAACOAACGAAC8AAAOAABIAbvnAbMDAalbAAAoAbLdAaoFAACMAaqpAACKAawTAatrAAIaAavfAAKgAACgAbKfAazrAAJkAa1VAADwAbJhAbIjAa5xAAB-Aa7XAAD-AbHzAa-HAAJ0AbAJAAJyAbCLAAECAbEtAAJqAbGvAAJoAABGAABQAACiAACeAAG6AAAQAbObAAAoAbudAbVTAbSpAACKAbUFAAEAAAACAbtHAbsFAbrLAbapAACKAbcrAACAAbezAAB8AbqfAbphAbiXAADuAbojAblVAADwAbnxAAB-AABQAACiAACeAACgAAD4AAACAAEWAAAQAcVDAcQbAcPpAb0dAACKAb2FAADIAcOrAb5TAAGEAb7fAAHmAb9hAAHuAcNzAcALAAKOAcCVAAF-AcEHAAKMAcMvAcHJAAKKAcJXAAGMAcLjAAHqAAF4AAGyAAG8AAGOAACkAcUdAcTpAACKAACkAAAQAczpAcYdAACKAcybAcxFAccTAAGEAcwHAcvrAcuLAchfAAHmAcjhAAHuActzAcmVAAF-AcsJAcrtAcqvAABGAAG4AAGwAAAYAAG8AAD4AAGOAAEWAAACAAAQAACkAkADAfZnAd-FAc5PAAC4AdXbAc8dAAAOAc-RAAKCAdUHAdBpAAAwAdDTAAE6AdTLAdGVAAEuAdIrAABaAdKfAAFuAdMjAAFwAdOzAABUAdQxAABWAdSXAAEwAABQAAE-AdWpAAAwAAI8AdZRAAKCAdbTAAE6Ad9dAderAABaAd8fAdhVAAEuAdvHAdkXAAEwAdmpAAAwAdozAABUAduhAdtjAdsxAABWAABQAACiAACeAd7hAd6jAdzpAAAwAd1xAABWAd3XAAFSAd5zAAFUAABQAACiAACeAACgAAAQAecRAeBPAAC4AeFbAeEdAACaAAAMAebTAeIHAADMAeKpAAAuAeadAeNJAADKAePrAABAAeZhAeSzAABEAeULAADOAeWtAAA8AeYvAABCAABGAAH8AAAMAADQAfIbAfHdAegpAABIAeiPAAC4AeoHAelTAAIcAenfAAIuAAH6AfGhAerJAACEAfFjAeuLAACYAewVAAEcAe4TAezrAAIaAe1tAAC6Ae3vAAIYAABGAfEfAe7rAAIWAe9tAAC6Ae_XAAIUAfBxAABwAfDzAAEiAABQAAH6AAKaAAEeAAAMAfKPAAC4AfYTAfNHAAIcAfXdAfWhAfRrAAIaAfVVAfUJAAJ2AAFWAADmAACeAAAMAADQAiPbAggPAgDdAfeRAAAQAfgFAAAOAfipAAKIAfuTAflHAAJMAfnLAACYAfthAfqJAACEAfsjAADUAAKaAAEeAgCfAfxHAAIuAgBhAf0LAACYAf2JAACEAgAjAf5VAABsAf7rAAI0Af9tAAIyAf_vAAIwAABGAAH4AAEeAAH6AgHRAgGFAAACAAAMAgfFAgKpAAHwAgeHAgNTAABMAgdLAgQzAAFKAgSXAABYAgUrAAFMAgWfAAFuAgYjAAFwAgaxAAFIAgcVAABSAABQAAE-AAI8AAAMAhSRAg1dAgkpAAAuAg0TAgnHAACGAgpLAACOAgrrAABAAgtFAAAOAgvJAACEAgxtAAA8AgzvAABCAABGAAA2Ag3pAAAuAhRHAhQFAhPLAhOTAg9zAABEAg_rAABAAhBfAAFuAhDjAAFwAhNJAhGhAADqAhIvAABCAhKtAAA8AhMxAAA-AAGkAAAUAAA2AAJAAAAMAAI8AhydAhxpAhWHAAGcAhYTAAGEAhaFAAAOAhwhAhvjAhuzAhfLAACYAhhJAACEAhtvAhkVAAF-AhsrAhrfAhqtAhpxAAGkAAG0AAGwAAH6AAGOAAGyAAG2AAH4AAEeAACkAiOpAh1TAAGEAiNFAiGHAiFLAh6fAAFuAh8jAAFwAiEJAiDrAiCtAiBvAABGAAG4AAGwAAGOAAAUAAE-AiMLAiLzAiKfAAFuAAKiAAG2AAE-AAAMAACkAjFPAioFAiTpAAHwAiVRAAACAindAimHAiZrAAFMAibzAAFKAidTAABMAilhAigXAABYAiiVAABSAikxAAFIAABQAAEiAAJ8AABIAjEpAirRAAAuAjDdAiuTAAGEAiwHAAIMAjCzAjBhAjAjAi1VAAF-Ai_rAi-fAi9tAi8vAi7xAAGkAAEmAAH2AAH0AAH6AAEqAAH4AAEeAAEoAAAMAACIAjlRAjIpAAAuAjkFAjjdAjMrAABAAjiTAjPzAABEAjhhAjgHAjfJAjUvAABCAjeLAjdVAjcXAjbfAjajAAF4AAFyAAF2AAJaAAJYAAJ-AAJ6AAJ8AAEiAAA2AABIAACIAj_pAj-dAjpTAAGEAj9FAj8rAj7hAj6zAjvVAAF-Aj5vAj4fAj3tAj2jAj1xAAGkAAG0AADUAAGwAAG6AAG4AAG8AACeAAGOAADQAAAQAACkAm6bAkxPAkEnAAC4AkadAkHpAAKIAkZFAkKRAAAQAkMrAAFGAkYHAkPzAAFEAkRTAAB0AkTXAABqAkVVAABsAkXxAAFCAABQAADiAAAwAkwpAkdRAAAuAkvFAkurAkhTAAGEAktvAksLAklhAAKkAkrHAkqJAkptAABGAAKsAAAUAAEeAAE-AAKqAAKuAAAMAAFAAl9nAleRAk1dAACaAlVTAk4pAAAuAlUHAk7rAABAAk9hAAHGAlTVAlAzAABEAlCjAAHCAlSXAlRFAlQJAlHvAABCAlPLAlKfAAHEAlMtAAA8AlOxAAA-AAGkAAI-AAAUAAAMAAHiAAHSAAI8AlXpAAAuAldFAlcHAlbjAAHKAAHcAAI8AAAMAl8dAljTAliFAAEkAAACAl7FAlmpAABIAloVAAEcAl6HAl5fAl4jAl3hAluzAABuAlwXAAEaAlyrAAByAl2LAl1xAABwAABQAAD4AAHSAAHaAAHWAAEWAAACAAEYAmdRAmApAAAuAmcTAmDrAABAAmbFAmadAmZVAmYHAmJzAABEAmXXAmWJAmNvAABCAmVLAmUfAmThAmSjAAF4AAJWAAJOAAJSAAF0AADgAAJaAADiAAJYAAFAAAAwAAA2Am5pAmgTAAGEAm4FAm3dAm2HAm1LAmmVAAF-Am0rAmpXAAGMAmzfAmyjAmxtAmwvAmvJAABGAAAYAAG4AAGwAAHcAAHYAAGOAAD4AAEWAAEYAAACAACkAABcAwbZAp2bAo5nAnkRAnBPAAAEAnHDAnEFAAAIAnGpAAAqAAAsAnJpAAAqAnjFAnMdAAAKAniHAnhTAnQfAAAkAnShAAAgAnUjAAAmAnWvAADGAnYrAADEAnazAAHQAngJAndtAADAAnfxAADCAAGkAAGYAAHgAAE0AAAsAoeDAoBFAnodAAAOAnqpAAAwAoAHAntPAAAEAnvrAABaAn_LAnyXAAEyAn0zAABUAn2fAAFuAn4jAAFwAn6TAAE8An8xAABWAn-VAAE4AABQAAGSAAE0AodpAoEdAABIAocrAoHPAAAEAoJHAADiAoLLAAF0AoNhAAJgAoPJAADgAobzAoSTAAKSAoUVAAKQAoWXAAKUAoYfAAF2AoajAAFyAAF4AABkAABmAAAsAogPAAAEAo4pAo3FAokdAABIAo2rAonTAAKSAo1HAo0LAorfAAF2AothAAJgAoztAoyJAoxvAABGAAK6AAAYAAK8AAD4AAEWAAK-AAACAAD6Ap1DAo8PAAAEApYRAo_FAAAIApBHAAAyApXTApELAAA0ApWpApHdAAAKApVrApKJAAAiApUzApTXApOhAAAgApSVApRxAABQAABiAABeAABgAABkAABmAAAsAABoAp0FApxHApcdAAAOApwpApfTAAE8ApvLApiXAAEyApkfAAFuApmjAAFwApuJApttApsrAprvAABGAAG4AAGOAAGwAAKYAAKWAACkApzTAAE8AAIkAAKcAABKAusDAsnnAqsPAqPFAp8RAAACAp-pAAAwAqAdAAAcAqOHAqDTAABMAqFrAABaAqHXAABYAqJzAABUAqLxAABWAqNVAABSAABQAAE0AqrpAqSRAACkAqqrAqVdAAJCAqXHAADiAqZTAAA2AqpzAqcXAAJaAqeJAADgAqgLAAF0AqiVAAJYAqkfAALQAqmhAAD8AqojAALSAAF4AABkAABmAAAsAr0FArnHArORAqxdAAAKAqzpAAAwArHTAq2rAABaAq4zAABUAq6fAAAkAq8hAAAgAq-jAAAmArAvAAJcArGJArDtAAJeArFxAABWAAGkAAGYArJrAABaArLhAAAgArNjAAAmAADUArmdArRTAAEAArTpAAAwArVrAABaArlfArYzAABUAraXAADuArkhArjjAriJArfVAADwArhxAABWAABQAAGYAACiAACeAACgAAAQArxRAruTArrdAAAKArtpAAAwAAE0ArwpAAAwAAE0ArzpAAAwAAE0AsORAsNpAsITAr5dAAAKAr7HAADiAsHrAsGXAr_hAAAgAsFzAsEVAsDxAABQAABiAABsAABkAABqAABmAsKHAADiAsMdAAAKAAB0AAAsAsmpAsldAsSTAAGiAskrAsVHAADiAsjzAsifAshhAsgjAsftAsevAsdxAAGkAABiAAH-AAICAADUAACeAAGqAABkAABmAAAQAAAsAtjPAtCFAsrdAAAcAstRAAACAtBpAtAHAsxTAABMAszVAABSAs1XAABYAs_rAs-JAs9tAs8LAs7vAABGAAC-AAIQAAC6AAAWAAC8AAISAABIAtidAtHTAtGpAAGiAAAsAthpAtOHAtLRAAAKAtNfAAJuAAIEAtgzAtfhAtSRAAAKAterAtdfAtcjAtbtAtavAtZxAAGkAABiAAH-AAICAAIAAAIEAABmAAIGAABkAAAsAAASAuRRAuOFAtndAAAKAuNpAtqhAAAgAuAHAttfAAAkAtvjAAAmAt_zAt-rAt9JAt8tAt7TAt6VAt5XAt4xAABQAABwAAEgAABsAADUAAC6AAAWAAIWAAEiAuMTAuLrAuKzAuJVAuIXAuHxAABQAABwAAEgAABsAAEiAAK0AAIkAABIAuQdAAAKAAASAurdAuWTAuVFAAEAAAKcAuqFAuppAuoHAunhAumrAudXAADuAulJAuktAujvAuiLAABGAAKWAAG4AAGwAAKYAAGOAACeAAIkAAA2AABoAAAQAvodAvLPAvKnAuxpAAJCAvJFAu0RAAAKAu2rAAD2AvIHAvHLAu6TAAEAAvGhAu9zAADyAu_XAADuAvFJAvCVAADwAvExAAD0AABQAAGYAAGaAAGSAAE0AAAsAABKAvNRAAAKAvnnAvSTAvRFAAEAAAACAvmFAvlpAvkHAvjLAvihAvhrAvaXAADuAvgtAvfvAveJAABGAAAYAAK6AAK8AAK-AACeAAD4AAEWAAD6AAACAABKAwanAv9PAv8pAvtRAACkAv7rAv6FAv5LAv4HAv3JAv2tAv1vAABGAAIoAAIqAACEAACGAACYAAAOAALOAADoAwZRAwYFAwXpAwWLAwRHAwEhAAAgAwQJAwHfAAAkAwJjAAAmAwPtAwOrAwNvAABGAAIoAAIsAAIqAACEAwVTAwUfAAA4AAIuAAJMAACYAADoAAAOAAAQAABKA0vFAyqDAxTnAwgpAAAwAxSdAwjbAAAOAw3PAw2HAwnRAAACAwpTAABMAwrrAABaAwtzAABUAwvXAABYAw1JAwyVAABSAw0xAABWAABQAAGYAAE0AxRRAw6rAABaAxQHAxPTAw-zAABUAxAvAAJcAxOJAxNXAxMLAxLVAxKfAxJhAxIjAAF4AAHqAAHuAAHmAADSAAGSAAKAAAGYAADYAAE0AAFaAACKAypbAx6PAxXdAAAOAxxHAxaRAAACAxwLAxdTAABMAxvpAxgfAAFuAxijAAFwAxkVAABSAxmXAABYAxuJAxttAxsrAxrvAABGAAJoAAJkAAJqAAAUAACKAAJAAx5pAx0RAAACAx4LAx3fAAFuAAKiAAJAAACKAx8dAAAOAyopAyVRAyQHAyPLAyCfAAFuAyEjAAFwAyOJAyHhAADqAyNtAyMrAyLvAABGAAJoAAJkAAJqAAAUAAJAAyULAyTfAAFuAAKiAAJAAyjHAyiLAyhJAyafAAFuAygtAyfrAyevAABGAAJoAAGOAAGwAAAUAAJAAynLAymfAAFuAAKEAAJAAACKAAAoAzqdAzHPAzGbAzFnAywpAABIAyyRAAAQAy0rAAByAzEHAzDhAy4zAABuAy6XAABqAy8TAAB0AzCJAy_VAABsAzBxAABwAABQAAGYAAHuAAE0AABKAABcAzNpAzMbAzLnAABIAABKAABcAzpbAzonAzRrAAByAznTAzmHAzlRAzkhAzXzAABuAzjVAziXAzhJAzgLAzffAzejAAF4AAHqAAHmAAGSAAGYAAHsAAHeAAHuAAD6AAE0AAHgAABKAABcA0ubA0tpA0snA0LPAzwRAACkA0CrAzzhAAJgA0BLA0AHAz3fAAF2Az5jAAFyAz_tAz-JAz9vAABGAAJoAAAUAAJqAAEeAAJAA0EhAAJgA0KHA0JLA0IfAAJiAAJkAAJAAAEeA0rRA0UfA0TLA0QrAAF2A0SHAAJiAAK0AAJAA0qTA0prA0YhAAJgA0oLA0nXA0mxA0lVA0kHA0jJA0itA0hvAABGAAJoAAJqAAAUAAKiAAHSAAB-AAHkAAJAAAJkAAHYAAEYAABKAACKAABcA2xDA1ubA1tdA1spA01nAABIA1XPA04HAAGcA06RAAAQA1WhA1DTA0-LAACYA1AJAACEA1CjAADUAAKaA1VjA1GLAACYA1IJAACEA1UzA1TrA1SfA1RtA1QvA1PxAAGkAABiAAH-AAICAAH6AABmAABkAAH4AAEeA1rRA1aHAACGA1qTA1dLAACOA1prA1gJAACEA1ozA1nxA1mVA1lXAABQAABgAABeAABiAABkAABmAABoAAKcAAAsAAAMA2wnA2LPA2KpA1zHAADiA2JdA12RAACkA14TAAA2A2IrA2HzA2GhA2FjA2EfA2DtA2CvA2BxAAGkAABiAAH-AAICAAH6AAH4AAEeAABkAABmAAAMAAAsA2vdA2upA2dRA2cTA2RHAADiA2brA2aXA2ZzA2YxA2XVAABQAADmAABiAABkAADkAABmAADQA2fHAADiA2trA2sTA2rhA2qzA2ptA2oxA2nJAADgAAFWAABiAAGoAABkAACeAADQAABmAAAsAAAMAAAoA2_bA2-nA25PA24dA23pAABIAAAsAAAMA29pA28dAABIAAAMAAAsAABKAABcBXqBBHHlA9oZA5VFA3UDA3HbAABcA3JnAABKA3PPA3MpAAAsA3OdAAAMAABIA3RdAAAMA3TpAAAsAABIA4YbA3XnAAAoA39PA3adAAAMA3cpAAAsA3uRA3tHA3grAABmA3iTAADQA3khAACeA3mzAABkA3otAAGoA3qxAABiA3sJAAFWAADgAADiA3wTAADQA38HA3zrAABmA31XAADkA33zAABkA35xAABiA37VAADmAABQAADiA3_pAAAsA4XHA4CdAAAMA4WRA4VTA4GrAABmA4IzAABkA4KhAAEeA4MjAAH4A4OfAAH6A4QtAAICA4SvAAH-A4UxAABiAAGkAAA2AACkAADiA4adAAAMA4cpAAAsA5UnA4zPA4gRAAKcA4yHA4jTAABoA4xLA4mrAABmA4wJA4pzAABkA4rxAABiA4tVAABeA4vXAABgAABQAACEAACOAACGA5THA5SRA43hAAEeA5LTA46jAAH4A5KLA5JJA4-zAABkA5ArAABmA5CfAAH6A5EtAAICA5GvAAH-A5IxAABiAAGkAACEAACYA5RLA5QJA5PjAAKaAADUAACEAACYAAAQAAGcAABIA7bDA6cdA5ZbAABcA5bpAACKA5dnAABKA5_PA5gRAAEYA54fA5jTAAHYA5lrAAJkA53hA5oLAAJAA5qXAAHkA5sxAAB-A5uVAAHSA5wHAAKiA5yJAAAUA50tAAJqA52vAAJoAABGAAJgA56LAAJAA5-rA59HAAK0AAJiAAF2A6bRA6KrA6JhA6EHAAEeA6GLAAJAA6IfAAJkAAJiAAJgA6ahA6NLAAJAA6PHAAEeA6ZfA6YjA6TtAAJqA6VJAAAUA6XvAAJoAABGAAFyAAF2AAJgAACkA7APA67pA6gbAABcA6inAABKA66rA6lTAAHgA6nHAAE0A6pRAAD6A6rhAAHuA65zA6uVAAHeA6wXAAHsA6yJAAGYA60LAAGSA62fAAHmA64jAAHqAAF4AABuAAByA69bAABcA6_nAABKAABIA7CbAABcA7EnAABKA7apA7ZRA7YrA7JHAAE0A7LhAAHuA7XzA7WXA7VTA7QJAAGYA7UVA7TxAABQAABwAABsAAB0AABqAABuAAByAAAQAABIA8znA7ebAAAoA8OPA8NdA7ipAACKA72RA7pHA7mLAAJAA7ofAAKEAAFuA7rLAAJAA7tJAAAUA71fA7wtAAGwA7yrAAGOA70vAAJoAABGAAFuA78HA75LAAJAA77fAAKiAAFuA7-LAAJAA8MfA8LjA8CJAAAUA8KhA8FtAAJqA8HrAAJkA8JvAAJoAABGAADqAAFwAAFuAAAOA8ydA8ZHA8SpAACKA8YRA8VLAAJAA8XfAAKiAAFuAAACA8xRA8cLAAJAA8wTA8fpAACKA8vfA8ujA8tVA8sXA8lJAAAUA8ntAAJqA8prAAJkA8rvAAJoAABGAABYAABSAAFwAAFuAABMAAACAAAOA9npA82dAACKA9mbA9TPA86RAAFaA9SrA89HAAE0A8_TAADYA9RzA9QvA9DJAAGYA9FXAAKAA9HLAAGSA9JVAADSA9LfAAHmA9NhAAHuA9PjAAHqAAF4AAJcAABUAABaA9VHAAE0A9lRA9kTA9jrA9izA9hXA9cJAAGYA9gVA9fxAABQAABWAABSAABYAABUAABaAABMAAACAAAOAAAwBEObA_ZDA-edA9tnAABKA-LPA9wRAAAQA9yFAAAOA90pAADoA92LAACYA98HA95TAAJMA97fAAIuAAA4A-KhA9_JAACEA-JfA-IjA-DtAAIqA-FrAAIsA-HvAAIoAABGAAAmAAAkAAAgA-NpAADoA-dRA-QrAALOA-SFAAAOA-ULAACYA-WHAACGA-YJAACEA-atAAIqA-cvAAIoAABGAACkA-8PA-7RA-inAABKA-4TA-lFAAACA-npAAD6A-pHAAEWA-rLAAD4A-thAACeA-vrAAK-A-3XA-ytAAK8A-0vAAK6A-2JAAAYAABGAADuA-6FAAACAAEAAAAKA--nAABKA_YpA_BFAAAsA_XRA_WrA_FHAAE0A_HLAAGSA_VTA_KhAAGaA_UzA_TXA_OJAAGYA_SVA_RxAABQAAD0AADwAADuAADyAAEAAAD2AAAKAAJCBBfnBAkPA_3RA_edAAAQA_0TA_hFAABoA_jpAAA2A_lHAAIkA_nhAACeA_prAAGOA_zXA_sJAAKYA_utAAGwA_wvAAG4A_yLAAKWAABGAADuA_2FAAKcAAEAA_7FA_6dAAASAAAKBAjdA_-pAABIBAihBANHBACTAAIkBAErAAK0BAGzAAEiBAIVAABsBAKXAAEgBAMxAABwAABQBAhfBAgjBARzAAEiBATrAAIWBAVJAAAWBAXtAAC6BAZTAADUBAbVAABsBAdXAAEgBAfxAABwAABQAAAmAAAkAAAgAAAKBBGFBAndAAASBBDTBAqpAAAsBA-HBAtzAABkBAvhAAIGBA9RBAyrAABmBA0fAAIEBA2jAAIABA4tAAICBA6vAAH-BA8xAABiAAGkAAAKBBCRBBBfAAIEAAJuAAAKBBFpAAAsAAGiBBedBBdRBBKpAABIBBMHAAISBBcTBBbVBBaXBBRrAAC8BBTJAAAWBBVtAAC6BBXLAAIQBBZvAAC-AABGAABYAABSAABMAAACAAAcBDbPBCUFBB7RBBkpAAAsBBmdAAAQBB6TBBprAABmBB5HBBszAABkBBufAAGqBBwhAACeBByjAADUBB0tAAICBB2vAAH-BB4xAABiAAGkAADiAAGiBB9pAAAsBCDTBCCHBCBdAAB0AAAKAADiBCTdBCSHBCHrAABmBCJXAABqBCRhBCMzAABkBCOVAABsBCQxAABiAABQAAAgAADiAAAKBCiHBCZRBCYpAAE0AAAwBCdTBCcpAAE0AAAwBChdBCgpAAE0AAAwAAAKBC8RBCldAAAQBC7TBC6pBC5rBCqfAACgBC4zBC3XBCuhAACeBCwjAACiBCyJAAGYBC2VBC1xAABQAABWAADwAADuAABUAABaAAAwAAEABDadBDZpBDGTBDFrBDEhBDDjAADUAAAmAAAgAABaBDYrBDXzBDWfBDVhBDUjBDTvBDOJAAGYBDStBDRxAAGkAABWAAJeAAJcAAAmAAAgAAAkAABUAABaAAAwAAAKBD5FBDepAAAsBD4RBDhrAABmBD3dBD2HBD1TBDmzAABkBD0XBDzJBDyLBDxVBDwfBDvhBDujAAF4AALSAAD8AALQAAJYAAF0AADgAAJaAAA2AADiAAJCAACkBENRBEMpBELdBD-HAAE0BEKTBEJrBEIXBEHzBEGxBEFVAABQAABSAABWAABUAABYAABaAABMAAAcAAAwAAACBFMnBERDAABKBFLPBEwRBEVFAAKcBEZHBEYTAAIkAAE8BEvdBEcpAACkBEuTBEfLAAKWBEtXBEsfBErjBEkJAAKYBEmtAAGwBEorAAGOBEqvAAG4AABGAAFwAAFuAAEyAAE8AAAOBFKFBFJHBE0TAABoBFILBE3pAAAsBFHdBE6rAABmBFGJBE9zAABkBE_XAABgBFFhBFCVAABeBFExAABiAABQAAAgAAAiAAAKAAA0AAAyAAAIAAAEBGiRBFpDBFoPBFRpAAD6BFTFAAACBFndBFWrAAK-BFmTBFZHAAEWBFbLAAD4BFlfBFkhBFftAAK8BFhJAAAYBFjvAAK6AABGAAJgAAF2AAKSAABIAAAEBGHFBFspAAAsBGGdBFvrAABmBGFPBGEHBGDLBGChBGBJBF2zAABkBGATBF_VBF-XBF9fBF8jAAF4AAFyAAF2AAKUAAKQAAKSAADgAAJgAAF0AADiAAAEAABIBGhdBGgpBGLHAAE0BGfPBGerBGPLAAGSBGdXBGczBGbfBGajBGZTBGYxBGXVAABQAAE4AABWAAE8AAFwAAFuAABUAAEyAABaAAAEAAAwAAAOBHGPBHBDBHApBGnFAAAsBG_dBGqHAAE0BGsTAAHgBG-fBG9hBG8jBG7vBG6rBG5zBG0JAAGYBG4tBG3xAAGkAADCAADAAAHQAADEAADGAAAmAAAgAAAkAAAKAAAqBHFFBHEpAAAsAAAqAAAIAAAEBRPZBKEDBHLbAABcBJVPBIKnBHrRBHQpAACkBHqTBHTFAAACBHVdAAEYBHXHAAEWBHZLAAD4BHpVBHcrAAGOBHoXBHffAAHYBHhjAAHcBHjtAAGwBHlvAAG4BHnJAAAYAABGAAGMAAF-AAGEBIJpBHuTAAA2BIIrBHxFAAAwBHzdAAFABH1VAAJYBH3HAADiBIHzBH6XAAJaBH8JAADgBIGvBH_LAAF0BIBfAAJSBIDhAAJOBIFjAAJWAAF4AABCAABEAABAAAAuBIqRBINdAAEYBInTBIQFAAACBImpBIlVBIUHAAEWBIWfAAHWBIYjAAHaBIahAAHSBIkzBIjXBIirBIfLAAD4BIhxAABQAABwAAByAAEaAABuAAEcAABIBIpFAAACAAEkBJUdBI1TBI0pBIvFAAAMBIxHAAI8BIzjAAHcAAHKAAAuBJTpBI4HAAI8BJSrBJRhBI8VAAHSBJQzBJPjBJAXAAHiBJCFAAAMBJEJAAAUBJOvBJHLAAI-BJNfBJMtBJLxAAGkAAA-AAA8AAHEAABCAAHCAABEAAHGAABAAAAuAACaBKDnBJudBJZpAAFABJtRBJcFAAAMBJerAAKuBJsTBJhvAAKqBJjLAAE-BJrhBJmHAAEeBJoJAAAUBJqtAAKsAABGAAKkAAGEAAAuBKCpBJxFAAAwBKBRBKArBJ1HAADiBJ_zBJ-TBJ9XBJ8VBJ7xAABQAAFCAABsAABqAAB0AAFEAAFGAAAQAAKIAAC4BOsnBL3bBLCPBKjRBKKpAACkBKMdAAAQBKiTBKPFAADQBKRrAAGOBKThAACeBKVzAAG8BKhVBKYvAAG4BKafAAG6BKctAAGwBKejAADUBKgxAAG0AAGkAAF-AAGEBLBpBKmFAACIBKodAABIBLArBKrTAAA2BK_zBKuhAAEiBKwHAAJ8BKyJAAJ6BK-vBK1LAAJ-BK3VAAJYBK5XAAJaBK7fAAF2BK9jAAFyAAF4AABCAABEAABAAAAuBLgFBLFpAACIBLfRBLIdAAAMBLeTBLdHBLMzAAEoBLOhAAEeBLQjAAH4BLcVBLTrAAEqBLVfAAH6BLXtAAH0BLZvAAH2BLbxAAEmAAGkAAF-AAIMAAGEAAAuBL2pBL1RBLkdAABIBLmHAAJ8BL0rBLzzBLyTBLrhAAEiBLxXBLwVBLvxAABQAAFIAABSAABYAABMAAFKAAFMAAACAAHwBNnPBM2RBMXdBL8pAACkBMWTBL_FAAAMBMHHBMCLAAE-BMEzAAG2BMGfAAKiAAFuBMJLAAE-BMVfBMUjBMNJAAAUBMPrAAGOBMRtAAGwBMTvAAG4AABGAAFwAAFuAAGEBMZpAACkBM1HBM0TBMzFBMehAAEeBMgjAAH4BMizAAG2BMyLBMxJBMmvAAGyBMwVBMprAAGOBMrfAAH6BMttAAGwBMvxAAG0AAGkAAF-AACEAACYAAAOAAGEAAGcBNUdBNTpBM6HAAI8BM8FAAAMBM-LAAJABNATAAA2BNSzBNRrBNQfBNPjBNGJAAAUBNOhBNNvBNMtBNLxAAGkAAA-AAA8AABCAADqAAFwAAFuAABAAABEAAAuBNmpBNXTAAA2BNlHBNkLBNjrBNiFBNhJBNgtBNfvAABGAABCAAA8AACEAAAOAABAAACOAACGAAAuBOFdBOCRBNrFAAAMBOBpBNuHAAI8BOATBNxLAAE-BN_zBN-XBN9rBN8fBN7jBN6xBN5VAABQAABSAAFIAAFwAAFuAAFMAABYAAFKAABMAAHwBOEFAAAMAAACBOrRBOqFBOppBOeTBOLfAAH6BOdHBOOhAAEeBOcLBObJBOSjAAH4BOaVBOZrBOYtBOXvAABGAAIwAAIyAAI0AABsAACEAACYAAIuBOoHBOnLBOihAAEeBOmJBOljAAKaAADUAACEAACYAAJMAAKIAAAOAAAQBQIFBPrRBPAbBO_PBOyTAADQBO-HBO1dAAAMBO3hAACeBO9rBO6VAADmBO8JAAFWAAJ2AAIaAAIcAAC4BPCdAAAMBPqpBPpPBPkHBPHhAAEeBPjJBPKjAAKaBPiLBPhVBPaTBPPfAAH6BPZrBPYtBPXXBPWxBPVzAABQAAEiAABwAAIUAAC6AAIWBPgrBPftBPevAABGAAIYAAC6AAIaAAEcAACYAACEBPoTBPnfAAH6AAIuAAIcAAC4AABIBQHPBQEbBPvTAADQBQDHBQCpBPzdAAAMBQBJBQArBP3hAAH8BP_zBP-LBP9tBP8vAABGAABCAAA8AADOAABEAABAAADKAAAuAADMBQGdAAAMAACaAAC4BROPBQxbBQwRBQvTBQOdAAAQBQurBQRfAACgBQtVBQgHBQVhAACeBQXjAACiBQfpBQexBQdXBQczAABQAAFUAAFSAABWAAAwBQsXBQrpBQqzBQlhAACeBQnjAACiBQpxAABQAABWAABUAAAwAAEwAAEuAABaAAE6AAKCBRNdBRMRBQ3HBQ2pAAI8AAAwBRLpBRKTBQ7LAAE-BRJVBRIrBRHfBRGjBRFzBRExBRDXAABQAAEwAABWAABUAAFwAAFuAABaAAEuAAE6AAAwAAKCAAAOAAC4BVjRBTkPBSXnBRyDBRVpAACkBRxdBRYbAAAQBRaFAAACBRwTBRdHAAEWBRfrAAGOBRhLAAD4BRvfBRuhBRlzAAG8BRtVBRoJAAAYBRqtAAGwBRsvAAG4AABGAAF-AAHuAAHmAAGEAACKBR4bBR1dAAAQBR3pAACkAACKBR6pAACkBSWdBSVFBR-rAAGOBSUTBSTfBSShBSDzAAG8BSRLBSQVBSPHBSIvAAGyBSOJBSNXBSMjAAF4AAHqAAGMAAKKAAKMAAF-AAKOAAHuAAHmAAGEAADIAACKBS7DBS6bBSbdAAAQBS1TBSeHAAEWBSgFAAACBSiLAAD4BS0pBSzrBSyzBSnfAACgBSphAACeBSxXBSsjAACiBSwVBSvxAABQAAB-AADwAADuAAB8AACAAACKBS5pBS4FAAACAAEAAACKAAAoBTjbBS-dAAAQBTiFBThpBTcTBTDfAAG6BTbrBTaVBTHhAACeBTJjAACiBTZxBTYXBTNzAABQBTXHBTWJBTVLBTUtBTTvAABGAAJoAAJqAAECAAJyAAJ0AAD-AAB-AADwAAJkBTgrBTffAACgAAKgAAIaAACKAACMAAAoBUedBUdbBUADBT_nBTqpAABIBTsFAAAOBTurAAC8BT-hBTxHAACGBT9TBT0LAACOBT2JAACEBT8fBT5tAAC6BT7vAAC-AABGAAHmAAGEAAHuAAC4BUcnBUDpAABIBUFrAAC8BUbFBUaHBUZTBUYhBULzAABuBUXVBUWJBUVLBUUXBUTfBUSjAAF4AAHqAAHmAAGMAAIOAAIKAAF-AAHuAAGEAAIMAAFMAAC4AAAEBVibBU7DBU6nBU5pBUkFAAAwBU4rBUnHAADiBUpLAAF0BU3zBUshAAEiBU2TBU1XBUwJAADgBU0VBUzxAABQAAB-AADwAADuAAEAAAB8AACAAACKAAC4BVhnBVgpBVfFBVYrBVBfAAF2BVXTBVEhAAJgBVWVBVVxBVUXBVJzAABQBVTHBVSJBVRLBVQtBVPvAABGAAJoAAJqAAECAAJmAAJuAAD-AAB-AADwAAKgBVeTBVdfBVcHAAJiAAJsAAJkAAIaAAAcAACKAAC4AAAEBWzbBWydBVpnBVopAABIAAAuBWXDBWWPBV7TBVuHAAJMBVwFAAAOBV6pBVzLAACYBV5hBV2JAACEBV4jAADUAAAmAAAgAAAuBWVpBV-HAAGcBWUfBWThBWCJAACEBWSjBWFLAACYBWRzBWQvBWJFAAAOBWPrBWOtBWNxAAGkAAA-AAA8AABAAABCAABEAAAmAAAgAAAkAAAuAAC4BWxPBWwFBWbTAAB0BWvpBWuHBWtJBWsrBWrhBWiXAABqBWqzBWptBWovBWnLAABGAADOAABCAAA8AABEAAAgAABAAADKAADMAAAuAAKCAAC4AAAKBXpnBXoPBXRDBXQpBW5TAAA2BXPdBW8FAAAwBW-HAADiBXOrBXNzBXMfBXLjBXKhBXJvBXItBXHxAAGkAAA-AAA8AABCAAAgAAAmAAAkAABEAABAAAAKAAAuBXndBXmpBXlFBXWTAAA2BXkHBXjLBXirBXhJBXghBXftBXevAABGAABCAAA8AAAgAAAiAABAAAA0AAAyAAAIAAAuAAAKAAAEAAAoBn4lBiJZBemDBb5FBY4bBXxnAAAoBYPPBX0RAAACBX2dAAAOBX4pAADIBX6TAABMBYOLBYNHBYMJBX_XAABYBYBfAAFuBYDjAAFwBYFxAACmBYHzAACoBYJVAABSBYLrAACqAABQAAAaAAAeAABOBYRpAADIBY3RBYUdAAAOBYuHBYpLBYoJBYZfAAFuBYbhAADqBYdjAAFwBYfrAACqBYhtAAJIBYjvAAJGBYlxAACmBYnzAACoAAGkAAK2BYtVBYsrAACqAAK4AAJYBY0LBYzJBYyrAACqAAIgAAK2BY2rAACqAAIgAACkBZ-nBZTPBY8RAAACBY-TAABMBZSHBZBdAACMBZDpAAAwBZRLBZQJBZHrAABaBZJXAABYBZLxAABWBZNzAABUBZPVAABSAABQAAAaAABOAAAeBZVdAACMBZxTBZYpAAAwBZwRBZbjAALEBZvLBZerAABaBZghAALIBZivAALKBZkzAALGBZuVBZtXBZofAALCBZqtAAJeBZsxAABWAAGkAAEgAABsAAC2AAAQBZ9HBZ0pAAAwBZ8LBZ7RBZ4rAABaBZ6jAALMAADUAAAQAAGgAAGeBayPBaZdBaCpAACKBaETAABMBaGRAAACBaYLBaXHBaKrAACABaWJBaNzAAB8BaVhBaQXAABYBaSVAABSBaUxAAB-AABQAAEiAAAaAAAeAABOBabRAAACBadTAABMBaxpBawLBavHBaurBajVAABSBatJBamfAAHmBaohAAHuBastBarvAABGAAC-AAC6AAAaAAC8AAAeAABOAABIBb0RBbbpBa2dAACKBbQLBbJrBa6hAAHuBbIVBa9fAAHmBa_jAAHqBbHTBbGxBbFXBbEzAABQAAEiAAEgAABwAADUAABsBbLhAAHuBbPHBbOfAAIeAAIWAAIgBbaVBbZfBbYTBbVrAAHmBbXHAAIeAAIgAAGgAAC0AABsBbzdBberAACABbyLBbxHBbwJBbjzAAB8BbvhBbuTBbtVBbsXBbrfBbqjAAF4AAFyAAF2AAJaAAJYAAA2AAEiAAK2AAIgAAK4AABIBb4dBb3pAACKAACkAAAQBczbBcYPBcXRBb-nAAAoBcAHAAEWBcWTBcDLAAD4BcFpAADYBcHdAAAQBcVXBcKhAACeBcUVBcNrAAI4BcPtAAGoBcRvAAI6BcTJAAAYAABGAAEGAACyAAEUAAAGBcanAAAoBcypBcdHAAKMBcxRBcgdAACKBcwrBcjLAAKOBcvTBcuVBctXBcohAAHuBcszBcrxAABQAAEIAAEKAACyAAEGAAEUAAEMAAAGAAI2Bd_PBdOnBdNRBc4HAAEWBdMTBc7pAAA2Bc9LAAD4BdLVBdAdAAB4BdKXBdDtAAGwBdFvAAG4BdHJAAAYBdJrAAGOAABGAACyAAEGAAEUAAAGBdqdBdRpAACKBdpTBdoRBdVLAAD4BdXHAAEWBdnXBdmVBdlfBdcrAAJkBdkhBdftAAJqBdhJAAAYBdjvAAJoAABGAAJgAAJiAAEGAACyAAAGAAEUBd-RBd9pBduHAAEWBd8TBdxLAAD4Bd7VBd6XBd5rBd4zBd3xAABQAABwAABuAAByAACyAAEGAAEUAABIAAAGBehnBegdBeJLBeEpAACKBeIRBeHTAALAAAEUAAAGBefRBeMpAACKBeeTBedXBecVBebfBeSHAAJ0BeUtAAJqBeWJAAJyBeYrAAJkBeavAAJoAABGAAC0AAEGAACyAAEUAAAGAAEsBeldBekpAACKAAI2AAEsBfkbBepnAAAoBfjPBfKRBetpAAFaBfJFBewdAAAQBfITBezrAAI4BfHHBfGXBe3fAAGqBe5hAACeBe7vAAGmBfFVBe-jAADUBfAtAAGoBfCxAAGsBfEzAAGuAAGkAAFgAAFsAADiAAFmAAAwBfipBfhFBfOdAACKBfgrBfRTAADYBffLBfeHBfVfAAHmBfdJBfYhAAHuBfctBfbvAABGAADeAADWAAAaAAAeAABOAADcAAAGAACWAAAABg6nBg5PBgYRBf1dBfqpAACKBfwTBftFAACCBfvVAAB4AAEGBf0HBfzfAAKEAAFiAAGeBf3pAACkBgRTBgQHBgPLBf8hAAGGBgOJBf_vAAGyBgBzAAG2BgNFBgEfAAKEBgMXBgHjAAKGBgJtAAGwBgLxAAG0AAGkAAFoAAAOAACEAACYAAGcBgXHBgWLBgVhAAGGAAGCAACYAAGcBg4dBgdTBgcFAACCAAAGBg3LBggpAACKBg2FBg1fBg0hBgzjBgyHBgxJBgozAAB8BgqrAACABgsVAAB4BguXAAB6BgwxAAB-AABQAAAaAAAeAACUAACQAACSAAAGAABOAAB2AAAABiCRBhnpBhkFBg_dAACKBhjLBhMfBhDhAAHuBhLPBhKJBhHrAAHmBhJHAAIeAAIiAACEAAAABhOhAAHuBhiPBhhJBhgrBhfTBheXBhdtBhcHBhbVBhaxBhZzAABQAAEiAABwAAF6AAIuAAC6AAFoAAFiAAIWAACEAAAAAACYBhmdAACKAAAOBiBFBiAdBh_TBhsrAACABh-LBh9HBh8XBh7JBhyzAAB8Bh6hBh5VBh4fBh3jAAF4AAFyAAF2AAFgAAEiAADgAAFsAADiAAF0AAFmAABIAAAwBiIPBiHdBiGpAACKAACWAAB2AAAABl5DBkQFBjLnBiuRBiPPAAACBitbBiSdAAAOBiUpAAAwBisHBirLBiqTBiZhAADsBibrAABaBidfAAFuBifjAAFwBihvAAJcBijzAABUBipJBimtAAJeBioxAABWAAGkAAAUAAGiAAJAAAI8AAAEBjKdBixbAAAOBjJPBjIHBi1TAABMBi3pAAAwBjHLBjGJBi7XAABYBi9rAABaBjFhBjAzAABUBjCVAABSBjExAABWAABQAAAgAAAaAABOAAAeAAAEAAAKBjxbBjSPBjPRAAACBjRdAAAOAAAKBjUdAAAOBjwRBjvpBjuLBjZfAAFuBjtHBjchAADsBjejAAFwBjsJBjrrBjqxBjpTBjoVBjnXBjmzAABQAAD8AAD-AADwAAKgAAD0AAKeAAAUAAKiAAJAAAJCAAAKBj1RBj0PAAACAAAEBkPPBj4TAABMBkOdBkNpBkMHBkLLBkKhBj_VAABSBkJJBkCXAABYBkItBkHvBkGrAABGAADEAADGAADAAAAaAAAgAABOAAAeAAAqAAAKAAAEBlEbBlDdBlCRBkVPAAAQBktnBkYHAACGBksTBkbLAACOBkrXBkepAABIBkqVBkphBkiJAACEBkkrAAC8BkmtAAC6BkovAAC-AABGAAH8AAEGAACyAAEUBkvHAACGBlBTBkyLAACOBlAXBk_pBk-zBk9rBk4JAACEBk8VBk7xAABQAAEIAAEGAAEMAAEQAAI2AACyAAEUAAAGAAAMBlgnBlfPBleRBldTBlKHAAEWBlMpAAA2BlcdBlPLAAD4BlbXBlaVBlTtAAGwBlVJAAAYBlXrAAGOBlZvAAG4AABGAAEGAACyAAAMAAEUAAAGAAAEBl4PBl3RBl2TBl1dBl0pBlnHAAEWBlpLAAD4BlzXBlyVBlxzBlwxBlvrAABQAAEqAAEmAAEoAAEGAACyAACIAAAMAAEUAAAGAAAEBn3bBm8nBm7PBmeRBl_dAAAQBmZTBmCpAAA2BmYHBmFhAACeBmXFBmWLBmJfAAGqBmLvAAGyBmNzAAG2BmVJBmQjAADUBmStAAGwBmUxAAG0AAGkAAAUAAJAAAAMAAI8BmdFBmcpAACkAAGiAAAMBm6dBmjTBmiFAAB0AAAGBm5FBm4HBmnpAABIBm3LBm2JBm1hBmszAABuBmuXAABqBmwrAAByBmyVAABsBm0xAABwAABQAAAgAAAaAABOAAAeAAAGAAAKAAAABn2PBndRBnAdAAAQBncFBnbpBnaLBnJfBnGrAACgBnIHAAGqAAIiBnZrBnYTBnNhAACeBnPjAACiBnXJBnWtBnVHBnUvAABGAAKwAAKiAAKsAAAUAAKgAAKyAAJAAAFAAAAMBn1dBn0FBnhTAAB0BnzpBnyHBnxLBnwhBnnXAABqBnvJBnutBntvBnsrAABGAADcAADeAADWAAAaAAAgAABOAAAeAACWAAAGAAAKAAAAAABcBr2DBqFFBpARBn9PAAACBo_nBogbBoBdAAAOBoDpAAAwBofZBoeHBoHrAABaBodLBocTBoLzAABUBobJBoOfAAFuBoQhAADqBoSjAAFwBoUvAAJcBoaVBoXtAAJeBoZxAABWAAGkAAF-AAGYAAGEAAGSAAE0AACKBoipAAAwBo-ZBolrAABaBo9TBo8dBo7LBo6HBorzAABUBo5VBo4XBovvAAJcBo3JBo2fBo1hBo0jAAF4AAKoAAKkAAKmAAGYAAGMAAF-AAE0AAGSAAKIAAGEAAAEAAC4BpEnBpDpAAAwAAAuBpmbBplPBpITAABMBpkHBpLdAAAOBpjZBpiLBphpBpQVAABSBpgJBpfrBpUfAAFuBpWhAADqBpYjAAFwBpezBpdtBpcvAABGAABCAAA8AABEAABAAAAaAAAuAABOAAAKAAAeAAC4BqEPBqDZBpqTAABMBqCpBqBdBqAHBpvVAABSBp_LBp-JBp9zBp8rBp7hBp2XAABYBp6tBp5vAABGAABCAAA8AAHGAABAAABEAAAaAABOAAAeAACaAAAuAAAoAAC4Br1RBrAPBq_TBqmbBqLdAAAQBqlZBqOHAAEWBqkpBqRnAAA2BqTLAAD4BqjVBqirBqhXBqYfAACgBqahAACeBqcjAACiBqgzBqfxAABQAABiAABkAACyAABmAAEGAAAsAAAMBqqnBqppAAA2AAAsBq-ZBq9pBq8dBqvHAAEWBqxLAAD4Bq7VBq6XBq5zBq4rBq3xAABQAABiAABmAABkAACyAAEGAAASAAAsAAAoAAEUBrebBrdnBrGdBrFpAABIAAAsBrcZBrbpBrKHAADiBrarBrNLAAF0BrZTBrYVBrXXBrWzBrThAAEiBrVxAABQAABiAABkAACyAAEGAAEUAABmAAAsAAAMAAC4Br0nBrzdBrypBrxTBrkHAADiBrwXBrvVBrurBrpLAAF0BrtzBrsxAABQAABiAABkAABmAAEGAAEOAAEUAAAsAAEsAAC4AAAGBt-nBs5bBs4PBsdRBr8pAACkBr-dAAAQBscZBsbTBsCrAAGOBsaFBsZHBsGzAAG2BsYVBsXXBsKfAAGqBsMhAACeBsOvAAGyBsWJBsRjAADUBsTtAAGwBsVxAAG0AAGkAAGYAAGMAAF-AAE0AAAsAAGEAACKBs3pBsgTAAA2Bs2FBsjdAABIBs1ZBs0rBszLBsyHBsxJBsqfAAF2BsshAAJgBswtBsvvAABGAABCAAA8AAAaAAAeAABOAABAAAAKAAAGAAAuAAAABt9PBtcRBs9pAACkBtbZBtaTBtBrAAGOBtZFBtYdBtXXBtWHBtVVBtUJBtTLBtKvAAGyBtMzAAG2BtSfBtRhBtQjAAF4AAGQAAGaAAGWAAGSAAGYAAF-AAE0AAGMAADoAAAsAAGEAABcBt8ZBt7pBtgTAAA2Bt6FBt5LBt4dBt3HBt2JBt1rBt0fBtzjBtqVAAJYBtyhBtxzBtwtBtvvAABGAABCAAA8AABEAACQAACUAACSAABAAAAaAAAeAAB2AABOAAAGAAAuAABcAAAAAABK"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 4, 7), (2, 4, 8), (2, 4, 10), (2, 5, 7), (2, 5, 9), (2, 5, 10), (2, 6, 8), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 8), (3, 4, 10), (3, 5, 7), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

theorem checked_037 : witnesses037.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses037.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_038 : witnesses038.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses038.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036
#print axioms checked_037
#print axioms checked_038

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_039 : witnesses039.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses039.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_040 : witnesses040.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses040.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_041 : witnesses041.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses041.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_039
#print axioms checked_040
#print axioms checked_041

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_042 : witnesses042.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses042.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_043 : witnesses043.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses043.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_044 : witnesses044.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses044.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_042
#print axioms checked_043
#print axioms checked_044

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_045 : witnesses045.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses045.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_046 : witnesses046.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses046.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_047 : witnesses047.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses047.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_045
#print axioms checked_046
#print axioms checked_047

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_048 : witnesses048.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses048.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_049 : witnesses049.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses049.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_050 : witnesses050.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses050.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_048
#print axioms checked_049
#print axioms checked_050

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038, checked_039, checked_040, checked_041, checked_042, checked_043, checked_044, checked_045, checked_046, checked_047, checked_048, checked_049, checked_050]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09065
