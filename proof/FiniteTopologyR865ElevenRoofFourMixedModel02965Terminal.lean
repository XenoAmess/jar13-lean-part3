module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel02965MaskWindow010

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1408, 1408, 1920, 2016, 2016, 1536, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 136, 144, 257, 258, 260, 328, 336, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 80, 272, 528, 544, 1040, 1056], [129], [130], [132], [260], [257], [258], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6168, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨198, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨165, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨396, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨297, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9600, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨3084, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨330, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨9228, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨98400, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨276096, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨796288, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨9856, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787084, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨526641, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8728, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6796, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨8844, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1049228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨660, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19084, ⟨[(2,7), (3,7), (2,8), (4,8), (3,9), (4,9)], [132]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98501, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨16689, ⟨[(3,6), (4,6), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨396288, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨327971, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨196614, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1114432, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592192, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨17792, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨24600, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786985, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨8745, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨294921, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1081888, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨295200, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5760, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6449, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081632, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨18048, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨98307, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨6482, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨266578, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163845, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98470, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1087505, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨189457, ⟨[(3,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16722, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526674, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨295235, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨691217, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨222226, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨723986, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332352, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨168977, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327690, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114122, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨559392, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328070, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨332422, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3962880, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129937, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081353, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨173065, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨181265, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557073, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨166921, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨787018, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2130185, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨169737, ⟨[(3,6), (4,6), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨181513, ⟨[(3,6), (4,6), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨557833, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2130499, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨169539, ⟨[(0,7), (1,7), (1,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨181827, ⟨[(0,7), (1,7), (1,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨557635, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨8778, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨275476, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨795668, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7188, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5140, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨527380, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17428, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨851986, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819380, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590656, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨792, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨105033, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨107081, ⟨[(3,6), (4,6), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨590400, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨2163264, ⟨[(1,8), (4,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1049129, ⟨[(3,6), (4,6), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨202304, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨214592, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨199785, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1049162, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨660480, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨526922, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨199690, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2163235, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨214563, ⟨[(0,7), (1,7), (0,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202275, ⟨[(0,7), (1,7), (0,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨590371, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨594, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162706, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨214034, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201746, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589842, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049112, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200280, ⟨[(3,7), (4,7), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130464, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨181792, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨169504, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨107050, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨557600, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨98602, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨590602, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98633, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨5900, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨164035, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨3241, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨561, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179660, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1180032, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨3456, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228608, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨656000, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨2228492, ⟨[(3,6), (4,6), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨197266, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591882, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨657420, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨9748, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2170890, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨295301, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2228244, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655380, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16664, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨206144, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2097432, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590168, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202072, ⟨[(3,7), (4,7), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨205834, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨200000, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨17618, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297989, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨9418, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1179850, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨655570, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5330, ⟨[(1,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228434, ⟨[(1,7), (4,7), (1,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨304133, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨300037, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3365, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨9509, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨267557, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨330758, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336902, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨332806, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨17585, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨9385, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨1179817, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨655537, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5297, ⟨[(0,7), (4,7), (0,8), (2,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228401, ⟨[(0,7), (4,7), (0,8), (2,8), (2,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526360, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081516, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨2130100, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557236, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557368, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393509, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1114316, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨2162900, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393542, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨590036, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5528, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196771, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨559276, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨331794, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨562336, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨2102540, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592076, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (2,8), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨595136, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨164140, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨170540, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨203340, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨196940, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨170385, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨267276, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327884, ⟨[(2,7), (3,7), (1,8), (2,8), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨104785, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594950, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨196709, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨203092, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298144, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1064984, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2105368, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145752, ⟨[(3,6), (4,6), (3,7), (4,7)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205929, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114217, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨214129, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589937, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327785, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨201841, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2162801, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨164233, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨397952, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨170633, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨295018, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨167018, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨163942, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨393228, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨17676, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795858, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819314, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081450, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨557170, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1120274, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200466, ⟨[(3,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180180, ⟨[(3,6), (4,6), (2,7), (4,7), (2,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114642, ⟨[(3,6), (4,6), (1,7), (4,7), (1,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081873, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨164660, ⟨[(3,6), (4,6), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228517, ⟨[(3,6), (4,6), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1179941, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨18456, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101577, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨103633, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨115921, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨107721, ⟨[(0,7), (3,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨295084, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨2130034, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657734, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨101546, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12312, ⟨[(3,7), (4,7), (3,9), (4,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103602, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨107690, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨115890, ⟨[(1,7), (4,7), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114403, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨393418, ⟨[(1,7), (3,7), (1,8), (2,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨393385, ⟨[(0,7), (3,7), (0,8), (2,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨267590, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨3398, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨9542, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1081667, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5669, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨527909, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨169074, ⟨[(1,7), (4,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181362, ⟨[(1,7), (4,7), (0,8), (1,8), (2,9), (4,9), (0,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨173162, ⟨[(1,7), (3,7), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨852614, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨592262, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨559493, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨203402, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨3860, ⟨[(3,6), (4,6), (2,7), (4,7), (2,9), (3,9)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197460, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨104754, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99122, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 80, 272, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BcgHAofJAI-RADHFAB6VAAHPAAAMABFjAAohAALDAAA8AAXBAAOfAABeAAQLAAAOAASTAAC4AAUXAAASAAWrAAEKAADoAAZNAAGAAAbZAACsAAdTAAC4AAfrAAEKAAhdAACwAAjnAAEaAAnfAAmLAAF6AAAGAACcAAyBAArfAABeAAtLAAAOAAvTAAC4AAxrAAEKAADoAA0TAAC4AA2rAAEKAA4nAAEaABENAA7DAAAUAA9dAACwABDLABAZAACsABCfAAF6AABYAADSAAC-ABHTAAC4ABJZAACsAB5nABMXAAASABghABPDAADiABXfABSBAACOABUdAACwABWlAAAEAAGoABZdAACwABfLABcNAAEiABeBAAAOAAD6AABqABsfABjBAACOABldAACwABnLAAFeABrNABqDAAAUAAFsAAA0ABudAACwAB4LAB3NABybAAAWAB0BAAAOAB2DAAAUAABYAAA0AABqAAEIAB8TAAC4ACijAB_PAAAMACBrAAEKACDnAAEaACVLACMNACHBAAAOACJDAAAUACLdAAEcAABWACOBAAAOACUhACRDAAA8ACTfAAF6AACcAAC-AChfACchACZDAAA8ACbdAAEcAABWACgNACfdAAEcAABWAAC-AADoACkPAAAMADGnAC3hACoDAADiACwfACrBAACOACtlAAAEACvXAAFWAAA2AC2LACzNAAEiAC1BAAAOAAD6AABqADBfAC6BAACOADANAC9DAAAUAC_LAAFeAAFsAAA0ADFLADEdAAEcAABWAABqAAEIAFLDADKNAAAUAEkhADVBADOLAAAOADQfAABYADSTAAC4ADUrAADcAADoADXTAAC4AEPVAD4jADbXAADQADdrAADcADfdAADeADhlAAB4ADtLADkfAADyADmZAADgADobAAEmADqpAAB6ADsnAADiAACEADvZAADgADxpAAB6AD3fAD0bAAEmAD2nAADiAACEAABMAD6nAADiAEOPAENfAD-LAADyAEAdAABCAECrAADcAEEZAAFqAEGXAAEEAEIbAAAQAEKlAAB4AEMpAAB6AACEAABeAAEIAERlAAB4AEffAEULAADyAEePAEXrAADcAEbXAEaZAAAAAAH2AEdnAADiAAH4AAAKAEjZAEiXAAAAAAEsAAE8AEmTAAC4AE2PAEtLAEqBAAAOAEsrAAEgAADAAE1fAEyBAExrAACGAADAAE0rAAEgAADAAAAYAFAfAE7BAE6nAACOAAC-AE_nAE-LAAFeAAAKAAC-AFKLAFFZAFEBAAAOAAAwAFJVAFIBAAAOAAAwAABQAAAYAGvBAGUfAFPLAAAOAFRTAAC4AFxPAFUjAAGmAFwhAFXNAAD2AFZrAACGAFbdAAEcAFjZAFeXAAAAAFglAAACAFiVAAFqAAA2AFlnAACOAFvVAFoXAAEEAFqbAAAQAFslAABKAFupAACIAACEAADMAAA8AGHVAGAjAF1dAACMAF3rAACGAF_NAF6hAAD2AF8ZAAB2AF-lAABKAACCAAAIAGCrAACGAGGhAGFNAAD2AAAIAAA8AGTZAGKrAACGAGOhAGNNAAD2AAAIAGQlAAACAGSXAAAAAAFEAABQAGWLAAAOAGYTAAC4AGoPAGdjAGcrAAEGAADoAGjVAGgdAABCAGirAAEgAADoAGnhAGmdAAEcAADqAAA8AGuhAGtnAGsNAAEiAAAIAADwAABgAGxTAAC4AIRPAH8hAHXNAG2jAAA0AHMVAG5nAAEiAG7dAABCAHLfAG-ZAAFqAHALAAAYAHCrAAEgAHEXAAEEAHGbAAAQAHIlAAA6AHKpAAA-AACEAABeAHWfAHPnAAEiAHVZAHSlAAACAHUXAAAAAAA2AADMAABeAHzfAHyLAHbdAAEcAHdlAABOAHfrAAEgAHhnAAFeAHrVAHkZAAFqAHmpAABUAHoXAAEEAHqbAAAQAACEAHtjAABqAHxZAHwXAAAAAAA2AADMAAAGAH3VAH2rAAEgAACcAH7jAH6rAAEGAACcAABeAIQfAIHLAICVAIBjAABqAAA8AIElAABOAIGjAABqAAA8AILVAIKrAAEgAADSAIPjAIOrAAEGAADSAAA8AABYAIzhAIyNAIVnAAEiAIpVAIojAInLAIaXAAEoAIcbAAEeAIepAAA-AIglAAA6AIiZAAEkAIkdAAEcAImrAAEgAACEAAAKAAEIAIxLAIslAAA6AIwbAIvZAAHgAABQAAAcAAAKAAAIAI9LAI8fAI3lAABOAI7ZAI6nAAFeAAIAAACCAABYAAAKAT6FAPnPAJCTAAAsAMyhAKNDAJuVAJHjAAA8AJJNAAAIAJLlAAB4AJdLAJOfAABgAJQXAAASAJSbAAAWAJUZAACsAJWdAACwAJYpAAB6AJanAADiAJcrAADcAACEAJfXAAASAJtfAJibAAAWAJkpAAB6AJmnAADiAJorAADcAJqZAACsAJsdAACwAACEAABOAJwjAAA8AKAfAJzLAABgAJ1nAADiAJ3lAAB4AJ5rAADcAJ7pAAB6AJ_XAJ-ZAAAAAADMAAA2AKCnAADiAKMLAKFNAAAIAKLZAKIlAAACAKKXAAAAAAA2AADMAADwALvfAKyBAKRLAAAKAKnVAKUjAABeAKWNAAAwAKYZAACsAKaXAAASAKcbAAAWAKepAACIAKglAABKAKidAACwAKknAACOAKmrAACGAACEAKpjAABeAKrnAACOAKxZAKulAAACAKwXAAAAAAA2AADMAK4nAK1LAAFcAK3NAAFoAAAGALSLAK7jAABqALLVAK-ZAACsALAdAACwALCrAAFaALElAAHYALGpAAFYALIXAAASALKbAAAWAACEALRZALOlAAACALQXAAAAAAA2AADMALuNALlVALWZAACsALYjAAA0ALadAACwALcrAAFkALeXAAASALgbAAAWALilAAGGALkpAAFiAACEALnjAAA0ALtZALqlAAACALsXAAAAAAA2AADMAAAGAMjLALyBAAAKAMQNAL1nAAFoAMHVAL4ZAACsAL6jAAA0AL8dAACwAL-rAAFkAMAXAAASAMCbAAAWAMElAAGGAMGpAAFiAACEAMJjAAA0AMPZAMMlAAACAMOXAAAAAAA2AADMAMaVAMTXAAASAMZlAMWZAAACAMYnAAAEAACiAABsAMejAMdnAAEaAACiAMiZAMhlAAACAABsAACeAMxnAMmNAAFoAMsVAMpXAAASAMrlAAAEAABOAMujAAEaAMwlAAAEAABOAADwAOmfANfLAM2jAABqANOVAM5lAAHYANNNAM8XAAASAM-BAAAKANADAAAIANCbAAAWANEpAAFYANGZAACsANIdAACwANKnAAFcANMrAAFaAACEAAA6ANcNANRnAAFcANTpAAFYANVlAAHYANXrAAFaANbXANaZAAAAAADMAAA2ANenAAFcAAC2AOZNAOAVAN1BANkjAABeANmZAACsANoXAAASANqbAAAWANsdAACwANulAABKANwpAACIANynAACOAN0rAACGAACEAN3DAAAIAN5XAAASAN_lAN8ZAAACAN-nAAAEAADYAAA4AOIjAODBAABeAOFDAAAIAOHnAAEaAADYAOSBAOLlAABKAORXAOOZAAAAAOQnAACOAADMAAA2AOUDAAAIAOYZAOXlAAACAAA4AADWAOlnAOeVAOdlAAAEAAA6AOgjAAEaAOiBAACOAOklAAAEAAA6AAC2APUNAPBLAOuVAOrDAAAIAOtBAAAKAABYAO0jAOxBAAAKAOzDAAAIAABYAO6XAO3ZAAAAAO5nAAFWAADMAPAlAO9BAAAKAO_DAAAIAABYAAA2APLVAPEDAAAIAPKnAPHXAAASAPJlAAAEAABOAADwAPPjAPOnAAEaAADwAPTZAPSlAAACAABOAADsAPmLAPdVAPcnAPZXAAASAPblAAAEAAA6AAC2APhjAPgnAAEaAAC2APlnAPklAAAEAAA6AAC2AAAYAS1VASqjARBhAPsDAAA8AQQBAPvfAABeAQFLAPyNAAGMAP0TAAD-AP2XAAASAP4ZAACsAP6bAAAWAP8pAAEAAP-lAAGyAQAdAACwAQCnAAEaAQErAAEYAACEAQHXAAASAQNTAQKbAAAWAQMpAADkAABUAQPnAAEaAAB8AQSXAAASAQUbAAAWAQWpAAEAAQYlAAGyAQ0fAQbZAACsAQrLAQkTAQfdAACwAQhnAADwAQjrAADoAACEAQmdAACwAQonAAEaAQqrAAEYAACEAQzNAQudAACwAQwnAAEaAQyrAAEYAACEAAAGARALAQ_NAQ4ZAACsAQ6dAACwAQ8nAAEaAQ-rAAEYAACEAABsAABOASDfAREBAABeARGnAAEaARgTARJpAADkARLbAAAWARNXAAASARfNARaLARRDAADaARTZAACsARVdAACwARXrAADoARZlAAGyAACEARclAAGyAReDAADaAAA4AAA-ASCNARjZAACsARzDARmLAAGwARodAACwARqrAAEYARsXAAASARubAAAWARwlAAGyARypAAEAAACEAR1dAACwAR3rAAEYASBLAR6XAAASAR8bAAAWAR-lAAGyASApAAEAAACEAADSAAC2ASFnAAEaASXTASIpAADkASKbAAAWASMXAAASASWLASVNASQZAACsASSBAAD-ASUDAADaAABYAAA-AABUASpNASoLASbZAACsASddAACwASfrAAEYAShXAAASASjbAAAWASllAAGyASnpAAEAAACEAADwAAC2AS0lAStZAAACASvnAAAEASzTASypAADkAAECAAEIAAB-AThjAS-TAS5pAADkAS7nAAEaAS9bAAAkAAAQATAnAAEaATShATJfATIbATFDAAA8ATHdAABEAABCAAAQATRLATQbATNDAAA8ATPdAABEAABCAAAQAADwATgNATZfATYbATXdAABEAABCAAAQATfLATebATddAABEAABCAAAQAADwAAC2ATlTATkpAADkAAECATrhATqlATpnAAAEAAEIAAB-AT5NATyfATxlATwnAAAEAAEIAAB-AT4LAT3bAT2ZAAHgAABQAAAQAABqAAA0Ac-DAYJhAVMBAUFTAUALAAD-AUCfAABYAUEpAAB6AABUAUHfAABYAVJLAUmPAULjAAFsAUNNAAAGAUPlAAB4AUXXAUSnAADiAUUVAAD8AUWZAAAAAADMAUlVAUabAAFMAUcpAAB6AUeZAAFSAUgdAAFKAUinAADiAUkrAADcAACEAAA2AU-VAU7jAUqNAAAGAUsXAADQAUubAAEmAUwlAAB4AUypAAB6AU0ZAADgAU2dAADeAU4nAADiAU6rAADcAACEAU9lAAB4AAB-AVAlAAB4AVIbAVDrAADcAVHjAVGdAABEAABCAAB-AAAQAVLnAADiAADwAVOlAAB4AW8VAWRjAVoTAVTNAADaAVVbAAAkAVXpAAB6AVZPAAEMAVbXAADQAVnfAVmLAVfZAADgAVhdAADeAVjnAADiAVlrAADcAACEAAAKAAEWAVqXAADQAV-fAVtbAAEmAVzNAVwPAAA0AVyLAAAYAAAKAV1pAAB6AV3ZAADgAV5dAADeAV7nAADiAV9rAADcAACEAWQPAWBNAAA0AWDbAAEmAWPLAWGpAAB6AWIZAADgAWKdAADeAWMnAADiAWOrAADcAACEAABOAAEWAW7PAW6LAWnTAWWNAADaAWmfAWZbAAAeAWbpAABMAWdnAADiAWfZAABQAWhdAABWAWjrAADcAWlXAAHeAACEAABeAW5fAWqNAAAYAWsXAAHeAWubAAHkAWwpAAB6AWyZAAHiAW0dAAHmAW2nAADiAW4rAADcAACEAABeAAFgAAB-AX4PAXtLAXSTAXBpAAB6AXPfAXENAAAYAXGbAAAkAXInAADiAXKjAABqAXOXAXNZAAAAAADMAAA2AXRbAAAkAAE6AXmfAXVNAAAYAXhXAXYnAADiAXaZAAAAAXcrAADcAXedAAHOAXgjAABqAADMAXjrAADcAXljAABqAAA2AXsXAXpnAADiAXrZAAAAAAE8AAEsAXxTAXwjAAEMAAFgAX3fAX2XAX1ZAAAAAAFCAAE-AABOAYILAYBTAYAfAX9pAABMAX_bAAAkAAAQAAEWAYHbAYGXAYFZAAAAAABQAAEEAAAQAAAKAcZNAYMTAADaAasPAZJLAYsfAYRjAABqAYTBAAAGAYVlAAGsAYlVAYYXAAE4AYabAAEuAYcpAAG6AYeZAAE0AYgdAAEqAYinAAG8AYkrAAHaAACEAYrXAYonAAFWAYqZAAAAAADMAAA2AYuBAAAGAZIjAZBVAYyXAAE4AY0bAAEuAY2ZAAE0AY4pAAEwAY6lAAHqAY8dAAEqAY-nAAEyAZArAAE2AACEAZDlAAHqAZHXAZGZAAAAAAE8AAEsAABeAaVfAZoBAZNjAAD6AZfVAZQXAAE4AZSbAAEuAZUlAABKAZWpAACIAZYZAAE0AZadAAEqAZcnAACOAZerAACGAACEAZhlAABKAZnXAZkZAAAAAZmnAACOAADMAAA2AaKVAZ7jAZsXAAE4AZubAAEuAZwZAAE0AZypAAEwAZ0lAAHqAZ2dAAEqAZ4nAAEyAZ6rAAE2AACEAZ9bAAEuAZ_XAAE4AaJlAaCZAAACAaIpAaFdAAEqAaHrAAGWAAHKAAHMAAFgAaQjAaPXAaOZAAAAAAH2AAE-AaUXAaTZAAAAAAH2AAE-AafVAaepAaZjAAEwAabXAAE4AadrAAGWAADoAABMAajjAailAAHqAABOAarBAaqZAanXAAAAAaplAAACAAA2AADsAABeAbsfAbdVAbWjAbDBAayLAAAGAa0XAACQAa2bAACKAa4ZAAB2Aa6pAACIAa8lAABKAa-dAACMAbAnAACOAbCrAACGAACEAbVLAbGXAAGuAbIZAAH6AbKbAAH-AbMlAAGsAbOpAAG6AbQdAAH8AbSnAAG8AbUrAAHaAACEAAAKAbclAbZLAAGsAbbBAABKAAAKAAB-AblLAbglAAGsAbkbAbjdAABEAABCAAAQAbrBAbqbAbpdAABEAABCAAAQAAAKAcKLAcFVAcAjAb5XAbyZAAAAAb0dAAHOAb2lAAA2Ab4BAAAGAAEWAb7BAAAGAb_lAb-nAAAEAAIEAAEWAcElAcDnAAAEAAEIAAB-AcJbAcIdAABEAABCAAAQAcSVAcRjAcQnAcPlAAAEAABOAADwAABqAcYjAcXXAcWZAAAAAABQAAEEAABqAc5TAceBAcdpAADkAAA-AcwPAclLAcibAAAkAckpAADkAAA-AcvjAculAcpZAAACAcrnAAAEActpAADkAAA-AAA6AAGMAc4jAc3fAc2LAc1pAABMAAA-AAAKAAAwAAA0Ac9nAc8lAAAEAAA6AAC2Aj6BAf7fAekVAdtjAdOLAdFTAAD-AdHPAABqAdLhAdKNAAAYAAAIAdNlAABKAACAAdQXAACQAdSbAACKAdUpAACIAdWnAACOAdghAdZZAAB2AdbdAACMAddrAACGAdflAABKAACEAdsNAdjlAABKAdrPAdmZAAB2AdodAACMAdqrAACGAACEAACAAAA-AehPAeITAdxLAAD-AdzbAAAeAd1pAACIAeHhAeENAd5ZAABQAd7nAACOAd9dAABWAd_rAACGAeBXAAHQAeDlAABKAACEAeGlAABKAAFmAAA8AeghAedNAeMLAAAYAeOZAAHSAeQdAAHUAeSnAACOAeUrAACGAeWXAAHQAeYbAAHWAealAABKAecpAACIAACEAeflAABKAAFmAAA8AejpAACIAAECAfMTAenpAACIAfDNAe8hAerLAAAYAetbAAAkAe7PAewnAACOAe4ZAezlAAACAe1XAAAAAe3jAAA0AAA2Ae6jAAA0AADMAAAQAe-lAABKAfCPAfBbAAAkAAFGAACAAfFlAABKAfLhAfKPAfJbAAAkAAHyAAAIAAA6AfwPAflNAfQlAABKAfghAfTLAAAYAfdXAfWpAACIAfYnAACOAfaZAAAAAfcjAAA0AADMAffjAAA0AAA2AfkXAfjZAAAAAAFIAAFEAfthAfolAABKAfsXAfrZAAAAAAHuAAHwAfvlAABKAAA6AfylAABKAf6hAf5bAf4jAf3dAABEAABCAAB-AAAQAACAAilLAh0PAf_TAAD-Ag7NAgehAgDjAAA0AgVVAgGZAAFSAgIdAAFKAgKnAAGeAgMrAAGkAgOXAAD8AgQbAAFMAgSlAAGgAgUpAAGaAACEAgXlAAGgAgdXAganAAFWAgcZAAAAAADMAAA2AgyVAgxjAgiXAAD8AgkZAAFSAgmbAAFMAgopAAFOAgqlAAHsAgsdAAFKAgunAAFQAgwrAAFUAACEAAA8Ag6jAg1lAAHsAg5XAg4ZAAAAAAFIAAFEAAA8AhdVAhQjAg_nAAFQAhPhAhCXAAD8AhEbAAFMAhGpAAFOAhIZAAFSAhKdAAFKAhMlAAHsAhOrAAFUAACEAAC2AhchAhTXAAD8AhVbAAFMAhblAhYZAAACAhanAAAEAAHcAAFmAAA8AhvhAhmjAhlXAhiZAAAAAhklAAHsAAHuAAHwAhuXAhpZAAAAAhtlAhsnAAAEAADMAAFmAAHwAhzjAhylAAHsAAA6AAA8Ah2TAAD-AiWhAiPVAiONAiLjAh8XAADIAh-ZAAGiAiAbAAGYAiCpAAGaAiElAAGgAiGdAAGcAiInAAGeAiKrAAGkAACEAiNlAAGgAAB-AAAIAiVNAiUbAiTdAABEAABCAAAQAAAIAikNAijlAigVAifjAicXAAA2AienAAAEAAICAAA8AiiZAAACAABQAACAAAAIAjbPAjETAi1NAiqbAAAkAiwhAitnAAC-AivpAADkAABUAi0lAizpAADkAABUAABOAjDlAi4bAAAkAjCjAi7nAAAEAjBXAi-ZAAAAAjApAADkAABUAAB8AAGwAABOAjMNAjLpAjKnAjJlAAAEAABOAADwAABMAjahAjZpAjUXAjTlAjSnAAAEAADwAABOAjYnAjXlAAAEAABOAAB8AABMAAAYAj5jAjuVAjthAjoTAjnNAjiXAADmAjkZAADEAjmpAADkAABUAAAIAjsnAjrlAAAEAABOAADwAABgAj0TAjzXAjybAAAkAAAQAAEEAj4lAj3nAAAEAADwAABOAABqAnCLAmNfAlMPAkfTAkQVAkBjAABqAkDbAAAeAkFnAADwAkHpAABMAkLNAkKhAAAYAAA8AkPXAkOlAAGQAAFmAAHcAkcNAkThAAAYAkVnAADwAkbZAkYbAAAkAkalAAACAAFGAAGKAkebAAAkAAHyAkrNAkihAAAYAkoZAklXAAAAAknjAABqAAA8AkqjAABqAAA8AlHhAk-XAkvZAAAAAk7lAkyVAAGQAk0nAAAEAk6bAk3dAABEAk5jAABqAADMAAHyAk9jAABqAAFmAlGVAlBjAABqAlFlAlEnAAAEAAHcAAFmAAHwAlLlAlKnAAAEAAC2AAA6AlkTAljNAlQhAAAYAlSpAABMAlijAlfVAlWZAADsAlYnAADwAleXAlbdAADqAldlAAA2AACAAAICAlhbAAAkAAAQAAA8AAAIAmAVAl1hAlwjAltXAlqZAAAAAlsNAAAYAAAIAlvNAAAYAAAIAl0lAlznAAAEAAEIAAB-Al_lAl4nAAAEAl-NAl9jAl8XAAA2AAICAAA8AAAIAACAAmGhAmFbAmEdAABEAABCAAAQAmMNAmLlAmKZAAACAABQAACAAAAIAmxNAmgPAmfhAmcTAmZZAmUVAABQAmWlAAACAmYbAAAkAAE6AmbjAAA0AABeAmejAAA0AABeAABYAmwlAmvjAmoVAmlXAAA2AmnnAAAEAAIEAmubAmrZAAACAmtTAAAkAABQAAAQAABeAAEWAnBlAnAPAm7TAm2bAAAkAm6jAm5pAADkAAH0AABeAm_hAm-nAAAEAACiAABYAAAIAABsAoKhAn1fAn0PAnnVAnUTAnLjAnKNAAA0AAAGAnNbAAAeAnTNAnQZAABQAnSpAADkAAHMAAAGAnejAnbZAnYXAAAAAnaNAAA0AAAGAndNAAA0AAAGAnmlAnhZAAACAnlpAnkrAAGWAAHKAAHMAAFgAnzNAnuTAnrjAAA0AntbAAAkAAFAAnyXAnxZAAAAAAH2AAE-AAAGAAAKAoJjAoEVAn9TAn8NAn7PAAA0AAAKAAAGAoDNAoCnAoBlAAAEAABOAADwAAAGAoIPAoHNAAA0AAAGAAAKAABeAoeNAodlAocjAoZTAoYPAoRZAAACAoTnAAAEAoXVAoWpAADkAAHoAAGKAAAKAobnAAAEAADYAAA8AAA4AAAGBAXFAzGDArfPAokRAAAMApwhAonNAAAIApNLAoqfAABgAosBAAAKApAVAo5TAowlAAB4AoybAAAWAo0XAAASAo2pAAAqAo4ZAABQAABiAo7lAAB4Ao9jAAA8Ao_pAAB6AAHGApCjAAA8ApMnApJTApGlAAAgApIXAAEOAAA2ApLpAAB6AAHGAACOAppTApQlAAB4ApSjAAA8ApeVApVbAAAWApXXAAASApdfApaBAABYApcZAABQAABSAABOApofApnXApipAAAqApkBAABYApmdAAAuAAAyAAA2AABOAptfApsBAABYAAD-ApvpAAB6AABMApyNAAAIAqwTAqRLAqAfAp7VAp4BAAAKAp6lAAHYAAA6Ap9jAABqAp_pAAAqAAA-AqCBAAAKAqIVAqFXAAASAqHZAABQAAGIAqMjAqLnAAEIAACOAqQXAqPZAAAmAAB2AAEoAqbVAqalAqXBAqWfAABKAAAYAqZnAAAgAAGeAAA6AqjjAqifAqfBAABeAqhnAAEIAAGeAAAYAqpBAqoXAqnpAAAqAAA-AAEoAqvfAquXAqtdAAAuAAAyAAEoAAAYArYLAqzBAAAKAq3fAq2lAAHYAAA6ArXnAq8jAq7pAAEAAAA-ArIVArHpArGlArFrArCXAAASArEZAAGEAAGIAACGAAA6AAA-ArWZArVdArUpArTrArSXArRbArQlAACEAAA6AAEeAAEoAACGAAA-AACMAAB2AACOArefArdBArclAABKAAA6AAD-AAAYAuJVAs2jArjhAAA8Ar3RArsBArnfAABeArpLAAAOArrNAAAUAAAYAruNAAAUAr0LArxfAAF6ArzrAAEKAACGAr2rAAEKAAGkAsZfAr6BAABeAsGLAr9NAAGwAsDTAsAXAAASAsCpAABMAAA-AsFlAAGyAAA6AsUNAsJXAAASAsTTAsSZAsNlAAGEAsPbAAAWAsRnAADMAAAiAABSAAD-AsYnAsXlAAGyAAA6AAGeAsrLAsoNAsdBAAAGAsfXAAASAshpAAEAAsnZAsklAAGEAsmnAADMAACOAABiAsqlAAGyAAA6As1NAsyTAsvXAAASAsxpAADKAABUAs0pAAEAAABMAAAYAtWRAtBBAs6LAAAOAtAfAs9NAAAUAs_hAABYAAA0AABqAtDNAAAUAtVhAtQLAtHfAADyAtJlAAB4AtPnAtMZAAGKAtOTAAD0AAGoAACOAtUnAtTTAAD0AAD-AAFQAAA0AtahAtZlAAB4AAB-AuINAt5LAtoTAtfBAAAGAtjfAtipAABMAAECAtlXAAASAtnpAADKAAECAt4lAtrfAAGsAttBAAAGAt3pAt2nAt1rAtyXAAASAt0ZAAGEAAGCAACGAACOAAECAAB-AuHfAt-BAt9lAABKAAB-AuGTAuBXAAASAuFnAuElAACSAAB-AAAiAAD-AABqAAA0AwPjAu0RAuZBAuOLAAAOAuQfAABeAuShAAA8AuWTAuVNAAAUAAAYAuYNAAAUAAAYAubhAAA8AudNAAAUAurLAugfAAF6AumTAulnAukrAAEKAACGAACOAuqZAuprAAEKAACGAABQAuzTAuyfAuxnAuwrAAEKAAGkAAGeAAAYAAD-Au2hAAA8AvqNAvXTAvCLAu7fAAGwAu9BAAAGAvBnAvAXAADOAAEEAACOAvMBAvFfAABeAvLXAvInAADOAvKpAADKAABUAAEEAvWXAvPnAADOAvVdAvUfAvTbAACkAAAQAACOAAAyAAEEAvhLAvafAAGwAvcBAAAGAvgbAvfpAAEAAAHGAAAQAvlfAvkBAABeAAD-AvpBAvolAAGyAABOAAD-AwETAv5fAvuBAABeAvyLAvxpAABMAAA-Av4XAv3dAv2nAAEQAAGeAAAyAAEEAwDLAv-BAv9pAADCAAA-AwCXAwBnAAEQAACOAAEEAAAYAwOnAwJBAwIlAAGyAAA6AwNLAwMlAAGyAAA6AAD-AAC2AxJBAwkRAwbTAwUNAAAUAwWLAAAOAwafAwZhAABYAAA0AABqAwhfAwehAABYAwgNAAAUAAA0AwjLAAAOAABqAw4TAwvNAwoLAAAGAwufAwrhAABYAwtlAABKAAB-AABqAw3hAw0LAwzpAAB6AAECAw2fAABYAABqAAA0AxAhAw7fAABYAw_LAw-lAAB4AAB-AABqAxINAxDLAAAGAxHfAxGlAABKAAB-AABqAAA0AypLAxqfAxXRAxSTAxPNAAAUAxRhAADyAAA0AxUhAADyAxWNAAAUAAA0AxhTAxcNAxbpAABMAAECAxghAxfpAABMAAECAAA0AxlhAxklAAB4AAB-AxpNAxolAAGsAAB-AAA0AyARAxzTAxuNAAAUAxyhAxxnAAD0AACOAAA0Ax9hAx8nAx7ZAx6dAx5pAAB6AAHGAABWAABQAACOAx_NAAAUAAA0AyQhAyHTAyGXAyFnAAEOAACOAAEEAyPZAyOdAyNnAyMpAAB6AAECAACOAABCAABQAyoNAyXTAyWXAyVnAADOAACOAAEEAynZAymdAylnAykbAyjpAyirAyhXAyglAACEAAB-AAEEAACGAAECAAAQAACOAABCAABQAAA0AzFfAy0RAyzTAyuNAAAUAyyhAyxnAAD0AAFQAAA0AAD-AzETAy7NAy6nAy5XAADOAAEEAAFQAzDhAzCXAzBdAzAnAAEOAAFQAAAyAAEEAAA0AAD-AABqA5UBA05PAzKRAAAMAzMLAAAKA0WfAznhAzQNAAAwAzmTAzbVAzUlAABKAzWXAAASAzYbAAAWAzaZAABQAABaAzdjAABeAzjXAzgZAAAmAzilAABKAABcAzllAABKAAA2AADaA0BTAz2VAzrlAABKAztXAAASAz1NAzwbAAAWAzypAAAqAz0ZAABQAAFwAAA6Az4jAABeAz6lAABKA0ANAz_ZAz-XAAAmAAA2AADgAAA6A0VNA0EjAABeA0KVA0HlAABKA0JpAACIAAHEA0MlAABKA0UnA0TXA0SZA0RpAACIAAHEAADgAAA2AACyAADaA0yTA0tNA0chA0blAAGGAABOA0kVA0jlA0gZAABQA0iXAAASAAIMAABOA0ojA0nlAAGyAABOA0snA0rlAAAgAABOAADiA0xnA0wlAAAgAABOAAG8A04hA03NA02pAAFiAABMAADaAAIOA3PjA10VA09fAABeA1VLA1ARAAAOA1KhA1DNAAGMA1FXAAASA1JZA1ITAAH2AADaAABaA1MlAAGyA1UNA1TnA1QXAAASA1SZAADMAAFwAACyAAA6A1jRA1ehA1ZNAAGAA1dnA1crAAEKAAHaAAG8A1inA1hrAAEKAADcAADiA1vNA1shA1pTA1olAAGyAABOA1rlAAGyAABOA1ulAAGyAABOA1zhA1ylAAGyAABOAAAYA2SRA13LAAAOA15fAABeA2JNA18hAAGAA2ETA1_lAAGyA2DnA2CXAAEQAAGQAACyA2InA2HpAAEAAABMAADiA2RTA2QhA2PnA2OrAAEKAAHaAAG8AAAYAADaA26NA2lhA2eTA2XLAAGMA2ZfAABeA2dXA2clAAGyAABOAAEEA2gLAAGMA2ifAABeA2klAAGyAABOA2nfAABeA21LA2wTA2rlAAGyA2vnA2uXAAEQAAEEAACyA20bA2zpAAEAAAHEAAAQA25TA24lAAGyAABOAAIOA3OTA29fAABeA3JLA3AlAAGyA3IhA3HdA3GXA3FbAABIAAAQAAEEAABCAAA6A3NhA3MlAAGyAABOAAAYAADaA4DVA3mRA3TLAAAOA3lfA3ehA3XNAAD2A3ZlAABKA3dTA3crAACUAAE2AADaA3glAABKA3kTA3jnAACaAACyAAEMAABqA32NA31lA3qfAABKA30LA3xTA3uhAAGgA3wnAABGAADiA3zhAAGgAAEMAABqAAB-A4ChA4BlA36fAABKA4ALA3_TA3-nAABGAAEyAADaAABqAAB-AAA0A49hA4mNA4RRA4MTA4JfAAD2A4LLAAAOAABqA4OfAAD2A4QLAAAOAABqA4dTA4YLA4VfAAAYA4XlAAGgAAB-A4cfA4blAABKAAB-AABqA4hLA4glAAGgAAB-A4lfA4klAABKAAB-AABqA4wRA4vTA4qLAAAOA4ufA4tnAACaAAEyAABqAADaA48TA43LA42lA41nAABGAAEyAAB-A47fA46lAABKAAB-AABqAADaA5TNA5STA5HRA5CLAAAOA5GfA5FnAACaAADiAABqA5NLA5MlA5LnAABGAADiAAB-A5RfA5QlAABKAAB-AABqAAEMAAA0A-YhA8fNA6EPA5ZRAAAMA51TA5cjAAA0A5mVA5fnAAC-A5lfA5iLAAAYA5kXAAASAAAiAACOA5yfA5pLAAAYA5vXA5snAAC-A5uZAAAmAADMA5xlAAGGAAA2A50nAAC-AACOA6DLA54fAAAYA56jAAA0A5-VA59pAAFiAAHGA6CnA6BpAAFiAAHGAACOAAD-A60RA6HjAAGAA6bVA6QTA6LnAAC2A6PfA6OLAAAYAAFQAACOA6aLA6TfAAAYA6ZnA6WXAAASA6YpAAA-AAHGAACOAAD-A6lTA6ifA6fLAAAYA6hnAAC2AAFQA6knAAC2AACOA6pfA6oLAAAYAAD-A6zLA6ynA6xZA6wdA6vpAAA-AAHGAABWAABQAACOAABqA7mVA7NjA7ETA65ZAADEA7BLA68fAAAYA6-XAAASA7AnAAC-AACOA7DXAAASAABSA7MLA7HfAAAYA7JXAAASA7LpAAEAAAHGAAD-A7fLA7QfAAAYA7erA7TTAADAA7dpA7clA7bnA7YXAAASA7aZAAGEAAGCAACOAAB-AAECAACGA7lfA7kTA7jrAADAAAEGAAD-AABqA7-jA71TA7uLA7rfAAAYA7tnAAC-AACOA70XA7zdA7yZAAF-AAFSAAAyAAEEA79LA74fAAAYA78bA77pAAEAAAHGAAAQAAD-A8WLA8BfAAAYA8FTA8EnAAC-AACOA8VZA8UdA8TnA8SbA8RpA8QrA8PXA8OlAACEAAB-AAEEAACGAAECAAAQAACOAABCAABQA8efA8dTA8cdA8bnAAC-AAFQAAAyAAD-AABqA9lfA9kLA85PA8kRAAAMA84TA8rVA8oZAABQA8qXAAASAABaA8tjAABqA81XA8wnAADwA8ypAAAqA80ZAAAmAADMA83lAAHYAAA2AADaA9JRA9CVA89jAAF6A9BTA9AnAADwAAEyAADaA9ITA9FjAAF6A9HnAADwAAEyAADaA9XVA9SjA9RTA9OXAAASA9QZAADsAABaAADaA9WTA9VrAADoAAEGAADaA9jTA9gjA9fXA9edA9dZAAF8AAE0AABCAAEEA9inAADwAAEyAADaAAAGA-XLA9-PA99TA9qRAAAMA9wVA9tZAABQA9vXAAASAABaA90jA9zlAAGyAABsA94XA93dAAAuAABmA98nA97lAAAgAAA2AABoAADaA-WjA-HVA-ERA-DrAAEKAACGA-GlAAGyAABsA-NRA-MTA-LrAAEKAACGAADaA-VTA-UdA-TXA-SlAAGyAABsAAEEAABCAADaAAD6AAAGA_sLA_rfA-2PA-hTA-eRAAAMA-gnAADwAADiA-jRAAAMA-1NA-mjAABqA-wVA-plAAHYA-vnA-sXAAASA-uZAAFyAAFwAACyA-0nA-zXAAFuAAHAAADiAADaA_UjA-5RAAF6A_JVA--TA-9nAADwAADiA_INA_BlAAGyA_HnA_EXAAASA_GZAADMAAFwAACyAADaA_NTA_MnAADwAADiA_TNA_SbA_RpAAEAAAHEAAAQAADaA_gVA_fTA_aRA_ZnAADwAADiA_eNA_drAADoAADcAAA0AAEMA_qTA_lRA_knAADwAADiA_pNA_onAADwAADiAAA0AAEMAABYBAWNBAVTA_2PA_xRAAAMA_1nA_0lAAAgAAA4AADiBAUjBABVA_-RA_7ZAAD4A_9lAAGyAAFwBAAlAAGyAAA4BANRBAMfBAFlAAGyBALnBAKZBAJrAAEKAADcAAFSAACyAABYBATfBASdBARlAAGyAAA4AAAyAABYAAFsAAD-AAAGBQ1DBImBBDvhBA6NBArTBAefAABYBAgLAAAGBAinAAC-BAqPBAnVBAmjAAA0AAEaBApjAAA0AAEaAAFcBAtfAABYBAvLAAAGBA5PBAyjAAA0BA2VBA1RAAAUAAHIBA4RAAAUAAHIAAAsBCCLBBpTBA-fAABYBBeVBBHPBBCjAAFsBBEbAAAeBBGnAADYAAEaBBZjBBKnAADYBBMbAABIBBOpAAB6BBQlAAB4BBSXAADQBBUZAADWBBWdAADUBBYrAADSAACEBBbRAAAOBBdrAADSAAEGBBgnAADYBBojBBjPAAFsBBlRAAAOBBnbAABIAAAQAAEaBB3VBBujBBtPAAFsAAAsBB2PBBxRAAAOBBzfAABYBB1pAAB6AAHCAAAsBCBPBB6jAAFsBB8RAAAOBCAXBB_nAAEOAAEaAAIIAAAsBCEfAABYBDCVBC1PBCmTBCdjBCaRBCLbAAAQBCNXAADQBCPlAAB4BCRnAAD0BCTdAABCBCVpAAB6BCXZAABQBCZrAAEGAACEBCclAAB4AABOBCjRBCgbAAAQBCinAAD0AAEaBCllAAB4AABOBCwjBCtRBCqXAADQBCspAAB6AABMBCvpAAB6AABMBC0RBCzpAAB6AABMAAHIBDBjBDAnBC5XAADQBC_TBC8RAAD0BC-lAAB4AABOAAAsAAFcAABqBDeTBDRnBDMPBDHjAAEIBDJlAAB4BDLRAAD0AABOBDORAAD0BDQlAAB4AABOBDdPBDcjBDVlAAB4BDbRBDaZBDZXAAIGAACuAACsAABOAAEaAAFcBDuPBDpjBDkRBDjpAAB6AABMBDoXBDnpAAB6AABMAAIIBDtnBDspAAB6AABMAADwAAAsBF7NBFOTBEhfBD0LAAAGBEWVBELjBD4PAAD6BD6RAAAUBD8nAACiBD-bAACKBEApAACIBECXAACQBEEZAACeBEGdAACgBEIlAABKBEKrAACcAACEBENRAAAUBETPBEQbAAAeBESnAACiAAEaBEVnAACiAAEaBEYRAAAUBEanAACiBEgjBEdPAAD6BEfbAACkAAAQAAEaBEjLAAAGBFBPBE0VBEnRAAAUBEpbAAAeBEtjBEslAAHqAABOBEznBEwXAADOBEylAACSAABOAAEaBE6jBE3RAAAUBE5lAAHqAABOBFAnBE9lAACSBE_RAAAUAABOAAEaBFNnBFERAAAUBFKVBFJjBFIlAACSAABOAABqBFMlAACSAABOAAFcBF6PBFjVBFajBFTfAAD6BFVLAAAGBFXRAAAUBFZpAAEwAABMBFcLAAAGBFeRAAAUBFifBFhpAACIAAHCAAHIBFtjBFmfAAD6BFoLAAAGBFqRAAAUBFspAAEwAABMBF1fBFwRAAAUBF0XBFzpAACIAAHCAAIIBF3LAAAGBF5RAAAUAAHIAAAsBHvTBHGPBGjVBGMLBGBRAAAOBGHjBGEfAABqBGGlAAHsAAA6BGJbAAAeBGLpAADCAAA-BGaRBGRjBGQfAAGmAAAYBGZfBGUbAAAQBGWdAABCBGYnAACaAAEaAAAYBGifBGfjBGelAABKAAA6BGhlAABKAAA6AAAYBGzjBGqLBGnRAAAOBGplAAHsAAA6BGuRBGtfAAGmAAAYBGyfBGxlAABKAAA6AAAYBG7RBG2LAAAOBG6fBG5nAACaAAEaAAAYBHFXBHALBG_pAADCAAA-BHEfBHDlAABKAAA6AAAYAAEoBHQRBHNfBHKLAAAOBHMnAACaAAFoBHPLAAAOAAAYBHujBHhVBHafBHXLBHWpAABMAAA-BHZlAABKAAA6BHgLBHfnBHelAABGAAA6AAFoAAAYBHnLBHmnBHlpAADCAAA-AAFoBHtfBHsnBHrlAABKAAA6AAFoAAAYAAA0BIlPBIQRBH_VBH4jBH1fAAGmBH3LAAAOAAAYBH6LAAAOBH-fBH9rAACUAADAAAAYBIFjBICfAAGmBIELAAAOAAAYBIPZBIMfBILnBIKrAACUAADAAAC-BIOLAAAOAAAYAACsBIkjBIbVBIWLBIVlAAHsAAA6BIafBIZlAABKAAA6AAAYBIjnBIilBIfLAAHsBIhfAABKAAAYAAA6AAC2AAIKAAAsBNcVBL1PBKijBJFNBIshAAA0BI8TBIvRAAAUBI5fBIyLAABqBI0bAAAeBI2XAAE4BI4ZAABQAABSBI7nAAEIAACOBI-RAAAUBJELBJBfAABqBJDpAAEwAAHGAAD-BJ5hBJqTBJfRBJcfBJLLAABqBJNbAAAQBJPXAADQBJRlAAB4BJTnAAD0BJVdAABCBJXpAAB6BJZZAABQBJbrAAEGAACEBJenAAD0AACOBJnfBJiLAABqBJkXAADQBJmZAABQAABSBJpnAAEIAACOBJufBJtLAABqAAD-BJyRBJxpAAB6AAHGBJ4LBJ1XAADQBJ3pAAB6AAHGAAD-BKLRBKETBKBfBJ-LAABqBKAnAAEIAAGeBKDnAAEIAACOBKKLBKHfAABqBKJrAAEGAACGAAD-BKVTBKSLBKPfAABqBKRnAAEIAACOBKUnAAEIAAGeBKhLBKgnBKZfAABqBKbZAADMBKflBKeXAAA2AAGIAAA6AAC2AAD-BLYTBK7NBKmRAAAUBKuLBKtfBKqhAAAYBKsnAADwAAEaAABeBK6nBKxbAAAeBKzhAAC-BK1XAADOBK5fBK4ZAABQAABSAABeAAEaBLLLBLKfBLDhBLAbAAAeBLCnAADwAAEaBLHRBLGnAADwAAEaBLJnAADwAAEaAABeBLRRBLQhBLPnAAD0AAEaAAGMBLXhBLWfBLVlAAB4AAFgAABeAAGMBL0LBLzfBLkhBLdRAADyBLfNAAAYBLhXAAHeBLjpAAB6AAHCBLqNBLnRAAAUBLppAAG6AAHCBLyRBLxnBLuXAAB8BLwpAABUAAHCAAC-AAIKAABeAAD-BNHjBMehBMdTBMANBL7nAAC-BL_fBL-LAAAYAAAKAACOBMcLBMTfBMEnAADwBMGbAADuBMIpAABMBMKlAAB4BMMXAADQBMOZAADsBMQdAADqBMSrAADoAACEBMbnBMWXAADQBMYRAAD0BMalAAB4AAEWAACOAAAKAAAsBM-NBM9LBM0fBMzTBMkpAABMBMmnAADwBMobAACkBMqlAAGsBMsXAAGuBMuZAADsBMwdAADqBMyrAADoAACEAAAsBM8TBM7nBM4lAACSBM6RAAAUAAEWAACOAAAsAAAKBNGLBNFfBNETBNDnAADwAAFoAAAsAAAwAAAKBNbLBNafBNZTBNSNBNNhAAAYBNPpAABMBNRRAAAUAAECBNYhBNVRAADyBNXrAADoAAEGAAA0AAAsAABeAAAKBPuLBOrfBOMTBNtNBNihAAAYBNknAADwBNmpAABMBNsjBNplAAGsBNrbAACkAACoAAEaBN5hBNwnAADwBN4jBNzRAADyBN1PAABqBN3bAADuAAAQAAEaBOBRBN8nAADwBOAjBN_PAABqAAFoAAEaBOHPBOEjAABqBOGnAADwAAEaBOLjBOKnAADwAAFoAAA0BOqPBOPjAABqBOXhBOSRAADyBOWXBOVnAAEOAAEaAAIIBOfNBOaRAAAUBOeXBOdpAAG6AAHCAAIIBOpRBOoZBOnnBOmdBOlpAABUAAHCAACwAAC-AACsAAIKAAAsBPtjBPWPBPHlBOwNAAHqBOyhAAB4BO0RAAB-BO4TBO3ZAAGoAACsBPGnBPFXBPEpBPDrBPCZBPBbBPAdAACEAACwAAESAACsAACGAAA-AAIIAACOBPVZBPUnBPLTAAEIBPTpBPORAAECBPQhAAB6BPSNAAEwAAA6AAHGAACOAACsBPsTBPhNBPgnBPbhAAC-BPdlAACSBPfRAAAUAAEWAACOBPrhBPklAAB4BPqXBPpbBPonAAEOAACOAAE6AAEsAAAwAAAsAABeBQ0PBQXjBQCRBQBTBP0NAAAUBP-hBP3lAAB4BP5nAAD0BP9ZBP8XAAIGAACuAACsBQAnAAEIAAGeAAD-BQWTBQNNBQGlAAHqBQMXBQJnAADOBQLbAACkAACoAAE-BQThBQSXBQRZAAIGAACsAAE-BQVnAAEIAAGeAAD-BQzfBQiRBQbNAAAUBQhhBQgnBQfTAAD0AAD-AAEaAAGMBQqhBQpXBQoTBQnnAAEOAAEaAAD-AAE-BQyNBQxTBQwXBQvnAADOAAEaAAE-AAD-AAGMAABeAAAKBYXhBVCNBTtBBS2TBRxfBQ8LAAAYBReVBQ_RAAD2BRTjBRCPAAA0BREZAADEBRGbAACKBRIXAACQBRKdAADGBRMlAABKBROnAAC-BRQpAACIBRSrAADAAACEBRbPBRWbAAAeBRYZAABQBRanAAC-AAEaBRdrAADAAAEGBRgRAAD2BRwZBRpPBRkjAAA0BRmlAABKBRonAAC-AAEaBRrlAABKBRvjBRuXAAC6AAEEAAB-AACsBShLBSWVBSJjBR2PAAA0BR4RAAAOBR6lAAGgBR8bAABIBR-pAADCBSAZAADEBSCXAADIBSEdAADGBSGnAAC-BSIrAADAAACEBSRPBSMRAAAOBSObAAAeBSQnAAC-AAEaBSTRAAAOBSVlAAGgAAB-BSYnAAC-BSgjBSblAAGgBSdpAADCBSfbAABIAACoAAEaBSzPBSuVBSpRBSmjAAA0BSonAAC2AAEaBSrjAAA0BStnAAC-AAEaBSwnAAC-BSyjAAA0AAEaBS1nAAC-AAFcBTSVBS7jBS6PAAA0AAAsBTRPBTEfBS_RAAD2BTBLAAAYBTDpAACIAAHCBTKLBTHRAAAOBTJpAAGaAAHCBTQRBTPnBTOpAAA-AABMAADwAAHIAAAsBTsPBTVjAAA0BTdfBTYRAAD2BTcXBTbpAACIAAHCAAIIBTlLBTgRAAAOBTkXBTjpAAGaAAHCAAIIBTrRBTqnBTppAAA-AABMAADwAAHIAAAsBUVVBT6jBTxPAAA0BT5TBT4LBT1fAAAYBT3nAAC-AACOAAAKAAAsBUQPBUHTBUARBT_nAAC2AAEaBUELBUDfAAAYAABeBUGnAAC-AAEaBUPfBUMRBULLAAAYAAD-BUOLAAAYAAD-AABeBUULBUTfAAAYAABeAAAKBU5TBUqfBUZLAAAYBUhRBUcnAAC2BUgjBUfPAAA0AAAKAAEaBUpPBUkjAAA0BUoZBUnnAAC-AAEaAACsAAAKBU4jBUtPAAA0BUxRBUwnAAC2AACOBU3LBU2lBU1nAAC-AACOAAEWAAAKAABeBVBLBU8fAAAYBVAjBU_PAAA0AAAsAABeAAD-BXGBBWJVBWIPBVdRBVQjBVJfAAGmBVLLAAAOBVPTBVOnAAEIAAG8AADaBVSLAAAOBVcfBVbTBVWbAAAQBVYdAABCBVanAACaAAEaAADaAAGwBVzLBVyTBVpjBVifAABqBVkbAAAeBVmZAABQBVoXAAD8AABaBVrbAAAeBVxnBVufAADwBVwlAABGAAFmAAEaAADaBWBfBV8jBV7TBV4ZAABQBV6XAACQAABaAADaBWATBV_lAABKAAFmAADaBWHTBWGnBWFjAAEIAAGwAAG8AADaAAAIBXFPBWgRBWVjBWOfAAGmBWQLAAAOBWUTBWTnAAEIAAG8AADaBWdfBWcTBWZLAAAOBWbnAACaAAEaAADaBWfLAAAOAAGwBW2jBW1TBWsLBWrZBWmfAABqBWolAAGoBWqbAABIAAHyAACsBW0ZBWxfBWwXAAGqAAHwBWznAAEIAAG8AACsAADaBXEXBW7fBW6lAABKAAFmBXDLBXCTBXBlBXAnAABGAAEaAAFmAADaAAGwAAHwAAAIBXofBXnLBXWVBXVPBXUTBXNjAABqBXRRBXQnAADwAAEaBXTnAADwAAEaAADaAAAIBXmPBXfRBXajAABqBXeTBXdnAADwAAEaAADaBXlTBXijAABqBXknAADwAAEaAADaAAAIAAAGBYWLBX_VBX-PBXzRBXyTBXxjBXwnAAEIAACOAABeAADaBX9TBX8jBX3ZAABQBX7lBX6XAAA2AABaAABcAABeAADaAAAIBYVjBYUPBYLRBYKTBYFlAAB-BYJZBYInAAEIAACOAACsAADaBYTXBYSlBYRTBYQZAAGoAACsAADaAABsAAHwAAAIAABeAAAGBafVBZ2PBZFTBZEjBYrRBYkfBYfBAAGmBYhLAABqBYjnAAEIAADiBYqBBYnLAAAOBYpnAAEIAADiAABYBY1LBYufAABqBY0BBYxlAAHsBYznAAEIAACyAABYBY_BBY8fBY5lAABKBY7ZAABQAAFwBY-nAAEIAADiBZDNBZCnAAEIAADiAAAGAAA8BZXRBZWjBZRBBZKfAAGmBZMLAAAOBZQNBZPpAAECAABMAAAYBZVfBZULAABqAAD-AABYAAA8BZ1NBZoLBZnjBZkBBZdfAABqBZflAAHsBZjnBZiZAADMAAFwAACyBZmfAABqAABYAAA8BZ0BBZzfBZyjBZtlAABKBZxnBZwZAADMAAFwAACyAAA8AAIOAAD-AADaBaejBadNBaQfBaJBBaITBaBLBZ-RAAAOBaAlAABKAACABaDlAABKBaHnBaGRAACaAACAAACyAAAsBaPLBaOTBaNnAADwAADiAAAsAAAKBacLBabBBaaTBaZnBaWlAABGBaYZAADMAAFwAADiAAAsAABYAABgAAAIAAA8BcfjBb2PBbTBBaylBalRAAB-BarTBaoLAAHsBaqZAAGoAACsBaxNBauLAAHsBawfAABKAAIOAADaBbSZBa_RBa-nBa3fAAGmBa5TAAEIBa7LAAAOBa9rAAEGAADcAACyBbRNBbQnBbDTAAEIBbHLBbGpAAFOAAHEBbPfBbOXBbNbBbMpAACIAAHEAAESAAFEAABOAACyAAA6AACsBbhRBbWlAAB-BbgnBbfZBbefBbbLAABqBbdTAAEIAAD-AABYAACsAACyBbtLBbmNBblfAABqAABYBbslBbrTBbqfAABqAABYAADaAAA6Bb1NBb0TBbzlBbynAAEIAADiAAA4AAD-AAAGBceNBcdTBcQLBcFlBcAfBb9RAABOBb_nAADwAADiBcEBBcDnAABGAADiAABYBcPZBcOnBcJfAADwBcNBBcMRAAAOAACAAABYAACyAACsBccfBcbBBcUlAABKBcaZBcZRBcYnAACaAACyAACAAACsAAAKAABgAAAsAAAIAAA8CQiJB4rFBoODBgthBemVBcnjAAA8BdRPBcqNAAAIBcsTAAAsBc6LBcvfAABgBcxBAAAKBc5lBc0ZAACsBc2RAACABc4nAACyAACaAABKBdGlBc9ZAACsBc_nAACyBdFfBdCBAABYBdERAACAAAAOAADwBdMfBdJBAABYBdLnAADiAABGBdQRBdPnAADiAADwAABOBd1BBdoRBddLBdWNAAAGBdYTAAD-BdalAAA4BdcnAADiAAEIBdlNBdglAAA6BdiTAADaBdkfAABYAABqBdnfAABYAABqBd0lBdrnAACyBdtZAACsBdvfAABYBdzLBdyTAAD-AAEIAABqAAB-BeXlBd4ZAACsBeMRBd7NAAA6Bd9nAACyBeLTBeILBeBfAABOBeDXAAFEBeFbAAESBeHpAAHEAACIBeKpAAHEAAFOAAEIBeOnAACyBeWfBeVTBeULBeTrAADcAAEGAAAOAAEIAAGmBelRBegTBebNAADaBefLBeefAAIOAABKAAHsBekLBejZAACsAAGoAAHsAAB-BfQPBepjAAA8BerNAAAIBe5fBeuLAABgBewBAABYBeyTAAAsBe0nAADiBe4lBe3ZAAFwAADMAABGBfBBBe8LAAAKBe-TAAAsBfAnAADiAADwBfDTAAAsBfLLBfKlBfHnAACyBfJRAACAAACaAABKBfPRBfOlAACAAABKAAAOBgCTBfxRBfUNAADaBfiLBfXBAAD-BfZfAAIOBfbjAAA8BfhlBfenAACyBfgZAAFwAADMAABKBfkjAAA8BfoBBfnfAABYAABqBfwfBfvlBfsnAACyBfuZAAFwAADMAAHsAABqBfzjAAA8Bf5BBf2fAABYBf4LAAD-AABqBgBfBgALBf9NAAAYBf_pAABMAAECAAAOAAGmBgEjAAA8BgeRBgVLBgMBBgJNAAAGBgLnAADiAAEIBgQfBgPnAADiAAEIBgUlBgTZAAFwAABQAABKBgdfBgYBAABYBgclBgbnAACyAAEIAAHsAABqBgmfBghBAABYBglLBgknAADiAAEIAAAOBgsBBgrLBgqnAADiAAEIAABqAAGmBkDNBiABBhffBgyLAAAGBhKVBg1jAABeBg3PAAAIBhBRBg6XAAHwBg8lAABsBg-TAADaBhAZAACsAAGoBhDTAADaBhJlBhGZAACsBhInAACOAAEIAAB-BhMPAAAIBhYRBhPTAADaBhRjAABeBhXZBhUlAABcBhWXAABaAAA2AABQBhaTAADaBhcjAABeBhenAACOAAEIBhhLAAAGBhzVBhkPAAAIBhsRBhnTAADaBhrjBhqnAAEaAADwAABqBhyjBhvTAADaBhxnAAEaAADwAABqBh1PAAAIBh3TAADaBh_jBh8RBh7nAAEaAADwBh-nAAEaAADwAABqBi-VBiDPAAAIBipRBiUjBiHXAAHwBiRfBiKLAAGwBiMTAADaBiOlAAFmBiQnAAEaAABGBiTlAAFmAABKBiWTAADaBigLBiZZAACsBidfBicnAAG8AAEIBifXAAHwAAGqBiiZAACsBiofBinlBimbAAHyAABIAAGoAABqBi1jBiufBitLAAGwAAAOBiwTAADaBi0LBiznAAEaAACaAAAOBi9fBi8LBi5TAADaBi7nAAG8AAEIAAAOAAGmBjAPAAAIBjsRBjXLBjKfBjFTAADaBjHnAAG8BjJjAAGwAAEIBjQjBjNTAADaBjPlAAFmAABKBjSTAADaBjWZBjVXAABaAACQAABQBjZTAADaBjjjBjibBjdnAAEaBjhfBjglAAFmAABGAADwAAAeBjrfBjqbBjpZBjoXAABaAAD8AABQAAAeAABqBj6jBj5LBjwfAAGwBjyTAADaBj4bBj3dBj2nAAEaAACaAABCAAAQAAAOBkCfBkBLBj-TAADaBkAnAAG8AAEIAAAOAAGmBlZBBkyVBkPTBkILAAD-BkOfBkLjAABeBkNPAAAsAAA0AAAYBkffBkSjAABeBkePBkbRBkWLAAAKBkYlAAEWBkanAACOAAC-BkdnAACOAAC2AAA0BkxLBkqRBkjPAAAKBkpjBkmZAACsBkonAAEaAAC-AAA0BkwnBktjAAEaBkvPAAAKAAA0AAC2AAAYBlOjBk5PBk2LAAAKBk4fAABeAAAYBlDTBk8fAABeBlARBk_LAAD-AAAYBlCLAAD-AAAYBlLRBlILBlHnAAEaAAC-BlKfAABeAAAYBlNnAAEaAAC2BlYPBlRTAAAsBlTLAAAKBlXfBlWnAACOAAC-AAAYAAA0BmRTBl2VBldPAAAsBl1jBlufBlnLBliRAAHIBlknAADwBlmpAABMAAA-BltRBlqXAAIIBlspAAHCAAGaAAAOBl0RBlxXAAIIBlzpAAHCAACIAAD2AAA0BmOjBl5PAAAsBmHfBmCLBl9RAAHIBl_nAADwBmBpAABMAAA-BmGRBmFpAAHCAAGaAAAOBmNRBmMLBmLpAAHCAACIAAAYAAD2BmQPAAAsAAA0BnXfBmoLBmXPBmWnAAFcAAC-BmdVBmcnBmbjAAEaAAA0AAC-BmjRBmijBmhnAAEaAAC-AAA0BmnjBmmnAAEaAAC2AAA0Bm0VBmznBmsjAAEaBmylBmxpBmwbAACoAABIAADCAAGgAAC-BnCjBm7PBm6RBm5lAAB-AAGgAAAOBnBRBnAbBm_nAAEaAAC-AAAeAAAOBnWPBnVRBnUlBnTbBnSpBnRZBnQXBnPdBnOnBnNrAACEAADAAAC-AADGAADIAADEAADCAABIAAGgAAAOAAA0BoNLBnsVBnrRBncZAACsBnkPBnjlBngjAAB-BniXAAEEAAC6AABKBnqjBnplBnonAAEaAAC-AABKAAA0AAD2BoMRBn5jBnyPBnxrAAEGAADABn4bBn3ZBn2nAAEaAAC-AABQAAAeBoLPBoKZBoJbBoIXBoHdBoGlBoFnBoEpBoDrAACEAADAAACIAAC-AABKAADGAACQAACKAADEAAA0AAD2AAAYBweBBrpVBpYLBoTPAAAKBoxjBoWfAABeBooRBohhBoaNAAGMBocTAAD-BoeXAAE-BognAAEaAADOBojXAAE-BolTAAD-BonnAAEaAAEOBowNBorhAAGMBotnAAEaBovTAAD-AAD0AAAUBpHRBo0TAAD-Bo-NBo5hBo4nAAGeAAEIBo7XAAE-Bo9ZAACsAAIGBpGlBpBXAAE-BpFnBpEbAACoAACkAADOAAHqBpJTAAD-BpXNBpOhBpNnAAGeAAEIBpWlBpVnBpSZAACsBpUXAACuAAIGAAD0AAB4AAAUBqcfBpbjAABeBpzPBpeTAAAsBpqNBphhAAAwBpplBpkXAAEsBpmbAAE6BponAACOAAEOAAB4BpsnAACOBpyhBpxlBpwRAAEWAAAUAACSAAC-BqDlBp2ZAACsBp4nAACOBqCTBp7pAAHGBqBRBqAhBp_NAAA6AAEwAAB6AAECAAEIBqbNBqahBqZRBqWTBqJnAACOBqLXAAIIBqNpAAA-BqPrAACGBqRZAACsBqTbAAESBqVdAACwAACEBqYZAACsAAGoAAB-AAB4AAHqBq8TBqfPAAAsBq7jBq0hBqtNBqkRAAIKBqmZAACsBqonAAC-BqqdAACwBqspAAHCAABUBqzRBqwXAAIIBqypAAHCAAG6AAAUBq6RBq3XAAIIBq5nAAEaAAEOAADyAABqBrcNBrRhBrKRBrFPBrCjAAA0BrEnAAFoAADwBrJjBrInAAEaAADwAABqBrQnBrNjAAEaBrPPAAFoAABqAADwBrbnBrUjAAEaBraRBrZPBrYbAAAQAADuAABqAADyAADwBrohBrnnBrmpBrhjAAEaBrllBrkbAACoAACkAAGsAABMAADwAAAYBtRPBsAjBrtLAAAKBrvfAABeBrxTAAAsBr5NBr0hAAA0Br4RBr3rAAEGAADoAADyBr_hBr-pBr9RAAECAAAUAABMAAAYBsqhBsLNBsELAAAKBsGfAAAwBsITAAAsBsKnAAFoAADwBsNLAAAKBsXfBsQTAAAsBsSnAACOBsWlBsVRAAEWAAAUAACSBsZTAAAsBsppBsonBsnbBsmlBslXBskZBsjdBsirAACEAADoAADqAADsAAGuAAGsAACkAADwAABMBssTAAAsBtKNBsvLAAAKBs5fBsynAACOBs4XBs3RBs2lAAEWAAB4AAD0AADQBtJnBtIbBtHpBtGlBtFXBtEZBtDdBtCrAACEAADoAADqAADsAADQAAB4AABMAADuAADwBtQnBtNfAACOBtPLAAAKAAAYAAC-BuljBtwTBtVLAAD-BtXfAABeBtnhBtiNBtbRAAIKBtdnAAC-BthXBtgpAAHCAABUAAB8BtmRBtlpAAHCAAG6AAAUBtvRBtuNBttXBtspAAHCAAB6AAHeAAAYAADyBuONBt_LBt6RBt1hAAGMBt3fAABeBt5lAAFgAAB4Bt8hAAGMBt-nAAEaAAD0BuBfAABeBuJhBuGRBuFnAAEaAADwBuInAAEaAADwBuNbBuMnAAEaAADwAAAeBukRBudLBuSnAAEaBucbBubhBuaXBuXfAABeBuZZAABSAABQAADOAAC-AAAeBuffAABeBujhBuinAAEaAADwAAAYAAAUBwDNBvQhBu_RBu2TBurLAAD-ButnAAC2Bu1fBu0ZBuxlAAA6BuzXAAGIAAA2AADMAABqBu6LBu5nAAGeAAEIBu-fBu9nAACOAAEIAABqBvHTBvCLAAD-BvGfBvFrAACGAAEGAABqBvLfBvKnAACOAAEIBvPLBvOnAAGeAAEIAABqBvgTBvdfBvaRBvVLAAD-BvZXBvYpAAHGAAB6AADQBvcpAAHGAAB6BvfLAAD-AABqBvsRBvlfBvknAACOAAEIBvrLBvqXBvpZAABSAABQAADQAABqBvwfBvvnAACOAAD0BwCLBwBbBwAXBv_lBv-nBv9dBv8pBv7ZBv6rAACEAAEGAABQAAB6AABCAAD0AAB4AADQAAAQAABqBwdhBwOTBwNRBwILAAD-BwMfBwLpAAHGAAEwAABqAAAUBwcRBwTfBwSnAACOAAEIBwbLBwabBwZXBwYZAABSAABQAAE4AAAeAABqAAAUAAA0B1WhBzLNBxYTBwjPAAAsBw5RBwmjAAIKBwwVBwpnAAC2BwrlAAA6BwvLBwufAAAYAABKAAHsBw2LBwzfAAAYBw1lAAA6AABKBw4lAAA6AAHsBxLVBxGjBw9ZAACsBxBfBxALAAAYAAAOBxDnAAC-BxFrAADAAACUBxKfBxJLAAAYAAAOAAGmBxTjBxSLBxPfAAAYBxRrAADAAACUAAAOBxXfBxWLAAAYAAAOAAGmByCPBx5RBxcjAAA0BxqVBxlLBxgfAAAYBxinAAFoBxklAAA6AABKBxnnAAFoBxppAAA-AADCBxyfBxtLAAAYBxvnAAFoBxxlAAA6AABGBx2LBx1lAAA6AABKBx4pAAA-AABMBx9fBx8LAAAYAAAOByBLByAnAAFoAACaAAAOBymVByXjByQRByHXAAEoByNLByKfAAAYByMlAAA6AABKByPpAAA-AADCByWLByTfAAAYByVnAAEaAACaAAAOByhLByeRBybfAAAYBydlAAA6AABKBygfAAAYAAGmBylRByklAAA6AAHsAAAOBy-LByxRByqfAAAYByujBytlAAA6AABKBywlAAA6AABKBy7jBy0fAAAYBy6bBy5dBy4nAAEaAACaAABCAAAQBy9fAAAYAAGmBzKRBzFjBzEbBzDpAAA-AADCAAAeBzJfBzIlAAA6AAHsAABqAAAOBz5TBzOPAAAsBzmVBzdjBzWfBzVLBzURAAHIAAAUAAAGBzcRBzZXAAIIBzbpAAHCAACIAAAUBzlfBzkLBzjRBzipAABMAAEwAAAUAAAGAAD6BzwjBzvLBzuRBzrfAAHIBztpAAHCAACIAAAUAAAGBz4fBz3LBz2RBz1pAABMAAEwAAAUAAAGAAD6B0nfB0mLB0JPBz-nAAFcB0IRB0DVB0ClAABOAACSB0FjAABqB0HlAABOAACSAAAUB0XVB0SjB0NnAAEaB0RlB0QRAABOAAAUAACSB0WRB0VlAABOAAHqAAAUB0lRB0kbB0hjB0cnAAEaB0gXB0flAABOAACSAADOB0jlAABOAAHqAAAeAAAUAAAGB1VLB00VB0zRB0ynB0tjAAEaB0xPB0wbAAAQAACkAAD6AACiAAAUB1AjB0_RB06PB05nAAEaAACiB0-bB09nAAEaAACiAAAeAAAUB1UPB1TRB1SnB1RbB1QpB1PXB1OZB1NdB1MlB1LrAACEAACcAABKAACgAACeAACQAACIAACKAACiAAAUAAD6AAAGB4MNB3FLB3EfB2HVB1sTB1dPAAAsB1jjB1gnAADwB1ipAABMAAB6B1pRB1mXAAIIB1opAABMAAB6B1rpAABMAAB6B16nB1vPAAFcB1xjAAEaB15lB10RAABOB12ZAACsB14XAACuAAIGAAB4B2APB1_RB1-lAABOAAB4AAD0B2GjB2FlB2ERAABOAAD0AAB4AAEIB2VPB2KjAABqB2MnAAFcB2UXB2PTAAAsB2TRB2SlAABOAAB4AAD0AADQB2lTB2cjB2ZRAAHIB2bpAABMAAB6B2gRB2fpAABMAAB6B2kXB2jpAABMAAB6AADQB2vjB2qRB2plAABOAAB4B2ubB2tnAAEaAAD0AAAQB2zRB2ylAABOAAB4B3DbB3CXB3BlB3AnB2_dB2-pB29ZB28rAACEAAEGAABQAAB6AABCAAD0AAB4AADQAAAQAABYB3fTB3SVB3JPAAAsB3RjB3QRB3NXAAIIB3PnAAEaAAEOAAAOAAFsB3cjB3VPAAAsB3bRB3afB3ZpAAHCAAB6AABYAAAOB3ePAAAsAAFsB4LfB3sVB3rnB3kjAAEaB3qPB3pRB3obAAAQAABIAAAOAAFsAADYB4EPB3zjB3yRB3xrAAEGAADSAAAOB4DnB4CbB4BpB4AlB3_XB3-ZB39dB38rAACEAADSAADUAADWAADQAAB4AAB6AABIAADYB4KjB4JbB4InAAEaAADYAAAeAAFsAABYB4cTB4bfB4aLB4RPAAAsB4ZjB4WVB4VRAAHIAAAUB4YRAAHIAAAUAAA0AAAGAABYB4qfB4pLB4onB4hPAAFcB4lVB4kjAAEaAAA0B4njAAEaAAA0AAC-AAAGAABYCF9DB_wBB6thB5aLB4xNAAAGB4zTAAD-B5TPB42jAAFsB5KVB4_RB46fAABYB48dAAAyB4-lAAA4AAGyB5BfAABYB5JlB5EnAACyB5GZAAFSB5IrAADcAAEKAAGyB5ORB5NlAAA4AAGyB5SZB5RlAAFwAAGyAAD4B5ZRB5WnAADiB5YlAAA4AAAgAAAMB5cfAABYB6SPB51jB5qVB5hTAAEMB5nRB5kNAAA0B5mnAADiAADwB5pnAADiAADwB5sTAAEMB5yRB5vNAAA0B5xrAADcAADoB50nAADiAADwB6RRB6CVB5_TB56NAADaB58bAAAQB5-pAAHEAAEAB6BnAADiAADwB6OTB6FNAADaB6NlB6InAACyB6MXB6LZAAFwAADMAAASAAGyB6QnAADiAADwAAF6B6oTB6nRB6WNAADaB6mjB6dVB6anAADiB6cXAAHAAAFuB6llB6gnAACyB6kXB6jZAAFwAAFyAAASAAHYAABqAAAMB6sRB6rnAADiAADwAAAMB8nNB7ifB6xLAAAGB7LPB60jAAD6B7EVB6_RB64TAADaB66dAABCB68XAAEEB6-lAABsAAGyB7BTAADaB7DrAACGAAEKB7IRB7HlAABsAAGyB7KrAACGAAEKB7NTAADaB7hRB7cVB7ZjB7WXB7TnAABoB7VlAAA2AAAgB7YdAABmAAAuB7blAABsAAGyB7gZB7fXAABaAAASAABQAAAMB7kLAAAGB8QPB8BRB70VB7pTAADaB7tjB7snAAEyAADwB7vXAAEEB7xdAABCB7zZAAE0AAF8B76jB73TAADaB75rAAEGAADoB78TAADaB8AXB7_ZAABaAADsAAASB8JVB8ETAADaB8IjB8HnAAEyAADwAAF6B8PjB8MTAADaB8OnAAEyAADwAAF6B8mRB8TTAADaB8hVB8gjB8ZXB8YlAAA2AAHYB8fnB8epB8dZAADMAAAmAAAqAADwAABqB8lZB8kXAABaAAASAABQAAAMB_DPB-URB9jVB9MjB81LB8ufAABqB8wTAAD-B8ydAAAyB80nAAFQAAC-B9LfB9ITB85ZAABQB87dAABCB89nAACOB8_bAAAQB9BpAAECB9DrAACGB9FXAAEEB9HlAAB-AACEB9KnAACOAAC-AAAYB9WTB9PLAAD-B9VfB9SbAAAQB9UpAAHGAAEAAAAYB9eLB9ZXAAEEB9bdAAAyB9dZAAFSAAF-B9ifB9hnAACOAAC-AAAYB99jB9sLB9nfAABqB9pTAAD-B9rrAAEGAADAB98fB9vrAACGB97TB9ypAAECB90lAAB-B92nAACOB96XB95ZAAGCAAGEAAASAADAAAAYB-HTB-ALAAD-B-GfB-FXB-EpAAHGAAEAAAASAAAYB-TZB-MLB-LXAABSAAASB-SfB-RXB-QnAACOAAC-AAASAAAYAADEB_CjB-vVB-mTB-jfB-aLAABqB-cnAACOB-eZAABQB-gdAABWB-ipAAHGAAA-B-lLAAD-AAAYB-qfB-pnAACOAAC2B-uLB-tnAAFQAAC2AAAYB-7TB-yLAAD-B-6fB-1nAACOB-5XB-4pAAHGAAA-AAASAAAYB_BnB--fAACOB_ALAAFQAAAYAAC2AAGAB_vRB_UTB_HLAAD-B_TfB_SjB_PVB_MnAACOB_OpAAHGAAFiB_RpAAHGAAFiAAA0AAAYB_ujB_lVB_afB_ZnAACOAAC-B_kLB_fXB_elAAA2AAGGB_jnB_iZAADMAAAmAAC-AAAYB_tnB_ofAACOB_sLB_rXAAAiAAASAAAYAAC-AAA0AAAMCEMPCB3jCBEVCALhB_2NAAA0B_4TAAEMCAERB__LB_8fAABqB_-lAAB-AABKCABlAAB-CADnAADiAABGCAKLCAHfAABqCAJnAADiAACaAAAOCAjNCAaRCAPTAADaCAVLCASfAABqCAUlAAB-AABKCAXlAAB-CAZnAAEyAABGCAcTAADaCAiLCAffAABqCAhnAAEyAACaAAAOCA5RCAuTCArLCAofAABqCAqlAAB-AABKCAtlAAB-AAGgCA0LCAxfAABqCAzlAAB-AABKCA4fCA3lAAB-AAGgAAAYCA_TCA-fCA9LAABqAAAOAAD2CBDfCBCLAABqAAAOAAD2CBiRCBTNCBIhAAA0CBKlAAB-CBSfCBNLAABqCBPTAADaCBRnAAEyAABGAABKCBVlAAB-CBhfCBYLAABqCBcTCBbhAAEMAAGgCBghCBfnAADiAABGAAGgAABKCB2LCBlfAABqCBthCBslCBpTAAEMCBrnAACyAACaAABKCB1NCB0lCBxTAADaCBzrAAE2AACUAABKAAD2AAAOCDTVCC2RCCPNCB8TAADaCCOfCCDLCCAhAAAYCCClAABOAAGyCCNlCCGhAAA6CCIdAABCCCKXAAEECCMbAAAQAABIAAGyAABeCClhCCkfCCXLCCUTAAIOCCWlAABOAAGyCCdTCCabAAAQCCcpAAHEAAEACCjlCCgnAACyCCiXAAEEAAEQAAGyAABeCCtTCCsLCCrfCCqlAABOAAGyAABeAAGMCC1LCC0fCCxXAAEECCzlAABOAAGyAABeAAGMCDSLCDRfCDCNCC7TAADaCC9hAAAYCC_nAAG8CDBrAAHaAAEKCDQhCDJTCDGnAADiCDIpAABMAAEACDPlCDMnAACyCDOXAAGQAAEQAAGyAAGAAABeAAAOCELfCD0LCDnRCDcNCDZhAAAYCDblAABOAAGyCDghCDflAABOAAGyCDkTCDjlAABOAAGyCDmlAABOAAGyCDthCDqnAADiCDsrAADcAAEKCDzNCDwnAAG8CDyrAAHaAAEKAAGACEKRCEBhCEAlCD5NAAA6CD7nAACyCD_XCD-ZAAFwAADMAAASAAGyCEJNCEIXCEFZAABaCEHTAADaAAH2AAASAAGMAAAOAABeCF8RCF7LCEyfCEXTCEShAAIOCEUNAADaCEWpAABMAAFiCEdNCEanAAG8CEclAABOAAAgCEvhCEoVCEljCEinAADiCEklAABOAAAgCEnlAABOAAGyCEqlAABOCEuZCEtXAAIMAAASAABQCExlAABOAAGGCFihCFJTCE2NAADaCFIjCFDVCFClCE7nAACyCE9XAAA2CE_ZAADgCFBpAAHEAACIAABKCFHlCFGpAAHEAACIAABKAABeCFVVCFUjCFTlCFONAAA6CFQZAADgCFSXAAA2AAAmAABKAABeCFhlCFgXCFZNAAA6CFfbCFepCFdZAAFwAABQAAAqAAAWAAASAABKCF6NCFlTAADaCFxVCFwjCFrXCFqlAAA2AABKCFvZCFulAABcAABKAAAmAABeCF5lCF4XCF3bCF2ZAABaAABQAAAWAAASAABKAAAwAAAKAAAMCNlPCK8VCI3jCH-BCGfLCGEfAABqCGWRCGHTAAD-CGRNCGKhAAA0CGMXAAEECGOdAAAyCGQnAAFQAAEOCGTnAAFQCGVXAAEEAADOCGYTAAD-CGeNCGbhAAA0CGdnAAFQAAD0AAAUCHffCHKRCG7hCGkNAAA0CG2TCGnZAABQCGpdAABCCGrnAACOCGtbAAAQCGvpAAECCGxrAACGCGzXAAEECG1lAAB-AACECG4XAAEECG6nAACOAADOCHFTCG-ZAABQCHAdAABCCHCnAACOCHEpAAECAAB6CHHXAAEECHJnAACOAAEOCHYTCHPhCHONAAA0AAAUCHRnAACOCHTZAABQCHVdAABWCHXpAAHGAAB6CHeNCHbhAAA0CHdnAACOAAD0AAAUCHzRCHqTCHnhCHkNAAA0CHmlAAB-AAGsCHplAAB-AAB4CHwNCHthAAA0CHvpAAECAABMCHypAAECAABMCH5TCH4hCH3NAAA0AAAUAADyCH9NCH8hAAA0AADyAAAUCIkRCIRTCIKhCIDNAAA0CIJLCIGfAABqCIIlAAB-AABKAAAGCIQfCINLAABqCIPlAAB-AAB4AABYCIbNCIUhAAA0CIYLCIXfAABqAABYCIapAAECAAB6CIjLCIefAABqCIihCIhlAAB-AABKAABYAAAGCIuTCIpfCIoLAABqAAAOCIthCIsNAAA0AAAUAABYCI2NCI1LCIyfAABqCI0hAAA0AABYAAAOAAAUCKTRCKShCJfNCJGTCI9nAAC2CJDBCJALAAD-CJClAAA6AAGyCJFlAAA6AAGyCJSfCJJLAAAYCJPBCJMXAAEECJOnAACOAAEQCJRpAAA-AADCCJeBCJbLCJWXAAEECJYdAAAyCJanAAGeAAEQCJdpAAA-AABMAABeCJzTCJqLCJnfCJkBAAD-CJmlAABOAAGyCJpBAAD-AABeCJyfCJxBCJubAAAQCJwpAAHGAAEAAAAGAAGwCKJLCKABCJ3XAAEECJ_nCJ6dAAAyCJ8fAACOCJ-bAAAQAACkAADOCKIfCKDXAAEECKHnCKGpAABUAADKAADOAABeCKRfCKQBCKNnAACOCKPXAAEEAADOAAAGAAGwAAA8CKvBCKuhCKtNCKgLCKZTAAD-CKbfAAAYCKdnAAGeCKfrAAGkAAEKCKsfCKnTCKkZAABQCKmrAACGAAEKCKpnAACOCKrrAACGAAEKAAF6AAAUAAA8CK7LCK6fCK5hCK2TCK1NAAAYAAAUCK4NAAAYAAAUAAA8AABeAAAOCMQjCLxRCLuhCLBNAAA0CLRLCLEfAABqCLOBCLHTAAD-CLNXCLKnAAAiCLMlAAB-AACSAAASCLQlAAB-AABKCLjTCLUlAAB-CLifCLhBCLYpAAECCLanAACOCLcrAACGCLgXCLfZAAGCAAGEAAASAAAGAAGsCLtBCLqfCLpXCLopAAECAADKAAASCLspAAECAABMAAAGCLwlAAB-AAB4CMHBCMGNCL1hAAA0CL7LCL4nAAFQCL6TAAD-AAD0CMFfCMElCL_nAACOCMDZCMCTAAGoAAD0AAGKAAB4AADyAAAUCMPLCMKfAABqCMONCMNhAAA0AABYAAAUAAAOCNkhCNRRCMwfCMfLCMWNAAAYCMaTCMZpAABMAAEACMeXCMdpAABUAADKAAASCMjNCMilAAA6AAGyCMvBCMuXCMtpCMoZAABiCMslCMrnAACOAADMAAGEAAEAAAASAAAGCNQBCNFLCM4NCM1nAAGeCM3lAAA6AAGyCNEXCM7TAAD-CM9ZAABSCNDlCNCbCNBnAAAiAADMAAAWAAGEAAASCNPNCNKTCNJlAAA6AAGyCNOXCNNpAAA-AABMAAASAAGwAABeCNdBCNcNCNXLCNWrAAGkAAEKCNbfCNarAACGAAEKAAF6AAAUCNjfCNiLCNhNAAAYAAAUAAAOAABeAAA8CQhRCPWhCPVNCOYTCNxLCNsfAAAYCNuBAAD-CNwlAAA6AABKCOXBCOUfCN1nAACOCORjCOGVCN5ZAAB2CN7dAACMCN9pAAA-CN_rAACGCOBXAAEoCODbAAEeCOFlAAA6AACECOIpAAA-COKlAAA6COMrAACGCOQXCOPZAAGIAAGEAAASCOTpAAA-AAEACOWlAAA6AAHYAAAKCO4LCOvVCOojCOjBCOefAAAYCOgXAAEoCOidAAAyAAAuCOlXAAEoCOnpAAA-AAAqCOqfAAAYCOuBCOtnAAGeAAEIAABeCOxlAAA6CO1BCO0nAAGeAAAgCO3fAAAYAABKCPKfCPJBCPEVCPBjCO-XAAEoCPAZAAB2AAAmCPDnAACOAAEICPIXCPHZAAGIAABQAAASAAAKCPQVCPPjCPOpAAA-AAAqAABqCPUBCPTlAAA6AAHYAAAKAAAICQgNCP7LCPgTCPdfCPcpAABMAAB6CPfBAAD-AABYCP6lCP5jCPuVCPlfAABOCPnXAAA2CPtpCPsBCPrdAAAyAAAuAABYAAAqCP4bCP3XCPyfAABOCP2BCP1ZAABSAABQAABYAAASAAAWAAA8AAB4CQffCQeBCQLVCQKjCQBnAACOCQFTCQEpAAHGAAB6CQJlCQIXAAA2AAEOAAAgAAA8CQTTCQSlCQRjCQQpAAHGAAB6AAA8AAB4CQdlCQcbCQbXCQapCQZZAABiAABQAAAqAAASAAAWAAB4AAAKAABgAAAIAAAMCwERClJFCcGDCVLBCSELCQ9hCQqNAAAGCQslAAA4CQujAAA8CQyTCQxnAADYAAAECQ0PAAAKCQ8ZCQ7nCQ4VAAGKCQ6pAAHoAADkAAAEAAACCRTfCRAjAABeCRGVCRDPAAAKCRFNAAAGAAA0CROTCRJNAAAGCRLnAADwCRNlAABOAAAECRQNAAAGCRSPAAAKAAA0CRVPAAAKCRjVCRYNAAAGCReTCRbXAAE-CRdZAAH2AAAACRijCRhbAAFAAAAkAAA0CR3TCRujCRnlAAFgCRtZCRqpAAHMCRsrAAHKAAGWAAACCRyZCRxNAAAGAAA0CR2XCR1NAAAGAAA0AAAACSBjCSAbCR7NAAAGCR_ZCR-pAAHMAADkAABQAAAeCSDNAAAGAAA0CS6fCSXNCSIlAABsCSKPAAAICSQTCSNhAABYCSPnAACiAAAECSWbCSTjAABeCSVpAAH0AADkAAAkCSpPCSalAAEWCScjAABeCSkVCSfbAAAQCSjZCSiTAABQAAAkAAACCSoXCSnnAAIEAAAEAAA2CSrhAABYCSvTCSujAABeAAA0CSzZCSyjAABeAAA0CS5VCS4lCS3bAAE6AAAkAAACAABQCT8PCTlTCTKVCTFhCTANAAAICTClAACACTEZAABQAAACCTHbAAAQCTJdAABCAABECTWhCTNlAACACTVnCTQNAAAICTSjAAA8CTUXAAICAAA2AAAECTcjCTZlAAB-CTbnAAEIAAAECTgXCTfNAAAIAAAYCTkZCTjNAAAIAAAYAAAACTnNAAAICT7hCT6pCTrjAAA8CTvVCTubAAAQAAAkCT5ZCT4nCTzXAAICCT3dCT2lAACAAAA2AADqAADwAADsAABMAAAYCUqTCUfNCUEhCUBlAAA6CUDnAAC2AAAECUOXCUHVAAHwCUNjCUKlAAFmCUMnAAHcAAAEAABqCUeZCUTlCUSjAAFmAABqCUdVCUcnCUXbAAHyCUbdCUajAADMAABqAABEAAAEAAGQAAAACUphCUkZCUjjAAA8AABqCUoXCUnjAAA8AABqAAAAAAAYCU6VCUvNCUubAAHyAAAkCU5hCU4nCUzZAAGKCU3bCU2lAAFGAAACAAAkAADwAAAYCVKjCVJbCVInCVHpCVENCVBXAAHcCVDlAAFmAAGQCVGhAAA8AAAYAABMAADwAAAeAABqCZLfCWiLCVtPCVQjAABqCVcVCVXTCVUlAABOCVWnAADwAAAECVZXAAEECVbbAAAQAAAkCVehAABgCVkTCVhnAADwCVjlAABOAAAECVmNAAAICVsXCVrZCVqpAABUAADkAADEAADmCWFTCV-NCVxhAAAYCVzpAABMCV5XCV2nAAB8CV4lAABOAAAECV7lAABOCV9nAADwAAAECWApAABMCWCnAADwCWElAABOAAAECWVNCWIlAABOCWUbCWLjAAGwCWTnCWOXAAB8CWSZCWRpAABUAADkAAAAAAAEAAAkCWhbCWchCWZlAABOCWbpAABUAADkCWgnCWfpAABUAADkAAC-AAAkCXUPCXTTCW0hCWnNAAAICWplAACACWtVCWsZAABQAAACCWvjAAA8CWzXCWynAAICAAAEAAA2CW8VCW3NAAAICW5bAAAQCW7dAABCAABECW-NAAAICXCjCXBlAAB-AAGgCXSXCXRZCXQbCXPpCXOlCXNdCXMnCXLrAACEAAGkAAGeAAGcAAGgAAGaAAGYAAGiAADIAAD-CZKTCYPNCXuVCXdhCXajAAA8CXclAAA6AAHsCXnjCXgXAAHwCXmZCXjlAAFmCXlnAADMAAAEAAAACXpXAAHwCXtZCXslAAHuAAHsAAAACX8jCXxhAAA8CX7XCX6bCX1lAAFmCX5ZCX4nAAHcAAAEAAACAAFMAAD8CYOnCX_hAAC2CYNXCYMbCYLpCYKZCYJdCYIlCYHrAACEAAFUAAHsAAFKAAFSAAFOAAFMAAD8AAFQCYthCYaVCYTjAAA8CYZlCYWXAAFECYYZAAFIAAAAAAHsCYcjAAA8CYsXCYrZCYqbCYppCYolCYndCYmnCYlrAACEAAFUAAFQAAFKAAHsAAFOAAFMAAFSAAD8CZJjCY4VCY3lCYyXAAA2CY2nCY1ZAADMAAAAAAFWAAGgCZIZCZHdCZGnCZFrCZEXCZDbCZClCZBpAACEAAGaAAGgAAFMAAD8AAGkAAGeAAFKAAFSAAA0AAD-CajVCZ8TCZZPCZYlCZRhAACACZTbAAAQCZVjAAB-CZXdAABCAABEAABKCZlNCZehCZdlAAA6AABKCZklCZhXAAHwCZjZAAHuAAAAAABKCZ7lCZshCZpXAAFECZrZAAFIAAAACZ6LCZxXCZwjAAA2AAA0CZ5pCZ4nCZ3ZCZ2jAADMAAA0AAAAAACOAACIAAAYAABKCaipCaHNCaGlCaBhAAA6CaDPAAAICaFbAAHyAAAkAABKCaPhCaOlCaLPAACACaNbAAFGAAAkAABKCahLCagbCaTPAAAQCafnCaYZCaXjAADMAAA0CaelCadXCacjAAA2AAA0AAAAAAACAACOAAAkAAAYAACICbbjCaoPCanpAAECAACICbCTCarhAAA8CavNCaulAAFmAABKCbBLCbAZCa_dCa-nCa9rCa8XCa7bCa6lCa5pAACEAACIAABKAAHWAAHQAACGAACOAAHUAAHSAAAYCbaLCbZbCbYpCbHhAAA8CbLNCbKlAAFmAABKCbXZCbWnCbVdCbUrCbTXCbSlAACEAABKAAHQAACGAABWAACOAABQAACIAAAeAAD-Cb7LCb6XCb5bCb4pCb3nCbuhCbjNAAA-CbtlCbmPAACACbsZCbrdCbqrAACEAACGAACMAAB2AABKCb2ZCb1dCb0rCbzlAACEAABKAACGAACMAAB2AACOAACIAACKAACQCcFTCcEPCcBhCcAlAACAAABKCcDNAAAIAAAYAABqAAD-Cg8hCctNCcOTCcLnAAC2CcNlAAA6AAAECcqBCcZPCcSjAAA0CcUfAAAwCcWLAAAKCcYpAAA-AABMCclLCccjAAGMCcelAAA6CckZCcjnCcipAAA-AADkAAAEAAACCcpbCcopAAA-AADkAAAkCcspAAA-AADkCg7TCecPCddfCdALCc5VCc0jAABqCc2XAAEECc4ZAABQAAAACc7jAABqCc9nAADwCc_lAABOAAAECdGVCdDbAAAQCdFdAABCAABECdMjCdJlAAB-CdLnAAEIAAAECdUXCdTBCdQlAAEWCdSnAAIEAAAEAAAGCdcZCdbdCdalCdZBAAEWAAAGAAA2AAHOAAAACdtVCdmLCdhBAAAKCdjbAAAQCdldAABCAABECdslCdpbAAAQCdrdAABCAABEAAGsCd1jCdwlAAB-Cd0LCdzBAAAKAABKAAGsCeJBCd4LAAAKCeIXCeHZCeGbCeFlCeEpCeDdCeCnCeBrAACEAAHaAAG8AAH8AAG6AAGsAAH-AAH6AAGuCebLCeaXCeZbCeYZCeXpCeWlCeVdCeUnCeTrAACEAACGAACOAACMAABKAACIAAB2AACKAACQAAAGCgALCe1fCesVCepjCeiBAABeCekZAADsCeoXCenlAAA2AAACAAAACerlAABOAAHqCeupAABMCe0jCezXCeyrAADoAAGWAAE4AAEwCfjBCfCVCe9jCe6XAAE-Ce8ZAAH2AAAACe_XAAE-CfBZAAH2AAAACfSjCfRbCfQXCfHlAAFgCfPZCfKpAAHMCfOdCfNrAAHKAAGWAAEqAAACAAE4AAEuCfiXCfhbCfgZCffpCfelCfddCfcnCfbrAACEAAE2AAEyAAEqAAHqAAEwAAE0AAEuAAE4Cf_jCfuVCftlCfoXAAA2CfsZCfrnAADMAACOAAAAAABKCf-XCf9bCf8lCf7pCf6ZCf5dCf4nCf3rAACEAACGAACOAAEqAAE0AACIAABKAAEuAAE4AAD6CgefCgdBCgEjAABeCgMVCgLlCgIXAAEsCgKZAAE8AAAAAAHqCgcXCgbbCgaZCgZpCgYlCgXdCgWnCgVrAACEAAE2AAEyAAEqAAHqAAEwAAE0AAEuAAE4AAAGCg6jCg5BCg4lCgpVCgkXAAA2CgonCgnZAADMAAAAAAFWCg3XCg2bCg1pCg0ZCgzdCgynCgxrAACEAAHaAAG8AAEqAAE0AAG6AAEuAAE4AAGsAAAGAABqAADaCj6BCj5lCiMVChRPChCLAAAKChKTChFbAAAQChHXAAEEChJZAABQAAAAChMfAAEWChQpChPbAAAQAAAkAABMChdLChaTChVfAABOChXXAAE-ChZZAAFCAAAAChcjAAFgAAEMCh5TChmfChhXAAEsChlnChkZAAE8AAAAAADiCh4NChtXChsrChrjAAA2AABqAADcCh3nCh2ZCh1rCh0dChzjAADMAABqAAHOAADcAAAAAADiAAAYCiLpCh-fCh9bAAE6AAAkCiKNCiJbCiInCiHjCiEXAAA2CiGZAADMAAAAAABqAADiAAAkAAAYAAB6Ci4jCiPPAAB-CiRLAAFgCilTCiUfAABeCikNCijXCiibCihpCigZCifdCienCidrAACEAADcAADiAAHmAAHiAAB6AAHkAAHeAAAYCi3NCiofAABeCi2bCi1pCi0nCizZCiydCixrCiwXAACEAAHeAADcAABWAABQAADiAABMAAAeAADaCjiTCjhXCjOfCi9PAAEWCjNNCjMbCjBLAABOCjLpCjKZCjJdCjInCjHrAACEAADcAADiAADeAADgAAB6AAEmAAA0CjgbCjbNCjapCjZZCjYdCjXnCjWrAACEAADcAADiAADeAADgAAB6CjfPCjeLAAAKAAAYAAA0AAEmAADQCj4NCj3bCj2pCj1PCj0XCjpfAAEWCjrLAAAKCjzZCjydCjxnCjwrAACEAADcAADiAADeAADgAADQAAEMAAB6AAAkAADaAAB4ClCTClBfCkALCj_nAADwAADiCkkPCkNVCkMlCkFbAAAQCkLrCkIjAAB-CkKdAABCAABEAADcAAB4CkRjCkQlAAB-AAB4CkjNCkiXCkhbCkglCkfpCkeZCkddCkcnCkbrAACEAADcAADiAADeAADgAAB6AAB4AAEmAADQAAAGClAjCk_NCk-lCk3XCkqVAAA2Ck2bCk1pCk0ZCkzdCkynCkxrAACEAADcAADiAAFKAAFSAAB6AAFMCk9nCk8VCk7ZAADMAAAAAAD8AADiAAB4AAAGAAFsAABYClILClHfClGpAABUAAB6AABYAAD-CpdPCmQVClljCliTCldhClQNAAA0ClYfClTLAABqClVbAAAQClXZAABQAAHgClalAAB-ClcnAAEIAAAEClflAAB-ClhnAAEIAAAEClkpAAECAADkCmJTCmInCl3hClqNAAC2ClyfCltLAADwClvbAAAQClxdAABCAABECl0bAAAQCl2dAABCAABECmBfCl6LAADwCl8bAAAQCmADCl_dAABCAABEAAA8CmDbAAAQCmHDCmGdAABCAABEAAA8AAEaCmPpCmOnCmNbAAAQAAAkAAEaAADkCmcjCmTlAAB-CmbZCmanCmXTAAEICmZpAAECAADkAAAEAAACCoGhCnFfCnEnCmzTCmiNAAC2CmkLAADwCmyZCmxdCmwrCmvXCmubCmtlCmspAACEAAEAAAGyAAAWAAASAAEYAACwAACsCnDpCnCbCnBXCm4LAABUCm6NAAA-CnAZCm_BCm-DAABYAADaAAD-AACsAAASAAAWAADkAAEaCoFBCoEnCnrTCnKNAAC2CnqZCnbDCnadCnZrCnQLAADSCnYXCnXbCnWlCnVpAACEAAEAAAGyAAAWAAASAAEYAACwCnpLCnodCnnrCnmXCnlbCnklCnjpAACEAAEAAAGyAAAWAAASAAEYAACwAAGwAACsCoDpCoCbCoBXCnwNAAA-Cn2LCn1lCn0DAAA4AADaAAGyCoADCn_ZCn-dCn9rCn8lAACEAAGyAADoAACwAACsAADaAAASAAAWAADkAAEaAABeCpcDCo5BCo4XCo3bCo2pCo1lCoafCoPLAABOCoRNAABsCoZZCoYdCoXnCoWrAACEAAEYAAEaAACwAACsCo0ZColLCoeNAAAGCokdCojnCoirAACEAAEYAAEaAACwCotTCosdCornCoqrAACEAAEYAAEaAACwCozdCoynCoxrAACEAADoAADwAACwAACsAAGyAAEAAAAWAAASCpbfCpGLCpFXCpATCo_nAAB8AAEaCpEbCpDpAABUAADkAAAWAAASCpaNCpZTCpYXCpXZCpWbCpVpCpUlCpTdCpSnCpRrAACEAAEYAAEaAACwAAGyAAEAAAAWAACsAAASAAD-AAGMAABeAAA8CwDTCsUhCqhfCp0NCpjLAAAYCptVCpqjCpnnAAC2CpplAAA6AAAECpsnAAC2AAEaCpvnAAC2CpzXCpylAAA6AAAEAAASCqILCp_VCp8jCp5ZAADsCp7lAABOAAACCp-nAADwAAEaCqHDCqCnAADwCqGXCqFlAABOAAAEAAASAAAICqcVCqXjCqSXCqNlAAA2CqRBCqQDAABYAAAIAAAKCqWZCqVnAADMAAFWAAAACqbBCqaDAABYAAAIAAAKCqgDCqfBAABYAAAKAAAICrpLCqwNCqlnAAC2CqtVCqsjCqrBCqqlAAA6AAAEAACOAAEaCqvlAAA6AAAECrKVCrDjCq6BCq5DCq2ZAADWCq4lAAA4AAACAAAICrClCq9XAAA2CrBZCrAnAADMAACOAAAAAABKCrJBCrIDCrHnAADYAAEaAAAIAABeCrWBCrVDCrUXCrPlAAA4CrTZCrSnAADYAAAEAAACAAASAAAICrojCrnZCrmXCrlbCrkdCrjlCripCrhnCrgrAACEAACGAACOAACIAABKAACwAAAWAAASAACsAABeCsTjCr8VCrvNCrunAAC2AAFcCr7nCr6pCr5lCr4rCr1XAAA2Cr3ZAADMAAAAAAFaAAHYAAFYAAFcCsSlCr_NAAA6CsRXCsQBCsPDCsObCsNpCsMZCsLdCsKnCsJrAACEAAFaAAFcAACwAACsAAFYAAAWAAAIAAAKAAASAAHYAABqCu6DCtZfCsmLCsZnAADwCslNCsgVCsfjCselAABOAAAEAAEaCskXCsjlAABOAAAEAAASAAFoCtYBCs7NCsyVCsvjCssZAACeCsulAABsAAACCsxnAACiAAEaCs6XCs1lAABsCs5ZCs4nAACiAAAEAAACAAASCtXnCtGVCtFjCtAZAADMCtElCtDXAAA2AAAAAAACAAA0CtWZCtVjCtUdCtTrCtSXCtRbCtQlCtPpAACEAAFiAAGGAAAWAAASAAFkAACwAAA0AACsAAFoAAAKCuXBCuSnCt5LCteNAAAGCtoVCtnjCtiZAADMCtmlCtlXAAA2AAAAAAACAAA0Ct4ZCt3jCt2dCt1rCt0XCtzbCtylCtxpAACEAAFiAAGGAAAWAAASAAFkAACwAAA0AACsCuRjCuCVCt9ZAADMCuBlCuAXAAA2AAAAAAACCuQZCuPdCuOrCuNlCuMpCuLXCuKbAACEAAAWAAASAAFYAAHYAAFaAACwAACsAABqCuWLCuVNAAAGAAFoAAFcCu5LCukVCujjCuinCudZAADMCuhlCugXAAA2AAAAAAACAACOAABeCu4jCu3NCu2ZCu1XCu0bCuzpCuylCuxdCuwnCuvrAACEAACGAACOAACwAABKAACIAAAWAAASAACsAAAwAABeAAAKCvaVCvZjCvKfCvJnCvALAADwCvINCvDZAADMCvHlCvGXAAA2AAAAAAACAAAIAADiCvYLCvXnCvWlCvVrCvUpCvRXAAA2CvTZAADMAAAAAAB6AADcAAB4AADiAABgAAA8CwCjCwBNCwAlCvvLCvuXCvhfAABOCvtbCvspCvrnCvqrCvpZCvodAACEAACwAACsAADcAADiAAB6AAAWAAASCv_fCv-XCv9bCv8ZCv7dCv6pCv5nCv4rAACEAADcAADiAAB6AACwAACsAAAWAAASAABgAAB4AAAIAAA8AAAsC18FCz5DCyWBCyVTCw2PCwVhCwMLAAAKCwOfAABYCwUlCwRZAACCCwTnAAIAAAFeAABOCwXNAAAICw1nCwiVCwbLAAAKCwhlCwebAAAcCwgZAABQAAHgAAA6CwkjAAEICwmLAAAKCw0XCwzbCwypCwxlCwwZCwvdCwurAACEAAEgAAEcAAEkAAA6AAA-AAEeAAEoAAEiCxMhCw5fAABYCxDLCxAVCw9jAAA8Cw_rAADSAAEGCxCrAADSAAEgCxJVCxIlCxHjAAA8AABqAABOCxLjAAA8AABqCxyNCxXfCxUVCxRjAABeCxTrAACcAAEGCxWrAACcAAEgCxZLAAAGCxxdCxwlCxvrCxunCxlVCxkjCxhZAADMCxjXAAA2AAAAAABqCxtZCxspCxrXCxqbAACEAAAQAAEEAABUAAFqAAFeAAEgAABOAAEcCyUjCx_VCx2fAABeCx-nCx5ZAADMCx9lCx8XAAA2AAAAAAACAAEiCyTnCySdCyDfAABeCyRZCyQLCyPrCyOXCyNbCyMlCyLpAACEAAA-AAA6AAAQAAEEAAEgAAAYAAFqAABCAAEiAAA0AAC4CyyfCyxLCywTCyhPCychAABgCyenAADwCygNAAAIAAEiCytjCyoVCylhAAA8CyndAADqAAEcCysdCyrrAADoAAEgAABCCyvrAADoAAEGAAC4AAAOCz4LCz3TCzYPCzDVCy4ZAABQCzCrCy_hCy-lCy9XAAFEAAAAAAACCzBNAAAIAAD2AACGCzLjCzKrCzHhAAA8CzJNAAAIAAD2AACGCzXdCzWrCzPNAAAICzVhCzUZCzTlAACCAABKAAB2AAD2AACGAACMCz2jCzbhAAA8Cz1NCz0rCzzdCzsZCzrnCziVAADMCzqXCzpbCzolCznpAACEAACIAABKAAAQAAEEAACOCzyXCzxlCzwVAAA2AAFqAAACAAAAAAEcAACGAAD2AAGmAAC4AAAOC17NC0ihC0hTC0SPC0JfC0ALAAAYC0GZC0DVAABQC0FBAAAwAAAOC0IBAAAwAAAOC0PBC0MnAAC-C0OLAAAKAAFeC0RnAAC-AACOC0cLC0VfAAAYC0ZBC0YrAADAAAEgC0brAADAAACGC0gBC0frAADAAAEgAAAOAAC4C1yBC1xTC06VC05lC0sfC0pZAAE8C0rXAAEsAAAAC04LC0vPAAAKC03rC00XC0znAAH4AADiC02ZAAH2AAAAAADcAADyAAB4C1SjC1RnC0-PAAEIC1AfAABeC1QLC1PdC1OrC1NZC1MXC1LbC1KlC1JpAACEAAB6AAB4AAAQAAEEAAFqAADcAABCAADyAADiC1wXC1vrC1udC1tlC1iLC1hZC1gpC1bfAABMC1fbC1enAACEAADiAAEmAAB6AADgC1sfC1rZC1qbC1ppC1onAACEAADiAAB6AAEmAADgAADyAAB4AADeAADcAADQAAC4C16LC15fC14TC13rAADoAADcAAC4AABYAAAOAAAUC3KVC3JTC2kjC2jPC2CnAAEIC2ShC2JfC2GLAABqC2IdAABWAAEcC2RBC2MNAAA0C2QDC2PLAAFsAAFeAAAUAACOC2iDC2bfC2WLAABqC2aNC2ZBAAD6AAAOAAEiC2hBC2glC2fXAAA2AAFWAAAEAACOAADiAAAMC3IPC3HrC3GnC21LC2qfAADoC2whC2tNAAC-C2vdAABWAAEcC20DC2zdAABWAAEcAAA8C2_NC2-BC25hAAC-C29DC28fAACcAAF6AAA8AAAOC3FBC3EDC3DdAABWAAEcAAAUAAAOAAEaAAEKAAAMAAC4C4-PC4BjC4ATC3_ZC3QnAAEIC3-XC3rhC3gfC3fdC3WLAABqC3YNAAA0C3ebC3dBC3cDAABYAAAUAAAOAAAWAACwC3qBC3pdC3oLC3lNAAA0C3nDAAFsAAAUAAFeAACwAACOC39DC32fC31dC3wLAABqC30NC3zBAAD6AAAOAAEiAACwC38BC37dC36lAAGoAAAEAACwAACOAADiAAASAACsAAC4C4fhC4WBC4VTC4UrC4TnC4INAAC-C4SDC4RdC4MLAADSC4QZC4PfAABYAAF6AACsAACwAAAUAAEaAAEKAAC4C4efC4dLC4cTC4brAADoAAEKAAC4AAAOAABeC49DC4yBC4xNC4wZC4vTC4urC4tdC4snC4pfAACcC4rLAAAGAAF6AAEaAACwAAEKAAC4AACsAAGAC48fC47LC46TC45XC44rAADoAAEKAAASAAC4AAAOAABeAAA8AAAM"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

#print axioms checked_033
#print axioms checked_034

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02965
