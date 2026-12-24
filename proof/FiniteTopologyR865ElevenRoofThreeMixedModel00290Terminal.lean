module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofThreeMixedModel00290MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 1984, 1984, 1984, 1792, 1792, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 328, 336, 352, 392, 400, 416, 513, 514, 516, 584, 592, 608, 648, 656, 672, 1025, 1026, 1028, 1096, 1104, 1120, 1160, 1168, 1184]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [260], [258], [516], [513], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1539, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨2565, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨6156, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨5130, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨786435, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨791050, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1572870, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨791106, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4673, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4617, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4625, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12929, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨10252, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨4641, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨21249, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2626051, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1575427, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨17306115, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4723203, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨34091523, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨8917507, ⟨[(3,6), (5,6), (0,8), (1,8), (0,9), (3,9), (1,10), (5,10)], [257]⟩⟩,
  .edge ⟨67654147, ⟨[(3,6), (5,6), (0,8), (1,8), (0,9), (3,9), (1,10), (5,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨56623320, ⟨[(3,6,8), (4,6,8), (3,7,8), (4,7,8), (3,6,10), (4,6,10), (3,7,10), (4,7,10)], [328]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3155968, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3145740, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2368000, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨8713, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨5138, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4199554, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨33922, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨819842, ⟨[(3,7), (4,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16782466, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨5538, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨21890, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨807810, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨922274, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨152706, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨938626, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨9180034, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8524930, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨66690, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨852610, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨9310850, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨918146, ⟨[(4,7), (5,7), (1,8), (4,8), (0,9), (5,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨791458, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨67114146, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨67900066, ⟨[(3,6), (5,6), (4,7), (5,7), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313280, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨2359305, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨3078, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨6164, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨14468, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4200580, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨16783492, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨6180, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788998, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨34828, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨5154, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨21762, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨807682, ⟨[(3,6), (5,6), (1,8), (5,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨18444, ⟨[(3,6), (5,6), (2,8), (3,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨791074, ⟨[(3,6), (5,6), (1,8), (5,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨787968, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791058, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨17043968, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4461056, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨33829376, ⟨[(3,6), (4,6), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨3151872, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3180544, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨6212, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨22788, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17307654, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨4724742, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨34093062, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨2363904, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1579074, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1579026, ⟨[(3,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1587330, ⟨[(3,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1579042, ⟨[(3,6), (5,6), (1,8), (5,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1575936, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨1595650, ⟨[(3,6), (5,6), (1,8), (5,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨17831936, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨5249024, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨34617344, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨3148297, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨2621506, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2361868, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17039369, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2131988, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2140292, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2132004, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2148612, ⟨[(3,6), (5,6), (2,8), (5,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2656262, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨10260, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨10372, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10276, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨26884, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2631686, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨67604, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨67716, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨4261924, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨4456457, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4278532, ⟨[(4,6), (5,6), (2,8), (5,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6883334, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨18452, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨4212868, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨18468, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨18692, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨2639878, ⟨[(3,6), (5,6), (1,8), (2,8), (2,9), (5,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨133172, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨4327588, ⟨[(4,6), (5,6), (2,8), (4,8), (2,9), (5,9)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133156, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨133380, ⟨[(2,8), (5,8), (2,9), (5,9)], [260]⟩⟩,
  .edge ⟨11010306, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨11143174, ⟨[(3,6), (5,6), (1,8), (2,8), (2,9), (5,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2621474, ⟨[(3,6), (5,6), (1,8), (5,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2621458, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8650761, ⟨[(3,6), (5,6), (0,8), (3,8), (0,10), (5,10)], [257]⟩⟩,
  .edge ⟨6815874, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨110808, ⟨[(3,6,8), (4,6,8), (3,7,8), (4,7,8), (3,6,9), (4,6,9), (3,7,9), (4,7,9)], [328]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5242892, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨2392576, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨6619648, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨7407616, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1310725, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2654723, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2630147, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨6881795, ⟨[(3,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2626560, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨56733696, ⟨[(3,6,9), (4,6,9), (3,7,9), (4,7,9), (3,6,10), (4,6,10), (3,7,10), (4,7,10)], [584]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34603036, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨66073, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨17825804, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨33289, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨17072640, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1376796, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1344012, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1319436, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1315340, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨33816601, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1378329, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1345545, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1320969, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨33819164, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨17041932, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨4459020, ⟨[(3,6), (4,6), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1316873, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨34605593, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨17828361, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨5245449, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨2359361, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨34606146, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨17828874, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨66626, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33802, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨5245962, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨9226, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2917393, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2925697, ⟨[(3,6), (4,6), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2917409, ⟨[(3,6), (5,6), (0,8), (5,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2934017, ⟨[(3,6), (5,6), (0,8), (5,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2655232, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795665, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨795777, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨795681, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨812289, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2630656, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨853009, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨853121, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨5047329, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5063937, ⟨[(4,6), (5,6), (0,8), (5,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6882304, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨803857, ⟨[(4,6), (5,6), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4998273, ⟨[(4,6), (5,6), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨918577, ⟨[(4,6), (5,6), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨5112993, ⟨[(4,6), (5,6), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨13501569, ⟨[(4,6), (5,6), (0,8), (4,8), (1,9), (5,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6553729, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359313, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨17418, ⟨[(3,6), (5,6), (1,8), (3,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨3150341, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3145796, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨33816641, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1313795, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1591306, ⟨[(3,6), (5,6), (1,8), (3,8), (2,9), (5,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨34078746, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17301514, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1640474, ⟨[(3,6), (4,6), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1607690, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4718602, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨33818178, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨17040906, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨34078786, ⟨[(3,7), (4,7), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨852546, ⟨[(3,7), (4,7), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4457994, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨819722, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨66113, ⟨[(3,7), (4,7), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨795146, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨2114113, ⟨[(3,6), (5,6), (0,8), (3,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨2228833, ⟨[(3,6), (5,6), (0,8), (3,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨10617409, ⟨[(3,6), (5,6), (0,8), (3,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨3148353, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16913, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨131633, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨8520209, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨3148305, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4211329, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨4326049, ⟨[(4,6), (5,6), (0,8), (4,8), (0,9), (5,9)], [257]⟩⟩,
  .edge ⟨7342721, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1327636, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1442356, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨3145748, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨5522052, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨5636772, ⟨[(4,6), (5,6), (2,8), (4,8), (0,9), (5,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨7340164, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2130465, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2147073, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨10519297, ⟨[(3,6), (5,6), (0,8), (5,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3179013, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨8737, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨25345, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨8397569, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨3154437, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4260385, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨4276993, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨12649217, ⟨[(4,6), (5,6), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7406085, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨66177, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨18940449, ⟨[(3,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨18957057, ⟨[(3,6), (5,6), (3,7), (4,7), (0,8), (5,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨1574405, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨4723712, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨33824777, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17426, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨132146, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨3148818, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4211842, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨4326562, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨12715138, ⟨[(4,6), (5,6), (1,8), (4,8), (1,9), (5,9)], [258]⟩⟩,
  .edge ⟨7343234, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨791561, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2130978, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2147586, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨10519810, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3179526, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨9250, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨25858, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨8398082, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨3154950, ⟨[(3,6), (4,6), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨18940962, ⟨[(3,6), (5,6), (3,7), (4,7), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18957570, ⟨[(3,6), (5,6), (3,7), (4,7), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1312262, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨12649730, ⟨[(4,6), (5,6), (1,8), (5,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨7406598, ⟨[(3,6), (4,6), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8393986, ⟨[(3,6), (5,6), (1,8), (5,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3150854, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨2364419, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨17304588, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34081820, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨4721676, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨789509, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨820233, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨17303049, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨34080281, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨4720137, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨17041988, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17039425, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨34092032, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨17306624, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨33829891, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17044483, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4461571, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨791617, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2622985, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1323652, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1315396, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1315348, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨17043473, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2360842, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4462597, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17045509, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨33830917, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34615813, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨17830405, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨5247493, ⟨[(3,6), (4,6), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨1325185, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1316929, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1316881, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨2624524, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨17825860, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17828417, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1586308, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1578004, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1578052, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨34616326, ⟨[(3,6), (4,6), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨5248006, ⟨[(3,6), (4,6), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨17830918, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨6818948, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2624532, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨2624580, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨2394117, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨6621189, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2369541, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨6556292, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨2361876, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨6817409, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2622993, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2623041, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1583114, ⟨[(3,6), (4,6), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨6620163, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2393091, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2368515, ⟨[(3,6), (4,6), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2365445, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1606668, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1582092, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1639452, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨34611212, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨2360850, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨6555266, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1577996, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A6qFAWxXAJsZABJpAAgBAAHTAAACAAJlAAD4AAPDAAMVAABiAAOnAAAMAAB8AARrAACGAAdVAAUnAACeAAWHAAAEAAaPAAZbAABmAAAyAAcJAABkAADoAAfHAAAEAAIsAAyDAAjVAABiAAlnAAAMAAtlAAoTAABeAAqrAACGAAsHAAAEAAIiAAvrAACGAAxHAAAEAABgAA0rAACGAA-TAA3lAABeAA7VAA6HAAAEAABgAA9HAAAEAABgABIVABBnAACeABDHAAAEABHlABGLAABsAADmAAAIAAAAAFDBABMTAAACACalABZVABQDAABiABSnAAIIABUrAAJwABWHAAAEABYJAABkAADoABbrAAJwAB7DABeHAAAEABgnAAAIAB6bABjPAABmABlJAABkABnLAABsABpNAACKABzRABsdAACMAButAAIuABwxAAIwAByzAAIyAAAsAB1tAAIuAB3xAAIwAB5zAAIyAAAsAAFMAB9HAAAEAB_LAABsACZbACCPAABmACEJAABkACYnACXdACIRAACMACWfACLNAACKACVhACOtAAIuACUjACRxAAIwACTzAAIyAAAsAAHUAABQAAA6AAFmAADmAAE4ADUDACdVAABiADTnACwrAChLAABsACjJAABkAClbAADCACntAACQACpdAADYACrNAACKACtxAACOACvfAAC4AAEMADSbACzHAAAEAC1PAABmAC3LAABsAC5JAABkADHRAC8dAACMAC-NAACKADAtAACQADCxAACOADGfADFzAACSAAAsAADyADJNAACKADLtAACQADNxAACOADRfADQzAACSAAAsAADyAAAyAAB8AEkVAD7nADYrAAEAAD6bADbHAAAEADdPAABmADfLAABsADhJAABkADvRADkdAACMADmtAAHOADoxAAIYADufADrNAACKADtzAAIWAAAsAADyADxtAAHOADzxAAIYAD5fAD2NAACKAD4zAAIWAAAsAADyAAAyAD9HAAAEAEBPAEAbAABmAAGKAEhrAEgfAEFJAABkAEHLAABsAETRAEKdAACMAEMNAACKAEShAERzAEQjAADgAABWAAFyAABSAEVNAACKAEfhAEezAEdbAEctAEbxAAECAAF0AAF6AAGKAAFyAABSAAA8AEjJAABkAADoAEmHAAAEAFCnAFBdAEqLAABsAFAbAEtPAABmAEvJAABkAE_rAEyRAACMAE-fAE9tAE2NAACKAE8hAE7xAE6zAAECAAF8AAF-AABQAAGEAAA6AAIsAAE4AAFmAAB8AHbDAFGVAABiAF8nAFXTAFKlAABuAFUrAFNHAAAEAFPJAABkAFRLAABsAFTtAACQAADKAFWHAAAEAABgAFdrAFabAADCAFcHAAAEAAA0AFfHAAAEAF7lAFiLAABsAF6bAFlJAABkAFnPAABmAF5dAFqRAACMAF4hAF3jAF2fAFvNAACKAFxtAACQAFzxAACOAF1zAACSAAAsAAEKAAGWAAEGAAGUAAA0AABgAG8lAGfTAGArAACUAGebAGDHAAAEAGFPAABmAGHLAABsAGJJAABkAGVRAGMdAACMAGOxAACAAGQtAACCAGSNAACKAGUzAACEAAAsAGXxAACAAGZtAACCAGbNAACKAGdzAACEAAAsAAFMAGhHAAAEAGjJAABkAG7rAGmLAABsAG6bAGpPAABmAG5dAGsRAACMAG4hAG3jAG2fAG1tAG0xAGzzAAECAAIOAAIMAAIQAAEKAAGWAAEGAAGUAAA0AAIiAG-HAAAEAHaTAHBJAABkAHZrAHYbAHFPAABmAHHLAABsAHXdAHKRAACMAHWhAHNNAACKAHVxAHUzAHTtAHSfAAECAAIKAADKAAEWAACuAAFOAAFYAAFEAABgAAB8AIpVAIAnAHfrAAEAAHhHAAAEAH_lAHkTAAB8AHmLAABsAH-bAHpJAABkAHrPAABmAH9dAHuRAACMAH8hAH7jAH6fAHzNAACKAH1tAAHOAH3xAAIYAH5zAAIWAAAsAAEKAAGWAAEGAAGUAAA0AABgAIKTAIJlAIErAACUAIGHAAAEAIIJAABkAADoAAAIAIMHAAAEAIolAIPJAABkAIRLAABsAInrAImbAIVPAABmAIldAIYRAACMAIkhAIjjAIizAIhfAIgtAIfxAAECAAF0AAF6AAEKAAFyAAGWAAEGAAGUAAA0AADmAAAIAJrTAJMlAItrAACUAIvHAAAEAIxLAABsAJLbAI0PAABmAJKnAJJdAI4RAACMAI6JAABkAJIfAI9xAACAAJHhAJAtAACCAJGjAJDNAACKAJFzAACEAAAsAAHUAABQAAA6AAFmAADmAAE4AJOHAAAEAJqnAJpbAJSPAABmAJUJAABkAJodAJXLAABsAJnrAJaRAACMAJcNAACKAJmhAJlfAJkxAJjzAJitAAECAADKAAEWAACuAAA6AABQAABgAAFmAAE4AAAIAAAAAPoTAJvBAAACAMDlAKMDAJzVAABiAJ1nAABuAKLrAJ4pAABeAJ6bAAAyAJ8HAACsAJ-JAAJgAKKtAKBPAAJeAKDfAADyAKFhAAD0AKJNAKIxAAISAAIYAADuAAHOAAEAALgVAKzrAKQHAACsAKSnAAB8AKUJAAJgAKWpAABeAKytAKZPAAJeAKlLAKcfAAC0AKebAAAyAKghAADIAKkNAKjxAAISAAF0AADuAKxxAKofAADyAKqNAAISAKwzAKtbAAAyAKvhAAD0AADuAAFyAAF0AAF6ALPHAK2pAABeAK4nAAB8ALOJAK7dAAB4AK9bAAAYALNLALAjAADaALChAADEALExAAEgALGtAAEiALIzAAEeALMNALLfAABwAAECAACqAADmAADoALRnAAB8ALfJALeLALVdAADQALXjAADaALZbAAC6ALdxALcNAAISAACqAAF0AADmAADoAMCHALjrAACsAMBLALmdAAB4AL-PALpbAAAYAL9nAL8RAL7JALupAABeALwjAADaALyhAADEAL0xAAEgAL2fAABwAL4tAAEiAL6zAAEeAAECAAA2AAB0AAEAAMAtAAEiAAA4AAByAAAGANZVAMsHAMHDAABiAMLrAMKnAAJAAAAIAMrnAMqJAMPpAACeAMRdAAB4AMTbAAAYAMpNAMWtAAIGAMYhAADEAMijAMbLAADaAMdfAABwAMfxAAICAMhzAAIEAAECAMkfAABwAMmxAAICAMozAAIEAAECAAEsAAFkAAAIANYrAMvDAABiANXnAMyJAAJUAM0bAAFMANWtAM3pAACeANVxANUzAM7PAAJSANDLAM-fAAC0ANAhAADIANCNAAJWAADuANNRANGdAADWANINAAJWANKfAAFCANMhAAFWAADuANPNAAJWANRfAAFCANThAAFWAADuAAEWAACuAADKAAAIAABgAO1DAOWnAN_rANqHANfpAAAMANhdAAB4ANjJAADoANlbAAAYANnNAACqANpxAAF0AAIUANsJAADoANubAADCANwNAACqAN-tANzLAADmAN9xAN8zAN3PAADsAN5fAAC4AN7hAADOAADuAAEWAACuAADKAOVHAOCpAAAMAOUJAOFdAAB4AOHbAAAYAOTNAOKzAAFyAOMtAAF6AOOhAADEAOQfAABwAOSxAAF0AAECAAEsAAFkAABgAO0rAOzHAOabAAAYAOyJAOdpAAAwAOfdAAB4AOxLAOifAABwAOwPAOljAADaAOnhAADEAOvNAOutAOtxAOszAAAsAAIWAAIYAAHOAAIgAAFGAAFIAAFEAAHgAAEAAPnrAPmHAPVPAO6bAAAYAPUJAO9pAAAwAO_dAAB4APTLAPSRAPDjAADaAPRnAPGfAABwAPIhAADEAPQNAPPtAPOxAPNzAAAsAAIaAAIcAAIeAAEyAAAIAAB0AAByAAA2APXdAAB4APlnAPkJAPbpAAAwAPjLAPebAAAYAPiRAPhjAADaAABIAABCAAByAAA2AAAIAAAGAAIAAUSBASHlARIVAQXrAPunAAIIAPwDAABiAPyHAABgAP0JAAFkAP2NAAEsAQWtAP5PAAFiAQBLAP8bAAC-AP-fAAC0AQAhAADIAADuAQDpAAD4AQVzAQORAQHdAADWAQJbAAJcAQLfAAJYAQNhAAJaAADuAQQbAAJcAQSfAAJYAQUhAAJaAADuAAFyAAF6AQ1HAQanAAIIAQcDAABiAQebAAAYAQ0JAQhpAAD4AQjdAAB4AQzNAQyLAQnjAADaAQphAADEAQrxAACuAQtzAAEWAQvtAADKAQxfAABwAAECAADmAACqAADoAQ3nAAIIAQ5DAABiARHJARGLAQ9dAADQARFNARAjAADaARCbAAC6ARExAAIUAAF0AACqAADmAADoARiDARfrARMnAAAIAROHAABgARQbAAJcARSJAAFkARetARVpAAD4ARXPAAFiARZNAAEsARbfAAJYARdhAAJaAADuAAHOARhnAAAIAAEAASGHARlrAABgARnbAAAYASFnARqdAAB4ASERASDLASAPAR_JARwpAAD4ARyjAADaAR0hAADEAR-NAR3xAACuAR5zAAEWAR7fAABwAR9tAADKAAECAAEyAAA2ASCtAADKAAA4AAByAAB0AAEAAAAGASpDASorASlnASMVAABiASOpAAAMASQbAADCASSdAADYASUfAAC4ASktASXhAADOASjxASaHAAF0AScLAADmASeNAACqASgJAADoASiPAADsAADuAACAAACCASnVAABiAAB8AACUATlVATAnAS_rASuHAAJAASwbAAFMASyJAAJUAS-tAS1pAACeAS3PAAJSAS5fAAFCAS7hAAFWAS9NAAJWAADuAACCAACUATkrATjHATEpAAAwATcPATHbAAAYATJdAAB4ATbLATMfAABwATOhAADGATaNATRjAADeATZxATYJATXtATWzAAAsAACEAACCAAB-AACAAAAOAAB6ATiLATfdAAB4AThjAADeAABKAAB6AAAKAACUAURnAUQHAUPrAUEPATrbAAAYATtdAAB4ATvpAAAwAUDLAUCRAUBJAT0fAABwAT2jAADaAT4hAADEAUAxAT_NAT-tAT9zAAAsAACEAACCAAEyAACAAAA2AAB0AAByAUGdAAB4AUOLAUJpAAAwAUNJAUMfAABwAAA6AAA2AAByAACUAAAGAAB8AVmDAVBrAUenAUdHAUYVAABiAUapAAAMAUcJAADoAAAUAAASAUgVAABiAVAHAUjbAAAYAU_lAUmdAAB4AU-JAUppAAAwAU9LAU8RAUtjAADaAUvfAABwAUxhAADEAU7PAU6NAU5tAU4xAU3zAAAsAAIWAAIYAAHOAAAQAAAWAAAcAAAaAAAUAAB8AAASAVlHAVEVAABiAVknAVHdAAB4AVJbAAAYAVjlAViLAVhRAVgJAVPpAAAMAVRjAADaAVfNAVUhAADEAVePAVXzAAFyAVZfAABwAVbtAAF6AVdxAAF0AAECAAAWAAAQAAAUAAAcAAAaAAAyAAEAAAASAWwVAWNnAVsrAVrHAAJAAAASAWMHAVvbAAAYAWLlAVydAAB4AWKLAWJRAWIJAV3pAACeAV5jAADaAV7hAADEAWHNAWGPAV_fAABwAWBtAAIGAWDxAAICAWFzAAIEAAECAAAWAAAQAAAUAAAcAAAaAAAyAAASAWvlAWurAWtHAWSbAAAYAWUdAAB4AWsJAWXpAAAwAWrLAWqRAWbjAADaAWdfAABwAWfhAADEAWpNAWoPAWntAWmxAWlzAAAsAAAmAAAiAAAkAAAWAAAQAAAcAAAaAAAUAAASAAAeAAAIAAAAAoFpAf2TAaDBAW2lAAD4AXmrAW5ZAAFoAXPVAW8DAAAAAW-HAAAwAXAnAAHMAXCNAAFqAXOtAXFhAAHEAXHJAAGmAXJbAAG8AXLfAAG0AXNPAAGsAADuAAF6AXjDAXSnAAAMAXUHAAAwAXWNAAFqAXitAXZhAAHEAXbbAAG8AXdJAAGmAXffAAG0AXhPAAGsAADuAAHOAXlHAAAwAAAGAYyZAXxVAXqDAAAAAXsnAAHMAXuHAAASAXwJAAAUAADoAYPDAX0nAAAMAX2HAAASAYObAX5LAAAaAX7NAAAQAX9tAAI4AX_JAAAUAYBPAAAWAYJRAYEdAAAcAYGxAAI2AYIzAAI0AAAsAYLxAAI2AYNzAAI0AAAsAAFMAYRHAAASAYtnAYsbAYrdAYWLAAAaAYYPAAAWAYaRAAAcAYqfAYdJAAAUAYphAYgNAAAQAYitAAI4AYojAYlxAAI2AYnzAAI0AAAsAAHUAABQAAA6AAFmAAE4AYxbAYwLAAAaAADmAAE4AZaVAY1DAAAAAY3nAAHMAZLHAZKJAY7bAAA0AY9hAAEGAZJNAZAxAAEIAZCtAADwAZILAZFfAAEKAZHzAAEEAAECAADmAACqAADoAZZJAZYNAZXtAZWLAZRhAAGIAZTjAAGWAZVxAAJCAAF0AADmAAF6AACqAADoAZeDAZdnAAAMAAEAAaCnAaBHAZ2PAZ1JAZkhAAEGAZ0LAZnbAAA0AZxRAZqtAADwAZsxAAEIAZufAAEKAZwzAAEEAAECAZzdAAGUAAB0AAByAAA2AaALAZ7dAZ6JAAGUAAA2AZ_RAZ-tAADwAAA4AABCAAByAAAGAAEAAcxlAayDAaHVAAH2AaJnAAAMAadZAaMrAACUAaOHAAEUAaQxAACAAacbAaTtAACCAaVJAAIoAaXNAAImAaZPAAIkAabzAACEAAAsAAFMAaxrAagHAAAwAawtAavxAakNAAFqAamfAADyAaoJAAGmAaqPAAGsAasbAAAyAauhAAD0AADuAAIYAAHOAAEAAbqVAa1nAAB8AbLrAa4HAAAwAa6ZAACUAbKtAa9JAAGmAa_NAAFqAbJzAbCPAAGsAbEfAADyAbGbAAAyAbIhAAD0AADuAAFyAAF6AbhHAbOZAAEUAbgJAbRxAAEIAbTzAAEEAbfNAbWtAADwAbeLAbZbAAESAbbfAAEQAbdhAAEOAAECAADmAACqAADoAbpJAbkZAAIoAboxAbnNAAJCAACqAAF0AADoAcIZAbtHAAEUAbvrAACUAcFnAcEdAcDbAb0PAAIkAcCfAb3xAACAAb5JAAGiAcBhAb8tAACCAb-NAAImAcAzAACEAAAsAABQAAA6AAE4AAFmAcHJAAIoAADoAcwHAcLrAAAwAcvnAciPAchJAcgLAcRdAAGiAcfRAcUxAAEIAcWbAAESAcYhAAEOAcatAADwAccfAAEQAcezAAEEAAECAAB0AAByAAA2AcuLAcndAcmJAAGiAAA2ActRAcsJAcrtAADwAAA4AAA2AABCAAByAAEAAAAGAeZVAdoDAdPHAc2rAAAwAc4ZAAAGAc6nAAAMAdONAdNJAc-bAAE4AdAdAAFmAdCxAAEIAdEtAADwAdMPAdHfAAA6AdJhAABQAdLzAAEEAAECAAFiAAFkAAEsAdnrAdSZAAH-AdUnAAAMAdWNAAFqAdmxAdltAdaPAAGsAdcbAAHwAdeJAAGmAdkzAdhfAAHoAdjhAAH6AADuAAEWAADKAACuAABgAeAHAd_nAdsrAAAwAduZAAJ-AdwxAAEIAd-JAd9NAd0bAAJ0Ad2tAADwAd4fAAJyAd6hAAJ2Ad8zAAEEAAECAAEsAAFkAAAIAeYnAeXrAeEZAAEAAeGNAAFqAeWxAeVtAeUzAeLJAAGmAeNPAAGsAePbAAFMAeRfAAFCAeThAAFWAADuAAFsAADKAACuAABgAAAIAfFDAecnAAAMAeyrAefHAAAwAehJAAGmAexZAewbAelNAAFqAevtAeuxAetzAeshAerfAAECAAIKAAFOAAEWAACuAADKAAFEAAHgAfEHAfDJAe2tAADwAfCZAfBPAfANAe_bAe-fAe9hAADuAAFWAAFCAAFMAAEsAAFiAAEAAAFkAABgAfhrAfIHAAAwAfgnAffZAfMNAAFqAfebAfPJAAGmAfddAfcxAfbzAfatAfVPAAGsAfZfAfYhAAECAABQAAA6AADKAAEWAACuAAFmAAE4AAAGAAAIAf1nAf0HAfzZAfyNAfntAADwAfxPAfwbAfvJAfufAfthAADuAAJqAAJsAAFkAAJuAAFiAAEsAAIAAABgAAAIAjiBAf5lAAD4AhRDAhKVAgzZAf-rAAH-AgAHAAAGAgKPAgDtAAA4AgFnAAAMAgHxAAA-AgJfAAA6AADyAgMnAAAMAgybAgPLAAByAgjRAgSdAAB0AgUvAAHuAgWxAAJQAgifAgZtAAJOAghhAgcJAAA2AgeNAAEyAggzAAJMAAAsAAD0AADyAglxAAJQAgxfAgoJAAA2AgqtAAJOAgwhAgtNAAEyAgvzAAJMAAAsAAD0AADyAAAyAhJrAg2nAAAMAg4HAAAwAg6fAAHoAhIxAhHtAg-hAAH6AhAbAAHwAhCNAAFqAhEPAAGsAhGJAAGmAADuAACCAACAAACUAhOrAhNnAAAMAAB8AhQnAAAMAAB8AizVAh-nAhpZAhWrAAEAAhYHAAJ-AhaxAAIYAhobAhnfAhetAAHOAhgJAAJIAhiNAAJKAhkPAAJGAhmzAAIWAAAsAADyAAAyAh9rAhsHAAAwAh8tAh7xAhwNAAFqAhybAAFMAh0JAAGmAh2PAAGsAh4fAAFCAh6hAAFWAADuAACAAACCAACUAiUrAiBHAAAwAiTZAiENAAFqAiSfAiRhAiQtAiPzAiKPAAGsAiObAiNxAAECAAF0AAGKAAGAAAF6AAGCAAGGAAAKAiyZAinHAimNAiZxAAEIAilfAictAADwAikPAijJAiibAihhAADuAAD0AAAyAADoAADsAADyAACqAixfAiwNAivbAiutAitxAAJCAAF0AAF6AAAyAACqAADyAACUAjhnAjKHAi3rAAAwAjJZAjIfAi7tAADwAjHhAjGbAjFJAjEPAjBzAAEEAjDNAADuAAF8AAJ8AAJ6AAAyAAD0AADyAACUAjgrAjfZAjONAAFqAjetAjdbAjcfAjTJAAGmAjbdAjahAjZxAjYzAAECAAF8AAF-AAEyAAFmAAE0AAE4AAGEAAAGAAIsAAB8AlwDAlBVAkeZAjnrAAH-AjpHAAAGAkdlAkAPAjtLAAByAj3dAjwtAAA4Aj2bAjzRAABCAj1hAABQAAG-AAA0Aj_bAj6nAAAMAj8hAABQAj-tAAA4AAG-AAA0AkCLAAByAkchAkbbAkGnAAAMAkYdAkJRAAB0AkLJAAA2AkXjAkWfAkPNAAEyAkRtAAJOAkTxAAJQAkVzAAJMAAAsAAEKAAGWAkaNAAEyAAGMAAA0AAHGAABgAkirAkhHAAAwAAASAlAHAk_lAkmbAAE4AkodAAFmAk-NAk9RAk8JAktnAAAMAk7LAk6PAkxhAABQAkzfAAA6Ak1xAAEIAk3tAADwAk5zAAEEAAECAAAWAAAaAAAUAAAcAAAQAACUAAASAlDnAAAMAlbrAlGHAAAwAlalAlZZAlKJAAGmAlYhAlXbAlWtAlVxAlQNAAFqAlUfAlTzAAECAAIOAAEKAAIMAAIQAAA0AAEGAAASAAB8AlvlAluHAltZAlsNAlhtAADwAlrhAlqJAlpbAlofAlnPAADuAAJiAAFCAAFMAAJkAAFWAAJmAAEAAAIiAAB8AoEVAnJnAmcZAl1HAAJ-Al3rAAEAAmblAl6NAAJKAmabAmZhAl-JAAJIAmYdAmLjAmKfAmDPAAJGAmFtAAHOAmHxAAIYAmJzAAIWAAAsAAEKAmXLAmWvAmPPAAJGAmRtAAHOAmTxAAIYAmVzAAIWAAAsAAGQAAGOAAGMAAGIAAA0AABgAnIHAmfrAAAwAnHlAnGLAnFJAnENAmlbAAJ0AmzRAmoxAAEIAmyPAmrfAAJyAmthAAJ2AmvtAADwAmxzAAEEAAECAAAWAnDdAm2xAAEIAm4hAAJ2AnCPAnBvAm8fAAJyAm-tAADwAnAzAAEEAAECAAG6AAAWAAAcAAAQAAAUAAAaAACUAAASAnhrAnMHAAAwAnglAnfZAnQJAAGmAnehAndbAnUNAAFqAnczAnbtAnafAnZxAAECAAF0AAEKAAF6AAFyAAA0AAEGAAASAAAIAoDlAoCZAn1HAn0NAnzLAnotAADwAnyJAnxhAnwbAnvPAnufAADuAAD6AADsAAD8AAD-AADoAADmAACqAoBNAoAJAn_bAn-fAn9tAn8xAAJCAAF0AAF6AAD6AAA0AADoAACqAAAeAAAIAAAAAwrBAsqTAqhZAo2DAoLVAAAAAo1nAoOlAAAIAoQrAAAeAoSHAAASAo0bAoVLAAAaAoldAoYRAAAcAoaJAAAUAocNAAAQAoePAAAWAogtAAAkAoixAAAiAokzAAAmAAAsAonNAAAQAopvAAAoAorPAAAWAottAAAkAovJAAAUAoxxAAAiAozzAAAmAAAsAAAuAACeAp6VApZnAo6lAAB8Ao8rAAEAAo-HAAASApYbApBLAAAaApDtAAHOApXhApGNAAAQApIPAAAWApKJAAAUApSRApNdAAAcApPxAAIYApRzAAIWAAAsApUxAAIYApWzAAIWAAAsAAD2AAAuApbHAAASAp3rApelAACUAp2dAphJAAAUApjNAAAQAplRAAAcApnLAAAaAp1zAp0bAprPAAAWApzfApyhApxtApwxAAECAAF0AAF6AAF2AAF4AAJoAAFyAAFwAp5JAAAUAADoAp8HAAASAqarAp_lAACUAqZdAqCNAAAQAqYbAqFRAAAcAqHLAAAaAqXnAqKPAAAWAqMJAAAUAqWhAqVfAqUtAqTxAqSzAAECAAEuAAEwAAE2AAA6AABQAACeAAE4AAFmAqgnAqfbAqeJAAAUAAHWAAAuAACeArdVArcrAqlDAAAAAq5nAqolAAB8AqqHAAIiAq4tAqthAAFWAqvbAAFMAqxJAAJkAqzNAAJmAq1fAAFCAq3PAAJiAADuAACkArVHAq8lAABgArULAq_bAAA0ArTNArChAAGIArEdAAGMArGjAAGOArIfAAEKArSJArRPArQtArPxArOzAAAsAACmAACiAACkAACaAACYAACWAACcArbNArYlAAEsAradAAGMAAFwAACWAACGAr1DAr0rArznArilAAAIArytArlhAAD-ArnbAAD8ArpNAACqArrfAAD6ArtJAADoArvPAADsArxHAAF6AADuAACkAACeAACGAsprAsoHAr5lAABgAsnLAsWPAr9hAAHGAr_bAAA0AsVnAsEdAsDNAAGMAAEyAsURAsTJAsIjAAGWAsKfAAEKAsSNAsRtAsQxAsPzAAAsAACmAACiAACkAAEyAAA2AAB0AACeAsgdAsZbAAA0AsfnAsehAsdtAAG-AAA4AABQAACaAsmRAsltAskhAAG-AABQAAA4AABCAAByAAAGAACGAwqlAvjVAuCDAttZAswnAAAIAsyrAAIAAs0HAAAGAs-PAs3tAAA4As5xAAA-As7LAAByAs9hAABQAAD2AtsbAtBJAAA2AtZRAtEvAAHuAtGLAAByAtIdAAB0AtSNAtLxAAIUAtNzAAFsAtPhAAEyAtRtAAIeAAD2AtUtAAIeAtWxAAIcAtYzAAIaAAAsAtbLAAByAtlNAtexAAIUAtgzAAFsAtihAAEyAtktAAIeAAD2AtntAAIeAtpxAAIcAtrzAAIaAAAsAAAuAuBrAtwnAAAIAtyHAABgAuAtAt1PAAFiAt3NAAEsAt5bAAJuAt7fAAJsAt9JAAFkAt_hAAJqAADuAACkAACGAuqnAuXrAuGZAAEAAuIbAAFMAuWtAuLHAABgAuNJAAFkAuPPAAFiAuRNAAEsAuTfAAFCAuVhAAFWAADuAACkAupZAuaHAAHgAuobAudJAAFEAuftAAHOAuhNAAIgAujPAAFGAulxAAIYAunzAAIWAAAsAAAuAACGAvEHAutrAABgAvDZAvCNAuxxAACuAuztAADKAu1zAAFsAu3vAADqAvBJAvAPAu_bAu-fAu9hAADuAAD2AACIAAAuAADsAADoAACqAACGAvarAvXZAvIJAAFkAvKNAAEsAvWzAvVtAvUbAvTfAvShAvRxAAECAAF0AAF2AAF4AAJoAAF6AAFyAvZNAAEsAACWAviZAvhJAvgNAvfxAAIUAAF0AACqAADoAACGAvrDAvorAvnnAAAIAACeAvqnAAAIAACeAwFHAvurAABgAwEZAwDnAwCJAvzxAACuAv1tAADKAwBPAwAbAv5zAAEWAv_hAv-fAv9NAADuAAEuAACIAAD2AAAuAAHeAAHWAACeAACGAwpnAwoZAwdrAwKNAAEsAwMJAAFkAwcdAwbtAwQPAAFiAwafAwZhAwYbAwXxAwWzAAECAAEuAAEwAAE4AABQAAA6AAE2AAFmAwnfAwmbAwltAwkxAwjJAAIqAAHWAAEwAAE2AAAuAACIAAAGAACeAABeA3dTA0qlAynDAx6VAxjZAwynAAB8Aw0rAACUAw-PAw3tAAA4Aw5HAAAGAw7LAAByAw9fAAA6AACIAxAHAAAGAxibAxDLAAByAxVRAxGdAAB0AxIvAAHuAxKtAACCAxMxAACAAxOzAACEAxQJAAA2AxUNAxThAAEyAAD2AAAsAxXJAAA2AxZtAACCAxbxAACAAxdzAACEAxhNAxghAAEyAAD2AAAsAAAuAx5rAxmnAAB8AxoHAAIsAxqfAADyAx4tAxthAAD0AxvbAAAyAxxPAAJ8AxzJAAJ6Ax3NAx2zAAF8AACmAADuAACkAACGAymnAyTZAx-rAACUAyAHAAAKAyGPAyDLAAB6AyFfAAA8AACIAyINAAAOAyKtAACCAyMxAACAAyOJAAB-AySbAyRzAACEAAAsAAAuAylrAyWfAADyAyktAyZHAAF6AybNAACqAydPAADsAyfbAAAyAyhJAADoAyjhAAD0AADuAACkAACGAACeAzZVAyqnAAB8AzCZAytrAACUAy_HAywtAACCAy-NAy9bAy8fAy1xAACAAy7JAy6PAy5hAADuAAD2AADsAADoAACIAAAuAACqAzBtAACCAAF6AzYrAzVHAzGbAAAyAzUNAzTtAzSxAzLfAADyAzRJAzQPAzPzAAAsAACmAACaAACYAACiAACkAACWAzXbAAAyAAJoAACGAzzZAzcrAACUAzynAzxfAzgtAACCAzwbAzjxAACAAzvhAzuHAztPAzsJAzpNAADuAzrzAACEAAEuAAHWAAHeAAEwAAD2AAAuAACIAACeA0pnA0orA0fPA0eHAz5bAAAyA0dLA0KRA0JJA0ItA0HxA0AfAADyA0GzA0DNAAAsA0FhAAD0AAEyAACmAACiAACkAAA2A0cdA0bvA0atA0ZxA0QfAADyA0YzA0XJA0UNAAAsA0WhAAD0AAEyAAA2AACmAACiAACkAAHuAAB0AAByAAAGA0ntA0mHA0lLA0kfAADyAAA6AAByAAAGAAA4AACGAACeA2mVA19DA1YZA0vHAAAGA1XrA0ynAAEAA1APA01LAAByA07dA04RAABCA06tAAA4AADKA0_vA0-tAAA4AADKAADqA1CJAAA2A1WbA1FLAAByA1JRA1IvAAHuAADqA1VhA1MNAAEyA1UxA1TzA1SfA1RtAAECAADKAAEaAAEWAACuAAEYAAEcAABgA18HA17rA1enA1dNAACqAAI8A1gbAAE4A16NA15PA1kfAAA6A1mhAABQA14JA1pdAAFmA13tA1yjA1tLAAHUA1xxA1wzAAAsAACmAACiA12xA11zAAAsAACmAACiAACkAAI-AAI6AAI8AACGAAEkA2lnA2SZA2BrAAEAA2RHA2QNA2FtAAHOA2PbA2OJA2NPA2MfA2LhAADuAAD2AACIAAFiAAFkAAAuAAEsAABgA2krA2jHA2iNA2XbAAFMA2hJA2gtA2fPA2exA2dzAAAsAACmAACiAAI6AACkAAI-AAI8AAEkAACGAAAIA3cDA3bnA3EHA2xrA2sNAACqA2wZA2vxAAF0AAIUAAI8A3DZA3CNA21tAAF6A3BJA24zAAFyA3APA2_bA2-fA29hAADuAAD2AACIAAAuAAFiAAFkAAEsAACGA3arA3ZZA3INAACqA3YxA3XzA3WtA3NJAADoA3VvA3UbA3TfA3ShAAECAAEYAAEaAAEcAADqAADKAAFsAACuAAEkAABgAACeAAFuA6plA52rA5VDA4qVA4HZA3knAAEAA3mHAAAGA3yPA3pLAAByA3vdA3sRAABCA3utAAA4AAEqA3xJAAA2AAGUA30JAAA2A4GhA33LAAByA4FbA38RA37dAAB0AAGUA4EtA4DxA4CfA4BzAAECAAEmAAEKAAEoAAEqAAA0AAEGA4pHA4OnA4LbAAE4A4NLAADmAAAaA4QbAAE4A4SdAAFmA4oLA4nPA4mRA4XfAAA6A4lJA4ahAABQA4kNA4jtA4ejAAHUA4ixA4hzAAAsAACmAACiAACkAAAQAAAUAAAcAAAWAAAaAAASA5UnA4_HA48ZA4vJAADoA4xNAACqA4ztAAF6A41LAADmA47hA46jA45xAAF0AAJEAAGWAAGIA4-JAADoAAAUA5TZA5CJAADoA5ShA5FLAADmA5RbA5QtA5JNAACqA5PxA5OfA5NzAAECAAEmAAEKAAEoAAEqAAA0AAEGAAASAACeA51VA50nA5ZZAAEAA5zHA5cbAAFMA5yLA5xNA5wtA5vJA5uPA5nRA5mxA5lzAAAsAACmAACiA5tdA5sxA5rzAAAsAACmAACiAAAcAAAWAAAUAACkAAAQAAAaAAASAAAgAAAAA6SDA59VA58ZA57HAAAGAACoAACGA6RnA6QHA6PZA6ONA6DtAAF6A6NhA6MJA6LbA6KfA6JPAADuAAGgAACIAAAuAAGaAAD2AAGSAACGAACoAACeA6onA6nVA6mZA6lHA6kNA6ZtAAHOA6jhA6ibA6hJA6gfA6fPAADuAAGgAACIAAGaAAAuAAD2AAGSAACoAACGAAAAAAAgAABeBekXBNRpBEsBA97TA6wlAABeA7krA7JDA60nAAAgA62VAAAAA64ZAACGA66HAACoA68NAAGSA7ItA6_hAAD2A7BbAAAuA7DJAAGaA7FfAACIA7HPAAGgAADuAAHOA7fVA7MnAACeA7OHAACoA7QZAACGA7SNAAGSA7etA7VhAAD2A7XJAAGaA7ZbAAAuA7bfAACIA7dPAAGgAADuAAF6A7hZAACGA7jHAACoAAAGA8GDA7nVAAAAA7pnAAAgA8FZA7sHAAASA8EbA7vLAAAaA7xNAAAQA7ztAACkA71JAAAUA73PAAAWA7_RA76dAAAcA78xAACiA7-zAACmAAAsA8BxAACiA8DzAACmAAAsAAFMAAEAA8yVA8JnAACeA8fHA8MZAAASA8eJA8PhAAEGA8dLA8SbAAA0A8UtAAEqA8cNA8XxAAEoA8ZfAAEKA8bzAAEmAAECAACqAADmAADoA8jZA8iJAAAUAADoA8xJA8wNA8vtA8uLA8phAAGIA8rjAAGWA8txAAJEAAF0AADmAAF6AACqAADoA9WZA81HAAASA9RnA9QbA9PdA86LAAAaA88PAAAWA8-RAAAcA9OfA9BJAAAUA9NhA9ENAAAQA9GtAACkA9MjA9JxAACiA9LzAACmAAAsAAHUAABQAAA6AAFmAAE4A9VbA9ULAAAaAADmAAE4A96nA95HA9uPA9tJA9chAAEGA9sLA9fbAAA0A9pRA9itAAEqA9kxAAEoA9mfAAEKA9ozAAEmAAECA9rdAAGUAAB0AAByAAA2A94LA9zdA9yJAAGUAAA2A93RA92tAAEqAAA4AABCAAByAAAGAAEABAvlA-0VA9_DAAFuA-BnAACeA-ZHA-ErAABgA-GZAAEkA-YNA-JxAACuA-LzAAFsA-NtAADKA-XJA-QvAADqA-SbAAEcA-UfAAEaA-WhAAEYAAECAADoAACqA-trA-cZAACGA-eNAAEsA-stA-hJAAFkA-rzA-kPAAFiA-mbAAAuA-ofAACIA-qhAAD2AADuAAFyAAF6A-zNA-wZAAI8A-yxAAIUAAF0AACqA_eDA-3nAAAIA_LZA-6rAACGA-8HAAEkA--NAAI8A_KbA_BJAAI-A_DtAACkA_FPAAI6A_HxAACiA_JzAACmAAAsAAFMA_drA_OHAABgA_QNAAEsA_ctA_TbAAAuA_VJAAFkA_XPAAFiA_ZfAACIA_bhAAD2AADuAAHOAAEABAEZA_hHAAEkA_jrAACGBABnBAAbA_nNAAI8A_pPAAI6A__fA_-hA_tJAAI-A_9dA_wtAACkA_2jA_zxAACiA_1zAACmAAAsA_8LA_5xAACiA_7zAACmAAAsAAHUAAFmAABQAAA6AAE4BADNAAI8AACqBAuHBAHrAABgBAtnBAgPBAfJBAMbAAEcBAeLBAbRBAQhAAEYBAaNBATxAACuBAVzAAEWBAXfAAEaBAZtAADKAAECAAEyBAdvAADqAAHuAAByAAA2BAsLBAndBAkvAADqBAmtAADKAAA4BArRBAqtAADKAAA4AABCAAByAAEAAAAGBCzDBCCVBBpZBA0nAACeBA2rAACGBBAPBA5tAAA4BA7HAAAGBA9LAAByBA_fAAA6AADyBBCHAAAGBBobBBFLAAByBBZRBBIdAAB0BBKvAAHuBBMtAACkBBOxAACiBBYfBBRzAACmBBTJAAA2BBXNBBWhAAEyAAD0AAAsAADyBBbJAAA2BBdtAACkBBfxAACiBBnfBBizAACmBBmNBBlhAAEyAAD0AAAsAADyAAAyBCBrBBsnAACeBBufAACIBCAtBBxbAAAuBB_xBB0hAAD2BB2HAAEwBB4PAAHeBB6JAAHWBB-NBB9zAAEuAACEAADuAACAAACCAACUBCynBCbZBCGrAACGBCKHBCJbAAJoAAAyBCabBCNNAACWBCPtAACkBCRxAACiBCZfBCUJAACYBCWPAACaBCYzAACmAAAsAADyAAAyBCxrBCgHBCftAAF6AACCBCwtBCjNAACqBClbAAAuBCnfAACIBCvxBCqJAADoBCsPAADsBCuhAAD2AADuAACAAACCAACUAAB8BDhVBC2nAACeBDKZBC5rAACGBDJfBC8tAACkBDIHBDHNBDGPBDFbBDEJBDDhAADuAAD0AADoAAAyAADsAACqAAF6AADyBDgrBDfHBDaPBDZNBDYtBDXxBDWJBDTbAAAuBDVzAAAsAACEAAB-AACAAACCAAAOBDeLBDdfAACIAAA8AAB6AAAKAACUBD5ZBDkrAACGBD4nBD3HBD2fBDptAACkBD1hBD0bBDzPBDyJBDvNAADuBDxzAACmAAF8AAJ6AAJ8AAAyAAD0AADyAAIsAAB8BErnBEqrBEhPBEgHBD_bAAAuBEfLBEORBENJBEMtBELxBEKzBEHNAAAsBEJhAAD2AAEyAACEAACAAACCAAA2BEedBEdvBEctBEbxBEazBEZJBEWNAAAsBEYhAAD2AAEyAAA2AACEAACAAACCAAHuAAB0AAByAAAGBEptBEoHBEnLBEmfAACIAAA6AAByAAAGAAA4AACUAAB8BIuTBEvlAABeBF3VBFwDBFXHBE0nAACeBE2ZAAAGBFCrBE5fAACIBE7bAAAuBE9tAAE2BE_xAAEwBFBJAAHWAAIqBFWNBFVJBFGdAAFmBFItAAE2BFUPBFLfAAA6BFNhAABQBFPbAAE4BFRxAAEwBFTzAAEuAAECAAFiAAFkAAEsBFvrBFaZAACGBFcnAACeBFeJAAHWBFuxBFttBFiPAAHeBFkbAAAuBFszBFnhAAD2BFpfAACIBFrNAAEuAADuAAEWAADKAACuAABgBF0rBFznAACeAAAIBF2nAACeAAAIBHZDBGynBGZHBGErBF9ZAACGBF_JAADoBGBNAACqBGDxAAF0AAIUBGIZBGHNAACWAAEsBGYJBGXNBGMzAAFyBGOtAAF6BGQbAAJoBGSfAAF4BGUhAAF2BGWxAAF0AAECAAEsAAFkBGxrBGcZAACGBGeNAACqBGwxBGvtBGuzBGtvBGkJAADoBGmPAADsBGobAAAuBGqfAACIBGshAAD2AADuAADqAAFsAADKAACuAABgBHGrBG1ZAACGBHFHBG4bAAAuBHEJBHDtBHCNBHBPBHAxBG_zAAAsAAIWAAIYAAFGAAIgAAHOAAFEAAHgBHYZBHXbBHKtAACkBHWHBHVJBHUPBHTNBHSfBHRhAADuAAFWAAFCAAEsAAFiAAFkAABgAAFMAAEABHvZBHcrAACGBHunBHtHBHgtAACkBHsPBHrNBHqbBHpfBHoJBHnhAADuAAJqAAFkAAJsAAJuAAEsAAFiAABgAAAIBItnBIsrBIrHBIiPBH1bAAAuBIhJBIKRBIJLBIANBH_tBH-xBH9zAAAsAAIaAAIcAAIeBIIxBIHzBIGhBIFtAAD2AAIeAAEyAAFsAAIUAAByBIgvBIfLBIedBIVNBIUtBITxBISzAAAsAAIaAAIcAAIeBIdxBIczBIbhBIatAAD2AAIeAAEyAAFsAAIUAAB0AAByAAHuAAA2BIqtBIpxBIoLBInhAAD2AABQAAByAAA-AAA4AAAGAAIAAAAIBK4ZBJ9VBJmDBIzrAACGBI1HAAAGBJllBI4LAAByBJKPBJBdBI8RAABCBI-tAAA4BJAhAABQAAG-BJJbBJEnAACaBJGhAABQBJItAAA4AAG-AAA0BJkhBJjbBJOnAACeBJgdBJRRAAB0BJTJAAA2BJfjBJefBJXNAAEyBJZtAACkBJbxAACiBJdzAACmAAAsAAEKAAGWBJiNAAEyAAGMAAA0AAHGAABgBJorAACGBJqnAACeBJ8lBJttAACkBJ7hBJ6bBJ5NBJ4fBJ3JBJ2PBJ1HAADuAAF6AADsAADoAAD6AACqAAD8AAD-AAAIBJ_rAACGBK3DBKknBKJHBKENAACWBKIlBKHdAAFwAAGMAAEsBKjlBKMLAACcBKibBKPNAACWBKhhBKgdBKfjBKefBKVJAACYBKXPAACaBKZtAACkBKbxAACiBKdzAACmAAAsAAEKAAGOAAGMAAGIAAA0AABgBK2lBK1HBKotAACkBK0hBKzbBKyJBKxNBKwfBKvPAADuAAJiAAFCAAJmAAJkAAFMAAFWAAIiAAB8AAAABMkDBLhVBLgHBLDrBK-nAACeBLAbAAAuBLCJAAHWAAAUBLflBLGdAAFmBLeNBLJbAAE4BLdRBLcLBLNnAACeBLbPBLaJBLRhAABQBLTfAAA6BLVtAAE2BLXxAAEwBLZzAAEuAAECAAAUAAAWAAAaAAAcAAAQAACUAAASBMDnBMCHBLnrBLmJAADoAAAUBMBlBLqdAAFwBMAJBL_NBL-RBL9LBLwzAAFyBLybAAJoBL8PBL1fAAF4BL3hAAF2BL5tAAF6BL7xAAF0AAECAAAWAAAaAAAcAAAQAAAUAACUAAASBMjlBMirBMhHBMIbAAAuBMgLBMftBMMhAAD2BMeNBMdPBMcJBMVRBMUxBMTzAAAsAAIWAAIYBMbdBMaxBMZzAAAsAAIWAAIYAAAcAAAUAAAWAAAQAAHOAAAaAAASAAEAAAB8BNQVBMnnAACeBNPlBNOrBNNHBMsbAAAuBNMLBM9dBM8NBM7vBM6PBM5tBM4JBM3xBM2zAAAsAAAmAAAiAAAUAAAkAAAWAAAoAAAQBNLRBNKJBNJNBNIPBNHtBNGxBNFzAAAsAAAmAAAiAAAkAAAWAAAQAAAUAAAcAAAaAAASAAAeAAAIAAAABVhTBR2BBPpDBNWVAAAABOSnBN7rBNalAAAIBNcZAAAeBNqHBNfNAACqBNhJAADoBNjbAAA0BNlfAAD6BNntAAF6BNpxAAF0AAJCBNsNAACqBNuLAADmBN6tBNxJAADoBNzhAAD-BN1bAAD8BN3PAADsBN5fAAD6AADuAADwBORHBN-lAAAIBOAZAAASBOQJBODhAAEGBOFbAAA0BOPNBOIzAAFyBOKtAAF6BOMfAAEKBOOxAAF0AAECAAFqAAGmAAAwBPAZBOVHAAASBO_rBOYlAACUBOaLAAAaBOcJAAAUBOeNAAAQBO-bBOxRBOidAAAcBOwxBOvhBOmPAAAWBOovAAG6BOufBOttBOszAAECAAEEAADwAAJyAAJ2AAEIBO9xBO0PAAAWBO8fBO7hBO6tBO5zAAECAAEEAADwAAJ2AAJyAAEIAAJ0AAAwBPoHBPnrBPElAABgBPmNBPHbAAA0BPJhAAGIBPlJBPMdAAGMBPajBPPLAAGOBPRvAAGQBPZPBPYtBPXxBPWzAAAsAAIWAAIYAAHOAAJGBPcfAAEKBPkPBPjtBPixBPhzAAAsAAIWAAIYAAHOAAJGAAJIAAJKAAEAAAJ-BQZVBQYnBQBrBPulAAB8BPwHAAIiBPyZAAEABP0NAAJmBQAtBP3hAAFWBP5JAAJkBP7bAAFMBP9fAAFCBP_PAAJiAADuAADwBQXHBQElAAB8BQGZAAASBQWJBQJhAAEGBQLbAAA0BQNtAAIQBQPxAAIMBQVNBQSfAAEKBQUzAAIOAAECAAFqAAGmAAAwAAAMBQ9ZBQ6rBQdHAAASBQflAACUBQ5bBQ4dBQjNAAAQBQlRAAAcBQnJAAAUBQ3nBQqLAAAaBQsPAAAWBQ2hBQ1fBQ0xBQztBQyzAAECAAEEAADwAAEIAAA6AABQAAAMAAFmAAE4BQ8HAAASAAAwBR1rBR0HBRBlAABgBRfPBReLBRFhAAHGBRHbAAA0BRdnBRMdBRLNAAGMAAEyBRcRBRbJBRQjAAGWBRSfAAEKBRaNBRZtBRYxBRXzAAAsAAJMAAJQAAJOAAEyAAA2AAB0AAAMAAByBRzLBRqdBRjbAAA0BRpnBRohBRntAAG-AAA4AABQAAAMBRytBRtbAAA0BRxRBRwhAAG-AABQAABCAAA4AAByAAAGAAH-BVglBUJDBSoVBR7nAAB8BSTHBR-rAAIsBSAZAAAGBSSNBSDtAAGEBSFbAAE4BSHfAAE0BSRJBSKdAAFmBSMhAAEyBSOxAAF-BSQzAAF8AAECAAGmAAFqBSnrBSWZAACUBSYfAADyBSmtBSbhAAD0BSdbAAAyBSfJAAJ6BShPAAJ8BSlzBSkNAAF8AADuAAEEAADwAAAwBTenBTJrBSsZAACUBS4HBSvfAADyBSxNAACqBSzbAAAyBS1tAAF6BS3xAAF0AAJCBS6NAACqBTIxBS9fAADyBTHtBTAPAADsBTCJAADoBTEbAAAyBTGhAAD0AADuAADwAAEIBTdHBTMZAAAKBTcNBTPfAAGGBTRhAAGCBTTtAAF6BTVzAAGABTbPBTYbAAGKBTaxAAF0AAECAAGsAAFqAAAwBT0ZBThrAACUBTzHBTktAACCBTmxAACABTyNBTxbBTwJBTvPBTufBTthAADuAAFWAAFCAAGsAAGmAAFMAAFqAAAwBUIrBUHHBUGxBT5bAAAyBT7fAADyBUFtBUEJBUDNBUCPBUBzAAAsAAIWAAJGAAJKAAJIAAHOAAIYAAJ-AAEABURVBUOrBUNnAAB8AAAMBUQnAAB8AAAMBUpZBUUrAACUBUonBUnHBUmfBUZxAACABUbtAACCBUlhBUkbBUjNBUiPBUhJAADuAAGmAAGsAAFqAAHwAAH6AAHoAAAwAAAMBVfrBVeHBVVPBVUnBUvbAAAyBVTLBVARBU_xBU0fAADyBU-JBU9tBU4hAAD0BU8NBU7zAAAsAAJMAAEyAAJOAAA2AAJQBVSdBVRvBVQxBVFfAADyBVPtBVIhAAD0BVOJBVNNBVMzAAAsAAJMAAEyAAA2AAJOAAJQAAHuAAB0AAByAAAMBVdtBVcnBVbxBVafAADyAAA6AAA-AAAMAAA4AAAGAAH-AAD4BbVBBYolBXBVBWWDBV7rBVonAAAIBVqHAABgBVsZAAIABVuNAAEsBV6tBVxPAAFiBVzbAAJuBV1JAAFkBV3fAAJsBV5hAAJqAADuAADwBWVHBV-nAAAIBWAZAAAGBWUNBWDbAAE4BWTJBWGdAAFmBWIxAACuBWKzAAEWBWMtAADKBWSPBWPfAAA6BWRhAABQAAECAAGsAAGmAAFqAAAwBXAnBWrrBWaHAABgBWcJAAFkBWqtBWfZAAEABWhPAAFiBWjNAAEsBWlbAAFMBWnfAAFCBWphAAFWAADuAADwBW_HBW-JBWvZAAHgBWxbAAFEBW9NBW0tAADKBW2xAACuBW4zAAEWBW6hAAFOBW8fAAIKAAECAAFqAAGmAAAwAAAMBXzDBXcHBXFnAAAIBXHrAABgBXbZBXaNBXLxAACuBXNtAADKBXPzAAFsBXZJBXYPBXXbBXWfBXVhAADuAAFWAAFCAAFMAAGsAAGmAAFqAAEABXenAAAIBXyrBXxZBXwxBXjJAAFkBXlNAAEsBXvbBXutBXtfBXshBXrzAAECAAEEAAJ2AAJyAADwAAJ0AAEIAAJ-AAAwBYNHBX2rAABgBYMZBYLnBYKNBX7xAACuBX9tAADKBYJPBYIbBYHJBYCzAAEWBYGfBYFhAADuAAH6AAHoAAGmAAHwAAGsAAFqAAAMAAH-BYnrBYmZBYlnBYSNAAEsBYUJAAFkBYkbBYjdBYixBYhtBYaPAAFiBYgfBYfhBYezAAECAAEEAABQAAA6AADwAAEIAAFmAAE4AAAMAAAGAAAwBaoDBZxVBZUZBYtHAAAGBZTrBYwnAAEABY-PBYzLAAByBY7dBY2RAABCBY4JAAA2BY6tAAA4AADwBY9JAAA2AAGiBZAJAAA2BZCLAAByBZSdBZFRAAB0BZRxBZQbBZPhBZOtBZNfBZMzAAECAAEEAAEQAADwAAEOAAESAAEIAAGiAAAwBZwHBZvrBZanBZZJAADoAAIoBZcdAAFmBZebAAE4BZuPBZhfAAA6BZtxBZsJBZlhAABQBZrtBZqNBZpzAAAsAACEAAImAACCAAGiAACAAAIkAACUAAEUBannBaSrBZ9HBZ2JAADoBZ8ZBZ5xAAF0BZ7NAACqAAJCAAIoBaRZBaAJAADoBaQxBaPzBaENAACqBaOtBaHLAADmBaNbBaMfBaLhAAECAAEOAAEQAAESAADwAAEEAAEIAAEUBamHBalZBaWtAAF6BakJBajNBaazAAFyBaiPBahfBagbBafhAADuAAD0AAAyAADyAAGsAAFqAAGmAACUAAAwAAB8BbUVBbTnBbAZBatrAAEABa_HBawtAAHOBayxAAIYBa-NBa9fBa8JBa7PBa6bBa5hAADuAAD0AAAyAAGsAAGmAADyAAFqAAAwBbSrBbRHBbQxBbFbAAFMBbPtBbOJBbNNBbMPBbLzAAAsAACEAAIkAAImAAIoAACCAACAAAEUAACUAAAMAAH2BejlBd0rBcpZBcCVBb_DBbcnAAEABbeHAAAGBbqPBbhLAAByBbndBbkRAABCBbmtAAA4AADwBbpJAAA2AAGUBbsJAAA2Bb-hBbvLAAByBb9bBb0RBbzdAAB0AAGUBb8tBb7xBb6fBb5zAAECAAEEAAEKAAEIAADwAAA0AAEGBcBnAAEAAAAMBcoDBcnnBcUHBcHJAADoBcJNAACqBcLtAAF6BcNLAADmBcThBcSjBcRxAAF0AAJCAAGWAAGIBcWJAADoBcmbBclhBcaNAACqBckxBcjtBceLAADmBcifBchzAAECAAEEAAEKAADwAAEIAAEGAAA0AAHMAAAABdrVBdODBdNHBcynBcvbAAE4BcxLAADmAAAaBc0bAAE4Bc2dAAFmBdMLBdLPBdKRBc7fAAA6BdJJBc-hAABQBdINBdHtBdCjAAHUBdGxBdFzAAAsAAI0AAI2AAI4AAAQAAAUAAAcAAAWAAAaAAASBdqnBdpHBdSbAAFMBdoLBdnNBdmtBdlJBdkPBddRBdcxBdbzAAAsAAI0AAI2BdjdBdixBdhzAAAsAAI0AAI2AAAcAAAWAAAUAAI4AAAQAAAaAAASAAAMBdzDBdynBdxHBdwJAADoAAAUAAASAAHMAAAABeiZBeNVBd6DBd5HAAAGAAAwBeMnBeLHBeKNBd_tAAHOBeJhBeIbBeHJBeGfBeFPAADuAAGsAAG0AAGmAAG8AAHEAAFqAAAwAAAMBehDBegHBefnBeeNBeTtAAF6BedhBecJBebbBeafBeZPAADuAAGsAAG0AAG8AAGmAAHEAAFqAAHMAAAwAAAAAAFoAAD4BrqZBlvTBhGBBfzDBeqVAAAABfOnBetlAAAIBevrAAAeBexHAAASBfNbBfMdBe1JAAAUBfLpBe4LAAAaBe6RAAAcBfKjBfJfBfIhBe_NAAAQBfBPAAAWBfDtAAAkBfFxAAAiBfHzAAAmAAAsAADEAABwAADaAAAwAAB4AAAYBfwrBfRHAAASBfvbBfUlAAAyBfudBfXLAAAaBfZRAAAcBfbJAAAUBftpBfsjBfrhBfgNAAAQBfiPAAAWBfqfBfptBfoxBfnzAAECAAIEAAICAAIGAABwAADEAADaAACeAAB4AAAYBfyHAAASAAJABgZrBf2HAAASBgYVBf5nAAEABgXdBgWbBf9lAAAyBf_LAAAaBgBRAAAcBgDJAAAUBgVpBgUjBgHNAAAQBgThBgKPAAAWBgSzBgRfBgQtBgPxAAECAAF0AAF6AABwAAFyAADEAADaAAAMAAAYAAB4AABiBg9nBg8VBgdHAAASBg7bBgglAAB8Bg6dBgjJAAAUBg5pBgmLAAAaBgoRAAAcBg4jBg3fBg2hBgtPAAAWBgvNAAAQBgxtAAHOBgzxAAIYBg1zAAIWAAAsAADEAABwAADaAAAwAAB4AAAYAABiBg_HAAASBhFVBhEpBhDJAAAUAADoAAAMAABiBjSlBixDBh2VBhLnAAB8BhNHAAAGBhPrAACUBhbPBhadBhTLAAByBhZpBhWJAAA2BhYfAAA6AABwAAAwAAB4Bh1bBh0dBhzpBhgLAAByBhiRAAB0BhkJAAA2BhyfBhxjBhwhBhpxAACABhrNAAEyBhttAACCBhvzAACEAAAsAADEAADaAABwAAAwAAB4AAAYBicnBh5rAACUBh7HAAAKBibpBiEPBh_LAAB6BiDdBiCjAABKAADeAAB4BiabBiZdBiILAAB6BiYfBiXhBiMNAAAOBiWjBiPxAACABiRJAAB-BiTtAACCBiVzAACEAAAsAADeAADGAABwAAB4AAAYAAAwBierAACUBiwHBivbBiuJBijtAACCBitpBisPBirfBiqhBipNAADuAAJWAAFWAAFCAAJSAACeAAJUAAFMAAJABizrAACUBi3nBi2VAAB8AABiBjRVBjQpBjPbBjOdBjNfBi-tAACCBjMhBjBxAACABjLHBjKLBjJNBjIJBjHPAADuAADsAADoAACqAADmAAF0AADOAAC4AADYAADCAAAMAABiBkSVBj5DBjWHAAAGBj4rBj3bBjanAAEABj2dBjdRAAB0BjfLAAByBjjPBjitAAA4AADKBjlJAAA2Bj1pBj0jBjzhBjqNAAEyBjyxBjxzBjwfBjvtAAECAADKAABwAAEWAACuAADEAADaAAD4AAB4AAAYAABgBj9rBj8nAAEAAAAIBkRnBkQHBkPbBkOJBkDtAAHOBkNpBkMPBkLNBkKfBkJhAADuAAJaAAJYAAEsAAFiAAD4AAFkAAJcAABgAAAIBlErBknHBkmnBklDBkYJAADoBkaLAADmBkkdBkdNAACqBkjjBkibBkhxAAF0AAIUAAC6AADaAADQAABiAAIIBlDnBlCDBlBbBksJAADoBlApBk_dBkwNAACqBkyLAADmBk-jBk9hBk8xBk7zBk6tBk5fAAECAABwAADKAAEWAACuAADEAADaAAB4AAD4AAAYAABiAAIIBlunBltDBlsHBlrJBlqNBlLtAAF6BlpPBliLBlhpBlQzAAFyBlYRBlXbBlWfBlVhAADuAAJaAAJYAAJcBlgdBlfbBlefBldhAADuAAJaAAJYAAJcAADWAAD4BlobBlnfBlmhAADuAADIAAC0AAC-AAFiAAEsAAFkAABgAABiAAIIBrpBBpWlBoBVBmmDBl1rAAIABl3HAAAGBmJPBmIdBl7nAAAIBl9JAAA2BmHpBmALAAByBmGbBmDRAABCBmFjAABIAADaAAAYAAAwAAB4BmlbBmMJAAA2BmkpBmjdBmQLAAByBmSRAAB0BmijBmVnAAAIBmhfBmghBmZNAAEyBmbtAAIeBmdxAAIcBmfzAAIaAAAsAADEAABwAADaAAB4AAAwAAAYBnGnBmprAAEABmrHAAHgBnFbBmuJAAFEBnEpBnDdBmyLAAFIBnCfBm1PAAFGBnBjBnAhBm5NAAIgBm7tAAHOBm9xAAIYBm_zAAIWAAAsAADEAADaAABwAAB4AAAwAAAYBnerBnJHAABgBndpBnMJAAFkBncdBnbbBnQNAAEsBnazBnZtBnYhBnXfBnWxAAECAAF0AABwAADEAAF6AAFyAAAYAAB4AAAMBn0HBnzJBnybBnxNBnktAADKBnwLBnnxAACuBnpzAAEWBnvPBnufBnthAADuAADOAAC4AADsAADmAACqAADCAADoBoApBn_dBn-JBn9bBn8NBn7xAAIUAAF0AACqAAAYAADoAAB4AAAMBovHBoErAABgBouDBoHnAAAIBotJBosbBoLtAADKBorpBoOxAACuBoQzAAEWBoqPBojLBoaRBoZNBoYfBoXhAADuAAFWAAFCAAJWBoidBohNBogfBofhAADuAAFWAAFCAAJWAADWBopfBoohBonNAADuAAJWAADIAAC0AAJSAACeAAFMAAJUAABiBpVDBpSrBoznAAAIBo1JAAFkBpRpBpQdBpPbBo6NAAEsBpOtBpNhBpEjBpDfBpCxBpBzAAECAAIEAAICAABwBpMLBpLfBpKxBpJzAAECAAIEAAICAABwAADaAADEAAIGAAAYAAB4AACeBpUnAAAIAAJAAABiBrODBp7VBpaHAAAGBp6rBpdLAAByBp5dBpiPBphtAAA4AAEiBp4bBplnAAEABpnRAAB0BppJAAA2Bp3pBp2jBp1hBp0xBpzfBpytBpxzAAECAAEeAAEiAABwAAEgAADEAADaAABeAAAYAAB4AACsBqprBqOHBqNnBqAJAADoBqCLAADmBqMdBqLjBqKbBqHxAAF0BqJNAACqAAISAAC6AADaAADQAAB8BqopBqnnBqSJAADoBqmdBqlbBqWLAADmBqkjBqjhBqixBqhtBqgzBqdNAACqBqffAAECAABwAAEeAAEiAAEgAADEAADaAAAYAAB4AAB8AABeBrNHBrMnBrLJBrKpBqvtAAF6BrJPBq-LBqzxAAF0Bq9fBq8NBq3zAAFyBq7bBq6hAADuAAD0AAAyAAISAADyBrIfBrHbBrGhBrDNAADuBrFxAAF0AAISAADIAAAyAAC0AAJeAABeAAJgAAB8AACsBroVBrnnBrSrAAEABrmpBrlbBrkHBrjJBrYtAAHOBriPBrhfBrghBrdNAADuBrfxAAIYAAISAAD0AADyAAJeAAJgAACsAAAyAABeAABuAABiAAACB0OpBwVBBt-DBsxVBrwTAAAABsQlBsPHBr0nAAAIBr2bAAE4BsOPBsNJBr6dAAFmBsMLBr9rAABgBsLRBsKNBsBhAABQBsDfAAA6BsFxAACuBsHzAAEWBsJtAADKAAECAACKAACMAABsAABkAABmAAAEBswrBsvHBsuLBsVbAAE4BstPBsYnAADmBsadAAFmBssRBsrJBsefAAA6BsqxBshhAABQBsptBskjAAHUBsoNBsnzAAAsAACEAACKAACCAACAAABkAACMAABmAABsAAAEAACUBtbnBtSTBtRHBs2lAAAIBtQJBtPLBs6rAADmBs8bAAA0BtOPBs_dAAGUBtNRBtChAAEGBtEjAAGWBtGzAAFyBtIfAAEKBtKtAAF6BtMxAAF0AAECAACMAABmAABsAABkAAAEBtUlAAAIBtarBtZHBtYJAADoAABkAAAEAACUBt9rBt8HBtflAABgBt7TBt6LBtjbAAA0Bt5JBt4PBtndAAGUBt3RBtqhAAEGBtsjAAGWBtufAAEKBt2NBt1tBt0xBtzzAAAsAAIWAAIYAAHOAACKAACMAABmAABkAABsAAB8AAAEAAEABwUVBvfnBuglBufHBuETAAB8BueJBuHrAABgBuJbAAFEBudPBucLBuNdAAFYBubRBuQhAAFOBuaNBuTxAACuBuVzAAEWBuXtAADKBuZfAAIKAAECAACKAACMAABsAABmAABkAAAEBu-TBu9HBu8JBulrAAIiBu7LBuobAAA0Bu6PBurdAAGUBu5RBuuhAAEGBuwjAAGWBuyfAAEKBu0tAAIQBu2xAAIMBu4zAAIOAAECAACMAABmAABsAABkAAAEBverBvBbAAFMBvdHBvcPBvbLBvaJBvPRBvOxBvNtBvMNBvLzAAAsAACEAACKAACCAACABvZdBvYxBvXtBvWNBvVzAAAsAACEAACKAACCAACAAACMAABkAABsAABmAAAEAACUBwFTBwArBv_HBvklAABgBv-LBvnbAAA0Bv9JBv8PBvrdAAGUBv7RBvuhAAEGBvwjAAGWBvyfAAEKBv6NBv5tBv4xBv3zAAAsAACSAACOAACQAACKAACMAABmAABkAABsAAAEBwEbBwDHAAA0AAAEAADCBwTlBwKrBwJHAABgAAAEBwSHBwRJBwQLBwPtAADKAACQAABsAABkAAAEAABuAABiB0NTBzAlByHDBw4VBw3HBwcnAAB8BwedAAFmBw2LBwhbAAE4Bw1PBw0JBwlrAAIsBwzRBwofAAA6BwqtAAGEBwyNBwthAABQBwvxAAF-BwxzAAF8AAECAACKAACMAABkAABmAABsAAAEBxinBxhHBxePBw_rBw-JAADoAABkBxBfAAA8BxdJBxcLBxRRBxQNBxHhAABSBxJzAAFyBxLbAAGKBxNtAAF6BxPxAAF0AAECAACKBxbdBxaNBxVhAABSBxXzAAFyBxZjAABWAADgAACKAACMAABsAABkBxgbAAGKAABmAAAEByGrBxlbAAAyByFHByEPByDLByCJBx1RBx0tBxzxBxufAADyBxyNBxxzAAAsAAIWAACKAAIYAAHOByBdByAtBx_xBx6fAADyBx-NBx9zAAAsAAIWAACKAAIYAAHOAACMAABkAABsAABmAAAEAAEABy_VByKnAAB8ByurByNbAAAyBytHBysPByrLByqJBydRBycNBybtByaxByXfAADyByZzAAAsAACSAACOAACQAACKBypdByoNByntBymxByjfAADyBylzAAAsAACSAACOAACQAACKAACMAABkAABsAABmAAAEBy-LBy9JBy8bBy7tBy6dBy5NBy4xBy3fAAEMAAC4AACOAACKAADYAACQAADCAABkAABsAABiB0CVB0BrBziDBzhHBzgLBzHbAAE4BzfPBzeJBzLnAADmBzNdAAFmBzdRBzQfAAA6BzcNBzThAABQBzbtBzWjAAHUBzaxBzZzAAAsAAIyAAIwAAIuAACKAACMAABkAABmAABsAAAEB0AHBz_nBzmbAAFMBz-PBz9JBz8LBz7NBzyRBzxtBzwxBzvzAAAsAAIyAAIwAAIuBz6dBz5tBz4xBz3zAAAsAAIyAAIwAAIuAACMAACKAABsAABkAABmAAAIAAAEAAJwB0MDB0LnB0KrB0JHB0IJAADoAABkAAAEAAJwAAIIAABiAAACB04BB0nDB0mrB0dTB0UVAAAAB0cnB0bHB0YlAAAIB0aLAADmAABsAAAEAACeB0llB0iVB0hHAABgAAAEB0kHAABgAAAEAABeAACGB03VB02nB0vlB0urB0tHAABgAAAEAACGB01TB00rB0zHAAIiAAAEAACGAABeAAAMAABiB1STB1RlB1MDB1LrB1AVB0_HAAIsAAAEB1KnB1JHB1GPB1FJAADoAABkB1IbAAAyAABmAAAEAACeAACGB1QVB1PnAAB8AAAMAABiAAD4AAAC"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 6, 8), (3, 6, 9), (3, 6, 10), (3, 7, 8), (3, 7, 9), (3, 7, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10), (4, 7, 8), (4, 7, 9), (4, 7, 10), (5, 6, 8), (5, 6, 9), (5, 6, 10), (5, 7, 8), (5, 7, 9), (5, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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

#print axioms checked_042
#print axioms checked_043

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038, checked_039, checked_040, checked_041, checked_042, checked_043]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290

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
      simp only [maskClauses, Array.map_map, Function.comp_def]; rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00290
