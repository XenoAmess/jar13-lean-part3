module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofThreeMixedModel00376MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 2016, 2016, 1536, 1792, 1792, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 328, 336, 392, 400, 513, 514, 516, 552, 560, 584, 592, 648, 656, 1025, 1026, 1028, 1064, 1072, 1096, 1104, 1160, 1168]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [258], [260], [513], [516], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨387, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨774, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1548, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1161, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨196992, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨197770, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨328320, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨197794, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1314, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨645, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1185, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1572, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨394786, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨787968, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨589833, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨590976, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328868, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨656140, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨199826, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨199874, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1246402, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨526860, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2163840, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨8455296, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1115264, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨393222, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4263040, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨16845952, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨31457400, ⟨[(3,6,8), (4,6,8), (3,7,8), (4,7,8), (3,6,10), (4,6,10), (3,7,10), (4,7,10)], [328]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3346, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨3217, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨330900, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨4370, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨16706, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨8466, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨33042, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨328070, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657664, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨16908, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨3265, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨330948, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨4257, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨16545, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨331940, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨344228, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526497, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨854180, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨530577, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨858260, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨542865, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2193, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨870548, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨329876, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨530625, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨858308, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨542913, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2241, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨870596, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨329924, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨327685, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨594048, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606336, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨592000, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨656640, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1908900, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨336020, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨336068, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1646720, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨61560, ⟨[(3,6,8), (4,6,8), (3,7,8), (4,7,8), (3,6,9), (4,6,9), (3,7,9), (4,7,9)], [328]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1671296, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1180928, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨786468, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1835028, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1835076, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4628, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨16964, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨8724, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33300, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨197254, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨788992, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨659712, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨672000, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨393984, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨786444, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨803328, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨655394, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1703954, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1312256, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1704002, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨590500, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨1639060, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨1639108, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590242, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1638802, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1638850, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1311756, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨394508, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1122313, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨344585, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1313280, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657426, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1114137, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨656902, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨659974, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨672262, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨657926, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1712646, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1737222, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656515, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7879680, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162697, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4259849, ⟨[(3,6), (4,6), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨332297, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨336393, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨330265, ⟨[(3,6), (4,6), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨659587, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨329225, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨671875, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657539, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1712259, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1736835, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2588, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨791040, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1843712, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1868288, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨8385, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨32961, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨393859, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1115145, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1116677, ⟨[(0,8), (2,8), (2,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨2162721, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4259937, ⟨[(3,7), (4,7), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨2660, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨1114129, ⟨[(0,8), (4,8), (0,10), (4,10)], [257]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1116288, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1114772, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨2163364, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨4260580, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨330337, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨332321, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨336481, ⟨[(3,7), (4,7), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨655370, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359945, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4457097, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨1311385, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨2359308, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4456460, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨1310748, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨1312901, ⟨[(0,8), (2,8), (0,9), (4,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨200842, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨213130, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨204938, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨229530, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨2228234, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8519690, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨4325386, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1179674, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨788500, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2162705, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2359316, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2229766, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨8521222, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1181190, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨2098321, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨4328966, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨16911878, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394762, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1867909, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1843333, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨802949, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨790661, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨397834, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨410122, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨401930, ⟨[(3,6), (4,6), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395802, ⟨[(3,6), (4,6), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨396818, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨396866, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2360832, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨8652288, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨4460032, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨17042944, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1835713, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787105, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨2359953, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨2163348, ⟨[(3,6), (4,6), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨787081, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨590476, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨198810, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1638465, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1671685, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨606725, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1647109, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨594437, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2229379, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨8520835, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1180803, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨4328579, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨16911491, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394532, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨8520960, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨16911616, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨4328704, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨396612, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨2229504, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨396564, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨200001, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197921, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨787210, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1311780, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨199953, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨590218, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨340545, ⟨[(3,6), (4,6), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨17052160, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨4461056, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197381, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨4644, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨8455685, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨16855557, ⟨[(3,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1736960, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1712384, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2330, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1704772, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656164, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨2163082, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨8454538, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨4260234, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨1114522, ⟨[(3,6), (4,6), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨2360074, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8651530, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4457226, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311514, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨1704385, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨655777, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨393605, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨397580, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨409868, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨401676, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨395548, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591365, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2228617, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨8520073, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4325769, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1180057, ⟨[(3,6), (4,6), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨591107, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨594179, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4386, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16932, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1290, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2360582, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8652038, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1312006, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨4459782, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨17042694, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨197897, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787589, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨4241, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2229004, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨8520460, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨4326156, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨1180444, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨200969, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨213257, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨205065, ⟨[(3,6), (4,6), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨198937, ⟨[(3,6), (4,6), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2163971, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8455427, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1115395, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨4263171, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨16846083, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1835842, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787234, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1835794, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨328451, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨16650, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2164229, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4263429, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1868038, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1843462, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨803078, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨790790, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨4362, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨526602, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1581322, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨331281, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨526626, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1671427, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1646851, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨606467, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨3394, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1704337, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1704724, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨8651909, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨17042565, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨4459653, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2360453, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨328844, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "A5UPAVpBACWhAAxVAAGnAAAeAAalAAJFAAB2AALTAAAMAARjAAODAACqAAQRAAAIAAACAAXDAAURAAAAAAWHAAAGAAAiAAZHAAAGAAEcAAmDAAdRAAAAAAfjAACqAAlTAAiFAAASAAkHAAAGAACmAACkAAoHAAAGAAsRAArjAAAIAAEcAAwTAAvFAAASAACmAAGgABlnABGTAA1FAAASAA3lAAAMAA9RAA6DAAAAAA8jAAAIAAAyABDDABAjAACqABCHAAAcAADCABFHAAAcAAHwABURABJDAAAAABLjAAAIABRFABOlAAB2ABQHAAAcAAFOABTHAAAcAAAEABeFABXlAAB2ABbDABajAACqAACkABdHAAAcAAHwABkDABhjAACqABjHAAAcAAAEAAACACFTABoFAAASABqlAAAMAByRABxHABuDAAAAABwjAAAIAAAyAACmAB2DAB1jAACqAAB-ACEjACDHAB8JAB7pAADMAAH2ACCLACBXACApAAEOAACQAAA6AAAQAACmAAAyACVlACIFAAB2ACQjACPHACMDAACqACORAAAIAAACAAAEACUDACTRAAAAAAB-AADOAAAaANElAFbTACaFAAASADenAC5DACejAAEAACgRAAAAACiVAAAaACkXAACeACmZAAD2AC4pACpHAAF0ACrNAAFsACtLAAFuAC3rACwJAAFwACybAAD4AC0dAACoAC2fAAD6AACIAAGYAACMAC7VAAAaADZRAC-jAACkADAHAAF0ADCXAACeADEZAAD2ADUpADHNAAFsADJLAAFuADTrADMJAAFwADObAAD4ADQdAACoADSfAAD6AACIAAE0ADYJADXrAAFwAAE0AAE6ADbXAACeADdHAAF0AAHwAEejADhDAAEAADjRAACkAEBVAD-XADnJAAA8ADpNAABOADrHAAAGAD9ZADuLAAAUADwpAACwAD8bADztAAFoAD1xAAFqAD7dAD4rAAFkAD6vAAFmAAA4AABCAABEAABAAEAHAAAGAAI0AEdHAEWJAEVLAEGZAABSAESNAEJXAABkAELrAAEeAENbAAD8AEPpAAEiAERtAAEgAADcAEUXAABkAAJCAAAQAEcXAEbZAEaLAABSAAAQAABAAAA6AAHwAE-RAEhDAAAAAE9HAEkVAAAGAE2JAEnZAAIAAEprAAEeAErXAABkAEtpAAEiAE1NAE0LAExbAAD8AEztAAEgAADcAACsAACyAE8XAE5NAABwAE7pAADIAACuAADKAAEcAFaVAFZXAFCJAAA8AFWDAFFNAABOAFHpAACwAFVZAFKLAAAUAFMtAAFoAFOHAAAGAFQxAAFqAFSrAAFkAFUvAAFmAAA4AACgAFYHAAAGAAEcAABKAAB-AI1FAGynAFtjAFgRAAHUAFiDAAAyAFkVAAH-AFqJAFnXAABkAFpHAACmAAHwAFsHAACmAAHwAFvVAAH-AGNRAFyDAAAAAF0HAACmAF-JAF3XAABkAF5ZAAFWAF7pAACQAF9rAAFAAAE0AGMpAGBNAACSAGDLAACOAGFZAAFWAGHbAAFSAGJdAAFUAGLfAAFQAACIAAE6AGbXAGQJAABkAGYDAGTNAABwAGVLAABaAGXpAAEqAACMAGaHAACmAAHwAGvDAGupAGfHAACmAGhJAACQAGjLAACOAGlNAACSAGnZAAFWAGpbAAFSAGrdAAFUAGtfAAFQAACIAACMAGxHAACmAAHwAHwVAG7RAG2DAAAAAG4jAAHUAG6HAAAGAAEcAHVDAG-jAAAyAHUXAHBJAAA8AHDNAABOAHFpAAEqAHHHAAAGAHJLAAAUAHTZAHMrAAJOAHOtAAJMAHQvAAJIAHSxAAJKAAA4AACgAABKAHXHAAAGAHvXAHaJAAA8AHujAHdNAABOAHfLAAAUAHtZAHsdAHrbAHkrAAJOAHmtAAJMAHovAAJIAHqxAAJKAAA4AABEAABCAABAAAEcAAI0AISRAHzDAAAAAH1jAAHUAIRHAIKJAIJLAIGNAH7XAABkAH9ZAABSAH_rAAEkAIBbAAD8AIDpAAEoAIFtAAEmAADcAIIpAAEoAACyAACsAIQXAINNAABwAIPpAAEqAACuAADKAAEcAI0jAIVDAAAyAIzHAIqJAIpLAImNAIbXAABkAIdZAABSAIfrAAEkAIhbAAD8AIjpAAEoAIltAAEmAADcAIoXAABkAAJCAAAQAIyXAIxLAIuNAABwAIwZAABSAABAAAAQAAA6AAHwAAB-AKvjAJyDAI5RAAAAAJTVAI8nAADaAI-HAAAGAJSXAJBJAAA8AJDNAABOAJFLAAAUAJRdAJQZAJJrAAGEAJLtAAGKAJNvAAGGAJPxAAGMAAA4AACUAABMAAAqAJXnAJWLAACsAAAWAJxHAJwLAJtJAJoNAJdZAABSAJfXAABkAJhrAAE0AJjbAAD8AJlpAAE6AJntAAE4AADcAJqZAABSAJsdAABUAACWAJvZAABSAACUAAAWAAAEAKuRAKRVAKMXAJ3nAABKAJ5JAAA8AJ7NAABOAJ9HAAAGAJ_LAAAUAKLdAKKZAKDrAAGYAKFtAAGUAKHvAAGQAKJxAAGSAAA4AACUAABMAKOHAAAGAKQnAAB-AAAqAKtLAKUnAAHSAKsHAKpJAKkNAKZZAABSAKbXAABkAKdrAAHgAKfbAAD8AKhpAAHmAKjtAAHkAADcAKmZAABSAKodAABUAACWAKrZAABSAACUAAAEAAAWAAACAL5DAKyRAAAAALaVALBJAK2XAAA8ALAnAK5LAAAUAK7HAAAGAK_NAK-ZAAIAAAGwAAEKAABKALDHAAAGALZnALGLAAAUALKNALJXAABOAAD0ALYdALXXALWZALVrALUbALTpALStAADcAAIGAAIIAACYAAICAACUAAD0AABMAAAiAL4nALhXALeJAABkALgLAABaAAAWAL3HAL2LALzJALmZAABSALwNALvrALutALtvALsxAAA4AAGSAAGQAAGUAAGYALydAABUAACWAL1ZAABSAACUAAAWAAAEAAB-ANDRAMkVAMJJAL-XAAA8AMInAMBLAAAUAMDHAAAGAMHNAMGZAAIAAAGwAAEKAADUAMhnAMMHAAAGAMOLAAAUAMSNAMRXAABOAAD0AMgdAMfXAMeZAMdrAMcbAMbpAMatAADcAAE4AAE6AACYAAE0AACUAAD0AABMAMjHAAAGAAEcANCnAMrXAMoJAABkAMqLAABaAAAWANBHANALAM9JAMwZAABSAM6NAM5rAM4tAM3vAM2xAAA4AAFMAAFEAAFKAAFCAM8dAABUAACWAM_ZAABSAACUAAAWAAAEAADOAAACARMTANHFAAASAOTRANKDAAAAAOSjANznANOVAAB-ANeHANRXAABKANbpANUJAAHmANWLAAHSANYNAAHQANarAAHgAAFAANdLAAHSAAGiANypANhXAABKANjJAAJEANlLAAHSANnNAAHQANxrANqZAACgANsbAAG4ANudAACiANwfAAG2AACIAAEkAADAAORHAN2VAAAGAOMJAOLLAOGNAN7ZAABSAN9XAABkAN_rAAHgAOBbAAD8AODpAAHmAOFtAAHkAADcAOIZAABSAOKpAAHmAACSAACOAOQLAOPrAAHgAAFAAACOAACmAAAyAQFDAPOjAOvnAOYVAADaAOaHAAEcAOcXAADuAOupAOfJAACuAOhLAACsAOjNAACyAOtrAOmZAADoAOobAADwAOqdAADsAOsfAADyAACIAAEkAADAAPNHAOyVAAAGAPIJAPHLAPCNAO3ZAABSAO5XAABkAO7rAAE0AO9bAAD8AO_pAAE6APBtAAE4AADcAPEZAABSAPGpAAE6AACSAACOAPMLAPLrAAE0AAFAAACOAACmAPqVAPRHAAAGAPpnAPYJAPVXAAA8APXZAAIAAAHWAPoXAPbNAABOAPdLAAAUAPnrAPmZAPlbAPkpAPjtAADcAAEmAAEoAAHaAAHWAAEkAAHcAACmAQEnAPxXAPwHAPvLAABaAAGOAADCAQDHAQCLAQBJAQANAP3ZAABSAP_rAP-tAP9vAP8xAAA4AAGSAAGQAAGUAAGYAAGWAAGaAAGOAADCAAB-AQpVAQmnAQJHAAAGAQRJAQMXAAA8AQQjAQPZAAIAAAIyAAAyAQljAQkZAQjXAQWNAABOAQYLAAAUAQirAQhdAQgbAQfpAQetAADcAAEmAAEoAABEAABCAAEkAAG6AABAAAAyAQoHAAAGAACmARLjARKHAQ_JAQuXAABkAQ-LAQ9NAQyZAABSAQ8nAQ7rAQ6tAQ5vAQ4xAAA4AAH6AAH0AAH4AAHyAAIwAAJCAAAQARJXARILARDnAABaARHpARGZAABSAABAAACQAAAQAAA6AAHwAAAyATYVARxDARujARRnAADaARTRAAAAARtXARWJAAA8ARqFARZNAABOARbHAAAGARpZAReLAAAUARgpAAGIARirAAGEARktAAGKARmvAAGGARoxAAGMAAA4AAD2ARsHAAAGAACmAACeARwRAAAAAACkASzRASQjAR1nAAB-ASPXAR4JAAA8ASMFAR7NAABOAR9HAAAGASLZASALAAAUASCpAACMASErAAGYASGtAAGUASIvAAGQASKxAAGSAAA4AAD2ASOHAAAGAACmAACeASunASTHAAAGASbJASWXAAA8ASaFASZZAAIAAAFYAAAyAStFASsXASfNAABOAShLAAAUASrZASqrASpbASopASntAADcAAE4AAE6AAFcAAE0AAFYAAFeAAAyASyFASxHAAAGAAEcAAAyATVnAS2HAAAGAS-JAS9jAS6XAAA8AS8ZAAIAAAIyAACkATUFATTjATSZATRXATENAABOATGLAAAUATQdATPrATObATNpATMtAADcAAHMAAHOAABEAAHIAABCAAG6AABAAACkAAACATXHAAAGAAGgAVQFAVPnAUujAT3DATeRAAAAATgXAADuAT2pATjHAAEcATlZAADoATnNAACyAT1tATqLAACsATsbAADwAT0xATvJAACuATxdAADsATzfAADyAACIAAFqAAFoAACwAURRAT6XAABKAUQpAT9ZAACgAUPtAUAHAAHkAUCNAAHQAUELAAHSAUGbAAG4AUOxAUJJAAJEAULdAACiAUNfAAG2AACIAAFqAAFoAACwAUZXAUUJAABkAUYHAUXLAABaAAAQAAHwAUtHAUsJAUdZAAIAAUrLAUqNAUptAUopAUnxAUmrAUlvAAA4AAFmAAFkAAFqAACwAAFoAAJCAAAQAAA6AAHwAUyDAUxRAAAAAACkAVORAU5XAU4HAU3LAABaAAAYAAFOAVNHAVMLAU9ZAABSAVLNAVKtAVJpAVIxAVHJAVGrAVFvAAA4AAFmAAFkAAFgAAFqAACwAAFoAAFiAAAYAAFOAACkAAAaAVgRAVfnAVcjAVVDAAAAAVXXAABKAVbHAVaLAAHSAAAWAAAEAVeDAAAAAAAyAAAaAVoDAVnjAVmnAVlHAAEcAAAEAAAaAACkAAACAnVhAcYnAZnFAWulAVvTAAAMAWRRAVyDAABIAV0VAAAeAV2XAAB8AV4jAAAIAV6HAACmAWKpAV9LAACOAV_JAACQAWBNAACSAWDZAAB4AWFbAACGAWHdAAB6AWJfAACKAACIAWQJAWNLAACOAWPrAAFAAAE0AAE6AWTVAAAeAWVXAAB8AWrDAWYjAAAyAWqpAWbHAACmAWdLAACOAWfJAACQAWhNAACSAWjZAAB4AWlbAACGAWndAAB6AWpfAACKAACIAACMAWtHAACmAAHwAX6TAW9jAWyDAACcAW0RAAAIAW2VAAAeAW6JAW5HAAF2AAHwAW8HAAF2AAHwAW_VAAAeAXfRAXCDAAACAXEHAAF2AXOJAXHpAAC2AXJLAAC0AXLZAAB4AXNrAAFyAAE0AXQLAAC0AXepAXTXAAB8AXVNAAC4AXXZAAB4AXZbAACGAXbdAAB6AXdfAACKAACIAAE6AXjJAXipAAC2AACMAX3DAXmXAAB8AXoLAAC0AX2pAXrdAAB6AXtHAAF2AXvNAAC4AXxZAAB4AXzbAACGAX1fAACKAACIAACMAX5HAAF2AAHwAX8VAAAeAY0DAYZRAYAHAAGmAYYpAYDjAAAIAYFXAAB8AYHZAAB4AYJJAAC8AYXtAYMNAAC-AYObAACGAYWxAYRLAAC6AYTdAAB6AYVfAACKAACIAAFqAAFoAACwAYzjAYcHAAEcAYypAYfXAAB8AYhZAAB4AYxtAYkbAACGAYwxAYnJAACuAYpLAACsAYrNAACyAYtdAAB6AYvfAACKAACIAAFqAAFoAACwAACkAZORAY3jAAAIAZNHAY6XAAB8AZMpAY9ZAAB4AZLtAZKxAZJJAZILAZHNAZGrAZFvAAA4AAFmAAFkAAFiAAAYAAFgAAFqAAFoAACwAAFOAZmHAZRXAAB8AZljAZkpAZVZAAB4AZjJAZiLAZhtAZgNAZfxAZerAZdvAAA4AAFmAAFkAAFqAAJCAAFoAAAQAAA6AACwAACkAAHwAZpVAAAeAarRAaIDAZtHAAGmAaHTAZwlAAAMAaGpAZzjAAAIAZ1JAAC8AZ3XAAB8AaFrAZ6LAAC6AZ8NAAC-AZ-ZAAB4AaAbAACGAaCdAAB6AaEfAACKAACIAAEkAADAAAAEAaOTAaLlAAAMAaNjAAAIAAAyAaQjAAAIAaqlAapHAaUXAAB8AaoLAanpAakJAaZdAAB6AajNAairAahtAagvAafxAAA4AAFMAAFEAAFKAAFCAACWAamZAAB4AACUAAFGAAAWAAAEAAAyAb3TAaulAAAMAbeDAbHjAayHAAEcAbGpAa1XAAB8Aa3JAACuAbFrAa6LAACsAa8NAACyAa-ZAAB4AbAbAACGAbCdAAB6AbEfAACKAACIAAEkAADAAbdHAbKXAAB8AbcpAbbJAbaLAbZNAbQZAAB4AbYrAbXtAbWvAbVxAAA4AAGSAAGQAAGUAAGYAAGWAAGOAAGaAACMAADCAb2HAbhXAAB8Ab1jAb0JAbzpAbyLAbxNAboZAAB4AbwrAbvtAbuvAbtxAAA4AAH6AAH0AAH4AAHyAAJCAAAQAAH2AAA6AAAyAAHwAcXDAb8jAb7HAAEcAAAEAcWlAcVHAcAXAAB8AcULAcTpAcQJAcFdAAB6AcPNAcOrAcNtAcMvAcLxAAA4AAGSAAGQAAGUAAGYAACWAcSZAAB4AACUAACMAAAWAAAEAACkAAACAhAlAehFAdcVAcdTAAAMAclRAcgDAABIAcijAAAIAckHAAJQAAEcAc_DAcojAAAyAc-XAcrpAAAwActJAAA-AcvNAABQAcxHAAJQAczLAAAgAc9ZAc2rAAAsAc4tAAA0Ac6vAAAuAc8xAAA2AAA4AACgAABKAdBHAAJQAdbXAdajAdFJAAA-AdHLAAAgAdJNAABQAdZZAdMpAAAwAdYbAdXdAdQrAAAsAdStAAA0AdUvAAAuAdWxAAA2AAA4AABCAABEAABAAAEcAAI0Ad6RAdfDAABIAdhTAAAMAdjjAAAIAd5HAd0JAdzLAdorAAEkAdqXAABoAdsbAACCAdupAAEoAdwZAABWAdytAAEmAADcAACsAd4XAd3pAAEOAACuAADKAAEcAegjAd9DAAAyAeTJAeATAAAMAeSHAeRLAeEXAABoAeQNAeHbAACCAeJrAAEkAeLZAABWAeNpAAEoAePtAAEmAADcAAJCAAAQAAHwAefHAeeLAeXTAAAMAedXAeaNAAB0AecZAABWAABAAAA6AAAQAAHwAAB-AejTAAAMAfdjAfaDAe_HAeoRAAAIAeqVAAAKAe8JAe7LAeudAAEuAewXAAF4AeyrAAE0Ae0ZAAEsAe2bAAEwAe4pAAE6Ae6tAAE4AADcAAAWAe-ZAAEsAACUAfZVAfCRAAAIAfYXAfFJAAAkAfHpAAAwAfJLAAAOAfXdAfWZAfNNAAAmAfPrAAAsAfRtAAA0AfTvAAAuAfVxAAA2AAA4AACUAABMAAAqAAAEAfcRAAAIAAACAgnDAgQRAf3HAfiVAAHwAf0JAflZAABAAfzLAfodAAIkAfqXAAG6AfsrAAHAAfubAABEAfwpAAHGAfytAAHEAADcAAAWAf2ZAAIyAACUAgPVAgOXAf7JAAA6Af9LAAAQAgNdAgANAABCAgMZAgDpAAAwAgFrAAAsAgHtAAA0AgJvAAAuAgLxAAA2AAA4AACUAABMAAAqAAAEAgmVAglHAgUpAAAwAgkJAgjLAgiXAghNAggZAgfbAgedAgdfAACIAAG2AACiAAG4AACgAAG8AABKAAG-AAJGAAAiAAB-Ag_RAg-VAg9HAgspAAAwAg8JAg7LAg6XAg5NAg4ZAg3bAg2dAg1fAACIAADYAADSAADWAADQAACyAADUAACsAACuAAEcAADOAAACAlgTAjXFAiOjAhFDAACcAhHRAAAIAhpJAhUVAhLLAAAWAhNHAAAEAhTXAhQpAAAwAhSZAACUAAHsAAI0AhoLAhnHAhYdAABMAhmNAhbXAAD0AhdrAAESAhfZAACUAhhbAACYAhjpAAEQAhltAAEUAADcAABCAAHwAAAQAiDVAhsLAAAWAhuHAAAEAiCXAiBZAhypAAAwAiAbAh_dAh2NAACWAh4rAAAsAh6tAAA0Ah8vAAAuAh-xAAA2AAA4AAIkAABEAABAAAG6AiNLAiMHAiHdAABMAiLXAiKNAAEKAABCAAA6AAHwAAAQAi0RAiRDAAACAizHAioJAinLAiWVAAAEAiYdAABMAiarAAESAicXAAD0AieZAACUAigpAAEQAimNAijbAACYAiltAAEUAADcAACyAACsAiqVAAAEAiyLAitdAABMAixXAiwpAAEOAACuAADKAACsAAEcAjWVAjTDAi4LAAAWAi6pAAAwAjCJAjBXAi-HAAAEAjAZAACUAACgAABKAjSdAjFHAAAEAjRXAjINAACWAjKrAAAsAjMtAAA0AjOvAAAuAjQxAAA2AAA4AABKAACiAjVHAAAEAAEcAAB-Aj9RAj6DAj5HAjcjAAAIAjyJAjfVAAHwAjhZAABAAjjpAAHGAjxLAjwNAjndAABCAjprAAHAAjrXAAG6AjtbAABEAjvtAAHEAADcAACSAACOAj0VAAHwAj4pAj3XAAEOAAE8AACQAACmAj8jAAAIAAAyAkxDAkajAkZHAkCVAAAKAkUJAkFpAAE6AkTLAkSNAkJZAAEsAkLrAAE0AkNXAAF4AkPbAAEwAkRtAAE4AADcAACSAACOAkYpAkXXAAEOAAE8AACQAACmAkwVAkvHAkepAAAwAkuXAktJAksLAkrNAkqZAkpbAkodAknfAACIAAG2AACiAAG4AACgAACSAACOAACQAABKAACmAAB-AlfjAlGVAlFHAk2pAAAwAlEJAlDLAlCNAlBZAlAbAk_dAk-fAACIAAIqAAIuAAIsAAIwAACSAACOAACQAACmAleHAldpAlKXAAEOAlcJAlbLAlaNAlZZAlYdAlXrAlWtAlVvAlUxAAA4AAH6AAH0AAH4AAHyAAIuAAIwAAJCAAAQAAA6AAH2AACmAAAyAnGFAnFVAmWDAl9RAlmjAAAIAl8XAlpHAAHwAlrpAAAwAl7ZAluJAAA6AlwLAAAQAlyNAAJCAl0rAAAsAl2tAAA0Al4vAAAuAl6xAAA2AAA4AAD2AACeAmVjAmAHAAAKAmUXAmDpAAAwAmTZAmGJAAAkAmILAAAOAmKNAAAmAmMrAAAsAmOtAAA0AmQvAAAuAmSxAAA2AAA4AAD2AACeAACkAmuRAmZjAAAIAmtHAmcpAAAwAmsXAmrZAmqJAmpLAmoNAmnbAmmdAmlfAACIAAD6AACoAAD4AACyAACsAACuAAD2AACeAAEcAnEHAmxpAAAwAnDjAnCXAnBZAnAJAm_NAm-LAm9bAm8dAm7fAACIAAD6AACoAAD4AAIeAAIcAAIgAAD2AACeAACkAAGgAAAaAnQDAnPHAnOVAnLRAAHwAnNjAAAKAACkAAAaAACmAnURAnTjAAAIAAAyAAACAvZTAsIHAprFAnslAnjDAncRAAACAnejAAAyAngVAAAEAninAACmAAB-AnnRAnmjAACkAACqAnpVAAAEAnrnAACmAAHoAoqDAoNjAnwRAAACAnynAAEcAoIJAn1VAAAEAoFLAn4dAABMAn6ZAACUAn8XAAD0An-pAAE6AoArAAE0AoCbAACYAoEtAAE4AADcAoHrAAE0AAEGAoKVAAAEAoMrAAE0AAE-AoPRAAACAoRVAAAEAoVXAoUnAAAqAAB-AopnAooJAonLAoadAABMAocZAACUAomNAolrAoktAojvAoixAAA4AAGSAAGQAAGUAAGYAAGcAAGeAAGkAABKApKRApJjAounAAAiApEJAoxVAAAEApBLAo0dAABMAo2ZAACUAo4XAAD0Ao6pAAIIAo8rAAICAo-bAACYApAtAAIGAADcApDrAAICAAEGApGVAAAEApIrAAICAAE-AACqApMVAAAEApqjApjJApiLApRdAABMAphnApUXAAAqApgNApXZAACUApfrApetApdvApcxAAA4AAIaAAIUAAIYAAISAABCAAHoAAAQAppLApoXApnnAAAqAAHoAAA6AAAQAACqAsHlArSDAqJRApwjAACkApynAAGgAp0VAAHwAqGJAp3ZAABAAp5pAAHOAqFNAp8dAABCAp-rAAHIAqAXAAG6AqCbAABEAqEtAAHMAADcAAF6AqIrAAHIAAE-AqfjAqMnAAEcAqOVAAFOAqQrAAE0AqeJAqTpAAE6AqVZAAFYAqXtAAE4AqdLAqaXAAFeAqcbAAFcAADcAAEGAAE-Aq7VAqinAAAaAqkpAACwAqmrAAFkAq6JAq5XAq4ZAqrtAAFoAq3LAq2bAqvxAAFqAq1NAq0dAqzfAACIAAG2AACiAAF6AAG4AAEGAACgAABKAAEMArRnAq-XAACeArQpArPrArOtArDZAAD2ArNJArMLArLNArKvArJxAAA4AAGSAAGQAAGcAAGeAAGkAAGUAAGYAACMAAB-ArWRArVjAACkAACqAruVArZnAAAaArbpAACwArtjArsJArrZArqNArpbArirAAFkAroLArndArmfAACIAAI8AAJAAAEGAAI-AAF6AAHqAAEMAACqAsGnArxXAACeAsFjAsEJAsDLAsCpAr3ZAAD2AsBNAsArAr_tAr-vAr9xAAA4AAIaAAIUAAIYAAISAAJCAAIWAAAQAAA6AACqAAHoAAB2AtQRAstlAssnAsNjAACkAsrDAsQFAAACAsopAsTVAAAaAsVJAAIgAsXLAAIeAsnrAsaNAAIcAsmtAsdZAAD2AsfXAACeAshbAAD4AsjdAACoAslfAAD6AACIAADgAADeAsqVAAAaAAECAACqAAAcAtPFAswDAAACAtOjAtNnAtIpAs1VAAB-As3JAAJGAs5LAAG-AtHrAs8NAAG8AtGtAs_ZAACgAtBbAAG4AtDdAACiAtFfAAG2AACIAADgAADeAtMJAtLVAAB-AAECAADMAAAcAACqAAB2Au0DAuRjAtyFAtxnAtWlAAAyAtspAtZVAADOAtbJAACuAtdLAACsAtrrAtgNAACyAtqtAtjZAADQAtlbAADWAtndAADSAtpfAADYAACIAADgAADeAtwJAtvVAADOAAECAADMAAAcAuQlAuPnAuMpAt3VAAAaAt5XAACeAuLrAt8ZAAD2At-LAACsAuANAACyAuKtAuDJAACuAuFbAAD4AuHdAACoAuJfAAD6AACIAADgAADeAuOVAAAaAAECAAAcAAB2AuzVAuWlAuVnAAAaAAAcAuyFAufJAuenAubLAAAWAudbAACYAAIOAAAcAuxnAuiLAAAWAuwrAuvpAuutAutdAusXAurZAuqbAADcAAIOAAIKAAIQAAIMAADgAADMAADeAAAcAAB2AAH8AvYjAvXVAu6lAu5nAAAaAAAcAvWFAvDJAvCnAu_LAAAWAvBZAACUAAHsAAAcAvFLAAAWAvVnAvUZAvTrAvSpAvRdAvQtAvPXAvObAADcAABEAAG6AADgAAIkAADMAADeAABAAAAcAAB2AAHwAACqA2FFAzAlAxDHAwQRAv5DAvgjAAAyAvinAACmAvkVAAHwAv2JAvnZAABAAvprAAEkAvrpAAEoAv1NAvudAABCAvwXAAG6AvybAABEAv0tAAEmAADcAAF6Av4rAAEkAAE-AwPjAv8VAADCAv-nAACmAwArAAEkAwOJAwDpAAEoAwFtAAEmAwNLAwIZAAHWAwKXAAHcAwMbAAHaAADcAAEGAAE-AACqAwqDAwTjAAAyAwVnAACmAwpVAwYpAADAAwarAAEkAwoJAwnLAwmNAwlZAwkbAwjdAwifAACIAAG2AACiAAG4AACgAAF6AAEGAAEMAAB-AwsnAACmAxCVAwvpAADAAxBjAxAJAwzrAAEkAw_LAw-NAw9ZAw8bAw7dAw6fAACIAAI8AAJAAAI-AAHqAAF6AAEGAAEMAACqAAHoAyDRAxoDAxnnAxIjAAAyAxSJAxLpAACQAxRVAxOXAAA6AxQrAAFAAADeAAECAxmpAxVLAACOAxlrAxYVAAHyAxaNAACSAxktAxdZAAIwAxfbAAIsAxhdAAIuAxjfAAIqAACIAADgAADeAADMAAAcAyCjAyBnAxsVAAB-AyApAxvJAACQAx_rAxyLAACOAx0NAACSAx-tAx3ZAACgAx5bAAG4Ax7dAACiAx9fAAG2AACIAADgAADeAAECAAAcAACqAyfDAyGjAAAyAyeVAydnAyOJAyLpAACQAyNrAAFAAADeAycpAyRLAACOAybrAyatAyZZAyYXAyXbAADcAAIOAAIQAAIKAADgAADeAADMAAAcAAH8Ay_jAy-nAypJAyoVAylLAACOAynrAAFAAADeAAHwAy9VAy8pAytLAACOAy7ZAy6rAyxNAACSAy5tAy4dAy3XAy2bAADcAABEAAG6AABCAADgAADeAABAAADMAAHwAAAcAACqA0-HA0HDAzkRAzhnAzGjAAEcAzIVAAHwAzKXAAI0AzgJAzNZAABAAzPbAABEAzfLAzetAzdxAzcpAzbNAzWdAABCAzarAzZvAAA4AAFmAAFkAAGoAACwAAFqAAFoAAEYAAI4AzjVAAHwAAAaA0GjAznnAAEcAzxpAzwVAzvZAzsrAAE0AzuJAAE6AAE-AAD2AAAaA0FVA0EZA0DXAz2rAAE0A0CJA0BLA0ANAz_bAz-dAz9fAACIAAD6AACoAAD4AAF6AAEGAAEMAACeAAD2AAAaAACkA09RA0knA0jjA0MVAAB-A0OXAABKA0ipA0RZAACgA0hLA0gtA0VbAAG4A0fxA0eJA0dNA0crA0bvAAA4AAFmAAFkAAGoAAI4AAFqAAFoAAEYAACwAACqA08VA07jA0opAACMA06XA05ZA0srAAGYA04JA03LA02NA01bA00dA0zfAACIAAD6AACoAAD4AAF6AAEGAAEMAAD2AACeAACqAAAaAAIiA18DA17VA1cRA1bnA1EjAAB-A1IJA1HZAABAAADiA1KLAAAQA1aZA1ZrA1YpA1RNA1QXAAJCAADmA1XXA1WbA1VtAADcAADgAADkAADmAADMAADeAADiAAAcA16nA15jA1oJA1hLAACsA1nZA1kpAACuA1mXAADKAADIAADiA14pA1rLAACsA13ZA12rA1vNAACyA11XA10bA1ztAADcAADgAADkAADmAADeAADiAADMAACkAAAcAADqA2ERA2DjA2CVA2BnAAB-AAAcAADqAACqAAIiA5TlA4MRA3LVA2wDA2LHAAHwA2ZJA2YnA2PjAAB-A2RLAAAQA2XdA2UXAAA6A2WNAABCAAEKAABMAAAcA2vnA2cjAAB-A2eLAAAQA2urA2tdA2spA2jNAABCA2rZA2qXA2ptA2obAADcAACYAADgAAD0AACUAADMAABMAADeAAAcA3KjA2znAAB-A21pAACMA3JHA3IJA3HXA3GdA3FZA28rAAGYA3ELA3DNA3CbA3BfAACIAAF8AAGAAAF6AAEGAAGCAAF-AAEEAAEMAAAcAACqA4LnA4KHA3rDA3QjAAEcA3mJA3lLA3UXAAG6A3WZAABAA3YbAABEA3adAAIkA3kNA3jrA3itA3hvA3gxAAA4AAG0AAGyAAIoAAImAACWAAAWA3qLA3pZAAHsAACUAAAWA4JjA4ILA4DJA3wXAABKA4CpA3zdAACiA31ZAACgA33bAAG4A4BNA4ArA3_tA3-vA39xAAA4AAG0AAGyAAIoAAImAACWAAEEA4HpA4GZAACgAACUAAEMAAAWAACqAAAEAAHeA5SjA5RDA4wHA4RnAAEcA4rJA4UpAAE6A4qVA4hLA4gNA4fZA4ebA4ddA4cfAACIAAF8AAF-AAGAAAGCAAF6A4pNA4oZA4ndA4mrAAE0AAEGAAF-AAGCAAF6AAHeA4vpA4urAAE0AAE-AAEMA5QnA47JA40LAACsA46VA43pAACuA45XAADKAAEEAAAEA5PpA4-LAACsA5OrA5NVA5CNAACyA5MdA5LZA5KXA5JtA5IbAADcAACYAADgAAD0AACUAABMAAAEAADeAADMAAAcAAACAAGuAAB2BdABBLVhBDSTA8nFA5alAAB2A6iRA5djAAGuA5fDAAACA6BHA5inAAAcA54JA5lpAADMA53LA5orAADeA5qVAAAEA52NA5tdAABMA5vZAACUA5xXAAD0A5ztAADgA51bAACYAADcAACyAACsA6ALA57VAAAEA5_pA5-XAAEEAADKAACuAACsA6hnA6IJA6FpAAEMA6HrAAE-AAE0A6gpA6LVAAHeA6VLA6ONAAF6A6QZAAGCA6SdAAF-A6UrAAEGAAE0A6XNAAF6A6ZZAAGCA6bbAAGAA6ddAAF-A6ffAAF8AACIAAE6AAEcA7kVA6lnAAHeA6nHAAAEA7HDA6qjAACqA6sLAAAWA6yJA6vpAAEMA6xZAACUAACgA7GXA61pAAEEA7FdA7EZA7DbA66NAACWA68rAAImA6-tAAIoA7AvAAGyA7CxAAG0AAA4AAG4AACgAACiAABKA7jjA7OJA7LLAAAWA7NZAACUAAHsA7QLAAAWA7iXA7hZA7gbA7fdA7WNAACWA7YrAAImA7atAAIoA7cvAAGyA7exAAG0AAA4AAIkAABEAABAAAG6AAEcA8ADA7njAACqA7_nA7-pA7rHAAAcA7tJAAEMA7vXAAEEA7xdAAF-A7zZAAGCA79rA72LAAEGA74NAAF6A76bAAGAA78fAAF8AACIAAGYAACMAAB-A8mHA8ZJA8EnAAAcA8YjA8XLA8IrAADeA8KdAABMA8MpAADMA8WNA8PZAACUA8RXAAD0A8TtAADgA8VbAACYAADcAABCAAAQAAB-A8bnAAAcA8ljA8kLA8fdAABMA8jXA8iNAAEKAABCAAA6AAAQAAB-AAHwA_tlA9wHA8zDA8sRAAIiA8ujAACqA8wVAADqA8ynAAAcAAB-A81VAADqA9VRA84nAAAcA86jAACkA9MJA89pAADMA9LLA9AZAADiA9CrAADeA9KNA9FXAADmA9HbAADkA9JtAADgAADcAACyAACsA9ULA9PZAADiA9TpA9SXAADIAADKAACuAACsA9XnAAAcA9vjA9sJA9rLA9cZAADiA9erAADeA9gpAADMA9oNA9jXAADmA9lbAADkA9ntAADgAADcA9qXAADmAAJCAAAQA9uZAADiAABAAAB-A-oDA9zRAAIiA-NnA92VAAAaA94jAACqA-MpA97XAACeA99ZAAD2A-LrA-AJAAEMA-CLAAEGA-ENAAF6A-GbAAD4A-IdAACoA-KfAAD6AACIAAGYAACMA-PjAACqA-nVA-mXA-TpAACwA-lZA-WLAAEYA-YtAAFoA-kbA-bxAAFqA-dJAAI4A-fNAAGoA-hrAAFkA-jvAAFmAAA4AAG4AACgAABKAAB-A_MRA-rjAACkA_LnA_CpA-vVAAAaA-xZAAD2A-zXAACeA_BrA-2JAAEMA-4LAAEGA-6NAAF6A-8bAAD4A--dAACoA_AfAAD6AACIAAE0A_EVAAAaA_GZAAD2A_KrA_JJAAE-AAE6AAE0AAEcA_QnA_PVAAAaAAHwA_sjA_rVA_qXA_VJAAI4A_pZA_obA_ZLAAEYA_btAAFoA_dxAAFqA_fpAACwA_hNAAGoA_ndA_krAAFkA_mvAAFmAAA4AABCAABEAABAAAI0AAHwAAEcBBrHBAsRBARDA_yjAACqA_0nAAAcBAKJA_3VAAHwA_5pAADMBAJLA_8ZAABAA_-rAADeBAINBABtAADgBADdAABCBAFXAAG6BAHbAABEAADcAACSAACOBAMVAAHwBAQLBAPrAADeAAFAAACOBArjBAUVAAH8BAWnAAAcBAmJBAZpAADMBAlLBAcrAADeBAetAADgBAgZAAIKBAiXAAIQBAkbAAIOAADcAACOBAqpBAprAADeAAFAAACQAAAyBBIDBAvjAACqBAxnAAAcBBHVBA0pAAECBBGJBA3rAADeBBFLBBENBA7tAADgBBDZBBCbBBBdBBAfAACIAAG2AACiAAG4AACgAACSAACOAACQAAB-BBKnAAAcBBqjBBhJBBOpAADMBBgLBBRrAADeBBfVBBeNBBVtAADgBBdZBBcbBBbdBBafAACIAAIqAAIuAAIsAAIwAACSAAHyAACOBBppBBkVAAECBBoXBBnrAADeAAFAAAA6AACQAAAyBCfRBCGDBCFnBBwVAAHoBCEpBBzjAACqBB1JAAEMBCDrBB4LAAEGBB6NAAF6BB8ZAAHqBB-bAAI-BCAdAAJABCCfAAI8AACIAAEkAADAAACmBCejBCdnBCKVAAB-BCcpBCbrBCOJAAEMBCQLAAEGBCSNAAF6BCUZAACgBCWbAAG4BCYdAACiBCafAAG2AACIAAEkAADAAACmAAAyBC3DBCijAACqBC2VBC1nBC0rBCnJAAE-BCzpBCytBCrLAAEGBCxZBCwXBCvbAADcAAHaAAHcAAHWAAEmAAEoAAEkAACmAADCBDRjBDQnBDPVBC-JBC9rAAE-AAEkBDOZBDNrBDMpBDDNAAF6BDLdBDKXBDJbBDItAADcAAEmAABEAAG6AABCAAEoAAEkAABAAAHwAACmAAAyBGkHBFdRBD6DBDXjAACqBDZVAAHwBD3lBDcFAAB2BDwJBDvLBDgnAAAcBDiZAABABDkrAADeBDmpAADMBDodAAIkBDqtAADgBDsXAAG6BDubAABEAADcAAAWBDynAAAcBD2LBD1ZAAHsAACUAAAWBD5nAAAcAAAaBEejBD9VAAH8BEblBEAFAAB2BEUJBEDnAAAcBETLBEGrAADeBEIpAADMBEKtAADgBEMdAAIMBEOXAAIQBEQZAAIKBESbAAIOAADcAAAWBEWnAAAcBEaLBEZbAAIOAACYAAAWBEdnAAAcAAAaBE-FBEhlAAB2BEjnAAAcBEnpBEmVAAECAAAaBE9VBE8XBErrAADeBE7ZBE6LBE5NBEwtAADgBE4JBE3bBE2dBE1fAACIAAD6AACoAAD4AACuAACyAACsAAD2AACeAAAaBFAnAAAcBFclBFHpBFEJAADMBFGVAAECAADOBFbVBFaJBFZLBFMrAADeBFYNBFPtAADgBFXZBFWbBFVdBFUfAACIAADYAADSAADWAADQAACyAACsAACuAADOAAAyBGBlBFgFAAB2BGADBFjjAACqBFlnAAAcBFrpBFoJAADMBFqVAAECAAB-BF_VBF-JBF9LBFwrAADeBF8NBFztAADgBF7ZBF6bBF5dBF4fAACIAAG2AACiAAG4AACgAAG8AAG-AAJGAAB-AAACBGDnAAAcBGjjBGGDAACqBGiFBGLpBGKVAAECAAAaBGhVBGgJBGfLBGQrAADeBGeNBGTtAADgBGdZBGcXBGbbBGadBGZfAACIAAD6AACoAAD4AACeAAD2AAIcAAIeAAIgAAAaAAACAACkBJCFBGnlAAB2BHdDBHaRBHDVBGsnAAHoBHCXBGvjAACqBGxJAAA6BGzLAAAQBG1pAAIWBHBZBG4NAAJCBG6rAAISBG8tAAIYBG-vAAIUBHAxAAIaAAA4AAD2AACeBHZnBHYpBHHjAACqBHJJAAEMBHLZAAHqBHNNAAF6BHPbAAI-BHXrBHSLAAEGBHUdAAJABHWfAAI8AACIAAFkAACwAAAaBHcjAACqAACkBInRBISjBH3VBHinAAB-BH2XBHlpAACMBHnrAAGYBHptAAGUBH1ZBHsJAAGkBHuLAAGeBHwNAAGcBHyvAAGQBH0xAAGSAAA4AAD2AACeBIRnBIQpBIPrBH8JAAEMBH-XAABKBIAZAACgBIOtBIDLAAEGBIFbAAG4BINxBIINAAF6BIKdAACiBIMfAAG2AACIAAFqAAFoAAFkAACwAAAaBImnBIlVBIkrBIXJAAE-BIjpBIiZBIhtBIcLAAEGBIgXBIfbAADcAAFcAAFeAAE4AAFYAAE6AAE0AAFOAAEcBJBjBJAnBI_VBIuJBItrAAE-AAHIBI-ZBI9pBIyNAAF6BI8dBI7rBI6XBI5bBI4tAADcAAHMAABEAAG6AAHIAABCAAHOAABAAAHwAAGgAACkBLClBKFDBJmRBJlVBJIjAACqBJQJBJLLAAAQBJNXAAA6BJPnAAHoAAAqBJSLAAAQBJkdBJVnAAHoBJjXBJYNAABCBJiZBJbrAAISBJdtAAIYBJfvAAIUBJhxAAIaAAA4AACUAAAqAABMAAAEBJojAACqBKEnBJvJBJuVBJtrAAE-AAICAAAEBKDVBJ0LBJzrAAEGAAICBKCdBKBZBKAXBJ_pBJ-rBJ9bBJ8tAADcAAIGAACYAAICAAIIAAD0AACUAABMAAAEAAAiBKjjBKiRBKhVBKeXBKLnAABKBKNJAAGkBKPLAAGeBKddBKcZBKTNAAGcBKVrAAGYBKXtAAGUBKZvAAGQBKbxAAGSAAA4AACUAABMBKgnAAB-AAAqAAAEAAACBLBRBLAnBKrJBKqVBKprAAE-AAE0AAAEBK_VBKwLBKvrAAEGAAE0BK-dBK9ZBK8XBK7pBK6rBK5bBK4tAADcAAE4AACYAAE0AAE6AAD0AACUAABMAAAEAAEcAAACBLMDBLJRBLIVBLHnAAHoAACmAAAEBLLjAACqAACkBLURBLTjBLSVBLRnAAB-AACmAAAEAAAyAAACBWTnBRslBNNTBLoFBLfDBLcRAAACBLejAAAyAAAIBLhHAACmBLjVAAAaBLnRBLmjAACkAAAKAAHwBLqVAAAaBMaDBMDRBLuHAAGgBMCpBLxjAACkBLzXAACeBL1ZAAD2BL3JAAIgBL5NAAIcBL7LAAIeBL9bAAD4BL_dAACoBMBfAAD6AACIAAAwBMZjBMGHAAEcBMYpBMJXAACeBMLZAAD2BMNJAACuBMPLAACsBMRNAACyBMTbAAD4BMVdAACoBMXfAAD6AACIAAAwAAAIBM0RBMdjAACkBMzHBMgXAACeBMypBMjZAAD2BMxJBMwLBMvNBMurBMttBMsvBMrxAAA4AAA2AAAuAAA0AAAsAAAmAAAOAAAkAAAwAAAKBNMjBM3XAACeBNLHBNKpBM7ZAAD2BNJJBNILBNHNBNGrBNFtBNEvBNDxAAA4AAA2AAAuAAA0AAAsAAJCAAAQAAA6AAAwAAHwAAAIBPXFBOyRBN_DBNSjAAAyBNsVBNVHAACmBNXpAAH2BNrXBNaJAAA6BNcLAAAQBNeNAAJCBNgZAAIwBNidAAIuBNkrAAHyBNmtAAH4BNovAAH0BNqxAAH6AAA4AAEOBNuHAACmBN-pBNxJAACQBNzLAACOBN1NAACSBN3ZAAIwBN5bAAIsBN7dAAIuBN9fAAIqAACIAAAwBOXjBOCVAAB-BOEHAACmBOWpBOHXAABKBOJJAACQBOLLAACOBONNAACSBOPZAACgBORbAAG4BOTdAACiBOVfAAG2AACIAAAwBOZHAACmBOxVBOgJBOdpAACQBOfXAAE8AAEOBOwpBOjLAACOBOlNAACSBOvZBOurBOtXBOsbBOrtAADcAAE4AAEwAAF4AAE0AAEsAAE6AAAKBO2DBO1jAAAyAAAIBO4HAACmBPWjBPBJBPAVBO9pAACQBO_XAAE8AAEOAAHwBPVVBPUZBPTpBPGLAACOBPINAACSBPSdBPRrBPQXBPPbBPOtAADcAAHEAABEAAG6AAHAAABCAAHGAABAAAHwAAAIBQhjBP8RBPbVAAB-BPfDBPeHAAEcAAAEBP7LBP6pBPzJBPkdAACiBPyHBPnXAABKBPxNBPwrBPvtBPuvBPtxAAA4AAA2AAAuAAA0AAAsAACWAAAEBP1XAABKBP5HBP4ZAACgAACUAAAEAAAwAAAWBQgDBP_HAAEcBQLJBQKVBQDLAACsBQJdBQGXAADKBQIpAACuAAEOAABMAAAEBQNLAACsBQfVBQedBQdrBQcXBQbZBQapBQVNAACyBQZbBQYtAADcAAEUAACYAAEQAACUAAD0AAESAABMAAAEAAACBRrDBRqRBRJJBQwVBQnLAAAQBQpHAAHwBQvdBQsXAAA6BQuNAABCAAEKAABMBRILBRHHBQ0XAAG6BQ2ZAABABRGpBQ5bAABEBQ7dAAIkBRFNBRErBRDtBRCvBRBxAAA4AAA2AAAuAAA0AAAsAACWAAAwAAAEAAAWBRfVBRMLAAAQBROHAAHwBRedBRRNAABCBRdXBRcrBRbZBRabBRZpBRYtAADcAAEUAAEQAACYAACUAAESAAD0AABMBRpLBRoHBRjXAAI0BRnpBRmZAAHsAACUAAAwAAAEAAAWAAAIAACcBUMFBULTBTSjBSJDBRyRAAACBR0VAADOBR2HAAEcBSIpBR5JAACuBR7LAACsBR9XAADUBR_NAACyBSBZAADQBSDbAADWBSFdAADSBSHfAADYAACIAAAwBShRBSMVAAB-BSOHAAAiBSgpBSRJAAJGBSTLAAG-BSVXAABKBSXNAAG8BSZZAACgBSbbAAG4BSddAACiBSffAAG2AACIAAAwBS7HBSkVAAAEBSmXAAAqBS6JBS5LBSqdAABMBS4NBStZAACUBS3pBS2rBS1tBS0vBSzxAAA4AAA2AAAuAAA0AAAsAAAwAABCAAAQAAA6BTRVBTAJBS_ZAACUAAIyBTQZBTDLAAAWBTPdBTOXBTNrBTMbBTLpBTKtAADcAAHEAAHGAABEAAHAAAG6AAIkAABAAAHwBTWDBTVRAAACAAAIBTyHBTZVAAAEBTxRBTcXAAAqBTwJBTvpBTuLBThdAABMBTjZAACUBTtNBTsrBTrtBTqvBTpxAAA4AAA2AAAuAAA0AAAsAAAmAAAOAAAwAAAkAAAIBUKRBUJVBT4JBT3ZAACUAAEsBT6LAAAWBUIdBUHXBUGrBUFZBUEbBUDpBUCtAADcAAE4AAE6AAEwAAEsAAE0AAF4AAEuAAAKAAAIAAAMBVSVBU1RBUQjAAB-BU0DBUfJBUUHAAHwBUWLAAAQBUeTBUZXAAA6BUdNBUcZAABAAABWAAB0AAAMBUzTBUiHAAHwBUkLAAAQBUyXBUnNAAJCBUxbBUwrBUvZBUupBUttAADcAAEmAAEoAABWAAEkAACCAABoAAAMAAAyBVRDBVQTBVPjBU6HAAEcBVAJBU9XAADKBU_pAACuAAEOBVCLAACsBVOrBVNXBVMbBVLpBVKZBVJtAADcAAEmAABWAAEoAACCAABoAAEkAAAIAAAMAABIBWSTBWLRBVyDBVxHBVYXAAI0BVajAAEcBVwJBVvLBVuNBVfZAABABVtpBVibAABEBVkdAABCBVsrBVrtBVqvBVpxAAA4AAA2AAAuAAA0AAAsAAAwAABQAAAgAAA-AAJQBWKjBV1XAABKBWJpBWIJBWHNBWGHBWFLBV8ZAACgBWErBWDtBWCvBWBxAAA4AAA2AAAuAAA0AAAsAAAgAAJQAABQAAA-AAAwAAAyBWRDBWQjBWPHAAEcAAJQAAAIAABIAAAMBZFFBZEVBYDRBW4TBWZDAAACBW1jBWclAACkBWeHAAAEBW0XBWhLAAAWBWjpAACMBWnJBWmZAACUAAB4BWzdBWqNAACWBWsrAAGYBWutAAGUBWwvAAGQBWyxAAGSAAA4AAB6AAB8BW3HAAAEAAEcBYClBXTDBW8HAAHwBXSXBW_jAAAyBXBJAAA6BXDpAAH2BXFLAAAQBXHNAAJCBXRZBXKrAAHyBXMtAAH4BXOvAAH0BXQxAAH6AAA4AAB4AAB8BXrjBXWHAADCBXqXBXZpAACMBXbJAAGaBXdLAAGOBXfNAAGWBXpZBXirAAGYBXktAAGUBXmvAAGQBXoxAAGSAAA4AAB4AAB8BYBHBXupAADABYAXBX_JBXyrAAEkBX-LBX9NBX8ZBX7bBX6dBX5fAACIAACKAAB6AACGAAB4AACyAACsAACuAAB8AAEcAAAMBYnDBYiTBYhjBYIlAAAyBYKHAAAEBYgXBYNLAAAWBYPpAAFGBYTJBYSZAACUAAB4BYfdBYWNAACWBYYrAAFCBYatAAFKBYcvAAFEBYexAAFMAAA4AAB6AAB8AAAIBYmlBYljAAAyAAAIAAAMBZDHBYqTAAAEBZClBYtpAADABZBjBZAJBY_XBYyrAAEkBY-LBY9NBY8ZBY7bBY6dBY5fAACIAACKAAB6AACGAAB4AAC-AAC6AAB8AAC8AAAIAAAMAAGmAAAeBb_lBa0TBazVBZ8DBZjRBZMHAAHwBZiXBZPjAACkBZRpAACwBZhZBZUJAAA6BZWLAAAQBZYtAAFoBZaNAAJCBZcxAAFqBZerAAFkBZgvAAFmAAA4AAB4AAB8BZ7jBZmHAAFOBZ6XBZppAACwBZ5ZBZstAAFoBZuxAAFqBZwJAAFgBZyLAAAYBZ0NAAFiBZ2rAAFkBZ4vAAFmAAA4AAB4AAB8AAAIBaYRBZ_jAACkBaXHBaCpAACwBaWXBaVZBaGtAAFoBaUbBaJxAAFqBaTJBaSLBaRNBaQdBaPfAACIAACKAAB6AACyAACsAACuAACGAAB4AAB8AAEcBayHBabpAACwBaxjBawXBavZBauJBahtAAFoBatNBasbBalxAAFqBarLBaqdBapfAACIAACKAAB6AAC6AACGAAC-AAC8AAB4AAB8AAAIAAGmAAAeBbyjBbxVBbSRBbPJBa8DBa7HAAHwAAF2BbOXBbNLBbApAACMBbMdBbLHBbKNBbJZBbIbBbHfAACIAACKAACGAAB4AAC4AAF2AAB6AAC0AAB8BbRpAACMAAC2BbwDBbvHBbmJBblLBbYpAAE6BbkXBbjNBbiZBbhbBbgdBbffAACIAACKAAB6AACGAAB4AAC4AAB8AAC0BbupBbtLBbsZBbrrAAE0AAFyAAB4AAC0AAC2AAF2AAACAAAeBb-DBb9RBb8VBb5JBb4HAAHwAAF2Bb7HAAHwAAF2AAAeAAAIAACcBc_TBceRBcdVBccXBcHDBcGHAAHwAACmBcbjBcKpAACMBcaHBcZLBcYJBcXNBcWZBcVbBcUdBcTfAACIAACKAAB6AACGAAB4AACSAACQAACOAACmAAAyAAB8AAAeBc-DBc9VBc8XBc7jBc6HBcrpBcmJAAE6BcqLBcprAAE0AAFAAACOBc5LBc4JBc3NBc2ZBc1bBc0dBczfAACIAACKAAB6AACGAAB4AACSAACQAACOAACmAAAIAAB8AAAeAABIAAAMBwUhBlnlBhgTBfVVBdeFBdPRBdIDAAACBdKjAACkBdMnAAAaBdOHAAAEAAEcBdRnAAAaBdVjBdUDAAAyAAAABddDBdcXBdZHAAAEBdbLAAAWAAHSAABKAAAABdgnAAAaBeCjBd_DBdkRAACkBd6XBdnHAAFOBdpLAAAYBd5ZBdsNAAFiBdutAAFoBdwpAACwBdyxAAFqBd0JAAFgBd2rAAFkBd4vAAFmAAA4AABSBd8HAAFOBd-LAAAYAABaBeBRAACkAAAABe6DBehRBeaXBeHHAAHwBeJJAAA6BeZZBeMLAAAQBeONAAJCBeQtAAFoBeSpAACwBeUxAAFqBeWrAAFkBeYvAAFmAAA4AAIABegJBedHAAHwBefLAAAQAABaAABkBe5XBekpAACwBe4ZBentAAFoBe3HBe2NBe1LBe0bBetxAAFqBezJBeydBexfAACIAAG2AACiAAJEAAG4AAHSAAHQAAHkAACgAABKBfURBfTXBe-pAACwBfSHBfRZBfQNBfDtAAFoBfPLBfObBfHxAAFqBfNJBfMdBfLfAACIAADyAADsAACuAADwAACsAACyAADoAAEcAADuAAAABg9DBf8RBfbnBfaHAAGgAAAGBf7HBf0JBffFAAACBfhjAACkBfjZAABABflXAAG6BfzNBfyLBfpdAABCBfrrAAHIBftbAABEBfvpAAHOBfxtAAHMAADcAAAUAABOBf2jAACkBf6XBf5ZAAIyAAIAAAA8AAAGBggjBgDnBgAFAAAyBgCHAAEcAAAGBgfHBgYJBgHFAAAyBgJXAAFeBgXNBgWLBgNZAAFYBgPrAAE0BgRbAAFcBgTpAAE6BgVtAAE4AADcAAAUAABOBgeXBgbFAAAyBgdZAAFYAAIAAAA8AAAGBg8nBgjXAACeBg7JBgoFBgnHAACmAAAGBg6NBg5HBgsZAAD2Bg4LBg3pBg2rBg1tBg0vBgzxAAA4AAGSAAGQAAGUAAGYAACMAAAUAAAGAABOAAA8AAB-BhBjBhARAACkAAAABhfnBheRBhFXAACeBhdJBhKFBhJHAACmAAAGBhcNBhbHBhOZAAD2BhaLBhZpBhYrBhXtBhWvBhVxAAA4AAGMAAGGAAGKAAGEAAGIAAAUAAAGAABOAAA8AAAAAADaBlmFBkbRBiqDBiHVBhmjAAAyBhoHAAHwBh0JBhrXAAA6BhtLAAAQBhznBhwpAACQBhyZAABAAABSAABaBiGXBh3LAAAQBh5NAAJCBiFZBh8nAAIwBh-rAAHyBiAtAAH4BiCvAAH0BiExAAH6AAA4AABSAABkBiLnBiKHAACmAAAGBipHBiiJBiPjAAAyBiRZAABABiTXAAG6BihNBigLBiXrAAEkBiZdAABCBibbAABEBidpAAEoBiftAAEmAADcAAAUAABOBioXBiljAAAyBinZAAIyAAIAAAA8AAAGBjijBjHVBiunAAB-BjCXBixHAADCBizLAAGOBi1JAAGaBi3NAAGWBjBZBi6rAAGYBi8tAAGUBi-vAAGQBjAxAAGSAAA4AABSBjEHAADCBjGLAAGOAABaBjhHBjKnAACmBjcJBjNXAAHcBjbNBjaLBjRrAAEkBjTZAAHWBjVbAAHaBjXpAAEoBjZtAAEmAADcAAAUAABOBjgXBjfZAAHWAAIAAAA8AAAGBkCnBjlHAACmBkBVBjsJBjpLAACOBjrrAAFAAAE0BjuLAACOBj0NBjzZBjypAACSAAE6AABSBkAZBj_XBj-rBj9bBj8pBj7tAADcAAE4AAE6AAD8AAE0AABkAABSAAAGBkaVBkZHBkYXBkHpAADABkXJBkWLBkVNBkMrAAEkBkUZBkTbBkSdBkRfAACIAADyAADsAADwAADoAACyAACsAACuAADuAAEcAADaBllDBkejAAAyBk-nBkhHAACmBk9VBkoJBklLAACOBknrAAFAAAHgBkqLAACOBkwNBkvZBkupAACSAAHmAABSBk8ZBk7XBk6rBk5bBk4pBk3tAADcAAHkAAHmAAD8AAHgAABkAABSAAAGBlkVBlVHBlCpAADABlUXBlTJBlSLBlRNBlIrAAEkBlQZBlPbBlOdBlNfAACIAAG2AACiAAG4AACgAAHQAAHSAAJEAABKBljXBlapBlZLAAGiAAHSBliJBlhLBlgNBlfrAAFAAAHgAAHQAAHSAAHmAABKAAB-AAAAAAASBtRTBp4FBn_jBm2DBltRAAACBmNVBlwnAADOBmIXBlzHAAAEBl1LAAAWBl5JBl4ZAACUAABSBmHZBl-NBl9dAACWAABUBmArAAFCBmCtAAFKBmEvAAFEBmGxAAFMAAA4AABSBmMJBmLLAAAWAABaAABkBmpJBmSnBmRHAAEcAAAGBmoHBmnLBmkNBmXdAABMBmZXAAD0BmbZAACUBmdrAAE0BmfbAACYBmhpAAE6BmjtAAE4AADcBmmXAAD0AABOAAAUAAAGBm1XBmsnAADUBm0LBmzHBmwNAAEKBmyZAAGwAAIAAAAGAAAUAAA8Bn-RBnXVBm6nAAB-BnSXBm9HAAAEBm_LAAAWBnDJBnCZAACUAABSBnRZBnINBnHdAACWAABUBnKrAAGYBnMtAAGUBnOvAAGQBnQxAAGSAAA4AABSBnWJBnVLAAAWAABaAABkBnxJBnwHBnbnAAAiBnvLBnsNBnfdAABMBnhXAAD0BnjZAACUBnlrAAICBnnbAACYBnppAAIIBnrtAAIGAADcBnuXAAD0AABOAAAUAAAGBn9XBn0nAABKBn8LBn7HBn4NAAEKBn6ZAAGwAAIAAAAGAAAUAAA8AAAABo9DBoCRAAACBogVBoFLAAAWBofnBoIHAAAEBoMJBoLZAACUAABSBoSNBoRZBoQdAACWAABUAABSBoeZBodXBocrBobbBoapBoZtAADcAAHkAAHmAAD8AAHgAABkAABSAAHSBomXBolHBoknAAAqAAB-AAAGBo8nBo7JBo6NBo5HBo4LBotdAABMBovZAACUBo3rBo2tBo1vBo0xAAA4AAGSAAGQAAGUAAGYAAAUAAAGAABOAAA8AABKBp3RBpeVBpbnBpCHAAAEBpELAAAWBpIJBpHZAACUAABSBpONBpNZBpMdAACWAABUAABSBpaZBpZXBpYrBpXbBpWpBpVtAADcAAE4AAE6AAD8AAE0AABkAABSBpdLAAAWAACsBp2nBp1HBpiXAAAqBp0JBpzNBpyLBpndAABMBppZAACUBpxrBpwtBpvvBpuxAAA4AAGMAAGGAAGKAAGEAAAUAABOAAA8AAAGAADaAAAABr8nBq_VBqeRBp9jAAB-BqdDBqAHAAHwBqKJBqDXAAA6BqFLAAAQBqJNBqIZAABAAABSAABwBqMLAAAQBqQNBqPXAAJCAABkBqcXBqbZBqarBqZbBqYpBqXtAADcAAEmAAEoAAD8AAEkAABSAABkAAAyBq-DBq9jBqiHAAEcBqqJBqlXAADKBqpNBqopAACuAAEqAABwBqsLAACsBqwNBqvpAACyAAEoBq8XBq7ZBq6rBq5bBq4pBq3tAADcAAEmAAEoAAD8AAEkAABSAABkAAHUAAAABr1RBrcDBrbHBrEXAAI0BraJBrHjAAEcBrZNBrYLBrLZAABABrNdAABCBrPbAABEBrXrBrWtBrVvBrUxAAA4AAJKAAJIAAJMAAJOAAAUAABOAAA8AAAGBr0jBrfXAABKBrzJBryNBrxpBrwHBrvLBrmZAACgBrurBrttBrsvBrrxAAA4AAJKAAJIAAJMAAJOAAAUAAAGAAEqAABOAAA8AAAyBr7DBr6jBr5HAAEcAAAGAAHUAAAABtCjBtBVBskRBsXXBsEDBsDHAAHwAACmBsGpAACMBsWHBsVJBsULBsTNBsSZBsRbBsQdBsPfAACIAAFQAAFUAAFSAAFWAACSAACOAACQAACmBsjJBscDBsbHAAHwAACmBsiNBshLBsgpAACMAAEqAABaAABwAABkBtADBs_HBs2JBsppAAE6Bs1NBs0LBszZBsybBsxdBswfAACIAAFQAAFUAAFSAAFWAACOAACSBs-XBs9ZBs8pBs7rAAE0AAFAAACQAAFWAABkAACmAAAAAAH-BtQRBtPDBtOVBtJJBtIHAAHwAACmBtNXBtMHAAHwAACmAABkAAH-AAAyAAHUBwTFBvQnBuRjBtyRBtXVAAB-BtZXAABKBtxJBteDBtdHAAEcAAAGBtwNBtvpBtiZAACgBtuLBtttBtsHBtrxBtqrBtpvAAA4AAFmAAFkAAFqAAAGAAFoAAAUAACwAABOAAA8BuQDBt1HAAEcBuPVBt-JBt5XAADKBt9NBt8pAACuAADIAABwBuOZBuNrBuMXBuLpBuENAACyBuGLAACsBuKbBuJtAADcAAEgAAD8AAEiAABkAAEeAAIAAAAGAAAABvPDBvORBuxVBuWHAAHwBueJBuZXAAA6BubZAABABudLAAAQAABSBugLAAAQBuwZBulNBukXAAJCAABkBuvXBuurButbBuspBurtAADcAAEgAAEiAAD8AAEeAABkAABSBu1XBu0HAAI0AAAGBvNJBvMNBvLHBu6ZAABABvKLBvJpBu-bAABEBvItBvHxBvCdAABCBvGrBvFvAAA4AAFmAAFkAAFqAAFoAACwAAAUAAAGAABOAAA8AACkAAEABv2DBv1VBvYRBvXXBvWHAAHwAAF0AACeBv0jBvzHBvyXBvxZBvipBvfJAAE6BvhrAAE0AAFwBvwNBvvLBvmrAAE0BvuJBvtbBvsdBvrfAACIAAD6AACoAAD4AAFwAAFuAAFsAAD2AACeAAF0AACkAAAaBwSjBwRRBwQVBwPXBwOZBv9pAACMBwNHBwMNBwLLBwCrAAGYBwKJBwJbBwIdBwHfAACIAAD6AACoAAD4AAFwAAFuAAFsAAF0AAD2AACeAAAaAAAAAAEAAAASBx6VBxHnBwoTBwZlAAAaBwnFBwgjBwdDAADOBwfRAAB-AAAABwiHAAAEBwmDBwlRAAACAAAIAACqAAB2BxGFBxFlBw-RBw7DBwujAAAyBwwHAACmBw4JBwzLAAAQBw1XAAA6Bw3pAACQAAEOBw6pAAH2AADMBw9jAAB-AACqBxAHAACmBxEDBxDjAAAyAAAIAAAAAAAMAAASBxnTBxaRBxRFBxMDAAACBxQjBxPHAAAEAAAcAACqBxZlBxWDBxVHAAHwAAAcBxYjAACkAACqAAB2BxmDBxljBxgFBxfHAAAEAAAcBxklBxjHAAFOAAAcAAB2AAAIAAAABx5FBx4lBxzRBxuDBxtHAAHwAAAcBxyjBxxHAADCAAAcAACqBx3DBx2jAAAyAAAIAAAAAAAMAAASBymnByTlByIDByHHByERByBTAAGgByDFAACmAAASByGjAAEcAAAIAAAGBySRByRjByMTAACkByQFByPHAACmAAAGAAASAACqAAAABylFBykTByfjByaDByZHAAEcAAAGByeRBydHAAAiAAAGAAAAByjDByiRAAACAAAIAACqAAAMAAB2AAAe"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (3, 7, 8), (3, 7, 9), (3, 7, 10), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10), (4, 7, 8), (4, 7, 9), (4, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038, checked_039, checked_040, checked_041]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00376
