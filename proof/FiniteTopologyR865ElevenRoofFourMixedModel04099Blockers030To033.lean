module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1920, 1920, 1888, 1888, 1792, 1792, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 258, 260, 296, 304, 328, 336, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[130], [129], [258], [260], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨30, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1565, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨3096, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1539, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨2565, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨5160, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨6192, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨198144, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨6190, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨201256, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨399400, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨393222, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨4651, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨327685, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786478, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨655400, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨6286, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨5256, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨655496, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨196611, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨660480, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2233344, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5174, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1184768, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨4330560, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨786512, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2587, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨17448, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨9256, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨33896, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1082408, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨6224, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨393240, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2228264, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1179688, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨4325480, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7925760, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨410672, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨792576, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨402480, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨427120, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4683, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2359344, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1310768, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨4456560, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13576, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4338688, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨796672, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨5192, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨7864800, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [296]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨541768, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨9288, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨550152, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨9480, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨196637, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨672768, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨664576, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨33864, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34056, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1737728, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1704200, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨61920, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,9), (4,5,9), (3,6,9), (4,6,9)], [296]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1316864, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨655432, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨786480, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4661, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨213640, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨589877, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨213768, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨246344, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4407880, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨205384, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨330240, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨17035, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨17163, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨49739, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4211275, ⟨[(3,6), (4,6), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨395779, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨594432, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨594947, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨17045, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨17173, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨49749, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4211285, ⟨[(3,6), (4,6), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨8789, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨394757, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595973, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨589867, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨786576, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1835280, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1118720, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1120261, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1114155, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨804864, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1869824, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1114165, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1119235, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨658576, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨658512, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨1707280, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨332336, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1310766, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨35088, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨199685, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨657045, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨656981, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1705749, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨589973, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨589909, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1638677, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655510, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨655446, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1704214, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨327707, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨333867, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1315333, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨791045, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨673816, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨665624, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1738776, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨672259, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨664067, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1737219, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨199192, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1315846, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨608261, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨600069, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1673221, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨199174, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨606720, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨598528, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1671680, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨673798, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨665606, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1738758, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨332851, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨672285, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨664093, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1737245, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4470784, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2365440, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨14606, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6222, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨656949, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨6288, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4272640, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2167296, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨342283, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨333963, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨333899, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4274203, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2168859, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨330755, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4274181, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2168837, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2234392, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨803846, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨4343832, ⟨[(3,6), (4,6), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18704, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨591400, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨17462, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨4474880, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨411912, ⟨[(3,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨399496, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨655414, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨399432, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791558, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1185816, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨607235, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2377728, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨17544, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1320960, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨4342784, ⟨[(3,6), (4,6), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨803333, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4339718, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2234374, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1185798, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨4338179, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2232835, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1184259, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨788013, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1120283, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2376728, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨33928, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨329240, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨4261480, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨2164264, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1115688, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨229992, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨4456558, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359342, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨4459624, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨2362408, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1313832, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨428136, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨403496, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨34926, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨10286, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18478, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨426605, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨401965, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨410157, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨5270, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨428168, ⟨[(3,6), (4,6), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨411688, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4325512, ⟨[(3,6), (4,6), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4458093, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨2360877, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1312301, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨33387, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨8747, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨4259947, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2162731, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨231533, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨206893, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨215085, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4263021, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2165805, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1117229, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨791576, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨2165296, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨4262512, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1116720, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨10288, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨791067, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨589963, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨34960, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨4328592, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨2231344, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨1182768, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18480, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4259957, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2162741, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨786574, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨4328051, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1182259, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨2230835, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4263027, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2165811, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1117235, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨594973, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨659997, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨4325494, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2228278, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1179702, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2179584, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595995, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2376710, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2376197, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2180099, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨361072, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨336432, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨344624, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨33910, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9270, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨4456592, ⟨[(3,6), (4,6), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨427152, ⟨[(3,6), (4,6), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨33397, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨426611, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨401971, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨361587, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (1,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨336947, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (3,8), (1,9), (4,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345139, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨410163, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨599043, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1672195, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨795672, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1868824, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨589899, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1638667, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2228360, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2232392, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨592947, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨593043, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨592979, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1641747, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨608283, ⟨[(0,7), (1,7), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨600091, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1673243, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨803355, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨795163, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1868315, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨657971, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨398384, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4469253, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨406285, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨397965, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨592432, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨397901, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨795654, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1868806, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨591496, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨591432, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨1640200, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592528, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨592464, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨397869, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1641232, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨789640, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨789576, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨1838344, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨795141, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1868293, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨202797, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨789131, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨789067, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1837835, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨786510, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1835278, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨201781, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨607261, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨599069, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1672221, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨593037, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨592973, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1641741, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨397875, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨398416, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses044 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406800, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1315864, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨4469784, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨201877, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨201813, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨5206, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨789035, ⟨[(0,7), (1,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨210197, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses045 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13590, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨4273155, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2167837, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1119261, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨4273181, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨4469766, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨2228374, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2162837, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩
]

def witnesses046 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359438, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨2162827, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨340752, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨332368, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨332432, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨2359440, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨4469275, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1315355, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩
]

def witnesses047 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨406291, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4338205, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1184285, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨397907, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨397971, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2363931, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2232861, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043 ++ witnesses044 ++ witnesses045 ++ witnesses046 ++ witnesses047

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BqQHAupVAIOjADHnABmJAAHlAABEAAJXAAAEAALZAAAsAA7hAAOTAAAOAAoBAARDAAAqAATLAAAiAAVdAAByAAXbAAB0AAnpAAaPAAAoAAcfAAB6AAeFAABwAAmrAAltAAiNAACCAAkRAAB8AAB-AAEaAAEcAACAAAqLAAAiAAsdAAByAA6FAAvPAAAoAAxbAAB0AA5pAA0NAACCAA2RAAB8AA4fAAB6AAB-AACAAAAIAA9dAAByABlTABQFABBLAAAiABDBAAACABFPAAAoABHbAAB0ABPpABKNAACCABMRAAB8ABOfAAB6AAB-AACAABSbAAB0ABkpABVLAAAiABjrABYPAAAoABafAAB6ABitABhBABeNAACCABgRAAB8AAB-AAAeAAEaAAEcAACAAACUABoLAAAiADEXABrlAAASACbhABuTAAAOABwZAAAsACIBABzPAAAoAB1DAAAqAB3NAACCAB5FAADSACHtAB8dAAByACGpAB_RAAB8ACFrACCbAAB0ACEfAAB6AAB-AABYAABaAABcACaFACLPAAAoACNNAACCACZtACQdAAByACSbAAB0ACYpACVfAAB6ACXRAAB8AAB-AABaAABcAACGACdZAAAsADDTACgPAAAoACiNAACCAC0BAClDAAAGACztACodAAByACypACrRAAB8ACxrACubAAB0ACwfAAB6AAB-AABYAABaAABcADCFADBtAC4dAAByAC6bAAB0ADApAC9fAAB6AC_RAAB8AAB-AABaAABcAAAeAADMADGZAAAsAAAMAF9lADKJAABEADMXAAASAEeLADPZAAAKADzhADSTAAAOADyPADVfAAFyADXdAAA6ADlBADaDAAAqADkRADdbAAA8ADfrAABGADhtAAGeADjpAABIAABMAADQADxFADorAABGADwRADrbAAA8ADttAAGeADvpAABIAABMAADQAAAIAAEkAEdTAEIFAD3BAACuAEHPAD6fAAFyAD8dAAA6AD-rAABGAEGRAEBbAAA8AEDtAAGeAEFpAABIAABMAADQAAEkAEcBAENfAEMNAAA-AABCAEbPAEQdAAA6AESbAAA8AEUrAABGAEaRAEXtAAGeAEZpAABIAABMAADQAAEkAACwAACgAF8ZAFRTAEihAAAOAE6BAElDAAAGAEnPAAAmAEpNAABkAE5bAEsRAABeAE4dAEvtAABgAExFAACuAE3fAE0pAAAyAE2rAAAuAABmAADQAAFAAAHCAFQFAE9PAAAmAFPbAFANAABkAFCRAABeAFOdAFFtAABgAFHDAAAaAFNfAFKpAAAyAFMrAAAuAABmAADQAAFAAAHCAACKAF7hAFUPAAAmAFWNAABkAFoBAFZDAAAqAFdRAFcbAABeAAHCAFndAFmfAFhtAAFcAFjpAAAyAFlrAAAuAABmAADQAAFAAF6FAF5bAFsRAABeAF4dAFvtAABgAFxDAAAaAF3fAF0pAAAyAF2rAAAuAABmAADQAAFAAAHCAAAIAAJCAAAMAHNJAGAXAAAEAHMZAGtTAGEhAAAOAGGLAAAKAGaBAGJDAAAGAGZbAGMNAABkAGYdAGPPAAAmAGRRAABeAGTtAABgAGVpAAAyAGXrAAAuAABmAAC-AABiAGsbAGdNAABkAGrdAGgPAAAmAGiRAABeAGktAABgAGmpAAAyAGqFAGprAAAuAABmAAAeAAC-AABiAHLbAGwLAAAKAHKdAGzPAAAmAG1NAABkAG3RAABeAHJhAHABAG7tAABgAG9pAAAyAG_rAAAuAABmAHCtAABgAHEpAAAyAHIFAHHrAAAuAABmAAAIAACUAAC-AABiAABQAINLAHQZAAAKAIMXAH5hAHUTAAAOAHoBAHXFAADSAHnPAHarAABGAHmNAHdfAAA-AHftAABKAHhbAAA8AHjdAAA6AHlpAABIAABMAAA2AAC0AH4FAH3PAHsfAAFyAHudAAA6AHwbAAA8AHyrAABGAH0pAABIAH2tAAGeAABMAAC0AADsAILTAIKPAIJNAH-fAAA-AIAdAAA6AICbAAA8AIErAABGAIGtAABKAIIpAABIAABMAAA2AAC0AACgAABQAACEAZMDASNlAKqJAJHnAIUXAAAEAIWFAAAAAIchAIZTAAF0AIbBAADmAAAIAIeZAAG6AIgLAACEAI0TAIjBAAAGAIlPAAC0AInbAAIYAIpNAAA2AIzpAIsRAAC2AIufAAIaAIydAIxrAAFwAAE4AAB-AAC6AI2PAAC0AI4bAAIYAJGBAI7NAAA2AJFpAJErAI_RAAC2AJBdAAFwAJDfAAIaAAB-AAEoAAC4AAAIAJZLAJKXAAAEAJMFAAAAAJShAJPTAAF0AJRBAADmAAAIAJUZAAAKAJYTAJXBAAAGAACwAACgAKNZAJcXAAAEAJeFAAAAAJ0TAJhhAAF0AJjBAAAGAJlPAAAmAJzbAJoNAABkAJqRAABeAJspAAKCAJydAJvrAAFwAJxtAAKEAABmAAD-AAEAAJ6hAJ3PAAAmAJ5BAADmAAAIAKMbAJ9PAAAmAJ_NAABkAKBRAABeAKLdAKEpAAKCAKKBAKHrAAFwAKJtAAKEAABmAAAIAAEGAAEIAKXTAKQBAAAGAKSXAAAEAKUFAAAAAKWhAAF0AACwAKphAKaXAAAEAKkPAKdrAAKqAKffAAFyAKhBAADmAKjFAAAAAAAIAKmBAADmAKoFAAAAAAAIAACgANcXAKtFAAAQAL5nAK8hAKxBAAE0AKzTAACUAK1dAAC-AK3NAAJaAK5ZAABQAK7bAABiAACsAK-ZAABQALAdAAC-ALkTALDBAAAGALXLALGbAAA8ALQfALJNAAA-ALLpAABAALNPAAFyALPrAAGEAAKeALSNAAJaALUPAAJYALWrAAGEAAKeALZNAAJaALjpALcbAABiALePAAJYALgRAAJcALifAADAAAB-AADCALmbAABiAL2BAL1pALqfAADAAL0rALtLAAGEALvNAAJaALxPAAJYALzRAAJcAAB-AAEoAAC4AL4NAAJaAACsAMthAL8BAAE0AMSLAL_ZAAAKAMBdAAA6AMDTAACUAMPNAMGfAAA-AMIbAAA8AMKpAAGGAMMrAAGEAMOtAAGCAABMAMRbAAA8AACsAMqZAMVTAACUAMXNAABkAMldAMkbAMbPAAAmAMdRAABeAMfpAACAAMhrAAEcAMjtAAEaAABmAACsAMpbAMoRAABeAACmAACsAMsTAACUAACGANFLAMwZAAAKANETAMzBAAAGANDNAM2fAAA-AM4bAAA8AM6dAAA6AM8pAAGGAM-rAAGEANCPANBtAAGCAABMAADaAADcAACgANbBANITAAAGANaZANZbANYdANNNAABkANPPAAAmANRRAABeANTpAACAANVrAAEcANXtAAEaAABmAAEGAAEIAACgAACKAQALAORFANgnAAAgANiZAAAKAN6TANlBAAAGANpfANoNAAA-AABCAN5PANsdAAA6ANurAAGAAN4RANxbAAA8ANzpAADOAN3NAN2tAAF-AABMAABCAADQAAEkAOQhAN_fAN-NAAA-AABCAOPPAOCrAAGAAOEdAAA6AOORAOHbAAA8AOJpAADOAONNAOMtAAF-AABMAABCAADQAAEkAACgAPJBAOuhAOVTAAAGAOXZAAAKAOZnAACyAOdfAOcNAAA-AABCAOtPAOgdAAA6AOsRAOjbAAA8AOlrAAGsAOrNAOopAAC8AOqtAAGqAABMAABCAADQAAEkAOwTAAAGAOyZAAAKAPInAO3fAO2NAAA-AABCAO5dAAA6APHRAO8bAAA8APGPAPFrAPENAPDpAPCtAABmAAEmAAC4AABCAAEoAAEkAADQAACgAPlhAPkTAPNZAAAKAPPnAAFCAPTfAPSNAAA-AABCAPVdAAA6APjRAPYbAAA8APiPAPhNAPcpAAF6APerAAF4APgtAAF2AABMAABCAAEkAADQAAAIAPnZAAAKAP_nAPqdAAA6AP-TAPvfAPuNAAA-AABCAP9PAP8RAPzbAAA8AP7NAP6pAP5rAP4tAABmAAE2AAE4AAC6AABCAADQAAEkAAAIAACwASMZARBhAQKnAQFBAACiAQHTAACgAQJFAAFQAAAIAQiBAQNTAAAGAQPPAAAmAQhbAQSRAABeAQgdAQVNAABkAQXFAAAeAQffAQapAADEAQcrAAH2AQetAAKSAABmAADQAAFAAAHCARAbAQlRAABeAQ_dAQoPAAAmAQqNAABkAQ0TAQtrAAEoAQzfAQwpAAC4AQytAAEmAABmAADQAQ-FAQ9fAQ4pAAD8AQ6rAAHyAQ8tAAKaAABmAADQAAAIAAFAAAHCARbFAREnAAFQARaTARZdARIBAAAGARKPAAAmARYbARNRAABeARPNAABkARXfARSpAAD8ARUrAAHyARWtAAKaAABmAADQAAHCAAHQAAJCARzBAReTAAAGARynARxdARiNAABkARkPAAAmARwbARnRAABeARvfARupARtrARstAABMAAG-AAG8AAHAAADQAAHCAAHQAAJCASLnAR2NAABkASKTAR5PAAAmAR9RAR8bAABeAAHCASJdASIfASHrASGbASFpASEtAABMAAHSAADCAAHCAAHUAADQAAFAAAAIAACKAAAMAUHJASQXAAAEATKZASvBASshASVnAACiASXLAAAKASZFAAAAASrdAScTAAAGASqbASfPAAAmAShNAABkASjRAABeASlpAADEASnrAAH2ASptAAKSAABmAABiAAC-ASuTAAAGAACUASxFAAAAATJTATIhAS1nAACgATHbAS4LAAAKATGdAS7NAABkAS9PAAAmAS_RAABeATBrAAEoATDpAAC4ATFtAAEmAABmAAC-AABiAAAeAAAIAUGnAT_hATmBATPLAACyATRdAAFUATTbAAIUATlpATWFAAAAATYfAAIWATaTAAAGATkrATdPAAHGATjtATgNAAIcATiRAAIeAAB-AAEaAAEcAACAAT8TATpdAAEGATrbAAEIAT7pATuLAAFCATwfAAEKAT6rAT5tAT0NAAJMAT2PAAJKAT4RAAJOAAB-AAEaAAEcAACAAT-FAAAAAAAIAUFTAUCBAAAGAUEFAAAAAAAeAACUAABQAWpLAVyXAU9BAUkhAUNnAACyAUPZAAAKAURTAAAGAUTFAAAQAUjPAUWfAAFyAUYdAAA6AUabAAA8AUcrAAGsAUepAAC8AUiNAUhtAAGqAABMAAA2AAC0AUmTAAAGAUoZAAAKAUqbAAA8AU8nAU7PAUudAAA6AUwfAAFyAU6rAU5NAU4RAU3pAU2tAABmAAEmAAC4AAKkAAKmAAEoAAKoAACgAU_FAAAQAVXTAVWhAVDnAAFCAVFZAAAKAVVNAVIfAAA-AVKbAAA8AVUPAVNdAAA6AVPpAAF6AVRrAAF4AVTtAAF2AABMAAC0AAA2AAAeAVZZAAAKAVxhAVcdAAA6AVwnAVtNAVgfAAA-AVibAAA8AVsPAVrRAVqpAVprAVotAABmAAI8AAH0AADqAACmAACkAVvbAAA8AACsAADsAAAeAV0ZAAAKAWonAWRhAV4BAACyAV6TAAFCAV8dAAA6AWQFAWBfAWANAAA-AABCAWPPAWEbAAA8AWORAWNpAWMrAWLtAWKNAABmAABCAAEaAAEcAACAAADQAAEkAAAIAWnTAWUdAAA6AWYfAWXNAAA-AABCAWabAAA8AWmPAWlpAWkrAWjtAWiRAWhNAABmAABCAADQAAEaAAEcAACAAAEkAACUAABQAYZXAYYnAX5hAXGBAWvTAAAGAWxFAAAQAWzPAAHGAW1NAAIcAXFpAW4ZAACiAXErAW7RAAIeAW9dAAFUAXDtAXAbAAIUAXCfAAIWAAB-AABcAABYAABaAXcTAXJZAACgAXLNAAJMAXNPAAJKAXbrAXQdAAEGAXapAXTRAAJOAXZtAXWbAAEIAXYfAAEKAAB-AABcAABaAABYAXeFAAAQAXiNAXhZAABkAACGAX0dAXlPAAFYAXzbAXoRAABsAXyrAXxtAXwZAXvfAXupAABMAABaAAIGAACGAABcAABYAACsAX4PAX3fAAFyAACoAACkAX_TAX8BAAAGAX-FAAAQAAAeAYXZAYCNAABkAYEFAAAQAYWBAYHPAAAmAYVrAYUbAYLRAABeAYTtAYSdAYRfAYQpAABMAABaAAH4AAH8AABcAAH6AABYAAAeAADMAACEAZLnAY0hAYzZAYeTAACgAYgBAACiAYydAYjNAABkAYlPAAAmAYxbAYoRAABeAYwfAYvrAYutAYtpAABMAABaAABcAABYAADQAAHCAAHQAAAMAZKTAZJZAZIdAY5NAABkAY7PAAAmAZHbAY-RAABeAZGrAZFtAZEfAZDpAABMAABaAADQAABcAABYAAHCAAHQAAAMAACUAACEAfgJAdHlAZQXAAAEAaunAZTZAAG6AZvTAZWhAAF0AZYLAACEAZcFAZbBAAACAAAqAZePAAC0AZgbAAIYAZuBAZjNAAA2AZtpAZmRAAC2AZofAAIaAZsdAZrrAAFwAAFiAAB-AAFkAAAqAZxLAACEAaZhAaGBAZ1FAAAeAZ3PAAC0AZ5bAAIYAZ7NAAA2AaFpAZ-RAAC2AaAfAAIaAaEdAaDrAAFwAAFiAAB-AAFkAaIPAAC0AaKbAAIYAaYFAaNNAAA2AaXpAaQRAAC2AaSfAAIaAaWdAaVrAAFwAAFoAAB-AAFqAAAIAatrAacPAAC0AaebAAIYAaspAarBAaiNAAA2AakRAAC2AaqFAandAAFwAapfAAIaAAB-AAEEAAAqAAC4AAEoAbgTAaxhAAF0Aa1FAa0BAAACAAAqAbLZAbKbAa5LAAAKAa7PAAAmAa9NAABkAa_RAABeAbJdAbCpAAKCAbIBAbFrAAFwAbHtAAKEAABmAAAqAAEMAAEOAbfBAbebAbPLAAA8AbTPAbSdAAFYAAEMAbVNAABqAbXRAABuAbdpAbcdAbbrAAFwAAFiAAEMAAFkAAEOAAAqAcaZAcTbAbkLAAAKAbmPAAAmAcChAbpNAABkAbrRAABeAb3BAbuFAAAeAbwpAAKCAb2dAbzrAAFwAb1tAAKEAABmAAEMAcBdAb6pAAKCAcAFAb9rAAFwAb_tAAKEAABmAAAIAAD0AcSdAcFNAABkAcHRAABeAcJpAAKCAcRBAcQFAcNrAAFwAcPtAAKEAABmAAEEAAAqAAEGAcZhAcYBAcXFAAAeAAEOAAD2AAEIAdGhAcxBAceFAAAeAcwbAchLAAA8AclPAckdAAFYAAEMAcnNAABqAcpRAABuAcvpAcudActrAAFwAAFiAAEMAAFkAAEOAdFbAc0LAAA8AdEFAc5PAc4dAAFYAAD0Ac7NAABqAc9RAABuAdDpAdCdAdBrAAFwAAFoAAD0AAFqAAAIAAD2AACgAdJXAAAEAeTZAd4TAdlhAdOnAACgAdkbAdRLAAAKAdjdAdiFAdVBAAACAdXNAABkAdZPAAAmAdbRAABeAddrAAEoAdfpAAC4AdhtAAEmAABmAAAaAAC-AABiAd3FAdqdAdpBAAACAAAqAd0bAdtNAABkAdvLAAAKAdxRAABeAdzBAAACAAAqAd2BAAACAAAqAAAaAeSBAeRhAeQFAd9nAAHkAePbAeALAAAKAeCNAABkAeEPAAAmAeGRAABeAeOdAeJpAAKWAeLrAAKUAeNtAAKYAABmAAC-AABiAAAaAACUAACeAffFAfETAfDnAeuhAeZBAAACAebdAAEGAedbAAEIAetpAegLAAFCAeifAAEKAesrAertAemNAAJMAeoPAAJKAeqRAAJOAAB-AAEaAAEcAACAAeydAexBAAACAAAqAe2bAe1BAAACAAAqAfCpAe7fAe6BAAACAAAqAfBrAfAtAe_BAAACAAAqAAEaAAEcAACAAABQAfehAfdBAfcnAfJLAACKAfLbAAJyAfNdAAJwAfbpAfQfAAJ0AfarAfTPAADaAfZtAfWNAADcAfYRAADeAAB-AAEaAAEcAACAAABQAACeAACUAAAaAnILAjhXAhOlAgZnAfmZAAAKAgGTAfphAACUAfrdAAA6AftbAAA8Af7fAfwpAABAAfyNAAA-Af6BAf1FAAAIAf3PAAFyAf5rAAGEAAKcAAAqAgFBAf-FAAAIAgANAAJaAgCPAAJYAgErAAGEAAKcAAAqAgIdAAA6AgKpAAGGAgYBAgXhAgONAAJaAgQbAAA8AgSFAAAeAgUPAAJYAgWrAAGEAAKcAAC4AAFqAgbZAAAKAg1TAgehAACUAgiFAghBAAAIAAAqAg0NAglfAAA-AgnbAAA8AgzPAgqdAAA6AgspAAGGAgyBAgvrAAGEAgxtAAGCAABMAAAqAADgAADiAhNhAhKBAg5FAAAeAhJNAg8fAAA-Ag-bAAA8AhAdAAA6AhCpAAGGAhErAAGEAhIPAhHtAAGCAABMAADgAADiAhMbAAA8AAD2AACgAiknAh7hAhSTAAFCAhkBAhjFAhWZAAAKAhYNAAJ4AhaPAAJ2AhcbAAA8AhepAAG4AhgdAAA6AhirAAG2AAKqAAAaAhmZAAAKAhobAAA8Ah6FAh5PAhsfAAFyAhudAAA6Ah4NAh3RAh2pAh1rAh0tAABmAAFmAAFoAAFqAAKwAAK2AAK4AAAaAh9ZAAAKAiPTAiIfAiBNAAA-AiDPAAFyAiHFAiGBAAAIAAAqAAAaAiOFAiLbAAA8AiNBAAAIAAAqAAAaAijBAiiPAiTbAAA8AiVdAAA6AiXfAAFyAihrAigNAifRAiepAidtAABmAAEmAAC4AAKkAAKmAAEoAAKoAAAqAjgPAinZAAAKAjFTAjENAirfAAA-Ai7hAiubAAA8AiwdAAA6Ai6FAizBAAAIAi1pAAF6Ai3rAAF4Ai5tAAF2AABMAAAaAi9bAAA8AjDFAjAdAAA6AjCBAAAIAAAqAAAaAAA2AjZBAjYhAjXNAjKfAAA-AjWFAjNbAAA8AjPdAAA6AjRpAAG4AjTrAAG2AjVtAAG0AABMAAAaAAA2AACgAjfFAjehAjdbAAA8AAD2AAAqAAAaAAC0AjjZAAAKAmXlAlMFAkZTAkAhAjpnAAFCAjtfAjsNAAA-AABCAjvdAAA6Aj_RAjybAAA8Aj0BAAAeAj-PAj9NAj4pAAF6Aj6rAAF4Aj8tAAF2AABMAABCAAEkAADQAkEfAkDNAAA-AABCAkYBAkHdAAA6AkJbAAA8AkXPAkWRAkVNAkOnAAFsAkQpAAGkAkSrAAGiAkUtAAGgAABMAABCAADQAAEkAAAqAkzhAkefAkdNAAA-AABCAkgBAAAeAkibAAA8AkkdAAA6AkynAkxPAkwRAkvNAkupAktrAkstAABmAAFmAAFoAAFqAABCAADQAAEkAAD0AlLnAk4fAk3NAAA-AABCAk6dAAA6Ak8bAAA8AlKrAlJPAlIRAlHBAlGNAlFpAlEtAABmAAEmAAC4AABCAAAqAADQAAEkAAEoAACgAmAnAlnTAlQhAAFCAlUfAlTNAAA-AABCAlmPAlXdAAA6AlZbAAA8AllBAlkRAljNAlipAlhrAlgtAABmAAFgAAFiAAFkAABCAADQAAAqAAEkAl_BAlsfAlrNAAA-AABCAl-PAlvdAAA6AlxbAAA8Al9hAl8RAl7NAl6pAl5rAl4tAABmAAFgAAFiAAFkAABCAADQAAEEAAEkAAAIAmKhAmFfAmENAAA-AABCAmJPAmIdAAA6AAEMAADgAmWBAmVTAmQfAmPNAAA-AABCAmUPAmTbAAA8AAEOAADgAACgAAAqAnHnAmwTAmbhAAFCAmvPAmedAAA6AmgfAAFyAmuFAmjbAAA8AmtRAmspAmrrAmqtAmpNAABmAABCAAEaAAEcAACAAADQAAAaAAEkAnGBAnFPAm0dAAA6AnEhAm3fAAFyAm5bAAA8AnDpAnCrAnBtAnARAm_NAABmAABCAADQAAEaAAEcAACAAACUAAEkAACeAABQArWXApVlAoknAnNZAABQAntTAnQhAACUAnSdAAC-AncFAnVbAABiAnZfAnYBAAAIAAAqAnbBAAAIAAAqAnspAnfbAABiAnhfAADAAnrrAnkNAAJaAnqBAnnPAAJYAnpRAAJcAAB-AAAqAAHqAAHsAoPBAnwdAAC-AoAhAnzFAAAeAn1NAAJaAn_pAn4bAABiAn6PAAJYAn8RAAJcAn-fAADAAAB-AAHsAoCbAABiAoOrAoNpAoGfAADAAoINAAJaAoKPAAJYAoMRAAJcAAB-AAC4AAEoAojFAoSbAABiAoUdAAC-AoihAoZfAoYpAADAAAFqAohpAocNAAJaAoePAAJYAogRAAJcAAB-AAFqAAAqAACGApUFApFZAosTAophAACUAorBAAAIAAAqApAbAovpAACAAo7dAoyNAABkAo0PAAAmAo2RAABeAo4rAAEcAo6tAAEaAABmAo_hAo-BAAAeAAD0AAEGApEhApDBAAAeAAD2AAEIApLTApIBAAAIApKhAACUAAAqApThApOBAAAeApSbApRpAAFaAAFqAAD2AACgAAFMArVFAqMTAqLnApwhApbZAACgApdNAAJMApfPAAJKAphBAAAIApvrApkdAAEGApupApnRAAJOApttApqbAAEIApsfAAEKAAB-AABcAABaAABYAqANAp7PAp0fAAB2Ap2ZAAAmAp4dAABoAp6BAAAIAAAqAp9bAABqAp_BAAAIAAAqAqEPAqDBAAAIAAAqAqKrAqJtAqIBAAAIAAAqAABcAABYAACEAq8hAqlBAqknAqRZAACwAqTNAAJ4AqVPAAJ2AqjpAqYRAAJ6AqirAqhtAqcbAAEAAqedAAD-AqgfAAECAAB-AABcAABYAABaAACEAq7ZAq6nAqpNAABkAqrPAAAmAq5bAquRAABeAq4rAq3tAq2dAq1fAq0pAABMAABaAAIIAAISAABcAABYAAIKAACEAAJ8ArUZArTnArANAABkArCPAAAmArSbArFRAABeArRrArQtArPBArOdArNfArMpAABMAABaAAH4AAH8AAAqAABcAABYAAH6AACEAADMAAAaAt0lAs9FAsKTAsJZAryhArdnAACgArxbArgRAABeArwdArjPAAAmArlNAABkArnrAAEoArpBAAAeArvfArspAAC4ArutAAEmAABmAADQAAFAAAHCAsIbAr1RAABeAsHBAsGdAr5nAADsAr7PAAAmAr9NAABkAsFfAsApAADqAsCrAAH0AsEtAAI8AABmAADQAAFAAAAqAAHCAAAMAskhAsNBAAAeAsjZAsibAsRRAABeAsTNAABkAshdAsWPAAAmAsgfAsfnAsepAsdrAsctAABMAAHYAAHcAAHaAAI4AADQAAFAAAHCAAAMAs8ZAs7nAs6dAspNAABkAsrPAAAmAs5bAsuRAABeAs4BAs3fAs2pAs1rAs0tAABMAAG-AAG8AAHAAADQAAAqAAHCAAHQAAJCAAAMAtznAtyZAtZTAtChAACgAtENAABkAtGPAAAmAtYrAtLRAtKbAABeAAHCAtXdAtWfAtVBAtUbAtTpAtStAABMAAHoAAHsAAHCAAAqAADQAAFAAAHqAtxBAtcNAABkAtePAAAmAtwrAtjRAtibAABeAAHCAtvdAtufAtthAtsbAtrpAtqtAABMAAHoAAHsAAHCAAEEAADQAAFAAAHqAAAIAAAMAAFMAuonAuPTAuOZAt5hAACgAt7PAAAmAuNFAuMbAt_RAABeAuLdAuCNAABkAuKfAuJrAuItAuHpAABMAABaAABcAABYAADQAAFAAAHCAAAaAAAMAunZAumBAuldAuUNAABkAuWPAAAmAukhAujbAuaRAABeAuirAuhtAugfAufpAABMAABaAADQAABcAABYAAHCAACUAAHQAACeAAAMAACEBO5jBCeXA0PlAuuJAABEAw0ZAvjFAuyDAAAaAu0nAABQAvKTAu3BAAAIAu5hAACUAu7LAAAYAu9rAAEcAvJdAvAPAAFKAvCpAACAAvEtAAFGAvGNAAFOAvIRAAFIAABmAAFUAvMLAAAYAvQhAvPBAAAeAAAGAvidAvTrAAEcAvhbAvWpAACAAvYtAAEaAvgfAvbPAAFKAvdNAAFOAvfRAAFIAABmAAEKAAEIAAEGAvlLAAAYAvnnAABQAwNhAvqTAACUAvsPAAFKAwIdAvvNAAFOAv9BAvyDAAAqAv0rAAEcAv8bAv3pAACAAv5tAAEaAv7RAAFIAABmAAIAAwHbAwApAACAAwCrAAEcAwEtAAEaAwGRAAFIAABmAACsAwMBAwLDAAAqAAFEAACkAwzBAwiTAwRDAACeAwTPAAFKAwhdAwWrAAEcAwgbAwZpAACAAwbtAAEaAwdNAAFOAwfRAAFIAABmAAIAAAFEAwydAwlrAAEcAwxbAwopAACAAwqtAAEaAwsPAAFKAwuNAAFOAwwRAAFIAABmAAEIAAEGAACKAyWnAxnDAw4FAAAaAxQTAw7BAACeAw9dAAC-Aw_LAAAiAxBhAACUAxDPAAAoAxPpAxGbAABiAxOrAxJNAACCAxLRAAB8AxNfAADAAAB-AAHUAADCAxSLAAAiAxmBAxVhAAAqAxXdAAC-AxZPAAAoAxlpAxcbAABiAxkrAxfNAACCAxhRAAB8AxjfAADAAAB-AAEoAAC4AACGAxpLAAAiAyVFAx-TAxtdAAC-AxvhAACUAxxBAAAIAxzPAAAoAx9pAx2bAABiAx4NAACCAx6RAAB8Ax8fAADAAAB-AADEAyAdAAC-AyEhAyDBAAAeAAAGAyUpAyTrAyIPAAAoAyKbAABiAySBAyNNAACCAyPRAAB8AyRfAADAAAB-AAAGAAEoAAC4AAAwAzYhAzLLAyyDAybFAAAaAyddAAGcAyfBAAAqAyhTAACUAyvNAyuPAylfAAGIAynrAABGAyptAABKAyrbAAGKAytpAABIAABMAACkAyxbAAGKAACsAy0dAAGcAy6FAy3BAAAeAy5TAACUAAAGAzKNAy9TAACUAzJPAzAbAAGKAzCfAAGIAzErAABGAzGtAABKAzIpAABIAABMAAGYAAKKAzNTAACUAzTFAzQDAAAaAzSBAAAeAAAGAzXDAzWBAAAqAACGAAAwA0OTAz1DAzwLAzdFAAAaAzfBAACeAzvPAzidAAGcAzkpAABIAzmrAABGAzuNAzpfAAGIAzrtAABKAztbAAGKAABMAADcAADaAzyBAACeAz0FAAAaAACKA0NBA0KLAz5FAAAIAz7dAAGcA0JPAz-bAAGKA0ArAABGA0INA0DfAAGIA0FtAABKA0HpAABIAABMAAKKAAGYA0MFAAAIAAAwAACiAACgA5pJA24nA1ThA0UTAAD6A0aFA0XDAAAAA0ZBAABwAAAGA0cLAAAiA0wZA0fPAAAoA0rBA0iDAAAqA0kdAADuA0mNAABCA0opAAFSA0qrAAE6AAHyA0tdAADuA0vrAAE6AAH0A1CBA0zDAAAqA01PAAAoA03dAADuA1BpA06RAAB8A08bAADwA0-NAACCA1AfAADyAAB-AAD8A1EdAADuA1GPAAAoA1SpA1JbAADwA1RDA1MRAAB8A1ONAACCA1QfAADyAAB-AAAGAADqA1_DA1WFAAAAA1YLAAAiA1oZA1bPAAAoA1nBA1eTAAA4A1gdAADuA1iNAABCA1kpAAFSA1mrAAE6AAHuAAAeA1sTA1rBAAA4AAAeA1udAADuA1-rA1xPAAAoA19pA10bAADwA12RAAB8A18BA15NAACCA17fAADyAAB-AAAeAAC4AAEoA2PZA2CLAAAMA2EPAAAoA2GdAADuA2IrAAE6A2OBA2NFA2MTAAAIAAHuAAHyAAH2A2RdAADuA2xpA2ULAAAiA2qrA2XPAAAoA2ZbAADwA2hBA2cfAADyA2eNAACCA2gRAAB8AAB-A2ptA2kRAAB8A2mNAACCA2ofAADyAAB-AAKSA2wTA2vBA2uFAAAIAAHyAAH2AAEoA23BA22TA21FAAAIAAD8AAC4AADEA4-ZA3pDA28FAAAAA3CTA2_BAAA4A3BhAAD6AAAeA3ELAAAMA3WBA3HhAAAqA3JPAAEkA3VdA3MNAABCA3ORAAFAA3QpAAFSA3SrAAE6A3UtAAE-AABmAAEGA3odA3ZPAAEkA3bpAAFSA3nfA3eRAADQA3gNAABCA3mbA3jrAAE6A3ltAAE-AABmAAJeAAJgAAFeA4DhA3sTAAD6A3wFA3vBAABwAAAGA4CdA3zLAAAMA31PAAEkA33pAAFSA4BBA36NAABCA38RAAFAA3-rAAE6A4AtAAE-AABmAAAGAAE8A43dA4GLAAAMA4mBA4JPAAEkA4XFA4MTAAAIA4ONAABCA4QRAAFAA4SpAAFSA4UrAAE6A4WtAAE-AABmA4ZpAAFSA4lfA4cRAADQA4eNAABCA4kbA4hrAAE6A4jtAAE-AABmAAJGAAJIA4oPAAEkA42bA4rpAAFSA41fA4uRAADQA4wNAABCA4yrAAE6A40tAAE-AABmAAIWAAIUA49BA48FA47TAAAIAAEGAAE8AAFUA5WTA5PDA5ILA5DBAAA4A5FFAAAAA5HhAAD6AAAeA5KBAAA4A5MhAAD6A5OFAAAAAAAeA5RhAAD6A5VBA5UFAAAIAAFQAACiA5ohA5jFA5eLA5bBAABwA5dDAAAAAAAGA5gBAABwA5iDAAAAAAAGA5nBA5mDAAAqAAFQAADsAACgA-BLA5snAAAiA72FA6bDA5wZAAAUA6GhA5zBAAAqA6FPA6ENA53TAAEEA55rAABGA57tAABKA59pAABIA5_bAAGOA6BdAAGQA6DfAAGMAABMAAA2AAC0A6aTA6ZPA6KBAAAIA6MrAABGA6YNA6PtAABKA6RpAABIA6TbAAGOA6VdAAGQA6XfAAGMAABMAAA2AAC0AACgA7HhA6yTA6fZAAAWA6xPA6wNA6jdAACIA6lrAABGA6ntAABKA6pBAAAIA6rpAABIA6tbAACSA6vfAAF8AABMAAA2AAC0A7GBA7FPA62rAABGA7ENA65tAABKA67pAABIA69ZAAJiA6_bAAGwA7BdAAGyA7DfAAGuAABMAAA2AAC0AAAGA7fTA7KBAAAIA7ePA7NrAABGA7PpAABIA7dZA7cdA7bNA7UtAABKA7aRA7ZbA7YfAAB-AAIWAAIUAAC2AAA2AAFUAACiAAC0A71ZA7irAABGA70PA7zdA7mpAABIA7yBA7xNA7qtAABKA7wRA7vbA7ufAAB-AAEKAAEIAAC2AAA2AAAGAAEGAAC0AACgA9SDA8lBA8OTA77hAAAqA8NPA8MNA7_ZAAAcA8BdAACWA8DrAABGA8FtAABKA8HpAABIA8JbAAGoA8LfAAGmAABMAAA2AAC0A8QhAAAqA8kZA8jPA8UrAABGA8idA8XpAABIA8hNA8atAABKA8gRA8fbA8efAAB-AAEKAAEIAAC2AAA2AAEGAAC0AACgA87TA86hA85PA84NA8rrAABGA8ttAABKA8vdAACIA8xpAABIA8zZAAAWA81bAACSA83fAAF8AABMAAA2AAC0AAAeA9RhA9QPA9PNA9ArAABGA9OdA9DpAABIA9NZA9GtAABKA9MRA9LbA9KfAAB-AAJgAAJeAAC2AADqAAFeAAA2AAC0AAAeA-AZA9rhA9WTAAAWA9qBA9pPA9arAABGA9odA9dpAABIA9nNA9gtAABKA9mRA9lbA9kfAAB-AAJIAAJGAAC2AAA2AAE8AAC0AAAGA9_BA9urAABGA9-PA99dA9ypAABIA98NA91tAABKA97bA96fA95RAAB-AAC2AAJIAAJGAAA2AAE8AAC0AAAeAAFQBCdnBAUhA-5TA-eDA-HBAAAqA-JZAACgA-LPAAAoA-NdAAEGA-dpA-QNAACCA-SFAAEEA-crA-btA-WRAAB8A-YbAAEIA-afAAEKAAB-AABcAABYAABaA-2FA-hZAACgA-jPAAAoA-ldAAEGA-1pA-oNAACCA-qBAAAIA-0rA-ztA-uRAAB8A-wbAAEIA-yfAAEKAAB-AABcAABYAABaA-4ZAACgAAAwA_pFA_SDA-9BAAAqA-_PAAAoA_RrA_CZAAFiA_QpA_FNAACCA_PtA_IRAAB8A_KbAAEOA_MdAAEMA_OfAAEQAAB-AABcAABaAABYA_oBA_VPAAAoA_nrA_YZAACwA_mpA_bNAACCA_ltA_eRAAB8A_gbAAEAA_idAAD-A_kfAAECAAB-AABcAABaAABYAAAGA__DA_sBAAAqA_uPAAAoA_wNAACCA_-dA_9tA_8pA_7rA_6ZA_5bA_4fAABMAAIGAACsAACGAABYAABaAABcAACkBATZBASrBADNAACCBAFPAAAoBARBBAQtBAPpBAObBANdBAMfAABMAAH-AAFEAAIAAABaAABcAAAGAABYAAAwBBwTBBFDBAuBBAZPAAAoBAbFAAAIBAdNAACCBAtpBAsrBAhZAAFoBArtBAkRAAB8BAmbAAD2BAodAAD0BAqfAAD4AAB-AABcAABYAABaBBEFBAxPAAAoBBDrBA0ZAAFiBBCpBA3NAACCBBBtBA6RAAB8BA8bAAEOBA-dAAEMBBAfAAEQAAB-AABcAABaAABYAAAeBBbFBBIBAAAIBBKPAAAoBBarBBNNAACCBBZtBBYpBBXZBBWbBBVdBBUfAABMAAIMAAIQAAIOAAESAABaAABcAABYBBvBBBePAAAoBBuZBBtrBBiNAACCBBstBBrpBBqbBBpdBBofAABMAAH-AAFEAAIAAABaAABcAABYAAAwAAAeBCcZBCJFBB2DBB1rAAFiAABYBCIrBB5NAACCBB7PAAAoBCHBBCGtBCFpBCEbBCDdBCCfAABMAAH4AAH8AAH6AABaAABcAAAGAABYBCbBBCarBCNNAACCBCPPAAAoBCZtBCYbBCXdBCWfBCVpAABMAABaAAH4AAH8AAH6AABcAABYAAAeAADMAACEBGaJBChlAABEBElnBDgFBDDBBDATBCnhAABwBCpDAAAABCrZAAHmBCtdAAEUBC_pBCwLAAAiBC-rBCzPAAAoBC1bAAEWBC9tBC4NAACCBC6RAAB8BC8fAAEYAAB-AAEaAAEcAACABDChAABwAACUBDFDAAAABDfhBDeTBDJZAACgBDLdAAEGBDdpBDOLAAAiBDcrBDRPAAAoBDTbAAEIBDbtBDWNAACCBDYRAAB8BDafAAEKAAB-AAEaAAEcAACAAAAGAAE0BEChBD9TBDkZAACgBD8DBDnBAAAqBDpdAAEGBD7pBDsLAAAiBD6rBDvPAAAoBDxbAAEIBD5tBD0NAACCBD2RAAB8BD4fAAEKAAB-AAEaAAEcAACAAAAQBEBBBEADAAAqAAAQAAAIBEkBBEjTBEiDBENZBEILAAAcBEKdAAD0BEMrAAFoAAFWBEPdAAD0BERLAAAiBEhpBEgrBEVPAAAoBEXbAAD2BEftBEaNAACCBEcRAAB8BEefAAD4AAB-AAEaAAEcAACAAAAQAACUAAAeBFfFBFChBEpBAABwBFBZBE-TBE9dBEurAAEoBEwpAAC4BE8bBEzNAACSBE1PAACIBE3LAAAWBE5RAACMBE7tAAEmAABmAABiAAC-BFADAAAAAAAGAABQBFeTBFbBBFaZBFHDAAAABFZdBFKLAACGBFYbBFNNAACsBFPPAACkBFRpAAK0BFTRAACmBFVrAAK8BFXtAAKyAABmAABiAAC-AABQBFdDAAAAAAE0AACUBGZZBGQTBF5hBF4dBF3DBFmBAAAqBForAAEoBF2bBFrNAACSBFtpAAC4BFvPAACIBFxLAAAWBFzRAACMBF1tAAEmAABmAABiAAAQAAC-BGPDBGOBBGNdBF-LAAAcBGANAABWBGCPAACWBGEpAAFqBGMbBGHRAACYBGJrAAFoBGLtAAFmAABmAABiAAC-AAAeAAAQBGYBBGXdBGWDBGVhAAAqAACUAAAQAAC-AAAIAABQBKgLBGdnAAAiBJZlBHehBHNTBGiZAAAWBG4DBGlBAAAqBG3NBG2PBGpdAACIBGrrAABGBGttAABKBGvfAAF8BG1RBGypAABIBG0bAACSAABMAADQAAEkAABCBHMNBHLPBG8dAACIBHKFBG_fAAF8BHBrAABGBHDtAABKBHJRBHGbAACSBHIpAABIAABMAADQAAAQAAEkAABCBHTDBHQBAAAqBHSFAAAaAAAIBHdFBHaPBHXrAABGBHZBAAAeAAAGBHcBAAAeAAAGAAAQBI-TBIPBBH4FBHjZAAJUBHlDAAAaBH3PBHorAABGBH2NBHrtAABKBHtdAAGWBHvfAAGSBH1RBHybAAGUBH0pAABIAABMAADQAABCAAEkBIODBH7ZAAAcBINPBH-dAACWBIArAABGBIMNBIDtAABKBIFfAAGmBILRBIIbAAGoBIKpAABIAABMAADQAABCAAEkAAAQBInFBISDAAAaBImZBIlPBIWrAABGBIkdBIZpAABIBIjNBIctAABKBIiRBIhbBIgfAAB-AAIWAAIUAAIqAAIoAAFUAAImAACiBI9DBI8ZBI7PBIsrAABGBIupAABIBI6RBI5NBIytAABKBI4bBI3dBI2fAAB-AAECAAD-AAEAAADcAADeAADaAACwAAAQBJUBBJTZBJCrAABGBJSdBJFpAABIBJRPBJQNBJJtAABKBJPRBJObBJNfAAB-AAEKAAEIAAJWAAJSAAJQAAEGAACgBJYFBJXDAAAaAAAGAAAIBJxhBJwZBJdTAAAWBJvPBJgrAABGBJudBJjpAABIBJtbBJsfBJrNBJotAABKBJqRAAB-AAC2AAA2AADAAABiAAC-AAC0AABQBKfZBKIBBKHTBJ2DAAAcBKGPBKFdBJ6pAABIBKEbBJ9rAABGBKDfBKCNBKBRAAB-AAC2AAA2AADAAABiAAC-AAC0AACUBKeFBKdPBKcdBKNpAABIBKbDBKaTBKRrAABGBKZbBKYNBKXRBKWfAAB-AADAAAC2AAA2AABiAACUAAE0AAC-AAC0AAAeAABQBNilBLRhBLATBK_ZBKmnAACgBK-dBKtBBKqDAAAqBKsFAAAeAAAQBKvrAAEoBK9bBKyNAACSBK0PAACIBK2RAACMBK8fBK5pAAC4BK7tAAEmAABmAADQAAHCAAHQAAAMBLMFBLDDAAAaBLHPBLGBAAAeAAAGBLLZBLKBAAAeAAAGAAAMBLQDBLPBAAAqAAAIAAAQBMzTBMEBBMDZBLsFBLXDAAAaBLZnAADsBLbPAAJABLrbBLeRAAI-BLqdBLpfBLiNAAJEBLkpAADqBLmrAAH0BLotAAI8AABmAADQAAFAAAHCBMCDBMBdBLwnAAD0BLyNAABWBL0PAACWBL2RAACYBMAfBL_bBL6pAAFqBL8rAAFoBL-tAAFmAABmAAHCAADQAAHQAAAQAAAMBMcFBMHDAAAaBMbnBMaZBMZrBMMPAAAoBMONAACCBMYdBMXfBMWpBMVbBMUtAABMAAHeAAHCAAHiAAHIAAHQAAHgAAAMAAIkBMynBMxDBMwZBMhPAAAoBMvrBMkNAACCBMudBMtfBMspBMrbBMqtAABMAAHSAAHCAADCAAHIAAHQAAHUAAAMAAAQAACKBNhnBNMFBM3DAAAaBNLZBNKrBM7PAAAoBM9NAACCBNJpBNARAAB8BNIdBNHfBNGtBNFbAABMAAHCAAG-AADQAAFAAAHAAAG8AAAMBNgBBNfZBNedBNRPAAAoBNTNAACCBNdfBNcbBNbpBNarBNZtAABMAAG-AAG8AAHAAAHCAAHIAAHQAAAMAAAIAAJCBO4nBOHhBOGZBNnTAACgBNpPAAAoBOFdBNsNAACCBOEpBN5BBNwDAAAqBN4fBN3rBN2tBN1bAABMAAHCAABcAABYAAHIBODFBOCrBOBtBOAfBN_bAABMAAHCAAHIAABcAABYAAAIAABaAAHQAAAMBO3TBOiDBOhZBOOBBONdAAD0AAHQBOgrBORPAAAoBOTNAACCBOftBOepBOXRAAB8BOddBOcfBObbAABMAAHCAADQAAFAAABaAABcAABYAAAMBO2ZBO1BBOmPAAAoBO0dBOzrBOqNAACCBOybBOxfBOwtBOvpAABMAABaAABcAAHIAAHCAABYAAHQAAE0AAAMAACUAACEBY3JBVWlBSRnBQcXBO_ZAABQBPvhBPCTAACUBPaBBPFDAADmBPHFAAAeBPJdAAC-BPZpBPMLAABaBPOPAAC0BPQbAABiBPYtBPTRAAC2BPVNAAA2BPXfAADAAAB-AABgAAAyBPuDBPdLAACEBPfPAAC0BPhdAAC-BPtpBPkbAABiBPstBPnRAAC2BPpNAAA2BPrfAADAAAB-AABgAAAyAAAGBQbTBQGDBPzBAAA4BP1LAACEBP3PAAC0BP5dAAC-BQFpBP8bAABiBQEtBP_RAAC2BQBNAAA2BQDfAADAAAB-AABgAAAyBQIdAAC-BQapBQLbAABiBQZtBQOLAABaBQQPAAC0BQYBBQTfAADABQVNAAA2BQXRAAC2AAB-AAAqAABgAAAyAAAOBRWDBQ7BBQ4TBQhhAADmBQjFAAAABQlZAAHEBQnLAACEBQpdAAIyBQ3tBQsPAAC0BQ2pBQvNAAA2BQxRAAC2BQzbAAI0BQ1fAAI2AAB-AAAyAAFcBQ6hAADmAAAOBQ9FAAAABRVhBRUTBRBZAACgBRDLAACEBRFPAAC0BRHdAAEGBRTpBRStBRLNAAA2BRNRAAC2BRPbAAEIBRRfAAEKAAB-AAFcAAAyAAAIAADSBR2hBRxTBRaZAACgBRwFBRdBAAAeBRfLAACEBRhPAAC0BRjdAAEGBRvpBRutBRnNAAA2BRpRAAC2BRrbAAEIBRtfAAEKAAB-AAFcAAAyAAAQBR1BBR0FAAAeAAAQAAAGBSQBBSPTBSOFBR7ZAADsBR9dAAFeBSNtBSALAACEBSCPAAC0BSMpBSFNAAA2BSHRAAC2BSJbAAJeBSLfAAJgAAB-AAAyAAFcAAAQAAAOAAAqBVVZBTqXBTBhBSWTAACUBSsDBSZLAAAMBSbBAADmBSdPAAEkBSrdBSqbBShpAACABSjRAAFABSlrAAEcBSntAAEaBSpNAABCAABmAAB0AAByBTAdBSvLAAAMBS_BBSyrAAEcBS0pAACABS2tAAFGBS-fBS5PAAEkBS7RAADQBS9NAABCAABmAAB6AAAGAAByBTpdBTELAAAMBToTBTXBBTIDAAA4BTKFAAAIBTMPAAEkBTOpAACABTQrAAEcBTSRAAFABTUtAAFGBTWNAABCAABmBTnDBTaPAAEkBTmbBTdpAACABTfRAAFABThrAAEcBTjtAAEaBTlNAABCAABmAAB0AAAqAAAOAAByBVITBUXhBTuLAADMBUCDBTxBAADmBTzPAAKoBUBbBUAdBT3rAAEoBT5pAAC4BT7NAAKmBT9RAAKkBT_tAAEmAABmAAByAAB0BUWFBUFBAAAeBUHPAAKoBUVbBUUdBULrAAEoBUNpAAC4BUPNAAKmBURRAAKkBUTtAAEmAABmAAByAAB0AAAQBVDBBUuDBUbFAAAABUdLAAAcBUtdBUgNAABWBUiPAACWBUkpAAKuBUsbBUnRAACYBUprAAK6BUrtAAKsAABmAAB0AAByBVCFBVBdBUyLAACGBU0PAACkBVAbBU3NAACsBU5pAADqBU7RAACmBU9rAAH0BU_tAAI8AABmAAB0AAByAAAQBVHDBVGFAAAAAADSAAAqBVUhBVPDBVMBAADmBVOFAAAAAAAIBVTBBVSFAAAeAAAQAAAGAAAOAAAsBY2XBXRZBW6hBWNBBV0DBVdnAAHwBVfLAAAMBVhFAAAABVjTAAA4BVlPAAEkBVzdBVoRAAFABVqpAAFuBVybBVtNAABCBVvrAAEyBVxtAAEwAABmAAB0AAByBWMFBV3nAACwBV5TAAAIBV7LAAAMBV9PAAEkBWLdBWARAAFABWCpAAC6BWKbBWFNAABCBWHrAAE4BWJtAAE2AABmAAB0AAByAAAaBW1TBWQnAACgBWSLAAAMBW0dBWVrAAEoBWlDBWYFAAAABWaPAAEkBWcRAAFABWepAAC4BWgNAABCBWkbBWjtAAEmAABmAAB0BWzbBWopAAC4BWyfBWrPAAEkBWtRAADQBWvNAABCBWxtAAEmAABmAAB6AAB0AAByBW5FBW4DAAAAAAAGAACuBXCDBW9FAAAABXBTBXABAAA4AAAeAAAOBXQBBXJdBXIFBXHTAAAIAAAOAAAaBXPnBXOFBXNTAAAIAAAOAAAaAAByAAAqBY1nBYohBYDBBXsDBXXTAAA4BXZFAAAABXbLAACyBXdPAAHGBXfdAAIsBXrpBXqtBXjRAAIeBXlNAAIcBXnbAAIuBXpfAAIwAAB-AAFcAAAyBYCFBXvTAAAIBXxLAACKBXzPAADaBX1dAAD-BYBpBYAtBX5RAADeBX7NAADcBX9bAAEABX_fAAECAAB-AAFcAAAyAAAaBYjTBYGLAAJCBYIdAAEGBYipBYhtBYMfAAEKBYWDBYPNAAJSBYRPAAJQBYTRAAJWBYVbAAEIAAB-BYgFBYZNAAJSBYbPAAJQBYdRAAJWBYfbAAEIAAB-AAAaAAFcAAAyBYnDBYmFAAAAAACuAAAGBY0TBYvDBYsBAAA4BYuFAAAAAAAeBYzBBYyFAAAIAAAaAAAqAAAOAAAsAAASBknlBecXBbpnBY8ZAABQBawDBZZFBZEBBZBTAAAIBZDhAAAeAAAOBZGLAAAgBZIdAAC-BZYpBZLbAABiBZXtBZWrBZPPAAHWBZRfAADABZTNAAJqBZVRAAJsAAB-AAAuAABgAAAyBaFhBZwBBZdTAACUBZvpBZgLAACyBZibAABiBZkdAAC-BZutBZnPAAHGBZpNAAIcBZrRAAIeBZtfAADAAAB-AABgAAAyBZyTAACUBZ0dAAC-BZ2bAABiBaEtBaDNBaCpBaBLBaAPBZ_RBZ-rAABmAAAuAACmAACkAACGAAAyAACsAABgBabBBaaTBaJdAAC-BaLbAABiBaZtBaYpBaPLAAKMBaRNAAJmBaTPAAJkBaVRAAJoBaXfAADAAAB-AAAyAABgAAAOBavTBaebAABiBautBahdAAC-BatLBasPBarpBaqNBapRBaorAABmAAAuAAKOAAKIAAAyAAKGAAJuAABgAAAOBa8FBa3TBa0BAAAIBa2hAACUAAAqBa7hBa6BAAAeAAAGAAAOBbUhBa_TAACUBbTLBbSBBbDbAABiBbRtBbGdAAC-BbQPBbPpBbONBbNRBbMrAABmAAAuAAKQAAKKAAAyAAGYAABgAAAGAAAwBboBBbnLBbmrBbZdAAC-BbbbAABiBbltBbkpBbjNBbiPBbhRAABmAAKQAAGYAAKKAAAyAABgAAAuAAAwAAAqBebZBckFBcZDBcChBbvBAAAeBbxLAAAUBbzrAAEcBcBbBb2pAACABb4tAAEaBcAdBb7NAAEgBb9PAAAkBb_RAAEeAABmAAByAAB0BcYTBcFLAAAUBcXdBcIBAAAIBcKrAAEcBcWbBcNpAACABcPtAAEaBcRNAAEgBcTPAAAkBcVRAAEeAABmAAB0AAByAAAOBcfhBccTAACUBceBAAAeAAAGBcjBBciTAAAIAAAOAAAqBeADBdRBBc8hBcpTAACUBc7bBcspAACABc6dBcvrAAEcBcxtAAEaBczLAADoBc1NAAEuBc3PAAEsBc5RAAEqAABmAAByAAB0BdQTBdPdBdObBdBpAACABdDtAAEaBdFLAAAcBdHrAAEcBdJNAABWBdLPAACWBdNRAACYAABmAAB0AAByAAAOBdpTBdUhAACUBdWpAACABdoLBdndBdarAAEcBdmPBdlbBdetAAEaBdkNBdjRBdifAAB-AAB6AADeAADcAAB0AADaAAByAACKBd_hBd-dBd9bBdupAACABdwrAAEcBdytAAEaBd8LBd7NBd6PBd5RBd4fAAB-AAB6AADYAADUAADWAAEiAAB0AAByAAAOBeWBBeVLBeUdBeFrAAEcBeHpAACABeTPBeSbBeLtAAEaBeRfBeQNBePRAAB-AADkAADiAAB6AAB0AADgAAByAAFMBeaTBeZhAACUAAAqAAAGAAAsBhknBgHFBfKDBehLAAAgBfJZBe2TBelBAADsBenhAACgBepPAAHWBe1dBe0fBezpBeybBexrBewtAABMAAHKAAHMAAHCAAHOAAHIAAHQBfIhBe5PAAHWBfHdBfGpBe9BAAAeBfFfBfEbBfDrBfCtAABMAAHKAAHMAAHCAAHIAAHOAAHQAAAOAAAMBfcZBfRTBfOhAACgBfQBAADsAAAqBfXLBfWhBfVBAAAeAAAGAAAOBfbhBfaBAAAeAAAGAAAOBgCTBgBLBfwBBfhdAAFeBfvtBfupBflfAAJgBftPBfsRBfrNBfqrAABmAAAuAABCAADQAAEkAAAyAAFcBgAhBfzdAAEGBf_tBf-PBf9RBf8pBf7NBf6rAABmAAAuAABCAAAyAAFAAAEkAAFcAAAqAAAMBgGhBgFBAAAeAAAGAAAOBhjDBg0hBgfBBgMLAACyBgeZBgPTAACgBgRPAAHGBgddBgcfBgbpBgabBgZrBgYtAABMAAHKAAHMAAHCAAHOAAHIAAHQAAAMBgzTBgiZAACgBgyLBgldAAEGBgxtBgwPBgvRBgupBgtNBgsrAABmAAAuAABCAAAyAAFAAAEkAAFcAAAMAAAIBhMZBhLBBhKTBg5LAAAcBhJdBg8NAABWBg-PAACWBhIfBhHbBhGpBhFrBhEtAABMAAHKAAHMAAHOAAHCAAHIAAHQAAAOAADSBhiBBhhTBhgLBhfNBhUdBhTPAACWAAEkBhePBhdRBhctBhbpBharAABmAAAuAAAyAAFcAAFAAAEkAABCAAAMAAAOAADSAAAQBjcFBjbZBiihBiPLBhqBAAAeBh8DBh7PBhurAAGABhwpAADOBh6RBh5NBh4dBh3bBh2fAAB-AAB6AAB0AAByAADIAADKAADGBiOTBiNdBiMPBiBpAAC4BiDrAAEoBiLRBiKbBiJNBiIfAAB-AAB6AADIAAB0AADKAADGAAByAAAGBihdBiUTBiTrAAEoAAHMBiWBAAAeBigDBifPBiebBidpBicrAAKgAAHMAAHOAAB0AADGAAAGAAByBjaTBi7BBi6dBirDBioLAAAcBiqPAACWAADGBitpAADqBi5LBi4PBi3RBi2bBi1NBi0fAAB-AAB6AADIAAB0AADKAADGAAHOAAByBjZDBjOLBjNPBjMdBjBpAADOBjDrAAGABjLNBjKRBjJbBjIfAAB-AAB6AAB0AADKAADIAAByAADGBjYdBjXPBjWbBjVpBjUrAAKgAAHMAAHOAAB0AADGAAByAAAqAAAOAAAsBkmDBkZhBkYZBj5TBj4dBjnBBjkLAAAcBjmPAACWAADGBjppAAC4BjrrAAEoBj3LBj2PBj1RBj0bBjzNBjyfAAB-AAB6AADIAAB0AADKAADGAAHMAAByBkXBBkMLBkLPBkKdBj_pAAC8BkBrAAGsBkJNBkIRBkHbBkGfAAB-AAB6AAB0AADKAADIAAByAADGBkWdBkVPBkUbBkTpBkSrAAKiAAHMAAHOAAB0AADGAAByAAAIAAAsBklBBkkTBkjZBkidBkfLAAAcBkhNAABWAADIAAByAAAsAAAOAADSAAAQBqPXBoAZBmTFBlkLBktDAAAUBk5nBk0hBkxTAACgBkzBAACwAAAGBk4BBk3TAAAIAAAOAAAqBlfhBlOTBlNPBk-pAAC4BlMdBlBrAAEoBlLbBlEBAAAIBlKNBlJRBlIfAAB-AAB6AAC2AAA2AAB0AAByAAC0BleBBldPBlSpAAC6BlcbBlbdBlaNBlZRBlYfAAB-AAB6AAC2AAA2AAByAAB0AAC0AAAGBljBBliTAAAIAAAOAAAqBmSnBl7hBloBAACwBlqTAACgBl6DBltPAAAkBl5rBl4tBl3bBl2fBl1dBl0pAABMAABaAABOAAIEAABSAAICAABYAAAGBmRTBmODBl_NAAEgBmBPAAAkBmNtBmMfBmLrBmKbBmJdBmIpAABMAABaAABOAABSAABYAABUAABcBmQBAAAIAAAqAAAOAACEBnPnBmkLBmdTBmYhAACgBmcDBmbBAAAcAAAeAAAaBmjBBmiDBmhhAACyAAAOAAAaAACuBnODBm5hBmoTAACgBm4BBmrPAAHGBm3rBm2tBm1fBm0pBmzbBmydAABMAABOAABSAABaAAIEAAICAABYAACuBnNBBnMTBnLdBm-NAABWBnAPAACWBnKfBnJrBnItBnHbBnGpAABMAABaAABSAABcAABYAABUAABOAAAOAAAeAAAaBn_DBnoBBnnLBnUTAAAcBnmhBnlPBnYpAAC8BnarAAGsBnkNBnjdBniRBnhbBngfAAB-AAB6AAB0AAC2AAByAAA2AAC0AAAOAACEBn-TBn9hBn8LBn7PBn6dBnvpAAC4BnxrAAEoBn5bBn4NBn3RBn2fAAB-AAB6AAC2AAA2AAB0AAByAAC0AACEAAAeAACuAAAaBqOLBqNnBpcDBothBoGBAACyBoaTBoJbAAEIBoZtBoYrBoNdAAEGBoXpBoQfAAEKBoWNBoVPBoURAABmAAKAAAIEAAJ-AAAyAAAuAABgBosFBorNBoebAAGOBoqtBoprBoifAAGMBooPBonRBompAABmAAAyAAKAAAIEAAAuAABgAAJ-AACuBpbTBpIBBpHNBo4dBozFAAAIBo1PAACWBo3fAACaAAIEBo6bAAGoBpGtBo9fAAGmBpFPBpERBpDpBpCrAABmAAAuAAAyAAKAAAIEAABgAAJ-BpaFBpZNBpMbAAGOBpYtBpXrBpQfAAGMBpWPBpVRBpUpAABmAAAyAAKAAAIEAAAuAABgAAJ-AAAeAAAOBqMFBp1TBpyhBphbAAEIBpxtBpwrBpldAAEGBpvpBpofAAEKBpuNBptPBpsRAABmAAKAAAIEAAJ-AAAyAAAuAABgBp0BAAAIAAAqBqLhBqKBBqHtBqGpBqFrBp8bAAEABp-fAAECBqENBqDPBqCRAABmAAKAAAIEAAJ-AAAuAAAyBqJbAAEAAABgAAAGAAAOAAAaAAAsAAI6AAASCl4VCFpjB7sJBv9lBqWXAAASBsmZBqZLAAI6BqbnAAAsBrNDBqeFAAAaBq2TBqhhAAAOBqjBAAAGBqntBqmbAABgAAEABqppAAAyBqrrAAAuBq1bBq0fBqvNAAJ-BqxPAAIEBqzRAAKAAABmAAECAAEABq6hBq5BAAAqAAAIBrMbBq9tAABgBq_rAAAuBrLdBrCpAAAyBrKfBrFNAAJ-BrHPAAIEBrJRAAKAAABmAAEKAAEGAAEIBr9hBrQTAAAOBrkBBrTFAAAeBrVNAAJ-BrjbBrYtAABgBrarAAAuBrifBrdPAAIEBrfRAAKABrhpAAAyAABmAAGMAAGOBrmNAAJ-Br2dBr1bBrqtAABgBr0fBrtPAAIEBrvRAAKABrxpAAAyBrzrAAAuAABmAAGmAAGoBr8FBr7PBr6fAAIEAACaAACWAAAIBslBBsSTBsBFAACuBsDNAAJ-BsRbBsGtAABgBsIrAAAuBsQfBsLPAAIEBsNRAAKABsPpAAAyAABmAAGMAAGOBskbBsVtAABgBsXrAAAuBsjdBsapAAAyBsifBsdNAAJ-BsfPAAIEBshRAAKAAABmAAEKAAEGAAEIAACyBuUFBtZnBsqDAAAaBtCBBstTAACuBsvhAAAeBsxLAACEBszPAAC0Bs1dAAByBtBpBtArBs5bAAB0Bs7NAAA2Bs9RAAC2Bs_fAAB6AAB-AAEoAAC4BtELAACEBtYTBtHhAAAOBtJPAAC0BtXpBtWrBtNNAAA2BtPdAAByBtRRAAC2BtTbAAB0BtVfAAB6AAB-AAGsAAC8AAAcBuFLBtcDAAAaBtyhBtfBAAAeBthTAAAOBtjdAABOBtxNBtwPBtnfAABUBtprAABYBtrtAABcBttbAABSBtvpAABaAABMAACWAABWBuETBt1BAACuBuDPBt4rAABYBt6tAAICBt8fAAIEBt-pAABaBuAbAABSBuCdAABOAABMAAHGAACgBuNTBuIBAACuBuKDAAAaBuMhAAAOAACyBuThBuQDAAAaBuSBAAAeAAAcAACgBvELBuXnAACEBuvhBuaTAAAOBueDBudBAAAqAAAIBuuNButPBuitAABcBukfAABUBumrAABYBuobAABSBuqdAABOBuspAABaAABMAAAkAAEgBvDBBvCTBuzDAAAGBvBPBu2rAABYBu4tAAICBu6bAABSBu8fAAIEBu-dAABOBvApAABaAABMAAAkAACgAACwBv8DBvxnBvMhBvJBAAAqBvLTAAAOAAAIBveTBvPBAAAGBvRPAAC0BvdpBvUbAAB0BvWdAAByBvYNAAA2BvaRAAC2BvcfAAB6AAB-AAC6BvgPAAC0BvwpBvjdAAByBvvrBvmbAAB0BvuBBvpNAAA2BvrRAAC2BvtfAAB6AAB-AAAIAAEoAAC4Bv3hBv0BAAAqBv2TAAAOAAAIBv7TBv6BAAAGAACwAACgAAAUB2JXBzCnBxLFBwCDAAAQBwQhBwFBAADSBwHTAAAOBwJZAAAsBwLdAAByBwPLBwONAADIAABWAAAcBwSZAAAsBwyTBwVBAAAIBwhLBwYdAAByBwaPAADGBwcbAAB0BwepAAHOBwgrAAHMAAKiBwjPAADGBwldAAByBwxpBwwrBwpNAADIBwrRAADKBwtbAAB0BwvfAAB6AAB-AAGsAAC8Bw0dAAByBxGBBxFpBxErBw5LAAHMBw7PAADGBw9RAADKBw_bAAB0BxBNAADIBxDfAAB6AAB-AAEoAAC4BxKLBxJPAADGAACWAAAcBxNZAAAsByHhBxQTAAAOBxwBBxTDAAAqBxfLBxWdAAByBxYPAADGBxabAAB0BxcpAAHOBxerAAHMAAKgBxhPAADGBxjdAAByBxvpBxurBxnNAADIBxpRAADKBxrbAAB0BxtfAAB6AAB-AAGAAADOBxydAAByByCDByBpBx2LAAHOBx4PAADGBx6RAADKBx8bAAB0Bx-NAADIByAfAAB6AAB-AADqByGLByFPAADGAACWAAAcBybLByKdAAByByYTByXBByODAAAGByQPAADGBySbAAB0ByUpAAHOByWrAAHMAAKgAAAeByarAAHMAAEoBzBBBywDByfTAAAGByhdAAByByjPAADGByvpByurBynRAADKBypbAAB0ByrNAADIBytfAAB6AAB-AAEoAAC4ByyPAADGBzArBy_pBy2RAADKBy4NAADIBy6dAAByBy8bAAB0By-fAAB6AAB-AADOAAGAAAAeB0gFBzFDAAAQBz1hBzeZBzJBAADSBzLTAAAOBzNLAAAMBzPNAABCBzbdBzSPAAEkBzURAAFABzWtAAFcBzYpAAAyBzarAAAuAABmBzdPAAEkAACWBzgBAADSBziTAAAOBz0LBzldAAHQBzzNBzyPBzpfAAHIBzrbAAHCBztpAAHOBzvrAAHMBzxtAAHKAABMAACWAABWAAAcB0LBBz4TAAAIB0KZBz7LAAAMB0JdBz-tAAFcB0APAAEkB0CRAAFAB0EpAAAyB0GNAABCB0IrAAAuAABmAAEGAACgB0fLB0OZAAAMB0eTB0dPB0SdAAHQB0UfAAHIB0WpAAHOB0YbAAHCB0arAAHMB0ctAAHKAABMAAHGAACgAACyB1eDB1NZB0oTB0lhAAAOB0nBAAAGAAAeB0qLAAAMB08BB0thAAAqB07dB0wtAAFcB0yPAAEkB00RAAFAB02pAAAyB04NAABCB06rAAAuAABmAAEGB1MdB0_tAAFcB1BpAAAyB1LfB1EPAAEkB1GRAADQB1INAABCB1KrAAAuAABmAAJgAAFeB1ZTB1ULB1RhAAAOB1TBAAAGAAAeB1WhAAAOB1YBAAAGAAAeB1dhB1cBAAAqAADsAACgB2ILB1hZAAAMB11TB1khAAAOB10PB1ndAAHQB1ppAAHOB1zBB1sfAAHIB1ubAAHCB1wrAAHMB1ytAAHKAABMAAAeAAHWB2HBB2GhB2FPB16dAAHQB18fAAHIB1-pAAHOB2AbAAHCB2CrAAHMB2EtAAHKAABMAAHWAACgAADsAAAgB49nB2MZAAAsB4EFB2pDB2UBB2RTAAAGB2ThAAAqAACUB2WLAAFMB2YdAAByB2orB2npB2cPAADgB2ebAAB0B2mtB2hfAAB6B2jNAADiB2lRAADkAAB-AAEaAACAAAEcB3ZBB3CTB2thAAAOB2vdAAByB2xbAAB0B3BpB3ArB2_tB22LAAEiB24NAADWB26PAADUB28RAADYB2-fAAB6AAB-AAEaAAEcAACAB3YhB3XpB3GLAACKB3IdAAByB3WrB3LPAADaB3NbAAB0B3VtB3QNAADcB3SRAADeB3UfAAB6AAB-AAEaAAEcAACAAACUB3vhB3cTAAAOB3edAAByB3gbAAB0B3upB3ttB3sLB3rrB3qNB3pPB3oRAABmAACYAACWAABWAAEcAAAcAAEaAACAB4DTB3ybAAB0B4CpB31dAAByB4BrB4AtB3_LB3-NB39PB38RAABmAAEqAAEsAAEuAADoAAEaAAEcAACAAACUB4QDB4LhB4IBAAAqB4KTAAAOAAAIB4PTB4OBAAAGAAAeAACUB4ohB4TTAAAOB4nLB4WdAAByB4mBB4lrB4abAAB0B4kpB4jtB4iNB4hPB4gRAABmAAEeAAAkAAEgAAEaAACAAAEcAAAIAAAUB48BB47LB46rB4tbAAB0B45pB44tB4xdAAByB43NB42PB41RAABmAAEeAAAkAAEgAAEaAACAAAEcAAAUAAAeB7rZB54DB5tFB5WhB5DBAAAqB5FLAAAwB5HrAAAuB5VdB5UbB5LtAABgB5NpAAAyB5PNAAKKB5RPAAGYB5TRAAKQAABmAABiAAC-B5sTB5ZLAAAwB5bBAAAGB5rbB5etAABgB5qdB5hPAAGYB5jpAAAyB5lNAAKKB5nRAAKQB5prAAAuAABmAAC-AABiAACUB5zTB5whAAAOB5yBAAAGAAAeB53BB52hAAAqAACUAAAIB7QFB6lhB6QBB59TAAAOB6PbB6AtAABgB6OdB6DLAAJuB6FPAAKGB6HpAAAyB6JNAAKIB6LRAAKOB6NrAAAuAABmAAC-AABiB6STAAAOB6kdB6jbB6WtAABgB6YpAAAyB6iLB6hNB6gPB6fRB6efAAB-AADAAAJoAAJkAAJmAAKMAABiAAC-B67BB66TB65dB64bB6rtAABgB6tNAACsB6vpAAAyB6xLAACGB6zPAACkB61RAACmB63rAAAuAABmAABiAAC-AACUB7PTB6-pAAAyB7OLB7NbB7MdB7DtAABgB7LPB7KNB7JRB7IfAAB-AADAAAIeAAIcAAHGAAC-AABiAACyAACUB7mBB7lLB7kdB7VpAAAyB7jbB7YtAABgB7arAAAuB7iPB7hfB7gNB7fRAAB-AAJsAAJqAADAAAHWAABiAAC-AAAgB7qTB7phAAAOAAAeAAAIAABQB_OlB7vXAAASB9VZB7ynAAAsB8AhB71TAAAOB77DB74BAAAqB76FAAAaAAAIB7_BB7-FAAAeAAAAAAA4B8mBB8HTB8EDAAAGB8GFAACuAAAAB8lLB8kdB8LpAAAyB8NtAAFcB8jfB8aDB8RFAAAaB8ZNB8YPB8XRB8WbAAB-AAEIAAJWAAJQAAJSB8iNB8hPB8gRB8fbAAB-AAEIAAJWAAJQAAJSAAEKAAEGAAJCB8-DB8pFAAAaB89TB88LB87PB86dB8vpAAAyB8xtAAFcB85RB84NB83bB82fAAB-AAECAAEAAADcAADeAAD-AADaAACKAAAIB9UTB9TFB9SLB9RPB9QdB9FpAAAyB9HtAAFcB9PRB9ONB9NbB9MfAAB-AAIwAAIuAAIcAAIeAAIsAAHGAACyAAAAAAA4B9thB9mDB9ZBAAAqB9hdB9cnAAByB9eFAAAaB9gTAAAOAAAIB9jFAAAaB9lTAAAOAAAIB9sFB9pTAAAOB9rBAAAeAAA4AAAAB-bBB90TB9xFAACuB9zDAAAGAAAAB-anB-ZLB94dAAByB-YrB-JDB98bAAB0B-IpB9_fAAB6B-HPB-GRB-FNB-EtAABmAAEmAABCAADQAAEkAAC4B-XFB-WPB-VRB-UpB-TNB-QbAAB0B-StAABmAAEmAABCAAC4AAFAAAEkAAAAAAEoAAAMAACgB-1DB-eFAAAaB-0nB-zTB-yLB-xPB-kdAAByB-wRB-vpB-obAAB0B-uNB-trB-stAABmAAE2AAE4AABCAAC6AAFAAAEkAAAMAAAIAACwB_NnB_MLB_LFB_KTB_JPB-8dAAByB_IRB_HpB_AbAAB0B_GNB_FrB_EtAABmAAEwAAEyAABCAAFuAAFAAAEkAAA4AAAAAAAMAAHwCCUnB_RZAAAsCA9XB_gTB_VhAAAOB_bDB_YBAAAGB_aFAAAQAAAeB_fBB_eFAAAIAAAAAADmCAShB_nBB_kDAAAqB_mFAADSAAAAB_9DB_qFAAAQB_sdAAByB_8LB_7PB_wbAAB0B_6NB_5pB_4RB_3rB_2tAABmAAI8AAH0AACmAADqAACsAACkAACGCARFCAQLCABdAAByCAPNCAOPCANpCAGbAAB0CAMRCALrCAKtAABmAAKsAAK6AACYAAKuAACWAABWAAAcAAAACA8LCApDCAWFAAAQCAoBCAnPCAabAAB0CAcdAAByCAmrCAlpCAkNCAjRCAitAABmAAEmAAKkAAKmAAC4AAEoAAKoAAAeCA7BCA6PCAtbAAB0CAvdAAByCA5rCA4pCA3NCA2RCA1tAABmAAEmAAKkAAKmAAC4AAEoAAKoAADmAADMCBnhCBAdAAByCBmLCBDTAAAOCBVBCBGDAAAqCBUPCBJbAAB0CBTpCBSRCBRrCBQtCBPNAABmAABCAAEaAAEcAAFAAACAAAEkCBlDCBkFCBjPCBipCBhrCBgRCBftCBeNAABmAABCAAFGAAFAAAEcAACAAAEkAAAIAAA4AAAMCCTTCB-DCBrdAAByCB9LCBuBAAAGCB8rCB7pCB6tCBzfAAB6CB5PCB4RCB3NAABmAABCAADQAAEkAAFGAACAAAEcAAAMCCSLCCRBCCQPCCDdAAByCCFbAAB0CCPpCCORCCNrCCMtCCLNAABmAABCAAEaAAEcAAFAAACAAAEkAADmAAAMAACUCEKXCDRDCCyhCCZBAAAqCCbTAAAOCCdFAAAQCCxZCCwdCChtAAFcCCvLCCuPCClpAAAyCCtNCCsRCCrbCCqfAAB-AAJgAAJeAAC2AAA2AAC0AACEAAFeAADsCC4TCC1BAAAGCC3FAAAQAAAeCDQZCC7FAAAQCDPBCDOLCDNPCDMdCDBpAAAyCDDtAAFcCDLNCDKRCDJbCDIfAAB-AAEKAAEIAAC2AAA2AAEGAAC0AACEAAAeAACgCDtBCDsFCDVhAADSCDXTAAAICDrZCDqLCDpPCDodCDdpAAAyCDftAAFcCDnNCDmRCDlbCDkfAAB-AAEKAAEIAAC2AAA2AAEGAAC0AACEAACgAAAACDxTCDwhAAAOAADmCEJhCEIFCEHZCEGLCEFdCD4tAAFcCEEPCD7pAAAyCEDNCECRCEBbCEAfAAB-AAI2AAI0AAC2AAA2AAC0AAIyAACEAAHEAAAAAADmCFoZCE5hCEOTAAAOCEkDCEjdCESpAAAyCEibCEVtAABgCEhLCEgPCEZBAAAqCEffCEeNCEdRAAB-AAC2AAA2AADAAAC0AABaAABiAAC-CE4BCE3LCE2PCE1dCEqpAAAyCE0bCEttAABgCEzRCEyNCExfAAB-AADAAAA2AAC2AABiAAC-AAC0AACEAAA4CFnTCFQBCE9DAAAGCFPLCFOPCFNdCFCpAAAyCFMbCFFtAABgCFLRCFKNCFJfAAB-AADAAAA2AAC2AABiAAC-AAC0AACECFmDCFlFCFkdCFVpAAAyCFjLCFiPCFhbCFatAABgCFgRCFfNCFefAAB-AADAAAA2AAC2AABiAAC0AABaAAC-AAAeAADmAACUAABQCSFXCOKJCKFLCHElCFvnAACECGhhCFyTAACUCGIDCF1ZAAAMCF3BAAE0CGHPCF6dAAHQCF8rAABYCGGNCF_bAAHCCGBfAAHICGDtAABcCGFpAABaAABMAACCAAAoCGKZAAAMCGeBCGNrAABYCGdPCGcNCGRtAABcCGTpAABaCGbRCGWdAAFACGYfAADQCGabAAHCAABMAAB8AACCAAAoCGgdAAHQAAD0CGjZAAAMCHDTCHCPCGndAAHQCHBNCGqpAABaCG2BCGtFAAAICGvrAABYCGxtAABcCGzfAAHICG1bAAHCAABMCHADCG5fAAHICG7rAABYCG9tAABcCG_bAAHCAABMAAAqAACCAAAoAACgCJWhCH1TCHInAAJCCHeFCHLBAAAICHNZAAAMCHPdAAHQCHdPCHcNCHTfAAHICHVbAAHCCHXpAAHACHZrAAG8CHbtAAG-AABMAACCAAAoCH0DCHhZAAAMCHjrAAG8CHzPCHyNCHnpAAHACHxRCHqdAAFACHsfAADQCHutAAG-CHwbAAHCAABMAAB8AACCAAAoAAAaCIlBCIOFCH5nAACKCH7DAAAQCH9ZAAAMCINPCIArAAHUCIMNCIDdAAHQCIFfAAHICIHpAADCCIJbAAHCCILtAAHSAABMAACCAAAoCIkDCIRnAAIkCITZAAAMCIVrAAHgCIjPCIiNCIZdAAHQCIbfAAHICIdpAAHiCIfbAAHCCIhtAAHeAABMAACCAAAoAAAaCInZAAAMCI_FCIqDAAAQCIsdAAHQCI-nCI9NCI8PCI7RCIyfAADQCI0bAAHCCI6pCI5rCI4tAABmAAFmAAFoAAFqAACYAACWAABWAAD0CJVDCJUnCJTPCJEbAAHCCJSRCJHdAAFACJJfAADQCJRNCJQpCJPrCJOtAABmAAI8AAH0AADqAAJEAAI-AAJAAADsAAAaCJoTCJdFCJaDAAAQCJcBAAAIAAAqCJnDCJkPCJhZAAAMCJjBAAAGAAAeCJmBAAAGAAAeAAAaCJqZAAAMCKEnCJtdAAHQCJ_BCJ-rCJxbAAHCCJ9NCJ8PCJ7RCJ2fAADQCJ6pCJ5tAABmAAEmAAC4AACMAACIAACSAAEoCKDDCKCFAAAQAAAeAAAqAACgCOJnCLOlCK3hCKKZAABQCKiBCKNFAAAeCKPPAAC0CKRdAAC-CKhpCKUDAAE0CKWTAACUCKgrCKZbAABiCKbNAAA2CKdRAAC2CKffAADAAAB-AABGAABICKkTAACUCK2DCKnPAAC0CKpdAAC-CK1pCKsbAABiCK0rCKvfAADACKxNAAA2CKzRAAC2AAB-AABGAABIAAAcCK5ZAABQCLNTCK8PAAC0CLMrCK_dAAC-CLLpCLCbAABiCLEfAADACLGNAAA2CLKtCLJRAAC2AAB-AABKAABIAABGAAAWCNKhCLrTCLWBCLTFAAAICLVDAAAGAAAaCLYZAACgCLqrCLbdAAEGCLppCLePAAJQCLgNAAJSCLotCLjRAAJWCLlbAAEICLnfAAEKAAB-AABKAABIAABGCMbBCMEFCLvDAAAQCLxZAACwCLzPAADaCMDrCMCpCL3RAADeCL5NAADcCMBtCL8bAAEACL-dAAD-CMAfAAECAAB-AABKAABIAABGCMaDCMHZAACiCMJPAAImCMZrCMMdAAFUCMYpCMPNAAIoCMXtCMSRAAIqCMUbAAIUCMWfAAIWAAB-AABKAABIAABGAAAaCMzFCMeDAAAQCMyZCMhPAAEkCMxdCMwrCMlNAABCCMvtCMufCMpRAADQCMtbCMspAABMAABIAAGoAAGmAABKAABGAACWAAAcCNJZCNIDCM3PAAEkCNHrCM6NAABCCNGtCNFdCNEfCM_RAADQCNDbCNCpAABMAABIAAGUAAGSAAGWAABKAABGAAAaAAJUCNcTCNXDCNOFAAAQCNSPCNRBAAAGAAAeCNWrCNVBAAAGAAAeAABGCNbBCNaFAAAIAAAaAAAqCOIZCNzDCNgNAABCCNiPAAEkCNydCNlFAAAQCNxfCNwrCNvtCNqRAADQCNubCNtpAABMAABIAACSAABKAABGAAF8AACICOHBCN2NAABCCN4PAAEkCOGdCOFrCOEtCODfCN-RAADQCOCpCOBbAABMAACSAABIAAF8AABKAABGAACIAAAqAAAWAAAiCSElCQBnCPIFCOPZAABQCOZTCOSBAAAICOUdAAC-COWDAAAQCOYhAACUAAAqCOxhCOcDAAAQCOeBAAAeCOgdAAC-COwLCOvNCOuPCOtpCOmbAABiCOsRCOrrCOqtAABmAAFmAAFoAACYAAFqAACWAABWAAAcCOzdAAC-CO1DAAAQCPHBCPGrCO5bAABiCPFNCPEpCPDPCPCLCPBRCPAtAABmAAEmAACMAAAWAACIAAC4AACSAAEoAAAqCPmhCPLTAACUCPPBCPODAAE0AAAACPRZAABQCPlDCPUdAAC-CPkLCPXbAABiCPjNCPiPCPhpCPgRCPfrCPetAABmAAKyAAK8AACmAAK0AACkAACsAACGAAAACQABCPpZAABQCPtTCPsDAAAGAAAACPvdAAC-CP_rCP-pCPzbAABiCP9NCP8PCP7LCP6RCP5tAABmAAEmAACMAAAWAACIAACSAAC4AAEoAABwCRHFCQmhCQFBAAAeCQHTAACUCQJDAAAQCQfZCQedCQdLCQOpAACACQQrAAEcCQcPCQbbCQUtAAEaCQaNCQZRCQYfAAB-AAD4AAB8AACCAAD2AAAoAAAiAAD0CQlLCQkdCQjrAAFWAAFoAAD0AAAcCQsTCQpBAAAICQrDAAAQAAAqCRGZCQvDAAAQCRFBCREdCQzpAACACRDLCQ2rAAEcCRCPCRBbCQ6tAAEaCRANCQ_RCQ-fAAB-AAEKAAB8AACCAAEIAAAoAAAiAAEGAAAqAACgCRlBCRkDCRLhAAE0CRNTAAAGCRjZCRidCRRpAACACRhLCRUrAAEcCRgPCRfbCRYtAAEaCReNCRdRCRcfAAB-AAEKAAB8AACCAAEIAAAoAAAiAAEGAACgAAAACRpTCRohAACUAABwCSDhCSCDCSBZCSAdCRvpAACACR_LCRyrAAEcCR-PCR9bCR2tAAEaCR8NCR7RCR6fAAB-AAEYAAB8AACCAAEWAAAoAAAiAAEUAAHmAAAAAABwAABECgVlCa8JCWlLCSKnAACECUUhCS5TCSOZAADMCSiFCSRBAAAeCSTrAABYCShNCSgPCSXtAABcCSZbAAH6CSbdAAH8CSdfAAH4CSfpAABaAABMAAAoAACCCS2DCSlrAABYCS1NCS0PCSpBAAAGCSrtAABcCStpAABaCSvbAAH6CSxdAAH8CSzfAAH4AABMAAAoAACCCS4rAABYAAFiCTlDCTQFCS9BAAAeCTPPCTAZAAAwCTCrAABYCTONCTFtAABcCTHpAABaCTJbAAIACTLdAAFECTNfAAH-AABMAACCAAAoCTkBCTjPCTUrAABYCTiNCTXtAABcCTZpAABaCTbZAAESCTdbAAIOCTfdAAIQCThfAAIMAABMAACCAAAoAAAICT9BCToFAAAeCT8PCTrrAABYCT7ZCTupAABaCT6NCTxtAABcCT5RCT4bCT3dCT2fAAB-AAEQAAEMAAEOAAB8AACCAAFiAAAoCUTPCUSFCURNCUCpAABaCUErAABYCUQZCUHtAABcCUPRCUObCUNdCUMfAAB-AAD4AAD0AAD2AAB8AAFoAACCAAAIAAAoCVwTCVBFCUsDCUZZAAAwCUbrAABYCUrNCUqPCUfBAAAGCUhtAABcCUjpAABaCUlbAAIACUndAAFECUpfAAH-AABMAAAoAACCCVABCU_PCU-NCUxdAACkCUztAABcCU1pAABaCU3rAABYCU5ZAACGCU7bAACsCU9fAAIGAABMAACCAAAoAAAqCVZDCVEBAAAGCVYPCVHrAABYCVXZCVKpAABaCVWNCVNtAABcCVVRCVUbCVTdCVSfAAB-AAECAAD-AAEAAAB8AACCAACwAAAoCVvBCVuPCVdrAABYCVtZCVgpAABaCVsNCVjtAABcCVrRCVqbCVpdCVofAAB-AAEQAAEMAAEOAAB8AACCAAFiAAAoAAAqCWMDCV1FCV0ZAAAwAACgCWLZCWKPCWJdCV6pAABaCWINCWHBCV-rAABYCWAtAABcCWGRCWFbCWEfAAB-AAEKAAEIAAB8AAAIAACCAAEGAAAoAACgCWkBCWjZCWiPCWhdCWSpAABaCWgNCWfFCWWrAABYCWYtAABcCWeRCWdbCWcfAAB-AAEKAAEIAAB8AAEEAACCAAEGAAAoAACgAAAqCa7nCYyFCXXDCWqZAAFQCXAhCWtBAAAeCW_rCWwPAAC0CWydAAE8CW-pCW1NAAA2CW9tCW4bAAJGCW6fAAJICW8RAAC2AAB-AABKAABIAABGCXWTCXDBAAAGCXFPAAC0CXVrCXIdAAE8CXUpCXLNAAA2CXTtCXORAAC2CXQbAAJGCXSfAAJIAAB-AABKAABIAABGAAAWCYFBCXwTCXbhAAAeCXdPAAC0CXfNAAA2CXvrCXidAAFeCXupCXlZAADqCXttCXoRAAC2CXqbAAJeCXsfAAJgAAB-AABKAABIAABGCXyhAAAeCX0PAAC0CX2NAAA2CYErCYDtCYCdCYBpCYAZCX_bCX-fAABMAAF8AACSAAAWAABIAACIAABKAABGCYdTCYchCYJZAACgCYLPAAC0CYbrCYOdAAEGCYapCYRNAAA2CYZtCYURAAC2CYWbAAEICYYfAAEKAAB-AABKAABIAABGAAAqCYxhCYgPAAC0CYiNAAA2CYwZCYvdCYurCYttCYspCYrbCYqfAABMAAGmAAGoAABIAABKAABGAACWAAAcAAAqCaODCZjhCZMTCY3ZAACgCZLrCY6PAAC0CY8dAAEGCZKpCY_BAAAGCZBNAAA2CZJtCZERAAC2CZGbAAEICZIfAAEKAAB-AABKAABIAABGCZiBCZPPAAC0CZhrCZgpCZTZAACiCZVdAAFUCZXNAAA2CZftCZaRAAC2CZcbAAIUCZefAAIWAAB-AABKAABIAABGAAAICZ5TCZmBAAAGCZoPAAC0CZ4rCZrNAAA2CZ3tCZ2pCZ1ZCZ0bCZzdCZyfAABMAAGuAAGyAAGwAAJiAABIAABKAABGCaNZCZ8PAAC0CZ-NAAA2CaMdCaLrCaKtCaJBCaIpCaHbCaGfAABMAAF8AACSAABIAAAIAABKAABGAACIAAAWCa6ZCalhCaSTAACgCaUPAAC0CakBCajrCaYNAAA2CaitCahpCagbCafdCaefAABMAAGMAAGQAAGOAABIAABKAABGAAAICa5BCaoPAAC0CaqNAAA2Ca4TCa3rCa2tCa1pCa0bCazdCayfAABMAAGMAAGQAAGOAABIAABKAABGAAEEAAAqAAAUAAAiCdunCbpZCbSTCbBhAACgCbHFCbEBAADsCbGDAAFQAAAqCbNLCbMBCbLDAAAGAAAAAABwCbRBCbQDAAAGAAAAAABwCbaDCbZhCbWBAACiCbYFAAFQAAAIAAD6CbiLCbhBCbghCbfFAAAeAAAAAAD6AAA4CboBCbnFCbmhAAAeAAD6AAAAAAA4Cc_DCcmhCbzdCbuBAAFUCbwFAAE8CbyTAAEGAAAICclLCcGBCcFPCb4bAAIUCcEpCb7fAAIWCcDRCcCNCcBrCcAtAABmAAE-AAE6AABCAADQAAFSAAEkCckPCcXFCcWpCcLfAAJICcVRCcUNCcPbAAJGCcTrCcStAABmAAE-AAE6AABCAADQAAFSCcjTCciNCchRCcgpCcfrCcetAABmAAE-AAE6AAFSAAFAAABCAAAIAAEkAAAMCc-TCc7FCcqdAAE8Cc6LCc5PCc4pCcvBAAAGCc3NCc2RCc1rCc0tAABmAAE-AAE6AAFAAABCAAFSAAEkAAAMCc9BAAAGAABwAAD6CdtFCdoTCdnLCdWBCdFdAAFeCdVPCdUpCdJfAAJgCdTRCdSNCdNbAAJeCdRrCdQtAABmAAE-AAE6AABCAADQAAFSAAEkCdmhCdlPCdadAAEGCdkNCdjRCdipCdhrCdgtAABmAAE-AAE6AAFSAAFAAABCAAEkAAAqAAAMCdsBCdrhAAAeAAD6AAA4AAAACfUhCepDCeaZCeZdCd6pCd1BAADECd3TAAC4Cd5FAAD8AAAICeYLCeDrCd-TAAEoCeABAAH2CeCFAAHyAAAICeXPCeWbCePBCeItAAKSCeORCeNNCeMfAAB-AADyAACCAAB8CeVfCeUNCeTRAAB-AAB8AACCAADyAADwAAAoAAAiAADuCeoLCenPCemdCelrCegBAAH2CeiFAAHyCekTAAHuAAAIAAE6AADuAAAoAAAMCfTFCfSLCfDZCfATCe_dCewrAAEoCe-PCezpAAC4Ce9bCe8RCe3BAAAeCe7NCe6fAAB-AADyAACCAAB8AADwAAAoAADuCfCBAAAeAAA4CfRPCfGBAAAeCfQTCfPdCfONCfNpCfMrAAHuAAE6AAFSAABCAADuAAA4AAAoAAAiAAAACgUTCgPFCgOLCf7ZCfqBCfpdCfoPCfdpAADqCfnbCfgDAAAGCfmRCflNCfkfAAB-AADyAACCAAB8AADwAAAoAADuCf6DCf5PCf4dCfvpAAD8Cf3RCf2bCf1NCf0fAAB-AADyAACCAADwAAB8AADuAAAoAAAqCgNPCgCBCgBdCgArAAH0AAE6AADuCgMDCgLdCgKNCgJpCgIrAAHyAAE6AAFSAABCAADuAAAqAAAoAAAiCgTDCgSBAAAGAABwAAAAAAD6Cl3JCjyZCiRnChQhCgbTAACgCg1DCgeBAACiCgiLCghFAAAwAAAICg0FCgzdCgmPAAGYCgybCgxrCgqNAAKKCgwfCgvtCgupAABMAABIAABKAAGIAABGAAGKAAGcAAAICg7LCg6BCg5FAACKAAAaAACeChPFChOBCg_PAADaChNdChMpChLrChENAADcChKfChJtChIbAABMAAGKAABKAAGIAABGAABIAAGcAACeAAAaCheLChdTChYFChVDAAAwChXBAACGAAAqChcDChbBAAAGAAAeAAAaAACUCh4DCh3dChyFChjNAAKKChxTChmPAAGYChwbChvfChurChttChspAABMAABIAABKAABGAAGIAAGKAACUCh2BCh1TAAAGAACUAAAeAAGcCiQFCiPdCiOBCiNTCiANCh_bAACsAAGKCiCPAACkCiMfCiLrCiKtCiJbCiIpAABMAABIAAGKAABKAABGAAGIAACUAAAqAAGcAAAaCjBDCjALCiVFAAAwCitTCisdCiphCiapAAC4CicrAAEoCioPCinbCigBAAAGCimNCilRCikfAAB-AADAAAB8AACCAABiAAAoCirBAAAGAAAeAAC-Ci_dCi-hCi9BCi8PCizpAADECi7bCi6NCi5RCi4fAAB-AADAAAB8AACCAABiAAAoAAAIAACUAAC-AAAiCjxFCjaTCjZLCjGBAACGCjYhCjXdCjWPCjLpAAC4CjVbCjOrAAEoCjUNCjTRCjSfAAB-AADAAAB8AACCAABiAAAoAAC-AAAqAAAiCjwBCjvdCjuLCjthCjsPCjhpAADCCjrbCjkrAAHUCjqNCjpRCjofAAB-AADAAAB8AACCAABiAAAoAACUAAAiAAC-AACeAAAaClEFClDLClCnCkdhCj4BAACKCkKTCj7dAAEGCkJrCj-bAAEICkIpCkHtCkGPCkFNCkERAABmAAFIAAFOAAFKAAEaAACAAAEcCkcDCkbPCkOdAAFECkarCkRbAAIACkZpCkYtCkXNCkWRAABmAAFIAAFOAAEaAACAAAEcAAFKAACeClBTClAPCkldCkiBAACkCkkDAAFEAAAqCk_NCkyBCkpbAACsCkxpCkwrCkvtCkuRAABmAAFIAAEaAAEcAACACk-DCk9rCk2bAAIACk8pCk7tCk6RAABmAAFIAAEaAACAAAEcAAAqAAFOAAFKAACUAABQAAAYCl2DCl1nClgTClfLClchClLdAAEGClbrClObAAEIClapClZtClSfAAEKClYPClXNClWRAABmAAFIAAFOAAFKAAEaAACAAAEcCleBAAAGAAAeAAAYCl0BClzhClyLClxrClmdAAFUClwPClvpClutCltNClsRAABmAAFIAAFOAAFGAACAAAFKAAEcAAAYAACUAAAIAABQAAAaAABEDMUjC7XDC1EJCtdLCpQXCmzlCmAnAACECmaTCmDZAAAMCmFBAACeCmHdAAHQCmZNCmYPCmLhAACUCmNbAAHCCmXRCmQrAABYCmStAABcCmUfAADQCmWpAABaAABMAABeAAAmAABkCmcZAAAMCmyhCmxPCmgFAAAaCmibAAHCCmwRCmldAAFACmvNCmofAADQCmqrAABYCmstAABcCmupAABaAABMAABkAABeAAAmAACgCnrFCm2nAAFMCm4ZAAAMCnSTCm7BAAAICnRNCnQPCm_rAAHqCnNRCnCdAAFACnEfAADQCnGhAAEECnIbAAHCCnKpAAHsCnMtAAHoAABMCnPbAAHCAABeAAAmAABkCnqhCnpNCnoPCnXrAAHqCnlRCnadAAFACncfAADQCneBAAAqCngbAAHCCnipAAHsCnktAAHoAABMCnnbAAHCAABeAAAmAABkAACgCofTCoGhCnvZAAAMCnxnAAJCCnzdAAHQCoFNCoEPCn3bAAHCCoDRCn6BAAAqCn8fAADQCn-pAAHACoArAAG8CoCtAAG-AABMAABeAAAmAABkCoeBCoJZAAAMCoLbAAHCCodRCocNCoPdAAFACobPCoSfAADQCoUnAAI4CoWpAAHaCoYrAAHcCoatAAHYAABMAAAmAABkAABeAAAeCohZAAAMCo5hCokbAAHCCo4RConBAAAqCopdAAFACo3nCo2PCo1NCoufAADQCo0pCozrCoytAABmAAI8AAH0AADqAABkAAAmAADsAABeCpPnCo8bAAHCCpORCo_dAAFACpNPCpMNCpLrCpKBCpFfAADQCpJpCpItAABmAAEmAAC4AAAeAAEoAABkAAAmAABeAACgCrSlCpTFAAAaCqdTCpuhCpXZAADMCpZnAACECptNCpsPCpdbAAH6CprRCpgrAABYCpitAABcCpkBAAAqCpmdAAH8CpofAAH4CpqpAABaAABMAABeAAAmAABkCqGBCpxZAAJ8CpznAACECqFNCqEPCp3bAAIKCqDRCp6rAABYCp8tAABcCp-dAAISCqAfAAIICqCpAABaAABMAABeAAAmAABkCqInAACECqcZCqbNCqaPCqNpAABaCqZRCqQrAABYCqStAABcCqYbCqXdCqWfAAB-AAECAAD-AAEAAAJ6AAJ2AAJ4AACwCqfnAACECq7hCqsNCqpPCqkrAABYCqmtAABcCqoBAAAqAAAICqrBAAAqAAAICqyPCqxbCqwBAAAqAAAIAABqCq6fCq5ZCq4dCq3BAAAqAAAIAABoAAAmAAB2CrRZCrQNCrPPCrOBCrBrAABYCrNdCrEpAABaCrMRCrHtAABcCrLbCrKfAAB-AAEKAAEIAAJOAAEGAAAIAAJKAAJMAACgCsEnCrVFAAFMCrlZCrgTCrZhAACgCrfBCrcbAAD2CrepAAFqAAFaAAAeCrkBCrjhAAAqAACUAAAICr_TCrsbCrphAAEICrrBAAD2AAAeCr-pCrzdCrwhAAEGCryBAAD0AAAeCr9NCr8PCr7RCr6rCr5tAABmAAEaAAEcAABeAAAmAABkAACACsDhCsCBAAAqAAAIAACUCtcZCs9TCscBCsJFAACGCsbbCsadCsNhAAAqCsXfCsQpAAFqCsWNCsVPCsURAAB-AAJcAAJYAAJaCsZpAAFqAADAAAC-AABiCs8dCsthCssbCshrAAEoCsjpAAC4CsrfCsqNCspPCsoRAAB-AAJcAAJYAAJaAADAAABiCs7FCs6NCsxpAAHsCs5bCs4PCs3RCs2fAAB-AADAAAJcAAJYAABiAAJaAAAeAAC-CtbhCtadCtRFCtCpAAHsCtQbCtPfCtGrAAHqCtONCtJBAAAqCtNPCtMRAAB-AAJcAAJYAAJaAADAAABiCtZbCtWfCtVBAAAqAAAICtYBAAAqAAAIAABiAAC-AACUAABQCxFXCxEZCuRlCtinAABQCt6TCtlBAACeCtnPAAEkCt5dCtqhAACUCt4fCt3bCtupAACACtwrAAEcCtytAAEaCt0RAADQCt2NAABCAABmAAA8AAFyAAA6CuQhCt9PAAEkCuPdCuOfCuBFAAAaCuNbCuERAADQCuGpAACACuIrAAEcCuKtAAEaCuMNAABCAABmAAA8AAFyAAA6AAFCCvdFCuqnCuhhCuWBAAAqCuYTAACgCuefCubPAADgCudbAAEOAAA8CugNAABCAAA-CunfCukPAADgCumdAAEMAAA6CupNAABCAAA-CvETCutBAAAICvBfCuwPAAEkCvAdCu_bCu0hAAEECu2RAADQCu4NAABCCu6pAAFkCu8rAAFiCu-tAAFgAABmAAA8AAA6CvDNAABCAAA-CvchCvZfCvIPAAEkCvYdCvXbCvMBAAAqCvORAADQCvQNAABCCvSpAAFkCvUrAAFiCvWtAAFgAABmAAA8AAA6CvbNAABCAAA-AAFCCwRTCv4hCvhnAACgCv1fCv0dCvzbCvmrAAEoCvoPAAEkCvqRAADQCvsBAAAqCvuNAABCCvwpAAC4CvytAAEmAABmAAA8AAA6Cv3NAABCAAA-CwOfCwNBCwMbCwLdCv-nAAD0CwAPAAEkCwCRAADQCwENAABCCwGpAAFqCwIrAAFoCwKtAAFmAABmAAA6AAA8AAAeCwQNAABCAAA-CwrhCwofCwVBAAAqCwndCwmbCwZPAAEkCwbRAADQCwdNAABCCwlnCwkpCwjrCwitAABMAAGgAAGiAAGkAAFsAAA8AAA6CwqNAABCAAA-CxDnCxAfCw_dCwwRAADQCw-bCw9BCw0PAAEkCw2NAABCCw8pCw7rCw6tAABMAAF2AAF4AAF6AAAeAAA8AAA6CxCNAABCAAA-AAFCAAAKCzZlCyEnCxJPAAC0CyDZCxmTCxTBCxOFAAAaCxQhAAAqCxSbAAD2AAA8CxVhAACgCxXNAAA2CxlfCxaFAAAaCxkbCxjdCxipCxhrCxgtAABMAAG0AAG2AAG4AAA6AAA8AAA-CxoNAAA2CyCfCxzhCxybCxtFAAAaCxxdCxwBAAAqAAAIAAA6AAA8CyBbCyAdCx3FAAAaCx_BCx-pCx9rCx8tAABMAAF2AAF4AAF6AAAIAAA6AAA8AAA-AAAKCyuhCytZCycTCyJBAAAqCyLPAAKoCybbCyadCyZfCyQrAAEoCySNAAKmCyURAAKkCyWpAAC4CyYtAAEmAABmAAFyAAA6AAA8CykfCyfFAAAaCyjbCyiBAAAqAAAIAAA8CysNCyrPCyoFAAAaCyqBAAAqAAAIAAFyAAA-AAAKCzYTCzHBCzGZCzFbCy0FAAAaCy2PAAK4CzEfCzDdCy6NAAK2Cy8RAAKwCy-pAAFqCzArAAFoCzCtAAFmAABmAAA6AAFyAAA8AAAKCzJFAAAaCzXZCzWNCzVPCzUbCzTpCzSdCzRrAAKqAAG2AAA6AAG4AAA8AAJ2AAJ4AAAKAAFCC0PnC0OZCz1TCzehAACgCziBCzhbAAD2AAA8Cz0FCzlNAADiCzzfCzybCzxdCzwpCzvrCzsPAADgCzutAABMAAGCAAGEAAGGAAA6AAA8AAA-AAAeC0NhC0KFCz5NAADiC0JfC0IbCz9PAADgC0HdC0GpC0BBAAAqC0FrC0EtAABMAAGCAAGEAAGGAAA6AAA8AAA-C0MBAAAqAAAIAACUAAAKC1DZC0kTC0jdC0ipC0VBAAFqC0XhAAC4C0hNC0gbC0fFC0ePC0drAAKcAAGEAAJYAAAeAAA8AAJaAAGGAAA6C1ChC1BdC1AbC0zfC0qBAAAqC0yFC0xNC0wPC0vrAAKcAAGEAAJYAAJaAAAIC0_pC0-NC03BAAAqC09FC08PC07rAAKcAAGEAAFyAAAIAAA-AABAAAA8AAA6AACUAAAKC3elC3dXC2UZC1JFAAAaC1lTC1MhAACUC1OBAACeC1QnAABQC1kLC1jbC1idC1VpAACAC1hfC1YrAAEcC1gPC1btAAEaC1fNC1eRAAB-AADeAADcAADaAAJ0AAJwAAJyAACKC1nnAABQC19hC16dC13bC1spAACAC10fC1vrAAEcC1xtAAEaC1zBAAAqAAACC12BAAAqAAACC15BAAAqAAACC18BAAAqAAACC2TBC2SdC2RbC2CpAACAC2QLC2PfC2GrAAEcC2ItAAEaC2ONC2NPC2MRAAB-AAJOAAJKAAJMAAEKAAFCAAEIAAEGAAACC2wTC2XBAACeC2ZhAACUC2bFAAAaC2vnC2ebAABiC2uLC2tNC2sPC2rRC2kdAAC-C2qpC2prC2otAABmAAKYAAKUAAKWAABeAAAmAABkAAAKAAHkC3EhC2zFAAAaC3BdC24bC23BAAAqAAACC3ANC2_LC2-RC29BAAAqAAACAABeAAAKAABkC3DBAAAqAAACC3cnC3HbAABiC3bLC3KdAAC-C3MFAAAaC3aBC3ZNC3YPC3XRC3WrC3VpC3UtAABmAAEmAAC4AAEoAABeAAAmAABkAAACAAAKAACgAAAEC7WXC55nC5ITC4PZC3khAACgC36BC3nbAAD2C35LC3qFAAAIC32PC31NC30RC3vpAAFqC3xdAAD0C3zrAAFoAAFwAABuAABqC34dAAD0AAFYAAA8C4OFC39bAAEOC4NLC4KPC4JNC4IRC4DpAAFkC4FdAAEMC4HrAAFiAAFwAABuAABqC4MdAAEMAAFYAAA8AAAeC4XbC4ShAAEIC4UBAAD2C4WFAAEOAAAeC5HLC5GPC4rhC4cdAAEGC4qNC4pRC4opC4hBAAAqC4jFAAEEC4nrC4mtAABmAAKEAAFwAAKCAABeAABkC5FNC5ERC45BC4wdAAD0C44pC4zFAAAIC43rC42tAABmAAKEAAFwAAKCC5DFC5CpC49dAAEMC5BrC5AtAABmAAKEAAFwAAKCAAAeAABeAABkAAAmAAAKC54hC51FC5gZC5NBAAAqC5PbAAEOC5fLC5cPC5bNC5aRC5VpAAFkC5XdAAEMC5ZrAAFiAAFwAABuAABqC5edAAEMAAFYAAA8C5ibAAEOC50LC5zPC5yNC5xRC5odAAEMC5wpC5rBAAAqC5vrC5utAABmAAKEAAFwAAKCAABeAABkAAAmAAAKC53BAAAqAAACAAF0C7VZC66TC65LC6ShC5_rAAEoC6RPC6QbC6DpAAC4C6FBAAAqC6PNC6ORC6JFAAEEC6NdC6MfAAB-AAIaAAFwAAC2AAA2AAIYAAC0C6mBC6lPC6kbC6XFAAAIC6jNC6apAAFqC6iRC6hfC6edAAB-C6grAAFoAAFwAAIaAAC2AAA2AAIYAAC0C64FC63PC62bC61NC6spAAFkC60RC6zfC6wdAAB-C6yrAAFiAAFwAAIaAAC2AAA2AAIYAAC0AAAeAACEC7UhC7TLC7QFC7PPC7ObC7BBAAAqC7NNC7EpAAFkC7MRC7LfC7IdAAB-C7KrAAFiAAFwAAIaAAC2AAA2AAIYAAC0C7SBAAAqAAACAACEAAF0AAG6AAAEDCXlDAeJC99LC8OXC7dnAACEC71hC7gTAACUC7iZAAAMC7kdAAHQC70NC7zPC7obAAHCC7yRC7rrAABYC7ttAABcC7vfAADQC7xpAABaAABMAABeAAAmAABkC73ZAAAMC8NTC8MBC77dAAHQC8LNC8KPC7_bAAHCC8JRC8CfAADQC8ErAABYC8GtAABcC8IpAABaAABMAABeAAAmAABkAACiAACgC8QnAACEC8whC8rTC8UZAADMC8qNC8pFC8YBAAAeC8oPC8brAABYC8dbAAH6C8nRC8gtAABcC8idAAH8C8kfAAH4C8mpAABaAABMAABeAAAmAAAQAABkC8vBC8uFAAAeAAAQAAAGC9kBC9PTC9OFC9LNC86dC83PAACkC85fAACoAAFyC9KPC89bAACsC9JRC9ArAABYC9CtAABcC9EZAACGC9GfAAIGC9IpAABaAABMAABsAAFYC9NZAACGAABkAAAQC9jZC9iNC9hPC9UrAABYC9gdC9XpAABaC9fRC9atAABcC9ebC9dfAAB-AAEKAAEIAAJOAAEGAAJKAAJMAACgC98TC97FC96PC95NC9qpAABaC94ZC9trAABYC93RC92dC9xtAABcC91bC90fAAB-AAIWAAIUAAFUAAIeAACiAAIcAAHGAAAQAAAGC-1XC-0ZC-BnAABQC-ZhC-ETAACUC-YdC-VfC-UbC-JPAAEkC-LpAACAC-NrAAEcC-PtAAEaC-RRAADQC-TNAABCAABmAAA8C-XNAABCAAA-AAA6C-zBC-yTC-xdC-eFAAAIC-ufC-hPAAEkC-tbC-kRAADQC-mpAACAC-orAAEcC-qtAAEaC-sNAABCAABmAAA8C-wNAABCAAA-AAA6AAFCAACyAAAKC_rBC_qFC_TTC_SZC-7hAAAeC_RdC--nAADsC_CNC_BbAACsAAA8C_QfC_PbC_GPAACkC_IRAACmC_KpAADqC_MrAAH0C_OtAAI8AABmAAA8AAA-AAA6AAAKC_VhAAAeC_pnC_oZC_ZNAAA2C_nfC_mbC_dPAAC0C_ldC_kpC_jrC_itAABMAAF2AAF4AAF6AAA6AAA8AAA-AAAKAAFCAAAQDAFhDAETDADZDACbC_xnAACgC_zPAAKoDABdDAAfC_3rAAEoC_5NAAKmC_7RAAKkC_9pAAC4C__tAAEmAABmAAFyAAA6AAA8AAAKAAAGDAdnDAcZDAbTDAaFDALPAAC0DAZfDAYdDAXbDAWrDAVpDASNAAA2DAUtAABMAAGqAAC8AAGsAAA8AAA6AAFyAAAQAAAGAAAKAACyDCWXDBdZDAinAABQDAqhDAlTAACUDApBDAoFAAAeAAAAAAAGDBEBDAvTDAuFAAAIAAAADBDdDBCbDAzpAACADBBLDBAfDA3rAAEcDA5tAAEaDA_NDA-PDA9RAAB-AAJOAAJKAAJMAAEKAAFCAAEIAAEGDBcLDBbdDBabDBJpAACADBZFDBYfDBXTDBOrAAEcDBWPDBRtAAEaDBVNDBURAAB-AAIeAAIcAAHGAAAGAAIWAAAAAAIUAAFUAACyDB5BDB4FDBhTAAAIDBjhAAAeDB3nDBmbAABiDB2LDBpdAAC-DB1NDB0PDBzRDByrDBxpDBwtAABmAAEmAAC4AAEoAABeAAAmAABkAAAKAACgAAAADB9hDB8TAACUAAAGDCVnDCULDCTFDCCdAAC-DCSTDCFbAABiDCRPDCQNDCPRDCOpDCNrDCMtAABmAAKSAAH2AADEAABeAABkAAAmAAAGAAAAAAAKAACiAAAEDJ7JDHKXDEnLDCcZAAAMDDohDDPFDC4BDChnAACKDC3NDCkTAAAIDC2PDCzRDCodAAFADCqfAADQDCsrAAHUDCubAAHCDCwpAADCDCytAAHSAABMDC1bAAHCAABeAAAmAABkDDOTDC7nAAJCDC9dAAHQDDNNDDMPDDBbAAHCDDLRDDEfAADQDDGpAAHADDIrAAG8DDKtAAG-AABMAABeAAAmAABkAAAGDDnnDDSTAAJCDDUdAAHQDDmBDDlPDDYbAAHCDDkRDDjNDDcfAADQDDipDDhrDDgtAABmAAKaAAHyAAD8AABkAABeAAAmAAAGAAFQDEgnDEJBDDsbAAHCDEIRDDvdAAFADEHPDEGNDD9TDD0FAAAIDD2fAADQDD8pDD7rDD6tAABmAAKaAAHyAAD8DEFrDEAfAADQDEEpDEDtAABmAAEmAAC4AAEoAABkAAAmAABeDEfTDEePDENbAAHCDEdRDEQdAAFADEcNDEbFDEUfAADQDEapDEZrDEYtAABmAAKSAAH2AADEAAAeAABkAABeAAAmAAAGDEmBDElTDEkFAAAIAAFQAACgAACiDGXFDFgBDFFhDFEZDEtnAACwDFDdDEwTAAAIDFAfDEzPAAEkDE1RAADQDE_bDE4NAABCDE6pAAC6DE8rAAE4DE-tAAE2AABmAAA8DFCNAABCAAA-AAA6AAAKDFHTAAAIDFfZDFenDFbfDFadDFNRAADQDFZbDFQPAAEkDFSNAABCDFYpDFXrDFWtAABMAAF2AAF4AAF6AAA8AAA6DFdNAABCAAA-AAFCAAAKDF8hDF7TDF6ZDFlnAACgDF3fDF2dDFpRAADQDF1bDFsPAAEkDFurAAEoDFwNAABCDFypAAC4DF0tAAEmAABmAAA8AAA6DF5NAABCAAA-AAAKAAAGDGWTDGVZDGUnDGRfDGCPAAEkDGQdDGFRAADQDGPbDGOrDGJNAABCDGNpDGMtAABMAAGqAAC8AAGsAAA8AAA6DGTNAABCAAA-AACyAAAKAAAGDHJnDHIZDGxTDGchAACgDGufDGfPAAEkDGtrDGsdDGjRAADQDGrbDGqpDGnNAABCDGptAABMAAF-AADOAAA8AAA6AAGADGwNAABCAAA-DHHBDHEfDG1PAAEkDHDdDHCrDG5RAADQDHBbDHApDG9NAABCDG_tAABMAAF-AADOAAA8AAGAAAA6DHGNAABCAAA-AAAGAAAKAAAgDJ6FDIvnDH8hDHlLDHQBAACKDHkTDHTZAACgDHVbAAEIDHXdAAEGDHjNDHiPDHhRDHgpDHfrDHetAABmAAEaAAEcAACAAABeAAAmAABkAAAGDH7ZDHoTAACgDH6BDHrNAADcDH5fDH4bDH3dDH2pDH1rDHyPAADaDH0tAABMAAGCAAGEAAGGAAA6AAA8AAA-AAAGAAAKDIuBDIZLDICZDIBTAACGAACUDIYTDIXNDIKdDIHbAACsDIJRAACmAABeDIMbAACsDIWPDIVRDIUpDITrDIStAABmAAEaAAEcAACAAABeAAAmAABkAACUDItZDIsdDIrTDIgNDIfbAACsAAA8DIqfDIpbDIopDInrDImtAABMAAGCAAGEAAGGAAA8AAA-AACUAAA6AAAKAAE0DJthDJsZDJrdDJITDJHbDI4BDI3NAACsAAJaDI6pAAC4DJGfDI9rAAEoDJFLDJENDJDPDJCRAAB-AAJcAAJYAAJaAAGEAADAAABiDJqBDJXLDJWNDJNpAADCDJVbDJUPDJTRDJSfAAB-AADAAAJcAAJYAABiAAJaDJpbDJgfDJfNDJePDJdrAAKeAAGEAAJYAAJaDJoNDJnpDJmPDJlrAAKeAAGEAAFyAABAAAA-AAA8AAAGAAC-AABQDJ5BDJ4TDJ3dDJ2NDJ1ZDJ0bAACsAABiAABQAAJaAAC-AACUAAE0AAAQDLfnDLOLDKbZDKSTDKBhAACgDKRXDKIPDKHBDKGFAAAIAAAAAADmDKQrDKPfDKOBDKNFAAAIAAAAAADmAAFyAAKqAAAEDKaBDKZXDKYFDKXhAACwAAF0AAAAAAAEAAAGDLNXDLMFDK3TDKyhDKhbAAEIDKxPDKwNDKvRDKmdAAEGDKupDKpBAAAIDKtrDKstAABmAAKEAAFwAAKCAABeAABkAAAmDK2PDK1BAAAIAADmAAAmDLLhDLKBDLJPDK8bAAEADLINDLHRDLGpDLBdAAD-DLFrDLEtAABmAAKEAAFwAAKCAABeAABkAAAmAAAGAAF0AAAAAAAEDLeXDLdFDLYhDLXZDLUTAACgDLWBAACwAAAGAAAKDLcTDLbBAAAIAADmAAF0AAAAAAAEDMTXDMSFDMNhDMMZDMLLDL4TDL3PDL2bDLpBAAAIDL1NDLspAAC4DLurAAEoDL0RDLzdDLyfAAB-AAIaAAFwAAC2AAA2AAIYAAC0DMKBDMJPDMIbDMHNDL-pAAC6DMGRDMFfDMCdAAB-DMErAAE4AAFwAAIaAAC2AAA2AAIYAAC0AAAGAACEAAG6DMRTDMQBAAAIAADmAAF0AAAAAAAEDRcnDOnlDNYJDMZLAACEDNXZDMcXAABQDMwhDMfTAACgDMhPAAC0DMjNAAA2DMvfDMudDMtbDMsrDMrtDMqpAABMAABIAABKAABGAAA8AAA6AAA-DNWTDNDBDM0FAADsDM2PAAC0DNCfDNBdDNAbDM_rDM-pDM9tAABMAAGeAABIAABGAAA8AAA6AAFyDNVFDNGPAAC0DNUrDNJNAAA2DNTfDNStDNRbDNQdDNPpAABMAABIAAA6AAA8AABKAAA-AABGAADSAAAOAAAKDOmXDNbZAABQDN7TDNebAABiDN6LDNhdAAC-DN5PDN4NDN3RDNmhAACUDNwBDNvtDNupDNrFAAAIDNtrAABmAAAuAAAyAABgDN2tDN1pDN0rAABmAAAuAAAyAABgAABeAABkAAAmAAAKDOlhDOkLDORBDOAbAABiDOQNDODdAAC-DOPPDOORDONtDOMpDOJFAAAeDOLrAABmAAAuAAAyAABgAABeAAAmAABkDOjDDOUbAABiDOiNDOXdAAC-DOhPDOgRDOftDOepDOdrAABmAAAuAAAyAABgAABeAAAmAABkAAAGAAAKAAAOAAAEDRbJDRaXDQJLDOsZAAAMDPYTDOvhAAJCDPXPDPWNDPFBDO0FAAAIDO2bAAHCDPERDO5dAAFADPDtDPCDDO9fAADQDPBpDPArAABmAAAuAAAyAAAaAABgAABeDPVDDPSRDPJdAAFADPLfAADQDPRtDPQpDPPrAABmAAAuAAAyAAFcDPUbAAHCAABeAAAqAABkAAAmDQIhDPxBDPcFAACKDPwPDPfbAAHCDPvNDPuRDPjdAAFADPttDPsDDPnfAADQDPrpDPqrAABmAAAuAAAyAAAaAABgAABeAABkAAAmDQHDDQGPDQFNDP2bAAHCDQERDP5dAAFADQDtDQCFDP9fAADQDQBpDQArAABmAAAuAAAyAACuAABgAABeAABkAAAmAAAGAAAODRZZDQ2hDQNTAACgDQjFDQQBAACwDQgfDQTPAAEkDQfdDQebDQdrDQYRAADQDQctDQbpAABMAABIAAGeAABGAAA8AAA6DQiNAABCAAA-DQ1BDQmPAAEkDQ0fDQzdDQyrDQrRAADQDQxbDQwtDQvpAABMAABIAAGeAAA8AABGAAA6AAFyAACuDRYTDQ5PAAEkDRXfDRWdDRJBDQ-FAAAIDRIrDRBRAADQDRHbDRGtDRFpAABMAABIAAGeAAA8AABGDRVDDRMRAADQDRUbDRTrDRStDRRpAABMAABIAAGeAABGAAA8AAAqAAA6AAFyAAAOAAAKAAASAABEDS-JDS9LDRiXDRhZAAAMAAAsDS8lDSNhDSMZDRnTAADMDSLPDSKNDR5BDRsFAAAeDRutAABcDR4dDR3bDRypAABaDR2fDR1RAAB-AAB8AAB6AAB0AAByDSJDDR8tAABcDSIdDR_pAABaDSHRDSCrAABYDSGbDSFfAAB-AAB6AAB0AAB8AAByAAAGAACCAAAoAAAsDS7TDS6ZDSjBDSSFAACGDSiPDShNDSWtAABcDSgdDSfbDSapAABaDSefDSdRAAB-AAB8AAB6AAB0AAByAACCAAAoDS5PDS4DDS3NDS2FDSptAABcDS1dDSspAABaDS0RDSvrAABYDSzbDSyfAAB-AAB6AAB0AAB8AAByAADSAACCAAAqAAAoAAAsAAAOAAASAAAiDUelDUdXDUcZDTthDTsdDTFTAACUDTbFDTabDTJpAACADTZLDTMrAAEcDTYPDTXfDTQtAAEaDTSBAAAeDTWNDTVRAAB-AAB8AACCAAB6AAAoAAAiAAB0DTrLDTqBDTpPDTobDThpAACADTnNDTmRDTlfAAB-AAB6AAB8AACCAAB0AAAoAAACAAAiAAByDUbTDUCBDUBLDUAdDTzFAAAIDT_PDT-bDT3pAACADT9NDT8RDT7fAAB-AAB6AAB8AACCAAB0AAAoAAByAAAiDUaDDUZLDUYdDUXbDUIpAACADUWPDUVfDUUFDUNrAAEcDUPtAAEaDUTNDUSRAAB-AAB8AACCAABwAAB6AAAoAAB0AAByAAAiAAAqAAAOAAAsAAAEAABE"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model04099
