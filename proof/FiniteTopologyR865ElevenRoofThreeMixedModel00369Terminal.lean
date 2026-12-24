module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofThreeMixedModel00369MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1792, 1792, 1792, 2016, 2016, 1792, 1792, 1792, 0, 0, 0]

def facets : List Nat := [257, 258, 260, 296, 304, 328, 336, 392, 400, 513, 514, 516, 552, 560, 584, 592, 648, 656, 1025, 1026, 1028, 1064, 1072, 1096, 1104, 1160, 1168]

theorem originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[257], [260], [258], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1539, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨2565, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨6156, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4617, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨5130, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨787968, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨791050, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1313280, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791561, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨1316873, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1575936, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨3151872, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1315340, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨2363904, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨3145740, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1575427, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145764, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨17442, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1579018, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2621450, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨16929, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨66057, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨66081, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨853025, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨803873, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨5154, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2106402, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2892833, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2130994, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2917425, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨3015729, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨7111713, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7210017, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2359329, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨5250, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨17538, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨803969, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨853121, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2892929, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2917521, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7111809, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨3015825, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2359425, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2114578, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨791569, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2901009, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2909249, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2950161, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7095361, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨820289, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨795665, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨795713, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨918593, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6553665, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨795905, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨7095553, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨820481, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨918545, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨918785, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2359313, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4199682, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨6358274, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨786435, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨853001, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4986113, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨7144705, ⟨[(3,5), (4,5), (0,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨6553857, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨5249024, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2638848, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2688000, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2630656, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨5014537, ⟨[(3,5), (4,5), (0,8), (3,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6947840, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨6849536, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨61560, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,9), (4,5,9), (3,6,9), (4,6,9)], [296]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2359305, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2626560, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨3213312, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3155968, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨8918016, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨34083840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨4723712, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨17314816, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨67646464, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨31457400, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [296]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9443328, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨17840128, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2622985, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2623009, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2623105, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2622993, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨6817345, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4737, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4625, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12865, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨3164160, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨7374848, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3148305, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨7342657, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3148321, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3148834, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8655360, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨9440322, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨9472000, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨3148818, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8912906, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨9439809, ⟨[(3,6), (4,6), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨1313795, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨8650817, ⟨[(3,6), (4,6), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8650761, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8912962, ⟨[(3,6), (4,6), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2621458, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2621474, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨17844224, ⟨[(3,6), (4,6), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨5138, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨17474, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨1579026, ⟨[(3,5), (4,5), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1591362, ⟨[(3,6), (4,6), (1,8), (4,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1579042, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨13057, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2626051, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨31518720, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17828890, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨5245962, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (2,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨33818, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨9226, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨17025, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2122497, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2638339, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨66177, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2171649, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨2687491, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2105985, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨8961, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨2630147, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨6324865, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨33537, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨6849027, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (4,9), (1,10), (3,10)], [257]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3148810, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8917507, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨34083331, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4723203, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨17314307, ⟨[(3,5), (4,5), (0,8), (1,8), (0,9), (3,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1591306, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨1583114, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨17301530, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4718602, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1607706, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2364419, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2376707, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2425859, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2368515, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨6587395, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8655875, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33821699, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4461571, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨13570, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨17052675, ⟨[(3,5), (4,5), (0,8), (1,8), (1,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17052160, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨4461056, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨14404, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨6164, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6180, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨3078, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨6586880, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1577996, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨6556228, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨2368000, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2376192, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2361876, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2361892, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨8713, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨33305, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨131609, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨1574405, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨8914441, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨34080265, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨4720137, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17303065, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (1,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨1310725, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨33816585, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4456457, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17039385, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨1572870, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨9437196, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨8684032, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8652354, ⟨[(3,6), (4,6), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨2360850, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨2360866, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨803338, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨852490, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨795146, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨819738, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1327628, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1376780, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1319436, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1344028, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1442332, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨34603020, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨5242892, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨17825820, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨6588421, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2369541, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (4,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2377733, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2365445, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1590284, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1639436, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1582092, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1606684, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨791074, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨791170, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨791058, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨799298, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨10252, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨1315364, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1315460, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1315348, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1323588, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1578020, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1578116, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1578004, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨1586244, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨18444, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1316897, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1316993, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1316881, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1325121, ⟨[(3,5), (4,5), (0,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1329161, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1378313, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1320969, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨1345561, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨34605577, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨5245449, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨17828377, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (2,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨17053701, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨8656901, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨4462597, ⟨[(3,5), (4,5), (0,8), (2,8), (2,9), (3,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨17315846, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨4724742, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (3,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨8919046, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨788998, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨789509, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨66570, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4326410, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨2360842, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨17839110, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨9442310, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨5248006, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (3,9), (2,10), (4,10)], [258]⟩⟩,
  .edge ⟨2624524, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨17838597, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨9441797, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨5247493, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (3,9), (2,10), (4,10)], [257]⟩⟩,
  .edge ⟨1312262, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨67596, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨4327436, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2361868, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨34078754, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨6276, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14596, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2627590, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨18564, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2124036, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2639878, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨67716, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2173188, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨2689030, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2107524, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨10500, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2631686, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨6326404, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨35076, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6850566, ⟨[(3,5), (4,5), (1,8), (2,8), (2,9), (4,9), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2624548, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨2624644, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2624532, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨6818884, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨3145860, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨3145748, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨7340100, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨3162629, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3211781, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3154437, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7373317, ⟨[(3,5), (4,5), (0,8), (2,8), (0,9), (4,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨3163142, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨3212294, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨9474, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨3154950, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨34050, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨7373830, ⟨[(3,5), (4,5), (1,8), (2,8), (1,9), (4,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨33818122, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4457994, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨132122, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨17040922, ⟨[(3,5), (4,5), (1,8), (3,8), (0,9), (1,9), (0,10), (4,10)], [258]⟩⟩,
  .edge ⟨2629698, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨3150854, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨8653324, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨33819148, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨4459020, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨133148, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨17041948, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨2367745, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨8915980, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨34081804, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨4721676, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨17304604, ⟨[(3,5), (4,5), (2,8), (3,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨2629890, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3150341, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Ay-BATdTAB-lAAxrAAcVAAHnAAAKAAJDAAAAAATFAAMXAAACAAOpAAFmAAQHAACWAASZAAAaAAAkAAVHAACWAAZXAAYpAAAOAAFuAAbZAAAaAAAEAAeZAAAaAAgHAACWAAwDAApFAAkXAAACAAmnAAB8AAopAAFmAAAUAAvXAAsnAAB8AAupAAAOAAFKAAAEAAAIABbHABGVAA1nAAAKAA3DAAAAAA9XAA6FAAACAA8pAAAOAAFuABDFABApAAFmABCZAAAGAAAWABFZAAAGAAIGABIZAAAGABSXABLFAAACABNpAAAOABRDABQnAAB8AACYAAJMABanABVDAAB8ABZpABYFAAFmAAFGAAAWAACYABhVABenAAAKABgDAAAAAAAmABxDABknAAB8ABsFABrZABoXAAACABqpAAFmAAAUAACYABwXABvpAAAOAAAcAAHwAB5FAB4ZAB1XAAACAB3pAAFmAAEUAAAIAB9XAB8pAAAOAAAcAAFGAI4ZAEHVADEnACDDAAAAACFrAACYACjFACIHAAAGACKXAAACACMpAAFcACibACPRAADuAChdACSPAAC4ACULAAAoACWtAACiACYvAACeACgfACbJAAC6ACdNAAC8ACfxAACkAACoAADAAAC-AACcAClHAAAGADDpACoXAAAUADCbACrPAAC4ACtRAADuADBdADAhACxLAAAoACztAACiAC_fAC2JAAC6AC-jAC5NAAC8AC7vAACeAC9xAACkAACoAAH8AAIaAAH6AAG8AAGqAAAcADGDAAAAADIHAAAGADmFADLXAAACADPpADOrAAJkAAAmADlrADkbADjdADURAADuADWPAAC4ADivADZJAAC6ADbLAAAoADhfADgtADfxAADyAAEiAAEkAAEmAADSAAEeAAEgAAAmADsXADrpADqrAAAWAAAmAAFuAEGrAEFpAEEbADxPAAC4ADzRAADuAEDdAEChAD3LAAAoAD5JAAC6AEBtAEAvAD_fAD-xAADyAAEiAAIcAADSAAEkAAH6AAG8AAGqAAFuAAAmAF9XAEKFAAACAFGpAENrAAAWAEnDAEQnAAAeAESHAAAGAEmbAEVRAADuAEldAEYPAAC4AEatAACGAEcvAACqAEexAACsAEgLAAAoAEiJAAC6AEkNAAC8AACoAACIAACMAEpHAAAGAFFnAFEbAFBdAEuRAADuAEwPAAC4AEyJAAC6AFAfAE1vAACqAE3tAACGAE_hAE6LAAAoAE8xAACsAE-NAAC8AACoAAB6AAD4AFDJAAC6AABWAAD6AAAmAFIHAAAGAFkDAFNnAFMrAADwAAAcAFjrAFibAFRRAADuAFTPAAC4AFVJAAC6AFhdAFYLAAAoAFgfAFftAFevAFdxAADyAAGQAAFwAAGOAAGgAAGaAAGeAAAcAF8rAF7bAFoRAADuAF6nAFrPAAC4AF5dAFuJAAC6AF4fAF3tAFyLAAAoAF2vAF1xAADyAAGQAAFwAAGOAAD4AABGAAFuAAD6AAAcAHzDAG6nAGBrAADwAGDHAAAGAGdFAGGpAAFuAGcbAGJRAADuAGbdAGMPAAC4AGOLAAAoAGQvAAEWAGStAAEaAGafAGVJAAC6AGXNAAC8AGZxAAEcAACoAADAAAC-AACcAG5pAG4bAGhPAAC4AGjRAADuAG3dAG2hAGnLAAAoAGptAAEaAG1fAGsJAAC6AG0jAGvNAAC8AGxvAAEWAGzxAAEcAACoAAH8AAIaAAH6AAG8AAGqAAAcAHWFAHVpAG-rAAJkAHAHAAAGAHUbAHDRAADuAHFtAAH2AHHPAAC4AHTdAHKLAAAoAHMJAAC6AHONAAC8AHQvAAH0AHSxAAHyAACoAACIAACMAAAUAHYHAAAGAHyrAHxpAHwbAHdPAAC4AHfRAADuAHvdAHuhAHjJAAC6AHlLAAAoAHttAHsfAHrvAHqxAADyAAJgAAJaAAIcAAJeAAH6AAG8AAGqAAAUAAHwAH1HAAAGAI3FAIYpAH5rAAJkAIXnAIWbAH9RAADuAITdAIAPAAC4AICJAAC6AISfAIFtAAH2AIRhAIILAAAoAIQjAILNAAC8AINvAAH0AIPxAAHyAACoAAHmAAB6AAD4AIVJAAC6AABWAAD6AAAmAI2rAI1bAIwdAIdRAADuAIfPAAC4AIhJAAC6AIvnAIufAIttAImLAAAoAIoNAAC8AIsvAIrxAADyAAD0AADMAAD2AAD4AAAUAI0nAIzPAAC4AABGAAAUAAD6AAEUAAFGANiVAK5XAJ-rAJVnAI-DAAAAAJAFAAACAJCpAAAUAJEHAACuAJGPAACyAJUtAJJLAACwAJLbAACMAJNJAAC0AJPfAACSAJRNAAC2AJTdAACIAACUAAGOAJ5pAJYFAAACAJaDAAAAAJqHAJdbAACcAJfhAAAqAJhJAADCAJjdAAC-AJltAAHQAJnLAADGAJpzAAHOAAIAAJsdAAC-AJ4vAJvbAACcAJxfAADOAJzLAADGAJ1JAADCAJ3NAADUAACUAADSAJ7DAAAAAJ9FAAACAAFuAKwHAKBFAAACAKDDAAAAAKZnAKGpAAAUAKYJAKXLAKKhAAAqAKMbAAFWAKOdAAAoAKQfAAFYAKStAAFiAKUvAAFeAKWxAAFkAADyAAAgAAIqAKvpAKcbAAFWAKuJAKtLAKghAAAqAKidAAAoAKkfAAFYAKsNAKntAAHQAKpvAADUAKrxAAHSAADyAAJKAADgAADeAAFuAKyDAAAAAK4nAK1FAAACAK3pAAAUAAAcAAAmAMnFALypALTrAK-nAAFcALADAAAAALCHAAAcALEPAAIoALGLAAAgALIbAAIyALStALLJAAIqALNNAAIsALPfAAI0ALRdAAIuAACUAAEkALtHALWnAAFcALYDAAAAALabAAFWALsJALrLALehAAAqALgdAAAoALifAAFYALkvAAFwALqNALntAAGOALpxAAGQAADyAADcAADgAADeALvDAAAAALxnAAFcAAAmAMmrAMNnAL2DAAAAAL4HAACuAL6bAACMAMMtAL9dAACIAL_fAACSAMBhAACKAMLvAMKxAMFJAAC0AMHLAACwAMJNAAC2AACUAACsAACqAACGAMPDAAAAAMlHAMSbAAFWAMkLAMVdAAAoAMXhAAAqAMjJAMafAAFYAMivAMhxAMgNAMftAACoAACGAADqAACsAACqAADoAADsAAAkAAAWANhHAMqDAAAAANEnAMtrAACuANDpAMwbAAFWANCPANBRANAJAM1hAAAqAM3fAAEQAM5dAAD8AM7tAAFiAM9vAAFeAM_xAAFkAADyAAFCAAIEAAICAAAWANgrANHbAAFWANfpANePANdRANcLANNhAAAqANbJANQfAAEQANSdAAAoANaNANZtANYvANXxAACoAAHaAAHeAAHcAAFAAAFCAAFEAAIEAAICAAFuAAIGAAAEARCDAPVnAOYrAN9XANopAAAeANqFAAACANsHAAAmANubAAEMANwLAADgAN8tANzfAAESAN1JAADeAN3dAAEAAN7NAN6vAADcAAFwAACUAAGOAOVFAOApAAFuAOCbAAEMAOEHAAAmAOGLAADgAOIdAAEAAOMfAOLtAAESAACGAOUvAOTxAOQJAADeAOSNAADcAACUAACsAACqAOXHAAAmAAAEAO2XAOxHAOcpAAAeAOeFAAACAOwJAOvLAOihAAAqAOkbAAFWAOmdAAAoAOofAAFYAOqtAAEkAOsvAADSAOuxAAEiAADyAAAgAAIqAOzFAAACAO1pAAAeAAAcAO6FAO5pAAFuAAAWAPUpAPTHAO-bAAFWAPSPAPRRAPQJAPPLAPEhAAAqAPGdAAAoAPIfAAEQAPKvAADSAPMtAAEkAPOxAAEiAADyAAFEAAFCAAIEAAICAAAEAAAWAPxFAPwrAPtpAPaXAAACAPcHAAAcAPebAAIyAPgPAAIoAPiLAAAgAPstAPlfAAI0APnJAAIqAPpNAAIsAPrdAAIuAACUAACiAPvXAAACAAAUAACYAQjXAQIpAQHrAP2bAACcAQGtAP5HAAHQAP7dAAC-AP9fAADAAP_hAACaAQBNAADEAQDJAADCAQFLAADGAACUAACiAACYAQiHAQhrAQMbAAFWAQgPAQPhAAAqAQfJAQSfAAFYAQeLAQVdAAAoAQdNAQctAQbvAQaxAACoAACkAACeAACiAAG6AAG0AAG4AAG2AACYAAFKARBHARArAQnbAAFWAQ_pAQ-PAQ9RAQshAAAqAQ8JAQvfAAEQAQ7LAQydAAAoAQ6NAQ5tAQ4vAQ3xAACoAACkAACeAACiAAFAAAFEAAFCAAIEAAICAAAUAACYAAAEATInASJXASIHARHFAAACARtpARQrARLbAACcARNdAAC-ARPJAADCAADkARUdARTLAAAoAAAyARsJARpRARoLARZfAAEQARnPARchAAAqARebAAEKARmNARhtAAHQARjvAADUARlxAAHSAADyAADmAABEAAAiARrbAAFWAAE4AABWASHrARwbAAFWASGRASFPASELAR1hAAAqAR3dAAAoASDJAR6fAAEQASCNASBtASAvAR_xAACoAAHqAAHsAAHuAADmAADkAAAyAABEAAE4AAJMAAAIATHFASopASnHASOrAAAcASmJASjRASiLASTdAAAoAShPASWhAAAqASYbAAEKASafAAEQASctAAGOASevAAFwASgxAAGQAADyAABEAAAyASlbAAFWAAE4AADkAAAIATGrATFHASsbAAFWATERASxdASwPAAD8AABEATDPATCLAS1hAAAqAS3fAAEQATBvATAxAS_JAS-NAS9tAACoAACGAADmAADkAACsAACqAAAiAABEAAE4AAAIAAAWAAFGATcrATXpATOFATNHAAAcAAAIATWXATVHATSbAACcATULAADGAAAyAAAIAAFGATbFATaXAAACAAAUAAFuAACYAjvlAcyVAW1nAUgrATjDAAB8AT_XATmFAAHiATopAAAUATqHAACWAT-tATtJAAB2ATvRAACEATxNAABqATzZAACYAT1LAABCAT3PAABUAT5bAACMAT7dAACIAT9fAACSAACUAAGOAUBZAACYAUdFAUEpAAFmAUctAUHbAACMAUJfAACSAULdAACIAUNHAACWAUPjAACQAURhAACKAUbvAUUNAABqAUaxAUXJAAB2AUZLAABCAACUAACsAACqAACGAUfHAACWAAAEAVoZAUjDAAB8AUrXAUmFAAHiAUopAAAUAUqHAAAQAAAcAVJFAUupAAFmAUwHAAAQAVIbAUzJAABYAU1NAABmAU3RAABsAVHdAVGhAU7LAAAuAU9PAABIAU_tAACiAVBvAACeAVFfAVExAACkAACoAADAAACaAAC-AACcAVLHAAAQAVnpAVmbAVPJAABYAVRRAABsAVTNAABmAVldAVkhAVXPAABIAVZLAAAuAVbtAACiAVjfAVijAVfvAACeAVhxAACkAACoAAH8AAIaAAH6AAG8AAGqAAAcAWOXAWJHAVsFAAHiAVuDAAB8AVwpAAAUAWIJAWFNAV0bAABkAV2jAABoAV4fAABiAV6vAADYAWELAV9hAAAuAV_dAAAwAWBtAAFqAWDxAAFsAADyAAAgAWHtAAFqAAIsAAIqAWLFAAHiAWNpAAAUAAAcAWSFAWRpAAFmAAAWAW0HAWzpAWWDAAB8AWcbAWbPAWaJAABkAAFCAAICAWyRAWxPAWwNAWhfAABiAWjhAABKAWljAABoAWnvAADYAWpdAABIAWvJAWstAAFqAWuxAAFsAADyAAFCAAFAAAICAAIEAAAWAAAEAZlDAXsrAW5ZAAEoAXRXAW8pAADWAW-HAACWAXAFAAFGAXCdAAEqAXQtAXFRAACEAXHJAAB2AXJLAABCAXLNAABqAXNbAAEuAXPfAAEwAACUAAGOAXpFAXUpAAFmAXWHAACWAXYdAAEqAXabAAEuAXotAXdfAAEwAXnvAXgNAABqAXmxAXjJAAB2AXlLAABCAACUAACsAACqAACGAXrHAACWAAAEAYuZAX1XAXwFAAFGAXypAADWAX0HAAAIAAAcAX3HAAAIAYRFAX6pAAFmAYQdAYPbAX-RAAE4AYALAAAiAYCvAAEyAYEPAABEAYGtAAE2AYOfAYJJAADkAYLNAADmAYNxAAE6AACoAADAAACcAAC-AYtpAYsbAYVRAAE4AYrdAYYPAABEAYaLAAAiAYctAAE2AYqfAYphAYgJAADkAYojAYjNAADmAYlvAAEyAYnxAAE6AACoAAH8AAH6AAIaAAG8AAGqAAAcAZKXAZFHAYypAADWAY0FAAFGAZEJAY3tAAFqAZDNAY6dAADmAY8vAADYAY-bAAD6AZAfAAD4AZCxAAFsAADyAAIsAAIqAZHFAAFGAZJpAADWAAAcAZOFAZNpAAFmAAAWAZkHAZjpAZSbAAD6AZiRAZhPAZgJAZXdAABGAZZfAAD4AZbtAAFqAZdvAADaAZfxAAFsAADyAAFCAAICAAIEAAAWAAAEAbRrAaYXAaBFAZqpAAFmAZsHAACWAZuZAAGYAZwbAAGUAaAtAZzPAABUAZ1NAABqAZ_vAZ4JAAB2AZ6LAABCAZ8fAAGSAZ-dAAGWAACUAADSAAEkAaXpAaEHAACWAaGZAAAWAaWtAaVvAaKNAABqAaMfAADAAaOJAAB2AaQLAABCAaSbAACcAaUdAAC-AACUAADSAAEkAAFuAaaHAACWAa0FAadpAAFmAazZAayvAaxdAawtAajJAAB2AalNAABqAavbAaoRAACEAaqLAABCAaufAatxAADyAAEiAAEmAAEgAAEkAAEeAADSAAAkAbQpAbPZAbOtAa5RAACEAbNbAbMvAa9JAAB2Aa_NAABqAbBPAABUAbLdAbKhAbFLAABCAbJfAbIxAADyAAEiAAIcAAH6AAG8AADSAAGqAAEkAAAEAAFuAcFXAcEHAbtFAbWpAAFmAbYZAAAEAbabAAGqAbcvAADaAbsJAbrNAbgdAAG8AbitAAFqAbqLAbpRAbmfAAIcAboxAAFsAADyAAJiAADgAADcAADeAcDpAbwZAAASAbyvAADaAb0bAAHKAcCJAcBNAb4dAAHGAcALAb7fAAHMAb9tAAFqAb_xAAFsAADyAADgAADcAADeAAFuAAAmAcbFAcIpAAFmAcaHAcZZAcMvAADaAcYNAcXJAcWLAcVbAcUdAcTfAACUAADOAAC-AACcAADgAADeAADcAAAWAAAmAcxpAcwHAcvZAcubAchvAADaAcjtAAFqActfAcsJAcrLAcqdAcpNAACUAADcAAIMAADgAADeAAIeAAIYAAIGAAAmAAFuAfgrAefXAdSFAc3pAAFmAc5ZAAGYAdPDAc8nAAB8Ac-HAACWAdAbAAGUAdOtAdDPAABUAdFNAABqAdHfAAGSAdJJAAB2AdLLAABCAdNdAAGWAACUAACiAdRHAACWAAAIAdupAdVHAACWAdrDAdYZAAAWAdanAAB8AdcbAACcAdqtAdpvAdgNAABqAdifAADAAdkdAAC-AdmJAAB2AdoLAABCAACUAACeAACiAdtZAAAWAAAIAdwHAACWAeIDAdznAAB8AeHZAeGtAd3JAAB2AeFbAd6RAACEAeEvAd9NAABqAeDdAeCfAeBxAADyAAGQAAGgAAGaAAFwAAGeAAGOAAFKAeenAedZAectAeNJAAB2AePRAACEAebbAeafAeTNAABqAeZdAeYvAeXxAADyAAGQAAFwAADmAAD4AAD6AAGOAAAIAAFuAehHAACWAfBFAeoDAelnAAB8AenpAAFmAAAUAeqpAAFmAfAZAe_nAe-tAevJAAB2AexNAABqAe9dAe0RAACEAe8fAe7bAe6vAe5xAADyAAD0AADMAAD6AAD4AADmAAD2AAAUAAAIAffDAfEnAAB8AfeZAfdpAfctAfJRAACEAfbbAfMJAAB2AfOPAABUAfadAfZhAfYvAfTNAABqAfXfAfWxAADyAAJgAAIcAAJaAAH6AAG8AAGqAAJeAAAUAAAEAAFGAhADAfjnAAB8AgjXAgiZAf9FAfoHAAAEAfqpAAFmAf8bAftRAAIEAfvtAAHYAfxPAAICAfzNAAFAAf1JAAFCAf3LAAFEAf5vAAHWAf7xAAHUAACoAACMAgPpAgAHAAASAgCtAACGAgEvAACqAgObAgHxAACsAgJJAAHCAgLLAAG-AgNNAAHEAACoAACMAghHAgStAAFqAggJAgfNAgWvAADYAgeLAgdbAgcdAgbfAACUAACSAACIAACMAAAgAAIsAAIqAAAcAACYAgnFAgmpAAFmAAAUAg_HAg-ZAg9pAg8PAgttAAFqAg7bAg6JAg5NAgyvAADYAg4fAg3LAg2dAACUAACIAAIgAACSAAImAAIkAACMAAIiAAAUAACYAAHwAjgnAh9pAhgHAhdXAhGZAAASAhIFAAFmAhKdAAHGAhcJAhNbAAHKAhbRAhaLAhRvAADaAhZPAhUfAAHMAhWtAAFqAhYxAAFsAADyAABEAAAiAAE4AABWAhfFAAFmAAFGAh8ZAh5XAhkFAAFmAh4bAhnJAAHCAh3dAh2fAhrvAACqAhtxAACsAhvtAACGAh1jAhyLAAG-Ah0NAAHEAACoAAHmAAD4AABWAAD6Ah7FAAFmAAFGAAAIAjLFAi4XAibHAiCZAAAEAiEdAAG8AiaJAiXRAiIbAAGqAiWLAiVPAiMhAAH6AiOtAAFqAiQvAADaAiSfAAIcAiUxAAFsAADyAABEAAAiAiZbAAGqAAE4AABWAi3ZAi2bAifRAAIEAihJAAFCAi1dAikPAAICAi0fAintAAHYAizhAiyjAirNAAFAAitLAAFEAivvAAHWAixxAAHUAACoAAHmAAB6AAD4AABWAAD6AAAIAjKHAjJZAjIdAi9vAADaAjHfAjGbAjFJAjELAjDNAACUAADMAADIAADQAACcAADOAAC-AAAWAAEUAjfXAjeHAjdZAjcdAjRtAAFqAjbbAjaJAjZNAjYfAjXLAACUAAAgAAJAAAIsAAIqAAI8AAI2AAJMAAAcAAFGAjqXAjpZAjoHAjlFAAAEAjnpAAASAAFuAAAmAACYAjuFAjtpAAFmAAAUAAFGAqfFAnaXAlnZAksVAj1DAAFGAkRnAj4rAACYAj6HAAAEAj8pAAAUAkQbAj_RAAIEAkBPAAICAkDtAACiAkFvAACeAkPfAkIJAAFCAkKLAAFEAkMNAAFAAkOxAACkAACoAAFIAAFOAkTHAAAEAkrrAkWpAAAWAkqbAkZRAAIEAkbPAAICAkpvAkeJAAFCAkgLAAFEAkodAknfAkmtAklxAADyAAEiAAEkAAGAAAF6AADSAAF-AAAmAlKDAlJnAkwrAAIGAkyHAAAEAk0pAAFuAlIbAk3RAAIEAk5vAAHeAk7PAAICAk9LAAFEAk_tAAHcAlHfAlCJAAFCAlENAAFAAlGxAAHaAACoAAFIAAFOAAAKAlMHAAAEAlmrAlPpAAAWAllbAlSRAAIEAlknAlVPAAICAlXJAAFCAljfAlidAlhtAlcNAAFAAlgvAlfxAADyAAJIAAF0AAJEAABGAAD4AAAKAAD6AAHoAnZrAmgVAmDnAlsDAAFGAlupAAAUAlwHAAHwAlybAACMAmCtAl1fAACSAl3PAAIiAmBvAl6JAAIkAl8LAAIgAl-NAAImAmAdAACIAACUAADKAAE-AmFDAAFGAmfHAmIpAAAcAmKbAAGqAmePAmdtAmcvAmPdAAG8AmRhAAH6AmbJAmUjAAH8AmaLAmZNAmYxAACoAAE8AAGoAAGiAAGmAADKAAE-AAGkAAAMAm4DAm3nAmkpAAFuAmmbAAIYAmoHAAAmAm2vAm1tAmsfAAIeAmuLAADgAmwdAAIMAmyJAADeAm0NAADcAACUAAE-AADKAAAKAnYHAm7pAAAcAnXnAm-bAAGqAnWRAnBdAAG8AnVPAnULAnTtAnGfAAIaAnSvAnJhAAH6AnRJAnMjAAH8AnQNAnPxAACoAAE8AADmAADkAADKAAE-AAAiAABEAAE4AAAKAAAIAAAaAqepAo9rAoiVAn3DAngnAAFuAniZAAJMAnkHAAAcAnmdAAI2AnobAAI8An2tAnrfAAJAAn1vAnuhAAI4AnwJAAIqAnyLAAAgAn0NAAIsAACUAADKAAE-AoNnAn6ZAACYAn8HAAAcAoMtAn_bAACMAoBfAACSAoLvAoEJAAIqAoGLAAAgAoINAAIsAoKdAACIAACUAADKAAE-AoPHAAAcAohZAogvAoTJAAIqAoftAoWLAAAgAoebAoddAocfAobxAADyAAEiAAGAAAF6AAF-AAEkAADSAAAMAomDAolnAAFuAAAKAooHAAAcAo8nAo7ZAosJAAIqAo6fAo5tAowNAAIsAo4dAo3bAo2vAo1xAADyAAJIAAF0AAD6AADmAAJEAAD4AAAIAAAKAqFVApcDApbZApCnAAFuApEHAAAIApabApHRAAE4ApZdApKLAAAiApMPAABEApOtAAHuApQvAAHsApYfApTJAADkApVNAADmApXxAAHqAACoAAFIAAFQAAFOAAAaApynApxZApgHAAFKApwbApjtAACiAplvAACeApvfApoJAAG4ApqLAAG0ApsNAAG6ApuxAACkAACoAAFIAAFOAAAaAqEHAqDZAqCbAp3vAAFwAqBJAqALAp_fAp-NAp9dAACUAAFQAADcAAFyAADgAADeAAFOAAAaAAAmAqJDAqInAAFuAAAKAqdnAqcHAqbZAqadAqZbAqQvAAFwAqYfAqXJAqWLAqVNAACUAAF0AAF4AAF2AAFyAAFOAAFQAAAaAAHoAAAKAAAOAwDXAtmpAsBDArWVAq5rAqmnAAAUAqoZAAAWAqqHAAEUAqsdAAC-AqubAACcAq4vAqxfAADOAqzJAADQAq1LAADIAq3NAADMAACUAADKArVZAq8nAAAUAq-HAAAIArUdArBvAACqArTbArERAAE4ArGLAAAiArIxAACsArKPAABEArMtAACGArSfArPJAADkArRNAADmAACoAAFIAAFOAAFQAAAaAsAnArrrAraZAAAWArcHAAAmArebAACcArqvArhdAAC-ArjLAADgArlfAADOArnJAADeArpNAADcAACUAADKAr_ZAruHAAAkArwvAACqAr-dArzLAADsAr1tAACGAr9fAr4xAADiAr6JAADoAr8NAADqAACoAAFIAAFQAAAaAAAKAsxVAsEnAAAUAscrAsHZAAAWAsbHAsavAsLbAACcAsZLAsYtAsPfAADAAsXxAsSdAAC-AsWJAsVNAACoAAGoAAGmAAE8AAE-AAGiAADKAAAMAswZAsvHAsubAshvAACqAstLAssdAslxAACsAsrfAsqJAspNAACUAADcAADeAAFyAAFQAADgAAFOAAAmAAAaAtPrAs0ZAAAWAtOnAtNHAs4dAAC-AtMvAs7bAACcAtLRAtKLAtJPAtItAtBfAADAAtHJAtGNAtFxAACoAAE8AADmAADkAAE-AABEAAAiAAE4AADKAAAIAAAKAtlnAtkZAtjHAtidAthbAtWvAACqAtgfAtZxAACsAtfJAteLAtdNAACUAAF0AAF4AAF2AAFyAAFOAAFQAAHoAAAaAAAKAvGHAudDAuGVAtrZAAAIAuFrAtunAAAmAtwbAAD6AuEJAtzdAABWAt1fAAD4AuDvAuCtAt5jAAHmAt7hAAHkAuBLAuANAt_xAACoAAE8AAGyAAGsAAE-AADKAAGwAAAaAucnAuJrAAAmAubZAuMtAAEkAuOvAADSAuafAuZJAuYLAuXNAuWbAuVdAACUAAFQAAFOAAIsAAAgAAIqAAFIAAAaAAAKAvFVAuyZAuxnAuirAACYAuwbAultAACiAuvfAuuJAutLAusNAurdAACUAAFQAAIsAAAgAAIqAAFIAAFOAAFuAvErAvDnAvCtAu3bAACMAvBvAvAJAu_LAu-NAu9xAACoAAE8AAGyAAGsAAGwAADKAAE-AAFuAAAaAAH4Av6DAv5ZAviVAvhrAvMnAACYAvOJAADkAvgbAvRRAAE4AvfdAvULAAAiAvWPAABEAvefAvdtAvcvAvbxAADyAAGQAAFwAAGOAAGIAAGCAAGGAAAcAv4rAv3nAvmJAADeAv2bAv1vAvqNAADcAvsLAADgAv0dAvzfAvytAvxxAADyAAGQAAGOAAGIAAGCAAFwAAGGAAAKAAAcAAAYAwCVAwBnAwAZAv_rAACYAAAcAAAYAAFuAAH4Ax5HAxKrAwrDAwoVAwJZAAAIAwLnAAAmAwNbAAD6AwnpAwmRAwlJAwSdAABWAwUfAAD4AwkPAwjtAwivAwZhAAB6AwbjAAHmAwhLAwgNAwfxAACoAAE8AAFAAAFEAADKAAE-AAICAAFCAAIEAAAOAwqnAAAmAAAKAwxZAwwVAwvnAACYAAHgAAFGAxJVAxInAxHpAw2bAACMAxGRAxFtAxEPAxDvAxCJAxBLAxANAw_xAACoAAE8AAFAAAFEAAFCAADKAAICAAE-AAIEAAAOAAHgAAFGAxiDAxhZAxOVAAAIAxgnAxfpAxebAxTtAAEkAxdfAxcJAxbLAxaNAxZdAACUAAFQAAFMAAFUAAFSAAFIAAFOAAAOAAAKAAAaAx4VAx3ZAx2nAx1pAx0bAxptAACiAxzfAxydAxxJAxwLAxvNAACUAAFMAAFUAAFSAAFQAAFIAAFOAAAOAAHgAAAaAAFGAy9pAy0DAyzrAyaVAyZZAyAnAACYAyYdAyDJAABWAyHRAyGbAAE4AAGqAyXbAyKLAAAiAyMPAABEAyWhAyVfAyUtAyTvAySxAADyAAJWAAJOAAJSAAIcAAH6AAGqAAG8AAAEAyynAyxZAywbAyvvAygJAADeAyiNAADcAyudAyttAymLAADgAyoRAAJiAysfAyrxAADyAAJWAAIcAAJSAAG8AAJOAAGqAAAEAAAKAAH-Ay8nAy7VAy6ZAy5rAACYAAH-AAAEAAFGAAHgAAAOBSgTBCPlA7gFA19XA0IHAzFpAAAOAzPDAzInAAHgAzKVAAFGAzMZAAAEAzOrAAH-AACYAzRrAAH-AzrVAzUnAAAKAzWZAAAEAzYbAAGqAzavAAJOAzqJAzpNAzedAAG8AzgtAAJSAzoLAznRAzkfAAIcAzmxAAJWAADyAAJiAADgAADcAADeAztZAAAEA0HnAzwdAAG8A0GJA0DRAz0bAAGqA0CLA0BPAz4hAAH6Az6fAAIcAz8tAAJSAz-vAAJOA0AxAAJWAADyAABEAAAiA0FbAAGqAAE4AABWAACYA04rA0hDA0MVAAFGA0OZAAAaA0QnAAHgA0SpAAAOA0UbAAFOA0gtA0XfAAFIA0ZdAAFQA0bJAAFSA0dLAAFUA0fNAAFMAACUAACiA0jZAAAaA03VA0mnAAAKA0opAAAOA0qbAAFOA02tA0tfAAFIA0vJAAFSA0xLAAFUA0zNAAFMA01dAAFQAACUAAEkAAAIA1YDA1TZA08VAAFGA0-nAAHgA1ApAAAOA1SbA1DRAAIEA1FtAAE-A1HPAAICA1JvAADKA1LJAAFCA1NLAAFEA1PNAAFAA1RxAAE8AACoAACMA1VVAAFGA1XnAAHgAACYA1cVA1bnAAAKAAAmA18ZA17nA16bA1hpAAAOA1jRAAIEA1lJAAFCA15dA14fA1pPAAICA1rtAAE-A1tvAADKA13hA12jA1xLAAFEA1zNAAFAA11xAAE8AACoAAHmAAB6AAD4AABWAAD6AAAmAAAIA4bpA28HA2JDA2CVAAH4A2EnAAFuA2GZAAAYA2IrAAAcAACYA2LZAAAYA2jVA2OrAAAcA2QnAAAKA2iJA2TbAAGGA2VvAAFwA2hNA2gLA2ZdAAGCA2bfAAGIA2dtAAGOA2fxAAGQAADyAADgAADcAADeA2lrAAAcA27nA26JA2pbAAGGA25RA2sdAAGCA24LA23PA2wfAAGIA2ytAAGOA20vAAFwA22xAAGQAADyAABEAAAiAAE4AADkAACYA3mDA2_VAAH4A3TZA3CrAAAaA3EnAAFuA3GtAAE-A3SbA3JvAADKA3LJAAGwA3NLAAGsA3PNAAGyA3RxAAE8AACoAACMA3VnAAFuA3lrA3YbAAFOA3ktA3bfAAFIA3dJAAIqA3fLAAAgA3hNAAIsA3jdAAFQAACUAACiAACYA3-VA3pnAAAKA39rA3sZAAAaA38tA37vA3wfAAFIA3yJAAIqA30LAAAgA32NAAIsA34bAAFOA36dAAFQAACUAADSAAEkAAAmA4aZA4BrAAAaA4ZnA4YbA4FJAAGwA4XdA4WfA4JvAADKA4LtAAE-A4VjA4UhA4PLAAGsA4RNAAGyA4TxAAE8AACoAAHkAAHmAAD4AABWAAD6AAAmAAAIA6BDA5SVA41rA4gnAAAKA4iZAAAaA4kHAAHoA4mdAAFQA4obAAFOA40vA4rfAAFyA4zxA4uJAAF2A4wLAAF4A4yNAAF0AACUAACsAACqA5RZA44nAAAKA46HAAAIA5QdA49vAADKA5PbA5ARAAE4A5CLAAAiA5EPAABEA5GtAAE-A5OfA5JJAADkA5LNAADmA5NxAAE8AACoAADAAACcAAC-AAAWA6AnA5prA5WZAAAaA5YHAAAmA5abAAFOA5ovA5dLAADgA5fdAAFQA5nxA5ifAAFyA5kJAADeA5mNAADcAACUAACsAACqA5_ZA5sHAAAMA5uvAADKA5-bA5xLAAGiA5ztAAE-A59fA52xAAE8A58dA55JAAGmA57NAAGoAACoAAC-AADAAACcAAAWAAAUA6tVA6EnAAAKA6arA6HZAAAaA6ZHA6YvA6LdAAFQA6XLA6WtA6PfAAFIA6VxA6UJA6TNAACoAADqAADoAADiAACGAADsAACqAAAkA6sZA6rHA6qbA6fvAADKA6pdA6oLA6nfA6mJA6lNAACUAADcAADeAADOAADgAAC-AACcAAAmAAAWA7LrA6wZAAAaA7KnA7JHA60dAAFQA7IvA63bAAFOA7HRA7GLA7FxA7EPA7DtA6-fAAFIA7CJA7BNAACoAADmAADkAACGAABEAACsAAAiAAE4AACqAAAIAAAUA7fnA7eZA7dHA7cdA7bbA7SvAADKA7afA7ZJA7YLA7XNAACUAADMAADIAADQAADOAACcAAC-AAEUAAAWAAAUA-mXA7jpAAAOA9FrA7-VA77DA7onAAAKA7qHAAHoA7sZAAAaA7udAAFQA7wbAAFOA76vA7zfAAFyA71JAAF2A73LAAF4A75NAAF0AACUAAFwA79nAAAKAAFuA8oDA8TnA8CHAAAmA8EZAAAaA8GbAAFOA8SvA8JJAADeA8LLAADgA8NfAAFyA8PNAADcA8RdAAFQAACUAAFwA8VZAAAaA8nHA8YbAAFOA8mtA8lvA8cfAAFIA8kJA8jLA8iNA8hxAACoAACkAAG6AAG0AAG4AACeAACiAAFKA8qZAAAaA9EnA9DHA8ubAAFOA9CRA8xdAAFQA9BLA9APA8_tA8-vA83fAAFIA89JA88NA87xAACoAAHqAADmAADkAAHsAAHuAABEAAAiAAE4AAAIAAFuA9hVA9eDA9dHA9KnAAAKA9MZAAAIA9cJA9PfAAD4A9RtAAJEA9bNA9UdAADmA9WbAAD6A9YvAAF0A9axAAJIAADyAAIsAAIqAAAcA9gnAAAKAAFuA-NDA94nA93HA9mZAAAMA9ovAADSA92JA9rtAAEkA91LA9ubAAF-A9wdAAF6A9yfAAGAA90xAAEiAADyAAAgAAIqAAAcA-MZA-LHA98tAAE-A-KbA-JfA-AvAADKA-IJA-HLA-GNA-FdAACUAACIAAIsAAAgAAIqAACSAACMAAAcAACYA-lnA-kZA-jHA-idA-hbA-UtAAE-A-gfA-XvAADKA-fhA-eJA-dLA-cNAACUAAIsAAAgAAIqAAI4AAJAAAI8AAI2AAAcAAJMAAFuBAaZA-prAAAaA_jVA_MDA-tHAAAIA_LpA-wnAAAKA_KbA-zRAAE4A_JdA-2PAABEA-4LAAAiA-6tAAE-A_IfA-9vAADKA_HhA_AJAADkA_GjA_DNAADmA_FxAAE8AACoAAH8AAH6AAIaAAG8AAGqAAAcA_OnAAAKA_ipA_hbA_gHA_TvAADKA_VtAAE-A_ffA_eLA_ddA_cJA_bNAACUAADcAADeAAIMAADgAAIeAAAmAAIYAAFuBABnBAADA_nHAAAMA__pA_-bA_rPAAGkA_ttAAE-A_vvAADKA_9dA_8hA_zJAAGmA_7jA_2LAAGiA_4NAAGoA_6xAAE8AACoAAH8AAH6AAG8AAGqAAAcAAFGBAZDBAYpBAXHBAWbBAHtAAE-BAVfBAUPBALvAADKBATJBASLBARNBAQdAACUAACIAAImAAIgAAIkAAIiAACSAACMAAHwAAAUAAFGBBWVBA5DBA4HBAfrAAHoBA3pBAibAAD6BA2RBAlnAAAKBA1PBA0JBApfAAD4BArdAABGBAttAAJEBAzNBAwvAAF0BAyxAAJIAADyAAFAAAFCAAICAAIEAAAWAAAEBA7nAAAKBBVrBBUHBBTpBBAbAAFOBBSRBBRvBBQPBBPLBBOtBBHfAAFIBBNJBBMNBBLxAACoAAHaAAFAAAFCAAHcAAFEAAICAAHeAAIEAAFuAAAEAAIGBCODBBznBByHBBbrAAAmBBxpBBebAAF-BBwRBBvPBBivAADSBBuJBBtLBBmdAAF6BBofAAGABBqtAAEkBBsxAAEiAADyAAFEAAFCAAICAAIEAAAWAAAEBCNrBCMHBCLpBB4bAAFOBCKRBCJPBCItBCHvBB-fAAFIBCGJBCFLBCENBCDxAACoAACkAAFAAAFEAAFCAACeAACiAAICAAIEAAAUAAAEAACYAAFGBJNVBGgrBFBDBCinBCZXBCWFAAFGBCYpAAAUAAFmBCbZAACYBCdHAAAmBChFBCgpAAFuAAASAAAEBEGpBC5FBCmXAAFGBCoHAAAcBCqZAAJMBCsdAAI2BC4tBCvbAAI8BCxJAAIqBCzNAAIsBC1fAAJABC3LAAAgAACUAAFqBDNXBC8HAAEUBC-ZAAAWBDAdAAC-BDMvBDDfAADOBDFbAACcBDHJAADQBDJLAADIBDLNAADMAACUAADaBDrHBDQZAAAIBDSbAAD6BDqRBDpJBDWdAABWBDoPBDZfAAD4BDntBDchAAB6BDejAAHmBDmNBDlLBDkvBDjxAACoAAHUAAHWAAFEAAFAAAHYAAICAAFCAAIEBEFZBEEdBDvJAABWBDzRBDybAAE4AAGqBEDbBD2LAAAiBD4PAABEBEChBEBtBEAvBD_fBD-xAADyAAFsAAIcAADaAAFqAAH6AAGqAAG8AAAEBEkHBEJZAAAIBENXBEMFAAFGAAFmBEjFBEQbAAD6BEiJBETdAABWBEVfAAD4BEhvBEgxBEftBEajAAHmBEeLBEdNAACoAAHEAAG-AACGAACsAACqAAHCAAFmBEoXBEnFAAFGAAFmBFAZBE_FBE-dBEtJAABWBE9bBEwRAAE4BEyLAAAiBE8vBE1PAABEBE7fBE6tBE5xAADyAAFsAAFqAAHMAADaAAHKAAHGAAFmAAASBGfnBFgXBFdFBFGHAAHwBFIZAACYBFKpAAAUBFMPAAIiBFctBFPbAACMBFRJAAIkBFTNAAImBFbvBFWfAACSBFYLAAIgBFadAACIAACUAADYAAFqBFfpAAAUAAFmBFiZAACYBGIFBF3pBFmHAAAcBF2tBFpJAAIqBFrNAAIsBF1vBFuLAAAgBFwbAACMBFydAACIBF0fAACSAACUAADYAAFqBGHHBGGtBGFvBF8bAACMBGExBGDJBGCLBGBNAACoAAHEAAG-AAHCAACsAACqAACGAAASBGeHBGdpBGMbAACMBGcRBGbtBGaPBGZNBGYJBGXLBGWvBGVxAACoAAHUAAHWAAFEAAFCAAFAAAICAAHYAAIEAAFmAAAEAAB8BHiXBHhHBHCFBGlDAAFGBHBnBGoZAAAEBGqpAAAUBGstAAJeBHARBGvbAAGqBG_JBG-PBGzdAAG8BG1hAAH6BG3vAAJaBG9NBG6fAAIcBG8xAAJgAADyAABqAABUAAB2AACEAAB8BHcDBHbpBHGZAAAIBHInAAAUBHKtAAD2BHaJBHZNBHOdAADmBHYRBHRfAAD4BHTbAAD6BHVvAADMBHXxAAD0AADyAACEAABqAAB2AAFmBHgnBHfpAAAUAAFmAAB8AACWBIwFBIVpBIUHBH9DBHonAAFuBHqZAAAIBHstAAGOBH8JBH7RBHwbAAD6BHyfAAD4BH6NBH1dAADmBH3vAAFwBH5xAAGQAADyAABqAACEAAB2BITnBIAZAAFKBICtAAGOBISJBIFbAAGeBIRRBIIvAAFwBIQNBILdAAGaBINfAAGgBIPxAAGQAADyAABqAACEAAB2AAB8AACWBIvHBIaDBIZZAAAIAAAWBIuZBItnBIsbBIftAACiBIhvAACeBIrNBIqfBIpdBIoJBInLAACUAABCAAB2AAC-AADAAABqAACcAAB8AAAWAACWBJMpBJLZBI2DBI1HAAAIAACWBJKnBJJHBJIbBI7tAACiBJHPBJGNBJFfBJEJBJDLBJCdAACUAAGWAABCAAB2AAGSAABqAABUAAGUAACWAAB8AAGYAAFmBPLnBMcDBKxrBJ-XBJpFBJUpAAFuBJWHAAAmBJYZAAIGBJabAAIYBJovBJntBJefAAIeBJgJAADeBJiLAADgBJkdAAIMBJmNAADcAACUAAFqAADaBJ9pBJsHAAAmBJuZAAAWBJ8vBJxNAADcBJzJAADeBJ1LAADgBJ3bAACcBJ5dAAC-BJ7fAADOAACUAADaAAFmBKAHAAAmBKYFBKDpAAFuBKXZBKWvBKVbBKIJAADeBKKNAADcBKUdBKNLAADgBKTfBKStBKRxAADyAAFsAAFqAAHMAAHGAAHKAADaAAASBKwpBKvZBKubBKtvBKeJAADeBKgNAADcBKsdBKrtBKkLAADgBKmRAAJiBKqfBKpxAADyAAFsAAIcAAFqAAG8AADaAAGqAAAEAAFmBLrXBLqHBLRFBK2pAAFuBK4ZAAAEBK6tAAEkBLQRBK9bAAGqBK_vAADSBLPJBLONBLNPBLEdAAG8BLGhAAH6BLMLBLJfAAIcBLLxAAEiAADyAABCAABUAABqAAB2AACEBLppBLUZAAAkBLWvAADSBLYdAAEeBLatAAEkBLoJBLnNBLebAAEgBLmRBLlLBLifAAEmBLkxAAEiAADyAABCAACEAABqAAB2AAFmAACWBMDFBLupAAFuBMCHBMBZBLytAAEkBL0vAADSBMANBL_fBL-JBL9LBL8bBL7dAACUAAC-AACcAABCAAB2AADAAABqAAAWAACWBMbpBMaHBMZZBMYbBMJtAAEkBMXPBMWNBMNvAADSBMVJBMULBMTfBMSdAACUAAGWAAGSAABCAAB2AABqAABUAAGUAAGYAACWAAFmBOWrBNVZBM6XBM3FBMiHAAAEBMkpAAAWBM2bBMnRAAIEBMpPAAICBMrJAAFCBM1dBM0fBMztBMyvBMxxAADyAAFsAADaAAFqAAD4AABGAAD6BM5pAAAWAAFmBNAHBM_FBM-pAAAcAADWAAFGBNUpBNTFBNEJAAIqBNStBNHNAAIsBNRdBNQvBNPbBNOfBNNxAADyAAFsAAD4AAD6AADYAADmAAFqAAFGAADWBOPXBOOHBN1FBNapAAAcBNcbAAGqBN0RBNfdAAG8BNzPBNyLBNxtBNkfAAIaBNmhAAH6BNwJBNpjAAH8BNvNBNuvBNtxAACoAAE6AAEyAADmAADkAAE2AAAiAABEAAE4BONpBN4dAAC-BN6bAACcBOMRBOLLBOKvBOJPBOItBOBfAADABOHJBOGNBOFxAACoAAE6AADmAADkAAE2AABEAAEyAAAiAAE4AAFmAAAIBOVFBOUpBOTHAAAcAAAIAADWAAFGBPKZBOzXBOcFBObHAAAEAACWBOypBOxHBOwdBOvbBOitAACGBOufBOlvAACqBOtNBOoxAACsBOsJBOrLAACUAABCAAB2AABqAAEwAAEuAAEqAACWAAFmBPJpBPIHBPHFBPGdBO5tAAGOBPFRBPEJBPDLBPCNBPBbBPAfAACUAAEwAAEuAABqAABCAAB2AACEAAEqAAFGAACWAADWAAEoBRhrBQaZBP1XBPyFBPRHAAAEBPTpAAAWBPxDBPsbBPXRAAIEBPZPAAICBPbNAAFABPrfBPqhBPpjBPovBPndBPiJAAFCBPmtBPlxAADyAAFsAAFqAABIAADYAABoAABKAABiBPuPAAICBPwJAAFCAABkAAB8BP0pAAAWAAFmBP7HBP6FBP5pAAAcAAAUAAHiBQZFBQYDBQXpBQAJAAIqBQENBQDtAAIsAAFqBQWbBQVjBQUfBQTvBQKLAAAgBQShBQRdBQQtBQPxAADyAAFsAAFqAAAwAAAuAADYAABiAABoAABkAAAUAAB8AAHiBRgDBRZXBQ8FBQ7HBQgpAAAcBQibAAGqBQ6JBQ5RBQ4NBQndAAG8BQphAAH6BQ3PBQ2LBQ1tBQufAAIaBQwjAAH8BQ0vBQzxAACoAACkAACeAACiAAAuAABIAABmAABsAABYAAAQBRYpBRXHBRAbAACcBRWJBRVNBRURBRFdAAC-BRHhAACaBRTLBRSPBRRtBRQvBRNfAADABRPxAACoAACkAACeAACiAABIAAAuAABsAABmAABYAAAQAAFmBRfFBRepBRdHAAAcAAAQAAAUAAHiAAB8BSfDBSEXBSDZBRoFBRnHAAAEAACWBSCpBRrtAACGBSBbBSAfBR_dBR-HBR9jBR8hBRzvAACqBR7NBR2xAACsBR6JBR5LAACUAABCAAB2AABqAACKAACQAACWAACIAACSAACMAAFmAACYBSeFBSdpBScHBSJtAAGOBSbJBSaRBSZNBSYZBSXLBSWPBSVbBSUdBSTfAACUAACSAACIAACMAABUAABCAACYAABqAACEAAB2AACWAAAUAAHiAAB8BkAlBdHZBYeVBU_DBS6nBSnrAACYBStpBSqFAAFuBSsXAAAUAAACBS3FBSwXAAFGBSyHAAAIBS2bBS1LAAAyAADGAACcBS5HAAAIAAAcBT6XBS9FAAFGBTdpBTArAAAWBTCHAAAIBTcbBTFRAAE4BTZdBTIPAABEBTKLAAAiBTYhBTXfBTOvAACqBTQxAACsBTSJAADkBTUNAADmBTWtAACGAACoAAEQAAAqBTbPAABEAAD8AAFWBTfHAAAIBT5rBTiJAADkBTmRBTlbAAE4AAFWBToLAAAyBT4dBTrPAABEBT3hBT2bBT1fBT0tBTzvBTyxAADyAAGQAAFwAAGOAAEQAAEKAAAqAAAoAAAcBT8HAAAIBU-FBUZpBUArAAJMBUYbBUDRAAE4BUFPAABEBUHLAAAyBUXhBUWdBULJAADkBUVfBUONAADmBUQtAAHuBUSvAAHsBUUxAAHqAACoAAEQAAAoAAAqAAFWBU3rBU0dBUdJAABWBUhRBUgbAAE4AAFWBUjLAAAiBUzfBUmPAABEBUyhBUxbBUqNAADmBUwtBUvvBUuxAADyAAHSAADUAAHQAAEKAAAqAAEQBU2LAAAyAAAoBU9bBU8dBU7JAADkAADCAAC-AACcAAACBWtnBWSFBVhXBVEHAAAEBVGrAACYBVgbBVJpAAAUBVLPAAICBVNRAAIEBVfhBVQJAAFCBVefBVTLAAFEBVddBVWNAAFABVYtAACiBVavAACeBVcxAACkAACoAAAoAAEQAAAqAAFWBV9pBVkHAAFKBVmrAACYBV8bBVpPAAG2BV7hBVsJAAG4BV6fBVvLAAG0BV5dBVyNAAG6BV0tAACiBV2vAACeBV4xAACkAACoAAAoAAFYAAAqAAFWBV_rAACYBWRbBWCtAACiBWQHBWPdBWOfBWNhBWMNBWLJBWKLAACUAADGAADCAADEAACaAADAAAC-AAHQAACcBWUrAACYBWYpBWXXAAAUAAACBWsXBWrHBWqbBWpPBWoLBWftAACiBWnfBWmJBWlNBWkdAACUAAIuAAIsAAIqAAI0AAAgAAIoAAIyAAAcAAACBXrrBXOXBXLFBWypAAAWBW0HAAAEBXKbBW3PAAICBW5RAAIEBW7JAAFCBW9LAAFEBXJhBXIdBXHfBXGvBXFtBXExAADyAAEiAAEkAADSAAEQAAAoAAAqAAFWBXNpAAAWAAFuBXUHBXTFBXSpAAAcAAAeAAACBXqpBXpFBXYJAAIqBXaLAAAgBXohBXnbBXmdBXlfBXktBXjvBXixAADyAAEiAADSAAEkAAFYAAAoAAFWAAAqAAACAAAeBYHXBXwFBXvHAAAEAAAmBYGpBYFbBYEHBYDLBYCdBX_fBX4vAACqBX6xAACsBX-JBX9NAACUAADcAADeBYBtAACGAAESAAEAAADgAAAmAAEMAAFuBYdpBYcFBYbHBYabBYZLBYOtAAGOBYYfBYXJBYWdBYTNAACUBYVvAAFwAADcAAEAAADeAAESAADgAAEMAAAmAAACAAAeBbIXBZbFBYiHAAAEBZaDBZBnBYmrAAIGBZAbBYppAAFuBYrPAAICBYtRAAIEBYvLAAFEBY_hBYyJAAFCBY-fBY9dBY2NAAFABY4tAAHcBY6vAAHeBY8xAAHaAACoAAAoAAEQAAAqAAFWBZZrBZEpAAAWBZYbBZHPAAICBZJRAAIEBZLJAAFCBZXhBZWfBZVdBZUtBZTvBZSxAADyAAFkAAFeAAFiAAD8AAEQAAAqAAFWAACuAAAABaRpBZerAAAWBZ4nBZ3DBZiHAAAkBZ2bBZlLAADsBZ1dBZ0hBZpJAADoBZzfBZsvAACqBZuxAACsBZwNAADqBZytAACGAACoAAFYAAAqAAAoAAFWAAAABaQDBaPHBaObBZ9tAACGBaNdBaMfBaLhBaCvAACqBaExAACsBaKJBaJLBaINAACUAAC2AACwAAC0AACKAACSAACIAACMAACuAAAABaxrBaYHBaXDBaWnAAAmAAFcAAAABawnBavDBaubBadJAADeBafLAADgBathBasdBarfBaqvBalNAADcBaptBaoxAADyAAGQAAGOAAFwAAFYAAAoAAAqAAFWAAAAAAFcBbHnBbGDBbFHBbEPBbDLBbCbBa5tAAEkBbBJBbANBa_fBa-dAACUAAIuAAI0AAIsAAIqAAIyAAAgAAIoAAAcAAAAAAFcBcErBbTHBbSDBbNnAAAmBbRFBbQpAAAcAAAUAAACAAAABcDFBcCDBbtnBbYpAAFuBbsbBbbJAADeBbdLAADgBbrhBbqdBbpfBbiNAAJKBbotBbnvBbmxAADyAAHSAADUAAHQAAFYAAAoAAAqAAFWBcBpBbwJAAIqBbyLAAAgBcAhBb_bBb-dBb9fBb8tBb7vBb6xAADyAAFkAAFeAAFiAAFYAAAoAAFWAAAqAAAUAAAAAAACBcunBcLpBcKDBcJFAAFuAAACAAAABctFBcsDBcdHBccdBcRvAADSBcbbBcafBcZLBcYJBcXNAACUAADUAADCAADGAADOAACcAAC-BcrbBcqhBcpJBcodBcntBcmLBclzAAIAAAHOAADGAAHQAAC-AADCAAAqAACcAAAAAAACBdGDBdFFBdEpBdDHBdCPBc1tAAGOBdBLBdAbBc_JBc-fBc9NBc8dAACUAACIAAC2AACSAAC0AACMAACwAACyAACuAAAUAAACAAAABh5VBgEXBePDBeOHBdNFAAFGBdtpBdQrAAEUBdSbAAD6BdYdBdVnAAAUBdXPAABGAAC4BdsRBdrPBdqJBddnAAAUBdffAAD4BdhtAAD2BdpLBdoNBdlvAADMBdnxAAD0AADyAAC8AAAoAAC6AAC4AADuBeNrBdwnAAAmBdybAAD6BeMRBd3dBd2JAABWAAC6BeLPBeKJBd7fAAD4BeJtBd-hAAB6BeILBeBjAAHmBeHNBeGvBeFxAACoAAHyAAH0AAC8AAAoAAH2AAC6AAC4AADuAAJkAAAGBfJnBeuFBetHBeUrAAHwBeWpAAAUBeYbAAGqBesPBerRBecdAAG8BeehAAH6BeqJBepLBeitAAJeBekfAAIcBemvAAJaBeoxAAJgAADyAAAoAAC6AADuAAC4AAAGBewpAAAUBfIrBfHHBe0bAACMBfGRBfFtBfEPBe5dAACIBfDLBfCJBfBNBfAvBe_xAACoAAHyAAH0AAC8AAC6AAAoAAC4AAH2AADuAAAGAAJkBgDrBgCHBfpFBfOpAAAcBfQbAAGqBfoPBfnRBfUdAAG8BfWhAAH6BfmLBfltBfafAAIaBfkJBfdjAAH8BfjNBfivBfhxAACoAAEcAAEWAAC8AAC6AAEaAAAoAADuAAC4BgBpBfsbAACcBgARBfvdAAC-Bf_PBf-LBf9vBf8tBf1fAADABf7JBf6NBf5xAACoAAEcAAC8AAC6AAEaAAEWAAAoAAC4AADuAAFuAAAGAADwBh4FBg9pBg8HBghDBgKrAAAcBgMbAAD6BggRBgPnAAFuBgfPBgSdAABGBgeJBgVfAAD4BgXtAAGOBgdLBgavAAFwBgcxAAGQAADyAAAoAAC6AAC4AADuBg5nBgkrAAAcBgmbAAGeBg4RBg3PBg2JBgrdAAGaBg1LBgufAAGgBgwtAAGOBgyvAAFwBg0xAAGQAADyAAAoAAC6AAC4AADuBg7rAAAcAADwAAAGBh3rBheDBhdHBhCnAAAmBhEbAAD6BhIdBhHJAABWAAC6BhcRBhbPBhaJBhNfAAD4BhZvBhYtBhRhAAB6BhXLBhWxBhVNAACoAAC8AACsAAAoAACGAACqAAC6AAC4AADuAAAGBh2nBh1HBhibAACMBh0RBhldAACIBhzPBhytBhxvBhwxBhvLBhuJBhtNAACoAAC8AAC6AAAoAACsAACqAACGAAC4AADuAAAGAAAeAAAWAAACBi9nBi8DBi7HBieFBiZXBiArAAAmBiCpAAFuBiEbAAGqBiYPBiXRBiIdAAG8BiKhAAH6BiWLBiVJBiOtAAEkBiQvAADSBiSfAAIcBiUxAAEiAADyAAC6AAAoAADuAAC4BibpAAFuBidrAAAmAAAWBi6XBi3pBiirAAAmBikbAAEgBimdAAEeBi2RBi1PBiqvAADSBi0JBizLBiufAAEmBiwtAAEkBiyxAAEiAADyAAAoAAC6AAC4AADuBi5rAAAmAAJkAAACAAAGAAAABj_DBj-rBjhFBjgHBjDpAAAcBjfXBjGbAAGqBjePBjdRBjKdAAG8BjMhAAH6BjcLBjbtBjQfAAIaBjaJBjTjAAH8BjZNBjYvBjXxAACoAACkAACeAAC8AAC6AACiAAAoAADuAAC4AAAUAAAGBj9HBj8XBj7pBjmbAACcBj6RBjpdAAC-Bj5PBj4LBj3tBj2vBjvfAADABj1JBj0NBjzxAACoAACkAAC8AAC6AACeAACiAAAoAAC4AADuAAFcAAACAAAGAACYAAAABlOrBklHBkgVBkRDBkKFBkHXAAFGBkJpAAAcAAAOBkMZAAAIBkQXBkPpAAEUAAFmAAACBkfnBkYFBkVXAAHwBkXpAAAcAAAOBkaZAACYBkeXBkdpAAAUAAFmAAACAAB8BkknBkjDAAAmAAAAAAAKBk7VBk6ZBkxXBkqnAACYBkwDBktpAAAWBkvFAAFGAAFmAAB8Bk5FBk4pBk1DAAJMBk3nAACYAAB8AAAOAAACAAAGBlNnBlMDBlHXBlCFBlBZAAIGAAAGBlGpBlFZAAAWAAAGAAFmBlLFBlKpAAFuAAAOAAACAAAAAAAKBlkVBljZBliHBlTDAAAIBlbFBlWXAAAEBlanBlZpAAFKAAAOAAB8BlhXBlgnBlfpAAAUAAFmAAB8AAACAACWAAAaBl6nBl5DBlwFBlvHBlsXBlrZAAAEAAAaBlupAAFuAAAOAACWBl4XBl3pBl2HBl1ZAAAkAAAaAACWAAFmAAACAAAAAAAK"⟩


end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 8), (3, 6, 9), (3, 6, 10), (3, 7, 8), (3, 7, 9), (3, 7, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 8), (4, 6, 9), (4, 6, 10), (4, 7, 8), (4, 7, 9), (4, 7, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038, checked_039, checked_040, checked_041, checked_042, checked_043]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

namespace FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369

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

end FiniteTopology.R865OriginalElevenRoofThree.Mixed.Model00369
