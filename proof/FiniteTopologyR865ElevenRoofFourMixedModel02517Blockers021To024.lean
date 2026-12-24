module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1664, 1664, 1920, 2016, 2016, 1792, 1920, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 132, 200, 208, 260, 296, 304, 328, 336, 513, 514, 516, 552, 560, 584, 592, 1025, 1026, 1028, 1064, 1072, 1096, 1104]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[132], [129], [130], [513], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨108, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3075, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨6250, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6442, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨6150, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨10250, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨396288, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨5125, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12384, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨660480, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨9225, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨300, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨664588, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨12300, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨12436, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨24884, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28692, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨792576, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨393219, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨34826, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨18506, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1067018, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1116298, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨3213322, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1179749, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2228325, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1579018, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨67786, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨4724746, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1179813, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2627658, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (2,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨8919242, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (2,9), (2,10), (4,10)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15851520, ⟨[(3,5,9), (4,5,9), (3,6,9), (4,6,9), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [552]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10386, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1585152, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨35026, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1609728, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨18450, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨67602, ⟨[(1,7), (4,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1642624, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1579154, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1593344, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨15729600, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,10), (4,5,10), (3,6,10), (4,6,10)], [296]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25132, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨8544265, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨4325385, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2236425, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨8364, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1179657, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1572960, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨1573152, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573024, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨6706, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨70176, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨3670560, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨3676178, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨3739648, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨123840, ⟨[(3,5,8), (4,5,8), (3,6,8), (4,6,8), (3,5,9), (4,5,9), (3,6,9), (4,6,9)], [296]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655365, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨8519689, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨244, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨36960, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨20576, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨69856, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨1310822, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨403465, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1316960, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨725001, ⟨[(3,6), (4,6), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨692233, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2228249, ⟨[(3,6), (4,6), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨675865, ⟨[(3,6), (4,6), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2097268, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨2641920, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2228617, ⟨[(0,7), (3,7), (3,8), (4,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667657, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨37408, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨69920, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨69792, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨37152, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨813076, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨37040, ⟨[(3,6), (4,6), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨786438, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨428041, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨399657, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨399913, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2365600, ⟨[(2,8), (4,8), (1,9), (2,9), (1,10), (4,10)], [260]⟩⟩,
  .edge ⟨6698, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨2234531, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨67594, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨460809, ⟨[(3,6), (4,6), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨796820, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨20640, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨20784, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨21024, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨2246659, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2377728, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨655657, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2248709, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12576, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨36876, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨556, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨69644, ⟨[(3,6), (4,6), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨655913, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2228389, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2621600, ⟨[(2,8), (4,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨69736, ⟨[(3,6), (4,6), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399465, ⟨[(0,7), (3,7), (2,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨655465, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨655545, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1323014, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2228297, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1583110, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1607686, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1591302, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1101844, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨1347590, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨20500, ⟨[(2,7), (4,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨1331206, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1572876, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨1189891, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1320960, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1179793, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1048748, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1310730, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨661507, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨403601, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨428049, ⟨[(3,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1212433, ⟨[(3,6), (4,6), (0,7), (4,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2228241, ⟨[(0,7), (4,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨2633728, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4456458, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4788224, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨4719136, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨2367498, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨4466688, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8677376, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨8675338, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨4718604, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2629644, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨8937484, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨3283491, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1186083, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3344387, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1185891, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1214467, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3414560, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1317152, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨3475456, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1345536, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨399365, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨796768, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨796960, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨796832, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨813600, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3277349, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨3346437, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1179941, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1216517, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨798730, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨786538, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨786730, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨794794, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811562, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨8941568, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2359370, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨25617, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2233504, ⟨[(2,8), (4,8), (0,9), (2,9), (0,10), (4,10)], [260]⟩⟩,
  .edge ⟨2359322, ⟨[(3,6), (4,6), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨398634, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨398890, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨459786, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨427018, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨26149, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1582085, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2231370, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨10342, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨10534, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨10406, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4728838, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨27174, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨8939526, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨3282464, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨3343360, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1185056, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨1213440, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1184864, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789509, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨9317, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9509, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨9381, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨4335619, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8546307, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨403557, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨403749, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403621, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨420389, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨4337669, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨8548357, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1577993, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨658438, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨3151401, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3212297, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33801, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨5417, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1053865, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨5225, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨4334592, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨8545280, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨66569, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨5673, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2631686, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨2237440, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨2102385, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1315939, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨66577, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨3179537, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨3474435, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1344515, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5681, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨3413539, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨3151153, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1316131, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨5297, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1316003, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨791555, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨17425, ⟨[(0,7), (4,7), (0,9), (4,9)], [129]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1328131, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (4,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1313801, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨664672, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨664864, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨180, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨664736, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨1378312, ⟨[(3,6), (4,6), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1317416, ⟨[(3,6), (4,6), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1329152, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1317024, ⟨[(3,5), (4,5), (2,8), (4,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨1054890, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨4727813, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨2630661, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨8938501, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1182730, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1197056, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨564, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨681504, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨411721, ⟨[(3,5), (4,5), (0,7), (3,7), (1,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨856266, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨8650954, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨823306, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨806986, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨786986, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨856074, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨806938, ⟨[(3,6), (4,6), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨786618, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2106917, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨2106385, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨1319939, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨6330, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨854028, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨821260, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨8913100, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨2621516, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨804892, ⟨[(3,6), (4,6), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨689164, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨721932, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨8388780, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨9061388, ⟨[(3,6), (4,6), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2245632, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨672928, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨672844, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨17573, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨8406025, ⟨[(3,6), (4,6), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨2638853, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨17481, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨796684, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4753414, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨1184780, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨682531, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨665891, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨665763, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨665699, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨805024, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨4491264, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses039 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨673955, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4723721, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨675913, ⟨[(3,5), (4,5), (0,7), (3,7), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4459529, ⟨[(0,7), (3,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8407050, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨4328458, ⟨[(1,7), (3,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨8393897, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨8654025, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses040 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2362441, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (1,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨8394922, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨8522954, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (1,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨4330508, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨8657100, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (2,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨4462604, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨2365516, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (2,9), (1,10), (4,10)], [132]⟩⟩,
  .edge ⟨8525004, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [132]⟩⟩
]

def witnesses041 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2233420, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (2,9), (0,10), (4,10)], [132]⟩⟩,
  .edge ⟨658730, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨658986, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨658618, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨658538, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨789801, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨790057, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨789689, ⟨[(3,6), (4,6), (0,7), (3,7), (2,8), (4,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses042 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789609, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311014, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨3408422, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1310886, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1183014, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨3280422, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1182886, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1182822, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩
]

def witnesses043 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313893, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1314085, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨3411493, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1313957, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1606661, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨3736581, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨3737606, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨402442, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses044 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573416, ⟨[(3,6), (4,6), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨8787114, ⟨[(3,6), (4,6), (1,7), (3,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨398342, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2364579, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (2,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨8918217, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨2626633, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (2,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨398442, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨795747, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses045 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1246216, ⟨[(3,6), (4,6), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨4468742, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨2371590, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨8679430, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1642504, ⟨[(3,6), (4,6), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨402534, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨4465667, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2368515, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩
]

def witnesses046 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨8676355, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨402726, ⟨[(1,7), (2,7), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨402598, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨419366, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨795939, ⟨[(0,7), (1,7), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨795811, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨812579, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1316876, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩
]

def witnesses047 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3477510, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨4493318, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1200133, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1069068, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨20556, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨410650, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨410698, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨8799242, ⟨[(3,6), (4,6), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses048 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨798866, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨2369536, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1310866, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨804003, ⟨[(0,7), (1,7), (2,8), (4,8), (0,9), (4,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨663721, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨2376707, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038 ++ witnesses039 ++ witnesses040 ++ witnesses041 ++ witnesses042 ++ witnesses043 ++ witnesses044 ++ witnesses045 ++ witnesses046 ++ witnesses047 ++ witnesses048

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "B2mHA97ZAeaLAIHFABCnAAHpAADsAAJbAAAaAAvBAAMjAAB0AAOVAAAOAAgXAARDAAAIAAfdAAUNAAAAAAWlAAAiAAYTAAC6AAaPAAC2AAcRAAAWAAerAACQAAGmAAHiAAulAAjDAACiAAtdAAmNAAAAAAoPAAC2AAqTAAC6AAsJAADoAABCAAHiAAAMAA1DAAyXAAAIAA0lAACiAADwAA9VAA4jAAASAA8XAA7lAAAiAAAkAADuABBlABAXAAAiAAACAAH-ADaBABFVAAAOACLjABuXABJlAAEqABLDAAAIABNpAABgABPNAAAAABRbAAAaABhPABUJAAHMABWhAACaABYdAAC2ABafAADGABcvAAB2ABerAADOABgtAABaAABAABtJABkTAADIABmRAAAWABorAACKABqtAABaABsvAAB2AABUAALIABwpAABgABybAAAaACKlAB1NAAAAACDJAB4PAAHMAB6TAADIAB8rAACKAB-RAAAWACAtAABaACCvAAB2AABUACFDAAAkACJPACIhAACaAABMAABCAADwACxXACODAAAIACcdACRbAAAaACTNAAAAACVpAAK6ACXTAAC6ACZPAAC2ACbfAADGAAFwACebAAAaACwpAChlAAKyACjPAAD0AClTAADIACnNAAAAACpRAAAWACvrACsfAADGACuhAADKAAByAAGmAAHiAC_dAC0bAAAaAC2NAAAAAC-lAC5pAAK6AC7JAADoAC9fAADGAAFwAAAMADBbAAAaADZlADGDADFpAAD2AAHiADIhAADKADYJADLfAADGADXpADOPAAD0ADWrADRNAAAAADTTAADIADVRAAAWAAByAAGmAAFwAABKAAAMAFMDADdXAAAIAEXlADgpAAD2ADibAAAaAD4VADljAAKIADnNAAAAAD1JADqTAADIADsPAAHMADuRAAAWADwfAADGADydAADoAD0hAADKAAByAD3fAADGAAD-AEMJAD7NAAAAAD9TAADIAD_PAAHMAEBRAAAWAEJjAEEfAADGAEGdAADoAEIhAADKAAByAELdAADoAAHiAEWdAEPNAAAAAERfAADGAEVjAEUhAADKAAGsAAD-AAFKAEfdAEabAAAaAEcNAAAAAEepAAK6AADwAEhbAAAaAE3VAE2pAEljAAImAEnPAAD0AEpfAADGAE1JAEsTAADIAE0rAEvNAAAAAExRAAAWAEzhAADKAAByAAC-AAD6AADwAFLJAE6fAADGAFKpAE9PAAD0AFJrAFANAAAAAFCTAADIAFItAFFRAAAWAFHhAADKAAByAAEMAAC-AADwAAFKAFudAFPJAADoAFRpAAK6AFTbAAAaAFlXAFWNAAAAAFgVAFdjAFaPAAC2AFclAAAMAALIAFfPAAC2AADyAFklAFjrAAC-AAH8AAH-AFtjAFsVAFpNAAAAAFrPAAC2AABCAAACAADuAHYVAGjjAFypAAImAF0bAAAaAGSXAF3NAAAAAGHPAF6hAACaAF8fAADGAF-lAAAMAGAJAAHMAGCrAAFMAGEtAAJKAGGvAAIQAABAAGJTAADIAGLRAAAWAGNlAAAMAGPfAADGAGRhAADKAAByAGilAGhJAGWNAAAAAGYPAAHMAGaTAADIAGcRAAAWAGefAADGAGghAADKAAByAABKAADwAHDXAHClAGnpAAKyAGzPAGqNAAAAAGsbAAAaAGufAADGAGwhAACaAGyJAAHMAAD-AG1fAADGAHBJAG4bAAAaAG6hAADKAG8NAAAAAG-TAADIAHARAAAWAAByAADyAAAkAHFbAAAaAHXJAHWlAHJPAAHMAHLfAADGAHNhAADKAHVpAHQTAADIAHSNAAAAAHURAAAWAAByAADuAAAkAABKAHabAAAaAHwlAHvXAHepAAKyAHuJAHhfAADGAHtjAHkNAAAAAHmhAADKAHoPAAHMAHqTAADIAHsRAAAWAAByAAFwAAFKAAACAIGXAIFJAIEpAH1PAAD0AIDrAH4NAAAAAH6TAADIAH8RAAAWAICjAH_fAADGAIBhAADKAAByAAAkAAKiAAHEAAFKAAACARhnAMgBAJRVAIMjAAASAIOpAAGMAIolAIRDAAHAAITXAAAiAIVNAAGaAIlJAIYdAAHCAIahAAGgAIcTAAGiAIePAAG8AIgbAAAUAIiRAAGWAIkfAAGUAAByAInhAAGgAABMAJMXAIrDAAACAItNAAGaAIvTAAGiAI_PAIyhAACaAI0dAAC2AI2bAAAUAI4fAAGUAI6rAADQAI8tAAI2AI-vAAJAAABAAJBRAAGWAJLJAJEbAAAUAJGhAAGgAJIdAAHCAJKfAAGUAAByAALIAJQdAJPbAAAUAADwAAHUAKbjAJ-XAJVDAAD4AJXlAAAiAJZpAABgAJbNAADWAJvPAJebAACUAJghAACGAJiJAADYAJkTAADMAJmrAADQAJofAACIAJqdAAC2AJstAABaAJuvAAB2AABAAJxTAADMAJzbAACUAJ9JAJ2RAADAAJ4rAACKAJ6tAABaAJ8vAAB2AABUAALIAKApAABgAKYlAKDDAAAkAKFNAADWAKTJAKIrAACKAKKPAADYAKMRAADAAKOTAADMAKQtAABaAKSvAAB2AABUAKVbAACUAKXhAACGAABMAKabAACUAADwALNpAK0XAKfDAAA0AKhlAAAiAKjhAAKcAKldAABSAKnbAABEAKzrAKqTAABsAKsPAABmAKufAABIAKwNAABiAKyRAABkAAByAAGmALMlAK3DAAD2AK5hAAKcAK7dAABSAK9bAABEALLrALATAABsALCPAABmALKJALFfAABIALHNAABiALJRAABkAAByAABCAAGmAAAMAL5lALcDALRXAAAiALTbAAE8ALbdALWNAAB8ALYTAAC6ALarAACQAAGmAAHiAL4dAL1bALgXAAAiALyhALjNAAAQALlPAACaALnRAACYALpTAABqALrrAACQALxfALutAAEGALwvAAFGAABUAAFwAL0rAACQAAFsAL3rAACQAAGmAAHiAMfXAMIDAMHdAL-NAAAEAMATAACsAMCbAAAKAMEhAACwAMGrAACQAAFsAAHiAMedAMbhAMMPAACaAMONAAB8AMQTAABqAMSRAACYAMUrAACQAMabAMXtAAEGAMZvAAFGAABUAAGmAMdrAACQAAFsAAHiAAAMAPoDANNXAMklAAAiAMmpAAA0AMoNAAAEAM-JAMrPAAIAAMtTAABoAMvRAAAGAMxdAABKAMzhAABMAM1bAAAKAM5VAM4fAAAmAAByAM9jAM8fAAAmAAByAAHiANIVANBjAAASANHPANEhAACaANGfAAAmAAD-AADyANMdANLhAACwAAGsAAHCAOLlANQpAAD2ANSbAAE8ANuVANVjAAASANXNAAE-ANlJANaPAAH4ANcTAAHyANeRAAFAANgdAAH2ANihAAH0ANkfAAHuAAByANnTAAHyANtPANqhAACaANsfAAHuAAD-AADyAN2dANxNAAB8ANzJAAH2AN1rAACQAAH8AOKJAN5hAAH0AOJjAN8fAAHuAN-rAAFOAOAtAAEEAOCNAAE-AOEPAAH4AOGRAAFAAOITAAHyAAByAAHiAAFKAO3pAOOhAAKcAOQdAABSAOSbAABEAOmVAOVfAABIAOlrAOYjAAASAOaPAABmAOcTAABsAOkJAOjtAOgNAABiAOiRAABkAAByAAEMAAD6AAC-AO2rAO1JAOqfAABIAO0tAOtTAABsAOvPAABmAOxNAABiAOzRAABkAAByAAEMAAFKAAC-APndAPmbAPRjAO8VAAASAPOhAO_NAAAQAPBRAACYAPDTAABqAPFPAACaAPHrAACQAPNfAPKtAAEGAPMvAAFGAABUAAEoAPQrAACQAAEmAPlfAPUNAAAQAPWrAACQAPkhAPZRAACYAPbTAABqAPdPAACaAPjJAPgtAAEGAPivAAFGAABUAADyAAEmAAEoAADwAAHUAQcpAPrhAAKcAPtdAABSAQHXAPwlAAAiAP0VAPzjAAASAAAkAP2bAABEAQGrAQFJAP6TAABsAP8PAABmAP-fAABIAQEjAQBNAABiAQDRAABkAAByAAAkAAFKAAKiAQbVAQKjAAASAQMbAABEAQaJAQPfAABIAQZlAQSTAAKEAQUPAABmAQWNAABiAQYRAABkAAByAAAkAABKAAACARCVAQfjAAASAQjXAQilAAAiAAAkARBbAQ8dAQ7fAQ4hAQpNAAAQAQrPAACaAQtRAACYAQvTAABqAQxrAACQAQ3JAQ0tAAEGAQ2vAAFGAABUAADyAQ6rAACQAAEcAAEgARAfAQ_rAAECAAC8AAEgAADuARGlARFXAAAiAAACARgdARfbARefARbhARMNAAAQAROPAACaARQRAACYARSTAABqARUrAACQARajARXtAAEGARZvAAFGAABUAAAkARdrAACQAAGwAAGyAAH-AAHEAXfXAUiDATNBARmVAAACAScjARplAAAkARrpAABgARtNAAAEAR7JARwPAAIAARyTAABoAR0RAAAGAR2rAACKAR4vAAB2AR6tAABaAABUAR9bAAAKAR_TAACsASNPASChAACaASEvAAB2ASGrAACuASIfAAAmASKdAAC2ASMtAABaAABAASPRAAAGASRvAAB2ASTtAABaASbrASWdAAC8ASYfAAAmASahAACwAAByAABUAS4dASplASgpAAAqASiNAAAEASkbAAAKASmJAABKASofAAAmAAFwASrNAAAEAStPAAC2ASvTAACsASxRAAAGASzpAAAqAS1bAAAKAS3fAAAmAAFwATMpAS7lAAD2AS9hAACwAS_bAAAKATBfAAAmATDPAAHYATLrATGTAACsATINAAAEATKRAAAGAAByAAGmAAHiATXlATQpAAD2ATUVATTjAAAMAAB0ATWbAAAKAAFaATZhAACwATzdATcNAAAEATeJAABKATyVATxjATipAAAqATkbAAAKATmTAACsAToPAAC2ATqRAAAGATsrAAIUATutAAI-ATwvAAI8AABUAAB0AAGsAUNVAUMjAT3fAAAmAT5bAAAKAT7pAAHgAT9NAAAEAUHPAUAJAAIAAUCrAAFMAUEtAAI-AUGvAAJGAABAAUJTAACsAULRAAAGAAByAAB0AUPbAAAKAUhJAUSfAAAmAUgpAUfrAUWPAAHYAUYTAABoAUejAUbNAAAEAUdRAAAGAAByAAB0AAHcAAFaAAFKAWiBAVPVAVOlAUnjAAAMAUppAAHGAUrNAAGaAUtbAAAUAUvTAAGiAU9PAUyhAACaAU0dAAC2AU2fAAGUAU4rAACqAU6tAAI6AU8vAAJAAABAAU_RAAGWAVJdAVCtAAI6AVEJAAHCAVGrAAC-AVIvAAIcAABUAVLfAAGUAVNhAAGgAAByAACiAWhlAV0jAVTpAABgAVVNAADUAVXbAACCAVZfAACkAVbhAACyAVnrAVedAAC-AVgJAACKAViPAACqAVkRAACmAVmTAACoAAByAVpTAACoAVrRAACmAVttAABaAVvvAAB2AVzPAVydAAC2AABAAABUAWIpAV3bAADwAV5dAAHUAV7hAAHQAV9fAAEoAWHrAWAPAACqAWCTAAEiAWENAACEAWGRAAEkAAByAAGmAWgdAWbbAWMNAAAQAWOrAAC-AWafAWRRAACcAWTTAACWAWVPAAC2AWXtAAEMAWZvAAEOAABUAAFwAWffAWerAAC-AAGmAAFwAAHiAACiAXelAW_pAWmdAAHUAWqVAWpjAAAMAAB0AWsbAADwAW-rAWvhAAEmAWxfAAEoAW9JAW0PAACqAW2TAAEiAW8jAW5NAACEAW7RAAEkAAByAAB0AAFKAAHcAXDVAXCjAAAMAAB0AXdbAXadAXZfAXINAAAQAXKrAAC-AXYhAXNRAACYAXPTAABqAXRPAACaAXTtAAEMAXXjAXWvAAEOAABUAAB0AAJ-AAJ8AXcrAALGAAIeAAFaAACiAbJBAZSVAXrjAXkpAABgAXmbAAAUAXqDAXplAAAkAADwAADeAY1DAYWlAXvpAAD2AXxNAAGaAXzbAAAUAX1TAAGiAYFPAX4JAAG8AX6hAACaAX8dAAC2AX-fAAGUAYArAAKKAYCtAAEEAYEvAAJAAABAAYHRAAGWAYRdAYKJAAHCAYMrAALOAYOtAAEEAYQvAAIcAABUAYThAAGgAYVfAAGUAAByAYgdAYZNAAB8AYbJAAHCAYdbAAAUAYfPAAC2AAC0AYibAAAUAYkhAAGgAY0pAYnfAAGUAYzrAYyJAYrTAAGQAYtPAAGYAYvNAAGaAYxRAAGWAAByAACeAAC-AADwAY3bAAAUAY9dAY6JAAHCAY8hAAGgAABMAZRpAZQJAZBhAAGgAZDfAAGUAZPrAZGTAAGQAZOtAZJPAAGYAZLNAAGaAZNRAAGWAAByAAFkAAGkAABKAADeAakjAZzDAZWlAAAkAZsbAZZrAABcAZrdAZcNAAAQAZeRAADEAZgpAABgAZqfAZjTAACWAZlPAAC2AZnvAABYAZptAABaAABUAAEoAAC-AZwdAZvpAABgAADwAZypAABgAADwAahbAaedAZ3NAAAQAabfAaIJAZ7RAACcAZ9rAABcAZ_pAABgAaBPAACgAaDTAACWAaFvAABYAaHtAABaAABUAaahAaLRAACYAaNTAABqAaPPAACaAaRvAABYAaTpAABgAaZlAaWrAABcAaYtAABaAABUAACiAABMAadpAABgAADgAagpAABgAADiAajpAABgAADeAbIDAbHlAbAdAapNAAB8Aa5bAasRAADEAaupAAD2AawTAAC6AayrAAEKAa0PAAC2Aa2tAAEEAa4vAAEQAABUAa7PAAC2Aa9TAAC6Aa_tAAEEAAGcAbGrAbDNAAFIAbFpAAD2AAHiAAIUAAAMAAGOAdTDAcclAb3VAb2jAbPNAAKQAbhdAbSpAAD2AbUbAAKCAbWTAAC6AbYPAAC2AbaRAAFQAbcrAAIUAbetAAEEAbgvAALCAABUAbjhAAFUAblbAAKCAbnfAAFWAbppAAD2AbxPAbsrAAFMAbutAAEEAbwvAAKGAABAAbzRAAFQAb1TAAFSAAByAAB0AcTbAcQdAb7NAAAQAb9pAAD2AcPfAcARAACcAcCTAACWAcErAAEKAcGPAAC2AcOjAcNhAcKtAAEEAcMvAAEQAABUAAJ-AAB0AAJ8AcSrAAEKAAIeAcXdAcWpAAD2AAFaAcbrAcaJAAFOAAFKAAHcAdSVAdRjAc8pAchdAAHiAcpbAckhAAKUAcmfAAFwAcorAAGmAAC-AcrhAAKUActfAAFwAc7rAc6tAcxPAAFMAc5JAc0NAAFyAc2RAAFuAc4TAAFqAAByAACeAAEMAAC-AdQbAdPdAdANAAAQAdCrAAGmAdOfAdFRAACcAdHTAACWAdJPAAC2AdLtAAGcAdNvAAGeAABUAAEoAAHUAADwAAB0AAF0AeZVAeYjAd_pAdYdAAHiAdqbAdbhAAKUAddfAAFwAdfrAAGmAdplAdoJAdjNAAAQAdlRAADEAdntAAGcAAIkAABKAACiAdshAAKUAd-lAdvfAAFwAd9JAd8rAd7tAd0NAAFyAd2PAAFMAd4RAAFuAd6TAAFqAAByAAFkAAGkAABKAACiAeXbAeWdAeVfAeENAAAQAeGrAAGmAeUhAeJRAACYAeLTAABqAeNPAACaAeTlAeQtAAGcAeSvAAGeAABUAACiAAKAAADgAADiAADeAAB0AAACAmOFAfVnAeepAADsAe4lAehDAACiAevBAekjAAB0AemVAAAOAeobAAAaAeqXAAAiAeudAetrAACQAAGmAAHiAexXAAAiAe1jAe0VAAASAAACAe3bAAAaAADuAfIBAe7jAAB0Ae9VAAAOAfHXAfADAAAIAfCbAAAaAfGdAfFrAACQAAGmAAHiAAAMAfSXAfLDAAAIAfPVAfOjAAASAAAkAfRbAAAaAAH-AfUbAAAaAADwAh1pAgOlAfZDAAD2AfbXAAKyAfhjAfeBAABgAfgVAAImAAACAfjdAAK6Af5BAfmVAAAOAfobAAAaAf4PAf3rAf2TAf1JAf0NAfzRAfytAfxvAABUAAGeAAGcAAHKAAHIAABKAAHmAAGmAAHOAf7bAAAaAgNVAgMPAgLJAgKTAgJNAgIRAgHrAgGtAgFvAABUAAF-AAF8AAC8AAIqAAIuAAIoAABKAAIsAAACAg-jAgRBAABgAgTVAAImAgVdAAK6AgXbAAAaAgrXAgaDAAAIAgqrAgpJAgoPAgnTAgmNAglRAgktAgjvAABUAAKkAAKgAAKsAAKSAAKwAAKuAAFKAAKiAg9DAg8rAg7JAg6PAg5tAg4NAg3RAg2TAg1vAABUAAEOAAEyAAEuAAEsAAEMAAEwAAFKAAC-AAACAhAbAAAaAhcXAhHVAhEDAAAIAhGBAAAOAAAkAhJdAAK6AhLDAAAIAhbBAhaPAhZrAhYTAhXNAhWRAhVtAhUvAABUAAGeAAGcAAHKAAHIAAHmAAGmAAHOAAAkAh0VAhfBAAAOAhhdAAK6AhzDAhyPAhxrAhwtAhnfAADGAhvNAhuRAhtTAhsvAABUAAEOAAEyAAEuAAEsAAEMAAC-AAEwAAAkAAAMAj9XAh4DAAAIAiiBAiZjAh8VAAAOAh-lAAEqAiGrAiBbAAAaAiDJAACKAiFNAADcAABiAiYPAiJbAAAaAiLtAABaAiXTAiWNAiPdAAK8AiRfAADGAiThAADKAiVvAAB2AABAAABiAABsAABmAibVAAAOAidbAAAaAihdAigNAAK8AABiAAHiAjWVAi5jAimbAAAaAi4NAiprAAJUAi3PAistAAJKAi2TAivdAAK8AixvAAJSAizfAADGAi1hAADKAABAAABsAABmAABiAjVlAjArAi9bAAAaAi_NAAJQAABiAjUPAjTJAjEbAAAaAjGtAAJOAjSNAjJdAADoAjRTAjMfAADGAjOhAADKAjQvAAJMAABAAABsAABiAAEAAABmAAAkAj6lAjZbAAAaAj1jAjirAjddAAC-AjhJAjgNAAJQAABiAAFKAj0JAjzPAjmtAAJOAjyNAjpdAADoAjxTAjsfAADGAjuhAADKAjwvAAJMAABAAABsAABiAABmAAH8Aj5dAj4rAAC-AAGmAAHiAj8bAAAaAAH-AmLlAlajAkjBAkCVAAAOAkMrAkFbAAAaAkHJAACKAkJDAAAkAkLNAADcAABiAkObAAAaAkQDAAAkAkiPAkVdAkUNAAK8AABiAkXhAADKAkhJAkatAABaAkgTAkdfAADGAkfvAAB2AABAAABsAABKAABmAlBDAkmVAAKIAkobAAAaAk8JAkrrAAFOAk7PAkutAAEEAk6NAkxdAADoAk5TAk0fAADGAk2hAADKAk4vAAHsAABAAABsAABiAABmAlArAk_NAAFIAABiAAH8AlZVAlEbAAAaAlYNAlHdAAK8AlXPAlKhAADKAlWJAlNrAAJUAlPtAAJKAlVTAlSfAADGAlUvAAJSAABAAABsAABKAABmAABiAAACAl8VAldBAAAOAl5DAlkrAlhbAAAaAljNAAFIAABiAl4PAlnbAAAaAlpfAADGAl3JAl2NAltdAADoAlvtAAEEAl1TAlyhAADKAl0vAAHsAABAAABsAABiAAD-AABmAl7bAAAaAADuAl-bAAAaAmKdAmFDAmErAmDNAAFIAABiAAGmAmJBAmINAAK8AABiAAACAAHiAmNbAAAaAADwAxunArbBAnwjAmTVAAASAmhDAmWXAAD4AmYlAAAkAmapAABgAmerAmdbAABcAADwAmgbAACUAADwAmjpAABgAm9lAmmXAAAiAmobAACUAm2JAmrrAACKAmtdAACMAmvhAACGAmxfAACIAmztAABaAm1vAAB2AABAAm8PAm7dAm6NAAI4AAFeAABKAABCAnJrAnAbAABcAnIXAnDJAACKAnHPAnGNAADcAACAAAHMAADwAntXAnYJAnNdAACMAnPtAABaAnRvAAB2AnTbAACUAnVfAACIAnXhAACGAABAAnsPAnrNAnqTAndbAACUAnfdAAI4AnpRAnihAACGAnkfAACIAnmtAABaAnovAAB2AABAAAAeAAHkAACAAAHMAnvbAACUAADwApIVAn7DAn0lAAHAAn2XAAACAn4pAAGMAn6bAAAUAADwAn9pAAGMAodlAoAXAAAiAoUJAoDbAAAUAoFdAAHCAoHhAAGgAoTNAoSPAoLfAAGUAoNrAAKOAoPtAAI2AoRvAAKMAABAAAFiAAFeAoWbAAAUAocPAobdAoaNAAIgAAFeAABKAABCAofbAAAUApHXAoyJAojdAAHCAolhAAGgAoxNAoorAAKOAowPAorfAAGUAottAAI2AovvAAKMAABAAAJqAACAApGPApFNAo2dAAIgApERAo5hAAGgAo7rAAKOApDTAo-fAAGUApAtAAI2ApCvAAKMAABAAAHkAAAeAACAAAHMAADwApmDApXXApMpAAA0ApOlAAAiApWdApRJAABKApTrAACQApVNAAAoAACOAAHiApllApapAAD2ApgrApdbAAECApfdAACQAAHiApkdApjbAAE8AAGmAAHiAAAMAqWpAppbAABEAp_XApslAAAiApudAABSAp-rApxhAABwAp9PAp8RAp7TAp6NAp5tAp4vAABUAAGeAAGcAAKeAAKqAAKmAAKoAAGmAqBdAABSAqVlAqUJAqFhAAKcAqTrAqSNAqRPAqQRAqPTAqOtAqNvAABUAAGeAAGcAAFmAAFgAAFiAAFeAAGmAABKAAAMAqyXAqZlAAAiAqrbAqcrAAECAqqdAqpPAqoNAqnTAqmhAqlRAqkfAAByAAFwAAJmAAFsAAJoAACAAAJqAAHiAqxdAqwPAqvrAACQAAGmAAJqAAHiAralArTbAq2rAAECArSdArFJArEhArDNArCPArBRArATAq_fAAByAAFwAAJuAAJsAAJwAAJyAAFsArRNArQhArPPArOTArNRArMfAAByAAFwAAJsAAHkAAHMAABMAACOAAHiArZdArYPArXrAACQAAGmAAFiAAHiAAAMAvdDAskXArfpAAA0ArhlAAAiAsBjArkVAAASAr6JArnbAAAKArpdAABKArrhAABMAr5PAr4NArvfAAAmArxrAAA8Ar3TAr0tAAA4Ar2vAAA-AABAAAFYAAF2AAF6Ar8bAAAKAsAdAr_NAAAoAAF2AAFKAsZJAsEdAABKAsYVAsHhAABMAsLrAsKNAAA8AAAwAsXPAsWNAsPbAAAKAsRfAAAmAsTtAAA4AsVvAAA-AABAAAAwAAA6AAHiAsjrAsiPAsddAACQAshVAsgNAAA8AAAwAAHCAAA6AAEAAtqlAsnpAAD2AtFjAsqVAAASAssbAAE8AtAJAsvdAAH2As_PAs-NAszhAAHqAs1rAAFIAs9TAs4fAAHuAs6tAAEEAs8vAAHsAABAAAFYAAF2AAF6AtEdAtDNAAHwAAF2AAFKAtTrAtIbAAECAtKJAAFOAtQVAtPPAtONAAFIAAAwAAA6AtSdAACQAAFKAtpJAtmVAtlNAtkPAtZbAAE8AtbhAAHqAtddAAHwAtffAAHuAthtAAEEAtjvAAHsAABAAAA6AAAwAtobAAE8AAGmAAEAAuipAttbAABEAuLVAtwjAAASAuKrAtzdAABSAt1hAABwAuFJAt4fAABIAuEtAuDNAuCPAuBRAuATAt_vAABUAAEOAAGGAAGCAAGEAAGAAAEMAuJPAuIfAABIAAD8AAD6AALGAuNdAABSAuhjAugJAufrAuShAABwAuePAudtAucNAubRAuaTAuZvAABUAAEOAAFYAAF4AAF2AAEMAAF6AAC-AAFKAAAMAvGjAulVAAASAvFbAvEdAuprAACQAu3JAu2fAu1hAu0NAuzPAuyRAuxTAAByAAJ4AAJ2AAJ6AAJ0AAEmAAEoAvDNAvCfAvBhAvAPAu_TAu-RAAByAAJ2AAHkAAHMAAEmAAEoAACOAAHUAADwAvcbAvJrAAECAvbVAvaJAvZdAvYNAvXPAvWfAvVhAvURAvTTAAByAAE0AAE4AAEmAAEoAAA6AAAwAAC-AAEAAAAMAADwAwfpAvgbAABEAwEVAvnXAvkjAAASAvmlAAAiAAAkAvpjAAASAwDlAv-JAvtdAABSAvvhAAKcAv9rAv8NAv7PAv6RAv5TAv4tAv3vAABUAAF-AAF8AAFmAAFgAAFiAAFeAAC8AwCPAwBdAABSAABKAABCAAAkAweXAwHlAAAiAwJdAABSAwdjAwcJAwbrAwOhAABwAwaPAwZNAwYRAwXTAwWtAwVvAABUAAKkAAKgAAFYAAF4AAF2AAF6AAKiAAFKAAAkAAACAxNjAwiVAAASAwqlAwnbAwmXAAAiAAACAwpXAAAiAAACAxMbAxLXAxKdAwvrAACQAw9JAw8hAw7NAw6PAw5RAw4TAw3fAAByAAGyAAJoAAJmAAJqAACAAAGwAxJPAxIhAxHNAxGTAxFfAxERAAByAAJmAAGuAAHkAACAAAGsAAHMAAHEAAACAAH-AxpVAxSXAxRlAAAiAAAkAxolAxnbAxWrAAECAxmJAxlNAxkPAxjdAxihAxhRAxgTAxffAAByAAEgAAE0AAE4AAEcAAC8AAA6AAAwAAEAAADuAAAkAxtlAxsXAAAiAAACAAAkA4iBA1XDAzGXAyjjAx0lAAAkAx2pAABgAx4VAAACAx-rAx7JAACKAx9NAADcAABiAyiPAyPJAyCbAAAKAyEhAABMAyGdAABKAyIfAAAmAyKtAABaAyOTAyNvAAB2AABAAABsAyhNAygTAyTbAAAKAyVdAAAoAyXhAAA2AyfRAyafAAAmAyctAABaAyevAAB2AABAAAAeAABsAABiAABmAylVAAACAy_pAyolAAD2AyqbAAAKAysdAAAqAy-PAyvhAAAsAy9rAy8TAy7RAy6NAy1fAAAmAy5tAy4vAABUAAGeAAGcAAHIAAHKAAHmAAGmAAHOAzBbAAAKAzFdAzENAAAoAABiAAHiA0alAz9VAzKjAAAkAzMpAAD2AzUrAzPbAAAUAzRJAAFOAzTNAAFIAABiAzoJAzXdAAHCAznPAzahAAGgAzctAAEEAzmTAzlNAzgbAAAUAzifAAGUAzkvAAHsAABAAABiAABsAABmAz8PAz7NAz6TAztbAAAUAzvdAAIgAz5RAzyfAAGUAz0hAAGgAz2tAAEEAz4vAAHsAABAAAAeAABsAABiAABmAz_jAAAkA0BpAAD2A0HrA0EbAAEKA0GNAAFIAABiA0ZPA0YbA0XdA0WNA0VTA0OvAAEQA0URA0TfA0ShAAByAAFsAAFwAABkAABsAABiAAHiAAGmAABmA00bA0dVAAAUA0zjA0gpAABgA0irAABcA0yPA0xdA0wTA0nvAABYA0vNA0ufA0tRA0shAAByAAEmAABkAAEoAABiAABsAAC-AABmAAAMA1WpA03jAABgA1VVA1AdA07JAAHCA0_PA0-NAAIgAAEsAAC0A1UJA1TrA1EhAAGSA1GfAAGUA1StA1RPA1QNA1PRA1OTA1NvAABUAAEOAAEyAAEuAAEsAAEwAAEMAAC-AACeAAAMAADwA3dXA3clA17jA1cpAABgA1eVAAAMA1mrA1hbAABcA1jJAACKA1lNAADcAABiA16PA1pbAACCA1rfAACkA15NA14TA1vdAAHoA13RA1yhAACyA10tAABaA12vAAB2AABAAABkAABsAABiAABmA2rVA1-pAAHGA2UJA2BbAAAUA2DdAAHCA2FhAAGgA2HtAAI6A2TNA2KrAAJEA2SPA2RTA2OfAAGUA2QvAAJCAABAAABsAABmAABiA2qNA2pPA2YbAAAUA2adAAIgA2ctAAI6A2oTA2nRA2gfAAGUA2ihAAGgA2krAAJEA2mvAAJCAABAAAAeAAEIAABmAABiA3DpA2ubAADwA2wdAAHUA3CPA3BrA3ATA21hAAEmA2_RA2-tA25fAAEoA29NA28vAABUAAGeAAHIAAGcAAHKAAHmAAGmAAHOA3XbA3GrAALGA3WPA3VdA3UTA3TNA3SfA3NtAAEMA3RRA3QhAAByAAFsAABkAAFwAABiAABsAAHiAABmA3bdA3arAAC-AAGmAAHiAACiA39bA3kpA3hjAABgA3jVAAAUAAGOA3mVAAAUA38jA3prAABcA37lA36PA35TA34dA3vvAABYA33NA32fA31hA30RAAByAABkAAKAAADgAABiAADiAABsAABmAACiAAGOA4hlA4gpA4BjAABgA4fVA4YJA4FdAAHCA4HhAAGgA4JfAAGUA4XtA4WPA4VNA4URA4TTA4SrA4RvAABUAAFoAAGkAAFmAAFgAAFeAAFiAAFkA4ePA4ddA4cNAAIgAAFeAABKAABCAAGOAADeAACiA7cDA6NVA6MjA5BXA4olAAAMA4qpAAHgA5ANA4_PA4ubAAAKA4wdAAAoA4yhAAA2A40fAAAmA42rAAFcA4-TA49RA46tAAI-A48vAAJIAABAAABkAABsAABmAABiA5flA5EpAAD2A5KrA5HbAAEKA5JNAAFIAABiA5ePA5dNA5OdAALAA5QtAAEEA5cTA5TbAAKCA5bRA5WfAAFWA5YhAAFUA5avAAHsAABAAABkAABsAABiAABmA53bA5mpA5jrAAGmA5ldAAHiAAC-A5orAAGmA52PA51dA50TA5zNA5yfA5xRA5whAAByAAEmAABkAAEoAABiAABsAAC-AABmA6LpA56dAAHiA6KPA6JrA6ITA5_hAAFsA6HRA6GtA6FNA6EvAABUAAEOAAEsAAEMAAEuAAEyAAC-AAEwAADwAAB0A65bA6QXAAAKA6UpA6TlAAD2AAF0A64lA6XrAAEKA63jA62PA6pJA6oNA6nTA6mdA6fvAAEQA6lRA6kfA6jhAAByAAJ-AAJ8AABkAAIeAABsAABiA61NA60TA6zdA6yfA6xhA6wRAAByAABkAAGsAAGuAAHCAABsAABiAABmAAB0AAF0A7bjA7WXA7VpA6-dAAAqA7UJA7TrA7ClAAD2A7EhAAAuA7SPA7RNA7IfAAAmA7QTA7PRA7OtA7NvAABUAAHeAAHaAAF4AAFYAAF2AAF6AAHcAAFKAAFaA7alA7ZpAAD2AAFaAAF0AAB0A8uVA7pXA7kpA7jjA7ilAAAMAACiAAB0A7ojA7nlAAAMAACiAAB0A8PbA76pA75jA7udAAHiA74JA7xrAAGmA73lA70tAAGcA72fAAFwAAIkAACiAABKAAB0A8OjA8NlA7-rAAGmA8MPA8LTA8KdA8JNA8IfA8HhA8GRAAByAABkAAKAAADgAABiAADiAABsAABmAACiAAB0A8tjA8spA8rlA8mJA8VdAAHiA8lrA8YhAAFsA8ktA8jNA8iPA8hRA8gTA8fvAABUAAFoAAFmAAFgAAFiAAFeAAFkAAGkA8qPA8pdAAHiAABKAABCAACiAADeAAB0A9cbA81pA80XA8zlAADwAACiAAACA9bjA9alA9ZXA86rAALGA9YPA9LJA8-tAAEMA9KTA9JdA9INA9HRA9GfA9FhAAByAAJ-AAJ8AABkAABiAAIeAABsA9XTA9WdA9VfA9UNA9ThA9SRAAByAABkAAGsAABiAAGuAAHCAABsAABmAAACAACiAAB0A96XA95lA94pA9hdAAHUA93jA92JA91rA90PA9ztA9ofAAEoA9qhAAEmA9yNA9xRA9wTA9vvAABUAAHeAAFYAAF4AAF2AAHaAAF6AAHcAAFKAAB0AAFaAACiAAACBZRLBMEFBFJnBAUBA-BjAAB0A_HVA-EbAAAUA-glA-HXAAF0A-JDAACiA-LpAADsA-bJA-ONAAAAA-QPAAHMA-STAADIA-UdAAHCA-WhAAGgA-YRAAAWA-afAAGUAAByA-fdA-ePAAIaAABCAABKA-ipAADsA_GXA-lDAAACA-3PA-oJAAHMA-qdAAIaA-sNAAAAA-utAAESA-wfAAGUA-yhAAGgA-0rAADQA-2vAAIQAABAA_FJA-6NAAAAA-8TAADIA--dAAHCA_AhAAGgA_CRAAAWA_EfAAGUAAByAALIAADwA_JpAADsA_3lA_kbA_NXAAIiA_PDAACiA_jdA_SPAABeA_UTAABWA_WrAAEUA_YRAAAWA_aNAAAAA_ifA_hhA_etAAESA_gvAAEWAABUAAFsAAFwAAHiA_mDAACiA_2rA_pNAAAAA_tXA_sdAAC-AAHiA_vPAADQA_1JA_yTAADIA_0tAAESAAGcAABCAAGmBATXBAMbA_7DAAAKA_9PAABeA__rAAEUBALdBACTAABWBAERAAAWBAGNAAAABAItAAESBAKvAAEWAABUAAHiBASrBAPNAAAABARtAAESAAGcAAGmAAAMBCODBBZXBAYlAACiBAapAADsBAcbAAAKBAyVBAfjAAGOBAvJBAiNAAAABAkTAADIBAmPAAHMBAohAABMBAqdAABKBAsfAAAmBAuRAAAWAAByBAxfAAAmAAD-BBGJBA1NAAAABBDjBA4TAADIBA6PAAHMBA8hAABMBA-dAABKBBAfAAAmBBCRAAAWAAByBBFdAABKAAHiBBQjBBPdBBKNAAAABBOrBBNhAACwAAGsAAH8AAFKBBYrBBXdBBUNAAAABBWfAAAmAAD-AAFKAAEABBblAACiBBdpAADsBCNbBB2jBBhVAAAYBBjrAAEUBB1dBBmTAABWBBoPAABeBB0fBBrRAAAWBBzhBBuNAAAABBwtAAESBByvAAEWAABUAAEmAAEoAAC-BB4rAAEUBCMJBCLdBB8TAABWBB-PAABeBCARAAAWBCKVBCDtAAESBCJfBCGNAAAABCIvAAEWAABUAAEoAAAMAAC-AAEAAADwBCQpAADsBEOVBDZjBCUbAAAYBC8XBCXlAAAMBCpPBCaNAAAABCcdAAIWBCeTAADIBCgfAAIMBCihAAIOBCkrAADQBCmtAAESBCovAAIQAABABCrNAAAABCtTAADIBCvRAAAWBC3dBCyrAAIUBC0tAAESBC2vAAISAABUBC5fAAIMBC7hAAIOAAByBDYlBDDPBDAJAAHMBDCdAAIWAABKBDXJBDGNAAAABDITAADIBDKRAAAWBDSdBDNrAAIUBDPtAAESBDRvAAISAABUBDUfAAIMBDWhAAIOAAByAABCAADwBDzXBDylBDdbAAIiBDtJBDgPAAHMBDiTAADIBDkNAAAABDmdAAIKBDofAAIEBDqRAAAWBDshAAICAAByBDxPBDwrAADQAAEAAADyAAAkBEJJBEIbBD3rAAEUBEHdBD6TAABWBD8PAABeBEGlBD_RAAAWBEBNAAAABEDtAAESBEFvAAEWAABUAAAkAAC8AADuBENbBEMrAAEUAAEAAADuBEslBErXBESbAAIiBEmJBEVPAAHMBEjjBEYTAADIBEaNAAAABEcdAAIKBEefAAIEBEgRAAAWBEihAAICAAByBEldAAIKAAHiBEqrBEpdAAC-AAFKAAH8AAACBFIbBFHdBFCJBExPAABeBEzTAABWBE1rAAEUBFBXBE4RAAAWBFAjBE7NAAAABE9tAAESBE_vAAEWAABUAAAkAAACBFGjBFFPAABeAALIAAAkAAHEAAH-BIdpBGGBBFNjAABgBGFVBFslBFRDAAD2BFTXAAHGBFVbAAAUBFnJBFYPAAD0BFadAAHCBFmrBFdhAAGSBFfNAAAABFhTAADIBFjfAAGUBFlRAAAWAAByAACQBFrdBFqPAAD0AABCAABKBFubAAAUBGEXBFxDAAACBFzPAAD0BGDJBF2dAAHCBGCrBF5hAAGSBF7NAAAABF9TAADIBF_fAAGUBGBRAAAWAAByAACQAALEAAAiAAASBG4DBG1XBGKlAAD2BGMbAAAKBGgVBGPjAAHgBGRdAAAqBGThAACwBGfrBGWPAAD0BGYNAAAABGaTAADIBGcRAAAWBGefAAAmAAByAACQBGidAAAqBG0JBGlPAAD0BGzrBGohAAAuBGqNAAAABGsTAADIBGyjBGvRAAAWBGxfAAAmAAByAAASAACQAAFKBG3lAAD2AAAiBH8XBHdlBG8bAADwBHcrBG_dAAC-BHNVBHChAAEmBHEPAAD0BHGfAAEoBHINAAAABHKTAADIBHMRAAAWAAByBHbJBHQPAAD0BHShAAEmBHUNAAAABHWTAADIBHYfAAEoBHaRAAAWAAByAAFKAAECBH7VBH6jBHnbBHidAAHiBHkPAABeBHmrAAGmAACQBHpPAAD0BH5rBHsdAAHiBHuhAAFsBH4JBHxNAAAABHzTAADIBH1RAAAWBH3fAAFwAAByAALEAAECAAAkAAHABIcVBIbjBIGbBIBdAAHiBIDPAABeBIFrAAGmAACQBIIdAAHiBIaJBIZrBIMPAAD0BIOhAAFsBIYlBIRNAAAABITTAADIBIVRAAAWBIXfAAFwAAByAAAiAACQAABKAAD4AAACBMDbBJUBBIhVAAAUBJTjBI6XBIllAACCBInDAAAKBIprAABcBIrPAABeBI5dBIuTAABWBI4hBIxvAABYBIzRAAAWBI1NAAAABI3tAABaAABUAABOAABSBI8rAABcBJSdBJRlBJAPAABeBJCDAAAkBJQJBJFTAABWBJPhBJIRAAAWBJKvAABYBJMNAAAABJOtAABaAABUAABOAABQAAAiAABSAAASBKIDBJXXAAAKBKHlBJwjBJbVAAKCBJdrAAEKBJvdBJgPAABeBJuhBJjTAABWBJlRAAAWBJtfBJoNAAAABJqtAAEEBJsvAAEQAABUAABIAABOAABSBJyrAAEKBKGdBKFJBJ2PAABeBJ4TAABWBKEhBJ7RAAAWBKDVBJ-NAAAABKAtAAEEBKCvAAEQAABUAAASAABOAAEAAABSAAAiBLgXBK1VBKMPAABeBKgjBKfdBKQrAAGmBKSlAAAMBKUTAABWBKehBKXRAAAWBKZNAAAABKbtAAGcBKdvAAGeAABUAABOAABSBK0JBKzdBKylBKlTAABWBKnrAAC-BKxhBKqRAAAWBKstAAEMBKuNAAAABKwvAAEOAABUAABOAAAkAABSAADyBLflBLedBK5rAAC-BLLJBK8PAABeBK-TAABWBLKhBLBRAAAWBLJfBLEtAAEMBLGNAAAABLIvAAEOAABUAABIAABOBLdjBLchBLbfBLQTAABWBLStAAEMBLUPAABeBLWNAAAABLYRAAAWBLavAAEOAABUAABIAABwAAASAABSAAHABL6JBL5lBL4jBLlPAABeBL3dBLoTAABWBL2VBLrrAAGmBL1hBLuRAAAWBLwNAAAABLytAAGcBL0vAAGeAABUAABOAAACAABSAAD4AAAiBMCjBMBdBMAVBL_PAABeAABQAAACAABKAAD4AABEBXonBSfDBOqlBMlXBMWBBMLjAAAkBMNVAAACBMPpAAD2BMRbAAAKBMVdBMUrAAC-AAGmAAHiBMYpAAD2BMabAAAKBMejBMdVAAAMAAAOBMkdBMhJAABKBMjrAAC-AAEAAAK4BNlBBMojAAAkBNIVBMrbAAAUBMtpAAD2BM1dBMwJAAHCBMyNAAE-BM0PAALKAAAcBNHJBM4hAAGgBM6rAAFOBM8tAAEEBM-fAAGUBNANAAE-BNCPAAH4BNERAAFABNGTAAHyAAByAAAgBNKpAAD2BNUrBNNbAAEKBNPJAAFOBNTdBNStAAEEAAGcAAAgBNkdBNjbBNYTAAFEBNaPAAFCBNcNAAE-BNeRAAFABNgtAAEEBNivAAEQAABUAAGmAAHiBNnpAAD2BOHjBOGVBNrbAAKCBNzdBNuNAAE-BNwPAAIWBNyJAAK-AAAcBOFJBN2rAAFOBN4tAAEEBN6NAAE-BN8fAAFWBN-hAAFUBOAPAAH4BOCRAAFABOETAAHyAAByAAAgAAAOBOhJBOKrAAFOBOgdBObbBOOTAAFEBOQPAAFCBOaVBOTNAAE-BOVRAAFABOXtAAEEBOZvAAEQAABUAAAOBOfVBOetAAEEAAGIAAAOAADCBOpdBOorBOlbAAEKBOnPAADQAAAcAAEAAADoBQmXBPjjBPGBBOvVAAACBOxpAABgBOzbAAAKBPBJBO2rAACKBO4dAABKBO6hAABMBO8tAABaBO-fAAAmBPAvAAB2AABABPFdBPEPAAI0AAAcAAAgBPiVBPJpAAHgBPLbAAAKBPTdBPONAAAoBPQPAAIWBPSJAABKAAAcBPhJBPWhAABMBPYNAAJcBPaPAAJaBPcTAAJYBPeRAAJWBPgfAAAmAAByAAAgAAAOBQRpBPmdAAAqBP8BBPpVAAACBPrbAAAKBP7rBPuPAABmBP6JBPxhAAAuBPzTAABsBP1NAABiBP3RAABkBP5fAAAmAAByAAAcAAGmBQQJBP_bAAAKBQPrBQChAAAuBQETAABsBQGPAABmBQOVBQJNAABiBQLRAABkBQNfAAAmAAByAAAOAADCAADoBQfBBQUVAAACBQedBQXbAAAKBQZhAACwBQdrBQcfAAAmAAFwAAFsAAHiBQldBQiJAABKBQkfAAAmAAD-AAK4BRmBBRBjBQqpAABgBRAbBQtVAAAUBQvrAABcBQ_dBQytAABaBQ0vAABYBQ-fBQ3PAALMBQ5NAADWBQ7RAADABQ9TAADMAABUAAEoAAC-AADwBRlVBRgpBRFbAAAUBRNdBRMrBRJPAABmBRLJAAHCAAAcAALGBRfrBReJBRRhAAGSBRTTAABsBRVfAAGUBRXPAABmBRdtBRaNAABiBRcRAABkAAByAAEMAAAgAAC-BRkdBRjbAAAUAADwAAHUAAAMBSGpBSFjBSEVBRvbBRsdAAHiBRurAAGmAAC-BRxdAAHiBSDrBR0PAABmBSCJBR3TAABsBR5hAAFsBR7fAAFwBSBtBR-NAABiBSARAABkAAByAAEMAAAcAAC-AAAOAAEqBSejBSdbBScVBSbdBSMrAAGmBSOPAAHOBSQtAAGcBSafBSTNAAHIBSVRAAHKBSXTAAHmBSZvAAGeAABUAAEoAAHUAAAOAADwAAEqBVXBBTgjBSrVBSkbAAAUBSmpAABgBSqlBSpXAAAMAAAIAADaBStpAABgBTJlBTIXBSxbAACCBTDJBS0rAACKBS2fAACkBS4tAABaBS6NAADWBS8PAADYBS-vAAB2BTARAADABTCTAADMAABUBTHdBTGPAAIwAAAcAAAgAAAIBTfbBTMrAABcBTeXBTddBTQPAALMBTStAABaBTUvAABYBTcfBTXNAADWBTZRAADABTbTAADMAABUAADmAADqAAAIAADaBUiVBUBlBUAXBTlpAAHGBTnbAAAUBTvdBTqNAAIgBTsPAAIwBTuJAAHCAAAcBT_JBTyhAAGgBT0tAAI6BT2NAAJkBT4PAAJiBT6fAAGUBT8RAAJeBT-TAAJgAAByAAAgAAAIBUfpBUEbAAAUBUMdBULrBUIJAAHCBUKPAABmAAAcAAKYBUeJBUdrBUQhAAGSBUSfAAGUBUctBUVTAABsBUXPAABmBUZNAABiBUbRAABkAAByAAKWAAKYAAAgBUhbAAAUAADaBU8pBU7lBU6XBUnbAADwBUpdAAHUBU5rBUsPAABmBU4JBUvTAABsBUxhAAEmBUzfAAEoBU1NAABiBU3RAABkAAByAAAcAAGmAAAIAAKIBVWlBVVXBVQbBVPdBVCrAAC-BVEPAAEwBVGtAAEMBVINAAEsBVKRAAEuBVMTAAEyBVOvAAEOAABUAAHiBVUdBVTrAAC-AAGmAAHiAAAIAAKIBWdpBWcXBVzlBVcbAADwBVedAAHUBVyVBVhjAAAMBVxrBVkPAABmBVwJBVnTAABsBVphAAEmBVrfAAEoBVtNAABiBVvRAABkAAByAAAcAADCAAAOBWbVBWajBWFbBV4dAAHiBV6PAABmBV8NAABiBV-RAABkBWATAAKEBWCfAAFwBWEtAAGcAAK2BWHdAAHiBWZrBWKPAABmBWYJBWNTAABsBWPhAAFsBWRfAAFwBWXtBWUNAABiBWWRAABkAAByAAKWAAAcAAKYAAAkAAAOAAAIBXNlBXMXBW7bBWkjBWjVAAAMAAAOBW6dBWnrAAC-BW5fBWqPAAEwBWstAAEMBW4JBW3VBWwNAAEsBWyRAAEuBW0TAAEyBW2vAAEOAABUAAAOAADyAAE6AAK4BW_jBW-VAAAMAAAOBXLdBXCrAAC-BXKVBXJJBXItBXHfAAIyAAE6AAGIAAEAAAAOAAK4AAAIBXnjBXmVBXlbBXkdBXTrAAGmBXVPAAHOBXjXBXYtAAGcBXifBXbNAAHIBXdRAAHKBXfTAAHmBXhvAAGeAABUAADmAAAIAADqAADaAAAOAAAkBYsDBYHBBX6XBX3jBXulAAAkBXwpAABgBX2dBXzVAAACBX1bAAAKAABEAABSBX5VAAACAAASBYGlBYDVBX-jAAAkBYAbAAAUBYCpAAD2AABEBYFjAAAkAAASAAAiBYdXBYSpBYLlAAD2BYNdAAAqBYRVBYQjAAHgAAB0AAAOBYcdBYbVBYajBYXlAAAMBYZbAAAKAABEAAB0AAAOAABSBYrlBYqVBYpjBYmdBYjpAAD2BYlbAAKCAABEBYopAAD2AABSAAB0AAAOAAAiBZABBY_XBY-lBY1jBYypAABgBY0bAACCAABEBY9VBY4pAAHGBY8dBY7bAAAUAABEAABSAAASAACiAAAIBZQXBZPlBZKpBZFbAADwBZJVBZIjAAAMAAB0AAAOBZOVBZNjAAAMAAB0AAAOAACiAAAIBuPnBhOFBeBXBaoDBZXlAACiBZZbAAAKBZ9VBZcjAAGOBZkdBZfBAAACBZhpAAAqBZjNAAAoAAAQBZmhAACwBZofAAAmBZ8NBZ7RBZ6PBZ5TBZuBAAACBZwpAADsBZyrAAIIBZ4JBZ1tAAESBZ3vAAIGAABAAAD-AABqAACaAACYAAAQBaLdBaApAAAqBaIjBaDBAAB0BaFJAABKBaHNAAAoAAAQBaKNAAAoAAAQBaljBaOBAAB0BakJBaRhAABMBajNBaUfAAAmBaiRBahTBagPBaZpAADsBabrAAIIBadtAAESBafvAAIGAABAAACaAABqAACYAAAQAAFKBanpAADsAAHiBb6lBarbAAIiBbTVBauBAAF0BawfAAIEBayhAAICBa-dBa9NBa2jAAAMBa8RBa5pAADsBa7JAAIKAAD-AACYAAAQBbSNBbRRBbQPBbPTBbEjAAAMBbGpAADsBbIrAAIIBbOJBbLtAAESBbNvAAIGAABAAAD-AABqAACaAACYAAAQBbzjBbWBAAB0BbuJBbZdAAIKBbbfAAIEBbtNBbehAAICBbsRBbrTBbqPBbjpAADsBblrAAIIBbntAAESBbpvAAIGAABAAACaAABqAACYAAAQBbydBbxhAAICAAGsAAFKBb1pAADsBb5dBb4rAAC-AAGmAAHiBc0BBcbVBb-jAAB0BcAbAAAUBcGdBcDhAAGgBcFNAAIgAAAQBcIhAAGgBcaNBcZPBcYRBcXTBcOpAADsBcQfAAGUBcSrAAIIBcUtAAESBcWvAAIGAABAAABqAACYAACaAAAQBcdjAAB0BcfpAADsBczdBcyNBcjrAAIIBcxPBcwRBcvTBcubBcpvAAEWBctfBcshAAByAAFsAAFwAAGmAAFqAAFuAAFMAAFyAAHiBdUVBdTjBc8dBc5bAAAYBc7NAAIYAAAQBc-bAAAYBdAhAAIOBdSNBdRPBdQRBdPTBdGpAADsBdIfAAIMBdKrAAIIBdMtAAESBdOvAAIGAABAAABqAACYAACaAAAQAAAkBdWpAADsBdarBdZbAAEUAAH-BeAjBdvJBdubBdtdBdsPBdrfBdqhBdpNBdkvAAEWBdoRBdnTAAByAAG2AAG6AAGqAAGwAAGyAAG-AAHEAAH-Bd_PBd-bBd9dBd8fBd7hBd6NBd5RBd4TAAByAAG0AAG4AAGoAAGsAAGuAAHCAAH8AAG8AAAkBgPVBeqBBeFjAAB0BeHbAAAUBenlBeKDAACiBeQdBeNhAAGgBePNAAIgAAAQBeShAAGgBemJBelNBeWfAAGUBekRBejTBeiPBebpAADsBedrAAIIBeftAAESBehvAAIGAABAAACaAABqAACYAAAQAABKBeppAADsAADwBfUjBfPlBeuDAACiBe2dBexbAAAYBezhAAIOBe1NAAIYAAAQBe4hAAIOBe6bAAAYBfONBfNJBe-fAAIMBfMRBfLTBfKPBfDpAADsBfFrAAIIBfHtAAESBfJvAAIGAABAAACaAABqAACYAABKAAAQBfRpAADsBfTbAAAYAADwBf2lBfXDAACiBfZpAADsBfvJBfuNBfdrAAIIBftbBfsPBfrTBfqRBfpdBfkvAAEWBfofBfnhAAByAAEcAAEgAAC8AAEaAAEYAACuAADuAAEeBf1PBf0bBfzrAAEUAAEAAADuAADyBf4pAADsBgODBgNbBgMfBf9rAAEUBgLdBgKPBgJhBgINBgDvAAEWBgHRBgGTAAByAAEiAAEkAACEAAEmAACqAAC-AAEoAADwAAAkBgxlBgSDAACiBgwBBgVjAAB0BgtdBgobBgZpAADsBgbrAAEUBgnhBgmfBglTBgkNBgjPBgiRAAByAAFuAAFMAAFyAAFqAAFwAAFsBgsNBgrrAAIIAAGmAAAQBgvpAADsAAHiAAACBgzpAADsBhNjBg2BAAB0BhMDBg7rBg6bAAEUAADwBhLdBhKbBhJPBhIfBhHhBhGNBhFRBhETAAByAAEiAAEkAACEAAEmAAEoAACqAADwAAC-AAACAAAMBocBBkpDBieXBh5jBhUlAAAkBhedBhXVAAACBhZJAABKBhbbAAAKBhdNAAAoAAAQBh4JBhhhAABMBhjbAAAKBhlfAAAmBh3NBhorAACKBh2RBh1TBh0PBhtpAABgBhvVAAACBhxtAABaBhzvAAB2AABAAACaAABqAACYAAAQAADoBh7VAAACBiDdBh-pAAAqBiAbAAAKBiCNAAAoAAAQBiFbAAAKBidJBiIhAABMBicpBibPBiMlAAD2BiaNBiPfAAAmBiZRBiYTBiXrBiWtBiVvAABUAAGeAAGcAAGmAABqAACYAAAQAACaAAHiAAAgBjklBjDVBiijAAAkBiqdBilbAAAUBinJAAHCBipNAAIgAAAQBjCJBitbAAAUBivhAAGgBjBNBjAPBizpAAD2Bi_RBi-TBi3rAAFIBi5fAAGUBi7tAAEEBi9vAAHsAABAAABqAACYAACaAAAQAADoBjFjAAAkBjfdBjabBjJpAAD2BjLrAAEKBjZPBjYNBjXTBjWRBjRvAAEQBjVfBjUhAAByAAFsAAFwAAFuAAFqAAFyAAFMBjeNBjdrAAFIAAGmAAAQBjjJBjipAAD2AAHiAADoBkMdBjzVBjobAAAUBjypBjrjAABgBjtJAAHCBjxPBjwNAAIgAAAQAAAcAADwBkLjBj2pAABgBj6rBj5bAABcAADwBkKbBkJPBkIfBkHTBkAvAABYBkGNBkFRBkEhAAByAAEmAAEkAACEAAEiAAEoAACqAADwAAAMBkopBknJBkQjAABgBkmVBkThAAGgBkVbAAAUBkXfAAGUBklNBkkRBkjTBkiPBkhrBkgtBkfvAABUAAEOAAEMAAC-AACaAABqAACYAAAQAAAMAADoAAHUBnNJBlkjBlJlBlIXBkvVAAAMBkxbAACCBkzfAACkBlHNBk2rAACKBk4hAACyBlGRBk7dAAHoBlFTBlEPBk_pAABgBlBtAABaBlDvAAB2AABAAACaAABqAACYAAAQAAAIBlLpAABgBljbBlOrAABcBlidBlRVAAAUBlhXBlgfBlfhBlWvAABYBleNBldPBlcRBlbTAAByAAJoAAJmAAJqAACAAAK0AADmAAAIAADqAADaBmaVBlnbAAAUBmBlBmAXBlrhAAGgBltdAAHCBlvfAAGUBl_NBl-RBl9TBl8PBl1pAAHGBl3rAAJEBl5tAAI6Bl7vAAJCAABAAACaAABqAACYAAAQAAAIBmZXBmEdAAHCBmYpBmHhAAGgBmJfAAGUBmXNBmWRBmVTBmUPBmTtBmSrBmRvAABUAAKaAAKYAAKWAACaAABqAACYAAAQAADaAAAIBnMlBnLXBm0pBmfbAADwBmhdAAHUBmjhAAHQBmzNBmyPBmxRBmwTBmvrBmutBmrfAAEoBmtvAABUAAGeAAGcAAGmAABqAACYAACaAAAQBnKdBnHbBm4rAAC-BnGfBnFhBm8tAAEMBnENBnDPBnCRBnBTAAByAAFqAAFuAAFMAAFyAAFsAAFwBnJrAAC-AAGmAAHiAAAIAAKIBobXBn2lBn1dBnYjBnTVAAAMBnVbAACCBnXNAAHoAAAQBneVBnbbAAAUBndNAAIgAAAQBngpAAHUBnwbBnjrAAC-BnvPBnuTBntNBnsRBnrfBnqhAAByAAFsAAFwAAFuAACOAAFqAAFMBn0PBnzrAAC-AAGmAAAcAADoBoadBoDVBoApBn7jAABgBn9bAAAUBn_NAAIgAAAQBoCbAAAUAADaBoZjBoYPBoVbBoIpAABgBoKrAABcBoUTBoTNBoSRBoRfBoQhAAByAAK0AADmAAJmAACAAAHkBoXpAABgAADaAAHMAAKIAADoAAAIBsODBrPJBpYXBohdAABKBo9jBo8VBollAAAMBonhAABMBopbAAAKBo7NBosfAAAmBo6RBo5TBo4PBoxpAAHgBozrAAFcBo1tAAI-Bo3vAAJIAABAAACaAABqAACYAAAQAAAOBpXpBpAbAAAKBpWVBpDhAABMBpVNBpGlAAD2BpUPBpJfAAAmBpTRBpSTBpRrBpQtBpPvAABUAAGKAAGIAADCAABqAACYAACaAAAQAAAOAAK4BqQlBp1jBp0VBpddAAK-BpfbAAKCBphhAAFUBpzNBpyPBplpAAD2BpxRBpwTBpprAAFIBprfAAFWBpttAAEEBpvvAAHsAABAAABqAACYAACaAAAQAAAOBp3pAAD2Bp5rAAFOBqPVBqONBqNdBqMPBqLRBqKTBqBtAAEEBqJbBqEvAAEQBqIfBqHhAAByAAE2AAE6AAGIAAE0AAE4AAA6AADCAAAwAAAOBq4pBq3jBq2VBqVdAAHiBqlbBqYhAAKUBqkPBqbfAAFwBqjTBqiNBqhRBqgrAAGmAAC-AACYAAB6AABqAACaBqnhAAKUBq1NBq0PBqzRBqyTBqxrBqwtBqvvAABUAAEOAAEMAAC-AABqAACYAACaAAAQAAAOAAEqBrOjBrNbBrMVBrLdBq-rAAGmBrKfBrJPBrIhBrHNBrGRBrFTAAByAAEiAAEkAACEAAEmAACqAAEoAAHUAAAOAADwAAEqBsNVBr2jBr1dBrcXBrVlAAAMBrXpAAAqBrZNAAAoBrbbAAAKAAAQBrilBrfbAAKCBrhNAALAAAAQBrkpAAHiBr0bBrzPBrorAAGmBryTBrxNBrwRBrvfBruhAAByAAEmAAEoAAEkAACEAAEiAAHMAADwAADoBsMdBr_XBr6pAAAqBr-PBr9NAAAoAAAwAAA6BsLlBsKPBsHNBsEpAAD2BsGrAAFIAAEABsJpAAD2AAAwAAHMAAEqAADoAAAOBuOVBtXjBs8bBspdBsUpAAHiBsYlBsXXAAAMAAAIBsoXBsnPBscrAAGmBsmfBslTBskNBsjRBsihAAByAAK0AAJmAACAAAJoAADmAAJqAAAIBstlBssXAAAMAAAIBs7pBs6JBsxfAAFwBszhAAKUBs5TBs4PBs3tAAGcAAK2AACaAABqAADoAADqBtWXBs_lAAAMBtVpBtCdAAHiBtUJBtFhAAKUBtTNBtSRBtRTBtQPBtPtBtOrBtNvAABUAAKaAAKYAAKWAACaAABqAACYAAAQAAAgAADaAAAIBt1pBt0XBtzlBtcdAAHUBtebAADwBtyJBtxNBtihAAHQBtwPBtvRBtuTBtttBtofAAEoBtsrBtrvAABUAAGKAADCAAGIAABqAACYAACaAAAQAAAgAAAkAAAIBuNXBuMlBuLdBt6rAAC-BuKPBuJNBuIfBuHRBuGTBuDbBuChAAByAAE2BuFtAAIyAAGIAAE0AAE4AAE6AAAwAAA6AAK4AAAkAAAIAAAOBy7pBxYXBvPDBuUlAAD2BuWdAAAqBuyVBuZhAACwBubjAAHgBudbAAAKBuxPBugfAAAmBuwRBuvTBuuNButrBumBAAACBusFBurtBuqvAABUAAFGAAEGAAB0AACQAAAQAABqAACYAACaBu0bAAAKBvOjBu3BAABgBvNFBvMJBu7hAABMBvLNBvKPBvJTBvIRBvHrBvCfAAAmBvGtBvFvAABUAAFGAAEGAACQAACYAABqAACaAAAQAAFKAAAOAAASBv5BBvSjAABgBv4VBvVlAAHGBvhdBvYhAAGgBvabAAAUBvgPBvdfAAGUBvfNAAIgAAAQAACaBvjbAAAUBv3FBvmhAAGgBv2PBv1RBv0TBvzNBvyrBvtfAAGUBvxtBvwvAABUAAFGAAEGAACQAAAQAABqAACYAACaAACiAAASBw3VBwWlBv9dAAHUBv_bAADwBwBhAAHQBwVPBwEfAAEoBwURBwTTBwSNBwRrBwOFBwNtBwMvAABUAAFGAAEGBwQjAAAMAAB0AACQAAAQAABqAACYAACaBw2jBwZdAAHiBwjbBwchAAKUBwiPBwhTBwgtAAGcAAEGAABqAACaBw1FBwmhAAKUBw0PBwzRBwyTBwxNBwwrBwvtBwuvAABUAAFGAAEGAACQAAAQAABqAACYAACaAACiAAAkBw7bBw6lAADwAAHABxXlBw-dAAHUBxWFBxVjBxUJBxDhAAHQBxTNBxSTBxRPBxQRBxPrBxOtBxLfAAEoBxNvAABUAAFGAAEGAACQAACYAACaAABqAAAQAAFKAAASAAAOAAHABx8bBxfBBxcVAAAUBxejAABgAAASBx3VBxyjBxjdAAHiBxxlBxmDAAD2BxohAAKUBxwJBxvPBxuTBxttAAGcAAEGAABqAACaAABKAAAiBx2DBx1lAAD2AAAiAAD4Bx7DBx6lAAD2AAAiAAACBy6lBx_DAAD2By5FByajByDBAABgByZVByGdAAHiByIhAAKUByYPByXTByWRByVNByUrByTJByStByRvAABUAAFGAAEGAABKAACQAAAQAACYAABqAACaAAACBy4VBy3BByidByfhAAGgByhJAAHCAABMBykhAAGgBy2JBy1NBy0TByzrByyRByxPBysfAAGUBywtByvvAABUAAFGAAEGAACaAACYAACQAABqAAAQAABKAAD4AAASAAAIAAAiB0tXBz4VBz3dBzEBBzBDAAACBzDbAAAUAABEBzODBzJjBzIbAAAKAABEBzNPBzMbAAAKAABEAABmBzyFBzxbBzWrBzTjAAGmBzVlAAC-AAAkBzwPBzvfBzuhBzjjBzclAAAMBziTBzhNBzgRAAByAABkAABiAABsBztlBzmtAAEMBzsTBzrNBzqRAAByAABkAABiAABsAAAkAABwAABIAABmAABEBz2lBz1jAAAMAAB0AACiAABSB0sjB0VBB0UbBz9lAACCBz_DAAAKB0BrAABcB0TFB0SPB0RdB0QTB0PRB0IvAABYB0ONB0NhB0MfAAByAABIAABwAABiAABkAABsAABSAABmAACiAABEB0rbB0YDAAAKB0qlB0pdB0crAAC-B0ohB0nfB0mPB0lTB0kNB0jRAAByAABkAABiAABsAABmAABIAABwAABSAAHAAABEAAASB2llB1oDB1RVB1QdB01BB00bAAAUAABEB05jB04bAAKCAABEB0_rB0-PB09NAAFIAABiAABmB1PFB1OPB1NbB1MfB1LhB1KNB1JTB1IRAAByAABkAABsAABiAABwAABIAABEAABmAAB0AABSB1njB1UBAAAkB1mbB1XrAAEKB1ldB1khB1jfB1iPB1hNB1gTB1fRAAByAABkAABsAABiAABmAABIAABwAABSAABEAAASB2kFB2XjB2WdB2DBB1wrB1vbAABcAABEB2CbB1zVAAAUB2BhB2APB1_TB1-fB15vAABYB19NB18RAAByAABkAABiAABIAABsAABmAABwAABEB2VPB2UbB2TVB2IrAAGmB2STB2RhB2QfB2PNB2ORAAByAABkAABiAABIAABwAABsAAACAABEAABmAABSB2jBB2iVB2hdB2chAAGgB2gPB2fbAAAUAABEAABOAABSAAASAAD4AAAIAAAiCvSZCT9LB_AnB6VpB4kXB2tlAAAiB3rDB2wFAAAIB2-jB2zBAAD4B21VAAASB23dAABSB29hB26PAABOB28bAABEAAAUAAGgB3AdAABSB3UBB3DPAABmB3FbAABEB3HVAAACB3TrB3KTAABsB3MhAABwB3OfAABIB3QNAABiB3SRAABkAAByAAGmB3orB3XbAABEB3nVB3ahAABwB3cPAABmB3eTAABsB3gfAABIB3mvB3jNAABiB3lRAABkAAByAABYAAAUB3qbAABEAABcB4DVB3ujAAASB4CBB3xbAABEB4BrB30dAABSB32hAABwB34fAABIB36PAABmB38NAABiB3-TAABsB4ARAABkAAByAAEKAAAkB4FdAABSB4hBB4ejB4ZrB4KFAAB0B4MPAABmB4ObAABEB4QfAABIB4ShAABwB4UNAABiB4WTAABsB4YRAABkAAByB4bPAABmB4dNAABiAAFIB4gbAABEAAKCB4jbAABEAAAUB5aVB4njAAASB4_BB4qbAABEB4-DB4tlAAHAB4vdAABSB49rB4yhAABwB40fAABIB42PAABmB44TAABsB46NAABiB48RAABkAAByAAC-AAAKB5BbAABEB5ZlB5YDB5XrB5GFAACiB5IPAABmB5KdAABSB5MTAABsB5ORAABkB5WvB5RNAABiB5ThAABwB5VfAABIAAByAABYAABcAAAKAACCB5cdAABSB6QBB6HDB5kFB5hlAACiB5jjAAB0AAAMB5mbAABEB6CrB5pPAABmB5rfAABIB5thAABwB55jB5wlAAAkB54tB5zTAABsB51NAABiB53RAABkAAByAAEMB6BlB58TAABsB5-NAABiB6ARAABkAAByAAAMB6GjB6FlAAAkAAC-AAGmB6NjB6KPAABmB6MbAABEAAAKB6PbAABEAAAKB6UDB6TbAABEAAAUAAACB75XB7WbB6ZlAAAiB7VDB6cFAAAIB68jB6fVAAASB6hBAAD4B63dB62hB6lJAABKB6nNAAAQB6pTAABqB6rrAACQB6tRAACYB6vPAACaB61fB6ytAAEGB60vAAFGAABUAAGUAAGgB67hB66JAABMAAHCAAGgB7UBB6_VAAACB7TdB7ShB7DPAACaB7FTAABqB7HRAACYB7JNAAAQB7LrAACQB7NJAABKB7PtAAEGB7RvAAFGAABUAAKUAAHiAABgAAD2B70BB7dVB7aDAAACB7clAAAiAAD2B7jjB7gDAAD4B7ilAAAiAAD2B7zdB7mlAAAiB7yDB7xhB7qJAABKB7sPAACaB7uTAABqB7wtAAEGAAGcAAKUAAD2AAHiB74VB73jAAASAABgAAAUB-DDB9aBB8dVB8abB7_lAAHAB8ZdB8CFAAAOB8EjAAASB8GJAAFKB8YhB8JNAAAQB8LTAABqB8NPAACaB8PRAACYB8RrAACQB8TtAAEGB8XfB8WvAAFGAABUAAEoAAHQAAHUB8clAAHAAADwB8_lB8gjAAAkB8-dB81bB8kFAACiB80hB8nPAACaB8pRAACYB8rTAABqB8tNAAAQB8vrAACQB8xtAAEGB8zvAAFGAABUAAKUB89hB84PAACaB86TAABqB88tAAEGAAGcAAKUAAHiB9ZdB9YbB9XhB9EPAACaB9WfB9HRAACYB9JTAABqB9LNAAAQB9NrAACQB9RFB9QjAAB0AAAMB9TtAAEGB9VvAAFGAABUAAEoAAHQAADwAAHUB-CjB9dVAAASB-BlB92dB91bB9iFAACiB90hB9lPAACaB9nRAACYB9pTAABqB9rNAAAQB9trAACQB9zfB9wtAAEGB9yvAAFGAABUAAGUAAGgAAAUB-AhB9_bB96PAACaB9-fB99NAAAQAAIgAAGUAAAUAAGgAAHGAABgB-_lB--dB-jVB-ibB-JjAAASB-hBB-MFAAAOB-OJAAFKB-ghB-RNAAAQB-TPAACaB-VTAABqB-XRAACYB-ZrAACQB-ffB-ctAAEGB-evAAFGAABUAAAmAABMAABgAAAKB-9hB-8jB-7bB-oPAACaB-6fB-rRAACYB-tTAABqB-vNAAAQB-xrAACQB-5BB-0FAAB0B-2tAAEGB-4vAAFGAABUAAACAAAmAAAKAAHgAACwAAAqAAD2CMCFCE1BCBEDB_FVAAAOB_9jB_gpB_JXAAAIB_LlAAAkB_NdAAK4B_frB_QPAAA6B_SNAAAwB_UfAAE6B_WRAAE4B_YTAAE0B_cbB_btAAGIAAIyB_ehAAE2AAByAAC-B_iXAAAIB_klAAAkB_8dB_7bB_oJAAAgB_qNAAAQB_6hB_tPAACaB_vRAACYB_xTAABqB_ztAAGIB_5fB_2rAADCB_4vAAGKAABUAAEoAAHQAADwAAHUCAZbCAAXAAAICAYlCADpAADaCAXdCAGJAAAgCAWhCAJNAAAQCALRAACYCANTAABqCAPPAACaCARtAAKWCATrAAKYCAVvAAKaAABUAAKUAAHiAAAMCAtdCAqlCAdpAADqCAfJAADoCApfCAohCAjTAABqCAlPAACaCAntAAK2AAGcAAKUAAFwCAsXAAAIAAAMCBDpCBAlCAxXAAAICAzPAAJqCA_rCA2fAADmCA4TAAJoCA6NAACACA8RAAJmCA-hAAK0AAByAAGmCBCXAAAIAAAMAAHiCCEJCBHVAAAOCBfjCBKdAADoCBYXCBNlAAEqCBPPAAHMCBTNCBSpAAAwAAD2CBXpCBWrAAEAAAFIAAD2CBepCBbPAAA6CBdNAAAwAAAoAAAqCBhdAADoCB7XCB2lCB1pCBmbAADwCBoPAAHMCB0rCBrTAAEiCBtNAACECBvRAAEkCBxfAAEoCBzhAAEmAAByAAGmAAHiCB6bCB5NAAAQAALAAAKCCCDlCCCpCCBNCCAbAAAQAAAKAAAoAAAqAAAMCD8XCDFlCCepCCJjAAEqCCLbAADwCCNVAAAOCCPdAAHUCCdrCCSfAAEoCCUPAACqCCWhAAEmCCYNAACECCaRAAEkCCcTAAEiAAByAAGmCCgjAAEqCCiVAAAOCDEdCC1bCC0hCCnNAAAQCCpPAACaCCrRAACYCCtTAABqCCvrAAC-CCxtAAEMCCzvAAEOAABUAAKUCDDhCC4PAACaCDCfCC7TAABqCC9NAAB6CC_RAACYCDBrAAC-AAGmAAFwAAKUAAHiCDhjCDgpCDfrCDKVAAAOCDMNAAAwCDOdAADCCDQPAAA6CDSRAAE4CDUTAAE0CDetCDXbAAGICDdvCDafAAE6CDchAAE2AAByAAEQAAEEAAFOAAD2CDjVAAAOCD7dCD6bCD5hCDoNAAAQCDqPAACaCD4pCDtRAACYCDvTAABqCD3rCD2fCD1tCD0vAABAAAHsAAEEAAFWAAFIAAD2AAFUAAKCAAK-CE0dCEZjCEApAAK4CEYbCEDVAAAOCEXhCEGNAAAQCEWlCEJPAACaCEVfCEMRAACYCEOTAABqCEQrAADCCEStAAGICEUvAAGKAABUAAAmAAD2AABMAAAKCEbVAAAOCEzlCEyhCExbCEgNAAAQCEwfCEjRAACYCElTAABqCEnPAACaCEvpCEurCEttCEsvAABAAAJIAAI-AAFcAAHgAAAmAAAKAABMAAAMAABKCIpDCGGJCE5XAAAICFflCE8dAADoCFUVCE_jAAKICFBPAAHMCFFbCFEpAADaAABgCFTpCFSrCFJTAAHkCFLNAACACFNRAAJmCFPfAADmCFRhAAK0AAByAABcAABgCFYpCFXbAADaAAAUCFejCFdbCFcNAAAQAAIgAAAUAABgCFhdAADoCF_jCF6VCF5pCFqbCFnPAAAcCFprAAGmAAC-CF4rCFtPAAFMCFvTAAFqCFxNAACOCFzRAAFuCF1fAAFwCF3hAAFsAAByAAC-AAHUCF-bCF9NAAAQAAIgAAAUCGFVCGEbCGDNAAAQAAHoAACCAAAMCHwjCG7VCGKlAAKICGMXAAAICGkpCGPdAAHiCGTbCGSrAAGmAAC-CGjrCGWfAAFwCGYhAAFsCGitCGbNAAFyCGdPAAFMCGfRAAFuCGhTAAFqAAByAAEMAAC-CG6bCG5dCG4hCGpNAAAQCGrPAACaCGtRAACYCGvTAABqCGxrAAGmCGztAAGcCG3fCG2vAAGeAABUAAEoAAHQAAHUAADwCHvbCHWlCG_XAAAICHVdCHCpAADaCHUhCHTfCHGNAAAQCHIRAACYCHKTAABqCHMPAACaCHOtAAKWCHQrAAKYCHSvAAKaAABUAAGUAAGgAAHCCHYXAAAICHuhCHtdCHsfCHdNAAAQCHfRAACYCHhTAABqCHjPAACaCHrpCHqrCHptCHovAABAAAJCAAI6AAJEAAHGAAGUAAHCAAGgAAAUCIMlCILpCH0bAADaCIKrCH3dAADqCIJVCH6XAAAICH8fAADmCH-hAAK0CIIvCIBNAACACIDPAAJqCIFRAAJmCIHTAAJoAAByAABYAAAUAABcAABgCIOXAAAICIoVCInbCImfCITNAAAQCIlrCIkhCIXRAACYCIjdCIaTAABqCIcPAACaCIipCIhtCIgvAABAAAB2AABaAABgAAHoAACyAACKAACkAACCAAAMCK1XCJwlCJJdCIupAAHUCIwJAADoCJIjCIzVAAAMCJHhCJGbCJFfCI4NAAAQCI6RAACYCI8TAABqCI-PAACaCJArAAC-CJCtAAEMCJEvAAEOAABUAAGUAAAUAAGgAABgCJjVCJMjAAAMCJipCJfrCJQbAADwCJSPAACqCJUfAAEoCJWTAAEiCJevCJZNAACECJbRAAEkCJdhAAEmAAByAABYCJhbAADwAABcAABgCJvbCJmpAADwCJujCJtJCJqPAAAcCJsNAAAQAAIgAAHCAABgAAAUCKSVCKRjCJ4dCJ1JAADoCJ3pAAHiAAD2CJ-bCJ7NAAAQCJ9rAAGmAAFICKQpCKPrCKCPAAFMCKENAAFyCKGTAAFqCKIRAAFuCKOvCKLfAAFwCKNhAAFsAAByAAEQAAEKAAD2AAAkCK0jCKtdCKWJAADoCKsbCKrhCKaNAAAQCKcPAACaCKqpCKfRAACYCKhTAABqCKprCKofCKntCKmvAABAAAHsAAEEAAGUAAFIAAD2AAGgAAAUCKzbCKyJCKxNAAAQAAIgAAHCAAAUAAAkCLbjCLaVCLTdCLSbCK7JAAAgCLRhCK-pAAHiCLAPAACaCLQlCLDNAAAQCLPfCLGRAACYCLITAABqCLKrAAGmCLMtAAGcCLOvAAGeAABUAAAmAAD2AABMAAAKCLZpCLYbCLXNAAAQAAAoAAAKAAAqAAACCMBlCL4dCLfJAADoCL3hCL2bCL1fCLkNAAAQCL0rCLnRAACYCLpTAABqCLrPAACaCLzpCLyVCLxtCLwvAABAAAB2AABaAAACAABgAACKAAAmAAAKAABMCMAVCL_JCL-bCL9NAAAQAAAoAAAKAABKAAACAAAkCPQXCNDVCMilCMhpCMIjAAAMCMgBCMLDAAACCMdrCMOdAAC-CMQbAADwCMSPAACqCMUfAAEoCMWhAAEmCMYNAACECMaRAAEkCMcTAAEiAAByCMfbAADwAAEUAAB0AADsCNCDCMlBAAACCNBjCMqdCMppAAHiAADsCMwbCMtNAAAQCMvrAAGmAAIICNApCM_rCM0hAAFsCM2fAAFwCM4TAAFqCM6NAAFyCM8PAAFMCM-RAAFuAAByAAEUAADsAAB0AACiCOpBCOAjCNflCNepCNJDAAAkCNLbAADwCNNfAAEoCNdrCNQdAAC-CNSPAACqCNUhAAEmCNWNAACECNcvCNZRAAEkCNbTAAEiAAByAAEWAAEUAADsCN_DCN-pCNpJCNkPAADyCNmbAADuCNorAAEAAAEUCNrNAAEeCN9rCNubAADuCNwPAACuCNyTAAEYCN0RAAEaCN2dAAC8CN8vCN5fAAEgCN7hAAEcAAByAAEWAAIIAADsAACiCOGlCOFpCOEbAADwAAAYAADsCOoDCOhdCOghCOfbCOMNAAAQCOOJAABKCOefCORRAACYCOTTAABqCOVPAACaCOdpCOcrCObtCOavAABAAAIGAAESAAIIAADsAAIMAAAYAAIOCOnbCOmhCOlNAAAQAAIYAAIOAAAYAACiCPPjCPObCOvlCOupAADwAADsCPNDCPIdCPHhCO0JAABKCO2NAAAQCPGfCO5RAACYCO7TAABqCO9PAACaCPFpCPErCPDtCPCvAABAAAIGAAESAAIIAADsAAGUAAGgCPMhCPLNAAAQAAIgAAGgAACiAAAUAAB0CSqDCRZlCQgBCQBVCQApCP9rCPYjAAAkCPqJCPbPAAG8CPdbAAH8CPfdAAHCCPhfAAGuCPjhAAGsCPlNAAGoCPnRAAG4CPpTAAG0AAByCPsbAAH-CPudAAHECPwPAAG-CPyfAAGyCP0hAAGwCP2NAAGqCP8vCP5RAAG6CP7TAAG2AAByAAEWCP_bAAH-AAEUAADsCQDjAAAkCQbdCQabCQZhCQINAAAQCQKPAACaCQMRAACYCQOTAABqCQYpCQXfCQWrCQVtCQUvAABAAAIGAAESAAIIAAIMAADsAAIOAAAYCQfbCQeNAAAQAAIYAAAYCQ6VCQ5jCQ4pCQldAAHiCQnNAAFyCQ3rCQqPAAFMCQsRAAFuCQuTAAFqCQwbAAGmCQ2vCQzfAAFwCQ1hAAFsAAByAAEWAAIIAADsAAB0CRYjCRXbCRSdCRRhCRANAAAQCRCPAACaCRERAACYCRGTAABqCRQpCRPfCROrCRNtCRMvAABAAAIGAAESAAIIAAGUAADsAAGgCRWhCRVNAAAQAAIgAAGgAAAUAAB0CSpbCSCVCRjjCRipCRfdAAHiCRhrAAGmAAC-AADsCSBBCRqJCRndAAFKCRphAAGsAAICCSAdCR_fCRuNAAAQCR-hCRxRAACYCRzTAABqCR1PAACaCR9pCR8rCR7tCR6vAABAAAIGAAESAAIIAADsAAICAAIEAAIKAAB0CSoBCSnfCSmhCSbdCSINAAAQCSKRAACYCSMPAACaCSOTAABqCSajCSZpCSYrCSTJAAD-CSXtCSWvAABAAAIGAAESAAIIAADsAAAMCSdNAAAQCSljCSgRAACYCSkpCSjJAAD-AAIKAADsAAAMAAICAAIEAAF0AAIiCT8lCT7bCTYVCTLdCSyjCSxpAAHiAADsCTKBCS1JAAFKCTJhCS4NAAAQCTIfCS7RAACYCS9TAABqCS_PAACaCTHpCTGrCTFtCTEvAABAAAIGAAESAAIIAADsAAAmAABMAAB0CTXpCTQjCTPNAAAQAAAoCTWBCTVJCTUNAAAQAAAoAABKAAB0AAAqCT6jCTzdCTyhCTxfCTeNAAAQCTgRAACYCTiPAACaCTkTAABqCTwBCTvpCTurCTpJAAD-CTttCTsvAABAAAIGAAESAAIIAADsAAACAAAmAACwCT5BCT4pCT3NAAAQAAAoAAAqAAACAAGOAAAKAACiChLFCVonCUlDCUSBCUDXAAAICUFlAACiCULpCUIVAAAOCUKjAAB0AAAMCURbCUOVAAAOCUQjAAB0AAAMAADwCUUXAAAICUWlAACiCUgjCUZVAAASCUfpCUcdAABSCUebAABEAAAUAAHGCUkpCUjbAABEAACCAABgCVLBCU2XCUplAAAiCUrVAAAOCUtjAAB0CUxdCUwpAABSAAD2CU1pCU0bAABEAAKCAAD2CVCpCU5dAABSCU7VAAAOCU9jAAB0CVBlCVAbAABEAAAKAAAMCVKlCVJdCVGVAAAOCVIjAAB0AAHgAAAqAAD2CVZXCVOlAAAiCVSVCVRjAAASAAAkCVYjCVXbCVWpAABEAAD2AAAUAAAkCVdjCVcVAAASAAACCVnlCVmpCVhdAABSCVlVCVkbAABEAAAKAAACAABgAAAkCayDCX7BCW2pCWHlCVujAAAkCVwVAAAOCVybAADaCV0dAADqCWGrCWFPCV4XAAAICWEtCV7fAADmCWDNCWCRCWBTCWAvAABUAAGeAAHmAAHKAAHIAAGcAAHOAAGmCWJXAAAICWbbCWYjCWNdAAK4CWXrCWQVAAAOCWSJAAEACWUtAAGICWWfAAE6AAIyAAC-CWaVAAAOAAAMCWzjCWedAAK4CWyrCWhfAAE6CWxPCWwtCWlJAADyCWnVAAAOCWvNCWuRCWtTCWsvAABUAAEOAAEyAAEuAAEsAAEMAAEwAAC-CW1VAAAOAAAMCW4XAAAICXilCW7VAAAOCW9jAAAkCXTbCXSdCXBrAAKYCXRPCXEJAAAcCXQTCXPhCXOfCXJtAAKWCXNNCXMRAAByAABkAABiAAFwAAFsAABsAABmAAHiCXhdCXgPCXfNCXeRCXdTCXcfCXbtAAK2AAGcAAFwAAKEAABkAABiAABmAAHiCX6bCX5dCXmVAAAOCX4jCXprAADCCX3PCXsJAAAcCX2TCX1hCX0fCXzNCXyRAAByAABkAABiAAEoAAEmAABsAABmAAAMAAHUAADwCZzjCYyVCYZpCYAlAAKICYCXAAAICYIbCYFdAAHiCYHrAAGmAAC-CYKdAAHiCYYrCYXPCYWtCYVNCYURCYTTCYSvAABUAAEOAAEyAAEuAAEsAAEMAAEwAAC-CYblAAKICYdXAAAICYxbCYwdCYhrAAGmCYvPCYkJAAAcCYuTCYthCYsfCYrNCYqRAAByAABkAABiAAEoAAEmAABsAABmAAHUAADwCZUlCY3pCY2bAADaAAAUCZTbCZMdCY7JAAAgCY9rAAKYCZLhCZKfCZBtAAKWCZJTCZIPCZHNCZGRAAByAABkAABiAABmAABsAAGUAAGSCZOrAAKYCZSJCZRPAAAcAABmAAHCAAAUCZWXAAAICZypCZxbCZqdCZbJAAAgCZphCZotCZnNCZmPCZlfCZkRCZjTAAByAAJgAAJeAAGUAAJiAAJkAAI6AAGgCZwNCZvPCZuJAAAcAAHCAAIwAAIgAAAUAAHGCapVCaopCaNlCZ4bAADaCaMrCZ7XAAAICZ9dAADqCaLPCaKtCaJvCaCfAADmCaINCaHRCaGTAABUAADMAADAAADWAABYAABaAALMAABcCaPXAAAICanbCaWJCaTdAAAgCaVPAAAcAAIwCamrCalfCaktCajNCaiPCahvCagRCafTAABUAADMAADAAAB2AADYAADWAABaAACkAACKAACCAABgCaxbCawpCatlAADaCavXAAAIAAAMAABgAAAUCeolCctXCbuBCbPpCa4jAAEqCa6bAADwCa8VAAAOCa-dAAHUCbOrCbNPCbMtCbDfAAEoCbLNCbKRCbJTCbIvAABUAAGeAAHmAAHKAAHIAAGcAAHOAAGmCbRjAAEqCbTVAAAOCbpbCbodCbXrAAC-CbnPCbaJAAAcCbmTCblhCbkfCbftAAEMCbjNCbiRAAByAABkAABiAAFwAAFsAABsAABmAAHiCbtdCbsrAAC-AAGmAAHiCcUjCbxVAAAMCb3pCb0dAAHUCb2bAADwAAAUCcTbCcMdCb7rAAC-Cb9JAAAgCcLhCcKTCcJfCcIPCcDtAAEMCcHNCcGRAAByAABkAABiAABmAAGUAABsAAGSCcOrAALGCcSPCcRJAAAcAAHCAABmAAAUCcspCcXbAADwCcrVCcqrCcbdAAC-CcptCcovCcffAAEoCcnPCcmNCclRCckTAABUAADMAADAAADWAALMAABYAABaAABcAAAUAABgCdxjCdEpCc3BCcydAAK4Cc2JCc1fAAD-AAAmAABKCdDVCc6dAAHiCdCbCdBhCc-rAAFsCdAfAAFwAAAmAACwAAAKAAACCdwdCdbBCdIJAADoCdabCdLrAADCCdZhCdYTCdXPCdQVAAAOCdWNCdVRCdUfAAByAAAmAABkAABiAABmAABsAAAuAAAKCdvVCdubCdfrAAGmCdtPCdiJAAAcCdshCdrTCdqNCdpRCdofAAByAAAmAABkAABiAABsAAAuAABmAAAKAAACAAAqCePBCd0VAAAOCeOpCeNbCeGdCd5JAAAgCeFhCeENCeDPCeCTCeBRCeAfAAByAAAmAAJWAAJYAAJaAAJcAABMCeMNCeLPCeKJAAAcAABKAAIWAAAoAAAKAAHgCenVCempCelbCeYJCeVdAAAgCeXPAAAcAAI0CekrCejdCeihCehtCegfCefvAABAAAB2AAAmAABaAABMAABKAACKAAAKAABgAAACCguXCfvBCfupCfPjCe2JCevdAADoCexrAAEACe1bCe0PAAAcAADQAAEKCfOrCe5dAADCCe_bCe8VAAAOCe-tAAGIAAEECfNTCfMPCfDVAAAOCfLNCfKRCfJtCfIvAABUAAEQAAEEAAFAAAE-AAFCAAFEAAFOCfRVAAAOCftbCfmdCfVJAAAgCflrCfktCfjNCfifCfhhCfgPCffRCfeTAAByAAHyAAFAAAH4AAFUAAFWAAE-AAEEAAFOCfsNCfrPCfqJAAAcAAK-AAIWAAE-AAKCAAD2CgtjCgOVCgNpCgErCf1dAAHiCf3bAAGmCgDTCgCPCgBNCgARCf_tCf-vAABUAAEQAAEEAAFAAAE-AAFCAAFECgMbCgLJCgIdAAAgCgKtAAGcAAEEAAFOAAEKAAD2CgsbCgrpCgkdCgTJAAAgCgjhCgirCghtCggfCgfNCgePCgdRCgcTAAByAAHyAAFAAAH4AAE-AAGUAAEEAAFOAAGgCgqJCgpNCgoPAAAcAALKAAE-AAHCAAD2AAAUAAAkCg-BCg9pCg8bCg5jCg0dAAK4Cg4JCg3rAAEAAAC-AABKCg7VAAAOAAAMAAAKAAD2ChKjChJVChIpChHbChEdAAHiChGrAAGmAAC-AAAKAAD2AAACAAAkCoHnCk0pChPbAABECj_BCjMDCh1XChcJChVjAAD4ChXdAABKChZVAAACChbPAABQAABeChelAAAiChgjAAD4Ch0PChjdAABSChzTChmVAAACChyrChphAABOChxRChwNChvtChuvAABUAAGeAAGcAAAAAAAWAAGmAABWAABeCihVCh4lAAHACh6dAABSCigrCiPJCh-jAAASCiAhAABwCiCfAABICiOTCiNtCiMPCiLNCiKRCiJvAABUAAEOAAAWAAAAAABeAAEMAABWCifPCieTCiThAABOCidRCiWfAABICictCibNCiavAABUAAEOAAAAAAEMAAAWAABWAABeAAC-CjLPCi4jCilJAADyCindAABSCiplAAAkCi3TCi2rCithAABOCi1RCi0tCizNCiyvAABUAAEOAAAAAAEMAAAWAAC-AABWCi6dAABSCjKrCjJlCjITCi_hAABOCjHRCjGNCjFtCjEvAABUAAGeAAGcAAAAAAAWAABWAAAMAAGmAABeCj-XCjPlAAAiCjnjCjmrCjTdAABSCjVJAAEACjlPCjkTCjZhAABOCjjRCjcVAAASCjiNCjhtCjgvAABUAAEQAAEEAAAAAAAWAABWAABeAAEKCj9VCj8rCjrdAABSCj7PCjuhAABOCj6TCj5RCjyfAABICj4NCj3tCj2vAABUAAEQAAEEAAAAAAAWAABWAABeAAEKAAKCAAAKCkzVCkCjAAASCkcXCkbrCkGdAABSCkIlAAAiCkaPCkZDCkMJAABQCkYTCkPhAABOCkXRCkWvCkVNCkUtAABUAABaAAAAAABYAAAWAABWAAAkAABeAABcCkylCkxDCkwrCkvPCkidAABSCkuTCklhAABOCktvCksRCkrNCkqtAABUAABaAAAAAAAWAABYAABWAABeAABcAAAKAACCAAAUCnMBCmbDClYXCk5VAAACCk7jAAD4ClRbClQdCk_JAABKClBrAACQClPPClOhClFlAAAiClNNClMTClLRClKfAAByAAFwAAAWAADIAAAAAAFsAAD0AAHiClXdClWPClVrAACQAAGmAABeAAHiCl4lClbVAAHACldjAAAkClxbClwPClhrAAECClvdCluhCllJAALECltNClsTClrRClqfAAByAAFwAAAWAADIAAAAAAFsAAHiAAD0Cl3dCl2PCl1rAACQAAGmAABeAAHiCmabCl7rAAECCmZdCmMVCl_JAAFKCmLPCmKhCmJNCmITCmHfCmGRAAByAAAWAAEoAADIAAAAAAEmAAD0CmYhCmXPCmWfCmVNCmUTCmTRAAByAAAWAADIAAAAAAEoAAD0AAEmAAC-AADwCmfXCmelAAAiAAD2CnLlCnKbCm3VCm2dCmlJAAFKCm1PCmorAACQCm0hCmzNCmyTCmtjAAASCmxRCmwfAAByAAAmAAAWAADIAAAAAAAuAAD0AAAqCnJjCnIdCnHhCm8rAACQCnGPCnFNCnETCnDRCnCfAAByAAAmAAAWAADIAAAAAAD0AACwAAAqAAHgAAAKAAD2CoGjCnPVAAASCnplCnobCnTXAAAiCnnDCnmPCnXJAALECnldCnarAACQCnkhCnjNCniTCnhfCngRAAByAAAWAAGUAADIAAAAAAGSAAHCAAD0AAACAAAUCoFDCoEXCoDbCnyJCnvdAABKCnxPAABCAAD0CoCPCoBdCn2rAACQCoAhCn_NCn-TCn9fCn8RAAByAAAWAAGUAADIAAAAAAGSAAHCAAD0AAAUAAHGAAD2AABgCs9BCrEDCrDpCpGVCoplCoObAAH-CoQdAAHECoWJCoTjAAAkCoVPAALIAABeCooPConTComrCobXAAACColRCoejAAAkCokNCojtCoivAABUAAEWAAESAAAAAAAWAAEUAABWAABeCorXAAACCpFbCoyJCovrAAH8CoxdAAFKAAC-CpEPCo3jCo2dAAHiAAIKCpDTCpCNCpBdCpAfCo_RCo-hAAByAAICAAAWAAIEAAIKAAAAAADIAAHMAAIiCp8jCpjXCpOJCpLbAADuCpNrAAEAAAEUCpQbAADuCpirCpTdAAC8CphTCpgPCpXlAAAkCpfRCpeNCpdtCpcvAABUAAEWAAESAAAAAAAWAABeAABWAAEUCpllAAAkCp7bCpsJCppPAADyCprrAAEAAADQCp6PCp5TCp4NCp3dCp2fCp1RCp0hAAByAAICAAAWAAIEAAIKAAAAAADIAAHMAAIiCrCbCqbXCqAlAADwCqWPCqDJAABCCqVNCqUTCqTRCqMdCqLfCqKhAAByAAIOAAIMCqSrCqRtCqQvAABUAAISAAESAAIUAAAWAADIAAAACqaJCqZdAABKAAIWAAHMCrBlCqwPCqvNCquTCqtRCqmdCqlfCqkhAAByAAIOAAIMCqsrCqrtCqqvAABUAAISAAESAAIUAAAWAADIAAAACrANCq_dCq-TCq9fCq8hCq7rCq6tCq5vAABAAAIQAAESAADQAAIOAAIMAADIAAIWAAAAAAAMAAAYAADsCr6XCr5lCr4pCrJbAADwCrhjCrgrCrNJAAEACrPdAAC-CrfTCrePCrdRCrUVAAAMCrctCrXfAAEoCrbNCravAABUAAEWAAAAAAESAAAWAABeAABWAAEUCr3VCr2rCrldAAC-Cr1TCr0PCrpfAAEoCrzRCrshAAEmCryNCrxtCrwvAABUAAEWAAESAAAAAAAWAABeAABWAAEUAAAYAADsAACiCs8lCs7pCs6bCslVCsSJCsJjCsCrAAEACsEdAAFKCsINCsHfAAD-AAAmAAAACsLdAAFKCsRNCsOrAAH8CsQhAAGsAACwAAAACskNCsXjCsWdAAHiAABKCsjTCsiPCshhCsgdCsffCseRAAByAAAWAAAmAABKAABMAAHMAADIAAAACs5jCsqJCspfAAD-AAAmCs4NCs3TCs2PCs1hCs0dCszfCsyRAAByAAAWAAAmAABKAABMAAHMAADIAAAAAAGOAAAKAADsAACiCvRjCuMVCuLpCtelCtDXAAAMCtLbCtGrAAGmCtKNCtJtAAGcAAESAAAACtdDCtcPCtbrCtQdAAHiCtaTCtZRCtYNCtXtCtWvAABUAAEWAAESAAAAAAAWAABWAAEUAABeAAAKCtybCtxDCtirAAGmCtwNCttXCtsPCtnJAABCCtrTCtqtAAGcAAESAADIAADQCtvdAAHiAAC-AAAAAACiCuKXCuJDCt2dAAHiCuIPCuHTCuGrCuFRCuENCt9fAAFwCt_hAAFsCuDtCuCvAABUAAEWAAESAAAAAAAWAAEUAABWAABeAACiAAIiAADsCvQbCu1lCu0pCuRXAADwCuzDCuiPCuVJAALICuhNCugTCufdCuehCudRCucfAAByAAGUAAAWAAGgAAHCAADIAAAACuyJCuxdCuwNCuvtCuufCuthCusrCurvAABAAAIQAADQAAGgAAGUAAESAAAAAAIaAAHMAAACAADsCvPXCvODCvNpCu-JCu7dAABKCu9PAABCAAIaCvMNCvLPCvKTCvJdCvIhCvHRCvGfAAByAAGUAAAWAAGgAAHCAADIAAHMAAAAAADsAACiAAF0AAAUAAB0DO0LDHBFC7inC0vBCx2DCwlVCv4bCvbXAAACCvdlAACiCvfpAAFaCv3dCvijAAB0CvkJAAFKCvmrAAHcCvoPAAF6CvqtAAHaCv2fCv1hCvuNAAF2CvwRAAF4CvyTAAFYCv0vAAHeAABUAAEmAAEoAAHUCwgpCv7jAAB0Cv9lAACiCv_XAAACCwfrCwCPAABmCwQJCwFTAABsCwHdAAHCCwJfAAGuCwLNAABiCwNhAAGsCwPRAABkAAByCwetCwTTAABsCwVdAAIeCwXNAABiCwZRAABkCwbfAAJ8CwdhAAJ-AAByAAEMAALGCwiXAAACCwklAACiAADwCxrXCxGbCwpjAAB0CwrpAADeCwtlAACiCwzJCwwPAABCCwydAABKAAHiCxFdCw2rAAGkCxEhCw5tAAFkCw7NAAFeCw9PAAFiCw_RAAFgCxBTAAFmCxDvAAFoAABUAAFsAAHiCxcpCxJjAAB0CxLlAACiCxbrCxOPAABmCxQTAABsCxSdAADiCxUNAABiCxWfAADgCxYhAAKACxaRAABkAAByAAGmCxejAAB0CxqdCxhJAABKCxprCxklAACiCxotCxnfAAIkAAFwAAGcAAGmAAHiCxxpCxujAAB0CxwlAACiAAAMCxzjAAB0Cx1lAACiAAAMCzGVCybbCx6jAAB0CyAXCx9lAAF0Cx_pAAFaAAD2CyCpAAFaCyadCyFJAAFKCyHrAAHcCyZlCyYhCyLPAAF6CyNNAAF2CyXfCyQTAAFYCySRAAF4CyUtAAHaCyWvAAHeAABUAAAmAAAuAAD2AAAqCzFXCzCpCyflAAF0CzBrCyijAAB0CykPAABmCyyJCynNAABiCypTAABsCyrdAAHCCytfAAGuCyvhAAGsCyxRAABkAAByCy0NAABiCy2TAABsCy4dAAIeCzAvCy7RAABkCy9fAAJ8Cy_hAAJ-AAByAAEQAAEKCzElAAF0AAD2AAAKCzIjAAB0C0UXCz3lCzgbCzNpAADwCzfdCzQPAAEwCzSrAAC-CzUTAAEyCzehCzXRAAEuCzZtAAEMCzbNAAEsCzdvAAEOAABUAAFsAAHiCzypCzxrCzkPAABmCzmdAAC-CzoTAABsCzqNAABiCzsfAAEoCzuRAABkCzwhAAEmAAByAAGmCz2rCz1dAAC-AAHiAAGmC0TpC0OrCz7PAABmCz9NAABiC0NdC0MtC0BTAABsC0LbC0ERAABkC0KfC0JhC0IvAABAAAHsAAFUAAFWAAKCAAEEAALAC0SbC0RNAABiAAFIAAEKAAD2C0ulC0tpC0YNAABiC0aPAABmC0sbC0rdC0qhC0pfC0orC0hTAABsC0jRAABkC0ntC0mvAABAAAJIAAI-AAFcAAAmAAA2AAAoAAAKAAHgAAAMC37DC12XC1XbC00lAACiC02pAADeC1WjC05VAAGOC1BJC08PAABCC0-dAABKC1ANAAFeAAIgC1VdC1UhC1TfC1GtAAFkC1IPAAFiC1KNAAFeC1MRAAFgC1OTAAFmC1QrAAGkC1SvAAFoAABUAAGUAAGgAAHCAABgC1xpC1wVC1bjAAGOC1vrC1elAACiC1gPAABmC1iTAABsC1kdAADiC1uvC1nNAABiC1pfAADgC1rhAAKAC1tRAABkAAByAABYAABcAAAUC11jC10VAAGOAAAUAABgC14lAACiC3ajC2rVC2UpC2BbC1-dAAHiC2ArAAGmAAC-C2TrC2EPAABmC2GdAAHiC2ITAABsC2KNAABiC2MfAAFwC2StC2PRAABkC2RhAAFsAAByAAEMAALGC2qbC2pdC2YPAAHOC2arAAGmC2cTAAHmC2ohC2fRAAHKC2htAAGcC2nfC2kNAAHIC2mvAAGeAABUAAEoAAEmAAHUAADwC3ZpC3EJC2vNAABiC2xPAABmC3DbC3CdC3BtC22TAAEIC24RAAAeC3AfC2_hC2-rC29vAABAAAJCAAJEAAGgAAGUAAI6AAIgAAAUC3YbC3XdC3WhC3VtC3KNAABiC3UrC3NPAABmC3PTAABsC3TfC3SvAABAAAJCAAGUAAJEAAI6AAGgAAHCAAAUAAHGC36pC35VC3yrC3fPAABmC3xbC3wfC3jNAABiC3lTAABsC3vdC3oRAABkC3uhC3ttC3svAABAAAB2AABaAACyAAHoAACkAACCC34bC33JC32NAABiAADcAACKAABcAAAMAABgC6NXC46lC4hbC4ApAADwC4gjC4DVAAAMC4ZdC4GJAACeC4IrAAC-C4YhC4XfC4MtAAEMC4OPAAEwC4QNAAEsC4SRAAEuC4UTAAEyC4WvAAEOAABUAAGUAAGSC4fJC4cPAAC0C4eNAAEsAAIgAAHCAABgC45VC4kjAAAMC44pC43rC4oPAABmC4qdAAC-C4sTAABsC42vC4vNAABiC4xfAAEoC4zRAABkC41hAAEmAAByAABYAABcAABgAAAUC5YVC5XjC5WpC5RrC5APAABmC5CbAAGmC5EdAAHiC5GNAABiC5ITAABsC5QvC5LRAABkC5NfAAFwC5PhAAFsAAByAAEQC5VbC5UNAABiAAFIAAEKAAD2AAAkC6MjC6LpC6ErC5xJC5ePAABmC5gNAABiC5iTAABsC5wbC5vdC5mRAAAeC5ufC5thC5stC5rvAABAAAHsAAEEAAGgAAGUAAIgAAAUC6DdC50PAABmC6ChC6BtC54TAABsC56NAABiC6AbC5_fC5-vAABAAAHsAAGUAAAUAAEEAAGgAAHCC6KbC6JJC6INAABiAAFIAAFOAAAUAAD2AAAkC6xjC6wVC6XpC6WbC6TdAAHiC6VNAABiAAAoAAAKC6vlC6ubC6tdC6cPAAHOC6shC6frAAGmC6hTAAHmC6jRAAHKC6lNAAHIC6rfC6otAAGcC6qvAAGeAABUAAAmAAAsAAAqAAAKAAD2AAACC7hlC7gpC7fVC7arC63PAABmC7LJC66NAABiC68TAABsC7KbC7JdC7IhC7BRAAAeC7HfC7GtC7FvAABAAAB2AABaAAAmAAA2AAAoAAAKC7ZbC7YhC7XdC7WfC7VtC7STAABsC7UvAABAAAB2AABaAAAmAABKAABMAAAKC7eJC7dNAABiAADcAACKAAACAABgAAAkDB2BC91DC80pC8HjC7sVC7plAAAkC7rXAAACAAAiC8EXC7vlAAAkC7xbAADuC8DrC70JAAEAC72NAAAwC74PAAA6C76dAAC8C78hAAEcC7-RAAE4C8ATAAE0C8CfAAEgAAByAAECC8GlAAAkAAAiC8zVC8slC8LbAAH-C8NXAAACC8PdAAHEC8rrC8eJC8TPAAHMC8VhAAGsC8XNAACAC8ZTAAHkC8bfAAGuC8dRAAJmAAByC8ghAAGwC8iNAACAC8kPAAJqC8mRAAJmC8oTAAJoC8qfAAGyAAByAACQC8wbC8vXAAACAAAiC8yXAAACAAAiAAASC90bC9RVC84XAAACC9QlC9PdC88jAAAkC8-JAAFKC9ArAAKiC9OhC9DPAAF6C9FNAAF2C9HRAAF4C9JTAAFYC9LtAAKgC9NvAAKkAABUAABwAABSAAAiC9vXC9ujC9VlAAAkC9bJC9YPAABCC9adAABKAABSC9tdC9shC9frAAC8C9hNAAFeC9jPAAFiC9lRAAFgC9nTAAFmC9ptAAF8C9rvAAF-AABUAAKcAABSAAASC9zjC9ylAAAkAAAiAAASAABEDAvXC_qlC-zpC-QjC97bAADwC-PrC9-VAAAMC-AJAAEAC-CdAAC-C-ENAAAwC-GPAAA6C-IfAAEoC-KhAAEmC-MRAAE4C-OTAAE0AAByAAECC-yVC-TbAADwC-VdAAHUC-xrC-kJC-ZNAACOC-bfAAEoC-dhAAEmC-fPAAHMC-hTAAHkC-jRAAJ2AAByC-mfAAEoC-ohAAEmC-qNAAJ0C-sPAAJ6C-uRAAJ2C-wTAAJ4AAByAACQAAASC_pbC_MVC_LdC-4jAAAMC-6JAAFKC-8rAAC-C_KhC-_PAAF6C_BtAAEMC_DNAAF2C_FRAAF4C_HTAAFYC_JvAAEOAABUAABwAABSC_ojC_PrAALGC_ndC_mhC_XJC_UPAAD6C_WfAAD8AABIC_lfC_atAAEMC_cNAAGAC_ePAAGEC_gRAAGCC_iTAAGGC_kvAAEOAABUAABIAABwAABSAAASAABEDAupDARjDAErC_vJAAEAC_zVC_ybAAGmAAE8C_1NAAAwC_3PAAA6DADbDAChDABdDAAfC__tC_-vAABAAAHsAAEEAAHuAAHwAAHqAAE8DAQbDAPJDAKVDAJdAAFKAACQDAMPAAA6DAONAAAwAAFIAAFOAAECDAtVDAsbDAZJDAWdAAFKDAYNAAF2AAHwDArdDAcPAAF6DAeNAAF2DAqhDAprDAiTAAFYDAofDAntDAmvAABAAAHsAAEEAAHuAAFIAAHqAAH2AAE8AAASAAD2DB1pDB0lDBVjDA-JDA1rAAEADA3PAAA6DA9dDA6VAAHCDA8NAAAwAAA8AACQDBUdDBBVAAHiDBThDBQrDBFPAAA6DBHNAAAwDBPbDBOfDBNtDBMvAABAAAA-AAA4AAAmAAAKDBSNAAAwAAA8AABMAABKDBzVDBeJDBdbDBadAAFKDBcNAAF2AAAoAAAKDBybDBxdDBwhDBjPAAF6DBlNAAF2DBvfDBurDBpTAAFYDBttDBsvAABAAAA-AAA4AAA8AAAmAABMAABKAAAKAAASAAAiAAA0DFijDELVDDuDDC_pDCkXDB9lAAAMDCFbDCAdAAHiDCCPAAFiDCErAAGmAACQDCjrDCIdAAHiDCWJDCLNAACODCNhAABMDCPPAAHMDCRTAAHkDCTRAAJsDCVfAAFwAAByDCYhAAFsDCaNAAJyDCcPAAJwDCeRAAJsDCgTAAJuDCifAAFwAAByAAECDC-lDCtbDCodAAHiDCqPAAJqDCsrAAGmAACQDC9rDCwdAAHiDCyPAAJqDC0NAACADC2TAAJoDC4hAAFsDC6RAAJmDC8fAAFwAAByAAECAAAiDDtbDDYXDDXdDDElAAAMDDGJAABKDDWhDDJrAAGmDDLNAAFeDDNPAAFiDDPRAAFgDDRTAAFmDDTtAAGcDDVvAAGeAABUAAKcAABSDDslDDrdDDcrAAGmDDqhDDfPAAKoDDhRAAKmDDjTAAKqDDlNAAKeDDntAAGcDDpvAAGeAABUAABwAABSAAAiAABEDD-XDDxlAAAMDD9pDD4rDD1dAAHiDD3bAAGmAAE8DD8bDD7dAAHiAACQAAECAAD2DEKpDEJlDECdAAHiDEIJDEHrDEGNAACOAAAoAACQAABKAAAiAAA0DFZDDFYpDE5lDE4bDERXAADwDEnJDEUPAAHMDEWNAACADEmdDEZRAAAeDElhDEkrDEdTAAHkDEjfDEitDEhvAABAAAKMAAI2AAGUAAKOAAGgAAIgDE3dDE2hDErNAACADE1rDEuPAAJqDE0fDEztDEyvAABAAAKMAAI2AAGUAAKOAAGgAAHCAAAUDFXXDFEJDFDbDE-PAABCDFAdAABKDFCNAAFeAAIgAAAUDFWbDFVdDFUhDFJNAAFeDFLPAAFiDFTfDFSrDFRtDFQvAABAAAKMAAI2AAKOAAGUAAGgAAHCAAAUAAAiAAGMDFhlDFgXDFfpDFebAADwAAAUAAGMAAACAAHADHAVDGzDDGypDGZlDGOrDFrXDFqbAADwAACUDGBJDFuPAAHMDFwNAACADFyTAAHkDGAbDF_dDF2RAAAeDF-hDF9fDF8tDF7vAABAAAB2AABaAACIAACGAAI4AACUDGNdDGMtDGLvDGKbDGJfDGIhAABAAACGAACIAACUAAB2AABaAACMDGYbDGRXAADwDGXJDGUPAAHMDGWNAACAAADcAACKAABcDGxXDGwbDGjJDGePAABCDGgdAABKDGiNAAFeAAI4DGvrDGudDGthDGsfDGrtDGqvAABAAAB2AABaAACIAACGAACMAACKAACUAAAiAABgDG_XDG-lDG9pDG6rDG5bAADwAACUDG8bAADwAABcAABgAAAkAAD4AAASDN7nDLcpDJVXDHIlDHHbAADwAAAaDH6jDHZVDHYbDHNdAAHiDHTDDHQBAAACDHSNAABiAAK8DHVrAAGmDHXNAABiAAFIAAAaDH5BDHeDDHdbAADuAAAaDH0rDHhPAABmDHzbDHyfDHlJAAD-DHnNAABiDHxdDHwtDHrTAABsDHvhDHuvAABAAAHsAADKAAEEAADoAADGAAAaDH4bDH3NAABiAAFIAAAaAAAODIyBDIVDDH-VAAACDIUbDIBNAABiDITdDIEPAABmDIShDIHJAABKDIRrDIQtDILTAABsDIPfDIOvAABAAAJSAADGAAJKAAJUAADKAAK8AAAaDIxVDIwbDIdJDIarAAH8DIcNAABiAAFIDIvrDIgPAABmDIutDIjNAABiDItdDImTAABsDIsfDIrhDIqvAABAAAHsAADKAADGAADoAAEEAAFOAAAaAAKIDJUVDJLrDJKbDJJDDI4PAABmDJGdDJFhDI8JAABKDJEtDI_TAABsDJDfDJCvAABAAAB2AADGAABaAADKDJINAABiAAK8AAAkAAAaDJTbDJSJDJRDDJQNAABiAADcAAAkAACKAAAaAAAODLbDDKyBDJ_VDJclDJbbAAH-AAAaDJ-bDJjjDJgdAAHiDJirAAGmAAC-DJ3rDJmJAAH8DJoPAABmDJ2tDJrNAABiDJ1dDJuTAABsDJ0fDJzhDJyvAABAAAJMAADKAADGAADoAAJODJ9dDJ6JAAFKDJ8NAABiAAJQAAC-AAAaDKdjDKClAAAkDKYrDKFPAABmDKHJAAEADKXbDKWtDKLNAABiDKVdDKOTAABsDKUfDKThDKSvAABAAAJMAADKAADGAADoAAJOAAAaDKcbDKbNAABiAAJQAAAaDKxbDKgNAABiDKwrDKjPAABmDKvtDKmTAABsDKudDKtvDKsfDKrhAABAAADKAADGAAJSAAK8AAJKAAJUAAAaDK8jDK7VDK6bDK3dAAHiDK5NAABiAAK8AAAaAAAODLaVDLZlDLSrDLBPAABmDLRbDLQtDLFTAABsDLHNAABiDLPdDLOfDLNhDLMvAABAAAB2AADKAADGAAK8AABaAAAaDLYbDLXJDLWNAABiAADcAACKAAAaAAEqAAAOAAAIDNElDMVjDMUbDL5XDLiVAAAMDL4BDL3dDLmDAAAkDLoPAAEwDLqrAAC-DLstAAEMDL2fDLvNAAEsDLxRAAEuDLzTAAEyDL1vAAEOAABUAADGAAK6AAAODMPVDMOdDMNDDL-BAAAkDMAPAAHODMCrAAGmDMETAAHmDMGNAAHIDMIRAAHKDMKtAAGcDMMvAAGeAABUAAAIAAK6DMTDDMSBAAAkAAAOAAAIAAAaDNDBDNCVDNBdDNAbDMtXDMcDAAACDMerAAC-DMgJAAFKDMiPAAEwDMktAAEMDMmNAAEsDMoRAAEuDMqTAAEyDMsvAAEOAABUDM_DDMwrAAKiDMyJAAFKDM0PAAKuDM2TAAKwDM4NAAKSDM6RAAKsDM8tAAKgDM-vAAKkAABUAAAIAAAaAAK6AAImAABgDN6DDN5XDN0jDNzdDNeBDNdbDNMVAAACDNOPAAIsDNQJAABKDNSTAAIoDNUNAAIuDNWRAAIqDNYrAAC8DNatAAF8DNcvAAF-AABUAAAaDNyVDNxbDNiPAAHODNkrAAGmDNmTAAHmDNoJAABKDNqNAAHIDNsRAAHKDNutAAGcDNwvAAGeAABUAAAaAAAOAAK6DN4BDN3VAAACAAImAABgAAKyAAD2DOzpDOalDOLBDOCXDOBbAADwAAAaDOKDDOHVDOGbAAH-AAAaDOJjAAAkAAASAAAIDOZjDOYVDOPXAAAMDOXDDOWbDOTdAAHiDOVrAAGmAACQAAAaAAAIAAAOAAB0DOyDDOlBDOkXDOhjDOgbAADuAAAaDOjVAAACAAASAAAiDOxjDOwVDOvbDOuXDOrdAAHiDOtrAAGmAACQAAAiAAAaAAAOAAB0AACiAADsDlIFDbvnDVyXDSJBDQADDO7VAAACDO9jAAB0DPXpDPAbAADeDPCdAADiDPEfAADgDPWNDPVrDPIhAAKADPURDPTTDPSPDPNlAACiDPRtDPQvAABUAAGeAAGcAACaAABqAACYAAGmAAAQDP_dDPubDPthDPclAACiDPsfDPfJAABKDPhrAAGkDPjtAAFkDPrNDPqPDPpRDPoTAAByAAFqAAFuAAFMAAFyAAFwAAKUDP-hDP9fDP8rDPzlAACiDP1JAABKDP7NDP6RDP5tAAIkAAGcAADEAAAQAAGmAAFwAAKUAAHiDQ4lDQDVAAF0DQFjAAB0DQbpDQIbAADwDQKdAAHUDQaNDQZrDQOfAAEoDQYRDQXTDQWPDQVtDQUvAABUAAGeAAGcAAC2AACWAACcAAGmAAAQDQ3dDQwbDQvhDQufDQhrAAC-DQjtAAEMDQtPDQmJAACeDQsNDQrRDQqTAAByAAFqAAFuAAFyAAFMAAFwAAKUDQ2hDQ1fDQ0rAAC-AAGmAAFwAAKUAAHiDReVDRDbDRAdDQ9rAAHcDQ_JAAFKAAFODRCpAAFaAAD2DRHdDRGrAAIeAAEKDRdNDRcpDRLfAAJ8DRbRDRaTDRZrDRYPDRRjAAB0DRThAAJ-DRXtDRWvAABUAAEQAAEEAAC2AAEKAACWAACcAAD2AAAQDRgjAAB0DSINDR3dDR2hDR1bDR0fDRzpDRsPDRrRDRqTAAByAAFSAAFQDRyrDRxtDRwvAABAAAKGAAEEAAFMAAD2AAFWAAKCAAFUDSHpDSGbDSFTDSEPDSDRDSCrDSBtDSAvAABUAALCAAEEAAIUAAFQAAC2AAC6AAKCAAD2AAKQDUBVDSwjDSNDAAGODSPlAAAMDSXdDSSrAAIUDSWNDSVpAAHiAAD2AAFIDSvNDSgbDSfPDSeTDSdtAAGcAAEEAAC6AAC2DSuRDStpDSsTDSrrDSqPDSptDSovAABUAAEQAAEEAAC2AAEKAAC6AAD2AADEAAB8DTiDDS1bDS0pAADeAABgDS5dDS4pAADiAABgDThNDS-fDS9pAADgAABgDTSJDTBhAABMDTRRDTQTDTPPDTOvDTNpDTIlAACiDTMrDTLtAABUAABaAABcAABgAABYAACaAABqAACYDTgRDTfrDTepDTdPDTcTDTbvDTatAABUAABaAABYAACWAACgAABgAABcAACcAAAQDUAlDTrbDTodDTnpAADwAABgDTqpAADwAABgDT_rDTudAAC-DT-NDT9RDT8pDTzfAAEoDT7TDT6PDT5vDT4tAABUAABaAABYAAC2AACWAABgAADEAAAQAABcAAAkDVpjDUgDDUfbDUadDUHpAADeDUJJAABKDUZhDUYfDUNrAAGkDUXTDUQtAAFkDUWPDUVNDUURAAByAAGWAAGaAAGYAAGQAAGUAAGgDUeJDUdhAABMAAGgAAHCAAAUDVAlDU3dDU2bDU1hDUmpAADwDU0fDUprAAC-DUrJAACeDUzTDUyPDUxNDUwRAAByAAGWAAGaAAGYAAGQAAGUAAGgAAAUDU_NDU-JDU9bDU8PAAC0AAC2AAAUAAHCAAB8DVopDVnNDVmbDVlTDVWPDVVRDVMdDVLhDVKfAAByAAGUAAGgDVUJDVTrDVStDVRvAABUAAIcAAEEAALOAAHCAAGWDVkJDVjhDVidDVhfDVgrDVftDVevAABAAAJAAAEEAAKKAAGUAAC2AACaAAG8AAGiAAAUAAGaAAD2DVxpDVwbDVtDAADeDVvlAADwAAAkAAAUAABgDYwDDWxBDV2lAACiDWWpDWTVDV6bAAFaDV-dDV9rAAIeAALGDWAfAAJ8DWSNDWRrDWEhAAJ-DWQRDWPTDWOPDWNtDWKjAAB0DWMvAABUAAEOAAEMAACaAABqAACYAAC-AAAQDWVjAAB0AAAMDWwdDWtVDWsbDWbrAAHcDWrhDWqfDWfJAAFKDWpPDWoTDWjjAAB0DWnNDWmRAAByAAEkAACEAAEiAACqAAEoAAEmAADwDWvjAAB0AAAMAAHUDYFVDW0lAACiDXijDXPpDW4dAAHiDW-bDW7fAAFwDW9rAAGmAAC-DXONDXNrDXCfAAFwDXMRDXLTDXKPDXJtDXIvAABUAAEOAAEMAAC2AACWAACcAAC-AAAQDXhbDXgdDXfhDXefDXVrAAGmDXdPDXcTDXbNDXaRAAByAAEkAACEAAEiAACqAAEoAAHQAAHUAADwDYEpDYDNDYCbDYBfDYAhDX1rDX0TDXzRDXytDXxvDXuPAABUDXwdAABAAAC2AAB2AABaAACmAACoDX_dDX-JDX9PDX8RDX7TAAByAACoAACmAACqAACKAAC-AACyAACkAACCAADUAABgDYHlAACiDYvjDYupDYtNDYsbDYrTDYePDYdRDYUdDYTfDYShAAByAAGgAAGUDYctDYbJDYarDYZvAABUAAIcAAC-AAHCAAI6AAGWDYqhDYpdDYofDYnrDYmtDYlvAABAAAJAAAI6AACqAAGUAAC2AACaAAGiAAAUAAGaAAHGAAAMDaGBDZ9lDZ8hDZjdDZKVDZJbDY4JAAFKDZIfDY7pAAFaDY9rAAHcDZHPDZGTDZBjAAB0DZFNDZERAAByAAAGAAAEAABoAAHYAAAmAAAKDZMjAAB0DZifDZhbDZgpDZfNDZWPDZVTDZURAAByAAAGAACsDZeJDZdrDZctDZbvAABAAAJGAAI-AAFMAAIAAAAEAAHgAAAKAAAmDZ7NDZ6JDZnVAAGsDZpjAAB0DZ5pDZ4bDZ3TDZ2PDZ1RDZ0rDZztDZyvAABUAAI8AAI-AAIUAAAGAAC2AACsAAAKAAAqAABKAAAEAACwDaFpDaCVDaBbAAFaAAAKDaEjAAB0AAAMAAD2DbuVDa5jDaedDaLpAAHiDadlDachDabbDaafDaZPDaSrAAGmDaYTDaXNDaWRAAByAAAGAAAEAACsAAHYAAAmAAAKAACwAAD2DaulDatNDasPDarTDaqRDappDaobDanfAAFwAAAmAAAKAAAqAAAGAACsAAC2AAAEDa4pDa3NDa2bDa1JDa0fAAFwAAAmAABKAAAKAAAEAAAqDbtlDbspDbrNDbeJDbdbDbcTDbPPDbORDbNvDbMtDbFrAABUDbLdDbKfDbJhAAByAACwAAAmAAC8AABaAAB2AAAGDbbhDbavDbZrDbYfDbXdDbWtAABAAABaAAC2AAAmAACuAAB2AACaAACsAAAKDbqPDbpTDboRDbnrDbmvDbltAABUAABaAAB2AACKAAAGAABoAAIAAAAEAABgAAAkAAACDgxBDdqDDc3pDcSVDcPlDb2dAAHEDb4bAAH-Db6fAAGyDb-hDb9rAAGwAACQDcONDcNPDcMRDcLTDcKrDcFjAAAkDcJtDcIvAABUAAFGAAEGAACQAABqAACYAACaAAAQDcRXAAACAAAiDc2jDczXDcWbAADuDccdDcZfAAEgDcbrAAC8AAECDcefAAEgDcihDchrAAEcAACQDcyNDcxPDcwRDcvTDcurDcpJAADyDcttDcsvAABUAAFGAAEGAACQAABqAACYAACaAAAQDc1lAAAkAAAiAAASDdphDdodDdPXDc8VAAACDdOjDdNbDdAJAABKDdMfDdDlAAAkDdLTDdKPDdJNDdIRAAByAABkAABiAABmAAKEAABIAABEAAASDdnlDdkVDdjbDdUrAAKiDdWJAAFKDdiTDdhPDdgfDdbjAAAkDdfNDdeRAAByAABkAABiAABIAABmAABsAABEDdmjAAAkAAASAAAiAABSAAKcDgGXDfJlDeepDdvdAAHUDdxbAADwDeHjDd0fAAEoDeGNDeFrDd4hAAEmDeERDeDTDeCPDd9JAADyDeBtDeAvAABUAAFGAAEGAACaAABqAACYAACQAAAQDedVDeMhDeLrAAEmAACQDecNDebRDeaTDeZPDeYrDeTfAAEoDeXtDeWvAABUAAFGAAEGAACQAACaAABqAACYAAAQAAASDfIhDfHdDfGbDezVDekrAAC-DemJAAFKDeyfDeptAAEMDexTDewPDevNDeuRAAByAABkAABiAABmAABsAABIDfFfDe2rAAC-DfEjDfDPDfCTDe7JAAD6De9tAAEMDfBNDfARAAByAABkAABiAABsAABmAAASAABIAABEAABSAAKcDgFpDgEbDfpVDfidDfPJAAFKDfhhDfSjAAHiDfgfDffrDfetDfdNDfcPDfbRDfaTAAByAAHyAAFAAAH4AAE-AAEEAAFOAAHuAAH0DfoNDfnJDfmrAAH8AACQAAH2AAB8DgDjDgCNDf1JDf0TDfvPAADyDfzhDfyfAAD-AAHuAACaAAHyDgBPDgATDf_RDf-dDf9hDf8fAAByAAHuAAH0AAH2AAFAAAHyAAH4AAE-AAASAAE8AAD2DgwlDgvpDguNDgZJDgQVDgNdAAHCDgPhAAGsAACwDgYjDgTPAADyDgXhDgWfAAD-AAAmAACaAAASDgtPDgsTDgrRDgqdDgphDgobDglVDgijAAHiDgkfAAByAAAmDgnfAAByAAAmAAAKAABMAABKAAAGAABoAAIAAAAEAAA0AAAiDkBVDi4jDiHpDhclDg3XAAAMDhPDDg6dAAHiDg-hDg9rAAFsAACQDhOPDhNNDhMTDhLRDhKrDhFbAAGmDhJtDhIvAABUAAFGAAEGAACQAACYAABqAAB8AACaDhRdAAHiDhbNDhaTDhZbDhYhDhXrAAFsAACQAACwAAAKAACsAAAEDh6DDhfdAAHiDhjbDhirAAGmAACQDh5XDhohDhnrAAFsAACQDh4NDh3PDh2RDh1TDh0rDhvfAAFwDhztDhyvAABUAAFGAAEGAACQAABqAACYAACaAAAQAAAiDiGXDiFbDh-dAAHiDiENDiDTDiCrAAGmAACQAAC6AAB8AAE8AAAiDihXDiKlAAAMDigDDifhDiedDidbDiQrAAGmDicTDibPDiUJAABCDiafDiZNDiYRAAByAABkAABiAABIAABmAABsAABEAABSAAKcAAD2Di3DDi2lDi1hDi0dDizbDiorAAGmDiyTDixPDiwfDivNDiuRAAByAABkAABiAABIAABmAABsAABEAABSAAKcAAAiAAA0DjWXDjVpDi-lDi9bAADwAACUDjUDDjTNDjGJDjFbDjEhAABMAACGAACUDjSrDjRPDjQRDjPTDjOtDjNvAABUAAB2AABaAADMAADAAADYAACKAADWAAAkAABgDkADDj_lDj-pDj9NDjqPDjpTDjobDjfJAALIDjnRDjmrDjltDjkvAABUAAB2AABaAACKAADAAACUAADMDj8bDj7hDj6JDj5TDj4rDj3fDj2dDj1tDj0vAABAAAB2AABaAAC2AACIAADQAADMAADYAACGAACUAADWAABgAAAiAAD4DlHjDlGpDktlDkKXDkHdAAHUDkJbAADwAAAUDksDDkrNDkqTDkbPDkaRDkRJAALIDkZbDkYhDkXdDkWfAAByAAGUAAHCAAGgAAAUAAGWDkphDkodDknbDkmfDklrDkktDkjvAABAAAJAAAI2AADQAAGUAAAUAAC2AACaAAGiAAGaAAACDlFDDlEXDlDNDk0JDkzhAABMAAGgDlCdDlBhDlATDk_PDk-bDk9RDk8fAAByAAGUAAGWAAAUAAG8AAGiAAGgAAHCAAGaAAAiAAHAAAGMAAASDsOnDp3BDoGDDnldDl8VDl7bDlmlDlRXAAACDlTJAAFKDlVpAAHEDllPDlYrAAKiDlkNDljTDliRDldjAAAkDlhfDlghAAByAADKAADGAAAWAADIAAAAAAD0DloXAAACDl6pDlrJAAFKDl5fDlujAAFwDl4NDl3hDl2PDl1TDl0RAAByAAAWAADIAAHMAADKAAAAAADGAAKyAAAaDmyjDmTXDmSbDmBJAABKDmDlAAAkDmRPDmQfDmPhDmIpAADuDmOTDmNNDmMRAAByAAAWAAAAAADIAADKAADGAAHMAAAaDmVlAAAkDmxpDmmPDmlfDmaJAADyDmkbDmjhDmiNDmhTDmgRAAByAAAWAADIAAAAAADKAAAaAADGDmwNDmvbDmufDmthDmsJAAD-AAHMAACaAADGAAAaAAAAAAKyDnkpDnjbDnGXDm3lAADwDm5JAABKDnFNDnEPDnDTDnCRDnBfDnAhAAByAADKAADGAAAWAADIAAHMAAAADniNDnTPDnSTDnRRDnQlDnPfDnOhAAByAADKAADGAAAMAAAWAADIDnhhDngfDnflDneJDndrDnctDnbvAABAAAIQAAJKAAFMAAHMAAAMAADGAACaAAAAAAAaAAImDoFJDoEpDoDbDnyXDnrjAADuDntVAAACDnxNDnwPAABCAAC2AAAADoCNDn5VDn2lAAH-Dn4rAAH8AAC-Dn9jDn8PAADyAAC2DoBPDoAlAALIAAAMAAC2AAAAAAAaAAK6AADoDp2XDo9lDo2dDo1bDogVDoNJAAFKDoffDoQpAADwDoePDoTrAAC-DodNDocTDoXtAAEMDobRDoahAAByAADKAAAWAADIAAAAAAD0AADGDoipAADwDo0jDozPDoyfDonJAAD6DoxTDoqrAAC-DowNDovRDouhAAByAADKAAAWAAAAAADIAADGAAD0AAImAAAaDo8bDo7NDo6pAADwAAK6AAAAAAAaDp1pDp0bDpfVDpMJDpDdAAFKDpLNDpKfDpHjAAD-DpJhAAGsAADKAADGAAAADpeNDpdTDpcPDpbRDpUjDpTdAAHiAADoDpafDpZdDpYhAAByAADKAADoAADGAAAWAAHMAADIAAAADpzjDpyNDplJDpkfAAD-AADGDpxTDpwPDpvRDpufDptdDpshAAByAADKAADoAADGAAAWAAHMAADIAAAAAAKIAAAaAAD2AAAIDsNVDrIjDqjXDqWdDqVbDp-lAAAMDqSDDqRhDqCJAABKDqQfDqFpAAFwDqPPDqIrAAGmDqONDqNTDqMRAAByAAAWAADIAAAAAAD0AADGAADKDqUpAAHiAAD2AAAaDqibDqhNDqalAAAMDqgpDqfJDqefAAFwAADGAADoAAK6AAAAAAAaDrHDDq6dDq5bDqopAAHiDq4lDq3PDq2TDq1NDq0RDqvrAAGmDqzfDqyhAAByAADKAADGAAAWAAAAAADIAAD0AAKyAAAaDrGbDrFNDrEpDrDTDrCPDrBfAAFwAADGAAC2AAC6AAK6AAAAAAAaAAAIDrmXDrlpDrkbDrNlAADwDrjNDrWJDrVDDrSPAABCDrUhAABMAACaAAAkDriPDrhTDrgrDrfRDretDrdvAABUAAB2AABaAAAWAACKAADIAAHMAAAAAAAaAABgDsMlDsLDDsKpDsJNDsIbDr5PDruJAALIDr4TDr3RDr2rDr1tDr0vAABUAAB2AABaAACKAAAWAADIDsHJDsGhDsFdDsEfDsDvDsCrDsBtAABAAABaAADOAAB2AADGAAC2AACaAAHMAAAaAAAAAABgAAAIAAEqAAAODtKpDtJbDskBDsfDDsYVDsVlAAH-DsXXAAACAAAiDsejDsbXAADuDsdlAAAkAAAiAAASDsjXDsilAADwAACiAAAIDtIjDtHVDs2XDsplAAAMDs1DDssdAAHiDs0NDszPDsyTDsxJAABCAADoAAC6AAC2AAAAAACiDtGDDs5dAAHiDtFNDtElDtDTDtCPDtBRDtArAAGmAACQAAAWAAC2AAC6AAAiAAAAAAAIAAAOAAB0AAAaAADs"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (3, 6, 7), (3, 6, 8), (3, 6, 9), (3, 6, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10), (4, 6, 7), (4, 6, 8), (4, 6, 9), (4, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model02517
