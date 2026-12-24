module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [136], [72], [132], [257], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98453, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2132624, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨98410, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130086, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2131621, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2129932, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2133152, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨2130069, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2136064, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨26885, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨81978, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨29072, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨55440, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨25344, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨51712, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116816, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82064, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49251, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨55305, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨49232, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨100873, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102992, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨1118800, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86528, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52227, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨52393, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49353, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨102966, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨2134582, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49206, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨103430, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2135046, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50694, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨99990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨54422, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨84492, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83466, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84586, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103507, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103477, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84672, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1119238, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨87043, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1119328, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨87088, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨3145817, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨98393, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114278, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84646, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117344, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83616, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨83564, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨52272, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨3145877, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨101433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53952, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨53772, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨53926, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50784, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨53866, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨101523, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨1120256, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26960, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨88144, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50860, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨100005, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1117194, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85082, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102917, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99930, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨85157, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114124, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29020, ⟨[(3,6), (4,6), (1,7), (3,7), (0,8), (4,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨82012, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82083, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25942, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨87126, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨99945, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨88069, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29125, ⟨[(1,6), (3,6), (3,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨82117, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100922, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145920, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨55354, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨88118, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨85052, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103011, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49308, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨52378, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54332, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨83654, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50890, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨3145740, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨88163, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87141, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55459, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨85187, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2135136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28937, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨54377, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨54467, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AgAPAL9NAEUFAAFHAAB4AB9ZAA0hAAJfAAAIAALXAAAsAAfdAAOBAAEKAAQJAABQAAYDAATVAADAAAVLAAAEAAXTAABkAAAOAAeLAAbVAAA0AAdTAABkAABwAAACAAzTAAqVAAjDAADAAAlJAABEAAnLAAA0AApBAAEQAAACAAsJAABEAAyLAAvDAAAEAAxBAAEQAABmAAC-AABKAA2XAAAsABUBABBDAA6VAADAAA8JAAAGAA-LAAAEABATAAEQAAAOABDTAAEQABNfABGJAAAGABIdAAA6ABMVABLLAAA0AAA4AACOABTVABQJAAAGABSLAAA0AAEMAABqABqDABhfABgdABZVAADAABbLAAAEABdJAABaABfTAADIAAAOAABMABpTABkVAADAABmJAABEABoLAAAEAADGAABcAB2VABtLAAA0AB1JAB0dABxfAABaABzTAABEAABcAABMAAACAB8fAB7dAB6TAADIAABwAABMAABqADFhACAfAAAIACkBACRXACETAAAiACGJAAAGACMLACJDAAAEACLVAAByAABgACQVACPDAAAkAAAqAAAOACTdAAEKACVJAAAGACdLACYDAAAEACcTACbVAAECAABgAABKACjTACiVAChDAABwAAESAAC-AABKADETACzXACoJAABUACuLACrDAAAEACtVAAByAABgACyVACxDAAAkAAACAACsADDdAC8VAC3DAAEiAC5JAABQAC7LAAC2AAACADCDAC_LAAAEADBJAABQAACsAABgAABWAABAADtBADYXADJJAAAGADLTAAAiADXdADSDADPLAAAEADRVAAAkAAAOADWLADVVAAByAABgAAAqAABkADsfADbJAAAGADddAAA6ADlDADgLAAAEADkTADjVAABwAACmAABkADrVADqTADpLAAECAAA4AABkAABgAAAwAETdAD-XAD9TADyJAABUAD4VAD1LAAByAD3DAAAkAAACAD8DAD7LAAAEAACsAABgAABAAESfAEJDAECLAAAEAEITAEFJAABaAEHVAACCAACsAABAAERVAEQTAENJAABaAEPLAADQAAACAABAAABgAAAwAABMAH4fAFzXAEYhAAAIAEaZAAAsAFGHAExdAEmVAEfJAABaAEhLAAByAEjBAABuAElDAAB0AAACAEoTAABKAEqBAABuAEwDAEtJAABaAEvLAAAWAAAOAABwAFFTAE8VAE1JAABUAE3LAAByAE5BAAD-AE7DAAB0AAACAE-JAABUAFELAFBDAAAWAFDBAAD-AACgAACmAABkAFcdAFJTAABKAFTVAFMLAAByAFOJAABaAFSBAFRDAABmAAAqAABAAFbDAFWJAABaAFaBAFZLAABSAAAOAABAAABgAFyTAFpVAFgrAAASAFoBAFjDAABwAFlJAABUAFnLAAByAAA4AABMAFxDAFsJAABUAFwBAFvLAABCAACmAABMAABgAABkAF1hAAAIAHDHAGeBAGLZAGCVAF7LAAA0AF9DAABgAF_JAAC4AGBTAABAAACGAGEJAAC4AGGTAABAAGKLAGJDAAAWAAAkAAAOAGNdAABuAGPJAAC4AGXLAGSDAAAWAGWVAGVTAADgAABkAAAkAGdVAGcTAGbDAABwAAEUAABkAACmAGwZAGvTAGoVAGjLAAA0AGlJAABEAGnDAABgAAACAGqJAABEAGuDAGtLAAAWAADEAAAkAAAiAHCdAHBTAG6VAG1JAABaAG3DAAEkAG5LAADQAAACAHADAG9JAABaAG_LAAAWAADEAAAkAAAiAAEEAH3ZAHedAHHTAADIAHVVAHKrAAASAHUBAHNDAAE6AHTpAHQJAABaAHSLAAA0AACGAADwAAAiAHdDAHYJAABaAHcBAHbLAABSAAAOAAAiAAAkAH2TAHpVAHiLAAA0AHoBAHlDAABwAHnJAABEAAA4AABMAH1pAHsJAABEAH0LAHvrAAASAHzBAHyDAAEWAAAkAABMAAEYAADwAACMAAAyAJ-XAJHHAH8ZAAAsAIcDAIHBAIAVAAB0AICJAAC4AIELAAAWAIGTAAD-AAAOAIThAISdAILVAAB0AINJAABQAIPTAACaAIRLAAAWAAAOAAA6AIbTAIWVAAB0AIYJAABUAIaLAAAWAACYAADoAI2hAIrdAIgTAACaAIiJAABQAIoLAIlVAAByAInBAABMAABwAIqBAABMAAACAI1BAIuTAAD-AI0VAIxLAAByAIzJAAC4AAB8AACCAAA6AJGVAI_TAI6BAAD-AI8JAABUAI-LAAByAAACAJFBAJCJAAC4AJELAAByAAB2AADoAAB-AJ9hAJKZAAAsAJkTAJNdAACaAJPpAAEGAJZVAJYBAJTDAABwAJVJAABUAJXLAAByAAB8AAA6AJjrAJcJAABUAJiLAJhBAJgDAABCAABgAAA6AAEgAAAeAJ8dAJzVAJopAAEGAJyBAJrDAAEyAJxrAJuJAABQAJwLAAByAAAqAAAeAABAAJ7DAJ2JAABQAJ6BAJ5LAAD2AAAOAABAAABgAADKAAAAALOZAKjHAKSBAKDTAABAAKRdAKGJAAC4AKMDAKJVAABgAKLLAAAWAAAOAKQLAKPVAAA0AAAkAACGAABKAKiTAKhdAKWJAABEAKcVAKZLAAA0AKbDAABgAAACAKgDAKfLAAAWAADEAAAkAAA6AAAiALNhAK6dAKnTAABkAKxVAKqLAAA0AKsJAABQAKwBAKvDAACgAACGAAAiAKzJAABQAK5BAK4DAK3LAAD2AAAOAAAkAAAiALMTAK9pAAEGALLBALAJAABEALGLALDDAAEWALFVAAA0AAAkALKVALJDAABwAAB8AAC-AAA6AABKAAAAAL8hAL7HALmdALTBAABMALdDALcTALXJAABQALZLAAAWALbVAACOAADEAAAiALlVALkTALhJAABQALjLAAC2AAACAAAiAAAkAL6BALxDALqJAAC4ALwTALtLAAAWALvVAABwAAC-AABKAL5VAL0JAAC4AL4TAL3LAADgAAB8AABKAAAkAAA6AAAyAAAwAWVJAQILANVVAMCZAAA0AMsXAMFTAAAOAMZhAMQHAMJFAACUAMLdAABQAMNfAABsAMPBAAC4AAA6AMSfAABsAMWFAMVBAADEAABAAMYdAABQAADKAMjHAMcFAACUAMidAMffAAC-AMhBAAC4AADoAABkAMnFAMmBAADEAABAAMrfAMqdAAC-AABkAAAAAMuTAAAOANChAM5HAMydAABQAM2FAM1fAAAAAABKAM4BAAC4AAAiANBFANABAM9fAAAKAM_dAABQAABKAABAAAAyANMHANLfANIFANHdAAEcAABkANKBAAC4AAAiAAAwANUFANTfANSBANRdAAA6AABkAABAAAAwAAAyAOnDAN8FANhfANahAAAMANcHAAAWANeBAAACANgdAAB8AABMANrXANkZAACoANmHAAAWANoBAAACANqTAACGAABAANtHAAAWANvBAAACAN3ZANyTAABEAN2dAN1hAABQAABcAABKAN7hAN6dAABQAABWAAAwAN-HAAAWAOABAAACAOUhAOLZAOETAABEAOKXAOHfAAAwAOJdAABQAAA6AAAiAOTXAOSTAOPfAAAQAORdAABQAAA6AABAAAAyAOeZAOdfAOcdAOZXAAA-AObTAABEAAAiAABMAAAAAOmXAOlfAOkTAOjdAABKAABMAABAAAAAAAAyAPXFAO-HAOrBAAC4AO9TAOuXAAEqAO2dAOxZAABEAOzfAAEcAO1hAABQAAAwAO8fAO5hAAAAAO7ZAABEAACgAABmAABwAPSBAPRZAPCXAAA2APKhAPFfAAAKAPHdAABQAPJTAABEAABKAPQfAPNdAAA6APPTAABEAACOAABqAABgAPWZAPVTAABEAABwAABgAPvZAPaTAABEAPuXAPldAPefAAA-APghAABQAPkHAPjBAAC4AABwAAAAAPtfAPohAAAwAPsHAPrBAAC4AABwAACOAACCAAAkAQHHAP8hAPzBAAC4AP7XAP6TAP3fAAAQAP5dAABQAAA6AABwAAAkAQGfAP_BAAC4AQFXAQETAQDdAABKAACgAABwAAAkAAB-AABgASSZARZXAQqFAQVfAQOhAAAwAQQHAAAyAQSBAAA2AQUdAAA-AABMAQXBAAA2AQZHAAAyAQjhAQcdAABQAQeTAABEAQiDAQhVAAAkAADQAABSAQpDAQmTAABEAQoVAAAkAAEAAAAYARAfAQtTAABEAQvdAAA-AQxhAAAwAQ5HAQ0BAAC4AQ4DAQ3VAABgAAECAAAEAQ_VAQ-BAQ9DAACKAAAEAABMAAC6ARMHARDBAAC4ARLdARGTAABEARKDARJVAABgAAECAAAEAAA6ARYhARPdAABQARRTAABEARXBARWDARVVAACKAADQAAAEAAA6AAAAARbTAABEAR9BARwdARpFARgHAAC4ARifAAA6ARoVARlDAACKARnhAABQAAAYAAByARrHAAC4ARvDARuVAACKAAByAAAEAR8VARzDAACKAR7FAR2HAAC4AR6fAR5hAAAKAACQAABKAAAEAAByASRFASQDASPVASIfASDHAABgASFdAACIASHhAAB-AABMASKHAABgASOdASNhAABQAABcAABKAAByAABCAAAiAUIHATHhASwFASXfAAAAASlXASaTAAEqAScdAABQASkVASfpAADwAShBAAC4ASjDAAAkAABSAADQASndAABQASvVASqBAAC4ASuTAStDAAEmAABSAABKAAByASyBAAC4ATGDAS9TAS6XAS3fAAAQAS5dAABQAAA6AS8VAAEmAAByATFXATEVATBdAABQATDfAABqAAA6AAECAAAiAAAEAT3fATaFATLBAAC4ATRXATOTAAEqATQdAAEcAABkATTdAAEcATZDATYVATXTAAEmAABkAAByAAEsATuXATlTATkDATfVAAEmAThdAABKATjBAAC4AAEuAAAEATnBAAC4ATtVATsdATrDAAEeAAAEAABkAAECATwBAAC4AT2VAT1TAT0DAAEmAAAEAAAiAAByAUHVAUGXAT7BAAC4AUBFAT-TAAEqAUADAAAkAAEaAUFTAUEDAAEmAAAEAADoAAAwAACWAVMhAU1FAUgBAUNfAAAKAUXXAUQTAAAiAUSdAABQAUWVAUVDAAAkAADSAADQAUfVAUadAABQAUeTAUdDAABwAABIAABKAAByAU0TAUrXAUkfAAAQAUmdAABQAUqVAUpDAAAkAABSAAE4AUtdAABQAUzfAUyDAUxVAACEAAByAABIAABWAABAAVLXAVAfAU5TAAAQAU_VAU-BAU9DAADUAAAEAABAAAC8AVCdAABQAVKVAVJTAVIBAVHDAABwAAAEAAA6AADKAAC8AAAyAWAFAVrXAVaBAVVfAVSTAAAiAVUdAAA6AABkAVZVAVYDAAAkAAAYAACWAVkVAVjTAVidAVffAABKAVhDAAAkAAAYAABMAABAAVqfAVpTAVodAABKAABMAABAAACWAV_fAV2BAV1VAVwdAAA6AV0TAVzDAABwAABIAABkAAByAV-DAV9dAV8VAV7TAACCAABAAAByAABMAABIAAAwAWUfAWTXAWSVAWLTAWGdAABKAWKBAWJDAABwAAAEAABMAWRdAWQBAWPDAABmAAAEAABAAABkAAC8AAAyAAAAAb5LAZ6FAYRXAXUfAWjhAWcVAABsAWeHAAAAAWgDAAAMAWiZAAAwAABgAW3HAWmZAAAyAWoVAACUAWwTAWrdAABKAWtDAAAWAWvBAAAiAACgAWyDAAAWAW2dAW1BAAA6AABwAABkAXJZAW6DAACoAXCBAW9TAAAiAW_VAAA0AXBdAAA6AACOAXEVAAA0AXIdAXHTAABKAABwAABMAXPTAXMBAAAiAXOdAABKAABMAXTBAXSdAAA6AABkAABAAXsHAXXZAAAyAXjhAXidAXbVAACUAXdDAAAWAXfBAABMAXhTAACMAABwAABaAXrTAXmVAACUAXoBAAAiAXqDAAAWAACSAABeAYGhAYFdAX4ZAXxDAACoAXzBAAEEAX1VAAA0AX3TAABkAABwAX-BAX7DAAD2AX9VAADuAABgAYETAYBDAACyAYDVAAC2AABgAABAAABaAYQBAYJTAAAiAYPZAYMDAACoAYOVAAA0AADqAABeAACuAZPfAYoHAYVhAAAAAYnTAYeZAYZDAAAWAYbBAABAAYdVAAA0AADMAYmdAYhVAADeAYjDAAAWAYlBAAA6AADMAADcAABUAY4DAYrhAAAMAYzZAYyTAYvBAAEWAYxdAADOAABMAABUAY3BAY2dAAA6AADcAADWAZKBAZJTAZCVAY9hAADiAY_ZAAA0AZBdAAA6AADcAZEdAAA6AZIhAZHZAADoAABgAADmAABUAZOVAZNZAAA0AADWAADMAZjZAZiTAZTVAAA0AZhdAZaHAZXBAABAAZZDAAAWAADMAZchAABkAZgDAZfBAAEWAACuAABqAABaAABUAZ5hAZ4dAZvHAZoDAAAWAZuTAZrBAABMAZtVAAC2AADMAABUAZ3BAZyDAAD2AZ2TAZ1VAAC2AABgAABUAADWAABaAAAwAamHAalBAZ-DAAAWAaSVAaBTAADgAaRXAaKfAaFZAAA0AaHhAABsAaJdAABoAABkAaMZAAA0AaQhAaPdAABMAABaAABeAABUAakTAaVZAABAAadhAaYdAABMAacfAabXAABcAAAkAABaAajXAaidAahfAABKAAB-AAD8AAAkAABYAAAGAbYhAbBZAa2XAarfAAAwAa1dAauVAAA0Aa0BAaxTAABkAazDAAD2AABYAAAGAABaAbATAa5dAABkAa_BAa8DAAEWAa-VAAA0AAAkAAAGAABUAbXXAbWTAbLfAbGVAABsAbKBAbJDAAD4AABgAAAGAbVdAbOVAAC2AbUrAbTBAbSDAAD2AABgAAAGAAAeAABaAADsAAAyAbwZAbvfAbmXAbldAbkBAbfDAAEwAbhVAAA0AbjTAABKAABYAAAGAAD0AbuBAbtTAbqDAAEWAbsVAAA0AAAkAABUAAAGAAAAAb4XAb3fAb2dAb1TAABKAADsAAD0AAAAAAAyAerVAdYDAcrFAb-XAAAkAcWZAcLfAcCHAABgAcKTAcFdAACCAcHhAAB-AcJBAABwAABMAABUAcVTAcOHAABgAcUdAcRBAABwAcThAABkAACuAABaAABUAcqTAchfAcadAACCAceHAcdhAAAAAADcAcgBAABwAADWAcphAcodAclHAACOAcnBAABwAADWAABaAAAwAABUAdDHAdCBAcvTAABwAc5dAcyZAABgAc0hAABMAc4XAc3fAABmAABeAABUAdBXAc8ZAABgAdAhAc_fAABqAABaAABkAABUAAAGAdXBAdGTAABwAdWZAdPdAdKhAACgAdOfAdNXAABmAABUAAAAAdVXAdUfAdThAAAwAAD0AABaAABUAADsAAAGAeqFAeDHAeCBAdvfAdmXAdfZAAAyAdhhAAAAAdjTAAAiAdldAAA6AABkAdohAAAAAdqdAAA6AduZAdtTAABAAABUAADcAd5XAdyZAAAyAd0TAAAiAd4hAd3dAABMAABaAABeAeBdAd8hAABMAeAZAd_TAABAAABUAAAwAABaAAACAepBAeYXAePdAeITAAAiAeOZAeLfAAA6AeNhAAEEAAAYAAAqAeRTAAAiAeXZAeWfAeVhAAAwAAA4AABaAAAqAeoZAehdAegTAedfAAA6AefhAABkAAAYAABUAenTAemfAelhAADoAAA4AABaAABUAABIAAACAAAEAf_XAfaZAfFFAe6fAexHAAAyAe5TAe0BAAAiAe2dAABKAe4hAAAwAABMAAAOAfETAe9BAAAiAfDdAfAHAAAyAfChAABkAACuAABaAAAOAfZTAfQfAfJdAABKAfLhAAAwAfPHAfOBAABAAAAGAAD0AfYdAfVHAfUBAABAAAAGAfXhAABkAAAAAABaAAAOAf-TAfrFAfeBAAAiAfqHAflfAfihAAAAAfkdAABKAACmAfphAfodAACMAABaAACWAACsAf1fAf0HAfvdAABKAfzhAfyBAABcAAAGAACmAAC8Af9hAf8dAf7HAf6BAABMAAAGAAC8AABaAACWAAAOAAByA0ENAptJAkKLAhZVAgGXAAByAgsZAgJTAAAOAgdFAgUfAgNhAACWAgPdAABaAgRHAAC8AgTBAAAGAABMAgWHAAC8AgcdAgZhAACmAgbBAAAGAABcAABKAgrBAggHAACsAgmfAgjhAACWAgldAABaAACMAgqhAgpdAACmAABKAAAAAAAiAhCFAgvTAAAOAg5fAgydAABaAg2HAg1hAAAAAABkAg4BAAAGAABAAhBdAhAhAg9HAAD0Ag_BAAAGAABAAAAwAABKAhOfAhFTAAAOAhNBAhIdAABaAhMHAhLhAACuAABkAAAyAAAiAhYHAhRTAAAOAhXBAhWdAhVhAABMAAAwAABKAAAiAAAyAitDAhcFAAAEAiEHAhfBAAACAhxXAhiZAABIAhqdAhlTAABUAhnfAABaAhphAAA4AADoAhsTAABUAhwfAhvhAAAYAABkAAA6Ah7dAh6TAh1ZAAAqAh3fAABaAh5hAAA4AAAwAAAiAiDTAh-ZAAAqAiCfAiBhAAAYAAEEAAA6AAAiAiGBAAACAiafAiRXAiKdAABaAiQhAiNZAAAwAiPTAABUAABAAABMAiZZAiYTAiVhAABeAiXdAABaAABMAAAiAAAyAikXAijhAiidAifZAADcAihTAABUAABAAAA6AAAAAisZAirhAiqTAipdAABkAAA6AAAiAAAAAAAyAjbFAjEHAixBAAAGAjDTAi0ZAADsAi8dAi3XAABUAi5fAABaAi7hAAD0AAAwAjChAi_fAAAAAjBXAABUAABmAACgAABwAjGBAAAGAjaTAjRdAjKXAABUAjQZAjNhAABkAjPfAABaAABqAABgAjZZAjYhAjVXAABUAjXfAABeAABmAABMAABgAABwAkJXAjyZAjfTAABUAjpfAjihAAAwAjkdAABaAjoHAjnBAADWAABwAACOAjxdAjuHAjtBAADWAABwAjwhAADcAAAAAACCAj-fAj1TAABUAj9HAj4dAABaAj8BAj7hAACuAABkAABwAABgAkIHAkBTAABUAkHdAkGhAkFBAABMAABwAAB-AACCAABgAAAkAmKFAlfHAkuhAkXZAkQXAAAyAkSfAAAAAkUdAAD0AkWTAADsAABKAkZfAAAAAkjXAkcBAAAGAkeTAABUAkiDAkhVAAAkAAA0AAEWAkldAAD0AknBAAAGAktDAksVAkrTAABYAABKAAA0AAEwAlGZAkxXAAAyAkzTAADsAk_fAk2dAABaAk-VAk5rAAAeAk7BAAAGAk9DAABgAAD2AAC2AlFVAlCBAAAGAlEDAABgAAD4AABsAlSXAlJTAABUAlRdAlMBAAAGAlQDAlPVAAAkAAA0AAEWAABkAlefAlVdAABaAldVAlYBAAAGAlcTAlbDAABYAAD2AABkAAA0AAAwAlhBAAAGAmJDAl2VAllTAABYAl1ZAluhAlpXAAAkAlrdAAD8AltfAAB-AABKAl0dAlxfAABaAlzXAAAkAABcAABMAABAAmITAl5XAABUAmBfAmAZAl9hAABeAl_dAABaAABMAAA0AmHZAmGhAmFdAABkAABoAABsAAA0AADgAAAWAn0XAm3fAmkZAmPhAAAwAmRdAABaAmbHAmUBAADWAmaDAmXTAABUAmZVAABgAAC2AAD2AmjDAmeTAABUAmiBAmhVAADMAAC2AABMAAAWAmmTAABUAm2VAmpdAABaAmxHAmwhAmtDAABqAmvBAACuAAEWAABkAm1BAm0DAADMAAAWAABAAAA0AnfHAnQDAm_BAm8VAADMAm-ZAADWAAA0AnBTAABUAnJVAnIdAnFhAADmAnHZAABgAADoAAA6AnPhAnOZAnNdAADcAAA6AAA0AADiAnehAnXZAnUBAADWAnWdAADcAAA6AnZTAABUAndBAncdAABMAADOAAEWAAAMAnzhAniTAABUAnsZAnldAADcAnrVAnqDAnpBAADMAAA6AAAWAADeAnyDAnxBAnwVAADMAAA0AABAAAAWAAAAAoyfAobHAoChAn5BAACuAoBTAn8ZAABeAoADAn_VAADqAAA0AACoAAAiAoEdAABaAoSZAoNBAoITAABAAoMDAoLVAABgAAC2AACyAoRDAoQVAABgAADuAAD2AoaDAoZBAoYVAoXTAABwAABkAAA0AAEEAACoAoxZAomhAofTAABeAolVAokBAojDAACSAAAWAAAiAACUAoodAABaAowVAovDAouBAotTAABwAACMAABMAAAWAACUAAAyApkhApRHApAZAo7TAo4BAABAAo6dAABkAAA6Ao_BAo-dAABMAABKAAAiApQDApJBApIVApFdAABMApHTAABwAABKAAA0ApPTApOVApNdAACOAAA6AAA0AAAiAACoApjZApiVApbTApaDApXdAABkApZBAABwAAA6AAAWAphdApgDApfBAACgAAAiAAAWAABKAACUAAAyApsVAprHApqDAppZAABgAAAwAAAMAAAAAABsAv7LAtyZAr9HAq6hAqHFAp0fAAAAAp2XAAAyAp4VAAC8AqATAp7dAABkAp9BAABAAp_DAAAEAABmAqGdAqDBAABMAqFDAAAEAABwAABKAqdXAqKfAAAwAqUBAqNDAABIAqPdAABMAqRVAAByAqTTAABAAACCAqWVAAByAqcdAqZTAABkAqbDAABIAABwAAA6AqvBAqmVAqhfAACWAqjTAABAAqldAABMAABKAqoTAABAAqqdAABMAqufAqtDAAAYAAAkAABKAq1fAqyVAACWAq0DAAAYAAAkAq5TAq4dAABkAAA6AAAiArSFAq9XAAAyArJfArIdArBVAAC8ArDTAADKArFBAAA6ArHDAAAEAABwAABQArRTArMVAAC8ArOBAABAArQDAAAEAADUAAAQAroBArVTAABAArfXAredArZfAABWArbDAABIArdVAAByAACEAABQArnfArmdArjVAAE4ArlDAABSAAAkAABQAAAQAr8fArzXArsVAAByArydArvTAABKArxDAABIAABwAABQAr7TAr6dAr3VAADQAr5DAADSAAAkAABQAAAiAAAKAs_hAsQfAsBVAACWAsDXAAAwAsPBAsKFAsHTAADoAsJDAAAEAAEmAsOTAsNDAAEaAAAkAAEqAAC4AsuFAsbXAsaBAsVVAAByAsXTAAAiAsZDAAAEAAEmAAC4AslTAskBAsfVAAECAshdAABkAsjDAAAEAAEeAAC4AsnDAAAEAstVAssdAsrBAAEuAAC4AABKAAEmAs-BAs5XAs4dAszDAAEsAs1VAAByAs3TAABkAAEmAAEcAs9TAs8dAABkAAEcAAEqAAC4AtXFAtWBAtDDAAAEAtNTAtGXAAAiAtIVAAECAtMdAtLfAAA6AABqAABQAtRXAtQVAAByAAEmAtVfAtUdAAA6AABQAAAQAAC4AtxfAtkXAtjdAtcVAAByAtiBAtfTAABKAthDAABSAAEmAAC4AABQAtwTAtvdAtoVAADQAtupAttBAtsDAABSAAAkAAC4AADwAABQAAEqAAAAAusXAurTAuKBAt3FAAAiAt5DAABCAt7VAAByAuDfAuCHAt_dAABKAuBhAABcAABQAABgAuJHAuIdAuHhAABMAAB-AACIAABgAuYdAuNVAAByAuXDAuQFAAAEAuWHAuTfAABKAuVhAACQAAAKAAC4AACKAugFAufHAucDAAAEAueVAAByAACKAAC4AuqHAupfAukVAAByAuoDAunhAAAYAABQAACKAAA6AAC4AABEAvcFAvHfAu8HAuxhAAAAAu7dAu6TAu1BAAA6Au3DAAAEAu5VAADQAACKAABEAABQAvGBAu_dAAA6AvFTAvCDAAAEAvEVAAECAABgAABEAAC4AvbTAvadAvZhAvSHAvNVAAC6AvPBAABMAvRDAAAEAACKAvYBAvVDAAAEAvXVAAECAABgAAC4AAAwAAA-AABEAvyfAvxBAvwHAvnhAviDAAAYAvmTAvlVAAEAAAAkAABEAvvdAvuTAvrDAABSAvtVAADQAAAkAABEAABQAAAyAAA2Av6hAv5HAv4BAv3dAABMAAA-AAA2AAAyAAAwAyvVAxeDAwvFAwYZAwBHAABgAwNhAwEfAAB-AwMBAwHXAAAkAwJTAABwAwLdAACgAABKAAC4AwXBAwQXAAAkAwSTAABwAwWfAwVdAAA6AABQAAAQAAC4AwuTAwbXAAAkAwldAwefAACCAwkhAwhHAACOAwjBAABwAAC4AAAwAwtfAwshAwpHAAAAAwrBAABwAAC4AABQAAA-AABEAxJHAw2BAwzZAABgAw1TAABwAABEAw4ZAABgAxIXAxBhAw8fAABqAxAdAw_TAACOAABEAAA6AxHfAxGdAxFTAABKAABEAABQAAAKAAA2AxdBAxMTAABwAxcXAxVdAxQfAABmAxUhAxTZAACgAABEAAAAAxbZAxafAxZhAAAwAABQAAEcAABEAAEqAAC4AyKFAyJHAyIBAx1hAxsZAxlXAAAyAxnfAAAAAxpTAABAAxrdAABMAABKAxufAAAAAxwdAABMAx0XAxzTAAAiAABEAAA-Ax_ZAx4XAAAyAx6TAABAAx-fAx9dAAA6AABQAAAQAyHTAyCXAAAiAyGfAyFdAAA6AABQAAAwAABEAAACAAAWAymfAydXAycHAybBAyUZAyRhAAAwAyTdAABWAABQAyaTAyXdAABKAyZhAABcAABQAABEAAACAAAWAylZAykHAyjBAyiTAABAAACGAAACAAAWAACoAyuhAytHAysBAyrdAABMAAB8AAACAAAWAAAMA0DZAzaXAzZTAzGhAy9HAy2FAAAyAy4fAAAwAy6BAABAAy8dAABkAAA6Ay_fAAAwAzDFAzCBAAAiAAC4AzFdAABkAAEcAzQHAzJFAAAyAzLBAABAAzPfAzOdAABKAABQAAAKAzYdAzVFAzUBAAAiAAC4AzXfAABKAAAAAABQAAAOA0CTAzvhAzmHAzjFAzgfAAAAAzidAABkAAC-AzlBAABAAADEAzuFAzpdAABkAztfAzsBAADoAAC4AAC-AACUAz5HAz4fAz1FAz0dAADKAABQAz3BAABAAADEAABsA0BFA0AdAz_fAz-BAAA6AAC4AABsAABQAACUAAAOAAA0A7uFA4LfA2GXA03ZA0KhAAAwA0MHAAAyA0idA0PBAAA6A0ZDA0SVAAAkA0YJA0VTAABKA0XLAAB8AADgAAC4A0hJA0cTAABKA0gLA0fVAAC-AABwAAAWAAC4A02BA0tDA0mVAAAkA0oTAAAiA0sJA0rLAAACAAC2AABQA0vTAAAiA01JA00LA0zVAADEAACOAAAWAABQAABMA1jHA06hAAAAA1OdA09TAABKA1NpA1ABAAA6A1MJA1HLA1EVAAC-A1GDAAB8AABwA1LDA1KVAAAkAAA0AAEWAABEAAEGA1iTA1ZVA1YJA1TBAAAiA1VDAAAkA1XLAAAOAAD2AABQA1hLA1gJA1dBAAAiA1fDAACGAACgAABQAAA0AABkA11BA1mTAAAiA1odAAA6A10JA1vVA1sDAAAkA1uLAADEAAAWA1zLA1yDAAACAABgAAA0AABEA2FTA14dAABKA2EJA1_DA18LAACGA1-VAAAkAAA0A2DVA2CLAAAOAAAWAABgAAC4AABAA2-HA2JhAAAAA29ZA2kTA2NdAADKA2XVA2QDAABgA2WJA2TBAABAA2VLAAAOAAD2AABQA2jpA2aBAABAA2iDA2drAAAeA2hJA2gLAAAqAAByAABQAAEyAAEGA28dA27pA2yVA2prAAAeA2xJA2sLAAEgA2uBAAA6A2wDAABgAABCAABUA20BAAA6A26DA25JA24LAAB8AAByAABUAABwAAEGAACaAAAsA4KZA3rDA3ShA3DVAAB-A3LTA3GBAADoA3KJA3JLAAB2AAByAAC4A3RBA3QJA3PLAAACAAByAABUAAD-A3edA3VBAAA6A3dTA3YVAACCA3cLA3bJAAB8AAC4AAByAAD-A3qTA3pJA3kLA3jBAAACAABMA3oVA3nBAABwAABMAAByAABQAACaA4BBA32hA3vTAADoA31VA30JA3zLAACYAAAWAABUAAB0A34dAAA6A4AVA3_JA3-TA39LAAAOAAAWAACaAABQAAB0A4JVA4IJA4HLA4GTAAAOAAD-AAAWAAC4AAB0AAAsA6RXA6QhA5DHA4QZAAAyA4qdA4TTAACMA4hVA4WpAADwA4gJA4ZLAAEYA4frA4cBAABMA4eDAAAkAAEWAAASAABEA4pLA4kBAABMA4oDA4nJAAA4AABEAABwAAA0A5CTA41VA4uDAAAkA40JA4xBAAAiA4zLAAAOAABSAABaA5BrA44BAAAiA5ADA47pAADwA4_JA4-LAACGAAA0AABaAAE6AAASAADIA5pBA5YZA5HdAAEEA5JTAAAiA5RVA5MDAAAkA5QJA5PLAADEAAAWAABaA5XJA5WDA5VLAAACAADQAAEkAABaA5aTAAAiA5iVA5hJA5eDAAAkA5gLAADEAAAWAABEA5oLA5nJA5mDAAACAABgAABEAAA0A59ZA58dA57JA50LA5vVAACmA5xTAABkA5zDAAEUAABwA56DA53VAAAkA55TAABkAADgAAAWAAC4AABuA6HVA6GJA6FTA6CLAAAOA6EDAAAkAAAWAABAAAC4A6PLA6ODA6NJA6MTAACGAABAAAC4AABgAAA0AAAIA7thA7sZA7BHA6sdA6XTAABkA6hVA6aDAABgA6gJA6dBAABMA6fLAACmAABCAABUA6rrA6kBAABMA6qDA6pJA6oLAAA4AAByAABUAABwAAASA7ATA63VA6wDAABgA62JA6zBAABAA61LAAAOAABSAABaA6_LA6-JA67BAABAA69DAAAqAABmAABaAAByAABKA7XdA7ETAABkA7OVA7NJA7ILAACmA7MDA7LBAACgAAD-AAAWAABUA7WJA7VLA7UBA7TDAAACAAB0AAD-AAByAABUA7jVA7iTA7hBA7cDAABwA7gJA7fLAAAOAAAWAABaAABuAABKA7rJA7qLA7pBA7oDAAACAAB0AABuAAByAABaAAAsAAAIA_-HA-HZA9AhA8ZBA70dAABMA8KXA73fAAAwA8BDA76VAABgA78TAABAA8AJA7_LAAACAADQAABaA8JLA8ETAABAA8IJA8HVAACsAACCAABaAAAEA8MTAABAA8YJA8TVA8QDAABgA8SLAACsAAAEA8XLA8WDAAACAAAkAAByAABUA8vXA8cfAAAwA8uJA8tdA8mDA8hVAABgA8jTAABkA8lLAAA4AAECA8sLA8pTAABkA8rVAACmAABwAAAEAAA6AAAGA8_JA8-TA8zdAABkA85DA82LAAAqA84VAABgAAByA89LA88VAAAOAAAkAAAEAAAiAAAGA-GfA9jBA9ETAABAA9WXA9HdAABWA9PVA9KDAABgA9OLA9NJAACsAABQAAAEA9VDA9UJA9TLAAACAAC2AABQAAEiA9iJA9dLA9aVAACsA9cDAAACAAAkA9hDA9gVAABgAAByAAAEAABUA93XA92dA91JA9uLA9pTAABKA9rVAAC-A9tDAAESAABwA90DA9xTAABKA9zVAABgAAECAAAEAAAGAAEKA-FTA-EJA9_LA98VAAAOA9-DAAAqAAAkA-DDA-CVAABgAAByAAAEAAAGAAAiAAAIA_RhA_QXA-zBA-eDA-TVA-OfAABqA-QdAABMA-STAABwAADIA-dLA-WJAAACA-YdAABMA-cfA-bTAABcAABEAABaAAA0A-ofA-hTAABcA-nVA-mJA-lLAADGAAAEAABEAADAA-qdAABMA-yVA-xLA-wJA-vTAAAOAADIAABaAAAEAADAA_HDA_GTA-9fA-4VAABqA-8JA-7LAAEMAAA0AAAGA_FJA_EdA_BVAACOA_DLAAA4AAA0AAA6AAAGAAEQA_PVA_OJA_NLA_MTAAAOAAEQAAAEAAAGAADAAAAsA_9fA_8XA_pdA_WTAABKA_gVA_fJA_aLAAC-A_eDA_dBAABmAAEQAAAEAABEA_oDA_nJA_mLA_lBAAACAAEQAAA0AABEAADAA_7BA_6JA_zDA_uLAAACA_yVA_xTAABwAABkAAA0A_5VA_4LA_3TAAAOAABkAAAEAADAAABQAAEKAAAsAAAIAAB4"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 9), (3, 5, 10), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0252
