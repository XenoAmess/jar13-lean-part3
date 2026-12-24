module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 960, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1025, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [72], [132], [130], [257], [136], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨98410, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081450, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589930, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572970, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592528, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592906, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨595968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨87088, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49353, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1087488, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52272, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26885, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨88069, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49232, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨82064, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨102917, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594437, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25344, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨86528, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨1081536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84492, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨590016, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51712, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨593056, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83616, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589990, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84646, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98393, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨81978, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83466, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99930, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102992, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85157, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82083, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨87043, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103507, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49206, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨100873, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84672, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49308, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨54332, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨54422, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨84586, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨98453, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103430, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103477, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50694, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨102966, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28937, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨55305, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨99990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85187, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53772, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨26979, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨88163, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52227, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49251, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨26960, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85082, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨88144, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100005, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨53926, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨50860, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨88118, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50890, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨50784, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨87126, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨1084576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26025, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨52393, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨83654, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53952, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨101433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨53866, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨29072, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨55440, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨101523, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83564, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨103011, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85052, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨82117, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1084426, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26010, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨52378, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1086560, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54377, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨99945, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87141, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82012, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨55459, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨54467, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨101027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100922, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55354, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfUPALxNAEgXAAFZAABeAB9HAA4hAAJfAABEAALFAAAiAAhdAAWDAAPVAACqAARLAAAQAATJAABQAAVTAACcAAAsAAYTAACcAAaBAABGAAcJAABQAAgLAAfVAAA2AAAWAAACAAtDAAkLAAAQAAmVAACqAAsBAApJAAASAArTAACkAAAsAABOAA3BAAwTAACkAA2VAAzLAAA2AA1JAAASAACYAAC0AABOAA6FAAAiABYTABFVAA-DAACqABALAAA2ABCJAABgABEBAACkAAACABHBAACkABRfABKdAABqABQDABNLAAAQABPJAABgAAA8AACSABXDABULAAAQABWJAABgAACyAACwABsfABrdABcBAAA-ABkVABfDAACqABhLAAA2ABjJAABMAAACABqDABnLAAAQABpJAABMAAAsAAAWAABcAB8BAB1DABwLAAAQAByJAAASAB0VAACqAAAsAB7VAB4JAAASAB6LAAA2AAC2AACwAABWADLhACiTACBdAACcACDJAABgACPLACGVAAA2ACODACJFAABSACLfAABEACNBAACeAABOAAB0ACZBACSFAAAwACUfAABEACYVACXDAAAWAACYAACiACbfAABEAChVACgFACfDAAAgAAACAABOAAB2AC2VAClLAAA2AC1BACsdACpJAABQACrDAADAAAB8ACufAABEAC0FACxDAAAgACzJAAAkAAB8AADCAAA0ADKBAC_dAC6JAABQAC-DAC9LAACMAAAsAAB0ADBfAABEADJFADIDADFLAABSADHJAAAkAAAsAAB0AADCAAA0AD_TADmVADPLAAA2ADbBADSFAAAwADafADVdAABqADXDAAAWADZJAABgAACCAAAAADldADefAABqADkFADhJAABgADjDAAAgAAACAAAAAABGAD0dADpfAABqADzFADsBAAAwADuJAABgADyDADxLAABSAAB2AAB0AAAAAD-BAD3FAAAwAD9DAD6JAABgAD8LAACeAAA8AAB0AABGAEfdAEeBAEPfAEEJAABMAEKDAEHLAADKAEJVAADIAAAsAEOLAENVAAA2AAB0AAB8AEdFAESJAAAkAEYDAEVLAABSAEXVAAAgAAAsAEcLAEbVAAA2AAB0AAB8AAAAAAA0AABcAH4fAEjhAABEAF7FAEmHAAAiAFSdAE9ZAEqTAAD0AEyDAEtJAABMAEvVAADwAExLAABSAAAsAE0JAABMAE6VAE3LAAAqAE5BAABOAAACAE8BAABOAAAWAE_BAABOAFJDAFITAFDJAABMAFFLAABSAFHVAAC0AAB2AAA0AFRVAFQTAFNJAABMAFPLAADkAAACAAA0AAB0AFmZAFlBAFWTAAEMAFeVAFZDAADwAFbLAAAqAFdJAAAkAACCAFkDAFhJAAAkAFjLAABSAAAsAACEAABGAF6BAFxDAFwTAFrJAAAkAFtLAABSAFvVAAAWAAA8AABcAF5VAF4TAF1JAAAkAF3LAAAuAACCAABcAAB0AABGAHNZAGmTAF_dAAD0AGTHAGKVAGDLAAAqAGFBAAA0AGHDAAB0AGJJAABUAAACAGSDAGNLAAAQAGPBAAA0AGRJAABUAAAyAAAgAGdVAGWLAAAqAGcBAGZDAAAWAGbJAABUAACCAABGAGlDAGkBAGhJAABUAGjLAADYAAEKAABGAAAgAHMBAG5HAGyDAGrLAAAQAGtdAAA-AGvJAAASAGxVAAB0AAAsAG0JAAASAG4LAG3VAAAqAAAgAAAoAHLdAHEVAG9DAAEkAG_pAABiAHBJAABMAHDLAAAqAAAoAHKDAHHJAABMAHJLAADKAAAsAAAgAABkAAAwAH3HAHkBAHRdAAA-AHbDAHULAAAQAHaTAHXJAAASAHZVAAAWAAA8AABcAHdJAAASAHjLAHiTAHhVAADeAAAgAABcAADgAH2dAH1TAHuDAHpLAAAQAHrJAABMAHtVAADiAAAyAHwJAABMAH0LAHzVAADkAAAgAAACAAAwAABKAABmAJuFAH7HAAAiAJBZAIYTAH_BAAEMAIHVAICJAABUAIEDAADwAIGLAAAqAAACAIRhAIKdAABcAIQDAINLAABSAIPJAABUAABCAADIAIXDAIUJAABUAIWLAABSAAD2AAAcAIuVAItdAIkhAIdDAADwAIfJAABQAIhBAAEOAIjLAAAqAAACAImDAADwAIoLAAAqAIsJAIrBAAAkAACaAAEoAABqAI6DAIxLAABSAI5JAI4dAI1hAABQAI3BAAAkAACaAABqAAAsAJAhAI_dAI-BAAEOAAAWAABqAAAcAJthAJYdAJFBAAEOAJPDAJOTAJJLAABSAJLJAABQAJNVAADyAAB2AAA0AJXVAJWTAJTJAABQAJVLAABuAAACAAA0AAB0AJsBAJjDAJcLAABSAJiTAJfJAAAkAJhVAAAWAABCAABqAJlJAAAkAJrLAJqVAJpTAAAuAABqAAB0AAEqAAC6AAA4ALCZAKfTAKKVAJ9HAJ0BAAA0AJ2LAAAqAJ8dAJ5JAABUAJ7DAAB0AAACAABOAKJhAKAdAABcAKIBAKDDAAAWAKFJAABUAKHLAAAqAACYAABOAAAAAKeDAKTHAKOBAAA0AKQLAAAQAKSJAABUAAAyAKdhAKWdAABcAKcBAKZJAABUAKbLAADYAABCAABOAAAAAAAgALBdALABAKvHAKkJAAASAKqDAKnLAAAQAKpVAAB0AAAsAKuLAKtVAAAqAAAgAAAoAK_hAK4VAKzJAABQAK1DAACSAK3LAAAqAAAoAK-DAK7JAABQAK9LAACMAAAsAAAgAAAAAAAwAABqALwhALvHALadALHBAABGALRDALKLAAAQALQTALNJAABQALPVAACEAAAyAAAwALZTALUJAABQALYLALXVAABuAAAgAAACAAAwALuBALlDALeLAAAQALkTALhJAAASALjVAAAWAABCAABqALtTALoJAAASALsLALrVAADeAAAgAACYAABqAABOAABmAAA4AVrJAP0LANHVAL2ZAAAqAMgXAL5TAAAsAMNhAMEHAL9fAAB4AL_dAABQAMBFAACQAMDBAAASAABOAMMBAMHdAABQAMJFAAAyAMLfAAB4AADCAAA0AMXHAMWdAMRfAABCAMTBAAASAMVFAACQAABWAABcAMfBAMedAMbFAAAyAMdfAABCAAAAAABcAAA0AMiTAAAsAM0dAMlhAABQAMtBAMoHAAASAMsfAMrFAABOAABmAAA4AMzFAMyfAMxHAACgAAA0AAA4AAAwAM-BAM9hAM8fAM5FAACuAM7HAAASAABmAABqAABcANGhANFFANEHANDfAAAAAABqAAA0AAAwAABcAOZDANKHAAAQAN0FANNBAAACANhhANYZANRXAAB-ANTdAABQANVTAABUANXfAAB6AABqANgTANbXAAAoANddAABQANffAAB6AAC6AAA0ANrZANqdANlTAABUANnXAAB-ANpfAACYAACaAABGANzdANyTANvXAAAoANxfAACYAAA4AAA0AABGAN2BAAACAOKZAOBdAN6TAABUAOAXAN9fAAD-AN_hAABQAAAAAAAwAODTAABUAOJXAOIfAOHhAAA4AABGAABOAAAwAOYXAOXTAOSdAOPhAABQAORfAABqAAAAAOWhAOVfAAAYAABOAABGAAA0AABmAPHZAOyXAOdTAABUAOxBAOodAOhfAAD-AOjhAABQAOlFAAD4AOnHAAASAAAAAOqFAAD4AOwfAOthAAA4AOvHAAASAACEAAC0AAAWAO0TAABUAPGBAO3HAAASAO_dAO6hAABQAO-fAO9FAABOAAAgAAAcAPFfAPEhAPDFAACuAAAgAACEAABqAAAWAPzHAPehAPLBAAASAPVFAPUTAPPXAAEGAPRdAABQAPTfAAAAAADIAAAWAPdXAPcTAPZdAABQAPbfAAAYAABOAAAWAAAgAPgBAAASAPqFAPpdAPoTAPlXAAEGAPnfAACgAAA4AAAWAACSAPyXAPxTAPwdAPvfAABqAACwAACSAAAWAAAgAAB0AR0HAP3BAAASAQ_FAQWXAP7TAAEGAP9ZAABmAQJdAQAfAACgAQGVAQDDAAAgAQFhAABQAAEIAQIhAABQAACWAQRVAQMDAAAgAQQfAQPhAAAAAABcAADKAQVfAQUhAAAAAABcAADkAQqfAQZdAACgAQjDAQiVAQdTAAAUAQfZAAB0AQhhAAAAAABcAAA2AQpTAQmZAABUAQohAAAAAADGAACeAQ0ZAQtTAABUAQzdAQyDAQxVAAB0AAA2AACeAABqAQ-hAQ3dAABQAQ9VAQ8DAQ7TAAAUAABqAADKAAA2AAA4ARfTARSdARDZAABUARNXARGhAABQARIfAABqARMVARLDAAAUAABSAACWARRVARQDAAAUAABSAAA2AReDARVVAAAUARXZAABUARdXARcfARbhAAAYAAEcAABOAAA2AABSARzVARyDARxXARqfARlZAAB0ARnhAAAcARpdAAEUAABcARsZAAB0ARwhARvdAABQAABOAABWAAAwAABSAAAuATYZAShhASKXAR5fAAA4AR7dAABQAR9TAABUASFDASEVASBFAAAgASDBAACOAABOAADkASJFASIBAAD4AADKAABSASMTAABUASYDASPdAABQASXVASSBAACOASWFASVfAACwAABqAAAwAAA2ASgBASfFAScfAACuASedAABQAABqAABSAACeATDDASkTAABUAS6dASvXASofAAD-ASuFASrBAAD4AStVAAAgAAEaAAAAASzBASyVAACOAAA2AS5FAS4VAS3fAACmAACaAAA2AAAwATCBAS9VAACOATBFATAXAAD4AAA2AAEEAABGATXfATOXATHdAAD-ATJTAABUATNFATMBAAD4AABGAABSATQTAABUATWdATVFATUBAABOAACeAABSAACoAAAEAUchAUHXAT0TATdfAAAYATtDATmVAThBAAAWATjdAABQATlFAAAgAABOATodAABQATsBATrFAAAwAAEAAAEYATzFATwdAABQATyBAAAwAADKAABSAT2dAABQAUAfAT_BAT6FAACuAT-DAT9VAAECAAEAAABSAAA0AUGDAUFVAUEFAAAgAADCAADkAAD6AUbDAUaFAURfAUMBAACuAUQTAUPVAAC8AAA2AAA0AUTdAABQAUZVAUYBAUXTAAAWAABqAAC6AAA2AABmAACsAVWDAVDFAUyXAUpBAUiVAAAgAUofAUldAABOAUnTAAAwAABcAACWAUxdAUwTAUtVAAAgAUvfAABqAACWAAA0AABGAVCfAU7dAU2BAABOAU6TAU5VAAC0AAA2AAA0AVBBAVATAU_VAAAWAAA2AABcAABGAAA4AVVfAVUXAVNTAVIdAABqAVMBAVLVAAAWAAEAAABGAVTBAVSdAVRVAADIAAEAAABcAAA0AABmAAAAAVqfAVpXAVgdAVfFAVcBAABOAVeTAABqAAA0AABSAVoVAVnBAVmFAVlTAAAwAABcAABSAABGAAB0AACsAAAEAbHLAZQXAXnFAWsfAV5hAVyVAAB4AV0ZAAA4AV2DAAB6AV4HAAAAAAB0AWLZAV8HAABmAV-DAAB-AWAVAAAqAWGdAWDBAABOAWFTAABqAAAWAWKBAWJTAAAwAACEAABGAWZVAWOHAACQAWUdAWRBAABOAWTTAABqAAA0AWYBAWXTAAAwAABcAABGAWjdAWcBAABOAWeTAABqAWiHAWhDAAAQAAAWAAA0AWrTAWmBAAAwAWqHAWpDAAAQAACSAABGAABcAXCHAWvZAABmAWxVAACQAXBdAW6hAW1DAAAQAW3BAABGAW5TAABkAAAWAXATAW9BAAAwAW_DAAAQAACUAACIAABMAXchAXbdAXOZAXHBAABKAXJDAAB-AXLVAAAqAXNTAABcAAAWAXUDAXRBAACMAXTTAAByAAA0AXaVAXXBAACKAXZTAABuAAA0AAB0AABMAXmBAXfTAAAwAXlZAXiDAAB-AXkVAAAqAACGAACIAACAAYlfAX8VAXrhAAB4AX1HAX0BAXvZAAAqAXxdAADuAXzTAADeAABcAAAkAX3ZAAAqAX7TAX6dAABqAAEeAAEgAYOZAYNBAYAhAAA4AYGHAYDTAAA0AYFDAAAQAADoAYMdAYJTAABqAYLDAAEiAADoAAEeAAAkAYgTAYRdAABqAYZHAYYBAYVDAAAQAYXhAACaAADmAAAkAYfhAYeBAYdDAAEmAAB0AAAkAAEeAYkHAYjDAAAQAADoAAEgAZPBAY8HAYpDAAAQAYzVAYydAYtTAADeAYvhAABGAYxZAAAqAACIAABMAY7dAY6TAY3ZAAA0AY5hAABGAACwAADoAABMAZOhAZNdAZGZAZBVAAAqAZDTAABcAZFDAACMAADoAZMTAZJVAABuAZLDAACMAAB0AAEgAABMAAAAAAAkAbGTAaDZAZoBAZVDAADYAZXHAAA0AZZVAAAqAZhhAZgFAZddAABcAZffAABWAABMAAAgAZndAZmfAZlFAABOAAAgAAAcAADQAZ2dAZrVAAAqAZ1DAZ0FAZvfAADaAZxhAABcAZzHAAAQAACAAAAkAADMAaCFAZ_DAZ6HAAAQAZ-hAZ9fAAB6AABMAABGAaBVAAAqAADMAAAkAaphAaYHAaNdAaIBAABGAaKDAAAQAaMVAABuAADMAaXfAaQFAAAAAaWBAaTDAAAQAaVVAADeAAAgAAAkAABMAaoBAanFAagDAaddAACMAaffAAB6AABMAamVAajdAABuAalfAADWAABMAAB0AABmAADSAa9HAa8dAa7fAa0FAavVAADcAaxBAABOAazDAAAQAADMAa6BAa3VAADeAa5DAAAQAAAgAAAkAAA4AADUAbFdAbEfAbDFAbCBAABOAADSAABmAAA4AADUAABgAdvDAcmVAb5XAbMFAAAgAbkfAbZHAbYBAbRhAAAcAbTZAAB0AbVdAADIAbXTAAAWAABcAAAkAbjBAbcdAADIAbeTAAAWAbiZAbhhAAA4AAEeAAEgAAAkAb4BAbvHAbudAbphAABGAbrTAAAWAbtZAAB0AACIAABMAb3dAbyTAAAWAb2ZAb1hAACSAAAAAAEgAABMAAAkAclTAcQZAb9BAAAWAcHdAcGFAcBHAAB0AcDfAAC0AcFhAABcAACAAAAkAcPFAcKHAAB0AcOfAcNhAACwAABGAABMAAAkAcSBAAAWAccdAcbHAcWhAACEAcafAcZFAAC0AAAkAAA4AADSAckhAcjfAciFAchHAAAAAADSAAAkAABMAADUAABgAduXAdJZAdITAc5dAcshAABcAcufAABqAc0BAcxFAAAwAczHAAA0AAAAAc4FAc3HAABmAACAAAAkAdHfAc8hAAA4AdCFAc_HAABmAdBBAAAwAABGAdGHAdFBAAA0AAAkAAEeAABMAAAsAdtTAdcdAdNfAABqAdVFAdQBAAAwAdUHAdThAABkAACWAAB2AdbHAdaBAdZhAABGAACWAAAkAAEAAdsfAdlBAdgFAAAwAdkHAdjhAACaAAA8AAEAAdrHAdqFAdphAAAAAAA8AAAkAAB2AABMAAAsAAA2AfFVAeaHAeZFAeYBAeFXAd2ZAABmAd-dAd5TAAAwAd7fAABOAd9hAABGAACIAeATAAAwAeEfAeDhAAAAAABcAABMAePdAeOTAeJZAAA0AeLfAABOAeNhAABGAAA4AABgAeXTAeSZAAA0AeWfAeVhAAAAAADUAABMAABgAAACAABSAfEFAfDBAewfAenXAegdAABOAemhAejZAAA4AelTAAAwAAB8AACCAevZAeuTAerhAABWAetdAABOAACCAABgAACsAe6XAe5hAe0TAAAwAe4ZAe3dAABKAABMAAB8AAAEAfCZAfBhAfATAe_dAABcAABMAABgAAAEAACsAAACAABSAfTXAfSFAfNHAfMBAfLTAAAwAAAsAAACAfRBAfQTAAAwAAAsAAACAABSAAA2Ay4NAo_JAjkLAg9DAfoVAfbXAAA2AfdFAABSAfjHAfgBAAACAfiTAAAsAAAwAflBAAACAfnTAAAsAAAwAgUHAfrFAABSAftBAAACAgBfAf4XAfxZAACsAfzhAAAEAf1TAABgAf3dAABMAABcAf6hAAAEAgATAf9ZAAB8Af_dAABMAABKAAAwAgLXAgEZAACsAgGTAABgAgKhAgJdAACCAABOAABWAgTdAgOhAACCAgSZAgRTAAB8AAAwAAA4AABOAgWFAABSAgYBAAACAgsXAgjdAgcTAABgAgiZAgffAABMAghhAADUAAAAAAA0AglTAABgAgrZAgqfAgphAAA4AABGAABOAAA0Ag8ZAg1dAg0TAgxfAABMAgzhAABcAAAAAAAwAg7TAg6fAg5hAACIAABGAABOAAAwAABmAiHVAhAXAAA2AhmZAhDTAAAsAhVdAhGfAABMAhOBAhJHAAB2AhLFAAAkAhNhAAA8AAAAAhUFAhRHAAEAAhThAAA8AACaAAAwAhlfAheFAhZHAAEAAhbBAAAkAhdhAACWAABGAhkBAhhHAAB2AhjhAACWAABkAAAwAABqAhoTAAAsAh4dAhrfAABMAh3hAhyFAhvHAAEeAhxBAAAkAAA0Ah2HAh1BAABGAAAwAABmAAA4AiGhAiFfAiABAh9FAAAkAh_HAACAAABmAiEFAiDHAAAAAAA0AAAwAABqAABcAi1XAiKTAABgAigZAifBAiWdAiPhAADUAiRfAABMAiTFAAAkAiVHAADSAAAAAiYHAADSAiehAibfAAA4AidFAAAkAAC0AACEAAAWAi0BAirdAikFAAAkAiqHAinfAABMAiphAABGAACwAAB0AitFAAAkAizHAiyfAixhAACAAABcAAC0AAB0AAAWAjjFAjMfAi5BAAAkAjDHAi8dAABMAjCTAi_ZAAEgAjBhAAAAAACSAAAWAjFdAABMAjLhAjKTAjJZAACIAAB0AAAWAABGAjYHAjPBAAAkAjXdAjWTAjTZAAEgAjVhAAEeAAA4AAAWAADIAjaBAAAkAjihAjhZAjgdAjfTAABcAAAWAADIAAB0AAAcAAAgAlcXAjnTAABgAkrZAkGhAjzHAjsdAADUAjufAAA4AjwFAABmAjyBAADSAABOAj1dAADUAj3fAAA4Aj_FAj6BAAAkAj-VAj9DAAAgAAAQAADeAkFVAkEBAkDDAADMAAAQAABOAADcAkYHAkJBAADSAkLFAABmAkTDAkOVAAB0AkSdAkRfAABMAADWAABuAkXdAkWfAABMAAB6AACMAkkdAkbfAABMAkjFAkeBAAAkAkiDAkhVAAAgAADeAAAQAAAAAkqBAkpDAkoVAADMAABuAAAQAABGAlHBAk6dAkvFAAAkAkzDAkyVAADMAAAqAk5HAk2hAABGAk4fAABMAAB6AAAQAlGVAk9DAADMAk_FAAAkAlFfAlEhAlDHAACAAAAQAABcAADaAAAqAlbDAlaHAlZVAlShAlNdAADQAlPfAAAcAlRFAAAgAABOAlUFAAAgAlYdAlXfAABMAABWAABcAAAqAAA0AADYAnGFAmJfAlgBAAAkAl0HAljhAAAAAlldAABMAltZAloTAAEgAlsVAlrDAAB0AACMAABuAlzVAlyTAlxDAADoAACMAABcAAAqAmIDAl_VAl4dAABMAl6TAADoAl-ZAl9hAACwAABGAAA0AmBdAABMAmHTAmGhAmFZAACIAAAqAABGAADeAAAQAmzVAmiZAmRTAmOHAAEgAmQDAADoAAAQAmhdAmaHAmVhAAEeAmXBAAAkAmZDAAB0AAEmAmcBAAAkAmgDAmfhAADmAACaAAAQAABqAmkBAAAkAmyhAmtHAmodAAEeAmsTAmrDAADoAAEiAABqAmxTAmwDAADoAAAQAAA0AAA4AnFhAm8HAm7ZAm4TAAEgAm6dAAEeAABqAAAqAm-BAAAkAnEZAnDdAnCTAABcAADeAADuAAAqAAB4AoCfAntHAnUhAnLBAACAAnTTAnOZAACIAnSDAnRVAACGAAAqAAB-AAAwAnWdAABMAnkZAnfDAnaVAAB0AneBAndTAAA0AABuAACKAnjBAniTAAA0AAByAACMAnsBAnrDAnqVAnpTAAAWAABcAAAqAAB-AABKAoBZAoAVAnxdAABMAn5hAn0TAACIAn4BAn3DAACUAAAQAAAwAn_DAn-BAn9TAAAWAABkAABGAAAQAACQAABmAo2hAolZAoYVAoPdAoITAABcAoOBAoLHAABGAoNDAACSAAAQAAAwAoXBAoWTAoTHAAA0AoVDAAAWAAAQAABqAABOAokHAofdAocBAABGAoeTAABcAAAwAojBAoiTAAA0AABqAABOAACQAo1HAo0DAozVAoudAorBAABGAotTAACEAAAwAoyBAoxTAAAWAABqAABOAAAqAAB-AABmAo-VAo9ZAo8DAo7HAAB0AAAAAAB6AAA4AAB4Au3LAs4HArVZAqShApZDApGfAAAEApIXAACsApSdApLVAAB0ApNBAABGApPFAABSApRTAABcAAAwApUFAABSApYBApXTAAA0AABqAABOAptFApcfAAAAApeXAABmApmTAphBAAA0ApjdAABcAplVAAEAAADIApsdAppBAABGAprVAAEAAAAWAABqAp_XApwfAAA4Ap4dApzBAABGAp1TAABcAp3VAAA2AAAWAp-BAp7TAAA0Ap9VAAA2AAC0AABOAqJBAqCdAABGAqETAAA0AqIVAqHfAACWAABqAAAgAqRVAqMfAACWAqQdAqPTAABcAAAwAABOAAAgAqoXAqVDAACsAqXFAABmAqhfAqgdAqbVAAA2AqdBAAC6AqfTAABqAAAWAABQAqnBAqkTAAA0AqmVAAA2AAC8AACuAq8TAq7dAqyfAqtDAAD6AqvVAADkAqxFAADCAAAgAq0BAAA0Aq6FAq3DAABSAq5VAAEAAAECAACuAABQArUfArFDArAFAABSArEdArDBAADKAAAwAABQArNVArMdArJBAAEYArLFAAEAAAAwAABQArTBArSdArRFAABOAAAgAABQAAAWAAAYAsNhArsDArZfAAAEArjXAriTArddAACoArfFAABSArhBAACeAABOAABUArrdArqTArnFAABSArpBAABGAAD4AABUAAD-AsMTAr3dArwBAABGAr2VArzFAAEEAr1XAAA2AAD4AACOAsDXAsABAr7FAAAwAr9VAAA2Ar_fAACaAACmAsCVAAA2AACOAsLfAsGFAAAAAsKBAsJVAAEaAAAgAAD4AAD-AABUAslXAskTAsZDAsSBAACeAsUFAABSAsYfAsXdAABqAABQAACuAsjdAscVAAA2AsiBAsfFAAAwAshfAABqAACwAACOAABQAABUAs3fAs2dAs1TAsuDAsrFAABSAstBAADKAAD4AswVAADkAs0FAszBAABOAACOAAAgAABUAABQAAA4Au2BAtvFAtQTAs9VAAAuAs_DAABSAtBXAAAwAtJfAtIZAtFhAABWAtHdAABOAABQAAB0AtPZAtOhAtNdAABcAAEUAAAcAAB0AtedAtTDAABSAtdVAtcZAtXXAAA2AtZfAABOAtbhAAEcAAAYAABUAAAUAtuZAtlXAtiVAAA2AtkDAABSAAAUAtthAtsfAtpVAACWAtrDAABSAAAUAABqAABQAABUAuZXAuGfAt9ZAt0hAAA4At8dAt3VAAA2At5DAADKAt7TAABqAAAUAABQAuFTAuAdAABqAuCDAACeAuEVAAA2AAB0AABUAuYdAuPDAuKTAACeAuOZAuNhAADGAAAAAABUAuRVAAA2AuXTAuWZAuVhAABcAAAAAAB0AAAUAACgAu1TAu0ZAupdAuiVAuffAADkAuhhAABcAAAAAuoDAulfAADKAunhAABcAAAAAAAgAuzfAuuVAuthAACWAABQAuyDAuxhAAEIAABQAAAgAACgAABmAAEGAAASAxlVAwUDAvnZAu8HAAB0AvShAvRBAvIFAvBXAAAgAvDTAAAWAvFdAACSAvHfAACwAABqAvKdAACSAvMTAAAWAvQXAvPfAAA4AACgAAEGAAASAvmBAvdFAvWXAAAgAvYTAAAWAvcdAvbfAABOAAAYAABQAvfTAAAWAvlXAvkdAvjfAADIAAAAAABQAAEGAAASAv9XAv8TAvrBAAAWAv7HAv0dAvvfAABqAvxhAACEAvzFAAAgAACuAv6hAv3fAAAcAv5FAAAgAABOAABQAAASAABUAwTTAwABAAAWAwKdAwJFAwEfAAC0AwIhAwHHAACEAAASAAA4AAD4AwSfAwRhAwQFAwPHAAAAAAASAAD4AABQAAD-AABUAxkHAw7FAw6BAwnZAwaXAABmAwcTAAA0AwidAwfhAABGAwhfAABOAAAYAwmhAwlfAAAAAABqAABQAwxdAwwTAwrXAAAwAwtfAABOAwvhAABGAAA4AABUAw5TAw0XAAAwAw4fAw3hAAAAAABQAAD-AABUAAACAxjBAxQhAxHZAxAdAABGAxCTAAA0AxGXAxFfAAA4AACYAAAoAxJdAABGAxPTAxOXAxNfAACaAACYAAB-AABUAxaZAxTTAAA0AxZXAxYdAxXfAAC6AAB6AABQAAAoAxiXAxhdAxgTAxffAABqAAB6AABUAABQAAB-AAACAAAQAy3ZAyOXAyNTAx8dAxzBAxshAABcAxuFAAAwAxwHAAA0AxyfAABqAAAAAx1hAABcAx3fAABqAx7FAx6HAABmAAASAACuAyMhAyFBAyAFAAAwAyCfAAA4AyEHAAA0AACgAyLHAyIfAAA4AyKFAABmAABOAAASAABQAAAsAy2TAyjhAyaHAyTBAAA0AyVdAABcAyZFAyYfAAAAAABCAAAyAycdAABcAyifAyhBAygFAABWAACQAAASAABCAytHAymBAAA0AysdAyrFAyqfAADCAAB4AAAyAABQAy1fAy0dAyzFAyyBAABOAAASAACQAABQAAB4AAAsAAAqA6KXA2zfA0-FAzrZAy-hAAA4AzAHAABmAzWdAzDBAABOAzNDAzGTAABqAzMJAzJLAACYAzLVAAAgAADeAAASAzVLAzQTAABqAzUJAzTVAABCAAAWAAASAAAQAzqBAzhDAzaTAAAwAzgJAzdLAAACAzfVAAAgAABuAABQAzpLAzkTAAAwAzoJAznVAAAyAACEAABQAAAQAABGA0PTAzudAABqAzwBAAAwA0CHAzzhAAAAAz7VAz2DAAAgAz6JAz5LAAAsAACMAABQA0BJA0ADAz_LAAAoAAAqAACSAABQA0OJA0JDA0GLAAAoA0IVAAAgAAAqA0NLA0MVAAAsAAB0AAAQAAASA0lVA0SDAAAgA0eHA0VhAAAAA0ddA0YBAABOA0cJA0bLAABCAADYAABUAABcA0kBA0jLA0iJAAAyAABUAAAQAAA0A0zHA0ohAAAAA0ydA0rBAABOA0xDA0wJA0vLAACYAAAqAABUAAAWAABcA09BA08LA03dAABOA07JA06DAAACAAB0AABUAAAqAAA0A2yHA1tZA1ChAAA4A1YdA1FBAAC6A1PDA1OJA1JLAAEqA1LVAAB0A1NTAABqAAAuAAAkA1XLA1STAABqA1WJA1VVAABCAAAWAAAkAABSA1sBA1jDA1cVAAB0A1eTAAA0A1iJA1hLAAACAABuAABQA1lTAAA0A1rLA1qJA1pVAAB2AADyAABQAABSAAEOA2XTA2CVA13DA1yhAAAcA10dAABqA12BAAAWAAEOA2BLA16JAAAsA18dAABqA2AhA1_BAACaAAAkAABQAABSA2EdAABqA2OhA2NDA2MLA2JJAAEoA2LBAACaAAAkAAAqAADwA2WDA2VJA2UBA2TLAAACAAAqAAEOAABQAADwA2xBA2qVA2hhA2cDAAAcA2gJA2fLAAD2AABSAABUA2pdA2kDAADIA2oLA2nJAABCAABUAABSAABcA2wJA2vDA2uLAAACAAAqAADwAABUAAEMAAAiA6JhA4yFA3hZA24HAABmA3MBA27dAABKA29TAAAwA3FDA3EJA3BLAAACA3DVAAAgAADkAABMA3LLA3KJA3JVAAAyAADiAABMAAAQA3gdA3XDA3WJA3RLAADgA3TTAABcA3VVAAAgAADeAAASA3fLA3aTAABcA3eJA3dVAAA8AAAWAAASAAAQAAA-A4JTA3kBAAAwA34HA3ndAABkA3vVA3qDAAAgA3uJA3tLAAAsAADKAABMA33DA32pA31JA30LAAAoAAAqAABMAABiAAEkA4ADA3_JA38LAAAoA3-VAAAgAAAqAAASA4ILA4HdA4GJA4FVAAAsAAB0AAASAAA-AAAQA4xdA4eHA4VVA4ODAAAgA4QBAABGA4UJA4TLAAEKAADYAABUA4dLA4YBAABGA4cDA4bJAACCAABUAAAWAAAqA4oVA4hDAAAgA4nLA4mBA4lJAAAyAABUAAA0AAAQA4wLA4vBA4uDA4tJAAACAABUAAB0AAA0AAAqAAD0A6IHA5ddA5KZA43BAABGA5BDA46VAAB0A48TAABcA5AJA4_LAACCAAAuAAAkA5DTAABcA5JJA5ILA5HVAAA8AAAWAABSAAAkA5MBAABGA5cTA5VVA5QDAACEA5UJA5TLAAAsAABSAAAkA5bDA5aLA5ZJAACCAAAkAAAqAADwAAEMA5zZA5yBA5pDA5iVAAB0A5kTAAA0A5oJA5nLAAACAADkAABMA5rTAAA0A5xJA5wLA5vVAAB2AAC0AABSAABMAABOA6HTA6ADA5_JA56VA55BAAAWAABOA5-LA59BAAACAABOAAAqAABMA6GJA6FVA6ELAAAsAABSAADwAABMAAD0AAAiAABEA-mZA8vHA7ihA6vTA6QdAABcA6SBAAA0A6ifA6VFAAAAA6hJA6cDA6ZLAAB8A6bVAAB0AAA2A6gLA6fVAAAsAAAgAABSAAAkA6uJA6pDA6mLAAB8A6oVAAB0AAA2A6tLA6sVAAAsAADIAADKAABMA7JVA68dA6zBAABGA67FA62DAAB0A66JA65LAAA8AACeAABgAAAwA7IfA6_FAAAAA7HBA7GJA7DDAAB0A7FLAAB2AABSAABgAAAwAABqA7hLA7WBA7NdAABGA7VfA7QFAAAAA7UJA7TDAAACAAAgAABgAABqA7gFA7ZfAAAAA7fdA7eDA7dJAACCAABgAAAWAABqAAAwAAA2A8MTA75VA7mBAAA0A7ydA7xfA7qFAADCA7sDAAB0A7wLA7vJAAAsAAAkAABSAABEA74JA71DAAB0A73LAAAsAACMAABQA8LLA78BAAA0A8GdA8FfA8AFAADCA8EDA8DJAAB8AAAkAAAgAABEA8KJA8JDAAB8AADAAABQAAA2A8udA8tJA8iLA8ZBA8YfA8TVAAB2A8VFAABOA8XDAAACAAAgAABEA8hFA8gfA8dVAACiA8fDAACYAAAWAABEAAAwA8sVA8lDAAB0A8rFA8qfA8pBAABOAACeAABEAABSAAA2AABgAACcA91hA90FA9XTA9EfA81BAABWA89DA84VAACwA88JA87LAAC2AAA2AAASA9DLA9CJA9BVAAAsAACqAAASAAAQA9GdAABcA9WBA9PVA9KDAAAWA9OLA9NJAAAsAABMAAAQA9VDA9ULA9TJAAACAABMAAA2AACqAAA-A9rVA9qBA9hfA9cDAACwA9gLA9fJAACyAABgAAAQA9pdA9kDAACSA9oLA9nJAAA8AABgAAAQAABqAACkA9zDA9yLA9xJA9wBAAACAACkAABgAAA2AACqAAAiA-lfA-kFA-PdA-EDA97BAABOA-DTA9-VAAC0A-CLA-BJAACYAAASAAA2AACkA-OLA-NVA-IBAABOA-MJA-LTAAAsAACkAAASAACqAAAQA-bDA-aTA-ZBA-YJA-VLAAACA-XVAAAWAAA2AABQAABGAACcA-jVA-iLA-hJA-gTAAAsAACcAABQAAAQAACqAAAiAABEAABe"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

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

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0254
