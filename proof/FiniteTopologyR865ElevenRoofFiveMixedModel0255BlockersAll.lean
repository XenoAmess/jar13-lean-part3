module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [768, 1984, 1472, 2016, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 80, 130, 132, 136, 144, 257, 258, 260, 264, 272, 513, 514, 552, 560, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 528, 544, 1040, 1056], [66], [68], [130], [72], [132], [257], [258], [136]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98316, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081356, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨102, ⟨[(2,6), (3,6), (2,7), (3,7)], [68]⟩⟩,
  .edge ⟨98496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨170, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1584, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85, ⟨[(1,6), (3,6), (1,7), (3,7)], [66]⟩⟩,
  .edge ⟨590016, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨204, ⟨[(3,6), (4,6), (3,7), (4,7)], [72]⟩⟩,
  .edge ⟨1539, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨3274, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨3078, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨153, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2716, ⟨[(3,6), (4,6), (1,7), (4,7), (1,8), (3,8)], [72]⟩⟩,
  .edge ⟨6156, ⟨[(3,6), (4,6), (3,8), (4,8)], [72]⟩⟩,
  .edge ⟨2640, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨4752, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨2565, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨98470, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6310, ⟨[(2,6), (3,6), (2,7), (4,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨104448, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨595968, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98393, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3168, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨26885, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨98410, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589836, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨88069, ⟨[(1,6), (3,6), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49232, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨81929, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102992, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49157, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨86528, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1084426, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25859, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨52227, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5280, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1084473, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25904, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨52272, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨1083913, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25344, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨51712, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨5318, ⟨[(2,6), (3,6), (3,7), (4,7), (2,8), (4,8)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨100873, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82064, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨101386, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3125, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨5130, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨101536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98453, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨101523, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4700, ⟨[(3,6), (4,6), (1,7), (3,7), (1,8), (4,8)], [72]⟩⟩,
  .edge ⟨5228, ⟨[(3,6), (4,6), (2,7), (3,7), (2,8), (4,8)], [72]⟩⟩,
  .edge ⟨3155, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨1084563, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5267, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨82012, ⟨[(3,6), (4,6), (1,7), (3,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6336, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1081493, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6293, ⟨[(1,6), (3,6), (1,7), (4,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨81978, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081433, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6233, ⟨[(1,6), (4,6), (1,7), (3,7), (3,8), (4,8)], [66]⟩⟩,
  .edge ⟨5177, ⟨[(1,6), (4,6), (1,7), (2,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨1087488, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28937, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨55305, ⟨[(1,6), (4,6), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨49206, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨82083, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82117, ⟨[(1,6), (3,6), (3,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4805, ⟨[(1,6), (3,6), (3,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨4617, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨4771, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨101008, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1637, ⟨[(1,6), (3,6), (2,7), (3,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1622, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨101027, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29072, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨55440, ⟨[(1,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨83466, ⟨[(2,6), (4,6), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29091, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨55459, ⟨[(1,6), (2,6), (2,7), (4,7), (3,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2761, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨87126, ⟨[(2,6), (3,6), (1,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27081, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨49353, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨2659, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨26979, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨49251, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨83654, ⟨[(2,6), (3,6), (3,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1690, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (2,8)], [68]⟩⟩,
  .edge ⟨87088, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83564, ⟨[(3,6), (4,6), (2,7), (3,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27036, ⟨[(3,6), (4,6), (1,7), (4,7), (0,8), (3,8), (0,9), (1,9)], [72]⟩⟩,
  .edge ⟨49308, ⟨[(3,6), (4,6), (1,7), (4,7), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨103011, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572876, ⟨[(3,5), (4,5), (3,6), (4,6)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3244, ⟨[(3,6), (4,6), (2,7), (4,7), (2,8), (3,8)], [72]⟩⟩,
  .edge ⟨99945, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50784, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨1705, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨85052, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53952, ⟨[(3,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [136]⟩⟩,
  .edge ⟨26934, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨88118, ⟨[(2,6), (3,6), (1,7), (2,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50890, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨50694, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨6250, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨99990, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103430, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102917, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28986, ⟨[(2,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (1,9)], [68]⟩⟩,
  .edge ⟨55354, ⟨[(2,6), (4,6), (1,7), (2,7), (3,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1084576, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26025, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨52393, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨54332, ⟨[(3,6), (4,6), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨84672, ⟨[(3,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1086560, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54377, ⟨[(1,6), (4,6), (2,7), (3,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨53772, ⟨[(3,6), (4,6), (1,8), (4,8), (1,9), (3,9)], [72]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50860, ⟨[(3,6), (4,6), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [72]⟩⟩,
  .edge ⟨88144, ⟨[(1,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100005, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1081450, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53866, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨85157, ⟨[(1,6), (3,6), (2,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85187, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨102966, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨84492, ⟨[(3,6), (4,6), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2614, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨87043, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54467, ⟨[(1,6), (2,6), (3,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨103507, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100922, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87141, ⟨[(1,6), (3,6), (2,7), (3,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54422, ⟨[(2,6), (3,6), (1,7), (4,7), (2,8), (4,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589930, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84586, ⟨[(2,6), (4,6), (2,7), (3,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨103477, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83616, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨99930, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨84646, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53926, ⟨[(2,6), (3,6), (2,7), (4,7), (1,8), (4,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨26010, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52378, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨88163, ⟨[(1,6), (2,6), (2,7), (3,7), (3,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592906, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85082, ⟨[(2,6), (4,6), (1,7), (3,7), (2,8), (3,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AfaHALBFAEcfAAFhAAAAABzPAAINAAAWAAwXAALZAAAiAAddAAOJAADKAAQBAABGAAWVAATDAAAcAAVLAADQAAAEAAYTAABcAAcDAAbLAAAMAAAOAAAYAAvTAAgBAAAoAAoVAAjDAAAcAAlLAADQAAnJAAAgAAAEAAuDAArJAAAgAAtLAAAMAADCAAEUAABIABSJAAzdAADKAA1BAAAeABDZAA4TAAAmAA-DAA7LAAAMAA9VAABqAAA0ABCLABBVAABQAAAYAAC4ABLDABKTABHLAAAMABJVAADAAAA0AABIABRLABQTABPVAAAOAAEUAABIAAEyAByTABhZABWBAACaABcDABZLAAAMABbVAABqAAA0ABgLABfVAABQAAB2AAAEABxdABqVABlBAABGABnDAADiABpLAAEAAAAEABsBAABGABwDABvLAAAMAAA0AAB2AAECAAAkADNZAB2XAAAiACiNACNdACCLAB7VAAB0AB9DAAAGAB_BAABGACBTAAD-AAAYACETAAD-ACGBAABGACIJAABAACMDACLVAABqAAAOAAAEAChJACYLACRVAAB0ACTBAAAQACVDAAAGACXTAAByAAAYACaBAAAQACcTAAByACgDACfVAABqAAEmAACUAABiAC2dAClTAAD-AC1JACuLACpBAABGACrDAACSACtVAAD2AAAYACwBAABGAC0DACzVAABqAAA0AAC4AAAkADMTAC5BAACaADFDADEnAC9pAAACADDJADALAAA8ADCVAABqAAA0AABiAAASADLLADKVADJJAAAOAABiAAEMAACUAAD4AD3dADgNADRJAABAADfTADUBAABGADaDADXVAADiADZLAAAGAABQADeLADdVAADUAAB6AAAEAAAmAD2XADjTAABcADtVADmDAAAcADoBAABGADsJADrLAABWAACcAAAmADvBAABGAD1DAD0JADzLAACSAABQAAAmAAAYAAB-AEbJAEKNAD7BAAAQAEDDAD-LAAAGAECTAEBVAACiAABQAABIAEJTAEILAEHVAAAOAAEUAACUAABIAEaXAEZTAEOBAAAoAEUDAERVAAAcAETLAAESAABQAEYLAEXVAAAOAAEUAACUAABIAAB-AABiAG-NAFHXAEgPAAAWAEiZAAAiAE2JAEtLAEmDAAAGAEoTAAAkAEqBAAAQAEsVAAA0AAAYAEvTAAAkAExBAAAQAE1DAE0VAAAcAABQAACcAFGTAE_LAE6DAAAGAE8BAAAoAE-VAAA0AAB6AFFVAFCDAAAcAFEBAAAoAAAEAABQAAAmAFJPAAAWAGRZAFoTAFVVAFOJAAByAFQBAACaAFSDAABqAFULAAB0AAAEAFXJAAByAFhhAFadAABIAFgLAFdDAAAGAFfBAACaAABOAABWAFnLAFkBAACaAFmDAAAGAABwAABsAGQdAF9hAF0VAFtLAAB0AFvBAABCAFxDAABqAFzJAAB8AAAEAF2JAAB8AF8LAF5DAAAGAF7BAABCAAAYAAAOAGHVAGALAAB0AGCDAABqAGGBAGFJAAAQAACeAACkAGPLAGKDAAAGAGOBAGNJAAAQAACeAAAYAABsAABcAG9hAGodAGVJAAB8AGfLAGeTAGZDAAAGAGbBAABCAGdVAADEAAB6AAAmAGnVAGmTAGjBAABCAGlDAACqAAAEAAAmAABQAG8JAGzLAGsDAAAGAGyTAGvBAAAQAGxVAAAOAABOAABcAG1BAAAQAG7DAG6VAG5TAACiAABcAABQAACuAACoAAAuAJAXAIJPAHCZAAAiAHgJAHNLAHGVAADQAHIDAAAMAHKBAAAeAHMTAAAgAAAYAHPTAAAgAHZdAHShAABiAHYVAHVBAAAeAHXDAAAcAADMAADGAHfVAHcDAAAcAHeBAAAeAAC8AADUAH2LAH1dAHshAHlVAADQAHnBAABCAHpTAAEQAHrDAAAMAAAYAHuVAADQAH0TAHxBAAAoAHzDAAAMAAEYAABEAABAAICVAH5DAAAcAIBBAIAdAH9hAABCAH_TAAAoAABEAABAAAAEAIIhAIHdAIGTAAEQAAAOAABAAADGAI_hAIMZAAAiAImdAIPTAAEQAIdVAISnAAA6AIcJAIVLAADYAIbpAIYBAABCAIaDAAAcAACcAAAKAAAmAIlLAIgBAABCAIkDAIjJAACEAAAmAAAYAABQAI-TAIxVAIqDAAAcAIwJAItBAAAoAIvLAAAOAAC8AABAAI9pAI0BAAAoAI8DAI3nAAA6AI7JAI6LAAESAABQAABAAAEWAAAKAADaAAAIAKSPAJlZAJUJAJFTAAAmAJTdAJIBAAAeAJOLAJLDAAAMAJNVAABQAAAYAJSDAJRVAABqAAA0AAC4AABcAJkTAJjdAJYBAACaAJeVAJbDAABqAJdLAABQAAAEAJiDAJhLAAAMAAA0AAB2AABAAAAkAKRhAJ8dAJpJAABiAJzLAJyTAJtBAABCAJvDAAAMAJxVAAEmAAB2AAAkAJ7VAJ6TAJ3BAABCAJ5DAACqAAAEAAAkAAA0AKQJAKHLAKGTAKBBAAAeAKDDAAAMAKFVAAAOAABOAABcAKPVAKOTAKLBAAAeAKNDAADAAAC8AABcAAA0AABAAAAuALAhAK_ZAKqdAKXTAABIAKhVAKaBAABCAKgJAKdLAADCAKfDAABqAAC4AAAkAKpLAKkBAABCAKoDAKnJAACEAAAkAAAYAAA0AK-TAK1VAKuBAACaAKwDAABqAK0LAKzJAAAOAABAAAC8AK9LAK4BAACaAK8DAK7JAAA8AABAAABOAAA0AABcAAB-AAAIAU_BAPaDAMrVALeLALHPAAAMALPNALKJAAAEALMZAABqALOTAAAYAAAmALRJAAAEALTZAABqALdXALYfALXTAAAYAAAmALchALbdAABCAABAAAAIAAB-ALgZAABqAMIXALjTAAAYAL1PALmNAAAaALudALpfAABOALrhAABCALtJAAAeAABEAL0hALxfAABmALzJAAAeAABAAABIAL_hAL4fAABmAL6dAABCAL-NAL9JAAB2AAAmAADaAMHdAMCfAABOAMGNAMFJAAB2AAAmAAAIAABIAMKTAAAYAMadAMNhAABCAMZfAMUNAMRPAAC2AMTJAABAAAAmAMYPAMXJAAAeAAAkAAB-AAAuAMqfAMjPAMgNAMfhAAAIAABIAMiJAAAeAAAkAMpNAMoJAMnhAAAyAABIAAAmAAB-AABcAOBLAMuPAAAMANYNAMxJAAAEANFhAM8ZAM1XAADkAM3fAAA4AM5dAABCAM7TAACaAABcAM-fAAA4ANAdAABCANEXANDTAAC4AAAmAACoANPZANIXAADkANOdANLfAAC8ANNTAACaAACeAABiANXdANSfAAC8ANWXANVTAAC4AAAmAAAuAABiANaJAAAEANuhANlZANedAABCANkfANhXAAAuANjTAACaAAAkAABAANtXANsTANpfAABgANrdAABCAABAAAAmAAB-AN4ZAN3fANyTAACaAN2XAN1dAACQAABiAAAkAAAIAOAXAN_fAN-TAN9dAABcAABiAAAmAAAIAAB-AOvPAOYNAOFJAAAeAOXTAOIXAACwAOQdAOLZAACaAONfAAC2AOPhAABCAAAuAOWfAOThAAAIAOVZAACaAADCAABWAAAOAOaJAAAeAOuTAOldAOeZAACaAOkXAOhfAABcAOjhAABCAADGAAA0AOtfAOsXAOpZAACaAOrhAABgAADCAAA0AABAAAAOAPZZAPGXAOzTAACaAO9hAO2fAAAuAO4dAABCAO8NAO7JAACIAAAOAADUAPFdAPAfAACQAPENAPDJAACIAAAOAAAIAAEmAPITAACaAPYNAPRdAPQJAPNfAABAAPPhAABCAABsAAAOAPXfAPWJAPVhAAAyAAEmAAAOAABcAAA0AABQAS-NAQrPAP8fAPnXAPgZAAB-APihAAAIAPkTAACwAPmdAAC2AABIAPpJAAAeAPrdAAC2APthAAAIAP1ZAP0VAPxLAABQAPzTAACaAAESAAAcAP7LAP6TAP5VAADWAAAcAABIAADeAQSXAP_ZAAB-AQBTAACwAQLdAQEhAABCAQKVAQHLAAA0AQJJAAAeAAEOAADoAQRVAQOJAAAeAQQLAAA0AACSAADiAQeZAQVTAACaAQddAQYJAAAeAQcLAQbVAABQAAAcAAESAABcAQqhAQhdAABCAQpTAQkJAAAeAQoLAQnVAADWAAAcAACSAABcAAAuARvZARIXAQ1fAQwhAAAuAQyJAACIAQ0dAACQAABiAQ3JAACIARBhAQ6dAABCAQ8TAACaARALAQ_VAAA0AADiAACSARHLARETAACaARGVAAA0AADmAAAqARKTAACaARedARVJAROfAABAARUVARRLAACKARThAABCAAAqAAAcARdLARcVARZfAAD8ARbhAABCAACeAAAcAAESARufARnJARmVARjLAACKARlhAAAyAAEqAAAcARtLARsVARrhAADGAABiAAAcAAESAABcASVXASAfAR5JAR0TAAAkAR2dAABAAR4hAAAyAABIAR_TAR8dAABcAR-hAABgAABiAAAmASMLASDVAAA0ASHdASGhAABCAADoASLJASKTAAAkAADiAAEeASUhASPdAABCASTJASSTAAAkAAEsAACSAAAqASxfASiJASZhAAAyAShLAScdAABAASgTASfVAAAOAAAcAABIAAAsASwLASphASoTASnVAADSAAAcAAAmASvdASuTAStVAADUAAAcAAAmAABiAAAsAS9hAS0dAABCAS8JAS7LAS6TAS5VAAAOAAAcAABcAAAsAACoAAAuAToPATBJAAAeATnLATUTATFVAADWATHZAACaATTXATOfATLdAABcATNhAABgAACyATSdATRhAABCAADoAABAAAAcATmVATlXATefATZZAABQATbdAAD0ATdhAABsAABIATkdAThZAABQATjhAABCAABEAABAAAAkAACiAAAGAUYZAUBhAT4XATtfAAAuATvdAABCATxTAACaAT3JAT2LAT1VAACKAADiAAAGAABAAT6TAACaAUAVAT_JAT-LAACKAAAGAAAkAAAcAUXfAUOXAUFdAACQAUHTAACaAUNVAUMJAULLAACKAAAGAABiAAC-AUQTAACaAUWLAUVJAUUVAACKAAAcAAAkAAAGAAAIAU-XAUxfAUmTAUdhAABgAUlVAUgdAABcAUkJAUjLAAAOAAAGAABiAABeAUwVAUvJAUuLAUrdAABWAUthAABkAABIAAAGAAAmAABeAU9hAU0dAABCAU8VAU7JAU6TAU5LAAAOAAAGAADaAABAAABeAAAIAAB-AapDAYwNAXFXAV6fAVNhAVGLAAA4AVIPAAAIAVKVAABmAVMZAAAuAABQAVfPAVQVAAAaAVSZAAB-AVULAAAMAVadAVXTAABcAVZJAABAAAAOAVeJAVdTAAAkAABIAADCAVvZAViLAADkAVkVAABqAVqdAVnTAABcAVpJAABAAAAOAVuJAVtTAAAkAAEmAABiAV1dAVyTAABcAV0JAABAAAAmAV5JAV4TAAAkAABIAABiAWSPAV9ZAAB-AWJhAWIdAWBVAAAaAWDLAAAMAWFTAAD4AWHJAABiAAAOAABGAWRTAWMVAAAaAWOJAAAkAWQLAAAMAAEkAADqAWsJAWdLAWWZAADkAWYTAAAkAWchAWbdAACEAABGAADqAWfTAAAkAWnhAWmdAWjVAAE2AWlZAAECAABQAABGAWrVAWqZAABqAADqAAEEAXEhAW3ZAWwLAADkAWyVAABqAW2dAW1TAABIAAAOAABGAW9LAW8dAW7TAAEiAAAmAABGAXDVAXCdAXBTAACqAAAmAABGAABQAABuAYBfAXaLAXJhAAA4AXTZAXSTAXNPAAAMAXPdAAEIAXRJAAA8AABiAAAoAXZdAXWPAAAMAXYJAABAAACCAAA-AXsPAXrTAXehAAAIAXkdAXhJAABAAXjVAADgAABoAXqZAXnJAAAmAXpVAABqAABoAAA-AAAoAX8JAXvdAABAAX7TAX2ZAXzVAABqAX1hAABEAAEKAX6hAX5VAAEoAABQAAA-AAAoAYAZAX_VAABqAABoAACCAYXZAYWTAYLPAYGJAAAmAYILAAAMAYKVAABqAABoAYVdAYOhAABIAYUJAYRLAAA8AYTVAABqAABsAABuAABGAAAoAYvhAYkPAYjdAYcLAAAMAYiTAYfJAABiAYhVAACqAABoAAAoAABGAYuJAYtdAYoLAACEAYsVAYrTAACqAAAoAABQAABGAACCAAAuAZcPAZbJAZIVAY1TAADAAY_dAY-XAY5fAAEwAY7hAABiAY9ZAABqAADqAAAoAZHXAZGfAZDZAABqAZFhAABmAABIAABGAAAoAZKLAAAMAZaTAZNZAAAmAZZXAZUfAZRdAABcAZThAACeAAEcAZYdAZXhAABiAADGAABGAAA0AACgAAAQAaOhAZ3ZAZsXAZhfAAAuAZrdAZqJAZlVAABqAZnLAACEAZpTAABIAACgAAAQAABGAZ2TAZvdAABIAZ1JAZyLAAA8AZ0VAABqAAA0AAAQAAAoAaNXAaCfAZ7VAABmAaBTAaAJAZ_LAAEaAABQAAAQAACYAaMJAaLdAaGLAACEAaKVAaJTAACqAACYAABQAABGAAAQAAB-AaofAadXAacdAaTTAABcAabZAaWVAABqAaaJAaZLAADuAACgAAAQAACYAACWAanZAamTAalJAaiLAAA8AakVAABqAAA0AAAQAAAoAAB-AAAIAeBXAccNAbpfAbEPAavZAAB-AaxhAAAIAa7dAa0TAABcAa6VAa3LAAA0Aa5JAABAAAAEAAAYAbDVAa-LAAA0AbCTAbBJAAAkAAAEAABIAAEUAbaZAbHhAAAuAbRdAbKTAABcAbQVAbNLAAA0AbPJAABAAAAEAAAYAbZLAbUVAAA0AbYTAbXJAAAkAABiAAAYAACUAbkJAbdTAAAkAbfdAABAAbjLAbiVAAA0AAAYAACcAboLAbnVAAA0AAB6AAAEAcBPAbsZAAB-AcAdAb3hAbwTAAD4AbyJAABiAb2LAb1VAAA0AAAYAAAEAb_TAb6JAAAkAb-LAb9VAAA0AADoAAAEAADqAABGAcPJAcETAAAkAcOdAcNVAcILAAA0AcMZAcLhAAECAAAqAACcAAAYAABGAcbLAcSVAAA0AcaZAcZhAcYdAcXTAABIAAAYAABGAABuAAB6AAAEAdUfAczZAcyJAchhAAAuAcpPAckTAAAmAcoVAcnLAABQAAAGAAAYAcxdAcsTAABcAcwLAcvVAABWAAAYAAAGAACWAAAQAdJPAdILAc_VAc-JAc5dAABWAc7TAAAOAc9hAABsAABIAAAQAdHTAdCdAABcAdGJAdFhAACeAAEUAAAQAAAYAAAGAdTTAdMdAABcAdSVAdRJAdQLAAAOAAAGAAAQAABeAACYAdqPAdpJAdodAdnLAdgTAdbZAAAmAddVAAAOAdfhAABiAADoAdmVAdjZAABQAdlhAABiAADqAAAYAAAGAABGAAAQAeAhAd_dAd2ZAd1JAdwTAABIAd0LAdzVAADCAAAYAAAGAAAQAd-JAd9LAd8TAd7VAAAOAABeAACYAAAGAAAQAABGAAAIAfZVAeqLAeXZAeWTAeHJAAAOAeVNAeKPAABQAeQfAeNdAADUAePhAADGAABiAeUdAeThAABIAABuAABGAAAQAAAoAepTAeaJAAAOAeoPAenNAeifAefhAAAIAehdAADUAAA-AemhAeldAAEmAABGAAAuAAAQAACCAAAoAfYNAfFPAe4fAe3JAewhAAAIAeydAABAAe2ZAe1TAAAmAAAoAAA-AAAEAfEdAfDTAe-ZAe9JAAAmAAAEAfChAfBJAABiAAAEAAAuAAAoAABGAfXZAfWJAfPdAfOTAfLfAABAAfNhAABIAAAqAAAoAfVTAfUfAfThAABEAACUAABGAAAoAAAEAAAsAAAGAAAcAz0FAp3BAkODAg3XAfgVAAAcAgQLAfjNAAAGAf3PAfmZAAAsAfoJAAAEAfwdAfrTAAAoAftfAABGAfvhAACUAABEAfyTAAAoAf2fAf1hAAAqAABIAABAAgFfAf6dAABGAf8TAAAoAgCZAf_hAAAuAgBJAAAEAABiAgEJAAAEAAAmAgHJAAAEAgPhAgOdAgLZAAA-AgNTAAAoAAAmAABAAAAIAgkZAgTTAAAoAgjJAgWPAACCAgYNAAAQAgefAgbhAAAuAgddAABGAAEmAgihAghdAAA-AADUAAAIAAAOAgmTAAAoAg2JAgpNAAAQAg1PAgwfAgtdAABGAgvhAABuAABIAg0dAgzhAABiAADGAADUAABQAAAOAidNAhmfAhRPAg8hAAAIAg-dAABGAhIZAhBJAAAQAhDLAAAGAhFTAACYAhHVAABeAAAOAhKJAAAQAhQTAhNLAAAGAhPVAAAYAADCAABIAhTJAAAQAhVdAABGAhXLAAAGAhfTAhaVAAAYAheZAhdhAADqAABiAABQAhlZAhkVAhjhAADoAABiAAAOAAAmAiIZAhzPAhqTAACYAhydAhtVAABeAhvJAAAQAhxLAAAGAAAOAABcAh1LAAAGAh_VAh4TAAAYAh-dAh7JAAAQAh9hAAEUAACeAABcAiBJAAAQAiHdAiGTAiFhAABIAABsAAAOAABWAiKJAAAQAichAiVPAiOdAACWAiUTAiRLAAAGAiTVAAAYAABWAABcAibTAiYVAAAYAiaLAAAGAABQAAAmAAAuAjRfAi6PAitJAiiLAAAEAisVAilZAAB6AinhAABuAipdAABGAirTAAAYAABIAAA0Ai5TAiwdAABGAiyVAAAYAi4LAi1ZAACcAi3hAAAqAAECAAA0AAAkAjQZAi9dAABGAjHhAjATAADqAjGJAjDLAAAEAjFVAADoAAA0AAAkAjPTAjOJAjLLAAAEAjNVAAAYAAA0AABiAAD4AAB-Aj3PAjiZAjZJAjWLAAAEAjYVAAB6AAA0AjhTAjgdAjdLAACcAjfVAAAYAAA0AABAAAAkAj2hAjtdAjmLAACUAjsVAjpTAAAYAjrJAABiAAAkAAA0Aj1TAjwVAAAYAj0LAjzJAAAEAABAAAA0AABcAAAuAkNZAkMhAkDdAj8VAAEUAkCLAj_TAABIAkBJAAAEAAAkAAA0AkLTAkGVAAAYAkKLAkJJAAAEAABAAAA0AABcAAAIAAB-AmINAldPAkshAkTfAAAIAkfXAkWZAAB-AkYTAAAoAkaJAAAQAkeLAkdVAAA0AABqAAA8AkhdAACWAkrTAkkZAACYAkqVAknJAAAQAkpLAACgAADuAABqAABcAlEZAkvXAAB-Ak7fAkyJAAAQAk0dAABGAk6LAk3VAABQAk5TAACYAACqAACEAlDVAk-TAACYAlAJAAAQAlCLAABQAAEaAABmAlQXAlHTAAAoAlPdAlKJAAAQAlOLAlNVAAA0AABqAAA8AABIAlcfAlTdAABGAlVJAAAQAlbVAlaLAlZTAACgAABIAACEAABqAAAuAlfJAAAQAlzVAlyLAljTAACgAlxZAlmXAAA0AlsfAlpdAABGAlrhAADGAABiAlwdAlvhAAEcAACeAABcAAAmAAAMAmHTAl-dAl3XAAAoAl5fAABGAl9ZAl8hAABIAABmAABqAmAXAAAoAmGfAmFhAmEZAADqAABqAABiAAEwAADAAn0XAm5fAmkZAmNhAAAuAmZPAmQJAACCAmSdAABGAmYLAmVVAABQAmXTAAAoAACqAACEAmbdAABGAmjLAmeTAAAoAmiJAmhVAABoAACqAABiAAAMAmmTAAAoAmyPAmpdAABGAmxhAmsJAABuAmwLAmvVAABsAABqAAA8AABIAm4JAm3LAm2VAABoAABqAAAMAAAmAnhLAnQPAnBJAm-ZAACCAnAVAABoAABqAnPdAnETAAAoAnKZAnHhAAA-AnJVAABQAAEoAnOVAnNhAAEKAABEAABqAABAAnSTAAAoAnghAnbdAnWZAAA-AnaJAnZVAABoAABqAAAmAnfJAneVAABoAADgAABAAAAIAnzhAnqZAnldAAA-AnpPAnoJAACCAABAAAAMAnsTAAAoAnyPAnxdAnwJAABiAAA8AAEIAAAMAAA4ApAfAopPAoQJAn5hAABuAoHZAoCLAn9VAABQAn_dAABGAoBTAAAmAACqAoEdAABGAoGTAAAmAAEiAoPLAoOVAoLdAABGAoNTAAAOAABIAABqAADkAogLAofTAoYhAoVVAAEEAoXZAADqAABqAoadAABGAoeVAodZAABQAAECAAE2AAAkAooZAonTAokhAADqAomdAABGAACEAAAkAADkAo_ZAo0hAotTAADqAozVAoyJAoxLAAEkAAAMAAAkAAAaAo2dAABGAo-VAo9LAo8TAo7JAAAOAABiAAD4AAAMAAAaAAB-ApuhApdPApOZApJdApGJAABiApITAABIAAAkApNTApMJAAAmAABAAABcApcLApbVApWdApTJAABiApVTAAEmAAAkApaTApZJAAAOAABAAABcAABqAADkAptVApsZAprLApmdApjJAADCAplTAABIAAAkApqTAppJAAAOAABAAABcAAAMAAB-AAAaAp2LAp1PAp0VApzZAABQAAAuAABmAAAIAAA4AvdDAr6NArRPAqiZAp9XAAB-AqLfAqAhAAAIAqKdAqDVAABeAqFJAABAAqHTAADaAqJLAAAGAAAOAABCAqXTAqOVAABeAqQJAAAmAqSLAAAGAqWdAqVhAABIAABkAABWAqhhAqaVAABeAqgdAqdJAABiAqfLAAAGAAAOAABcAABgAq6hAqlfAAAIAqvXAquTAqpLAAAGAqrJAAAkAqtVAAAcAACKAACaAq5dAq4TAqzVAAC-Aq1JAABiAq3LAAAGAACKAACaAACQArEXArDTAq-VAAAcArAJAAAkArCLAAAGAACKAACaArQfArPdArOTArJJAABAArLLAAAGArNVAADiAACKAACaAABCAAAuAr5JArULAAAGAroTArXVAACiArZXAAAkArhfArcdAABAArgZArfhAABEAABCAABQArnZArmdArlhAABIAABsAAD0AABQAr4VAr3ZArsXAAAcAryfArvdAABAArxhAADoAABCAr2dAr1hAACyAABgAABcAACaAADWAAAeAuOPAtLZAsmXAsLfAsAhAAAuAsKdAsDJAACoAsFLAAAsAsHTAABcAsJVAAAcAAAOAABCAsbJAsOLAAAsAsWhAsRdAABiAsTTAAAmAsVVAAAcAADUAsYTAAAmAsaVAAAcAADSAslhAseLAAAsAskdAshTAABIAsjVAAAcAAAOAABAAAAyAs8fAsxLAsqhAAAqAswdAstJAACSAsvTAAEsAAAkAABCAs7VAs4dAs1JAAEeAs3TAADiAAAkAs6hAADoAABCAAA0AtEJAs_TAAAmAtDdAtChAABiAABgAABcAtKTAtJdAtIhAABIAAAyAABAAAAkAtzXAtyTAtfdAtQfAABcAtYJAtTLAAESAtVVAAAcAtXhAABiAADGAtaVAAAcAteLAtdhAAEqAAAyAACKAtpJAtiLAAESAtkVAAAcAtofAtnhAACeAABCAAD8AtxfAtsVAAAcAtwLAtvhAAAqAABCAACKAABAAACaAuHfAuGJAt9hAt4LAAAqAt8TAt7VAADmAAA0AACaAuFdAuETAuBLAACSAuDVAADiAAA0AACaAABCAACIAuNhAuMJAuLdAABiAACQAACIAAAuAu-fAupXAueZAuThAAAuAuddAuWTAABcAucJAuZLAACSAubVAAAcAADWAAAeAABCAuoTAuhdAABcAunJAukLAAESAumVAAAcAABQAAAeAACaAu9ZAu8TAuzdAuuVAADiAuyJAuxLAACSAAA0AAAeAu7hAu2VAADoAu6LAu5JAAEOAAAeAAA0AABCAACwAAB-AvUXAvTJAvSdAvRhAvKZAvFLAADeAvHTAABIAvJVAAAcAADWAvMVAAAcAvQLAvPTAAESAACaAABQAAAIAAC2AAAeAvcZAvbhAvaTAvZdAABIAAC2AACwAAAIAAB-AyNVAw4LAwLPAviZAABQAv2XAv1TAvmNAAA0AvudAvpfAABcAvrJAAAOAvthAAEmAAAyAvwJAAAOAv0fAvzhAABsAABCAABAAACaAwKTAwBhAv6dAAEmAwAfAv9NAAAIAv_JAAAOAACIAACQAwJfAwIdAwFNAADUAwHJAAAOAACIAABCAAAuAACaAwjNAwiJAwPTAAAOAwZdAwSfAABAAwUXAAA0AwYZAwXhAADCAABgAACaAwhZAwcXAAA0AwgfAwfhAADGAABCAABcAACaAAAeAw3JAwmTAAAOAw2XAwvdAwqfAABWAwuhAwtZAADCAACaAAAIAw1ZAw0fAwzhAAAuAABCAAC2AACaAACwAAAeAyMPAxjNAxiJAxPhAxGZAw_XAAB-AxBfAAAIAxDTAAAmAxFdAABiAABcAxIfAAAIAxOTAxLXAAAkAxNdAABiAACQAACaAxZZAxSXAAB-AxUTAAAmAxYfAxXdAABAAABCAABgAxhdAxcfAABAAxgXAxfTAAAkAACaAAAuAABCAAAEAyLJAx4hAxvZAxodAABiAxufAxrXAAAuAxtTAAAmAAC4AAC8Ax3XAxydAABiAx2fAx1TAACeAACaAAC8AADkAyCZAyBfAyAdAx9XAACoAx_TAAAmAAC4AABCAAA4AyKXAyJfAyIdAyHTAABcAACaAABCAAA4AADkAAAEAAAMAzbLAzaZAyzXAyyTAyjdAyUfAABcAycPAyXNAAB-AyZJAAAmAybhAABIAAAyAygNAyfJAAAkAAAeAyihAABIAAAIAyxhAymfAAAuAysNAypPAAB-AyrJAAAkAAAeAywPAyvJAAAmAABAAAC2AABCAAAYAzZTAzIPAy_hAy4dAABIAy-fAy7NAAAIAy9JAAAmAAB2AABOAzHfAzGdAzDNAADaAzFJAAAmAAB2AABCAABmAzYNAzRdAzMhAABIAzQfAzPJAABAAAAeAABmAzXfAzWhAzVJAABEAAAeAABCAABOAAAaAAAYAABqAzzPAzsNAzrJAzqZAzhXAAB-AznfAzkhAAAIAzmdAABAAABCAzpTAAAmAAAYAABqAAAEAzyJAzxZAzwTAAAmAAAYAABqAAAEAAAMA6afA35NA14XA0nPAz6hAAAIAz8ZAAB-A0SdAz_TAABcA0JVA0CLAAA0A0IBA0FDAABOA0HJAABAAAA8AACaA0RBA0QDA0NLAAC8A0PJAABAAAAOAABqAACaA0mTA0dVA0WLAAA0A0cBA0ZDAAAYA0bJAAAkAACEAABCA0lBA0gJAAAkA0kLA0jDAAC4AABqAADCAABCAABIA1VZA0qhAAAuA1AdA0tJAABAA03LA0wVAAA0A0yTAABcA02BA01DAAC8AADAAAAeA05TAABcA0_BA0-DA09VAABOAAAOAAAMAAAeA1UJA1LLA1EVAAA0A1GTAAAkA1KBA1JDAAAEAACqAABCA1NTAAAkA1TBA1SDA1RVAAB2AAEmAAAMAABCAABiA1nJA1YTAAAkA1adAABAA1mBA1hVA1eDAAB2A1gLAAA0AAAMA1lDA1kLAAAEAABQAABqAACaA13TA1qdAABcA12BA1xLA1uDAAC4A1wVAAA0AABqA11DA10VAAAYAABQAAAMAAAeAAAmA2wPA17hAAAIA2vZA2WdA1_TAADaA2NVA2CpAAAKA2MBA2FDAAEWA2LnA2IJAABAA2KLAABQAAESAAA6AAAoA2VDA2QJAABAA2UBA2TLAAC8AAAOAAAoAAAcA2uTA2hVA2aLAABQA2gBA2dDAAAYA2fJAAAmAACEAABCA2tnA2kJAAAmA2sLA2npAAAKA2rBA2qDAACcAAAcAABCAADYAAA6AAEQAAAiA34ZA3bJA3GLA27VA22hAADGA24dAABAA26TAAAOAAEQA3FDA2-BAAAEA3AdAABAA3EhA3DTAABEAAAoAABCAAAcA3IdAABAA3ShA3RVA3MTAABEA3QBA3PDAAEYAAAMAAAoAADQA3aVA3ZBA3YTA3XDAAAYAAAMAAEQAABCAADQA3vLA3uTA3ldA3gVAADUA3kDA3jBAAC8AAAeAAAcA3thA3oVAADGA3sBA3rDAADMAAAcAAAeAABiAAAgA33VA32DA31BA30TAAAYAAAgAAAeAAAMAADQAAAiA5xXA5wPA4pZA3-hAAAuA4UdA4BJAACoA4LLA4KBA4FDAACuA4HVAABQA4JTAABcAACiAAAQA4TDA4OTAABcA4SBA4RVAABOAAAOAAAQAAAGA4oJA4fLA4YVAABQA4aTAAAmA4eBA4dDAAAEAACqAABCA4hTAAAmA4nDA4mBA4lVAAB6AADEAABCAAAGAAB8A5TTA4sdAABcA5AhA43VA4wLAABsA42DA4zBAAAYA41JAACeAAAQAAAGA4_LA4-DA47BAACkA49JAACeAAAQAABqAAB0A5KVA5JJA5ELAAAOA5IDA5HBAAAYAABCAAAGAAB8A5SLA5RBA5QDA5PJAAAEAAB8AABqAABCAAB0A5nVA5mJA5dhA5YLAABsA5cBA5bDAABwAAAGAACaA5ldA5gLAABWA5kDA5jBAABOAACaAAAGAABIAAByA5vJA5uBA5tDA5sLAAAEAAB0AABqAACaAAByAAAWA6ZPA6YZA6FJA52TAAAmA5-LA55VAABQA59DA58BAAAEAAAoAAAcA6EDA6DBA6CVAAB6AAA0AAAoAAAGA6PLA6OTA6NBA6KDAACcA6MVAABQAAAcAAAQAAAkA6XDA6WTA6VBA6UVAAAYAAA0AAAQAAAkAAAGAAAiAAAWA-yhA9FPA7sZA7DdA6gJAABiA6yNA6jXAAB-A6lTAABIA6xBA6sDA6pLAACUA6rVAAEUAAAOA6wVA6vLAABQAAESAAAcAAAoA7CBA67DA62TAABIA64LAACUA66VAAEUAAAOA7BLA6-TAABIA7AVAABQAACiAAAGAAAQA7bNA7GXAAB-A7aTA7RVA7QBA7LDAAAYA7NJAAAmA7PLAABQAACSAABGA7ZDA7YBA7VJAAAmA7XLAACcAABWAABGAAAcAABcA7rJA7eTAAAmA7qBA7lDA7iLAAAEA7kVAAB6AADUA7pVA7oLAABQAAAGAADiAABGAABAA9EXA8ZNA8GdA7xTAAD4A8FBA76DA71LAACUA73VAAEMA75JAABiAAAOA78nAAASA8EpA7_JAABiA8DLA8CVAAA0AABqAAA8AAACAACaA8YTA8JJAAAkA8RLA8QBA8NDAAC4A8PVAAA0AABqAABGA8XBA8WDA8VVAAAYAAD2AACSAABGAAD-A8vdA8cJAABiA8mLA8lBA8kTA8hDAACUA8jVAAEmAABqAAByAAAQA8uVA8tBA8sDA8rTAAAYAAByAAAGAAAQAAB0A87LA86TA85BA84JA81DAAAEA83VAAAOAABqAABAAABGAAD-A9DVA9CDA9BBA9ATAAAYAAD-AABGAAAGAAB0AAAiA-xNA-KXA9pJA9KTAAAkA9cZA9NdAAECA9VVA9UBA9RDAAB2A9TLAAA0AAAMAABGA9bBA9aDA9ZLAAAEAAEAAADiAABGA9oBA9jDA9gLAAAEA9iVAAB2AABQA9nLA9mVAAA0AABqAAAMAACaA-JdA-IBA97ZA90DA9vLAAEyA9xTAABIA9zVAAEUAAAOA92TAABIA96LA95VAAA0AADAAAAMA-HTA-CDA9_LAAC4A-BVAAAYAABQA-GLA-FVAAA0AABqAAAMAAAmAAAeAADKA-wZA-fdA-OTAABIA-eBA-XVA-SDAAEUA-WJA-VLAADCAAAMAAAgA-dDA-cLA-bJAAAEAAAgAADQAAAcAAAoA-vJA-uBA-pVA-oTA-lDAAAYA-nLAAAOAAAMAABcA-tDA-sLAAAEAADQAAAcAABGAADKAAAiAAAWAAAA"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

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

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0255
