module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedDonor09MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 7, 15, 15, 15, 63, 63]

def facets : List Nat := [65, 66, 68, 72, 129, 130, 132, 136, 273, 274, 276, 289, 290, 292, 296, 529, 530, 532, 545, 546, 548, 552]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[17, 34, 36, 258, 260, 272, 514, 516, 528], [18, 34, 258, 514], [33, 34, 36, 264, 288, 520, 544], [65], [66], [68]]

def witnesses000 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨771, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1542, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨19724, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33797, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨52236, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33328, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6147, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨18441, ⟨[(5,0), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨19210, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20490, ⟨[(5,1), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6192, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1360, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨7760, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1632, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨51, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨540682, ⟨[(5,1), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨51722, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨26122, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨12549, ⟨[(5,1), (5,2), (6,0), (6,2), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33872, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526339, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨527952, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨10320, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1052163, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1619, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨4400, ⟨[(7,0), (7,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1285, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19904, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨170, ⟨[(6,1), (6,3), (7,1), (7,3)], [66]⟩⟩,
  .edge ⟨131333, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨5126, ⟨[(6,1), (6,2), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨10245, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1050629, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨18629, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨922, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66656, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨40032, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨560224, ⟨[(4,0), (4,2), (5,0), (5,1), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨52416, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨12384, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨532576, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨24768, ⟨[(5,2), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨8966, ⟨[(4,0), (4,1), (6,1), (6,2), (8,0), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8502, ⟨[(6,1), (6,2), (7,0), (7,1), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨1486080, ⟨[(8,4,0), (8,4,2), (8,5,0), (8,5,2), (9,4,0), (9,4,2), (9,5,0), (9,5,2)], [273]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨131590, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨266394, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1052678, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨33434, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨12294, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨6298, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨10396, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨153, ⟨[(6,0), (6,3), (7,0), (7,3)], [65]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨33283, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2563, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨24588, ⟨[(5,2), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1064972, ⟨[(5,2), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨278586, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨2100672, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2228236, ⟨[(6,2), (6,3), (9,2), (9,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2129978, ⟨[(6,1), (6,3), (7,0), (7,1), (9,0), (9,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨10758, ⟨[(5,0), (5,2), (6,1), (6,2), (8,0), (8,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨18490, ⟨[(5,0), (5,3), (6,1), (6,3), (7,0), (7,1)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨10294, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4355, ⟨[(6,0), (6,1), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨25354, ⟨[(4,0), (4,1), (5,2), (5,3), (6,1), (6,3), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526384, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨85, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨267856, ⟨[(4,1), (4,2), (5,0), (5,1), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨22208, ⟨[(4,1), (4,2), (5,1), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨270416, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨891648, ⟨[(8,4,0), (8,4,1), (8,5,0), (8,5,1), (9,4,0), (9,4,1), (9,5,0), (9,5,1)], [273]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨2102976, ⟨[(4,1), (4,2), (5,1), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨1783296, ⟨[(8,4,1), (8,4,2), (8,5,1), (8,5,2), (9,4,1), (9,4,2), (9,5,1), (9,5,2)], [274]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨84234, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65795, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨204, ⟨[(6,2), (6,3), (7,2), (7,3)], [68]⟩⟩,
  .edge ⟨18595, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨2099363, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨22028, ⟨[(4,1), (4,2), (5,1), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨22105, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,3), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨540832, ⟨[(5,1), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨84384, ⟨[(4,0), (4,1), (5,0), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1065126, ⟨[(5,2), (5,3), (6,1), (6,2), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨149926, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,2), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨24742, ⟨[(5,2), (5,3), (6,1), (6,2), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨542297, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,3), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨24665, ⟨[(5,2), (5,3), (6,0), (6,3), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20640, ⟨[(5,1), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65840, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨131382, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050678, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19360, ⟨[(4,0), (4,1), (5,0), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2359305, ⟨[(5,0), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨33993, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨270537, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2099344, ⟨[(5,0), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨58377, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨18576, ⟨[(5,0), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨20588, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨540780, ⟨[(5,1), (5,3), (6,2), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1310725, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨278725, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨270341, ⟨[(5,0), (5,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33891, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨270435, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨816, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66643, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨12371, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨532563, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2101258, ⟨[(5,1), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66762, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨12490, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨937, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨2621450, ⟨[(5,1), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨532682, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨91146, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨312426, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨24682, ⟨[(5,2), (5,3), (6,1), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨196614, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨98352, ⟨[(4,0), (4,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨163894, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨102, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨1436, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1708, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨2106890, ⟨[(4,1), (4,2), (5,2), (5,3), (6,1), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1738, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1334, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19878, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,2), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨21392, ⟨[(4,0), (4,1), (5,1), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨278672, ⟨[(5,0), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨53904, ⟨[(4,0), (4,1), (5,1), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨25865, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨266243, ⟨[(5,0), (5,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20627, ⟨[(5,1), (5,3), (6,0), (6,1), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33846, ⟨[(4,0), (4,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨66566, ⟨[(4,1), (4,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨279606, ⟨[(5,0), (5,3), (6,1), (6,2), (7,0), (7,1), (8,2), (8,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1065066, ⟨[(5,2), (5,3), (6,1), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨163939, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨196704, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨98307, ⟨[(4,0), (4,1), (6,0), (6,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131680, ⟨[(4,1), (4,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨278691, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨1065152, ⟨[(5,2), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1310774, ⟨[(5,0), (5,2), (6,1), (6,2), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨786480, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266288, ⟨[(5,0), (5,1), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨3077, ⟨[(6,0), (6,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19468, ⟨[(5,0), (5,3), (6,2), (6,3), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨3171, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨7264, ⟨[(5,0), (5,1), (7,1), (7,2), (8,0), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨152213, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,2), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨24725, ⟨[(5,2), (5,3), (6,0), (6,2), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨19818, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19622, ⟨[(5,0), (5,3), (6,1), (6,2), (7,1), (7,3), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨3126, ⟨[(6,1), (6,2), (7,0), (7,1), (8,0), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨7596, ⟨[(4,0), (4,2), (5,0), (5,1), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨65961, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526505, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6313, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1379, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨2106633, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨1481, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131484, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050780, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33948, ⟨[(4,0), (4,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨7836, ⟨[(4,1), (4,2), (5,0), (5,1), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨267932, ⟨[(4,1), (4,2), (5,0), (5,1), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131756, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1052844, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131637, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1052725, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨5173, ⟨[(6,0), (6,2), (7,0), (7,1), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1065109, ⟨[(5,2), (5,3), (6,0), (6,2), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨21653, ⟨[(5,1), (5,3), (6,0), (6,2), (7,0), (7,3), (8,1), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨196661, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨163845, ⟨[(4,0), (4,2), (6,0), (6,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨66613, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1589, ⟨[(4,1), (4,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨540729, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨278537, ⟨[(5,0), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨20537, ⟨[(5,1), (5,3), (6,0), (6,3), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1052768, ⟨[(5,1), (5,2), (7,1), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨196691, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨163920, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1065049, ⟨[(5,2), (5,3), (6,0), (6,3), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨540819, ⟨[(5,1), (5,3), (6,0), (6,1), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131667, ⟨[(4,1), (4,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131408, ⟨[(4,0), (4,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1572947, ⟨[(5,1), (5,2), (6,0), (6,1), (7,0), (7,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1310800, ⟨[(5,0), (5,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨58512, ⟨[(4,0), (4,2), (5,2), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨91283, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,1), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨26259, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,1), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨26000, ⟨[(4,0), (4,2), (5,2), (5,3), (7,0), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨2105356, ⟨[(5,2), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨12460, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨149952, ⟨[(4,0), (4,2), (5,0), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨131529, ⟨[(4,0), (4,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050825, ⟨[(5,0), (5,2), (6,0), (6,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨532486, ⟨[(5,1), (5,2), (6,1), (6,2)], [18, 34, 258, 514]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨131427, ⟨[(4,0), (4,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98405, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33381, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65893, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨869, ⟨[(4,0), (4,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨2661, ⟨[(6,0), (6,2), (7,1), (7,2), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526437, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨1050723, ⟨[(5,0), (5,2), (6,0), (6,1), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨19398, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,2), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨91193, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,3), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨854, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨51910, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,2), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20678, ⟨[(5,1), (5,3), (6,1), (6,2), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33366, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨6230, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨91296, ⟨[(4,1), (4,2), (5,2), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨26272, ⟨[(4,1), (4,2), (5,2), (5,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨18524, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨58531, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,1), (7,1), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨26019, ⟨[(4,0), (4,2), (5,2), (5,3), (6,0), (6,1), (7,1), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨26169, ⟨[(4,1), (4,2), (5,2), (5,3), (6,0), (6,3), (7,0), (7,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨25509, ⟨[(4,0), (4,1), (5,2), (5,3), (6,0), (6,2), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨8757, ⟨[(6,0), (6,2), (7,0), (7,1), (8,1), (8,2)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨66732, ⟨[(4,1), (4,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨532652, ⟨[(5,1), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨532533, ⟨[(5,1), (5,2), (6,0), (6,2), (7,0), (7,1)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨131786, ⟨[(4,1), (4,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨1052874, ⟨[(5,1), (5,2), (6,1), (6,3), (7,2), (7,3)], [18, 34, 258, 514]⟩⟩,
  .edge ⟨152256, ⟨[(4,1), (4,2), (5,1), (5,3), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266326, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨11945, ⟨[(4,1), (4,2), (5,0), (5,2), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨11180, ⟨[(4,0), (4,1), (5,0), (5,2), (6,2), (6,3), (7,1), (7,3)], [18, 34, 258, 514]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨84332, ⟨[(4,0), (4,1), (5,0), (5,3), (6,2), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨149772, ⟨[(4,0), (4,2), (5,0), (5,3), (6,2), (6,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨19308, ⟨[(4,0), (4,1), (5,0), (5,3), (6,2), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20745, ⟨[(5,1), (5,3), (6,0), (6,3), (8,0), (8,1)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨6245, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨21516, ⟨[(5,1), (5,3), (6,2), (6,3), (8,1), (8,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨53769, ⟨[(4,0), (4,1), (5,1), (5,3), (6,0), (6,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨278620, ⟨[(5,0), (5,3), (6,2), (6,3), (7,0), (7,2)], [33, 34, 36, 264, 288, 520, 544]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨53852, ⟨[(4,0), (4,1), (5,1), (5,3), (6,2), (6,3), (7,0), (7,2)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨21340, ⟨[(4,0), (4,1), (5,1), (5,3), (6,2), (6,3), (7,0), (7,2)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨152153, ⟨[(4,1), (4,2), (5,1), (5,3), (6,0), (6,3), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨149866, ⟨[(4,0), (4,2), (5,0), (5,3), (6,1), (6,3), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨13737, ⟨[(4,0), (4,2), (5,1), (5,2), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨4453, ⟨[(6,0), (6,2), (7,1), (7,2), (8,0), (8,1)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨20933, ⟨[(5,1), (5,3), (6,0), (6,2), (7,2), (7,3), (8,0), (8,1)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨65946, ⟨[(4,0), (4,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨526490, ⟨[(5,0), (5,1), (6,1), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨65878, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨98390, ⟨[(4,0), (4,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨526422, ⟨[(5,0), (5,1), (6,1), (6,2), (7,0), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨540870, ⟨[(5,1), (5,3), (6,1), (6,2), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨266409, ⟨[(5,0), (5,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨84422, ⟨[(4,0), (4,1), (5,0), (5,3), (6,1), (6,2), (7,2), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨33449, ⟨[(4,0), (4,1), (6,0), (6,3), (7,1), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨266341, ⟨[(5,0), (5,1), (6,0), (6,2), (7,1), (7,2)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩,
  .edge ⟨53957, ⟨[(4,0), (4,1), (5,1), (5,3), (6,0), (6,2), (7,2), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨2099397, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨25914, ⟨[(4,0), (4,2), (5,2), (5,3), (6,1), (6,3), (7,0), (7,1)], [33, 34, 36, 264, 288, 520, 544]⟩⟩,
  .edge ⟨270492, ⟨[(5,0), (5,2), (6,2), (6,3), (7,0), (7,3)], [17, 34, 36, 258, 260, 272, 514, 516, 528]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "A4WFAW5BAFgDACFLAAGJAAAcAAINAAD0ABAXAAldAAMHAAAOAAOVAAEoAAQPAACaAAkRAATTAAAAAAVZAAAMAAjlAAYbAAA-AAajAAA6AAifAAdhAACWAAfpAABAAAhnAAAoAACSAAAmAACIAAAWAAnVAAEoAApbAAA-AA_PAAsHAAA4AA-RAAvTAAAAAAxZAAAMAA9lAA0jAAA6AA8fAA3hAACWAA5pAABAAA7nAAAoAACSAAAmAACIAAAWAABSABiPABDHAAA4ABZVABYbABHRAAA0ABJdAACqABLZAAA8ABNfAAAGABXjABQTAAACABShAADuABUlAADOABWnAAGSAACOAAFyAAAsABhRABgbABdZAAAkABfTAAAAAAAYAAAsAAAWAB8VAB7dABoHABnbAABuAAAsABqRAAA0ABsfAAAGAB6bABvZAAA8AB5jAByTAAACAB0hAADuAB2lAADOAB4nAAGSAACOAAFyAAAsAADEACEdACDRACAZAACAACCTAAAAAAAYAAAWAADEADvJACINAACGAC8ZACRHACMdAAASACOPAABoACQbAABiAABSACTVAAA8ACVbAABiAC7TACYXAAAMACqPACbdAAEMACdRAAAAACffAABqAChjAABaACphACklAAEKAConACnpAABeAABYAABKAABGACsRAAAAAC6dACvfAABqACxjAABaAC5hAC0lAAEKAC4nAC3pAABeAABYAABKAABGAAA2AAAaADqVADpbADEHADBdAABuADDPAABoAACwADGTAAACADYPADJdAAEyADLXAAA-ADNhAAEQADXjADQRAAA0ADSfAAAGADUlAADOADWnAAGSAACOAAEYADojADbXAAA-ADdRAAA0ADndADgfAAAGADihAADuADklAADOADmnAAGSAACOAACwAAEcAABOADuXADtTAABsAAAaAAEuAEpZADyXAAAMAD0RAACAAEmNAENPAD4HAACYAEMTAD7dAAGsAD9VAAACAD_fAABqAEBlAAEKAELhAEKnAEFbAABiAEHjAABaAEJpAABeAABYAACEAACyAADUAEldAEQHAAASAEUfAETTAABqAADUAEkTAEjhAEYVAAACAEalAAEKAEinAEdbAABiAEfjAABaAEhpAABeAABYAACEAACyAAAKAADEAEoVAAA8AAAWAFfXAEsTAABsAFcNAFFdAEwHAAAOAFERAEzPAABCAE1VAAA0AE3hAACWAFDfAFClAE7bAAA-AE9jAAA6AE_pAABAAFBnAAAoAACSAAEmAAAKAAAyAFbPAFaRAFJVAAA0AFLHAACYAFNhAACWAFZfAFYlAFRbAAA-AFTjAAA6AFVpAABAAFXnAAAoAACSAAEmAAAKAAAyAACwAFeVAAEoAAAaAAAUANAHAJpLAHGJAFlNAACGAFnPAABoAGldAF8VAFrZAAFaAFtXAAAOAFvbAABuAFxRAAA0AFzfAAAGAF1lAAFqAF3TAAFmAF5hAAFkAF7nAAFoAACOAF-ZAAFsAGAbAABuAGIjAGDRAAA6AGFXAAAOAGHrAAB2AAB0AGKlAAFqAGMXAAAOAGWRAGPTAADUAGRhAACyAGTnAAFoAGVpAABwAACSAGifAGZTAAAKAGhrAGchAADwAGenAAFoAGgpAABwAACSAAB0AGkpAABwAABYAG7VAG6bAGpRAAA0AGrXAAA-AGtTAAFmAGvlAADOAG5jAGyfAAAGAG0hAAFgAG2ZAAFaAG4nAAHGAACOAAGMAABSAHFbAG-XAAA-AHERAHBTAADUAHDZAAAkAACKAAA2AABSAIUNAHJPAACYAH7dAHMXAAAOAHOZAADGAHQbAABuAHYjAHTRAAA6AHVfAAFiAHXrAAB2AADAAHmVAHbRAAA0AHdfAAAGAHflAAFqAHhTAAAaAHjhAABGAHlnAADIAACOAHolAAFqAHqpAABwAHyRAHtTAAGcAHvhAAGaAHxnAADIAACSAH6fAH1TAAGYAH3hAAGWAH5nAADIAACSAABYAITXAH-VAAEoAIAbAAA-AISRAIDTAAGcAIFZAAHcAIRfAIIjAAA6AIKhAAGWAIQlAINpAABAAIPnAAGgAACSAAEEAAEGAAGGAADEAJYPAI1VAIcdAIZbAABuAIbXAAAOAAAsAIybAIfRAAA0AIhXAAA-AIxjAIklAADOAImTAAD4AIofAAAGAIqrAAB2AIsZAAGKAIuhAAHCAIwnAAHEAACOAAF6AI0XAAEoAAAsAJBbAJARAI5dAABuAI7ZAAAkAI9TAADiAI_XAAA-AAAYAAAWAJXXAJEdAAAOAJWlAJVRAJIjAAA6AJKZAAFAAJUfAJNTAADiAJPpAABAAJRhAAE8AJTnAAE-AACSAAAmAAAWAACMAAAsAJkdAJfVAJcXAAAOAJebAABuAAAsAJhXAAAOAJjbAABuAAAsAJoXAJnbAAA-AABSAADEAK7JAJsNAACGAKWdAJ3VAJwPAABoAJyXAAAOAJ0bAABuAJ2ZAAHeAABOAJ5PAABoAJ7bAABuAKVZAKEjAJ_RAAA6AKBXAAAOAKDrAAB2AAB0AKUTAKHXAAAOAKJlAAFqAKThAKMRAAHaAKOfAAHgAKSnAKRpAABwAABYAABKAABGAAAaAABOAKYPAABoAKyVAKxbAKcRAAA0AKeXAAA-AKwjAKhrAAB2AKvpAKkfAAAGAKmlAADKAKuTAKtZAKshAKrnAACSAACiAACkAACwAAC4AAEgAAGMAABSAK6bAK1XAAA-AK5ZAK4RAAAkAAA2AACwAABSAL5NALedAK_XAAAOALBPAACYALdZALERAAHaALGlAAFqALMfALJVAAAGALLTAAHgAADUALcTALPVAACeALbhALanALZrALUbAABuALWjAAB2ALYpAABwAABYAADAAACEAACyAAAKAAAUALgPAACYAL4XAL3lALkbAAA-ALmVAAEoAL2RAL1fALqjAAA6ALspAABAAL0TALzZALyhALxnAACOAACiAAGyAACwAAG0AAGAAAGGAAEEAADEAMZVAMAdAL9XAAAOAL_bAABuAAAsAMCXAAEoAMYPAMFRAAA0AMXZAMWjAMVbAMKfAAAGAMMlAADOAMUTAMThAMSnAMRpAACSAAF-AACEAACyAAAKAAAsAAF6AAAUAADEAMzXAMcdAAAOAMebAAA-AMyPAMxlAMwRAMjjAAA6AMvfAMmpAABAAMuTAMtZAMshAMrnAACOAABQAABGAABOAAAaAAAmAAAWAACMAABSAM_ZAM4dAM3RAAHaAAAWAM-PAM9RAM8bAAAkAAAsAAAWAADEAAAUAT6LAPJNANEJAACGANgXANHZAAHcANLPANKdAABCAAASANNTAAGeANfRANQVAAA0ANSbAAA-ANedANdrANWhAAGaANYjAAA6ANapAABAANcnAAGgAACSAADcAAASAABEAOyPAObdANkZAACwANmbAABSAN0TANpRAAGcANrfAAGYANtVAAAaANvjAAEcANxlAADMANzpAAEgAABYAOEhAN3VAABGAODrAN6jAAEYAN8lAADMAN-RAAGaAOAfAAGWAOCpAAEgAABYAADcAOarAOHlAADMAOJnAACiAORRAOMVAAA0AOOjAAA6AOQpAAEgAACSAOZfAOUVAAAGAOWjAAFiAOYpAAEgAACSAACOAADcAOfRAOeZAAHuAAASAOxTAOwZAOjVAAAaAOlbAABOAOvhAOofAAGWAOqjAAEYAOslAAIEAOupAAFuAABYAACUAAASAAAQAPIZAO1RAAHuAPHTAPGhAO5fAAGWAO7VAAAaAO9bAABOAPFdAPAjAAEYAPClAAIEAPEpAAFuAABYAADEAAHyAABEAABkARRJAP8ZAPNVAAFaAPpPAPQdAACwAPYbAPTXAAAUAPVRAAAkAPXTAAHAAAAQAPoTAPbRAAAyAPdXAAAUAPnhAPgfAAAKAPijAAFWAPklAAEmAPmpAAFYAABYAACUAAAiAP7TAPsRAAAyAPuXAAAUAP6dAPxbAAHAAPzfAAAKAP1lAAEmAP3jAAFWAP5pAAFYAABYAAA2AAD8AQ4PAQ3dAQAbAAEyAQCXAADEAQQTAQFRAADUAQHfAAAKAQJlAAEEAQLVAAFmAQNjAAFWAQPpAAFcAABYAQghAQTVAAFkAQfrAQWjAAFgAQYlAAEEAQaRAACyAQcfAADwAQepAAFcAABYAADcAQinAACiAQ2rAQllAAEEAQtRAQoVAAA0AQqjAAA6AQspAAFcAACSAQ1fAQwVAAAGAQyjAAFiAQ0pAAFcAACSAACOAADcAAASAQ8TAQ7bAAHAAADgARQVARPdARObARBXAAA-ARDhAAFkARFlAADOARNjARIRAAA0ARKfAAAGARMnAAHGAACOAAHIAADgAAASAAD8AS_PASEVARtdARqbARXRAAA0ARZXAAA-ARbfAAAGARdlAADOARpjARgZAACwARinAACiARorARlTAAG0ARnhAAGyAACOAADcAAFyARsXAAEoAAAsARvXAAEoARxRAAA0ARzfAAAGASDTASCbASBjAR4lAADOASAZAR_nAR-hAR9pAACSAAF-AACUAAAeAAASAAFyAAAsAAAQASkdASjRASObASJXAAA-ASLZAAAkASNTAAG-AAAYASiXAShlASgfASTjAAA6ASVpAABAASXTAAC4ASfrASaZAACwASchAACkASenAACiAACSAAD6AAAmAACMAAAsAAAWASqbASpRASoZAAAkAAASAAAWAS-TAS9RAS8fAS7lASwjAAA6AS6XASzpAABAAS5ZAS4nAS3hAACOAADoAAAeAAASAAAsAACMAAAmAAAWAAAiATZVATCXAAEoATYdATXZATGRAAA0ATWbATVjATKfAAAGATUTATNlAADOATTnATShATRpAACSAAF-AAHyAAH0AABEAAF6AAAsAABkAADEAT1dAT0TATtXATebAAA-ATsRATrZATqfATplATkjAAA6ATonATnhAACOAADeAADmAACMAAAmAADgAAAWATzRATyZATxbAAAkAAAsAABkAAAWAAD8AT5bAT4XAAA-AADEAABSAU-JAT9NAACGAUddAUcPAUFVAUCbAAEyAUEZAAFeAABOAUHbAAEyAUbZAUaTAULjAAEwAUNXAADEAUZhAUYnAURlAAEEAUTRAAECAUVfAAEGAUXpAAFcAABYAABQAABGAAAaAABOAAA4AU9PAU0VAUzbAUiXAAA-AUkRAAA0AUyjAUnfAAAGAUxTAUwZAUvnAUupAUthAACSAACUAAEUAAAeAAASAAAQAAHqAADsAU8bAU3XAAA-AU7ZAU6RAAAkAAE0AAASAADsAAA4AV6NAV5PAVadAVDXAABCAVZZAVGRAAHwAVYTAVJfAAIGAVLlAADMAVXnAVWhAVPVAACKAVRbAABSAVTjAAHMAVVpAAEgAABYAACyAACEAADUAAAUAV4XAVxRAVeVAAA0AVgbAAA-AVirAAIIAVwTAVvZAVunAVtfAVojAAA6AVslAVrhAACOAADoAAByAAB4AAAeAAASAAAiAV3ZAV0bAAA-AV2VAAEoAAIKAAASAAB8AAA4AW4PAWVVAV-XAAEoAWARAAA0AWUdAWTZAWEfAAAGAWSjAWRbAWIlAADOAWQnAWPTAWOhAWNpAACSAAF-AACyAAAKAACEAAAsAAFyAAAUAAB8AWtXAWYbAAA-AWsdAWrRAWqfAWplAWejAAA6AWoTAWhpAABAAWnZAWmhAWlnAACOAABQAABGAABOAAAaAACMAAAmAAAWAADsAW3ZAW2dAW1fAW0RAWzbAAAkAAAsAAAWAAAmAAB8AAAUAAA4An1DAd6HAa1JAYYLAW_NAAD0AXBPAAA4AX3dAXWVAXFXAAB8AXHZAAASAXJbAABuAXLfAAEOAXNlAAByAXPRAAD-AXRTAAACAXThAAEQAXVnAAAeAACOAXYXAAB8AXaZAAASAXoRAXdbAABWAXfjAAC0AXhTAADUAXjnAAAeAXlhAACyAXnpAABwAACSAX2rAXrnAAAeAXtfAAB4AXvbAABuAXxjAAB2AXzlAAByAX1pAABwAABYAAB0AYRVAYQbAX7RAABWAX9XAAB-AX_ZAAA8AYPjAYCfAADyAYErAAB2AYGTAAACAYIhAADuAYKnAAGSAYOlAYNpAAEiAAEgAACOAAGMAABSAYXbAYURAABWAYWXAAB-AAA2AABSAZsNAYbPAACYAZTdAYeZAAASAYgXAAG2AYibAABuAYwjAYlRAAF6AYnfAAFyAYpTAABaAYrhAADuAYtlAAHiAYvnAAAeAACOAY-VAYzRAAAWAY1fAAAmAY3lAAHiAY5nAAAeAY7TAAACAY9hAAEQAACOAZApAABwAZCnAAAeAZKTAZFRAAGoAZHfAAGuAZJlAAHiAABYAZShAZNRAAH2AZPfAAH4AZRlAAHiAABYAACSAZrZAZWVAAA8AZYbAABiAZqTAZbjAABaAZphAZeRAAGoAZgfAAGuAZonAZjXAAGwAZllAAHOAZnpAABeAABYAACiAAGyAAG0AACwAZ4dAZzVAZwZAAASAZybAABuAABOAZ1ZAAASAZ3bAABuAABOAawPAaVZAZ8VAAA8AZ-bAABiAaCjAaBTAABaAAAaAaUTAaFXAABkAaThAaIRAABEAaSnAaLrAADcAaNfAABgAaPlAABcAaRpAABeAABYAABQAABGAAAaAavbAacTAaZVAAACAabXAABmAAEuAauVAatjAagrAAB2AaiRAAD2AakXAABmAamhAADuAaofAAFMAaqlAAIMAasnAAGSAACOAAEcAAAaAABOAa0ZAazbAABiAABSAACwAcDdAbaLAa5NAAD0Aa_VAa8bAABuAa-XAAEqAAAsAbBbAABuAbDPAAA4AbZXAbIjAbHRAAHWAAAWAbYRAbLZAAASAbNTAAAQAbXlAbWfAbRnAAAeAbThAACUAbVpAABwAACSAAAmAACIAAAWAAAsAb2NAbdZAAASAb1XAb0RAbhPAACYAbjTAAAQAblVAAAEAbnnAAAeAbphAACUAbzfAbylAbtbAABuAbvjAAHWAbxpAABwAACSAAEkAAAKAAAyAAAUAb4ZAAASAb8VAb7bAABuAABOAcCXAcBTAcARAAAQAAAWAAAaAAAUAc9PAcGLAAA4AcINAACYAcgZAcLVAAA8AcNbAABiAcRjAcQTAABaAAAaAcffAceRAcdnAccTAcbhAcalAcZXAACOAAAsAACMAABGAAAaAABQAAAWAAAmAc2VAc1bAckTAAACAc0jAcnhAADuAczRAcqnAAGSAcylAcxXAcwfAcvpAABYAAFuAAAKAAAUAAEkAAAyAAEcAABOAc8TAc7bAc6XAAB6AAAUAABOAAAaAdfLAdANAAD0AdebAdXVAdETAAACAdGZAAA8AdWjAdJrAAB2AdVXAdMhAADuAdUlAdTRAdSfAdRpAABYAAEgAAEGAAECAAEEAADAAAHMAddXAdaTAAB6AdcZAABiAACKAADEAABSAd5ZAdibAABiAd4NAdlVAAA8Ad3TAd2hAd1nAdqrAADcAd0XAdtjAABaAdzRAdyfAdxlAACOAAEEAAGAAAGGAADAAACiAAGyAAG0AABSAACwAlIJAgNLAd-NAAD0AfsdAfDPAeCXAADEAeUVAeFbAACqAeHZAAA8AeJlAAEEAeLRAAD-AeNfAAEOAePTAAACAeRhAAEQAeTnAACiAACOAeWZAACwAemRAeZbAABWAebjAAC0AedlAAEEAefTAADUAehhAACyAejnAACiAelpAACmAACSAeolAAEEAeqbAACqAfCrAe3fAeujAADyAewTAAAKAeyhAADwAe0nAACiAe2pAACmAACSAe_jAe6TAABaAe8hAADuAe-nAACiAACOAfBpAACmAABYAAC6AfZVAfGRAAD-AfIXAAE4AfKlAAESAfMfAAEOAfOZAAA8AfYjAfRTAAACAfThAADuAfXbAfWnAAGSAACOAAC-AAGOAfrRAfcbAABWAfqlAffZAAAyAfhTAADUAfjhAACyAflpAAEiAfnjAAC0AfpnAAEkAACSAAC-AAFGAgGRAgFXAfwbAABWAfyVAAD-Af0ZAAAUAgEPAgDfAf4jAAC0AgClAf7TAAAKAf9hAACyAf_nAACEAgBpAAC2AACSAAFqAADCAABSAAAOAgMXAgJVAAE4AgLbAAB-AAEIAAAOAivNAhuPAhPdAgSXAADEAgUZAAGsAgWbAABSAgmRAgZTAAGoAgbhAAH2AgdlAAEEAgfVAAAWAghjAAF6AgjnAAH8AglpAAEgAACSAg4fAgpVAAAmAgrjAAFyAgtlAAEEAg3rAgwTAAGuAgyhAAH4Ag0nAAH8Ag2pAAEgAACSAAC6Ag6lAAEEAhCVAg9TAAACAg_hAAEQAhBnAAH8AACOAhOrAhLjAhGTAABaAhIhAADuAhKnAAH8AACOAhNpAAEgAABYAAC6AhVVAhSZAAA8AhURAAAWAAHaAhZbAhYXAAAsAAAOAhtRAhsfAhdjAAFyAhrXAhqlAhhZAAGwAhjTAAGoAhlhAAH2AhnnAAH6AhppAAF-AACSAAFqAAAOAADCAAEIAiMZAiDTAhyVAAACAh0bAABiAh2RAAGoAiCdAh5XAAGwAh7fAAGuAh9lAAHOAh_jAABaAiBpAABeAABYAAEIAiLRAiGVAAAWAiIbAABiAiKXAAGwAAHQAADiAikRAiPTAAGoAijdAiiXAihfAiUhAAH2AiglAiXbAAAsAiZVAAAWAibjAAFyAidnAAH6AifpAAF-AACSAAH-AAICAAFAAACwAiudAitTAisXAipbAAAsAirVAAACAAHsAAFAAADiAACwAkNPAjaVAizZAAA8AjHdAjGbAi3TAAACAi5hAAEQAjFjAi8XAADEAi-lAAEEAjARAAGGAjCfAAGAAjEnAAGSAACOAAEYAABOAjJTAAACAjLhAAEQAjZbAjYjAjXXAjWlAjVRAjUfAjTpAABYAAFuAAHgAAHaAAFqAAAOAAEYAABOAkGZAjdbAABiAjxdAjwTAjvhAjijAABaAjkXAADEAjmRAAECAjofAAEGAjqlAAEEAjunAjtpAABeAABYAABKAABGAAAaAj1jAj0TAABaAAAaAkFTAkEhAkDXAj6rAADAAkCRAkBlAkAfAj_nAACOAABQAADCAAC6AAEIAAAOAABGAAAaAkMXAkLbAkKTAAB6AAAaAABOAAEuAklVAkQZAAA8AkkdAkTTAAACAkVhAAEQAkjRAkibAkhXAkgjAkflAkefAkdpAABYAAFuAAICAAH-AAEYAAFAAABOAADiAACwAlDdAk8ZAk7TAkqbAABiAk6RAk5hAkujAABaAk4nAk3lAk2fAkzXAACOAk1pAABeAAGQAAC8AAC-AABQAABGAAFGAAAaAlCXAlBTAlAbAAB6AABOAAAaAAEuAlHbAlGZAABiAACwAABSAmGLAlLNAAD0AlrdAlqPAlTVAlQbAACqAlSXAAE2AAAsAlVbAACqAlpRAloXAlZjAACoAlnlAlmfAldZAACwAlfTAAC4AlhhAACkAljnAACiAllpAACmAACSAAAmAACMAAAsAAAWAABoAmFPAmEbAlvZAABiAlzTAlyRAABUAAHaAmDVAmCjAmBlAl4hAADuAmARAl_XAl-fAl9pAABYAAF0AAHgAAAOAAHaAAFqAAHoAACgAACuAABoAm6NAm5PAmidAmLZAAGsAmhRAmgXAmPTAAGkAmRVAAA2AmThAAIAAmVnAAH8AmflAmefAmZbAABSAmbjAAGMAmdpAAEgAACSAAAKAAEkAAAUAAAyAm4ZAmlVAAA8AmnbAABiAm3RAm2TAm1hAm0lAmtjAABaAmzXAmyfAmxnAACOAAFoAADCAAAOAAFqAAGmAAG8AAEIAAFsAABoAnUZAm9VAAA8AnTPAnAbAABiAnSdAnRTAnQhAnFjAABaAnPRAnOlAnNfAnMXAnLnAACOAABQAAAsAAAmAACMAAAWAABGAAAaAACuAABoAn0dAnrVAnYTAAACAnqPAnpRAnobAnnjAnmlAnfhAADuAnlfAnkXAnjpAABYAAFuAAAUAAAKAAEmAAEcAABOAAAyAABoAnzXAnyRAnxTAnwbAABUAABOAAAaAAAWAAAUAAFsAxtHAucLArDJAowNAoTZAn8dAADGAn-XAAAUAoSTAoBPAACYAoDRAAAyAoFfAAAKAoHlAAEmAoRhAoKjAAEYAoMVAAAaAoObAABOAoQpAAFuAABYAACWAABsAovXAoWPAACYAouRAoZdAAG2AorfAocVAAAWAoejAAFyAogbAAAsAoiTAAAKAokhAACyAoqlAonnAACEAoppAAF-AACSAAEKAotTAADUAABqAACAAAAMApgPApJXAo0dAADEAo2ZAAAUApIRAo5TAADUAo7bAABmAo9hAACyApHfApAVAAD2ApCjAAFIApEnAACEApGpAAFKAACSAABqAACAApfZApeTApNdAACwApPRAAAyApRVAAD4ApTbAAGKApVfAAAKApdhApYjAAFSApalAAEmApcpAAFUAABYAACWAABsAAAMAqUXAp7dAp4RAplZAAAUApnVAAAEAppTAADUAprhAACyAp3fAp2rApvbAABuApxjAAB2ApznAACEAp1pAABwAACSAACQAABqAp6ZAAAUAACAAp9ZAAAUAqBTAqARAADUAACAAqTRAqSfAqFhAACyAqRVAqQbAqPjAqOlAqLnAACEAqNpAABYAAEgAAEKAAHMAABSAACKAABqAAAAAqYRAqXTAADUAABsAqudAqtZAqsTAqdVAACeAqffAAAKAqrhAqqrAqjbAABuAqllAAEmAqnjAAB2AqppAABwAABYAAB0AACWAAAAAAAMArCTArBZAqyfAAAKArAVAq_hAq-bAq9jAq8nAq5lAAEkAq7pAACSAAEgAAAoAAGMAABSAACWAAA2AAAMAAAAAr3NAredArHPAACYArJZAADGArdXArcRArNVAAAEArPjAAHWArRbAABuArTTAAHYArVhAAHUArbfArYnAADIArapAABwAACSAABqAACAAAAMArgPAACYAr2ZAr1XArkVAAEuArmbAABOAr0TArzhArqjAAEYAryRArxfArwlArvnAACOAAF2AAEEAAGAAAGGAAGCAAGEAADEAAEMAs7PAscVAsRbAr8dAABuAr-TAAD4AsAZAAGKAsQRAsPXAsOjAsFrAAB2AsNfAsMlAsJnAAHEAsLpAABYAAF8AAEKAABqAAF4AAAMAAAAAsbZAsUdAACwAsWTAAD4AsaXAsZRAAE6AAAAAAAsAADYAs6TAsnbAsmRAshdAABuAsjZAAGKAslXAAHSAAAMAAAWAs5ZAsqjAAFSAs4hAs3RAsudAACwAs2fAs1nAs0lAszXAACOAAAsAACMAADaAAAmAAAWAADWAADYAAAwAtXdAtCVAs_XAAEqAtBZAAHeAAAMAtWTAtFbAABuAtVRAtUXAtJjAAHWAtTfAtShAtRlAtQnAtPZAACOAADYAADaAACMAADWAAAmAAAsAAAWAAAwAubXAuabAuJTAt8RAt7lAtsfAtrnAtqZAthhAACOAtpjAtkrAAB2AtoVAtnpAABYAAEgAADWAAFwAAEMAAF2At6hAt5jAtwrAAB2At4nAt3VAt2ZAt1pAACSAAEgAAEMAAAmAAF2AAFyAAEaAAEEAuIZAuHhAuGjAuFpAuEVAuDnAACSAAF2AAAWAAEgAAF6AACWAACAAuZZAuYjAuXVAuWpAuPrAAB2AuVRAuUfAuTlAABYAAEEAABqAAAAAAEgAAAwAAF4AAEMAABSAADEAxsJAvXNAugPAACYAu6dAujXAAG2Au5ZAu4TAunVAACeAupRAAHmAurbAABuAutfAAHkAu3hAuwlAAHiAuypAABwAu2jAu1rAAB2AACcAABYAACWAABsAAAMAvWXAu9bAAAsAvFVAvARAAAWAvEZAvDTAAAYAAAAAACAAvVRAvUfAvJjAAFyAvTlAvSTAvRZAvQhAvPnAACOAACiAAGyAACwAAG0AAEeAAG4AAG6AACaAxJXAv6PAvlVAvcdAADEAveRAAD2AvgbAABmAvkZAvjTAAFOAAAAAABOAvnbAABmAv5RAvqjAAFIAv4fAv3TAv2ZAvvdAADEAv1hAv0lAvznAACOAABQAADSAABGAABOAAAaAADQAAFCAwQdAv9VAAEqAwPRAwAbAABuAwCjAAHWAwOfAwNTAwMZAwLhAwKlAwJnAACOAABQAADSAABGAABOAAAaAADQAAFCAxIbAxHZAw6jAwrVAwWrAAB2AwqpAwjRAwcfAwblAABYAAEeAwiTAwhhAwgnAACSAACiAAEaAABqAwpTAwohAwnnAACSAACiAACWAAAAAAEgAw5RAw4fAwvrAAB2Aw3TAw2hAw1lAw0nAACOAACiAAEeAABGAAAaAADQAAFCAxGRAxFfAxETAxDhAxClAxBnAACOAACiAAEeAAEYAAEcAAEWAAGUAACwAABSAxrVAxmPAxlZAxkTAxPdAACeAxhjAxSRAAD2AxebAxVlAAFQAxXrAAB2AxdhAxcnAxbpAACSAAGiAAAoAACWAxglAAFQAADSAxjRAAD2AAGUAABsAAAMAxqdAxpZAAHeAAAMAACaAAEsAAAcA19LAzmJAyrZAyMNAxzXAAAUAyLTAyKdAx3PAACwAx5RAAAyAx7lAAEmAx9fAAAKAyJhAyAVAAAaAyCbAABOAyEjAAEYAyIrAyHpAAFuAABYAAC6AACWAAAOAABsAySPAyPdAACwAyRXAAAUAAAOAyURAAAyAyWXAAAUAyqdAypTAyoVAynnAyclAAEkAymhAyffAAAKAylbAykjAyjpAACSAAGQAAGOAAC-AACWAAAoAAFGAAAAAAAOAzldAzINAzHRAzGXAyxPAADEAyzTAADUAzFfAy2VAAAWAzElAy5bAAAsAy7hAACyAy9nAACEAzDrAzAjAAFyAzCpAAF-AACSAADcAAEKAABqAAAMAACAAzMPAzLXAADEAAAMAzkRAzPTAADUAzjXAziVAzhlAzUnAACEAzgbAzffAzYhAACyAzerAzdjAzcpAABYAAHKAAHIAADcAABqAADgAAEKAAD8AAAMAACAAAASA0cNA0DdA0CPAzrZAACwA0BXA0ARAzvVAAA2AzxTAAC4Az_rAz0hAACkAz-fAz3bAABSAz5jAAGMAz7nAACiAz9pAAEgAACSAABqAADcAACAAAAMAABoA0bZA0aXA0HVAAEuA0JbAABOA0ZPA0YTA0XhA0OjAAEYA0WRA0VlA0UnA0TfAACOAADCAAAeAAFqAAEIAADoAAAiAABoAAAOAAASA18PA07dA0gZAACwA0mTA0lRA0kXAAC4AAAMAACAA06VA05RA04XA03bA0shAACkA02fA01jA00lA0xnAACiA0zpAABYAAF8AAEKAAFwAABqAADYAAAMAAAAAAAwA1nTA1mZA1lbA1knA1VhA1UlA1NRA1MXA1FfAACOA1LVA1KjA1JpAACSAAF0AAFyAAAmAAAOA1TVA1SjA1RpAACSAAF0AAF6AAAWAAFqA1jRA1ifA1hlA1gVA1fXA1ejA1dpAABYAAF0AAFwAAAOAADWAAFqAAEaAACWAAAeAACuAAASA17VA16ZA15XA14RA13lA12nA11fA10jA1zbA1ypAABYAAF0AACuAAF4AABqAAAeAAFqAAAAAAAOAAASAAAwAABoA4VJA28NA2bdA2aPA2DXAADEA2ZZA2YTA2HVAACKA2JlAAEEA2LRAAECA2NfAAEGA2XhA2WrA2RbAABSA2TjAAHMA2VpAAEgAABYAAC6AACWAABsAAAMAAA4A27XA26PA2xRA2gVAAAWA2ibAAAsA2krAADAA2wlA2vTA2uZA2tfA2snA2rhAACOAADoAAAeAADCAAASAAAiAAC6A25ZA24TA21VAAAYA23bAAAsAAEIAAAAAAASAAA4AAAOA4UPA3XdA3AXAADEA3WVA3VZA3UTA3FRAAECA3HfAAEGA3ThA3SjA3RnA3MlAAEEA3QbA3PpAACSAAGiAADSAAAoAAEWAACWAABsAAAMAAEsA4TXA4SZA4BVA4AbA3xjA3erAADAA3wlA3vnA3upA3pRA3kfAABYA3oTA3nhAACSAAEaAABqA3tTA3shAACSAACWAAAAAAEUAAAeAAC6A3_RA3-fA31rAADAA39lA38nA37TA36hAACOAAEYAAEcAAAeAAC6AAEWAAGUAADsA4RbA4QfA4PRA4GrAADAA4OlA4NnA4MTA4LhAACOAABGAAAaAAAeAAC6AAFCAADQAADsAAASAAAOAAA4AAAcBZ0BBI5DA_CHA6zLA4cJAAAcA52NA4fPAAA4A5ddA4iXAAAOA4kZAAASA42VA4nbAADsA4pfAADQA4rRAAFCA41rA4ulAAC6A4wnAAAeA4yTAAAaA40hAABGAACOAADAA44bAADsA5IjA47RAAGUA49fAAEWA5HrA5AlAAC6A5CnAAAeA5ETAAEcA5GhAAEYAACOAADAA5crA5LlAAC6A5NnAAAeA5PpAAEUA5VRA5STAAAAA5UhAACWAACSA5bfA5YTAABqA5ahAAEaAACSAABYAADAA51XA5gVAAEsA5iZAAAMA5kTAABsA50RA5zfA5ohAACWA5qjAAEWA5snAAAoA5ylA5vbAADSA5xpAAGiAACSAAEEAAEGAAECAADEA6YdA55XAAAOA57PAAA4A6FRA5-ZAAASA6ATAAAAA6EVA6DbAAEIAAAsAAAYA6XVA6WbA6VrA6KlAAC6A6MTAAAiA6OZAAASA6QfAADCA6SnAAAeA6UhAADoAACOAADAAAAsAAAWA6aPAAA4A6yXA6dZAAAMA6fTAABsA6xVA6wlA6vRA6ufA6lhAACWA6nrAAC6A6tbA6sjA6rpAABYAAEgAAHMAABSAAEGAAECAAEEAACKAADEA9LJA8WNA63PAABoA75dA7OTA67VAAAwA69ZAAASA6_XAAAOA7BRAAAAA7DlAAFqA7FnAAAeA7HfAABqA7JjAAF4A7LbAACuA7NpAAF0AABYA7QZAAASA7SbAACuA7UnAAAeA7khA7XRAACWA7ZfAAEaA7blAAFqA7dVAADWA7fXAAAOA7hjAAFwA7jpAAF0AABYA7mlAAFqA7uRA7pVAAAWA7rjAAF6A7tpAAF0AACSA7wXAAAOA74fA7zVAAAmA71jAAFyA73pAAF0AACSAACOA8VZA8QTA79VAAAwA7_RAAAAA8BXAAAMA8DbAADYA8PhA8GfAABqA8IjAAFwA8KlAAEKA8OnA8NpAAF8AABYAACiAACkA8SRAACAA8UXAAAMAAC4AACwA8wdA8ZZAAASA8bXAAAOA8vVA8ubA8fPAABoA8hTAAAiA8jhAADoA8tjA8mRAAEIA8olAAFqA8qnAAAeA8sfAADCAACOAAEYAABOAAEuA8yPAABoA9KZA81XAAAMA83RAACAA9JVA9ITA87rAADcA9HhA8-fAABqA9GbA9FjA9EnA9DpAACSAAEgAACiAAGMAABSAACkAAC4AAA2AACwA-HZA9OdAAASA9sNA9pPA9SRAACAA9oTA9VXAAAMA9XVAAD8A9ZlAAEKA9nnA9cbAADgA9efAABqA9mhA9hrAADcA9jjAAHIA9lpAAHKAABYAACyAACEAADUA9rXAAAMAADEA9uRAACAA9wXAAAMA-GPA-FTA90fAABqA-EVA93lAAEKA-DbA-ChA-BnA98rAADcA-AjA9_pAACSAAF-AAFyAACEAACyAAAsAAAWAADUAADEA-nNA-iPA-hRA-gXA-NdAAAOA-PTAAAAA-RVAAFGA-TnAAAoA-flA-WhAACWA-efA-ZbAAC-A-bjAAGOA-dpAAGQAACSAAAKAAEkAAAUAAAyA-mdA-lXAAAOAAAUAACwA_BXA-qTAABsA-sdAAAOA_APA-_RA--lA-9fA-yhAACWA-8VA-7bA-6jA-3rAAC6A-5pAABYAAFuAAEYAABOAAAaAAAKAAEmAAAyAACwAAAUBCULA_FJAAAcBBbNA_qXA_JVAAEsA_PPA_MdAACaA_OZAAAMAAHeA_RZAAAMA_TTAABsA_pdA_YjA_XRAAGUAAD2A_oRA_dbA_clAADSAAFQA_nlA_mrA_hhAACWA_jnAAAoA_lpAAGiAACSAAB2AAFQAAD2AACeBA6PBAldA_ubAABSA_wZAACwA_-jA_zRAAGUA_1fAAEWA_3TAAEcA_5hAAEYA_7lAAEeA_9nAACiAACOBAOVBABRAAFCBADfAADQBANrBAGTAAAaBAIhAABGBAKlAAEeBAMnAACiAACOAAB2BAkrBARpAAEgBAZRBAUTAAAABAWhAACWBAYnAACiAACSBAhfBAcTAABqBAehAAEaBAgnAACiAACSBAjlAAEeAABYAAB2BA5VBAoRAAFCBA4bBA3jBAsfAADQBAuTAAAaBAwZAABOBAyhAABGBA0lAADSBA2nAABQAACOAAHWAABuAAEqBBQVBBPbBA-RAAFCBBOjBBBfAADQBBDTAAAaBBFZAABOBBNdBBIhAABGBBKlAADSBBMnAABQAACOAADEAAFIAABmBBadBBZRBBYbBBVZAABOBBXTAAAAAAFOAABmAAD2AADEBCTPBB6dBBfXAACaBB5bBByVBBjRAAG6BBlfAAG4BBxjBBolAAEeBBqTAAG0BBsZAACwBBuhAAGyBBwnAACiAACOAAFyBB4RBB1ZAACABB3TAAAAAAAYAAAWAAAsBCSXBB9ZAAAMBB_TAABsBCRVBCQRBCPbBCOfBCFhAACWBCNlBCMpBCJjAABYBCLrAACcAAB2AABwAAHiAAHkAABuAAHmAACeAAG2AACYBFuJBE7NBD4PBDddBCaXAADEBCcbAABSBCuTBCfZAAEMBChjAAF4BCjVAAAwBClpAAEgBCtrBCoRAAAABCqfAABqBCslAAEEAABYAAB2BC8RBCxZAACABCzhAACWBC1jAAF6BC3pAAEgBC5VAAAWBC7nAAF2AACSBC-lAAEEBDOfBDBhAAEaBDDjAAFyBDNrBDGnAAF2BDIVAAAmBDKZAAEMBDMpAAEgAACSAAB2BDQnAAF2BDSZAAEMBDchBDVjAAFwBDbrBDYVAADWBDapAAEgAABYAAB2AACOBDzVBDgTAAAwBDybBDjRAAAWBDlXAAAsBDxjBDofAAAmBDqhAADWBDslAACMBDunAADaBDwZAADYAACOAAHWAABuBD3XBD2ZAAAMAAHeAAEqBEYVBD7TAAAwBEPbBD-ZAADYBEOjBEBhAADWBEDRAAAWBENdBEGfAAAmBEInAADaBEKlAACMBEMXAAAsAACOAACwAAFSBERRAAAWBEXdBEWZBEVXAAAMAAHSAAGKAABuBEkbBEbZAADYBEjdBEiTBEfXAAAsBEhRAAAAAAE6AAD4AACwBE6dBE5TBE4ZBEpRAAAABErXAAAMBEtjAAF4BE3rBEwfAABqBEylAAEKBE2nBE1pAAF8AABYAAHEAAB2AAGKAAD4AABuBFVdBFUPBE_ZAAEMBFBXAADEBFTVBFSbBFFTAAGEBFHhAAGCBFRjBFKRAAGGBFMfAAGABFOlAAEEBFQnAAF2AACOAAEYAABOAAEuAACYBFtPBFsZBFZXAAAMBFbRAACABFrVBFqjBFpbBFoTBFnhBFifAABqBFmnBFlpAACSAABwAADIAAHUAAHYAABuAAHWAAAEAADGAACYBICNBHTPBGgXBGdRBGIdBF1TAAAABF3ZAAAMBGHfBF6VAAA2BF8hAACWBF-bAABSBGAjAAGMBGCnAAAoBGGlBGFpAAEgAACSAAEkAAAKBGKZAAAMBGMTAAAABGcVBGbfBGQhAACWBGSrAAB0BGabBGZlBGYjBGXpAABYAABwAAB2AAEmAABuAAAKAACeBGfTAABsAADUBG6dBG5ZBG2TBGlRAAAABGnfAABqBG1hBGqVAACKBGsbAABSBGujAAHMBGwlAAEKBG0nBGzpAAEgAABYAACEAACyBG4RAACAAADUAAAUBG-RBG9ZAACAAAAUBHSZBHRVBHQTBHPhBHEfAABqBHGrAACQBHObBHNjBHMnBHLpAACSAABwAACEAAB2AABuAACyAADUAAAEAAAUBHrXBHWZAAAMBHYTAABsBHqdBHpRBHoVBHnbBHmfBHfhAACWBHljBHklBHjpAABYAAFUAAEmAAFSAAAKAAGKAAD4AAAyAACwBIBdBIAZBHvRAACABH_TBH-bBH9hBH0fAABqBH8VBH7jBH6nBH5pAACSAAFKAACEAAFIAAD2AACyAABmAADUAAAUAADEBIgZBIFXAAAMBIfPBIIRAACABIedBINfBIMTAABqAADUBIdVBIcjBIbbBIaTBIZhBIUlAAEKBIYnBIXpAACSAAF-AACEAACyAAAKAAAsAAFyAAAWAAG2AACYBI4dBI3XBIkTAABsBI2PBI1RBI0fBIzlBIqhAACWBIyjBIxVBIwbBIvpAABYAAFuAABOAAAaAAEYAAEmAAAKAAAyAACYAAAUAADGBS1HBLoJBKrLBJ4NBJfZBJAdAAFsBJKVBJDXAAAUBJFRAAAWBJHTAAAaBJJbAABOAABUBJeTBJNPAABoBJPRAAAyBJRbAABOBJTjAAEcBJVlAAEmBJdhBJYfAAAKBJaXAAAUBJcpAAFuAABYAADuAAACBJ3VBJiPAABoBJ2bBJldAACuBJnTAAAaBJphAABGBJ1jBJsRAAAWBJulAACMBJwfAAAmBJyXAAAsBJ0nAABQAACOAABaAABiAAA8BJ6PAABoBKSdBJ9ZAAFsBKRVBKQbBKBRAAEIBKDTAAG8BKFhAAGmBKHlAAFqBKPjBKKXAAAOBKMfAADCBKOnAAFoAACOAABaAABiAAA8BKqZBKVRAAAyBKXXAAAUBKpTBKoVBKnhBKmnBKdlAAEkBKffAAAKBKlbBKkjBKjpAACSAAEgAAGMAABSAAH8AAIAAAA2AAGkAAGsBLnNBLIdBKvPAABoBKxbAACuBLHZBLETBK1VAACgBK3jAAHoBK5lAAFqBLDhBK8RAAHaBK-XAAAOBLAfAAHgBLCpAAF0AABYAADuBLGRAAHaAABUAABiBLKPAABoBLiVBLhbBLORAAAWBLQXAAAsBLgjBLTlAACMBLVfAAAmBLfZBLeTBLdhBLcnBLbpAACSAACmAACiAACkAAC4AACwAACoAACqBLmbBLlXAAAsAAE2AACqAAD0BQkLBODNBMmPBMPVBLydBLvbAABSBLxZAACwAABiBL6ZBL1XAAEuBL3TAAAaBL5bAABOAAB6BL8TAAAaBMObBL_RAAFGBMBhAABGBMNjBMEnAABQBMGlAAC-BMIfAAC8BMMXBMLpAAGQAABeAACOAABaAABiBMlZBMSdAACwBMkTBMjhBMWRAADiBMYbAABOBMaXAAFABMcjAAEYBMelAAH-BMgfAAICBMipAAFuAABYAAEQAAACAAA8BNaVBMvZBMqXAAEuBMsbAABOBMuTAAAaAAB6BNZbBNGdBNDjBM0TAAAaBM2hAABGBM4XAAAOBNCrBM7RAAEIBM9lAAC6BM_fAADCBNBnAABQAACOAADABNFTAAAaAABaBNITAAAaBNKhAABGBNYjBNXXBNWRBNVfBNUlBNRnAABKBNTpAABYAABeAAEEAAEGAAECAADEAABaAABiBOCZBNvdBNuTBNthBNgbAABOBNijAAEYBNkXAAAOBNmlAAFqBNoRAAHaBNqfAAHgBNspAAFuAABYAAEQAAACBNxbAABOBOBTBOAhBN1jAAEYBN_XBN-lBN9RBN8fBN7nAACOAAGSAAGAAAGGAAEEAADEAAEQAAACAAA8BPFPBOoZBORRBOIdAACwBOKTAADiBOMXAAFABOQbBOPVAAHsAAACAAAsBOnTBOUdAACwBOWXAAFABOYfAAICBOmhBOblAAH-BOlbBOkVBOjjBOinBOhpAACSAAF-AAH6AAFyAAAWAAAsAAH2AAGoBOyTBOrRAADiBOxVBOwbBOvXAAHQAAGwAABiAAAWBPEVBPDbBPCRBO3dAAEIBPBXBPAfBO_lBO-jBO9pAABYAABeAABaAAHOAAGuAAGwAAGoAABiAAACBPldBPgVBPdbBPKRAAEIBPMfAADCBPcjBPPXAAAOBPRlAAFqBPbZBPaTBPZhBPYnBPXpAACSAAF-AAH6AAH2AAGoAAGwAAFyBPfXAAAOAAAsBPkZBPjRAAHaAAAWAAA8BQjXBQiZBQhbBQSRBQBfBQAlBP5VBPurAAC6BPyjBPxpAABYAAEgBP4TBP3hBP2nAACOAAH8AADuAABaBP_TBP-hBP9nAACOAAH8AAEQAAACAAEEBQRVBQQjBQPlBQGrAAC6BQOTBQNhBQMnBQLpAACSAAEgAAH8AAH4AAGuAAEEAAFyAAAmBQgTBQfhBQelBQdVBQcjBQbnBQapAACSAAEgAAH8AAF6AAAWAAEEAAH2AAGoAABSAAGsAADEBS0NBRHdBQuRBQpXAAAOBQtVBQsbAAEIAAB-AAE4BQwXAAAOBRGbBRFVBREZBQ1PAABSBQ3fAADCBRDjBQ6lAAFqBRCTBRBhBRAnBQ_pAACSAAC2AACEAACyAAAKAAC0AAAUAAD-AABWBRxPBRcVBRLRAAFGBRbbBROlAAC-BRaZBRZTBRYhBRXpBRWjBRVnAACSAAEkAAC0AAEiAACyAADUAAAyAABWBRwRBRvXBRulBRtfBRsZBRjjAAGOBRrTBRqhBRnbAAC-BRpnAACOAAGSAADuAAACAAA8AAEOAAESAAE4AAD-BSzXBSiVBShZBSSRBSRlBSQbBR5rAAC6BSFfBR-jBR9pAABYAACmBSETBSDhBSCnAACOAACiAADuAABaBSPjBSOTBSNhBSMnBSLpAACSAACmAACiAADwAAAKAADyAACqAAEEBSgbBSfjBSelBSdTBSchBSbnBSapAACSAACmAACiAACyAADUAAEEAAC0AABWAACwBSybBSxZBSwlBSvRBSufBStTBSshBSrnAACOAACiAAEQAAACAAEOAAD-AAEEAAA8AACqAADEAAD0BV7JBUudBT1PBTULBS7ZAACwBTTbBS-NAABSBTSVBTBTAAG0BTDhAAGyBTFnAACiBTRrBTIXAADABTQjBTLRAAGGBTNfAAGABTPlAAEEAACOAABaAADcAAA8AABiBT0NBTXbAABSBTfVBTaXAADEBTeTBTdZAACKAABiAAB6BTzTBTyZBTjjAAHMBTxrBTmXAADABTwhBTplAAEEBTrRAAECBTtfAAEGBTvpAAEgAABYAADuAAB2AAA8AAACAAD0BUtLBUsNBUVZBUAVBT7TAAAaBT9bAABOBT_XAAAUAAB6BUCbAABOBUUTBUFjAAEcBUThBUIRAAAyBUSnBULlAAEkBUNXAAAUBUPfAAAKBURpAAFuAABYAAGSAADuAAACBUrVBUqbBUnjBUafAAAmBUcRAAAWBUenAABQBUgTAAAaBUihAABGBUklAACMBUmXAAAsAACOBUpTAAAaAABaAABiAAA8AACYAAA4BVYLBU9NBU8ZBU5VBU0XAAAUBU2TAAAaBU4RAAAWAAAQBU7bAABOAABuAAASBVXZBVAXAAAUBVCRAAAyBVWPBVVTBVUVBVTnBVShBVJfAAAKBVLlAAEkBVRbBVQjBVPpAACSAABwAAHWAABuAACUAAAeAAAEAAAQAACYAAASBV6NBV1VBV0bBVzPBVeXAAAsBVwjBVhRAAAWBVvZBVuTBVllAACIBVnfAAAmBVtnBVshBVrpAACSAABwAACUAAAeAAAQAAASBVyRAAAWAAHWAAA4AABuBV5bBV4XAAAsAAEqAABuAAD0BYZLBXGNBW7dBWEPBWBZAACwBWDbAABSAABiBWgZBWHbAABOBWbTBWKVAAAaBWMjAAEcBWarBWZRBWYXBWXhBWWfBWVlBWUnAACOAAGSAAIMAAFMAADuAABmAAD2AAB2BWfVBWeXAAEuAABmAAACBW6VBW5bBW2jBWlTAAAaBW1XBWohAABGBW0RBWrnAABQBWzrBWyfBWxlBWwpAABYAABeAABcAABgAADcAABEAABkBW4TAAAaAABaAABiAAA8BXBVBXAZBW_bAABOAABuAAASBXFZBXEbAABOAABuAAASBYYPBXhdBXKZAACwBXgVBXfbBXOTAAG0BXejBXRhAAGyBXdRBXcfBXVnAACiBXbXBXalBXZpAABYAABeAAHOAAGwAAGuAAGoAABaAABiAAA8BYXZBYWXBYVbBYIjBX7VBX6pBX5nBXyTBXrhAACSBXxRBXwfBXvlAABYAAHiAAH4AAH2BX4RBX3fBX2lAABYAAHiAAGuAAGoAAAeAABwBYHRBYGfBYFlBYEnBYDTBYChAACOAAEQAAACAAAeAAHiAAAmAAAWBYURBYTfBYSTBYRhBYQlBYPnAACOAAAeAAHiAADuAABaAAFyAAF6AABuAAG2AAASAACYBZzNBZyPBY9dBYkVBYfbAABSBYjRBYiXAAA2AAB-AABWBYmbAABSBY8RBY7XBY6ZBYrjAAGMBY5fBY4rBY3TBY2hBY1nBYylAACOBY0pAAEgAAEiAAGSAADuAAACAAB2AADyAAA8AAB-AABWBZfVBZeXBZdZBZQRBZDrAAB0BZPnBZOfBZNbBZMjBZLlBZKpAABYAABwAAByAAB2AABuAAB4AAAeBZcbBZbjBZaTBZZnBZYhBZXpAACSAABwAACyAAAeAADUAAC0AABWAAASAAB8BZxXBZwZBZvbBZufBZtlBZsRBZrTBZqhBZpnAACOAAAeAAEQAAACAAD-AAByAAEOAABuAAASAAB8AAA4AAD0BrODBjvHBc2LBbzJBa4NBZ7PAAA4BafVBaIXBZ_ZAAAUBaBdAAB8BaDfAAAmBaFRAAAWBaHbAAAsAAAkBaebBaLdAADsBaNRAAAWBaPfAAAmBaRlAACMBadjBaUTAAAaBacpBaXZAABOBaZhAABGBabnAABQAACOAABAAAA6AAA-Ba3XBa2RBajdAAB8BalZAAAUBa1fBaojAAFyBaqbAAAsBa0lBatnAACEBavTAAAKBaxhAACyBazpAAF-AACSAADOAAAGAAA0AAEoBa6PAAA4BbadBa9XAAB8BbFRBbAZAAASBbEbBbDVAAIKAAEoAAA-BbZVBbYbBbXrBbKTAAAiBbMZAAASBbOnAAAeBbQfAAB4BbWjBbTlAAByBbVhAADoAACOAAA6AAIIAAA-AAA0BbyXBbdZAAAUBbxRBbgTAADUBbwfBbvlBbknAACEBbmhAACyBbuVBbtbBbsjBbrpAABYAAEgAAHMAABSAACKAADMAAIGAAHwAABCBc1NBcWdBb3PAAA4BcBVBb6bAADsBcAXBb9ZAAASBb_RAAE0AAAkAAA-BcDbAADsBcVXBcURBcHjAAHqBcTfBcKTAAAQBcMZAAASBcOnAAAeBcQpAAEUBcShAACUAACSAAAGAAA0AAA-BcYPAAA4BcwVBcvbBccZAABOBceTAAAaBcujBctXBcihAABGBcknAABQBcslBcrRBcqfBcppAABYAAFcAAEGAAECAAEEAADEAAEwAAEyBc0bBczZAABOAAFeAAEyAACGBhoNBfhJBd0PBdbVBdAdBc9bAABSBc_XAADEAAA-BdCTAAD8BdKXBdFRAAAWBdHZAABkBdJbAAAsAAAkBdabBdNRAAAWBdPZAADgBdRfAAAmBdTlAACMBdZjBdWnAADmBdYhAADeAACOAAA6AAA-BdzXBdedAADEBdgZAABkBdyRBdjbAAAsBdljAAF6BdxfBdoTAABEBdwlBdrnAAH0BdthAAHyBdvpAAF-AACSAADOAAAGAAA0AAEoBewVBeRdBeMbBd5TAAAiBd7RAAAWBd9fAAAmBd_lAACMBeLjBeCXAAAsBeKpBeFZAAASBeHnAAAeBeJhAADoAACOAABAAAA6BeORAAAWBeQZAAASAAAkBeTRAAAWBepbBeWXAAAsBeYlAACMBeafAAAmBeojBenpBemTBefrAAD6BelZBekhBejnAACSAACiAACkAACwAAC4AABAAAA6BevXBeuZBetTAAAYAAG-AAAkAAA-BfIdBfHXBfGRBfFfBe2TAAAQBe4bAAAsBe6jAAFyBfElBe9ZAAASBe_nAAAeBfBhAACUBfDpAAF-AACSAADOAAAGAAA0AAEoBfMbBfLXAAAsAAEoBfgRBffXBfefBfdlBfSjAAFyBfcZBfbnBfWrAADcBfaTBfZhAACOAAGyAAG0AACiAACwAADOAAAGAAA-AAA0Bg3ZBf8PBf5TBfmVAAD8BfodAAASBfqbAADgBf4XBf3hBf2lBfvjAAHIBf1RBf0fBfznAACOAAHGAAAGAAA0AADOAAFkAAA-Bf7bAADgAAHABf-dAAASBg2bBg1XBgoTBgZhBgYnBgFrAADcBgXlBgQRBgJfAACOBgPVBgOjBgNpAACSAAFcAAFiAAAGBgWVBgVjBgUpAACSAAFcAAA6AAA0AAEEAACiBgnVBgcrAADcBgmjBgllBgkRBgjfBgipAABYAAFcAADwAACyAAEEAAFgAAFkBg0RBgzfBgylBgxVBgwjBgvpAABYAAFcAAFWAAFmAAEEAAAKAADUAADEAAEyBhnVBhMPBg7TAAD8BhLRBhKXBg_dAAA2BhJbBhIfBhHlBhGjBhFpAABYAAFYAAFWAAEmAAAKAAHAAAAUAAAyBhmdBhfbBhQTAAAiBheRBhdXBhUhAACUBhcfBhbjBhalBhZpAABYAAFYAAEmAAFWAAAKAAAUAAAyBhlXBhkRBhjTAAAQAAHAAAAkAAAUAACwAAFaBjuJBjTXBiCPBhtZAABkBiBRBhwTAABEBhyhAAHyBiAfBh_VBh-bBh3dAADEBh9jBh8lBh7pAABYAAFuAAIEAAEYAABOAAAaAAGWAAHuBiadBiXRBiGTAAAQBiIZAAASBiWVBiVbBiMhAACUBiUfBiTjBiSlBiRpAABYAAFuAAIEAAEYAAGWAABOAAAaBiZZAAASAAHuBjSZBjRbBjETBi1hBigrAADcBi0lBiznBisRBilfAACOBirVBiqjBippAACSAAEgAAFiAAAGBiyVBixjBiwpAACSAAEgAAA6AAA0AACiAADMBjDVBi4rAADcBjCjBjBlBjARBi_fBi-pAABYAAEgAAGWAAGaAADMAAEYAABGBjQRBjPfBjOVBjNjBjMlBjLpAABYAAEgAADMAAEcAAAaAAGYAAGcAABSAACwBjtZBjqPBjpTBjYRAABEBjoVBjnbBjcdAAASBjerAADcBjmhBjljBjkpBjjnAACSAAGgAABAAAA6AAGaAAA-AAA0AAGeBjsdAAASAABCAAHcAACGBnHLBl2JBk5NBkaVBkBXBj2ZAAAUBj-dBj5PAADEBj7RAAAWBj9bAAAsAAAkBkARAAAWAAHaBkZdBkYbBkFPAABSBkHlAACMBkJRAAAWBkXjBkMfAAAmBkWpBkPTAAAaBkRZAABOBkThAABGBkVnAABQAACOAABAAAA6AAA-AAAOBk0dBkzXBkePAADEBkyRBkhZAAAUBkjjAAF6BklbAAAsBkxfBkwlBkpTAAAKBkrhAACyBktnAACEBkvpAAF-AACSAADOAAAGAAA0AAEoBk4XBk3bAAAsAABuAAAOBlVdBlUPBk9XAADEBk_lAAEEBlTbBlSVBlDRAAGGBlFfAAGABlRjBlQpBlJTAAG0BlLZAACwBlNhAAGyBlPnAACiAACOAABAAAA6AAEoAAA-AACYBl1XBl0PBlZZAAAUBlzRBlylBltfBleTAAAKBlsVBlhhAACyBljnAACEBllrAADABlrbBlqjBlppAABYAABwAAB2AABuAACeBlxVBlwTAADUAAHgAAAGAAFqAAHaAACYAAAOBnGNBmddBmcPBmDVBl8bAABSBmCXBl_ZAACwBmBRAAA2AAAkAAA-BmFbAABSBmbRBmaXBmJjAAGMBmZrBmMpAAEgBmYfBmXlBmQTAAC4BmSZAACwBmUhAACkBmWnAACiAACSAADKAAAGAAB2AAA-AAA0AABoBm9VBm8PBm7bBmiZAABOBm0jBmlTAAAaBmzXBmylBmphAABGBmxRBmwfBmtnAABKBmvpAABYAABwAAHgAAHaAAFqAAAOBm6RBm5XBm4rAAB0AAB2AAAOAAA6AABuAABoBnFPBnEXBnDbBnCZAABOAAHeAABuAAAOAABoAACGBprJBoeNBnbPBnQdBnNXAADEBnPbAABSAAA-BnWVBnVXBnUbAAAsAABuAAAOBnaXBnZbAAAsAABuAAAOBn_VBn0bBnfXAAAsBnzdBnilAACMBnkRAAAWBnyjBnxZBnofAAAmBnwTBnvpBnuhBntnAACSAAE-AAE8AABAAADiAAFAAAA6AAAOBn2RAAAWBn-dBn9ZBn8TBn7XAAAYAAA-AADiAAAkAABuBoZdBoEbBoDXAAAsAAEoBoYRBoXXBoIjAAF6BoWlBoVTBoUfBoTrBoSZBoRhBoQnAACOAAHEAAHCAAGKAAB2AAAGAAD4AADOAAA-AAA0BodbBocXAAAsAAAOAABuBpqPBo5dBoiXAADEBo4VBo3bBomRAAGGBo2TBo1ZBoqfAAEGBo0jBozhBoulAAEEBoypBoxnAACSAAGgAABAAAGWAAA6AAHcAAGcAAA-AAEoBppXBpoZBpnbBpgjBpTVBpSlBpRpBpKRBpDfAABYBpJTBpIhBpHnAACSAADIAAGWAAGYBpQTBpPhBpOnAACSAADIAAGaAAGcAABwAAFqBpfRBpefBpdlBpcTBpbhBpanAACOAADIAABGAAAaAAFqAAAGAAA0BpmRBplfBpkrAADAAAB2AAFiAAA6AABuAADGAAAOAACYBrNNBrMPBqPdBp6VBpxbAABSBp5XBp0RAAA2Bp4TBp3ZAACKAAAkAADUAAA-Bp8bAABSBqORBqNXBqMTBqLlBqCjAAGMBqKfBqJhBqIZBqHnAACOAAHGAAFaAAFgAAAGAADOAAFmAAA-AAA0Bq5VBq4ZBq3bBqwjBqvlBquXBqlRBqafBqZpAABYAABwBqkTBqdrAAB0BqjhBqinBqhpAACSAABwAAFoAADwAAAKBqtTBqshBqrnBqqpAACSAABwAAFoAACyAADUAAAOAAFqBq2RBq1XBq0rAAB0AAB2AAAOAAA6AABuAAFsBrLZBrKXBrJbBrIRBrHfBrGlBrFTBrEhBrDnAACOAAFoAAFkAAFmAAFqAAAGAAA0AABuAAAOAAFaAABoAACGBuqLBtBJBsIZBrTXAAAUBsHTBrYNBrXVAAAaAAEoBrwdBrbPAACwBrdRAAAyBrvVBruHBrthBrifAAAKBrklAAEmBrsbBrrjBrqpBrpnAACSAAAoAABAAAA6AAA-AACWAACYAAA0BsGHBrzRAAAyBsFPBsEVBsDhBr4fAAAKBr6lAAEmBsCbBsBjBsApBr_nAACSAAAoAABAAAA6AAA-AACWAAA0AABCAAAOAABsBtAXBs_RBsONBsNVAAAWAAA8BsoPBsRdAADEBsnHBskfBsVTAAAKBsXhAACyBsjVBsilBsbnAACEBshbBsgjBsfpAABYAABeAABaAABiAAEKAAACBsmTAADUAABqAAASBs-HBsrTAADUBs9dBs8VBs7fBs6lBsxhAACyBsznAACEBs5bBs4jBs3pAABYAABeAABaAABiAAEKAABqAAACAAGsAACYAACAAAAMBupNBt2ZBtJVBtGXAAEuBtITAAAaAABsBtLbAABOBtxHBtwTBtfPBtQjAAEcBteXBtdRBtUdAACwBtcfBtbhBtalBtZnAACOAAGSAADOAADuAAAGAAA0AAA-BtvdBtuXBtthBtkjAAEYBtsRBtrfBtqlBtpnAACOAAGSAADOAAAGAAA0AAEQAAA-AAEyAAACBt1dBt0PAACwAABoAABuBuiHBuhVBugbBt7TAAAaBufXBuOPBuNRBuAdAAA2BuMfBuLjBuEhAABGBuKlBuHnAABKBuJpAABYAABeAAEKAABaAABqAAAABuedBudRBucfBubjBuUhAABGBualBuXnAABKBuZpAABYAABeAAEKAABaAABqAAAAAAEMAAAMAABiAAA8BuodBunPBumbAABSAABiAABoAAASAACGBwqJBwpNBvyXBvRPBu4VBuxdAADEBuzRAAAWBu3ZBu2TAAAYAAAAAACABu6dAADEBvOHBvNRBvMfBu_bAAAsBvLZBvCjAAFyBvKTBvJhBvIlBvHnAACOAAGSAADOAADuAAACAAA8AAAGAAA0BvQbAAAsAABuBvxHBvcVBvVRAAAWBvXbAAAsBvbZBvaTAAAYAAAAAAAkBvebAAAsBvwRBvvdBvuZBvtfBvkjAAFyBvsTBvrhBvqlBvpnAACOAAGSAADOAADuAAACAAAGAAA8AACqAAA0AAA4BwOdBwNVBwMbBv3PAABSBwLHBv6RAAAWBwKTBwJZBv-lAACIBwIjBwBfAAAmBwHhBwGpBwFnAACSAAAoAABAAACWAAA6AAAMAAAAAAA4AAA-AAEoBwoHBwnVBwmPBwTRAAAWBwlTBwkZBwXlAACIBwjbBwijBwbfAAAmBwhhBwgpBwfnAACSAAAoAABAAACWAAA6AAA-AAAMAAAAAACaAAEoAAAOAAD0AAAc"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 10) := [(8, 4, 0), (8, 4, 1), (8, 4, 2), (8, 5, 0), (8, 5, 1), (8, 5, 2), (8, 5, 3), (9, 4, 0), (9, 4, 1), (9, 4, 2), (9, 5, 0), (9, 5, 1), (9, 5, 2), (9, 5, 3)]

private theorem checkedTriangles : checkStrictTriangles 10 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 10 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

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

#print axioms checked_036
#print axioms checked_037

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 10 rows) :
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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor09
