module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedDonor08MaskWindow006

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [0, 0, 0, 0, 9, 9, 7, 63, 63, 63]

def facets : List Nat := [65, 66, 68, 130, 132, 145, 152, 161, 168, 258, 260, 273, 280, 289, 296, 514, 516, 529, 536, 545, 552]

def originalOrder : StrictOrder 10 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [129, 136, 144, 160], [257, 264, 272, 288], [130], [258]]

def witnesses000 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨43, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨30, ⟨[(6,1), (6,2), (7,1), (7,2)], [66]⟩⟩,
  .edge ⟨2600, ⟨[(7,0), (7,1), (8,0), (8,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨53, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨3120, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨3077, ⟨[(6,0), (6,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨166400, ⟨[(8,0), (8,1), (9,0), (9,1)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨166918, ⟨[(6,1), (6,2), (8,0), (8,2), (9,0), (9,1)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨199680, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨173062, ⟨[(6,1), (6,2), (8,0), (8,2), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨2563, ⟨[(6,0), (6,1), (8,0), (8,1)], [65]⟩⟩,
  .edge ⟨8744, ⟨[(7,0), (7,1), (8,0), (8,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨9221, ⟨[(6,0), (6,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨163880, ⟨[(7,0), (7,1), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨8840, ⟨[(7,0), (7,1), (8,0), (8,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨9360, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨139, ⟨[(6,0), (6,1), (7,0), (7,1)], [65]⟩⟩,
  .edge ⟨2614, ⟨[(6,1), (6,2), (7,0), (7,2), (8,0), (8,1)], [66]⟩⟩,
  .edge ⟨136336, ⟨[(4,0), (4,3), (7,0), (7,2), (8,2), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1542, ⟨[(6,1), (6,2), (8,1), (8,2)], [66]⟩⟩,
  .edge ⟨3216, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨2123, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,3)], [65]⟩⟩,
  .edge ⟨3152, ⟨[(4,0), (4,3), (7,2), (7,3), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨7440, ⟨[(4,0), (4,3), (7,2), (7,3), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1560, ⟨[(7,1), (7,2), (8,1), (8,2)], [130]⟩⟩,
  .edge ⟨560152, ⟨[(7,1), (7,2), (8,0), (8,2), (9,0), (9,1)], [130]⟩⟩,
  .edge ⟨98328, ⟨[(7,1), (7,2), (9,1), (9,2)], [130]⟩⟩,
  .edge ⟨592896, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨330752, ⟨[(4,0), (4,3), (8,0), (8,2), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨1121280, ⟨[(4,0), (4,3), (8,0), (8,2), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨1966560, ⟨[(7,4,0), (7,4,3), (7,5,0), (7,5,3), (9,4,0), (9,4,3), (9,5,0), (9,5,3)], [145]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨98310, ⟨[(6,1), (6,2), (9,1), (9,2)], [66]⟩⟩,
  .edge ⟨196656, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨196654, ⟨[(6,1), (6,2), (7,0), (7,1), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨557059, ⟨[(6,0), (6,1), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨560134, ⟨[(6,1), (6,2), (8,0), (8,2), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨196613, ⟨[(6,0), (6,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨3099, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨3118, ⟨[(6,1), (6,2), (7,0), (7,1), (8,0), (8,2)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨557096, ⟨[(7,0), (7,1), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨163843, ⟨[(6,0), (6,1), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨294952, ⟨[(4,0), (4,3), (7,0), (7,1), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1081448, ⟨[(4,0), (4,3), (7,0), (7,1), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨31200, ⟨[(7,4,0), (7,4,3), (7,5,0), (7,5,3), (8,4,0), (8,4,3), (8,5,0), (8,5,3)], [145]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨459024, ⟨[(4,0), (4,3), (7,2), (7,3), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨8707, ⟨[(6,0), (6,1), (8,0), (8,1)], [65]⟩⟩,
  .edge ⟨410115, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨196688, ⟨[(4,0), (4,3), (7,2), (7,3), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨135683, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨196752, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨196635, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨205318, ⟨[(6,1), (6,2), (8,0), (8,1), (9,0), (9,2)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨475654, ⟨[(4,0), (4,3), (6,1), (6,2), (8,1), (8,3), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨201222, ⟨[(4,0), (4,3), (6,1), (6,2), (8,1), (8,3), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨298008, ⟨[(4,0), (4,3), (7,1), (7,2), (8,0), (8,2), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨1088536, ⟨[(4,0), (4,3), (7,1), (7,2), (8,0), (8,2), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨198147, ⟨[(6,0), (6,1), (8,1), (8,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨205824, ⟨[(8,0), (8,2), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨476160, ⟨[(4,0), (4,3), (8,2), (8,3), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨201728, ⟨[(4,0), (4,3), (8,2), (8,3), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨99840, ⟨[(8,1), (8,2), (9,1), (9,2)], [258]⟩⟩,
  .edge ⟨559616, ⟨[(8,0), (8,1), (9,0), (9,1)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨607232, ⟨[(5,0), (5,3), (8,2), (8,3), (9,0), (9,2)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨590096, ⟨[(5,0), (5,3), (7,2), (7,3), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨131147, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,3)], [65]⟩⟩,
  .edge ⟨524555, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [65]⟩⟩,
  .edge ⟨196686, ⟨[(4,0), (4,3), (6,1), (6,2), (7,1), (7,3), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨590094, ⟨[(5,0), (5,3), (6,1), (6,2), (7,1), (7,3), (9,0), (9,2)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨196750, ⟨[(6,1), (6,2), (7,0), (7,1), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨198216, ⟨[(4,0), (4,3), (7,1), (7,3), (8,1), (8,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨591624, ⟨[(5,0), (5,3), (7,1), (7,3), (8,1), (8,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨198280, ⟨[(7,0), (7,1), (8,1), (8,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨557110, ⟨[(6,1), (6,2), (7,0), (7,2), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨6411, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,3)], [65]⟩⟩,
  .edge ⟨296963, ⟨[(4,0), (4,3), (6,0), (6,1), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨1087491, ⟨[(4,0), (4,3), (6,0), (6,1), (9,1), (9,3)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨2133, ⟨[(4,0), (4,3), (6,0), (6,2), (7,2), (7,3)], [65]⟩⟩,
  .edge ⟨6421, ⟨[(4,0), (4,3), (6,0), (6,2), (7,2), (7,3)], [65]⟩⟩,
  .edge ⟨2589, ⟨[(6,0), (6,2), (7,1), (7,2), (8,0), (8,1)], [65]⟩⟩,
  .edge ⟨149, ⟨[(6,0), (6,2), (7,0), (7,2)], [65]⟩⟩,
  .edge ⟨557085, ⟨[(6,0), (6,2), (7,1), (7,2), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨296989, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,2), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨1087517, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,2), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨2632, ⟨[(4,0), (4,3), (7,1), (7,3), (8,0), (8,1)], [129, 136, 144, 160]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨6920, ⟨[(4,0), (4,3), (7,1), (7,3), (8,0), (8,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨297472, ⟨[(4,0), (4,3), (8,0), (8,1), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨1088000, ⟨[(4,0), (4,3), (8,0), (8,1), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨198184, ⟨[(7,0), (7,1), (8,1), (8,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨2710, ⟨[(6,1), (6,2), (7,0), (7,2), (8,0), (8,1)], [66]⟩⟩,
  .edge ⟨2646, ⟨[(4,0), (4,3), (6,1), (6,2), (7,2), (7,3), (8,0), (8,1)], [66]⟩⟩,
  .edge ⟨6934, ⟨[(4,0), (4,3), (6,1), (6,2), (7,2), (7,3), (8,0), (8,1)], [66]⟩⟩,
  .edge ⟨4648, ⟨[(4,0), (4,3), (7,0), (7,1), (8,1), (8,3)], [129, 136, 144, 160]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨297990, ⟨[(4,0), (4,3), (6,1), (6,2), (8,0), (8,2), (9,1), (9,3)], [66]⟩⟩,
  .edge ⟨1088518, ⟨[(4,0), (4,3), (6,1), (6,2), (8,0), (8,2), (9,1), (9,3)], [66]⟩⟩,
  .edge ⟨8459, ⟨[(5,0), (5,3), (6,0), (6,1), (7,1), (7,3)], [65]⟩⟩,
  .edge ⟨18699, ⟨[(6,0), (6,1), (7,1), (7,3), (8,0), (8,3)], [65]⟩⟩,
  .edge ⟨101379, ⟨[(6,0), (6,1), (8,0), (8,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨172544, ⟨[(8,0), (8,1), (9,0), (9,1)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨168448, ⟨[(4,0), (4,3), (8,1), (8,3), (9,0), (9,1)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨3214, ⟨[(6,1), (6,2), (7,0), (7,1), (8,0), (8,2)], [66]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨3150, ⟨[(4,0), (4,3), (6,1), (6,2), (7,1), (7,3), (8,0), (8,2)], [66]⟩⟩,
  .edge ⟨7438, ⟨[(4,0), (4,3), (6,1), (6,2), (7,1), (7,3), (8,0), (8,2)], [66]⟩⟩,
  .edge ⟨101512, ⟨[(7,0), (7,1), (8,0), (8,2), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨101448, ⟨[(4,0), (4,3), (7,1), (7,3), (8,0), (8,2), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨105736, ⟨[(4,0), (4,3), (7,1), (7,3), (8,0), (8,2), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨4662, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,2), (8,1), (8,3)], [66]⟩⟩,
  .edge ⟨589851, ⟨[(6,0), (6,1), (7,1), (7,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨329755, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,2), (9,2), (9,3)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1120283, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨165424, ⟨[(7,0), (7,2), (8,1), (8,2), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨165381, ⟨[(6,0), (6,2), (8,1), (8,2), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨5157, ⟨[(4,0), (4,3), (6,0), (6,2), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨592408, ⟨[(7,1), (7,2), (8,0), (8,1), (9,0), (9,2)], [130]⟩⟩,
  .edge ⟨330264, ⟨[(4,0), (4,3), (7,1), (7,2), (8,0), (8,1), (9,2), (9,3)], [130]⟩⟩,
  .edge ⟨1120792, ⟨[(4,0), (4,3), (7,1), (7,2), (8,0), (8,1), (9,2), (9,3)], [130]⟩⟩,
  .edge ⟨9264, ⟨[(7,0), (7,2), (8,0), (8,2)], [129, 136, 144, 160]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨592390, ⟨[(6,1), (6,2), (8,0), (8,1), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨330246, ⟨[(4,0), (4,3), (6,1), (6,2), (8,0), (8,1), (9,2), (9,3)], [66]⟩⟩,
  .edge ⟨1120774, ⟨[(4,0), (4,3), (6,1), (6,2), (8,0), (8,1), (9,2), (9,3)], [66]⟩⟩,
  .edge ⟨98451, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨100435, ⟨[(4,0), (4,3), (6,0), (6,1), (7,2), (7,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨104723, ⟨[(4,0), (4,3), (6,0), (6,1), (7,2), (7,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨101008, ⟨[(7,0), (7,2), (8,0), (8,1), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1581, ⟨[(6,0), (6,2), (7,0), (7,1), (8,1), (8,2)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨100944, ⟨[(4,0), (4,3), (7,2), (7,3), (8,0), (8,1), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨105232, ⟨[(4,0), (4,3), (7,2), (7,3), (8,0), (8,1), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨557192, ⟨[(7,0), (7,1), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨98445, ⟨[(6,0), (6,2), (7,0), (7,1), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨559176, ⟨[(4,0), (4,3), (7,1), (7,3), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨100429, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨563464, ⟨[(4,0), (4,3), (7,1), (7,3), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨104717, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,3), (9,1), (9,2)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨589829, ⟨[(6,0), (6,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨329733, ⟨[(4,0), (4,3), (6,0), (6,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1120261, ⟨[(4,0), (4,3), (6,0), (6,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1587, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨168966, ⟨[(4,0), (4,3), (6,1), (6,2), (8,2), (8,3), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨163894, ⟨[(6,1), (6,2), (7,0), (7,2), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨8469, ⟨[(5,0), (5,3), (6,0), (6,2), (7,2), (7,3)], [65]⟩⟩,
  .edge ⟨18709, ⟨[(6,0), (6,2), (7,2), (7,3), (8,0), (8,3)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨100869, ⟨[(6,0), (6,2), (8,0), (8,1), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨5166, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,1), (8,2), (8,3)], [66]⟩⟩,
  .edge ⟨100912, ⟨[(7,0), (7,2), (8,0), (8,1), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨589872, ⟨[(7,0), (7,2), (9,0), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨163912, ⟨[(4,0), (4,3), (7,1), (7,3), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨557320, ⟨[(5,0), (5,3), (7,1), (7,3), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨574470, ⟨[(5,0), (5,3), (6,1), (6,2), (8,2), (8,3), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨98355, ⟨[(6,0), (6,1), (7,0), (7,2), (9,1), (9,2)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨573952, ⟨[(5,0), (5,3), (8,1), (8,3), (9,0), (9,1)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨443416, ⟨[(4,0), (4,3), (7,1), (7,2), (8,2), (8,3), (9,0), (9,1)], [130]⟩⟩,
  .edge ⟨173080, ⟨[(7,1), (7,2), (8,0), (8,2), (9,0), (9,1)], [130]⟩⟩,
  .edge ⟨168984, ⟨[(4,0), (4,3), (7,1), (7,2), (8,2), (8,3), (9,0), (9,1)], [130]⟩⟩,
  .edge ⟨475672, ⟨[(4,0), (4,3), (7,1), (7,2), (8,1), (8,3), (9,0), (9,2)], [130]⟩⟩,
  .edge ⟨205336, ⟨[(7,1), (7,2), (8,0), (8,1), (9,0), (9,2)], [130]⟩⟩,
  .edge ⟨201240, ⟨[(4,0), (4,3), (7,1), (7,2), (8,1), (8,3), (9,0), (9,2)], [130]⟩⟩,
  .edge ⟨101416, ⟨[(7,0), (7,1), (8,0), (8,2), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨98349, ⟨[(6,0), (6,2), (7,0), (7,1), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨1683, ⟨[(6,0), (6,1), (7,0), (7,2), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨132691, ⟨[(4,0), (4,3), (6,0), (6,1), (7,2), (7,3), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨395027, ⟨[(4,0), (4,3), (6,0), (6,1), (7,2), (7,3), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨163926, ⟨[(4,0), (4,3), (6,1), (6,2), (7,2), (7,3), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨426262, ⟨[(4,0), (4,3), (6,1), (6,2), (7,2), (7,3), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨163990, ⟨[(6,1), (6,2), (7,0), (7,2), (9,0), (9,1)], [66]⟩⟩,
  .edge ⟨427792, ⟨[(4,0), (4,3), (7,2), (7,3), (8,1), (8,2), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨165456, ⟨[(4,0), (4,3), (7,2), (7,3), (8,1), (8,2), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨165520, ⟨[(7,0), (7,2), (8,1), (8,2), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨541187, ⟨[(5,0), (5,3), (6,0), (6,1), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨541701, ⟨[(5,0), (5,3), (6,0), (6,2), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨132685, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,3), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨526093, ⟨[(5,0), (5,3), (6,0), (6,2), (7,1), (7,3), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨1677, ⟨[(6,0), (6,2), (7,0), (7,1), (8,1), (8,2)], [65]⟩⟩,
  .edge ⟨136197, ⟨[(4,0), (4,3), (6,0), (6,2), (8,2), (8,3)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨131157, ⟨[(4,0), (4,3), (6,0), (6,2), (7,2), (7,3)], [65]⟩⟩,
  .edge ⟨393493, ⟨[(4,0), (4,3), (6,0), (6,2), (7,2), (7,3)], [65]⟩⟩,
  .edge ⟨410141, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,2), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨8733, ⟨[(6,0), (6,2), (7,1), (7,2), (8,0), (8,1)], [65]⟩⟩,
  .edge ⟨135709, ⟨[(4,0), (4,3), (6,0), (6,2), (7,1), (7,2), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨589870, ⟨[(6,1), (6,2), (7,0), (7,1), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨558864, ⟨[(5,0), (5,3), (7,2), (7,3), (8,1), (8,2), (9,0), (9,1)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨410651, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,2), (8,2), (8,3)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨9243, ⟨[(6,0), (6,1), (7,1), (7,2), (8,0), (8,2)], [65]⟩⟩,
  .edge ⟨136219, ⟨[(4,0), (4,3), (6,0), (6,1), (7,1), (7,2), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨163869, ⟨[(6,0), (6,2), (7,1), (7,2), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨1131520, ⟨[(8,2), (8,3), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨345088, ⟨[(8,2), (8,3), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 10) := [
  .triangle ⟨1996800, ⟨[(8,4,0), (8,4,3), (8,5,0), (8,5,3), (9,4,0), (9,4,3), (9,5,0), (9,5,3)], [273]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1081608, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨295176, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨115976, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1081416, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨294984, ⟨[(7,1), (7,3), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨115784, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1119232, ⟨[(8,2), (8,3), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨332800, ⟨[(8,2), (8,3), (9,2), (9,3)], [257, 264, 272, 288]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨103496, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨103688, ⟨[(7,1), (7,3), (8,2), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨107523, ⟨[(6,0), (6,1), (8,0), (8,2), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨1098240, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨311808, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨1114192, ⟨[(7,2), (7,3), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨115280, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨327760, ⟨[(7,2), (7,3), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨107013, ⟨[(6,0), (6,2), (8,0), (8,1), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨1114384, ⟨[(7,2), (7,3), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨115472, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨327952, ⟨[(7,2), (7,3), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1085952, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨102992, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨299520, ⟨[(8,1), (8,3), (9,1), (9,3)], [257, 264, 272, 288]⟩⟩,
  .edge ⟨103184, ⟨[(7,2), (7,3), (8,1), (8,3), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨17488, ⟨[(7,2), (7,3), (8,2), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1082960, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨296528, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨17680, ⟨[(7,2), (7,3), (8,2), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1083152, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨296720, ⟨[(7,2), (7,3), (8,1), (8,2), (9,1), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨5200, ⟨[(7,2), (7,3), (8,2), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨5392, ⟨[(7,2), (7,3), (8,2), (8,3)], [129, 136, 144, 160]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨558597, ⟨[(6,0), (6,2), (8,1), (8,2), (9,0), (9,1)], [65]⟩⟩,
  .edge ⟨16968, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1115720, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨329288, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨329480, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨17160, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨1115912, ⟨[(7,1), (7,3), (8,1), (8,2), (9,2), (9,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨4680, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 136, 144, 160]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨4872, ⟨[(7,1), (7,3), (8,1), (8,3)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨591363, ⟨[(6,0), (6,1), (8,1), (8,2), (9,0), (9,2)], [65]⟩⟩,
  .edge ⟨1098776, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨312344, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨1086488, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨300056, ⟨[(7,1), (7,2), (8,2), (8,3), (9,1), (9,3)], [130]⟩⟩,
  .edge ⟨294947, ⟨[(4,0), (4,3), (6,0), (6,1), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨1081443, ⟨[(4,0), (4,3), (6,0), (6,1), (9,1), (9,3)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨4643, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨16995, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,3)], [65]⟩⟩,
  .edge ⟨107056, ⟨[(7,0), (7,2), (8,0), (8,1), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨327717, ⟨[(4,0), (4,3), (6,0), (6,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1114213, ⟨[(4,0), (4,3), (6,0), (6,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨102949, ⟨[(4,0), (4,3), (6,0), (6,2), (8,1), (8,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨115301, ⟨[(4,0), (4,3), (6,0), (6,2), (8,1), (8,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨327726, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,1), (9,2), (9,3)], [66]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨1114222, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,1), (9,2), (9,3)], [66]⟩⟩,
  .edge ⟨8758, ⟨[(6,1), (6,2), (7,0), (7,2), (8,0), (8,1)], [66]⟩⟩,
  .edge ⟨17014, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,2), (8,1), (8,3)], [66]⟩⟩,
  .edge ⟨166936, ⟨[(7,1), (7,2), (8,0), (8,2), (9,0), (9,1)], [130]⟩⟩,
  .edge ⟨1131032, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [130]⟩⟩,
  .edge ⟨1118744, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [130]⟩⟩,
  .edge ⟨344600, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [130]⟩⟩,
  .edge ⟨332312, ⟨[(7,1), (7,2), (8,1), (8,3), (9,2), (9,3)], [130]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨17509, ⟨[(4,0), (4,3), (6,0), (6,2), (8,2), (8,3)], [65]⟩⟩,
  .edge ⟨9262, ⟨[(6,1), (6,2), (7,0), (7,1), (8,0), (8,2)], [66]⟩⟩,
  .edge ⟨17518, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,1), (8,2), (8,3)], [66]⟩⟩,
  .edge ⟨107560, ⟨[(7,0), (7,1), (8,0), (8,2), (9,1), (9,2)], [129, 136, 144, 160]⟩⟩,
  .edge ⟨200974, ⟨[(4,0), (4,3), (6,1), (6,2), (7,1), (7,3), (9,0), (9,2)], [66]⟩⟩,
  .edge ⟨199192, ⟨[(7,1), (7,2), (8,0), (8,1), (9,0), (9,2)], [130]⟩⟩,
  .edge ⟨329251, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,2), (9,2), (9,3)], [65]⟩⟩,
  .edge ⟨1115747, ⟨[(4,0), (4,3), (6,0), (6,1), (8,1), (8,2), (9,2), (9,3)], [65]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 10) := [
  .edge ⟨103459, ⟨[(4,0), (4,3), (6,0), (6,1), (8,2), (8,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨115811, ⟨[(4,0), (4,3), (6,0), (6,1), (8,2), (8,3), (9,1), (9,2)], [65]⟩⟩,
  .edge ⟨296485, ⟨[(4,0), (4,3), (6,0), (6,2), (8,1), (8,2), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨1082981, ⟨[(4,0), (4,3), (6,0), (6,2), (8,1), (8,2), (9,1), (9,3)], [65]⟩⟩,
  .edge ⟨294966, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,2), (9,1), (9,3)], [66]⟩⟩,
  .edge ⟨1081462, ⟨[(4,0), (4,3), (6,1), (6,2), (7,0), (7,2), (9,1), (9,3)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 10) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 10 := ⟨facets, fixedBlockers.toArray, "A3kHAWlfAGQTAB_JAAGVAAAwAAIhAAA0ABIXAAnBAAMDAAAUAAkZAAPFAACcAARNAACmAATRAACoAAVLAAAEAAXjAAAMAAZlAACqAAjdAAcpAACsAAenAAB6AAiPAAhbAAAcAAByAAA8AAB0AAmlAACqAAGCABFZAAqLAAAEAAsNAACmAAuRAACoABAFAAxjAAAMAAzlAACqAA_dAA2pAACsAA4nAAB6AA-PAA7DAAACAA9bAAAcAAByAAA8AAB0ABEdABDjAAAMAABIAAH0ABHjAAAMAAB2ABkBABjjABMDAABQABOZAADEABilABRFAAFsABhpABUNAAEgABWdAAGKABgnABZLAAAaABbRAAEiABdPAAD8ABfbAADCAABWAAA2AAA6AAA4AAAQAB-FABpZABojAADEAAAQAB9jAB8lABtLAAAaABvdAAGMAB7pAByNAAEgAB0RAAF0AB6nAB3PAAD8AB5bAADCAABWAAA2AAA6AAA4AAAQAAAKAEDVACChAAB4AC-BACJDACGLAAAAACIjAABQAABAACjLACgNACNFAAD2ACPlAABSACfRACSZAAC2ACUnAABOACWjAAAaACYpAABUACaXAAAEACcdAAG2ACebAAAWAAFyAAGaACilAABSAAGSAC9jACmNAAEgACqRACpnAAEiAAEeAC8nACtFAADcAC7lACwXAAAMAC6pACzZAADEAC1dAAEoAC3PAAD8AC5bAADCAABWAAGOAAGSAAB-AABAADwFADXNADCXAACmADULADFZAAC2ADHlAABSADTRADKdAAG2ADMjAAAaADOpAABUADQnAABOADSbAAAWAAFyAAGaADWjAAEgAABAADvjADaXAAAMADcLAAAaADiRADfZAADEADhnAAEiAAEeADunADtlADmZAADEADodAAEoADqbAADCADsPAAD8AABWAAGSAAB-AABeAD-NAD9LAD4RAD1XAAAEAD3lAABSAAEKAD6XAAAEAD8lAABSAAEKAAAGAECjAEBLAAAaAAAGAABIAFPXAFCZAEnBAEIDAAAUAEghAELFAAEYAENNAACmAEPRAACoAERLAAAEAEfdAEUlAACqAEWpAACsAEYjAAAMAEanAAB6AEePAEdbAAAcAADmAAA8AAGkAEiNAACmAEkRAACoAEmjAAAMAABeAEpNAACmAErRAACoAE_hAEuLAAAEAE-FAExjAAAMAE9dAE0lAACqAE2pAACsAE4nAAB6AE8PAE7bAAAcAADmAAA8AAGkAAAGAFBjAAAMAABeAFMhAFJBAFGDAAAUAFINAACmAAGwAFLNAACmAAGwAFOjAAAMAAB2AGHhAFsBAFrLAFUDAAAAAFWZAAC2AFqNAFpRAFaFAAE4AFclAABSAFepAABUAFgjAAAaAFoPAFjnAABOAFlbAAAWAFndAAG2AAFyAAAkAAAuAAAsAAAIAGGFAFxZAFwLAAC2AAAIAGFNAGELAGDRAF2jAAAaAF4lAABSAF6nAABOAF8pAABUAGCPAF_bAAAWAGBdAAG2AAFyAAAkAAAuAAAIAAAsAAAKAGLZAGKjAADEAAAQAGPjAGONAAEgAAAsAAAQAQ0VAJrJAGUhAAA0AI0BAHRDAGYFAAACAGaXAABKAGcjAABQAGeLAAAAAGsRAGhnAABEAGjZAAGyAGlbAAC8AGndAAGqAGplAAF2AGrpAAF0AAFyAG8NAGvZAAGwAGxdAAGkAGzPAAAgAG1bAAFoAG3lAAF8AG5nAABEAG7pAAF6AAFyAG-PAAAgAHGZAHBlAAHOAHDpAAHMAHFnAABEAAA8AHIbAAFoAHQdAHLlAAHKAHNnAABEAHPpAAHIAAA8AABWAILFAHUXAAAKAHWjAAFsAHYLAAAGAHmRAHbdAAGqAHdZAAGyAHfbAAAYAHhnAACgAHjlAAF2AHlpAAF0AAFyAH2NAHpdAAGkAHrZAAGwAHtPAACeAHvbAAAYAHxlAAF8AHznAACgAH1pAAF6AAFyAH4PAACeAIAdAH7nAACgAH9lAAHKAH_pAAHIAAA8AIIZAIDlAAHOAIFnAACgAIHpAAHMAAA8AIKbAAAYAABWAIfXAIOjAAHqAIeZAIRRAAAuAITNAAAsAIVlAABsAIXpAABuAIZLAAAIAIbPAAAoAIdnAAAyAAA8AABqAIzlAIiZAAHOAIyjAIldAAEqAInLAAAaAIpNAAEgAIrRAAF2AItbAAEsAIxPAIwnAAD8AADoAABWAABqAADqAJQXAI3jAAHqAI7DAI6FAAACAABIAJPZAI-lAABsAJAnAAAyAJOdAJDpAABuAJFNAAAsAJNFAJIRAAAuAJKLAAAIAJMPAAAoAAA8AABIAABcAABgAJqDAJTFAAACAJplAJWZAAHOAJYLAABSAJaNAAF8AJopAJdRAAF0AJfdAAHIAJjPAJinAAD8AAEIAJnbAJmjAAEsAABIAABWAAEMAAEKAAAUANDhALGDAJvFAAA-AKpBAJyXAADAAJ0LAAAAAKERAJ3nAABEAJ5jAABQAJ7ZAAGGAJ9dAAF4AJ_bAAC8AKBlAAF2AKDpAAF0AAFyAKGjAABQAKUNAKJdAAF-AKLZAAGEAKNnAABEAKPbAAGIAKRlAAF8AKTpAAF6AAFyAKWnAABEAKYPAAAgAKglAKbZAAGCAKddAAFwAKfbAAGIAABWAKopAKjZAAGAAKlbAAGIAKndAAFuAABWAAA8AKvXAKsNAADOAKujAAAQAAFYALFNALCRAKzlAAF2AK1pAAF0AK3ZAAGEAK5dAAF4ALBLAK8jAAAaAK-nAABOALAbAAH6AAFyAAAGALEdAAF-AAEWAACYAL0XALdBALKFAAAKALMLAAE2ALcZALPNAADOALRRAADQALTjAAAQALVlAAA4ALXpAAA6ALZnAAA2ALbPAADMAAA8AADSALfLAAE2ALzZALiNAADOALkRAADQALydALnjAAAQALxFALqlAAA4ALspAAA6ALunAAA2ALwPAADMAAA8AAAGAAHWAAHUANCBAMvFAL4LAAE4AMIdAL7nAAB8AL9jAABIAL_NAAF-AMBRAAF4AMDlAAFwAMFpAAFuAMHPAAD-AAA8AMYZAMLjAABIAMNRAAGGAMPNAAGEAMRPAAD-AMTlAAGCAMVnAAEIAMXpAAGAAAA8AMajAABIAMcnAAEIAMebAAAYAMmlAMhNAAF8AMjRAAF2AMlPAAD-AABWAMupAMpNAAF6AMrPAAD-AMtRAAF0AABWAAFyANBLANANAMzlAABSAM1pAABUAM3jAAAaAM5nAABOAM7ZAAGEAM9dAAF-AM_bAAH6AAFyAACyAAAiAAAUAOLDANKBANHLAAAAANJjAABQAABAAN8FANjLANgNANPXAABMANRjAAAaANTlAABSANfRANWnAABOANYpAABUANaZAAEaANcbAAH2ANedAAH4AAFyAABYANijAAAaAABeAN7jANmXAAAOANoNAAEgANsRANrnAAEiAAEeAN6nAN5lAN4pANxPAAD8ANzZAAEQAN1bAAASAN3dAAEkAABWAAGOAAGSAAB-AABAAOGNAODRAOCLAOBnAABOAAEIAAAGAOFjAAEgAABIAOKjAOJLAAAaAAAGAABIAP7FAPGBAOpNAOiLAORnAABOAOhRAOUjAAAaAOWlAABSAOYpAABUAOaXAAAKAOcZAADeAOebAAAYAOgdAAH0AAFyAAB-AOonAOlRAAEiAOnjAAEgAABAAAEeAOxRAOsnAAEiAOwjAOvLAAAaAAEeAABeAPFjAO0LAAAaAPEnAPDlAPCpAO5XAAAKAO7PAAD8AO9ZAAFWAO_bAAAYAPBdAAFOAABWAAGOAAGSAAB-AABeAPiNAPNnAPKLAABOAPMjAAEgAABAAPhLAPQjAAAaAPSlAABSAPgRAPVpAABUAPfdAPePAPdXAPcZAPbbAABWAABaAABgAAAUAABiAABcAABYAAEeAPmLAPljAAAaAABeAP6jAPrRAPqnAAEiAAEeAP5nAP4lAP3pAP2XAP1ZAP0bAPzdAAFyAAHWAABaAAHUAAAUAAGOAAGSAAB-AABAAQvBAQWLAQTNAQAjAAAaAQClAABSAQSRAQFnAABOAQHpAABUAQRXAQQPAQPZAQObAQNdAABWAABoAABmAABqAABiAADoAABYAQVjAAAaAABeAQaNAQZjAAEgAABAAQuXAQtjAQgRAQfnAAEiAAEeAQsnAQrlAQqpAQpZAQobAQndAAFyAAHoAAHmAADSAAGOAAGSAAB-AABAAAAiAQzLAQyjAAAaAABIAAAGAS8hAQ3JAAA0AR5BARcDAQ7LAAAAARbXARGRAQ_nAABEARBNAAAqARDFAAA-ARFZAACSAAGwARINAAAqARKFAAA-ARaZARNPAAAgARZbARYdARRjAABQARTlAACUARVnAABEARXpAACWAAA8AAGkAAAeAAGwAAAIAR4FARfLAAE4AR3XARiNAAECARmRARlZAAEGAAGwAR2ZARpPAAD-AR1bAR0dARtjAABIARvlAAEKARxnAAEIARzpAAEMAAA8AAGkAAAeAAGwAAAIAAAmASXFAR8DAAA-ASWLASTNASAjAAAaASClAABSASSRASFnAABOASHpAABUASRPASQdASPXASOZASNbAABWAABaAABgAAAUAABcAAE6AAE-ASVjAAAaAAE8AAEOAS7LAS2NASvRAScnAABOASuDASflAABSAShpAABUASjjAAAaAStPASsXASrZASqbASpdAABWAAFOAAAYAAFWAAAKAACeAAAmAS1XASyjAAAaAS0lAABSAAFaAAAKAS6XAS5jAAAaAAFYAAAKAAAGAUkJATxBATYDATBjAABQATXXATElAACUATGnAABEATWdATVZATKFAAACATMRAACSATONAAAqATQLAAAAATSPAAAgATUpAACWAAA8AAB2AAB0AAAQATwFATbjAAFsATvXATelAACiATgnAACgATudATtZATkRAACaATmNAACYAToLAAAGATqPAACeATspAACkAAA8AAB2AAB0AAAQAAAmAULFAT0DAAACAUKjAUJnAT4LAAAaAUIlAT7NAAEgAUHpAT-RAAEiAUGXAUFZAUEbAUDdAAFyAAHWAABaAAHUAAAUAAICAAIAAAHGAABwAUjjAUinAUPLAAAaAUhlAUSNAAEgAUgpAUVRAAEiAUfDAUeXAUdZAUcbAUbdAAFyAAH0AAAYAADeAAAKAAAmAAHcAAHaAAEIAABIAVoBAU3DAUsNAUpjAABQAUrXAAAqAAAQAU0RAUzXAUwnAABEAUylAACUAAGSAAAsAU2jAABQAABeAVPNAU6jAAEgAU8lAAF8AVOXAVNRAVAnAAEAAVMdAVLZAVKLAVFpAABUAVJbAVIPAABWAABiAAByAABAAAB2AAB0AABYAAAQAVnXAVmjAVXRAVULAAAaAVWnAAEiAAEeAVldAVaLAAAaAVkZAVjnAVibAVhlAVgpAAFyAAGOAAGSAADmAAB-AAGwAAGkAABeAAAsAWgFAWFjAVsNAAEgAVuLAAAaAWEDAV1RAV0XAVznAAEiAAEeAAAIAWDXAWCdAWBZAWAnAV_lAV-pAV9bAAFyAADmAAGOAAGSAAB-AAGwAAGkAAAIAAEOAWfDAWKlAWJNAAF8AABeAWeRAWdNAWcXAWPnAAEAAWbdAWaLAWTpAABUAWZZAWYPAWXbAABWAAByAABiAAB2AABAAAB0AAAQAABeAABYAABwAWkjAWjLAAAaAAAGAABIAnRTAeGDAZ_BAYGJAWrVAAAwAXlhAWuFAAACAWwXAAAUAWyjAABkAXARAW1nAAB-AW3ZAAHEAW5bAABaAW7dAAG-AW9lAAGaAW_pAAGWAAFyAXCLAAAAAXQNAXFdAAG2AXHZAAHCAXJbAABaAXLlAAGSAXNnAADUAXPpAAGOAAFyAXSPAAAgAXadAXVnAADUAXXlAAHwAXZpAAHsAAA8AXiZAXdlAAHyAXfnAADUAXhpAAHuAAA8AXkbAABaAABWAXnXAAAUAXtZAXqLAAAAAXsjAABgAAAQAXvbAABaAYFjAX0dAXzlAABcAAA4AYElAYDpAX4FAAACAYCnAX7LAAAAAX9NAACAAX_PAAAgAYBRAACCAABWAAA2AAA6AAA4AAAQAZsVAZDhAYKFAAAmAYMjAABwAYOXAAAUAYQLAAAAAYeRAYTnAACCAYVZAAHEAYXbAABaAYZdAAG-AYblAAG8AYdpAAHAAAFyAYqdAYhnAAB8AYjNAAG2AYlPAAAgAYnlAAFwAYppAAFuAAA8AY2NAYtZAAHCAYvbAABaAYxlAAG6AYznAAHGAY1pAAG4AAFyAY4PAAAgAZAZAY7lAAGCAY9nAAHGAY_pAAGAAAA8AZCbAABaAABWAZFLAAAAAZTRAZIXAAAUAZSjAZLFAAAmAZNNAACAAZPbAABaAZRnAACCAAEeAABAAZXNAZWjAACAAABAAZrjAZaFAAAmAZqlAZpnAZedAABcAZopAZhPAAAgAZjXAAAUAZlZAABgAZnbAABaAABWAAGOAAB-AAGSAABAAZyhAZvXAAAUAZxLAAAAAAAIAZ0XAAAUAZ4ZAZ3LAAAAAAAIAZ-RAZ9jAZ8NAACAAAAsAAAQAAAuAcDhAaiJAaDVAAAwAaFFAAACAadZAacXAaJjAAE0AaLRAACoAaNNAACmAaPLAAAEAaRlAADiAaTpAADkAaVnAADgAabdAaaPAaZbAAAcAAAYAAA8AAFOAAAKAahjAagXAAH-AAAKAAFWAbIVAalFAAAmAa7NAaoZAAHCAaqXAACmAa6RAatdAAG2AavjAACKAaxlAAG6AazpAAG4Aa5LAa2bAAAWAa4nAACMAAFyAAAGAACaAbDRAbCXAa_ZAACoAbBjAAAQAAFYAACYAbHXAbGjAAAQAAFYAACYAb6FAbhLAbMZAAC2AbgNAbPXAAAEAbRjAABCAbfRAbePAbVbAAAWAbXdAAG2AbZnAACGAbblAAHiAbdpAAHkAAFyAAAkAAAuAAGwAb5XAb2ZAblRAACoAbnNAACmAb1bAbqjAABmAb0dAbtPAAAcAbvlAADqAbxnAADoAbzpAADsAAA8AAGkAADmAb4NAACmAAGwAAAIAcCXAb_ZAb-LAAAEAAAGAcBLAAAEAAAGAAAKAcvVAcGJAAAwAcIFAAAmAcuLAcjRAceNAcNZAAC2AcPXAAAEAcdPAcSbAAAWAcUdAAG2AccjAcblAcanAcZpAAA8AAEMAAEIAAEKAABIAACeAcijAchXAAAEAACYAABIAcpNAcmXAAAEAcoZAAC2AACaActjAcsXAAAEAACYAABIAAAGAdRJAcyFAAACAdQXAdLZAdGdAc3LAAAEAc5NAACmAc7RAACoAdFbAdEjAdDlAdCnAdBpAAFyAAHcAAEIAAHaAABIAAAYAdILAAAEAdKNAACmAAH0AdPjAdOLAAAEAADeAABIAAAKAdtXAdoZAdVRAACoAdXLAAAEAdZNAACmAdnFAdmjAdldAdkbAdjlAdinAdhpAAFyAAGOAAB-AAGSAADmAAGkAABAAAAGAdsjAdrNAACmAAGwAAB2AeFFAdyZAdxNAAHCAAAsAeEjAeDRAeCNAd3dAAG2AeBlAeApAd_LAd-PAd9nAAA8AAA2AAAoAAAIAAA6AAA4AAAsAAAuAAAQAAAKAkShAgFJAeKVAAAwAe2jAeNXAAH-AejBAeQFAABIAeSZAAE0AeilAeVdAAEwAeXRAABYAeZNAABeAehnAecLAABAAeePAABiAegbAAEyAABWAABGAAC4Ae1lAemZAAE0AeodAAEwAe0FAerRAABYAetNAABeAevLAABAAexPAABiAezbAAEyAABWAAAKAACUAfuFAftBAe6XAACcAe8LAAAGAfKRAe_ZAAHEAfBbAAEUAfDdAAG-AfFnAAB-AfHlAAGaAfJpAAGWAAFyAfYNAfNZAAHCAfPdAAG2AfRbAAFeAfTlAAGSAfVnAAEIAfXpAAGOAAFyAfaPAACeAfiZAfdlAAHyAffpAAHuAfhnAAEIAAA8AfkbAAFeAfsdAfnlAAHwAfpnAAEIAfrpAAHsAAA8AABWAABQAgEXAgDZAfyRAACoAf0NAACmAf2LAAAEAgCBAf5lAADiAf7pAADkAf9nAADgAgBPAgAbAAAcAAASAAA8AABQAAEQAAAOAiDVAhqBAhBFAgKjAABIAgMXAAAKAgOLAAD2AgcRAgRnAACMAgTZAAHEAgVdAAG-AgXbAAAYAgZlAAG8AgbpAAHAAAFyAgodAgfnAAB8AghNAAG2AgjPAAFUAgllAAFwAgnpAAFuAAA8Ag0NAgrZAAHCAgtbAAAYAgvlAAG6AgxnAAEIAgzpAAG4AAFyAg2PAAFUAg-ZAg5lAAGCAg7nAAEIAg9pAAGAAAA8AhAbAAAYAABWAhVjAhEZAAB2AhGLAACuAhINAACKAhUlAhLdAAB0AhNXAAAQAhPRAAG8AhRPAACOAhTbAAByAABWAAIMAhpLAhYZAAC2AhoNAhbXAAAEAhddAAG2AhflAAG6AhnRAhipAAG4AhkbAAAWAhmnAACMAAFyAAFCAAFAAAESAiCjAhtXAAAQAhvZAAB2AiBlAhydAAB0Ah0NAACKAiAFAh3LAACuAh_pAh6RAAG8Ah8PAACOAh-bAAByAABWAACWAACYAACUAABQAjfFAiwXAitZAiILAAAEAicBAiLNAACmAiNRAACoAibbAiadAiRjAABIAiTPAAAcAiVlAAEKAiXnAAEIAiZpAAEMAAA8AAGkAADmAieNAACmAigRAACoAisbAirdAiqjAiplAionAinpAAFyAAHSAABEAAHQAABQAAGkAADmAivNAACmAAGwAi0ZAizLAAC2AAAIAjKBAjJNAjILAjHRAjGPAi7bAAAWAi9dAAG2Ai_jAABIAjBlAAHaAjDnAAEIAjFpAAHcAAFyAAAoAAAuAAAIAAAsAjeNAjdRAjcLAjbPAjQbAAAWAjSdAAG2AjajAjZlAjYnAjXpAAA8AACWAABEAACUAABQAAAoAAAIAAAuAAAsAj3XAjiLAAAEAj2BAjlNAACmAj1jAj0ZAjpRAACoAjzdAjybAjxlAjwnAjvpAAFyAAIOAACQAAIMAADmAAGkAAGwAAESAAAGAkRBAj8ZAj7LAAC2AAAIAkQjAkPLAkONAkNRAkCdAAG2AkMPAkLnAkGbAAAWAkKlAkJpAAA8AAC6AAC4AABGAAAoAAAuAAAsAAAIAAAOAAAKAliVAkVJAAAwAlBBAlAFAkZLAAD2AklNAkiRAkdZAAHCAkfdAAG2AkhjAAFQAABAAkkjAAFQAABAAktRAksjAkpZAAFWAkrnAAFSAAEeAABAAk_jAk-nAk9lAk8pAkzbAAAYAk1PAAFUAk3XAAAKAk5ZAAFWAk7dAAFOAABWAAGOAAGSAAB-AABAAAA-AlhFAlgLAldNAlYRAlHZAAC2AlJXAAAEAlXPAlMbAAAWAlOdAAG2AlWjAlVlAlUnAlTpAAA8AACWAABEAACUAABQAADuAlaXAAAEAlcZAAC2AADyAlfXAAAEAADwAAEmAAA-AmeJAmBBAmAFAlnXAACcAlrZAlqjAAFgAAAQAl_jAl-lAlvdAAFcAl9pAlybAAFeAl8nAl1LAAAGAl3NAAFYAl5PAACeAl7RAAFaAABWAAA2AAA6AAA4AAAQAAA-AmdXAmYZAmFLAAAEAmXFAmINAACmAmWdAmLRAACoAmVbAmUjAmTlAmSnAmRpAAFyAAHSAABEAAHQAABQAAGIAAIGAAA-AmcFAmbLAAAEAAIEAAA-AADAAm4XAmhLAAAEAm3BAm2jAmlNAACmAmpRAmoZAACoAAGwAm1dAm0ZAmzlAmynAmxpAmwbAAFyAADmAAGOAAB-AAGSAAGwAAGkAABAAAEmAnQBAnPjAm-ZAm9LAAC2AAAIAnORAnNNAnCdAAG2AnMlAnLnAnKpAnJLAnIPAAA8AAAoAAAIAAA6AAA2AAA4AAAsAAAuAAAQAADAAw_DAqAJApFVAoIhAntXAnYBAABKAnajAAAQAnsZAndRAAAuAnfNAAAsAnhLAAAIAnjlAAA4AnlpAAA6AnrdAnoPAAAoAnqnAAA2AAA8AAGKAADEAoHjAnwBAABkAnyZAAB2AoGlAn1dAAB0AoFpAn4FAAACAn6RAABYAn8NAABeAoEnAn_LAABAAoBPAABiAoDbAAByAABWAAB6AACsAACqAAAMAooBAoLXAABKAoNFAAACAoRZAoQjAAFqAAAMAonjAoWdAoVlAAFmAACqAomlAolpAoabAAFoAoknAodLAAAAAofNAACAAohPAAAgAojRAACCAABWAAB6AACsAACqAAAMAoqFAAACApEXApBZAouNAAAsAowLAAAIApAdAozRAAAuAo_jAo2PAAAkAo-bAo9lAo8nAo7pAAFyAAHcAAEIAAHaAAGUAABIAAHgApDLAAAIAAHeAAEYAp_hApkBApJFAAACApLjAABkApjXApSRApPnAAB-ApRZAACSAADEApUlAADWApiZApXnAADUAphdApaNAAAqApcLAAAAApePAAAgApgpAADYAAA8AAEoAADEAAAMApmFAAACAp-jAp7lAp6nAprRAABYAptLAABAApvNAABeAp5pAp4XAp3ZAp2bAp1dAAFyAAH0AAAYAADeAAAKAAIKAAG0Ap9LAABAAAIIAADcAAB4AuiVAsbhAq0FAqbXAqGBAAAKAqIjAAAQAqaZAqLLAABMAqNlAAA4AqPpAAA6AqZdAqSnAAA2AqUNAADIAqWPAADGAqYRAADKAAA8AAGKAADEAqzjAqeBAABIAqgZAAB2AqylAqjdAAB0AqlLAABCAqxpAqwnAqpNAACEAqrPAACIAqtRAACGAqvbAAByAABWAAB6AACsAACqAAAMAroXArRBArOZArJdAq6jAAAQAq8RAACSAq-lAAA4ArApAAA6ArCnAAA2ArELAAAAArGNAAAqArIPAAAgAAA8ArLjAAAQArNlAAA4AAGMArQjAAAQAADEArTjAAAQArnZArWlAAA4ArmdArZpAAA6ArbnAAA2ArlRArkLArjNAriPArhbAABWAADCAACeAAFYAAAGAAFaAAGMAADEAsCBAsBjArsZAAB2ArwdArvlAAB0AACqAsAlAr_pAr-nAr1RAACCAr3LAAAAAr5NAACAAr7PAAAgAr9bAAByAABWAAB6AACsAACqAAAMAsGZAsFjAAB2AAAMAsajAsLdAsKlAAB0AACqAsZlAsYpAsXRAsWnAsVLAsUNAsTPAAA8AACeAACYAAAGAAB6AACaAACsAACqAAAMAuHXAs6BAslRAsgFAAAKAsiNAAAqAskZAACSAAGeAsnNAAAqAs5ZAsqFAAAKAs4dAs3jAs2lAs1pAswLAAAAAs0nAszbAAFyAAHYAAB-AAGOAAGSAABeAAGQAAGeAtQFAs9LAABMAs_NAADIAtPjAtOZAtNdAtERAADKAtMlAtLnAtKpAtJbAAFyAAHYAAGOAAB-AAGSAAGQAAGeAABAAuGjAuFLAt4RAtrNAtidAthPAtaZAtZbAABWAAGUAtglAtfnAtepAAA8AAGcAAEIAAGgAACeAtqnAtplAtopAtnPAAA8AACeAAGKAAGMAAEIAt3dAt2ZAt1bAt0lAtznAtypAAFyAAGOAAEIAAGSAAGUAAGeAAGQAuEdAuDZAuCbAuBnAuAlAt_pAAFyAAGWAAGaAAB-AAEUAAGiAAGYAAAGAABIAuLBAuKLAAAAAAEcAuhFAuQZAuPLAAEaAAEcAugNAufRAuejAudLAuclAubpAuanAuZPAAA8AAD0AAB6AACsAACqAAEcAAAMAAD6AAD4AAEYAw-hAvPBAvEjAunFAABIAuxRAuuXAurNAAAqAutdAAC-AAGkAuwNAACAAAAsAuzNAACAAvDXAvCdAvBZAvAlAu_pAu6LAAAAAu-bAu9nAAFyAAFkAADmAAGmAAGoAAGwAAGkAAAsAvOXAvJRAvINAAAqAAFIAvNlAvMLAAAAAADaAAFGAAAMAwDFAvqjAvTNAACEAvZRAvYXAvXZAAH8AAGwAAAsAvplAvcLAABCAvoXAvndAvmZAvlpAvkbAvjnAAFyAAFkAADmAAGmAAGwAAGkAAAIAAGoAwCXAv7RAv6NAv5LAv4ZAvxnAACGAv3dAv2PAv1bAABWAADCAAFKAAEoAADEAADaAAFIAwBlAwAZAv_LAAHiAADaAADEAAFGAAAMAw9jAw8XAwtdAwsLAwhRAwWNAwVPAwOZAwNbAABWAAAYAwUlAwTnAwSpAAA8AAGcAAG0AAGgAACeAwgZAwfbAwelAwdnAwcpAAFyAAGmAAG0AAGoAAAYAAGwAwrZAwqbAwpnAwolAwnpAAFyAAGsAAGuAAFkAAAYAAGyAAAGAw7RAw6LAw5nAw4NAw3PAw2lAw1pAAA8AAGKAAGMAACeAAGkAAEoAAAGAAGqAAAKAADcAAB4A1XVAywhAx3JAxcXAxFjAAAQAxbBAxIFAAAKAxaZAxLRAAAuAxNNAAAsAxPlAAA4AxRpAAA6AxZdAxUnAAA2AxWLAAAIAxYPAAAoAAA8AAGKAADEAABQAx2BAx1jAxgZAAB2Ax0lAxjdAAB0AxlFAABIAxzpAxoRAABYAxqNAABeAxynAxtLAABAAxvPAABiAxxbAAByAABWAAB6AACsAACqAAAMAAAUAyrBAx-FAx7XAAAKAx9jAABIAAAMAyWXAyBjAAAQAyVZAyElAAA4AyULAyTdAyIpAAA6AyKnAAA2AySNAyRPAyQRAyPbAABWAADCAAFCAAFEAAFAAAGMAAESAADEAyqjAyZZAAB2AypLAyolAyddAAB0AynpAymnAylNAykPAyjRAAA8AAC0AACwAACyAAB6AACsAACqAAAiAAAMAyvXAyujAAAQAABQAAAUA0CJAzbBAzaFAy1XAAAKAy5ZAy4jAAFWAAAMAzHdAzGjAy9NAAFYAy_bAAAYAzFlAzCRAAFaAzEnAAFOAAB6AACqAAAMAzZjAzYlAzXpAzMbAAAYAzWnAzPLAAAGAzRNAAFYAzTPAACeAzVRAAFaAABWAAB6AACsAACqAAAMAAA-A0BXAz8ZAzzdAzgNAAAsAzybAzjLAAAIAzlRAAAuAzxFAzoPAAAeAzwjAzvlAzunAztpAAFyAAHSAABEAAHQAABQAAA-AABaAz7FAz6nAz3LAAAIAz5NAAAsAAHWAABEAAA-A0AjAz_LAAAIAAHUAABQAAAUA1WFA0dBA0GXAAAKA0KZA0JjAAFWAAAMA0cNA0bRA0ajA0ZLA0QdAAH0A0YlA0XpA0WnA0VPAAA8AAD0AAB6AACsAACqAAEcAAAMAAD6AAD4A1VXA1UjA1TLA1GdA05ZA0wRA0vbA0oNA0nPAABWAADuA0ulA0tnA0spAAFyAAGOAABEAAGSAABaA04nA03lA02pA01bAAFyAABaAAGWAAGaAABEA1FRA1ENA1DPA1ClA1BnA1ApAAA8AAGcAABEAAGgAADuAAGeAAGiA1SnA1RNA1QRA1PlA1OpA1NPAAA8AADuAAGKAAGMAAGYAAGQAABEAAEmAABQAAAUAAA-A2PJA2OhA1zBA1yFA1djAABIA1xXA1glAAEKA1wZA1jRAACaA1lpAAEMA1vdA1oLAAAGA1qNAACYA1sPAACeA1unAAEIAAA8AAGKAADEAAAMAAAmA2NjA2MnA2JlA14LAABAA16NAABeA2IpA19RAABYA2HFA2GXA2FZA2EbA2DdAAFyAAHWAABaAAHUAAAUAAAmAAHSA2LLAABAAAHQAABEAABQAAB4A3jhA3iFA2pBA2UjAABIA2oXA2nZA2YlAAEKA2mRA2lNA2kLA2dpAAEMA2jdA2iPA2hbAABWAADCAAFKAAGKAADaAAFIAAFGAADEAAAMA3hjA3gXA3RdA3QLA3DZA3CbA27RA20NA2zPAABWAAE6A26lA25nA24pAAFyAAGmAABEAAGoA3BnA3AlA2_pAAFyAAGsAAGuAABEAABaA3PRA3ONA3NPA3MlA3LnA3KpAAA8AAGcAABEAAGgAAE6AAGwAAGyAAEOA3fnA3eLA3dNA3cRA3bPA3alA3ZpAAA8AAGKAAGMAAE6AAGqAAGkAAEOAABEAAAUAABQAAAmAAB4BYkfBH5TA-MDA51VA4-JA3rhAAB4A3tFAAAmA4nBA3wjAABQA3yXAAAUA4CdA31nAABEA33LAAEOA35NAAGkA37RAAGqA39PAAE6A3_lAAGMA4BpAAGKAAA8A4ELAAEOA4SZA4HRAAGyA4JNAAGwA4LPAAE6A4NlAAGgA4PnAABEA4RpAAGcAAA8A4UbAABaA4cRA4XnAABEA4ZlAAGuA4bpAAGsAAFyA4kNA4flAAGoA4hnAABEA4jpAAGmAAFyA4mPAAE6AABWA49jA4qXAAAMA4sZAADEA48lA4vRAAFGA4xNAAFIA4zLAADaA47pA42dAAGKA44PAAFKA46bAADCAABWAAEMAAEKAABIA5AhAAB4A5cBA5DjAABQA5FnAABEA5JlA5ILAAHQAABAA5bLA5aNA5NpAAHSA5ZRA5QFAAAmA5SXAAAUA5UZAAHUA5WbAABaA5YdAAHWAAFyAABYAABeAABAA5eFAAAmA50jA5hXAAAMA5zlA5kZAADEA5yRA5xpA5odAAGKA5wLA5vNA5uPA5tnAAA8AAEIAACeAACYAAAGAAEMAACaAAEKAABIA8dhA7MJA55FAAA-A6zBA58XAAAUA5-jAABQA6ALAAEmA6OdA6DnAABEA6FNAAGQA6HRAAGYA6JlAAGMA6LpAAGKA6NPAADuAAA8A6cZA6RRAAGiA6TNAAGeA6VPAADuA6XlAAGgA6ZnAABEA6bpAAGcAAA8A6mRA6fnAABEA6hlAAGaA6jpAAGWA6lbAABaAAFyA6obAABaA6wNA6rlAAGSA6tnAABEA6vpAAGOAAFyA6yPAADuAABWA7LXA7IZA63NAAD4A65RAAD6A67jAAAMA69LAAEcA7HdA7AlAACqA7CpAACsA7EnAAB6A7GPAAD0AAA8AAH0A7KjAAAMAAFWAAAKA70BA7PXAAAUA7VZA7SjAABQA7ULAAHUAAAIA7fdA7YFAAA-A7anAABEA7eLA7dNAAHWAAAsAAAIA7zNA7ibAABaA7yLA7xRA7mFAAA-A7wPA7pjAABQA7rlAAHQA7tnAABEA7vpAAHSAAFyAAAeAAAuAAAIAAAsA72FAAA-A8cXA8ZZA8MdA77jAAAMA79lAACqA7_pAACsA8LbA8CnAAB6A8KLA8JNA8IPA8HRAABWAAFaAACeAAFYAAAGAAAYA8OjAAAMA8YNA8XbA8SlAACqA8WRA8VnAAB6AAFOAAFaAAAYAAFYA8bjAAAMAAFWAAAKA9XJA8kBA8hXAAAUA8jjAABQAAAQA9SFA87XA8ojAAAMA86ZA8rLAAAiA8tlAACqA85dA8wpAACsA8ynAAB6A80NAACyA82PAACwA84RAAC0AAA8AAB0AAB2A9RjA8-ZAADEA9QlA9BLAAESA9DdAAGMA9PpA9OnA9HNAAFAA9JPAAFEA9LRAAFCA9NbAADCAABWAAA2AAA6AAA4AAAQA9WXA9VjAAAMAABIAAAKA9zXA9aBAAAUA9cjAAAMA9yZA9flAACqA9xdA9wFA9jpAACsA9vRA9uNA9nnAAB6A9tLA9sPA9rbAABWAAByAABiAABAAABeAABYAABIAAB0AAB2A-LjA92BAABQA-KFA95ZAADEA-JRA-INA-HlA-GpA9_dAAGKA-FnA-ELA-DPAAA8AAAoAAAIAAA2AAA6AAA4AAAsAAAuAAAKAAAQBFMJBArVA-QhAAB4BAABA_NFA-UjAADcA-WXAAAKA-mdA-ZRAAGqA-bLAAAGA-dnAAEoA-fNAAGkA-hPAACeA-jlAAGMA-lpAAGKAAA8A-oLAAAGA-0RA-rZAAGyA-tbAAAYA-vnAAFkA-xlAAGuA-zpAAGsAAFyA_ANA-3ZAAGwA-5bAAAYA-7lAAGoA-9nAAG0A-_pAAGmAAFyA_CPAACeA_KZA_FlAAGgA_HnAAG0A_JpAAGcAAA8A_MbAAAYAABWA_njA_QXAAAMA_YRA_TlAAFGA_VZAADEA_XLAADaAAHiA_aNAAFIA_cLAADaA_eZAADEA_mnA_hdAAEoA_jPAAFKA_lbAADCAABWAACGA__NA_6RA_rlAAGoA_5LA_uXAAAIA_wdAAGkA_yZAAGwA_0pAAGmA_2bAADmA_4nAAFkAAFyAABCA_8XAAAsA_-ZAAGwAAH8AACEBAMjBADXAAAMBAJRBAGlAAFGBAILAADaAAAABALNAAFIAAAqBAqFBAhRBAgNBARXAAAsBATdAAGkBAVZAAGwBAXlAAGoBAZpAAGmBAfLBAcbAADmBAenAAFkAAFyAAAAAACABAlXBAkNAAAsAACABApNBAodAAGkAAC-AAAqAABIBCzhBBIXBBFBBAwFAAEYBBCZBAzNAAD4BA1RAAD6BA3jAAAMBA5LAAEcBA7lAACqBA9pAACsBA_nAAB6BBBPAAD0AAA8BBELAAEcAAEaBBHLAAEcAAAABCWBBCBFBBMjAABIBBOLAAAGBBcRBBRdAAGYBBTZAAGiBBVbAAEUBBXnAAB-BBZlAAGaBBbpAAGWAAFyBBqNBBfdAAGQBBhZAAGeBBjbAAGUBBllAAGSBBnnAAEIBBppAAGOAAFyBB0dBBtnAAEIBBvlAAGMBBxpAAGKBBzPAACeAAA8BB2PAACeBB-ZBB5lAAGgBB7nAAEIBB9pAAGcAAA8BCAbAAGUAABWBCVLBCUNBCFjAABABCHZAAGeBCJdAAGQBCTRBCMlAAGSBCOnAAB-BCQpAAGOBCSbAAHYAAFyAADKAADIAABMBCsRBCrNBCaZAAGeBCqFBCddAAGQBCfjAABeBChlAAGSBCjpAAGOBCpLBCmnAAB-BCobAAHYAAFyAAAAAAAKAAAqBCyFBCxNBCwZAAGeAACSAAAqAAAKBEbFBDoXBDPBBDMZBC5jAAAMBDJdBC8lAACqBC-pAACsBDARAACaBDCnAAB6BDELAAAGBDGNAACYBDIPAACeAAA8BDLlAACqAAB0BDOjAAAMAAB2BDRjAAAMBDnZBDkdBDVlAACqBDXpAACsBDZnAAB6BDjRBDiLBDhNBDgPBDfbAABWAAByAAAgAACAAAAAAACCBDmlAACqAAB0AAB2BEABBD_jBDsZAADEBD-lBDvdAAGMBD9pBD8nBDzRAAFaBD1LAAAGBD3NAAFYBD5PAACeBD7bAADCAABWAAA2AAA6AAA4AAAQBEEZBEDjAADEAAAQBEKdBEJjBEIlAAGMAAA4AAAQBEajBEZRBEYlBEXpBEWnBEVLBEUNBETPAAA8AAAgAAAqAAAAAAA2AAA6AAA4AACSAAAQBE1XBEejAAAMBE0BBEzZBEilAACqBEydBExLBEmpAACsBEonAAB6BEwNBEvPBEuRBEtbAABWAAByAACGAACIAACEAABCAAB0AAB2AABIBFLBBFKjBE5ZAADEBFJLBFIlBFHpBE-dAAGKBFGnBFFNBFEPBFDRAAA8AADKAADGAADIAAA2AAA6AAA4AABMAAAQAAAKBGIVBFPhAAB4BFrBBFqFBFTjAADcBFXlBFWLAAIIAABABFZnAAG0BFpRBFoLBFnNBFepAAIKBFgXAAAKBFiZAADeBFkbAAAYBFmdAAH0AAFyAABeAABAAABYAAACBGHFBGGjBFvXAAAMBGBRBGAlBFzZAADEBF_nBF2dAAEoBF-NBF9LBF8PBF7pAAA8AADYAAAgAAAAAAAqAADUAADWBGFnBGEZAADEAACSAAB-AABkAAACBHGhBGnBBGmFBGNXAAEYBGRZBGQLAAHeAAAIBGlNBGkLBGVdAAHgBGjRBGYjAABIBGiPBGbbAAGUBGdlAAHaBGfnAAEIBGhpAAHcAAFyAAAkAAAuAAAIAAAsAAACBHFXBHEFBHBZBGsjAAAMBG-dBGvlAACqBGxpAACsBG9bBG0nAAB6BG8LBG7NBG6PBG5RAABWAACCAAAgAACAAAAAAAFoBHAlAACqAAFmBHDjAAAMAAFqAAACAABKBHiXBHJjAAAMBHhBBHgZBHNlAACqBHfdBHQpAACsBHeFBHdRBHcNBHVnAAB6BHbLBHaPBHZbAABWAAByAABiAABAAABeAABYAAACAAB0AAB2AABkBH4BBH3jBHmZAADEBH2RBH1NBH0LBHzlBHypBHtdAAGKBHxPBHwnAAA8AAA2AAAoAAA6AAA4AAAIAAAsAAAuAAAQAABKBRFDBK6hBJrVBIwJBIXXBIABAADABICjAAAQBIUZBIFRAAAuBIHNAAAsBITdBIKlAAA4BIMnAAA2BIOpAAA6BIQLAAAIBISPAAAoAAA8AAG2BIWLAAAIAAC2BIvLBIaBAAEmBIcjAABABIuNBIrRBIgdAAGkBIiZAAGwBIklAAGSBImnAAB-BIopAAGOBIqbAADmAAFyBItZAAGwAACoAACmAAAEBJOBBIzXAADABI5ZBI2FAAA-BI4LAAIEAAAEBJNLBI8FAAA-BJMNBI_dAAIGBJLRBJCbAAGIBJEjAABQBJGlAAHQBJInAABEBJKpAAHSAAFyAACoAACmAAAEBJQFAAA-BJqXBJnZBJUjAAAQBJWlAAA4BJmdBJZpAAA6BJlbBJcnAAA2BJkLBJjNBJiPBJhRAABWAAFaAACeAAFYAAAGAAFeAAFcBJpjAAAQAAFgAACcBK5JBKOBBJvFAAA-BJxLAAEmBJ1NBJ0XAADwAAAEBJ7RBJ6XBJ5ZAADyAAC2AAAEBKNZBKMXBJ_PAADuBKLbBKKdBKDjAABQBKFlAACUBKHnAABEBKJpAACWAAA8AAG2AAAWAAAEAAC2BKQFAAA-BK4LBKtNBKmRBKVjAABABKXnAAB-BKZlAAGSBKbpAAGOBKlbBKkPBKjXBKiZBKhdAABWAAFOAAFWAAAKAAFUAAAYBKojAABABKsZBKrnAAEeAAFSAAFWBKxRBKwjAABAAAFQBK3ZBK2dBK1jAABAAAFQAAG2AAHCAAD2AAAwBPIJBNLVBLwFBLZXBLABAAAKBLWZBLDjAAAOBLFLAAAIBLHNAAAsBLJRAAAuBLVdBLMPAAAoBLOnAABGBLUbBLRlAAC4BLTpAAC6AAA8AAAWAAG2BLYLAAAIAAC2BLvLBLcBAAAGBLuNBLfjAAESBLhZAAGwBLtRBLkdAAGkBLmbAADmBLolAAIMBLqnAACQBLspAAIOAAFyAACoAACmAAAEBMgXBMdZBMIBBL1NAAAsBL3RAAAuBL5LAAAIBL7PAAAoBMHbBMGdBL_jAABQBMBlAACUBMDnAABEBMFpAACWAAA8AAG2AAAWBMKNAAAsBMMLAAAIBMORAAAuBMQPAAAoBMcbBMbdBMajBMZlBMYnBMXpAAFyAAHcAAEIAAHaAABIAAG2AAAWBMfLAAAIAAC2BMkZBMjNAAGwAACmBNKLBM3BBM2NBM1RBMqbAADmBMsdAAGkBMujAABQBMwlAAHQBMynAABEBM0pAAHSAAFyAACoAACmBNJNBNIRBM7bAADmBM9dAAGkBNHjBNGPBNFlBNEnBNDpAAA8AAEMAAEIAAEKAAAcAABIAACoAACmAAAEBNlBBNOjAABQBNkXBNjZBNSlAACUBNidBNhNBNWFAACYBNgLBNZpAACWBNfRBNePBNdbAABWAAByAACOAAG8AACuAACKAAB0AAB2AAAQBOPFBN8jBNpLAAESBN7ZBNsNAAFABN6XBN5dBN4lBNxRAAFCBN3pBN2bBN1nAAFyAACMAAAWAAG4AAG6AAG2AAAEAAC2BOOZBONLBOMNBOBlAAIMBOLdBOKXBOJRBOIPBOHbAABWAAByAACOAAG8AAAQAAB0AACKAACuAAB2BPHjBPGXBPFLBO4RBOtdBOiNBOhPBOaZBOZbAABWAAAYBOglBOfnBOepAAA8AAGAAAEIAAGCAAFUBOsZBOrbBOqlBOpnBOopAAFyAAG4AAEIAAG6AAAYAAHCBO3nBO2NBO1PBO0lBOzpAAA8AAFuAAFwAAFUAAG2AAB8BPEnBPDZBPCdBPBbBPAlBO_pAAFyAAHAAAG8AAAYAAG-AAHEAACMAAD2AAAKAABIBREVBQZjBPiFBPNXAAAOBPPZAAEQBPhRBPgNBPfLBPUBAABQBPelBPdpBPcnBPZPAAA8BPbbAAASAAAcAADgAADkAADiAAAEAACmAACoBPkBAABQBQYXBQXLBQKRBP9NBP8PBP1ZBP0bBPtdAABWBPzlBPynBPxpAAA8AAHsAAEIAAHwAAFeBP7lBP6pBP5nAAA8AAEIAAHuAAHyAACeBQJZBQIdBQHbBQGlBQFnBQEpAAFyAAGOAAEIAAGSAAFeAAG2AAHCBQWZBQVbBQUdBQTnBQSlBQRpAAFyAAGWAAGaAAB-AAG-AAEUAAHEAAAGAACcBRDXBQuBBQdlAACUBQtZBQsdBQhFAAAKBQrRBQqNBQpLBQoPBQnbAABWAAEyAABiAABAAABeAABYAAEwAAE0BRCFBRBZBQylAAC4BRAdBQ_RBQ-NBQ3nAABGBQ9LBQ8PBQ7bAABWAAEyAABiAABAAABeAABYAAEwAAE0AABIAAH-AAAwBVNBBTKhBSfVBR-JBRjXBRMFAAAKBRgZBRPjAAAQBRRRAAAuBRTNAAAsBRfdBRWlAAA4BRYpAAA6BRaLAAAIBRcPAAAoBRenAAA2AAA8AAG2BRiNAAAsAAHCBRpZBRmjAAB2BRoNAAGwAACmBR9RBR8LBR7NBRuFAAAGBRwjAABABRydAAGkBR0bAADmBR2lAAGSBR4nAAB-BR6pAAGOAAFyAACmAAAEAACoBSeFBSBXAAAKBSHZBSEjAABIBSGLAADeAAAEBSNdBSMLBSLNAAH0AACmAAAEBSdLBScNBSbRBSSbAAAYBSUjAABIBSWlAAHaBSYnAAEIBSapAAHcAAFyAACoAACmAAAEAAACBTJJBTIFBSjLAAAGBSvRBSqNBSnjAABIBSpXAACYAAAEBSuXBStZAACaAAC2AAAEBS1NBSyjAABIBS0XAACYAAAEBTHZBTGXBS5PAACeBTFbBTEdBS9jAABIBS_lAAEKBTBnAAEIBTDpAAEMAAA8AAG2AAAWAAAEAAC2AAAmAAAwBUsJBUHVBTWFBTPXAAAKBTTZBTSLAAAGAAAEBTVLAAAGAAAEBTwLBTZXAAAIBTdZBTcNAAGwAACmBTvRBTuNBThbAADmBTtjBTkdAAGkBTsPBTrlBTqnBTppAAA8AADsAADoAADqAAAcAABmAACmAACoBUGZBTzNAAGwBUFXBUEjBT3RAAAuBT5PAAAkBUDbBUCdBUBnBUAlBT_pAAFyAAHkAAHiAACGAAG2AAAWAABCAAAEAAC2BUrFBUWNBUPRBUMXAACYBUOjAAFYAAAQBURXAACYBUVZBUUjAAFYAAAQAACoBUqZBUpXBUaRAACaBUodBUnjBUmlBUlpBUgLAAAGBUkbBUjnAAFyAACMAAAWAAG4AAG6AACKAAG2AACmAAHCAAAmBVMVBVLFBU0ZBUxjAAFWBUzXAAAKAAH-BU2XAAAKBVKjBVJRBVINBVHLBVGlBVFpBVEnBU_dAAFOBVBPAAA8BVDbAAAYAAAcAADgAADkAADiAAAEAACmAACoAAE0AAACAAAwBXHJBViVBVdhBVcXBVZZBVURAAAuBVWjAAAQBVYNAAAsAACABVbLAAAIAAAAAAAUBVhXBVgLAAAIAAAAAAAUBWMhBWLLBV-RBV7NBVojAABABV6FBVrlAAGSBVtnAAB-BV5dBVwpAAGOBV4PBV3XBV2ZBV1bAABWAABaAABgAAAUAAAgAABcAAAmBV9jAABAAACABWKXBWBjAABABWJFBWINBWHbBWGnAAEeAACCAABaAACAAAAmAAAUAAAABXGFBXFjBXEXBXDLBW2RBWrdBWgNBWfPBWYZBWXbAABWAABaBWelBWdnBWcpAAA8AAGAAAHGAAGCAAAgBWqZBWpbBWolBWnnBWmpAAFyAAG4AAHGAAG6AABaAAHCBW1nBW0NBWzPBWylBWxpAAA8AAFuAAFwAAAgAAG2AAB8BXCnBXBZBXAbBW_dBW-lBW9pAAFyAAHAAAG8AAG-AABaAAHEAACCAAAAAAAUAABwAAAmBYjVBXqhBXpXBXkZBXjbBXOjAAAQBXgdBXRlAAA4BXTpAAA6BXfFBXWnAAA2BXeLBXdNBXcPBXbRAABWAACCAAAgAACAAAAAAAACBXilAAA4AABcAABaBXoLBXnjAAAQAABgAAAAAAAUBYiFBYhXBYgjBYTRBYSLBYFNBYEPBX9dBX2ZBX1bAABWAABaBX8lBX7nBX6pAAA8AAHuAADUAAHyBYDnBYClBYBpAAA8AAHsAAHwAADUAAAgBYRdBYQZBYPbBYOlBYNnBYMpAAFyAAGOAADUAAGSAABaAAHCAAG2AAAABYfnBYeZBYdbBYcdBYblBYapAAFyAAGWAAGaAAG-AABaAAHEAAB-AABkAAAUAAACAAAwBo6TBeXVBcQhBapJBZmBBYvFBYsjAABIBYuLAAAGAAAaBZLjBYyDAABwBZIlBY1RAABYBY3NAABeBY5XAAAQBZHnBY8dAAB0BY-LAABABZGpBZBZAAB2BZDPAABiBZFbAAByAABWAABUAAEABZKNAABeAAF8BZlNBZkLBZPDAAEOBZfRBZSXAAAIBZUdAAGkBZWZAAGwBZYnAAB-BZalAAGSBZcpAAGOBZebAADmAAFyBZhXAAAIBZjnAAEeAAEiAAAaAAEgBaYDBaBNBZqXAAAsBZsjAABeBZ8RBZvdAAGkBZ7LBZyZAAGwBZ0nAAB-BZ2bAADmBZ4lAAGSBZ6pAAGOAAFyAAAaBaALBZ_nAAEeAAEiAAAaBaXjBaWlBaFXAAAQBaHRAABYBaVnBaKdAAB0BaMZAAB2BaOLAABABaUpBaRbAAByBaTPAABiAABWAABUAAEAAAF8AAEgBakNBadRBacjAABeAABQBafXAAAsBajnBailAAGSAACUAABEBaojBanXAAAQAAAqAABQBbdBBbEFBatjAABIBavnAAEIBbDLBaylAAHaBbCNBa1pAAHcBbBRBa4DAAAmBa6XAAAKBa8ZAADeBa-bAAAYBbAdAAH0AAFyAAEiAAEgAAAaBbcDBbHjAABwBbJnAAHGBbbLBbMlAAIABbaNBbPpAAICBbZRBbSXAAAUBbUZAAHUBbWbAABaBbYdAAHWAAFyAAEiAAEgAAAaAAACBb3DBbgFAAAmBb2jBbjXAAAQBb1lBb0nBbndAAB0BbpZAAB2BbzRBbyNBbxLBbwPBbvpAAA8AACkAACeAAAGAACYAACaAACgAACiAAFsBcPjBb6XAAAQBcOlBcNnBb-dAAB0BcAZAAB2BcMFBcLRBcKNBcJLBcIPBcHpAAA8AACWAAAgAAAAAAAqAACSAAACAABEAACUAABQBeWJBdVBBc4FBcVLAAAGBcbNBcYXAAAKBcajAAFYAAAaBcjRBceXAAAKBcijBchlAAFaAABSAAAaBc3nBcmDAAAmBc2lBc1pBc0jBcrPAACeBctXAAAKBcvZAAFWBcxbAAAYBczdAAFOAABWAAAaAABUAABSAABOBdUDBc7LAAEOBc_NBc-jAAE8AAAaBdTjBdSlBdDRAAE-BdRnBdQpBdHPAAE6BdJdAABcBdLXAAAUBdNZAABgBdPbAABaAABWAABUAABOAABSAAAaAAA-BdzDBdYFAAAmBdyLBdbXAAAIBdxNBduRBdfZAAGwBdtPBdibAAAeBdkdAAGkBdsjBdrlBdqnBdppAAA8AAEMAAEIAAEKAABIAAD-BdwZAAGwAAEGAAECAAE4BeVLBd2XAAAIBeMRBeLNBeKFBd7ZAAGwBeJPBd-bAAAeBeAdAAGkBeIjBeHlBeGnBeFpAAA8AACWAABEAACUAABQAAAgAAA-AAAqBeUnBeTNBeSFBeRZAAGwAACSAAA-AAAqAABEAAAAAAA0BlhJBiKhBhDDBfUFBehBBeeLAAAGBegjAABIAAAaBe7LBe4NBelXAAAiBenjAABABe1RBeqnAAB-BeslAAGSBeupAAGOBewZAADSBeybAAHmBe0dAAHoAAFyBe3nAAEeAAEiBe6jAABAAAEgBe_NBe-jAABeAAAaBfTjBfSlBfDRAABYBfRnBfQpBfHXAADoBfJPAABiBfLZAABqBfNbAABmBfPdAABoAABWAABUAABOAABSAAAaBgKBBfvNBfsLBfZjAABABfpRBfcnAAB-BfelAAGSBfgpAAGOBfiXAAAUBfkZAAHUBfmbAABaBfodAAHWAAFyBfrnAAEeAAEiBfujAABeAAAaBgFnBfyLAAEeBgEjBgDlBf2RAABYBgCpBf5dAABcBf7PAABiBf9XAAAUBf_ZAABgBgBbAABaAABWAABUAABSAAAaBgJLBgIjAABAAAEgAABOBgoNBghRBgOjAABeBggLBgRnAAB-BgTlAAGSBgVpAAGOBgfXBgePBgdZBgcbBgbdAABWAAFOAAAYAAFWAAD8AAAKAAAaBgnnBgkjAABeBgmLAAEeAAAaAAEiBgwLBgrnAAEeBgvRBgujAABAAAEgAAEiBhCnBgzRAAB-BhBjBhAlBg_pBg-XBg9ZBg8bBg7dAAFyAAH0AAAYAADeAAAKAABUAABSAAAaAABOBiFBBhUFBhLNBhIjAABIBhKLAAAGAAAaBhPRBhOjAABIAAEgBhRLAAAGBhTnAAEIAABOBhuLBhXjAABABhtXBhsNBhpRBhcnAAB-BhelAAGSBhgpAAGOBhoPBhnZBhmbBhldAABWAAEkAAASAAEQAAD8BhrnAAEeAAEiAAEgAAAOBhyNBhxjAABeAAAaBiEXBiDjBiClBh3RAABYBiBnBiApBh_ZBh-bBh9dAAFyAAH4AAH2AAEaAABUAABOAABSAAAaAABMBiJLBiIjAABAAABQAAAABkIDBjbXBiOBAAAUBiiFBiRLAAAiBiTNAACyBihlBigpBifjBienBidZBicdBibbAAFyAAH6AAF-AAGEAABOAAAaAABUAABSBjaLBjLdBi8ZBi7jBi6nBi5bBiylBirpAAFyBixNBiwPBivRAABWAAF0AAD-AAF6Bi4NBi3RBi2PAABWAAD-AAF2AAF8AAAYAAEIAABIBjKjBjJRBjINBjHPBjGlBjFnBjEpAAA8AAGAAAEIAAGCAAD-AAGEAAGGAABIBjZnBjYjBjXNBjWRBjVlBjUpBjTPAAA8AAD-AAFuAAFwAAF4AAF-AABIAAB8AAE4BjzBBjyLBjfZAAHUBjxNBjwRBjjdAAHWBjvjBjmFAAAGBjulBjtpBjsnBjrPAAA8AADMAAA2AAA6AAA4AAAQAADQAADOAAE2BkHFBkGLBj3ZAADSBkFNBkERBkDjBkClBkBpBkAnBj_PAAA8AADMAAA2AAA6AAA4AAAQAADQAADOAAE2AAAKBlgFBknBBkiXBkNNAACYBkRRBkQdAAEWAAF-BkhlBkgpBkfZBkedBkXLAAAGBkdjBkcnBkbbAAFyAAH6AABOAAAaAAF4AAGEAAF0AAF2BkmNBkljAAFYAAAQAADOBlfXBleLBlPRBlOjBlBNBlAnBk_PBk4lBkxpAAA8Bk3ZBk2bBk1dAABWAAFuAAGIAAGABk-ZBk9dBk8bAABWAAGIAAFwAAGCAAAgAABEBlNdBlMZBlLnBlKbBlJlBlIpAAFyAAF6AAF8AAGIAABEAAGEAAF-AABQBldnBlcjBlbZBladBlZbBlYlBlXpAAFyAAF0AAF2AAC8AAF4AAGGAABQAABEAAAAAADAAAA-Bo5hBmaBBl_XBlmDAAAUBl-FBlplAAEKBl9ZBl8LBl7NBlupAAEMBl6RBl5dBl2PBlzbAABWBl1jAABIAAEsBl4nAAEIAAD8AAHIAAF0AAF8AABSAAHOAAACBmZjBmWDBmDZAABgBmVlBmUnBmHdAABcBmTpBmSNBmLFAABIBmRRBmQLBmPPAAA8AAAoAAAIAAAuAAAsAABuAAAyAABsBmYFAABIAAACAAHqBn-DBnFFBmyXBmflAADqBmxZBmijAABqBmwdBmvLBmuNBmtRBmsbBmpPAABWBmrnAADoAAD8AAEsAAF2AAEgAAAaAAEqAAHOBnEjBm1ZAABqBnDRBnCNBnBlBnApBm_LBm-PBm9nAAA8AAAyAAAoAAAIAABuAABsAAAsAAAuAAHqBn9XBn8jBn7LBnuRBnfNBnePBnXdBnQZBnPbAABWAAAYBnWlBnVnBnUpAAA8AAHMAACgAAHOBndnBnclBnbpAAA8AAHIAAHKAACgAACeBntdBnsZBnrPBnqbBnplBnonBnnpAAFyAAF6AACgAAF8AAAYAACeAAGwAAGkBn6dBn5ZBn4bBn3nBn2lBn1pAAFyAAF0AAF2AACgAAAYAAGyAAGqAAAGAAFsAAAKBo4FBo3XBo2jBo1LBooRBoZNBoYPBoRZBoQbBoJdAABWBoPlBoOnBoNpAAA8AAHIAABEAAHKAAFoBoXlBoWpBoVnAAA8AABEAAHMAAHOAAAgBonZBomdBolPBokbBojlBoinBohpAAFyAAF6AABEAAF8AAFoAAAgAAGkAAGwBo0nBozZBoybBoxdBowlBovpAAFyAAF0AAF2AAGqAAC8AAGyAABEAAAAAABQAABKAAACAAA0BtMJBrJVBp-XBpHhBpEZBpBjAAAQBpDNAAAsAAEgBpGjAAAQAADEBpjBBpKFAAAKBpgZBpNNAAAsBpPLAAAIBpRRAAAuBpfjBpelBpdnBpcpBpXPAAAkBpbbBpadAAFyAAG2AAAWAABUAABOAABSAAAaBpiLAAAIAAC2BplLAAAIBp9DBp8ZBppNAAAsBprRAAAuBp7FBp6lBp5pBp4jBpxPAAAkBp3nBp2bBp1dAAFyAAG2AAAWAABOAAAaAABUAABSAAE4AAC2AAAABqMZBqDhBqCjAAB2AAAMBqHBBqGNAAGwAACmBqLDBqKNAAGwAACmAAAUBqoBBqnNBqmRBqThBqSjAABeAAAMBqlLBqWFAAAGBqkjBqZdAAGkBqjlBqipBqhnBqePAAA8BqgbAADmAAAcAAB6AACsAACqAAAMAAAEAACoAACmBrIDBqxhBqwNBqvRBqujAABeAAAMAACoAACmBrHFBrGNBrFRBrELBq3dAAGkBrDlBrCpBrBjBrAnBq9PAAA8Bq_bAADmAAAcAAB6AAAMAACsAACqAAAEAACoAACmAAEYAAAUBtLhBsQBBrfFBrSNBrPjAABIBrRLAAAGAAAaBrULAAAGBraRBrZXBrYlAAEKAABSAAAEBreXBrdlAAEKAABSAAAEBr5NBrijAABeBr4XBr3LBryRBrnnAAB-BrplAAGSBrxZBrwdBrvbBruPAABWAAD8AADCAAEoAADEBr2ZBr1nAAEeAAEiAADEAAAaAAAMBsPXBr-LBr9jAABAAAEgBsOZBsNlBsCRAAGaBsMdBsLjBsKpBsJnBsIbAAFyAAAWAABOAABUAAAaAAG2AABSAAC2AACmBtGDBstLBsUjAABABssNBspRBsYnAAB-BsoFBsblAAGSBsnXBsepAAGOBsmZBsldBskPBsjbAABWAADCAAD8AAEoAADEAAAMAADcBsrnAAEeAAEiAAEgBsxNBswlAAGSAABSBtFFBtElBs1RAAGaBtDZBtCnBtBjBtApBs_XBs-dBs9bAAFyAAAWAAG2AAAEAABUAAAaAABOAAC2AABSAAD2BtKLBtJjAABAAABQAAAAAAB4BvGVBvFhBuGXBtrBBtSFAAAKBtoZBtVjAAAQBtXlAAA4BtnLBtmdBtbpAAA6BtlNBtkRBtfnAAA2BtjPBtibAABWAADCAAD8AAF0AAEgAAGMAAAaBtqjAAAQAADEBttjAAAQBuFDBuEZBtxlAAA4BuDFBt0pAAA6BuCNBuBdBt4nAAA2BuALBt_RBt-PBt9bAABWAADCAAD8AAEiAAAaAAGKAAEgAAFsAADEAABQBuoBBuLZBuKjAAB2AAAMBunLBumNBulRBuUFBuRdAAH0BuTjAABIAAAMBukjBujlBuYdAAB0BuipBuhnBucPAAA8BugDBufbAAByAAAcAAACAAB6AACsAACqAAAMAACoAACmAAAEBvEDButZBuslAAGCAACqBvDFBvCNBvBRBvALBu_jBu-lBu1dAAB0Bu9pBu8nBu5PAAA8Bu7bAAByAAAcAAB6AACsAACqAAAMAAAEAACoAACmAACcAAAUAAA0AAAw"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 10) := [(7, 4, 0), (7, 4, 3), (7, 5, 0), (7, 5, 3), (8, 4, 0), (8, 4, 3), (8, 5, 0), (8, 5, 3), (9, 4, 0), (9, 4, 3), (9, 5, 0), (9, 5, 3)]

private theorem checkedTriangles : checkStrictTriangles 10 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 10 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

#print axioms checked_036

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08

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

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Donor08
