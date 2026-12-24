module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0953

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1472, 1472, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 136, 144, 257, 258, 296, 304, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 272, 288, 528, 544, 1040, 1056], [129], [132], [130], [258], [257], [68], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨6348, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6297, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨20633, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20864, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34986, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35200, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49322, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1584, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨49356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50842, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2704, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨24768, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨6665, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27216, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨29264, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨224336, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨281, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨28684, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨28761, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨28778, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1539, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨225370, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨421898, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27744, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨1833, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨27654, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨420864, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨27731, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨196905, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨7178, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨198144, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨196656, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393312, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329222, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨196694, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨327760, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨592384, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨786828, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨21136, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨529040, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨789804, ⟨[(2,6), (4,6), (1,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨7456, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393516, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨658432, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨400396, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3232, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨396684, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨332, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29238, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨45622, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨3466, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨396480, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨400704, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395081, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨393546, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328009, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨789834, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨329546, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614729, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨24742, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨203785, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200073, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨789046, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨590217, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨786624, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655754, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨27701, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨355376, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨371760, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨592944, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨789510, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨393269, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789557, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨420400, ⟨[(0,7), (1,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨657968, ⟨[(0,7), (1,7), (0,8), (3,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨27141, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788997, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨528768, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5130, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6714, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4666, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334348, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4880, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657040, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨202000, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589968, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨655507, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨5395, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3219, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨5408, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333980, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659744, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1066650, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179936, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨558746, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574554, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557226, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41280, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573034, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1116672, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨203552, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1182720, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1637, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨622917, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43200, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨399562, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨689989, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594245, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201226, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4617, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45648, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨592997, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨36128, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42586, ⟨[(1,6), (4,6), (0,7), (2,7), (0,8), (1,8), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394832, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨6981, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4933, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791045, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨819212, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591520, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨590021, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393299, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨5228, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨422163, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434451, ⟨[(0,6), (1,6), (0,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659731, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨790848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35600, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21664, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1051408, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1119333, ⟨[(0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨593929, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196890, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1818, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨528588, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788133, ⟨[(0,6), (2,6), (1,7), (3,7), (0,8), (1,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨789600, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨329312, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨786598, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨355331, ⟨[(0,6), (1,6), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨592899, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394757, ⟨[(0,6), (2,6), (0,8), (1,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1622, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨35337, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789321, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨3270, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨658217, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1835328, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819520, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202906, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41237, ⟨[(0,6), (2,6), (0,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819477, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786581, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨622864, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327964, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨435984, ⟨[(0,7), (4,7), (0,8), (1,8), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨689936, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395036, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨659466, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨529568, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1051145, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114384, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21155, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨529059, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327779, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨789091, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨199824, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨657923, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨789072, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨21189, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨529093, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨1117232, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨332300, ⟨[(2,6), (4,6), (0,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329516, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790617, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659513, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5446, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573068, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591558, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330636, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨330406, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨528537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨334630, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2757, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨2953, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨2723, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨332608, ⟨[(2,7), (4,7), (0,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨334025, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330947, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨4700, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330432, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨659564, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791635, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨46086, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨791558, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1835285, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789587, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨36115, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35850, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1051658, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395971, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨529606, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨589987, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨368931, ⟨[(0,6), (1,6), (1,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594211, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073472, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622883, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790822, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨594192, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨659782, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196709, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨790805, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨791605, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨7225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835097, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41066, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396437, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789276, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨593978, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨398656, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨790634, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6947, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398348, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201737, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201820, ⟨[(2,6), (4,6), (0,7), (2,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202053, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638492, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657093, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨655558, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨5177, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201542, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1315936, ⟨[(1,7), (2,7), (1,8), (4,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨658006, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202921, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592982, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨45573, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨1315333, ⟨[(0,6), (2,6), (0,8), (4,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨330902, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨658021, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨399962, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BRIRAYnZAI6nAAFPAACyACHHAA8BAAJJAAAsAALhAAEsAAplAAOFAAC8AAQNAAEgAAeXAATTAAAkAAZVAAWDAABGAAYLAABiAAACAAdLAAcjAADSAABKAAAYAAkVAAhLAADMAAjDAAC0AAACAAoLAAnjAADSAAF0AABqAArTAAD2AA1VAA0XAAvDAABGAAxLAABiAAzjAABmAABMAAAgAA7NAA6LAA5jAADSAABKAAAYAABWABSlAA_FAAC8ABBNAAEgABRJABKLABFVAADMABHDAABIABJTAAC-AAA0ABQDABNVAAC0ABPTAAC-AADoAAACAAAKABsDABVVAAC0ABdJABYhAAHKABaTAAC-ABcjAAFkAABKABfjAAFkABnNABiLAABIABmXABlFAABuAACmAABqABrXABqLAABIAABOAAB4AB6JABvhAAHKABxTAAC-AB5VAB0LAADMAB4NAB3FAABuAACcAAFwAAA0ACGLAB9VAADMAB_jAADSACFXACEFACDNAABuAAEWAACMAADKAAAAAEVJACKhAAHKACMTAAC-AC-BAChlACQNAAEgACSFAAHQACYDACVVAADIACXjAAEeAABKACgLACbVAADMACfXACejAADSAABKAAFKAAACACzVACkLAADMACmDAADIACuFACpNAAAKACtXACsjAABmAABOAAGmACyXACxjAABmAACMAAGSAC9jAC2LAADSAC8NAC5DAAEeAC7FAAAKAABQAAE4AABKADuXADXVADCLAABiADOlADFNAAEgADLDADIFAACkADKjAABmAAHOADNjAABmAABSADWFADRjAABmADVDADUNAAGKAABOAABSAACcADjlADaNAAEgADijADdLAADSADhDADgFAACMAADoAAA0AABKADtFADsjADnLAADSADrNADqDAAHMAAA0AAE4AABKAACcAEANAD_pADylAAEgAD6DAD5FAD2LAAACAD4VAAGKAABqAACcAD-LAD9jAADSAABSAAGcAADiAEKVAEDLAADMAEJDAEIFAEHlAAGuAAGmAAGYAAGcAEUDAETlAESpAERFAEQLAAHIAABqAAGYAADiAAGmAAA0AGVNAEYlAAEgAFILAEbVAADMAEvFAEkBAEfhAADyAEhTAAEGAEjjAADSAABKAEmDAAACAEuXAEtTAEqhAABYAEsjAADSAABSAAA0AADKAExjAADSAFBXAE6hAE1TAABYAE5DAE4BAAHCAAFAAACMAFABAE_DAE-TAAHkAABKAACMAACcAFHBAFGDAFFhAAHCAAF0AACMAAHaAFiFAFVBAFMTAAEGAFUVAFPhAADyAFTXAFSjAABmAABMAAAgAAAYAFhDAFYVAAGKAFgXAFdhAFcTAABYAAAYAFfjAAHMAABMAABqAAAAAF6XAFvhAFmTAABYAFuVAFpjAABmAFtDAFsBAAE-AACmAACMAAAYAF5BAF4DAF3jAF0VAABmAF2TAAF2AAAYAABMAAB0AACcAGUVAGLBAGADAF_TAAA0AAAgAGKfAGJhAGEbAADeAGITAGHjAABKAACMAAAgAAB0AAAQAGTDAGSTAGRhAGQjAABKAACmAACcAAAgAAAAAABqAHjLAHIXAGZVAABiAGvTAGchAABYAGmBAGhFAGglAACwAABWAGjjAADSAGlDAAHkAABUAGuFAGpjAADSAGtlAGsDAAHIAABSAABWAAAKAGxjAADSAG7DAG6lAG5hAG2BAAHCAG4FAAHIAAAKAABKAAECAHHFAHGBAHFhAHCdAHBlAACcAAECAHElAACcAAECAABKAAA0AAFEAHKVAADMAHYDAHNjAADSAHXlAHSBAHRhAAHCAAF0AHWTAHVFAAHIAAAKAAAgAAB4AHiTAHbjAADSAHhFAHgBAHflAAEIAAB4AADKAAFKAAAgAIXXAIGFAH9lAHyBAHpTAACwAHxVAHsDAACkAHujAABmAHwhAACcAABMAAAYAH8DAH1VAACkAH7TAH4hAABYAH6jAACMAABMAAAYAAAAAIFhAIATAABYAIEVAIDjAABmAABOAAAYAABWAIWDAIVBAIOhAILTAABYAINVAAE-AAAYAIUjAIRVAABmAITTAAF2AAAYAABMAAAKAAACAI5VAIsBAIrTAIoFAIdlAAEIAIfDAAA0AInfAImhAIjbAAIEAIljAABKAABOAABWAAAQAIqDAAA0AAACAAAgAI4DAI3FAIwlAAGuAI2TAI1hAI0jAABKAABOAABWAAAgAAAKAAAAAABqAPiXAI9PAAAIAKjHAJiVAJBLAABiAJDDAABGAJVBAJGTAAAkAJUjAJJhAACOAJPlAJMFAABoAJONAAB6AAACAJTFAJSNAABuAACWAAE6AADOAJhjAJclAJZFAABoAJbNAAB6AAACAJghAJfJAADCAAAAAAG-AADOAJ0TAJlBAAAkAJnJAAC-AJzhAJuFAJrlAAC6AJtNAABuAACWAJyNAJxlAAGeAAFYAAAKAADEAKSLAKHjAJ4DAABIAJ-FAJ7lAABkAJ9NAABuAACWAKChAKBBAABEAAA0AKGNAKFlAABOAABQAAGOAKRJAKKBAAAsAKOFAKNDAABIAAA0AKQDAABIAAA0AADAAKihAKhJAKWBAAAsAKcFAKZlAAFcAKbNAABuAACWAKgNAKflAABWAAE0AADoAAAYAAESAMvLAKmVAABiALmJAKpTAAC-ALJFAK0BAKtNAAAKAKzlAKwjAACmAKyhAACcAABKAACWAK-hAK5NAK4DAAACAAA0AK9lAK8DAAB0AAA0AACWALIjALDNALCDAAACAAA0ALHlALGDAACMAAA0AACWAABKALdlALQNALNhAABWALPjAABOAABKALYhALTjAABMALXBALWDAAAAAAHyAAHwALcBALbDAAAAAAGOAAEUALhhALgpAAFqAAEMALlBALkDAAAAAABQAACcAMGNAL3TAL2hALxFALsBAAEEALujAADkALwDAAACAADGALzlAAGeAL1pAADiAAEMAADEAMBDAMAjAL7lAABOAL9FAAACAL_pAADWAAEMAADAAMFjAMEpAADWAADaAADAAMcFAMTTAMShAMRlAMMBAACcAMOjAADkAMQDAAGWAADGAACWAADEAMbjAMYDAMXlAACMAACWAMapAADWAADaAADAAMulAMthAMmTAMhjAADkAMlBAMkDAAHkAAHyAAAKAMsDAMrBAMqjAABSAADAAAAKAAFEAADEAACWAOPJANcNAMzTAAC-ANJDAM-VAM9jAM4lAAB6AM6FAAGKAM8pAADmAAEMAADOANIhANBlAABWANFFANEjAABUAADOANHpAAFqAAEMAAESANRhANMlAABWANQFANPpAAFqAADgAAE6ANbBANUFAAAKANalANZVANYjAAB6AADOAAESAAE6AAG-AN4FANfTAAC-ANlDANkjANjlAACMAACWAADOANrhANqjANppAAFqAADgAADOAN3BAN2fAN1VAN0jANxbAAFUANzpAADmAADgAADOAAESAADcAAG-AOODAONlAOEBAN9TAAC-AN_VAADIAODhAOCjAABSAADOAAESAOMhAOHTAAC-AOLVAOKjAADCAADOAADoAAEUAACWAAACAO5DAO4hAOhFAOgjAOZVAOWNAAGKAOYlAACMAACWAOfTAOcNAAH2AOelAACMAACWAAAYAADOAOvlAOqNAOpjAOmVAAB6AOoTAAGeAAAYAADOAOuBAOtjAABSAADOAAAKAO3NAO2pAO1jAO0BAABSAAFYAADOAAEMAACWAADEAPVFAPUBAPDTAO-NAAEEAPClAPBhAACcAADEAACWAPTVAPSjAPLNAPIlAAB6APKpAADmAADgAPRlAPQfAPPhAACcAADEAADcAACWAADOAAAYAAAAAPhlAPgNAPfhAPaTAAGeAPeVAPdjAAB6AADOAAAYAADEAAACAAE6AT8VARXTAPmJAAC-AQUNAPpLAADMAPvFAPsBAAEGAPuDAAGKAAAAAP9lAPyhAAGeAP8PAP1dAAAOAP5BAP4jAAHgAABMAP7jAAHgAABMAADEAQPPAQAdAAAOAQKBAQDHAAD2AQFDAAA0AQJbAQIfAADeAAEKAAFCAQOhAQNjAABKAACmAACcAQTDAQSBAAA0AAFYAAE6AQWLAADMAREPAQvBAQaHAAD2AQsFAQllAQeDAAA0AQgdAAAOAQihAACcAQkjAAFAAABMAQndAAAOAQrhAQqjAABKAABOAABWAQuDAAA0AAACARDFAQ8lAQ7DAQ0HAAC0AQ2hAABQAQ4dAAAOAQ6jAACMAABMAAAAARChAQ_dAAAOARBjAABKAABOAABWAAAKARKDARJhARIjAABKAADOAADEARWFARVBAROHAAD2ARUfARTlARShAACcAADEAACWAAAQAAAAAAACARZLAADMATPPAScBAR3JAReHAAAsAR2hARtFARiNAAAKARkDAADIARmdAAAOARolAACcARsbARrjAADCAABOAAFCARzlARwNAABWARyDAADIAAACAR1pAAFqAAEMAABYASbhASONAR9HAR8jAAHoAACsAR_dAAAOASDFASCjAAHsAACsASHlASGjAAHgAACsASNbASMDASLfAADeAAEKAACSAAFCASalASRFAACcASZDASUHAAC0ASWdAAAOASYjAABSAACsAAACAAF4AABYATOhASzJASwHASnFASiNAABuASklAAFcASmDAAC0AAFyASpjAADCASvNASsdAAAOASulAABWAACwAAIKASypAAFqAAFoAS_NAS2dAAAOAS6FAS5DAAGKAAAAAS-lAS9jAAHgAACsAACwATNlATMFATFHATEDAAC0AAAAATLDATIdAAAOATKjAACMAACsAAAAAAAKAAF4AABYATjDATiJATXNATWhATVjAADCAADOAABYATZBAADIAThFATcHAAC0ATghATfjAADCAADOAABYAAGYAAAgAT7BAT6JATnHAAAsATxFATqNAAAKATwfATvhATulAACcAACWAABYAAAQAT5lAT4NAT3fAT2hAABWAABYAAAQAAACAAE6AAAgAAGcAW2TAT_JAAC-AWDPAUCdAAAOAVIlAUphAUMHAUHBAAD2AUJFAAGAAULNAAGeAAAKAUONAAGeAUWDAUVjAUSFAACMAUUBAABSAAAKAABmAUgFAUZBAACcAUfLAUejAUdpAADWAAG4AABmAAAAAUobAUnLAUmjAUlpAADWAAG4AABmAAACAAA-AVHLAVGjAU1FAUuHAABkAUwDAACMAU0BAUzpAADWAAG4AAE-AU_DAU4HAABIAU6NAABOAU-BAU9pAADWAAHuAAAKAVFBAVCHAAD2AVENAABOAAICAAE-AABmAACiAVyFAVdNAVcjAVNBAAEGAVTDAVQLAAACAVShAAH2AACiAVbhAVWHAABuAVaLAVZpAADWAAG4AAAAAAE-AABmAVxLAVwjAVpBAViHAAD2AVmDAVlhAABSAABWAVopAADWAAG4AVvDAVsHAABIAVupAADWAAHWAAGyAABmAAE2AWCDAV7LAV2HAABIAV6pAV5jAADWAABmAAEMAWBhAWAjAV_BAABSAACoAABmAACiAACkAW1LAWaNAWZjAWOHAWJFAABuAWLDAABIAWNBAAD2AADKAWUFAWRBAAEGAWTDAAACAADKAWWlAABOAWYpAADWAAEMAABmAW0lAWpFAWojAWfHAABkAWlBAWiDAACMAWkpAADWAAG4AWnDAACMAADKAABmAWzDAWsHAABIAWyhAWxjAWwBAABSAAAKAABmAADEAAFKAACWAABqAYOPAYNhAXkBAXPJAW8HAAAsAXOjAW_DAABSAXLFAXCNAAAKAXELAABMAXGdAAAOAXKbAXJfAAFUAAG2AAA6AXNpAAFqAAG4AABmAXjjAXiLAXTHAABEAXVDAABSAXdFAXYNAAHOAXadAAAOAXclAACcAAF4AXhlAXgNAABOAAFEAACkAAAYAABmAYMDAYLjAXsHAXpLAABIAXrJAAEuAAAYAX8FAXzLAXwNAAACAXypAADWAAFoAX1dAAAOAX7JAX4NAABUAX6lAACMAAE2AAAYAYKlAX_dAAAOAYFJAYCLAABMAYENAABWAADoAYJLAYINAABOAAAKAAAYAACwAABmAAA0AABYAYmJAYlhAYWBAYVjAYULAABMAABqAABmAYkDAYjjAYgNAYbHAAEuAYdFAABUAYflAABWAACwAYiLAABMAABqAABmAAA0AABYAAAgA0fHAl-PAbznAZ-lAYtFAABaAYvNAACWAZbJAYyhAADEAZEDAY1LAABIAY_VAY4XAAB2AY6TAAEwAY8BAAAsAY-pAAEQAADiAZBBAAAsAZDpAAEQAAEqAZQTAZHXAAAgAZPLAZKVAAAYAZMjAADOAZOpAAEQAADmAAACAZSBAAAsAZaVAZZjAZWXAABmAZYpAAEQAADiAABSAAA0AZrLAZeDAABIAZqBAZhhAACUAZnXAZkTAAGaAZmVAABqAAFEAZpjAADOAABUAAAKAZ9BAZuhAACUAZ8DAZ1XAZyTAAGaAZ0VAAB2AAAYAZ3pAAEQAZ7VAZ6TAAA0AADiAAF-AAACAAAKAa2BAaBhAACUAabXAaETAAGaAaODAaHLAABIAaJVAAB2AaNNAaMJAAAsAAAYAAE4AaYNAaRFAABuAaXVAaULAABqAaWJAAAsAAB0AABQAaaJAAAsAABWAadJAAAsAapLAagDAABIAaoNAajpAAEQAalFAABuAanjAADOAACMAABWAa1NAasFAABuAa0DAavpAAEQAazVAayTAAA0AADiAAF-AAB0AABWAbaDAa5LAABIAbRJAbIVAa9TAAEwAa_XAAB2AbBhAADEAbHFAbENAABuAbGpAAEQAADiAACcAbKhAADEAbONAbNFAABuAACcAbQpAAEQAAH4AbXNAbUFAABuAbWjAACYAACmAbZjAACYAABOAbmJAbdhAADEAblFAbgNAABuAbkLAbjjAADOAABSAAFwAACcAbuNAbpFAABuAbtLAbsjAADOAACMAAAAAbyLAbxjAADOAAEWAAAAAftXAdIVAb3DAAB2AcpBAb6TAAGaAb8fAAASAcQjAb_hAACQAcHlAcCFAABsAcELAABqAcGNAAB4AAACAcJJAAAsAcPNAcMLAABqAcOFAABuAAB0AABWAcSJAAAsAcgNAcVFAABuAcXLAABqAcfbAcehAcbdAAAiAcdlAACAAACMAABMAAByAciLAABqAcoFAcnlAcmhAACcAABMAABOAAACAcrLAABqAdHJAcuTAAAgAc8FAcxNAABuAc3lAc0jAABsAc2hAAFcAABSAc7hAc6jAAF0AABOAAFwAdGlAdFNAdAfAAASAdChAABWAdEjAAB4AABSAAACAAEIAAAAAeKTAdLBAAGaAdNJAAAgAdxFAdQNAABuAdmlAddLAdUDAABIAdWpAAGEAdYfAAASAdahAAGQAdcjAABkAABSAdfhAAGQAdlDAdifAAASAdkjAACMAABMAAAAAdwDAdpLAABIAdrfAAASAdvhAdupAADiAAH4AABWAAGqAeJNAeElAd1fAAASAd9DAd4LAABIAd6hAAGmAd8jAAB-AABMAd_hAAGmAeDLAeCjAABOAABSAAAAAeIDAeHLAABIAAHSAAGuAAAKAfCFAeNNAABuAeplAecJAeRhAAFcAeTfAAASAebjAeWLAABkAeYBAAAsAeaDAACMAAA0AABKAeoLAeffAAASAehjAABkAejDAABIAenBAemhAACcAABKAAA0AAAYAe1JAewLAetDAABIAevBAAAsAAA0Ae0hAezpAAFqAAH4AAE4AfBLAe4DAABIAfABAe7fAAASAe_hAe-jAABEAAECAABWAAA0AAAYAfYBAfJDAfGLAABIAfIJAAAsAAAYAfLJAAAsAfXNAfOfAAASAfWlAfVLAfShAACAAfUjAABOAABKAAAYAAGuAAFEAfslAfrDAfcLAABIAfqNAfffAAASAfpJAfihAABWAfobAfldAAAiAfnjAAB-AABKAAIEAAAYAADoAAA0AAEIAh1FAfwNAABuAgylAgNhAf0JAAFcAf8jAf3LAABkAf5BAACcAf7DAACMAAAAAgMVAgFTAgABAACcAgCDAABQAgELAAGCAAAAAgHBAACcAgLDAgKLAABIAACsAAF2AABmAghjAgQLAABkAggTAgZVAgUJAAFiAgWBAAFAAgYDAACMAAAAAgfJAgcBAAAsAgeDAACMAAE-AACiAABYAgxVAgwTAgpDAgmJAAEwAgoLAABIAABMAgvBAgsJAAAsAguLAAA8AABMAABSAABYAABmAhYJAhFLAg2BAAAsAg4DAABIAhAhAg7jAABMAg_VAg-TAAAYAAF2AABmAhEVAhDTAAAYAABYAAE-AhXVAhIBAAAsAhQDAhLTAAEwAhPhAhOjAAEuAABOAABYAhWhAhVTAhUjAABKAABOAAFyAAFwAAE2AhsLAhrTAhcDAABIAhkBAhjhAhgjAABEAhiVAAA8AABmAABWAhqVAhpjAhohAABKAABWAAEWAAGqAAF4Ah0VAhzTAhyhAhxjAABKAABOAABWAAF4AAE2AjJBAiIDAh5JAAAsAh7LAABIAiDhAh-jAABSAiCVAiBTAAA0AACsAABmAiHVAiGTAAA0AABYAACiAiyVAiLJAAAsAihTAiOLAAA8AigNAibhAiSlAACAAiYdAiVpAAEOAiXjAABKAACMAiajAABKAACMAiflAiejAAB8AABMAAB0AAACAirNAiqhAillAACAAipLAiojAABEAACMAACSAABYAixhAiwLAivjAABEAAH8AAACAABYAjIlAi_hAi2JAAAsAi4NAACAAi-TAi9jAi8LAABEAAACAABmAAFEAjBJAAAsAjHNAjGLAjFjAABOAABmAACiAAICAACkAlVTAkkVAjnJAjODAAEwAjYhAjRjAABKAjXlAjUNAABWAjWLAAAYAAACAACMAjmjAjbLAAAYAjlNAjidAjfbAAAiAjhlAAECAACcAjklAAECAACcAAACAABSAkjNAkGLAjrDAABIAj5jAj0dAjvpAADWAjxhAABKAjzlAABOAACcAj2hAABKAj4lAABOAACcAkBdAj8bAAAiAkAhAj_lAAE4AACMAABSAkFhAkElAAE4AACMAABSAkUhAkTDAkKlAACEAkQdAkNbAAAiAkPjAABKAACmAkSjAABKAACmAAAAAkilAkddAkcDAkZbAAAiAkbjAAB-AABMAAAAAkhDAkgjAAB-AABMAAAAAACcAAAKAlCDAknLAABIAk7JAk2NAk1jAkshAAEuAkydAkvbAAAiAkxlAAB-AACcAk0lAAB-AACcAABmAk6hAk5jAAEuAABmAAD6AlBlAlANAk_jAAB-AABmAAAKAACoAlUlAlThAlMNAlLjAlIJAABWAlKLAABOAAAAAABmAlSJAlRjAlQLAABMAAACAABmAAAKAAE-AACkAl9lAl8hAlvNAlgjAlbLAABOAldJAABWAlfDAAB-AAAAAluDAlpbAlkdAAAiAlmJAABWAloLAABIAACsAlrJAABWAltLAABIAACsAAF2Al7JAl2LAlzjAABMAl1DAABIAAF2Al6DAl5jAAEuAAIKAAACAAAKAABYAACwAr4JAmBBAAAsAorFAnElAmLLAmGhAAFcAmIjAABkAmKDAABIAABSAm5nAmONAABuAmoXAmRTAAHcAmfVAmUDAACkAmWpAAEMAmedAmZbAAFCAmbhAAFcAmdjAABmAABSAAFsAmhhAAFcAmnDAmmdAmljAACMAABKAAEmAAA0Am4VAmrhAAFcAm1TAmufAAEKAmwDAAEwAm0bAmzjAAFiAABSAADsAm3pAAEMAADiAABqAnDVAm-DAm9jAACMAADOAnCTAnBhAAFcAAG-AAFuAAFmAnGNAABuAn4LAnnXAnWVAnLTAAAYAnNDAABIAnRhAnQnAACiAACWAnVjAnUnAABmAACWAABSAnkTAndhAnapAADiAncnAABYAACWAnjnAngjAACsAniDAABIAABSAACWAnmDAABIAAA0AnxhAnqjAABMAnwVAntDAABIAnvTAAAYAAG6AAB4An3TAn0VAAAYAn2DAABIAAGiAAGmAoaVAoJDAoCXAoBjAn-TAAEwAoAnAABmAACWAABOAoGhAoFjAAEuAABOAoITAAEwAAGmAoZnAoYhAoTTAoOXAABYAoQfAAFaAoSjAABKAABOAoXXAoWjAABmAABOAAGcAAFwAACWAoqXAopnAokhAofTAABYAojDAoijAAEuAABOAAA0AooTAonpAAEoAAH4AAE4AACWAABqAqJTApSVApFhAo4XAoxLAAAYAozjAABKAo1DAAEwAo3nAABYAADOAo6jAABKApANAo9lAABWAo_DAAEwAACMApCDAAEwApELAAAYAAACApHDAAEwApJLAAAYApRNApQnApPlApOjAAECAABSAACcAAG-AAACAp4LApVDAABIAprXApghApZnAABYApfNApcpAADiApelAABWAAGuAAG8ApknApjjAACsAABSApqNApplApojAABOAABSAACcAAEUAp3NApylApvjAABOApxhAABWAABSAp2jAp1hAABMAACcAACMAAFKAqInAqHXAp8hAABYAqANAp_lAAF4AACcAqGlAqFdAqEpAAEoAAEqAAEmAACcAABqAAFmArTNAq8lAqTLAqOhAABWAqQDAABIAqSjAABOAABSAqxnAqkDAqXhAABWAqhVAqaXAACCAqebAqdpAAFOAADiAqgfAAFQAAIEAqjjAAB-AABKAqwdAqnhAABWAqpbAAFCAqvVAquXAqtjAABmAABSAAGcAAA0AAFsAq7DAq0hAABWAq6VAq5XAq4jAAB-AADOAABYAAESAAFuArGDArFhArALAABIArEnArDpAAFqAAIGAAEIAACcArSnArRhArQVArNLArMpAAFqAAIGArPpAAFqAAIGAAA0AACcAAEIAr3nAriLArhXAreVArZhAACiArbjAABmArdDAABIAABSArgDAABIAAA0AAGYAr2VAr1XAr0DArnjAABmArzhArqfAAFaArspAAFqArylArxbArwdAAFCAAF6AAIEAABOAAHOAAACAAGYAADoAAF8AwqLAt7NAs6lAr9FAABuAstnAsYXAsBVAAE2AsJBAsEhAACAAsGTAAFIAsIjAABOAABKAsLDAABIAsXTAsOpAAFOAsQfAAFQAsWbAsThAABYAsVjAABOAABSAAGsAAA0AsajAABOAskhAsdBAACAAsjTAsgVAAE4AsiDAABIAADKAAAgAssTAsrVAsoDAABIAsqBAAA8AABSAAF0AAAgAs5TAs4hAsxBAACAAszVAAE4As1jAABOAs3DAABIAADGAADEAABeAs8FAABuAteBAs_DAABIAtPTAtCVAAA8AtKXAtJnAtGhAABYAtIjAAFMAACMAAGuAtOjAtNhAABEAAIIAACMAtVhAtUnAtTjAABEAACMAABeAtdVAtcXAtbnAtajAABmAACMAABeAAAgAABQAtwTAthDAABIAtvnAtujAtpVAtmXAABmAtohAABKAACcAttXAtshAABYAACcAADKAACMAAFYAt6nAtzDAABIAt5VAt4XAt3jAABmAACMAAAgAAA0AABeAvfTAuuBAuXhAuMXAuBVAAA8AuDnAABYAuFpAADiAuHDAABIAuLFAuKlAACcAACWAAG8AuOVAAA8AuQjAABEAuWlAuTFAACcAuVDAABIAAFKAAB4AuZVAAA8AulXAuknAujlAueFAACwAugjAAFMAuiDAABIAABUAABWAADEAutjAuslAupFAABkAurDAABIAAFKAABWAAF0AveFAvPlAuyjAABkAvMnAu9XAu2VAABgAu4pAAEMAu6DAABIAu8hAABYAABSAvJVAvADAABIAvGbAvDfAAEKAvFhAAGCAABSAvIfAAEKAADsAvLpAAEMAADmAvODAABIAADGAvRDAABIAvdnAvcjAvXXAvWhAABYAABWAvbVAvahAABKAABWAADKAAEWAACWAAAKAwpnAwoXAwFVAv0FAvllAABgAvnDAABIAvpjAABmAvrfAAD-AvzbAvyBAvxhAvwdAAD8AABcAABWAAEWAAD4AwEBAv3DAABIAv5jAABmAwDhAv8fAACGAwCbAwBdAwAlAAFCAACMAABcAAD4AABUAAAKAwfFAwWlAwJjAABkAwRbAwQhAwNBAACcAwPDAABIAAA0AABKAwVdAwUfAAEKAAD4AAAiAwehAwbBAwajAABEAAECAwdDAABIAAA0AABWAwnBAwkhAwjDAABIAAFEAwmDAABIAAFEAAAKAAAgAABeA0OnAyhNAxclAwvFAABuAxPVAxAXAwzDAACCAw_BAw2TAAFIAw6bAw5dAAFCAABcAw-dAw9fAAFQAAByAABcAAAAAxOTAxHBAxEhAACAAxGjAAB8AABMAxNDAxKhAACEAxMjAAB-AABMAAAAAAAgAxbTAxaXAxTBAAFIAxZDAxWhAABYAxYjAAB-AABMAAAAAABqAAAYAySVAyDBAx4hAxvXAxiTAABYAxkDAAE-AxmFAABuAxqbAxpdAACIAABcAxudAxtjAABmAACMAABcAx3TAxyFAABuAx0DAAA0Ax2jAABKAACMAAAgAx8XAx7jAABmAABMAyCTAx_FAABuAyBDAAA0AAB0AAAgAyFFAABuAyRDAyKXAyJjAABmAACmAyQTAyPhAyOjAABKAACmAACcAAAgAAAAAygXAyfTAyWhAABYAyYFAABuAyeBAydDAycjAAF2AABMAAB0AACcAAAYAABqAzxTAzIXAyzBAymhAABYAyylAypFAACwAyxDAysVAAA0AywdAyvjAAF2AABMAAEmAAACAABWAzHFAzElAzDDAy4VAACkAy6pAAEMAzCdAy9bAAFCAy_hAABYAzBjAACMAABMAAEmAAAAAzGhAABYAABWAAAKAzwVAznFAzelAzRBAzOhAACcAzQjAAFAAABMAzdDAzabAzVfAAEKAzXhAABQAzZjAACMAABMAzcfAAEKAADsAAAAAzmhAzjBAzijAABKAABOAzljAABKAABOAABWAzvBAzshAzrDAAA0AAACAzuDAAA0AAACAAAKAABqA0NVA0MXA0DFA0AlAz3DAACkAz_dAz6bAAFCAz8pAAEMAz-fAAEKAAD4AABcA0CjAABmAABOA0LDA0KBA0HhAAE-A0JjAABmAABMAAAKAAACAAAgAAAYA0eTA0dVA0chA0ZBA0WlA0VjAABKAADOA0YjAABKAADOA0bjAABKAADOAADEAAFmAABeBJXBA_CFA5nDA2cJA0lNAAAKA0nLAAAAA1ZPA0-XA0rVAADKA0tTAAAgA03lA0wnAAFYA0yhAACcA00fAAASA02jAACMAABKA09hA06nAADEA08pAAFqAAH4AAE4A1GnA1BlAAFYA1DhAADEA1FjAADGAABOA1QlA1JhAACcA1PTA1MVAAA0A1OjAACMAABmAABYA1YVA1TTAAA0A1XhA1WjAABSAABOAABYAAE2A19VA1ulA1djAACMA1tnA1gXAACkA1ihAACcA1qbA1lfAAFUA1nTAAA0A1ppAAGwAADiA1sfAAFWAADsAADOA12XA11nA1yTAAA0A10jAABmAABOAACWA16hA15jAABSAABOA18TAAA0AAGmA2JlA2InA2HXA2CTAACwA2EhAACcA2GjAACMAABKAABqAAFmA2bXA2anA2TTA2OhAABYA2SdA2RjAAF2AABOAAEmA2ZhA2YdA2XjAABSAABOAAEmAAE4AACWAABqA4IPA29NA2mnA2hLAAACA2jhAAEUA2ljAAHyAABMA2uXA2pLAAACA2rVAAFKA2tTAAGYAAAYA2wLAAACA24hA2zjAABSA23VA22TAAA0AACsAABmA28VA27TAAA0AABYAACiA3vLA3EnA3BhAAG-A3DlAAE6AABWA3gXA3HTAAGcA3JVAABqA3XjA3MlAACMA3SdA3PfAAASA3RbAACKAAD4A3WbA3VhAABSAABWAAAoA3flA3afAAASA3ebA3dhAACcAABKAAD4AAECA3qTA3njA3klAACMA3mhAABSAABWA3pVAAA0AABmA3uhA3tlAACcAAF4AABYA39lA3yhAACcA32TA31jAACMAABMA36XA35jAACMAABMA38jAACMAABMA4DVA4CjA4BhAABSAABWAABOA4HhA4GjAABSAABOAABWA46TA4fhA4MVAAA0A4aLA4PNAAACA4RjAABSA4XXA4UnAABYA4WlAACcAACWA4ZlAACcAAB4A4enA4dXAABYAABqAAFmA4hVAAA0A4vLA4kNAAACA4ojA4nlAACMAABWA4uXA4tlA4snAACwAADEAABWAAF0A45XA44nA4zlAACwA43NA42jAAF2AABMAABWAADEAABqA5mnA5JNA4-LAAACA5IVA5HXA5ClAACkA5EhAAE-A5GjAABmAABMAAAgAAAYA5lXA5UVA5NhAAE-A5PjAABmA5TdA5SlAACkAABWAABcA5kLA5dhA5cdA5ZlAACcA5bjAABSAAECAABcA5jjA5idA5hlAACMAABWAABcAABKAAAYAAAgAABeA_BVA8IJA7NnA6KlA5tNAAAKA59XA5wLAACoA5yTAACwA50PAAFYA56bA53fAAFUA55dAAFCAAAUA58fAAFWAAHYA5_PAAFYA6BfAAFWA6JLA6EhAACcA6GTAAAYA6IjAACmAAD0AAAQA6sXA6XTA6OLAAAYA6QPAAAgA6SfAAEiA6UNAAAKA6WjAABmAABOA6phA6aLAACiA6cPAADEA6eNAAAKA6kbA6hfAAFUA6jjAABmAABOA6odA6njAABmAABOAAAiA6rjAABmAAD0A6uNAAAKA6-PA6xhAADEA65jA60LAADOA62TAADAA64pAAEQAADiA69LA68TAAAYAAD0AABOA7MjA7FfA7ChAAFaA7ETAAFgAAGmA7LLA7IhAABMA7KTAAAYAAGmAAAQAADuA7hLA7gjA7bXA7STAAAYA7UhAABMA7WPAABqA7YNAAAKA7alAACmAACWA7dhAABMA7fTAAAYAABYAAFkA7zPA7kNAAAKA7yjA7rXA7oTAAAgA7qlAAHaAAHiA7xlA7uhAACcA7wTAAFAAABYAAHiAAFkA71NAAAKA8HlA8GfA8FjA76TAAFAA78bAAFUA7-hAACcA8EXA8DdA8CpAADmAADgAAAiAABYAADOAADcAACWA98TA9jnA80NA8dPA8OXAAGYA8QlAACWA8SjAAHwA8UhAAEUA8adA8XpAAEOA8ZLAADoAABMA8cLAADoAABMA8lXA8gLAADoA8ihAABYA8kjAABmAABMA8rjA8oLAADoA8qfAADwAAAQA8zhA8ulAACcA8wfAADqA8yLAADoAAAQAAFSA9AXA83hAABYA85jAABmA8_LA88PAABqA8-lAACwAABWAABMA9YPA9HLA9EhAAESA9GlAAE0AABWA9ThA9OdA9LlAACcA9NjAABKAABOA9QjAABKA9SlAACcAABOA9XjA9WlAAFAAABWAABMA9ejA9bhAABKA9dlAAFAAABWA9ihA9hlAACcAADuAAFSA9xLA9wjA9nNAADoA9plAAFAA9vPA9sXAABqA9uhAABKAABWAACWAAFkA93PA92jA91hAABKAAHeAAFkA97jA96hAABKAADEAADOA-qPA-pLA-AXAABqA-MNA-HnA-EhAAEUA-GpAAEQAADiA-LjA-KhAAHOAABYAAFkA-khA-ZdA-WnA-RpAAEOA-TbAAD8A-VfAAAWAAD4A-YlAACcAAF4A-jbA-gjA-dnAADOA-flAACcAAF4A-ilAACcAAIMAAAmA-ojA-nnAADOAABYAAD0AAC4A_AnA-_XA--LA-zNA-wjAABmA-yhAAD6AAD0A-9dA-2jAABmA-8hA-5bAAD8A-7fAAD-AAD4AAD0AABcAAC4AAAgAABeAAC0BFIDBC1nBAKPA_pJA_UXA_JVAADKA_LhAADEA_NTAAAgA_TlA_QNAACWA_SjAADGAABKAAGAA_WhAADEA_ilA_ZNAACWA_bjAADGA_dpAAEQA_hVA_gTAAA0AADiAADmA_oTA_ljAADGA_nVAAA0AABoAAC6A__NA_slAACWA_8XA_1VA_wLAABqA_yhAAE-A_0pAAEQAAGEA_3fAAASA_7jA_6pAAEQAAGEAAHmA_-pAAEQAAGEBAJTBACVAAA0BAILBAFjAADOBAHhAAG-AAHqAAEYAAGkBBwXBAvVBAOTAAA0BAcJBARhAAE-BAblBAUNAAGyBAWfAAG0BAabBAZdAAFCAAAaAAEkAAGABAuNBArlBAgLAAE2BAkbBAjdAAFCAABcBAmjAABmBAqdBApfAAFQAAEkAAAuBAthAAE-AAGAAAGkBBLTBAyhAABYBBENBBBlBA2JAAF4BA4LAAFyBA8bBA7dAAFCAAEmBBAdBA_fAAFQAAEkAAAuBBDjAAF2AAHmBBKLBBHJAAAABBJjAAF2AAHqAAEYBBrNBBelBBTJBBQhAABWBBSjAAEWAABKBBdLBBWfAAFQBBYjAABOBBcbBBbdAAFCAABcAAEkAAAYBBqhBBlJBBiLAAAABBkpAAFqAAGEBBpLBBojAABSAAHmAAAYAAGABBvJBBuLAAAAAAEYAAGkBC0NBCblBCGJBB1hAABWBB3jAAEWBCDVBB-bBB7TAAA0BB9pAAFOAADiBCATAAA0BCCfAAFQAAEkBCFpAAFOAADmBCWLBCJhAAFwBCVTBCQbBCNjAABOBCPVAAA0AAF0BCSjAABOBCUVAAA0AAF0AAAgBCaVBCZTAAA0AAAgAABqBCphBCejAABSBCoVBClJBCifAAFaBCkpAAFqAAGEBCnTAAA0AAAgAABoBCzTBCsVAAA0BCyjBCxLBCwpAADWAAGEAABqAABoAAC6AAAEBFHlBEkNBDZJBC6LAAAABDUPBDLXBC-VAADKBDATAAAgBDCfAAASBDEhAABWBDKbBDHdAAAiBDJjAAEWAABKAAEkBDNjAAEWBDPhAABWBDTTBDSVAAA0AABmAABYBDYVBDXjAAEWAADOAAFmBEbPBEAXBDrLBDeVAABqBDgfAAASBDijAABOBDkTAAGcBDqbBDndAAAiBDphAAFwAABKAAEkBD9bBDufAAASBD0VBDxjAAB4BDzhAAGiAABMBD8TBD3hAAGmBD5dAAAiBD7jAAG6AABMAAAYBD_fAAASAAEkBEShBEDjAABSBERVBEMbBEHLAAFwBEJdAAAiBELTAAA0AACsBEOLAAFwBEQTAAA0AACsAABmBEaTBEVVAAA0BEZLBEYjAABOAABmAACiAABYBEfLBEehAAFwAADEBEjVBEiTAAA0AABeAAFmBFGPBE3JBEsXBEpVAADKBErLAAAAAAEYBEuLAAAABE2VBExTAAA0BE1hBE0jAABSAAGoAABYAAEYBFFTBE6VAAA0BFELBE9XAAGcBFDjBFApAADWBFChAABSAAHuAABmAAEYAAGkAAEyAAC8BJWVBH5nBGKPBFbXBFOLAABqBFaNBFRlAACWBFXJBFUTAAAgBFWhAADEAAGABFZjAABmAACMAAACBF1lBFeNAACWBFoJBFnLBFihAADEBFkTAAAYBFmpAAEQAADiAAACBF0LBFzTBFsjAADOBFwdBFvhAAESAABUBFyhAAESAABUAAGkAAACBGBTBGAjBF5JAADABF7LAADOBF_NBF-pAAEQAAGEAAACAACMBGJhBGEJAADEBGILBGHjAADOAACMAAC2AAC6BHGXBGdLBGOjAABmBGclBGRNAAE2BGXJBGUhAACiBGWTAAAYAAD0BGbTBGahAABYAABUAAGkAACMBHFNBG0TBGxlBGiJAAF4BGqbBGljAABmBGnfAADeBGpdAAFCAAAUBGwdBGthAABYBGvjAABmAABMAAAuBGzjAABmAACMBHClBG9bBG4dAAFCBG8JBG7fAADeAAAUAABcBHBJBHAfAAFQAAEkAAC4BHEjAABmAACMAAACBH4NBHhlBHUJBHLfAAFQBHTLBHOhAABWBHQTAAAYBHSpAAFOAADiAAAQBHgTBHXfAAFQBHfLBHajAABOBHebBHdhAAE4AAFSAAEkAAAQAAAgBHtTBHsjBHpJBHmfAAFgBHoLAAAYAAAQBHrhAABKAADQAACMBH3hBH2JBHxfAAFaBH1LBH0jAABMAACMAAAQAAAgAAC6AAAEBJVlBI2PBIPLBH-XAABqBIOjBIBNAABOBIJTBIEJAAAYBIGpAADWBIIhAABKAAHuBINJBIMhAABMAABYAAGkAAFkBI1NBIkJBIVXBIUjAAB4AAFkBIXhAABWBIjTBIebBIbdAAAiBIdjAAECAAFkBIidBIhfAAAWAAEkAAAuAABYBI0TBIzjBIoXAAB4BIubBIrdAAAiBIthAABKAAHeBIydBIxfAAAWAAEkAAAuAAFkAAC4AAACBJUNBI7LBI6jAABOAAFkBJNJBJMjBJLfBJATAAECBJCbAADeBJEhAABWBJKXBJJdBJIpAADmAADgAAAuAABYAADcAADOBJTTBJSjBJRhAABKAADEAADOAABeAAEyAAC8AAC0BRHTBN6nBL7JBJ6XBJdhAABYBJ3VBJgjAABmBJslBJjNAAF4BJlPAAAgBJnLAAAYBJrDBJqFAACkAAHOAABSBJufAAEiBJ2FBJ1DBJyNAAFEBJ0pAAEoAAH-AABSAACcBJ5pAAEoAAH-BLKVBKdhBJ-PAADEBKQNBKBlAABWBKDjAABKBKLFBKGDAAFEBKIfAAFaBKKLAAAYAAAQBKNfAAFaBKPpAAFqAAGEBKSfAAFaBKULAAAYBKcDBKbFBKYlAABQBKajAABKAABOAAAEAAAQBKrPBKgjAADABKmlBKjNAACWBKlpAAEQAAH-BKqFBKppAAEQAAH-AACcBK9NBKylBKvjAAECBKxLAAAYAAIABK8FBK1LAAAYBK3DAAFEBK7fBK6jAAFgAABSAAAQAACcBK_LAAAYBLJlBLIFBLHjBLEfAAFgBLGDAACMAAAQAAIAAAAEAAGgBLkhBLjDBLOPAADEBLaNBLRlAABWBLVFBLULAAACAABqBLZjBLYLAABMAABqAABoBLiLBLdjAABMBLhFBLglAAB0AAB4AAAEAABqAABGBL6DBL5jBLqPBLppAAEQAAH-BL0NBLvlBLuLAABOAABqBLzFBLyLAAACAABqAACcBL4FBL3lAACMAAGgAAAEAACOAABGBNHPBMuVBMPNBMAlAACWBMMhBMDXAABYBMFLAAESBMJFBMIDAAGOAAAABMLpAAEQAAGEBMOpAAEQAAH-BMdhBMSLAAESBMcFBMVXAABYBMbDBMYlAABQBMajAABKAABOAAAAAAAKBMnLBMgjAADOBMmFBMlDBMklAAE6AABWAABSAAAKBMtjBMslBMrpAAEQAAH-AABWAABMBNGLBMxjAADOBNFhBM0XAABYBNEDBM_FBM4NAAACBM8dBM7pAAEOAADmBM-pAAEQAADmBNDlBNCNAACWAAAKAABoAABGAAHoAAH0BN5XBNKhAABYBNmNBNhLBNSlBNPVAAE2BNRjAABOAAHoBNgFBNdVBNcdBNXbAAA6BNZjAABmBNbDAAACAABSAAAMBNfDAAACAAC0AACcBNlVBNkjAABmAABMAAH0BN4FBN3dBNwjBNrVAABmBNvlBNuDAACMAAC0AABWBN2DBN1VBN0lAACkAABWAAHoAABSAAAMAAAKAAAGBP0JBPzhBPCVBORXBOALAAAYBOCPAAAgBOMNBOFpAADiBOHlAABWBOLFBOKDAAFEAADgAAC8BOQFBOPjAABKAADOAAEyBOplBOUNAABWBOiFBOXDAABQBOZLAAAYBOdPBOcjAABKAAFkBOhfBOgjAABKAADOAAAQBOoPBOlLAAAYBOnjAABKAAGoAAAEBPBFBOsLAAAYBO8NBOvDAAFEBO5PBO2dBOzpAAEOBO1jAABKAAFkBO4jAABKAAFkBO7jAABKAADOBPAPBO_jAABKAABOAACWAAC8BPWXBPFPAAAgBPVLBPQFBPJpAADiBPPDBPMNAAACBPOlAAB0AACWAAC0BPUlBPTNAABWAAEyAAC8AAFmBPyDBPnFBPcLBPbjAABMAABmBPmPBPhNBPgjAABUAABmBPllBPkjAACMAABmAAE2AABqBPxlBPqNAABWBPwPBPvjBPuLAABMAAEYAABmAAAEAAC8AABGAAEsBRGPBRFhBQmVBQLlBQANBP7XAAGmBP9LAAE4BP_jAABKAAGIBQCjAABKBQKLBQFXAABqBQJFBQIDAABQAAFkAAAKAAGIBQlFBQkNBQTXBQQLAABqBQSjAABKAAGIBQddBQWbAAAiBQYjAABKBQcDBQbLAAACAAGIAAFkBQfjAABKBQjDBQiLAAACAAGIAAFkAAGGAAC8BQ8lBQxXBQqNAAGmBQwLBQvDBQuFAAGSAAAKAAC0AAH0BQ7DBQ6LBQ5jBQ2NAABOBQ4FAACMAAAKAABmAAHUAABGBREFBRDNBRCDBRBLAAACAAH0AAC0AAGGAAC8AAEsAAGUAAD2CJqZBtzHBY8BBRNTAAD2BUbnBSiJBRRPAAGUBRThAAEsBRzVBRelBRXFAAC8BRZNAAGGBRbDAAC0BRdLAAH0AAACBRqXBRhDAABGBRjLAAHUBRljAABmBRpNBRoFAAAKAACMAABOBRyNBRtLAAH0BRvDAAC0BRxFAAAKAAGSAAGmBSPlBR2FAAC8BR4NAAGGBSKXBSBdBSAjBR9DAAFkBR_LAAGIAAACAABKBSJbBSIjBSFDAAFkBSHLAAGIAAACAABKAAAiBSOLBSNjAAGIAABKAABqBSbNBSajBSTLAAGIBSZXBSWFAAAKBSYDAAFkAABQAABqAABKBShXBSgLBSfjAAGIAABKAAE4AAGmBSkhAAEsBTWVBTDXBSoDAABGBS0FBSrlAAC8BSzNBSuPAAAEBSwjAABmBSyLAAEYAABMAABWBTALBS3PAABqBS9NBS6lAAE2BS8jAABmAACMBS_jAABmAABUBTCjAABmAABMBTVPBTGLAAFmBTMFBTJlAAC8BTLNAAEyAABWBTUpBTPDAAC0BTTNBTSlAACWAAB0AAACAADiAAAgBUIXBTxlBTaFAAC8BTwLBThNBTePAACWBTgjAABOAABKBTvDBTmPBTljAADOAABKBTqdBTpjAAFkAABKBTupBTtjAAFkAABKAAEOAAFEAAAYBUHNBT6FBT1PAAAEBT5LBT4jAAGoAABKAAAYBUGDBUFLBUCPBT_fAAAQBUBjAADOAABKBUEjAAFkAABKAAAYAABQAABWBUaLBUZPBUQNBUNFAAEyBUPjAADOAABKBUYpBUXlBUUFAAC8BUWDAADgAAFEAABWAADiAAAgAAAYBWbJBVQPBUfXAAAGBVPhBU0NBUjFAAAKBUldAAAMBUtjBUoDAABSBUqVAAHoBUslAABWAACkBUzVBUwlAABWBUyDAAC0AACMAABmBU6LBU3VAAH0BU5jAABMAABmBVKlBU9FAACcBVBVBVADAAC0AAACBVDdAAAMBVJbBVIjBVHDAABSAAACAABmAAA6BVOVBVNjAAHoAABOAAE2AABYBVqVBVTLAAH0BVpjBVWhAAHoBVoXBVZDAABGBVfFBVclAABoBVeNAAAKAACWBVnNBVkdBVjpAADmAAEQBVmpAADmAAEOAAACAABYAADOBWKNBV9hBV0LBVvjAABMBVxlAABWBVzpAAH-AAEQBV8jBV3FAAAKBV5DAABSBV7lAABWAAE6AADOBWJLBWAFAAAKBWIXBWDDAAAABWHlBWGjAABOAABKAABQAABYAAESBWalBWPhBWOpAAH-AAEQBWZXBWYLBWVFBWUpAAGEAAEQBWXDAAAAAAGOAAESAABYAACWBYdXBXOVBW1hBWgDAABGBWijAACOBWyPBWpNBWmFAAAEBWolAAGgAACMBWvlBWsFAACcBWuLAABqAAACBWxLAABqAABOBW0pAAH-AAEQBW3DAABGBXNPBXCNBW7LAABqBXBjBW-FAAAEBXAlAAB4AAB0AABMBXMlBXJFBXGjAABoBXILAABqAABMBXLLAABqAAACAABWAADEBX8hBXvPBXeNBXdLBXUlAAGgBXWFAAAEBXYjAAIABXcfBXbDAAAQAACMAAFgAAAYBXqlBXhFAACcBXpLBXoDBXlfAAAQBXnjAABSAAFgAAFEAAAYBXujBXtLAAIAAAAYAAECBX7jBX2lBXzFAACcBX1pAAH-AAEQBX6NBX5pAAH-AAEQAACWAADABYcPBYLNBYKfBYJLBYCDAAAQBYEFAAAEBYIlBYHjAABOAABKAABQAAAYAAFaBYblBYajBYTFBYSfBYRpAAGEAAFqAAFaBYZDBYYfBYXLAAAQAAAYAAFaAAFEAABKAABWAADEBY7hBYiVBYhpAAH-AAEoBY6jBYvlBYufBYnFAACcBYpDAABSBYtNBYspAAH-AAEoAAFEAAEiBY5NBY4PBY3LBY0DAABSBY2FAAHOAACkAAAYAAAgAAF4AABmAABYBjSFBdNDBZAVAAC0BaenBZDlAAC8BZjPBZGNAAEyBZgLBZPJBZKTAABeBZMjAADOBZOhAADEAABKBZRjAADOBZTfAADcBZfTBZebBZdhBZYXAABYBZadAAAuBZcpAADgAADmAABWAADeAAECBZijAAFkAABOBaLLBZmNAAACBZ4JBZpTAAC4BZrjAAFkBZ3XBZybBZvdAAAuBZxfAAEkAAAWBZ2dBZ1hAAHeAABKAAAiAAB4BaIXBaHhBZ8TAABYBaCbBZ_dAAAuBaBfAAEkAAAWBaGdBaFjAAFkAAECAAAiAABWBaKjAAFkAAB4BadXBaOjAAFkBacNBaVTBaSJAAGkBaUhAABYAABMBabJBaapBaZhAAHuAABKAADWAAAYAABOAABqBcOPBbTXBaiNAAAEBa6lBavTBamhAAC6BaoJAAAgBaufBarLAAAQBatjAACMAABMAAFaBaxjAACMBa1JBa0hAADQAABKBa5fBa4LAAAQAAAYAAFgBbIJBa9TAAAgBbHfBbALAAAQBbGjBbDbAAEkBbFhAAFSAAE4AABOAAFQBbSfBbLLAAAQBbRhBbQTBbPpAADiAAFOAAAYAABWAAFQBb9LBbWNAAACBboTBbblBbajAACMAABmBbhbBbeJAAC4BbgfAAEkAAFQBbndBbkJAABcBbmfAAAUAADeAAFCBbslBbrjAACMAABmBb8JBb1bBbwdAAAuBb0hBbzjAABMAABmAABYBb7jBb6fBb5dAAAUAAFCAADeAABmAAF4BcNjBcAlAACMBcMNBcHJBcETAAGkBcGhAABUAABYBcLhBcKTAAD0AAAYAACiAAE2AABmBc-XBcllBcaTBcThAAC6BcZJBcWLAAC2BcYjAACMAADOAADEBccjAACMBckJBcjLBcgNAAACBcipAAGEAAEQAADOAADABc9NBc0JBcpLAAACBcrTAAGkBczjBcwdBcvhAABUAAESBcyhAABUAAESAADOBc2LAAACBc8hBc7TBc6pAADiAAEQAAAYAADEAACWBdMLBdBNAAACBdLlBdGJBdFjAACMAABmBdKTBdJhAAGAAADEAAAgAACWAABqBfhnBdQlAAC8Bd0NBdTPAAEyBdjJBdWTAAGkBdiVBdZLAAEYBdhXBdcjAABmBdgpBdfhAAHuAABSAADWAAGcAAA0BdvXBduLBdnVAAEYBdtTBdqhAABYBdsjAAGoAABSAAA0AAAABdzVBdyLAAEYAAAAAADKBfAJBd_PBd8LBd5VAAFmBd7TAABeAAA0Bd-hAADEAAFwBebXBeKhBeDTAABYBeJVBeGLAACiBeIjAABmAABOAAA0BeajBeNVAABmBeTbBeSLBeRTAACsAAA0AAFwBeZLBeYdBeXTAACsAAA0AAAiAAFwAABSBexLBegbBeffAAEkAAASBewfBerVBekTAAAYBeqhBepdBeojAABMAAG6AAAiAAGmBevjBeuhAABMAAGiAAB4AAASBe_VBe-fBe9jBe8TBe3bAAEkBe7dBe6hAABKAAFwAAAiAAGcAABOAAASAABqBfgLBfHPBfEVAAFmBfGjAADOAAEWBfRXBfQjBfPhBfMTAABYBfOVAABmAAA0AABWAAEWBffVBfeTBfdfBfchBfXbAAEkBfbdBfajAABKAAEWAAAiAABWAAASAAAgAADKAAAABiNPBgoXBflNAAAEBf_lBfyhBfpTAAC6BfxVBfsjAABoBfuLAABqBfwpAAGEAADWAAA0Bf-jBf1VAABoBf5JBf4TAAAgAAA0Bf9fBf8pAAGEAAFqAAFaAABSBgVJBgGLBgDVAABqBgFTAAAgAAA0BgUhBgJTAAAgBgPbBgOjBgNVAAF0AAA0AABOBgTjBgSVAAF0AAA0AABOAAFwBgnhBgmjBgbVBgapAADmAAFOBghbBggTBgffAAEkAAFQAAA0BglTBgkpAADiAAFOAAA0AAEWAABWBhqVBhPTBgwNBgtJAAGkBgvLAAEYAAAABg-lBgzhAAGABg5JBg2LAAAYBg4jAAHmAABSBg9LBg8pAAGEAAFqAAAABhKJBhBLAAAYBhJfBhIjBhFbAAEkBhHdAABcAAFCAABOAAFQBhOhBhNjAABKAAEWAABWBhphBhYNBhTLAAEYBhXJBhWjAAHqAAF2AAAABhclBhbjAAHmAAF2BhoJBhnLBhkbBhhdAAAuBhjfAAEkAAFQBhmdAAEmAAFCAAFyAAF4AABYBiMTBh_JBhuNAAGkBhylBhxhAAGAAAE-Bh-LBh7bBh6jBh3dAAAuBh5fAAEkAAFQAABmBh9dAABcAAFCAAE2BiLhBiClAAGABiKNBiJfBiGbAAEkBiIdAAAaAAFCAAG0AAGyAAE-AAA0BivJBiaNBiRTAAGkBiZVBiULAAEYBiYjBiXhAAHqAAG-AADOAAA0BiulBifXBiepAAGEAAEQBinVBimfBijjAAHmBilpAAGEAAEQAAASBitLBishBirpAAGEAAEQAAE-AABqAACWBjFXBjEhBi5lBi0TAAC6Bi4jBi3VAABoAAA0AADGBjDNBjCjBjBpBi-VAADmBjATAADiAAA0AAEQAADGAACWAADEBjRVBjQhBjPTBjKlAAGABjONBjNjAABKAADGAACWAAAgAADEAADKBouDBjVVAAC0BmPJBkcTBjvPBjanAABeBjcXAAAgBjeLAAC4BjqNBjhdAABcBjpjBjkhAAD0BjobBjnfAAD4AAD-AAD8AABmBjujBjthAAD0AAD6AABmBjxLAAC4BkbXBkQNBj5hBj2jAAD0Bj4nAABYAADOBkFdBj8bAAAmBkAjBj_lAAIMAACcBkEnBkDlAAF4AACcAADOBkJnBkIlAAF4AACcBkPpBkObBkNfAAD4AAAWAAD8AAEOBkWnBkTjAAFkBkVhAABYAAHOBkahBkZpAADiAAEQAAEUAABqBk2nBkpLBkkPBkhjAADOBkjhAADEAABKBkmjAAFkBkohAAHeAABKBkrjAAFkBk1NBk0lBkvPAACWBkzXBkyhAABWAABKAABqAAFAAADoBlmNBlbXBlEPBk_jBk8hAAFSBk-lAADuAACcBlDhBlClAABWAAFAAABKBlWLBlLhBlIjAABMBlKlAABWAAFABlRdBlQjBlPlAABOAACcAABKBlVlBlUjAABOAABKAACcBlahBlZlAABWAAE0AAESBllhBlkjBlfLAABMBljPBlilAABWAACwAABqAABmAABYBl-PBl3XBlyjBlrhAAFSBlxlBlwfBlvLAAAQAADoAADqAACcBl2LBl1fAAAQAADwAADoBl9LBl8hBl7jAABMAABmAABYAADoBmOXBmNlBmMjBmLhBmGdBmFLAABMAADoBmKpBmJLAABMAADoAAEOAAEUAAHwAACWAAGYBnLnBm4LBmnPBmmNBmVlAACWBmXfAADcBmZjAADOBmlTBmkbBmjhBmeXAABYBmgdAAAiBmipAADgAADmAACcAAFUAAFAAAAKBm3NBmqjAAFkBmyXBmtlAAHiBmxhBmwTAABYAAFAAACcBm2TBm1lAAHiAAHaAAAgAAAKBm6jAAFkBnAXBm_hBm-TAABYAAAYAABMBnKTBnJhBnIPBnHNBnGlAACWAACmAAAKAABqAABMAAAYBoPlBnuXBntNBnePBnRjAADuBnZfBnULAAAQBnYhBnXTAAGmAAAYAABMBndhBncTAAGmAAFgAAFaBnshBnljBniLAABOBnkTAAD0AAAYBnrLBnqTBnppAADiAAEQAADAAADOAADEAAAKBoETBnzhBnyjAAD0AABmBoDLBoCPBoBNBn8bBn5dAAAiBn7jAABOAABmBoAfBn_jAABOAABmAAFUAAAKAADEAACiBoOLBoNPBoMfBoLNBoKjAABOAABmAAAKAAEiAAAgAAAYBotNBoeXBodPBocfBoVLAAAQBobhBoaTBoZjAAD0AACmAAAYAACcAAFWAAFYBosLBorTBoqPBolbBokfAAHYAAFWBopfBoodAAAUAAFCAAFUAAFYAACwAACoAAAKBr6JBqPPBpeTBoznAABeBpRNBo2XAAAgBpIVBo5LAAAYBpBhBo8jAABKBo-dAABcBpAlAABWAACMBpDdAABcBpHlBpGjAAECAABSAACcBpQhBpPjBpMdAABcBpOlAABWAACkAABmAAE-BpdLBpUVAAAYBpWXAAAgBpclBpbhBpajAABMAABmAAE-AACkAAACBp6hBp5VBpsLBpjXAABqBplnAADEBprlBpoNAABWBpqjAABMAAF2AACwBp4NBp1jBpwXAAF0BpylAABWBp0nAADEAACwBp3lAABWAACMAAACAAA0BqOVBqBLBp-nAAFmBqAXAABqAABYBqNNBqMjBqHXBqGlAAB4AACcBqLnBqKlAACWAACcAABYAABSAAACAAA0BrbNBqqLBqdlBqYVBqVhAABWBqXjAABOAABSBqajAABOBqchAABWAABSBqphBqmTBqjXBqijAABMAACMBqljAABMAACMBqojAABMAACMAACcBrWnBq7XBqyTBqvhAABYBqxlAAF4AACcBq2jBq1VAABmAAA0Bq6lBq5hAABWAABSAACMBrVTBrUVBrHjBrAlAAECBrGfBrDbAAD4BrFhAABKAACcAAASBrTlBrOdBrLbAAAoBrNhAABWAABSBrSfBrRbAAD4AACKAAASAACMAABqAAGcBrahBrZlAABWAAE6AAG-BrznBrsXBrrLBrkhBrhVAACiBrjTAABYAAA0BrqjBrnVAABmBrpTAACsAAA0AABSAAACBryLBrxVBrwTAAAYAAGYAAFKAAACBr5LBr4hBr3jAABMAAHyAAEUAAACBtyNBtxLBtAPBsdVBsSlBsBXAABqBsDnAACWBsLTBsGhAAE4BsIdAAEmBsKjAABOAABSBsRhBsOdAAEmBsQjAABOAAF2AABYBsUnAAFmBsWXAABqBscTBsbhBsajAABKAACMAACcAACwBstlBsmXBsjhBsiTAAGmAAA0BsljAABOAABSBsonAACWBssTBsrjAABOAABmAAA0Bs_jBswnAADOBs-XBs9hBs2bBs1fAADsAAFWBs8fBs7TBs6pAADiAAGwAAA0AAFUAACcAACkAACMBtcXBtVnBtMlBtFVAAE2BtLTBtIhAABYBtKjAABOAABSAAA0BtUhBtPTAABYBtTVBtSjAABmAACMAAA0AACcBtblBtahBtZjAABOAADGAADEAAFYBtwVBtvTBtmlBthhAAE4BtlnBtkpAAH4AAFqAADEBtunBtthBtsfBtrjAABKAACMAAASAACcAAFYAAAgAADKAAAAAAAKB8VPB2cJBxrLBuInBt5TAABeBt7VAAFmBt9hAADEBuBBBuAjAADOAABKBuFlBuEjAADOAABKBuHjAADOAABKBv2NBunTBuMVAAAYBuOXAAAgBuYFBuRDAAACBuTBAAAKBuXhBuWjAABMAABmAAE-BuclBubjAABOAABmBumDBufdAABcBulbBukpBujfAAD4AAEKAAEMAAFCAACkBvRXBuqVAABqBu0FButBAAAKBuxhBuwDAAACAAA0BuzDAAACAAA0Bu-lBu3hAABWBu7BBu6jAABOAABKBu9jAABOAABKBvMBBvBDAAAABvFbBvEfAADsAAEKBvLfBvKhBvJjAABMAACMAABQAAEKBvQhBvPjAABMAAFAAACcBvnBBvUFAAAKBvYlBvXhAABWAABYBvaDAAAABvmVBvlpBvedAAEmBvkbBvjhBvijAABMAACMAABYAAFCAAEMAACkBv1hBvqlAABWBv0FBvtDAAACBvzVBvwdAAEmBvyjAABMAAF2AAA0AACwAABYBw8lBwHVBv6XAABqBv8TAAAYBwGhBwFFBwABAACcBwCDAAB0BwEjAABMAAF2AABuAABYBwXBBwWFBwLDAAAABwTXBwOTAAAgBwQhAACcBwSjAACmAABKBwVjAACmAABmAABuBwjhBwgXBwbTAAAgBwfFBweDAAB0AAA0AABuBwijAABMAABmBwtXBwmTAAAgBwsFBwrDBwqjAACMAABKAAA0AABuBw7TBw6DBw5FBw2bBwzdAABcBw1jAACMAABmBw4dAABcAACIAABuAAE-AABYBxqFBxLVBxATAAAYBxCXAABqBxKBBxFDAAAABxJhBxIjAABMAAB-AABYAAFIBxbXBxOTAAAgBxWBBxRDAAAABxVhBxUjAABMAAB-AACEBxahBxZjAABMAAB8AACABxpDBxeBAAAABxoTBxlbBxidAABcBxkfAAByAAFQBxndAABcAAFCAAFIAACCAABuB0bNBy4TBxvnAABeBxxXAAAgByVVBx8FBx1BAAAKBx5hBx4DAAFEAABIBx7DAAFEAABIByGlBx_hAABWByDBByCDAAA0AABIByFjAAECAABEByUjByNbByKdAAAiByMfAAD4AAEKByPhAABKByTBBySDAAA0AABIAACcAABkBynFByYBAAAKBymDByljBychAABUBykfByfbAAD4ByhdAABcByjlAACMAAFCAACGAABmAABIBy3lBy2DBy1jBy0fBytbAAD4ByvBAAEWByxhAABWByzdAABcAAD8AAD-AABmAABIAABgBzqBBy7FAAAKBzLlBzKDBy_nAACWBzBjAAEWBzHXBzEVAADKBzGhAABWAABKBzJhAABWAABYAABIBzpjBzQnBzPDAADGAABIBzgXBzVVBzUpAADmAAEMBzfDBzabBzZfAADsAAEKBzefBzdhAABSAAGCAAEKAABIBzoVBznpBzmDBzlhAABSAABYAABIAAEMAABgAABkB0ChB0BVBz2XBzvjAAF0BzxlAABWBz1FBz0DAAFKAABIAABkBz4nAADEBz6lAABWB0AFBz_jBz-DAABUAABIAAFMAACwAAA8B0OXB0NVB0MjB0HlAAB4B0LFB0KDAAFKAABIAACcAABEAAA8B0aVB0ZnB0YpB0XDB0UFAAG8B0WlAACWAACcAABIAADiAABYAAA8B1dlB1cFB07BB0qTB0hnAABeB0pDB0kVAAA0B0mXAAAgB0ojAACMAABmAABIB06DB0tnAAFYB0vjAACMB01VB0yXAADKB00hAACcAABYB05XB04hAACcAABKAABmAABIB1bDB1MTB1HhB1AVAABQB1CXAAAgB1EnAABeB1GjAACMAABmB1JnAABeB1LjAACMAABEB1aVB1TXB1QjAACMB1ShAAIIAABEB1VnAAGuB1ZhB1YjAACMAAFMAABYAAA8AABIAABuB2bFB1snB1hTAABeB1jhAADEB1rBB1qVB1pjB1oDAADGAABIAABOAAE4AACAB2CXB2BjB14hB1xTAAAgB1zVAAF0B13DB12BAABSAAA8AABIB2ABB17TAAAgB1_VB1-DAADKAABIAAE4AACAAABOB2aVB2TBB2SDB2HTAAA0B2RpB2QfB2LbAAGsB2PhB2OjAABSAABOAABYAAFQAAFOAABIB2ZhB2YTB2XjAABKAABOAAFIAACAAAE2AABuB8UBB5rFB4OTB3FNB2inAAF8B24LB2lVAADoB2nXAAGYB2pDAAACB23jB2shAAHOB22fB21pB2wlAABOB2ybAAIEB20dAAF6AAFCAAFqAAFaAABmB26XAAGYB2-VB29DAAA0AABIB3EhB3DjB3CDAABSAABIAABmAACiB3dlB3UDB3JnAAEIB3LhAACcB3NVAAA0B3RLB3QpAAIGAAFqB3TpAAIGAAFqB3WhAACcB3cLB3ZnAAEIB3bpAAIGAAFqAABIB4HLB3qnB3hDAAFuB3phB3kVAAESB3mXAABYB3ojAADOAAB-AABWB34DB3tdAAFsB33hB32bB3xVAAA0B3zXAAGcB31jAABSAABmAAFCAABWB4GhB39VB38jAABKAAB-B4FXB4CbB4BfAAIEAAFQB4EpAADiAAFOAACCAABWB4NhB4MDB4LjAABSAABOAABIAABWB5GVB4hLB4SnAAFmB4UXAABqB4ghB4dNB4YlAACcB4adAAEmB4cpAAEqAAEoB4flAACcAAF4AABYB5FDB4wXB4lNAAFKB4rlB4ojAACMB4qhAACcAABMB4vjB4uhAABSAABWAABOB48hB45nB40NAAEUB42lAACcB44jAABSAABOB47jAABSAACsB5EnB4_NAAG8B5DpB5ClAAGuAABWAADiAABYAABIB5UhB5TDB5SLB5LNAAACB5NnAAG-B5PlAACcB5RjAABSAAECAAAYAAEwB5iXB5hjB5cNB5bDB5aLAAACAAAYAAEwB5glB5fDAACMAAEwAABWAABKB5qLB5pjB5oDB5nnAADOAABYAAEwAABKAAAYB7TlB7SNB6hLB6AVB5xXAABqB5znAACWB55hB52TAAE4B54pAAH4AAEoB5_TB58DAAA0B5-jAABOAAEuAABYB6SDB6DnAACWB6FhAAFwB6LTB6IXAAGcB6KjAABOAABmB6RXB6QfB6PjAABOAABKAAFaAABYB6aXB6XhB6WTAAGmAAEwB6ZjAABOAAEuB6cjAABOB6gTB6fnAACWAABmAAEwB6zXB6qhB6lTAAGmB6pVB6oDAAGiAABIAAAYB6yjB6tVAAB4B6xDB6wTAAG6AAAYAABIAABMB7FVB64TB63DAAA0AABIB7AhB67nAACWB6_jB6-DAABSAABIAACsB7EpB7DnAACWAABYAADiB7RTB7QDB7NhB7KjAABSB7MnAACWAABmB7PnAACWAACiAABIAAAYAABuB8NLB7gnB7XVAAFmB7dDB7aTAAFuB7chAAG-AAFcB7fjAADOAACMB8MNB7zXB7kVAABqB7yhB7pTB7opAADiAAEMB7xfB7wDB7tbAADsB7vjAABSAAFiAAEwAAEKAAFcB8LTB7-VB79hB74DAAA0B76dAAEmB78jAABKAACMAAFcB8KDB8JpB8CdAAFsB8IbB8HhB8GjAABSAABmAAFcAAFCAAEMAACkAAHcAABuB8ThB8SjB8RDAABSAABIAABkAAFcAAAsCGhnCCoXCAhFB_OBB9DTB8clAACwB8ehAABYB8sNB8hJAAAKB8nLB8kDAAACB8mjAAIKAAEuB8rjB8qDAAF2AABIAABMB88jB8vDAAF2B81bB80JB8zLAACsAABIAABWB87dB86JB85LAACsAABIAABWAAAiB9CLB9BJB9ADAAAAAAB-AABWAABOB91VB9YDB9HlAACkB9JhAAE-B9RNB9MJAAAKB9OjAABmB9QLAAACAABMB9TjAABmB9XJB9WLAAAAAABOAABWB90LB9hJB9clAACoB9eNAAAKB9gjAABmAAB-B9nNB9khAAD6B9mjAABmAAEuB9pjAABmB9zhB9udB9tlAACcAAB-B9ybB9xlAACcAAB-AAAiAAEuAABIB-zJB94NAAAKB-WLB-JhB98lAACcB-CdB9_DAAAAB-BjAABMAAB-B-EDAAAAB-IbB-HjAABMAAB-AAAiB-LDAAAAB-VlB-QdB-PjAACmAABKB-UbB-TjAACmAABKAAAiAACEB-yDB-ljB-edB-bhAABSB-dlAACMAAE4B-kbB-hhAABSB-jlAACMAAE4AAAiB-rdB-qhB-plAACcAABOAABKB-xpB-whB-vlAACcAABOAABKAADWAABIB_NDB_EhB-3jAABSB_DLB-6NAAACB--dB-9lAACcAAECB_CbB_BlAACcAAECAAAiAAAYB_MjB_HlAACMB_LNB_KLAAACAAAYAABWAABKAAEwCAQDB_nVB_SlAACkB_chB_bJB_WNAAICB_YLAACiB_ajAABmAABOAAAsB_mJB_lNB_gTAAFEB_ijAABmB_kLAAACAABEAACAAAAsCAPJB_6TB_xNB_shAABYB_uLAAACB_wjAAH8AABEB_zhAABYB_5lB_2LAACSB_4jAACMAABEAACACAOLB_9NAAACCADhCAAlAAB0CACjAABMAAB8CANlCAIdCAHjAACMAABKCAMpCALjAACMAABKAAEOAACAAAA8AAAsCAgJCAfLCAYhCAVVAACiCAXTAABYAAA0CAejCAbVAABmCAdTAACsAAA0AABSAABIAAAsCCnNCBmlCBBJCAuLCAnVAAE2CApTAAF4CArhAABWCAtjAABOAABKCAwTAAF4CBADCA5BCA0VAAGqCA2jAAEWCA4hAABWAABKCA7hAABWCA_jCA-VAABmAAA8AABEAABICBVLCBEVAAE2CBUBCBNDCBIhAAFwCBKTAAFyCBMjAABOAABKCBTTCBQhAABYCBSjAABOAAEuAAEwAAAsCBlBCBkDCBdhCBaVAAE-CBcTAABYAAAYCBjjCBgVAABmCBiTAAF2AAAYAABMAABIAAAsCCMhCB5jCBqVAABmCBsTAABYCB0DCBvBAABSCBzJCByLAABMAAA8AAAsCB4JCB3LAABMAABIAAEwCCLLCB8TAABYCCEVCB_JAACiCCDBCCCDAAE-AACMAAAsCCKJCCJBCCIDAAAAAACMAAFAAAFiAABkCCmJCCfjCCQVAABmCCYTCCXBCCUDAAF2CCWLAACsAABIAACcCCeBCCdDCCcLAAAAAAGCAABQAACcCClLCCkBCCjDAAAAAACMAACcAABkAAFcAABuCFOVCENTCDWFCDBBCCulAAEICCwDAAA0CDALCCzNAADoCC_fCC2JAAAYCC-hCC5bAAIECC9dCC8jAABKAAB-AAAiAABWAAASAABICDRDCDQJCDFNAAFECDPfCDIlAAGuCDKLAAAYCDOhCDNjAABKAABOAACAAAASAAAsCDVLCDUJAAAYAAAsAABICEMNCDxlCDmJCDbLAAAYCDlDCDeBAAA0CDkfCDhhAABWCDjjAAECAABEAAASAABICDsLCDphAAE4CDrpAAH4AAFqCDwDCDvBAAA0AAAsAABICD_JCD0LAAAYCD-fCD9jCD8DCD5BAAA0CD7hAABKAACcAABIAABkAAASCELhCEKfCEDjAABKCEJLCEIBCEHDAAA0AACMAAAsAABkAAASAAFcAABuCFNBCFMJCEpFCESNAAAKCEYlCEVDAAGuCEXLAAHSAABICEofCEhDCEghCEdLAAAACEfjAABSAABOAAGmCEnLCEmhCEljAABMAAB-AAGmAABIAAASCFLNCE2lCEtDAAGqCE1LCE0fCExhAABWCEzpAAH4AADiAAASAABICFALCE_hCE6DAAAACE-fCE9jAABMAACMAAASAAGQCFKDCFJpCFIfCFHhCFGjAABSAABkAAGQAAASAAGEAABIAABuAAAgAAGaCGgDCFvBCFuLCFTJAAAACFtTCFgFCFXlAAEICFZNAAACCFffCFehCFdjAABSAAB4AABWAAASCFsNCFnlCFkhAAFwCFmjAABOAAF0CFrjCFqhAABSAAFcAABsAABuAAAgAABqCGfTCGefCGLjCGKJCF9NCF8LCF3FAAACCF5lAABOCF7hAABMAACcAABqCGJFCGILCGBbAAByCGDhAABMCGHdCGGlAACMAACAAAAiAABqAABuAAAsCGdhCGWlCGVJCGQNAABWCGULCGTFAAB0AABuAABqAAAsCGcFCGbLCGaNAAACAAB4AABqAABsAACQAAASAAGaAAB2CIXlCHgBCG9DCGyJCGrNCGoLAAAACGqjAAEWAADOCGxFCGuLAAAACGwjAACMAADOAABuCG8hCG1FAACcCG7NCG4LAAFwCG6jAABSAADOAABuAADECHfLCHIJCHDNCHCjAABOAACYCHHFCHGjAACmAACYAABuCHSVCHRhCHONCHNpAAH4AAEQCHQFAACcAABuAADECHeTCHdXCHchCHXFAACcCHbNCHapAADiAAEQAABuAADEAAB2AAEwAABICIWhCH9XCH8JCHxLCHmNAABWCHwFCHpDAAB0CHvpCHsVAAF-CHuTAADiAAA0AAEQAABuCH7DCH0NAABWCH6pCH5FCH4jAACMAADOAABuAAEQAABIAAAsCIVTCIMDCIDNCICJAABWAAAsCILFCIGVAABQCIKLCIJJAAB0AAAsAABqAABuCIULCITVCIQNAAE4CISJAAAYAAAsAAB2AABIAAGaAACUCJpFCJoNCI9JCIuLCIdBAAAKCIthCIgDAAACCIoXCInpCIkVAAF-CImTAADiAAA0AAEQCIsTCIrVAAAYAAB2AAGaAACUCI8DCIxBAAAKCI7hCI2XCI1jAABUAADOCI6TCI5VAAFEAABqAAGaAACUAABICJnhCJWDCJLTCJKBCJDVAAA0CJFjAABSCJJXCJIpAADiAAEQAABmAAAsCJVXCJOLAAACCJUVCJTjCJSpAADmAAEQAADOAAAYAAAgCJmLCJdVCJcBCJbpAAEqAAEQAAAsCJlXCJkTCJjBCJipAADiAAEQAAAsAAEwAAB2AABIAADEAACWAABaCZYnCSxXCOYVCLfTCKIPCJxJAAAgCJzhAABYCKDBCJ2DAAA0CJ4jAABmCJ8NCJ7LAABqAABMCKCHCKBFCKAlAACwAABWAABUAAEuCKFjAABmCKHLAABqAABMCKKhAABYCK0BCKNDAAA0CKPjAABmCKvHCKgFCKTlAACwCKfdCKaJCKXLAAAYCKZNAAAKAABOCKeLCKdNAADoAABWAABMAAAOCKqLCKpdCKkJAAAYCKoNCKnlAAE2AACMAABUAAAOCKuNCKtpAAFoAADWAAACCKzLCKyJAAAYAAEuAABICLKJCK3jAABmCK5LAAAYCLJHCLIDCLBFCK-lAACkCLANAAFEAABOCLHNCLGdCLFlAAF4AACcAAAOAAHOAABSAABECLeHCLNjAABmCLdDCLSFCLRpAAG4AAFqCLcNCLbLCLadCLXbAAA6CLZfAAG2AAFUAAAOAABMAAAKAABSAAAsCOXJCMUPCLjLAABqCL_NCLmlAACWCLyFCLpDAAFKCLxHCLshAADECLujAABmCLwBAAAKAABSAABICL0jAABmCL-HCL5BCL4DAADKAACMCL9DCL8pAAG4AADWAACMAABkCMBjAABmCMNHCMIFCMHlCMGpAAEMAADWAABOCMMBCMLDAADKAAACAAEGCMTFCMSDCMRBAADKAAD2AABIAABuCOWdCNRlCMoFCMZDAACkCMhLCMchAACiCMejAABmCMgBAACoAABSCMnHCMkpAAEMCMmjAABmAADWAABICM-NCMrLAAE2CMtjAABmCM1BCMwDAAGyCM0HCMzpAAHWAADWAABICM9HCM6DCM5pAAG4AADWCM8hAABWAABSAAD2CNAjAABmCNQBCNLDCNEhAAE-CNKHCNHLAAAACNJpAAG4AADWAABuCNPLCNOhAACiAAH2AAACAAEGCNxhCNULAACiCNWjAABmCNoFCNfDCNaBAAE-CNeHCNdNAAICAABOAAD2CNnHCNmNCNjBAAAKCNlpAAHuAADWAABOAABICNwHCNvDCNsBAAE-CNupAAG4AADWAACMAABkCOPHCOONCOHDCN-FCN3bAAA-CN5LAAACCN7jAABmCN9pAAG4AADWCOGBCOBLAAAACODjAABmCOFpAAG4AADWAACcCOJjAABmCONFCOMBAAAKAABSAACMAAGeCOVBCOUFCOTNAAAKAAGeAAGAAAD2AAAOAAC-CQ-TCQ9LCPIPCO1DCOeBAAGcCOgJAAAgCO0HCOrFCOklAAE6COmNAAACCOofAAAQCOqhAABYAABWCOzNCOufAAAQCOwhAABYCOylAACWAACcAAAKAAAsCO3JAAAgCPDNCPCBCO7FAAGYCPBHCO-hAABYCPAjAADOAADCAAC0AADICPFhAABYCPHjAADOAADCCP8BCPLhAABYCPnJCPcNCPPlAAF4CPRFAAAKCPZHCPUDAAAACPYdCPXjAACsAACMAAAOCPbDAAAAAAC0CPmdCPjFCPglAACwCPijAACsAAHgCPlDAAAAAAGKAAAOCPrHCPqpAAFoAAFqCP1FCP0jCPvNAAIKCPzdCPylAACwAABWAAAOAADCCP7NCP6lCP5DAAFyAAC0AAFcAABuCQiJCP_hAABYCQNNCQClAAF4CQMFCQFDAAACCQLHCQKdCQJjAACsAABSAAAOAAC0AACcCQfHCQedCQbFCQYlCQTbAAFCCQVDAACSCQXfAAEKAADeCQajAACsAAHgCQdjAACsAAHsAAAOCQhjAACsAAHoCQ8HCQlhAABYCQvFCQqlCQppAAEMAAFqCQuNCQtDAAACAADIAABWCQ7NCQ6DCQ5dCQ4lCQ1bAAFCCQ3jAABOAADCAACcAAAOAADIAAAKAAAsAADMCSwJCSDNCSCLCRVPCRQDCRFFAAACCRHBAAAACRPHCRKfAAAQCRMlAACWCROhAADEAACcAAD2CRShAADECRUjAADOAABKCRrBCRYFAAAKCRglCRbhAABWCRfdCRejAABOAABKAAAOCRiDAAAACRqHCRphCRodCRnjAABMAACMAAAOAABQAAC0CSBHCRwFCRvDAAACAAA0CR4lCR3dCR0hAABWCR2jAABOAABKAAAOCSADCR_dCR-hCR9jAABMAAFAAACcAAAOAAA0AAD2AADMCSvLCSqFCSdlCSMPCSJDAAE6CSLBAAFYAAA0CScdCSTBCSQhAACcCSSjAACmAABKCSbHCSaDCSXbAAFCCSZfAAEKAADeAAA0AAD2AAAOCSphCSgPAADECSodCSlBCSkjAABMAAHgCSnjAABMAAHgAAAOAAGeCSuBCStDAAAAAAGKAAEGAADMAAC-CZXPCXyHCVnLCUIJCTfDCTEFCS5lAAE6CS7NAAACCS9hAADECTDTCTAVAAAYCTCjAADOAAB6AAGeCTGBAAAACTYTCTJVAAAYCTLjAADOCTTNCTOlAACWCTQfAADcCTShAADEAACcCTXlCTWpAADgAADmAAB6CTeNCTblAACWCTdhAADEAACcAAEECThhAADECT5FCTslCTlNAACWCTnpAAEMCTpjAADOCTrBAAFYAABSCTyNCTvBAAAKCTxjAADOAABSCT0jAADOCT4VCT3TAAAYAAGeAAB6CT7jAADOCUDVCT-TAAAYCUCNCUBlAACWAACMAAH2CUHNCUGlAACWAACMAAGKCU8NCUhFCUMDAAACCUOlAACWCUYBCURhAAEUCUXTCUUVAADoCUWjAADOAADCAAC-CUgTCUfVCUchAAESCUejAADOAABSAADIAAC-CU7TCU2DCUxhCUmBAAG-CUofAADcCUqVAAESCUsjAADOCUwbCUvpAADgAADmAAFUCUzjAADOCU1pAADgAAFqCU4jAADOCU6lAACWAACMAAC-CVmTCVRDCVKhCVBBAAG-CVJFCVElAAE6CVGVAAESCVIjAADOAAB6AAAKCVQlCVNFAAE6CVPpAADgAAFqAABWCVdVCVUhAAESCVclCVZFCVYpAAEMAAFqCVbjAADOAABUAABWCVfjAADOCVllCVkFCVjpAAEMAADmAAGKAAB6AAC-CXxVCWyJCWTNCV-FCVtlAACWCVvhAADECV3TCVyDAAFECV0BAAAKCV2jAADAAABSCV9jCV6BAAAKCV8DAAHyAAHkAADkCWITCWBjAADACWFDCWEpAADaAADWCWHlAACWAACMCWKhAADECWMlAACWCWSBCWRjCWQDAADGAAGWAADkAACcCWjTCWaDCWXjAADACWZpAADaAADWCWcjAADACWilCWhFCWgpAAEMAADWAAACAABOCWlhAADECWrFCWqlCWppAAEMAADiAAGeCWxBCWwjCWvDAADGAAACAADkAAEECXwTCXRFCW-lCW7hCW4BAACcCW6DAABQAAAACW9pAAEMAAFqCXMNCXFhCXCBAAEUCXEDAAGOAAAACXLjCXIBAAHwCXKDAAHyAAAAAABMCXQhCXPjAABKAABOAABWCXnBCXehCXVjAABKCXbNCXYlAACWCXaDAAA0AACMCXdDAAA0AAACCXkNCXhlAACWCXjDAAA0AAB0CXmDAAA0AAACCXvNCXqlAACWCXujCXthAABKAACcAACmAAAKAAC-AABiCY0VCYjTCYGLCX3hAAESCX5JAAAYCYFBCYAFCX9NAADoCX_lAAE0AABWCYElCYDNAACWAABuAAFcAAAsCYSjCYJJAADACYRBCYOFCYNDAAA0AABICYQDAAA0AABIAAAsCYiDCYdFCYahCYXNAAGOCYZlAABQAABOCYcBAAA0AABECYhlCYgNAACWAABuAABkAABICYzBCYyJCYnhAADECYtFCYqNAAAKCYslAAFYAAGeCYxlCYwNAACWAABuAAC6AAC-AAAkCZWLCZVDCZEBCY5jAADOCY_lCY8hAAG-CY-JAAAAAADCCZDFCZCNAAACAAB6AABoCZUTCZHjAADOCZThCZOlCZLFAAE6CZNNAACWAABuCZSFCZRNAAACAAB6AABoAACOAAAkAABGAABiAAAICiOPCgNHCeAJCcBNCa0LCaBXCZgVAABqCZuBCZjDAAAACZlFAAAKCZtlCZoTAAAgCZqhAABWCZsjAABOAABKAAGuCZwTAAAgCZ0FCZzDAAACAAA0CaAlCZ_DCZ4fAAAQCZ6hAABWCZ-bCZ9jAABOAABKAAIEAAA0AAEICaTFCaEDAAACCaGBAAAKCaOhCaJjAABMCaNVCaMTAAAYAAF2AABmCaSTCaRVAAAYAAE-AABYCadlCaWhAABWCacTCaZVAAAYCabjAABOAABmAABYCapBCagDAAAACaoVCajTAAAYCanhCamjAABMAACMAABYAACkCazTCasVAAAYCayDCaxjCawhAABMAACcAABmAACkAACwCbQXCbPVCbCDCa5TAAAgCbBjCa8FAAFKCa-BAADKCbAlAAB4AAEIAADSCbOjCbFlAAB4CbLBCbITAAAgCbKFAAAKAAHICbNhAAF0AAHCAADSAADMCcAVCbrTCbqjCbhDCbWFAAFECbYBAAA0CbahAABKCbedCbdlAAECAACcCbglAAECAACcCbjlAAECCblhAABKCbpBCboFAAAKAAHIAAHCAADSCb_hCb2BCbvFAAAKCb1jCbylAABWCb0DAABSAAHIAADSCb8FCb7jCb6DAABUAAHkAADSCb-lAABWAACwAABYAABiCd_lCdQLCc3FCcgXCcHVAABqCcRBCcKDAAAACcMTAAAgCcOhAACcCcQjAACmAABKCcdDCcUfAAAQCcWhAAB0CccbCcZTAAAgCcbjAACMAABKAADeCcfTAAAgAAA0CcshCcjBAACcCclDAAB0CcnjAABMCcrVCcqTAAAYAAF2AABmCc2TCcvVAAAYCc1jCcyDAACMCc0BAACmAAE-AABmAABYCdFBCc6DAAAACdEVCc9XAABqCdBhCdAjAABMAAHMCdDTAAAYAABYAAGKCdPTCdIVAAAYCdOhCdLXAAAgCdNjAABMAABmAADyAAEGCd-VCdrFCdqjCdbXCdWBAAHaCdYDAACMCdahAAF0AAHCCdjhCdeBAACcCdgDAACMCdiTAABKAAHkCdpTCdmDAACMCdoBAAFAAAHCAABYAADSCd3BCd2DCdvXAADKCdxTAAA0Cd1hCd0jAABSAADSAABYAAACCd9hCd8TCd7jAABKAADSAAEGAADyAADMAAEgCgMhCgLTCfaBCerXCeaNCeRVCeIDAAA0CeKlAAGmCeMpAADiCeOFAAGYCeQLAABqAAHICeZLCeUDAAGcCeWFAAGYCeYlAAGmAAGuAADMCecpAADiCeqlCejDCegLAAGcCeijAABSAADSCelFAACcCepLCeoVAABqAAGKAAACAAEgCfDVCe4lCevFAACcCexjAABKCe3LCe0NAAE4Ce2DAAA0AAHMAADSCfCNCe7jAABKCfBLCe-DAAA0CfAFAADoAACMAADSAAEgCfZLCfOlCfHFAACcCfNjCfKDAABSCfMNAABOAAGKAABmCfYNCfTDCfSjAABSAABmCfXFCfWjAAHOAABmAACkAAEgAABiCf4lCfnVCfejAABKCfmLCfhNAAE4CflDCfkFAABQAAAKAAEeAADSCf3LCf2DCfvFCfsXAAGSCfujAACMAABmCf1NCfyXAAGmCf0jAABOAABmAAAKAADIAADMCgKNCgJFCgEDCf9LAAACCgDVCgAXAAFKCgCjAABKAADSAADMCgIVCgHjAABKAAEeAADIAAHQAAEgAAC-AAHKChZBChElCgrDCgeJCgTLAAAACgdVCgcjCgXXAADKCgZFAACMCgbNAAEWAABuAADSAADMCgqhCgpTCgiVAAA0CgoLCglNAAFwCgnFAACcAABuAADMAAC-AAHKChDVCg8JCg7jCg0NCgxXAAB4CgzLAABOAABICg6LCg3XAABqCg5FAACmAABuAABIAAFkChChChBTChAjAABKAAFkAAC-AAHKAAC0ChYFChXNChIJAAAKChQLChLDAAACChPVChOTAADoAAC-AAC0ChWVChVDChUTAAA0AAC-AABIAADMAAEgAAC8CiNJCiMhChvlChuTChlVChgNAABWChiLAAAYChkjAABKAADSChnXAAAgChtDChsLChrjAABMAABmAABiAABGAAD2CiLFCiKNCh9XCh4VCh1LAABqCh3jAAF0AADSCh8LCh7DAAACAAC0AADMCiJTCiEVCiBLAAAYCiDjAABKAADSCiIDCiHLAAACAABiAABGAAAkAAEgAAC8AAEsAAAsAACy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0953
