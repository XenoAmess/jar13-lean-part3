module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0946

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1216, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 136, 144, 260, 296, 304, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 272, 288, 528, 544, 1040, 1056], [130], [68], [129], [260], [516], [132], [514]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3456, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨281, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨3904, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2880, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49536, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨298, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨12384, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨332, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨57664, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34316, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12588, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557440, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3596, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050124, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209180, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨20640, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨38048, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨196890, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨327964, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨196656, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨807008, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26636, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39520, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨3861, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨26901, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223510, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354576, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592144, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327779, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨327760, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393312, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨26944, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨589968, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨622650, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨786624, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨788992, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24768, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨217232, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨526506, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨823392, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨786598, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨1073472, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209225, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨527014, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219145, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34624, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249865, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565414, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨24742, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨42496, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1728, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217481, ⟨[(0,6), (4,6), (3,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨696326, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (4,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨41280, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208976, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨22022, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨23046, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328009, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨788492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨610352, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨614454, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨630789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨589987, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨630838, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,9), (4,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨365718, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨39430, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨348310, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨221334, ⟨[(1,6), (2,6), (0,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352400, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨22816, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657418, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38035, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨655507, ⟨[(0,6), (1,6), (0,7), (3,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨823302, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨786581, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1347590, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨20627, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨24725, ⟨[(0,6), (2,6), (0,7), (3,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨196905, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨37152, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨245914, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196709, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨419850, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450570, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385033, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨418186, ⟨[(1,6), (4,6), (3,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨20874, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨352649, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610586, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨24972, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨57433, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2837, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1685, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨27136, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨393269, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591881, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614480, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨12371, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨614729, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨591440, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨22538, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22099, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨34393, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22585, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179658, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413888, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨415833, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393546, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨442570, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417952, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨221349, ⟨[(0,6), (2,6), (1,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨807242, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨680032, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨362042, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330298, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114170, ⟨[(1,6), (4,6), (0,7), (1,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨18602, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49322, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786828, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨590217, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨42176, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨196694, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨20678, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340265, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨340016, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨22854, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798880, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨591930, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340250, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨39507, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨614684, ⟨[(2,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨38086, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨354313, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385296, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348355, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨680236, ⟨[(2,6), (4,6), (1,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨393516, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨614499, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨414092, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26730, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526720, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788586, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211728, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622864, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41237, ⟨[(0,6), (2,6), (0,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667797, ⟨[(0,6), (2,6), (0,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨788800, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨212124, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393299, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨657465, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22316, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨1069344, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688416, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656902, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨657696, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1062688, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15136, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592163, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2649, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26918, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233481, ⟨[(0,6), (4,6), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57638, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657683, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330953, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19136, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨669184, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨801056, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788569, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2854, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416064, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14858, ⟨[(1,6), (4,6), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199834, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655754, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨591365, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨592389, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨12618, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨679989, ⟨[(0,6), (2,6), (0,7), (1,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨350313, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨806965, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨610405, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨367152, ⟨[(0,7), (1,7), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨415232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨330512, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368912, ⟨[(0,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219408, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219461, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨415756, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨219228, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨416021, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788774, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413845, ⟨[(0,6), (2,6), (0,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨590021, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨819477, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788757, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622917, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346268, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212169, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211465, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798867, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨15123, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22803, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨801043, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22636, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223337, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657516, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37139, ⟨[(0,6), (1,6), (0,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36972, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434451, ⟨[(0,6), (1,6), (0,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591964, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396064, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434186, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨435360, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨419897, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (1,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨420128, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199849, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14905, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36921, ⟨[(0,6), (4,6), (0,7), (1,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330249, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395833, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610390, ⟨[(1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨680019, ⟨[(0,6), (1,6), (0,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨667840, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨670016, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1651011, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1638672, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819520, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688403, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680266, ⟨[(1,6), (4,6), (2,7), (4,7), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨602307, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨806995, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1134640, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨657734, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨343209, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602277, ⟨[(0,6), (2,6), (1,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BicRAwVnALYPAAFXAAFiAAHfAAAkAElHABYdAAjbAAMFAADyAAONAABwAAQlAABaAAcDAAXhAAUJAABgAAWBAAE4AADcAAZLAAAUAAbjAAGkAABYAAiLAAfpAAAuAAhjAABoAACMAAACAA7ZAAmDAADsAAoLAAA0AAulAArFAAE2AAtNAABsAAACAA0hAAxBAAE4AAzJAABgAAAAAA2jAACmAA6NAA5FAAAYAACMAABYABFFAA-lAAE2ABANAAAYABELABDjAABoAACiAAAWABXDABIjAAGkABQhABLBAAE4ABNJAABgABPLAAAUAAGWABSLAAAUABWNABVlAABsAACiAAAWAAAgACWlABbFAAE2AB7DABejAAGkABmhABhBAAE4ABjJAABgABlNAABsAADcABwbABpLAAAUABrNAABsABvJABuBAAAMAADgAAA8AB6TABzLAAAUAB1NAABsAB5JAB4BAAAMAADgAAA8AAD8ACNTAB-NAABsACMLACFhACCBAAE4ACEJAABgAADcACHjAABoACLBACKJAAAMAAE8AACsAAACACVZACUbACRNAABsACTLAAFGAAACAAD8AACeADUhACZBAAE4ACbJAABgACxDACmbACfjAAGkAChLAAAUAClNACkFAAAYAAD-AABYACwTACpjAAGkACrLAAAUACvNACuFAAAYAAD-AABYAAD8ADBFAC6bAC1NAAAYAC5LAC4jAABoAAFyAAAAADATAC9NAAAYAC_pAAAwAAIcAAD8ADNZADMjADHbADGNAAIIAADcADLTADKLAABoAAAAAAD8AACMADTTADSLADRjAABoAACMAAAAAACeADwDADXjAAGkADjbADaLAAAUADiNADhJADeFAAAYADgBAAAMAABqAAA8AABYADvTADmLAAAUADuJADtNADqFAAAYADsBAAAMAABqAABYAAA8AAD8AEMFAEBbAD0NAAAYAD8LAD7JAD4BAAAMAD6jAABoAACsAABUAEAJAD_BAAAMAABSAABUAELTAEENAAAYAEKJAEHBAAAMAEJpAAAwAAIcAABUAAD8AEeZAEdjAEUbAERNAAIIAETLAABoAAACAEcTAEXLAABoAEbBAEaJAAAMAACuAABqAAD8AACMAEkTAEjBAEipAAAwAADQAABqAACeAIRbAFSdAE1ZAEqlAABaAEyFAEtNAABwAEvLAAA0AExjAACmAABYAE0pAAAuAAE0AE3pAAAuAFPFAFGBAFFDAE8JAADUAE-LAACIAFAhAABWAFClAABaAFENAABwAABUAABkAFODAFJLAACIAFNhAFMJAABgAAH-AAIkAABkAFRlAABaAAE0AGqZAGRFAF2BAFfhAFYJAABgAFaDAAAgAFcjAABeAFepAAAwAAEWAFnJAFijAAFsAFkDAAAgAFmpAAAwAAEWAFtLAFqlAAFGAFsNAAAWAABUAF1jAFwlAACiAFyDAAAgAF0pAAAwAAEuAAA8AGMjAF5lAACiAF7NAAIIAGHhAF-JAABgAGGTAGBVAAGUAGDDAAAgAGFLAABoAAAAAAGGAGLTAGKpAAAwAAIkAAIAAGODAAAgAGQpAAAwAAEWAGnlAGUNAABsAGmTAGXLAAFGAGZjAACiAGlDAGghAGdJAABgAGfBAADoAADcAGkBAGjJAAHaAAA8AADgAAACAAAsAGppAAAwAAE0AIQDAHnBAHQFAG5JAGwhAABgAGylAADOAG0LAAAAAG2NAADcAG4jAADIAABYAHDhAG8LAAC0AG-lAABqAHANAAHMAHCjAACsAABYAHJLAHGlAAB4AHINAAACAABUAHNlAHMpAAAwAAIaAHPpAAAwAAIaAHeLAHTjAABoAHdTAHclAHXhAAC0AHZNAABsAHbJAAAAAAHEAAHCAAAsAHmNAHlTAHilAABsAHkpAAAwAAE0AAAsAAHiAH9hAHqJAABgAH8LAHzFAHuNAAACAHwjAABoAHylAAB4AAEcAH7TAH6NAH3lAABsAH5pAAAwAAE0AADcAAAsAAEUAIPjAIALAABoAIOJAIHFAIElAACMAIGpAAAwAAIkAINNAIMTAILlAABsAABqAAAsAAHiAAEUAACAAABkALXFAJUlAI3DAIgBAIXJAADOAIZLAAB4AIfTAIchAABqAIejAACMAAA8AAEKAIiLAAB4AI2TAIvZAImdAACaAIoNAABsAIqjAACMAIuhAItJAABgAAD0AAHkAI1JAIyhAABgAI0jAACMAAGKAAH-AAEKAJTZAI-dAI7pAAAuAI9jAACmAAEWAJSTAJBNAABsAJLBAJEJAADOAJGpAAAwAJKLAJJjAABoAAEWAAFgAJNpAAAwAJRLAJQjAABoAAEWAAFgAAD8AABkAKYdAJ5ZAJshAJZJAABgAJbLAAA0AJpDAJoTAJfVAACcAJhBAACoAJjpAAAuAJlNAAE-AJnjAACmAABYAAEKAJrjAACmAAHyAJupAAAuAJ4BAJ1DAJyJAADSAJ0NAAE-AABUAJ3jAACmAAEWAAIeAKJhAKIDAJ9JAABgAKBLAKAjAABoAACiAKHTAKGBAKFNAAHMAAAWAAH-AAEKAABkAKXBAKWDAKRJAKOLAAAAAKQNAADcAAAWAKVLAKUNAAACAABUAAFCAABkAAIeALCBAK1DAK0TAKlhAKeJAABgAKgjAACsAKiNAAHMAKkLAAC0AABYAKtJAKojAADIAKqNAADcAKsLAAAAAABYAKxLAKwNAAACAABUAKzpAAAwAAIcAAD8ALBjALATAK9hAK6NAAHMAK8LAABoAAFgAK_pAAAwAAIcAAD8AADiALWhALFJAABgALVTALQDALLLALKNAAACAAD0ALPZALOpAAAwAAIcAAEUALUjALTLAABoAAAAAADiAAD8AADmAAAmAa6NARpbANsdALdXAABcALffAAAaAMZZALiLAAAWAL8DALlHAAGqALnFAAAgALplAABaALzBALyTALtJAAEGALvhAACoALxjAACmAAA8AAAsAL7TAL6hAL3JAAEEAL5VAABGAAAIAABqAAAsAMMhAL_JAAEEAMLBAMCHAAEIAMEFAABWAMKTAMHlAABaAMJjAACmAACMAAAsAAAAAMOjAACmAMUHAMRlAABaAMTFAAAYAACMAMYJAMXpAAB6AAEWAAA8ANHHAMcFAAAYAMelAABaAMyDAMphAMiBAAEIAMkJAAEEAMmLAAAUAMojAAIUAAD-AMrLAAAUAMtjAAIUAMxJAMwBAAAMAABqAAA8AM-hAM1JAAEEAM3BAAEIAM9LAM8TAM7VAABGAADGAAC6AAAAANGBANBJAAAMANFLANEjAAEoAACMAACuAABqANrDANaFANRhANMJAAEEANOBAABWANQLAAACAAH-ANTjAABQANZBANWLAAACANYJAADcAAA8AAGKANclAABaANqTANhBANgpAAB6AAE0ANphANkJAAEEANoLANnVAABGAAAIAAH-AABqAAAsAABkANufAACWAPeHAOJXANylAAFuAN0FAAAYAN6ZAN3DAAGqAN5jAAIKAACMAN-DAN9LAAAUAAA0AOEJAOBhAABOAODBAAAMAABqAOIBAOHhAAEAAAC8AADSAOvZAOMDAAGqAOOFAAAYAOehAOVJAOSjAACYAOUlAABUAACMAObBAOYjAAB8AOalAACgAACMAOdLAAAWAAAAAOojAOhlAACiAOnBAOkLAAAWAOmJAAAMAACuAABqAOuBAOrLAAAWAOtJAAAMAAA8AACsAOxFAAAYAO1DAO0LAAAUAAA0APJJAPITAO9hAO6lAABUAO8pAAIOAADQAPFlAPELAPBBAAAMAPDjAABYAACsAAA0APHBAAAMAABqAACeAPdBAPUhAPTTAPOlAACgAPSLAPRjAADWAACMAAA0AACeAPclAPbLAPaTAPZjAABYAAByAACeAAA0AAC8AADSAQqZAQBXAPiLAAAWAPwJAPlTAAAQAPvDAPoBAAEGAPqhAABOAPsFAAAgAPulAAFuAABqAAEyAQADAPzjAAIKAP1TAAAQAP3FAAAgAP_BAP-hAP7lAADoAP9pAAIMAAE0AAA8AADaAAEyAQDLAAAWAQpDAQGFAAAgAQYBAQXTAQQhAQLJAAEGAQNlAADoAQPpAAIMAAE0AQSJAAEGAQWlAQVjAACiAAA8AAHUAAAsAQoJAQnTAQghAQdlAABUAQfpAAIOAAE0AQmlAQjVAACUAQljAACiAAH6AABqAAAsAADaAAEwARoDARnLARCXAQvFAAACAQxlAAFuAQ9BAQ0JAAAAAQ2TAAAQAQ4jAAF-AQ8VAQ7hAAGEAAByAAAcARBhARAJAABOAADaAABqAREFAAACARYBARPlARIJAAAAAROTARLhAABSARNjAABYAAByAAAsARXTARSJAAAAARWhARVjAACsAAHCAAHUAAAsARihARhJARgTARdlAABUARfjAAA8AAHCAAAsAADaARmjARllAABYAABqAACAAAA0AABkAT9lARsXAAFuAS6HARvfAAIQARxFAAAYASRDAR0jAAEeAR2LAAAUASChAR5JAABUAR7BAACgASBTASAZAR_dAAEmAADUAAGWAAEKASKdASFZAAEmASJBASIJAAAMAAA8AABeASQTASPJASOBAAAMAAEkAAA8AAD8AS5TAS4ZASldASWLAAA-ASeJASZhAABUASbjAACmASdBAAAMAACsASgjAACmASkBASjhAACgAAA8AAAAASvJASohAABUASqBAAAMASuLAStjAABYAACsAACIAS3BASyhAACgAS2LAS1jAABYAAC-AACIAADUAAAgAAEKAS8fAAIQAT8FATfDATKBATBhAABqATDLAAACATJTATGjAACMATIJAADcAAA8AAEKATMLAAACATYZATXTATQVAACUATWJATThAABUATVjAACMAAH6AAAIAAEKATeJATbhAABUATdjAACMAAGKAAH-AT7ZAT0LATjdAAA-ATzTATsJATnhAABUATpBAADcATrjAABYAACsATyBATvhAABqATxjAABYAADeAADaAAD8AT6dAT5VAT4TAACUAAEKAAAGAAEwAABkAAAmAVZHAUAFAAAYAU-DAUnjAUShAUFJAAA4AUHBAACsAUJfAABmAULXAADEAURdAUOLAAAUAUQZAACmAAGWAADUAUUfAABmAUWXAADEAUgdAUZLAAAUAUbZAACmAUfJAUeBAAAMAABqAAFCAUmTAUlJAUkBAAAMAABqAADAAAD8AUpLAAAUAU1JAUyhAUtfAAFoAUxdAUwZAADwAACiAAEiAU0BAAAMAABqAU9dAU8ZAU7BAU6hAACoAAA8AAD-AACiAAEiAVYZAVXjAVULAVDfAADYAVFXAAF-AVHdAACmAVTTAVOhAVLJAAA8AVNBAADWAADUAVSBAVRJAAAMAADAAABqAAD8AVWdAACmAACIAACMAAAgAZdFAWwXAWHjAVeLAAF-AVsJAVhhAABOAVjBAADcAVrfAVmZAAG0AVoTAAAQAVqDAAIgAADoAAIeAV4ZAVvdAACmAVxfAAG0AV3BAV0TAAAQAV2DAAIgAAEyAADaAWGhAWBBAV8TAAAQAV-DAACsAWAfAAHSAABkAWFfAWEDAAIgAAAAAAH-AAFCAWvZAWcdAWLDAAFEAWNLAADCAWXhAWQJAABOAWSTAAAQAWWfAWVBAAHSAAAAAAHyAWbBAWaJAADcAAA8AACsAWofAWfTAAAQAWlhAWiJAABOAWkLAADYAAEiAWnLAADYAAEiAWuDAWrTAAAQAWtLAAACAAEiAADkAACiAYkdAXvZAXWhAW9JAW2LAACqAW4DAAIEAW6fAAFoAW8jAACmAAHyAXHLAXAfAADYAXCBAAGyAXEDAAACAXGjAACmAAHyAXJjAACmAXPBAXMfAAHSAXODAACoAAHyAXVDAXUTAXTVAACcAAAIAAICAAAAAXYjAACmAXmBAXfDAXcLAAACAXeJAADcAAA8AXjLAXifAADYAAHyAXlJAADcAAA8AXuDAXpLAAACAXtTAXsVAACcAAH6AAIAAACsAYPfAX-hAXzJAAFoAX1BAAHSAX5LAX4jAAF6AACiAX9TAX8VAACCAAAIAAH8AYGBAYBJAADcAYFLAYEjAAF6AACiAAFCAYODAYJLAAACAYNTAYMVAACCAAIiAAIAAADoAYjDAYaBAYTLAAACAYZjAYWhAACsAYYJAADcAAFCAACiAYihAYfJAYejAAE8AACiAYhLAAACAAH-AAIeAABkAZGDAYxBAYoJAADcAYqLAAACAYwhAYvTAYujAACsAAEiAAD8AADAAZFhAY6JAY1jAAE8AY5TAY4LAAACAAEiAAD8AY8LAAACAZEZAZDjAZCTAZBVAAF8AAAIAAD8AAEiAAA0AAFSAZMfAZLLAZKjAAF6AADiAAEwAZcjAZbLAZWBAZVTAZShAADgAZUJAADcAADAAAD8AZahAZZJAAA8AADaAADmAAEwAADiAabdAZ4ZAZ3fAZijAACmAZkLAADYAZsJAZnhAAFoAZrBAZqDAAHoAACMAABqAZ2BAZ1DAZyTAZxhAACoAAA8AZ0hAACoAAA8AACMAAD-AAAmAaafAaPhAZ8JAAFoAaOjAaFTAaALAAF6AaEBAaDDAACsAAAgAAGWAaNXAaILAAF6AaMBAaLDAACsAAAgAAGWAAAsAACiAaZBAaYjAaXDAaUJAAISAaWLAAF6AAFCAAAgAACiAABqAAAmAa5fAa4XAarjAagLAAF6AaoJAajhAABOAanDAamBAAGOAABqAACIAaqZAAG0AAA0AazhAauJAABOAayZAaxLAADYAAEiAACiAa3ZAa2LAADYAAEiAACiAABAAAAiApeLAiJJAcshAa_XAABOAbBfAAFoAbtHAbEDAAAUAbebAbPFAbIdAAFOAbKlAAA6AbMZAAAeAbOjAAA8AAEaAbXZAbSdAACqAbUjAAA8AbWlAAFCAACMAbddAbalAABaAbcjAAA8AACMAAE-AbsdAbhZAACqAbrFAbklAAA6AbqTAbnBAAAMAbpjAAA8AACiAAEKAAAgAABwAcNFAb8dAbxZAACqAb1bAb0DAACwAABkAb7DAb4jAAA8Ab6lAACuAACiAABkAcMbAcFDAcAlAACuAcCjAAA8AcEZAAAgAAEaAcLZAcIjAAA8AcKlAAFCAAEgAABkAABwAcrbAccZAcRdAACqAcbTAcUlAAFCAcWjAAA8AcaDAcZpAAIOAAE0AACMAAAsAcqDAcpTAcilAchVAACUAAAEAckjAAA8AcodAcnVAABGAAAEAAEaAAAsAABkAAAmAesBAdlXAdIFAc_bAcyZAAGWAc0lAAHQAc2HAAAMAc4DAAAAAc6TAAD2Ac8jAAF-Ac-dAABIAAEaAdBlAAHQAdDjAAF-AdHZAdGdAADCAABwAACiAdYZAdLHAAAMAdVbAdOTAAGCAdQjAAF-AdSlAAGYAdUDAAAAAACMAdXfAADYAAAmAdaDAAAAAdkbAdhlAdeTAABuAdgdAABaAAE-AdjjAAF-AACMAAAgAeDfAdoZAADYAd4bAdrFAAFqAdtDAAAAAd3dAdwlAABaAdyHAAAMAd2TAd1VAABGAAAEAAAsAAE-Ad6DAAAAAeCdAeBFAd-lAAHOAeAjAAF6AACiAAAgAABwAebbAeMFAeHZAAGWAeJHAAAMAeLDAAAAAABkAeOHAAAMAeaTAeRDAAAAAeZZAeYVAeVlAACUAeXjAAGUAACMAAAEAABkAAAsAedHAAAMAerFAeqdAehDAAAAAepZAekjAACmAeoTAenlAAGwAAHyAAEKAABkAABwAAAmAgKjAfflAfKbAexXAAF-AezfAADMAe1dAABaAe_HAe4FAAFaAe-TAe7ZAACiAe9DAAAUAAE-AAGSAfJTAfCZAACiAfIDAfFFAACMAfHVAACUAAAEAABkAAGSAfMXAAF-AfOfAAF6AfeTAfZHAfSFAAFaAfUDAAAUAfYZAfXdAACmAABwAAAgAfdFAfcVAACUAAE6AAAmAAEKAf3HAfiDAAAUAfwZAflfAADYAfndAACmAfvbAfsTAfrFAAAeAABqAfuFAAAeAABqAABwAf2FAf1bAf0dAAFYAAFWAADoAABqAf5fAAF6AgJbAf8XAAF-AgIFAgHTAgCZAgBVAAGUAAGQAgGDAgFVAAF8AAGQAABkAAIAAABqAAIeAhmlAgtbAgOdAABaAgaHAgXFAgSXAACkAgUfAAAmAgWDAAAUAACsAgZDAAAUAACsAgqZAgnTAgeXAABuAggfAADMAgmDAgjVAACUAglFAAAgAAAEAACsAgpXAAGYAAGSAgsfAADMAACEAg7HAg4TAg1FAgyXAAAsAg0DAAAUAACsAg3DAAAUAACsAg6DAAAUAACsAhVZAhMTAhLDAhEFAhBXAABuAhDdAACaAABwAhKdAhHXAABuAhJVAACUAAAEAABwAACsAhUdAhPfAADYAhTVAhSXAADCAAEKAACKAABwAhfXAhefAhdDAhaTAABuAhcFAAHIAABeAACsAAGKAhlTAhkdAhjVAACUAAHWAABwAAHYAhuHAhrZAhqDAAAUAACsAhtDAAAUAACsAh6ZAh1bAh0FAhzDAAAgAACsAABqAh5dAh4fAADYAAIeAABwAiIbAiHdAiGFAiFDAiAXAAGIAiETAiDVAABGAAGQAAIAAACsAABqAAEaAACiAmXdAj-bAiNlAABaAjHFAieHAiRDAAAUAiTfAAAiAiVXAABAAiXZAAAeAibBAiahAABWAABUAidjAAFYAAFyAisDAihXAAGIAijZAAAgAinBAimhAABWAABUAirTAiqVAABGAAAIAAGGAi6ZAivjAACmAi5BAi2TAizXAADCAi1hAABWAABUAi4hAABWAABUAAFyAi-BAi9hAABWAABUAjGjAjBXAAF-AjFTAjEVAABGAAAIAAGGAAFyAjjTAjUZAjLXAADCAjNjAACmAjTDAjQHAAAUAjSVAABGAAAEAACMAjcDAjXHAAAUAjZXAAD8AjbVAABGAAAEAjijAjffAAF6AjhVAABGAAFQAACMAjvHAjmDAAAUAjujAjpZAACmAjtBAjshAADWAABUAADcAACMAj9XAjyjAAF-Aj8BAj7DAj2ZAADCAj6VAj5hAAGEAABUAACOAACMAADcAAAsAkeZAkBfAADYAkDXAADCAkdVAkcTAkPFAkIlAACUAkKDAACcAkMHAAF2AkOjAACmAAHyAkRlAACUAkbHAkaBAkZhAkWDAAAUAkYjAACmAACMAABUAADcAAAmAAEKAAE6AlmDAk3jAkiHAAAUAkkXAAF-AkwFAktTAkoVAAF8AksBAkrfAAF6AAE6AAAIAkvfAAF6AAEKAk2TAk1BAk0fAAF6AAAmAADcAAAsAk5HAAAUAlTFAlShAlHTAk-XAAGcAlCVAlBlAACUAACiAlGBAlFlAABqAACiAAAIAlRVAlMXAlLlAAHIAACiAlQBAlPlAABqAACiAAGGAACOAACYAllBAleVAldlAlYTAACUAlcXAlbhAAGEAACYAAAsAACiAlkTAljXAlilAABuAACiAAAEAACOAADcAmWBAmVFAmGHAl5hAlyTAltXAAAsAlvVAAGmAlxfAAECAAE6Al0fAAECAl4VAl3XAAEAAAEKAACKAmFlAmCTAl9XAAAsAl_VAACUAmBjAAFaAACYAmEjAAFaAACYAABUAmKjAmJfAAF6AABkAmUlAmPTAmOhAABqAACYAmTfAmShAABqAACYAABkAACiAAAgAAEGApdbAn0ZAmbfAADYAm5HAmeFAAAeAmmXAmhlAAGYAmjDAAAUAmljAAF-AACMAm4BAmvhAmqjAADWAmslAAFAAmuDAAAUAACMAm3TAm2lAmzjAACiAm1DAAAUAAE8AABUAAGSAADcAnjTAm8XAAGCAniBAnNlAnAjAACiAnGDAnDFAAAgAnFVAACUAAAEAnIVAACUAnMhAnLFAABqAAAEAADeAnVFAnQDAAAgAnUjAnThAABeAABUAAEgAnhhAnajAnZVAAGUAAAEAngDAnfVAnepAAGAAAE0AAAEAACMAABUAADaAnzXAnyBAnnlAAGYAnpjAAF-AnxDAnsFAAAgAnwVAnvhAAGEAABUAAAcAAEgAADaAAGSAouDAoRjAn4HAAAUAn6XAAF-AoGFAn9fAACSAoFBAoETAoBhAACsAoDlAACMAABUAAGSAADaAoQTAoPBAoMlAoLVAACUAAAEAoOhAACsAABUAADcAAAsAotlAoUHAAAUAokTAoXXAABuAofBAoehAobFAABqAodVAACUAAAEAAByAojhAoiVAACUAAAIAAByAosXAopBAoohAAGEAAByAorfAADMAADaAAGSAAEaApcFApTHApElAo9TAo0XAAAsAo2fAAAmAo8BAo5hAABqAo7jAAFaAAByAADSApDBApAhAABqApCjAAFaAAByAADSApSBApRhApIfAAAmApOTApLXAAAsApNjAADWAAEaApQjAADWAAEaAABUAADSApbBApafApXjAAF6ApZhAACyAAByAABkAADSAAE-AABwAukbArNlAqCFApjfAADMApldAABaAp9HApoXAACkAp8ZApxhApsBAABqApuJAAA6ApwDAAAgAAAAApzjAACiAp7TAp2DAAAgAp6BAp5JAAAMAAA8AACsAAGSAAA0AqBZAqADAAAgAAEyAAA0AqEdAABaArMZAqHfAADMAqhTAqgDAqLXAABuAqNjAACiAqXBAqQhAADoAqWJAqTHAAAMAqVVAACUAAAEAAA8AqfJAqehAqbHAAFKAqdVAACUAAAEAADgAADcAAACAq1HAqsJAqrDAqmhAAFKAqojAACiAqqBAAAMAADgAAACAq0BAqzDAqwhAADoAqyjAACiAAA8AAACAADcArLXArKDArBBAq6JAAHgArAVAq9hAADoAq_jAACiAAA8AAAcArJJArIVArFhAABOArHjAACiAADgAAAcAADaAAACAAAsAAA0AtLFAsSHArRfAAAmArtdArUXAABAArghArfjArYZAACmAraBAABWArcDAABQAreJAAFOAAAAAABYArsjArjDAABQArlZAACmArrJArqTArpVAABGAAA2AABCAABUAABYAsRZAsATArxXAAAsAr_jAr0DAAAgAr6hAr3BAABeAr5JAAAyAAAAAr-BAr9JAAAMAABUAABSAABYAsKhAsJjAsEBAABeAsGDAAAgAsIJAAAyAAAAAABYAsMDAAAgAsQBAsPJAAAMAABUAABSAAA0AsgDAsfjAsWZAAAgAscBAsZfAACSAsbdAABQAAA0AsedAABQAAA0AABYAs4BAsxdAskhAABWAswJAsnXAABIAsvVAsqfAAFqAsuZAstjAACmAABYAABkAAAGAABUAs3fAs0hAACyAs2JAAFqAABUAAEyAtKJAtJhAtGdAs9XAABOAtFVAtAfAAFoAtEZAtDjAACmAABYAABkAAAGAtIfAAFoAAEyAABSAAAAAujDAtkHAtjjAtUhAtRBAACsAtTJAAA4AADcAteZAtXfAABkAtZXAADEAtdBAtcJAAAMAABUAABqAtiJAthBAAAMAABqAABUAABYAuQBAt9ZAt8jAt1TAtwJAtrXAAGOAttfAAG0AtvVAAGUAAAEAtydAACmAt0hAACsAABUAt7XAt4JAAGOAt6hAACsAABUAAAsAABYAuJXAuIjAuHfAuCJAAGOAuETAAEKAuGhAACsAABUAAHqAABYAuPdAuOTAuNVAABGAAAEAAAsAAA0AuiJAuhhAuUXAABOAugTAubZAuaVAuZjAAGUAABYAAAEAufdAueVAABGAAAEAAA0AAAsAABqAADcAAACAwUdAwTZAuojAACmAveDAvdlAusFAACaAu4HAuzhAuwBAACoAuyJAADwAADcAu3BAu2JAAAMAAA8AADgAvMTAvDhAvAJAu9XAABOAu_fAAFoAAAmAvCBAACoAADcAvLBAvKJAvHXAABuAvJVAACUAAAEAAA8AADgAvcVAvVBAvSJAvRXAAHeAAAsAvUhAACoAAA8AvbJAvahAvZXAABOAAAsAADgAADcAACOAABYAwSlAwRFAv2HAvnhAvkBAABqAvmJAAA6AAAAAvxTAvqXAAAsAvsVAACUAvwBAvvJAAAMAAA8AACsAv1BAv0JAAAMAAA8AACsAwEhAwBJAv6XAABOAwAVAv9BAABqAv_pAAIOAAEWAAAGAwDBAABqAAAAAwQBAwPJAwIXAAHQAwOVAwLTAACUAwNfAAHOAAEKAAAGAAA8AACsAAACAABYAAAWAABwBNtbA7mdAytNAwaXAABcAxYHAwdfAAAaAwfPAABwAwhFAAAYAw9lAw4jAwlDAAEeAwnLAABYAwvBAwqhAACgAwuTAwtJAAAMAABgAAB-Aw3TAw2JAwzZAACiAw1VAABGAAA2AAAAAAB-Aw8LAw7ZAAAWAAG0AABoAxTDAxIBAxBLAAAUAxHjAxEhAACsAxGJAAAMAABgAABoAxKLAAAUAxSTAxRjAxQJAxPhAAA4AABqAADOAABoAABuAxXLAxWZAAAWAADKAAB4AxafAAAaAycDAx1FAxeZAAAgAxqBAxhPAABwAxpjAxklAACMAxmJAADcAxohAACsAABgAAG0Ax0hAxtPAABwAxvLAAACAxzjAxyJAAE8AAH-AABoAAEAAyblAx4PAABwAyIBAx_ZAx8LAAAWAx-jAACiAABoAyHjAyCJAAFyAyGTAyFhAACsAABgAAAsAAG0AyahAyRLAyMZAAAWAyQTAyPjAABYAAG0AAAsAyZTAyYjAyVZAACiAyXJAABUAAH-AABoAAAsAAEAAACkAysjAyjlAygLAABYAyiPAABwAAB0AyrFAymPAABwAyqLAypZAAAWAABkAAB0AACkAABmA1XHAzWFAzTlAyyXAABAAy0fAAAiAy2PAADyAy8ZAy5LAAAeAy7jAACiAABoAzSjAy_LAAFaAzBpAAE0AzJJAzEhAAA6AzITAzHVAABGAAA2AABCAzLDAACMAzRBAzQTAzPVAABGAAA2AABCAAAAAAG0AzVPAADyAABsA1GlA0JhAzwBAzfZAzcLAAFAAzeDAADoAAACAzhfAADmAzjXAAFSAzlPAADuAzrLAzoDAAAUAzqjAADWAAG0AzvDAzujAACsAABoAAACA0IJAz5DAz0jAAA4Az2ZAAFKAz4fAAFUAAG0A0HLAz8ZAAFCAz-fAAFUA0AXAABMA0CPAADAA0GTA0FVAABGAAFQAAC6AAACAADcA0jPA0UDA0NLAAAUA0PjAADqA0TBA0SJAAAMAAA8AADgA0iLA0XZAAA0A0ZjAAEiA0dTA0cfAAASAAG0A0hBA0gJAAAMAAE8AACsAAACA0xDA0ujA0nXAADiA0pfAADkA0tBA0sJAAAMAABgAAHMA0wLAAAUAABoA1FLA1ATA07ZA02XAADCA06BA05JAAAMAABgAAHMA0_BA0-JAAAMAABgAAHMA1EBA1DJAAAMAABgAAHMAAACA1WPA1PDA1KZAADsA1MLAAAUA1OfAAASAAB2A1VLA1SZAAA0A1UfAAASAADKAAACAABsA4zXA2qLA1bZAADCA2JlA1ejAAH4A2IfA1hTAAD8A1jPAAASA11JA1mhAABMA1wBA1pFAABIA1rDAAAAA1vVA1upAAIcAAEWAACOA10FA1zDAAGIAACsAAHMA19FA14DAAGIA18hA17BAABqAADIAABgA2HBA2GVA2FhA2CDAAImA2EpAAIcAAEWAABgAACOAADcAAG0A2RFA2QPA2NDAACIA2PfAAASAABkAABsA2XfA2UTAAD8A2WPAAASAABsA2pDA2gBA2bTAAD8A2fVA2ePAAAKAABsAAAcA2ohA2jTAAD8A2nVA2mPAAAKAABsAAAcAABqAABkA3-lA3LJA2uhAABMA2-BA2xFAABIA29DA20ZAAHeA28fA23TAAD8A25PAAASA27jAAHsAABoAAHqAAACA3KfA3BTAAD8A3DPAAASA3JFA3IDA3HjAACMAABoAAC0AAHMAAECA3rDA3OTAAD8A3gPA3RpAAAuA3dFA3ahA3VBAABqA3XZAAAgA3ZfAAASAAH-A3cjAACMAAA8A3fVAAAKAAAqA3qhA3lFA3kjAACMAABoA3pBA3ojAACsAABoAADcAABgA33fA3uPAAASA3wTAAD8A32hA31BA30FAABqAAACAAAAAABgA39hA38ZA37jAACiAABmAABkAABiA4yPA4dFA4MJA4DBAABIA4FfAAASA4LjA4KhA4JZAAByAAB2AAECAABYA4OfAAASA4SDA4RZAAAgAAB2A4chA4bjA4aZA4XVAAAKA4ZBAABeAAAAAABkAABYAABUA4ffAAASA4xDA4wZA4pBA4kJAADSA4mVAAAKA4oTAAD8AAAcA4vhA4sVAAAKA4uTAAD8AAAcAABqAAB2AAACAABsA67lA6CFA5fDA44ZAAAgA5GPA47fAAASA4_BA4-jAACMAAG0A5FhA5CJAADAA5ELAACIAAH-AAEAA5QBA5JjAACMA5PfA5MJAAFqA5OhAABqAABgAAG0A5ehA5ZJA5UfAAFUA5WLAACuA5YjAACMAABoA5dTA5cVAABGAAAIAAGGAAEAA6BjA5uPA5nJA5khAADAA5mBAADUAAEAA5pLAAEiA5thA5sBAABqAAAAAAFIA6ALA5xZAACiA53JA50hAAA8A52BAAD-AAEAA57BA56hAABqAABgA5_TA5-VAABGAAAIAAGGAAB0AADEA6UPA6FfAAASA6TTA6MjA6JZAACiA6LLAAEiAAHqA6SDA6RLA6QZAAA0AAG0AAHmAABmAAAsA66TA6tLA6ohA6dZA6aJAAFCA6cVAABGAAAEA6jfA6gJAAFUA6iVAABGAAAEA6nDA6mVAABGAAAEAABkA6sBA6rVAABGAAAEAAEAA65DA64jA6zhA6yVAABGAAAEA63BA62VAABGAAAEAAEAAABoAAACAAAsA7lFA7kPA7NLA7AZAAA0A7GBA7DDAACIA7FfAAASAABkA7IfAAASA7MhA7LDAACIAABkAAEAA7jDA7aBA7RJAADUA7ZTA7UVAABGA7YjA7XhAACsAABUAABYAABuA7iTA7hhA7eZAAAgA7gfAAASAAB2AAEAAABuAAFkAABsAACkBFkZBAHHA9IFA7rLAAAeA7tNAAAYA8flA7wDAAAgA72hA7zBAABqA71JAAA6AAAAA8MJA75BAAAMA8LPA8IVA8FTA7-XAAAKA8AfAAAcA8CpAAAqA8EjAACiAACsA8HjAACiAACsA8KjAACiAACsAAC0A8ePA8bVA8YTA8RXAAAKA8TfAAAcA8VpAAAqA8XjAACiAAA8A8ajAACiAAA8A8djAACiAAA8AABgA8zTA8iDAAAgA8qBA8lJAAAMA8phA8ojAABeAABYAABUA8yhA8xjA8uXAAAsA8wJAAAyAAAAAABYAABSA9HPA8-JA83BAAAMA85DAAAgA89VA88XAAAKAABuAACUA9GhA9BDAAAgA9FBA9EjAABeAABYAAAAAABUAABsA-WNA9LDAAGqA9NLAAAWA9xBA9UhA9RlAACgA9TjAAB8AACMA9gTA9XJAAAMA9fPA9aVAACOA9ejA9dlAACiAACuAAA8AABgA9qlA9jjAACiA9pPA9oVA9nJAAAMAAA8AAF8AABoA9wPA9vVA9uJAAAMAACuAACUAAB4A-BlA92hA91JAABUAAAAA-APA99VA96TAACOA98jAACiAACsA9_jAACiAACsAAC0A-VPA-MTA-FVAACOA-LJA-KhA-JjAACYAACMAABqAAAAA-UVA-ThA-SJA-RXAAAKAABuAAAAAABqAACUAAB4A_MlA-lhA-eBA-bLAAFAA-dDAADoAAACA-kJA-hLAAFCA-jDAAFKAAACAADcA-vDA-oLAAAUA-qjAACiA-uBA-tJAAAMAAA8AADgA_LLA-4TA-zjAACiA-3BA-2JAAAMAAE8AACsA_EBA-7JAAAMA_DPA_CVA-_fAAA2A_BjAACiAAE8AAEMAABgA_KPA_JVA_IjAACiAACsAAGmAAHMAAACA_0LA_dBA_QJAAAMA_chA_XTA_UDAAAUA_WjAADWAACMA_ZDAAAUA_bjAADWAACMAABUA_nTA_gDAAAUA_mJA_lhA_kjAAA8AACMAABqAADcA_zPA_yVA_rDAAAUA_xhA_wJA_vXAAAKAABuAADcAABqAACUAABsBAGDA_9BA_4JAAAMA_8hA_7jAACsAABYAABUBAFhBAEPBADjBACJAAA4AADcAABYAABsAABqAAACBDrXBBKTBALfAAEKBANLAAGCBAzDBAgBBARJAAHcBAZhBAUjAACsBAWNAAAQBAYlAADoAABYBAbNAAAQBAflBAejAACiAAA8AABUBAyhBAjNAAAQBAplBAmJAAG6BAoFAAAgAADcBAxPBAsFAAAgBAwJBAvjAAFmAABYAADcAABsAAECBBJjBBAhBA3JAAFmBA_PBA6NAAAQBA-FBA9BAABeAAAAAAACAAEyBBIBBBHJBBEFAAD2BBGNAAAQAAACAABiAAECAABmBCUfBBNNAACWBCJlBBiFBBRDAAAgBBTLAADYBBZhBBWBAABqBBYJAAG8AAAABBfJBBcBAAFqBBejAACiAACsBBhjAACiAAA8BB2VBBlLAADYBB1DBBuBBBpJAAHoBBrPAAAKBBthAADoAABgBBwPAAAKBB0hBBzJAAG8AADcAAHMAAACBCAhBB5JAAG8BB_BBB8DAADoBB-jAACiAAF8AADcBCIBBCHJBCEDAAHoBCGjAACiAAF8AAEMAAGmBCPFBCOPBCNVAAAKAACUAABsBCTPBCSVAAAKAACUAABsBDGDBCXFAAAgBDFVBCyBBCllBCchAADoBCePAAAKBCkJBChLAAAABCjjAACiAABoAABgBCnPAAAKBCxNBCqJAAEGBCsLAAAWBCwhBCvjAACsAABoAABgAABsBC0PAAAKBDEhBDDJBC8lBC5LAAFCBC7jAACiAABoBDCNBC_LAAAWBDBjAACYAABoAABsAADaAAECAAAcBDqjBDXLBDKlAACiBDWVBDNPAAAKBDRhBDQNAAAWAABsBDVBBDUNAAAWAABsAAECAACUBDpPBDaVAAAKBDghBDfFBDelAACiAACUAAAcBDoJBDnFBDmBBDllAACiAACUAAECAAAcAABiAAEyAABmBEfFBDuDAAAgBEELBEDjBDyNAAAWBD0lAACiBD8BBD3JAAGWBD7TBD6hAABeAABUAABuBEChBEBTBEAJAAA8AAGaAABuAAEAAADEBEePBEdjBEUhBEJlAACiBETNBESTBENVAACOBEPBAABeBERJAACYAAAAAABuAAFkBEcJBEbBBEYNAADcBEalAACiAAFkAAEAAAFIAADEAAB0BFjlBE6LBEjNAAAWBE5TBEuhBEnJAAFCBEpjAACiBEtDBEsBAADoAADcAADEBE4BBE3JBEyfAADYBE0DAAAABE2jAACiAABmAAHuAAEAAAAsBFeDBFLBBE-jAACiBFKNBFBJAAEGBFJTBFIPBFFVAACOBFHhAADoAAA8AABoAAAsAAHmBFdhBFYNBFPJAABUBFXTBFSfAACWBFWPBFVjAACiAAF0AADaAAAsBFcTBFbjAACiAAHmAAAsAAEABFiPBFhjAACiAADEAAB0AACkBJCHBGtFBFoNAAAYBGAlBF_jBFsLAAFaBF0hBFvBAABqBFxDAACMBFzJAAA6AAAABF-JBF3fAAAmBF9PBF6BAAAMBF8DAACMAACoAAA0AACqAACmBGsLBGZTBGOJBGFBAAAMBGHDAAAUBGJfAAAmBGNjBGMhAAA8AACoAACmBGQDAAAUBGYBBGTfAAAmBGXjBGWhAADWAABUAACmAAIYBGrPBGqVBGdDAAAUBGjBBGgJAAAMBGiXAAAKAABuBGpjBGoJBGnXAAAKAABuAAIYAACmAACUAABsAAA-BHnDBHmjBGxLAAAUBHZNBG0lAAEeBHOTBHFJBG8VBG5fAACCBG7PAACOAAA0BG-BAAAMBHAfAACWBHEPBHDhAAA4AABqAAA0BHNPBHIVAACOBHMhBHLBAACsAAGwAACqAAA0BHUhBHRBAACsBHTJAAA4AAGwBHYJBHXBAAAMAABqAACqBHllBHghBHdBAACsBHfJAAA4AADcBHkJBHjBAAAMAAGyAACqAAA-AACmBJBlBIaNBIDTBH2hBHtfAACWBHvBAACgBH1jBHyJAABUBH0LAABYAAAAAACmBICjBH5LAABYBIBPBH8VAACOBIAJBH_BAAAMAACoAACqAAA0AACmBIRhBIGBAACgBIIJAABUBIQPBIPVBIMfAACWBIOXAAAKAACeAACcAADSBIZBBIYjBIVLAABYBIXJAAAMAACqAACmAACoBJAPBI7hBIsBBInTBIgXAAIABIifAAIeBImjBIlLAADWAAACAACmBIrVBIqXAAAKAACeAACcBI6JBI1TBIwfAAG8BI0jBIzLAAA8AAACAACmBI5VBI4XAAAKAACeAACcAADcBI_BBI-JAAAMAAIEAACoAAE-AACaBMMXBKdfBJGNAACWBKOlBJlhBJKTAAEKBJkjBJNJAAG8BJXFBJQBAABqBJSDAACMBJWPBJVVAAAKAAEQAADSBJfPBJaVAAAKBJeDBJdBAACsAADcAACcBJjDBJiBAACsAADcAAE-AACmBKFJBJ0BBJpFAAFqBJtDBJsjAAHsAACmBJvTAAEKBJzVBJyPAAAKAAE-AACcBKEDBJ3TAAEKBJ_PBJ6VAAAKBJ-FBJ9jAACMAACmAAGmBKDFBKCjAACMAACmAAHMAACoBKNLBKMPBKJVAAAKBKLTAAEKAAEMAABgAACqBKcPBKVFBKSTAAEKBKUVAAAKAACUBKbDBKYVAAAKBKaTAAEKAACUAACaAABsBMLDBMKjBLjLBKyFBKjNAAACBKllAACMBKrJBKoBAAAABKqhAAA8AAECBKxPBKuVAAAKBKwTAAGcAACUAABsBLWBBLBlBK2NAABYBK4TAAHwBLAVBK7JAAAABK9PAAAKBK_hAACsAABgAAAcBLNVBLEPAAAKBLGJAAAABLMNBLJTAAAOBLLhAACsAABgAABsBLVTBLQJAAAABLSNAAAQBLUhAACsAABUAAAcBLihBLZJAAA8BLhNBLcTAAAQBLgVBLfPAAAKAADaAAAcAADcAAECBL3BBLyNBLvJBLoFAADcBLqTAAAQBLuVBLtPAAAKAAA0AAAcBLxhAACsAACqBL2lBL1FAACMAAHqAAA-BMJJBMENBMDhBL8TAAAQBL-FAAE8BMCVBMBPAAAKAAA0AAAcAAECBMIlBMHFAACMAAHqAAA-AAEYAACmAABkBNsDBM7BBMkFBMjjBMSlAACMBMaNBMVJAADcBMXLAAACBMZhAACsAACqBMiLBMdJAAAABMhTBMghAACsAABUAABuAAA-AACmBM6lBMvNBMujBMpJAAFyBMrLAABYBMthAACsAACqAACmBM5LBM4TBM3jBM0JAAAABM2hAACsAAHuAACmAAAsAAHiAACkBNrhBNYlBNLJBNANAABUBNEFBNDjAACMAACmBNKLBNJTBNIjAAA8AACmAAAsAAHiBNXLBNQNBNPjAABYAACmBNWTBNVjBNUFAACMAADcAACmAAGGAAEUBNiNBNhFBNcLAAACBNgJBNfjAAE8AACmAAEUAACkBNqLBNpTBNojBNnJAAA8AAGaAACmAABuAAA-AAEAAAEOBZ_dBVyZBQ7PBPcHBNzDAADsBN1LAAA0BO1FBOalBOJXBN6jAAFeBN8TAAAsBOCJBN_BAAAMBOBhAAA6AACsBOEVAAAKBOIhBOHBAABqAAAAAAA8BORBBOMhAABqBOOJAAAMBOQjAAFeAAA8BOTjAAFeBOVpAAAuBOZJBOYhAAA6AACsAAAABOyTBOdNAAAYBOlBBOgJAAAMBOkhBOjfAAASAADMAABUBOxJBOsVBOpXAAAKBOrfAAASAADMBOwhBOvjAAByAABYAABSAAAABO0fAAASAADMBPDBBPAjBO5hAACQBO7JAAAMBO_NBO-lAAEaAACuAAACBPCfAAASAACSBPbNBPQTBPHXAAAQBPJfAAASBPPhBPOjBPNlAAEaAADMAACSAACyBPWlBPTjAAEaBPVfAAASAACSBPahBPZfAAASAADMAABqAAACBPefAAASBQIXBQHFBPyDBPjNAAE-BPlLAAA0BPxlBPsJBPpBAADSBPrhAAC8AAECBPuVAAAKBPwTAACeAACKAADMBQGjBQFlBP2NAAEaBP8JBP5BAAHGBP7hAAByAAECBP-LAAA0BQAVAAAKBQEhBQDBAABqAAAAAABiAADMAABmAAAmBQ6FBQ5lBQmDBQZBBQOJAADSBQQNAAE-BQYTBQTjAACMBQVLAAA0BQXhAABqAAA8AAEKBQlhBQcJAAC8BQeNAAE-BQkTBQhLAAA0BQjjAACMAAF0AAEKAAEABQ4jBQxhBQqJAAByBQsLAAA0BQwTBQvBAABqAAAAAAEKBQ3BBQ0LAAA0BQ2JAAHKAABiAAEAAABmAADMAAAmBShHBReLBQ_XAADCBRBfAADYBRdlBRKFBRFNAAAYBRJTBRIVAAF2AAE6AAEKBRWhBRNDAAAUBRVjBRQNAABYBRSBAADWBRUJAAA8AADcAACSBRcBBRZDAAAUBRbJAAAMAABgAACyAADMBR0FBRxlBRwjBRjXAAHCBRlDAACMBRrhBRoBAABqBRqJAAA6AAAABRvJBRuBAAAMAAC0AABgAABoBRzNAAAYAABsBSODBR9BBR8jBR5hAACsBR7JAAAMAABgAABoBSHlBSGjBSBNAAEeBSFhBSEJAAA4AADcAAHMAABoBSNhBSMjBSLJAAA4AADOAABoAABqBSglBSZBBSWhBSVjBSUNAACgAAACAABoBSYJAAAMAABgBSfhBSeJBSdNAABUAAACAAAAAAC0AAB4BT7XBSkLAADCBTMFBSvDBSoTAACeBSqNAAFEBSulBStjAACMAABoAABsBTLjBTChBS7NBS0lAAGeBS2TAAAQBS4BAAHABS6JAAG-AAAABTBlBS-JAAG-BTABAABqAAAAAABsBTKBBTJJBTGNAADcBTIlAAHGAABsAABgAAC0AABoBT6fBTlNBTQTAAAQBTUlBTTjAAGeAABoBTkDBTdBBTYJAAHeBTchBTbjAACsAABoAABgBTjJBTihBThjAAG-AABoAABqAADOAAB4BT5lBTwJBTvDBTqBAAHeBTuhBTtjAAG-AABoAAHMAAACBT4hBT3DBT2BBT1jAACsAABoAADcAAACAABgAABsAAAmBVNFBUyDBUXlBUIBBUFLBUCJAAAABUEhAABqAABgBUHjAACMAABoBUWhBUTLBUMJAACuBUONAAACBUSTBURVAACcAAAIAAGGBUVjAACMAABoAAEABUxNBUkBBUbLAAACBUjTBUeJAADcBUijBUhhAACsAABgAABoAABuBUwhBUnLAAACBUvTBUqVAACcBUujBUtJAAE8AAAIAABoAABuAAEAAABsBVMLBVLjBVIlBVDhBU4JAAA8BU6NAABYBVATBU9VAAG4BU_BAABqAAAIBVCfAADYAAEKBVHBBVGJAAD-AABgAAEABVKfAADYAADMAADEAAB0BVxlBVSLBVRfAADYAAAmBVwDBVvTBVgBBVfjBVcJBVZNAAFyBVbVAAG4AAAEBVehAACsAABgAABoBVuhBVpNBVkJAABUBVojBVnVAAG4AAAIAABoBVtjBVsVAAG4AAAEAABoAAEAAAAsAAB0AACkBZkfBV1PAAASBYpNBXKFBV5HAAAYBWrLBV8DAAACBWYjBV_lAABYBWLTBWGBBWDJAADcBWFhAADgAABgBWKhBWJJAAA8AAHaAADoBWTBBWOJAADcBWSXBWRhAADgAABgAABuBWXhBWWJAAA8AAHaAADoBWqXBWbTAAAQBWjBBWilBWfJAADcBWhhAABqAABgAACiBWphBWolBWnJAABUAADIAACiAACsAADEBXDXBXClBW5JBWwTAAAQBW4jBWzBAADcBW1hAABUBW3DAACMAAC0AABoBXBhBXAjBW9BAABqBW_DAACMAAAAAABoAABgAAFGBXJDBXIlBXHjAACMAABoAAFGAAB0BX-lBXxBBXSHBXPhAACgBXRJAAAMAABgBXwDBXhTBXaJBXXLAAAABXZjAAFyAABoBXghBXdLAABSBXfjAACsAABoAABgBXnjBXkJAAFyBXmhAACsAABgBXvLBXqJAAAABXuVBXthAABSAABgAAGUAABoAAAgBX5hBX0JAABUBX4jBX3LAABYAAGWAAFsBX9jBX8LAABYAAIoAABeBYUBBYTDBYEHBYDLAAAUAAFGBYITBYHXAAAQAACkBYSXBYRjBYQLBYNJAAAABYPhAACsAABgAAFGAACiAAAsAAAgBYohBYnDBYmJBYbHBYajAAA4AACiBYfTBYeXAAAQAACkBYlXBYkjBYjLAAA8AAFGAACiAAAsAADOAAAgAABqBZjlBZAFBY_jBYwHBYvLAAFaAAAWBYyDAACMBY-LBY5BBY2JAAD-BY4hAABqAABgBY9hBY8JAAA8AAEGAAIWAAAWAAIIBZaBBZZLBZGHBZFDAAAUAAAgBZYjBZPTBZODBZLJAAAABZNhAACsAABgAAAgBZXVBZWDBZTJAAAABZVhAACsAABgAAAgAACOAAIIAAAWBZihBZhJBZgLBZfjAAA8AAIIAAAWAADcAAHMAABsBZ-lBZ3HBZuFBZpNAAAYBZtjBZsLAAFaAAAWAAG0BZ2DBZ1jBZyLAAAUBZ0NAAEeAAAWAAG0AAAgBZ9FBZ8jBZ7DAACMAABkAAG0AAAmAADMBiblBe-FBbTHBaENAAAYBayTBadLBaSJBaJBAAAMBaLDAAAUBaNjAAFaBaRZBaQhAAA6AACsAACmBaUjAAFaBacZBaXDAAAUBabBBaahAABqAAEEAAIGAACmBanJBagBAAAMBamjBajDAACMBalhAAA6AAFcAAEoBaxZBawhBarBAABqBavDBaujAACMAAEoAAAAAAEEAAAWBbGjBa1LAAFaBbFPBa-hBa5DAACMBa7BAABqBa9JAAA6AAAABbEJBbBDAACMBbDBAAAMAAFcAAEEAABwBbSZBbRPBbQVBbPLBbMfAAA2BbOXAAAKAAD8AAEoAABGAABwAACmBcnDBcCNBbXLAAACBbZjAACMBcBZBbsTBbdXAAAQBbnBBbgJAADcBbmPBbjVAACOBblhAABqAAA8AABoBbrhBbqJAABUAAF0AAEABb2hBb1VBb0PBbxfAAFQBbzXAAAKAAD8AABoAABGBb6BBb5JAADcAAA8BcAXBb_PBb-VAAAKAABGAABoAAD8AACmBcEjAACMBcmZBclPBcKfBcJLAADYAAEoBcYBBcTTBcQJBcPLAAAAAAEoBcShAABqAAEEBcXVBcWXAAAKAAD8AABGBckhBcfTBceJBcdLAACuAAEoAAD0BcjVBciXAAAKAAD8AABGAAECAABwAACmBeNXBdUNBcrTAAAQBdDjBcuLAABYBc4JBcxBAADcBczhAABUBc3PBc2VAAAKAABGAAC0Bc8hBc7BAABqAAAABdCBBdBPBdAVAAAKAABGAABgAAAABdTZBdSfBdHLAADYBdNhBdKBAABqBdMJAABUAAAABdRBBdQJAADcAAA8AACsAABmAACmBeMPBdpBBdYVAAAKBdgjBdfTBdcJAAD2BdehAABqAAEEAABGBdoZBdnTBdkJAAD2BdmhAABqAAEEAABGAACmBeFhBd8jBdzJBduLAAA8BdwVAAAKBdyTAAG6AABGBd7ZBd2VAAAKBd6TBd5LAAHwAAAAAABGAAEGBeEZBeDJBeAVAAAKBeCTAAG6AABGAAIGAACmBeLZBeKLBeJfAADYAAECAAFcAACoAABwBenLBemjBeZBBeSNAABYBeYTBeVJAAD-BeXhAABqAAEEAAD8BelZBecfAADYBekTBejhBegNAABYBeiJAAA8AAD0AAEAAAD8AAEOAADEBe9PBe8ZBezhBeyNBexTBeuBAABqBewJAABUAAAAAAD8AAFgBe7BBe6JBe5TBe4NAADcAAFgAAD8AAFIAAEAAAEOAAB0BhCDBftHBfWBBfNNBfEjAAEeBfGJAAAMBfIhAACgBfMZBfLLAAAUAAA8AACmBfPLAAAUBfVjBfShAACsBfUJAAAMAAEEAAEoBfshBfZLAAAUBfhjBfcNAAEeBfgPBffJAAA4AADcAABwBfrZBfqNBfnTBfmJAABUAAGsBfpJAABUAAGsAAEoAACmAABWBghBBggXBgffBgINBfzTAAAQBf9LBf2JAAAABf8VBf5PAAAKBf7hAABSAABgAABGBgHVBgAPAAAKBgGjBgDJAAFyBgFhAACsAABgAABoAABGBgePBgLVAAAKBgVLBgOJAAAABgUTBgRjAAHwBgTZAADYAACmAABGBgdZBgYJAAHoBgchBgbjAACsAAEoAAEEAAAWAABwAAAiAABABhBhBhAXBg_fBguNBgnTAAAQBgtVBgqPAAAKBgsJAABUAADUAABGBg-PBg3LBgyVAAAKBg2TBg1JAAG6AADcAABGBg9JBg6VAAAKBg8TAAG6AABGAADcAABwAAAiAABAAABWBiaZBhvLBhGfAADYBhuHBhtjBhchBhRTBhMNAABYBhOBAADWBhQJAAA8AADcBhTNAABYBhbVBhaXBhXBAADWBhZPAAAKAABwAAD8AABGBhsBBhjTBhgNAABYBhiJAAAMAAEEBhrVBhqXBhnPAAAKBhpJAAAMAABgAAD8AABGAABWAABQAAAiBiZPBiOHBiBBBiANBh5TBh2hAACgBh4JAAAMAACwBh_VBh8hAACgBh-JAAAMAACwAABGAAACBiNhBiMNBiHTBiGJAABUAAAABiLVBiKJAABUAAAAAABGAAACAABWBiYXBiXfBiWNBiTVAAAKBiVTAAAQAABGAAACAAAiAABAAACIAAAgAABaCUknB3NbBq8dBihlAABaBl_FBj8DBilZAAAgBjRLBioPAACIBi0HBirXAABABitfAAAiBivNAAACBizVBiyTAABGAAAQAAAKBjCBBi3hAABWBi5NAAACBi_TBi8VAABGBi-JAAAAAABUBjBJAAAAAABUBjENAAACBjMTBjHVAABGBjLhBjKJAACwAAAMAACgBjQhBjPJAACwAAAMAACgBj7fBjUHAAAiBjWjAABQBjohBjZBAABWBjjTBjcVAABGBjeXAAD8BjiPBjhJAABgAAAMAAAKBjnNBjmJAAEEAAAMAABYBj0TBjzNBjsVAABGBjuXAAD8BjyBBjxPAABwAAAKAADWAABYBj6NBj5BBj4JAADcAAA8AADWAABYAADYBlSHBkfBBkAhAABWBkCXAABABkEfAAAiBkWNBkHPAABwBkPLBkKJAADcBkOVBkNTAABGAAG6AAAKBkVVBkSTAABGBkUJAADcAAG6AAAKBkeTBkZVAABGBkdPBkcJAADUAABUAAAKAAAQBkhXAABABkjfAAAiBk7NBkmPAABwBk6VBkxLBkqZAAAWBkwJBkthAAEEBkvjAAEoAACsAAHoBk5JBk0TAABGBk4jBk3ZAACmAADYAAHwAAAAAAAKBlRTBlILBk_VAABGBlHPBlCjAABoBlGJBlFhAABgAACsAAFyAAAKBlQJBlLVAABGBlPPBlOhAABgAABSAAAKAAAAAAAQBlqBBlVhAABWBlpLBlijBlZZAACmBlbNAAEoBlfTBleJAAGsAABUBlhJAAGsAABUBloNBllPAABwBlnJAADcAAA4AAEeAAAUBl0NBlzLBlujAAEoBlyhBlxJAAEEAAAMAACsAAAUBl-jBl9JBl8hBl5ZAACmBl7LAAA8AAAUAACgAAAMAAEeBprHBoYDBmzXBmaLBmFPAAB0BmHZAAEOBmRhBmKBAAEABmMJAAFIBmOTAAD8BmQNAAFgAADcBmTNAAFgBmVTAAD8BmZBBmYJAAAAAABUAABqBmcjAADEBmqBBmfZAAEOBmpfBmiTAAD8BmkhAAEABmoNBmnJAAD0AAA8AABYAADYBmyNBmtTAAD8BmxJBmwhAAEEAABqAAD-AABYBntNBm2PAABwBnaBBm_hBm6ZAACoBm8LAAFcBm-fAAECAADYBnJjBnCZAACmBnEJAAIGBnIVBnHTAABGAAG6AAAKBnTJBnMZAAEGBnSVBnPTAABGBnRLAAAAAAHwAAAKBnZLBnYVBnXTAABGAAG6AAAKAAA8BnsVBnljBneZAACmBngTAABGBnkJBnjhAAEEAABqAAD2BnnTAABGBnrJBnqhAAEEAABqAAD2AAAKBoXTBoAjBnxZAACmBnzfAABmBn_LBn6hBn3BAACsBn5JAAA8AADcBn-BBn9JAAAAAABUAABqAADYBoWLBoNJBoKhBoFBAAAABoHPAABgBoJVAABGAAAKBoMBAAAAAABqBoVBBoUhBoRPAAC0BoTVAABGAAAKAABUAADcAABYAAAQBo-NBo9jBocZAACmBoePAABwBo6fBotBBoihAAECBooTBolVAABGBonXAAD8AAAKBoqJAAD0BosLAAEoAACuBozTBowVAABGBoyXAAD8AAAKBo3JBo2hAAEEAABqBo5LAAEoAAAABo8LAAEoAADYAACMBpqLBppjBpCZAACmBpYTBpPhBpMBBpHXAAD8BpJPAABoBpLVAABGAAAKBpOJAAA8AADcBpRVAABGBpTPAABoBpXfBpWXAAD8AAAKAAFQBpoXBpfBBpchAAEABpeJAAF0AABUBpnJBpiPAABoBpmVBplhAAA8AABqAACOAADcAAAQAACMAAACBq7NBqOTBp7jBpwZAACmBpyPAABwBp0VAABGBp2LAAEoBp6fBp5XAAD8AAAKAAA2BqNLBp-PAABwBqGhBqBJAAEEBqFDBqEBAAFcAAAMAACMBqMDBqLBBqKJAAAAAAA6AABqAACMAAFaBqkLBqbJBqSZAAAWBqUhAAEEBqaBBqXDAAAABqZjAAEoAACMAABqBqjBBqejAAEoBqiDBqhhAAFcAAA6AACMAAAMBqwJBqvjBqoZAACmBquDBqrBAAIGBqthAAEEAABqAAAUAAFaBq6BBq5DBq4jBq1ZAACmBq3hAACsAAA6AAFaAAAUAAAMAAAYBvKZBrZfBrAlAADMBrIHBrDFAAAmBrFjAAG0BrHDAABkAACMBrSFBrLDAAAgBrNjAAG0BrRLBrQNAAAWAAEeAAAUBrYNBrVjAAG0BrXLAAAWAAFaAAAYBvJPBsWNBrdlAABsBsBFBroBBrhhAAHMBrjJAADcBrlLAAAWBrnjAAIIAAA8BrqLAAAWBr-HBrtjAAIIBr3TBrwVAACOBryDAAAgBr2JBr1hAABgAACsAAAABr5DAAAgBr9JBr8hAABgAACsAAAABsADAAAgAAAUBsDjAAIIBsTHBsSDBsHLAAAWBsNBBsKhAAIWBsMJAAEGAAA8BsRJBsQhAABgAABqAAD-AACMBsVLAAAWAAFaBt2FBtDlBsuBBsbhAABqBsdDAAAgBsfJAADOBsrHBsoTBsjXAAAsBsljAACiBsnLAAFGAAA8BsqXAACkAAAQBstjAACiAAA4BswDAAAgBtAHBs9TBs0XAAAsBs2jAACiBs4LAAFGBs8JBs7hAABgAACsAAAABs_XAACkAAAQBtCLAAFGAAAUBtRBBtKhBtHjAABeBtJLAAIoAABYBtQJBtNjAAFsBtPLAAGWAABYAABUBtxHBtUDAAAgBtkTBtfjBtYLAABoBteJBtbVAAGUBtdhAABgAABSAAAABtjJBtihAABgAACsAAFyBtsJBtnhAABgBtrLBtqjAABoAACsAABSBtwLBtvjAABoAAFyAAAABt1hBt0JAABgAAAMAACgBvIHBuXLBuAXBt7DAAB0Bt9lAAFGBt_jAABoAACMBuClAAFGBuMJBuFhAABgBuHjAABoBuLBBuKDAAAAAACMAABqBuWTBuPjAABoBuVBBuUhBuTDAAC0AACMAABUAADcAAAQBvHDBusjBubXAADEBurTBukBBufhAACsBuhlAACiBujJAADIAABUBumlAACiBuqJBuphAABgAABqAADcAAAQBvGlBu7TBu0BBuxhAADoBuzJAAHaAAA8Bu6JBu3XAABuBu5hAABgAADgAADcBvBBBu-hAADoBvAJAAHaAAA8BvFJBvEhAABgAADgAADcAABYAAACAAAYAAASB0CPBydHBxEXBvzFBvQlAACkBvwLBvTDAAB0BvVTAAAsBvlBBvYhAAEABveNBvbjAABoBvdVAAAEAAG4BvkJBvhjAABoBvjVAAAIAAG4AABUBvnjAABoBvrJBvqhAABgAACsBvvNBvuVAAAEAAG4AAFyBvyfAAAmAADYBwPDBv2LAAB0Bv4jAADEBv8lBv7fAADMAADYBwChBv_BAAEABwBJAABgAAD-BwOJBwNNBwITBwHfAAEKAADYBwMVBwLBAAAIAABqAAG4AABYAAA8BwrlBwSNAABsBwgBBwVhAAEABwfLBwYTAABuBweVBwbjAABoBwdJAAAIAAE8AACcAAACBwqLBwjTAABuBwpJBwmjAABoBwohAABgAACsAADcAAACBw7BBwuhAAEABwyLBwxjAABoAACMBw6JBw5NBw2TAAGGBw4VAAAIAACcAAACAACuBw_LBw-jAABoAACMBxDJBxChAABgAABqAAAABycLBx1FBxIfAAAmBxeNBxLlAABsBxVJBxOhAABgBxQDAAACBxSBAADcBxUjAABoAACsBxXDAAACBxdBBxahAAHMBxcjAABoAAG-AAHeBx0TBxxlBxiDAAB4BxqBBxlJAADOBxnhAABqBxpjAABoAAG-BxwJBxthAABgBxvjAABoAACsAAHeBxzjAABoAAGeAAAQByTDBx4jAABoByChBx7BAAC0Bx9JAABgByBNByAlAABsAAHGAADcByKNByFlAABsByJJByIBAAAAAABqAAG-BySlByRTByQBByPJAAAAAAG-AAHAAAAQAAGeBybTByaNByXlAABsByZjAABoAACMAAFEAACeAADCBzhLBzMFByzDByilAAB4ByqBBylhAAC0BynJAAAABypNAAACAABUByuhBytJAABgAAAMBywjAABoByyNAAACAACgBzFBBy8lBy3hAABqBy5jAABoBy7JAADOAAA4By-jAABoBzENBzBhAAHMBzDJAADcAAA4AAEeBzHjAABoBzLhBzKJAABgAAAMAACsBzQlBzPNAABsAAAYBzSjAABoBzgXBzfDBzahBzXJAABgBzZBAAC0AAAMBzeBBzdJAAAAAAA6AABqAACMAAHCB0BXB0AfBzllAADMBz5FBzuhBzpBAACyBztDBzsJAABgAAAMAAAUBz4DBzxjAACSBz3NBz2BBz1JAADcAAA8AADWAABYAAAUBz_NBz8TAAEKBz-VAAE6AAF2AAAYAADYAADCB1iHB1hfB04XB0HFAAAmB0JlAADMB0dDB0MjAABmB0UhB0PBAAEAB0TLB0SJAABiAAHKAAA0B0cJB0bLB0YTAAEKB0aBAAAAAABqAAA0AAByB0rBB0ghAAEAB0qJB0pNB0kTAAEKB0oLB0njAAF0AACMAAA0AAE-AAC8B03JB02NB0vTAAEKB01jB00LB0zhAAA8AABqAAA0AACMAAE-AADSB06FAAAmB1QDB09jAABmB0_lAADMB1PNB1KJB1JLB1IVB1FhAABiB1HBAAAAAABqAAAKAAA0B1OBB1NhAAECAAByAAHGAAEaB1gNB1fLB1UlAADMB1aJB1ZVB1YTAACKAACeAAAKB1eBB1dhAAECAAC8AADSAAA0AAE-AAASB3MDB3LLB2MFB1_BB1oNAAACB10TB1vlB1shAABqB1ufAADMAAASB1zjB1yfAACSAAASAAEaB1-XB19fB14hAACyB16jAACSB18lAADMAAEaAAASAAAQB2DjB2CfAACSAAASB2LhB2KJB2HNAAACB2JlAACuAAEaAAAMAACQB2olB2RTB2QfAADMAAASB2nNB2gBB2VJAAAAB2bVB2YhAABSB2ajAABYAAByB2fXB2efAADMAAASAAAKB2mJB2jhAABUB2lfAADMAAASAAAMAAAYB26XB2zBB2yjB2xpB2uJAAAAB2whAACsAAA6AAAuAAFeB25hB24JB23jAAA8AAFeAAAMAABqB3KjB3JTB3EJB3DVB3AhAAA8B3CBAAAAAABqAAAKB3IBB3HhAACsAAA6AAAMAAAsAAFeAAA0AADsCJVdB_YZB77HB4yXB3TDAAEOB4FBB3WhAAEAB3qlB3hNB3aLAAA-B3cTAABuB3ejAACmB3gJAAGaAAA8B3jFAACkB3pLB3mJAAEUB3ojAACmAAE8AAACB34JB3tLAAEUB31NB3wTAAGGB3yjAACmB30FAADcAACMB33jAACmAABYB4ENB4BFB38LAAHiB3-TAAAsB4AjAACmAAA8B4DjAACmAACMAABUB4dFB4IlAACkB4UNB4LLAAHiB4NTAAAsB4PjAACmB4TJB4ShAAHuAACsAAAAB4WjAACmB4cJB4bLB4ahAACqAACsAABYAAFyB4fjAACmB4xlB4qNB4jLAAA-B4pJB4mTAABuB4ohAABUAACsAAAAB4wJB4vLB4uhAACqAACsAAACAADcAACMB6ifB41DAABkB43jAACmB5fLB5MBB47JAAEYB5BNB4-lAAA-B5AFAAHqAACMB5DhAAECB5LTB5KFB5HVAAAcB5JPAAA0AAAKAAE8AAAQB5SNB5PlAAA-B5RFAAHqAACMB5WJB5VhAACqAACsB5eFB5dTB5aVAAAcB5cPAAA0AAAKAAAQAADcB6RFB5uBB5jhAAECB5tJB5mNAADcB5sTB5pVAAAcB5rPAADaAAAKAAAQAAA8B6ElB55VB5yTAAAcB54JB53NB52hAABUAACsAAAQAAAAB6DPB6CJB59NAABsB6BTB6AhAABgAACsAAAOAAAAAAAKB6QNB6PTB6IVAAAcB6OJB6NPB6MhAABgAACsAAAKAAAAAAHwAABYB6hNB6glB6bJB6WPAABsB6aVB6ZTAACUAAGcAAAKB6fBB6ehAAECAAA8AAAAAACMAAACB76NB6zlB6mPAABsB6uFB6pDAACaB6tVB6sTAACUAAEKAAAKB6yTB6xVAACUAAAKAAEKB7dhB6-JB63LAACqB65PAABgB69VB68TAAEMAAEKAAAKB7QBB7BDAACoB7PTB7IPB7FFAAHMB7HjAACmAACMB7OVB7LFAAGmB7NjAACmAACMAAAKAAEKB7cFB7ZDB7YTB7VVAACcB7XPAAE-AAAKAAEKB7bjAACmAAHsAAFqB75TB7gjAACmB74JB7vFB7oPB7lDAAE-B7nBAADcAACsB7uVB7rDAACcB7tBAADcAACsAAAKB73BB72DB7zPAADSB71VAAEQAAAKAACMAABqAAG8AAEKAACWB-RFB9YDB7_lAACaB8nNB8CPAAE-B8IhB8FBAACoB8HJAAIEAAAMB8YBB8LJAADcB8RTB8OVAACcB8QXAACeAAAKB8XfB8UjAACmB8WLAAACAAA8AAG8B8eTB8bVAACcB8dXAACeAAAKB8mXB8lfB8ijAACmB8kLAAACAADWAAIeAAIAB8_TB8yhB8rBAACoB8tjAACmB8xLB8wJAACqAAAMAABYB8-BB89JB82PAADSB84VAACcB88fB87XAACeAAAKAACWAABUAACgB9NhB9CjAACmB9MLB9FPAAA0B9LVB9IJAACqB9KBAACoAAAMAACOAABYB9XfB9WBB9RjAACmB9VJB9ULAAAAAABYAABUAACgAACWB9ajAACmB-QLB9pNB9elAAA-B9khB9hJAACqB9jBAAGyAAAMB9oBB9nJAADcAAA4AACsB-PlB92TB9xhB9uJAACqB9wBAABqAAAMB91BB90JAAGwAAA4AACsB-AJB95PAAA0B9_VB98hAACqB9-BAAGwAACsAACOB-KVB-JBB-IfB-FPAAA0B-HhAABqAAA4AACWAAAMB-OfB-NPAAA0AACOAACCAAEeAAAUB_XNB_AlB-VLAAA-B-pTB-YPAABsB-aVAACUB-oDB-jBB-ejAACmB-gJAAIYB-iXAABuAAAKB-nJB-mXAABuAAAKAAAMAAAUB-1JB-0DB-tBAAIYB-zfB-wjAACmB-yhAABUAADWAAAmAAAUB-_BB--DB-9fB-6jAACmB-8hAACoAAA8AAAmAAAUAAAMB_CjAACmB_WLB_PhB_GJAACqB_OfB_JPAAA0B_NBB_MDAACoAACMAAAMAAAmB_VBB_UDB_TJAAAAAAA6AACMAABqAAFaAAAYCE2HCBTXCAgFB_dlAACkCAHLB_kDB_hPAAB0B_jjAADEAACiB_4BB_nhAAEAB_tNB_qTAAAsB_sjAAHmAACiB_3JB_wTAAAsB_2fB_zPAADaB_1jAAF0AACiAACWAABUCAGjB_7NAAHmCAFJB_-TAAAsCAAPAABoCAEVCADhAAA8AADoAACOAAEGAACiCAfNCAKTAAAsCAWhCANBAAEACAPJAAHuCAVfCAUDCATjAABmAACiAAAAAADYCAeJCAdjCAaDAADECAcBAADcAADoAACiAAFCAAAWCBSDCA9LCAkPAAB0CAmjAADECAwhCApJAAFICArBAAEACAvNCAulAAFkAACiAADcCA8lCAzNAAFkCA1TAABuCA7VCA6BCA5JAAAAAACYAABeAACOAACiCA_jAADECBRNCBQlCBJBCBEhAAEACBGTAABuCBIJAAGaAAA8CBPJCBMTAABuCBOhAABUAABeAAGWAACiAAAWAAAgCD1TCCsfCB7DCBYjAABmCBsLCBbPAAEyCBrVCBmhCBfJAABiCBhFAAAcCBjBAAECCBllAACUAACiCBoFAAAcCBqlAACUAACiAAAKCB6lCBvVAACUCB5PCB2hCBzBAAECCB1NAABsAAAWCB4NAABsAAAWAAAKAACiCCrFCB-VAAAcCCSBCCRPCCChAAECCCEJAADaCCMlCCHNAABsCCLLCCKjAABoAACYAAAWCCQLCCPjAABoAACiAAFCAAAKCCglCCfPCCWNAABsCCeJCCdLCCahAABgCCcjAABoAACsAAAWAAEGAAAKCCqhCCpPCCkJAABgCCoLCCnjAABoAACiAAAAAAAKAADoAAAgCD0NCC5lCC0FCCxPAABsCCzVAACUAAAKCC2PAABsCC4VAACUAAAKCDhFCDOVCDFhCC-BAAGmCDAJAAEMCDEDCDDjAAF8AACiAAHoCDNJCDIBAADcCDMDCDLjAAF8AACiAADoAAG8CDgLCDRDAAACCDZBCDYPCDVhAAHMCDXJAADcAAG8AAAKCDfJCDePCDdhAABgAADoAAAKAAHoAADYCDzDCDyLCDthCDoJCDnjAAA8AACiCDsBCDrjAACsAACiAAFqCDxBCDwJAAAAAAG8AABqAADYAAAgAACWCE1fCE0LCEPDCD6jAABmCEEhCD9BAAECCD_JAABiCEDFCECNAAACAAAQAAD2CEOJCEHPAAEyCENNCEKFAAACCEMBAAAAAABeAAAQAAFmCEjBCEShAAECCEiNCEdlCEWPAABsCEcFCEZJAADcCEbjAABYAAFmAAAgCEhJCEgFAADcAAAgAAG6AAAQCEzJCEshCErNCEolAABUCEqjAAA8AACiAAAQCEyjCExNCEwlAABYAADoAAAQAACsAAHcAAGCAAEKCH2FCGpNCF0lCFNLCE8DAAACCFGBCE_hAABqCFBPAABsCFDjAABYCFFJAADcAAA4CFMJCFJhAABUCFLjAABYAACsAAAMCFlBCFcTCFRPAABsCFTVAACUCFbDCFWhAABqCFYJAADcCFaXAABuAAAKAAAUCFkDCFfJAADcCFhhAABqCFjjAACMAAA8AAAUCFzJCFohAABUCFuTCFtDCFsjAACMAADWAAAUCFyDCFxjAACMAADWAAAUAAAMCGchCGTDCF4LAAACCGMTCGBBCF8PAAHMCF-VAAGmCGAjAACsAACiCGLJCGEPAABgCGGVAAEMCGKfCGJjAAE8AACiAAA2AAAMCGSjCGPBAACsCGRJAAE8AAAMAACiCGbLCGajCGXBAADgCGZJAAA8AAAMAACiAAAUCGkBCGfJAADcCGjLCGiDAAACAAFKAAFCCGoLCGnDAAACAADoAAFACH1DCH0LCHRBCHClCGvPAAB4CG5TCGyVAACUCG0hAABqCG2JAAAACG4XAABuAAAKCHBVCG8JAAAACG-hAABqCHAjAACMAACYAACOCHOhCHFPAAC0CHJVCHIjAACsAACiCHNTCHMjAACsAACiAACOCHQJAAAAAABUCHvhCHkTCHblCHWPAAB4CHYVAACUCHaJAACuAAAMCHjjCHePAABoCHgVAAF8CHiJAAA8AAAMAACiCHuJCHnPAABgCHtVCHqjAAA8CHslAACuAACiAACOAAAMCHzlCHyjAACMAAB8AACgAAAWAAGqCJULCJTNCIilCIPTCH8PAABsCIGJCH_hAABUCIFDCICBAAAACIEjAABYAABeAAAgCIOBCINDCIKVAACUCIMXAABuAAAKAAAgAAAMCIhDCIaBCIThAABSCIVjAABYCIZXCIYJAAAAAAAyAAAsCIgJCIdhAABUCIfjAABYAABeAAAMAAAgCJSDCJNhCI4JCInPAABgCIrVCIqjAAA8AACiCIvTCIujAAA8AACiCI3XCI2fCI1pCI0jAAA8AACiAAAqAAAcAAAKCJMBCI7PAAC0CI_VCI-jAACsAACiCJDTCJCjAACsAACiCJLXCJKfCJJpCJIjAACsAACiAAAqAAAcAAAKAAAMCJRBCJQJAAAAAAA6AABqAAAgAAAYAAAeCSPNCPmHCMLXCKElCJbFAACkCJdPAABsCJ1LCJgDAAFkCJqBCJjTAABuCJlhAAEACJpZCJofAAB2AAASAAAgCJ0JCJtTAABuCJzVCJwjAABYCJyhAABUAACsAABGAADUCKDZCJ-BCJ9fCJ6hAAEACJ8DAABkAACIAAASCKCDCKBfAABkAAASAACIAAA0CK-FCKtPCKITAAAsCKWLCKLDAAACCKNjAABoCKThCKQBAAEACKSVAAAEAABGCKVVAAAEAABGCKchCKZBAAEACKbVAAAEAABGCKoZCKjfCKgDAABkCKiVAAAEAABGCKnJCKmVAAAEAABGAAFUCKsJCKrVAAAEAABGAAFCCK9fCKwTAAAsCK4jCKzDAABmCK1LAAHmCK3ZAAG0AAA0CK8ZCK7LAAHqAAEiAACiAAASCLiDCLBjAADECLVPCLELAAB0CLUZCLPJCLMBCLJTAAGGCLLVAAAIAABGCLOhAABgAABqCLThCLSBAAEAAAD-AAA8AACiCLdJCLcLCLZhAAFICLbBAAAAAABqAAEiCLhhCLgBAAEAAADUAADACMKZCL9PCL0BCLnhAAEACLtJCLqTAAGGCLsVAAAIAABGCLzfCLyLCLxjAABoAACMAACuAAFUCL8jCL3fAAG0CL7JCL6hAABgAABqAAFqAACMCMJfCMGBCMBhAAEACMFJCMELAAH-AACIAADACMIjAAG0AACMAAASAAAgCOVLCNClCMPPAABsCMlFCMkfCMTDAAACCMVZAAB2CMdBCMYhAABqCMcVCMbTAAAcAAD8AAAKCMjJCMiVCMhTAAAcAAD8AAAKAADSAAASCM3JCM2fCMzDCMqhAABUCMsjAABYCMuZAABkCMyVCMxBAAAAAABeAAAKCM1ZAAB2AAAgAAASCNBBCNAfCM7jAABYCM9hAAECCM_ZAAB2AAByAAASAABICN2JCNXDCNMfCNHhAABiCNJZAABkCNLjAABmAACiCNWPCNVTCNQhAABgCNSBAAAACNUFAAACAABqAAD8AAASCN1TCNkPCNbhAABgCNhFCNeBAADcCNgjAABoAACsCNjjAABoAACMCN0pCNpFCNoVAAAqAAAKCNthCNsjAAA8AACMCNzBCNyZCNxfAAH-AAASAAAgAABqAAAuAAD8COUhCOFBCN6fAAECCOETCODPCN-FAAHMCOADAAC0COCjAABoAACMAAASAAD8COTFCOIDAAACCOSZCOLfAAHqCORTCOQPCOPjAABoAAHsAAASAAD8AAHeAABIAABMCPlZCO4lCOxFCOsfCObDAABkCOlBCOehAABqCOkTCOhVAAAcCOjPAABsAAAKAAD8COrTCOoVAAAcCOqPAABsAAAKAAD8COwTCOvPAABsAAASAAD8COzPAABsCO3DCO2fAABkAAASAACICPkjCO7fAAG0CPjTCPiPCPRJCPKFCPBBAADcCPDVAACOCPFhAABgCPJDCPIpAAEWAAIcAAImCPQDCPNhAABgCPPBAADIAABqAAGICPhhCPYBCPVFAAHMCPXDAACsAAGICPgFCPfDCPcVAACOCPepAAEWAAIcAAAAAABIAABMAAASAAD8AAH4AADCCRoFCP5lCPqPAABsCPyDCPtLAAACCPxZCPwfAADKAAASAAA0CP4ZCP3LCP2fAAB2AAASAAAUAADsCQ3hCQePCQRDCP-LAAACCQETCQBBAAHMCQDJAABgAAAMCQKZCQHBAAHMCQJJAABgAAAMCQQXCQNBAAHMCQPJAABgAAAMAADCCQVjCQULAABoAAAUCQdXCQcfCQZBAAHMCQbJAABgAAAMAADkAADiCQuDCQhLAAACCQtZCQsjCQpTCQmBAACsCQoJAAE8AAAMCQrfAAG0AAASAAEiAAA0CQ2LCQ1jCQyBAADgCQ0JAAA8AAAMAADqAAAUCRRBCQ6JAADcCRKDCQ9LAAACCRJZCRIfCRHXCRGPCRDTAAC6CRFVAAFQAABGAADAAABMAAFUAAFCCRQjCRPZCROfAAG0AAFUAAFKAAA4CRjZCRifCRhXCRgPCRbLCRYDAAACCRajAABoAACsCRfDCRejAAG0AADWAAAUAADuAAFSAADmCRnLCRmDAAACAADoAAFACRslCRrPAABsAADyCSOXCSNfCSMPCSHZCRyjAAG0CSGLCSFpCR-JCR9DCR4BAAAACR6TAABCCR8VAAA2AABGAACMCSEhCSBTAABCCSDVAAA2AABGAAA6AAE0AAFaCSLLCSKjAABoAACiAAAeAADyAAAiAABACUjXCTmHCTlfCSkDCSVjAABmCSflCSYFAACkCSePCSbLAAB0CSdZAABkAAAWAABwCSjLCSiPAAB0AABwAABYCTMFCSnlAACkCTLPCS8BCSrhAAEACS1LCSuTAAAsCSwjAABoCS0ZCSzJAAH-AABUAACiCS7ZCS4TAAAsCS6jAAG0AABYAAAWCTGZCS_jAAG0CTFJCTCTAAAsCTEhAABgAACsAAFyCTKLCTJjAABoAACiAAAWAABwCTkZCTZBCTQhAAEACTYPCTXLCTUjAABoCTWJAAH-AAE8AAACAABwCTjPCTcjAAG0CTilCThJCTghAABgAACsAADcAACMAABwAAAgAAAaCUifCUhPCUgFCUFlCTwDCTtLAAB4CTvZAADKAAAWCT8BCT7LCT0TAABuCT2jAABoCT4JAADOCT6hAABqAAA4AAAUCUELCT_jAABoCUDhCUCJAABgAAAMAACsAAAUCULjCUILAABoCUKZAAG0AAAWCUfDCUeLCUXBCUQTAAB-CUSJAAAACUWZCUVVAAA2AABGAACiCUdhCUaTAAB-CUcJAABgAAAMAACgAABYAAEeAAAYAABwAAAaAABcC5iPCqBNCbeLCWZbCUqdAABwCUsZAAAWCWYjCVjDCUwlAABYCUyFAAACCVOHCVBhCU2BAACsCU4JAAA8CVAXCU7VAAAGCU_TCU-fAAEKAAHOAACUAAHQCVFJCVEBAAAAAABqCVNXCVIVAAAGCVMBCVLpAAEWAAIOAABqAABOCVehCVVTCVSBAACsCVUJAAA8AAAMCVdXCVcVCVZBAACsCVbJAAA8AAAMAACUAAAsCViBCVhJAAAAAAA6AABqCVllAABYCWXFCWMHCV5TCVqVAACOCVyBCVtJAADcCVvhAADgCVxXAAAsAABOCV2JCV1hAAA8AACoCV4XAAAsAAHeCWDhCV8BAADgCV-JAAA8CWCXCWBVAAAEAACUAABuCWHJCWGBAADcAACoCWLXCWKfAAAmAAFoAABOCWShCWPBAADgCWRJAAA8AAAMCWWBCWVJAADcAADwAACoAACaAACmCZxlCX0FCWdDAAACCXdHCWyBCWhJAADcCWjhAABqCWxXCWmTAAAsCWsZCWpdAAA0CWrVAAAEAABGCWuVAAAECWwjAABYAAGUAABOCXGZCW7XCW2dAAA0CW4TAAAsCW6VAAAEAABGCW9jAABYCW_fAAHqCXFJCXETCXDhAABUAACsAAEKAAGOCXIjAABYCXQTCXLXAAAsCXPJCXOhAABUAACsAAGOCXWJCXVdCXUhAABUAACsAACmCXcXCXbfCXaVAAAEAAGUAAG0AAGOCXfjAABYCXvhCXmZCXjJAABUCXlBAABqAAAMCXufCXtXCXqBAABqCXsJAABUAAAMAADEAABkCXzBCXyJAADcAAA4AACsCYuHCYhDCYKBCX5JAAAACX7hAABSCX_dCX-fAAEyAAFoCYJXCYCVAAAGCYIfCYFZAABkCYHjAABYAACmAAFoAABOCYSdCYNfAAEyCYRhCYQJAABUAAFqAACyCYghCYVJAABUCYfXCYYVAAAGCYefCYbZAABkCYdjAABYAACmAAFqAABIAABWCYjjAABYCYtZCYoBCYndAAA0AABQCYsfCYrdAAA0AABQAACSAAAgCZwfCZVdCYyZAAA0CZETCY7hCY6DCY3BAABSCY5JAABUAAAMAAAgCY9jAABYCZDBCZCDCZBJAAAAAAAyAAAgAABeCZUXCZHjAABYCZTDCZOhCZLBAABSCZNJAABUAAAMCZSBCZRJAAAAAAAyAABeAAAgAAAsCZvXCZkhCZZjAABYCZjDCZiZCZdJAABUCZfTAABCCZhVAAA2AABGAACmAABQCZmjAABYCZuZCZtBCZsDCZrJAAAAAAFOAABQAABWAACmAABAAAAmCa9FCa8dCZ1ZAAA0Ca7fCaiTCaPHCZ6XAAAsCZ8DAAACCaGBCZ_JAADaCaBVAAAcCaFhCaEjAADgAACiAABOCaOJCaJVAAAcCaNhCaMjAAA8AACiAADoAAHgCaZJCaSBAADcCaUDAAACCaYhCaXjAAA8AACiAADoCabDAAACCahhCagjCafBAADgAAAMAACiAAFKCakDAAACCa6XCa5jCawBCapJAADcCarhAADgCavHCauVAAAEAACUAAFKCa4hCazJAAA8Ca3HCa2VAAAEAACUAAAMAADoAACiAABuAADMAABaCbdfCbcdCbFHCbCZAAA0CbEDAAEyAAAgCbbXCbIZAAA0CbUhCbTjCbMTAAGSCbSDCbPBAACsCbRJAAA8AAAMAAAgAACiCbaBCbZJCbYDAAAAAAAgAAA6AABqAACkAABaAADMCi0JCendCbibAABwCdMZCcTDCbmFAAE-CbwHCbpBAADSCbrfAABkCbvjCbuhAAByAACyAAF6CcAlCbzBAADSCb1hAABUCb_fCb6TCb5jAAEaAADWCb-XCb9jAAEaAADWAAAsAAAmCcITCcDBAADSCcHhCcGjAAByAAFaAABqCcSXCcRfCcMBAADSCcQhCcPjAAByAAFaAABqAAAmAAAsCcxjCcWlAAEaCcwHCchTCcaXAAGSCceBCcdfAADaAADMCcghAAByAAGECcvXCcoBCclhAAByCcnVAAAIAACUCcqhAAByCcuFCctVAAAEAACUAABqAABuAAAUCdLHCdKXCc_FCc2TAAAsCc4BAADcCc8lCc7hAABUAACsCc-VAAAEAACUCdJfCdCBAADaCdETAAGSCdIhCdHlAABUAACMAACsAACSAAF-AAAUCemfCeJHCdgTCdRXAAGSCdTBAADaCdflCdejCdXDAAEgCddFCdaVAAAcCdchAABUAAGEAAAgAAF-AAGYCeIXCdjBAADaCd5lCdyFCdnhAABUCdvjCdqDAACMCdsVAAAECdupAAE0AAGACdxVAAAEAAGUCd4DCd1jAAEgCd3hAABUAABeAAAgCeHjCeCDCeBVCd-hAADeCeAFAAAEAABqAACUCeGFCeFVAAAEAACUAAAgAACiAAGCCelFCeeXCeNBAADcCeXhCeQTAAGSCeSlAABUCeWjCeVDAAE8AAAUAACiCedjCeclCebDAACMAAAUAAFAAADWCeklCejDCeijAACMAAF-AAAUAAGYAAAeAADYChBbCgiZCfbDCesBAAEGCeuFAAAgCe-HCe7jCeylAACiCe4TCe1fAABkCe3hAACYAABqCe6hAACYAABqCe9fAABkAAF6CfMhCfBlAABUCfFTCfEjAACYAAFaCfLXCfKVCfJjAACYAAFaAACUAAAsCfUTCfTfCfQVAACKCfSXAAEKAAEAAAECCfaXCfZVCfYfAAE6AAECAAGmAAAsCgLjCgKHCfxFCfgBAADcCfoVCfjTAACOCflXAAAECfnlAACiAABuCfqlAACiCfwTCftXAAAsCfvhAACYAAGEAACUCfzhAACYCf_TCf2VAACOCf8XCf5BAAGGCf7lAACiAABqCf-lAACiAAHICgJXCgGVCgDBAAAICgFlAACiAABqCgIlAACiAACUAAGcAAAUCghHCggXCgVFCgQTAAAsCgSBAADcCgUfAAAmAAF6CgZTCgYfAAEKAAF6CgfVCgcBAAAICgefAAE6AAF6AAF8AAF-AAAUChAfCg_XCgmVAAE6CgoTAAEKCg2FCg1lCgsHAAAmCguBAADcCgwhAABUCg0DCgzjAACMAACmAAAUAACUCg-lCg9DCg8HCg7jAAHyAACmAAF2AACcAACUAADCAADYCizlCh6FChfTChUHChHXAAAsChTjChKBAADcChMDAACMChSZChPVAACOChRhAABUAAGEAADCAAF-CheDChXjAACMChdZChaBAADcChchAABUAADWAACmAAAUChvZChoDChjjAACMChnfChmVAAFQAABGAAF6ChuHChtXChsVAAAEAABGAAD8AAAUCh5XCh4jChzDAACMCh3HCh2VAAAEAABGAAAUAACmAADCCikHCiXDCiKZCiHBCiAjAAFyCiGXCiDTAAGGCiFVAAAIAABGAAF-CiJhAABUAABWCiWjCiNBAAFyCiRTCiQhAABUAABWCiVXCiUhAABUAABWAADCAACmCijXCiiZCifBCicTAAGGCieVAAAIAABGCihhAABUAABWAAAgAAGICiyDCixfCiwXCivZCisBCirjAAFyAAFYCiuhAABUAABWAAAeAABAAAAiAAAUAABaCoShCmTBCk2jCjblCjUHCjJZCi8bAACiCi-dAAEaCjAFAABqCjCDAACsCjIXCjFTAAIACjHVAAGQAABGAAGICjPbCjMdAABwCjOfAAIeAADYCjRFAABqCjTDAACsAAAgCjYZCjXDAACsAAAUCjaDAACsAAAUCkVbCkIHCjvZCjmXCjhTAAHYCjjdAABwCjlVAAHWAACUCjofAAGKCjqDAACsCjuTCjtFAABeAAHIAABuCj5TCjydAABwCj4fCj1VAACKCj3XAAEKAADCAADYCj7DAACsCkDFCj-dAABwCkCXCkBVAAAEAACUAABuCkHXCkGdAABwAACaAABuCkMTCkLDAACsAAAUCkQFCkPDAACsAAAUCkUXCkTDAACsAAAUAAAsCk1dCkqHCkbZCkafAACEAADMCkfTCkeXAAGSAAGYCkpXCkofCkjDAACsCknVCkmFAAAEAAAgAACUAADMAABuCkuFCktDAACsAAAUCk0XCkzfCkyDAACsAAAUAAAmAACkAABaClilClLHClKfCk7bAAIeClJXCk-FAABqClATAAIAClGZClDDAABkClFVAAGQAAF8ClIVAAGQAAGUAAF-AAF6ClhDClUZClPFAABqClRbAADoClTdAAFWAAFYClgfClfdClYbAABwClcTClbFAABqAAAeCleFAABqAAAeAACmAADYAAAUCl4bCl3XCl2fClnTAAEKCltHClqFAAAmClsVAAE6AACUCl1FCl0DClxZAAAgClzdAABwAACmAAAUAAFaAAF6AAF-CmSXCmRfCmQdCmHHCl-TAAGSCmGZCmBDAABkCmFFCmEVAAAEAACUAACMAACiCmPFCmKTAAGSCmOZCmNDAAE-AAAUAACiAAFaAABaAADMAAF-CnbXCm-fCmnbCmmHCmZFAAAmCmbdAABwCmlDCmeZAABkCmkjCmhTAAEKCmjlAAHyAAGwAACmAAAAAAAMCm3FCm2HCmrTAAAsCm1DCmuZAABkCmwVAAAECm0lCmzjAACMAAGUAACUAAAAAAAMCm9ZCm8HCm7DAABkAAAAAAAMAAGWCnaZCnLbCnKDCnDdAABwCnFFAAAgCnJlCnIjAACiAAF6AAHOAAAACnZFCnYDCnPdAAE-CnXlCnWHCnTTAAAsCnVVAAAEAABGAAAMAABaAAAAAAFqAADYCn5FCnqZCnpDCngbAAAgCnklCnjjAACMAAF-CnoTCnndAAE-AABaAABuAAAACn4HCnvbCnufAAAmAADYCn3TCn2jCn1lCn0DAACMAAAAAAGYAAF-AAGCAAAMCoDbCoClCoBjCn-ZAACiCoAdAABwAADCAAF-AAHQCoRZCoQlCoPHCoODCoNTCoMjCoLdAAEaAABIAAF-AAD2AAAAAAAMAAHQAAGWCqAXCp_fCpUHCo1FCoYbAAAmCooZCobDAABkCodTAAAsCollCokjCohdAAEaCojVAAAEAABGAAA8ConVAAAEAACUCo0dCorTAAAsCozlCoyjCovDAACMCoxpAAE0AAIOAAA8AAFCAACqCpHdCo4bAABwCpADCo7ZAABkCo_jCo-lAAEgAAFCAAA8CpGlCpFjCpEZAAEaAAAgAAA8AACuCpTZCpQbCpLDAABkCpPjCpOlAACiAACuAAA8CpSDAABkAACwAACqCp-DCplbCpYdAABwCpkZCpbFAAAgCpjlCpeTAAEKCpiBCphjAACiAAA8AAAMAAA6AACqCp1FCpuZCppdAAE-CptlCpsjAACMAAA8AABaCp0dCpzjCpylAACMAAFCAAA8AACqCp9dCp8lCp7ZCp6jAAEaAAA8AAAeAAA6AAFOAAAUAAFoAABOCzTbCxAlCvlHCriFCqldCqIfAAAiCqKXAABACqYjCqRhCqOZAACiCqQLAAEiAADYCqXJCqUZAACiCqWLAAEiAADYAABOCqkLCqdJCqcZAAA0AAG0CqjhCqgDAACICqiBAABqAAGOAABOAAF6CrJZCqofAAAmCq0hCqrBAABqCqtjAACiCqvDAAAgCqzJCqyLAAFCAAF6AAISCrIJCq3jAACiCrBTCq6XAAAsCrALCq9BAAGWCq_DAAAgAACsAAF6CrHLCrEBAAGWCrGDAAAgAACsAAF6AAFoCrLfAAAmCrhjCrgLCrZJCrQBAAD-CrSDAACMCrWTCrVhAAA8AACoCrYhAAA8AACoCrfhCrcBAABqCreDAACMAAHoAAFoAADYAACmCuQXCsddCr8DCr3fCrojAADiCrqLAAEwCrwBCrthAADmCrvJAADaAAA8CryTAAD8Cr2hCr1JAADAAADcAADgCr5LAAEwCr7jAADiAAF6CsSBCr_hAAFSCsLJCsKLCsDZAAA0CsFjAAEiCsHTAAD8CsJVAAAIAAF8AAACCsRjCsOTAAD8CsQLAAEiAAACAAE8CscJCsbLCsWhAADACsYTAAD8CsajAAEiAACsAAACAADcCtTZCs0fCshDAABkCsrBCskhAAIeCsoJCsnLAAH-AAACCsqjAACiAAE8CszLCsujAACiCsyhCsxJAAFCAADcAACsAAACCtGhCs_BCs4DAADoCs-LCs7TAAIACs9VAAIiAACCAAACCtFJCtCLAAFCCtEjAACiAAF6AADcCtSJCtRBCtOLCtLTAAH8CtNVAAAIAACCCtQjAACiAAF6AAHSAAFoCtthCtsjCtfBCtYDAACsCteLCtbTAAIACtdVAAH6AACcAAACCtnDCtkLCtjJAAA8AADcCtmfAAHyAADYCtrLCtqJAAA8AADcAAACAACmCuHJCt-LCt9jCt4BCtzDAAAACt1TAAICCt3VAAAIAACcCt8fCt7DAAHyAACoAAHSAACmCuGfCuFBCuEDCuDjAAHyAACmAAACAAGyAADYCuPLCuODCuNfCuMjAAHyAACmAAFoAAIEAACqCu6jCuTZAACiCundCucfCuXDAADkCubTCuaLAAEiAAACAAAQCumTCuhhCugLAAEiAADYCulJCukLAAEiAADYAABOAAAQCu5DCu4LCuvhCusBAACsCuuJAAA8AADcCu3JCu2TCuzfAAHyCu1BAAAAAAHSAAAQAABOAADCAAFECvkLCvXJCvMZCu_hAAFCCvFBCvCfAAH-CvEDAAAAAAIgCvLTCvKDCvJfAABkAAHSAACsAAAQCvWdCvVfCvQBAADaCvUTCvTDAAEyAAIgAAAQAAG0AACmCvjhCviBCvbfAAIeCvhZCvgTCvfDAADoAAIgAAAQAAG0AADcAABOAAF-Cw_FCwCDCvpZAAAgCvrjAACMCvvLCvudAACIAACmCwBfCwAXCv_dCv0TAAD8Cv6hCv3BAABqCv5JAADAAAAMCv-JCv9BAADUAADWAAA8AACmAAF-AADYCwajCwZLCwOJCwHdAAEiCwJZAACiCwLBAAD-CwNhAAA8AACoCwShCwRBAABqAAAMCwYfCwVdAAEiCwXZAACiAADwAAFoAAAUCwwhCwvfCwuXCwldCwgTAAD8CwiJAADACwkBAABqAAAMCwtLCwsZCwpJAAFCCwrBAABqAAAMAACmAAAUAADEAABmCw-JCw9BCw8fCw7XCw2dAADUCw6LCw5ZAAGWAACmAAAUAADEAABmAACsAAA4AAAYCzSXCyFHCyEfCxFFAAAmCxjDCxIZAABkCxQLCxLdAAEwCxNVAAAGCxPTAAEKAACUCxidCxTTAAD8CxbJCxWBAADaCxahCxZjAADeAABYAABqCxhhCxgBCxfjAACsAABYAADcAABUAAA-Cx5BCx4LCxtZCxoJAAH-CxshCxrjAAGKAACMAABUCxvTAAEKCx3VCxyJAAAICx2hCx1jAAH6AACMAABUAACUAAACCyDhCyCLCx9TAAEKCyBjCyAJAAA8AADcAACMAAACAABqAAIQCzRfCzQFCyxDCyKTAAEKCyMZAAAgCygdCyXJCyQBAADUCyWhCyTLAACICyVjAAC-AABYAACgCyfhCyeBCybLAACICydjAACsAABYAAAMAABUCywLCypJCyojCylBAAAACynhAAA8AACgAACmCyvhCyujCytBAACsAAAMAACmAABUAAA-CzPjCzOLCzDhCy8dCy3TAAD8Cy5JAAA8Cy7BAAEkAAAMCzCZCy_BAABeCzBJAAA8AAAMAAEmCzNJCzMBCzHTAAEKCzJZAAGWCzLdAADUAAEmAACgAABUAAAUAAEeAAAYAAIQAAFuC3RdC3QfC1hHC0WZCzZDAABkCzbLAAA0C0BXC0AFCztBCzkhCzhjAACACzjlAABqAABYCzmJAADaCzoTAAAsCzslCzrjAAHCAAA8AABUCz3lCzwTAAAsCz2JCzzhAAHUCz1jAAHCAACsAAAACz_JCz6TAAAsCz-hCz9jAAByAABYAABSAAAAAAACC0VFC0UlC0JBC0GhAABqC0IJAADaAABOC0TJC0STC0RjC0OVAAAcC0QhAAByAAGEAAF-AAAQAAAAAAFuAAACC1AXC0_LC0aDAAEwC0-FC0tBC0eJAADaC0gTAAAsC0ohC0jlAABqC0nVC0mjAAH6AACiAACUC0slC0rpAAE0AAIOAABUC0vTAAAsC03hC02JC0zlAAHUC01jAAA8AACiAAEGC09JC08lC07pAAE0AAIMAADoAAEGAAAgAAAWC1gLC1TJC1EDAAEyC1SjC1RTC1QFC1JBAADaC1LhAAA8C1PlC1OpAAE0AAIMAADoAAAgAAAQAAIKC1fTC1WDAAEyC1eBC1dhC1cFC1blAABqAAFuAAAgAABOAAEGAAAQAAAWC23XC2SZC2RFC2ODC17JC1oBAADSC1yhC1rlAAC8C1tLAAA0C1vTAACeC1xjAAByAABYC10TAACeC16lC13LAAA0C15jAACMAADWAACgC19TAACeC2JhC2ClC2BBAABqAAAMC2ELAAA0C2IBC2HjAACsAABYAAAMC2NlC2MpAADQAAIOAABUC2QLAAA0AAAUAAAYC22DC21FC2mhC2djC2YBAACsC2cLC2bJAAA8AAAMAAAWC2llC2gBAABqC2kLC2jJAACuAAAMAAAWAACiC2wJC2rBC2qLAAAAAAAWC2vjC2ulAACMAACgAAB8C20jC2zlAACMAABUAACYAAAYAAGqC3PlC3OFC3JZC3GDC3BJC2-BAADSC3AhAAC8AAEAC3FhC3EBAABqAAAMAABOC3ILAAA0AAAUC3NDC3MjAACMAAIKAAGqAAAYAAFuAACWC5hXC5gfC4nZC36HC3XDAABkC3pFC3olC3bTAAAsC3lBC3ehAABqC3kJC3hLAAH-C3jVAAAIAABGAAEEC3npAAE0AAB6AABaC3zhC3yjC3tBAAGKC3xLC3wJAAA8AADcAAACAABQC35JC34BC33LAAH-AAACAABWAAEEC4mFC4llC4SDC4HhC4ABAABqC4GJC4DLAACuC4FjAACMAAEoAAAMC4RJC4QBC4LLAAAAC4NTAAC6C4PVAADGAABGAAEIAAEEC4chC4bLC4ajC4XJAAA8C4ZBAABqAAAMAAIUAAAUC4kBC4jJC4iLC4hjAAD-AAIUAAAUAAEEAAEIAABaAAAYC5fLC5GDC43hC42jC4xHC4uJAAA8C4wpAAEWAAB6C41lC40FAACMAAAYAABaAACmC5FJC46BAAAAC5EHC5DFC4-TAAAsC5ClC5BjAACMAACmAABaAABWAAEIAAEEC5eHC5dFC5clC5TBC5MTAAAsC5OhAABqC5SJC5RVAAAIAABGAAEEC5VTAAAsC5bJC5ahC5ZjAAA8AACmAACoAAEGAABaAAAgAAGqAAAWAAAaAABcDE2XDE1fDAYHC8tbC5oFAAAmC7slC6pdC6ABC5thAADmC5_JC5wTAAD8C52DC5zjAADiC51LAAAAAABoC58LC55ZAAEUC57pAAIcAAAwC5-NAAD0AAACAABgC6ODC6DjAADiC6FTAAD8C6JhC6IpAAIcAAAwC6NNC6MLAAFgAABoAAHMC6QTAAD8C6ghC6ZJC6WLC6VpAAIcAAAwC6YNAABUAAACC6fjC6eNC6dLAABYAAAAAADcAADIC6oJC6njC6mNC6lLAABYAAC0AAHMAACsAABgC7JZC66hC6tBAAIeC6vDAABkC61JC6yLAAFCC60NAABUAAACC65LC64NAAAWAADcAAAAC68DAABkC7IJC7FLC7ATAAEKC7CBAAH-C7ENAAAWAAHMC7HjAACiAABoAABgC7XhC7WpC7NBAAIeC7RDC7QjAAEWAACmC7VJC7UNAABUAAE-AADSAAAuC7rJC7qLC7dDC7cjAAHyAACmC7fTAAEKC7pVC7oBC7npC7mNC7ljAABYAACmAAE-AAAuAACoAACcAAA0AABgC8KDC7vZAABkC8FdC7yTAAD8C8ENC77BC76pC73LAAFgC75jAAEWAABoAAAwC8DJC8CpC7_LAAFgC8BjAAEWAABoAAAwAADOAABsC8JpC8IjAAEWAACmAAAuC8iBC8hLC8OTAAEKC8WZC8RJAAH-C8VhC8UjAAGKAACMAABgC8gdC8fNC8ejC8bhAAHkC8dJAAD0AABgAACMAABsAACaAAB4C8sJC8rLC8mTAAEKC8qhC8pjAAA8AACMAABqAAB4AADOC_tdC-WZC8xDAABkC9bBC9GhC81jAACAC9FLC84JAAEUC9AFC87NAAHiC89TAAAsC8_lAABqAABsC9ElC9DpAAIkAAAwAACMAABoC9aJC9JLAAEUC9TFC9MTAAAsC9ONAADcC9SlC9RpAAE0AAAwAABsC9ZNC9YjC9XlAAEcAAB4AABoAAACAABgC9zFC9mLC9fNAAHiC9hTAAAsC9llC9kpAAE0AAAwAABsC9yjC9pTAAAsC9rlAAHCC9xhC9wNC9vJAAHEAAAAAABsAAC0AABoC-LJC-ChC99LC96lC95pAAIaAAAwC98pAAIaAAAwC-BlC-ANAABUAAACAAB4C-KLC-JlC-INC-HjAABYAACsAAHMAABqAAC0C-VhC-UlC-TLC-SNC-RjAABYAADIAADcAAAAAADOAABgC-wFC-blC-apAAE0AAAwC-vNC-eTAAAsC-uLC-tjC-iDAAACC-ohC-lBAADgC-nJAAA8AAHaC-sJC-rBAADcAADoAABgAACiAAFGAABsC_MBC-3jC-2DC-1pAAEWAAAwAAAgC_LlC_KNC-_hC-8TAAIAC--pAAIkAAAwC_JJC_CTAAGGC_IVC_HDC_GLAAAAAABoAAAgAAGUAABgAAIIAACiC_khC_dJC_YLC_RjAAA8C_XlC_WDC_VpAAEuAAAwAAAgAACiC_clC_bNAABUAAAWAAFGC_jjC_iDC_hpAAEWAAAwAAAgAAFsC_sJC_rDC_qjC_ppAAEWAAAwAABeAAAgAABgDALZDAKpC_zFC_ylAAE0AABaC_9BC_2DAABkC_8LC_5hAAIkC_7JAAH-AABgAACIC__DAABkDAJJDAILDAHhDAGlDAFNAABUAABwAABaAABWAACIAADUAAAuDAXlDAQFDAPpAAE0AAAuDAWNDAVLDAUjAABYAACmAAA0AABwAABaDDmdDCplDBshDBRDDA2FDAlZDAgTAACeDAiBAABqDAkpAADQAAAwDAnjAACMDAxbDAqTAAD8DAwLDAtBAABqDAvJAACuAAAMAABoDA1NDA0LAAACAABoAAIIDBCbDA5TAAD8DBBNDA8JAABUDBABDA_pAAIcAAAwAAAMAAAYDBQNDBJLDBGJAABUDBIBAABSAAAMDBLJAABUDBPBDBOjAACsAABoAAAMAAAYDBrjDBgbDBVTAAD8DBfLDBYJAAA8DBaNAABYDBeFDBdBAABqAAAMAAAYAAAUDBqLDBjNAABYDBlJAAA8DBpFDBoBAABqAAAMAAAYAAAUAAGkDCoBDCnJDCSDDCDFDB4ZDBzTAACeDB1LAAAADB3jAACMAABoDB6jAACMDCAbDB9TAAD8DB_LAAAAAABoDCCNAADcAAIIDCLbDCGTAAD8DCKNDCJpAAIcAAAwAAAYDCRNDCOLAAAADCQjAAFyAABoAAAYDCebDCVTAAD8DCdjDCcLDCZNAABYDCbFAAD-AAAYAAAUAAGkDCmjDClLDCiNAABYDCkFAAD-AAAYAAAUAAGkAABgAAE4DDlFDDGDDC1TDCuZAACeDCwbAAD8DC0NDCzLAAACAAFGAABsDDFNDC4LAAACDDAhDC_jDC8BAACsDC-JAAE8AAAMAABoDDEBDDDJAADcAABgAAE4AABsDDkjDDdhDDUbDDLTAAD8DDTLDDSNDDPJAAA8DDRBAADgAAAMAABsAAAUDDcLDDbNDDYJAAA8DDaBAADgAAAMAABsAAAUDDjBDDiJDDhNAADcAABsAABgAAE4AAGkAAE2DEcbDEFZDD8FDDrDAAAgDD7jDD0hDDzLDDwNAAAWDDylAACiAABsAAAUDD6BDD5JDD4LAAGWAAAUAABgAAE4AAGkDEElDEDNDEALAAAWDECjAACiAABoAAAYAAE2DEbDDEaLDEVlDEQhDEPjDEMNAABYDEOFAACMAAAYAACmDEUBDETJAAAAAABgAAE4DEZFDEYNAAACAABsAAE2AAA0AADsDE0FDEzNDEylDEnDDEiLAAACDEmpDEljAACMAABoAAAuDEthDEsLDErjAABYAAGkAAAUDExJDEwBAADcAAE4AABgAABaAABwAADyAAAkAAFi"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0946
