module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2751

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1216, 1984, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 129, 130, 132, 144, 258, 260, 296, 304, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 272, 288, 528, 544, 1040, 1056], [130], [258], [68], [260], [129], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3276, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3225, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨864, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨4012, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3488, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1290, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨13056, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨1642, ⟨[(1,6), (3,6), (1,7), (2,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨13834, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨12384, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1548, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨1337, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨13580, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21760, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨22688, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196656, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3776, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218704, ⟨[(0,7), (2,7), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨27136, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨20490, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219728, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨18956, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨22112, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨23136, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨2752, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217097, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨22784, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨415232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨218629, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨786444, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨54208, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3242, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41996, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨591152, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨57536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49356, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨250000, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065164, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073344, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42246, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨24588, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨208976, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨217180, ⟨[(2,6), (3,6), (0,7), (2,7), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨233616, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327760, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1573068, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨526860, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨25862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526937, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨561162, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨34208, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573017, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1769626, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42496, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨42336, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787808, ⟨[(1,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨23046, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨1388, ⟨[(2,6), (3,6), (1,7), (2,7), (1,8), (3,8)], [68]⟩⟩,
  .edge ⟨19033, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨591107, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨49305, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24665, ⟨[(0,6), (3,6), (0,7), (2,7), (2,9), (3,9)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23123, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨589833, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨53395, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12371, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨197897, ⟨[(0,6), (3,6), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨394508, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨656640, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨350723, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨381123, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨393984, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨53446, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨435456, ⟨[(3,5), (4,5), (1,8), (3,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨381078, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393312, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1069254, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180928, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨20537, ⟨[(0,6), (3,6), (0,7), (1,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨327734, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨53408, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396736, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨350768, ⟨[(3,5), (4,5), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨20588, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨3526, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨851, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨3475, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42323, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨591440, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨592016, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630864, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (4,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨591190, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨589916, ⟨[(2,6), (3,6), (0,7), (2,7), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨327779, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨200080, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42073, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨1625, ⟨[(0,6), (3,6), (0,7), (2,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨197456, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238928, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (3,8), (2,9), (4,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨435210, ⟨[(3,5), (4,5), (1,6), (3,6), (2,9), (4,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨394762, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨396490, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37898, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨199834, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238682, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (2,7), (2,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨614480, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨196694, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨198234, ⟨[(1,6), (3,6), (0,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨221274, ⟨[(1,6), (3,6), (0,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨526506, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573034, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115728, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34496, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138768, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨197980, ⟨[(2,6), (3,6), (0,7), (2,7), (1,8), (3,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨230800, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222544, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨419072, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2464, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨569516, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨538892, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨1585324, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312256, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨37024, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨656979, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨1312083, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨787795, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,10), (3,10)], [65]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1573804, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26816, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788672, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨417802, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨680019, ⟨[(0,6), (1,6), (0,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨657555, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696403, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,9), (4,9), (1,10), (3,10)], [65]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393299, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨436480, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨591365, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨655370, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨25939, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨413708, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1065900, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21260, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328496, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨680032, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨821, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨1770396, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656992, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨38144, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨198249, ⟨[(0,6), (3,6), (1,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨24682, ⟨[(1,6), (3,6), (1,7), (2,7), (2,9), (3,9)], [66]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨615171, ⟨[(0,6), (1,6), (1,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨37945, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨328451, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨25354, ⟨[(1,6), (3,6), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨352265, ⟨[(0,6), (3,6), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨12341, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨329225, ⟨[(0,6), (3,6), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨526649, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1835200, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57493, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26933, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,8), (4,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨254117, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223493, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨798730, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨589882, ⟨[(1,6), (3,6), (0,7), (1,7), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨786538, ⟨[(1,6), (3,6), (1,7), (2,7), (2,10), (3,10)], [66]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329274, ⟨[(1,6), (3,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨18698, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨49322, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346428, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨376988, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18745, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨329020, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨3733, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1312096, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (3,8), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1781916, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115395, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨331203, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16032, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨377033, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1313030, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨13881, ⟨[(0,6), (3,6), (0,7), (1,7), (2,8), (3,8), (1,9), (2,9)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨539193, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨787718, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨788742, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨819392, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411916, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨442570, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38406, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨610352, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22069, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨353539, ⟨[(0,6), (1,6), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨37996, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,9), (4,9)], [68]⟩⟩,
  .edge ⟨58259, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385168, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354448, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787210, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786521, ⟨[(0,6), (3,6), (0,7), (2,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨330953, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨3750, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57510, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38453, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨34453, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39168, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656949, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨656902, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨341257, ⟨[(0,6), (3,6), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨13657, ⟨[(0,6), (3,6), (0,7), (2,7), (1,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1347590, ⟨[(1,6), (2,6), (1,9), (4,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨25401, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨1331206, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨22726, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨823302, ⟨[(3,5), (4,5), (1,6), (2,6), (1,9), (4,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨788646, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819366, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787765, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨806965, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨340016, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679989, ⟨[(0,6), (2,6), (0,7), (1,7), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨25909, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨442540, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨432640, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨199849, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573834, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨450720, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396460, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨381840, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18796, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨353584, ⟨[(0,7), (1,7), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨365628, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (1,7), (1,9), (4,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨330908, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨254864, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348220, ⟨[(2,6), (3,6), (0,7), (1,7), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨25952, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787257, ⟨[(0,6), (3,6), (0,7), (1,7), (1,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨590652, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨807680, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨800000, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨603397, ⟨[(0,6), (2,6), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨798777, ⟨[(0,6), (3,6), (0,7), (1,7), (1,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨603472, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨26790, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨21337, ⟨[(0,6), (3,6), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨348937, ⟨[(0,6), (3,6), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨807008, ⟨[(1,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨656140, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨526700, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [68]⟩⟩,
  .edge ⟨22675, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨331408, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22022, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨16019, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨343440, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨349699, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨22099, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨15808, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585354, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨667660, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨26886, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨431116, ⟨[(3,5), (4,5), (2,6), (3,6), (1,9), (4,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨427680, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨349744, ⟨[(0,7), (1,7), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨393269, ⟨[(0,6), (2,6), (0,7), (1,7), (1,10), (2,10)], [65]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396960, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨806995, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨591414, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨538969, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (1,8), (4,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1704896, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BZEVAeZRADYTABJlAAGjAACmAA4ZAAJdAAAgAALbAAAQAAbNAAOLAAAIAAUDAARFAAAiAATHAAAOAABaAAWnAACCAAaHAAZFAAAYAAIQAAE2AAjFAAeDAAAiAAgHAAAYAAinAACCAAE2AA3HAAmDAAAOAA2LAAzJAAuPAArBAAAcAAthAAFAAACcAAwBAAAcAAyhAAFAAACcAA1nAACCAAIQAAACAABaAA6nAACCABIdAA9bAAAaABDHABAFAAAYABCDAAAOAACkABHDABGFAAAiAAIwAAE2AABAACHbABUFABNdAAAaABPZAAAQABRHAAAYABTDAAAiAAAuAB2NABXdAAAaABZZAAAQABvDABcLAAAIABojABjJABghAADeABiBAADGAAC2ABlnAACeABnHAAAOAABEABqfAAB6ABuPABtHAAAOAAE6AAC8ABxfAAB6AB1nAB0jAACeAACwAAHQAB4ZAAAQAB6dAAAaACCDAB9HAAAOACBnACAjAACeAAE6AABEACGnACFjAACeAACwAAHQACvNACaFACLHAAAYACNDAAAiACVZACQdAAAgACUnACTjAACeAAEoAABoACZnACYjAACeAADsAAFqACmZACddAAAgAClnACgjAACeACkHACjDAAAOAACwAABaAABoACuDACtjACqHAAAOACsnAACeAABEAADsAACkADFdACyZAAAgAC8FAC3nAC2jAACeAADsAC5HAAAYAC7DAAAiAAFqADEDADDjADAnAACeADCHAAAOAABEAADsAACkADXnADOFADJHAAAYADLjAACeADNDAAAiAAEoADSDADRHAAAOAABaADWZADVjAACeAACwAACkAABoALMZADbdAAAgAHdbADefAAFKAEuHADhFAAAeAEHlAD2NADlnAAIGADnLAAAWADpjAADsADvBADsJAAHGADuhAAHEAAAmADxDAAAOAD1JAD0hAABkAACcAAAAAD4DAAAOAD6jAADsAEGLAEBJAD-BAAAcAEAhAAHcAACcAEFBAEEhAAHEAAD0AABgAAACAEJDAAAOAEZNAEYjAENLAAAWAETJAEQhAABcAESBAAHGAAC2AEXhAEWBAACYAAAAAAC6AACwAEtjAEsLAEpPAEkJAEfXAAAMAEhhAAAmAEjBAAAcAAC2AEoBAEnhAACYAABkAABgAErnAACeAAGWAAACAACwAF2nAExlAAIGAFVNAFEFAE1DAACkAE3LAAAWAE5jAACeAE_JAE8hAAIMAE-BAABgAACcAFDBAFChAAIIAAAmAAAAAFGjAACeAFILAAAWAFUDAFPJAFMBAACWAFOhAAIMAAC2AFTBAFShAACKAAAmAAI-AACwAFtFAFYjAACeAFaDAACkAFsLAFrPAFkJAFfXAAAMAFhBAAFaAFjhAABMAACcAFqBAFnXAAAMAFphAAIIAABkAAEwAAGaAACuAF1PAFwjAACeAF0LAFzXAAAMAAAyAACuAABQAGiNAF5LAAAWAGPDAF8FAACkAGOlAGNXAGGBAGBJAACWAGDhAAG0AGFjAADsAAAmAGIPAAIsAGMJAGLhAABkAACSAACMAAAyAABEAGhPAGgjAGTXAAIsAGfFAGahAGXBAAEYAGZJAABcAAAAAGeBAGdJAABgAAFsAACSAAAyAAE2AAF0AHOPAG7FAGmDAACkAG6jAG3LAGuJAGrhAAAmAGtBAAFaAACSAGwXAAAMAG2BAGzhAAEYAG1lAADsAABkAABwAG5lAADsAAFuAAE2AHNXAHMlAG_LAAAMAHLDAHGhAHDBAAG0AHFJAAImAABgAHKJAHJBAADIAACSAADUAAACAABEAAAyAHcFAHblAHSDAACkAHWBAHVjAADsAAE2AHaJAHZjAADsAAE2AACMAAGWAABQAHffAAFKALLXAJUPAIdnAIAHAHlLAAAMAHnDAAAOAHpjAACeAH1lAHsNAAEkAHyJAHvBAAAGAHxFAABEAAACAH0FAABEAAACAH7JAH4BAAAGAH6hAADOAACcAH_NAH-FAAAEAACwAACuAIKlAIDNAAEkAIJFAIGDAAGSAIILAAAMAAFOAABaAIMjAACeAIOLAAAMAIcDAIXhAISBAACKAIWFAIVNAADEAACuAABaAIbJAIaBAADIAAFYAAAmAAEoAJTlAIgLAAAMAIyNAIjjAAC-AItDAImFAADEAIqBAIpHAAAOAABaAIsHAAAOAABaAIxFAIwHAAAEAAE2AAIQAJCJAI7DAI6jAI3HAAAOAI5FAACwAABaAAFCAJBjAJAHAI_FAACaAAACAAFOAAFCAJShAJLDAJKjAJHBAACcAJJFAACwAABgAAFCAJRjAJQBAJPFAAC2AAACAAAAAAFCAADQAABoAKglAKfNAKCFAJrDAJanAAGSAJcLAAACAJejAACwAJkBAJhJAABgAJjhAAC2AAAmAJmHAAAOAJqJAJphAABkAACSAACMAJzLAJuHAACGAJwjAACuAJynAACAAAE2AKBHAJ2jAACaAJ8BAJ5JAABgAJ7hAAC2AAAmAKAJAJ_hAABkAACcAAAAAAF0AKWLAKFnAACAAKPBAKMDAKJJAAAAAKLHAAAOAABaAKOjAACuAAIQAKVHAKSjAACuAKUDAAAOAAIQAABaAKeDAKbBAKaHAAAOAABaAKdHAAAOAABaAAG4AABOALKnAK5HAKkjAACeAK4LAKvJAKoBAAAcAKuNAKrFAACGAKtDAAAOAACwAABOAK3NAKyFAACGAK2BAK1DAAAOAACwAAFiAABOAAHsALJNAK8jAACeALIFALHDALCJALBLAAACAAHsALGhALFBAACKAACMAAGqAAEoAABaAABOAABoAAAsAXEdAQtbAMwlALRjAAEKALTnAABoAMDHALWDAAAOALuLALZNAAH-ALfJALcBAAAcALehAAH0AACcALhFAABaALpPALoBALlXAAAMALnfAAB0AAI2AABgALthALsBAAFYAABgAAD0ALwFAABaAMCNAL3JAL0BAACOAL2hAABkAACcAL9PAL8BAL7hAAFYAAAmAAAAAMBhAMABAAFYAAAAAAAmAAACAMvDAMGFAABuAMcNAMJLAAH-AMXhAMMJAABkAMQPAMPXAAEiAABsAMSBAAGkAMWfAMVpAABqAAB2AAEWAMbJAMaBAAE4AACSAAAmAMqJAMnPAMmXAMhLAAAMAMjhAAGsAMlBAADIAACSAABsAMppAABqAABmAMuhAMtBAAGkAABgAADUAAE2AOeNANrFAM0DAABuAM2HAABaAM4LAAH-ANUnANHJAM8hAADyANCPAM_jAACeANBBAABgAACcANEjAACeANGBAABgAACcANJjAACeANPPANOBANNhAAHeAAAmAAAAANThANSBAAHeAAAAAAAmANgPANfjANcJANZhAAEIANbBAABgAACSANefAABOAAByAAE2ANqjANnJANkhAAEIANmBAABgAACSANppAAC0AAD8AAE2ANtLAAH-AOHDAN0jANxHAAAOANznAACeAABEAN-JAN3BAAE4AN9hAN6nAADyAN8HAAAOAABEAAC2AOGhAOBHAAAOAOFnAOEBAACKAAI-AABEAAAmAOdjAOKnAACeAOOPAONfAABOAAHSAOcfAObHAOWJAOThAADgAOVBAACOAAC2AOahAOZBAACYAAAAAAC6AABEAAEWAACwAPwFAOhDAABuAPLjAOknAACeAOmHAABaAO2PAO1LAOuJAOrXAAAMAOtfAAB0AAByAOwXAAAMAO0BAOzfAAB0AAByAABwAAFuAPKLAPBJAPAXAO7BAAFkAO_fAO-hAAAmAACSAAByAAA4APJXAPIBAPHfAPGhAAFoAABkAAByAAGwAAA4AAFuAPvLAPgPAPVBAPQJAAHiAPSfAAB0APUXAAAMAAHmAPXHAABaAPfnAPaXAAAMAPeJAPdfAAB0AAHmAAEwAAE2APsnAPnBAPkJAAHiAPmhAAHeAABkAPrJAPqhAABMAACcAAEwAPuHAABaAAE2AACuAQEDAPzHAAAOAQDnAP2jAACeAQCLAP9hAP6BAACKAP8JAABMAABgAQBJAQABAAAAAAC2AABkAACuAABEAQInAQHjAACeAACwAQsLAQrHAQWPAQVjAQSJAQPBAAAcAQRfAAB0AAHSAQUfAAB0AAHSAACwAQqjAQhJAQaBAAAcAQgfAQfXAQehAAAmAAC2AAA4AAGWAQpXAQofAQnBAQmhAACYAABkAABgAAGWAAA4AACwAABEAAACATpDAQwHAAAOARenARblARKNAQ1LAACAAQ3FAAGSAQ_BAQ6JAAEeAQ8hAACKAQ-jAACeAAAmARBjAACeARJJARGPARFhAABkAAEYARIhAABkAAEYAAFaARMFAAGSARaLARPjAACeARVhARSBAACKARUJAABMAABgARZJARYBAAAAAAEYAABcAAAWARdjAACeAADsATClASdFAR8NARjLAAACARljAACwARrBARoJAABgARqhAAC2AAAmAR7hAR2XARvPAADEAR1fARyJAABkAR0pAAGMAAB2AAEWAR6fAR5JAABkAAGQAAIWAACSAR-jAACwAScLASPXASCPAAAMASKhASFBAAC2ASHJAAC6ASJpAAGMAAB2ASOJASNBAAAAAACSAABcASbfASWhASTBAAC2ASVJAAC6AABwASaJASZBAAAAAACSAABcAAIWAAAWATBjASwLAShNAACuASvXASkPAAAMASqBASnhAACcASpJAAAAAADUASuJASthAAAmAACSAABgAABsATANAS5BAS2PAS1XAAC-AABsAS4pAAC0AAESAS_XAS8PAAC-AS-pAAC0AAESAABsAAAWAAIwATojATZLATKPATHXAAAMATJfAAB0AAB-ATONATNFAAACAABEATUJATTXATSpAAC0AAFgAAA4ATYBATXhAACcAABkAAGwATnNATmFAThJATehAAD0ATgBAABgAACSATlBATkhAACcAAHcAAIKAABEAAAWAADsAVbjAUiLAUHlATuNAACuAUGFATxHAACaATznAACeAT5PAT2XAAAMAT4fAAB0AAByAUBBAT8JAAI-AUAXAT_pAAC0AAIuAAA4AUFJAUEhAAAmAACSAACWAACkAUJnAACeAUhHAUOPAUNfAAB0AAB-AUSNAURFAACGAACkAUgfAUbBAUWJAAAcAUaXAUZhAACYAABkAAA4AUfJAUehAAAmAAG0AACWAAB-AAFqAUknAACeAU8HAU7FAU6NAUplAACaAU5fAUyJAUtPAABQAUvBAABgAUxhAAEEAAG0AU0PAABQAU4hAU3BAACYAAAAAAHcAAB-AAAWAACkAValAVZFAVOJAVNNAVGPAVDhAABkAVFBAABgAACSAVMfAVJBAABgAVLhAABkAACSAAByAAAWAVYBAVTPAVShAAC2AAFsAVXfAVWhAAC2AAFsAAByAAAAAACkAAFqAXDlAWOLAVxnAVgNAACAAVqJAVnBAVkHAAAcAVmFAAHYAACkAVphAABMAACcAVwFAVvhAVuBAAC2AACWAABcAACkAWNHAWMFAV1NAACGAWDJAV-XAV5PAAAMAV7BAAAcAV9hAAF2AACcAWCfAWBPAAB0AAA4AAIWAWLfAWGPAAB0AWKBAWJhAAC2AABcAACWAAI2AACkAAE2AXCNAWrnAWqFAWfPAWUHAABEAWaJAWXhAABkAWZBAABgAACcAWeBAWdhAAC2AAAmAAAAAWlJAWiBAABgAWkhAABkAACcAWphAWoBAAC2AAAAAAAmAACkAXBHAXAFAWxPAWwfAABQAAI2AW5JAW4fAW1BAABgAW3hAABkAACcAAEWAW_fAW-BAW9hAAC2AAAmAAAAAAEWAACkAAE2AAAWAADsAa0DAYxjAX2LAXJHAAAOAXXlAXMNAACuAXOFAACwAXWXAXRPAAAMAXVbAXUfAACqAABQAABaAAAyAXZnAACeAX1bAX0FAXdNAAACAXpPAXkJAXhhAAAmAXjBAAAAAACSAXoBAXnhAACcAABkAAGwAXvBAXshAACcAXuJAAAAAABkAXzJAXyfAABYAAGWAAGwAABEAABoAX4HAAAOAYiFAX7lAACwAYXbAYUNAYJJAYAhAAD0AYCfAABYAYIPAYFBAABgAYHnAACeAACSAAC8AYTBAYMhAACcAYQPAYPXAADEAADAAYSfAABYAAC8AAC4AYWnAACeAAIYAYhNAYeJAYbhAAD0AYdnAACeAABoAYgnAACeAABoAAAWAYwNAYlnAACeAYvbAYulAYtXAYqfAACqAYsPAAC-AAC8AAAyAABEAABaAADCAZpLAZonAY1HAAAOAZNlAY4NAACAAY6FAAGSAY-PAY9XAAAMAAAyAZMbAZHJAZCBAAAAAZGXAZFfAAB-AABQAAAyAZLhAZKBAACKAABgAABeAABaAZnbAZmFAZRNAAACAZhhAZcXAZVPAAAMAZXBAACKAZZJAABMAZbfAABYAACMAZeBAACKAZgfAABYAAHmAZlJAZkBAAAAAAA6AABkAAE6AADsAABAAabbAaanAaDlAZuFAAGSAaANAZ9PAZ2BAZzJAAEeAZ1hAACKAAAmAZ4HAAAOAZ8JAZ7hAABkAAA6AAC4AZ_fAAB-AAC8AaCHAAAOAADCAaFHAAAOAaZFAaYNAaPJAaKfAABYAaOPAaNXAADEAAHmAAC8AaRfAABYAaXPAaWhAaVBAACKAAC4AAAmAAC8AACuAAE6AABAAazNAaylAaxnAagFAAGSAaoBAalPAakXAAEkAAAsAanHAAAOAABaAasPAarHAAAOAABaAawfAavHAAAOAABaAAC8AABAAADsAAAWAcwjAb1LAbKlAa5NAACuAbFXAa8PAAAMAbAFAa_HAACaAAAuAbEbAbDfAACqAACoAACkAbJFAbIHAACaAAAuAACEAbyFAbxHAbONAACGAbePAbRXAAAMAbdbAbYhAbVJAAAmAbXBAACYAACQAbcBAbbJAAAcAABkAACgAAAsAbubAbhnAACeAbpBAbkJAAAcAboXAbnfAABKAAGWAAA4AbtJAbshAAAmAAGiAAJCAbwnAACeAABoAAAuAb0nAACeAAHQAchFAcgHAb5lAACaAcbNAcKJAb9hAAEEAcHbAcABAABgAcEPAcDnAACeAAGiAcGfAABKAAC8AcJBAABgAAG0AcWbAcTPAcOnAACeAcShAcRBAACYAAAAAAGeAcVfAABKAAC8AcahAcZnAACeAABoAAHcAcfbAcenAACeAAIYAAAWAAAuAcvNAcslAcrXAcmPAAC-AcqfAcpbAACqAACkAAC8AACEAcunAACeAAHQAAACAd4FAd3nAdWLAdVHAc2NAACGAc8JAc5BAAAcAc7hAABMAACcAdMbAc_lAABEAdHXAdCPAAAMAdGhAdFBAACSAAEwAABkAdLBAdKhAACSAAAwAACQAdUXAdPPAAAMAdThAdSBAACSAACWAABcAAAsAAAuAdwNAdvHAdalAABEAdubAdlJAdefAABKAdkPAdhBAABgAdjXAAAEAAHmAAC8AdrPAdqhAdpBAACSAAAAAAAmAdtfAABKAAC8AADsAAAuAd2bAd1lAd0HAABEAAAuAACuAAAWAABAAeYlAeHNAeGnAd9LAACAAeBPAeAXAAEkAACEAeFfAeEbAAB-AACkAAC8AABAAeXbAeWHAePPAeOLAeNXAAAMAACEAAACAeVXAeUfAeTnAAB-AABAAACoAAA4AAAuAACkAACwA69TAqGdAedbAAAaAjxZAgMFAehDAAIiAejHAAAYAfTnAemjAABAAe2LAepNAAA0AerlAACCAexJAeuBAAGgAewhAAGeAACcAe1BAe0hAAE0AABkAAEwAe4lAACCAfSNAfHJAfCPAe9XAAAoAe_BAABgAfBhAADMAACcAfEhAADMAfGBAABgAACcAfRBAfOPAfLXAAAoAfNfAAEAAAEyAfQhAAE0AAAmAAAAAACuAfrLAfqjAfXlAAA-AfZNAAA0AfdPAfcfAAC8AAB-AflJAfgBAAGgAfkfAfjhAAAmAACSAAB-AfphAfoBAABCAAGwAABkAAE2AgLjAfulAAA-AgKNAf9PAf2JAfzhAAAqAf1BAABgAACSAf8BAf5XAAAoAf7fAAEAAAB-AAAAAgDJAgAhAAAqAgCBAABgAACSAgJBAgIXAgHhAABCAAFsAAD6AAAAAAFuAAE2AialAhhNAgQLAAA0AgSjAAA-Ag4PAgVnAACCAglJAgeBAgZXAAAoAgbDAAIqAgdHAADcAAE2AgghAABkAgkDAgjHAAAuAACSAACcAgvDAguhAgpBAAIoAgrXAAAoAgtHAAAuAAFeAAAmAg3hAgyXAAAoAg2BAg1HAAFcAAE2AAAAAAAmAhKJAhBBAg8DAAIqAg-HAADcAhAnAACCAAE2AhDhAABkAhJDAhGHAAAuAhInAACCAACSAACcAhYDAhXhAhOBAAIoAhQHAAAuAhSnAACCAhWXAhVpAAEUAAB2AAEMAAAmAhanAACCAhgHAhfBAhehAAFcAAAmAAAAAAE2AhjjAAA-AiFDAhmHAAAuAhonAACCAiAJAhvLAhshAAI8AhuBAAAAAACSAh_XAh4BAhzPAAIeAh1hAACgAh3pAAEUAABmAh-hAh7PAAIgAh9pAAEUAABmAACSAAIcAiEhAiDBAAIoAABgAADUAiZLAiQJAiJhAAI8AiPBAiMHAAC4AiOnAACCAAE2AACcAiSnAACCAiYhAiXBAiWHAAFcAAE2AABgAAD0AAACAjONAidLAAA0Ai1DAigHAAAuAi0nAijjAABAAipJAimBAAIqAiohAADMAAC2AizBAiwPAitXAAAoAivfAAEAAAEyAiyhAAGiAAAmAAI-AABEAjNjAi4nAABAAjMXAi7PAAAoAjDJAi-hAAAqAjCHAjBBAACIAAC2AABEAjLHAjKBAjJfAjIhAAA6AAC6AAB-AAAAAABEAAGUAACwAjinAjRjAABAAjhDAjgLAjVHAAAuAjbJAjYBAAAAAjahAAGeAAC2AjfBAjehAAGiAABkAABgAACuAACwAjmDAjlHAAAuAABEAjwLAjrPAjqfAAC8AAB-AjvjAjupAAI4AAFgAACwAAACAm_lAloNAkHPAj-HAj3FAAAYAj5XAAAoAj7nAACCAj9fAAEAAAG-AkAnAACCAkCXAAAoAkGFAkFfAAEAAAG-AAEQAkJnAACCAklHAkMFAAAYAkQLAkPDAAASAACkAkaJAkTBAADcAkVhAABkAkZjAkYDAADkAACkAAEYAkkBAkdhAAFcAkjXAkijAkhDAADkAACkAAAmAADOAAFaAktLAkojAACuAksDAkrFAAACAAIwAAE2AlRFAlCDAk1JAkyhAABkAk0BAABgAACSAlBXAk4jAACwAlAfAk_hAk8BAAC2Ak-pAAEUAAB2AAAmAAEWAAEMAlKJAlJfAlGhAABkAlIBAABgAACSAAByAlQXAlPhAlOBAAC2AAAAAAFsAAD6AlnDAlmfAldJAlWhAABkAlcBAlbXAlajAAEwAAIwAAEMAACSAllBAlkXAljjAlipAAEUAAESAAIwAAEMAAFaAAEOAACkAmWFAlrHAAAYAltnAACCAmDDAmCLAlxjAACwAl3JAl0BAAAAAl2hAAC6AACSAmBhAl6BAAC2AmAXAl9PAAG2Al_pAAEUAAB2AAJGAABcAAAWAmVLAmUjAmPBAmIJAAI-AmOfAmLPAAI6AmNpAAEUAAIuAAByAmTJAmShAAAmAACSAACWAAE2AAAWAm-LAmZnAACCAmpHAmoDAmdjAADkAmjJAmgBAAAAAmihAAFwAAEYAmnhAmmBAAFcAABgAABcAACkAm9jAm2JAm1DAm0XAmvPAAJAAmxBAAAAAmzhAAAmAACSAAEQAACkAm8BAm7DAm6hAACcAADUAACkAABgAAIwAAAWAotFAn4NAnDHAAAYAnhnAngjAnNJAnIhAADMAnKBAABgAnMDAAHCAAG0AnPLAAFIAnZPAnSXAAAoAnUDAAHCAnYBAnXfAAEAAAG-AAAAAnbDAAHCAnfBAnehAAE0AAHcAAAAAADsAn3DAn2fAnlPAAEAAntJAnoBAABgAnshAnrjAAD0AADsAACSAnvLAAACAn1BAn0hAnzjAACcAADsAAHcAAIKAAB-AAFqAoOnAoNjAn8HAAAYAoMLAoFJAoABAAHAAoCDAAHCAoEhAAAmAAG0AoHDAAHCAoLBAoKhAAE0AABkAACWAAAWAADsAoQHAAAYAosDAorfAoiJAohLAoWBAAAAAocPAobhAoajAAAmAADsAACSAoghAofjAAAmAADsAACSAAAWAoqLAopBAoohAonjAACcAADsAABkAAGwAAAWAAB-AAFqAqFDApcNApbjApEHAozLAAASAo5JAo2BAADcAo4hAAD2AAC2Ao_PAo8XAAAoAo-fAAEAAAG-ApDhApCBAACcAAFaAAHcApanApLJApIhAADMApKBAAEaAAC2ApNLAAFIApVPApQXAAAoApUBApTfAAEAAAG-AAFaApZBApYhAACcAAHcAAFaAABEAADsApunAptLApsjAphHAAE2ApnJApkBAAAAApmhAAAmAAC2AprBApqhAACcAABkAABgAADsAAAWAqEHAqDfAqCLApzPAAF0Ap7JAp2BAAAAAp6hAp5jAAAmAADsAAC2AqBhAqABAp_jAACcAADsAABgAABkAAAWAAB-AABEAACkAxWHAtZlAqKnAACCAs6ZArFbAqODAAAUAqQfAAB6AqmLAqTNAAAWAqdBAqWJAAGOAqYhAAFcAqajAADsAqcFAAAYAAD0AqfjAADsAqlhAqiJAAHcAqkFAAAYAABgAACcAq6BAqphAAFcAqrFAAAYAq5NAquJAADcAq0PAqxXAAAoAqzjAADsAAAmAq4XAq3jAADsAAAmAADOAAACArEJArBNAq-hAABkArAjAADsAACcArDFAAAYAAACAAAAAr9NArIFAAAYArqDArLLAAASArXhArOJAABkArQBAAFcArWXArTPAAAoArVfAADqAAFiAAFkArpBAriPArbXAAAoArdJAADcArffAADqArhjAADkAAAmArkJAADcAroXArnjAADkAAAmAADOAAHeAr8XArtPAAAoAr1BAr0jArxLAACuArzfAAHmAAG4AAIQAr7jAr4LAACuAr6fAAHmAAG4AAIQAAIyAr_FAAAYAslDAsUPAsLhAsEjAADkAsKLAsHJAAFwAsJBAAFcAABgAAFCAsTJAsQLAsPBAAAAAAHeAsSjAADkAAFCAADyAsghAsXBAAFcAsfJAsaLAAFwAseXAsdfAADqAABOAAEMAABgAskJAsjfAADqAABOAADyAs5LAs0JAstPAssjAsrXAAJAAAIyAAIQAszXAsyjAsxfAAHmAABOAAIQAAEiAs4hAs3BAAFcAABgAADyAAACAtYjAtXXAtGPAs_NAAAoAtBLAAJAAtDFAAAYAtFDAADkAAACAtIDAADkAtKFAAAYAtSNAtNLAACuAtRfAtQbAAB6AACkAAC8AtWbAtVfAAB6AACoAACkAAA8AABAAvtbAuqZAtdFAAAYAtfDAAAUAuJNAtiLAAAWAt2JAtvXAtmfAAB6AtoPAAAoAtqBAADcAtuhAttjAABcAACwAAC2At1nAtyhAADMAt0BAADcAAC2AAGUAuCXAt5fAAB6AuBBAt8PAAAoAuAhAt_nAACSAAHWAAC6AAAAAuIhAuHnAuGBAACSAAAAAAGUAAC6AupLAucJAuNBAAGOAuPfAAB6AubhAuWXAuTPAAGIAuVjAAAmAACwAuanAuZjAAAmAACwAAGUAAC2AuohAuffAAB6AunBAuinAACSAumPAulXAAGIAAGUAAGWAABgAABkAAACAusFAAAYAvSDAvRXAu2NAuxPAAAoAuzfAAB6Au1LAAASAAC8AvInAvFLAu6PAABIAvAhAu9BAACSAu_JAAFsAABgAvEJAvDBAAAAAAC2AABkAvHjAAE2AACuAvKfAAB6AvQLAvPjAvOPAABIAAGWAABAAAIYAAA8AvUfAAB6AvsnAvlPAvkXAvZNAAAoAvfBAvcJAAAGAvehAACSAABkAvjJAvihAADOAAC2AABgAAA8AvrLAvqNAvpjAAFIAACwAACoAAC8AAHQAxVnAvwFAAAYAwaDAwFNAv0jAAE2AwEZAv3fAAByAv5LAAASAv_JAv-XAv9PAAAoAAHsAAEyAwDPAwCXAAAoAAEyAAHsAADsAwXZAwIfAAByAwWPAwRJAwMjAAE2AwQLAwPXAABIAAEyAACuAwVhAwUBAACSAABgAABkAABOAwZjAAE2AADsAxUZAwzNAwyXAwfPAAAoAwpBAwiJAABwAwojAwlLAAFIAwnfAAI2AAG4AACwAwxjAwuJAwthAADMAAC2AwwLAAFIAAAAAACwAAIyAxTLAxGhAw9PAw8jAw5JAAAmAw7BAACSAABgAACwAxFXAxABAACSAxEJAxDjAAAmAACwAABgAAEiAxSJAxRBAxMPAxLXAAAGAAIyAxQXAxPfAAFSAABOAAEiAAC2AABkAAACAACkAABoA4wZA1bbAzAlAxbfAAB6Ax3NAxeLAAAWAxyDAxnJAxihAABkAxkBAACWAxmnAACCAACSAxtBAxqhAAG0AxsjAADsAAAmAxxPAxwXAAAoAAF6AACMAx2PAx1XAAAoAAFyAAF0AyVFAx6DAACkAyIBAyBLAx-jAADsAyAnAACCAAE2AyDnAACCAyHPAyGjAADsAAE2AAF0AyKnAACCAyOLAyNjAADsAAE2AyUJAyTPAySjAADsAAE2AAF0AAAAAy_PAyqLAyZXAAGIAypDAyiBAydhAAG0AyfJAAAAAyhnAACCAADUAyoJAylhAAHcAynnAACCAACSAABgAAFyAy-XAy1JAy0DAyvhAAIgAyxBAAIkAyznAACCAACSAAACAy9DAy8BAy5hAAG0Ay7jAADsAAAmAABgAAACAAHyAABQA0AFAzDDAACkAzNNAzGLAAAWAzMXAzJPAAAoAzLfAAB6AAF0AAFyAzpLAzQfAAB6AzcBAzTJAAFaAzXPAzWXAAGIAAFyAzbnAzahAAE0AABkAAGWAzgPAzfXAAGIAAFyAzonAznJAzmhAzljAAAmAAGaAAGKAACMAAGWAz_nAzsfAAB6Az2BAz1PAzwhAAE0Az0JAzzXAAF-AAFyAABkAAF0Az-JAz9PAz8hAz7XAADOAAFyAADWAAF0AAAAAAFuA0sNA0ZXA0EPAAAoA0GfAAB6A0ILAAAWA0YDA0RJA0OhA0NjAABcAAHkA0QBAACWAAC2A0XBA0WhA0VjAACcAAHkAAF4AACMAAF0A0rDA0cLAAAWA0kJA0hhA0gjAABcAAGYA0jBAACWAAC2A0qBA0phA0ojAACcAAGYAAF2AAF6AAFyA1anA0vfAAB6A1ZPA1GXA07JA00LAAGIA06DA03BAAIkA05hAADOAAC2AAACA09LAAGIA1FDA1EBA1DhA1CjAACcAACuAABkAABgAAACA1YDA1XLA1QBA1LJAAAAA1PhA1OjAACcAAGYAABkA1WJA1VhA1UjAAAmAAGYAAC2AABgAAHyAAFyAABQAABEA3LlA2WNA1fnAACCA2VFA2ADA1jLAAACA1pJA1mhAABkA1oBAABgAACSA11XA1sPAAAoA1ufAAGcA10BA1xhAAC2A1zjAACwAAAmAACMA1_BA14hAAC2A1-PA17fAAEAA19jAACwAAAmAADOAAFeA2EPA2DXAAAoAAFyA2ILA2HjAACuAAE2A2UXA2PJA2MhAABkA2OBAABgAACSA2TBA2ShAAC2AAFsAAAAAAD6AABaA3KFA2tDA2afAAGcA2sPA2dnAACCA2nJA2kLA2hBAAAAA2jhAAC6AACSA2mjAACwAAFCA2rhA2qBAAC2AACOAADQAABOA2vnAACCA3FJA26PA25LA24jA21fAAEWA23XAAJAAAFyAAE2AAFOA3ELA3DjA2-BAAI-A3CXA3BfAAHmAABOAAEiAAE2AAFOA3JhA3IBAAC2AACOAADyAABaA4vFA3-NA39nA3mDA3VJA3SBAABgA3UhAADMAAFYA3dPA3YfAAEAA3aXAAAoA3cjAAHCAAEyA3ffAAGcA3hLAAACA3lhA3kBAAE0AACMAAGqA3qPA3pXAAAoAAFyA38jA3zJA3uLAAFIA3whAADMA3yBAABgAAFYA31LAAFIA37BA36XA35fAAI2AAF0AAEMAAAAAAEoAABoA4unA4ZDA4WPA4RJA4IBA4FLAAAAA4HjAAHCAACuA4KjAAHCA4QLA4NfAAEWA4PXAAG2AAEyAACuA4VhA4UBAAE0AACOAABkA4YfAAGcAABOA4tjA4qPA4lJA4gBA4fLAAHAAAFOA4khA4jLAAAmAAFOAAFYA4pBA4ohAAE0AABkAACOA4sfAAI2AABOAAEoAABoAABaA6OnA4zlAACCA5tFA5sXA5NNA44PAAAoA48jA47DAAHCAAAuA5MbA4_fAAB6A5FJA5ELA5DDAAACAAAuAAC8A5LLA5KhA5JBAAE0AACMAABSAAC8AADsA5nbA5QfAAB6A5YPA5XDA5UjAAHCA5WLAAG2AACuAAAuA5mLA5lDA5ghA5dBAAE0A5fJAAJEAACMA5kJA5jBAAAAAAGKAABkAAAuAAC8A5rjA5qDAAHCAAAuAADsAAA8A6NbA6MXA55NA5yfAAB6A50PAAAoA54LA53jAAFIAAE6AAC8A57fAAB6A6LPA6KDA6JjA6EJA6BBAAEsA6DhAADOAAC2A6IBA6HhAACcAABkAABgAAE6AAAuAABQAAA8AABaA68DA6xbA6wXA6TfAAB6A6vjA6iPA6XNAAAoA6dlA6aFAACwA6cLAAJAAADCA6hFA6gLAAG2AAIYAABEA6uLA6pNA6mlAACuA6oFAAACAABEA6tlA6sFAACwAABQAAGWAAC8AABAAAA8A67lA66FA63NA62jAACwAABAA65jAACwAABAAABaAABoAAAuBJVdBCWZA-tDA7CHAAAuA8GnA8DlA7GFAAHQA7kNA7JbAABoA7LLAAIYA7NjAABAA7ZPA7UBA7RJAAJCA7ThAAGiAAAmA7YJA7XhAABkAAEmAAFEA7fBA7cJAAJCA7ehAAGiAAAmA7jJA7ihAABkAAEmAAFEA7mjAABAA8CLA7pbAABoA73JA7yPA7tBAAAAA7vfAAC8A7xXAAAkAAIWA70BAAAAA72hAAGeAAEmA8BBA7-PA77fAAC8A79XAAAkAAIWA8AhAAGiAADeAABgAAAIA8FjAABAAACmA96FA9FNA8KbAACkA8wlA8NLAAACA8hPA8YBA8RJAABgA8TpAACyA8VhAAC2A8XjAACwAAAmA8apAACyA8ghA8dJAABkA8fXAAHOAAFeAACSA8pBA8kjAACwA8mJAABgA8ohAAC2AAAmA8rpAAHMA8vJA8uhAABkAACSAAB2A80PA8zfAACoAAB-A82LAAACA8-JA89jA86BAABgA88hAAD0AACSAACmA9EBA9DjA9ChAACcAAFAAACmAAIAA9hlA9IbAACkA9gLA9PJA9MBAAAAA9OhAAC6AACSA9XPA9SfAAC8A9WhA9VXAAAkAAIWAADQA9ZpAAHMA9fBA9chAAC2A9ejAACwAADeAAB2AAAIA9pPA9oLA9lfAAC8A9nbAACkAAB-AAAIA95XA94jA9zBA9uhAACcA9yJA9xLAAAAAAAIAABkA93JA92pAAI4AAFgAAGwAACmAAA4A-slA-PNA-OjA9_LAACuA-HJA-CbAADsA-EBAAEwA-GhAABkAACSA-NBA-KbAADsA-MhAACcAAICAAFEAAIaA-rLA-ePA-XJA-UfAAC8A-WXAAAkAABsA-djA-afAAC8A-cXAAAkAABsAAIaA-qjA-lJA-ihAAAmA-kpAAI4AABmA-pBA-ohAACcAADUAABgAAIaAAAIAABEBAljA_yLA_PlA-ybAADsA_OFA-1HAAE6A-3nAABAA-9JA-6hAAAmA-8BAAI-AACSA-_NAACuA_HPA_CfAAC8A_GBA_FXAAAkAAIWAADGA_NBA_MXA_LpAAI4AAHqAAA4AADGAAAiA_RnAABAA_xHA_wFA_VNAADCA_bPA_YfAAC8A_abAABaAAB-A_nJA_eBAAC4A_mXA_hbAABaA_lfA_khAAAmAAFUAAB-AAA4A_vhA_qbAABaA_uXA_tBAAA6AADGAAA4AABkAAAiAAGuBAkFBARHA_2bAABaA_4lAAE6BAQNBAFJBAAPA_9fAABQA__nAABAAAB-BAChAABeBAEBAABgAAFUBAHnAABABALPBAKfAABQAAB-BAPhBAOBAAA6AAAAAAFAAAAIBATnAABABAjlBAeJBAdNBAYbAADsBAahAABkBAcBAABgAACSAAAIBAiBBAhhAAC2AAFsAAAAAAGuAAAiBCVlBBkNBBFnBAqbAABoBBEFBAtHAABEBAvLAAIYBA7JBA2PBAzhAABkBA1BAABgAACcBA4BAABgBA6hAABkAACcBBDBBBAPBA_hAAC2AAAmBBChAAC2AAAmAAAAAAAiBBjHBBiFBBJbAABaBBLLAADCBBXPBBSBBBPJAABgBBRhAAC2AAAmBBWJBBVhAABkAACcAAAABBdJBBaBAABgBBchAABkAACcBBhBBBghAAC2AAAmAAAAAAAiAAE2BCUFBCTLBB-JBBvHBBqbAABaBBsBAAC4BBuhAAH8AACcBB9nBBybAABoBB4PBB1fAAC8BB3XAAAkAAIWBB6BAAHaBB8hAAGeAACcAAE2BCGnBCBbAABoBCFBBCEhAAC2AADeAADGBCOPBCJfAAC8BCNBBCMhAAC2AADeAADGBCSBBCRhAAC2AADeAADGAAAIAAAiAACmBJUbBF5lBEUNBCbnAABoBC7HBCkPBCfFAABaBChfAABOBCjXAAEiAAG-BCmFAABaBC6DBCpjAAEoBCrLAAFOBCzJBCyfBCvBAACOBCxhAABkAAEmAAEWBC5fBC4hBC3BAAFYAAFEAAAmAAEWAAAiBD1FBDeDBC_LAAACBDLPBDGJBDDhAABkBDFBAABgAACSBDIjAACwBDKfAABOAAI2BDRJBDOhAABkBDQBAABgAACSBDdXBDUjAACwBDcfBDbhBDYBAAC2BDapAABqAAB2AAAmAAEWAAEMBDiPBDhfAABOAAByBDmLBDljAACuAAE2BDuJBDtfBDqhAABkBDsBAABgAACSAAByBD0XBDzhBDyBAAC2AAAAAAFsAAD6BETjBD4LAACuBECPBD_JBD8hAABkBD-XAAEiAABsBEBXAAEiAABsBESDBELJBEKXBEHhAABkBEJBAAEwAACSAABsBERXBEQBBEPhAACcAAICAAFEAABsAAAiAAIaBFMFBEXHAABaBEZnAABoBEtDBEsLBEdjAACwBEhPBEgfAAG4AAI2BEnJBEkBAAAABEmhAAC6AACSBErhBEqpAABqAAJIAADeAAAIBE_PBE4BBE3fBEyJAAFiBE2LBE1jAAHsAAE2AAAIAAByBE-JBE9fBE8hAAGqAACSAAByAADGBFLLBFKjBFFBBFEpAABqAAHqBFJJBFIhAAAmAACSAADGAAE2AAAIBFOnAABoBFkHBFjDBFSjAAEoBFiLBFXPBFWfAAF0AAI2BFdBBFaJAAAABFchAAFYAADeBFhJBFgpAABqAAJIAABgAAAIAAAiBF4LBF3jBFuJBFtDBFqhAAAmBFsBAAAAAACSAAAiBF2BBF1DBF0XBFzhAACcAADUAABsAAAiAABgAAIaAAAIBHrNBG-FBF9HAABaBGZnBGYjBGHJBGChAADyBGEBAABgBGGDAAIQAAFUBGJLAAFCBGRPBGMDAAIQBGQBBGPhAAHeAAFAAAAABGTDAAIQBGXBBGWhAAHeAAFAAAAAAACmBG9DBGcLAAACBGuJBGnPBGgfAABOBGmjBGjhAAD0BGlBAABgAACSAACmBGtjBGqhAAD0BGsBAABgAACSAACmBG2PBG1jBG0BBGzhAACcAAFAAAIAAACmBG8hBG7BBG6jAACcAACmAAIAAAFAAAGuBHqDBHpjBHUHBHHJBHEhAAD4BHGBAACOAAC2BHJLAAFOBHPPBHOBBHNhAACcAAFAAAFEBHThBHSBAACcAAFEAAFABHonBHbJBHYhAADyBHaBAAEqAAC2BHdLAAFCBHjPBHiBBHhhAACcAAFAAAFEBHnBBHmhAACcAAFAAAFEAABEAACmAAAiBIhFBIgLBIfjBIQDBH_PBHyHAABaBH4BBH1JAAAABH3hAACcAABkBH6nAAIQBH-JBH9hAAAmAACSAAGwBIBnAAIQBIPXBIEHAABaBIKBBIHJAAAABIJhAACcAABkBIOJBINhAAAmAACSAAGwAAA4BISHAABaBIenBIZBBIWJAAHgBIYhAAHeAABkBIdJBIchAAAmAAFUAADGAAGuAACmAAAIBJTDBJSLBIznBIyjBInHAAE2BItJBIqBAAAABIshAAAmAAC2BIxBBIwhAACcAABkAABgAACmBJRHBJCPBJBjBI8BBI5JAAAABI7hAACcAABkBJAJBI_hAAAmAAC2AABgAACmBJQjBJPXBJKBBJHJAAAABJJhAACcAABkBJOJBJNhAAAmAAC2AABgAAA4AACmAABEAAAIAAAiAAAQBVpZBPybBMHFBJaDAACkBK2HBKBlBJwNBJfnAABEBJhLAAAWBJpJBJkhAABkBJmBAABgBJojAADsAACcBJrjAADsBJvBBJuhAAC2AAAmAAAABJyjAADsBKALBJ5JBJ2BAAFaBJ4hAAHcAACcBJ7nAABEBJ_BBJ-hAAC2AADeAADGAAAIBKTNBKELAAAWBKMJBKHBAABgBKLhBKKjAABcAACmAAFUBKShBKRjBKQBAAEYAAAAAACmAAFABK1jBK0LBKXnAAIwBKlPBKeBBKbJAAFaBKdhAAEYAABkBKkJBKhfAABKBKjhAAAmAAFUAADGBKtJBKoBAAFaBKsXBKrfAABKAAGWAAA4BKzXBKyBBKxfAABKAAGWAADGAAA4AAAIAACmBLYLBLJjBK6lAADsBK8NAAAWBLInBLDJBLAhAAAmBLCBAAFaAAFUBLHBBLGhAAEYAABkAADGAAGuBLLNAAAWBLXlBLSBBLPJAAFaBLRhAAC2AADeBLWJBLVhAAHcAACcAADGAACmBL0lBLrnBLqNBLdfAAB-BLpPBLkJBLhhAABkBLjXAAEkAAFyBLoBBLnXAAEkAAFyAAAAAAF0AAAIBLvBBLujAADsAAE2BLzJBLyjAADsAAE2AAAABMGNBMFnBL-JBL9jBL6hAABcBL8BAABgAAFUAACmBMEBBMDjBMChAAEYAAFAAACmAAAAAAGuAAAIBNvHBNuDBM5lBMMnAAFqBMcNBMPjAADsBMRLAAAWBMXBBMUJAACWBMWhAAG0AAAmBMbJBMahAABkAAEmAAFEBM4LBMfjAADsBMrJBMiBAAAABMoPBMlfAADqBMnhAAHcAAEmBMqhAAHcAAEmBMzPBMyBBMvfAADqBMxhAAG0AADeAABgBM3hBM2BAAG0AABgAADeAAAIBNbLBNajBM9nAAE2BM_NAAAWBNLPBNGJBNDBAAAABNFhAAAmAAC2BNKBBNJhAACcAABkAABgBNTJBNOBAAAABNSXBNRfAADqAAGWAAA4BNZXBNYBBNXfAADqAAGWAABgAAA4AACmBNtjBNsNBNlJBNgfAADqBNiBAACWBNkhAABcAAC2BNnnAAE2BNrhBNqBAACcAAFEAAFAAAAIAACmAAAiBPdnBOkNBORlBN0LAAAWBN-PBN7JBN4fAAB-BN6XAAEkAAAyBN9XAAEkAAAyBOQDBOHJBOCjAADsBOEhAABkBOGBAACWAAEmBOPBBOKjAADsBOOXBONhAAG0AAAmAAAyAAFEAAAiBOjjBOULAAAWBOcJBObDBOYhAABcBOaBAACWAAC2AAAiBOiDBOhBBOghAACcAAFAAAFEAAAiAACmBPcLBPBlBO0JBOpfAAB-BOzDBOshAAHcBOyPBOvBAAAABOxjAADsAAEmAABQAAAiBPABBO_DBO4fAAB-BO-PBO7hAAG0BO9jAADsAADeAABQAAAiAABgBPbjBPaDBPPJBPKPBPHhAAAmBPJBAAAAAAC2BPMBAAAABPOfAAI2AABQBPZBBPWPBPTfAAEWBPVhAACcAABkBPYfAAI2AABQAABgAAAiAACmAAAIBPxlBPsNBPhLAAAWBPrDBPmJBPljAADsAAIaBPqBBPphAAG0AAICAAFEAAAiBPwXBPvjAADsAAIaAAAyAABEBTaHBSTlBRaNBQlFBP4nAABEBQQLBP7DAAACBP9fAAGmBQPXBQIBBQBJAABgBQDPAAAEBQFhAAC2BQHjAACuAAH6BQOhBQLJAABkBQNPAAAEAAGoAAFQAAAsBQkXBQTPAAAEBQjfBQWDAADqBQeBBQZJAABgBQbhAAC2BQdjAAI0AAAmBQihBQhJAABkAAAAAAFQAADoAAAsBRZDBQwnBQpLAAFuBQrfAAByBQvXBQuPAAEkAADoAAAsBRYXBRJBBQ-LBQ1JAAAABQ3PAABIBQ5hAADWBQ7fAADqBQ9jAACuAAH6BRGPBRBJAAAGBRDhAAGyBRFjAADmAAAmBRIfAADqAADoBRTLBRMPAABIBRShBRPJAABkBRRfAADqAAFiAAHeBRXJBRWhAABkAAHeAAFEAAAsAAAiBRkDBRdfAADqBRjPBRiXBRhLAABIAAAIAAAsAABOBSSFBR7PBR0JBRzLBRqfAAEWBRyXBRthAAH4BRvBAAAGBRxjAAHuAACcAAAsAAAIBR4hBR3BAAC2AADGBR6nAABEAADyBSRXBSQfBR_jAAI0BSHhBSCBAAC2BSGJBSFLAAH2AAAIAADGBSPJBSKnAABEBSOBBSNLAAFSAAAIAACcAADeAABOAAAsAAAiBTZnBSiDBSXfAAByBShXBSePBSbLAABIBSdjAAE2AACmBSgjAAE2AACmAAAsBTYFBS3NBS2XBSnPAAAEBSrfBSqjAAI2AACmBSxJBSuhAADUBSwBAABgAAFUBS1hBS0BAACSAAGoAAGqAAAsBTJPBTEJBTDjBS-hBS9XAADOAAAsBTCBBTBXAAAGAAAsAAFUAACmBTIhBTHBAACSAADGAABkBTXXBTWLBTRJBTQjBTPfAAI2AABOAACmBTVhBTUBAACSAADGAABkAAAIAAAsAAAiAABoBVoFBVnDBUolBUFNBTgLAAACBTyJBTjhAABkBTpfBTmnAAHSBToBAABgAACSBTxXBTsBAABgBTwPBTvnAAEkAACSAADoAAAsBUEBBT9fBT2nAAHSBT4hAAC2BT8XBT7jAACwAAAmAAAsBUDXBUAhAAC2BUCjAACwAAAmAAAsAAHKBUfPBUeLBUTJBUKfAAEWBUSXBUNhAAC6BUPBAAAABURnAAHUAACSAAAsBUVfAAEWBUdXBUahBUZBAAC2AACOBUcnAAHUAADQAAAsAAAIBUnXBUmfBUjjAACwBUlpAAHIAABWAABOAAAsBU6NBUrLAAACBUzJBUyjBUvhAAD0BUxBAABgAAFYAACmBU5BBU4jBU3hAACcAAFAAACmAAHKBVSPBVLJBVKjBVJnBVILBVBfAAEWBVHXBVEBAAAABVGhAAAmAAFYAAAsAAAIAABoAACmBVRhBVQBBVPjAACcAACmAACOAABkBVmXBVlnBVkLBVdJBVcjBVZBAAAABVbfAAI2AABOAACmBVjhBViBBVhjAACcAACmAACOAABkAAAIAABoAAAsAAFWAABaBZDbBX6HBX5XBW2nBWNlBV6NBVxPAAEkBVzfAAB-BV5LBV2DAAFuBV4FAABEAAAiAAC8BV8FAABEBWMDBWLLBWAPAABIBWCjAAE2BWIJBWFBAAAABWHfAAB-AABGBWKfAAB-AABGAAAIAAAiBWRDBWQjAAE2AACmBW1FBWiNBWZJBWWBAABgBWYhAADUAAFUBWbPAAAEBWdfAABKBWhhBWgBAACSAACUAAHwBWshBWlBAACSBWrJBWqLBWpjAAAmAACmAAAIAADGBW0JBWzBBWwPAAAGBWyfAABKAABGAAFUAABkAAAiBX4lBX3jBXSDBXDLBW8FAACwBW-NAACuBXAPAABIBXCfAADiAABGBXRNBXKJBXHPAADmBXJfAADiAAC8BXMFAACwBXOPAADmBXQfAADiAAC8AAAIBX2FBXlLBXeBBXXJAAI-BXZPAAHuBXbNAACuBXdfAABKAABGBXgNAACuBXkJBXjhAAAmAAGiAADGBX1NBXuBBXpJAABgBXrPAAAEBXtfAABKAAC8BX0JBXxPAAAEBXzfAABKAAC8AAAAAAAIAAAiAABAAAIEAAA8BZCFBZBDBYkLBYPjBYAlAACwBYCNAAACBYKBBYJXBYGJAAAABYIhAACcAABkAAA8BYOJBYNhAAAmAAIUAAISBYjlBYSNAAACBYinBYhXBYcJBYXPAAHUBYZBAAAABYbfAAB-AABGBYePAAHUBYgfAAB-AABGAAA8AABAAACmBZAXBY1jBYolAACwBYwJBYvNBYsBAABgBYuhAAD0AAIUAAAIBY0BBYzhAACcAAFAAAC4BY_lBY-nBY9NBY6PAAEkBY8fAAB-AAC8AAAIAABAAACmAAA8AAAuAAE-AAAQCTwRB3NTBo2dBcjZBZKbAAAQBaUHBZNFAAE-BZPDAAAuBZtLBZSXAAA8BZejBZVlAACmBZXnAABABZZNAAAIBZdPBZcfAAC8AAB-AAEkBZslBZlJBZiBAAC4BZkhAAFAAACcBZnNAAAIBZrBBZqhAAIUAAD0AABgAACwBaDjBZwlAACmBaCNBZznAABABZ1XAAA8BZ7JBZ6PBZ5fAABGAAB-AAHUBaBPBaABBZ_fAABGAAB-AAAAAAHUAAACBaTlBaSNBaLBBaIJAAISBaKhAAIUAAAmBaNXAAA8BaRJBaQhAABkAACcAAAAAAACAACwBaWXAAA8BbanBaZlAAIEBabjAABABbBDBaeFAAAiBawLBahNAAAIBapBBakJAAAABaoPBanfAAC8AABKAAAEBavJBauPBatfAAC8AABKAAAEAABgBa4BBa3NBa0JAADGBa2hAAGiAAAmAACuBbAJBa_PBa-NBa9fAABGAABKAACuAAHuAAI-BbRLBbENAAAIBbMJBbLFBbKPBbJfAAC8AADiAADmAACwBbQPBbPfAAC8AADiAADmBbZFBbYNBbXPBbWfAABGAADiAABIAACuAACwBcElBcBDBbeFAAAiBbyNBbphBbiJAABkBbkBAAFUBboPBbnfAABGAABKAAAGBbxBBbsJAADGBbuLAAAIBbwjAACmAAAmAACSBb8JBb7PBb6fBb3hAAHwBb5BAACUAACSAABKAAAEBcABBb_hAAFUAADUAABgBcDjAACmAAE2BcYNBcXFBcIDAAAiBcKLAAAIBcWPBcVjBcQJBcPfAABGAAB-BcUBBcTfAABGAAB-AAAAAAE2AABIAABEBciPBchfBccLAAC8BcgDBcfFAAAiAABEAAFuAAB-AAEkBibbBe0HBcnFAABaBcpDAAFWBdplBdYNBdBPBcuXAAAsBcwnAABoBcyLAAAIBc6JBc1hAABkBc3BAACOBc5jAACmAACcBc8jAACmBdABBc_fAABOAAI2AAAABdJJBdEhAABkBdGBAACOBdIjAACmAACcBdLjAACmBdNnAABoBdPLAAAIBdXfBdSXAAAsBdWBBdVhAAFYAAAmAAAAAAEWBdoLBdhJBdcBAAHKBdejAACmBdghAAFAAACcBdjjAACmBdnhBdmBAAFYAABgAAD0AAACBeNNBd0PBdtXAAAsBdvfAABOBdzjBdypAABWAAHIAACwBd2LAAAIBeCJBeBfBd6XAAAsBd-hBd9nAADQAAHUBeABAACOAAC2AAEWBeMfBeFXAAAsBeLhBeKBBeJnAACSAAHUAAAAAAC6AAEWBezLBeiJBeRBAAHKBeZfBeUXAAAsBeYhBeXjAAAmAACwAAC2BehnBeghBedXAAAsBefjAAAmAACwAAC2AAHSBeyhBetfBemXAAAsBesBBepPAADoBernAACSAAEkAABgBexnBewBAACSAABgAAHSAABkAAACBf8lBe3nAABoBfvDBe6FAAAiBfcNBfLPBe-XAAAsBfALAAAIBfGJBfDhAABkBfFBAADGAACSBfIjAACmBfKfAABOAAI2BfRJBfOhAABkBfQBAADGAACSBfTjAACmBfZhBfWBAAFUBfYXAAAsAAAGBfbXAAAsAADOBfeXAAAsBfuPBfrfBfmJBfjhAAGqBflBAAGoAACSBfqhBfpBAAFUAABgAADUBftjAACmAAI2AAAEBf7fBfyXAAAsBf2PBf1jAACmAAE2Bf6LBf5jAACmAAE2AABIAAByBg2NBgtDBgAFAAAiBgYPBgDXAAAsBgFfAABOBgXjBgQhBgJJAADeBgPnBgMBAACcBgOLAAAIAAFSAABEBgWBBgTJAADGBgVLAAAIAAH2AAC2AAI0BggJBgdhBgcnAADyAABEBgfBAADGAAC2BgiLAAAIBgsfBglXAAAsBgrhBgqBBgpjAACcAAHuAAAGAAH4AAEWBg1fBgwPAABOBgyXAAAsBg0LAAAIAABIAADqBhsFBg5DAAAiBhjnBg8XAAAsBhMBBhDLBhAJAAFEBhChAAHeAABkBhLPBhGhAAHeBhKJBhJfAAFiAADqAABkAABIBhYLBhRPBhQfAADoAADqBhXJBhWhBhVjAAAmAADmAAGyAAAGBhiJBhhPBhghBhffBhejAAH6AACuAADqAADWAABIAAAABhrLBhqfBhnXAAAsBhpPAADoAAEkAAByAAFuBianBiDLBhwXAAAsBiCPBhzfAADoBiBDBh6BBh3hAAFQBh5JAAAAAABkBiAJBh_hBh-jAAAmAAI0AAC2AABgAADqAAAEBiZDBiYfBiHXAAAsBiPBBiKhAAFQBiOJBiNPAAGoAAAEAABkBiXJBiWPBiVhBiUjAAH6AACuAAC2AAAEAABgAAGmAAACAABEBmHFBkgHBiznBiglAABEBimNBijXAAAyBiljAAIaAADsBiyLBipDAAAiBivJBisBAAFEBiuhAAICAAG0BixjAAIaAADsAAAWBjtNBi2LAAAIBjSlBi5jAACmBi7DAAAiBjHJBi-BAABgBjCPBjBfAABQAAI2BjGfBjFhAABkAACcAAEWBjNPBjMBBjLfAABQAAI2AAAABjRhBjQBAAC2AAAAAAAmBjgJBjVBAABgBjXDAAAiBjffBjaPAABQBjehBjdjAADeAADsAAG0AAB-BjsfBjjDAAAiBjrhBjmPAABQBjqBBjpjAAEmAADsAAAAAAHcAAB-BkBlBjwjAACmBkALBj5JBj0DAAAiBj2BAAFEBj4hAAFAAACcBj7DAAAiBj_hBj-BAAC2AACWAABcAAAWBkfLBkWPBkFDAAAiBkPJBkIBAAFEBkOjBkLXAAAyBkNhAAAmAAG0AADsBkVjBkUhBkTBAAEmAACWAABkAADsBkaJBkZXAAAyAAEkBkefBkdXAAAyAAEkAAB-AAAWBkiDAAAiBlYlBk3LBkmjAACmBkoNAAAIBkwJBkvnBkshAAFABkuBAAFEAACcAAE2Bk2fBk1BBk0hAAC2AABcAACWAADqBk5jAACmBlXnBlWNBlLPBlEJBk_XAAA4BlBBAABgBlDfAAGWAADqBlKBBlHXAAA4BlJfAAGWAADqAAAABlRJBlOBAABgBlQhAABkAACcBlVBBlUhAAC2AAAmAAAAAAAWAAE2BmGnBl3NBlcLAAAIBl2jBlrJBlkPBlhhAADeBljBAABgAAG0BlmBAABgBlqfBlphAADeAAG0AADqBl1BBlwPBlvhAAEmAAHcBl0fBlzhAAEmAAHcAADqAAAAAADsBmFjBmELBl_BBl8JAAFEBl-hAAEmAABkBmDJBmChAAAmAAG0AACWAAAWAADsAAFqBo1DBnaHBm5LBmelBmNNAAAIBmPnAAGuBmXJBmSBAAAABmUjAACmBmWhAAFAAAEYBmZjAACmBmdhBmcBAAFUAABgAABcBmonBmlBBmiJAAAABmkjAAE2AADsBmnjAAE2AADsBmqNAAAIBm4fBmtPAAF0BmzJBmwBAAAABmyXAAFyAAEkBm3hBm2XAAFyAAEkAABkAAB-BnJjBnINBm9lAACmBnDBBnAJAADGBnChAACcAAHcBnHJBnGhAADeAAC2AAFaAAAWBnZlBnYNBnNnAAGuBnTJBnQBAADGBnShAABkAAEYBnXhBnWBAAFUAAFaAAAmAAAWAADsBoQlBn_NBnejAACmBngLAAAIBn-nBnxPBnqJBnlXAAA4BnnBAADGBnpfAAGWAABKBnwBBntXAAA4BnvfAAGWAABKAAFaBn5BBn0JAADGBn4fBn3hAAFUAAAmAABKBn9JBn8hAABkAAEYAAFaAAIwBoPLBoIJBoDhAAFABoFjAACmBoHBAAAAAAEYBoOBBoLhAAFUBoNjAACmAABcAABgAAAWBoiNBohjBoULAAAIBocJBobnBoYBAADGBoahAADeAAC2AABEBogBBofhAACcAAHcAAFaAADsBo0nBozLBosJBorjBooBAAAABoqhAAAmAAC2AADsBoyhBoxBBowjAACcAADsAABgAABkAAAWAABEAACkBv2ZBo5bAAAQBsVlBqkNBpvFBo-DAAAiBpALAAAIBpgnBpDHAABEBpTPBpGjAACmBpIXAAA4BpOBBpLJAABgBpNhAAC2AAAmBpSJBpRhAABkAACcAAAABpVjAACmBpbBBpYJAABgBpahAAC2AAAmBpfJBpehAABkAACcAAAABpijAACmBpuHBppJBpmBAABgBpohAABkAACcBptBBpshAAC2AAAmAAAAAAE2BpxLAAAIBpzjAACmBqDDBqCHBp3nAAGuBp9BBp6JAADGBp8hAAFUAAAmBqBJBqAhAABkAAHeAAHgAABaBqVPBqUnBqHXAAA4BqTHBqOBBqLJAAGwBqNhAACSAAAmBqSJBqRhAABkAACcAAAAAABaAAIQBqjHBqeBBqdnBqaJAAGwBqchAACSAAAmAAIQBqiJBqhhAABkAACcAAAAAABaBrSFBqnDAAAiBqpjAACmBq_HBqsnAABEBq6JBq5LBq0PBqxBAAFEBqzhAAFAAACcBq2BAAFEBq4hAAFAAACcAAFCBq-hBq9BAAC2AAEqAADyBrNJBrMLBrHPBrEhAAFABrGBAAFEAACcBrJBAAFEBrLhAAFAAACcAAFOBrRhBrQBAAC2AACOAAD4BsUHBr5nBrWDAAGuBr4LBrnJBrgPBrbhAAFABrdBAAIABrfjAACmAACcBrijAACmBrkBAAIABrmhAAFAAACcBrvPBrqjAACmBruhBrtBAACSAABgAAD0Br3fBryjAACmBr2hBr1BAACSAABgAAD0AABOAAACBr7jAACmBsNJBsMLBsFPBsEDBsBBAAAABsDhAAFAAAHeAAIQBsLDBsIBAAAABsKhAAFAAAHeAAIQAAFCBsThBsSBBsRDAAFUAAIQAABgAADyAABaBt7NBtEFBtDnBsuHBsbLAAAIBsdjAAIaBsnJBsgBAABgBsiDAAAiBskXAABsBsmhAADUAACcBspDAAAiBsthBssBAACSAAAAAAAmBswDAAAiBtCjBszLAAAIBs_PBs6BBs3JAABgBs5pAAJIAABqBs-JBs9hAADeAAFYAAAABtBfAAI2AAF0AAEoAABoBt6HBt5nBtmDBtVPBtKLAAAIBtMjAAE2BtSBBtPJAADGBtRhAACSAAAmBtUpAAHqAABqBtdBBtYJAADGBtafAAByBtchAACSAAGqBtffAAByBtlJBtiLAAAIBtkjAAE2AAHsAAFiBtoLAAAIBt4jBt1PBtwJBtthAADeBtvpAAJIAABqBt0BBtzhAACSAAC6AAAABt3fAAI2AAG4AACwAABoAABaBv1nBvWHBudFBuAjAAIaBucLBuTPBuEDAAAiBuMJBuHXAABsBuJBAAFEBuLhAAICAACcBuOXAABsBuShBuRBAACSAAEwAABkBuXJBuWXAABsAAEiBubhBuaXAABsAAEiAABkAACuBu1DBuyPBuvLBuoJBujXAAD6BulhAAFsBunBAAAAAAC2BuqfAAByBuuhButBAACSAABgAABkBuxjAAE2AACuBu0fAAByAABOBvVLBvKPBvFJBu6XAAEMBvEjBu9fAAEWBu_hAAAmBvDBBvCpAAB2AABqAAC2AACwBvJhBvIBAACSAABgAABkBvQJBvPjBvOfAAI2AABOAACwBvUhBvTBAACSAABgAABkAAACBvuPBvtFBvaDAAAiBvsjBvrLBvkJBvffAAEWBvhhAAAmBvjBAAFEAAFYBvmfAAEWBvqBBvphAAEmAABkAACOAAFOAAEoAABaBv0FBvzfBvyXAAG-AAEiAABOAABaAABoBzgDBxpjBv6lAACmBwsNBv9FAAAiBv_LAAAIBwVJBwOnBwHPBwEBAADGBwGhAADeAAC2BwNfBwKBAADGBwMhAADeAAC2AAC8BwUbBwRBAADGBwThAADeAAC2AABoBwlHBwYnAAE2BwkbBwfPBweBBwdhAACcAAGeAAHaBwjfBwiXAAIWAAAkAAC8AABoBwrbBwqBBwphAACcAAH8AAC4AABaBxMnBwvHAAE2BwxFAAAiBxLbBxKLBw_PBw6JBw3BAAAABw5hAAAmAAC2Bw-BBw9hAACcAABkAABgBxFBBxCJAAAABxEhAACcAABkBxJJBxIhAAAmAAC2AABgAADCAABaBxobBxPFAAAiBxnHBxmLBxbJBxUBAAAABxYPBxXhAAAmAAC2BxahAAAmAAC2BxhPBxgBBxfhAACcAABkAABgBxlhBxkBAACcAABgAABkAAIYAABEAABoBydLBxsFAAAiByAHBx_nBxwlAAGuBx2JBxzBAAAABx1hAAFsAAC2Bx4NAAAIBx-bBx9hBx8BAACSAABgAABkAADsAABABycbByblByENAAAIByQJByPnByMPByJhAAFAByLBAAAAAAA6ByOfAAB-AABQAABAByWPByVhByUBAAFUAABgAABeByafByZnAAB-AABAAABQAAE6AABaBzBlBzAnByhHAAGuByjFAAAiBy_NBy6PByvJByohAABkByubByrXAAA4BytBAADGAAA6AABaBy5BByyXAAA4By4bBy1fAAB-By3hAAFUAAAmAABaAAC4By-fBy9bAAB-AABaAAC8AADCAABABzfbBzEFAAAiBzeHBzdnBzYJBzXNBzQPBzLBAADGBzNXAAA4BzPpAAHqAAI4BzWfBzTBAADGBzVXAAIWAAAkAAC8AACuBzchBzbBAACSAAI-AAAmAABAAAE6AADsB3MHB2JnB0WFBzllAABEB0DNBzoLAAAIBz2PBzrjAAIaBzxJBzuBAABgBzwhAADUAACcBz1hBz0pAABmAAI4AAAmBz-JBz5jAAIaBz9fBz8XAABsAAAkAAC8B0CfB0BXAABsAAAkAAC8B0FjAAIaB0VLB0OJB0JBAAFEB0NbB0MhAAICAACcAADsB0UbB0TBB0ShAACSAABkAAEwAADsAACuB1MNB0xlB0qPB0bXAAA4B0djAACmB0jBB0gJAAGwB0ipAAFgAAI4B0phB0mJAABkB0oLAAAIAAAAAACcB0sLAAAIB0wfB0vbAAB-AACkAAC8B1LbB00LAAAIB1GJB0_PB0-pB05BAAB2B09hB08jAADeAACwAAC2AAHMB1FfB1ChAADQB1EXAAIWAAAkAAC8B1KBB1JhAACSAAC6AAAAAACkB2IbB1jlB1gPB1fLB1YJB1TBAAIAB1VjAACmB1XhAAFAAACcB1ajAACmB1eBB1dhAACSAAD0AABgAAACB1ifAAB-AACoB2HLB10PB1tBB1spB1pJAAB2B1rhAACSAABkAAHMB1zjB1yJB1xhAAAmAAC2AABgAACwB1-BB19pB14hAACSB18JB17XAAFeAAHOAABkAACyB2GJB2FpB2EhB2DjAAAmAACwAAC2AACyAABgAAACAACkB2NlB2MjAACmAABAB3LFB2uNB2tjB2SLAAAIB2sbB2fJB2WBAABgB2aPB2ZhAADeAAGiB2efB2dXAAIWAAAkAAC8B2lPB2kBB2jhAAEmAAGeAAAAB2rBB2qfB2pXAAIWAAAkAAC8AAAAAABoAABAB3KbB3JLB3IjB29PB24BB21JAAFEB23hAAEmAABkB28JB27hAAAmAAGiAAJCB3DBB3AJAAFEB3ChAAEmAABkB3HJB3GhAAAmAAGiAAJCAABAAAIYAABoAAHQAAAuCIFdCA2HB5dZB4AnB3TDAAAuB3fbB3WlAABoB3YFAABaB3cNB3bjAABAAACwB3ejAABAAACwB3hXAAA8B3_fB3kjAABAB3yPB3nLAAC8B3tNB3qlAAGWB3sFAABQAACwB3xlB3wFAABEAAACAACuB3-NB35lB32FAABEB34LAAIYAAG2B39FB38LAADCAAJAAACwAAAoAAB6B5clB4jFB4EbAABaB4GXAAA8B4aNB4ZfB4KPAABQB4MDAAAuB4OjAAE6B4UJB4RBAABgB4ThAABkAACcB4YBB4XhAAC2AADOAAEsAAB6B4ifB4hPB4eLAAC8B4gjAAE6AAFIAAAoAAB6B4lXAAA8B5FNB4sbB4pjAADsB4rDAAAuAAHCB5EfB49PB4wLAAC8B4yDAAAuB44hB41JAABkB43BAAGKAAAAB48BB47JAACMAAJEAAE0B4_DAAAuB5DjB5CLAACuAAG2AAHCAAB6B5bPB5YjB5JbAADsB5XfB5SJB5NLAAC8B5PhAABSB5RBAACMAAE0B5ULAAC8B5WDAAAuAAACAAB6B5aDAAAuAAHCAAAoAACCB8zbB7ElB5hFAABaB6TNB5knAABoB56DB5njAAEoB5rPB5qfAABOAAI2B5xJB5uBAACOB5whAABkAAE0B53BB50hAAFYB52LAAFOAAAmB55LAAFOAAHAB5-PB59fAABOAAGcB6EJB6BhAABkB6DBAACOAAE0B6OBB6NjB6ILAACuB6MfB6LXAAEyAAG2AAEWAAHCB6SLB6RjAACuAAHCAAAAB6VnAABoB6tDB6qPB6ZjAAEoB6jJB6iLB6dBAAAAB6fXAAEMB6hfAAF0AAI2AAFIB6pLB6ohB6nBAAFYAABgAADMAAFIB6sXAAFyAAAoB6_JB64PB63fB62LB6zhAAGqB61BAACMAAE0AAACAAGcB6-fB69XB68jAAEyAAHCAAAoAAEAB7DBB7ChAAFYAADMAABgB76NB7HFAABaB7lDB7knB7PJB7MhAADyB7OBAACOAAC2B7bPB7SLAAFOB7UjAAE2B7aBB7XXAAEiB7ZfAABOAAHmAAI-B7dLAAFOB7fjAAE2B7jfB7iXAAFyAAJAAAEWAACCB75fB7oPAABOB74nB7vJB7shAADQB7uBAACOAAC2B7zLB7yjAAFCAACwB73BB72hAACSAAC6AAAAAACCAAGcB8ynB79FAABaB8TDB8QPB8NLB8CXAAD6B8IJB8FBAAAAB8HhAAFsAAC2B8MhB8LBAACSAABgAABkB8PjAAE2AACuB8SXAAFyAAAoB8xLB8sJB8hXB8YBAAFeB8ghB8bPAADOB8ffB8ejAAAmAACwAAEAAAC2B8rPB8qfB8lBAACMB8phB8ojAAAmAACwAAC2AAGcAAAoB8whB8vBAACSAABgAABkAAACAACCB_PlB-QFB9lNB84nAABEB9kfB87PAABQB9PXB8-DAAFyB9ALAAHyB9IBB9DJAABgB9FhAAC2B9HjAAGYAAAmB9OJB9LhAABkB9NjAAGYAACcAAAAB9bJB9aLB9TDAAACB9VBAABgB9XhAABkB9ZjAACuAACcAAGIB9jLB9eDAAACB9iBB9hhAAC2AADOAAIkAAGIAAB6B95XB9oDAAFyB94LB9xJB9sBAAF6B9uhAAF2B9wjAAGYAACcB91hB90BAAC2AACWB93jAAGYAABcAAAWB-PPB-OfB-NLB9-DAAF0B-GJB-BBAACMB-DhAAF4B-FjAAHkAACcB-KhB-JBAAC2AACWB-MjAAHkAABcAAAWAAB6AAAoB_ODB_FNB-qLB-VnAAFuB-pfB-gBB-ZJAAAAB-bPAAF0B-dhAADWB-fXAAFyAADOB-iPAAF0B-ohB-lJAABkB-nXAAFyAAF-AAE0AAB6B_EfB-5BB-2PB-vnAAGWB-xJAACMB-zhAAGKB-1jAAGaAAAmB-4XAAFyAAGIB_DJB_APB-9nAAGWB-_hAABkAAE0B_CXAAFyAAGIAAFaAAB6B_NLB_IXAAFyB_MPB_LfAAF0AAB6AAAoAAAWAACkCA1fCAaNB_9FB_UPAABQB_qLB_XXAAHyB_hJB_aDAAACB_cBAABgB_ghB_fjAAAmAADsAAG0B_jDAAACB_phB_oBB_nnAACSAACCAAIkAAIgB_8XB_tDAAFyB_1BB_wJAABgB_0hB_znAACSAACCAAHcB_7hB_6JB_5nAADUAACCAAAAAAG0AAGICAZDCAMBCALnCAILCADJAAAACAFPAAF0CAHjAAE2AADsCAKjAAE2AADsAACCCAULCATnCAQPAAF0CASjAAE2AADsAACCCAYjCAXnAAE2AACCAADsAACkCA0LCAhDCAePAAF0CAgXAAFyAAAoCAtJCAoBCAlPAACMCAnXAAF6AAAoCAshCArjAAAmAADsAAG0CAzhCAyBCAxnAACSAACCAACWAABkAAAWAAB6CE0lCChbCA6nAABoCCgFCB3DCA-ZAACkCBgNCBBLAAACCBPhCBEJAABkCBGBAAC2CBMPCBJXAAEiCBLfAABOAAFSCBOXAAIyAAAGCBZPCBSXAAEiCBYBCBVJAABgCBXjAACwAAAmAACSCBbjAACwCBfJCBeBAABgAACSAAAmCBiXAAIyCB2PCBtBCBmjAACwCBqJCBpLAAAAAAFICBshAAC2AADMCB1JCBwjAACwCB0LCBzfAAG4AAI2AAFIAABwAAAoCCNNCB8ZCB7jAADsAAE2CCMfCB_PAABOCCFJCCChAABkCCEBAABgAACSCCLjCCILAACuCCKXAAEyAABIAAE2AAByCCfjCCQZAADsCCefCCdLCCYJCCVPAAHsCCXXAAEyAAAoCCaXAAEyCCcPAAHsAAAoAAASAAByAAE2AAAYCDlZCDkFCC_DCC-fCCnnAAHQCCvPCCqLAAC8CCsNAACoCCujAACwAAFICCxXAAA8CC9NCC4BCC1JAABgCC3hAAC2AADOCC8JCC7hAABkAACSAAAGAAAoAAB6CDBXAAA8CDdNCDMnCDLfCDGLAAIYCDIjAABACDKPAAGWAABIAAB6CDQLCDPjAACuAAE2CDcPCDXhCDUJAABkCDWBAAC2AAAACDbBCDaJAABgAAFsAACSAABICDjPCDifCDhLAAC8AAASAAB6AAAoAAAYCEzFCEyDCEJNCDqLAAACCD4JCDthAABkCD3fCDwBAABgCD2nCDzPAAGWCD1XAAGUAAGIAACSAAB6CEIBCEHfCD8hAAC2CECXCD_nAAGUCEBjAACwAAAmCEGPCEFjAACwAAAmAAGIAAB6AAGOCExLCEeJCETXCEOhAAC6CEQnAAGUCESBAAAAAACSCEdfCEWBAAAACEcPCEZhAAC6CEbnAAHWAACSAAAoAAB6CEmXCEhnAAGUCElhCEkBAAC2AADcAADMCEwfCEvPCEuBCErhAAC2CEtjAACwAABcAADcAAAoAAB6AAAWAAAUAAAYCIEnCFVZCE4jAABACE6XAAA8CFMPCFLDCFKFCFDNCFAbAACkCFCfAACoAAB6CFJLCFGfAAC8CFIbAACkAAB6AACuAAAYAADkCFUNCFTLCFSFCFRDAAACAADkAAAYAAJAAAAoCHLbCGUNCGTFCFuDCFbLAAACCFhJCFehAADyCFgBAABgAAFcCFpPCFkXAAEiCFmjAAIQCFofAABOAAHmCFrjAAIQCFtXAAIyAAJACGAPCF1hCFyJAADyCF0fAABOAADqCF_BCF4JAABgCF-LCF7XAAEMCF9fAABOAADqAAFwAAFcCGKhCGDJAADyCGHLCGGjAAFCAADkCGJBAAHeAAAACGSjCGNLAAFCCGRJCGQBAABgAAFcAAFwAADkAAAYCHKFCGpDCGYXAAIyCGoPCGhBCGcjAAIQCGgLCGffAAG4AAHmAACuCGjjAAIQCGnLCGmfAAG4AAHmAACuAAAoCHJLCG-hCGtBAAHeCG1PCG0JCGxXAADOCGzjAAAmAADkAADcCG9XCG8JCG7fCG6jAAAmAADkAADqAADcAAAoCHIJCHHBCHCXAAFkCHGPCHFfAAFiAADqAAAoAAFcAABkAAASAAAYCIDDCICfCHtLCHaBCHRJAAAACHVNCHUFAAACAAAYCHZhCHYjAACcAADsAABkCHshCHrFCHeNAAACCHqJCHlPCHiXAADOCHkjAAAmAADsCHpXCHojAAAmAADsAAAoAADcAAAYAAFcCIBNCH4BCH3jCHyhAACcCH2JCH1FAABgAAAYAAHcAADsCIAJCH_hCH-jCH9FAAD0AAAYAADsAAFcAAGOAAAWAAB6AAAUAACCCTvbCOcZCLPlCJiFCILDAACkCI1NCIknCIPHAABECIRfAAB-CITLAAAWCIjPCIcJCIXhAABkCIZBAABgCIbjAADsAACcCIiBCIfhAAC2CIhjAADsAAAmAAAAAAF0CImLAAAWCIojAADsCI0HCIvJCIsBAABgCIuhAABkAACcCIzBCIyhAAC2AAAmAAAAAAE2CI3jAADsCJPHCI6nAABECJKJCJJLCJCPCI_BAAFaCJBhAAHcAACcCJIXCJFBAAFaCJHfAAG-AAEAAAAoAAFICJOhCJNBAAC2AAEaAADMCJhLCJcJCJXPCJUhAAHcCJWBAAFaAACcCJbXCJafAAG-AAEAAAAoCJgBCJfhAAC2AAD2AADcAAASCKYNCKDnCKCHCJnDAAFqCJpfAAB-CJzJCJsLAAAWCJuBAAGwCJwhAABkCJyjAADsAACcCJ1LAAAWCKBBCJ8PCJ5hAACSCJ7jAADsAAAmCJ-hAACSCKAjAADsAAAmAAAAAAAYCKFjAADsCKXHCKILAAAWCKQJCKPDCKMBAACWCKOhAABkAAE0AAHCCKWBCKVDCKUhAAG0AAAmAAHCAAHAAAAYCLOHCKxnCKcDAAFqCKefAAB-CKwPCKpJCKoLCKjBAAIKCKlhAAHcCKnjAADsAACcAAACCKvBCKshAACSCKujAADsAAD0AABgAAEACKzjAADsCLHJCLGLCK9PCK8DCK5BAAAACK7hAAHcAAE0AAHCCLFXCLEDCLBBAAAACLDfAAG-AAEAAAHCAAAoAAFICLNhCLMBCLLDAAG0AAHCAABgAADMAAAYCMnNCL6FCLTLAAAWCL5nCLqHCLXjAAIwCLfJCLaBAABgCLcDAACkCLehAADUAACcCLhDAACkCLjXAAEQCLpPCLoBCLnhAACSAAAmAAAAAAJACLsDAACkCL4jCLzJCLwhAABcCLyBAABgAAFcCL3BCL2hAAEYAAFwAAAAAADkAACCCMmHCMlnCMQDCL_LAAAWCMBjAAE2CMHBCMEJAACWCMGhAACSAAAmCMPJCMKfAAByCMOPCMNpAAIuAAEUAAI6AAI-CMSLAAAWCMkjCMfJCMWhAABcCMeBCMZXAAJGCMdPCMcpAAB2AAEUAAG2AAC2CMjBCMihAACSAAC6AAAAAACwAACCAAAYCOJPCOInCNtHCNmLCNDFCMuDAACkCMwfAAEOCM6JCMzBAAFaCM1XAAEMCM3jAAIwCM5pAAESAAEUCNChCM9BAACSCM_XAAEMCNBjAAIwAAEwAABkCNTDCNMJCNHXAAD6CNJhAAFsCNLBAAAAAAC2CNOfAAByCNShCNRBAACSAABgAABkCNhJCNWXAAEMCNgjCNZfAAEWCNbhAAAmCNfBCNepAAB2AAEUAAC2AACwCNlhCNkBAACSAABgAABkCNsjCNpDAAE2CNrFAAIwAAACAACuCOHFCOELCN7JCNyBAAFaCN6hCN1XAADOCN3jAAAmCN5DAACkAADkAAFcCODBCOChCN_jAAEYCOBDAACkAADkAABkAADcCOGDAACkAAASAAAYAACCCOTHCOSnCORXCOOFAAEQCOQfAAG-AAEAAAAoAACCCObFCOaXCOZnCOYfAAG-AAEAAACCAAAoAAAYCSCFCP1lCPCNCOvnCOsDCOjLAAACCOpPCOmjAACwCOopAAFgAAI4COrfAAB-AAC8COuHAABEAAAuCPBjCOyDAACwCO0LAACuCPAHCO7JCO4BAABgCO6hAABkAAGiCO_BCO-hAAC2AAGeAAAAAAAuAABACP0LCPdDCPGjAACwCPcnCPJXAAGUCPbPCPUJCPNHAABECPPBAAAACPRfAAB-CPThAAC6AAA6CPahCPXHAABECPZBAAC2AACIAAAqAAAoAABACPzHCPgnAABECPyjCPtJCPkBAAI-CPoPCPnhAAAmAAGiCPsXCPrfAAEyAAEAAAAoCPxBCPwhAAC2AADMAAIqAABAAAAuAAA0CQvNCQujCQNDCP6LAAACCQEJCQDnCP-hAAD0CQABAABgCQCHAAE2AAFcAACCCQMhCQHBAACcCQLHCQKnAAE2AACCAAC4AAI8CQtHCQsnCQVJCQShAADUCQUBAABgAAIoCQnLCQYXAAIcCQgBCQbhAACSCQfPCQepAABmAAEUAAIgCQmPCQlhCQkpAABmAAEUAACgAAIeCQrhCQqBAACSAAAAAAI8AACCAAAuAAA-CSBLCSAjCRbPCRKJCQ9DCQ8nCQ3HAAE2CQ5BAAAACQ7hAAAmAAFcAACCCQ_hAAAmCRJBCRIHCRHnCREXAAEMCRGpAAB2AAEUAACCAAAuAAIoCRUBCRThCRODAACcCRSHCRRnAACSAACCAAAuAABkCRaDCRZHCRYnAAE2AACCAADcAAIqCR_nCRwJCRnDCRghAAAmCRmXCRjBAAAACRlHAAE2AAFcAAAoCRphAAAmCRvBCRuXCRtHAAFeAAAuAAAoAAIoCR4BCR3hCR0DAACcCR2HAACSAAAuAABkCR-XCR9DCR8HAAE2AADcAAIqAAAoAACCAAA-AAA0CTuDCTtHCS-nCSnLCSIjAAE2CSmlCSLNAAFuCSZPCSUJCSPBAAAACSRXAAD6CSThAAFsAABCCSYhCSXBAACSAABgAAAqCShJCScBAAAACSgXCSffAAB-AAEAAAAoCSlhCSkBAACSAABgAAAqAAA-CSpjAAE2CS9lCS8NCS5PCSyJCSvhAABkCSxBAAGwAABCCS4BCS1fAAB-CS3hAACSAAAmAAGgCS7fAAB-AAC8AAA0AAA-CTsjCTdLCTclCTDNAACuCTPJCTGBAAAACTKPCTJhAAAmAAE0CTOXCTNfAAEyAAEAAAAoCTVPCTUhCTTBAACcAABgAADMCTbXCTaBCTZhAACcAADMAABgAAAoAACCCTrNCTqlCTlJCTiBAAEwCTkhAABkAAE0CTpBCTohAACcAAGeAAGgAACCAAA0AABAAAAYAAIiAAAaCuyTCm_ZCbIdCXZDCVejCUXFCT4lAACwCUKNCT7bAACkCT9HAAAuCUFPCUAXAAA4CUCfAACoCUEnAABAAAB-CUHLAAACCUJXAACEAAAMCUMnAABACUWLCUTPCUQfAAC8CUSbAACkAAB-CUVXAACEAAEkAACACUZnAABACU7LCUiNCUdbAAAWCUflAACuCUhHAAAuAABECUkHAAAuCU6lCUnbAADsCUxJCUsPCUrfAAC8AABKCUuhAAAmCUwBAAAAAACSCU5fCU0PAAC8CU4BCU3XAAHmAAAEAABgAABKAABECU9HAAAuCVdNCVYJCVJbCVCXAAAsCVIPCVFhAABcCVHBAACWAACSAAAMCVXlCVQXCVNBAACQCVPhAAAwAACSCVWPCVThAABkCVVBAAEwAACSAAAMAABECVcBCVbhAACcAABMAAAcAACGCWaLCVvFCViNAAACCVmlCVlnAAHQAACeCVoXAACECVuPCVrfAAC8CVtbAACkAACqAAC-CVxHAAAuCWZlCV4NCV1bAAAWCV3nAAIYAACeCWKJCV_bCV8hAAHcCV-nAABoAACeCWDPCWCfAAC8AABKCWJnCWGhAAGeCWIBAAAAAACYAACeCWYhCWPbCWOBAAG0AABgCWXBCWUPCWTfAAC8AABKCWWnAAGiAACeAABgAAEEAACaCXGlCWfFCWenAAHQAACeCWhHAAAuCXFNCW2PCWnbCWmnAABoAACeCW1nCWuBCWrJAAJCCWthAAGiAAAmCW0JCWxXAAA4CWzfAAGWAABKAAAcAACeCXEXCW5bAAAsCW_hCW8BAACgCW-JAABkAAAcCXDJCXCBAACQAACYAAAmAAAMAACGCXYNCXNXCXKFAACECXMHAAAuAACaCXXPCXUFCXRbAACkCXTfAACoAACqCXWHAAAuAACaAAAMAACuCZdjCYmLCX1bCXeNAAAWCXglAADsCXinAABACX0FCXtBCXqPCXnfAAC8CXpHAABaAAAOCXsHAABaAAAOCXxPCXwHAABaAAAOCXzXAAAsAAEkAAGSCX3nAABACYPlCYOHCX7FAAE6CX9NAACuCYHJCYGfCYBPAAC8CYDhAAAmCYFBAAC4AACKAABYCYNfCYKPAAC8CYMXAAHmAADEAABYAAAOCYlFCYUNCYTHAADCAAAOCYYPCYXfAAC8AAB-CYgBCYfHCYcJAAC4CYehAAA6AABkAAAOCYkJCYjhAAAmAACKAAEeAAGSCYonAABACZcHCZFlCYsbAADsCYuFAAE6CZENCY1hCYyJAABkCY0BAAA6AAAACY7XCY6BCY5fAAHmAABYAACKCZDPCZCBCZBJCZAfAACMAABYAABMAACKAAAMAAACCZbNCZaFCZXPCZKbAABaCZQJCZNhAABeCZPBAABgAACKCZWBCZTXAAAyCZVfAABQAAB-AAAACZZXAAAyAAAMAAGSAACAAAAOCaZLCaYHCZvFCZiNAADCCZunCZlbAABaCZnlAABECZpXAAAyCZtfCZsPAAC8AAC-AACqAACeCaXlCZ8bCZzNAAAWCZ3JCZ2nAABoAACeCZ7hCZ6nAABoAACeAAD0CaANCZ_nAAIYAACeCaMJCaDBAAC4CaLhCaIPCaHfAAC8AABYCaKXAADAAADEAACcCaWhCaVfCaQPAAC8CaUBCaTnAACSAACeAABgAABYAAD0AACwAAAOCbHHCa6lCa5nCaebAABoCagFAABECa4NCatPCaoBCalJAAGwCanfAAGWAABYCashCarJAABkAAAAAACcCazJCawBAAGwCayhAABkAACcCa3hCa2BAACSAAAAAAAmAAACAACeCbGNCbFFCa-XAAAyCbEPCbBbAABaCbDfAABQAACqAAAMAACwAACuAAAOChgbCelDCc0jCbNlAADsCcDLCbQNAAAWCbonCbTHAAE2CbVFAACkCblPCbeJCbZfAAEWCbbBAAAACbdhAAAmAAC2CbgfAAEWCbkBCbjhAACcAABkAABgCbnfAAI2AABQCbqFAACkCb2PCbxJCbuhAAAmCbwBAAAAAAC2Cb1BCb0hAACcAABkAABgCcCHCb9JCb6BAAAACb8hAAAmAAC2CcBhCcABAACcAABgAABkAABECchnCcGHAAE2CcIFAACkCcgNCcTJCcMfAAI2CcSPCcPBAACWCcRhAABcAAC2AAB0CcZXCcWfAAIWCcYPAAA4AAB0CcfPCceBCcdhAACcAAF2AAAcAAAMAACGCczNCcqJCclFAACkCcnhAABcCcpBAACWAAC2CcuBCcthAACcAABMCcyHCcxFAACkAAHYAAAcAACACduLCdtnCdWHCc5lAAFqCc7FAACkCdHJCc-BAAAACdEPCdBfAAByCdDhAAFsAAC2CdGhAAFsAAC2CdJNAAAWCdRPCdMfAAByCdQBCdPhAACSAABkAABgCdVhCdUBAACSAABgAABkCdYFAACkCdaNAAAWCdslCddfAAB-CdlJCdkPCdhhAAHcCdjBAAAAAACYAABQCdrPCdqBCdphAAG0AAEEAABgAABQAACaAACeCeKlCeJnCdyHAAFqCeGPCeDNCd2fAAB-Cd8BCd5JAACWCd7hAAG0AAAmCeCJCd_XAAA4CeBhAABkAACYAAAcCeFFAACkAACGCeIfAAB-AAB0AACeCekNCeNFAACkCejHCeinCedPCeWBCeTJAACWCeVhAACSAAAmCecJCeZXAAA4CebpAAIuAAC0AAI-CehXCegfAAByAAB0AAAMAACeAACaAACuChfHCgynCfPlCeqjAADsCe6LCetNAAAWCevFAABECe1JCeyBAAIKCe0hAAHcAACcCe5hCe4BAACSAABgAAD0CfKPCfHNCfCJCe_BAAGwCfBhAABkAACcCfEXAAA4CfGpAAFgAAC0CfJFAABEAAACCfOXCfNfAAB-AAB0AAAMCf1FCfSjAAIwCfkLCfVNAAAWCfdBCfYXAABsCfcPCfbpAAESAAC0AAC-CfhPCfgpAAESAAC0CfjXAABsAAC-Cf0NCfnXAABsCfzPCfuBCfrJAABgCfthAACSAAAmCfyhCfxJAADUAAAAAACcAAAMAACuCgXNCgWjCf5LAAAWCgHXCf8fAAIWCgChCf_JAABcCgBBAACSAAAACgGBCgFJAABwAAC6AAC2CgVPCgOhCgLJAABcCgNBAACSAAAACgUBCgTJCgSpAAB2AAGMAAC6AAC2AAAMAACwCgxLCgwjCgrBCgchAACSCgiXCgffAAIWCghJAAGQAABkCgqPCglfAAEWCgpJCgopAAB2AAGMAABkAADECgvJCguhAAAmAAC2AABgAACwAAACCg2lCg1jAADsAACeChINChHFCg6LAAAWChGjChBhCg-JAABcChABAAEYAAAAChFBChEJAABgAABMAACKAACeAAGSCheLChdFChWBChVjChOJAAFaChSPChRhAAEYAABkChUhAAEYAABkAACeChcJChbhChajAAAmAACeAACKAAEeAAGSAACAAAAOClelCjxNCigFCiNDCiKnChnLAAACChpHAABECh_PChsjAACwCh2JChvXAAA4ChxfAAGWChzBAABgCh1hAABkAACYCh-BCh5fAAGWCh7XAAA4Ch9hAAC2AAAmAAAcCiBjAACwCiFJCiEfAAHSAAB0CiJBCiIfAAHSAAB0AAAcCiMjAACwAACeCifHCiQnAABECiejCiTLAACuCiZhCiWJAABkCiYBAAC2AAAACidBCicJAABgAABMAACKAACeAAAOCjwDCjHjCikLAACuCi0PCipnCioHAAE2AABaCivBCisJAAEwCiuhAACcAABMCizJCiyhAABkAAHeAAHiCjABCi_HCi4nAAE2Ci-XCi7JAAEwCi9fAAHmAAB0AAAMAABaCjGJCjFfCjEXAAHmAAAMAAB0AAHiCjvnCjuHCjfPCjMLAAFuCjWJCjPXAAA4CjRBAAGwCjTfAAByCjVhAABkAAFoCjYXAAA4CjeBCjbfAAByCjdhAACSAAAmAAFkCjhLAAFuCjpJCjoXCjlBAABwCjnfAAByAAB0AAAMCjtXCjsfAAByAAB0AAAMAABaAACeAABuCklFCkkLCkLDCj2jAACwCkKnCkHPCj6fAAEWCj8HAABECkCJCj_hAAC6CkBBAAAAAACYCkGhCkFBAAC2AACOAADgCkJfAAHSAABOAACeCkfjCkWJCkPhAAAmCkVHCkSnAABECkUBAAI-AACKAAAOCkeBCkZhAAC2CkdnCkcHAABEAAAOAADyAAE4CkjHCkinAABEAACeAAAOAAH-CldDClcHClbLClAnCk1PCksjAAE2CkwJCkvpAAD8AAC0Ck0hCkzBAACSAABgAAEICk3jAAE2Ck7JCk6fAAByAABOCk_hCk-BAACSAABgAAEIClOJClNjClIPClFhAAAmClHBAAAAAAHeClKBAAAAClMhAAAmAAHeAACeClahClVPClUjClTBAACcAABgAACeClZjClYBAACcAABgAACeAADyAAH-AABaAABuCm-jCm9nCmOHCljDAAE2CmNFCl4NClrJClohAADUClqBAABgAAGkClvPClupAABmAABqClxXAABsCl3LCl2hCl1BAACSAADIAAGsAAAMCmMLCl_hCl8JAAAmCl-BAACSAAE4CmLJCmIPCmHBCmEfAAEWCmGpAAB2AABqAAGkCmKXAABsAAEiAABkAAH-AABuCm8DCmlLCmkFCmTNAAACCmfJCmaPCmXhAAAmCmZBAAAAAAFYCmcBAAAACmehAAAmAAFYCmjBCmihAACcAABkAACOAABaCm7NCm2JCm1FCmuPCmrhAAD0CmtBAABgAAFYCmwBAABgCm0XCmzfAAI2AAB0AAAMAABaCm6BCm5hAACcAAH0AAAcAAH-AAAOAABoAAEKCuxdCqwbCqvfCnEXAAAsCo8PCnxlCnInAABoCnaHCnLNAABOCnZjCnOFAABaCnQDAAEoCnWJCnThAAGqCnVBAACMAACKCnYLAAHsAAACAACeCnwjCndLAAHsCnnJCngNAABOCnmFCnjBAAFiCnlDAACwAAAOAACGCnvBCnqNAABOCnuFCntDAACwAAAOAACGAAAcAACeCnzNAABOCoRFCn-LCn3DAAG4Cn7BCn6HAABaAAAOCn9HAABaAAAOCoQnCoHBCoCHAABaCoGjCoFDAAIQAAAOAACuCoLDCoKjAAIQAACuCoPJCoOHAABaAAAOAAAAAACACopDCoiLCoVHAAF0CohjCocBCoZJAAAACobhAACcAABkCogJCofhAAAmAAC2AABgAACaCooHConjComnAAE2AACAAACuAACGCo7nCo6LCo5jCo0BCozHCowJAACMCoyhAACSAABkAAAOCo4JCo3hAAAmAAC2AABgAACwAAACAAGSCp0nCo_lAABoCpzLCpiNCpTJCpEhAADQCpMDCpHjAAFCCpJBAAAACpLFAAACAAC2CpOjAAFCCpSBCpRFAABgAACwAACcCpbDCpWjAAFCCpYHAAFOCpaFAAACAACaCpdjAAFCCphHCpgFAABaAACwAAAOCpyjCppDCpmFAAIQCpoHAAE2AAAECpxFCpuBCptHAABaAAAOCpwHAABaAAAOAADEAAC-AAAMCqSHCqJlCqIjCqHLCp6DAAEoCqAhCp9JAAAmCp_BAAFYAADICqGBCqDFAABaCqFNAACuAADEAACKAAAMAACeCqRNCqMFAABaCqQDCqPLAAFOAAAMAAGSAAEkCquLCqtDCqsjCqhlCqcJCqZNAACuCqbFAACwAAAECqgBCqfhAACcAADOAAAGCqrNCqmJCqlFAAACAABECqqBCqpFAAACAABEAAAGAAEkAACeAAAOAAAMAAFKCuwfCthHCsanCrvNCrEPCq3FAABQCq5lAAGWCrDDCrABCq9JAACMCq_jAAE2AADsCrCjAAE2AADsAACkCrYFCrHXAAAyCrJlAABECrXLCrMDAAACCrShCrPJAADUCrRBAACSAADICrWBCrVJAABgAAImAAG0AAAMCruDCrbjAAE2CrfLCrelAAFuAADsCrpJCroXCrjBAABwCrnhCrmlAABkAADsAAEYAAAMCrthCrsBAACSAAFaAAAmAACkCsZLCsEDCrzPAAF0Cr1jAAE2CsDXCr4FAAAyCr-hCr7BAACSCr9JAAFsAABgCsCBCsBJAAAAAABcAAEYAAIsCsYFCsHlAABECsJXAAAyCsRBCsQPCsNJAACMCsPhAACSAABkAAIsCsXJCsWhCsVjAAAmAADsAAG0AACWAACkAAAWCtglCs9NCsmFCsfPAABQCsljCsiLAACuCskXAAAyAAAMAACeCs8jCs7DCsqLAACuCssPAAGaCs0JCsvBAAEwCszXCsyhAABkAAIIAAAMCs6XCs5BCs4hAACcAABMAAFaAAAMAACkAACeCtPFCtOjCtNLCtCDAACwCtIJCtFBAAI-CtHhAAAmAACKCtMBCtLhAAC2AAIMAACWAAAWAACeCtfDCteLCtdjCtYJCtVBAAAACtXhAAAmAAIICtchCtbBAACcAABgAAIMAACeAAAWAACkAAIGCuvFCuKlCuJDCt6NCtnjAACwCtpLAAACCttPCtsnAAGWAACeCtzJCtwBAABgCtyhAABkAACYCt5XCt4hCt3BAAC2AAAcAAAmAAAMCt8jAACwCuILCuDJCuAhAAC6CuCBAAAAAACYCuHhCuGBAAC2AAHGAABcAAAWAAAOCucNCubDCuajCuPLAAACCuVJCuSBAABgCuUhAAD0AAHECuZBCuYhAACcAAHcAAAcAADsAAAOCuunCutLCusjCunBCumDCujJAAAACulhAACcAABkAAAOCurJCuqhAAAmAAHEAAHGAADsAAAWAAIGAAAeAAFKAAAgCxClCwFbCveNCvJdCu4nAABoCvCFCu_DCu8ZAACkCu-jAACwAACeCvBHAABaAAAOCvIHCvHjCvGDAAEoAAAiAACeAAAYCvdZCvUFCvNDAACkCvPjAADsCvTnCvSHAABEAAAOAACeCvanCvZHCvYDAAFqAAAiAAAYCvcjAADsAACeAAAgCv0FCvpZCviDAACkCvkjAADsCvoHCvnnAABEAACeAAAOCvzdCvsnAABoCvyjCvvHAABaCvxDAACwAAAOAACeAAAgCwEHCwDDCv8ZCv5nAAFqCv7jAADsAACeCwCdCv_nAABoCwBjAAEoAACeAAAgAAAiAAAYCw5FCwYNCwXZCwWdCwPDCwMnAAHQCwOjAACwAACeCwVHCwSnAABECwUjAAE6AACeAAAOAAAaAAAQCw4dCw3ZCwiDCwhfCwenAAHQCwgjAACwAACeAAB6Cw2LCwrjCwqfCwnPAAC8CwpHAAE6AAAOAAB6CwxJCwwnCwvHAABEAAAOAACeCw1hCw0BAAC2AADGAADeAAAIAAAQAAAaCxBdCxAZCw_HCw-DAAAuAAAiAAAYAAAQAAAaCyGjCxVZCxUnCxHdAABACxTbCxOHCxLDAAE2CxNFAAIwAAAiCxSFCxRDAACkAAAOAAAYAAAaAACCCyFdCyEbCx1NCxuFCxbHAABaCxtDCxeLAAACCxiJCxhnAAIQAACCCxoPCxnBCxmhAACcAAFAAAAcCxsBCxrhAACcAAFAAAAcAAAOCx0DCxzHCxynAAE2AACCAAAYAAAiCyDLCx-DCx9nCx6HAAE2Cx8FAAIQAAAYAACCCyCFCyBHAABaAAAOAAAiAAAIAAAQAAAgAACm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2751
