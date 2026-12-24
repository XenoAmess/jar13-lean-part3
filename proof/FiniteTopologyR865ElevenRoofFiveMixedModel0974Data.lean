module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0974

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1344, 1728, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 260, 296, 304, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [65], [130], [132], [257], [514], [260], [68], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3180, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18540, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨937, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨33900, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50025, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34057, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨773, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨62297, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,8), (2,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58121, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨12294, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨53258, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨19040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨246634, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨442474, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328448, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨208901, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨15765, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨16016, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346464, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨25861, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨42245, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨3337, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3475, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42496, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨3734, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3596, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨526426, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526944, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨413792, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨237717, ⟨[(0,6), (2,6), (1,7), (4,7), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1155077, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨12444, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨37008, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26636, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36874, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26774, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨431200, ⟨[(3,5), (4,5), (2,7), (3,7), (1,9), (4,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨22672, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396394, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1966186, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57494, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37968, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨1572954, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨26784, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610307, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114277, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨592037, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3162, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591365, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨435280, ⟨[(3,5), (4,5), (1,7), (3,7), (2,9), (4,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨22022, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨22694, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610357, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨434186, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨591881, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42080, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨218629, ⟨[(0,6), (2,6), (2,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨219145, ⟨[(3,5), (4,5), (0,6), (4,6), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22172, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨349699, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨557164, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592019, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22538, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22186, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨24662, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨42070, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨565334, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨41110, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591529, ⟨[(0,6), (4,6), (2,7), (4,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨565344, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨610457, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨26682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57402, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨41018, ⟨[(1,6), (4,6), (1,7), (2,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217189, ⟨[(0,6), (2,6), (2,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨589925, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨20582, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨217289, ⟨[(0,6), (4,6), (3,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨20682, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨657552, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330249, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330857, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨589907, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨327731, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199769, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215637, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1180752, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592389, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12458, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1134645, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨626741, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393386, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1331248, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39472, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨823344, ⟨[(3,5), (4,5), (1,7), (2,7), (1,9), (4,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨362131, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨330387, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114259, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨385033, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨340121, ⟨[(0,6), (4,6), (1,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1134595, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (0,8), (3,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨1347632, ⟨[(1,7), (2,7), (1,9), (4,9), (2,10), (4,10)], [130]⟩⟩,
  .edge ⟨1216512, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨430240, ⟨[(2,7), (4,7), (1,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨369920, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨197546, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨218368, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨250784, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34464, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨331020, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54179, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199946, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050272, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨623520, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1481, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨2313, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393372, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨22064, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨209664, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨602960, ⟨[(1,7), (3,7), (0,8), (2,8), (1,9), (2,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1639328, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591104, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨590688, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨14755, ⟨[(0,6), (1,6), (2,7), (4,7), (0,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215376, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨669184, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (1,6), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨604323, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1650851, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨603651, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨22787, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨197424, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨38147, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨788992, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨199996, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798800, ⟨[(1,7), (3,7), (1,9), (2,9), (2,10), (3,10)], [130]⟩⟩,
  .edge ⟨34316, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39171, ⟨[(0,6), (1,6), (0,8), (4,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨370944, ⟨[(0,8), (4,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨217952, ⟨[(2,7), (3,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨339971, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨788492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657418, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14992, ⟨[(1,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365667, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨367107, ⟨[(0,6), (1,6), (2,8), (4,8), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨348259, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨602211, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨667744, ⟨[(2,7), (3,7), (1,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨806918, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨787717, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨197968, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1363, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨819, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨21347, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨13667, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨788630, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨13209, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨197990, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197382, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨210272, ⟨[(2,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨212073, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15882, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14026, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨209065, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨211465, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212236, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1716236, ⟨[(3,5), (4,5), (2,6), (4,6), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1585244, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396810, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13653, ⟨[(0,6), (2,6), (1,7), (3,7), (0,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨13904, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨3642, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨668933, ⟨[(0,6), (2,6), (0,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨331066, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨667852, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨688138, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656793, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨34195, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2451, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656643, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨200080, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115392, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨396944, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨343440, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312256, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨18789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨394137, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1312005, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨396693, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573737, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393987, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨786518, ⟨[(1,6), (2,6), (1,7), (3,7), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨329046, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨19030, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨197532, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨394832, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨614451, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨413900, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨395920, ⟨[(1,7), (4,7), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨432640, ⟨[(2,8), (4,8), (1,9), (4,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨25907, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨42291, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨218060, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨786636, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787401, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨33984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34213, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622757, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38197, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨1180981, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨656693, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22837, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨1181232, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨657968, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨656944, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨626691, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨657574, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602197, ⟨[(0,6), (2,6), (1,7), (3,7), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨26885, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (4,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26025, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614569, ⟨[(0,6), (4,6), (2,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨346217, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656902, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨43269, ⟨[(0,6), (2,6), (0,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨238346, ⟨[(1,6), (4,6), (0,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨349446, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨341328, ⟨[(1,7), (3,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨343129, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15452, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199056, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨222032, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨41737, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25545, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1703946, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787763, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨37990, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "Bm-NAivnAMYPAEBLAAGfAAByAAIXAABSABsHAALlAAD6AA1BAAOhAADqAAiTAARVAAAsAATRAAAQAAhbAAeZAAXFAABsAAZdAACuAAbDAAEQAAdjAAGWAADaAAgpAAB0AAHcAAE8AA0bAArZAAmFAABsAAoDAAEQAAqjAAGWAADaAAtpAAB0AAzjAAyVAAxRAAFSAAAyAAHiAAE4AACSABjbAA-ZAA5FAABsAA7jAAGWAA9DAAEQAADaABApAAB0ABijABPTABEVAAAsABKRABHhAAFiABJFAABsAAA4ABODABNFAABsAAHoAAF2ABbDABSFAABsABUJAAAOABaRABZVABYhAAFgAAA4AAHiAAAcABhRABghABfVAAFgAAHiAAGQAAGAAAE4ABrTABmFAABsABqRABphAAFiAAA4AAI8AACSADubACzZABwdAACuACCVABzTAAAsAB1lAAD6ACBFAB8BAB5hAADmAB7RAAGoAAAyACAhAB_RAAFgAAFUAAD2AAEEACElAAD6ACeFACRBACIhAADmACKDAAAkACMjAAGWACQRACPTAAAcAAHCAAFKACdRACaTACVhAAFiACXDAAAkACZjAAGWAABcACcpAAB0AAHiAAAYACyTACpRACihAAFiACoBAClDAAFqACnjAAGWAADaAAA4ACxBACwhACtDAAGUACvjAAGWAADaAAFGAAAYAABQAC1dAACuADtDADIVAC5TAAAsAC7lAAD6ADDBADCjAC_hAABcADBRAAHYAAAyAAIGADHhADGRAAFgAAFUAAD2ADKpAAB0ADsjADhFADYBADPhAABcADRlAADaADTJAAAAADXRADWTAAAcAAHiAAHcADgRADblAADaADfTADehAAFiAAEeAAHiAAAYADrTADmRADllAAD6AAHqADqBADphAABcAAHcAAAYAABQAACsAAAmAEATADxlAAD6AD_FAD6BAD1hAADmAD3VAAAsAD5RAAAcAAE8AD-hAD9RAAFiAAFUAAI4AADGAACSAGzJAEEXAABSAEGfAAByAE-HAEJjAAD8AE7ZAESbAENDAAAOAEPlAAF8AERFAABoAADaAEUDAAAOAE6TAEplAEiBAEZFAAIOAEbhAADqAEdVAAC-AEfpAAB0AEhRAAIQAAHcAEkFAAIOAEoRAEnhAAAyAABcAAI8AExBAEshAADqAEwRAEvFAAAcAADaAAGCAE5FAE0dAAAiAE4hAE3pAAB0AAEsAABcAADaAACSAE9pAAB0AAE4AGCbAF7ZAFClAAF8AFSVAFFTAAHGAFRFAFMBAFJhAAIsAFLRAAHEAAAyAFQhAFPRAAFgAAFUAAD2AAEEAFuFAFhBAFWhAAIsAFYdAAAiAFeRAFbTAAAcAFdpAAB0AAHiAFgpAAB0AAHcAFtRAFkdAAAiAFqTAFnhAAFcAFppAAB0AAEeAFspAAB0AAHiAAAYAF6TAF1RAFyhAAFcAF0pAAB0AAHqAF5BAF4pAAB0AAHqAAAYAABQAGBDAF-jAAD8AGApAAB0AAE4AAB2AGyFAGxTAGeDAGHVAAHyAGPBAGKhAAD-AGMlAAH0AGORAAAcAAE8AGdRAGSlAAH0AGUpAAB0AGchAGXjAAD8AGbZAGadAAAiAAEsAAA2AAEeAAAYAGwZAGhjAAD8AGvlAGqBAGlVAAC-AGnRAAAcAGphAAA4AAFKAGuRAGthAAAyAABcAAFUAACiAAB2AACSAADGAG1fAAByAG3XAABSAJfHAJAZAHJFAG8lAAIOAHIjAG_bAAHOAHBdAACqAHHTAHEVAAH8AHGpAAB0AAEsAACSAABmAH_BAHMhAADqAHqTAHblAHQVAAC-AHWdAHTpAABiAHVRAAIQAAHcAHYRAAIQAHapAAB0AAHcAHpDAHedAADyAHmbAHhVAAG2AHjpAAB0AHlRAAFqAAHcAHopAAB0AAEsAAAAAH4jAHtdAACqAH3bAHwpAAB0AHylAAA2AH2RAH1VAAFSAAHiAAAyAACSAH-RAH7VAAFSAH9pAAB0AAIiAAF0AIxbAIYjAIDdAACqAIFlAAA2AIXDAIIpAAB0AIQTAILVAAFoAIPRAIOhAAFaAAA4AAHoAIWRAIVVAIUhAAFgAAA4AAHiAAAcAAAAAIwlAIjTAIcVAAC-AIepAAB0AIihAIhRAAAyAAIcAACkAIvRAImpAAB0AIuDAIpdAADkAItVAIshAAFgAACkAAIiAAAAAAAcAABmAI_RAI0pAAB0AI-hAI9TAI4lAAAyAI8dAI7jAACqAABmAAEsAACSAABkAAI8AJCpAAB0AJelAJdTAJGFAAIOAJQBAJJRAAIQAJPbAJMVAAC-AJOhAADqAAHcAAAoAJYRAJThAAAyAJXbAJWdAADkAAEUAAAoAJcbAJbdAADkAAIgAAAoAAEgAAE2ALrbALSZAKxFAKSBAJ7jAJmdAACqAJoDAAAkAJyVAJrRAAHKAJtTAAFoAJvhAAA0AJxlAAA2AAAyAJ0hAAA0AJ6TAJ3RAAAcAJ5lAAA2AAHMAAHIAKRlAJ-dAADkAKITAKBVAAC-AKDRAAAcAKFhAAA4AKHDAAAkAAFKAKKhAAA4AKQRAKNVAAGaAKPDAAAkAAHIAAF0AABmAKkjAKVdAACqAKjRAKehAKZTAAFaAKbVAAFgAKdDAAAkAAHIAKglAAA2AKiDAAAkAAECAAFUAKwRAKvlAKopAAB0AKuhAKrVAAFgAKtTAAAyAAIiAAEeAABmAAFUALRTALMlAK1VAAC-ALBRAK4dAADkAK6hAAAyAK-BAK9DAAFqAAAAALAjAAA2AACkALLBALEdAADkALKDALHhAAGGALJjAAA2AAF6AAAAAAAYALQjALPpAAB0AAHqAABmAAEEALqDALVpAAB0ALplALoTALjBALijALbFAADaALdRAAHwALfVAAC-ALhhAABcAAHcAAE4ALnRALmhAAAyAAEeAAFUAAEgAAE2AAB2AMXDAMWFAMVTAMClALxVAAC-AL5BAL0hAAA4AL2pAAB0AL4RAAAcAAHcAMBRAL8pAAB0AMAZAL_hAAAyAAEeAAAoAAAYAMEpAAB0AMUZAMNBAMKhAMJjAABcAABmAMMRAAAcAAGCAMThAMSRAMRjAAGuAABmAAFUAAEeAAAoAACSAADGAADgAWsLAP3JAMcjAAD8ANuZAM7DAMgFAAAAAMifAACKAMkbAAAoAM6HAMnXAABWAMxBAMwTAMrhAAD-AMtRAAGgAMvlAAD6AAGCAACSAM5RAM4TAM1hAAFiAM3lAAD6AAA4AACSAAI8AADGAM9lAAD6ANtFANAfAACKANCbAAAoANaTANRhANGBAADmANIXAABYANKRAAFiANQHANNdAAAiANPpAAEoAAEsAACiANZHANUXAABYANYRANXBAAAcAABcAAGCAACiANkhANdBAADmANjHANiVANhRAAFgAAHwAABMAACiANsHANrRANqVANpXAAACAACSAABMAAAyAACiAADaAPGDANxFAAAAAODHAN0XAABWAN8bAN3fAADWAN5lAAD6AN7pAACIAAE4AOABAN_lAAD6AAA2AOClAAD6AAA2AO1bAOYTAOHVAAAsAOJlAAD6AORBAOMhAAD-AOORAAGgAOQXAABYAAFGAOTXAABYAOXRAOWhAAFiAAA4AABIAOalAAD6AOsBAOjVAOeRAAGeAOgfAACwAOihAAD-AAAyAOrpAOqXAOnhAAD-AOpfAADWAAF-AABQAAHiAO0XAOzpAOyRAOxhAAFOAAA4AAAcAAHqAAEEAO5TAO4lAAD6AAA2AO9BAO8lAAD6AAA2APFfAPEhAPDRAPClAAD6AAA2AAAcAAA0AADGAPIlAAD6AP2bAPLfAADWAPfTAPOdAACuAPeHAPXBAPWFAPTXAABYAPVpAAEoAACsAADaAPbRAPahAAFiAABcAPdVAAAsAAE0AAAmAP1FAPsBAPrHAPqXAPldAAAGAPnhAACoAPpRAAFUAAAyAAIGAAB2AP0HAPzXAPwdAAAGAPypAAEoAACsAAIGAAB2AADaAAA2ATlHAQ2FAP7fAAC6AQJXAP-TAABYAQAlAAD6AQCdAAAGAQEVAAACAQIbAQHpAAEoAAHiAABCAQ1ZAQMlAAD6AQebAQPjAAGWAQdTAQWBAQThAADmAQVRAAAcAAJIAQYDAAAkAQcRAQbhAAFiAABcAAHWAAIEAQ0TAQpRAQiBAAAcAQojAQldAACqAQnpAAEoAAEsAADuAQzhAQsBAADmAQyDAQvdAADoAQxpAAEoAAEsAAHWAAGCAACSAABqAR8bAQ5lAAD6ARVTAQ8fAADWARUZAQ_jAAGWARLBARERARDDAAFqAADaARGXAABYARKhARJDAAGUAADaAAJIARNXAABYARRRARQhAAFiAAA4ARTVAAAsAAHsAABqARpjARYZAAGWARcBARbfAADWAABqARgDARffAADWAABqARoRARnhARkVAAFgARmXAAFOAABOAAA4AAAcARxBARwXARthAACoARvRAAFUAAAyAAIEAR7DAR0fAADWAR6XAR5RAR4hAAFOAAA4AAAcAAIEAADaASsXAR_TAABYASZDASCjAAGKASOBASFhAACoASLZASIRAAFUASKlAAD6AAAyASNRAAFUAAFaASUZASRfAAB2ASTlAAD6AADuASYhASXRAAFOAAAcAAA0ASlBASchAACoASkfASfRAAFUASjjASiZAAEWAAAkAAGuAADSASrRASohAAFOASqlAAD6AAA4AAAcATQZAS1fASwjAAEWASyDAAB2AS0lAAD6AADaATPTATERAS5hAAFiATDDAS8lAAD6ATCBAS_dAAGiATBpAAHuAAEsAAA4AADSATOBATHlAAD6ATNhATMDATLjAABcAADuAADSAAGCAAI8AACSATkTATjDATUlAAD6ATijATbBATYhAABcATafAAHQAABqATfRATehAAFiAAA4AThVAAAsAAA6AAA2AAAkAAGMAUtbAUGTATpVAAAsATrXAABYAT9ZATujAAGWAT4BATzhATyDAAGUAAAOAT3RAT2DAAFqAAAOAAHaAT8RAT7hAAFiAABeAABIAUBRAUAdAACuAAB8AUFBAUEdAACuAAB8AABIAUIlAAD6AUgFAURBAUOZAUNDAAAkAAAOAUQfAADWAABqAUfDAUYjAUVZAAAkAUXfAADWAABqAUeXAUdhAUcRAAFOAAHmAABeAAIEAAAOAUsjAUjZAAGWAUnVAUmfAACwAABqAUrXAUqfAADWAABqAABQAAFWAVVTAUwlAAD6AVOFAU5hAU0RAAFiAU2BAADmAU4XAABYAAFUAVHBAU8RAAAcAU-XAABYAVGjAVDZAVCfAAEWAAGCAVFVAAAsAAHgAAJIAVNZAVMjAVLfAAEWAAI4AABeAAEwAVUfAVTZAVSjAAEWAAFWAABoAADGAWjFAWKZAVZlAAD6AV3BAVmjAVddAACqAVlVAVgRAAGoAVifAAEWAVkhAADmAAAyAABCAVuVAVtDAVqRAAGoAVshAADmAAAyAAAOAV2XAV1fAV0DAVzdAADoAABCAAAOAABMAAHeAWDfAV6jAAEWAWChAWBRAV-VAAFgAWAXAAFOAAHeAAHmAABeAWJRAWIhAWHVAAFgAABMAAI4AAJMAWaBAWNlAAD6AWZXAWYfAWRhAADmAWXRAWUVAAGoAWWdAAHkAABCAAAyAABqAAGMAWiRAWfhAWeXAAFOAAGMAWhlAAD6AAEwAAGqAWrfAWqZAWnjAAEWAWplAAD6AAFWAABoAADGAcCJAaNHAXqDAWxXAABWAXRfAW0ZAAB2AW2jAAD8AXMbAW5FAADGAXFBAW8hAAD-AXETAW_VAABMAXBdAAAaAXDpAACIAACsAAEMAXHpAACIAXLTAXKdAAAaAACsAAEMAXOpAACIAXQdAAAaAACMAXpbAXUjAAD8AXmZAXXFAAAkAXlTAXalAAF8AXiBAXdhAAD-AXfVAAHGAXhpAACIAADEAXkpAACIAADEAAEMAXopAACIAAE4AABuAYQZAYNbAXujAAD8AXwlAAF8AYMFAYBTAX0fAACKAX2XAAEEAX-BAX5hAAIsAX7VAAHGAX9pAAHAAADEAYApAAHAAADEAYDfAACKAYLVAYIBAYHXAAJGAAEMAYKXAAJGAAEMAAFEAADaAYPfAACKAABuAaElAZBTAYUXAAF4AYsbAYXVAAC-AYZdAADkAYjBAYiFAYdhAAA4AYfRAAAcAYhjAAD8AAFAAACeAYrRAYqFAYnjAAD8AYppAAHqAACsAACeAAE0AYuVAAC-AY4BAY3FAYyhAAA4AY0pAAHqAY2RAAAcAAHcAAAkAZARAY_FAY8jAAD8AY-hAAAyAABcAAAkAAFkAZvbAZEdAADkAZeBAZJhAZIXAACoAAEMAZZVAZSFAZNRAAGaAZPjAAD8AZRfAADGAAFCAZUjAAD8AZYRAZXXAABIAACeAAGuAZdFAZcpAAHqAAFMAACcAZqRAZlVAZihAAFgAZkjAAD8AABcAZpFAZopAAHqAAFMAACcAZuFAZtfAADGAAFIAAAcAaDXAaABAZ5VAZ0RAABIAZ2hAACoAZ4jAAD8AAFaAZ7hAACoAZ_fAZ-FAAGIAAAkAABMAaCFAAGIAAAkAAEMAaGjAAD8AaMbAaLfAaKFAADGAADaAAE6AAA2AapZAambAaRlAAF8AalFAaYBAaVDAAAkAaXjAAD8AAEaAagTAabVAAHGAadjAAD8AafDAAAkAAEaAaijAAD8AakDAAAkAAEaAABsAaofAACKAABuAbbDAbaFAatlAAH0AbXbAbATAaxVAAHyAa7BAa0hAAD-Aa2dAADMAa4jAAD8Aa6fAADQAAE6Aa9jAAD8Aa_fAADQAAE6AbOBAbJVAbERAAGeAbGjAAD8AbIfAADOAAE6AbNpAbMfAADQAAFEAADEAbWhAbTVAbSRAAFgAAAQAbVfAADQAAFEAADKAbZjAAD8AAA2AABsAcBbAb-lAblTAbgVAAC-AbidAADkAbkXAAF4AADAAbndAADkAb9VAbyRAbrhAAFgAbtjAAD8AbxBAbwFAAGaAABsAABcAb8BAb1jAAD8Ab7FAb6fAb5hAAA4AAE-AAAmAABsAAAQAADIAcAjAAD8AAEaAAEQAfyHAdzXAc6fAcfBAcIhAACoAcKRAAFUAcUTAcNFAAEEAcTDAcQjAAGKAcSlAAF4AABmAAAAAcejAcXDAAGKAcZZAAEWAcdFAcclAAGIAAAyAAAAAAF0ActFAcilAAGIAcsjAclDAAGKAcnTAAEEAcpZAAEWAcrbAADGAAAoAABmAc5DAcwjAAGKAc4lAczTAAF4Ac3hAc2RAAFOAAAcAACkAABmAAAAAdUlAc9FAAGIAc_TAAF4AdTbAdKBAdDhAACoAdHjAdGZAAA2AABqAdJRAAFUAAF0AdSRAdNhAAFOAdRjAdQZAAA2AABqAACkAAAcAABuAdyjAdXDAAGKAdlBAdkZAdbhAACoAdjbAdiFAdfTAAEEAdhRAAFUAAAyAAAAAABuAABqAdxFAdwZAdpTAAEEAdvVAduhAdtRAAFOAAGgAAECAAFEAABqAAAAAABmAerfAeWZAd3jAAEWAd5DAAB2AeVlAeIBAd9hAAIyAeHTAeAVAAC-AeGRAeDbAAJMAeFFAAAcAAAAAAHaAAEMAeURAeTFAeSTAeNVAAC-AePbAADGAeRhAAAyAABcAAEMAAAAAAHWAABmAeqbAepTAeaFAADGAeelAeddAADkAAB8AekBAejjAeiDAAHQAAAAAABmAeoDAenjAAHQAABmAAAAAAEMAAAoAfxZAfwbAfPjAe-DAexFAAAkAe9TAe0lAAA2Ae6BAe3hAABcAe5pAAJQAADEAe8pAAJQAADEAAEMAfOTAfBlAAA2AfJBAfIFAfFhAAA0AfHpAAG-AADEAAAAAfNRAfMhAAFaAAECAAHWAAEMAfvlAfuTAfTVAAC-AfhhAfaBAfXFAAA4AfZDAAGGAAAAAfcRAAAyAfgDAffFAAAkAAIUAABKAftRAfoFAflDAAAkAfnBAAAcAABcAfsBAfrDAAFqAAAAAACkAAHaAAEMAABmAABuAABqAiuDAitFAhEZAgdBAgGjAf5bAAAkAgDTAf8hAABcAf-lAADaAgAdAACqAgCfAAEWAABuAgFfAAEWAABuAgclAgJhAAA4AgVRAgMVAAGaAgOTAAAcAgQbAAAkAgUfAgTXAAGAAAEMAABMAgbTAgYVAAC-AgaXAAF4AAHaAAF0AABmAgrjAgglAADaAgmTAgjbAAAkAglfAAEWAABuAgobAAAkAgqfAAEWAABuAhDlAg2TAgvVAAC-AgzRAgyhAAAyAABeAg1XAAF4AABIAhCRAg5bAAAkAg9VAg8hAAFgAABeAhBfAhAdAAGYAABCAABMAAAQAABmAh0lAhdTAhIVAAC-AhUBAhLhAAA4AhTbAhORAAAcAhQjAADaAhSXAAF4AAHaAAAoAhWXAAF4AhcRAhbbAhadAADkAAB8AAAoAABIAhzbAhgdAADkAhyVAhpRAhkBAAGaAhmhAAFgAhojAADaAABeAhxXAhsjAADaAhwhAhvBAAA4AAAQAAF0AAB8AAFYAAAoAisjAiTTAiSbAiFBAh6VAAI6Ah8hAABcAiEpAh_dAAEAAiDXAiCfAACSAABqAAB8AADEAiHVAAI6AiRpAiMRAiLhAAGuAADKAiQXAiPfAACSAAAYAABIAADEAAAoAirbAiiBAiXdAAEAAihpAigXAibhAABcAifRAieVAAHYAAFYAAAyAAB8AADEAiqpAipXAioRAinhAAFOAADKAAAQAAEMAADEAAAoAABmAABsAAAOA7_VAuWfAizPAAISAnvLAi2bAACwAkiZAi5JAACGAjtHAi8FAAASAi-DAAB2AjoXAjTBAjCRAAAYAjKlAjFjAAB6AjHTAAAsAjJhAAD4AAGuAjSdAjNTAAAqAjRjAjQhAAC0AAAyAADaAADkAjfjAjWlAAB6AjedAjZTAAAqAjdhAjcRAAFAAAAcAAA4AADkAjnhAjmlAjjRAAA-AjlTAAAsAAAcAADaAABcAjslAjrjAAB6AAD0AAGmAkhDAkKlAj9BAjyRAAF2Aj0jAAB6Aj2hAAGOAj8XAj5TAAAsAj7FAAJUAAH6AAD0Aj_jAAB6AkJhAkCRAAA-AkEFAAJUAkIXAkHTAAAsAAAcAAD0AABeAkMFAAJUAkgXAkZBAkQRAAF2AkYdAkTTAAAqAkXjAkWpAACsAAHqAAFWAADkAkfhAkepAkdjAAE4AAFWAAHqAAA4AAGIAAAOAmIFAklHAAASAlTJAk8jAkpTAAAsAkrlAABmAkzhAkuRAAGcAkwBAACkAkyDAAAAAAFqAk3BAk2RAAGoAAAyAk7XAk6DAAAAAAGGAACoAk-DAAAAAlIBAlHlAlCRAAGoAlETAAAsAlGhAAA4AAFaAAA2AlShAlRdAlMTAAAsAlQRAlPlAAA-AAA2AAFqAACqAABcAlxBAlWRAAGoAlsXAlhlAlaTAAAsAlejAldDAADaAAAOAlghAAA4AAFaAlrdAlkTAAAqAlqjAlpDAlohAABcAAAyAAAOAAA2AADkAlwjAlvTAAAsAAGMAAD0Al_hAl0TAAAsAl-XAl9RAl4lAAA-Al8jAl7DAAGsAAAOAAA2AAGqAAGMAmHXAmGDAmFlAmEjAADaAABeAAEwAAAOAACoAnKlAmbjAmMJAABmAmaHAmXXAmUBAmRRAAAYAmTDAAB-AAAkAmWDAAB-AAAkAmZTAAAsAAGMAABoAm5hAmsHAmfRAAA-AmrdAmiTAAAsAmqBAmlXAAD4AmpJAmoDAAAaAAAkAAD0AAAcAACqAm4DAmvTAAAsAm3XAmyRAAA-Am2BAm1JAAECAABoAAAcAAEEAAAkAnJBAnAHAm9RAAAYAm_TAAAsAAFaAnIDAnDTAAAsAnHJAnGRAAGeAAFaAABoAAAkAAA0AnujAnnXAnmDAnhHAnQJAACWAnYBAnTRAAAYAnVTAAAsAnXhAABcAAAyAngdAnbTAAAqAnfRAnehAAFKAAA4AAAcAADkAnlJAnkpAAEKAAHqAABoAAAkAntHAnsDAnrTAAAsAAF4AAAkAAGIAAA2AqfJApQHAoXbAn0FAADGAn2TAABMAoWXAn5DAACWAoHlAoAhAn9RAAE8An_BAAI4AAAcAoCjAACaAoGBAoFRAAAYAAGuAABcAoPBAoKRAAAYAoOjAoNpAAEKAADEAADaAoVhAoUjAoTRAAGcAAAcAADaAAA4AAEMAo7XAoaDAACWAocZAACGAo6FAofTAABQAotBAoiRAAAYAoolAolhAAA4AonpAAHqAAFeAosjAorpAAEKAADEAAA2Ao1hAo0RAoxjAAGcAozlAAFGAAA2AAFqAo5lAo4pAAHqAAFuAAGGAAAkAo9ZAACGApPlApCFApBTAAF-AAEMApODApJBApGRAAAYApIdAAAaAACMApNhApMdAAAaAACMAACUAAAkAADCAqAlAppbApUTAABMApoFApfRApYBAABGApahAAE8ApcjAACaApeDAADOAABcAphjAACaApjDAADOApnhApmBAAA4AAAQAAE-AABsAprZAACGAp_DAp-FApvTAAHyAp1hApyRAAH2Ap0BAAA4AAAQAp7BAp4RAAGeAp6jAADaAAFaAp9jAADaAAG4AABsAAEQAqeXAqXbAqWFAqFTAABMAqPRAqIBAABGAqOhAqLjAAGcAqNDAADOAAEaAADKAqRDAADOAqVjAqUpAAEKAADEAAEaAABsAqZZAACGAqdjAqcpAAEKAADEAAA2AADCAtpXAr2HArRbAqkFAADGAq6BAqnRAAAYAqpTAABMAqxlAqshAAI4AqwjAqvDAACiAAAAAAF0Aq5DAq4hAq1ZAAB2Aq3jAABcAABmAAAyAAAAAq8TAABMArIhArHDArGRArBlAAE8ArDZAAB2ArFjAAFKAABmAAAcAAAAArQDArLZAAB2ArPlArOjAACiAACkAAA4AAAAAr1ZArUDAAB2Ar0FArXTAABQArlBAraRAAAYArglArdhAAA4ArfpAAHqAAFeArkpArjjAAE4AABmAADEArtlArqhArpRAAFGAAGgArspAAHqAAEqArzhAryjArxpAAE4AADEAABmAAECAAAAAAAoAsqbAsRlAr6TAABMAsGRAsFFAr-BAABGAsAhAAE8AsEDAsDjAADaAABeAAAOAABsAsQBAsPFAsKhAAA4AsOjAsNDAADaAAAOAAF0AABsAAAQAspFAseBAsVRAABGAsXTAABMAsdjAschAsbpAABkAADEAAAyAABmAsgTAABMAsohAsnjAsmpAslRAAHcAAAQAADEAABmAADKAABsAtoZAtnDAtGBAsvRAAF2AtBlAs0jAszFAADaAABsAs8TAs7dAs4hAAC4As6FAACcAABsAADwAtAhAs_FAAA4AABsAAF0AtFjAtEpAAE4AADEAABmAtglAtbhAtQTAtLjAAIGAtPFAtOdAACcAADwAABsAtaRAtVjAtUFAADaAABsAtZFAtYdAAJAAADwAABsAAAQAtfjAtepAAE4AAEeAABeAtmhAtljAtkpAAE4AADEAABmAADKAAAOAAAoAuBHAuAlAt3bAtuFAADGAtyhAtxTAABMAAEMAt2BAt1TAABMAAEMAACUAt_ZAt6DAAB2At-FAt9TAAF-AAEMAAAAAAAoAADCAuVlAuUDAuTTAuGbAABMAuMhAuLFAuKjAADaAAD0AABsAuSBAuRZAuQRAAF2AAFOAAAoAACoAAEMAAAOAADCA02XAyHHAuaPAAAEAwMLAudFAAACAvNJAu0dAuhDAAAIAuxjAukZAAAiAumTAAAqAushAupRAAFmAurBAAEGAAAcAuwBAuvbAACuAAAkAAIoAuzZAAAiAAEWAvGjAu3lAABmAu_BAu6RAABIAu8TAAAsAu-hAAEGAAAyAvFhAvCTAAAsAvERAAGcAAAcAAA4AvMZAvJDAACWAvLbAAAoAAEAAACqAwLjAvoBAvnZAvYdAvThAAC0AvVDAADAAvXbAACuAADSAvibAvbhAAGyAvdRAABIAvfTAAAsAvhlAAA2AAAyAvmlAvlDAAB-AACCAADkAABqAv0dAvzZAvsTAAAqAvulAABaAvyhAvxRAAFAAAAcAAA4AABqAv-DAv3lAAB-Av9hAv6RAAFKAv8TAAAsAAAcAAA4AwKbAwJZAwGhAwDRAAGwAwFTAAAsAAAcAwIlAAA2AAA4AABqAACCAAESAxYJAxXlAwuFAwRTAABQAwdRAwUBAABIAwWDAACWAwYhAAFGAwcZAwbbAAJGAABuAAIoAwhZAwgbAAJGAABuAwtjAwkDAACWAwshAwnBAAA4AwrbAwqdAABwAAFIAABuAAFQAAEWAw-jAw3hAwyRAAGcAw0BAAEGAw2TAAH-AAAcAw9BAw6RAABIAw8TAAH-AAFQAAIWAxWZAxNBAxCRAABIAxEDAACWAxITAxHbAAHGAABuAxMhAxLbAAJEAABuAAFQAxVhAxUbAxRTAAHGAxTRAAJCAAAcAABuAAIWAAEWAAIYAyGZAyFlAxsFAxdTAABQAxlRAxgBAABIAxkjAxjbAAA2AABuAAESAxrhAxqbAxpjAAA2AAESAABuAAFQAx6BAx5DAxwRAABIAx0hAxzjAABcAAESAx4TAx3bAAG0AABuAAFQAAAAAyEhAyDbAyATAx_jAAA2AAESAyCjAAA2AAESAABuAAIWAAIYAABqAyJPAAAEA0JLAzIJAyndAyOZAAAiAymjAyRTAAAqAybhAyURAAFmAyWbAACuAyaFAyZBAACkAAJMAADGAylBAyiFAyfRAAGoAyhlAABmAAAyAykbAACuAADGAAIyAAEWAy_jAyqlAABmAy-bAytZAAAoAy9DAywFAAAAAy2hAyzRAAGcAy1pAAEKAAHqAy8BAy5TAAAsAy7RAAGeAAAyAAA4AAAmAADkAzHZAzCbAAAoAzGFAzFDAAAAAAHQAACEAACqA0IjA0HZAzcdAzNbAACuAzbFAzUBAzRRAAGoAzTDAADoAAAOAzahAzXRAAFAAzZTAAAqAAJMAAIyAADGAz2bAzrhAzgRAAGwAzqDAzjFAAAkAzllAAA2AznBAABcAzpTAAAsAAAcAAAOAz1BAz0DAzvRAAGkAzxlAAA2AzzTAAAsAAAyAAAOAAIyA0GFA0FlAz-BAz7RAAGoAz9DAADaAAAOA0EhA0BRAAA-A0DTAAAsAAAgAAIyAADkAACEAABqAAESA0tJA0sbA0VZA0UlA0PjAAA2A0TDA0SFAAAkAABsAAHQAAIYA0rjA0qlA0hhA0aRAAGcA0cTAAH-A0gDA0fFAADaAABsAAB2A0pBA0kTAAH-A0oDA0nFAADaAABsAAB2AAIyAAIYAAEWAABuA01bA00ZA0zjA0ylAAA2AAIYAAESAABqAABuA5iZA3FbA14TA07JAAHGA09LAAAsA1zPA1WDA1BdAABCA1DHAAG2A1NBA1KlA1HRAAFqA1JhAAGGAAFOA1MFAAAkAAGIA1VhA1SlA1RRAAAyAAFUA1UFAAAkAAGIAACoA1ujA1jhA1adAABCA1iFA1dRAAFaA1fBAAA0A1hHAAH8AAFUAAAAA1pBA1oFA1nRAAAcAAFOAAAAA1tHA1slAAA2AAECAACoA1yHA1xFAAH8AAAAAAGKA13lA12jAAA2AAD0AADCA3ElA17jAAA2A2nJA2ODA1_FAAAkA2HBA2CLAAAoA2GPA2FHAAAOAAEEAAEMA2NhA2KLAAAoA2MRAAJCAAAcAAEOA2mHA2RLAAAoA2bhA2aPA2VBAAEwA2XFAABoA2ZRAAJCAAAcAAEMA2fFA2ePAABoAAEMA2lPA2kBA2jRAAFSAAFOAABcAAEMAAGKA3DPA3CLA23HA2wBA2tRAAFSA2vhAADKAAFOA2yFAABsA22hA21RAAA-AAAcAAEOA3BDA28BA27FAAAkAAEEA3AhA2_FAAAkAAEEAACoAAGKAAIkAAD0AAF4A4hHA34PA33TA3adA3LLAAAsA3NFAAH8A3PJAAAiA3ThA3SDAADyAAAAA3XBA3WRAAFSAAFOA3ZDAADyAAAAA32lA3dFAAH8A3fLAAAsA3xBA3oJA3jRAAFSA3ljAAH-A3nDAAAOAAEAA3qRAAFSA3wDA3vhA3ujAABcAADwAAFOAAAAA31hA30RAAAyAAIuAABUAADkAACSA4gLA39JA38TAAAsAACSA4fjA4OFA4LlA4IhA4DRAAA-A4FBAAA4A4HDAADaAAHWA4KTAAAsAACSA4NTAAAsAACSA4adA4XhA4SRAAFAA4WBA4VDAABcAADSAAI8A4ZTAAAsAACSA4eDA4dTAAAsAACSAAB4AAD0AABuA5hFA4mLA4lTAAAsAACSA5AlA45DA44TA4zhA4sRAAAyA4udAACcA4wjAADaA4yJAAHyAADwA43BA42RAAAcAAFOAACoAACSA4_JA4-jA49TAAH-AACSAAGKAADgA5gPA5RhA5QdA5LjA5KTA5HRAAFAA5JBAACyAAFUAACSA5PDA5OTAACcAACSAACiAADkA5fBA5eTA5XDA5WdAACcAADkA5djA5cdA5bRAAAcAAFOAADkAACiAACSAACoAABuAADGA7-jA6bLA5mTAAAsA6CBA5zFA5ylA5rJAABmA5xPA5uHAABsA5wDAADaAAB2AABqAAF4A6BHA6AlA53JAABmA5_PA56hAADKA5-bA59RAAFSAAFOAACSAABqAAF4AAEEA6ShA6HRA6GlAAA-AAF4A6RbA6QDA6PFA6MJAAAAA6OlAADaAAF4AAAcAAGAAACSA6aHA6ZDA6YFA6XlAADaAAF4AAEOAAIoAACoA73PA7KJA6rHA6kBA6hRAAFSA6jhAABeAAFOA6mDAAAOA6qhA6pRAAGcAAGAAAIoA7JDA66FA6zhA6wRAAGcA6yBAABcAAFUA65BA62TAAHyA64lAADaAAF4AACoA7ABA6_lA6-TAAH-AAEEAAGIA7IhA7HbA7GTA7FlAAH-AAGIAAEEAADGAACoAAB2A72lA7hBA7WFA7VTA7QRAAAcA7SHAAH8A7UDAADaAAB2AAEgA7gbA7fTA7eDA7bRAAHwA7dhAABcAAFOAAAAAAEgAAAoA7vDA7kFAADaA7uhA7tTA7sbA7pRAAAyA7rdAABCAAIgAAAoAAEgAAEYA71HA70FA7zTAAH8AAEgAAAAAAB2AAEiA79JA78lA77TAAH-AAEMAADCAABqAAEWBQZdBCeXA8DPAAAKA99LA8sHA8HFAAAGA8TZA8KDAADAA8QlA8NjAABaA8PTAAAqAAI6A8STAAAqAAC-A8VbAACuA8XTAAAqA8rjA8kBA8jlA8chAAI2A8iDA8fJAAAIA8hfAAAwAABMAAAkAAC-A8qRA8phA8olAABAAAC-AACYAAAcAAFoA84JA8vZAAAiA8xbAACuA8zTAAAqA83jA82lAABmAAC-AAFoA9sfA87TAAAqA9rlA9QhA8_bAACuA9JZA9IDA9DBAAGSA9FjAABaA9HRAABAAAHSAAAOA9PFA9MBAAA4A9ORAABAAAGqAABoA9gjA9TZAABaA9VbAACuA9bBA9aFA9ZRAAHkAAFgAABoA9fDA9eFAADaAABoAAAOA9qBA9pRA9kbAACuA9oDA9nZAAFyAAFoAAAOAAFgAABeAAC-A98jA97ZA92BA9zFA9yDAADoAAAOA91TAAAqAAF-A94lAABaA96TAAAqAAC-AABqAAESBBNfA_uHA-dDA-CZAAAmA-abA-FFAABwA-XlA-QhA-JBAAEuA-LJAAAIA-NTAACSA-PjAACiAAImA-STAACSA-UJAAAIA-WpAAEsAAFMA-ZTAACSAAC-A-cJAAAIAAAoA-tFA-gbAABwA-iTAAEEA-spA-pZA-mjAACsA-olAAHqAAC-A-rlAAHqAAC-AAFMA_NBA_CTA-xbAACSA_BZA-6jA-1hAAC0A-3pAACsA-5RAAFUAAFgA_AlA-9hAAD2A-_RAAFUAAFgAADaAAAkA_MjA_LpA_GZAACsA_KbA_JlAAEsAAC-AAAkAAFMAAI6A_jTA_alA_VjA_SZAAIGA_UbAACSAAAkA_ZhA_YRAAAyAAHYAABcA_ihA_hjA_gJA_fRAAFmAAGaAAAAAADaAAA4A_tjA_slA_rpA_oZAACsA_qbAAEsAAAkAAFMAAC-AAI6BAmTBAlFA_ybAACSBAUDBAJhBAAjA_3BAABcA_5JAAH4A__ZA_8lAADaA_-pAACsAADEAAAoBACJAAH4BAIlBAFBAAA4BAHRAAAyAAHSAABmBANBBAMRAAAcAAFgBAPJAAH4BATjBASlAADaAADKAABeBAkZBAhjBAYpAACsBAchBAbJAAAiAAAOBAgBBAfRAAAcAAFgAAEeBAjJAAAiAAAOAAEQAABsBBMlBAzjBAypBArZAACsBAtbAAEsBAxDBAwFAADaAABsAAEQAAFMBBBBBBAFBA7bBA4RAAIuBA6hAAA4AAFgBA_ZBA-JAAAiAAImAAFoAABsBBLhBBKJBBJRBBGbAAGCBBIZAAAiAAFoAAAQAAImAADUAAC-BCdTBB0JBBlHBBSFAAEEBBcBBBVZAAAiBBblBBYhAAD2BBaRAAFUAAFgAAIYBBkhBBjRBBgjAAFmBBiZAAAiAAEWAAIUAAIWBBzFBBoDAAH4BByjBBthBBsZAAAiAAB2BBxBBBwRAAAcAAFgAAIyAAHQAABsBCcZBCJBBB-HBB9lBB6hAAD2BB8RAAFUAAFgAAIYBCIDBCHlBCGbBCDRAAFqBCFhAAGGAAFgAABuAAIYAAAOBCVFBCMHAAEEBCUjBCThBCSDBCRlAADaAAIYAAAOAAIyAAESBCbhBCaRBCZlAAAyAAIYAAIUAAIWAABqAAFEBOwTBJBRBG-HBEhPBCkfAAAMBDeZBC7LBCoBAAAQBCwjBCrlAABaBCthAAGEBCvFAABsAAA4BCyDAADyBC4lBC1pAABiBC3hAAAyAABcBC6FAABsAADaBC9JAAAiBDRjBDIhBDBBAADsBDDFAAIMBDFpAABiBDHDAADyAAAABDKDAADyBDQFBDNlAAICBDPBAAAcAAECAAAABDTDAADyBDdlBDcFBDXBAAAcBDZpAABiBDbhAAAyAABcAAAAAABmBEgjBD1LBDiBAAAQBDolBDlDAAEaBDnhAAAyAAIoBDyhBDrJAAF0BDtDAAE-BDvFAABsBDxbAACuAAAkBD0FAABsAAA4BENJBECBBD5hAABeBD7lAAHmBD9DAAAOBD_FAAAcBEBbAAJOAAAkBEKhBEFFAAH6BEHbAAJKBEJDAAAOAAAkBEMDAAAOAAIoBEflBEYFBERBAAAcBETpAABiBEVDAADaBEXhAAAyAAIoBEebBEbBAAJOBEdhAAAyAAEYAAAoAAEiAAEWBF3fBE0bBElBAAAgBEnLAACuBEpFAACEBEzlBEujBEthAAAyAACUBEyDBExJAAAaAAD0AAIqAADCBFULBFFDBE4ZAAAmBFCjBE7BAAAWBE9FAAAUBE_hAAAuBFBlAAAwAAA4BFEJAAAaAAD0BFHFAAAUBFTZBFQjBFLJAAAiBFNhAAGEBFPBAAAWAAC8BFSJAAAiAAD0AAAkBFiDBFXZAAAmBFhlBFeFBFbjAADaBFdJAAAaAAAoBFgJAAAaAAAoAADCBF2lBFtFBFmBAAAcBFohAAAyBFsJBFrZAAAiAAFsAAC8BFvhAAAyBF1BBF0JBFzZAAAiAAAkAAAAAACUAADCBGjLBGOJBF7ZAAAiBGNjBF-hAAF0BGAlAABmBGIBBGDDAAGgBGFFAAAcBGHbAACuAAAkBGMDBGLFAAAAAAA4AAIoAAEWBGijBGhZBGShAAGEBGaDBGVlAABaBGXBAAGiBGZFAADoAAA4BGclAABaBGgBBGfFAAAcAAGmAAC8AABqAAD0BG9lBG4jBG3bBGohAAAyBGwFBGrZAAA2BGtDAADaBGvBAAAcAAIoBG2BBGzZAAA2BG1JAACmAABqAACUAABuBG8JBG7ZAAAiAAEWAAD0AADCBIIjBHjlBHQZBHDLAABaBHFbAAA2BHHhAAAyBHPBBHKFAAAcBHOPBHNfAAAMAADGAABsAACoBHShAAAyBHiBBHVDAAHwBHfbBHYJAACmBHePBHbLAACuBHdFAAAcAAAAAAAOBHhFAAAcAAAkAACoBIHFBIEhBHxLBHoZAAGEBHqJAAF0BHsDAAGuBHwPBHvfAAAMAAB2AAAOBIDPBH-ZBH1bAAFaBH3pAABiBH5DAAGuBH7JAAAiBH9fAAAMAADgBIAfAAAMBICDAAGuAAB2AADCBIGBAAAcAACoAAGIBJADBIpPBImZBIXBBIOLAAGiBIQFAAAcBIWlBITbAAFqBIVfAAAMAADGAAGIBIhFBIaJAAAiBIghBIdLAADoBIflAAAyAABmAACoBIllBIkhAAAyAACoAAGIBIofAAAMAAEWBI3LBI2JBItZAAAiBIvFAAAABI1lBIyBAAGgBI0hAAAyAACoAAGIAAD0BI_lBI6hAAAyBI-BBI9FAAAcAABsAACoAADCAAGKBOvhBMoBBK_PBJwHBJXZBJIDAADyBJKjAADsBJQLBJNFAABsBJPlAADKAADaBJSJAAAiBJWlBJVFAAA4AAAAAABmBJZfAAAMBJbpAABiBJvjBJeJAABeBJoLBJhlAADKBJjDAABcBJlFAABsBJnbAACuAAAkBJulBJrDAABcBJtFAAA4AAAAAAEiAAEWBKmDBKVFBKAZBJ1LAADoBJ3bAAAkBJ5pAABiBJ7JAAAiBJ9jAABcBJ_lAAA4AABmBKKJBKDbAADMBKFjAABcBKHpAABiBKJfAAAMAAEWBKMlAAA4BKSLBKPfAAAMBKRjAABcAAEWBKUfAAAMAAEiBKXpAABiBKllBKgZBKbLAAGSBKdbAAGGBKffAAAMAADGBKijAABcBKkfAAAMAAEWAAGIBK-jBK7ZBKuLBKrlAABaBKtFAADiAAGIBKwpAABiBK4FBKzJAAAiBK1bAAA0BK3fAAAMAADgBK6JAAAiAAAABK9fAAAMAAB2AAGKBMBlBLejBLNZBLEbAAA2BLGLAABaBLIDAABcBLKFAAA4BLMJAAAiAAAABLZbBLUHBLRfAAEuBLTJAACmAABqBLWJAACmBLYDAABcAAAOBLbFAAA4BLdDAABcAAAkBL0HBLvfBLibAAEuBLoDBLlZAAAmBLnJAAAaAAD0BLqFAAA4BLuJBLtZAAAiAAAkAAD0BLzJBLyZAAAiAAEWAAD0BMADBL5ZBL4JAAAiAAD0BL_JBL8FAAA4BL-LAAECAABsAAD0AAGKBMnLBMajBMPFBMGZAADiBMIJAACkBMOfBMLHAAAUBMNDAABcAAAOAABqBMZHBMSDAABcBMYJBMVZAAAiBMXbAACuAAAkAAGmAAGIBMmJBMdZAAAiBMhHBMgbAACuAAA2BMlDBMkFAAAAAAGIAAGKAAD0AADCBOuHBNXfBMsPAAAMBNEDBM5FBMwbAACEBMyZAAAmBM0LAAAUBM4lBM3JAAAaAAAoAADCBM7ZAAAmBNDlBM-JAAAaBNCbBNBjAACiAAD0AAA6AAGaBNWJBNNFBNIbAACEBNKLAAAUBNMZAAAiAAFkBNVlBNQZAAAiBNUbBNTjAACmAAHYAAAkAAGaAABKBOHPBNwZBNlFBNcDAADyBNeLAABsBNgJAAAiBNklBNjjAAICAAHYAAJSBNvbBNulBNpLAACuBNrJAAAiBNtjAAA2AAIeAAGaAABGBOGDBN9FBN0LAABsBN2JAAAOBN8lBN5pAABiBN7jAADaAAEWAAEiBOFbBOElBOBLAACuBODJAAAOAAIaAAGaAABGAAF2BOdJBOSLBOLZAAAiBORDBOOFAAAABOQbAACuAABGAAF2BOclBObbBOWZAAAiBOaDBOZFAADMAAIUAAF2AABuAADCBOtDBOsjBOnLBOkFBOjZAADoAABqBOmbAACuAABGBOrlBOqFAADaAAIUAADCAAD0AABKAABIAAFOBQYlBPfHBPIPBO1fAAAMBO_ZBO-bBO5LAACuBO7jAAA2BO9JAAAiAAIkAABMBPHbBPCLAACuBPGJBPFjAACmAAEWAAEgAABMBPeLBPLbAACuBPVZBPUfBPPDAAAmBPRJAAAiBPTjAABaAAD0AABMBPdJBPcfBPZFAAAUBPbDAAAaAAAkAABMAAA8AAEMBQXFBQEjBPvLBPkZAABaBPmbAACuBPqBBPpDAADaAAG0BPuRBPtDAADaAAG0AABIBQDPBQAbBPzJAACmBP5BBP2ZAAA2BP4DAADaAAHIBP_RBP8pAABiBP-DAADaAAHIAABIBQCfAAAMAABMAAEMBQWDBQNJBQIbAADMBQMfBQLZAAAiAAFoAABMBQVLBQUPBQRbAACuBQTfAAAMAABMAAD0AAIkAAGKAABQAAC-BiFTBaSRBWTjBSmlBQfhAAAyBRZBBQiDAAHwBQ-HBQlFAAAcBQrPBQoLAAAQBQqJAAHmAAAABQ1bBQuZAAA2BQwXAAFUBQ0JBQzLAABmAACeAAB8BQ7JBQ4LAABmBQ6XAAFUAACMBQ9XAAFUAAB4BRQZBRBbAAA2BRNfBRILBRFJAABmBRHPAAE6AAAOBRKXAAIGBRMFAAAcAABwBRPFAAAcAACEBRYfBRXXBRUbAACSBRWFAAAcAAAkAADAAAAmBSJHBRwFBRdDAADaBRvZBRmPBRhJAAFWBRjLAABsBRlbAAA2AAIABRobAAA2BRqXAAEEBRuJBRtLAABmAACMAAC8AACOBR0ZBRzbAAA2AABUBSIDBR_LBR4PAAEaBR6JAABmBR-bBR9fAACiAABqAABUBSHJBSCPAAAOBSGbBSFfAACiAAIWAABUAACgAACOBSRZBSMbAAA2BSQfBSPXAAIGAACoAAIyBSlDBSUFAADaBSkbBSdLBSaPBSZXAAEMAACoBScJAABmAADYBSjPBSiJBShXAAIEAACoAACgAABsAABUAACOBWSbBUBBBSqFAAAcBTUHBTBZBS0PBSvJAAGqBSxDAAFqBSzLAAAQAAAABS2fAAJMBTALBS5hAAFaBS7DAAFqBS9JAAAoBS_XAAFUAAGmAAIYBTLLBTEPAAAQBTKDBTHJAAGgBTJfAAJMAABqAAGYBTNfAAJMBTTJBTSPBTRDAAAOAAGYAAIYAAEiBToZBTfLBTYJAAAoBTaDAAFqBTePBTdXAAEMAAGIAAAOBTnPBTmXBTjDAAFqBTlJAAGMAAAAAAGIAABsBUADBTzLBTyXBTtJAAGgBTvPAAEMBTxfAACSAABqAAGIBT_PBT4JBT3XAAHWAAGIBT-pBT9XBT8fAACSAAEiAAGIAAEcAABsAAGYBVLhBUEZAAFaBUoLBUZDBUIFAAGuBUQHBULPAAE-BUNJAAF0BUPfAAI-AABqBUYXBUTPAAEMBUVJAAF0BUXfAACSAABqAAGIBUjHBUiFBUdPAABsBUfJAAF0BUhXAAEEAAB8AAGYBUnfBUmXAACSAADAAAAmBU6fBUzFBUsXAACSBUyPBUvDAAGuBUxHAADGAADAAADCBU1XAACSBU5DBU4HAAI-AAGIAAGYBVKPBVJJBVCHBU_FAAH6BVBDAAAOAAGYBVIDBVFFAAGuBVHXAAJIAAGIAAAmAAEiAAIYBVxHBVwFBVhZBVWPBVRJAABoBVTLAABsBVVDAAAkAAECBVYfAADGBVgLBVbDAAAkBVdJAAAoBVfXAAEEAAC8AAIYBVjfAADGBVvDBVqLBVnPAABsBVpJAAAAAABqBVuJBVtPAAAOAAIYAAEiAACOAAA4BWBZBV4PBV3fBV2XAACSAACoAAIyBWALBV_FBV8JAAAoBV-DAAAkAAAOAAA4AADKBWRDBWILBWHXBWGfAACSAAIyAACoBWQPBWPFBWOfBWNXAACSAACoAAIyAAA4AADKAACOAADkBaRZBY8bBYDHBW2BBWZfAAJMBWjPBWcLAAAQBWeJAAGqBWgFAAAcBWiDAAFqAAAABWxlBWmFAAAcBWwJBWphAAAyBWrDAAFqBWtLAAAoBWvXAAFUAAIqAAESBW1LBW0JAAAoAAESAAIYBXSFBXFPBW6JAABoBW8LAABsBXElBW_fAADGBXBDAAAkBXDhAAAyAABcAABmBXHfAADGBXRJBXKLAAAoBXQlBXNDAAAkBXPhAAAyAABcAAIYAAESBXoLBXdPBXWDAAEQBXclBXZfAABuBXbhAAAyAABcAADaBXfJAAAoBXjDBXifAAB2AAESBXnhBXmlAAAyAADaAABcBX2PBXxJBXsDAAAOBXwhBXvlAAAyAADaAABcBX1hBX0lAAAyAABmAACkBX-hBX5lAAAyBX9DBX8fAAB2AAIYAADaBYCDBYBfAAB2AAIWAABcBYpDBYGBAAFqBYYhBYJlAAAyBYLFAAAkBYTPBYSXBYPJAAGMBYRLAAEMAABmAAGIBYXLBYWJAAAoAAFWAABsBYiPBYhfBYcJAABqBYeLAABuBYgFAAAkAACkAAIyBYkFAAAkBYoLBYnJAAAoAABeAABsBYvPBYuXBYtfAACSAAHQAAGKBY7JBYyLAAAoBY6lBY1hAAAyBY5BBY4FAAAcAABsAABcAAEaAAAOBZsHBZrlBZQBBZBFAAAcBZPDBZIPBZFJAAAOBZHLAAAQAADwBZKXAAFUBZOJBZNLAAGgAACMAAD0AAEABZoFBZdLBZUPAABsBZaJBZXDAAAABZZhAAAyAABcBZcXAAEEAAD0BZnJBZkPBZhDAAAOBZjhAAAyAABcBZmXAAEEAACMAADwBZqhAAAyAABUAADkBaEFBaDlBZwBAAAcBZyhAAAyBaCDBZ7LBZ2JAAAABZ6PBZ5XAAEMAACoAABeBaBPBaAJBZ_fAABqAAIyAADwAAI0AABcAADkBaQlBaPDBaOfBaNXBaKBAAGABaMhAAAyAABUAABwAACEAAEAAADkAACqBfCBBfBhBcilBbbjBa6HBaZFAAA4BahPBacJAABeBaeLAADKBagDAABcAAAABavbBakZAAA2BamfAAI4BauJBapDAABcBarLAABmBatXAAD2AACeAABqBaxDAABcBa3JBa0LAABmBa2XAAD2AACMBa5XAAD2AAB4Ba8DAABcBbMZBa_bAAA2BbBFAAA4BbLfBbILBbFJAABmBbHPAAE6AAAOBbKXAAIGAABwAACEBbafBbPFAAA4BbZbBbWPBbTLAABuBbVJAADuAAAABbYXAACSAADAAAAkAAAmBcDHBcCZBbfFAAA4BbtPBbiLAADKBboDBblJAAAOBbnbAAGGAADwBbsbBbrJAAEwAAAAAAEABb5bBbwfAAI4Bb4JBbzDAAGGBb1LAAAoBb3XAAD2AAIqAAESBcBDBb8fAAB2BcAJBb_LAAECAABuAAESAAEAAACqBchZBcODBcHbAAGGBcJFAAA4BcNfBcMXAAGQAABwAACEBcQFAAA4BcgbBcbPBcWLBcVfAABuAAHQBcaJBcZXAAGMAAGKAAAABcfJBceLAAAoAABsAAAOAAEAAACqBd6jBd5bBdMFBcnZAAA0Bc5fBcyPBcrHAADGBctLAABuBcvDAABcBcxXAACSAADABc0XAACSBc4LBc3JAACkAAB8AADCBdDLBdAHBc9PAABsBc_JAACkAABqBdCDAABcAAAmBdLJBdIHBdHPAABeAAIYBdKDAABcAAAmAAEiBdoHBdZPBdWZBdRJAABeBdTLAAG4BdVDAABcAAAABdYDAABcAAGYBdlZBdiLBddDAABcBdfXAAG6BdhJAAAoAAGmBdkXAAG6AADCBdnDAABcAAGYBdqDAABcBd4ZBdzPBdyXBdvJAAGMBdxLAAEMAAAAAAGIBd3LBd2JAAAoAAAOAABsAAGYAADkBfAZBe_bBegPBeNHBeEFBeBJAABoBeDLAABsAABmBeIJBeHDAAAOAADaBeMLBeLDAAEQAADaAABmBebDBeUJBeRFAAAkBeTXAAGMAAGIBeWFAAAkBeaLBeZXAAEMAAGIAABmBefXBeefAACSAAHQAAGKBeyHBerLBekJAAAoBeqfBenFAADGBepDAAB2AADaAAESBexfBeuFAADGBewDAAB2AADaAAIYBe6DBe1FAAAkBe5LBe4JAAAoAAFWAABsBe-LBe9JAAAoAAAOAAEaAADkAACqAAFgBiEhBhBFBgGDBfvHBfabBfJZAAAkBfLfAADGBfZjBfOlAADaBfULBfRPAABsBfTJAAAAAABqBfYJBfXPAAAOAAIYAAEiAACqBfulBfdjAADaBftZBfmLBfhPAABsBfjJAAAABflXAAEEAAD0BfsJBfpPAAAOBfrXAAEEAACMAADwAACqAADkBgFXBgEfBfzbAACSBgDlBf2jAADaBf8LBf5JAAAABf7PAAEMAAHSBgCJBgBZBgAPAABqAAIwAACqAADwAADkAAAYAABIBg0HBgzZBgcPBgTbBgMJAABoBgOLAABsBgSlBgRjAAA2AAHYAAJSBgVLAABsBgbJBgalBgZjAAFWAAHYAADkAAIIBgwJBgnbBggfAADGBgiLAAAoBgmlBgljAAA2AAHYAAIYBgvlBgsLBgrjAABmAAHYBguXAAEEAACMAADkBgyXAAEEAABKAAE0BhAZBg_XBg-fBg9jBg6bAACSBg8lAAIGAADkAAHYAAAYAABIAAE0BiDbBhoZBhnlBhGjAAA2BhWJBhRHBhKLAAAoBhQDBhNPAAAOBhPfAAB2AAIUAAHYBhVXBhUfAACSAAAYAABIBhgPBhfLBhcHBhbDAAEQAAHYBheXAAEMAABIAAIeBhmDBhlHBhkfAAB2AAESAAHSAAHYAAGaBiCDBiBjBiAlBh7HBh0PBhvLAAEaBhxJAAAOBhzfAACiAAIaBh2fAACiBh6JBh5LAABmAAIUAABqBh_XBh-fAACSAAAYAABIAAGaAACqAAE0AABEAAFgBm9bBm8lBkhjBiKZAAA2BjcDBiNFAADaBi3HBiiLBiRPAAEaBiZhBiUBAABcBiWJAABmBiYfAACiAABqBihRBicJAABmBigBBifXAAFUAAB8AACYAAFgBishBilBAABcBirJBioPAAAOBiqfAACiAAFEAAFYBi2BBixPBiwJAAAOAAFYBi1RBi0XAAFUAAEMAAFgAACYBjLBBjGPBjFXBjAJBi9hAABcBi_RAAHWAAFgBjELBjDfAABuAAF-AAFYAABQBjKLBjJJAABmAAC2AABsBjbhBjaXBjZfBjUPBjRJAADuBjTLAABuAAFYBjYLBjXJAABmAAC2AABsAAF-AABQAACYBkGBBjzHBjyFBjhhAAA4BjnPBjkLAABsBjmJAAFWAAFYBjxRBjuLBjrJAABmBjtXAAFUAAB8BjwXAAFUAAEMAAFgAACcBkFFBkEfBj9PBj4hAAA4Bj6LAABuBj8JAADuAAFYBkDLBkAhAAA4BkCJAABmAAAOAADIAAAmAACcBkgRBkfhBkaHBkZFBkQPBkNJAAFWBkPLAABsAAFYBkWLBkTJAABmBkVfAADGAABqBkYfAADGAAFEAACcBkefBkdXAAGCAADAAAAmAACOAAE0Bm7ZBlyLBlJHBk0FBknPAABsBkpJAAAoBkvhBksBAAA4BkufAADGAAESBkzRBkyfAADGAAESAAFgBlIDBk3PAAEQBk_hBk6BAAGGBk8JAAAoBk-fAAB2AAESBlHRBlCJAAAoBlGBBlFXAAFUAAD0AACYAAFgAAI6BlhDBlMFAAAkBlWBBlVXBlUfBlRRAAGABlThAAGGAAFgAAF-AABQBlgXBlffBlehBlbJAAAoBldRAAGCAAAcAACYAAF-AABQBlxXBlwfBlphBlmPAABuBloJAAAoAAAOBlvBBlsJAAAoBluPAABuAAAOAABcAAHQAAGKBmQFBmPJBl6HBl3PAABoBl5fAADGAAFEBl8DAAAkBmGhBl_BAAA4BmFRBmEfBmDXAAGCAAGKAAHQAAHYBmORBmNBBmMfBmLXAAI8AAGKAAHQAABcAAFgAAImBm6JBmtHBmihBmZPBmWBAAEwBmYDAAAOAAI6BmdBBmcDAAGGAAI6BmhDBmgfAAB2AAFEAAI6BmsRBmnPBmmDAAAOAAI6BmrBBmqXAAFUAAEMAACYAAFgBm5XBm4PBm3DBm0BBmzfAABqAAF-Bm2fAABqAAF-AAI6AABsAABQAAImAACqAAC-AABCCrOnCR_VB9mdBr7TBnEbAABCBnGlAAC-BpijBnJZAACqBoTLBn2FBnNJAAImBnbHBnQXAABQBnSPAABsBnUDAAI6BnYBBnXfAAF-AABqBnafAAF-AABqBnnhBneRAAFgBnkPBnhBAACYBnjXAAEMAAFUBnmDAAI6AAAOBnxPBnuBBnrDAAI6BntfAAFEAAB2BnwDAAI6AAGGBn1BBn0DAAI6AAAOAAEwBn4JAAImBoOHBoNDBoEhBn9RAAFgBn_BAABcBoBfAAHQBoDXAAGKAAI8BoMBBoHRAAHYBoJfAAHQBoLXAAGKAAGCAAA4AAAkBoSPBoRfAAFEAADGAABoBo9HBomDBoXXAAGKBoZfAAHQBohhBocBAABcBogJBofPAAAOAABuAAAoBolPBokJAAAOAAAoAABuBo8FBozBBoqXAABQBosfAAF-BouhAACYBoyJBoxRAAAcAAGCAAAoBo1XAABQBo3fAAF-Bo7RBo6hAAFgAAGGAAGAAAAkBpTFBpADAAI6BpSPBpLhBpERAAFgBpKJBpHBAACYBpJXAAD0AAFUAAAoBpRBBpQJBpPfAAESAAB2AAAoAAGGAAEQBphPBpgJBpbhBpYRAAFgBpafAAESAADGBpfBBpefAAESAADGAAA4AAAoAABsBr6ZBqpDBqABBpnRAAE0BpphAACOBpvHBpsfAAAmBpuXAADAAAGCBpxFAACcBp7PBp2LBp1fAAFEAADGBp6JBp5fAABqAADGAABmBp_JBp-LAAFYAABsAAFWBqUHBqDFAACcBqFfAAAmBqNPBqILAADIBqMhBqLJAAAOAABmAAA4BqThBqSLBqRJAAFYAADuAABuAAA4BqWFAACcBqohBqjPBqaRAAFgBqeLBqdXAAEMAAFUBqiJBqhXAAB8AAFUAABmBqnLBqmJAAFYAAFWAABsAAA4Br5FBrQHBq9BBquhAACYBqwXAABQBqyfAAF-Bq4PBq1LAABsBq3JAAC2AABmBq8JBq7LAAFYAABuAADuBrDPBrALAABsBrCJAAC2AABmBrFXAABQBrLJBrILAAFYBrKfAAF-AABuBrPhBrORAAFgAAHWAABcBrmLBrdhBrUBAACYBraPBrXRAAFgBrZXAAEMAAFUBrcJAAFYAAAOBrlBBrgJAAFYBrkPBrjfAAFEAACiAAAOAABcBr4PBrxhBrqRAAFgBrwJBrtBAACYBrvXAAB8AAFUAABmBr3BBr2JBr1fAABqAACiAABmAABcAAEaAADaAAA2BzvRBvABBr_hAAFgBtDFBsCbAABEBseZBsFDAAE0BsHjAACqBsJlAAGaBsPHBsMXAABIBsOfAAAYAACSBsXPBsWfBsTJAABqBsVLAAIUAABmAACiBsdLBscJBsbfAAIaAACiAAAOAAEaBsglAAGaBtCjBszJBsqPBslDAAHYBsnHAAHSBspfAAESAAB2BssLAAIeBswHBsvXAABIAAEMBsyDAAHYAAEQBs5HBs2XAABIBs4fAAAYAACSBtBLBs8DAAHYBtAPBs_fAAIUAAB2AAAOAAAoAAA2Bt_DBtSHBtHZAAE0BtJXAABIBtLfAAAYBtNjAAHYBtRbBtQlAADkAAIGAACSBtUZAAE0BtsPBtZJBtYXAABKAAEEBtjbBtclAADkBtgLBtfXAACMAAEEBtijAAHYAABmBtrfBtqLBtnlAAIYBtpjAAHYAAA2AAAoAADGBt2bBt1LBtwJAAIIBtylAADkBt0jAAHYAAFWAABsBt-JBt9LBt6lAAJSBt8jAAHYAAA2AABsAABoBuXHBuCXAABIBuEfAAAYBuWbBuHlAADkBuVjBuQLBuLJAADwBuNZAACqBuPPAAIwAABqBuUJBuTPAAHSAAEMAAAAAADaAACSButbBualAADkBusjBudZAACqBulLBugJAADwBukPBujXAACMAAEEAAAOBurPBuqJBupXAAD0AAEEAAAAAABsAADaBu_ZBu-fBuxjAACqBu9lBu4LBu1JAAEiBu3PAAIYAAAOBu8PBu7JAABqAAAAAABsAADaAADGAAAkBvChAAFgBxilBwLjBvGZAACqBvIbAADkBvoPBvXHBvQDBvNLAAEaBvPJAAAOAAAoBvWFBvTLAABsBvVJAAFWAAAoAAAkBvfLBvafAAIYBveFBvdDAADaAAB2AADGBvnJBvifAAESBvmFBvlDAADaAAB2AADGAAAoBv8HBvvDBvsXAAGKBvufAAHQAACSBv3JBv2FBvzLAABmBv1XAAGIAAEMAAAkBv7FBv6XAAGIAAGMAAAkBwGFBwDJBwALAABmBwCDAADaAAEQBwFDAADaAAAOBwKJBwJLAABmAABsAABoBwNbAADkBw7FBwgHBwfDBwSZAAGYBwYPBwVLAABsBwXJAAAOAAAoBwaXAAGIBweJBwdLAAAAAAEMAAGMAABcBwwPBwlZBwkDAAGYAABcBwpLBwoXAADCAAG6BwvDBwuXBwtJAAGmAAAoAAG6AABcBw0ZBwzDAAGYAABcBw6JBw5LBw4DAAAAAABcAAG4AABeBxhZBxQfBxHLBxAJAAEiBxEHBxDDAAAmAABcBxGPAAIYAABeBxLHBxKDAAAmAABcBxPPBxOJAABqAACkAABsBxYPBxXXBxULAADCBxWJAAB8AACkAACSBxgHBxfLBxeDBxdXAADAAACSAABcAABuAADGAAA0ByqjByDHBxmZAACqBx6DBx5FBxqbAAEABxwPBxtJAAAOBxvLAABsAAAoBx2LBxzJAAAABx1XAAGKAAGMBx4fAAHQAABuAAA4ByCbByBFBx-fAACEByAXAABwAAGQAAA4AAGGByFZAACqBypFBycPByRbByKDAAEAByQfByNJAAESByPLAABuAAECAAB2BybfByUJAAESByaDByZLByYXAAIqAAD2AAAoAAGGAAI4ByoLByjDBygbAAEAByiJAAAAAAEwBynJBymbAADwAAGGAAAOAADKAAA4BzMHBzLDBy8ZByvfAAAmBy7FByybAAAkBy2PBy1XAADAAACSBy6LBy5JAAAAAADuAABuAAA4BzKbBzJFBzAfAACEBzELBzDXAABwAAIGBzIJBzHPAAAOAAE6AABmAAA4AAA2AABcBzuFBznPBzabBzZDBzUJBzTXAAB4AAD2BzYLBzXXAACMAAD2AABmAABcBzmZBzlfBzeJAABqBzkDBzjLBziXAACeAAD2AABmAABcAAI4AAA2BztJBzsLBzrDAAAAAABcAADKAABeAAA4B3vjBzyZAACqB1IbB0ZHB0CFBz3lAADkBz5DAAEABz7fAACEBz9XAABwB0BBB0AhAABUAAAyAAGAB0ElAADkB0YBB0XhB0IDAABcB0QLB0LPAAI0B0NJAADwB0PfAAIyAABqB0WJB0TPAABeB0VXAACoAAEMAAAAAAAyAAAcB0blAADkB03BB0gFB0fhAABUAAAyB0sLB0jJAADwB0nPB0mXAACMAAEEB0rDB0qhAABcAAAyAAAOB02PB0xJB0wXAAD0AAEEB01DB00hAABcAAAyAAAAAABsB1HFB06DAAEAB1CPB1BXB0-JAAD0B1ALAACMAAGgAAFUB1GJB1FLAADwAAAQAAAOAAAcB2CHB1dDB1YPB1NJAAAOB1XLB1QlAAEaB1WhB1TBAABcB1VFAABsAAAcAAAyAAAoB1aXAAGKB1cfAAHQAACSB2BBB1whB1nPB1mFB1jLAABsB1lJAABeAAAoAAAkB1pfAAIyB1vJB1uLB1tFAACkAAAkAABuAABqB2AlB1_FB14PB11LAABsB13JAAFWAAAoB16XAAGIB1-JB19LAABmAAEMAAGMAAAkAAAyAAFqB3QBB21FB2gLB2TPB2MhB2JDAABcB2LfAAIWAAB2B2SlB2PDAADaB2RfAAIYAAB2AAAyB2ZJB2WhAACkB2YlAABmAAAyB2fDB2chAABcB2elAADaAAAyAAAOB2sPB2rJB2oDB2lhAABcB2nlAADaAAAyB2qfAAESAAB2AAAoB20DB2vlAADaB2zfB2yhAABcAAAyAABuAAEQB3DPB3CfB25JAAESB3BLB28lAAIYB3ADB2_hAABcAAAyAAAkAAAoAADGB3PJB3OLB3HlAABmB3NfB3MDB3LhAABcAAAyAAAkAADGAABsAABoB3ufB3lPB3YlB3VLAAIYB3XJAAESAAAoB3kFB3bJAAESB3jhB3iDB3hLB3gXAAIqAAFUAAAoAAFqAAAyAAAcB3tLB3sJB3rFB3qDAAAAAAFqAAAcAAGqAAAQAAJMB7dlB3ybAADkB6EBB47hB4WHB4HZB34DAACOB4CLB37PAADKB39FAAA4B3_fAAIyB4BXAACoAACSB4EXAACoB4GfAAIyAACSB4RPB4KLAADKB4MFAAA4B4QJB4PDAAAOAAAkAAAoB4TfAAIyB4VXAACoAACSB4YFAAA4B4oZB4nfB4cDAACOB4iLB4fJAAEiB4hPAAIYAAAOB4mPB4lJAABqAAAAAABsAADGB40PB4zfB4sLAAIYB4yDB4xJB4wXAAC8AAEEAAAoAAAkAADGB46JB45LB44DAAECAAAkAABsAABoB6DZB5gLB5PfB5APAAIYB5CJAAEiB5KHB5FDAAAmB5JFB5IXAAGIAAJIAAGuB5OFB5NDAAGYAAAOAAH6B5XFB5WXB5TDAAGYB5VHAAGIAAI-AACSB5fXB5aPAADCB5eDB5dHAADAAADGAAGuAACSB5wDB5nHB5kfAAAmB5mXAADAAACSB5pFAAGYB5vPB5uJB5tXAAB8AAEEAAF0AABsB6CFB57HB50XAAGIB56PB55JB54fAABqAACSAAF0AAEMB6BPB6AJB5_fAABqAAI-AAF0AAE-AAGuAAFaB7cFB6zHB6gZB6JDAAGYB6XLB6MPAABsB6UJB6PpAAEcB6RXAAGIB6TfAAEiAACSB6WXAAGIAAHWB6ZXAAGIB6fJB6ePB6dfAABqAACSAAEMAAGgB6qLB6jPAABsB6lXAAGIB6pDB6oJAAAAAAGMAAFqB6yJB6xDB6uPAAAOB6wXAAGIAAEMAAFqAAAoB7HZB6-LB69fB64JAAEiB66PAAIYB68DAAGYAAAOAAJMB7GPB7BDAAGYB7FJB7EfAABqAAJMAAGgAAAQB7VPB7UfB7LLAAIYB7ThB7SDB7RJB7QXAAGmAAFUAAAoAAFqAAFaAAJMB7bJB7aDB7ZLAAAAAAAQAAFqAAGqAAAcB9lhB8sBB79HB72ZB7jDAACOB71FB7mbAABUB7uLB7pPAABsB7rJAACgB7tXAACoAAIEB7yPB7xJAADYAABmB70XAACoAAEMAADaB78bB75fAAIyB77XAACoAAIGAAA2B8XFB8UZB8BDAACOB8LLB8EJAACgB8KPB8HbAABUB8JfAAIWAACiAAAOB8TPB8SJB8PbAABUB8RfAABqAACiAABmAAEaB8WbAABUAAA2B8rDB8aZAACOB8kPB8jbB8iXB8fJAAC8B8hLAACMAABmAAEEAAA2B8qJB8pLB8obAAIAAAA2AABsAAFWAADaB9kDB9JHB84ZB8xfAAAmB8zXAADAB83bB82FAAAkAAAcAACSB9IbB89fB88FAACEAAAcB9DLB9CXB9BFAABwAAAcAAIGB9HJB9GPAAAOAAE6AABmAAA2B9jFB9ePB9VbB9QJB9PXAAB4AAFUB9ULB9TXAACMAAFUAABmB9dZB9cXB9ZJAAB8B9bLAACeAABmAAFUAAA2B9iLB9hJAAAAAAHmAAAQAAAcAAHwAAAyCLiXB_RTB9qlAAC-B-kHB9tFAABQB-BjB9wDAAGKB96JB9zLAAIkB91PAAD0B95bB94fAABMAAAMAACuB-AbB99fAABMB9_ZAAFoAAAiAADMB-XLB-EPAAEMB-IbB-HfAABMAAAMB-WJB-RBB-MRAABIB-QpB-PDAAHIAADaAABiB-VZB-UDAAHIAADaAAA2AACmB-jZB-ibB-fBB-cRAABIB-eDAAG0AADaB-hDAAG0AADaAACuAABaB-8PB-nLAAEMB-7bB-yZB-rJAAA8B-tfAABMB-xFB-wDAAAkAAAaAAAUB-0fAABMB-6DB-5JB-4jAAD0AABaAAAiAAAmAACuB_QfB_HZB_AbAABMB_GLB_DJAAEgB_FjAAEWAACmAACuB_JbAABMB_PLB_OjB_NJAAIkAAAiAAA2AACuAAAMCFBRB_UhAAFOCBcBB_XHAABICAvfCAAPB_rJB_cDAABKB_ejAAD0B_kLB_hlAADCB_jFAAIUAADaB_oFB_nbAABGAACuB_qZAABqAADoB_3LB_ulAADCB_wbAABuB_2ZB_zDAAF2B_1FAAIUAADMAAAiB__ZB_6DAAF2B_-FB_9bAABGAACuAAAAAAAiCAYZCADDAAF2CANFCAGbAABGCAIlAAGaCAMLCALJAAIaAAAOAACuCAXLCAWJCARlAAEiCAVpCAUjAAEWAADaAABiAAAOAABsCAkFCAbbAABGCAdlAAGaCAjLCAiJCAhjAAIeAAA2AAAiAACuCAuDCAtLCAsJCAplAAJSCArjAAHYAAICAAAiAABsAADyCBbPCBEDCAzJAABKCA9FCA2lAAGaCA8ZCA5bAAAkCA7jAAHYAACmAAAiCBDbCBCLCBBZAAFkAAAiAAAUAACECBQFCBPZCBIlAAGaCBOJCBLbAAA6CBNjAAD0AACiAAAaAAAmCBabCBZZCBYLCBVlAADCCBXJAAAoAAAaAAAUAAAmAACEAAAMCDGPCCFlCBgLAADCCBujCBjJAAD0CBtZCBqHCBnDAAGKCBpFAAGIAAAACBsbAAA2AACuAAAiCB6FCBxHAAGICB5DCB0JAAGmCB4ZCB3bAAAkAACuAAAiAABcCCEZCCDJCB-fAABqCCCHCCBDAAAOAABcAAAUAACkAADiCCpjCCUHCCJDAAGKCCRZCCMJAAD0CCQFCCPLAABsAAECAAA4CCTJAAD0AAAiCCafCCXJAAD0CCZZAAEWAAAiCCobCCjDCCiFCCfJAAD0CChZAAAkAAAiAAA4CCnZCCmJAAD0AAAaAAAmAAEuCC7ZCCwbCCvFCCuDAAAkAABcAAA4CC2HCC1JCC0DAAAOAABcAACmCC6fCC5JAABqAACmAAEuCDFbCDELCDDDCDCFCDBJAAAAAAAiAAA4AABcAABaAAA2CEWHCDhDCDKjAAGKCDOZCDNfAAB2AAAMCDcLCDbpCDUFCDTJAAAAAAAiCDaJCDZbCDYfAADgAAAMAAA0AAAiAABiCDglCDfFAAGIAADiAABaCDzFCDypCDllAAGICDrZCDqjCDpfAAEWAAAMAABcCDxLCDwbCDvfAADGAAAMAAGGAAGSAABiCEJZCEAJCD_lCD6LCD5fAAEiAAAMCD-fCD9jAAEWAABcAAAMAAA4CEIbCEHjCEGpCEFfAAEWAAAMAABiAABcAADMCEVLCEUbCETpCESJCERjCEQlAABmAAA4AABcAAAiAABiAAAkAADoCEwZCEvfCEupCEbjAAEWCEtJCEkLCEflAAEiCEjDCEiFAAAAAAA4AABcCEslCErDCEqFCEpbAAAkAACuAABsAABcAADKAABeAABiAAAMCFADCE_jCE6LCE5JCE2lAABmCE4FAAAAAAA4AAAiCE-FCE9lAADaAADKAABsAADsAADyCHFHCF8jCFFDAAGKCFdPCFQLCFJlAADCCFPhCFMBAACoCFOFAABsAAAcAAAyCFSJAAD0CFcZCFbFCFWlAAGICFaBCFZhAACoAAAyAAGgAAAAAAAiCFhZCFgfAAEWAAAMCFxBCFoFCFllAAGICFnhAACoAAAyCFwJCFrhAACoCFvLCFulAABmAAAyAADoAAAiCF7LCF6FCF1lAAGICF5bCF4fAADGAAAMAAFqAAAcAAGiCGilCF_FAAGICGDhCGCBAACoAAAcCGXLCGGPAADCCGMZCGLfCGKDAAB2AAGuAAAMCGWbCGVpCGUDCGTJCGSfAADgAAAMAAAiAAGuAABiAAFaCGhZCGgJCGfDCGcPAAAOCGefAAB2AAAMAAGuAAF0AAGECG2ZCG1hCGmBAACoCG0DCGrbCGqFAAAkAAAcCGzJCGuPAAAOCGyLCGxFAAAAAAAcAACuAACmAAHwAAAyCHELCHDbCHChCG7BAACoCHBFCG-PAABsCHAfAADGAAAMAAAcAAAyAAA2AABaCJjPCIOfCHjLCHKlAADCCHQjCHNJAAD0CHPZAAEWAAAiCHSbAABuCHihCHbFCHWBAACUCHaZCHZJAABqAACmAAA2CHhZCHgDCHfBAAIoAAAcAADaAAA2AAAyCH5JCHmjAAD0CHoZAABqCH4hCHxDCHwlCHtBAAC8CHvFAAGmAAAcAABaCH3lCH2BCH1FAAA4AADoAAGiAABaAAGECINZCH8jAAEWCIMhCILlCIEBCIBDAAIoCIDFAAA4AAAACIKDCIJFCIIbAAAkAACuAAAcAAGgAABmAAF0AAAiCJSbCIzLCImDCITlAADCCIdFCIchCIXBAACUCIZJAAAACIbZAAAkAAAiAAAyCIlBCIkhCIhJAAC8CIjZAAFsAAAiAAAyAAAcCIyZCIplAADCCItFCIsJAAAoAAAaCIxjCIwJAAAoAAAaAADaAAAmCJDDCJCFCI3ZAAAkCI7jCI6JAAD0AAAiCJBJCJAhCI_BAAC8AAAWAAGEAAAiAAAUCJRZCJIjCJHJAAD0AAAaCJQBCJPFCJOhCJNlAAA4AAAwAAAuAAAUAAAWAAAmCJiBCJhLCJgFCJXlAADCCJdjCJaDAAIqCJcJAAD0AAAaCJfhAACUAAAyAACEAACuAAAgCLhfCKoZCJnjAAEWCKTLCJ8JCJrlAAEiCJzFCJubAAAoCJyBCJxhAAEYAAAyAAJOCJ7BCJ6pCJ5DCJ4hAAIoAAAyAADaAABiAAAcCKIBCKBhCKADAAIoAAAOCKHFCKGbCKFDAAAkAAAOAAJKAAH6CKShCKRlCKQDCKPFCKObAAAkAAJOAAAcAAAOAAHmAABeCKnBCKilCKZhCKYFAAA4AABsCKhJCKgDCKfFCKebAAAkAACuAABsAAE-AAF0CKmDCKlhAAIoAAAyAAEaAAAQCLMLCLLJCK4jCK3DCKulAABmCKwFAAAACK2BCK1pCK0hAABcAAAyAABiAAAcAADyCLChCLBDCK8FAAAACLAlCK_BAAECAAAcAAICAADyCLKBCLJFCLIpCLHDAAAAAADyAABiAAIMAADsAAAiCLgBCLZjCLYDCLTlCLSFAADaAABsCLXpCLWhAABcAAAyAABiAADyCLflCLehCLdFAAA4AABsAAGEAABaAAAQAAAMCR-PCQFLCM2fCLnTAAFECMRJCLqZAABqCL-BCLzFCLuhAAIWCLwRAAIUCLylAAIYAAAyCL9HCL2jAAESCL4hAAIyCL6DAAAOCL8lAAIYAADaAAEECMKHCMBDAAAOCMDlAAIYCMFbAABuCMJRCMIhAAFgAAGGAAFqCMMlAAIYCMQhCMPRAAFgAAFUAAD2CMhHCMUFAABsCMgDCMXjAAHQCMdhCMaBAAIyCMcRAAFgAAAcCMfZAAB2AAAiAAH4CM1FCMsBCMlhAAIWCMnRAAIUCMrjCMqZAAEWAAAiAAFmCM0ZCMvlAAIYCMzhCMyRAAFgAAFUAAD2AAAiAAEECOWHCNfTCM6lAAC-CNUjCNHBCM-hAADUCNAJAAImCNCRAAAQCNGbCNFZAAFoAAAiAAGCCNJFAABsCNPbCNMZAAFoCNOJAAImAAAiCNTRCNShAAFgAAA4AAIuCNWpAAFMCNeZCNdbCNaDAAEQCNcFAABsAADaAAEsAACsCNhFAABsCOVbCN0DCNlZAAEQCNpjCNoJAAAOAAAiCNzpCNwhCNtBAAEeCNvRAAFgAAAcCNyJAAAOAAAiAACsCOAhCN9BCN8JCN5jAABeCN7lAADKAADaAAH4CN_RAAFgAAAcCOKjCOJJCOElAABmCOIBCOHRAAHSAAAyAAA4AAH4COUBCOTJCOOZAAAoCOSlCORpAADEAACsAADaAAH4AABcAACSCPoDCPZFCO6BCOlTCOcjAAI6COelAAC-COgpAAFMCOkZCOjbAAAkAAEsAACsCOvlCOohAAA4COqjAADaCOsJAAAACOuRAAGaAAFmCO1jCOyhAABcCO0RAAHYAAAyCO5ZCO4bAAAkAACSAAIGCPGTCO9jAAI6CO_pAAFMCPFZCPCbAAAkCPElAAC-AAEsAACsCPYbCPJZAAAkCPRjCPMlAADaCPQhCPPRAAFgAAFUAAD2CPXhCPWpCPVRAAFgAAFUAACsAAC0AACSCPnbCPmTCPdpAAFMCPhZCPglAAC-AAHqCPljCPklAAC-AAHqAACsAAEEAABwCQEZCPtbCPsJAAAoAAAICQDFCPylCPxTAAC-AACSCP6hCP5TCP4JCP3pAAFMAAEsAAAIAACSCQCBCQBJCQATCP_jAAImAACiAACSAAAIAAEuAABwAAAmCRXHCRMJCQZfCQKjAAESCQMZAABqCQSBCQRlCQQTAAC-AAAqAABaCQWFCQVTAAF-AAAqCQYDAAAOAADoCRLTCQclAAC-CQ4hCQpjCQgBAABeCQiRAAFgCQobCQlDAAAOCQnZAAFoAAFyAACuCQ3ZCQ2bCQxBCQuDAAAOCQwFAABoAADaCQzFAABoCQ1RAAFgAAHkAACuAABaCRKbCRBZCQ8FAABoCRABCQ_RAAGqAABAAAA4CRDDAAAOCRJBCRIjCRHRAAHSAABAAABaAAGSAACuAAAqCRWZCRVbCRUTCRRjAAFoCRTlAAC-AABmAAAqAACuAAAiCR9FCRyZCRxbCRwTCRdjAAFoCRlBCRgRAAAcCRihAACYCRklAAC-AABACRnlAAC-CRvhCRqDAAAkCRuJCRtfAABMAAAwAAAIAAI2AAAqAACuCR8DCR3lCR2TAAC-AAAqCR7jCR6TAAI6AAAqAABaAADAAAAGAAAKCfpfCZKXCUfZCSEjAAEWCToLCSNPCSIJAABqCSKlAADCCSMTAAEMAAH-CS7JCSQlAAEiCSmBCSZDCSUHAAB2CSWFAAAACSYTAAEgAAH8CSlFCSchAAEYCSeTAAEgCSgbAAAoCSkRCSjdAAIgAABCAAAyAADaCSyFCSpbAAAoCSrTAAEgCStDAAAACSxRCSwhAAFOAABcAAHwCS0TAAEgCS6RCS5HCS4DAAB2AADaAAH8AAAcCTbHCS-DAAB2CTOFCTJBCTChAACoCTEbAADGCTGTAAEECTIlAAGIAAH-CTLlAAGICTNTAAEEAAH-CTWhCTRBAACoCTVTCTUlAAF4AADaAAHyCTaRCTZBAAFUAABcAAGcCTjBCTiDCTfhAAIoCThRAAGAAAGcAAAOCTnRCTmhAAFOAABeAAFSCUeTCUDBCT0hCTtHAACoCTvDAAIoCTxFAAEOCTzlAAF4AADaCUARCT3bAACSCT5DAAGACT7FAAAcCT_JCT-lAAF4AADaAAAACUClAAF4AAA-CUTFCUGHAAEECUIlAAF4CUSJCULPAABqCURhCUObAACSCUQRAAFOAAFSAADKAABmCUVlAAF4CUdJCUYPAABqCUcHCUbDAAB2AADaAABsAABmAAAsCW9bCViHCUjFAADGCVfLCVGlCUnPAABuCU3hCUqBAACoCUsTAACSCU0DCUvjAACiCUxdAADkCUzRAAFOAAAcCU2dAADkAACcCU5dAADkCU_jCU8DAACiCU-TAACSAACcCVBTAACSCVFRCVEBAAFUAACyAAFACVODCVJJAADgCVLjAAGKCVNTAACSAAH-CVQTAACSCVWhCVTBAACoCVVRAAFOAAAcCVeRCVddCVcjCVbJAADwAAHyAADaAACcAAAyCVhTAACSAAAsCWMPCVlLAABuCWJJCVojAAD0CV6FCVvdCVsDAAB4CVuTAACSAAAsCVzhCVyTAACSAAAsCV5RCV2BAAI8CV4DAADSAABcAAFACV-lCV9TAACSAAAsCWChCWBTAACSAAAsCWIRCWHBCWGDAAHWAADaAAA4AAA-CWLTAACSAAAsCWOTAACSCWsdCWRlAADkCWrFCWqLCWZBCWWhAABUCWYRAAIuAAAyCWjJCWiRCWdDAAAACWfhAAFOCWhjAADwAABcAAFSCWpRCWojCWnDAAEAAAAOAAH-AAFSAAAsAAH8CW8LCW7FCW6JCW3hCW0BCWzDAAAAAADyCW2RAAFOAAFSCW5DAAAAAADyAAAiAAH8AAAsCYLTCXAlAAF4CYKjCXfJCXEPAAD0CXGLAAIkCXSHCXJDAAGKCXPBCXMhAACoCXOFAAEEAAAkCXRFAAEEAAAkCXaBCXZFCXWhAAEOCXYRAAAcAAA-AABsCXeRCXdhAAFOAADKAAFSCX5DCXiHAAGKCX4LCXvhCXsFCXnPAAEMCXpBAABcCXrRAAFOAAFSCXuPAAEMAABoCXxPAAEMCX3BCX2FCX1RAAAcAAJCAABoAAEwAAAoCYJFCYCBCX9hAAEOCYBLCYARAAAcAAJCAAAoCYILCYFPAAEMCYHHAAEEAAAOAAAoAAAkAAA2CZJJCZILCYTPCYQlAADCCYSjAAD0AAA2CYxDCYajCYXHAAGKCYZFAAAAAAH8CYmhCYhBCYeHAACoCYglAAECAAA2CYjFAAAACYlRAAFOAAAcCYwdCYpFAAAACYvRCYuBCYtHAAFUAAH8AAA0AAFaAABCCZHdCZGHCY9BCY2hAACoCY6lCY5FAAGIAAAkCY8RAAFUAAAyCZBlCZAFAAGIAAAkCZFRCZEhAAFOAAGGAAFqAAG2AABCAAAsAAHGCb6HCb5PCZ6LCZXJCZQbAABuCZSZAABqCZUjAAESCZWlAAIYAAA2CZZbAABuCZxZCZcjAAEWCZelAAIYCZohCZhBAAIyCZnTCZkDAAB2CZmFAABsAADaAAH-CZwRCZvTCZsDAAB2CZuFAABsAADaAAH-AAGcCZzlAAIYCZ5jCZ2DAAHQCZ4FAABsAAAkAAA2Ca8JCZ9jAAESCZ_ZAABqCardCaSbCaDFAACECaFlAADkCaNBCaIhAAIyCaMRCaLTAAAgAAAsAAA-CaRRCaQDAAAOAADaAAGoCaehCaVBAAIyCaXDAAAOCadRCaclCabTAAAyAAAsAAA2AAGkCaqRCahDAAAOCapFCaolCanBCamTAAAcAAAsAABcAAA2AAAkAAGwCa7bCauFAADGCa2BCaxhAAIyCa1RCa0TAAJMAAAqAAFACa6RCa5DAAAOAADoAAGoAACuCbedCbHjCbAZAACqCbGbCbDFAACECbFDAAHQAAAAAAAoCbdlCbKbAADkCbcZCbNDAAAmCbbFCbWhCbRBAAA4CbVTCbURAAAyAAGeAAAsCbaRCbZpAAHqAAEKAAGcAAAAAAAoAABmCb4ZCbhjAAEWCb3TCbuhCblBAAIyCbpFCbobAADGAACuCbtRCbslAAAyAABmAAGoCb2RCb1bCbyFAADGCb0BAAJMAACkAACuAAFmAAAqAAAiAAAECfoPCd3LCcsJCb_ZAABqCcBlAAIYCcbFCcOBCcFhAAIWCcHbAABuCcLTCcKjAAESAAA2CcNjAAESAAA2CcQDAAAACcaRCcXhCcUTAAFQCcWbAABuAAG0CcZjAAESAABcAABICcrTCckRCcfhAAFQCchbAABuCcjjAAESAAA2CcqBCcnjAAESCcpbAABuAAA2AABIAABQCculAAIYCdYFCdJjCcyZAAEWCc8BCc1hAAIWCc3bAABuCc7TCc6RAAAcAAJCAAHGCdIRCdHDCdETCdBhAAFQCdDbAABuAAJECdGbAABuAAHGAACWAABICdRhCdMBAAIWCdQRCdPTAAFQAAH-AABICdXRCdWBCdVTAAAcAAH-AAEGAAGcCd2TCdrRCdoZCddjAAEWCdnDCdghAAFQCdmBCdjbAABuCdldAAFIAABwAAA4AACWCdqbAABuAAJGCd1BCd0DCdzhCdwZAAIoCdybAABuAAJGAAFGAACWAABIAABQCfnFCe4JCd7jAAESCefBCeUdCeLDCeAbAACCCeCZAABqCeGhCeFlAAA4AAA2CeKRCeJTAAAcAAAsAAGwCeTlCeOhAAA4CeSRCeRTAAAcAAAsAAFKAAB-CeWZAABqCeeTCedlCeahAAA4CecRAAAcAAFAAABaAAAqCehZAABqCexdCeobCellAADkCenDAACCAAB-CewhCevRCeuTCetlAAAyAAA2AAAsAABIAAGyCe3hCe2DCe1bAADSAACuAADAAAC0CfSdCfBjCe8ZAACqCfADCe_bAAEAAAAoAACWCfRlCfKBCfFhAAA4CfJTCfIRAAAcAAGcAAAsCfQRCfPTCfOhAAAyAAEGAAAsAABIAABmCfmDCfXjCfWZAAEWAAAiCflZCfkTCffhCfcBAAIoCfebAAAkAACuCfjRCfiBAAAcAAEGAAFmAAAqAAAiAAAIAAACAAAECrNPCmSLCjjJCgaXCgDHCfwlAADCCfyDAAAOCf0TAAEMCgCbCf9hCf4BAACoCf6ZAAAoCf8RAAFOAAF2Cf_FAABsCgBjAAD0AADaAABMCgFlAADCCgPbCgIZAAAoCgODCgLFAAAACgNTAAEMAAF-AAB2CgZFCgWhCgTBAACUCgVTAAEMAABMCgYTAAEMAABMAADGCiOHChbbCgeZAAAoCggDAAAOChCBCgplCgkhAADKCgmjAABmCgopAADEAAE4CgvhCgsjAABeCgupAAEeAAE4Cg7TCgyRAAAQCg4jCg1FAABsCg3dAADwAAJACg6FAABsAADaChBjCg-FAABsChAdAADwAACcAAIGChaRChJlChGjAABmChIpAADEAAE4ChXjChQTChNhAAF0ChPFAABsAAA4ChSdAADwChWhChVFAABsAACcAAC4ChZFAABsAADaAAF2Ch1lCheFAABsChqBChpTChihAADKChkjAABmChmpAADEChoRAAAQAAHcAABMCh0RChzTChujAABmChwhAAAyChypAADEAABkAABMAABGCiNTCiCRCh5BAAAQCh7FAABsCiBhCh-jAAF0CiADAAAOAADaAAA4CiEFAABsCiMBCiLhCiIDAAAOCiKjAABeAADaAAE8AABGAABMCi0bCiRZAAAoCizDCiUFAAAACiyTCilBCielCiZhAAECCibjAABmCidpAADEAAE4CiihCihpAAEqAAHqCikRAAGgAAFGCixRCislCippAADECirjAABmAAE4CiwhCivpAAFeAAHqAAA4AAAYAABQAAB2CjiFCjNBCjMTCjBhCi6DAAAACjAZCi9lAAA4Ci_jAACkAACiAAB2CjDDAAAACjFRAAAcCjLlCjKZCjJjAABmAAFKAAB2AAE8AABMCjhRCjgTCjZlCjSDAAAACjUhAAAyCjYZCjXjAABmAABcAAB2CjfhCjcjAAF0CjeDAAAAAACiAAI4AABMAAAYAADGCkzHCkElCjnXAADCCjvbCjuZCjrjAAA2CjtpAADEAAEKAACGCjxFAABsCkDTCj6RCj5DCj2jAAEaCj4pAADEAAEKAADOCkCBCj9hAADKCkBjCkADAAEaAADOAAGcAABGAABMCkcbCkbZCkIDAAEQCkKFAABsCkaTCkVhCkQBCkPjAAG4AADaCkURCkTjAAFaAADaAAGeCkZRCkYBAAAQAAA4AAH2AAHyAACGCkyTCkfFAABsCkpRCkojCknDCkkhAAE-CkmBAAAQAAA4AADOAACaCkxBCkwhCkvjCkuDAABcAADOAACaAAE8AABGAABMCltbClKXClJZCk4lAADCClGFCk7DAAAkClBBCk-hAACUClAdAACMAAAaClFRClEdAACMAAAaAAAYClITAAEMAAF-AACGClsDClrZClOFAAAkClqTCldBClWhClTlAAGGClVpAAFuAAHqClYRAAFqClcjClblAAA2AAFGAAGcClpRClklClhjAAA2CljpAADEAAEKClohClnpAAFeAAHqAAA4AAAYAABQAACGAACWCmRFCmQTClxXAAEMCmPDCmClCl7BCl2hAAA4Cl4jAADaCl6RAAAcAAGcCmBRCl-jAADaCmApAADEAAEKAAAYCmKhCmJjCmGBAABcCmIRAAGuAAAYAACaCmORCmNBAAAcAAI4AAE8AACWAABMAADGCrMbCphZCn8FCm7lCmYjAAA2CmgXCmbHAAGICmdDAAAkCmfTAAF4AAAsCmiDAAAkCmoHCmlJAABoCmnpAAHqAAEKCm6JCmzBCmsdAADkCmyTCmvRAAAcCmxhAAA4AAFKAAAqCm5RCm4TCm3hAAAyAABcAAAsAAAYAACWCnrjCnOhCm_BAAA0CnJHCnCDAAAkCnITCnFJAABoCnHRAAFaAAGeAAAsCnNRCnMTAAFaAAAsAAAYCncHCnRDAAAkCnbTCnUXAAEECnaRCnXBAAAcCnZJAABoAAECAAA-AAAsCnqRCnfdAACqCnpTCniBAAAcCnoXCnlJAAD0CnnDAAAkAAAaAAD4AAAsAAA-Cn7JCnuHAABoCnyXCnxTAAGMAAAsCn2BCn1DAAAkAAB-Cn6RCn5DAAAkAAB-AAAYAABmCpgHCozJCoWBCoJhCoCXAACoCoEDAAAOCoGlAAEwCoIjAABeAADaCoVTCoMXAAGMCoORAAGqCoUlCoRjAAA2CoTDAAAOAAGsAAA-AAAsCoyRCodXCoajAAD0CocTAAGMAAAsCoplCogdAADkCooTCojjAAA2ColDAAAOConhAAAyAABcAAAqCoxTCoujCothAAFaAAA4CowDAAAOAADaAAAsAAGoCpLjCpKDCpBBCo4hAABcCo6dAACqCpATCo9RAAFqCo_lAAA2AAA-AAAsCpDlAAA2CpJRCpITCpHhAAFaAAA4AAAsAAGoAAAACpfTCpelCpXhCpUBCpRXAACoCpTDAAGGAAAACpWRAAAyAAGoCpdRCpcBCpbDAAFqAAAAAACkAAGcAABmAAAsAAASCrLJCqYHCplDAAAOCp9lCp8FCppXAAGICpxBCpshAAA4CpupAAHqCpwjAAFWAAE4Cp7RCp0dAADkCp6TCp3jAAFWCp5pAAHqAACsAAAqAAF2AAJUCqLBCqKjCqBhAABeCqJRCqIFCqFXAAD0CqHTAAAcAAAsAAJUAAA-AAB6CqXRCqWjCqVhCqQXAAD0CqUTCqTFAAH6AAJUAAAsAAGOAAB6AAF2CrKFCrJDCqgXCqdlAAGmCqfjAAD0AAB6Cq2BCqrjCqkhAABcCqmlAADaCqqRCqpTAAAcAAAsAAA-Cq1lCqudAADkCq0TCqxhAAA4CqzRAAAcAAFAAAAqAAB6CrIRCrBlCq6dAADkCrATCq9jAADaCq_hAAAyAAC0AAAqCrHjCrGTCrFhAAGuAAD4AAAsAAB6AAAYAAB2AAASAACGAACwAAISDBmPC3TLCx-JCuPHCrUDAAAOCrWFAABsCtAZCsRlCrajAABmCr0TCrdbAAAoCrnBCrgpAADECriXAAEMCrkRAAAQCrmhAADKAAFOCrzdCrqpAADECrsXAAB8CryhCrvRAAAyCrxVAAFYAAHYAABcAAEACr2bAAAoCsEBCsDVCr6pAADECsARCr9XAABICr_fAAAYAACSCsChAADKAAGuAAI6CsQVCsPhCsIpAADECsOdCsLXAAB8CsNfAABqAACSAAEAAABcAAI6CspTCsUbAAAoCsodCsXVAAFYCshRCsaXAAB8CsgjCsdhAAF0CsfBAAAQAAA4AADaCsnBCsmhCsljAABeAADaAAFgAAGaAADkCs_VCs0BCszXCsuRAABICswbAAAoCsydAAB8AADkAAF4Cs-hCs3bAAAoCs9RCs8jCs7XAAHaAAF4AADaAAAcAAA4AAC-CtoBCtbjCtElAABmCtSTCtHRAAAQCtRbCtOVCtLfAABMCtNdAABCAAGYCtQhAABeAAFgAAAkCtaVCtXRCtWXAABIAAF4CtZhAABeAAAyAAC-CtnlCtiTCthbCtgfAABuAAEWAAAkCtmbCtlfAABuAAEWAAAkAADaCuAjCtrlAABmCt_hCt0RCtvTAAF0CtzVCtyXAAHaAAF4AAC-Ct-VCt9TCt8bCt5fAABMCt7XAAEMAAGAAAAkAAAcAAGaAAA4CuObCuFTCuEfAABuAAEWCuNhCuMlCuLdCuKfAABuAAEWAACqAADaAABcAAAkCwPXCvYfCuTZAABqCuVbAABuCu3jCuYlAABmCuaTAAEMCu2VCuphCueRAAHaCukFCuhBAACkCujDAAAAAAFqCuoDCunBAABcAAAcAAAkCuxBCuwRCutDAABKCuvFAAIUAAAkAAAyCu1FCu0DAAAAAAGGAAA4AAC-CvJDCu6TAAEMCvIlCvBBCu-RAAHWCvAhAAECAAFaCvDFAAAACvHhCvGpAADEAAG-AAA0AAA2CvXFCvMTAAEMCvWlCvRBCvQpAADEAAJQCvVhCvUpAADEAAJQAABcAAA2AAAkCvuZCvbbAAAoCvdTAAEMCvtFCvqlCvlBCviDAAAACvkjAABmAAHQCvnjAABmCvpDAAAAAAHQCvsdAAB8AADkAADGCwOjCwNDCvylAABmCwABCv1RAAHWCv3FAAAACv5TAAEMCv_VCv-bCv9hAABcAAAyAADGAAC-CwMhCwDTAAEMCwLVCwGRAAHaCwKbCwJFAAAAAAAcAAJMAAC-AAIyAAB2AAEWCxJfCwwlCwTjAABmCwvDCwiBCwXFAAAACwZZAABqCwhTCwcVAAFECwehAAECCwgRAAGgAAFOAAEECwkZAABqCwuhCwnbAABuCwpFAAAACwtTCwsRAAAyAAFUAAEEAACoAAGKCxIFCxHTCw0bAABuCw-BCw3RAAAcCw9hCw6jAACkCw8ZAABqAAA2AAFOCxGhCxDjCxCRAAF0AAFUCxFZAABqAAA2AACoAAF4AAGICxlBCxYFCxNDAAAACxXjCxQlAABmCxWTCxThAACkCxVRAAAcAAFOAAF4AAGKCxklCxbjAABmCxjDCxiTCxhZCxgbAAAoAADGAAEWAAEEAAGKAAGICx9hCx8RCxzTCxqjAAF0CxyDCxxZCxuFAAAACxwlAAAyAAGIAAEWAAGKCx7FCx2DAAAACx6jCx5lAABmAAF4AAGKAAEEAAFUAACoCz0HCzZZCyoDCyDbAAEQCyHlCyGjAAEaAAD8CyhTCygdCyLVAADICyXRCyOBAAAQCyWjCyRFAABsCyTfAAAmCyVhAAE-AAA4AAD8CyfhCyejCybBAABcCydFAABsAAGaAAD8AAFgAADkCynVCymdCylXAADAAAF4AADkAAC-CyqFAABsCzYlCyvbCyujAAA2AAD8CzHTCy6BCyzhAADKCy3VCy2fAAFEAADQCy5RAAAQAAFgCzAVCy9pAADECy_fAAFEAADQCzGRCzFjCzEfAAE6AADOAAD8AAGeCzXVCzOBCzNjCzMfAAE6AADQAAD8CzWhCzVdCzUjCzTfAAE6AADQAAD8AADMAAD-AAHyAAH0CzdbCzcfAABuAACKCzzlCzgFAABsCzuBCznTCzmjCzlDAAEaAAAkAAD8CztVCzsjCzrDAAEaAAAkAAD8AAHGCzyDCzxjAAEaAAD8AAAkAAF8C2YDC1zZC0AlCz_jCz6bAAA2Cz8fAAE6Cz-FAADaAADGAAD8C1ETC0XbC0EXAAEMC0IBC0HFAAAkAAGIC0QVC0PhC0MfAABMC0OFAAAkAAGIAACoC0WRC0VhC0UjAAFaAAD8AACoAABIC1DdC0qBC0fRC0cFAAAcC0efAAFIAADGC0lVC0iFAACcC0kpAAFMAAHqC0phC0ojAABcAAD8AAFgC1AhC0xVC0uFAACcC0wpAAFMAAHqC05FC04jC01RAAGuC03XAACeAABIAAD8C0_RC0-jC09fAAFCAADGAAD8AAGaC1CXAAEMAACoAADkC1yXC1bbC1aVC1RBC1KRAAFkC1MFAAAkC1QjC1PhAABcAAAyAAD8C1TFAAAkC1ZhC1YpC1XRAAHcAAAcAAHqAAA4AAC-C1xVC1wdC1nBC1gRAAE0C1iFAACeC1mjC1lpAACsAAHqAAD8C1pFAACeC1vhC1uRC1tjAAFAAAD8AAAcAAA4AADkAAC-AAF4C13bC12fAABuAACKC2XjC2WlC17FAADaC2HTC2GfC1_VAAFEC2DBC2CXAAEMAAJGC2FXAAEMAAJGAACKC2VfC2UXC2NBC2MpAADEAAHAC2ThC2SVC2RpAADEAAHAAAHGAAIsAAEEAACKAAF8AAD8C3SXC2zfC2cbAABuC2yjC2hZC2gpAAE4AACIC2xFC2kTAAEMC2wlC2pBC2opAADEAACIC2vhC2uVC2tpAADEAACIAAHGAAD-AAF8AAAkAAD8C3RZC3QjC27bC26pC25dAACMAAAaAACIC3PFC3EBC3DpC3ATAAEMC3CdAACsAAAaAACIC3OhC3HTAAEMC3NVC3MdC3LpAACsAACIAAAaAABMAAD-AADGAAD8AAB2AABWC-JJC6cHC5VbC4uTC3hFC3afAADGC3cZAABoC3gjC3flAAFWAAD6AAEWC37ZC3sBC3lRAAGqC3phC3olAAEwAAD6C3rXAAGMAAFOC36lC3vXAAGMC3xfAABqC35hC30RAAAyC34VC33dAABCAAHkAAGoAADmAAD6C4tlC4QBC4FfC4ARAAJMC4ChAAI4C4EVAABMAAFgC4PjC4IhAABeC4KRAAHmC4OVC4NXAAHeAAFOAAFgAAEWC4ijC4bVC4UXAAHeC4WfAABMC4YDAAAOC4adAABCAADoC4dDAAAOC4hRC4ghAAAyAADmAAGoC4sdC4lVAABCC4rRC4qfC4phAAAyAADmAAEWAAGoAACqAAD6C5UlC43FC4yfAADGC40ZAABoC42jAAFWAAEWC5NhC5ABC47ZAAEwC49jAABeC4_fAAI4AAEWC5MRC5LXC5EjAAJIC5IZC5HVAAHgAAAsC5KfAAGCAAEWAABYAAAcC5TRC5SBC5RXAAFUAABYAADmAAFiAAD6C59TC58lC5lFC5ajAAFWC5kZC5hVC5eXAABQC5gfAABqAADWC5jfAABqAACwAAGWC51BC5oDAAAOC5wjC5rXAAIEC5thAABeC5vRAAHmAAFOC50ZC5zfAABqAADWAAAkC55ZC54fAABqAADWC57DAAAOAAAkAAD6C6bVC6aXC6JZC6GRC6DBAABIC6FdAAB8AACuC6IdAAB8AACuC6ZjC6QBC6NRAABIC6PhAABeAAFiC6WhC6TRAAHaC6VDAAAOAAFqC6YDAAAOAAGUAAGWAABYAAAsC9MFC8HbC7YXC61ZC6iTAAGMC6kDAAAkC60lC6njAAA2C6vBC6sRC6rVAAA6AAAsC6uhAAA4AAFiC6zhC6yfAABqAAHQAABcAAD6C7RfC64TAACSC7ERC67BAAI8C7DlC6-hAAGCC7ADAADSC7CjAADuAABcAAD6C7QhC7HDAADSC7PlC7KBAAA4C7OdC7NpAAEsAAHuAAGiAAD6AAFiC7XjC7WDC7VlAADaAAD6AAB2AAEWC8GTC7tDC7iBC7dRAAAcC7hhC7glAAA4AAD6AAFOC7shC7lfAADSC7rRC7ojAAGuC7qZAAAkAAEWAAFUAACoC8FjC76BC71ZC7yhAAA0C70RAAAcAAFOC75fC74lAADuAAD6AAB2C8EhC7_ZC7-RAAFaAAFUC8DRC8ClAAAyAAD6AAFUAACoAAGKAABYC9LlC8wTC8djC8WBC8NDAADaC8VfC8QXAAIEC8SRAAAcC8UhAAA4AAFOAADWC8YXAAIEC8chC8bRAAAyAAFUAACoC8vZC8sBC8pDC8iRAAAcC8khAAA4C8oVC8nXAABOAAFOAAFgC8rfAABqAADWC8ufAABqAADWAAGWC9KfC8zZAABqC9JjC8-BC89XC86RC85VAAHsAAAsC88hAAA4AAFiAABYC9GRC9FXC9ChAAJIC9EDAADaAAGUAABYC9IDAADaAAFqAAGWAADWAAD6C-IfC97XC9QZAABqC96lC9pbC9UTAACSC9gRC9XhAAGCC9fBC9aDAAHWC9edC9dpAAEsAAEoAADoAADmC9oBC9jjAADuC9ndC9mpAAEsAAEoAACqAAAcC95jC9sTAAIEC90BC9zDC9wRAAHWC9yhAABcAAFiAAAkC94hC93RAAJIAAAcAADmAAGWAAD6C-HTC-GlC-FdC-EVC-BbAABCC-DpAAHiAAEoAAACAAAGAAD6AABYAAC6DBljDAUZC-9DC-8lC-PbAAA2C-7fC-oTC-TFAADaC-dBC-WHAAB2C-YXAAIGC-cdC-bpAACsAAEoAAAGC-fHAAB2C-hXAAIGC-ndC-mhC-lRAAAyAAFUAACoAAAGC-6dC-rHAAAmC-zBC-wRC-vVAAE0AAAsC-yhAABcAAFiC-1FAADaC-5XC-4pAACsAAEoAABYAACuAADWAAD6DATFDACHC_RbC_OTC_LBC_EfAADGC_GhAAA0C_IRAAAcC_KlAAA2AAD6C_NlAAA2AAD6C_QlAAA2AAD6C_vTC_ulC_dBC_WXAAEEC_YpAAHqC_aRAAAcC_chAAA4AAFOC_nVC_gpAAHiC_iXAABQC_mhC_lfAAF-AADWAAD-C_tRC_sfC_rhAAAyAAD-AACwAAGeAAD6DABVDAAlC_5BC_4XC_1RAABIC_3hAAA4AAFiAABYC__hC_-RC_9XAAFGAABYAAGgAAD-AAD6AAAsDASXDALbDAIBDAHlAAA2AAD6DAKlAAA2AAD6DARfDAQlDAPpAAE4AACIAAD6AADWAABWAAAADBIDDBHlDAYFAADaDBGfDBFbDAuTDAlhDAeHAACiDAgRAAAyDAiVAABMDAkXAACSAAACDAtBDAoHAACiDAqVAABMDAsRAAHwAAFgAADmDA4hDAxHAACiDA3XDA0RAAGCDA2BAABcAAAcAABYDBEBDBDXDBCRDA9HAACiDBBdDBApAAEsAAEoAAAiAAFiAABYAADmAAAoAACKAAD6DBkFDBjfDBibDBNHAADGDBhXDBYBDBRRAAI8DBTTAACSDBXhDBWlAAA4AAD6AAFiDBaTAACSDBghDBfRDBelAAGCAAD6AAGgAAD-AABWAAAoAACKAAAAAAD8DJ-LDHNJDHMfDHLXDEkHDCZbDBuDAADgDBwFAADGDByTAACSDCGlDCFpDB2ZAAAoDB-BDB5hAAEeDB7RAAFUDB9jAABmAAGuDCChDCBRAAGCAAAcDCEjAABmAABcAAB0DCYVDCRBDCKRAAAYDCQpDCNZAAAoDCPhAAEeAAAyAAB0DCXhDCWpDCVRAAHcAAAcAAB0AAA4AAC-DCzZDCcDAAB2DCypDCflAAE2DChTAAEgDCnBDCkRAAFUDCmhAAEeAAAyDCpjAAE4DCxFDCwRDCvVDCuhAAHcAABcAAC-AAHwAADaAAB0DDVFDC2TAAEEDC8lDC5jAABmDC7pAAHqAAB0DDUVDDJRDDABAAAYDDIdDDDDAAAADDHhDDGjAAF6AAA2AAGGAADkDDTdDDShDDPBDDOjAACkAAA2DDRDAAAAAAFqAAAyAADkAAC-DD1BDDkjDDZRAAFUDDblAABmDDjpDDehAAEeDDiVDDhTAAIiAAAyAAFgAAB0DD0dDDnRAAFUDDthDDslDDrDAAECAAAkAAA2DDzTDDyVDDxDAAHIAAAkAAFgAAFaAACqDENjDD4lAABmDEMdDEDTDEChDD9RAAF0DEBVDEADAAHIAAAkAAGaAAA4DELVDEKRDEJhDEIDAAFKAAAkAAA4AAAcAAC-AADkDEjdDEiDDEZVDEYhDETTAAHIDEXRDEWlAAHMAAA2AAAcAAA0DEhRDEgTDEfhDEelAAAyAAA2AAA0AAFoAAHKAAAkAACqDFEZDFDpDEolAAE2DEqTAAEgDFCFDE5BDEyRDEvbAAAoDExdAAIgAADkDE4hDE1bAAAoDE3dAAEUAADkAAAyDFBRDE8bAAAoDFAVDE_hAAHcAADqAAC-AAIQAAIOAAB0DG8FDGHBDFWbDFJRAAI8DFVpDFMhAABkDFOTAACSDFUlDFRdAAEsDFTjAABmAACqAAAyAAB0DFwjDFZlAABmDFnTDFcRAAAcDFmpDFfDAAAADFldDFiVAAIiDFkhAACkAAFgAADkAAB0DFvVDFupDFrhAACkDFtRAAIcAAAyAAB0AAC-DGGdDGFlDF0DAAAADGEpDF9TDF4RAAAcDF6VAAHiDF8hAAA4AAFgDGDVDGARAAHoDGChAAA4AAFaAAFoAAB0AAA2AACqDG7hDGeTDGRjDGMRAAF0DGQVDGPpAAIiAAB0AAFSDGddDGUbAACSDGcpDGblDGYRAAAyDGaVAAHiAAFSAAA2AAB0AACqDGulDGhDAAAADGtdDGmbDGlpAAEsAAB0DGsVDGrpDGqRAAHcAAFqAAB0AAG2AADyDG6VDG1dDG0RDGzpAAHcAAB0AAIQDG5pDG4RAAHcAAIQAABiAAC-AADqDHKlDG_jAABmDHJbDHIdDHDTAACSDHHVDHGpAAEsAAB0AAH8AACqAAHOAAIOAABSAAByDJ9XDJ8fDJFHDICbDHTFAADGDHVTAACSDHpDDHYZAAB2DHojDHblAACiDHhBDHeRAAFUDHghAABcAAAyDHnVDHmRDHlhAAFKAAA4AAAcAAC-AAD8DIBVDH6BDHtRAAAYDH5lDH4pDHxhAAEeDH3jDH0ZAAA2DH2dAAEsAAAiAAD8AAB0AAH0DIAhDH_lDH-RAAE8AAAcAAH0AAD-AAHyDIKZDIFDAAB2DIJjDIIpAAE4AAB0AAD8DJElDI1VDIaFDIPTAABQDIVRDISBAAAYDIUpAAHqAAB0DIZhDIYpAAHqAAB0AAFcDIoBDIdRAAAYDIndDIiTDIhpAAHiAAB0DImhDIlpAAEeAAB0AAFcAAAiDI0hDIzdDIuRDItpAAHcAAB0DIyTDIxpAAHiAAB0AAAcAAAiAAIsDJDTDI4FAAEEDI-BDI7hAAD2DI9RAAFUAAFgDJChDJBRAAAyAAHEAAIsAAHGAAF8DJ7jDJKZDJJpAAE4AAB0DJ0bDJzDDJOTAACSDJglDJZBDJSFAADaDJYdDJVhAABcDJXpAAEsAAB0AAAiDJfhDJcRAAGCDJeFAADaAAAcAADqDJoBDJnFDJkRAAI8DJmhAABcAAAyAAIODJyFDJxhDJwVDJvpDJuRAAHcAAIQAAB0AAC-AADqAAIOAAAODJ6DDJ5lDJ4FAADaAABoAAF8AAAOAAD8AAByAABSDN6fDN5XDMWHDKVbDKETAACSDKUlDKHFAADGDKNBDKKhAAI4DKMRAAFUAAFiDKThDKSVDKRRAAE8AAAcAAAsAADmAAD6DLRZDLQdDKZDAAAmDK_VDK-pDKdjAACsDKpFDKgTAABQDKmRDKjBAAAYDKlhAAHcAABcDKolAAHqAAD6DKzBDKsRAAAYDKylDKvTAAHiDKxhAAEeAAFiAADaDK9hDK8lDK7JDK4RAAHcDK6TAAHiAAAcAAAAAADaAABcAAB0DLPTDLOlDLHBDLEhAAD2DLGRAAFUAAFgDLJjAAIGDLNhDLMRAAAyAAHYAABcAAD6AAAsAACuDMVdDMEVDMDlDLqFDLXTAABQDLhRDLaBAAAYDLchAAFGDLgDDLfjAADaAAGWAAGUDLphDLkBAAA4DLoDDLnjAADaAAGWAAFqAAFiDL4BDLtRAAAYDLxTDLwpAAHiAAB0DL3hDL2DDL1jAABcAAGWAAAkAAFiDMChDMBDDMAjDL9RAAFKDL_TAAHCAAAcAAGWAAAkAADmAAD6DMUTDMTlDMIFAAEEDMOBDMLhAAD2DMNRAAFUAAFgDMShDMRRAAAyAAGoAADmAAD6AAAsAACuDN4lDNPBDMibDMbTAACSDMhFDMeRAAI8DMghAAA4AAFiAABsDNIZDNHpDMmjAAE4DM6TDMvDDMqRAAGADMshAAGQDMuVAAHiAAFgDM5FDM4JDMzRAAAcDM1VAAHiDM3hAAA4AAFgAAAOAABsDNGVDNBRDM-DAAF2DNAFAAHoAABsDNFhDNEFAAA4AABsAAFiAAAsAAB0DNOFDNNjDNMDAADaAAEQAAGWAABsDN3hDNkTDNTbAACSDNdZDNcpDNXjAAE4DNZVAAHiDNbRAAAyAAFSAAB0DNjFDNiDDNhjAADaAAGWAAEQAABsDN2VDN1RDNobAAE8DNsZDNrpAAHcAAB0DN0FDNzdDNyDDNxjAADaAAGWAAEQAACuAABsAAAQAAAsAADqAAD6AABSAABy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0974
