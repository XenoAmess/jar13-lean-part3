module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0976

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1856, 1216, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 130, 132, 136, 144, 257, 260, 296, 304, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [65], [257], [132], [260], [130], [68], [516], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3180, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨154, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨937, ⟨[(0,6), (4,6), (2,7), (4,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨773, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨3744, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3337, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨12293, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨13664, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨21760, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨15465, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22537, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26784, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208944, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨223289, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (2,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3162, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26636, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199769, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354313, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591881, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨18522, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2313, ⟨[(0,6), (4,6), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27136, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨25861, ⟨[(0,6), (2,6), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨24662, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨221269, ⟨[(0,6), (2,6), (1,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨18624, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26774, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223381, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3475, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨200080, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22675, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨219280, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419984, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657552, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590688, ⟨[(2,7), (3,7), (0,8), (2,8), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨328448, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨393386, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨354451, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655462, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨592019, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨38144, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨39168, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨788640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨366080, ⟨[(3,5), (4,5), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨331168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329056, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨626688, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591104, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨197546, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197424, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨657066, ⟨[(1,6), (4,6), (2,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨656944, ⟨[(1,7), (2,7), (2,8), (3,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨591411, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196761, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨57356, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨589907, ⟨[(0,6), (1,6), (1,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨57504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨331273, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨37011, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233616, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨327731, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨330857, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨365664, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨367104, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨330249, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26682, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589925, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨592037, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591365, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨419850, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196661, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114121, ⟨[(0,6), (4,6), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339968, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨788630, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54166, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42080, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14857, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3734, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54176, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3596, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1381, ⟨[(0,6), (2,6), (2,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨447376, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1155077, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨238677, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198229, ⟨[(0,6), (2,6), (1,7), (3,7), (2,8), (3,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨197968, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨447242, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42070, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1622, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨1363, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (3,8)], [65]⟩⟩,
  .edge ⟨49242, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨630789, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (4,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395786, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3493, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394832, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434320, ⟨[(1,7), (4,7), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368787, ⟨[(0,6), (1,6), (1,7), (4,7), (2,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1220656, ⟨[(1,7), (2,7), (2,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1155123, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨21452, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨42496, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37644, ⟨[(2,6), (4,6), (0,8), (2,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1049792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13772, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨14604, ⟨[(2,6), (4,6), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393372, ⟨[(2,6), (4,6), (1,7), (4,7), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨592128, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨614451, ⟨[(0,6), (1,6), (1,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨788992, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨526944, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨657968, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨692227, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (4,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨39475, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨22067, ⟨[(0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨657667, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨43315, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨208902, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197382, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209052, ⟨[(2,6), (4,6), (1,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨197532, ⟨[(2,6), (4,6), (1,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨787763, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨788787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨806963, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25907, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨526675, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨12339, ⟨[(0,6), (1,6), (1,7), (2,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨667747, ⟨[(0,6), (1,6), (2,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨656227, ⟨[(0,6), (1,6), (2,7), (3,7), (0,8), (2,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨34057, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788492, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨211600, ⟨[(1,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨331020, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨669187, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨602208, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨396380, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215376, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨603648, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨199946, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405507, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217168, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨219146, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨350220, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680707, ⟨[(0,6), (1,6), (0,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨393987, ⟨[(0,6), (1,6), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨34195, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42245, ⟨[(3,5), (4,5), (0,6), (2,6), (0,8), (3,8), (2,9), (4,9)], [65]⟩⟩,
  .edge ⟨41110, ⟨[(1,6), (2,6), (1,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787717, ⟨[(0,6), (2,6), (0,8), (3,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨800000, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨615168, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨381088, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34464, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨623520, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622757, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413781, ⟨[(0,6), (2,6), (1,7), (3,7), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨20563, ⟨[(0,6), (1,6), (1,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨20581, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨656643, ⟨[(0,6), (1,6), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨656793, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (3,8), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨41737, ⟨[(0,6), (4,6), (0,8), (2,8), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394137, ⟨[(0,6), (4,6), (1,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [65]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434186, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨657418, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217190, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨419075, ⟨[(0,6), (1,6), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨396944, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨331411, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353536, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨349696, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨394954, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22693, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨406986, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨406864, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨655562, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨3642, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1134592, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨1180752, ⟨[(3,5), (4,5), (1,7), (3,7), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨34316, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688272, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069065, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526426, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨806917, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨222154, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨222032, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨210634, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨199996, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13907, ⟨[(0,6), (1,6), (1,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨25427, ⟨[(0,6), (1,6), (1,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨1180931, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (3,8), (1,10), (4,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1181232, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1200131, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨1115699, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1115392, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨15776, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572954, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199056, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2451, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14995, ⟨[(0,6), (1,6), (1,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨604320, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21344, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨1573737, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1585257, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656902, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨12457, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨696326, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (4,9), (1,10), (3,10)], [66]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨668934, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨15766, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050124, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657052, ⟨[(2,6), (4,6), (1,7), (4,7), (2,8), (3,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨669337, ⟨[(0,6), (4,6), (1,7), (4,7), (2,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨249866, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657574, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657926, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨23045, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨38405, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨1312256, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨1835168, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069984, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨209066, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1650848, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37971, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (3,7), (0,9), (4,9)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨200102, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1639180, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1650700, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602198, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨602316, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨604310, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨415235, ⟨[(0,6), (1,6), (2,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨210512, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨21334, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨787401, ⟨[(0,6), (4,6), (3,7), (4,7), (0,8), (2,8), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1069221, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835785, ⟨[(3,5), (4,5), (0,6), (4,6), (0,8), (2,8), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1847305, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405657, ⟨[(0,6), (4,6), (1,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨798921, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1331251, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BgMnAuPPAJENAAFXAAC4AAHfAAEMAERHAAKpAAGmADobACVZAA0hAAPBAACUAARLAAFUAATFAAIYAAnTAAWVAAFaAAYdAAEQAAgDAAbJAAAGAAdlAADIAAfjAAGwAABkAAilAADIAAmjAAlJAABsAAAAAABcAAplAADIAAvjAAsJAABsAAuDAAGwAAAAAAzDAAyJAAAGAABkAABcABGBAA3LAAHsAA5lAAIsAA7FAAAWABBJAA-DAAAGABAjAABsAABcABFjABEDAAGwAAAAAABkABijABZlABKLAAAyABMJAABsABODAAGwABURABRVAAFyABTTAAASAAHUABYTABXVAAA6AAHWAAAKABhFABcDAAGwABeLAABCABgJAABsAACqAABYAB-RABrLABmVAAAaABoFAABCABqlAAAyAABYAB1FABuVAAEUABwTAAASAB0JABzDAAAGAABQAAHQAB9lAB4VAAFyAB8JAB7DAAAGAABQAADCAABYACUDACNFACCLAABCACEJAAAGACMTACLVACIdAAAYACKlAAA6AABkAAHWAACIACTlACQLAAAyACSJAAAGAADCAABYAABQADnRADETACxhACaBAACUACmjACdLAABgACfJAABsAChDAAGwACjdAAF0ACllAABiAAIuACodAAF0ACqLAABgACslAABiACwDACvJAAAGAABkAAHSADDdAC0LAACgAC2lAABeAC4FAAEuAC-DAC7JAAAGAC9jAAGwAABkADCJADBjAABsAABcAAAAAAG0ADihADHBAACUADPdADKlAABeADMFAAEuADOVAACCAAICADRVAACCADhFADaDADVjAAGwADXLAABCADZJAAAGAAHQADcLAABCADgJADfjAABsAAHSAAEmAAGqADmlADldAABeAAG0AACwAAB0AEQTAEPlADsLAAAyAD0BADvRAAIiADxhAACUADzVAAA6AAHWAD-jAD3JAABsAD5DAAGwAD9RAD8hAABiAAEEAAEsAEKhAEBRAABiAEDVAAA6AEJZAEIDAEHJAAAGAAEAAAHOAAByAEOJAENDAAAGAABQAAEAAAECAAEKAHtTAFKVAEVpAAESAE9bAE0ZAEZhAAFaAEzBAEcRAAASAEedAAAYAEoDAEhjAAFSAEjJAAHKAElLAAAUAEnlAAA6AABkAEqLAAAUAEsFAAAWAEyJAEvjAABsAExlAAA6AABcAAAAAADGAE8BAE7RAE4hAACCAE6dAAAYAAG0AAB0AACaAFDBAFCFAFBlAAA6AAECAADWAFJZAFIhAFHRAACCAAA2AADGAACaAGuRAFzdAFmbAFPhAAF0AFRLAACgAFjBAFUFAAAMAFcDAFXjAAFmAFZJAAHMAFblAABeAABkAFiJAFfjAABsAFhlAABeAABcAAAAAFlpAADEAADGAFopAADEAFuhAFrLAABgAFtlAABiAAECAFyBAFxFAAAMAADWAADGAGPbAF2ZAAASAGOBAGLhAF6LAABgAF8FAAAMAGEDAF_jAABQAGBJAACWAGDlAABiAABkAGKJAGHjAABsAGJlAABiAABcAAAAAGNpAAGmAAG0AAAgAGtFAGSBAAAMAGclAGVLAAAyAGbZAGYhAABiAGapAAGmAADGAAAgAGsZAGrhAGkjAGhLAABgAGjpAAGmAAECAGqDAGnLAABgAGppAAGmAAECAADAAAAuAAAgAAAqAHsBAHrZAHKbAHHhAG0dAAEQAG2LAAFUAG4FAAAWAHADAG7jAABQAG9JAACWAG_lAADIAABkAHGJAHDjAABsAHFlAADIAABcAAAAAHJpAAGmAAHWAHQdAHNpAADEAHPhAAEQAAHWAHqFAHZlAHULAAAyAHWhAABYAHYpAAGmAAHWAHphAHijAHdDAABQAHfJAABsAHhLAAC6AAC2AHoDAHlJAACWAHnLAAC6AABkAADAAAGgAAAqAAByAAAQAJDbAIOZAINFAHyBAAAWAIIhAH1LAAFUAIHRAH4VAACCAH6dAAEQAH8lAADIAICJAH_DAAIWAIBjAABsAAD0AIGjAIFDAAEwAAGyAABkAAA2AIMlAILpAAGmAADGAACyAAE0AJCBAIbVAIaRAIThAACCAIZlAIWdAABeAIYpAAESAAG0AACwAAB0AJBFAIulAIfLAAAyAIhdAABeAItRAIkhAABYAIojAInpAAGmAAG0AIsDAIrpAAGmAAG0AAFiAAAcAJAhAIxdAABaAI_RAI0LAAC6AI6JAI3DAACWAI5jAABsAAD0AI-jAI9DAABQAAGyAABkAAAcAAB4AADYAACaAAEKAZALANBlAJIXAAB2AJKfAAF-AK0HAJ_TAJOVAAA6AJmRAJRBAAAIAJThAABiAJVpAAIGAJhjAJYFAABCAJgbAJbJAABkAJdZAAASAJfDAABmAAIOAADeAJlJAJkDAAAGAABQAAG2AJ-ZAJtBAJqhAACoAJspAAIGAAHWAJvpAAIGAJ3jAJyFAABCAJ2bAJ1hAADIAAHWAAFsAJ9hAJ8DAJ7JAAAGAAG2AAHOAAHWAAByAKzbAKkZAKDBAAHsAKFhAADIAKRjAKIFAABCAKKJAABkAKQRAKNVAAFyAKPDAABmAADqAAAMAKTpAAIGAKbRAKWVAAFyAKaJAKZDAAAGAABQAAG2AKjDAKeJAAAGAKiVAKhFAABCAAAMAADkAABQAKmFAABCAKwBAKphAACoAKvRAKspAAIGAKudAABeAAG0AAB0AKydAABeAAIAAAEKALUVAK3TAAA6ALTbALCZAK7hAADIAK_BAK-FAAAWAAE0ALBRAAFyAAA2ALSBALRRALGdAABeALIhAACCALMDALLpAAIGAAG0ALQJALPjAABkAAFiAAA0AAB0AACaAAEKAMsBAMFFALuZALZbAAAWALbdAAHAALtTALmJALfhAABYALhDAAAAALjpAAIGALlRAAAMAAHWALsDALpjAABcALrpAAIGAAG2AAAoAAAYAMERALxTAAAMAMDbAL6JAL1hAABYAL3dAABeAL5pAAIGAAG0AL8dAABeAMCDAL_pAAIGAMBhAABYAAG0AAAoAAEIAAByAMrTAMqbAMXZAMKhAADIAMSJAMNDAAFEAMPpAAIGAMRRAAASAAHWAMUpAAIGAMWRAAASAAHWAMpRAMgJAMbhAABiAMddAABeAMfpAAIGAAG0AMidAABeAMoDAMlpAAIGAMnhAABiAAG0AAAoAAByAADWAADYANARAM1TAM0ZAMxhAABiAMzpAAIGAADGAACaAM_FAM-bAM9ZAM6hAADIAM8pAAIGAADGAACaAAEIAADYAAAQATRhAOOXANFTAACAANdBANSbANJFAAC8ANLZAAHiANNRAAEaANPHAAAwANRfAADyAAEOANUHAAAwANWFAAC8ANcfANZRAAEaANbZAAB-AAASAADWAN9bANgZAAHiAN6FANjdAAAiANxDANmjAAH8ANoHAABCANuVANrRAACCANtfAADyAACaANwfAADyAACaANzRAAEaAN5VAN2HAABCAN4fAADyAACaAAAcAN8RAAEaAAAMAN_RAAEaAONZAOCfAAB-AOMVAOLHAOIDAOHFAABCAAAMAOKFAABCAAAMAAGMAAEIAAASAPGfAORbAADyAO5TAOuBAOVHAAGAAOXVAAF4AOfJAOaZAAB-AOcFAAF8AOeRAAF6AAEWAOpdAOiZAAB-AOkFAAF8AOojAOnDAABQAAAoAAFWAOtDAOsjAABQAACEAAAoAOwRAAF6AO4HAOzVAAF4AO1ZAAB-AO3FAABCAAAWAAA2AO7ZAAB-APBBAO-HAAGAAPAFAAF8AAE0APFHAPEFAABCAAAWAADQAREHAQPbAPmZAPLBAAHsAPNFAABCAPfTAPQRAAASAPSVAAFaAPaDAPVJAAAGAPXpAAIMAPZjAAIKAAG2APejAPdJAAAkAADsAABcAPlRAPiVAACCAPkpAAIMAAIEAAAMAQORAP9TAPqBAAAIAPsVAACCAP0JAPvjAACIAPxFAABCAPzDAAAGAABcAP8DAP3FAABCAP5jAACGAP7dAAF0AAGCAAIOAP_VAACCAQBFAABCAQNBAQIJAQFDAAAGAQHjAACQAABcAQMjAQLDAABQAADqAAD4AAICAAB0ARDTAQmRAQTFAABCAQVBAAAIAQlZAQYVAACCAQadAAEQAQgJAQdDAAAGAQfjAACIAABcAQkDAQjjAACGAACEAAA-AAAWAQ6VAQpFAABCAQ5ZAQ4pAQtdAAEQAQzJAQwjAACMAQyDAAAGAABcAQ3DAQ2jAACKAACEAAA-AAECAAB0ARCZAQ9FAABCARBBARApAADGAAECAAFsAAByAAEKASobASBZARYVARJTAAFaARLdAAEQARTDARSFARPBAAAWARRRAACCAAA2AAE0ARXJARWjAAAkAAD0AAA0ARwTARbRAAASARvBARmJARfdAAEQARhDAAFEARjFAAAWARljAAAkAABcARodAAEQARuDARrjAABQARtFAAAWAAFWAAAoAAAQASAFARzBAAAWAR_RAR6JAR3jAAAkAR5pAAIMAAIEAR-DAR9jAAEwAAD4AAAoAAAQAADYASnBASGVASFRAACCAAB0ASYFASXRASQJASLTAAAMASNDAAAAASPjAADCAAD0ASWDASTTAAAMASVjAABQAAD4AAAoAAByASmTASlRASgJASdDAAAKASfjAACIAABcASkDASjjAABQAAFWAAAoAAByAADYAACaATQTATPFAS-BAStVAAC-AS5DASwRAAAMAS4ZASzdAAEQAS1JAAAAAS3jAABQAACEAAByAS9JAS8jAADCAAGQAAAoATORATNZATCdAAEQATIDATFjAAEyATHJAAAAAACEATMJATLjAACIAADAAAA0AACaAAA2AADWAAEKAWHTATUXAACAAUmbATXfAADyAUdBAT8ZATbRAAASATvVATeFAAAWATojAThJAACMATjDAAFSATlHAAHsATndAAAYAAA0ATuDATrJAAFEATtdAAAYAAFYAABcATxHAAHsAT1JAT0FAAAWAAFQAT7jAT6DAT5FAAAWAAFQAAAoAADkAUcRAT_HAAAIAURdAUCVAAAYAUKDAUFJAAAKAUHjAAFmAUJFAAAMAAFWAUQJAUNFAAAMAUPjAACeAABcAAAoAUVDAUUFAAAMAAFkAUbJAUajAUZFAAAMAAFkAAFiAAA0AAB0AUhHAUgFAABCAABYAUlRAUkZAAASAACaAAA2AVIHAUpFAABCAVHBAVGZAUtfAACaAUvRAAAIAU7JAU6pAUzDAAAGAU5jAU2VAACMAU4dAAG8AAGgAABcAAECAU_dAU-pAAG8AAECAVFjAVEVAVDDAACKAAA-AAGgAACEAADIAABYAV8BAVxFAVwZAVbVAVOfAAF4AVQdAAGqAVWDAVTjAAHqAVVJAAAAAACEAVaJAVZjAACMAADAAAA0AVdRAAAMAVnJAVgDAAAAAVmjAVlpAVkdAAIkAAGgAAHWAAFcAVvjAVuDAVtpAVsdAAHSAAGgAAHWAAAoAADkAADIAV7dAV6fAV1VAAF4AV5RAV4ZAADUAADIAAFQAADWAAAqAWGdAWFRAWEZAWBfAADUAWDpAAIIAADGAADIAAA2AAAuAXjbAW0FAWLfAADyAWjZAWOBAAAWAWQHAABCAWiXAWhRAWUVAAHYAWcjAWXDAAH8AWZJAABWAWbdAAAiAADuAWgJAWfDAAAAAABQAAD4AABiAACyAWzVAWyXAWndAAAiAWpHAABCAWxBAWuDAWtRAAD2AABiAWwRAAD2AABiAACaAACwAAB4AXiBAXDHAW4ZAAHsAXCRAW_VAW8XAAAQAW-fAADyAACwAXBfAADyAAB4AABiAXdVAXcXAXbRAXQDAXJJAABKAXLZAAHYAXNjAAEqAXPdAAAiAAFgAXSfAADyAXUdAAAiAXWZAAHYAXajAXZJAABWAADuAABcAABiAAE0AXhXAXgfAADyAAG4AADYAABYAYbVAYaZAX9BAX8RAX5XAXqHAAAQAX0DAXtJAABKAXvjAAEqAXxfAAByAXzFAAD2AADWAX2fAAByAX4FAAD2AADWAX7fAAByAAEKAABiAYZFAYAHAABCAYYXAYXRAYEfAAByAYODAYNpAYIJAAAAAYKdAAAcAYMjAAH8AACEAADGAYWjAYVpAYSJAABWAYUdAAAcAADuAADGAABQAABiAACyAABYAADIAY_ZAYmHAYlRAYkfAYhBAACaAYjFAABCAABYAAEIAABiAYsXAYrfAYqRAAB0AABiAAEIAY-FAY9BAY8dAY7fAY2DAYzJAAAAAY1jAAEkAAD4AY6jAY5pAAIkAAIEAAD0AAEIAAAYAACcAADYAADIAl8VAd9TAbQbAZFlAAA6AadFAZgBAZJfAAEIAZLRAAAMAZNZAAAWAZfXAZQHAADYAZSdAAAYAZYDAZVjAAHqAZXJAADSAABkAZeJAZbhAAC-AZdjAABWAAH6AADuAAB0AZ2HAZjfAADWAZlXAADYAZrhAZoRAACCAZqZAAFaAAB0AZxjAZuDAAHqAZwJAAH2AACqAZ1JAZ0DAAAGAABQAABkAaQZAZ5hAAFaAaDDAZ8jAAHqAZ-RAAASAaCXAaBJAADSAABkAAA2AaFRAAASAaPJAaOXAaJfAAEIAaLdAAAYAaNjAABWAABQAAA2AACqAaSdAAAYAaWDAaVfAAEIAACaAacJAabXAaafAAEIAACaAAAgAAGEAathAagRAACCAaiZAAFaAakfAAEIAamdAAAYAasBAarHAaqXAAAwAAB0AAD6AAGGAbPBAawfAAEIAaydAAAYAbCDAa9jAa2RAAGIAa4ZAAFSAa8HAa7XAAGUAAB0AAD6AbBJAbAHAAAGAAD6AABkAbOHAbNjAbMJAbHRAAGKAbJZAAH4AbLXAABWAAB0AAAAAABcAAD6AABYAc8FAbTlAAA6Ab9HAbgBAbXhAAC-AbfZAbafAACaAbcXAADYAbedAAGqAACgAADIAbwjAbjXAADYAblfAAG4AbnDAAHqAbpJAAH2AbvZAbuhAbtRAACCAAEsAACqAAFEAb8JAbzXAADYAb5ZAb2fAAG4Ab4pAAH0AAECAb7DAAAGAAFeAABkAcFBAcAhAAC-AcEZAcDdAAGqAACgAADIAcjhAcMZAcJRAACCAcLdAAEQAACgAcWjAcPRAACCAcVXAcSDAAHqAcUJAABWAAFEAAA2AcidAcZRAACCAchfAcgDAcfJAceXAADSAAA2AABkAAFeAACaAACgAc7ZAcwjAcnDAAHqAcvJAcqXAABWAcudActRAAAcAAA2AAAuAACqAc6dAc5DAc0RAAAcAc4JAc3XAADSAAA2AABkAABQAACgAADIAc-lAAA6AdihAdhdAdCZAAEQAdgBAdFRAACCAdRHAdMJAdJjAACQAdLDAAAGAABcAdQjAdPDAABQAAAAAABkAdffAdYjAdVJAAG6AdXDAABQAAAAAdeDAddJAdcXAABuAAEWAABkAABcAADWAAAWAACgAd8BAd7dAd6ZAdzfAdoRAAAcAduDAdrJAACkAdtjAAEkAABkAdyJAdxjAAG6AABcAAAAAd5HAd2XAAAgAd4pAAG8AAECAADWAADIAACgAABYAiRRAhEXAeBhAACCAfLBAeEHAAAQAeaDAeHjAAEqAeJJAABKAeTbAeOZAeNlAAFyAABkAeSdAeRlAABeAABkAAFgAeZZAeWfAAByAeYdAAAcAACgAAAkAe6bAenFAeeZAAAWAegdAAA8AeifAAFsAemJAeljAABWAAH6AADuAexfAeqZAAByAeslAAGYAewjAevJAABWAAAAAABcAe5dAe0lAABeAe4JAe3jAABWAABcAAAAAAD6AfKdAe9ZAAAcAfFjAfAJAABWAfEFAfDlAAFwAADIAAAAAfJlAfIFAAFwAAEwAADIAACgAf_ZAfOfAAByAfmbAfjFAfaDAfTHAAEWAfVJAAHyAfXjAAHwAfZlAAFyAABkAfclAAFyAfeHAAEWAfiJAfhjAABWAABQAACqAfllAAFyAABYAf8FAfxJAfqjAABWAfwDAftHAAAGAfvdAAAcAACgAABQAf1lAf0dAAAcAACgAf7jAf6DAf5dAAAcAACgAACqAABkAf-dAAAcAACgAgvbAgSdAgDlAABeAgRFAgGHAAAqAgMDAgJJAABGAgLjAACiAABkAgQJAgPjAABWAABQAACqAABYAggJAgVjAABWAgfDAgeFAgZHAAAGAgdpAgcfAAFuAACaAADGAAGGAABQAguDAgtFAgmHAgljAAGUAAFgAgspAgrfAgqjAAHuAAFgAACaAADGAAGGAAGEAhDFAg6JAgzjAABWAg5DAg2HAAAGAg4lAADKAADIAABQAhCDAhBjAg-HAAGUAhAlAABcAADIAAAkAAFEAAAWAiQdAhHZAAAcAhlbAhKlAABeAhcBAhNFAAA8AhbHAhQhAACCAhWDAhTJAAAGAhVjAAGIAABkAhaJAhZfAAFKAACwAAAAAAE0AhehAACCAhkHAhjFAhifAACSAACwAABYAACyAh9BAhohAACCAh8fAhzjAhsDAAGIAhuHAAFKAhyFAhxlAAFwAADIAAE0Ah7JAh2DAAFqAh6FAh5lAAFwAADIAAEwAAAkAAEKAh_hAACCAiPlAiOFAiNHAiIJAiFjAAEYAiHDAAAGAABQAiMDAiLjAABcAAAkAAFEAADQAAAWAADIAAGSAkjbAjmFAivlAiWfAAGYAiYdAABeAiuZAibBAAAWAitXAikDAifJAADKAihhAADIAijjAABcAACIAisJAinHAAFMAiphAADIAirjAABWAABQAAAKAAGSAAHkAjlhAi4BAizfAADwAi1dAABaAi3ZAAAWAAHkAjOZAjFjAi8DAAEwAjEJAi_fAAB-AjBXAABWAjDHAAE2AAA2AAAKAjNDAjMJAjJHAAAGAjLXAAIaAAA2AABkAAFoAjkdAjVHAjSfAACSAjUXAAAqAAB0AjdDAjcfAjZjAACiAjbJAAFuAABkAACaAjjXAjiJAjhjAABWAAFoAAAKAAA2AAHkAABiAkiBAkNhAj2ZAjxHAjsfAAB-AjudAAEQAjwXAAAwAAGSAjzdAAEQAj1fAAB-AAD6Aj8HAj5XAAAwAj7fAAGAAAB0AkMfAj_lAAGYAkFjAkCJAAG6AkEDAABQAAAAAkLDAkKXAkJJAABuAABkAAE0AABcAAEOAkhlAkQdAABeAkgZAkTfAAGYAkfHAkajAkXDAAFeAkZJAAIqAAAAAkeJAkdDAAAGAAEyAACIAAD6AAHkAABiAAAMAl7dAl6ZAknhAAEQAldBAlCHAk1JAksDAAAGAk0lAkvFAAHAAkxXAAAgAkzfAACaAAEKAABiAlBjAk8DAk5XAAAgAk7fAACaAAEKAlAlAk_FAAHAAAAAAABiAACIAlSjAlNfAlGDAAEkAlIJAAG6AlMFAlLlAAHAAABiAAAAAlRFAlQlAAHAAABiAADWAlclAlVFAAHAAlbJAlaDAlZXAABOAAE0AAEyAACIAABiAl5FAl4lAlrHAlmJAljjAAEYAllDAAAGAABQAlqDAlpjAABcAACIAAAKAlzJAlyXAlvjAABWAlxDAADKAABQAAA2Al3DAl2jAABcAACIAAAKAABiAAAMAAASAACgAuOTAqpbAnIXAmBlAAEeAmthAmYBAmFHAAAwAmTZAmIFAAAWAmOJAmLjAABWAmNDAABuAABcAmQdAAA4AmSfAAB-AAD6AmVRAAEaAmXfAAEKAAByAmoZAmbRAAASAmnFAmijAmfJAABWAmhDAAEwAADsAmkHAAE0AmmfAAB-AAFKAADaAmqRAAEaAmsfAAEKAAByAnHRAm-BAmxZAAASAm3jAm0DAAEqAm2fAAEKAACuAm5FAAAMAm9JAm8DAAHeAABcAABkAnGFAnBHAAE0AnDZAAASAnFfAAEKAACaAABYAAB8ApQRAoFFAnmhAnNBAAAMAnPZAAASAnjHAnSfAADWAncJAnVjAAE4AnXdAAF0AnZDAAAGAnbpAAISAAHSAniDAnfjAAEyAnhlAABiAABkAAIOAnldAAF0AAAgAnoBAAAMAn-HAnrfAADWAntZAAASAn3DAn2lAnxjAABcAnzJAAAGAn1dAABeAAFgAACuAn9JAn8lAn7jAAEYAABQAACuAAIOAoAZAAASAoEdAoDlAABeAACsAAAgAorlAoqHAobBAoKfAAGMAoMhAABiAoOZAAASAoQdAABeAoWJAoTDAAAGAoVjAAGOAAGWAoajAoZDAAFoAAAAAAFgAodhAABiAolJAogfAAGYAoiZAAASAokdAABeAAGGAonZAAASAopdAABeAAGGAAACApPHApEBAovZAAASAo7hAo2jAozDAABQAo1JAACQAAAAAo6JAo5DAAAGAABcAABkAo_JAo-fAAGMAACuApDjApCfAAGMAACuAABkApOhApHZAAASApLJApKdAAF0AAGGApNdAAF0AAGGAABYAAACAp-BApthApafApVFAADwApXZAAB-ApZHAAGAAAACApsZApdFAAAWAprHApglAADIApmjApjDAABQAplJAACQAAAAApqJAppDAAAGAABcAABkAAACAAByAp5ZAp4lApxfAAGYApzFAAAWAp3HAp2pAAIoAAHWAAACAAB8Ap9fAp8lAAGYAAB8AAByAqoHAqDfAqCFAADWAADaAqnZAqUhAqTFAqMjAqJDAAEwAqLJAAE2AADsAqOpAAIUAqSJAqRDAAAGAAHOAAG2AADaAqeJAqdlAqYDAAAGAqcjAqbFAAEYAADaAABQAAB8AqmjAqllAqkDAqjFAABcAADaAADsAAB8AADkAAByAAAQAtbRArWXAqthAAEaArBBAqwHAAA2ArAfAq5jAq0DAAEqAq2JAABWAq4FAAAMAAAAAq7ZAAB0Aq_JAq-lAAEeAADIAAAkAADOArJFArElAAEeArIZArHfAAB0AADOAADIArPJArOfArNZAAB0AAAWAADOArVjArUfArTZAAB0AAAWAADOAADCAs-HArzhArcBArbfAAGAAADOArgZArffAAB-AADOArqJArpFArkjAAE4ArmDAAAGArolAABiAAFeAAAWAryDArxFArujAAEyArwlAABiAABkAAAWAAFEAsPJAsOfAr9ZAr4BAACaAr6jAAG6Ar8DAAAGAABQAsHBAsGlAsBjAAGOAsDDAAAGAsFFAAAMAAEwAADIAsNFAsKjAAG6AsMDAAAGAABQAAAWAADOAsdBAsUZAsTfAACaAADOAscjAsblAsYDAAFoAsaFAAAMAAAAAADIAAAkAs3jAswDAsnFAsmfAsjZAAEOAsllAABcAADIAADOAsvZAsufAstdAsslAADmAABYAACgAADOAAAWAs2ZAs1FAs0fAAEOAADOAAAAAAFEAs9FAs8ZAs7fAAEOAADOAAAkAADCAtaFAtBBAAAMAtZZAtGhAtFdAAEQAACgAtSJAtRlAtQfAtLjAAG6AtPDAtOdAADMAACgAABQAADOAACsAtYDAtXjAtWlAABcAACsAAAsAAAoAAAeAAACAuNZAtyBAthhAtgfAAB-AADOAtxdAtoXAtlHAAAgAtnlAAEeAAB8AtsHAtrfAACaAADOAtwFAtvlAAHAAAB8AAACAACgAt2hAt1fAAB-AADOAuMFAuHHAuGlAt7XAAEeAuBJAt-jAAEYAuADAAAGAABQAuFDAuEjAABcAADkAADsAAB8AuLXAuKlAAEeAAB8AAAQAADaAAAaAAAUBFDVA1wTAwnbAuUlAAA6AvaFAujBAuYhAAC-AuadAAAYAucfAAEIAuiNAufLAAAUAuhZAAAWAAF2AABwAvLHAumXAADYAuofAADWAuqdAAAYAvKNAu5ZAuuhAAFaAuwLAAAUAu0JAuzpAAH0AAIwAu4DAu3jAAHqAABkAACqAvBJAu8jAABsAu-pAAH0AvALAAAUAAIwAvJDAvGhAvFRAACCAAB0AvIjAAHqAABSAABOAABEAvNdAAAYAvXZAvQhAAFaAvWLAvTNAAAUAvVfAAEIAABwAACoAvZfAAEIAACaAviLAvdNAAAUAvfdAAAYAvhfAAEIAABwAwOhAvlRAACCAvnZAAFaAwNHAvqdAAAYAv6BAvtfAAEIAv5NAv0JAvxDAACWAvzjAABsAABcAv4DAv3XAAAwAAB0AAAAAABwAwMNAwDJAwCXAv_DAAAoAwBjAABsAABcAAGoAwLDAwKXAwHfAAEIAwJjAAGUAABkAAGoAAAAAAGGAABCAwmBAwlHAwSfAAEIAwUdAAAYAwkZAwXXAADQAwjNAweJAwbDAAHKAwdjAABsAABcAwijAwhDAAFSAAAAAABkAABEAAF2AABCAABYAwplAAA6A0vLAyYFAwtNAAAUAxhhAwwBAAC-Aw8HAwzXAADYAw7dAw2RAACCAw4ZAAEQAw6fAAG4AAB0AABEAxMdAw_RAACCAxBZAAEQAxHJAxEjAACMAxGDAAAAAAFeAxLDAxKjAAHqAAIqAAAGAxcJAxPjAACMAxbfAxSZAAB-AxaXAxZpAxWRAACCAxYDAAAAAAFeAADEAAAgAABwAxgDAxfjAAHqAACEAAAGAx3HAxkXAADYAxmfAAG4Ax2dAx1ZAxqBAAGqAxwJAxtjAACMAxvDAAAAAABQAx0DAxzjAAHqAAD8AAD-AADIAABEAx9jAx6DAAHqAx8JAACMAAAGAyHdAyCBAyBZAAGqAADIAyGJAyFDAAAAAABQAACQAyXJAyOBAyNfAyMZAAICAADIAABwAyWZAyVXAyUfAyTDAAAAAABQAABwAAAuAADIAACEAzKJAybNAAAUAy1hAyeRAACCAyodAyhZAAEQAynBAykjAACMAymDAACOAABcAAAWAy0HAytBAysfAAGAAABwAyvjAACMAyzZAyyfAAB-AABwAAAWAAEuAzJBAy-dAy9ZAy6DAAEoAy8jAACMAABcAADIAzIHAzHXAzCjAACMAzERAAAQAzGDAAGyAABcAABEAAEuAABYAz2hAzjHAzORAACCAzaBAzRfAAGAAzXdAzUXAAAwAzWZAAEQAAB0AzZNAAAUAABwAziZAzddAAEQAzfNAAAUAzhfAAB-AABwAAAWAzzdAzmZAAEQAzoRAACCAzyfAzxBAzwDAztNAAAUAzvjAABQAAEYAAAGAAAWAADWAz1NAAAUAAEuA0ejA0dBA0QHA0DRAz8XAAAQAz-DAAGIA0CdA0BZAAAcAADIAABGA0PZA0GNAAAUA0MdA0JfAACaA0LpAAG8AAECA0OfAACaAABwAADIA0adA0ZDA0URAAGIA0YZA0XfAAEkAADWAADIAAAGA0cNAAAUAAEuAABYA0qdA0pZA0ofA0jRAAAcA0nBA0mHAACaAAEYAABYAAD8AADIA0uHA0tNAAAUAACEAAEYA1bFA00HA0zfAAG4AADyA1SBA1FjA04DAAHqA0-dA07ZAAGqA09hAAC-AADIA1EfA1BhAAC-A1DZAAICAADIAACYA1LdA1IZAAGqA1KhAAC-AADIA1RfA1OhAAC-A1QZAAICAADIAACYA1ahA1ZZA1WdAAEQA1YfAAB-AACYAAHsAACoA1vHA1kBA1jfA1ghAAGAA1iZAACaAADIAADyA1uhA1pdA1oZAAEQAAAWA1tfA1sZAAB-AAAWAACYAABYAABCA9YRA1zhAACCA5hBA38bA2ZZA14FAAAWA2EHA17fAAByA19dAAAcA2DNA2ALAAAaA2CXAAAQAACAAABwA2YLA2NDA2IJAAFEA2KjAAGIA2MlAAFyAAEYA2PlAAFyA2RNAAAaA2TdAAAcA2XXA2WfAAByAABwAABEAABCA2zdA2cFAAA8A2elAABeA2mHA2hXAAAQA2lLA2kfAAFKAACwAACAA2yLA2tjA2qDAAGIA2sJAACeAAAGA2xDA2wJAAFAAAEYAABcAABCA3nXA22HAAAQA3ODA25jAAEqA3HJA28NAADsA3ALA2_fAAEsAABwA3GfA3FpA3EFAAFsAABCAADEAABwA3NfA3KlAAGYA3MFAAFsAAEYAACmA3gfA3RlAAGYA3dLA3UNAADOA3cpA3bJA3YFAAFsA3ajAAEAAABcAAAGAADEA3fFAAFsAABCA3mNA3ljA3kJAABsAAAGAAH6AABwA37NA3ufA3rFAAFsA3tHAAFKAAE0A30jA3zLA3ylAAAyAACwAACAA36lA35JA34LAAAyAACAAABSAACwAABEA5MXA3_HAAAQA4rDA4CjAAEqA4cJA4PLA4GNAADsA4IlAAE6A4OZA4LfAAByA4NdAAAcAABwAADIA4bfA4SZAAByA4UNAADsA4adA4ZlA4YFAAFwAABCAADIAACgAADyA4kfA4fZAAByA4jlA4iFAAFwAAE2AADIA4qLA4pFA4olAAFwAAD8AADWAADyA4_fA4uZAAByA4yFA4xlAAFwAADIA4-jA49JA42NAABsA48dA47LA46lAABkAADIAABCAAEuAAAGAAEwA5LFA5ClAAFwA5KLA5FNAADaA5JdA5IZAAAcAADIAABwAADyAADWA5gdA5PZAAAcA5ffA5eLA5dlA5UFAAFwA5ajA5XJAABkA5ZHAAFKAAE0A5cHAAFKAAE0AADIAACAAAEKAAA4A6dZA5-bA5llAAFyA5zHA5yFA5pfAAByA5rdAAAcA5xNA5uLAAAaA5wXAAEWAACAAABwAABYA59LA52NAAAaA54dAAAcA58XA57fAAByAABwAABEAACoA6AfAAByA6CdAAAcA6cXA6bLA6UFA6TNA6IHAAACA6OjA6LJAABsA6NDAABqAAAGA6SDA6RJAAAAAACQAABQAABwA6aHA6ZNA6YlAAAyAABYAABwAACSAACYAAA4A8VbA68dA6hlAABeA6pHA6oFA6lfAACSA6nXAAAqAACwAABYA67LA60jA6tJAACeA6zfA6yFA6xDAACiAAAGAABYAACaA66DA65FA64JAAAAAACQAABYAABQAACoA78HA7zNA7aLA7BfAADOA7LJA7EjAABsA7KDA7HXAAAoA7JFAAAAAAIAAABQA7TXA7SDA7PFAAACA7RjAAGUAACmAACkA7ZDA7YjA7XFAABqAAIAAABSAABOA7iJA7hXA7eDAAAoA7gjAABsAABQAACAA7slA7rXA7mFAAFMA7qDA7pjAAGUAADCAAAAAACAA7yDA7xFA7wfAADWAAF2AABYAACqA77XA76fA73FAADWA75lAAGYAABYAABwAABEA8UXA8TpA8SfA8BlAAECA8RLA8KJA8FjAAEAA8JDA8IFAAAAAABYAABQA8QjA8PDA8OFAAHuAABYAAAGAACQAACoAACaAADGAAAgA9FHA8qXA8lDA8gNA8bJAAAoA8flA8eFAAFMAAAWAADIA8kFA8jlAAFMAADIAAAWA8plA8oFAAFMAAAWAADIA9EdA9DfA9CLA9BFA84DA8xNAAD6A8zJAAAAA83jA82lAABcAADIAAFOA9AjA8_JA88NAABsA8-lAABkAADIAAHgAABQAAAWAACAAAEKAAA4A9XXA9WLA9VFA9QjA9PlA9MJAABkA9ODAABcAAAGAADIA9UJA9TDAAAAAABQAACQAAAWAAHsAADQBBkbA_tLA-ONA9dlAAAyA-NhA94BA9hFAAC6A9jZAAFUA9vHA9qJA9nDAACWA9pjAABsAABcA9sfAADOA9uXAAAwAAB0A91JA9yjAABsA90DAACWAABcA93fAADOAAEOA96ZAAFUA-KHA-JFA-EDA9_JAAAAA-BfAADOA-DXAAACAAB0A-GfAADOA-IXAAACAAB0AAAMA-MfAADOAACaAABiA_GdA-RlAABeA_FhA-qBA-VFAABaA-dHA-YZAAEQA-aXAAAwA-cfAAGAAAB0A-fZAAEQA-lDA-iJAAEcA-kjAABQAAEYA-pjA-oJAACeAAAGAABcA_EFA-3HA-uZAAEQA-wfAACSA-0DA-zXAAAqAAB0A-2XAAAqAAB0A-5ZAAEQA-_DA-8jAACiA--JAAAAAAGOA_DJA_CjAACeAAFoAAAGAAAMAABiA_sfA_TBA_QhA_LFAADwA_NHAAGAA_PZAAB-AAEGA_SlAAGYAABiA_rFA_WHAADWA_qXA_ZlAAGYA_phA_gDA_djAAHuA_fJAAAAAAGOA_oJA_jZAAB-A_npA_mjAAEAAAFoAADEAAAGAABiAAA2AAAMAABwBBPHBAIdA_xlAABeBAHhA_6BA_1ZAAEQA_3FAABaA_5XAAAwAACABAGFBABDA_-ZAAEQBAAXAAAqAACABADZAAEQBAFXAAAqAACAAAAMAABiBBCZBAnBBAQhBANfAAB-BAPXAAAwAACABAmlBATfAACaBAlNBAcjBAXDAAFeBAZFAAAWBAbJAABsAAAABAkJBAjXBAgDAAAoBAiFAAAWAAEyAACAAACIAABwAABiBAtlBAsXBArFAAFMAAAMAACABBBhBBAFBA7NBA2DBAzJAAIWBA1jAAEwAABkBA6JBA5jAABsAAFoAAAKBA_XBA-fAAB-AABwAABEAAAMAABiBBOfBBFFAADWBBNBBBIhAAGABBMNBBLlAAGYAABiAAHkAAAMAADUBBjBBBiFBBZhBBUdAABaBBWfAADwBBYZAAAWAADUBBhlBBcdAABeBBeZAAAWBBgfAAGYAADUAABiAABCAAAIBEUXBCVHBCUZBCBBBBqhAAAwBBsdAAAgBB-NBB3JBBwDAAAoBB2lBBzLAAAyBB1fAACaAACYAABiBB7LBB6lAAAyAABiBB9fAACaAACYBCAfAACaAABwBCPhBCEdAAEQBCMNBCJLBCIFAAACAAAMBCLfAAB-AACYBCOfAAB-AABwBCTlBCSFAAFMAAAMAABiAAASBDxLBDOFBDBlBCsBBCbNAAAyBCdhAABYBChdBCgZAAHAAAASBCnJBCkDAAAABCmjAABkAAHCBCrjBCqDAABcAAAGAAHEBDAZBCvNAAAyBC1hBCydAAEQBC0fAAB-AABwBC7DBC4JAAAABC6jAABcAACQBC_JBC-jAABkAABQAAAGAAASBDNhBDMZBDFfAAB-BDHdAAEQBDLNBDKBAAC6AAGMAABwAAASAABiBDwfBDvZBDShAAB-BDijBDhBBDaNBDXJAABsBDZDAAEkAAAGBDcDAAEkBDgJBDflAABkAABiAAAGAAAMBDuBBDtJBDsDBDnNAAIOBDrdBDqlAAE-AABiAAEuAAEyAAE4AAAMAAASAADWBETBBESfBERZBD2hAAB-BEEjBD5DAAEkBEDJBD8NAABsBECdBEBlBEAFAAHAAABCAABiAACgAAAGBEQJBEPDBEINAAIOBEOdBENlBEMFAAHAAABCAABiAACgAACGAACIAAASAADyAAAIBFCdBFBZBEqBBEZhAAEQBEpLBEolBEdFAAHABEjJBEgDAAE-BEijAABkAAEyBEnHBEmfAACaAAEKAAE0AABiAACABEshAAEQBFAHBE_LBE-lBE9FBE4JBEzNAAAyBE1DAAAABE3jAABkAABQBE8DBE7jAABcAAHcAAHeAAAMAABiAACAAAA2AAASAAA4BbZNBPCLBKtTBFIXAAEgBHCRBFLhAABgBGLBBFmbBFPZAAASBFRdAACgBFdjBFUDAAFIBFWlAAAyBFaHBFZpAAHmAAG0BFcJAABsAAAGBFhHBFgpAAHmAAG0BFlDBFkJAAAKAABSAAFiBFoFAAAMBFqlAAAyBF8HBF7ZBF0DBFvJAAAKBFxjAAFIBFzdAAHkAABUBF2dAAHkBF6JBF5jAABsAABcAABGAADIBGEjBGDdBGADAAFIBGCJAABsAAAGAAAqBGKdBGJJBGIDAAAKAABcAAEYAAAqBGlbBGOdAACgBGQZAAASBGkHBGbjBGUlAAAyBGaFBGXDAABqBGZJAABsAABOAABYBGjDBGiJBGflAAAyBGhFAAAAAABYAABSAABQAAAgBGnlAAAyBHBZBHAFBGzDBGsJAAAABGujAABqBGyHBGxfAAEOAAD8AACQBG7HBG2fAAEOBG6JBG5jAABsAABQAAD-BG_JBG-jAABsAABQAAAGAABYAADIBJOBBH1hBHeZBHHbAAFUBHJdAAEQBHLFAAC6BHdHBHOfAAB-BHWJBHRDAACWBHTlAAAyBHVjAABsAABcBHcDBHZlAAAyBHbjAABQAABUAABGAAAqBHgFAAC6BH0fBHxbBHklAAAyBHqJBHnDAACWBHpjAABsAABcBHsHAAGABHwDBHvdAACgAAAcAAAGBHzHAAGAAAEWAAByBI7ZBISbBIFjBH6DAAFGBH8lAAAyBICHBH_dAACgBIBpAAHoAAHWBIEJAABsAAAGBIRJBIIdAACgBIKDAAFEBIQHBINlAAAyBIPFAAAWAABcAAFcAABMBIgJBIVlAAAyBIfdBIYDAAGEBIcHBIbpAAG8AAHWBIeFAAGGAAFQAAGgBI6jBIpFBIkDAABqBImdAAGGBIolAAAyAAGgBI1HBIsfAACaBI0pBIvdAAG8BIzDBIylAAAyAAGgAABGAAHWBI5DBI4fAAEkAADWAAAGAABMBJNdBI-bAACgBJCJBJBlAAAyAADIBJMjBJLfBJIFBJHlAAAyAADIBJKlAAAyAADIAAByAABMAAAcBKsHBJ_JBJgbBJTdAACgBJfZBJWhAAFUBJYjAABsBJeDBJblAAAyBJdFAAAAAABYAABQAAAcBJ2ZBJthBJkdAAEQBJsFBJnDAAAABJpjAABsBJrlAAAyAAGaAAA8BJvlAAAyBJ1FBJyDAAAABJ0jAABsAABQAABYBJ-FBJ5DAAAABJ7jAABsBJ9lAAAyAAFeAAAWBKrDBKQbBKJhBKEZAAFUBKIfBKHdAACgAAAcAAByBKPjBKMFAABqBKOlAAAyAABYAABMBKihBKbZBKUdAAEQBKaFBKXlAAAyBKZjAABqAABUAAA8BKhfBKgFBKfdAAD6AAAcAAAWAAByBKqjBKlFAABqBKpZBKolAAAyAABYAAAWAABMAABKAAAQBNZbBKwlAAAyBMGhBLXFBK0BAAC6BK2ZAAFUBK4dAACgBLKDBLDHBK8JAAAABK-jAABqBLCRBLBXAAEaAAGcAAAcBLJRBLGjAABqBLIXAAEaAAAgAAAcBLWRBLTHBLSjBLPJAABsBLRXAAEaAABOAAIcBLVXAAEaAAAgAAAcBLZZAAFUBLvHBLsBBLdXAAAwBLjJBLgDAACWBLijAABsAABcBLlfAAGABLrRBLqDBLpjAABQAAGcAADSAAByBLudAACgAAGqBMBBBMAXBLzRAAEaBL_fBL6JBL3DAACWBL5jAABsAABcBL-DBL9dAACgAAAcAAAGAAByAADYBMFRBMEXAAEaAADYAAAMBMwFBMJdAACgBMvZBMMBAAAWBMgHBMXDBMQJAAAABMSjAABqBMWRBMVXAAEWAAGcAABiBMfRBMaXAAEWBMeJBMdjAABsAABQAAGeAABiBMuRBMtXBMojBMlDAABqBMnJAABsAAAGBMsDBMrJAAAAAACQAABQAACcAABiAAGiBNIHBNHBBNAZBM9DBM2JAAFEBM4jAAFGBM8RBM7XAAA2AAGcAABiBM_pAAHoAAIEBNGRBNDXAAA2BNFdAACgAAGiAABiAABYBNYBBNXXBNWRBNRDBNOJAAFCBNQjAAEqAAEYBNVjBNUJAABsAAAGAABcAABiAADYAABYBOPFBNclAAAyBN2hBNfBAAC6BN1fBN0dBNjZAAB-BNtDBNmHAAD6BNsRBNpJAAAABNrXAAEaAADQAAASBNzRBNwXAAEaBNyHAAD6AADQAAASAAAYAAEIBOOZBN7BBN6dAAGGAAAYBOBXBOARBN_fAAB0AAEIAABiBONHBOIJBOHdBOGfAAD6AAEIAAAYBOMDBOLjAABqAAGcAAGeAACcAADIBOtHBOiBBOXhBOUXAAAwBOWfAAGAAAEIBOZlAAAyBOhZBOeXBOdRAAA2AABiBOgfAACaAAEIAADIBOsZBOrRBOqfBOnhAAB-BOplAAAyAABYAAEIAAAMAAAWBPBfBPAXBO3ZBOyhAAB-BO0RAAB0BO2lAAAyAABiBO_BBO6lAAAyBO-hBO9RAAEaAAASAADIAAAWAADYAADWBYyTBUVbBQolBPHXAAEeBP7RBPKhAABiBPkBBPNZAAASBPPdAABeBPRfAAGYBPZjBPUFAAAMBPWDAAFoBPYJAABsAAAABPjJBPeHBPdpAAImAAG0BPiDBPhFAAAMAABCAAFiAABSBPmdAABeBPoZAAASBP6HBP5FBPsfAADWBP0JBPvjAABsBPzDBPypAAHaAAG0AABQBP4DBP3jAABcAABSAABOAAGoAAAgBQRBBQOZBP_hAADIBQHjBQCDAAFeBQEFAAAWBQGJAABsAAAABQJFAAAWBQNHBQMpAAIoAAHWAABCBQQfAAGYAAByBQnHBQUfAAGYBQmZBQXhAADIBQfJBQajAABsBQeDBQdpAAHaAAHWAABQBQlDBQkjBQjFAABcAAD2AABMAABKAAByAAAQBSoFBRpHBQsXAAE0BRQhBQ1BBQwfAADWBQyZAAAWBQ0RAAAMAAByBRHZBQ4RAAASBRCDBQ7dAAEQBQ9JAAIWBQ_fAAB-BRBjAAEwAABkBRGJBRFpAAIUAAIwAABKBRNRBRKdAAF0BRMpAAISAAIwBRPfAADWAAByBRoRBRTfAADWBRVZAAASBRfJBRedBRZDAAA-BRbBAAAMBRdjAABsAABQAAF2BRnjBRiBAAAMBRmDBRldAACiAAF2AACkAABkAAB6BSDBBR6hBRtdAABaBR1DBRwjAABQBRyZAAAWBR0RAAAMAAAcBR3RAAAMBR5ZAAAWAAAcBR8RAAAMBSCXBR_ZAAAWBSBdAAA4AAAcAAB6BSnhBSSRBSHZAAASBSJdAAF0BSNDBSMXAAEaAAAgBSRJBSQXAAEaAAAgAAAGBSiZBSdDBSWjAAEwBScXBSZdAAA4BSbfAAB-AAFKAAAQBShXBSgfAAB-AAFKAAAQBSmXBSlfAAEKAAByAAAQAACoBTyhBTxHBTMBBStXAAAwBS9ZBSwfAAB-BSydAAEQBS4DBS1JAACWBS3jAABQAABkBS8JBS7jAABsAABcAAAABTJRBTEDBTBJAACWBTDjAABQAABkBTIJBTHjAABsAABcAAAABTLfAAGAAAByBToXBTPdAAA4BTbDBTSJAAG-BTURAAEaBTaZBTXfAAB-BTZjAAGUAABkAAAcBTjZBTeRAAASBTiJBThjAABsAABcAAAABTnJBTmRAAEaAAAcAAAABTsZBTrRAAASAAD2BTwRBTvdAAF0AAGoAAD2AABCBUUBBUTHBT8XBT3ZAADQBT5RAAA2BT7dAAA4AAAcBUSRBT_ZAAASBUJJBUGDBUDdAAHMBUFpAAHaAAG0BUIjAABsAABcBURjBUQDBUNdAAFmBUPfAAGMAAF2AAAAAABkAAB6AABCAABYBVrXBU-HBUhBBUahAAAwBUclAAEeBUgZBUffAACaAADyAADIBUjlAAEeBUxDBUmJAAG-BUwfBUthBUqZAAB-BUsFAAE0AAAWBUvFAAE0AABYAADyBU9fBU4ZBU1hAAB-BU3FAAE0AABYBU8hBU7FAAE0AAAWAADIAADyBVqfBVVZBVChAAB-BVSBBVRFBVGRAAAMBVIlAAEeBVOjBVLDAAEkBVNJAABsAAAGBVQdAAIAAAGgAABCBVUlAAEeAACoBVpBBVmhBVZRAAEaBVblAAEeBVhDBVejAABQBVgJAACWAABkBVlJBVkjAABsAABmAAAGBVolAAEeAADIAAHsAADyBXzRBXydBWRhBVwZAAEQBV6BBVzlAABiBV1FAAAMBV5HBV4fAAGAAADyAABCBWQHBWFJBV-lAABiBWEpBWBDAAHaBWDFAAISAAAWAAIwBWPDBWIlAABiBWOfBWNFBWMjAAEyAABkAAAWAADyAAFEAAHsBW3BBWUFAAAMBW2HBWrJBWeDBWZZAAGEBWdlBWcfAADuAADyAADIBWmlBWjZBWifAACaAADyBWljAABsAAEwBWqZBWpfAACaAADyAADIBW1fBWuZAACaBW0lBWzDBWyjAAFoAAAkAAAAAADIAADyAABCBXLJBXAHBW_fBW8DAADuBW-jAABsAABQAADyBXKlBXJFBXIZBXFDAAIgBXHjAABsAABQAAHsAABCAACoBXllBXeHBXdfBXWFBXRZAAEOBXVDBXUjAABcAAAkAAFEBXcDBXbZBXajAADmAADCAAAWAAAAAADyBXkFBXjDBXijAABcAACQAAAGAABCBXxjBXwDBXvHBXuFBXtfBXsZAAEOAADIAADyAABYAACoAACqAABkAAAiBYRBBYQZBX5hBX4dAAEQAAAiBYPdBYGJBYFlBX-DAAGEBYAFAAHABYEHBYDfAACaAADyAABCAAB6BYOjBYNfBYKDAAEkBYMHAACaAAAGAADyAABMAAAiAAHYBYxHBYiJBYhZBYgdBYXhAAEQBYfpBYaDAAHaBYeFBYdjAABsAABQAAD2AAHWAAAiAAHYBYwDBYvZBYohBYndAAEQAAAiBYujBYtFBYslAABcAAB6AAD2AABMAAHYAABKAAAQBbYXBbXfBaKHBZDBBY4hAAAwBY6ZAACaBZAlBY9bAAGYBY_RAAA2AAASBZCRAAA2AABiBZblBZGbAAGYBZYZBZJhAAB-BZRDBZMJAAG-BZOjAAGUBZQRAAB0AACIBZTRAAB0BZXJBZWFAAFMAAAMAAAKBZaFAAFMAAAWBZzDBZeJAAG-BZqhBZhZAAB-BZnFBZkbAADWBZmRAAEaAAASBZpRAAEaAAAMBZyFBZtbAADWBZxRBZwZAAB0AADIAABiAABYBZ_hBZ2ZAAB-BZ4RAAEaBZ-dBZ9FBZ8bAAAqAAASAAAMAAAcBaJRBaCZAAB0BaIJBaHFBaGbAADWAADIAABYAACqAABiBaYhBaNZAAB-BaVBBaUFBaRbAADwBaTRAAEaAAASAABCBaXRAAEaAAAIBbGlBabbAAGYBbBBBauRBalDBagjAAEqBaiJAAFCBakZAAB0AAAkBatFBaoZAAB0BasJBarjAABsAAIKAAAGAABCBa4jBa3ZBa2FBazDAABcBa1JAABsAAAGAABCAAASBbAZBa_FBa-JBa9dAAHAAAAYAACIAABCAAASBbFZBbERAAB0AAAIAAHsBbWBBbVRBbQjBbLDAAEqBbPpBbOJAABsAAAGAAIEBbUJBbTDAAFCAABmAABkAABiAACoAAF4AAAOBgLXBgKfBczbBbeTAAEKBbglAAGYBcShBb5BBbkHAAAwBbmFAADwBb4pBbxDBbqZAAB-BbwLBbtJAAEEBbvjAABQAAD4AAAUBb3JBb2LBb1jAAEAAABcAAAUAAAGAAESBcRpBb8ZAAB-BcOFBb_HAADWBcHDBcGLBcDjAAHuBcFJAAAAAAD4AAAUBcNJBcMjBcLLAAEAAAAUAAGkAAAGBcQRAAEaAAAMAAESBcyRBcxpBcaHBcXFAADWBcZBAAA2AABYBcmjBclLBciDBcfBAAEqBchFAAHuAABYBckJAAEAAAAGAAAUBcwJBcvDBcuLBcrBAAEsBctFAAAAAABYAAAUAAGkAAD4AAESAABiBebZBc2hAAB-Bc4RAAB0BdqTBdTBBc8HAACaBdQdBc_lAAEeBdPLBdKJBdDDAAEmBdJpBdGFAAIABdIjAAEiAABcAAESBdOjBdNDAAEkAAAGAADkAAB8BdSlAAEeAAGgBdVlAAEeBdpLBdgjBdfFBdepBdbDAAH-BddJAAEiAADsAAESAABYBdoJBdnpBdmFBdlDAAAAAABQAABYAAESAADkAAB8BeEBBeDdBduHAAAgBeClBeBpBd4DBdzjAAEkBd3JBd2LAAE-AAAUAADkBd6FAAHABeAJBd_LBd-jAABkAAEyAAAUAAAGAAESAABiAAAYBeaLBeRjBeQpBePFBeOlBeLDAABcBeNJAABkAADsAABiAAAMAAESBeZJBeYpBeXFBeWDAAAAAABQAAAMAAESAADkAAAUBfPTBeqRBejBBeghAAEaBeilAAEeAADIBelhAAEaBepFBeolAAEeAADIAAAWBeslAAEeBfOLBe9jBe8hBe1HBeyBAAAwBe0FAAE0AAAWBe7FBe4DAAH-Be6JAAEiAAAGAAEUAADIBfNJBfMhBfHBBfCHAAAwBfGFBfFDAAAAAAGsAAEUBfLDBfKFAAAAAAAWAAFeAADIAAGuAAAaBgJRBfsBBfThAAEaBfrdBfgjBfflBfYDAAEqBfaHAAA2BfeJBfdLAABkAAAUAAAGAADIBfqJBfjHAAA2BfpDBfoLBfnlAAE8AADIAAAUAAHGAAIeAAAYBgIdBfvhAAEaBf7jBf6lBf5FBf0DAABcBf4JBf3LAABkAAAUAAHKAAAWAADIBgHJBgGlBgFFBgAHAAFMBgEDBgDLAAAAAAAUAABQAAAWAADIAAIeAAAYAAASAAC0AAAECSKPB7XVBlCNBgRXAAAEBgTfAAC0BjrbBiEZBhRTBgYRAAASBg2BBgbdAAAYBg1hBgqjBgfJAAIeBghlAADIBgjFAAAWBgpHBgmDAABQBgoLAAAUAAAAAAFMBgslAADIBguFAAAWBg0DBgxJAAHKBgzLAAAUAABkAABcAAEaBhQhBg5dAAAYBhFjBg8JAAIeBhEHBg_DAAHGBhBLAAAUBhDlAADIAAE8AAA2BhHlAADIBhPDBhOHBhLJAAAGBhNLAAAUAABkAAA2AAEqAAEaBh3RBh2lBhVLAAAaBhnjBhYJAAGuBhahAADIBhgBBhdDAAFeBhfFAAAWAAAABhmHBhjFAAEUBhlDAAGsAAAAAAAwBhphAADIBhxHBhsFAAEUBhwDBhvJAAAGAAEiAAH-Bh1BBh0FAAAWAAE0AAAwAAEeBh_BBh-hBh7FAAAWBh9lAADIAAEeAAEaBiDhBiClAADIAAEeAAEaBjqhBjpRBi4TBifBBiKLAAAUBiUjBiNJAADkBiPpAAESBiRFAAAMBiTDAABQAAAABiWpAAESBiYFAAAMBialAABiBieDBidJAADsAABkAABcBihdAAAYBi3HBiklAABiBimpAAESBiwDBivFBiqJAAAGBisLAAAUBiujAAEyAABkAAHABi2jBizJAADkBi1LAAAUAAE-AAEkAAAgBjQBBjPlBi8LAAB8BjGjBi_JAADkBjBpAAESBjDFAABYBjFDAABQAAAABjIFAABYBjKpAAESBjODBjNJAADsAAEiAAH-AAEeBjoHBjVdBjUlAAGgAAEeBjnlBjYLAAB8BjeJBjbjAADkBjdDAAAGAAEkBjmDBjhpAAESBjlFBjkjAABcAAEiAAIAAAEmAAEeAACaAAB0AAB-BlBTBlAlBkPhBjwRAABiBjypAAESBkKHBj_jBj2JAAD4Bj4DAAGkBj6LAAAUBj-BBj9FAABYAAAAAAEsBkBLAAAUBkFDBkEJAAAGAAEABkJBBkIFAABYAAHuAAEqBkOFBkNBAABYAAA2AADWBkpBBkSpAAESBkoZBkXFBkWRAAAMAAEaBknHBkgDBkbJAAAGBkdjAAGkBkfLAAAUAAEABkiLAAAUBkmjBklJAAD4AAAAAAHuAADWAAB-Bk_HBk-FBktpAAESBk1DBkwJAAAGBkyLAAAUBk0jAABcAAEABk9ZBk4LAAAUBk8JBk7jAAD4AABQAAEEAAB-AADwAAAwAAGYAAEKBxaLBnrTBlGXAAAOBlIfAAF4BmWHBmJhBlclBlNBAACoBlPRAABiBlVjBlSJAABkBlUDAABmAAFCBlbDBlYpAAIEBlaJAAAGAABsAAEqBmIbBljBBlgZAAHsBliRAAAIAAB0Bl3RBlujBlnZAAASBlpFAABCBlrJAACIBltdAAAYAAHABlwZAAASBlyFAABCBl2DBl1JAAAGAABsAABcBmBDBl6FAABCBmAZBl9JAAAGBl_jAAIKAABsAAB0BmHjBmGJBmFZAAAkAAB0AAFCAAEqAAGYBmVZBmOBBmNRAAAIAAEaBmQFAABCBmUbBmTRAAASAAEaAADwAAB-BneBBnHlBmwDBmlhBmcRAABiBmkZBmfJAACqBmhFAABYBmjbAADIAADWAAB0BmvZBmuRBmpdAAAcBmrFAAAMBmtbAAASAAAqAAEaAAB-BnGJBm7hBm0FAABYBm6bBm3RAABiBm5ZAADIAAB0AADWBnFZBnAFBm_RAAAMAAEaBnEbBnDRAAASAAEaAADWAAB-AAG-BndbBnMZBnLFAAAWAAFMBnchBnVDBnURBnRJAAAKBnTFAAAMAAFMAAB0BnbJBnajBnZRAACIAAB0AAGUAAG-AAB-AAGYBnqhBnpZBnklBnjRAABiAAA2BnobBnnRAAASAAA2AAGYAACaAAAwBsJbBq0XBotRBoQBBnxHAAAQBoBJBn0DAABKBn2ZAAHYBn-hBn5jAABMBn7FAAD2Bn9lAAB6AABcBoAdAAAiAAEQBoDZAAHYBoFdAAAiBoPhBoIpAAHWBoODBoLFAAD2BoNjAABQAABsAAHaAAEQBoSZAAHYBoqhBoVdAAAiBofJBoYjAABMBoafAADyBoeDBodHAAAGAACaAAEkBohlAAB6BopDBooFBolHAABCBonfAADyAACaAAHAAAGEBosdAAAiAAEQBovdAAAiBqRhBpsBBpZJBpAlBo1jAABkBo3DAACqBo5HAACoBo7FAABYBo9fAADyBo_ZAADIAAEOBpIHBpDFAABCBpFDAAAGBpHjAACQAABcBpKfAADyBpSFBpNDAAAABpPZAAAWBpRjAADCAADmBpYZBpVDAAFEBpXjAAAkAABcAAEOBplHBpclAACoBpeFAABCBpgZAAHsBpkDBpjjAABQAABsAAIgBpnfAADyBprDBpqjAABQAABsAADuBqQFBpvHAABCBp7JBpyfAADyBp6ZBp1lAADIBp3DAAAABp5jAAAkAAFoAACaBqJDBqClBp_ZAADIBqBfAADyAACaBqGZBqFjAAEwAABsBqIfAADyAACaBqPZBqMlAADIBqOfAADyAADuAAGEAAAMBqzZBqqBBqVHAAHsBqhJBqYDAAFEBqglBqbfAADyBqdFAAAWBqfjAABkAAEyAABiBqplBqkpAAIwBqoDBqnFAAAWAAISAAHaAABiBqylBqxFBquHAABCBqwfAADyAAGAAAAMAABiAAEQBriHBq3fAADyBrNZBq6BAAHsBq-hBq9lAADIAAEeBrMRBrLlBrGDBrDJAAAGBrFjAABmAABsBrKjBrJJAABkAACWAABQAAEeAAEaBrhhBrSBBrRlAACoAAEeBrUFAABCBrgRBrflBrajBrZdAAGgAAIABreDBrdJAAAGAABsAAEkAAEeAAAMAAB-BsABBr_lBryDBrnfAADyBrtZBrqhAADIBrsFAAAWAAE0BrxhBrwFAABYAAE0AAB-Br-JBr1fAADyBr5hBr4FAABYAAE0Br9ZBr8FAAAWAAE0AAB-AAG-AAEeBsIhBsHlBsEZAADIBsGfAADyAACaAAEeAAAwBv3lBt4FBsvhBsOBAABYBsQHAABCBsoXBsTRAAB6BsnZBseJBsXjAABkBsZDAAAABsddBscfAAF2AAGMAAFmBsiDBshjAABcAABsBsmdBslpAAG0AAHaAAHMAAASBsuZBstRBssdAAAcAAA4AAA2AADQBsxHAABCBtXBBs8XBs5ZBs2RAAD2Bs4dAAGoAAF0Bs7RAAD2AAASBtWdBtLDBtEZBtBJAAAABtDRAAAcAAEaBtKRBtHJAAAABtJjAABcAABsAAASBtVJBtURBtPZAAAcBtTfBtSjAABkAAGUAAB-AAEaAAG-AAA4Bt3XBtoZBtdRBtcfAAByAAGABtjDBtgJAAAABtijAABcAABsBtnJBtmjAABkAABQAACWBt2fBt1dBtwDBttJAAAABtvjAABcAABsBt0JBtzjAABkAABQAACWAAEQAAB-AAAwBu4HBufBBt8hAACoBuSRBuDZBuAXAAAQBuCfAAByAAEKBuJDBuGXAAAQBuIfAAFKAAB-BuRjBuMXAAAQBuQdBuPfAAFKAAB-AAA4AAEwBueZBuddBuaDBuXJAAAGBuZXAAAgAAEaBucXAAAgAAEaAAF0AAASBuphBuoRBujXAAB6BunZBumdAAAcAAA4AAAWAAAMBu3dBuwDBuvRBuuZAAAcAAAWAAAMBu2jBu1ZBu0RAAAcAAAMAAAWAABQAABaBv2XBvThBu8RAAB6BvSfBvRZBvIJBvBjAABkBvHBBvEDAACkBvGdAAF2AACiAAAMBvKdAAF2BvQDBvPBBvOjAABQAABsAAAMAAA-AAASAADWBvvBBveZBvZRBvYfAAByAADWBvddBvcpAAIwAAISAAF0BvuRBvlDBviJAABKBvkpAAIwAAIUBvtdBvsJBvrfBvqjAABkAAEwAAB-AAIWAAEQAAASBv1fBv0ZBvzRAAByAAAMAAAWAADWAAE0BxZXBwmRBwRBBv8HAAAQBwQfBv_ZAAByBwPhBwIJBwDDAABKBwFjAABMBwHFAAD2AABcBwOjBwLDAABQBwNpAAHWAAHaAABsAADIAAGYBwVZBwUfAAByAAGYBwlhBwejBwdFBwaHAABCBwcpAAHWAAIoAAAWBwkDBwjFBwiJAAAAAABsAAAWAAFeAADIBxYhBw_BBw-dBw9ZBwsHAAAgBwuFAAGoBw8fBw1JBwyDAABOBw0jAABSAABcBw7jBw4DAABQBw6pAAG0AAHaAABsAADWAAASAABeBxXZBxWdBxVfBxOjBxFJAABSBxLHBxIDAAFiBxKFAABCAAAMBxNpAAG0AAImBxUFBxTDBxSJAAAAAABsAAFoAAAMAAGYAABeAAASAABiAAEeB1wTBzFbByQFBxzHBxgfAADWBxiXAADYBxsZBxlBAAAWBxrlBxohAADIBxqRAAASAAEaAAAyBxyhBxxRBxwlAABiAAAyAAB0AAB-Bx_BBx2ZAAAWBx4RAAAMBx6fAAEIBx-hBx9lAABYAAAyAAB-ByLhByKlByDZAADIByHXByGfAAEIAACaByJRAABiAAA2AAAyByPXByOfAAEIAAGAAAAwBzElByrhByUZAADIByoBByjXByYHAACcByeJBybDAAGeBydjAAGcAABqBygdAAAYByifAAEIAAD6BylRAABiBynfAAEIAAB0ByqdAAAYAAGGBzDBByufAAEIBywdAAAYBzCZBy5DBy0RAAASBy4XBy3HAADQAAD6AAEaBzBHBy8RAAASBzAJBy_XAADQAAEaAAAAAAD6AAB-AAC6AAAyB1vlB0ahBzxFBzaHBzLBAABYBzNXAADYBzPRAABiBzVDBzSjAABcBzUJAAAGAABsBzZJBzYjAAEYAAEqAAFCBzcBAABYBzkZBzfRAABiBzjXBzidAAGiAACgAAA2BzoDBznpAAIEAAHoBzwJBzvjBzsRAABiBzuXAAGcAAA2AAFGAAFEB0ZdBz0ZAAGiB0YBB0FHBz4RAABiBz6XAACcB0AjBz9DAABQBz_JAACQAAAAB0EDB0DJAAAGAABsAABqB0PDB0IRAABiB0OXB0LJAAGeB0NjAABQAABsAAEWB0XJB0WjB0TRAABiB0VXAAGcAAEWAABqAAAAAAAWAACgB1KFB1JZB00HB0jBB0gRAAAMB0iXAADYAAEaB0lXAADYB0zRB0ofAAByB0uJB0rDAAAGB0tdAAAcAACgB0yDB0xjAABcAABsAACWAAEaB04BB03dAAGqAACgB1IXB1DJB1CfB09RAAByB0_DAADSB1BjAAGcAABQAAGAB1HDB1GjAABcAABsAACWAAAwAAFUB1uBB1tZB1sdB1bDB1QRAAAcB1UHB1TXAAAgAAEaB1WjAAIcB1aJB1ZXAABOAAEaAABsB1jHB1eRAAAcB1ijB1hXAAAgAAEaAABqB1rJB1qjB1nRAAAcB1pXAAGcAAEaAABqAAAAAACgAAFUAAC6AAAyB7WXB5dRB3SBB11HAAAQB2jJB14DAABKB2UbB2DhB18jAABMB2CFB1_ZAAAWB2BlAABYAAAyAABqB2LZB2GfAAByB2IFAAAWB2KdAAAcAAD6B2TdB2OFAAA8B2SlB2RjAABUAABqAAAyAAEQB2chB2XjAABMB2bFB2alAABYAAAyAABqB2iZB2ffAAByB2hdAAAcAACgAAFUB3DbB2uZB2nFAAAWB2tDB2sjB2rlAAFeAAAyAABsAAAAB24hB23lB2yFAABYB22DB21jAABQAABsAAAAAAAyB3CdB27FAAA8B3BDB3AjB2_lAAGaAAAyAABsAAAAAAEQB3RdB3GZAAAcB3QhB3PjB3KDAABQB3OlB3NFAABYAAAAAAAyAABsAAFUAACgB4shB3nZB3WdAAAcB3mbB3jJB3ajAABMB3cfAAByB3gFB3flAADIAAAyB3ilAADIAAAyB3llAADIAAAyAACgB4RbB4EJB3rjAABMB39FB3yHB3vDAAAGB3xfAADWAAEkB38fB31pAAHWB37dB34DAABGB36lAAGgAAAyAAG8AACaB4DDB4CdB4BlAAGgAAAyAAGGAABqB4QlB4HdAAGgB4PDB4MHB4LFAAFQAAGGB4OpAAHWAAG8AAGEAAAyB4fjB4UJAABMB4edB4dDB4YHAAFcB4clB4bFAABcAAAWAAAyAAFEAACgB4rDB4qlB4lHB4kJAAAGAABsB4pdB4opAAHWAAHoAACgAAAyAAFGB5EZB5DFB4wfAAByB40bB4zHAAEWAAGAB5ClB49JB48HB45DAAAGB47dAAAcAACgAAGAB5BDB5AjAABcAABsAACWAAAyAAC6B5cbB5bdB5aFB5JHAAAqB5ZfB5SJB5NDAABGB5RlB5QjAABUAABQAAAyB5YDB5XlB5WjAABcAABsAAAyAACWAAB-AAC6AAEQAAFUB7VhB6WBB59bB58lB5jZAADIB5lFAABYB5zDB5sHB5pJAAAGB5rjAABQAABsB5yfB5vJAAD-B5xjAABQAABsAAEOB57JB56jB53HAACQB55fAAD8AAEOAABqAAAAAAAyB6VdB6UZB6BHAAAgB6LjB6EDAABQB6GJAABSB6KlB6JFAABYAAAAAAAyB6TlB6OFAABYB6SDB6RJAABOAABsAABqAAAyAAASAACgB68bB67FB66lB6pHB6ijB6ddAAAqB6fJAAEYB6hDAABcAAAKB6kdAAAqB6oDB6nJAAAGAABsAAFIB6rZAADIB6zDB6ydB6vJAABGB6xjAABcAABsAAHkB65JB64jB63dAABUAAHkAAFIAAAKAAAyAAAMB7UZB7TdB7IjB7FHB7CDAAFiB7EJAABSAAAKB7HpAAG0AAHmB7SDB7RlB7OHB7NJAAAGAABsB7QpAAG0AAHmAAAyAAFIAACgAAASAABgAAEgCKrTCDERB-5bB8KXB7ddAAA4B7fZAAASB73BB72hB7jHAAA2B7lLAACAB7nlAABiB7pFAAAMB7vJB7sDAAHeB7ujAAHcAABcB71NB70DB7zjAABQAABkAAAAAAAyAAEQB8JhB76LAACAB78lAABiB8IFB8DJB8AHAAE0B8CfAAEKAACaB8HDB8GjAAEyAABkAAE-AAHAAAEQB-KHB8vLB8OBAAAIB8QfAADyB8SZAAASB8uhB8hjB8WJAACIB8YDAACGB8gNB8bdAACgB8dlAABiB8fFAABCAAHAAAIOB8tDB8kJAAAGB8sNB8ndAACgB8plAABiB8rFAABCAAHAAABsAAEkAAB-B9TFB8yfAADWB80ZAAASB9ShB9DjB84BAAAMB86JAAE4B88DAAEyB9CNB8_dAAEuB9BlAABiAAE-AAIOB9FBAAAMB9NNB9MDB9JJAAAGB9LlAABiAABkAAEkB9RJB9QDAAAGAAEkAABsAAB-B9hlB9WhAABiB9YZAAASB9gfB9fdB9cNAABwB9eBAAGMAAC6AAEQAAB-B93BB9kZAAASB92NB9xhB9sDB9pJAAAGB9rjAABQAABkB9wJB9vjAACQAABcAAAAB91dB90fAABwAAB-AAEQAAAyB-JNB-IhB-FdB-AJB99jAAHEB9_DAAAGAABcB-EDB-DjAAHCAABkAAAAB-HZAAASAAHAAABYAAAyB-MZAAASB-gBB-ThB-QlAABiB-SFAAAMAAFMB-fdB-YNB-XfAABwAAB-B-cLB-bfAACYAAB-B-eFAAAMAAACAAEQB-4hB-3dB-mNB-lfAABwAACaB-uJB-rLB-qfAACYAACaB-tlAABiAAAyB-2DB-xlAABiB-1LB-0fAACYAACaAAAyAAAoAAAgAAAwCAxLB_QHB-9BAAAIB-_FAABCB_JhB_ClAABiB_IdB_HZB_GfAADUAAGYAAAWAABeB_PdB_OfB_NZAADUAAAWAADwAABaCAYdB_fZB_UfAADUB_eFB_XBAAAMB_dhB_aNAAHkB_clAABiAAGYAAGAAADWB_7BB_2lB_jhAABiB_lFAAAMB_rNB_oXAABEB_qfAABwAAB-B_xDB_uJAAAKB_wjAAFoAABsB_1JB_0jAABkAAEwAAIWB_4XAACAB_6FAAAMAAFMCAThB_-lAABiCASfCABNAABwCALjCAEJAACICAGXAACACAKDCAJFAAEyAAAWAAAoCARDCAQFCAPJAAAAAABsAAAWAAFeAACaCAXfCAWXAACAAAAwAAB-CAwlCAbhAABiCApBCAeFAAAMCAkDCAjZCAiXAACAAAAqAAEQCAoZCAnXAACAAAAqAAEQCAvZCAuFCAtXAACAAAAwAABaAAEQAABeCCRNCBadCA1fAABwCBPBCA4FAAAMCBOHCA7XAAA2CBNlCA-hAABiCBIDCBBJAAAGCBHZCBEpAADECBGjAAFoAAEAAAB-CBMjCBLJAAGOAAAAAAHuAAGYAADWCBThCBSlAABiAAGYCBZFCBYHCBXZAAEGAAB-AAGAAADwCCQlCBdhAABiCB5BCBgFAAAMCBuHCBtZCBoDCBlJAAAGCBnjAAFoAACeCBsjCBrJAAGOAAAAAACiAAEQCB4ZCB3fCB0DCBzXAAB0AAAqCB2XAAB0AAAqAACSAAEQCCPFCCIHCCHZCCCDCB_jAABcCCBJAAAGAACeCCGJCCFjAAEYAABQAAEcAAEQCCOZCCNXCCMfAAB0AAGAAAAwAAEQAABaAABeCDDlCCUhAABiCCqBCCpZCCaHCCZfAACaAADOCCcFAAAMCCiDCChfCCgXAAB0AAACAADOCCoJCCnfCCmXAAB0AAACAADOAAAAAAFUCDCFCDBZCC2HCCxJCCwfAAEOAADOCC1jCC0DAABcAACWAABsCC8JCC7fCC6XAAB0AAAwAADOCDADCC_jAABcAABsAACWAAFUAAC6AAAyCKqhCG9BCGCZCELbCDcHCDLXAADQCDNLAAHsCDPFAAAWCDVjCDSJAACQCDUDAABQAAAACDXlAADICDbJCDaDAAAGAABcAABkCD4XCDfdAAA4CDhfAAEKCDjLAACACDlFAAAWCDvDCDojAABQCDqJAAHgCDuNCDtlAADIAABkAABsCD3NCD2JCDzjAAFOCD1lAADIAABcAAAAAAD6CD-DCD7lAADICD9FAAAWAAFMCEENCEBFAAAWCEDlAADIAAFMCEKJCEHlAADICEJFAAAWAAFMAAAoCFldCEmHCEPXAAAgCERpAADGCETfAACaCEllCEWLAACoCEeJCEZjAACQCEbDAAAGCEdFAABYAAHuCEkjCEhDAABQCEjFAABYAAAAAAEAAAECCEwNCEpXAABECErfAABwCEvFCEulAABYAAGYAADWCFKLCFDJCE6lCE1DAACqCE3FAABYCE5fAAF2AADWCE8XAACACFCFCE_DAAAACFBjAADCAAGUAAFMCFFXAACACFJDCFIjAABQAABsAAAoCFkfCFbJCFUXCFPDAABOCFRjAABSCFTFAAIAAABqCFWDAACkCFaFCFZjAACmAAGUAAACCFjjCFeDAABQCFiXCFhFAAIAAAAAAAAoAABsAADOCGBlCF6HCFpLAACoCFxjCFsDAABQCFuFAABYCFwJAACQAAAACF5JCF0fAACaCF2FAABYCF4DAAAGAACiAACeCF8FAABYCGAfCF_XAACwAAAqAACSAABeCGibCGhfCGgdCGHXAAA4CGJLAACYCGRFCGMHAACSCGONAABwCGQlAABYAAAyCGTNAABwCGfHCGajCGXDAABQCGZJAACQAAAACGeJCGdDAAAGAABqAABsAAACAAAcAAByCG8lCGvHCGmLAACoCGuNCGtdCGqXAABECGsfAABwAAByAAAcAAAaCGxFAABYCG7fCG6dCG1NAABwCG5LCG4XAACAAAEWAAAaAAAcAAByAAFyCIjbCHUXCHBdAAA4CHTZCHEfAAEKCHGLAACACHIlAADICHSFCHNjCHMHAAE0AAFKCHRJCHQHAAE0AAFKAABkAAFwAAAcCIiHCH3DCHkfCHZFAADWCHjlCHcLAADyCHiNCHfdAABwCHhZAADIAAAcAADaAAFwCH2ZCHzFCHojAAEwCHqJAAAGCHyNCHtdAAEuCHvLAABCCHxlAADIAABkAABsCH1lAADIAAFwAAByCIhjCIIJCIBfCH8LAADyCH-FAADWCIAlAAD8AAFwCIHZCIElAADICIGFAAE2AAFwAAByCIWLCILfAADyCIVZCIUNCIPdAACgCIRlAADICITFAABCAAFwAADsAAByCIgNCIflCIaZAADICIefCIddAABwAAAcAAByAAE6AADsAAEqAAAQCKHZCJudCI7XCIoNAABECI2fCIxjCIslAACwCIuJAABSCIwLAACAAAAyCIzLAACACI1lAACwAAAyCI6FCI5HAAE0AAFKAAFsCJtHCJWDCJFfCJANAABwCJCjAAH6CJEJAAAGAABsCJVlCJKLCJJFAABCAAFsCJUNCJNpAADECJPJAAAGCJTFCJSjAABcAAEAAAFsAADOAAGYCJsjCJfJCJafAACmCJelCJdFAAEYAAFsAAGYCJrNCJoLCJjfAABwCJlpAADECJnFAABCAAFsCJqfAABwAAEsAADsAAEqAAAQCKGFCKFlCJ-HCJzLAABCCJ5jCJ2DAABcCJ4JAAEYAAFACJ9DCJ8JAAAGAACeAAGICKEXCKBLAACACKDfAACwAAFKAAAQAABeAAA8CKpFCKeHCKLLAABCCKXDCKWlCKVNCKUdCKRXAABECKTfAABwAAByAAAcAAAaAAFyCKdJCKcjCKblAAEYAAFyAAGIAAFECKofCKndCKiNAABwCKmLCKlXAACAAAAQAAAaAAAcAAByAAAWAACCCP1bCP0lCLvLCLEFCKxHAABCCK9BCK0hAABYCK6dCK3fAACYCK5ZAAAWAAB-CK8ZAAAWAAEQCK_fAADyCLDhCLCZAADIAACaAAGACLsHCLPBCLIhAACoCLKZAAHsCLOdCLNfAACYAAB-AAEQCLdjCLYdCLTfAACYCLXhCLWZAADIAAICAAC-CLcZCLbhAADIAAC-AAGqCLrDCLmdCLhfAACYCLlhCLkZAADIAAICAAC-CLqZCLphAADIAAC-AAGqAAHqCLufAADyAAG4COHFCNWJCMrhCMEjCL5dCL2HAAEYCL4NAACEAAAUCL7ZAADICL9fAAD8CMDRCMABAABYCMCHAAEYAACaAAAcCMGBAABYCMUHCMLdCMKNAAEuAAAUCMNDAAAGCMTRCMQZAADICMSfAADWAAEkAAGICMiRCMXZAADICMhNCMcdCMbfAABwAACaCMgfCMfpAAECAAG8AACaAAAUCMqXCMpDCMmdAABGCMoZAADIAAAcAAGIAAAQCM_HCMwdCMvNAAEuAAAUCM-ZCM9RCM0fAADWCM2BAAAWCM4DAAAGCM8NCM7jAAEYAABQAAAUAACCAAEQCNVRCNKBCNDZAAAWCNJdCNINCNHfAABwAAB-AAAUAAEQCNUfCNPdCNONAABwAAAUCNTXCNSZAAB0AAEQAAAwAAGAAACCCOGNCNthCNaBAABYCNmdCNdHAAEuCNfXAABECNljCNkRCNjDAABcAAGyAAAQAACMCNoZAADICNsDCNrjAABcAACMAAEoCOFRCN8dCNxHAAEuCN5BCN4jCN1ZAAAWCN3fAABwAAB-AACMCN7fAABwAAGACOEZCN_BAAAWCODjCOCDAABcAACOAACMAAEQAACCAAAUCPzNCPAhCOrHCOmjCOddCOOJAACECOYBCORZAADICOTXAAAuCOVfAABwCOXDAABQAAAACOafAABwCOcZAADIAAICCOjBCOgJAACQCOiDAABQAAAACOlZAADIAAGqCOqDCOpJAAAGAACMAAHqCO_XCO-fCOvdAABECOxZAADICO9BCO4JCO1DAAD-CO3jAAD8AAHqCO8jCO7DAABQAAAAAACMAAGqAAG4AADYCPyBCPnHCPYdCPJJCPGDAAAGCPIjAACEAAHqCPXjCPMfAABwCPWZCPPXAAAgCPRpAADECPVRCPUDAAFeAAAAAACCAAB-AACMCPmRCPlZCPgJCPdDAAAGCPfjAAIqAAHqCPkjCPjDAAFeAAAAAACMAAEQAACCCPxXCPqdAABECPwRCPvZCPufAAB0AAG4AAEQAACCAADYAAC-AAAUAAA6CSJlCREFCQ9LCQShCP7BAABYCP9HAABCCQRfCQQdCQBZAAF2CQPXCQENAABECQKJCQHjAABkCQJDAAAAAAFSCQODCQNjAABcAABsAAHKAADQAAAYAAEICQ8RCQ7ZCQWHAABCCQ6dCQrBCQaNAAGGCQkJCQdDAAAACQfXAAGoCQjfCQijAABkAAGUAAEICQmXAAGoCQqDCQpjAABcAABsAAAoCQ5fCQuNAABwCQ0JCQxDAAAACQzXAAB0AAAwCQ4DCQ3jAABcAABsAACWAAEIAAAYAAFaAACCCRDNCRCdCRBfAABwAAEIAAAYAAAUCR8BCRVHCRUdCRLZCRKfAACaAAEICRThCROLAACoCRSNCRRfAABwAAEIAAAUAAFaAAAYCR7XCR6fCR5dCRaNAABECRsZCRlJCReDAABOCRihCRhjAABSAAHqCRkRAAB0AACCCRrjCRqpCRpLAAIwAAAUAAH0AABsCR4hCR3LCR0JCRxDAACqCRzjAABkAAHqCR2pAAIwAAH0AAAUAAFaAAAYAADWAADYCSIhCSHdCSGfCSBNAABwCSFLCSEZAAF2AAAWAAAUAAEIAAAYAAC-AAA6C3WNCnbLCagVCSPTAAAUCV1bCTERCSTZAAAaCSvBCSshCSXFAADaCSdHCSaXAAAQCSclAAB8AAEeCSflAAB8CSrXCSmJCSjDAADsCSljAADkAABcCSqjCSpDAABQAAAGAAEYAAEeCSufAADOAAB-CTBhCSydAACgCS8XCS5HCS2FAAACCS4lAAB8AAHACS7fAADOAACaCTAHCS_lAAB8AAEeAAAgCTDfAADOAAB-CVKXCTjHCTIFAAACCTiBCTLZAAAeCTfhCTUJCTPDAAAoCTRjAAAsCTTlAACsAABcCTWlAACsCTYfAADOCTejCTbDAABQCTddAACgAADMAAG6CThdAACgAAEQAAAMCUvhCUUJCUHBCTujCTpFAADCCTrZAAAkCTtfAADOAAEOCT2DCTxZAAFECTzFAAAACT1fAADOAAEOCUAFCT5ZAAAWCT7fAADOCT9dAACgCT_lAABYAADmCUCfAADOCUGZCUFlAADIAABcAAEOCURZCUKjAAAkCUMlAADICUQDCUPFAAAAAAAMAAFoCUTfAADOAACaCUWfAADOCUoZCUfBCUaFAAAWCUejCUdDAABQAAAGAAG6CUhlAADICUnjCUmDCUlFAAEwAAAMAAAGAAGOCUuBCUtjCUsDAABQAAAGAAG6AACaCVHBCVEZCU7JCU0DAAFECU2FAAAWCU6jCU5lAABkAABiAAEyCU9FAAAWCVDjCVCDCVBlAAFeAABiAAAGAAE4CVGfAADOAAB-CVJfAADOAAGACV0hCVhBCVaFCVVJCVQjAADCCVSfAADOCVUZAAAWAAB0CVXfAADOCVZZAAAWAAB0CVglCVdZAADICVffAADOAAB0AAEeCVzHCVkfAADOCVsjCVrZCVoJAAAkCVqlAADIAAEeAAB0CVyDCVxJCVwFAAAAAAAMAABWAAEqAAA2AAEaCZXXCXQRCWjBCV6HAAAQCWgfCV9ZAAByCWRhCWIJCWBjAADkCWDlAAB8CWFDAADsCWHFAADaAABcCWKlAAB8CWQDCWNjAABQCWPFAADaAAEYAAAGCWTFAADaCWbjCWapCWXJAAG2CWZDAAHOAAAGAAIUCWfDCWeJAADsAAE2AAEwCWiFAADaAADWCW1hCWqZCWnfAAByCWplAAB8AAGYCWslAAB8CW0fCWzFCWwHAAACCWypAAHWAAIoAAAWAAGYCXJfCW4ZAAByCXIFCW7HAAACCXHlCXCjCW_JAABkCXBDAABcAAAGCXGDCXFJAAAAAACQAABQAADIAAAWCXPFCXOZCXNHAAACAAGAAAB-AADwCYcFCX3lCXUHAAACCXgBCXXhAABYCXfZCXcJCXbdAAGGAAF0CXedAAGGAAF0AAASCX2ZCXrhCXoJCXljAABkCXnfAACuAAGMCXqfAACuAAGMCXxjCXuJAABkCXwDAABcAAAGCX1DCX0JAAAAAACQAABQAAASCX5HAAACCYJBCYIhCYBJCYAZCX_dAAGGAABeAAASCYHfCYGZCYFdAAGGAABeAAASAAGYAABiCYbfCYahCYZZCYYdCYTJCYQjAAFgCYSDAAAAAAFoCYXDCYWjAAGWAAGOAAAGAABeAAASAABiAAGMCY8hCY7BCYmHCYlZCYidAAAgCYklAACsAABeAAASCY6fCY5ZCYwDCYrJAAIOCYtlAACuCYvjAABQAAEYCYylAACuCY4jCY3JCY2dAAFgAABeAAAGAABcAAASAADWAAAMCZWBCZVZCZCHCZBdAAAgAAF0CZUfCZLJCZGDAAIOCZKjCZJlAABkAABiAAEyCZTjCZSdCZRDCZQpAAHSAAISAAAGAAF0AAE4AADWAAASAAAMCaflCZ0hCZbRAAB8CZlBCZeFAABYCZkHCZjZCZifAACaAAEKAAASAAE0CZzZCZujCZtFCZqJAABkCZsDAABcAAHeAAAMCZyDCZxfAACuAAEKAAEqAAASCaKBCZ7ZCZ6RCZ5fAAByAAEKAAEaCaJRCZ-FAADaCaEjCaDHCaCfAAFKAAB-AAE0CaIJCaHDAADsAAEwAABWAAASCaeHCaRZCaQRCaPfAAByAAEKAAEaCadFCaYJCaXdCaWfAAD6AAB-AAA4CacjCabDAABcAABuAABWAAAWAAAwAAEeCigTCeNRCb8bCaldAACgCanZAAASCb7hCbGBCarFAAAMCatlAABiCa7HCa0JCaxDAAAKCazjAACIAABcCa2XAAA2Ca6jCa5DAABQAADKAABWCbBJCa-DAAAKCbAjAACIAABcCbFjCbEDAABQAAAGAAEYCbiHCbTjCbKlAABiCbSFCbNJAACICbPDAAEyCbRXAAE0AABOAAHACbZfCbWFAADWCbYlAABiAAHACbhDCbgJCbdFAAAACbflAABiAAHAAAG6AAEkCbwJCbljAACICbrDCbolAABiCbqFAAAAAAHACbvXCbufAAEKAACaAAAgCb6DCbzlAABiCb5FCb4XCb3fAAEKAACaAAAgAAHAAAAGAAEQCc6FCb_BAAAMCcVhCcClAABiCcUdCcFZAAHkCcTfCcIHAAD6CcOjCcLJAACICcNDAAEyAAAGCcSDCcRJAAAAAAIqAAFeAAGYAABeCctZCcoHCcZfAAEOCcnlCcijCcdDAABcCcfXAAE0CchJAABkAABuCcmJCclDAAAAAABQAAG6AAGYCcsXCcrfAAB0AAGAAAAwCczHCcydCcxfAAD6AAB-AAEQCc5fCc4dCc3XAAGSAAAwAAEQAAB-CdylCc9hAABiCdrBCdWZCdBdAAHkCdRHCdKDCdFXAAA2CdHJAAAKCdJjAAFoAABWCdMfAACaCdQjCdPJAABkAAFuAACiCdVfCdUXAAB0AAAqAACSCdgjCdZDAAFoCdbJAABkCdfHCdeXAAA2AAIaAAAGCdqDCdjJAAAKCdpfCdoXCdnHAAA2AAE2AABWAAB-AAEwCdxfCdwdCdvZAAHkAAAWAABaAADwCeMfCeLdCd2ZAAHkCeKBCd5XAAGSCeDDCd8JAAAKCeCHCeBhCeAjAABQAABWAADIAAFMCeJJCeIhCeHjAACIAABcAADIAADKAAAWAABeAAGYCfbXCeQdAAGSCfaZCe9bCemBCelhCeWlAADICeYFAAAWCeaHAADQCegJCedDAAFECefjAAAkAABcCekjCejDAABQAAAGAAEYAACCCe8hCepfAAEKCezjCesJAAAkCeyDCevFAAEwCexlAADIAAFwAAFqCe7DCe6HCe3FAAE0Ce5lAADIAAFwAAFKAAGIAACCCfZlCfIBCfHhCfCHAACyCfEFAABYCfGfAACwAACSAACCCfYFCfLHAAE0CfXhCfSDCfPJAAAACfRfAACwAAFKCfWJCfVjAABkAAGIAAAGAACCAAA8AABeAAAcCifhChWBCgjZCf0bCfhFAAAWCfrJCfkDAAFECfmjAAAkCfqHCfplAADIAABcAAGUCfzjCfuDAABQCfyHCfxlAADIAADKAAAGAABWCgSdCgFJCf4DAAGECf6FAAGGCgCHCf9pAADGCf_fAACaCgBjAAFgAAHuCgEjAAFgAAGUCgRjCgIDAABQCgKFAAGGCgQHCgNpAADGCgPfAACaAAFuAAAGAABWCgilCgVFAABYCghHCgcDCgZJAACqCgbjAABQAABWCggJCgfjAABkAACiAABGAAAqAABeChVfCg-bCgpFCgodAACgAAAcCg1JCgylCgtjAABkCgvDAACqCgxdAACgAAAcCg0dAACgAAAcCg9jCg4DAABQCg8HCg7dAACgAAAcAAAGAABWChCFChBlAABYAAFyChMDChLlChKHChHJAACqChJjAABQAABWAAEWAAFyChUHChTJChSjChRlAABkAAFyAAHwAAHyAAEWAAByCieHCiJDChqbChbdAACgChpZChijChflAADIChhFAAEwAAFwChoJChlFAAAAChnlAADIAAFwAABWAAAcCh-FCh1fChudAAD6Ch0lChxJAAAAChzjAABcAABWAABeCh9ZCh8lCh5jAABcCh7JAAAAAABWAAGYAAByCiIZCiHdCiGfCiDJAADuCiFjAAH6AABWAAFsAAA8AAAWCidjCicJCiTbCiOZAAAkCiSfCiRdAACgAAAcAAByCiZZCiWdAAFgCiYlAABkAABeCiblAABkAAFyAABKAAEqAAAQAACCClObCjjFCjilCi_hCimBAABYCiodAACgCiqZAADICiyfCitHAADWCixXCiwpAAECAAG8AAAgCi-RCi5DCi2JAAAACi4jAABcAAG6Ci9JCi8jAABkAAEkAACkAAAcCjBdAACgCjhZCjEBAAAWCjgRCjVHCjIfAADWCjQjCjLDAABcCjNJAABkCjPXAAEWAABuCjUJCjTDAAAAAABQAAG6CjbJCjYjAABkCjaDAAAAAABQCjfjCjeDAABcAAAGAACQAACCAAEQAAA6ClNlCkkHCkdBCkAhCjpZAADICj1jCjsdAACgCjuDAABQCj0RCjxJAABkCjzXAAA2AADSAAAcCj_DCj4JAACqCj-XCj7dAAAuCj9RAAA2AAAcAABWAAHqCkYZCkPjCkEdAACgCkORCkHfAACaCkJDAAFeCkLJAABkCkNXAAA2AADSAACCCkXRCkSXAAA2CkWDCkVJAAFEAABWAAHqAACCCkcRCkbdAACgAAEQAACCCkjhCkgZAADICkidAACgAAGqAAC-ClCBCkzjCkoJAABkCkyXCktZCksDAAFeAAAGCkxfCkwpAAECAAH0AAG4AADYClBXClAfCk_DCk-JCk5ZAAFECk7hAACqCk9RAAEsAACCAAH2AAHqAAG4AADYClMhClFZAADIClLfClKXClJdAACgAAGqAADYAACaAAC-AAA6CnalCmDFCl0hClTBAABYClzfClydCljDClYHAAD6ClajAABcClcJAAAACliRClhZClgXAAB0AABWAAH4AAGKClpjClmJAABkCloHAAD6AAAGClxRClwZCltHAAD6ClvXAAB0AAGUAAFSAAGIAAAYAAEICmCRCmBZCmAfCl_dCl6BAAGGCl8HAAD6Cl-XAAB0AAAwAAAYAAEIAAFaAACCCnBBCmsHCmTZCmSdCmPDCmKJAAGECmMXAAAgCmOfAACaAAEICmRfAACaAAEIAAAYCmrhCmiDCmhRCmYJAACqCmaXAAA2CmgfCmfdCmejAABQAABWAAAYAAEIAAASCmqjCmpRCmmXAAA2CmoJAABkAADSAAASAAHqAAFaCnAfCm_XCm6hCm1jCmyJAABkCm0DAABQAAAGCm5DCm4JAACqAAH2AAHqCm-RCm9ZAAB0AAFaAACCAADYAADWCnZfCnYRCnXZCnGXAAB0CnWHCnVdCnQDCnLJAADuCnPhCnOjAAH6AABWAAC-CnUjCnTJAABkAADSAAHqAAAYAADYAAAWAAAMAAEIAAA6CzblCtMhCqXTCo8bCoFVCniZAADICn8HCn3XCnmFAADYCnoBAACcCnqdAAAYCnsfAAEICnyDCnvjAAD0CnxpAAIEAAIkCn2JCn1jAAD4AAEkAAAACn5fAAEICn7RAABiAAB0Cn-RAABiCoAfAAEICoEBCoDFAABYAABCAACaCoHZAADIColBCoKFAABYCokHCoNXAACyCoPRAABiCojfCoaDCoTjAABQCoVpAADGCoZJCoYdAADuAAAcAABWCocpAADGCoiJCohdCogjAACEAAH8AAAcAAAAAAByAABCConRAABiCorXCoqfAAEKAAByCo7HCoyDCoxfCowFAADWAAD2AAByCo6JCo5jCo4fCo3FAADWAAD2AAByAAEqAABKAAAQCpsFCo_BAABYCpfHCpGVCpDXAADYCpFfAAG4AADyCpIXAAE0CpKRAABiCpWDCpVfCpUdCpTZCpQjAABcCpSJAADuAABWAAHYAAAiAADyCpeJCpdZCpcjCpbdAAFgAAAiAAEqAAHYAABKCprZCpiRAABiCpmVCplfAAB4AADyCpqXCppfAACwAADyAAAQAAHsCqWfCp_ZCpwVAAB4CpyXAACwCp-dCp9HCp2BAACaCp6DCp5RAABiAAD2Cp8RAABiAAD2AABCAAAiCqVBCqUHCqDXAACyCqFRAABiCqTVCqMjCqJJAAD4CqLDAABQAAAACqSDCqRJCqQdAADuAAAiAABWAAH8AAHYAABCAAAWAADyCtLXCr6bCrZHCqmBCqddAAAuCqfRAAA2CqhZAADICqlfCqkpAADGAAIIAADUCqyFCqpdAAAqCqrfAADWCqxVCquRAAFQCqwZAADIAADUAAF4Cq0ZAADICrKVCrJRCrAJCq5jAADkCq7DAAAoCq9pAAHWCq_dAAGgAAHSCrIDCrDjAAFcCrFpAAHWCrHdAAGgAAIkAAAAAAAMCrYfCrXdCrSDCrPJAAA0CrRjAADAAACMCrWjCrVJAACEAAAAAAHqAAGqAAF4Cr5FCrcBAABYCreZAADICr4fCr3RCrsJCrpdCrkjAACECrmVAAGgCroDAAA-AACKCrrpAAECAAG8CrupAAECCr2DCrxjAABcCr1VCr0dAAGgAAG8AACMAAAGAAAIAACaAABCCtKfCsFBCsCHCr_RAAA2CsBZAACaAAASCsEFAABYAABCCsnZCsIRAAB0CsmHCsVdCsSDCsNJAAA0CsPjAAFiCsRFAAFkAAAMCsUFAAFkAAAMCslVCseDCsZJAAAoCsdFCscjAABcAACeAAAMCskJCsjjCsiFAAFWAAAMAAFmAAAKAAAYAAAICtJRCs2VCs1HCsyJCstjAADkCsvDAAAoCsxFAAFQAAAWCs0FAAFQAAAWAAHsCtIFCs_jCs6DAABcCs-JCs9dAAFYAAAYAAFECtHJCtGDCtFHCtEdAAA0AAAYAAHsAAFSAACMAAAWAAASAADyAACACyQXCxZfCvcHCt5bCtSTAAEKCtUFAADWCtmBCtXRAAA2CtZZAACaCtldCtgDCtdJAAA0CtfjAADAAACICtkjCtjJAACEAAAAAAEyAAEQCt4VCttDCtqJAAAoCtsjAAGQAADCCt3RCtwZAAByCt2dCt1JCt0jAACEAABQAAAAAAEQAAAMAAC-CuhZCt8BAACaCueVCuNFCuATAADYCuCRAAByCuIJCuFDAAAoCuHjAAFWAABQCuMDCuLjAABcAACIAAAKCuPRAAByCuXJCuSDAAAoCuWTCuVjAAD4AABQAAAMCudTCucDCubjAAD0AADCAAAAAAAMCugRAAB0AACCCvLVCu0TCulFAADYCuzBCuoRAAAQCuuJCurDAAAoCutjAAD4AAEwCuyjCuxpAAIEAAIMAAAkAAAWCvKRCu3BAAAQCvBJCvAdCu7DAAAoCu_jCu-FAAFWAAAWAABQAAEQCvJdCvIDCvHFCvGjAABcAAAkAAAWAAFEAAEQAAASCvbTCvadCvTDCvQJAAA0CvSjAAD0AAAkCvVFAAE0CvZBCvYRAAA2AACCAAAWAAEQAAFaCwSbCvfTAAEKCv9RCvqVCvjZAAByCvpFCvmBAAFsCvopAAECAADGAABCCv8FCvtZAAB0CvvpAAECCv7dCv2JCvzDAAA-Cv1jAACEAACKCv6jCv5DAABcAAAGAACMAAEQAABCCwRFCwQBCwBZAAAWCwPVCwOdCwJJCwGDAAA-CwIjAACEAACGCwNDCwMjAABcAACIAAAGAAEQAACCAAAIAABCCw8ZCwVRAAB0CwnTCwmVCwlFCwaBAAICCwgJCwdjAAD4CwfDAADqAABQCwkDCwjjAABcAACQAAAGAABCAACCCw7BCw6VCwzJCwsDAAIOCwyFCwxjCwwdAAGCAAF0AACGAABCCw5jCw4FCw3DAABcAAAGAABCAACIAACCAAAICxYBCxXFCxGTCxBRAAAMCxFVCxEpAAIEAAIMAACCCxWRCxVVCxODCxLjAABcCxNJAADsAAAkCxUJCxTpCxSjAAG2AAIKAAIMAAAGAAFaAAASAABCAAHsCyPbCxoTCxnZCxiBCxfHAADQCxhFAAAWAABCCxmHCxlFAAE0AAF8AAGAAAB-Cx0BCxzRCxsHAAA2CxyVCxxZCxwFAAAWAABCAAB-AAF4AAF6CyOHCyNVCyGJCx9dCx6DAAAoCx8jAACEAABQCyFZCyEFCyBjAAFWCyDDAAAoAABQAAF8AAB-CyMZCyLFCyKRAAEWAAF6AAF8AAB-AAF4AAGAAADyCzaTCzDBCykbCyjRCyWZAAASCyifCyZVAAEICybHAAGMCyfDCyeFAAAMAABCCyhFAAAMAABCAAB-AAEaCzCZCypFCyoRAAAMAAEaCzBdCy0DCyzRCyuVAAAcCyyHCyxfAACaAADyAABCAAEaCzAjCy_HCy6VCy5fAACaAADyCy-RCy9fAACaAADyAACCAABCAAH8AAAiAAHiCzPbCzOHCzNFCzIfAADWCzMRCzLZAAASAAB-AAEaAAC8AAAwCzZFCzYZCzXRCzWHCzVfAAEOAADyAAAwAAEaAAHiAAC8AACAC3VXC3UfC1rHC1MVCz1BCziRAAAQCzuTCzlFAADYCznbAAEICzpZAACaCzthCzspAADGAAIGAADICzwZAACaCz0hCzzpAADGAAIGAABiC0dFCz4TAADYCz6bAADWC0OZCz9RAAByC0HJC0GdC0BDAAAoC0FpC0EhAAG0AABiAAIGAABeC0NhC0MdC0LpAAG0AAIGAABeAABiC0chC0VJC0UpC0TRAAHWAAASAAIGC0bDC0apC0ZRAAHWAAASAAIGAAFEAADIC01ZC0gRAAByC00TC0jbAAEIC0tJC0sdC0nDAAAoC0rpC0qhAAG0AABYAAIGAABeC0zhC0ydC0xpAAG0AAIGAABeAABYAAAMC1LbC1KdC05TAAAYC1BJC08DAAAoC1AjC0_pAAG2AAIGAABcC1JhC1IDC1HpC1GRAAHWAAAMAAIGAAAAAABYAAHAAAAWC1qTC1PbAAEKC1hZC1SBAACaC1URAAB0C1gdC1fhC1cDC1ZJAAA0C1bjAAFiAABkC1epAAG0AAIGAACCAABeC1phC1mBC1lRAAA2AAFyC1oFAAE0AAAWAADIAAA6C2hTC1ubAAEKC1-ZC19FC10BC1zdAAIAAABeC18hC13RAAB0C17pC16dAAG0AABeAAIGAACoAABCC2gBC2fhC2UjC2TpC2MRC2FDAABQC2LJC2IVAADkC2KFAAAMAABCAAAGC2SVC2PJAAG2C2RDAABQAAAGAAFyAAIGC2eFC2dJC2YRAAAMC2cVC2bDAADqAABmAAFyAABkAABCAADIAAHsC3TVC28RC2lZAAByC23BC22pC2vjC2qhAAHWC2sDAAHOC2uJAAG2AAAGC21FC2ybAAFsC20hAAHWAADIAABCAAIGC27hC26pAAHWAAIGAACoC3SBC3RhC3QpC3FjC3CJAAG2C3EDAABQAAAGC3PFC3IbAADeC3OJC3NZC3MDAAIOAABmAAASAABkAABCAAIGAABiAAAIAAA6AAF-AAB2DAWXDAVfC8MHC4xTC3cbAAEKC4SZC3fBAACaC4HVC3iFAADYC32lC3lhAAB4C31dC3oRAAAcC30LC3vJC3sjAABkC3uDAAGyAABQC3zDC3yjAAD0AABsAACWAAC6AABaC4GLC4FdC36RAAAcC4EhC4BjC3-DAAFiC4ApAAG0AAGmC4DpAAG0AAGmAABYAABeAAAyC4JRAAB0C4RhC4MlAACwC4QdC4PpAAG0AAESAABeAACCC4UFAAE0C4wBC4bhC4YlAACyC4apAADGAAGmC4vLC4eRAAA2C4uVC4tdC4slC4nJC4kjAABkC4mDAAGyAAEwC4rDC4qjAAD0AABsAAIWAADIAAEQAACCAAFUAAAWC7VVC5yRC41BAAAQC43ZAAByC5ZbC5UdC47FAAAqC5NlC4-hAAGgC5GjC5BDAADAC5FJC5ELAABkAAC6AACWC5MDC5LJC5KLAAC2AAC6AABsAABQC5TLC5ShC5RpAAHWAAGmAABYAAAyC5YpC5XhAAHWAAEQAADEC5dhC5cpAAHWAAGmC5xdC5wLC5vFC5oDC5jJAAAAC5njC5mlAABcAADIAABsC5ujC5tJC5slAABkAADIAACWAABQAAAWAAFUAAEQC6udC6TbC52FAAAqC6SBC6JlC56ZAAAgC58hAAAuC6EjC5_DAADAC6DLC6CpAAECAAGmAABgC6ILC6HpAAECAAGmAABgC6RLC6MZAAAgC6QhC6PpAADGAAGmAABiAAAyAAAMC6tZC6WBAAAgC6ahC6ZpAAG0AAGmC6sLC6rFC6kDC6fJAAAAC6jjC6ilAABcAABiAABsC6qjC6pJC6olAABkAABiAACWAABQAAAMAABgAAASC68bC67pC62hC6zBAADGC61FAADWAAAMC66LC65lAAECAABiAABgAADEC7UhC7TLC7CBC7BpAADGAADEC7SFC7LDC7GJAAAAC7KjC7JlAABcAABeAABsC7RjC7QJC7PlAABkAABeAAHMAAFmAAAMAACgAAF0C8LpC7kbC7fBC7aZAACaC7chAADGC7eRAAA2AACCC7hFAADWC7jlAAECAAA6C7uZC7nBAACaC7pRAAB0C7thC7sdAAG0AAAYAACCC8KhC7xBAADGC8JRC8IdC7_DC7-LC79FC74JAAAAC78jC77lAABcAAA6AABsAAAWAAAUC8HjC8GJC8FLC8ElAABkAAA6AAAUAAHKAAFSAAAYAAASAAFaAAESDAUpC83bC8QTAAEKC8SlAAECC82LC8vBC8mjC8bhC8YJAAEAC8aDAABQAAAGC8lRC8kVC8fZAAByC8hDAAHOC8jJAAEAAAAGAAA6AABiC8uJC8tDC8qRAAEsC8shAAEEAABiAAGwAABsC81RC80hC8zVAAHWAAA6AACUAAIiAAAyC-LZC86RAAB0C9eTC9BhC8-lAACwC9AdAAG0AABeC9dBC9WdC9VVC9GFAAGqC9ODC9NLC9KJAAEmC9MjAAHSAABsAABCC9UjC9TLC9SJAAHQAAAGAABCAAGwAACCC9clC9bFC9aVAAICAACCAAEuAABeAACUC9yhC9hdAAG0C9xLC9wlC9vFC9qDC9nJAAAAC9pjAABcAABsC9uJC9tjAABkAAGwAAAGAAEuAABeAACgC-KBC9_jC9-dC99LC98lC95DAAHSC97JAABkAAAGAABiAABgAAF0C-JLC-IJC-HDC-GdC-FlAAIuAABiAAF0AAGwAABsAABgAACUC_thC_cBC_BjC-mRC-RDAABQC-ZFC-UlAABYC-YLC-XJAADCAAAGAAAyC-lLC-kJC-dTAACIC-fVAAHWC-jdC-ilAABkAAA6AAAYAAAGAABCC-6LC-xFC-qlAABYC-wVC-tJAADCC-vDAABQAAAGAAFyC-5VC-4TC-1JAAHQC-3DAABQAAAGAAASAAEUC_AVC-_FC--lAABYAAAyAABCAAAaC_LlC_EFAABYC_KDC_JLC_IJAACqAABsAABCAAGwC_bLC_aJC_ZDC_URC_RTAAAKC_TVAAHWAAA6C_YVC_XTAAHUAAASAAFyAAGwAABsAAAyC_sLC_rlC_qFC_lJC_ijAABkC_kDAAAAAAGwC_pDC_ojAABcAABsAAAGAAAWAAIsAAHsDATBDASLDARFC_-TC_9lC_4jC_1DAABcC_3JAABkAAAGC_8JC_7DAAAAAAGwAABsAADIDAQVDAPdDAIDDAHlDAEjAABcDAGJAAAAAABsAADIDAOJDANlDAMjAABkAAGwAADIAAAGAAEQAAFaAAIYAAFUAACUAAGmAAEMAAC4"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0976
