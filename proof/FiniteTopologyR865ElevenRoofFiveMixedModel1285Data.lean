module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1285

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1216, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 130, 132, 136, 144, 257, 260, 296, 304, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[66], [40, 272, 288, 528, 544, 1040, 1056], [129], [68], [257], [132], [260], [130], [513], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨3174, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨149, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨808, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨910, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (2,8)], [68]⟩⟩,
  .edge ⟨3464, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2440, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨795, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨3590, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨19278, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18760, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨3357, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2333, ⟨[(1,6), (4,6), (0,7), (1,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13056, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨15622, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21760, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨12328, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨38144, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨14645, ⟨[(1,6), (4,6), (1,7), (2,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14752, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39168, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨42280, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,9), (4,9)], [129]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20552, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨42496, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨18534, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526438, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨565344, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨1352, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨166, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨26630, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26784, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196632, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨26677, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208944, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨393264, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨219280, ⟨[(3,5), (4,5), (1,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨217168, ⟨[(1,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨349696, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19040, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨217285, ⟨[(1,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨42267, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨217187, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1180952, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (3,8), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1115392, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨219141, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411749, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328448, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨348256, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨394008, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3157, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨197379, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196749, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨394125, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (2,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨1323144, ⟨[(0,7), (4,7), (0,9), (2,9), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18517, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215376, ⟨[(3,5), (4,5), (1,7), (3,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨16008, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨339968, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨39464, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417872, ⟨[(1,7), (3,7), (2,9), (3,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨327720, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨199941, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24774, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨3637, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1312256, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨38440, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨198917, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34464, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨223491, ⟨[(3,5), (4,5), (1,6), (2,6), (0,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨36910, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36893, ⟨[(1,6), (4,6), (0,7), (1,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25416, ⟨[(0,7), (3,7), (0,8), (2,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨1347624, ⟨[(0,7), (2,7), (0,9), (4,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨254725, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37000, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37960, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨25998, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨34184, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49998, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨1155112, ⟨[(0,7), (2,7), (2,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨54022, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨249861, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49237, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨245837, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨443213, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (2,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208899, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1181187, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1181232, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (3,8), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨1150976, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨331168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1126560, ⟨[(2,7), (4,7), (0,9), (2,9), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨412240, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395781, ⟨[(1,6), (4,6), (2,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2566, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨364704, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨222032, ⟨[(1,7), (3,7), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨1114248, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨447237, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414544, ⟨[(1,7), (3,7), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [130]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196651, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨209061, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨21331, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨24659, ⟨[(1,6), (2,6), (1,7), (3,7), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨393381, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨34077, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427309, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37792, ⟨[(2,7), (4,7), (0,8), (2,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115040, ⟨[(2,7), (4,7), (0,8), (2,8), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221259, ⟨[(1,6), (2,6), (0,7), (3,7), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1179792, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179811, ⟨[(1,6), (2,6), (2,7), (4,7), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179653, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨419096, ⟨[(0,7), (1,7), (0,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨419845, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨679939, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨353536, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨33984, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405528, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨233635, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25883, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨233477, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨233616, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327707, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12315, ⟨[(1,6), (2,6), (0,7), (1,7), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨22557, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨354333, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197541, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨197424, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨614427, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨591901, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050272, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069192, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13651, ⟨[(1,6), (2,6), (1,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨406864, ⟨[(1,7), (3,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨22056, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨22664, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526664, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨787739, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨602208, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨331014, ⟨[(3,5), (4,5), (2,6), (4,6), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788486, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573710, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1134592, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572949, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨350368, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788640, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25896, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨1049792, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787752, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨602310, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨655440, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1734, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨210512, ⟨[(1,7), (3,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655557, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨602195, ⟨[(1,6), (2,6), (1,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨603648, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩,
  .edge ⟨210629, ⟨[(1,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1619, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨396944, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572966, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3731, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨450704, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨408976, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385160, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1074056, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58248, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327822, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨788533, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589896, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨592008, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622728, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12430, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨14984, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨591104, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨330376, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨13664, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨362120, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21344, ⟨[(2,7), (3,7), (0,8), (2,8), (0,9), (3,9)], [132]⟩⟩,
  .edge ⟨354440, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨19027, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,8), (4,8)], [66]⟩⟩,
  .edge ⟨215627, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨14877, ⟨[(1,6), (4,6), (0,7), (1,7), (2,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238667, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (2,9), (4,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨591400, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨234576, ⟨[(3,5), (4,5), (1,7), (3,7), (0,9), (4,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨15438, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675864, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨34310, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1050118, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13896, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨657923, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨23067, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨42067, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (3,7), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨1200152, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨1310726, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨788992, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨798792, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨346696, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨22043, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨591387, ⟨[(1,6), (2,6), (0,7), (1,7), (2,8), (3,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨199757, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331227, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (0,9), (3,9), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨2350, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592128, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨346464, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (4,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨26920, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨806952, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨57491, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1311840, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨396389, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1204272, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1204227, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨657413, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨212069, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42080, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨54163, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115208, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨614440, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨405645, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨562016, ⟨[(3,5), (4,5), (2,7), (3,7), (0,8), (2,8), (0,9), (4,9)], [132]⟩⟩,
  .edge ⟨49254, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨526421, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1115688, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨592424, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1116712, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨15763, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049992, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BIYPAgHHAJgLAElVABATAAHRAAAIAAJNAAAeAAXhAAMpAADaAAOXAACGAAQfAACaAASlAACKAAWbAAVZAAAkAAAsAAC0AA5ZAAaXAACGAAcfAACWAAepAAEiAAgbAAAkAAmFAAllAAknAAEwAAHAAAC0AAodAAEqAAyBAAxDAAwlAAtJAAAAAAvjAAByAAB-AAC0AAA-AA4jAA3JAA2lAABIAAC0AAB8AACYAA7XAACGAA9pAAEiAA_fAACaAAAsABONABDRAAA6ABFfAAEGABHpAAFIABJXAAAEABNbABMZAAAkAAAsAABuACIRABRXAAAMABTfAACuABVpAAHuACHbABYdAAFGABsFABphABclAACKABkjABfBAAB2ABhDAAA8ABjJAABCAAGQABmDAAA8ABonAAGCAAGwABrZAAAkAADIAB-BABzlABwhAACKAByZAAAkAADIAB9DAB2ZAAAkAB8hAB5JAAAAAB7jAADgAADOAADIAADSACGJACFjACChAABCACEZAAAkAADIAAD6AAB8AABuADChACZZACMlAACKACObAAAkACQfAACoACUdACTpAADaAAC0ACYXACXpAADaAAC0AABuACblAACKADBbAC-XACfdAABAAChfAACyACvjACoBAClFAAB2ACnDAADgAAC4ACqJAABCACuFACtDAAA8AADkAAC8AC3FAC2JACzBAAAGAC1DAAA8AAByAADeAC9BAC8DAC7JAAAAAADeAAC4AADcADAfAACyAAAsAAAcAEYZAEXlADGbAAAkADuXADJdAAEsADbjADSFADNBAADoADPDAAA8ADRJAABIAADmADUJAABIADWfAACoADaBADZDAAByAABeAAC8ADlDADeFAAA8ADkJADhBAAAAADjfAACoAACmAADYADtBADsJADpFAAAGADrfAACoAABeAADYAAB0AEGDADxFAAA8AD9jAD0pAACOAD2JAABIAD4BAAByAD8nAD7dAAHGAAB8AAFAAEFBAEAJAAAAAEEdAEDnAAHGAAFOAAB-AACYAESjAERFAEKJAABIAEMBAADoAEQdAEPfAACoAABuAADmAADSAEWBAEVfAACoAABuAAB0AABoAEklAEjbAEgdAEdXAABAAEffAACyAAAsAEipAACOAAE-AAAcAABoAGThAFIZAEpbAAAkAEzdAEsXAAEsAEupAADaAEwfAACoAEylAACKAAC0AFHTAE2XAACGAE4lAACKAE6fAACoAE-FAE9pAADaAAC0AFGDAFDBAFCpAADaAAC0AFFpAADaAAC0AAA-AADWAFQXAFLTAACGAFNnAAF6AFPlAACKAAEwAGATAFTRAAAIAF_fAFWbAACyAFcNAFZnAAFUAFbdAABSAAAiAFelAACKAFuFAFnjAFiBAAB2AFkJAABCAFmDAAA8AAEmAFtJAFqBAAAGAFsDAAA8AAByAAEoAF-DAF5JAFyjAABCAF0BAAAAAF4dAF3nAAF8AAHSAAAiAF9BAF8jAADgAAEoAABwAAAgAAAmAGClAACKAGSnAGFfAAF8AGRbAGMDAGJdAAHcAGLpAADaAACUAGQFAGPpAADaAACUAAASAAAyAAEwAGrZAGWbAAAkAGkTAGZRAAAIAGbXAACGAGjnAGipAGfdAAEkAGhlAACOAAEEAABiAAGCAGqdAGnpAAEkAGpfAACoAAAyAADWAI_RAGuTAAAIAIAbAH7dAGyXAAAOAG0NAABWAHaDAHJlAHAjAG5pAACOAG7BAAByAG9JAABIAG_FAAA8AABwAHCfAACyAHEFAAA8AHIBAHHJAAAAAAGaAAEOAHZnAHSBAHNjAAEAAHPfAACyAHRJAAAAAAGaAHUFAAA8AHYjAHXJAAGGAABwAADQAAEwAH6FAHplAHijAHfJAABIAHhBAADoAAFeAHkfAACyAHoJAHnpAACOAADIAAGaAH5nAH4pAHxJAHujAAD2AHwBAAAGAAByAH3BAH0fAACyAH2jAAD6AAGaAAFeAACUAAEwAAASAH_lAH-pAACOAAE-AABOAI-lAIhDAIEFAAA8AIgnAIHNAAECAITjAIKpAACOAIMXAAAOAISfAIPBAAByAIRJAABIAABwAAAyAIffAIWXAAAOAIeJAIZBAAAAAIddAIcpAACOAAD6AABkAAFSAAAyAAFaAIjXAAAOAI9FAIyBAInpAACOAIxfAIwdAIrNAABSAItJAAAGAIvjAADoAAFSAADWAAAyAI8jAI1JAABIAI7NAI6fAI5nAAECAAFaAAAyAAFeAADCAAASAACCAJfdAJEbAJDfAACyAAAmAJeTAJHXAACGAJdfAJKNAABSAJQFAJPlAJOpAACOAABiAACCAJWBAJVlAJUpAACOAABiAACCAJcjAJbJAJalAABIAACCAABwAACMAAAmAAAcAAAiAS8NALrVAJkRAAA6AKuhAJnpAADaAJpfAAEGAJrXAAAEAKDbAKCZAJvnAAF4AJxlAACCAJ1FAJ0TAAGkAAGwAKBDAJ8BAJ5JAAEUAJ7TAAGkAAGwAKAjAJ_JAABCAAF2AAD6AAE4AAAsAKbFAKaTAKZlAKIDAAFQAKKnAAEwAKYZAKNdAAAwAKTjAKQBAAB2AKSJAABCAAAAAKXBAKWJAAAGAAGGAAEAAAAsAAC0AABuAKtDAKslAKrZAKgdAAAwAKmJAKjBAAESAKljAABCAAD6AKqjAKpBAAByAABEAAHOAAAsAAC0AABeALmZAKxfAACoAKzXAAAEAK1pAAFIALBbAK4TAAGkALAlAK9jAK8nAAGyAAHAAK_nAAGyAAHAAABoALlTALSFALRnALOJALHBAAAGALJjAAFOALLDAAFQALNdAAAwAACcALQlAAEwAAC0AAHAALkDALbBALWJAAFeALalALZnAAEwAAHAAAC0ALjjALinALfJAAFOALhdAAAwAABEAAHAAACYAABeAABuALofAAEGALqpAAFIAADIANpdALuZAAAwANShALxnAAF4AMhTAMeRAL1XAAAOAL3bAACiAMNFAL6DAAAKAMEBAL9jAAB2AL_pAABUAMBJAAAGAMDlAABoAABIAMGpAABUAMIlAABoAMMJAMLfAABSAAC0AAAAAMPlAABoAMRpAABUAMdDAMYBAMVJAAAQAMXfAABSAAC0AMcjAMbJAABCAAF2AAD6AAE4AMgfAABSAAAmAMrXAMkpAABUAMqlAMnbAAGOAMpRAAAOAAAcAACUANRlAMufAABSANADAM_bAMyFAACQAM6BAM1jAAByAM3JAADmAM5pAABUAADGAM-jAM9JAABCAACSAAHSAAAyANQFANDpAABUANPbANKjANHJAABCANJBAAB2AAAAANOBANNJAAAGAADGAADEAAAyAAASAAEwANmRANdTANWbAACiANYXAAAOANafAABSANcpAABUAADIANfXAAAOANhfAABSANlbANkpAABUAADIAAAyANofAABSAAAmAPDnANshAAF4AO-ZAOJbANwlAAGyAOGTANzXAAGAAOBFAN2DAAF-AN8BAN5JAAAGAN7jAAFWAABIAOAJAN_jAAFOAAByAAAAAODRAAAcAOFpAAFyAABiAOIpAAFyAACUAO9TAOQXAONRAAAOAOPpAAFyAABiAOmFAOTpAAFyAOVfAACoAOlRAOejAOZBAAFWAObJAAFOAOdDAAAKAAAAAOkJAOhBAAAGAOjDAAAKAAHQAAHOAABiAOopAAFyAO8DAOzjAOsfAACoAOylAOvJAAFOAOxBAAByAABEAAC0AO7BAO2fAACoAO6JAO5RAAAQAABiAAHOAAD6AAA-AADWAPCRAPBpAAFyAAE-AAAiARnhAQ0TAPzlAPIRAABoAPyZAPLbAACCAPfjAPUFAPPBAAB2APRDAAF0APTJAABCAAAAAPWJAABCAPcDAPZBAAByAPbXAAGEAABEAPeXAAGEAAA-APpDAPiFAAF0APkpAADaAPoJAPnBAAESAAD6AAGGAPxBAPwJAPtFAAAGAPvfAACoAABeAAGGAAEAAAAiAQzbAQUZAP3XAAGAAQFFAP6DAAF-AQAjAP9BAAB2AP_JAABCAAAAAQEBAQDJAAAGAABIAAByAQNjAQIJAABCAQMDAQLBAADCAAF2AAE4AQTBAQSDAQRJAAEUAABIAAE4AAHSAQyRAQjFAQYDAAAKAQeBAQbjAAB2AQdJAAAGAABIAQiJAQhjAABCAAByAAAAAQlXAAAOAQxDAQsjAQpJAABCAQrBAAB0AAF2AQwBAQvJAAAQAABIAAHSAAE4AAAiAAFmARmbARllAQ4ZAACCARMDAQ7FAAF0ARLRAQ-pAADaARGjARBBAAByARDJAABCARFXAAAOAACSARKBARJJAAESAADGAAD6AAAiARgFARXBARWRARRjAAB2ARTJAAAGARVpAADaAADGAAAiARZpAADaARfjAReRARdJAABCAAAAAAAiAADEARkXARjpAADaAAGiAAASAAEwAADWAS7ZAS6RASTTARsbAAAcASAFAR3JARwBAAAGARyDAAAKAR2jAR1lAABsAAFmAAEAAR_jAR6DAAAKAR-BAR9lAAB4AAFmAAAAAAGGASCXAAAOASSDASLJASGBAAAQASKjASJlAABsAAFmAAHSASRjASQlASPBAAByAABEAAFmAAGGAAA-AS5bAS4lASnFASYDAAF-ASgBASbJAAAGASdpAAB6ASfjAAHeAADGASipAAB6ASmjASlJAAEIAAAAAADEASpXAAAOAS3DASyBAStJAAEUASvpAAB6ASxjAAByAADGAS2jAS1JAAEIAACSAAHSAAASAAEwAADWAAGCAAE8AaSVAVhRATAXAAAMAUOdATDZAAAiATRhATGpAABiATOlATJTAABoATLbAAEEATNfAACuAABuATQnAAGCAAECAUHbATUTAADWATwDATblATYfAACuATapAAHuAADIATnJATeBAAEMATgFAACsATmjATjpAABgATlfAACuAADIAADQATvnATujATrpAAHuATtfAACuAADIAABIAAECAUGFAT3JAT0pAAHuAT2fAACuAADIAT9lAT6pAAHuAT8fAACuAADIAUFnAUEBAUBpAAHuAUDfAACuAADIAAAAAAECAADSAUNnAUKpAAHuAUMfAACuAADIAAE0AUmFAUlTAUehAUTlAABoAUVfAACuAUXpAABiAUdbAUaDAAAKAUcnAAGCAAECAABWAUiZAUhbAAAcAABWAUkpAAHuAAE-AABQAVgDAVFJAU4hAUrpAABiAU3TAUulAABoAU2bAUxBAAAQAUzfAAAyAU1jAABCAABmAABWAABQAVAZAU7fAAAmAU_bAU-TAAAcAABQAABWAVElAVDpAAHuAAE-AABqAVfBAVShAVRTAVKlAABoAVQbAVNfAAAyAVPjAAB0AABIAABWAABQAVaZAVVfAAAmAVZbAVYTAAAcAABQAABWAVelAVdjAAByAABMAABqAAB8AAA0AXfhAWsZAV9dAVmpAADaAVonAAE8AV8lAVrbAACCAVvFAVufAACoAAA4AVxXAAEsAV7DAV2BAV1fAACoAAA4AV6JAV5fAACoAAA4AAFAAAA2AAECAWrbAWAlAACCAWGXAWDTAACAAWFnAAF6AAECAWaFAWJfAACoAWTjAWMBAAB2AWSTAWPDAAF-AWRJAABCAAAAAABQAWZJAWWDAAF-AWYBAAAGAAByAABIAWqDAWhJAWejAABCAWgBAAEUAABmAWpBAWoTAWlfAAAyAWnjAADCAABIAABQAAB8AAA0AABWAW6TAWzlAWwXAAGEAWyfAAGKAAAsAW5nAW2XAAF6AW4fAAF8AAAsAAECAXedAXXnAXWbAW_lAAFmAXRjAXIBAXDFAAB2AXFDAAEAAXHXAAF6AADSAXKJAABCAXQDAXNXAAF6AXPfAAF8AAAsAAAAAXTXAAF6AXVfAAF8AAAsAAAcAXdlAXcbAXbfAAFsAAHgAAAcAAECAAGMAZLZAYMdAXvTAXkXAAEsAXunAXnbAADWAXppAAEkAXrfAACoAXtlAAEwAAC0AAHAAYLlAYGbAXzpAAB6AYBFAX2DAAF-AX8JAX5BAAAGAX7jAAEIAAB0AYAjAX_BAAHeAAAAAAEcAYDnAAFmAYFXAAEsAAHAAYIXAAEsAYKfAACoAABuAABoAZKbAYjTAYQXAACAAYilAYfFAYUpAAB6AYWfAAAyAYcJAYZBAAAGAYbnAAEwAAHAAYenAAEwAAHAAYhnAAEwAAHAAAHCAZJlAYyFAYnDAAF-AYtJAYqBAAAGAYsjAAEIAAB0AYxjAYwBAAHeAAAAAAEcAZIXAY_JAY2pAAB6AY8DAY5BAAEUAY7jAAEIAAD6AY-fAACoAAHiAZBfAACoAZHBAZGjAZFDAAByAAHiAAEcAAC8AABQAABoAABWAaLdAaEbAZPTAADWAaDlAZSnAAFmAaCfAZpDAZWFAABeAZgjAZZBAAByAZbJAAFoAZfXAZepAAC0AAFAAAHAAZoJAZjBAAHIAZnXAZmpAAC0AAD6AACYAAEcAZ3jAZyFAZtJAAFoAZxBAZwXAAD-AAHAAAAAAZ2XAZ1pAAC0AAFiAAA2AaBBAaAJAZ7FAAAGAZ_XAZ-pAAC0AAFiAAA2AAEcAAB0AAHgAABoAaKnAaJTAaIlAAEwAACCAAAcAAE0AaRTAaQlAaPnAAEwAAE8AABqAAGMAgGTAd_bAbQZAaXXAAGAAavFAaglAabhAACCAadRAAAcAafpAAB6AABiAaupAajhAADaAalRAAAcAatnAaqJAapdAAEkAAHCAasdAAEkAAHCAAECAAHKAa5lAayhAACCAa0RAAAcAa4nAa3pAAB6AABiAAGCAbPDAbIBAa_hAa-pAADaAAHKAbBRAAAcAbHnAbGdAbFpAAEkAABiAAHCAAECAbOJAbNjAbMpAAD2AAHKAAHMAABwAAACAcShAbXXAbUlAAGEAbWnAAF6AAECAbvFAbilAbbRAABoAbhfAbeDAABeAbgdAAFsAAAiAAAmAbmRAblpAADaAAHKAbufAbrjAbqpAADaAAHKAbtnAAF8AAECAAAmAcRDAcEBAb5lAb0RAABoAb4fAb3dAAFsAAAiAAAmAb_RAb8JAAAQAb-jAAB0AABIAcDfAcCnAAF8AAECAAAmAcQJAcHjAABCAcPlAcKRAABoAcOfAcNpAAC0AAD6AAAmAAHMAABwAAACAdURAcvdAcWXAAAOAccFAcZpAAFuAcbfAAFwAADIAcepAAFuAculAchnAAFmActDAcoBAclJAAAQAcnfAAFwAADIAcsJAcrjAABsAAD6AABwAAACAAHKAc_FAc-lAczDAAAKAc5jAc2BAAB4Ac4JAABsAAAAAc9JAc8BAAAGAABcAABMAABqAdBXAAAOAdLBAdKDAdJlAdGJAAAQAdIjAAByAABMAABqAAACAdTjAdSJAdRDAdQlAABsAABqAAACAABwAABkAd-dAd9nAd8fAdZlAAFmAdrDAdcFAABeAdiBAdfjAAEAAdhJAAHIAABIAdkXAABuAdqjAdppAdoJAAD2AABwAABiAACMAd7pAduXAABuAd6FAd1BAdyJAAAGAd0jAAD6AABIAd5JAd4jAAD2AAByAAAAAAACAABiAAAmAAGCAAAiAe7hAeGXAeDnAAF6AeFlAAGEAAECAeYFAeXfAeKZAACoAeOlAeNRAABoAAGIAeSjAeRpAADaAAHKAeWJAeVnAAF8AAECAABIAAHWAe6DAerJAeqfAedjAABCAejlAegZAACoAeiRAABoAAGIAepBAemZAACoAeoRAAAQAAGIAAHMAAHWAe5BAe4fAevZAACoAezlAeyRAABoAAGIAe3jAe2RAAB0AAGIAABIAAHWAABwAAACAfbZAfadAe_XAAEsAfDFAfCfAACoAAHWAfJnAfGpAAEkAfIfAACoAAHWAfZDAfOBAfNfAACoAAA4AfYJAfXjAfSpAAD2AfWRAfVfAACoAAA4AABiAAHSAABwAAACAABWAgFRAgElAftFAfmjAfhBAAB4AfjDAAAKAflJAABsAAAAAfsJAfpDAAAKAfrBAAAGAADCAABGAgDdAgCnAfxXAAAOAf5jAf4DAf1JAABsAf3BAAByAABwAAACAgBBAgAfAf_DAf-JAAAQAABGAAACAAHWAAHUAAE0AABWAACCAAGIAAAeA7lLAn0NAhbVAgMTAAAeAgOfAAEGAgQpAAFIAgSXAAAEAhabAghZAgahAgXnAAE0AgZlAACCAAGwAgcRAAGIAgglAgfnAAECAAHAAABoAgjdAABWAhZhAhAFAg1JAgsnAgpBAAAGAgrRAAGCAAAsAguBAAAGAgwDAAA8Ag0jAgzlAABIAAGwAAGmAg_jAg8BAg5lAADoAg7nAAFWAAGwAg-DAAA8AAGoAAGsAhOBAhNDAhEJAAAAAhMjAhHlAAByAhLRAhKnAAGCAAGwAAAsAAGsAADSAhYJAhXjAhSlAABIAhWDAhVnAAFOAAGwAADSAAD6AACgAADIAABuAh3dAhebAABWAh0TAhhXAABQAhjpAABUAhlfAABSAhtRAhslAhphAABoAhrZAAGMAADIAAC0AhzhAhyZAhxlAABqAAC0AAAmAABiAh2fAABSAAAyAjlnAh6lAAECAjCbAh9fAAA4AibZAiAhAAE0AiQFAiDpAAFyAiPTAiGXAACGAiMJAiJBAAAGAiLRAAAcAABiAiORAAAcAABiAACUAiWTAiTRAAAcAiVpAAFyAABiAiaDAiZpAAFyAACUAAGgAidpAAFyAjBRAjAhAitFAimBAijjAAFWAilJAAAGAAGsAioDAAA8AisJAirjAAFOAAByAAG8Ai_TAi2JAixjAAEcAi1BAi0DAAAAAAGuAAD6Ai-BAi5XAACGAi9DAi8jAAB0AAGsAAGuAACgAACUAADIAAAiAjkTAjFpAAFyAjJRAjIfAAFUAAC0AjZJAjUFAjNBAAAGAjThAjQDAAA8AjSjAAFOAAByAABiAjYhAjXfAAFUAAC0AABiAjjjAjgFAjdDAAA8AjfBAAFWAAEMAjifAAFUAAC0AABgAADWAmjTAlGRAkTZAjqbAAAcAkSlAjthAABoAj_DAjwFAAA8Aj4jAjzBAAByAj1JAABIAj3XAACGAAEgAj6XAACGAj-BAj9JAAAAAABCAAHSAkJjAkGFAkDBAADoAkFJAABIAAEeAkIXAACGAAA-AkRBAkMXAACGAkQFAkPJAAAGAABCAAA-AAEAAAFmAlFhAkwjAkXlAABoAkjFAkaBAAEaAkibAkdDAAA8AkfJAAEcAkhpAADyAAG8AAFmAkrDAkmBAAB0AkoJAAEcAkqXAACGAAEWAkvbAkuXAACGAAE4AAFmAkylAABoAlEbAk7FAk2DAAA8Ak6JAk5BAAAGAAByAAGeAk9XAACGAlDBAlCDAlBJAAAAAAGeAAE4AAHSAAFmAAE8AmihAmhZAl6bAlLfAACyAlhFAlWjAlPBAADiAlRlAACCAlTDAAA8AlVJAABGAAEyAlYDAAA8AlalAACCAlgBAldJAAAGAlfpAADMAABgAAByAlvJAlkjAABGAlmlAACCAlsBAlpDAAAAAlrXAACGAAE4AluXAACGAAHSAl5BAlypAADMAl0lAACCAl4DAl3jAADCAABgAAGuAADqAmglAmPDAl-FAAA8AmGBAmBjAAByAmDpAACOAmFJAAAAAABgAmMJAmJjAABIAmLpAACOAAD6AmOXAACGAAAYAmbBAmYFAmTjAADoAmVpAACOAmXJAAAGAABgAmafAADUAABeAmfJAmejAABIAAEAAAEMAAFmAAAiAAGCAnzlAnybAnNZAmohAACCAnMRAm9DAmsFAAA8Am2jAmvpAACOAmxBAAByAmzXAAAqAm1JAABIAAEgAm4XAAAqAm8BAm7JAAAAAABCAAHSAm_XAAAqAnLFAnGjAnDBAADoAnFJAABIAAG4AnKBAnJJAAAGAABCAAGmAAASAAGCAnPpAACOAnxhAnkDAnZJAnUBAAAAAnWFAAA8AnYjAABIAAD6AnjjAncFAAA8AneBAAByAniRAnhfAACyAACgAAAiAAGeAnwFAnrJAnoBAAAGAnqjAABIAADEAnvjAnuBAADoAAG2AAGeAAGiAAE8AADWAAEwAxoJAqNTAouVAn5XAACGAn7pAAEiAn9fAACaAodhAoSRAoBlAABoAoRbAoEZAAAcAoGjAAEcAoMFAoJBAAAGAoLDAAA8AAByAoQBAoPDAAAAAAGuAAD6AAC0AocZAoXbAoWnAAFaAAEuAoblAoadAABOAAAWAAC0AAAsAotZAosnAohlAAEwAorbAokdAADWAooFAonRAAAcAAAWAoqRAAAcAAAWAAC0AAF4AADIAqMRApdhApGZAozjAAEcAo1XAACGAo3pAADyAo5lAABoAo_DAo8FAAA8Ao-BAAAAAAD6ApFFApCbAAAcApEBAAAGAAByAAGuApIjAAEcApKXAACGApMlAABoApUDApPFAAA8ApRBAAAAApTpAADyAAD6ApYFApXBAAAGAAByApcbApbpAADyAAGuAAGcAp3ZApgXAACGAp2pApjjAAD2AptBApmDAAAAApobAAAcApqFAAAGApsfAADwAABeAp1FApwDAAA8ApybAAAcAp0lAACOAAByAAG6AAHaAqLpAp6lAACOAqKbAqJdAp-jAAD2AqAXAABAAqEBAqDfAACyAACqAqIFAqHDAAA8AAByAAG6AAAwAACCAAHaAAA6AtRbAralAqRjAABIAqdXAqaZAqVhAACCAqXRAAAqAqZnAAFEAAF4AqcdAABAAAAwAq_FAqgDAAA8AquhAqjZAACCAqrRAqoVAqndAAEEAAAwAqqfAACyAACqAqtfAACyAAAsAq6RAqxpAACOAqzBAAAGAq5dAq4VAq3nAAFmAAF4AADEAAGSAq-nAq9dAAFmAAAWAAEuArRhArCZAACCArORArJVArGpAABiArIdAAEEAAAwArNDArMfAACyAACqAAASArQfAACyAAAsArVBArUDAAAAAADSArZRArYpAACOAAD6AACYAr0XArddAABAArzZArgRAAAqAryhArjjAABGArlpAADMArrDAroFAAA8ArqBAAAAAAD6ArxFArwVArvBAAAGAAByAAA6AAGuAABoAAAwAscDAsRhAr-ZAr5jAABGAr7FAAA8Ar9BAAAAAADQAsORAsBBAAAAAsDFAAA8AsNjAsIVAsHnAAGCAAGwAsMnAsLdAAGGAAAwAAEwAADQAsQfAACyAAAsAsbnAsadAsVBAAAAAsXjAAGGAsZFAAA8AADQAAG0AAF4AtQFAtFhAssZAshjAABGAsrnAskpAADMAsqVAsnRAAGCAspBAAAGAAByAACUAAGwAs6VAsxRAswnAAGCAAGwAs5dAs4nAs1jAAGGAs3BAAAGAAByAAEuAAAWAtERAtDnAtAjAs_pAAD2AACUAtCBAAAGAAByAAEwAAA6AtPnAtOdAtJjAAGGAtNRAtMBAAAGAAByAABoAAG0AAF4AADSAwlVAvSlAubRAt0hAtXXAADKAtZpAABiAtpFAtcBAAAGAtgZAtffAAAmAABuAtiDAAA8AtkjAABIAtodAtnnAAGCAAGmAAAwAtzDAtuZAttfAAAmAABuAtwBAAAAAtyjAABIAAD6AADSAt2jAABIAuKDAt5FAAA8AuDZAt8fAAAmAt-BAAAAAuCXAuBdAAAiAAC-AABuAuFBAAAAAuJdAuIpAACOAAD6AAAwAuWBAuNFAAAGAuVXAuSZAuRfAAAmAABeAuUnAAFEAAF4AADSAuadAuZZAAAiAADCAAD0Au3XAuejAABIAuuDAuhFAAA8AutZAumhAuldAAFCAACiAuoBAAAAAusdAurnAAFEAAF4AACiAAAcAu2dAu1ZAuyhAAFCAu0nAAFEAAF4AAAcAACiAvRdAu6jAABIAvGFAu9DAAA8AvFnAvEZAvBhAAE8AvDBAAAGAAB0AAAcAAEuAvQnAvPZAvKhAAE8AvOBAvNDAAAAAADSAACYAAAcAAEuAAAWAwGRAwBZAvahAvXfAAAmAvZpAABiAAC0Av4XAvdfAAAmAvrDAvgBAAAAAvidAAAiAvqnAvlFAAA8AvpjAvopAAD2AAC0AAC-AAFmAv3FAvuBAAAGAvwdAAAiAv2jAv1nAv0pAAD2AAC0AAFmAAByAABeAv8DAv7dAAAiAAG0AwAFAv_dAAAiAAG0AADSAwFhAwEnAAGCAAGyAACCAwkdAwjhAwiZAwLpAAE-AwXFAwOBAAAGAwUXAwRjAABKAwTDAAA8AAByAwWnAAE8AAEuAwhDAweXAwbjAABKAwdBAAAAAAD6AwgnAAE8AAEuAAGuAAAcAABoAACiAxnZAxClAwrhAwqfAADUAAAyAwvDAwupAACOAAHaAw9FAwyjAABIAw0BAAAGAw8RAw7dAw6fAw5pAACOAADEAAAyAADWAAA6AxBXAxApAACOAAGiAAASAxKhAxJfAxIdAxHpAADIAACUAADWAAAyAxmRAxlpAxknAxZDAxQBAAAAAxUXAxTfAAAsAAAyAxWFAAA8AxYjAAD2AADQAxfFAxcBAAAGAxejAAD2AAByAxjXAxifAAAsAAAyAAASAAEwAACUAAA6AAGkA4sZA1ThAzWRAyNTAx2VAxvfAAAmAxxpAABiAxzlAABoAx1bAAAcAAC0Ax4XAACGAx6bAAAcAyCFAx9lAABoAx_fAADwAyBpAADyAAC0AyMBAyFlAABoAyHpAADyAyLDAyKfAADwAAC0AAGuAABwAybXAyQbAAAqAyYVAyTlAADKAyVnAAGCAyXdAAAiAAFmAyafAAAsAAAyAyvVAyedAAAiAyslAyhfAAAmAynFAykpAABiAymbAACCAABuAyrBAyqbAACCAABuAAB8AyunAAGCAAGwAzBFAy2bAyzlAACCAy1pAADMAACUAy6lAy5fAADUAAAyAzAdAy_fAy-nAAE8AAEwAAAyAADWAzVDAzUBAzJbAzGlAACCAzIpAADMAACUAzNlAzMfAADUAAAyAzTdAzSfAzRnAAE8AAEwAAAyAADWAABwAAASA0QXAzflAzaTAACGAzcbAACCAzedAAFCAACiAzhTAACGAz5bAzkpAADMAz4VAztFAzsjAzpBAADiAzrDAAA8AAAQAABsAz3DAz2jAzxBAADCAzzdAABAAz1fAACyAAC8AABsAAGuAAA6A0PdA0OVA0NjAz-pAAE-A0EFA0BBAABkA0DDAAA8AAAQA0MDA0LfA0IBAAEKA0KnAAE8AAFAAAC0AAGuAABsAAA6AACiA0uFA0lbA0UpAADMA0kVA0bTA0YfAAAyA0anAAFaAAEuA0dlAACCA0jjA0gBAADiA0iDAAA8AAAQAABsAAA6A0tdA0opAAE-A0sVA0rnAAE8AAEuAAA6AAAWA1SBA1BTA1AVA0zpAAEiA03bA02nAAFaAAEuA07lA06dAABOAAAWA0_dA0-nAAE8AAEuAAAWAAA6A1RDA1IbA1FlAACCA1HjAADCAABsA1QdA1PfA1MlAADUA1OnAAE8AAEuAABuAAAWAADSAAAaA31RA2OTA1XXAACGA1xVA1afAAAmA1cpAAEiA1kFA1fbAAAcA1jlA1inAAEwAAF4AAC0A1sBA1nbAAAcA1rlA1qnAAEwAAF4AAC0A1wnA1vdAAAiAAB8AAEgA2BFA10DAAA8A12bAAAcA18BA17jA16pAAD6AAHaAABCA2AjA1_fAADwAAGqAABCA2NBA2EbAAAcA2MjA2JDA2IpAAD4AAHaA2LfAADwAABeAABCAABwA3AXA2RbAAAqA2rVA2qnA2VlAAFEA2XfAAAmA2jDA2ijA2bFAAA8A2ddAAAiA2hBA2gpAAD4AAC0AAC8AABCA2pBA2oFA2njAAHSAABCAABeAAESAAF4A27DA2wlA2vnAAFEAAF4A26nA25pA24jA21BAAD4A23fAAAsAAAyAABCAACUAAEwA2_BA2-fAAAsAAAyAAFeA3cFA3NlA3EDAAA8A3IBA3HjAADoAABCA3MVA3LdAAAiAAGQAAFeA3bnA3QDAAA8A3aBA3VVA3UdAAAiAAG0A3ZpA3YjAAD6AABCAACUAAESAAF4A3sBA3rDA3qjA3hlAAByA3lVA3kdAAAiAAG0A3pnA3opAAD4AACUAAEwAABCAADSA30DA3znA3ydA3xVAAAiAABwAAB8AAEgAADSA4rVA4OTA35XAACGA4NnA4MdA39lAAEwA3_fAACaA4FDA4CpAAEiA4EbAADWAAC0A4LBA4IpAAEiA4KbAADWAAC0AAESAAAWAAEuA4UXA4TlA4SnAAFEAAF4AABoA4qnA4pdA4olA4fDA4aFAAA8A4eBA4djAAByAABCAAAaA4nBA4ibAAFmA4mFA4ljAADoAABCAADSAAAQAABoAAAWAAEuAAA6A7kdA61VA5YTA4xbAADWA5FlA40pAACOA42nAAEwA5EhA49FA46XAACGA48RAABoAAEuA5DBA5ARAABoA5CXAACGAAEuAAFAAAF4A5XhA5IpAAEiA5SFA5LDAAA8A5RjA5OXAACGA5QfAACaAAC0AAEIA5WnA5VfAACaAAC0AAGyAACCA6QbA5bXAABAA5_nA5elAAFmA52RA5hhAAGCA5rDA5qjA5lBAAEAA5nfAACyA5pFAAA8AACgAABCA51BA50FA5vfAACyA5zjA5ypAAD6AADIAABCAADSAAESA56DA55fAACyAAAsA5-BA59fAACyAAAsAAAQA6HFA6GRA6FlA6EhAAEEAAF4AAGwAAEuA6PBA6OlA6NRA6MhAAEEAAF4AAEuAAGwAAHkA6ulA6ZXA6UnAAFEA6YhA6XRAADKAAAcAAF4A6pBA6oRA6hjA6eDAAByA6gFAADoAADSA6nhA6kpAABiA6mnAAGCAAFOAABCAAAcA6tFA6sDAAA8AAEUAAGUA60hA6zRA6ynAAGCAAGyAAAcAACCA65bA64fAACyAACqA7jTA7iRA7RhA6-lAABoA7IDA7HjA7CBAAB0A7EFAAA8A7GXAACGAABwAAEIA7QBA7NFA7MjAAEaAAEIA7PXAACGAAGcAAEUA7hlA7gjA7ZBA7WFAADoA7YpAACOAAHaA7fDA7cFAAA8A7eXAACGAABwAAEUAABCAACCAAA6AAGkAAAwBD9NA9MVA7pfAAEGA7rpAAFIA9BZA80hA8fbA8WTA7xdAADWA7znAAFaA8HDA72FAAFQA7-BA75JAAFeA77jAADCA79lAACCAABIA8GjA8BlAACCA8DJAAFSA8FXAAAEAAF2AAD6A8JlAACCA8VFA8QBA8NJAAAGA8PjAAFcAABIA8UJA8TjAAFSAAByAAAAAAGuA8eRA8ZXAAAEA8blAACCA8dnAAGCAAGwAAAIA8hXAAAEA8zTA8mdA8llAABOAAC0A8sFA8rlA8qRAABoAAHEAAC0A8yDA8xlA8wRAABoAAHEAAC0AAA-AABuA82XAAAEA9ATA8_bA8-lA87RAAAcA89nAAEwAAHAAACKAAC2AAHqA9LhA9EXAAAEA9KTA9JlA9IRAABoAAAsAACkAACEAADIBC8TBAxRA-yJA99dA9gjA9XhA9UZAABMA9WbAADYAAAkA9flA9abAACIA9cpAABUA9efAABSAAC2AACKA9ifAABSA9kpAABUA94bA9xFA9oDAACQA9ulA9rhAABoA9tBAAAGAADgA9wBAAAGAAByA9zZAAAcA93lA92hAABoAADIAACkA98hA97lAABoAAC0AAC2A-lnA-AjAAFOA-ahA-DXAAHAA-NbA-GZAAAcA-IpAAFyA-KfAAFUA-MlAABoAACkA-PpAAFyA-RlAABoA-VFA-UfAAFUAAC0A-ZDA-YfAAFUAAC0AAA-A-iZA-dfAAFUA-fpAAFyA-hbAAAcAAC2A-kpAAFyAAE-A-tZA-obAAAcA-shA-rlAABoAAFmAAHcA-xhA-wlAABoAAHGAAE8BAIhA_ZZA--dA-3fAABSA-5lAABoA-7pAABUA-9bAAAcAAC0A_AbAAAcA_UnA_DXAAHAA_FpAAFyA_TjA_MBA_JDAAB0A_LFAAFWAAA-A_SDA_PfAAFUA_RlAABoAAC0AAAAAAHOA_YjA_XlAABoAAFmAAGGA_blAABoBAHjA_yBA_lnA_gFAAFWA_iDAAB0A_kfAAFUAACeA_xdA_oDAAB0A_uFA_rpAABUA_tfAABSAACkA_wfAABSAACeAAHGBAGDA_5fA_2dAABSA_4nAAFUAAHGBAFFBAEbA_9dAACQBADnBAAXAADSBACpAAFyAACkAAHGAAAkAACgAAAAAABIBAaZBALbAAAcBAZlBASnBAPfAAFUBARpAAFyAAC2BAYdBAVfAABSBAXpAABUAAC2AAHcAACKBAwbBArdBAefAABSBAqlBAlFBAiDAACQBAkpAABUAADIBApBBAopAABUAADIAACgAACKBAvnBAupAAFyAAE-AAE8AAAkBBtdBA0fAABSBBQFBA3pAABUBBPhBBOZBBNbBBEjBA9BAABYBA_nAAE8BBBJAABMBBDDAACQAAAABBGDAACQBBIlAACCBBMJBBLBAAAGAAByAABIAAAuAAAmAABiBBsZBBphBBeJBBVjAABMBBXpAABUBBdDBBcBBBbbAADmAAAuAAD6AADsBBoBBBhpAABUBBnDBBmbBBljAADCAABgAAAuAADsAADqBBrpAABUAABiAAAmBC7bBC0nBBxfAAFUBCzZBCWFBB_jBB2BAAFWBB4pAAFyBB-hBB7DAAFMBB9JAAFOAAAAAABiBCRJBCCBAAAGBCMDBCFhAAFMBCLlBCIXAADSBCKpAAFyAABiAACKBCQhBCPlAACCAAByAADgBCVhBCUlAACCAABIAABCBCkJBCZjAAFOBCjDBCghBCdBAAFYBCflAACCAADuBCipAAFyAABiAADsBCyBBCxDBCsjBCphAADCBCrlAAByAACKBCwhBCvlAACCAABIAABCAADsAADqAAAiBC6hBC5ZBC4lAACCAAFKAAAiAAGCAAFGBD4hBDzZBDqdBDBpAABUBDXFBDQjBDFBAABYBDHJAABMBDJnAAE8BDPlBDMbAACCBDOfAABSAAAyAACUBDWlBDTbAACCBDVfAABSAAAyAACUBDpDBDijBDbJAABMBDhlBDebAACCBDgfAABSAAAyAACUBDolBDlbAACCBDnfAABSAAAyAACUAAGiBDybBDtlAACCBDxnBDwpAAFyAACUAAEwAADWBD3fBD2dAABSAAEqAACWBD8nBD7pAAFyAAHmAAGYBF9VBEidBEVhBEKZBEDRAAAiBEJTBEGnAAE8BEIlAABOAAECAAAIBEUbBENTAADWBETRBEQlAAEEBESnAAGCAAECAAAIAAAkBEhnBEglBEZTAAEwBEbbAAFmBEfZBEeRAAAiAAAIAAAkAACKAAF4BF8ZBF7bBFITBE3lBE0XBEpfAAAyBErnAAEwBExDBEuFAAASBEwhAACCAAF4BEzhAACCAAF4BE2RAAAcAAAWBFHhBE6RAAAcBFGXBE9fAAAyBFDDBFAFAAASBFCnAAFaAAECBFFnAAFaAAECAAAWAACKBF6XBF5RBFShBFNfAAAmBFPnAAGCBFRlAACCAAECBFUfAAAmBFoJBFfFBFelBFZDAAAgBFbjAAFqBFdBAAAGAADgAACKBFnDBFmlBFjjAAFqBFlBAAHsAAC-AACKAAHiBF4jBFxFBFsDAAAgBFwBBFvnAAHSAAF4AAAABF3DBF2lBF1BAAByAAC8AACKAAHiAABCAAAIAABQAABWAAAwBIXTBIWRBHZhBGUZBGDbAAAcBGTdBGSfBGHXAAAsBGNFBGKpAADIBGMlAABoAAHKBGPpAADIBGRlAABoAAHKAAHWAABWBGWlAABoBHYbBG1FBGsjBGfBBGcXAACYBGepAAD6AAHKBGrfBGiDAABeBGqnBGlXAABuBGpJBGopAAD2AAHKAAAAAAECAACqBG0JBGzfBGwDAABeBGyBAAAGAAByAACqAABIBHTDBHEBBG5jAAB0BHDnBHCfBG9XAABuBHBJBHAdAAHIAAAwAABIAACqAAECBHOJBHNpBHMnBHJXAAHABHLjAAD2AAHMAAECAAHKBHSXBHRfAABuAACgAABwBHXXBHWfAABuAACeAAACAAAkBILZBHcbAAAcBIKnBIJlBH0DBHhXAAGwBHzpBHkFAAGuBHuBBHnjAAByBHtJBHsdBHrfAAHYAAHWAABWAABCBHyJBHxjAAD2AAG6AABwAAHaBIIfBH3XAAAsBIHFBIABBH7JAAAGBH_jBH-dAADcAABWAABCBIGjBIFJBIEpAAD2AAHaAAAAAADgAAACAAHWAACKAAF4BIVbBIUlBITdBISfBIRnAAFmAAF4AACqAAAwAACKAAAkAAA6AAAeBwqHBVNLBM2NBK3VBIeTAAAeBIgRAAA6BJehBItZBIkbAAAkBImlAACKBIodAAAwBIqfAACqBIsnAAF4AAFmBJdbBIwnAAF4BIylAACKBJIDBI1fAAHWBJHXBI4FAAACBJABBI7jAADgBI9JAAAABI_pAAHaAAD2BJGJBJDjAABCBJFdAABWAADcAAAGAAAsBJcXBJLpAAHaBJbFBJSBBJPJAABwBJRjAAG6AAD2BJajBJVJAABCBJXdAABWBJZfAAHWAAHYAAByAAGuAAGwAAAcBKkZBKjlBJibAAAkBKGFBJpDBJmXAAACBJofAACeAABuBJ5BBJwJBJtXAABwBJvfAACgAABuBJypAAHKBJ0nAAECBJ4XBJ3jAAHMAAD2AAHABKFjBJ8nAAECBJ-fAACqBKEXBKBJAABIBKDdAAAwAAHIAABuAAB0BKQjBKJJAABIBKLfAACqBKPDBKOBAAByAAAGAABeBKeBBKTfAACqBKdDBKWnAAECBKcXBKZJAAAABKbpAAHKAAD2AABuAABeBKiXBKhpAAHKAAD6AACYAABoBK2bBKndAABWBKpfAAHWBK1XBKwFBKvpBKulAAHKAABoAADIBK0pBKzlAAHKAABoAADIAAAsAAAcBMTdBK6ZAAAwBK8bAABWBLwTBK_XAABQBLBRAAAIBLphBLofBLVJBLGjAABCBLOFBLJDAAHiBLLlAACKBLNBAAC8AAByBLUDBLRBAAAABLTnAAF4AAHSAAAgBLfFBLYDAAHiBLalAACKBLejBLdBAAC-AAHsAAFqBLhlAACKBLnDBLmjBLlBAADgAAAGAAFqAAAgAAAmBLvfBLunBLtlAAECAACCAAGCAAAmBMClBLzhAACKBMBRBL2XAAAWBMAfBL7DBL6nAAECAAFaBL_FBL-nAAECAAFaAAASAAAyAAAcBMGXBMFRAAAWAAAcBMSfBMRnBMMDBMLhAAF4AACCBMQFBMPhAAF4AACCAAASAAEwAAAyBMhhBMWnAAF4BMYlAACKBMgTBMfbBMcZAAAkBMeRAAAIAAAiAAFmAAEwBMtZBMkbAAAkBMsTBMnRAAAIBMrlBMqnAAECAAGCAAEEAADWBM1RBMwTAAAIBM0nBMzlAAECAABOAAE8AAAiBToVBN5TBM-hBM7nAAGYBM9pAAHmAAFyBNEZBNBfAACWBNDdAAEqAABSBNOdBNHbAADWBNNlBNKnAAEwBNMpAACUAAFyAACCBN4pBNjFBNSDAAGiBNajBNVlAACUBNZbBNYfAAAyAABSAACCBNiJBNdlAACUBNhbBNgfAAAyAABSAACCAABMBNrjBNmlAACUBNqbBNpfAAAyAABSAACCBN3BBN2JBN1nBNwlAACUBN0bBNzfAAAyAABSAACCAAE8AABMAABYAABUBQFRBPKdBN9bAAFGBOFnBOAhAAGCBOCZAAAiBOElAAFKAACCBPJfBOIZAAAiBOmFBOZJBOMBAADqBOODAADsBOUjBORhAABCBOTlAABIAACCBOYhBOXlAACKAAByAADCBOljBOcDAADsBOghBOfpAABiAAFyBOkBBOjlAADuAACCAAFYAAFOBO-jBOtJBOqhAABCBOslAABIAACCBO9BBO0DBOxhAADgBOzlAAByAACCBO8hBO3lAACKBO7XBO6pAABiAAFyAADSAAFMAAAGBPIBBPHpBPChAABiBPGDBPFJAAAAAAFOAAFMAAFyAAFWAAFUBQEfBPpFBPOZAAAmBPShBPRpAABiAABUBPeJBPVBAADqBPdpBPYDAADsBPabAAAuBPcjAABgAADCAABUBPojBPnpBPiDAADsBPkBAAD6BPmbAAAuAADmAABUAABMBQDpBPshAABiBPuZAAAmBPwbAAAuBP6jBP5DBP4lBP1JAABIBP3BAAByAAAGAACCAACQBQCBBQBnBQAJBP_DAAAAAACQAABMAAE8AABYAABUAABSBSFJBQwhBQfZBQKbAAAkBQQdBQNnAAE8BQPpAAE-AAFyBQefBQTlAACKBQZFBQWBAACgBQYpAADIAABUBQdDBQcpAADIAABUAACQAABSBQvbBQilAACKBQqnBQldAAHcBQpfBQopAAC2AABUAABSBQufBQtpAAC2AAFyAAFUAAAcBRgZBRflBQ0jAABIBRKBBQ3DAAAABRFfBQ6FAACgBQ8bAAAkBREdBQ_nAAHGBRDXBRCpAACkAAFyAADSAACQBRJdBRInAAHGAAFUAABSBRYnBRNdAAHGBRXDBRSFBRRfAACeAABSBRWpBRVfAACkAABSAABUAAB0BReFBRdDBRcfAACeAAFUAAB0AAFWAABoBR8dBR7bBRonBRljAAGGBRnlAAFmAABoBR6XBR5pBRsjAAHOBR0BBRvDAAAABRzfBRylAAC0AABoAAFUBR4DBR3FAAA-AAFWAAB0AAFyAAHAAAAcBSEfBSDlBSCpBSBbAAC0AAAcAABUAABoAABSBS7dBSUnBSNZBSKhAAE8BSMlAAHGAABoBSTbBSQhAAHcBSSlAAFmAABoAAAcBS6jBShhBSaZBSZpAAE-AAFyBSgfBSfpBSebAAC2AAAcAAFyAAFUBS5XBSwbBSvpBSulBSrFBSoDAAA-BSqfAAC0AAFUBStfAAC0AAFUAABoAAFyBS4ZBS3pBS2fBS1lAACkAABoAAFUAAFyAAAcAAHAAAFOBTZjBTYfBTXpBTEbBTBhAAC2BTDlAAC0AABoBTMFBTLZBTIlAACkBTKhAADIAABoAAAcBTWDBTRlBTQBAAByAAAGBTVhBTUBAADgAAAGAABoAACQAABUAABSBTjhBTclAACKBTibBThpBTgfAAC2AABSAABUAACIBTnZBTmbAAAkAADYAABMBVMfBVLpBT2ZBTthAADIBT1XBTwTAACEBTylAACkBT0RAAAsAABoAAAEBUEhBUDXBT6TAAHqBT8bAAC2BT-lAACKBUCRBUBnAAHAAAEwAAAcAAAEBUabBUZXBUITAABuBUWdBURFBUMDAAA-BUOlAAC0BUQRAAHEAABoBUTlAAC0BUVRAAHEAABoBUYlAAC0AABOAAAEBUkTBUdRAAAIBUjXBUilBUhnAAGwAAGCAACCAAAEBVKdBVJnBU2DBU1lBUqFAAGuBUwBBUtJAAAABUvjAAByAAFSBU0JBUzjAABIAAFcAAAGAACCBVIFBVBBBU6jAAD6BVAlBU_JBU-XAAF2AAAEAAFSAACCBVHJBVGjBVFlAABIAACCAADCAAFeAAFQAAFaAADWAAFIAAEGBo_NBfMJBYJZBVSdAAAwBWCVBV_bBVWTAAGkBVYRAAA6BVqhBVblAACCBVdjAABCBVlBBVgDAAEUBVkFBVjXAABwAACGAAA8BVpFBVopAAHaAACOAADoBV-lBV1DBVuBAAEUBVyFBVxXAAGcAACGBV0jAAEIAAEaBV3jAAEIBV9BBV8FBV7XAABwAACGAAA8AAB0AABoBWBfAACqAACyBXgTBWpbBWMlBWHhAACCBWJRAAAcBWLnAAGyAAGCBWiXBWTBBWQFAAGUBWSDAAEUAAA8BWVRAAAcBWdjBWYhAABCBWcpBWbnAAFOAAGCAABiBWhDBWgFAADSAADoAAByBWonBWlhAAF4BWnRAAAcAADKAAFEBXfXBW8nBW1FBWuBAAHkBWwlAAGwBWyRAAEuBW0hAAF4AAEEBW3RAAEuBW5lAAGwBW7hAAF4AAEEBXelBXHRBXEDBXBBAAAQBXDfAAAsAACyBXGfAAAsAACyBXdhBXUDBXLBAAESBXNFAADSBXTfBXQjAABCBXSpAADIAAD6AACyBXWjAABCBXcBBXbfBXaFAACgAAA8AACyAAEAAAGCAAFmAABABYIbBX1lBXkhAACCBX0pBXrFBXonAAGyBXqfAAC0AACaBXzDBXujAAEIBXyXBXxfAAC0AACaAACGAAA8AAEiBYHpBYGnBX5hAAF4BYBFBX8BAAFABYARBX_XAAEuAACGAABoBYFXBYERAAEuAABoAACGAAEwAACOAADWBbjhBZCRBYNVAAA6BYrTBYmXBYRnAAEuBYTdAAAWBYVlAABoBYfDBYYBAAAQBYebBYbFAADSBYdjAABCAADoAAFmBYlFBYiBAAAaBYkjAABCAAByAAA8BYolAABoBYqnAAF4AAFEBZBXBYunAAEuBYwdAAAWBZAlBY_fBY6DBY1BAAESBY5pBY4bAAC0AADWAAEiBY-pBY9bAAC0AADWAAEiAACaAAEwAACGBaqTBZ5XBZeFBZPBBZIDAADSBZKnAAEgBZMdAAB8BZOVAABwAAAiBZRDAADSBZTjAABCBZdlBZaVBZXnAAEwBZZpAACUAAD4BZcdAAG0AAAiAAByBZulBZhnAAF4BZtDBZkBAAESBZqVBZnpAACUBZpjAABCAAD6BZsdAAG0AAAiAAA8BZ4DBZ1BBZyVAAFeBZ0dAAGQAAAiBZ3jAABCAADoAAA8BapbBaQVBaBDBZ-BAAFeBaAfAAAyAAAsBaNlBaEnAAEwBaGpAACUBaIjAABCBaMBBaLfAAAyAAAsAAD4BaPnAAF4AAFEBaSnAAF4BaolBanfBacDBaXBAAESBaZFAABeBabjAABCAAHSBaejAABCBamFBaldBaiBAAC8BakpAAC0AAD4AAAiAAA8AAAmAAFEAAAqBbiXBbJVBa6FBavBAABwBa5bBayjAABCBa2DBa1fAABeAADwBa4pAAHaAAD4AAAcBbIDBbHbBbCBBa_jAABCBbBfAAGqAADwBbEjAABCBbGpAAHaAAD6AAAcAAA8BbhfBbgpBbZFBbSBBbPnAAEgBbRdAAB8AAAiBbYbBbVlAAC0BbXnAAF4AAEwAAAcBbfbBbclAAC0BbenAAF4AAEwAAAcAAEiAAAmAACGBdhRBcoXBcLFBboBAAAaBb6TBbrDAADSBb1bBbudAAAWBbwfAABuBb0lBbznAAEuAAE8AADUBb5lBb4jAABsAADCAACCBb8VAAA6BcKpBcHbBcElBcBdAAAWBcDnAAEuAAE8BcGdAAAWAABOBcJnAAEuAAFaAAEiBcVbBcOdAAAWBcUpBcRVAAA6BcTnAAEuAAE8AAE-BcnpBcYVAAA6BciTBchlBccjAABsBcgBBcfDAAAQAAA8AADiAACCBcmfBclnAAEuAAFaAAAyAADMBdalBdZTBdCbBctdAACiBcvVAAA6BcxjAABsBdBpBc8FBc1DAAGuBc3fAAC0Bc7BBc6nAAFAAAE8AAEKBdABBc_DAAAQAAA8AABkAAE-BdYpBdFVAAA6BdRFBdIDAAGuBdKjAABsBdQBBdPdBdOfAAC8AACyAABAAADCBdTjAABsBdXBBdWDAAAQAAA8AADiAADMAACGBdgTBdfbBdedAACiAAFCAACCAACGBerTBeeXBeLVBd6FBdnDAAASBdpBAABwBd1bBdylBdtdAADWBdvfAAAyBdxnAAEwAAE8Bd0fAAAyAADUBd5lBd4pAACUAADMAACCBeGbBeDlBd-dAADWBeAfAAAyBeCnAAEwAAE8BeFfAAAyAADUBeKlBeJpAACUAADMAACCBeddBeQlBePnAAGwAAGCBecfBeXFBeUBAAB8BeWbAABuAACCBebpBeabAABuAACCAABiAAAmAAAiBeqbBejVBeifAAAyAAAsBeplBeonBendAAFmAAAiAAGCAADKAAAqBfDVBfCXBfBbBe6FBexBAABwBe5lBe4pBe1DAAGuBe3fAAC0AADwAADyAABoBfAlBe_fBe-pAAC0AADyAADwAABoAAAcAACGBfLfBfKpBfJlBfIbAAC0AAAcAABoAABiAAAmBmoTBjlbBgSVBfRZAAGkBf3lBfwhBfVRAAA6BfXpAACUBfZnAAEwBflDBfgFBfdXAAASBfffAAAyAAAsBfkBBfjjAAByAAD2AAAGBfvBBfsXBfrFBfqjAADQAAD2AAA8BfufAAAyAAAsAAAABfyfAAAyBf0dAADWBf2pAACUAADIBgPhBgMDBf_FBf8XAAASBf-pAAGiAACOBgLjBgKBBgDRAAA6BgFdAADWBgHfAAAyBgJpAADEAACOAAAGAABIBgOpAAHaAACOBgRfAAAyAADUBhmlBgzRBgWdAACiBgYhAABoBgaZAAAcBgypBgnFBgeDAAGuBgiXBghnAAEuAAE8BgmjBglBAAD6AAAAAABKBgxBBgsXBgrnAAEuAAE8BgwjBgvDAAByAAA8AABKAAAGAAE-Bg5ZBg2hAACCBg4nAAGyAAGCBhhhBhEXBhBDBg-FAADSBhAdAAG0AAAiBhDdAAG0AAAiBhgfBhTDBhIFAABeBhSBBhRdBhMjAAByBhOnAAFmBhQpAAC0AAD2AAAiAAAGBhfBBhedBhXnAAFmBhdFBhajAAC-BhcpAAC0AAD2AAA8AAAiAAAAAAAmBhlfBhkpAAC0AABiAAAmBieRBiDXBhqdAAAWBiCjBh3FBhunAAEuBhwZAAAcBh2hBhzBAACYBh1DAADSAAAAAAE8BiBDBh6nAAEuBh8ZAAAcBiAhBh_BAAB0AAAGAAE8AAA8AABIBidjBiODBiHdAACiBiJZAAAcBiNhBiMnAAF4AAFEAAFCBicFBiRZAAAcBiZhBiYBBiVdAACiBiXnAAF4AAFEAAAABibdAACiAAFCAAA8AABIBjGhBjFjBiyDBinBBikdAAD0BimZAADCAAAiBixFBiqXAADSBiuZBitnAAF4AAFEBiwfAABeAAAmAAAGBjEFBi7ZBi6BBi3dAAAwBi5pAAD6AACOAAAABjDfBjCBBi_XAABuBjBdAAC-AAAiAAAAAAAmAAA8AABIBjkXBjjpBjUFBjLDAADSBjRZBjQBBjPjAAD6AABIAAAABjTfAABuAAAmBjiBBjfZBjeDBjdjBjadAAAwBjcnAAGmAAGCAABIAAA8BjhfAABuAAAmAAAGAABiAADKBldlBlEXBkdDBjqFAADSBj2hBjtnAAF4BjvdAAG0Bj1jBjyRAABoBj0BAAByAAAGAAGGBkQZBkDVBj6RAAA6Bj8nAAEwBkAjBj_BAAByAAAGBkCpAACUAAD2BkNRBkGdAAAWBkInAAEuBkMjBkLBAAByAAAGAAGGBkPnAAGwAAGCBkcjBkTnAAGwBkbpBkWVAACUBkaRBkZBAAByAAAGAAGCAADMAABGBkphBkgnAAF4BkidAAG0BkoBBknjBkmFAADQAAA8AAGGAAAABk9ZBkuRBktfAAAsAACyBk8BBk7FBkyjAADQBk4VBk1nAAEwBk3dAAAwAAGGBk6nAAGwAAGCAAA8AAAABlDjBlCFBlBBAADQAAAAAAA8AABGBlcdBlHZAAAwBlbRBlKhAABoBlajBlZpBlUDBlPFAAGuBlRVAAA6BlTBAAByAAAGBlYFBlXBAAD6AAAAAAA8AADMAABGAAAqAABABmnjBmcXBl7FBlqhBlnBBlkRAACYBlmpAAD6AACOBlpDAADSAAAABl6ZBlvRBlufAAAsAACyBl1VBlyDAAASBl0fAACqAACyBl5pBl4dAAAwAAEEAABiAACCBmbDBmOhBmDRBmAnAAEuBmCdAAAWAAFmBmNpBmMBBmHdAAGSBmJVAADEBmLnAAF4AAFmAAAGAACOBmaZBmTRBmSfAAAsAACyBmXVBmWfAACqAACyBmZdAAAwAAEEAACCAAA8BmgZBmfdAAAwAABABmmhBmlRBmknAAF4AAFEAAAqAACCAABIBoIVBmrRAAA6BnbhBnCZBmvpAAHaBnBlBmybAACCBm0dAAAwBnAjBm_XBm8BBm5FAAG6Bm7DAAByAAA8Bm-fAACqAACyAABAAAD2AACOBnaXBnFpAAHaBnZjBnQBBnJFAAG6BnPDBnObBnNlAAByAACOAAAcAAA8BnYDBnXbBnWFBnVfAABeAADwAAAGAAAcAAAAAAD2AACGBnzZBnyjBnxXBnwlBnpDBnmFBnjbAAGcBnlpAAGuAADyBnoBAAByAAAGBnvFBnuBBntpAAD6AADyAAAAAAA8AABoAACGAAEcBoHjBoGXBoFpBoElBn_DBn6FAAGuBn-bBn9BAAByAAAGAAAcBoDFBoCBAAD6AAAAAAA8AABoAADyAACGAAEcBo-XBo9pBo8fBodhBoOZAADIBoQnAAF4BoclBoTbAAC0BobdBoYFBoXRAAAWAAAcBoaRAAAWAAAcAADWAAEwBopRBogZAAAsBombBojlAAC0BoldAAAWAABOBoonAAEuAAFaBo7lBosbAAC0Bo6ZBo5jBo0FBoxBAAD6BozDAAGuAAAABo4BBo3DAAByAAA8AAAGAAEcAAAcAABoAACaAAEiAACGBvZVBu-dBtRnBqUTBpFlAAEwBpHbAADWBptZBpspBpLhAAE8BpZDBpOFAAGiBpUJBpRjAAGeBpTBAAG2AADoBpYBBpXjAADEAABIAAAGBplJBpcjAAGeBpkFBpjBBpgRAAAiBpifAACgAACyAAByAAA8BprBBpqFBppjAAD6AABIAAA8AAAAAACOBqThBpwRAAGCBqADBp_XBp0FAAASBp6jBp3BAAGmBp5JAABCAAAGBp-BBp9JAAG4AABIAADoAAAqBqSFBqJjBqIXBqFBAAHSBqHJAABCAAAAAAAqBqRpBqQBBqPXBqOJAAEgAABIAAAqAAByAACOAAA8AACCBryRBqXhAAGCBqZZAAAiBrBbBqclAAFmBquDBqjBBqgJAAEMBqijAAEAAABIBqnFBqmfAABeAADUBqtjBqspBqrJAABgAAAGAACOAADoBrAFBq5BBq0JBqzXAAAYAACGBq4jBq3pAAD6AACOAABIBq_jBq-pBq9JAABgAAAAAACOAAByAAA8BrxfBrcFBrPJBrGBAADqBrOpBrNlBrKDAAGuBrMjAABgAADCAACCAADMBrbjBralBrVBBrUXAAHSAACGBrZDBrYXAAE4AACGAAAAAACCAABGBrojBrnDBrmlBrhBAAByBrlJBrkpAABgAADMAAAGAACCAAA8BrwBBrvlBruDBrtJAAEyAABGAAA8AACCAADiAACyBsmZBr1hAAE8BsLjBsKlBr5bAAFmBsDFBsCXBr9BAAHSBr_DAAE4BsBJAAGeAAAAAACGBsJDBsGJAAGeBsIBAAByAAAGAAA8AABoBsllBsaFBsTDBsQbAAFmBsSXAAE4AACGBsZBBsYJBsXXAAEWAACGAAEcAAB0BskBBsdbAAFmBsjDBsiJBshpAAG8AADyAAEcAAA8AAEaAABoBtQbBsplAAFmBtPhBs-DBs1jBsuBAAEABs0XBsxFAAA-BszJAABCAAAGAACGBs5FBs4XAAA-AACGBs9BBs8JAAEeAABIAADoBtOFBtHjBtGXBtDBAAHSBtFJAABCAAAAAACGBtNBBtMJBtLXAAEgAACGAABIAAByAAA8AABoAAAcBu9lBt2bBtVTAADWBt1pBtyRBtjJBtajAABgBteFBtdfAAC0AAFUBtiDBthBAAEMAAFWAAA8BtpFBtmhAABiBtofAAC0AAFUBtxBBtshAABiBtwDBtvjAAByAAFOAAA8AAAGBt0fAAC0AAFUAAFyBu8fBufZBuepBt7RAAAiBt9hAADIBuRFBuATAACUBuKJBuDBAACgBuJXBuGDAAGuBuIjAAGsAAB0AACGBuQjBuNBAAD6BuPDAAGuAAAAAAEcBuZBBuYDBuVJAAG8BuXjAAByAAFOAAA8BudjBucJAAGsAAAGAAFWAAFyBu7hBusFBunTBukDAAGgBumpAACUAAFyBurRBuqpAABiAAFyAAAcBu6pBuvTAACUBu5XBu0JBuzRAABiAAAcBu4BBu3RAABiAAAcAAAGAACGAAFyAAE0AAA4AAECBvYbBvDTBvCfAAAyAABSBvXXBvWpBvVfBvORBvJhAABiBvLZAAAmBvNlAAC0AABqBvQlAAC0BvUhBvTZAADIAAGMAABoAABSAABUAABQAABWBwpTBwofBwnpBwmXBvfbAABuBwZZBwYdBvjhAADIBv9FBvwBBvnJAACgBvpjAAD6BvvlBvsDAADSBvunAAGwAAFOAABIBvyDAADSBv8JBv1jAAGsBv7lBv4RAAAsBv6nAAGwAAGCAAByAAAABwJJBwAjAAGsBwEBBwDDAAGoAAA8BwIlBwHnAAGwAAFWAADoBwTnBwSBBwRDBwOjAAGmBwQlAAGwAABIAAA8AAAGBwXBBwWRAAAsAAGCAAAGAABWBwhhBwgRBwdlAABoBwfnAAHAAAECAAGIBwlnBwklAAGwAACCAAE0AAAEAAFIAAEGAAAeCHSLB93NB2iVBwvTAAAeBy3bBx8hBxdZBw0RAAGIBw2lAACCBxOFBw5dAABWBw7nAAE0BxNXBxGjBw_BAAHUBxBfAAHWBxDDAAACBxFJAABGAAAQBxIDAAACBxMJBxLBAABwAAByAABsAAAOBxWjBxRJAABGBxVDBxUBAADCAAAGAAAKBxcBBxbDBxaJAAAAAABsAAAKAAB4BxfdAABWBx7XBx4FBxznBxkDAAACBxwBBxnJAABwBxpjAAHSBxvpBxsRAABiBxufAAA4AACoAAD2BxyfAAA4AACoBx3pBx2fAAHWAACoAAEkBx6fAAHWAACoAAEsByyXByhFByADAAACByQJByDBAABwByFfAAHWByPZByMlByJjAABIByLRAAGIAAB0ByORAAGIAABoAACoBySfAAHWBygjByblByWBAAHMByaZByZRAAGIAAAQAACoByfZByeRAAGIAABoAACoAABCByjfAAHWByxZByulByrjByoJAABIByqnAAECAAF8BytpAAHKAADaBywRAAGIAABoAACoBy2nBy1lAAECAAGEAAF6B1nZB0mhBzlRBy8dAAAiBy-nAAGCBzAfAAAmBzklBzTDBzEpAABiBzSXBzHFAAACBzNBBzKJAAAABzMjAAByAAD2BzRJBzQjAABIAAD6AAAGAABuBzjFBzeBBzdXBzYjAACMBzapAABiBzcJAABwAAD2AABuBzijBzhJAABIAAHIAAEAAABeAAFmB0LdBz8FBz7XBzyBBzrjAABkBztJAABwBzvDAAACBzxlAABqAABsBz0DAAACBz2lAABqBz6JBz5jAABMAAByAAAQAAAOBz-lAABqB0KDB0FjB0CJAABMB0EBAABcAAAGB0JBB0IJAAAAAABsAAB4AAAKB0lXB0gFB0fpB0QlAAHKB0enB0TDAAACB0ZBB0WJAABwB0YjAAD6AABsB0dJB0cfAADIAAFwAAAQAAFmAAFuB0kpB0jfAADIAAFwAAFuAAAOB1iXB1LFB0qDAAACB04BB0tJAABwB03jB0wlAAHMB02RB0zfAAAmB01pAAD6AAC0AABoAABCB1ElB0_RB08fAAAmB0-nAAECAAF8B1DJB1CjAABIAAB0AAAQB1KRB1HfAAAmB1JdAAAiAAFsAABoB1ZlB1WRB1PfAAAmB1TjB1SnAAECAAF8B1VpAAHKAADaB1YpAAHKAADaB1hRB1cfAAAmB1gDB1fdAAAiAAFsAABeAABoB1mlB1lnAAECAAF6AAGEB2hXB2KFB2BlB1sDAAACB10BB1vJAABwB1xjAAHMB1zpAAHKAAD2B1-hB19RB14nAAECB16dAAHCB18pAABiAAEkAAAcB2ApAAHKAADaB2JhB2IRB2FnAAGCB2HpAABiAAB6AAAcAACCB2alB2NpAAHKB2ZhB2YRB2RnAAECB2VJB2UdAAHCAAEkB2XdAAHCAAEkAAAcAADaB2ghB2fRB2epAABiAAB6AAAcAACCAAGAB7URB5XhB3sZB2tdB2oTAAGMB2qlAABqB2snAAE8AAEwB21bB2wnAAE0B2yTAAAcB20lAACCAAEwB3rTB24lAABoB3qnB27fAAHgB3VDB3IjB2_BAAB0B3BJAAEcB3HFB3EXAAA2B3GpAAFiAAC0AAAGB3OFB3LXAAA2B3NpAAFiAAC0B3UJB3RBAAAAB3TXAAHAAAD-AAFoB3pFB3gjB3ZJAAEcB3fBB3cXAACYB3epAAD6AAC0AAHIB3oBB3nJB3kXAAHAB3mpAAFAAAC0AAFoAAByAABeAAFmAADWB4sdB3vbAABWB4XTB3ylAABoB4KFB31XAABQB3_JB3-fB35BAAC8B37jAAEcB39DAAHiAAByAACoB4JpB4EDB4DfAAHiAACoB4IBB4HjAAD6AAEIAAEUAAB6B4WDB4RJB4OjAAEcB4QBAAAAAAHeB4VBB4UjAAB0AAEIAAAGAAF-B4rXB4alAAHCB4eFB4dnAAHAAAEwB4qpB4pfB4kJB4jnAAHAAAEwB4oBB4nnAAHAAAEwAAAGAAAyAAB6AACAB5KTB4vlAABoB41bB40XB4zfAABuAACoAAEsB5JpB48FB47nB46XAAHAAAEsAAFmB5IDB5DJB5AjAAEcB5CBAAAAAAHeB5HBB5GjAAB0AAEIAAAGAAF-AAB6B5WXB5NnAAHAB5VbB5UpB5TfB5SlAAC0AAEwAACoAAEkAADWAAEsB6LZB5-TB5bdAAGMB5jnB5elAAECB5gbAAAcB5ifAAHgAAFsB5lbAAAcB59lB5sjB5rXB5qfAAAsAAF8AAF6B52BB51JB5wDAAAAB50XB5zfAAAsAAF8AAF6AABCB58FB57DB56XAADSAAF6AAEAAAB2AAFmB6GlB6BnAAECB6FXB6EfAAAsAAF8AAF6B6KXB6JfAAAsAAGKAAGEB67dB6ObAABWB66lB61XB6iFB6TDAAA0B6dJB6WBAAB8B6YTAABQB6cfB6bjAABIAADCAAAyB6hjB6gBAABmAAEUAABCB60fB6rjB6mJAABIB6qDB6pBAAByAAAGAAF-B6zBB6uTAABQB6yDB6xJAAAAAABCAAF-AAB2AACoB65TB64nAAECAAF6AACAAACCB7TpB7SnB6_lAAECB7RbB7OFB7NXB7EDAAA2B7KBB7HJAAFAB7JfAAA4AACoB7MfAAA4AACoAAEsB7QfAAA4AACoAACCAAE8AADaB92XB8pdB8SFB7ZDAAA0B71JB7cBAAB8B7qhB7jZB7glAABqB7ijAABMAAByB7pfB7mbAABWB7oTAABQAAAcAAAmB7sTAABQB70lB7vbAABWB7zfB7yjAABIAAB0AAAyAABoB8DhB78ZB75lAABqB77pAAE-AAHuB8CfB7_bAABWB8BTAABQAAAcAAAmB8RpB8GTAABQB8QlB8JbAABWB8PBB8OfB8NjAABmAABCAAAyAAAQAABoAABiB8UTAABQB8chB8ZZB8YpAAE-AAHuB8bbAABWAAAcB8olB8nfB8mpB8hbAABWB8lDB8knAAECAAGCAAAKAABiAACuAABoB91ZB9ohB8zbB8unAAE0B8ypB8xfAADIAACuAAHuB9nTB9MDB83FAADSB9HJB9ClB87nAAECB89BAAAAB9BpB9AfAADIAACuAAHuB9GpB9FfAADIAACuAAHuB9LpB9KfAADIAACuAAHuB9ilB9XJB9QnAAECB9SjAABIB9WpB9VfAADIAACuAAHuB9hBB9gFB9bjAADQB9fpB9efAADIAACuAABgAACsAAEMB9mfB9lpAADIAAHuAACuAADWB90pB9tlB9snAAECAAGCB9zTB9ybB9xfAABuAACuAAEEAABoAABiAAAiAAAMCFJVCDMdCBznB_QhB99ZAAE8B9_RAAGCB-nTB-CbAADWB-ElAAEwB-WFB-VXB-IDAAASB-OBB-LjAAHSB-NJAACSAAEIB-UJB-TpB-SjAADGAAByAAB6AAEUAAAOB-mDB-fBB-epB-bjAADEB-dJAAAAAAEIAAB6B-lJB-kpB-jjAADGAAHeAAB6AAAGAAF-B_PbB-8FB-7XB-sDAAA-B-0JB-vjAAGGB-xlAAFmB-zBAABEAAByB-6BB-3jAAHSB-5lAAFmAABsAAAQAAAOB_GJB-_jAAGGB_FDB_CBAAAAB_ElAAFmAAB4AAAKB_OBB_NDB_KjAAEAB_MlAAFmAABsAAAKAAAGAAAcCAETB_TbAADWB_VlAAEwCADZB_wDB_dFB_aXAAASB_cpAAGiAADaB_nBB_mpB_hjAADEB_jRAAAiB_lJAAAAAABCAADaB_pRAAAiB_vjB_uJB_tpAADGAADaAAAGAAB2CACFB_zRAAAiCABpB_6jB_3BAAD6B_5JAADGAAESCAABB__JB_-XAACSAAAOAABCAAByAADaAAF0AACCCBGlCAHbAAFmCAnZCAKRAAAiCAaFCAZXCAODAAE4CAUjCARBAAHSCATJAABIAAAQCAYJCAXBAAF2AAB0AABCAAAOCAmDCAhBCAeJAAAACAgjAAByAABCCAljCAkJAABIAAAGAAB2AAAKCBFXCA4FCAxjCAsBAAHSCAuDAAE4CAwJAABIAAEUCA3JCA0DAAE4CA2BAAF2AADCAABCCBEDCA_jCA8BAAByCA-JAABIAAAGCBDBCBCJAAAAAABCAAB2AAF-AAGACByRCBJZAAAiCBxbCBejCBVDCBOBAAEACBQJAAGGCBUFCBTfAABeAACoAAAGCBdFCBcpCBZJAAGGCBbBAAD6AAESAADaAAF0CBqFCBpJCBkDCBjXAAA-AAGECBoBCBnXAABEAAGEAAByAABCCBwBCBvDCBuJAAAAAABCAAF0AAB2AACCAABoCDLhCB6ZCB3RAAAiCB5pAAE-AAFyCCwbCB9TAADWCCrXCCWFCCVpCCCDAAA-CCMjCCFBAAD6CCLfCCIJAAHOCCKRAABiAAAQAACoCCUfCCPlAAC0CCTJCCSBAABEAAByAAFOAACoAAFyCCqpCCpfCCaRAABiCCijCCdJAAHOCChBCCgDAAHQAAAKAAAGCCoBCCnJCCmDAAAAAAAKAAFOAAFWAACoAAFyCCvRCCupAABiAAFyAAAOCDKlCC1TCC0pAACUAAFyCDJXCC8FCC7RCC6pAABiAAFyAAAcCDIDCDDBCDAJAAAACDCjAAByAAFOCDHJCDGjAABIAAFWAAAGAAF-AAGAAAGyAAF4CFIZCDlhCDSRCDRfAAAmAABSCDcTCDbXCDafCDXbAAAyCDZpAADIAABUAABSAAAOCDkbCDjXCDifCDhpAADIAABUAABSAAAOAACiCFHnCEYTCEPXCDqlAAEwCEOfCD9DCDuFAAASCD8pCDxbAAAyCD3jCD0BAADECD2JAADGAAAGCD7JCD6BAAAAAAB2AABCAABUCD_bAAAyCENFCEGBCEDjAAHSCEFJAACSAABCCEMjCELJCEKpAADGAABUAADmAAByAACQAABSCEXpCESlAACUCEWbCEVRAAAcAAAOAAGOAABUCEcRCEbfAAAmAABSCFGXCFFbCEwFCEvlCEupCEjDAAE4CEpBCEmjAAD6CEoJAAF2AABCCEtJCEsfAAC0AABSAAAQAABUAABoCFEDCE7BCE6pCE5lCE2JAAAACE4fAAC0AABSAABoAABUCFDjCFCpCFBJCFAlAABIAABoAAAGAABUAAB2AAAKAACiAAAOAAF4AAAwCHRRCGIhCFRZCFQfCFPpAADIAAFIAAEGCGHfCGGXCGFpCF6bCFXTAABuCFrFCFaDAABeCFkBCFdjAACYCFfnAAHACFjJCFidAABEAAAwAAFOCFqJCFnlAAC0CFpnAAHAAAEwAAFeCFtnAAHACFxJCFwlAAC0AAEwCF5BCF4jCF3DCF2dAACcAAAwAAFQAAFOAAAGCGETCF9lAABoCGBjCGAnAAHAAAGyCGDnAAHAAAGyAAGkAAFIAAAEAACoCHQpCHPfCHOXCG3bCGgFCGPDAABeCGRlAAC0CGTZAAAsCGfdCGaJCGXjAAHOCGZBAABEAAByCGeBCGdjAAD6AABCAAESAAAwCGiTAABuCGklAAC0CG2DCG1nCGoZAAAsCG0dCGvjCGsBAAEACGuJAAGGAAAGCGzBCGyJAAAAAABCAAB2AAAwAAEwAAFQCG5ZAAAsCHNnCHMlCHJFCG-DAAE4CHEBCHBjAAD6CHDJAAF2AABCCHIJCHHTAAGwAAGkAAEUCHLTAAGwAAGkAACCAAF4AAAEAAEGAADaAAA6CMOVCKhhCKKZCH3RCHYdAAAiCH0bCHbTAAAcCHzXCHefAAAmCHyNCHtFCHoBCHjjAACMCHlJAABwCHnlAACCAABICHqlAACCCHspAABiAACOCHvlAACCCHxpAABiAACOAABSAACGCH2fAAAmAACyCKJTCI4bCH7lAACCCIZDCIYXCH_FAAASCILBCICjAADCCIKJCIFNAAFeCIHfAAAyCIJnAAFaAAECAABICIXpCIOfAAAyCIQdAADWCIWNCIVJCIUjAAFSAADoAAAGAABSAACOAAAOCI3FCIcnAAFaCI2NCIrjCIgfAAAyCIqXCIjJAAFSCIpBCImdAABkCIopAAD6AACOAAAAAAAOCI1pCI0XCIvfAAAyCIzBCIyJAABwAABIAAByAAAOAACOAAECAAA8CI-dCI7lAABOCI9pAAE-AACOCKIXCKHNCJiDCJDFAAASCJVlCJGnAAEwCJIpAACUCJQJCJLBAAFeCJPfCJOjAAGaAAD6AACyCJUjCJTBAAByAAAGAAD2CJdjCJcfCJZJAAGaCJbpAADIAACOAACyCJhJCJgBAAFeAADoAABICJ0lCJlnAAEwCJtBCJsFCJpjAADQCJrJAABwAAGGAAA8CJzjCJyfCJxJAAGaAAAAAACyAAEACJ-jCJ9fCJ8FCJ5BAAEOCJ7JAAGaAAAAAAA8AACyCKGpCKFBCKEJCKDFAABwAAA8AABIAAByAACOAABWAAAOAAAICKgbCKTTCKOdAADWCKSpCKRfAAAyAACoAAEkCKfRCKeXCKXnAAGCCKZpAABiCKddCKclAAEEAACOAAEkAACGAAAIAAAkCLtZCLmXCK3TCK2lCKnnAAEwCK1fCKqbAAAyCKwDCKtFAAASCKvpAACUAADaCK0dCKzpAACUAADaAAHcAAF8AACKCLlRCK6fAAAmCLkbCLfNCLelCLPFCLADAAAgCLGJCLDBAABwCLFjAAEoAADgCLOjCLNBCLKdAAAiCLMnAAHSAAF8AAAAAABCCLXjCLSJAAEoCLWBCLVDAAByAAA8AAAGCLdBCLcJCLbDAAEmAAA8AABCAAB2AACKCLjnCLidAAAiAABSAAFUAACyAAAICLsTCLrnCLqlAAEwAACKAAF6AACGCMNbCMEdCLxTAADWCMDXCMClCMBfCL-FCL3DAAA-CL7BCL6pAAC0AADaCL9pAAC0AADaCMApAAC0AADaAACoAACKAACGCMMXCMLpCMKfCMJlAAC0AACKAACoAADaAAEsAAAkCP0TCPnNCOuRCN1hCMgZCMVlAABoCMXbAAAcCMbdCMapAAE-AACOCMfXCMefAAAsAACyAABACMilAABoCN0bCNNXCM2DCMrjCMoBAAB0CMqfAABuAACoCMtFAADSCM1JCM0BCMxdAADmCMzfAABuAACoAADoAABICNMFCNBjCM6BAACYCNAJCM9dAAB-CM_nAAFOAAHGAAAACNLpCNKJCNJBCNGnAAFACNIdAAB8AAHGAAByAABIAACOAAA8CNzdCNijCNZDCNSBAAB0CNUJAADYCNYFCNXfAABeAACoAAAGCNhFCNcJAADYCNgBCNffAACmAACoAAAAAAA8CNsFCNrJCNqfCNnBAAC8CNpDAABeAAByAACoAABICNyBCNxDCNwJAADmAABIAAA8AADoAAEsAAAkCOfZCOelCN5bAAAcCN9XCN8fAAAsAACyCOddCOcfCOPjCOIFCODBAADcCOFDAAC4COHJAADeAAAACOKJAADeCOOBCONDAAByAAA8AAAGCOXBCOWJCOTFAAC8COVDAADkAAA8AABCCObFCOaDAAC4AADgAAB2AACyAABAAACKCOtlCOsbCOrfCOodCOlXAABuCOnpAAC0AADaCOqpAAC0AADaAACoAAAkAACKCPmXCPlfCPkpCOzbAABuCPjdCPQFCO_BCO4JAAB8CO6jAAD6CO-hCO9ZAADIAAAkAABCCPLlCPCDAADSCPKZCPFhAADICPJJCPIjAADOAADgAAAAAAAkCPPhCPOZAADIAAAkAACKCPUhCPTZAADIAAAkCPilCPbjCPaDCPZnAAGwAAGCAAA8CPhBCPgDCPfJAAGQAABCAAA8AAB2AACKAAFGAAHuAACuAAAMCPzRCPyfCPxpCPwXCPtbAABuCPvZAAAsAAAkAAAEAAFIAAEGAAA6CQuRCQtNCQghCP_ZCP-XCP9pCP8fAAAsAACaAAEiAACGCQfXCQefCQdpCQcbCQXFCQWdCQNBCQIjAACYCQKJAAB8CQMlAAC0AABICQPDAAA-CQRlAAC0CQVJCQUjAAB-AAByAAAAAAEqCQZlAAC0CQbnAAHAAAEwAAAkAAEiAACWAACGCQspCQrXCQqfCQplCQmbAAC0CQoZAAAsAAAkAACKAACaAACGAADaAAAeAAAI"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1285
