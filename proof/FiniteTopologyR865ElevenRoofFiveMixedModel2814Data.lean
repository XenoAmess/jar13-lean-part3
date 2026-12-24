module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2814

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1984, 1984, 448, 1632, 1952, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 72, 129, 130, 132, 144, 257, 258, 260, 272, 513, 514, 552, 560, 1025, 1026, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 528, 544, 1040, 1056], [129], [257], [130], [513], [132], [514], [68]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨49356, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49305, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨816, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨50074, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1360, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨51722, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨543242, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2448, ⟨[(0,7), (4,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨13056, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨1632, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨13904, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨12291, ⟨[(0,6), (1,6), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨14992, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [129]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59904, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551424, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨544912, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2501, ⟨[(0,6), (2,6), (2,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨24586, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨1619, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37061, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198224, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨196656, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨37792, ⟨[(1,7), (4,7), (0,8), (1,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37008, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3264, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨550592, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197376, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨39168, ⟨[(0,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692272, ⟨[(0,7), (1,7), (0,9), (4,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨771, ⟨[(0,6), (1,6), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨788170, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20489, ⟨[(0,6), (3,6), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨413744, ⟨[(0,7), (1,7), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨12336, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨786636, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨296393, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787913, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20538, ⟨[(1,6), (3,6), (0,7), (1,7), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨626688, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨50633, ⟨[(3,5), (4,5), (0,6), (3,6), (2,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(0,6), (2,6), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨393226, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨59072, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675888, ⟨[(3,5), (4,5), (0,7), (1,7), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨353024, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨327689, ⟨[(0,6), (3,6), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨393273, ⟨[(0,6), (3,6), (0,7), (1,7), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨297482, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨303114, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨789002, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨56400, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24633, ⟨[(0,6), (3,6), (0,7), (1,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨552032, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨60512, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679936, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨352304, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨299017, ⟨[(3,5), (4,5), (0,6), (3,6), (0,9), (4,9)], [65]⟩⟩,
  .edge ⟨788745, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614448, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨303881, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (1,8), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨57504, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨60469, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨56325, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨60422, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨56374, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54720, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨414464, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨917664, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434176, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨21258, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨327738, ⟨[(1,6), (3,6), (0,7), (1,7), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨3238, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20572, ⟨[(2,6), (3,6), (0,7), (2,7), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨44038, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44128, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21772, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨2720, ⟨[(1,7), (4,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨43520, ⟨[(1,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13574, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196709, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨295116, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨297580, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426144, ⟨[(3,5), (4,5), (1,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428544, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12374, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨362149, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363525, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨360645, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363109, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360611, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363011, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨801034, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655520, ⟨[(1,7), (4,7), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨798874, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (4,7), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657920, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51820, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50860, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198149, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨52236, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨788828, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49322, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789516, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589987, ⟨[(0,6), (1,6), (1,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787868, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592387, ⟨[(0,6), (1,6), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37027, ⟨[(0,6), (1,6), (1,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39427, ⟨[(0,6), (1,6), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614403, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨42688, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57542, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41158, ⟨[(1,6), (2,6), (2,7), (4,7), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352259, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨50890, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675843, ⟨[(3,5), (4,5), (0,6), (1,6), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨54979, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨235200, ⟨[(2,7), (4,7), (1,8), (2,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233670, ⟨[(1,6), (2,6), (2,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236032, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3221, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786585, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨592128, ⟨[(0,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52330, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨56419, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13829, ⟨[(0,6), (2,6), (1,8), (2,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨657667, ⟨[(0,6), (1,6), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨51465, ⟨[(3,5), (4,5), (0,6), (3,6), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨800412, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (1,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1379, ⟨[(0,6), (1,6), (1,7), (2,7), (0,8), (2,8)], [65]⟩⟩,
  .edge ⟨693600, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨21866, ⟨[(1,6), (3,6), (1,7), (2,7), (0,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨199312, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨692227, ⟨[(0,6), (1,6), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨693510, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (4,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨671852, ⟨[(3,5), (4,5), (2,6), (3,6), (1,7), (2,7), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨696320, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217196, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨2707, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨632070, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨632160, ⟨[(1,7), (2,7), (0,8), (2,8), (1,9), (4,9), (0,10), (4,10)], [130]⟩⟩,
  .edge ⟨631552, ⟨[(0,8), (1,8), (1,9), (4,9), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨26124, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨24684, ⟨[(2,6), (3,6), (1,7), (2,7), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨21356, ⟨[(2,6), (3,6), (1,7), (2,7), (0,8), (1,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25353, ⟨[(0,6), (3,6), (0,8), (1,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨15510, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨869, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (1,8)], [65]⟩⟩,
  .edge ⟨549062, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨692992, ⟨[(0,8), (1,8), (0,9), (4,9), (1,10), (4,10)], [257]⟩⟩,
  .edge ⟨551942, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨550294, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14752, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨592976, ⟨[(0,7), (2,7), (2,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12389, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨13664, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨592432, ⟨[(0,7), (1,7), (1,8), (4,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589968, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14790, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨1589, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨800202, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (2,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51769, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨360592, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨363056, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨630832, ⟨[(0,7), (1,7), (1,9), (4,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨547072, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22988, ⟨[(2,6), (3,6), (2,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨303161, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (1,7), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨199110, ⟨[(1,6), (2,6), (2,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197894, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨426182, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2758, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨43312, ⟨[(0,7), (1,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428336, ⟨[(3,5), (4,5), (0,7), (1,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657712, ⟨[(0,7), (1,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362752, ⟨[(3,5), (4,5), (0,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨427712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786602, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨52313, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240720, ⟨[(0,7), (2,7), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨240645, ⟨[(0,6), (2,6), (2,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361376, ⟨[(3,5), (4,5), (1,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405513, ⟨[(0,6), (3,6), (0,9), (1,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨39941, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨40016, ⟨[(0,7), (2,7), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨854, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨352357, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨543756, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549024, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426896, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15525, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨199845, ⟨[(0,6), (2,6), (1,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨547845, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393324, ⟨[(2,6), (3,6), (1,7), (2,7), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨413797, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨920672, ⟨[(3,5), (4,5), (1,7), (2,7), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨58256, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨675941, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨658528, ⟨[(1,7), (2,7), (2,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨236640, ⟨[(1,7), (2,7), (2,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨852165, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨853440, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55856, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨221193, ⟨[(0,6), (3,6), (1,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨55894, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197984, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨630885, ⟨[(0,6), (2,6), (1,7), (2,7), (1,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨237765, ⟨[(0,6), (2,6), (2,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨239040, ⟨[(2,7), (4,7), (0,8), (2,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨415312, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨22106, ⟨[(1,6), (3,6), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨27049, ⟨[(0,6), (3,6), (1,7), (4,7), (0,8), (4,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨354720, ⟨[(1,7), (4,7), (0,8), (4,8), (1,9), (3,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨199072, ⟨[(1,7), (4,7), (0,8), (4,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨413782, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨416160, ⟨[(1,7), (4,7), (0,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨789610, ⟨[(3,5), (4,5), (1,6), (3,6), (1,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨54694, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨551254, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199365, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨1334, ⟨[(1,6), (2,6), (0,7), (1,7), (0,8), (2,8)], [66]⟩⟩,
  .edge ⟨51548, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428374, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨671754, ⟨[(3,5), (4,5), (1,6), (3,6), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨50588, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (4,7), (0,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨429062, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨919232, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394764, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨416400, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (3,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨23708, ⟨[(2,6), (3,6), (0,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨673292, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,10), (4,10)], [68]⟩⟩,
  .edge ⟨677456, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [129]⟩⟩,
  .edge ⟨22076, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (2,8), (0,9), (3,9)], [68]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨353797, ⟨[(0,6), (2,6), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨353872, ⟨[(0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨22954, ⟨[(1,6), (3,6), (1,7), (4,7), (0,8), (4,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨51514, ⟨[(3,5), (4,5), (1,6), (3,6), (0,7), (1,7), (0,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨801372, ⟨[(3,5), (4,5), (2,6), (3,6), (0,7), (2,7), (1,8), (4,8), (0,9), (1,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2467, ⟨[(0,6), (1,6), (1,7), (4,7), (0,8), (4,8)], [65]⟩⟩,
  .edge ⟨657765, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361894, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (0,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨50089, ⟨[(3,5), (4,5), (0,6), (3,6), (1,7), (4,7), (0,8), (1,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196694, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨692325, ⟨[(0,6), (2,6), (1,7), (2,7), (0,9), (4,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨43365, ⟨[(0,6), (2,6), (1,7), (2,7), (0,8), (4,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨57491, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨426131, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340076, ⟨[(2,6), (3,6), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨328972, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨239872, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨677381, ⟨[(3,5), (4,5), (0,6), (2,6), (1,8), (2,8), (0,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨26201, ⟨[(0,6), (3,6), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨789593, ⟨[(3,5), (4,5), (0,6), (3,6), (0,7), (2,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657088, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657045, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨59651, ⟨[(3,5), (4,5), (0,6), (1,6), (0,8), (4,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218636, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656272, ⟨[(0,7), (4,7), (0,8), (1,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨237712, ⟨[(0,7), (4,7), (1,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41872, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨549776, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42645, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39472, ⟨[(0,7), (1,7), (1,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54949, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (1,8), (2,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨602272, ⟨[(1,7), (4,7), (0,9), (1,9), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341516, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨427414, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (0,8), (2,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55909, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨233632, ⟨[(1,7), (4,7), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨15045, ⟨[(0,6), (2,6), (2,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [65]⟩⟩,
  .edge ⟨614486, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,9), (3,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨252934, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199830, ⟨[(1,6), (2,6), (0,7), (4,7), (2,8), (4,8), (0,10), (1,10)], [66]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨616016, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (2,8), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨363094, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590752, ⟨[(1,7), (4,7), (0,8), (1,8), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BlCbAiJfAMcLAAFPAACkAGPXAAITAACsABmjAALnAAEeAA3JAAOlAACYAAeNAARVAACmAAXBAAUFAABkAAWDAAAAAAAaAAZRAAFmAAdFAAcDAAACAABEAABcAAghAAA0AAiRAAFmAAuBAAtVAAmZAABMAAsdAApFAACKAArHAAB2AABOAABWAAGgAA2HAA1DAA0FAAzVAACiAAGgAAGeAABEAABqAA5lAACYABlhABOVAA9NAACmABFFABABAAF2ABCDAACiABERAAIAAABEABNBABIZAAAqABMdABLHAAGkAABOAAAkAABkABcBABRZAAAqABTDAAAuABbFABWNAACwABaHABZRAAIAAAAMAABGAAAaABeRAAIAABkNABjFABiDAAACAABEAABcAAAMAAFIAD8VAChRABqNAACmAB8FABtDAACiABvBAABcAB7hABynAAECAB0ZAABAAB6dAB3lAAFsAB5HAADWAABeAAD0AAAuAB-JAAFmACShACBZAABAACLdACKBACFDAAIMACHHAAEMACJlAAFsAABeAABkACRHACOlAAFsACQnAAECAAAkAACgACgBACVZAABAACZdACYDAAIMAAHyACfnACelACdHAACCAACgAABWAAAkAABkADRDAC6dAClFAACOACnNAAB6ACxJACwhACrHAAAoACtnAACEACvlAAB-AABOAAA-AC5BAC4hAC1HAAAoAC3nAADoAAIQAAA-AABkADEZAC9JAABMAC_FAACiADDnADChAABYAAA-AAIQADQlADHHAABwADLJADKBAAAAAABIADNFAACiADPNAACmAACgAACUAD7BADmJADfdADWNAAB6ADYHAAB2ADehADbZAABMADdlAAB-AABeAAA-ADhZAABMADllADkHAAFcAACaAACUADoNAACmAD6FADrZAAF8ADzdADuHAADWADyhADxlAAC-AABeAAA-AD5nAD4lAD3HAADcAACaAACUAAAkAAGAAABEAE8RAD_JAAFmAEdnAEChAAECAEWBAEFZAABAAEVNAEIFAAH2AEQHAEPDAEMdAAAoAEOlAABwAABWAAAaAEUDAETdAAIMAAIOAAAaAAAyAEcDAEbFAEaNAAACAAAyAADUAAAuAE7NAEuFAEhBAAH2AEjDAAACAEthAEmZAABAAEsdAEpHAAEsAErlAAFsAABeAAAkAAAuAE6BAE1HAEydAAEMAE0ZAABAAAAkAE5DAE4dAAIMAAHaAAAaAAIKAAIIAFkJAFRDAFABAAAAAFQhAFDnAAFWAFLHAFGlAABwAFKNAFJFAAACAABcAAHSAFPFAFONAAACAAIIAABcAAA-AFjhAFUnAAFWAFeHAFdBAFYlAABqAFcNAFbFAABkAAAaAAHSAABEAFilAFhdAAB-AAHMAABeAAA-AGONAF3FAFoDAAACAF2BAF1hAFsZAAFCAFydAFvHAAEsAFxlAAGCAABeAF0nAAGqAAAkAAA-AABEAGNBAGCHAGBDAF8ZAAAcAF-dAAAoAGAlAABwAACUAAAaAGMhAGLnAGKDAGHZAAAcAGJdAADoAACoAAAaAAIQAAA-AABcAAAMAJbJAHAjAGTZAABMAGVhAAA0AGXlAACYAGZnAAEeAG_RAGsBAGdTAAAIAGfDAAAAAGrHAGmFAGjNAABkAGlVAABcAAA6AGqNAGpVAAAMAAAaAAFkAAByAG-HAG1NAGwTAAAIAG0DAGzdAAAoAABWAADiAG9FAG4TAAAIAG8DAG7VAAHGAAA6AADiAAGeAABqAAECAIUDAHDBAAAAAHbRAHGTAAAIAHSVAHJZAABMAHNhAHMnAAFWAADOAHPFAAHGAHRNAAAMAAHEAHanAHVhAAFWAHZFAHYNAAACAAA6AADUAADOAH5hAHenAAFWAHkHAHhdAAAoAHjZAABMAAFYAHwFAHnNAAACAHvVAHqZAABMAHudAHtTAAAaAADOAABIAAA6AH4VAHzZAABMAH3dAH2lAAB-AACCAABIAABcAINFAH8NAAACAIMnAIFHAIAdAAAoAIETAIDVAAAaAAA6AAA-AIHZAABMAILTAIKVAAAaAAA6AAA-AAECAITVAISTAIRNAAAWAAAmAAA-AABcAJETAIXRAAAIAI_BAIsHAIbZAABMAIddAAB2AIhhAIgnAAFWAAFYAInNAIkFAABkAImVAAAWAAFgAIrVAIqFAAFMAAFeAAA6AIyFAIvNAABkAIxVAAFMAAA6AI6hAI1nAAFWAI5dAI4lAAB-AABeAAHMAI-VAI9NAAAWAAFeAAFgAJDhAJCnAAFWAAEKAAAuAJanAJHhAAFWAJZBAJSFAJLZAABMAJRRAJONAABkAJQVAABcAAA6AAA-AJYVAJXRAJWNAAAMAAFkAAA-AAAaAAAuAADOAK9nAJejAAEeAK8RAKFTAJyBAJjDAABEAJlhAAEoAJtFAJoZAAAUAJqNAAE0AJsVAABcAAA6AJxNAJwVAAAWAAIuAAHyAJ0hAAEoAKEDAJ7VAJ4FAAAaAJ6NAAAWAABkAKDFAKAHAJ_NAAACAAA6AKCNAAACAAA6AAD-AAAuAK7hAKsDAKZVAKKFAAEkAKMZAABYAKWBAKPdAADoAKRNAAEQAKVHAKUlAABqAAHWAACgAKYNAAEmAABkAKnBAKcZAAAcAKedAADoAKmNAKhFAAACAKlHAKklAABqAAHWAAHYAAA6AKrFAKqNAAACAAA6AAD-AK0NAKzBAKwFAAGqAKyVAAEmAAAaAAEiAK6FAK5VAK4BAABcAAEiAAA6AAFkAAEWAAASAMbRAL0TALVBALCZAAAUALUhALTdALGlAABoALIHAAEwALOFALLVAABcALNNAAE0AAA6ALSNALRVAAAWAADcAABOAAAkAAFIALlVALYZAAAUALkdALjhALclAABoALiHALfFAAEqALhNAAAWAABkAAEAAAFIAAAkALzhALoZAAAUALydALrlAABoALxHALwFALvNAAEsAAA6AAD-AAEAAAAkAAFIAMajAMHDAL4lAACYAMGhAL7BAAAuAMBVAL-FAAFgAMANAAGoAABkAMFFAMENAAACAAA6AAD-AAFIAMZBAMKlAACYAMYHAMXhAMSNAMPFAACwAMRVAAGoAAAaAMWFAMVVAABcAAA6AAFkAAFIAAByAAEiAADOAAASATcjAO_TAMgXAACsANiRANJPAMkJAAIUAMmlAACYAMohAAA-AM-DAMrZAAAUAM9dAM2NAMvVAABgAMxFAADsAMzHAAAoAM1nAAB8AADcAM4nAAB8AM6BAABEAM8HAAAoAABqAABWANAnAAEeANIHANHBANEdAAEwANGZAAAUAABWAAAAAACcANLZAAAUANNhAAA-ANPlAACYANRnAAEeANZBANUDAABEANYHANXdAAEwAABWAAFwANhHANgJANfDANedAAAoAABWAADeAAFIAABqAOMPANlnAAEeANnlAACYAOLhAN4VANrNAADqANxBANuFAADUANwDAAAuAAACANzJAAISAN3FAN2DAAAaAAAAAABkAOCBAN7DAAAuAN9JAAISAOBFAOANAAGsAAAMAAHGAOKFAOFJAAISAOJNAOIDAADuAAAAAAAMAABcAAECAOOnAAEeAOQlAACYAOmBAOlhAOUDAAAuAOcVAOXZAAAqAObdAOaHAAGkAAFwAAFYAOkHAOjJAOiFAOhNAABkAAA6AACeAAASAAFwAAECAO-HAO9DAO8JAOzFAOsVAAAaAOyNAOvZAAC6AOxdAAAoAAFYAAA6AO7NAO6VAO3ZAAAYAO5dAAAoAAFYAABcAAAmAAASAAHqAACCAQ1DAPClAACYAPEnAAEeAP8hAPHBAAAuAPfFAPUPAPLNAADuAPTVAPOXAACiAPQRAAFgAPSJAAISAAAIAAAWAPeXAPXVAACiAPZRAAIAAPdJAPcNAAHyAAAWAAAIAACqAPxJAPmRAPjXAAIAAPlPAAISAACqAPwNAPrXAPqVAAF0AABcAPvHAPuPAAISAACqAACCAAE0AP7RAP0XAAIAAP6VAP5PAP4NAAGuAABkAACqAAFMAAAIAQoXAQdPAQEFAQBVAACiAQDNAADuAAAWAQQRAQHZAABAAQPdAQKBAAIMAQMJAAASAQOHAAAoAABqAABWAQYBAQXJAQUZAAAcAQWdAAH4AABWAAAIAQcVAQbNAAA6AAE0AABcAQnRAQgZAABAAQmdAQjBAAIMAQlHAAAoAABqAABWAAI0AQ0PAQzJAQsZAAA4AQydAQvHAAAoAQxBAAH4AABqAABWAAFGAACqASzJAR0PAQ5hAAISARVNAQ8ZAAA4ARSdAQ_lAABmARLBARCFAABkARKVARFXAAA6ARHnAAB8ARJHAAAGAAByAAAaARNnAAB8ARRXARQRAAASAABEAADiARUlAACYAABWARXnAAEeARpXARaRAAASARoBARdZAAA4ARjdARiFARhVAAD-AAAWAAACARnFARmVAAD-AAAWAAACAABEARrlAACYARzHARyBARvdAAAGARxZAAA4AABWAADiAAByASyXASLRAR4hAAIAAR6nAAEeAR8lAACYASENAR_VAAAMASDBASCFAABkAAAaAADeASKFASJBASIVAABcAAAWAADeAAACASxBASoVASbZASQhAAAqASWdASTFAACMASVNAAB0AAACASYlAACYASanAAEeAAI0ASdnAAEeASnhASglAACYASmHASjFAAF2ASlNAAF0AAACAAFwAAI0ASqlAACYASsnAAEeASwNASvFAABkAAAaAAAWAABEAACqATbBATaRATDXAS4hAAIAAS6ZAABAATAdAS9lAABmAS_HAAEMAACcATClAACYAABWATFnAAEeATXHATWhATJlAABqATVPATQNATNFAAGsATPVAAGuAAAaATUFATTVAABcAAAWAAACAACqAAFGATZlAACYAAByAAAIAAAAAaaTAXDDATgXAACsAV0PAUfJATkRAAIUAT4NATnFAADuATpVAADqAT3BATsdAAH4ATuZAAAcAT2HATxlAABwAT1hAT0nAAFIAAFYAABWAACoAABcAUUnAT7hAAFIAUJBAT-ZAAAcAUAdAAH4AUIVAUDFAAAaAUHHAUGlAABwAABWAAEgAAGoAUTFAUOHAUNVAAAaAAGoAUQZAAA4AUSVAAAaAAGoAACwAUeVAUbBAUYdAAH4AUaZAAAcAAFYAUdFAAAaAAHsAAGaAVRNAU4dAUjVAABgAUlFAADsAUvRAUoHAAAoAUuhAUrBAABEAUtlAABoAABsAAA0AU3BAU2hAUzHAAAoAU1nAADoAAFqAAA0AABcAVCZAU7FAADuAU9RAAAUAVBnAVAhAABYAAA0AAFqAVQlAVPnAVGHAABwAVIFAADuAVMRAVLhAAEoAAA0AVOVAADqAACoAABiAABKAVdRAVUBAABEAVcFAVXVAAAaAVbnAVahAAEoAAA0AAGaAABkAVznAVyhAVtBAViZAAAcAVkdAADoAVslAVnHAABqAVrFAVqVAAAaAAAMAACgAABKAVxFAVwVAAAaAAAMAABkAAA0AAFqAWURAV3BAABEAWTnAV6hAAEoAWMFAV9ZAAAUAWFHAWAVAAAaAWEJAWDNAAGAAAA6AAA0AWLJAWINAAGAAWKVAAAaAAA6AAA0AWSNAWRJAWQVAAAMAAGMAAA0AACwAADKAXCnAXBhAWYZAABYAWqdAWbBAADoAWjFAWeVAAAaAWiJAWhNAAIqAAA6AAASAWpJAWoNAWnVAAIwAABcAAAmAAASAXAlAWtHAABwAW3FAWwVAAAaAW2JAW1BAW0NAABkAAA6AABIAAASAW_NAW-VAW9BAW8JAAAsAAASAABIAACoAAFaAAG8AAG4AADKAXFXAACsAZTPAX4JAXJRAAIUAXnNAXMVAADqAXiBAXPFAABkAXhhAXaHAXTZAAA4AXVlAABqAXXdAAAGAXZnAAFIAAFYAXcnAAFIAXgdAXflAAFSAABeAAGEAAFgAXmnAXlhAAFIAAAuAAEKAXxnAXqhAAFIAXwBAXvFAXuVAAIYAAGoAAACAAAuAX3BAX2VAX1FAAIYAAACAAGaAAEKAYkNAYjBAYOHAYDRAX-lAACGAYAdAAEwAYCZAAAUAABKAYLFAYGlAACyAYIdAAAEAYKZAAAwAABKAYNVAADqAAHGAYQVAADqAYihAYbnAYUZAABYAYalAYXFAADAAYZRAAEoAAHGAABeAYhdAYglAYfRAABoAAFqAABeAAHMAAA0AAAAAZSBAY7RAYwHAYvhAYqlAABqAYsZAAAUAYudAAEwAABKAAA0AY6FAY5hAY0ZAAAUAY4dAY3lAABoAABeAABUAAA0AAACAZRVAZQFAY_ZAAEIAZHdAZGhAZDHAAEqAZFlAAHgAABeAAA0AZPnAZOlAZNHAZMhAABqAAA0AABUAABKAABiAAACAAAMAAAAAaZnAZyRAZXhAAEoAZxBAZqFAZjHAZcZAAAUAZeVAABcAZiJAZhNAABkAAA6AAA0AZpJAZmVAABcAZoNAABkAAA6AAA0AZwJAZvNAZuVAAAMAACeAAACAAA0AAAuAaYhAaXBAZ2ZAABYAaWJAaDNAZ-dAZ7VAAIwAZ9FAABkAACeAaCHAaBlAABqAAG8AAHkAaNHAaMFAaLVAaIdAAEqAaKlAABqAAG8AAA6AAACAaVFAaUdAaTVAaSlAAHgAABeAAA6AAHkAAACAAASAAHqAAG4AADKAfCDAdTPAcAJAa5FAagNAADuAa4VAajXAACiAa3nAamZAAA4AaohAAFIAaudAarHAAAoAatRAAE8AAA-Aa2lAaxHAABwAa1BAa0RAABcAAA-AABIAABWAADOAAAWAa7ZAAA4AbVdAa-BAAH4AbOhAbFRAbCXAAASAbEnAAFIAADOAbNNAbMVAbJXAAA6AbLnAAFIAADOAABcAAE0AbURAbTVAbSNAAAMAACwAADUAAA-AbzhAbYnAAFIAboVAbdNAbcXAAA6AADOAbflAAFSAbnBAbmHAblRAbkXAAASAADOAACUAAEcAAGSAbyHAbrlAABwAbxXAbwBAbvRAAASAACUAAICAADOAAHaAb5HAb4RAb3lAABwAABWAAA-Ab_VAb-NAb9RAAAMAAA-AAEgAAIOAcwNAcDFAADuAcvRAcUXAcHZAABAAcNdAcKBAAIMAcMVAAA6AAFMAcPVAAA6AcTHAcSlAABwAABKAAHeAcunActhAcklAchBAcaHAABqAccZAAAcAcedAADoAcgVAAGgAAHeAcjVAAGgAAFMAcmZAABYAcsdAcpBAADoAcrHAAAoAABsAABKAAA0AADOAAAIAdSVAc9FAc0XAACiAc8RAc7hAc4ZAACuAc6nAAEkAADOAAA0AAAIAdRBAdAZAAAcAdMdAdLhAdEHAAAoAdKRAdHXAAIMAdJlAADwAAGQAAAIAAA0AdQHAdPlAABwAABKAACgAABkAAAWAfBnAfAXAeHRAdYZAABAAdahAAECAdydAdnVAdeFAACOAdgBAAIMAdiHAAAoAdmJAdlNAAAMAACwAAA0AdpBAAIMAdxFAdsHAAAoAdwJAdvNAAHCAAAWAAA0AADUAeGlAd1HAABwAd_FAd4VAACiAd-JAd9BAd8NAABkAAAWAABIAAA0AeFNAeEVAeDJAAAMAAA0AAIOAAEgAABWAefVAeKFAACiAeehAeNZAABYAeVdAeQBAADoAeUJAeTNAAFAAAE0AAAIAedlAeYHAABwAecNAebJAAFAAAAIAAEuAACUAAA-Ae_hAewBAejZAAAcAeldAADoAevlAeoHAABqAeuFAetJAesNAABkAAAWAAAIAACoAACUAe-FAe9JAe0ZAABYAe4dAe3NAAIqAAAWAe8HAe7lAABwAACUAABIAAAIAABcAAA-AACqAADKAhEJAgDPAfmNAfdBAfIFAABkAfcVAfLXAAA6AfbnAfWHAfPlAAEAAfRZAAA4AfTRAAAMAfVdAAAGAACUAfYhAAFIAfaRAAAMAAA-AADOAAAaAflRAfgXAAASAfknAfjhAAFIAAAuAADOAABEAgCFAf3RAfqXAAASAf2nAfthAAFIAf1BAfyHAfxVAABcAAAWAf0VAABcAAAWAAAuAADOAgBhAf6nAAFIAgAXAf_BAf-VAAD-AAAWAABEAADOAAA-AAACAhDnAhCXAgdRAgQVAgJNAAAMAgPFAgMBAABcAgOhAAECAAAuAAACAgShAAECAgcFAgbBAgYHAgXNAABkAAAWAgaNAABkAAAWAAAuAAAaAg7VAg6BAglZAgiFAAF8AgkNAAF-AAACAgxHAgsFAgpdAADWAgrlAADcAACUAgwNAgvhAAFAAAA-AAACAg5lAg4hAg1FAAC-Ag3NAAFAAAACAAA-AABeAABEAhBFAhABAg_NAABkAAAWAABEAAAaAACqAADKAiIRAiHBAhaXAhRHAhKZAABAAhQhAhNlAABqAhPdAAEMAABKAAA0AhTZAABAAhZdAhYhAhXlAAFsAABeAAA0AABUAiGnAiFhAh0FAhnlAhmPAhhNAADAAhjHAABqAhlVAABcAAAWAACqAhpZAABYAhzdAhsVAABcAhyNAhxHAhwPAAAEAACqAABeAAAWAABKAiENAiDVAh6lAh5PAAGgAACqAh8ZAABYAiCdAiBHAiAPAABaAACqAABeAABKAAAaAAACAAA0AADOAAAAAAAIBC1ZAsUdAkljAiOnAAB8AiQhAAAqAiSlAABmAjIHAitRAiWBAABIAiiJAiZDAAAoAibLAABMAihPAieTAAAUAigXAAASAADGAADEAikDAAAoAisPAinTAAAUAirXAiqLAAE-AAAAAADGAAFIAi7JAiwBAABIAiyDAAAoAi6XAi1LAABMAi5PAi4TAAAeAABEAADEAAECAjHPAjGXAi_BAABIAjBDAAAoAjFLAjETAACqAABEAAAAAAECAAFIAkkBAkBJAjcRAjNDAAAcAjPTAAAUAjbXAjSPAAASAjWNAjVLAABMAAFwAjaFAjZLAABMAAFwAABOAABuAkAXAjzPAjoFAjhTAAAeAjjLAABMAjlNAABkAjnVAAD-AAAWAjqTAAAeAjsDAAAcAjyVAjvLAABMAjxNAAA6AAACAAAaAj1LAABMAj5NAj4DAAAcAAFwAj_FAj-TAj9DAAAcAAFwAAF4AABOAAECAkNRAkEDAAAcAkMPAkHTAAAUAkLXAkKLAAE-AACcAABuAAFIAkjXAkiPAkfLAkWFAkTNAAFCAkVVAAGKAAAMAkeVAkZNAAA6AkbDAAAcAkdTAACqAAGAAAH-AkhDAAAcAACcAAFIAAECAABqAoZLAkoJAABMAmOTAkrRAAAUAlTFAlCVAkvDAAAaAkxBAAEIAk7XAk0PAACqAk2HAAEqAk6lAk5hAABWAAAuAABeAlBhAk-HAAEqAlAlAABWAABeAAAuAlSNAlFDAAACAlHBAAFCAlRhAlKlAABWAlQPAlNnAAGGAlPHAAEsAABeAAH6AAAuAAAMAlpPAlWnAAGGAlYXAACqAlohAlhBAlclAABWAleDAAAcAlgHAABIAABeAljlAABWAlnHAlmDAAAoAAEKAACCAAECAl9lAl2BAlthAABWAlvDAAAcAl1XAl0NAlzVAAAWAAFgAAHyAAASAl8XAl7NAl6VAAAWAABcAABkAAASAmJDAmABAAAcAmINAmHXAmEnAAAiAmGHAAAoAAEAAAASAABkAmNNAmMVAAAWAAIiAAFiAnMDAmjPAmgXAmTRAAE-AmVBAAAcAmbFAmYNAAACAmaVAACeAAAMAmfVAmeNAAA6AABkAABcAminAAGGAADOAm7hAmmBAAAcAm4RAmtVAmqFAACuAmsNAAFEAABkAm1NAmwFAAACAm0XAmznAAECAAIKAAD-Am3lAABWAAFuAm6lAABWAAGIAnLRAnEVAm_FAACuAnBNAAFEAnDBAAAcAABkAnKNAnHBAAAcAnJFAAACAADUAAAyAAA-AoCXAnrRAnQPAAE-AnclAnThAABWAnXVAnWnAAFYAAFIAnbBAnanAAFYAAFIAAAuAnkNAnjBAngFAAFCAniVAAFEAAAaAAH6AnqVAnpFAnoBAABcAAH6AAFiAAFuAoBBAn2FAnvNAAFCAn1VAnyPAAGKAn0nAAGOAAIQAAAMAoAhAn5lAABWAn_PAn-VAn9NAAA6AAGAAAAaAAGIAAA-AABEAoYlAoFhAABWAoXBAoWPAoPNAoKFAAFCAoORAoNVAAFEAAAaAAA-AoVRAoUVAoTFAABcAAHyAAAyAAA-AAEWAAAuAAC4AqbTApcDAodRAAAUAo5nAogXAAAiAoyJAopNAokVAAAYAomFAAC6AooBAAAcAABcAorPAAAkAotBAAAcAoxFAowVAAAaAAA6AAAmAo4hAo1BAAAcAo3lAABWAAFoAAA0ApbPApKXAo9JAAAeAo_BAAAcApFFApCVAAAaApENAAFkAAAMApJNApIVAAA6AABcAABkApaJApTVApOBAAAcApQNAAAYApSFAAAaAAHsApZNApWBAAAcApYFAAC6AABcAAGaAAFqAADKApwlApfhAABWApvBApiRAAAUApuJAppVApmFAAEIApoNAAAYAAACAptNApsFAABkAAFgAAGoAAA0AAAuAqaPAqJJAp0XAAAeAp2RAAAUAp-VAp5nAAAkAp9BAp8HAABIAABeAAEKAqIhAqBnAAAkAqHNAqGBAqFFAABkAAHQAAEKAAGUAAFsAqZBAqMRAAAUAqYXAqTFAqQVAAEIAqSHAABIAABeAqXNAqWVAAA6AAHGAAACAAFoAAAAAAC2ArXlAqehAABWArWRArVJAq0FAqnnAqkXAAFYAqmPAAAkAACqAqtNAqqBAABkAqsDAAC6AAAuAqzVAqwBAABcAqyDAACuAAAuAAAWArGBAq9nAq4DAAAcAq6PAAAkAq8XAAFYAACqAq_DAAAcArFNArEPArDVAAAMAAAaAADKAAACArUDArPPArKnAAAkArONArNVAAAMAADUAACwArTXArSnAAFYAADKAACqAAAuAAA0AAA-AsTPAsSXAr5JArqFArdRAAASArjDArgVAAEyAriNAAC6AAAWArpBArmVAAD-AroNAABkAAAWAABEArsRAAASAr0BArvDAAAcArzVAryNAAA6AAACAAAaAr4VAr3NAAA6AAE0AABcAsHDAsGRAsBFAr-VAACuAsANAAFKAAAWAsDBAAAcAsFHAAAoAABsAAAIAsRBAsQRAsNFAsMHAABIAABeAsPHAABIAABeAAAIAAAAAAC4AAC2A1cLAsXJAABMAwTPAtYXAsbRAAE-As_NAseTAACqAswjAshnAADKAspBAskFAAFCAsmDAAAcAsoVAAA6AAAaAsvDAssFAAACAsuVAAA6AABcAABEAs4DAszFAAACAs1VAAA6As3BAAAcAABcAs-BAs7FAAFCAs9VAAA6AAAaAABEAtBTAACqAtJDAtEBAAAcAtIVAtHFAACeAABkAAAMAtRjAtQBAtPFAtOVAAGKAAAMAAGAAABEAtXFAtWBAtVVAAGKAAAMAABEAAGAAuinAtbjAADKAt3DAteBAAAcAtwRAthTAAAUAtnVAtkNAAFEAtmFAACuAABkAttFAtqNAAACAtshAAIeAAAyAtvhAAIeAADUAt2HAtzlAAFwAt1hAAIeAAFsAAEMAuNTAt6RAAAUAuEFAt9hAAIeAuDBAuANAAFCAuCVAAEIAAAMAAAuAuKVAuHNAAAWAuJhAAIeAAHyAuMhAAIeAAFgAuPhAAIeAuhlAugBAuZFAuUNAAFCAuYRAuXVAABcAAAyAAA-AufVAueNAudRAAFEAAA-AAHyAAAaAAAuAAC4AvYTAulRAAAUAvBBAuuFAuthAuqNAAFCAusVAAEIAAAMAAECAvAhAu7HAuyjAAAqAu0DAAAcAu2lAABqAu6NAu5VAAAWAAHQAAHKAu_VAu-NAAAWAAHIAADWAAECAvXHAvWhAvRFAvKNAvHjAAAqAvJDAAACAAEKAvQVAvNjAAAqAvPDAAAaAAEKAAAMAvVNAvUVAAAWAABcAABkAAECAAEMAv6DAv5jAvcBAAAcAv0RAvjVAvgFAACuAviNAAFEAABkAvvHAvsNAvnFAAACAvphAAAqAvrlAABeAAC-AvuhAAAqAAFAAvzFAvyNAAACAAFyAADWAv4HAv3hAAAqAAECAAEMAADOAwSHAv_hAv-jAAAqAADOAwRBAwQjAwPRAwIFAwFNAAFCAwHVAABcAAFAAwOVAwLNAAFEAwNlAAF6AAIyAAAaAAECAADOAADiAAAOAyxNAxKBAwfRAwYFAAFCAwaDAAAcAwcTAAAUAweVAAFEAAAaAw1hAwijAAAqAwuTAwlFAAFCAwnVAAAWAwtHAwqDAAAcAwslAABqAAIiAAHOAwwDAAAcAw0HAwzlAABqAAGIAAAKAxJXAw4FAAFCAxCjAxBlAxAnAw9VAAGUAw_HAAF6AAHOAAFIAAFSAxITAxFVAAAWAxHDAAAcAAFgAAA-AAASAx-RAxjhAxOVAAFEAxiHAxRjAAAqAxTTAAAUAxdXAxaFAxXDAAACAxZlAAH8AAH6AxcnAAECAAIKAxhFAxgDAAACAAEiAAD-AAAGAxlTAAAUAxxDAxoVAAFEAxqFAAACAxwHAxvjAxulAABeAAFSAADUAAAGAx9XAx8jAx1VAAFEAx7HAx6FAx5lAAGQAAFSAAAaAAAGAAAuAAEiAywXAyPjAyOHAyLlAyEFAAGQAyKVAyHnAAGUAyJhAAAqAAFIAABcAyNhAAAqAAFSAAAGAyhTAygHAyXDAyUFAAACAyWVAAAWAABcAyfhAyaVAAAWAyeFAydlAAH8AAH6AABcAAAuAAAGAyvDAykFAAACAyuVAythAysHAyrlAyqnAAG-AAIQAAGIAAAGAAA-AABcAABEAAASA0FBAzSRAy1TAAAUAy3DAAAcAzLHAzChAy7lAABqAy9jAAAqAzBVAzAFAABcAAFiAAFuAzGjAzFlAAF6AAFSAzKVAzJFAABcAAHyAAAyAzRXAzQFAzPVAABcAADyAAAEAAAOAzshAzjHAzWjAAAqAzgTAzfVAzaFAAEIAzcDAAAcAzelAABqAAFiAAAMAzilAABqAAGIAzrFAzmDAAAcAzqTAzpVAAEIAAAMAAAKAAAEA0EXA0DVAz6TAzxFAAEIAz5lAz0DAAAcAz4jAz3HAAF6AAAEAAHyAAFSA0CjAz9DAAAcA0BHA0AlAAF6AAFSAAAKAAA-AAAMAAASA1bHA0yhA0dRA0KTAAAUA0MjAAAqA0YVA0XFA0UXA0RlAAH-A0TDAACuAAH6A0WDAACuAAEiAABkA0cXA0bnAAECAAIIAAA6A0xFA0wVA0nTA0ijAAAqA0kDAAAaA0mlAAIgAAH6A0pjAAAqA0vXA0ulA0tnAADcAAIQAAGIAAASAAAMAABkA1aFA0_TA02RAAAUA0-XA09lA08VA07nAADcAAFIAAAMAAFSAAASA1RjA1KXA1JlA1EDAABeA1IVA1HnAADcAAFIAAAsAAFSA1QDA1PRA1OVAACuAAA6AAASAAEiA1ZXA1YVA1XRA1WDAACuAAAuAAA-AAAyAAEWAABkAAAGA7sTA4BDA1gBAAAcA1iRAAAUA28XA13PA1mJAAAeA1sNA1pVAAA6A1rFAAFkAABcA1yjA1xFA1wVAAAaAAAMAABkA12FA11VAAAaAAAMAABkA2ZjA2MHA17lAABeA19hAAAqA2LJA2GFA2BNAAC6A2DVAAAaA2FnAADOAAGgA2KNA2JVAAAYAABcAADAAAFSA2YJA2TNA2QVAAAYA2SFAAC6AABcA2XFA2WVAAAaAABaAAAEAAAGA27lA2qFA2dVAAAaA2lJA2gNAAC6A2kHA2jnAAByAADKAABaA2pHA2onAAByAADKAAAGA20NA2vJA2uVAAAYAABcA2zHA2ynAAByAADKAAAGA26HA25JA24nAAByAADKAABkAAAEAAC2A4AHA3DjA3AhAAAqA3ClAABeAAFsA3xPA3cJA3PVA3IFAAAaA3KNAAAYA3OhA3NnAAFIAAHsAACwA3XnA3ShAAFIA3WFA3VNAAC6AAGoAABcA3bNA3aFAAC6AABcAAGaA3whA3nVA3gFAAAaA3mNA3llA3knAABGAAFqAAFoAABkA3vNA3uFA3tlA3snAABOAAFqAAFoAABcAAAMAAA0A3_JA34NA31FAAC6A33VAAAYAABcA3-hA39VA38FAAAaAAAmAAA6AAG4AAASAAEMA5njA4EhAAAqA5GPA4ZXA4IJAAAeA4YBA4RFA4MVAAEIA4ONAAIoA4QRAAAUAAAMA4XNA4UVAAA6A4WRAAAUAAHGAAACAAAAA4bRAAAUA4vVA4ulA4lHA4knA4hNAAHSA4jFAAHUAAACAAECA4tJA4oNAAAYA4sBA4rFAAEIAAACAAEMAAHmAAFsA49HA40BA4zlAAF6AAFsA48FA47NA46lA45nAABOAAECAAFsAAEQAABcA5FFA5EBA5DJA5CNAABkAAEEAAHmAAEMAADWA5mHA5dBA5KRAAAUA5MlAAF6A5cJA5bXA5WFA5RNAABkA5TVAAEIA5VnAADOAAGgA5aNA5ZVAAAYAAHuAAACAAFsAAFSA5fRAAAUA5lXA5kJA5jnAADOAADeAAAAAAHqAADaA6zPA6aJA5rXAAAeA55VA5uRAAAUA50BA5xFAAEIA5zNAAAYAAACA54nA53hAAFIAAAuAAEKA6PHA58RAAAUA6IhA5_nAAFIA6HBA6GNA6DFAABkA6FlAABqAAHQAAGaAAEKA6OBA6NNA6MFAABkAAFgAAGoAAAuA6ZFA6YnA6ThAAFIA6XBA6WNAABkAAEEAAAuAAHMAADWA6cRAAAUA6qXA6pBA6kFA6hNAAIoA6jVAAEIAAAMA6oNA6nVAAA6AAHGAAACAAAAA6yHA6xhA6wBA6vlAABqAAFoAAAAAAA0AAHmA7rlA62RAAAUA7cXA7bHA7MhA67BAABqA7DVA6-FAAIgA7CJA7BNAAAYAAACAAAAA7LFA7KJA7JNA7InAAHoAADKAAEQAAAAAABcA7aJA7ZBA7UFA7RNAABkA7TVAAEIAAGoA7YNA7XVAAAYAAFgAAACAAAuAAA0AADaA7qBA7pJA7kVA7hFAAEIA7jNAAAYAAACA7oNA7nFAABkAACeAAA6AAASAAHqAAC2A_0DA9pjA7wBAAAcA8gFA8LRA70hAAAqA76JA73NAAC6A75VAACuAAAWA8GXA8BPA7-NAAFKA8AVAACuAAAWA8FHA8ElAABeAAFSAAAGA8KHA8JlAABeAAFUAAFQA8fJA8OhAAAqA8aPA8VXA8SNAAC6A8UVAAEyAAAWA8ZHA8YlAABeAAFsAAEMA8eHA8dlAABeAAF4AAHwAAAIA9IHA8jhAAAqA8llAABeA89PA80XA8vJA8qRAAASA8uNA8tVAAA6AABcAAE0A8zNA8yVAAA6AAFMAABkA88JA87RA86NA85VAAAMAAC-AADCAAFsAAFUA9HXA9GNA9FJA9ERA9DVAAAMAAC8AAF4AAFSAADAAACqA9gXA9XPA9SRA9NJAAASA9RNA9QVAAA6AAFMAABkA9WVA9VNAAA6AAE0AABcA9fNA9eJA9dRA9cVAAAMAADSAAHwAAAGAAAEA9oNA9nVA9mRA9lJAAAMAAFQAAEMAADWAADQA_BPA-KXA97JA9yFA9vNAAC6A9xVAAEyAAAWA90RAAASA92BAAAcA96VA95NAAA6AAE0AABcA-JRA-CFA9_VAACuA-BNAAFKAAAWA-EBAAAcA-INA-HVAAA6AAFMAABkAAAIA-kJA-jnA-ilA-PHAADMA-ZFA-SNAAC6A-WRA-VVAACuAAAWA-YhAAFIAAA-A-bBAAAcA-hNA-gRA-fVAAAMAADWAAEMAADQAAC4AADOA_ARA-zVA-oBAAAcA-ylA-rFAACuA-xNA-wnA-vHAAFOAAFQAADOAABkAAC4A-_NA-2BAAAcA--FA-9lA-8nA-7HAABOAAFQAADOAAC4AAFMAAAWAAAIA_zXA_ylA_bRA_anA_HHAADIA_RFA_KVAACuA_OJA_NNAAC6AAAWA_QhAAECAAA0A_TBAAAcA_ZJA_YNA_XVAAAMAADSAAAEAAAGAADKA_xJA_eBAAAcA_oNA_hFAAC6A_nVA_mhA_lnAAFAAADKAAA-AABcA_wVA_vFA_unA_tHAADcAAHwAADKAAE0AAAWAAAIAAC2AACqBBaXBAVPBAGJA_5RAAASBAFBBAAVA_9NAAA6A__FAAD-AAACBAEFBADNAABkAAAWAAAaAABEBAUBBATRBAOFBALNAAAmBANVAABcAAAWBASNBARVAAA6AAAaAAACAAAIAAAABBDjBBCHBAZhAAAqBArBBAclAAF6BAqRBApJBAkFBAhNAABkBAjVAABcAAAWBAoNBAnVAAAMAAAaAAACAAFSAAF4BBBRBBAJBA3NBAwVAAAMBA2FBA1lBA0nAADYAADeAADEAAAaBA_FBA-VBA9lBA8nAADcAADeAADEAAAWAAACAAAAAABEAADaBBZlBBQRBBPHBBKhBBJnAAECAADKBBOBBBNnAACCAADKAAAuAADaBBYJBBXBBBWHBBVhAABqAAA-AADaAABEAAAIAAC2BC0HBCzPBB0hBBfjAAAqBBjJBBinAAFIAADOBBzRBBqVBBplBBoBAABqAAAAAAC4BByNBBxFBBwlBBvBAABqAAAAAAC4AAAaAAAWAAAIBCaBBCTJBCGjBB5lAAF6BCFRBCAFBB9NAABkBB_VAABcAAAWBCENBCDVAAAMAAAaAAACAAFsBCSRBCNVBCKFAABcBCMNAAAMAAACBCRNBCQFAABkAAAaAAAWAAA-BCZjBCYRBCXlAAF6AAFUAAAIAAA0BCyRBCxJBCwjBCnNBCgVAAAMBCmFBCllBCknAABOAADiAADGAAAaBCvFBCuVBCtlBCsnAADgAADiAADGAAAWAAACAAAuAAAAAABEAACqAAAOBNFdBGKnBC5jAAB8BE1hBDsXBDRPBC-LAAGGBDATAAAiBDCJAAFIBDODBDFBAADoBDLFBDIVAAE6BDKNAAE2AAAWBDNRAAECAAAIBDQRAAECAAAIBDrJBDULAACEBDkDBDXTAAAiBDbNBDaRAAECAAA2BDjlBDeBAADoBDiFBDhVAAE6AAAWAAAwAAC2BDqlBDnTAAAiBDpRAAECAAA2AAC2AAA4BEUPBDvJAAFIBDxLAAGGBETTBD8BBD7RBD2DAABEBD4lAABoBD6HAAEwAABeAABABEKVBEFlBEANAAA8BEEFBEDDAAAaAAAAAABkBEJHBEIDAAAoAAAAAABsBESRBENlAABoBERHBEQDAAAoAAAAAABsAABAAAIaBE0JBEXLAACEBEzTBEmDBEbBAADoBEhFBEeVAAAaBEgNAAIqAAA6BElNBEkVAAIwAAF8AAAwBEylBExBBEuVBErNAAHiBEtFAAHgAAACBEwRAABoAABAAADkAAC2AACqAAA4BFJPBFAXBE5TAAAiBE7LAAGGBE_JBE-RAAASAAA-AAA0BFITBFHRBFEJAAIWBFGLAAGGAAA0AABAAAD8BF3XBF2LBFNTAAAiBFhDBFYVBFRFAAE6BFXJBFUBAAAABFWNAAB4AAAwAAA4BFgNBFbFAAACBFfBBFeJAAAAAAA4AADUAAD4BFrNBFqBBFpJBFmVAAB4BFoFAABkAAAaAAA4AAAuBF1FBF0VBFzBBFwHAAGEBFyRAABcAAA-AAAuAAD4AAD6AAImBGJTBGILBGHJBF-BBF9RAAAIAABABGCFBGBRAAAIAABABGGNBGFVAAAWAAF8AAAwAAA4AAImAAD8BJGjBJFhBIGBBGPDAAAuBG7LBGSJAAA0BGeRBGVTAAA-BGXHAAGkBGZlAABmBGdXBGcPAAG4AAA4AABuBGqNBGhFAACwBGpXBGoPBGlTAACqBGnVAAA6AAAaAAA4AABABG6XBG5VBGyFBGvTAADUBGxPAAGMAAA4BG0HAAGkBG4PBG3TAACqAAGAAAA4AAAMAABABHdTBG-RAAA-BHKVBHBFAADUBHJNBHEJAAAyBHIPBHHXAAA6AABAAAA4AAACBHcXBHTJBHOHAAGkBHQPAAEWBHSlAABmAAFwBHbFBHWHAAGkBHaPBHZNAAHEAAAMAAA4AAHGAABABH_XBHyFBHtPBHmRBHjVAABcBHlNAAAmAAAWBHsJBHpNAABkBHrVAAD-AAAWAAAIBHvHAAGkBHxlAABmAAFwBH-NBH3PBH2VAAA6AAAaBH5HAAGkBH9JBH8lAABmAAFwAAA4AAACBIFPBICHAAGkBIElAABmAABuAACqBIIlAABmBJEHBILDAAAoBItLBIcTBIPJAAA0BIRRAAA-BIbXBIWNBIVPAACqAAA4BIaFBIZPAACqAAA4AABkAABABIsXBIfJAAA0BIlNBIkRBIjPAAG4AAA4AABEBIrFBIqRBIpPAAG4AAA4AABEAABkAADmBI7TBI6JBIxRAAA-BI5PBI2VBI1XAAEWAABABI4XAAEWAABAAADkAAAABJDJBJCRBJBPBJAXAAASAADmAADkAABEAAAAAACAAABYBLqLBKbTBJyBBJVJBJMRAAAIBJODAAAABJUhBJRlAAB-BJTHAAB2AABeAABYBJrRBJqPBJZDAABEBJbHAAEwBJdXAACqBJlVBJgFAABcBJkhBJjlAABoAABeAABYBJplBJohAABoAABYAABeAAA4BJxhBJwXBJvPAACqAAA4AABAAABYBKaDBKHFBJ2HAAAoBKGlBJ9JBJ6RAAAIBJ8hAAB-AABYBKFPBKAXAACqBKCNAAACBKEVAAAaAAF-AAA4AACABKZhBKQJBKLRAAAIBKNlAAB-BKPHAAAoAACABKYPBKTXAACqBKXVBKWNAAAWAABkAAF8AAA4AABYAAEYBLpXBK8PBK7RBKqBBKhDAAHqBKjJAAASBKphBKmHAAG0BKolAAG2AABeAABYBK6DBK5hBKuJAAASBK0FBKxHAAAoBKzlAAG2AACABK2HAAAoBK4lAAG2AACAAABYAAEYAAE4BLoJBLVDBLINBLBBAAAABLHhBLEHAAAoBLGlAAB-AACAAABYBLUhBLLlAAB-BLTVBLOHAAAoBLSFBLRBAAAAAACAAABOAAFuAABYBLnBBLeNBLZFAABkBLdRBLcVAAAMAAAaAAE4BLmVBLlhBLilAAB-BLkHAAB2AABeAABYAAIIAAEYAAA4AADOBNEPBMVXBMUJBLvRAAASBMDBBL6VBL5TBL0DAAEiBL2FAAD-BL4NAAA6AAACAAE4BMCNBL_DBL-TAAEiAAE4BMBFAABkAAEaAAESBMTDBMMNBMLTBMIVAAA6BMKFAAFkAABcAAE4BMSFBMRTBMQVAAAaAAESAAE4AAH0AAEYAABCBNDTBNCRBMvBBMkVBMbDAABEBMjhBMeFAABcBMgHAAEwBMilAABoAABeAABYBMuNBMnDAABEBMthBMqlAABoBMsHAAEwAABeAABYAAGaBNBhBNADBM5VBM0FAAAaBM4JBM3NAAAMAAH0AABCBM_NBM8HAAAoBM-lAABoAACAAAGaAAEYAABYAABAAADOAADKBb7XBVSPBRZnBOaLBNLjAADKBNNTAACqBN9RBNuBBNRJAAASBNTDAAHqBNjlBNcFBNXNAAAmBNZHAACCBNbVAABcAAGyBNeHAACCBNiNBNhVAAA6AAAaAACgBNpNBNmFAAAmBNoVAAA6AAAaBNtFBNsVAABcAAGwAAG6BNwhAAECBN8HBN3VBN2DBN1lAAFwAABWAAAuBN7DBN6lAAFwAABWAAAuAABIBOHDBOGlBOBHAAFwBOFBBOEhAADeAAA-AABIAACUBOZhBOYHBOLJAAFIBORNBOQlBOPBAABqAABEAACUBOXFBOWVBOVlAADcAACUAAAMAAGAAACaAAA-BPiJBOdRAAASBO_TBOghAAFIBO2BBOpVBOkNAAA6BOmFAAD-BOoDAAEiAAACBOrDAAEiBOxFBOuNAABkBOwjAADOAAGoBO1HBO0jAADOAAFgAACoBO-HBO5jAADOBO9DBO8lAAByAABWAAAuAABIBPXBBPChAAFIBPMVBPLlBPGHAAEABPIFAAD-BPKNAAA6AAEuAABWBPQFBPPNAABkAAAWBPWHBPVjBPUlAAEAAABWAAA-AACoBPhHBPahAAFIBPgjBPfDBPelAABeAABWAABEAAA-AABIBQcNBQLlBP4HBPnVAAA6BPxBBPqRAACCBPwTBPtDAAByBPvFAABOAAHGAAAIBP3DBP0TAAByBP2FAABOAAFMAAAABQCTBP7jAADOBQBDBQABBP_hAADiAAA0AABIAABUBQKRBQJBBQGFAAAmBQIVAAA6AAHeAABIAAAIBQbjBQOTAADOBQUBBQTRBQShAAECAABWAAAIBQaHBQZRBQYhAAECAABWAAAIAABIAABKBRGHBQ1jBQgTAADOBQ0RBQpBBQkDAAEKBQoFBQnVAABcAAAWAAACBQzDBQyFBQxVBQuhAAECBQwlAABeAABWAAAWAABkAAAAAAAIBRFhBQ4RAAECBRETBQ9DBQ8lAAByAABKBRDFBRCBBRBlAABqAABKAAAAAAACAAAIAAA0BRYFBRXDBRWBBRPTBRMhAADiBROjAADOAAA0BRVRBRSjAAEKBRUVAABcAAAWAAAIAABIAABUAACgBT1jBT0hBSfBBReDAAAuBR0LBRhTAACqBRjRAAG4BRrFBRmJAAA0BRoNAACwBRqVAAGMAAAMBRzHBRuJAAA0BRyNBRxVAAA6AAAaAAGAAACaBSMFBR9JBR4VAAD-BR6NAABkBR8TAAEWAAAWBSFRBSAVAABcBSCNAAAmBSETAAA-AAAWBSLTBSIVAADUBSKNAAHEAAAMAAAIBSUJBSPTAAEWBSTNBSSVAAA6AAAaAAACBSeHBSdNBSYVAAA6BScRBSbTAAA-AAAaAAHGAAACAABUBS5JBSiRAAASBSkTAAEWBS4DBSvFBSoLAAA0BSuHBSrNAAHyBStVAAIuAAAWAABIBS3HBSyLAAA0BS2NBS1VAAA6AABcAAE0AABIAABEBTTLBS8RAAG4BTINBS_TAACqBTHDBTCFAAACBTGHBTFVAAA6AABcAABIAABEBTSFBTLTAACqBTRDBTQHBTPVAACeAAAMAABIAABEAABkBTzDBToFBTfRBTYVAAFgBTeHBTbNAAFeBTdTAAA-AAAWAABIBTnTBTmHBTjVAAAaBTlNAAFkAAAMAABIAAAIBTyHBTxNBTsVAAA6BTwRBTvTAAA-AAFMAABcAABkAABIAAAAAABYBUnLBUMDBT5TAACqBULRBT8BAAHqBUEVBT_FAACeBUBJAAASBUDNAAA6AABkBUKFBUHJAAASBUJNAAACAAHcAAICAAE4BUmBBUPTAACqBUlRBUeVBUTFAABcBUVJAAASBUXNAAA6BUdHBUchBUblAABqAAG6AABYAACgBUkFBUhJAAASBUjNAAAmAAHcAAAaAAE4AAD0BVRJBU8BBUrRAAASBU7TBUuDAAEiBU0FBUxNAABkBUzVAAD-AAESBU6HBU5VBU4NAAA6AAACAAEaAAHMAAE4BVQDBVHNBVARAAASBVGTBVDFAAFkBVFVAAA6AABcAAE4BVPFBVKRAAASBVOTBVNVAAAaAAESAAE4AAGYAAD0AABCBb6JBZpLBXYNBWTBBVoRBVZVAAAMBVbDAAAABVjhBVejAAA0BVgTAAAIBViFAABkAAAaBVlFAABkBVnTAAAIAAAaBV8hBVrjAAA0BVtDAAAABV3TBVwVAAAWBVyFAABkBV2HBV1nAAFGAAEaAACoBV7HBV6lAABqAACUAACaBWKTBV_VAAAWBWBFAABkBWDDAAAABWJjBWIHBWHlAABsAABWAACoAAFgBWSjBWRlBWOHAABsBWQDAAAAAACaAABWAAA-BW3hBWWjAAA0BWinBWZRAAECBWbTAAFGBWhHBWgDBWflAACcAACUAABEAABIBW2DBWtRBWmFAAACBWsHBWpTAAAIBWrVAAAMAAICAABIBW1TBWwFAAACBW0HBWzVAAAWAABcAABIAAE4AAD0BXFjBXEHBXDnBW8VAAGaBW-RAAFqBXCFBXBlAAGQAABWAABcAABYAABIBXXDBXQTBXJVAAAWBXPHBXMFAAACBXORAAAIAABcAABIBXWRBXTFAAACBXVVAAAMAADUAAA-AAAuBYqBBYFhBXcjAAA0BXwTBXfDAAAABXpHBXiRAAAIBXoVBXlFAAFMBXnlAABqAAFiAACSBXvFBXsRAAAIBXuVAAFMAACSAAAEBX8HBXzlAABqBX7VBX6RBX3DAAAABX5FAABcAAFiAACUAAFuBX-DAAAABYEVBYDRBYCFAABcAAAEAACaAADyBYTRBYITAAAIBYMjBYLnAAFqAABYBYSVBYPFAABcBYRDAAAAAAD6AAD4BYpVBYgTBYXFAAFMBYflBYaDAAAABYejBYdHAABsAAAEAAD6AABWBYojBYlHBYklAABsAABWBYnDAAAAAACaAAA-AACSBZoHBZLhBYujAAA0BY6nBYxRAAECBYzTAAFGBY5VBY4lBY3DAACcAABEAACUAACSBZKDBZDTBZCFBY_RAAAIBZBVAAAaAACSAAAwBZJVBZIRBZHFAAHGAAAwAAE4AAIIAAD0BZXjBZWlBZVnBZQTAADOBZSDAABeBZURAAFqAABEAABYAABWBZnDBZgTBZfFBZcVAAAaBZeRAAAIAACSAAAwBZmVBZlFBZkRAAHGAAA-AAAwAAD4AAAuAABIBbTjBasBBaNRBZ-hBZvDAAAuBZ9HBZ2VBZzFAABcBZ1NAAAMAAACBZ4TAAA-BZ8FBZ7NAABkAAAWAAAaAADaBaMnBaBDAAEKBaHFBaGHBaFlAACCAABWAADaBaLHBaKlAACCAABWAADaAABYBarTBaUDBaRhAAAuBaTnAADOAABYBagFBaXNAABkBafVBaeHBabhAADUBadlAAHUAABWAADaAACSBaqHBapVBamhBalNAAAyAAACBaonAADOAABYAAHAAADaAAA2BbSHBbRDBbATBa9hBayRAAA-Ba4VBa1FAAAaBa3NAAAyAAAwBa8FBa7NAAHyAACSAABcBa_lAABeAABWBbQRBbNhBbIVBbFFAAFgBbHNAAAMAAAwBbMFBbLNAAHyAAAWAAIcBbPlAABeAABWAAA2AADkAABIBb5nBb4hBbjHBbYRAAECBbiTBbdBBbclAABqAAC2BbhDBbglAAByAAC2AADkAAA2BbtNBbsBBbnRAAECBbrTBbqDAADiAADaAAA2AABIBb3FBbwRAAECBb2DBb1TBb0BAADiAABIAAA2AADaAAAEAAImAADKAAA4BlBRBgWJBeJBBc6TBcBLAAAIBcTVBcEFAABcBcGNAAAMBcKjBcJDAABEAAACBcOPBcNDAABEAAACBcSHBcRDAABEAAACAAAEBcljBcWDAABEBccPBcZnAAIQBcbhAAA-AABYBckHBcfhAAA-BcjFBciNAABkAAA6AACeAADaBczNBcoFAABkBcqDAABEBcyHBcxPBcwhBcvlAABqAAHQAAIsAACeAADWBc5PBc4nBc3hAAFIAAGcAAGaAAA6BdmjBdTDBc-LAAAABdAhAAAuBdKNBdDFAABkBdFVAAAMBdJHBdIlAABeAABWAADWBdSVBdNFAABcBdRHBdQlAABeAABWAADQAAAWBdlHBdaLBdXhAAA0BdZlAABsAABWBdgFBddVAABcBdfNAABkAAAWBdkNBdjVAAAMAAAaAAACAAAOBd6VBd5lBd4nBdvPBdsHAAEABduhAAFIAAD8Bd3LBdyDAAAABd0FAABcBd2NAAAMAAFkAACqAADOAAC4BeAHBd_hBd-lAABqAAC4AAD8BeIFBeHDBeELAAAABeGNAABkAAAWAAAOAADWBfhTBe4VBejhBeOjAAA-BeQLAAAIBecnBeTPAAFIBebHBeYFBeXDAAAaAADkBeaNAAAMAAAwAABIBeiDBefFAAAaBehNAAAMAAGYAAD0BelLAAAIBexjBewlBevHBeqDAABeBeuPBetnAAIQAABYAADkAABIAABWBe3DBe0FAAAaBe2NAAAMAACwAAAuBfgFBe7LAAAIBfPDBfGhBe_jAAA-BfBNAAGABfFPBfEnAAFIAAGaAAA6BfOlBfJNAAGABfNjBfMHAABeAABIAAGcAABWBfZjBfYPBfThAAA-BfXHBfWnAAIQAABYAABIAADkBffnBfePBfdhAAFIAAAuAADkAAD0AACMBgVDBgAFBfxjBfshBfnLAAA0BfpVAAFgBfrNAAHyAAAWBfwlBfvHAABeAABIAABWBf_lBf4LBf3hBf2HAACcAABIAAD8Bf-PBf9nBf8hAAFIAAD8AADOAACqAAC4BgUVBgDNAAAMBgTLBgMhBgLHBgIjAAA0BgKlAACcAAC4AABIBgSlBgRjBgQHAABeAABIAAD8AABWAAIkAACMAADmBjaTBh7VBhOBBgzhBgcjAAA-BgqLBgfDAABEBghFAABcBgjNAAAWBgpHBgoPBgnlAABqAAG6AAA4AACgBgynBgxlBguHAABqBgwDAABEAABUAABKAABCBhNPBhALBg3NAAAWBg5FAABcBg7DAABEBg_jBg-nAADKAABYAAHyBhMjBhDDAABEBhLHBhGFAABcBhKNBhJnAAIIAABYAAACAABUAAA0AAA4Bh6PBhfjBhShAAA-BheHBhdlBhcnBhXNAAHSBhZLAACWBhbDAABeAAAAAABYAABWAABIBhtLBhoDBhnHBhkNAAAWBhmFAAAaAABkAABIBhsnBhrhAAI0AAAuAAD0Bh5DBh4lBh3nBhyFAAAaBh2NBh1HAABGAABIAABkAABCAABKAAAAAAA4BizBBiyNBiZhBiOLBiBFAAE0BiNPBiEnAAI0BiMHBiHDAABEBiJjAAA-BiLlAABqAAHQAADWAAA4BiQjAAA-BiYnBiTDAABEBiXHBiWlAABqAABKAABUAABCBixPBikLBidFAAE0BijnBigjAADKBiiDAABEAAIsAABYBiwjBinDAABEBivHBiuFBitlBisnAABOAABYAABWAACQAABUAAA0AAA4AAB0BjZFBjYNBjXPBjGLBi_nBi-HBi7lAABOBi9hAAI0AABWAABIBjBDAAACBjFjBjEhAAA-AABYAAD0BjQjBjPHBjKhAAA-BjOlBjNDAABeAAAAAABWAABIBjWnBjVHBjUlAABOAABKAABIAABCAAA4AAB0AACMBlALBkTVBkSPBj9DBjwjBjrhBjiBAAAuBjqHBjllAABeBjnFAAFgBjpNAAGoAABkAABIBjvlBjunAACWAABYAABWBj8hBj1BBj0nAADeAADOBj7HBj6lBj5nAAFwAADOAAC4AABIAAD8BkRHBkKjBkHhBkCNAAGoBkGBBkFFAABcAAGmAADmBkJnAADKAABYBkQBBkPhBkOlAABqAAC4AAD8AADmAAAOAAA4Bk_NBksFBkXDAAACBkrBBkijBkhHBkgPBkdlAAGQBkfhAACwAABWAAA4AAAOBkqlBkpnBkoPBknHAABOAAAOAAA4AADOAAC4AADmBk-BBk9HBk2hBkzjBkyDAAAuAAAaBk1lAABqAAC4Bk8jBk7PBk6nAADKAABYAAA4AAD8AADWAACMAAB0AAGiAABACn8fCHRZB9CdBuNXBlIRAABABp0JBmxTBlMLAAGiBl6VBlPNAAB0BljFBlSBAACMBlUHAADWBlchBlXjAAD8BlZPAAA4BlbnAABYAADKBlgjBlflAAC4AABqBliDAAAaAAAuBl5DBlmBAADmBlwjBlplAAC4BlrnAADOBltPAAA4BlvHAAAOAABOBlyHAAAOBl0PAAA4Bl4lBl3hAABWAACwAAGQAAACBl8PAAA4BmSDBl_HAAAOBmHjBmCBAADmBmEhAAD8BmGlAAC4AABqBmLhBmKnAABYAADKBmRNBmOBAADmBmQFAAGmAABcAAGoBmgjBmVhAAD8BmdBBmYHAABIBmalAAC4BmcnAADOAAFwBmfnAADOAADeBmmhBmjlAABWBmlnAABYAACWBmwBBmpHAABIBmvlBmuFBmtNAABkAAGoAAFgAABeAAAuBoRVBnaBBm1FAACMBm3NAAB0Bm5PAAA4BnLLBnCjBm9nAABCBm_HAABIBnBlAABKAABOBnEHAABIBnKhBnHlAABWBnJDAAAAAABeAAA-BnTnBnSDBnPjAAD0BnRhAABYAAA-AAACBnVHAABIBnZlBnYhAABWAAI0AABOBncNAAB0Bn2hBnfPAAA4BntLBnijAAA0BnsDBnlHAABUBnnFAACQBnplAABWBnrnAABYAABOAABEBn1FBnwnAABYBn0jBnzDAAIsAABEAADKAAE0BoCLBoBjBn6nAABCBoADBn9HAABUBn_lAABKAABqAABEAAA-BoQFBoFPAAA4BoPnBoIHAADWBoODBoNjBoMlAAHQAABqAAA-AABEAAI0AAE0Bo_BBoUPAAA4BowjBojLBoYDAAAABoalAABKBocnAABCBoiFBofNAABkBohHAABIAABGAAAaBopDBomnAAD0BoohAAAuAAI0BorHAABIBovNBouFAABkAAAaAAAWBo-hBozHAABIBo1lAABWBo3nAABYBo9NBo8LBo7DAAAAAABeAACWAAHSAAA-BpbhBpCPAAA4BpQLBpFjAAA0BpPDBpIHAABUBpOFBpLNAAACBpNnAABYAAIIAABcAABEBpaNBpZFBpYDBpVjAAHyBpXnAABYAADKAABEAABcAAAWBpzjBpmLBpfnAABCBphlAABKBplHBpkDAABUAABEAABqBpyDBpxFBpwNBprHAACgBptPAAA4BpvlAAG6AABqAAAWAABcAABEAAA-BsCBBqrTBp4DAADmBqOFBp7VAACMBqNNBp-LAAIkBqGhBqBlAABWBqDjAAD8BqFHAABIAABeBqIHAABIBqMjBqLlAAC4AACcAAA0AAAMBqejBqRlAAC4BqZLBqUPAACqBqWnAADOBqYhAAD8AAFIBqbhAAD8BqdHAABIAACcBqkhBqhlAABWBqjHAABIAABeBqqLBqpVBqoNAAAWAAHyAAFgAAA0BrVVBquFAACMBrULBrBDBq4jBqznAAD0Bq1PAADkBq3hAAAuAAFIBq6PAADkBrAhBq9HAABIBq_nAABYAAIQAAA-BrLhBrElAABWBrKNBrHjAAGcBrJHAABIAABeAAGABrTjBrSNBrPPAAA6BrRnAAGaAAFIAAGAAAA-AAAIBrrhBrqLBrfjBraDAAAuBreFBrdNAACwAAAMAAAaBrhlAABWBrjHAABIBrpDBrmPAADkBronAABYAAIQAABeAAAIBsBjBsALBr1nBrwDAAD0Br0FBrzNAAGYAAAMAAAaBr_PBr4HAABIBr8FBr7NAAAwAAAMBr-DAADkAAAaAAFIAAAIAAA-BtSTBsnjBsUVBsPHBsIFAADWBsKDAAAOBsOLBsNNAAAWAABkAAAABsRhAAD8BsTlAAC4AABqBsWlAAC4BsYnAADOBsiPBsbLAACqBshDBsgFBsfNAAFkAAAMAABcAAAABsmHBslhAAD8AAFIAAEABs7DBsqHAAAOBs2LBsxFBsuNAAACBswVAAAaAAAMBs1VBs0NAAAWAABkAABcBs6hBs5lAABWAABsAAA0BtRLBtQhBtHNBtAVAAAWBtGFBtDHAADQBtFlAABWAABeAABcBtPFBtOVBtLHAADWBtNlAABWAABeAAAMAABkAAAuAAAABuMLBt7VBtqjBtdNBtYPAAA6BtanAAGaBtchAAGcAAFIBtpFBtoDBthHAADWBtjPAACeBtlhAAIsBtnlAAHQAABqAABEAABkBt6DBt1PBtuHAADaBt0hBtxFAACeBtzNAAA6AABkAAA-Bt5nBt4hAABYAAA-AAIQAABEBuLFBuKNBuHjBuEPBuBHAAAEBuDDAAACAABEBuGDAAACAABEBuJDAAACAABEAAAMAABcAAAIB03PBuQJAAA4BwiLBu5jBuUnAADKBuWhAAImBusHBujNBuaFAAAEBuiRBudDAADaBufTAAA2BuhBAABIAADiAAECBulBAABIBurRBuoTAAA2BuqDAADaAADiAAECBu4RBuvTAAA2Bu1BBuyDAADkBu0lAAC2AAByBu3lAAC2AABqAAECBvhBBu8HAABIBu-DAADkBvQTBvBRAAA2BvFhBvElAABWAABeBvLVBvIFAAIcBvKNAAAWAAHyBvPFBvONAAAwAAAMAAFgBvUhBvTlAABWAABeBvgRBvbVBvYFAABcBvaNAACSAAHyBvfFBveNAAAwAAAyAAAaAAA-BwBRBvkTAAA2Bv8DBvxFBvoHAADaBvqVAAHABvuhBvtnAABYAADOBvwNAAACAAAyBv7NBv0VAACSBv2HAADaBv6hBv5lAABWAAHUAADUAABkBwAhBv_nAABYAADOAAAuBwRhBwEnAABYBwQDBwLFBwIHAADaBwKlAABWAACCBwNHAADaBwPlAABWAACCAAEKBwhDBwUHAADaBwcVBwbTBwYFAAAaBwaNAAAWAABkAAA-BwgFBwfNAAACAAAMAABcAAAuBy0NBxjBBwmHAABIBxEhBw5jBwqDAAAuBwyTBwtVAAD4BwvFAAAwBwxRAAA-AAHGBw0FAAAwBw4VBw3RAACSAAAIAAAaBw7lAABWBw9nAABYBxDTBxCDBxBRAABEAAFqAABeAADOBxijBxXnBxIDAAD0BxQTBxLVAAIIBxNRAAE4BxPFAAAwAAHGBxSFAAAwBxWRBxVVAACSAAAaAAAIBxhRBxgTBxbVAACSBxdlAACUBxfDAABEAACcAAFGAAECAAA0ByJhBx8RBxnVAACSBxxTBxqjAAA-BxuHBxtDAACaAAAABxwlAABWAABsBx7FBx0lAABWBx6DBx3jAAD6Bx5HAAAEAABsAAAAAAFMByITByFjByAVAAD4ByEFByDDAAD6AAAAAABcByHnAABYAAFqAAAIByzjBygTByVHByUDByPVAADyByRRAACaByTFAAAEAABcAAAAByflByYVAAFuByaRAACUByeDBydFAAFiAABcAAAAAABqByyDBypHBykFAAAEByoRBynVAACSAAFMAAAIByxRBysVAACSBywFByvlAAFiAABqAAFMAAAIAAAAAAA0Bz6BBzXhBzKjBy5DAAAuBzBTBy8RAAA-BzAFBy_VAADUAAAMAAACBzJVBzEHAABIBzIFBzHRAABcAAAIAAACAAAWBzMHAABIBzOnAABYBzWVBzVRBzSFAABcBzUlAABWAAGQAAFqAAGaBz5jBzunBzbDAAD0BzlRBzeTAAE4BzkFBzhHAABIBzjVAABcAAAWAAACBztFBzoHAABIBzsTBzrVAAICAAAMAAAIAAACBz4RBz3TBzyHAABIBz0DAABEBz2lAACUAACcAAFGAAECAAA0B0mRB0ThB0GTBz_jAAA-B0BlAABWB0FHB0EDAACaAAAAAABsB0SVB0RFB0QDB0LjAAFgB0NHAACoB0PlAABWAABsAAAAAABkAAAWB0ljB0kDB0bTB0YHAACaB0alAACUAABqB0jVB0iFB0fHAACoB0hnAAEaAAFGAABkAAAWAAAAAAA0B02VB01DB0uhB0tFB0sTAAAaAAAIAABkB00jB0zTB0yFAAAaAABkAAAIAAA0AAAAAAAMB4xnB2WjB1lLB08JAABCB1SBB0_DAAD0B1JNB1CFAAGYB1IRB1FTAAE4B1HVAAESAAAaAAASB1RRB1MTAAE4B1QFB1PVAABcAAA6AAFkAAASB1kRB1VTAAE4B1jDB1eFB1ZHAAHMB1bVAAEaB1dNAAACAAA6B1iNB1hVAAESAAD-AABkAAEiAAASB2BDB1oBAAD0B2ATB1rRAAE4B1zVB1uFAAAaB1yJB1xNAAHcAAAmAAASB1_FB1-JB19NB14HAACgB16hAABYB18lAAG6AABqAAA6AAASAABcAACqB2VTB2ERAAE4B2UBB2NVB2IFAAICB2MJB2LNAAHcAAACAAASB2TFB2SJB2RNAABkAAA6AAASAACeAAHqAACqB2YhAABYB3uBB3VJB28LB2dDAAAAB2pFB2gHAABIB2iNAABkB2oVB2lRAABcB2nTAAFMAAA-AAA6B2zRB2sTAAAIB2uHAABIB2yVB2xNAAAMAAFkAAAaB27VB22HAABIB26NB25TAAAWAAA-AAFeAAFgB3URB3JNB3AFAABkB3ITB3DDAABEB3FHAABIB3HVAAAMAACeAACqB3TTB3MDAABEB3SFB3PHAABIB3RVAABcAAA6AAACAACqAAG4B3tRB3sTB3ZDAABEB3jFB3cHAABIB3iLB3fNAAE0B3hVAABcAAA6AAA0B3rLB3mHAABIB3qNB3pVAAAWAAIuAAHyAAA0AAEWAAASB4wDB4bLB4EFB39JB30HAABUB32NAAACB38VB35RAAHGB37TAAAaAAA-AAA6B4DTB4ANAAACB4CVAAAaAAA6AAEWB4UJB4NRB4ITAAAIB4MVB4LNAAAMAAHEAADUB4TVB4SNB4RTAAAWAAA-AAAmAABcB4aVB4ZNB4YTAAAWAAEWAABkAAD-B4vTB4uRB4nFB4gHAACaB4mJB4jNAAGAB4lVAAAaAAA6AAA0B4tJB4sNB4rVAAAMAAGMAACwAAA0AAG4AACqAAAuB7xLB6qJB5xNB5IHB43FAACgB45DAABUB47BAABIB5DTB4-RAAAIB5CjB5BVAAAWAABcAAEKB5HhB5GjAAA0AADOAADiB5ajB5LhAAA0B5ZRB5OTAAAIB5WDB5RFAAACB5TBAAAAB5VlAABKAABqB5YlAABKAAByAAECB5wTB5dRAAAIB5pBB5gDAAAAB5iFAABkB5kVAAAWB5ohB5nlAABWAABeAAECB5vDB5sFAAACB5uVAAAWAABcAAEKAADOB6DlB50jAABKB6CTB59BB54HAABIB56RAAAIB58hAABWAAECB5_RAAAIB6BhAABWAAECAADOB6XHB6OTB6HRAAAIB6JBAABIB6NFB6MVAAHeAAA6AAAmB6WjB6RDAABUB6TBAABIB6VhAAA0AADiAADOB6pVB6gBB6bDAAAAB6fTB6eFAAFMAABOAAByB6oRB6jTAAAIB6nDB6mFAAHGAABOAAByAACCAAA6B7wRB7PTB64BB6vHAABIB63hB6yjAAA-B60DAABEB62lAABWAABeAAFIB7OhB7FVB7CFB69HAACoB6_jAAA-B7BlAABWAAEAB7ENAAAWAABkB7HlAABWB7NHB7MFB7LNAAEuAAA6AAD-AAEAAAFIB7vhB7aBB7THAABIB7ZjB7WDAAAuB7YlAABWAAByAADOB7oVB7nDB7iFB7fHAACoB7hjAAFgAADOB7mNB7ljAAGoAADOAABkAAEiB7uNB7tFB7sDAAACAAEiAAD-AAA6AAFIAAASB9BjB9ATB8RRB8IDB73hAAA-B75HAACaB8HJB8CNB79FAAGAB7_VAAAMB8BlAACUAADcB8ElAACUB8GBAABEAABqAAFIB8KlAACUB8QHB8NBAABIB8PhAAA-AADeAAFwB8hBB8ghB8VHAABIB8bVB8YDAAAuB8alAABWAAFwB8dDAAAuB8flAABWAAFwAAECB8_JB8-DB8vlB8qNB8nFAAG6B8pVAAGwAABcB8uFB8tVAAAaAAA6AAAmB83FB82HB8zNAACgB81VAAAaAAA6AACCB89NB88HB87VAAGyAABcAACCAAAmAAHqAAASAACqAADKCD-nCBDjB-gLB9HPAADKB93XB9KTAADOB9MRAABAB9gBB9PhAABYB9RDAAEYB9ZVB9UNAAGaB9YHB9XlAACAAABoAAAoB9fFB9cJAABCB9eNAAH0AAAMAAAaB9sVB9jNAAGaB9rDB9mhAABYB9qlB9pHAABeAAEwAABoAABEB92DB9vhAABYB91FB90HB9zlAABeAABoAAEwAABcAABEB95JAABCB-fRB-MBB99DAAEYB-FNB-AFAAH0B-CTAAE4B-EVAAESAAAaB-HTAAE4B-LVB-KFAABcAAFkAAA6B-WVB-PNAAESB-TDB-SFAAEaAABkB-VTAAE4AAEiB-YTAAE4B-eDB-dFB-cNAAACAAA6AAD-AAEiAAASB_wTB-jXAADOB_RPB-mJAAA4B-6DB-pBAAEYB-zNB-sVAAIIB-uhAABYB-ylB-xHAABeAAB2AAB-B-5FB-2RAAE4B-4VAAAaAAAMAABkB_INB-9hAABYB_HlB_AVAAFuB_GHB_DFAABOB_FBAACAAAAAAAAoAAB-B_QBB_LhAABYB_PHB_OlAACAAAB-AAAoAAAAB_TRAAE4B_lBB_WDAAEYB_YhAABYB_kJB_fFB_eHB_dlAACAAAG2AAAoB_jHB_ilAACAAAG2AAAoAAASB_vDB_uJB_phAABYB_tHB_slAABeAAG2AAG0AAASAAHqCAaBB_zDAAEYCAHFB_2hAABYCAAJB_5PAAA4B__XB_8VAAF8B_-NAABkAAAWAACqCAGRCAFlCAEHAACAAAAoAAB-AAAICAZHCAKlAACACAUJCANPAAA4CATXCASNCARVAAF-AAAaAAACAACqCAYRCAXhAABYAAB-AAAIAAAoCA4JCAjRCAehAABYCAgXAABACAiPAAA4AACqCAlPAAA4CA3DCA2HCA1XCAuVCArlAABeCAthAABYAABoCA0FCAxhAABYCAzlAABeAABoAABcAACqAAEwAABECBCRCBBDCA8hAABYCBAlCA_HAABeAAB2AAB-AAAAAAAICBFhAABYCCFBCCElCBJHAACACCDDCBiLCBVTCBOJAAAACBQRAABECBSPAADkCBUXAADmAAASCBXJAAAACBhRCBaPAADkCBeVCBdXAABAAAEWCBgXAABAAAEWAAA-CB0TCBlXAADmCBzJCBuNCBpFAABkCBrRAABECBtPAAA4AAG4CBwRAABECByPAAA4AAG4AAA0CCCJCCBRCB4XAABACB-NCB7FAABkCB9PAAA4AACqCCAPAAA4AACqAAA-AAA0AAAoAABmCD9DCDSLCCxTCCQXCCLPAACqCCPHCCOlAABuAABmAAGkCCeFCCTNAAACCCbPCCaHCCXJAAA4CCZlAAFwAABmAAGkCCdVAAAaAAA6CCkPCCjHCCilAAFwAABmAAGkCCsRCCnJAAAICCrNCCqVAAAWAAD-AABkCCwVCCvNAAAWAAAmAABcCDRRCDGVCC1XAABACC_JCC4FAAHGCC-HCC7PAAA4CC9NAAAMAAHEAAGkCDFHCDEPCDDlAAFwAABmAAEWAAGkCDQFCDJNAAACCDPJCDMPAAA4CDOXAABAAAA6AAAyAADUAAA-CD8JCDxRCDmNCDXXAABACDZVAAAMCDhFCDgHCDdPAAA4CDfTAAGAAACqAAGkCDlTCDkPAAA4AAGMAADUCDwFCDpXAABACDrPAAA4CDvTCDuVAAAaAAA6AACqAACwCD7TCD6HCD5lCD2XAABuCD4PAAA4AAG4AABmAAGkAAA-AAA0AAAuCHQjCFVhCFCPCEVXCEETAAD8CEGLAAImCEIJAAA4CESBCEPFCEMNAAAwCEOVAAF8AAAWCERRAABAAAAICEURAABAAAAICEXLAAImCFBTCEuDCElNCEcFAAD6CEeVAAD4CEgBAAAuCEkHCEjRAAA-AABcAAGECEnBAAAuCEpJAAA4CEtVCEsFAAAaAABkAAB4CE4VCExNAAD4CE3FCE0BAADUCE2JAAA4AAAAAAACCFAFCE7JAAA4CE_BCE-NAAAwAAB4AAAAAAE6AAAiCFMXCFFTAAD8CFHRAABACFLJCFKLAAA0AAGGAAIWCFUTCFTLCFQJAAA0CFSRAAA-AAASAAGGAAAiCGfXCF4PCFZJAAA4CF3LCFcTAACqCFqDCFflAAC2CFhBAADkCFlVCFkRAABAAABoCFpNCFoFAAACAAHgAAHiCF2BCFxFCFuNAAAwCFwVAAF8AAIwCF1VCF0NAAA6AAIqAAAaAADoAACECGeJCGdLCF8TAAIaCGUBCGHVCGARAABACGGlCGDHAABsCGFDAAAAAAAoAABoCGNlCGKHAABsCGMDAAAAAAAoCGTNCGQFAABkCGSDAAAAAAAaAAA8CGWRAABACGcDCGblCGaHAABeAAEwAABoAABEAAGGAAFICG7PCGiJAAA4CG6LCGrDCGmlAAC2CGqTCGpRAAA2AAECAAAiCG5TCG2NCGvlAAC2CG1BCGyFAAAwCG0VAAAWAAE6AADoCG4RAAA2AAECAAAiAACECHPLCHOTCHNJCHCDCHBRAAAIAAECCHMBCHHFCHGRAAAIAAECCHLVCHKNAAAWAAE2AAE6AADoAAFIAAAiAAGGAAB8CdzdCUsLCOdTCKWDCIxXCHYHAAAOCHaPAACqCIahCH1BCHeRAABECHgJAAAACHijAAAuCHsNCHlFAAACCHnVAAAWCHplAADGCHrnAADiAADgCH0VCHvFAAAaCHxlAADGCHznAADiAABOAAAMCH9JCH4jAAA0CH6RAAAICH8lAAFUAAF6CILjCIARAAA-CIGVCIDNAAAWCIFFAAAaAABkCIKFCIJNAAACAAAMAABcCIZlCIORAAFsCIUFCIRNAAACCITVAAAaAAAMCIYNCIXVAAAWAABcAABkAAF6CIwjCItJCIeRAAAICIoVCIhNAAAWCIjFAAAaCIllAAC4CInBAAAAAABqCIqlAAC4CIsBAAAAAABqCIvnAADOAAFIAAAqCJ3PCJKjCI1lAAC2CI_RCI4JAAAICI6BAABECI8HAADaCI-hAAA-AABqCJBHAADaCJHhCJEBAAAuCJGnAADKAACCCJJnAADKAAECCJMHAADaCJ2hCJlBCJQRAABECJSJAAAACJcNCJVFAAACCJXVAAAWCJZlAADECJbnAADeAADcCJkVCJfFAAAaCJhlAADECJjnAADeAADYAAAMCJ1lCJoRAAF4CJqJAAFSCJwFCJtNAAACCJvVAAAaAAAMCJ0NCJzVAAAWAABcAABkAAF6AAAqCKHJCJ6BAAAACJ8RAAAICKCFCJ_NAAACCKBVAAAaAAA6CKGNCKFVAAAWAABcAAAmCKVRCKKBAABECKQVCKNFAAAaCKPNAAAWAABkCKUNCKTFAAACAAD-AAA6AAASCMijCLLPCKaXAACqCKclAAC2CK0RCKfJAAAICKzBCKqNCKjVAAAWCKlFAAE0CKnnAADKCKpHAAHwAADcCKyFCKtVAABcCKvhAAA-CKxnAADKAAFAAAC6AAAcCK2nAADKCLKHCLBFCLABCK7JAAAGCK9NAAAECK_VAADSAAAMAAAcCLJVCLGJCLFhAAA0AAECCLINAAAWAAC6AACuAADICMDXCLqJCLPRAAAICLdVCLSNAAAWCLcBCLVFAAFMCLXlAAC4CLZnAADOCLbHAAFQAABOAAAcCLpBCLglAAC4CLoFCLjNAABkCLlnAADOCLnHAAFQAAFOAACuAAAcCLsnAADOCLulAAC4CMCHCL5FCL4BCLzNAADQCL1RAAEMCL3VAADWAAAMAAAcCMBNCL-RCL9hAAA-AAFICMAVAAAWAACuAAC6AADMCMTJCMGRAAAICMOFCMNBCMKNAABkCMMVAAFMAAA6AAAcCMSVCMRNAAAWAAFKAACuCMdFCMcRCMbBCMYVAABcCMaNAAE0AAA6AAAcAAASCMhNCMgVAAAWAAEyAAC6COcBCNtFCNGHCMvXCMoNAADQCMqVAADWCMsRAAEMCMuJAAFQAAAMCM5PCMyNAAAECM0JAAAGCM2RAAHwCM4VAADSAAAMCM_RCM8VAABcCM-NAAE0AAA6CNFJCNCNAABkCNEVAAFMAAA6AAASCNshCNrlCNUPCNLXAACqCNNNAADACNPJAAFSCNRRAAF4CNTVAAC8AAAMCNeXCNXJAAFUCNZRAAFsCNbNAADCCNdVAAC-AAAMCNkJCNhNAABkCNjVAAFMAAA6CNqRCNnNAAE0CNpVAABcAAA6AAASAABeAAAqCODRCNwJAAAICOChCN3PCN0HAAHwCN2lAAF4AABeCN9XCN6HAAEMCN8lAAFsAABeCOBNCOAVAAAWAAEyAAC6AAAqCObhCOWJCOLXCOIHAAFQCOKlAAFUAABeCORPCOOHAAAGCOQlAAFSAABeCOVNCOUVAAAWAACuAAFKCOaNCOZVAAAWAACuAAC6AAAqAAAcCSJDCQkjCPZPCOilAAC2CPYRCOzXCOmBAAHqCOoJAAASCOuVCOrNAAA6COtFAACeAABkCOyFCOxNAAACAAAYAAEICO1HAADaCPFhCO4JAAA0CO6BAAAuCPAFCO9NAAACCO_VAAFgAAAYCPENCPDVAAGoAAEIAABkCPXBCPQVCPJFAABcCPLJAAAACPNNAAEQCPPnAADKAAHoCPWFCPTJAAAACPVNAAACAAAYAAIgAABqAAAUCPzJCPyRCPlXCPeHAAHmCPghAAA0CPiBAAAACPklAAFoAABqCPnBAAAACPtFCPqNAAACCPsVAAHGAAA6CPxNCPwVAAAMAAEIAAIoAAAUCQjXCQWVCQBHCP4FAADWCP6nAAHMCQAhCP9BAAAuCP_NAAEEAABkAAFICQVRCQKhCQFBAAAuCQHNAAGoCQJFAAFgAABkCQUnCQNBAAEKCQPNAAGaCQTFCQSlAAHQAABqAABkAAFIAAAUCQiRCQdBCQanAAEKCQchAAAuAAFICQhFCQgNAAACAAAYAAEIAAAUAAAeCSIhCRHPCQoHAADaCQyBCQxRCQsXAAHqCQuJAAAACQwnAADeAADOAAAUCRGRCRFlCQ2JAAFSCQ4XAAFsCQ-FCQ7NAAACCQ9VAAHuAAAYCRENCRDVCRCnAAGgAADOAAEIAABkAAF6AAAUCR1XCR0RCRhVCRUHCRNFAADWCRPBAAEMCRRJAAHmCRTNAAEEAABkCReBCRXFAABcCRZNAAEQCRblAAFsCRdnAAECAABOCRglAAFsAAF6CRjlAAFsCRtHCRmJAAHmCRsNCRpBAAEMCRrFAAACAAEIAAAYCRvnAAECCRzNCRyFAAACAAHUAAHSAAAUCSHJCR4BAAAACSAFCR7NAAACCR_VCR-RAAHGAAAUAAA6CSGVCSFNCSERAAAMAAAUAAIoAAEIAAAeAAAqCUrBCUqRCTRXCSOHAAEMCTMjCSfPCSSJAAASCSaNCSVhAAG4CSXVAAA6CSZFAAAmAAAaCSeFCSdVAABcAAAYAAC6CS1JCSihAAA0CSsVCSlNAAAMCSnFAABcCSplAAFoCSrnAAFqAABOCS0FCSvNAABkCSxlAAFoCSznAAFqAABGAAAaCTDVCS8nCS5NAAGaCS7FAABcAAC6CTChCS_FAABcCTBNAAGoAAC6AAFICTLFCTKNCTHhAACwCTJnAAHsAAFIAAAYAAAaCTQhCTPlAAFsAABeAAAqCUXPCT2jCTVlAAC2CTnFCTeNCTZHAAAECTbJAABkCTdnAADKAAByCTkJCThHAAAGCTjnAADKAAByCTmVAABcAAAYCT1VCTuJCTrHAAAGCTtnAADKAAByCT0NCTxHAABaCTznAADKAAByAAC6AAAaCUEHCT5JAAAGCT_NCT8FAAAECT-VAABaAAAaCUDVCUCFAABcAAC6AAAYCUWlCUVhCUIJAAFSCUOFCULNAADACUNVAABcAAAYCUUNCUTVCUSnAAGgAADOAAAaAAC6AAAqAABeCUpJCUkNCUfjCUcFAABkCUeVAAAMAAAaCUhFAABkCUjVAAAMAAAaCUoVCUnFAABcAAFkAAA6AAAeAAAUAAAcCdyJCZ3PCXaNCWHBCUyHAAAGCVchCU1FAABkCVRTCVAjCU5XAAEWCU7VAAAyCU9RAAA-CU_DAAAuAACuCVIXCVDDAAEiCVFRAAASCVHVAAA6AACuCVKlAAFSCVQDCVNVAAAsCVPnAAFIAADcAABeCVbRCVUXAAASCVWlAAFSCVYVAAAMCVanAAFIAADcAAAUCVyRCVfFAABkCVhVAAAMCVrTCVqjCVlXAAASCVnlAAGICVpnAAIQAADcAAAqCVxjCVwDCVvlAAH6AAIgAAAaAAAqCWGTCWFjCV6VCV3XAAA6CV5nAAIIAAECCV8FAABkCWAXCV_DAAEiAACuCWElCWDDAAH6AACuAAH-AAAqAAAUCW7RCWihCWLXAAASCWNVAAAMCWXTCWQjAAA-CWWDCWTHAAAKCWVlAAFSAAF6AAAcCWhFCWalAAFSCWgDCWdjAAHyCWfHAAAEAAF6AAAcAAEICWsHCWlFAAAECWrDCWoTAAAKCWqVAAAMAAEIAAAcCW6jCWxTCWwlAAGIAABqCWzVAAAMCW5FCW4DCW3lAAFiAABqAAAcAAEIAAAqCXZTCXYDCXFHCXAXAAAOCXCFAAAECXEVAADyAABcCXPhCXMjCXJVAAAyCXLFAAHyAABcCXOlAAFSAAF6CXXlCXWjCXTVAAFuCXVFAAFiAABcAAAqAABqAAAcAAAUCZCBCYPRCXeXAAASCYAjCXvTCXiDAABECXuFCXlVAABcCXnhAAA-CXpHAAAGCXrlAAGICXtnAAIQAAG-AAACCXxHAAAGCX7DCX0hAAAuCX6VCX3FAABcCX5lAAH6AAH8AAAWCX_FCX-VAABcAAAWAAACCYCHAAAGCYGlCYFhAAFSAAAqCYOFCYJVAABcCYNnCYMhAAFIAAAqAAGUAAGQCYrhCYqTCYfDCYUXAAEiCYWjAAAuCYeVCYZHAAAGCYbFAAAaCYdlAAFSAAGQAAFECYpVCYoFCYjHAAAGCYljAADUCYnlAAFSAABeAAACAAFEAAAUCZBVCYuHAAAGCZAjCY_TCY2XCYzFAAD-CY1DAAEiAAACCY6FCY5nAAIKAAECCY-DCY9lAAH6AAH8AAACAAAUAAAqAAFECZuRCZZhCZGXAAASCZYFCZPjCZKTAAA-CZOVCZNDAAFgAAAcAAAWCZRlAAFSCZTnAAFICZXVCZWHAAHOAAF6AAGUAAFCCZtjCZiTCZhDCZeHAAAKCZglAAGIAABqAAAcCZsFCZrVCZmHAAHOCZqDCZplAAIiAABqAAAcAAAWAAFCAAAqCZ2FCZ1DCZ0TCZzVAAAaAAFEAAAUAAAcAAFCCczXCbqnCa1TCaUDCZ9HAAAOCaRhCaABAADiCaCjAADOCaERAAECCaMFCaHVAAAaCaLNCaKlAAIyAAF6AAFECaQNCaPVAAFAAABcAAFCCaTjAADOAAAqCaWjAADOCa0BCadRCaaHAAEMCachAAECAAAqCavVCakHCahFAADWCajNAAFyAAACCaoNCanhAAFAAAAqCauFCathCaslAAC-AABeAAAqAAACCazFCayNAABkAAFEAACuAAAcCbpRCbOBCa5HAAEMCa7hAAECCbBFCa-NAABkCbAVAABcAAAWCbJNCbEVAAAMCbIjCbHDAAEKAAAaAAAqCbNjCbMDAAEKAAACAAAqCbiFCbRhAAECCbXHCbUVAADWCbWNAAHIAAAWCbhjCbgDCbflCbcNAAHKCbeVAAHQAAAWAABqAAAcAAAqCbkhAAECCboNCbnVAAAMAAEIAAFCAAAUCcyjCcXDCcCTCcBhCbwlAAC4CbyBAAAuCb6FCb1VAAAaCb3NAAHyCb5RAAA-AAFECcANCb9RAAA-Cb_VAAAyAABcAAFCAAIeCcWRCcNFCcIVCcHhAAFgAAIeCcMNCcLhAAHyAAIeAAAWCcVhCcQBAAAuCcUNCcTVAAAMAAEIAAFCAAIeAAAUCcxBCcgRCcbHAAEMCcflCcehAAFsAAIeAAFwCcwTCcrVCcmFCclhAADUAAIeCcqNCcphAAAyAAIeAAACCcvNCcuFAABkAACuAAFEAAAUAAAcAADKCdxRCdONCdNTCdGDCc_jCc6FAAGACc8BAABECc-VAAAMAAGKCdBBAABECdDFAAGACdFVAAAMAAGKCdMBCdJVAAAMCdLFAABkAACeAAAcAACqCdwTCdfjCdYDCdTBAABECdXFCdWVAAAaAAA6AAFCCdeFCddVCdcBAABcAAAcAAA6AAACCdvnCdoBCdjDAABECdnFCdmVAABcAAA6AAACCduFCdtDCdsVAAAaAAA6AAAcAAFCAADKAACqAAE-AABMCljjChwLCfvTCe0lCd5PAAC2Cd7XAAC4CeVJCeIDCd_BAAAACeBRAAAICeFFCeEHAABeAABICeHHAABeAABICeKRAAAICeQFCePBCeOHAABsAAAoAAAcCeUVCeTNAAAWAAFKAACuCelFCekRCedBCeaVAABcCecNAAE0AAA6CejDCegVAAAaCeiNAAACAAA6AAAcAAASCezRCeuDCepBAABECetVCesNAAAWAABkAAD-CeyVCexNAAAWAAC6AAEyAAASCfuhCe3RAAA-Ce5JAAA0CfbFCfKBCe9DAAAuCfDPCfAXAACqCfCnAADKAAFYCfJnCfGNAACwCfIVAADUAAAMAAAkCfUnCfTDCfONAAACCfQPAADKCfSVAAAaAAAMAAAcCfaDCfZPCfYXAACqAAFYAAAkAAAcCfpnCfkNCffVAAAWCfjBCfiDAAAuAACuAABcCfoBCfnDAAAuAAC6AABkCftXCfsPAACqAAAkAAFYAABWCgvDCgclCfzPAAC2CgFJCf2BAAAACgERCf5XAAFoCf_FCf8NAAACCf-VAAHGAAA6CgDVCgCHAABeAABIAAEIAAAUCgbXCgaRCgTVCgKhAAFsCgSnCgNNAAGUCgPBAAEKCgRFAAHQAABkAAAkCgZnCgWBAAEKCgYHAABeAABIAAAkAAAUAAAeCguhCgfBAAAuCgtRCgiJAAA0CgoVCglNAAGoCgnFAAFgAABkCgsFCgrNAAACAAAYAAEIAAAUAABWChvRChUnCgzPAADKChFXCg2JAAFqCg-VCg5NAAGaCg9BCg8FAABcAAC6AAAcChEBChDNChCFAAHsAAAaAAAYAAAcChTJChSBChNFChKNAABkChMVAABcAAA6ChRVChQNAAAMAAFkAAAaAAAcAAAeChuXChdJChYhAAA0ChcBChblAAFoAABWAAAcChnNChmPChlBChiFAAAmChkVAAA6AAAaAAAcAAAkChtVChsFChrBAABcAAAcAAC6AAAYAAAiAAAUCliJCj9TCjADCiLXCh2lAAC4CiKhCh5BAAAuCh7PAAEWCiDNCh-RAAA-CiAVAAAyCiCFAAHyAABcCiJFCiGRAAA-CiIVAAAaAAFEAAFCAABWCijRCiOBAABECiaFCiRhAAA-CiZlCiUPAAGICiWVAAAaCiYNAAGAAAA6AABWCiiNCidVAAAMCihPCignAAIQAAGOAAGKAAFCCi_PCi0lCitNCioVAAFuCiqFAAFiCisBAAH6AABcCivBAAH6CizFCiyVAAAaAAFEAAFCCi-hCi7VCi4BAAAuCi6nAAFIAAFYCi9nAAFIAAFYAABWAAE-CjqPCjThCjERAAA-CjMVCjHNAAAyCjLBCjKFAADUAAACAAAcCjSFCjRNCjQBAABkAAAcAAFEAACuCjpBCjYRCjXlAAGIAABWCjkVCjdNCjclAAFuAABWCjjFCjgXAAD-CjinAAIKAAECAAACCjoFCjnNAABkAAFEAACuAAAcCjuXCjtnAADOAAGGCj8RCj7BCj2FCjzVAABcCj1NAABkAAA6Cj6NCj5VAAAMAACeAAACAAAcAAE-ClhRCk6FCklPCkSlCkHDCkENAAFiCkGVAAIiAAAWCkRBCkKNAABkCkMXAAASCkQnCkPHAAEAAAAoAAAiAAAcCkaBCkVXAAASCkXNAABkCkZVAABcAAAWCkkhCkjDCkeXAAASCkgNAAHyCkiVAAFgAAAWAAAcAABWCk5nCk4XCkphAAECCkxBCkwlCktHAACCCkvDAAEKAAAoAABWCk3lCk2DCk1HAABeAABIAAAcAABWAACqAAGGClMVCk9NAAAMClLDClKBClBhAAAuClJlClEPAAH6ClInClHHAABeAAEsAAGGAABWAAFCAAACClgDClfBClWXClRhAAAuClVHClUlAABeAABWAAEqClePCldHClalAABeClchAAAuAABWAAEqAACqAAEIAAAaAAAUAABMCn7nCn6hCn5lCnEHClpBAABqCmNJCmCRCltXAAECClvPAAFIClzLClyDAACcAAAcCl9FCl2VAAH-Cl8NCl7DCl6TAAGAAACqAAAcAAA6CmBNCmAVAAAMAAGKAAFCCmMDCmFPAAFICmLTCmIXAABuCmKLAACcAAE-AAAUAAAcCmzRCmQXAAECCmePCmdLCmaNCmVFAABOCmXTAAF4CmZDAAFwAAAcCmcDAAFwAAAcAABMCmqFCmpTCmoDCmjVAAAaCmnLCmmNAAACAAA6AABMAAAcAAAeCmyTCmxLCmwNCmvVAAAWAAD-AABkAABMAAAeCnDDCnCTCm3XAABuCnBPCm-NCm7FAABOCm9LAAFwAABMCnALAAFwAABMAAASAAAUAAAcCngRCnTJCnIPAAFICnKXAAECCnSBCnRDCnOLAAAACnQTAABEAACqAAAoAABICnfBCneDCnXXAAECCndLCnaPAADECncTAABEAAAeAABMAAAoAABICn4BCntJCnsDCnlPAAFICnrTCnoXAADGCnqLAAAAAAE-AAAUAAAoCn3DCn2LCnxPAADECn1TCn0XAADGAAASAAAUAABMAAAoAABIAABmAAAqAAB8C9qLC2rjCvuTCrHDCpGJCoDRAAAICoFBAAAACozXCoInAADOCoKhAAA0CocFCoNNAAACCoPVAAAaCoZlCoYZCoTdAABKCoVHAABeCoXPAACqAABaAABYCobPAACqAAGgCoqlCopZCogdAABKCooVCojNAAAWColHAABeConPAACqAAAEAABcAABYCosPAACqCoyNCoxHCowVAAAWAABcAABqAADACo9HCo8ZCo3dAABUCo5hAAA0Co7lAABeAAFsAABACpFZCpAhAAA0CpElCpDdAABKAAEMAABqAABACqIPCpJnAADKCpLXAACqCpxRCpUVCpPFAAAaCpRBAABECpTNAAAWAABkCpWBAABECpsZCphHCpalAABeCpchAAA-CpgFCpfNAAACAAFAAAC-CpnFCpkNAAACCpmhAAA-AAFACprdCpqlAACUAADcAADWCpwFCpvNAAACAAF-AAF8Cp_VCp-hCp1FAAAaCp3BAAAuCp7HCp6NAAAWAABkCp9NAAAWAABkAAECCqHNCqCFAAACCqGBCqFhAAAuAAECAABcAAAMCqmNCqLFAAACCqXRCqOhAAA-CqWnCqRXAADOCqTBAABECqVVAAAWAAD-AAFICqlXCqanAADOCqkhCqdBAAAuCqhHCqgVAAAWAABcCqjVAAAWAABcAAFIAAASCqwBCqpRAABECqvXCqsnAADOCquhAAAuAAFIAAASCrGFCqzVAAAaCrFXCq2nAADOCq8HCq7hCq6RAAA-AAAMAAFICrElCrDZCrCRCrBdAACUAAAGAAAMAAA4AAEAAAA6AABkCs3PCrKnAADKCrMXAACqCsGRCrvVCrQhAAA-CrgBCrTFAABcCrVJAAAICrfZCrcdCrZHAABICrblAACUAABwCreNAAAWAAIqAABYCruZCrtdCrklAACUCrsHCrnFAACoCrpJAAAICrrNAAAWAABkAABqAADoAAAcCsFFCryhAAA-CsEZCr9dCr2lAACUCr8HCr5NAAEuCr7JAAAIAAFAAABwCsDBCsAJAAAICsCNAAE0AAFAAADoAABYAACiCs2ZCs1hCsedCsLlAABWCsdHCsUFCsPNAAEgCsRVAAIOCsTJAAA0AAAMCscVCsXJAAA0CsZBAABICsbNAAAWAABkAACiAABwCsqVCspBCsiFAADUCsoHCslJAAA0CsnNAAAWAAHCAAAoAAIMCs0FCszBCsyHCsvJAAA0CsxNAACwAAAMAAAoAAIMAACOAAECAABACuLJCtcNCs7VAAAWCtRFCs-BAABkCtQZCtFdCtCHAACgCtElAABKAABwCtHhAAA0CtPHCtKRAAAICtOXCtNlAAGQAADwAAIMAAAoAAAcCtbXCtURAAAICtWhAAA0CtaZCtZnAADOAAEkAACuAACiCuKFCtfRAAAICt7XCtinAADOCtkhAAA0CtulCttZCtodAABKCtsBCtrHAABsAAAoAADoAABYCtyBCtxVAAFMAAGgCt6HCt5ZCt4dCt3VAAHeAAGgAADoAAAcAABqCuJZCuEdCuDVCuAHAAHeCuClAABKAABwAAA6CuIBCuHVAAFMAAA6AAIMAABAAADuCvTFCvSZCu5dCuchCuXHCuSVAAIOCuUNAAEgCuWRAAA-AAAMCuZRAAA-CublAABWAABwCu4nCupVCugHAAHaCuolCujXAADOCulBAAICCunRAACUAAASAABwCu1NCu0lCutBAAGSCuvHAAEcCuxRAACUCuzXAADOAAASAAFSCu3XAADOAAA6AAFICvRBCvChCu9RAAA-Cu_VAADUCvBNAACwAAAMCvMRCvFNAAE0CvHVAABcCvLXCvKnAADOAAFIAAA6CvQXCvPnAADOAAFIAAASAAH4AAA4CvtNCvWVAAAWCvsXCvZnAADOCvrZCvqhCvldCvelAABWCvkHCvhBAABICvjRAAA-AABcAABwCvpHCvoRAAA-AAE8AAAoAAFIAAA4AACiAADuCzGDCzFXCw4PCvznAADKCwbRCv2hAAG4Cv4BAAHqCwaZCv7JAAASCwPNCwGHCv_FAAACCwBdAAHkCwDVAAA6CwFlAABeAAHgCwIFAAACCwKVAAA6CwOdCwNlAAG8AABqAAEqCwVdCwSHAAHkCwUlAAG8AABqCwZVCwYFAACeAABkAAIwAABYCw3hCweBAAAuCwmFCwhJAAA0CwjNAAACCwlVAACeAAAMCwuHCwpJAAA0CwtVCwsNAAA6AABkAABcCw2ZCw1VCwyJAAA0Cw0NAAA6AABkAABcAAAUAAEoCyUJCxpNCw8BAAAACxURCw_VAAAMCxBFAAACCxTZCxMdCxFnAABiCxHlAABKCxJHAABUCxLhAAA0AABqCxOhAAA0CxSHCxRlAABeAAHgAAEqAAEICxgHCxXFAAACCxZhAAA0CxfZCxcdAABUCxelAABeAABoAAAUCxihAAA0CxolCxnZCxmdAABKAAEwAAAUAABqCxrBAAAACyBHCyAVCxvhAAA0Cx3nCxydAAHMCx0lAABeCx2RAAFqAABoCx_ZCx6lAABeCx-FCx9RAAHGAAEoAADAAABYAADqCyNRCyGFCyFVAAHGAADqCyMlCyLdCyKZAABKAAAwAAAEAACyCyTlCySdCyRZAABKAAAUAAEwAACGCzERCynNCyenCyZBAAEKCybVAAGaCydFAAACAAIYCymhCyhBAAAuCyjFAAACCylVAAGoAAIYAAFICzDVCyuBCyrnAAEKCythAAAuAAFICzCFCyxhAAFgCy5HCy4nCy1dAAGECy3lAABeAAFSAAFICzBZCzAlCy_dCy-nAAFYAAFIAAAGAABqAAA4AABkAADqAAIUAACsC2qXC0XPCz4RCzLnAADKCzNhAAG4Cz3ZCzmdCzRlAAG8CzlHCzcFCzVNAAFaCzXVAACoCzZBAABICzbJAAASAAAsCzkVCzfJAAASCzhBAABICzjNAAA6AABkAAAaAABwCz2BCzvFCzqJAAASCzsNAAAmCzuVAABcAAIwCz1VCzyJAAASCz0NAAA6AAIqAAAaAADoAABYC0WBCz7nAADKC0VhC0EFCz_NAACwC0BJAAA0C0DVAAGMAAAMC0UZC0NHC0IJAAA0C0MNC0LVAAA6AAAaAAGAC0TVC0QJAAA0C0SNAAA6AAGAAAAaAAAUAAEoAABEC1tJC08NC0xRC0cnAAFqC0ehAAA0C0kBC0hFAABkC0jVAAAMAAAaC0wZC0vdC0olAABKC0uHC0rFAACgC0tVAAAMAAAaAABqAADoAAAcC07BC00FAABkC06VC03nAAGaC05hAAA0AAEoAAAaAABEC1WdC1NZC1AlAABKC1CnAABiC1MHC1LFC1IRC1HVAACoAADqC1KhAAA0AAEoAADuAABwC1VFC1URC1RnAAFqC1ThAAA0AABYAAAUAADuC1sVC1rFC1iRC1bBAABcC1dhAAA0C1hHC1gnAAFqAADoAAAoC1qHC1lhAAA0C1pBC1olAABsAABoAABEAAAoAADsAABgC2pRC2WNC17nC1yVAAGaC12BC11FAAHsAAAaC16dC15ZAAFYAAAcAAH4C2VhC2IBC1_FAACwC2FHC2EZC2DVAAGoAAAaAAA4C2HVAAGoAAAaC2UZC2TdC2MVAAGoC2SFC2PHAAEgC2RlAABWAABwAAAaAAH4AAAcAAFIC2oFC2nVC2aBAABcC2mdC2lZC2eHAACoC2klC2hhAABWC2jnAAFYAAFIAABwAAAcAAH4AADqAADuAAIUAACsC7JTC5UDC3XJC2wBAAAAC2yRAAAIC3KXC3JnC24HC23lAAByAACYC26hAAFGC3IlC29PAACqC3DNC3AFAAACC3CVAAAWAABcC3HFC3GVAAAaAAGuAAGsAABqAAEeC3WhC3VZC3QdC3PlAABWAACYC3UlC3THAACcAAEMAABmAABAAAIAC4XPC3aXAACqC4CRC3dBAABEC3nVC3mlC3lnC3iNAAAWC3kFAAAaAABkAAEeAACYC31ZC30nC3rhAAI0C3zlC3uHAAFwC3yFC3xNAAACAAF0AAF2AACYAAEeC4BhC38dC37lC36nAAI0AAEeAACYC4AFC3_NAAACAAB0AACMAAAqC4WhC4VnC4UlC4NNC4IFAAACC4KBAADeC4MVAAAWAABcC4TVC4QBAADeC4SFAAAaAABkAAAMAACYAAEeAAIAC5ThC44NC43nC4mXC4llC4eHAAByC4gBAADiC4kdC4jZAABWAAA4AAAGAACYC42RC4pBAABEC41ZC4wdC4tFAAACC4vVAAAWAAD-C4yFAAACC40VAAAWAAD-AAA4AAASAAEeC5SZC49dC48lAABWAACYC5RlC5GBC5FnC5CXAADiC5ERAABEAAASAAB8C5QFC5JVAAAaC5PXC5OnC5NHAAByAAAGAAB8AAA6AABkAABmAAA4AAISC7IlC7HnC6QhC5lXC5aPAACqC5cJAAFGC5kZC5fdAABWC5jHC5iBAABqAAH4AAAoAAA4C5xPC5oRAAI0C5wZC5rdAABWC5vBC5uHAABqAAAoAAIMAABAC6LFC6ARC55BC52VAABcC54NAAE0AAA6C57JAAAIC5_ZC5-dAABWAAH4AAAcC6KZC6DdAABWC6JBC6IJC6HHAABqAAAoAAASAAIMAABAC6PVC6ONAAAWAADuAACiC7GBC6vFC6eJC6VRAAAIC6dXC6YVAAFMC6aPAACqC6cNAABkAAGuAAIAC6qRC6hNAAE0C6nXC6kHAACCC6mPAACqAAISC6pVAABcAAF0C6uXC6tPAACqAAISAAIAC67PC6yXAACqC66VC65RC62JAAAIC64NAAAWAAHyAAIAAACiC7FNC6-VAAAWC7EXC7DRC7CJAAAIAAISAAFgAACiAADuAAAuAAEeAACYC9pXC8oRC7_PC7-nC79lC7oBC7RHAACCC7TDAAHqC7VJAAASC7fFC7YNAAAmC7aVAABcC7eZC7ddAAFYAAAoAAAYC7nVC7iNAAA6C7mZC7ldAAFYAAAoAAC6AAAaC7qhAAECC78DC71VC7uHAAFwC7wJAAASC7yFAACeC70NAAA6AABkC77ZC74dAAFYC76HAAFwAAGkAAAqAAAuAACYAAEeC8nnC8mlC8DhAAECC8XVC8OBC8HFAABcC8NJC8KNAAAMC8MDAAAAAADuAAISC8WDC8VJC8SFAAHGC8UNAAAMAAGsAAISAAAuC8lNC8gBC8fJC8cFAABkC8eDAAAAAAAaAAISC8kFC8jDAAACAAAuAADUAADqAACYAAEeC9CPC9BZC9AhC8_lC8-nC83BC8wHAABqC8yJAAFIC80DAADeC82dAABWAAAoC89DC86HAAFwC88dAABWAAEwAABEAAEeAACYAAA-AAAUC9oJC9nlC9mhC9RDC9QnC9JHAACcC9LBAAAAC9PdC9OZAABWAAAUAAEwAAEeC9lZC9UdAABWC9cNC9bnC9aBC9ZHAABqAAAoAABEAAB8C9kVC9jFC9iHC9hnAADcAAB8AAAoAADsAABgAAAUAAA-AACYAAIUAACsDKCPDD5XDAuJC_NnC9wRAAASC-YTC9zjAADOC-HDC92BAAEiC-GlC95HAAByC97hAAFIC-BNC9-FAAFkC-AVAAA6AABcC-FFC-EVAAAaAAGoAACwAACYC-XlC-KhAAFIC-WBC-RVC-OFAAD-C-QNAAA6AAACC-VFC-UNAABkAAGoAAFgAAAuAACYC-4BC-pVC-chAAFIC-oZC-fdAAAkC-nlC-iHAAEAC-kFAAD-C-mNAAA6AAEsAABoAAAUC-3ZC-sdAAAkC-uhAAFIC-2lC-xHAAEAC-1FC-0NAABkAAAWAAEqAABoAAAUC_MZC-7hAAFIC-9dAAAkC_LlC_KHC_FFC_CNAABOC_EVAADcAAAWC_JVC_INAAA6AAE0AABcAAEwAABoAAAUDAtjC_QRAAASDAITC_ThAAEWC_jDC_cNC_XFAAFkC_ZVAAA6C_bBAAEiAABcC_eBAAEiC_iFC_hVAAAaAAEmAAGqC_3VC_qBC_nFAAD-C_pNAAA6AAACC_2ZC_1dC_uNAAA6C_0FC_xHAAHYC_zlAAHWAABqAAACAADoAAAcDAHFDAGZC_9BC_8NAABkAAEmDAFdDAENDABHAACgDADlAAHWAABqAAEQAADoAABYAAEkDAcBDAbhDAMDAAAuDAWVDAPFAAD-DATHDASNAAA6AAACDAVNAAA6AAACDAaFDAZNAABkAAAWAAAaAAEoDAsDDArhDAkFDAhNAAHyDAjVAAIuAAAWDAqZDApNDAoVAAA6AABcAAE0AAAUAAEoAABEAAEeDDKjDB3DDBITDAznAADODBHhDA2BAAAuDA-FDA5VAAAaDA7RAAA-DA9NAAFkAAAMDBGZDBBRAAA-DBFNDBEVAAA6AABcAABkAABMAAFWDB2RDBPBDBMhAAAuDBOnAAEKAAFWDBjHDBeFDBXhDBUVAAFgDBWNAAFeAAAWDBdnDBadAAHMDBclAABeAAB-AAFWDBiNDBhVAAA6AAFMAABkDB1ZDB0dDBxhDBsNDBpVAAA6DBrFAAFeAAFMDBwFDBvVAAFgAAAWAABkDBznAAFYAAFWAAB2AABMAAAIDDJBDCyRDCVhDCCFDB9VAABcDB_TAAA-DCBNAAAmAAAWDCUNDCFnAAECDCNHDCMZDCJTAAA-DCLVAAA6AAAaAABMDCTdDCQTAAA-DCSVAAA6AAAaAAAoAAACDCxnDCsHDChFDCaVAABcDCgZDCddAABIDCflAACCAAB-AABMDCrNDCkVAAA6DCqZDCndAABIDCpTAADOAAAaAABMAAACDCwdDCvZAAFYAABMAAAoAAFWDDITDC9VDC2nAADODC8hDC5FAADUDC7NAAA6AAACAAFWDDHZDDEhDDDFDDCNAAHEAAAMAAHGDDGnAADOAAFWAABMAAAIAAAADD4ZDD3hDD2lDD1nDDQRAAECDDkBDDTHAABqDDdNDDWFAAGeDDcTDDZDAADiDDbVAAA6AAHGAAAIDDjTDDgDAADiDDidAABWAAAoAAAIDD0TDDzDDDoHAAByDDuFDDrNAAFkDDtVAAAaAAAMDDyNDDxVAAA6AABcAABkAAAAAAAIAAEeAACYAAA0AABMDKBTDIkjDGPVDFQRDEpJDEANAAAMDEYFDEDBAABcDEPHDEGhAAA-DEInAAIQDEKDAAAaDEOZDENdAACoAADoAAAcDERDAAAaDEXZDEWdDEVlAACUAABwAAAoAAAcDEoDDEbBAABEDEdhAAA-DEnZDEidDEhnAAAkAAGqDEmHDEllAABeAAGCAAEsAAFCAAACDE9DDEshAAA-DE8nDEzHDEwlAABeDEydAAHMAAB-DE1BAABEDE7lDE4NAAHSDE6FAAAaAABkAABqAAFWDFPBDFAhAAA-DFOnDFHHDFEFAABcDFGNAAIIAAACDFNlDFKNAAHSDFMFAABcAAACAABwAAFWAAAADGOJDFxnDFUNAAIIDFiFDFXBAAIKDFdHDFaDAAAaDFcdAAHaAAIMDFhdDFgZAAAkAABAAAEMDFwBDFvDDFmhAAAuDFuZDFpdAAAkDFtHDFslAABeAAFsAAEsAABAAAACAAH2DGNhDF6BDF1DAAAuDF3FAADUDF5NAAAyAAACDGMZDF9NAAAyDGLFDGEHDGBDAAAaDGDdAAIOAAIMDGGDAAAaDGKdDGJlAABWAABwAAAoAAH2AABAAAECAAFmDHrRDG8DDGTBAABEDGpJDGoNDGXFAAGADGnZDGgdDGbnAAAkDGdlAACUDGfHAACaAADcDGmHDGjhAAA-DGllAABeAAC-AADWAAF8AACmDGxdDGwZDGtlAACUDGvHAACaAAFcAABMDG7NDG6HDG1hAAA-DG5ZDG4lAABeAAB-AABMAAB2AAB6DHUdDHLZDHAlAACUDHKHDHHJDHGFDHFNAACgAACmAACiDHJBAABIAAAAAABwDHTJDHSFDHPnAAIQDHRhAAA-AABYAACiAABMDHqFDHpNDHgJDHZBAABkDHbhAAA-DHfHDHenAAIQAADoAAAoDHihAAA-DHoHDHnnDHmlAABOAAB-AACEAAAoAAB6AACODIjNDISFDIRJDH-hDHxBAABkDH9ZDH6dDH1nAAAkDH3lAABWDH5HAACgAACCDH8DAAHyAAIMAABADIQZDIHdDICHAACgDIGlDIFnAAAkAAECAAFsDIJBAABkDIPDDIOHDINlAABeAAFsAAEMAAIMAABAAAFmDIiDDIhBDIWhAAAuDIgnDIfZDIadAAD0DIelDIdHAABeAADWAAFsAABAAAECAABcAACiAACmDKAnDJVJDJUlDIphAAFIDJBVDI0BDIzRDIuNAAAMDIwFAABcDIyDAABEAAACAAIADJAZDI_DDI4FAAAaDI-NDI7HAABGDI9RAAAMAAIAAACwAAAuAAAqDJTNDJMFDJFBAABkDJLZDJIdAAAkDJKHAABOAAGkAAAqDJSBDJRDDJQRAABEAAIAAACiAAF2AACmAACYDJ_lDJwNDJvhDJuRDJjBDJcHAABqDJeDAABEDJgFAAGeDJiVAAGgAACiDJlVAAGgDJtZDJodAABWDJsFDJrHAABOAAB2AACKAABMAAFmAAA0DJ-VDJ5BDJ4RDJ1FAABcDJ3DAABEAAACAAFmDJ9FDJ8DAAAaAAAAAABkAACmAACYAAEeAACsAACk"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model2814
