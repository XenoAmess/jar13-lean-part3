module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1058

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1728, 1344, 1984, 1952, 2016, 1536, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 132, 136, 144, 258, 260, 264, 272, 513, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [40, 528, 544, 1040, 1056], [66], [132], [129], [68], [136], [260], [258], [513], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨49260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49344, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065049, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨153, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨938, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨1572972, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1573738, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574154, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨557145, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572953, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨774, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨2314, ⟨[(1,6), (4,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52224, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1363, ⟨[(0,6), (1,6), (0,7), (3,7), (1,8), (3,8)], [65]⟩⟩,
  .edge ⟨1632, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨13904, ⟨[(0,7), (3,7), (2,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨57504, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13059, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨53392, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37029, ⟨[(0,6), (2,6), (2,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2720, ⟨[(2,7), (4,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨1575936, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12293, ⟨[(0,6), (2,6), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨172, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨50442, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1073312, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36873, ⟨[(0,6), (4,6), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41120, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨58122, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23696, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨41738, ⟨[(1,6), (4,6), (1,8), (2,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨12336, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨27808, ⟨[(2,7), (4,7), (3,8), (4,8), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨3264, ⟨[(3,7), (4,7), (3,8), (4,8)], [136]⟩⟩,
  .edge ⟨24672, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨51539, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨26112, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨55555, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20560, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨12457, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨2572, ⟨[(2,6), (4,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨50700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨246620, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393984, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨339968, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨376924, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405507, ⟨[(0,6), (1,6), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨196611, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨395532, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨248144, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14755, ⟨[(0,6), (1,6), (2,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨245850, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395680, ⟨[(2,7), (4,7), (1,8), (4,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨393222, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨211360, ⟨[(2,7), (4,7), (1,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨209664, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1650848, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656640, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨1706240, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574560, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1574310, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2470, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨819, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨2451, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [65]⟩⟩,
  .edge ⟨1382, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨40016, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3161, ⟨[(0,6), (4,6), (0,7), (3,7), (3,8), (4,8)], [65]⟩⟩,
  .edge ⟨569436, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787968, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨591107, ⟨[(0,6), (1,6), (1,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨40972, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43520, ⟨[(2,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25862, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1740, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨37008, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21763, ⟨[(0,6), (1,6), (1,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25907, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨38492, ⟨[(2,6), (4,6), (0,7), (3,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1621, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨1074067, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3180, ⟨[(2,6), (4,6), (2,7), (3,7), (3,8), (4,8)], [68]⟩⟩,
  .edge ⟨51808, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14742, ⟨[(1,6), (2,6), (0,7), (4,7), (1,8), (4,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨1068032, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨36924, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14992, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨22979, ⟨[(0,6), (1,6), (3,7), (4,7), (1,8), (4,8), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨27078, ⟨[(1,6), (2,6), (3,7), (4,7), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨1067347, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24661, ⟨[(0,6), (2,6), (0,7), (3,7), (2,9), (3,9)], [65]⟩⟩,
  .edge ⟨50848, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13654, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨22064, ⟨[(0,7), (2,7), (2,8), (3,8), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨50745, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55856, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2617, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨196662, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨327728, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨789184, ⟨[(3,7), (4,7), (2,8), (4,8), (2,10), (3,10)], [136]⟩⟩,
  .edge ⟨604864, ⟨[(3,7), (4,7), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [136]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨610304, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨1653248, ⟨[(3,5), (4,5), (2,8), (4,8), (0,9), (2,9), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1837568, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208902, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨393267, ⟨[(0,6), (1,6), (0,7), (2,7), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨1221376, ⟨[(1,8), (2,8), (2,9), (4,9), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨1351680, ⟨[(2,9), (4,9), (2,10), (4,10)], [516]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42688, ⟨[(3,7), (4,7), (2,8), (3,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨254729, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨238345, ⟨[(0,6), (4,6), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨368649, ⟨[(0,6), (4,6), (2,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198921, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨330249, ⟨[(0,6), (4,6), (2,8), (4,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨222153, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨198089, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨329417, ⟨[(0,6), (4,6), (3,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨252160, ⟨[(3,5), (4,5), (1,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨218368, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨1150976, ⟨[(0,9), (4,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨367104, ⟨[(2,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨366272, ⟨[(3,7), (4,7), (2,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨199056, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨247184, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330384, ⟨[(0,7), (4,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1114256, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329296, ⟨[(0,7), (3,7), (2,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨20681, ⟨[(0,6), (4,6), (3,7), (4,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨1069065, ⟨[(3,5), (4,5), (0,6), (4,6), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨349696, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨559462, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨23561, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1069200, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨690432, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1181952, ⟨[(1,8), (4,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1197312, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨59654, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨39429, ⟨[(0,6), (2,6), (2,8), (4,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨561232, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨559701, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨327685, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨786636, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨806917, ⟨[(0,6), (2,6), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨1835020, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327836, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨807068, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨809616, ⟨[(0,7), (4,7), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨806960, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786528, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩,
  .edge ⟨807081, ⟨[(0,6), (4,6), (2,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨20581, ⟨[(0,6), (2,6), (2,7), (3,7), (0,9), (3,9)], [65]⟩⟩,
  .edge ⟨217952, ⟨[(2,7), (3,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨348256, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨1065068, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1266592, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1396896, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1396748, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨348364, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨566784, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨558604, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1069221, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1331205, ⟨[(3,5), (4,5), (0,6), (2,6), (0,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨565344, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨23237, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (4,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨675843, ⟨[(0,6), (1,6), (0,9), (3,9), (1,10), (3,10)], [65]⟩⟩,
  .edge ⟨807683, ⟨[(0,6), (1,6), (1,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨809481, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨449027, ⟨[(3,5), (4,5), (0,6), (1,6), (2,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821760, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819360, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310880, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1574412, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1327200, ⟨[(3,5), (4,5), (2,7), (3,7), (2,10), (4,10)], [132]⟩⟩,
  .edge ⟨1313280, ⟨[(2,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨446522, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,9), (3,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨55606, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1313030, ⟨[(1,6), (2,6), (1,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49241, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨376937, ⟨[(3,5), (4,5), (0,6), (4,6), (2,7), (3,7), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨352336, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352457, ⟨[(0,6), (4,6), (3,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨24780, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨1575520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨378512, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨50837, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,8), (3,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2709, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨38597, ⟨[(0,6), (2,6), (3,7), (4,7), (2,8), (3,8), (0,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨22021, ⟨[(0,6), (2,6), (2,8), (3,8), (0,9), (3,9)], [65]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨622736, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614405, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨57493, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819349, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨622601, ⟨[(3,5), (4,5), (0,6), (4,6), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1586697, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590025, ⟨[(0,6), (4,6), (3,7), (4,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨617104, ⟨[(0,7), (4,7), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨196762, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨1075712, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨616969, ⟨[(0,6), (4,6), (2,8), (4,8), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨14857, ⟨[(0,6), (4,6), (2,8), (4,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨27328, ⟨[(3,7), (4,7), (2,8), (4,8), (2,9), (3,9)], [136]⟩⟩,
  .edge ⟨51797, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨625157, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1482, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨690694, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (1,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679942, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨1073164, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨657856, ⟨[(3,7), (4,7), (1,8), (4,8), (1,10), (3,10)], [136]⟩⟩,
  .edge ⟨667734, ⟨[(1,6), (2,6), (0,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨12444, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨655462, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨212074, ⟨[(1,6), (4,6), (2,7), (3,7), (3,8), (4,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602208, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨41017, ⟨[(0,6), (4,6), (0,7), (2,7), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180576, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1575509, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1587792, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,9), (2,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨406864, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨330844, ⟨[(2,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨408666, ⟨[(1,6), (4,6), (0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1326160, ⟨[(0,7), (3,7), (3,8), (4,8), (0,9), (2,9), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨753754, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786517, ⟨[(0,6), (2,6), (0,7), (3,7), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨624950, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (1,8), (4,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨821510, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨327849, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨589904, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1327189, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,10), (4,10)], [65]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394700, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨1310732, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1347589, ⟨[(0,6), (2,6), (0,9), (4,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨406985, ⟨[(0,6), (4,6), (3,7), (4,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨407817, ⟨[(0,6), (4,6), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [65]⟩⟩,
  .edge ⟨789516, ⟨[(2,6), (4,6), (3,8), (4,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨436480, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨43270, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨801936, ⟨[(0,7), (4,7), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨407952, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨197381, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨405658, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨355472, ⟨[(0,7), (4,7), (3,8), (4,8), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨27660, ⟨[(2,6), (4,6), (3,8), (4,8), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨614448, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨591365, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1071621, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (4,8), (0,9), (3,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1138693, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨44128, ⟨[(2,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13667, ⟨[(0,6), (1,6), (2,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [65]⟩⟩,
  .edge ⟨623523, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (2,8), (0,10), (3,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114277, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨560128, ⟨[(3,5), (4,5), (3,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨559712, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [40, 528, 544, 1040, 1056]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨235776, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨367712, ⟨[(2,7), (3,7), (3,8), (4,8), (0,9), (4,9), (0,10), (2,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1313888, ⟨[(2,7), (3,7), (3,8), (4,8), (2,10), (4,10)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44117, ⟨[(0,6), (2,6), (0,7), (3,7), (3,8), (4,8), (2,9), (4,9)], [40, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨589925, ⟨[(0,6), (2,6), (2,7), (3,7), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1155077, ⟨[(0,6), (2,6), (2,9), (4,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨801801, ⟨[(0,6), (4,6), (3,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨565333, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,9), (4,9)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1130576, ⟨[(3,5), (4,5), (0,7), (3,7), (0,10), (4,10)], [129]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BRSdAZbNAGUPAAFfAAAEAAHpAAAIADBXAB0bAA_ZAAMJAABUAAOLAABMAAcBAARHAAEGAATFAAA0AAblAAWTAAGYAAYnAADQAAaVAABKAAFGAAHSAA-FAAfHAAFyAAzhAAiTAAGYAAqDAAljAADYAAnRAAC2AAplAABgAABeAAslAABgAAyRAAvVAABKAAxnAADSAACQAACEAA5DAA4nAA3lAADQAADKAAGIAA9nAA8lAADQAADKAAGIAAAAABZFABCHAAFyABELAABMABYBABXhABIJAAC6ABKnAAGCABMVAABKABSRABPTAAGYABRlAAEgAACQABWjABVDAABmAAAWAAB6AAD2AAA8ABnlABcTAAGYABmhABfJAAFuABhLAABMABlHABkBAAFwAAAAAACwAAD2ABzHAByBABrTAAGYABtVAABKABxhABwnAAGMAACQAAD2AAHUAAHSACYHACDBAB4ZAAEGACChAB7JAAAOACBlAB-TAADqACALAAHKAABGAADeAAD2ACNFACMlACHTAABYACJnAAEiACLVAABKAAFEAADeACXZACWhACRJAABUACVLACUlAAE4AADeAAAAAAIKAAA0ACyZACxlACkTACdJAABUACfLAAAwACjBACiFAAFOAACUAAGyACunACnJAABUACtFACqBAAEkACsLAAEwAAGyAACUACwVAABKAAFEAADeADAFAC_BAC-lAC7TAC4JAAF6AC6LAAAwAABGAC9hAAEgAAD2AADeAAA8AACUAEdnAD2lADFbAADQADjFADcZADJBAAEkADLHAAEiADNLAAEwADbTADQhAADSADWRADTjAABeADVDAAAcAABmADajADZDAAByAAAeAADoAACWADeHAAEiADiBADhhAAEgAAD2AAA8ADtZADmhAADSADsTADrBADqHAAEGAACUAAIKAACWAD1TAD0hADzHADyBAAGMAAA0AACUAAD2AACWAEcbAELFAEEZAD7BAAA0AD9LAABMAD_JAABUAEDTAEChAADSAADKAAFiAEKhAEHBAAGCAEJHAAFyAAA8AAD2AETZAEOhAADSAESBAERHAAEGAAHSAAEgAEbTAEahAEZHAEYBAAGMAAHUAAHSAAD2AAFiAADeAFrTAFqVAFLFAE0RAEjbAABQAErBAEmZAAF-AEqhAEplAAEgAADeAAD2AEtHAACaAEzhAEyZAExlAAEKAADeAAA8AAGIAE2HAACaAFKjAFBBAE6ZAAF-AE8bAABQAFAhAE_lAAEgAADeAAD2AFJZAFEbAABQAFIlAFHhAAEKAAGIAADeAAA8AAB8AFnlAFeZAFPbAABQAFRhAAEKAFXRAFWBAFVHAAEGAACUAAIKAFdjAFcHAFbBAAEGAAIKAACUAAB8AFgbAABQAFmhAFlHAFkBAADwAAA0AACUAAD2AFpbAABQAADeAAAyAGTlAGSbAGFFAFwHAAFyAGABAFzZAAA0AF7RAF6VAF3DAACYAF5hAAEgAAD2AAAyAF_jAF-DAAByAAAeAAB8AGEhAGDZAABgAAA8AAGIAGRHAGMBAGJZAAEGAGLhAAFwAAD2AGQhAGPZAABgAAEaAAGcAABYAACWAADWAOmLAI7JAGYZAABUAGabAABMAHyBAGdFAAAAAHJlAGyTAGnXAGipAAFgAGkfAACqAGmhAADKAAD2AGphAADKAGrpAAFgAGxfAGuVAAAkAGwnAAEwAAAyAAD2AG-fAG1HAAFqAG9XAG4pAAFgAG6nAAEwAG8VAAAgAAFeAABYAHApAAFgAHCnAAEwAHIXAHHHAHGhAADKAAD2AACUAACWAHhfAHMHAAFqAHcXAHbpAHQVAAAgAHWRAHTDAABOAHVjAAEUAAByAHYTAACqAHahAAIQAABgAAHSAHgpAHfhAAIQAABgAAHSAHxpAHmXAHlHAAAGAACUAHwTAHtRAHqVAAAkAHsHAAAGAACUAHvHAAAGAACUAACWAADeAIWlAIVFAH2pAAFgAISfAIBXAH6nAAEwAH8HAAACAH-TAACqAIAVAAAgAAGKAIDhAADKAIFnAAEwAILRAIKTAIJVAAAkAAAyAADUAIRjAIQTAIPVAAAkAAAyAADUAAB8AIUhAADKAAD2AAA0AI6FAI1fAIiXAIbVAAAgAIdTAACqAIhnAIghAAHMAABgAACQAIkHAAACAI0TAIzhAIsDAIpRAAAcAIrjAADIAAHYAIyRAIvVAAAkAIxnAAHMAAIMAAAeAABgAAGWAI5hAI4pAAIQAADeAABgAAA0AI9bAABMALVXAKmfAJBVAAAgAJDTAACqAJnFAJQlAJHpAAFgAJPhAJKBAAEgAJMnAAEwAJOHAAACAAAOAAECAJSHAAACAJmnAJdjAJWRAAESAJcBAJZhAAIIAJbZAAE0AABgAAAOAJhhAJgBAAIIAAAOAJlDAJkRAAEMAABeAAGQAACQAJ9lAJuZAJrhAAE4AJtpAAFgAAECAJ8BAJ7HAJyhAAFsAJ2RAJ1pAAFgAAECAJ6jAJ5pAAFgAAECAAB2AAGqAAA0AKfhAKOZAKLRAKCjAADyAKIHAKFBAAA8AKHDAAAeAAByAKKnAADSAACQAKNnAADSAACQAKeHAKXRAKUjAKTBAADoAAA0AKWDAAAeAAByAKdBAKcjAKbDAABmAAAcAABeAAA0AAGqAKlHAKkBAKjZAAA8AABgAAEgAAEoALOpAKplAAFgALBHAKsFAAE6ALAZAKvVAACuAK9nAK2RAKzjAAB8AK1DAAAeAAByAK4TAAF0AK6BAAEIAK8hAADSAAEgAK_BAAEIAAGGAACcALNZALInALHFALGBAAE0AAAOAACUALMBALLFAAE0AACUAAAOAACcALUhALTZALSlAAE4AADeAACcAAECAMRlALkFALZpAAFgALjhALcnAAEwALiVALfTAAAkALhZAAE4AACyAAAyAAECAMGTALtZALohAAE4ALqnAAEwALspAAFgAAECAMFfAL4RALxVAAAkAL3HAL0pAAFgAL2nAAEwAAAyAAGqAMEBAL7nAAEwAL9pAAFgAMDjAMCDAMBhAABmAAECAACsAAB8AAA0AACcAMQZAMPfAMKhAAE4AMOBAMNpAAFgAAECAAF6AACWAACyAOTTAM4FAMdZAMWBAAE0AMcHAMZpAAE6AMbfAAACAADeAAAOAM3fAMgHAAACAMsRAMjVAAAkAMrnAMmDAAAcAMqhAMpBAAIIAAAOAABgAAHgAM2jAM1BAM0hAMxnAAIIAMzVAAAkAAHgAABgAAAOAAHiAACcAOEHANxZANSfANPhAM-BAAA8ANGRANBVAAAkANDnAADSANFpAAD2AAAyANIpAAD2ANODANLnAADSANNVAAAkAAAyAACGANRBAAA8AAEgANeRANZhANWVAAAkANYnAADSAAH8ANdpANcBAAEIAAEgAADeANonANnpANiBAAEIANmDANlhAADSAAEgAACGAADeANwjANvDANuBANtpAAEIAADeAAGGAAHIAAESAODfAOChAN7RAN2VAAAkAN6nAN5BAAGIAAA0AAHgAOBDAOAjAN_BAABmAAA0AAHiAACsAABgAACcAOSZAORhAOMRAOJVAAAkAOLnAADSAAHaAOQpAOPfAAD2AACUAAHSAAEoAAGqAOlfAOeFAOdZAOcpAOZHAAACAObhAAD2AAEAAAFiAACyAOkHAOjZAOiBAAA8AAF6AACyAABYAACWATsJAP7BAPeFAOrbAAC6APdfAPKXAOvHAAFqAOxTAAGaAOzZAABUAPDpAO8RAO3VAAAgAO5lAAHOAO7hAAIQAABgAO-VAAAgAPAlAAHOAPChAAIQAABgAPHnAPGlAAHEAAFcAPJVAAAgAAB-APUpAPNHAAAGAPPZAABUAPRhAAIQAPTlAAHOAABgAPYnAPXlAAHEAAFcAPcTAPbVAACkAAAyAAAwAAA-AP6HAPhfAAFqAPjpAAAGAPvXAPulAPnZAABUAPthAPqTAADqAPsbAAFuAAA-AAD2AAFcAP5lAP4bAPznAADQAP3VAP2TAABQAAAwAAAyAAA-AAFcAAA2AQbhAP-ZAABUAQEbAQBlAAFuAQDpAAIQAAFcAQafAQPXAQIpAAIQAQOHAQNFAQMlAABiAAFcAAA0AABWAQZHAQSpAAIQAQYTAQXFAQWlAABiAAFcAAA0AAAwAABWAAA-AS1FARobARDXAQ0fAQhVAAAgAQjTAACWAQvlAQqRAQnDAAEYAQpjAAHcAABmAQsnAADQAQupAADeAAB-AQznAQyHAACUAAHKAACQAQ-pAQ3HAAGkAQ9nAQ6VAAAyAQ8lAADQAAHKAAGIARClARBZAABUAAD2AAFcARnTARGVAABQARQnARJlAADQARPHARMfAACUAROpAAGkAAFcAAHKARmfARbRARUHAACUARalARXjAABeARZDAAAcAABmAAHKARlpAReHAACUARkjARjDARilAAByAAHKAAAeAAB6AAAyAAH8AAAwAS0fASTXARsVAAAgASQlAR9nARwTAAFYAR2RARzjAAESAR1DAAHIAABmAR4ZAABUAR8DAR7jAAByAAB2AAAqASLRASEpASBDAAFoASDjAAEUAABmASKTASHDAAAcASJZAABUAAB4AAB-ASPDASOjAAByAAB6AACSASSZAABUAABgASVZAABUASzTASylASjRASiHASbVAABaASdpAAHSASfDAAAcAShjAABeAABmAABWASxHASsnASnVAABaASrjASqDAAByAABsAAB0ASwjASvDAAByAABsAAB0AABWAABgAAAwAAA-ATrlATMTATJbATGfAS7XAACWAS9VAABQATBRATApAADeAAH6ATDnAADQATFpAADeAAAyATIZAABUAAAuATLZAABUAAA0ATgfATfXATQVAAAgATenATZRATUjAAESATWZAABUATYbAADQAAA0ATbZAABUATdbAADQAAA0AAHuAAAwATqbATjnAADQATpXAToVATnZAABUAAAuAAHuAAAwAAA-AAEgAXgFAVnbAUwlAT_pATyHAAGkAT-BAT1ZAAA0AT5XAT4fAADeAACcAT7hAAEgAT9fAADeAACcAAAOAUXTAUSfAUDXAACWAUFVAABQAUPRAUOhAUJBAAEgAULDAAAcAUNnAADQAAAyAAECAURnAADQAAAyAUWhAUVZAABgAACcAAECAUvhAUaBAAEgAUuXAUnRAUkfAUfDAAEYAUhjAAHcAUjHAACUAAAOAUmZAABgAACcAUtHAUqnAADQAUsVAAHqAAB-AAAOAAAwAAECAVMTAU9fAU0XAACWAU2HAACUAU8hAU7BAU6pAAHyAAFcAAAOAADKAVLhAVCBAVBZAAA0AACcAVKHAVFXAABYAVJnAVIpAAGkAAFcAAFaAAAOAADKAVmXAVlpAVQVAACuAVkhAVTBAAHyAVhRAVafAVXjAAEUAVZDAAEYAADaAVgnAVdjAAB8AVfHAAGkAAAOAACQAVjHAAGkAAAOAADKAAFcAAAwAWvlAWuZAV5BAVspAAFKAVwTAVvhAAEgAAECAVynAAEkAV4fAV3XAV2VAAAgAAB-AAAwAAA-AWtHAV8pAAHSAWUTAV_XAABYAWJRAWEVAWDhAAEKAAECAWInAWHhAADSAAECAAAyAWNnAWMhAADSAAECAWTjAWSVAWRfAABaAAA-AAAyAAB8AWsXAWjRAWifAWZjAABoAWbVAAAgAWdDAAAeAWhhAWgnAADSAAB-AABmAAA-AWrfAWmVAAAgAWqjAWpDAAByAACEAAG0AAA-AAAwAAAOAABGAXffAXQXAXPZAW0VAAAgAXOhAXBBAW4TAAEaAW-RAW7jAADyAW9nAADSAACQAXAnAADSAACQAXHRAXEjAADyAXGpAAD2AAFcAXLTAXKHAABYAAAOAXNnAADSAACQAADKAABGAXeTAXdZAXchAXZBAXWVAAF-AXYpAAD2AAFcAXbpAAD2AAFcAADKAABGAAAwAAA-AZaBAZZHAYQXAYBfAXmZAAA8AYAbAXpTAACWAXvlAXspAADeAXuhAADmAAECAXxVAAAgAX5RAX4hAX1jAADoAX3nAAGIAACQAADKAX_jAX-hAX9nAAGIAACQAADKAABeAABGAYFpAYEZAAEIAACcAYPhAYOZAYNlAYKTAADqAYMbAABgAAA-AAFcAACcAAECAY4fAYTZAAA8AY3bAY2TAYlRAYehAYZjAADiAYbDAABAAYdlAADmAAByAYklAYhVAABQAYjpAADeAAECAADKAYvlAYonAADQAYqpAADeAYujAYtVAABQAAAyAAB8AY1jAY0hAYzDAABmAACCAADKAABwAAAwAABGAZKlAZJbAY8nAADQAZCRAZBZAZAhAABgAAGAAACcAZIjAZHhAZGDAABmAACCAAGAAAESAAA-AZYTAZRRAZQZAZPpAAEIAAFcAACcAZXjAZWDAZVhAABmAADKAACCAABwAAAwAAA2AAAAA9NnAqkVAcXXAZgfAAAgAZipAAAyAa0bAaHZAZmlAADQAZ4FAZpBAAA0AZxPAZsJAABCAZuLAABIAZwhAADSAADKAZzhAADSAZ3LAZ2JAABGAAECAAFcAaALAZ7JAABGAZ9hAADSAZ_PAABIAAECAaChAADSAaGBAaFHAAEOAAHSAAEgAaPFAaOhAaLBAAGCAaNHAAHqAAA8AAD2AaRlAADQAazBAaiPAahhAaWTAABQAacRAaZDAACSAabjAAB6AAByAagDAafjAABmAABeAAAcAAD2AayhAaxHAamTAABQAasRAapDAAAeAarjAAB6AAByAawjAavDAABmAAAcAABeAAHSAAD2AAHUAbqZAbplAa4TAACQAbaFAa7BAAEkAa9HAAHaAbJJAbEjAbBLAAEuAbDPAABCAAA-AbGLAAEuAbIPAABCAAA-AbVRAbUPAbNjAAB6AbTLAbQDAACCAbShAADSAABmAAGyAAAOAbZDAbYjAAByAADcAABEAbiRAbdhAADSAbhBAbgHAAEOAACUAAIKAboHAblBAAEOAbnhAADSAAIKAACUAADeAcWlAbzFAbuHAAHaAbyBAbxhAAEgAAD2AAA8AcVBAcUhAcTHAb4TAACQAcIRAb7jAAB6Ab9DAAAeAcDJAcALAADKAcCPAAAOAAA-AcHLAcGPAAHKAACcAABGAcOLAcLJAADKAcNPAAHKAACcAcSPAcRJAAAOAABGAAA-AACUAAD2AAA0AADeAghTAcabAABQAeAZAcdlAACQAdRfAc6FAchHAABaAcxPAckJAAAsAcmBAAF-AcsRAcpLAAC8AcrhAADSAADKAcuhAADSAcwLAAC8AADKAczhAADSAc1BAAF-Ac5JAc4LAADAAAHKAAAOAc8hAADSAdCPAc_JAAAsAdBLAAC8AADKAdQBAdFHAAA8AdLRAdKJAdJLAADAAAA2AAEoAdPjAdODAAFQAAAeAABoAAEgAdjRAdipAdbBAdWFAAF-AdYjAAB6AdaDAACeAAByAddhAADSAdhHAdgFAAFeAAEgAADmAADeAdtFAdmBAAF-AdspAdpHAAFeAdrhAADSAADmAADeAd_pAd-HAd3PAdyJAAEQAd0BAAEIAd2LAAB-AAAAAd9LAd6BAAEIAd8hAADSAAEgAAA-AACUAADeAfWFAeDlAACQAevfAeGHAABaAeWRAeVhAeKBAAHuAeQPAeNjAAB6AePDAAAcAABkAeSjAAB6AeUDAAAcAABkAABgAegPAefhAeaBAAHuAecJAAGAAeeLAAC8AABGAABgAekBAejhAAHuAABgAeujAetLAesJAerDAeqhAADIAABgAAAeAAAOAABWAAHYAfDRAfCpAe7LAe0PAAB-Ae4BAe3hAAHuAABgAe6HAAFeAAA8AfBhAe-BAAHuAfAHAAFeAAA8AABgAADeAfVhAfGBAAHuAfUHAfLPAfKpAAFeAADeAfTLAfSjAfRJAfQpAAFeAADeAACcAAHcAAA-AAA8AABgAfYlAACQAggBAfzRAfyhAfjHAfeDAACSAfgfAAGIAfijAAB6AAByAfrPAfqfAfnjAAB6AfpDAACSAAByAACUAfxLAfuDAACSAfwjAAB6AAByAAA2AABgAgRfAgAPAf_hAf4HAAGIAf-pAf7JAAECAf9LAAB-AABGAAHSAABgAgKjAgFHAgEhAAGIAABgAgJDAgIhAABmAABgAAAeAgQJAgPHAgOLAADCAABwAABoAAHiAgfjAgeHAgZPAgYhAgXDAABmAAHeAABgAgdDAgchAABmAABgAAHeAACUAAHcAAA0AlRRAiSZAglhAADSAhXBAhAFAgplAAEkAgzPAgsbAAA0AgypAgvJAAEQAgxLAAFIAADKAAFiAg_pAg2bAAA0Ag-LAg5HAAEIAg7jAAB6Ag9JAAAAAAEAAAAwAAFiAhWHAhLPAhEfAAA8AhGpAAEIAhKlAhJbAADQAACWAAFiAhNpAAEIAhVlAhQDAACeAhULAhTJAAEuAAECAAAwAAFiAABYAh9lAhoPAhbbAADQAhnfAheJAAAsAhgLAAFaAhmHAhjDAAA4AhljAAB6AABmAADGAACWAh4FAhrbAADQAhzHAhupAAEmAhyLAhxJAAEuAAECAAAwAh3JAh2LAAEuAAAwAAAOAh8LAh7JAAEuAAF6AAAwAiRHAiQpAiPFAiCbAAGkAiKPAiFJAAEQAiHDAAAWAiJjAAB6AABmAiMjAAB6AiODAAAWAABmAAEgAAFiAADqAjsbAi_FAiWlAADQAi-pAiphAiaBAAGCAicHAAGkAiiPAifLAAA6AihJAAECAADGAioJAiljAAB6AinLAAHsAAAwAAAOAirHAAGkAi3PAiuLAAA6AiwjAAB6Ai2BAi1JAi0fAAGEAAD4AADKAADqAi9BAi8JAi7LAAAAAAAwAAEAAADqAAFiAjBlAADQAjrHAjgfAjRPAjGLAAAoAjMhAjJJAAGAAjLBAAGIAAAAAjODAAA4AjQjAAB6AAByAjfLAjYBAjVDAAA4AjXjAAB6AAByAjehAjbDAAA4AjdjAAB6AAByAAEgAAAwAjqpAjpBAjohAjlDAAAWAjnjAAB6AAByAAD4AAEaAAFiAABYAlQfAkxHAkOPAj5hAjyJAAGAAj0BAAGIAj4LAj3FAAA2AAA0AABGAkNlAkIFAj9pAAEmAj_LAAA2AkHJAkCBAAAOAkEDAAA4AkGjAAB6AABmAABGAkKDAAA4AkMjAAB6AADYAABgAkwJAknlAkeFAkTpAAEmAkdLAkWBAAAAAkYDAAA4AkahAADKAkcjAAB6AABmAAAwAkgDAAA4AkijAAB6AkmhAklBAAGIAAA0AADYAkpDAAA4AkrjAAB6AkvBAkuhAAGIAABgAABkAACyAlPBAlIPAk_hAk2JAAGAAk-FAk9LAk6lAAEgAk8pAAH6AAFiAABGAABYAlHlAlCLAAFaAlGFAlFJAAGGAABGAABYAABgAlOJAlNFAlMLAAAAAAAwAABYAACyAAGWAACWAnflAlUbAADQAmqFAl7ZAlYBAAEkAlsHAlbpAAEmAllPAleJAAEqAlkjAlhLAAA2AljDAAByAACEAAEUAlrLAloJAAEuAlqhAADSAAECAAAwAl0JAlzfAlwPAAAsAlyLAAEuAAAwAACWAl6PAl5LAl4fAAFaAACWAADGAAAOAmbPAmSHAl_pAAEmAmFhAmCJAAEoAmELAAA2AABGAmRjAmQfAmJLAAA2AmPJAmMBAAAOAmODAAByAAAqAABGAACWAAB2AmaBAmZfAmWJAAGGAmYLAAFaAABGAACWAAGWAmpLAmoJAmfBAAAAAmnHAmipAAEmAmmjAmlDAAByAAAqAAEUAAGWAACyAAAwAnAZAm_fAm2PAmvJAAAsAm1HAmyBAAA8Am0LAAFaAAAAAABYAm-LAm5JAAEuAm9BAm8HAAA8AABYAAF6AAAwAACWAnefAnRPAnQBAnHhAnGHAAGIAABYAnPDAnKLAAFaAnOHAnNJAAAOAABGAABYAAAcAAA0AndBAncLAnbJAnaDAnXhAADKAnZjAADaAAB2AAAcAACyAAAwAAA0AACWAphFAoibAoHPAnoLAnlfAAAoAnnpAAA6AAFiAn2hAnrBAAGCAnxJAnuZAADSAnwpAAECAAFiAn1DAn0jAAGiAABeAACEAn-HAn9JAn6ZAAGqAn8fAACUAAD4AADKAoGBAoBZAAA0AoFfAoEJAAGEAADKAAD4AADqAoThAoKBAAGCAoSLAoNJAAHsAoRHAoQpAAGkAAFiAAAOAAAwAohJAogLAoXBAAAAAofHAoejAobZAABGAodfAACUAAD4AABeAADqAAAwAAEAApCZApBfAo2PAonJAAAsAovBAoupAorhAADSAotLAAAuAADKAAFiAoxhAADSAo1HAo0LAAA2AADKAADqApALAo5hAADSAo_JAo8BAAAAAo-HAACwAADqAAEAAAAwAACWApgjApffApUPApThApIJAAGAApOBApLHAAGIApNDAABmAAAeApSHApRLAAA2AABGAAGWAABgApeLApdJApYBAAAAApcDApbhAADIAABgAAAqAACyAAAwAACWAABeAqjHAqijAp_BApoZApnpAAEIAAFiApshAprDAABmAAAcAp2PAp1bAp0fApxLAAAoApzJAAAOAADKAAD4AABgAp-JAp9fAp8LAp7bAAGyAABgAAAwAAD4AAEAAqVPAqKZAqHJAqEfAAAsAqGpAAEQAAFiAqJhAADSAAEgAqUbAqTfAqOLAAAoAqSJAqRhAAGAAAEgAAAAAAEaAAA0AqhJAqgLAqbZAqahAADSAAEgAqfbAqehAAHsAAEgAAA0AAAwAAF6AABeAABYA3kXAwjTAr4lAqppAADWAqrfAAFYArVZAq0BAqvbAADQAqxHAAFUAqzFAAEkAACUAq8JAq3PAAEsAq5bAADQAq7LAAEuAAA-Aq-hAADSArUPArRFArKDArDRAAAcArFHAABYArHbAADQArJLAAAwAAGyArMHAABYArOLAAAwArQbAADQAAGyArTLAAAwAAAAAAECAr3hArkBArZFAAEgArbHAADqArhJAreLAADKArgPAAEAAAA2ArjbAADQAACUAruJArnPAAEAArpLAADKArtFArsHAABYAAA8AAAuAr2HArxFAABYAr1LAr0PAAAwAACcAAAAAAA8AAD2AtWbAsnFAr8fAACWAsEBAr_ZAAA0AsBhAAGCAsDpAAGSAAD2AsYPAsHpAAGSAsVZAsKJAACyAsQDAsNLAAAwAsPhAADSAADKAsSLAAAwAsUhAADSAADKAsXHAABYAAA8AsaHAABYAsehAsdZAADSAAA8AsmJAshpAAGSAslLAskZAABGAAA8AAFcAAAOAs_PAsqLAAAwAs0JAsthAAGOAsvZAACyAsxpAAGSAszfAACWAAD2As-BAs9hAs4HAAGUAs6ZAADSAs8pAAGSAAHSAADKAAAAAtTHAtKBAtDZAAGWAtFfAACWAtHhAAGUAtJpAAGSAAD2AtShAtNZAADSAtPfAACWAtRpAAGSAAHUAAEgAtVpAAGSAAHSAvIFAuTZAuCfAtbBAAEaAtvJAtePAAAsAtoRAthjAAESAtjLAADEAtlhAADSAtnDAAAcAABmAtqHAABYAtshAADSAtuLAADEAAHKAtxhAADSAt7DAt0RAAAcAt4PAt3LAAAwAADKAt6HAABYAAAOAt_PAt-LAAAwAADKAuBHAABYAAAOAuSpAuFBAAHwAuNPAuILAAAwAuKJAAEQAuMHAABYAAGyAuPHAABYAuRhAADSAADmAADeAutLAuWPAAAwAuYHAABYAugBAubJAAAAAufhAuefAAGcAACcAABgAusfAunjAukRAAESAumDAAGgAAGeAurDAuqRAAAcAAHWAABkAAA8AvHJAu-PAu9hAuyBAAF6Au4RAu1jAAD8Au3DAAAcAABkAu6fAAGAAu8HAABYAAA8AABgAvAHAABYAvGBAvFfAvEhAAGcAABgAAA-AABWAABGAvoZAvffAvMhAADSAvWJAvPPAAAsAvVBAvSHAAA8AvULAADEAAA2AAEgAveBAvZHAAA8AvdPAvcLAAAwAADKAAEoAAEgAvnHAvmpAvjBAAEIAvlhAADSAAEgAADeAACUAwiBAwDHAwChAvzJAvuPAAAOAvwLAADGAvyfAAGIAAA-Av5RAv2jAADoAv4DAAAeAAByAwBDAv8fAAGIAwALAv_PAAAwAACcAABGAAC-AABgAwNPAwMhAwJJAwIpAAECAAHSAwLLAAAwAABGAABgAwhJAwgpAwXRAwSjAAB8AwWDAwVLAACEAAA2AAByAwfDAweLAwdhAwcjAABmAAHQAABgAAA2AAGeAAHSAAGqAAA0A0hFAxebAwnlAADQAxdLAw8PAwrfAAAoAwzZAwuBAAA0AwwJAABGAwyhAADSAAEEAw5hAw2BAAGCAw4HAAA2AAA8Aw7pAAA6AAD2AxShAw_BAAGCAxBJAAHsAxLRAxIfAxFjAAESAxHHAACUAAAOAxKZAADSAACcAxRHAxOZAADSAxQfAACUAACcAAAOAxcJAxVBAAAAAxbHAxYfAACUAxaZAABGAAD6AADwAAEEAAAkAyyZAyTlAxiBAAEkAx4PAx3LAxmJAAEuAxopAAFcAxwRAxrjAABwAxtDAACCAxvhAADSAABmAx2DAxzfAAFaAx1jAAByAADcAAAiAAAkAyCRAyBfAx8jAAESAx-DAAHIAyAhAADSAABmAADgAyMHAyFpAAEmAyLLAyIJAAEuAyKhAADSAAECAAAkAySDAyRLAyQJAAEuAAAOAAAkAAGeAyhfAyWhAADSAygJAyZPAAAsAyfLAycBAAAAAyeHAACwAADwAAAkAAEEAyxPAywpAylJAAEQAyvLAyoBAAFIAysRAyrhAADSAAEEAyuhAADSAAEEAAAkAADeAADgAzslAzrLAzOPAzDRAy4HAAA2AzCJAy7hAADKAy9DAACCAy_fAAFaAzBpAAFcAAD2AAAmAzNJAzGhAADKAzIBAAAAAzKHAAA2AzMfAAFaAAA8AAAmAzqJAzhRAzYjAzTDAAByAzVpAAB8AzXfAAESAADgAzgfAzbDAAHIAzdBAAAAAzfhAADKAABmAADgAzjBAAAAAzpDAzmhAADKAzojAAByAAB2AAAqAAAmAAAkA0gJA0HPA0GhAz5RAzyjAAD8Az4LAz1BAAAAAz3DAACCAABkAAAkAz9BAz8LAAAAAAAkA0FDA0AfAAGAA0EjA0DHAAGQAAA8AABeAAAqAABgA0ffA0URA0TLA0MjAAESA0OBAAAAA0SDA0RhAAHGAABgAABkAAAkA0eLA0XBAAAAA0djA0cDA0bhAADIAABgAAAqAABeAAAkAADgAAAmA3jLA2GPA1JbA0mlAADQA0wJA0pfAAAoA0rpAAA6A0tZAABGA0vhAAHsAAD2A0yfAAAoA1IBA03ZA02hAADSAAEEA05pAAA6A1HHA1GhA1BDA0-RAAAeA1AjAABmAABeA1FRA1EjAADoAAByAAAcAAD2AACiAACkA1dZA1SJA1NfAAAsA1PlAAEuA1RpAAEQAADeA1alA1ZBA1WHAAEyA1YfAAFaAACUAACkA1chAADSAAEEA1zlA1yJA1hhAADKA1pRA1kjAABwA1oBA1nDAACGAADYAAA0A1xBA1sfAAFaA1wDA1vjAADaAAB2AAAcAAA0AAAmA2FBA2EJA2DhA1-RA15jAAD8A17HAAAOA19fAAGAAACUA2AHAAAOA2CfAAGAAACUAABgAAAmAAA0A3iHA2nZA2KhAADSA2iBA2RlA2ObAADQA2QfAAA8AADgA2bRA2UfAAA8A2WpAAEIA2aJA2ZbAABGAADeAAECA2hJA2ebAABGA2gfAAA8AADgAAEEA2mJA2llAAEuAAEgAACkA3LbA2qlAADQA28hA25BA2yRA2vjAADoA2xDAAAeAAByA24DA21JAAHsA23fAAGIAACcAAAcA27JAAHsAACkA3KfA3FRA3AjAAESA3EBA3DJAAGyAAEEAAEgA3JBA3IJAAGyAAEEAAEgAAD6A3hBA3QhA3PfAAGIAADgA3gfA3XRA3UjAAESA3WDAAAeAADYA3fJA3ejA3dDA3clAADaAABgAAAcAAB2AAAmAADgAAA0AACaAAAkA9MPA6fLA4QbA3pfAAAoA39ZA3slAADQA30FA3vBAAA0A3xJAABGA3zHAAA2AACMA32pAAA6A38HA35BAABWA37hAADSAAEgAAHSA3_pAAA6A4BlAADQA4HFA4GhA4FJAAHsAACKAAD2A4PTA4OHA4NhA4MJAAHsAACKAAD2AAHSAAFiA5IZA4jlA4UJAAEuA4cBA4XFAAEkA4ZHAAEyA4bfAAFaAACUA4gFA4fHAAA2AACMA4ifAAFaAAIGA41fA4mJAAAsA4uBA4pHAAA8A4rFAAAuA4thAADSAAG8A4whAADSA40FA4zHAAA2AACMAAEgA4_FA4-pA45BAAFIA47hAADSA49HAAA2AADmAADeA5HHA5GpA5DBAAEIA5FJAAEQAAIGAADeAACUA5elA5VFA5MHAAA2A5SBA5PJAAAAA5RfAAFaAACKA5UfAAFaAAA8A5XfAAFaA5dBA5cJA5bHAAAOAACUAACKAAA0A5wJA5vhA5oFA5jBAAAAA5lHAAA2A5nfAAGAAAA8A5qfAAGAA5uHA5tBAAAOAAA0AACUAABgA6eTA6HFA58RA51HAAA2A57BA56hA55pAAH6AAHAAABgAACMA6GjA5_HAAA2A6FBA6EhA6DpAAH6AAHAAABgAACMAAG6A6dfA6cBA6RDA6QhA6NRAAH4A6PjAABmAAG6AABgA6bRA6ahA6VHAAGIA6ZjA6YpAAG0AAHAAAByAABgAAC-AAA0AACKAAAmA8FJA6wZA6jfAAAsA6vbA6qFA6nlAADQA6ppAAEQAAIEA6slAADQA6upAAEQAAIEAAH0A7cbA7PFA60lAADQA64hA63pAAECAAIEA7OfA67HAACUA7NTA7EDA6_RAAAcA7BjAAGiA7DBAAGEAADoA7GBAAGEA7MRA7LjA7KpAADcAAIEAABmAAAeAAAkAAICA7RlAADQA7bHA7WhA7VpAAECAAIEA7aTA7ZBAAAOAAEgAAAkAACoA8EfA7fhAAGAA8DlA7-FA7jBAAGGA7vDA7uTA7nRAAAcA7pjAAByA7tHA7spAAEmAAEUAADoAAAkA79RA74HA7zpAAEmA73TA72jAABeAABmAAAkA78TA77jAABeAABmAAAkAAH2A8CHA8BBAAAOAAA0AACoAABgAAH0A8xFA8glA8JbAADQA8fZA8MBAAEkA8eHA8PpAAEmA8dTA8YRA8TDAAAcA8VhAADSA8XjAABeAABmA8cDA8bjAAByAAEUAAAiAAAkAACMAABGA8qbA8phA8kBAAGCA8oHA8npAAGkAAIEAACMAADKA8wZA8vTA8uhAADSAADKAAAkAABGA9LBA8-ZA89HA82hAADSA88lA85bAADQA87fAAA8AAH0AADKAACoA9KbA9BlAADQA9JHA9IhA9HTA9GfAAGIAACKAAAkAADKAACoAABGAAAAAABKBKtfBEGVA9RXAAAgA__PA-aLA9VbAAAoA9xZA9YJAAAsA9ipA9fFA9cBAAAuA9ehAAD2AAHMA9hhAAD2AAHMA9kTAAC8A9wlA9rBA9oFAAAuA9qHAAA8AABYA9vFA9uHAAA2AAAaAAG2AADWA9zTAAC8A-TpA9-FA97hA94BAAH6A96HAAA2AAGWA99lAAFcAABgA-AlAAFcA-SBA-RhA-IjA-FRAAEWA-HDAABmAAAcA-QDA-PHA-MJAAAOA-ORAAA4AABeAABYAAByAABgAAA0A-ZlA-YJA-XhAADKAADUAAG4AADWA_GJA-dZAAAsA-1FA-qbA-hTAABQA-ppA-kHAACUA-mhAAECA-olAADeAAEwAAF0A-0hA-zlA-uHAAEoA-wTAAF2A-ypAAECAAF0AAEwAAGwA-9pA-4hAAECA-8bA-7lAADeAAEwAAGwA_FlA_ETA_BhAAF2A_DbAABQAAGwAAF0AAEwA_sFA_VpA_MbA_LlAADeAAEwA_UZA_TlA_QBAAFKA_ShAAD2AAHMAAEwAABGA_rTA_YbAABQA_qhA_hRA_gZA_dBAAF-A_flAAEKAAEwAABGA_pjA_olA_lBAAEgA_nHAABaAAAaAAEwAAB8AAHMAAF0A_-lA_9BA_2ZA_1hA_ypAAD2A_0TAAEKAAF0AAHMA_8bA_5TAABQA_7pAADeAAF0AABGAAAAAAEwBEFpBByHBAPFBAEbAACUBAKZBAHlAAHSBAJTAABaAADMBAMTAABaBAOlAAHSAADMBA7BBASZAAA8BAYbBAVTAABQBAXlAADeAADMBAuLBAhJBAcTAADCBAghBAflAADKAADMAADOBAthBAoRBAljAAEWBAnDAAA4AAGoBAsjBArDAABmAACsAAGmAAHMBA6hBA1DBAyRAAA4BA0jAABmAAGmBA5RBA4jAAEWAAGsAACCAAGwBBhlBBMRBA_bAADeBBLZBBChAAD2BBKLBBJJBBGjAAEWBBIDAAA4AABmAAHMAAIIAAA0BBShBBPZAAD2BBRbAADeAAA0BBgJBBfLBBWbAADeBBeZBBdjBBaDAAFkBBcTAADAAAAcAAGmAAA0AAIIAAHMBBxhBBwTBBpRBBmbAABQBBoZAAD2AAA0BBvLBBsZAAD2BBubAABQAAA0AAEwAADMAAEgBDWFBClBBCOhBB3lAAEgBB5bAAHyBCHRBCGTBB9ZAAD2BB_jAAEWBCFLBCCDAAAcBCEJAAAAAAHmAAEwAADMBCNLBCMjBCLDAABmAAAeAAGmAAEwBCYlBCRZAAFKBCTbAADeBCXJBCWLAAAAAAGwAAHMBCkTBCfRBCcbAABQBCeZAAF-AABgBCjJBCiLAAAAAAEwAAHMAADMBDVhBC-RBC3TBCqbAABQBCsZAAD2BC2LBCvjAAEWBCxDAAAcBC1JBC0lAADKAABkAAAOAABWBC5ZAAD2BC9bBC8lAADeAADMAAGWBDIlBDBZAAD2BDDbAADeBDHLBDGJAADKAAAOAABWBDUTBDTLBDSJBDNZAADABDRjBDQDAADIAAAeAAGmAAAOAAEwAADMAAGMBEElBEDTBDabAABQBDuZBDdhAAD2BDtBBDoRBDhjAABeBDjDAACeBDnJBDmLAADAAAA2AAGQBDsJBDrLAADAAAA2AAHMAAGMBECLBEBJBD6RBDzjAABeBD5BBD2DAACEBD4hAADKAADYAAA0BEABBD_DBD-jAADaAAGmAAAeAAA0AAGqAAA2AABYAAEiAAAMBIcpBF3PBFQLBELbAAAoBEXZBEOJAAAsBEUBBERFAAAuBEThAAD2AAHMBEWhAAD2AAHMBEZlAAFcBFPTBE2FBElRBEeXAAAwBEkhBEhBAAH6BEjHAAA2AAIMAABgBErJBEoBAAAABEqhAAECAABgBE1hBE0jBEvBAAH6BExHAAA2BEzXAAAwAACMAAB6AABgBFOBBE9JBE6XAAAwBE8HAAAOAAHaBFFjBFEhBFBRAAG0BFDDAABmAAC-AABgBFNDBFMRBFJHAAAQBFLXAAAwAAHaAAB6AAByAAA0AACQBFiJBFTZAAAsBFfbBFYFBFXlAADeAAEwBFeTBFbXAACWBFdlAADeAAEwAAAkBFhhAAECAAGwBF2lBFtFBFmbAADeBFsZBFpBAAFKBFrhAAD2AAHMAABGBF1TBFwbAADeBF0ZBFzhAAD2AAHMAABGAAAkAAEwBIbXBHKTBF7bAACWBGNZBGEBBF_FAAEaBGBHAAA8BGDlAAFiAAEiBGGhAAD2BGMHBGJFAABYBGLlAAFiAAEgAAGMBGPlAAFiBG1FBG0LBGfRBGUHAABYBGehBGXjAAEUBGZDAAAcBGdBBGcJAAAAAAHmAABkAABgBGhHAABYBGrBBGkJAAAABGqjBGphBGoDAABmAAGeAABgAAB6BGzjBGyhBGxDBGwJAADIAAAOAAGeAABgAAB6AAEwBHJBBHILBHHHBHCjBG7RAAEUBG9JAADGBHBhBHADAABmAAC-AABgBHGDBHFRAAAeAAB6AAByAAEiAAEwAAA0BHwFBHvlBHObAADeBHWZBHRBAAFKBHThAAD2BHVHAAHSAAGMBHiRBHZHAAHSBHhJBHgLBHdBAAAABHfhAADKAAGMAAAkAAAmBHuLBHtJBHmBAAAABHohAADKBHsDBHrjAAByAAB2AAAqAAAmAAAkAACQBIalBINBBIMHBH1ZAAA8BH3bAADeBIDRBICJBIBLBH8jAAEUBH-DAAAeBIAhAADKAADYAAAkAAAmBILDBIKJBIJLBIIjAADaAAB6AAAkAAAmAAAcAACaBIZhBIURBIRZAAD2BITbAADeAAA0BIYLBIXJAADKAACkAAAkAAHuAACQAABKBKsXBKrPBJsLBJBJBIiZAAAsBIkbAAAoBI0FBInTAAAwBIzlBIqBAAAABIuRBItHAAA2AAGKBIyDBIxjAAByAAB6AAAqAACQBI8lBI3TAAAwBI7BBI6HAAAOAAFeAAA0BJAHBI_BAAAOAAA0AAEmBJDbAAAoBJFTAAAwBJbFBJQRBJPlBJKHAAA2BJOBBJNZAAAuAAAmAAAaAACQBJalBJVBBJUhAAEgAAHMBJZDBJYHAAA2AAAaAAAiAACQBJrBBJqlBJjRBJiZBJhHAAA8AAFeAAAmBJpDBJohBJnHAAHKAAFeAAHMAAAcAACQAACkBKIJBKHTBJwZAAAsBJ4FBJzbAACWBJ3hBJ2lAAEAAAEwAAGwBKGlBJ_RBJ8hAAEABJ-bAACWAAGwBKBhAAEABKFDBKEbAACWAAGwAACIAAEwAAAkBKgFBKfTBKMbAACWBKehBKRBBKQZAAEaAABGBKXRBKWlBKVHAABYAAAaAAEwBKdDBKclBKbHAABYAAAaAAEwAAAiAAHMAAAkBKqBBKplBKoTBKnhBKmHAADqAAASAAHMAAAkAAEwAAAAAAAMAAAyBOfXBOePBM1LBL4JBLDpBK0TAAAwBK-FBK3BAAAABK5bAAA6BK7lAAFcBK9VAACuAACQBLAVAACuBLClAAFcAACQBLbHBLGTAAAwBLSbBLJZAABGBLLFAAA2BLRhBLOlAADKBLQBAAAOAAHUAAD2BLalBLVhAADKBLXBAAAOBLZFAAA2AAIKAADeBLdTAAAwBLxFBLkbBLhZAABGBLjBAAAAAAA8BLmBAAAABLwhBLrRBLqlAADKAADeBLvVBLulAADKAADeAAFEAAGIBL3lBL2VBL1bAABIAACUAAFGAAEmBMGpBL7TAAAwBL9VAACuBMBFBMAlAAFcAACQBMFBBMEbAAA6AAFEAACkBMaHBMJFAAA2BMTBBMSZBMNbAABWBMPTAAAwBMRVAAEOAAFEAAEcBMZbBMWTAAAwBMYVAABIAACkAAIOBM0BBMtFBMsZBMfbAAA0BMhTAAAwBMrlBMmRBMlhAAEgAAHMBMqDBMpjAAByAADcAABEAADeAAEcBMzbBMwVAABIBMyTAAAwAAFGAACUAAAYBNhJBNgbBNJTBM6pAAGSBNCFBM9ZAACyBM_HAABYBNBBAAF6AAA8BNIlBNFhAAEABNHZAACyAAD2AAEwBNfVBNMpAACuBNWHBNPZAABCBNRFAAHqBNVhBNUlAAHoAAEwAAD2BNeFBNZZAABCBNdhBNclAAHoAAEwAAD2AAASAAAkAAFMBN_FBN-bBN3HBN2lBNnpAAGkBN1ZBNqBAAA0BNsVAAHqBNwRBNvTAABYAAAkBN0DBNzhAABgAAHMAAAiAAEcAAEwBN9BBN8hBN7ZAAA0AAEcAAHMAAAYAAFMBOdBBOcZBOLHBOEVAAEOBOKTBOJlBOIbAAGWAAFMAAEwAAAkBOblBOabBORTBOQpAAFiAAASBOZVBOWDBOVhAABgAAHMBOYhAABgAAHMAAAkAACUAAEwAAEcAAAAAAAKBQlTBQkPBQjVBOkbAABQBPcFBPbLBO2pBOvBBOqZAAFIBOshAAH6BOuJAAAAAAEcBOxHAAA2BO1hBO0JAAECAAAYAAGIBPIRBO_BBO6JAAAABO-hBO9lAAEgAADeAAHMBPBHAAA2BPHJBPGhBPFlAADKAADeAAGIAAAYBPajBPTJBPMBAAAABPOHAAA2BPShBPRlAADKAADeAAGIBPVHAAA2BPZBBPYZAAF-AAEcAAAYAAB8AAFMBQiLBP7lBP2JBPhhAADKBPtRBPqBBPlpAAFcBPnDAACEBPpZAADAAAD2BPspAAFcAAIKBPvZAADABP1jBP0BBPzDAADaAAHeAAA0AAESBP6ZBP5hAAEKAAHMAAEcBQhpBQOJBQHRBQAZAADABQGBBQDjAAEWBQFDAACEAAByAAA0BQJZAADABQNjBQMhAAECAABgAAESBQgBBQXRBQWZBQTjAAEWBQVDAACeAAByAAEcBQfjBQeDBQdZBQcHAAEIAACUAAEcAAHIAAESAAHEAADeAAFMAAH8AAAKBRRlBRQLBRPPBQ-FBQrpAAFcBQ1JBQuhAADKBQ0bBQxBAAAABQzHAAA2AAGIAACWBQ9ZBQ4HAAA2BQ8BBQ7bAAA0AACWAAAYAAEcBRKBBRJbBRCpAAA6BRIHBRFZAABWBRHJAAAOAAEcAABYAACWBROJBRNhAADKAAGcAAEeAAAKAAH-AAFYCJKNBlZnBX6fBUJXBSETBRZlAAFYBRbLAAH-BRdPAAAKBRvFBRkBBRhJAAEeBRjhAAGcAADKBRmbAACWBRupBRpHAABYBRtZBRsJAAEcAAAOAABWAAA6BSDpBR6JBRzZAAEcBR5HBR2BAAAYBR4bAACWAAA0AAA2BSChBR9bAACWBSBBBSAHAAGIAAA2AAAAAADKAAFcBSGPAAAKBSIVAAH8BUIbBTRFBSMLAAFMBS0lBSPpAADeBSjJBSSBAAHEBScRBSVjAAESBSXDAAHIBSZZAAEcBSbHAACUAAEIBSeZAAEcBSijBShDAAByAACeAAEWBSrRBSqZBSnjAAESBSphAABgAAECAADABSzZBSuBAAA0BSyjBSxDAAByAACEAAEWAADABS6JBS3ZAAEcBS5hAAHMAAEKBTQhBTFRBTEZBS_jAAESBTBBAAA0BTDDAAHeAADaAADABTJBBTIpAAIKAAFcBTPpBTODBTNZAAD2AADAAACEAAFcAADKBTTLAAFMBT5pBToRBTXjAAB8BTfJBTeHBTbBAAAYBTdZAAEcAAF-AAA2BTnBBTmHBTjhAAGIBTllAADeAADKAAA2AAAABTyBBTxHBTsJAAAYBTuhAAGIBTwlAADeAADKAAA2BT4JBT1hAAHMBT3lAADeAAEgAAAABUBBBUAHBT9hAAGIBT_JAAAYAAECAAA2BUHZBUGhBUFJAAEcAAAAAAH6AAFIAABQBULPAAAKBV1LBVKJBUtFBUQBAAAABUSZAAEcBUkHBUVlAAEwBUXbAACUBUhTBUaVAAAkBUeDBUdhAAHMAABgBUghAAHMAABgBUjpAAASAAFiBUsVBUnTAAAkBUplAAEwBUrbAAFMAAGWAAEOBUvbAAFMBU3HBUyBAAAYBU0hAAHMBU2ZAAEcAAA0BU5lAAEwBVJpBU8ZAAEcBVIBBVHVBVERBVBDAAAiBVDhAAHMAABgBVGTAAAkAABYAAHqAAA0AAGkBVMbAAFMBVkTBVPVAAAkBVjpBVaHBVTFAAASBVZZBVWhAAD2BVYlAAEwAAHoAABCBViZBVhFBVehAAD2BVglAAEwAAHoAAHqAABCAACuBV0pBVtFBVolAAEwBVshBVrZAAD2AACyAAEABVzZBVyHBVxBAAA8AAF6AABYAACyAAGSBWzJBWmpBWTHBV6BAAAYBWCFBV9bAACUBWBVBWATAAFGAAAwAABIBWEZAAEcBWSbBWRTBWIlAADeBWORBWLDAABEBWNjAADcAAByBWQhAAHMAAEgAAAwAAA0BWlFBWcBBWXbAAIOBWbTBWaVAACkAABIAAAwBWeZAAEcBWkbBWjTBWiVAAFEAAEOAAAwAABWAAA2BWyTBWxVBWuFBWrBAACkBWtbAAFEAAA6BWwlAACQAAFcAACuAAAwBXppBXSHBXRTBW-FBW5lAAEmBW7VAAFGBW9bAACUAABIBXMbBXLBBXChAAGIBXIRBXFVAAFEBXHlAADeAADKBXKlAADeAADKAAAABXQZBXPBAAA8AAAAAABGAAAwBXoTBXdbBXWlAADeBXchBXbBBXaFAAIKAAA2AAAOAADKBXnZBXmFBXhhAAD2BXllBXkBAAHUAAAOAADKAAA2AABGAAAwBX5TBXwFBXvVBXulAACQAAFcAACuBX4BBX3bBX2lBX1VAACQAACuAAFcAAA6AAAAAAAwBeiVBaNpBX-XAAAyBYAPAAAMBZALBYlJBYOFBYFBAAAABYHlAAEwBYJTAAAkBYLhAAHMBYNHAAASAADqBYQTAAAkBYkbBYThAAHMBYhBBYcRBYXDAAAiBYZlAAEwBYbHAAAaAABYBYelAAEwBYgHAAAaAABYBYjZAABGAAEaAACWBYnTAAAkBY_ZBY4FBYrlAAEwBYzRBYyhBYvDAACIBYxbAAGwAACWAAEABY3hBY2bAAGwAACWAAEABY-bBY7hAAGwBY9lAAEwAAEAAACWAAAsBZsJBZrbBZqTBZVFBZGBAACkBZIlAACQBZQRBZLDAAAcBZNhAAHMBZPHAAFeAAHKBZSZAAAmBZUHAAFeAAA8BZhRBZYlAACQBZeBBZbDAAAiBZdHAAAaAAA2BZghAAHMAAEgBZjlAACQBZpHBZmBAAAaBZoZAAAmAAAuAAA2AAAwAAAoBaMZBaLbBZ8FBZ1lBZyHAAEmBZ0BAAA0AAAOBZ7TBZ4BAAA0BZ6HAAFeAAAOAAAwBaKTBZ_lAACQBaJBBaGRBaDDAAAqBaFjAAB6AAByBaIHAAGKAAA2AAAAAAAwAAAoAAAsBczPBaQXAABKBbiTBa9FBaUlAACQBaiBBaXhAAHuBadRBaaLAAAkBacJAACkAADKBahZBagbAAA0AADeAAD2BakHAACaBa8ZBa7bBawRBapDAAAcBarJAAAmBatLAAAkBavjAAB6AADaBayJAAAmBa0LAAAkBa6jBa5DBa4hAADYAADKAAAeAAEUAADeAAA8Ba_lAACQBbhbBbaZBbPRBbELAAAkBbGJAAAmBbOBBbNhBbKDAAAqBbMjAAB2AAByAADKAAAABbZHBbSJAAAmBbULAAAkBbYBBbXhAAGMAADKAAAAAAHSBbgBBbfhBbeHAAGMAAHSAAD2AAFKAADeBcybBchZBcglBb7FBboBAAA0BbqLAAEwBbsHAAEiBbyjBbvDAAByBbxRAAB6AAAeBb6RBb5JBb2hAABgBb4DAAC-AABmAADGAAEUBb9LAAEwBcTRBcSHBcJBBcCjAAB6BcEhAABgBcGDAAGeBcIJAAAOAADIBcRJBcMjAAB6BcOhAABgBcQDAAGeAABmAAAAAABYBcfHBcWhAABgBcejBcdDBcaBAABkBccJAAHmAAAAAAAcAAEUAABYAAFiBcrBBcqhBclHAAGMBcpFBcolAAEgAAFiAABYAAD2BcxFBcwHBcvlAAEiAAFiAAA8AAEaAACWBdbLBdKJBc3lAAEwBdBFBc6TAAAkBdAbBc9ZAABGBc_hAAHMAAD2AADeBdJbBdEZAABGBdIBBdHhAAHMAAD2AAFKAADeBdaZBdPbBdOhAAGwAAECBdXFBdSTAAAkBdWXBdVlAAEwAADeAACWBdZlAAEwAADeAAAsBehbBeWZBeVlBdgTAACQBd6FBdjBAAA0Bd1JBdujBdnDAAByBdpRAAB6BdtHBdsXAAHaAAAwAAAQBdwhAABgBd0RBdzDAAC-AABmAAG0Bd5XBd4HAAHaAAAOAAAwBeMRBeHJBd-hAABgBeAjAAB6BeGBBeFHBeEXAACMAAAwAAA2AAH6BeLBBeKhAABgAAECAAAABeUXBePhAABgBeTBBeSHAAIMAAA2AAH6AAAwAAFcBegJBebBBeahAAHMAAD2BefFBeehAAHMAAD2AAAuAAAsAAAoBlYXBirPBempAAAMBg6HBfXFBeqlAAEiBesTAABYBfWbBfDZBewLAAA2BeyJAAGqBe6RBe1BAAA0Be3DAAAeBe5jAAGmAADaBfCjBe9BAAA0BfBDBfAhAADYAADKAACEAABeBfVhBfGBAAGMBfMRBfJJAAHMBfLLAAA2AADABfUjBfTDBfQJAAGQBfSLAAA2AADAAACeAABeAAD2AABQBgJBBfahAAGMBfyRBfplBfeTAADMBfgLAAEwBfiJAAAOBfoZBfljAAGmBfnDAAAeAADIAADABfxZBfwbBftLAABWBfvJAAAOAADKAADeAAD2Bf6TBf5ZBf2bAAGWBf4lAADMAADeAAD2BgIbBgHZBf-LAABWBgGjBgFDBgCJAAAOBgElAABkAADKAAAcAAEWAAD2AABQBghhBgYlBgNTAADMBgTRBgQJAAHMBgSLAAEwAAAABgXbBgWZAABgAAF-AABQBggZBgfbBgcJAAHMBgeLAAGwAAAAAADeAAFKBg5lBg4bBgrRBgmLAAEwBgojAAGmBgqDAAAeAABmBgtTAADMBg3ZBg2jBgxLAAEwBg1DBg0JAAHmAAAAAAAcAAEWAAD2AAHyAAEgBieFBhzBBhOlBg_hAAEgBhBTAADMBhJRBhELAAEwBhIZBhHbAAA0AABQAAD2BhNbBhMZAAA0AAD2AABQBhkRBhfhBhSJAAHMBhULAAIIBhebBhXZAAA0BhZjAAGmBhdDBhcTAAAcAADAAAFkAADeBhjZBhibAAA0AADeAAD2BhybBhnZAAA0BhxhBhqLAAIIBhsJAAHMBhwjBhvDAABmAAA4AAEWAAD2AADeBidZBiYbBiDLBh4hAAGwBh-DBh7RAACCBh9jAAGsAAEWBiCRBiBjAAGmAABmAAA4BiRJBiGhAAHMBiMRBiJjAAGmBiLDAACsAABmBiQjBiPDAAGoAAA4AAEWBiXTBiUhAADOBiWlAADMAADKAADCBicTBiblAADMAADeAABQAAA8BiqbBilZBikTBijlAADMAAHSAABaBiplBioTAADMAABaAAHSAACUBkRLBjmJBjBFBiwlAAEwBiyBAAAABi6ZBi1bAABGBi5TBi4pAAF0AADeAABQBi8hAAHMBjApBi_TAAF0AAEKAAD2BjZpBjETAAF0BjYbBjHhAAHMBjRRBjKjAAB8BjMlAAEwBjQBBjPHAAAaAABaAAEgBjTZAABGBjXBBjWlAAEwAAEKAAF-AABQBjjbBjcZAABGBjelAAEwBjiBBjhhAAHMAAD2AAFKBjllAAEwAADeBkQZBj5FBjypBjrlAAEwBjtTAAF0BjxhBjwbAAGwAABQAAF2Bj4hBj1bAAGwBj3lAAEwAADeAAECBkFbBj8hAAGwBj-lAAEwBkEHBkDTBkCpAAF0AAECAAF2AAEoBkPTBkIpAAF0BkOHBkNhBkMlAAEwAADeAAECAACUAABQAAAsBlXbBk8ZBk7TBkcpBkXlAADWBkZJAAG4BkbhAADUAADKBkyFBkxlBkgBAAA0BkihAABgBksjBklDAAByBknHAABYBkrJBkqRAABeAAA4AAAOBkwRBkvDAAAcAABmAAEWAAFcBk2hBk1lAABgAAFcBk6BBk5HAAGWAAA2AAH6AAC8BlWJBlNpBlMTBlBlAADWBlHBBlEFAAG2BlGHAAAaAAA2BlLFBlKHAABYAAA8AAAuAAC8BlRFBlQhAAHMAAD2BlVBBlUhAAHMAAD2AAAuAAAsAAAoAAAgB4DVBrEXBldPAABKBoLLBmmJBl7FBliBAAAABlwZBllbAABGBlvlBloHAACoBlqhAADKBlsTAAAkBlufAACKAAGIAADQBlyHAACoBl6hBl1lAADKBl5bBl4fAAH0AAA8AADQAADSBmNlBmEbBl_ZAABGBmBTAAAkBmDhAADKAADSBmGhAADKBmMBBmJHAACMBmLpAAIEAAGkAAGCBmlbBmQZAABGBmkBBmTHAACMBmjpBmWTAAAkBmcRBmZDAAAiBmbjAAEUAAByBmiDBmhhBmgjAABmAABeAADSAAAcAAEmAAEkAADQBn8ZBnRbBmqfAAH0BnQhBmtlAABgBmzFBmwHAACoBmyBAAA0AAAOBnPBBnEDBm3RAAH2Bm9HBm6TAAAkBm8jAABmAABeBnDpBnATAAAkBnCjAABmAABeAAEmBnGTAAAkBnORBnNjBnKHAADoBnMpAAEUAAEmAAByAAAcAAGGAAGABnfFBnelBnVHAACoBnbhBnYTAAAkBnaBAAEgAAAOBndpAAIEAAECAADQBn7lBn4hBnjfAAICBn3HBnmTAAAkBnwDBnvBBnqRAAAeBnsjAABmBnupAAIEAADcAAGEBn2RBn1jBn0BAADoAAGEAAGiAAAcAACUBn6pAAIEAAECAADQBoKfBn_bAAH0BoFFBoElBoDpAAIEAAEQAADQBoJlBoIpAAIEAAEQAADQAAAsBqbbBpkZBpPlBo-JBoRTAAAmBopFBoUfAACKBoWBAAA0BoiDBoZRAAC-BobhAABgBohHBoejAAByBogpAAHAAAG0AAGIBokhAABgBooRBonjAAG6AABmAAH4Bo1RBosjAAG6Bo0HBovBAACMBoxhAABgBozpAAHAAAH6AAA2Bo9HBo4BAACMBo6hAABgBo8pAAHAAAH6AAA2BpAhAABgBpIFBpHfBpEHAACUBpGBAAA0AAAOAAGABpOBBpNHBpMfAAA8AAGAAAA2AAAABpZFBpYfBpTBAAA0BpVJAACKBpXHAACUAAAOAAFaBpjHBpeBBpdfAAA8AAFaBpiJBphfAACKAAFaAAAAAAA2BqKlBp5fBpwFBppHAACUBprpAADeBpvBBpuJAAIGAAEQAAEIBpypAADeBp4BBp3hBp2HAADmAAA2AADSAAFIBqJJBqCBBqBhBp-FAAEgBqAHAACMAAA2AADSBqIHBqHFBqGhAAG8AADSAAAuAAA8AAAsBqaJBqTBBqQFBqPfAAIGAAFaBqSHAACMAAA2BqZFBqYHBqXfAACUAAFaAAEyAAEkAAEuBrDfBqwZBqvpBqulBqpFBqiTAAFiBqkHAAHSBqmhAAD2BqoJAACKAAHsBqrhAAD2BqtJAACKAAHsAADQAAA6BrClBq7FBq6pBq1HAAHSBq5BBq4hAAEgAADSAABWAAA6BrBBBrAJBq_HAACMAAA2AABGAAA0AADQAAAoByGTBuJFBrILAAAkBsmPBrLHAACaBsHZBrkbBrPBAAA0BrhhBrSfAADgBrcRBrVJAAAmBrXjAAB2BrZDAAAcBrblAABgAADaBrgjBrfDAADYAAAeAAESBrjfAADgAAGIBsGlBr1hBrofAAD6BruRBrrBAAEgBrtJAAEEAAGyBr0jBrxBAAEgBrzJAAEEAAGyAAESBr5BBr4JAACkAAHsBsBRBr8DAAAcBsAJBr_fAACcAAGIAAHsBsFjBsEDAAByAAAeAADoAADQBslhBsOBBsLJAACkBsNlAAEgAAEuBsglBsXRBsSJAAEEBsWbBsVfAADgAAA8AABGBsffBsepBsbJAAECBsdbAADeAABGAAEIAAA8BskbBsjfAADgAAA8AADQAADSBtkbBtRZBs8lBsrBAAA0BstJAAAmBsvhAABgBs1RBs0HBszfAACUAAGAAAAOBs7jBs6HBs5fAACUAAGAAAAOAAD8Bs-JAAAmBtQhBtJRBtCBAAA0BtIfBtFDAAAcBtHjAAB2AADaAAFaBtPjBtMBAAA0BtODAADYAACGAABwAADKBtdJBtWlBtVhAAEEAADSBtYBAACkBtcHBtbfAACUAAFaAAEyBtjfBtilBthpAADeAAEQAAEuAAAsBuIlBt_JBt-fBtpBAACkBt7ZBt6pBttHAACiBtvhAAD2Bt1DBtyRAAAcBt0jAAByAADoBt5RBt4jAABeAABmAAAeAAA6Bt9hAAEEAADSAAAoBuHfBuGpBuFZBuEhAAD2AAHsAABGAAA6AAAoAADQBxNbBv6ZBvBlBuOJAAAmBuoPBuRfAADgBudRBuULAAAkBucBBuXjAABeBuZDAAAqBubhAABgAADIAAAABufLAAAkBunjBumBBujDAABkBulhAABgAAHGAAAAAAESBuqhAABgBu4RBu1BBuuDAAAqBu0fBuxjAABeBuzHAAA8AAGQAAGABu3LAAAkAAAABvAjBu7LAAAkBu_BBu-DAABkAACCAAAAAAD8BvDLAAAkBvhPBvGJAAAmBvQRBvPBBvKDAAAqBvOhBvNjAAB2AAByAADKAAAABvajBvTfAADgBvZDBvYBBvXhAABmAADKAAAAAAHIBvgDBvfpBvefAADgAAESAAB8AAByBvtRBvkJAAAmBvshBvrBBvqHBvpfAAA8AAFaAAA2AAAAAADKBv5HBvwJAAAmBv4hBv3DBv2fBv1pAAD2AAFcAAFaAACCAADKAAA2BwalBwNfBv-PAADgBwApAADeBwMJBwDLAAAkBwLBBwIRBwHhAAEEAADSBwKhAAEEAADSAAFIAAEQBwZhBwQJAAEEBwYPBwTLAAAkBwXBBwWHAADwAACwAAAAAAAsAADSBxMBBw3PBwuRBwlHBwgDAAGeBwiLAAAkBwkJAAAOAAEuBwtpBwoLAAAkBwsJBwrhAAECAADSAAEuAAEmBwwfAADgBw2jBw1DBw0hAABmAADSAAHIAAESBw5LAAAkBxLJBxKpBxDRBw-DAAAiBxCfBxBjAADcAAByAAFaBxJjBxIDBxHhAABmAADSAACCAABwAAFcAAEuAAEkByFlBxQLAAAkBxyPBxdhBxUJAAEEBxcBBxXHAADwBxbfBxaZAAD6AABGAACUAAAABxxBBxwJBxnRBxiHAAAOBxmZBxlfAACcAACUAADSBxrfBxqZAACcAADSBxvjBxuHAAAOAACUAAESAAHsAAGCByEfBx9ZBx4hBx3pAAD2AAA6Bx8BBx7HAAA8AAA2AAGCByDBByCJByBhAAEEAADSAABGAAA0AAAoAADQB2ylB1VbBzkFBzFZByMBAAA0BysHByjPByQJAAGqBySpAAHSBycRByVDAAGeByXLAAA2ByZhAABgBybjAAHQAABmByijByfDAAByByhLAAA2AACEAAB8BylhAABgBypJByoLAABGAAAwByrpAAHSAAECByuhAABgBy-JBy5RByyDAAC-By4fBy1LAABGBy3PAACcAAAwAAGIBy9jBy8DAAByAAAeAADoBzEPBzDLBzCfAAA-AAGIAADGAAAOBzPfBzIHAACUBzKpAADeBzOBBzNhAAEgAADSAAEIBzjhBzaJBzTBAAEgBzZHBzWPAAEoBzYLAADKAAAwAAA8BziPBzdBAAEgBzhHBzgLAAA2AADEAAA8AAAsAADSB0aZB0BLBzoJAABGBzyPBzxHBzsBAABWBzufAAA-BzwhAABgAAGcAABYBz0hAABgB0ABBz7RBz6fBz5HAAA8AABYAAGABz_jBz-DAABkAAAcAAD8AAF6B0ZPB0YHB0RBB0GfAAA8B0MjB0JDAABkB0LRAAHWAAAcB0QRB0PDAAGeAAGgAAESB0XJB0UhAABgB0WfAACcAAGcAAAAAABYAAAwB0sfB0dpAADeB0rBB0kPB0jHB0ihAADmAADSAABYB0qLB0pJB0oHAAGyAABYAAEQAAAwAAHwB1UBB1BJB1AhB03DB00PB0zHAAAOAABYB02LAADKAAAwB0_RB08PB07HAAAOAABYB0-LAADKAAAwAAAcAADSB1TPB1KRB1JHB1IhB1HLAAHKAADEAADSAABYB1SjB1RLB1QhB1PDAABmAAAcAADSAADEAAESAAAsAAEaB2FFB1uPB1bHB1apAAHSAAGSB1lBB1ehAAEgB1kZB1jfB1ipAAHUAAGSAACWAADSB1tZB1sfB1rhB1qpAAD2AAGSAAGUAACWAAGWB2ELB17JB1yBAAAAB10hAADKB16HB15ZB14pAAHSAAGSAADSAAGUB2DhB2CZB2BpB2AfAAD2AACWAAGSAACyAAGOAAAwB2xfB2qBB2XPB2WHB2ThB2MJAAAOB2SpB2PLAAFcB2RZAAA8AABGAAGSB2VZAAA8AADSAABYB2ppB2cZB2bHAAA8AABYB2oJB2jDB2iLB2hhAADKAADSAAAwB2nLB2mhAADKAADSAAAwAACyAAGSB2wZB2vhB2upAAD2AAGSAAGCAAA0AACWB4CpB4BfB3YZB23hAAD2B3LBB3CJB27HAAA8B3BFB2-LAAAAB3APAACcAAAwAABYB3KPB3JLB3GFAAAuB3IHAAA8AABYAADKAAEAB3XFB3WHB3RJB3QbAACUAADQB3VLB3UPAAA2AAEAAADKAADqAAEgB36BB3zJB3yhB3dPAAECB3hFB3gLAAAAAAAwB3pDB3oHB3nLB3mbAAGyAADQAAAwAABYB3xRB3wHB3vbB3uLAAGyAAAwAADQAABYAAAcAADSB35PB34bB33LAAA-AAEuAADQAAEsB4AbB3_HB3-FAACUAAEkAAFUAADQAAFYAADWCGRXCCITB9ZRB7MlB5LFB4KHAABYB4MjAABeB4wBB4bPB4QJAAF6B4SLAAAwB4YZB4VbAAA0B4XhAAEgAAHsB4ahAAEgAADSB4nZB4ebAAA0B4gfAAEaB4mLB4jJAAAAB4lhAAEgAAGAAAAoB4rJB4qhAAEgAADSB4vfB4upAAFiAAEQAAAsB5IZB5FhB48PB41JAAEAB43fAAD4B45LAAAwB47bAABgAAGyB4-bAABgB5AfAAD4B5ELB5DJAADKAAAOAAAoB5HDAAAcAABmB5KpAAFiAAEIB6LbB5sZB5PjAABeB5RfAACWB5dPB5ULAAAwB5WJAACyB5cBB5ZDAAAqB5bhAABgAADIAAAAB5fhAABgB5rJB5mBB5jHAAGWB5lLAABGAAA2B5qHB5pDAAAeAABmAAGIAAGAB5ufAACWB56PB5xLAAAwB55hB50JAAEAB54BB53HAADqAACwAAAAAADSB6KJB6DBB6ChB5_HAADqB6BLAADKAAA2AADSB6FpAAFiB6JhB6ILAADKAAAuAADSAAAsB6nPB6chB6PJAAEAB6RLAAAwB6bBB6UHAADqB6WjAABeB6aZB6ZfAAD4AACUAABGAAAAB6mBB6fLAAAwB6lJB6iHAAAOB6kpAAFiAAGkAAHsAAGCB7HLB66hB6zHB6sBAADqB6yZB6vfAAD4B6xJAADKAAGEAAA0B61JAADKB65ZB64fAAD4AACUAAGqB7GBB7BJB6-DAACEB7AjAABeAAGiB7FZB7EpAAFiAAECAADSAAGCB7LfB7KpAAFiAAA6AAAoB9YbB8DFB7uZB7RfAACWB7fPB7UBAAA0B7WLAAAwB7YJAACyB7aDAAAcB7ehB7djAAB2AADaAADKB7hBAAA0B7rhB7kDAAAcB7qLB7nHAABYB7pJAABGAAAOAAFaB7tHAABYAAGIB7wfAACWB76PB7zLAAAwB75JB72BAAF6B74HAABYAAA8AAEuB8CJB79HAABYB8BBB8ALAAAAAAFaAAA8AAAsB8zZB8UPB8HLAAAwB8JJAACyB8TBB8MHAAGWB8SpB8PjAAEUB8RDAAAqAAByAAEmAAAAB8eHB8XBAAGWB8ZfAACWB8dJB8cLAABGAAFaAAGGB8ypB8thB8ijAAB2B8kfAACWB8sLB8nJAABGB8rBB8qDAAAqAAByAAAOAAA2B8xJB8wLAABGAAA2AAEoAAEmB9XBB9EHB89JB84PAAAOB86LAADGB88fAACWAAFaB8_fAACWB9DPB9CLAAAwAAEuAAAsB9WpB9NPB9ILAAAwB9MJB9LhAAECAADSAAEuB9VJB9QjAAEUB9ULB9TDAACEAAByAAA2AAEqAAEmAAEkAADQCAZZB_AbB9dfAACWB99HB9gBAAGWB9oPB9jJAACyB9lFAABYB9nLAAAwAAAAB9yhB9rlAABgB9xLB9uFAABYB9wJAABGAAGGAAFaB98JB91FAABYB93LAABGB97lB96pAAFiAAH6AAEgAAGAB-hPB-AJAACyB-KlB-JDB-IjB-FBAABkB-HhAABgAAGIAAB6AAA4B-UFB-TDB-SjB-PhAADYB-RBAAA0AAGIAAB6AAA4B-gpB-XLAAAwB-fBB-eDB-dhB-cjAABmAAB6AADKAAA4AAAAAAEmB-3hB-klAABgB-qFB-pDB-ojAADYAAB6AAA4B-2pB-1LB-uJAABGB-0BB-zDB-yjAABmAAB6AAA4AAAOAAA2AAEmB-_JB--BB-7LAABGB-9FAAA0AAA2AAGIAAGAB_uFB_tlB_EHAABYB_QfB_HpAAFiB_JBAAEaB_LhAAD4B_PDB_OjAAByAAB6AAAWB_gPB_TLAAAwB_bBB_WhAAEgB_aDB_ZjAAByAAB6AAA4B_fDB_ejAAByAAB6AAA4B_sLB_nhB_mDB_ljAAByAAB6AAA4B_rJB_qBAAAAAAGIAAGAAAAoAADQCAYlB_xpAAFiCAHhCAGHB_7PB_2BAADqB_4JAAEAB_6LAAAwAAAACAFLCAEjB__BAADqCABJAADKCADfAAD4AAGEAAB6AAA6AAGkCAXBCAWHCARPCAMJAAAOCAQjCAPLAAAwAAHsAAB6CAVLCAUJAADGAAECAAA6AAGkAAGCAADQCCHhCBWBCAxlCAeHAADqCAgpAAFiCAiFAAEgCAwbCApPCAojCAnDAABmAAAWAAB6CAvJCAuDCAtjAABmAAB6AAAWAAEQAAGkCBHPCA4FCA1LAAAwCA3JAAF6AAEuCBGbCA_HCA8JAAAOCA-LAAAwAAEuCBFpCBCLAAAwCBEJAAECAAEuAAEmAADQCBVbCBKfAACWCBUJCBTLCBOHAADGCBSDCBRjAABmAAB6AAA4AAFaAAAsAADQCBuFCBZHAABYCBlPCBkpCBdlAAFiCBjDCBgLAAAwCBiJAAECAAEuAACeAAEICBtfCBspCBplAAFiCBrbAACWAADQAAEIAAA8CCGlCB9PCBypAAFiCB8bCB1LAAAwCB7HCB6jCB5JAAEAAAAAAAB6AAEIAAA0CCFbCCApAAFiCCEJCCDLAADKAAFIAAEQAAA0AAEkAADSCGQbCErZCDWFCDVlCCOBAAA0CC8RCCffCCSjAAHcCCUHAACUCCaPCCXDAAHeCCZhAABgAABmCCchAABgCCeDAAHeAABmCCxPCCojCCjJAAHiCClHAABoCCnLAABwAADCCCuHCCrDAAAeCCthAABgAABmCCwhAABgAAGICCzhAABgCC7HCC2pAAHSCC6JCC5LAABGAAB-AAECAAGICC-hAABgCDOHCDHPCDCLAAA2CDGDCDFjAAByAAB6AACSCDJfAACUCDNjCDMDAAByAACSAAB6CDUDCDTfCDSjAAByAAB6AAGIAACSAACQCEqlCD_fCDsRCDbhAABgCDrBCDeHAAA8CDoPCDhLAAA-CDjjAAHcCDlJAACcCDnpAADeAAFeCDqpAADeAAFeAAHuCDupAADeCD2LCDxhAABgCD1BCD0HAAA8AAFeAAHuCD-PCD7BCD6HAAA8AAFeCD9hAABgAAHuAAB-CEpHCEaRCERPCEOBCEFjAAHYCEHLAABWCEJJAAAOCELDAAAeCENhAABgAADICEQhAABgAAHuCEThAABgCEZBCEYJCEXLAABGAAC8AAGAAAHuCEchAABgCEoBCEjPCEijCEhDAABkAAAcAAB6CEnjCEmDAABkAAAcAAB6AAHuAABaAACQCGPlCFcfCFLRCFCFCExpAADeCEzHAACUCE7PCE2LAAA-CE6BCE5hAAEgAADSAAEICFBJCFABCE_LAAAAAAB-AAEIAAEQCFKBCFFpAADeCFJHCFIhAADmAADSAAFeAAF-CFNpAADeCFVBCFUhCFRHAADmCFTFAAEgAAFeAADSCFbFCFajCFZDAAByAACeAAB6AAF-CF0FCFzhCFuPCFhBAAEgCFtHCFoRCFljAABoCFnDAAAeAAFQCFqJAAEoCFsLAAA2AADAAAA8CFyJCFxLAADKAAC8AAAsAADSCGOHCF_PCF-hCF9BCF6JAAAOCF8LAAHKAADAAAF-AADSCGNJCGMBCGHRCGGhCGFLAADKAAC8AADSCGLLCGKhAADKAADSAAC8AAF-AAAsAABaAACQAABQCJJfCJIpCH3bCHCZCGXlAADeCG7FCGaBAAA0CGchAAD2CGeHAACUCG6TCGrRCGmLCGjPAAA-CGlJAABGAAAOCGqJCGpPAACcAAHKAADKCG5jCG4DCGzJCGwLAABGCGyPAACcAAHKCG3LCG2PAAA-AAAOAADKAAAeAAB6AACQCHBHCG-BAAA8CHAhAAD2AAEgAAHaCHElAADeCH2TCHVFCHORCHJHAACUCHNBCHMhAAIKAADSAAEOCHUhCHRBAAIKCHTHAACUAAEOAADSCH1BCH0HCHpJCHeRCHbDAABECHdjAADcAAByCHgPAAAOCHojCHjLAAGyCHnDCHmhAABmAADSAACCAAB6CHvjCHuLCHtPAAA-AABCAAEuCHzLCHyPAAA-AABCAAEuAAHaAAEkAACQCIlZCIeFCIdlCH8BAAHUCIOPCH_hAAD2CIBHAAHSCINTCIIRCIFjAABeCIHDAAAcAABmCIMDCILjAAByAAB6AAAeAABQCIQhAAD2CIcTCIXRCIUDAAAcCIWjAABeAABmCIbDCIajAAByAAB6AACSAABQAADQCIghAAD2CIkBCIjHAAA8AAHqAAGCCJHlCI2FCIvLCIuhCIrBAAEgCItHAAHSAAEOAADSCI1JCI0hCIzPAAECAABIAADSAABGCJGBCI_PCI-hCI7LAAFcCI9JAAECAABGAADSCJFJCJELCJDhAADKAADSAABIAABCAAA0AADQAAAyAAAgCcSPCUBLCO8JCLJFCJQBAAAACJSHAAA2CKcXCJ1fCJklCJXTAAAwCJfRCJajAABwCJcDAACCCJehAADKAABmCJhZAACcCJjpAAFcAAEICJmbAAA-CJ0nCJvRCJqjAAESCJshAAGACJuDAACCAABmCJxZAACcCJzhAAGAAABgAADQCKbZCJ4bAABGCJ6TAAAwCKMRCKDlCJ-jAABwCKAhAADKCKCDAACCAABmCKLnCKKpCKHjAAB8CKJVAAAyAABQAADeAADQCKUhCKPlAADKCKTVCKSpAAECAADeAABQCKajCKZDCKYlAAByAADmAABAAADiAAA8CKsfCKppCKghAAECCKiZAACcCKklAAFcCKoTCKnbAAA-AABgAADqCKrZAACcAAEICLIZCKvbAABGCLHTCLClCLBVCK6RCK1jAABeCK3hAADKCK5nAACQAAGICK8hAADKCLAjCK_nAACQAAGIAADoAAAgCLGpCLFhAAECAADmAADeAACWAAA8CNDbCL8lCLNfAAA-CLdXCLQTAAAwCLSZAABGCLUhAADKCLYBCLXpAAFcAAD2CLcVCLbpAAFcAAD2AAF-CLfZAABGCL7VCLihAADKCLwBCLrRCLoTCLnnAACQAADSCLqHAAAOAABYCLvjCLupAAFcAAD2AADyCL6TCL1RCL0nAACQAADSCL5jCL4nAACQAADSAADyAAEaAAAgCL-ZAABGCM0BCMBHAAAOCMzpCMcTCMFXAAAwCMPRCMIfAAA-CMOVCMLjAAG0CMNDAACEAAByAAAgCMRfAAA-CMbjCMaVCMZDCMWhAABmCMYnAAB-AADSAAAeAAAgAABoCMyXCMpRCMmnCMhjAAB8CMjVAAAyCMlfAAA-AABaCMohAAECAADSCMvVCMsnAAAyCMuhAAECAADSCMxhAAECAAEKAABYAAHSCNCpCM_TCM-nCM5fAAA-CM7XAAAwCM9VAAB-AAAgAAEkCNBhAAECAAEgAAFKCN7lCNgTCNHXAAAwCNJpAAFcCNfVCNMhAADKCNeBCNRRCNQHAAAOAAGkCNZfCNUnAACQCNYjCNXHAAAOAAGkAAB8CNdjCNcDAADaAAEYAAEUAAHyAACuCNwfCNjhAADKCNtBCNmHAAAOCNsXCNpnAAFaCNrpAAFcAAGkAABYCNvZAACcAAA0CN6XCN5HCN0hAADKCN2BAAAOCN4pAAFcAAHyAACUAACWCOtpCOWTCN_hAAECCOVBCOCXAAAwCOKRCOFHAAAOCOJnCOIVAAB-AAHqAADQCOOfCONZAACcAABgCOUDCOTjCOSHAAAOAACUAAHcAAEYAAEgCOcfCOZhAAECCObZAACcAABgCOsXCOrVCOiRCOhnAAAyAADQCOkhAAECCOqBCOpDCOonAAAyAADQAAAcAAEgAABQAACWCO7HCOwBAAAOCO6ZCO3XCO2hCO1fAACcAADeAAEgCO5fAACcAADeAAA0AAGkCSuBCSPhCP2FCPBlAAEgCPhTCPOfCPFbAAA-CPNnCPIXAAAwCPKVAAHuCPMZAAAuAABUAADQCPQXAAAwCPgVCPTnAAHuCPZRCPYZCPXbAAA0AADQAABUCPfjCPeZCPdbAAA0AADQAABUAAESAAAgCPlbCPkZAAA0AABUCPpfCPoZAAAuAABUCP1XCP0VCPxRCPwnCPvpAAAyAADeAADQCPzpAAH6AADeAABQAACWCREbCP5fAAA-CQbXCQaZCP9TAAAwCP_lAABgCQPRCQCHAABWCQInCQFjAAB0CQHDAABsAAByCQOVCQLjAAB0CQNDAABsAAByAABaCQRHAABWCQZVCQYpCQXDCQWjAABmAABeAAAcAAHSAABaAABUCRDVCQglCQfZAABgAABUCQ0nCQnRCQkDAACSCQmjAAB6AAByCQvpCQqTAAB-CQuDCQtZAAB4AABUAAAcCQzDCQyjAABmAAEUAAFoCRCTCQ9RCQ8ZCQ5DAAAqCQ7jAAB2AAByAABUCRBjCRADAABmAAHIAAESAAFYAAAgCRqXCRHTAAAwCRpVCRgnCRLfAAH8CRXRCROpAAAyCRWHCRRjAAB6CRTDAAAeCRVlAAHKAAByAACUCRfHCRalAAHKCRejCRdDAABmAAAcAABeAACUCRolCRjHAAHKCRnfCRmpAAFcAAGkAACUAADQAABQCR6fCRxpCRulAAFcCRwZAAD2AABUCR5HCR0nAAGICR4VCR3lAAHKAADQAAAyAAGkCSOVCSNTCSClCR_nAACQCSBHAAHKAACUCSIRCSHnCSGpAAB-AADeAADQCSMDCSLjAABmAAHcAAEYAACWAAAgCStZCSobCSTfAAA-CSfXCSWHAABWCSepCSZTAAAwCSbFAAA0CSdlAAFcAABiAAIQCSnpCSiHAABWCSkFAAA0CSmlAAFcAABiAAIQCSslCSrpAAFcAAIQAAFuAABUCTMFCSxHAAA2CTLfCTKpCS_XCS2lAAFcCS4bAAA-CS-nCS7VAAAyCS9TAAAwAABQAADQCTBlAAFcCTJZCTEhAAD2CTITCTHbAAA-AAFuAADqAABUAAAGAAFqCUAbCTPfAAA-CTjXCTapCTXnCTUTAAAwCTWVAAAyAACkCTZlAAFcAAHECTiHCThZCTghCTflAABgAAHOAAIQAABUAAAGCT_HCT-TCT9ZCTupCTrnCTqVAAB-AAAgCTtlAAFcAAHECT2RCT1VCT0lCTzhAABgAAIQAAHOAAAgCT8VCT7lCT6hAABgAAIQAAHOAAAgAABUAAGaAAFqAAC6CZtJCZsbCXVXCWalCUZTCUIfAACWCUQFCULHAABYCUNZAACyCUPBAAF6AAA8CUSZAACyCUUpAAFiCUYHCUXhAAEAAAD2AAACCV1FCUqHCUdZAAGqCUfhAAEoCUlRCUipAAHSCUkfAACUAAD2CUpVCUonAAHaAADSAAAkCU-ZCUtfAACcCUvhAABgCU3RCUyDAACsCU0jAAHiCU2BAAA0AABmCU9VCU6nAAHgCU8BAAA0AAGIAAAkCVefCVTRCVKnCVDjAAESCVFDAAHICVHBAAGGCVJpAADeAAEICVMpAADeCVSBCVPDAACGCVRhAAEgAADSAAEICVZhCVWpAADeCVYBAAEgAAEICVdVCVcnAAH8AADSAAAkCVihCVhBAAEgAAA8CV0BCVtRCVspCVnDAACGCVrnCVqVAAAyAAAkAADSAAD2CVzVCVynCVxpAAAyAAD2AADSAAAkAAA8CWRZCV4fAACcCWQHCWFRCV8jAAHiCV-BAAAOCWAhAABgCWEnCWDVAAHgAAAkAAIICWPVCWInAAHgCWODCWLhAABgCWNBAAAOAAIIAAAcAAAkAAACCWZBCWUHAAAOCWYpCWXfAADeAAACAAE6AAE0CXIFCWnTCWeZAACyCWgfAACWCWmhCWjBAAF6CWlpAAECAAFgAAE4CXBZCWqfAACcCW4RCWtBAAA0CW3nCW2pCWxjAAB8CWzDAACsCW1hAAECAABmAAFgAAEwCXAVCW7HAAGqCW_pCW-nAAAyAAEwAAFgAAAkCXHhCXGnCXFpAAECAAFgAAEwAAE4CXUpCXLhAAECCXTnCXOVAAAyCXSTCXRZAACyAAE4AAAkAAEwAAFgCYFfCXepCXZhAAECCXbZAACcCXdlAADeAAE4CYElCXtHCXiZAACcCXonCXlBAAAOCXnFAACUAAE0CXqFAACUCXsBAAAOAAE0CYDFCXwZAACcCYCVCX1nCX0BAAGGAAEICX9RCX8TCX7BCX6hAAEgAADSAAEIAAF0CYBjCYADAAByAAAeAAB8AACuAAE6AAFgCZrVCZqTCZHFCYylCYRhCYMHAAEoCYOBAAEgCYQZAABgAAA8CYjZCYUHAAGqCYcRCYXBAAA0CYZjAABeCYbDAAAcAABmCYgjCYfDAAByAAAeCYiBAAA0AADoCYnRCYmnAACQAADSCYxjCYsHCYrnAACQAADSCYwBCYvDAAByAAAeAAA8AADyCZCZCY1BAAA0CY3HAAGqCZBhCY-RCY7jAAB2CY9pAAECAAFgCZApAAECAAFgAAFsCZGhCZFpAAECAAFgAAE4CZflCZeHCZLnAACQCZVjCZShCZPDAAGQCZRRAABeAAEMCZUBAAAOAAIICZdRCZYBAAAOCZchCZbZAABgAAE0AAIIAAESAAACCZppCZihAAECCZoBCZnnCZmHAAAOAAACAAEwAAEgAAFgAACqAAAgAABMCcRZCcQbCa5BCaWlCZzFAAA0CZ5fCZ2hAABgCZ4pAADeAAIQCaNXCaMHCZ9TAAGWCZ_hAABgCaHDCaCRAAAeCaGVCaFnAAIMAAHMAAAkCaLRCaKjAAHYAADIAAAcAAACCaVVCaUTCaRnAACQCaThAABgAAHMAACqAAAgCaYFAAA0Ca4pCadfCachAAD2AADKCavXCauhCatnCaoRCajjAAB8CalTAADUCanVAAAyAAAkCaqTAADUCasVAAAyAAAkAAEwAADKCa3nCa2HCa1TCa0VAAGKAAAgAACqAAACAAEwAAFgCcPFCbklCbNfCa-pAADeCbKXCbBTAACWCbFRCbEHAACUAAAGCbJVCbIHAACUAAAGAAAkCbMHAACUAAAGCbjHCbUXCbRpAAHSCbThAABgAAIQCbWpAAHSCbiVCbdRCbcTCbbhAABgAAIQAACqCbhDCbgjAAByAAEUAABOAAAgAAFqCb8TCbxfCbwpCbvnCbqXAACWCbsHAACUCbuhAAD2AADKAAEwAAFgCb7HCb0XAABYCb6pCb5nCb4VAAFeAAAgAAEwAAFgAAFqCcIXCcHhCcGpCcBfAAD2CcFVCcEnAAAyAAEwAAAkAAFgAADKCcOpCcNfCcMhAAD2AADKAACqAAFgAAAAAABMAABUCiifCihpCfoXCeNnCdATCcZlAADWCcbbAACWCcpFCceHAABYCckBCchhAAGcCcjZAAEaAABgCcoZCcnhAAD2AAFwAAEGCc_HCcwBCcthAAGICcvZAAA8AABgCc-ZCc3RCc0jAAB8Cc2DAAAeAAByCc5VAAAyCc9DCc8hAAD2AAEgAACYAAA0AAFyCdCVAAAyCdiFCdHlCdGbAADeAABQCdRZCdQbCdLhAAD2CdNHAACUCdPBAAA0AADwAABQCdhbCdghCdbRCdWjAAB8CdYHAACUCdaBAAIKAAEGCddBAAIKCdfHAACUAAEGAAEKAABQCd6RCd5HCdmjAAB8CdwBCdpZAAA8CdvbCdslAADeCduhAAGIAAEKAABQCd4ZCd3bCd0hAAD2Cd2lAADeAAEgAABQAAF-AACaCeMbCeFBCeEHCd_hAAGICeBZAAA8CeDlAADeAAEKAACaCeLZCeIhAAD2CeKlAADeAAEgAAF-AABQCe1lCeQbAADeCeiFCebZCeUTAAFiCeWhAAD2CeYHAAHSCeaBAAHUAAGMCehhCeeBAAEgCegHAAHSAAEGAADSCeqZCelhAAD2CepBCeoHAAA8AAFyAAGCCe0BCezLCeyJCevTAAFiCexhAADKAADSAABUAABMAAA0CfnbCfKFCfBZCe6TAACWCe8hAAD2Ce-HAACUCfABAAA0AAGMCfJhCfETAACWCfGBAAIKCfIHAACUAAEGAADSCfSZCfRHCfOBAAA8CfQhAAD2AAEgAAEiCfmBCflHCfkLCfXTAACWCfjhCfeRCfbjAADoCfdDAAAeAAByCfijCfhDAABmAAAcAABeAADSAAEwAAEiAAEkAADQCg2bCgTHCf6ZCftFAACUCfvBAAA8CfxlAADeCf1TCf0hAAD2AAEgCf5JCf4LAABGAAAwAAF6Cf8lAADeCgKTCgBnCgAVAAFEAABKCgJJCgEFAACUCgIBCgHLAAGyAAEwAAEkAABUCgSJCgRLCgOBAAGyCgQFAACUAAFOAAAwAABUCgpBCggFCgXZAAA0CgZhAAIKCgfJCgcLAAAACgelAADeAAE4AABUCgilAADeCgoTCgnnCgmVAAFEAABKAAEiAABYCg1ZCgshAAD2Cg0JCgvlAADeCgzTCgyLAABGAAHKAADqAAAOAAEGChsZChTFChGlCg7HAAHSCg9BAAHUChFTChEVChBhAAD2ChDnAACQAAGMAABKAAGYChSTChJhAAD2ChRJChQLChNHAACwChPBAAAAAAFwAABMAAFuAAGYChrHChqLChXBAAA8ChZhAAD2ChpJChonChnVChiRChfjAAB6ChhDAAAWAABmChmTChllAACQAAEgAAGYAABKAAGCAAC6AABMAAFyCigJCifLCiSBChxFAAAACiRHCh-hCh5DCh2nAAGICh4lAADKAADQCh7nAAGICh9lAADKAADQCiQTCiJDCiIlCiDRAACECiHVCiGnAACQAADSAABKAABgCiPjCiORCiNlAABeAABgAAC2AADYAAGYAAFyCieHCidFCiWlAAHSCicTCibnCiaVAAFGAABKAADQAAGYAAA0AAEGAABMAABUAAAIAAAE"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1058
