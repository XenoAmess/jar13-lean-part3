module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1396

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1920, 1856, 1728, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 80, 129, 132, 136, 144, 257, 258, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [257], [129], [258], [68], [513], [132], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1590, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33334, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨33376, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨17504, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨461, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (1,8)], [66]⟩⟩,
  .edge ⟨17462, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨411, ⟨[(1,6), (2,6), (0,7), (2,7), (0,8), (1,8)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33541, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1632, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6528, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨6221, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨12291, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨39752, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10264, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨51272, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨6952, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨21248, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨11051, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨18472, ⟨[(0,7), (3,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨215808, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨86, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨1694, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨25606, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57350, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨196992, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨7301, ⟨[(1,6), (4,6), (0,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1285, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨202752, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨19072, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨337920, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨327704, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨608256, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨655461, ⟨[(1,6), (4,6), (3,7), (4,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨655784, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨565296, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨950325, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨434181, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨36869, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786480, ⟨[(2,7), (3,7), (2,10), (3,10)], [132]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12373, ⟨[(1,6), (4,6), (2,7), (4,7), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨798821, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨19528, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1067080, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114752, ⟨[(3,5), (4,5), (0,8), (3,8), (0,10), (4,10)], [257]⟩⟩,
  .edge ⟨19584, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨412440, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨412952, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (0,9), (3,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨804888, ⟨[(0,7), (2,7), (0,9), (3,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨656128, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨405504, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨340709, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨328368, ⟨[(2,7), (3,7), (0,8), (3,8), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨811008, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨393301, ⟨[(1,6), (4,6), (2,7), (4,7), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨418560, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨590464, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨21760, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨675840, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨590309, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨1736, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨198472, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨590920, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨347142, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨346160, ⟨[(2,7), (3,7), (0,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨393219, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨393624, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1224, ⟨[(0,7), (4,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41040, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688584, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393678, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨20531, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333827, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12696, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨24624, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨216069, ⟨[(3,5), (4,5), (1,6), (4,6), (0,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨215091, ⟨[(1,6), (2,6), (2,7), (3,7), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨12750, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (1,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨206851, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨38144, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨435456, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨42136, ⟨[(0,7), (2,7), (0,8), (4,8), (2,9), (4,9)], [129]⟩⟩,
  .edge ⟨799488, ⟨[(1,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨827392, ⟨[(3,5), (4,5), (2,9), (4,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨787150, ⟨[(2,6), (4,6), (0,7), (4,7), (0,8), (3,8), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨799437, ⟨[(1,6), (4,6), (0,7), (4,7), (0,8), (3,8), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨369280, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨41731, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨40966, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨42243, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨622664, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨413744, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨327758, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328067, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨624640, ⟨[(3,5), (4,5), (0,9), (4,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨680, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨10318, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨196685, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨17576, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨787462, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1845320, ⟨[(3,5), (4,5), (0,7), (4,7), (0,9), (2,9), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨787203, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨49206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨34888, ⟨[(0,7), (4,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨395014, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨797517, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨403533, ⟨[(1,6), (4,6), (0,7), (4,7), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨245805, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨197765, ⟨[(1,6), (4,6), (0,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨8008, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨399384, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨395088, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨7496, ⟨[(0,7), (4,7), (1,8), (4,8), (0,9), (1,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨335696, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1065056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1180416, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩,
  .edge ⟨821272, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (4,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨24678, ⟨[(2,6), (4,6), (3,7), (4,7), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨787536, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1835088, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨787285, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨589864, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨197416, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨35968, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨656640, ⟨[(3,5), (4,5), (1,8), (4,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨403840, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨428422, ⟨[(2,6), (4,6), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35205, ⟨[(1,6), (4,6), (0,8), (1,8), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨232704, ⟨[(1,8), (4,8), (0,9), (4,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨394502, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨362502, ⟨[(2,6), (4,6), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨35368, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨231429, ⟨[(1,6), (4,6), (0,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394032, ⟨[(2,7), (3,7), (1,8), (3,8), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨559144, ⟨[(3,5), (4,5), (0,7), (3,7), (0,9), (4,9)], [129]⟩⟩,
  .edge ⟨404264, ⟨[(0,7), (3,7), (1,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨796712, ⟨[(0,7), (3,7), (0,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨426758, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨376878, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨442798, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨49581, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,8), (1,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819206, ⟨[(3,5), (4,5), (2,6), (4,6), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨688133, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1572960, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197960, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13877, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨451016, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨385096, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨819280, ⟨[(3,5), (4,5), (2,7), (4,7), (2,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨674176, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨426832, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13981, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (0,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨362576, ⟨[(2,7), (4,7), (0,9), (4,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614424, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨786534, ⟨[(2,6), (4,6), (3,7), (4,7), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨412134, ⟨[(2,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨18917, ⟨[(1,6), (4,6), (3,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨413798, ⟨[(2,6), (4,6), (3,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨20581, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨399438, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨869, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨394086, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨557152, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨428496, ⟨[(2,7), (4,7), (0,8), (1,8), (0,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨329424, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1311896, ⟨[(0,7), (2,7), (0,8), (4,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨787608, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (4,8), (2,10), (3,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1311384, ⟨[(3,5), (4,5), (0,7), (2,7), (0,8), (3,8), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨787096, ⟨[(0,7), (2,7), (0,8), (3,8), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1329176, ⟨[(3,5), (4,5), (0,7), (2,7), (0,9), (3,9), (2,10), (4,10)], [129]⟩⟩,
  .edge ⟨1310726, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1179653, ⟨[(1,6), (4,6), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1335296, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨14160, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨14086, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨442421, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394805, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41520, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨797312, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨656389, ⟨[(3,5), (4,5), (1,6), (4,6), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1049427, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6171, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨53331, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨11822, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨405037, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (3,7), (0,9), (2,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨346883, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨346965, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨328149, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨805251, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨805333, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨217128, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨525408, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208920, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨819, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨18867, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨346214, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨804942, ⟨[(2,6), (4,6), (0,7), (4,7), (0,9), (3,9), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨19227, ⟨[(1,6), (2,6), (0,7), (2,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨656467, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨37320, ⟨[(0,7), (4,7), (0,8), (1,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1704019, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨786859, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨25240, ⟨[(0,7), (2,7), (0,8), (3,8), (2,9), (3,9)], [129]⟩⟩,
  .edge ⟨19486, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (2,7), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655411, ⟨[(1,6), (2,6), (2,7), (3,7), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨673819, ⟨[(1,6), (2,6), (0,7), (2,7), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨19277, ⟨[(1,6), (4,6), (0,7), (4,7), (1,8), (3,8), (0,9), (3,9)], [66]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨33480, ⟨[(3,5), (4,5), (0,7), (4,7), (0,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨207664, ⟨[(2,7), (3,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [132]⟩⟩,
  .edge ⟨600835, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨601094, ⟨[(3,5), (4,5), (2,6), (4,6), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨600112, ⟨[(2,7), (3,7), (0,9), (2,9), (0,10), (3,10)], [132]⟩⟩,
  .edge ⟨10928, ⟨[(2,7), (3,7), (0,8), (3,8), (0,9), (2,9)], [132]⟩⟩,
  .edge ⟨218184, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨10627, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨665643, ⟨[(1,6), (2,6), (0,7), (3,7), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨679939, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨25859, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨797824, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨21509, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨353352, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨208974, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨525366, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨414800, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨234624, ⟨[(0,8), (4,8), (1,9), (4,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨525480, ⟨[(3,5), (4,5), (0,7), (3,7), (0,8), (4,8)], [129]⟩⟩,
  .edge ⟨666032, ⟨[(2,7), (3,7), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [132]⟩⟩,
  .edge ⟨222488, ⟨[(3,5), (4,5), (0,7), (2,7), (1,8), (4,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨214312, ⟨[(3,5), (4,5), (0,7), (3,7), (1,8), (4,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨340045, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨208720, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20904, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (3,9)], [129]⟩⟩,
  .edge ⟨418216, ⟨[(0,7), (3,7), (0,8), (1,8), (2,9), (3,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨352296, ⟨[(0,7), (3,7), (2,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1311491, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,10), (4,10)], [66]⟩⟩,
  .edge ⟨385413, ⟨[(3,5), (4,5), (1,6), (4,6), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1583150, ⟨[(3,5), (4,5), (2,6), (4,6), (0,7), (3,7), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1310800, ⟨[(2,7), (4,7), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1875, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1572918, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨361291, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1114184, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨347395, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨1132544, ⟨[(3,5), (4,5), (0,9), (3,9), (0,10), (4,10)], [513]⟩⟩,
  .edge ⟨17715, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨340776, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨340352, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨345387, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (3,7), (1,8), (4,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨196635, ⟨[(1,6), (2,6), (0,7), (2,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨233502, ⟨[(2,6), (4,6), (0,7), (2,7), (1,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13104, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨1182, ⟨[(2,6), (4,6), (0,7), (2,7), (0,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨13158, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨10709, ⟨[(1,6), (4,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨363056, ⟨[(3,5), (4,5), (2,7), (3,7), (0,9), (4,9), (0,10), (2,10)], [132]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨333909, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨348592, ⟨[(2,7), (3,7), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [132]⟩⟩,
  .edge ⟨793368, ⟨[(0,7), (2,7), (1,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨1073232, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨601168, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1648720, ⟨[(3,5), (4,5), (2,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨614478, ⟨[(2,6), (4,6), (0,7), (4,7), (2,9), (3,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨614787, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨799144, ⟨[(0,7), (3,7), (0,8), (1,8), (1,9), (2,9), (2,10), (3,10)], [129]⟩⟩,
  .edge ⟨34846, ⟨[(2,6), (4,6), (0,7), (2,7), (0,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21659, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (2,7), (0,8), (4,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨25003, ⟨[(1,6), (2,6), (0,7), (3,7), (0,8), (1,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨590259, ⟨[(1,6), (2,6), (2,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨600166, ⟨[(2,6), (4,6), (3,7), (4,7), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨806915, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨377269, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1200128, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨348203, ⟨[(1,6), (2,6), (0,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨11984, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨328491, ⟨[(1,6), (2,6), (0,7), (3,7), (1,8), (3,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨206933, ⟨[(1,6), (4,6), (2,7), (4,7), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨692224, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨787715, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,10), (3,10)], [66]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BluNAtdHATsXAEpdAAGLAAAmAB-JAA9lAAKnAABgAAMVAABUAAOfAAAeAAQpAABWAAmjAATZAADcAAlRAAcBAAXhAAA-AAZPAACEAAbTAABcAABYAAebAAAcAAgPAACEAAihAAA-AAkTAABcAABYAACeAA8RAAxBAAwZAArFAAAWAAtDAAFsAAvbAAAcAACwAAIqAA7FAA6ZAA1PAAAUAA3hAAA-AA5TAAAiAABYAAIqAAEcAAD4AA_VAABUABBfAAAeABDbAAAcABljABURABLhABIpAABWABKnAABAAACmABPTABOnAABiAACmABTPABSnAAEqAACmAACsABeDABdZABYBAAFsABapAABWABcnAAB0AACmAACeABkBABjFABiZAAAWAACeAACwAACyAB9RAB2FAB1ZABqBAAAWABspAABWABuPAAAUABwTAAAiAB0hABzDAAAqAACCAABYAABkAB8BAB7DAB6ZAAFsAABkAACwAABKAACgACAfAAAeACCVAABUADynADJTACGhAABAACoRACJjAABiACblACMbAABqACSBACPDAADKACRFAAGeAACwACYFACVDAAGKACXZAAAiAAAYACaZAAAiAABMACdZAAAiAChBACgPAAA6AAHCACnFACmDAClPAAA6AAHCAACCAABMADIZACrjAAB0AC5lACubAABqAC0FACxDAAGKACzBAAAWAACyAC4BAC3DAAIcAACwAAA2ADBBAC8FAAAWADADAC_PAAA6AAAyAAECADHFADGDADFPAAA6AAAyAACCAAA2AACeADxbADMlAABqADgFADPhAABAADfPADaRADTBAAAKADVZAAAUADXDAADAADZjAAEqAACCADejADdZAAB0AACeAAEKAABoADwDADrBADkhAABAADmjAAGyADqPADpRAAGuAAEKAABoADvjADuZAAB0AABMAAFiAAAAAAFkAEOFAENbAEEjAEDlAD4hAAA8AD6pAABWAD8ZAABkAECRAD_PAAD6AEBTAABuAABYAACeAABOAEMRAELZAEIBAAAWAEKDAADAAAGaAAIqAAD4AABGAEoDAEfjAEebAEdlAEUhAAA8AEWZAABkAEcRAEZTAABuAEbPAAD6AABwAACeAABOAABGAEnBAEmRAElbAEkZAAAYAAIqAABGAAD4AAEcAAG-AErfAADOAMBbAIIZAEvJAAAcAGXFAFelAEzDAADAAE1BAAAWAFHRAE4PAAAUAE6hAAA8AFCTAE9nAACkAE_LAAAgAFBjAABkAAGaAFGnAFFpAADIAABYAABwAFTnAFKLAAEQAFMhAAA8AFQPAFPVAACGAAHqAFSjAABkAAAyAFVjAABkAFdTAFcVAFZPAAB4AFbhAAA8AAAyAAD4AABiAFgBAAAWAF4RAFjVAADgAFlDAADAAF3jAFohAAA4AFuTAFrLAAAgAFtnAABiAABOAFwPAAAUAF2LAF1nAF0pAAEeAABYAABwAABoAACCAF6DAADAAGMLAGHnAF-hAADyAGGPAGBVAACGAGDTAAC-AGFpAAEeAAHWAAC6AGLTAGKVAAASAAIsAADKAGWTAGVVAGQPAAB4AGUhAGTjAAA4AACCAAC6AAHqAAGEAHVLAGynAGjRAGcTAAAgAGePAAAUAGghAADyAGipAAEeAABYAGlVAAGAAGnlAAEQAGxBAGqDAAAYAGwjAGthAAA4AGvpAAEeAAFWAAECAAA2AHCRAG1TAAAgAG3PAAAUAHBhAG6jAAA4AHABAG9DAAAYAG_lAAA8AAEaAAEcAABwAHOjAHFlAABkAHNDAHIBAAAYAHMTAHLVAAASAAA2AAAQAAEaAHUBAHTTAHSVAAASAAD4AABiAAEcAIHDAHYBAAAYAHyjAHpRAHchAAA4AHePAAAUAHmTAHhnAABiAHjVAADaAHllAABkAABOAHolAABkAABoAHrhAAA4AHtlAABkAHxPAHwVAACGAAA2AAIeAIGlAH9RAH2VAADgAH8nAH5PAAAUAH7hAAA8AADYAAEcAIFnAIAhAAA8AIEPAIDVAACGAAA2AAAyAAEcAAFgAADMAKUnAI7VAIMJAAAcAIOLAAGAAIqlAIdFAISDAADAAIUPAACGAIWhAAA8AIcBAIZjAADUAIbRAAA2AAAyAACOAIfPAACGAIhhAAA8AIpBAIoDAIlRAAIsAInjAACCAAAyAADMAABMAI6jAItRAAD4AIzFAIwhAAB8AIyPAACGAAICAI5TAI2PAAB4AI4hAAB8AAICAAAiAAC2AKTRAJiLAI_lAAEQAJBhAADyAJVjAJKBAJFDAAGwAJHFAABCAJJpAAEeAAFWAJUFAJNJAAAcAJPTAABiAJRpAAEeAJTPAABEAABYAABMAJdFAJYDAADAAJcPAJbBAAAKAACCAAHCAJhBAJgpAAEeAAIgAABMAJkJAAAcAJ-FAJvlAJoDAADAAJsjAJrBAADUAACOAJupAADIAAIgAJ9jAJ4BAJzhAADCAJ1PAAAKAJ3TAABiAABoAJ6TAABiAJ8DAADAAACOAAC2AKSDAKRBAKIlAKDhAAA8AKFjAACCAKHPAAGuAAHCAKQjAKLhAACcAKNTAABiAKPPAAGuAABoAAC2AABMAAAMAAByAMAjALXRAK4FAKnBAKalAADUAKchAADCAKePAAAKAKmTAKhDAADAAKjLAAFAAKlJAAAcAABOAABwAK1lAKqJAAAcAKsDAADAAKuhAAA8AKwPAAD6AK0TAKzLAAEOAACOAABwAK3DAADAAAIcALIlAK7JAAAcAK9hAAA8ALFTALALAAEOALEDALDBAACCAABMAADMALHPAAD6AABwALWDALVBALMhAACcALOPAAGuALUTALRJAAAcALTLAAAkAABOAABwAABMAAEaAL_VAL-TALbPAAB4ALtFALeDAADAALmBALhlAADUALjJAAAcALlLAAASAABOALslALpJAAAcALrLAAASAACOAAIcAL3lALwJAAAcAL2BALzDAACCAL1LAAASAADMAABMAL9DAL6JAAAcAL8LAAASAABOAAEaAAAiAAByAAB0AQxlANwJAM1VAMGnAADsAMsjAMVRAMKTAADeAMQFAMNPAACEAMPhAAA-AABwAMShAAA-AMUPAACEAABwAMfFAMYBAABsAMaDAAAqAMcPAACGAMehAAA-AAIOAMrDAMihAAA-AMkPAACGAMqTAMnBAACCAMpZAADcAABMAABwAAAwAM0ZAMvPAACGAMxRAADgAMzhAAA-AAAyAAB0ANXFAM4DAAAqANSRAM_jAM8BAABsAM-ZAADcAAAYANNZANCBAAAWANMnANFpAADuANHTAAIEANJhAAA-ANLPAAAUAABYAAGyANRnANQpAADuAAIgAAB0ANWZANVBAAAWAACyAAByANvDANmBANjRANcjAACCANeZAAFsANinANhpAADuAAIgAAB0ANlZAAFsAAByANuZANpjAADcANtnANspAADuAAFYAAEcAABMAAAuAQwLAOdVAN0nAAGAAN2TAAASAOYjAONFAN-BAN7hAADCAN9PAACGAABwAOGDAOBRAAECAODhAAC4AOFPAACGAABwAOMRAOJhAAEgAOLPAACGAABwAACuAOXDAOUhAORRAAEgAOTBAACCAAAQAOWPAACGAABwAAAwAOcZAObRAADgAABiAAB0AP1FAPqRAPJjAOsBAOjDAACCAOlhAADCAOnTAAFAAOpPAAAKAOrnAABCAABwAO2DAOvTAAFCAOxhAAC4AOzPAACMAO1nAAE0AABwAO8TAO5hAAD0AO7ZAAAgAAAYAPAhAO_ZAAA4AAAYAPEPAPDZAAAUAAAYAPInAPHpAAEeAABYAABwAPfZAPMBAAAWAPWnAPPhAADyAPRPAAAUAPTpAAEeAPVTAAAgAABYAPeDAPZPAAAUAPbhAAC4APdTAAAgAABwAAGyAPpnAPiDAAE0APkhAADyAPoPAPnBAAAKAAAYAAHCAAB0AP0ZAPxDAPujAAE-APwnAAE0AAD4APzBAAAWAACyAAByAQvDAQiZAQPBAP6hAACQAQERAP9TAAAgAP_PAAAUAQDnAQCpAAEeAABYAABwAQGjAACCAQOnAQNPAQKTAAC-AQMpAAEeAADmAAAyAAD4AQhRAQcjAQTTAAAgAQVhAAA4AQXPAAAUAQbnAQapAAEeAABYAABwAQgnAQfpAAEeAAFYAAEcAAA2AQuBAQtRAQmjAACCAQsnAQphAADyAQrPAAGUAAHCAAB0AAByAABMAAAuAACUATrnARuVAQ1LAAGAARVjAQ4RAAD4ARKFAQ7BAAFoARFTAQ-PAAB4ARAhAAB8AREDARDJAAAqAACUAAC6ARJJARIDAAAqAACuAACUARUDARNhAAB8ARPPAACGARTJARSBAAGOAAHYAACUAAAwARtZARgFARZRAADgARfTARcPAAB4ARehAAB8AAAyAABuARsDARjRAADgARrTARmPAAB4ARqBARphAAB8AAAyAABKAABuAAAwAABkATKRASjFASUjAR7LAR0BAABCAR2TAABiAR4hAADyAR6PAABEAACsASDBAR-hAADCASCJASBpAAFYAAFaAACUASFTAABiASTJASMhASJZAAA4ASLDAAAqAAAYASSPASPDAAAqASRZAAAUAAAYAACsAACUASiZASbLASYBAAAWASapAAEeAAFaAShJASeBAAAWASgDAAAqAACCAACUAABkATJDAS-jAStLASoTAABiASqhAADyASsPAABEAACsASvTAABiAS9JAS2BASzhAAHyAS1PAAAOAACsAS8ZAS5hAAA4AS7PAAAUAACsAABMAACUATIZATHBATCJAAFsATGLATFpAAEeAAFaAACUAABKAABkAAAuATkDATjZATijATXBATQJAAFsATWLATThAAA4ATVpAAEeAAFaAACUATZhAAA4AThFATcJAAAqATgLATfpAAEeAAFaAACUAAA2AACgAAByATqFATpBAToZAAAWAAByAACyAAAuAABqAgihAazPATwVAACGAXuRAVllAT0JAAA-AUiLAT3nAADyAT5TAAC-AUPdAT8bAAHUAUEFAT_BAAAKAUBDAAC4AUDZAAHQAAAYAUGZAAHQAUMBAUJDAAC6AULfAAAIAACwAUOfAAAIAABMAURjAAAyAUhZAUaFAUVDAAC4AUXBAAAKAUZbAAHuAAGyAUgBAUdDAAC6AUfbAAHuAAAuAAFoAAB0AVGFAUlDAAC4AU7bAUwfAUpjAAAyAUrZAAGQAUtdAAEmAUvnAACmAAB0AUyjAAAyAU0ZAAHuAU6nAU3dAABqAU5pAAHkAAIgAAIqAU9BAAAKAVDnAVATAABwAVCfAAC0AAFkAVFjAAAyAAGaAVQfAVJnAAC0AVPDAVMBAAC6AVOjAAAyAAFoAAG-AVeDAVTBAAC6AVVjAAAyAVdnAVcZAVZbAAHuAVbTAABwAAFkAABMAAEcAVkbAVjTAVinAABwAAG-AAAAAACwAWrnAVoLAADyAVqjAAAyAWWbAV_JAVufAACIAVwdAAEyAV4BAVzDAAAOAV1pAAHkAV3FAAAKAAFWAV6ZAACSAV-FAV9pAAHkAAIgAABMAWLFAWCfAAC0AWEBAAAKAWKDAWHZAACaAWJdAAIMAAC2AACCAWNTAABwAWVDAWUBAWRZAAAYAWTdAAIOAAC2AAFiAAAAAWYfAAC0AWiFAWbTAABwAWhJAWeBAAAKAWgDAAAqAACCAAFkAWqDAWpBAWmJAAAOAWoTAABwAAFkAABKAACwAXVFAWuBAAAKAXIbAW9ZAWyJAACSAW8LAW1TAAC-AW3dAAHQAW5DAACaAW7jAAAyAACCAABOAW_jAAAyAXHdAXGfAXDLAAAIAXFDAAAwAACCAAIqAAB0AXUdAXNLAXMfAAAIAACmAXTfAXQZAAGQAXSjAAAyAABkAACmAABqAXtDAXYjAAAyAXsBAXjZAXcbAAAYAXidAXfLAAHQAXhfAAGQAACmAABqAXrdAXoLAXnbAAIWAABkAXqJAAAOAABOAAB0AAFoAADGAZCnAXxfAAC0AXzTAABwAYbFAX2LAADyAYKJAX5lAAA-AYDbAYCZAX9jAAGCAX_DAAAqAYBpAAHkAADmAACeAYJjAYGBAADCAYIDAAAqAACuAACgAYabAYZZAYSjAYPDAAG8AYRBAADCAAGEAYYlAYVDAAC4AYXBAAHMAAGEAAEKAACeAAFkAZBBAYwDAYvZAYojAYhJAAHyAYjdAAB0AYlbAAAYAYnLAADyAACUAYslAYrpAAHkAADmAYubAAAYAACgAACeAZAbAY3lAY0JAAA-AY2LAADyAAAAAY_jAY6LAADyAY-JAY9ZAAGCAACeAAAAAADQAACwAAAQAaAlAZFJAAA-AZ_jAZoFAZPbAZKZAABkAZOdAZNfAAEmAACeAAByAZdLAZYdAZTBAADCAZVDAAC4AZXfAAAIAACyAZaBAADCAZcDAAC4AAG0AZfBAADCAZhDAAC4AZndAZmfAZlTAAGgAAGEAABGAACUAZ6LAZvdAZsfAAAIAZuZAAF-AACeAZxTAAC-AZ5ZAZ4BAZ1DAACCAZ3bAABkAAAuAAA2AAAiAZ-DAZ9BAACCAAA2AAG-AAD4AayjAatDAagbAaLFAaGJAAAqAaIZAAG8AaKfAACwAACeAaVZAaOJAAGCAaULAaRTAAC-AaTBAAAYAAA2AABOAaffAaYTAAGgAaedAabJAACIAadLAAAIAABOAAAiAACeAasdAarfAakLAAAIAaqJAanBAAHyAapFAAAqAAA2AABOAACmAABqAaxFAawBAADCAAIsAADGAAD4Aa7nAa2LAADyAa4VAAB8Aa6fAAC0AAD2AebdAbCLAa_VAAAGAbBfAAAIAAD2AcYlAbFJAAA-AbPbAbIVAAG6AbMFAbLfAAEmAAD2AbOfAAEmAAD2AcBRAboVAbTjAAEgAbnfAbWZAAByAbgBAbZFAAA2AbfTAbcDAAHiAbepAAHkAAHgAAGqAbmDAbjFAAC4AblpAAHkAAFYAAAYAABGAcAfAb1FAbuBAbtTAAAQAAGqAbwDAAC4Ab0TAbzZAAAiAAAYAAGqAb_DAb6BAb5TAAHiAAGqAb-TAb9ZAAAiAAA0AAGqAAG-AABGAcXjAcIFAcFBAADCAcHDAAC4AAGuAcWfAcVZAcSDAcNpAAHkAcPBAACCAcRVAAGsAAA2AcUVAAGsAAG-AAAUAABGAAHGAd4bAdFFAceDAcdJAAAqAABOAcwjAcpRAciVAAEgAckpAAHkAcoJAcnfAACIAAD2AABOAcrBAADCAcvJAcuZAAGCAAAUAABOAc-RAc9BAc4ZAc1VAAA2Ac3JAABQAABOAc8fAc7JAACIAABOAAIqAACCAdEBAdDZAdCJAABQAABOAAAUAACCAdnVAdYRAdJjAAEgAdTBAdMDAAG0AdSJAdPZAAByAdRfAACIAAEaAABOAdXfAdWJAACIAABOAAEcAdcjAdbZAAGsAAAUAdgfAdfJAACIAABOAdmBAdlDAdkZAAAYAAAUAAD8AAD-Ad3DAdwBAdvJAdsZAAAYAdufAACIAAD2AABOAd2jAd1ZAd0JAAGCAABOAAA0AAFoAADGAeCRAeBVAd8jAAEgAeAfAd_ZAAByAABkAACmAAG2AeajAeZfAeYZAePBAeIFAABMAeOJAeLDAAFuAeNVAAGsAADGAABOAeXDAeWJAeTFAAAqAeVVAAGsAAA2AABOAAGuAAAUAACmAAD6AfXjAe4lAefJAAA-Ae3VAeiRAAEgAe2TAelLAAASAetDAeoFAAC4AesbAerZAABkAAAUAACUAe1BAewFAADCAe0bAezZAABkAAAUAACUAAGGAAA6AABaAfWbAfVVAe8RAAEgAfIDAfHZAfAFAAG8AfCJAAGCAfGTAfFLAAASAABOAAA6AAAUAfUBAfLFAADCAfTTAfOLAAASAfSJAfRZAAGCAAAUAABOAAA6AAF6AABaAABqAghRAgMlAfrFAfcDAAC4AfqZAffJAAA-AfjBAfiVAAA2AABaAfpLAfoTAfnVAAASAABaAAA6AAGaAAB0AgLVAf8fAf7TAfwJAAA-AfyLAAAEAf4BAf1DAAHiAf3ZAACeAAB0Af6ZAACeAAB0AAA6AgKZAf_JAAA-AgDLAgCTAAASAAA6AgJbAgIDAgHBAAAYAAEcAADMAABGAAB0AABaAggbAgfZAgeVAgdTAgSJAAFcAgaBAgVFAAA2AgXDAAAYAgZLAAASAABOAgcLAAASAABOAAA6AABaAAB0AABqAAEqAniPAglVAACGAjXfAiOnAgpLAAFEAhBlAgsJAAEoAgubAACmAg4jAgxRAACKAg3dAg0ZAAB0Ag2TAAGgAAH2AACUAhAdAg7TAAGgAg_RAg-ZAAGQAAA4AAGiAACUAhhjAhERAACKAhYdAhHZAAB0AhXbAhODAhLFAAAwAhNBAAGyAAA2AhWBAhRFAAEcAhTJAACIAhVTAAGgAAAAAACQAAA8AhcDAhbZAAIqAAByAhgBAhfFAAEcAAB-AAHmAh9dAh8bAhvDAhmFAAAwAhoJAACIAhqTAAGgAhuBAhtZAAAYAAA4AAFiAhxTAAGgAh1RAh0ZAAGQAAA4Ah7FAh6BAh5JAACIAAEKAACCAADQAAA8AiNZAiARAAGQAiIDAiHbAiEFAACwAiGBAAAYAAA2AAA8AiMBAiLFAABMAAB-AACCAAA4AjWdAiRLAAAIAixJAiUbAACIAigRAiflAiYjAACEAicBAibZAAGQAAA4AieZAAGQAAA4AAA8AiwjAivlAiqFAilBAABsAinDAAAqAipTAAGgAAGkAiuDAitBAACCAAA2AAGmAAA8AAD4AjFFAjEbAi1DAAAwAi_jAi-lAi5RAAEkAi7BAABKAi9TAAGgAAGEAABOAjDRAjCBAAAKAAGaAAD4AAGoAjVDAjQjAjPbAjOlAjLRAAEkAjNBAACCAAA2AABOAAGoAjURAjTZAAGQAAA4AAD4AAG-AABAAnhnAmGRAlDlAjyJAjdjAACEAjfpAADuAjpBAjiDAAAOAjoZAjlbAACSAjnFAAAKAACwAAA4AjxFAjwZAjtbAACSAjvDAAAqAACcAAA4AAEIAkOLAj1jAABEAkBFAj4DAAE0AkAZAj7dAAHQAj9BAAAKAj_bAAIQAACcAAA4AkNBAkGdAkFZAAHQAAA4AkIDAAGUAkMbAkLZAAIQAAA4AAAuAAEIAkgdAkRbAABqAkfTAkUjAABiAkaBAkXDAADKAkZFAAAKAACwAkeFAkdDAACoAACcAAEIAAFkAkwFAknDAkkjAACMAkmpAAFWAAHoAkpBAAAKAkvjAkubAktZAABkAACOAACUAACYAlCDAk7BAk0TAADKAk6bAk3ZAAAYAk5jAACCAAA4AACUAlBjAlAZAk_bAABkAACUAABMAACWAAAMAlnFAlSLAlHBAAAKAlJjAABEAlRZAlQbAlNdAAHQAlPDAACaAACCAAA8AAA4AlcJAlbbAlWZAACSAlYBAAAKAlaDAAAqAACQAAA8AlmdAlhjAlgTAABiAAH-AllZAlkTAAAiAAH-AAA4AACAAmFDAl-jAlrLAABEAl1dAluTAABiAl0JAlxBAAAOAlzZAAB0AABMAAH-Al9JAl4BAAAOAl8ZAl7bAACSAAA8AABMAACAAmEBAmDZAmCbAAAYAAA8AAA4AAEIAAEEAm-lAmVdAmQJAmLpAADuAmPjAmOZAAB0AACeAAEAAmUjAmTZAAB0AACeAAEAAmrFAmaJAmZpAADuAAHoAmqZAmlLAmkjAmfBAABCAmhDAAE0AmjbAABkAACyAAEAAmpbAmojAABkAAEAAACUAAByAm9BAm8ZAmxJAmwpAADuAAHoAm1DAm0jAACCAAEAAm7LAm6bAm5jAABkAAEAAAAuAAAMAAByAAA2AngjAnDdAnCZAAB0AACeAnTDAnSZAnJLAnIpAAEeAAHoAnRJAnOBAnNbAAAYAAA8AnQFAAAqAAA2AACAAAByAnfFAneBAnXLAABCAndZAncJAnbbAABQAAA8AACAAAByAAHmAAB-AAEAAAC8ArudAnpLAnmfAAAIAnoVAAAGAAD2AqbbAoclAntnAABqAoFjAnwpAAFaAoEfAn9FAn0DAAAwAn4RAn3TAABuAABYAn6BAABKAn8JAACIAAIYAoBRAoATAABuAABYAoDZAABkAAAUAAC8AobfAoaRAoRFAoKDAAAwAoQZAoNBAABMAoPJAACIAAGaAAA4AoTpAAFaAoZBAoYTAoXZAAAiAAA4AABYAAFYAAAyAAC8ApaDApFfAogFAAAwAo0ZAotRAokBAAAYAoqjAonnAAB0AopTAAAiAABwAosVAAByAADYAozjAownAAB0AoyJAACIAABOAAAyApERAo7BAo4TAACuAo6JAACIAABoApDjAo-JAACIApCTApBnAABiAABOAABoAAA4AAAUApPZApOVApJRAAByApNjApMnAAB0AAC8AAAyAAD2ApZjApYnApXVApUBAAGyApWRAAD4AAAUAAD2AAC8AAA4AqGRApxZApofApfVAAByAphJAACIApnnApkjAAB0ApmTAAAiAABoAABOApwFAprTAAAiApvJApuVAAByAAD2AABoAAEEAp7fAp0JAACIAp6nAp5jAp4TAABiAABoAAA4AABOAqFFAqEjAqDnAqATAABiAqCVAAD4AAD2AAC8AAA4AAEEAqajAqZBAqQFAqPZAqMnAAB0AqOJAABQAABOAAAUAqYfAqTJAACIAqXnAqWZAAB0AAAUAABOAAEEAAC6AAAyArtlArcJArFjAqknAqhVAADsAqjfAAEoAAD2AqsRAqrTAqoVAADeAqqfAAEsAAC8AABwAq2BAqvFAABsAq1ZAqyDAACCAq0VAAHAAAGmAAAUArEDAq5FAAAqArDfArCZAq9pAAHcArBTArAVAAHAAAA2AABYAAAUAAC8AAGuArbRArMnArJVAADsArLfAAEoAAD2AraZArRFArQTAAAiAABwArZfArUVAAByArYBArXTAAAiAABwAADYAAC8AAA4AAAyArsnArljArgZAAB0ArkRArjTAABiAAGqAAAUArrRArqZArpTAAAiAAGqAAA4AAAyAAGoAAA8AtcnAsjlAsiVArzJAADsAr1LAAGAAsNRAr4jAAD4AsEDAr7BAAIsAr9FAADGAsDpAsCfAsBbAACmAACUAAEIAAFYAsMbAsLZAsIfAACeAsKTAACkAAA6AAA4AACUAshTAsgjAsXBAsSFAAFoAsWbAsVZAABkAAAUAACUAsfDAsaFAADGAseZAsdbAABkAACUAAAUAAGGAAAyAAA6AABaAs_jAs-VAsnLAAGAAspRAAD4As9JAs0BAstFAAFoAszbAswDAAGOAsyfAACIAAEEAAA8As8DAs7bAs4fAACIAs6FAAAqAAD-AAA8AAC6AACAAABaAtbRAtELAtDVAAGAAABaAtaJAtZbAtYVAtXZAtQBAtLFAAA2AtNDAAAYAtPfAACIAAEEAtSfAACIAtWFAtVTAAFcAAA6AAEIAAA4AABaAAA8AACAAAAyAABABGlLA6GJAx5nAtilAABOAtkfAAFEAtmVAAGAAwabAtpdAACUAvDXAuoRAuNBAt6DAtvjAAGaAtxTAAGEAtzFAAAqAt1PAAGuAt3hAAGoAt5ZAAAYAAHCAuEjAt9FAABCAt_TAABiAuBhAAGoAuDpAAEeAAFWAuGpAAEeAuMFAuJPAAH8AuLZAABQAAIgAAFWAufjAuQhAAGoAuSTAABiAuYFAuVPAAHGAuXpAAEeAABYAueZAubPAAAUAudpAAEeAABYAABMAujFAuiDAAAqAACCAunZAumpAAEeAAFYAABMAvCZAu3FAushAAGoAuuBAABQAuwDAAAqAu2PAuzTAAGqAu1pAAEeAAHWAAC6AvBBAu6DAAAYAvAjAu9hAAA4Au_pAAEeAAFWAAECAAA2AAByAv7RAv6PAvfBAvSDAvJTAAGEAvLFAAAqAvNjAAGaAvPZAAAYAvRhAAIYAAA4AvaFAvVjAABCAvXhAAB2AvZZAABQAAA4AvehAvdpAAEeAAFWAAB-AvpFAvipAAEeAvohAvljAAAyAvnDAAAqAACCAAHoAvvhAvsjAAAyAvupAAEeAAFYAv5jAv4DAv3ZAv0TAABiAv2pAAEeAAHoAABMAAB-AACWAABaAwZZAwKFAv_BAABQAwJPAwCDAAAqAwIhAwFTAABwAwHpAAEeAAHWAAHmAABaAwYBAwNDAAAYAwXhAwWPAwRTAABwAwVjAwUpAAEeAAFWAADQAABaAAB-AAA2AAByAxMDAw_jAweBAAGaAwydAwhpAADkAwvRAwqXAwlPAAEqAwnTAABiAwphAABAAABYAwuPAwthAAAyAAA8AAD2AwxFAAAqAAA2Aw0FAAAqAw-RAw5PAw4pAAEeAAFaAw9XAw8pAAEeAAFaAABaAAA2AxLRAxCFAAAqAxKBAxHdAxGZAACOAABkAxJpAAEeAAFaAABKAACgAx4FAxzRAxijAxfdAxSpAADkAxaXAxVPAAEqAxXTAABiAxZhAABAAABYAxcBAABCAxeZAAB0AAAYAxhpAAEeAAFaAxyZAxndAxmBAAE8AACCAxrXAxqpAAEeAAFaAxxPAxwhAxvBAAB2AACCAAA8AABaAABkAx3BAx2jAABCAACgAACyAACwAzBdAx8fAAAIAx-VAAAGAyAbAACUAzAlAyRjAyEZAAC2AyQRAyLBAyIDAACCAyKFAABsAACwAyPFAyODAAAqAAAYAABMAACeAy_RAyoBAyhhAyaDAyXXAACAAyZPAAC6AAD2AygFAydXAACAAyfPAAF4AAD2AACwAynZAykDAACOAymFAAE8AACwAAIqAy-FAyzhAyspAADkAyyZAyvPAAICAyxXAACAAAD2AAIqAy9ZAy8XAy3pAADkAy5PAAAUAy7TAAAiAABYAAC8AAIqAAEcAAD4AACmA1FTAzEfAAAEAzGVAAASA0GRAzrFAzalAzLjAAEKAzZZAzOBAAFAAzUXAzRbAAH2AzTDAAAqAAGyAzYhAzXPAABoAABaAABAAAB0AzqbAzdZAAH2AzpjAzkXAzhBAAFAAzjDAAAqAAIcAzohAznPAAAyAABaAABAAAB0AABqAz9jAzulAAEKAz8DAz7bAz2XAzzBAAGEAz1ZAAH2AABMAz4BAAGEAz6ZAAH2AABMAABqAADGA0FBA0ADAAGEA0EbA0DZAAH2AAB0AAAuAAEcA1EjA0dlA0cZA0XXA0MbAABkA0SDA0PBAACCA0RFAAAqAAA2A0WFA0VBAABsAACyAAAuA0bhA0aPAABoAABaAABAAAByA1DbA0sXA0rZA0mFA0jBAABQA0lDAAAqAAIsA0qDA0pBAAAYAAA2AADGAAByA04FA03ZA0wBAABQA02hA01PA00DAAAqAAIsAABaAABAAAByA1CDA1BZA1APA0_hA0-BAAAYAAA2AABAAABaAAByAADGAABqAAD4A4RjA28lA2XXA1ihA1XFA1MBAABsA1OfAAEwA1QZAAA4A1WRA1TDAAAqA1VbAAA8AAAYAAAiA1ZbAAA8A1bfAAEwA1hDA1eZAAA4A1gBAACCAABMAAAwA14FA1lBAABsA1nDAAAqA13PA1uRA1rbAAD6A1tZAAAUAAAYA12ZA1xbAABkA11VA10fAAD2AACuAAG0AAAiAABwA2WPA2FRA18bAAD6A1-fAAFGA2EDA2BBAACCA2DZAAAUAABMAAAwA2VZA2IbAABkA2QDA2LBAACCA2PVA2OfAAD2AAAQAAA2A2UfA2TVAAD2AAAuAAAwAAAiAABwA27PA26hA2bRAAAyA2pFA2eBAABsA2oZA2hDAAAqA2jbAABkA2nVA2mfAAHCAACuAAG0AAAiA25ZA2sbAABkA20DA2vBAACCA2zVA2yfAAHCAAAQAAA2A24fA23VAAHCAAAuAAAwAAAiAABAAAA6A4QbA3nDA3YXA3BFAAAqA3NZA3EhAAA4A3MPA3HRAAAUA3JBAAAYA3LfAACIAAAQAABwA3XRA3UBA3RPAAGuA3ThAACcAABwA3WfAACIAABMAAAiA3mPA3lhA3cFAAAqA3eRAAAyA3kZA3hBAAAYA3jfAACIAAAQAAAiAABAAAA6A3_BA38FA3zXA3sZAABQA3yRA3vPAAH8A3xhAAIoAABwAAAiA37PA36hA33ZAABQA35RAAAyAAAiAABAAAA6A3-fAACIAAEaA4PRA4IhA4HZA4EPAAAyA4GXAAA4AAA6AAIcA4OXA4NPA4MZAAAUAAIcAABwAABAAADKAABqA6FRA6EZA5TXA4uFA4fBA4YbAABQA4elA4bPAAAUA4dhAAIAAABwAABqA4plA4iDAAAqA4kPAAAUA4ohA4nbAAA8AAGyAABwA4tbA4sDAAAqAACCAABqA4-bA47BA4yDAAAYA44lA41hAAA8A43PAAAUAABwA46fAACIAAEaA49fAACIAAEcA5SlA5JfA5CVAACeA5IBA5FhAAEwA5HPAAAUAABwAAFoA5RDA5QBA5NPAAAUA5PhAACQAABwAAEcAAAwAABqA6DhA5qbA5fFA5YBAABQA5aDAAAqA5ePA5dlAAHuAACCAAA6A5hfAACIA5pBA5oPA5llAAHuA5nDAAAYAAEaAAA6AAEcA6ClA5zFA5yPA5vBAAF4A5xDAAAqAAGyAAA6A59BA58PA53DAAC6A57fA56VAACeAAAuAAAwAAA6A6BVA6AfAACeAAEcAAFoAABqAABAAAB0AABiA94dA6JVAAAGA6LfAAAIA8dlA7ObA6PnAABqA6pjA6SZAABkA6oRA6bXA6WTAABuA6YPAAD6A6ahAAA8AABwA6dpAADkA6jDA6gFAADqA6iBAACCAABMA6nPA6mhAAAyAAC8AAD2AACeA69FA68RA67ZA6uDAADqA62XA6xPAAAUA6zhAAA8A61TAAAiAABwA66hA65PAAHuAAD2AAC8AAIqAAD4A7NBA7MRA7HXA7GZA7DPAAAUA7FDAAAYAAH4AAIqA7LZA7KDAAAYAAISAAIqAAD4AAEcA8cXA77ZA7oFA7djA7UDAAE6A7WpAADkA7aRA7ZPAAAUAACiA7cBAAE8AACyA7hRA7gPAAAUAACiA7nnA7kDAAE0A7mBAAE8AACyAAD4A76PA7rRAAAUA75BA7yjA7vpAADkA7xDAACCAACwA74nA71pAADkA73DAAIcAACwAAD4AAA2AACiA8bRA8MjA8LPA8EDA8BFAAE2A8DBAACCAABMA8GTAAA6A8KBA8JFAAE4AACwAAAYAACiA8SFA8RhA8QnAABAAAIqAAGCA8aBA8ZhA8YDA8XnAABAAAIqAACwAAGCAABMAACeAAAcA9RnA9GPA8pjA8ohA8jRAAAyA8lpAADkA8nZAAB0AACeAAA-A9FhA8sXAABAA86FA85ZA8wBAAE8A8ypAADkA80TAABwA84DA83bAADqAAAcAACCAADcA9EDA89pAADkA9DBA9CbA9BZAAAYAADcAAAcAAFYAAISAAA-A9KjA9JpAADkAAFMA9QRA9PhA9OpAADkAAFMAAA-AACEA93PA92XA9nRA9cFA9XZAAAUA9bjA9ahAAAyAAA-AAIqA9gjA9fhAAAyAAA-A9mBA9lDA9kZAAAUAAIqAADGAAEcA91jA9uDA9tZA9shAAA4AAA-AACeA90FA9zBA9yZAAE8AACeAAIsAADGAAD4AADoAAFOBCSnA97VAAGAA99fAAFEBBZPA_6RA-7FA-ahA-DjAAAyA-TlA-GBAAB2A-MbA-JZAAHuA-LpAAEeAAIgA-OpAAEeA-SZA-RXAAAUAAAcAAIgA-VpAAEeA-ZXA-YZAAAUAAIgAAFUA-6lA-pjA-eBAABCA-gDAAE0A-mXA-jbAAD6A-lZAAAUAAAYA-opAAEeAAHoA-rDAAE0A-zZA-uXAAAUA-yBA-xbAABSAAAcAAHyA-5XA-4BA-3pAAEeAAIgAAHyAAA4AAA-A_nDA_YBA_LlA_AhAAC6A_CjAACCA_IXA_FZAAAUA_HbAAGuAAGCA_KpAAEeAAHoA_XhA_UXA_PbAAGuA_RjAAAyA_TpAAEeAAFaA_WpAAEeAAFUAAA-A_mZA_bXAAAUA_hhA_epAAEeA_gjAAAyAAFYA_ljA_kpAAEeAAHoAACWAABMA_5XA_4bA_rZAAAUA_xjA_ulAAD6A_whAAAyAAA-A_3BA_2hA_1pAAEeAAIgAAH0AABMAAAuAAGYBBYZBA3bBAelBANFBAABAABSBAIhBADXAAA8BAFTAABwBAHDAAE0AAGMBAKjAABkBAMDAAE0AAHyBAZXBAYBBARhAAA8BATjAABkBAVTAAFmBAXpAAEeAADmAAA2BAdBBAcDAAAYAAGYAAA2BAyXBAxhBAijAAA4BAqDBAlTAABwBAnBAAAYBApFAAIaAAAQBAwFBAtTAABwBAvpAAEeAADmAAECAAA-BA2hBA1pAAEeAAFUAAA-BBJDBBElBA7FAAE0BBDBBBAhBA_XAACQAAAcBBCjAACCAAHIAAA2BBIjBBHpAAEeAAFaAACgBBXFBBWBBBNjAABCBBVlBBUhBBRTAABwBBTpAAEeAADmAAHIAACgAACyAAAuAAByBCRXBCQbBB1ZBBylBBpDBBgBAAAYBBiFAAE0BBkjAABkBBoRBBnhAAA8AADYAAA2BBxFBBsjAABkBBuBAABSBBwhAAA8AAHyAAH4BB0pAAEeAAFMBCPRBCCFBB5pAAEeBCBlBCAjBB9DAAE0BB_BAABCAAIUAAIgAAFMBCOBBCNDBCKlBCHjAACCBCJhAAA8AAHCBCMpAAEeAAFMAAH4AABMAAByAACiAABaBF4lBEfjBEAXBC3bBCwRBCZPAAD6BCtTBCkDBCdFAAFCBCfBAACCBChZAABkBCjVAAASAAG4BCmVAAASBCsFBCpBAAFABCrZAABkAAIUAAH4BCvhAAA8AABwBCyZAABkBC2VBC1TAAASAAAiAAByBDXDBDORBDBFBC8TAAFCBDAPBC_hAAAyAAEyAAGWBDNhBDEPAAAyBDMTBDHBAACCBDJVAAASBDLZAAA4AAG4AAGWAAEyBDSZBDRhAAA4AAEyBDWVBDVTAAASAAAiAAByBDpVBDaTAAASBDoPBDdfAAD2BDnFBDiBBDhhAADYAAEyBDmRBDlZAAAUAAAYAACuAAAwAAGWBD_FBD4RBDvPBDuhAAAyAAEyBD3TBDyBAAFABD2ZBD1fAAAEAACiAAAYAAGWBD-BBD9ZBD8hAAA4AAEyAAByAAG0AAAuBEebBEVTBEEfAAAEBEGVAAASBEIZAABkBEURBEPFBEOhBENPAAAyAABaAABABETBBESDAACCAAGYAABMAAByBEdPBEchBEZRAAAyBEbZAABkAAAiAABAAAA6AAAcBFZXBFYZBFTRBE4BBElPAAAUBEzTBEoFAAFABEwDBErbAAAYBEtVAAASBEvfAAAEAACiBEyVAAASAAH4BE3bBE2hAAA8AABwAAGWBFOFBFDbBE8hAAA8BFCDBE_TAAH6BFBPAAAUAABwAAHyBFFPAAAUBFNTBFMDBFJfAAAEBFLVAAASAACiAAGyAAGWBFSVBFRfAACeAAEcAAFoBFXTBFWVAAASAAD4AABiAAB0BF3hBF2ZBFvTBFeVAAASBFuPBFlBBFkbBFjRAAHuAAD4AAAcBFtFBFsbBFrDBFqRAAHuAAD4AAGcAAAcAAFoAABaBF1RBF0PBFzbAAHuAAAcAAA6AABiAAB0AABABGkXBGjbBGePBGHZBF-RAAAUBGCjBGBhAAA4AAA-BGGVBGFTAAASAABiAAD4BGdjBGYRBGVBBGQFBGNfAAD-BGPhAAAyAAA-BGSDAAGuBGUhAAAyAAA-BGXhAAAyAAA-BGcVBGbTAAASAAAiAAByAAB0BGiTBGhVAAASAAFOAAFSAABqAABgBbJJBNulBJjnBGqfAAEoBGsVAADsBISdBGvpAADuBHtTBHSRBGzjAABiBHDBBG8XBG3PAAA6BG5hAABABG7ZAAAiAAHCBG-ZAAAiBHCPBHBhAABwAAA4AAD2BHFZAAAiBHRFBHMXBHJPAAA6BHLhAABAAAHCBHQhBHPPAABwAAD2AAA4AABMBHsZBHVjAAB0BHbXBHYhAABABHaPAAA6AAAyBHlBBHeDAAIcBHkPBHhbAABqBHjhAABwAAEAAAD2BHrFBHqPBHphAABwAAEAAAD2AAA2AACeBIRXBH8jBHxZAAB0BH3BBH2PBH1RAAEqAACeAAC-BH7RBH6PAAEqAAC-AACeBIQRBIPPBIGBBIBDAAF6BIDFAAF8BIFbAABqAACwBIOFBIJbAABqBILDAAAqBINZAAAUAAAYAAFYAAC-AADmAAEGBJiXBI_RBI-PBIdbBIYhAAA8BIajAAD6BIcZAAAUAAF-BIvFBIgpAADuBIoBBIjhAAF4BIljAABsBInZAAAUAAF-BIqZAAAUBIujBItDAAAqAAAYAAIgBI9DBI6BBIzpAADuBI1hAAC6BI3jAACCBI5ZAAAUAAF-BI8ZAAAUAABMAAAuAADEBJhZBJSBBJJjBJEDAACCBJGFAABsBJIbAABkAAAuBJRhBJMbAAA8BJODAACQBJQFAAIAAAAuAAHKBJgFBJVpAADuBJfPBJcbBJZhAAA8BJbjAABkAAHKBJeDAAAqAACyAADEAAA2AAByAAAmBL3jBKgXBKfhBJ-PBJpRAAAyBJrfAAEwBJtZAAA4BJ9VBJ2FBJxBAABsBJzdAABaBJ1TAAFIAAAiBJ4TAAFIBJ8BBJ7dAABaAAAiAAAQAACeBKAbAAA8BKQFBKDBAABsBKFDAAAqBKLRBKKTBKJVAADeAAHEAAC-BKPdBKOZAAA4AAAYAAIWBKeVBKVRBKUTAADeAAC-BKXZAAA4BKZfAAEwBKdBBKcDAACCAACwAABMAAHEAADyBL2dBL1fBKkbAACIBLKRBKnTAAEsBK3FBKqBAABsBK2PBKzZBKuVAAByBKwpAAHcBKyhAAAyAADyBK1DAAAqAAAYAAC-BLJPBLCZBK7VAAByBLBDBK-BAACCBLAhAAAyAADyAAFwBLGDBLFhAAAyAADyBLIhAAAyAADyAAC-BLaBBLNFAABsBLTZBLQDAACCBLSpAAHcAAHaBLZPBLYTBLXhAAFKAADyAAAgAAAUBLuDBLnPBLmhBLfTAAFKBLlZBLiVAAHABLkFAAAqAAA2AAAgAADyBLtZBLqpAAHcBLsVAAHAAAHEAAAUBL0TBLzPBLyhAAFKAADyAAGuAAAkAAEMAAAmBNthBMsXBMPPBL8fAAEwBMOZBL_RAAAUBMFFBMEVBMDTAAFIAABiAAD4BMNBBMMTBMJbAAA8BMLDAACQAACwAABiAAEcAAIqBMrRBMadBMTpAAHcBMZVBMWZAAByBMYfAAEwAAIqAAHEBMqZBMpVBMiBBMfFAAA2BMhTAADiAAC-BMkfAACeBMoFBMnTAADiAAC-AAEcAADEAAB0AABEBNQPBNPfBMwTAAFKBNORBMzbAACIBNBBBM2FAAF4BM4DAAC6BNAdBM_VBM8ZAAByBM-pAAHcAAHaAAFwAAAmBNNDBNEFAAAqBNMdBNLVBNIZAAByBNKpAAHcAAFYAAFoAAAmAAGwAABiAAEMBNsdBNrRBNqfBNVbAACIBNpVBNYZAAByBNiBBNbFAAA2BNhTBNeDAAHeBNgpAAHcAAHaAAC-BNoDBNlFAAAqBNnpAAHcAAFYAAAYAAHEAAEMAABEAAAmAADyBWgbBRnDBPudBNzfAACIBO_XBOcnBN3hAABABOPRBOCBBN7VAAG0BN9PAAGuBN_jAAGyBOBZAAAYAAHCBOIPBOFZAAAUBOHFAAAqAABMBOOTBOLZAAAiBONFAAAqAABMAAC-BOXjBOSBAAGyBOUFAAAqBOWZAAB0AABMBObPBOaTAAA6AAD0AAAyBOuPBOlRBOgBAAGuBOiZAAAUBOkFAAAqAABMBOnVAABaBOtjBOsZBOrhAAA4AADyAACeAAD4BO4jBO3hBOyBAACcBO0ZAAA4BO2FAAAqAABMAADyBO-RBO9VBO8ZAAByAAIqAAHEAABEBPtnBPQZBPDBAAAYBPPTBPGRAAAiBPIFAAAqBPKjAAB0BPOPBPNhAABwAAEIAAD-AAEGBPeRBPbBBPUjAAGyBPWVAAG0BPaPBPZhAAIOAAA4AAD2BPdFAAAqAABMBPsTBPrVBPiFAAAqBPqBBPljAAGOBPpPBPohAABwAAA4AAAUAABMAACeAAAgAAEMBRmXBQjRBP6BBPzFAAAqBP1PAAGuBP5TBP4VAAHeAADEAAC-BQcVBP9fAACIBQPjBQETBQBhAAHOBQDnAABiAADyBQKhBQHnAAD4BQJPAAAyAAC-BQOPBQNnAAD4AADyAAC-BQXZBQSFAAAqBQWhBQVnAAIIAAEcAADWBQbnBQahAAIIAAF-AAB0BQiPBQfFAAAqBQhZAAAUAAG4AADEBRTZBQ0jBQnBAAAYBQpfAACIBQrFAAAqBQzPBQuhAAA4BQyTBQxVAAIkAAA2AAAQAAEYBQ2FAAAqBRKnBRBhBQ6fAACIBQ8BAAAYBRAPBQ_TAABwAAAQAAEYBRDBAAAYBRJPBRIVBRHfAACIAADWAAA2AAAyBRSPBRNBAAAYBRRVBRQfAACIAAEcAAA2AABEBRfjBReVBRXFAAAqBRdPBRafAACIBRcTAAIkAAAiAAHQAAByBRlnBRkhBRjVAAIIAAByAAF-AAB0AAAmBVRnBUGXBSDhBR2jBRtdAABABRvVAAIIBRxZAAA4BR1RBR0PAAAyAADEAAByBR4pAAIKBR6VAAIIBSCFBR9dAABABSBZBSABAABQAACCAAIgAAFWBTJRBSejBSNdBSIZAAB0BSKPAAEqBSMTAABiAAC-BSPVAAD4BSbFBSWBBSTfAACIBSVPAAH8AADEBSaPBSZZAAAUAAIiAADEBSdfAACIAAEUBSsPBShZAAAUBSrdBSqBBSlFAAH8BSnVAABaBSppAAIGAAFWAACCAAF-BTAdBS_BBS0ZBSxFAABQBSzTAAAiAAC-BS2pAAIGBS-TBS9FBS6fAAAQBS8VAAA2AAHCAAFWAABYAACCBTIZBTHBBTEFAABQBTGfAACIAAEUAACCAAF-BT7jBTkdBTfBBTOZAAB0BTUPBTRVAABaBTTfAACIAACeBTWpAAIGBTeFBTZfAACIBTdTBTcVAAFoAACeAABYAAFWBTjPBTiTAAA6AAImAAC6BTuBBTrFBToZAABQBTqVAAFoAAByBTtfAACIAAEUBT6ZBTxfAACIBT5FBT4PBT3TBT2VAAIkAAHwAAImAAC6AAEUAAIiBUFTBUAdBT_PAAA6AAAyBUEVBUDPAAIkAAAyAAHKAAD0BVQdBUfjBUKZAAB0BUQRBUNTAABiBUPfAACIAAEGBUSfAACIBUeTBUdPBUWhAABwBUcFBUbBBUaVAAFoAACeAACQAAEEAAAUAAAgBU3RBUmZBUjTAAAiBUlfAACIAAEGBU2BBUpfAACIBU1hBU0TBUtPAABwBUzVBUwFAAA2BUypAAIGAAFWAAD2AAEGAAA4AACCBVNTBVEhBU7PAABwBVBFBVAZBU_BAABQAACCAAAUBVDfAACIAAD8BVMBBVHfAACIBVLFBVKZAABQAAA4AAEEAACCBVPfAACIAAEGAAAmBVxRBVUfAACIBVwXBVvFBVePBVZZAAAUBVdjBVchAAAyAADyAAIqBVuhBVnjBVmVBVjBAAA2BVlTAAHOAAC-AAHEBVtZBVsVBVrBAAA2AACCAAHEAAIqAADyAAEaAAEMBWTjBWABBV9FBV4XBV3hAAIoAADyBV8dBV7fAACIAAEMAAAmBV_fAACIAAEaBWKdBWJPBWITBWFXAAA6BWHfAACIAAEMAADKAAGUBWSXBWRVBWQPBWPTAAIkAADKAAGUAAIsAAAmBWfBBWePBWXfAACIBWdXBWcVBWbTAAIkAABiAAD4AAEMAABEAACCBaOnBYddBXyjBWlZAAB0BXFRBWuXBWphAABABWrPAAEqBWtTAABiAAC-BWwTAABiBW6FBW3BBW0VAAA2BW2fAAEcAAEGBW5DAAAqAAAYBXADBW_PBW-hAAAyAAA8AAC-BXEfBXDVAAD4AAFwAACwBXbXBXIhAABABXaPBXTBBXMVAABaBXQFBXPTAAA6AAHsBXSTAAA6AAHsBXZDBXWVAABaBXYFAAAqAAA2AAAYAAHuBXpBBXoTBXjFBXiPBXhhAABwAAA8AAAUBXnPBXmhAABwAAA8AAAUAAAgBXxDBXwPBXvTBXuhAABwAAA8AAAgAAAUAAAYBYCXBX1hAABABX9RBX8ZBX5PAAAUBX7TAAAiAAC-AABkBYBTBYAPAAA6AAAyAAD0BYWRBYVZBYGTAAAiBYUfBYJVAAByBYPBBYMDAAFuBYOFAABMAAFwBYTFBYSDAAAqAACCAAFyAAEGAABkBYcTBYbhBYaPAABwAAD6AAA8AAEOBZRRBYmjBYlhBYiPAAAyBYkVAAD4AADEAAHUBZQhBY7FBYuPBYtXBYsZAAAUAABkAAAmBY6XBY5ZBYyfAAC8BY0DAAAqBY4BBY3VAAA2AADEAACCAABkAAAmBZLDBZKXBZJZBZAPAAAUBZCfAAC8BZIBBZHTBZGVAAHeAADEAAC-AABKAABkAAAmBZPfBZOXAAC8AAAmAAAwAAHUBaHjBZgDBZZZBZYXBZXhAAA4AAHUAAAmBZfPBZehBZdTAABwAAAiAAHUAAHQBZ8BBZxFBZqZBZlfAABMBZpXBZohAAA4AAHUAAAmBZwPBZvhBZuVAADYAAByAAHUAAHQBZ7XBZ6fBZ1ZAAIqBZ5VBZ4PAAD2AAHQAAAuAAAwAAAmBaGhBaFPBaATAABwBaEfBaDZAAIqAAAYAACuAAIWAAHUBaNhBaMTBaLPAABwAAHSAABuAAHUBbIXBbHdBamRBadPBaUZAAAUBacfBaXVAABaBabjBaahAAAyAADyAABkAACmBalTBagZAAAiBakjBajhAAAoAADyAABkAAC-BbCjBa9PBaqVAABaBayDBavZBauhAAA4AADyBaxTAAA6AACkBa8BBa7FBa6hBa3ZAAA4Ba5fAAEIAACeAADyAADGAAIsBbBhBbAZAAA4AAIQAADyBbGPBbFTAAA6AABiAABEAABqAAEQBhbdBdenBcTTBb6jBbPRAABiBbRZAAB0BbbXBbUhAABABbWPAAA6BbabBbZlAABqAAA-AACSBb5bBbelAABqBbsBBblFBbiVAAFoBbkfAAEcAACeBbnDAAGyBbrPBbqhAABwAAA-AAAUBb4DBbzFBbwfAAAwBbyVAAAuAACeBb3PBb2hAABwAAA-AAAUAAFsAAAcBcIlBb9bAABqBcHXBcAhAABABcCPAAA6BcGZBcFRAAAiAAAyAAGCAAAcBcShBcLXAABABcNPAABwBcRRBcQZAAAiAADcAACEAAA-BdNbBcWlAABqBcijBchhBcaXAABABccZAAB0BcgRBcfPAAAyAAC-AAAgAAA-BdMRBdLhBcmXAABABc4DBcvVBcqBAAG0BcsFAAAuBcuZAAByAADcBc3PBcyBAAIOBc2FBc1fAAAwAAEGAAFiAAC-BdEFBdDZBc8VAAByBdCPBdBBBdAfAABMAAEGAACCAAC-AADcBdKVBdJfBdIZAAByAADcAAACAAAAAAA-AAEKBddXBdQhAABABdcPBdXRBdUZAAAUBdWjAAEqAAGCBdbjBdaZAAB0AAH2AAD0AAC-AAAcBhalBf7bBeuDBeFjBd0RBdlBAACCBdnTAABuBdzPBdqXAAD6BdyfBdtFAAAwBdvZAABkBdxhAAAyAADyAAEGAAC-Bd4XBd3hAAA8AADyBeEfBd7FAAAwBd9ZAABkBeDPBeCTBeBhAACsAADyAAAgAAAUAAEMBehRBecfBeJFAAAwBeRBBeMVAACyBeQPBePhAAC6AADyAAHEBebVBeUZAAByBeahBeXXAAA8BeZpAAFaAAFYAADyAAFoBegXBefhAAA8AADyAAEMBethBekXAAA8BesfBenFAAAwBerPBeqTAACsAABiAABEAAEMAADyBfSjBe3XBe0PBezhAAA8AADyBe2hAAA8AADyBfRfBe6ZAABkBfGRBe9TAABuBfFPBfCFBfBBAABKAAFsBfEVAACgAAAAAAC-BfQPBfPBBfKFAABKBfOTBfNhAACsAADyAAAgAAFsAAAUAAEMBf6hBfpPBfWXAAA8BfofBflRBfkBBfbFAAHYBfdTAACsBfjVBfgZAAByBfipAAFaAAHgAAAAAAGaBfnTAACsAABiAAEMBf5RBf4VBftZAAByBfvXAAA8Bf3fBf2BBfzFAAA2Bf1pAAFaAAHgAAFsAAEMAAHEAABEAADyBhZXBgkPBgjhBgQRBgBjAAAyBgPfBgEVAABaBgKBBgHDAAC6BgJFAAD-AAG-BgOFBgNDAAEEAAGaAAFoAABGBgSTAAA6BgifBgVVAABaBghjBgcFBgZBAAEIBgbDAAEEAAGEBggDBgfZAAA4AAH2AAAAAABiAABGAADyBhYTBhDRBhCVBgpZAAAiBhBhBg2DBgtFAAB-BgvBAAF0Bg1fBgyjAAAoBg0pAAHoAAFYAABGBg4jAAAoBhABBg_fBg8FAAAQBg-pAAHoAAHgAABGAAAYAADyAAHEBhXjBhKDBhJhBhIZAAA4AACSAADyBhWVBhVBBhQFBhPZAAG4AACSBhUZBhThAAA4AADyAACSAAAOAAHEAABEAAC-AAAcAABOBltXBlsbBjtlBi4DBiFjBhwRBhjBAACCBhlPAAD6BhvVBhoFAAECBhqfAACgBhuTBhtZAABkAABMAAC-AADEBhyZAABkBh8FBh1fAACwBh7VBh4nAADGBh6hAAA8AADyAAByBiEVBiDPBiAhAAA8BiCnAAG2AADyAAHQAAByBilnBiIhAAA8BigRBiPBBiMPAAGuBiOTAADKAAC-BiZFBiSfAACmBiWPBiVZAAAUAAF-BiYVAADGAADEBifZBicPAAAUBieTAACkAAC-AAF-BikPBijVAAG2AAHKAAAyBi3ZBi0RBipBAAAYBirPAAAUBivFBiuhAAA8AADyBizVBiyhAAA8AADyAADEBi2hAAA8AADyAAB0BjOPBi7hAAA8BjFjBjEnBi_RAAD6BjBVAAG2BjDZAABkAAByAADyBjNnBjMZBjJRAAAUBjLVAAG2AAHKAAF-AADyBjsVBjfjBjcRBjTfAACgBjbTBjWnAABiBjaFBjZhAAA8AADyAADMAAC-BjeZAABkAAHQBjhhAAA8BjrRBjqZBjpnBjmfAACeBjoTAACkAAC-AADyAAF-AAAyAADEBk_PBkIDBkHhBj-jBjzRAAAyBj1ZAAA4Bj9VBj8nBj5FAAGmBj7TAABwAAAiAABOAAByBkGZBkBRAAAUBkFnBkETAABwAAEKAABOAAC2AAA-BkqFBkhBBkWjBkVhBkOfAAEIBkQRAAAyBkSVAADYBkUZAAA4AAByAAA-BkgZBkZRAAAUBkfhBkeTBkdnAABwAABOAAEKAAA-AAC2BkphBkojBklRAAAyBknZAAA4AACOAACCAAA-Bk-nBkzjBkyhBkvRAAAyBkxfAAC8AADMAAA-Bk9BBk8hBk3TAABwBk7RBk6fAAC8AAACAAEKAAA-AACCAABOBlrnBlQjBlPVBlERAAD4BlOhBlLBBlIFAAFoBlKZAAA4AAHQBlNZAAA4AAHQAAA-AADEBlqRBlphBleDBldVBlWfAAC8BlYFAAGmBlcBBlbTAAGkAAC-AAFgAADEBlkFBljBBliVAAA2AADEAACCBloVBlnfAAC8AADMAAAMAAA-AACEAABOAACUAAAmCeAHCE5LBwWJBqFdBl0XAAAmBl2bAACUBn2lBmlPBl6nAABOBmWjBl9RAACEBl_hAAA-BmLDBmGFBmDVAAAMBmFfAADMAAC8BmIBAACCBmKVAADEAAA2BmNVAADEBmVfBmUFBmRBAAFgBmTTAAC-AAGkAAGmAAC8BmYVAADEBmkRBmbhAAA-BmfBBmeZAAHQAAA4BmjFBmiZAAHQAAA4AAFoAAD4BndDBm8FBmpnAABOBm1jBmsBAACCBmuhAAA-Bm0TBmxRAAEKBmzfAAACAAC8AABwBm3hAAA-Bm7RBm6fAADMAAC8AAAyBnGBBm_hAAA-BnBjAACCBnFRBnEZAACOAAA4AAAyBnSjBnJZAAC2BnRRBnMhAAA-BnOTAAEKBnQnAABOAABwAAAUBnUhAAA-BncfBnbRBnaVBnZZAAByAAA4AADYAAAyAAEIBnfhAAA-BnpjBniZAAC2BnoRBnlnAABOBnnTAAEKAABwAAAUBn1RBn0ZBntVAAByBnvnAABOBnzFBnyTAAAiAABwAAGmAAA4AAAyBosDBoXPBn6VAADEBoIjBoHhBn-RAAAyBoAZAAF-BoCnAADyBoGfBoFTAAC-AACkAACeAAA8BoMRBoLZAAHQAABkBoWfBoPTAAC-BoVnBoSFAADMBoUhAADyAAA8AABiAACgBorhBoijBobnAADyBodZAAF-BohRBogVAAHKAAG2AAAUBoknAADyBoqRBopVBooZAAByAABkAAG2AAD6AAA8BpgjBpBnBowZAAB0Bo0RBozhAADyAAA8BpABBo_PBo8FBo5VAADEBo7hAADyAAA8Bo-hAADyAAA8AAAUAAAYBpfhBpIRBpFPAAAyBpHVAAHKAAG2BpaBBpRFBpMZAAF-BpQPBpPTAAC-AACkAAAUBpZfBpWPBpVVAADEAADGBpYZAAF-AAAUAACmBpePBpdTAAC-AADKAAGuAAA8Bp2RBp1ZBpsFBplVAAByBpnPAAHQBprhBpqnAADyAAG2AAA8Bp0fBpvVAAByBpznBpyhAADyAAA8AADGAACwAABkBqEBBqDPBp6VAADEBqCFBqBfBp-TAAC-BqAZAABMAABkAACgAAECAAD6AACCBuDnBqIlAABOBrobBqLXAAAcBrBPBqOTAAC-BqkRBqRjAABEBqfDBqUVAAHEBqWBAAAOBqcFBqZZAACSBqbhAADyAAA4BqeZAACSAAG4BqhhAADyBqjZAACSAAA4BqmVAAHEBrAZBqphAADyBq1DBq0jBqtBAAAYBqvfAABGBqzFBqypAAHgAAHoAAAQAAAoBq_FBq-BBq5fAABGBq9jBq8pAAFYAAHoAAAoAAF0AAB-AAAiBrDhAADyBrXRBrWTBrHfAABGBrVVBrKjAABiBrQFBrNDAAAABrPZAAH2AAA4BrUBBrTDAAGEAAEEAAEIAABaAAA6BrnjBrafAABGBrmVBrhBBreFAAFoBrgDAAGaAAEEBrlDBrkFAAG-AAD-AAC6AABaAAAyBs2DBsTjBrshAADyBr-PBrvRAABEBrxVAAHEBr9ZBr8XBr1fAAEMBr3BAAFsBr7FBr6pAAHgAAFaAAA2AAA8AAByBsSXBsBfAAEMBsFRBsETAABiAACsBsHBAAGaBsRFBsQTBsLVAAAABsPZBsOpAAHgAAFaAAByAACsAAHYAAA8BsvXBsWfAAEMBsuZBsjRBsaPAAAUBscBAAFsBsiFBsfTAAAgBshhAADyAACsAABKBstTBsmPAAC-BsqFBspVAAAAAACgBssBAAFsAABKAABuAABkBszPBsyhAADyAAA8Bs1hAADyAAA8BtgjBtFRBs6hAADyBtEXBs9fAAEMBtDFBtAPAABEBtCTAABiAACsAAAwAAA8BtLfBtIXAAEMBtKhAADyAAA8BtfFBtYBBtPVAAFoBtXZBtShAADyBtWXBtVpAAFYAAFaAAA8AAByBteVBtbPAAHEBtdhAADyAAC6AACyAAAwBtyRBtvXBtkfAAEMBtuFBttZBtoPAAAUBtqTAAAgBtshAADyAACsAABkAAAwBtxhAADyAAA8BuCBBuBTBt2PAAC-BuAXBt5fAAEGBt_FBt-ZBt9hAADyAAAyAABkAAAwAAD6AABuAACCBvPTBuWbBuHXAAAcBuVhBuKPAAC-BuQRBuNjAAD0BuPZAAH2AAB0BuUZBuTjAAGCAAEqAAAUAABABvOlBvDjBuaRAAEKBuchAAA-BvCXBuxDBumFBuhVAAAABujfAAACBulZAADcAAByBuoZAADcBuwVBurPAAC-ButBAACCBuvfAAEGAABMAAByBu7VBu0PAAC-Bu6BBu3FAAFiBu5fAAEGAAAwAAIOBvBBBvAFBu_ZAADcAAByAAAuAAG0AABABvFhAAA-BvNXBvMZBvJRAAAgBvLPAAC-AAAyAAB0AABAAABqBvpjBvclBvThAAA-BvbXBvaPBvXRAACEBvZZAADcAAAiAABwAABABvobBvfXAAAcBvnhBvmPBvjZAAGCBvlRAAAyAAAiAAA6AABAAABqBwVRBwUZBwLXBvubAAAcBwKlBv9BBvyDAAFsBv4FBv1PAAAUBv3hAAA-AABwBv8fBv7VAACeAAAuAAAwBwFFBwEDBwBPAAAUBwDhAAA-AABwAAGyBwJVBwIfAACeAAEcAAFoAABqBwThBwSPBwPbAACSBwRlAAA-AABqAAA6AABAAAB0AABiB9ylB1BbBxUnBwbXAAEQBwddAABqBw_RBwkjBwhPAABEBwjTAABiAAA6BwqPBwnhAADyBwpZAAIQAAA4Bw-VBw3DBwuBAAIsBwwFAADGBwyhAADyBw2ZBw1fAACeAAEIAAA4Bw7ZBw6TAACkAAA6Bw9hAADyAAA4AABaBxJPBxCTAAC-BxIZBxFjAABkBxHhAADyAAAoAAAiBxTZBxMfAACmBxSVBxPjAABkBxRhAADyAAAyAABaAAAUBzGdByTRBxejBxZhAAHUBxbTAABuBxdPAAHSAABwByGDBxrBBxihAAHUBxkPAAIWBxqTBxnfAACuBxpZAAAYAAIqAABwBx3FBxuXAAAmBxwfAAAwBx2ZBxzVAAAuBx1PAAHQAAD2AAIqBx_ZBx6PAAHQBx8hAAHUBx-VAAByAADYByFfByCXAAAmByEhAAHUAAA4AABMByOZByJPAAHQByLhAAHUByNTAAAiAABwByQXAAAmByShAAHUAAA4By_jByWhAAHUBysFBydDByafAAAwBycXAAAmAAC8ByfXAAAmByhZAABkByrPByqfBylBAABKBynTAAC-BypVAADEAAHeAAC8AAAUBy6PByvXAAAmByxZAABkBy5fBy4DBy1BAACCBy3VAADEAAA2AAAqAAC8By8XAAAmBy-ZAABkAAAUBzBhAAHUBzFPBzEVAADEAAD4AAAyBzyjBzjXBzQRBzLTAAEOBzNhAAA8BzPPAAD6AABwBzSZAABkBziTBzVfAAEGBzhVBzcBBzZFAAFyBzbDAACCAAAqBzgDBzfFAAFwAABMAAFuAAByAAAiBzxhBzqRBznTAAD0BzpPAAAyAAA6BzsZAABkBzwPBzvTAAC-AAAiAAAUAABAB1AZB0hRB0MXBz_BBz4DAAAYBz6PAAAUBz8TAAAgBz-hAAA8AABwB0BTAAAgB0HFB0EPAAAUB0GhAAA8AABwB0JPAAAUB0LhAAA8AABwB0ghB0PPAAHuB0XBB0SDAAAYB0WVB0VFAAA2AAAqAABaB0fVB0cFB0bTAAHsAAA6B0eTAAHsAAA6AABaAABAB05XB04TB0vFB0qDB0nfAACwB0pVAAFwAAD4B0sPAAC-B0uhAAA8AAAyB0zBB0yDAAAYAAAqB03VB02fAAEGAAEcAAA2AABiB0_hB0-PB09TAAC-AABiAAEqAABAAAB0B57DB2SnB1zRB1SjB1HBAACCB1JPAABEB1RfB1MXAAEMB1OVAAD4B1QTAABiAAIkAACIB1mBB1ddB1WXAAAmB1YVAAIsB1aPAAGUB1cTAADKAAIkB1fPAAGUB1hTAADKB1lXB1kfAAEMAACIAAA6B1qFB1pfAAEaAACIB1wXB1tdAAAmB1vfAAEMAACIB1yhAADyAAIoB2RfB12XAAEMB14FAAEaB2KPB17hAADyB2DjB1-ZAAIqB2AVAAHEB2CBAACCAAA2B2FVAAHEB2JBB2ITAAC-AAHOAAA2B2QZB2NjAAIqB2PhAADyAAAyAAAUAACIB3eXB2VdAAAmB3HjB2wRB2bTB2afAAEGAACIB2lhB2eBAACCB2kfB2hFAAEEB2jZAAA4AABQAACIB2vPB2qFB2pfAAD8AACIB2sZAAAUB2uBAACCAABQAABwB3CZB2zBAACCB3BfB22hAAA4B24TAAEGB3APB27VAAD2B2_FB2-pAAFWAAIGAAA2AABwAACIB3GTB3FfAAEGAACIAAAiB3dZB3YRB3XfB3MTAAAgB3OPAAAUB3WhB3RFAAEEB3TBAACQB3VVAACeAAFoAABwAACIB3cTB3bfAAEGAACIAABiAAB0B5ihB4dRB3sjB3jTAAD0B3pdB3mVAAHKB3oPAAAyAAIkB3rPAAAyAAA6B4EdB37BB3wZAAIiB36fB3zFAAEUB31PAAC6B33TAAImB35VAAHwAAIkAACIB3_FB3-fAAEUAACIB4DZB4CVAAByAAFoAABQB4KBB4HPAAC6B4JTAAImAAA6B4cZB4XPB4WpB4PFAAFWB4VfB4STAABYB4UVAACeAAFoAACIAAIGB4bVB4afAACeAACIAABaAAB0B5JjB48PB4pdB4iZAAF-B4kBAACCB4oFB4nfAAEUAACIAABQB4rBAACCB43ZB42pB4vTAABYB4xFAAFWB41fB40VAAHCAAA2AAAQAAIGB47FB46TAAC-AAAiAABQB5IZB4_dAAF-B5BBAACCB5HFB5GVB5FpAAFWAAIGAABaAAH8AAAUB5bdB5aVB5PFB5OfAAEUAACIB5VBB5SPAADEB5UZAAIiAAAUB5ZfB5YPAADEAAH8AACIAAD4B5hZB5gPB5fTAAC-AABiAAEqAAB0B5wjB5vpB5uVB5nFAAFWB5tdB5qZAAIgB5sBAACCAABQAABAAAIIAAIKB56dB55VB54ZB51RAAByB53PAADEAAAyAAA4AAIIAABAB71dB5-XAAAmB7CRB6TZB6IjB6DnAAB0B6FhAAF-B6HVAAByAAIIB6KVAAByB6SFB6NPAAHQB6RfB6QTAAAiAAIkAACIAAAqB6zjB6yFB6fnB6YPAABEB6eBB6bVAAA2B6dfAAEcAACIAAAYB6phB6oBB6jPAAAyB6lVAAA2B6nfAADWAACIAAAYB6xfB6wBB6tPAAEYB6vTAAAQAABwAAAYAACIAAAqB7BBB7AfB6_FB64PAAEYB6-hB67TAAAQB69VAAA2AAIkAAA4AAAqAACIAAAYB7sBB7LVB7GPAADEB7KFB7JZAAG4AAAUAAAqB7rfB7ajB7TZB7QnAAB0B7ShAAF-AAIIB7ZFB7WhAADWB7YnAAEcAAIIAAAqB7mTB7hhB7ePAAC-B7gnAADyAAD4B7lnB7kPAAC-AAAyAAD4B7qhB7pnAADyAABiAAHOAACIB70FB7zPB7wTAAC-B7yVAADEAAHeAAGuAAAqB9xfB8mXB75nAAEMB8XZB8KRB79TAAAgB7_VAACeB8JFB8CBAABMB8IjB8FPAAAUB8HhAAA4AABwAAGOAAAqB8OBB8NFAABMAAAqB8WjB8VVB8SPAAD2B8UhAAA4AAIOAAG0AAGyB8lBB8aTAAEGB8kRB8jFB8ijB8fPAAD-B8hhAAEIAABwAAB0AAAqAAAiAAAYB9KnB85PB8wjB8rRAABEB8tVAAHEB8vZAAIqAAByB8yhAADyB84BB83ZB82FAABMAAAqAAA4AACcB9DRB9CVB89jAAD4B8_ZAACeB9BhAADyAAA4AABaB9JBB9IZB9HFAABMAAAqAAAUAAGuB9whB9ZRB9SjB9PPAAAyB9RTAAD0AAA6B9YBB9XFB9WZAABMAAB0AAAqAAGyB9nBB9iPB9dTAAC-B9hZB9gFAABMAAAqAAAiB9mZB9lFAABMAAAqAAAUB9vVB9uPB9tjB9sZAAHCAAAYAAGyAAGuAAG0AABAAACICB-nB_rjB92hAADyB-4XB-VPB96dAAAmB98RAABEB9-fAAEMB-UbB-BVAAHEB-TZB-KBB-FDAAAYB-JFB-IpAAFYAAHcAAAqB-SFB-NTAAC-B-RDB-QpAAHaAAHcAAHeAAA2AAByAACIB-XfAAEMB-3TB-aRAABiB-2bB-pBB-eDAAGwB-oFB-hdAAAmB-jVAAFoB-nZB-mpAAFYAAHcAAByAAAqB-1FB-0DB-tdAAAmB-vVAAFwB-zZB-ypAAHaAAHcAAByAAC6AAF4AACIAAFKB_WPB-7RAABEB_NdB--ZAAB0B_AVAADEB_IBB_HfB_EFAAEcB_GTAAC-AADiAACeB_MFB_LTAAC-AADiAAA2B_VpB_QVAAHEB_UZB_TfAAIqAAEwAAByAAHcB_qfB_ZZAAIqB_pRB_kFB_dBAAEcB_fTAABiB_jbB_iDAACwAACQAAA8B_mVAAD4B_oTAABiAAFIAAAUAAEwCBDXB_udAAAmB_wfAAEMCBCbCAdRCAOBB_7DB_2TAAAkB_4PAAGuB_6hAADyAAFKCADPB_-ZAAAUCACpCABVAAHEAAHAAAHcCAFhAADyCANTCAIZAAAgCAMVCALFAAA2AAAqAAHAAAFKCAcFCAXZCASPAAAUCAUTAAAgCAWhAADyAAFKCAbDCAapAAHaAAHcAACCAABsCBBTCAyFCAhPAAC-CApZCAmDCAlhAADyAAAyCAohAADyAAAyCAxVCAsDAAFwCAwBCAvhAADyAAAyAACCAAByCBABCA1PAAC-CA5ZCA4DAAAYAAAqCA_VCA-pCA9hAADyAAAyAAHcAAByAABsAAEsAACICBFhAADyCBnPCBmbCBXFCBKVAAHECBURCBTZCBSfCBPBAABMCBRDAACwAACCAAEwAAA4CBWTAAC-AADeCBlBCBkDCBfRCBcdAAIWCBeZAAAYAAA4CBhTAAC-CBjVAAHEAADeAAAqAABsAAA8CB9RCB8fCB7ZCBsVAACeCB0FCBzTCBwBAAAQCBydAAAiAABaAAFICB6BCB5dCB4TAAAiAAFIAABaAABsAAA4AAEwAAAyCE4fCE3VCDSdCCDXAAAmCCnRCCGZAAByCCWBCCJFAAA2CCVpCCMPAADECCQbCCPDAACyAAAqCCUhCCTjAAHKAABkAAA8AADuCCgjCCZhAAHKCCfbCCeDCCdFAAAuAAIAAACQAAA8CCmDCClFCCkbAAAuAABkAABsAACCCCpPAADECDLbCC6FCCtDAAAuCCxBCCwZAABMAAAUCC5pCC4hCC3jCC2ZAAF-AAAUAACCAAC6AADuCDKpCDDBCDCZCC_jAAIgCDBDAAAYAAAqAAAUCDJhCDIjCDHZAAF-AAAUAABsAAF4AADuCDRhCDQjCDPZAAF-AAAUAAD6AAA8CE2pCD5TCDWXAAEGCDsjCDZRAADmCDbPAAC-CDlBCDeFAAFYCDkbCDjDCDiZAAAYAAAUAAAqAABqCDrDCDqFCDpbAACwAABqAAF8AAF6CD4ZCDzBCDwRAACeCDyPAAC-AAEqCD1PAAC-CD3RAACeAAEqAAB0CEVRCD8ZAACeCEUjCEPXCEGBCEBFAAA2CEDPAAD2CEFhAAEAAABwCEODCEJPAAD2CENbCEMhAAEAAABwAABqAAIcCEThCESPAAAyAAA6AABAAAB0CE1jCEmBCElZCEaFAABMCEgXCEdhAAA4CEfPAAD2AABwCEkPCEjhAAHCAABAAAA6AAAiCEuXCEtZCEqPAAD2CEshAAA4AABwAAAiCE0PCEzhCEyZAAHCAAAiAABAAAA6AABiAADuAADsAAEoCRZJCNodCJPnCFqlCE_XAABgCFBbAABqCFHPCFETAAFSCFGVAAFOAAASCFfZCFKjAAB0CFQRCFNVAAByCFPTAAAiAAASCFUBCFThAAA-AAAyCFaFCFZDCFYhAAA-AAAyAAGuCFefCFdhAAA-AAAyAAD-CFpRCFmjCFjVAAD4CFlTAABiAAASCFohAAA-AAA4AAAUCHEjCGLXCFuhAABACFwZAAB0CF4TCFzRAABiCF1PAAA6CF3bAAAcAAHuCGKVCF7PAABaCGFBCF-FAAFoCGAbAAAcCGCDAAGcCGERAAD4AAHuCGHbAAAcCGJRAAD4AAHuAAASCGNZAAB0CGTRCGQTAABiCGSVAAD4AAASCGvBCGaFCGXVAAFoCGZfAAEcAACeCGmbCGlPCGeTAAGWCGgDAAGyCGkfCGjVAACiAAASAAAEAAAUCGuhCGpDAAHyCGtTCGsPAABwAAAUAAH6AAA8CHDPCG2TCGzbAAGWCG1hAABwAAA8CHCFCG7DCG6VAAH4AAASCHBbCHAVCG_fAACiAAAEAAASAAAYAAFAAAAUCHkXCHHbAAAcCHRTCHKPAAA6CHMhAABACHQRCHPZAAAiAABkAAAyCHjfCHiVCHhZCHWRAAByCHcFCHZBAABMCHbDAAGYAACCCHehAABACHgPAABaAAAyAABkAAASAAAECIubCIPDCH-VCHpFAAAuCHxRCHsBAAG0CHuZAAByCHwhAAEyAAA4CH7PCH0TAAGWCH6BCH3ZAAAYCH5fAACiAAAEAAFACH9hAAEyAAAyCIOTCIBPAAGWCINfCIEFAAAwCIKBCIHRAACuCIJZAAAYAAAUCIMhAAEyAADYAAD2AAASCIZRCIWZCITVAAByCIVTAAAiAAASCIYhAAEyAAA4CInFCIchAAEyCImPCIfTAAGWCIlBCIkVCIjZAAG4AAA4AAASAACCAAAyCItTCIqPAAGWCIshAAEyAAAyAAFCCI2RCI1ZCIyVAAByCI0TAAAiAAASAABkCJOPCI7TCI6hAABwAAA8CJFDCJEVCI_FAAH4CJDBCJCZAAIUAABkAAFAAAASCJNFCJMBCJLZCJKVAAG4AAASAABkAACCAAFCAAD6CNnVCNmfCKLPCJUXAABaCJWbAACiCJyZCJZRAAByCJnFCJcBAABMCJeDAAH4CJilCJhpAAFMAAEeCJmjCJlhAAHCAAA8AACCCJxpCJqlAAFMCJsjAAIgCJwDCJvBAAIUAABCAAE0AAEeCJ2lCJ1pAAFMAAEeCKADCJ5FAAH4CJ_jCJ-BCJ9hAAHyAAA8AABSAABkCKKBCKJFCKIjCKFRAAA2CKHhAADYAAA8AABkAAE0AAAYCLrRCKOZAAByCKwbCKfDCKSFAAAuCKUBAACyCKejCKXlAACgCKZhAAHICKdTCKcpAADmAAEeAABwAABCCKllCKijAACgCKkpAAFaAAEeCKvFCKoBAAA2CKshCKrjAAHIAACCCKuXAAAcAACQAAE0CLKlCK3XCK0hAAA-CK2pAAFUAAEeCK5hAAA-CLJjCLCDCK9FAAECCLBTCLApAADmAAEeAABwCLITCLHBCLGFAAAQAAIaAAAYAABwAAA4CLcFCLRXCLOBAAA2CLQDAAGYAAAYCLTBAAA2CLbhCLajCLZTCLYpAADmAAEeAAFmAABkAAA8CLqBCLjhCLijCLhDAAHyAAE0AABkCLpXCLoTCLnDAAGMAAE0AABwAAA8AABSCMrFCMADCLvXAAGYCLxbAAAuCL_ZCL6jCL1BAABMCL3hAAH0CL5pAAIgAAEeCL-lCL9hAAA-AAAyAAD6AAAUCMQBCMDZAABMCMPXCMKhCMHjAACWCMJpAAHoAAEeCMOpCMNjAAFYAAAyAAEeAAAUCMelCMThAAA-CMXXCMWpAAFUAAEeCMdbCMcjCMbpAAFaAAEeAAAyAAGuCMqhCMpjCMkXCMjpAAHoAAEeCMoZCMnbAAGCAAGuAAAUAACCAAC6CNNhCMulAAA-CNAjCM_DCM4ZCMzXAAA4CM1BAAHyCM3pAAIgAAEeCM-XCM7BAAHyCM9bAAAcAABSAAAUAAE0CNMBCNLDCNGXCNFpAAHoAAEeCNKbCNJZAAAYAAAUAAD6AAE0AABCCNljCNWlCNVpCNSXAAFUCNUZAAIgAAAUAAEeCNkBCNfbCNepCNbZAAIgCNdXAAAcAAAUAAEeCNjZCNipAAIgAAEeAAHuAAB2AAAyAAFEAAGACRYVCRXfCPGlCOTnCNuPAAFOCNwXAADoCOARCNzjAAD4CN7DCN2FAADGCN4BAAIsCN6ZAACeAAE8CN9ZAACeCN_hAAA-AAA4COMFCOJjCOEBAAEcCOGDAADGCOIZAAIqAAAUCOLhAAA-AAAyCOSZCOPjAAIqCORhAAA-AAAyAAAUCOfPCOcjCOXRAACECOZhAAA-CObpAAFMAADkCOepAAFMAADkCO9jCOihAAA-CO8XCOvFCOmDAAISCOupCOpBAAFYCOrbAAAcCOtZAADcAAAYAADkCOxZAADcCO7BCO6pCO5TCO2DAACCCO4bAAAcAADqAABwAADkAAE8AABACO_hAAA-CPFRCPEpCPDZAACeAAB0AADkAAAyCQWbCPJXAAAcCPrZCPMRAACeCPcjCPXFCPQBAABMCPShAAGCCPUDAACwCPWnAAIqAABACPZhAAGCCPbnAAIqAABACPePAACiCPmDCPlTCPiBAAAYCPkFAACwAAE4AAA6CPqFCPpBAABMAACCAAE2CP_FCPuPAACiCP-RCPxBAAA2CP5jCP0nAAD4CP4pCP3DAACwAAIcAADkCP9pCP8DAACwAACCAADkAAAUCQLjCQIRCQDnAAD4CQHDCQGBAACyAAE8AAE0CQKPAACiAAAUCQVDCQUpCQRRCQQBAACyAAE8CQTPAACiAAAUAADkAAE6CRWnCQ9jCQqFCQbBAAEcCQdRAAD4CQjXCQgZAAIqCQiDAAISAAAYCQlZAAIqCQpPCQoDAAH4AAAYAAAUCQsRAAD4CQuZAAIqCQ8DCQ1XCQyhAAC8CQ0PAAD2AAHuCQ7PCQ6hCQ5TAABwAAAiAAA8AAAUAADqCRVZCRARAACeCROXCRNpCRIDCRFPAAD2CRHhAAC8AAAyCRMFCRLBAABMAACCAADqAADkCRUTCRTPCRShAABwAAA8AAD6AABuAABkAABqAAAIAAAGCZnnCYgdCWdTCTSjCRfRAABiCRhZAAB0CSTXCRkhAABACR-bCRnlAABqCR3FCRuBCRrVAAFoCRtfAAEcAACeCRwPAAA6CR2DCRzfAAAwCR1VAAAuAACeAAC6CR5PAAA6CR9BCR8DAAGyAAAqAAF4CSKFCSJfCSCBAAEcCSEPAAA6CSIlCSHDAAEaAAAYAAHuAACICSSBCSRDCSOPAAA6CSQlAACCAAHuAAAqAABQCS5FCSqbCSXlAABqCShfCSaDAAAwCScBAAEcCSgPCSfhAABwAACQAAAUCSpVCSkBAAFoCSohCSnPAABwAAAUAAEwAACeCSuBCStfAAEcAACICS4DCSzlCSyfAAEaAACICS3hCS2PAABwAAAUAAA8AAAYCTJBCTAlCS9bAABqCS_DAACCAAAqCTIDCTHPCTEhAABwCTGbAAGyAAA8AAAUAAAqCTRbCTMlAABqCTQPCTPhAABwAAIAAAAUAABQCUolCTVbAABqCT_DCToBCTZRAADKCThhCTcXAABACTePAABwCTgZAAIcAAAUCTjZAAIcCTnPCTmXAAA6AAA4AAAyCTsFCTrfAAEaAACICT2XCTvPAAA6CTxhAABACT1ZCT0RAAAiAAAyAABQCT-ZCT5RAAAiCT9PCT8hAABwAAIoAAH8AABQCUPXCUCPAAA6CUEhAABACUOFCUNRCUIZAAAiCUMBCULfAAAQAACIAAAYAAAyAAAqCUnFCUcZCUTRAAAiCUXBCUWfAABMAACICUbPCUahAABwAACcAAGuCUmhCUfPAABwCUlRCUkBCUjfAAAQAACIAAAYAAAUAAA4AAAqCVOXCUrPAAA6CUthAABACVNRCVAFCUxZAAAiCU_bCU4DCU1fAAAwCU3VAAAuAAHCCU-BCU7VAAA2CU9fAAAQAAHCAACCAABkCVMBCVDZAAAiCVLDCVKbCVHVAAG0CVJfAACuAAHCAABkAAAqAABsAAAyCWEhCVvFCVSPAABwCVkRCVVZAAAiCVjbCVcDCVZfAAAwCVbVAAAuAAD2CViBCVfVAAA2CVhfAAAQAAD2AACCAABkCVubCVtfCVoDAAAwCVsBCVrZAABMAAAUAACCAAFGAAD6CWDBCWCDCVzPAABwCV9RCV2ZAAAiCV8bCV5VAAG0CV7fAACuAAD2AABkCWBbCWAZAAAYAAAUAAD6AAAqAABsCWQFCWPbCWOfCWJDAAAwCWNZCWMBAABMAACCAAA4AAEwAAA8CWcBCWbfCWaZCWVRAAAiCWZDCWYbAAAYAAA8AAAqAAA4AAEwAABsCYffCYeVCXfRCWijAAD4CXKlCWlbAABqCW9XCWyFCWpDAADGCWrZAAByCWtPAABaCWvhAABACWxBAAA2AAAYCW0ZAAByCW8BCW3hAABACW5PAABaCW7DAAIsAAAqAABQCW_ZAAByCXFFCXCDAADGCXEBAAA2AAAYCXJBCXIDAAIsAAAqAABQCXMZAAByCXSXCXPhAABACXRPAABaAABoCXebCXZDCXWFAAAuCXYBAACyAABsCXdBCXcFAAA2AAAqAACCAABkCX7FCXqjCXjBAAEcCXpDCXmbAAAuCXoZAAB0AAH2AAGECX6lCXtDAADGCXvbAABqCX1XCX0BCXzZAABMAAH2AAGECX5BCX4ZAABMAAH2AAGEAAEKCYNlCX-bAABqCYMZCYBjAAB0CYHXCYEhAABACYGPAABaAAAyCYLBCYKDAAIcAAAqAAFAAAH2CYdjCYQZAAB0CYcBCYXXCYUhAABACYWPAABaAABoCYbbCYaDAAGyAAAqAAH2AAFAAAEKAAASAAAECZmfCZlVCZkbCYllAACmCZVjCYoRAAD4CZABCYrFAAEcCY3hCYuZAAIqCYwXAAC8CY2pCY1PCY0TAABYAAAiAAAUAADkCY_pCY6ZAAIqCY-PCY9XAAD2AACAAAICAADkCZIhCZDZAAIqCZHDCZGFAACwAAE8AACOCZQDCZLFAACwCZPXCZOPAAD2AAF4AACACZUXCZTPAAD2AAC6AACACZjZCZYRAACeCZeBCZbFAABMCZdDAAAYAAAqCZiDCZhFAACwAABsAACCAAC2AACUAAAGAAAICd_lCd-fCd9VCbKbCaZDCZuFAACwCZ0RCZxBAACyCZzjAACgAABCCaGjCZ3ZAABkCaDdCaAXCZ7PAABaCZ9hAAA8CZ_BAACCAAB2CaCpAAFaAAEeCaFBAACCAAE8CaKdCaJpAAFaAAEeCaYpCaRXCaQBCaPZAAAYAAB0AABCCaXPCaWTCaVhAABYAABAAABiAAEqAADkCanjCacRAACgCamFCafBAABKCajdCaipAAFaAAEeCalZAABkAACOAAAqCbJBCa2dCa1FCasRAAA2CayPCavXAABaCaxpAAFaAAEeCa0pAAFaAAEeAAAqCbIpCa7RCa6FAAA2AAAqCbBXCa-PAAD2CbAhAAA8AAAyCbHPCbGTCbFhAABYAABAAABiAAEqAADkAAGaCd8dCcjXCbsRCbPZAAByCbfFCbSBAAA2CbeDCbVhAAB-CbXPAABaCbdTCbajAADQCbcpAAFWAAEeAABwAAAYCbrBCbiPAABaCbqDCblhAAHmCbpTCbopAAHWAAEeAABwAAAqAABQCbuPAABaCcKBCcBFCb8hCbzjAACWCb1DAAB-Cb3ZAABMCb7TCb6pAAHoAAEeAABiCcAjCb_pAAFYAAEeAAAyCcJpCcEhAAHoCcIjCcHDAACCAAAqAAAyAAEeCcYDCcRFCcOhAAB-CcQpAAFWAAEeCcXjCcWhCcVZAAA4AABQAAB2AABCCciTCchFCcgjCcfZCcehAAA4AAIYAAAYAAGaAAAqAAGECc_RCcmZAAByCcyFCcpBAAA2CcxDCcsjAAECCcwhCcvpAAFWAAEeAAA4AAAYCc-hCc9BCc8DCc3PAAC6Cc7TCc6pAAHWAAEeAAGqAAAqAABQAAGoCdbBCdKjCdHFCdEZAABMCdGpAAFYAAEeCdJDAACCAAAqCdahCdZTCdUFCdPZAABMCdTPCdSpAABYAAEeAAAUCdYPCdXpAABYAAEeAAHGAABiAAGoCdvDCdmjCdlpCdgFAAFWCdkPCdjZAAIgAABQAAH8AAEeCduFCdtTCdshCdrpAAFWAAEeAAGoAABiAABCCd7jCd6TCd5FCd4PCd3hCd2ZAAHCAAAYAAGoAAGuAAAqAAGEAAGaAACUAAGAAAFEAABOC3yXCq9hCj-PCfzdCeGnAABACfAlCeljCeKRAAAyCeiLCeNJAACACePbAAA8CeRVAABaCeTZAAA4CebBCeafCeXFAAEICeZTAAA6AAFcAACICehFCegDCeffAAEEAACIAAAYAAA2CekVAABaAAGACenVAABaCe_LCe-RCerJAACACe1BCeuDAAC6CewbAAA8Ce0fCezFAAD-AAAqAACICe9FCe4bAAA8Ce8DCe7fAAEEAACIAAGOAAFoAAD4AAGACfCVAABaCfyJCfxLCfaRCfHTAAA6CfJjAAAyCfTBCfMDAAGGCfSFCfPZAAAUCfRbAACUAABkAADGCfZFCfWbAACUCfYZAAAUAABkAAFoCfwjCflDCfebAACUCfgZAAA4CfkfCfjTAAA6AACkAACeCfvBCfuFCfppAAFYCfrfAAEICftbAACUAACmAADGAAIsAAD4AAGAAADsCj5LChIbCf3lAAA8CgJJCf6nAAGoCgCjCf9RAAAyCf_ZAAA4CgBTAAGqAAAiCgIZCgFRAAAUCgHTAAGqAABiAAB0CghjCgMRAAAyCgcnCgPZAAA4CgZFCgSfAAC8CgYVCgVBAADYCgXTAABwAAAiAAByCgbTAABwAAAiCggVCgffAAD2AAEoAADsChDnCg8RCgzBCgmDAAGuCgyFCgpfAAC8CgrZAAAUCgxpCguTAABYCgwVAAA2AAHAAAHcAAAqCg7FCg2ZAAAUCg6DCg5VAAGmAAHAAACCAABsCg-TAABwChCVChBfAAC8AAEsAADeChHVChGfAAD2AAEoAADsCjIlCiLDChgRChNjAAAyChPBAAC6ChZFChSfAAEEChYJChVnAABOChXZAAAUAAB0AACIChbZAAAUChfnCheJAABOAABQAAB0Ch2ZChtfChkFAAEEChmjAAA4ChonAAC8ChsTChrVAAD2AAD4AABiCh1JChwnAABOChyjAAA4Ch0TAABoAABiAACICiAfCh5FAAEECh_TCh8JAABoCh-VAAD2AAByAAAiCiKVCiJJCiEnAABOCiIjCiHTAABoAAAiAAB0AACIAAByCihfCiYZCiPjAAA4CiRnAAC8CiTVAAD2CiXBCiWRAAAUAAD4AAGyCiaVAAD2CigRCidjAAAyCifnAAC8AAB0AAByCjHFCi0ZCilRAAAUCivBCiojAAA4CiuJCirTAABoCitnAABOAABiAACICizTCiyJAABoAACIAACuCi8RCi3jAAAyCi7nCi6JAABOAACIAAB0CjGBCjBjCjAVAADYAAByCjFnCjETAABwAAAiAAB0AAAYAAAwCj4nCjhjCjMfAAC8CjORAAAyCjYFCjXpCjSBAAFYCjUTAABYCjWZAAA4AAAiAAFaCjgDCjbZAAA4CjfBCjeJAAGaAACIAABMAAAwCj3pCjkfAAC8CjsFCjpRCjoZAAAUAABkCjrTAABYAABuCj2DCjzRCjyBCjxJAAIYAACIAABKCj1TAABYAABuAAAwAAFaAABqCj9fCj8VAAD2AAAGAAAICq8VCoLfCkCnAAC8CleRCknlCkGjAAEACkkdCkVDCkKFAAB-CkMBAAHmCkULCkPZAAByCkRJAACACkTbAAA8AABQAABCCkXZAAByCkhLCkaJAACACkeBCkdFAAA2AAAqCkgbAAA8AAAYCkjpAAHoAAEeCkmZAACeAAB0ClRdCk8FCkrBAAA2CktZAAByCk5JCk2DCkxLAAAMCkzbAAAuCk1jAAEAAABkCk4jAAEAAACCCk7pAAHoAADuClOJCk_ZAAByClFLClCbAACUClEjAAEAAABkClHjAAEAClNBClMDClLbAACyAABkAAE0AABCClQpAAHoAADuClXJClUjAAEAClWZAACeAAB0CldpClajAAEAClcZAACeAAB0AADuCmilCl_FCliDAAEEClqjCllBAAEIClnZAAA4ClpbAAA8AAAYCl-LCl1dCluJAACACl0BClxZAABMClzbAAA8AACSAAAOCl9TCl4JAAH-Cl8BCl7ZAABMAAB0AAAOAABiAABECmVLCmMJCmDdAACACmJjCmGZAAA4CmITAAH-AAAiCmLTAAH-AABiCmObAAA8CmUZCmTBCmSDAACQAAAqAAAKAACSCmhBCmgjCmZZAAA4CmbbAAA8CmfdCmeDAACCAACaAAHQAABEAAAKCn0JCnZLCnIdCm5FCmoDAAAMCmwBCmrjAACWCmtZAABMCmvbAACUAABkCm4TCmzbAACUCm3ZCm2jAAA4AACCAAAYAADKCnDDCnCBCm9jAACYCm_bAACUCnBZAACOAABkAAAKCnHjCnGpAAHoAAFWAACMCnYbCnLTAAFkCnXjCnSBCnPFAAEICnRDAACcAACoCnWDCnVFAACwAAAKAADKAABiAABqCnzjCnoFCndBAAEICnldCnkDCnhbAAAuCnjZAAA4AAIQAAGUCnnZAAA4AAHQCnyDCnrZAAA4CnxdCnwBCnvbAACcAAIQAAAKAAHQAAE0AABECoKjCoJpCoABCn5FAAEICn7ZAAA4Cn_bCn-DAACcAAAqAACSCoIDCoDZAAA4CoHbCoGFAACwAAAKAACSAAAOAADuAACECpVnCoOdAABACpULCo1JCoiFCoTDAAG-CoZjCoWRAAD4CoYZAAA4AAGQCobbAAGoCodlAABOCohRCogBAAA2AACCAAEkCokbAAGoCo0DCorjCooRAAD4CoqBAAGaAAAKCotlAABOCozRCoyBCoxTAAGEAAGgAABKAAEkAAAwCpTbCpIRCo5jAAD4Co7lAAA8CpBFCo-DAAGmCpABAAA2AACCCpHBCpGDCpFTAAGkAAGgAAAqAABsCpKlAAA8CpSjCpPBCpOZAAA4AAGQCpRZAAA4AAGQAACEAACIAAAICq7LCqklCqFjCpqdCpbZAAA4CppRCpiDCpfBAACCCphFAAB-AABMCpkbAAA8CpoFCpnBAAA2AAAYAACwAAGQCpsbAAA8Cp6DCp5TCp2RCpxFAADQCpzBAACCCp1JAAEKAACICp4ZAAA4AAGQAAGgCqEFCqDJCqCTCp_BAAFiCqBZAAA4AAAYAAGgAACIAAAwCqjRCqQdCqNDCqKBAAHmCqMFAAB-AAEcCqPZAAByAAIqCqiZCqTbAAA8CqdDCqWBAACQCqcFCqbJCqaTAAAAAAGgAACIAAEcCqhFCqgBAAA2AAGyAAAwAAB0AACKCq6JCq5bCqwjCqpdAACUCqvTCqsRAAGiCquZAAA4AAGQAAGgCq4RCqzdAACUCq3ZCq2TAAH2AAGgAAB0AACKAACmAAEoAAFEAACGCwtPCwmnCtHdCsMjCrDRAAEqCrZlCrGbAABqCrIZAAB0CrKVAABaCrMTAAA6CrYJCrRBCrQLAABOAAASCrXFCrWDCrVLAABOAAASAAAYAAA2AAFcCr7FCrcVAABaCrsfCrfZAAB0CrrJCroLCrjbAABGCrlDAADMCrnBAAEcAAAYCrqTAAA6AAASAAA-CruTAAA6Cr6JCr5LCr0BCrzZAAB0AACeCr4DCr3ZAAB0AACeAAHiAAAEAAA-CsLDCr-ZAAB0CsKJCsHBCsCLAAGaCsETAAA6CsGVAABaAAASCsJVAABaAAA2AAA-AAC4CsslCsPbAABqCsRVAABaCsrRCsgDCsVBAAF6CsfFCsYTAAA6CseLCsbJAABOCsdZAAAUAAGCAAASAADCCsiZAAAUCsqFCspJCsmTAAA6CsoLAABOAAASAAGCAAG8AAEgCtGJCsvVAABaCtFRCsyTAAA6CtELCs9DCs2BAAGGCs8FCs5bAACUCs7ZAAAUAABkAADCCtDFCtAbAACUCtCZAAAUAABkAAC4AAASAAEgAAA-CwhLCvMlCttbCtkRCtNjAAD6CtPfAACmCtRZAAAUCtbBCtUDAAGuCtWJAABOCtaFCtZVAAA2AAGsAAAqCtjFCteJAABOCtiDCthVAADGAAGsAAFuAABMCtmVAAG2CtsjCtpfAACmCtrZAABkAAByAAEgCuhFCuAVCtxDAADGCt5BCt0jAAFoCt2ZAAA0Ct4JAABOAAGCCt7JAABOCt_ZCt-fAAD2AACIAAAYCuQRCuNjCuKfCuFBAAD-CuHDAAD8CuJZAAAUAAAYCuMJAABOAACICuPZAAAUAAGsCugjCuXBCuUfAAEcCuWJAABOAACICufDCuaJAABOCueZCudfAAEaAACIAAByAAG0AAEgCvJDCu4jCurRCumBAACCCuoZAAAUCuqJAABOAABQCutBAACCCuzZCuwfAAIqCuyJAABOAACICu3VCu2JAABOAABQAAA2CvARCu_BCu8JAABOCu-ZAAAUAAGCAADCCvIVCvHpCvEJAABOCvGfAAD2AACIAAHkAAEgCvLJAABOAAAqCwgJCwXbCvmRCvRjAAHGCvhFCvUfAABGCvWZAAAUCvaDCvZVAAG-AAGsCvgpCvfBCveVAAA2AAGsAACCAAHkCvlBCvkDAAGuAAC4AADCCwAVCvpfAABGCv1FCvsDAAG-CvyBCvvTAAGqCvxZAAA0AAAiCv0TAAGqAAHiCv9BCv8DCv5TAAGqCv7ZAAAYAAAiAAC4Cv_TAAGqAAAQCwWjCwDfAABGCwVZCwMBCwHDAAAYCwLFCwKpAAFYAAHkAAC4CwUFCwPTAAGqCwTDCwSpAAHgAAHkAAHiAAA2AAByAAEgCwfVCwcFCwbfAAD2AAEmCwefAAD2AAEmAAG6AAA-CwlVCwkfAAD2AAAIAAAGCwsLCwrVCwqfAAD2AAC0AAB8AADyC3xVCz0RCyhnCxklCwzjAAD4Cw5DCw2FAADGCw4BAAIsAADCCxHbCw8dAABqCw-fAACmCxGLCxBJAABOCxFBCxEFAAA2AAAqAAHyAAAICxdFCxUZCxLfAACeCxTTCxOdAAAiCxSJCxRLAABOAAAIAACIAAGgCxcJCxXLAABOCxbTCxaBAAA2AAAYAAC-AAGCCxjJCxiZCxhfAACeAACwAAG8AAAqCygJCxnjAAD4Cx_FCxuLCxrDAAG-CxtBAAA2AACCCx6dCx5TCxyZAAAiCx0BAAA2Cx4DCx3bAAAuAABkAACCAAC-Cx-fCx9ZAACeAAF-AAAICyZbCyMLCyLBCyKDCyFdAACUCyHfAABGCyJTAAGEAAGgAAC4AADCCySdCyRBCyQDAAG0AAC4AADCCyYBCyXDCyWfAACyAAAIAAC4AADCCyfZCycdAAByCyefAACeAAEmAABkAAA-CzzfCzyTCzLFCymBAAAQCy4DCypbAACwCyzlCysjAADQCyyLCyvJAAAACyxZAACeAAGCAADyCy3JCy2LAAAAAADyAAA-Cy6ZAACeCzCjCy_lCy-bAACgAAAYCzBpAADmAAHkCzKJCzJdCzIbCzHLAACUAADyAAAYAAB0AAHyCzxLCzeJCzPbAAFkCzRZAACeCzZjCzUlAAEKCzYDCzXBAAGEAAHMAAC4CzdDCzcBAAGEAADCAAG8CzwlCznbCzijAACgCzmBCzlDAACuAAAqAADCCzpZAACeCzvjCzuDCztpAADmAAHkAAAqAAGCAAA-AADyAABwAAC0C1-lC05nC0QFCz5DAADGC0PjCz8BAAFoC0GZCz_dAAB0C0DLC0CJAABOAAAOC0FbAABkAAIWC0ObC0JdAABqC0NLC0MfAACmAAGQAAHQAAAYAAAyC04BC0fbC0UdAABqC0cLC0XfAACmC0bZC0ajAABkAAAyAAGQC0efAACmAAAIC0rZC0qjC0jdAAB0C0lfAAIqC0pLC0oDAACCAAAwAAAIAAAyC03JC0uLAABOC02TC01dC00DC0zjAACCAAAyAACaAAHQAAC-AACSAAAKC19LC18jC1RbC1QfC1HFC1ADAACwC1CBAABKC1GJC1FTAAFkAABwAAAOC1PTC1KJAAFkC1OBC1NDAACCAAAqAAAKAABwAAC0C1pJC1eFC1dTC1WDAAAAC1YBAAFiC1cZC1bdAAC2AAIOAAAYAABwC1ofC1nBC1iDAACCC1mZC1ldAAC2AAIMAACaAAAKAAC0C17fC16dC1zBC1yZC1vFAABMC1xpAAIgAAHkAACSC15DC14pC13FAAFWAAAKAAHkAAAOAAEyAACIAAAyAADyC3wJC3DLC2gFC2XfC2KDC2FbAACwC2HTAAAAC2JnAAG-AABwC2WBC2VjC2OnAAEcC2QZAABMC2UbC2TTAAFkAABwAAHuAAAyAAC6C2fnC2aDAAG-C2eBC2djAAFoAAAyAAC6AAC0C3CDC2tbC2sBC2nnC2mjAAGaAAAyC2rTC2qfAAFkAAC0AABwAAAKC25fC24jC23ZC2ynAAIqC22dC21pAAIgAAHkAABqAAHuAAAyC3BjC3AZC2_dC2-nAAB0AACmAAEmAAGQAAAyAAC4C3vnC3uTC3ZdC3YjC3JZAAB0C3RFC3MBAAFoC3QDC3PbAAAuAAHuAAC6C3XDC3WBC3VbAAGyAAHuAAAKAAC4AAAyC3tbC3mFC3lZC3gBC3ffAABMAAAIC3kDC3jfAACwAAAIAAC6AAHQC3sBC3rDC3qZAAAYAAHQAAC4AAAKAAHUAAC-AADyAAA-AACGDG2dDG1fC_gbC6xlC34nAABqC52VC4bRC4CDC39FAAAuC3_BAACyC4BZAAByAAAWC4EZAAByC4GjAACgC4SBC4RhC4KFAAA2C4QJC4NLAACUC4PpAAFaAAEeAAAqAAA4C4aJC4VLAACUC4ZhC4YpAAFaAAEeAAA4AAFsC5DFC4eDAAAuC4qjC4hZAABkC4jBAABKC4pJC4mLAACUC4opAAFaAAEeAAFsC48LC47TC4uJAACUC42BC4xZAABMC41hC40PAACsAAAUAAA4C46hC45PAACsAAAOAAHyAABiC5CTC5BhC5APAACsAABEAADyAABiC5TjC5GZAABkC5OLC5JJAACUC5NBC5MDAACCAAAqAAAWC5SBC5RpAAFaAAEeAAAWC5tLC5mBC5lTC5YJAACUC5ghC5bPAACsC5fDC5eZAAAYAAAUAAAqC5kZC5jDAAAYAAAqAAA4AABiC5shC5pJAACUC5rpAAFaAAFYAADCC51BC50TC5zhC5yPAACsAABEAADyAABiAABCC6wLC6RjC56ZAABkC6IFC59DAAAwC6HRC6ATAABuC6GPC6DBAABKC6FhAAAyAAB8AAB4AADgC6QRC6LTAABuC6PPC6OhAAAyAAB8AAB4AADgC6vRC6eFC6VDAAAwC6dhC6cPC6ZJAACUC6bBAAHYAAGOAACGAAB8C6uBC6lTC6iJAACUC6kDAACuAAAqC6tPC6shC6pDAAC6C6rJAACUAAAqAAB8AAB4AAFoAAD4AAGAC9zJC60LAACUC9IVC7xFC64DAAAuC7GZC67BAABMC69RAAByC7FjC7AnAAB0C7EhC7DPAAHCAAGUAADyAACCC7aBC7JRAAA2C7PjC7MnAAEcC7OpAAFYAAEeC7ZTC7YhC7XPC7UnAABwC7WpAABYAAEeAAAUAAA4AAAgC7whC7nRC7mjC7fnAAD4C7hPAAAyC7lTC7kpAADmAAEeAAC-AACCC7vTC7uPC7rnAABwC7tpAABYAAEeAAAUAAAgAACQC79RC70ZAAByC74DC73BAACyAAAWC78jC77nAAD4AAE0AAE-C8fjC8KZC8BnAAB0C8JDC8IhC8FPAAHCC8HBAAAYAAAKAADyAAE0C8eBC8VnC8ODAAGyC8UPC8ThC8STAABwAAAgAAC4AAAUC8dhC8cPC8bpC8aTAABYAAAgAAEeAAAUAADyAAAWC89BC80DC8vTC8shC8pPC8mnAABwC8opAABYAAEeC8rZAAAYAAAUC8uZAAAYAAA4C8zhC8yZAAAYAAAgAAD0C88TC87hC86PC85nAABwAAE0AACMAAC4AAFCC9HDC9GhC9FTC9EPC9DnAABwAABCAAAKAAFAAADCAACCC9ynC9xTC9QjC9NZAAB0C9PRAABiAADgC9cFC9TDAAAwC9XhC9WPAABwAACGC9bRC9aBAAAQAACCAAEgC9sBC9lDC9gRAACuC9khC9jPAABwAACGAAEgC9rRC9qhC9pPAABwAACGAAC4AAECC9whC9vPAABwAACGAADCAAASAAGAC-vVC-OFC93DAAAuC-BBC96ZAABMC-AjC99nAAEcC9_pAAFYAADuAADcC-FRC-EZAAByAAFsC-NjC-MZC-JnAAB0C-LpAAIgAADuAAFsAACCC-uDC-VRC-SZAAByC-UBAACyAAAWC-pjC-cZC-ZnAAB0C-bpAAIgAADuC-oBC-fnAAGyC-npC-mTC-lhC-kPAABYAAAUAAA-AAIEAADuAAAWC-tBC-sZAAAYAADcAABsAAAqC_fnC-6jC-zZAAB0C-5PC-4RC-3hAAAyAAA-AADgAACGC_SRC_JFC--DAAAwC_IhC_HPC_CTAABwC_GBC_FZAABMAADcAACCAACGAAA-C_RBC_QDC_PPC_OhAAIOAAA-AACGAAAqAABsC_eTC_ZFC_YhC_XPAABwAACEAAA-C_dPC_chAABwAAA-AACEAADeAADsDDaZDBPnC_kjAAB0DAORC_nVAAByC_pTAAAiDANPC_8FC_zlC_uDAAEaC_yJC_xLAABOAAASAAAcC_7JC_2BAABMC_6DC_5LAADMAAASAACCAAAcDAMDDAFBDAAlAAIcDAEJDADLAACOAAASAAAcDALlDAKJDAJLAABOAAASAAAcAADUAADAAAB4DAuFDAflDASDAAEaDAUBAABMDAehDAdPDAYTAABwDAcJDAbLAABOAAAkAAAcAAGuAACcDAtJDAshDAlTDAkPAABwAAD6DArLDAoDAADMDAqBAABMAACCAAEOAAA8AAAcDBABDAzlDAyDAAIcAADADA_JDA-DDA9hDA8PDA5TAABwDA7LAACOAAEOAAD6AAA8AADAAAAcDBOlDBNhDBMPDBFTAABwDBLDDBKLDBJJAABOAAAcAAFAAADAAAAKAADCAADUDCpVDBSRAAByDCELDCDJDBqFDBXDAAAMDBZBAABMDBjlDBcjAAC2DBihDBhTDBgPAABoAAGuAABiAACcDBphDBojDBnPAAHCAAGuAACCAAA8DB6lDBtjAAC2DBzBDByTDBxDAACOAADAAABiDB5hDB4PDB3TAABoAABiAAAKAADCDCCDDB_jDB-pAAIgAADIDCBBAACOAADUAADAAAAcDColDCnhDCUjDCNFDCKBAABMDCMpAAIgAAEeDCTDDCQPAAHCDCSBAACCAAAKAADADCgBDCXFAABMDCfJDCeTDCdpDCcPAABYAABEAAEeAABiAAAcDCmDDClFDCkpAAFWAAEeAABCAAGwAADyAAEQDDZJDDYLDC9lDCujAAC2DC8RDC3FDCyTAAAiDC2PDC1hAAICAAB8AAB4DC7hDC6PAAICAACGAAB8AAD4DDLFDDKPDDJhDDCBAABMDDEDAADMDDIRDDHjAAAyAACCAAIsAAA8AACGDDXDDDWPDDVhDDQBAACODDUjDDTRAAAyAAA2AADUAAA8AACGAADAAAGAAAAcDG0JDFNFDEQLDDfDAADMDEPBDD2jDDjlAAFgDDtRDDmnAAEcDDshDDpPAAAyDDrVAAA2AACGAAA8DD1VDDwnAAEcDD0PDDzhAADYAAA8AAAUAADgDEARDD_hDD-lDD7PAAIeDD9VAAA2AACGAABkAAA4DEOhDENPDEGTDEFlAABoAABkDEMnDELVDEKlAABOAABkAADaAABiAAAUAAA4AAAYDE0nDElRDEajDEVBAAEcDEXTAABiDEZVAAD4AAASDEklDEdDAAEaDEjBDEgTAAAQDEiVAAA2AAASAAAYAABkDEzTDEyPDEphAABwDExjDEsBAAEcDEwDDEvlAAEaAAA8AAAYAAA4AAAUAAAgDFERDFDVDFClDE5BAAA2DFBDDE8jAAECDFAhDE_pAAFWAAEeAAA4AAAYAAEQAAGADFMTDFLPDFKhDFJpAABYAAEeAADyAAAUAAAgDGHlDGGBDFvRDFuDDFdLDFUTAAGEDFWVAAHqDFcPDFZhAAC6DFbjAACCAAA4AAB4DFjnDFgTAADKDFiVAAIsAAASDFthDFmPAAC6DFsVDFrTDFqpAAHWAAEeAAC-AACGAADyAADADGFVDGEDDFzjAACCDGDhDF-TDF9PDF4LAABoDF6nAABwDF8pAABYAAEeAAAUDGCLDGBnAABOAABiAAAgAAA4AADAAADgAAAWDGzDDGyBDGhRDGWnDGVjDGOTAABiDGQVAAD4DGUPDGThAAAyAAA8AAB4AABkDGgLDGfhDGcPDGbjAAAyAABkDGeVAAHqAACGAAA8AAEQDGxPDGwhDGpTDGmnAABwDGopAABYAADIDGvnDGuLDGtjAAGaAABkAAAgAACkAAA8AAAUAAAWAADAAAAcAADODLaLDJjJDJifDJhVDHynDHXFDG-DAAG-DHIjDHBBAAEcDHDRAAD4DHFbAABGDHHZAAIqAAAYDHKbAABGDHMlAABODHWhDHVZDHQRAACeDHUTDHTPAABwAAD6AABuAABkAAA8DHZbAABGDHjjDHcRAAD4DHeZAAIqDHiBDHhDAAGaAADAAAAWDHllAABODHxhDHwpDHvZDHqRAACeDHuPDHtTAABYAABuAAD6AABkAABWAAA8DIcTDH1bAAFkDIblDIIFDH5DAAAADH_BDH8jAAFiDH-ZAABMAAB0DIHhDIGjDIDPAABoDIFRAAEKAAGuAAGyAABADIahDILPAABoDIRRDIOjAAEKDIQZAACeAAB0DIZBDIYZDIXDDIWjAACCAAEqAADAAAAUAAAKAABAAABqDJghDI_RDIgZAACeDI-jDIxlDIqBDIlFAAA2DInDAACCDIpPAAAyAAA6DIwFDItDAAECDIvPAAAyAAA6AAAWDI9bDI4FDI1BAAA2DI3DAACwAAIcDI8DDI7BAACyAAAWAAGKAABqAAB0DJfjDJOlDJNZDJKBDJFFAABMDJHDAACCDJJPAAHCAAA6DJMPAAHCAAA6AAAiDJebDJZBDJUFDJTZAABMAAAiDJYDDJXZAAAYAAAiAAGKDJdDDJcFAACwAAGeAADKAABqAABiAABAAABUAAAeDKllDKkVDKjfDKibDKBjDJqRAACgDJyFDJtBAABKDJvDAACwDJxZAABkAAFsDJ0ZAABkDKABDJ_pDJ-PDJ9TDJ6hAABYDJ8DAACCAAAqAAAiAAAUAABWAAAWDKTRDKKDDKFBAACyDKHFAACwDKJZAACeAAAWDKMZAACeDKSBDKRpDKQnAACmAAB0AABWAAFsDKdhDKaTDKXPAACsDKZnAACmAAEqDKcnAACmAABiDKhpDKgnAACmAABAAABWAAAcAAAeAABUDLZnDLYVDLXfDLWpDLBjDKsRAAD4DK4BDKvFAAEcDKxZAAIqDK3PDK2hDK1TAABYAAAiAAA-AAAUDK6ZAAIqDLAFDK_DDK-bAACwAAAcAAFsAAAWDLVZDLERAACeDLOBDLNbDLMPDLLhDLKTAABYAABcAAA-AACEAAAcDLUhDLTPDLSTAABYAABcAACEAAA-AADcAABWAAAeAABUAABgAAAm"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model1396
