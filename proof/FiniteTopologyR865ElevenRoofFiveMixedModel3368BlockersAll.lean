module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1792, 1856, 1984, 1888, 1952, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [66, 68, 72, 132, 144, 257, 258, 260, 296, 304, 513, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[40, 272, 288, 528, 544, 1040, 1056], [66], [257], [68], [258], [260], [513], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨798, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨989, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨920, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨195, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨325, ⟨[(1,6), (3,6), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨3168, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨390, ⟨[(2,6), (3,6), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨3235, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (1,9)], [66]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5280, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨6147, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨6533, ⟨[(1,6), (3,6), (2,8), (3,8), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨6336, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨12672, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨12928, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨101376, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨104608, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨202752, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨10627, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨16792, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24606, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24797, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5414, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨196800, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨337920, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨403648, ⟨[(1,8), (2,8), (1,9), (3,9), (2,10), (3,10)], [258]⟩⟩,
  .edge ⟨98400, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨405504, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨9504, ⟨[(0,8), (3,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨9760, ⟨[(3,5), (4,5), (0,8), (4,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨98467, ⟨[(1,6), (2,6), (0,8), (2,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨107907, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196611, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393600, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨327685, ⟨[(1,6), (3,6), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨6470, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨107525, ⟨[(1,6), (3,6), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨196997, ⟨[(1,6), (3,6), (2,8), (3,8), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨170080, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨168960, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨399936, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (2,9), (2,10), (3,10)], [258]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨98597, ⟨[(1,6), (3,6), (0,8), (3,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨173440, ⟨[(2,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [260]⟩⟩,
  .edge ⟨164000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨301158, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨295013, ⟨[(1,6), (3,6), (0,8), (1,8), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨12294, ⟨[(2,6), (3,6), (2,9), (3,9)], [68]⟩⟩,
  .edge ⟨10245, ⟨[(1,6), (3,6), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨300038, ⟨[(2,6), (3,6), (0,9), (2,9), (0,10), (3,10)], [68]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨297989, ⟨[(1,6), (3,6), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨305248, ⟨[(0,8), (1,8), (1,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨304128, ⟨[(0,9), (3,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨295200, ⟨[(0,8), (3,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨298304, ⟨[(1,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨10560, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨8838, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨173062, ⟨[(2,6), (3,6), (0,9), (3,9), (0,10), (2,10)], [68]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨9382, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (3,9)], [68]⟩⟩,
  .edge ⟨25784, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (2,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨205989, ⟨[(1,6), (3,6), (0,8), (2,8), (0,9), (3,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨393222, ⟨[(2,6), (3,6), (2,10), (3,10)], [68]⟩⟩,
  .edge ⟨402592, ⟨[(0,8), (2,8), (0,9), (3,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨333830, ⟨[(2,6), (3,6), (1,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨8773, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393413, ⟨[(1,6), (3,6), (1,8), (2,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨3365, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (1,9)], [66]⟩⟩,
  .edge ⟨104742, ⟨[(2,6), (3,6), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨173253, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨331040, ⟨[(0,8), (3,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨9317, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (3,9)], [66]⟩⟩,
  .edge ⟨327878, ⟨[(2,6), (3,6), (1,8), (2,8), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨164134, ⟨[(2,6), (3,6), (0,8), (3,8), (0,10), (2,10)], [68]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨336992, ⟨[(0,8), (1,8), (0,9), (3,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨170277, ⟨[(1,6), (3,6), (0,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨859, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨181571, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (0,9), (4,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨393539, ⟨[(1,6), (2,6), (1,8), (3,8), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨25723, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (0,8), (1,8), (0,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨20864, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨402531, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (3,9), (2,10), (3,10)], [66]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨603, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨163939, ⟨[(1,6), (2,6), (0,8), (1,8), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨176416, ⟨[(0,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨664, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨18648, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨167104, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨110883, ⟨[(1,6), (2,6), (0,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨280774, ⟨[(3,5), (4,5), (2,6), (3,6), (1,8), (2,8), (1,9), (4,9)], [68]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786462, ⟨[(3,5), (4,5), (2,6), (3,6), (2,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨262790, ⟨[(3,5), (4,5), (2,6), (3,6), (2,8), (4,8)], [68]⟩⟩,
  .edge ⟨298182, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨184608, ⟨[(3,5), (4,5), (0,8), (3,8), (2,9), (4,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨103427, ⟨[(1,6), (2,6), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨295078, ⟨[(2,6), (3,6), (0,8), (2,8), (0,10), (3,10)], [68]⟩⟩,
  .edge ⟨17696, ⟨[(3,5), (4,5), (0,8), (3,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨208901, ⟨[(1,6), (3,6), (2,9), (3,9), (1,10), (2,10)], [66]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨110757, ⟨[(1,6), (3,6), (0,8), (2,8), (2,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨10816, ⟨[(3,5), (4,5), (1,8), (4,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨26651, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨403459, ⟨[(1,6), (2,6), (1,9), (3,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨103813, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨202021, ⟨[(1,6), (3,6), (0,8), (3,8), (0,9), (2,9), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨28696, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨340160, ⟨[(1,8), (2,8), (2,9), (3,9), (1,10), (3,10)], [258]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨20504, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨21120, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨103616, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨166915, ⟨[(1,6), (2,6), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨174371, ⟨[(1,6), (2,6), (0,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨12485, ⟨[(1,6), (3,6), (1,8), (2,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨282821, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (2,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨262725, ⟨[(3,5), (4,5), (1,6), (3,6), (1,8), (4,8)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨786653, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨300229, ⟨[(1,6), (3,6), (1,8), (2,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨206854, ⟨[(2,6), (3,6), (1,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨307360, ⟨[(0,8), (2,8), (2,9), (3,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨199974, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨108832, ⟨[(0,8), (3,8), (1,9), (3,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨334208, ⟨[(2,8), (3,8), (1,9), (2,9), (1,10), (3,10)], [260]⟩⟩,
  .edge ⟨300416, ⟨[(2,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [260]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨173379, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨339971, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨167238, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨328067, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨174182, ⟨[(2,6), (3,6), (0,8), (1,8), (1,9), (3,9), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨5944, ⟨[(3,5), (4,5), (2,7), (4,7), (0,8), (3,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨333091, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (2,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨10438, ⟨[(2,6), (3,6), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨167301, ⟨[(1,6), (3,6), (2,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨267814, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (4,8), (0,9), (2,9)], [68]⟩⟩,
  .edge ⟨282630, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩,
  .edge ⟨332902, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨5219, ⟨[(1,6), (2,6), (0,8), (1,8), (0,9), (2,9)], [66]⟩⟩,
  .edge ⟨12611, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨176229, ⟨[(1,6), (3,6), (0,8), (1,8), (2,9), (3,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨279718, ⟨[(3,5), (4,5), (2,6), (3,6), (0,8), (2,8), (0,9), (4,9)], [68]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨330918, ⟨[(2,6), (3,6), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [68]⟩⟩,
  .edge ⟨337059, ⟨[(1,6), (2,6), (0,8), (2,8), (0,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨199840, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨196934, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨12867, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (4,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨307299, ⟨[(1,6), (2,6), (0,8), (1,8), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨393856, ⟨[(3,5), (4,5), (2,8), (4,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨107840, ⟨[(1,8), (3,8), (0,9), (3,9), (0,10), (1,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨209216, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨396453, ⟨[(1,6), (3,6), (0,8), (2,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨396579, ⟨[(1,6), (2,6), (0,8), (3,8), (0,9), (1,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨207232, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨280581, ⟨[(3,5), (4,5), (1,6), (3,6), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨268829, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨432677, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨792605, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨399365, ⟨[(1,6), (3,6), (1,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨301221, ⟨[(1,6), (3,6), (0,8), (2,8), (1,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨17952, ⟨[(0,8), (4,8), (0,9), (4,9)], [257]⟩⟩,
  .edge ⟨5688, ⟨[(2,7), (4,7), (0,8), (4,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨201824, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨791677, ⟨[(3,5), (4,5), (1,6), (3,6), (2,7), (4,7), (0,8), (1,8), (0,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398437, ⟨[(1,6), (3,6), (0,8), (1,8), (0,9), (2,9), (2,10), (3,10)], [66]⟩⟩,
  .edge ⟨18819, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨298371, ⟨[(1,6), (2,6), (2,8), (3,8), (0,9), (1,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨305315, ⟨[(1,6), (2,6), (0,8), (2,8), (1,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨108163, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (4,8), (0,9), (3,9), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨398624, ⟨[(0,8), (3,8), (0,9), (2,9), (2,10), (3,10)], [257]⟩⟩,
  .edge ⟨107045, ⟨[(3,5), (4,5), (1,6), (3,6), (0,8), (4,8), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨20803, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨300355, ⟨[(1,6), (2,6), (1,8), (3,8), (0,9), (2,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨20742, ⟨[(3,5), (4,5), (2,6), (3,6), (2,9), (4,9)], [68]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨103750, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨108710, ⟨[(2,6), (3,6), (0,8), (2,8), (1,9), (3,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨205926, ⟨[(2,6), (3,6), (0,8), (1,8), (0,9), (3,9), (1,10), (2,10)], [68]⟩⟩,
  .edge ⟨107718, ⟨[(2,6), (3,6), (1,8), (2,8), (0,9), (3,9), (0,10), (1,10)], [68]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AlaPAO1ZAFUbAAFRAAAYACPlAA2FAAJDAABaAAdBAAMNAADaAAOXAABcAAWLAARVAAAQAATfAADmAAVhAABCAAAcAAcVAAZfAABkAAbhAABCAAAyAAAKAAfjAAA0AAhTAAAaAA1hAAkNAADOAAsLAAnfAADmAApVAAAQAArXAAAuAADWAAwVAAvfAABkAACiAA0dAAzXAAAuAAAKAAC8AAA-ABaNAA5XAAAWABBLAA8VAAAQAA-fAADmABAhAADOAAAcABDTAAAaABPVABGhAADOABIfAABkABOBABLDAAAGABNjAAA0AACOAABQABRhAADOABZdABYBABVDAAAGABXjAAA0AADoAACCAAC8AByLABdVAAAQABfjAAA0ABxBABoDABjXAAASABlfAADmABnhAADyAAAcABqTAAAaABsfAADmABwXABvhAAAuAAEWAAD0AAAIAB0jAAA0ACOBACBDAB4hAADyAB6TAAAaAB-VAB9fAABkAAAyACAXAAASAAAKACFVACEfAABkAACOACNXACITAAAaACMdACLhAAAuAAEWAAC8AAAKAAAIADtNAC6LACTVAAAQACVXAAAWACjBACYFAADaACaDAAAGACcTAAAaACijACffAABUAChhAAAsAAAcAAB4AC1FACmTAAAaACufACphAAAyACrDAABaACtjAABUAAA-ACwDAABaAC0hACzjAAAsAADWAAAcAC5fAC4hAAAyAABCAABgADUFAC9BAADaAC_XAAAWADJVADIfADDDAABaADFhAADUADHjAABMAAA-AABmADLTAAAaADTdADODAABaADShADRjAAAsAAEkAACIAAC8ADWXAAAWADmBADZDAAAGADljADcTAAAaADgVADffAABMAABmADkdADjhAAAsAACIAAC8AAB4ADsVADrfADqhAADUAABCAABmAACCAEbFAEELADxVAAAQADzDAABaAEDhAD6BAD3fAADAAD5XAABcAABoAECjAD9TAAAaAD_XAAAgAEBfAABUAABoAACYAABwAEGDAABaAEahAEPBAEMVAELfAABGAABmAEOXAABcAAAKAEZjAESTAAAaAEWVAEVfAABMAABmAEYXAAAgAAAKAACYAABwAFTBAEwLAEfVAAAQAEvhAEmDAEjXAAASAElfAAA6AABoAEujAEpTAAAaAErXAAAgAEtfAABUAABoAAB4AABwAFShAE5DAE2VAE1fAAC4AABmAE4XAAASAAAKAFRfAE8TAAAaAFAVAE_jAABMAAB4AFQdAFJHAFEJAADMAFIXAFHjAAAgAAB4AAAKAFPJAFOXAFNjAAAgAAB4AAAKAAAAAAC8AABmAABwAAAIAJqXAHPVAFYLAAAQAFaNAAAWAGYRAFvBAFeFAAAUAFgDAAASAFmlAFjfAADuAFlhAADsAAAyAFodAACcAFujAFrfAABMAFthAAAgAAAyAAB4AGBlAFyjAABAAF-DAF1FAAAMAF9TAF4dAACcAF6fAADuAF8hAADsAAAyAAB-AGAfAADuAACiAGRFAGEdAACcAGGDAAAMAGMfAGJhAAAcAGLjAABMAAA-AGQhAGPjAAAgAACiAAAyAGXTAGWfAGVhAAAcAABCAABYAAB-AGyfAGlBAGcDAAASAGehAAAcAGklAGhFAABgAGjjAABMAAEWAABwAGxFAGulAGpDAABeAGrjAABMAGthAAAcAAA-AGwhAAAcAABwAAAIAHOlAHDFAG4DAG3hAAB8AAAyAG8BAG7hAABCAAAyAHCjAG_TAAEcAHBhAAAgAAAyAACiAHNBAHGDAAASAHMjAHJTAAEcAHLhAAAgAAAyAACOAAAIAABmAIvRAH2FAHblAHUDAAAMAHWBAAAUAHYjAABAAHahAADsAAA-AHdDAAAMAHfNAAAWAHrLAHqfAHjjAABUAHlBAAAUAHndAACcAHphAAAeAAA-AABkAH1TAHudAACcAHwBAAAUAH0hAHzjAAAgAACeAACQAAA4AIQlAH5jAABAAH7NAAAWAIJBAH-DAAASAIAdAACcAIELAIDfAABmAABuAIITAIHhAADsAAFUAAA4AIPLAIMfAABmAIOhAADsAABGAACKAISNAAAWAIkBAIVDAAASAIXdAACcAIdLAIcfAIbjAABUAAB4AABkAIjTAIihAIhjAAAgAAB4AACQAAA4AIuLAItTAIsfAIpdAACcAIrhAAAeAABCAABkAAB-AACKAJpLAIyNAAAWAJMfAI_BAI2hAAAeAI-lAI5FAAEyAI7jAABUAI9DAAASAAEWAABwAJLFAJIlAJDDAAC6AJFjAABUAJHhAAAeAAA-AJKhAAAeAABwAAAIAJolAJdFAJSDAJRhAAB8AAEeAJWBAJVhAABCAAEeAJcjAJZTAAEcAJbhAAAgAAEeAADwAJnBAJgDAAASAJmjAJjTAAEcAJlhAAAgAAEeAABuAAAIAABkAAA2AMIVALTRAKilAKLFAJwDAAAMAJyjAABAAKABAJ1NAAAIAJ3LAAAQAJ_TAJ6dAACcAJ8fAADuAJ-hAABCAAAyAADCAKCdAACcAKELAAAQAKINAKHhAABwAAA-AKKfAADuAACiAKNLAAAQAKPjAABAAKhBAKWNAKTDAAAGAKVhAABwAADkAKYfAADuAKgDAKfTAKcdAACcAKehAAD2AAAyAADCAAD4AABcAK8FAKlLAAAQAKvNAKoDAAAMAKuhAKrBAAAIAKtjAAAsAADGAAAuAKxdAACcAK7fAK6hAK1BAADIAK3DAAAMAK5jAABMAADGAAAuAABiALSBAK_LAAAQALHNALCDAAAGALGhALFjAAAsAAB4AAAuALRfALKdAACcALQhALNDAAC4ALPjAABMAAB4AAAuAABiAABcAMHNALWLAAAQALqfALZhAADUALplALiFALdBAADiALfDAABeALhjAABMAAA-ALkjAABMALoDALnBAAAGAABcAADkAAAuAMGlAL7FALyBALvDAAAGALxhAABCAADqAL2DAL1hAACMAADqAL6jAL5hAAAsAADqAADYAMFBAL-DAAAGAMEjAMBTAAEcAMDhAAAsAADqAACOAABcAABmAABqAN6RANHlAMoFAMNDAAAMAMVNAMQBAAAIAMSjAABAAMUhAABwAAA-AMnTAMYjAABAAMadAACcAMiBAMhLAMefAABmAMghAABCAAAcAAAKAMmfAMlLAABmAAAKAADWAADCAMqjAABAANGBAM5DAMuNAAAGAM4LAM3TAMydAACcAM0fAABmAM2hAAD2AAAcAADCAAAKAM7dAACcAM_LAM-fAABmAABuANFNANETANDhAABwAADkAAA4AAAKAABcANhFANSNANLDAAAMANRhANOBAAAIANQjAAAsAADGAAAuANgLANffANWdAACcANYDAAAMANehANbBAABQANdjAABUAADGAAAuAABkAAAKAN5BANsNANlDAAAGANrjANodAACcANqhAAAsAAAuAAB4AN4LAN3fANwdAACcAN2hANzDAAA6AN1jAABUAAB4AAAuAABkAAAKAABcAO0LAOzNAOWfAOLBAOADAAAGAOIlAODFAABYAOFjAABUAOHhAAAyAADkAOKhAAAyAAAuAONhAAAyAOVlAOUFAORDAAC6AOTjAABUAAA-AABcAAAuAOylAOnFAOeBAObDAAAGAOdhAABCAAAcAOiDAOhhAACMAAAcAOmjAOlhAAAsAAAcAADWAOxBAOqDAAAGAOwjAOtTAAEcAOvhAAAsAAAcAABuAABcAABkAABqAAA2AZjDATMjAQLFAO6lAAB4AO8RAAAMAPmbAPTNAPKLAPBVAAByAPDBAAAGAPFXAAD-APHfAABUAPJhAAAsAAAcAPMXAAD-APQVAPPfAABuAABmAPShAAAsAACIAPdLAPWVAAByAPchAPZfAABUAPbXAADkAABoAABwAPlhAPiVAPhfAABuAABmAPkXAADkAAAKAABwAP6LAPxNAPqfAABUAPwVAPtXAAAKAPvhAAAsAAAuAABkAP5XAP4hAP1VAAEUAP3fAABUAABkAABwAABqAQKVAQDNAP-hAAAsAQCXAQBfAACqAABmAAAuAQJXAQIfAQHhAAAcAABwAABmAABqAAA2ARlBAQONAAAGAQ8RAQjXAQSbAAAiAQUlAABAAQcVAQXLAAAOAQZfAADWAQbhAAA-AAAyAQgLAQffAABUAABkAQihAAA-AACQAQllAABAAQxLAQubAQpVAAA2AQrfAABUAQthAAA-AAAcAQwhAAA-AAAuAQ7VAQ4bAQ1fAABSAQ3hAAA-AAAyAQ6hAAA-AAAuAAAKARQLAQ_hAAA-ARPlARIbARDVAAB6ARFXAADGARHfAABUAAAcAROXARLVAAAOARNfAABUAAEeAABqAABwARcVARThAAA-ARblARafARXbAABkARZXAADWAABqAAAyAABwARkbARfhAAA-ARjlARiXAADGAAAKAABwAAA2ASVlARoRAABAASAbAR1LAR0NARtVAAB6ARvXAAAwARxfAABUARzhAAAsAAAcAAAIAR_NAR4XAAAwAR-VAR7fAABkAR9hAAAsAABQAACCAAAIASUNASLLASKXASFVAAAKASHfAABUASJhAAAsAABGAABcASTVASOhAAAsASSfASRXAACqAABcAABQAAA2AAAIASdNASaXASZhAAAsAABCASchAAAsAABCAS1LASqbASpRASiVAAA2ASmXASlhAAEmAABCASofAABUAABgAAAIAS0XASzTASyhASvVAAEUASxfAABUAABkAABCAAB-AABcATDbATCRATBfAS6VAABSATATAS_XAS-hAAEmAABCAAAKAADeAABYAAAIATLVATKXATJfATIhAAAcAABCAABYAABcAACKAVSFAUjbAT2XATRNAAD-ATfLATUVAAByATWBAABcATefATZlAAC6ATbRAAAMATdhAAFSAABwAABMAThRAAAMATvlAToVATlfAABkATnhAAAuAAAyATqTAABsATudATthAAAuAAE4AAC8AT1VAT0fATzhAAAcAABwAABmAAFGAUMVAT5LAAByAUFNAT8BAAAGAUEhAT_RAAAMAUBlAACMAUDfAAFWAABmAAAgAULfAUITAABsAUKlAABkAABOAABKAUaNAUPTAABsAUZhAUSRAAAMAUWLAUVfAAAyAABMAUYlAACMAAFGAAAgAUiLAUhfAUelAAC6AUgTAABsAABOAABMAAAKAVRlAUmRAAAMAU8LAUzNAUqBAAAGAUwVAUtXAAAKAUvhAACMAAAgAUyfAAC6AABMAU7XAU4VAU3hAAEQAAEgAU6fAAC6AABMAABqAVINAVHVAVABAAAGAVGfAVDXAAC0AVFhAACMAAAgAACkAAA2AVQVAVPXAVOfAVNhAAAcAAEgAACkAABqAAA2AAA0AW6BAVVNAAAGAWXXAVuRAVjVAVaLAAAOAVcbAAAiAVilAVffAAFAAVhhAAD2AAAyAAA0AVlbAAAiAVtlAVqLAVpfAABmAABMAVshAAD2AAE4AAA0AV-LAVxVAAAOAV5bAV4fAV1hAAA6AV3lAAFCAABwAABMAV9fAV8hAAA6AAEgAABMAWOVAWHfAWChAAAcAWGbAWFlAABkAABwAAEgAWNbAWMhAWLlAAAuAABmAAAyAACkAWWbAWVdAWUhAWTlAAAuAAFGAAE4AAC8AAA2AW5hAWqLAWlbAWiVAWdRAAA2AWfTAAA4AWhlAAESAABOAWkfAAA6AABMAWplAWoRAAD2AABqAAA0AW4VAWzbAWyfAWvlAABkAWxTAAFEAABOAABKAW3RAW2lAAD2AAA0AABqAAAKAAAgAY0bAYPXAXeNAXNVAXALAAAKAXCRAABqAXIfAXFhAAAcAXHlAABkAABCAXMhAXLlAAAuAABmAABQAXPRAABqAXXLAXWfAXThAAAyAXVlAABiAABCAABMAXddAXchAXblAAAuAAFGAADKAAC8AXylAXpVAXoRAXjLAAA2AXlfAABkAXnhAAAuAAAyAAAIAXxRAXwfAXtLAABmAXvhAAAuAAE4AABMAAAIAYGLAYFRAX2VAAA2AYETAX_HAX6JAAAEAX-fAX9hAADqAABCAABMAYDfAYChAADqAABCAABMAADeAAAIAYORAYNVAYMfAYLhAAAcAABCAABYAAE8AAAIAYzlAYiVAYZLAYURAAA2AYYNAYXhAACQAAAgAAAIAYbfAABkAYhRAYgNAYfhAABwAAAgAABKAACSAYsLAYrfAYmRAABmAYqNAYphAAAyAAAgAAAIAABMAYyRAYxNAYwhAABwAAAgAAAKAACCAAEwAZiXAZNVAZCNAZBhAY6LAAAKAY8fAAAcAZARAY_lAABwAAA0AACkAAC-AZMhAZLRAZKlAZHLAACIAZJfAAAcAAEMAAA0AAAIAAC-AZZLAZYhAZXfAZSNAAAyAZWlAZVRAABmAAAIAAA0AABMAAC-AZhNAZgRAZfhAZelAABwAAA0AAC-AAA2AACKAABcAgrjAbslAZnRAABAAaRNAZ-FAZrBAACAAZ9XAZubAAAwAZ2LAZxVAAAKAZzfAABUAZ1hAAAsAAC4AZ8VAZ5fAACqAZ7hAAAsAACsAAA2AAASAaQbAaBXAAAwAaJLAaEVAAB6AaGfAABUAaIhAAAsAAAcAaPVAaMfAABkAaOhAAAsAACEAAAqAABaAbVbAawVAaVLAAB6AalBAaeFAaZXAABcAabfAABkAadhAABCAAAyAakXAahfAABkAajhAAAuAAAyAABEAavFAaoTAAEcAauXAarfAABkAathAAAuAAAyAAASAAAIAbOLAbDBAa6FAa1XAABcAa3fAABUAa5hAABCAAAcAbCXAa9TAAEcAa_fAABUAbBhAAAuAAFQAABEAbNFAbGTAAEcAbMXAbJfAABUAbLhAAAuAAC4AAASAAAIAbUBAbTFAbSXAABcAAAKAAAqAAEIAbrBAbqFAbpXAbgVAbbLAAEiAbdfAABgAbfhAABCAAAyAboLAbjdAAEoAblfAABUAbnhAABCAAEeAAA2AABqAABaAAEKAfEFAdrBAcYRAcFbAbyNAAAIAb8LAb1VAAA2Ab3hAABIAb5XAABcAb7fAABUAAAcAb-XAABcAcEVAcBfAABSAcDhAABIAAAyAAAKAcHhAABIAcRVAcQXAcLLAACCAcNNAAAIAcPfAAEAAAAyAAAuAcTNAAAIAcXLAcWfAABUAABkAACQAdGbAcvLAcmNAcdVAACKAcfTAAB-AchfAABUAcjXAABcAclhAAAsAAAcAcuhAcpVAAB2AcrfAABUActXAABcAABoAABwAc9NAc0VAczfAACGAABmAc2TAAB-Ac8dAc5XAABcAc7hAAAsAACIAAC8AdDVAdCfAdBhAABGAABwAABmAdFXAABcAAAKAdaLAdRNAdKfAABUAdQVAdNXAAAKAdPhAAAsAAAuAABkAdZXAdUfAABUAdYVAdXhAAEUAABwAABkAABqAdqVAdjNAdifAdfXAACqAdhhAAAsAAAuAABmAdpXAdofAdnhAAAcAABwAABmAABqAAA2AeBNAduhAAAsAeAXAd_bAd4VAdzLAAAKAd1RAABqAd3fAACqAABmAd6RAABqAd-LAd9fAABUAAC4AAD8AADyAAASAerbAeWRAeNLAeGVAAA2AeMXAeJfAABUAeLhAAEmAAC4AAASAeVVAeUXAeRfAABSAeThAAEmAAAyAAASAAEIAeiLAefVAeaTAAA4AeeXAedhAAEUAABwAAASAehfAABUAAFMAeqVAepfAeoXAenhAAAcAABwAAASAABmAAEIAfDRAe6LAe5TAe2VAexdAAC8Ae1XAe0hAAEUAADyAAASAe4fAABUAABkAAEYAfCVAfBXAfAfAe_hAAAcAADyAAEaAAASAAEIAAEKAgSBAf_VAf-bAfZRAfKLAAA2AfSXAfNNAABqAfPfAABSAfRhAAEmAAAyAfUfAABSAfYNAfXhAAAsAAB8AABWAfrLAfqdAfjNAfeXAAAKAfgTAAA4AfihAAAsAAB8AflTAAA4AfpXAfohAAEUAABwAABEAAEEAf1NAf0dAfxXAfwfAACqAABmAfzhAAAsAAB8AAEEAf9XAf8dAf7fAf6hAAAcAABwAABmAAEEAABEAABaAgDLAgCfAABUAABeAgRRAgQbAgLNAgIXAABqAgKhAAAsAAB8AgPXAgOhAAEmAAEGAAAKAABaAAAqAgYNAgXXAgWhAAAsAABCAAASAgqbAgpRAgiLAgdVAAA2AghXAggfAABUAABeAAASAgoVAgnXAgmfAABSAABYAAASAAEIAAAIAABaAkJFAiUBAhhbAgwXAABcAhINAg9VAg0LAACKAg8hAg3RAAAIAg5lAABCAg7fAABGAABmAAAgAhHhAhARAAAIAhELAhDfAAAyAABMAhGlAABCAAFGAAAgAhWVAhRLAhQhAhNTAAA4AhPlAABCAABOAAAgAhVfAhUhAABGAAAgAABKAhgLAhfhAhefAhblAABCAhdTAAFIAABOAABMAAAgAAAKAiTlAh4NAhlRAAAIAhvLAhofAABYAhuVAhrXAAAKAhthAABCAAAgAABMAh3VAh2fAhzXAABgAh1hAABCAAAgAACkAAA2AiQXAiDVAh8hAABCAiCRAh_LAACCAiBfAABgAAAyAAEgAiLLAiKfAiHRAABmAiJhAABCAAEgAABMAiPRAiOhAABCAAE4AAA2AiShAABCAAAgAAA0AjONAjNXAi0bAinVAiaLAAAKAicRAABqAigfAifhAAAcAAA-AimdAilhAiklAAAuAABmAAA-AAC2AizhAiqRAABqAiuLAitfAAAyAABMAiydAixlAAAuAAFGAAC8AAA-AjAVAi_hAi4LAAAKAi6fAAAcAi-RAi9lAABwAAA0AACkAAA-AjGLAjFfAjEhAAAyAAA-AABMAjMRAjLhAjKlAABwAAA0AAA-AAA2AAASAj0bAjjVAjcLAjTRAAA2AjVTAAA4AjblAjaXAjZhAAAuAAA-AAASAACYAjifAjhXAjghAAAcAAA-AAASAACiAjzLAjyfAjrRAjqXAjphAADqAAA-AAASAjxhAjwXAjvlAAAuAACYAAASAAA-AABMAAEIAkIRAkHXAkALAj_lAj8VAj7hAACIAAA-Aj-fAABmAABMAAA0AkGVAkFfAkEhAAAcAAA-AACiAAEIAAASAAEKAlZlAlYbAkxRAkeVAkPLAAA2AkXXAkSNAABqAkUfAABkAkWhAAAuAAAyAkdhAkaNAABwAkcfAABkAABKAAAgAkoXAkhNAABqAkjhAAAuAknLAkmfAABmAABMAAE4AkwfAkrLAABmAkvNAkuhAABwAAAgAAAKAABMAlFVAk8XAk5NAk2LAAAKAk4fAABkAACOAk7hAAAuAAEWAlENAlBLAlAhAACQAAAgAlDfAABkAACOAABEAlXLAlQNAlLXAlKfAABiAABMAlPfAlOhAAAyAAAgAABMAlWBAlVXAlUhAAAuAAEWAABEAAAIAAAqAABaAAB4A8AZAxTDAqMjAmvFAlglAAB4AlibAABaAmKRAl3VAlmLAAAqAluNAlpBAAAIAlrXAABEAlthAAEWAAAuAl0XAlxfAABMAlzhAAAgAAAyAl2fAABMAABiAmBXAl6NAABEAl-LAl9fAACOAABkAmAhAAAgAACQAmFNAmEhAAEWAAAuAmJLAmIfAACOAABkAAAKAmeVAmVXAmOfAABMAmULAmRNAAAKAmThAAAgAABwAABmAmdNAmchAmZLAAE4AmbfAABMAABmAAAuAABqAmuLAmnXAmihAAAgAmmNAmlfAABKAABkAABwAmtNAmsfAmrhAAAyAAAuAABkAABqAAA2AolBAnsNAnHbAm0RAAEKAm2XAAASAm-LAm5VAAEIAm7fAACiAm9hAAA-AAAcAnAlAAA0AnEVAnDfAABMAABmAnGhAAA-AACIAnZVAnKLAAEIAnMfAABMAnURAnPhAAA-AnRXAAASAnTlAACYAAAuAnWXAAASAnYhAAA-AADqAnhLAncfAACiAneXAAASAnghAAA-AAAcAnrRAnqTAnllAACYAnnXAAASAnphAAA-AAAuAAA4AAA2AnuXAAASAoIbAn9VAn4LAnzRAAA2An1hAAA-An3lAAA0AABwAn6fAABMAn8hAAA-AAAyAn_hAAA-AoHLAoGfAoDRAACkAoFlAAA0AABwAAAcAAAKAoWVAoLhAAA-AoVRAoSLAoPdAAC8AoRlAAFGAAAuAoUfAABMAAAyAABqAokLAojRAogfAobdAAC2AodhAAA-AoflAABmAAAuAoihAAA-AAAcAABqAAAKApZbAoolAAA0ApENAotXAoshAAAgAABCAo7VAo0LAoxRAAA2AozhAAE4AABCAo2fAABMAo6RAo5hAAEgAABCAABmApDhAo-RAAEgApCLApBfAAAyAABgAACCAABCApYRApPLApIVAAA2ApKfAACkApOXApNhAAAgAABCAABgApXfApSVAABMApWXApVhAAAgAABCAAAKAABYAAAIAqLXAp0NApnVApeLAAAKApghAAAgApifAABMApmlAplTAABOAAFIAABCAptLApqfAABKApshAAAgAABGApvhAAAgApzTApylAABOAABCAAA4AqAVAp3hAAAgAp_RAp8LAp7lAAFGAABCAp-fAABMAAAyAAAIAqKLAqDhAAAgAqJRAqIlAqHfAABmAABGAABCAAAIAACKAABcAvMlAr1FAqoBAqjNAqSbAABaAqURAAAIAqcLAqXVAAEIAqZXAAASAqbfAABYAABSAqiVAqfXAAASAqhfAABeAABUAAA2AqlXAAASAqnhAABCAAAsAq8VAq5LAqsRAAAqAqubAABaAq0NAqxXAAAKAqzhAAEGAAEmAq4XAq3hAAB8AAAsAABqAq7fAABeAABUAq-bAABaArkRArTLArKNArDXAABEArFdAAEEArHfAABmArJhAABwAAAcArMdAAEEArQXArPhAAB8AAAsArSfAABmAACqArVdAAEEArdNArcTArZXAABEArbhAABwAAEUAAA4ArjXAriTArhhAAB8AAAsAAA4AAAKAr0LArtXArsfArpNAABWArrhAAB8AAAsAABSArzNAryfArxhAAAyAAEmAABSAABqAAA2AtPBAs6NAsRbAr6RAAEKAsELAr9VAAEIAr_XAAASAsBfAAEaAsDhAADyAAAcAsGTAAEYAsKVAsJfAABkAABUAsQdAsNXAAASAsPhAADyAAEUAAC8AsnRAscLAsVVAAEIAsXfAABmAsZXAAASAsbhAABwAAAcAsgVAsffAAFMAABUAsmTAsjXAAASAslhAABwAAEUAAA4AsxLAsqVAAEIAssXAAASAswfAsvhAAAyAAEmAABSAs5VAs0XAAASAs4fAs3hAAC4AAEmAABUAAA2AtOhAs9XAAASAs_bAADyAtHVAtGRAtDLAAD8AtFfAAC4AABUAABqAtNLAtMRAtLfAABmAACqAABqAAAKAAAsAujRAt2bAtjLAtUVAAA2AtcNAtXXAABqAtZfAABmAtbhAABwAAAcAtefAABmAtiXAthhAAAuAAAsAACqAttNAtmXAABqAtsfAtpVAABkAtrhAABwAAEUAABUAt1fAtwVAABkAt0XAtzhAAAuAAAsAAAKAABUAuOLAuBNAt8VAt7XAAAKAABcAt-fAABmAuAhAABwAABGAuLVAuKTAuFdAAC8AuJXAuIhAACIAAAsAABcAAB-AuNfAABmAACGAuYNAuRhAABwAuXVAuWfAuVXAABoAABcAABUAAB2AuiVAuhTAugfAufXAuehAAAcAAAsAABcAABUAAB-AACKAu3bAu2hAutVAusNAupLAACQAurfAABkAABUAAAIAuvXAAAuAu1LAu0NAuzfAAAyAAEAAAAIAACCAABIAvLNAvCLAvBXAu8VAAAKAvAfAu_hAAAyAABIAABSAABcAvKVAvJhAvIXAvHfAAAcAABUAABcAABIAAA2AAAIAxSRAwpNAvmbAvRBAAEKAvTFAABaAvVXAABqAvfVAvYLAAA2AvedAvdfAvchAAEeAABCAABUAAEoAvlLAvkfAvjhAAAyAABCAABgAAEiAwMVAvvLAvqBAAEIAvsFAAAqAvuXAAAKAABcAv7BAvyFAAAIAv6TAv1XAAASAv5fAv4hAAC4AAAuAABUAAEcAwFFAv-XAABEAwETAwDfAwChAAFQAAAuAABUAAEcAwLXAwKfAwJhAAAcAABCAABUAABcAwoLAwZBAwQFAAAIAwYTAwTXAAASAwXfAwWhAAAyAAAuAABkAAEcAwhFAwcXAABEAwgfAwfhAAAyAAAuAABkAwnXAwmfAwlhAAAyAABCAABkAABcAAB6Aw9FAwsbAABaAw8XAw1LAwwVAAAqAw0fAwzhAACEAAAsAABkAw7VAw6fAw5hAAAcAAAsAABUAAB6AAAwAxRBAxAXAAASAxQbAxJLAxEVAAA2AxIfAxHhAACsAAAsAACqAxPVAxOfAxNhAAC4AAAsAABUAAAKAAAwAACAAABAA3rjA1mFAz_BAyGbAxZXAABcAxvVAxkLAxdNAACKAxfRAAA2AxhhAAC-AxjlAAA0AABwAxmhAAC-AxofAABMAxuNAxrlAAA0AxtRAAAIAABmAAAyAx7NAxyhAAC-Ax0RAAAIAx2lAAA0Ax6LAx5fAAEMAAAcAACIAx9hAAC-AyFLAyEfAyBRAACkAyDlAAA0AABwAAAcAAAKAysXAyJlAAEwAybVAySLAyNRAACCAyPNAAAKAyRhAAAgAABwAyUfAABMAyaRAyXNAAAIAyZhAAAgAAAyAABmAylLAykfAyfRAACSAyhNAABKAyjhAAAgAABwAABkAyrRAyoNAAAIAyqhAAAgAACQAAA2AzeNAzLlAy4LAyxRAAAIAyzVAAE8Ay1fAABYAy3hAABCAAAcAy6RAAAIAzKVAy9TAADeAzDHAzAfAABMAzChAABCAADqAzJJAzGfAABMAzIhAABCAADqAAAEAAA2AzVVAzORAAAIAzQfAABMAzULAzThAAE4AAAuAABmAzXRAAAIAzdLAzcfAzbhAAAyAAAuAABkAAA2AzwVAzvRAzoLAzjdAAC8AzlhAADKAznlAAFGAAAuAzqfAABMAzuhAztlAABCAABiAAAyAABqAz-LAz9RAz4fAz1hAABQAz3lAABmAAAuAz8hAz7lAABCAABkAAAcAABqAAAKA1lNA0kXA0DhAAAgA0TLA0GVAAAKA0MbA0JRAABqA0LlAAA0AAD2A0OfAABKA0SlA0RTAABOAAFEAABkA0ZbA0WlAAA0A0YRAABqAAD2A0dVA0cfAABMAAA6A0jRA0iTA0hlAABOAAESAAA4AAA2A1ORA0_LA0wVA0pbAAA2A0rdAAC8A0thAAE4A0vlAAFGAAAuA04fA0zbAACkA01hAAAyA03lAABmAAAuA0-hA07bAAEgA09lAABwAABkAAAcA1NVA1GbA1DfAABMA1FhAAEgAAA6A1IfAABMA1MhA1LlAABwAAFCAAA6AAAOA1aVA1ZbA1SlAAA0A1WLA1VhAAE4AAD2A1YfAABMAABmAAAiA1kLA1jbA1elAAA0A1ifA1hhAAAyAAD2AAFAAAAiAAAOAAAGA2WbA1plAAA0A2VRA2ALA11NA1uVAAA2A1wXAABqA1yfAACkA10hAAEgAAAcA13VAAA2A1_BA16fAACkA1-XA19hAAAgAACMAAC0AAAGA2KNA2DXAABqA2HVA2GfAABMAAC6A2JhAAEgAAEQA2UBA2PVA2OfAABMAAC6A2TXA2ShAAAgAACMAAAKAAAGAAAMA3EXA2vVA2iNA2bLAAAKA2dfAABMA2hlA2gTAABOAABsAAC6A2uTA2lhAAAgA2tRA2qLA2plAAFGAACMA2sfAABMAAAyAAAMAABsA3DLA24NA2zfAABKA23TA22lAABOAABkAABsA3CBA27hAAAgA3BRA3AlA2_fAABmAAFWAACMAAAMAAAGAAByA3qNA3dLA3cRA3PlA3KVAAFGA3MfAABmA3OhAABwAAAcA3XVA3WTA3TdAAC8A3VhAAE4AAAuAABsA3bfA3ahAAAyAAAuAABkAAAMA3pVA3oBA3hfAABMA3nlA3mRA3lhAABwAAFSAAAMAAC6AABcAAByAAD-A6tFA5UBA4llA4eNA4HLA36bA3zVAACKA31XAABcA33fAABYA35hAABCAAAcA38RAAAIA3-fAABYA4GVA4BTAADeA4DXAAAKA4FhAABCAAEmAABSA4TbA4KXAABcA4MTAAB-A4OhAABCA4SVA4RfAABkAABUAAEUA4VRAAAIA4dVA4aXA4ZfAABgAABUA4chAABCAAEmAAA2A4iXA4hhAABCAAAsA4khAABCAAAsA5TRA48bA4pNAAAIA4zLA4sVAAA2A4yhA4vfAABQA4xXAABcAACqAAAsA41XAABcA47VA46fA45hAABGAAAsAABUAAAKA5ILA4_NAAAIA5HXA5CVAACCA5GfA5FhAABQAAAsAABkAAAwA5KNAAAIA5SVA5RXA5QfA5PhAAAcAAAsAABUAAAwAAB6AABAA6sNA5_RA5sLA5hVA5abAAA2A5ghA5dlAABwA5fXAAAKAADGAAA-A5rhA5klAABwA5mfAAAyA5qbA5pXAABqAADWAABkAAA-A5-hA5vlAABwA53bA5yXAABqA52VA51fAAEeAABUAAAOA59VA58XA57fAAAcAABUAADGAAB6AAA-A6ZXA6YlA6NLA6EVAAAKA6IbA6HhAAAuAAA-A6MfA6LhAAAyAAA-AABSA6RbA6QhAAAuAAA-A6XVA6WfA6VhAAAcAAA-AABUAAA2AABAA6rbA6qlA6jVA6gLA6fhAACQAAA-A6ifAABkAABUA6pLA6ofA6nhAAAyAAA-AADWAAAOAABAAAAiAAAGA7_lA7-RA7VbA7CLA6zVAAA2A67NA62XAABqA64fAABmA66hAABwAAAcA7BhA6-XAAAuA7AfAABmAACqAAAsA7MNA7FXAABqA7HhAABwA7LVA7KfAABkAABUAAEUA7UfA7PVAABkA7TXA7ShAAAuAAAsAAAKAABUA7pNA7gLA7ZhAABwA7dVA7cXAAAKAADkA7ffAABmAABuA7oVA7jhAABwA7nfA7mXAABoAADkAABUAAByA7zLA7yXA7vVA7uhAACIAAAsA7xfAABmAABuAAD-A79VA78BA77XA76fA75hAAAcAAAsAABUAAD-AAAGAAByAAAMAAB4BFibBBNXA-wVA8_RA8GLAAA2A8INAABqA8mfA8LlAABkA8XFA8OBAABcA8WDA8RjAABuA8VTA8UhAAAcAAAsAAEcAAAGA8hBA8eDA8bjAADWA8dhAAAcAAAsA8ghAAAcAACMA8lDA8khAAAcAABCAAAGA8yBA8xhA8qlAAAuA8sFAABcA8wDA8vjAAA-AABUAAC6AAAyA8-DA83lA82hAAAuAAAyA89FA88jA87hAADkAAAyAABUAABYAAAGA9zlA9aFA9DBAABcA9RNA9GLAAAKA9IfAABkA9QdA9LhAAAuA9PDA9OjAAB4AABUAAA6AACcA9ZDA9UjAAB4A9YdA9XhAAAuAAAsAACcAAAGA9qNA9dLAAAKA9ffAABkA9pdA9oDA9jhAAAuA9nBA9mjAADGAABUAABQAAAMAACcA9yDA9thAAAuA9xBA9wjAADGAAAsAAAIAAAMA-TFA-SjA93BAABcA-FDA-EdA-BLA98NAAAKA9-TAAA4A-AhAADkAABwA-DfAABuAABmAACcA-RNA-ILAAAKA-KTAADCA-QdA-PfA-OhAAAcAAD2AABmAACcAAAGAABAA-vDA-oNA-XTAADCA-njA-mdA-fBA-cfAADWA-eLAAAKAABmA-hLAAAKA-lfA-khAAAcAABCAABmAACcAABAA-uBA-tjA-shAAA-AABwAABAAAAIAAAMA_mRA-zNAABqA_lLA_SfA-3lAABmA_DFA-6BAABcA_CDA-9jAACOA_BTA_AhAADqAAAsAAEcAAAGA_NBA_KDA_HjAADYA_JhAADqAAAsA_MhAADqAACMA_RDA_QhAADqAABCAAAGA_khA_VlAAAuA_dFA_cjA_ZDAADkA_bBAABcAAAGAABMA_jBA_iDA_hjAAA-AABMAABeAADiAADUAAAQBAYlA__FA_qBAABcA_-LA_3NA_ufAABiA_2dA_xhAAAuA_1DA_0jAAB4AABMAAC4AACcA_9DA_6hAAAuA_8jAAB4AAAsAAAGAAAQBAXLBAONBANdBAEfAABiBAGhAAAuBAMBBALDBAKjAADGAABMAAAMAADIAACcBAWDBARhAAAuBAVBBAUjAADGAAAsAAAIAAAMAAAQBAwFBAvLBAujBAdBAABcBApNBAofBAhDAAD4BAjTAADCBAndBAmhAAAyAAD2AACcAADuBAtDBAshAADkAABwAAAGAABAAAAQBBMDBBLjBA-BBA9dBA8LBA5NBA4fAACiAADuBA7hAAA-AABwAAAQAACcBBKNBBJLBBCTAADCBBIdBBHfBBGhAAAyAABCAADuAACcAAAQAAAIAABAAAAMBDpVBCKRBBRLAAA2BCJNBBwfBBVlAABkBBhFBBYBAAAIBBgDBBbjAABuBBfTBBehAAEeAAAgAAEcAAASBBtDBBqBBBljAADwBBpTBBohAAEeAAAgAAEcBBshAAEeAABCBBvhAAEeAAB8BB-BBBzFAAAIBB3lBB2hAABwAAAeBB9DBB8jBB7hAAA-AAAeAABUAAC6BCIhBCBlAABwBCHFBCGjBCFDAAEWAAASAABUAAEyAAAeAAAWBDEFBCrlBCqNBCZBBCQLAACKBCSTAAB-BCUfAABkBCYdBCXhAABCAAAeAACcBCpDBCodBCjLBCeTAAA4BCghAACQBCijAAB4AAAgBClfAABkBCnjAAB4AABUAACcAAASAAAWBDDjBDCNBC1BBCwLAACKBC0fBCzhAABGAADsAABmBDBDBDAdBC9LBC6TAAA4BC8hAAFUAADsBC_fAABuAABmAACcAAASAAAWAABABDglBDfDBDeNBDTLBDKTAAA4BDSdBDRBBDOhAACQBDQjAACeAAAgAAAUAACcBDVfAABkBDdjBDcBBDbdBDahAAA-AAAeAACcAAAUAABUAAAWAAAMBDoDBDnBBDmjBDlhAAA-AADsAABAAAAUAAAMBFhLBFgNBEjRBEKfBDvlAABmBD7FBDyBAAAIBD6DBD1jAACOBD5TBD4hAAAyAAAgAAEcAAASBEHDBEEBBD_jAACiBEDTBEChAAAyAAAgAAEcBEGhAAAyAABCBEJhAAAyAAB8BEYBBENFAAAIBERlBEQhAABwAAAcBEXDBEWjBEVhAAA-AAAcAABMAABeBEiDBEhhBEclAABwBEgFBEfjAAEWAABMAABgAAAcAAASBFNBBE8lBEtFBEoTAAB-BEqfAABYBEshAABCAAAcBE7dBE6DBE1fBEyhAAAyBE0jAACiAAAgBE5hBE4jAAA-AABMAAAcAAAMAACcBFMjBFBDBFAfAACiAADuBFLFBFETAAB-BFKdBFJfBFIhAAAyAADsAADuAACcAAAMAABABFfFBFeDBFZlBFYdBFTjAAB4BFXfBFWhAAAyAAAgAABMAACcBFdfBFchAAAyAADsAADuAAASAAAUAAAWAAAQBKyRBIplBHMNBGfFBFoBAAAIBGMLBFrhAABwBGFDBFufAABmBGETBGBVBFydAAC8BF6HBF1JAAAABF3XAAAKBF5jAAB4AAAgBGAJBF9XAAAKBF_jAAB4AAAgAADMBGDjAAB4AABMAAAaBGJVBGIXAAAKAAASBGLfAABmAAC4BGeVBGPhAABwBGZDBGSjAAB4BGYTBGXXBGWfAABoAABUAAAgAAAaBGdXBGcfAABoAAA6AAASAAAQBG3LBG2DBGjhAABwBGvBBGmjAACYBGuTBGrVBGqXAAAKAAAgBGtfAABmAABMAAAaBGzVBGyXAAAKAABcBG1fAABmAABGAABaBHLVBHKDBG7hAABwBHFBBG-jAACYBHETBHDXBHCfAABoAABUAAAgAAAaBHJfBHIXAABoAABcAADAAABaAAAQBIALBHnFBHmXBHXBBHSVAACCBHUfAABmBHWhAABCAADUBHlDBHajAAB4BHkTBHhVBHedAAC8BHghAACIAAAsBHjfAABmAABMAAAaAAAGAAAWBH_BBH-XBH1VBH0TBHtdAAC8BHzDBHwhAACIBHyjAAEkAAAsAABaAAAaBH3fAABmBH9DBH8hBH7jAAA-AABMAADUAABaAAAWAADaBIoVBInXBIaBBIJFBIGfAABgBIIhAABCAAAyBIZTBISfBIRDBIOhAAAcBIQjAADWAAAsAABaBIYhBIXDBIWjAAA-AABUAABaAAAyAAAaBImFBIlDBIkTBIfjAAB4BIjfBIihAAAcAAAsAABUAAAaAAAGAADaAAAWAAAQBKDFBJgNBJJLBJIjBIvBAAAIBI9DBI6VBIzXAAAKBI5TBI2dAAC8BI4hAAEWAAAuAAAaBI8fAACOAABkBJHhBJGTBJDVBJCXAAAKAAASBJFfAAAyAABkAAAaAADyAAA0BJfVBJejBJNBAAAIBJXDBJWTBJVfBJSXAAD0BJUhAAEWAAAuAADmAAAaBJdXBJcfBJbhAAAcAADyAADmAAASAAA0AAAQBKCXBJ7LBJ6TBJvVBJuhBJndAAC8BJpBAACCBJtDBJsjAADoAAA0AAAGAADOBJ5hBJ4fBJzBAABQBJ3DBJ2jAACOAAA0AAAGAABkAADOAAAaBKBVBKAfBJ_hAAAcAADOAADmAAAQAAAWBKxDBKeBBKdjBKcTBKJhAAA-BKbNBKULBKRVBKOdAAC8BKQXAAAKAAAuBKTfAACiAABkBKafBKZVBKYXAADWAAAuAAAQAADmAADOAAAaAAA0BKwNBKvXBKoLBKjVAAAKBKnfBKmhAAAyAABCAABkBKuVBKtfBKshAAAcAABCAADmAAAQAABcAADaAABaAAAY"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(3, 5, 8), (3, 5, 9), (3, 5, 10), (4, 5, 8), (4, 5, 9), (4, 5, 10)]

private theorem triangle_roster : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem fixed_weights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster triangle_roster fixed_weights

#print axioms weights_checked

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_000 :
    witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_000 blocker listed)

theorem checked_weights_001 :
    witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_001 blocker listed)

theorem checked_weights_002 :
    witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_002 blocker listed)

theorem checked_weights_003 :
    witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_003 blocker listed)

theorem checked_weights_004 :
    witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_004 blocker listed)

theorem checked_weights_005 :
    witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_005 blocker listed)

theorem checked_weights_006 :
    witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_006 blocker listed)

theorem checked_weights_007 :
    witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_007 blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002
#print axioms checked_003
#print axioms checked_004
#print axioms checked_005
#print axioms checked_006
#print axioms checked_007

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_008 :
    witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_008 blocker listed)

theorem checked_weights_009 :
    witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_009 blocker listed)

theorem checked_weights_010 :
    witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_010 blocker listed)

theorem checked_weights_011 :
    witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_011 blocker listed)

theorem checked_weights_012 :
    witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_012 blocker listed)

theorem checked_weights_013 :
    witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_013 blocker listed)

theorem checked_weights_014 :
    witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_014 blocker listed)

theorem checked_weights_015 :
    witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_015 blocker listed)

#print axioms checked_008
#print axioms checked_009
#print axioms checked_010
#print axioms checked_011
#print axioms checked_012
#print axioms checked_013
#print axioms checked_014
#print axioms checked_015

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem checked_weights_016 :
    witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_016 blocker listed)

theorem checked_weights_017 :
    witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_017 blocker listed)

theorem checked_weights_018 :
    witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_018 blocker listed)

theorem checked_weights_019 :
    witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_019 blocker listed)

theorem checked_weights_020 :
    witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_020 blocker listed)

theorem checked_weights_021 :
    witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
  decide +kernel

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp checked_weights_021 blocker listed)

#print axioms checked_016
#print axioms checked_017
#print axioms checked_018
#print axioms checked_019
#print axioms checked_020
#print axioms checked_021

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368


namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021]

#print axioms all_fixed_blockers

end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model3368
