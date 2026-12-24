module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank
public import FiniteTopologyR865MixedTriangleRosterWeightBank
public import FiniteTopologyR865ElevenRoofFourMixedModel09167MaskWindow005

@[expose] public section

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def rows : Rows := [1920, 1920, 2032, 2032, 1408, 1408, 1536, 0, 0, 0, 0]

def facets : List Nat := [129, 130, 148, 152, 164, 168, 257, 258, 276, 280, 292, 296, 513, 514, 580, 584, 1025, 1026, 1044, 1048, 1060, 1064, 1092, 1096]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[129], [130], [257], [258], [514], [513]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨195, ⟨[(0,7), (1,7), (0,8), (1,8)], [129]⟩⟩,
  .edge ⟨390, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨12480, ⟨[(0,8), (1,8), (0,9), (1,9)], [257]⟩⟩,
  .edge ⟨325, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨12614, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨20800, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨20485, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨221189, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨24960, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨327685, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨24582, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1114117, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4259845, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨589829, ⟨[(2,4), (3,4), (0,7), (2,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨196800, ⟨[(0,8), (1,8), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨417792, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1204224, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨4349952, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨679940, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2252812, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨8544268, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3900, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,8), (3,4,8), (2,5,8), (3,5,8)], [148]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨328256, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨328768, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨327882, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨854080, ⟨[(2,4), (3,4), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨852194, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨917538, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨394368, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨393234, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393226, ⟨[(2,4), (3,4), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨393856, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨919680, ⟨[(2,4), (3,4), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨20690, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨36877, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (3,9)], [129]⟩⟩,
  .edge ⟨405509, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨24594, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨327890, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨12677, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨208896, ⟨[(0,9), (1,9), (0,10), (1,10)], [513]⟩⟩,
  .edge ⟨328000, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨402, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1093, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨581, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨2125, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨526405, ⟨[(2,4), (3,4), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2129, ⟨[(2,5), (3,5), (0,7), (2,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨12291, ⟨[(0,7), (1,7), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨394, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1191941, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4337669, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨667653, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2240525, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨8531981, ⟨[(2,4), (3,4), (0,7), (2,7), (0,9), (1,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3936000, ⟨[(2,4,8), (3,4,8), (2,5,8), (3,5,8), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [276]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨352448, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨196611, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨393600, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨811042, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨286730, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨287360, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨813184, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨25728, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨807138, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨282826, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨809024, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨283200, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨21568, ⟨[(0,8), (2,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨348160, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨327878, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨20497, ⟨[(0,7), (2,7), (0,9), (2,9)], [129]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393222, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨20745, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨21281, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨1134592, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨4280320, ⟨[(0,9), (2,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨610560, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨2183936, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨8475392, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .triangle ⟨3932220, ⟨[(2,4,7), (3,4,7), (2,5,7), (3,5,7), (2,4,10), (3,4,10), (2,5,10), (3,5,10)], [148]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨646, ⟨[(2,4), (3,4), (1,7), (2,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨221201, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨221449, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨221985, ⟨[(2,4), (3,4), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨680192, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2253568, ⟨[(2,4), (3,4), (1,9), (2,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨337, ⟨[(0,7), (2,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨329, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨865, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨1114432, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨4260160, ⟨[(0,8), (2,8), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨590144, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨2163520, ⟨[(2,4), (3,4), (0,8), (2,8), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨339974, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨37696, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩,
  .edge ⟨1192256, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨4337984, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨667968, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨2241344, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (1,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨1179971, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4325699, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨655683, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2229059, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (2,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨1121, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49505, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (2,8)], [129]⟩⟩,
  .edge ⟨364552, ⟨[(2,4), (3,4), (0,9), (3,9), (0,10), (2,10)], [513]⟩⟩,
  .edge ⟨24899, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨340608, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨24842, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨25378, ⟨[(2,4), (3,4), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1138691, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4284419, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨614659, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2188035, ⟨[(2,4), (3,4), (0,7), (1,7), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨930, ⟨[(2,4), (3,4), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨1114499, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨4260227, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨590211, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2163587, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (2,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨1186, ⟨[(2,5), (3,5), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49570, ⟨[(2,6), (3,6), (1,7), (3,7), (1,8), (2,8)], [130]⟩⟩,
  .edge ⟨434184, ⟨[(2,4), (3,4), (1,9), (3,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨20867, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨406080, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨1200131, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨4345859, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨676099, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨2249475, ⟨[(2,4), (3,4), (0,7), (1,7), (0,9), (2,9), (1,10), (3,10)], [129]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1180032, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨4325760, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨655744, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2229120, ⟨[(2,4), (3,4), (1,8), (2,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨413888, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨196997, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨931904, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨406592, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨864290, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨339978, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨339986, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨21537, ⟨[(2,5), (3,5), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨53281, ⟨[(2,6), (3,6), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨40974, ⟨[(2,4), (3,4), (1,7), (2,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨217472, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨197009, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197001, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨197537, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨12870, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12689, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨12681, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨13217, ⟨[(2,4), (3,4), (0,7), (3,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨20678, ⟨[(1,7), (2,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩,
  .edge ⟨919619, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨394307, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨393795, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨217094, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨917729, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨393417, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨393425, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨196934, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨221504, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨929825, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨405513, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨405521, ⟨[(0,7), (2,7), (0,9), (1,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨852001, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨327689, ⟨[(2,4), (3,4), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨327697, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1179654, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨1116224, ⟨[(2,5), (3,5), (0,8), (3,8), (0,10), (2,10)], [257]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1114145, ⟨[(2,5), (3,5), (0,7), (3,7), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1075328, ⟨[(2,5), (3,5), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨854147, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨328835, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨328323, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨59520, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨57378, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨1128576, ⟨[(2,5), (3,5), (1,8), (3,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨341120, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨253985, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨253961, ⟨[(2,6), (3,6), (0,7), (3,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2228864, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨656000, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨197281, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨197257, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨1115267, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨57354, ⟨[(2,6), (3,6), (1,7), (3,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨2163331, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨590467, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨674, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨650, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨252032, ⟨[(2,6), (3,6), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨218240, ⟨[(1,8), (2,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨2162697, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198793, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨589833, ⟨[(0,7), (3,7), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨55427, ⟨[(2,6), (3,6), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨21635, ⟨[(0,7), (1,7), (1,8), (2,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨2186, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨57569, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨24785, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨2228425, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2121, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨655561, ⟨[(0,7), (3,7), (0,8), (1,8), (1,10), (3,10)], [129]⟩⟩,
  .edge ⟨585, ⟨[(0,7), (3,7), (0,8), (3,8)], [129]⟩⟩,
  .edge ⟨55360, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨444544, ⟨[(2,6), (3,6), (1,8), (3,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨442593, ⟨[(2,6), (3,6), (0,7), (3,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1073377, ⟨[(2,5), (3,5), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨286921, ⟨[(2,4), (3,4), (0,7), (3,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨809091, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨806945, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨283267, ⟨[(2,4), (3,4), (0,7), (1,7), (1,8), (3,8), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨282633, ⟨[(2,4), (3,4), (0,7), (3,7), (0,9), (2,9)], [129]⟩⟩,
  .edge ⟨41352, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨444483, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨1179682, ⟨[(2,5), (3,5), (1,7), (3,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨25667, ⟨[(0,7), (1,7), (0,8), (2,8), (1,9), (2,9)], [129]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨813123, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨287299, ⟨[(2,4), (3,4), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨41856, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨4272512, ⟨[(1,8), (2,8), (0,9), (1,9), (0,10), (2,10)], [258]⟩⟩,
  .edge ⟨602496, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨2175872, ⟨[(2,4), (3,4), (1,8), (2,8), (0,9), (1,9), (0,10), (3,10)], [258]⟩⟩,
  .edge ⟨12626, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨12618, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393413, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨196946, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨196938, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨217106, ⟨[(1,7), (2,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨217354, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨24773, ⟨[(0,7), (2,7), (0,8), (1,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨13154, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨197474, ⟨[(2,4), (3,4), (1,7), (3,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨217890, ⟨[(2,4), (3,4), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨12933, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨197765, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2228238, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨655366, ⟨[(2,4), (3,4), (1,7), (2,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨1179845, ⟨[(0,7), (2,7), (0,8), (1,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨198734, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨197702, ⟨[(1,7), (2,7), (0,8), (2,8), (0,10), (1,10)], [130]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨197190, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨2162894, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1114310, ⟨[(1,7), (2,7), (0,8), (1,8), (0,10), (2,10)], [130]⟩⟩,
  .edge ⟨590022, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨223308, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨222272, ⟨[(0,8), (2,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨221764, ⟨[(2,4), (3,4), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨26764, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨25220, ⟨[(2,4), (3,4), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2187468, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨1138880, ⟨[(0,8), (1,8), (1,9), (2,9), (0,10), (2,10)], [257]⟩⟩,
  .edge ⟨614596, ⟨[(2,4), (3,4), (0,8), (1,8), (1,9), (2,9), (0,10), (3,10)], [257]⟩⟩,
  .edge ⟨413699, ⟨[(0,7), (1,7), (0,9), (2,9), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨2183180, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩,
  .edge ⟨21060, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨610308, ⟨[(2,4), (3,4), (0,9), (2,9), (0,10), (3,10)], [513]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨219276, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨217732, ⟨[(2,4), (3,4), (1,8), (3,8), (0,9), (2,9), (0,10), (1,10)], [258]⟩⟩,
  .edge ⟨352259, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1200320, ⟨[(0,8), (1,8), (0,9), (2,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨2248908, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨676036, ⟨[(2,4), (3,4), (0,8), (1,8), (0,9), (2,9), (1,10), (3,10)], [257]⟩⟩,
  .edge ⟨22604, ⟨[(2,4), (3,4), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨37964, ⟨[(2,4), (3,4), (0,8), (2,8), (0,9), (3,9)], [257]⟩⟩
]

def witnesses036 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1193024, ⟨[(0,8), (2,8), (0,9), (1,9), (1,10), (2,10)], [257]⟩⟩,
  .edge ⟨14414, ⟨[(2,4), (3,4), (1,7), (2,7), (0,8), (3,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨13382, ⟨[(1,7), (2,7), (0,8), (2,8), (0,9), (1,9)], [130]⟩⟩,
  .edge ⟨14477, ⟨[(2,4), (3,4), (0,7), (2,7), (1,8), (3,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨13445, ⟨[(0,7), (2,7), (1,8), (2,8), (0,9), (1,9)], [129]⟩⟩,
  .edge ⟨42124, ⟨[(2,4), (3,4), (1,8), (2,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨2174990, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨1126406, ⟨[(1,7), (2,7), (0,9), (1,9), (0,10), (2,10)], [130]⟩⟩
]

def witnesses037 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨602118, ⟨[(2,4), (3,4), (1,7), (2,7), (0,9), (1,9), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨4326467, ⟨[(0,7), (1,7), (0,8), (2,8), (1,10), (2,10)], [129]⟩⟩,
  .edge ⟨59459, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨256064, ⟨[(2,6), (3,6), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨254528, ⟨[(2,6), (3,6), (0,8), (3,8), (1,9), (2,9), (0,10), (1,10)], [257]⟩⟩,
  .edge ⟨2228234, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨197194, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨655370, ⟨[(1,7), (3,7), (1,10), (3,10)], [130]⟩⟩
]

def witnesses038 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨198730, ⟨[(1,7), (3,7), (0,8), (3,8), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨57984, ⟨[(2,6), (3,6), (1,8), (3,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨2162890, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨590026, ⟨[(1,7), (3,7), (0,8), (1,8), (0,10), (3,10)], [130]⟩⟩,
  .edge ⟨57923, ⟨[(2,6), (3,6), (0,7), (1,7), (0,8), (3,8), (1,9), (2,9)], [129]⟩⟩,
  .edge ⟨249890, ⟨[(2,6), (3,6), (1,7), (3,7), (0,9), (2,9), (0,10), (1,10)], [130]⟩⟩,
  .edge ⟨53824, ⟨[(2,6), (3,6), (0,8), (3,8), (0,9), (2,9)], [257]⟩⟩,
  .edge ⟨53474, ⟨[(2,6), (3,6), (1,7), (3,7), (0,8), (1,8), (0,9), (2,9)], [130]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035 ++ witnesses036 ++ witnesses037 ++ witnesses038

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "AwQBAUfNAFGhABpDAAGPAAAAAAIjAABwAA8dAAhRAAMZAAAKAAObAADUAAQlAABQAASFAAAGAAUHAACuAAgTAAXLAACwAAZJAACsAAbnAAC2AAdpAACyAAfrAAC4AACeAAA-AA7lAAkZAACIAAmbAAIEAAoFAAASAAqHAAFIAAsTAAAsAA6nAA5fAAwLAAFGAAyXAAAyAA4rAA1JAAFKAA3VAAAuAAAqAAEGAAGoAAEEAAByABURAA_lAABQABTbABCFAAAGABSTABFHAACuABHLAACwABJJAACsABLnAAC2ABRXABOpAACyABQrAAC4AACeAABAAAA-AAAeABobABnlABYFAAASABaHAAFIABmnABdLAAFGABfJAAFKABhTAAAsABjXAAAyABlVAAAuAAAqAAEEAAByAAAQADZjABsPAAAcACkdABzZABwRAAAKAByFAAAMAAACACNRAB2bAAE-AB4FAAAGAB6HAACuACMTAB9lAAAsAB_LAACwACLXACCJAABcACEpAACyACKVACHnAAC2ACJrAAC4AACeAADuAAGIAACgACjFACQbAAAOACiHACTlAAASACVTAABWACXXAABYAChLACaVAABUACcnAAAaACepAAAWACgrAAF-AABsAADkAABgAAACADARAC9bACoFAAAGACqlAABQACsHAACuAC8TACvZAABOACxLAACwAC7XAC0JAABcAC2pAACyAC4nAAC2AC6rAAC4AACeAAGIAACgAC_FAAAGAAAUADYbADXFADWHADFlAAASADHZAABOADJXAABYADLTAABWADVLADOVAABUADQnAAAaADSpAAAWADUrAAF-AABsAADkAABgAAACAAAQAERFADcRAAAGAEOPAD1dADgZAAAMADibAAHKADklAAASAD0HADnXAABYADpnAAAaADzLADsTAABWADuVAABUADwpAAAWADyrAAF-AABsAAA2AAA8AEJHAD4lAAASAEIbAD7XAABYAD9VAABUAD_TAABWAEBnAAAaAEDpAAAWAEHLAEGrAAF-AABsAAA2AAAeAENbAEMlAAASAAA8AADYAEQlAAASAAByAFFlAEURAABQAFEPAEtdAEYZAACIAEaHAAFIAEcbAABuAEsnAEfLAAFGAErpAEiXAAAyAEqrAElJAAFKAEnTAAAsAEpVAAAuAAAqAAHWAAFMAAHYAFDbAEwHAAFIAFCnAFBpAE0XAAAyAE2LAAFGAE4ZAAAEAFArAE7JAAFKAE9TAAAsAE_VAAAuAAAqAAHWAAFMAAHYAAAUAAACAACOALOZAHndAFYbAFLPAAAEAFNDAABeAFTjAFQFAAAMAFSRAAAKAAACAFVRAAAKAFXFAAAMAAACAGcDAFbPAAAAAF_jAFeRAAAKAFglAAH4AFiFAAAMAFyHAFlVAACGAFnTAAGUAFpXAAGQAFrpAAD4AFxfAFunAAIuAFwrAAIqAABsAAG0AF-fAF1LAAEYAF3JAACMAF5VAACGAF7TAAI8AF9XAAGWAAAqAAGoAGBRAAAKAGHTAGEFAAAMAGGlAACEAAByAGblAGanAGLXAACCAGNVAACGAGZfAGQLAAEYAGYrAGTFAAAMAGVHAAGmAGXJAACMAAAqAAEGAAG0AAEEAAA-AGeFAAAMAHCjAG_PAGilAAEIAGkRAAAKAGyHAGnTAAGUAGpVAACGAGrXAAGQAGtnAAGSAGvpAAIGAGxrAAGOAABsAG-fAG1LAAEYAG3TAAI8AG5JAACMAG7VAACGAG9XAAGWAAAqAAEaAHBRAAAKAAACAHKHAHFRAAAKAHJPAHIlAAGmAACOAAACAHkPAHjlAHQLAHPfAAEYAAEaAHinAHhfAHUTAACEAHWXAACCAHgpAHfrAHaJAACMAHcRAAAKAHeVAACGAAAqAAHWAAFMAAEaAAHYAAA8AHmRAAAKAAACAJTbAIgjAIFFAHsDAABeAHuPAAAEAICHAHxRAAAGAHzlAABGAH1TAABWAIBLAH4VAABUAH6XAABYAH8nAABmAH-pAABiAIArAABoAABsAADkAIERAAAGAABgAIbRAIIPAAAEAIKDAABeAIaTAINHAACuAIPlAAD2AIRLAACwAITJAACsAIVpAAC-AIXnAADCAIZrAADEAACeAACgAIdDAABeAIfPAAAEAAACAIiPAAAEAIkDAABeAI8RAInHAACuAI7TAIqFAAAGAI6lAItLAACwAI5nAI4pAI3rAI2XAIzJAABcAI1VAABsAADuAAGIAAHWAAFMAAHYAAA8AAF4AJSHAJRFAJATAABWAJQLAJPlAJEXAABYAJGVAABUAJOnAJNrAJMJAJLpAACeAAEAAABSAAEGAAEEAAA-AADkAAACAABgAKTjAJyPAJXDAAAAAJtHAJsFAJbRAAAGAJdlAAE4AJfTAABWAJhXAABYAJrLAJkVAABUAJmnAAGSAJopAAHaAJqrAAGOAABsAADaAAAUAJxRAJwlAAByAAB2AADYAKODAKNRAJ2FAAAGAKMTAJ5HAACuAKLVAJ8lAAEwAKKXAJ_LAACwAKBJAABcAKDtAADIAKFnAADKAKHpAADGAKJrAADMAACeAAHuAAB8AAHwAAAQAKSRAKRFAAAGAAAUAAAQAKzPAKWDAAAAAKyFAKtHAKaRAAAGAKcTAABWAKsLAKfXAABYAKhVAABUAKrlAKqJAKpnAKopAKnrAACeAACqAAAgAACoAABIAAAeAADaAKxlAKwRAAAGAADYAAAeAAAUALNRAK2FAAAGALMDALLTAK6HAACuALKXALJVAK-JAABcALALAACwALIlALHnALGpALFrAABsAAAmAAAgAAAkAAAeAAB8AAHuAAHwAAAUAAAQARsdAO5bAMcPALTDAAAAAL1jALWlAAAeALYRAAAQALaFAAHKALoHALdTAAGUALfXAAGQALhVAAB8ALjpAAAgALlnAAGSALnrAAGOAABsAL0fALrLAAGKALtTAAIyALvXAAFaALxJAAGMALzVAAB8AAAqAADSAL3FAAHKAL9HAL6RAAAQAL8lAAGeAACOAMblAMKLAMBRAAAQAMJnAMEXAAB6AMGVAAB8AMIpAAGcAAFMAAHYAManAMNXAAB6AMZpAMYrAMRRAAAQAMTTAAB4AMVJAAGMAMXVAAB8AAAqAAHWAAFMAAHYAAA8ANgDANHjAM0HAMhFAAAUAMjRAACuAMllAAAeAMnfAAFwAMpVAAGuAMrXAAGQAMtpAAAgAMvTAAGUAMxnAAIuAMzrAAIqAABsAM2RAADUAM4lAAAeAM6FAAAUANGfAM9LAAFcAM_JAABIANBVAAGuANDTAAI4ANFXAAIkAAAqAADSANJRAADUANNTANMlAAGyAAByANflANenANRXAAGwANTLAAB0ANdrANWFAAAUANYHAAB2ANaJAABIANcVAAGuAAAqAAEGAAEEAAA-AOKjAN1RANkHAACuAN0TANnFAAAGANpLAACwANrlAAAeANtJAACsANvnAACoANxpAAAgANzrAACqAACeAAF4AOJHAOIFAN5TAABWAOHLAN8XAABYAN-VAABUAOAlAAAeAOCnAAAkAOEpAAAgAOGrAAAmAABsAADkAAACAABgAOiRAONHAACuAOPFAAAGAOhlAOgTAOTLAACwAOfnAOepAOdrAOcXAOZJAABcAObVAABsAADuAAGIAAHWAAFMAAHYAACgAAA8AO4HAOlTAAGUAO3FAO2LAO1lAOqXAABYAO0nAOzrAOuVAABUAOyJAOxpAACeAAEAAABSAAEGAAEEAAA-AADkAAACAABgAPlPAPkjAO9DAAAAAPRlAPAFAAHAAPCHAAE4APERAAByAPQnAPHTAAA-APJLAAE2APLXAABAAPNJAAE6APPVAAA4AAAqAAIgAPjFAPiHAPVRAAAGAPXTAABWAPZXAABYAPbVAABUAPdnAAGSAPfpAAHaAPhrAAGOAABsAAESAAC6AABOAQvRAQWDAQVjAQAlAPrFAAAGAPtHAAA8APvVAAEwAPxJAAA6AP3LAP0TAACwAP2fAADQAAIaAP5TAAEyAP9XAP8fAAGqAAIaAP_pAADGAAFeAQCHAACuAQEFAAAGAQUVAQHLAADOAQJtAADIAQLJAACsAQNpAADGAQTTAQQnAADKAQSrAADMAACeAADWAAFgAABOAQYFAAAGAQaHAACuAQulAQtjAQsTAQfLAACwAQrXAQiJAABcAQqVAQpnAQopAQnrAABsAAIcAAIeAAIgAADuAAGIAACgAABOAAC6ARTDARSjARFlAQ0HAAA8AQ2FAACOAQ4VAAEwAREfAQ7XAAGqAQ9TAAEyAQ_JAAA6ARDLARCnAAA2AAG4AAAqAAGoARJHARITAAGUAADWARRVARMFAABUARQfARPtAAIiAAG2AADSAAFgAABOARrjARqFARpHARYTAABWARaXAABYARoLARdVAABUARnlARmJARlnARkpARjrAACeAAG6AAFeAAG4AABSAADWAADkAABgAAACAABOATijASJPARwDAAAAASIlARzRAAByAR1FAAHAAR3HAAE4ASHbASGnAR7TAAA-ASFrAR-JAAE6ASALAAE2ASCVAAA4ASEXAABAAAAqAACaAACYAAAUAACIASrDASURASNFAAAGASTlASQHAAA8ASSnAADKAAH-AACIASqbASplASYFAACOASaHAAA8ASonASdLAAA2ASfTAAEyASnrASiJAAA6ASkVAAEwASmXAAEuAAAqAACaAACYAACIAAAQATdbATERASvHAACuASxFAAAGATDTAS0LAACwATClATBXAS4JAABcATAVAS_nAS-pAS9rAABsAAH6AACUAAH-AADuAAGIAACIAACgATITATHHAAGUAABgATcHATbFATaLATNXAABYATPVAABUATZlATYJATXnATWpATVrAACeAACaAACUAACYAABSAACIAADkAAACAABgAThRATgFAAAGAAAUAAAQAUCPATlDAAAAAUBbAUAFAT9HATqRAAAGATsTAABWATuXAABYAT8LATxVAABUAT7lAT6JAT5nAT4pAT3rAACeAACaAACUAACYAAHGAACIAAHQAT_RAAAGAAHIAAE0AABOAUebAUdRAUGFAAAGAUcDAUbTAUKHAACuAUalAUZXAUOJAABcAUYVAURLAACwAUXnAUWpAUVrAABsAAH6AACUAAH-AAF8AAIAAACIAAICAAE0AAEcAABOAi1hAacZAW_dAVsjAUlbAABOAUnDAABwAVRPAUqRAAEcAUsFAAAMAUulAACIAU8HAUxTAAFsAUzVAAF8AU1XAAGAAU3pAACUAU5nAAGCAU7rAAF-AABsAVALAU_fAAEYAAEaAVQfAVDJAACMAVLTAVGnAAFoAVIpAACUAVKrAAFmAACeAVNVAAF8AVPXAAF6AAAqAAEaAVTFAAAMAVZHAVWlAACIAVYRAACQAAACAVrRAVqTAVdLAACSAVflAACIAVpVAViJAACMAVknAACYAVmpAACUAVorAACaAACeAADuAACgAAACAW0DAWbPAVwbAABeAVyRAAD0AV0lAACIAV2FAAAMAWEHAV5TAAF4AV7VAAGGAV9XAAGIAV_pAACUAWBnAAGCAWDrAAF-AABsAWKLAWHVAADuAWJfAAEYAADyAWMVAAGGAWafAWPJAACMAWXTAWSnAAF0AWUpAACUAWWrAAFyAACeAWZXAAGEAAAqAADyAWdlAACIAWfbAABeAWzRAWiFAAAMAWyTAWlHAACQAWnLAACSAWpnAACYAWxVAWsJAACMAWupAACUAWwrAACaAACeAAA4AAA-AAByAW6PAW3FAAAMAW5lAACIAACOAW8lAACIAW-FAAAMAACOAYjbAX0PAXDjAABOAXFDAABeAXdFAXaHAXJlAAASAXLRAABMAXNnAAAaAXPpAAAWAXZLAXSVAAIYAXUTAAHSAXWXAAIWAXYrAAF-AABsAAA2AXclAAASAAA8AXzlAXgHAAFIAXynAXjRAAG4AXxpAXmLAAFGAXwrAXpJAAFKAXrTAADWAXtVAAFgAXvXAAFeAAAqAAHWAAFMAAHYAACOAX2jAABOAX4DAABeAYOlAX7HAAFIAX9FAAASAYNRAYMTAYLnAYCLAAFGAYKpAYJrAYIVAYHXAABsAAGIAADuAAHWAAFMAAHYAACgAAACAYiFAYhHAYSnAAAaAYgRAYfLAYeTAYXpAAAWAYdXAYcJAYbVAAAqAAA4AAA6AABAAAA-AAA2AAByAAA8AACOAZfPAY-DAYnjAABwAY9lAYqFAAASAYsHAAFIAY8nAYvTAAFYAYxRAADqAYzLAAFGAY7rAY2VAAFWAY4JAAFKAY6XAAFUAAAqAAAmAAAkAAAeAZajAZVHAZCRAAEgAZElAAFIAZUFAZHTAAFsAZJnAAAaAZTLAZMpAAAWAZOVAAHUAZQXAAGAAZSrAAF-AABsAAB0AAAUAZZRAZYFAAEKAAAUAADYAZeFAZdlAAASAAAeAAAUAaDjAZiDAABwAZ8HAZ7FAZmlAAASAZ2LAZpnAAAaAZrpAAAWAZ1XAZ0RAZzTAZyJAZxVAAAqAAB8AABIAAB4AAAQAAB6AZ6TAZ5nAAAaAAB0AAB4AAAUAaCFAaBRAaAlAAASAAB2AAAQAAAUAablAaGFAAASAaaDAaJHAAFIAaZRAaYTAaXXAaWVAaVnAaUpAaRLAAFGAaTrAABsAAAmAAAgAAAkAAB8AAHuAAHwAAAQAAAUAAAeAgcPAcfDAagjAABwAb-dAbDbAakRAAAQAamlAAIEAaoFAAAUAa0TAarHAAF4AatLAAF2AavpAADcAaxfAAIyAazVAAB8AAIOAbCfAa3HAAFwAa5pAADcAa7LAAFcAa9JAABIAa_VAAB8AbBXAAFaAAAqAAC8AbjRAbYTAbHlAAFYAbJHAABgAbLFAAACAbNLAADkAbPnAADqAbXVAbSpAADmAbUrAADsAbWJAABSAACeAAEOAbilAbbFAAACAbdHAABgAbfVAAFWAbhpAADmAAIQAAD2AbpTAbmlAAFYAbonAAF0AADCAb9lAb8nAbtFAAASAbvHAAFIAbxVAAFWAb7pAb0LAAFGAb6fAb3JAAFKAb5XAAFUAAAqAAC8AAC-AADCAAD2AceRAcZTAcCHAABgAcEFAAACAcWbAcHLAADkAcJlAAFYAcLnAADqAcVXAcOrAADsAcUVAcRpAADmAcTJAABSAACeAACGAACCAcYlAAFYAAAeAcdlAccFAAACAAH8AACEAAAKAeDjAdqdAdBbAckRAAAQAcmFAAAOAcolAAAeAcyTAcrHAAFsActfAAIyAcvpAAAgAcxVAAB8AAIOAdAfAc1HAAFkAc3pAAAgAc5JAACiAc7LAAFiAc9VAAB8Ac_XAAFaAAAqAAC8AdVRAdEFAAEKAdGHAAEgAdUTAdJlAAA-AdLLAAEiAdNnAAEEAdPrAAEGAdRJAAEeAdTpAAEAAACeAAEkAdpFAdYlAAASAdcTAdbHAAFsAAG-AdoHAdfnAAAaAdhpAAAWAdjVAAHUAdlXAAGAAdnrAAF-AABsAAG-AAAIAeCRAdtFAAEKAeBTAdwHAAEgAeAbAdzlAAA-Ad1LAAEiAd3nAAEEAd_XAd6rAAEGAd8JAAEeAd-pAAEAAACeAACCAAAUAAH8AAAKAfrbAe8FAejdAeIlAAASAeiHAeLnAAAaAeNpAAAWAebfAeQRAAAQAeSTAAHwAeUVAAB8AeWXAAFaAeaLAeZrAAF-AABsAAA2AehLAeeRAAAQAegTAAHwAAC8AAA2AAA8AellAAASAe7HAeonAAAaAesfAerRAAGoAAAKAe6TAe5LAe4XAexpAAAWAe3JAe2RAe1VAAAqAACGAAAKAAA6AACCAAA2AACEAAA8AfUdAfTlAfAHAAFIAfSnAfRpAfEXAAB6AfGLAAFGAfITAAB4AfQrAfLRAAAQAfNVAAB8AfPJAAFKAAAqAAHWAAFMAAHYAACOAfYHAfXlAAFIAACOAfqlAfpnAfoTAfnpAfmrAffLAAFGAflRAfkVAfjXAABsAAIMAACGAAAKAAHWAAFMAAH8AAHYAAA8AgDFAfulAAASAgCdAgBHAfynAAAaAgARAf1pAAAWAf_LAf-VAf9JAf8TAf7XAAAqAAEMAAD2AAA6AAEOAAA2AADCAAA8AAAeAgbdAgIHAgHlAAFIAACOAgalAgZRAgYnAgXpAgWrAgPLAAFGAgVVAgUTAgTXAABsAAISAAEkAAIUAAHWAAFMAAHYAAAIAAA8AAAUAh-dAh9bAg6jAghDAABwAgjFAAAOAgnHAgmRAACkAAACAg5RAg4TAgrLAACmAgtlAAAeAg3VAgwJAACiAgynAACoAg0pAAAgAg2rAACqAACeAADuAACgAAACAhSDAg9lAAIEAhRRAhQTAhBFAAAUAhDHAADYAhFLAADaAhHnAADgAhPVAhKJAABIAhMpAADcAhOrAADiAACeAAA4AAA-AAByAholAhVFAAASAhXHAAFIAhnRAhmTAhlnAhcLAAFGAhkpAhjrAhiVAhhXAABsAAGIAADuAAHWAAFMAAHYAACgAAACAh8FAh7HAhsnAAAaAh6RAh5LAh4TAhxpAAAWAh3JAh2VAh1XAAAqAABAAAA4AAA6AAA-AAA2AAByAAA8AACOAAAEAi0bAiZDAiCjAABwAiYlAiFFAAASAiHHAAFIAiXRAiWTAiVVAiUXAiTnAiSpAiPLAAFGAiRrAABsAAIIAAIGAAIKAAIMAACGAAH8AAAKAAEIAizFAiclAAASAiyjAixHAiuLAihnAAAaAijpAAAWAitRAisTAirXAiqJAipVAAAqAACGAABCAACCAACEAAAKAiwnAAAaAAB-AACAAAEIAAEsAAAEAq1ZAoKjAkZDAjYdAi7bAABeAjVRAi-PAAD0AjAlAAH4AjCFAAAMAjEHAACQAjILAjHTAACSAAAsAjKnAAD8AjMpAAD4AjUXAjPJAACMAjTTAjSrAAD-AACeAAAsAAAyAjXlAAH4AABQAkAPAjtRAjclAAByAjeFAAACAjsTAjhHAABgAjjLAADkAjlnAAEEAjnrAAEGAjpJAABSAjrpAAEAAACeAAAsAj_lAjwFAACOAjyHAAA8Aj0TAAA-Aj-nAj3LAAA2Aj5JAAA6Aj7XAABAAj9VAAA4AAAqAAC2AABQAkCbAABeAkYlAkFFAACOAkHHAAA8AkXRAkWXAkVTAkUVAkTnAkSpAkPLAAA2AkRrAABsAAHyAAH0AAH2AAB8AAHwAAHuAAAQAABuAmdPAlKbAkzRAkedAAAQAkglAAByAkiFAABMAkyTAklnAAEEAknrAAEGAkpHAAEoAkrpAAEAAkxXAkuJAAEmAkwLAAEqAACeAAAyAAAsAlJlAk2dAAAeAk4FAABGAk6TAAA-AlInAk9HAAFCAk_XAABAAlHpAlCJAAFEAlELAAFAAlGVAAA4AAAqAACyAAC2AABQAl0RAlfdAlOlAAByAleTAlRnAAEEAlTLAACSAlVrAAEGAlXFAAAMAlZHAACQAlbpAAEAAldJAACMAACeAAAsAlhlAAByAlzTAlknAAEEAlyHAlnrAAEGAlxFAlwLAlvXAluJAltVAAAqAAAuAABIAAAyAAB0AAAUAAB2AAAsAmKdAmJlAl4TAAA-AmInAl7LAAGiAl9XAABAAmHpAmAFAAAMAmCHAAGmAmEJAACMAmGVAAA4AAAqAACyAAC2AABQAmclAmNTAAA-AmbHAmaFAmZLAmYnAmXpAmWJAmVrAACeAAC4AABIAACyAAC2AADaAAAUAADYAABQAnLbAm0FAmhlAABGAmzHAmkdAAAMAmyRAmnnAABmAmxLAmwXAmvJAmuTAmtVAAAqAAAuAAAsAABKAAAyAAA0AABQAAAwAnKlAm3HAAFCAnJRAm6dAAAeAnITAnHnAnGrAnFXAnALAAFAAnEVAnDpAABsAAHkAADuAAGIAAHiAAHmAACgAAACAACKAnndAniRAnPHAACQAnRFAAAMAnhlAngTAnVLAACSAnfnAnerAndVAncXAnbpAABsAAHkAAGIAADuAAHiAAHmAACgAAAwAnmHAnllAAGmAABQAABgAoJRAoIlAoHFAn4HAntfAABEAn3LAn2XAn1JAn0TAnzVAAAqAAB8AAIyAABIAAFaAAFcAoGXAoFTAoEVAoDfAoCnAoBpAoArAABsAAI0AAH0AAI2AAFwAAB8AAF4AAGIAAAUAABuAAAQApIDApHPAosdAoPRAAD0AoRbAABeAorlAoUTAAGkAoaLAoXVAADuAoZnAAGiAAC2AogXAodHAAGIAofnAAGgAAC2AoqpAojFAAAMAolHAAGmAonJAACMAopVAAGGAAAqAACyAABQAoubAABeApGRApDTAoyHAABgAo0FAAACAo2LAADkApClApBXApAVAo_nAo-pAo9rAABsAAAmAAAgAAAkAAHqAAHoAAAeApFFAAACAAHsAAE-AAAcAq0PApldApiRApNbAAAQApPHAACQApRFAAAMAphlApgTApVLAACSApfXApenApdpApcrApbVAABsAAHeAAHWAAFMAAHYAAHcAAHgAAA8ApkFAAAMAAE8AqPbAp6RAppFAABMAprHAAEoAp5lAp4TAp3XAp2nAp1rAp0pApzVAABsAAHeAAFMAAHWAAHYAAHcAAHgAAA8AqOFAqNHAqMlAqLpAqATAAHSAqCVAAIYAqKJAqJLAqInAqHrAACeAAC4AAC2AAHOAAHCAACyAABQAAHEAAE8AqzFAqyRAqxlAqiHAqVfAABEAqhpAqgJAqfLAqeTAqdVAqcXAAAqAAImAAHqAAIoAAFcAABIAAAgAqwfAqvpAquTAqtVAqsXAqrnAqqrAABsAAIqAAIuAAIwAAHqAAIsAAAgAAFwAAAeAAE-AAAUAAAcAuDdAsobArtDArSPAq7RAAAQArRlAq-jAAAeArATAAB4ArQfArDHAAB2ArFXAAFaArHLAAFcArPpArKFAAAUArMJAABIArOVAAB8AAAqAACyAAC8AABQArsjArVlAAAeArrRArYHAADYAraFAAAUArcpAAAgArqTArpfArgLAADaArinAACoAroXArlJAABIArnrAACqAACeAAAyAADSAAAsAABQAAAcAsNPAr0jArxRAAAQArzlAAAeAABQAr2RAAAQAsMFAsLlAr6TAAB4AsKHAr9XAAHuAsJpAsAVAAB8AsIJAsHLAsGnAsFrAACeAAC4AAC2AAHOAAHCAACyAAHEAABQAAE8AsnjAskRAsRlAAAeAsjHAsiFAsVnAAAkAshLAsgTAsZrAAAmAsfXAseJAsdVAAAqAAAuAABKAAAyAAAsAAA0AACKAAAwAsmlAAAeAABQAAAcAtUDAtTjAtSPAs_RAsulAAByAs-TAsxHAABgAszLAADkAs1FAAACAs3nAAEEAs5rAAEGAs7pAAEAAs9JAABSAACeAAAsAtRlAtCTAAA-AtQnAtFHAAA8AtHFAACOAtJLAAA2AtLXAABAAtNVAAA4AtPJAAA6AAAqAAC2AABQAAAEAABOAuCjAuBPAtsRAtZlAAByAtrFAtqTAtdnAAEEAtfrAAEGAtpHAtoXAtnJAtmLAtlVAAAqAAAuAAEQAAEUAAAyAAESAAAsAAC6AuAlAtvTAAA-At_FAt-nAtzXAABAAt9pAt8HAt7JAt6LAt5rAACeAAC4AAHMAAG8AAG-AACyAAC2AAAIAABQAAAEAABOAvLjAuOPAuNRAuKDAuJlAAByAACIAuMlAAByAACIAAAKAuoDAunlAumbAuTFAACOAulRAuWHAAA8AukXAujTAuiVAuhnAugpAudLAAA2AufrAABsAAH6AACUAAH-AACGAAH8AAIMAAAKAAAEAACIAvKbAvJRAvIlAvHFAu6HAuvfAADyAu5LAu4XAu3JAu2TAu1VAAAqAACGAAI8AABCAAGWAAI-AvGTAvFXAvEVAvDnAvCpAvBrAABsAAI0AACUAAI2AACGAAGIAAF4AAEsAACIAAAKAAAEAwPbAwOPAvpDAvoRAvjTAvSHAABgAvUFAAACAvilAvXLAADkAvhXAvgVAvfnAvepAvdrAABsAAH6AACUAAH-AACGAAIMAACIAvnlAvmFAAACAAH8AAAsAAAKAwNRAwMFAwLlAv8HAvvfAAGoAv7pAv6JAv5LAv4TAv3VAv2XAAAqAAGWAACGAAI8AAI6AAHGAACUAwKTAwJXAwIpAwBfAAG0AwHVAwGnAwFrAABsAAIqAAIuAACGAACUAAIwAAIsAACIAAE0AAAKAAAcAABOBMCNA9thA1uZAyhdAxajAwXbAABOAwZPAAAcAw_DAwcRAAAKAweFAAE0AwglAACIAwwHAwjTAAIsAwlXAAIwAwnpAACUAwvfAwqVAACGAwsnAAIuAwurAAIqAABsAAG0Aw-fAwzpAACUAw1JAAHGAw3LAAI6Aw5TAAI8Aw7VAACGAw9XAAGWAAAqAAGoAxBRAAAKAxHTAxElAAAsAxGFAAH8AAACAxZHAxYFAxLlAACIAxXLAxOXAAIMAxQVAACGAxSnAAH-AxUpAACUAxWrAAH6AABsAADkAAACAABgAyYPAx_DAxebAAAEAxgRAAAKAxilAACIAxkFAAEsAxyHAxnTAAF4AxpXAAGIAxrVAACGAxtnAAI2AxvpAACUAxxrAAI0AABsAx-fAx1LAAI-Ax3XAAGWAx5JAABCAx7TAAI8Ax9VAACGAAAqAADyAyBlAACIAyDbAAAEAyXFAyGRAAAKAyWHAyJXAAIMAyLTAAH8AyNVAACGAyPnAAH-AyRpAACUAyVLAyUrAAH6AABsAAA2AAA8AACOAyaRAAAKAyeDAydlAACIAAByAyglAACIAAByAz9bAzSDAyljAABOAynPAAAEAy9RAyqlAABQAy8TAytFAAAIAyvnAAC2Ay7XAyypAACyAy0HAAG-Ay2JAAG8Ay4LAAHMAy6rAAC4AACeAABAAAA-AzRlAzAFAAC6AzCTAAAsAzQnAzPrAzGHAAESAzIXAAAyAzKJAAEUAzMLAAEQAzOVAAAuAAAqAAEGAAEEAAByAzUjAABOAzWPAAAEAzqRAzZlAABQAzpTAzcnAAC2AzoHAznFAzmLAzlXAzkVAzjJAAAqAAA6AAA4AABAAAA2AACOAAA8AAA-Az8lAztTAAAsAz7HAz6LAz5FAz4nAz3rAz2pAz1JAACeAABSAAEAAAEGAAEEAAACAADkAABgAAByA05DA0aPA0BjAAAcA0FRA0ElAABQAAAeA0ZlA0IHAAAwA0KFAACKA0YnA0NLAAA0A0PTAAAsA0XrA0SXAAAyA0UJAABKA0WVAAAuAAAqAAAmAAAkAAAeA00jA0zRA0eFAAE8A0glAABQA0yTA0jHAAHEA0xXA0mpAACyA0wVA0pJAAHCA0rLAAHOA0tnAAC2A0vrAAC4AACeAAB8AAHuAAB4AAAQA04RA03lAABQAAAeAAAQA1VPA08jAAAcA1UlA0_RAABQA1THA1SFA1RpA1ETAAAsA1GfAADSA1QLA1PnA1KXAAAyA1OJA1NrAACeAACqAABIAACoAADaAAAgAAAUAADYAAAeA1tRA1YlAABQA1sjA1rTA1cfAAC8A1qHA1pXA1oLA1hpAACyA1nFA1mJA1lVAAAqAAB8AABIAAAUAAFcAAFaAAB2AAB4AAAeAAAQA4ajA3dDA1yPAAAcA3CdA2ZbA12FAAAUA14RAAE-A16lAAAeA2KHA19fAAFwA1_pAAAgA2BTAAIsA2DVAAHqA2FXAAIwA2HnAAIuA2JrAAIqAABsA2YfA2NpAAAgA2PJAABIA2RLAAFcA2TTAAIoA2VVAAHqA2XXAAImAAAqAABEA2vRA2cFAAE8A2eHAAHEA2glAABQA2ipAACyA2uTA2tVA2mJAAHCA2oLAAHOA2qnAAC2A2srAAC4AACeAAIYAAHSA3BFA3AHA2zlAAA8A21TAAHgA23XAAHcA25nAAHYA27rAAHWA29pAAFMA2_VAAHeAABsAAEoAABMA3GRA3FFAAE8AAAMA3cbA3bHA3aFA3LlAAA8A3NTAAHgA3ZLA3QXAAHcA3SnAAHYA3UpAAFMA3WrAAHWA3YVAAHeAABsAACSAAAMAACQAAAQA3fPAAAcA37dA36bA3jRAAE-A3nTA3mFAAHsAAACA35HA34FA33LA3slAAAeA3uXAAHoA3wVAAHqA3ynAAAkA30pAAAgA32rAAAmAABsAADkAAACAABgAABeA4ZRA4YbA3_lAABQA4XTA4SLA4NXA4EpAACyA4MFA4LHA4KJA4JVAAAqAAGGAACMAAGmAAAMA4RHA4QnAAC2AAGgAAGIA4WVA4VnAAC2AAGiAADuAAGkAABeAAD0A8MDA6JPA5cbA5BdA4gRAAAQA4ilAABuA4kFAAAUA40HA4nXAAGIA4pTAAF4A4rVAAB8A4tfAAFwA4vnAAI2A4xpAAH0A4zrAAI0AABsA5AfA43LAAFcA45XAAFaA47JAABIA49TAAIyA4_VAAB8AAAqAABEA5HRA5EHAABgA5GlAABQAAGmA5bHA5aFA5LlAAAwA5NTAACgA5ZLA5QnAAHmA5SrAAHiA5UVAADuA5WXAAGIA5YpAAHkAABsAACSAAAMAACQA50FA5flAACKA5zHA5iRAAACA5ydA5lTAACgA5nnAAHmA5prAAHiA5rXAAGIA5xLA5uVAADuA5wpAAHkAABsAAFAAAAeAAFCA6IlA53HAAAwA6HdA56RAABQA6GnA59LAAA0A5_XAAAyA6BJAABKA6DTAAAsA6FVAAAuAAAqAABmAAAMAABGA7dbA60RA6fdA6OlAABQA6eTA6RHAADYA6TFAAAUA6VLAADaA6XnAAC2A6ZpAACyA6bJAABIA6drAAC4AACeAAA-A6hlAABQA6zTA6knAAC2A6yLA6xXA6opAACyA6wFA6vHA6uJA6tVAAAqAAA4AACMAAGmAAAMAABAAAGiAAA-A7KdA7JlA64TAAAsA7InA67HAAB2A7HrA6-FAAAUA7ALAAB0A7CXAAAyA7EJAABIA7GVAAAuAAAqAAEGAAEEAAByA7clA7NTAAAsA7bnA7aLA7ZrA7YFA7XHA7WpA7VJAACeAACMAAEAAACQAAAMAAEGAACSAAEEAAByA71RA7glAABQA70dA7zFA7yTA7lnAAC2A7xHA7wXA7ppAACyA7vJA7uLA7tVAAAqAAA4AAFAAAFEAABAAAFCAAA-AABGAAAeA8LdA8KlA8JFA76TAAAsA8InA8HrA8GHA8FpA8AXAAAyA8EJA8DLAACeAAEqAAEmAAEAAAEoAAEGAAEEAABMAAByAAAQA9OdA8nPA8mbA8RlAABuA8lFA8kHA8VRAAAQA8XXAAHuA8ZTAAHwA8bVAAB8A8dnAAH2A8fpAAH0A8jLA8irAAHyAABsAAA2AAA8AACOAABeA87RA8qlAABQA86FA85HA84TA8vnAAC2A83LA82JA81XA80VAAAqAAA4AABAAAA6AAA2AAA-AAA8AACOA9NlA9MFA8_TAAAsA9LHA9KLA9JnA9IrA9HJA9GpAACeAAEAAABSAAEGAAEEAADkAABgAAACAAByA9sbA9TRA9SlAABQAAH4A9rPA9qlA9pFA9oHA9lLA9knA9jpA9cXAAAyA9iJA9fTAAAsA9hrAACeAAD-AACMAAD4AAD8A9nTAAAsAACSAACQAAAMAAH4AAD0AABeBGHZBAIPA-ndA9ybAAAEA-ODA91FAAEsA-NlA94jAAEIA96HAACAA9-LA99nAAB-AAAaA-MnA-LpA-CRAAAKA-ETAACEA-GXAACCA-IJAABCA-KVAACGAAAqAAAWAAAaAAASA-mjA-RlAAEIA-lFA-kHA-VRAAAKA-XTAAH8A-ZVAACGA-bXAAIMA-dnAAIKA-fpAAIGA-jLA-irAAIIAABsAAFGAAFIAAASAABwA-pbAAAEA_tjA_WDA_BlA-uFAACOA-wHAAA8A_AnA-zRAAByA-1LAAA2A-3TAAA-A-_pA-6JAAA6A-8VAAA4A--XAABAAAAqAAAWAAAaA_VFA_UHA_FRAAACA_HTAACgA_JnAAHYA_TLA_MpAAFMA_OrAAHWA_QVAADuA_SXAAGIAABsAAFGAAFIAAASA_slA_ZRAAByA_bTAAA-A_rFA_qHA_pLA_onA_hVAAA4A_nJA_mpA_lrAACeAADiAADcAABIAADgAADaAADYAAAUAAIEBAHDBAGFBADHA_yRAAACA_0TAACgBACLBABlA_4VAADuBAAJA__nA_-pA_9rAACeAACqAAAgAACoAACiAAAeAACmBAFRAAACAACkAAAOAABwBEGDBCjjBA8bBAlFBAOdAAAUBAiHBARlAAA8BATRAAAIBAVnAAHYBAXpAAFMBAZrAAHWBAhLBAcVAAIUBAeTAAEkBAgXAAISAABsAAFGBAklAACOAAFIBA7lBAodAAAeBAqHAAA8BA6nBAtRAADCBA5pBAwLAAA2BAyVAAEOBA0JAAA6BA2TAAD2BA4XAAEMAAAqAAAWAAAaAAASBBsFBBVdBBSHBBBlAAA8BBDnAAHYBBFTAAH8BBHpAAFMBBJrAAHWBBRLBBMRAAAKBBOVAACGBBQXAAIMAABsAAFGBBUlAACOAAFIBBXlAACOBBrHBBanAAHYBBcpAAFMBBqXBBpLBBoTBBhrAAHWBBnRBBmVBBlJAAAqAAFKAAB8AAAQAAB4AAFGAAB6AAFIBCGdBCFlBBwHAAA8BCEnBCBfBB0TAACEBB2LAAA2BB4XAACCBCApBB7JAAA6BB9RAAAKBB_VAACGAAAqAAAWBCDRAAAKAAGoAAAaAAASBCilBCJHAAA8BChnBCgpBCTfBCOLAAA2BCSRBCRTAAC8AAHwAAAQBCfRBCeTBCdVBCcXBCZLAAA2BCbrAABsAAF-AAFaAAB8AAHwAAAQAAAWAAAaAAASBC9dBCmRAAAKBC8FBCpTAAH8BC7HBCsbAAAUBC6lBC5LBC4nBCxXAACCBC3rBC2JBC1pAACeAAEAAAEeAAEGAAEEAAEiAAA-AAEgAAEKBDnbBDURBDBFAAAIBDTlBDQTBDFHAAG-BDPnBDOpBDNVBDMXBDLrAABsAAF-AAGAAAHUAAAWAAAaBDSHAAG-AAFsAAASBDmFBDlHBDYTAAEkBDklBDjLBDinBDhrBDgJBDfpAACeAAEAAAEeAAEGAAEEAAEiAAA-AAEgAAEKBEFRBEEFBEDlBD6TBDtfAAC8BD5HBD4pBD3JBD2LBD1VBD0XAAAqAAFaAAB8AAFiAACiAAAgAAFkBECHBEBfBEApBD_VAAIOAAB8AAAgAAIyAAFsAAAeAAAOAAAQBGGjBEpdBEKRAAAKBEQTBENlAACEBEPFAAH8AAACBEoHBEnFBEWbBEVlAAAeAAFYBEmLBEllBEknBEbXAACCBEjrBEeVAACGBEipBEhJAACeAABSAADmAADsAADqAAFYAADkAAACAABgBFlbBFGRBFBTBEulAAD2BEwnAADCBFAFBE_HBE-VBE1pAAC-BE9LBE4fAAC8BE8JBE7XAAAqAAFUAAFKAAFGAAFWAAFIAAASBFFlBFEnAADCAAF0AAFYBFSTBFJlAAD2BFRFBFQHBFPVBFOpAAIQAADmAAFWAABgAAACBFklBFjHBFiFBFhLBFgnBFZVAAEOBFfpBFerBFdJAACeAABSAADsAADmAADqAADkAAACAABgAAFYBGFRBGElBGDFBF4TBFrfAAC8BF3HBF2pBF1LBF0JBFzVBFyXAAAqAAFaAAB8AABIAAFcAADcAAFwBGCHBGBLBGApBF_fBF-VAAIOAAB8AAIyAADcAAF2AAF4AAAUAAIEAAAQAABwBJldBICbBHHPBGkjBGNlAAAeBGjFBGQDAAAUBGiHBGTRAAAQBGVTAAHwBGXXAAHuBGZVAAB8BGbnAAAkBGdpAAAgBGhLBGgrAAAmAABsAAFGAAFIAAASBHGDBGtHBGoFAAAUBGqRAAAQBGslAAB2AAASBGvFAAAUBHFlBG2LBGzTAAB4BG1nAAB0AAAaBHEnBHDpBG6XAAB6BG8RAAAQBG-TAAB4BHAJAABIBHCVAAB8AAAqAAAWAAAaAAASAABwBHpDBHOjBHLFAAAUBHNlAAAeAAASBHUHBHRRAADYBHTFAAAUAAEKBHoRBHnlBHYFAAAUBHmTBHlnBHcLAAB0BHkpBHjVBHiXBHhrAABsAAF-AAGAAAHUAAAWAAAaAAFsAAFIAAEgBIBjBHslAAAeBIAFBH_HBHwnAAAkBH-TBH9RBH8LBH1rAAAmBH7VBH6JBH5XAAAqAAFUAAFKAAFWAAFGAADqAAFYAAFIAAASAABwBIyPBIxjBIwDBIblBIIFAACOBIKHAAA8BIanBINRAAByBIPLAAA2BIRTAAA-BIZpBIUXAABABIWJAAA6BIYVAAA4AAAqAAAWAAAaBIvHBIuFBIfRAAACBIhTAACgBIjnAAHYBItLBImpAAFMBIorAAHWBIqVAADuBIsXAAGIAABsAAFGAAASAAFIAABeAABOBJkjBJjDBJMFBI3lAACOBJLHBI6nAAHYBJKRBI9pAAFMBJJLBJArAAHWBJIJBJHTBJGVBJFXAAAqAAFeAAFgAADWAAFKAAFGAAG4AAFIBJQHBJPlAAA8AAASBJilBJhRBJgnBJfpBJWLAAA2BJeVBJdTBJcXBJbrAABsAAF-AAIWAAHSAAIYAAAWAAAaAABMAAASAABeAABOBK5jBJyDBJtPBJslBJrFAACOAAAMAACIBJxFBJwlAACOAACIAAAMBKMPBKLlBKKbBJ3RAAByBKJFBJ6TAAA-BKIHBKHLBKGnBJ_VAAA4BKFJBKEpBKDrAACeAACaAACUAACMAACYAACSAACQAAAMAABeAACIBK4bBK3RBK2lBK1FBKoHBKjLBKiVBKVfAADyBKhJBKaTBKZXAAAqAAGEBKgnBKfpBKerAACeAAFyAACUAAF0AACMAAGGBKnVBKmfAADyAAEYAADuBK0TBKzVBKyXBKxpBKwnBKvrAABsAAF-AAGCAACUAAGIAAGGAAF4AAAMAACIAAD0AABeBMBbBMADBLXPBLWFBLRHBLARAAACBLCTAACgBLQLBLPlBLGVAADuBLOJBLNnBLMpBLLrAACeAACaAACUAACYAACMAACIAACSBLVlBLURAAACAACQAACIAAAMBL_RBL-FBL9lBLwHBLtLBLefAAEaBLsJBLlTBLkVBLjXAAAqAAF6AAF8BLrnBLqpBLprAACeAAFmAACUAAFoAACMBLvfAAEaAAEYBL8TBL7VBL6XBL5pBL4nBL3rAABsAAF-AAGCAACUAAGAAAF8AAFsAACIAAAMAAEcAABwAABOBbchBVVZBO4dBNDjBMkPBMJbAABOBMLRAAEcBMjFBMODAAE0BMQTAAICBMiHBMTlAACIBMVXAAIABMhJBMYVAAF8BMgLBMbnAAH-BMdpAACUBMfrAAH6AABsAACwAABcAACuAAAGBNCDBMnbAABOBMpFAAE0BMtHBMsRAAHIAAAGBNBRBNATBM_XBMyLAAHQBM-VBM1lAACIBM3JAAHGBM5nAACYBM7pAACUBM9rAACaAACeAABUAABYAABWAAAGAAAABOdPBN8DBNLbBNIRAAAQBNKFAAAUAAAGBNlRBNiTBNPHAABgBNRFAAACBNTLAADkBNhXBNgVBNXlAACIBNZJAABSBNbnAACYBNdpAACUBNfrAACaAACeAABUAABYBNkHAABgAAGUBN7HBN6FBNpTAACgBN5LBNslAACIBNuXAAGIBN4JBNxVAADuBNznAAH-BN1pAACUBN3rAAH6AABsAABcAACwAAAGAACuBOURBN_bAAAQBOBlAACIBOTFBOSHBOFnAACYBORLBOQTBOJrAACaBOPJBOOVBONXAAAqAAEuAAEwAAA6AAEyAAA2AAA8AACOBOcFBOXlAACIBObHBOanAAH-AADKAAA8AAAGBO3DBOglAACIBO2RBO1FBO0HBOlbAAAUBOnnAACYBOzTBOqrAACaBOyJBOxLBOwVBOvXAAAqAABAAAA4AAE2AAE6AAA-AAE4AAHAAAByAAAABRsbBRBPBP4RBPVDBO-jAABOBPAFAAACBPCHAABgBPUTBPTXBPGLAADkBPSVBPJlAADWBPLJAABSBPNnAAG4BPPpAAFeBPRrAAG6AACeAABUAABYAABWBPXjAABOBPllBPiHBPbVAAFgBPhFBPefAADSBPgtAAG2AAIiAABUBPkTAADWAAGUBP3HBP2FBP1VBPqfAAGoBP0XBPzTBPyJBPvLAAAqBPxnAAG4AAA2AAA6AAEyAAGqAAEwAACOAAA8BQSDBQRFBQQHBP9lAAC6BP_jAABOBQBTAACgBQPLBQEXAAGIBQOJBQHVAADuBQJnAAIgBQLpAAIeBQNrAAIcAABsAABcAACwAACuAAAGBQUjAABOBQqlBQpHBQoFBQZVAAFgBQnLBQmtBQlJBQkpBQfTAADWBQjnBQirAACeAADMAADKAADGAACsAADIAADOAAAGAACuBRAFBQ_HBQ-VBQ9JBQ4LBQ3TBQ0XBQzpAAFeAADGBQ2fAAIaAAGqAAEyBQ8TBQ7fAAIaAADQAACwAAA6AAEwAAA8AAAGBRDjAABOBRrDBRYlBRHFAAC6BRJHAAESBRXRBRWTBRVXBRUVBRTnBRSpBRRrAABsAAGOAAHaAAGSAABUAABYAABWAAAGBRqFBRpHBRoRBRdnAAIgBRnTBRmLBRlXBRkJBRjVAAAqAAA4AAE6AABAAAE2AAA-AAByAAE4AAHAAAAABUKPBTHDBSejBSHRBRyHAABgBSGTBR1FAAACBR3LAADkBR5lAAA-BSFXBR8nAAEEBR-rAAEGBSEVBSBJAABSBSDpAAEAAACeAABUAABYAAGUBSdHBScFBSLlAAA8BSNTAACgBSbLBSQnAAHYBSSpAAFMBSUrAAHWBSWXAAGIBSaJBSZVAADuAABsAABcAACwAAAGAACuBS0RBShHAABgBSjFAAACBSzTBSmLAADkBSyXBSxVBSwlBSvnBSupBStrAABsAAAmAAAgAAAkAAAeAABUAABYAABWBTGHBS3TAAF4BTFFBTELBTDlBTCJBTBnBTApBS_rAACeAACqAAAgAACoAACsAAAeAACwAAAGAACuBThjBTgRBTdTBTMlAAA-BTOnAAEEBTcXBTbLBTSrAAEGBTaFBTZHBTYJBTXVAAAqAAGuAABIAAB2AAAUAAB0AAGwBTflAAByAAGyAADUBT1HBT0RBTzlBTyFBTnfAADSBTxLBTwJBTvVBTuTBTtXAAAqAAIkAAI4AAGuAABIAAFcAAAUAAAeAADUBUJFBUIRBUHlBUGfBUFVBUEXBUDpBUCTBUBnBUArAABsAAIqAAIuAAGUAAAgAAGQAAGuAAFwAAAeAACuAAAUBVUDBUzjBUyFBUtHBUQlAAA8BUiLBUTnAAHYBUhXBUWpAAFMBUYrAAHWBUgRBUfTBUeJBUdVAAAqAAB8AAGMAAB4AAAQAAB6BUsRBUlnAAHYBUrXBUqVBUppAAFMAAGcAAB8AAB6AAAQBUxRBUwlAACOAAGeAAAQAAHKBVTlBVSRBVRFBVEHBU5fAADSBVDLBVCTBVBXBVAJBU_VAAAqAAB8AAGMAAFaAAIyAAGKBVQTBVPXBVOVBVNpBVMnBVLrAABsAAGOAAGSAAAgAAB8AAGQAAGUAAHKAAAQAAAeAAAABY9dBXSbBWTjBV0PBVbRAAAQBVzFBVeDAAAUBVgTAAHwBVyHBVjXAAHuBVlVAAB8BVxJBVwLBVplAAAeBVrnAAAkBVtpAAAgBVvrAAAmAABsAACwAABcAACuAAAGBWSDBV3FAAAUBV9HBV6lAAAeBV8RAADYAAAGBWRRBWQTBWBLAADaBWPXBWOVBWFlAAAeBWHJAABIBWJnAACoBWLpAAAgBWNrAACqAACeAABUAABYAABWAAAGAAAABW1PBWaDBWXRAAAQBWZFAAAUAAAGBWcRAAAQBW0FBWfTAAHwBWzHBWiVAAB8BWylBWlXAAHuBWxLBWwJBWvtBWunBWtpBWsrAACeAADMAADGAADKAADIAABcAACwAAEwAACuAAAGBXRDBW8HBW5RAADYBW7lAAB2AAByBW-FAAAUBXQRBXPlBXOTBXNXBXELAADaBXMVBXLnBXKpBXJrAABsAAGOAAHaAAGSAABUAABYAABWAAE4AAAGAAAABYGjBYFPBYEDBXtRBXYHAABgBXaFAAACBXsTBXdLAADkBXflAAA-BXrXBXqVBXjnAAEEBXlrAAEGBXnJAABSBXppAAEAAACeAABUAABYAABWBYDHBXwTAAF4BYCFBXzlAAA8BYBLBX2nAAHYBX4pAAFMBX6rAAHWBX8XAAGIBYAJBX_VAADuAABsAABcAACwAAAGAACuAABeAAAEBYiFBYNRBYMDBYLPAAACAAAEAABeBYhPBYgDBYRTAACgBYfHBYelBYdLBYcJBYbpBYanBYZrAACeAADEAADCAAC-AACsAACwAAD2AACuAABeAAAEBY8DBY7PBYoHBYnRAABgAAAGBY6RBY5lBY4TBYtLAADkBY3VBY2XBY1nBY0pBYzrAABsAABoAABiAABmAABYAABUAABWAABGAAAGAAAEAABeBbNbBaKDBaJFBZmjBZfHBZGPBZFRAAACAAAKBZIlAAA8BZcLBZLnAAHYBZNfAAEaBZbTBZaXBZRpAAFMBZTrAAHWBZZJBZYRBZXVAAAqAACGAAAKAACMAACCAACEBZefAAEaAAEYBZlRBZiPAAACBZklAACOAAGmAAAKBZqPBZpRAAACAAAKBaIlBaHRBZ6HBZvfAAEaBZ5LBZ4TBZ3JBZ2VBZ1XAAAqAAGWAACGAACMAAI8AAEYBaGTBaFVBaEXBaDnBaCpBaBrAABsAAGOAAIGAAGSAAGQAACGAAGUAAAKAAEIAAAMBbMPBapjBaoRBajTBaQlAAA-BaSnAAEEBaiXBahVBaWfAAG0BagLBaZrAAEGBafFBaeHBadJAAAqAACMAAGmAAAMAAEYAACGAACCBanFBamlAAByAACEAAAMAAAKBbLRBbKlBbJFBa6HBavfAAGoBa5LBa4JBa3VBa2TBa1XAAAqAAGWAAI8AACGAACMAAEYBbIVBbHTBbGXBbFpBbAfAAG0BbEnBbDrAABsAAIqAAIuAAD4AAGQAAGUAACGAAAMAAH4AAAKAAAABbbPBbaDBbVjBbURBbTFAAACAAAMAAAKBbZFBbYRAAACAAAKAAAMAABeAAAEBe6DBdLjBcUFBbhlAACOBcTRBbkPAAACBb8dBbnbAAAUBb7HBbqnAAHYBbspAAFMBb6XBb5LBb4ZBbxrAAHWBb3JBb2TBb1VAAAqAAAuAAAsAAFKAAAEAAFGAAAyAAFIBcSZBcRHBcQbBcBnAAHYBcPLBcEpAAFMBcOXBcHrAAHWBcNJBcMTBcLVAAAqAAAuAAAsAAFKAAAyAAFGAABuAAFIAACIAABQBdKRBcZPBcYlAAByAAASBczdBcgHBcdbAADYBcflAAA8AAASBcylBcjbAAAeBcxXBcwVBcvTBcunBctpBcqLAAA2BcsrAABsAAF-AAAWAAAaAABWAABUAABYAAASBdJZBdIbBdHlBc4HAAA8BdGXBdFnBc8LAAA2BdETBdDVBdCpBdBrAABsAAF-AAAWAABUAABWAAAaAABYAAASAAHKAAAMAAAGBe5PBeCdBdnRBdQbAAAQBdSFAAACBdUHAABgBdmlBdlZBdkXBdjTBdaLAADkBdiVBdhnBdgpBdfrAABsAAF-AAAWAAAaAABUAABWAABYAABOAAASBdrbBdqFAAAUAAAGBeBFBeAlBd_HBdwTAACgBd-ZBd9LBd0XAAGIBd8JBd7pBd6nBd5rAACeAAC4AAC2AACyAABcAACwAABOAACuAABQAAAGBe0ZBebRBeGFAAACBeabBeJHAABgBeZlBeYTBeXXBeOLAADkBeWVBeVnBeUpBeTrAABsAAF-AAAWAAAaAABUAABYAABWAAASAAAOBezbBeyFBexHBegTAACgBewlBevLBekXAAGIBeuJBetpBeoVAADuBesnBerrAACeAAC4AAC2AACyAABcAACwAAAsAACuAAAGAAE-Be4RBe3FAAACAAAMAAAKAAAcBgePBgdjBfqdBfTRBfAbAAAQBfClAAByBfSFBfRHBfGnAAEEBfQLBfPJBfOTBfNXBfMVAAAqAAAuAAAyAAAsAAFKAAFGAAFIAAASBfplBfWbAAAeBfoFBfZTAAA-BfnHBfmLBflJBfknBffXAABABfjpBfirAACeAAC4AACyAAC2AACsAACwAACuAAAGAABQBgGRBftlAAByBgFZBgEbBgDFBgCHBgBTBf0nAAEEBf2fAAGoBgALBf_XBf6rAAEGBf-JBf9VAAAqAAAuAAFKAAAyAAFGAAAsAAFIAAASAAIEAACIBgcZBgbbBgalBgZFBgYHBgNTAAA-BgXLBgWJBgVnBgUpBgTrAACeAAC4AACyAAC2AACsAACwAACuAAAGAABQAADUAAAKAABwAAAA"⟩


end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

def strictTriangles : List (StrictTriangle 11) := [(2, 4, 7), (2, 4, 8), (2, 4, 10), (2, 5, 7), (2, 5, 8), (2, 5, 10), (2, 6, 9), (2, 6, 10), (3, 4, 7), (3, 4, 8), (3, 4, 10), (3, 5, 7), (3, 5, 8), (3, 5, 10), (3, 6, 9), (3, 6, 10)]

private theorem checkedTriangles : checkStrictTriangles 11 rows strictTriangles = true := by
  decide +kernel

private theorem checkedWeights : weights.all (checkRosterWeight strictTriangles) = true := by
  decide +kernel

theorem weights_checked : checkEdgeWeightBank 11 rows weights = true :=
  checkEdgeWeightBank_of_roster checkedTriangles checkedWeights

#print axioms weights_checked

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_000 : witnesses000.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses000.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_001 : witnesses001.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses001.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_002 : witnesses002.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses002.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_000
#print axioms checked_001
#print axioms checked_002

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_003 : witnesses003.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses003.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_004 : witnesses004.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses004.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_005 : witnesses005.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses005.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_003
#print axioms checked_004
#print axioms checked_005

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_006 : witnesses006.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses006.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_007 : witnesses007.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses007.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_008 : witnesses008.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses008.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_006
#print axioms checked_007
#print axioms checked_008

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_009 : witnesses009.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses009.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_010 : witnesses010.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses010.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_011 : witnesses011.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses011.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_009
#print axioms checked_010
#print axioms checked_011

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_012 : witnesses012.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses012.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_013 : witnesses013.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses013.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_014 : witnesses014.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses014.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_012
#print axioms checked_013
#print axioms checked_014

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_015 : witnesses015.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses015.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_016 : witnesses016.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses016.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_017 : witnesses017.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses017.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_015
#print axioms checked_016
#print axioms checked_017

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_018 : witnesses018.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses018.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_019 : witnesses019.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses019.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_020 : witnesses020.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses020.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_018
#print axioms checked_019
#print axioms checked_020

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_021 : witnesses021.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses021.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_022 : witnesses022.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses022.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_023 : witnesses023.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses023.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_021
#print axioms checked_022
#print axioms checked_023

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_024 : witnesses024.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses024.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_025 : witnesses025.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses025.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_026 : witnesses026.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses026.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_024
#print axioms checked_025
#print axioms checked_026

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_027 : witnesses027.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses027.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_028 : witnesses028.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses028.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_029 : witnesses029.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses029.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_027
#print axioms checked_028
#print axioms checked_029

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_030 : witnesses030.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses030.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_031 : witnesses031.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses031.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_032 : witnesses032.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses032.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_030
#print axioms checked_031
#print axioms checked_032

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_033 : witnesses033.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses033.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_034 : witnesses034.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses034.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_035 : witnesses035.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses035.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_033
#print axioms checked_034
#print axioms checked_035

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem checked_036 : witnesses036.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses036.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_037 : witnesses037.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses037.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

theorem checked_038 : witnesses038.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  have reflected : witnesses038.all (checkFirstCoverBlockerWithEdgeWeightBank originalOrder facets weights) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro blocker listed
  exact checkFirstCoverBlockerWithEdgeWeightBank_sound originalOrder facets weights blocker
    weights_checked (List.all_eq_true.mp reflected blocker listed)

#print axioms checked_036
#print axioms checked_037
#print axioms checked_038

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem all_fixed_blockers :
    fixedBlockers.all (FirstCoverCocycleBlocker.check originalOrder facets) = true := by
  simp only [fixedBlockers, List.all_append, Bool.true_and, checked_000, checked_001, checked_002, checked_003, checked_004, checked_005, checked_006, checked_007, checked_008, checked_009, checked_010, checked_011, checked_012, checked_013, checked_014, checked_015, checked_016, checked_017, checked_018, checked_019, checked_020, checked_021, checked_022, checked_023, checked_024, checked_025, checked_026, checked_027, checked_028, checked_029, checked_030, checked_031, checked_032, checked_033, checked_034, checked_035, checked_036, checked_037, checked_038]

#print axioms all_fixed_blockers

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

namespace FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167

open Topology HomologyRowCertificate
open R865FirstLossMixedThreeRoofPilot.PureTree
set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem support_exact :
    cert.blockers.map FirstCoverCocycleBlocker.support = fixedMasks := by
  decide +kernel

theorem denies_at_original_order (actual : StrictOrder 11 rows) :
    ¬ HasFirstMixedCocycleColouring (CategoryOrder actual) := by
  have identified : actual = originalOrder := Subsingleton.elim _ _
  subst actual
  apply R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert
    (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · have same : maskClauses cert.facets.length fixedMasks =
          cert.blockers.map (PackedFirstMixedCocycleCertificate.supportedFacets cert.facets.length) := by
      rw [← support_exact]
      simp only [maskClauses, Array.map_map, Function.comp_def] <;> rfl
    exact same ▸ MaskForcesClause.empty_colour_forces forces_000000

#print axioms support_exact
#print axioms denies_at_original_order

end FiniteTopology.R865OriginalElevenRoofFour.Mixed.Model09167
