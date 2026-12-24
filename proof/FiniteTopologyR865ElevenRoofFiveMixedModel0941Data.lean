module

public import FiniteTopologyR865FirstLossDecodedSemantic
public import FiniteTopologyR865MixedEdgeWeightBank

@[expose] public section

namespace FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0941

open Topology HomologyRowCertificate

set_option maxRecDepth 55000
set_option maxHeartbeats 0

def rows : Rows := [1216, 1984, 1984, 1952, 2016, 1792, 0, 0, 0, 0, 0]

def facets : List Nat := [65, 66, 68, 80, 129, 130, 132, 136, 144, 258, 260, 296, 304, 514, 516, 552, 560, 1025, 1026, 1028, 1064, 1072]

def originalOrder : StrictOrder 11 rows := orderCheck_sound (by decide +kernel)

def weights : List (List Nat) := [[65], [66], [40, 272, 288, 528, 544, 1040, 1056], [130], [68], [258], [132], [129], [260], [514], [516]]

def witnesses000 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨51, ⟨[(0,6), (1,6), (0,7), (1,7)], [65]⟩⟩,
  .edge ⟨102, ⟨[(1,6), (2,6), (1,7), (2,7)], [66]⟩⟩,
  .edge ⟨6348, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6297, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6528, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨85, ⟨[(0,6), (2,6), (0,7), (2,7)], [65]⟩⟩,
  .edge ⟨281, ⟨[(0,6), (4,6), (0,7), (4,7)], [65]⟩⟩,
  .edge ⟨1632, ⟨[(1,7), (2,7), (1,8), (2,8)], [130]⟩⟩
]

def witnesses001 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1866, ⟨[(1,6), (4,6), (2,7), (4,7), (1,8), (2,8)], [66]⟩⟩,
  .edge ⟨7488, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨332, ⟨[(2,6), (4,6), (2,7), (4,7)], [68]⟩⟩,
  .edge ⟨67968, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68928, ⟨[(3,5), (4,5), (2,7), (4,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68620, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨26112, ⟨[(1,8), (2,8), (1,9), (2,9)], [258]⟩⟩,
  .edge ⟨68384, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses002 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨67737, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68106, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨5414, ⟨[(1,6), (2,6), (1,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31321, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27328, ⟨[(2,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨43520, ⟨[(1,8), (3,8), (1,9), (3,9)], [258]⟩⟩,
  .edge ⟨37068, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4618, ⟨[(1,6), (4,6), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses003 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29196, ⟨[(2,6), (4,6), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3238, ⟨[(1,6), (2,6), (1,7), (3,7), (2,8), (3,8)], [66]⟩⟩,
  .edge ⟨53568, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨445008, ⟨[(0,7), (2,7), (1,8), (3,8), (2,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨24672, ⟨[(1,7), (2,7), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨37536, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨53856, ⟨[(3,5), (4,5), (1,7), (2,7), (1,8), (4,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨115008, ⟨[(3,5), (4,5), (2,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses004 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨76806, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨3264, ⟨[(2,7), (3,7), (2,8), (3,8)], [132]⟩⟩,
  .edge ⟨98688, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2130304, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24876, ⟨[(2,6), (4,6), (1,7), (4,7), (1,9), (2,9)], [68]⟩⟩,
  .edge ⟨41120, ⟨[(1,7), (3,7), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨78854, ⟨[(1,6), (2,6), (2,8), (4,8), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨1542, ⟨[(1,6), (2,6), (1,8), (2,8)], [66]⟩⟩
]

def witnesses005 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨49344, ⟨[(2,7), (3,7), (2,9), (3,9)], [132]⟩⟩,
  .edge ⟨24582, ⟨[(1,6), (2,6), (1,9), (2,9)], [66]⟩⟩,
  .edge ⟨2720, ⟨[(1,7), (3,7), (1,8), (3,8)], [130]⟩⟩,
  .edge ⟨84160, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨76288, ⟨[(3,5), (4,5), (1,8), (3,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨114982, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨54272, ⟨[(3,5), (4,5), (2,8), (4,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨106784, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses006 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053056, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29504, ⟨[(2,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052825, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1077952, ⟨[(3,5), (4,5), (2,7), (3,7), (1,8), (4,8), (1,9), (2,9)], [132]⟩⟩,
  .edge ⟨29273, ⟨[(0,6), (4,6), (0,7), (2,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨78336, ⟨[(1,8), (4,8), (1,9), (4,9)], [258]⟩⟩,
  .edge ⟨1114496, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨82240, ⟨[(2,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses007 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1053888, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨5209, ⟨[(0,6), (4,6), (0,7), (2,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨87040, ⟨[(2,8), (4,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨6944, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4934, ⟨[(1,6), (2,6), (2,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨74016, ⟨[(1,7), (4,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75584, ⟨[(2,7), (4,7), (1,8), (2,8), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨98457, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses008 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨42688, ⟨[(2,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [132]⟩⟩,
  .edge ⟨53542, ⟨[(3,5), (4,5), (1,6), (2,6), (1,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3146112, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394832, ⟨[(0,7), (2,7), (1,8), (2,8), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2277381, ⟨[(3,5), (4,5), (0,6), (2,6), (2,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1228805, ⟨[(0,6), (2,6), (2,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨53260, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395081, ⟨[(0,6), (4,6), (2,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩
]

def witnesses009 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1228854, ⟨[(1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (3,10)], [66]⟩⟩,
  .edge ⟨2277430, ⟨[(3,5), (4,5), (1,6), (2,6), (0,7), (1,7), (2,9), (3,9), (0,10), (4,10)], [66]⟩⟩,
  .edge ⟨2408454, ⟨[(3,5), (4,5), (1,6), (2,6), (2,9), (3,9), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨1359878, ⟨[(1,6), (2,6), (2,9), (3,9), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨84992, ⟨[(3,5), (4,5), (2,8), (3,8), (2,9), (4,9)], [260]⟩⟩,
  .edge ⟨114700, ⟨[(3,5), (4,5), (2,6), (4,6), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4896, ⟨[(1,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393513, ⟨[(0,6), (4,6), (1,7), (4,7), (0,10), (1,10)], [65]⟩⟩
]

def witnesses010 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393264, ⟨[(0,7), (1,7), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨2277456, ⟨[(3,5), (4,5), (0,7), (2,7), (2,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1228880, ⟨[(0,7), (2,7), (2,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨51718, ⟨[(1,6), (2,6), (1,8), (3,8), (2,9), (3,9)], [66]⟩⟩,
  .edge ⟨84486, ⟨[(3,5), (4,5), (1,6), (2,6), (1,8), (3,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨81932, ⟨[(2,6), (4,6), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1619, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨5440, ⟨[(2,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses011 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨52224, ⟨[(2,8), (3,8), (2,9), (3,9)], [260]⟩⟩,
  .edge ⟨30892, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨6931, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨393219, ⟨[(0,6), (1,6), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨793408, ⟨[(3,5), (4,5), (2,7), (4,7), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨679984, ⟨[(0,7), (1,7), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨655365, ⟨[(0,6), (2,6), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨655440, ⟨[(0,7), (2,7), (0,10), (2,10)], [129]⟩⟩
]

def witnesses012 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨417797, ⟨[(0,6), (2,6), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨400144, ⟨[(3,5), (4,5), (0,7), (4,7), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨24629, ⟨[(0,6), (2,6), (0,7), (1,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨811008, ⟨[(1,9), (2,9), (1,10), (2,10)], [514]⟩⟩,
  .edge ⟨662339, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (4,7), (1,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27808, ⟨[(1,7), (3,7), (2,8), (3,8), (1,9), (2,9)], [130]⟩⟩,
  .edge ⟨106506, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨7180, ⟨[(3,5), (4,5), (2,6), (4,6), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses013 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨5132, ⟨[(2,6), (4,6), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3221, ⟨[(0,6), (2,6), (0,7), (3,7), (2,8), (3,8)], [65]⟩⟩,
  .edge ⟨298, ⟨[(1,6), (4,6), (1,7), (4,7)], [66]⟩⟩,
  .edge ⟨1359968, ⟨[(1,7), (2,7), (2,9), (3,9), (1,10), (3,10)], [130]⟩⟩,
  .edge ⟨73738, ⟨[(1,6), (4,6), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2099584, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2954, ⟨[(1,6), (4,6), (3,7), (4,7), (1,8), (3,8)], [66]⟩⟩,
  .edge ⟨41354, ⟨[(1,6), (4,6), (3,7), (4,7), (1,9), (3,9)], [66]⟩⟩
]

def witnesses014 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨393498, ⟨[(1,6), (4,6), (0,7), (4,7), (0,10), (1,10)], [66]⟩⟩,
  .edge ⟨2408544, ⟨[(3,5), (4,5), (1,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [130]⟩⟩,
  .edge ⟨51808, ⟨[(1,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨438544, ⟨[(3,5), (4,5), (0,7), (4,7), (1,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨45331, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨699395, ⟨[(0,6), (1,6), (2,8), (3,8), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨786528, ⟨[(1,7), (2,7), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨662800, ⟨[(3,5), (4,5), (0,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses015 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨830464, ⟨[(2,8), (3,8), (1,9), (3,9), (1,10), (2,10)], [260]⟩⟩,
  .edge ⟨393317, ⟨[(0,6), (2,6), (1,7), (2,7), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨4716, ⟨[(2,6), (4,6), (1,7), (2,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨86624, ⟨[(1,7), (2,7), (1,8), (4,8), (2,9), (4,9)], [130]⟩⟩,
  .edge ⟨787968, ⟨[(1,8), (2,8), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨45344, ⟨[(3,5), (4,5), (1,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨708899, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨708880, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses016 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨839968, ⟨[(3,5), (4,5), (1,7), (4,7), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨394757, ⟨[(0,6), (2,6), (1,8), (2,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨707075, ⟨[(0,6), (1,6), (1,8), (3,8), (2,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨838144, ⟨[(1,8), (3,8), (2,9), (3,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨2433024, ⟨[(1,9), (4,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨78944, ⟨[(1,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨73836, ⟨[(2,6), (4,6), (1,7), (2,7), (1,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116234, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses017 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨75936, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨662819, ⟨[(3,5), (4,5), (0,6), (1,6), (1,7), (4,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793888, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨417872, ⟨[(0,7), (2,7), (1,9), (2,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨98508, ⟨[(3,5), (4,5), (2,6), (4,6), (2,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨854540, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1313280, ⟨[(1,8), (3,8), (1,10), (3,10)], [258]⟩⟩,
  .edge ⟨2361856, ⟨[(3,5), (4,5), (1,8), (3,8), (1,10), (4,10)], [258]⟩⟩
]

def witnesses018 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1351680, ⟨[(1,9), (3,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨786438, ⟨[(1,6), (2,6), (1,10), (2,10)], [66]⟩⟩,
  .edge ⟨32032, ⟨[(3,5), (4,5), (1,7), (4,7), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨41158, ⟨[(1,6), (2,6), (2,7), (3,7), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨38080, ⟨[(3,5), (4,5), (2,7), (3,7), (2,8), (4,8)], [132]⟩⟩,
  .edge ⟨37574, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,8), (4,8)], [66]⟩⟩,
  .edge ⟨86534, ⟨[(1,6), (2,6), (1,8), (4,8), (2,9), (4,9)], [66]⟩⟩,
  .edge ⟨2758, ⟨[(1,6), (2,6), (2,7), (3,7), (1,8), (3,8)], [66]⟩⟩
]

def witnesses019 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1313798, ⟨[(1,6), (2,6), (2,8), (3,8), (1,10), (3,10)], [66]⟩⟩,
  .edge ⟨2362374, ⟨[(3,5), (4,5), (1,6), (2,6), (2,8), (3,8), (1,10), (4,10)], [66]⟩⟩,
  .edge ⟨45066, ⟨[(3,5), (4,5), (1,6), (4,6), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨116512, ⟨[(3,5), (4,5), (1,7), (4,7), (1,8), (2,8), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨75974, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (3,7), (1,9), (4,9)], [66]⟩⟩,
  .edge ⟨44038, ⟨[(1,6), (2,6), (2,8), (3,8), (1,9), (3,9)], [66]⟩⟩,
  .edge ⟨6314, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1052842, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses020 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨3145898, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨839690, ⟨[(3,5), (4,5), (1,6), (4,6), (2,9), (3,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨708666, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨708617, ⟨[(3,5), (4,5), (0,6), (4,6), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228549, ⟨[(0,6), (2,6), (2,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1184069, ⟨[(3,5), (4,5), (0,6), (2,6), (2,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2228496, ⟨[(0,7), (4,7), (0,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1184016, ⟨[(3,5), (4,5), (0,7), (4,7), (0,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses021 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1384448, ⟨[(3,5), (4,5), (1,9), (4,9), (1,10), (3,10)], [514]⟩⟩,
  .edge ⟨2400256, ⟨[(3,5), (4,5), (1,9), (3,9), (1,10), (4,10)], [514]⟩⟩,
  .edge ⟨1206789, ⟨[(0,6), (2,6), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨1206864, ⟨[(0,7), (2,7), (1,8), (3,8), (1,9), (2,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2384192, ⟨[(2,7), (4,7), (1,9), (2,9), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1339712, ⟨[(3,5), (4,5), (2,7), (4,7), (1,9), (2,9), (1,10), (3,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨793610, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨662537, ⟨[(3,5), (4,5), (0,6), (4,6), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses022 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨662586, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (1,7), (2,8), (3,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655414, ⟨[(1,6), (2,6), (0,7), (1,7), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨418121, ⟨[(0,6), (4,6), (2,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨655689, ⟨[(0,6), (4,6), (2,7), (4,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨399881, ⟨[(3,5), (4,5), (0,6), (4,6), (1,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨53337, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨397833, ⟨[(0,6), (4,6), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨108044, ⟨[(3,5), (4,5), (2,6), (4,6), (1,8), (2,8), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses023 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨53354, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨395036, ⟨[(2,6), (4,6), (0,7), (4,7), (1,8), (2,8), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨655459, ⟨[(0,6), (1,6), (1,7), (2,7), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨42892, ⟨[(2,6), (4,6), (3,7), (4,7), (1,8), (2,8), (1,9), (3,9)], [68]⟩⟩,
  .edge ⟨42645, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (2,8), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨698000, ⟨[(0,7), (3,7), (1,8), (2,8), (1,9), (3,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨5397, ⟨[(0,6), (2,6), (0,7), (4,7), (2,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨398096, ⟨[(0,7), (4,7), (1,8), (4,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses024 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨434320, ⟨[(0,7), (3,7), (1,9), (3,9), (0,10), (1,10)], [129]⟩⟩,
  .edge ⟨3468, ⟨[(2,6), (4,6), (3,7), (4,7), (2,8), (3,8)], [68]⟩⟩,
  .edge ⟨418076, ⟨[(2,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (1,10)], [68]⟩⟩,
  .edge ⟨7274, ⟨[(3,5), (4,5), (1,6), (4,6), (1,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨27285, ⟨[(0,6), (2,6), (0,7), (3,7), (1,8), (3,8), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨114965, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (2,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨682640, ⟨[(0,7), (3,7), (1,8), (3,8), (1,9), (2,9), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨395920, ⟨[(0,7), (3,7), (1,8), (3,8), (0,10), (1,10)], [129]⟩⟩
]

def witnesses025 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨770320, ⟨[(3,5), (4,5), (0,7), (4,7), (2,9), (3,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨655644, ⟨[(2,6), (4,6), (0,7), (4,7), (0,10), (2,10)], [68]⟩⟩,
  .edge ⟨872960, ⟨[(1,8), (4,8), (2,9), (4,9), (1,10), (2,10)], [258]⟩⟩,
  .edge ⟨791052, ⟨[(2,6), (4,6), (1,8), (4,8), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨479749, ⟨[(0,6), (2,6), (1,8), (4,8), (2,9), (4,9), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨82197, ⟨[(0,6), (2,6), (0,7), (4,7), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31509, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (4,7), (1,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29461, ⟨[(0,6), (2,6), (0,7), (4,7), (1,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses026 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨684816, ⟨[(0,7), (4,7), (1,8), (4,8), (1,9), (2,9), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨83731, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (2,8), (2,9), (4,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨476944, ⟨[(0,7), (4,7), (1,8), (2,8), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨868362, ⟨[(1,6), (4,6), (2,9), (4,9), (1,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨475414, ⟨[(1,6), (2,6), (0,7), (4,7), (2,9), (4,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4883, ⟨[(0,6), (1,6), (0,7), (4,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨31754, ⟨[(3,5), (4,5), (1,6), (4,6), (2,8), (3,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨423184, ⟨[(0,7), (4,7), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses027 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨29971, ⟨[(0,6), (1,6), (0,7), (4,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨37248, ⟨[(3,5), (4,5), (3,7), (4,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨68697, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (2,7), (2,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨44128, ⟨[(1,7), (2,7), (2,8), (3,8), (1,9), (3,9)], [130]⟩⟩,
  .edge ⟨679939, ⟨[(0,6), (1,6), (1,9), (2,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨1622016, ⟨[(2,9), (3,9), (2,10), (3,10)], [516]⟩⟩,
  .edge ⟨2670592, ⟨[(3,5), (4,5), (2,9), (3,9), (2,10), (4,10)], [516]⟩⟩,
  .edge ⟨2621452, ⟨[(2,6), (4,6), (2,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses028 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨2624053, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨2230832, ⟨[(3,5), (4,5), (0,7), (1,7), (1,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨1053344, ⟨[(3,5), (4,5), (1,7), (3,7), (1,8), (4,8)], [130]⟩⟩,
  .edge ⟨1575936, ⟨[(2,8), (3,8), (2,10), (3,10)], [260]⟩⟩,
  .edge ⟨399529, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨789664, ⟨[(1,7), (3,7), (2,8), (3,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨3802793, ⟨[(3,5), (4,5), (0,6), (4,6), (1,7), (3,7), (1,8), (2,8), (0,10), (2,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨3145881, ⟨[(3,5), (4,5), (0,6), (4,6), (0,7), (3,7)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩
]

def witnesses029 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨656944, ⟨[(0,7), (1,7), (1,8), (2,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨45382, ⟨[(3,5), (4,5), (1,6), (2,6), (2,7), (4,7), (1,9), (3,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨4665, ⟨[(0,6), (4,6), (0,7), (1,7), (1,8), (4,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨680218, ⟨[(1,6), (4,6), (0,7), (4,7), (1,9), (2,9), (0,10), (2,10)], [66]⟩⟩,
  .edge ⟨50848, ⟨[(1,7), (3,7), (1,8), (2,8), (2,9), (3,9)], [130]⟩⟩,
  .edge ⟨2624512, ⟨[(3,5), (4,5), (2,8), (3,8), (2,10), (4,10)], [260]⟩⟩,
  .edge ⟨446757, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,9), (3,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1078432, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,9), (2,9)], [130]⟩⟩
]

def witnesses030 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨422921, ⟨[(0,6), (4,6), (2,8), (4,8), (1,9), (2,9), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨29753, ⟨[(0,6), (4,6), (0,7), (1,7), (2,8), (4,8), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨400474, ⟨[(3,5), (4,5), (1,6), (4,6), (0,7), (2,7), (2,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨100042, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨696515, ⟨[(0,6), (1,6), (2,7), (3,7), (1,9), (3,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨41107, ⟨[(0,6), (1,6), (0,7), (3,7), (1,9), (3,9)], [65]⟩⟩,
  .edge ⟨827584, ⟨[(2,7), (3,7), (1,9), (3,9), (1,10), (2,10)], [132]⟩⟩,
  .edge ⟨78931, ⟨[(0,6), (1,6), (0,7), (2,7), (2,8), (4,8), (1,9), (4,9)], [65]⟩⟩
]

def witnesses031 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨731331, ⟨[(3,5), (4,5), (0,6), (1,6), (2,7), (3,7), (1,9), (4,9), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨75923, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (3,7), (1,9), (4,9)], [65]⟩⟩,
  .edge ⟨1220611, ⟨[(0,6), (1,6), (1,9), (3,9), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2269187, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (3,9), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨1613907, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (3,10)], [65]⟩⟩,
  .edge ⟨2662483, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (1,9), (3,9), (2,10), (4,10)], [65]⟩⟩,
  .edge ⟨24659, ⟨[(0,6), (1,6), (0,7), (2,7), (1,9), (2,9)], [65]⟩⟩,
  .edge ⟨1253379, ⟨[(3,5), (4,5), (0,6), (1,6), (1,9), (4,9), (0,10), (3,10)], [65]⟩⟩
]

def witnesses032 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1182800, ⟨[(0,7), (2,7), (2,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2231376, ⟨[(3,5), (4,5), (0,7), (2,7), (2,8), (3,8), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨30922, ⟨[(3,5), (4,5), (1,6), (4,6), (2,7), (3,7), (1,9), (2,9)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨656899, ⟨[(0,6), (1,6), (1,8), (2,8), (0,10), (2,10)], [65]⟩⟩,
  .edge ⟨400677, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (4,7), (2,8), (3,8), (0,10), (1,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1182725, ⟨[(0,6), (2,6), (2,8), (3,8), (0,10), (3,10)], [65]⟩⟩,
  .edge ⟨2231301, ⟨[(3,5), (4,5), (0,6), (2,6), (2,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨44085, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,9), (3,9)], [65]⟩⟩
]

def witnesses033 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1220656, ⟨[(0,7), (1,7), (1,9), (3,9), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨2269232, ⟨[(3,5), (4,5), (0,7), (1,7), (1,9), (3,9), (0,10), (4,10)], [129]⟩⟩,
  .edge ⟨38037, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨693392, ⟨[(3,5), (4,5), (0,7), (3,7), (2,8), (4,8), (0,10), (2,10)], [129]⟩⟩,
  .edge ⟨1053845, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (3,7), (2,8), (4,8)], [65]⟩⟩,
  .edge ⟨1122464, ⟨[(3,5), (4,5), (1,7), (3,7), (1,9), (4,9)], [130]⟩⟩,
  .edge ⟨2362421, ⟨[(3,5), (4,5), (0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨1313845, ⟨[(0,6), (2,6), (0,7), (1,7), (2,8), (3,8), (1,10), (3,10)], [65]⟩⟩
]

def witnesses034 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1589, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (2,8)], [65]⟩⟩,
  .edge ⟨431269, ⟨[(3,5), (4,5), (0,6), (2,6), (1,7), (3,7), (2,8), (4,8), (0,10), (1,10)], [65]⟩⟩,
  .edge ⟨824480, ⟨[(3,5), (4,5), (1,7), (3,7), (2,8), (4,8), (1,10), (2,10)], [130]⟩⟩,
  .edge ⟨3147436, ⟨[(3,5), (4,5), (2,6), (4,6), (1,7), (3,7), (1,8), (2,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2361152, ⟨[(2,7), (4,7), (1,8), (2,8), (1,10), (4,10)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨2408531, ⟨[(3,5), (4,5), (0,6), (1,6), (0,7), (2,7), (2,9), (3,9), (1,10), (4,10)], [65]⟩⟩,
  .edge ⟨2230787, ⟨[(3,5), (4,5), (0,6), (1,6), (1,8), (3,8), (0,10), (4,10)], [65]⟩⟩,
  .edge ⟨51795, ⟨[(0,6), (1,6), (0,7), (2,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩
]

def witnesses035 : List (FirstCoverCocycleBlocker 11) := [
  .edge ⟨1130688, ⟨[(3,5), (4,5), (2,7), (3,7), (2,9), (4,9)], [132]⟩⟩,
  .edge ⟨2099722, ⟨[(3,5), (4,5), (1,6), (4,6), (1,8), (3,8)], [40, 272, 288, 528, 544, 1040, 1056]⟩⟩,
  .edge ⟨1182256, ⟨[(0,7), (1,7), (1,8), (3,8), (0,10), (3,10)], [129]⟩⟩,
  .edge ⟨51765, ⟨[(0,6), (2,6), (0,7), (1,7), (1,8), (3,8), (2,9), (3,9)], [65]⟩⟩
]

def fixedBlockers : List (FirstCoverCocycleBlocker 11) := witnesses000 ++ witnesses001 ++ witnesses002 ++ witnesses003 ++ witnesses004 ++ witnesses005 ++ witnesses006 ++ witnesses007 ++ witnesses008 ++ witnesses009 ++ witnesses010 ++ witnesses011 ++ witnesses012 ++ witnesses013 ++ witnesses014 ++ witnesses015 ++ witnesses016 ++ witnesses017 ++ witnesses018 ++ witnesses019 ++ witnesses020 ++ witnesses021 ++ witnesses022 ++ witnesses023 ++ witnesses024 ++ witnesses025 ++ witnesses026 ++ witnesses027 ++ witnesses028 ++ witnesses029 ++ witnesses030 ++ witnesses031 ++ witnesses032 ++ witnesses033 ++ witnesses034 ++ witnesses035

def cert : PackedFirstMixedCocycleCertificate 11 := ⟨facets, fixedBlockers.toArray, "BQcRAZJZAFgPAAFfAAGyAAHXAAAIADjTABqVAALNAACuAANLAACcAA9dAAmFAARbAAAcAAjlAAUDAABOAAeJAAXjAAF-AAZBAAF8AAbhAAB0AAdHAADQAADMAAghAAB0AAiHAADQAADMAAlpAABgAAEgAAobAAAcAA6lAA5DAAyJAAtjAAF-AAvhAAB0AAxHAAAuAAEMAA0nAAD4AA4jAA3BAAC2AAAKAAC-AAACAA8pAABgAAEgABnlABQFABHJABCjAAF-ABEpAABgABGnAAD4AAG6ABJnAAD4ABPjABMDAABOABOBAAECAAAAAAC-ABaJABTjAAF-ABVpAABgABZBABYDAAGqAAACAACKABmbABdpAABgABljABkDABhHAAAuABjhAABqAACaAAACAACkAAA4ABppAABgAADWABspAABgADidAChbACIFABxNAABiABzHAAAwACHnACAJAB3jAAGgAB5hAABqAB7BAAGeAB9DAABSAB_lAADGAAC2ACChAABqACGjACFBAAC8AAG0AAIAAAHGACKNAABiACgnACVJACOjAAGgACUBACRDAAGqACTlAADGAAEwAAIKACXlAADGACZLAACcACfBACeDACdjAAG4AACgAAACAAAKAAHGADhlADEDACzFACmHAAAuACoNAAB4ACuJACrjAAF-ACtnAAEiAAHGACyjACxnAAEiAAHGAAIAAC9jAC2HAAAuAC4JAAF-AC6LAACcAC8BAAC2AAIOAC_LAACcADDJADCBAAGqAAIKAAIQADQjADPFADKHADJnAAGWAAHGADOhADNnAAGUAAHGAADMAAE6ADgBADfFADYHADVNAAAUADXJAAAMAAIAADehADbNAABuADdJAAGaAAIAAADMAAE6AAH0AAEgAACwAFVVADmpAABgAFUbAEhdAEglADrNAACuADzFADuDAABSADwHAADQADyhAAB0AAAiAEHJAD2jAAGuAD-DAD5BAAGwAD7hAAB0AD9nAADGAAC8AEAhAAB0AEGHAEDBAAAMAEFnAADGAAC8AAAiAEZLAEKhAAB0AEYBAERHAEOjAACeAEQnAADGAAC-AEXDAEUnAADGAEWjAAC2AAC-AAAiAAAKAEfjAEeDAEdBAAC2AAAKAAACAAI0AAEcAE7FAEkNAACuAE6lAEpDAEoLAAAkAADkAExJAEsHAADQAEwrAEvhAAEIAAAiAAIyAE5jAE0HAADQAE4BAE3nAAC8AAG6AAIuAACkAAEcAFTDAFSlAFDLAFAHAADUAFChAAB6AACaAFHjAFGNAACuAADkAFRJAFQBAFLHAAAMAFPhAFONAACuAADkAACaAACKAAI0AAEcAACmAAAqAFfdAFebAFZpAABgAFdlAFcnAADGAAHGAAEcAAAqAACwAOyNAFjVAACuAJDdAFmfAAA0AHSbAFpTAABiAGdlAFsLAAA4AGCFAF3jAFwBAADAAFyJAAEWAF0hAABuAF2HAAAUAAB-AF5hAABuAF7nAADGAGBJAF-BAAAKAGADAABSAAIGAAHQAGQJAGFjAAEWAGPDAGIhAABuAGKBAAH8AGOXAGNnAADGAAC8AABUAABOAGcBAGbDAGUjAAC2AGWhAABuAGaXAGZnAADGAAHQAABUAABOAAIgAG7FAGgLAAA4AGuJAGjBAAAKAGtnAGmHAAAUAGsXAGpjAAC-AGrDAABSAAC2AABUAAD4AG6XAG5jAG0BAGznAAC8AAD4AG2HAAAUAG4DAABSAAAAAACgAABUAHPXAHODAG_LAAA4AHHJAHEjAHDnAAC-AAD4AHGBAAH8AAECAHNjAHMBAHLnAAG4AAD4AAIgAACgAABOAHRLAAA4AABUAHWTAHVLAACcAABKAJCXAIPFAH0jAHlBAHcJAAAKAHglAHfLAADyAABKAHihAABuAHkpAAFKAAEgAHvJAHqlAHpLAACgAABKAHshAABuAHupAAFOAAEgAHxHAAAUAHzhAABuAAB-AICJAH3hAABuAH7DAH6LAAACAABKAH9BAAAKAIBlAIAHAAAUAADMAAC2AIOLAINlAIGDAAACAIMBAIJHAAAUAILhAABuAADMAAHqAAGAAABKAIrJAIelAIVjAIULAACgAABKAIdDAIcLAIZHAADUAIbhAABuAAFuAABKAABOAIqDAIhhAABuAIppAIkjAAFOAIoBAInHAAAMAAFuAAECAAEgAABOAJBBAI4lAI3LAI2DAIxHAADUAIznAADsAI1hAABuAAFuAABOAABKAI6hAABuAJALAI_DAI-HAADUAAFuAABOAABKAAF4AAAqANDTAMgXAJHLAAB2AK5bAJiDAJLHAAAuAJTlAJOfAAAqAJQhAABYAJSFAAB4AACaAJdBAJWJAAC0AJcjAJZFAAB4AJbhAABYAACqAACgAJfFAAB4AJhhAABYAACqAKMlAJlhAABYAJ3JAJojAADCAJqfAAAqAJwFAJtnAAC4AJvpAAEcAAG6AJ2HAJzBAAAMAJ1nAAC4AAC8AACaAJ5fAAAqAKDHAJ8nAAC4AKCBAJ_jAAFoAKBFAAAUAAFiAAAAAKLFAKKBAKHnAAC4AKJpAAEcAAG6AAAAAACaAKmFAKbBAKYjAKRJAAAKAKTnAAC8AKVhAABYAKXHAAAUAAGmAKaJAAAKAACgAKlJAKkjAKfnAAC-AKhhAABYAKjHAAAUAAGmAAC2AAAAAKofAAAqAKqhAABYAK4HAKzjAKynAKvJAAC-AKxBAAFmAAAAAAEiAK3BAK2JAAAMAACgAAC2AACaALtlALUDAK9HAAAuALJJALAjAADCALCFAAB4ALEBAAC0ALIfALHnAAC4AAC8AABKALLFAAB4ALTBALOjAAC2ALSfALRnAAC4AAC6AABKAADEALijALXJAADCALhBALaHAAFoALgFALdpAAEcALfrAAEeAAFAAABSAAAAALsFALlnAAC4ALrfALqBALpJAAAKAAC6AAG4AABKAABSAMNDAL-JALxBAAC0ALzFAAB4AL9jAL2HAAAuAL8fAL7hAL6nAAC-AADGAACqAABKAADAAMMfAMBHAAAuAMDFAAB4AMLjAMKhAMJBAMInAADIAADGAADEAACqAACgAABKAMffAMeFAMZjAMUBAMTnAAC8AADGAMYJAMXnAAC-AADGAAAAAMdBAMcJAAAKAACgAAC2AABSAABKAM6FAMjLAACcAM5bAMmDAAB4AMynAMtjAMqJAAC-AMsBAAC8AAAAAMvHAAAUAMxhAABqAACYAM4lAM3fAM2pAAEgAAHGAACwAAHKAADKAM-bAM9hAABqAACYANCDANBLAACcAADKAABSAOrXAOqbAOJfANILAAD6ANkDANLHAAE0ANNFAAHSANTlANQrAAFSANSpAAEgAAImANfjANYJANXnAAC-AAD4ANeBANbpAAH0ANdrAAH2AAImAAIgANjBANiJAADoAACgAAECAOIFAN7jANuJANpBAAAKANrlAADmANtnAAC-AAD4AN6BANxnAAC8AN5lAN0pAAEgAN2rAAFIAN4HAAAUAAFAAAD4AAAAAODlAN-rAAFSAOApAAEgAOCHAAAUAAFAAOHBAOGJAAAKAACgAAC2AABOAOhFAOgLAONHAAAUAObnAOWjAORBAAC8AOTJAAC-AOVhAAB6AAB-AOYDAAACAOahAAB6AAEOAOdhAAB6AOfDAAACAAEOAAHYAOpDAOoLAOlHAADUAOnhAAB6AACaAAHYAABOAAAcAOxbAOwfAOvLAAD6AABUAACwAAAcAT2LAO1TAACcAQNbAO4fAAD6AQMdAPhVAPEFAO9HAABIAO_DAAAkAPBXAAEkAPDhAAB0AAAiAPGXAAEkAPIhAAB0APgHAPVJAPMBAAAMAPSjAPPlAACgAPRDAADUAAEuAPUDAADUAAEuAPdlAPcBAPZjAACeAPbDAADUAAEuAAAKAPfDAADUAAEuAAEYAPzFAPqJAPlHAABIAPnDAABSAPphAAB6AAHmAPsHAABIAPyXAPvDAABSAPxhAAB6AAHmAABCAQLDAQEJAP9jAP4HAADUAP6lAACgAP8nAAC6AAD4AP_HAADUAQDXAQChAAB6AAEYAABCAQKXAQHhAAB6AQJHAADUAAEYAABCAABOAABQATnXASWVAQ9dAQSfAABcAQgFAQVHAADOAQblAQYDAAAkAQahAAB0AADMAQdhAAB0AQfDAAAkAADMAQunAQjhAAB0AQtDAQmlAAEUAQqJAQppAAHGAAEgAQspAAHGAAEgAAEmAQ8DAQ7lAQ2JAQzjAACgAQ1BAAAAAAC8AQ4hAAB0AQ6HAADUAAEYAAHsAAEmARrFARWnARBHAADOARDlAAEUARLjARGBAAC8ARIJAADuARKDAAAkAAH8ARVfARODAAAkARUhARTBARSJAAF8AAEWAAC2AADYAABQARqlARZDAAAkARhBARcHAADOAReJAAF8ARgjAAIIAAC-ARpfARkHAADOARoJARnjAACgAAG4AAH8AABQAADGAR9nAR8DARzjARwJAADuARyBAAESAAAKAR1lAAEUAR7fAR6BAR5JAAAAAAEWAADAAABQAABSASVfASUDASJJASCHAADUASGjASFlAACgAADGASIBAAAAAAC8ASTjASMHAADUASShASRBASQlAAC2AADGAAAKAACqAAC-AABSAABQATmfATldATEFASbDAACCASvjASinASfJAAD-AShBAAC8AACsASoBASlHAACMASnlAAHcAAD4ASqHAACMASuJAStlAACgAAD4AACsAS7nASyHAACMAS0lAAEAAS6hAS5BAS4JAAGKAACGAAC2AADYATDBAS-HAACMATCJATBhAAGKAADYAAC-AAIGATUnATTDATMjATJJAAD-ATLBAAD8AAAKATOlAAEAATSBATRJAAAAAACGAAECAABOATkDATdJATajATZlAACgAAD4ATcBAAAAAAC8ATjjATilAThBAAC2AAAKAAD4AAC-AABOAAAcAACAAT1dAT0fATxFATsDAACCATwhATvVAABcAABCAABYATzVAABcAABCAAAqAAAoAXkbAVdTAVQdAUpFAT8VAAAcAUQlAT_DAABSAUPXAUChAABYAUIjAUFJAADCAUHBAADAAAAAAUKnAADGAUOBAUNJAAGcAAC-AAF0AABCAUSDAABSAUaJAUZnAUWjAAGgAUYBAAGeAAC2AADsAUoXAUdHAAAwAUnBAUmjAUhfAAAqAUjhAABYAUlnAAC8AADsAACgAAAAAABCAU3lAUsVAAAcAU2XAU1DAUwHAAAuAUyfAAAqAU0hAABYAAEYAAACAABCAVPDAU6VAAAcAVOXAU9HAAAuAVHBAVAJAAC0AVGjAVDfAAAqAVFhAABYAAEYAACgAVNJAVMjAVLnAAGgAADsAADyAAAKAABCAAACAVYXAVVlAVUfAAAqAABQAVXfAAAqAABQAVcVAVbhAABqAABWAABCAXjVAXiXAWpdAWMFAVjHAADOAVlfAABcAVnhAAB0AV7nAVyBAVrjAAC8AVtDAABSAVvJAAF8AVxlAADGAACgAV6JAV1jAADuAV3DAABSAV5lAADGAAC2AAB-AWFJAV-BAAF8AWADAABSAWEjAWDlAAGuAADsAAF0AWLBAWKjAWJlAADAAADsAAC-AAB-AWgnAWPfAABcAWRhAAB0AWZJAWUjAADuAWYDAWXHAAGsAAEYAAACAWfBAWeDAWdHAAGsAAEYAAACAAAKAWoDAWjfAABcAWlhAAB0AWnHAAGsAAEYAAACAXDFAXCfAWtDAAE6AWvHAADOAW1lAWypAAEgAW0rAAFSAAFAAXBnAW8jAW5BAAC8AW7JAADuAAAAAXABAW_JAAF8AACgAAC2AADsAABQAXhfAXgDAXRlAXIHAAE0AXKnAADwAXOjAXNrAAFSAAG-AXQrAAFSAAG-AXfnAXYjAXVBAADqAXXJAADuAAAKAXaHAAE0AXeBAXdJAADoAACgAADyAADsAAACAABQAABUAAAOAZIdAZHfAXoVAABcAZGXAZFTAYQDAX9lAXuFAACmAXwnAAEGAXyHAAAuAX4JAX1jAADCAX3BAAC0AAC8AX8BAX7jAAC2AAC-AAAKAX_FAACmAYPnAYGJAYDBAAC0AYFjAAD-AADyAYIHAAAuAYOBAYNhAYMjAAEEAACgAAEMAAAKAADsAYslAYTnAAEGAYhjAYWJAADCAYgFAYZHAACMAYfBAYcpAACKAYehAAGYAADYAAAAAAACAYrFAYkHAACMAYqBAYphAYoJAAGKAAC-AADYAAF0AAACAZEFAY_hAYwHAACMAY4JAYzBAAGKAY3jAY2nAAD-AADsAAC2AY-jAY9BAY8nAAC8AADsAAAAAACgAZDpAZCnAAG6AADsAAFQAAACAAAOAABCAABKAAA4AmzhAeePAZNXAAAWAZPfAABEAb7dAZ8bAZTNAABuAZbHAZWFAACqAZYDAADYAZaLAAB6AAACAZtVAZeTAAAcAZmlAZhLAAB6AZlDAZkFAABSAAD0AAAuAZoLAAB6AZsFAZrDAABSAAAuAAD0AZ7FAZ0lAZxDAABSAZzLAAB6AAGGAZ2LAAB6AZ6TAZ5DAABSAAGGAAAOAADOAbAHAZ_pAABsAa_lAaYjAaDFAACqAaLDAaGJAADgAaIBAAC2AaKNAABuAAAKAaXVAaONAABuAaSJAaRLAACgAAACAaWBAaVLAACeAAACAAAKAAE6AaaFAACqAa2VAapDAaoTAafNAAAQAalJAaiBAAAMAaknAAD4AAC8AannAAD4AAC-AAAqAa1BAasJAAAMAa0LAavNAABuAazTAaynAAD4AAC-AAAqAAIQAAH0Aa-BAa5JAAAMAa9LAa8NAABuAAIAAAIQAAIKAAEgAbeVAbdTAbENAABuAbcDAbZlAbQJAbJjAAGkAbLFAABOAbNBAAGiAbPnAAD4AAC8AbSFAABOAbUnAAD4AbYjAbXBAAC2AAAKAAC-AbbpAABsAAEgAAE0AAAqAb6FAbhNAABuAb5DAbylAbrJAbmjAAGoAbonAAEiAbqBAAGaAAFeAbvjAbuBAAC2AAByAbxnAAEiAAC-Ab4TAb3nAb2pAABsAAEgAADwAAAqAAE0AADOAcvbAcuVAcJTAcANAAB8AcCpAABsAcELAAB6AcIlAcHnAAD4AAG6AADWAcLLAAB6ActNAcUHAcPpAABsAcRFAAAUAcTDAADYAACmAcelAcXrAAEIAcdDAccnAcbFAAEiAACMAAG8AAAuAcsnAcnjAcmFAcjBAAC8AclJAAC-AAHUAACMAcrBAcqpAABsAAEcAAFoAAEGAAA8AABcAedVAecTAd1lAdYjAdFNAc-FAc3BAAECAc5nAAD4Ac7DAABOAc9rAAIoAAG8AdEHAdBJAACGAdDDAAAQAABSAACMAdPDAdIFAABOAdKBAAC2AdOJAdNLAACgAAA4AAAKAdXFAdUJAdTHAAFyAAE0AdWBAAECAAH8AABSAdanAAD4AdqDAdhNAdeFAABOAdgHAAAQAACMAdpJAdkFAABOAdoBAdnHAAAMAACMAAC8AAC-Ad0BAdvJAduHAAAMAAE0AdzLAdyNAAAOAAC-AAC6AAG4AeDDAd8LAd5FAABOAd7pAABsAAEgAeCNAd_FAABOAeBpAABsAAEgAAA4AebFAeanAeNNAeKjAeJHAAAUAAE0AeMpAABsAAEgAeVJAeULAeRjAAHQAeTBAAIgAAC2AAA4AeZjAeYBAAC8AAH8AAEWAADGAABSAAAqAABcAiKHAfpbAeudAejFAACqAelNAABuAenDAADYAerVAeqLAAB6AAACAetLAAB6AAACAfgfAexLAABeAezDAADMAfPTAfClAe3XAAAqAe9VAe6NAAB8Ae8FAAFuAAACAfBFAfANAAAUAABCAAAyAfEXAAAqAfKFAfHNAAAUAfJVAAFuAABCAfOVAfNNAAB8AAACAAAyAfTlAfSpAAEgAAHEAffXAfaVAfXFAAAaAfZNAAAYAAACAfeNAfdFAAAUAABOAAAOAABUAfoNAfnVAfkTAAB8AfmLAAB6AAA6AABcAABQAgZdAgOfAftFAACaAfvNAAA-AgBVAfyXAACYAf8TAf1DAAEOAf5nAf4LAAE2AAACAf7LAAE2AAACAgALAf_DAADUAAEuAABUAgNXAgITAgFDAAAiAgHLAAAeAAACAgMLAgLDAADUAABOAAAOAABCAgQNAABuAgYVAgTFAACqAgXDAgWLAADUAABKAAEmAAEoAhzfAhCNAgdFAAAUAg3VAgiTAghDAAAQAABSAgkXAAAYAg2LAgzlAgsjAgpJAACgAgrBAACeAAGIAgwBAgvDAADUAABSAgyDAADUAABSAg1DAADUAABSAABUAg7LAg6DAADUAABSAhBXAhATAg_DAAAiAABSAAAcAADKAhyLAhpTAhGXAAAeAhoVAhJDAADUAhZJAhSjAhRFAhOlAACgAhQnAAGSAADGAABSAhUBAAAMAhYnAhXlAAD4AAC2AAG4AhnBAhglAhdjAACeAhfnAAD4AAC-AhmnAhlFAhkjAAC8AAEWAABSAADGAAH8AABCAhxVAhwXAhtFAAAaAhvDAADUAABSAAAoAAAcAAA4AiJNAiIVAiFTAh4DAAAQAiClAh_jAh8JAACGAh-BAACOAAHqAiBFAAAUAABSAiEFAAAUAABSAiHXAAAYAAAqAABcAABQAkIVAi3TAiYXAiPbAABYAiRdAACYAiTNAAAYAiXfAiWLAAAeAAA4AABQAikNAibLAAAOAiddAABuAijDAigbAAB8AiiFAABOAACyAAE8Ai2FAivdAioDAABOAiuLAirbAAAcAitfAAE2AAE0AAE8AixDAABOAi1LAi0bAAB6AAIEAAE8AAAEAjjXAi6dAACYAjgfAjTbAi-LAABeAjSDAjDlAjCpAAEgAAHEAjFFAABAAjRnAjMBAjJjAADqAjLNAAAYAAD0AjQJAjPNAAAYAAD0AAHUAAGWAAAuAjfFAjWNAAAYAjepAjZnAAHGAjdlAjcDAAEwAAAuAADGAABmAAAwAjiNAAAYAABQAkHLAjmbAAB6AjwdAjvfAjqNAAA-AjuFAjtDAABaAAAuAAAEAAAqAkGNAj3lAj2DAj1FAAACAAAwAAAuAkFfAkEFAj9BAj8DAAACAAAuAkDjAkCJAkBDAAACAAAuAAAGAAFoAAAwAAAqAAAoAABUAl8XAlvfAlCTAkNbAAAqAkndAkQNAAA-AkmFAkTDAACmAkdBAkWJAAGKAkcpAkZnAAG6AkbjAACKAAC-AABwAklpAkgnAAG6AkiLAAAeAkklAAEcAADsAABwAADQAkpLAAAeAlBpAkslAAEcAlAFAk3BAk2NAkzjAkynAAC8AADGAk1JAAAKAACgAAA4Ak_JAk-jAk9NAk8nAAC-AADGAAA4AAHgAAHiAADQAAHeAlULAlFbAABeAlTdAlSFAlJNAAA-AlNJAlMDAABaAAAuAlRBAlQDAABaAAAuAAByAADQAAAcAluNAlXdAAA-AltbAlspAlblAAEgAlrFAlkBAlhjAlgDAAH0AAAuAljJAAAKAACgAlqjAlpJAlonAAC-AAD4AAHUAAFsAADQAAHEAAAcAAAOAl3TAl2dAlzbAABYAl1NAABuAAEoAABcAl7NAl6dAABuAABcAAEoAmyFAmxNAmAdAABuAmOLAmHnAmEbAAB6AmGDAAACAAGsAmNfAmKbAABeAmMDAAACAAGsAABcAmwTAmvbAmonAmdBAmcDAmVjAAC8AmbfAmYlAAEiAmaJAAAKAACgAABcAAE8AmnJAmklAmjfAmiDAAEiAAE8AABcAmmjAAC-AAHIAAAGAmufAmtlAmspAAEgAAHGAAHKAABcAADKAABUAABCAADOBCVHA5ubA0DdArKfAo1NAm6LAAA4Am8PAABQAnslAnRjAnAJAAEWAnCBAAFkAnKTAnFVAAAcAnHXAAAqAnJFAAAUAADSAnMFAAAUAnQVAnPXAACwAABUAAIgAnfTAnUXAAAqAnWFAAAUAnYVAAAcAnanAADGAneBAndrAAFSAAHaAAC8AnhFAAAUAnjnAADGAnrBAnmJAAAMAnqXAnpVAACwAAHQAABUAAC8AoWTAoPDAnwFAAAUAoEJAnzBAAAMAn7jAn2VAAAQAn4nAAC-An6XAAAqAAHKAn9VAAAQAn_XAAAqAoDnAoCpAAG6AAIKAAC8AoGVAAAQAoIXAAAqAoOBAoNnAoMjAAFmAACgAAHKAADSAoRFAAAUAoTVAAAcAoVXAAAqAAAyAo0XAorjAoinAobJAAC-AodBAAFmAofFAAAUAohVAACwAAIgAokFAAAUAooJAonVAACwAAD4AoqVAACwAAD4AotFAAAUAovVAACwAozBAoyJAAAMAACgAAECAABUAp5FAo4DAABSAo6LAABIApUnAo9rAAG8ApNTApAVAAAcApClAADGApIjApFBAAC8ApHJAAGSAAAAApMJApLBAAAMAAC2AACgApPlAADGApTXApSVAACwAAAOAAEeApoVApdjApclApZBAADAApbJAAGEAAAAAADsApfTAAAcAphXAACwApnlApmJAplBAAAMAAF0AAC-AADsAp4lApxjApsrAAFSApwXApvTAAAqAAAOAAHaAp3TAp0XAAAqAp2pAAEgAAHGAAAOAADsAp_PAp8LAABKAp-DAADeAAACAqzVAqMnAqDXAACwAqFTAAAcAqHlAADGAqLLAqKDAADUAAEuAABUAqiLAqXJAqUjAqRlAACgAqTDAADUAAEiAqWBAAAMAAC8AqZDAADUAqhlAqcTAAAcAqgBAqfXAACwAAEuAAAKAAEiAqylAqlTAAAcAqxDAqsjAqpBAAC2AqrJAADgAAAKAqwJAqvBAAAMAAC8AAC-AAACAADsArJXAq2TAAAqArILAq_JAq8jAq7DAADUAABOAq-DAADUAABOArHBArElArDDAADUAABOArGDAADUAABOAAAKAAAOAABCAs-FArNLAABIArPNAAAUAr9VArSTAAAcAronArXXArWPAAGCAAA6ArZlAADGArhjArcJAAGSArgPArfrAAG-AAEeAAA6ArnJArmPArlrAAG-AAEeAAA6AACgAr8PArrXAAGCAr7lAr0jArvJAAGEArxBAADAArzDAABSAAAAAr6JAr3BAAAMAr5DAABSAAF0AAC-AADsAAA6AsVnAsUPAsHjAsCJAAGSAsEDAABSAsGBAAC8AAAAAsJrAAG-AsRJAsMDAABSAsOBAAAMAsQlAADGAAC2AsTlAADGAACgAAEoAs9PAsqJAsplAsajAAGEAskXAsjTAserAADaAsgBAAAMAsiDAABSAAF0AAAOAsmBAAAMAsoDAABSAAF0AADsAs8jAs7TAs0XAsvDAABSAszlAsyBAADAAAAAAADsAs2DAABSAs6BAs5lAADAAADsAAAAAAAOAAC-AAEoAwMNAtBLAAA4Au1TAtEVAAAcAtsXAtblAtOjAtJJAAEWAtLBAAFkAtNPAAAoAAIUAtQrAAEeAtSPAAAoAtYJAtVBAAAMAtXnAADGAAC8AtanAADGAAIWAtdPAAAoAtlJAtijAthnAAC-AAIkAtkBAAAMAAIiAtrBAtqnAtpjAAFmAACgAAIkAAIUAuElAt3BAtwjAAFkAtynAADGAt0JAAAMAt2rAAFYAAHaAt9JAt6jAAEWAt8nAADGAAC8AuDPAuAnAADGAuCrAAFYAAHaAADSAuWBAuLnAuIJAAAMAuKjAAFmAACgAuVDAuOJAAAMAuUPAuTpAuSrAACEAAHaAAHGAAHKAAEiAuqJAufjAuanAAC-AuePAudrAAFMAAHaAAHKAupnAuoDAunPAumpAulrAACEAAIMAAIKAAIiAAC2AAC8Au0PAuzDAuyjAuxpAuwrAACEAAIcAAIeAACgAAAAAADSAvbJAvGjAu5lAAEWAu7nAAC-AvFVAvAXAu_PAABCAAA6AvEPAvDrAAFMAAEeAAA6AAD4AvaPAvJBAAAMAvPlAvMrAAFYAvOnAADGAAC8AvZVAvSXAABCAvYDAvXpAvWrAACEAAEeAAEcAAC2AAECAAA6AwLPAv0lAvpBAvgjAAFkAvirAAFYAvoXAvlVAABCAvnnAADGAAHQAAHCAvzVAvsXAABCAvurAAFYAvyjAvxnAADGAAHAAAHCAAIgAv-XAv3VAABCAv9jAv8BAv7nAAFmAAD4AAIgAACgAwKjAwFVAwErAwDpAACEAAEcAAEeAwJBAwInAAFmAAD4AAIgAACgAAA6AyYVAxVLAwuJAwfjAwSDAADUAwUTAAAcAwWlAACgAwaXAwZnAAC6AAEiAwePAwdrAAFMAAEeAAEqAwhDAADUAwjTAAAcAwtPAwmXAADKAwoBAAAMAwslAwrnAADGAAC8AAC2AAEqAxGnAw3XAwyTAAAcAw0PAADKAw2DAADUAAEqAw5TAAAcAw7DAADUAw9lAADGAxFPAxEBAxDpAxCrAACEAAEeAAEcAAAKAAEqAxIDAADUAxKTAAAcAxUPAxTBAxOXAADKAxSlAxRjAACeAAC-AAEiAAAKAAEqAxXTAAAcAyXPAx4JAxvnAxkrAxdXAADaAxfjAAFMAxhBAAAMAxjlAADGAADyAxmlAADGAxoBAAAMAxuDAxtXAxsjAAHWAADyAAEeAAACAx3lAxyBAAAMAx2jAx1DAADgAAACAAC8AADsAyOnAyFXAx8rAADaAyEBAyDDAyAjAAG4AyClAADGAACgAAACAAAKAyHlAADGAyNjAyMBAyLDAAG4AAACAAAKAACgAyWjAyVDAyUlAyTBAAC2AAAKAADsAAACAAC-AAA6A0CPAzHDAyyJAyjjAyeLAADUAygnAAHWAyilAADgAADsAylBAAAMAyrXAyoTAADcAyqLAADUAAAOAyxnAyulAADGAywLAADUAADyAAC8Ay0LAADUAzGTAy3XAADcAy_jAy-BAy7nAAG4Ay9lAAC2AADsAAAKAzFBAzEnAzDlAADGAACgAAC-AAAKAAAOAzlJAzWlAzVLAzMjAACgAzOBAAAMAzSXAzRTAABUAABOAzUnAADGAAC8AAACAzkTAzbXAzaLAABUAAACAzjnAzeBAAAMAzijAzhrAAFMAAEyAAC2AAEiAABOA0BLA0ATAzpXAABUAz1jAzulAztBAACeAAAKAz0nAzzpAzyrAACEAAEyAAEwAAEiAz_nAz-BAz5lAADGAz9pAz8rAACEAAEyAAEwAAAKAAC-AABOAAACAAEoA2zfA0mPA0HDAADeA0lVA0STA0LXAAAqA0NNAACAA0PFAAF2A0RLAABKAAACA0WXA0VFAAGCAAEsA0glA0ZrAABGA0bLAABKA0fFA0eNAAAUAAD2AACoA0kFA0jrAABGAAEeAACoAAB0A2yVA1hTA1eNA1HlA02jA0tJAACGA0vBAACOA0xXAAAqA0zDAAAQA01LAAAOAAAAA04XAAAqA06DAAAQA08rAAFSA0-LAAAOA1AFAAAUA1CnAAD4A1GBA1FJAAAMAAFiAAC8A1JDAAAQA1TJA1QjA1NnAAC-A1PFAAAUAAEiA1SBAAAMAAC2A1VLAAAOA1XFAAAUA1djA1cnA1bBAAFmAAAAAAEiAACgA1gXAAAqAABWA2hXA16FA1lNAAAUA1pnA1opAAHGAAIwA15LA14lA1tDAADUA11JA1wBAAAMA1yjAACgA10pAAEgAAIwA13pAAEgAAIwAAGUAAD2A2KlA2HLA2CjA1_JAACgA2BDAADUAAEsA2EnAADwA2GDAADUAAEsA2JpAAEgAAHEA2gnA2PLA2ODAADUAAEsA2fNA2ajA2TJAAC-A2VBAAFmA2ZDA2YpAAHGAAHEAAAAA2eBA2dJAAAMAACgAAGYAAD2AAGUA2xLA2qlA2lDAADUA2pFA2oNAAAUAABWAACoA2sDAADUA2wFA2vNAAAUAABWAACoAABUAAB0A5tVA4MNA23FAAAUA3ZTA26DAAAQA3AlA29nAAD4A2_rAAIoAAG8A3YnA3NjA3EJAAC-A3MrA3HXAAHaA3JBAAFmA3LLAAAOAAAAAACUA3XBA3WrA3RXAAHaA3TJAAAMA3VLAAAOAACgAACUAAC2AAEiA4LDA3-nA3dLAADUA3hXA3gPAABCAAA6A3pjA3kJAAC-A3oPA3nBAAFmAAI2AAA6A39PA30BA3tJAAAMA3zlA3ypA3xrAACEAAHCAAI0AACgA38JA37lA36pA35rAACEAACIAACKAAGYAAI2AAA6A4KlA4BLAADUA4JPA4IrA4FXAABCA4HpAACEAAG6AAG8AAA6AAGUAAEsA4-TA49PA4mrA4RXAADaA4TpAACEA4lnA4WFAAG-A4cJA4ZjAAFMA4bBAAAMAACKA4kjA4hDA4gBAAIGAAAKA4jlAAD4AACWAACkAAG6A48nA4plAAD4A47LA4sDAADUA46FA4zJA4wBAAAMA4yjAAGSAAC2A41XAABUA45jA44BAAC8AAIqAACiAACUAADiAAG8AABQA5sLA5BDAADUA5rFA5KXA5HnA5GPAAGCAABQA5JPAAGCAABQA5anA5RjA5OJAAGSA5QBAAC8AAIuA5ZPA5UrAAG-A5YJA5XBAAAMAAIsAACiAABQA5qlA5jjA5iPA5fJAACgA5hBAACeAAIuAABQA5pJA5oPA5nBAAAMAAEEAABQAAC-AAEGAAEsAAA8AABcBCUTA_dVA9UlA7TXA6MDA51FAABOA53rAAEeA55LAADUA57NAAAQA6LdA5-nAAD4A6GJA6BPAADcA6DBAAAMA6FfAACwAABKA6KjA6JBAAC2AAAKAAC-AAA4A6kNA6VjA6QJAACGA6SLAAAOA6UBAACOAAAAA6XrAAEeA6ZLAAAOA6ffA6cdAACwA6eFAAAUAABSA6jBA6iJAAAMAAISAAH2A6-LA6nPAABUA6zJA6qjAACgA6sBAAAMA6unAAD4A6yfA6xdAACwAAG4AAHoA61nAAD4A65BA64jAACeAAC-A69fA68dAACwAAH8AAHqA7SFA7BnAAD4A7JjA7EPAAGCA7GBAAECA7IJAAFyAAAAA7RBA7MPAAGCA7QdA7PJAAAMAAC-AAA4AAF0AAACA75NA7WLAAAOA7ejA7ZJAACGA7bBAACOA7dDAAAQAAAAA7gDAAAQA7uBA7tPA7krAAIoA7mJAAAMA7sfA7pdAABQA7rFAAAUAABSAAISAAEQA74PA7xrAAIoA73fA70dAABQA72FAAAUAABSAAH2AAEQA8PDA78LAADUA8OPA7_FAABOA8HJA8CjAADgA8EBAAAMA8GnAAD4AAC8A8NBA8KjAAC2A8MnAAD4AAC-AAAKAAEQA8_PA8mJA8XjA8UFAAFyA8WLAACgAAACA8ZBAAAMA8bnAAD4A8ldA8kLA8ffAAHYA8jpA8irAACEAAH2AAH0AAF0AAG4A8wBA8tjA8qFAAECA8sLAACeAAACA8vnAAD4AAC-A8-dA8znAAD4A89jA88LA83fAAHYA87pA86rAACEAAH6AAH4AAAAAAC-AAH8A9TLA9MBA9LFA9EjAACeA9GJAAAMA9KdA9JnAAD4AAC-AABWAAE4A9SJA9PjAACgA9RnAAD4AAHwAAHyAAEQA9oDA9XLAADUA9ZNAAAQA9nrA9gPA9dXAADaA9fpAACEAAFQA9mdA9lnA9kXAAHaAAEQAADsAAA4AAEIA-ENA9rFAAAUA91fA90dA9vPAABQA9znA9ypAAG6AAFQAAEiAABSA-DpA-CrA95PAACEA9_JA98jAAFMA9-BAAAMAAC2A-BLAAAOAABKAAEIAAEgA-8dA-jfA-KnA-JrAAG8AAEIA-iLA-NPAAHYA-XBA-WFA-RJAAAMA-VjA-UpAACKAAFQAAC-AAEiA-hjA-aXAACwA-gFA-fJA-erAAFMAAEIAAHyAAEiAAC2AADsA-pPA-orA-npAACEAAEgAAEIA-7LA-0BA-zFA-uJAAAMA-ynA-xrAAG-AAEIAAHsAAEmA-6jA-5JA-4rAAFMAAEIAAHqAAC2AABKA_WfA_VLA_UFA_DPA_CrAABGAAEIA_LJA_GBAAAMA_KjA_JnAAGSAADGAAC2A_TBA_SnA_RpA_QXAAHGAABWAAFQAADGAAH8AABSAAA4A_cPA_brA_apAACEAAEgAAEIAABQBA_XA_6PA_hrAADaA_5lA_kDAADcA_4dA_nLAABUA_3NA_wJA_rjAAGOA_tBAAAMA_vfAABQAAH2A_yfAABQA_2jA_1FAAAUAABMAAISAAEKAAB0AAEIBAsfBArdBAOlBAFDBAALAADUBACrAAEeBAEpAAEcAAIaBALNBAILAADkBAKFAAAUAABMBANpAAEcAABwBAWDBARLAADUBAVNBAUrAAIyAAEIAAEKBAqFBAZNAAAUBAppBAcnAAG6BAoLBAjJBAgBAAAMBAijAAI0AAC2BAnBBAmjAACKAAC-AAHuAADsAABwAABMAAB0BA-NBA1lBA0LBAxDAADUBAzFAAAUAABMAABKBA3FAAAUBA9dBA8DBA7LAADUAABKAABMAABcAAEoBCTdBBkFBBDNAAAUBBjPBBKrBBHnAAG-BBJpAACEAAHGBBilBBVjBBUnBBPDAAEiBBRBAAC8BBTJAAGSAAHuAAHaBBhJBBgnBBZDAAEiBBbBAAAMBBffBBepAAG6AAH-AAH2AAHaAAICAAEIAABCBCSDBBnLAADUBCRPBB6rBBrfAABGBBtpAACEBB5lBB0jBBxJAADgBBzBAAC2AAIOBB4JBB3BAAAMAAIKAAIQAAEgBCQlBCHjBCGNBCFnBCAJAAC-BCCBAAC2BCEfAABQAAIOAAHaAAEKBCPNBCOBBCLfAABQBCNJAAAMAAISAAIMAAEKAAEIAAEQAABAAAB0AABqBLNdBHwbBD_fBCiXBCbTAAAqBCdVAACwBChFBCgDAABSAAAuAADQBDIFBClDAABSBDHTBDAPBCpNAABQBCrVAAAcBC3nBCurAABGBCyJBCxLAABKAAGGBC2BBC1jAAC8AAICAAByBC7jBC6rAABGAAHaBC_JBC-LAABKAAGGAAC-BDGLBDDNAAA4BDFVAAAcAABCAAE8AAAiBD-VBDLTAAAcBDjlBDaNBDPrAAFSBDRLAAA4BDZDBDWJBDVnAADGAAG-BDYPAABQAABUAAAiBDiDBDhPBDerAABGBDgLAABKAAD0AAAEAAAiBD9DBD8nBDxBBDojAAG4BDsPBDrrAABGAAEeBDwLBDvJAAAAAAGOAABUBD1PBD0rAABGAAEeBD7JBD6jBD5LAAC6AABUAAFoAAAGAAEaAAAiAAAaBGhFBECDAABSBGgTBEFVAAAcBFXXBEyPBEfJBESjBELlAAGOBENLAABUBEPNAAAoBERnAAGMAADsBEUBAAGIBEelBEXrAADaBEZLAABUBEbNAAAoBEdnAADGAAF0AAC2BEhNAAAoBExBBEqlBEljAADABEnrAADaBEpnAADGAAC-BEsLAABUBEwjBEvnAAC8AADsAACgAAByBFWNBFHJBE8jBE3LAAA4BE5lAAEWBE7pAAFWAAE-BFClBE_LAAA4BFBpAAEcAAE-BFELAAA4BFGBAAAKAAC2BFVBBFOlBFLjAADABFNnAADGAAIWBFQLAAA4BFUjBFTpAAFUAAE-AACgAAB-AAEoBF7NBFsnBFbLAAA4BFlBBFejAAC8BFkPBFhlAADGBFjJAAAKAACgAAE8BFrJBFojAAC-BFqlAADGAAC2AAAABFuLAAA4BF6PBF1jBF0rBFzlAAFYAAFcAAHaBF5BBF4JAAAKAAFgAAFeAAE8BGfPBGOnBGHJBGGLBGBjAAC6BGDBAADEBGFlAADGAAC2AAGGBGNBBGKjAAC8BGMlAADGAAHkAAByBGYJBGXLBGSBAADEBGWjBGVrAAFMAAHaAAFeAAGGBGejBGdBBGclAADAAAFcAAByAAC-AABCAAAuBHvVBGkTAAAcBHqPBGxXBGsnBGpLAADKBGrNAABCAAD0BGuNAABCBGwLAADKAAD0BHJlBHIDBG5NBG2nAADGBG4rAAFYAAG-BG7nAADGBHDJBHCLBG_jAACgBHBBAAAAAAC8AAD0BHHBBHGjAAC2AAC-AAAKAAAiBHpDBHonBHZjBHSJBHPLAAC6BHRNAAC-AAD0BHUBAAG4BHYLBHXNAAA4AAAKAAHUBHnBBHiLBHdJAAAABHhpBHgrAACEAAEeAAEcBHmJBHlNAAH8AAD0AACgAAFoAAEaAAAiBHuNBHtLAAA4AAA6AAAsAADQBJEfBIDXBICTBH1VAACwBH9rBH4PAABGBH8DBH7FAACmAADQAADYBIBFBIADAACmAADYAADQAABqBJDTBIcVBITPBIIrAABGBISlBILNAABQBIPFBIODAABOAADYBIRnAAD4AAG-AAEIBIbLBIWNAAAOBIaFBIZDAABOAADYAAAEAAEQBJCFBI3NBIwrBIhPAABGBIvLBIoBBIljAACIBInDAAACAADYBIuJBIrjAACiBItDAAACAADYAAAGAAEQBI2nBI1DBI0lAAEiAAEIAADYAAHaBJBPBI6rAABGBJAnBI_DBI-lAAEiAAEIAADYAAHaAABCAAAaAABYBLMDBLLTBKCVBJtlBJKFAABOBJUNBJNLAAAOBJTPBJQrAAIoBJSnAAD4AAG-AABKBJsPBJbXBJYrAADaBJanAAD4AAG-BJdnAAD4BJljBJkrBJhJAAFMBJjBAAC2AAAKAAG-BJrJBJqBBJpLAAAAAAEMAAC8AAC-AAAsBJ1PBJ0rBJxXAADaBJzpAACEAAEgAAEIBKBLBJ8JBJ5NAAAOBJ7FAABOAAAsBJ-NAAAOBKAFAABOAAAsAABKBK-PBKPXBKGrAADaBKOlBKJLAABUBKNFBKMNAAEuAAEKAADQAAEIBK9FBK4lBKlNBKUnAAEiBKgBBKXjAAC2BKZJAAAKBKbLAAACBKfpBKerAACEAAHaAAHGBKkrBKjpAACEAAHGAAHaBKvJBKuLBKpjAACgBKrnAAEiBKtBAAAAAAFeAAEKBK3BBKyjAAC2BK2LBK1nAAEiAAC-AAEKAAByBK8rBK7pAACEAAEgAAEIAAAaBLKNBLFlBLEFBLDLAAACAABKAADQBLJLBLIFAAACAADQAABKAAEoAABqAADMBQbFBQaVBNpTBLSDAABOBNobBMHfBLWXAAAqBMCPBLxlBLaNAACABLmJBLdjAAGABLfrAABGBLhBAAF4BLjLAABKBLlnAAD4AAF0BLorAABGBLqnAAD4BLsLAABKBLwBBLvjAAECAAC-AAAABLzLAABKBL7JBL6nBL3jAAF6BL5BAAF4AAC2AAGmBMBjBMAnBL_BAAC8AAAAAAGmAACgBMGLBMFNAAAOAABWAAE8BMzNBMunBMbXBMMlAAD4BMSJBMPjAAC-BMRBAAAKAAC2BMUPAABCBMaBBMXjAAC8BMZLAAAOAACgAAB-BMdLAAAOBMnBBMgjAAC8BMmPBMjlAAD4BMlJAAAKAACgAAE8BMtJBMqjAAC-BMslAAD4AAC2AAAABMylBMxrAAIoAAG8AAFCBNPnBNOPBM7XBM4rAADaBM6LAABUAAFwBNNLBNEJBM_jAAHQBNBBAAIgBNDlAAD4AAC2BNMBBNHjAAC8BNLpBNKrAACEAACiAACkAAFqAAFwAABQBNnlBNmPBNdjBNWXBNVrAADaAAG8BNYBAAECBNcJBNbrAAFMAAG8AAFqBNlJBNkBBNhXAADSBNjLAAIgAAFwAAFGAAC-AABQAAFCAADYBOdXBOcDBOLNBN0lBNvLAAACBNxPAABCBNzpAAEwAAHEBOKbBN3PAABCBOBBBN8jBN7nAAC8AAGUBN-LAAACBOAfAAE6AAA6BODLAAACBOJJBOIjBOHnAAC-AAGUAAFsAAHUAABqBObLBOSlBOPPAAAyBORpAAEwAAIwBOabBOVfAAE6BOZnBOYPAAAyAABQAAGUAABqAAD2AAAuBQZbBQYDBPLfBOuPBOplBOkLAABKBOmrAABGBOoNAAEmAAD2BOrLAABKBOtrAABGAAEeBO8lBO7LBO2BBOzjAAC2BO1NAAACAABWBO6JBO5NAAACAABWAAAGAABUBPCBBPBLBPANAAACAABWAABUBPKJBPJLBPIjBPHNAAACAABWAAFoAABUAAAGBPzNBPglBPPLAAACBPfPBPSnAAEiBPaBBPZrBPWjAAC2BPYpAACEAAG6AAG8BPerBPdpAACEAAG6AAG8AAA6BPynBPpBBPkLAAACBPmjAAC8BPoJAAAKAACgBPtJBPsjAAC-AAFoBPxPBPwLAAACAAHUAAAGAAEGBQXLBQIlBP_JBP4jAACgBP-PBP7nAAEiBP9BAAAAAAFGAABQBQHPBQCnAAEiBQGjBQFBAAC2AAFqAAC-AABQBQWnBQPJBQMjAAFiBQOBAAAAAAFoBQVPBQUjBQTBAAC8AAFqAAA2AABQAAEGAAA8AAAiAABYAAB0AACqCHwZB6HhBemHBVvdBQiFAACqBQkVAAB0BTWTBSjXBQobAABYBQqDAAAiBR4fBRRNBQuLAAA8BQ-lBQxnAAEGBQ5JBQ0PAABQBQ2jAAA2BQ4BAAFqAAC8BQ9jBQ8BAAFoAAAAAAFiBRIJBRBPAABQBRHnBREjAAC-BRGBAAFqAAC2AAEiBRQjBRLPAABQBRPnBROBAAFGAAAAAAEiAACgBRllBRUnAAEGBReBBRbJBRYPAAAGBRaLAAHUAAACBRdjAAFoAAC-BRkLBRjjBRiJAACgAAAKAAC8AAACBR3LBRoPAAA6BR2nBRvBBRsrAAG8BRupAAG6AACEBRxrAAG8BR1jBR0pAAG6AACEAAC2AAEiAAACBSWPBSJlBSEBBR9JAAAGBR_LAABUBSBjAAFoBSDNAABWAAACBSGLAABUBSINAABWAAACBSLLAABUBSRBBSOJAAAGBSQNAABWAAACBSVjBSUNAABWAAACAAC2BSclBSbLBSarAAEeAABGAABKBSiLBShrBSgNAAD2AAEmAABGAABKBSlDAAAuBS3NBSoLAAD2BSylBSrbAABqBSxfBSunAAGUBSwPAABQAAAyAAE6BS2PBS1pAAIwAAEwAAAyBTPlBS6bAABqBTOPBTFBBTELBS_JAAHUBTBjAAFsBTDnAAGUAAC-AAACBTLjBTKLBTJfAAA6AAE6AAACBTNnAAGUAAC8AABCBTVLBTUPBTTpAAHEAAEwAABCAAACBVuDBTZbAADYBU7fBUQNBT1nBTelAAFCBTgPAABQBTqjBTjJAAC-BTlBAAFGBTpXBToLAAFwAAIgAADSBTyXBTxBBTuJAAFqBTwrAAG8AAFMAAECBT0rAAG8AADaBT3PAABQBULXBT6LAAFwBUEJBT9BAAFqBUDjBUApAACkBUCrAACiAACEAAC8BUKjBUJBBUIlAAC2AAD4AAIgAAHQBUPrBUOLAAFwAABUAADaBUWnBUTlAAFCBUVrAAG8AAIoBUqXBUpLBUgBBUbJAAAABUfjBUelAAC2AAD4AAC-BUojBUjPAAE8BUnlBUmJAACgAAAKAAD4AAC8AAAOBU6lBU1JBU0PBUvBAAB-BUzjBUyLAACgAAAOAAC8AABCBU5jBU4BAAC2AAAKAAC-AAD4BVtXBVCPBU_LAAE8BVBNAABWAAAOBVUlBVTLBVMJBVHjAACgBVJnAAGmBVLBAAAAAAC8BVOnAAGmBVSjBVRBAAC2AAF4AAF6AABKBVsNBVhJBVgrBVfnBVeLBVbBAAAABVdjAAC-AAECAABKAAD4AABGBVrjBVqrBVpBBVoLBVnnAAF0AAD4AABKAAF4AABGAAGAAACAAAAqAABOBZNbBX6fBVzDAADMBV1TAABqBW_VBWEPBV5NAAEoBV_lBV8LAABKBV-FAADQAAACBWBFAADQBWDLAABKAAACBW0XBWHFAAAaBWNlBWKrAAEIBWMpAAEgAACEBWhNBWYJBWRBAAByBWXjBWULAAEKBWWnAAC-AAEiAAC2BWaLAAEKBWgjBWfnBWeBAAFeAAAAAAEiAACgBWznBWoBBWlrAAHaBWnpAAHGAACEBWyjBWxJBWwLBWtpAAHGBWvrAAHaAACEAAACAAAKAAC2AAEiBW-rBW3lAAEIBW9LBW6FAADQBW8NAAEKAAEuAABUAADaBXVlBXOPBXDLAABKBXJJBXINBXHFAAAsAABOAAAOBXNNBXMFAAAsAABOAAAOBXQrAAEIBXUXBXTpAAEgAACEAADaBX5FBXwNBXZPAAAsBXrXBXqnBXjjBXeJAAC-BXgBAAC8BXiLAAEMAAAABXlrAAG-BXpJBXoBAAAKAAC2AAFMAAD4BXvrBXunAAG-AAD4AADaBX4LBXzPAABKBX3rBX2nAAG-AAD4AAIoAAAOAABOBY8XBX9TAABYBYlVBYAFAAAaBYMNBYDPAABCBYLrBYGnAAHaBYIDAADYBYKlAAEIAAEiAABGBYUrBYPnAAHaBYRDAADYBYTlAAEIAAEiBYkPBYXLAAEQBYfBBYaJAAAGBYejBYdDAADYAAACAACiBYjjBYiDAADYAAACAACIAABGBYvPBYoLAAEQBYuNBYrFAAAEBYtDAADYAABOAAAOBY7rBYylAAEIBY6NBY3FBY2nAAG-AAD4BY5DAADYAABOAABQAABGBY-TAABqBZMVBZFrBZCFAADQBZEDAADYAACmBZLPBZIDAADYBZKFAADQAACmAABGAACwBc_fBaeFBZRVAADQBadTBZYPBZVNAAAsBZXLAAA6AAA4BaSXBZ7lBZcDAAAiBZenAAEaBZujBZhBAAFoBZnLBZkJAACgBZmNAAD0AAH8BZtJBZqpAAEcBZsrAAEeAACEAAAABZ2JBZ1BBZyLAAHUBZ0NAAAKAAA4AAG4BZ6LBZ5NAAD0AAC-AAC6BZ9DAAAiBaNNBaMnBaFJBaCBAAAKBaEjAAC-AAC2BaHLAAD0BaLjBaKBAAC8AAAAAACgAADGBaRnBaQrAAG-AAFYAADGBaYnBaXNBaWLAAD0AADKAABCBacLBabNAAD0AABCAADKAAAcBc-DBahTAAAuBc9VBbsXBbJNBamPAABCBa4nBavJBaqjAAC-BasBAAByBaulAAFcAADABaxLAAGGBa3BBa0jAAFeBa2rAAHaAAFMAADEBbAJBa7BAAByBa_jBa-lAAHkAADGAAC8BbCLAAGGBbIjBbHBBbGlAAC2AADGAADEAAC6BbZnBbYLBbNPAAE8BbTjBbQBAAFeBbSJAAFgAAAKBbVrAAHaBbXlAAFcAAFYAAA4BbrLBbiBBbdJAAAABbhjBbglAAC2AADGAAC-BbqjBblPAAE8BbplBboJAACgAAAKAADGAAC8AAA4BcSPBbvNAAEoBb_JBbyBAAB-Bb6lBb5LBb2jAACgBb4pAAE-AAFUAAA4Bb-jBb9nAAIWAADGAADABcLjBcGlBcFLBcEBAAC2AAAKAAA4BcKLBcJpAAE-AAEcAAA4BcRLBcQlBcPpAAE-AAFWAAEWAAA4BcmJBclNBcWBAAByBcelBcdLBcajAACgBccnAADsAAC8AABUBckjBcjrBcinAAC-AADGAADaAADAAAAoBc0jBczBBcqlAAC2BcyrBcxLBcwNBcvnAAF0AADGAAAoAABUAADaAAGIBc8lBc7LBc6NBc5nAADsAAGMAAAoAABUAAGOAAAcAABSBedXBd4FBdDVAAAaBd3TBdglBdHDAAAiBdJnAAEaBdVBBdSPBdNJAAAGBdPjAAFoBdRLAABUAAC6BdUrAAEeAABGBdfjBdcPBdZLAABUBdbJAAGOAAAABderAAEeAABGAAG4BdqNBdjDAAAiBdlPAAAEBdprBdoLAAD0AABKAABGBd2rBd1LBduDAAAiBdyJBdxPAABUAABQBd0nAAG-AADGAAA4AAFSAAAcBecDBd7TAAAiBeDPBd-LAAE8BeCNBeBVAABCAAAcAAA4BebNBeaVBePnBeMjBeJJAAC-BeLLAAGGAABKBeOrAAHaAABGBeZrBeWJBeTBAAByBeVjAAICAAC8BeYLAAGGAABKAABGAAAcAABQAABSBelTBekVBehFAADQBejDAAAuAABSAACwAAAqBnObBepTAABqBhhVBgAXBetdAAB0BfdFBewDAABABfcLBezPAAEQBfLrBe2lAAEIBfAjBe5NAAEKBe7BAAIMBe_fBe-JAAISAAAMAABQBfCNAAEKBfEnAAHaBfKJBfJBBfIfAAIOAABQAAC2AAC-BfbfBfapBfPlAAEgBfVjBfSJAAIQBfUBAAIKAAAMBfZJBfYBAAIOAAC2AADgAACEAABGAADUBf_NBfgPAABCBf6rBfjlAAEIBfxjBfmJAAICBfonAAHaBfwDBfvBBfsfAAH2BfupAAH-AAG6AAAMAAEiBfznAAHaBf5DBf4BBf3JAAHuAAGSAAC8AAEiBf-nBf9pAAHGAACEAAG-AAAUBhGPBgVfBgENAAEoBgOlBgNFBgIdAABcBgKDAABMBgMLAABKAADUAAAUBgQLAABKBgUDBgTFAABMAAAUAADUBgXdAAB0Bg1lBguDBgbFAABMBgtNBgepAABwBgsnBghLAADsBgnJBgkBAAHuBgmjAAC-AACKBgrBBgqjAAC2AAI0AAAMAAG6AAAUBg0LBgxNAAEKBgzrAAEIAAIyAADUBg_DBg6NBg5pAABwAAEcBg-LBg9FAABMAAAUAADkBhFLBhErBhDpAAIaAAEcAAEeAADUBhgrBhJlAAEIBhfDBhMdAAB0BheLBhPNAAEKBhXJBhWfBhTjAAISBhVFAABMAAAUAABQBhdjBhcBBhbfAAH2AABQAAAMAAGOAABUAADcAADaBjrlBjYDBi9NBiGdBhtfBhoPAABQBhqrAAEIBhspAAEgAACEBhvLAAA4BhxFAABSBiDPBh8JBh1BAAH8Bh3nAADGBh5pAAFQBh7XAABWAAHGBiCBBh_jAAC2BiBnAADGAAGSAAAMBiFrAAEIAABGBigfBibPBiKLAABKBiSBBiNjAAC2BiPJAAHqBiRrAAEIAAFMBiUFAAEmBiaJBiXnAAHsBiZrAAEIAAG-AAAMBidrAAEIBifpAAEgAACEBi6nBijLAADsBi5PBiwBBinjAAC2BivXBiqFAAEiBisJAAHyBiurAAEIAAFMAACwBiyFAAEiBi4JBi1jAAC-Bi3pAAFQAACKAAAMAAHYBi8rAAEIAAG8BjXFBjOfBjBpAAEgBjDrAAEIBjNPBjIJBjHLAABKAAAOBjMjBjLBAAC2AAAMAAFMAACEBjQdAABSBjWPBjTnAAEiBjVpAAFQAAG6AABQAAAUBjqLBjpNBjcrAAEIBjkPBjfdAAA4BjhnAADsBjjXAAEQAAHaBjoXBjnpAAFQAACEAADaAAAQAADUBltXBlINBkzDBkEPBjxLAAEQBj5BBj0JAAHyBj4jBj3nAAHwAAD4AACgBj7FAAE4BkDjBkCJBj_dAABWBkBnAAC-AAD4AAAMAACeBkeJBkVBBkIdAAH8BkUnBkLjAAC-BkNLAAAABkTfBkQpAAH4BkSrAAH6AACEAAHYAAD4BkZjBkYnAAC-AAD4BkdFBkcLAAACAACeAAECBkujBktBBksnBkjdAAG4BklLAAF0BkrfBkopAAH0BkqrAAH2AACEAAHYAAD4AAAMBkyFBkxLAAACAACgAAFyBlHLBk2PAAEQBlGFBk_JBk6BAAAKBk-jBk9nAAC-AAD4AAC2BlFjBlEBBlDnAAC8AAD4AAAMAADgAABOAADUBlsLBlljBlkDBlXBBlOPAAEQBlWrBlRfAAH2BlVdBlUFAABSAAAUAABQAAIoBlZPAAEQBljrBliJBldfAAISBlhdBlgFAABSAAAUAABQAAAMAAIoAAAQBlrJBlqBBlpDAAAAAAAQAACOAACGAAAOBm1DBmeNBmFLBlyFAAACBmEnBl9jBl2BAAF0Bl8PBl5dAAA4Bl7JAAC-AAAMAAGCBmDPBmCBBmBJAAAAAAFyAAECAAGCAAD4BmdPBmSJBmRnBmOBBmLfAAHqBmNdAAH8AACwBmQjAAC-AACeAAD4BmcjBmbBBmanBmXfAAHoBmZdAAG4AACwAAD4AAAMAACgAABUBmujBmtrBmsLBmnfBmkBAAH2BmmJAAISAAAMBmrdBmqFAABSAAAUAACwAAAOAAEeBm0JBmzLBmyBAAAAAACOAAAOAACGBnNFBnMrBnLLBnKNBm7dAAA4BnJnBnCJBm_jAAC-BnBBAAAKAAC2BnIPBnHBBnGfAABKAACwAAAMAADcAAD4AAAQAADUAAEeAABOBs6dBqLfBnSVAABcBo0NBoDTBnWLAAA8BoCDBnZFAAEsBn7XBnsnBndlAAEGBnljBngJAAC-BniPAABQBnkBAAEEAAAMBnnPAABQBnrJBnqBAAIuAACeAACgBn2jBnvPAABQBn1rBnyJAACiBn0BAAIsAAAMAAG-Bn6JBn5BAAIuAAC8AAGSBn_nBn-PAABQAAGCBoBPAABQAAGCAADUBoFPAABQBodrBoInAAG8BoclBoLLAADiBobDBoOFAACUBoWJBoVXBoSjAACiBoUBAAIqAAC8AABUBoaBBoZjAAC2AAGSAAAMAADUAAD4BozXBoypBohnAAG6BoxFBosJBoljAACkBopDBoolAACWAAD4BorBAAAKAAIGBowjBovBAACKAAAMAAFMAAG-AACEAADaBqKFBppTBo4DAAEsBpGnBo7lAAGUBpFLBo-PAAA6BpArAAG8BpEXBpDpAAG6AACEAABCAADUBpoLBplXBpejBpLPAAA6BpVBBpOJAAI2BpQlAAGYBpSpAACKBpUrAACIAACEBpdJBpYlAACgBpapAAI0BpcrAAHCAACEAAAMBpkJBphPAAA6BpjBAAI2AAFmAAC-BpnPAAA6AABCAADUBqJDBqElBptnAAEiBp5jBpwBAAC2BpyrAACUBp4XBp3JBp2LAACgAAAOAAAMAAHaBqDJBp8rAACUBqCXBqBBBqALAAAAAAAOAAFmAAHaAAC-BqInBqHrAAG8AAIoAAD4AAAQAAAUBsZPBqOVAAB0BrgTBqhXBqSLAABUBqalBqZDBqWFAACoBqYNAABWAAAUAADUBqgDBqdFAACoBqfNAABWAAAUAADUBrJFBq6lBqlnAAGUBq3LBqoNAAD2BqujBqrBAAGYBqtJAACgAAAMBq2JBq1BBqyDAAAABq0pAAHEAAHGAAFmAAC-Bq5DAAEsAADUBq-LBq9pAAHEAAEgBrEjBrDnBrCDAAEsAADUAADwBrIJBrHDAAEsAADUAACgBrfNBrcnBrNLAAD2BrPlAAGUBrbDBrUJBrTpAAIwAAEgBraBBrZjBrYpAAIwAAEgAACgAAAMAADUBrepAAIwAAHGAAAUBrkNBrjXAABWAAAqBr8lBr7DBryJBrxLBrwFBrrjAACgBrtnAAEiBrvBAAAAAAFmAAAUAAAOBr2jBr1BAAC2AAAMBr6nBr5FAAEiAAAUAAC-AAAQBsOjBsNXBsMDBsLrBsKLBsJFBsInBsFBAAC8BsHJAAFiAAAMAAD4AAAUAAAOAAFSAAAQAAAqBsYJBsXBBsWXBsVDBsULAAAAAAAOAAAQAAAqAACOAACGBs5DBscVAAB0BswTBstXBsklBshFAACoBsjrAAEeAABGBssrBsrLBsoFAACoBsqNAAD2AAAUAABKAABGBsvFAAEsAAGCBs4XBs3NBs2FBs1LAAACAABKAAF2AACAAAAqAADeB10fB0BFBw0NBupVBtAPAAEoBt8DBtfJBtELAAACBtGTAABOBteXBtTjBtKnAAC-BtMBAAAKBtSlBtPpAAEwBtRrAAEyAACEAADGBtblBtWnAAEiBtYpAAEwBtarAAEyAACEBtdBAAAKAACeAABUBtvlBtiTAABOBtsXBtlnAAEiBtrBBtojAAC2BtqrAAEyAAFMAAAMBtuLAAACAABUBtxLAAACBt7jBt6BBt3XBt2nAAC8AADGBt5TAABOAABUAAAMAACgBuSJBuRLBuATAAAOBuQXBuJjBuEBAAAKBuGnAAC-BuIlAACgAADGBuLBAAAKBuPnBuOlAADsAAC2AAG4AADcAADUBuijBuhBBucXBuXnAAC8BublBuaLAADyAADUAADGBugTBufLAAAOAADUAADcAAAMBuoLBunnBumlAADsAADgAAHWAADUBvtLBvsTButPAAA6BvNJBu4nBuxjAAC-BuzDAAACBu1lAADsBu3BAAAKAAC2BvCXBvBlBu8jAACgBu-BAAAKBvADAAACAAG4AADGBvMrBvFBAAAKBvHDAAACBvLjBvKlAACgAADGAAG4AADaBvXnBvQlAADsBvWBBvTjAAC8BvVDAAACAADgAAAMBvjrBvilBvhBBvcDAAACBveXAAEeBvgjAADyAAHWAAAMAADGBvrXBvqjBvpBBvolAADyAADGAAAMAAFMAADaAAAcBwVJBv-nBv9DBv8TBvzPAAEqBv1BAAAKBv7XBv4lAAEiBv6jAAC-AACeAADKAAAcAADUBwOXBwNTBwMDBwLlBwEPAAEqBwGBAAAKBwIpAAEcBwKrAAEeAACEAADGAADUAAAcBwUTBwTPBwSDAAEqAADUAADKAAAcBwljBwkDBwjTBwaPAAEqBwiXBwhBBwelAAC2BwgnAAC8AADGAAAMAADKAAAcAADUBwzDBwyTBwxlBwuXBwrPAAEqBwtrAAEeAAFMBwwnAAEiAAC6AACgAAAcAADUB0ALByNTBxoJBw5PAAA6BxRlBxIXBw9jAACgBxDVBxABAAIgBxCnAAD4AAFmBxFrAAEeBxHpAAEcAACEBxQVBxLjAACgBxNBAAIgBxPnAAD4AAFmAABCBxdBBxUVAAIgBxcXBxbrBxYjAAHCBxanAAHAAADGAAFYAABCBxnjBxmrBxhXAAHCBxlVBxknAAHQAADGAABCAAFYAAFkBx-jBxrPAAA6Bx9BBx4lBxvVAAECBx3XBxyDAAC2Bx0pAAEcBx2rAAEeAACEAABCBx8rBx7nAAC8AADGAAFYAAAMByMlByLnByCVAAD4ByIXByFPAAA6ByHrAAEeAAFMByKPAAA6AABCAAC-AAEWBz_VBzYXBzBlBywBBydJByUPAADSByWDAAAAByYjAACgByapAAIeBycrAAIcAACEBypjBygnAAC8ByiDAAC2BykPAAIiBympAAIKByorAAIMAACEByvnBysPAAHKByurAAHaAAFMAAC-By8nByzDAAEiBy7JBy2PAAHKBy4pAAHGBy6rAAHaAACEAAAMBzAJBy_jAACgAAFmAAAMBzPBBzKJBzFPAADSBzJnBzIrAAHaAAFYAADGBzOjBzNnAAC8AADGAAEWBzXjBzWnBzVJBzUrAAHaAAFYAAAMAADGAAFkBzqlBzpPBziJBzdBAAIUBzfnAAIkBzhjAACgAAFmBzmjBzlBAAIiAAAMBzonAAIkAAC-AAAoBz4jBz3rBz2PBzxJBzwnAAIWAADGBz1BBz0nAAC8AADGAAAMAAAoAAEeBz-JBz9BBz8PAAIUAAAoAAFkAAEWAAAcAAA4B1zLB1yNB1FVB0unB0HPAAEoB0bJB0KjAAC-B0MTAAAOB0UXB0TDB0QBAAAAB0SlAADsAADAAABSB0aDB0XlAADsB0ZBAAAAAADAAABSB0dlAADsB0tjB0kXB0jBB0iDAAF0AABSAAAMB0mTAAAOB0srB0rBB0qDAAF0AABSAAAMAADaAAGEB0wPAAEoB0-jB09rB02JB01lAACgAADGB08DB07BB06lAAC2AADGAAAMAABSAAG-B1EJB1DDB1CBAAAAAAC8AABSAAGSB1xTB1cnB1JPAAA6B1bXB1MlAADsB1UjB1PJAAC-B1TBB1SDAAF0AABSAAAMB1aJB1ZBB1YDAAAAAABSAADAAAGEAAGCB1uXB1tlB1mjB1hJAACgB1jPAAA6B1lrAAEeAAG-B1sJB1pPAAA6B1rrAAEeAAG-AAGSAADGB1wPAAA6AAGCAAAcAAAUAABIB4KNB3HFB3CPB2PVB16XAABCB2OTB19LAAAOB2HJB2ABAAAKB2ElB2DDAABOAADUB2GDAABOAADUB2LjB2KDAABOAADUB2NDAABOAADUAAAqB23nB2iLB2TlAADsB2hTB2WDAAACB2cjB2ZJAAC-B2bBAAC8AAAMB2gBB2fJAAAKAADgAAC2AAAcB2uJB2tDB2mlAAEiB2sTB2pBAAAKB2rXAAEuAACwAAAcAADUB2yjB2xBAAC8AAAMB22lB21DAAEiAADUAACgB3BXB3ATB2_lB28LAABUB2-DAAEuAADUAADGAAAcAACwB3GLB3FDAAACAADeAABKB4JDB4ILB3vnB3cVB3NlAADsB3VjB3QTAAAOB3UXB3TpAAHGAAEgAAAqB3brB3YXAAHaB3aTAAAOAAAqAAFSB3ojB3nTB3mXB3hlAADsB3jJAAC-B3lBAAF0AAAMAACwAAAcB3qlAADsB3uBB3tJAAAAAAGEAADAB4HrB34TB33lB30XAAEeB32VAAAOAACwAADGB4GVB4FlB4AjB39JAACgB3_BAAC2AAAMB4EBB4DJAAAAAAGSAAC8AADGAAAcAAG8AABIAABSB6GLB6FPB5WlB4tTB4QXAABUB4ajB4ZFB4YVB4VBAAECB4XJAACgAAAMAACwAAAUB4knB4jFB4gJB4fVAAD4AACwB4iVAAD4AACwAAAUB4sJB4rBB4qFB4pVAAIgAACwAAAUAAFmAAC-B41DB40FB4zVB4yXAAAyAAAqAAAcAAAUB5VFB5CJB5BVB5AXB47BAADSB49nAAHKB4_jAACgAAFmAAAqAAAQB5UBB5NjB5MVB5LXB5InAAC8B5KpAAIKAAG6AAAqAAAQB5TVB5SnB5RXAAHKAAAqAAC-AAAQAAAMAAAUB5yjB5lTB5kFB5jnB5cBAAC8B5iJB5fXAABUB5hVAAHQAACwAAAMAADGAAAUB5xXB5wFB5vVB5unB5rBAAC8B5trAAHaAAFSAADGAAAcAAAUAAAqB6EJB6DBB58TB57FB54VAAIgB56XAABUAACwAAAUB6CVB6BXB6AFAADSAAAUAAAqAAAcAAFkAAEWAABQAAA4CCdPB-yHB81VB7CXB6NFAADOB6PNAABCB7BdB60LB6TTAABUB6VbAADKB6dnB6YfAABcB6alAAHKB6cpAAHGAAEgB6pBB6gJAAAGB6klB6jjAAHIAAC-B6mfAABcB6oDAAE8AAEiB6rDAAE8B6zjB6ufAABcB6ylB6xJAACgAAAKAAEiAAC8B68nB63fAABcB67bB66DAAGsAAACAABeB7AbB6_DAAGsAAACAAB6AABuB7QfB7JTB7GNAAEoB7IdAABcAABuB7LdAABcB7PbB7ONAAEoAABuAABYB7-TB7tLB7UNAAAOB7sdB7XbAAAcB7ZpAAHEB7rlB7cFAADQB7kBB7fjAAFsB7hJAAHUB7jnAAD4AAC-B7ojB7nJAACgAAAKB7qDAAAuAAH0AAEgAAA-B79bB7wdAAAcB7yFAADQB78NB75JB72BAAByB74DAAAuAABaB77DAAAuAABaAAA-AABeB80bB8bdB8aLB8DpAAHeB8ZlB8GFAADQB8QBB8JJAAHiB8LjAAHgB8NNAAA4B8PnAADGAAC-B8SNAAA4B8WjB8VJAACgAAAKB8YnAADGAAC8AAEcAAAeB8zNB8eFAADQB8yDB8pBB8ipAABwB8onB8nLB8mlAADsAAEcAAAeAAG6B8xJB8spAABwB8wnB8vjAAC-AACKAAG6AAGKAACmAAA-AAAqB-HTB9cXB85LAABUB9bbB9SdB89NAAAoB9NlB9AfAAAqB9CFAAAwB9KBB9FjAAFoB9HJAAAGB9JDAAAuAAACB9MDAAAuAAACB9PDAAAuB9RFAAAwAAACB9UfAAAqB9aNB9XFAAAEB9ZDAAAuAABaAAA-AAB6B-GdB9hfB9gNAABQAAAYB9vbB9kFAAAwB9uNB9npAABmB9tnB9qlAADGB9sDAAAuAAEwAAHGAAAYB-FLB9yDAAAuB-ClB-BFB92nAAGWB98BB95JAAHUB97NAAD0AAAYB-AjB9_NAAD0AAAYAADqAABAB-EpAAHEAAEgAABeAACYB-nXB-cNB-LFAAAEB-TdB-SDB-PLAAE8B-RbAAIEAAB6AABOB-bDB-WLAAE8B-abB-ZfAAE0AAE2AAAcAABOB-mLB-ldB-gDAAE8B-kbB-jFAACyAABOAAB8AABuAAAOB-xbB-wdB-vNB-sfAABQB-uLAAA4AAAeAAAYAACYAABYCBUbCAldB_MfB-3NAABQB-5VAABcB-9TB-8XAAAqAAAYB_LDB_ClB_BFAABSAAAUB_GjB_FFAABSAAAUB_KJB_JBAAHqAACOAACGAAAQB_-NB_PLAAA4B_ZTB_SVAAAcB_UXAAAoB_YFB_XDAABSAADUAAAaB_9XB_cVAABCB_8DB_tJB_gBAAH8B_olB_jnAADGB_lFAABSB_njAAEWAAC8B_sjB_rnAAC-AAD4AACeB_1jB_0BB_xnAAG4B_zlAAC2AAD4AAAMB_3FAABSB_7lB_6nAADGAAGSAACgAADUAAAeCAkFCALVCAILCADXAADKCAFTAAAcCAHDAABSAAAiCAKDAABSAADUCAhTCAgXCAPLAABUCATlCASDAABSAADUCAbjCAYBCAXDAABSAADUCAaDAABSAADUCAfJCAeBAAGIAACeAACgAAAYCAjDAABSAAAQAAAUCAxfCAwNCApVAAEoCAvFCAsDAAEmCAuLAABKAADUAACqAABuCBTFCBSNCBBVCA2XAABCCA8TCA5LAAAOCA7DAABOAADUCBADCA_LAAACAAAeAAAiCBRXCBITCBFLAABUCBHDAAEuAADUCBQDCBNnCBMLAAACAAE2CBPLAAACAAE2AAEOAACYAAA-AACaCCQdCBffCBYNAABQCBaVAABcCBeTCBdLAAA6AAB6AAB8CCPLCCODCBzTCBwlCBlXAABUCBrVCBoNAAAOCBqFAABOAAAUCBvFCBuNAAACAAAYAAAaCBypAAHEAAEgCCBlCCAXCB7FCB4VAAAyCB6NAAACAAB8CB_NCB-VAABCAAFuAAAUAAAqCCNXCCIVCCFFAAAyCCHNAABCAAAUCCMNCCLFAAACAAFuAAB8AAAqAADMAABeCCcFCCbNCCaDCCXVCCWLAAACAAB6CCZLAAACAAB6AADYAABuAACqCHvXCHufCFDdCEQbCCjVAABcCClTAAAqCDNlCDADCCpFAABSCCrnAADGCC5NCCyJCCvjAAEWCCxBAAH8AAC8CC0LAAA4CC4jCC3BAAC2AAIgAAHQCC9jCC8pAAEgAABsCC_HAAE0AAAUCDILCDDNAAA4CDHFCDGpAAEgAABsAABOCDMFCDLpAAEgAABsAABOCDrjCDqnCDbDCDSBAAG4CDYJCDVLAAC6CDXNAAC-AAAOCDaHAAE0AAAMCDlNCDeJAAC-CDkFCDhBAAC8CDjHAACMAAAMAABOCDpFCDoHAACMAAAQAABOAAD4CD_NCD2DCDvFAABSCDzJCDyBAAH8AAECCD1HAAE0AAFyCD-FCD9BCD6JAAAKCD8LAAA4AACgAAC2AABOCEHFCECHAACMCEGJCEFDAABSAAAQAACGCEPBCEOnCENDCEMrAAG8AAIoAABOAAD4AAECCESVAABcCE4TCE3LCEWNAAA8CEwHCEnlCEanAAEGCEgjCEdBAAFoCEfpAAEcAABsCEiFAACMCEmBCElJAAHUAAC-AAC8CEvrCEqDAAAuCEsnAAG8CEuFAACMAAEiAAEICE2pCE1FCE0DAACmAADYAAAUAABsAAB6CFCNCFBpCFALCE9lAADWCE_nAAG6AAD4AAB6AABsAAB8CHDbCGAHCFjVCFIFAADOCFiNCFLDAAE0CFTlCFOTAAAqCFQnAADwCFSpAAEgAABsCFbJCFYjCFXnAAC-AAEiCFaBAAByAAC2CFhjCFgnCFfBAAFeAAGaAAEiAAGoAABuCFlTAAAqCF_NCFoDAAE0CFslCFrpAAEgAABsCF2JCF1FCF0nCFxjAAC-CFzBAAAKAAC2AAD4AABOCF-jCF9FCF8BCF7nAAC8AAD4AAGiAABOAAGkAABuCHCpCGDlAAEgCGrjCGqFCGPVCGIBAAIKCGOJCGLLAAIQCGNNAAIAAABuAAAMCGdDCGSBAAH0CGcJCGVLAAIQCGbNCGYTAAAqCGanAAC-AAD4AABuAAAMCGfTAAAqCGpNCGkJCGjnAAC-AAD4CGoBCGnnAAC8AAD4AAAMAAAQAACqCHBFCG6DCGvVAAE6CG5NCG2JCGzBAAAKCG1LAAACAACeCG4LAAACAACgAABuCHAJCG_BCG-NAAAKAABuAAC2AADgAACqAABsCHtNCHmHCHVVCHIFAADOCHQlCHPLCHMTAAAOCHODAAGGAABSAAB6CHUDCHTLAAGGAAB6AABSCHlTCHelCHdLCHaFAAD0CHcDAAAuAABSAAB6CHkLCHhDAAAuCHjFAAD0AABSAAB6AAAcCHsFCHrDCHqLAAACAAB6AADYAACqAABuAABEAAAWCbaPCSJNCNGLCJZbCH2dAAA4CH4fAABKCJYVCH7XAABCCH9TAAAOCIzDCIYlCIBFAAACCIHhCIEpAAFQCIGnAADsAAG6CIXHCIQJCILjAACgCINBAAAACIPnAADsAAC8CIWBCITjAAC2CIVnAADsAAD-AAGKAACMCIynCIljCIcFAAACCIkHCIfBAAF0CIhhAADYCIjJAAC-AAGKAACMCIxJCIoFAAACCIwHCIrBAAAACIvpCIuhAADYAAGYAACKAACMAADCAAEGCJHlCJGFCI3nAADsCJBJCJAHCI7BAAAKCI9hAAEMCI_jAACgAAEEAAAuCJFBCJEjAADyAAD-AAC0AACmCJXFCJWnCJVHCJQJCJNBAAAKCJPjAAC-AAC2CJUjCJTBAAC8AAC0AADCAAAuAAEGAACmAABcCLhTCJcVAAAOCJeXAABUCKYdCJ_FCJifAABQCJkDAAACCJ0lCJnnAADsCJvjCJuHCJrBAADyCJtJAACgAADoAAE0CJzBCJyJAAAKAADuAADqCJ-HCJ9nCJ6jCJ5rAAG-AAFSCJ8rAAG-AAFSAADwAAE0CKBfAABQCKXDCKWHCKRlCKGnAADsCKMjCKJBAAC2CKLJAACgAAF8CKQBCKPJAAAAAADuAAC8CKVpCKUrAAFAAAFSAAEgAADOAAE6CK2FCKjnCKcDAAACCKifCKhhCKgHAAEYAAGsAAB0AABcCK1fCK0hCKtJCKoBAAAKCKqDAAACCKsHAAEYAAGsCKzjCKwDAAACCKyHAAEYAAGsAADuAAB0AABcCLgHCLffCLehCLLnCLCJCK9BAAB-CK_jAAC-CLBlAADsAADACLKBCLJDCLGjAAF0CLIlAADsAAGuAABSAAF8CLVBCLOJAAB-CLUjCLTDCLSlAAC2AADGAABSAADuCLdjCLcDCLbJCLalAACgAADGAAF8AABSAAC8AAB0AABcAADOCLvdCLoXCLlVAABCCLnhAABWAABqCLslCLrfAABQAAAqCLufAABQAAAqCMXFCMKlCLzDAAACCMJVCL2XAABCCMIHCL_BCL6JAAAKCL8jAADyCL-nAADsAAGgCMHJCMCjAACgCMGfCMFhAAEYAABYAAAqAAC0AAAuAAAcCMWVCMNXAABCCMPDAAACCMVHCMUfCMThAAEYAABYAAAqAAAuAAAcCNFVCMylCMxDCMqJCMdXAABCCMpHCMgBAAAACMijAACgCMofCMnhCMmnAADsAAC8AABYAAAqAAAwCMsnAADsCMwjCMvBAAC2AAGeAAGgAABSCNEDCM1XAABCCNDhCM-jCM9nCM6BAAF0CM8JAAC-AAGcAADGCNCJCNBBAAAAAADAAADCAABYAABSAAAcCSITCQxbCNYXCNLdAAAoCNNfAAAqCNRFCNQVAABCAABcCNXDCNUhAABYCNWVAABCAABcAACCCOqVCNbfAACACNddAAAcCN_FCNwnCNhDAABOCNpJCNkjAAC-CNmlAAD4CNoBAAAKAAC2CNtjCNsBAAC8AAAACNvlAAD4AACgCNyDAABOCN6jCN5lCN2BAAECCN4JAACGAAAAAAEACN-JCN9BAAAKAAD8AAD-COpDCOWjCOLnCOEBAAIGCOKHCOHJAAC-COJhAADYAAGKAACMCOVHCOUlCOPhAADYCORBAAC2COTJAACGAAGKAAEAAACMCOknCOfBCOeHCObJAACsCOdlAAD4AACgAACMCOjHCOilAAD4AAHcAACMCOoJCOnBAACsAAC8AAD-AACCCQEdCPXFCPGnCOvfAABQCOxDAABSCO9JCO0jAAC-CO8HCO3hAACqCO5BAAAKCO7lAADGAAC2AADUCPFHCPCjCPBBAAC8AAAACPElAADGAACgAADUCPIDAABSCPSjCPRlCPMfAABQCPOBAADACPQJAAEWAAAAAAEUCPWJCPVBAAAKAAESAADuCPtnCPalAADGCPsDCPlBCPefAABQCPkHCPhJAAH8CPjjAAG4AACgAADOCPrHCPqJCPpjAAC-AAIIAAF8AADOAAAkCQDHCQClCP7jCPyfAABQCP6DCP1hAADYCP3BAAC2CP5JAAEWAAF8AAAkCQBBCQAJCP_DAAH8AAAkAADuAAC8AAEUAADOCQwfCQjFCQWnCQJDAAEmCQLlAAHsCQRJCQQhCQPHAAEYAADUAAB0CQVjCQUBAAC8AAAAAACgCQihCQZDAAEmCQhlCQeJCQdpAAEgAAHGCQgpAAEgAAHGAAEUAAB0CQvHCQqlCQphCQoDAADMAAAkAAB0CQuDCQthAADMAAB0AAAkAADOAABcCSHfCQ0dAABQCRgVCRPFCQ4DAABOCRAJCQ7XAABCCQ_hCQ-HAAEYAADUAAB6CRIjCRHHCREXAABCCRGhAAEYAAB6AADUCROHCRNlCRMnAAD4AAC6AACgAADUCRZJCRYHCRTXAABCCRXDCRWhAAHmAAB6AABSAABICRfHCReDCRdhAAHmAAB6AABSAABICR-FCR9XCR8hCRlHAAEYCRxJCRqlCRpDAAEuAADUCRsBAAAKCRwjCRvDAAEuAADUAACeCR7BCR2jCR1DAAEuAADUCR6lCR5DAAEuAADUAACgAAAMAAB0AAEkCSGHCSFDCSEXCSDhAAAiAAB0AAEkAAAkAABIAAD6AACcCbZVCX6dCT7TCSUXCSPbAAAcCSRfAACwCSTLAABUAAD6CSWbAAAcCS4fCShFCSaDAABOCScLAAHYCSgHCSfhAACaAAB6AADUCSjLAAHYCS3HCSqnCSphCSoDAAEOAAACAAB6CSwjCSvDCSuhAAEOAAB6AAACCS2BCS1JCS0hAAB-AAB6AAC-AAC8AAAUCT6LCTfDCS8FAABOCTKjCTDlCTABAAC2CTCJAACgAAAKCTJrCTIpCTHHAAFAAAAUAAEgAAFSCTYJCTNBAAAACTXnCTQlAAD4CTWpCTVrCTUHAAFAAAAUAAFIAAEgAAC8CTeBCTdlCTcnAAD4AAC-AADmAAAKCT5HCT4FCTzlCTojCTlBAAECCTnJAACgAADoCTwJCTrBAAIgCTvpCTurAAImAAH2AAH0CTynAAD4AAC-CT3rCT2pAAImAAEgAAFSAAHSAAE0AAD6CUfXCUGFCUDbCUADAABSCUCLAADKAACcCUFhAACYAABqCUeLCUJbAADKCUdDCUSnCUNlAAHKCUPfAACwCURpAAHGAAEgCUYjCUXHCUWhAACYAABqAAAUCUcJCUbBAAAAAAC8AAC-AAB4AACcCX5LCWIbCVVlCU2DCUlfAABKCUnFAABSCUtjCUqBAAC2CUsJAACgAAAKCUzBCUwJAAAACUynAADGAAC-CU1nAADGAAC8CVGJCU5fAABKCVFHCVEFCU9jAACgCU_hAACqCVBBAADECVDnAADGAADIAAB4AAAuCVUBCVTFCVKjAADACVSHCVNfAABKCVPhAACqCVRnAADGAAC-AAAuAAB4AAC0CVvDCVijCVZFAABSCVhnCVcfAABKCVeBAAG4CVgJAAC6AAAKAAC4CVuJCVlBAAAACVtHCVoFAABSCVspCVrrAAFAAAEeAAEcAAFoAADCCWHHCV8JCV7FCV0BAADECV6jCV3fAABKCV5nAAC6AAC4AAC2AAB4CWGjCWFFCWEBCWBfAABKCWDnAAC8AAC4AAC0AAB4AADCAAAuCXgDCW3lCWeFCWdfCWchCWPHAACaCWVjCWSBAAC2CWUJAACgAAAMCWXnAAEiCWbJCWaBAAAAAAFmAAC-AABYAAAqCWqBCWhJAAAACWjjAAC2CWpnCWohCWnHAAGmAAAUAABYAAC-CWujCWtJAACgAAAKCW2JCW1nCW0hCWzHAAGmAAAUAABYAAC8AAAKCXfhCXOJCXNfCXEHCW9FAACaCW_BAAAACXDnCXCpAAG6AAEcAAC4CXMnCXHBAAAACXLjCXKFAAFiAAAUAAFoAAC4AAAqCXejCXdfCXYFCXTHAACaCXXBCXWnAAC8AAC4AAAMCXcnCXbpAAG6AAEcAAC4AAAqAADCAABYCX4HCXxlCXoBCXnFCXmhAACqAABYAAB4CXwJCXrjAACgCXvFCXuhAACqAABYAAB4AAC0CX3fCX2hCX1FAACaAAB4AABYAAAqAAAuAAB2CbYfCZtbCZqTCX_XAAAqCYzFCYYJCYDBAAF4CYNlCYMhCYHLAABKCYJDAABOCYLHAAFuAADUAABuCYPLAABKCYRDAABOCYXHCYWnCYVhAAFuAABuAADsAADUCYmlCYbDAABOCYlhCYepAAEgCYkjCYhBAAECCYjHAAFuAAAMAAFOAABuCYwjCYpDAABOCYrLAABKCYvHCYuhAAFuAABuAADUCYyLAABKAACgCZPjCZCJCY3LAABKCY5lAAGACZBDCY8BAAHqCZAHCY_hAADMAABuAAAUAAACCZOhCZLDCZKBCZHlAAC2CZJHAADMAAAUAAAKCZNLAABKAAACAABuCZfBCZWJCZVHCZUhAAB-AABuAAAUCZclCZbhCZapAAEgAAFOAABuCZeLAABKAACgCZpJCZmlCZlhCZkpAAEgAAFKAABuCZoLAABKAADyAAAKCZsLAABKAACcCbXTCaklCaHFCZ0XCZzLAABUAAA4CZ2DAABOCaGLCZ_JCZ6jAACgCZ8BAAIgCZ-nAAD4AAG4CaDjCaCBAAECAAH8CaFnAAD4AAC-AAA4CajLCaWJCaLXAABUCaNjAACgCaTBCaSHCaRDAAAAAABSAAAUCaVnAAD4AAC8CaiBCaZnAAD4CahHCacXAABUCagjCafDAAC2AABSAAC-AAAUAAAKAAA4CbWLCbBFCa0JCapBAAIgCarDAABOCazjCayhCavXAABUCaxnAAHQAADGAABuAAC2CbAjCa3DAABOCa_hCa-BCa7XAABUCa9nAAC8AADGAAH8AABuAAEWCbNjCbMhCbLnCbGJAAHQCbKBCbJDAAIGAABSAAAKAADGAABuCbVBCbUJCbThCbSHAAB-AAAUAABuAAEWAADAAAA4AABiAAA0AACuCg2fCg1XCdaTCbpVCbgdAACwCbibAAAqCbopCbllAAEcCbnnAAHGAADGAABgCdZpCbsbAAAqCcgdCcHFCbwDAACmCbylAAEcCcCLCb_jCb2JAAI0Cb4BAACKCb-HCb7hAACaCb9NAADkAACuAAAMCcBNAADkAACuCcGHCcFhAACaAAB6AADUCcfNCcKlAAEcCccDCcVJCcOjAACkCcUHCcRBAAIuCcTnAAG6AAC8AADQCcbHCcYrAAIyCcahAAAiAAEIAADQCceLAADkAAAkAACuCcilAAEcCdYNCdRFCc-JCctLCcojAAI0CcqDAAACCcsBAAAKAAC2Cc9hCcwBAAAKCc4HCczDAAAiCc3nCc2jAAC-AAC2AADGCc8jCc7nAAC-AADGAACeAAB0CdQjCdJDCdIhCdDHAAAiCdHBCdGnAAC8AADGAAAMAAB0CdPBCdOhCdNnAAC8AADGAAB0AAGwAAGuCdXDCdWHCdVhAAAiAAB0AADQAABSAACuAABgCfUVCfTpCdedAACwCegbCdhlAAEgCd_DCd0jCdlBAAH0CdnFAAE6CdvHCdqhAADMCduNCdtJAAIAAAGaAABuCdzNCdyJAAIAAAAMAAAUCd2FAAE6Cd8HCd5hAADMCd7nAAHGAAGUCd-nAAHGAAGWCeRFCeIjCeHLCeEJAAIQCeGBAAIKAAGqAACcCeQHCePJCeOLCeNBAAIOAAC2AACcAAF-AAAuCefHCeeNCeZJCeWjAAIACeYnAAHGAAEiCedjCecnAAHGAAEiAAF-AAB4AAAuCe6FCe5NCeknAAHGCewJCevlCeuLCepBAAAKCerDAAACCetjAACgAAG4AACcAADGCe4jCezBAAIKCe3DCe2lAAEwAADGAAGqAAGgAABiCfSNCfRHCe-nAAHGCfGJCfFhCfCjAAIACfEBAAG0AAC8AABqCfQjCfPhCfOBCfNDCfMlAAC2AADGAABSAAGeAABqAAGgAAAwAABiAABgCg0NCgzLCgEdCfblCfapAADWAABgCfzFCfqJCffbAAA4CfppCfijAACkCfkDAAACCfoHCfnhAACaAABqAAAuAABgCfyjCfxpCfuBAACKCfwDAAACAAGqAABgAAF-Cf9JCf8nCf3jAAC-Cf7DCf6BAAAAAAECAABOAAD4CgDjCgCpCgBnAAG6AAD4AABgAAF-CgcFCgbbCgKlCgJpAAEgAABgCgMDAAACCgUJCgTnCgQjAAC-CgSBAAAKAAC2AAD4CgajCgZhCgYHAAEMAAAuAAB0AAF-AAAcCgybCghlCggpAAEgAABgCgxDCgoJCgnhCgmHAADMAADQAAB0CgwjCgvBCguhCgtHAADMAADQAAB0AAF8AAF-AABOAAAcAACcAACuAAAIAAGy"⟩


end FiniteTopology.R865ElevenRoofFiveOriginalMixed.Model0941
