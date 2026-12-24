module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstLookup
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def indices5_5 : List Nat := [1089, 2, 660, 258, 1060, 34, 1042, 640, 1084]

theorem at5_5 :
    let seed := rowsForSeed 7 5
    (beatInsertionDescriptorsAt 10 seed 5).map (appendDownUp 10 seed) =
      inputRows indices5_5 := by decide +kernel

def indices5_6 : List Nat := [1088, 3, 664, 262, 1061, 38, 1043, 641, 1085]

theorem at5_6 :
    let seed := rowsForSeed 7 5
    (beatInsertionDescriptorsAt 10 seed 6).map (appendDownUp 10 seed) =
      inputRows indices5_6 := by decide +kernel

def indices5_7 : List Nat := [1087, 4, 672, 270, 1062, 46, 1044, 642, 1086]

theorem at5_7 :
    let seed := rowsForSeed 7 5
    (beatInsertionDescriptorsAt 10 seed 7).map (appendDownUp 10 seed) =
      inputRows indices5_7 := by decide +kernel

def indices5_8 : List Nat := [1066, 6, 688, 286, 1063]

theorem at5_8 :
    let seed := rowsForSeed 7 5
    (beatInsertionDescriptorsAt 10 seed 8).map (appendDownUp 10 seed) =
      inputRows indices5_8 := by decide +kernel

def indices5_9 : List Nat := [1065, 7, 720, 318, 1064]

theorem at5_9 :
    let seed := rowsForSeed 7 5
    (beatInsertionDescriptorsAt 10 seed 9).map (appendDownUp 10 seed) =
      inputRows indices5_9 := by decide +kernel

#print axioms at5_5
#print axioms at5_6
#print axioms at5_7
#print axioms at5_8
#print axioms at5_9

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute
