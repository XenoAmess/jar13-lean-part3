module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstLookup
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def indices7_5 : List Nat := [1115, 22, 916, 514, 1077, 130, 1053, 651, 1106]

theorem at7_5 :
    let seed := rowsForSeed 7 7
    (beatInsertionDescriptorsAt 10 seed 5).map (appendDownUp 10 seed) =
      inputRows indices7_5 := by decide +kernel

def indices7_6 : List Nat := [1114, 23, 920, 518, 1078, 134, 1054, 652, 1107]

theorem at7_6 :
    let seed := rowsForSeed 7 7
    (beatInsertionDescriptorsAt 10 seed 6).map (appendDownUp 10 seed) =
      inputRows indices7_6 := by decide +kernel

def indices7_7 : List Nat := [1113, 24, 928, 526, 1079, 142, 1055, 653, 1108]

theorem at7_7 :
    let seed := rowsForSeed 7 7
    (beatInsertionDescriptorsAt 10 seed 7).map (appendDownUp 10 seed) =
      inputRows indices7_7 := by decide +kernel

def indices7_8 : List Nat := [1112, 25, 944, 542, 1080, 158, 1056, 654, 1109]

theorem at7_8 :
    let seed := rowsForSeed 7 7
    (beatInsertionDescriptorsAt 10 seed 8).map (appendDownUp 10 seed) =
      inputRows indices7_8 := by decide +kernel

def indices7_9 : List Nat := [1111, 26, 976, 574, 1081, 190, 1057, 655, 1110]

theorem at7_9 :
    let seed := rowsForSeed 7 7
    (beatInsertionDescriptorsAt 10 seed 9).map (appendDownUp 10 seed) =
      inputRows indices7_9 := by decide +kernel

#print axioms at7_5
#print axioms at7_6
#print axioms at7_7
#print axioms at7_8
#print axioms at7_9

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute
