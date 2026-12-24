module

public import FiniteTopologyModernThirteenDeepSevenSameTenCoreFirstLookup
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute

open DeepEightSeedForms DeepEightCatalogue

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def indices6_5 : List Nat := [1101, 12, 788, 386, 1069, 66, 1047, 645, 1094]

theorem at6_5 :
    let seed := rowsForSeed 7 6
    (beatInsertionDescriptorsAt 10 seed 5).map (appendDownUp 10 seed) =
      inputRows indices6_5 := by decide +kernel

def indices6_6 : List Nat := [1100, 13, 792, 390, 1070, 70, 1048, 646, 1095]

theorem at6_6 :
    let seed := rowsForSeed 7 6
    (beatInsertionDescriptorsAt 10 seed 6).map (appendDownUp 10 seed) =
      inputRows indices6_6 := by decide +kernel

def indices6_7 : List Nat := [1099, 14, 800, 398, 1071, 78, 1049, 647, 1096]

theorem at6_7 :
    let seed := rowsForSeed 7 6
    (beatInsertionDescriptorsAt 10 seed 7).map (appendDownUp 10 seed) =
      inputRows indices6_7 := by decide +kernel

def indices6_8 : List Nat := [1098, 15, 816, 414, 1072, 94, 1050, 648, 1097]

theorem at6_8 :
    let seed := rowsForSeed 7 6
    (beatInsertionDescriptorsAt 10 seed 8).map (appendDownUp 10 seed) =
      inputRows indices6_8 := by decide +kernel

def indices6_9 : List Nat := [1074, 17, 848, 446, 1073]

theorem at6_9 :
    let seed := rowsForSeed 7 6
    (beatInsertionDescriptorsAt 10 seed 9).map (appendDownUp 10 seed) =
      inputRows indices6_9 := by decide +kernel

#print axioms at6_5
#print axioms at6_6
#print axioms at6_7
#print axioms at6_8
#print axioms at6_9

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame.TenCoreFirstRoute
