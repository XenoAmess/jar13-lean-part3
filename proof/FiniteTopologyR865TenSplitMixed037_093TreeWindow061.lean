module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow060
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow058

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016019 : ColourForcesClause fixedClauses [18, 17, 5] [2, 10, 6, 12, 0, 11] := by
  exact ColourTree.check_sound (.leaf 236) [18, 17, 5] [2, 10, 6, 12, 0, 11] (by decide +kernel)
theorem forces_015887 : ColourForcesClause fixedClauses [18, 17, 5] [10, 6, 12, 0, 11] := by
  exact colour_tree_join 2 forces_015888 forces_016019
theorem forces_015679 : ColourForcesClause fixedClauses [18, 17, 5] [6, 12, 0, 11] := by
  exact colour_tree_join 10 forces_015680 forces_015887
theorem forces_016020 : ColourForcesClause fixedClauses [17, 5] [18, 6, 12, 0, 11] := by
  exact ColourTree.check_sound (.pivot 19 (.pivot 7 (.leaf 11) (.pivot 21 (.pivot 20 (.pivot 22 (.pivot 10 (.leaf 148) (.pivot 9 (.leaf 93) (.pivot 8 (.leaf 12) (.pivot 1 (.pivot 13 (.pivot 2 (.pivot 3 (.pivot 4 (.leaf 39) (.leaf 143)) (.leaf 170)) (.leaf 236)) (.leaf 3)) (.leaf 168))))) (.pivot 2 (.pivot 8 (.leaf 12) (.leaf 57)) (.leaf 54))) (.leaf 125)) (.leaf 58))) (.pivot 8 (.pivot 2 (.pivot 20 (.leaf 97) (.pivot 1 (.pivot 7 (.pivot 10 (.pivot 22 (.leaf 67) (.pivot 14 (.pivot 21 (.leaf 66) (.pivot 9 (.pivot 15 (.pivot 16 (.pivot 13 (.leaf 177) (.leaf 13)) (.leaf 208)) (.leaf 35)) (.leaf 47))) (.leaf 210))) (.leaf 123)) (.leaf 36)) (.leaf 285))) (.leaf 286)) (.leaf 113))) [17, 5] [18, 6, 12, 0, 11] (by decide +kernel)
theorem forces_015678 : ColourForcesClause fixedClauses [17, 5] [6, 12, 0, 11] := by
  exact colour_tree_join 18 forces_015679 forces_016020
theorem forces_015302 : ColourForcesClause fixedClauses [17, 5] [12, 0, 11] := by
  exact colour_tree_join 6 forces_015303 forces_015678
theorem forces_014348 : ColourForcesClause fixedClauses [17, 5] [0, 11] := by
  exact colour_tree_join 12 forces_014349 forces_015302
theorem forces_016081 : ColourForcesClause fixedClauses [18, 13, 6, 12, 5] [17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 19 (.leaf 13) (.pivot 20 (.leaf 114) (.pivot 16 (.pivot 22 (.leaf 115) (.pivot 15 (.pivot 21 (.leaf 35) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.leaf 131))))) (.leaf 61)) (.leaf 20))) (.leaf 10))) (.leaf 63)))) (.pivot 19 (.leaf 13) (.leaf 64))) [18, 13, 6, 12, 5] [17, 0, 11] (by decide +kernel)

#print axioms forces_016019
#print axioms forces_015887
#print axioms forces_015679
#print axioms forces_016020
#print axioms forces_015678
#print axioms forces_015302
#print axioms forces_014348
#print axioms forces_016081
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
