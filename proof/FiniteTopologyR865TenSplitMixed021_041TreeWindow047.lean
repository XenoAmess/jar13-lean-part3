module

public import FiniteTopologyR865TenSplitMixed021_041TreeData
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow046
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow045
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow043
public import FiniteTopologyR865TenSplitMixed021_041TreeWindow039

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed021_041
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012564 : ColourForcesClause fixedClauses [16, 0] [20, 15, 10, 5] := by
  exact colour_tree_join 6 forces_012565 forces_012868
theorem forces_012923 : ColourForcesClause fixedClauses [0] [16, 20, 15, 10, 5] := by
  exact ColourTree.check_sound (.pivot 17 (.pivot 7 (.pivot 12 (.pivot 22 (.pivot 2 (.pivot 18 (.pivot 6 (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 9 (.pivot 14 (.leaf 145) (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 52) (.leaf 144)) (.leaf 9)) (.leaf 99))) (.pivot 14 (.pivot 24 (.pivot 21 (.pivot 23 (.leaf 121) (.leaf 144)) (.leaf 9)) (.leaf 80)) (.leaf 78))) (.leaf 6)) (.leaf 3)) (.leaf 146)) (.leaf 8)) (.pivot 6 (.pivot 8 (.pivot 11 (.pivot 13 (.pivot 9 (.pivot 14 (.leaf 145) (.leaf 259)) (.leaf 260)) (.leaf 6)) (.leaf 3)) (.leaf 146)) (.leaf 8))) (.pivot 9 (.pivot 8 (.pivot 6 (.pivot 14 (.pivot 11 (.pivot 13 (.leaf 145) (.leaf 6)) (.leaf 3)) (.leaf 213)) (.leaf 8)) (.leaf 146)) (.leaf 164))) (.leaf 186)) (.leaf 137)) (.leaf 178)) (.pivot 7 (.pivot 9 (.pivot 6 (.pivot 8 (.pivot 14 (.pivot 11 (.pivot 12 (.pivot 13 (.leaf 145) (.leaf 6)) (.leaf 137)) (.leaf 3)) (.leaf 149)) (.leaf 146)) (.leaf 8)) (.leaf 165)) (.leaf 178))) [0] [16, 20, 15, 10, 5] (by decide +kernel)
theorem forces_012563 : ColourForcesClause fixedClauses [0] [20, 15, 10, 5] := by
  exact colour_tree_join 16 forces_012564 forces_012923
theorem forces_011917 : ColourForcesClause fixedClauses [0] [15, 10, 5] := by
  exact colour_tree_join 20 forces_011918 forces_012563
theorem forces_010697 : ColourForcesClause fixedClauses [0] [10, 5] := by
  exact colour_tree_join 15 forces_010698 forces_011917
theorem forces_008421 : ColourForcesClause fixedClauses [0] [5] := by
  exact colour_tree_join 10 forces_008422 forces_010697
theorem forces_013006 : ColourForcesClause fixedClauses [16, 20, 15, 10] [0, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 137) (.pivot 14 (.pivot 17 (.leaf 149) (.pivot 22 (.leaf 150) (.pivot 2 (.leaf 213) (.pivot 7 (.leaf 250) (.leaf 21))))) (.pivot 11 (.leaf 3) (.pivot 13 (.leaf 6) (.pivot 1 (.pivot 2 (.pivot 21 (.leaf 9) (.pivot 3 (.pivot 4 (.pivot 24 (.leaf 187) (.pivot 23 (.leaf 144) (.pivot 22 (.leaf 186) (.leaf 121)))) (.pivot 6 (.pivot 22 (.leaf 186) (.pivot 23 (.leaf 144) (.pivot 24 (.leaf 187) (.leaf 121)))) (.leaf 94))) (.pivot 7 (.pivot 22 (.leaf 186) (.pivot 24 (.leaf 187) (.pivot 23 (.leaf 144) (.leaf 121)))) (.leaf 67)))) (.pivot 6 (.pivot 7 (.pivot 21 (.leaf 9) (.pivot 8 (.pivot 22 (.leaf 186) (.pivot 23 (.leaf 144) (.pivot 24 (.leaf 255) (.leaf 121)))) (.leaf 48))) (.leaf 21)) (.leaf 47))) (.pivot 9 (.pivot 6 (.pivot 7 (.pivot 24 (.leaf 255) (.pivot 8 (.pivot 21 (.leaf 9) (.pivot 22 (.leaf 186) (.pivot 23 (.leaf 144) (.leaf 121)))) (.leaf 4))) (.leaf 71)) (.leaf 0)) (.leaf 72))))))) [16, 20, 15, 10] [0, 5] (by decide +kernel)
theorem forces_013086 : ColourForcesClause fixedClauses [17, 20, 15, 10] [16, 0, 5] := by
  exact ColourTree.check_sound (.pivot 21 (.leaf 263) (.pivot 11 (.leaf 58) (.pivot 1 (.pivot 13 (.leaf 244) (.pivot 12 (.leaf 243) (.pivot 14 (.leaf 245) (.pivot 3 (.pivot 2 (.pivot 4 (.pivot 23 (.leaf 307) (.pivot 22 (.leaf 248) (.pivot 24 (.leaf 270) (.leaf 121)))) (.pivot 6 (.pivot 23 (.leaf 269) (.pivot 22 (.leaf 248) (.pivot 24 (.leaf 270) (.leaf 121)))) (.leaf 94))) (.pivot 8 (.pivot 6 (.pivot 23 (.leaf 269) (.pivot 22 (.leaf 248) (.pivot 24 (.leaf 270) (.leaf 121)))) (.leaf 47)) (.leaf 48))) (.pivot 7 (.pivot 6 (.pivot 8 (.pivot 9 (.pivot 23 (.leaf 269) (.pivot 22 (.leaf 248) (.pivot 24 (.leaf 270) (.leaf 121)))) (.leaf 65)) (.leaf 18)) (.leaf 15)) (.leaf 19)))))) (.pivot 6 (.pivot 7 (.pivot 12 (.leaf 243) (.pivot 9 (.pivot 8 (.pivot 13 (.leaf 301) (.pivot 14 (.leaf 245) (.pivot 22 (.leaf 248) (.pivot 23 (.leaf 269) (.pivot 24 (.leaf 270) (.leaf 121)))))) (.leaf 4)) (.leaf 73))) (.leaf 71)) (.leaf 0))))) [17, 20, 15, 10] [16, 0, 5] (by decide +kernel)

#print axioms forces_012564
#print axioms forces_012923
#print axioms forces_012563
#print axioms forces_011917
#print axioms forces_010697
#print axioms forces_008421
#print axioms forces_013006
#print axioms forces_013086
end FiniteTopology.R865TenTargetReplay.SplitMixed021_041
