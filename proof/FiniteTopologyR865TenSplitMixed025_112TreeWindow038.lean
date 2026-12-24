module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow037
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow036

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_008971 : ColourForcesClause fixedClauses [12, 1, 3] [10, 2, 0, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 7 (.pivot 15 (.pivot 22 (.pivot 9 (.pivot 17 (.pivot 20 (.pivot 8 (.pivot 16 (.pivot 11 (.pivot 19 (.leaf 71) (.pivot 13 (.pivot 21 (.leaf 67) (.leaf 179)) (.leaf 173))) (.pivot 13 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 102))) (.leaf 115)) (.leaf 15)) (.pivot 11 (.pivot 19 (.pivot 8 (.pivot 13 (.pivot 21 (.leaf 132) (.leaf 90)) (.leaf 37)) (.leaf 15)) (.leaf 284)) (.leaf 311))) (.leaf 109)) (.leaf 101)) (.pivot 16 (.pivot 20 (.pivot 8 (.pivot 11 (.pivot 19 (.leaf 71) (.leaf 373)) (.leaf 260)) (.leaf 15)) (.leaf 97)) (.leaf 115))) (.leaf 202)) (.leaf 256)) (.pivot 11 (.pivot 16 (.pivot 8 (.pivot 20 (.pivot 7 (.pivot 19 (.pivot 15 (.leaf 71) (.leaf 202)) (.leaf 223)) (.leaf 256)) (.leaf 137)) (.leaf 15)) (.leaf 115)) (.leaf 222))) [12, 1, 3] [10, 2, 0, 6, 4, 5] (by decide +kernel)
theorem forces_008713 : ColourForcesClause fixedClauses [12, 1, 3] [2, 0, 6, 4, 5] := by
  exact colour_tree_join 10 forces_008714 forces_008971
theorem forces_009036 : ColourForcesClause fixedClauses [1, 3] [12, 2, 0, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 10 (.pivot 11 (.pivot 22 (.pivot 14 (.pivot 18 (.pivot 19 (.pivot 7 (.pivot 15 (.leaf 128) (.pivot 16 (.pivot 13 (.pivot 21 (.pivot 9 (.pivot 17 (.leaf 57) (.leaf 13)) (.leaf 6)) (.leaf 89)) (.leaf 38)) (.leaf 283))) (.pivot 9 (.pivot 17 (.pivot 13 (.pivot 21 (.leaf 57) (.leaf 89)) (.leaf 38)) (.leaf 12)) (.leaf 3))) (.leaf 282)) (.pivot 9 (.pivot 17 (.pivot 19 (.pivot 16 (.pivot 13 (.pivot 21 (.pivot 7 (.pivot 15 (.leaf 132) (.leaf 185)) (.leaf 255)) (.leaf 89)) (.leaf 38)) (.leaf 118)) (.leaf 282)) (.leaf 70)) (.leaf 106))) (.leaf 129)) (.leaf 96)) (.leaf 310)) (.pivot 14 (.pivot 7 (.pivot 13 (.pivot 16 (.pivot 21 (.pivot 15 (.pivot 22 (.pivot 9 (.pivot 11 (.pivot 17 (.pivot 19 (.leaf 132) (.leaf 282)) (.leaf 109)) (.leaf 310)) (.leaf 101)) (.leaf 96)) (.leaf 202)) (.leaf 89)) (.leaf 115)) (.leaf 38)) (.leaf 246)) (.leaf 129))) (.pivot 10 (.pivot 7 (.pivot 22 (.pivot 14 (.pivot 18 (.pivot 11 (.pivot 15 (.pivot 19 (.leaf 128) (.leaf 282)) (.leaf 281)) (.leaf 310)) (.leaf 198)) (.leaf 129)) (.leaf 96)) (.leaf 197)) (.leaf 15))) [1, 3] [12, 2, 0, 6, 4, 5] (by decide +kernel)
theorem forces_008712 : ColourForcesClause fixedClauses [1, 3] [2, 0, 6, 4, 5] := by
  exact colour_tree_join 12 forces_008713 forces_009036
theorem forces_008650 : ColourForcesClause fixedClauses [1, 3] [0, 6, 4, 5] := by
  exact colour_tree_join 2 forces_008651 forces_008712
theorem forces_008298 : ColourForcesClause fixedClauses [1, 3] [6, 4, 5] := by
  exact colour_tree_join 0 forces_008299 forces_008650
theorem forces_009133 : ColourForcesClause fixedClauses [9, 14, 10, 13, 0, 2, 3] [1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 11 (.leaf 102) (.pivot 7 (.leaf 3) (.pivot 17 (.pivot 21 (.pivot 19 (.leaf 173) (.pivot 15 (.leaf 6) (.pivot 18 (.pivot 22 (.leaf 57) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 97)) (.leaf 121)) (.leaf 96)) (.leaf 317))) (.pivot 22 (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 257)) (.leaf 118)) (.leaf 237)) (.leaf 198)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 97)) (.leaf 118)) (.leaf 96)) (.leaf 198)))))) (.pivot 22 (.pivot 15 (.leaf 6) (.pivot 19 (.leaf 173) (.pivot 18 (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 90)) (.leaf 262)) (.leaf 89)) (.leaf 77)) (.leaf 108)))) (.leaf 100))) (.pivot 22 (.pivot 18 (.pivot 15 (.leaf 6) (.pivot 19 (.leaf 173) (.pivot 21 (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 258)) (.leaf 127)) (.leaf 238)) (.leaf 14)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 90)) (.leaf 127)) (.leaf 89)) (.leaf 14))))) (.leaf 70)) (.leaf 111))))) [9, 14, 10, 13, 0, 2, 3] [1, 6, 4, 5] (by decide +kernel)
theorem forces_009218 : ColourForcesClause fixedClauses [14, 10, 13, 0, 2, 3] [9, 1, 6, 4, 5] := by
  exact ColourTree.check_sound (.pivot 7 (.leaf 389) (.pivot 11 (.leaf 102) (.pivot 22 (.pivot 18 (.pivot 15 (.leaf 33) (.pivot 17 (.pivot 19 (.leaf 173) (.pivot 21 (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 264)) (.leaf 11)) (.leaf 304)) (.leaf 9)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 90)) (.leaf 11)) (.leaf 89)) (.leaf 9)))) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 56) (.leaf 258)) (.leaf 11)) (.leaf 238)) (.leaf 9)))) (.leaf 106)) (.leaf 110)))) [14, 10, 13, 0, 2, 3] [9, 1, 6, 4, 5] (by decide +kernel)

#print axioms forces_008971
#print axioms forces_008713
#print axioms forces_009036
#print axioms forces_008712
#print axioms forces_008650
#print axioms forces_008298
#print axioms forces_009133
#print axioms forces_009218
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
