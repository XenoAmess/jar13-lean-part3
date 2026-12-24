module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow045

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010882 : ColourForcesClause fixedClauses [14, 2, 0, 6, 4, 5] [22, 7, 10, 12, 1, 3] := by
  exact ColourTree.check_sound (.pivot 20 (.leaf 137) (.pivot 15 (.pivot 8 (.leaf 281) (.pivot 16 (.leaf 283) (.pivot 13 (.leaf 53) (.pivot 21 (.leaf 69) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 13) (.leaf 67))))))) (.pivot 13 (.leaf 53) (.pivot 21 (.leaf 69) (.pivot 18 (.pivot 8 (.leaf 198) (.pivot 16 (.leaf 118) (.pivot 9 (.leaf 106) (.pivot 17 (.leaf 70) (.leaf 67))))) (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.pivot 11 (.leaf 222) (.pivot 19 (.leaf 223) (.leaf 132))))) (.pivot 16 (.pivot 9 (.leaf 11) (.pivot 11 (.leaf 222) (.pivot 17 (.leaf 127) (.pivot 19 (.leaf 223) (.leaf 132))))) (.pivot 11 (.leaf 222) (.pivot 19 (.leaf 223) (.leaf 71)))))))))) [14, 2, 0, 6, 4, 5] [22, 7, 10, 12, 1, 3] (by decide +kernel)
theorem forces_010937 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [14, 22, 7, 10, 12, 1, 3] := by
  exact ColourTree.check_sound (.pivot 18 (.pivot 15 (.leaf 185) (.pivot 20 (.pivot 9 (.leaf 106) (.pivot 11 (.leaf 311) (.pivot 17 (.leaf 70) (.pivot 19 (.leaf 284) (.pivot 13 (.leaf 37) (.pivot 21 (.leaf 90) (.leaf 132))))))) (.pivot 8 (.leaf 198) (.pivot 16 (.leaf 118) (.pivot 11 (.pivot 13 (.leaf 102) (.pivot 21 (.leaf 103) (.pivot 9 (.leaf 106) (.pivot 17 (.leaf 70) (.leaf 67))))) (.pivot 19 (.pivot 9 (.leaf 106) (.pivot 13 (.leaf 173) (.pivot 17 (.leaf 70) (.pivot 21 (.leaf 179) (.leaf 67))))) (.leaf 71))))))) (.pivot 15 (.pivot 8 (.leaf 281) (.pivot 16 (.leaf 283) (.pivot 20 (.pivot 13 (.leaf 37) (.pivot 21 (.leaf 90) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 13) (.leaf 57))))) (.leaf 56)))) (.pivot 20 (.pivot 11 (.leaf 311) (.pivot 19 (.leaf 284) (.leaf 128))) (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.pivot 11 (.pivot 13 (.leaf 102) (.pivot 21 (.leaf 103) (.leaf 57))) (.pivot 19 (.pivot 13 (.leaf 173) (.pivot 21 (.leaf 179) (.leaf 57))) (.leaf 128))))) (.pivot 16 (.pivot 11 (.pivot 13 (.leaf 102) (.pivot 21 (.leaf 103) (.pivot 9 (.leaf 11) (.pivot 17 (.leaf 127) (.leaf 57))))) (.pivot 19 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 173) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 179) (.leaf 57))))) (.leaf 128))) (.leaf 56)))))) [2, 0, 6, 4, 5] [14, 22, 7, 10, 12, 1, 3] (by decide +kernel)
theorem forces_010881 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [22, 7, 10, 12, 1, 3] := by
  exact colour_tree_join 14 forces_010882 forces_010937
theorem forces_010847 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [7, 10, 12, 1, 3] := by
  exact colour_tree_join 22 forces_010848 forces_010881
theorem forces_010785 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [10, 12, 1, 3] := by
  exact colour_tree_join 7 forces_010786 forces_010847
theorem forces_010719 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [12, 1, 3] := by
  exact colour_tree_join 10 forces_010720 forces_010785
theorem forces_010627 : ColourForcesClause fixedClauses [2, 0, 6, 4, 5] [1, 3] := by
  exact colour_tree_join 12 forces_010628 forces_010719
theorem forces_011042 : ColourForcesClause fixedClauses [0, 6, 4, 5] [2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 10 (.leaf 15) (.pivot 9 (.leaf 9) (.pivot 14 (.leaf 129) (.pivot 20 (.pivot 16 (.pivot 22 (.leaf 96) (.pivot 18 (.leaf 118) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 89) (.leaf 57)))))) (.leaf 4)) (.leaf 193))))) (.pivot 9 (.pivot 10 (.leaf 101) (.pivot 13 (.leaf 38) (.pivot 14 (.leaf 129) (.leaf 367)))) (.leaf 1))) (.pivot 13 (.pivot 9 (.pivot 8 (.leaf 9) (.pivot 20 (.leaf 37) (.pivot 16 (.leaf 11) (.pivot 17 (.pivot 21 (.pivot 10 (.leaf 101) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 70) (.pivot 22 (.leaf 54) (.leaf 56))))) (.leaf 87)) (.leaf 145))))) (.pivot 16 (.pivot 10 (.leaf 115) (.pivot 14 (.leaf 53) (.leaf 353))) (.leaf 4))) (.leaf 212))) [0, 6, 4, 5] [2, 1, 3] (by decide +kernel)

#print axioms forces_010882
#print axioms forces_010937
#print axioms forces_010881
#print axioms forces_010847
#print axioms forces_010785
#print axioms forces_010719
#print axioms forces_010627
#print axioms forces_011042
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
