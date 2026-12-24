module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow035
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow041
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow030
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow015

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_006681 : ColourForcesClause fixedClauses [3] [4, 5] := by
  exact colour_tree_join 6 forces_006682 forces_008297
theorem forces_003535 : ColourForcesClause fixedClauses [3] [5] := by
  exact colour_tree_join 4 forces_003536 forces_006681
theorem forces_000001 : ColourForcesClause fixedClauses [3] [] := by
  exact colour_tree_join 5 forces_000002 forces_003535
theorem forces_009879 : ColourForcesClause fixedClauses [2, 1, 6, 4, 5] [3] := by
  exact ColourTree.check_sound (.leaf 92) [2, 1, 6, 4, 5] [3] (by decide +kernel)
theorem forces_009882 : ColourForcesClause fixedClauses [10, 0, 1, 6, 4, 5] [2, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 13 (.leaf 53) (.pivot 7 (.leaf 93) (.pivot 8 (.leaf 15) (.pivot 15 (.leaf 40) (.pivot 11 (.leaf 130) (.pivot 19 (.leaf 131) (.pivot 16 (.leaf 115) (.pivot 12 (.leaf 129) (.pivot 20 (.leaf 137) (.leaf 71)))))))))) (.pivot 7 (.leaf 93) (.pivot 13 (.pivot 9 (.leaf 101) (.pivot 22 (.leaf 54) (.pivot 12 (.leaf 38) (.pivot 15 (.leaf 40) (.pivot 20 (.leaf 37) (.pivot 17 (.leaf 109) (.pivot 8 (.leaf 15) (.pivot 11 (.leaf 34) (.pivot 16 (.leaf 115) (.pivot 19 (.leaf 35) (.leaf 71))))))))))) (.pivot 22 (.pivot 16 (.leaf 115) (.pivot 15 (.leaf 40) (.pivot 8 (.leaf 15) (.pivot 21 (.leaf 100) (.pivot 11 (.leaf 119) (.pivot 19 (.leaf 120) (.pivot 9 (.leaf 101) (.pivot 17 (.leaf 109) (.leaf 132))))))))) (.pivot 15 (.leaf 40) (.pivot 8 (.leaf 15) (.pivot 16 (.leaf 115) (.pivot 21 (.pivot 11 (.leaf 98) (.pivot 19 (.leaf 99) (.pivot 9 (.leaf 101) (.pivot 12 (.leaf 89) (.pivot 20 (.leaf 90) (.leaf 71)))))) (.pivot 9 (.leaf 101) (.pivot 17 (.leaf 109) (.pivot 11 (.pivot 12 (.leaf 20) (.pivot 20 (.leaf 26) (.leaf 67))) (.pivot 19 (.pivot 12 (.leaf 21) (.pivot 20 (.leaf 28) (.leaf 67))) (.leaf 132))))))))))))) [10, 0, 1, 6, 4, 5] [2, 3] (by decide +kernel)
theorem forces_009980 : ColourForcesClause fixedClauses [13, 0, 1, 6, 4, 5] [10, 2, 3] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 7 (.leaf 84) (.pivot 8 (.leaf 9) (.pivot 12 (.leaf 38) (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 37) (.pivot 11 (.leaf 34) (.pivot 15 (.leaf 138) (.pivot 19 (.leaf 35) (.leaf 71))))))))) (.pivot 11 (.leaf 34) (.pivot 12 (.leaf 38) (.pivot 20 (.leaf 37) (.pivot 16 (.pivot 18 (.leaf 118) (.pivot 22 (.leaf 54) (.pivot 7 (.leaf 81) (.pivot 14 (.leaf 53) (.pivot 15 (.leaf 10) (.pivot 19 (.leaf 35) (.leaf 128))))))) (.pivot 8 (.pivot 7 (.leaf 0) (.pivot 19 (.leaf 35) (.pivot 15 (.leaf 8) (.pivot 14 (.leaf 53) (.pivot 18 (.leaf 198) (.pivot 22 (.leaf 54) (.leaf 128))))))) (.pivot 19 (.leaf 35) (.pivot 14 (.leaf 53) (.pivot 18 (.pivot 7 (.leaf 95) (.pivot 15 (.leaf 136) (.leaf 71))) (.pivot 22 (.leaf 54) (.leaf 56))))))))))) [13, 0, 1, 6, 4, 5] [10, 2, 3] (by decide +kernel)
theorem forces_010046 : ColourForcesClause fixedClauses [7, 0, 1, 6, 4, 5] [13, 10, 2, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 22 (.leaf 119) (.pivot 18 (.leaf 95) (.pivot 14 (.leaf 130) (.pivot 17 (.leaf 85) (.pivot 9 (.leaf 84) (.pivot 21 (.leaf 98) (.leaf 57))))))) (.pivot 18 (.leaf 95) (.pivot 9 (.leaf 84) (.pivot 17 (.leaf 85) (.pivot 21 (.pivot 22 (.leaf 100) (.pivot 14 (.leaf 69) (.pivot 19 (.leaf 99) (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 81) (.pivot 12 (.leaf 89) (.pivot 20 (.leaf 90) (.leaf 56)))))))) (.pivot 22 (.pivot 16 (.leaf 81) (.pivot 19 (.leaf 120) (.pivot 8 (.leaf 0) (.pivot 12 (.leaf 96) (.pivot 20 (.leaf 97) (.leaf 67)))))) (.pivot 14 (.pivot 19 (.leaf 131) (.pivot 8 (.leaf 0) (.pivot 16 (.leaf 81) (.pivot 12 (.leaf 129) (.pivot 20 (.leaf 137) (.leaf 67)))))) (.leaf 57)))))))) [7, 0, 1, 6, 4, 5] [13, 10, 2, 3] (by decide +kernel)
theorem forces_010108 : ColourForcesClause fixedClauses [22, 0, 1, 6, 4, 5] [7, 13, 10, 2, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 96) (.pivot 16 (.leaf 121) (.pivot 21 (.leaf 100) (.pivot 20 (.leaf 97) (.pivot 8 (.pivot 15 (.leaf 8) (.pivot 18 (.leaf 198) (.pivot 11 (.leaf 119) (.pivot 19 (.leaf 120) (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.leaf 132))))))) (.pivot 11 (.leaf 119) (.pivot 15 (.pivot 9 (.leaf 138) (.pivot 17 (.leaf 32) (.leaf 67))) (.pivot 19 (.leaf 120) (.leaf 71))))))))) [22, 0, 1, 6, 4, 5] [7, 13, 10, 2, 3] (by decide +kernel)

#print axioms forces_006681
#print axioms forces_003535
#print axioms forces_000001
#print axioms forces_009879
#print axioms forces_009882
#print axioms forces_009980
#print axioms forces_010046
#print axioms forces_010108
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
