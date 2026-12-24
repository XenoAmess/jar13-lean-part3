module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow044
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow043
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow042

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010430 : ColourForcesClause fixedClauses [1, 6, 4, 5] [13, 0, 2, 3] := by
  exact colour_tree_join 10 forces_010431 forces_010462
theorem forces_010302 : ColourForcesClause fixedClauses [1, 6, 4, 5] [0, 2, 3] := by
  exact colour_tree_join 13 forces_010303 forces_010430
theorem forces_009880 : ColourForcesClause fixedClauses [1, 6, 4, 5] [2, 3] := by
  exact colour_tree_join 0 forces_009881 forces_010302
theorem forces_009878 : ColourForcesClause fixedClauses [1, 6, 4, 5] [3] := by
  exact colour_tree_join 2 forces_009879 forces_009880
theorem forces_010628 : ColourForcesClause fixedClauses [12, 2, 0, 6, 4, 5] [1, 3] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 10 (.leaf 15) (.pivot 7 (.leaf 197) (.pivot 22 (.leaf 96) (.pivot 14 (.leaf 129) (.pivot 18 (.leaf 198) (.pivot 11 (.leaf 310) (.pivot 15 (.leaf 281) (.pivot 19 (.leaf 282) (.leaf 128))))))))) (.pivot 10 (.pivot 14 (.leaf 129) (.pivot 7 (.leaf 246) (.pivot 13 (.leaf 38) (.pivot 16 (.leaf 115) (.pivot 21 (.leaf 89) (.pivot 15 (.leaf 202) (.pivot 22 (.leaf 96) (.pivot 9 (.leaf 101) (.pivot 11 (.leaf 310) (.pivot 17 (.leaf 109) (.pivot 19 (.leaf 282) (.leaf 132)))))))))))) (.pivot 11 (.leaf 310) (.pivot 22 (.leaf 96) (.pivot 14 (.leaf 129) (.pivot 18 (.pivot 9 (.leaf 106) (.pivot 17 (.leaf 70) (.pivot 19 (.leaf 282) (.pivot 16 (.leaf 118) (.pivot 13 (.leaf 38) (.pivot 21 (.leaf 89) (.pivot 7 (.leaf 255) (.pivot 15 (.leaf 185) (.leaf 132))))))))) (.pivot 19 (.leaf 282) (.pivot 7 (.pivot 9 (.leaf 3) (.pivot 17 (.leaf 12) (.pivot 13 (.leaf 38) (.pivot 21 (.leaf 89) (.leaf 57))))) (.pivot 15 (.pivot 16 (.leaf 283) (.pivot 13 (.leaf 38) (.pivot 21 (.leaf 89) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 13) (.leaf 57)))))) (.leaf 128)))))))))) [12, 2, 0, 6, 4, 5] [1, 3] (by decide +kernel)
theorem forces_010720 : ColourForcesClause fixedClauses [10, 2, 0, 6, 4, 5] [12, 1, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 11 (.leaf 222) (.pivot 16 (.leaf 115) (.pivot 8 (.leaf 15) (.pivot 20 (.leaf 137) (.pivot 7 (.leaf 256) (.pivot 19 (.leaf 223) (.pivot 15 (.leaf 202) (.leaf 71)))))))) (.pivot 7 (.leaf 256) (.pivot 15 (.leaf 202) (.pivot 22 (.pivot 16 (.leaf 115) (.pivot 20 (.leaf 97) (.pivot 8 (.leaf 15) (.pivot 11 (.leaf 260) (.pivot 19 (.leaf 373) (.leaf 71)))))) (.pivot 9 (.leaf 101) (.pivot 17 (.leaf 109) (.pivot 20 (.pivot 11 (.leaf 311) (.pivot 19 (.leaf 284) (.pivot 8 (.leaf 15) (.pivot 13 (.leaf 37) (.pivot 21 (.leaf 90) (.leaf 132)))))) (.pivot 8 (.leaf 15) (.pivot 16 (.leaf 115) (.pivot 11 (.pivot 13 (.leaf 102) (.pivot 21 (.leaf 103) (.leaf 67))) (.pivot 19 (.pivot 13 (.leaf 173) (.pivot 21 (.leaf 179) (.leaf 67))) (.leaf 71)))))))))))) [10, 2, 0, 6, 4, 5] [12, 1, 3] (by decide +kernel)
theorem forces_010786 : ColourForcesClause fixedClauses [7, 2, 0, 6, 4, 5] [10, 12, 1, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 18 (.leaf 255) (.pivot 22 (.leaf 260) (.pivot 14 (.leaf 222) (.pivot 16 (.leaf 261) (.pivot 20 (.leaf 311) (.pivot 8 (.leaf 197) (.leaf 56))))))) (.pivot 8 (.leaf 197) (.pivot 16 (.leaf 261) (.pivot 18 (.leaf 255) (.pivot 20 (.pivot 19 (.leaf 284) (.pivot 13 (.leaf 37) (.pivot 21 (.leaf 90) (.pivot 9 (.leaf 3) (.pivot 17 (.leaf 12) (.pivot 14 (.leaf 137) (.pivot 22 (.leaf 97) (.leaf 57)))))))) (.pivot 14 (.pivot 19 (.leaf 223) (.pivot 9 (.leaf 3) (.pivot 13 (.leaf 53) (.pivot 17 (.leaf 12) (.pivot 21 (.leaf 69) (.leaf 67)))))) (.pivot 22 (.pivot 19 (.leaf 373) (.pivot 9 (.leaf 3) (.pivot 17 (.leaf 12) (.pivot 13 (.leaf 54) (.pivot 21 (.leaf 100) (.leaf 67)))))) (.leaf 56)))))))) [7, 2, 0, 6, 4, 5] [10, 12, 1, 3] (by decide +kernel)
theorem forces_010848 : ColourForcesClause fixedClauses [22, 2, 0, 6, 4, 5] [7, 10, 12, 1, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 54) (.pivot 21 (.leaf 100) (.pivot 16 (.leaf 121) (.pivot 20 (.leaf 97) (.pivot 8 (.pivot 15 (.leaf 281) (.pivot 18 (.leaf 198) (.pivot 11 (.leaf 260) (.pivot 19 (.leaf 373) (.pivot 9 (.leaf 9) (.pivot 17 (.leaf 14) (.leaf 132))))))) (.pivot 11 (.leaf 260) (.pivot 15 (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 13) (.leaf 67))) (.pivot 19 (.leaf 373) (.leaf 71))))))))) [22, 2, 0, 6, 4, 5] [7, 10, 12, 1, 3] (by decide +kernel)

#print axioms forces_010430
#print axioms forces_010302
#print axioms forces_009880
#print axioms forces_009878
#print axioms forces_010628
#print axioms forces_010720
#print axioms forces_010786
#print axioms forces_010848
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
