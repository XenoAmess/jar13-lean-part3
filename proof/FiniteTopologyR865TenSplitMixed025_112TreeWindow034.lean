module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow033

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007961 : ColourForcesClause fixedClauses [1, 6, 3] [11, 7, 2, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 15 (.pivot 10 (.leaf 47) (.pivot 14 (.pivot 8 (.leaf 366) (.leaf 197)) (.pivot 16 (.pivot 20 (.pivot 8 (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 18 (.leaf 51) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 12))) (.leaf 102)) (.leaf 3)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 12)) (.leaf 102)) (.leaf 3))) (.leaf 197)) (.leaf 311)) (.leaf 261)))) (.pivot 8 (.pivot 16 (.pivot 20 (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 10 (.leaf 301) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 12))) (.leaf 102)) (.leaf 3)) (.pivot 13 (.pivot 9 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 12)) (.leaf 3)) (.leaf 102))) (.leaf 311)) (.leaf 261)) (.leaf 197))) (.leaf 310)) [1, 6, 3] [11, 7, 2, 0, 4, 5] (by decide +kernel)
theorem forces_007895 : ColourForcesClause fixedClauses [1, 6, 3] [7, 2, 0, 4, 5] := by
  exact colour_tree_join 11 forces_007896 forces_007961
theorem forces_007699 : ColourForcesClause fixedClauses [1, 6, 3] [2, 0, 4, 5] := by
  exact colour_tree_join 7 forces_007700 forces_007895
theorem forces_007437 : ColourForcesClause fixedClauses [1, 6, 3] [0, 4, 5] := by
  exact colour_tree_join 2 forces_007438 forces_007699
theorem forces_008027 : ColourForcesClause fixedClauses [15, 7, 2, 6, 3] [1, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 47) (.pivot 14 (.leaf 66) (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 61) (.pivot 18 (.leaf 51) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 71) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 90)) (.leaf 142)) (.leaf 37)) (.leaf 140))) (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 167)) (.leaf 127)) (.leaf 166)) (.leaf 11)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 90)) (.leaf 127)) (.leaf 37)) (.leaf 11)))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 89)) (.leaf 141)) (.leaf 38)) (.leaf 139))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 162)) (.leaf 14)) (.leaf 78)) (.leaf 9))))) (.pivot 9 (.pivot 13 (.pivot 22 (.leaf 61) (.pivot 18 (.leaf 51) (.pivot 16 (.pivot 17 (.pivot 21 (.pivot 8 (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 28)) (.leaf 21)) (.leaf 163)) (.leaf 99)) (.leaf 165)) (.leaf 114)))) (.leaf 35)) (.leaf 164))) (.pivot 19 (.pivot 9 (.pivot 13 (.pivot 22 (.leaf 61) (.pivot 18 (.leaf 51) (.pivot 16 (.pivot 17 (.pivot 21 (.pivot 8 (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 26)) (.leaf 20)) (.leaf 159)) (.leaf 98)) (.leaf 161)) (.leaf 113)))) (.leaf 34)) (.leaf 160)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 22 (.leaf 61) (.pivot 16 (.pivot 8 (.pivot 12 (.pivot 20 (.leaf 67) (.leaf 26)) (.leaf 20)) (.leaf 159)) (.leaf 113))) (.leaf 98)) (.leaf 161)) (.leaf 34)) (.leaf 160)))))) [15, 7, 2, 6, 3] [1, 0, 4, 5] (by decide +kernel)
theorem forces_008150 : ColourForcesClause fixedClauses [7, 2, 6, 3] [15, 1, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 75) (.pivot 14 (.leaf 66) (.pivot 13 (.pivot 9 (.pivot 21 (.pivot 17 (.pivot 22 (.leaf 380) (.pivot 12 (.pivot 20 (.pivot 8 (.pivot 16 (.leaf 67) (.leaf 10)) (.leaf 8)) (.leaf 29)) (.leaf 25))) (.leaf 32)) (.leaf 168)) (.leaf 138)) (.leaf 39)))) [7, 2, 6, 3] [15, 1, 0, 4, 5] (by decide +kernel)
theorem forces_008026 : ColourForcesClause fixedClauses [7, 2, 6, 3] [1, 0, 4, 5] := by
  exact colour_tree_join 15 forces_008027 forces_008150
theorem forces_008173 : ColourForcesClause fixedClauses [2, 6, 3] [7, 1, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 15 (.pivot 10 (.leaf 47) (.pivot 14 (.leaf 65) (.pivot 12 (.pivot 8 (.pivot 19 (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.pivot 20 (.pivot 16 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 170)) (.leaf 85)) (.leaf 169)) (.leaf 84)) (.leaf 81)) (.leaf 83)))) (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 18 (.leaf 51) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 99)) (.leaf 85))) (.leaf 35)) (.leaf 84)) (.leaf 28)) (.leaf 81))) (.leaf 0)) (.leaf 24)))) (.pivot 9 (.pivot 10 (.pivot 13 (.leaf 291) (.pivot 8 (.pivot 12 (.leaf 299) (.leaf 38)) (.leaf 0))) (.pivot 14 (.leaf 65) (.pivot 13 (.pivot 12 (.pivot 8 (.pivot 17 (.pivot 21 (.pivot 18 (.leaf 176) (.pivot 16 (.pivot 20 (.leaf 67) (.leaf 29)) (.leaf 10))) (.leaf 168)) (.leaf 32)) (.leaf 0)) (.leaf 24)) (.leaf 39)))) (.leaf 84))) (.pivot 13 (.pivot 9 (.pivot 15 (.pivot 10 (.leaf 47) (.pivot 14 (.leaf 225) (.pivot 17 (.pivot 21 (.pivot 22 (.leaf 61) (.pivot 12 (.pivot 16 (.pivot 8 (.pivot 20 (.leaf 67) (.leaf 26)) (.leaf 0)) (.leaf 81)) (.leaf 20))) (.leaf 98)) (.leaf 85)))) (.pivot 17 (.pivot 21 (.pivot 19 (.pivot 10 (.leaf 313) (.pivot 22 (.leaf 123) (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 8 (.leaf 67) (.leaf 0)) (.leaf 26)) (.leaf 10)) (.leaf 20)))) (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 8 (.leaf 67) (.leaf 0)) (.leaf 26)) (.leaf 10)) (.leaf 20))) (.leaf 98)) (.leaf 32))) (.leaf 84)) (.leaf 34))) [2, 6, 3] [7, 1, 0, 4, 5] (by decide +kernel)

#print axioms forces_007961
#print axioms forces_007895
#print axioms forces_007699
#print axioms forces_007437
#print axioms forces_008027
#print axioms forces_008150
#print axioms forces_008026
#print axioms forces_008173
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
