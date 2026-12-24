module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow047
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow045

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011242 : ColourForcesClause fixedClauses [2, 6, 4, 5] [12, 0, 1, 3] := by
  exact colour_tree_join 10 forces_011243 forces_011270
theorem forces_011419 : ColourForcesClause fixedClauses [6, 4, 5] [2, 12, 0, 1, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 8 (.pivot 10 (.leaf 15) (.pivot 14 (.leaf 53) (.pivot 7 (.leaf 303) (.leaf 24)))) (.pivot 7 (.pivot 11 (.pivot 10 (.leaf 104) (.pivot 14 (.leaf 53) (.pivot 9 (.pivot 20 (.leaf 37) (.pivot 17 (.pivot 21 (.pivot 16 (.leaf 11) (.pivot 22 (.leaf 54) (.pivot 15 (.pivot 18 (.leaf 70) (.leaf 56)) (.leaf 8)))) (.leaf 87)) (.leaf 145))) (.leaf 1)))) (.leaf 20)) (.leaf 0))) (.leaf 212)) [6, 4, 5] [2, 12, 0, 1, 3] (by decide +kernel)
theorem forces_011241 : ColourForcesClause fixedClauses [6, 4, 5] [12, 0, 1, 3] := by
  exact colour_tree_join 2 forces_011242 forces_011419
theorem forces_011103 : ColourForcesClause fixedClauses [6, 4, 5] [0, 1, 3] := by
  exact colour_tree_join 12 forces_011104 forces_011241
theorem forces_010625 : ColourForcesClause fixedClauses [6, 4, 5] [1, 3] := by
  exact colour_tree_join 0 forces_010626 forces_011103
theorem forces_009877 : ColourForcesClause fixedClauses [6, 4, 5] [3] := by
  exact colour_tree_join 1 forces_009878 forces_010625
theorem forces_011457 : ColourForcesClause fixedClauses [2, 1, 0, 4, 5] [6, 3] := by
  exact ColourTree.check_sound (.leaf 92) [2, 1, 0, 4, 5] [6, 3] (by decide +kernel)
theorem forces_011459 : ColourForcesClause fixedClauses [7, 1, 0, 4, 5] [2, 6, 3] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 13 (.leaf 34) (.pivot 9 (.leaf 84) (.pivot 15 (.pivot 17 (.leaf 32) (.pivot 21 (.leaf 98) (.pivot 19 (.pivot 12 (.leaf 20) (.pivot 16 (.leaf 10) (.pivot 20 (.leaf 26) (.pivot 8 (.leaf 0) (.leaf 67))))) (.pivot 10 (.pivot 22 (.pivot 12 (.leaf 20) (.pivot 16 (.leaf 10) (.pivot 20 (.leaf 26) (.pivot 8 (.leaf 0) (.leaf 67))))) (.leaf 123)) (.leaf 313))))) (.pivot 10 (.pivot 14 (.pivot 17 (.leaf 85) (.pivot 21 (.leaf 98) (.pivot 22 (.pivot 12 (.leaf 20) (.pivot 16 (.leaf 81) (.pivot 8 (.leaf 0) (.pivot 20 (.leaf 26) (.leaf 67))))) (.leaf 61)))) (.leaf 225)) (.leaf 47))))) (.pivot 15 (.pivot 9 (.leaf 84) (.pivot 10 (.pivot 14 (.pivot 13 (.leaf 39) (.pivot 12 (.leaf 24) (.pivot 8 (.leaf 0) (.pivot 17 (.leaf 32) (.pivot 21 (.leaf 168) (.pivot 18 (.pivot 16 (.leaf 10) (.pivot 20 (.leaf 29) (.leaf 67))) (.leaf 176))))))) (.leaf 65)) (.pivot 13 (.pivot 8 (.leaf 0) (.pivot 12 (.leaf 38) (.leaf 299))) (.leaf 291)))) (.pivot 10 (.pivot 14 (.pivot 12 (.leaf 24) (.pivot 8 (.leaf 0) (.pivot 19 (.pivot 16 (.leaf 81) (.pivot 20 (.leaf 28) (.pivot 9 (.leaf 84) (.pivot 13 (.leaf 35) (.pivot 18 (.pivot 17 (.leaf 85) (.pivot 21 (.leaf 99) (.leaf 67))) (.leaf 51)))))) (.pivot 18 (.pivot 22 (.pivot 20 (.leaf 83) (.pivot 16 (.leaf 81) (.pivot 9 (.leaf 84) (.pivot 13 (.leaf 169) (.pivot 17 (.leaf 85) (.pivot 21 (.leaf 170) (.leaf 67))))))) (.leaf 61)) (.leaf 51))))) (.leaf 65)) (.leaf 47)))) [7, 1, 0, 4, 5] [2, 6, 3] (by decide +kernel)

#print axioms forces_011242
#print axioms forces_011419
#print axioms forces_011241
#print axioms forces_011103
#print axioms forces_010625
#print axioms forces_009877
#print axioms forces_011457
#print axioms forces_011459
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
