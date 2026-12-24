module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow057

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014902 : ColourForcesClause fixedClauses [18, 12, 17, 5] [13, 6, 0, 11] := by
  exact colour_tree_join 14 forces_014903 forces_014992
theorem forces_014746 : ColourForcesClause fixedClauses [18, 12, 17, 5] [6, 0, 11] := by
  exact colour_tree_join 13 forces_014747 forces_014902
theorem forces_015130 : ColourForcesClause fixedClauses [19, 12, 17, 5] [18, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 22 (.pivot 7 (.leaf 11) (.pivot 9 (.leaf 93) (.pivot 10 (.leaf 148) (.pivot 8 (.leaf 12) (.pivot 20 (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 181)) (.leaf 31)) (.leaf 190)) (.leaf 207))) (.pivot 3 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 226)) (.leaf 334)) (.leaf 188)) (.leaf 111)) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 181)) (.leaf 31)) (.leaf 188)) (.leaf 111)))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 233)) (.leaf 77)) (.leaf 175)) (.leaf 4))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 225)) (.leaf 130)) (.leaf 230)) (.leaf 146))) (.leaf 40)))))) (.pivot 10 (.leaf 317) (.leaf 126))) (.pivot 22 (.pivot 7 (.leaf 11) (.leaf 58)) (.pivot 8 (.leaf 12) (.leaf 52)))) [19, 12, 17, 5] [18, 6, 0, 11] (by decide +kernel)
theorem forces_015203 : ColourForcesClause fixedClauses [12, 17, 5] [19, 18, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 20 (.pivot 22 (.pivot 7 (.leaf 66) (.leaf 36)) (.pivot 14 (.pivot 8 (.leaf 97) (.leaf 57)) (.pivot 10 (.leaf 156) (.leaf 108)))) (.pivot 22 (.pivot 7 (.leaf 66) (.leaf 36)) (.pivot 14 (.pivot 8 (.pivot 10 (.leaf 317) (.leaf 123)) (.leaf 40)) (.pivot 3 (.pivot 7 (.leaf 66) (.leaf 36)) (.leaf 178))))) (.pivot 22 (.pivot 7 (.pivot 8 (.leaf 75) (.leaf 113)) (.leaf 36)) (.pivot 8 (.pivot 20 (.leaf 97) (.pivot 14 (.pivot 2 (.pivot 9 (.pivot 7 (.pivot 10 (.pivot 16 (.pivot 15 (.pivot 13 (.leaf 177) (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 71) (.leaf 246)) (.leaf 207)) (.leaf 4))) (.pivot 4 (.pivot 1 (.pivot 3 (.leaf 71) (.leaf 31)) (.leaf 77)) (.leaf 74))) (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 71) (.leaf 225)) (.leaf 180)) (.leaf 176))) (.leaf 51)) (.leaf 36)) (.leaf 47)) (.pivot 7 (.pivot 16 (.pivot 10 (.pivot 15 (.pivot 9 (.pivot 13 (.leaf 177) (.leaf 111)) (.leaf 47)) (.leaf 76)) (.leaf 51)) (.leaf 226)) (.leaf 36))) (.pivot 3 (.pivot 7 (.pivot 10 (.pivot 9 (.pivot 4 (.pivot 1 (.pivot 2 (.leaf 71) (.leaf 188)) (.leaf 175)) (.leaf 230)) (.leaf 47)) (.leaf 51)) (.leaf 36)) (.leaf 178)))) (.leaf 52)))) [12, 17, 5] [19, 18, 6, 0, 11] (by decide +kernel)
theorem forces_015129 : ColourForcesClause fixedClauses [12, 17, 5] [18, 6, 0, 11] := by
  exact colour_tree_join 19 forces_015130 forces_015203
theorem forces_014745 : ColourForcesClause fixedClauses [12, 17, 5] [6, 0, 11] := by
  exact colour_tree_join 18 forces_014746 forces_015129
theorem forces_014349 : ColourForcesClause fixedClauses [12, 17, 5] [0, 11] := by
  exact colour_tree_join 6 forces_014350 forces_014745
theorem forces_015304 : ColourForcesClause fixedClauses [18, 6, 17, 5] [12, 0, 11] := by
  exact ColourTree.check_sound (.leaf 45) [18, 6, 17, 5] [12, 0, 11] (by decide +kernel)

#print axioms forces_014902
#print axioms forces_014746
#print axioms forces_015130
#print axioms forces_015203
#print axioms forces_015129
#print axioms forces_014745
#print axioms forces_014349
#print axioms forces_015304
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
