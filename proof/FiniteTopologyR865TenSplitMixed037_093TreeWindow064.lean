module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow063

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016752 : ColourForcesClause fixedClauses [12, 5] [13, 18, 6, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 2 (.pivot 14 (.pivot 8 (.pivot 20 (.pivot 21 (.pivot 9 (.pivot 15 (.pivot 7 (.pivot 19 (.pivot 10 (.pivot 22 (.leaf 131) (.pivot 16 (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 71) (.leaf 134)) (.leaf 207)) (.leaf 4)) (.leaf 234))) (.pivot 16 (.pivot 4 (.pivot 1 (.pivot 3 (.pivot 22 (.leaf 39) (.leaf 126)) (.leaf 207)) (.leaf 4)) (.leaf 133)) (.leaf 321))) (.leaf 7)) (.leaf 145)) (.pivot 7 (.pivot 19 (.pivot 22 (.pivot 3 (.pivot 1 (.pivot 4 (.leaf 39) (.leaf 130)) (.leaf 4)) (.leaf 31)) (.leaf 129)) (.leaf 7)) (.leaf 145))) (.leaf 279)) (.leaf 195)) (.leaf 112)) (.leaf 377)) (.pivot 4 (.pivot 1 (.pivot 3 (.pivot 22 (.pivot 19 (.pivot 20 (.pivot 21 (.leaf 39) (.leaf 195)) (.leaf 112)) (.leaf 7)) (.leaf 109)) (.leaf 207)) (.leaf 4)) (.leaf 110))) (.leaf 111)) [12, 5] [13, 18, 6, 17, 0, 11] (by decide +kernel)
theorem forces_016552 : ColourForcesClause fixedClauses [12, 5] [18, 6, 17, 0, 11] := by
  exact colour_tree_join 13 forces_016553 forces_016752
theorem forces_016500 : ColourForcesClause fixedClauses [12, 5] [6, 17, 0, 11] := by
  exact colour_tree_join 18 forces_016501 forces_016552
theorem forces_016078 : ColourForcesClause fixedClauses [12, 5] [17, 0, 11] := by
  exact colour_tree_join 6 forces_016079 forces_016500
theorem forces_016824 : ColourForcesClause fixedClauses [22, 21, 19, 6, 18, 5] [12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 20 (.pivot 8 (.leaf 40) (.pivot 7 (.leaf 36) (.pivot 10 (.leaf 51) (.pivot 9 (.leaf 47) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 181)) (.leaf 31)) (.leaf 190)) (.leaf 207))) (.pivot 3 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 226)) (.leaf 334)) (.leaf 188)) (.leaf 111)) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 181)) (.leaf 31)) (.leaf 188)) (.leaf 111)))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 233)) (.leaf 77)) (.leaf 175)) (.leaf 4))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 225)) (.leaf 130)) (.leaf 230)) (.leaf 146))))))) (.pivot 1 (.pivot 8 (.leaf 49) (.pivot 2 (.pivot 7 (.leaf 36) (.pivot 4 (.pivot 10 (.leaf 51) (.pivot 3 (.pivot 9 (.leaf 47) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 248)) (.leaf 344)) (.leaf 192)) (.leaf 112))) (.leaf 199))) (.leaf 136))) (.leaf 158))) (.leaf 159))) [22, 21, 19, 6, 18, 5] [12, 17, 0, 11] (by decide +kernel)
theorem forces_016909 : ColourForcesClause fixedClauses [21, 19, 6, 18, 5] [22, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 20 (.pivot 13 (.pivot 8 (.leaf 40) (.pivot 14 (.pivot 15 (.pivot 9 (.leaf 47) (.pivot 7 (.leaf 36) (.pivot 10 (.leaf 51) (.pivot 16 (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 134)) (.leaf 201)) (.leaf 162)) (.leaf 200)) (.leaf 234))))) (.leaf 129)) (.leaf 250))) (.pivot 14 (.pivot 2 (.pivot 9 (.leaf 47) (.leaf 144)) (.leaf 111)) (.leaf 109))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 8 (.leaf 59) (.pivot 7 (.leaf 36) (.pivot 2 (.pivot 10 (.leaf 51) (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 134)) (.leaf 199)) (.leaf 159))) (.leaf 158)))) (.leaf 234)) (.leaf 129)) (.leaf 192)) (.leaf 112))) [21, 19, 6, 18, 5] [22, 12, 17, 0, 11] (by decide +kernel)
theorem forces_016823 : ColourForcesClause fixedClauses [21, 19, 6, 18, 5] [12, 17, 0, 11] := by
  exact colour_tree_join 22 forces_016824 forces_016909
theorem forces_016964 : ColourForcesClause fixedClauses [19, 6, 18, 5] [21, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 20 (.pivot 22 (.pivot 14 (.pivot 7 (.leaf 36) (.pivot 16 (.pivot 9 (.leaf 107) (.pivot 10 (.leaf 108) (.pivot 8 (.leaf 40) (.pivot 15 (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 315)) (.leaf 100)) (.leaf 341)) (.leaf 289)) (.leaf 41))))) (.leaf 345))) (.pivot 1 (.pivot 7 (.leaf 36) (.leaf 342)) (.leaf 175))) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 7 (.leaf 36) (.pivot 8 (.leaf 40) (.pivot 1 (.pivot 9 (.leaf 107) (.pivot 2 (.pivot 10 (.leaf 108) (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 134)) (.leaf 100))) (.leaf 162))) (.leaf 200)))) (.leaf 41)) (.leaf 250)) (.leaf 234))) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 22 (.pivot 7 (.leaf 36) (.pivot 2 (.pivot 10 (.leaf 108) (.pivot 1 (.pivot 9 (.leaf 55) (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 136)) (.leaf 100))) (.leaf 159))) (.leaf 158))) (.pivot 2 (.pivot 4 (.pivot 1 (.pivot 3 (.leaf 53) (.leaf 100)) (.leaf 159)) (.leaf 134)) (.leaf 158))) (.leaf 41)) (.leaf 192)) (.leaf 248))) (.leaf 195)) [19, 6, 18, 5] [21, 12, 17, 0, 11] (by decide +kernel)

#print axioms forces_016752
#print axioms forces_016552
#print axioms forces_016500
#print axioms forces_016078
#print axioms forces_016824
#print axioms forces_016909
#print axioms forces_016823
#print axioms forces_016964
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
