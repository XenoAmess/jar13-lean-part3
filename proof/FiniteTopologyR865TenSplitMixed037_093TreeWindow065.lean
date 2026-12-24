module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow064

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016822 : ColourForcesClause fixedClauses [19, 6, 18, 5] [12, 17, 0, 11] := by
  exact colour_tree_join 21 forces_016823 forces_016964
theorem forces_017050 : ColourForcesClause fixedClauses [20, 6, 18, 5] [19, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 22 (.pivot 8 (.leaf 40) (.pivot 14 (.pivot 2 (.pivot 7 (.leaf 54) (.pivot 13 (.pivot 9 (.leaf 47) (.pivot 10 (.leaf 51) (.pivot 15 (.pivot 16 (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 277)) (.leaf 60)) (.leaf 20)) (.leaf 323)) (.leaf 10)))) (.leaf 7))) (.leaf 61)) (.leaf 64))) (.pivot 14 (.pivot 2 (.pivot 1 (.pivot 8 (.leaf 40) (.pivot 4 (.pivot 3 (.pivot 9 (.leaf 47) (.pivot 13 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 234)) (.leaf 10)) (.leaf 7))) (.leaf 60)) (.leaf 134))) (.leaf 20)) (.leaf 61)) (.leaf 64))) (.pivot 2 (.pivot 14 (.pivot 1 (.pivot 22 (.pivot 13 (.pivot 9 (.leaf 55) (.pivot 7 (.leaf 54) (.pivot 8 (.leaf 40) (.pivot 16 (.pivot 15 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 277)) (.leaf 60)) (.leaf 10)) (.leaf 323))))) (.leaf 7)) (.pivot 4 (.pivot 3 (.pivot 13 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 234)) (.leaf 10)) (.leaf 7)) (.leaf 60)) (.leaf 134))) (.leaf 20)) (.leaf 64)) (.leaf 61))) [20, 6, 18, 5] [19, 12, 17, 0, 11] (by decide +kernel)
theorem forces_017133 : ColourForcesClause fixedClauses [6, 18, 5] [20, 19, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 14 (.pivot 13 (.pivot 15 (.pivot 21 (.pivot 22 (.pivot 8 (.leaf 52) (.pivot 4 (.pivot 2 (.pivot 7 (.leaf 54) (.pivot 1 (.pivot 3 (.leaf 53) (.leaf 60)) (.leaf 20))) (.leaf 61)) (.leaf 62))) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 53) (.leaf 60)) (.leaf 61)) (.leaf 20)) (.leaf 62))) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 53) (.leaf 60)) (.leaf 61)) (.leaf 20)) (.leaf 62))) (.leaf 10)) (.leaf 7)) (.leaf 64)) (.leaf 63)) [6, 18, 5] [20, 19, 12, 17, 0, 11] (by decide +kernel)
theorem forces_017049 : ColourForcesClause fixedClauses [6, 18, 5] [19, 12, 17, 0, 11] := by
  exact colour_tree_join 20 forces_017050 forces_017133
theorem forces_016821 : ColourForcesClause fixedClauses [6, 18, 5] [12, 17, 0, 11] := by
  exact colour_tree_join 19 forces_016822 forces_017049
theorem forces_017177 : ColourForcesClause fixedClauses [4, 1, 2, 18, 5] [6, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 3 (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 39) (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 13 (.leaf 53) (.pivot 8 (.pivot 9 (.pivot 7 (.pivot 10 (.leaf 71) (.leaf 142)) (.leaf 3)) (.leaf 5)) (.leaf 6))) (.leaf 234)) (.leaf 129)) (.leaf 250))) (.pivot 7 (.pivot 16 (.pivot 13 (.pivot 15 (.pivot 14 (.leaf 53) (.pivot 22 (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 71) (.leaf 243)) (.leaf 239)) (.leaf 90)) (.leaf 250))) (.leaf 41)) (.leaf 195)) (.leaf 345)) (.leaf 271))) (.pivot 13 (.pivot 16 (.pivot 14 (.pivot 15 (.leaf 53) (.pivot 7 (.pivot 10 (.pivot 8 (.pivot 9 (.leaf 71) (.leaf 72)) (.leaf 204)) (.leaf 153)) (.leaf 9))) (.leaf 192)) (.leaf 248)) (.leaf 112))) (.pivot 14 (.pivot 15 (.pivot 16 (.pivot 13 (.leaf 53) (.leaf 7)) (.pivot 8 (.pivot 20 (.pivot 9 (.pivot 7 (.pivot 10 (.leaf 71) (.leaf 232)) (.leaf 314)) (.leaf 247)) (.leaf 63)) (.leaf 92))) (.leaf 10)) (.leaf 64))) (.pivot 19 (.pivot 13 (.pivot 7 (.pivot 10 (.pivot 16 (.pivot 15 (.pivot 14 (.pivot 8 (.pivot 9 (.leaf 177) (.leaf 173)) (.pivot 22 (.pivot 21 (.pivot 20 (.leaf 56) (.leaf 204)) (.leaf 100)) (.leaf 203))) (.pivot 22 (.pivot 8 (.pivot 9 (.pivot 20 (.pivot 21 (.leaf 131) (.leaf 100)) (.leaf 192)) (.leaf 173)) (.leaf 90)) (.leaf 187))) (.leaf 31)) (.leaf 181)) (.leaf 191)) (.leaf 170)) (.leaf 207)) (.leaf 60))) [4, 1, 2, 18, 5] [6, 12, 17, 0, 11] (by decide +kernel)
theorem forces_017290 : ColourForcesClause fixedClauses [1, 2, 18, 5] [4, 6, 12, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 20 (.pivot 21 (.pivot 8 (.pivot 9 (.pivot 15 (.pivot 10 (.pivot 16 (.pivot 7 (.pivot 13 (.leaf 177) (.pivot 19 (.pivot 22 (.leaf 131) (.leaf 134)) (.leaf 7))) (.pivot 13 (.pivot 19 (.pivot 22 (.leaf 56) (.leaf 134)) (.leaf 314)) (.leaf 3))) (.leaf 225)) (.leaf 143)) (.leaf 130)) (.leaf 238)) (.leaf 350)) (.leaf 315)) (.leaf 136)) (.leaf 230)) [1, 2, 18, 5] [4, 6, 12, 17, 0, 11] (by decide +kernel)
theorem forces_017176 : ColourForcesClause fixedClauses [1, 2, 18, 5] [6, 12, 17, 0, 11] := by
  exact colour_tree_join 4 forces_017177 forces_017290

#print axioms forces_016822
#print axioms forces_017050
#print axioms forces_017133
#print axioms forces_017049
#print axioms forces_016821
#print axioms forces_017177
#print axioms forces_017290
#print axioms forces_017176
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
