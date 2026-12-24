module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow062

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016345 : ColourForcesClause fixedClauses [6, 12, 5] [13, 17, 0, 11] := by
  exact colour_tree_join 14 forces_016346 forces_016437
theorem forces_016079 : ColourForcesClause fixedClauses [6, 12, 5] [17, 0, 11] := by
  exact colour_tree_join 13 forces_016080 forces_016345
theorem forces_016501 : ColourForcesClause fixedClauses [18, 12, 5] [6, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 19 (.leaf 13) (.pivot 14 (.pivot 16 (.pivot 15 (.pivot 22 (.leaf 115) (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 35) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 53) (.leaf 60)) (.leaf 61)) (.leaf 20)) (.leaf 62))))) (.leaf 10)) (.pivot 20 (.leaf 114) (.leaf 63))) (.leaf 64))) (.pivot 14 (.pivot 20 (.leaf 223) (.leaf 112)) (.pivot 4 (.pivot 22 (.pivot 19 (.pivot 20 (.pivot 16 (.leaf 208) (.pivot 21 (.pivot 15 (.leaf 35) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 31)) (.leaf 111)) (.leaf 4))) (.leaf 195))) (.leaf 112)) (.leaf 7)) (.leaf 109)) (.leaf 110)))) [18, 12, 5] [6, 17, 0, 11] (by decide +kernel)
theorem forces_016555 : ColourForcesClause fixedClauses [16, 14, 13, 12, 5] [18, 6, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 8 (.pivot 7 (.pivot 10 (.pivot 9 (.leaf 177) (.pivot 1 (.pivot 19 (.pivot 21 (.pivot 20 (.pivot 22 (.leaf 56) (.pivot 2 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 134)) (.leaf 138)) (.leaf 162))) (.pivot 2 (.pivot 4 (.pivot 3 (.leaf 53) (.leaf 138)) (.leaf 136)) (.leaf 158))) (.leaf 47)) (.leaf 107)) (.leaf 287))) (.pivot 2 (.pivot 21 (.pivot 20 (.pivot 19 (.pivot 22 (.leaf 56) (.leaf 126)) (.pivot 9 (.pivot 4 (.pivot 1 (.pivot 3 (.leaf 53) (.leaf 60)) (.leaf 20)) (.leaf 133)) (.leaf 107))) (.leaf 123)) (.leaf 51)) (.leaf 309))) (.pivot 2 (.pivot 20 (.pivot 21 (.pivot 19 (.pivot 22 (.leaf 56) (.pivot 1 (.pivot 3 (.pivot 4 (.leaf 53) (.leaf 134)) (.leaf 140)) (.leaf 267))) (.leaf 36)) (.leaf 58)) (.leaf 125)) (.leaf 311))) (.pivot 1 (.pivot 2 (.pivot 4 (.pivot 3 (.leaf 53) (.pivot 7 (.pivot 19 (.pivot 21 (.pivot 20 (.pivot 22 (.leaf 56) (.leaf 57)) (.leaf 40)) (.leaf 100)) (.leaf 60)) (.leaf 140))) (.leaf 338)) (.leaf 346)) (.leaf 316))) (.pivot 1 (.pivot 7 (.pivot 19 (.pivot 22 (.pivot 21 (.pivot 4 (.pivot 20 (.pivot 3 (.pivot 2 (.leaf 39) (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 131) (.leaf 309)) (.leaf 313)) (.leaf 346))) (.leaf 31)) (.pivot 2 (.pivot 3 (.pivot 8 (.pivot 9 (.pivot 10 (.leaf 71) (.leaf 123)) (.leaf 313)) (.leaf 40)) (.leaf 31)) (.leaf 158))) (.leaf 130)) (.leaf 41)) (.leaf 129)) (.leaf 10)) (.leaf 265)) (.leaf 77))) [16, 14, 13, 12, 5] [18, 6, 17, 0, 11] (by decide +kernel)
theorem forces_016674 : ColourForcesClause fixedClauses [14, 13, 12, 5] [16, 18, 6, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 2 (.pivot 1 (.pivot 4 (.pivot 3 (.pivot 8 (.pivot 21 (.pivot 20 (.pivot 22 (.pivot 19 (.leaf 39) (.pivot 15 (.pivot 7 (.pivot 9 (.pivot 10 (.leaf 71) (.leaf 321)) (.leaf 107)) (.leaf 36)) (.leaf 10))) (.leaf 234)) (.leaf 248)) (.leaf 345)) (.leaf 380)) (.leaf 181)) (.leaf 225)) (.pivot 20 (.pivot 21 (.pivot 8 (.pivot 15 (.pivot 9 (.pivot 7 (.pivot 10 (.pivot 19 (.pivot 22 (.leaf 131) (.leaf 234)) (.leaf 20)) (.leaf 321)) (.leaf 267)) (.leaf 233)) (.leaf 77)) (.leaf 316)) (.leaf 227)) (.leaf 159))) (.leaf 226)) [14, 13, 12, 5] [16, 18, 6, 17, 0, 11] (by decide +kernel)
theorem forces_016554 : ColourForcesClause fixedClauses [14, 13, 12, 5] [18, 6, 17, 0, 11] := by
  exact colour_tree_join 16 forces_016555 forces_016674
theorem forces_016719 : ColourForcesClause fixedClauses [13, 12, 5] [14, 18, 6, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 1 (.pivot 19 (.pivot 7 (.pivot 4 (.pivot 22 (.pivot 10 (.pivot 2 (.pivot 3 (.pivot 8 (.pivot 9 (.leaf 71) (.pivot 21 (.pivot 20 (.leaf 39) (.leaf 192)) (.leaf 47))) (.leaf 205)) (.pivot 21 (.pivot 8 (.pivot 9 (.pivot 20 (.leaf 131) (.leaf 192)) (.leaf 138)) (.leaf 205)) (.leaf 100))) (.leaf 188)) (.leaf 372)) (.leaf 250)) (.leaf 230)) (.leaf 270)) (.leaf 64)) (.leaf 175)) [13, 12, 5] [14, 18, 6, 17, 0, 11] (by decide +kernel)
theorem forces_016553 : ColourForcesClause fixedClauses [13, 12, 5] [18, 6, 17, 0, 11] := by
  exact colour_tree_join 14 forces_016554 forces_016719

#print axioms forces_016345
#print axioms forces_016079
#print axioms forces_016501
#print axioms forces_016555
#print axioms forces_016674
#print axioms forces_016554
#print axioms forces_016719
#print axioms forces_016553
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
