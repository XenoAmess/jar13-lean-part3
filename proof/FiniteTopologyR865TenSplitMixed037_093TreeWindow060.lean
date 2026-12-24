module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow059
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow058

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015305 : ColourForcesClause fixedClauses [6, 17, 5] [18, 12, 0, 11] := by
  exact colour_tree_join 19 forces_015306 forces_015533
theorem forces_015303 : ColourForcesClause fixedClauses [6, 17, 5] [12, 0, 11] := by
  exact colour_tree_join 18 forces_015304 forces_015305
theorem forces_015681 : ColourForcesClause fixedClauses [8, 10, 18, 17, 5] [6, 12, 0, 11] := by
  exact ColourTree.check_sound (.pivot 7 (.pivot 9 (.pivot 22 (.leaf 75) (.pivot 19 (.leaf 11) (.pivot 20 (.leaf 88) (.pivot 21 (.leaf 66) (.pivot 3 (.pivot 4 (.pivot 1 (.pivot 2 (.leaf 71) (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 177) (.leaf 226)) (.leaf 188)) (.leaf 111)) (.leaf 76))) (.pivot 16 (.pivot 15 (.pivot 13 (.pivot 14 (.leaf 177) (.leaf 175)) (.leaf 4)) (.leaf 77)) (.leaf 176))) (.pivot 15 (.pivot 13 (.pivot 16 (.pivot 14 (.leaf 177) (.leaf 230)) (.leaf 225)) (.leaf 246)) (.leaf 74))) (.pivot 16 (.pivot 14 (.pivot 15 (.pivot 13 (.leaf 177) (.leaf 207)) (.leaf 31)) (.leaf 178)) (.leaf 180))))))) (.pivot 19 (.leaf 11) (.pivot 1 (.pivot 22 (.leaf 75) (.pivot 3 (.pivot 21 (.leaf 66) (.pivot 4 (.pivot 2 (.pivot 20 (.leaf 88) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 247)) (.leaf 72)) (.leaf 413)) (.leaf 5))) (.leaf 325)) (.leaf 238))) (.leaf 173))) (.leaf 235)))) (.pivot 9 (.pivot 2 (.pivot 21 (.leaf 93) (.pivot 1 (.pivot 22 (.leaf 98) (.pivot 19 (.leaf 12) (.pivot 20 (.leaf 96) (.pivot 3 (.pivot 4 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 242)) (.leaf 9)) (.leaf 244)) (.leaf 3)) (.leaf 240)) (.leaf 170))))) (.leaf 168))) (.leaf 241)) (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 4 (.pivot 21 (.leaf 94) (.pivot 19 (.leaf 12) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 242)) (.leaf 9)) (.leaf 244)) (.leaf 3)))) (.leaf 238)) (.leaf 170)) (.leaf 241)) (.leaf 168)))) [8, 10, 18, 17, 5] [6, 12, 0, 11] (by decide +kernel)
theorem forces_015804 : ColourForcesClause fixedClauses [10, 18, 17, 5] [8, 6, 12, 0, 11] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 7 (.pivot 19 (.leaf 11) (.pivot 3 (.pivot 1 (.pivot 2 (.pivot 22 (.leaf 67) (.pivot 4 (.pivot 20 (.leaf 88) (.pivot 21 (.leaf 66) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 273)) (.leaf 90)) (.leaf 6)))) (.leaf 350))) (.leaf 347)) (.leaf 375)) (.leaf 174))) (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 19 (.leaf 356) (.pivot 22 (.leaf 98) (.pivot 13 (.pivot 20 (.leaf 96) (.pivot 21 (.leaf 93) (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 9)) (.leaf 90)))) (.leaf 3)))) (.leaf 350)) (.leaf 170)) (.leaf 168)) (.leaf 241))) (.pivot 1 (.pivot 4 (.pivot 2 (.pivot 3 (.pivot 7 (.pivot 19 (.leaf 11) (.pivot 15 (.pivot 22 (.leaf 67) (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 90)) (.leaf 5))) (.leaf 72))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 9)) (.leaf 90)) (.leaf 3))) (.leaf 173)) (.leaf 347)) (.leaf 238)) (.leaf 235))) [10, 18, 17, 5] [8, 6, 12, 0, 11] (by decide +kernel)
theorem forces_015680 : ColourForcesClause fixedClauses [10, 18, 17, 5] [6, 12, 0, 11] := by
  exact colour_tree_join 8 forces_015681 forces_015804
theorem forces_015889 : ColourForcesClause fixedClauses [9, 2, 18, 17, 5] [10, 6, 12, 0, 11] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 7 (.pivot 22 (.leaf 67) (.pivot 20 (.leaf 88) (.pivot 19 (.leaf 11) (.pivot 3 (.pivot 1 (.pivot 21 (.leaf 66) (.pivot 4 (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 232)) (.leaf 243)) (.leaf 420)) (.leaf 73)) (.leaf 143))) (.leaf 184)) (.leaf 185))))) (.pivot 1 (.pivot 3 (.pivot 21 (.leaf 93) (.pivot 4 (.pivot 20 (.leaf 96) (.pivot 22 (.leaf 98) (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 232)) (.leaf 243)) (.leaf 9)) (.leaf 3)))) (.leaf 143))) (.leaf 170)) (.leaf 168))) (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 7 (.pivot 22 (.leaf 67) (.pivot 20 (.leaf 88) (.pivot 19 (.leaf 11) (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 90)) (.leaf 6)) (.leaf 73))))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 9)) (.leaf 90)) (.leaf 3))) (.leaf 143)) (.leaf 191)) (.leaf 375))) [9, 2, 18, 17, 5] [10, 6, 12, 0, 11] (by decide +kernel)
theorem forces_015966 : ColourForcesClause fixedClauses [2, 18, 17, 5] [9, 10, 6, 12, 0, 11] := by
  exact ColourTree.check_sound (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 7 (.pivot 8 (.pivot 22 (.leaf 67) (.pivot 19 (.leaf 11) (.pivot 20 (.leaf 88) (.pivot 13 (.pivot 15 (.pivot 21 (.leaf 66) (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 232)) (.leaf 243))) (.leaf 72)) (.leaf 5))))) (.pivot 15 (.pivot 13 (.pivot 16 (.pivot 14 (.leaf 53) (.leaf 90)) (.leaf 92)) (.leaf 5)) (.leaf 72))) (.pivot 8 (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 232)) (.leaf 243)) (.leaf 9)) (.leaf 3)) (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 16 (.leaf 53) (.leaf 92)) (.leaf 90)) (.leaf 9)) (.leaf 3)))) (.leaf 143)) (.leaf 173)) (.leaf 235)) [2, 18, 17, 5] [9, 10, 6, 12, 0, 11] (by decide +kernel)
theorem forces_015888 : ColourForcesClause fixedClauses [2, 18, 17, 5] [10, 6, 12, 0, 11] := by
  exact colour_tree_join 9 forces_015889 forces_015966

#print axioms forces_015305
#print axioms forces_015303
#print axioms forces_015681
#print axioms forces_015804
#print axioms forces_015680
#print axioms forces_015889
#print axioms forces_015966
#print axioms forces_015888
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
