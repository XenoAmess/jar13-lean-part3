module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow052
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow051

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_013455 : ColourForcesClause fixedClauses [12, 17, 0] [6, 18, 5, 11] := by
  exact colour_tree_join 19 forces_013456 forces_013661
theorem forces_013315 : ColourForcesClause fixedClauses [12, 17, 0] [18, 5, 11] := by
  exact colour_tree_join 6 forces_013316 forces_013455
theorem forces_013794 : ColourForcesClause fixedClauses [21, 20, 19, 6, 17, 0] [12, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 4 (.leaf 62) (.pivot 2 (.leaf 61) (.pivot 1 (.leaf 20) (.pivot 3 (.leaf 60) (.pivot 8 (.pivot 7 (.pivot 9 (.pivot 10 (.leaf 131) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 213)) (.leaf 26)) (.leaf 218)) (.leaf 254))) (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 46)) (.leaf 33)) (.leaf 219)) (.leaf 2)) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 46)) (.leaf 26)) (.leaf 218)) (.leaf 2)))) (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 56) (.leaf 261)) (.leaf 8)) (.leaf 264)) (.leaf 1))) (.pivot 15 (.pivot 13 (.pivot 14 (.pivot 16 (.leaf 56) (.leaf 48)) (.leaf 30)) (.leaf 65)) (.leaf 15))))))) (.pivot 2 (.leaf 61) (.pivot 8 (.pivot 4 (.leaf 62) (.pivot 1 (.leaf 20) (.pivot 13 (.pivot 3 (.leaf 60) (.pivot 7 (.pivot 9 (.pivot 10 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 211)) (.leaf 172)) (.leaf 216)) (.leaf 214)) (.leaf 84)) (.leaf 83))) (.leaf 255)))) (.leaf 85)))) [21, 20, 19, 6, 17, 0] [12, 18, 5, 11] (by decide +kernel)
theorem forces_013879 : ColourForcesClause fixedClauses [20, 19, 6, 17, 0] [21, 12, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 22 (.pivot 1 (.leaf 20) (.pivot 2 (.leaf 61) (.pivot 8 (.pivot 4 (.leaf 62) (.pivot 7 (.pivot 3 (.leaf 60) (.pivot 10 (.pivot 9 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 212)) (.leaf 35)) (.leaf 217)) (.leaf 256)) (.leaf 80)) (.leaf 215))) (.leaf 79))) (.leaf 81)))) (.pivot 8 (.pivot 2 (.leaf 61) (.pivot 13 (.pivot 7 (.pivot 1 (.leaf 20) (.pivot 9 (.pivot 10 (.pivot 4 (.leaf 62) (.pivot 3 (.leaf 60) (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 211)) (.leaf 35)) (.leaf 216)))) (.leaf 214)) (.leaf 80))) (.leaf 79)) (.leaf 255))) (.leaf 85))) [20, 19, 6, 17, 0] [21, 12, 18, 5, 11] (by decide +kernel)
theorem forces_013793 : ColourForcesClause fixedClauses [20, 19, 6, 17, 0] [12, 18, 5, 11] := by
  exact colour_tree_join 21 forces_013794 forces_013879
theorem forces_013930 : ColourForcesClause fixedClauses [19, 6, 17, 0] [20, 12, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 21 (.pivot 22 (.pivot 1 (.leaf 20) (.pivot 7 (.pivot 2 (.leaf 61) (.pivot 8 (.pivot 4 (.leaf 134) (.pivot 3 (.leaf 60) (.pivot 9 (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 220)) (.leaf 206)) (.leaf 223)) (.leaf 114)) (.leaf 221)) (.leaf 222)))) (.leaf 37))) (.leaf 260))) (.pivot 8 (.pivot 7 (.pivot 2 (.leaf 61) (.pivot 14 (.pivot 1 (.leaf 20) (.pivot 9 (.pivot 10 (.pivot 4 (.leaf 87) (.pivot 13 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 211)) (.leaf 172)) (.leaf 114))) (.leaf 214)) (.leaf 84))) (.leaf 216))) (.leaf 260)) (.leaf 37))) (.pivot 8 (.pivot 7 (.pivot 22 (.pivot 1 (.leaf 20) (.pivot 14 (.pivot 13 (.pivot 2 (.leaf 61) (.pivot 9 (.pivot 10 (.pivot 3 (.leaf 60) (.pivot 4 (.leaf 87) (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 212)) (.leaf 35)))) (.leaf 215)) (.leaf 80))) (.leaf 114)) (.leaf 217))) (.pivot 10 (.pivot 14 (.pivot 13 (.pivot 15 (.pivot 16 (.pivot 9 (.leaf 177) (.leaf 80)) (.leaf 211)) (.leaf 35)) (.leaf 114)) (.leaf 216)) (.leaf 214))) (.leaf 79)) (.leaf 37))) [19, 6, 17, 0] [20, 12, 18, 5, 11] (by decide +kernel)
theorem forces_013792 : ColourForcesClause fixedClauses [19, 6, 17, 0] [12, 18, 5, 11] := by
  exact colour_tree_join 20 forces_013793 forces_013930
theorem forces_014020 : ColourForcesClause fixedClauses [20, 6, 17, 0] [19, 12, 18, 5, 11] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 21 (.pivot 2 (.leaf 158) (.pivot 22 (.pivot 1 (.leaf 159) (.pivot 7 (.pivot 3 (.leaf 100) (.pivot 9 (.pivot 4 (.leaf 134) (.pivot 10 (.pivot 13 (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 297)) (.leaf 78)) (.leaf 210)) (.leaf 13)) (.leaf 296))) (.leaf 119))) (.leaf 120))) (.pivot 13 (.pivot 14 (.pivot 7 (.pivot 10 (.pivot 3 (.leaf 100) (.pivot 4 (.leaf 122) (.pivot 1 (.leaf 159) (.pivot 9 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 211)) (.leaf 78)) (.leaf 84))))) (.leaf 214)) (.leaf 83)) (.leaf 210)) (.leaf 13)))) (.pivot 7 (.pivot 22 (.pivot 13 (.pivot 1 (.leaf 159) (.pivot 2 (.leaf 158) (.pivot 9 (.pivot 10 (.pivot 3 (.leaf 141) (.pivot 14 (.pivot 15 (.pivot 16 (.leaf 177) (.leaf 212)) (.leaf 35)) (.leaf 210))) (.leaf 215)) (.leaf 80)))) (.leaf 13)) (.pivot 13 (.pivot 15 (.pivot 14 (.pivot 2 (.leaf 158) (.pivot 16 (.pivot 9 (.pivot 10 (.leaf 177) (.leaf 214)) (.leaf 80)) (.leaf 211))) (.leaf 210)) (.leaf 35)) (.leaf 13))) (.leaf 79))) (.leaf 121)) [20, 6, 17, 0] [19, 12, 18, 5, 11] (by decide +kernel)

#print axioms forces_013455
#print axioms forces_013315
#print axioms forces_013794
#print axioms forces_013879
#print axioms forces_013793
#print axioms forces_013930
#print axioms forces_013792
#print axioms forces_014020
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
