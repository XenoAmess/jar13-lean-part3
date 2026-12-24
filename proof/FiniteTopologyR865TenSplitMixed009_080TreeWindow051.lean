module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow050

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_015396 : ColourForcesClause fixedClauses [18, 13, 8, 0, 1, 2] [21, 16, 6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 12 (.leaf 314) (.pivot 7 (.leaf 5) (.pivot 22 (.leaf 305) (.pivot 17 (.leaf 97) (.leaf 12))))) (.pivot 23 (.pivot 10 (.pivot 7 (.leaf 397) (.pivot 17 (.leaf 398) (.pivot 12 (.leaf 16) (.pivot 22 (.leaf 24) (.leaf 12))))) (.pivot 15 (.pivot 20 (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 25) (.leaf 12))))) (.pivot 12 (.leaf 306) (.pivot 22 (.leaf 304) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 12)))))) (.pivot 20 (.pivot 7 (.leaf 328) (.pivot 17 (.leaf 326) (.pivot 12 (.leaf 71) (.pivot 22 (.leaf 25) (.leaf 12))))) (.leaf 8)))) (.pivot 10 (.pivot 7 (.leaf 397) (.pivot 12 (.leaf 16) (.pivot 9 (.pivot 17 (.leaf 398) (.pivot 22 (.leaf 24) (.leaf 12))) (.leaf 90)))) (.pivot 20 (.pivot 9 (.pivot 14 (.pivot 15 (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 25) (.leaf 12))))) (.pivot 7 (.leaf 243) (.pivot 19 (.pivot 17 (.leaf 244) (.pivot 12 (.leaf 71) (.pivot 22 (.leaf 25) (.leaf 12)))) (.leaf 124)))) (.leaf 320)) (.leaf 153)) (.pivot 19 (.pivot 15 (.pivot 9 (.pivot 14 (.pivot 12 (.leaf 306) (.pivot 22 (.leaf 245) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 12))))) (.leaf 320)) (.leaf 153)) (.leaf 8)) (.leaf 124)))))) [18, 13, 8, 0, 1, 2] [21, 16, 6, 11, 3, 4] (by decide +kernel)
theorem forces_015503 : ColourForcesClause fixedClauses [13, 8, 0, 1, 2] [18, 21, 16, 6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 9 (.pivot 5 (.pivot 12 (.leaf 314) (.pivot 7 (.leaf 5) (.pivot 22 (.leaf 246) (.pivot 17 (.leaf 97) (.leaf 12))))) (.pivot 10 (.pivot 7 (.leaf 293) (.pivot 17 (.leaf 295) (.pivot 12 (.leaf 16) (.pivot 24 (.pivot 22 (.leaf 24) (.leaf 12)) (.leaf 121))))) (.pivot 20 (.pivot 24 (.pivot 15 (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 25) (.leaf 12))))) (.pivot 7 (.leaf 243) (.pivot 17 (.leaf 244) (.pivot 19 (.pivot 12 (.leaf 71) (.pivot 22 (.leaf 25) (.leaf 12))) (.leaf 120))))) (.leaf 121)) (.pivot 15 (.pivot 24 (.pivot 19 (.pivot 12 (.leaf 306) (.pivot 22 (.leaf 245) (.pivot 7 (.leaf 68) (.pivot 17 (.leaf 69) (.leaf 12))))) (.leaf 120)) (.leaf 121)) (.leaf 8))))) (.leaf 88)) (.leaf 333)) [13, 8, 0, 1, 2] [18, 21, 16, 6, 11, 3, 4] (by decide +kernel)
theorem forces_015395 : ColourForcesClause fixedClauses [13, 8, 0, 1, 2] [21, 16, 6, 11, 3, 4] := by
  exact colour_tree_join 18 forces_015396 forces_015503
theorem forces_015337 : ColourForcesClause fixedClauses [13, 8, 0, 1, 2] [16, 6, 11, 3, 4] := by
  exact colour_tree_join 21 forces_015338 forces_015395
theorem forces_015255 : ColourForcesClause fixedClauses [13, 8, 0, 1, 2] [6, 11, 3, 4] := by
  exact colour_tree_join 16 forces_015256 forces_015337
theorem forces_015568 : ColourForcesClause fixedClauses [8, 0, 1, 2] [13, 6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 9 (.pivot 14 (.pivot 16 (.pivot 5 (.leaf 232) (.pivot 20 (.leaf 247) (.pivot 19 (.pivot 10 (.leaf 354) (.pivot 15 (.leaf 46) (.pivot 24 (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 189) (.leaf 10))))) (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 239) (.leaf 10)))))) (.leaf 123)))) (.leaf 122)))) (.pivot 21 (.pivot 5 (.leaf 389) (.pivot 19 (.pivot 15 (.leaf 255) (.pivot 10 (.leaf 49) (.pivot 24 (.pivot 20 (.leaf 51) (.pivot 7 (.leaf 240) (.pivot 12 (.leaf 188) (.pivot 17 (.leaf 242) (.pivot 22 (.leaf 189) (.leaf 10)))))) (.leaf 123)))) (.leaf 122))) (.pivot 19 (.pivot 24 (.pivot 5 (.pivot 7 (.leaf 5) (.pivot 12 (.leaf 380) (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 246) (.leaf 12))))) (.pivot 10 (.pivot 7 (.leaf 293) (.pivot 12 (.leaf 16) (.pivot 17 (.leaf 295) (.pivot 22 (.leaf 24) (.leaf 12))))) (.pivot 15 (.pivot 20 (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 25) (.leaf 12))))) (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 355) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 245) (.leaf 12)))))) (.pivot 20 (.pivot 7 (.leaf 243) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 244) (.pivot 22 (.leaf 25) (.leaf 12))))) (.leaf 8))))) (.leaf 123)) (.leaf 122)))) (.leaf 194)) (.leaf 152)) [8, 0, 1, 2] [13, 6, 11, 3, 4] (by decide +kernel)
theorem forces_015254 : ColourForcesClause fixedClauses [8, 0, 1, 2] [6, 11, 3, 4] := by
  exact colour_tree_join 13 forces_015255 forces_015568
theorem forces_015681 : ColourForcesClause fixedClauses [0, 1, 2] [8, 6, 11, 3, 4] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 9 (.pivot 16 (.pivot 5 (.leaf 232) (.pivot 20 (.leaf 247) (.pivot 24 (.pivot 19 (.pivot 10 (.leaf 354) (.pivot 15 (.leaf 46) (.pivot 21 (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 189) (.leaf 10))))) (.pivot 7 (.leaf 57) (.pivot 12 (.leaf 58) (.pivot 17 (.leaf 55) (.pivot 22 (.leaf 239) (.leaf 10)))))))) (.leaf 118)) (.leaf 119)))) (.pivot 24 (.pivot 21 (.pivot 5 (.leaf 389) (.pivot 19 (.pivot 15 (.leaf 255) (.pivot 10 (.leaf 49) (.pivot 20 (.leaf 51) (.pivot 7 (.leaf 240) (.pivot 12 (.leaf 188) (.pivot 17 (.leaf 242) (.pivot 22 (.leaf 189) (.leaf 10)))))))) (.leaf 118))) (.pivot 19 (.pivot 5 (.pivot 12 (.leaf 380) (.pivot 7 (.leaf 5) (.pivot 17 (.leaf 97) (.pivot 22 (.leaf 246) (.leaf 12))))) (.pivot 10 (.pivot 7 (.leaf 293) (.pivot 12 (.leaf 16) (.pivot 17 (.leaf 295) (.pivot 22 (.leaf 24) (.leaf 12))))) (.pivot 15 (.pivot 20 (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 25) (.leaf 12))))) (.pivot 7 (.leaf 68) (.pivot 12 (.leaf 355) (.pivot 17 (.leaf 69) (.pivot 22 (.leaf 245) (.leaf 12)))))) (.pivot 20 (.pivot 7 (.leaf 243) (.pivot 12 (.leaf 71) (.pivot 17 (.leaf 244) (.pivot 22 (.leaf 25) (.leaf 12))))) (.leaf 8))))) (.leaf 118))) (.leaf 119))) (.leaf 4)) (.leaf 335)) [0, 1, 2] [8, 6, 11, 3, 4] (by decide +kernel)

#print axioms forces_015396
#print axioms forces_015503
#print axioms forces_015395
#print axioms forces_015337
#print axioms forces_015255
#print axioms forces_015568
#print axioms forces_015254
#print axioms forces_015681
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
