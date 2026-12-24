module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow055

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014423 : ColourForcesClause fixedClauses [13, 6, 12, 17, 5] [14, 18, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 16 (.pivot 9 (.leaf 5) (.pivot 7 (.leaf 3) (.pivot 10 (.leaf 153) (.pivot 8 (.leaf 6) (.pivot 19 (.leaf 329) (.pivot 22 (.leaf 154) (.pivot 3 (.pivot 20 (.leaf 155) (.pivot 21 (.leaf 281) (.leaf 131))) (.leaf 178)))))))) (.pivot 19 (.leaf 329) (.pivot 20 (.leaf 155) (.pivot 3 (.pivot 21 (.leaf 281) (.pivot 22 (.leaf 154) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 153) (.leaf 131))))) (.leaf 188)) (.leaf 175)))) (.leaf 178))))) (.pivot 16 (.pivot 2 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 232) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 3 (.pivot 1 (.pivot 19 (.leaf 335) (.pivot 20 (.leaf 155) (.pivot 4 (.pivot 21 (.leaf 281) (.pivot 22 (.leaf 282) (.leaf 131))) (.leaf 74)))) (.leaf 77)) (.leaf 31)))))) (.leaf 188)) (.pivot 2 (.pivot 20 (.leaf 155) (.pivot 1 (.pivot 3 (.pivot 22 (.leaf 282) (.pivot 4 (.pivot 21 (.leaf 281) (.pivot 19 (.leaf 335) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 252) (.leaf 131))))))) (.leaf 130))) (.leaf 31)) (.leaf 77))) (.leaf 188)))) [13, 6, 12, 17, 5] [14, 18, 0, 11] (by decide +kernel)
theorem forces_014353 : ColourForcesClause fixedClauses [13, 6, 12, 17, 5] [18, 0, 11] := by
  exact colour_tree_join 14 forces_014354 forces_014423
theorem forces_014519 : ColourForcesClause fixedClauses [14, 6, 12, 17, 5] [13, 18, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 19 (.leaf 329) (.pivot 16 (.pivot 22 (.leaf 154) (.pivot 21 (.leaf 326) (.pivot 20 (.leaf 198) (.pivot 9 (.leaf 72) (.pivot 8 (.leaf 90) (.pivot 10 (.leaf 153) (.pivot 7 (.leaf 9) (.leaf 131)))))))) (.pivot 1 (.pivot 22 (.leaf 154) (.pivot 20 (.leaf 198) (.pivot 21 (.leaf 326) (.pivot 3 (.pivot 4 (.pivot 7 (.leaf 9) (.pivot 8 (.leaf 90) (.pivot 9 (.leaf 72) (.pivot 10 (.leaf 153) (.leaf 131))))) (.leaf 225)) (.leaf 180))))) (.leaf 4)))) (.pivot 16 (.pivot 19 (.leaf 426) (.pivot 22 (.leaf 324) (.pivot 2 (.pivot 1 (.pivot 21 (.leaf 397) (.pivot 20 (.leaf 198) (.pivot 4 (.pivot 9 (.leaf 89) (.pivot 7 (.leaf 244) (.pivot 8 (.leaf 90) (.pivot 10 (.leaf 232) (.leaf 131))))) (.leaf 74)))) (.leaf 4)) (.leaf 76)))) (.pivot 1 (.pivot 19 (.leaf 426) (.pivot 2 (.pivot 4 (.pivot 22 (.leaf 370) (.pivot 3 (.pivot 20 (.leaf 198) (.pivot 21 (.leaf 429) (.pivot 7 (.leaf 244) (.pivot 8 (.leaf 90) (.pivot 9 (.leaf 89) (.pivot 10 (.leaf 243) (.leaf 131))))))) (.leaf 31))) (.leaf 130)) (.leaf 76))) (.leaf 4)))) [14, 6, 12, 17, 5] [13, 18, 0, 11] (by decide +kernel)
theorem forces_014609 : ColourForcesClause fixedClauses [15, 6, 12, 17, 5] [14, 13, 18, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 22 (.leaf 154) (.pivot 19 (.leaf 329) (.pivot 21 (.leaf 326) (.pivot 4 (.pivot 1 (.pivot 20 (.leaf 328) (.pivot 3 (.pivot 2 (.pivot 9 (.leaf 72) (.pivot 7 (.leaf 9) (.pivot 8 (.leaf 92) (.pivot 10 (.leaf 153) (.leaf 131))))) (.leaf 111)) (.leaf 178))) (.leaf 4)) (.leaf 110))))) (.pivot 1 (.pivot 4 (.pivot 19 (.leaf 329) (.pivot 3 (.pivot 22 (.leaf 154) (.pivot 2 (.pivot 20 (.leaf 328) (.pivot 21 (.leaf 326) (.pivot 7 (.leaf 9) (.pivot 8 (.leaf 376) (.pivot 9 (.leaf 72) (.pivot 10 (.leaf 153) (.leaf 131))))))) (.leaf 111))) (.leaf 178))) (.leaf 110)) (.leaf 4))) [15, 6, 12, 17, 5] [14, 13, 18, 0, 11] (by decide +kernel)
theorem forces_014660 : ColourForcesClause fixedClauses [6, 12, 17, 5] [15, 14, 13, 18, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 2 (.pivot 4 (.pivot 1 (.pivot 9 (.leaf 91) (.pivot 7 (.leaf 263) (.pivot 3 (.pivot 8 (.leaf 92) (.pivot 10 (.leaf 232) (.pivot 19 (.leaf 398) (.pivot 20 (.leaf 428) (.pivot 21 (.leaf 397) (.pivot 22 (.leaf 324) (.leaf 131))))))) (.leaf 31)))) (.leaf 4)) (.leaf 110)) (.leaf 111)) (.pivot 4 (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 22 (.pivot 9 (.leaf 98) (.pivot 7 (.leaf 67) (.pivot 8 (.leaf 99) (.pivot 10 (.leaf 148) (.leaf 177))))) (.pivot 19 (.pivot 7 (.leaf 11) (.pivot 8 (.leaf 12) (.pivot 9 (.leaf 356) (.pivot 10 (.leaf 357) (.leaf 177))))) (.pivot 20 (.pivot 21 (.pivot 7 (.leaf 66) (.pivot 8 (.leaf 94) (.pivot 9 (.leaf 93) (.pivot 10 (.leaf 156) (.leaf 177))))) (.pivot 7 (.leaf 88) (.pivot 8 (.leaf 97) (.pivot 9 (.leaf 96) (.pivot 10 (.leaf 156) (.leaf 177)))))) (.pivot 21 (.pivot 7 (.leaf 66) (.pivot 8 (.leaf 94) (.pivot 9 (.leaf 93) (.pivot 10 (.leaf 317) (.leaf 177))))) (.leaf 56))))) (.leaf 31)) (.leaf 4)) (.leaf 111)) (.leaf 110))) [6, 12, 17, 5] [15, 14, 13, 18, 0, 11] (by decide +kernel)
theorem forces_014608 : ColourForcesClause fixedClauses [6, 12, 17, 5] [14, 13, 18, 0, 11] := by
  exact colour_tree_join 15 forces_014609 forces_014660
theorem forces_014518 : ColourForcesClause fixedClauses [6, 12, 17, 5] [13, 18, 0, 11] := by
  exact colour_tree_join 14 forces_014519 forces_014608
theorem forces_014352 : ColourForcesClause fixedClauses [6, 12, 17, 5] [18, 0, 11] := by
  exact colour_tree_join 13 forces_014353 forces_014518

#print axioms forces_014423
#print axioms forces_014353
#print axioms forces_014519
#print axioms forces_014609
#print axioms forces_014660
#print axioms forces_014608
#print axioms forces_014518
#print axioms forces_014352
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
