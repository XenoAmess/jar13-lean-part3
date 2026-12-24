module

public import FiniteTopologyR865TenSplitMixed009_080TreeData
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow042
public import FiniteTopologyR865TenSplitMixed009_080TreeWindow043

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_080
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012398 : ColourForcesClause fixedClauses [0, 1, 3, 2] [11, 4] := by
  exact colour_tree_join 5 forces_012399 forces_012510
theorem forces_012230 : ColourForcesClause fixedClauses [0, 1, 3, 2] [4] := by
  exact colour_tree_join 11 forces_012231 forces_012398
theorem forces_013050 : ColourForcesClause fixedClauses [7, 1, 3, 2] [0, 4] := by
  exact ColourTree.check_sound (.pivot 11 (.pivot 13 (.leaf 133) (.pivot 8 (.leaf 2) (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 62) (.pivot 5 (.pivot 10 (.leaf 316) (.pivot 20 (.leaf 198) (.pivot 9 (.pivot 14 (.leaf 382) (.leaf 29)) (.leaf 321)))) (.pivot 9 (.pivot 14 (.leaf 382) (.leaf 315)) (.leaf 6))))))) (.pivot 6 (.leaf 1) (.pivot 5 (.pivot 10 (.pivot 21 (.leaf 117) (.pivot 16 (.leaf 57) (.pivot 13 (.leaf 183) (.pivot 8 (.leaf 2) (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 193) (.leaf 33))))))) (.pivot 8 (.leaf 2) (.pivot 13 (.pivot 14 (.pivot 9 (.leaf 36) (.leaf 191)) (.leaf 29)) (.pivot 9 (.pivot 14 (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 64) (.pivot 19 (.pivot 16 (.leaf 57) (.pivot 21 (.leaf 240) (.leaf 33))) (.leaf 101)))) (.leaf 29)) (.leaf 191))))) (.pivot 14 (.pivot 9 (.pivot 21 (.leaf 240) (.pivot 16 (.leaf 57) (.pivot 8 (.leaf 2) (.pivot 13 (.leaf 36) (.pivot 24 (.pivot 19 (.pivot 18 (.leaf 73) (.pivot 23 (.leaf 64) (.leaf 33))) (.leaf 100)) (.leaf 94)))))) (.leaf 6)) (.leaf 400))))) [7, 1, 3, 2] [0, 4] (by decide +kernel)
theorem forces_013136 : ColourForcesClause fixedClauses [12, 1, 3, 2] [7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 13 (.leaf 37) (.pivot 8 (.leaf 52) (.pivot 10 (.pivot 5 (.leaf 323) (.pivot 9 (.pivot 14 (.leaf 357) (.leaf 315)) (.leaf 6))) (.pivot 9 (.pivot 14 (.leaf 357) (.leaf 29)) (.leaf 392))))) (.pivot 11 (.leaf 103) (.pivot 5 (.pivot 10 (.pivot 16 (.leaf 56) (.pivot 21 (.leaf 188) (.pivot 18 (.leaf 185) (.pivot 13 (.leaf 37) (.pivot 8 (.pivot 15 (.leaf 17) (.pivot 9 (.pivot 14 (.leaf 75) (.leaf 376)) (.leaf 140))) (.pivot 23 (.leaf 65) (.leaf 33))))))) (.pivot 9 (.pivot 14 (.pivot 16 (.leaf 58) (.pivot 21 (.leaf 188) (.pivot 18 (.leaf 74) (.pivot 19 (.pivot 8 (.leaf 75) (.pivot 13 (.leaf 37) (.pivot 23 (.leaf 65) (.leaf 33)))) (.leaf 101))))) (.leaf 29)) (.leaf 191))) (.pivot 14 (.pivot 9 (.pivot 16 (.leaf 58) (.pivot 21 (.leaf 188) (.pivot 8 (.leaf 75) (.pivot 13 (.leaf 37) (.pivot 24 (.pivot 19 (.pivot 18 (.leaf 74) (.pivot 23 (.leaf 65) (.leaf 33))) (.leaf 100)) (.leaf 94)))))) (.leaf 6)) (.leaf 400))))) [12, 1, 3, 2] [7, 0, 4] (by decide +kernel)
theorem forces_013220 : ColourForcesClause fixedClauses [22, 10, 5, 1, 3, 2] [12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 6 (.leaf 148) (.pivot 8 (.leaf 190) (.pivot 13 (.leaf 80) (.pivot 20 (.pivot 18 (.leaf 186) (.pivot 23 (.leaf 67) (.pivot 15 (.pivot 16 (.leaf 184) (.pivot 11 (.leaf 151) (.pivot 21 (.leaf 189) (.leaf 33)))) (.pivot 14 (.pivot 24 (.pivot 16 (.leaf 184) (.pivot 21 (.leaf 189) (.pivot 11 (.leaf 151) (.leaf 33)))) (.leaf 307)) (.leaf 264))))) (.pivot 9 (.pivot 14 (.pivot 18 (.leaf 78) (.pivot 23 (.leaf 67) (.pivot 19 (.pivot 16 (.leaf 184) (.pivot 21 (.leaf 189) (.pivot 11 (.leaf 151) (.leaf 33)))) (.leaf 267)))) (.leaf 30)) (.leaf 321)))))) [22, 10, 5, 1, 3, 2] [12, 7, 0, 4] (by decide +kernel)
theorem forces_013268 : ColourForcesClause fixedClauses [17, 10, 5, 1, 3, 2] [22, 12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 13 (.leaf 182) (.pivot 8 (.leaf 77) (.pivot 20 (.pivot 23 (.leaf 192) (.pivot 15 (.pivot 18 (.leaf 76) (.pivot 11 (.leaf 203) (.pivot 21 (.leaf 187) (.pivot 6 (.leaf 54) (.pivot 16 (.leaf 55) (.leaf 33)))))) (.pivot 18 (.leaf 76) (.pivot 14 (.pivot 24 (.pivot 9 (.pivot 21 (.leaf 187) (.pivot 6 (.leaf 54) (.pivot 11 (.leaf 34) (.pivot 16 (.leaf 55) (.leaf 33))))) (.leaf 140)) (.leaf 307)) (.leaf 264))))) (.pivot 9 (.pivot 14 (.pivot 23 (.leaf 63) (.pivot 18 (.leaf 76) (.pivot 19 (.pivot 21 (.leaf 187) (.pivot 24 (.pivot 6 (.leaf 54) (.pivot 11 (.leaf 34) (.pivot 16 (.leaf 55) (.leaf 33)))) (.leaf 32))) (.leaf 267)))) (.leaf 30)) (.leaf 321))))) [17, 10, 5, 1, 3, 2] [22, 12, 7, 0, 4] (by decide +kernel)
theorem forces_013326 : ColourForcesClause fixedClauses [20, 10, 5, 1, 3, 2] [17, 22, 12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 13 (.leaf 167) (.pivot 8 (.leaf 169) (.pivot 23 (.leaf 175) (.pivot 18 (.leaf 59) (.leaf 53))))) (.pivot 21 (.pivot 8 (.leaf 45) (.pivot 18 (.leaf 161) (.pivot 13 (.leaf 43) (.pivot 15 (.pivot 23 (.leaf 72) (.leaf 53)) (.pivot 23 (.leaf 72) (.leaf 53)))))) (.pivot 11 (.pivot 18 (.leaf 263) (.pivot 15 (.pivot 8 (.leaf 262) (.pivot 13 (.leaf 133) (.pivot 23 (.leaf 62) (.leaf 53)))) (.pivot 8 (.leaf 262) (.pivot 13 (.leaf 133) (.pivot 23 (.leaf 62) (.leaf 53)))))) (.pivot 6 (.pivot 15 (.pivot 13 (.leaf 257) (.pivot 23 (.leaf 259) (.pivot 8 (.leaf 52) (.pivot 18 (.leaf 132) (.leaf 53))))) (.pivot 13 (.leaf 257) (.pivot 8 (.leaf 52) (.pivot 14 (.pivot 23 (.leaf 259) (.pivot 18 (.leaf 132) (.leaf 53))) (.leaf 264))))) (.leaf 12))))) [20, 10, 5, 1, 3, 2] [17, 22, 12, 7, 0, 4] (by decide +kernel)
theorem forces_013391 : ColourForcesClause fixedClauses [10, 5, 1, 3, 2] [20, 17, 22, 12, 7, 0, 4] := by
  exact ColourTree.check_sound (.pivot 6 (.pivot 13 (.leaf 257) (.pivot 8 (.leaf 52) (.pivot 23 (.leaf 259) (.pivot 18 (.leaf 132) (.leaf 53))))) (.pivot 11 (.pivot 9 (.pivot 14 (.pivot 8 (.leaf 262) (.pivot 18 (.leaf 263) (.pivot 13 (.leaf 133) (.pivot 23 (.leaf 62) (.leaf 53))))) (.leaf 30)) (.leaf 375)) (.pivot 21 (.pivot 15 (.pivot 8 (.leaf 45) (.pivot 13 (.leaf 43) (.pivot 19 (.pivot 9 (.pivot 18 (.leaf 161) (.pivot 23 (.leaf 72) (.leaf 53))) (.leaf 321)) (.leaf 102)))) (.pivot 14 (.pivot 9 (.pivot 19 (.pivot 24 (.pivot 16 (.pivot 8 (.leaf 45) (.pivot 13 (.leaf 39) (.pivot 18 (.leaf 44) (.pivot 23 (.leaf 60) (.leaf 53))))) (.pivot 8 (.leaf 45) (.pivot 18 (.leaf 44) (.pivot 13 (.leaf 43) (.pivot 23 (.leaf 72) (.leaf 53)))))) (.leaf 32)) (.leaf 27)) (.leaf 140)) (.leaf 30))) (.pivot 16 (.pivot 9 (.pivot 14 (.pivot 19 (.pivot 13 (.leaf 39) (.pivot 23 (.leaf 60) (.pivot 24 (.pivot 8 (.leaf 169) (.pivot 18 (.leaf 59) (.leaf 53))) (.leaf 32)))) (.leaf 102)) (.leaf 30)) (.leaf 319)) (.leaf 12))))) [10, 5, 1, 3, 2] [20, 17, 22, 12, 7, 0, 4] (by decide +kernel)

#print axioms forces_012398
#print axioms forces_012230
#print axioms forces_013050
#print axioms forces_013136
#print axioms forces_013220
#print axioms forces_013268
#print axioms forces_013326
#print axioms forces_013391
end FiniteTopology.R865TenTargetReplay.SplitMixed009_080
