module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow032

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_007521 : ColourForcesClause fixedClauses [9, 2, 1, 6, 3] [7, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 10 (.pivot 14 (.pivot 12 (.leaf 212) (.pivot 11 (.leaf 65) (.pivot 17 (.pivot 16 (.leaf 4) (.pivot 20 (.leaf 191) (.pivot 8 (.leaf 1) (.pivot 15 (.leaf 47) (.pivot 21 (.pivot 19 (.leaf 59) (.leaf 71)) (.leaf 77)))))) (.leaf 238)))) (.pivot 11 (.leaf 291) (.pivot 17 (.pivot 21 (.pivot 8 (.leaf 1) (.pivot 12 (.leaf 87) (.pivot 15 (.leaf 47) (.pivot 16 (.leaf 4) (.pivot 19 (.leaf 313) (.pivot 20 (.leaf 88) (.leaf 71))))))) (.pivot 16 (.leaf 4) (.leaf 262))) (.pivot 12 (.leaf 212) (.leaf 238))))) (.pivot 17 (.pivot 21 (.pivot 8 (.leaf 1) (.pivot 12 (.leaf 87) (.pivot 16 (.leaf 4) (.pivot 20 (.leaf 88) (.pivot 11 (.pivot 14 (.leaf 65) (.pivot 18 (.leaf 289) (.pivot 22 (.leaf 122) (.leaf 56)))) (.pivot 15 (.pivot 14 (.leaf 225) (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.leaf 56)))) (.pivot 19 (.pivot 14 (.leaf 59) (.pivot 18 (.leaf 401) (.pivot 22 (.leaf 123) (.leaf 56)))) (.leaf 71)))))))) (.pivot 8 (.leaf 1) (.pivot 14 (.pivot 11 (.leaf 65) (.pivot 15 (.leaf 225) (.leaf 77))) (.leaf 162)))) (.pivot 12 (.leaf 212) (.pivot 14 (.pivot 11 (.leaf 65) (.leaf 238)) (.leaf 141))))) (.pivot 8 (.leaf 1) (.leaf 303))) [9, 2, 1, 6, 3] [7, 0, 4, 5] (by decide +kernel)
theorem forces_007620 : ColourForcesClause fixedClauses [2, 1, 6, 3] [9, 7, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 12 (.pivot 8 (.pivot 10 (.pivot 14 (.pivot 11 (.leaf 65) (.pivot 16 (.pivot 20 (.pivot 13 (.leaf 191) (.pivot 17 (.leaf 145) (.pivot 21 (.leaf 87) (.pivot 15 (.leaf 47) (.pivot 19 (.leaf 59) (.leaf 132)))))) (.leaf 264)) (.leaf 11))) (.pivot 11 (.leaf 299) (.pivot 20 (.pivot 16 (.pivot 13 (.leaf 191) (.pivot 15 (.leaf 47) (.pivot 17 (.leaf 145) (.pivot 19 (.leaf 301) (.pivot 21 (.leaf 87) (.leaf 132)))))) (.leaf 11)) (.leaf 264)))) (.pivot 20 (.pivot 16 (.pivot 13 (.leaf 191) (.pivot 17 (.leaf 145) (.pivot 21 (.leaf 87) (.pivot 11 (.pivot 14 (.leaf 65) (.pivot 18 (.leaf 176) (.pivot 22 (.leaf 122) (.leaf 57)))) (.pivot 15 (.pivot 14 (.leaf 366) (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.leaf 57)))) (.pivot 19 (.pivot 14 (.leaf 59) (.pivot 18 (.leaf 174) (.pivot 22 (.leaf 123) (.leaf 57)))) (.leaf 132))))))) (.leaf 11)) (.pivot 11 (.pivot 14 (.leaf 65) (.leaf 140)) (.leaf 264)))) (.leaf 9)) (.leaf 304)) [2, 1, 6, 3] [9, 7, 0, 4, 5] (by decide +kernel)
theorem forces_007520 : ColourForcesClause fixedClauses [2, 1, 6, 3] [7, 0, 4, 5] := by
  exact colour_tree_join 9 forces_007521 forces_007620
theorem forces_007438 : ColourForcesClause fixedClauses [2, 1, 6, 3] [0, 4, 5] := by
  exact colour_tree_join 7 forces_007439 forces_007520
theorem forces_007701 : ColourForcesClause fixedClauses [15, 7, 1, 6, 3] [2, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 10 (.leaf 47) (.pivot 14 (.leaf 66) (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 61) (.pivot 18 (.leaf 51) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.leaf 71) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 90)) (.leaf 142)) (.leaf 37)) (.leaf 140))) (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 167)) (.leaf 127)) (.leaf 166)) (.leaf 11)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 90)) (.leaf 127)) (.leaf 37)) (.leaf 11)))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 89)) (.leaf 141)) (.leaf 38)) (.leaf 139))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 132) (.leaf 162)) (.leaf 14)) (.leaf 78)) (.leaf 9))))) (.pivot 8 (.pivot 12 (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 179)) (.leaf 374)) (.leaf 173)) (.leaf 215)) (.leaf 284)) (.leaf 286)))) (.leaf 282)) (.leaf 285))) (.pivot 19 (.pivot 8 (.pivot 12 (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 421)) (.leaf 102)) (.leaf 214)) (.leaf 311)) (.leaf 424)))) (.leaf 310)) (.leaf 419)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 22 (.leaf 61) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 374))) (.leaf 102)) (.leaf 214)) (.leaf 284)) (.leaf 286)) (.leaf 282)) (.leaf 285)))))) [15, 7, 1, 6, 3] [2, 0, 4, 5] (by decide +kernel)
theorem forces_007824 : ColourForcesClause fixedClauses [7, 1, 6, 3] [15, 2, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 14 (.leaf 66) (.pivot 10 (.leaf 75) (.pivot 8 (.pivot 12 (.pivot 11 (.pivot 19 (.pivot 22 (.leaf 122) (.pivot 18 (.leaf 76) (.pivot 13 (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 377)) (.leaf 13)) (.leaf 6)) (.leaf 376)) (.leaf 283)) (.leaf 33)))) (.pivot 16 (.pivot 20 (.pivot 22 (.leaf 122) (.pivot 13 (.pivot 9 (.pivot 18 (.leaf 76) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 179)) (.leaf 13))) (.leaf 6)) (.leaf 33))) (.leaf 284)) (.leaf 283))) (.pivot 16 (.pivot 20 (.pivot 19 (.pivot 22 (.leaf 123) (.pivot 13 (.pivot 9 (.pivot 18 (.leaf 76) (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 13))) (.leaf 6)) (.leaf 33))) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 103)) (.leaf 13)) (.leaf 102)) (.leaf 6))) (.leaf 311)) (.leaf 283))) (.leaf 393)) (.leaf 281)))) [7, 1, 6, 3] [15, 2, 0, 4, 5] (by decide +kernel)
theorem forces_007700 : ColourForcesClause fixedClauses [7, 1, 6, 3] [2, 0, 4, 5] := by
  exact colour_tree_join 15 forces_007701 forces_007824
theorem forces_007896 : ColourForcesClause fixedClauses [11, 1, 6, 3] [7, 2, 0, 4, 5] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 12 (.pivot 10 (.leaf 299) (.pivot 14 (.leaf 65) (.pivot 19 (.pivot 15 (.pivot 18 (.leaf 51) (.pivot 22 (.leaf 61) (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 415)) (.leaf 12)) (.leaf 389)) (.leaf 3)) (.leaf 414)) (.leaf 261)))) (.pivot 16 (.pivot 20 (.pivot 18 (.leaf 174) (.pivot 22 (.leaf 122) (.pivot 13 (.pivot 9 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 377)) (.leaf 12)) (.leaf 3)) (.leaf 33)))) (.leaf 376)) (.leaf 261))) (.pivot 16 (.pivot 20 (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 21 (.leaf 67) (.leaf 179)) (.leaf 12)) (.leaf 173)) (.leaf 3)) (.leaf 284)) (.leaf 261))))) (.pivot 14 (.leaf 65) (.pivot 10 (.pivot 9 (.pivot 13 (.leaf 291) (.leaf 38)) (.leaf 3)) (.leaf 420)))) (.leaf 197)) [11, 1, 6, 3] [7, 2, 0, 4, 5] (by decide +kernel)

#print axioms forces_007521
#print axioms forces_007620
#print axioms forces_007520
#print axioms forces_007438
#print axioms forces_007701
#print axioms forces_007824
#print axioms forces_007700
#print axioms forces_007896
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
