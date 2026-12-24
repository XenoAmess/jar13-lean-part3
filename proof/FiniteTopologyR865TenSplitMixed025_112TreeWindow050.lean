module

public import FiniteTopologyR865TenSplitMixed025_112TreeData
public import FiniteTopologyR865TenSplitMixed025_112TreeWindow049

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed025_112
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_011861 : ColourForcesClause fixedClauses [15, 2, 0, 4, 5] [7, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 10 (.pivot 8 (.leaf 281) (.pivot 12 (.leaf 393) (.pivot 11 (.pivot 16 (.leaf 283) (.pivot 20 (.leaf 311) (.pivot 19 (.pivot 9 (.leaf 6) (.pivot 13 (.leaf 102) (.pivot 17 (.leaf 13) (.pivot 21 (.leaf 103) (.leaf 67))))) (.pivot 22 (.pivot 13 (.leaf 33) (.pivot 9 (.leaf 6) (.pivot 18 (.pivot 17 (.leaf 13) (.pivot 21 (.leaf 103) (.leaf 67))) (.leaf 76)))) (.leaf 123))))) (.pivot 19 (.pivot 16 (.leaf 283) (.pivot 20 (.leaf 284) (.pivot 22 (.pivot 13 (.leaf 33) (.pivot 9 (.leaf 6) (.pivot 18 (.pivot 17 (.leaf 13) (.pivot 21 (.leaf 179) (.leaf 67))) (.leaf 76)))) (.leaf 122)))) (.pivot 22 (.pivot 18 (.pivot 13 (.leaf 33) (.pivot 16 (.leaf 283) (.pivot 20 (.leaf 376) (.pivot 9 (.leaf 6) (.pivot 17 (.leaf 13) (.pivot 21 (.leaf 377) (.leaf 67))))))) (.leaf 76)) (.leaf 122)))))) (.leaf 75)) (.leaf 66)) [15, 2, 0, 4, 5] [7, 1, 6, 3] (by decide +kernel)
theorem forces_011932 : ColourForcesClause fixedClauses [2, 0, 4, 5] [15, 7, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 10 (.pivot 14 (.pivot 11 (.pivot 19 (.pivot 8 (.leaf 285) (.pivot 12 (.leaf 282) (.pivot 16 (.leaf 286) (.pivot 20 (.leaf 284) (.pivot 9 (.leaf 214) (.pivot 13 (.leaf 102) (.pivot 22 (.pivot 17 (.leaf 374) (.pivot 21 (.leaf 103) (.leaf 67))) (.leaf 61)))))))) (.pivot 8 (.leaf 419) (.pivot 12 (.leaf 310) (.pivot 18 (.pivot 22 (.pivot 16 (.leaf 424) (.pivot 20 (.leaf 311) (.pivot 9 (.leaf 214) (.pivot 13 (.leaf 102) (.pivot 17 (.leaf 421) (.pivot 21 (.leaf 103) (.leaf 67))))))) (.leaf 61)) (.leaf 51))))) (.pivot 19 (.pivot 8 (.leaf 285) (.pivot 12 (.leaf 282) (.pivot 18 (.pivot 22 (.pivot 16 (.leaf 286) (.pivot 20 (.leaf 284) (.pivot 9 (.leaf 215) (.pivot 13 (.leaf 173) (.pivot 17 (.leaf 374) (.pivot 21 (.leaf 179) (.leaf 67))))))) (.leaf 61)) (.leaf 51)))) (.pivot 22 (.pivot 18 (.pivot 8 (.pivot 9 (.leaf 9) (.pivot 13 (.leaf 78) (.pivot 17 (.leaf 14) (.pivot 21 (.leaf 162) (.leaf 132))))) (.pivot 12 (.pivot 9 (.leaf 139) (.pivot 13 (.leaf 38) (.pivot 17 (.leaf 141) (.pivot 21 (.leaf 89) (.leaf 132))))) (.pivot 16 (.pivot 20 (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 90) (.leaf 132))))) (.pivot 9 (.leaf 11) (.pivot 13 (.leaf 166) (.pivot 17 (.leaf 127) (.pivot 21 (.leaf 167) (.leaf 132)))))) (.pivot 20 (.pivot 9 (.leaf 140) (.pivot 13 (.leaf 37) (.pivot 17 (.leaf 142) (.pivot 21 (.leaf 90) (.leaf 132))))) (.leaf 71))))) (.leaf 51)) (.leaf 61)))) (.leaf 66)) (.leaf 47)) [2, 0, 4, 5] [15, 7, 1, 6, 3] (by decide +kernel)
theorem forces_011860 : ColourForcesClause fixedClauses [2, 0, 4, 5] [7, 1, 6, 3] := by
  exact colour_tree_join 15 forces_011861 forces_011932
theorem forces_011730 : ColourForcesClause fixedClauses [2, 0, 4, 5] [1, 6, 3] := by
  exact colour_tree_join 7 forces_011731 forces_011860
theorem forces_012057 : ColourForcesClause fixedClauses [9, 7, 0, 4, 5] [2, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 12 (.leaf 304) (.pivot 8 (.leaf 9) (.pivot 10 (.pivot 20 (.pivot 11 (.leaf 264) (.pivot 14 (.leaf 140) (.leaf 65))) (.pivot 16 (.leaf 11) (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 11 (.pivot 15 (.pivot 19 (.leaf 132) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 57) (.leaf 123)) (.leaf 174)) (.leaf 59))) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 57) (.leaf 61)) (.leaf 51)) (.leaf 366))) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 57) (.leaf 122)) (.leaf 176)) (.leaf 65))) (.leaf 87)) (.leaf 145)) (.leaf 191)))) (.pivot 14 (.pivot 11 (.pivot 20 (.leaf 264) (.pivot 16 (.leaf 11) (.pivot 13 (.pivot 15 (.pivot 17 (.pivot 19 (.pivot 21 (.leaf 132) (.leaf 87)) (.leaf 301)) (.leaf 145)) (.leaf 47)) (.leaf 191)))) (.leaf 299)) (.pivot 11 (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 264) (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 15 (.pivot 19 (.leaf 132) (.leaf 59)) (.leaf 47)) (.leaf 87)) (.leaf 145)) (.leaf 191)))) (.leaf 65)))))) [9, 7, 0, 4, 5] [2, 1, 6, 3] (by decide +kernel)
theorem forces_012136 : ColourForcesClause fixedClauses [7, 0, 4, 5] [9, 2, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 13 (.pivot 8 (.leaf 303) (.leaf 1)) (.pivot 10 (.pivot 17 (.pivot 12 (.pivot 14 (.leaf 141) (.pivot 11 (.leaf 238) (.leaf 65))) (.leaf 212)) (.pivot 21 (.pivot 8 (.pivot 14 (.leaf 162) (.pivot 11 (.pivot 15 (.leaf 77) (.leaf 225)) (.leaf 65))) (.leaf 1)) (.pivot 8 (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 11 (.pivot 15 (.pivot 19 (.leaf 71) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 123)) (.leaf 401)) (.leaf 59))) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 61)) (.leaf 51)) (.leaf 225))) (.pivot 14 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 122)) (.leaf 289)) (.leaf 65))) (.leaf 88)) (.leaf 4)) (.leaf 87)) (.leaf 1)))) (.pivot 14 (.pivot 11 (.pivot 17 (.pivot 12 (.leaf 238) (.leaf 212)) (.pivot 21 (.pivot 16 (.leaf 262) (.leaf 4)) (.pivot 8 (.pivot 12 (.pivot 15 (.pivot 16 (.pivot 19 (.pivot 20 (.leaf 71) (.leaf 88)) (.leaf 313)) (.leaf 4)) (.leaf 47)) (.leaf 87)) (.leaf 1)))) (.leaf 291)) (.pivot 12 (.pivot 11 (.pivot 17 (.leaf 238) (.pivot 16 (.pivot 20 (.pivot 8 (.pivot 15 (.pivot 21 (.leaf 77) (.pivot 19 (.leaf 71) (.leaf 59))) (.leaf 47)) (.leaf 1)) (.leaf 191)) (.leaf 4))) (.leaf 65)) (.leaf 212))))) [7, 0, 4, 5] [9, 2, 1, 6, 3] (by decide +kernel)
theorem forces_012056 : ColourForcesClause fixedClauses [7, 0, 4, 5] [2, 1, 6, 3] := by
  exact colour_tree_join 9 forces_012057 forces_012136
theorem forces_012235 : ColourForcesClause fixedClauses [0, 4, 5] [7, 2, 1, 6, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 10 (.pivot 8 (.pivot 13 (.leaf 78) (.pivot 9 (.leaf 9) (.pivot 21 (.leaf 162) (.pivot 11 (.pivot 17 (.leaf 14) (.pivot 12 (.pivot 16 (.pivot 18 (.pivot 20 (.pivot 22 (.leaf 56) (.leaf 380)) (.leaf 88)) (.leaf 76)) (.leaf 4)) (.leaf 87))) (.pivot 17 (.leaf 14) (.pivot 12 (.pivot 16 (.pivot 20 (.pivot 18 (.pivot 22 (.leaf 56) (.leaf 122)) (.leaf 76)) (.leaf 88)) (.leaf 4)) (.leaf 87))))))) (.pivot 12 (.pivot 9 (.leaf 139) (.leaf 1)) (.pivot 11 (.pivot 16 (.pivot 13 (.leaf 166) (.leaf 212)) (.pivot 20 (.pivot 9 (.leaf 140) (.leaf 1)) (.pivot 9 (.pivot 13 (.pivot 17 (.pivot 18 (.pivot 21 (.pivot 22 (.leaf 57) (.leaf 183)) (.leaf 87)) (.leaf 76)) (.leaf 145)) (.leaf 191)) (.leaf 1)))) (.pivot 9 (.pivot 16 (.leaf 11) (.pivot 20 (.leaf 140) (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 18 (.pivot 22 (.leaf 57) (.leaf 122)) (.leaf 76)) (.leaf 87)) (.leaf 145)) (.leaf 191)))) (.leaf 1))))) (.leaf 75)) (.leaf 66)) [0, 4, 5] [7, 2, 1, 6, 3] (by decide +kernel)

#print axioms forces_011861
#print axioms forces_011932
#print axioms forces_011860
#print axioms forces_011730
#print axioms forces_012057
#print axioms forces_012136
#print axioms forces_012056
#print axioms forces_012235
end FiniteTopology.R865TenTargetReplay.SplitMixed025_112
