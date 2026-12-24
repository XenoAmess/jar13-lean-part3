module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow055
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow056

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_014350 : ColourForcesClause fixedClauses [6, 12, 17, 5] [0, 11] := by
  exact colour_tree_join 18 forces_014351 forces_014352
theorem forces_014748 : ColourForcesClause fixedClauses [14, 13, 18, 12, 17, 5] [6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 22 (.leaf 115) (.pivot 19 (.leaf 13) (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 256) (.pivot 15 (.pivot 16 (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 10 (.leaf 171) (.pivot 9 (.leaf 69) (.leaf 131))))) (.pivot 1 (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 9 (.leaf 69) (.pivot 10 (.leaf 171) (.leaf 131))))) (.leaf 176))) (.pivot 16 (.pivot 2 (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 10 (.leaf 169) (.pivot 9 (.leaf 69) (.leaf 131))))) (.leaf 76)) (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 9 (.leaf 69) (.pivot 10 (.leaf 169) (.leaf 131))))) (.leaf 74)) (.leaf 31)) (.leaf 77)) (.leaf 76)))))))) [14, 13, 18, 12, 17, 5] [6, 0, 11] (by decide +kernel)
theorem forces_014807 : ColourForcesClause fixedClauses [13, 18, 12, 17, 5] [14, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 16 (.pivot 8 (.leaf 70) (.pivot 7 (.leaf 68) (.pivot 10 (.leaf 171) (.pivot 9 (.leaf 69) (.pivot 19 (.leaf 13) (.pivot 22 (.leaf 172) (.pivot 3 (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 35) (.leaf 131))) (.leaf 178)))))))) (.pivot 22 (.leaf 172) (.pivot 20 (.leaf 114) (.pivot 19 (.leaf 13) (.pivot 3 (.pivot 21 (.leaf 35) (.pivot 1 (.pivot 2 (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 9 (.leaf 69) (.pivot 10 (.leaf 169) (.leaf 131))))) (.leaf 188)) (.leaf 175))) (.leaf 178)))))) (.pivot 16 (.pivot 8 (.leaf 70) (.pivot 2 (.pivot 19 (.leaf 13) (.pivot 20 (.leaf 114) (.pivot 22 (.leaf 211) (.pivot 3 (.pivot 21 (.leaf 256) (.pivot 4 (.pivot 1 (.pivot 7 (.leaf 68) (.pivot 9 (.leaf 69) (.pivot 10 (.leaf 169) (.leaf 131)))) (.leaf 77)) (.leaf 74))) (.leaf 31))))) (.leaf 188))) (.pivot 2 (.pivot 22 (.leaf 255) (.pivot 3 (.pivot 1 (.pivot 20 (.leaf 114) (.pivot 4 (.pivot 21 (.leaf 256) (.pivot 19 (.leaf 13) (.pivot 7 (.leaf 68) (.pivot 8 (.leaf 70) (.pivot 9 (.leaf 69) (.pivot 10 (.leaf 169) (.leaf 131))))))) (.leaf 130))) (.leaf 77)) (.leaf 31))) (.leaf 188)))) [13, 18, 12, 17, 5] [14, 6, 0, 11] (by decide +kernel)
theorem forces_014747 : ColourForcesClause fixedClauses [13, 18, 12, 17, 5] [6, 0, 11] := by
  exact colour_tree_join 14 forces_014748 forces_014807
theorem forces_014903 : ColourForcesClause fixedClauses [14, 18, 12, 17, 5] [13, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 7 (.leaf 101) (.pivot 16 (.pivot 8 (.leaf 104) (.pivot 10 (.leaf 171) (.pivot 9 (.leaf 330) (.pivot 19 (.leaf 78) (.pivot 22 (.leaf 172) (.pivot 20 (.leaf 220) (.pivot 21 (.leaf 35) (.leaf 131)))))))) (.pivot 1 (.pivot 9 (.leaf 103) (.pivot 8 (.leaf 104) (.pivot 10 (.leaf 171) (.pivot 4 (.pivot 19 (.leaf 78) (.pivot 3 (.pivot 20 (.leaf 206) (.pivot 21 (.leaf 35) (.pivot 22 (.leaf 172) (.leaf 131)))) (.leaf 181))) (.leaf 146))))) (.leaf 4)))) (.pivot 16 (.pivot 19 (.leaf 210) (.pivot 22 (.leaf 211) (.pivot 2 (.pivot 1 (.pivot 21 (.leaf 212) (.pivot 20 (.leaf 220) (.pivot 4 (.pivot 7 (.leaf 101) (.pivot 8 (.leaf 104) (.pivot 9 (.leaf 103) (.pivot 10 (.leaf 364) (.leaf 131))))) (.leaf 74)))) (.leaf 4)) (.leaf 76)))) (.pivot 1 (.pivot 2 (.pivot 9 (.leaf 103) (.pivot 4 (.pivot 7 (.leaf 101) (.pivot 10 (.leaf 374) (.pivot 3 (.pivot 8 (.leaf 104) (.pivot 19 (.leaf 210) (.pivot 20 (.leaf 223) (.pivot 21 (.leaf 217) (.pivot 22 (.leaf 216) (.leaf 131)))))) (.leaf 31)))) (.leaf 130))) (.leaf 111)) (.leaf 4)))) [14, 18, 12, 17, 5] [13, 6, 0, 11] (by decide +kernel)
theorem forces_014993 : ColourForcesClause fixedClauses [15, 18, 12, 17, 5] [14, 13, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 22 (.leaf 172) (.pivot 19 (.leaf 78) (.pivot 1 (.pivot 20 (.leaf 206) (.pivot 21 (.leaf 35) (.pivot 4 (.pivot 3 (.pivot 2 (.pivot 7 (.leaf 102) (.pivot 8 (.leaf 106) (.pivot 9 (.leaf 105) (.pivot 10 (.leaf 171) (.leaf 131))))) (.leaf 111)) (.leaf 178)) (.leaf 110)))) (.leaf 4)))) (.pivot 1 (.pivot 4 (.pivot 22 (.leaf 172) (.pivot 3 (.pivot 20 (.leaf 206) (.pivot 2 (.pivot 19 (.leaf 78) (.pivot 21 (.leaf 35) (.pivot 7 (.leaf 331) (.pivot 8 (.leaf 332) (.pivot 9 (.leaf 330) (.pivot 10 (.leaf 171) (.leaf 131))))))) (.leaf 111))) (.leaf 181))) (.leaf 110)) (.leaf 4))) [15, 18, 12, 17, 5] [14, 13, 6, 0, 11] (by decide +kernel)
theorem forces_015044 : ColourForcesClause fixedClauses [18, 12, 17, 5] [15, 14, 13, 6, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 2 (.pivot 4 (.pivot 1 (.pivot 19 (.leaf 297) (.pivot 22 (.leaf 211) (.pivot 3 (.pivot 21 (.leaf 212) (.pivot 20 (.leaf 220) (.pivot 7 (.leaf 102) (.pivot 8 (.leaf 106) (.pivot 9 (.leaf 105) (.pivot 10 (.leaf 364) (.leaf 131))))))) (.leaf 31)))) (.leaf 4)) (.leaf 110)) (.leaf 111)) (.pivot 4 (.pivot 2 (.pivot 1 (.pivot 3 (.pivot 22 (.pivot 9 (.leaf 98) (.pivot 7 (.leaf 67) (.pivot 8 (.leaf 99) (.pivot 10 (.leaf 148) (.leaf 177))))) (.pivot 19 (.pivot 7 (.leaf 11) (.pivot 8 (.leaf 12) (.pivot 9 (.leaf 356) (.pivot 10 (.leaf 357) (.leaf 177))))) (.pivot 20 (.pivot 21 (.pivot 7 (.leaf 66) (.pivot 8 (.leaf 94) (.pivot 9 (.leaf 93) (.pivot 10 (.leaf 156) (.leaf 177))))) (.pivot 7 (.leaf 88) (.pivot 8 (.leaf 97) (.pivot 9 (.leaf 96) (.pivot 10 (.leaf 156) (.leaf 177)))))) (.pivot 21 (.pivot 7 (.leaf 66) (.pivot 8 (.leaf 94) (.pivot 9 (.leaf 93) (.pivot 10 (.leaf 317) (.leaf 177))))) (.leaf 56))))) (.leaf 31)) (.leaf 4)) (.leaf 111)) (.leaf 110))) [18, 12, 17, 5] [15, 14, 13, 6, 0, 11] (by decide +kernel)
theorem forces_014992 : ColourForcesClause fixedClauses [18, 12, 17, 5] [14, 13, 6, 0, 11] := by
  exact colour_tree_join 15 forces_014993 forces_015044

#print axioms forces_014350
#print axioms forces_014748
#print axioms forces_014807
#print axioms forces_014747
#print axioms forces_014903
#print axioms forces_014993
#print axioms forces_015044
#print axioms forces_014992
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
