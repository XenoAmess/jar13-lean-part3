module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow047
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow046
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow045
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow042

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_012192 : ColourForcesClause fixedClauses [5, 0] [12, 6, 17, 11] := by
  exact colour_tree_join 18 forces_012193 forces_012562
theorem forces_011692 : ColourForcesClause fixedClauses [5, 0] [6, 17, 11] := by
  exact colour_tree_join 12 forces_011693 forces_012192
theorem forces_010868 : ColourForcesClause fixedClauses [5, 0] [17, 11] := by
  exact colour_tree_join 6 forces_010869 forces_011692
theorem forces_009480 : ColourForcesClause fixedClauses [5, 0] [11] := by
  exact colour_tree_join 17 forces_009481 forces_010868
theorem forces_012567 : ColourForcesClause fixedClauses [6, 12, 18, 17, 0] [5, 11] := by
  exact ColourTree.check_sound (.pivot 8 (.pivot 13 (.leaf 6) (.pivot 7 (.pivot 14 (.leaf 90) (.pivot 16 (.leaf 92) (.pivot 15 (.leaf 9) (.pivot 10 (.pivot 2 (.leaf 309) (.pivot 1 (.leaf 267) (.pivot 9 (.pivot 4 (.leaf 133) (.pivot 3 (.leaf 138) (.leaf 53))) (.leaf 2)))) (.leaf 26))))) (.leaf 1))) (.pivot 14 (.pivot 13 (.pivot 7 (.leaf 3) (.pivot 10 (.leaf 86) (.pivot 15 (.pivot 9 (.leaf 5) (.pivot 1 (.leaf 284) (.pivot 2 (.leaf 118) (.pivot 16 (.pivot 4 (.leaf 116) (.pivot 3 (.leaf 117) (.leaf 71))) (.leaf 46))))) (.leaf 8)))) (.leaf 65)) (.leaf 30))) [6, 12, 18, 17, 0] [5, 11] (by decide +kernel)
theorem forces_012616 : ColourForcesClause fixedClauses [14, 13, 12, 18, 17, 0] [6, 5, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 22 (.leaf 115) (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 35) (.pivot 19 (.leaf 13) (.pivot 16 (.pivot 4 (.leaf 116) (.pivot 1 (.leaf 284) (.pivot 2 (.leaf 118) (.pivot 3 (.leaf 117) (.leaf 39))))) (.pivot 1 (.leaf 284) (.pivot 2 (.leaf 118) (.pivot 4 (.leaf 116) (.pivot 3 (.leaf 117) (.leaf 39)))))))))) (.pivot 2 (.leaf 118) (.pivot 4 (.leaf 116) (.pivot 8 (.pivot 1 (.leaf 284) (.pivot 22 (.leaf 115) (.pivot 20 (.leaf 114) (.pivot 7 (.pivot 3 (.leaf 117) (.pivot 19 (.leaf 13) (.pivot 21 (.leaf 256) (.leaf 39)))) (.leaf 8))))) (.leaf 43))))) [14, 13, 12, 18, 17, 0] [6, 5, 11] (by decide +kernel)
theorem forces_012665 : ColourForcesClause fixedClauses [13, 12, 18, 17, 0] [14, 6, 5, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 1 (.leaf 284) (.pivot 2 (.leaf 118) (.pivot 16 (.pivot 19 (.leaf 13) (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 35) (.pivot 22 (.leaf 172) (.pivot 3 (.leaf 117) (.pivot 4 (.leaf 363) (.leaf 39))))))) (.pivot 3 (.leaf 117) (.pivot 8 (.pivot 4 (.leaf 340) (.pivot 7 (.pivot 19 (.leaf 13) (.pivot 9 (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 35) (.pivot 22 (.leaf 172) (.leaf 39)))) (.leaf 46))) (.leaf 261))) (.leaf 30)))))) (.pivot 8 (.pivot 16 (.pivot 2 (.leaf 118) (.pivot 19 (.leaf 13) (.pivot 1 (.leaf 284) (.pivot 4 (.leaf 340) (.pivot 7 (.pivot 3 (.leaf 117) (.pivot 9 (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 256) (.pivot 22 (.leaf 211) (.leaf 39)))) (.leaf 33))) (.leaf 8)))))) (.pivot 2 (.leaf 118) (.pivot 1 (.leaf 284) (.pivot 7 (.pivot 9 (.pivot 3 (.leaf 117) (.pivot 4 (.leaf 340) (.pivot 10 (.pivot 19 (.leaf 13) (.pivot 20 (.leaf 114) (.pivot 21 (.leaf 256) (.pivot 22 (.leaf 339) (.leaf 39))))) (.leaf 26)))) (.leaf 33)) (.leaf 8))))) (.leaf 30))) [13, 12, 18, 17, 0] [14, 6, 5, 11] (by decide +kernel)
theorem forces_012615 : ColourForcesClause fixedClauses [13, 12, 18, 17, 0] [6, 5, 11] := by
  exact colour_tree_join 14 forces_012616 forces_012665

#print axioms forces_012192
#print axioms forces_011692
#print axioms forces_010868
#print axioms forces_009480
#print axioms forces_012567
#print axioms forces_012616
#print axioms forces_012665
#print axioms forces_012615
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
