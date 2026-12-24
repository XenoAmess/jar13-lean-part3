module

public import FiniteTopologyR865TenSplitMixed009_106TreeData
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow042
public import FiniteTopologyR865TenSplitMixed009_106TreeWindow043

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed009_106
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_010825 : ColourForcesClause fixedClauses [11, 4, 0] [5, 2, 1, 3] := by
  exact colour_tree_join 14 forces_010826 forces_010979
theorem forces_010641 : ColourForcesClause fixedClauses [11, 4, 0] [2, 1, 3] := by
  exact colour_tree_join 5 forces_010642 forces_010825
theorem forces_011164 : ColourForcesClause fixedClauses [18, 9, 4, 0] [11, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 5 (.pivot 22 (.pivot 13 (.pivot 10 (.leaf 18) (.pivot 6 (.leaf 6) (.pivot 12 (.pivot 19 (.leaf 68) (.pivot 15 (.leaf 10) (.pivot 20 (.leaf 170) (.pivot 17 (.pivot 16 (.leaf 164) (.pivot 7 (.leaf 295) (.leaf 12))) (.leaf 151))))) (.leaf 50)))) (.leaf 103)) (.leaf 123)) (.pivot 22 (.pivot 13 (.pivot 17 (.pivot 10 (.leaf 229) (.pivot 6 (.leaf 118) (.pivot 12 (.pivot 8 (.pivot 21 (.leaf 20) (.leaf 51)) (.leaf 174)) (.leaf 50)))) (.pivot 20 (.pivot 10 (.leaf 218) (.pivot 7 (.pivot 16 (.pivot 6 (.leaf 119) (.pivot 19 (.leaf 68) (.leaf 151))) (.leaf 23)) (.leaf 134))) (.leaf 299))) (.leaf 103)) (.leaf 123))) (.pivot 5 (.pivot 22 (.pivot 13 (.pivot 12 (.pivot 19 (.leaf 191) (.pivot 17 (.pivot 8 (.pivot 21 (.leaf 20) (.leaf 51)) (.leaf 174)) (.leaf 151))) (.leaf 50)) (.leaf 103)) (.leaf 123)) (.pivot 22 (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 12 (.pivot 8 (.leaf 20) (.leaf 174)) (.leaf 50)) (.leaf 51)) (.leaf 175)) (.leaf 103)) (.leaf 123)))) [18, 9, 4, 0] [11, 2, 1, 3] (by decide +kernel)
theorem forces_011247 : ColourForcesClause fixedClauses [9, 4, 0] [18, 11, 2, 1, 3] := by
  exact ColourTree.check_sound (.pivot 5 (.pivot 8 (.pivot 14 (.pivot 15 (.leaf 10) (.pivot 20 (.pivot 12 (.leaf 170) (.leaf 50)) (.leaf 284))) (.pivot 21 (.pivot 12 (.pivot 17 (.pivot 15 (.leaf 281) (.pivot 20 (.pivot 19 (.leaf 264) (.leaf 147)) (.leaf 284))) (.leaf 150)) (.leaf 50)) (.leaf 51))) (.leaf 174)) (.pivot 14 (.pivot 20 (.pivot 8 (.pivot 21 (.pivot 12 (.pivot 17 (.pivot 10 (.leaf 214) (.pivot 6 (.leaf 118) (.leaf 188))) (.leaf 150)) (.leaf 50)) (.leaf 51)) (.leaf 174)) (.leaf 316)) (.leaf 349))) [9, 4, 0] [18, 11, 2, 1, 3] (by decide +kernel)
theorem forces_011163 : ColourForcesClause fixedClauses [9, 4, 0] [11, 2, 1, 3] := by
  exact colour_tree_join 18 forces_011164 forces_011247
theorem forces_011288 : ColourForcesClause fixedClauses [4, 0] [9, 11, 2, 1, 3] := by
  exact ColourTree.check_sound (.leaf 245) [4, 0] [9, 11, 2, 1, 3] (by decide +kernel)
theorem forces_011162 : ColourForcesClause fixedClauses [4, 0] [11, 2, 1, 3] := by
  exact colour_tree_join 9 forces_011163 forces_011288
theorem forces_010640 : ColourForcesClause fixedClauses [4, 0] [2, 1, 3] := by
  exact colour_tree_join 11 forces_010641 forces_011162

#print axioms forces_010825
#print axioms forces_010641
#print axioms forces_011164
#print axioms forces_011247
#print axioms forces_011163
#print axioms forces_011288
#print axioms forces_011162
#print axioms forces_010640
end FiniteTopology.R865TenTargetReplay.SplitMixed009_106
