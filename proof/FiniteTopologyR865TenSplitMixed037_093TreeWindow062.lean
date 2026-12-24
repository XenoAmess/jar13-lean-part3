module

public import FiniteTopologyR865TenSplitMixed037_093TreeData
public import FiniteTopologyR865TenSplitMixed037_093TreeWindow061

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed037_093
open FiniteTopology.R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 55000

theorem forces_016112 : ColourForcesClause fixedClauses [14, 16, 13, 6, 12, 5] [18, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 5) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 53) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 201)) (.leaf 100)) (.leaf 199)) (.leaf 60))) (.pivot 3 (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 162)) (.leaf 341)) (.leaf 158)) (.leaf 61)) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 162)) (.leaf 100)) (.leaf 158)) (.leaf 60)))) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 200)) (.leaf 289)) (.leaf 159)) (.leaf 20))) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 56) (.leaf 134)) (.leaf 315)) (.leaf 136)) (.leaf 277))))))) (.pivot 7 (.leaf 3) (.pivot 2 (.pivot 1 (.pivot 9 (.leaf 5) (.pivot 10 (.leaf 86) (.pivot 8 (.leaf 6) (.pivot 4 (.pivot 3 (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 39) (.leaf 129)) (.leaf 41)) (.leaf 344)) (.leaf 10)) (.leaf 31)) (.leaf 130))))) (.leaf 77)) (.leaf 334)))) [14, 16, 13, 6, 12, 5] [18, 17, 0, 11] (by decide +kernel)
theorem forces_016197 : ColourForcesClause fixedClauses [16, 13, 6, 12, 5] [14, 18, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 15 (.pivot 19 (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 10 (.leaf 153) (.pivot 3 (.pivot 1 (.pivot 9 (.leaf 5) (.pivot 2 (.pivot 4 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 39) (.leaf 250)) (.leaf 342)) (.leaf 192)) (.leaf 230)) (.leaf 188))) (.leaf 175)) (.leaf 190))))) (.leaf 64)) (.pivot 19 (.pivot 1 (.pivot 2 (.pivot 4 (.pivot 7 (.leaf 3) (.pivot 3 (.pivot 9 (.leaf 5) (.pivot 20 (.pivot 10 (.leaf 232) (.pivot 21 (.pivot 22 (.leaf 39) (.leaf 129)) (.leaf 41))) (.leaf 192))) (.leaf 31))) (.leaf 130)) (.leaf 188)) (.leaf 77)) (.leaf 10))) [16, 13, 6, 12, 5] [14, 18, 17, 0, 11] (by decide +kernel)
theorem forces_016111 : ColourForcesClause fixedClauses [16, 13, 6, 12, 5] [18, 17, 0, 11] := by
  exact colour_tree_join 14 forces_016112 forces_016197
theorem forces_016246 : ColourForcesClause fixedClauses [13, 6, 12, 5] [16, 18, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 14 (.pivot 15 (.pivot 19 (.pivot 10 (.leaf 86) (.pivot 21 (.pivot 9 (.leaf 5) (.pivot 8 (.leaf 6) (.pivot 7 (.leaf 3) (.pivot 20 (.pivot 22 (.pivot 1 (.pivot 2 (.pivot 3 (.pivot 4 (.leaf 39) (.leaf 225)) (.leaf 181)) (.leaf 226)) (.leaf 233)) (.leaf 234)) (.leaf 248))))) (.leaf 345))) (.pivot 2 (.pivot 20 (.pivot 10 (.leaf 86) (.pivot 8 (.leaf 6) (.leaf 323))) (.leaf 63)) (.leaf 61))) (.pivot 2 (.pivot 1 (.pivot 4 (.pivot 3 (.pivot 10 (.leaf 86) (.pivot 7 (.leaf 3) (.pivot 8 (.leaf 6) (.pivot 19 (.pivot 21 (.pivot 9 (.leaf 5) (.pivot 20 (.pivot 22 (.leaf 39) (.leaf 129)) (.leaf 248))) (.leaf 41)) (.leaf 10))))) (.leaf 31)) (.leaf 130)) (.leaf 77)) (.leaf 226))) (.pivot 19 (.pivot 15 (.pivot 20 (.pivot 21 (.pivot 10 (.leaf 73) (.pivot 22 (.pivot 3 (.pivot 8 (.leaf 6) (.pivot 9 (.leaf 5) (.pivot 1 (.pivot 2 (.pivot 4 (.leaf 39) (.leaf 225)) (.leaf 188)) (.leaf 175)))) (.leaf 181)) (.leaf 234))) (.leaf 345)) (.leaf 192)) (.pivot 1 (.pivot 2 (.pivot 4 (.pivot 3 (.pivot 20 (.pivot 22 (.pivot 21 (.leaf 39) (.leaf 41)) (.leaf 129)) (.leaf 192)) (.leaf 31)) (.leaf 130)) (.leaf 188)) (.leaf 77))) (.leaf 64))) [13, 6, 12, 5] [16, 18, 17, 0, 11] (by decide +kernel)
theorem forces_016110 : ColourForcesClause fixedClauses [13, 6, 12, 5] [18, 17, 0, 11] := by
  exact colour_tree_join 16 forces_016111 forces_016246
theorem forces_016080 : ColourForcesClause fixedClauses [13, 6, 12, 5] [17, 0, 11] := by
  exact colour_tree_join 18 forces_016081 forces_016110
theorem forces_016346 : ColourForcesClause fixedClauses [14, 6, 12, 5] [13, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 16 (.pivot 18 (.pivot 19 (.leaf 210) (.leaf 7)) (.pivot 15 (.pivot 2 (.pivot 9 (.leaf 72) (.pivot 8 (.leaf 90) (.pivot 4 (.pivot 7 (.leaf 9) (.pivot 3 (.pivot 10 (.leaf 153) (.pivot 1 (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 39) (.leaf 144)) (.leaf 195)) (.leaf 112)) (.leaf 7)) (.leaf 4))) (.leaf 207))) (.leaf 146)))) (.leaf 111)) (.pivot 2 (.pivot 1 (.pivot 4 (.pivot 9 (.leaf 89) (.pivot 3 (.pivot 7 (.leaf 244) (.pivot 19 (.pivot 20 (.pivot 21 (.pivot 22 (.leaf 39) (.leaf 129)) (.leaf 41)) (.leaf 112)) (.leaf 7))) (.leaf 31))) (.leaf 130)) (.leaf 4)) (.leaf 111)))) (.pivot 19 (.pivot 18 (.leaf 210) (.pivot 21 (.pivot 15 (.pivot 20 (.pivot 9 (.leaf 72) (.pivot 22 (.pivot 8 (.leaf 90) (.pivot 4 (.pivot 10 (.leaf 73) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 181)) (.leaf 111)) (.leaf 4))) (.leaf 146))) (.leaf 144))) (.leaf 112)) (.pivot 20 (.pivot 22 (.pivot 1 (.pivot 3 (.pivot 4 (.pivot 2 (.leaf 39) (.leaf 111)) (.leaf 130)) (.leaf 31)) (.leaf 4)) (.leaf 129)) (.leaf 112))) (.leaf 195))) (.leaf 7))) [14, 6, 12, 5] [13, 17, 0, 11] (by decide +kernel)
theorem forces_016437 : ColourForcesClause fixedClauses [6, 12, 5] [14, 13, 17, 0, 11] := by
  exact ColourTree.check_sound (.pivot 19 (.pivot 21 (.pivot 22 (.pivot 18 (.pivot 20 (.pivot 16 (.leaf 208) (.pivot 15 (.leaf 35) (.pivot 4 (.pivot 1 (.pivot 2 (.pivot 8 (.leaf 40) (.pivot 10 (.leaf 51) (.pivot 3 (.leaf 39) (.leaf 31)))) (.leaf 111)) (.leaf 4)) (.leaf 110)))) (.leaf 112)) (.pivot 20 (.pivot 4 (.pivot 15 (.pivot 16 (.pivot 10 (.leaf 73) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 190)) (.leaf 111)) (.leaf 4))) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 181)) (.leaf 111)) (.leaf 4))) (.pivot 16 (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 31)) (.leaf 111)) (.leaf 4)) (.pivot 1 (.pivot 2 (.pivot 3 (.leaf 39) (.leaf 31)) (.leaf 111)) (.leaf 4)))) (.leaf 110)) (.leaf 112))) (.leaf 109)) (.leaf 195)) (.leaf 7)) [6, 12, 5] [14, 13, 17, 0, 11] (by decide +kernel)

#print axioms forces_016112
#print axioms forces_016197
#print axioms forces_016111
#print axioms forces_016246
#print axioms forces_016110
#print axioms forces_016080
#print axioms forces_016346
#print axioms forces_016437
end FiniteTopology.R865TenTargetReplay.SplitMixed037_093
