module

public import FiniteTopologyR865ExceptionalTenDenial17Clauses
public import FiniteTopologyR865ExceptionalTenDenial17TreeWindow035
public import FiniteTopologyR865ExceptionalTenDenial17TreeWindow034

@[expose] public section

namespace FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17

open R865FirstLossMixedThreeRoofPilot.PureTree

set_option maxHeartbeats 0
set_option maxRecDepth 90000

theorem originalTreeForces009009 : ColourForcesClause originalTreeClauses [16, 6, 0] [17, 5, 9, 3, 1, 2] := by
  exact colour_tree_join 23 originalTreeForces009010 originalTreeForces009133
#print axioms originalTreeForces009009

theorem originalTreeForces009134 : ColourForcesClause originalTreeClauses [6, 0] [16, 17, 5, 9, 3, 1, 2] := by
  exact ColourTree.check_sound (.leaf 49) [6, 0] [16, 17, 5, 9, 3, 1, 2] (by decide +kernel)
#print axioms originalTreeForces009134

theorem originalTreeForces009008 : ColourForcesClause originalTreeClauses [6, 0] [17, 5, 9, 3, 1, 2] := by
  exact colour_tree_join 16 originalTreeForces009009 originalTreeForces009134
#print axioms originalTreeForces009008

theorem originalTreeForces008922 : ColourForcesClause originalTreeClauses [6, 0] [5, 9, 3, 1, 2] := by
  exact colour_tree_join 17 originalTreeForces008923 originalTreeForces009008
#print axioms originalTreeForces008922

theorem originalTreeForces008534 : ColourForcesClause originalTreeClauses [6, 0] [9, 3, 1, 2] := by
  exact colour_tree_join 5 originalTreeForces008535 originalTreeForces008922
#print axioms originalTreeForces008534

theorem originalTreeForces008482 : ColourForcesClause originalTreeClauses [6, 0] [3, 1, 2] := by
  exact colour_tree_join 9 originalTreeForces008483 originalTreeForces008534
#print axioms originalTreeForces008482

theorem originalTreeForces009141 : ColourForcesClause originalTreeClauses [16, 12, 5, 8, 7, 9, 0] [6, 3, 1, 2] := by
  exact ColourTree.check_sound (.pivot 18 (.leaf 10) (.pivot 14 (.pivot 24 (.pivot 20 (.pivot 4 (.leaf 9) (.pivot 30 (.pivot 23 (.pivot 13 (.leaf 22) (.pivot 26 (.pivot 22 (.leaf 4) (.pivot 17 (.pivot 11 (.pivot 21 (.leaf 12) (.leaf 120)) (.leaf 128)) (.pivot 19 (.pivot 15 (.leaf 14) (.pivot 21 (.pivot 29 (.leaf 2) (.leaf 6)) (.leaf 120))) (.leaf 23)))) (.leaf 126))) (.pivot 22 (.leaf 4) (.pivot 11 (.pivot 19 (.pivot 17 (.leaf 11) (.pivot 26 (.pivot 21 (.pivot 29 (.leaf 2) (.leaf 6)) (.leaf 120)) (.pivot 13 (.pivot 15 (.pivot 21 (.leaf 127) (.leaf 120)) (.leaf 212)) (.leaf 126)))) (.pivot 17 (.pivot 21 (.leaf 12) (.leaf 120)) (.leaf 23))) (.leaf 71)))) (.leaf 113))) (.leaf 104)) (.pivot 23 (.pivot 20 (.pivot 13 (.leaf 22) (.leaf 162)) (.leaf 104)) (.leaf 72))) (.pivot 13 (.pivot 23 (.leaf 22) (.pivot 24 (.pivot 20 (.pivot 19 (.pivot 17 (.pivot 22 (.leaf 4) (.pivot 30 (.pivot 11 (.leaf 11) (.leaf 71)) (.leaf 143))) (.leaf 45)) (.leaf 149)) (.leaf 104)) (.leaf 72))) (.leaf 28)))) [16, 12, 5, 8, 7, 9, 0] [6, 3, 1, 2] (by decide +kernel)
#print axioms originalTreeForces009141

theorem originalTreeForces009224 : ColourForcesClause originalTreeClauses [12, 5, 8, 7, 9, 0] [16, 6, 3, 1, 2] := by
  exact ColourTree.check_sound (.pivot 18 (.leaf 10) (.pivot 14 (.pivot 24 (.pivot 4 (.pivot 20 (.leaf 9) (.leaf 104)) (.pivot 19 (.pivot 30 (.pivot 13 (.pivot 17 (.pivot 21 (.pivot 15 (.leaf 127) (.leaf 115)) (.leaf 120)) (.leaf 49)) (.leaf 29)) (.leaf 113)) (.leaf 129))) (.pivot 4 (.pivot 20 (.leaf 9) (.leaf 104)) (.pivot 19 (.pivot 13 (.pivot 15 (.pivot 21 (.leaf 127) (.leaf 120)) (.leaf 115)) (.leaf 29)) (.leaf 129)))) (.pivot 13 (.pivot 19 (.pivot 17 (.pivot 24 (.pivot 15 (.pivot 30 (.pivot 20 (.pivot 31 (.leaf 5) (.pivot 4 (.pivot 22 (.leaf 23) (.pivot 10 (.pivot 23 (.leaf 1) (.pivot 11 (.leaf 11) (.leaf 71))) (.leaf 105))) (.pivot 27 (.leaf 17) (.leaf 125)))) (.leaf 104)) (.leaf 143)) (.leaf 43)) (.pivot 15 (.pivot 30 (.pivot 20 (.pivot 23 (.pivot 10 (.leaf 1) (.leaf 105)) (.leaf 72)) (.leaf 104)) (.leaf 143)) (.leaf 43))) (.leaf 45)) (.leaf 149)) (.leaf 28)))) [12, 5, 8, 7, 9, 0] [16, 6, 3, 1, 2] (by decide +kernel)
#print axioms originalTreeForces009224

end FiniteTopology.ThirteenExceptionalTenCoreMarkedSourceDenial17
