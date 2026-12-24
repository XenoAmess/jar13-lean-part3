module

public import FiniteTopologyDeepEightMiddle5PrincipalResolved
public import FiniteTopologyDeepEightMiddle6PrincipalResolved
public import FiniteTopologyDeepEightMiddle7PrincipalResolved
public import FiniteTopologyDeepEightMiddle8PrincipalResolved

@[expose] public section

namespace FiniteTopology.DeepEightCatalogue

open DeepEightSeedForms

/-- The complete marked audit of the eleven-point ordinary-core sector. -/
theorem eleven_point_core_marked_endpoints_classified (degree : Nat)
    (lower : 5 ≤ degree) (upper : degree ≤ 8) : CoversMarkedTwoBeatSeed (rowsForSeed 8 degree) := by
  interval_cases degree
  · exact Middle5PrincipalResolved.covers
  · exact Middle6PrincipalResolved.covers
  · exact Middle7PrincipalResolved.covers
  · exact Middle8PrincipalResolved.covers

#print axioms eleven_point_core_marked_endpoints_classified

end FiniteTopology.DeepEightCatalogue
