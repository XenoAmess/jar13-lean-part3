module

public import FiniteTopologyR865OrdinaryEightElevenCoreRouteEvidence
public import ThirteenElevenCoreFinalFastScan048
public import ThirteenElevenCoreFinalFastScan049
public meta import Mathlib.Tactic.FinCases

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 25000

namespace R865RouteGroup06.C096

open ThirteenElevenCore.FinalRoutes.Prepared.C096

theorem route {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : HasCanonicalMarkedModel mark raw := by
  apply has_canonical_marked_model verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms route

end R865RouteGroup06.C096

namespace R865RouteGroup06.C097

open ThirteenElevenCore.FinalRoutes.Prepared.C097

theorem route {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : HasCanonicalMarkedModel mark raw := by
  apply has_canonical_marked_model verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms route

end R865RouteGroup06.C097

namespace R865RouteGroup06.C098

open ThirteenElevenCore.FinalRoutes.Prepared.C098

theorem route {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : HasCanonicalMarkedModel mark raw := by
  apply has_canonical_marked_model verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms route

end R865RouteGroup06.C098

namespace R865RouteGroup06.C099

open ThirteenElevenCore.FinalRoutes.Prepared.C099

theorem route {mark : Fin 12} {raw : Rows}
    (found : raw ∈ prunedMarkedRows base mark) : HasCanonicalMarkedModel mark raw := by
  apply has_canonical_marked_model verified resolved
  fin_cases mark
  · exact checked_prepared_routes_sound ups_checked downs_checked m00_proposals m00_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m01_proposals m01_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m02_proposals m02_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m03_proposals m03_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m04_proposals m04_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m05_proposals m05_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m06_proposals m06_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m07_proposals m07_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m08_proposals m08_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m09_proposals m09_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m10_proposals m10_covered found
  · exact checked_prepared_routes_sound ups_checked downs_checked m11_proposals m11_covered found

#print axioms route

end R865RouteGroup06.C099

namespace R865RouteGroup06

def rows : List Rows := [
  Prepared.C096.base,
  Prepared.C097.base,
  Prepared.C098.base,
  Prepared.C099.base
]

theorem covered : CanonicalMarkedRoutes rows := by
  exact ⟨
    (fun seen _ => R865RouteGroup06.C096.route seen),
    (fun seen _ => R865RouteGroup06.C097.route seen),
    (fun seen _ => R865RouteGroup06.C098.route seen),
    (fun seen _ => R865RouteGroup06.C099.route seen),
    True.intro⟩

#print axioms covered

end R865RouteGroup06

end ThirteenElevenCore.FinalRoutes
