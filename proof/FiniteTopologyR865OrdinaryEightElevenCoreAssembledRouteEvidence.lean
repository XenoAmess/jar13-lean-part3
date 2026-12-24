module

public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup00
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup01
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup02
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup03
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup04
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup05
public import FiniteTopologyR865OrdinaryEightElevenCoreRouteGroup06
public import ThirteenElevenCoreExactCatalogue

@[expose] public section

namespace ThirteenElevenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem all_intermediate_routes_covered : CanonicalMarkedRoutes Intermediate.models := by
  rw [← same_models]
  change CanonicalMarkedRoutes (R865RouteGroup00.rows ++ (R865RouteGroup01.rows ++ (R865RouteGroup02.rows ++ (R865RouteGroup03.rows ++ (R865RouteGroup04.rows ++ (R865RouteGroup05.rows ++ (R865RouteGroup06.rows)))))))
  exact marked_routes_append R865RouteGroup00.covered (marked_routes_append R865RouteGroup01.covered (marked_routes_append R865RouteGroup02.covered (marked_routes_append R865RouteGroup03.covered (marked_routes_append R865RouteGroup04.covered (marked_routes_append R865RouteGroup05.covered (R865RouteGroup06.covered))))))

theorem marked_model_of_existing_route {old raw : Rows} {mark : Fin 12}
    (known : old ∈ Intermediate.models)
    (scanned : raw ∈ prunedMarkedRows old mark)
    (canonical : twinCanonicalRow old mark raw) :
    HasCanonicalMarkedModel mark raw :=
  marked_routes_at_member known all_intermediate_routes_covered scanned canonical

#print axioms all_intermediate_routes_covered
#print axioms marked_model_of_existing_route

end ThirteenElevenCore.FinalRoutes
