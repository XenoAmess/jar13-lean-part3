module

public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup00
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup01
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup02
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup03
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup04
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup05
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup06
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup07
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup08
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup09
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup10
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup11
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup12
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup13
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup14
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup15
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup16
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup17
public import FiniteTopologyR865OrdinaryEightTenCoreRouteGroup18
public import ThirteenTenCoreExactCatalogue

@[expose] public section

namespace ThirteenTenCore.FinalRoutes

open FiniteTopology Topology ThirteenNoBeatLayout.OneBeatCore

set_option maxHeartbeats 0
set_option maxRecDepth 25000

theorem all_intermediate_routes_covered : CanonicalMarkedRoutes Intermediate.models := by
  rw [← same_models]
  change CanonicalMarkedRoutes (R865RouteGroup00.rows ++ (R865RouteGroup01.rows ++ (R865RouteGroup02.rows ++ (R865RouteGroup03.rows ++ (R865RouteGroup04.rows ++ (R865RouteGroup05.rows ++ (R865RouteGroup06.rows ++ (R865RouteGroup07.rows ++ (R865RouteGroup08.rows ++ (R865RouteGroup09.rows ++ (R865RouteGroup10.rows ++ (R865RouteGroup11.rows ++ (R865RouteGroup12.rows ++ (R865RouteGroup13.rows ++ (R865RouteGroup14.rows ++ (R865RouteGroup15.rows ++ (R865RouteGroup16.rows ++ (R865RouteGroup17.rows ++ (R865RouteGroup18.rows)))))))))))))))))))
  exact marked_routes_append R865RouteGroup00.covered (marked_routes_append R865RouteGroup01.covered (marked_routes_append R865RouteGroup02.covered (marked_routes_append R865RouteGroup03.covered (marked_routes_append R865RouteGroup04.covered (marked_routes_append R865RouteGroup05.covered (marked_routes_append R865RouteGroup06.covered (marked_routes_append R865RouteGroup07.covered (marked_routes_append R865RouteGroup08.covered (marked_routes_append R865RouteGroup09.covered (marked_routes_append R865RouteGroup10.covered (marked_routes_append R865RouteGroup11.covered (marked_routes_append R865RouteGroup12.covered (marked_routes_append R865RouteGroup13.covered (marked_routes_append R865RouteGroup14.covered (marked_routes_append R865RouteGroup15.covered (marked_routes_append R865RouteGroup16.covered (marked_routes_append R865RouteGroup17.covered (R865RouteGroup18.covered))))))))))))))))))

theorem marked_model_of_existing_route {old raw : Rows} {mark : Fin 12}
    (known : old ∈ Intermediate.models)
    (scanned : raw ∈ prunedMarkedRows old mark)
    (canonical : twinCanonicalRow old mark raw) :
    HasCanonicalMarkedModel mark raw :=
  marked_routes_at_member known all_intermediate_routes_covered scanned canonical

#print axioms all_intermediate_routes_covered
#print axioms marked_model_of_existing_route

end ThirteenTenCore.FinalRoutes
