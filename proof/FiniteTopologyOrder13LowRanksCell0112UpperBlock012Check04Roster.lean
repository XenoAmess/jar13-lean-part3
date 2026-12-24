module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First01
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First02
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First03
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First04
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock012Check04First05

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock012

open Order13LowRanksCell0112

theorem routePatchRoster :
    pinnedWeightIncidenceRoster blockMiddle routePatchRecord.bottoms blockOptions
      routePatchRecord.weights routePatchRecord.buckets routePatchRecord.residual 4 4 =
    routePatchRecord.routes.map IncidenceTopRoute.tops := by
  rw [pinnedWeightIncidenceRoster_eq_flatMap_first blockMiddle blockOptions routePatchRecord 4 2]
  change ([3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 19, 21, 23, 25, 27, 29, 31].flatMap (pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3)) =
    routePatchRecord.routes.map IncidenceTopRoute.tops
  simp only [List.flatMap_cons, List.flatMap_nil, routePatchFirst03, routePatchFirst05, routePatchFirst06, routePatchFirst07, routePatchFirst09, routePatchFirst10, routePatchFirst11, routePatchFirst12, routePatchFirst13, routePatchFirst14, routePatchFirst15, routePatchFirst19, routePatchFirst21, routePatchFirst23, routePatchFirst25, routePatchFirst27, routePatchFirst29, routePatchFirst31] <;> rfl

#print axioms routePatchRoster

end Order13LowRanksCell0112.UpperBlock012

end FiniteTopology
