module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock008Check03Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock008

open Order13LowRanksCell0124

theorem routePatchFirst15 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 15 = [[15, 15, 19, 25], [15, 15, 19, 19], [15, 15, 25, 25], [15, 19, 19, 29], [15, 19, 21, 25], [15, 19, 23, 25], [15, 19, 25, 29], [15, 23, 25, 25]] := by
  decide +kernel

#print axioms routePatchFirst15

theorem routePatchFirst19 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 19 = [[19, 19, 29, 29], [19, 23, 25, 29]] := by
  decide +kernel

#print axioms routePatchFirst19

theorem routePatchFirst21 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 21 = [] := by
  decide +kernel

#print axioms routePatchFirst21

end Order13LowRanksCell0124.UpperBlock008

end FiniteTopology
