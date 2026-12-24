module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock001Check01Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock001

open Order13LowRanksCell0124

theorem routePatchFirst15 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 15 = [[15, 15, 19, 21], [15, 15, 19, 19], [15, 15, 21, 21], [15, 19, 19, 29], [15, 19, 21, 29], [15, 19, 21, 27], [15, 19, 21, 25], [15, 21, 21, 27]] := by
  decide +kernel

#print axioms routePatchFirst15

theorem routePatchFirst19 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 19 = [[19, 19, 29, 29], [19, 21, 27, 29]] := by
  decide +kernel

#print axioms routePatchFirst19

theorem routePatchFirst21 :
    pinnedWeightIncidenceRosterFirstOfRecord blockMiddle blockOptions routePatchRecord 4 3 21 = [[21, 21, 27, 27]] := by
  decide +kernel

#print axioms routePatchFirst21

end Order13LowRanksCell0124.UpperBlock001

end FiniteTopology
