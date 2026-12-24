module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0024Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0024

open Order13LowRanksCell0109

def routePart042 : List IncidenceTopRoute := [
  ⟨[22, 23, 25, 26], 532, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 25, 30], 536, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 26, 29], 537, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart042_checked :
    routePart042.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart042_checked

end Order13LowRanksCell0109.LocalOrbit0024

end FiniteTopology
