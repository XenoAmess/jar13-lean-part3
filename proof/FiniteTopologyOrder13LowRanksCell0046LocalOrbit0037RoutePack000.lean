module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0037Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0037

open Order13LowRanksCell0046

def routePart000 : List IncidenceTopRoute := [
  ⟨[5, 9, 10, 14], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 10, 10, 13], 1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 9, 14], 1, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 10, 13], 0, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 11, 10, 12]⟩]

theorem routePart000_checked :
    routePart000.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart000_checked

end Order13LowRanksCell0046.LocalOrbit0037

end FiniteTopology
