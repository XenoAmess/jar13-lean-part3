module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0040Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0040

open Order13LowRanksCell0046

def routePart002 : List IncidenceTopRoute := [
  ⟨[7, 9, 10, 13], 7, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 9, 10, 12], 6, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 10, 10, 13], 2, #[0, 1, 2, 4, 3, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[9, 9, 14, 14], 3, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 10, 13, 14], 8, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 10, 13, 13], 3, #[0, 1, 2, 4, 3, 6, 5, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart002_checked :
    routePart002.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart002_checked

end Order13LowRanksCell0046.LocalOrbit0040

end FiniteTopology
