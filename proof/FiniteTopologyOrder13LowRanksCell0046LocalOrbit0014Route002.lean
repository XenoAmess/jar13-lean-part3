module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0014Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0014

open Order13LowRanksCell0046

def routePart002 : List IncidenceTopRoute := [
  ⟨[9, 11, 13, 14], 48, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[9, 12, 14, 15], 49, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[9, 14, 14, 15], 50, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 12, 13], 51, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 13, 14], 52, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 12, 13, 14], 53, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 13, 14, 14], 54, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart002_checked :
    routePart002.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart002_checked

end Order13LowRanksCell0046.LocalOrbit0014

end FiniteTopology
