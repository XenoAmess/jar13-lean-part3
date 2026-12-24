module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0001Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0001

open Order13LowRanksCell0046

def routePart002 : List IncidenceTopRoute := [
  ⟨[9, 10, 12, 15], 9, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 10, 13, 15], 10, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 11, 12, 14], 12, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 11, 13, 14], 13, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 14, 14, 15], 19, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 12, 13], 23, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 13, 13], 24, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 13, 14, 15], 28, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 13, 14, 14], 29, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart002_checked :
    routePart002.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart002_checked

end Order13LowRanksCell0046.LocalOrbit0001

end FiniteTopology
