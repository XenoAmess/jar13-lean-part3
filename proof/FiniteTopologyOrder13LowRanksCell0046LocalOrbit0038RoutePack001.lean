module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0038Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0038

open Order13LowRanksCell0046

def routePart002 : List IncidenceTopRoute := [
  ⟨[6, 9, 13, 14], 10, #[2, 3, 0, 1, 4, 7, 8, 6, 5, 11, 9, 10, 12]⟩,
  ⟨[6, 10, 11, 13], 8, #[2, 3, 0, 1, 4, 8, 7, 6, 5, 10, 9, 12, 11]⟩,
  ⟨[6, 10, 13, 13], 7, #[2, 3, 0, 1, 4, 8, 7, 5, 6, 9, 10, 11, 12]⟩,
  ⟨[7, 7, 9, 10], 7, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[7, 7, 9, 9], 4, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[7, 7, 10, 10], 4, #[0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[7, 9, 9, 14], 5, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 9, 10, 14], 8, #[0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[7, 9, 10, 13], 8, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 9, 10, 12], 0, #[2, 3, 0, 1, 4, 7, 8, 6, 5, 12, 10, 11, 9]⟩,
  ⟨[7, 10, 10, 13], 5, #[0, 1, 2, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[9, 9, 14, 14], 4, #[2, 3, 0, 1, 4, 7, 8, 6, 5, 9, 10, 11, 12]⟩,
  ⟨[9, 10, 13, 14], 9, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 10, 13, 13], 4, #[2, 3, 0, 1, 4, 8, 7, 6, 5, 9, 10, 11, 12]⟩]

theorem routePart002_checked :
    routePart002.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart002_checked

end Order13LowRanksCell0046.LocalOrbit0038

end FiniteTopology
