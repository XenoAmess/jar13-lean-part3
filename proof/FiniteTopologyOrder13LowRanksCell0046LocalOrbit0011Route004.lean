module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0011Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0011

open Order13LowRanksCell0046

def routePart004 : List IncidenceTopRoute := [
  ⟨[11, 11, 12, 13], 46, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 12, 12], 44, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 13, 14], 48, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 12, 11]⟩,
  ⟨[11, 11, 13, 13], 49, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 14, 14], 47, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[12, 13, 14, 15], 54, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 13, 14, 15], 55, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 14, 14, 15], 55, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩]

theorem routePart004_checked :
    routePart004.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart004_checked

end Order13LowRanksCell0046.LocalOrbit0011

end FiniteTopology
