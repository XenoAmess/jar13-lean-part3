module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0033Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0033

open Order13LowRanksCell0046

def routePart000 : List IncidenceTopRoute := [
  ⟨[3, 5, 10, 12], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[3, 6, 9, 12], 0, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 5, 10, 11], 1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 9, 11], 2, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 10, 11], 2, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12]⟩,
  ⟨[5, 7, 9, 10], 3, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 7, 10, 10], 4, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 9, 14, 14], 5, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 10, 11, 12], 6, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 10, 13, 14], 7, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 6, 9, 11], 1, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 7, 9, 10], 3, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 12, 11]⟩,
  ⟨[6, 7, 9, 9], 4, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 11, 12], 6, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 13, 14], 7, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 12, 11]⟩,
  ⟨[6, 10, 13, 13], 5, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[7, 9, 10, 12], 8, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart000_checked :
    routePart000.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart000_checked

end Order13LowRanksCell0046.LocalOrbit0033

end FiniteTopology
