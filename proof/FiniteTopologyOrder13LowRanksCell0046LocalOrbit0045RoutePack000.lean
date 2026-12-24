module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0045Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0045

open Order13LowRanksCell0046

def routePart000 : List IncidenceTopRoute := [
  ⟨[3, 5, 10, 14], 1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[3, 5, 10, 12], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[3, 6, 9, 14], 1, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10, 12]⟩,
  ⟨[3, 6, 9, 12], 0, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10, 12]⟩,
  ⟨[3, 6, 10, 13], 2, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 5, 10, 14], 3, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 9, 14], 4, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 10, 13], 6, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 10, 11], 5, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 7, 10, 10], 7, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 9, 10, 14], 4, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[5, 10, 10, 13], 8, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 6, 9, 13], 8, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 11, 9, 12]⟩,
  ⟨[6, 6, 9, 11], 7, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[6, 7, 9, 10], 5, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[6, 9, 9, 14], 3, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[6, 9, 10, 13], 6, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩]

theorem routePart000_checked :
    routePart000.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart000_checked

end Order13LowRanksCell0046.LocalOrbit0045

end FiniteTopology
