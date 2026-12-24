module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0044Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0044

open Order13LowRanksCell0046

def routePart000 : List IncidenceTopRoute := [
  ⟨[3, 5, 9, 14], 0, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[3, 5, 10, 13], 1, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[3, 6, 9, 13], 1, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 11, 10, 12]⟩,
  ⟨[5, 5, 10, 11], 2, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 6, 9, 11], 3, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[5, 7, 9, 10], 3, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[6, 7, 9, 9], 2, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩]

theorem routePart000_checked :
    routePart000.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart000_checked

end Order13LowRanksCell0046.LocalOrbit0044

end FiniteTopology
