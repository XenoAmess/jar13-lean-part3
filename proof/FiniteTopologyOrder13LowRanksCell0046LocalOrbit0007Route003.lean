module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0007Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0007

open Order13LowRanksCell0046

def routePart003 : List IncidenceTopRoute := [
  ⟨[10, 14, 15, 15], 35, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 12, 12], 37, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 13, 14], 38, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 12, 14, 15], 41, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 13, 13, 14], 42, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[12, 13, 14, 15], 43, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 14, 15, 15], 44, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart003_checked :
    routePart003.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart003_checked

end Order13LowRanksCell0046.LocalOrbit0007

end FiniteTopology
