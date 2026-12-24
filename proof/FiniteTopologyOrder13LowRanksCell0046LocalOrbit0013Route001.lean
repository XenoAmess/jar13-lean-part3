module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0013Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0013

open Order13LowRanksCell0046

def routePart001 : List IncidenceTopRoute := [
  ⟨[6, 7, 12, 13], 18, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 9, 15], 14, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[6, 9, 11, 14], 16, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[6, 9, 11, 13], 17, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[6, 9, 12, 15], 19, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 11, 12, 13], 20, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[7, 9, 9, 14], 15, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 9, 10, 12], 11, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[7, 9, 12, 14], 20, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[9, 11, 12, 14], 18, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 10, 13, 13], 9, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 13, 13, 14], 13, #[0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 11, 12, 10]⟩,
  ⟨[13, 13, 14, 14], 21, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart001_checked :
    routePart001.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart001_checked

end Order13LowRanksCell0046.LocalOrbit0013

end FiniteTopology
