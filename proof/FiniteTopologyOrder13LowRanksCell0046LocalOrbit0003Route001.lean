module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0003Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0003

open Order13LowRanksCell0046

def routePart001 : List IncidenceTopRoute := [
  ⟨[6, 7, 9, 12], 14, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 11, 9, 12]⟩,
  ⟨[6, 7, 9, 9], 8, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[6, 7, 10, 11], 19, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 7, 13, 14], 20, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 9, 11, 12], 12, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[6, 9, 14, 15], 15, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[6, 10, 13, 15], 21, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[6, 11, 13, 14], 22, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[7, 7, 10, 10], 17, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[7, 9, 10, 12], 10, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[7, 9, 14, 14], 16, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[7, 10, 13, 14], 22, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[9, 10, 14, 15], 11, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[9, 11, 14, 14], 13, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 10, 13, 15], 18, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 13, 14], 20, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[13, 13, 14, 14], 23, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart001_checked :
    routePart001.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart001_checked

end Order13LowRanksCell0046.LocalOrbit0003

end FiniteTopology
