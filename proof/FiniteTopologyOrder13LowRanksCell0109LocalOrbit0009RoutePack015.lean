module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0009Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0009

open Order13LowRanksCell0109

def routePart045 : List IncidenceTopRoute := [
  ⟨[18, 21, 25, 30], 216, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[18, 22, 25, 29], 223, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[19, 20, 25, 30], 216, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[19, 22, 25, 30], 257, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[19, 22, 25, 28], 256, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[20, 22, 25, 27], 223, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 30], 257, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 256, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 29], 264, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 27], 264, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 25, 30], 267, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart045_checked :
    routePart045.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart045_checked

end Order13LowRanksCell0109.LocalOrbit0009

end FiniteTopology
