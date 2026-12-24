module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0031Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0031

open Order13LowRanksCell0109

def routePart048 : List IncidenceTopRoute := [
  ⟨[21, 25, 26, 30], 266, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[21, 26, 26, 29], 267, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 27], 257, #[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 23, 25, 26], 260, #[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11]⟩,
  ⟨[22, 23, 25, 25], 261, #[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 25, 30], 267, #[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 26, 29], 266, #[0, 1, 2, 3, 5, 4, 6, 8, 7, 9, 11, 10, 12]⟩]

theorem routePart048_checked :
    routePart048.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart048_checked

end Order13LowRanksCell0109.LocalOrbit0031

end FiniteTopology
