module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0008Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0008

open Order13LowRanksCell0109

def routePart033 : List IncidenceTopRoute := [
  ⟨[17, 22, 26, 29], 91, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 27, 30], 92, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 27, 28], 91, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 12, 11]⟩,
  ⟨[17, 22, 29, 30], 92, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 25, 30, 30], 118, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[18, 21, 25, 30], 143, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[18, 22, 25, 29], 150, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[19, 20, 25, 30], 143, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[19, 22, 25, 30], 184, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[19, 22, 25, 28], 183, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[20, 22, 25, 27], 150, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 30], 184, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 183, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 29], 191, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 27], 191, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 25, 25, 30], 194, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart033_checked :
    routePart033.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart033_checked

end Order13LowRanksCell0109.LocalOrbit0008

end FiniteTopology
