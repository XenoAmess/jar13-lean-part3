module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0015Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0015

open Order13LowRanksCell0109

def routePart018 : List IncidenceTopRoute := [
  ⟨[14, 17, 22, 29], 88, #[1, 0, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 22, 27], 88, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 25, 30], 99, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[14, 18, 21, 25], 108, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 19, 20, 25], 108, #[1, 0, 3, 2, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[14, 19, 22, 25], 117, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 21, 22, 25], 117, #[1, 0, 3, 2, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 22, 25, 25], 120, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 17, 30, 30], 75, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 89, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 119, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart018_checked :
    routePart018.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart018_checked

end Order13LowRanksCell0109.LocalOrbit0015

end FiniteTopology
