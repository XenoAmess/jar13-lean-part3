module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0058Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0058

open Order13LowRanksCell0109

def routePart021 : List IncidenceTopRoute := [
  ⟨[15, 17, 17, 30], 233, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 17, 20, 26], 234, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 17, 21, 26], 235, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 17, 22, 26], 236, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 17, 22, 25], 235, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 12, 11]⟩,
  ⟨[15, 17, 22, 24], 234, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 12, 11]⟩,
  ⟨[17, 17, 30, 30], 237, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 21, 26, 30], 238, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 238, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 11, 10, 12]⟩,
  ⟨[17, 22, 26, 29], 239, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 21, 26, 26], 240, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 241, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 240, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 11, 12, 9, 10]⟩]

theorem routePart021_checked :
    routePart021.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart021_checked

end Order13LowRanksCell0109.LocalOrbit0058

end FiniteTopology
