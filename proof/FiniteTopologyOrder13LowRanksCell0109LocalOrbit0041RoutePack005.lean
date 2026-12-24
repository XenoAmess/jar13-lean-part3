module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0041Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0041

open Order13LowRanksCell0109

def routePart015 : List IncidenceTopRoute := [
  ⟨[14, 14, 25, 25], 76, #[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 17, 21, 26], 83, #[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 10, 12, 11]⟩,
  ⟨[14, 17, 22, 25], 83, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 18, 21, 25], 82, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 21, 21, 26], 85, #[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 11, 12, 10]⟩,
  ⟨[14, 21, 22, 25], 84, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 12]⟩,
  ⟨[14, 21, 25, 26], 84, #[0, 1, 3, 2, 5, 4, 7, 6, 8, 9, 12, 11, 10]⟩,
  ⟨[14, 22, 25, 25], 85, #[0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 21, 26, 26], 86, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 87, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 86, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 11, 12, 9, 10]⟩]

theorem routePart015_checked :
    routePart015.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart015_checked

end Order13LowRanksCell0109.LocalOrbit0041

end FiniteTopology
