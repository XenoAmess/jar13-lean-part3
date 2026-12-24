module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0087Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0087

open Order13LowRanksCell0109

def routePart012 : List IncidenceTopRoute := [
  ⟨[14, 14, 17, 25], 92, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 11, 9, 12]⟩,
  ⟨[14, 14, 17, 21], 70, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[14, 15, 17, 20], 66, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[14, 17, 17, 30], 57, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 18, 29], 60, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 19, 28], 63, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 20, 27], 67, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 21, 26], 71, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 22, 25], 79, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 18, 21, 25], 106, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 19, 20, 25], 123, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[15, 17, 18, 28], 61, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[15, 17, 20, 26], 68, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[15, 18, 20, 25], 99, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩]

theorem routePart012_checked :
    routePart012.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart012_checked

end Order13LowRanksCell0109.LocalOrbit0087

end FiniteTopology
