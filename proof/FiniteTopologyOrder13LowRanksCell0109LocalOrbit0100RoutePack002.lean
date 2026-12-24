module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0100Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0100

open Order13LowRanksCell0109

def routePart006 : List IncidenceTopRoute := [
  ⟨[13, 18, 18, 29], 73, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[13, 18, 19, 28], 75, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[13, 18, 21, 26], 69, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[13, 18, 22, 25], 76, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 14, 17, 25], 65, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 10, 11, 9, 12]⟩,
  ⟨[14, 17, 17, 30], 42, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 18, 29], 48, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 19, 28], 51, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 21, 26], 45, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 22, 25], 57, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 18, 21, 25], 71, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[15, 17, 18, 28], 49, #[0, 2, 1, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩]

theorem routePart006_checked :
    routePart006.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart006_checked

end Order13LowRanksCell0109.LocalOrbit0100

end FiniteTopology
