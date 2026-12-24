module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0014Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0014

open Order13LowRanksCell0109

def routePart012 : List IncidenceTopRoute := [
  ⟨[14, 17, 22, 29], 99, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 25, 30], 112, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 10, 9, 11, 12]⟩,
  ⟨[14, 18, 21, 25], 119, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 19, 20, 25], 126, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 21, 22, 25], 133, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 22, 25, 25], 136, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 17, 30, 30], 74, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 100, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 135, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart012_checked :
    routePart012.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart012_checked

end Order13LowRanksCell0109.LocalOrbit0014

end FiniteTopology
