module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0054

open Order13LowRanksCell0109

def routePart021 : List IncidenceTopRoute := [
  ⟨[17, 22, 26, 29], 420, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 21, 26, 26], 421, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 422, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 423, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart021_checked :
    routePart021.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart021_checked

end Order13LowRanksCell0109.LocalOrbit0054

end FiniteTopology
