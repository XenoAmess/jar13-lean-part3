module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0010Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0010

open Order13LowRanksCell0109

def routePart015 : List IncidenceTopRoute := [
  ⟨[14, 19, 20, 25], 83, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[14, 19, 22, 25], 92, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 21, 22, 25], 92, #[1, 0, 2, 3, 4, 6, 5, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 22, 25, 25], 95, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 17, 30, 30], 50, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 64, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 94, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩]

theorem routePart015_checked :
    routePart015.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart015_checked

end Order13LowRanksCell0109.LocalOrbit0010

end FiniteTopology
