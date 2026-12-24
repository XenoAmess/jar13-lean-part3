module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0008Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0008

open Order13LowRanksCell0046

def routePart002 : List IncidenceTopRoute := [
  ⟨[10, 11, 12, 13], 18, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 11, 14, 15], 19, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[10, 13, 14, 15], 24, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 11, 12, 14], 25, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 12, 13, 14], 27, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[11, 14, 14, 15], 28, #[0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 10, 11, 12]⟩,
  ⟨[13, 14, 14, 15], 29, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart002_checked :
    routePart002.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart002_checked

end Order13LowRanksCell0046.LocalOrbit0008

end FiniteTopology
