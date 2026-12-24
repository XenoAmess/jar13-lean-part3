module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0077Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0077

open Order13LowRanksCell0109

def routePart006 : List IncidenceTopRoute := [
  ⟨[11, 14, 17, 22], 18, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 10, 12, 9, 11]⟩,
  ⟨[11, 14, 17, 21], 15, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 10, 12, 9, 11]⟩,
  ⟨[11, 14, 17, 20], 14, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 10, 12, 9, 11]⟩,
  ⟨[11, 14, 18, 21], 17, #[0, 1, 3, 2, 5, 4, 8, 7, 6, 10, 12, 9, 11]⟩,
  ⟨[12, 13, 18, 19], 3, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[12, 14, 17, 19], 3, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[12, 15, 17, 18], 1, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[13, 13, 18, 19], 5, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[13, 14, 17, 19], 4, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[13, 14, 18, 19], 4, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 12, 11, 9, 10]⟩,
  ⟨[13, 15, 17, 18], 2, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[13, 15, 18, 18], 0, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[14, 14, 17, 19], 5, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩,
  ⟨[14, 15, 17, 18], 2, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 11, 12, 10, 9]⟩,
  ⟨[14, 15, 17, 17], 0, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 12, 9, 10]⟩]

theorem routePart006_checked :
    routePart006.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart006_checked

end Order13LowRanksCell0109.LocalOrbit0077

end FiniteTopology
