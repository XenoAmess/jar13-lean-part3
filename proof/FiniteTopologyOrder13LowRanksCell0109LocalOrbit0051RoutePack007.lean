module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0051Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0051

open Order13LowRanksCell0109

def routePart021 : List IncidenceTopRoute := [
  ⟨[15, 17, 22, 24], 419, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 17, 30, 30], 421, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 21, 26, 30], 422, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 423, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 26, 29], 424, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 21, 26, 26], 425, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 426, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[22, 22, 25, 25], 427, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart021_checked :
    routePart021.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart021_checked

end Order13LowRanksCell0109.LocalOrbit0051

end FiniteTopology
