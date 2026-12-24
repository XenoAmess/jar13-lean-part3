module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0052Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0052

open Order13LowRanksCell0109

def routePart003 : List IncidenceTopRoute := [
  ⟨[10, 17, 21, 30], 41, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[10, 17, 22, 29], 37, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[10, 21, 21, 26], 43, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[10, 21, 22, 25], 44, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 12, 17, 22], 38, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[11, 14, 17, 20], 36, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[12, 14, 17, 19], 34, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 12, 9, 10]⟩,
  ⟨[13, 14, 17, 26], 44, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 10, 9, 12]⟩,
  ⟨[13, 14, 17, 18], 31, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 12, 11, 10, 9]⟩,
  ⟨[13, 17, 22, 26], 40, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 14, 17, 25], 43, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 10, 11, 9, 12]⟩,
  ⟨[14, 17, 17, 30], 33, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 21, 26], 42, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 22, 25], 39, #[0, 2, 1, 3, 5, 4, 6, 8, 7, 11, 9, 10, 12]⟩]

theorem routePart003_checked :
    routePart003.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart003_checked

end Order13LowRanksCell0109.LocalOrbit0052

end FiniteTopology
