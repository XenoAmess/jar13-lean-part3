module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0004Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0004

open Order13LowRanksCell0109

def routePart015 : List IncidenceTopRoute := [
  ⟨[14, 17, 22, 29], 34, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 25, 30], 31, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 11, 9, 10, 12]⟩,
  ⟨[14, 17, 26, 29], 34, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 11, 9, 10, 12]⟩,
  ⟨[14, 18, 21, 29], 33, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 11, 9, 10, 12]⟩,
  ⟨[14, 18, 25, 29], 33, #[0, 1, 3, 2, 5, 4, 8, 7, 6, 11, 9, 10, 12]⟩,
  ⟨[14, 21, 21, 26], 38, #[0, 1, 2, 3, 4, 5, 6, 8, 7, 11, 9, 10, 12]⟩,
  ⟨[14, 21, 22, 25], 40, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 12, 9, 10, 11]⟩,
  ⟨[14, 21, 25, 26], 40, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 12, 11, 9, 10]⟩,
  ⟨[14, 22, 25, 25], 38, #[0, 1, 2, 3, 4, 5, 8, 6, 7, 11, 12, 9, 10]⟩,
  ⟨[17, 17, 30, 30], 8, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[17, 18, 29, 30], 11, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[17, 21, 26, 30], 30, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[17, 22, 25, 30], 30, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 9, 11, 10, 12]⟩,
  ⟨[17, 22, 26, 29], 32, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[18, 18, 29, 29], 8, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[18, 21, 25, 30], 32, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[18, 21, 26, 29], 30, #[0, 1, 3, 2, 5, 4, 8, 7, 6, 9, 11, 10, 12]⟩,
  ⟨[18, 22, 25, 29], 30, #[0, 1, 3, 2, 5, 4, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[21, 21, 26, 26], 37, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩,
  ⟨[21, 22, 25, 26], 39, #[0, 1, 2, 3, 4, 5, 7, 8, 6, 9, 10, 11, 12]⟩]

theorem routePart015_checked :
    routePart015.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart015_checked

def routePart016 : List IncidenceTopRoute := [
  ⟨[22, 22, 25, 25], 37, #[0, 1, 2, 3, 4, 5, 8, 7, 6, 11, 12, 9, 10]⟩]

theorem routePart016_checked :
    routePart016.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart016_checked

end Order13LowRanksCell0109.LocalOrbit0004

end FiniteTopology
