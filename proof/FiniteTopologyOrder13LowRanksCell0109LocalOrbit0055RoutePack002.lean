module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0055Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0055

open Order13LowRanksCell0109

def routePart006 : List IncidenceTopRoute := [
  ⟨[10, 21, 22, 25], 144, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 12, 17, 22], 145, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 14, 17, 22], 147, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[11, 14, 17, 20], 146, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[12, 14, 17, 19], 148, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 14, 17, 26], 150, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 14, 17, 18], 149, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 17, 22, 26], 151, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 14, 17, 25], 153, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 14, 17, 19], 152, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 17, 17, 30], 154, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 17, 21, 26], 155, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 17, 22, 25], 156, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePart006_checked :
    routePart006.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart006_checked

end Order13LowRanksCell0109.LocalOrbit0055

end FiniteTopology
