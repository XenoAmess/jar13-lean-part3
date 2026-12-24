module

public import FiniteTopologyOrder13LowRanksCell0046LocalOrbit0000Inputs

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.LocalOrbit0000

open Order13LowRanksCell0046

def routePart003 : List IncidenceTopRoute := [
  ⟨[13, 14, 14, 15], 23, #[0, 1, 2, 3, 4, 6, 5, 7, 8, 11, 9, 10, 12]⟩]

theorem routePart003_checked :
    routePart003.all (checkIncidenceTopRoute 13 middle bottom targets) = true := by
  decide +kernel

#print axioms routePart003_checked

end Order13LowRanksCell0046.LocalOrbit0000

end FiniteTopology
