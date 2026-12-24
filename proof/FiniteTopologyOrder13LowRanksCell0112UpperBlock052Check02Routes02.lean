module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock052Check02Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock052

open Order13LowRanksCell0112

def routePatchPart006 : List IncidenceTopRoute := [
  ⟨[13, 19, 21, 27], 75, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 23, 25], 75, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 12, 11]⟩,
  ⟨[14, 15, 21, 25], 77, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 21], 76, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 25, 25], 76, #[0, 1, 2, 3, 4, 5, 7, 6, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 25], 78, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePatchPart006_checked : routePatchPart006.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  decide +kernel

#print axioms routePatchPart006_checked

end Order13LowRanksCell0112.UpperBlock052

end FiniteTopology
