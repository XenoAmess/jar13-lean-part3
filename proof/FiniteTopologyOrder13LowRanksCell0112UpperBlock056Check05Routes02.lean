module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock056Check05Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock056

open Order13LowRanksCell0112

def routePatchPart006 : List IncidenceTopRoute := [
  ⟨[13, 14, 23, 25], 144, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 14, 25, 27], 145, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 15, 19, 25], 147, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 15, 19, 21], 146, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 19, 29], 148, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 21, 27], 149, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 23, 25], 150, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 25], 152, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 21], 151, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 25, 25], 153, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 25], 154, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePatchPart006_checked : routePatchPart006.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  decide +kernel

#print axioms routePatchPart006_checked

end Order13LowRanksCell0112.UpperBlock056

end FiniteTopology
