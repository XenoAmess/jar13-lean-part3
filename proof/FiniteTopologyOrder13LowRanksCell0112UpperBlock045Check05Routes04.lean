module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock045Check05Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock045

open Order13LowRanksCell0112

def routePatchPart012 : List IncidenceTopRoute := [
  ⟨[15, 15, 19, 21], 155, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 19, 19], 154, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 21, 25], 157, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 21, 21], 156, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 25, 25], 156, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 19, 29], 158, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 29], 160, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 27], 159, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 23, 25], 159, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 12, 11]⟩,
  ⟨[15, 19, 25, 29], 160, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 21, 21, 27], 161, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 21, 23, 25], 162, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 21, 25, 27], 162, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 12, 10, 11]⟩,
  ⟨[15, 23, 25, 25], 161, #[0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 12, 10, 11]⟩]

theorem routePatchPart012_checked : routePatchPart012.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  decide +kernel

#print axioms routePatchPart012_checked

end Order13LowRanksCell0112.UpperBlock045

end FiniteTopology
