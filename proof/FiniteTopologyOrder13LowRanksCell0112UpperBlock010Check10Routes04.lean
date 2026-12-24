module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10Record

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

def routePatchPart012 : List IncidenceTopRoute := [
  ⟨[13, 15, 21, 23], 287, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 19, 31], 289, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 21, 31], 290, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 23, 29], 293, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 23, 27], 292, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 23, 25], 291, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 19, 27, 29], 294, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 21, 23, 27], 295, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[13, 21, 27, 27], 296, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 19, 29], 300, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 19, 27], 299, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 19, 25], 298, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 19, 23], 297, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 29], 304, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 27], 303, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 25], 302, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[14, 15, 21, 23], 301, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 19, 21], 306, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 19, 19], 305, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 15, 21, 21], 307, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 19, 29], 308, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 29], 311, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 27], 310, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨[15, 19, 21, 25], 309, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePatchPart012_checked : routePatchPart012.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  decide +kernel

#print axioms routePatchPart012_checked

def routePatchPart013 : List IncidenceTopRoute := [
  ⟨[15, 21, 21, 27], 312, #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

theorem routePatchPart013_checked : routePatchPart013.all (checkIncidenceTopRoute 13 blockMiddle routePatchRecord.bottoms targets) = true := by
  decide +kernel

#print axioms routePatchPart013_checked

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
