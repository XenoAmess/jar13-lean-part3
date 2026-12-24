module

public import FiniteTopologyCategoryDepthSupport
public import FiniteTopologyDeepEightBeatFreeNormalForm
public import FiniteTopologyLSCategoricalPieces

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources

open Topology

set_option maxHeartbeats 0
set_option maxRecDepth 95000
set_option linter.style.haveILetI false

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    Fintype (CategoryOrder ord) := inferInstanceAs (Fintype (Fin n))
local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) :
    DecidableEq (CategoryOrder ord) := inferInstanceAs (DecidableEq (Fin n))

namespace Source103

def rows : Rows := [8184, 8184, 8112, 8064, 4224, 7936, 0, 0, 0, 0, 0, 0, 0]
private def cover : List CategoricalPiece := [
  ⟨[0, 1, 2, 3, 4, 5, 7, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 7, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 7, 8, 6, 7, 8, 9, 10, 11, 12], [3, 1, 2, 3, 7, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 3, 7, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 7, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 6, 4, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 6, 12, 8, 9, 10, 11, 12], [1, 1, 2, 1, 12, 8, 6, 12, 8, 9, 10, 11, 12], [1, 1, 5, 1, 12, 8, 6, 12, 8, 9, 10, 11, 12], [1, 1, 1, 1, 12, 8, 6, 12, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 8, 6, 12, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 6, 12, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 6, 1, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 6, 1, 1, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 6], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [6, 6, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [9, 9, 9, 9, 4, 9, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [10, 10, 10, 10, 4, 10, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [11, 11, 11, 11, 4, 11, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 4, 5, 12], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [12, 12, 12, 12, 12, 12, 6, 7, 8, 9, 10, 11, 12]]⟩]
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => actual.1.2 6 (by decide) (checkCategoricalPieces_sound ord (pieces := cover) (by decide +kernel))

#print axioms not_deep_seven

end Source103

namespace Source106

def rows : Rows := [8184, 8184, 8176, 8128, 4288, 7936, 0, 0, 0, 0, 0, 0, 0]
private def cover : List CategoricalPiece := [
  ⟨[0, 1, 2, 3, 4, 5, 6, 8], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 6, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 6, 8, 6, 7, 8, 9, 10, 11, 12], [3, 1, 2, 3, 6, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 3, 6, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 6, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 6, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 4, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 4, 8, 12, 7, 8, 9, 10, 11, 12], [1, 1, 2, 1, 12, 8, 12, 7, 8, 9, 10, 11, 12], [1, 1, 5, 1, 12, 8, 12, 7, 8, 9, 10, 11, 12], [1, 1, 1, 1, 12, 8, 12, 7, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 8, 12, 7, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 12, 7, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 1, 7, 8, 9, 10, 11, 12], [1, 1, 1, 1, 1, 1, 1, 7, 1, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 4, 7], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [7, 7, 7, 7, 7, 5, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 9], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [9, 9, 9, 9, 4, 9, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 10], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [10, 10, 10, 10, 4, 10, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 5, 11], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [11, 11, 11, 11, 4, 11, 6, 7, 8, 9, 10, 11, 12]]⟩,
  ⟨[0, 1, 2, 3, 4, 5, 12], [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [12, 12, 12, 12, 12, 12, 6, 7, 8, 9, 10, 11, 12]]⟩]
theorem not_deep_seven (ord : StrictOrder 13 rows) :
    ¬ OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 :=
  fun actual => actual.1.2 6 (by decide) (checkCategoricalPieces_sound ord (pieces := cover) (by decide +kernel))

#print axioms not_deep_seven

end Source106

end FiniteTopology.MarkedOrder.TwelveDeepSevenFour.ThirteenBeatFreeSources
