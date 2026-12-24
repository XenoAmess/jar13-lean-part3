module

public import FiniteTopologyModernThirteenDeepSevenSameThreeBeatNormalForm
public import FiniteTopologyModernSevenHeightOneProfiles
public import FiniteTopologyModernHeightOneSecondCover
public import FiniteTopologyLSRowConnectivityCheck
public meta import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

open Topology DeepEightSeedForms TwelveDeepSevenEndpoints

set_option maxRecDepth 30000
set_option maxHeartbeats 0

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

private def seedTips : Fin 7 → Fin 10 := ![3,4,5,6,7,8,9]

private def seedCover (r : Nat) : List CategoricalPiece :=
  (List.range 7).map fun j =>
    let tip := j+3
    let low := if j < r then [0,1,2] else [0,1]
    piece 10 (low ++ [tip]) ((low.map fun x => ([x],tip)) ++ [(low ++ [tip],0)])

theorem extremal_seed_profile {r : Nat} (minimum : 5 ≤ r) (maximum : r ≤ 7)
    (ord : StrictOrder 10 (rowsForSeed 7 r)) : OrderCategoryDepthAt (CategoryOrder ord) 2 2 7 2 := by
  have height :
      ∀ a b c : Fin 10, strict (rowsForSeed 7 r) a b = true →
        strict (rowsForSeed 7 r) b c = true → False := by
    interval_cases r <;> decide +kernel
  have pairs : ∀ i j : Fin 7, i ≠ j → ∃ a b : Fin 10, a ≠ b ∧
      strict (rowsForSeed 7 r) a (seedTips i) = true ∧
      strict (rowsForSeed 7 r) a (seedTips j) = true ∧
      strict (rowsForSeed 7 r) b (seedTips i) = true ∧
      strict (rowsForSeed 7 r) b (seedTips j) = true := by
    interval_cases r <;> decide +kernel
  have pieces : checkCategoricalPieces 10 (rowsForSeed 7 r) (seedCover r) = true := by
    interval_cases r <;> decide +kernel
  have ordinary :=
    ordinary_of_height_one_clique ord seedTips (by decide +kernel) height pairs
      (checkCategoricalPieces_sound ord pieces)
  have linked : orderComponentCount (CategoryOrder ord) = 1 := by
    apply orderComponentCount_one_of_rowConnectivityCheck ord
    interval_cases r <;> decide +kernel
  let center : CategoryOrder ord := (0 : Fin 10)
  have positive :
      HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 2)) 2 :=
    secondSubdivision_hasCategoricalOpenCover_two_of_height_le_one center
      ((orderComponentCount_eq_one_iff_connected center).mp linked) height
  have negative : (2 : Nat) = 2 →
      ¬ HasCategoricalOpenCover (WithLowerSet (IteratedSubdivision (CategoryOrder ord) 1)) 2 := by
    intro _
    apply DeepEightComparability.no_firstCover_of_denseHeightOneCheck ord
    interval_cases r <;> decide +kernel
  have euler : orderEuler 10 (rowsForSeed 7 r) ≠ 1 := by interval_cases r <;> decide +kernel
  exact profile_from_covers ord (by decide) (by decide) (by decide) ordinary positive negative euler

#print axioms extremal_seed_profile

end FiniteTopology.MarkedOrder.ThirteenDeepSevenSame

