module

public import FiniteTopologyR490ArchivedSortedCoverGate
public import FiniteTopologyR490FloorCoreSoundness
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix

open Topology ObstructionStructure WeakDeletionLevelLayouts R490FloorChecks R490FloorChecks.CoverGate
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)
open private prefixesFacts nondecreasingFacts allCoverTops_sound goodCoverage
  from FiniteTopologyR490ArchivedCoverGate

set_option maxHeartbeats 0
set_option maxRecDepth 30000

private theorem not_isolated_of_connected {P : Type} [PartialOrder P] [Nontrivial P]
    (base : P) (connected : ∀ x, Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) x base)
    (p : P) : ¬ (IsMin p ∧ IsMax p) := by
  rintro ⟨hmin, hmax⟩
  have equal_of_comparable (z : P) (h : p ≤ z ∨ z ≤ p) : z = p := by
    rcases h with h | h
    · exact le_antisymm (hmax h) h
    · exact le_antisymm h (hmin h)
  have iff_of_comparable (x y : P) (h : x ≤ y ∨ y ≤ x) : x = p ↔ y = p :=
    ⟨fun hx => equal_of_comparable y (hx ▸ h),
      fun hy => equal_of_comparable x (hy ▸ h.symm)⟩
  have reached (x y : P)
      (h : Relation.ReflTransGen (fun a b : P => a ≤ b ∨ b ≤ a) x y) : x = p ↔ y = p := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (iff_of_comparable _ _ h)
  have hb := (reached p base (connected p)).mp rfl
  obtain ⟨x, hx⟩ := exists_ne p
  exact hx ((reached x base (connected x)).mpr hb)


/-- Check an arbitrary row predicate on the same sound prefix enumeration
used by the ordinary-floor certificate tables. -/
def coveredPrefixAll (n k : Nat) (test : Rows → Bool) (base : Rows) : Bool :=
  let choices := (nextMasks base).map fun column => (column,immediatePredecessors base column)
  let initial := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTopsSorted base.length choices k initial fun tail =>
    test (rowsFromLowerFast n (base ++ tail))

theorem coveredPrefixAll_sound {n m t k : Nat} {test : Rows → Bool} {base tail : Rows}
    (size : m+t+k = n)
    (baseListed : base ∈ prefixes m t)
    (tailListed : tail ∈ listsNondecreasing (nextMasks base) k)
    (order : StrictOrder n (rowsFromLower n (base ++ tail)))
    (maximaCount : maxCount n (rowsFromLower n (base ++ tail)) = k)
    (noBeat : NoBeat (CategoryOrder order))
    (checked : coveredPrefixAll n k test base = true) :
    test (rowsFromLower n (base ++ tail)) = true := by
  obtain ⟨baseLen,baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨tailLen,tailMem⟩ := nondecreasingFacts tailListed
  have lengthAll : (base ++ tail).length = n := by simp [baseLen,tailLen,size]
  have bounded : ∀ col ∈ base ++ tail, col < 2 ^ base.length := by
    intro col found
    rcases List.mem_append.mp found with lower | upper
    · exact baseBounds col lower
    · exact List.mem_range.mp (List.mem_filter.mp (tailMem col upper)).1
  have peakCount : maxCount n (rowsFromLower n (base ++ tail)) = n-base.length := by
    rw [maximaCount,baseLen]
    omega
  have enough := goodCoverage order lengthAll bounded peakCount noBeat
  let choices := (nextMasks base).map fun col => (col,immediatePredecessors base col)
  have sorted : choices.Pairwise fun x y => x.1 < y.1 :=
    (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)
  have listed : tail ∈ listsNondecreasing (choices.map Prod.fst) k := by
    simpa [choices,List.map_map,Function.comp_def] using tailListed
  have annotated : ∀ c ∈ choices, c.2 = immediatePredecessors base c.1 := by
    intro c member
    obtain ⟨column,_,rfl⟩ := List.mem_map.mp member
    rfl
  change allCoverTopsSorted base.length choices k _ _ = true at checked
  rw [allCoverTopsSorted_eq _ _ _ _ _ sorted,allCoverTopsLast_eq] at checked
  have valid := allCoverTops_sound base choices annotated k _ _ listed enough checked
  simpa only [rowsFromLowerFast_eq] using valid

/-- Every actual connected beat-free order of the given level sizes has an
order-isomorphic normalized row satisfying the checked predicate. -/
theorem exists_tested_noBeat_prefix_row {P : Type} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t k : Nat} (size : m+t+k = n) (nontrivial : 1 < Nat.card P) {x : P}
    (connected : ∀ y, (comparabilitySetoid P).r y x) (noBeat : NoBeat P)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = k)
    {test : Rows → Bool}
    (checked : (prefixes m t).all (coveredPrefixAll n k test) = true) :
    ∃ row, test row = true ∧ minimaDegreeSorted n m row = true ∧ row.length = n ∧
      ∃ order : StrictOrder n row, Nonempty (CategoryOrder order ≃o P) := by
  classical
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp nontrivial
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨row,listed,sorted,representation⟩ := covers_of_levels_sorted_minima noBeat noIsolated mins mids maxs
  obtain ⟨base,baseListed,trace⟩ := List.mem_flatMap.mp listed
  obtain ⟨tail,tailListed,rfl⟩ := List.mem_map.mp trace
  rw [size] at representation sorted
  obtain ⟨order,⟨iso⟩⟩ := representation
  have noBeatRow := (noBeat_orderIso_iff iso).mpr noBeat
  have fields := count_of_iso order iso maxs
  have trueRow := coveredPrefixAll_sound size baseListed tailListed order fields noBeatRow
    (List.all_eq_true.mp checked base baseListed)
  exact ⟨_,trueRow,sorted,(by simp [rowsFromLower]),order,⟨iso⟩⟩

#print axioms coveredPrefixAll_sound
#print axioms exists_tested_noBeat_prefix_row

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.Prefix
