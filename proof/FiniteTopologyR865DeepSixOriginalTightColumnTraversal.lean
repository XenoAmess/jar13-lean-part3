module

public import FiniteTopologyR865DeepSixOriginalThresholdGeometry
public import FiniteTopologyR865DeepSixOriginalTightColumnOverlap
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure WeakDeletionLevelLayouts
open R490FloorChecks R490FloorChecks.CoverGate
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)
open private R490FloorChecks.CoverGate.prefixesFacts R490FloorChecks.CoverGate.nondecreasingFacts
  R490FloorChecks.CoverGate.goodCoverage R490FloorChecks.CoverGate.needed_before_last
  from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 1000000

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

private theorem generated_columns_ordered {k : Nat} {choices top : List Nat}
    (listed : top ∈ listsNondecreasing choices k) :
    top.Pairwise (· ≤ ·) := by
  induction k generalizing top choices with
  | zero =>
    have nil : top = [] := by simpa [listsNondecreasing] using listed
    subst top
    exact List.Pairwise.nil
  | succ k ih =>
    obtain ⟨first, _, restMapped⟩ := List.mem_flatMap.mp listed
    obtain ⟨rest, restListed, rfl⟩ := List.mem_map.mp restMapped
    refine List.pairwise_cons.mpr ⟨?_, ih restListed⟩
    intro c mem
    exact of_decide_eq_true (List.mem_filter.mp ((nondecreasingFacts restListed).2 c mem)).2

def compatibleColumns (cache : Nat) (left right : Nat) : Bool :=
  !(cache.testBit (left &&& right))

/-- Enumerate nondecreasing maximal columns only when every retained pair has
noncontractible common lower set. The initial cache depends only on the lower columns. -/
def allTightTops (head cache : Nat) (choices : List (Nat × Nat)) :
    Nat → CoverState → (List Nat → Bool) → Bool
  | 0, state, test => !allCovered head state.twice || test []
  | k+1, state, test =>
      if k == 0 && !allCovered head (state.once ||| state.twice) then true
      else choices.all fun first =>
        let successors := choices.filter fun y => decide (first.1 ≤ y.1)
        let compatible := successors.filter fun y => compatibleColumns cache first.1 y.1
        allTightTops head cache compatible k (state.add first.2)
          (fun rest => test (first.1 :: rest))

theorem allTightTops_sound (base : List Nat) (cache : Nat) (choices : List (Nat × Nat))
    (annotated : ∀ c ∈ choices, c.2 = immediatePredecessors base c.1)
    (state : CoverState) (test : List Nat → Bool) {top : List Nat}
    (contained : ∀ c ∈ top, c ∈ choices.map Prod.fst)
    (ordered : top.Pairwise (· ≤ ·))
    (pairs : top.Pairwise (fun l r => compatibleColumns cache l r = true))
    (enough : allCovered base.length
      ((top.map (immediatePredecessors base)).foldl CoverState.add state).twice = true)
    (evaluated : allTightTops base.length cache choices top.length state test = true) :
    test top = true := by
  induction top generalizing choices test state with
  | nil =>
    have pos : allCovered base.length state.twice = true := enough
    simpa [allTightTops, pos] using evaluated
  | cons first rest ih =>
    obtain ⟨item, itemListed, label⟩ := List.mem_map.mp (contained first (by simp))
    subst first
    let nextState := state.add item.2
    have pos : allCovered base.length
        ((rest.map (immediatePredecessors base)).foldl CoverState.add nextState).twice = true := by
      simpa only [List.map_cons, List.foldl_cons, nextState, annotated item itemListed] using enough
    have gate : (rest.length == 0 && !allCovered base.length (state.once ||| state.twice)) = false := by
      apply Bool.eq_false_iff.mpr
      intro excluded
      obtain ⟨kZero, prior⟩ := Bool.and_eq_true_iff.mp excluded
      have nil : rest = [] := List.length_eq_zero_iff.mp (beq_iff_eq.mp kZero)
      have yes : allCovered base.length nextState.twice = true := by simpa [nil] using pos
      have covered := needed_before_last yes
      simp [covered] at prior
    simp only [List.length_cons, allTightTops, gate, Bool.false_eq_true, ite_false] at evaluated
    let successors := choices.filter fun y => decide (item.1 ≤ y.1)
    let more := successors.filter fun y => compatibleColumns cache item.1 y.1
    have ann' : ∀ c ∈ more, c.2 = immediatePredecessors base c.1 := by
      intro c found
      exact annotated c (List.mem_filter.mp (List.mem_filter.mp found).1).1
    obtain ⟨firstOrdered, restOrdered⟩ := List.pairwise_cons.mp ordered
    obtain ⟨firstCompatible, restPairs⟩ := List.pairwise_cons.mp pairs
    have remains (c : Nat) (mem : c ∈ rest) : c ∈ more.map Prod.fst := by
      obtain ⟨other, listed, rfl⟩ := List.mem_map.mp (contained c (List.mem_cons_of_mem _ mem))
      exact List.mem_map.mpr ⟨other, List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨listed, decide_eq_true (firstOrdered _ mem)⟩,
          firstCompatible _ mem⟩, rfl⟩
    exact ih more ann' nextState (fun rest => test (item.1 :: rest)) remains restOrdered restPairs pos
      (List.all_eq_true.mp evaluated item itemListed)

def prefixCheckFloorWithTightColumns (n m q : Nat)
    (sources targets : List Rows) (base : List Nat) : Bool :=
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allTightTops base.length (contractibleColumnMask base) caps 6 state fun tops =>
    noBeatFloorCheckFast n m 6 6 q sources targets (rowsFromLowerFast (n+1) (base ++ tops))

theorem prefixTightThreshold_sound
    {n m t q : Nat} {sources targets : List Rows} {base top : List Nat}
    (size : m+t+6 = n+1)
    (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) 6)
    (ord : StrictOrder (n+1) (rowsFromLower (n+1) (base ++ top)))
    (maximaCount : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = 6)
    (noBeat : NoBeat (CategoryOrder ord))
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (checked : prefixCheckFloorWithTightColumns n m q sources targets base = true) :
    noBeatFloorCheck n m 6 6 q sources targets (rowsFromLower (n+1) (base ++ top)) = true := by
  obtain ⟨baseLen, baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨topLen, topMem⟩ := nondecreasingFacts topListed
  have lengthAll : (base ++ top).length = n+1 := by simp [baseLen, topLen, size]
  have topBound (col : Nat) (mem : col ∈ top) : col < 2 ^ base.length :=
    List.mem_range.mp (List.mem_filter.mp (topMem col mem)).1
  have bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length := by
    intro col found
    rcases List.mem_append.mp found with lower | upper
    · exact baseBounds col lower
    · exact topBound col upper
  have maxCount' : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = (n+1)-base.length := by
    rw [maximaCount, baseLen]
    omega
  have enough := goodCoverage ord lengthAll bounded maxCount' noBeat
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  have capsListed : top ∈ listsNondecreasing (caps.map Prod.fst) 6 := by
    simpa [caps, List.map_map, Function.comp_def] using topListed
  have annotation : ∀ c ∈ caps, c.2 = immediatePredecessors base c.1 := by
    intro c listed
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp listed
    rfl
  have peaks : (maxima (CategoryOrder ord)).card = 6 :=
    (maxCount_eq ord).symm.trans maximaCount
  have allowed := pairwise_with_noncontractible_column_overlap_of_six
    lengthAll bounded ord peaks before
  have compatible : top.Pairwise (fun l r =>
      compatibleColumns (contractibleColumnMask base) l r = true) := by
    rw [List.pairwise_iff_getElem] at allowed ⊢
    intro i j hi hj lt
    have rightBound := topBound _ (List.getElem_mem hj)
    have lhsBound : top[i] &&& top[j] < 2 ^ base.length :=
      Nat.and_le_right.trans_lt rightBound
    simp only [compatibleColumns, contractibleColumnMask_testBit lhsBound,
      allowed i j hi hj lt, Bool.not_false]
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  let test := fun cols =>
    noBeatFloorCheckFast n m 6 6 q sources targets (rowsFromLowerFast (n+1) (base ++ cols))
  have evaluated : allTightTops base.length (contractibleColumnMask base) caps top.length state test = true := by
    rw [topLen]
    exact checked
  have checkedFast := allTightTops_sound base (contractibleColumnMask base) caps annotation state test
    (nondecreasingFacts capsListed).2 (generated_columns_ordered topListed) compatible enough evaluated
  simpa only [test, noBeatFloorCheckFast_eq, rowsFromLowerFast_eq] using checkedFast

theorem floor_of_ordered_tight_threshold_prefixes {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t q b : Nat} (atLeastTwo : 1 < Nat.card P) (size : m+t+6 = n+1)
    {sources targets : List Rows}
    (checked : ∀ base ∈ prefixes m t,
      MiddleSupportsSorted m base → prefixCheckFloorWithTightColumns n m q sources targets base = true)
    (smallSources : FixedSmallCoverBank 5 sources) (targetFloor : TargetFloorBank q targets)
    (x : P) (point : IsWeakPoint x) (core : NoBeat P)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = 6)
    (before : HasOrdinaryCategory (WithLowerSet P) 6)
    (after : HasCategoricalOpenCover (WithLowerSet {y : P // y ≠ x}) b) : q ≤ b := by
  classical
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp atLeastTwo
  have noIsolated := not_isolated_of_connected x connected
  obtain ⟨base, baseListed, supportsOrdered, top, topListed, sorted, modeled⟩ :=
    covers_of_levels_ordered_middle_support core noIsolated mins mids maxs
  rw [size] at modeled sorted
  obtain ⟨ord, ⟨e⟩⟩ := modeled
  have conn (i : CategoryOrder ord) : (comparabilitySetoid (CategoryOrder ord)).r i (e.symm x) := by
    let rel (x y : P) := x ≤ y ∨ y ≤ x
    have route : Relation.ReflTransGen rel (e i) x := connected (e i)
    have lifted : (comparabilitySetoid (CategoryOrder ord)).r (e.symm (e i)) (e.symm x) :=
      Relation.ReflTransGen.lift e.symm
        (fun _ _ h => h.imp (fun le => e.symm.monotone le) (fun le => e.symm.monotone le))
        (e i) x route
    simpa only [OrderIso.symm_apply_apply] using lifted
  have old := before.of_homeomorph (lowerSetHomeomorph e)
  have free := (noBeat_orderIso_iff e).mpr core
  have maxCountNew := count_of_iso ord e maxs
  have gate := coreValid ord (by decide : 0 < 6) sorted maxCountNew free _ conn old
  have valid := prefixTightThreshold_sound size baseListed topListed ord maxCountNew free old
    (checked base baseListed supportsOrdered)
  simp only [noBeatFloorCheck, gate, Bool.false_or, Bool.or_eq_true] at valid
  rcases valid with listed | good
  · have member := List.contains_iff_mem.mp listed
    exact (old.2 5 (by decide) (smallSources ord (by simp [rowsFromLower]) member)).elim
  let mark := e.symm x
  have hx : e mark = x := e.apply_symm_apply x
  have weakLocal := (isWeakPoint_orderIso_iff e mark).mpr (hx.symm ▸ point)
  have notBeat : ¬ (UpBeat mark ∨ DownBeat mark) := fun h => h.elim (free mark).1 (free mark).2
  let targetIso : {y : CategoryOrder ord // y ≠ mark} ≃o {y : P // y ≠ x} :=
    ⟨e.toEquiv.subtypeEquiv (fun y => not_congr (by
      change (y = mark) ↔ (e y = x)
      rw [← hx, e.injective.eq_iff])), e.map_rel_iff'⟩
  exact floor_of_marked_check ord good targetFloor mark weakLocal old notBeat
    (after.of_homeomorph (lowerSetHomeomorph targetIso))

#print axioms allTightTops_sound
#print axioms prefixTightThreshold_sound
#print axioms floor_of_ordered_tight_threshold_prefixes

end FiniteTopology.R865DeepSixThreshold
