module

public import FiniteTopologyTwelveSixFourPairTemplateCut
public import FiniteTopologyTwelveSixFourPendingProfile
import all FiniteTopologyTwelveSixFourCoveredPrefix
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 50000

namespace FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat
open R490FloorChecks R490FloorChecks.CoverGate Prefix TwelveOrdinarySixFourResidualCoverage
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)
open private prefixesFacts nondecreasingFacts allCoverTops_sound goodCoverage
  from FiniteTopologyR490ArchivedCoverGate
open private not_isolated_of_connected from FiniteTopologyTwelveSixFourCoveredPrefix

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : DecidableEq (CategoryOrder order) :=
  inferInstanceAs (DecidableEq (Fin n))

theorem sixTipChecks_of_enumerated {m t : Nat} (width : m + t = 6)
    {base top : Rows} (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) 6)
    (order : StrictOrder 12 (rowsFromLower 12 (base ++ top)))
    (maximaCount : maxCount 12 (rowsFromLower 12 (base ++ top)) = 6)
    (noBeat : NoBeat (CategoryOrder order)) {test : List Nat → Bool}
    (checked : allCoverTopsSorted base.length
      ((nextMasks base).map fun column => (column, immediatePredecessors base column)) 6
      ((coverColumns base base).foldl CoverState.add initialCoverState) test = true) :
    test top = true := by
  obtain ⟨baseLen, baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨topLen, topMem⟩ := nondecreasingFacts topListed
  have lengthAll : (base ++ top).length = 12 := by simp [baseLen, topLen, width]
  have bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length := by
    intro col found
    rcases List.mem_append.mp found with low | high
    · exact baseBounds col low
    · exact List.mem_range.mp (List.mem_filter.mp (topMem col high)).1
  have peakCount : maxCount 12 (rowsFromLower 12 (base ++ top)) = 12-base.length := by
    rw [maximaCount, baseLen, width]
  have enough := goodCoverage order lengthAll bounded peakCount noBeat
  let choices := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  have sorted : choices.Pairwise fun x y => x.1 < y.1 :=
    (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)
  have listed : top ∈ listsNondecreasing (choices.map Prod.fst) 6 := by
    simpa [choices, List.map_map, Function.comp_def] using topListed
  have annotated : ∀ c ∈ choices, c.2 = immediatePredecessors base c.1 := by
    intro c member
    obtain ⟨column,_,rfl⟩ := List.mem_map.mp member
    rfl
  rw [allCoverTopsSorted_eq _ _ _ _ _ sorted, allCoverTopsLast_eq] at checked
  exact allCoverTops_sound base choices annotated 6 _ _ listed enough checked

theorem sixTipTailCheck_of_enumerated {m t : Nat} (width : m + t = 6)
    {base top : Rows} (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) 6)
    (order : StrictOrder 12 (rowsFromLower 12 (base ++ top)))
    (maximaCount : maxCount 12 (rowsFromLower 12 (base ++ top)) = 6)
    (noBeat : NoBeat (CategoryOrder order)) {buckets : Array (List SourceAddress)}
    (checked : sixTipCoveredPrefix m buckets base = true) :
    sixTipTailCheck m buckets base top = true := by
  apply sixTipChecks_of_enumerated width baseListed topListed order maximaCount noBeat
  simpa only [sixTipCoveredPrefix_eq] using checked

theorem sixTipMaskBounds {m t : Nat} {base top : Rows} (width : m + t = 6)
    (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) 6) :
    base.length = 6 ∧ top.length = 6 ∧ ∀ val ∈ base ++ top, val < 64 := by
  obtain ⟨baseLen, baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨topLen, topMem⟩ := nondecreasingFacts topListed
  rw [width] at baseLen
  refine ⟨baseLen, topLen, ?_⟩
  intro val found
  have useful : val < 2^base.length := by
    rcases List.mem_append.mp found with low | high
    · exact baseBounds val low
    · exact List.mem_range.mp (List.mem_filter.mp (topMem val high)).1
  have numeric : (2:Nat)^6 = 64 := by decide
  simpa only [baseLen, numeric] using useful

theorem excludes_sixTip_of_normalized_checks {M : MarkedOrder.{0}} [Fintype M.Point] [DecidableEq M.Point]
    {m t j : Nat} (width : m+t = 6) (size : Nat.card M.Point = 12)
    (actual : HasAtlasProfile M 6 2 4 j) (core : NoBeat M.Point)
    (mins : (minima M.Point).card = m) (mids : (middle M.Point).card = t)
    (peaks : (maxima M.Point).card = 6)
    {buckets : Array (List SourceAddress)} {pending targets : List Rows}
    (check : ∀ {base top : Rows}, base ∈ prefixes m t →
      top ∈ listsNondecreasing (nextMasks base) 6 →
      ∀ order : StrictOrder 12 (rowsFromLower 12 (base ++ top)),
        maxCount 12 (rowsFromLower 12 (base ++ top)) = 6 →
        NoBeat (CategoryOrder order) →
        ¬ HasCategoricalOpenCover (WithLowerSet (CategoryOrder order)) 5 →
        archivedRowCheck m 6 buckets (rowsFromLower 12 (base ++ top)) = true)
    (archive : buckets.toList.flatten.all (SourceAddress.check pending) = true)
    (routes : pending.all (pendingCheck targets) = true) (lower : Floor.Denied targets) :
    False := by
  classical
  have original := actual
  obtain ⟨_, _, connected, ends⟩ := actual
  obtain ⟨weakPoint, before, after⟩ := ends.holds
  have paths := (orderComponentCount_eq_one_iff_connected M.mark).mp connected
  let : Nontrivial M.Point := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have noIsolated := not_isolated_of_connected M.mark paths
  obtain ⟨row, listed, sorted, representation⟩ := covers_of_levels_sorted_minima core noIsolated mins mids peaks
  obtain ⟨base, baseListed, trace⟩ := List.mem_flatMap.mp listed
  obtain ⟨top, topListed, rfl⟩ := List.mem_map.mp trace
  rw [width] at representation sorted
  obtain ⟨order,⟨labels⟩⟩ := representation
  let mark := labels.symm M.mark
  have pin : labels mark = M.mark := labels.apply_symm_apply M.mark
  have old := before.of_orderIso labels
  have modelClean := (noBeat_orderIso_iff labels).mpr core
  have rowCount := count_of_iso order labels peaks
  have translated : (maxima (CategoryOrder order)).card = 6 :=
    (maxCount_eq order).symm.trans rowCount
  have tested := check baseListed topListed order rowCount modelClean (old.1.2 5 (by decide))
  have length : (rowsFromLower 12 (base ++ top)).length = 12 := by simp [rowsFromLower]
  let row := rowsFromLower 12 (base ++ top)
  change archivedRowCheck m 6 buckets row = true at tested
  have reaches (z : CategoryOrder order) : (comparabilitySetoid (CategoryOrder order)).r z mark := by
    have preserve (a b : M.Point) :
        (a ≤ b ∨ b ≤ a) → labels.symm a ≤ labels.symm b ∨ labels.symm b ≤ labels.symm a :=
      fun edge => edge.imp (fun h => labels.symm.monotone h) (fun h => labels.symm.monotone h)
    have walk : (comparabilitySetoid (CategoryOrder order)).r (labels.symm (labels z)) mark :=
      Relation.ReflTransGen.lift labels.symm preserve (labels z) M.mark (paths (labels z))
    simpa only [labels.symm_apply_apply] using walk
  have sourceRejected :=
    sourceFails_false_noBeat order length sorted mark reaches modelClean translated old
  have localWeak := (isWeakPoint_orderIso_iff labels mark).mpr (pin.symm ▸ weakPoint)
  have markPass := maskedWeak_of_weak order mark localWeak
  simp only [archivedRowCheck, Bool.or_eq_true] at tested
  rcases tested with (rejected | listed) | noWeak
  · change coreRejected 12 m 6 6 (rowsFromLower 12 (base ++ top)) = true at rejected
    simp [sourceFails, rejected] at sourceRejected
  · rcases source_of_address archive listed with excluded | small | candidate
    · exact TwelveOrdinarySixResidualSourceExclusions.excludes_deep_six order length
        (by decide) excluded old
    · exact old.1.2 5 (by decide) (noBeatSourceBank order length small)
    · exact no_actual_profile_of_pending_address original order labels candidate routes lower
  · let coordinate : Fin 12 := mark
    have misses := List.all_eq_true.mp noWeak coordinate (List.mem_finRange coordinate)
    change !(maskedWeak (upperMasks 12 row) (lowerMasks 12 row) coordinate) = true at misses
    change maskedWeak (upperMasks 12 row) (lowerMasks 12 row) coordinate = true at markPass
    rw [markPass] at misses
    contradiction

theorem excludes_sixTip_archived_noBeat {M : MarkedOrder.{0}} [Fintype M.Point] [DecidableEq M.Point]
    {m t j : Nat} (width : m+t = 6) (size : Nat.card M.Point = 12)
    (actual : HasAtlasProfile M 6 2 4 j) (core : NoBeat M.Point)
    (mins : (minima M.Point).card = m) (mids : (middle M.Point).card = t)
    (peaks : (maxima M.Point).card = 6)
    {buckets : Array (List SourceAddress)} {pending targets : List Rows}
    (checked : (prefixes m t).all (sixTipCoveredPrefix m buckets) = true)
    (archive : buckets.toList.flatten.all (SourceAddress.check pending) = true)
    (routes : pending.all (pendingCheck targets) = true) (lower : Floor.Denied targets) :
    False := by
  refine excludes_sixTip_of_normalized_checks width size actual core mins mids peaks ?_ archive routes lower
  intro base top baseListed topListed order rowCount modelClean noFive
  have isChecked := sixTipTailCheck_of_enumerated width baseListed topListed order rowCount modelClean
    (List.all_eq_true.mp checked base baseListed)
  rcases Bool.or_eq_true_iff.mp isChecked with rejects | correct
  · obtain ⟨baseLen, topLen, bounded⟩ := sixTipMaskBounds width baseListed topListed
    obtain ⟨i, j, lt, hasPlace, cache⟩ := findsPairTemplate_indices rejects
    let a : Fin 6 := ⟨i, by omega⟩
    let b : Fin 6 := ⟨j, by omega⟩
    have separate : a ≠ b := fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)
    have translated : (maxima (CategoryOrder order)).card = 6 :=
      (maxCount_eq order).symm.trans rowCount
    exact (noFive (ordinary_five_of_template baseLen bounded order translated separate cache)).elim
  · simpa only [archivedRowCheckFast_eq, rowsFromLowerFast_eq] using correct

#print axioms sixTipChecks_of_enumerated
#print axioms sixTipMaskBounds
#print axioms excludes_sixTip_of_normalized_checks
#print axioms sixTipTailCheck_of_enumerated
#print axioms excludes_sixTip_archived_noBeat

end FiniteTopology.MarkedOrder.TwelveOrdinarySixFour.NoBeatResidual
