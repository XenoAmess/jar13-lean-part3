module

public import FiniteTopologyR490MiddleOrderedFloor
public import FiniteTopologyR490ArchivedSortedCoverGate
public import FiniteTopologyR865DeepSixOriginalMaximaAboveBound
import all FiniteTopologyR490ArchivedCoverGate
import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace FiniteTopology.R865DeepSixThreshold

open Topology ObstructionStructure WeakDeletionLevelLayouts WeakDeletionMaskedBeat WeakTwoBlockDrop
open R490FloorChecks R490FloorChecks.CoverGate
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)
open private R490FloorChecks.CoverGate.prefixesFacts R490FloorChecks.CoverGate.nondecreasingFacts
  R490FloorChecks.CoverGate.goodCoverage R490FloorChecks.CoverGate.allCoverTops_sound
  from FiniteTopologyR490ArchivedCoverGate

set_option maxRecDepth 25000
set_option maxHeartbeats 0

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : DecidableEq (CategoryOrder ord) :=
  inferInstanceAs (DecidableEq (Fin n))

def maximaAboveCount (n : Nat) (r : Rows) (mark : Fin n) : Nat :=
  ((List.finRange n).filter fun q => R490FloorChecks.noSuccessor r q &&
    (mark.val == q.val || strict r mark.val q.val)).length

theorem maximaAboveCount_eq {n : Nat} {r : Rows} (ord : StrictOrder n r)
    (x : CategoryOrder ord) :
    maximaAboveCount n r x = (maximaAbove x).card := by
  classical
  let l := (List.finRange n).filter fun q => noSuccessor r q &&
    (x.val == q.val || strict r x.val q.val)
  have same : l.toFinset = maximaAbove x := by
    ext q
    refine Iff.trans ?_ (@FiniteTopology.mem_maximaAbove (CategoryOrder ord)
      (inferInstance : PartialOrder (CategoryOrder ord))
      (inferInstance : Fintype (CategoryOrder ord)) x q).symm
    have orderEncoded : (show CategoryOrder ord from x) ≤ (show CategoryOrder ord from q) ↔
        x.val = q.val ∨ strict r x.val q.val = true := by
      change ((show Fin n from x) = q ∨ strict r x.val q.val = true) ↔ _
      exact or_congr ⟨fun eq => congrArg Fin.val eq, Fin.ext⟩ Iff.rfl
    simp [l, noSuccessor_iff ord q, orderEncoded, beq_iff_eq]
  rw [← same]
  exact (List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)).symm

def markedFloorCheck (n q : Nat) (targets : List Rows) (rows : Rows) : Bool :=
  let up := upperMasks (n+1) rows
  let down := lowerMasks (n+1) rows
  let active := fullMask (n+1)
  (List.finRange (n+1)).all fun mark =>
    if maximaAboveCount (n+1) rows mark < 7 - q || maskedBeat up down active mark || !maskedWeak up down mark then true
    else branchFloorCheck n q (vertexDeletionRows rows mark) ||
      (let live := fastCoreAfterDeletion up down mark
       let compressed := compressedRows rows live
       branchFloorCheck live.length q compressed || targets.contains compressed)

def noBeatFloorCheck (n m k a q : Nat) (sources targets : List Rows) (r : Rows) : Bool :=
  coreRejected (n+1) m k a r || sources.contains r || markedFloorCheck n q targets r

def markedFloorCheckFast (n q : Nat) (targets : List Rows) (rows : Rows) : Bool :=
  let up := upperMasks (n+1) rows
  let down := lowerMasks (n+1) rows
  let active := fullMask (n+1)
  let peaks := (List.finRange (n+1)).filter (noSuccessor rows)
  (List.finRange (n+1)).all fun mark =>
    let above := (peaks.filter (fun q => mark.val == q.val || strict rows mark.val q.val)).length
    if above < 7-q || maskedBeat up down active mark || !maskedWeak up down mark then true
    else branchFloorCheckFast n q (vertexDeletionRows rows mark) ||
      (let live := fastCoreAfterDeletion up down mark
       let compressed := compressedRows rows live
       branchFloorCheckFast live.length q compressed || targets.contains compressed)

theorem markedFloorCheckFast_eq (n q : Nat) (targets : List Rows) (r : Rows) :
    markedFloorCheckFast n q targets r = markedFloorCheck n q targets r := by
  simp only [markedFloorCheckFast, markedFloorCheck, branchFloorCheckFast_eq,
    maximaAboveCount, List.filter_filter, Bool.and_comm]

def noBeatFloorCheckFast (n m k a q : Nat) (sources targets : List Rows) (r : Rows) : Bool :=
  (!minimaDegreeSorted (n+1) m r || maxCount (n+1) r != k) ||
  (let up := upperMasks (n+1) r
   let down := lowerMasks (n+1) r
   let full := fullMask (n+1)
   ((List.finRange (n+1)).any (maskedBeat up down full) || disconnectedRow (n+1) r)) ||
  (decide (k = a) && pairCheckFast (n+1) r) ||
  sources.contains r || markedFloorCheckFast n q targets r

theorem noBeatFloorCheckFast_eq (n m k a q : Nat) (sources targets : List Rows) (r : Rows) :
    noBeatFloorCheckFast n m k a q sources targets r =
      noBeatFloorCheck n m k a q sources targets r := by
  simp only [noBeatFloorCheckFast, noBeatFloorCheck, coreRejected,
    pairCheckFast_eq, markedFloorCheckFast_eq]

def prefixCheckFloorWithCoverGate (n m k q : Nat) (sources targets : List Rows) (base : List Nat) : Bool :=
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  let state := (coverColumns base base).foldl CoverState.add initialCoverState
  allCoverTopsSorted base.length caps k state fun tops =>
    noBeatFloorCheckFast n m k 6 q sources targets (rowsFromLowerFast (n+1) (base ++ tops))

theorem floor_of_marked_check {n q b : Nat} {r : Rows} {targets : List Rows}
    (ord : StrictOrder (n+1) r) (checked : markedFloorCheck n q targets r = true)
    (bank : TargetFloorBank q targets) (x : CategoryOrder ord) (point : IsWeakPoint x)
    (before : HasOrdinaryCategory (WithLowerSet (CategoryOrder ord)) 6)
    (notBeat : ¬ (UpBeat x ∨ DownBeat x))
    (cover : HasCategoricalOpenCover (WithLowerSet {y : CategoryOrder ord // y ≠ x}) b) : q ≤ b := by
  let label : Fin (n+1) := x
  by_cases small : maximaAboveCount (n+1) r label < 7-q
  · rw [maximaAboveCount_eq ord] at small
    have bound := ordinary_le_add_maximaAbove_of_deletion x before cover
    omega
  have mark := List.all_eq_true.mp checked label (List.mem_finRange label)
  have yes : maskedWeak (upperMasks (n+1) r) (lowerMasks (n+1) r) label = true :=
    (maskedWeak_iff ord label).mpr
      ((greedyWeakCheck_iff ord List.nodup_range (fun _ => List.mem_range.mp) x.val).mpr
        ((weakWithin_iff_isWeakPoint ord label).mpr point))
  have no : maskedBeat (upperMasks (n+1) r) (lowerMasks (n+1) r) (fullMask (n+1)) label = false := by
    rw [maskedBeat_eq,activePoints_fullMask]
    exact Bool.eq_false_iff.mpr (fun beat => notBeat ((beatWithin_full_iff ord x).mp beat))
  simp only [small,decide_false,yes,no,Bool.not_true,Bool.false_or,Bool.false_eq_true,if_false,
    Bool.or_eq_true,List.contains_iff_mem] at mark
  rcases mark with direct | core | known
  · let target := vertexDeletionRows_strictOrder ord label
    let iso : CategoryOrder target ≃o {y : CategoryOrder ord // y ≠ x} :=
      deleteMarkOrderIso ord target label (by
        intro i j
        simp only [labelLE, vertexDeletionRows_strict, Fin.succAbove_right_injective.eq_iff])
    exact branchFloorCheck_sound target direct (cover.of_homeomorph (lowerSetHomeomorph iso))
  · rw [fastCoreAfterDeletion_eq] at core
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact branchFloorCheck_sound model core (cover_of_compressed_survivor ord x cover)
  · rw [fastCoreAfterDeletion_eq] at known
    let live := rowCoreAfterDeletion (n+1) r x.val
    let model := compressedOrder ord (live := live) (fun _ h => rowCoreAfterDeletion_bounded h)
    exact bank model (by simp [compressedRows]) known (cover_of_compressed_survivor ord x cover)

theorem prefixThreshold_sound
    {n m t k q : Nat} {sources targets : List Rows} {base top : List Nat}
    (size : m+t+k = n+1)
    (baseListed : base ∈ prefixes m t)
    (topListed : top ∈ listsNondecreasing (nextMasks base) k)
    (ord : StrictOrder (n+1) (rowsFromLower (n+1) (base ++ top)))
    (maximaCount : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = k)
    (noBeat : NoBeat (CategoryOrder ord))
    (checked : prefixCheckFloorWithCoverGate n m k q sources targets base = true) :
    noBeatFloorCheck n m k 6 q sources targets (rowsFromLower (n+1) (base ++ top)) = true := by
  obtain ⟨baseLen, baseBounds⟩ := prefixesFacts baseListed
  obtain ⟨topLen, topMem⟩ := nondecreasingFacts topListed
  have lengthAll : (base ++ top).length = n+1 := by simp [baseLen, topLen, size]
  have bounded : ∀ col ∈ base ++ top, col < 2 ^ base.length := by
    intro col found
    rcases List.mem_append.mp found with lower | upper
    · exact baseBounds col lower
    · exact List.mem_range.mp (List.mem_filter.mp (topMem col upper)).1
  have maxCount' : maxCount (n+1) (rowsFromLower (n+1) (base ++ top)) = (n+1)-base.length := by
    rw [maximaCount, baseLen]
    omega
  have enough := goodCoverage ord lengthAll bounded maxCount' noBeat
  let caps := (nextMasks base).map fun col => (col, immediatePredecessors base col)
  have capsListed : top ∈ listsNondecreasing (caps.map Prod.fst) k := by
    simpa [caps, List.map_map, Function.comp_def] using topListed
  have annotation : ∀ c ∈ caps, c.2 = immediatePredecessors base c.1 := by
    intro c listed
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp listed
    rfl
  unfold prefixCheckFloorWithCoverGate at checked
  have ascending : caps.Pairwise (fun x y => x.1 < y.1) :=
    (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)
  rw [allCoverTopsSorted_eq _ _ _ _ _ ascending, allCoverTopsLast_eq] at checked
  have checkedFast := allCoverTops_sound base caps annotation k _ _ capsListed enough checked
  simpa only [noBeatFloorCheckFast_eq, rowsFromLowerFast_eq] using checkedFast

theorem floor_of_ordered_threshold_prefixes {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    {n m t k q b : Nat} (atLeastTwo : 1 < Nat.card P) (size : m+t+k = n+1)
    {sources targets : List Rows}
    (checked : ∀ base ∈ prefixes m t,
      MiddleSupportsSorted m base → prefixCheckFloorWithCoverGate n m k q sources targets base = true)
    (smallSources : FixedSmallCoverBank 5 sources) (targetFloor : TargetFloorBank q targets)
    (x : P) (point : IsWeakPoint x) (core : NoBeat P)
    (connected : ∀ y, (comparabilitySetoid P).r y x)
    (mins : (minima P).card = m) (mids : (middle P).card = t) (maxs : (maxima P).card = k)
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
  have valid := prefixThreshold_sound size baseListed topListed ord maxCountNew free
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

#print axioms maximaAboveCount_eq
#print axioms floor_of_marked_check
#print axioms prefixThreshold_sound
#print axioms floor_of_ordered_threshold_prefixes

end FiniteTopology.R865DeepSixThreshold
