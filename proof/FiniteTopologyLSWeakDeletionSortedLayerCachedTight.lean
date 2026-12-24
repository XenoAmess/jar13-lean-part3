module

public import FiniteTopologySharpRise435GeometryHelpers
public import FiniteTopologySharpRise435GeometryHelpers
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyLSWeakDeletionHighTargetCommonContractible
public import FiniteTopologyEnumerate
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask

@[expose] public section

/-! Cache a contraction for each common lower mask of a pair of maxima. -/
namespace FiniteTopology.SortedLayerCatalogue

open Set Topology ObstructionStructure






universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def contractsMask (n : Nat) (r : Rows) (mask : Nat) : Bool :=
  let live := (List.range n).filter mask.testBit
  greedyBeatContraction r live.length live

private theorem contractsMask_sound {n : Nat} {r : Rows} (order : StrictOrder n r) (mask : Nat)
    (h : contractsMask n r mask = true) :
    ContractibleSpace (WithLowerSet {i : CategoryOrder order // mask.testBit (show Fin n from i).val = true}) := by
  letI := order.toPartialOrder
  letI : LE (Fin n) := order.toPartialOrder.toLE
  let live := (List.range n).filter mask.testBit
  have bound : ∀ v ∈ live, v < n := fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1
  have completed := (greedyBeatContraction_iff order (fuel := live.length)
    (List.nodup_range.filter mask.testBit) bound (Nat.le_succ _)).mp h
  let domain : Set (CategoryOrder order) := {i | mask.testBit (show Fin n from i).val = true}
  have small := (activeContractible_full_filter_iff order mask.testBit (· ∈ domain) (fun _ => Iff.rfl)).mp completed
  exact (contractible_upperSet_iff_lowerSet domain).mp small

private theorem maskCover_of_common_pair {n : Nat} {initial upper : Rows}
    (len : (initial ++ upper).length = n)
    (bounds : ∀ j < (initial ++ upper).length, row (initial ++ upper) j < 2 ^ initial.length)
    (smallOrder : StrictOrder initial.length (transposeRows initial))
    (mainOrder : StrictOrder n (transposeRows (initial ++ upper)))
    {i j : Nat} (ij : i < j) (hj : j < upper.length)
    (checked : contractsMask initial.length (transposeRows initial) ((row upper i) &&& (row upper j)) = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder mainOrder))
      ((maxima (CategoryOrder mainOrder)).card - 1) := by
  let width := initial.length
  let full := initial ++ upper
  have fullSize : width + upper.length = n := by simpa only [width, List.length_append] using len
  let a : CategoryOrder mainOrder := ⟨width+i, by omega⟩
  let b : CategoryOrder mainOrder := ⟨width+j, by omega⟩
  have aVal : (show Fin n from a).val = width+i := rfl
  have bVal : (show Fin n from b).val = width+j := rfl
  have noncomp (x y : CategoryOrder mainOrder) (l : width ≤ (show Fin n from x).val) : ¬ x < y := by
    intro xy
    let X : Fin n := x
    let Y : Fin n := y
    change strict (transposeRows full) X.val Y.val = true at xy
    rw [strict_transpose (len.symm ▸ X.isLt)] at xy
    have bounded := (bounds Y.val (len.symm ▸ Y.isLt)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    have absent := Nat.testBit_lt_two_pow bounded
    change (row full Y.val).testBit X.val = true at xy
    rw [absent] at xy
    contradiction
  have maximal {x : CategoryOrder mainOrder} (l : width ≤ (show Fin n from x).val) : IsMax x := by
    intro y xy
    rcases le_iff_eq_or_lt.mp xy with eq | lt
    · exact eq.ge
    · exact (noncomp x y l lt).elim
  have ma := maximal (x := a) (show width ≤ width+i by omega)
  have mb := maximal (x := b) (show width ≤ width+j by omega)
  have ne : a ≠ b := fun equal => (by omega : width+i ≠ width+j) (congrArg Fin.val equal)
  have strict_of_common {v : CategoryOrder mainOrder} (va : v ≤ a) (vb : v ≤ b) : v < a ∧ v < b := by
    refine ⟨lt_of_le_of_ne va ?_, lt_of_le_of_ne vb ?_⟩
    · intro eq
      exact ne (le_antisymm (eq ▸ vb) (ma (eq ▸ vb)))
    · intro eq
      exact ne (le_antisymm (mb (eq ▸ va)) (eq ▸ va))
  have before {v : CategoryOrder mainOrder} (va : v < a) : (show Fin n from v).val < width :=
    Nat.lt_of_not_ge fun l => noncomp v a l va
  let translate (v : CategoryOrder smallOrder) : CategoryOrder mainOrder :=
    ⟨(show Fin width from v).val, by have hv := (show Fin width from v).isLt; omega⟩
  have transInjective : Function.Injective translate := by
    intro i j eq
    change (show Fin width from i) = (show Fin width from j)
    apply Fin.ext
    exact congrArg (fun x : CategoryOrder mainOrder => (show Fin n from x).val) eq
  have respects (v w : CategoryOrder smallOrder) : translate v ≤ translate w ↔ v ≤ w := by
    let V : Fin width := v
    let W : Fin width := w
    have sameStrict : strict (transposeRows full) V.val W.val = strict (transposeRows initial) V.val W.val := by
      rw [(show strict (transposeRows full) V.val W.val = strict full W.val V.val from
        strict_transpose (by rw [len]; omega) W.val), strict_transpose V.isLt]
      change (row full W.val).testBit V.val = (row initial W.val).testBit V.val
      rw [show row full W.val = row initial W.val from row_append_prefix (q := upper) W.isLt]
    rw [le_iff_eq_or_lt, le_iff_eq_or_lt, transInjective.eq_iff]
    change (v = w ∨ strict (transposeRows full) V.val W.val = true) ↔
      (v = w ∨ strict (transposeRows initial) V.val W.val = true)
    rw [sameStrict]
  let leftMask := row upper i
  let rightMask := row upper j
  let both := leftMask &&& rightMask
  have atTop (c : Nat) : row full (width+c) = row upper c := by
    simp only [full, width, row, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have pairBit (v : CategoryOrder mainOrder) : both.testBit (show Fin n from v).val = true ↔ v < a ∧ v < b := by
    let V : Fin n := v
    change (both.testBit V.val = true) ↔
      strict (transposeRows full) V.val (width+i) = true ∧ strict (transposeRows full) V.val (width+j) = true
    rw [strict_transpose (len.symm ▸ V.isLt), strict_transpose (len.symm ▸ V.isLt)]
    change both.testBit V.val = true ↔ (row full (width+i)).testBit V.val = true ∧
      (row full (width+j)).testBit V.val = true
    rw [atTop, atTop]
    simp only [both, leftMask, rightMask, Nat.testBit_and, Bool.and_eq_true]
  have corresponds (v : CategoryOrder smallOrder) : both.testBit (show Fin width from v).val = true ↔
      translate v ≤ a ∧ translate v ≤ b :=
    (pairBit (translate v)).trans ⟨fun lt => ⟨lt.1.le, lt.2.le⟩, fun h => strict_of_common h.1 h.2⟩
  let chartIso : {v : CategoryOrder smallOrder // both.testBit (show Fin width from v).val = true} ≃o
      {v : CategoryOrder mainOrder // v ≤ a ∧ v ≤ b} := {
    toFun := fun v => ⟨translate v.val, (corresponds v.val).mp v.property⟩
    invFun := fun v => ⟨⟨(show Fin n from v.val).val, before (strict_of_common v.property.1 v.property.2).1⟩,
      (pairBit v.val).mpr (strict_of_common v.property.1 v.property.2)⟩
    left_inv := by intro v; exact Subtype.ext (Fin.ext rfl)
    right_inv := by intro v; exact Subtype.ext (Fin.ext rfl)
    map_rel_iff' := by intro v w; exact respects v.val w.val
  }
  have reduced := contractsMask_sound smallOrder both checked
  letI := reduced
  have contract := (lowerSetHomeomorph chartIso).symm.contractibleSpace
  exact hasCategoricalOpenCover_one_fewer_than_maxima_of_pair ma mb ne
    (contractible_pair_union_of_contractible_common_lower contract)

def commonCache (initial : Rows) : Array Bool :=
  let width := initial.length
  let r := transposeRows initial
  replayArrayMap (fun mask => orderCheck width r && contractsMask width r mask) (replayRange (2^width))

def cachedPairCheck (n : Nat) (initial upper : Rows) (cache : Array Bool) : Bool :=
  let full := initial ++ upper
  let width := initial.length
  (decide (full.length = n) && full.all (fun row => row < 2^width)) &&
   (List.range upper.length).any fun i => (List.range upper.length).any fun j =>
     decide (i<j) && cache[(row upper i) &&& (row upper j)]?.getD false

private theorem cover_of_cachedPairCheck {n : Nat} {initial upper : Rows}
    (order : StrictOrder n (transposeRows (initial ++ upper)))
    (ok : cachedPairCheck n initial upper (commonCache initial) = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) := by
  obtain ⟨format, pairs⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size, widths⟩ := Bool.and_eq_true_iff.mp format
  obtain ⟨i, _, accepted⟩ := List.any_eq_true.mp pairs
  obtain ⟨j, jRange, pair⟩ := List.any_eq_true.mp accepted
  obtain ⟨inc, collapse⟩ := Bool.and_eq_true_iff.mp pair
  let index := (row upper i) &&& (row upper j)
  have checked : (commonCache initial)[index]?.getD false = true := collapse
  simp only [commonCache, replayArrayMap_eq, replayRange_eq, Array.getElem?_map, Array.getElem?_range] at checked
  split at checked
  · obtain ⟨small, contracted⟩ := Bool.and_eq_true_iff.mp checked
    apply maskCover_of_common_pair (decide_eq_true_eq.mp size) _ (orderCheck_sound small) order
      (decide_eq_true_eq.mp inc) (List.mem_range.mp jRange) contracted
    intro k hk
    have mem : row (initial ++ upper) k ∈ initial ++ upper := by
      simpa only [row, List.getElem?_eq_getElem hk, Option.getD_some] using List.getElem_mem hk
    exact decide_eq_true_eq.mp (List.all_eq_true.mp widths _ mem)
  · simp at checked

theorem cover_of_cachedPairCheck_from_eq {n : Nat} {initial upper below : Rows}
    (split : initial ++ upper = below) (order : StrictOrder n (transposeRows below))
    (ok : cachedPairCheck n initial upper (commonCache initial) = true) :
    HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) := by
  subst below
  exact cover_of_cachedPairCheck order ok

/-- Cached contractions and shared relabellings reduce the tight check to the few
remaining upper multisets. Every candidate skipped by the cache has a checked
contractible common lower set in the actual encoded order. -/
def sharedTightReplayRepresentatives (k m b : Nat) (representatives : Array Rows) : Bool :=
  let n := k+m+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && scanParts k m b (fun initial =>
    let cache := commonCache initial
    let prepared := prepare k m initial
    fun upper =>
      if cachedPairCheck n initial upper cache then true else
        let above := transposeRows (initial ++ upper)
        !(earlierNotMaximal (k+m) above && noPrincipalUpper n above) || matchPrepared n bank prepared upper above)

/-- The fast tight catalogue covers arbitrary orders with the tight category. -/
theorem covers_of_sharedTightReplayRepresentatives {k m b : Nat} {representatives : Array Rows}
    (checked : sharedTightReplayRepresentatives k m b representatives = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ representatives, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) := by
  obtain ⟨legal, done⟩ := Bool.and_eq_true_iff.mp checked
  rw [scanParts_eq] at done
  simp only [List.take_append_drop] at done
  let bank := buildBank k m representatives
  let check (below : Rows) :=
    cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
      matchPrepared (k+m+b) bank (prepare k m (below.take (k+m))) (below.drop (k+m)) (transposeRows below)
  have checkedFast : fastReplay k m b check = true := by
    apply scan_mono done
    intro below verify
    simp only [check]
    split at verify
    · rename_i cacheHit
      simp [cacheHit]
    · rename_i cacheMiss
      simpa only [Bool.eq_false_iff.mpr cacheMiss, Bool.false_or] using verify
  obtain ⟨below, accepted, encoded, ⟨label⟩⟩ :=
    accepted_of_replay (replay_of_fastReplay checkedFast) core mins mids maxs noIsolated
  rcases Bool.or_eq_true_iff.mp accepted with good | matched
  · have smaller := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k+m) below) encoded good
    have count := (card_maxima_of_iso label).trans maxs
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder encoded))
      ((maxima (CategoryOrder encoded)).card - 1) at smaller
    rw [count] at smaller
    exact (((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega)) smaller).elim
  · obtain ⟨r, present, order, ⟨equiv⟩⟩ := matchPrepared_sound legal encoded matched
    exact ⟨r, present, order, ⟨equiv.trans label⟩⟩

#print axioms covers_of_sharedTightReplayRepresentatives

end FiniteTopology.SortedLayerCatalogue
