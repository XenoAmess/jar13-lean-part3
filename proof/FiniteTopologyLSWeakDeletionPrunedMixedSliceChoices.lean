module

public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyLSWeakDeletionSortedLayerDoubleSupport
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask
public import FiniteTopologyLSWeakDeletionSortedLayerMixedReplay
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionSortedLayerTight

@[expose] public section

/-! Different geometric slices may replay against different checked tables. -/
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure




open private cover_of_pairMergeCheck from FiniteTopologyLSWeakDeletionSortedLayerTight







universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

private theorem scan_of_fixed_prunedMixedSupportSlice {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows} {i : Fin chunks}
    (checked : prunedMixedSupportReplaySlice k m b direct representatives i = true) :
    scanParts k m b (fun initial upper =>
      if mixedSliceFor initial = i then
        cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
          prunedMixedLeaf (k+m) (k+m+b) direct (buildBank k m representatives) (prepare k m initial) initial upper
      else true) = true := by
  rw [scanParts, allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial base
  have replay := (Bool.and_eq_true_iff.mp checked).2
  rw [allWithoutDownBeat_eq] at replay
  have part := List.all_eq_true.mp replay initial base
  by_cases location : mixedSliceFor initial = i
  · simp only [if_pos location] at part ⊢
    by_cases minRows : initialMinima k initial = true
    · simp only [minRows, Bool.not_true, Bool.false_or] at part ⊢
      rw [scanMasks_eq]
      apply List.all_eq_true.mpr
      intro upper choices
      by_cases merged : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
      · simp [merged]
      · have pairs := noPairCheck_pairwise (sharedShape_ok base choices) (Bool.eq_false_iff.mpr merged)
        have valid : (([] : Rows).reverse ++ upper).Pairwise _ := pairs
        simpa only [Bool.eq_false_iff.mpr merged, Bool.false_or, List.reverse_nil, List.nil_append]
          using accepted_of_scanCompatibleMasks part choices valid
    · simp [Bool.eq_false_iff.mpr minRows]
  · rw [scanMasks_eq]
    simp [location]

theorem row_of_fixed_prunedMixedSupportSlice {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows} {i : Fin chunks}
    (checked : prunedMixedSupportReplaySlice k m b direct representatives i = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) (maxs : (maxima C).card = b)
    {below : Rows} (size : below.length = k+m+b) (natural : LowerEncoding below)
    (principal : NoPrincipalLower below)
    (width : ∀ j < below.length, row below j < 2^(k+m))
    (minRows : ∀ j < below.length, row below j = 0 ↔ j < k)
    (sorted : ∀ a t : Nat, k+m ≤ a → a ≤ t → t < below.length → row below a ≤ row below t)
    (correctSlice : mixedSliceFor (below.take (k+m)) = i)
    (supported : twiceCovered (k+m) ((below.drop (k+m)).foldl addCoverage (0,0)) = true)
    (prime : noPrincipalUpper (k+m+b) (transposeRows below) = true)
    (order : StrictOrder (k+m+b) (transposeRows below)) (label : CategoryOrder order ≃o C) :
    ∃ r, ∃ candidate : StrictOrder (k+m+b) r, Nonempty (CategoryOrder candidate ≃o C) ∧
      (direct r = true ∨ r ∈ representatives) := by
  have legal := (Bool.and_eq_true_iff.mp checked).1
  have replayed := scan_of_fixed_prunedMixedSupportSlice checked
  rw [scanParts_eq] at replayed
  simp only [prunedMixedLeaf, List.take_append_drop] at replayed
  have result := accepts replayed below size natural principal width minRows sorted
  have accepted :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        (matchPrepared (k+m+b) (buildBank k m representatives) (prepare k m (below.take (k+m)))
          (below.drop (k+m)) (transposeRows below) ||
            (direct (transposeRows below) || pairMergeCheck (k+m+b) (transposeRows below)))) = true := by
    simpa only [correctSlice, if_true, supported, prime, Bool.not_true, Bool.false_or] using result
  rcases Bool.or_eq_true_iff.mp accepted with cached | other
  · have cover := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k+m) below) order cached
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at cover
    rw [(card_maxima_of_iso label).trans maxs] at cover
    exact ((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega) cover).elim
  · rcases Bool.or_eq_true_iff.mp other with matched | left
    · obtain ⟨r, present, candidate, ⟨same⟩⟩ := matchPrepared_sound legal order matched
      exact ⟨r, candidate, ⟨same.trans label⟩, Or.inr present⟩
    · rcases Bool.or_eq_true_iff.mp left with directDone | merged
      · exact ⟨_, order, ⟨label⟩, Or.inl directDone⟩
      · have cover := cover_of_pairMergeCheck order merged
        change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
          ((maxima (CategoryOrder order)).card - 1) at cover
        rw [(card_maxima_of_iso label).trans maxs] at cover
        exact ((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega) cover).elim

/-- Each slice can use either roster and direct predicate. Its selected replay
produces an isomorphic accepted row from one of the two presentations. -/
theorem covers_of_prunedMixedSupportSliceChoices {k m b chunks : Nat} [NeZero chunks]
    {directA directB : Rows → Bool} {rosterA rosterB : Array Rows}
    (checked : ∀ i : Fin chunks,
      prunedMixedSupportReplaySlice k m b directA rosterA i = true ∨
      prunedMixedSupportReplaySlice k m b directB rosterB i = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) ∧
      ((directA r = true ∨ r ∈ rosterA) ∨ (directB r = true ∨ r ∈ rosterB)) := by
  obtain ⟨below, size, natural, principal, width, minRows, sorted, beat, order, label, _, tops⟩ :=
    exists_sorted_threeLayerEncoding core mins mids maxs noIsolated
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  let i : Fin chunks := mixedSliceFor (below.take (k+m))
  have localResult (direct : Rows → Bool) (roster : Array Rows)
      (test : prunedMixedSupportReplaySlice k m b direct roster i = true) :
      ∃ r, ∃ candidate : StrictOrder (k+m+b) r,
        Nonempty (CategoryOrder candidate ≃o C) ∧ (direct r = true ∨ r ∈ roster) :=
    row_of_fixed_prunedMixedSupportSlice test ordinary positive maxs size natural principal
      (fun j hj => width ⟨j,size ▸ hj⟩) (fun j hj => minRows ⟨j,size ▸ hj⟩)
      (fun a t start le bound => sorted ⟨a,by omega⟩ ⟨t,size ▸ bound⟩ start le)
      rfl supported prime order label
  rcases checked i with first | second
  · obtain ⟨r, candidate, iso, found⟩ := localResult _ _ first
    exact ⟨r,candidate,iso,Or.inl found⟩
  · obtain ⟨r, candidate, iso, found⟩ := localResult _ _ second
    exact ⟨r,candidate,iso,Or.inr found⟩

#print axioms covers_of_prunedMixedSupportSliceChoices

end FiniteTopology.SortedLayerCatalogue