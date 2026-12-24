module

public import FiniteTopologyLSWeakDeletionSortedLayerPrunedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerMixedReplay
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyLSWeakDeletionSortedLayerDoubleSupport
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionSortedLayerTight

@[expose] public section

/-! Incorporate direct row checks into the pair-pruned, support-filtered scan. -/
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure




open private cover_of_pairMergeCheck from FiniteTopologyLSWeakDeletionSortedLayerTight






universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def prunedMixedLeaf (width n : Nat) (direct : Rows → Bool)
    (bank : RelabelBank) (prepared : RelabelLower) (initial upper : Rows) : Bool :=
  !(twiceCovered width (upper.foldl addCoverage (0,0))) ||
    let above := transposeRows (initial ++ upper)
    !(noPrincipalUpper n above) || (matchPrepared n bank prepared upper above ||
      (direct above || pairMergeCheck n above))

/-- An exhaustive slice that skips an already contractible pair or a missing
maximal support, then accepts a representative or a direct row check. -/
def prunedMixedSupportReplaySlice (k m b : Nat) (direct : Rows → Bool) (representatives : Array Rows)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) : Bool :=
  let width := k + m
  let n := width + b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat width fun initial =>
    if mixedSliceFor initial = within then
      !initialMinima k initial ||
        let cache := commonCache initial
        let prepared := prepare k m initial
        scanCompatibleMasks (upperChoices initial) cache b 0 []
          (prunedMixedLeaf width n direct bank prepared initial)
    else true

private theorem scan_of_prunedMixedSupportSlices {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows}
    (checked : ∀ i : Fin chunks, prunedMixedSupportReplaySlice k m b direct representatives i = true) :
    scanParts k m b (fun initial upper =>
      cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
        prunedMixedLeaf (k+m) (k+m+b) direct (buildBank k m representatives) (prepare k m initial) initial upper) = true := by
  rw [scanParts, allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial base
  have candidates := (Bool.and_eq_true_iff.mp (checked (mixedSliceFor initial))).2
  rw [allWithoutDownBeat_eq] at candidates
  have processed := List.all_eq_true.mp candidates initial base
  simp only [ite_eq_left rfl, if_true] at processed
  by_cases min : initialMinima k initial = true
  · simp only [min, Bool.not_true, Bool.false_or] at processed ⊢
    rw [scanMasks_eq]
    apply List.all_eq_true.mpr
    intro upper tops
    by_cases pair : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
    · simp [pair]
    · have disjoint := noPairCheck_pairwise (sharedShape_ok base tops) (Bool.eq_false_iff.mpr pair)
      have compatible : (([] : Rows).reverse ++ upper).Pairwise _ := disjoint
      simpa only [Bool.eq_false_iff.mpr pair, Bool.false_or, List.reverse_nil, List.nil_append]
        using accepted_of_scanCompatibleMasks processed tops compatible
  · simp [Bool.eq_false_iff.mpr min]

/-- The exact target category makes the early pair pruning safe. An actual
target has either an accepted direct row or an isomorphic table row. -/
theorem covers_of_prunedMixedSupportReplaySlices {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows}
    (checked : ∀ i : Fin chunks, prunedMixedSupportReplaySlice k m b direct representatives i = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r,
      Nonempty (CategoryOrder order ≃o C) ∧ (direct r = true ∨ r ∈ representatives) := by
  have legal := (Bool.and_eq_true_iff.mp (checked 0)).1
  have replayed := scan_of_prunedMixedSupportSlices checked
  rw [scanParts_eq] at replayed
  simp only [prunedMixedLeaf, List.take_append_drop] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, order, label, _, tops⟩ :=
    exists_sorted_threeLayerEncoding core mins mids maxs noIsolated
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have arrived :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        (matchPrepared (k+m+b) (buildBank k m representatives) (prepare k m (below.take (k+m)))
          (below.drop (k+m)) (transposeRows below) ||
            (direct (transposeRows below) || pairMergeCheck (k+m+b) (transposeRows below)))) = true := by
    simpa only [supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp arrived with pair | other
  · have cover := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k+m) below) order pair
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at cover
    rw [(card_maxima_of_iso label).trans maxs] at cover
    exact ((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega) cover).elim
  · rcases Bool.or_eq_true_iff.mp other with rowMatch | directCheck
    · obtain ⟨r, present, candidate, ⟨same⟩⟩ := matchPrepared_sound legal order rowMatch
      exact ⟨r, candidate, ⟨same.trans label⟩, Or.inr present⟩
    · rcases Bool.or_eq_true_iff.mp directCheck with directDone | merged
      · exact ⟨_, order, ⟨label⟩, Or.inl directDone⟩
      · have cover := cover_of_pairMergeCheck order merged
        change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
          ((maxima (CategoryOrder order)).card - 1) at cover
        rw [(card_maxima_of_iso label).trans maxs] at cover
        exact ((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega) cover).elim

#print axioms covers_of_prunedMixedSupportReplaySlices

end FiniteTopology.SortedLayerCatalogue