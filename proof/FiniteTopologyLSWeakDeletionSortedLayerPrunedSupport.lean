module

public import FiniteTopologyLSWeakDeletionSortedLayerDoubleSupport
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask

@[expose] public section

/-! Combine the two-support gate with early compatibility tests for tight targets. -/
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure









universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def prunedSupportReplayRepresentatives (k m b : Nat) (representatives : Array Rows) : Bool :=
  let width := k+m
  let n := width+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat width fun initial =>
    !initialMinima k initial ||
      let cache := commonCache initial
      let prepared := prepare k m initial
      scanCompatibleMasks (upperChoices initial) cache b 0 [] (doubleSupportLeaf width n bank prepared initial)

private theorem scan_of_prunedSupport {k m b : Nat} {representatives : Array Rows}
    (checked : prunedSupportReplayRepresentatives k m b representatives = true) :
    scanParts k m b (fun initial upper =>
      cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
        doubleSupportLeaf (k+m) (k+m+b) (buildBank k m representatives) (prepare k m initial) initial upper) = true := by
  have candidates := (Bool.and_eq_true_iff.mp checked).2
  rw [scanParts, allWithoutDownBeat_eq]
  rw [allWithoutDownBeat_eq] at candidates
  apply List.all_eq_true.mpr
  intro initial base
  have processed := List.all_eq_true.mp candidates initial base
  by_cases min : initialMinima k initial = true
  · simp only [min, Bool.not_true, Bool.false_or] at processed ⊢
    rw [scanMasks_eq]
    apply List.all_eq_true.mpr
    intro upper tops
    by_cases pair : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
    · simp [pair]
    · have disjoint := noPairCheck_pairwise (sharedShape_ok base tops) (Bool.eq_false_iff.mpr pair)
      have compatiblePairs : (([] : Rows).reverse ++ upper).Pairwise _ := disjoint
      simpa only [Bool.eq_false_iff.mpr pair, Bool.false_or, List.reverse_nil, List.nil_append] using
        accepted_of_scanCompatibleMasks processed tops compatiblePairs
  · simp [Bool.eq_false_iff.mpr min]

/-- The tight target coverage remains valid with both independent sound pruning tests. -/
theorem covers_of_prunedSupportReplayRepresentatives {k m b : Nat} {representatives : Array Rows}
    (checked : prunedSupportReplayRepresentatives k m b representatives = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ representatives, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) := by
  have legal := (Bool.and_eq_true_iff.mp checked).1
  have replayed := scan_of_prunedSupport checked
  rw [scanParts_eq] at replayed
  simp only [doubleSupportLeaf, List.take_append_drop] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, order, label, _, tops⟩ :=
    exists_sorted_threeLayerEncoding core mins mids maxs noIsolated
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have mergedOrMatched :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        matchPrepared (k+m+b) (buildBank k m representatives) (prepare k m (below.take (k+m)))
          (below.drop (k+m)) (transposeRows below)) = true := by
    simpa only [supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp mergedOrMatched with good | matched
  · have smaller := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k+m) below) order good
    have count := (card_maxima_of_iso label).trans maxs
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at smaller
    rw [count] at smaller
    exact (((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega)) smaller).elim
  · obtain ⟨r, listed, target, ⟨same⟩⟩ := matchPrepared_sound legal order matched
    exact ⟨r, listed, target, ⟨same.trans label⟩⟩

#print axioms covers_of_prunedSupportReplayRepresentatives

end FiniteTopology.SortedLayerCatalogue