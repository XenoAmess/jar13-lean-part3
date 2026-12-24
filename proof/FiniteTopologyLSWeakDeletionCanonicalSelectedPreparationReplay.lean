module

public import FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
import all FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

public import FiniteTopologyLSWeakDeletionHintedPrunedMixedSliceChoices
public import FiniteTopologyLSWeakDeletionCanonicalPreparedEncoding
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyLSWeakDeletionSortedLayerDoubleSupport
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedMixedSupport
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask
public import FiniteTopologyLSWeakDeletionSortedLayerMixedReplay
public import FiniteTopologyLSWeakDeletionSortedLayerHintedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerHintedLast
public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
public import FiniteTopologyLSWeakDeletionPrunedMixedSliceChoices
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionHintedPrunedMixedSliceChoices
import all FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
import all FiniteTopologyLSWeakDeletionSortedLayerTight

@[expose] public section

/-! Scan only canonical lower blocks and retain either earlier verified replay. -/
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure




open private cover_of_pairMergeCheck from FiniteTopologyLSWeakDeletionSortedLayerTight







universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))



open private accepted_of_scanFiltered from FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

open private allWithoutDownBeat_of_minimaPrefix from FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

def canonicalPreparedPrefixLeaf (k m b : Nat) (direct : Rows → Bool)
    (bank : RelabelBank) (choose : Rows → Rows → RelabelLower) (initial : Rows) : Bool :=
  if canonicalLowerCheck k m initial = true then
    scanFilteredLast (commonCache initial) b (upperChoices initial) [] fun upper =>
      prunedMixedLeaf (k+m) (k+m+b) direct bank (choose initial upper) initial upper
  else true

/-- The geometric acceptance check allows an explicit prepared witness for each mask row. -/
def canonicalBankReplayWithPreparation (k m b : Nat) (direct : Rows → Bool) (bank : RelabelBank)
    (choose : Rows → Rows → RelabelLower) : Bool :=
  bank.representatives.all (orderCheckFast (k+m+b)) &&
    allWithoutDownBeat (k+m) fun initial =>
      !initialMinima k initial || canonicalPreparedPrefixLeaf k m b direct bank choose initial

theorem canonicalBankReplayWithPreparation_of_minimaPrefix {k m b : Nat} {direct : Rows → Bool}
    {bank : RelabelBank} {choose : Rows → Rows → RelabelLower}
    (legal : bank.representatives.all (orderCheckFast (k+m+b)) = true)
    (checked : allNonzeroSuffix m (List.replicate k 0)
      (canonicalPreparedPrefixLeaf k m b direct bank choose) = true) :
    canonicalBankReplayWithPreparation k m b direct bank choose = true :=
  Bool.and_eq_true_iff.mpr ⟨legal, allWithoutDownBeat_of_minimaPrefix checked⟩

private theorem scan_of_fixed_canonicalBankReplayWithPreparation {k m b : Nat}
    {direct : Rows → Bool} {bank : RelabelBank} {choose : Rows → Rows → RelabelLower}
    (checked : canonicalBankReplayWithPreparation k m b direct bank choose = true) :
    scanParts k m b (fun initial upper =>
      if canonicalLowerCheck k m initial = true then
        cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
          prunedMixedLeaf (k+m) (k+m+b) direct bank (choose initial upper) initial upper
      else true) = true := by
  rw [scanParts, allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial base
  have replay := (Bool.and_eq_true_iff.mp checked).2
  simp only [canonicalPreparedPrefixLeaf] at replay
  rw [allWithoutDownBeat_eq] at replay
  have part := List.all_eq_true.mp replay initial base
  by_cases location : canonicalLowerCheck k m initial = true
  · simp only [if_pos location] at part ⊢
    by_cases minRows : initialMinima k initial = true
    · simp only [minRows, Bool.not_true, Bool.false_or] at part ⊢
      rw [scanMasks_eq]
      apply List.all_eq_true.mpr
      intro upper choices
      by_cases merged : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
      · simp [merged]
      · have pairs := noPairCheck_pairwise (sharedShape_ok base choices) (Bool.eq_false_iff.mpr merged)
        obtain ⟨width, sorted, admissible⟩ := mem_maskMultisets_iff.mp choices
        rw [scanFilteredLast_eq] at part
        simpa only [Bool.eq_false_iff.mpr merged, Bool.false_or, List.reverse_nil, List.nil_append] using
          accepted_of_scanFiltered part width (fun t ht => (admissible t ht).1) sorted pairs
    · simp [Bool.eq_false_iff.mpr minRows]
  · rw [scanMasks_eq]
    simp [location]

private theorem row_of_fixed_canonicalBankReplayWithPreparation {k m b : Nat}
    {direct : Rows → Bool} {bank : RelabelBank} {choose : Rows → Rows → RelabelLower}
    (checked : canonicalBankReplayWithPreparation k m b direct bank choose = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) (maxs : (maxima C).card = b)
    {below : Rows} (size : below.length = k+m+b) (natural : LowerEncoding below)
    (principal : NoPrincipalLower below)
    (width : ∀ j < below.length, row below j < 2^(k+m))
    (minRows : ∀ j < below.length, row below j = 0 ↔ j < k)
    (sorted : ∀ a t : Nat, k+m ≤ a → a ≤ t → t < below.length → row below a ≤ row below t)
    (canonical : canonicalLowerCheck k m (below.take (k+m)) = true)
    (supported : twiceCovered (k+m) ((below.drop (k+m)).foldl addCoverage (0,0)) = true)
    (prime : noPrincipalUpper (k+m+b) (transposeRows below) = true)
    (order : StrictOrder (k+m+b) (transposeRows below)) (label : CategoryOrder order ≃o C) :
    ∃ r, ∃ candidate : StrictOrder (k+m+b) r, Nonempty (CategoryOrder candidate ≃o C) ∧
      (direct r = true ∨ r ∈ bank.representatives) := by
  have legal : bank.representatives.all (orderCheck (k+m+b)) = true := by
    have replace : orderCheckFast (k+m+b) = orderCheck (k+m+b) :=
      funext (orderCheckFast_eq (k+m+b))
    rw [← replace]
    exact (Bool.and_eq_true_iff.mp checked).1
  have replayed := scan_of_fixed_canonicalBankReplayWithPreparation checked
  rw [scanParts_eq] at replayed
  simp only [prunedMixedLeaf, List.take_append_drop] at replayed
  have result := accepts replayed below size natural principal width minRows sorted
  have accepted :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        (matchPrepared (k+m+b) bank (choose (below.take (k+m)) (below.drop (k+m)))
          (below.drop (k+m)) (transposeRows below) ||
            (direct (transposeRows below) || pairMergeCheck (k+m+b) (transposeRows below)))) = true := by
    simpa only [if_pos canonical, supported, prime, Bool.not_true, Bool.false_or] using result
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

theorem covers_of_canonicalBankReplayWithPreparation {k m b : Nat} {direct : Rows → Bool}
    {bank : RelabelBank} {choose : Rows → Rows → RelabelLower}
    (checked : canonicalBankReplayWithPreparation k m b direct bank choose = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) ∧
      (direct r = true ∨ r ∈ bank.representatives) := by
  obtain ⟨below, size, natural, principal, width, minRows, sorted, beat, canonical, order, label, _, tops⟩ :=
    exists_prepared_canonical_threeLayerEncoding core mins mids maxs noIsolated
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  exact row_of_fixed_canonicalBankReplayWithPreparation checked ordinary positive maxs size natural principal
    (fun j hj => width ⟨j,size ▸ hj⟩) (fun j hj => minRows ⟨j,size ▸ hj⟩)
    (fun a t start le bound => sorted ⟨a,by omega⟩ ⟨t,size ▸ bound⟩ start le)
    canonical supported prime order label

#print axioms canonicalBankReplayWithPreparation_of_minimaPrefix
#print axioms covers_of_canonicalBankReplayWithPreparation

end FiniteTopology.SortedLayerCatalogue
