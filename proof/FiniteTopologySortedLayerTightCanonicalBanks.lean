module

public import FiniteTopologySortedLayerCertifiedLowerRoster
public import FiniteTopologyLSWeakDeletionHighTargetLowDim435OriginalLowerRoster
public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
import all FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure HighTarget
open private accepted_of_scanFiltered from FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport

universe u

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

/-- A tight block only tests pairs that the certified merge check cannot collapse. -/
def tightCanonicalBankBlock (k m b : Nat) (bank : RelabelBank) (initial : Rows) : Bool :=
  scanFiltered (commonCache initial) b (upperChoices initial) []
    (doubleSupportLeaf (k + m) (k + m + b) bank (prepare k m initial) initial)

theorem covers_of_tightCanonicalBanks {k m b : Nat}
    {roster : List Rows} {bankFor : Rows → RelabelBank} {globalRows : Array Rows}
    (listed : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !canonicalLowerCheck k m initial) = true)
    (checked : ∀ initial ∈ roster, tightCanonicalBankBlock k m b (bankFor initial) initial = true)
    (stateLegal : globalRows.all (orderCheck (k + m + b)) = true)
    (entries : ∀ initial, ∀ row ∈ (bankFor initial).representatives, row ∈ globalRows)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ globalRows, ∃ order : StrictOrder (k + m + b) r, Nonempty (CategoryOrder order ≃o C) := by
  have blocks := lowerBlockTest_of_certifiedRoster listed checked
  have scanned : scanParts k m b (fun initial upper =>
      !canonicalLowerCheck k m initial ||
        (cachedPairCheck (k + m + b) initial upper (commonCache initial) ||
          doubleSupportLeaf (k + m) (k + m + b) (bankFor initial) (prepare k m initial) initial upper)) = true := by
    rw [allWithoutDownBeat_eq] at blocks
    rw [scanParts, allWithoutDownBeat_eq]
    apply List.all_eq_true.mpr
    intro initial present
    have checkedBlock := List.all_eq_true.mp blocks initial present
    by_cases smallest : initialMinima k initial = true
    · by_cases canonical : canonicalLowerCheck k m initial = true
      · simp only [smallest, canonical, Bool.not_true, Bool.false_or] at checkedBlock ⊢
        rw [scanMasks_eq]
        apply List.all_eq_true.mpr
        intro upper tops
        by_cases pair : cachedPairCheck (k + m + b) initial upper (commonCache initial) = true
        · simp only [pair, Bool.true_or]
        · have disjoint := noPairCheck_pairwise (sharedShape_ok present tops) (Bool.eq_false_iff.mpr pair)
          obtain ⟨length, sorted, admissible⟩ := mem_maskMultisets_iff.mp tops
          have checkedUpper := accepted_of_scanFiltered checkedBlock length
            (fun item member => (admissible item member).1) sorted disjoint
          simpa only [Bool.eq_false_iff.mpr pair, Bool.false_or, List.reverse_nil, List.nil_append]
            using checkedUpper
      · simp [smallest, Bool.eq_false_iff.mpr canonical, scanMasks_eq]
    · simp [Bool.eq_false_iff.mpr smallest]
  rw [scanParts_eq] at scanned
  simp only [doubleSupportLeaf, List.take_append_drop] at scanned
  obtain ⟨below, size, natural, noPrincipal, width, minimumRows, ordered,
    beat, canonical, order, label, _, tops⟩ :=
      exists_prepared_canonical_threeLayerEncoding core mins mids maxs noIsolated
  have fromEntry := accepts scanned below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minimumRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have mergedOrMatched :
      (cachedPairCheck (k + m + b) (below.take (k + m)) (below.drop (k + m))
        (commonCache (below.take (k + m))) ||
      matchPrepared (k + m + b) (bankFor (below.take (k + m)))
        (prepare k m (below.take (k + m))) (below.drop (k + m)) (transposeRows below)) = true := by
    simpa only [canonical, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp mergedOrMatched with merged | matched
  · have smaller := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k + m) below) order merged
    have count := (card_maxima_of_iso label).trans maxs
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at smaller
    rw [count] at smaller
    exact (((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega)) smaller).elim
  · have legal : (bankFor (below.take (k + m))).representatives.all (orderCheck (k + m + b)) = true :=
      Array.all_eq_true'.mpr fun row present =>
        Array.all_eq_true'.mp stateLegal row (entries _ row present)
    obtain ⟨r, member, target, ⟨same⟩⟩ := matchPrepared_sound legal order matched
    exact ⟨r, entries _ r member, target, ⟨same.trans label⟩⟩

/-- Use the previously checked 435 lower roster at the different four-maxima endpoint. -/
theorem covers_shape434_with_shared_roster
    {bankFor : Rows → RelabelBank} {globalRows : Array Rows}
    (checked : ∀ initial ∈ lowDim435OriginalLowerRoster,
      tightCanonicalBankBlock 4 3 4 (bankFor initial) initial = true)
    (stateLegal : globalRows.all (orderCheck 11) = true)
    (entries : ∀ initial, ∀ row ∈ (bankFor initial).representatives, row ∈ globalRows)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = 4) (mids : (middle C).card = 3)
    (maxs : (maxima C).card = 4) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) 4) :
    ∃ r ∈ globalRows, ∃ order : StrictOrder 11 r, Nonempty (CategoryOrder order ≃o C) :=
  covers_of_tightCanonicalBanks lowDim435OriginalLowerRoster_checked checked stateLegal
    entries core mins mids maxs noIsolated ordinary (by decide)

#print axioms covers_of_tightCanonicalBanks
#print axioms covers_shape434_with_shared_roster

end FiniteTopology.SortedLayerCatalogue

