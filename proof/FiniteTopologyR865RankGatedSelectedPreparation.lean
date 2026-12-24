module

public import FiniteTopologyLSWeakDeletionCanonicalSelectedPreparationReplay
public import FiniteTopologyLSWeakDeletionCheckedRankPrefixCovers
public import Batteries.Tactic.OpenPrivate
import all FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
import all FiniteTopologyLSWeakDeletionSortedLayerTight

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure
open private accepted_of_scanFiltered from FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
open private cover_of_pairMergeCheck from FiniteTopologyLSWeakDeletionSortedLayerTight

universe u

local instance {n : Nat} {r : Rows} (order : StrictOrder n r) : Fintype (CategoryOrder order) :=
  inferInstanceAs (Fintype (Fin n))

/-- With a least full-rank target encoding, use checked rank decreases before
evaluating the verified relabeling, direct obstruction or pair contraction. -/
theorem covers_of_rankGatedSelectedPreparation {k m b : Nat} {direct : Rows → Bool}
    {bank : RelabelBank} {choose : Rows → Rows → RelabelLower}
    {witnesses : Rows → List RankPrefixWitness}
    (legal : bank.representatives.all (orderCheck (k+m+b)) = true)
    (prefixes : ∀ initial witness, witness ∈ witnesses initial → witness.validFor k m b initial)
    (checked : ∀ initial, initial ∈ withoutDownBeat (k+m) →
      initialMinima k initial = true → canonicalLowerCheck k m initial = true →
      scanFilteredLast (commonCache initial) b (upperChoices initial) []
        (fun upper => rankPrefixRejects (witnesses initial) upper ||
          prunedMixedLeaf (k+m) (k+m+b) direct bank (choose initial upper) initial upper) = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r,
      Nonempty (CategoryOrder order ≃o C) ∧ (direct r = true ∨ r ∈ bank.representatives) := by
  have replayed : scanParts k m b (fun initial upper =>
      if canonicalLowerCheck k m initial = true then
        cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
          (rankPrefixRejects (witnesses initial) upper ||
            prunedMixedLeaf (k+m) (k+m+b) direct bank (choose initial upper) initial upper)
      else true) = true := by
    rw [scanParts, allWithoutDownBeat_eq]
    apply List.all_eq_true.mpr
    intro initial base
    by_cases normalized : canonicalLowerCheck k m initial = true
    · by_cases minimaValid : initialMinima k initial = true
      · have localScan := checked initial base minimaValid normalized
        simp only [minimaValid, Bool.not_true, Bool.false_or, if_pos normalized]
        rw [scanMasks_eq]
        apply List.all_eq_true.mpr
        intro upper choices
        by_cases merged : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
        · simp [merged]
        · have pairs := noPairCheck_pairwise (sharedShape_ok base choices) (Bool.eq_false_iff.mpr merged)
          obtain ⟨width, sorted, admissible⟩ := mem_maskMultisets_iff.mp choices
          rw [scanFilteredLast_eq] at localScan
          simpa only [Bool.eq_false_iff.mpr merged, Bool.false_or, List.reverse_nil, List.nil_append] using
            accepted_of_scanFiltered localScan width (fun t ht => (admissible t ht).1) sorted pairs
      · simp [minimaValid]
    · rw [scanMasks_eq]
      simp [normalized]
  rw [scanParts_eq] at replayed
  simp only [prunedMixedLeaf, List.take_append_drop] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, canonical,
      labels, valid, sameRank, leastRank, order, label, _, tops⟩ :=
    exists_threeLayerEncoding_with_least_rank core mins mids maxs noIsolated
  have notRejected : rankPrefixRejects (witnesses (below.take (k+m))) (below.drop (k+m)) = false := by
    rw [sameRank]
    refine rankPrefixRejects_eq_false_of_least valid ?_ (prefixes _)
    simpa only [sameRank] using leastRank
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have arrived :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        (matchPrepared (k+m+b) bank (choose (below.take (k+m)) (below.drop (k+m)))
          (below.drop (k+m)) (transposeRows below) ||
            (direct (transposeRows below) || pairMergeCheck (k+m+b) (transposeRows below)))) = true := by
    simpa only [canonical, if_true, notRejected, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp arrived with cached | other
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

#print axioms covers_of_rankGatedSelectedPreparation

end FiniteTopology.SortedLayerCatalogue

