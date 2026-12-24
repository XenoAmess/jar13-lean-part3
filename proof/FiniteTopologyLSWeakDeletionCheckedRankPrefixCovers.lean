module

public import FiniteTopologyLSWeakDeletionCanonicalDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionCheckedRankPrefixGate

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

universe u

/-- With a least full-rank encoding, checked decreasing prefixes need no local bank search. -/
def canonicalRankGatedLocalScan (k m b : Nat) (direct : Rows → Bool)
    (bank : Rows → RelabelBank) (witnesses : Rows → List RankPrefixWitness) : Bool :=
  allWithoutDownBeat (k + m) fun initial =>
    if canonicalLowerCheck k m initial = true then
      !initialMinima k initial ||
        scanMasks (upperChoices initial) b 0
          (fun upper => rankPrefixRejects (witnesses initial) upper ||
            doubleSupportMixedLeaf (k + m) (k + m + b) direct
              (bank initial) (prepare k m initial) initial upper)
    else true

theorem covers_of_canonicalRankGatedLocalScan {k m b : Nat} {direct : Rows → Bool}
    {bank : Rows → RelabelBank} {witnesses : Rows → List RankPrefixWitness}
    (legal : ∀ initial, (bank initial).representatives.all (orderCheck (k + m + b)) = true)
    (prefixes : ∀ initial witness, witness ∈ witnesses initial → witness.validFor k m b initial)
    (checked : canonicalRankGatedLocalScan k m b direct bank witnesses = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ r, ∃ order : StrictOrder (k + m + b) r,
      Nonempty (CategoryOrder order ≃o C) ∧
        (direct r = true ∨ ∃ initial, r ∈ (bank initial).representatives) := by
  have replayed : scanParts k m b (fun initial upper =>
      if canonicalLowerCheck k m initial = true then
        rankPrefixRejects (witnesses initial) upper ||
          doubleSupportMixedLeaf (k + m) (k + m + b) direct
            (bank initial) (prepare k m initial) initial upper
      else true) = true := by
    unfold canonicalRankGatedLocalScan at checked
    rw [scanParts, allWithoutDownBeat_eq]
    rw [allWithoutDownBeat_eq] at checked
    apply List.all_eq_true.mpr
    intro initial present
    by_cases canonical : canonicalLowerCheck k m initial = true
    · simpa only [if_pos canonical] using List.all_eq_true.mp checked initial present
    · rw [scanMasks_eq]
      simp [canonical]
  rw [scanParts_eq] at replayed
  simp only [doubleSupportMixedLeaf, List.take_append_drop] at replayed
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
  have matchedOrDirect :
      (matchPrepared (k + m + b) (bank (below.take (k + m))) (prepare k m (below.take (k + m)))
        (below.drop (k + m)) (transposeRows below) || direct (transposeRows below)) = true := by
    simpa only [canonical, if_true, notRejected, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp matchedOrDirect with matched | done
  · obtain ⟨r, present, candidate, ⟨relation⟩⟩ :=
      matchPrepared_sound (legal (below.take (k + m))) order matched
    exact ⟨r, candidate, ⟨relation.trans label⟩, Or.inr ⟨_, present⟩⟩
  · exact ⟨_, order, ⟨label⟩, Or.inl done⟩

#print axioms covers_of_canonicalRankGatedLocalScan

end FiniteTopology.SortedLayerCatalogue