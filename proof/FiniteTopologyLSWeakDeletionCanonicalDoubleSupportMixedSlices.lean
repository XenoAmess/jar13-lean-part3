module

public import FiniteTopologyLSWeakDeletionDoubleSupportMixedSlices
public import FiniteTopologyLSWeakDeletionCanonicalPreparedEncoding

@[expose] public section


/-! Canonical double-support replay for any target category. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

universe u


/-- Exhaust a geometry slice after excluding candidates that cannot have
two distinct maximal extensions of each nonmaximal point. -/
def canonicalDoubleSupportMixedReplaySlice (k m b : Nat) (direct : Rows → Bool) (representatives : Array Rows)
    {chunks : Nat} [NeZero chunks] (within : Fin chunks) : Bool :=
  let width := k+m
  let n := width+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat width fun initial =>
    if mixedSliceFor initial = within ∧ canonicalLowerCheck k m initial = true then
      !initialMinima k initial ||
        let prepared := prepare k m initial
        scanMasks (upperChoices initial) b 0 (doubleSupportMixedLeaf width n direct bank prepared initial)
    else true

/-- The double-support gate is enough to obtain a checked representative
or a directly accepted comparison row for every requested beat-free order. -/
theorem covers_of_canonicalDoubleSupportMixedReplaySliceChoices {k m b chunks : Nat} [NeZero chunks]
    {direct : Rows → Bool} {representatives : Array Rows}
    (checked : ∀ i : Fin chunks, doubleSupportMixedReplaySlice k m b direct representatives i = true ∨
      canonicalDoubleSupportMixedReplaySlice k m b direct representatives i = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ r, ∃ order : StrictOrder (k+m+b) r,
      Nonempty (CategoryOrder order ≃o C) ∧ (direct r = true ∨ r ∈ representatives) := by
  have legal : representatives.all (orderCheck (k+m+b)) = true := by
    rcases checked 0 with first | second
    · exact (Bool.and_eq_true_iff.mp first).1
    · exact (Bool.and_eq_true_iff.mp second).1
  have replayed : scanParts k m b (fun initial upper =>
      if canonicalLowerCheck k m initial = true then
        doubleSupportMixedLeaf (k+m) (k+m+b) direct (buildBank k m representatives)
          (prepare k m initial) initial upper
      else true) = true := by
    rw [scanParts, allWithoutDownBeat_eq]
    apply List.all_eq_true.mpr
    intro initial base
    by_cases canonical : canonicalLowerCheck k m initial = true
    · simp only [ite_eq_left canonical, if_true]
      rcases checked (mixedSliceFor initial) with old | revised
      · have candidates := (Bool.and_eq_true_iff.mp old).2
        rw [allWithoutDownBeat_eq] at candidates
        simpa only [ite_eq_left rfl, if_true] using List.all_eq_true.mp candidates initial base
      · have candidates := (Bool.and_eq_true_iff.mp revised).2
        rw [allWithoutDownBeat_eq] at candidates
        have selected : (mixedSliceFor initial : Fin chunks) = mixedSliceFor initial ∧ canonicalLowerCheck k m initial = true :=
          ⟨rfl,canonical⟩
        simpa only [ite_eq_left selected, true_and, canonical, if_true] using List.all_eq_true.mp candidates initial base
    · rw [scanMasks_eq]
      simp [canonical]
  rw [scanParts_eq] at replayed
  simp only [doubleSupportMixedLeaf, List.take_append_drop] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, canonical, order, label, _, tops⟩ :=
    exists_prepared_canonical_threeLayerEncoding core mins mids maxs noIsolated
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have matchedOrDirect :
      (matchPrepared (k+m+b) (buildBank k m representatives) (prepare k m (below.take (k+m)))
        (below.drop (k+m)) (transposeRows below) || direct (transposeRows below)) = true := by
    simpa only [canonical, if_true, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp matchedOrDirect with matched | done
  · obtain ⟨r, present, candidate, ⟨relation⟩⟩ := matchPrepared_sound legal order matched
    exact ⟨r, candidate, ⟨relation.trans label⟩, Or.inr present⟩
  · exact ⟨_, order, ⟨label⟩, Or.inl done⟩

#print axioms covers_of_canonicalDoubleSupportMixedReplaySliceChoices

end FiniteTopology.SortedLayerCatalogue