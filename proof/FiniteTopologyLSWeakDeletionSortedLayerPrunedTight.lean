module

public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel

@[expose] public section

/-! Stop extending a maximal-mask multiset once two of its charts are certified to merge. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure Topology




universe u

def compatible (cache : Array Bool) (a b : Nat) : Bool := !(cache[a &&& b]?.getD false)

def scanCompatibleMasks (opts : List Nat) (cache : Array Bool) :
    Nat → Nat → Rows → (Rows → Bool) → Bool
  | 0, _, prior, test => test prior.reverse
  | n+1, lower, prior, test => opts.all fun s =>
      !(decide (lower ≤ s) && prior.all (fun t => compatible cache t s)) ||
        scanCompatibleMasks opts cache n s (s :: prior) test

theorem accepted_of_scanCompatibleMasks {opts : List Nat} {cache : Array Bool}
    {n lower : Nat} {prior rest : Rows} {test : Rows → Bool}
    (checked : scanCompatibleMasks opts cache n lower prior test = true)
    (members : rest ∈ maskMultisets opts n lower)
    (complete : (prior.reverse ++ rest).Pairwise (fun a b => compatible cache a b = true)) :
    test (prior.reverse ++ rest) = true := by
  induction n generalizing lower prior rest with
  | zero =>
    have eq : rest = [] := List.length_eq_zero_iff.mp (mem_maskMultisets_iff.mp members).1
    subst rest
    simpa only [scanCompatibleMasks, List.append_nil] using! checked
  | succ n ih =>
    obtain ⟨s, valid, ext⟩ := List.mem_flatMap.mp members
    obtain ⟨tail, hm, rfl⟩ := List.mem_map.mp ext
    have permitted := List.mem_filter.mp valid
    have order : lower ≤ s := of_decide_eq_true permitted.2
    have compatiblePrior : prior.all (fun t => compatible cache t s) = true := by
      apply List.all_eq_true.mpr
      intro t ht
      apply (List.pairwise_append.mp complete).2.2 t (List.mem_reverse.mpr ht) s
      exact List.mem_cons_self
    have localCheck := List.all_eq_true.mp checked s permitted.1
    simp only [decide_eq_true order, compatiblePrior, Bool.and_self, Bool.not_true, Bool.false_or] at localCheck
    have becomes : (s :: prior).reverse ++ tail = prior.reverse ++ s :: tail := by
      simp [List.reverse_cons, List.append_assoc]
    simpa only [becomes] using ih localCheck hm (becomes.symm ▸ complete)

theorem sharedShape_ok {k m b : Nat} {initial upper : Rows}
    (base : initial ∈ withoutDownBeat (k+m))
    (tops : upper ∈ maskMultisets (upperChoices initial) b 0) :
    (decide ((initial ++ upper).length = k+m+b) &&
      (initial ++ upper).all (fun r => r < 2^initial.length)) = true := by
  obtain ⟨firstSize, firstValid, _⟩ := mem_withoutDownBeat_iff.mp base
  obtain ⟨topSize, _, choices⟩ := mem_maskMultisets_iff.mp tops
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true (by simp [firstSize, topSize]), List.all_eq_true.mpr ?_⟩
  intro r mem
  rcases List.mem_append.mp mem with first | last
  · obtain ⟨i, hi, eq⟩ := List.getElem_of_mem first
    have bound := (firstValid i hi).1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hi))
    apply decide_eq_true
    simpa only [row, List.getElem?_eq_getElem hi, Option.getD_some, eq] using bound
  · exact decide_eq_true (List.mem_range.mp (List.mem_filter.mp (choices r last).1).1)

theorem noPairCheck_pairwise {n : Nat} {initial upper : Rows} {cache : Array Bool}
    (format : (decide ((initial ++ upper).length = n) &&
      (initial ++ upper).all (fun r => r < 2^initial.length)) = true)
    (noMerge : cachedPairCheck n initial upper cache = false) :
    upper.Pairwise (fun a b => compatible cache a b = true) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have miss : cache[(row upper i) &&& (row upper j)]?.getD false = false := by
    apply Bool.eq_false_iff.mpr
    intro merged
    have rowJ : (decide (i < j) && cache[(row upper i) &&& (row upper j)]?.getD false) = true := by
      simp [ij, merged]
    have conflict : cachedPairCheck n initial upper cache = true := by
      refine Bool.and_eq_true_iff.mpr ⟨format, ?_⟩
      refine List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
      exact List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, rowJ⟩
    simp [noMerge] at conflict
  simpa only [compatible, row, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some,
    Bool.not_false] using! congrArg Bool.not miss

/-- Stream only pair-compatible upper support lists and share the lower normalization. -/
def prunedTightReplayRepresentatives (k m b : Nat) (representatives : Array Rows) : Bool :=
  let n := k+m+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat (k+m) fun initial =>
    !initialMinima k initial ||
      let cache := commonCache initial
      let prepared := prepare k m initial
      scanCompatibleMasks (upperChoices initial) cache b 0 [] fun upper =>
        let above := transposeRows (initial ++ upper)
        !(earlierNotMaximal (k+m) above && noPrincipalUpper n above) || matchPrepared n bank prepared upper above

private theorem sharedTightReplay_of_pruned {k m b : Nat} {representatives : Array Rows}
    (checked : prunedTightReplayRepresentatives k m b representatives = true) :
    sharedTightReplayRepresentatives k m b representatives = true := by
  obtain ⟨legal, candidates⟩ := Bool.and_eq_true_iff.mp checked
  refine Bool.and_eq_true_iff.mpr ⟨legal,?_⟩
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
    by_cases merge : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
    · simp [merge]
    · have compatiblePairs := noPairCheck_pairwise (sharedShape_ok base tops) (Bool.eq_false_iff.mpr merge)
      have emptyPairs : (([] : Rows).reverse ++ upper).Pairwise
          (fun a b => compatible (commonCache initial) a b = true) := compatiblePairs
      rw [if_neg merge]
      simpa only [List.reverse_nil, List.nil_append] using!
        accepted_of_scanCompatibleMasks processed tops emptyPairs
  · simp [Bool.eq_false_iff.mpr min]

/-- A pair-pruned replay still covers every tight ordinary-category target. -/
theorem covers_of_prunedTightReplayRepresentatives {k m b : Nat} {representatives : Array Rows}
    (checked : prunedTightReplayRepresentatives k m b representatives = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ representatives, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) :=
  covers_of_sharedTightReplayRepresentatives (sharedTightReplay_of_pruned checked)
    core mins mids maxs noIsolated ordinary positive

#print axioms covers_of_prunedTightReplayRepresentatives

end FiniteTopology.SortedLayerCatalogue
