module

public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyLSWeakDeletionRankGatedCanonicalLowerRoster
public import FiniteTopologyLSWeakDeletionSortedLayerTight

@[expose] public section
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure
universe u

/-- A leaf that survives all gates must carry a separately checked row disposition. -/
def ordinaryFourGeometryLeaf (width : Nat) (accept : Rows → Rows → Bool)
    (witnesses : List RankPrefixWitness) (initial upper : Rows) : Bool :=
  rankPrefixRejects witnesses upper ||
    (!(twiceCovered width (upper.foldl addCoverage (0, 0))) ||
      (!(noPrincipalUpper (width+4) (transposeRows (initial ++ upper))) || accept initial upper))

/-- The compatible scan accepts an actual ordinary-four target in some canonical encoding.
A pair with a contractible intersection would itself give at most three categorical charts. -/
theorem ordinary_four_geometry_of_local_scans {k m : Nat}
    {accept : Rows → Rows → Bool} {witnesses : Rows → List RankPrefixWitness}
    {roster : List Rows}
    (listed : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !canonicalLowerCheck k m initial) = true)
    (valid : ∀ initial witness, witness ∈ witnesses initial → witness.validFor k m 4 initial)
    (checked : ∀ initial ∈ roster, scanCompatibleMasks (upperChoices initial)
      (commonCache initial) 4 0 []
      (ordinaryFourGeometryLeaf (k+m) accept (witnesses initial) initial) = true)
    {Q : Type u} [PartialOrder Q] [Fintype Q]
    (core : NoBeat Q) (mins : (minima Q).card = k) (mids : (middle Q).card = m)
    (maxs : (maxima Q).card = 4) (noIsolated : ∀ x : Q, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet Q) 4) :
    ∃ initial upper, ∃ order : StrictOrder (k+m+4) (transposeRows (initial ++ upper)),
      Nonempty (CategoryOrder order ≃o Q) ∧ accept initial upper = true := by
  have replayed : scanParts k m 4 (fun initial upper =>
      if canonicalLowerCheck k m initial = true then
        cachedPairCheck (k+m+4) initial upper (commonCache initial) ||
          ordinaryFourGeometryLeaf (k+m) accept (witnesses initial) initial upper
      else true) = true := by
    rw [scanParts, allWithoutDownBeat_eq]
    apply List.all_eq_true.mpr
    intro initial base
    by_cases canonical : canonicalLowerCheck k m initial = true
    · by_cases minimum : initialMinima k initial = true
      · have located := mem_canonicalLowerRoster_of_checked listed base minimum canonical
        simp only [minimum, Bool.not_true, Bool.false_or, scanMasks_eq, ite_eq_left canonical]
        apply List.all_eq_true.mpr
        intro upper chosen
        by_cases merge : cachedPairCheck (k+m+4) initial upper (commonCache initial) = true
        · simp [merge]
        · have pairs := noPairCheck_pairwise (sharedShape_ok base chosen) (Bool.eq_false_iff.mpr merge)
          have compatible : (([] : Rows).reverse ++ upper).Pairwise
              (fun a b => compatible (commonCache initial) a b = true) := pairs
          simpa only [Bool.eq_false_iff.mpr merge, Bool.false_or, List.reverse_nil, List.nil_append]
            using accepted_of_scanCompatibleMasks (checked initial located) chosen compatible
      · simp [Bool.eq_false_iff.mpr minimum]
    · simp [canonical, scanMasks_eq, List.all_eq_true]
  rw [scanParts_eq] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, canonical,
      labels, validRank, sameRank, leastRank, order, label, _, tops⟩ :=
    exists_threeLayerEncoding_with_least_rank core mins mids maxs noIsolated
  let initial := below.take (k+m)
  let upper := below.drop (k+m)
  have joined : initial ++ upper = below := List.take_append_drop (k+m) below
  have notRejected : rankPrefixRejects (witnesses initial) upper = false := by
    dsimp only [initial, upper]
    rw [sameRank]
    refine rankPrefixRejects_eq_false_of_least validRank ?_ (valid _)
    simpa only [sameRank] using leastRank
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have accepted :
      (cachedPairCheck (k+m+4) initial upper (commonCache initial) || accept initial upper) = true := by
    simpa only [initial, upper, ite_eq_left canonical, ordinaryFourGeometryLeaf, notRejected, supported,
      joined, prime, List.take_append_drop, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp accepted with merged | own
  · letI : Fintype (CategoryOrder order) := inferInstanceAs (Fintype (Fin (k+m+4)))
    have cover := cover_of_cachedPairCheck_from_eq joined order merged
    have count := (card_maxima_of_iso label).trans maxs
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at cover
    rw [count] at cover
    exact ((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega) cover).elim
  · have aligned : ∃ represented : StrictOrder (k+m+4) (transposeRows (initial ++ upper)),
        Nonempty (CategoryOrder represented ≃o Q) := by
      rw [joined]
      exact ⟨order, ⟨label⟩⟩
    obtain ⟨represented, iso⟩ := aligned
    exact ⟨initial, upper, represented, iso, own⟩

#print axioms ordinary_four_geometry_of_local_scans
end FiniteTopology.SortedLayerCatalogue