module

public import FiniteTopologyLSWeakDeletionSortedLayerPrunedSupport
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerTight
public import FiniteTopologyLSWeakDeletionSortedLayerDoubleSupport
public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyObstructionCoverage
public import FiniteTopologyLSWeakDeletionSortedLayerUpperMask

@[expose] public section

/-! Filter the next maximal masks before descending into the pair compatibility search. -/
namespace FiniteTopology.SortedLayerCatalogue

open Topology ObstructionStructure









universe u

local instance {n : Nat} {r : Rows} (ord : StrictOrder n r) : Fintype (CategoryOrder ord) :=
  inferInstanceAs (Fintype (Fin n))

def scanFiltered (cache : Array Bool) :
    Nat → List Nat → Rows → (Rows → Bool) → Bool
  | 0, _, prior, test => test prior.reverse
  | n+1, opts, prior, test => opts.all fun s =>
      scanFiltered cache n (opts.filter fun t => decide (s ≤ t) && compatible cache s t)
        (s :: prior) test

private theorem accepted_of_scanFiltered {cache : Array Bool} {n : Nat} {opts : List Nat}
    {prior rest : Rows} {test : Rows → Bool}
    (checked : scanFiltered cache n opts prior test = true)
    (size : rest.length = n) (valid : ∀ t ∈ rest, t ∈ opts)
    (sorted : rest.Pairwise (· ≤ ·))
    (pairs : rest.Pairwise (fun a b => compatible cache a b = true)) :
    test (prior.reverse ++ rest) = true := by
  induction n generalizing opts prior rest with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp size
    simpa only [scanFiltered, List.append_nil] using checked
  | succ n ih =>
    cases rest with
    | nil => simp at size
    | cons s tail =>
      have hs := valid s List.mem_cons_self
      have tailSorted := List.pairwise_cons.mp sorted
      have tailPairs := List.pairwise_cons.mp pairs
      have remains (t : Nat) (ht : t ∈ tail) :
          t ∈ opts.filter (fun t => decide (s ≤ t) && compatible cache s t) :=
        List.mem_filter.mpr ⟨valid t (List.mem_cons_of_mem s ht),
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true (tailSorted.1 t ht), tailPairs.1 t ht⟩⟩
      have tested := List.all_eq_true.mp checked s hs
      have result := ih tested (by simpa using size) remains tailSorted.2 tailPairs.2
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using result


def filteredPrunedSupportReplayBanks (k m b : Nat) (bankFor : Rows → RelabelBank) : Bool :=
  let width := k + m
  let n := width + b
  allWithoutDownBeat width fun initial =>
    if initialMinima k initial && minimumColumnsSorted k m initial then
      let cache := commonCache initial
      let prepared := prepare k m initial
      scanFiltered cache b (upperChoices initial) []
        (doubleSupportLeaf width n (bankFor initial) prepared initial)
    else true

def filteredPrunedSupportReplayBank (k m b : Nat) (bank : RelabelBank) : Bool :=
  bank.representatives.all (orderCheck (k + m + b)) &&
    filteredPrunedSupportReplayBanks k m b (fun _ => bank)

def filteredPrunedSupportReplayRepresentatives (k m b : Nat) (representatives : Array Rows) : Bool :=
  filteredPrunedSupportReplayBank k m b (buildBank k m representatives)

def filteredPrunedSupportInitials (k m : Nat) : List Rows :=
  (withoutDownBeat (k + m)).filter fun initial =>
    initialMinima k initial && minimumColumnsSorted k m initial

def filteredPrunedSupportLowerBlock (k m b : Nat) (bank : RelabelBank) (initial : Rows) : Bool :=
  let cache := commonCache initial
  let prepared := prepare k m initial
  scanFiltered cache b (upperChoices initial) []
    (doubleSupportLeaf (k + m) (k + m + b) bank prepared initial)

private theorem scanFiltered_mono (cache : Array Bool) (n : Nat) (opts prior : Rows)
    {first second : Rows → Bool} (imp : ∀ x, first x = true → second x = true)
    (checked : scanFiltered cache n opts prior first = true) :
    scanFiltered cache n opts prior second = true := by
  induction n generalizing opts prior with
  | zero => exact imp _ checked
  | succ n ih =>
    simp only [scanFiltered] at checked ⊢
    exact List.all_eq_true.mpr fun next listed =>
      ih _ _ (List.all_eq_true.mp checked next listed)

/-- A block whose leaves are all excluded intrinsically needs no
representative lookup. Its check remains valid with any bank. -/
theorem filteredPrunedSupportLowerBlock_of_empty {k m b : Nat} {initial : Rows}
    (checked : filteredPrunedSupportLowerBlock k m b (RelabelBank.flat #[] .empty) initial = true)
    (bank : RelabelBank) :
    filteredPrunedSupportLowerBlock k m b bank initial = true := by
  unfold filteredPrunedSupportLowerBlock at checked ⊢
  refine scanFiltered_mono _ _ _ _ (fun upper h => ?_) checked
  simp only [doubleSupportLeaf] at h ⊢
  have emptyMatch : matchPrepared (k + m + b) (RelabelBank.flat #[] .empty) (prepare k m initial)
      upper (transposeRows (initial ++ upper)) = false := by
    cases selected : selectTop (prepare k m initial) upper <;>
      simp [matchPrepared, relabelTransition, normalizedTransition, RelabelBank.flat, PackedRelabelIndex.find?, RelabelIndex.find?, selected]
  rw [emptyMatch, Bool.or_false] at h
  exact (Bool.or_eq_true_iff.mp h).elim (fun lack => Bool.or_eq_true_iff.mpr (.inl lack))
    (fun principal => Bool.or_eq_true_iff.mpr (.inr (Bool.or_eq_true_iff.mpr (.inl principal))))

/-- The order checks are proved once. Each remaining lower block can be
verified independently with the same representative bank. -/
theorem filteredPrunedSupportReplayBanks_of_certifiedBlocks {k m b : Nat} {bankFor : Rows → RelabelBank}
    (checked : ∀ initial ∈ filteredPrunedSupportInitials k m,
      filteredPrunedSupportLowerBlock k m b (bankFor initial) initial = true) :
    filteredPrunedSupportReplayBanks k m b bankFor = true := by
  unfold filteredPrunedSupportReplayBanks
  rw [allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial present
  by_cases shape : (initialMinima k initial && minimumColumnsSorted k m initial) = true
  · have selected : initial ∈ filteredPrunedSupportInitials k m :=
      List.mem_filter.mpr ⟨present, shape⟩
    simpa only [if_pos shape, filteredPrunedSupportLowerBlock] using!
      checked initial selected
  · rw [if_neg shape]

theorem filteredPrunedSupportReplay_of_certifiedBlocks {k m b : Nat} {bank : RelabelBank}
    (legal : bank.representatives.all (orderCheck (k + m + b)) = true)
    (checked : ∀ initial ∈ filteredPrunedSupportInitials k m,
      filteredPrunedSupportLowerBlock k m b bank initial = true) :
    filteredPrunedSupportReplayBank k m b bank = true :=
  Bool.and_eq_true_iff.mpr ⟨legal,
    filteredPrunedSupportReplayBanks_of_certifiedBlocks (bankFor := fun _ => bank) checked⟩

private theorem scan_of_filteredPrunedSupport {k m b : Nat} {bankFor : Rows → RelabelBank}
    (checked : filteredPrunedSupportReplayBanks k m b bankFor = true) :
    scanParts k m b (fun initial upper =>
      !(minimumColumnsSorted k m initial) ||
        cachedPairCheck (k+m+b) initial upper (commonCache initial) ||
        doubleSupportLeaf (k+m) (k+m+b) (bankFor initial) (prepare k m initial) initial upper) = true := by
  rw [scanParts, allWithoutDownBeat_eq]
  unfold filteredPrunedSupportReplayBanks at checked
  rw [allWithoutDownBeat_eq] at checked
  apply List.all_eq_true.mpr
  intro initial base
  have processed := List.all_eq_true.mp checked initial base
  by_cases min : initialMinima k initial = true
  · by_cases canonical : minimumColumnsSorted k m initial = true
    · have shape := Bool.and_eq_true_iff.mpr ⟨min, canonical⟩
      rw [if_pos shape] at processed
      simp only [min, canonical, Bool.not_true, Bool.false_or] 
      rw [scanMasks_eq]
      apply List.all_eq_true.mpr
      intro upper tops
      by_cases pair : cachedPairCheck (k+m+b) initial upper (commonCache initial) = true
      · simp [pair]
      · have disjoint := noPairCheck_pairwise (sharedShape_ok base tops) (Bool.eq_false_iff.mpr pair)
        obtain ⟨width, sorted, admissible⟩ := mem_maskMultisets_iff.mp tops
        simpa only [Bool.eq_false_iff.mpr pair, Bool.false_or, List.reverse_nil, List.nil_append] using
          accepted_of_scanFiltered processed width (fun t ht => (admissible t ht).1) sorted disjoint
    · simp [min, Bool.eq_false_iff.mpr canonical, scanMasks_eq]
  · simp [Bool.eq_false_iff.mpr min]

/-- The tight target coverage remains valid with both independent sound pruning tests. -/
theorem covers_of_filteredPrunedSupportReplayBanks {k m b : Nat}
    {bankFor : Rows → RelabelBank} {globalRows : Array Rows}
    (checked : filteredPrunedSupportReplayBanks k m b bankFor = true)
    (stateLegal : globalRows.all (orderCheck (k + m + b)) = true)
    (entries : ∀ initial, ∀ row ∈ (bankFor initial).representatives, row ∈ globalRows)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ globalRows, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) := by
  have replayed := scan_of_filteredPrunedSupport checked
  rw [scanParts_eq] at replayed
  simp only [doubleSupportLeaf, List.take_append_drop] at replayed
  obtain ⟨below, size, natural, noPrincipal, width, minRows, ordered, beat, canonical, order, label, _, tops⟩ :=
    exists_sorted_threeLayerEncoding_withMinimumSupports core mins mids maxs noIsolated
  have fromEntry := accepts replayed below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have mergedOrMatched :
      (cachedPairCheck (k+m+b) (below.take (k+m)) (below.drop (k+m)) (commonCache (below.take (k+m))) ||
        matchPrepared (k+m+b) (bankFor (below.take (k+m))) (prepare k m (below.take (k+m)))
          (below.drop (k+m)) (transposeRows below)) = true := by
    simpa only [canonical, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  rcases Bool.or_eq_true_iff.mp mergedOrMatched with good | matched
  · have smaller := cover_of_cachedPairCheck_from_eq (List.take_append_drop (k+m) below) order good
    have count := (card_maxima_of_iso label).trans maxs
    change HasCategoricalOpenCover (WithLowerSet (CategoryOrder order))
      ((maxima (CategoryOrder order)).card - 1) at smaller
    rw [count] at smaller
    exact (((ordinary.of_homeomorph (lowerSetHomeomorph label)).2 _ (by omega)) smaller).elim
  · have legal : (bankFor (below.take (k + m))).representatives.all (orderCheck (k + m + b)) = true :=
      Array.all_eq_true'.mpr fun row member =>
        Array.all_eq_true'.mp stateLegal row (entries _ row member)
    obtain ⟨r, listed, target, ⟨same⟩⟩ := matchPrepared_sound legal order matched
    exact ⟨r, entries _ r listed, target, ⟨same.trans label⟩⟩

theorem covers_of_filteredPrunedSupportReplayBank {k m b : Nat} {bank : RelabelBank}
    (checked : filteredPrunedSupportReplayBank k m b bank = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ bank.representatives, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) :=
  covers_of_filteredPrunedSupportReplayBanks (bankFor := fun _ => bank)
    (Bool.and_eq_true_iff.mp checked).2 (Bool.and_eq_true_iff.mp checked).1
    (fun _ _ member => member) core mins mids maxs noIsolated ordinary positive

theorem covers_of_filteredPrunedSupportReplayRepresentatives {k m b : Nat} {representatives : Array Rows}
    (checked : filteredPrunedSupportReplayRepresentatives k m b representatives = true)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x))
    (ordinary : HasOrdinaryCategory (WithLowerSet C) b) (positive : 0 < b) :
    ∃ r ∈ representatives, ∃ order : StrictOrder (k+m+b) r, Nonempty (CategoryOrder order ≃o C) :=
  covers_of_filteredPrunedSupportReplayBank
    (bank := buildBank k m representatives) checked core mins mids maxs noIsolated ordinary positive

#print axioms covers_of_filteredPrunedSupportReplayRepresentatives

end FiniteTopology.SortedLayerCatalogue