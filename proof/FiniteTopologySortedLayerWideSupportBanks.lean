module

public import FiniteTopologyLSWeakDeletionSortedLayerFilteredSupport
public import FiniteTopologySortedLayerSharedBanks

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

universe u

/-- Test a canonical lower block using the double-support filter and no tight-category assumption. -/
def wideSupportLowerBlock (k m b : Nat) (bank : RelabelBank) (initial : Rows) : Bool :=
  scanMasks (upperChoices initial) b 0
    (doubleSupportLeaf (k + m) (k + m + b) bank (prepare k m initial) initial)

def wideSupportReplayBanks (k m b : Nat) (bankFor : Rows → RelabelBank) : Bool :=
  allWithoutDownBeat (k + m) fun initial =>
    if initialMinima k initial && minimumColumnsSorted k m initial then
      wideSupportLowerBlock k m b (bankFor initial) initial
    else true

theorem wideSupportLowerBlock_of_firsts {k m count : Nat} {bank : RelabelBank} {initial : Rows}
    (firsts : ∀ first ∈ upperChoices initial,
      scanMasks (upperChoices initial) count first (fun tail =>
        doubleSupportLeaf (k + m) (k + m + (count + 1)) bank
          (prepare k m initial) initial (first :: tail)) = true) :
    wideSupportLowerBlock k m (count + 1) bank initial = true := by
  unfold wideSupportLowerBlock scanMasks
  apply List.all_eq_true.mpr
  intro first listed
  exact firsts first (List.mem_filter.mp listed).1

theorem wideSupportReplayBanks_of_blocks {k m b : Nat} {bankFor : Rows → RelabelBank}
    (checked : ∀ initial ∈ withoutDownBeat (k + m), initialMinima k initial = true →
      minimumColumnsSorted k m initial = true →
      wideSupportLowerBlock k m b (bankFor initial) initial = true) :
    wideSupportReplayBanks k m b bankFor = true := by
  unfold wideSupportReplayBanks
  rw [allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial present
  split
  · rename_i shape
    obtain ⟨mins, columns⟩ := Bool.and_eq_true_iff.mp shape
    exact checked initial present mins columns
  · rfl

/-- Canonical sorting and double support are sound without ruling out any pair of maxima. -/
theorem covers_of_wideSupportReplayBanks {k m b : Nat}
    {bankFor : Rows → RelabelBank} {globalRows : Array Rows}
    (checked : wideSupportReplayBanks k m b bankFor = true)
    (stateLegal : globalRows.all (orderCheck (k + m + b)) = true)
    (entries : ∀ initial, ∀ row ∈ (bankFor initial).representatives, row ∈ globalRows)
    {C : Type u} [PartialOrder C] [Fintype C]
    (core : NoBeat C) (mins : (minima C).card = k) (mids : (middle C).card = m)
    (maxs : (maxima C).card = b) (noIsolated : ∀ x : C, ¬ (IsMin x ∧ IsMax x)) :
    ∃ r ∈ globalRows, ∃ order : StrictOrder (k + m + b) r, Nonempty (CategoryOrder order ≃o C) := by
  have scanned : scanParts k m b (fun initial upper =>
      !(minimumColumnsSorted k m initial) ||
        doubleSupportLeaf (k + m) (k + m + b) (bankFor initial) (prepare k m initial) initial upper) = true := by
    unfold wideSupportReplayBanks at checked
    rw [scanParts, allWithoutDownBeat_eq]
    rw [allWithoutDownBeat_eq] at checked
    apply List.all_eq_true.mpr
    intro initial listed
    have replayed := List.all_eq_true.mp checked initial listed
    by_cases smallest : initialMinima k initial = true
    · by_cases columns : minimumColumnsSorted k m initial = true
      · have condition := Bool.and_eq_true_iff.mpr ⟨smallest, columns⟩
        rw [ite_eq_left condition] at replayed
        simpa only [wideSupportLowerBlock, smallest, columns, Bool.not_true, Bool.false_or] using replayed
      · simp [smallest, Bool.eq_false_iff.mpr columns, scanMasks_eq]
    · simp [Bool.eq_false_iff.mpr smallest]
  rw [scanParts_eq] at scanned
  simp only [doubleSupportLeaf, List.take_append_drop] at scanned
  obtain ⟨below, size, natural, noPrincipal, width, minimumRows, ordered,
    beat, canonical, order, label, _, tops⟩ :=
      exists_sorted_threeLayerEncoding_withMinimumSupports core mins mids maxs noIsolated
  have fromEntry := accepts scanned below size natural noPrincipal
    (fun i hi => width ⟨i, size ▸ hi⟩) (fun i hi => minimumRows ⟨i, size ▸ hi⟩)
    (fun i j hi ij hj => ordered ⟨i, by omega⟩ ⟨j, size ▸ hj⟩ hi ij)
  have supported := lowerCover_complete (topMasks_cover_twice size order core label tops)
  have prime := noPrincipalUpper_of_noBeatCheck beat
  have matched : matchPrepared (k + m + b) (bankFor (below.take (k + m)))
      (prepare k m (below.take (k + m))) (below.drop (k + m)) (transposeRows below) = true := by
    simpa only [canonical, supported, prime, Bool.not_true, Bool.false_or] using fromEntry
  have legal : (bankFor (below.take (k + m))).representatives.all (orderCheck (k + m + b)) = true :=
    Array.all_eq_true'.mpr fun row present =>
      Array.all_eq_true'.mp stateLegal row (entries _ row present)
  obtain ⟨r, listed, target, ⟨same⟩⟩ := matchPrepared_sound legal order matched
  exact ⟨r, entries _ r listed, target, ⟨same.trans label⟩⟩

#print axioms wideSupportLowerBlock_of_firsts
#print axioms wideSupportReplayBanks_of_blocks
#print axioms covers_of_wideSupportReplayBanks

end FiniteTopology.SortedLayerCatalogue

