module

public import FiniteTopologyLSWeakDeletionSortedLayerPrunedTight
public import FiniteTopologyLSWeakDeletionSortedLayerCatalogue
public import FiniteTopologyLSWeakDeletionSortedLayerShared
public import FiniteTopologyLSWeakDeletionSortedLayerCachedTight
public import FiniteTopologyLSWeakDeletionSortedLayerRelabel

@[expose] public section

/-! Distribute the lower-block work across independent checked replays. -/
namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure






def sliceFor {chunks : Nat} [NeZero chunks] (initial : Rows) : Fin chunks :=
  Fin.ofNat chunks (hash initial).toNat

/-- Validate selected naturally ordered lower blocks of the shared enumeration. -/
def sharedReplayRepresentativesSlice (k m b : Nat) (representatives : Array Rows)
    {chunks : Nat} [NeZero chunks] (slice : Fin chunks) : Bool :=
  let n := k+m+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat (k+m) fun initial =>
    if sliceFor initial = slice then
      !initialMinima k initial ||
        let prepared := prepare k m initial
        scanMasks (upperChoices initial) b 0 fun upper =>
          let above := transposeRows (initial ++ upper)
          !(earlierNotMaximal (k+m) above && noPrincipalUpper n above) || matchPrepared n bank prepared upper above
    else true

/-- Complete slices cover the shared scan; a lower block uses its computed slice. -/
theorem sharedReplay_of_checkedSlices {k m b chunks : Nat} [NeZero chunks] {representatives : Array Rows}
    (slices : ∀ i : Fin chunks, sharedReplayRepresentativesSlice k m b representatives i = true) :
    sharedReplayRepresentatives k m b representatives = true := by
  have legal := (Bool.and_eq_true_iff.mp (slices 0)).1
  refine Bool.and_eq_true_iff.mpr ⟨legal,?_⟩
  rw [scanParts, allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial included
  have replay := (Bool.and_eq_true_iff.mp (slices (sliceFor initial))).2
  rw [allWithoutDownBeat_eq] at replay
  have block := List.all_eq_true.mp replay initial included
  simpa only [ite_eq_left rfl, if_true] using block

/-- Validate a slice of the pair-pruned tight enumeration. -/
def prunedTightReplayRepresentativesSlice (k m b : Nat) (representatives : Array Rows)
    {chunks : Nat} [NeZero chunks] (slice : Fin chunks) : Bool :=
  let n := k+m+b
  let bank := buildBank k m representatives
  representatives.all (orderCheck n) && allWithoutDownBeat (k+m) fun initial =>
    if sliceFor initial = slice then
      !initialMinima k initial ||
        let cache := commonCache initial
        let prepared := prepare k m initial
        scanCompatibleMasks (upperChoices initial) cache b 0 [] fun upper =>
          let above := transposeRows (initial ++ upper)
          !(earlierNotMaximal (k+m) above && noPrincipalUpper n above) || matchPrepared n bank prepared upper above
    else true

/-- Each lower block occurs in one checked tighter slice. -/
theorem prunedTightReplay_of_checkedSlices {k m b chunks : Nat} [NeZero chunks] {representatives : Array Rows}
    (slices : ∀ i : Fin chunks, prunedTightReplayRepresentativesSlice k m b representatives i = true) :
    prunedTightReplayRepresentatives k m b representatives = true := by
  have legal := (Bool.and_eq_true_iff.mp (slices 0)).1
  refine Bool.and_eq_true_iff.mpr ⟨legal,?_⟩
  rw [allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial included
  have replay := (Bool.and_eq_true_iff.mp (slices (sliceFor initial))).2
  rw [allWithoutDownBeat_eq] at replay
  have block := List.all_eq_true.mp replay initial included
  simpa only [ite_eq_left rfl, if_true] using block

#print axioms sharedReplay_of_checkedSlices
#print axioms prunedTightReplay_of_checkedSlices

end FiniteTopology.SortedLayerCatalogue