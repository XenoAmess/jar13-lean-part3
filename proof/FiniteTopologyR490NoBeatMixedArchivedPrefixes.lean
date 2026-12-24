module

public import FiniteTopologyR490ArchivedNoBeatStreamingPrefixes
public import FiniteTopologyR490CoverGateFeasibilityPruning

@[expose] public section

namespace FiniteTopology.R490FloorChecks.CoverGate

open WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

private theorem allCoverTops_of_all {head : Nat} {choices : List (Nat × Nat)}
    (remaining : Nat) (state : CoverState) {test : List Nat → Bool}
    (checked : (listsNondecreasing (choices.map Prod.fst) remaining).all test = true) :
    allCoverTops head choices remaining state test = true := by
  induction remaining generalizing choices state test with
  | zero =>
      have atEmpty : test [] = true := List.all_eq_true.mp checked [] (by simp [listsNondecreasing])
      simp only [allCoverTops, atEmpty, Bool.or_true]
  | succ rest ih =>
      rw [allCoverTops]
      split
      · rfl
      · apply List.all_eq_true.mpr
        intro column available
        apply ih
        apply List.all_eq_true.mpr
        intro tail selected
        apply List.all_eq_true.mp checked
        apply List.mem_flatMap.mpr
        refine ⟨column.1, List.mem_map.mpr ⟨_, available, rfl⟩, ?_⟩
        exact List.mem_map.mpr ⟨tail, by
          simpa only [List.filter_map, Function.comp_def] using selected, rfl⟩

theorem prefixCheckCovered_of_direct {n m k a : Nat} {source target : List Rows}
    {base : List Nat} (passed : DirectPrefix.prefixCheck n m k a source target base = true) :
    prefixCheckCovered n m k a source target base = true := by
  rw [DirectPrefix.prefixCheck_eq_list] at passed
  unfold prefixCheckCovered
  apply allCoverTops_of_all
  simp only [List.map_map, Function.comp_def, List.map_id']
  apply List.all_eq_true.mpr
  intro top listed
  rw [noBeatCheckFast_eq, rowsFromLowerFast_eq]
  exact List.all_eq_true.mp passed top listed

theorem prefixCheckCovered_of_directFast {n m k a : Nat} {source target : List Rows}
    {base : List Nat} (passed : DirectPrefix.prefixCheckFast n m k a source target base = true) :
    prefixCheckCovered n m k a source target base = true := by
  rw [DirectPrefix.prefixCheckFast_eq_list] at passed
  unfold prefixCheckCovered
  apply allCoverTops_of_all
  simpa only [List.map_map, Function.comp_def, List.map_id'] using passed

theorem prefixCheckCovered_of_feasibility {n m k a : Nat} {source target : List Rows}
    {base : List Nat} (minima : m ≤ n+1) (width : base.length + k = n+1)
    (passed : noBeatFeasibilityPruned base.length n m k a source target k base
      ((nextMasks base).map (fun col => (col, immediatePredecessors base col)))
      ((coverColumns base base).foldl CoverState.add initialCoverState) = true) :
    prefixCheckCovered n m k a source target base = true := by
  rw [← prefixCheckCoveredSorted_eq]
  unfold prefixCheckCoveredSorted
  rw [allCoverTopsSorted_eq]
  · have evaluation : (fun top => noBeatCheckFast n m k a source target
        (rowsFromLowerFast (n + 1) (base ++ top))) =
        (fun top => Light.noBeatCheckFast n m k a source target
          (Light.rowsFromLowerFast (n + 1) (base ++ top))) := by
      funext top
      rw [lightNoBeatCheckFast_eq, lightRowsFromLower_eq, ← rowsFromLowerFast_eq]
    rw [evaluation]
    exact allCoverTopsLast_of_feasibilityPruned k minima width passed
  · exact (List.pairwise_lt_range.filter _).map _ (fun _ _ h => h)

#print axioms prefixCheckCovered_of_direct
#print axioms prefixCheckCovered_of_directFast
#print axioms prefixCheckCovered_of_feasibility

end FiniteTopology.R490FloorChecks.CoverGate