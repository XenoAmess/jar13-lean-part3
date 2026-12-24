module

public import FiniteTopologySharpRise435TransposeCached

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

/-- Split an already fixed upper prefix again while preserving the exact
original coverage statement. -/
theorem filteredBlockTailCheck_of_substates {k m b fixed rest : Nat} {bank : RelabelBank}
    {initial : Rows} {cache : Array Bool} {state : FilteredScanState}
    (cacheExact : commonCache initial = cache)
    (checked : (filteredScanPrefixes cache fixed state).all
      (filteredBlockTailCheck k m b rest bank initial) = true) :
    filteredBlockTailCheck k m b (fixed + rest) bank initial state = true := by
  unfold filteredBlockTailCheck
  rw [cacheExact, scanFiltered_partition cache fixed rest state]
  apply List.all_eq_true.mpr
  intro localState present
  have localCheck := List.all_eq_true.mp checked localState present
  simpa only [filteredBlockTailCheck, cacheExact] using localCheck

#print axioms filteredBlockTailCheck_of_substates

end FiniteTopology.SortedLayerCatalogue
