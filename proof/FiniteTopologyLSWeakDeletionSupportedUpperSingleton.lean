module

public import FiniteTopologyLSWeakDeletionSortedLayerSupportedUpperFibre

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

theorem scanSupportedUpperLastTwo_of_single_completion {width : Nat} {cache : Array Bool}
    {options : List Nat} {earlier : Rows} {test : Rows → Bool} {cap : Nat}
    (viable : options.filter
        (fun mask => faceSubset (missingUpperSupport width (earlier.foldl addCoverage (0, 0)).1) mask) = [cap])
    (compatibleLast : [cap].filter (fun last =>
      decide (cap ≤ last) && compatible cache cap last &&
        faceSubset (missingUpperSupport width (addCoverage (earlier.foldl addCoverage (0, 0)) cap).2) last) = [cap])
    (accepted : test (earlier ++ [cap,cap]) = true) :
    scanSupportedUpperLastTwo width cache options earlier test = true := by
  unfold scanSupportedUpperLastTwo
  dsimp only
  rw [viable]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [compatibleLast]
  simpa only [List.all_cons, List.all_nil, Bool.and_true] using accepted

#print axioms scanSupportedUpperLastTwo_of_single_completion

end FiniteTopology.SortedLayerCatalogue
