module

public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

/-- Canonical lower parts for two minima and five middle elements. -/
def canonicalLowerTwoFive : List Rows :=
  [[0, 0, 3, 3, 3, 3, 3],
   [0, 0, 3, 3, 3, 3, 15],
   [0, 0, 3, 3, 3, 3, 31],
   [0, 0, 3, 3, 3, 3, 63],
   [0, 0, 3, 3, 3, 15, 15],
   [0, 0, 3, 3, 3, 15, 23],
   [0, 0, 3, 3, 3, 15, 31],
   [0, 0, 3, 3, 3, 15, 63],
   [0, 0, 3, 3, 3, 31, 31],
   [0, 0, 3, 3, 15, 15, 15],
   [0, 0, 3, 3, 15, 15, 63]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem canonicalLowerTwoFive_checked :
    allNonzeroSuffix 5 [0, 0] (fun initial =>
      (canonicalLowerTwoFive.any fun row => row == initial) ||
        !canonicalLowerCheck 2 5 initial) = true := by
  decide +kernel

theorem mem_canonicalLowerTwoFive {initial : Rows}
    (enumerated : initial ∈ withoutDownBeat 7)
    (minima : initialMinima 2 initial = true)
    (canonical : canonicalLowerCheck 2 5 initial = true) :
    initial ∈ canonicalLowerTwoFive :=
  mem_canonicalLowerRoster_of_checked canonicalLowerTwoFive_checked enumerated minima canonical

#print axioms canonicalLowerTwoFive_checked
#print axioms mem_canonicalLowerTwoFive

end FiniteTopology.SortedLayerCatalogue
