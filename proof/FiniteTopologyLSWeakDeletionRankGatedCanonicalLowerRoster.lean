module

public import FiniteTopologyLSWeakDeletionCheckedRankPrefixCovers
public import FiniteTopologyLSWeakDeletionCanonicalLowerThreeFourData

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

theorem canonicalRankGatedLocalScan_of_roster {k m b : Nat} {direct : Rows → Bool}
    {bank : Rows → RelabelBank} {witnesses : Rows → List RankPrefixWitness} {roster : List Rows}
    (listed : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !canonicalLowerCheck k m initial) = true)
    (scanned : ∀ initial ∈ roster, scanMasks (upperChoices initial) b 0
      (fun upper => rankPrefixRejects (witnesses initial) upper ||
        doubleSupportMixedLeaf (k+m) (k+m+b) direct (bank initial) (prepare k m initial) initial upper) = true) :
    canonicalRankGatedLocalScan k m b direct bank witnesses = true := by
  unfold canonicalRankGatedLocalScan
  rw [allWithoutDownBeat_eq]
  apply List.all_eq_true.mpr
  intro initial enumerated
  by_cases canonical : canonicalLowerCheck k m initial = true
  · by_cases minima : initialMinima k initial = true
    · have included := mem_canonicalLowerRoster_of_checked listed enumerated minima canonical
      simpa only [canonical,if_true,minima,Bool.not_true,Bool.false_or] using scanned initial included
    · simp [canonical,minima]
  · simp [canonical]

#print axioms canonicalRankGatedLocalScan_of_roster

end FiniteTopology.SortedLayerCatalogue
