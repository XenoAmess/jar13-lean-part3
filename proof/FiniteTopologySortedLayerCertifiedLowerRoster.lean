module

public import FiniteTopologyLSWeakDeletionCanonicalDoubleSupportLocalRoster
import all FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
import all FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure

open private allNonzeroSuffix_mono from FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
open private allWithoutDownBeat_of_minimaPrefix from FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

/-- A certified roster can supply any independently proved per-block test. -/
theorem lowerBlockTest_of_certifiedRoster {k m : Nat} {roster : List Rows}
    {guard test : Rows → Bool}
    (listed : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !guard initial) = true)
    (scanned : ∀ initial ∈ roster, test initial = true) :
    allWithoutDownBeat (k + m) (fun initial =>
      !initialMinima k initial || (!guard initial || test initial)) = true := by
  let protectedTest := fun initial => !guard initial || test initial
  have selected : allNonzeroSuffix m (List.replicate k 0) protectedTest = true := by
    refine allNonzeroSuffix_mono ?_ _ _ listed
    intro initial accepted
    by_cases enabled : guard initial = true
    · simp only [enabled, Bool.not_true, Bool.or_false] at accepted
      obtain ⟨row, present, aligned⟩ := List.any_eq_true.mp accepted
      have same : row = initial := beq_iff_eq.mp aligned
      subst row
      simpa only [protectedTest, enabled, Bool.not_true, Bool.false_or] using scanned initial present
    · simp [protectedTest, Bool.eq_false_iff.mpr enabled]
  exact allWithoutDownBeat_of_minimaPrefix selected

#print axioms lowerBlockTest_of_certifiedRoster

end FiniteTopology.SortedLayerCatalogue

