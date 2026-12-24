module

public import FiniteTopologyLSWeakDeletionCanonicalDoubleSupportLocalBanks
public import FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
import all FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
import all FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

@[expose] public section

namespace FiniteTopology.SortedLayerCatalogue

open ObstructionStructure
open private allNonzeroSuffix_mono from FiniteTopologyLSWeakDeletionCanonicalHintedWholePrefix
open private allWithoutDownBeat_of_minimaPrefix from FiniteTopologyLSWeakDeletionCanonicalHintedMinimaPrefix

theorem canonicalDoubleSupportLocalScan_of_roster {k m b : Nat} {direct : Rows → Bool}
    {bank : Rows → RelabelBank} {roster : List Rows}
    (listed : allNonzeroSuffix m (List.replicate k 0)
      (fun initial => (roster.any fun row => row == initial) || !canonicalLowerCheck k m initial) = true)
    (scanned : ∀ initial ∈ roster,
      scanMasks (upperChoices initial) b 0
        (doubleSupportMixedLeaf (k + m) (k + m + b) direct
          (bank initial) (prepare k m initial) initial) = true) :
    canonicalDoubleSupportLocalScan k m b direct bank = true := by
  let test := fun initial =>
    if canonicalLowerCheck k m initial = true then
      scanMasks (upperChoices initial) b 0
        (doubleSupportMixedLeaf (k + m) (k + m + b) direct
          (bank initial) (prepare k m initial) initial)
    else true
  have cert : allNonzeroSuffix m (List.replicate k 0) test = true := by
    refine allNonzeroSuffix_mono ?_ _ _ listed
    intro initial accepted
    by_cases canonical : canonicalLowerCheck k m initial = true
    · simp only [canonical, Bool.not_true, Bool.or_false] at accepted
      obtain ⟨row, present, aligned⟩ := List.any_eq_true.mp accepted
      have same : row = initial := beq_iff_eq.mp aligned
      subst row
      simpa only [test, if_pos canonical] using scanned initial present
    · simp [test, canonical]
  have verified := allWithoutDownBeat_of_minimaPrefix cert
  unfold canonicalDoubleSupportLocalScan
  rw [allWithoutDownBeat_eq] at verified ⊢
  apply List.all_eq_true.mpr
  intro initial present
  by_cases canonical : canonicalLowerCheck k m initial = true
  · simpa only [test, if_pos canonical] using List.all_eq_true.mp verified initial present
  · simp [canonical]

#print axioms canonicalDoubleSupportLocalScan_of_roster

end FiniteTopology.SortedLayerCatalogue