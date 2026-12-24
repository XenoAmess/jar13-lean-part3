module

public import FiniteTopologyR865TenSplitMixed031_109CheckedBlockers
public import FiniteTopologyR865TenSplitMixed031_109ClauseBinding
public import FiniteTopologyR865TenSplitMixed031_109TreeWindow014
public import FiniteTopologyLSRowTransitions
public import FiniteTopologyR865TenSurvivorLocalDisposition
import all FiniteTopologyLSRowTransitions

@[expose] public section
namespace FiniteTopology.R865TenTargetReplay.SplitMixed031_109
open Topology HomologyRowCertificate

set_option maxHeartbeats 0
set_option maxRecDepth 55000

def targetRows : Rows := [832, 832, 832, 832, 960, 960, 0, 768, 0, 0]
def archivedRelabel : Array Nat := #[4, 5, 6, 7, 8, 9, 2, 3, 0, 1]

theorem denies_at_legacy_labels : ¬ HasFirstMixedCocycleColouring (CategoryOrder originalOrder) := by
  apply FiniteTopology.R865FirstLossMixedThreeRoofPilot.original_denial_of_monochromatic_clause originalOrder cert (by decide +kernel)
  · simpa only [cert, List.toList_toArray] using all_fixed_blockers
  · rw [exact_clause_binding]
    exact forces_000000

theorem relabelChecked : rowRelabelingCheck 10 targetRows rows archivedRelabel = true := by
  simp only [rowRelabelingCheck, ← Array.all_toList]
  decide +kernel

theorem verified_original_disposition : VerifiedTenSurvivorDisposition targetRows :=
  .mixed originalOrder relabelChecked denies_at_legacy_labels

#print axioms denies_at_legacy_labels
#print axioms relabelChecked
#print axioms verified_original_disposition
end FiniteTopology.R865TenTargetReplay.SplitMixed031_109
