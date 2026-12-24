module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0109WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0109

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 29, 30]
def record : WeightedOrbitCertificate := ⟨[7, 11, 29, 30], #[1, 0, 0, 1, 0, 1, 1, 3, 0, 1, 1, 3, 1, 3, 3, 5, 0, 0, 0, 2, 1, 2, 2, 4, 1, 2, 2, 4, 2, 4, 4, 6], 6, [0, 1, 2, 3, 4, 5, 6], [(0, [18, 17]), (1, [24, 20, 12, 10, 9, 6, 5, 3]), (2, [28, 26, 25, 22, 21, 19]), (3, [14, 13, 11, 7]), (4, [30, 29, 27, 23]), (5, [15]), (6, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000
def targets : Array Rows := (targetGroup000).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0109

end FiniteTopology
