module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0104WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0104

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 23, 29]
def record : WeightedOrbitCertificate := ⟨[7, 11, 23, 29], #[1, 0, 0, 2, 0, 2, 1, 4, 0, 1, 0, 3, 0, 3, 2, 5, 0, 1, 0, 3, 1, 3, 2, 5, 0, 2, 1, 4, 1, 4, 3, 6], 6, [0, 1, 2, 3, 4, 5, 6], [(0, [24, 18, 12, 10]), (1, [28, 26, 20, 17, 9, 6]), (2, [25, 22, 14, 5, 3]), (3, [30, 21, 19, 13, 11]), (4, [29, 27, 7]), (5, [23, 15]), (6, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0104

end FiniteTopology
