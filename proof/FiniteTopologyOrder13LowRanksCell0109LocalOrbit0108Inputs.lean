module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0108WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0108

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 29, 29]
def record : WeightedOrbitCertificate := ⟨[7, 11, 29, 29], #[1, 0, 0, 1, 0, 2, 0, 3, 0, 2, 0, 3, 1, 4, 2, 5, 0, 1, -1, 2, 1, 3, 1, 4, 1, 3, 1, 4, 2, 5, 3, 6], 6, [-1, 0, 1, 2, 3, 4, 5, 6], [(-1, [18]), (0, [10, 6]), (1, [26, 24, 22, 20, 17, 12, 3]), (2, [28, 19, 14, 9, 5]), (3, [30, 25, 21, 11, 7]), (4, [27, 23, 13]), (5, [29, 15]), (6, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0108

end FiniteTopology
