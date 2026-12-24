module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0088WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0088

open Order13LowRanksCell0109

def bottom : Rows := [7, 7, 25, 30]
def record : WeightedOrbitCertificate := ⟨[7, 7, 25, 30], #[1, 0, 0, 1, 0, 1, 2, 3, 0, 0, 0, 2, 0, 2, 2, 4, 0, 0, 0, 2, 0, 2, 2, 4, 1, 1, 1, 3, 1, 3, 3, 5], 5, [0, 1, 2, 3, 4, 5], [(0, [20, 18, 17, 12, 10, 9]), (1, [28, 26, 25, 24, 5, 3]), (2, [22, 21, 19, 14, 13, 11, 6]), (3, [30, 29, 27, 7]), (4, [23, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0088

end FiniteTopology
