module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0102WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0102

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 23, 27]
def record : WeightedOrbitCertificate := ⟨[7, 11, 23, 27], #[1, 0, 0, 3, 0, 1, 1, 4, 0, 1, 1, 4, -1, 2, 2, 5, 0, 1, 1, 4, 0, 2, 2, 5, 0, 2, 2, 5, 0, 3, 3, 6], 6, [-1, 0, 1, 2, 3, 4, 5, 6], [(-1, [12]), (0, [28, 24, 20]), (1, [18, 17, 10, 9, 6, 5]), (2, [26, 25, 22, 21, 14, 13]), (3, [30, 29, 3]), (4, [19, 11, 7]), (5, [27, 23, 15]), (6, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0102

end FiniteTopology
