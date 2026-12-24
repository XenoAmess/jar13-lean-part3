module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0115WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0115

open Order13LowRanksCell0109

def bottom : Rows := [7, 15, 25, 27]
def record : WeightedOrbitCertificate := ⟨[7, 15, 25, 27], #[1, 0, 0, 2, 0, 1, 1, 3, 0, 2, 1, 4, 0, 3, 2, 5, 0, 1, 0, 3, -1, 2, 1, 4, 1, 3, 2, 5, 1, 4, 3, 6], 6, [-1, 0, 1, 2, 3, 4, 5, 6], [(-1, [20]), (0, [18, 12]), (1, [28, 24, 22, 17, 10, 6, 5]), (2, [26, 21, 14, 9, 3]), (3, [30, 25, 19, 13, 7]), (4, [29, 23, 11]), (5, [27, 15]), (6, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0115

end FiniteTopology
