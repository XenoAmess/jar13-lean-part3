module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0122WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0122

open Order13LowRanksCell0109

def bottom : Rows := [7, 25, 30, 30]
def record : WeightedOrbitCertificate := ⟨[7, 25, 30, 30], #[1, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 1, 2, 3, 4, 0, 0, 1, 2, 1, 2, 3, 4, 2, 2, 3, 4, 3, 4, 5, 6], 6, [0, 1, 2, 3, 4, 5, 6], [(0, [17, 9, 5, 3]), (1, [20, 18, 12, 10]), (2, [25, 24, 21, 19, 13, 11, 7, 6]), (3, [28, 26, 22, 14]), (4, [29, 27, 23, 15]), (5, [30]), (6, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0122

end FiniteTopology
