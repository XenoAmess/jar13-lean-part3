module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0087WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0087WitnessTargetGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0087

open Order13LowRanksCell0109

def bottom : Rows := [7, 7, 25, 27]
def record : WeightedOrbitCertificate := ⟨[7, 7, 25, 27], #[1, 0, 0, 2, 0, 1, 1, 3, 0, 1, 0, 3, -1, 2, 1, 4, 0, 1, 0, 3, -1, 2, 1, 4, 1, 2, 1, 4, 0, 3, 2, 5], 5, [-1, 0, 1, 2, 3, 4, 5], [(-1, [20, 12]), (0, [28, 18, 10]), (1, [26, 24, 22, 17, 14, 9, 6, 5]), (2, [30, 25, 21, 13, 3]), (3, [29, 19, 11, 7]), (4, [27, 23, 15]), (5, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001
def targets : Array Rows := (targetGroup000 ++ targetGroup001).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0087

end FiniteTopology
