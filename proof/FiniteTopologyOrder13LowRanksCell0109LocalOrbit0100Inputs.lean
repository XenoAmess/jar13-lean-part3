module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0100WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0100WitnessTargetGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0100

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 21, 30]
def record : WeightedOrbitCertificate := ⟨[7, 11, 21, 30], #[1, 0, 0, 1, 0, 1, 1, 3, 0, 0, 1, 2, 0, 2, 2, 4, 0, 0, 0, 2, 1, 2, 2, 4, 0, 1, 1, 3, 1, 3, 3, 5], 5, [0, 1, 2, 3, 4, 5], [(0, [24, 18, 17, 12, 9]), (1, [28, 26, 25, 20, 10, 6, 5, 3]), (2, [22, 21, 19, 14, 13, 11]), (3, [30, 29, 27, 7]), (4, [23, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0100

end FiniteTopology
