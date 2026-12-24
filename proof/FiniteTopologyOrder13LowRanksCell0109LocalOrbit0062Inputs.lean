module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0062WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0062WitnessTargetGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0062

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 30, 30]
def record : WeightedOrbitCertificate := ⟨[3, 13, 30, 30], #[1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 2, 2, 2, 3, 4, 0, -1, 1, 1, 1, 1, 2, 3, 1, 1, 2, 3, 3, 3, 4, 5], 5, [-1, 0, 1, 2, 3, 4, 5], [(-1, [17]), (0, [9, 5, 3]), (1, [25, 24, 21, 20, 19, 18, 10, 6]), (2, [26, 22, 13, 12, 11, 7]), (3, [29, 28, 27, 23, 14]), (4, [30, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0062

end FiniteTopology
