module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0001WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0001WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0001WitnessTargetGroup002

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0001

open Order13LowRanksCell0109

def bottom : Rows := [3, 3, 28, 29]
def record : WeightedOrbitCertificate := ⟨[3, 3, 28, 29], #[1, 0, 0, 1, 0, 0, -1, 1, 0, 0, -1, 1, 1, 1, 0, 2, 0, 0, -1, 1, 1, 1, 0, 2, 1, 1, 0, 2, 2, 2, 1, 3], 3, [-1, 0, 1, 2, 3], [(-1, [18, 10, 6]), (0, [26, 22, 17, 14, 9, 5]), (1, [30, 25, 24, 21, 20, 19, 13, 12, 11, 7, 3]), (2, [29, 28, 27, 23, 15]), (3, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001 ++ witnessGroup002
def targets : Array Rows := (targetGroup000 ++ targetGroup001 ++ targetGroup002).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, witnessGroup002_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact, ← targetGroup002_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0001

end FiniteTopology
