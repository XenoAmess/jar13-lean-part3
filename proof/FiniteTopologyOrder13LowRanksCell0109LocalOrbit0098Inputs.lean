module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0098WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0098WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0098WitnessTargetGroup002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0098WitnessTargetGroup003

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0098

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 21, 26]
def record : WeightedOrbitCertificate := ⟨[7, 11, 21, 26], #[1, 0, 0, 1, 0, 1, 0, 2, 0, 0, 1, 2, -1, 1, 1, 3, 0, 0, 0, 2, 0, 1, 1, 3, 0, 1, 1, 3, 0, 2, 2, 4], 4, [-1, 0, 1, 2, 3, 4], [(-1, [12]), (0, [28, 24, 20, 18, 17, 9, 6]), (1, [26, 25, 22, 21, 14, 13, 10, 5, 3]), (2, [30, 29, 19, 11, 7]), (3, [27, 23, 15]), (4, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001 ++ witnessGroup002 ++ witnessGroup003
def targets : Array Rows := (targetGroup000 ++ targetGroup001 ++ targetGroup002 ++ targetGroup003).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, witnessGroup002_checked, witnessGroup003_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact, ← targetGroup002_exact, ← targetGroup003_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0098

end FiniteTopology
