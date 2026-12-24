module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0099WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0099WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0099WitnessTargetGroup002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0099WitnessTargetGroup003

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0099

open Order13LowRanksCell0109

def bottom : Rows := [7, 11, 21, 27]
def record : WeightedOrbitCertificate := ⟨[7, 11, 21, 27], #[1, 0, 0, 2, 0, 1, 0, 3, 0, 1, 1, 3, -1, 2, 1, 4, 0, 1, 0, 3, 0, 2, 1, 4, 0, 2, 1, 4, 0, 3, 2, 5], 5, [-1, 0, 1, 2, 3, 4, 5], [(-1, [12]), (0, [28, 24, 20, 18, 6]), (1, [26, 22, 17, 14, 10, 9, 5]), (2, [30, 25, 21, 13, 3]), (3, [29, 19, 11, 7]), (4, [27, 23, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0099

end FiniteTopology
