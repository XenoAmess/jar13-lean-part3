module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0058WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0058WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0058WitnessTargetGroup002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0058WitnessTargetGroup003

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0058

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 28, 30]
def record : WeightedOrbitCertificate := ⟨[3, 13, 28, 30], #[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 2, 2, 3, 0, -1, 0, 0, 1, 1, 1, 2, 1, 1, 1, 2, 3, 3, 3, 4], 4, [-1, 0, 1, 2, 3, 4], [(-1, [17]), (0, [19, 18, 10, 9, 6, 5, 3]), (1, [26, 25, 24, 22, 21, 20, 11, 7]), (2, [27, 23, 14, 13, 12]), (3, [30, 29, 28, 15]), (4, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0058

end FiniteTopology
