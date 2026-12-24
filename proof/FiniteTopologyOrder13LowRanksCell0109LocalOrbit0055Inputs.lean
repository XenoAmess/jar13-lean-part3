module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0055WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0055WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0055WitnessTargetGroup002

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0055

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 23, 29]
def record : WeightedOrbitCertificate := ⟨[3, 13, 23, 29], #[1, 0, 0, 1, 0, 2, 0, 3, 0, 1, -1, 2, 1, 3, 1, 4, 0, 1, 0, 2, 1, 3, 1, 4, 0, 2, 0, 3, 2, 4, 2, 5], 5, [-1, 0, 1, 2, 3, 4, 5], [(-1, [10]), (0, [26, 24, 18, 6]), (1, [22, 20, 17, 14, 12, 9, 3]), (2, [30, 28, 25, 19, 11, 5]), (3, [27, 21, 13, 7]), (4, [29, 23, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0055

end FiniteTopology
