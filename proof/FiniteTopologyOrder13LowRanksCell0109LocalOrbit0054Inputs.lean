module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0054WitnessTargetGroup005

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0054

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 23, 28]
def record : WeightedOrbitCertificate := ⟨[3, 13, 23, 28], #[1, 0, 0, 1, 0, 1, 0, 2, 0, 0, -1, 1, 1, 2, 1, 3, 0, 0, 0, 1, 1, 2, 1, 3, 0, 1, 0, 2, 2, 3, 2, 4], 4, [-1, 0, 1, 2, 3, 4], [(-1, [10]), (0, [26, 24, 18, 17, 9, 6]), (1, [25, 22, 20, 19, 14, 12, 11, 5, 3]), (2, [30, 28, 27, 21, 13, 7]), (3, [29, 23, 15]), (4, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001 ++ witnessGroup002 ++ witnessGroup003 ++ witnessGroup004 ++ witnessGroup005
def targets : Array Rows := (targetGroup000 ++ targetGroup001 ++ targetGroup002 ++ targetGroup003 ++ targetGroup004 ++ targetGroup005).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, witnessGroup002_checked, witnessGroup003_checked, witnessGroup004_checked, witnessGroup005_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact, ← targetGroup002_exact, ← targetGroup003_exact, ← targetGroup004_exact, ← targetGroup005_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0054

end FiniteTopology
