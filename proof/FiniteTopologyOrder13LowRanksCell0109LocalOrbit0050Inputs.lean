module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin005
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin006
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0050WitnessJoin007

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0050

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 22, 28]
def record : WeightedOrbitCertificate := ⟨[3, 13, 22, 28], #[1, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 1, 1, 1, 2, 0, -1, 0, 0, 1, 1, 1, 2, 0, 0, 0, 1, 2, 2, 2, 3], 3, [-1, 0, 1, 2, 3], [(-1, [17, 10]), (0, [26, 25, 24, 19, 18, 11, 9, 6, 5, 3]), (1, [27, 22, 21, 20, 14, 13, 12, 7]), (2, [30, 29, 28, 23, 15]), (3, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001 ++ witnessGroup002 ++ witnessGroup003 ++ witnessGroup004 ++ witnessGroup005 ++ witnessGroup006 ++ witnessGroup007
def targets : Array Rows := (targetGroup000 ++ targetGroup001 ++ targetGroup002 ++ targetGroup003 ++ targetGroup004 ++ targetGroup005 ++ targetGroup006 ++ targetGroup007).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, witnessGroup002_checked, witnessGroup003_checked, witnessGroup004_checked, witnessGroup005_checked, witnessGroup006_checked, witnessGroup007_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact, ← targetGroup002_exact, ← targetGroup003_exact, ← targetGroup004_exact, ← targetGroup005_exact, ← targetGroup006_exact, ← targetGroup007_exact]

#print axioms targetsExact

end Order13LowRanksCell0109.LocalOrbit0050

end FiniteTopology
