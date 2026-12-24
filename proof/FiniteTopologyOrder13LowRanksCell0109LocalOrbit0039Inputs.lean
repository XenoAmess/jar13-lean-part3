module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup000
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup001
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup002
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup003
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup004
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup005
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup006
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup007
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup008
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup009
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup010
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup011
public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0039WitnessTargetGroup012

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0039

open Order13LowRanksCell0109

def bottom : Rows := [3, 12, 21, 27]
def record : WeightedOrbitCertificate := ⟨[3, 12, 21, 27], #[1, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 0, 1, 0, 2, 1, 2, 1, 3], 3, [-1, 0, 1, 2, 3], [(-1, [6]), (0, [26, 24, 22, 20, 18, 14, 12, 10, 9, 5]), (1, [30, 28, 25, 21, 17, 13, 11, 7, 3]), (2, [29, 27, 23, 19, 15]), (3, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000 ++ witnessGroup001 ++ witnessGroup002 ++ witnessGroup003 ++ witnessGroup004 ++ witnessGroup005 ++ witnessGroup006 ++ witnessGroup007 ++ witnessGroup008 ++ witnessGroup009 ++ witnessGroup010 ++ witnessGroup011 ++ witnessGroup012
def targets : Array Rows := (targetGroup000 ++ targetGroup001 ++ targetGroup002 ++ targetGroup003 ++ targetGroup004 ++ targetGroup005 ++ targetGroup006 ++ targetGroup007 ++ targetGroup008 ++ targetGroup009 ++ targetGroup010 ++ targetGroup011 ++ targetGroup012).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, witnessGroup001_checked, witnessGroup002_checked, witnessGroup003_checked, witnessGroup004_checked, witnessGroup005_checked, witnessGroup006_checked, witnessGroup007_checked, witnessGroup008_checked, witnessGroup009_checked, witnessGroup010_checked, witnessGroup011_checked, witnessGroup012_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact, ← targetGroup001_exact, ← targetGroup002_exact, ← targetGroup003_exact, ← targetGroup004_exact, ← targetGroup005_exact, ← targetGroup006_exact, ← targetGroup007_exact, ← targetGroup008_exact, ← targetGroup009_exact, ← targetGroup010_exact, ← targetGroup011_exact, ← targetGroup012_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0039

end FiniteTopology
