module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0052WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0052

open Order13LowRanksCell0109

def bottom : Rows := [3, 13, 22, 31]
def record : WeightedOrbitCertificate := ⟨[3, 13, 22, 31], #[1, 0, 0, 1, 0, 1, 1, 3, 0, 1, 0, 2, 1, 2, 2, 4, 0, 0, 1, 2, 1, 2, 2, 4, 0, 1, 1, 3, 2, 3, 3, 5], 5, [0, 1, 2, 3, 4, 5], [(0, [24, 17, 10]), (1, [26, 25, 20, 18, 12, 9, 6, 5, 3]), (2, [28, 22, 21, 19, 14, 13, 11]), (3, [30, 29, 27, 7]), (4, [23, 15]), (5, [31])], []⟩
def witnessBank : List (Rows × WeakIncidenceCertificate) := witnessGroup000
def targets : Array Rows := (targetGroup000).toArray

theorem witnessesChecked : witnessBank.all (fun item =>
    checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessGroup000_checked, Bool.true_and]

theorem inputsChecked : checkWeightOrbitInputs middle options euler record = true := by
  decide +kernel

#print axioms witnessesChecked
#print axioms inputsChecked
theorem targetsExact : targets = (witnessBank.map Prod.fst).toArray := by
  simp only [targets, witnessBank, List.map_append, ← targetGroup000_exact]

#print axioms targetsExact


end Order13LowRanksCell0109.LocalOrbit0052

end FiniteTopology
