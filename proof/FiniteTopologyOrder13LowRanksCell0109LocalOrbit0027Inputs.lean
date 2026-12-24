module

public import FiniteTopologyOrder13LowRanksCell0109LocalOrbit0027WitnessTargetGroup000

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0109.LocalOrbit0027

open Order13LowRanksCell0109

def bottom : Rows := [3, 7, 25, 31]
def record : WeightedOrbitCertificate := ⟨[3, 7, 25, 31], #[1, 0, 0, 2, 0, 1, 1, 3, 0, 1, 0, 3, 0, 2, 1, 4, 0, 1, 0, 3, 0, 2, 1, 4, 1, 2, 1, 4, 1, 3, 2, 5], 5, [0, 1, 2, 3, 4, 5], [(0, [20, 18, 12, 10]), (1, [28, 26, 24, 22, 17, 14, 9, 6, 5]), (2, [30, 25, 21, 13, 3]), (3, [29, 19, 11, 7]), (4, [27, 23, 15]), (5, [31])], []⟩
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


end Order13LowRanksCell0109.LocalOrbit0027

end FiniteTopology
