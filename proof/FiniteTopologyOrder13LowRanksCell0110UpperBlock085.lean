module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock085Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock085Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock085

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[7, 11, 13, 23, 30], [7, 11, 13, 23, 31], [7, 11, 13, 30, 30], [7, 11, 13, 30, 31], [7, 11, 13, 31, 31], [7, 11, 15, 19, 23], [7, 11, 15, 19, 28], [7, 11, 15, 19, 29], [7, 11, 15, 19, 31], [7, 11, 15, 21, 23], [7, 11, 15, 21, 25], [7, 11, 15, 21, 26], [7, 11, 15, 21, 27], [7, 11, 15, 21, 28], [7, 11, 15, 21, 29], [7, 11, 15, 21, 30], [7, 11, 15, 21, 31], [7, 11, 15, 23, 23], [7, 11, 15, 23, 27], [7, 11, 15, 23, 28]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0110.UpperBlock085

end FiniteTopology
