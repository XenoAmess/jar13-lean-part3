module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock081Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock081Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock081

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[7, 7, 7, 31, 31], [7, 7, 11, 19, 25], [7, 7, 11, 19, 27], [7, 7, 11, 19, 28], [7, 7, 11, 19, 29], [7, 7, 11, 19, 31], [7, 7, 11, 21, 25], [7, 7, 11, 21, 26], [7, 7, 11, 21, 27], [7, 7, 11, 21, 30], [7, 7, 11, 21, 31], [7, 7, 11, 23, 25], [7, 7, 11, 23, 27], [7, 7, 11, 23, 28], [7, 7, 11, 23, 29], [7, 7, 11, 23, 31], [7, 7, 11, 25, 25], [7, 7, 11, 25, 26], [7, 7, 11, 25, 27], [7, 7, 11, 25, 28]]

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

end Order13LowRanksCell0110.UpperBlock081

end FiniteTopology
