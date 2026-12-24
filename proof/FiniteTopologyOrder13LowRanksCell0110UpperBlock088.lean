module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock088Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock088Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock088

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[7, 11, 28, 29, 30], [7, 11, 28, 29, 31], [7, 11, 28, 31, 31], [7, 11, 29, 29, 29], [7, 11, 29, 29, 30], [7, 11, 29, 29, 31], [7, 11, 29, 30, 31], [7, 11, 29, 31, 31], [7, 11, 31, 31, 31], [7, 15, 15, 23, 23], [7, 15, 15, 23, 25], [7, 15, 15, 23, 27], [7, 15, 15, 23, 31], [7, 15, 15, 25, 27], [7, 15, 15, 25, 30], [7, 15, 15, 25, 31], [7, 15, 15, 27, 27], [7, 15, 15, 27, 29], [7, 15, 15, 27, 31], [7, 15, 15, 31, 31]]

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

end Order13LowRanksCell0110.UpperBlock088

end FiniteTopology
