module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock078Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock078Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock078

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[3, 15, 15, 23, 23], [3, 15, 15, 23, 27], [3, 15, 15, 23, 28], [3, 15, 15, 23, 29], [3, 15, 15, 23, 31], [3, 15, 15, 28, 28], [3, 15, 15, 28, 29], [3, 15, 15, 28, 31], [3, 15, 15, 29, 29], [3, 15, 15, 29, 30], [3, 15, 15, 29, 31], [3, 15, 15, 31, 31], [3, 15, 23, 27, 28], [3, 15, 23, 27, 29], [3, 15, 23, 27, 31], [3, 15, 23, 28, 28], [3, 15, 23, 28, 29], [3, 15, 23, 28, 31], [3, 15, 23, 29, 29], [3, 15, 23, 29, 30]]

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

end Order13LowRanksCell0110.UpperBlock078

end FiniteTopology
