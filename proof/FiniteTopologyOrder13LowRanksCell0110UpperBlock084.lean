module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock084Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock084Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock084

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[7, 7, 27, 27, 29], [7, 7, 27, 27, 31], [7, 7, 27, 29, 30], [7, 7, 27, 29, 31], [7, 7, 27, 31, 31], [7, 7, 31, 31, 31], [7, 11, 13, 19, 21], [7, 11, 13, 19, 22], [7, 11, 13, 19, 23], [7, 11, 13, 19, 28], [7, 11, 13, 19, 29], [7, 11, 13, 19, 30], [7, 11, 13, 19, 31], [7, 11, 13, 22, 23], [7, 11, 13, 22, 26], [7, 11, 13, 22, 27], [7, 11, 13, 22, 30], [7, 11, 13, 22, 31], [7, 11, 13, 23, 23], [7, 11, 13, 23, 27]]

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

end Order13LowRanksCell0110.UpperBlock084

end FiniteTopology
