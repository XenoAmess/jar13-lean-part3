module

public import FiniteTopologyOrder13LowRanksCell0110UpperBlock069Check00
public import FiniteTopologyOrder13LowRanksCell0110UpperBlock069Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0110.UpperBlock069

open Order13LowRanksCell0110

def bottomRoster : List Rows := [[3, 7, 31, 31, 31], [3, 12, 15, 21, 21], [3, 12, 15, 21, 22], [3, 12, 15, 21, 23], [3, 12, 15, 21, 26], [3, 12, 15, 21, 27], [3, 12, 15, 21, 31], [3, 12, 15, 23, 23], [3, 12, 15, 23, 27], [3, 12, 15, 23, 29], [3, 12, 15, 23, 31], [3, 12, 15, 31, 31], [3, 12, 21, 21, 26], [3, 12, 21, 21, 27], [3, 12, 21, 21, 31], [3, 12, 21, 22, 25], [3, 12, 21, 22, 27], [3, 12, 21, 22, 29], [3, 12, 21, 22, 31], [3, 12, 21, 23, 26]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0110.UpperBlock069

end FiniteTopology
