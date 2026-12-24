module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock007Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock007Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock007

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 10, 12, 19, 19], [6, 10, 12, 19, 21], [6, 10, 12, 19, 23], [6, 10, 12, 19, 29], [6, 10, 12, 19, 31], [6, 10, 12, 23, 23], [6, 10, 12, 23, 27], [6, 10, 12, 23, 31], [6, 10, 12, 31, 31], [6, 10, 14, 19, 19], [6, 10, 14, 19, 21], [6, 10, 14, 19, 23], [6, 10, 14, 19, 29], [6, 10, 14, 19, 31], [6, 10, 14, 21, 21], [6, 10, 14, 21, 23], [6, 10, 14, 21, 25], [6, 10, 14, 21, 27], [6, 10, 14, 21, 29], [6, 10, 14, 21, 31]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock007

end FiniteTopology
