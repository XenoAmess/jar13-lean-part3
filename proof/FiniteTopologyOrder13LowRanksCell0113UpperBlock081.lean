module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock081Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock081Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock081

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[18, 20, 30, 31, 31], [18, 20, 31, 31, 31], [18, 21, 21, 25, 26], [18, 21, 21, 25, 27], [18, 21, 21, 25, 30], [18, 21, 21, 25, 31], [18, 21, 21, 26, 26], [18, 21, 21, 26, 27], [18, 21, 21, 26, 28], [18, 21, 21, 26, 29], [18, 21, 21, 26, 30], [18, 21, 21, 26, 31], [18, 21, 21, 27, 27], [18, 21, 21, 27, 28], [18, 21, 21, 27, 29], [18, 21, 21, 27, 30], [18, 21, 21, 27, 31], [18, 21, 21, 28, 30], [18, 21, 21, 28, 31], [18, 21, 21, 29, 30]]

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

end Order13LowRanksCell0113.UpperBlock081

end FiniteTopology
