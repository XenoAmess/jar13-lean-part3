module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock087Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock087Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock087

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[18, 22, 22, 27, 31], [18, 22, 22, 29, 29], [18, 22, 22, 29, 31], [18, 22, 22, 31, 31], [18, 22, 23, 26, 27], [18, 22, 23, 26, 29], [18, 22, 23, 26, 31], [18, 22, 23, 27, 27], [18, 22, 23, 27, 28], [18, 22, 23, 27, 29], [18, 22, 23, 27, 30], [18, 22, 23, 27, 31], [18, 22, 23, 28, 29], [18, 22, 23, 28, 31], [18, 22, 23, 29, 29], [18, 22, 23, 29, 30], [18, 22, 23, 29, 31], [18, 22, 23, 30, 31], [18, 22, 23, 31, 31], [18, 22, 26, 29, 29]]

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

end Order13LowRanksCell0113.UpperBlock087

end FiniteTopology
