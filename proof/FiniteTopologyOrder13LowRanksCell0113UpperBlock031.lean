module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock031Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock031Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock031

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 19, 19, 27, 30], [6, 19, 19, 27, 31], [6, 19, 19, 28, 28], [6, 19, 19, 28, 29], [6, 19, 19, 28, 30], [6, 19, 19, 28, 31], [6, 19, 19, 29, 29], [6, 19, 19, 29, 30], [6, 19, 19, 29, 31], [6, 19, 19, 30, 30], [6, 19, 19, 30, 31], [6, 19, 19, 31, 31], [6, 19, 21, 24, 24], [6, 19, 21, 24, 25], [6, 19, 21, 24, 26], [6, 19, 21, 24, 27], [6, 19, 21, 24, 30], [6, 19, 21, 24, 31], [6, 19, 21, 25, 25], [6, 19, 21, 25, 26]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock031

end FiniteTopology
