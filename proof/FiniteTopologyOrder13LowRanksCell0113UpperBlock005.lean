module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock005Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock005Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock005

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 6, 23, 27, 31], [6, 6, 23, 30, 31], [6, 6, 23, 31, 31], [6, 6, 24, 25, 25], [6, 6, 24, 25, 27], [6, 6, 24, 25, 31], [6, 6, 24, 27, 27], [6, 6, 24, 27, 29], [6, 6, 24, 27, 31], [6, 6, 24, 31, 31], [6, 6, 25, 25, 25], [6, 6, 25, 25, 26], [6, 6, 25, 25, 27], [6, 6, 25, 25, 30], [6, 6, 25, 25, 31], [6, 6, 25, 26, 27], [6, 6, 25, 26, 29], [6, 6, 25, 26, 31], [6, 6, 25, 27, 27], [6, 6, 25, 27, 29]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock005

end FiniteTopology
