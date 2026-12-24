module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock018Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock018Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock018

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 14, 19, 23, 27], [6, 14, 19, 23, 28], [6, 14, 19, 23, 29], [6, 14, 19, 23, 30], [6, 14, 19, 23, 31], [6, 14, 19, 24, 25], [6, 14, 19, 24, 27], [6, 14, 19, 24, 29], [6, 14, 19, 24, 31], [6, 14, 19, 25, 25], [6, 14, 19, 25, 26], [6, 14, 19, 25, 27], [6, 14, 19, 25, 28], [6, 14, 19, 25, 29], [6, 14, 19, 25, 30], [6, 14, 19, 25, 31], [6, 14, 19, 26, 27], [6, 14, 19, 26, 29], [6, 14, 19, 26, 31], [6, 14, 19, 27, 27]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock018

end FiniteTopology
