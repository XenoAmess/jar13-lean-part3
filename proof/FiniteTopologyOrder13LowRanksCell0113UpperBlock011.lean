module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock011Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock011Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock011

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 10, 20, 25, 31], [6, 10, 20, 27, 27], [6, 10, 20, 27, 29], [6, 10, 20, 27, 31], [6, 10, 20, 29, 29], [6, 10, 20, 29, 31], [6, 10, 20, 31, 31], [6, 10, 21, 21, 25], [6, 10, 21, 21, 26], [6, 10, 21, 21, 27], [6, 10, 21, 21, 28], [6, 10, 21, 21, 29], [6, 10, 21, 21, 30], [6, 10, 21, 21, 31], [6, 10, 21, 22, 25], [6, 10, 21, 22, 27], [6, 10, 21, 22, 29], [6, 10, 21, 22, 31], [6, 10, 21, 23, 25], [6, 10, 21, 23, 26]]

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

end Order13LowRanksCell0113.UpperBlock011

end FiniteTopology
