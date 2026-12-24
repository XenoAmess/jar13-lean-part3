module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock011Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock011Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock011

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[44, 59, 61, 62], [44, 59, 61, 63], [44, 59, 63, 63], [44, 60, 63, 63], [44, 61, 62, 63], [44, 61, 63, 63], [44, 63, 63, 63], [48, 48, 63, 63], [48, 51, 60, 63], [48, 51, 61, 62], [48, 51, 61, 63], [48, 51, 63, 63], [48, 52, 59, 63], [48, 52, 63, 63], [48, 53, 58, 63], [48, 53, 59, 62], [48, 53, 59, 63], [48, 53, 62, 63], [48, 53, 63, 63], [48, 55, 56, 63]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock011

end FiniteTopology
