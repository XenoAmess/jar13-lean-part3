module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock022Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock022Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock022

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[53, 57, 59, 63], [53, 57, 62, 62], [53, 57, 62, 63], [53, 57, 63, 63], [53, 58, 58, 61], [53, 58, 58, 63], [53, 58, 59, 60], [53, 58, 59, 61], [53, 58, 59, 62], [53, 58, 59, 63], [53, 58, 60, 63], [53, 58, 61, 62], [53, 58, 61, 63], [53, 58, 62, 63], [53, 58, 63, 63], [53, 59, 59, 60], [53, 59, 59, 61], [53, 59, 59, 62], [53, 59, 59, 63], [53, 59, 60, 62]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock022

end FiniteTopology
