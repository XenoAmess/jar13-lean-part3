module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock021Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock021Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock021

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[53, 55, 59, 59], [53, 55, 59, 60], [53, 55, 59, 61], [53, 55, 59, 62], [53, 55, 59, 63], [53, 55, 60, 62], [53, 55, 60, 63], [53, 55, 61, 62], [53, 55, 61, 63], [53, 55, 62, 62], [53, 55, 62, 63], [53, 55, 63, 63], [53, 56, 58, 63], [53, 56, 59, 62], [53, 56, 59, 63], [53, 56, 62, 63], [53, 56, 63, 63], [53, 57, 58, 62], [53, 57, 58, 63], [53, 57, 59, 62]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock021

end FiniteTopology
