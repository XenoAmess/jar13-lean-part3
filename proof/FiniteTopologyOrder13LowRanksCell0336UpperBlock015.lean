module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock015Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock015Check01
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock015Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock015

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[51, 55, 57, 61], [51, 55, 57, 62], [51, 55, 57, 63], [51, 55, 59, 60], [51, 55, 59, 61], [51, 55, 59, 63], [51, 55, 60, 60], [51, 55, 60, 61], [51, 55, 60, 63], [51, 55, 61, 61], [51, 55, 61, 62], [51, 55, 61, 63], [51, 55, 63, 63], [51, 56, 60, 63], [51, 56, 61, 62], [51, 56, 61, 63], [51, 56, 63, 63], [51, 57, 60, 62], [51, 57, 60, 63], [51, 57, 61, 62]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock015

end FiniteTopology
