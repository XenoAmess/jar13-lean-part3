module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock015Check00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock015Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock015

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[56, 58, 61, 63], [56, 58, 63, 63], [56, 59, 60, 63], [56, 59, 61, 62], [56, 59, 61, 63], [56, 59, 62, 63], [56, 59, 63, 63], [56, 60, 63, 63], [56, 61, 62, 63], [56, 61, 63, 63], [56, 62, 63, 63], [56, 63, 63, 63], [58, 58, 61, 61], [58, 58, 61, 63], [58, 58, 63, 63], [58, 59, 60, 61], [58, 59, 60, 63], [58, 59, 61, 61], [58, 59, 61, 62], [58, 59, 61, 63]]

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

end Order13LowRanksCell0406.UpperBlock015

end FiniteTopology
