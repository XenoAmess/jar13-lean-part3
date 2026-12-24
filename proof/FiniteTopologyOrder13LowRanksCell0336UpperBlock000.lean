module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock000Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock000Check01
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock000Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock000

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[24, 24, 55, 55], [24, 24, 55, 63], [24, 24, 63, 63], [24, 40, 55, 55], [24, 40, 55, 63], [24, 40, 63, 63], [24, 44, 51, 55], [24, 44, 51, 63], [24, 44, 55, 55], [24, 44, 55, 59], [24, 44, 55, 63], [24, 44, 59, 63], [24, 44, 63, 63], [24, 48, 55, 63], [24, 48, 63, 63], [24, 51, 52, 63], [24, 51, 53, 62], [24, 51, 53, 63], [24, 51, 55, 60], [24, 51, 55, 61]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock000

end FiniteTopology
