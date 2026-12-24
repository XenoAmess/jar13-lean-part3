module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock004Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock004Check01
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock004Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock004

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[40, 51, 53, 62], [40, 51, 53, 63], [40, 51, 55, 60], [40, 51, 55, 61], [40, 51, 55, 63], [40, 51, 60, 63], [40, 51, 61, 62], [40, 51, 61, 63], [40, 51, 63, 63], [40, 52, 55, 59], [40, 52, 55, 63], [40, 52, 59, 63], [40, 52, 63, 63], [40, 53, 54, 59], [40, 53, 54, 63], [40, 53, 55, 58], [40, 53, 55, 59], [40, 53, 55, 62], [40, 53, 55, 63], [40, 53, 58, 63]]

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

end Order13LowRanksCell0336.UpperBlock004

end FiniteTopology
