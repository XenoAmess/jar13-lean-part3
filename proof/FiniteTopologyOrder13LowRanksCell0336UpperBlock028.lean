module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock028Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock028Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock028

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[57, 58, 63, 63], [57, 59, 60, 62], [57, 59, 60, 63], [57, 59, 61, 62], [57, 59, 61, 63], [57, 59, 62, 62], [57, 59, 62, 63], [57, 59, 63, 63], [57, 60, 62, 63], [57, 60, 63, 63], [57, 61, 62, 62], [57, 61, 62, 63], [57, 61, 63, 63], [57, 62, 62, 63], [57, 62, 63, 63], [57, 63, 63, 63], [59, 59, 60, 60], [59, 59, 60, 61], [59, 59, 60, 63], [59, 59, 61, 61]]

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

end Order13LowRanksCell0336.UpperBlock028

end FiniteTopology
