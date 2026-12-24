module

public import FiniteTopologyOrder13LowRanksCell0350UpperBlock013Check00
public import FiniteTopologyOrder13LowRanksCell0350UpperBlock013Check01
public import FiniteTopologyOrder13LowRanksCell0350UpperBlock013Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0350.UpperBlock013

open Order13LowRanksCell0350

def bottomRoster : List Rows := [[57, 57, 63, 63], [57, 58, 60, 63], [57, 58, 61, 62], [57, 58, 61, 63], [57, 58, 63, 63], [57, 59, 61, 62], [57, 59, 61, 63], [57, 59, 62, 62], [57, 59, 62, 63], [57, 59, 63, 63], [57, 62, 62, 63], [57, 62, 63, 63], [57, 63, 63, 63], [59, 59, 61, 61], [59, 59, 61, 62], [59, 59, 61, 63], [59, 59, 63, 63], [59, 61, 62, 63], [59, 61, 63, 63], [59, 63, 63, 63]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0350.UpperBlock013

end FiniteTopology
