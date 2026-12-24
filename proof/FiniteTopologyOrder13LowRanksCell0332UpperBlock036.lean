module

public import FiniteTopologyOrder13LowRanksCell0332UpperBlock036Check00
public import FiniteTopologyOrder13LowRanksCell0332UpperBlock036Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0332.UpperBlock036

open Order13LowRanksCell0332

def bottomRoster : List Rows := [[53, 57, 62, 62], [53, 57, 62, 63], [53, 57, 63, 63], [53, 58, 60, 63], [53, 58, 61, 62], [53, 58, 61, 63], [53, 58, 63, 63], [53, 59, 59, 60], [53, 59, 59, 61], [53, 59, 59, 62], [53, 59, 59, 63], [53, 59, 60, 62], [53, 59, 60, 63], [53, 59, 61, 62], [53, 59, 61, 63], [53, 59, 62, 62], [53, 59, 62, 63], [53, 59, 63, 63], [53, 60, 62, 63], [53, 60, 63, 63]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0332.UpperBlock036

end FiniteTopology
