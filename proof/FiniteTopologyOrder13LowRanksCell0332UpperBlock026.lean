module

public import FiniteTopologyOrder13LowRanksCell0332UpperBlock026Check00
public import FiniteTopologyOrder13LowRanksCell0332UpperBlock026Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0332.UpperBlock026

open Order13LowRanksCell0332

def bottomRoster : List Rows := [[28, 55, 55, 63], [28, 55, 59, 60], [28, 55, 59, 61], [28, 55, 59, 63], [28, 55, 60, 63], [28, 55, 61, 62], [28, 55, 61, 63], [28, 55, 63, 63], [28, 60, 63, 63], [28, 61, 62, 63], [28, 61, 63, 63], [28, 63, 63, 63], [48, 48, 63, 63], [48, 51, 60, 63], [48, 51, 61, 62], [48, 51, 61, 63], [48, 51, 63, 63], [48, 52, 59, 63], [48, 52, 63, 63], [48, 53, 58, 63]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0332.UpperBlock026

end FiniteTopology
