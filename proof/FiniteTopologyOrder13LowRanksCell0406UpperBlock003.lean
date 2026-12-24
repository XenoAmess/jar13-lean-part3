module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock003Check00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock003Check01
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock003Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock003

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[12, 52, 59, 63], [12, 52, 63, 63], [12, 54, 59, 59], [12, 54, 59, 61], [12, 54, 59, 63], [12, 54, 61, 63], [12, 54, 63, 63], [12, 56, 59, 63], [12, 56, 63, 63], [12, 58, 59, 61], [12, 58, 59, 63], [12, 58, 61, 63], [12, 58, 63, 63], [12, 59, 59, 60]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0406.UpperBlock003

end FiniteTopology
