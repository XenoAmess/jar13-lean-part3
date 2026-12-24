module

public import FiniteTopologyOrder13LowRanksCell0332UpperBlock019Check00
public import FiniteTopologyOrder13LowRanksCell0332UpperBlock019Check01
public import FiniteTopologyOrder13LowRanksCell0332UpperBlock019Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0332.UpperBlock019

open Order13LowRanksCell0332

def bottomRoster : List Rows := [[20, 51, 61, 63], [20, 51, 63, 63], [20, 52, 59, 59], [20, 52, 59, 63], [20, 52, 63, 63], [20, 53, 58, 59], [20, 53, 58, 63], [20, 53, 59, 59], [20, 53, 59, 62], [20, 53, 59, 63], [20, 53, 62, 63], [20, 53, 63, 63], [20, 55, 56, 59], [20, 55, 56, 63]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0332.UpperBlock019

end FiniteTopology
