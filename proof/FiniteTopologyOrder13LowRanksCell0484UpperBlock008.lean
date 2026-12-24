module

public import FiniteTopologyOrder13LowRanksCell0484UpperBlock008Check00
public import FiniteTopologyOrder13LowRanksCell0484UpperBlock008Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0484.UpperBlock008

open Order13LowRanksCell0484

def bottomRoster : List Rows := [[28, 28, 59, 59], [28, 28, 59, 63], [28, 28, 63, 63], [28, 44, 59, 59], [28, 44, 59, 63], [28, 44, 63, 63], [28, 56, 59, 63], [28, 56, 63, 63], [28, 59, 59, 60]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0484.UpperBlock008

end FiniteTopology
