module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock015Check00
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock015Check01
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock015Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock015

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[12, 21, 26, 31], [12, 21, 27, 27], [12, 21, 27, 30], [12, 21, 27, 31], [12, 21, 30, 31], [12, 21, 31, 31], [12, 23, 23, 27], [12, 23, 23, 28], [12, 23, 23, 29], [12, 23, 23, 31]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock015

end FiniteTopology
