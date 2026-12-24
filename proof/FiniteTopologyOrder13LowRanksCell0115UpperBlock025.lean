module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock025Check00
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock025Check01
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock025Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock025

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[20, 23, 25, 27], [20, 23, 25, 30], [20, 23, 25, 31], [20, 23, 27, 27], [20, 23, 27, 28], [20, 23, 27, 29], [20, 23, 27, 31], [20, 23, 28, 31], [20, 23, 29, 30], [20, 23, 29, 31], [20, 23, 31, 31], [20, 24, 31, 31], [20, 25, 26, 31], [20, 25, 27, 30], [20, 25, 27, 31], [20, 25, 30, 31], [20, 25, 31, 31], [20, 27, 27, 28], [20, 27, 27, 29], [20, 27, 27, 31]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock025

end FiniteTopology
