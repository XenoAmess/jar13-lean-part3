module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock032Check00
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock032Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock032

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[23, 23, 27, 31], [23, 23, 28, 28], [23, 23, 28, 29], [23, 23, 28, 31], [23, 23, 29, 29], [23, 23, 29, 30], [23, 23, 29, 31], [23, 23, 31, 31], [23, 27, 28, 28], [23, 27, 28, 29], [23, 27, 28, 31], [23, 27, 29, 29], [23, 27, 29, 30], [23, 27, 29, 31], [23, 27, 31, 31], [23, 28, 28, 31], [23, 28, 29, 30], [23, 28, 29, 31], [23, 28, 31, 31], [23, 29, 29, 30]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock032

end FiniteTopology
