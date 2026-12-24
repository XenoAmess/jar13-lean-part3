module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock057Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock057Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock057

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[14, 18, 18, 31, 31], [14, 18, 19, 19, 28], [14, 18, 19, 19, 29], [14, 18, 19, 19, 30], [14, 18, 19, 19, 31], [14, 18, 19, 20, 25], [14, 18, 19, 20, 27], [14, 18, 19, 20, 29], [14, 18, 19, 20, 31], [14, 18, 19, 21, 25], [14, 18, 19, 21, 26], [14, 18, 19, 21, 27], [14, 18, 19, 21, 28], [14, 18, 19, 21, 29], [14, 18, 19, 21, 30], [14, 18, 19, 21, 31], [14, 18, 19, 22, 27], [14, 18, 19, 22, 29], [14, 18, 19, 22, 31], [14, 18, 19, 23, 27]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock057

end FiniteTopology
