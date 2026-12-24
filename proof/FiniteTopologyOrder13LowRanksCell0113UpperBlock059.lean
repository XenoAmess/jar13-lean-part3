module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock059Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock059Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock059

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[14, 18, 20, 31, 31], [14, 18, 21, 21, 25], [14, 18, 21, 21, 26], [14, 18, 21, 21, 27], [14, 18, 21, 21, 28], [14, 18, 21, 21, 29], [14, 18, 21, 21, 30], [14, 18, 21, 21, 31], [14, 18, 21, 22, 25], [14, 18, 21, 22, 27], [14, 18, 21, 22, 29], [14, 18, 21, 22, 31], [14, 18, 21, 23, 25], [14, 18, 21, 23, 26], [14, 18, 21, 23, 27], [14, 18, 21, 23, 28], [14, 18, 21, 23, 29], [14, 18, 21, 23, 30], [14, 18, 21, 23, 31], [14, 18, 21, 25, 28]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock059

end FiniteTopology
