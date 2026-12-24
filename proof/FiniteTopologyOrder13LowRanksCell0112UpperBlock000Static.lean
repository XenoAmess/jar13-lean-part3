module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock000StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock000StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock000Static

open Order13LowRanksCell0112

def bottomRoster : List Rows := [[6, 6, 25, 25], [6, 6, 25, 27], [6, 6, 25, 31], [6, 6, 27, 27], [6, 6, 27, 29], [6, 6, 27, 31], [6, 6, 31, 31], [6, 10, 19, 29], [6, 10, 19, 31], [6, 10, 21, 25], [6, 10, 21, 27], [6, 10, 21, 29], [6, 10, 21, 31], [6, 10, 23, 27], [6, 10, 23, 29], [6, 10, 23, 31], [6, 10, 29, 29], [6, 10, 29, 31], [6, 10, 31, 31], [6, 14, 19, 25]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0112.UpperBlock000Static

end FiniteTopology
