module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock053StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock053StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock053Static

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[14, 14, 14, 31, 31], [14, 14, 18, 19, 19], [14, 14, 18, 19, 21], [14, 14, 18, 19, 23], [14, 14, 18, 19, 29], [14, 14, 18, 19, 31], [14, 14, 18, 21, 21], [14, 14, 18, 21, 23], [14, 14, 18, 21, 25], [14, 14, 18, 21, 27], [14, 14, 18, 21, 29], [14, 14, 18, 21, 31], [14, 14, 18, 23, 23], [14, 14, 18, 23, 27], [14, 14, 18, 23, 29], [14, 14, 18, 23, 31], [14, 14, 18, 29, 29], [14, 14, 18, 29, 31], [14, 14, 18, 31, 31], [14, 14, 19, 19, 19]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock053Static

end FiniteTopology
