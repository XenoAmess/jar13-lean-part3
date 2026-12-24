module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock046StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock046StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock046Static

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 23, 25, 30, 31], [6, 23, 25, 31, 31], [6, 23, 26, 26, 27], [6, 23, 26, 26, 29], [6, 23, 26, 26, 31], [6, 23, 26, 27, 27], [6, 23, 26, 27, 28], [6, 23, 26, 27, 29], [6, 23, 26, 27, 30], [6, 23, 26, 27, 31], [6, 23, 26, 28, 31], [6, 23, 26, 29, 29], [6, 23, 26, 29, 30], [6, 23, 26, 29, 31], [6, 23, 26, 30, 31], [6, 23, 26, 31, 31], [6, 23, 27, 27, 27], [6, 23, 27, 27, 29], [6, 23, 27, 27, 30], [6, 23, 27, 27, 31]]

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

end Order13LowRanksCell0113.UpperBlock046Static

end FiniteTopology
