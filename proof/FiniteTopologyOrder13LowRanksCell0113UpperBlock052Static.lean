module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock052StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock052StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock052Static

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 27, 27, 30, 30], [6, 27, 27, 30, 31], [6, 27, 27, 31, 31], [6, 27, 29, 30, 30], [6, 27, 29, 30, 31], [6, 27, 29, 31, 31], [6, 27, 30, 30, 31], [6, 27, 30, 31, 31], [6, 27, 31, 31, 31], [6, 30, 30, 31, 31], [6, 30, 31, 31, 31], [6, 31, 31, 31, 31], [14, 14, 14, 19, 19], [14, 14, 14, 19, 21], [14, 14, 14, 19, 23], [14, 14, 14, 19, 29], [14, 14, 14, 19, 31], [14, 14, 14, 23, 23], [14, 14, 14, 23, 27], [14, 14, 14, 23, 31]]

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

end Order13LowRanksCell0113.UpperBlock052Static

end FiniteTopology
