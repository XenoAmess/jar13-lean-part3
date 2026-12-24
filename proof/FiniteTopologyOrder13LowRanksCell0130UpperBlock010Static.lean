module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlock010StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock010StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlock010Static

open Order13LowRanksCell0130

def bottomRoster : List Rows := [[27, 29, 29, 30], [27, 29, 29, 31], [27, 29, 30, 30], [27, 29, 30, 31], [27, 29, 31, 31], [27, 30, 30, 31], [27, 30, 31, 31], [27, 31, 31, 31], [28, 28, 31, 31], [28, 29, 30, 31], [28, 29, 31, 31], [28, 30, 31, 31], [28, 31, 31, 31], [29, 29, 30, 30], [29, 29, 30, 31], [29, 29, 31, 31], [29, 30, 30, 31], [29, 30, 31, 31], [29, 31, 31, 31], [30, 30, 31, 31]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0130.UpperBlock010Static

end FiniteTopology
