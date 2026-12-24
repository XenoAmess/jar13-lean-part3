module

public import FiniteTopologyOrder13LowRanksCell0127UpperBlock007StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0127UpperBlock007StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0127.UpperBlock007Static

open Order13LowRanksCell0127

def bottomRoster : List Rows := [[13, 26, 27, 29], [13, 26, 27, 30], [13, 26, 27, 31], [13, 26, 28, 31], [13, 26, 29, 30], [13, 26, 29, 31], [13, 26, 30, 31], [13, 26, 31, 31], [13, 27, 27, 28], [13, 27, 27, 29], [13, 27, 27, 30], [13, 27, 27, 31], [13, 27, 28, 30], [13, 27, 28, 31], [13, 27, 29, 30], [13, 27, 29, 31], [13, 27, 30, 30], [13, 27, 30, 31], [13, 27, 31, 31], [13, 28, 30, 31]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0127.UpperBlock007Static

end FiniteTopology
