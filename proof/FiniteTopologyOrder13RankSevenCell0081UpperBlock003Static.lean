module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock003StaticCheck00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock003StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock003Static

open Order13RankSevenCell0081

def bottomRoster : List Rows := [[102, 123, 125], [102, 123, 127], [102, 125, 127], [102, 127, 127], [108, 115, 127], [108, 119, 123], [108, 119, 127], [108, 127, 127], [110, 115, 125], [110, 115, 127], [110, 117, 123], [110, 117, 127], [110, 119, 123], [110, 119, 125], [110, 119, 127], [110, 125, 127], [110, 127, 127], [112, 127, 127], [114, 125, 127], [114, 127, 127]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0081.UpperBlock003Static

end FiniteTopology
