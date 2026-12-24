module

public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck00
public import FiniteTopologyOrder13RankSevenCell0081UpperBlock004StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0081.UpperBlock004Static

open Order13RankSevenCell0081

def bottomRoster : List Rows := [[115, 124, 127], [115, 125, 126], [115, 125, 127], [115, 126, 127], [115, 127, 127], [116, 123, 127], [116, 127, 127], [117, 122, 127], [117, 123, 126], [117, 123, 127], [117, 126, 127], [117, 127, 127], [118, 123, 125], [118, 123, 127], [118, 125, 127], [118, 127, 127], [119, 123, 124], [119, 123, 125], [119, 123, 126], [119, 123, 127]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0081.UpperBlock004Static

end FiniteTopology
