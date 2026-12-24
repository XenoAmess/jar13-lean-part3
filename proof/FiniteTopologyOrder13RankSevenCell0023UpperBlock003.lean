module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock003Check00
public import FiniteTopologyOrder13RankSevenCell0023UpperBlock003Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock003

open Order13RankSevenCell0023

def bottomRoster : List Rows := [[107, 116, 127], [107, 117, 126], [107, 117, 127], [107, 119, 124], [107, 119, 125], [107, 119, 127], [107, 124, 127], [107, 125, 126], [107, 125, 127], [107, 127, 127], [108, 119, 123], [108, 119, 127], [108, 123, 127], [108, 127, 127], [109, 118, 123], [109, 118, 127], [109, 119, 122], [109, 119, 123], [109, 119, 126], [109, 119, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0023.UpperBlock003

end FiniteTopology
