module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock002Check00
public import FiniteTopologyOrder13RankSevenCell0023UpperBlock002Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock002

open Order13RankSevenCell0023

def bottomRoster : List Rows := [[101, 123, 127], [101, 126, 127], [101, 127, 127], [103, 120, 127], [103, 121, 126], [103, 121, 127], [103, 123, 124], [103, 123, 125], [103, 123, 127], [103, 124, 127], [103, 125, 126], [103, 125, 127], [103, 127, 127], [104, 119, 127], [104, 127, 127], [105, 118, 127], [105, 119, 126], [105, 119, 127], [105, 126, 127], [105, 127, 127]]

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

end Order13RankSevenCell0023.UpperBlock002

end FiniteTopology
