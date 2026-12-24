module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock000Check00
public import FiniteTopologyOrder13RankSevenCell0023UpperBlock000Check01
public import FiniteTopologyOrder13RankSevenCell0023UpperBlock000Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock000

open Order13RankSevenCell0023

def bottomRoster : List Rows := [[24, 103, 127], [24, 111, 119], [24, 111, 127], [24, 127, 127], [40, 119, 127], [40, 127, 127], [56, 103, 127], [56, 111, 119], [56, 111, 127], [56, 127, 127], [72, 119, 127], [72, 127, 127], [76, 115, 127], [76, 119, 123], [76, 119, 127], [76, 123, 127], [76, 127, 127], [88, 103, 127], [88, 111, 119], [88, 111, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0023.UpperBlock000

end FiniteTopology
