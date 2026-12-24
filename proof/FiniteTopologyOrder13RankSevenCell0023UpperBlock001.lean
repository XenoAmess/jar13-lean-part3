module

public import FiniteTopologyOrder13RankSevenCell0023UpperBlock001Check00
public import FiniteTopologyOrder13RankSevenCell0023UpperBlock001Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0023.UpperBlock001

open Order13RankSevenCell0023

def bottomRoster : List Rows := [[88, 127, 127], [92, 99, 127], [92, 103, 123], [92, 103, 127], [92, 107, 119], [92, 107, 127], [92, 111, 119], [92, 111, 123], [92, 111, 127], [92, 123, 127], [92, 127, 127], [96, 127, 127], [99, 124, 127], [99, 125, 126], [99, 125, 127], [99, 127, 127], [100, 123, 127], [100, 127, 127], [101, 122, 127], [101, 123, 126]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0023.UpperBlock001

end FiniteTopology
