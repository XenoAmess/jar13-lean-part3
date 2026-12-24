module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock007Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock007

open Order13RankSevenCell0021

def bottomRoster : List Rows := [[103, 127, 127], [108, 119, 123], [108, 119, 127], [108, 127, 127], [109, 118, 123], [109, 118, 127], [109, 119, 123], [109, 119, 126], [109, 119, 127], [109, 126, 127], [109, 127, 127], [111, 119, 123], [111, 119, 124], [111, 119, 125], [111, 119, 127], [111, 124, 127], [111, 125, 126], [111, 125, 127], [111, 127, 127], [124, 127, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0021.UpperBlock007

end FiniteTopology
