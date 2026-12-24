module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check00
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check01
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check02
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check03
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check04
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check05
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock002Check06

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlock002

open Order13RankSevenCell0005

def bottomRoster : List Rows := [[103, 123, 125], [103, 123, 127], [103, 127, 127], [111, 119, 123], [111, 119, 127], [111, 127, 127], [127, 127, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, upperPart05_checked, upperPart06_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0005.UpperBlock002

end FiniteTopology
