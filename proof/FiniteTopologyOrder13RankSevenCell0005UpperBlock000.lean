module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check00
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check01
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check02
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check03
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check04
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check05
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check06
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check07
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check08
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check09
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check10
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check11
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check12
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check13
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check14
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check15
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check16
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check17
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check18
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock000Check19

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlock000

open Order13RankSevenCell0005

def bottomRoster : List Rows := [[67, 124, 127], [67, 125, 126], [67, 125, 127], [67, 127, 127], [71, 120, 127], [71, 121, 126], [71, 121, 127], [71, 123, 125], [71, 123, 127], [71, 127, 127], [79, 112, 127], [79, 113, 126], [79, 113, 127], [79, 115, 124], [79, 115, 125], [79, 115, 127], [79, 119, 123], [79, 119, 127], [79, 127, 127], [95, 96, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkWeightedOrbitCertificate 13 3 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, upperPart05_checked, upperPart06_checked, upperPart07_checked, upperPart08_checked, upperPart09_checked, upperPart10_checked, upperPart11_checked, upperPart12_checked, upperPart13_checked, upperPart14_checked, upperPart15_checked, upperPart16_checked, upperPart17_checked, upperPart18_checked, upperPart19_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0005.UpperBlock000

end FiniteTopology
