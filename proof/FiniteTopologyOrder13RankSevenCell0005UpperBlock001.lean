module

public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check00
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check01
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check02
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check03
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check04
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check05
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check06
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check07
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check08
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check09
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check10
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check11
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check12
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check13
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check14
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check15
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check16
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check17
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check18
public import FiniteTopologyOrder13RankSevenCell0005UpperBlock001Check19

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0005.UpperBlock001

open Order13RankSevenCell0005

def bottomRoster : List Rows := [[95, 97, 126], [95, 97, 127], [95, 99, 124], [95, 99, 125], [95, 99, 127], [95, 103, 121], [95, 103, 123], [95, 103, 127], [95, 111, 119], [95, 111, 127], [95, 127, 127], [96, 127, 127], [97, 126, 127], [97, 127, 127], [99, 124, 127], [99, 125, 126], [99, 125, 127], [99, 127, 127], [103, 121, 126], [103, 121, 127]]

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

end Order13RankSevenCell0005.UpperBlock001

end FiniteTopology
