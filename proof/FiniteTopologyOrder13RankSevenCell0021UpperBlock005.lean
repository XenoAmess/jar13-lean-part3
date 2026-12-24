module

public import FiniteTopologyOrder13RankSevenCell0021UpperBlock005Check00
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock005Check01
public import FiniteTopologyOrder13RankSevenCell0021UpperBlock005Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenCell0021.UpperBlock005

open Order13RankSevenCell0021

def bottomRoster : List Rows := [[28, 103, 127], [28, 111, 119], [28, 111, 127], [28, 127, 127], [36, 123, 127], [36, 127, 127], [44, 115, 127], [44, 119, 123], [44, 119, 127], [44, 127, 127], [60, 99, 127], [60, 103, 123], [60, 103, 127], [60, 111, 119], [60, 111, 127], [60, 127, 127], [96, 127, 127], [99, 124, 127], [99, 125, 126], [99, 125, 127]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 3 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13RankSevenCell0021.UpperBlock005

end FiniteTopology
