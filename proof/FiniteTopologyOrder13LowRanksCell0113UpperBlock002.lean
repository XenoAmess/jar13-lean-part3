module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock002Check00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock002Check01
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock002Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock002

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[6, 6, 14, 27, 29], [6, 6, 14, 27, 31], [6, 6, 14, 31, 31], [6, 6, 18, 25, 25], [6, 6, 18, 25, 27], [6, 6, 18, 25, 29], [6, 6, 18, 25, 31], [6, 6, 18, 27, 27], [6, 6, 18, 27, 29], [6, 6, 18, 27, 31], [6, 6, 18, 29, 29], [6, 6, 18, 29, 31], [6, 6, 18, 31, 31], [6, 6, 19, 24, 25], [6, 6, 19, 24, 27], [6, 6, 19, 24, 29], [6, 6, 19, 24, 31], [6, 6, 19, 25, 25], [6, 6, 19, 25, 26], [6, 6, 19, 25, 27]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock002

end FiniteTopology
