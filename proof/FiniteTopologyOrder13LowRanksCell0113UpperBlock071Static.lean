module

public import FiniteTopologyOrder13LowRanksCell0113UpperBlock071StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0113UpperBlock071StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0113.UpperBlock071Static

open Order13LowRanksCell0113

def bottomRoster : List Rows := [[14, 31, 31, 31, 31], [18, 18, 18, 29, 29], [18, 18, 18, 29, 31], [18, 18, 18, 31, 31], [18, 18, 19, 28, 29], [18, 18, 19, 28, 31], [18, 18, 19, 29, 29], [18, 18, 19, 29, 30], [18, 18, 19, 29, 31], [18, 18, 19, 30, 31], [18, 18, 19, 31, 31], [18, 18, 20, 25, 29], [18, 18, 20, 25, 31], [18, 18, 20, 27, 29], [18, 18, 20, 27, 31], [18, 18, 20, 29, 29], [18, 18, 20, 29, 31], [18, 18, 20, 31, 31], [18, 18, 21, 25, 28], [18, 18, 21, 25, 29]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 5 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0113.UpperBlock071Static

end FiniteTopology
