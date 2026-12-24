module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock006StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock006StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock006StaticCheck02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock006Static

open Order13LowRanksCell0124

def bottomRoster : List Rows := [[6, 26, 29, 31], [6, 26, 31, 31], [6, 27, 27, 29], [6, 27, 27, 30], [6, 27, 27, 31], [6, 27, 29, 30], [6, 27, 29, 31], [6, 27, 30, 31], [6, 27, 31, 31], [6, 30, 31, 31], [6, 31, 31, 31], [10, 10, 29, 29], [10, 10, 29, 31], [10, 10, 31, 31], [10, 12, 27, 29], [10, 12, 27, 31], [10, 12, 31, 31], [10, 14, 27, 29], [10, 14, 27, 31], [10, 14, 29, 29]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0124.UpperBlock006Static

end FiniteTopology
