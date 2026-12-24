module

public import FiniteTopologyOrder13LowRanksCell0124UpperBlock020StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock020StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0124UpperBlock020StaticCheck02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0124.UpperBlock020Static

open Order13LowRanksCell0124

def bottomRoster : List Rows := [[10, 29, 29, 30], [10, 29, 29, 31], [10, 29, 30, 31], [10, 29, 31, 31], [10, 30, 31, 31], [10, 31, 31, 31], [14, 14, 27, 27], [14, 14, 27, 29], [14, 14, 27, 31], [14, 14, 31, 31], [14, 22, 27, 27]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0124.UpperBlock020Static

end FiniteTopology
