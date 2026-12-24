module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock105StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock105StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock105StaticCheck02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock105Static

open Order13LowRanksCell0112

def bottomRoster : List Rows := [[19, 23, 28, 29], [19, 23, 28, 30], [19, 23, 28, 31], [19, 23, 29, 29], [19, 23, 29, 30], [19, 23, 29, 31], [19, 23, 30, 30], [19, 23, 30, 31], [19, 23, 31, 31], [19, 28, 28, 31], [19, 28, 29, 30], [19, 28, 29, 31], [19, 28, 30, 31], [19, 28, 31, 31], [19, 29, 29, 30], [19, 29, 29, 31], [19, 29, 30, 30], [19, 29, 30, 31], [19, 29, 31, 31], [19, 30, 30, 31]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0112.UpperBlock105Static

end FiniteTopology
