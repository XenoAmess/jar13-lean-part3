module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlock005StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock005StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock005StaticCheck02
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock005StaticCheck03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlock005Static

open Order13LowRanksCell0130

def bottomRoster : List Rows := [[20, 24, 27, 31], [20, 24, 31, 31], [20, 26, 27, 29], [20, 26, 27, 31], [20, 26, 29, 31], [20, 26, 31, 31], [20, 27, 27, 28], [20, 27, 27, 29], [20, 27, 27, 30], [20, 27, 27, 31], [20, 27, 28, 31], [20, 27, 29, 30], [20, 27, 29, 31], [20, 27, 30, 31], [20, 27, 31, 31], [20, 28, 31, 31], [20, 29, 30, 31], [20, 29, 31, 31], [20, 30, 31, 31], [20, 31, 31, 31]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, witnessesPart07_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0130.UpperBlock005Static

end FiniteTopology
