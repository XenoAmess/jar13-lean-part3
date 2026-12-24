module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock005StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock005StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock005StaticCheck02
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock005StaticCheck03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock005Static

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[12, 59, 63, 63], [12, 60, 63, 63], [12, 61, 62, 63], [12, 61, 63, 63], [12, 62, 63, 63], [12, 63, 63, 63], [20, 20, 59, 59], [20, 20, 59, 63], [20, 20, 63, 63], [20, 24, 59, 63], [20, 24, 63, 63], [20, 28, 59, 59], [20, 28, 59, 63], [20, 28, 63, 63], [20, 36, 59, 59], [20, 36, 59, 63], [20, 36, 63, 63]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, witnessesPart07_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0406.UpperBlock005Static

end FiniteTopology
