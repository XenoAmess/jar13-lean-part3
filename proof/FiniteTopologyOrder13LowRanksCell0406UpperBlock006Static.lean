module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock006StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock006StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock006StaticCheck02
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock006StaticCheck03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock006Static

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[20, 40, 59, 63], [20, 40, 63, 63], [20, 44, 59, 59], [20, 44, 59, 63], [20, 44, 63, 63], [20, 48, 59, 63], [20, 48, 63, 63], [20, 52, 59, 59], [20, 52, 59, 63], [20, 52, 63, 63], [20, 54, 59, 59], [20, 54, 59, 61], [20, 54, 59, 63], [20, 54, 61, 63], [20, 54, 63, 63], [20, 56, 59, 63], [20, 56, 63, 63], [20, 58, 59, 61], [20, 58, 59, 63], [20, 58, 61, 63]]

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

end Order13LowRanksCell0406.UpperBlock006Static

end FiniteTopology
