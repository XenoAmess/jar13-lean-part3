module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock007StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock007StaticCheck01
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock007StaticCheck02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock007Static

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[20, 58, 63, 63], [20, 59, 59, 60], [20, 59, 59, 61], [20, 59, 59, 62], [20, 59, 59, 63], [20, 59, 60, 63], [20, 59, 61, 62], [20, 59, 61, 63], [20, 59, 62, 63], [20, 59, 63, 63], [20, 60, 63, 63], [20, 61, 62, 63], [20, 61, 63, 63], [20, 62, 63, 63], [20, 63, 63, 63], [24, 24, 63, 63], [24, 28, 59, 63], [24, 28, 63, 63], [24, 40, 63, 63], [24, 44, 59, 63]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0406.UpperBlock007Static

end FiniteTopology
