module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock017StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock017StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock017Static

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[59, 60, 60, 63], [59, 60, 61, 62], [59, 60, 61, 63], [59, 60, 62, 63], [59, 60, 63, 63], [59, 61, 61, 62], [59, 61, 61, 63], [59, 61, 62, 62], [59, 61, 62, 63], [59, 61, 63, 63], [59, 62, 62, 63], [59, 62, 63, 63], [59, 63, 63, 63], [60, 60, 63, 63], [60, 61, 62, 63], [60, 61, 63, 63], [60, 62, 63, 63], [60, 63, 63, 63], [61, 61, 62, 62], [61, 61, 62, 63]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0406.UpperBlock017Static

end FiniteTopology
