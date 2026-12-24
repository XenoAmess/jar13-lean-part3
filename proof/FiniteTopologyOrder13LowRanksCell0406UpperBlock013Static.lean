module

public import FiniteTopologyOrder13LowRanksCell0406UpperBlock013StaticCheck00
public import FiniteTopologyOrder13LowRanksCell0406UpperBlock013StaticCheck01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0406.UpperBlock013Static

open Order13LowRanksCell0406

def bottomRoster : List Rows := [[52, 60, 63, 63], [52, 61, 62, 63], [52, 61, 63, 63], [52, 62, 63, 63], [52, 63, 63, 63], [54, 54, 59, 59], [54, 54, 59, 61], [54, 54, 59, 63], [54, 54, 61, 61], [54, 54, 61, 63], [54, 54, 63, 63], [54, 56, 59, 61], [54, 56, 59, 63], [54, 56, 61, 63], [54, 56, 63, 63], [54, 58, 59, 61], [54, 58, 59, 63], [54, 58, 61, 61], [54, 58, 61, 63], [54, 58, 63, 63]]

theorem bottomRosterExact : upper.map StaticOrPinnedLowerIncidence.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, Bool.true_and]
  have routes : upper.all (checkStaticOrPinnedLowerIncidence 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_staticOrPinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0406.UpperBlock013Static

end FiniteTopology
