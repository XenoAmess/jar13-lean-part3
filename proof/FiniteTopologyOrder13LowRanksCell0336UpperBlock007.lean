module

public import FiniteTopologyOrder13LowRanksCell0336UpperBlock007Check00
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock007Check01
public import FiniteTopologyOrder13LowRanksCell0336UpperBlock007Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0336.UpperBlock007

open Order13LowRanksCell0336

def bottomRoster : List Rows := [[44, 44, 63, 63], [44, 48, 51, 63], [44, 48, 55, 59], [44, 48, 55, 63], [44, 48, 59, 63], [44, 48, 63, 63], [44, 51, 51, 60], [44, 51, 51, 61], [44, 51, 51, 63], [44, 51, 52, 59], [44, 51, 52, 63], [44, 51, 53, 58], [44, 51, 53, 59], [44, 51, 53, 62], [44, 51, 53, 63], [44, 51, 55, 56], [44, 51, 55, 57], [44, 51, 55, 59], [44, 51, 55, 60], [44, 51, 55, 61]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 3 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 3 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0336.UpperBlock007

end FiniteTopology
