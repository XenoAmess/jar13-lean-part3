module

public import FiniteTopologyOrder13LowRanksCell0130UpperBlock008Check00
public import FiniteTopologyOrder13LowRanksCell0130UpperBlock008Check01

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0130.UpperBlock008

open Order13LowRanksCell0130

def bottomRoster : List Rows := [[24, 27, 30, 31], [24, 27, 31, 31], [24, 28, 31, 31], [24, 29, 30, 31], [24, 29, 31, 31], [24, 30, 31, 31], [24, 31, 31, 31], [26, 26, 29, 29], [26, 26, 29, 31], [26, 26, 31, 31], [26, 27, 28, 29], [26, 27, 28, 31], [26, 27, 29, 29], [26, 27, 29, 30], [26, 27, 29, 31], [26, 27, 30, 31], [26, 27, 31, 31], [26, 28, 29, 31], [26, 28, 31, 31], [26, 29, 29, 30]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0130.UpperBlock008

end FiniteTopology
