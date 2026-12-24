module

public import FiniteTopologyOrder13LowRanksCell0046UpperBlock023Check00
public import FiniteTopologyOrder13LowRanksCell0046UpperBlock023Check01
public import FiniteTopologyOrder13LowRanksCell0046UpperBlock023Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0046.UpperBlock023

open Order13LowRanksCell0046

def bottomRoster : List Rows := [[3, 7, 11, 13, 14], [3, 7, 11, 13, 15], [3, 7, 11, 15, 15], [3, 7, 12, 13, 15], [3, 7, 12, 15, 15], [3, 7, 13, 13, 13], [3, 7, 13, 13, 14], [3, 7, 13, 13, 15], [3, 7, 13, 14, 15], [3, 7, 13, 15, 15], [3, 7, 15, 15, 15], [3, 12, 15, 15, 15]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 5 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, Bool.true_and]
  have routes : upper.all (checkUnfilteredWeightedOrbitCertificate 13 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_unfilteredChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0046.UpperBlock023

end FiniteTopology
