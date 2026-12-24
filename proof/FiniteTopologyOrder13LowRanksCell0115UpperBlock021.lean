module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock021Check00
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock021Check01
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock021Check02

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock021

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[19, 21, 26, 29], [19, 21, 26, 31], [19, 21, 27, 28], [19, 21, 27, 29], [19, 21, 27, 30], [19, 21, 27, 31], [19, 21, 28, 30], [19, 21, 28, 31], [19, 21, 29, 30], [19, 21, 29, 31], [19, 21, 30, 30], [19, 21, 30, 31], [19, 21, 31, 31], [19, 23, 27, 28], [19, 23, 27, 29], [19, 23, 27, 31]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock021

end FiniteTopology
