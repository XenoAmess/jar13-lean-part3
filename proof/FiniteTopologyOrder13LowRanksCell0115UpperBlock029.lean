module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock029Check00
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock029Check01
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock029Check02
public import FiniteTopologyOrder13LowRanksCell0115UpperBlock029Check03

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock029

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[21, 22, 25, 27], [21, 22, 25, 30], [21, 22, 25, 31], [21, 22, 27, 27], [21, 22, 27, 28], [21, 22, 27, 29], [21, 22, 27, 31], [21, 22, 28, 31], [21, 22, 29, 30], [21, 22, 29, 31], [21, 22, 31, 31], [21, 23, 25, 27], [21, 23, 25, 30], [21, 23, 25, 31], [21, 23, 26, 27], [21, 23, 26, 28], [21, 23, 26, 29], [21, 23, 26, 30], [21, 23, 26, 31], [21, 23, 27, 27]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, witnessesPart07_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, upperPart04_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock029

end FiniteTopology
