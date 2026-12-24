module

public import FiniteTopologyOrder13LowRanksCell0115UpperBlock033Check00

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0115.UpperBlock033

open Order13LowRanksCell0115

def bottomRoster : List Rows := [[23, 29, 29, 31], [23, 29, 30, 31], [23, 29, 31, 31], [23, 31, 31, 31], [28, 28, 31, 31], [28, 29, 30, 31], [28, 29, 31, 31], [28, 31, 31, 31], [29, 29, 30, 30], [29, 29, 30, 31], [29, 29, 31, 31], [29, 30, 31, 31], [29, 31, 31, 31], [31, 31, 31, 31]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    rfl
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, upperPart01_checked, upperPart02_checked, upperPart03_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0115.UpperBlock033

end FiniteTopology
