module

public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check00
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check01
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check02
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check03
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check04
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check05
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check06
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check07
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check08
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check09
public import FiniteTopologyOrder13LowRanksCell0112UpperBlock010Check10

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksCell0112.UpperBlock010

open Order13LowRanksCell0112

def bottomRoster : List Rows := [[6, 19, 25, 28]]

theorem bottomRosterExact : upper.map WeightedOrbitCertificate.bottoms = bottomRoster := by
  decide +kernel

theorem targetsExact : targets = (witnesses.map Prod.fst).toArray := by
  decide +kernel

theorem covered : CoveredWeakLocalOrbitBank 13 4 4 Order13.certificates blockMiddle bottomRoster := by
  rw [← bottomRosterExact]
  have known : witnesses.all (fun witness => checkWeakIncidenceCertificate 13 Order13.certificates witness.1 witness.2) = true := by
    simp only [witnesses, List.all_append, witnessesPart00_checked, witnessesPart01_checked, witnessesPart02_checked, witnessesPart03_checked, witnessesPart04_checked, witnessesPart05_checked, witnessesPart06_checked, witnessesPart07_checked, witnessesPart08_checked, witnessesPart09_checked, witnessesPart10_checked, witnessesPart11_checked, witnessesPart12_checked, witnessesPart13_checked, witnessesPart14_checked, witnessesPart15_checked, witnessesPart16_checked, witnessesPart17_checked, witnessesPart18_checked, witnessesPart19_checked, witnessesPart20_checked, witnessesPart21_checked, witnessesPart22_checked, witnessesPart23_checked, witnessesPart24_checked, witnessesPart25_checked, witnessesPart26_checked, witnessesPart27_checked, witnessesPart28_checked, witnessesPart29_checked, witnessesPart30_checked, witnessesPart31_checked, witnessesPart32_checked, witnessesPart33_checked, witnessesPart34_checked, witnessesPart35_checked, witnessesPart36_checked, witnessesPart37_checked, witnessesPart38_checked, witnessesPart39_checked, Bool.true_and]
  have routes : upper.all (checkWeightedOrbitCertificate 13 4 4 blockMiddle blockOptions blockEuler targets) = true := by
    simp only [upper, List.all_append, upperPart00_checked, Bool.true_and]
  apply weakLocalOrbitBank_of_pinnedChecks blockOptionsExact blockEulerExact routes
  rw [targetsExact]
  exact weakIncidenceBank_from_checked known

#print axioms bottomRosterExact
#print axioms targetsExact
#print axioms covered

end Order13LowRanksCell0112.UpperBlock010

end FiniteTopology
