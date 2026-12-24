module

public import FiniteTopologyOrder13LowerDomainCell084Bundle10
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactWitness000
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup000
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup001
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup002
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup003
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup004
public import FiniteTopologyOrder13RankSevenHeavyCell0084Packed08LowerBundle10StaticCompactUpperGroup005

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenHeavyCell0084LowerBundle10StaticCompact

theorem exactTargets : order13Cell084LowerBundle10Targets = (upperBank.map StaticOrWeightedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessPart000_checked, witnessPart001_checked, Bool.true_and]

theorem checkedUppers : upperBank.all (checkStaticOrWeightedLowerIncidence 13 3 3 middle rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, upperGroup002_checked, upperGroup003_checked, upperGroup004_checked, upperGroup005_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 7 3 3 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell084LowerBundle10Domain order13Cell084LowerBundle10Checked
  rw [exactTargets]
  exact weakLowerOrbitBank_from_staticOrWeightedChecks checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13RankSevenHeavyCell0084LowerBundle10StaticCompact

end FiniteTopology
