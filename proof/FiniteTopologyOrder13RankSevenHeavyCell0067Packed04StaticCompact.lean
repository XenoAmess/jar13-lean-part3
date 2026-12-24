module

public import FiniteTopologyOrder13LowerDomainCell067
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompactUpperGroup000
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompactUpperGroup001
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompactUpperGroup002
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompactUpperGroup003
public import FiniteTopologyOrder13RankSevenHeavyCell0067Packed04StaticCompactUpperGroup004

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenHeavyCell0067StaticCompact

theorem exactTargets : order13Cell067LowerTargets = (upperBank.map StaticOrWeightedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  rfl

theorem checkedUppers : upperBank.all (checkStaticOrWeightedLowerIncidence 13 3 3 middle rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, upperGroup002_checked, upperGroup003_checked, upperGroup004_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 7 3 3 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell067LowerDomain order13Cell067LowerChecked
  rw [exactTargets]
  exact weakLowerOrbitBank_from_staticOrWeightedChecks checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13RankSevenHeavyCell0067StaticCompact

end FiniteTopology
