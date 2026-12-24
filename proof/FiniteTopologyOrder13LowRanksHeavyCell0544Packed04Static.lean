module

public import FiniteTopologyOrder13LowerDomainCell10544
public import FiniteTopologyOrder13LowRanksHeavyCell0544Packed04StaticUpperGroup000
public import FiniteTopologyOrder13LowRanksHeavyCell0544Packed04StaticUpperGroup001
public import FiniteTopologyOrder13LowRanksHeavyCell0544Packed04StaticUpperGroup002

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksHeavyCell0544Static

theorem exactTargets : order13Cell10544LowerTargets = (upperBank.map StaticOrWeightedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  rfl

theorem checkedUppers : upperBank.all (checkStaticOrWeightedLowerIncidence 13 4 3 middle rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, upperGroup002_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 6 4 3 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell10544LowerDomain order13Cell10544LowerChecked
  rw [exactTargets]
  exact weakLowerOrbitBank_from_staticOrWeightedChecks checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13LowRanksHeavyCell0544Static

end FiniteTopology
