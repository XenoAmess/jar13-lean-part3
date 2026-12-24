module

public import FiniteTopologyOrder13LowerDomainCell10458
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup000
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup001
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup002
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup003
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup004
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup005
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup006
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup007
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup008
public import FiniteTopologyOrder13LowRanksHeavyCell0458Packed04StaticUpperGroup009

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksHeavyCell0458Static

theorem exactTargets : order13Cell10458LowerTargets = (upperBank.map StaticOrWeightedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  rfl

theorem checkedUppers : upperBank.all (checkStaticOrWeightedLowerIncidence 13 4 3 middle rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, upperGroup002_checked, upperGroup003_checked, upperGroup004_checked, upperGroup005_checked, upperGroup006_checked, upperGroup007_checked, upperGroup008_checked, upperGroup009_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 6 4 3 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell10458LowerDomain order13Cell10458LowerChecked
  rw [exactTargets]
  exact weakLowerOrbitBank_from_staticOrWeightedChecks checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13LowRanksHeavyCell0458Static

end FiniteTopology
