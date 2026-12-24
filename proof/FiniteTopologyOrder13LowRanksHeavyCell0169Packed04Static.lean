module

public import FiniteTopologyOrder13LowerDomainCell10169
public import FiniteTopologyOrder13LowRanksHeavyCell0169Packed04StaticWitness000
public import FiniteTopologyOrder13LowRanksHeavyCell0169Packed04StaticUpperGroup000
public import FiniteTopologyOrder13LowRanksHeavyCell0169Packed04StaticUpperGroup001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksHeavyCell0169Static

theorem exactTargets : order13Cell10169LowerTargets = (upperBank.map StaticOrWeightedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessBank, List.all_append, witnessPart000_checked, witnessPart001_checked, witnessPart002_checked, Bool.true_and]

theorem checkedUppers : upperBank.all (checkStaticOrWeightedLowerIncidence 13 4 4 middle rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 5 4 4 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell10169LowerDomain order13Cell10169LowerChecked
  rw [exactTargets]
  exact weakLowerOrbitBank_from_staticOrWeightedChecks checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13LowRanksHeavyCell0169Static

end FiniteTopology
