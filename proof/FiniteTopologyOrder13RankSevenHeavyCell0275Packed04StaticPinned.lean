module

public import FiniteTopologyOrder13LowerDomainCell275
public import FiniteTopologyOrder13RankSevenHeavyCell0275Packed04StaticPinnedUpper000
public import FiniteTopologyOrder13RankSevenHeavyCell0275Packed04StaticPinnedUpper001

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenHeavyCell0275StaticPinned

theorem exactTargets : order13Cell275LowerTargets = (upperBank.map StaticOrPinnedLowerIncidence.bottoms).toArray := by
  decide +kernel

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  rfl

theorem checkedUppers : upperBank.all (checkStaticOrPinnedLowerIncidence 13 3 3 middle options euler rows) = true := by
  simp only [upperBank, List.all_append, upperPart000_checked, upperPart001_checked, upperPart002_checked, upperPart003_checked, upperPart004_checked, upperPart005_checked, Bool.true_and]

theorem whole_geometry : OrientedWeakIncidenceCell 13 7 3 3 Order13.certificates middle := by
  apply orientedWeakIncidenceCell_of_lowerRouteChecks order13Cell275LowerDomain order13Cell275LowerChecked
  rw [exactTargets]
  exact weakLowerOrbitBank_of_staticOrPinnedChecks options_exact euler_exact checkedUppers (weakIncidenceBank_from_checked checkedWitnesses)

#print axioms exactTargets
#print axioms whole_geometry

end Order13RankSevenHeavyCell0275StaticPinned

end FiniteTopology
