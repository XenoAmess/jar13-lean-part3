module

public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinnedUpperGroup000
public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinnedUpperGroup001
public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinnedUpperGroup002
public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinnedUpperGroup003
public import FiniteTopologyOrder13RankSevenHeavyCell0031Packed04CachedLowerThinFinalPinnedUpperGroup004

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13RankSevenHeavyCell0031CachedLowerThinFinalPinned

theorem checkedWitnesses : witnessBank.all
    (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  rfl

theorem checkedUppers : upperBank.all (checkWeightedOrbitCertificate 13 3 3 middle options euler rows) = true := by
  simp only [upperBank, List.all_append, upperGroup000_checked, upperGroup001_checked, upperGroup002_checked, upperGroup003_checked, upperGroup004_checked, Bool.true_and]

#print axioms checkedWitnesses
#print axioms checkedUppers

end Order13RankSevenHeavyCell0031CachedLowerThinFinalPinned

end FiniteTopology
