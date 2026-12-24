module

public import FiniteTopologyOrder13LowRanksHeavyCell0125Packed04CachedLowerThinFinalStaticPinnedWitness003
public import FiniteTopologyOrder13LowRanksHeavyCell0125Packed04CachedLowerThinFinalStaticPinnedWitness004

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksHeavyCell0125CachedLowerThinFinalStaticPinned

theorem witnessGroup001_checked : witnessGroup001.all (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessGroup001, List.all_append, witnessPart012_checked, witnessPart013_checked, witnessPart014_checked, witnessPart015_checked, witnessPart016_checked, witnessPart017_checked, witnessPart018_checked, Bool.true_and]

#print axioms witnessGroup001_checked

end Order13LowRanksHeavyCell0125CachedLowerThinFinalStaticPinned

end FiniteTopology
