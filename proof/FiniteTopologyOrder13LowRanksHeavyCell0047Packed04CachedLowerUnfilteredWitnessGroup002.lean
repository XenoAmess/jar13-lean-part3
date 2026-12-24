module

public import FiniteTopologyOrder13LowRanksHeavyCell0047Packed04CachedLowerUnfilteredWitness008
public import FiniteTopologyOrder13LowRanksHeavyCell0047Packed04CachedLowerUnfilteredWitness009

@[expose] public section

namespace FiniteTopology

set_option maxRecDepth 30000
set_option maxHeartbeats 0

namespace Order13LowRanksHeavyCell0047CachedLowerUnfiltered

theorem witnessGroup002_checked : witnessGroup002.all (fun item => checkWeakIncidenceCertificate 13 Order13.certificates item.1 item.2) = true := by
  simp only [witnessGroup002, List.all_append, witnessPart032_checked, witnessPart033_checked, witnessPart034_checked, witnessPart035_checked, witnessPart036_checked, witnessPart037_checked, Bool.true_and]

#print axioms witnessGroup002_checked

end Order13LowRanksHeavyCell0047CachedLowerUnfiltered

end FiniteTopology
