module

public import FiniteTopologyR490NoBeat426LocalCoverObstruction

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000

theorem original426PrefixAddress67 :
    (((prefixes 4 2).toArray.extract 61 75)[6]?) =
      some (original426Base 67) := by
  decide +kernel

theorem original426PrefixCheck67 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 67) = true := by
  let bit : Fin (original426Base 67).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress67
#print axioms original426PrefixCheck67

theorem original426PrefixAddress81 :
    (((prefixes 4 2).toArray.extract 75 98)[6]?) =
      some (original426Base 81) := by
  decide +kernel

theorem original426PrefixCheck81 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 81) = true := by
  let bit : Fin (original426Base 81).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress81
#print axioms original426PrefixCheck81

theorem original426PrefixAddress93 :
    (((prefixes 4 2).toArray.extract 75 98)[18]?) =
      some (original426Base 93) := by
  decide +kernel

theorem original426PrefixCheck93 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 93) = true := by
  let bit : Fin (original426Base 93).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress93
#print axioms original426PrefixCheck93

end FiniteTopology.R490FloorChecks
