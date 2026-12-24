module

public import FiniteTopologyR490NoBeat426LocalCoverObstruction

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000

theorem original426PrefixAddress107 :
    (((prefixes 4 2).toArray.extract 98 120)[9]?) =
      some (original426Base 107) := by
  decide +kernel

theorem original426PrefixCheck107 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 107) = true := by
  let bit : Fin (original426Base 107).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress107
#print axioms original426PrefixCheck107

theorem original426PrefixAddress119 :
    (((prefixes 4 2).toArray.extract 98 120)[21]?) =
      some (original426Base 119) := by
  decide +kernel

theorem original426PrefixCheck119 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 119) = true := by
  let bit : Fin (original426Base 119).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress119
#print axioms original426PrefixCheck119

theorem original426PrefixAddress131 :
    (((prefixes 4 2).toArray.extract 120 143)[11]?) =
      some (original426Base 131) := by
  decide +kernel

theorem original426PrefixCheck131 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 131) = true := by
  let bit : Fin (original426Base 131).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress131
#print axioms original426PrefixCheck131

end FiniteTopology.R490FloorChecks
