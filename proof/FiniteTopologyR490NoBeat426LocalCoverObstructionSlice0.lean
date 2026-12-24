module

public import FiniteTopologyR490NoBeat426LocalCoverObstruction

@[expose] public section

namespace FiniteTopology.R490FloorChecks

open CoverGate WeakDeletionLevelLayouts

set_option maxRecDepth 25000

theorem original426PrefixAddress27 :
    (((prefixes 4 2).toArray.extract 14 28)[13]?) =
      some (original426Base 27) := by
  decide +kernel

theorem original426PrefixCheck27 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 27) = true := by
  let bit : Fin (original426Base 27).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress27
#print axioms original426PrefixCheck27

theorem original426PrefixAddress41 :
    (((prefixes 4 2).toArray.extract 28 43)[13]?) =
      some (original426Base 41) := by
  decide +kernel

theorem original426PrefixCheck41 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 41) = true := by
  let bit : Fin (original426Base 41).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress41
#print axioms original426PrefixCheck41

theorem original426PrefixAddress53 :
    (((prefixes 4 2).toArray.extract 43 61)[10]?) =
      some (original426Base 53) := by
  decide +kernel

theorem original426PrefixCheck53 :
    prefixCheckCovered 11 4 6 6 NoBeat12LargeSourceKeys NoBeat12LargeTargetKeys
      (original426Base 53) = true := by
  let bit : Fin (original426Base 53).length := ⟨5, by decide⟩
  exact original426PrefixCheck_of_local_absence _ bit (by decide +kernel) (by decide +kernel)

#print axioms original426PrefixAddress53
#print axioms original426PrefixCheck53

end FiniteTopology.R490FloorChecks
