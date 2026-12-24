module

public import FiniteTopologyR865OriginalTwoBeatStructuralSkip

@[expose] public section

namespace FiniteTopology.WeakDeletionAddSixTwoBeat

open WeakDeletionLevelLayouts

set_option maxRecDepth 28000
set_option maxHeartbeats 0
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def original317PendingAddresses : List Nat :=
  let rows := (layouts 3 1 7).toArray
  (List.range rows.size).filter fun i => rows[i]?.any fun row => !originalTwoBeatStructuralSkip 3 7 row

theorem original317_layout_count : (layouts 3 1 7).length = 1110 := by decide +kernel

#reduce original317PendingAddresses
#print axioms original317_layout_count

end FiniteTopology.WeakDeletionAddSixTwoBeat