module

public import FiniteTopologyThirteenSingle327LayoutBlocksRawEquality

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem third_length : third.length = 8664 := by
  simp only [third, raw, raw_layout_blocks, List.length_drop, List.length_append,
    prefixBlockLength00, prefixBlockLength01, prefixBlockLength02, prefixBlockLength03, prefixBlockLength04, prefixBlockLength05, prefixBlockLength06, prefixBlockLength07, prefixBlockLength08, prefixBlockLength09, prefixBlockLength10, prefixBlockLength11, prefixBlockLength12, prefixBlockLength13, prefixBlockLength14, prefixBlockLength15, prefixBlockLength16, prefixBlockLength17, prefixBlockLength18] <;> decide

#print axioms third_length

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
