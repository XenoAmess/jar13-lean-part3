module

public import FiniteTopologyThirteenSingle327LayoutBlocksCommon

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def prefixBlock15 : List Rows := blockRows [0, 0, 0, 7, 3]

theorem prefixBlockLength15 : prefixBlock15.length = 792 := by
  simp only [prefixBlock15, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 7, 3] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength15

def prefixBlock16 : List Rows := blockRows [0, 0, 0, 7, 5]

theorem prefixBlockLength16 : prefixBlock16.length = 792 := by
  simp only [prefixBlock16, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 7, 5] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength16

def prefixBlock17 : List Rows := blockRows [0, 0, 0, 7, 6]

theorem prefixBlockLength17 : prefixBlock17.length = 792 := by
  simp only [prefixBlock17, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 7, 6] = [3, 5, 6, 7, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength17

def prefixBlock18 : List Rows := blockRows [0, 0, 0, 7, 7]

theorem prefixBlockLength18 : prefixBlock18.length = 330 := by
  simp only [prefixBlock18, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 7, 7] = [3, 5, 6, 7, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength18

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
