module

public import FiniteTopologyThirteenSingle327LayoutBlocksCommon

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def prefixBlock10 : List Rows := blockRows [0, 0, 0, 6, 3]

theorem prefixBlockLength10 : prefixBlock10.length = 1716 := by
  simp only [prefixBlock10, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 6, 3] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength10

def prefixBlock11 : List Rows := blockRows [0, 0, 0, 6, 5]

theorem prefixBlockLength11 : prefixBlock11.length = 1716 := by
  simp only [prefixBlock11, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 6, 5] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength11

def prefixBlock12 : List Rows := blockRows [0, 0, 0, 6, 6]

theorem prefixBlockLength12 : prefixBlock12.length = 3432 := by
  simp only [prefixBlock12, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 6, 6] = [3, 5, 6, 7, 15, 23, 30, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength12

def prefixBlock13 : List Rows := blockRows [0, 0, 0, 6, 7]

theorem prefixBlockLength13 : prefixBlock13.length = 792 := by
  simp only [prefixBlock13, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 6, 7] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength13

def prefixBlock14 : List Rows := blockRows [0, 0, 0, 6, 15]

theorem prefixBlockLength14 : prefixBlock14.length = 330 := by
  simp only [prefixBlock14, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 6, 15] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength14

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
