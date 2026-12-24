module

public import FiniteTopologyThirteenSingle327LayoutBlocksCommon

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def prefixBlock00 : List Rows := blockRows [0, 0, 0, 3, 3]

theorem prefixBlockLength00 : prefixBlock00.length = 3432 := by
  simp only [prefixBlock00, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 3, 3] = [3, 5, 6, 7, 15, 23, 27, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength00

def prefixBlock01 : List Rows := blockRows [0, 0, 0, 3, 5]

theorem prefixBlockLength01 : prefixBlock01.length = 1716 := by
  simp only [prefixBlock01, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 3, 5] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength01

def prefixBlock02 : List Rows := blockRows [0, 0, 0, 3, 6]

theorem prefixBlockLength02 : prefixBlock02.length = 1716 := by
  simp only [prefixBlock02, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 3, 6] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength02

def prefixBlock03 : List Rows := blockRows [0, 0, 0, 3, 7]

theorem prefixBlockLength03 : prefixBlock03.length = 792 := by
  simp only [prefixBlock03, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 3, 7] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength03

def prefixBlock04 : List Rows := blockRows [0, 0, 0, 3, 15]

theorem prefixBlockLength04 : prefixBlock04.length = 330 := by
  simp only [prefixBlock04, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 3, 15] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength04

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
