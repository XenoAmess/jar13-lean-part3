module

public import FiniteTopologyThirteenSingle327LayoutBlocksCommon

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks

open ObstructionStructure WeakDeletionLevelLayouts
open ThirteenNoBeatLayout.EncodedLayout (listsNondecreasing)

set_option maxRecDepth 45000
set_option maxHeartbeats 0

def prefixBlock05 : List Rows := blockRows [0, 0, 0, 5, 3]

theorem prefixBlockLength05 : prefixBlock05.length = 1716 := by
  simp only [prefixBlock05, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 5, 3] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength05

def prefixBlock06 : List Rows := blockRows [0, 0, 0, 5, 5]

theorem prefixBlockLength06 : prefixBlock06.length = 3432 := by
  simp only [prefixBlock06, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 5, 5] = [3, 5, 6, 7, 15, 23, 29, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength06

def prefixBlock07 : List Rows := blockRows [0, 0, 0, 5, 6]

theorem prefixBlockLength07 : prefixBlock07.length = 1716 := by
  simp only [prefixBlock07, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 5, 6] = [3, 5, 6, 7, 15, 23, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength07

def prefixBlock08 : List Rows := blockRows [0, 0, 0, 5, 7]

theorem prefixBlockLength08 : prefixBlock08.length = 792 := by
  simp only [prefixBlock08, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 5, 7] = [3, 5, 6, 7, 15, 31] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength08

def prefixBlock09 : List Rows := blockRows [0, 0, 0, 5, 15]

theorem prefixBlockLength09 : prefixBlock09.length = 330 := by
  simp only [prefixBlock09, blockRows, List.length_map]
  have masks : nextMasks [0, 0, 0, 5, 15] = [3, 5, 6, 7, 15] := by decide +kernel
  rw [masks, length_nondecreasing]
  decide +kernel

#print axioms prefixBlockLength09

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor.Single327Blocks
