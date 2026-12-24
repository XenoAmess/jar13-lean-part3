module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow22800 : List Rows := [[992, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3040, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0],
   [480, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0],
   [2528, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3552, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0],
   [224, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [2272, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3296, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3808, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [96, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [2144, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3168, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3680, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3936, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [2080, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3104, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3616, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3872, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4000, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3072, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3584, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3840, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0],
   [3968, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4032, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4064, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_22800_22928 :
    (((third.drop 4800).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow22800 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 22800) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 19368) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 17652) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 15936) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15144) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 14814) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13098) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 9666) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 7950) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7158) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 6828) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5112) Single327Blocks.prefixBlockLength11 (by decide)]
  rw [Single327Blocks.slice_crossing (i := 3396) (width := 128) Single327Blocks.prefixBlockLength12 (by decide) (by decide)]
  rw [List.take_append_of_le_length (l₁ := Single327Blocks.prefixBlock13) (i := 92) (by
    simp only [Single327Blocks.prefixBlockLength13]; decide)]
  simp only [Single327Blocks.prefixBlock12, Single327Blocks.prefixBlock13, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_22800_22928

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
