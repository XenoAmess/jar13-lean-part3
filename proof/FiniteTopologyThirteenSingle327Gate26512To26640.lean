module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26512 : List Rows := [[3192, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3096, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3608, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3608, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26512_26640 :
    (((third.drop 8512).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26512 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26512) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 23080) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 21364) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19648) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18856) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18526) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16810) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 13378) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11662) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10870) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10540) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8824) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 7108) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3676) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2884) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2554) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1762) Single327Blocks.prefixBlockLength16 (by decide),
      Single327Blocks.drop_past (i := 970) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock18, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26512_26640

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
