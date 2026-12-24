module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24976 : List Rows := [[3192, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_24976_25104 :
    (((third.drop 6976).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24976 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24976) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21544) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19828) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18112) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17320) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16990) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15274) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11842) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10126) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9334) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9004) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7288) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5572) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2140) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1348) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1018) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_left (i := 226) (width := 128) Single327Blocks.prefixBlockLength16 (by decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24976_25104

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
