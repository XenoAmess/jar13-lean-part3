module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24464 : List Rows := [[3192, 3992, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 3992, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4056, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_24464_24592 :
    (((third.drop 6464).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24464 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24464) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21032) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19316) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17600) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16808) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16478) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14762) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11330) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9614) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8822) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8492) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6776) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5060) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1628) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 836) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_left (i := 506) (width := 128) Single327Blocks.prefixBlockLength15 (by decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24464_24592

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
