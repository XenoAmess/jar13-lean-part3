module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25104 : List Rows := [[3128, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4072, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4072, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25104_25232 :
    (((third.drop 7104).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25104 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25104) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21672) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19956) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18240) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17448) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17118) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15402) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11970) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10254) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9462) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9132) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7416) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5700) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2268) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1476) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1146) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_left (i := 354) (width := 128) Single327Blocks.prefixBlockLength16 (by decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25104_25232

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
