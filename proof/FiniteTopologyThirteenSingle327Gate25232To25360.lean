module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25232 : List Rows := [[3192, 3976, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3128, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3640, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25232_25360 :
    (((third.drop 7232).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25232 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25232) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21800) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20084) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18368) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17576) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17246) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15530) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12098) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10382) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9590) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9260) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7544) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5828) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2396) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1604) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1274) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_left (i := 482) (width := 128) Single327Blocks.prefixBlockLength16 (by decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25232_25360

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
