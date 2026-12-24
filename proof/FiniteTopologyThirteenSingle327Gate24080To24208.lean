module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24080 : List Rows := []

theorem residual_window_24080_24208 :
    (((third.drop 6080).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24080 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24080) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20648) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18932) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17216) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16424) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16094) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14378) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10946) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9230) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8438) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8108) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6392) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4676) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1244) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 452) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_left (i := 122) (width := 128) Single327Blocks.prefixBlockLength15 (by decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24080_24208

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
