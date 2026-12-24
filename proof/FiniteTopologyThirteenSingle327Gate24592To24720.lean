module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24592 : List Rows := [[4024, 4056, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4024, 4056, 4072, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_24592_24720 :
    (((third.drop 6592).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24592 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24592) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21160) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19444) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17728) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16936) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16606) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14890) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11458) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9742) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8950) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8620) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6904) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5188) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1756) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 964) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_left (i := 634) (width := 128) Single327Blocks.prefixBlockLength15 (by decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24592_24720

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
