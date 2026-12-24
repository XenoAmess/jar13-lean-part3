module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23824 : List Rows := []

theorem residual_window_23824_23952 :
    (((third.drop 5824).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23824 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23824) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20392) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18676) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16960) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16168) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15838) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14122) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10690) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8974) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8182) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7852) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6136) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4420) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 988) Single327Blocks.prefixBlockLength13 (by decide)]
  rw [Single327Blocks.slice_left (i := 196) (width := 128) Single327Blocks.prefixBlockLength14 (by decide)]
  simp only [Single327Blocks.prefixBlock14, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23824_23952

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
