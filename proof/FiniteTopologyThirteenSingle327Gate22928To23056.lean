module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow22928 : List Rows := []

theorem residual_window_22928_23056 :
    (((third.drop 4928).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow22928 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 22928) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 19496) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 17780) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16064) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15272) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 14942) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13226) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 9794) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8078) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7286) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 6956) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5240) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 3524) Single327Blocks.prefixBlockLength12 (by decide)]
  rw [Single327Blocks.slice_left (i := 92) (width := 128) Single327Blocks.prefixBlockLength13 (by decide)]
  simp only [Single327Blocks.prefixBlock13, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_22928_23056

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
