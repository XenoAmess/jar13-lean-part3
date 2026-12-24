module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23696 : List Rows := []

theorem residual_window_23696_23824 :
    (((third.drop 5696).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23696 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23696) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20264) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18548) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16832) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16040) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15710) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13994) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10562) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8846) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8054) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7724) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6008) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4292) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 860) Single327Blocks.prefixBlockLength13 (by decide)]
  rw [Single327Blocks.slice_left (i := 68) (width := 128) Single327Blocks.prefixBlockLength14 (by decide)]
  simp only [Single327Blocks.prefixBlock14, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23696_23824

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
