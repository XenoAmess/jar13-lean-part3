module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23184 : List Rows := [[3952, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4024, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4024, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3968, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3968, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3968, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4024, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_23184_23312 :
    (((third.drop 5184).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23184 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23184) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 19752) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18036) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16320) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15528) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15198) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13482) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10050) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8334) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7542) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7212) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5496) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 3780) Single327Blocks.prefixBlockLength12 (by decide)]
  rw [Single327Blocks.slice_left (i := 348) (width := 128) Single327Blocks.prefixBlockLength13 (by decide)]
  simp only [Single327Blocks.prefixBlock13, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23184_23312

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
