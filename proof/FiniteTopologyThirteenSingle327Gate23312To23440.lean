module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23312 : List Rows := [[3312, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3184, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 3992, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3952, 3992, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3120, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3632, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_23312_23440 :
    (((third.drop 5312).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23312 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23312) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 19880) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18164) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16448) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15656) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15326) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13610) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10178) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8462) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7670) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7340) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5624) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 3908) Single327Blocks.prefixBlockLength12 (by decide)]
  rw [Single327Blocks.slice_left (i := 476) (width := 128) Single327Blocks.prefixBlockLength13 (by decide)]
  simp only [Single327Blocks.prefixBlock13, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23312_23440

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
