module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23056 : List Rows := [[3824, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3824, 3896, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3184, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3696, 4024, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3952, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_23056_23184 :
    (((third.drop 5056).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23056 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23056) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 19624) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 17908) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16192) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15400) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15070) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13354) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 9922) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8206) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7414) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7084) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5368) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 3652) Single327Blocks.prefixBlockLength12 (by decide)]
  rw [Single327Blocks.slice_left (i := 220) (width := 128) Single327Blocks.prefixBlockLength13 (by decide)]
  simp only [Single327Blocks.prefixBlock13, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23056_23184

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
