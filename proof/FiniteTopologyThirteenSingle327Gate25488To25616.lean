module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25488 : List Rows := [[4056, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25488_25616 :
    (((third.drop 7488).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25488 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25488) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22056) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20340) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18624) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17832) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17502) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15786) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12354) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10638) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9846) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9516) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7800) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6084) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2652) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1860) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1530) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_crossing (i := 738) (width := 128) Single327Blocks.prefixBlockLength16 (by decide) (by decide)]
  rw [List.take_append_of_le_length (l₁ := Single327Blocks.prefixBlock17) (i := 74) (by
    simp only [Single327Blocks.prefixBlockLength17]; decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25488_25616

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
