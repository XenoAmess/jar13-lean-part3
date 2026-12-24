module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25360 : List Rows := [[3896, 4040, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3896, 4040, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3096, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3608, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3608, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3608, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4072, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4072, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25360_25488 :
    (((third.drop 7360).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25360 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25360) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21928) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20212) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18496) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17704) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17374) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15658) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12226) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10510) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9718) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9388) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7672) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5956) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2524) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1732) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1402) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_left (i := 610) (width := 128) Single327Blocks.prefixBlockLength16 (by decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25360_25488

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
