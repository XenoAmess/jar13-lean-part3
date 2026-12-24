module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26640 : List Rows := [[3864, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3864, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3992, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4056, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4088, 4088, 4088, 4064, 4064, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26640_26664 :
    (((third.drop 8640).take 24).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26640 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26640) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 23208) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 21492) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19776) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18984) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18654) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16938) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 13506) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11790) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10998) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10668) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8952) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 7236) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3804) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 3012) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2682) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1890) Single327Blocks.prefixBlockLength16 (by decide),
      Single327Blocks.drop_past (i := 1098) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock18, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26640_26664

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
