module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26256 : List Rows := [[3976, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4040, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3072, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3584, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3840, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 3968, 4064, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4088, 4088, 4032, 4064, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26256_26384 :
    (((third.drop 8256).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26256 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26256) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22824) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 21108) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19392) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18600) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18270) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16554) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 13122) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11406) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10614) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10284) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8568) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6852) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3420) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2628) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2298) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1506) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_crossing (i := 714) (width := 128) Single327Blocks.prefixBlockLength17 (by decide) (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.prefixBlock18, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26256_26384

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
