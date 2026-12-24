module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26000 : List Rows := [[3304, 3864, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3176, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 3992, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3944, 3992, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26000_26128 :
    (((third.drop 8000).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26000 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26000) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22568) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20852) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19136) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18344) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18014) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16298) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12866) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11150) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10358) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10028) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8312) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6596) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3164) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2372) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2042) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1250) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_left (i := 458) (width := 128) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26000_26128

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
