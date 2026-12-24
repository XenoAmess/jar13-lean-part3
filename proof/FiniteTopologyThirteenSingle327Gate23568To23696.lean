module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow23568 : List Rows := [[4048, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4048, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3584, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3840, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3840, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3968, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3968, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3968, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4032, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4032, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4032, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4032, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4064, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4064, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4064, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4064, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4080, 4088, 4088, 4064, 4032, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_23568_23696 :
    (((third.drop 5568).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow23568 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 23568) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20136) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 18420) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 16704) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 15912) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 15582) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 13866) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 10434) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 8718) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 7926) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 7596) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 5880) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4164) Single327Blocks.prefixBlockLength12 (by decide)]
  rw [Single327Blocks.slice_crossing (i := 732) (width := 128) Single327Blocks.prefixBlockLength13 (by decide) (by decide)]
  rw [List.take_append_of_le_length (l₁ := Single327Blocks.prefixBlock14) (i := 68) (by
    simp only [Single327Blocks.prefixBlockLength14]; decide)]
  simp only [Single327Blocks.prefixBlock13, Single327Blocks.prefixBlock14, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_23568_23696

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
