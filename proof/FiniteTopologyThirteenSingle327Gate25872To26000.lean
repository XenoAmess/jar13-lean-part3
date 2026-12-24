module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25872 : List Rows := [[3176, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3688, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3944, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4024, 4056, 3968, 3968, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25872_26000 :
    (((third.drop 7872).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25872 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25872) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22440) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20724) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19008) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18216) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17886) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16170) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12738) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11022) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10230) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9900) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8184) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6468) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3036) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2244) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1914) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1122) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_left (i := 330) (width := 128) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25872_26000

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
