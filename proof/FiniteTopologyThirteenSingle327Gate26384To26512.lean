module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26384 : List Rows := [[3320, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3192, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3704, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3960, 4024, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3960, 4024, 4056, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3960, 4024, 4056, 3840, 3840, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26384_26512 :
    (((third.drop 8384).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26384 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26384) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22952) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 21236) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19520) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18728) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18398) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16682) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 13250) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11534) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10742) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10412) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8696) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6980) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3548) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2756) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2426) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1634) Single327Blocks.prefixBlockLength16 (by decide),
      Single327Blocks.drop_past (i := 842) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock18, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26384_26512

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
