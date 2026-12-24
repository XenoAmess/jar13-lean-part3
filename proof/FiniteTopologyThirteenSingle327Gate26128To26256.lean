module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow26128 : List Rows := [[3112, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3624, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3624, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3624, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3880, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4008, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3840, 3840, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3072, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3584, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3840, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3968, 3968, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3072, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3584, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3840, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 3968, 4032, 0, 0, 0, 0, 0, 0, 0],
   [4072, 4056, 4088, 4032, 4032, 0, 0, 0, 0, 0, 0, 0],
   [3592, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3592, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3848, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3848, 4088, 4088, 3072, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3848, 4088, 4088, 3584, 3584, 0, 0, 0, 0, 0, 0, 0],
   [3848, 4088, 4088, 3072, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3848, 4088, 4088, 3584, 3840, 0, 0, 0, 0, 0, 0, 0],
   [3976, 4088, 4088, 3072, 3072, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_26128_26256 :
    (((third.drop 8128).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow26128 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 26128) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22696) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20980) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 19264) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18472) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 18142) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16426) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12994) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 11278) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10486) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 10156) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8440) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6724) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 3292) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2500) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 2170) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 1378) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_left (i := 586) (width := 128) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_26128_26256

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
