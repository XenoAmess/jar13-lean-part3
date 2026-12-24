module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24336 : List Rows := []

theorem residual_window_24336_24464 :
    (((third.drop 6336).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24336 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24336) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20904) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19188) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17472) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16680) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16350) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14634) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11202) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9486) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8694) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8364) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6648) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4932) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1500) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 708) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_left (i := 378) (width := 128) Single327Blocks.prefixBlockLength15 (by decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24336_24464

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
