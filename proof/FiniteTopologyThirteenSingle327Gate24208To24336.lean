module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24208 : List Rows := []

theorem residual_window_24208_24336 :
    (((third.drop 6208).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24208 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24208) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 20776) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19060) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17344) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 16552) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16222) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 14506) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11074) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9358) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 8566) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8236) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 6520) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 4804) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1372) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 580) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_left (i := 250) (width := 128) Single327Blocks.prefixBlockLength15 (by decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24208_24336

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
