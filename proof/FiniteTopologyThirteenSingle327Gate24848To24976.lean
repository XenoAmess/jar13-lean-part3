module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24848 : List Rows := []

theorem residual_window_24848_24976 :
    (((third.drop 6848).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24848 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24848) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21416) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19700) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17984) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17192) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16862) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15146) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11714) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9998) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9206) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8876) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7160) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5444) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2012) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1220) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 890) Single327Blocks.prefixBlockLength15 (by decide)]
  rw [Single327Blocks.slice_left (i := 98) (width := 128) Single327Blocks.prefixBlockLength16 (by decide)]
  simp only [Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24848_24976

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
