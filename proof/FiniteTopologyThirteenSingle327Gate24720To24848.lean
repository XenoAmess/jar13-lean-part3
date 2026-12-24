module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow24720 : List Rows := []

theorem residual_window_24720_24848 :
    (((third.drop 6720).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow24720 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 24720) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 21288) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 19572) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 17856) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17064) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 16734) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15018) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 11586) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 9870) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9078) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 8748) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7032) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 5316) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 1884) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1092) Single327Blocks.prefixBlockLength14 (by decide)]
  rw [Single327Blocks.slice_crossing (i := 762) (width := 128) Single327Blocks.prefixBlockLength15 (by decide) (by decide)]
  rw [List.take_append_of_le_length (l₁ := Single327Blocks.prefixBlock16) (i := 98) (by
    simp only [Single327Blocks.prefixBlockLength16]; decide)]
  simp only [Single327Blocks.prefixBlock15, Single327Blocks.prefixBlock16, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_24720_24848

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
