module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25616 : List Rows := []

theorem residual_window_25616_25744 :
    (((third.drop 7616).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25616 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25616) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22184) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20468) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18752) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 17960) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17630) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 15914) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12482) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10766) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 9974) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9644) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 7928) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6212) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2780) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 1988) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1658) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 866) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_left (i := 74) (width := 128) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25616_25744

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
