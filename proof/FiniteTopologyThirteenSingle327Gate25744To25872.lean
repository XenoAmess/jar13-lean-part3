module

public import FiniteTopologyThirteenSingle327LayoutBlocks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
set_option maxRecDepth 45000
set_option maxHeartbeats 0

def residualRowsWindow25744 : List Rows := [[3816, 3896, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0],
   [3816, 3896, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0]]

theorem residual_window_25744_25872 :
    (((third.drop 7744).take 128).filter (fun row => !indexedCoreGate row)) = residualRowsWindow25744 := by
  simp only [third, List.drop_drop, raw, Single327Blocks.raw_layout_blocks]
  rw [Single327Blocks.drop_past (i := 25744) Single327Blocks.prefixBlockLength00 (by decide),
      Single327Blocks.drop_past (i := 22312) Single327Blocks.prefixBlockLength01 (by decide),
      Single327Blocks.drop_past (i := 20596) Single327Blocks.prefixBlockLength02 (by decide),
      Single327Blocks.drop_past (i := 18880) Single327Blocks.prefixBlockLength03 (by decide),
      Single327Blocks.drop_past (i := 18088) Single327Blocks.prefixBlockLength04 (by decide),
      Single327Blocks.drop_past (i := 17758) Single327Blocks.prefixBlockLength05 (by decide),
      Single327Blocks.drop_past (i := 16042) Single327Blocks.prefixBlockLength06 (by decide),
      Single327Blocks.drop_past (i := 12610) Single327Blocks.prefixBlockLength07 (by decide),
      Single327Blocks.drop_past (i := 10894) Single327Blocks.prefixBlockLength08 (by decide),
      Single327Blocks.drop_past (i := 10102) Single327Blocks.prefixBlockLength09 (by decide),
      Single327Blocks.drop_past (i := 9772) Single327Blocks.prefixBlockLength10 (by decide),
      Single327Blocks.drop_past (i := 8056) Single327Blocks.prefixBlockLength11 (by decide),
      Single327Blocks.drop_past (i := 6340) Single327Blocks.prefixBlockLength12 (by decide),
      Single327Blocks.drop_past (i := 2908) Single327Blocks.prefixBlockLength13 (by decide),
      Single327Blocks.drop_past (i := 2116) Single327Blocks.prefixBlockLength14 (by decide),
      Single327Blocks.drop_past (i := 1786) Single327Blocks.prefixBlockLength15 (by decide),
      Single327Blocks.drop_past (i := 994) Single327Blocks.prefixBlockLength16 (by decide)]
  rw [Single327Blocks.slice_left (i := 202) (width := 128) Single327Blocks.prefixBlockLength17 (by decide)]
  simp only [Single327Blocks.prefixBlock17, Single327Blocks.blockRows,
    ← List.map_drop, ← List.map_take] <;> rfl

#print axioms residual_window_25744_25872

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
