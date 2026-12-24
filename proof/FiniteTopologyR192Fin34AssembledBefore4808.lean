module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192OriginalShape327FirstLayoutWindow
public import FiniteTopologyR192OriginalShape327Part0Window0008To0040
public import FiniteTopologyR192OriginalShape327Part0Window0040To0072
public import FiniteTopologyR192OriginalShape327Part0Window0072To0200
public import FiniteTopologyR192OriginalShape327Part0Window0200To0328
public import FiniteTopologyR192OriginalShape327Part0Window0328To0840
public import FiniteTopologyR192OriginalShape327Part0Window0840To1352
public import FiniteTopologyR192OriginalShape327Part0Window1352To1864
public import FiniteTopologyR192OriginalShape327Part0Window1864To1992
public import FiniteTopologyR192OriginalShape327Part0Window1992To2120
public import FiniteTopologyR192OriginalShape327Part0Window2120To2248
public import FiniteTopologyR192OriginalShape327Part0Window2248To2760
public import FiniteTopologyR192OriginalShape327Part0Window2760To3272
public import FiniteTopologyR192OriginalShape327Part0Window3272To3784
public import FiniteTopologyR192OriginalShape327Part0Window3784To4296
public import FiniteTopologyR192OriginalShape327Part0Window4296To4552
public import FiniteTopologyR192IndexedAttachmentLayout4552To4808
import all FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

/-- The exact first 4,808 rows of original shape-327 part zero. -/
theorem original_checked_part0_prefix_4808 :
    (first.take 4808).all coveredCached = true := by
  have checked0040 : (first.take 40).all coveredCached = true := by
    simpa only [show (8 + 32 : Nat) = 40 by rfl] using
      all_take_add first coveredCached (first := 8) (width := 32)
        original_checked_part0_start original_checked_part0_window_0008_0040
  have checked0072 : (first.take 72).all coveredCached = true := by
    simpa only [show (40 + 32 : Nat) = 72 by rfl] using
      all_take_add first coveredCached (first := 40) (width := 32)
        checked0040 original_checked_part0_window_0040_0072
  have checked0200 : (first.take 200).all coveredCached = true := by
    simpa only [show (72 + 128 : Nat) = 200 by rfl] using
      all_take_add first coveredCached (first := 72) (width := 128)
        checked0072 original_checked_part0_window_0072_0200
  have checked0328 : (first.take 328).all coveredCached = true := by
    simpa only [show (200 + 128 : Nat) = 328 by rfl] using
      all_take_add first coveredCached (first := 200) (width := 128)
        checked0200 original_checked_part0_window_0200_0328
  have checked0840 : (first.take 840).all coveredCached = true := by
    simpa only [show (328 + 512 : Nat) = 840 by rfl] using
      all_take_add first coveredCached (first := 328) (width := 512)
        checked0328 original_checked_part0_window_0328_0840
  have checked1352 : (first.take 1352).all coveredCached = true := by
    simpa only [show (840 + 512 : Nat) = 1352 by rfl] using
      all_take_add first coveredCached (first := 840) (width := 512)
        checked0840 original_checked_part0_window_0840_1352
  have checked1864 : (first.take 1864).all coveredCached = true := by
    simpa only [show (1352 + 512 : Nat) = 1864 by rfl] using
      all_take_add first coveredCached (first := 1352) (width := 512)
        checked1352 original_checked_part0_window_1352_1864
  have checked1992 : (first.take 1992).all coveredCached = true := by
    simpa only [show (1864 + 128 : Nat) = 1992 by rfl] using
      all_take_add first coveredCached (first := 1864) (width := 128)
        checked1864 original_checked_part0_window_1864_1992
  have checked2120 : (first.take 2120).all coveredCached = true := by
    simpa only [show (1992 + 128 : Nat) = 2120 by rfl] using
      all_take_add first coveredCached (first := 1992) (width := 128)
        checked1992 original_checked_part0_window_1992_2120
  have checked2248 : (first.take 2248).all coveredCached = true := by
    simpa only [show (2120 + 128 : Nat) = 2248 by rfl] using
      all_take_add first coveredCached (first := 2120) (width := 128)
        checked2120 original_checked_part0_window_2120_2248
  have checked2760 : (first.take 2760).all coveredCached = true := by
    simpa only [show (2248 + 512 : Nat) = 2760 by rfl] using
      all_take_add first coveredCached (first := 2248) (width := 512)
        checked2248 original_checked_part0_window_2248_2760
  have checked3272 : (first.take 3272).all coveredCached = true := by
    simpa only [show (2760 + 512 : Nat) = 3272 by rfl] using
      all_take_add first coveredCached (first := 2760) (width := 512)
        checked2760 original_checked_part0_window_2760_3272
  have checked3784 : (first.take 3784).all coveredCached = true := by
    simpa only [show (3272 + 512 : Nat) = 3784 by rfl] using
      all_take_add first coveredCached (first := 3272) (width := 512)
        checked3272 original_checked_part0_window_3272_3784
  have checked4296 : (first.take 4296).all coveredCached = true := by
    simpa only [show (3784 + 512 : Nat) = 4296 by rfl] using
      all_take_add first coveredCached (first := 3784) (width := 512)
        checked3784 original_checked_part0_window_3784_4296
  have checked4552 : (first.take 4552).all coveredCached = true := by
    simpa only [show (4296 + 256 : Nat) = 4552 by rfl] using
      all_take_add first coveredCached (first := 4296) (width := 256)
        checked4296 original_checked_part0_window_4296_4552
  have checked4808 : (first.take 4808).all coveredCached = true := by
    simpa only [show (4552 + 256 : Nat) = 4808 by rfl] using
      all_take_add first coveredCached (first := 4552) (width := 256)
        checked4552 original_checked_part0_window_4552_4808
  exact checked4808

#print axioms original_checked_part0_prefix_4808

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
