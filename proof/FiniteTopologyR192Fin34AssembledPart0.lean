module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192Fin34AssembledBefore4808
public import FiniteTopologyR192Fin34Assembled4808To5032
public import FiniteTopologyR192OriginalFin34Part0Gate5032To5064
public import FiniteTopologyR192OriginalFin34Part0Gate5064To5320
public import FiniteTopologyR192OriginalFin34Part0Gate5320To5576
public import FiniteTopologyR192OriginalFin34Part0Gate5576To5672
public import FiniteTopologyR192Fin34AssembledAfter5032
public import FiniteTopologyR192OriginalFin34Part0Gate5704To5960
public import FiniteTopologyR192OriginalFin34Part0Gate5960To6120
public import FiniteTopologyR192OriginalFin34Part0Gate6152To6184
public import FiniteTopologyR192OriginalFin34Part0Gate6280To6312
public import FiniteTopologyR192OriginalFin34Part0Gate6536To6792
public import FiniteTopologyR192OriginalFin34Part0Gate6792To7048
public import FiniteTopologyR192OriginalFin34Part0Gate7048To7304
public import FiniteTopologyR192OriginalFin34Part0Gate7304To7400
public import FiniteTopologyR192OriginalFin34Part0Gate7528To7784
public import FiniteTopologyR192OriginalFin34Part0Gate7784To8040
public import FiniteTopologyR192OriginalFin34Part0Gate8040To8296
public import FiniteTopologyR192OriginalFin34Part0Gate8296To8552
public import FiniteTopologyR192OriginalFin34Part0Gate8552To8584
public import FiniteTopologyR192OriginalFin34Part0Gate8616To8872
public import FiniteTopologyR192OriginalFin34Part0Gate8872To9000
import all FiniteTopologyLSWeakDeletionLevelLayouts
import all FiniteTopologyR192ThreeMinimaTwoMiddleFourReplay

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

/-- All original shape-327 part-zero layouts pass the same retained check. -/
theorem original_checked_part0 : first.all coveredCached = true := by
  have checked5032 : (first.take 5032).all coveredCached = true := by
    simpa only [show (4808 + 224 : Nat) = 5032 by rfl] using
      all_take_add first coveredCached (first := 4808) (width := 224)
        original_checked_part0_prefix_4808 original_checked_part0_window_4808_5032
  have checked5064 : (first.take 5064).all coveredCached = true := by
    simpa only [show (5032 + 32 : Nat) = 5064 by rfl] using
      all_take_add first coveredCached (first := 5032) (width := 32)
        checked5032 original_checked_part0_window_5032_5064
  have checked5320 : (first.take 5320).all coveredCached = true := by
    simpa only [show (5064 + 256 : Nat) = 5320 by rfl] using
      all_take_add first coveredCached (first := 5064) (width := 256)
        checked5064 original_checked_part0_window_5064_5320
  have checked5576 : (first.take 5576).all coveredCached = true := by
    simpa only [show (5320 + 256 : Nat) = 5576 by rfl] using
      all_take_add first coveredCached (first := 5320) (width := 256)
        checked5320 original_checked_part0_window_5320_5576
  have checked5672 : (first.take 5672).all coveredCached = true := by
    simpa only [show (5576 + 96 : Nat) = 5672 by rfl] using
      all_take_add first coveredCached (first := 5576) (width := 96)
        checked5576 original_checked_part0_window_5576_5672
  have checked5704 : (first.take 5704).all coveredCached = true := by
    simpa only [show (5672 + 32 : Nat) = 5704 by rfl] using
      all_take_add first coveredCached (first := 5672) (width := 32)
        checked5672 original_checked_part0_window_5672_5704
  have checked5960 : (first.take 5960).all coveredCached = true := by
    simpa only [show (5704 + 256 : Nat) = 5960 by rfl] using
      all_take_add first coveredCached (first := 5704) (width := 256)
        checked5704 original_checked_part0_window_5704_5960
  have checked6120 : (first.take 6120).all coveredCached = true := by
    simpa only [show (5960 + 160 : Nat) = 6120 by rfl] using
      all_take_add first coveredCached (first := 5960) (width := 160)
        checked5960 original_checked_part0_window_5960_6120
  have checked6152 : (first.take 6152).all coveredCached = true := by
    simpa only [show (6120 + 32 : Nat) = 6152 by rfl] using
      all_take_add first coveredCached (first := 6120) (width := 32)
        checked6120 original_checked_part0_window_6120_6152
  have checked6184 : (first.take 6184).all coveredCached = true := by
    simpa only [show (6152 + 32 : Nat) = 6184 by rfl] using
      all_take_add first coveredCached (first := 6152) (width := 32)
        checked6152 original_checked_part0_window_6152_6184
  have checked6280 : (first.take 6280).all coveredCached = true := by
    simpa only [show (6184 + 96 : Nat) = 6280 by rfl] using
      all_take_add first coveredCached (first := 6184) (width := 96)
        checked6184 original_checked_part0_window_6184_6280
  have checked6312 : (first.take 6312).all coveredCached = true := by
    simpa only [show (6280 + 32 : Nat) = 6312 by rfl] using
      all_take_add first coveredCached (first := 6280) (width := 32)
        checked6280 original_checked_part0_window_6280_6312
  have checked6440 : (first.take 6440).all coveredCached = true := by
    simpa only [show (6312 + 128 : Nat) = 6440 by rfl] using
      all_take_add first coveredCached (first := 6312) (width := 128)
        checked6312 original_checked_part0_window_6312_6440
  have checked6536 : (first.take 6536).all coveredCached = true := by
    simpa only [show (6440 + 96 : Nat) = 6536 by rfl] using
      all_take_add first coveredCached (first := 6440) (width := 96)
        checked6440 original_checked_part0_window_6440_6536
  have checked6792 : (first.take 6792).all coveredCached = true := by
    simpa only [show (6536 + 256 : Nat) = 6792 by rfl] using
      all_take_add first coveredCached (first := 6536) (width := 256)
        checked6536 original_checked_part0_window_6536_6792
  have checked7048 : (first.take 7048).all coveredCached = true := by
    simpa only [show (6792 + 256 : Nat) = 7048 by rfl] using
      all_take_add first coveredCached (first := 6792) (width := 256)
        checked6792 original_checked_part0_window_6792_7048
  have checked7304 : (first.take 7304).all coveredCached = true := by
    simpa only [show (7048 + 256 : Nat) = 7304 by rfl] using
      all_take_add first coveredCached (first := 7048) (width := 256)
        checked7048 original_checked_part0_window_7048_7304
  have checked7400 : (first.take 7400).all coveredCached = true := by
    simpa only [show (7304 + 96 : Nat) = 7400 by rfl] using
      all_take_add first coveredCached (first := 7304) (width := 96)
        checked7304 original_checked_part0_window_7304_7400
  have checked7528 : (first.take 7528).all coveredCached = true := by
    simpa only [show (7400 + 128 : Nat) = 7528 by rfl] using
      all_take_add first coveredCached (first := 7400) (width := 128)
        checked7400 original_checked_part0_window_7400_7528
  have checked7784 : (first.take 7784).all coveredCached = true := by
    simpa only [show (7528 + 256 : Nat) = 7784 by rfl] using
      all_take_add first coveredCached (first := 7528) (width := 256)
        checked7528 original_checked_part0_window_7528_7784
  have checked8040 : (first.take 8040).all coveredCached = true := by
    simpa only [show (7784 + 256 : Nat) = 8040 by rfl] using
      all_take_add first coveredCached (first := 7784) (width := 256)
        checked7784 original_checked_part0_window_7784_8040
  have checked8296 : (first.take 8296).all coveredCached = true := by
    simpa only [show (8040 + 256 : Nat) = 8296 by rfl] using
      all_take_add first coveredCached (first := 8040) (width := 256)
        checked8040 original_checked_part0_window_8040_8296
  have checked8552 : (first.take 8552).all coveredCached = true := by
    simpa only [show (8296 + 256 : Nat) = 8552 by rfl] using
      all_take_add first coveredCached (first := 8296) (width := 256)
        checked8296 original_checked_part0_window_8296_8552
  have checked8584 : (first.take 8584).all coveredCached = true := by
    simpa only [show (8552 + 32 : Nat) = 8584 by rfl] using
      all_take_add first coveredCached (first := 8552) (width := 32)
        checked8552 original_checked_part0_window_8552_8584
  have checked8616 : (first.take 8616).all coveredCached = true := by
    simpa only [show (8584 + 32 : Nat) = 8616 by rfl] using
      all_take_add first coveredCached (first := 8584) (width := 32)
        checked8584 original_checked_part0_window_8584_8616
  have checked8872 : (first.take 8872).all coveredCached = true := by
    simpa only [show (8616 + 256 : Nat) = 8872 by rfl] using
      all_take_add first coveredCached (first := 8616) (width := 256)
        checked8616 original_checked_part0_window_8616_8872
  have checked9000 : (first.take 9000).all coveredCached = true := by
    simpa only [show (8872 + 128 : Nat) = 9000 by rfl] using
      all_take_add first coveredCached (first := 8872) (width := 128)
        checked8872 original_checked_part0_window_8872_9000
  have bound : first.length ≤ 9000 := List.length_take_le 9000 raw
  rwa [List.take_of_length_le bound] at checked9000

#print axioms original_checked_part0

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
