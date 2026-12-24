module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192IndexedAttachment4552Window4552
public import FiniteTopologyR192IndexedAttachment4552Window4584
public import FiniteTopologyR192IndexedAttachment4552Window4616
public import FiniteTopologyR192IndexedAttachment4552Window4648
public import FiniteTopologyR192IndexedAttachment4552Window4680
public import FiniteTopologyR192IndexedAttachment4552Window4712
public import FiniteTopologyR192IndexedAttachment4552Window4744
public import FiniteTopologyR192IndexedAttachment4552Window4776
public import FiniteTopologyR192IndexedAttachment4552Seed00
public import FiniteTopologyR192IndexedAttachment4552Seed01
public import FiniteTopologyR192IndexedAttachment4552Seed02
public import FiniteTopologyR192IndexedAttachment4552Seed03
public import FiniteTopologyR192IndexedAttachment4552Seed04
public import FiniteTopologyR192IndexedAttachment4552Seed05
public import FiniteTopologyR192IndexedAttachment4552Seed06
public import FiniteTopologyR192IndexedAttachment4552Seed07
public import FiniteTopologyR192IndexedAttachment4552Seed08
public import FiniteTopologyR192IndexedAttachment4552Seed09
public import FiniteTopologyR192IndexedAttachment4552Seed10
public import FiniteTopologyR192IndexedAttachment4552Seed11
public import FiniteTopologyR192IndexedAttachment4552Seed12
public import FiniteTopologyR192IndexedAttachment4552Seed13
public import FiniteTopologyR192IndexedAttachment4552Seed14
public import FiniteTopologyR192IndexedAttachment4552Seed15

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000
set_option maxHeartbeats 0

private theorem original_4552_window_4616_checked :
    (((first.drop 4552).drop 64).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_4552_window_4616]
  have row00 : indexedFinalGate [3128, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_00
  have row01 : indexedFinalGate [3640, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_01
  have row02 : indexedFinalGate [3640, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_02
  have row03 : indexedFinalGate [3640, 4040, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_03
  have row04 : indexedFinalGate [3640, 4040, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_04
  have row05 : indexedFinalGate [3640, 4040, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_05
  simp only [residualRows4552Window4616, List.all_cons, List.all_nil,
    row00, row01, row02, row03, row04, row05, Bool.true_and]

private theorem original_4552_window_4648_checked :
    (((first.drop 4552).drop 96).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_4552_window_4648]
  have row06 : indexedFinalGate [3896, 4040, 4080, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_06
  have row07 : indexedFinalGate [3896, 4040, 4080, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_07
  have row08 : indexedFinalGate [3896, 4040, 4080, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_08
  have row09 : indexedFinalGate [3896, 4040, 4080, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_09
  have row10 : indexedFinalGate [3896, 4040, 4080, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_10
  have row11 : indexedFinalGate [3896, 4040, 4080, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_11
  have row12 : indexedFinalGate [3896, 4040, 4080, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_12
  have row13 : indexedFinalGate [3896, 4040, 4080, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_13
  have row14 : indexedFinalGate [3896, 4040, 4080, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_14
  have row15 : indexedFinalGate [3896, 4040, 4080, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_4552_seed_15
  simp only [residualRows4552Window4648, List.all_cons, List.all_nil,
    row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, Bool.true_and]

theorem original_checked_part0_window_4552_4808 :
    ((first.drop 4552).take 256).all coveredCached = true := by
  have through32 : ((first.drop 4552).take 32).all coveredCached = true := by
    simpa only [List.drop_zero] using original_4552_window_4552_checked
  have through64 : ((first.drop 4552).take 64).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 32) (width := 32)
      through32 original_4552_window_4584_checked
    simpa only [show (32 + 32 : Nat) = 64 by rfl] using checked
  have through96 : ((first.drop 4552).take 96).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 64) (width := 32)
      through64 original_4552_window_4616_checked
    simpa only [show (64 + 32 : Nat) = 96 by rfl] using checked
  have through128 : ((first.drop 4552).take 128).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 96) (width := 32)
      through96 original_4552_window_4648_checked
    simpa only [show (96 + 32 : Nat) = 128 by rfl] using checked
  have through160 : ((first.drop 4552).take 160).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 128) (width := 32)
      through128 original_4552_window_4680_checked
    simpa only [show (128 + 32 : Nat) = 160 by rfl] using checked
  have through192 : ((first.drop 4552).take 192).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 160) (width := 32)
      through160 original_4552_window_4712_checked
    simpa only [show (160 + 32 : Nat) = 192 by rfl] using checked
  have through224 : ((first.drop 4552).take 224).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 192) (width := 32)
      through192 original_4552_window_4744_checked
    simpa only [show (192 + 32 : Nat) = 224 by rfl] using checked
  have through256 : ((first.drop 4552).take 256).all coveredCached = true := by
    have checked := all_take_add (first.drop 4552) coveredCached (first := 224) (width := 32)
      through224 original_4552_window_4776_checked
    simpa only [show (224 + 32 : Nat) = 256 by rfl] using checked
  exact through256

#print axioms original_checked_part0_window_4552_4808

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
