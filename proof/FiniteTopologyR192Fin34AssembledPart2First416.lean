module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192OriginalFin34Part2Gate18000To18256
public import FiniteTopologyR192OriginalFin34Part2Gate18256To18288
public import FiniteTopologyR192IndexedAttachmentPart2Gate18288To18352
public import FiniteTopologyR192OriginalFin34Part2Gate18352To18416
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0000To0008
public import FiniteTopologyR192Fin34CheckedRemainderPart2Rows0008To0016
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part2_window_18288_18352 :
    ((third.drop 288).take 64).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part2_window_18288_18352]
  have row0000 : indexedFinalGate [3184, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0000
  have row0001 : indexedFinalGate [3696, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0001
  have row0002 : indexedFinalGate [3696, 4008, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0002
  have row0003 : indexedFinalGate [3696, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0003
  have row0004 : indexedFinalGate [3952, 4008, 4056, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0004
  have row0005 : indexedFinalGate [3952, 4008, 4056, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0005
  have row0006 : indexedFinalGate [3952, 4008, 4056, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0006
  have row0007 : indexedFinalGate [3952, 4008, 4056, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0007
  have row0008 : indexedFinalGate [3952, 4008, 4056, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0008
  have row0009 : indexedFinalGate [3952, 4008, 4056, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0009
  have row0010 : indexedFinalGate [3952, 4008, 4056, 3840, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0010
  have row0011 : indexedFinalGate [3952, 4008, 4056, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0011
  have row0012 : indexedFinalGate [3952, 4008, 4056, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part2_row_0012
  simp only [residualRowsPart2Window18288, List.all_cons, List.all_nil,
    row0000, row0001, row0002, row0003, row0004, row0005, row0006, row0007, row0008, row0009, row0010, row0011, row0012, Bool.true_and]

#print axioms original_checked_part2_window_18288_18352

/-- The first 416 original rows of the third Fin34 partition. -/
theorem original_checked_part2_prefix_416 :
    (third.take 416).all coveredCached = true := by
  have through256 : (third.take 256).all coveredCached = true := by
    simpa only [List.drop_zero] using original_checked_part2_window_18000_18256
  have through288 : (third.take 288).all coveredCached = true := by
    simpa only [show (256 + 32 : Nat) = 288 by rfl] using
      all_take_add third coveredCached (first := 256) (width := 32)
        through256 original_checked_part2_window_18256_18288
  have through352 : (third.take 352).all coveredCached = true := by
    simpa only [show (288 + 64 : Nat) = 352 by rfl] using
      all_take_add third coveredCached (first := 288) (width := 64)
        through288 original_checked_part2_window_18288_18352
  simpa only [show (352 + 64 : Nat) = 416 by rfl] using
    all_take_add third coveredCached (first := 352) (width := 64)
      through352 original_checked_part2_window_18352_18416

#print axioms original_checked_part2_prefix_416

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
