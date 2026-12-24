module

public import FiniteTopologyR192LayoutListChecks
public import FiniteTopologyR192OriginalFin34Part1Gate9000To9032
public import FiniteTopologyR192IndexedAttachmentPart1Gate9032To9064
public import FiniteTopologyR192OriginalFin34Part1Gate9064To9160
public import FiniteTopologyR192IndexedAttachmentPart1Gate9160To9256
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0000To0004
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0004To0012
public import FiniteTopologyR192Fin34CheckedRemainderPart1Rows0012To0020
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

set_option maxRecDepth 45000

theorem original_checked_part1_window_9032_9064 :
    ((second.drop 32).take 32).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part1_window_9032_9064]
  have row0000 : indexedFinalGate [3192, 3984, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0000
  simp only [residualRowsPart1Window9032, List.all_cons, List.all_nil,
    row0000, Bool.true_and]

#print axioms original_checked_part1_window_9032_9064

theorem original_checked_part1_window_9160_9256 :
    ((second.drop 160).take 96).all coveredCached = true := by
  apply indexedLayoutChecks_of_final_gate
  rw [original_residual_part1_window_9160_9256]
  have row0001 : indexedFinalGate [3128, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0001
  have row0002 : indexedFinalGate [3640, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0002
  have row0003 : indexedFinalGate [3640, 4048, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0003
  have row0004 : indexedFinalGate [3640, 4048, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0004
  have row0005 : indexedFinalGate [3640, 4048, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0005
  have row0006 : indexedFinalGate [3640, 4048, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0006
  have row0007 : indexedFinalGate [3896, 4048, 4072, 3072, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0007
  have row0008 : indexedFinalGate [3896, 4048, 4072, 2560, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0008
  have row0009 : indexedFinalGate [3896, 4048, 4072, 3584, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0009
  have row0010 : indexedFinalGate [3896, 4048, 4072, 3072, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0010
  have row0011 : indexedFinalGate [3896, 4048, 4072, 3584, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0011
  have row0012 : indexedFinalGate [3896, 4048, 4072, 768, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0012
  have row0013 : indexedFinalGate [3896, 4048, 4072, 2816, 3072, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0013
  have row0014 : indexedFinalGate [3896, 4048, 4072, 2304, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0014
  have row0015 : indexedFinalGate [3896, 4048, 4072, 3328, 3584, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0015
  have row0016 : indexedFinalGate [3896, 4048, 4072, 3072, 3840, 0, 0, 0, 0, 0, 0, 0] = true :=
    indexed_final_gate_part1_row_0016
  simp only [residualRowsPart1Window9160, List.all_cons, List.all_nil,
    row0001, row0002, row0003, row0004, row0005, row0006, row0007, row0008, row0009, row0010, row0011, row0012, row0013, row0014, row0015, row0016, Bool.true_and]

#print axioms original_checked_part1_window_9160_9256

/-- The first 256 original rows of the second Fin34 partition. -/
theorem original_checked_part1_prefix_256 :
    (second.take 256).all coveredCached = true := by
  have through32 : (second.take 32).all coveredCached = true := by
    simpa only [List.drop_zero] using original_checked_part1_window_9000_9032
  have through64 : (second.take 64).all coveredCached = true := by
    simpa only [show (32 + 32 : Nat) = 64 by rfl] using
      all_take_add second coveredCached (first := 32) (width := 32)
        through32 original_checked_part1_window_9032_9064
  have through160 : (second.take 160).all coveredCached = true := by
    simpa only [show (64 + 96 : Nat) = 160 by rfl] using
      all_take_add second coveredCached (first := 64) (width := 96)
        through64 original_checked_part1_window_9064_9160
  have through256 : (second.take 256).all coveredCached = true := by
    simpa only [show (160 + 96 : Nat) = 256 by rfl] using
      all_take_add second coveredCached (first := 160) (width := 96)
        through160 original_checked_part1_window_9160_9256
  exact through256

#print axioms original_checked_part1_prefix_256

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
