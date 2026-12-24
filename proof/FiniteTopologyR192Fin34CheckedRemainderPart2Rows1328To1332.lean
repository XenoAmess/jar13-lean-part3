module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1328To1332
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1328Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1328 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1328 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1328Mark00]; decide +kernel

theorem checkedPart2Row1328Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1328 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1328 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1328Mark01]; decide +kernel

theorem checkedPart2Row1328Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1328 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1328 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1328Mark02]; decide +kernel

theorem checkedPart2Row1328Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1328 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1328 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1328Mark03]; decide +kernel

theorem checkedPart2Row1328Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1328 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1328 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1328Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1328 : indexedFinalGate seedPart2Row1328 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1328) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1328Mark00, checkedPart2Row1328Mark01, checkedPart2Row1328Mark02, checkedPart2Row1328Mark03, checkedPart2Row1328Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1328

theorem checkedPart2Row1329Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1329 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1329 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1329Mark00]; decide +kernel

theorem checkedPart2Row1329Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1329 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1329 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1329Mark01]; decide +kernel

theorem checkedPart2Row1329Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1329 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1329 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1329Mark02]; decide +kernel

theorem checkedPart2Row1329Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1329 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1329 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1329Mark03]; decide +kernel

theorem checkedPart2Row1329Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1329 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1329 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1329Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1329 : indexedFinalGate seedPart2Row1329 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1329) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1329Mark00, checkedPart2Row1329Mark01, checkedPart2Row1329Mark02, checkedPart2Row1329Mark03, checkedPart2Row1329Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1329

theorem checkedPart2Row1330Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1330 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1330 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1330Mark00]; decide +kernel

theorem checkedPart2Row1330Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1330 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1330 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1330Mark01]; decide +kernel

theorem checkedPart2Row1330Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1330 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1330 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1330Mark02]; decide +kernel

theorem checkedPart2Row1330Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1330 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1330 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1330Mark03]; decide +kernel

theorem checkedPart2Row1330Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1330 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1330 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1330Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1330 : indexedFinalGate seedPart2Row1330 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1330) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1330Mark00, checkedPart2Row1330Mark01, checkedPart2Row1330Mark02, checkedPart2Row1330Mark03, checkedPart2Row1330Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1330

theorem checkedPart2Row1331Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1331 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1331 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1331Mark00]; decide +kernel

theorem checkedPart2Row1331Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1331 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1331 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1331Mark01]; decide +kernel

theorem checkedPart2Row1331Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1331 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1331 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1331Mark02]; decide +kernel

theorem checkedPart2Row1331Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1331 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1331 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1331Mark03]; decide +kernel

theorem checkedPart2Row1331Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1331 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1331 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1331Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1331 : indexedFinalGate seedPart2Row1331 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1331) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1331Mark00, checkedPart2Row1331Mark01, checkedPart2Row1331Mark02, checkedPart2Row1331Mark03, checkedPart2Row1331Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1331

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
