module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0184To0192
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0184Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0184 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0184 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0184Mark00]; decide +kernel

theorem checkedPart2Row0184Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0184 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0184 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0184Mark01]; decide +kernel

theorem checkedPart2Row0184Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0184 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0184 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0184Mark02]; decide +kernel

theorem checkedPart2Row0184Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0184 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0184 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0184Mark03]; decide +kernel

theorem checkedPart2Row0184Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0184 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0184 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0184Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0184 : indexedFinalGate seedPart2Row0184 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0184) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0184Mark00, checkedPart2Row0184Mark01, checkedPart2Row0184Mark02, checkedPart2Row0184Mark03, checkedPart2Row0184Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0184

theorem checkedPart2Row0185Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0185 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0185 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0185Mark00]; decide +kernel

theorem checkedPart2Row0185Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0185 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0185 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0185Mark01]; decide +kernel

theorem checkedPart2Row0185Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0185 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0185 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0185Mark02]; decide +kernel

theorem checkedPart2Row0185Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0185 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0185 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0185Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0185 : indexedFinalGate seedPart2Row0185 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0185) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0185Mark00, checkedPart2Row0185Mark01, checkedPart2Row0185Mark02, checkedPart2Row0185Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0185

theorem checkedPart2Row0186Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0186 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0186 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0186Mark00]; decide +kernel

theorem checkedPart2Row0186Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0186 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0186 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0186Mark01]; decide +kernel

theorem checkedPart2Row0186Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0186 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0186 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0186Mark02]; decide +kernel

theorem checkedPart2Row0186Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0186 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0186 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0186Mark03]; decide +kernel

theorem checkedPart2Row0186Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0186 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0186 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0186Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0186 : indexedFinalGate seedPart2Row0186 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0186) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0186Mark00, checkedPart2Row0186Mark01, checkedPart2Row0186Mark02, checkedPart2Row0186Mark03, checkedPart2Row0186Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0186

theorem checkedPart2Row0187Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0187 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0187 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0187Mark00]; decide +kernel

theorem checkedPart2Row0187Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0187 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0187 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0187Mark01]; decide +kernel

theorem checkedPart2Row0187Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0187 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0187 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0187Mark02]; decide +kernel

theorem checkedPart2Row0187Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0187 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0187 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0187Mark03]; decide +kernel

theorem checkedPart2Row0187Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0187 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0187 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0187Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0187 : indexedFinalGate seedPart2Row0187 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0187) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0187Mark00, checkedPart2Row0187Mark01, checkedPart2Row0187Mark02, checkedPart2Row0187Mark03, checkedPart2Row0187Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0187

theorem checkedPart2Row0188Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0188 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0188 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0188Mark00]; decide +kernel

theorem checkedPart2Row0188Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0188 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0188 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0188Mark01]; decide +kernel

theorem checkedPart2Row0188Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0188 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0188 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0188Mark02]; decide +kernel

theorem checkedPart2Row0188Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0188 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0188 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0188Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0188 : indexedFinalGate seedPart2Row0188 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0188) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0188Mark00, checkedPart2Row0188Mark01, checkedPart2Row0188Mark02, checkedPart2Row0188Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0188

theorem checkedPart2Row0189Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0189 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0189 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0189Mark00]; decide +kernel

theorem checkedPart2Row0189Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0189 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0189 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0189Mark01]; decide +kernel

theorem checkedPart2Row0189Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0189 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0189 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0189Mark02]; decide +kernel

theorem checkedPart2Row0189Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0189 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0189 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0189Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0189 : indexedFinalGate seedPart2Row0189 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0189) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0189Mark00, checkedPart2Row0189Mark01, checkedPart2Row0189Mark02, checkedPart2Row0189Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0189

theorem checkedPart2Row0190Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0190 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0190 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0190Mark00]; decide +kernel

theorem checkedPart2Row0190Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0190 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0190 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0190Mark01]; decide +kernel

theorem checkedPart2Row0190Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0190 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0190 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0190Mark02]; decide +kernel

theorem checkedPart2Row0190Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0190 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0190 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0190Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0190 : indexedFinalGate seedPart2Row0190 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0190) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0190Mark00, checkedPart2Row0190Mark01, checkedPart2Row0190Mark02, checkedPart2Row0190Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0190

theorem checkedPart2Row0191Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0191 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0191 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0191Mark00]; decide +kernel

theorem checkedPart2Row0191Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0191 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0191 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0191Mark01]; decide +kernel

theorem checkedPart2Row0191Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0191 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0191 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0191Mark02]; decide +kernel

theorem checkedPart2Row0191Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0191 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0191 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0191Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0191 : indexedFinalGate seedPart2Row0191 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0191) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0191Mark00, checkedPart2Row0191Mark01, checkedPart2Row0191Mark02, checkedPart2Row0191Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0191

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
