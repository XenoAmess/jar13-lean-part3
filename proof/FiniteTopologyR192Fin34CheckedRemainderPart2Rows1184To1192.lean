module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows1184To1192
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row1184Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1184 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1184 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1184Mark00]; decide +kernel

theorem checkedPart2Row1184Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1184 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1184 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1184Mark01]; decide +kernel

theorem checkedPart2Row1184Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1184 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1184 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1184Mark02]; decide +kernel

theorem checkedPart2Row1184Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1184 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1184 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1184Mark03]; decide +kernel

theorem checkedPart2Row1184Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1184 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1184 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1184Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1184 : indexedFinalGate seedPart2Row1184 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1184) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1184Mark00, checkedPart2Row1184Mark01, checkedPart2Row1184Mark02, checkedPart2Row1184Mark03, checkedPart2Row1184Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1184

theorem checkedPart2Row1185Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1185 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1185 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1185Mark00]; decide +kernel

theorem checkedPart2Row1185Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1185 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1185 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1185Mark01]; decide +kernel

theorem checkedPart2Row1185Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1185 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1185 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1185Mark02]; decide +kernel

theorem checkedPart2Row1185Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1185 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1185 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1185Mark03]; decide +kernel

theorem checkedPart2Row1185Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1185 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1185 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1185Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1185 : indexedFinalGate seedPart2Row1185 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1185) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1185Mark00, checkedPart2Row1185Mark01, checkedPart2Row1185Mark02, checkedPart2Row1185Mark03, checkedPart2Row1185Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1185

theorem checkedPart2Row1186Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1186 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1186 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1186Mark00]; decide +kernel

theorem checkedPart2Row1186Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1186 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1186 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1186Mark01]; decide +kernel

theorem checkedPart2Row1186Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1186 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1186 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1186Mark02]; decide +kernel

theorem checkedPart2Row1186Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1186 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1186 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1186Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1186 : indexedFinalGate seedPart2Row1186 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1186) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1186Mark00, checkedPart2Row1186Mark01, checkedPart2Row1186Mark02, checkedPart2Row1186Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1186

theorem checkedPart2Row1187Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1187 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1187 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1187Mark00]; decide +kernel

theorem checkedPart2Row1187Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1187 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1187 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1187Mark01]; decide +kernel

theorem checkedPart2Row1187Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1187 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1187 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1187Mark02]; decide +kernel

theorem checkedPart2Row1187Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1187 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1187 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1187Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1187 : indexedFinalGate seedPart2Row1187 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1187) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1187Mark00, checkedPart2Row1187Mark01, checkedPart2Row1187Mark02, checkedPart2Row1187Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1187

theorem checkedPart2Row1188Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1188 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1188 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1188Mark00]; decide +kernel

theorem checkedPart2Row1188Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1188 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1188 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1188Mark01]; decide +kernel

theorem checkedPart2Row1188Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1188 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1188 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1188Mark02]; decide +kernel

theorem checkedPart2Row1188Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1188 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1188 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1188Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1188 : indexedFinalGate seedPart2Row1188 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1188) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1188Mark00, checkedPart2Row1188Mark01, checkedPart2Row1188Mark02, checkedPart2Row1188Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1188

theorem checkedPart2Row1189Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1189 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1189 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1189Mark00]; decide +kernel

theorem checkedPart2Row1189Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1189 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1189 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1189Mark01]; decide +kernel

theorem checkedPart2Row1189Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1189 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1189 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1189Mark02]; decide +kernel

theorem checkedPart2Row1189Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1189 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1189 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1189Mark03]; decide +kernel

theorem checkedPart2Row1189Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1189 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1189 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1189Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1189 : indexedFinalGate seedPart2Row1189 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1189) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1189Mark00, checkedPart2Row1189Mark01, checkedPart2Row1189Mark02, checkedPart2Row1189Mark03, checkedPart2Row1189Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1189

theorem checkedPart2Row1190Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1190 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1190 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1190Mark00]; decide +kernel

theorem checkedPart2Row1190Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1190 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1190 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1190Mark01]; decide +kernel

theorem checkedPart2Row1190Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1190 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1190 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1190Mark02]; decide +kernel

theorem checkedPart2Row1190Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1190 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1190 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1190Mark03]; decide +kernel

theorem checkedPart2Row1190Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1190 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1190 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1190Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1190 : indexedFinalGate seedPart2Row1190 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1190) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1190Mark00, checkedPart2Row1190Mark01, checkedPart2Row1190Mark02, checkedPart2Row1190Mark03, checkedPart2Row1190Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1190

theorem checkedPart2Row1191Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1191 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1191 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1191Mark00]; decide +kernel

theorem checkedPart2Row1191Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1191 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1191 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1191Mark01]; decide +kernel

theorem checkedPart2Row1191Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1191 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1191 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1191Mark02]; decide +kernel

theorem checkedPart2Row1191Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1191 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1191 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1191Mark03]; decide +kernel

theorem checkedPart2Row1191Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row1191 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row1191 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row1191Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_1191 : indexedFinalGate seedPart2Row1191 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row1191) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row1191Mark00, checkedPart2Row1191Mark01, checkedPart2Row1191Mark02, checkedPart2Row1191Mark03, checkedPart2Row1191Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_1191

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
