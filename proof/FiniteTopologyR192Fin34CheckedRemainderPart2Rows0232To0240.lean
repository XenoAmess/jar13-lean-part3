module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0232To0240
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0232Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0232 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0232 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0232Mark00]; decide +kernel

theorem checkedPart2Row0232Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0232 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0232 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0232Mark01]; decide +kernel

theorem checkedPart2Row0232Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0232 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0232 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0232Mark02]; decide +kernel

theorem checkedPart2Row0232Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0232 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0232 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0232Mark03]; decide +kernel

theorem checkedPart2Row0232Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0232 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0232 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0232Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0232 : indexedFinalGate seedPart2Row0232 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0232) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0232Mark00, checkedPart2Row0232Mark01, checkedPart2Row0232Mark02, checkedPart2Row0232Mark03, checkedPart2Row0232Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0232

theorem checkedPart2Row0233Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0233 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0233 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0233Mark00]; decide +kernel

theorem checkedPart2Row0233Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0233 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0233 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0233Mark01]; decide +kernel

theorem checkedPart2Row0233Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0233 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0233 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0233Mark02]; decide +kernel

theorem checkedPart2Row0233Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0233 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0233 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0233Mark03]; decide +kernel

theorem checkedPart2Row0233Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0233 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0233 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0233Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0233 : indexedFinalGate seedPart2Row0233 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0233) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0233Mark00, checkedPart2Row0233Mark01, checkedPart2Row0233Mark02, checkedPart2Row0233Mark03, checkedPart2Row0233Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0233

theorem checkedPart2Row0234Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0234 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0234 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0234Mark00]; decide +kernel

theorem checkedPart2Row0234Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0234 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0234 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0234Mark01]; decide +kernel

theorem checkedPart2Row0234Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0234 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0234 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0234Mark02]; decide +kernel

theorem checkedPart2Row0234Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0234 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0234 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0234Mark03]; decide +kernel

theorem checkedPart2Row0234Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0234 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0234 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0234Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0234 : indexedFinalGate seedPart2Row0234 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0234) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0234Mark00, checkedPart2Row0234Mark01, checkedPart2Row0234Mark02, checkedPart2Row0234Mark03, checkedPart2Row0234Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0234

theorem checkedPart2Row0235Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0235 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0235 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0235Mark00]; decide +kernel

theorem checkedPart2Row0235Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0235 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0235 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0235Mark01]; decide +kernel

theorem checkedPart2Row0235Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0235 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0235 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0235Mark02]; decide +kernel

theorem checkedPart2Row0235Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0235 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0235 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0235Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0235 : indexedFinalGate seedPart2Row0235 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0235) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0235Mark00, checkedPart2Row0235Mark01, checkedPart2Row0235Mark02, checkedPart2Row0235Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0235

theorem checkedPart2Row0236Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0236 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0236 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0236Mark00]; decide +kernel

theorem checkedPart2Row0236Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0236 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0236 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0236Mark01]; decide +kernel

theorem checkedPart2Row0236Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0236 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0236 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0236Mark02]; decide +kernel

theorem checkedPart2Row0236Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0236 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0236 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0236Mark03]; decide +kernel

theorem checkedPart2Row0236Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0236 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0236 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0236Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0236 : indexedFinalGate seedPart2Row0236 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0236) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0236Mark00, checkedPart2Row0236Mark01, checkedPart2Row0236Mark02, checkedPart2Row0236Mark03, checkedPart2Row0236Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0236

theorem checkedPart2Row0237Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0237 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0237 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0237Mark00]; decide +kernel

theorem checkedPart2Row0237Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0237 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0237 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0237Mark01]; decide +kernel

theorem checkedPart2Row0237Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0237 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0237 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0237Mark02]; decide +kernel

theorem checkedPart2Row0237Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0237 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0237 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0237Mark03]; decide +kernel

theorem checkedPart2Row0237Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0237 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0237 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0237Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0237 : indexedFinalGate seedPart2Row0237 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0237) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0237Mark00, checkedPart2Row0237Mark01, checkedPart2Row0237Mark02, checkedPart2Row0237Mark03, checkedPart2Row0237Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0237

theorem checkedPart2Row0238Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0238 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0238 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0238Mark00]; decide +kernel

theorem checkedPart2Row0238Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0238 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0238 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0238Mark01]; decide +kernel

theorem checkedPart2Row0238Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0238 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0238 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0238Mark02]; decide +kernel

theorem checkedPart2Row0238Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0238 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0238 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0238Mark03]; decide +kernel

theorem checkedPart2Row0238Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0238 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0238 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0238Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0238 : indexedFinalGate seedPart2Row0238 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0238) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0238Mark00, checkedPart2Row0238Mark01, checkedPart2Row0238Mark02, checkedPart2Row0238Mark03, checkedPart2Row0238Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0238

theorem checkedPart2Row0239Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0239 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0239 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0239Mark00]; decide +kernel

theorem checkedPart2Row0239Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0239 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0239 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0239Mark01]; decide +kernel

theorem checkedPart2Row0239Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0239 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0239 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0239Mark02]; decide +kernel

theorem checkedPart2Row0239Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0239 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0239 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0239Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0239 : indexedFinalGate seedPart2Row0239 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0239) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0239Mark00, checkedPart2Row0239Mark01, checkedPart2Row0239Mark02, checkedPart2Row0239Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0239

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
