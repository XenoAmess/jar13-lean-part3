module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0928To0936
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0928Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0928 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0928 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0928Mark00]; decide +kernel

theorem checkedPart2Row0928Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0928 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0928 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0928Mark01]; decide +kernel

theorem checkedPart2Row0928Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0928 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0928 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0928Mark02]; decide +kernel

theorem checkedPart2Row0928Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0928 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0928 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0928Mark03]; decide +kernel

theorem checkedPart2Row0928Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0928 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0928 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0928Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0928 : indexedFinalGate seedPart2Row0928 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0928) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0928Mark00, checkedPart2Row0928Mark01, checkedPart2Row0928Mark02, checkedPart2Row0928Mark03, checkedPart2Row0928Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0928

theorem checkedPart2Row0929Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0929 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0929 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0929Mark00]; decide +kernel

theorem checkedPart2Row0929Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0929 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0929 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0929Mark01]; decide +kernel

theorem checkedPart2Row0929Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0929 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0929 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0929Mark02]; decide +kernel

theorem checkedPart2Row0929Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0929 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0929 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0929Mark03]; decide +kernel

theorem checkedPart2Row0929Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0929 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0929 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0929Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0929 : indexedFinalGate seedPart2Row0929 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0929) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0929Mark00, checkedPart2Row0929Mark01, checkedPart2Row0929Mark02, checkedPart2Row0929Mark03, checkedPart2Row0929Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0929

theorem checkedPart2Row0930Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0930 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0930 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0930Mark00]; decide +kernel

theorem checkedPart2Row0930Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0930 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0930 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0930Mark01]; decide +kernel

theorem checkedPart2Row0930Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0930 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0930 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0930Mark02]; decide +kernel

theorem checkedPart2Row0930Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0930 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0930 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0930Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0930 : indexedFinalGate seedPart2Row0930 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0930) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0930Mark00, checkedPart2Row0930Mark01, checkedPart2Row0930Mark02, checkedPart2Row0930Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0930

theorem checkedPart2Row0931Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0931 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0931 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0931Mark00]; decide +kernel

theorem checkedPart2Row0931Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0931 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0931 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0931Mark01]; decide +kernel

theorem checkedPart2Row0931Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0931 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0931 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0931Mark02]; decide +kernel

theorem checkedPart2Row0931Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0931 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0931 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0931Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0931 : indexedFinalGate seedPart2Row0931 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0931) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0931Mark00, checkedPart2Row0931Mark01, checkedPart2Row0931Mark02, checkedPart2Row0931Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0931

theorem checkedPart2Row0932Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0932 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0932 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0932Mark00]; decide +kernel

theorem checkedPart2Row0932Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0932 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0932 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0932Mark01]; decide +kernel

theorem checkedPart2Row0932Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0932 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0932 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0932Mark02]; decide +kernel

theorem checkedPart2Row0932Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0932 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0932 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0932Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0932 : indexedFinalGate seedPart2Row0932 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0932) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0932Mark00, checkedPart2Row0932Mark01, checkedPart2Row0932Mark02, checkedPart2Row0932Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0932

theorem checkedPart2Row0933Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0933 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0933 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0933Mark00]; decide +kernel

theorem checkedPart2Row0933Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0933 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0933 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0933Mark01]; decide +kernel

theorem checkedPart2Row0933Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0933 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0933 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0933Mark02]; decide +kernel

theorem checkedPart2Row0933Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0933 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0933 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0933Mark03]; decide +kernel

theorem checkedPart2Row0933Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0933 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0933 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0933Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0933 : indexedFinalGate seedPart2Row0933 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0933) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0933Mark00, checkedPart2Row0933Mark01, checkedPart2Row0933Mark02, checkedPart2Row0933Mark03, checkedPart2Row0933Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0933

theorem checkedPart2Row0934Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0934 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0934 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0934Mark00]; decide +kernel

theorem checkedPart2Row0934Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0934 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0934 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0934Mark01]; decide +kernel

theorem checkedPart2Row0934Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0934 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0934 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0934Mark02]; decide +kernel

theorem checkedPart2Row0934Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0934 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0934 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0934Mark03]; decide +kernel

theorem checkedPart2Row0934Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0934 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0934 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0934Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0934 : indexedFinalGate seedPart2Row0934 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0934) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0934Mark00, checkedPart2Row0934Mark01, checkedPart2Row0934Mark02, checkedPart2Row0934Mark03, checkedPart2Row0934Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0934

theorem checkedPart2Row0935Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0935 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0935 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0935Mark00]; decide +kernel

theorem checkedPart2Row0935Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0935 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0935 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0935Mark01]; decide +kernel

theorem checkedPart2Row0935Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0935 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0935 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0935Mark02]; decide +kernel

theorem checkedPart2Row0935Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0935 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0935 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0935Mark03]; decide +kernel

theorem checkedPart2Row0935Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0935 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0935 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0935Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0935 : indexedFinalGate seedPart2Row0935 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0935) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0935Mark00, checkedPart2Row0935Mark01, checkedPart2Row0935Mark02, checkedPart2Row0935Mark03, checkedPart2Row0935Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0935

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
