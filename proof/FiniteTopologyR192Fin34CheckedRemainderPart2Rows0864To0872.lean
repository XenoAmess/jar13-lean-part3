module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0864To0872
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0864Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0864 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0864 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0864Mark00]; decide +kernel

theorem checkedPart2Row0864Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0864 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0864 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0864Mark01]; decide +kernel

theorem checkedPart2Row0864Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0864 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0864 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0864Mark02]; decide +kernel

theorem checkedPart2Row0864Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0864 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0864 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0864Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0864 : indexedFinalGate seedPart2Row0864 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0864) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0864Mark00, checkedPart2Row0864Mark01, checkedPart2Row0864Mark02, checkedPart2Row0864Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0864

theorem checkedPart2Row0865Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0865 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0865 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0865Mark00]; decide +kernel

theorem checkedPart2Row0865Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0865 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0865 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0865Mark01]; decide +kernel

theorem checkedPart2Row0865Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0865 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0865 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0865Mark02]; decide +kernel

theorem checkedPart2Row0865Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0865 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0865 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0865Mark03]; decide +kernel

theorem indexed_final_gate_part2_row_0865 : indexedFinalGate seedPart2Row0865 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0865) =
      ([0, 1, 2, 3] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0865Mark00, checkedPart2Row0865Mark01, checkedPart2Row0865Mark02, checkedPart2Row0865Mark03, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0865

theorem checkedPart2Row0866Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0866 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0866 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0866Mark00]; decide +kernel

theorem checkedPart2Row0866Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0866 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0866 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0866Mark01]; decide +kernel

theorem checkedPart2Row0866Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0866 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0866 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0866Mark02]; decide +kernel

theorem checkedPart2Row0866Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0866 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0866 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0866Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0866 : indexedFinalGate seedPart2Row0866 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0866) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0866Mark00, checkedPart2Row0866Mark01, checkedPart2Row0866Mark02, checkedPart2Row0866Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0866

theorem checkedPart2Row0867Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0867 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0867 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0867Mark00]; decide +kernel

theorem checkedPart2Row0867Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0867 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0867 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0867Mark01]; decide +kernel

theorem checkedPart2Row0867Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0867 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0867 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0867Mark02]; decide +kernel

theorem checkedPart2Row0867Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0867 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0867 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0867Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0867 : indexedFinalGate seedPart2Row0867 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0867) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0867Mark00, checkedPart2Row0867Mark01, checkedPart2Row0867Mark02, checkedPart2Row0867Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0867

theorem checkedPart2Row0868Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0868 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0868 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0868Mark00]; decide +kernel

theorem checkedPart2Row0868Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0868 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0868 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0868Mark01]; decide +kernel

theorem checkedPart2Row0868Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0868 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0868 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0868Mark02]; decide +kernel

theorem checkedPart2Row0868Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0868 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0868 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0868Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0868 : indexedFinalGate seedPart2Row0868 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0868) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0868Mark00, checkedPart2Row0868Mark01, checkedPart2Row0868Mark02, checkedPart2Row0868Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0868

theorem checkedPart2Row0869Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0869 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0869 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0869Mark00]; decide +kernel

theorem checkedPart2Row0869Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0869 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0869 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0869Mark01]; decide +kernel

theorem checkedPart2Row0869Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0869 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0869 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0869Mark02]; decide +kernel

theorem checkedPart2Row0869Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0869 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0869 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0869Mark03]; decide +kernel

theorem checkedPart2Row0869Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0869 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0869 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0869Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0869 : indexedFinalGate seedPart2Row0869 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0869) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0869Mark00, checkedPart2Row0869Mark01, checkedPart2Row0869Mark02, checkedPart2Row0869Mark03, checkedPart2Row0869Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0869

theorem checkedPart2Row0870Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0870 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0870 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0870Mark00]; decide +kernel

theorem checkedPart2Row0870Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0870 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0870 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0870Mark01]; decide +kernel

theorem checkedPart2Row0870Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0870 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0870 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0870Mark02]; decide +kernel

theorem checkedPart2Row0870Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0870 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0870 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0870Mark03]; decide +kernel

theorem checkedPart2Row0870Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0870 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0870 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0870Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0870 : indexedFinalGate seedPart2Row0870 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0870) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0870Mark00, checkedPart2Row0870Mark01, checkedPart2Row0870Mark02, checkedPart2Row0870Mark03, checkedPart2Row0870Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0870

theorem checkedPart2Row0871Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0871 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0871 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0871Mark00]; decide +kernel

theorem checkedPart2Row0871Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0871 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0871 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0871Mark01]; decide +kernel

theorem checkedPart2Row0871Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0871 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0871 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0871Mark02]; decide +kernel

theorem checkedPart2Row0871Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0871 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0871 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0871Mark03]; decide +kernel

theorem checkedPart2Row0871Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0871 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0871 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0871Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0871 : indexedFinalGate seedPart2Row0871 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0871) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0871Mark00, checkedPart2Row0871Mark01, checkedPart2Row0871Mark02, checkedPart2Row0871Mark03, checkedPart2Row0871Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0871

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
