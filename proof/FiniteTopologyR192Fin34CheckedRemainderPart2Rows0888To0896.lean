module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0888To0896
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0888Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0888 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0888 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0888Mark00]; decide +kernel

theorem checkedPart2Row0888Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0888 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0888 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0888Mark01]; decide +kernel

theorem checkedPart2Row0888Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0888 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0888 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0888Mark02]; decide +kernel

theorem checkedPart2Row0888Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0888 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0888 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0888Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0888 : indexedFinalGate seedPart2Row0888 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0888) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0888Mark00, checkedPart2Row0888Mark01, checkedPart2Row0888Mark02, checkedPart2Row0888Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0888

theorem checkedPart2Row0889Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0889 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0889 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0889Mark00]; decide +kernel

theorem checkedPart2Row0889Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0889 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0889 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0889Mark01]; decide +kernel

theorem checkedPart2Row0889Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0889 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0889 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0889Mark02]; decide +kernel

theorem checkedPart2Row0889Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0889 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0889 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0889Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0889 : indexedFinalGate seedPart2Row0889 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0889) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0889Mark00, checkedPart2Row0889Mark01, checkedPart2Row0889Mark02, checkedPart2Row0889Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0889

theorem checkedPart2Row0890Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0890 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0890 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0890Mark00]; decide +kernel

theorem checkedPart2Row0890Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0890 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0890 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0890Mark01]; decide +kernel

theorem checkedPart2Row0890Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0890 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0890 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0890Mark02]; decide +kernel

theorem checkedPart2Row0890Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0890 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0890 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0890Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0890 : indexedFinalGate seedPart2Row0890 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0890) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0890Mark00, checkedPart2Row0890Mark01, checkedPart2Row0890Mark02, checkedPart2Row0890Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0890

theorem checkedPart2Row0891Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0891 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0891 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0891Mark00]; decide +kernel

theorem checkedPart2Row0891Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0891 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0891 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0891Mark01]; decide +kernel

theorem checkedPart2Row0891Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0891 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0891 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0891Mark02]; decide +kernel

theorem checkedPart2Row0891Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0891 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0891 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0891Mark03]; decide +kernel

theorem checkedPart2Row0891Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0891 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0891 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0891Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0891 : indexedFinalGate seedPart2Row0891 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0891) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0891Mark00, checkedPart2Row0891Mark01, checkedPart2Row0891Mark02, checkedPart2Row0891Mark03, checkedPart2Row0891Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0891

theorem checkedPart2Row0892Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0892 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0892 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0892Mark00]; decide +kernel

theorem checkedPart2Row0892Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0892 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0892 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0892Mark01]; decide +kernel

theorem checkedPart2Row0892Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0892 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0892 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0892Mark02]; decide +kernel

theorem checkedPart2Row0892Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0892 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0892 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0892Mark03]; decide +kernel

theorem checkedPart2Row0892Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0892 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0892 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0892Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0892 : indexedFinalGate seedPart2Row0892 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0892) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0892Mark00, checkedPart2Row0892Mark01, checkedPart2Row0892Mark02, checkedPart2Row0892Mark03, checkedPart2Row0892Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0892

theorem checkedPart2Row0893Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0893 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0893 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0893Mark00]; decide +kernel

theorem checkedPart2Row0893Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0893 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0893 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0893Mark01]; decide +kernel

theorem checkedPart2Row0893Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0893 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0893 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0893Mark02]; decide +kernel

theorem checkedPart2Row0893Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0893 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0893 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0893Mark03]; decide +kernel

theorem checkedPart2Row0893Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0893 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0893 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0893Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0893 : indexedFinalGate seedPart2Row0893 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0893) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0893Mark00, checkedPart2Row0893Mark01, checkedPart2Row0893Mark02, checkedPart2Row0893Mark03, checkedPart2Row0893Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0893

theorem checkedPart2Row0894Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0894 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0894 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0894Mark00]; decide +kernel

theorem checkedPart2Row0894Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0894 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0894 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0894Mark01]; decide +kernel

theorem checkedPart2Row0894Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0894 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0894 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0894Mark02]; decide +kernel

theorem checkedPart2Row0894Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0894 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0894 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0894Mark03]; decide +kernel

theorem checkedPart2Row0894Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0894 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0894 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0894Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0894 : indexedFinalGate seedPart2Row0894 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0894) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0894Mark00, checkedPart2Row0894Mark01, checkedPart2Row0894Mark02, checkedPart2Row0894Mark03, checkedPart2Row0894Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0894

theorem checkedPart2Row0895Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0895 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0895 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0895Mark00]; decide +kernel

theorem checkedPart2Row0895Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0895 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0895 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0895Mark01]; decide +kernel

theorem checkedPart2Row0895Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0895 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0895 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0895Mark02]; decide +kernel

theorem checkedPart2Row0895Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0895 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0895 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0895Mark03]; decide +kernel

theorem checkedPart2Row0895Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0895 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0895 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0895Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0895 : indexedFinalGate seedPart2Row0895 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0895) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0895Mark00, checkedPart2Row0895Mark01, checkedPart2Row0895Mark02, checkedPart2Row0895Mark03, checkedPart2Row0895Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0895

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
