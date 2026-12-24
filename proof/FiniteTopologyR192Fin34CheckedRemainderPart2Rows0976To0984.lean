module

public import FiniteTopologyR192Fin34PureRemainderPart2Rows0976To0984
public import FiniteTopologyR192Fin34CachedMaskBridge
public import FiniteTopologyR192IndexedFinalMarkChecks
import all FiniteTopologyLSWeakDeletionMaskedBeat

@[expose] public section

namespace FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor

open Fin34Arithmetic R490FloorChecks OneBeatOldPeaks

set_option maxRecDepth 45000
set_option maxHeartbeats 0

theorem checkedPart2Row0976Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0976 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0976 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0976Mark00]; decide +kernel

theorem checkedPart2Row0976Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0976 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0976 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0976Mark01]; decide +kernel

theorem checkedPart2Row0976Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0976 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0976 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0976Mark02]; decide +kernel

theorem checkedPart2Row0976Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0976 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0976 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0976Mark03]; decide +kernel

theorem checkedPart2Row0976Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0976 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0976 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0976Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0976 : indexedFinalGate seedPart2Row0976 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0976) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0976Mark00, checkedPart2Row0976Mark01, checkedPart2Row0976Mark02, checkedPart2Row0976Mark03, checkedPart2Row0976Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0976

theorem checkedPart2Row0977Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0977 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0977 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0977Mark00]; decide +kernel

theorem checkedPart2Row0977Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0977 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0977 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0977Mark01]; decide +kernel

theorem checkedPart2Row0977Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0977 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0977 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0977Mark02]; decide +kernel

theorem checkedPart2Row0977Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0977 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0977 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0977Mark03]; decide +kernel

theorem checkedPart2Row0977Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0977 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0977 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0977Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0977 : indexedFinalGate seedPart2Row0977 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0977) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0977Mark00, checkedPart2Row0977Mark01, checkedPart2Row0977Mark02, checkedPart2Row0977Mark03, checkedPart2Row0977Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0977

theorem checkedPart2Row0978Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0978 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0978 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0978Mark00]; decide +kernel

theorem checkedPart2Row0978Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0978 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0978 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0978Mark01]; decide +kernel

theorem checkedPart2Row0978Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0978 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0978 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0978Mark02]; decide +kernel

theorem checkedPart2Row0978Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0978 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0978 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0978Mark03]; decide +kernel

theorem checkedPart2Row0978Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0978 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0978 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0978Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0978 : indexedFinalGate seedPart2Row0978 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0978) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0978Mark00, checkedPart2Row0978Mark01, checkedPart2Row0978Mark02, checkedPart2Row0978Mark03, checkedPart2Row0978Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0978

theorem checkedPart2Row0979Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0979 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0979 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0979Mark00]; decide +kernel

theorem checkedPart2Row0979Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0979 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0979 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0979Mark01]; decide +kernel

theorem checkedPart2Row0979Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0979 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0979 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0979Mark02]; decide +kernel

theorem checkedPart2Row0979Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0979 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0979 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0979Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0979 : indexedFinalGate seedPart2Row0979 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0979) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0979Mark00, checkedPart2Row0979Mark01, checkedPart2Row0979Mark02, checkedPart2Row0979Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0979

theorem checkedPart2Row0980Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0980 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0980 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0980Mark00]; decide +kernel

theorem checkedPart2Row0980Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0980 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0980 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0980Mark01]; decide +kernel

theorem checkedPart2Row0980Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0980 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0980 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0980Mark02]; decide +kernel

theorem checkedPart2Row0980Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0980 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0980 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0980Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0980 : indexedFinalGate seedPart2Row0980 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0980) =
      ([0, 1, 2, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0980Mark00, checkedPart2Row0980Mark01, checkedPart2Row0980Mark02, checkedPart2Row0980Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0980

theorem checkedPart2Row0981Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0981 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0981 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0981Mark00]; decide +kernel

theorem checkedPart2Row0981Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0981 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0981 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0981Mark01]; decide +kernel

theorem checkedPart2Row0981Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0981 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0981 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0981Mark02]; decide +kernel

theorem checkedPart2Row0981Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0981 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0981 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0981Mark03]; decide +kernel

theorem checkedPart2Row0981Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0981 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0981 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0981Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0981 : indexedFinalGate seedPart2Row0981 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0981) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0981Mark00, checkedPart2Row0981Mark01, checkedPart2Row0981Mark02, checkedPart2Row0981Mark03, checkedPart2Row0981Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0981

theorem checkedPart2Row0982Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0982 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0982 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0982Mark00]; decide +kernel

theorem checkedPart2Row0982Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0982 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0982 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0982Mark01]; decide +kernel

theorem checkedPart2Row0982Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0982 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0982 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0982Mark02]; decide +kernel

theorem checkedPart2Row0982Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0982 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0982 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0982Mark03]; decide +kernel

theorem checkedPart2Row0982Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0982 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0982 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0982Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0982 : indexedFinalGate seedPart2Row0982 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0982) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0982Mark00, checkedPart2Row0982Mark01, checkedPart2Row0982Mark02, checkedPart2Row0982Mark03, checkedPart2Row0982Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0982

theorem checkedPart2Row0983Mark00 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0983 (0 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0983 0) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0983Mark00]; decide +kernel

theorem checkedPart2Row0983Mark01 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0983 (1 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0983 1) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0983Mark01]; decide +kernel

theorem checkedPart2Row0983Mark02 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0983 (2 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0983 2) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0983Mark02]; decide +kernel

theorem checkedPart2Row0983Mark03 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0983 (3 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0983 3) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0983Mark03]; decide +kernel

theorem checkedPart2Row0983Mark04 :
    (beatInsertionDescriptorsAtDominator seedPart2Row0983 (4 : Fin 12)).all
      (markAcceptedIndexed seedPart2Row0983 4) = true := by
  apply all_indexed_of_residual_pairs
  rw [← cachedResidualPairs_eq, residualPart2Row0983Mark04]; decide +kernel

theorem indexed_final_gate_part2_row_0983 : indexedFinalGate seedPart2Row0983 = true := by
  apply indexed_final_gate_of_relevant_marks
  have relevant : (List.finRange 12).filter (meetsPeakThreshold 3 seedPart2Row0983) =
      ([0, 1, 2, 3, 4] : List (Fin 12)) := rfl
  rw [relevant]
  simp only [List.all_cons, List.all_nil, checkedPart2Row0983Mark00, checkedPart2Row0983Mark01, checkedPart2Row0983Mark02, checkedPart2Row0983Mark03, checkedPart2Row0983Mark04, Bool.true_and]

#print axioms indexed_final_gate_part2_row_0983

end FiniteTopology.OneBeatThreeMinimaTwoMiddleFourFloor
